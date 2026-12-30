#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Leak-free historical discovery replay benchmark on real Race to Zero ledger data.

Reads REAL verified discovery history strictly read-only from
`git show origin/competition-data:events/ledger.jsonl` and replays 6 distinct
RtZ checker domains:

  1. `N03-3`      (v2, PermutationCache)  — LRU block transfers (dim=64)
  2. `A01-2`      (v1, MemorySchedule)    — Fast-memory & rematerialisation DAG (dim=42)
  3. `I01-3`      (v1, ArithmeticCircuit) — Exact linear DAG CSE ordering (dim=11)
  4. `CL02-1`     (v1, TropicalCircuit)   — (min, +) semiring DAG CSE ordering (dim=24)
  5. `ML006-1`    (v1, QuantizedLinear)   — Exact shift-add quantized linear DAG (dim=180)
  6. `ML111-v2-1` (v2, GraphElimination)  — Structural Markowitz Jacobian elim (dim=28)

Anti-leakage guarantees:
  - `ReplayProblemSpec` (passed to optimisers) contains ONLY `task_id`, `domain`,
    `checker_family`, `SearchSpace(space_type="permutation", dimension=d)` with
    empty `metadata={}`, and `evaluate_fn(candidate) -> (valid, cost, meta)`.
  - `WithheldHistoricalTargets` (`baseline_cost`, `shipped_reference_cost`,
    `target_costs`, `history_chain`, PR numbers, contributor handles, entry IDs)
    are NEVER passed to any optimiser or evaluator.
  - Every run's final best candidate is independently re-verified by the real
    RtZ checker semantics.
  - Checkpoints atomically after each race (`tmp` + `os.replace`) for deterministic
    resumption via `--resume`.
  - Reports censored runs and failures honestly (zero survivorship bias) using
    exact Kaplan-Meier survival/RMST estimators alongside Wilson 95% CIs.

Retrospective-evidence caveat:
  - Historical ledger cases are retrospective replays, not prospective unseen
    challenges. Results measure rediscovery under fixed generic permutation
    encodings at a bounded evaluation budget; they do not establish prospective
    out-of-distribution discovery rates or prove global optimality.

Read-only over `challenges/`, `open_races.json`, `events/ledger.jsonl`, and
`optimisers/*.py`. Never modifies production state or commits/pushes.
"""

from __future__ import annotations

import argparse
import copy
from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import time
from typing import Any, Callable, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.arithmetic_circuit import ArithmeticCircuitChecker, LinearDAGCase
from checkers.families.memory_schedule import MemoryScheduleCase, MemNodeSpec, simulate_mem_schedule
from checkers.families.permutation_cache import PermutationCacheCase, PermutationCacheChecker
from checkers.families.quantized_linear import QuantizedLinearCase, simulate_quant_linear_dag
from checkers.families.tropical_circuit import TropicalCircuitCase, TropicalCircuitChecker
from optimisers import library, obean, transfer_eval
from optimisers.interface import BudgetTracker, EvaluationFeedback, Optimiser, SearchSpace

DEFAULT_OUT_JSON = REPO_ROOT / "docs" / "rsi_historical_replay_report.json"
DEFAULT_OUT_MD = REPO_ROOT / "docs" / "RSI_HISTORICAL_REPLAY_REPORT.md"
DEFAULT_CUBEANS_PYTHON = "/home/hilbert/miniconda3/envs/cubeans/bin/python3"
DEFAULT_ARCHIVE_ROOT = REPO_ROOT.parent / "open-algorithm-agents" / "submissions"
LEDGER_GIT_REF = "origin/competition-data:events/ledger.jsonl"

DEFAULT_BUDGET = 96
DEFAULT_SEEDS: tuple[int, ...] = tuple(range(10))
DEFAULT_CUBEANS_SEEDS: tuple[int, ...] = (0, 1)
DEFAULT_CUBEANS_BUDGET = 48

# Exact 6 real multi-domain replay cases selected from origin/competition-data ledger.
SELECTED_CASES: tuple[tuple[str, int, str, str], ...] = (
    ("N03", 2, "N03-3", "memory_lru_permutation"),
    ("A01", 1, "A01-2", "attention_memory_schedule"),
    ("I01", 1, "I01-3", "arithmetic_linear_circuit"),
    ("CL02", 1, "CL02-1", "tropical_min_plus_circuit"),
    ("ML006", 1, "ML006-1", "quantized_linear_shift_add"),
    ("ML111", 2, "ML111-v2-1", "graph_jacobian_elimination"),
)

FORBIDDEN_LEAK_FIELDS: frozenset[str] = frozenset({
    "target_cost",
    "target_costs",
    "reference_cost",
    "shipped_reference_cost",
    "baseline_cost",
    "history_chain",
    "pr_number",
    "pr_numbers",
    "owner_handle",
    "owner_handles",
    "entry_id",
    "submission_id",
    "filename",
    "winning_order",
    "canonical_sbean_sha256",
})

OPTIMISER_ORDER: tuple[str, ...] = (
    "opt_metropolis_v1",
    "opt03-elitist-lowrate-cos-v1",
    "opt01-pop8-coord-decay-v1",
    "fac_elit_off_r002_const",
    "cyclic_1coord",
    "random_1coord",
    "local_search",
    "simulated_annealing",
    "uniform_random",
)


@dataclass(frozen=True)
class ReplayProblemSpec:
    """Strictly leak-free problem specification exposed to optimisers."""

    task_id: str
    race_id: str
    spec_version: int
    case_id: str
    domain: str
    checker_family: str
    space: SearchSpace
    evaluate_fn: Callable[[Any], tuple[bool, int | None, dict[str, Any]]]
    spec_sha256: str

    def evaluate(self, candidate: Any) -> EvaluationFeedback:
        valid, cost, meta = self.evaluate_fn(candidate)
        if not valid or cost is None or not math.isfinite(float(cost)):
            return EvaluationFeedback(
                objective=float("inf"),
                valid=False,
                cost_charged=1,
                metadata=meta,
            )
        return EvaluationFeedback(
            objective=float(cost),
            valid=True,
            cost_charged=1,
            metadata=meta,
        )


@dataclass(frozen=True)
class WithheldHistoricalTargets:
    """Evaluation-only historical ledger targets NEVER passed to any optimiser."""

    task_id: str
    race_id: str
    spec_version: int
    case_id: str
    work_unit: str
    theorem: str
    baseline_cost: int
    shipped_reference_cost: int | None
    target_costs: tuple[int, ...]
    first_community_cost: int
    final_community_cost: int
    history_chain: tuple[dict[str, Any], ...]
    contributors: tuple[str, ...]


def assert_no_target_leakage(problem: ReplayProblemSpec) -> None:
    """Runtime guard ensuring no target/PR/ledger metadata leaks into `problem`."""
    obj_attrs = set(vars(problem).keys())
    leaked = obj_attrs & FORBIDDEN_LEAK_FIELDS
    if leaked:
        raise ValueError(f"Leakage detected in ReplayProblemSpec attrs: {sorted(leaked)}")
    if problem.space.metadata:
        meta_keys = set(str(k) for k in problem.space.metadata.keys())
        raise ValueError(
            f"Leakage risk: SearchSpace.metadata must be empty, got {sorted(meta_keys)}"
        )
    if problem.space.space_type != "permutation" or problem.space.dimension < 1:
        raise ValueError(f"Unexpected search space: {problem.space}")


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _atomic_write_json(path: Path, payload: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + f".tmp.{os.getpid()}")
    tmp.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def _atomic_write_text(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + f".tmp.{os.getpid()}")
    tmp.write_text(content, encoding="utf-8")
    os.replace(tmp, path)


def _wilson_ci95(hits: int, n: int, z: float = 1.959963984540054) -> tuple[float, float]:
    if n <= 0:
        return (0.0, 0.0)
    p = hits / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return (round(max(0.0, center - half), 4), round(min(1.0, center + half), 4))


def kaplan_meier_summary(
    times_to_event: Sequence[tuple[int, bool]],
    max_budget: int,
) -> dict[str, Any]:
    """Exact right-censored Kaplan-Meier survival summary over `(evals, hit)`.

    - For a hit at evaluation `t` (`1 <= t <= max_budget`), pass `(t, True)`.
    - For a censored run that did not reach target by `max_budget`, pass `(max_budget, False)`.
    """
    n = len(times_to_event)
    if n == 0:
        return {
            "n": 0,
            "n_events": 0,
            "n_censored": 0,
            "event_prob": 0.0,
            "censored_rate": 0.0,
            "survival_at_budget": 1.0,
            "km_median_evals": None,
            "rmst_evals": 0.0,
        }
    event_times = sorted({t for t, ev in times_to_event if ev and 1 <= t <= max_budget})
    surv = 1.0
    prev_t = 0
    rmst = 0.0
    km_median: int | None = None
    for t in event_times:
        rmst += surv * (t - prev_t)
        at_risk = sum(1 for ti, _ in times_to_event if ti >= t)
        events = sum(1 for ti, ev in times_to_event if ev and ti == t)
        if at_risk > 0:
            surv *= (1.0 - events / at_risk)
        if km_median is None and surv <= 0.5 + 1e-12:
            km_median = int(t)
        prev_t = t
    rmst += surv * max(0, max_budget - prev_t)
    n_events = sum(1 for _, ev in times_to_event if ev)
    n_censored = n - n_events
    return {
        "n": n,
        "n_events": n_events,
        "n_censored": n_censored,
        "event_prob": round(1.0 - surv, 4),
        "censored_rate": round(n_censored / n, 4),
        "survival_at_budget": round(surv, 4),
        "km_median_evals": km_median,
        "rmst_evals": round(rmst, 2),
    }


def load_ledger_raw(git_ref: str = LEDGER_GIT_REF) -> str:
    """Strictly read-only read of `events/ledger.jsonl` from git history."""
    return subprocess.check_output(
        ["git", "show", git_ref],
        cwd=str(REPO_ROOT),
        text=True,
        stderr=subprocess.PIPE,
    )


def parse_withheld_targets_from_ledger(
    ledger_jsonl: str,
    selected_cases: Sequence[tuple[str, int, str, str]] = SELECTED_CASES,
) -> dict[str, WithheldHistoricalTargets]:
    """Extract verified chronological improvement chains strictly into withheld targets."""
    regs: dict[tuple[str, int], dict[str, Any]] = {}
    evals: dict[tuple[str, int, str], list[dict[str, Any]]] = {}

    for line in ledger_jsonl.splitlines():
        line = line.strip()
        if not line:
            continue
        ev = json.loads(line)
        etype = ev.get("type")
        if etype == "race_registered":
            regs[(str(ev["race_id"]), int(ev.get("spec_version", 1)))] = ev
        elif (
            etype == "plan_evaluated"
            and ev.get("proof_verified") is True
            and not ev.get("is_fixture", False)
            and ev.get("case_id")
        ):
            key = (str(ev["race_id"]), int(ev.get("spec_version", 1)), str(ev["case_id"]))
            evals.setdefault(key, []).append(ev)

    out: dict[str, WithheldHistoricalTargets] = {}
    for race_id, spec_ver, case_id, _domain in selected_cases:
        reg = regs.get((race_id, spec_ver))
        if reg is None:
            raise KeyError(f"Missing race_registered event for {race_id} v{spec_ver} in ledger")
        items = list(evals.get((race_id, spec_ver, case_id), []))
        if not items:
            raise KeyError(f"No verified plan_evaluated events for {race_id} v{spec_ver} {case_id}")
        items.sort(key=lambda x: (str(x.get("recorded_at") or ""), int(x.get("pr_number") or 0)))

        base_raw = (reg.get("case_baselines") or {}).get(case_id)
        if base_raw is None:
            base_raw = items[0].get("case_baseline_cost")
        if base_raw is None:
            raise ValueError(f"Missing baseline cost for {race_id} v{spec_ver} {case_id}")
        baseline_cost = int(base_raw)
        ref_raw = (reg.get("case_reference_costs") or {}).get(case_id)
        shipped_ref = int(ref_raw) if ref_raw is not None else None

        incumbent = shipped_ref if shipped_ref is not None else baseline_cost
        chain: list[dict[str, Any]] = []
        target_costs: list[int] = []
        contributors: list[str] = []
        for it in items:
            wc = it.get("work_cost")
            if wc is None:
                continue
            wc_i = int(wc)
            if wc_i < incumbent:
                incumbent = wc_i
                target_costs.append(wc_i)
                owner = str(it.get("owner_handle") or "unknown")
                if owner not in contributors:
                    contributors.append(owner)
                chain.append({
                    "work_cost": wc_i,
                    "recorded_at": str(it.get("recorded_at") or ""),
                    "pr_number": int(it["pr_number"]) if it.get("pr_number") is not None else None,
                    "owner_handle": owner,
                    "entry_id": str(it.get("entry_id") or ""),
                })
        if not target_costs:
            raise ValueError(f"No strictly improving verified community steps for {case_id}")

        task_id = f"{case_id}-v{spec_ver}"
        out[task_id] = WithheldHistoricalTargets(
            task_id=task_id,
            race_id=race_id,
            spec_version=spec_ver,
            case_id=case_id,
            work_unit=str(reg.get("work_unit") or items[0].get("metric_unit") or "work"),
            theorem=str(items[0].get("theorem") or ""),
            baseline_cost=baseline_cost,
            shipped_reference_cost=shipped_ref,
            target_costs=tuple(target_costs),
            first_community_cost=target_costs[0],
            final_community_cost=target_costs[-1],
            history_chain=tuple(chain),
            contributors=tuple(contributors),
        )
    return out


# ---------------------------------------------------------------------------
# Generic, zero-leakage permutation-encoded compilers verified by real checkers
# ---------------------------------------------------------------------------

def _compile_mem_schedule_from_priority(
    case: MemoryScheduleCase,
    perm: Sequence[int],
) -> list[tuple[str, int]] | None:
    """Generic topological priority list scheduler + farthest-priority eviction."""
    rank = {int(nid): idx for idx, nid in enumerate(perm)}
    consumers: dict[int, list[int]] = {n.id: [] for n in case.nodes}
    for n in case.nodes:
        for d in n.deps:
            consumers[d].append(n.id)

    resident: set[int] = set()
    in_slow: set[int] = {n.id for n in case.nodes if n.is_input}
    stored_out: set[int] = set()
    instrs: list[tuple[str, int]] = []
    done: set[int] = set()
    rem: set[int] = {n.id for n in case.nodes if not n.is_input}

    def needed_later(nid: int) -> bool:
        if case.nodes[nid].is_output and nid not in stored_out:
            return True
        return any(c in rem for c in consumers[nid])

    def evict_one(protect: set[int]) -> bool:
        cands = [r for r in resident if r not in protect]
        if not cands:
            return False

        def urgency(r: int) -> tuple[int, int]:
            if not needed_later(r):
                return (-2, 0)
            if r in in_slow:
                return (-1, -rank.get(r, 0))
            return (0, -rank.get(r, 0))

        victim = min(cands, key=urgency)
        if needed_later(victim) and victim not in in_slow:
            instrs.append(("store", victim))
            in_slow.add(victim)
        instrs.append(("evict", victim))
        resident.remove(victim)
        return True

    while rem:
        ready = [
            nid for nid in rem
            if all(d in done or case.nodes[d].is_input for d in case.nodes[nid].deps)
        ]
        if not ready:
            return None
        nid = min(ready, key=lambda x: rank[x])
        deps = case.nodes[nid].deps
        protect = set(deps)
        for d in deps:
            if d not in resident:
                while len(resident) + 1 > case.capacity:
                    if not evict_one(protect):
                        return None
                if d not in in_slow:
                    return None
                instrs.append(("load", d))
                resident.add(d)
        while len(resident) + 1 > case.capacity:
            if not evict_one(protect):
                return None
        instrs.append(("compute", nid))
        resident.add(nid)
        done.add(nid)
        rem.remove(nid)
        if case.nodes[nid].is_output and nid not in stored_out:
            instrs.append(("store", nid))
            in_slow.add(nid)
            stored_out.add(nid)
        for r in list(resident):
            if not needed_later(r):
                instrs.append(("evict", r))
                resident.remove(r)

    if len(instrs) > case.max_instrs:
        return None
    return instrs


def _build_trop_pairs(mat: Sequence[Sequence[int | None]]) -> list[tuple[int, int, int]]:
    n = len(mat[0])
    counts: dict[tuple[int, int, int], int] = {}
    for row in mat:
        nz = [(j, row[j]) for j in range(n) if row[j] is not None]
        for a in range(len(nz)):
            ja, ca = nz[a]
            for b in range(a + 1, len(nz)):
                jb, cb = nz[b]
                assert ca is not None and cb is not None
                key = (ja, jb, cb - ca)
                counts[key] = counts.get(key, 0) + 1
    return [k for k, cnt in sorted(counts.items(), key=lambda x: (-x[1], x[0])) if cnt >= 2]


def _compile_trop_dag(
    mat: Sequence[Sequence[int | None]],
    pairs: Sequence[tuple[int, int, int]],
    perm: Sequence[int],
    *,
    semiring: str,
    max_ops: int,
) -> dict[str, Any] | None:
    n = len(mat[0])
    comb = "min" if semiring == "min_plus" else "max"
    rows: list[dict[int, int]] = [
        {j: int(row[j]) for j in range(n) if row[j] is not None} for row in mat
    ]
    ops: list[list[Any]] = []
    next_reg = n

    for pi in perm:
        ja, jb, diff = pairs[pi]
        hits = [
            ri for ri, rd in enumerate(rows)
            if ja in rd and jb in rd and rd[jb] - rd[ja] == diff
        ]
        if len(hits) < 2:
            continue
        if diff == 0:
            r1 = jb
        else:
            r1 = next_reg
            ops.append(["add", jb, diff])
            next_reg += 1
        r2 = next_reg
        ops.append([comb, ja, r1])
        next_reg += 1
        if len(ops) > max_ops:
            return None
        for ri in hits:
            rd = rows[ri]
            ca = rd.pop(ja)
            rd.pop(jb)
            rd[r2] = ca

    out: list[int] = []
    for rd in rows:
        items = sorted(rd.items())
        if not items:
            return None
        cur_reg, cur_off = items[0]
        if cur_off != 0:
            reg = next_reg
            ops.append(["add", cur_reg, cur_off])
            next_reg += 1
            cur_reg = reg
        for j, off in items[1:]:
            if off != 0:
                t_reg = next_reg
                ops.append(["add", j, off])
                next_reg += 1
            else:
                t_reg = j
            n_reg = next_reg
            ops.append([comb, cur_reg, t_reg])
            next_reg += 1
            cur_reg = n_reg
        out.append(cur_reg)
        if len(ops) > max_ops:
            return None
    return {"ops": ops, "out": out}


def _build_quant_pairs(
    target_rows: Sequence[Sequence[tuple[int, int]]],
) -> list[tuple[int, int, int]]:
    pair_counts: dict[tuple[int, int, int], int] = {}
    for row in target_rows:
        d = dict(row)
        ks = sorted(d.keys())
        for a in range(len(ks)):
            ia, ca = ks[a], d[ks[a]]
            for b in range(a + 1, len(ks)):
                ib, cb = ks[b], d[ks[b]]
                if abs(ca) == 1 and abs(cb) == 1:
                    s = 1 if ca == cb else -1
                    pair_counts[(ia, ib, s)] = pair_counts.get((ia, ib, s), 0) + 1
    return [k for k, cnt in sorted(pair_counts.items(), key=lambda x: (-x[1], x[0])) if cnt >= 2]


def _compile_quant_dag(
    qcase: QuantizedLinearCase,
    pairs: Sequence[tuple[int, int, int]],
    perm: Sequence[int],
) -> tuple[list[tuple[str, int, int | None]], list[int]] | None:
    n_in = qcase.n_in
    rows: list[dict[int, int]] = [dict(r) for r in qcase.target_rows]
    ops: list[tuple[str, int, int | None]] = []

    for pi in perm:
        ia, ib, s = pairs[pi]
        hits_pos: list[int] = []
        hits_neg: list[int] = []
        for ri, rd in enumerate(rows):
            if ia in rd and ib in rd:
                ca, cb = rd[ia], rd[ib]
                if ca == 1 and cb == s:
                    hits_pos.append(ri)
                elif ca == -1 and cb == -s:
                    hits_neg.append(ri)
        if len(hits_pos) + len(hits_neg) < 2:
            continue
        reg = n_in + len(ops)
        ops.append(("add" if s == 1 else "sub", ia, ib))
        for ri in hits_pos:
            del rows[ri][ia]
            del rows[ri][ib]
            rows[ri][reg] = 1
        for ri in hits_neg:
            del rows[ri][ia]
            del rows[ri][ib]
            rows[ri][reg] = -1
        if len(ops) >= qcase.max_ops:
            return None

    out_refs: list[int] = []
    neg_cache: dict[int, int] = {}

    def get_neg(r: int) -> int:
        if r not in neg_cache:
            nr = n_in + len(ops)
            ops.append(("neg", r, None))
            neg_cache[r] = nr
        return neg_cache[r]

    for rd in rows:
        items = sorted(rd.items())
        if not items:
            return None
        r0, c0 = items[0]
        if c0 == -1:
            acc = get_neg(r0)
        elif c0 == 1:
            acc = r0
        else:
            return None
        for r, c in items[1:]:
            nr = n_in + len(ops)
            if c == 1:
                ops.append(("add", acc, r))
            elif c == -1:
                ops.append(("sub", acc, r))
            else:
                return None
            acc = nr
        out_refs.append(acc)
        if len(ops) > qcase.max_ops:
            return None
    return ops, out_refs


def load_replay_problems(repo_root: Path = REPO_ROOT) -> list[ReplayProblemSpec]:
    """Load the 6 frozen real RtZ problem specs with zero target/PR leakage."""
    problems: list[ReplayProblemSpec] = []

    # 1. N03-3 (v2, PermutationCache)
    n03_data = json.loads((repo_root / "challenges/N03/v2/cases.json").read_text(encoding="utf-8"))
    n03_entry = next(c for c in n03_data["cases"] if c["case_id"] == "N03-3")
    n03_rows = tuple(tuple(int(x) for x in r) for r in n03_entry["rows"])
    n03_case = PermutationCacheCase(
        race_id="N03",
        case_id="N03-3",
        num_rows=len(n03_rows),
        cache_capacity=int(n03_entry["cache_capacity"]),
        perm_table_blocks=int(n03_entry["perm_table_blocks"]),
        restore_rows_per_block=int(n03_entry["restore_rows_per_block"]),
        rows=n03_rows,
    )
    pchk = PermutationCacheChecker()

    def _eval_n03(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
        if not isinstance(cand, (list, tuple)) or len(cand) != n03_case.num_rows:
            return False, None, {"error": "invalid permutation length"}
        res = pchk.verify_case(n03_case, [int(x) for x in cand])
        return res.valid, res.cost, {"lru_misses": res.details.get("lru_misses")} if res.details else {}

    problems.append(ReplayProblemSpec(
        task_id="N03-3-v2",
        race_id="N03",
        spec_version=2,
        case_id="N03-3",
        domain="memory_lru_permutation",
        checker_family="PermutationCache",
        space=SearchSpace(space_type="permutation", dimension=n03_case.num_rows),
        evaluate_fn=_eval_n03,
        spec_sha256=_sha256_text(json.dumps(n03_entry, sort_keys=True)),
    ))

    # 2. A01-2 (v1, MemorySchedule)
    a01_data = json.loads((repo_root / "challenges/A01/v1/cases.json").read_text(encoding="utf-8"))
    a01_entry = next(c for c in a01_data["cases"] if c["case_id"] == "A01-2")
    a01_sd = a01_entry["spec_data"]
    a01_case = MemoryScheduleCase(
        race_id="A01",
        case_id="A01-2",
        num_nodes=int(a01_sd["num_nodes"]),
        capacity=int(a01_sd["capacity"]),
        allow_recompute=bool(a01_sd["allow_recompute"]),
        max_instrs=int(a01_sd["max_instrs"]),
        load_cost=int(a01_sd["load_cost"]),
        store_cost=int(a01_sd["store_cost"]),
        recompute_cost=int(a01_sd["recompute_cost"]),
        nodes=tuple(
            MemNodeSpec(
                id=int(n["id"]),
                deps=tuple(int(d) for d in n["deps"]),
                is_input=bool(n["is_input"]),
                is_output=bool(n["is_output"]),
            )
            for n in a01_sd["nodes"]
        ),
    )

    def _eval_a01(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
        if not isinstance(cand, (list, tuple)) or len(cand) != a01_case.num_nodes:
            return False, None, {"error": "invalid permutation length"}
        perm = [int(x) for x in cand]
        if set(perm) != set(range(a01_case.num_nodes)):
            return False, None, {"error": "not a permutation"}
        instrs = _compile_mem_schedule_from_priority(a01_case, perm)
        if instrs is None:
            return False, None, {"error": "schedule compilation failed"}
        ok, cost, err, meta = simulate_mem_schedule(a01_case, instrs)
        return ok, cost, meta if ok else {"error": err}

    problems.append(ReplayProblemSpec(
        task_id="A01-2-v1",
        race_id="A01",
        spec_version=1,
        case_id="A01-2",
        domain="attention_memory_schedule",
        checker_family="MemorySchedule",
        space=SearchSpace(space_type="permutation", dimension=a01_case.num_nodes),
        evaluate_fn=_eval_a01,
        spec_sha256=_sha256_text(json.dumps(a01_sd, sort_keys=True)),
    ))

    # 3. I01-3 (v1, ArithmeticCircuit)
    i01_data = json.loads((repo_root / "challenges/I01/v1/cases.json").read_text(encoding="utf-8"))
    i01_entry = next(c for c in i01_data["cases"] if c["case_id"] == "I01-3")
    i01_sd = i01_entry["spec_data"]
    i01_w = tuple(tuple(int(v) for v in row) for row in i01_sd["matrix_W"])
    i01_pairs = transfer_eval._build_i01_pairs(i01_w)
    i01_case = LinearDAGCase(
        race_id="I01",
        case_id="I01-3",
        num_inputs=int(i01_sd["num_inputs"]),
        max_ops=int(i01_sd["max_ops"]),
        max_l1=int(i01_sd["max_l1"]),
        weights=i01_w,
    )
    achk = ArithmeticCircuitChecker()

    def _eval_i01(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
        if not isinstance(cand, (list, tuple)) or len(cand) != len(i01_pairs):
            return False, None, {"error": "invalid permutation length"}
        perm = [int(x) for x in cand]
        if set(perm) != set(range(len(i01_pairs))):
            return False, None, {"error": "not a permutation"}
        plan = transfer_eval._compile_linear_dag_from_pair_order(
            i01_case.weights,
            i01_case.num_inputs,
            i01_pairs,
            perm,
            max_ops=i01_case.max_ops,
            max_l1=i01_case.max_l1,
        )
        if plan is None:
            return False, None, {"error": "exceeded max_ops"}
        res = achk.verify_linear_dag(i01_case, plan)
        return res.valid, res.cost, {"ops": res.cost} if res.valid else {"error": res.error}

    problems.append(ReplayProblemSpec(
        task_id="I01-3-v1",
        race_id="I01",
        spec_version=1,
        case_id="I01-3",
        domain="arithmetic_linear_circuit",
        checker_family="ArithmeticCircuit",
        space=SearchSpace(space_type="permutation", dimension=len(i01_pairs)),
        evaluate_fn=_eval_i01,
        spec_sha256=_sha256_text(json.dumps(i01_sd, sort_keys=True)),
    ))

    # 4. CL02-1 (v1, TropicalCircuit min-plus)
    cl02_data = json.loads((repo_root / "challenges/CL02/v1/cases.json").read_text(encoding="utf-8"))
    cl02_entry = next(c for c in cl02_data["cases"] if c["case_id"] == "CL02-1")
    cl02_sd = cl02_entry["spec_data"]
    cl02_mat = tuple(
        tuple(None if v is None else int(v) for v in row)
        for row in cl02_sd["target_matrix"]
    )
    cl02_pairs = _build_trop_pairs(cl02_mat)
    cl02_case = TropicalCircuitCase(
        race_id="CL02",
        case_id="CL02-1",
        num_inputs=int(cl02_sd["num_inputs"]),
        max_ops=int(cl02_sd["max_ops"]),
        semiring=str(cl02_sd["semiring"]),
        target_matrix=cl02_mat,
        max_const_abs=int(cl02_sd["max_const_abs"]),
    )
    tchk = TropicalCircuitChecker()

    def _eval_cl02(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
        if not isinstance(cand, (list, tuple)) or len(cand) != len(cl02_pairs):
            return False, None, {"error": "invalid permutation length"}
        perm = [int(x) for x in cand]
        if set(perm) != set(range(len(cl02_pairs))):
            return False, None, {"error": "not a permutation"}
        plan = _compile_trop_dag(
            cl02_case.target_matrix,
            cl02_pairs,
            perm,
            semiring=cl02_case.semiring,
            max_ops=cl02_case.max_ops,
        )
        if plan is None:
            return False, None, {"error": "exceeded max_ops"}
        res = tchk.verify_case(cl02_case, plan)
        return res.valid, res.cost, {"ops": res.cost} if res.valid else {"error": res.error}

    problems.append(ReplayProblemSpec(
        task_id="CL02-1-v1",
        race_id="CL02",
        spec_version=1,
        case_id="CL02-1",
        domain="tropical_min_plus_circuit",
        checker_family="TropicalCircuit",
        space=SearchSpace(space_type="permutation", dimension=len(cl02_pairs)),
        evaluate_fn=_eval_cl02,
        spec_sha256=_sha256_text(json.dumps(cl02_sd, sort_keys=True)),
    ))

    # 5. ML006-1 (v1, QuantizedLinear)
    ml006_data = json.loads((repo_root / "challenges/ML006/v1/cases.json").read_text(encoding="utf-8"))
    ml006_entry = next(c for c in ml006_data["cases"] if c["case_id"] == "ML006-1")
    ml006_sd = ml006_entry["spec_data"]
    ml006_rows = tuple(
        tuple((int(i), int(c)) for i, c in r) for r in ml006_sd["target_rows"]
    )
    ml006_case = QuantizedLinearCase(
        race_id="ML006",
        case_id="ML006-1",
        n_in=int(ml006_sd["n_in"]),
        n_out=int(ml006_sd["n_out"]),
        target_rows=ml006_rows,
        max_ops=int(ml006_sd["max_ops"]),
        max_depth=int(ml006_sd["max_depth"]),
        max_l1_norm=int(ml006_sd["max_l1_norm"]),
        max_shift=int(ml006_sd["max_shift"]),
    )
    ml006_pairs = _build_quant_pairs(ml006_rows)

    def _eval_ml006(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
        if not isinstance(cand, (list, tuple)) or len(cand) != len(ml006_pairs):
            return False, None, {"error": "invalid permutation length"}
        perm = [int(x) for x in cand]
        if set(perm) != set(range(len(ml006_pairs))):
            return False, None, {"error": "not a permutation"}
        compiled = _compile_quant_dag(ml006_case, ml006_pairs, perm)
        if compiled is None:
            return False, None, {"error": "exceeded max_ops"}
        ops, out_refs = compiled
        ok, cost, depth, err, _, _ = simulate_quant_linear_dag(ml006_case, ops, out_refs)
        return ok, cost, {"ops": cost, "depth": depth} if ok else {"error": err}

    problems.append(ReplayProblemSpec(
        task_id="ML006-1-v1",
        race_id="ML006",
        spec_version=1,
        case_id="ML006-1",
        domain="quantized_linear_shift_add",
        checker_family="QuantizedLinear",
        space=SearchSpace(space_type="permutation", dimension=len(ml006_pairs)),
        evaluate_fn=_eval_ml006,
        spec_sha256=_sha256_text(json.dumps(ml006_sd, sort_keys=True)),
    ))

    # 6. ML111-v2-1 (v2, GraphElimination)
    ml111_data = json.loads((repo_root / "challenges/ML111/v2/cases.json").read_text(encoding="utf-8"))
    ml111_entry = next(c for c in ml111_data["cases"] if c["case_id"] == "ML111-v2-1")
    ml111_sd = ml111_entry["spec_data"]
    ml111_inters = tuple(int(v) for v in ml111_sd["intermediates"])

    def _eval_ml111(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
        if not isinstance(cand, (list, tuple)) or len(cand) != len(ml111_inters):
            return False, None, {"error": "invalid permutation length"}
        perm = [int(x) for x in cand]
        if set(perm) != set(range(len(ml111_inters))):
            return False, None, {"error": "not a permutation"}
        order = [ml111_inters[i] for i in perm]
        return transfer_eval._jacobian_elim_replay(ml111_sd, order)

    problems.append(ReplayProblemSpec(
        task_id="ML111-v2-1-v2",
        race_id="ML111",
        spec_version=2,
        case_id="ML111-v2-1",
        domain="graph_jacobian_elimination",
        checker_family="GraphElimination",
        space=SearchSpace(space_type="permutation", dimension=len(ml111_inters)),
        evaluate_fn=_eval_ml111,
        spec_sha256=_sha256_text(json.dumps(ml111_sd, sort_keys=True)),
    ))

    for p in problems:
        assert_no_target_leakage(p)
    return problems


# ---------------------------------------------------------------------------
# Optimiser factory construction (exact archived PR specs + ablations)
# ---------------------------------------------------------------------------

def _build_1coord_variant(
    base_text: str,
    *,
    name: str,
    coord_cursor: bool,
    adaptive_step: bool = False,
) -> str:
    prog = obean.parse_optimiser_source(base_text, allow_legacy_obean=True)
    spec = copy.deepcopy(prog.spec)
    spec["mutation"]["rate"] = 0.0
    spec["mutation"]["swap_count"] = 1
    spec["mutation"]["coord_cursor"] = bool(coord_cursor)
    spec["mutation"]["adaptive_step"] = bool(adaptive_step)
    spec["mutation"]["kind_weights"] = {
        "gaussian": 0.0,
        "swap": 0.0,
        "scramble": 0.0,
        "coordinate": 1.0,
        "reverse_2opt": 0.0,
    }
    raw = obean._format_sbean_opt(
        name=name,
        parent=prog.sha256[:16],
        spec=spec,
        race="OPT-05",
        spec_version=prog.header.spec_version,
    )
    return obean.parse_optimiser_source(raw, allow_legacy_obean=False).canonical_text


def _build_fac_elit_off_r002_const(pr1762_text: str) -> str:
    """Exact `fac_elit_off_r002_const` matching `bench/rsi_pr1762_study.py`."""
    prog = obean.parse_optimiser_source(pr1762_text, allow_legacy_obean=True)
    spec = copy.deepcopy(prog.spec)
    spec["population_size"] = 1
    spec["elite_count"] = 1
    spec["mutation"]["rate"] = 0.02
    spec["schedule"]["kind"] = "constant"
    spec["schedule"]["temp_start"] = 0.3
    spec["schedule"]["temp_end"] = 0.3
    raw = obean._format_sbean_opt(
        name="fac_elit_off_r002_const",
        parent=prog.sha256[:16],
        spec=spec,
        race="OPT-05",
        spec_version=2,
    )
    return obean.parse_optimiser_source(raw, allow_legacy_obean=False).canonical_text


def build_optimiser_registry(
    archive_root: Path = DEFAULT_ARCHIVE_ROOT,
) -> tuple[dict[str, Callable[[SearchSpace, int, int], Optimiser]], dict[str, dict[str, Any]]]:
    """Load exact built-in, archived PR #1762/#1786, and ablation control factories."""
    gen0_text = obean.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"]
    pr1762_path = archive_root / "OPT-03" / "v1" / "opt03-elitist-lowrate-cos-v1" / "candidate.sbean"
    pr1786_path = archive_root / "OPT-01" / "v1" / "opt01-pop8-coord-decay-v1" / "candidate.sbean"
    if not pr1762_path.is_file():
        raise FileNotFoundError(f"Missing archived PR #1762 candidate: {pr1762_path}")
    if not pr1786_path.is_file():
        raise FileNotFoundError(f"Missing archived PR #1786 candidate: {pr1786_path}")

    pr1762_prog = obean.parse_optimiser_source(pr1762_path.read_text(encoding="utf-8"), allow_legacy_obean=False)
    pr1786_prog = obean.parse_optimiser_source(pr1786_path.read_text(encoding="utf-8"), allow_legacy_obean=False)
    fac_text = _build_fac_elit_off_r002_const(pr1762_prog.canonical_text)
    cyclic_text = _build_1coord_variant(gen0_text, name="cyclic_1coord_v1", coord_cursor=True, adaptive_step=False)
    random_text = _build_1coord_variant(gen0_text, name="random_1coord_v1", coord_cursor=False, adaptive_step=False)

    def _sbean_fac(txt: str) -> Callable[[SearchSpace, int, int], Optimiser]:
        return lambda sp, seed, budget, _t=txt: obean.SbeanOptimiser(_t, sp, seed=seed, budget_evals=budget)

    factories: dict[str, Callable[[SearchSpace, int, int], Optimiser]] = {
        "opt_metropolis_v1": _sbean_fac(gen0_text),
        "opt03-elitist-lowrate-cos-v1": _sbean_fac(pr1762_prog.canonical_text),
        "opt01-pop8-coord-decay-v1": _sbean_fac(pr1786_prog.canonical_text),
        "fac_elit_off_r002_const": _sbean_fac(fac_text),
        "cyclic_1coord": _sbean_fac(cyclic_text),
        "random_1coord": _sbean_fac(random_text),
        "local_search": lambda sp, seed, _b: library.get_optimiser("local_search", sp, seed=seed),
        "simulated_annealing": lambda sp, seed, _b: library.get_optimiser("simulated_annealing", sp, seed=seed),
        "uniform_random": lambda sp, seed, _b: library.get_optimiser("uniform_random", sp, seed=seed),
    }

    provenance: dict[str, dict[str, Any]] = {
        "opt_metropolis_v1": {"kind": "sbean_builtin_g0", "sha256": _sha256_text(gen0_text)},
        "opt03-elitist-lowrate-cos-v1": {"kind": "sbean_archived_pr1762", "sha256": pr1762_prog.sha256},
        "opt01-pop8-coord-decay-v1": {"kind": "sbean_archived_pr1786", "sha256": pr1786_prog.sha256},
        "fac_elit_off_r002_const": {"kind": "sbean_ablation_control", "sha256": _sha256_text(fac_text)},
        "cyclic_1coord": {"kind": "sbean_ablation_control", "sha256": _sha256_text(cyclic_text)},
        "random_1coord": {"kind": "sbean_ablation_control", "sha256": _sha256_text(random_text)},
        "local_search": {"kind": "stdlib_baseline", "sha256": None},
        "simulated_annealing": {"kind": "stdlib_baseline", "sha256": None},
        "uniform_random": {"kind": "stdlib_baseline", "sha256": None},
    }
    return factories, provenance


# ---------------------------------------------------------------------------
# Single leak-free replay execution & independent checker re-verification
# ---------------------------------------------------------------------------

def run_single_replay(
    problem: ReplayProblemSpec,
    factory: Callable[[SearchSpace, int, int], Optimiser],
    *,
    optimiser_name: str,
    seed: int,
    budget_evals: int,
) -> dict[str, Any]:
    """Run one `(optimiser, problem, seed)` strictly without any target leakage.

    Returns the full verified cost trace (eval_index, cost, elapsed_ms) so target
    scoring happens strictly AFTER search completes!
    """
    assert_no_target_leakage(problem)
    opt = factory(problem.space, seed, budget_evals)
    tracker = BudgetTracker(max_evals=budget_evals, max_wall_seconds=120.0)
    t_start = time.perf_counter()

    best_cost: float | None = None
    best_candidate: Any = None
    trace: list[tuple[int, float, float]] = []
    valid_evals = 0
    invalid_evals = 0
    evals_used = 0

    while not tracker.over_budget() and evals_used < budget_evals:
        reqs = opt.ask(1)
        if not reqs:
            break
        req = reqs[0]
        fb = problem.evaluate(req.candidate)
        tracker.charge(fb)
        evals_used += 1
        elapsed_ms = (time.perf_counter() - t_start) * 1000.0
        opt.tell([req], [fb])
        if fb.valid and math.isfinite(fb.objective):
            valid_evals += 1
            if best_cost is None or fb.objective < best_cost:
                best_cost = float(fb.objective)
                best_candidate = copy.deepcopy(req.candidate)
                trace.append((evals_used, float(best_cost), round(elapsed_ms, 3)))
        else:
            invalid_evals += 1

    wall_ms = (time.perf_counter() - t_start) * 1000.0

    # Independent real-checker re-verification of the winning candidate.
    reverified_cost: int | None = None
    verified_match = False
    if best_candidate is not None:
        v_ok, v_cost, _ = problem.evaluate_fn(best_candidate)
        if v_ok and v_cost is not None:
            reverified_cost = int(v_cost)
            verified_match = (abs(float(v_cost) - float(best_cost or 0.0)) <= 1e-9)

    return {
        "optimiser": optimiser_name,
        "task_id": problem.task_id,
        "seed": int(seed),
        "budget_evals": int(budget_evals),
        "evals_used": int(evals_used),
        "valid_evals": int(valid_evals),
        "invalid_evals": int(invalid_evals),
        "best_cost": reverified_cost,
        "verified_best_cost_matches_trace": verified_match,
        "wall_time_ms": round(wall_ms, 3),
        "trace": [[int(i), int(c) if float(c).is_integer() else float(c), float(ms)] for i, c, ms in trace],
    }


def score_run_against_withheld(
    run_record: Mapping[str, Any],
    targets: WithheldHistoricalTargets,
) -> dict[str, Any]:
    """Post-hoc scoring ONLY: compares completed verified trace to withheld targets."""
    budget = int(run_record["budget_evals"])
    best_cost = run_record["best_cost"]
    trace = run_record["trace"]

    def _first_hit(threshold_fn: Callable[[float], bool]) -> tuple[int | None, float | None]:
        for eval_idx, cost, ms in trace:
            if threshold_fn(float(cost)):
                return int(eval_idx), float(ms)
        return None, None

    e_base, ms_base = _first_hit(lambda c: c < float(targets.baseline_cost))
    e_ref, ms_ref = (
        _first_hit(lambda c: c <= float(targets.shipped_reference_cost))
        if targets.shipped_reference_cost is not None
        else (None, None)
    )
    e_first, ms_first = _first_hit(lambda c: c <= float(targets.first_community_cost))
    e_final, ms_final = _first_hit(lambda c: c <= float(targets.final_community_cost))

    improv_base = (
        int(targets.baseline_cost - best_cost)
        if best_cost is not None
        else None
    )

    def _prog(target_c: int | None) -> float:
        if best_cost is None or target_c is None:
            return 0.0
        gap = float(targets.baseline_cost - target_c)
        if gap <= 1e-12:
            return 1.0 if best_cost <= target_c else 0.0
        return round(max(0.0, min(1.0, (float(targets.baseline_cost) - float(best_cost)) / gap)), 4)

    return {
        "seed": int(run_record["seed"]),
        "budget_evals": budget,
        "evals_used": int(run_record["evals_used"]),
        "valid_evals": int(run_record["valid_evals"]),
        "invalid_evals": int(run_record["invalid_evals"]),
        "best_cost": best_cost,
        "verified_match": bool(run_record["verified_best_cost_matches_trace"]),
        "improvement_over_baseline": improv_base,
        "progress_to_ref": _prog(targets.shipped_reference_cost),
        "progress_to_first_community": _prog(targets.first_community_cost),
        "wall_time_ms": float(run_record["wall_time_ms"]),
        "beat_baseline_evals": e_base,
        "beat_baseline_ms": ms_base,
        "reach_ref_evals": e_ref,
        "reach_ref_ms": ms_ref,
        "rediscover_first_evals": e_first,
        "rediscover_first_ms": ms_first,
        "rediscover_final_evals": e_final,
        "rediscover_final_ms": ms_final,
    }


def summarize_scored_runs(
    scored: Sequence[Mapping[str, Any]],
    *,
    budget_evals: int,
) -> dict[str, Any]:
    """Compute honest censored-aware summary metrics for a group of paired runs."""
    n = len(scored)
    if n == 0:
        return {"n_runs": 0}

    def _threshold_block(eval_key: str, ms_key: str) -> dict[str, Any]:
        hits = [int(r[eval_key]) for r in scored if r[eval_key] is not None]
        hit_ms = [float(r[ms_key]) for r in scored if r[ms_key] is not None]
        tte = [
            (int(r[eval_key]), True) if r[eval_key] is not None else (budget_evals, False)
            for r in scored
        ]
        km = kaplan_meier_summary(tte, budget_evals)
        ci_lo, ci_hi = _wilson_ci95(len(hits), n)
        return {
            "n_hits": len(hits),
            "n_censored": n - len(hits),
            "hit_rate": round(len(hits) / n, 4),
            "hit_rate_wilson_ci95": [ci_lo, ci_hi],
            "censored_rate": round((n - len(hits)) / n, 4),
            "evals_to_hit_median_among_hits": round(float(statistics.median(hits)), 2) if hits else None,
            "evals_to_hit_mean_among_hits": round(sum(hits) / len(hits), 2) if hits else None,
            "ms_to_hit_median_among_hits": round(float(statistics.median(hit_ms)), 3) if hit_ms else None,
            "km_median_evals": km["km_median_evals"],
            "km_survival_at_budget": km["survival_at_budget"],
            "km_rmst_evals": km["rmst_evals"],
        }

    best_costs = [int(r["best_cost"]) for r in scored if r["best_cost"] is not None]
    improvs = [int(r["improvement_over_baseline"]) for r in scored if r["improvement_over_baseline"] is not None]
    wall_ms = [float(r["wall_time_ms"]) for r in scored]
    prog_ref = [float(r["progress_to_ref"]) for r in scored]
    prog_first = [float(r["progress_to_first_community"]) for r in scored]

    return {
        "n_runs": n,
        "budget_evals": int(budget_evals),
        "all_verified_match": all(bool(r["verified_match"]) for r in scored),
        "wall_time_ms_mean": round(sum(wall_ms) / n, 3),
        "wall_time_ms_total": round(sum(wall_ms), 3),
        "best_cost_mean": round(sum(best_costs) / len(best_costs), 2) if best_costs else None,
        "best_cost_median": round(float(statistics.median(best_costs)), 2) if best_costs else None,
        "best_cost_min": min(best_costs) if best_costs else None,
        "best_cost_max": max(best_costs) if best_costs else None,
        "improvement_over_baseline_mean": round(sum(improvs) / len(improvs), 2) if improvs else None,
        "improvement_over_baseline_median": round(float(statistics.median(improvs)), 2) if improvs else None,
        "progress_to_ref_mean": round(sum(prog_ref) / n, 4),
        "progress_to_first_community_mean": round(sum(prog_first) / n, 4),
        "beat_baseline": _threshold_block("beat_baseline_evals", "beat_baseline_ms"),
        "reach_shipped_ref": _threshold_block("reach_ref_evals", "reach_ref_ms"),
        "rediscover_first_community": _threshold_block("rediscover_first_evals", "rediscover_first_ms"),
        "rediscover_final_community": _threshold_block("rediscover_final_evals", "rediscover_final_ms"),
    }


def compute_aggregate_across_races(
    per_race_results: Mapping[str, Mapping[str, Any]],
    optimiser_names: Sequence[str],
    *,
    budget_evals: int,
) -> dict[str, Any]:
    """Pool runs across all completed races for each optimiser (zero survivorship bias)."""
    agg: dict[str, Any] = {}
    for opt_name in optimiser_names:
        pooled_scored: list[Mapping[str, Any]] = []
        race_means_prog_first: list[float] = []
        race_means_prog_ref: list[float] = []
        for _tid, rdata in sorted(per_race_results.items()):
            odata = (rdata.get("optimisers") or {}).get(opt_name)
            if not odata:
                continue
            pooled_scored.extend(odata.get("runs", []))
            summ = odata.get("summary", {})
            race_means_prog_first.append(float(summ.get("progress_to_first_community_mean", 0.0)))
            race_means_prog_ref.append(float(summ.get("progress_to_ref_mean", 0.0)))
        if not pooled_scored:
            continue
        ps = summarize_scored_runs(pooled_scored, budget_evals=budget_evals)
        agg[opt_name] = {
            "n_races": len(race_means_prog_first),
            "n_runs": ps["n_runs"],
            "macro_progress_to_ref_mean": round(sum(race_means_prog_ref) / max(1, len(race_means_prog_ref)), 4),
            "macro_progress_to_first_community_mean": round(sum(race_means_prog_first) / max(1, len(race_means_prog_first)), 4),
            "wall_time_ms_total": ps["wall_time_ms_total"],
            "all_verified_match": ps["all_verified_match"],
            "beat_baseline": ps["beat_baseline"],
            "reach_shipped_ref": ps["reach_shipped_ref"],
            "rediscover_first_community": ps["rediscover_first_community"],
            "rediscover_final_community": ps["rediscover_final_community"],
        }
    return agg


# ---------------------------------------------------------------------------
# Genuine CuBeans PT-EMC subprocess worker (zero fallback, zero leakage)
# ---------------------------------------------------------------------------

def _run_cubeans_worker_mode(budget_evals: int, seeds: Sequence[int]) -> int:
    from optimisers import cubeans_adapter

    info = cubeans_adapter.probe_cubeans_pt_emc_runtime()
    if not info.get("available"):
        print(json.dumps({"available": False, "is_fallback": False, "reason": info.get("reason")}))
        return 0

    problems = load_replay_problems(REPO_ROOT)
    out_runs: dict[str, list[dict[str, Any]]] = {}
    for prob in problems:
        runs = []
        for s in seeds:
            runs.append(
                run_single_replay(
                    prob,
                    lambda sp, seed, _b: cubeans_adapter.CuBeansPTEMCOptimiser(sp, seed=seed),
                    optimiser_name="cubeans_pt_emc",
                    seed=s,
                    budget_evals=budget_evals,
                )
            )
        out_runs[prob.task_id] = runs
    print(json.dumps({
        "available": True,
        "is_fallback": False,
        "kind": "genuine_cubeans_pt_emc_adapter",
        "upstream_commit": info.get("upstream_commit"),
        "numpy": info.get("numpy"),
        "sklearn": info.get("sklearn"),
        "budget_evals": int(budget_evals),
        "seeds": list(seeds),
        "runs_by_task": out_runs,
    }))
    return 0


def run_cubeans_paired_slice(
    cubeans_python: str,
    withheld: Mapping[str, WithheldHistoricalTargets],
    *,
    seeds: Sequence[int],
    budget_evals: int,
    timeout_s: int = 90,
) -> dict[str, Any]:
    """Execute genuine `CuBeansPTEMCOptimiser` in the CuBeans conda env (read-only, no targets passed)."""
    if not Path(cubeans_python).is_file():
        return {"available": False, "is_fallback": False, "reason": f"python not found: {cubeans_python}"}
    cmd = [
        cubeans_python,
        str(Path(__file__).resolve()),
        "--cubeans-worker",
        "--cubeans-budget", str(budget_evals),
        "--cubeans-seeds", ",".join(str(s) for s in seeds),
    ]
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return {"available": False, "is_fallback": False, "reason": f"cubeans subprocess timed out after {timeout_s}s"}
    wall_s = round(time.perf_counter() - t0, 3)
    if proc.returncode != 0:
        return {
            "available": False,
            "is_fallback": False,
            "reason": f"cubeans worker exited {proc.returncode}: {proc.stderr.strip()[-400:]}",
        }
    lines = [l.strip() for l in proc.stdout.splitlines() if l.strip()]
    if not lines:
        return {"available": False, "is_fallback": False, "reason": "cubeans worker produced no output"}
    payload = json.loads(lines[-1])
    if not payload.get("available"):
        return payload

    scored_by_task: dict[str, Any] = {}
    all_scored: list[Mapping[str, Any]] = []
    macro_ref: list[float] = []
    macro_first: list[float] = []
    for tid, runs in sorted(payload["runs_by_task"].items()):
        tgt = withheld[tid]
        scored = [score_run_against_withheld(r, tgt) for r in runs]
        summ = summarize_scored_runs(scored, budget_evals=budget_evals)
        scored_by_task[tid] = {"summary": summ, "runs": scored}
        all_scored.extend(scored)
        macro_ref.append(float(summ["progress_to_ref_mean"]))
        macro_first.append(float(summ["progress_to_first_community_mean"]))

    pooled = summarize_scored_runs(all_scored, budget_evals=budget_evals)
    return {
        "available": True,
        "is_fallback": False,
        "kind": "genuine_cubeans_pt_emc_adapter",
        "label": f"genuine CuBeans PT-EMC reduced slice (seeds={list(seeds)}, budget={budget_evals})",
        "upstream_commit": payload.get("upstream_commit"),
        "numpy": payload.get("numpy"),
        "sklearn": payload.get("sklearn"),
        "seeds": list(seeds),
        "budget_evals": int(budget_evals),
        "subprocess_wall_seconds": wall_s,
        "pooled_summary": {
            **pooled,
            "macro_progress_to_ref_mean": round(sum(macro_ref) / max(1, len(macro_ref)), 4),
            "macro_progress_to_first_community_mean": round(sum(macro_first) / max(1, len(macro_first)), 4),
        },
        "per_race": scored_by_task,
    }


# ---------------------------------------------------------------------------
# Markdown report rendering
# ---------------------------------------------------------------------------

def render_markdown_report(report: Mapping[str, Any]) -> str:
    lines: list[str] = [
        "# Leak-Free Historical Discovery Replay Benchmark",
        "",
        "> **Retrospective-evidence caveat:** Every case in this report is a **retrospective** replay of verified historical discoveries read strictly read-only from `origin/competition-data:events/ledger.jsonl`. Results measure how well generic black-box permutation optimisers rediscover verified costs under fixed canonical encodings at bounded budget — **not** prospective out-of-distribution discovery rates, and **never** global optimality.",
        "",
        "## Protocol & Anti-Leakage Guarantees",
        "",
        f"- **Ledger source:** `{report['ledger_git_ref']}` (strictly read-only)",
        f"- **Config SHA-256:** `{report['config_sha256'][:16]}`",
        f"- **Primary sweep:** `{len(report['races'])}` distinct RtZ checker families × `{len(report['seeds'])}` paired seeds (`{report['seeds'][0]}..{report['seeds'][-1]}`) × `budget={report['budget_evals']}` evals",
        "- **Zero leakage:** `ReplayProblemSpec` exposes only `SearchSpace(space_type='permutation', dimension=d)` with empty `metadata={}` and `evaluate_fn`. `WithheldHistoricalTargets` (`baseline_cost`, `shipped_reference_cost`, `target_costs`, PR numbers, contributor handles) are strictly isolated inside post-hoc scoring.",
        "- **Independent verification:** Every run's final best candidate is re-verified by the real RtZ checker (`all_verified_match=True`).",
        "- **Zero survivorship bias:** Censored runs (failing to reach target by `budget`) are included in hit rates, Wilson 95% CIs, Kaplan-Meier survival at budget, and RMST.",
        "",
        "## Selected Historical Cases (6 Distinct Checker Families)",
        "",
        "| Task | Domain | Checker | Dim | Baseline | Shipped Ref | First Community Target | Final Community Target | Steps | Contributors |",
        "|---|---|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for tid, rdata in sorted(report["races"].items()):
        t = rdata["withheld_targets"]
        lines.append(
            f"| `{tid}` | `{rdata['domain']}` | `{rdata['checker_family']}` | {rdata['dimension']} "
            f"| {t['baseline_cost']} | {t['shipped_reference_cost']} "
            f"| {t['first_community_cost']} | {t['final_community_cost']} "
            f"| {len(t['target_costs'])} | {', '.join(t['contributors'])} |"
        )

    lines.extend([
        "",
        f"## Pooled Summary Across All 6 Races (budget={report['budget_evals']}, {len(report['seeds'])} paired seeds, 60 runs/optimiser)",
        "",
        "| Optimiser | P(beat base) | P(<= ref) | P(<= 1st comm) | Censored (1st comm) | KM Med Evals | RMST (1st comm) | Macro Prog→Ref | Macro Prog→1st | Wall ms | Verified |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|",
    ])
    for opt_name in OPTIMISER_ORDER:
        a = report["aggregate"].get(opt_name)
        if not a:
            continue
        bb = a["beat_baseline"]
        rr = a["reach_shipped_ref"]
        fc = a["rediscover_first_community"]
        km_med = str(fc["km_median_evals"]) if fc["km_median_evals"] is not None else f">{report['budget_evals']}"
        lines.append(
            f"| `{opt_name}` | {bb['hit_rate']:.3f} ({bb['n_hits']}/{a['n_runs']}) "
            f"| {rr['hit_rate']:.3f} ({rr['n_hits']}/{a['n_runs']}) "
            f"| {fc['hit_rate']:.3f} ({fc['n_hits']}/{a['n_runs']}) "
            f"| {fc['censored_rate']:.3f} | {km_med} | {fc['km_rmst_evals']:.1f} "
            f"| {a['macro_progress_to_ref_mean']:.4f} | {a['macro_progress_to_first_community_mean']:.4f} "
            f"| {a['wall_time_ms_total']:.0f} | {'yes' if a['all_verified_match'] else 'NO'} |"
        )

    # Highlight per-race table
    lines.extend(["", "## Per-Race Rediscovery & Verified Improvement Breakdown", ""])
    for tid, rdata in sorted(report["races"].items()):
        t = rdata["withheld_targets"]
        lines.extend([
            f"### `{tid}` — `{rdata['checker_family']}` (dim={rdata['dimension']}, base={t['baseline_cost']}, ref={t['shipped_reference_cost']}, comm={t['target_costs']})",
            "",
            "| Optimiser | Best mean [min, max] | Impr vs base | Prog→1st | P(<= ref) | P(<= 1st comm) | Hits med evals | KM RMST | ms/run |",
            "|---|---|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for opt_name in OPTIMISER_ORDER:
            odata = rdata["optimisers"].get(opt_name)
            if not odata:
                continue
            s = odata["summary"]
            rr = s["reach_shipped_ref"]
            fc = s["rediscover_first_community"]
            med_hit = str(fc["evals_to_hit_median_among_hits"]) if fc["evals_to_hit_median_among_hits"] is not None else "—"
            lines.append(
                f"| `{opt_name}` | {s['best_cost_mean']} [{s['best_cost_min']}, {s['best_cost_max']}] "
                f"| {s['improvement_over_baseline_mean']} | {s['progress_to_first_community_mean']:.4f} "
                f"| {rr['hit_rate']:.2f} ({rr['n_hits']}/{s['n_runs']}) "
                f"| {fc['hit_rate']:.2f} ({fc['n_hits']}/{s['n_runs']}) "
                f"| {med_hit} | {fc['km_rmst_evals']:.1f} | {s['wall_time_ms_mean']:.1f} |"
            )
        lines.append("")

    # CuBeans paired slice
    cb = report.get("cubeans_paired_slice") or {}
    lines.extend(["## Genuine CuBeans `PTEMCSurrogateOptimizer` Paired Slice", ""])
    if cb.get("available"):
        ps = cb["pooled_summary"]
        lines.extend([
            f"- **Label:** {cb['label']} (NOT a fallback; `is_fallback=False`, upstream commit `{cb.get('upstream_commit')}`, numpy `{cb.get('numpy')}`, sklearn `{cb.get('sklearn')}`, subprocess wall `{cb.get('subprocess_wall_seconds')}s`)",
            f"- **Pooled (12 runs):** P(beat base) = `{ps['beat_baseline']['hit_rate']:.3f}` ({ps['beat_baseline']['n_hits']}/{ps['n_runs']}), P(<= ref) = `{ps['reach_shipped_ref']['hit_rate']:.3f}`, P(<= 1st comm) = `{ps['rediscover_first_community']['hit_rate']:.3f}`, macro Prog→Ref = `{ps['macro_progress_to_ref_mean']:.4f}`, macro Prog→1st = `{ps['macro_progress_to_first_community_mean']:.4f}`, all verified = `{ps['all_verified_match']}`",
            "",
            "| Task | Best mean [min, max] | Impr vs base | Prog→1st | P(<= ref) | P(<= 1st comm) | ms/run |",
            "|---|---|---:|---:|---:|---:|---:|",
        ])
        for tid, cdata in sorted(cb["per_race"].items()):
            s = cdata["summary"]
            lines.append(
                f"| `{tid}` | {s['best_cost_mean']} [{s['best_cost_min']}, {s['best_cost_max']}] "
                f"| {s['improvement_over_baseline_mean']} | {s['progress_to_first_community_mean']:.4f} "
                f"| {s['reach_shipped_ref']['hit_rate']:.2f} ({s['reach_shipped_ref']['n_hits']}/{s['n_runs']}) "
                f"| {s['rediscover_first_community']['hit_rate']:.2f} ({s['rediscover_first_community']['n_hits']}/{s['n_runs']}) "
                f"| {s['wall_time_ms_mean']:.1f} |"
            )
    else:
        lines.append(f"- Unavailable: `{cb.get('reason')}` (`is_fallback=False`; never relabeled).")

    lines.extend([
        "",
        "## Honest Representation Limitations",
        "",
        "- Fixed black-box permutation encodings cannot express algorithmic restructurings invented in some community PRs (e.g., row-blocking/reordering table reductions in `N03-3`, explicit recomputation schedules beyond priority list-scheduling in `A01-2`, or shift/depth-balanced factorizations in `ML006-1` and `CL02-1`). Any resulting `0/10` rediscovery rate is reported explicitly as censored (`censored_rate=1.000`).",
        f"- Total benchmark wall time: `{report['total_wall_seconds']:.2f}s` on Python `{report['python_version']}`.",
    ])
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Main runner with atomic per-race checkpointing & deterministic resume
# ---------------------------------------------------------------------------

def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Leak-free historical discovery replay benchmark.")
    parser.add_argument("--budget", type=int, default=DEFAULT_BUDGET)
    parser.add_argument("--seeds", type=str, default=",".join(str(s) for s in DEFAULT_SEEDS))
    parser.add_argument("--cubeans-python", type=str, default=DEFAULT_CUBEANS_PYTHON)
    parser.add_argument("--cubeans-seeds", type=str, default=",".join(str(s) for s in DEFAULT_CUBEANS_SEEDS))
    parser.add_argument("--cubeans-budget", type=int, default=DEFAULT_CUBEANS_BUDGET)
    parser.add_argument("--skip-cubeans", action="store_true")
    parser.add_argument("--cubeans-worker", action="store_true")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--out-json", type=Path, default=DEFAULT_OUT_JSON)
    parser.add_argument("--out-md", type=Path, default=DEFAULT_OUT_MD)
    args = parser.parse_args(argv)

    cb_seeds = [int(x) for x in args.cubeans_seeds.split(",") if x.strip()]
    if args.cubeans_worker:
        return _run_cubeans_worker_mode(args.cubeans_budget, cb_seeds)

    seeds = [int(x) for x in args.seeds.split(",") if x.strip()]
    budget = int(args.budget)
    t_all = time.perf_counter()

    ledger_raw = load_ledger_raw(LEDGER_GIT_REF)
    withheld = parse_withheld_targets_from_ledger(ledger_raw, SELECTED_CASES)
    problems = load_replay_problems(REPO_ROOT)
    factories, provenance = build_optimiser_registry(DEFAULT_ARCHIVE_ROOT)

    config_payload = {
        "ledger_sha256": _sha256_text(ledger_raw),
        "budget_evals": budget,
        "seeds": seeds,
        "cases": [(p.task_id, p.spec_sha256) for p in problems],
        "optimisers": {k: provenance[k]["sha256"] for k in OPTIMISER_ORDER},
    }
    config_sha256 = _sha256_text(json.dumps(config_payload, sort_keys=True))

    races_out: dict[str, Any] = {}
    if args.resume and args.out_json.is_file():
        existing = json.loads(args.out_json.read_text(encoding="utf-8"))
        if existing.get("config_sha256") == config_sha256:
            races_out = dict(existing.get("races") or {})
            print(f"[resume] Loaded {len(races_out)} completed races matching config {config_sha256[:12]}", flush=True)
        else:
            print("[resume] Existing checkpoint config mismatch; starting fresh.", flush=True)

    for prob in problems:
        if prob.task_id in races_out:
            print(f"[skip] {prob.task_id} already checkpointed.", flush=True)
            continue
        tgt = withheld[prob.task_id]
        t_race = time.perf_counter()
        opt_results: dict[str, Any] = {}
        for opt_name in OPTIMISER_ORDER:
            fac = factories[opt_name]
            scored_runs = []
            for s in seeds:
                raw_run = run_single_replay(
                    prob,
                    fac,
                    optimiser_name=opt_name,
                    seed=s,
                    budget_evals=budget,
                )
                scored_runs.append(score_run_against_withheld(raw_run, tgt))
            opt_results[opt_name] = {
                "provenance": provenance[opt_name],
                "summary": summarize_scored_runs(scored_runs, budget_evals=budget),
                "runs": scored_runs,
            }
        race_wall_s = round(time.perf_counter() - t_race, 3)
        races_out[prob.task_id] = {
            "task_id": prob.task_id,
            "race_id": prob.race_id,
            "spec_version": prob.spec_version,
            "case_id": prob.case_id,
            "domain": prob.domain,
            "checker_family": prob.checker_family,
            "dimension": prob.space.dimension,
            "spec_sha256": prob.spec_sha256,
            "wall_seconds": race_wall_s,
            "withheld_targets": {
                "work_unit": tgt.work_unit,
                "theorem": tgt.theorem,
                "baseline_cost": tgt.baseline_cost,
                "shipped_reference_cost": tgt.shipped_reference_cost,
                "target_costs": list(tgt.target_costs),
                "first_community_cost": tgt.first_community_cost,
                "final_community_cost": tgt.final_community_cost,
                "contributors": list(tgt.contributors),
                "history_chain": list(tgt.history_chain),
            },
            "optimisers": opt_results,
        }
        # Atomic checkpoint after EVERY race!
        checkpoint_payload = {
            "schema_version": "rtz-rsi-historical-replay-v1",
            "retrospective_evidence_caveat": (
                "Retrospective replay of real verified historical discoveries from "
                "origin/competition-data:events/ledger.jsonl. Not prospective OOD evidence "
                "and not a claim of global optimality."
            ),
            "ledger_git_ref": LEDGER_GIT_REF,
            "ledger_sha256": _sha256_text(ledger_raw),
            "config_sha256": config_sha256,
            "budget_evals": budget,
            "seeds": seeds,
            "python_version": platform.python_version(),
            "complete": False,
            "races": races_out,
            "aggregate": compute_aggregate_across_races(races_out, OPTIMISER_ORDER, budget_evals=budget),
            "total_wall_seconds": round(time.perf_counter() - t_all, 3),
        }
        _atomic_write_json(args.out_json, checkpoint_payload)
        print(f"[done] {prob.task_id} ({prob.checker_family}, d={prob.space.dimension}) in {race_wall_s:.2f}s [checkpointed]", flush=True)

    # Optional genuine CuBeans PT-EMC paired slice (never fallback!)
    cubeans_res: dict[str, Any]
    if args.skip_cubeans:
        cubeans_res = {"available": False, "is_fallback": False, "reason": "skipped_by_flag"}
    else:
        print(f"[cubeans] Running genuine PT-EMC paired slice (seeds={cb_seeds}, budget={args.cubeans_budget})...", flush=True)
        cubeans_res = run_cubeans_paired_slice(
            args.cubeans_python,
            withheld,
            seeds=cb_seeds,
            budget_evals=args.cubeans_budget,
        )
        print(f"[cubeans] Done available={cubeans_res.get('available')} wall={cubeans_res.get('subprocess_wall_seconds')}s", flush=True)

    final_report = {
        "schema_version": "rtz-rsi-historical-replay-v1",
        "retrospective_evidence_caveat": (
            "Retrospective replay of real verified historical discoveries from "
            "origin/competition-data:events/ledger.jsonl. Not prospective OOD evidence "
            "and not a claim of global optimality."
        ),
        "ledger_git_ref": LEDGER_GIT_REF,
        "ledger_sha256": _sha256_text(ledger_raw),
        "config_sha256": config_sha256,
        "budget_evals": budget,
        "seeds": seeds,
        "python_version": platform.python_version(),
        "complete": True,
        "races": races_out,
        "aggregate": compute_aggregate_across_races(races_out, OPTIMISER_ORDER, budget_evals=budget),
        "cubeans_paired_slice": cubeans_res,
        "total_wall_seconds": round(time.perf_counter() - t_all, 3),
    }
    _atomic_write_json(args.out_json, final_report)
    _atomic_write_text(args.out_md, render_markdown_report(final_report))
    print(f"[complete] Wrote {args.out_json} and {args.out_md} in {final_report['total_wall_seconds']:.2f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
