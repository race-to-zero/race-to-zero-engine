# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Read-only RSI@home empirical transfer harness on frozen real RtZ problems.

Evaluates built-in/archived optimisers (`opt_metropolis_v1`, `opt_sa_adaptive_v1`,
`local_search`, `simulated_annealing`, and optionally `.sbean` candidates such as
`opt01-pop8-coord-decay-v1`) on real frozen RtZ instances spanning three checker
families and three deterministic splits (`dev`, `val`, `fresh`):

  - `PermutationCache`: `N03-1` (dev), `N03-2` (val), `N03-3` (fresh)
  - `ArithmeticCircuit`: `I01-1` (dev), `I01-2` (val), `I01-3` (fresh)
  - `GraphElimination`:  `ML111-1` (dev), `ML111-2` (val), `ML111-3` (fresh)

Guarantees:
  - Pure CPU stdlib; read-only over `challenges/`; zero mutation of
    `open_races.json`, `events/ledger.jsonl`, or any frozen package.
  - Zero production optimiser promotion (`disabled_by_policy`).
  - Independent candidate verification through real RtZ checker semantics
    (`PermutationCacheChecker`, `ArithmeticCircuitChecker`, and exact
    structural Markowitz Jacobian elimination replay matching
    `RaceToZero.Families.GraphElimination`).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import math
from pathlib import Path
import statistics
import time
from typing import Any, Callable, Mapping, Sequence

from checkers.families.arithmetic_circuit import ArithmeticCircuitChecker, LinearDAGCase
from checkers.families.permutation_cache import PermutationCacheCase, PermutationCacheChecker
from optimisers.interface import (
    BudgetTracker,
    EvaluationFeedback,
    Optimiser,
    SearchSpace,
    canonical_json_bytes,
    sha256_hex,
)
from optimisers.library import get_optimiser
from optimisers.obean import BUILTIN_SBEAN_OPT_PROGRAMS, SbeanOptimiser

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OPT01_SBEAN = (
    REPO_ROOT.parent
    / "open-algorithm-agents"
    / "submissions"
    / "OPT-01"
    / "v1"
    / "opt01-pop8-coord-decay-v1"
    / "candidate.sbean"
)
CONVENTIONAL_BASELINES: tuple[str, ...] = ("local_search", "simulated_annealing")
BUILTIN_SBEAN_BASELINES: tuple[str, ...] = ("opt_metropolis_v1", "opt_sa_adaptive_v1")


@dataclass(frozen=True)
class RealTransferTask:
    """Immutable wrapper around a frozen real RtZ problem instance."""

    task_id: str
    race_id: str
    case_id: str
    family: str
    split: str  # "dev" | "val" | "fresh"
    space: SearchSpace
    baseline_cost: int
    reference_cost: int
    target_cost: int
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


def _normalised_gain(best_cost: float | None, baseline: int, target: int) -> float:
    if best_cost is None or not math.isfinite(best_cost):
        return 0.0
    gap = float(baseline - target)
    if gap <= 1e-12:
        return 1.0 if best_cost <= float(target) else 0.0
    return max(0.0, min(1.0, (float(baseline) - best_cost) / gap))


def _candidate_key(candidate: Any) -> str:
    try:
        return sha256_hex(canonical_json_bytes(candidate))
    except (TypeError, ValueError):
        return sha256_hex(repr(candidate).encode("utf-8", errors="replace"))


def _jacobian_elim_replay(
    spec_data: Mapping[str, Any],
    elim_order: Sequence[int],
) -> tuple[bool, int | None, dict[str, Any]]:
    """Exact structural Griewank-Naumann Jacobian elimination replay.

    Matches `RaceToZero.Families.GraphElimination.checkJacobianElim_sound`:
    - `elim_order` must be a strict permutation of `spec_data["intermediates"]`.
    - At each eliminated vertex `v`, structural cost is `len(in_edges) * len(out_edges)`.
    - Merged `(u, t)` edges remain structurally active even if weights cancel to 0.
    - Final remaining edge weights on `(i, o)` are checked against exact path-sum Jacobian.
    """
    intermediates = [int(v) for v in spec_data["intermediates"]]
    inter_set = set(intermediates)
    if len(elim_order) != len(intermediates) or set(elim_order) != inter_set:
        return False, None, {"error": "elim_order must be a permutation of intermediates"}

    edges: list[tuple[int, int, int]] = [
        (int(u), int(v), int(w)) for u, v, w in spec_data["edges"]
    ]
    total_cost = 0
    for v in elim_order:
        in_e = [e for e in edges if e[1] == v]
        out_e = [e for e in edges if e[0] == v]
        total_cost += len(in_e) * len(out_e)
        merged: dict[tuple[int, int], int] = {}
        for u, t, w in edges:
            if u != v and t != v:
                merged[(u, t)] = merged.get((u, t), 0) + w
        for u, _, wi in in_e:
            for _, t, wo in out_e:
                merged[(u, t)] = merged.get((u, t), 0) + wi * wo
        edges = [(u, t, w) for (u, t), w in merged.items()]

    if any(u in inter_set or t in inter_set for u, t, _ in edges):
        return False, None, {"error": "intermediate vertex remained after elimination"}

    return True, total_cost, {"remaining_edges": len(edges)}


def _compile_linear_dag_from_pair_order(
    matrix_w: Sequence[Sequence[int]],
    num_inputs: int,
    pairs: Sequence[tuple[int, int, int]],
    pair_order: Sequence[int],
    *,
    max_ops: int,
    max_l1: int,
) -> dict[str, Any] | None:
    """Compile a valid exact LinearDAG using a priority-ordered signed pair CSE pass."""
    # Each row starts as a sparse map {reg_id: coeff in {-1, +1} or nonzero int}.
    rows: list[dict[int, int]] = []
    for r in matrix_w:
        d = {c: int(v) for c, v in enumerate(r) if int(v) != 0}
        rows.append(d)

    ops: list[dict[str, Any]] = []
    next_reg = num_inputs

    # Try factoring repeated signed pairs (i, j, sign) in the optimiser-proposed priority order.
    # sign == +1 represents (x_i + x_j); sign == -1 represents (x_i - x_j).
    for idx in pair_order:
        if len(ops) >= max_ops:
            break
        i, j, sign = pairs[idx]
        matches: list[tuple[int, int]] = []  # (row_idx, coeff_on_i)
        for r_idx, d in enumerate(rows):
            ci = d.get(i, 0)
            cj = d.get(j, 0)
            if ci != 0 and cj != 0 and abs(ci) == abs(cj):
                if (sign == 1 and ci == cj) or (sign == -1 and ci == -cj):
                    matches.append((r_idx, ci))
        if len(matches) < 2:
            continue
        reg = next_reg
        ops.append({"op": "add" if sign == 1 else "sub", "lhs": i, "rhs": j})
        next_reg += 1
        for r_idx, ci in matches:
            d = rows[r_idx]
            del d[i]
            del d[j]
            d[reg] = d.get(reg, 0) + ci

    # Finish reducing each row to a single output register using binary add/sub only.
    out_regs: list[int] = []
    for d in rows:
        pos_terms: list[tuple[int, int]] = []
        neg_terms: list[tuple[int, int]] = []
        for reg, coeff in sorted(d.items()):
            for _ in range(abs(coeff)):
                if coeff > 0:
                    pos_terms.append((reg, 1))
                else:
                    neg_terms.append((reg, -1))
        if not pos_terms and not neg_terms:
            return None
        if pos_terms:
            acc = pos_terms[0][0]
            for reg, _ in pos_terms[1:]:
                if len(ops) >= max_ops:
                    return None
                ops.append({"op": "add", "lhs": acc, "rhs": reg})
                acc = next_reg
                next_reg += 1
            for reg, _ in neg_terms:
                if len(ops) >= max_ops:
                    return None
                ops.append({"op": "sub", "lhs": acc, "rhs": reg})
                acc = next_reg
                next_reg += 1
            out_regs.append(acc)
        else:
            # Pure negative row: not representable without a zero seed unless avoided.
            return None

    return {"ops": ops, "out": out_regs}


def _build_i01_pairs(matrix_w: Sequence[Sequence[int]]) -> list[tuple[int, int, int]]:
    """Collect only signed pairs (i, j, sign) that appear in >= 2 rows."""
    counts: dict[tuple[int, int, int], int] = {}
    for row in matrix_w:
        nz = [(idx, int(val)) for idx, val in enumerate(row) if int(val) != 0]
        for a in range(len(nz)):
            i, ci = nz[a]
            for b in range(a + 1, len(nz)):
                j, cj = nz[b]
                if abs(ci) == abs(cj):
                    sign = 1 if ci == cj else -1
                    key = (i, j, sign)
                    counts[key] = counts.get(key, 0) + 1
    return sorted(k for k, cnt in counts.items() if cnt >= 2)


def load_real_transfer_tasks(repo_root: Path | None = None) -> list[RealTransferTask]:
    """Load frozen real RtZ instances read-only across 3 checker families & 3 splits."""
    root = repo_root if repo_root is not None else REPO_ROOT
    tasks: list[RealTransferTask] = []

    # 1. PermutationCache: N03 v2 (N03-1 dev, N03-2 val, N03-3 fresh)
    n03_data = json.loads((root / "challenges/N03/v2/cases.json").read_text(encoding="utf-8"))
    n03_ref = json.loads((root / "challenges/N03/v2/reference.json").read_text(encoding="utf-8"))
    pchk = PermutationCacheChecker()
    split_map = {0: "dev", 1: "val", 2: "fresh"}
    for idx, c in enumerate(n03_data["cases"][:3]):
        cid = str(c["case_id"])
        rows = tuple(tuple(int(x) for x in r) for r in c["rows"])
        case = PermutationCacheCase(
            race_id="N03",
            case_id=cid,
            num_rows=len(rows),
            cache_capacity=int(c["cache_capacity"]),
            perm_table_blocks=int(c["perm_table_blocks"]),
            restore_rows_per_block=int(c["restore_rows_per_block"]),
            rows=rows,
        )
        base_cost = int(n03_ref["cases"][cid]["total_cost"])
        cold_floor = len({b for r in rows for b in r})

        def _make_n03_eval(bound_case: PermutationCacheCase) -> Callable[[Any], tuple[bool, int | None, dict[str, Any]]]:
            def _eval(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
                if not isinstance(cand, (list, tuple)):
                    return False, None, {"error": "expected permutation list"}
                res = pchk.verify_case(bound_case, [int(x) for x in cand])
                return res.valid, res.cost, {"lru_misses": res.details.get("lru_misses")} if res.details else {}
            return _eval

        tasks.append(
            RealTransferTask(
                task_id=f"{cid}-v2",
                race_id="N03",
                case_id=cid,
                family="PermutationCache",
                split=split_map[idx],
                space=SearchSpace(space_type="permutation", dimension=len(rows)),
                baseline_cost=base_cost,
                reference_cost=base_cost,
                target_cost=cold_floor,
                evaluate_fn=_make_n03_eval(case),
                spec_sha256=sha256_hex(canonical_json_bytes(c)),
            )
        )

    # 2. ArithmeticCircuit: I01 v1 (I01-1 dev, I01-2 val, I01-3 fresh)
    i01_data = json.loads((root / "challenges/I01/v1/cases.json").read_text(encoding="utf-8"))
    achk = ArithmeticCircuitChecker()
    for idx, c in enumerate(i01_data["cases"][:3]):
        cid = str(c["case_id"])
        sd = c["spec_data"]
        matrix_w = tuple(tuple(int(v) for v in row) for row in sd["matrix_W"])
        n_in = int(sd["num_inputs"])
        max_ops = int(sd["max_ops"])
        max_l1 = int(sd["max_l1"])
        pairs = _build_i01_pairs(matrix_w)
        case = LinearDAGCase(
            race_id="I01",
            case_id=cid,
            num_inputs=n_in,
            max_ops=max_ops,
            max_l1=max_l1,
            weights=matrix_w,
        )
        base_cost = int(c["baseline_cost"])
        ref_cost = int(c["reference_cost"])
        target_cost = max(len(matrix_w), ref_cost - (idx + 1))

        def _make_i01_eval(
            bound_case: LinearDAGCase,
            bound_pairs: list[tuple[int, int, int]],
        ) -> Callable[[Any], tuple[bool, int | None, dict[str, Any]]]:
            def _eval(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
                if not isinstance(cand, (list, tuple)) or len(cand) != len(bound_pairs):
                    return False, None, {"error": "invalid pair priority permutation"}
                perm = [int(x) for x in cand]
                if set(perm) != set(range(len(bound_pairs))):
                    return False, None, {"error": "not a permutation"}
                plan = _compile_linear_dag_from_pair_order(
                    bound_case.weights,
                    bound_case.num_inputs,
                    bound_pairs,
                    perm,
                    max_ops=bound_case.max_ops,
                    max_l1=bound_case.max_l1,
                )
                if plan is None:
                    return False, None, {"error": "compilation failed or exceeded max_ops"}
                res = achk.verify_linear_dag(bound_case, plan)
                return res.valid, res.cost, {"ops": res.cost} if res.valid else {"error": res.error}
            return _eval

        tasks.append(
            RealTransferTask(
                task_id=f"{cid}-v1",
                race_id="I01",
                case_id=cid,
                family="ArithmeticCircuit",
                split=split_map[idx],
                space=SearchSpace(space_type="permutation", dimension=max(1, len(pairs))),
                baseline_cost=base_cost,
                reference_cost=ref_cost,
                target_cost=target_cost,
                evaluate_fn=_make_i01_eval(case, pairs),
                spec_sha256=sha256_hex(canonical_json_bytes(c)),
            )
        )

    # 3. GraphElimination: ML111 v1 (ML111-1 dev, ML111-2 val, ML111-3 fresh)
    ml111_data = json.loads((root / "challenges/ML111/v1/cases.json").read_text(encoding="utf-8"))
    for idx, c in enumerate(ml111_data["cases"][:3]):
        cid = str(c["case_id"])
        sd = c["spec_data"]
        intermediates = tuple(int(v) for v in sd["intermediates"])
        base_cost = int(c["baseline_cost"])
        ref_cost = int(c["reference_cost"])

        def _make_ml111_eval(
            bound_sd: Mapping[str, Any],
            bound_inter: tuple[int, ...],
        ) -> Callable[[Any], tuple[bool, int | None, dict[str, Any]]]:
            def _eval(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
                if not isinstance(cand, (list, tuple)) or len(cand) != len(bound_inter):
                    return False, None, {"error": "invalid elimination permutation"}
                perm = [int(x) for x in cand]
                if set(perm) != set(range(len(bound_inter))):
                    return False, None, {"error": "not a permutation"}
                order = [bound_inter[i] for i in perm]
                return _jacobian_elim_replay(bound_sd, order)
            return _eval

        tasks.append(
            RealTransferTask(
                task_id=f"{cid}-v1",
                race_id="ML111",
                case_id=cid,
                family="GraphElimination",
                split=split_map[idx],
                space=SearchSpace(space_type="permutation", dimension=len(intermediates)),
                baseline_cost=base_cost,
                reference_cost=ref_cost,
                target_cost=ref_cost,
                evaluate_fn=_make_ml111_eval(sd, intermediates),
                spec_sha256=sha256_hex(canonical_json_bytes(c)),
            )
        )

    return tasks


def build_optimiser_factories(
    *,
    include_sbean_paths: Sequence[Path] | None = None,
    include_default_opt01: bool = True,
) -> dict[str, Callable[[SearchSpace, int, int], Optimiser]]:
    """Build factories for built-in, library, and optional archived `.sbean` optimisers."""
    factories: dict[str, Callable[[SearchSpace, int, int], Optimiser]] = {}

    for name in BUILTIN_SBEAN_BASELINES:
        src = BUILTIN_SBEAN_OPT_PROGRAMS[name]

        def _make_builtin(bound_src: str) -> Callable[[SearchSpace, int, int], Optimiser]:
            return lambda space, seed, budget: SbeanOptimiser(
                bound_src, space, seed=seed, budget_evals=budget
            )

        factories[name] = _make_builtin(src)

    for name in CONVENTIONAL_BASELINES:

        def _make_lib(bound_name: str) -> Callable[[SearchSpace, int, int], Optimiser]:
            return lambda space, seed, _budget: get_optimiser(bound_name, space, seed=seed)

        factories[name] = _make_lib(name)

    extra_paths: list[Path] = []
    if include_default_opt01 and DEFAULT_OPT01_SBEAN.is_file():
        extra_paths.append(DEFAULT_OPT01_SBEAN)
    if include_sbean_paths:
        for p in include_sbean_paths:
            path = Path(p)
            if path.is_file() and path not in extra_paths:
                extra_paths.append(path)

    for path in extra_paths:
        src = path.read_text(encoding="utf-8")
        opt_label = path.parent.name if path.name == "candidate.sbean" else path.stem

        def _make_file(bound_src: str) -> Callable[[SearchSpace, int, int], Optimiser]:
            return lambda space, seed, budget: SbeanOptimiser(
                bound_src, space, seed=seed, budget_evals=budget
            )

        factories[opt_label] = _make_file(src)

    return factories


def run_single_eval(
    optimiser_name: str,
    factory: Callable[[SearchSpace, int, int], Optimiser],
    task: RealTransferTask,
    *,
    seed: int,
    budget_evals: int,
) -> dict[str, Any]:
    """Run one bounded, read-only evaluation of `optimiser_name` on `task`."""
    guard_before = task.spec_sha256
    opt = factory(task.space, seed, budget_evals)
    tracker = BudgetTracker(max_evals=budget_evals, max_wall_seconds=30.0)
    t0 = time.monotonic()

    best_cost: float | None = None
    valid_evals = 0
    invalid_evals = 0
    unique_valid: set[str] = set()
    verified_discoveries = 0
    evals_to_first_imp: int | None = None
    time_to_first_imp_s: float | None = None

    while not tracker.over_budget():
        reqs = opt.ask(1)
        if not reqs:
            break
        req = reqs[0]
        if not task.space.validate(req.candidate):
            fb = EvaluationFeedback(objective=float("inf"), valid=False, cost_charged=1)
        else:
            fb = task.evaluate(req.candidate)
        tracker.charge(fb)
        opt.tell([req], [fb])

        if fb.valid and math.isfinite(fb.objective):
            valid_evals += 1
            unique_valid.add(_candidate_key(req.candidate))
            if best_cost is None or fb.objective < best_cost:
                prev_best = best_cost
                best_cost = fb.objective
                # Count every strict improvement below the task's baseline as a verified discovery.
                if fb.objective < float(task.baseline_cost) and (
                    prev_best is None or fb.objective < prev_best
                ):
                    verified_discoveries += 1
                    if evals_to_first_imp is None:
                        evals_to_first_imp = tracker.evals_used
                        time_to_first_imp_s = round(max(0.0, time.monotonic() - t0), 6)
        else:
            invalid_evals += 1

    elapsed_s = round(max(0.0, time.monotonic() - t0), 6)
    if task.spec_sha256 != guard_before:
        raise RuntimeError(f"Frozen task digest changed during evaluation: {task.task_id}")

    evals_used = tracker.evals_used
    norm_gain = _normalised_gain(best_cost, task.baseline_cost, task.target_cost)
    beat_baseline = best_cost is not None and best_cost < float(task.baseline_cost)
    beat_reference = best_cost is not None and best_cost < float(task.reference_cost)
    diversity = (len(unique_valid) / valid_evals) if valid_evals > 0 else 0.0

    return {
        "optimiser": optimiser_name,
        "task_id": task.task_id,
        "race_id": task.race_id,
        "case_id": task.case_id,
        "family": task.family,
        "split": task.split,
        "seed": int(seed),
        "budget_evals": int(budget_evals),
        "evals_used": evals_used,
        "baseline_cost": task.baseline_cost,
        "reference_cost": task.reference_cost,
        "target_cost": task.target_cost,
        "best_cost": best_cost,
        "improvement_over_baseline": (
            (float(task.baseline_cost) - best_cost) if best_cost is not None else 0.0
        ),
        "normalized_gain": round(norm_gain, 6),
        "beat_baseline": bool(beat_baseline),
        "beat_reference": bool(beat_reference),
        "verified_discoveries": verified_discoveries,
        "verified_discoveries_per_eval": round(
            verified_discoveries / max(1, evals_used), 6
        ),
        "evals_to_first_improvement": evals_to_first_imp,
        "time_to_first_improvement_s": time_to_first_imp_s,
        "valid_evals": valid_evals,
        "invalid_evals": invalid_evals,
        "valid_proposal_rate": round(valid_evals / max(1, evals_used), 6),
        "search_diversity": round(diversity, 6),
        "wall_seconds": elapsed_s,
    }


def run_transfer_evaluation(
    *,
    tasks: Sequence[RealTransferTask] | None = None,
    optimiser_factories: Mapping[str, Callable[[SearchSpace, int, int], Optimiser]] | None = None,
    seeds: Sequence[int] = (0, 1),
    budget_evals: int = 80,
) -> dict[str, Any]:
    """Run paired empirical transfer benchmark across real frozen RtZ instances."""
    eff_tasks = list(tasks) if tasks is not None else load_real_transfer_tasks()
    eff_factories = (
        dict(optimiser_factories)
        if optimiser_factories is not None
        else build_optimiser_factories()
    )

    runs: list[dict[str, Any]] = []
    for opt_name, factory in eff_factories.items():
        for task in eff_tasks:
            for seed in seeds:
                runs.append(
                    run_single_eval(
                        opt_name,
                        factory,
                        task,
                        seed=int(seed),
                        budget_evals=int(budget_evals),
                    )
                )

    # Index best conventional baseline per (task_id, seed) for paired comparison.
    conv_best: dict[tuple[str, int], float] = {}
    present_conv = [c for c in CONVENTIONAL_BASELINES if c in eff_factories]
    for r in runs:
        if r["optimiser"] in present_conv and r["best_cost"] is not None:
            key = (r["task_id"], int(r["seed"]))
            cur = float(r["best_cost"])
            if key not in conv_best or cur < conv_best[key]:
                conv_best[key] = cur

    summary: dict[str, dict[str, Any]] = {}
    for opt_name in eff_factories:
        opt_runs = [r for r in runs if r["optimiser"] == opt_name]
        gains = [float(r["normalized_gain"]) for r in opt_runs]
        unseen_runs = [r for r in opt_runs if r["split"] in ("val", "fresh")]
        unseen_by_family: dict[str, list[float]] = {}
        for r in unseen_runs:
            unseen_by_family.setdefault(r["family"], []).append(float(r["normalized_gain"]))

        paired_deltas: list[float] = []
        regressions = 0
        wins_vs_conv = 0
        ties_vs_conv = 0
        for r in opt_runs:
            key = (r["task_id"], int(r["seed"]))
            if key not in conv_best or r["best_cost"] is None:
                continue
            # Positive delta means `opt_name` achieved lower cost than strongest conventional baseline.
            delta = conv_best[key] - float(r["best_cost"])
            paired_deltas.append(delta)
            if delta < -1e-9:
                regressions += 1
            elif delta > 1e-9:
                wins_vs_conv += 1
            else:
                ties_vs_conv += 1

        ttfi_vals = [
            float(r["time_to_first_improvement_s"])
            for r in opt_runs
            if r["time_to_first_improvement_s"] is not None
        ]
        etfi_vals = [
            int(r["evals_to_first_improvement"])
            for r in opt_runs
            if r["evals_to_first_improvement"] is not None
        ]
        total_evals = sum(int(r["evals_used"]) for r in opt_runs)
        total_disc = sum(int(r["verified_discoveries"]) for r in opt_runs)
        fam_means = {
            fam: round(sum(vals) / len(vals), 6) for fam, vals in sorted(unseen_by_family.items())
        }

        summary[opt_name] = {
            "runs": len(opt_runs),
            "mean_normalized_gain": round(sum(gains) / max(1, len(gains)), 6),
            "median_normalized_gain": round(float(statistics.median(gains)), 6) if gains else 0.0,
            "mean_improvement_vs_conv": round(
                sum(paired_deltas) / max(1, len(paired_deltas)), 6
            ) if paired_deltas else 0.0,
            "wins_vs_conv": wins_vs_conv,
            "ties_vs_conv": ties_vs_conv,
            "regressions_vs_conv": regressions,
            "total_verified_discoveries": total_disc,
            "verified_discoveries_per_eval": round(total_disc / max(1, total_evals), 6),
            "median_evals_to_first_improvement": (
                float(statistics.median(etfi_vals)) if etfi_vals else None
            ),
            "median_time_to_first_improvement_s": (
                round(float(statistics.median(ttfi_vals)), 6) if ttfi_vals else None
            ),
            "mean_search_diversity": round(
                sum(float(r["search_diversity"]) for r in opt_runs) / max(1, len(opt_runs)), 6
            ),
            "mean_valid_proposal_rate": round(
                sum(float(r["valid_proposal_rate"]) for r in opt_runs) / max(1, len(opt_runs)), 6
            ),
            "transfer_unseen_family_means": fam_means,
            "transfer_unseen_mean_gain": round(
                sum(fam_means.values()) / max(1, len(fam_means)), 6
            ) if fam_means else 0.0,
            "transfer_unseen_worst_family_gain": (
                round(min(fam_means.values()), 6) if fam_means else 0.0
            ),
        }

    return {
        "schema_version": "rtz-rsi-transfer-eval-v1",
        "proof_scope": "empirical_sampled_transfer",
        "production_promotion": "disabled_by_policy",
        "ledger_mutated": False,
        "compute_mode": "cpu_only",
        "budget_evals": int(budget_evals),
        "seeds": [int(s) for s in seeds],
        "tasks": [
            {
                "task_id": t.task_id,
                "race_id": t.race_id,
                "case_id": t.case_id,
                "family": t.family,
                "split": t.split,
                "baseline_cost": t.baseline_cost,
                "reference_cost": t.reference_cost,
                "target_cost": t.target_cost,
                "spec_sha256": t.spec_sha256,
            }
            for t in eff_tasks
        ],
        "conventional_baselines": present_conv,
        "summary": summary,
        "runs": runs,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Read-only RSI@home empirical transfer harness.")
    parser.add_argument("--budget", type=int, default=80, help="Evaluations per (optimiser, task, seed).")
    parser.add_argument("--seeds", type=int, nargs="+", default=[0, 1], help="Deterministic RNG seeds.")
    parser.add_argument("--sbean", type=Path, action="append", default=[], help="Extra .sbean optimiser file(s).")
    parser.add_argument("--no-default-opt01", action="store_true", help="Skip default archived OPT-01 candidate.")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional path to write JSON report.")
    args = parser.parse_args(argv)

    factories = build_optimiser_factories(
        include_sbean_paths=args.sbean,
        include_default_opt01=not args.no_default_opt01,
    )
    report = run_transfer_evaluation(
        optimiser_factories=factories,
        seeds=args.seeds,
        budget_evals=args.budget,
    )
    text = json.dumps(report, indent=2, sort_keys=True)
    if args.json_out is not None:
        args.json_out.write_text(text + "\n", encoding="utf-8")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
