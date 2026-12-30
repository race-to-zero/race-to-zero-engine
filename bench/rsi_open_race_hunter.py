# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Track B — Offline RSI-assisted discovery hunt against live RtZ incumbents.

Strictly read-only over `origin/competition-data:events/ledger.jsonl`, `challenges/`,
`optimisers/*.py`, `checkers/**`, and `open_races.json`.

Targets 6 live open cases with fast exact Python evaluators, `.sbean v2` emitters,
and real Lean 4.14.0 replay:
  - `ML111-v2-1`, `ML111-v2-2`, `ML111-v2-3` (`GraphElimination`, permutation of intermediates)
  - `N03-1`, `N03-2`, `N03-3` (`PermutationCache` v2, row visit permutation)

If ANY valid candidate strictly beats the live incumbent (or reference when no live
incumbent exists), it is lowered to `.sbean v2`, validated with
`checkers.bean.sbean.validate_sbean`, verified with real Lean 4.14.0 via
`checkers.replay.verify_sbean_bytes` (standard axioms only, zero sorry/native_decide),
and written with full provenance JSON into `/tmp/rsi_discoveries/<case_id>/`.
Never commits, pushes, or opens PRs.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import time
from typing import Any, Callable, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.bean import sbean as rtz_sbean
from checkers.families.permutation_cache import PermutationCacheCase, PermutationCacheChecker
from checkers.replay import verify_sbean_bytes
from optimisers import interface as iface
from optimisers import library as library_mod
from optimisers import obean as obean_mod

ARCHIVE_OPT_ROOT = REPO_ROOT.parent / "open-algorithm-agents" / "submissions"
OUT_ROOT = Path("/tmp/rsi_discoveries")
DEFAULT_REPORT_JSON = OUT_ROOT / "hunt_summary.json"
STANDARD_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _load_live_incumbents() -> dict[tuple[str, int, str], dict[str, Any]]:
    raw = subprocess.check_output(
        ["git", "show", "origin/competition-data:events/ledger.jsonl"],
        cwd=REPO_ROOT,
        text=True,
    )
    races: dict[tuple[str, int], dict[str, Any]] = {}
    best: dict[tuple[str, int, str], dict[str, Any]] = {}
    for line in raw.splitlines():
        if not line.strip():
            continue
        ev = json.loads(line)
        t = ev.get("type")
        if t == "race_registered":
            races[(str(ev["race_id"]), int(ev["spec_version"]))] = ev
        elif t == "plan_evaluated" and ev.get("proof_verified") and not ev.get("is_fixture"):
            rid = str(ev["race_id"])
            sv = int(ev["spec_version"])
            cc = ev.get("case_costs") or (
                {ev["case_id"]: ev["work_cost"]}
                if ev.get("case_id") and ev.get("work_cost") is not None
                else {}
            )
            for cid, cost in cc.items():
                key = (rid, sv, str(cid))
                if key not in best or int(cost) < int(best[key]["cost"]):
                    best[key] = {
                        "cost": int(cost),
                        "pr_number": ev.get("pr_number"),
                        "owner_handle": ev.get("owner_handle"),
                        "event_id": ev.get("event_id"),
                        "canonical_sbean_sha256": ev.get("canonical_sbean_sha256"),
                        "theorem": ev.get("theorem"),
                    }
    # Merge baseline/ref info
    for (rid, sv), reg in races.items():
        bls = reg.get("case_baselines", {})
        refs = reg.get("case_reference_costs", {})
        for cid, bl in bls.items():
            key = (rid, sv, str(cid))
            entry = best.setdefault(key, {"cost": None, "pr_number": None, "owner_handle": None, "event_id": None})
            entry["baseline_cost"] = int(bl)
            entry["reference_cost"] = int(refs[cid]) if cid in refs and refs[cid] is not None else None
    return best


class FastGraphElimEvaluator:
    """Exact structural Griewank-Naumann Jacobian elimination evaluator (fast int-indexed)."""

    def __init__(self, spec_data: Mapping[str, Any]) -> None:
        self.intermediates = [int(v) for v in spec_data["intermediates"]]
        self.inter_set = set(self.intermediates)
        self.n = len(self.intermediates)
        self.num_nodes = int(spec_data["num_nodes"])
        # Adjacency sets (structural: edge exists iff merged at least once, matching replay.py).
        self._in_init: list[list[int]] = [[] for _ in range(self.num_nodes)]
        self._out_init: list[list[int]] = [[] for _ in range(self.num_nodes)]
        for u, v, _w in spec_data["edges"]:
            ui, vi = int(u), int(v)
            if vi not in self._out_init[ui]:
                self._out_init[ui].append(vi)
            if ui not in self._in_init[vi]:
                self._in_init[vi].append(ui)
        self._cache: dict[tuple[int, ...], int] = {}

    def eval_order(self, order: Sequence[int]) -> int:
        key = tuple(int(x) for x in order)
        cached = self._cache.get(key)
        if cached is not None:
            return cached
        # Copy structural adjacency using Python sets (exact match to merged[(u,t)] key presence)
        in_adj = [set(s) for s in self._in_init]
        out_adj = [set(s) for s in self._out_init]
        total = 0
        for v in key:
            ins = in_adj[v]
            outs = out_adj[v]
            total += len(ins) * len(outs)
            if not ins and not outs:
                continue
            for u in ins:
                out_adj[u].discard(v)
                out_adj[u].update(outs)
            for t in outs:
                in_adj[t].discard(v)
                in_adj[t].update(ins)
            ins.clear()
            outs.clear()
        self._cache[key] = total
        return total

    def emit_sbean(self, case_id: str, order: Sequence[int], parent_sha: str | None = None) -> bytes:
        alg_name = case_id.lower().replace("-", "_")
        parent_str = parent_sha if parent_sha else "none"
        order_str = ", ".join(str(int(v)) for v in order)
        text = (
            f"#@sbean version=2\n"
            f"#@kind alg\n"
            f"#@race ML111\n"
            f"#@spec_version 2\n"
            f"#@case {case_id}\n"
            f"#@parent {parent_str}\n"
            f"alg {alg_name} {{\n"
            f"  graph_elim main(mode: jacobian) {{\n"
            f"    order [{order_str}];\n"
            f"  }}\n"
            f"}}\n"
        )
        return text.encode("utf-8")


class FastN03Evaluator:
    """Exact LRU cache simulation matching N03 v2 PermutationCacheChecker."""

    def __init__(self, case_doc: Mapping[str, Any]) -> None:
        self.case_id = str(case_doc["case_id"])
        self.rows: list[tuple[int, ...]] = [tuple(int(x) for x in r) for r in case_doc["rows"]]
        self.n = len(self.rows)
        self.cap = int(case_doc["cache_capacity"])
        self.ptb = int(case_doc.get("perm_table_blocks", 0))
        self.rpb = int(case_doc.get("restore_rows_per_block", 4))
        self.pcase = PermutationCacheCase(
            race_id="N03",
            case_id=self.case_id,
            num_rows=self.n,
            cache_capacity=self.cap,
            perm_table_blocks=self.ptb,
            restore_rows_per_block=self.rpb,
            rows=tuple(self.rows),
        )
        self.checker = PermutationCacheChecker()
        self._cache: dict[tuple[int, ...], int] = {}

    def eval_order(self, order: Sequence[int]) -> int:
        key = tuple(int(x) for x in order)
        cached = self._cache.get(key)
        if cached is not None:
            return cached
        cap = self.cap
        rows = self.rows
        cache: list[int] = []
        misses = 0
        displaced = 0
        for idx, r in enumerate(key):
            if r != idx:
                displaced += 1
            for block in rows[r]:
                try:
                    pos = cache.index(block)
                    if pos != 0:
                        del cache[pos]
                        cache.insert(0, block)
                except ValueError:
                    misses += 1
                    cache.insert(0, block)
                    if len(cache) > cap:
                        cache.pop()
        if displaced == 0:
            reord = 0
        else:
            reord = self.ptb + (displaced + self.rpb - 1) // self.rpb
        total = misses + reord
        self._cache[key] = total
        return total

    def emit_sbean(self, case_id: str, order: Sequence[int], parent_sha: str | None = None) -> bytes:
        alg_name = f"n03_{case_id.lower().replace('-', '_')}"
        parent_str = parent_sha if parent_sha else "none"
        order_str = ", ".join(str(int(v)) for v in order)
        text = (
            f"#@sbean version=2\n"
            f"#@kind alg\n"
            f"#@race N03\n"
            f"#@spec_version 2\n"
            f"#@case {case_id}\n"
            f"#@parent {parent_str}\n"
            f"alg {alg_name} {{\n"
            f"  perm row_order[{self.n}] = [{order_str}];\n"
            f"  schedule spmv_sched(rows: {self.n}) {{\n"
            f"    visit row_order;\n"
            f"    restore identity;\n"
            f"  }}\n"
            f"}}\n"
        )
        return text.encode("utf-8")


class FastLocalPermOptimiser(iface.Optimiser):
    """Focused cyclic / adaptive 1-coord swap & insertion optimiser for permutation discovery."""

    def __init__(self, space: iface.SearchSpace, *, seed: int, mode: str = "cyclic_1coord", budget: int = 1000) -> None:
        self.space = space
        self._rng = random.Random(seed)
        self._mode = mode
        self._budget = max(1, budget)
        self._n = max(2, int(space.dimension))
        self._cur: list[int] | None = None
        self._cur_obj = float("inf")
        self._best: list[int] | None = None
        self._best_obj = float("inf")
        self._cursor_i = 0
        self._cursor_j = 1
        self._step = 0
        self._win: list[bool] = []
        self._rate = 1.0 / self._n
        self._stale = 0

    def capabilities(self) -> iface.OptimiserCapabilities:
        return iface.OptimiserCapabilities(name=self._mode, supported_space_types=("permutation",))

    def state_dict(self) -> iface.OptimiserState:
        return iface.OptimiserState(
            step=self._step,
            rng_state=iface.rng_state_to_json(self._rng.getstate()),
            payload={"mode": self._mode, "cursor_i": self._cursor_i, "cursor_j": self._cursor_j, "rate": self._rate},
        )

    def load_state_dict(self, state: iface.OptimiserState) -> None:
        self._step = int(state.step)
        self._rng.setstate(iface.rng_state_from_json(state.rng_state))

    def ask(self, n: int = 1) -> list[iface.EvaluationRequest]:
        if self._cur is None:
            return [iface.EvaluationRequest(self.space.sample(self._rng), tag="init")]
        out = list(self._cur)
        if self._stale >= max(200, 4 * self._n):
            self._stale = 0
            # Kick from best with 3 swaps
            out = list(self._best) if self._best is not None else out
            for _ in range(3):
                a, b = self._rng.sample(range(self._n), 2)
                out[a], out[b] = out[b], out[a]
            return [iface.EvaluationRequest(out, tag="kick")]

        if self._mode == "cyclic_1coord":
            i = self._cursor_i
            j = self._cursor_j
            self._cursor_j += 1
            if self._cursor_j >= self._n:
                self._cursor_i = (self._cursor_i + 1) % (self._n - 1)
                self._cursor_j = self._cursor_i + 1
            if self._rng.random() < 0.75:
                out[i], out[j] = out[j], out[i]
            else:
                val = out.pop(i)
                out.insert(j, val)
        else:
            # adaptive_1coord: 1/5-rule between 1-swap, relocate, 2-opt reverse
            r = self._rng.random()
            if r < max(0.35, 1.0 - self._rate):
                a, b = self._rng.sample(range(self._n), 2)
                out[a], out[b] = out[b], out[a]
            elif r < 0.80:
                a, b = self._rng.sample(range(self._n), 2)
                val = out.pop(a)
                out.insert(b, val)
            else:
                a, b = sorted(self._rng.sample(range(self._n), 2))
                out[a : b + 1] = reversed(out[a : b + 1])
        return [iface.EvaluationRequest(out, tag=self._mode)]

    def tell(self, requests: Sequence[iface.EvaluationRequest], feedbacks: Sequence[iface.EvaluationFeedback]) -> None:
        for req, fb in zip(requests, feedbacks):
            self._step += 1
            if not fb.valid:
                continue
            obj = float(fb.objective)
            improved = obj < self._cur_obj
            if obj < self._best_obj:
                self._best_obj = obj
                self._best = list(req.candidate)
            if self._cur is None or obj <= self._cur_obj:
                if improved:
                    self._stale = 0
                else:
                    self._stale += 1
                self._cur = list(req.candidate)
                self._cur_obj = obj
            else:
                self._stale += 1
            self._win.append(improved)
            if len(self._win) >= 16:
                sr = sum(self._win) / len(self._win)
                self._rate = max(1.0 / self._n, min(0.5, self._rate * (1.25 if sr > 0.2 else 0.8)))
                self._win.clear()


def _load_sbean_opt(sub_id: str, race: str, ver: str) -> dict[str, Any]:
    p = ARCHIVE_OPT_ROOT / race / ver / sub_id / "candidate.sbean"
    raw = p.read_text(encoding="utf-8")
    prog = obean_mod.parse_optimiser_source(raw, allow_legacy_obean=False)
    return {
        "id": sub_id,
        "path": str(p),
        "raw_sha256": _sha256_bytes(raw.encode("utf-8")),
        "canonical_sha256": prog.sha256,
        "canonical_text": prog.canonical_text,
        "header": prog.header.to_dict(),
        "spec": copy.deepcopy(prog.spec),
    }


def _build_hunt_targets() -> list[dict[str, Any]]:
    live = _load_live_incumbents()
    targets: list[dict[str, Any]] = []

    ml111_doc = json.loads((REPO_ROOT / "challenges" / "ML111" / "v2" / "cases.json").read_text(encoding="utf-8"))
    for c in ml111_doc["cases"]:
        cid = c["case_id"]
        ev = FastGraphElimEvaluator(c["spec_data"])
        inc = live.get(("ML111", 2, cid), {})
        targets.append({
            "race_id": "ML111",
            "spec_version": 2,
            "case_id": cid,
            "family": "GraphElimination",
            "items": list(ev.intermediates),
            "baseline_cost": int(c["baseline_cost"]),
            "reference_cost": int(c["reference_cost"]),
            "live_incumbent": inc.get("cost"),
            "live_incumbent_meta": inc,
            "evaluator": ev,
        })

    n03_doc = json.loads((REPO_ROOT / "challenges" / "N03" / "v2" / "cases.json").read_text(encoding="utf-8"))
    for c in n03_doc["cases"]:
        cid = c["case_id"]
        ev = FastN03Evaluator(c)
        inc = live.get(("N03", 2, cid), {})
        targets.append({
            "race_id": "N03",
            "spec_version": 2,
            "case_id": cid,
            "family": "PermutationCache",
            "items": list(range(ev.n)),
            "baseline_cost": inc.get("baseline_cost"),
            "reference_cost": inc.get("reference_cost"),
            "live_incumbent": inc.get("cost"),
            "live_incumbent_meta": inc,
            "evaluator": ev,
        })
    return targets


def _verify_and_save_discovery(
    target: Mapping[str, Any],
    best_order: Sequence[int],
    best_cost: int,
    optimiser_name: str,
    seed: int,
    budget: int,
    wall_s: float,
    control_summary: Mapping[str, Any],
    opt_meta: Mapping[str, Any],
) -> dict[str, Any]:
    cid = target["case_id"]
    out_dir = OUT_ROOT / cid
    out_dir.mkdir(parents=True, exist_ok=True)
    parent_sha = target["live_incumbent_meta"].get("canonical_sbean_sha256")
    raw_bytes = target["evaluator"].emit_sbean(cid, best_order, parent_sha=parent_sha)

    # 1. Validate with checkers.bean.sbean.validate_sbean
    val_res = rtz_sbean.validate_sbean(raw_bytes)
    if not val_res.valid:
        return {"verified": False, "stage": "validate_sbean", "error": getattr(val_res, "errors", str(val_res))}

    # 2. Verify with REAL Lean 4.14.0
    t_lean = time.perf_counter()
    receipt = verify_sbean_bytes(raw_bytes)
    lean_s = round(time.perf_counter() - t_lean, 3)
    axioms = set(receipt.get("axioms") or [])
    axioms_ok = axioms.issubset(STANDARD_AXIOMS) and len(axioms) > 0
    accepted = bool(receipt.get("accepted"))
    lean_cost = receipt.get("cost")
    text_s = raw_bytes.decode("utf-8")
    no_sorry = ("sorry" not in text_s) and ("native_decide" not in text_s) and ("admit" not in text_s)

    if not (accepted and axioms_ok and no_sorry and lean_cost == best_cost):
        return {
            "verified": False,
            "stage": "lean_replay",
            "accepted": accepted,
            "lean_cost": lean_cost,
            "expected_cost": best_cost,
            "axioms": sorted(axioms),
            "error": receipt.get("error"),
            "lean_seconds": lean_s,
        }

    sbean_path = out_dir / "candidate.sbean"
    sbean_path.write_bytes(raw_bytes)
    prov = {
        "schema_version": "rtz-rsi-discovery-provenance-v1",
        "recorded_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "race_id": target["race_id"],
        "spec_version": target["spec_version"],
        "case_id": cid,
        "checker_family": target["family"],
        "contract_source": f"challenges/{target['race_id']}/v{target['spec_version']}/cases.json",
        "baseline_cost": target["baseline_cost"],
        "reference_cost": target["reference_cost"],
        "live_incumbent_cost": target["live_incumbent"],
        "live_incumbent_meta": target["live_incumbent_meta"],
        "candidate_cost": int(lean_cost),
        "strict_improvement_vs_live": (int(lean_cost) < int(target["live_incumbent"])) if target["live_incumbent"] is not None else None,
        "strict_improvement_vs_ref": (int(lean_cost) < int(target["reference_cost"])) if target["reference_cost"] is not None else None,
        "optimiser": {
            "name": optimiser_name,
            "meta": dict(opt_meta),
            "seed": seed,
            "budget_evals": budget,
            "search_wall_seconds": round(wall_s, 3),
        },
        "head_to_head_controls": dict(control_summary),
        "candidate_sbean_path": str(sbean_path),
        "candidate_raw_sha256": _sha256_bytes(raw_bytes),
        "lean_receipt": {
            "accepted": accepted,
            "cost": int(lean_cost),
            "theorem": receipt.get("theorem"),
            "axioms": sorted(axioms),
            "lean_version": receipt.get("lean_version"),
            "canonical_sbean_sha256": receipt.get("canonical_sbean_sha256"),
            "lowered_ir_sha256": receipt.get("lowered_ir_sha256"),
            "receipt_sha256": receipt.get("receipt_sha256"),
            "lean_seconds": lean_s,
            "no_sorry_or_native_decide": no_sorry,
        },
        "submission_status": "offline_only_not_submitted",
    }
    prov_path = out_dir / "provenance.json"
    prov_path.write_text(json.dumps(prov, indent=2) + "\n", encoding="utf-8")
    return {
        "verified": True,
        "cost": int(lean_cost),
        "theorem": receipt.get("theorem"),
        "axioms": sorted(axioms),
        "lean_seconds": lean_s,
        "sbean_path": str(sbean_path),
        "provenance_path": str(prov_path),
        "canonical_sbean_sha256": receipt.get("canonical_sbean_sha256"),
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Track B: Offline RSI-assisted live open-race hunter")
    ap.add_argument("--budget", type=int, default=1200)
    ap.add_argument("--seeds", type=int, default=2)
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    OUT_ROOT.mkdir(parents=True, exist_ok=True)
    pr1762 = _load_sbean_opt("opt03-elitist-lowrate-cos-v1", "OPT-03", "v1")
    pr1786 = _load_sbean_opt("opt01-pop8-coord-decay-v1", "OPT-01", "v1")
    targets = _build_hunt_targets()

    opt_meta = {
        "pr1762": {"canonical_sha256": pr1762["canonical_sha256"], "parent": pr1762["header"].get("parent"), "source": pr1762["path"]},
        "pr1786": {"canonical_sha256": pr1786["canonical_sha256"], "parent": pr1786["header"].get("parent"), "source": pr1786["path"]},
        "cyclic_1coord": {"canonical_sha256": None, "ancestry": "local_mechanism_derived_from_Track_A"},
        "adaptive_1coord": {"canonical_sha256": None, "ancestry": "local_mechanism_derived_from_Track_A"},
        "simulated_annealing": {"canonical_sha256": None, "ancestry": "optimisers.library.SimulatedAnnealingOptimiser"},
        "hill_climbing": {"canonical_sha256": None, "ancestry": "optimisers.library.HillClimbingOptimiser"},
        "uniform_random": {"canonical_sha256": None, "ancestry": "optimisers.library.UniformRandomOptimiser"},
    }

    summary: list[dict[str, Any]] = []
    discoveries: list[dict[str, Any]] = []
    seeds = tuple(range(args.seeds))

    for tgt in targets:
        cid = tgt["case_id"]
        items = tgt["items"]
        n = len(items)
        ev = tgt["evaluator"]
        # Matched budget across all 6 cases (fast inline exact evaluators make all 6 quick!)
        budget = args.budget
        space = iface.SearchSpace(space_type="permutation", dimension=n, metadata={"case_id": cid})

        def _make_opts() -> dict[str, Callable[[int], iface.Optimiser]]:
            return {
                "pr1762": lambda s: obean_mod.SbeanOptimiser(pr1762["canonical_text"], space, seed=s, budget_evals=budget),
                "pr1786": lambda s: obean_mod.SbeanOptimiser(pr1786["canonical_text"], space, seed=s, budget_evals=budget),
                "cyclic_1coord": lambda s: FastLocalPermOptimiser(space, seed=s, mode="cyclic_1coord", budget=budget),
                "adaptive_1coord": lambda s: FastLocalPermOptimiser(space, seed=s, mode="adaptive_1coord", budget=budget),
                "simulated_annealing": lambda s: library_mod.SimulatedAnnealingOptimiser(space, seed=s),
                "hill_climbing": lambda s: library_mod.HillClimbingOptimiser(space, seed=s),
                "uniform_random": lambda s: library_mod.UniformRandomOptimiser(space, seed=s),
            }

        opt_factories = _make_opts()
        per_opt: dict[str, dict[str, Any]] = {}
        global_best_cost: int | None = None
        global_best_order: list[int] | None = None
        global_best_opt: str = ""
        global_best_seed: int = 0
        global_best_wall: float = 0.0

        for opt_name, factory in opt_factories.items():
            seed_costs: list[int] = []
            opt_wall = 0.0
            opt_best_cost: int | None = None
            opt_best_order: list[int] | None = None
            opt_best_seed = 0
            for s in seeds:
                run_seed = 202600 + s
                opt = factory(run_seed)
                ts = time.perf_counter()
                best_c = None
                best_o = None
                for _ in range(budget):
                    req = opt.ask(1)[0]
                    perm = [items[i] for i in req.candidate]
                    cost = ev.eval_order(perm)
                    opt.tell([req], [iface.EvaluationFeedback(objective=float(cost), valid=True, cost_charged=1)])
                    if best_c is None or cost < best_c:
                        best_c = cost
                        best_o = list(perm)
                dt = time.perf_counter() - ts
                opt_wall += dt
                seed_costs.append(int(best_c))
                if opt_best_cost is None or best_c < opt_best_cost:
                    opt_best_cost = int(best_c)
                    opt_best_order = best_o
                    opt_best_seed = run_seed

            per_opt[opt_name] = {
                "best_cost": opt_best_cost,
                "mean_cost": round(sum(seed_costs) / len(seed_costs), 2),
                "seed_costs": seed_costs,
                "wall_seconds": round(opt_wall, 3),
                "budget_evals": budget,
            }
            if global_best_cost is None or opt_best_cost < global_best_cost:
                global_best_cost = opt_best_cost
                global_best_order = opt_best_order
                global_best_opt = opt_name
                global_best_seed = opt_best_seed
                global_best_wall = opt_wall

        live_c = tgt["live_incumbent"]
        ref_c = tgt["reference_cost"]
        target_to_beat = live_c if live_c is not None else ref_c
        beat_live = (live_c is not None and global_best_cost < live_c)
        beat_ref = (ref_c is not None and global_best_cost < ref_c)

        verify_info: dict[str, Any] | None = None
        if (beat_live or (live_c is None and beat_ref)) and global_best_order is not None:
            verify_info = _verify_and_save_discovery(
                tgt,
                global_best_order,
                int(global_best_cost),
                global_best_opt,
                global_best_seed,
                budget,
                global_best_wall,
                per_opt,
                opt_meta.get(global_best_opt, {}),
            )
            if verify_info.get("verified"):
                discoveries.append({
                    "case_id": cid,
                    "live_incumbent": live_c,
                    "reference_cost": ref_c,
                    "new_cost": verify_info["cost"],
                    "optimiser": global_best_opt,
                    "sbean_path": verify_info["sbean_path"],
                    "provenance_path": verify_info["provenance_path"],
                    "theorem": verify_info["theorem"],
                    "axioms": verify_info["axioms"],
                    "canonical_sbean_sha256": verify_info["canonical_sbean_sha256"],
                })

        row = {
            "case_id": cid,
            "race_id": tgt["race_id"],
            "spec_version": tgt["spec_version"],
            "family": tgt["family"],
            "dim": n,
            "budget_per_seed": budget,
            "baseline_cost": tgt["baseline_cost"],
            "reference_cost": ref_c,
            "live_incumbent": live_c,
            "live_incumbent_pr": tgt["live_incumbent_meta"].get("pr_number"),
            "best_found": global_best_cost,
            "best_opt": global_best_opt,
            "beat_live": beat_live,
            "beat_ref": beat_ref,
            "per_opt": per_opt,
            "verification": verify_info,
        }
        summary.append(row)
        status = "BEAT_LIVE!" if beat_live else ("BEAT_REF(NO_LIVE)!" if (live_c is None and beat_ref) else "no_beat")
        print(
            f"[{cid}] dim={n} b={budget} live={live_c} ref={ref_c} best={global_best_cost} ({global_best_opt}) -> {status}"
            + (f" [Lean verified={verify_info.get('verified')}]" if verify_info else "")
        )

    wall_total = round(time.perf_counter() - t0, 3)
    out_doc = {
        "schema_version": "rtz-rsi-hunt-summary-v1",
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "wall_seconds": wall_total,
        "seeds": list(seeds),
        "n_cases_hunted": len(targets),
        "n_discoveries_lean_verified": len(discoveries),
        "discoveries": discoveries,
        "cases": summary,
    }
    DEFAULT_REPORT_JSON.write_text(json.dumps(out_doc, indent=2) + "\n", encoding="utf-8")

    print(f"\nTrack B finished in {wall_total:.2f}s | verified discoveries: {len(discoveries)}")
    print(f"{'Case':<12} {'Live':>5} {'Ref':>5} {'1762':>5} {'1786':>5} {'Cyc1':>5} {'Adp1':>5} {'SA':>5} {'HC':>5} {'Rand':>5}")
    for r in summary:
        po = r["per_opt"]
        print(
            f"{r['case_id']:<12} {str(r['live_incumbent']):>5} {str(r['reference_cost']):>5} "
            f"{po['pr1762']['best_cost']:>5} {po['pr1786']['best_cost']:>5} "
            f"{po['cyclic_1coord']['best_cost']:>5} {po['adaptive_1coord']['best_cost']:>5} "
            f"{po['simulated_annealing']['best_cost']:>5} {po['hill_climbing']['best_cost']:>5} "
            f"{po['uniform_random']['best_cost']:>5}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
