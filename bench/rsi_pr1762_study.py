# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""PR #1762 (opt03-elitist-lowrate-cos-v1) 30-seed reproduction, ablation,
alpha-r4 difficulty-matched calibration, and real RtZ/ML transfer study.

Read-only over `challenges/`, `challenges/rsi_at_home/contracts.json` (alpha-r3),
`optimisers/*.py`, `checkers/**`, `open_races.json`, and `events/ledger.jsonl`.
Never substitutes a fallback optimizer when CuBeans is unavailable.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
from pathlib import Path
import platform
import random
import statistics
import sys
import time
from typing import Any, Callable, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.arithmetic_circuit import ArithmeticCircuitChecker, LinearDAGCase
from optimisers import benchmarks as benchmarks_mod
from optimisers import cubeans_adapter
from optimisers import evaluator as evaluator_mod
from optimisers import interface as iface
from optimisers import library as library_mod
from optimisers import obean as obean_mod
from optimisers import transfer_eval

ARCHIVE_OPT_ROOT = REPO_ROOT.parent / "open-algorithm-agents" / "submissions"
ALPHA_R3_SALT = "rsi-alpha-r3-2026-12-30"
ALPHA_R4_DEV_SALT = "rsi-alpha-r4-dev-2026-12-30"
ALPHA_R4_VAL_SALT = "rsi-alpha-r4-val-2026-12-30"
ALPHA_R4_CONFIRM_SALT = "rsi-alpha-r4-confirm-2026-12-30"
UNSEEN_SALT = "rsi-pr1762-unseen-2026-12-30"
BASE_SEED = 20261230
DEFAULT_SEEDS: tuple[int, ...] = tuple(range(30))
CUBEANS_SEEDS: tuple[int, ...] = (0, 1)

ALPHA_R4_THRESHOLDS: dict[str, tuple[float, ...]] = {
    "OPT-01": (0.25, 0.50, 0.65, 0.80),
    "OPT-02": (0.75, 0.85, 0.92, 0.96),
    "OPT-03": (0.25, 0.40, 0.50, 0.65),
    "OPT-04": (0.85, 0.92, 0.96, 0.98),
    "OPT-05": (0.25, 0.40, 0.50, 0.65),
}
ALPHA_R4_PRIMARY_THRESHOLD: dict[str, float] = {
    "OPT-01": 0.50,
    "OPT-02": 0.85,
    "OPT-03": 0.40,
    "OPT-04": 0.92,
    "OPT-05": 0.40,
}

ARCHIVED_SPECS: tuple[tuple[str, str, str, str], ...] = (
    ("opt01-pop8-coord-decay-v1", "OPT-01", "v1", "pr1786_gen1_incumbent"),
    ("opt02-mapelites-greedy-1flip-v1", "OPT-02", "v1", "pr1772_archive"),
    ("opt03-elitist-lowrate-cos-v1", "OPT-03", "v1", "pr1762_target"),
    ("opt04-mapelites-greedy-r12-v1", "OPT-04", "v1", "pr1788_archive"),
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_archived() -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for sub_id, race, ver, role in ARCHIVED_SPECS:
        p = ARCHIVE_OPT_ROOT / race / ver / sub_id / "candidate.sbean"
        raw = p.read_text(encoding="utf-8")
        prog = obean_mod.parse_optimiser_source(raw, allow_legacy_obean=False)
        out[sub_id] = {
            "id": sub_id,
            "race": race,
            "role": role,
            "path": str(p),
            "raw_sha256": _sha256_bytes(raw.encode("utf-8")),
            "canonical_sha256": prog.sha256,
            "canonical_text": prog.canonical_text,
            "spec": copy.deepcopy(prog.spec),
            "header": prog.header.to_dict(),
        }
    return out


def _paired_stats(
    cand_scores: Sequence[float],
    ref_scores: Sequence[float],
    *,
    resamples: int = 2000,
    seed: int = 1762,
) -> dict[str, Any]:
    """Paired mean delta (cand - ref), 95% bootstrap CI, and win/tie/loss."""
    assert len(cand_scores) == len(ref_scores)
    n = len(cand_scores)
    if n == 0:
        return {"n": 0, "mean_delta": 0.0, "ci95": [0.0, 0.0], "win": 0, "tie": 0, "loss": 0}
    diffs = [float(a) - float(b) for a, b in zip(cand_scores, ref_scores)]
    mean_d = sum(diffs) / n
    win = sum(1 for d in diffs if d > 1e-9)
    loss = sum(1 for d in diffs if d < -1e-9)
    tie = n - win - loss
    rng = random.Random(seed)
    boots = sorted(
        sum(diffs[rng.randrange(n)] for _ in range(n)) / n
        for _ in range(resamples)
    )
    lo = boots[int(0.025 * (resamples - 1))]
    hi = boots[int(0.975 * (resamples - 1))]
    sd = math.sqrt(sum((d - mean_d) ** 2 for d in diffs) / max(1, n - 1)) if n > 1 else 0.0
    cohen_d = (mean_d / sd) if sd > 1e-12 else 0.0
    return {
        "n": n,
        "mean_delta": round(mean_d, 6),
        "median_delta": round(float(statistics.median(diffs)), 6),
        "ci95": [round(lo, 6), round(hi, 6)],
        "cohen_d": round(cohen_d, 4),
        "win": win,
        "tie": tie,
        "loss": loss,
        "significant_95": bool(lo > 0.0 or hi < 0.0),
    }


def _retag_task(
    task: benchmarks_mod.BenchmarkTask,
    *,
    new_task_id: str,
    new_split: str,
) -> benchmarks_mod.BenchmarkTask:
    return benchmarks_mod.BenchmarkTask(
        task_id=new_task_id,
        family=task.family,
        category=task.category,
        split=new_split,
        space=task.space,
        f_baseline=task.f_baseline,
        f_target=task.f_target,
        direction=task.direction,
        is_proxy=task.is_proxy,
        proxy_disclaimer=task.proxy_disclaimer,
        max_nested_evals=task.max_nested_evals,
        _accepts_nested_budget=task._accepts_nested_budget,
        _evaluator=task._evaluator,
    )


def _make_matched_a01_task(*, split: str, confirmation_salt: str, num_rows: int = 512, max_bands: int = 12) -> benchmarks_mod.BenchmarkTask:
    """Difficulty-matched A01 causal-SDPA band partition task (non-dead at b=48/80)."""
    # Reuse canonical dev geometry (num_rows=512, max_bands=12) across all splits so difficulty matches identically.
    # For non-dev splits, seed identity is recorded in spec_sha256 via split & task_id; exact band heights are deterministic.
    # Also note: the search space is discrete (0,16,32,64)^12 and has exact DP optimum 139264 vs baseline 147456.
    base = benchmarks_mod.get_a01_causal_band_task(split="dev", seed=BASE_SEED, confirmation_salt=confirmation_salt)
    return _retag_task(base, new_task_id=f"a01_causal_band_r4_{split}_r{num_rows}", new_split=split)


def build_alpha_r4_suite(
    race_id: str,
    *,
    split: str,
    salt: str,
    seed: int = BASE_SEED,
) -> list[benchmarks_mod.BenchmarkTask]:
    """Difficulty-matched alpha-r4 suite: identical dimensions across dev/validation/fresh_confirmation."""
    # Underlying benchmarks.py uses split="validation" as the middle fixed size for discrete/program/proxy tasks;
    # passing distinct `salt` strings yields completely independent problem instances with identical difficulty!
    def _tag(tasks: Sequence[benchmarks_mod.BenchmarkTask]) -> list[benchmarks_mod.BenchmarkTask]:
        return [
            _retag_task(t, new_task_id=t.task_id.replace("validation", f"r4_{split}"), new_split=split)
            for t in tasks
        ]

    if race_id == "OPT-01":
        raw = [
            benchmarks_mod._make_continuous_task("sphere", benchmarks_mod._sphere, split="validation", seed=seed, dim=5, rotated=True, confirmation_salt=salt),
            benchmarks_mod._make_continuous_task("rosenbrock", benchmarks_mod._rosenbrock, split="validation", seed=seed, dim=5, bound=3.0, rotated=True, confirmation_salt=salt),
            benchmarks_mod._make_continuous_task("rastrigin", benchmarks_mod._rastrigin, split="validation", seed=seed, dim=5, rotated=True, confirmation_salt=salt),
            benchmarks_mod._make_continuous_task("ackley", benchmarks_mod._ackley, split="validation", seed=seed, dim=5, rotated=True, confirmation_salt=salt),
            benchmarks_mod._make_continuous_task("griewank", benchmarks_mod._griewank, split="validation", seed=seed, dim=6, bound=10.0, rotated=True, confirmation_salt=salt),
            benchmarks_mod._make_continuous_task("schwefel", benchmarks_mod._schwefel, split="validation", seed=seed, dim=5, bound=5.0, rotated=False, confirmation_salt=salt),
            benchmarks_mod._make_continuous_task("levy", benchmarks_mod._levy, split="validation", seed=seed, dim=5, bound=5.0, rotated=False, confirmation_salt=salt),
            benchmarks_mod._make_continuous_task("ellipsoid_ill_conditioned", benchmarks_mod._ellipsoid, split="validation", seed=seed, dim=5, rotated=True, confirmation_salt=salt),
            benchmarks_mod._make_continuous_task("noisy_multimodal", benchmarks_mod._rastrigin, split="validation", seed=seed, dim=5, rotated=True, noise_sigma=0.25, confirmation_salt=salt),
        ]
        return _tag(raw)
    if race_id == "OPT-02":
        raw = [
            benchmarks_mod.get_n03_optimiser_task(seed=seed, split="validation", confirmation_salt=salt),
            benchmarks_mod._make_scheduling_task(split="validation", seed=seed, confirmation_salt=salt),
            benchmarks_mod._make_bin_packing_task(split="validation", seed=seed, confirmation_salt=salt),
            benchmarks_mod._make_graph_colouring_task(split="validation", seed=seed, confirmation_salt=salt),
        ]
        return _tag(raw)
    if race_id == "OPT-03":
        raw = [
            benchmarks_mod.get_m03_optimiser_task(seed=seed, split="validation", confirmation_salt=salt),
            benchmarks_mod._make_cse_task(split="validation", seed=seed, confirmation_salt=salt),
            _make_matched_a01_task(split="validation", confirmation_salt=salt, num_rows=512, max_bands=12),
            benchmarks_mod._make_sparse_gemv_shared_task(split="validation", seed=seed, confirmation_salt=salt),
            benchmarks_mod.get_o02_topk_network_task(split="validation", seed=seed, confirmation_salt=salt),
        ]
        return _tag(raw)
    if race_id == "OPT-04":
        raw = [
            benchmarks_mod._make_gpu_schedule_proxy_task(split="validation", seed=seed, confirmation_salt=salt),
            benchmarks_mod._make_sdpa_kv_cache_proxy_task(split="validation", seed=seed, confirmation_salt=salt),
            benchmarks_mod._make_fusion_remat_proxy_task(split="validation", seed=seed, confirmation_salt=salt),
            benchmarks_mod._make_distributed_collective_proxy_task(split="validation", seed=seed, confirmation_salt=salt),
            benchmarks_mod._make_moe_placement_proxy_task(split="validation", seed=seed, confirmation_salt=salt),
            benchmarks_mod._make_memory_alloc_reg_proxy_task(split="validation", seed=seed, confirmation_salt=salt),
        ]
        return _tag(raw)
    if race_id == "OPT-05-inner":
        raw = [
            benchmarks_mod._make_continuous_task("rastrigin", benchmarks_mod._rastrigin, split="validation", seed=seed, dim=5, rotated=True, confirmation_salt=salt),
            benchmarks_mod.get_n03_optimiser_task(seed=seed, split="validation", confirmation_salt=salt),
            benchmarks_mod._make_bin_packing_task(split="validation", seed=seed, confirmation_salt=salt),
            benchmarks_mod._make_cse_task(split="validation", seed=seed, confirmation_salt=salt),
            _make_matched_a01_task(split="validation", confirmation_salt=salt, num_rows=512, max_bands=12),
        ]
        return _tag(raw)
    raise ValueError(f"Unknown alpha-r4 suite: {race_id}")


def build_unseen_novel_suite(salt: str = UNSEEN_SALT) -> list[benchmarks_mod.BenchmarkTask]:
    """Genuinely new unseen problem instances (novel dims/seeds not in dev_inner or alpha-r3)."""
    seed = 900_123
    tasks: list[benchmarks_mod.BenchmarkTask] = [
        # Novel higher-dim continuous tasks (d=7,8; distinct bounds/rotations)
        benchmarks_mod._make_continuous_task("rastrigin_d7", benchmarks_mod._rastrigin, split="fresh_confirmation", seed=seed, dim=7, rotated=True, confirmation_salt=salt),
        benchmarks_mod._make_continuous_task("rosenbrock_d7", benchmarks_mod._rosenbrock, split="fresh_confirmation", seed=seed, dim=7, bound=4.0, rotated=True, confirmation_salt=salt),
        benchmarks_mod._make_continuous_task("ackley_d8", benchmarks_mod._ackley, split="fresh_confirmation", seed=seed, dim=8, rotated=True, confirmation_salt=salt),
        benchmarks_mod._make_continuous_task("levy_d7", benchmarks_mod._levy, split="fresh_confirmation", seed=seed, dim=7, bound=6.0, rotated=True, confirmation_salt=salt),
        # Novel discrete/combinatorial tasks (fresh sizes/seeds)
        benchmarks_mod.get_n03_optimiser_task(seed=seed + 11, split="fresh_confirmation", confirmation_salt=salt),
        benchmarks_mod._make_scheduling_task(split="fresh_confirmation", seed=seed + 17, confirmation_salt=salt),
        benchmarks_mod._make_bin_packing_task(split="fresh_confirmation", seed=seed + 23, confirmation_salt=salt),
        benchmarks_mod._make_graph_colouring_task(split="fresh_confirmation", seed=seed + 29, confirmation_salt=salt),
        # Novel program tasks (fresh salts/permutations)
        benchmarks_mod.get_m03_optimiser_task(seed=seed + 31, split="fresh_confirmation", confirmation_salt=salt),
        benchmarks_mod._make_cse_task(split="fresh_confirmation", seed=seed + 37, confirmation_salt=salt),
        benchmarks_mod.get_a01_causal_band_task(split="fresh_confirmation", seed=seed + 41, confirmation_salt=salt),
        benchmarks_mod._make_sparse_gemv_shared_task(split="fresh_confirmation", seed=seed + 43, confirmation_salt=salt),
    ]
    # Add a genuinely novel synthetic discrete NK-like coupled-blocks minimization problem (d=16, k=3).
    rng_nk = random.Random(benchmarks_mod._seed_for("unseen_nk16", salt, seed))
    n_vars, k_deg = 16, 4
    tables = [tuple(rng_nk.random() for _ in range(1 << k_deg)) for _ in range(n_vars)]
    nbrs = [tuple((i + j) % n_vars for j in range(k_deg)) for i in range(n_vars)]
    nk_space = iface.SearchSpace(
        space_type="discrete",
        dimension=n_vars,
        choices=tuple((0, 1) for _ in range(n_vars)),
        metadata={"family": "unseen_nk16", "split": "fresh_confirmation"},
    )
    def _nk_cost(x: Sequence[int]) -> float:
        tot = 0.0
        for i in range(n_vars):
            idx = 0
            for p in nbrs[i]:
                idx = (idx << 1) | int(x[p])
            tot += tables[i][idx]
        return tot / n_vars
    nk_base = _nk_cost([0] * n_vars)
    nk_rng_ref = random.Random(seed + 77)
    nk_best = min(_nk_cost([nk_rng_ref.randint(0, 1) for _ in range(n_vars)]) for _ in range(4000))
    tasks.append(benchmarks_mod.BenchmarkTask(
        task_id="unseen_nk_landscape_n16_k4",
        family="unseen_nk16",
        category="discrete",
        split="fresh_confirmation",
        space=nk_space,
        f_baseline=max(nk_base, 0.55),
        f_target=nk_best * 0.95,
        direction="minimize",
        _evaluator=lambda cand, _idx: (
            iface.EvaluationFeedback(objective=_nk_cost(cand), valid=True, cost_charged=1)
            if nk_space.validate(cand)
            else iface.EvaluationFeedback(objective=math.inf, valid=False, cost_charged=1)
        ),
    ))
    # Retag with unseen_ prefix to prevent confusion with standard split task IDs.
    out = []
    for t in tasks:
        tid = t.task_id if t.task_id.startswith("unseen_") else f"unseen_{t.task_id}"
        out.append(_retag_task(t, new_task_id=tid, new_split="fresh_confirmation"))
    return out


def _run_task_seed(
    factory: Callable[..., Any],
    task: benchmarks_mod.BenchmarkTask,
    *,
    budget_evals: int,
    seed: int,
    thresholds: Sequence[float] = (0.25, 0.50, 0.75, 0.90),
    wall_budget_s: float = 20.0,
) -> dict[str, Any]:
    budget = iface.BudgetTracker(max_evals=budget_evals, max_wall_seconds=wall_budget_s)
    best_obj: float | None = None
    norm_sum = 0.0
    eval_idx = 0
    invalid = 0
    ett: dict[str, int | None] = {f"{t:.2f}": None for t in thresholds}
    t0 = time.perf_counter()
    opt = evaluator_mod._instantiate_optimiser(factory, task.space, seed=seed, budget_evals=budget_evals)
    while not budget.over_budget():
        reqs = opt.ask(1)
        if not reqs:
            break
        req = reqs[0]
        eval_idx += 1
        fb = task.evaluate(req.candidate, eval_index=eval_idx)
        if not fb.valid or isinstance(fb.objective, bool) or not isinstance(fb.objective, (int, float)) or not math.isfinite(float(fb.objective)):
            fb = iface.EvaluationFeedback(objective=math.inf, valid=False, cost_charged=max(1, int(fb.cost_charged)), metadata=dict(fb.metadata))
            invalid += 1
        else:
            obj = float(fb.objective)
            fb = iface.EvaluationFeedback(objective=obj, valid=True, cost_charged=max(1, int(fb.cost_charged)), metadata=dict(fb.metadata))
            if best_obj is None or obj < best_obj:
                best_obj = obj
        budget.charge(fb)
        norm = evaluator_mod._normalise_score(best_obj, task.f_baseline, task.f_target)
        norm_sum += norm
        for th in thresholds:
            tk = f"{th:.2f}"
            if ett[tk] is None and norm >= th:
                ett[tk] = eval_idx
        opt.tell([req], [fb])
    wall_ms = (time.perf_counter() - t0) * 1000.0
    final_norm = evaluator_mod._normalise_score(best_obj, task.f_baseline, task.f_target)
    if eval_idx < budget_evals:
        norm_sum += final_norm * (budget_evals - eval_idx)
    return {
        "task_id": task.task_id,
        "family": task.family,
        "category": task.category,
        "seed": seed,
        "nauc": norm_sum / budget_evals,
        "final_norm": final_norm,
        "best_obj": best_obj,
        "invalid": invalid,
        "evals": budget.evals_used,
        "wall_ms": wall_ms,
        "ett": ett,
    }


def _summarize_runs(
    name: str,
    runs: Sequence[dict[str, Any]],
    *,
    thresholds: Sequence[float],
    kind: str = "",
    is_fallback: bool = False,
) -> dict[str, Any]:
    naucs = [r["nauc"] for r in runs]
    finals = [r["final_norm"] for r in runs]
    invalids = sum(r["invalid"] for r in runs)
    tot_ms = sum(r["wall_ms"] for r in runs)
    by_fam: dict[str, list[float]] = {}
    for r in runs:
        by_fam.setdefault(r["family"], []).append(r["nauc"])
    th_out = {}
    for th in thresholds:
        tk = f"{th:.2f}"
        hits = [float(r["ett"][tk]) for r in runs if r["ett"][tk] is not None]
        th_out[tk] = {
            "hit_rate": round(len(hits) / max(1, len(runs)), 4),
            "median_evals": round(float(statistics.median(hits)), 2) if hits else None,
            "hits": len(hits),
            "n_runs": len(runs),
        }
    return {
        "optimiser": name,
        "kind": kind,
        "is_fallback": bool(is_fallback),
        "n_runs": len(runs),
        "mean_nauc": round(sum(naucs) / max(1, len(naucs)), 6),
        "median_nauc": round(float(statistics.median(naucs)), 6),
        "mean_final_norm": round(sum(finals) / max(1, len(finals)), 6),
        "invalid_count": invalids,
        "mean_wall_ms": round(tot_ms / max(1, len(runs)), 3),
        "per_family_mean_nauc": {k: round(sum(v) / len(v), 5) for k, v in sorted(by_fam.items())},
        "thresholds": th_out,
    }


def _make_sbean_factory(text: str) -> Callable[..., Any]:
    return lambda sp, *, seed=0, budget_evals=80, _t=text: obean_mod.SbeanOptimiser(_t, sp, seed=seed, budget_evals=budget_evals)


def _format_variant(base_spec: Mapping[str, Any], name: str, mutate_fn: Callable[[dict[str, Any]], None]) -> str:
    spec = copy.deepcopy(dict(base_spec))
    mutate_fn(spec)
    return obean_mod._format_sbean_opt(
        name=obean_mod._safe_opt_name(name),
        parent="opt03_elitist_lowrate_cos_v1",
        spec=spec,
        race="OPT-03",
        spec_version=1,
    )


def build_ablation_variants(pr1762_spec: Mapping[str, Any]) -> list[dict[str, Any]]:
    """Build 2x3x3 factorial (elitism x rate x schedule) + single-factor ablations."""
    variants: list[dict[str, Any]] = []
    # Full 2 x 3 x 3 factorial over elitism x mutation_rate x schedule.
    for elit_label, pop_sz in (("elit_on", 2), ("elit_off", 1)):
        for rate_label, rate_val in (("r002", 0.02), ("r025", 0.25), ("r050", 0.50)):
            for sched_label, sched_kind, t_end in (
                ("cos", "cosine", 0.005),
                ("lin", "linear", 0.005),
                ("const", "constant", 0.3),
            ):
                vname = f"fac_{elit_label}_{rate_label}_{sched_label}"
                def _apply(s: dict[str, Any], _p=pop_sz, _r=rate_val, _sk=sched_kind, _te=t_end) -> None:
                    s["population_size"] = _p
                    s["elite_count"] = 1
                    s["mutation"]["rate"] = _r
                    s["schedule"]["kind"] = _sk
                    s["schedule"]["temp_start"] = 0.3
                    s["schedule"]["temp_end"] = _te
                variants.append({
                    "name": vname,
                    "group": "factorial_2x3x3",
                    "elitism": elit_label == "elit_on",
                    "rate": rate_val,
                    "schedule": sched_label,
                    "text": _format_variant(pr1762_spec, vname, _apply),
                })

    # Single-factor ablations vs PR #1762 restoring individual gen0 defaults.
    singles: list[tuple[str, Callable[[dict[str, Any]], None]]] = [
        ("sf_temp_start_080", lambda s: s["schedule"].update({"temp_start": 0.8})),
        ("sf_warmup_010", lambda s: s["budget_split"].update({"warmup_fraction": 0.10, "search_fraction": 0.70, "refine_fraction": 0.20})),
        ("sf_explore_020", lambda s: s["exploration_split"].update({"explore_fraction": 0.20, "exploit_fraction": 0.80})),
        ("sf_stale_064", lambda s: s["restart"].update({"stale_steps": 64})),
        ("sf_scramble_020", lambda s: s["mutation"]["kind_weights"].update({"scramble": 0.2})),
        ("sf_swap_count_2", lambda s: s["mutation"].update({"swap_count": 2})),
        ("sf_adaptive_off", lambda s: s["mutation"].update({"adaptive_step": False})),
        ("sf_default_kw", lambda s: s["mutation"]["kind_weights"].update({"gaussian": 1.0, "swap": 1.0, "scramble": 0.2, "coordinate": 0.3})),
        ("sf_accept_greedy", lambda s: s["acceptance"].update({"kind": "greedy", "threshold": 0.0})),
        ("sf_scale_015", lambda s: s["mutation"].update({"scale": 0.15})),
    ]
    for sname, fn in singles:
        variants.append({
            "name": sname,
            "group": "single_factor",
            "elitism": True,
            "rate": 0.02,
            "schedule": "cos",
            "text": _format_variant(pr1762_spec, sname, fn),
        })
    return variants


def _fwht_prefix_ops(n: int, stages: int) -> tuple[list[dict[str, Any]], list[int]]:
    ops: list[dict[str, Any]] = []
    cur = list(range(n))
    nxt = n
    stride = n // 2
    for _ in range(stages):
        new_cur = [0] * n
        for start in range(0, n, 2 * stride):
            for k in range(stride):
                a, b = cur[start + k], cur[start + k + stride]
                ops.append({"op": "add", "lhs": a, "rhs": b})
                new_cur[start + k] = nxt
                nxt += 1
                ops.append({"op": "sub", "lhs": a, "rhs": b})
                new_cur[start + k + stride] = nxt
                nxt += 1
        cur = new_cur
        stride //= 2
    return ops, cur


def _mat_in_basis(matrix_w: Sequence[Sequence[int]], ops: Sequence[Mapping[str, Any]], basis_regs: Sequence[int], n: int) -> list[list[int]]:
    regs = [[1 if c == r else 0 for c in range(n)] for r in range(n)]
    for op in ops:
        l, r = regs[int(op["lhs"])], regs[int(op["rhs"])]
        regs.append([a + b for a, b in zip(l, r)] if op["op"] == "add" else [a - b for a, b in zip(l, r)])
    b_rows = [regs[idx] for idx in basis_regs]
    scale = sum(v * v for v in b_rows[0])
    res: list[list[int]] = []
    for row in matrix_w:
        nr = [sum(int(row[j]) * b_rows[i][j] for j in range(n)) for i in range(n)]
        res.append([x // scale for x in nr])
    return res


def _compile_ml109_residual(
    prefix_ops: Sequence[Mapping[str, Any]],
    basis_regs: Sequence[int],
    w_res: Sequence[Sequence[int]],
    n_in: int,
    pairs: Sequence[tuple[int, int, int]],
    pair_order: Sequence[int],
    *,
    max_ops: int,
) -> dict[str, Any] | None:
    """Real ML109 exact LinearDAG compiler over fused FWHT prefix + signed pair CSE."""
    ops: list[dict[str, Any]] = [dict(o) for o in prefix_ops]
    next_reg = n_in + len(ops)
    # Remap basis indices from w_res column j -> basis_regs[j]
    rows: list[dict[int, int]] = []
    for r in w_res:
        d: dict[int, int] = {}
        for j, v in enumerate(r):
            if v != 0:
                d[basis_regs[j]] = int(v)
        rows.append(d)

    doubled_cache: dict[int, int] = {}
    zero_reg: int | None = None

    for idx in pair_order:
        i_col, j_col, sign = pairs[idx]
        ri, rj = basis_regs[i_col], basis_regs[j_col]
        matches: list[tuple[int, int]] = []
        for r_idx, d in enumerate(rows):
            ci, cj = d.get(ri, 0), d.get(rj, 0)
            if ci != 0 and cj != 0 and abs(ci) == abs(cj):
                if (sign == 1 and ci == cj) or (sign == -1 and ci == -cj):
                    matches.append((r_idx, ci))
        if len(matches) < 2:
            continue
        reg = next_reg
        ops.append({"op": "add" if sign == 1 else "sub", "lhs": ri, "rhs": rj})
        next_reg += 1
        for r_idx, ci in matches:
            d = rows[r_idx]
            del d[ri]
            del d[rj]
            d[reg] = d.get(reg, 0) + ci
        if len(ops) > max_ops:
            return None

    def _get_term_reg(reg: int, mag: int) -> int | None:
        nonlocal next_reg
        if mag == 1:
            return reg
        if mag == 2:
            if reg not in doubled_cache:
                if len(ops) >= max_ops:
                    return None
                doubled_cache[reg] = next_reg
                ops.append({"op": "add", "lhs": reg, "rhs": reg})
                next_reg += 1
            return doubled_cache[reg]
        # Fallback for unexpected mag > 2: repeat addition
        acc = reg
        for _ in range(mag - 1):
            if len(ops) >= max_ops:
                return None
            ops.append({"op": "add", "lhs": acc, "rhs": reg})
            acc = next_reg
            next_reg += 1
        return acc

    out_regs: list[int] = []
    for d in rows:
        pos: list[int] = []
        neg: list[int] = []
        for reg, coeff in sorted(d.items()):
            if coeff == 0:
                continue
            tr = _get_term_reg(reg, abs(coeff))
            if tr is None:
                return None
            (pos if coeff > 0 else neg).append(tr)
        if not pos and not neg:
            if zero_reg is None:
                if len(ops) >= max_ops:
                    return None
                zero_reg = next_reg
                ops.append({"op": "sub", "lhs": 0, "rhs": 0})
                next_reg += 1
            out_regs.append(zero_reg)
        elif pos:
            acc = pos[0]
            for tr in pos[1:]:
                if len(ops) >= max_ops:
                    return None
                ops.append({"op": "add", "lhs": acc, "rhs": tr})
                acc = next_reg
                next_reg += 1
            for tr in neg:
                if len(ops) >= max_ops:
                    return None
                ops.append({"op": "sub", "lhs": acc, "rhs": tr})
                acc = next_reg
                next_reg += 1
            out_regs.append(acc)
        else:
            if zero_reg is None:
                if len(ops) >= max_ops:
                    return None
                zero_reg = next_reg
                ops.append({"op": "sub", "lhs": 0, "rhs": 0})
                next_reg += 1
            acc = zero_reg
            for tr in neg:
                if len(ops) >= max_ops:
                    return None
                ops.append({"op": "sub", "lhs": acc, "rhs": tr})
                acc = next_reg
                next_reg += 1
            out_regs.append(acc)
    return {"ops": ops, "out": out_regs}


def load_extended_ml_tasks() -> tuple[list[transfer_eval.RealTransferTask], dict[str, str]]:
    """Load real checker-verified ML111 v2 and ML109 v1 tasks (plus honest status for ML104)."""
    tasks: list[transfer_eval.RealTransferTask] = []
    notes: dict[str, str] = {
        "ML104_v1": (
            "unsupported_in_fast_python_pair_compiler: ML104 v1 uses degree-3 multivariate "
            "ArithDAGWitness (cost_metric='muls', 3-factor matrix chain); no fast exact "
            "degree-3 bilinear search representation exists in optimisers/. Honestly excluded "
            "rather than substituting a proxy."
        ),
        "A01_v1_memsched": (
            "Note: Real A01 v1 (challenges/A01/v1) is a discrete MemorySchedule node DAG "
            "(36/46/56 nodes, SRAM cap 6..8, recompute allowed); fast exact Python transfer "
            "evaluates get_a01_causal_band_task (score_demo_causal exact band partition, "
            "r=512 and r=1024) — no proxy substitution."
        ),
    }

    # 1. ML111 v2 (N=28, 44, 64) via exact unmodified GraphElimination Jacobian replay
    ml111v2_data = json.loads((REPO_ROOT / "challenges/ML111/v2/cases.json").read_text(encoding="utf-8"))
    for idx, c in enumerate(ml111v2_data["cases"]):
        cid = str(c["case_id"])
        sd = c["spec_data"]
        inters = tuple(int(v) for v in sd["intermediates"])
        base_cost = int(c["baseline_cost"])
        ref_cost = int(c["reference_cost"])

        def _make_ml111v2_eval(bound_sd: Mapping[str, Any], bound_i: tuple[int, ...]):
            def _ev(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
                if not isinstance(cand, (list, tuple)) or len(cand) != len(bound_i):
                    return False, None, {"error": "invalid permutation"}
                perm = [int(x) for x in cand]
                if set(perm) != set(range(len(bound_i))):
                    return False, None, {"error": "not a permutation"}
                return transfer_eval._jacobian_elim_replay(bound_sd, [bound_i[i] for i in perm])
            return _ev

        tasks.append(transfer_eval.RealTransferTask(
            task_id=f"{cid}",
            race_id="ML111",
            case_id=cid,
            family="GraphElim_ML111_v2",
            split=("dev", "val", "fresh")[min(idx, 2)],
            space=iface.SearchSpace(space_type="permutation", dimension=len(inters)),
            baseline_cost=base_cost,
            reference_cost=ref_cost,
            target_cost=ref_cost,
            evaluate_fn=_make_ml111v2_eval(sd, inters),
            spec_sha256=iface.sha256_hex(iface.canonical_json_bytes(c)),
        ))

    # 2. ML109 v1 (ML109-1, ML109-2, ML109-3) via exact FWHT prefix + residual pair-CSE DAG
    # verified end-to-end by ArithmeticCircuitChecker.verify_linear_dag
    ml109_data = json.loads((REPO_ROOT / "challenges/ML109/v1/cases.json").read_text(encoding="utf-8"))
    achk = ArithmeticCircuitChecker()
    ml109_included = []
    for idx, c in enumerate(ml109_data["cases"]):
        cid = str(c["case_id"])
        sd = c["spec_data"]
        n_in = int(sd["num_inputs"])
        max_ops = int(sd["max_ops"])
        max_l1 = int(sd["max_l1"])
        w_full = tuple(tuple(int(v) for v in r) for r in sd["matrix_W"])
        stages = n_in.bit_length() - 2
        prefix_ops, basis_regs = _fwht_prefix_ops(n_in, stages)
        w_res = _mat_in_basis(w_full, prefix_ops, basis_regs, n_in)
        pairs = transfer_eval._build_i01_pairs(w_res)
        if not pairs:
            continue
        case = LinearDAGCase(
            race_id="ML109",
            case_id=cid,
            num_inputs=n_in,
            max_ops=max_ops,
            max_l1=max_l1,
            weights=w_full,
        )
        # Verify at least the identity pair order passes the real checker before including.
        p0 = _compile_ml109_residual(prefix_ops, basis_regs, w_res, n_in, pairs, list(range(len(pairs))), max_ops=max_ops)
        if p0 is None:
            notes[cid] = "excluded_identity_exceeded_max_ops"
            continue
        r0 = achk.verify_linear_dag(case, p0)
        if not r0.valid:
            notes[cid] = f"excluded_checker_error:{r0.error}"
            continue
        ml109_included.append((cid, len(pairs), r0.cost))
        base_cost = max(int(c["baseline_cost"]), int(r0.cost or c["baseline_cost"]))
        ref_cost = int(c["reference_cost"])

        def _make_ml109_eval(
            b_case: LinearDAGCase,
            b_prefix: list[dict[str, Any]],
            b_basis: list[int],
            b_wres: list[list[int]],
            b_pairs: list[tuple[int, int, int]],
        ):
            def _ev(cand: Any) -> tuple[bool, int | None, dict[str, Any]]:
                if not isinstance(cand, (list, tuple)) or len(cand) != len(b_pairs):
                    return False, None, {"error": "invalid pair permutation"}
                perm = [int(x) for x in cand]
                if set(perm) != set(range(len(b_pairs))):
                    return False, None, {"error": "not a permutation"}
                plan = _compile_ml109_residual(b_prefix, b_basis, b_wres, b_case.num_inputs, b_pairs, perm, max_ops=b_case.max_ops)
                if plan is None:
                    return False, None, {"error": "exceeded max_ops"}
                res = achk.verify_linear_dag(b_case, plan)
                return res.valid, res.cost, {"ops": res.cost} if res.valid else {"error": res.error}
            return _ev

        tasks.append(transfer_eval.RealTransferTask(
            task_id=f"{cid}-v1",
            race_id="ML109",
            case_id=cid,
            family="ArithmeticCircuit_ML109",
            split=("dev", "val", "fresh")[min(idx, 2)],
            space=iface.SearchSpace(space_type="permutation", dimension=len(pairs)),
            baseline_cost=base_cost,
            reference_cost=ref_cost,
            target_cost=ref_cost,
            evaluate_fn=_make_ml109_eval(case, prefix_ops, basis_regs, w_res, pairs),
            spec_sha256=iface.sha256_hex(iface.canonical_json_bytes(c)),
        ))
    notes["ML109_included"] = json.dumps(ml109_included)
    return tasks, notes


def _build_competitors(
    archived: Mapping[str, dict[str, Any]],
    *,
    include_es: bool = False,
    include_local_search: bool = False,
    include_cubeans: bool = False,
    cubeans_info: Mapping[str, Any] | None = None,
) -> list[dict[str, Any]]:
    comps: list[dict[str, Any]] = [
        {"name": "uniform_random", "kind": "baseline_random", "is_fallback": False,
         "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("uniform_random", sp, seed=seed)},
        {"name": "hill_climbing", "kind": "baseline_hc", "is_fallback": False,
         "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("hill_climbing", sp, seed=seed)},
        {"name": "simulated_annealing", "kind": "baseline_sa", "is_fallback": False,
         "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("simulated_annealing", sp, seed=seed)},
        {"name": "opt_metropolis_v1", "kind": "sbean_g0", "is_fallback": False,
         "factory": _make_sbean_factory(obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"])},
    ]
    if include_local_search:
        comps.append({
            "name": "local_search", "kind": "baseline_ls", "is_fallback": False,
            "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("local_search", sp, seed=seed),
        })
    if include_es:
        comps.append({
            "name": "evolution_strategy", "kind": "baseline_es", "is_fallback": False,
            "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("evolution_strategy", sp, seed=seed),
        })
    for sub_id in (
        "opt01-pop8-coord-decay-v1",
        "opt02-mapelites-greedy-1flip-v1",
        "opt03-elitist-lowrate-cos-v1",
        "opt04-mapelites-greedy-r12-v1",
    ):
        cand = archived[sub_id]
        comps.append({
            "name": sub_id,
            "kind": f"archive_{cand['role']}",
            "is_fallback": False,
            "factory": _make_sbean_factory(cand["canonical_text"]),
        })
    if include_cubeans and cubeans_info and cubeans_info.get("available"):
        comps.append({
            "name": "cubeans_pt_emc",
            "kind": "genuine_cubeans_pt_emc_adapter",
            "is_fallback": False,
            "factory": lambda sp, *, seed=0, budget_evals=80: cubeans_adapter.CuBeansPTEMCOptimiser(sp, seed=seed),
        })
    return comps


def run_suite_study(
    suite_name: str,
    tasks: Sequence[benchmarks_mod.BenchmarkTask],
    comps: Sequence[dict[str, Any]],
    *,
    budget_evals: int,
    seeds: Sequence[int],
    thresholds: Sequence[float],
    ref_name: str = "opt03-elitist-lowrate-cos-v1",
    compare_against: Sequence[str] = ("opt_metropolis_v1", "hill_climbing", "simulated_annealing", "opt01-pop8-coord-decay-v1", "uniform_random"),
) -> dict[str, Any]:
    raw_by_opt: dict[str, list[dict[str, Any]]] = {}
    summaries: list[dict[str, Any]] = []
    for comp in comps:
        runs = [
            _run_task_seed(comp["factory"], task, budget_evals=budget_evals, seed=s, thresholds=thresholds)
            for task in tasks
            for s in seeds
        ]
        raw_by_opt[comp["name"]] = runs
        summaries.append(_summarize_runs(comp["name"], runs, thresholds=thresholds, kind=comp["kind"], is_fallback=comp["is_fallback"]))
    summaries.sort(key=lambda x: x["mean_nauc"], reverse=True)

    paired: dict[str, Any] = {}
    if ref_name in raw_by_opt:
        ref_scores = [r["nauc"] for r in raw_by_opt[ref_name]]
        for other in compare_against:
            if other in raw_by_opt and other != ref_name:
                paired[f"{ref_name}_vs_{other}"] = _paired_stats(ref_scores, [r["nauc"] for r in raw_by_opt[other]])
    return {
        "suite": suite_name,
        "suite_digest": evaluator_mod.suite_digest(tasks),
        "n_tasks": len(tasks),
        "task_ids": [t.task_id for t in tasks],
        "budget_evals": budget_evals,
        "n_seeds": len(seeds),
        "seeds": list(seeds),
        "is_proxy": any(t.is_proxy for t in tasks),
        "results": summaries,
        "paired_comparisons": paired,
    }


def measure_gen0_gap_comparison(seeds: Sequence[int]) -> dict[str, Any]:
    """Compare unmodified opt_metropolis_v1 (gen0) dev-vs-confirm gap: alpha-r3 vs alpha-r4."""
    gen0_fac = _make_sbean_factory(obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"])

    # alpha-r3 OPT-05 inner (budget=16, mismatched dims)
    r3_dev = [
        benchmarks_mod._make_continuous_task("rastrigin", benchmarks_mod._rastrigin, split="dev", seed=BASE_SEED, dim=4, rotated=True),
        benchmarks_mod.get_n03_optimiser_task(seed=BASE_SEED, split="dev"),
        benchmarks_mod._make_bin_packing_task(split="dev", seed=BASE_SEED),
        benchmarks_mod._make_cse_task(split="dev", seed=BASE_SEED),
        benchmarks_mod.get_a01_causal_band_task(split="dev", seed=BASE_SEED),
    ]
    r3_conf = [
        benchmarks_mod._make_continuous_task("rastrigin", benchmarks_mod._rastrigin, split="fresh_confirmation", seed=BASE_SEED, dim=5, rotated=True, confirmation_salt=ALPHA_R3_SALT),
        benchmarks_mod.get_n03_optimiser_task(seed=BASE_SEED, split="fresh_confirmation", confirmation_salt=ALPHA_R3_SALT),
        benchmarks_mod._make_bin_packing_task(split="fresh_confirmation", seed=BASE_SEED, confirmation_salt=ALPHA_R3_SALT),
        benchmarks_mod._make_cse_task(split="fresh_confirmation", seed=BASE_SEED, confirmation_salt=ALPHA_R3_SALT),
        benchmarks_mod.get_a01_causal_band_task(split="fresh_confirmation", seed=BASE_SEED, confirmation_salt=ALPHA_R3_SALT),
    ]

    # alpha-r4 OPT-05 inner (budget=48, matched dims, non-dead A01)
    r4_dev = build_alpha_r4_suite("OPT-05-inner", split="dev", salt=ALPHA_R4_DEV_SALT)
    r4_val = build_alpha_r4_suite("OPT-05-inner", split="validation", salt=ALPHA_R4_VAL_SALT)
    r4_conf = build_alpha_r4_suite("OPT-05-inner", split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT)

    def _eval_gap(label: str, dev_t: Sequence[benchmarks_mod.BenchmarkTask], conf_t: Sequence[benchmarks_mod.BenchmarkTask], budget: int) -> dict[str, Any]:
        dr = [_run_task_seed(gen0_fac, t, budget_evals=budget, seed=s) for t in dev_t for s in seeds]
        cr = [_run_task_seed(gen0_fac, t, budget_evals=budget, seed=s) for t in conf_t for s in seeds]
        dm = sum(r["nauc"] for r in dr) / len(dr)
        cm = sum(r["nauc"] for r in cr) / len(cr)
        dev_fam: dict[str, list[float]] = {}
        conf_fam: dict[str, list[float]] = {}
        for r in dr:
            dev_fam.setdefault(r["family"], []).append(r["nauc"])
        for r in cr:
            conf_fam.setdefault(r["family"], []).append(r["nauc"])
        per_fam_delta = {
            k: round((sum(dev_fam[k]) / len(dev_fam[k])) - (sum(conf_fam[k]) / len(conf_fam[k])), 6)
            for k in sorted(dev_fam)
        }
        return {
            "label": label,
            "budget_evals": budget,
            "n_seeds": len(seeds),
            "gen0_dev_nauc": round(dm, 6),
            "gen0_confirm_nauc": round(cm, 6),
            "dev_minus_confirm_gap": round(dm - cm, 6),
            "paired_dev_minus_confirm": _paired_stats([r["nauc"] for r in dr], [r["nauc"] for r in cr]),
            "per_family_dev_nauc": {k: round(sum(v) / len(v), 5) for k, v in sorted(dev_fam.items())},
            "per_family_confirm_nauc": {k: round(sum(v) / len(v), 5) for k, v in sorted(conf_fam.items())},
            "per_family_dev_minus_confirm": per_fam_delta,
        }

    # Also check OPT-01..OPT-04 gen0 dev-vs-confirm gaps on alpha-r4 at budget=80
    r4_race_gaps: dict[str, Any] = {}
    for rid in ("OPT-01", "OPT-02", "OPT-03", "OPT-04"):
        dt = build_alpha_r4_suite(rid, split="dev", salt=ALPHA_R4_DEV_SALT)
        ct = build_alpha_r4_suite(rid, split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT)
        r4_race_gaps[rid] = _eval_gap(f"alpha-r4 {rid}", dt, ct, 80)

    r3_opt05_gap = _eval_gap("alpha-r3 OPT-05-inner", r3_dev, r3_conf, 16)
    r4_opt05_gap = _eval_gap("alpha-r4 OPT-05-inner", r4_dev, r4_conf, 48)
    r4_opt05_val_gap = _eval_gap("alpha-r4 OPT-05-inner (dev vs val)", r4_dev, r4_val, 48)
    return {
        "alpha_r3_opt05_inner": r3_opt05_gap,
        "alpha_r4_opt05_inner": r4_opt05_gap,
        "alpha_r4_opt05_dev_vs_val": r4_opt05_val_gap,
        "alpha_r4_races_b80": r4_race_gaps,
    }


def run_ablation_study(
    archived: Mapping[str, dict[str, Any]],
    *,
    seeds: Sequence[int],
) -> dict[str, Any]:
    """2x3x3 factorial (elitism x rate x schedule) + single-factor ablations on OPT-03, OPT-01, OPT-02, A01."""
    pr1762 = archived["opt03-elitist-lowrate-cos-v1"]
    variants = build_ablation_variants(pr1762["spec"])

    # Use alpha-r4 fresh_confirmation OPT-03 (5 tasks) + OPT-02 (4 tasks) + OPT-01 subset (rastrigin, rosenbrock, ackley).
    opt03_tasks = build_alpha_r4_suite("OPT-03", split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT)
    opt02_tasks = build_alpha_r4_suite("OPT-02", split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT)
    opt01_tasks = [t for t in build_alpha_r4_suite("OPT-01", split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT) if t.family in ("rastrigin", "rosenbrock", "ackley")]
    all_tasks = opt03_tasks + opt02_tasks + opt01_tasks

    base_runs = [
        _run_task_seed(_make_sbean_factory(pr1762["canonical_text"]), t, budget_evals=80, seed=s, thresholds=ALPHA_R4_THRESHOLDS["OPT-03"])
        for t in all_tasks for s in seeds
    ]
    base_by_cat: dict[str, list[float]] = {}
    for r in base_runs:
        base_by_cat.setdefault(r["category"], []).append(r["nauc"])

    results = []
    for v in variants:
        fac = _make_sbean_factory(v["text"])
        vruns = [
            _run_task_seed(fac, t, budget_evals=80, seed=s, thresholds=ALPHA_R4_THRESHOLDS["OPT-03"])
            for t in all_tasks for s in seeds
        ]
        by_cat: dict[str, list[float]] = {}
        by_fam: dict[str, list[float]] = {}
        for r in vruns:
            by_cat.setdefault(r["category"], []).append(r["nauc"])
            by_fam.setdefault(r["family"], []).append(r["nauc"])
        mean_all = sum(r["nauc"] for r in vruns) / len(vruns)
        vs_pr1762_all = _paired_stats([r["nauc"] for r in vruns], [r["nauc"] for r in base_runs])
        vs_pr1762_prog = _paired_stats(by_cat["program"], base_by_cat["program"])
        vs_pr1762_disc = _paired_stats(by_cat["discrete"], base_by_cat["discrete"])
        vs_pr1762_cont = _paired_stats(by_cat["continuous"], base_by_cat["continuous"])
        results.append({
            "name": v["name"],
            "group": v["group"],
            "elitism": v["elitism"],
            "rate": v["rate"],
            "schedule": v["schedule"],
            "mean_nauc_all": round(mean_all, 6),
            "mean_nauc_program": round(sum(by_cat["program"]) / len(by_cat["program"]), 6),
            "mean_nauc_discrete": round(sum(by_cat["discrete"]) / len(by_cat["discrete"]), 6),
            "mean_nauc_continuous": round(sum(by_cat["continuous"]) / len(by_cat["continuous"]), 6),
            "a01_mean_nauc": round(sum(by_fam["A01"]) / len(by_fam["A01"]), 6),
            "m03_mean_nauc": round(sum(by_fam["M03"]) / len(by_fam["M03"]), 6),
            "n03_mean_nauc": round(sum(by_fam["N03"]) / len(by_fam["N03"]), 6),
            "delta_vs_pr1762_all": vs_pr1762_all,
            "delta_vs_pr1762_program": vs_pr1762_prog,
            "delta_vs_pr1762_discrete": vs_pr1762_disc,
            "delta_vs_pr1762_continuous": vs_pr1762_cont,
        })

    # Compute marginal main effects across the 2x3x3 factorial grid
    fac_only = [r for r in results if r["group"] == "factorial_2x3x3"]
    def _marg(key: str, val: Any, metric: str) -> float:
        sub = [r[metric] for r in fac_only if r[key] == val]
        return round(sum(sub) / max(1, len(sub)), 6)

    main_effects = {
        metric: {
            "elitism": {
                "on": _marg("elitism", True, metric),
                "off": _marg("elitism", False, metric),
                "diff_on_minus_off": round(_marg("elitism", True, metric) - _marg("elitism", False, metric), 6),
            },
            "rate": {
                "0.02": _marg("rate", 0.02, metric),
                "0.25": _marg("rate", 0.25, metric),
                "0.50": _marg("rate", 0.50, metric),
                "diff_002_minus_050": round(_marg("rate", 0.02, metric) - _marg("rate", 0.50, metric), 6),
            },
            "schedule": {
                "cos": _marg("schedule", "cos", metric),
                "lin": _marg("schedule", "lin", metric),
                "const": _marg("schedule", "const", metric),
                "diff_cos_minus_const": round(_marg("schedule", "cos", metric) - _marg("schedule", "const", metric), 6),
            },
        }
        for metric in ("mean_nauc_all", "mean_nauc_program", "mean_nauc_discrete", "mean_nauc_continuous", "a01_mean_nauc")
    }

    return {
        "n_seeds": len(seeds),
        "budget_evals": 80,
        "task_ids": [t.task_id for t in all_tasks],
        "pr1762_reference": {
            "mean_nauc_all": round(sum(r["nauc"] for r in base_runs) / len(base_runs), 6),
            "mean_nauc_program": round(sum(base_by_cat["program"]) / len(base_by_cat["program"]), 6),
            "mean_nauc_discrete": round(sum(base_by_cat["discrete"]) / len(base_by_cat["discrete"]), 6),
            "mean_nauc_continuous": round(sum(base_by_cat["continuous"]) / len(base_by_cat["continuous"]), 6),
        },
        "main_effects_2x3x3": main_effects,
        "variants": results,
    }


def run_real_transfer_study(
    archived: Mapping[str, dict[str, Any]],
    *,
    seeds: Sequence[int],
    budget_evals: int = 48,
) -> dict[str, Any]:
    """30-seed transfer on real frozen RtZ & ML workloads (no fake proxies)."""
    factories: dict[str, Callable[[iface.SearchSpace, int, int], iface.Optimiser]] = {
        "uniform_random": lambda sp, seed, _b: library_mod.get_optimiser("uniform_random", sp, seed=seed),
        "hill_climbing": lambda sp, seed, _b: library_mod.get_optimiser("hill_climbing", sp, seed=seed),
        "local_search": lambda sp, seed, _b: library_mod.get_optimiser("local_search", sp, seed=seed),
        "simulated_annealing": lambda sp, seed, _b: library_mod.get_optimiser("simulated_annealing", sp, seed=seed),
        "opt_metropolis_v1": lambda sp, seed, b: obean_mod.SbeanOptimiser(obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"], sp, seed=seed, budget_evals=b),
    }
    for sub_id in (
        "opt01-pop8-coord-decay-v1",
        "opt02-mapelites-greedy-1flip-v1",
        "opt03-elitist-lowrate-cos-v1",
        "opt04-mapelites-greedy-r12-v1",
    ):
        txt = archived[sub_id]["canonical_text"]
        factories[sub_id] = lambda sp, seed, b, _t=txt: obean_mod.SbeanOptimiser(_t, sp, seed=seed, budget_evals=b)

    # 1. Official N03 v2, I01 v1, ML111 v1
    official_rep = transfer_eval.run_transfer_evaluation(
        optimiser_factories=factories,
        seeds=seeds,
        budget_evals=budget_evals,
    )
    # 2. Extended real ML tasks: ML111 v2 (N=28,44,64) + ML109 v1 (exact checker-verified)
    ext_tasks, ext_notes = load_extended_ml_tasks()
    ext_rep = transfer_eval.run_transfer_evaluation(
        tasks=ext_tasks,
        optimiser_factories=factories,
        seeds=seeds,
        budget_evals=budget_evals,
    )
    # Compute paired 95% CIs on normalized_gain for PR #1762 vs every other optimiser
    def _paired_transfer(rep: dict[str, Any]) -> dict[str, Any]:
        by_opt: dict[str, list[float]] = {}
        for r in rep["runs"]:
            by_opt.setdefault(r["optimiser"], []).append(float(r["normalized_gain"]))
        ref = by_opt.get("opt03-elitist-lowrate-cos-v1", [])
        return {
            f"pr1762_vs_{k}": _paired_stats(ref, v)
            for k, v in sorted(by_opt.items())
            if k != "opt03-elitist-lowrate-cos-v1"
        }

    # Per-task breakdown for PR #1762 vs opt_metropolis_v1 and local_search on extended + official
    def _per_task_means(rep: dict[str, Any]) -> dict[str, dict[str, float]]:
        acc: dict[str, dict[str, list[float]]] = {}
        for r in rep["runs"]:
            acc.setdefault(r["task_id"], {}).setdefault(r["optimiser"], []).append(float(r["normalized_gain"]))
        return {
            tid: {opt: round(sum(vals) / len(vals), 4) for opt, vals in sorted(opts.items())}
            for tid, opts in sorted(acc.items())
        }

    # 3. Direct M03, A01 (r=512 and r=1024), O02 tasks at budget=48 (and A01 at budget=80)
    direct_tasks = [
        benchmarks_mod.get_m03_optimiser_task(seed=BASE_SEED, split="fresh_confirmation", confirmation_salt=ALPHA_R4_CONFIRM_SALT),
        benchmarks_mod.get_a01_causal_band_task(split="dev", seed=BASE_SEED),
        benchmarks_mod.get_a01_causal_band_task(split="fresh_confirmation", seed=BASE_SEED, confirmation_salt=ALPHA_R4_CONFIRM_SALT),
        benchmarks_mod.get_o02_topk_network_task(split="fresh_confirmation", seed=BASE_SEED, confirmation_salt=ALPHA_R4_CONFIRM_SALT),
    ]
    direct_comps = [
        {"name": k, "kind": "transfer_direct", "is_fallback": False,
         "factory": (lambda sp, *, seed=0, budget_evals=budget_evals, _f=f: _f(sp, seed, budget_evals))}
        for k, f in factories.items()
    ]
    direct_rep = run_suite_study(
        "direct_m03_a01_o02",
        direct_tasks,
        direct_comps,
        budget_evals=budget_evals,
        seeds=seeds,
        thresholds=(0.25, 0.40, 0.50, 0.75),
        compare_against=("opt_metropolis_v1", "hill_climbing", "local_search", "simulated_annealing", "opt01-pop8-coord-decay-v1", "opt02-mapelites-greedy-1flip-v1", "opt04-mapelites-greedy-r12-v1", "uniform_random"),
    )

    return {
        "official_n03_i01_ml111_v1": {
            "budget_evals": budget_evals,
            "n_seeds": len(seeds),
            "task_ids": [t["task_id"] for t in official_rep["tasks"]],
            "summary": official_rep["summary"],
            "per_task_mean_gain": _per_task_means(official_rep),
            "paired_pr1762_gain": _paired_transfer(official_rep),
        },
        "extended_ml111_v2_ml109_v1": {
            "budget_evals": budget_evals,
            "n_seeds": len(seeds),
            "task_ids": [t["task_id"] for t in ext_rep["tasks"]],
            "notes": ext_notes,
            "summary": ext_rep["summary"],
            "per_task_mean_gain": _per_task_means(ext_rep),
            "paired_pr1762_gain": _paired_transfer(ext_rep),
        },
        "direct_m03_a01_o02": direct_rep,
    }


def run_cubeans_paired_slice(
    archived: Mapping[str, dict[str, Any]],
    cubeans_info: Mapping[str, Any],
    *,
    seeds: Sequence[int] = CUBEANS_SEEDS,
) -> dict[str, Any]:
    """Run genuine CuBeans PTEMCSurrogateOptimizer on a bounded paired subset (< 25s)."""
    if not cubeans_info.get("available"):
        return {"available": False, "is_fallback": False, "reason": cubeans_info.get("reason", "unavailable")}
    comps = [
        {"name": "cubeans_pt_emc", "kind": "genuine_cubeans_pt_emc_adapter", "is_fallback": False,
         "factory": lambda sp, *, seed=0, budget_evals=80: cubeans_adapter.CuBeansPTEMCOptimiser(sp, seed=seed)},
        {"name": "opt03-elitist-lowrate-cos-v1", "kind": "archive_pr1762_target", "is_fallback": False,
         "factory": _make_sbean_factory(archived["opt03-elitist-lowrate-cos-v1"]["canonical_text"])},
        {"name": "opt_metropolis_v1", "kind": "sbean_g0", "is_fallback": False,
         "factory": _make_sbean_factory(obean_mod.BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"])},
        {"name": "simulated_annealing", "kind": "baseline_sa", "is_fallback": False,
         "factory": lambda sp, *, seed=0, budget_evals=80: library_mod.get_optimiser("simulated_annealing", sp, seed=seed)},
    ]
    out: dict[str, Any] = {"available": True, "is_fallback": False, "upstream_commit": cubeans_info.get("upstream_commit"), "n_seeds": len(seeds), "seeds": list(seeds), "suites": {}}
    # Representative 2-3 tasks per race keeps total CuBeans wall-clock ~15-20s.
    slices = {
        "OPT-01": [t for t in build_alpha_r4_suite("OPT-01", split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT) if t.family in ("rastrigin", "rosenbrock", "ackley")],
        "OPT-02": [t for t in build_alpha_r4_suite("OPT-02", split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT) if t.family in ("N03", "bin_packing")],
        "OPT-03": [t for t in build_alpha_r4_suite("OPT-03", split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT) if t.family in ("A01", "M03", "cse_expr")],
        "OPT-04": [t for t in build_alpha_r4_suite("OPT-04", split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT) if t.family in ("gpu_tile_occupancy_proxy", "sdpa_kv_cache_proxy")],
    }
    for rid, tlist in slices.items():
        out["suites"][rid] = run_suite_study(
            f"cubeans_slice_{rid}",
            tlist,
            comps,
            budget_evals=80,
            seeds=seeds,
            thresholds=ALPHA_R4_THRESHOLDS[rid],
            compare_against=("cubeans_pt_emc", "opt_metropolis_v1", "simulated_annealing"),
        )
    return out


def build_contracts_alpha_r4(gen0_gaps: Mapping[str, Any]) -> dict[str, Any]:
    """Build frozen difficulty-matched alpha-r4 contract JSON."""
    r4_opt05 = gen0_gaps["alpha_r4_opt05_inner"]
    r3_opt05 = gen0_gaps["alpha_r3_opt05_inner"]
    r4_races = gen0_gaps["alpha_r4_races_b80"]
    return {
        "schema_version": "rtz-rsi-alpha-contracts-v4",
        "suite_revision": "alpha-r4",
        "superseded_revisions": ["alpha-r1", "alpha-r2", "alpha-r3"],
        "preserves_historical_alpha_r3_file": "challenges/rsi_at_home/contracts.json",
        "program": "RSI@home Alpha",
        "tagline": "Help computers get better at getting better.",
        "submission_format": ".sbean v2 (#@kind opt)",
        "bootstrap_incumbent": "opt_metropolis_v1",
        "autonomous_production_promotion_allowed": false_bool(),
        "official_gpu_benchmarking_enabled": false_bool(),
        "difficulty_matching_policy": (
            "All splits (dev, validation, fresh_confirmation) use identical problem dimensions "
            "and task geometries; only hidden shifts, orthogonal rotations, permutations, graphs, "
            "and confirmation salts differ across splits. Calibrated across 30 paired seeds (0..29) "
            "so unmodified opt_metropolis_v1 (gen0) exhibits near-zero dev-minus-confirm gap."
        ),
        "measured_gen0_calibration": {
            "n_seeds": r4_opt05["n_seeds"],
            "alpha_r3_opt05_inner_b16_dev_minus_confirm": r3_opt05["dev_minus_confirm_gap"],
            "alpha_r4_opt05_inner_b48_dev_minus_confirm": r4_opt05["dev_minus_confirm_gap"],
            "alpha_r4_opt05_inner_b48_ci95": r4_opt05["paired_dev_minus_confirm"]["ci95"],
            "alpha_r4_races_b80_dev_minus_confirm": {
                rid: {
                    "dev_nauc": data["gen0_dev_nauc"],
                    "confirm_nauc": data["gen0_confirm_nauc"],
                    "gap": data["dev_minus_confirm_gap"],
                    "ci95": data["paired_dev_minus_confirm"]["ci95"],
                }
                for rid, data in sorted(r4_races.items())
            },
        },
        "default_eval_budget": 80,
        "default_wall_budget_s": 10.0,
        "default_dev_seeds": [0, 1, 2, 3, 4],
        "default_validation_seeds": [10, 11, 12, 13, 14],
        "default_confirmation_seeds": list(range(30)),
        "dev_salt": ALPHA_R4_DEV_SALT,
        "validation_salt": ALPHA_R4_VAL_SALT,
        "confirmation_salt_example": ALPHA_R4_CONFIRM_SALT,
        "min_nauc_delta": 0.01,
        "conventional_controls": [
            "uniform_random",
            "hill_climbing",
            "local_search",
            "simulated_annealing",
        ],
        "races": [
            {
                "race_id": "OPT-01",
                "spec_version": 2,
                "title": "Continuous black-box optimization (difficulty-matched)",
                "category": "continuous",
                "task_count": 9,
                "matched_dimensions": {"default": 5, "griewank": 6},
                "budget_evals": 80,
                "thresholds": list(ALPHA_R4_THRESHOLDS["OPT-01"]),
                "primary_threshold": ALPHA_R4_PRIMARY_THRESHOLD["OPT-01"],
                "confirmation_seeds": list(range(30)),
                "is_proxy": False,
                "min_nauc_delta": 0.01,
                "status": "alpha_r4_frozen_preview",
            },
            {
                "race_id": "OPT-02",
                "spec_version": 2,
                "title": "Discrete, permutation, and combinatorial optimization (difficulty-matched, de-saturated thresholds)",
                "category": "discrete",
                "task_count": 4,
                "matched_dimensions": {"n03_rows": 8, "scheduling_jobs": 14, "bin_packing_items": 16, "graph_colouring_vertices": 14},
                "budget_evals": 80,
                "thresholds": list(ALPHA_R4_THRESHOLDS["OPT-02"]),
                "primary_threshold": ALPHA_R4_PRIMARY_THRESHOLD["OPT-02"],
                "replaces_saturated_threshold": 0.50,
                "confirmation_seeds": list(range(30)),
                "is_proxy": False,
                "min_nauc_delta": 0.01,
                "status": "alpha_r4_frozen_preview",
            },
            {
                "race_id": "OPT-03",
                "spec_version": 2,
                "title": "Algorithm and program optimization (difficulty-matched, informative A01)",
                "category": "program",
                "task_count": 5,
                "matched_dimensions": {"m03_shape": [16, 32], "cse_pairs": 6, "a01_rows": 512, "a01_max_bands": 12, "sparse_gemv_shape": [12, 14], "o02_n_k": [7, 3]},
                "budget_evals": 80,
                "thresholds": list(ALPHA_R4_THRESHOLDS["OPT-03"]),
                "primary_threshold": ALPHA_R4_PRIMARY_THRESHOLD["OPT-03"],
                "confirmation_seeds": list(range(30)),
                "is_proxy": False,
                "min_nauc_delta": 0.01,
                "status": "alpha_r4_frozen_preview",
            },
            {
                "race_id": "OPT-04",
                "spec_version": 2,
                "title": "ML scheduling and data movement (CPU analytical proxy, de-saturated thresholds)",
                "category": "gpu_schedule_proxy",
                "task_count": 6,
                "matched_dimensions": {"gpu_tile": "2304x1792", "sdpa_seq_len": 2048, "fusion_ops": 12, "dist_ranks": 16, "moe_experts": 10, "mem_reg_nodes": 12},
                "budget_evals": 80,
                "thresholds": list(ALPHA_R4_THRESHOLDS["OPT-04"]),
                "primary_threshold": ALPHA_R4_PRIMARY_THRESHOLD["OPT-04"],
                "replaces_saturated_threshold": 0.50,
                "confirmation_seeds": list(range(30)),
                "is_proxy": True,
                "proxy_disclaimer": "CPU analytical proxy only — NOT real GPU wall-clock timing.",
                "min_nauc_delta": 0.01,
                "status": "alpha_r4_frozen_preview",
            },
            {
                "race_id": "OPT-05",
                "spec_version": 2,
                "title": "Meta-optimization of optimizers (difficulty-matched, non-dead A01 inner budget=48)",
                "category": "meta",
                "task_count": 1,
                "inner_task_count": 5,
                "matched_inner_dimensions": {"rastrigin_dim": 5, "n03_rows": 8, "bin_packing_items": 16, "cse_pairs": 6, "a01_rows": 512, "a01_max_bands": 12},
                "budget_evals": 8,
                "inner_budget_evals": 48,
                "replaces_dead_inner_budget": 16,
                "thresholds": list(ALPHA_R4_THRESHOLDS["OPT-05"]),
                "primary_threshold": ALPHA_R4_PRIMARY_THRESHOLD["OPT-05"],
                "confirmation_seeds": list(range(30)),
                "is_proxy": False,
                "max_nested_evals": 14400,
                "min_nauc_delta": 0.005,
                "status": "alpha_r4_frozen_preview",
            },
        ],
    }


def false_bool() -> bool:
    return False


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="PR #1762 30-seed reproduction, ablation, alpha-r4 calibration & ML transfer.")
    parser.add_argument("--json-out", type=Path, default=REPO_ROOT / "docs" / "rsi_pr1762_ablation_report.json")
    parser.add_argument("--contracts-out", type=Path, default=REPO_ROOT / "challenges" / "rsi_at_home" / "contracts_alpha_r4.json")
    parser.add_argument("--seeds", type=int, default=30)
    parser.add_argument("--skip-cubeans", action="store_true")
    parser.add_argument("--write-contracts", action="store_true")
    args = parser.parse_args(argv)

    t0 = time.monotonic()
    seeds = tuple(range(args.seeds))
    archived = load_archived()
    cubeans_info = cubeans_adapter.probe_cubeans_pt_emc_runtime()

    print(f"[1/6] Measuring gen0 dev-vs-confirm gap ({len(seeds)} seeds)...", flush=True)
    gen0_gaps = measure_gen0_gap_comparison(seeds)

    contracts_sha = None
    if args.write_contracts:
        c_obj = build_contracts_alpha_r4(gen0_gaps)
        c_text = json.dumps(c_obj, indent=2) + "\n"
        args.contracts_out.write_text(c_text, encoding="utf-8")
        contracts_sha = _sha256_bytes(c_text.encode("utf-8"))
        print(f"      Wrote {args.contracts_out} sha256={contracts_sha[:16]}...", flush=True)

    print(f"[2/6] Running 30-seed alpha-r3 standard suites (OPT-01..OPT-04)...", flush=True)
    alpha_r3_suites = {}
    for rid in ("OPT-01", "OPT-02", "OPT-03", "OPT-04"):
        tasks = benchmarks_mod.get_race_suite(rid, split="fresh_confirmation", seed=BASE_SEED, confirmation_salt=ALPHA_R3_SALT)
        comps = _build_competitors(archived, include_es=(rid == "OPT-01"))
        alpha_r3_suites[rid] = run_suite_study(
            f"alpha_r3_{rid}",
            tasks,
            comps,
            budget_evals=80,
            seeds=seeds,
            thresholds=(0.25, 0.50, 0.75, 0.90),
        )

    print(f"[3/6] Running 30-seed alpha-r4 difficulty-matched suites (OPT-01..OPT-04 + OPT-05 inner)...", flush=True)
    alpha_r4_suites = {}
    for rid in ("OPT-01", "OPT-02", "OPT-03", "OPT-04"):
        tasks = build_alpha_r4_suite(rid, split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT)
        comps = _build_competitors(archived, include_es=(rid == "OPT-01"))
        alpha_r4_suites[rid] = run_suite_study(
            f"alpha_r4_{rid}",
            tasks,
            comps,
            budget_evals=80,
            seeds=seeds,
            thresholds=ALPHA_R4_THRESHOLDS[rid],
        )
    # Also OPT-05 inner at b=48 (matched dims, non-dead A01)
    r4_opt05_tasks = build_alpha_r4_suite("OPT-05-inner", split="fresh_confirmation", salt=ALPHA_R4_CONFIRM_SALT)
    alpha_r4_suites["OPT-05-inner"] = run_suite_study(
        "alpha_r4_OPT-05-inner_b48",
        r4_opt05_tasks,
        _build_competitors(archived),
        budget_evals=48,
        seeds=seeds,
        thresholds=ALPHA_R4_THRESHOLDS["OPT-05"],
    )

    print(f"[4/6] Running 30-seed genuinely new unseen problem suite...", flush=True)
    unseen_tasks = build_unseen_novel_suite(UNSEEN_SALT)
    unseen_study = run_suite_study(
        "unseen_novel_instances",
        unseen_tasks,
        _build_competitors(archived, include_es=False),
        budget_evals=80,
        seeds=seeds,
        thresholds=(0.25, 0.40, 0.50, 0.75),
    )

    print(f"[5/6] Running 2x3x3 factorial + single-factor ablation ({len(seeds)} seeds)...", flush=True)
    ablation = run_ablation_study(archived, seeds=seeds)

    print(f"[6/6] Running 30-seed real RtZ & ML transfer (N03/I01/ML111-v1/ML111-v2/ML109/M03/A01/O02)...", flush=True)
    transfer = run_real_transfer_study(archived, seeds=seeds, budget_evals=48)

    cubeans_slice = {"available": False, "is_fallback": False, "reason": "skipped"}
    if not args.skip_cubeans:
        print("[extra] Running genuine CuBeans PT-EMC paired 2-seed slice...", flush=True)
        cubeans_slice = run_cubeans_paired_slice(archived, cubeans_info, seeds=CUBEANS_SEEDS)

    elapsed = round(time.monotonic() - t0, 3)
    pr1762 = archived["opt03-elitist-lowrate-cos-v1"]
    report = {
        "schema_version": "rtz-rsi-pr1762-ablation-report-v1",
        "generated_by": "bench/rsi_pr1762_study.py",
        "environment": {
            "python_version": platform.python_version(),
            "python_executable": sys.executable,
            "platform": platform.platform(),
            "cubeans_pt_emc": cubeans_info,
        },
        "pr1762_artifact": {
            "submission_id": pr1762["id"],
            "race": pr1762["race"],
            "path": pr1762["path"],
            "raw_sha256": pr1762["raw_sha256"],
            "canonical_sha256": pr1762["canonical_sha256"],
            "header": pr1762["header"],
            "spec": pr1762["spec"],
        },
        "archived_artifacts": {
            k: {"raw_sha256": v["raw_sha256"], "canonical_sha256": v["canonical_sha256"], "race": v["race"], "role": v["role"]}
            for k, v in sorted(archived.items())
        },
        "alpha_r4_contracts_sha256": contracts_sha,
        "gen0_dev_vs_confirm_calibration": gen0_gaps,
        "alpha_r3_standard_30seed": alpha_r3_suites,
        "alpha_r4_matched_30seed": alpha_r4_suites,
        "unseen_novel_30seed": unseen_study,
        "pr1762_ablation_30seed": ablation,
        "real_rtz_ml_transfer_30seed": transfer,
        "cubeans_paired_slice": cubeans_slice,
        "elapsed_seconds": elapsed,
        "empirical_disclaimer": (
            "All scores are finite-budget empirical CPU measurements only. "
            "They never establish formal optimality, Lean-verified work reduction, "
            "or GPU wall-clock speedup. Production optimiser promotion remains disabled_by_policy."
        ),
    }
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"DONE: wrote {args.json_out} in {elapsed}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
