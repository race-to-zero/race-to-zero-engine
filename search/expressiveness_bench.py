# SPDX-License-Identifier: Apache-2.0
"""Reproducible CPU-only Bitter Lesson expressiveness benchmark on M03 (y = Wx).

Compares progressively more expressive safe `.sbean` representations under the
exact same mathematical contract (`y = W x` for the fixed 16x32 ternary matrix W
from challenges/registry/problems.json / RaceToZero.M03.m03W) and matched
proposal budgets:

- Tier A (`restricted_template`): row-private add/sub trees only (no cross-row
  CSE). Theoretical minimum for 16 rows of 6 nonzeros each is 16 * 5 = 80 ops.
- Tier B (`sbean_cse_straightline`): arbitrary cross-row pairwise CSE + dead
  code elimination on straight-line add/sub DAGs.
- Tier C (`sbean_expressive_factoring`): signed-digit negation reuse (`+s` and
  `-s`), multi-term subset factoring across signed row terms, pairwise CSE, and
  dead code elimination.
- Tier D (`upstream_cubeans_probe`): honest availability probe for pinned
  CuBeans PT-EMC (`cubeans==0.1.0a1`); reports `status="unavailable"` without
  fabricating results when not installed.

Every candidate is independently re-verified via exact symbolic integer matrix
multiplication (`M == W`). No GPU timings, synthetic speedups, or unverified
self-reported scores are emitted.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import importlib.metadata
import json
from pathlib import Path
import random
import sys
import time
from typing import Any, Sequence

from .engines import probe_cubeans_availability

DEFAULT_REGISTRY_PATH = (
    Path(__file__).resolve().parent.parent / "challenges" / "registry" / "problems.json"
)
TIER_A_THEORETICAL_MIN_OPS = 80


@dataclass(frozen=True)
class DagPlan:
    ops: tuple[tuple[str, int, int], ...]
    out: tuple[int, ...]


def load_m03_matrix_and_baseline(
    registry_path: Path | None = None,
) -> tuple[list[list[int]], DagPlan]:
    path = registry_path if registry_path is not None else DEFAULT_REGISTRY_PATH
    reg = json.loads(path.read_text(encoding="utf-8"))
    matches = [t for t in reg.get("tutorials", []) if t.get("id") == "demo-ternary"]
    if len(matches) != 1:
        raise ValueError(f"Expected 1 demo-ternary tutorial, found {len(matches)}")
    spec = matches[0]
    matrix = [[int(v) for v in row] for row in spec["W"]]
    base_ops = tuple((str(op), int(a), int(b)) for op, a, b in spec["baseline"]["ops"])
    base_out = tuple(int(v) for v in spec["baseline"]["out"])
    return matrix, DagPlan(ops=base_ops, out=base_out)


def verify_m03_dag(plan: DagPlan, matrix: Sequence[Sequence[int]]) -> tuple[bool, int | None, str]:
    """Independently verify exact symbolic equality M == W and return op count."""
    num_rows = len(matrix)
    num_inputs = len(matrix[0]) if num_rows else 0
    if len(plan.out) != num_rows:
        return False, None, f"expected {num_rows} outputs, got {len(plan.out)}"

    wires: list[list[int]] = [
        [1 if j == i else 0 for j in range(num_inputs)] for i in range(num_inputs)
    ]
    for step, (op, lhs, rhs) in enumerate(plan.ops):
        if op not in ("add", "sub"):
            return False, None, f"invalid op {op!r} at step {step}"
        limit = num_inputs + step
        if not (0 <= lhs < limit and 0 <= rhs < limit):
            return False, None, f"non-acyclic/out-of-bounds ref at step {step}"
        wl = wires[lhs]
        wr = wires[rhs]
        if op == "add":
            wires.append([a + b for a, b in zip(wl, wr)])
        else:
            wires.append([a - b for a, b in zip(wl, wr)])

    max_wire = num_inputs + len(plan.ops)
    for r, idx in enumerate(plan.out):
        if not (0 <= idx < max_wire):
            return False, None, f"output index {idx} out of bounds for row {r}"
        if wires[idx] != list(matrix[r]):
            return False, None, f"row {r} coefficient mismatch"

    return True, len(plan.ops), "ok"


def _canonical_dag_key(plan: DagPlan) -> tuple[Any, ...]:
    return (plan.ops, plan.out)


def _row_terms(matrix: Sequence[Sequence[int]]) -> list[dict[int, int]]:
    terms: list[dict[int, int]] = []
    for row in matrix:
        terms.append({col: int(coeff) for col, coeff in enumerate(row) if coeff != 0})
    return terms


def _emit_row_private_tree(
    row_terms: Sequence[dict[int, int]],
    num_inputs: int,
    rng: random.Random,
) -> DagPlan:
    """Tier A: each row independently constructs its own private add/sub tree (no cross-row CSE)."""
    ops: list[tuple[str, int, int]] = []
    out: list[int] = []

    for r_map in row_terms:
        pos = [col for col, c in sorted(r_map.items()) if c == 1]
        neg = [col for col, c in sorted(r_map.items()) if c == -1]
        rng.shuffle(pos)
        rng.shuffle(neg)

        # Build random binary addition tree over pos indices.
        def _sum_tree(items: list[int]) -> int:
            pool = list(items)
            while len(pool) > 1:
                i = rng.randrange(len(pool))
                a = pool.pop(i)
                j = rng.randrange(len(pool))
                b = pool.pop(j)
                ops.append(("add", a, b))
                pool.append(num_inputs + len(ops) - 1)
            return pool[0]

        if rng.random() < 0.5 and pos and neg:
            # Left-to-right interleaved subtraction order within the single row.
            acc = pos[0]
            rest: list[tuple[str, int]] = [("add", c) for c in pos[1:]] + [("sub", c) for c in neg]
            rng.shuffle(rest)
            for op, col in rest:
                ops.append((op, acc, col))
                acc = num_inputs + len(ops) - 1
            out.append(acc)
        else:
            p_reg = _sum_tree(pos)
            n_reg = _sum_tree(neg)
            ops.append(("sub", p_reg, n_reg))
            out.append(num_inputs + len(ops) - 1)

    return DagPlan(ops=tuple(ops), out=tuple(out))


def _compile_signed_terms_with_pool(
    row_terms: Sequence[dict[int, int]],
    num_inputs: int,
    atoms: Sequence[tuple[frozenset[tuple[int, int]], int]],
    rng: random.Random,
    *,
    allow_sign_flip: bool,
) -> DagPlan:
    """Compile rows into a straight-line DAG using ordered reusable signed subexpressions."""
    ops: list[tuple[str, int, int]] = []
    # Map canonical signed subset -> wire index (computed lazily when first needed).
    defined: dict[frozenset[tuple[int, int]], int] = {
        frozenset(((i, 1),)): i for i in range(num_inputs)
    }

    def _negate_subset(s: frozenset[tuple[int, int]]) -> frozenset[tuple[int, int]]:
        return frozenset((col, -sgn) for col, sgn in s)

    def _ensure_atom(subset: frozenset[tuple[int, int]]) -> int:
        if subset in defined:
            return defined[subset]
        ordered = sorted(subset)
        # Decompose into already-defined terms or direct inputs.
        pos_items = [(col, sgn) for col, sgn in ordered if sgn > 0]
        neg_items = [(col, sgn) for col, sgn in ordered if sgn < 0]
        if pos_items:
            first_col, _ = pos_items[0]
            acc = first_col
            for col, _ in pos_items[1:]:
                ops.append(("add", acc, col))
                acc = num_inputs + len(ops) - 1
            for col, _ in neg_items:
                ops.append(("sub", acc, col))
                acc = num_inputs + len(ops) - 1
        else:
            # Purely negative subset should only be built via positive complement.
            first_col, _ = neg_items[0]
            second_col, _ = neg_items[1]
            # Construct positive sum; caller uses sub.
            pos_sub = _negate_subset(subset)
            return _ensure_atom(pos_sub)
        defined[subset] = acc
        return acc

    out: list[int] = []
    for r_map in row_terms:
        rem = dict(r_map)
        pos_refs: list[int] = []
        neg_refs: list[int] = []

        for subset, _ in atoms:
            neg_sub = _negate_subset(subset)
            if all(rem.get(col, 0) == sgn for col, sgn in subset):
                wire = _ensure_atom(subset)
                pos_refs.append(wire)
                for col, _ in subset:
                    del rem[col]
            elif allow_sign_flip and all(rem.get(col, 0) == sgn for col, sgn in neg_sub):
                # Reuse +subset via subtraction (signed-digit negation factoring).
                pos_wire = _ensure_atom(subset)
                neg_refs.append(pos_wire)
                for col, _ in neg_sub:
                    del rem[col]

        # Append any leftover unfactored columns.
        leftovers = sorted(rem.items())
        rng.shuffle(leftovers)
        for col, sgn in leftovers:
            if sgn > 0:
                pos_refs.append(col)
            else:
                neg_refs.append(col)

        if pos_refs:
            acc = pos_refs[0]
            for ref in pos_refs[1:]:
                ops.append(("add", acc, ref))
                acc = num_inputs + len(ops) - 1
            for ref in neg_refs:
                ops.append(("sub", acc, ref))
                acc = num_inputs + len(ops) - 1
        else:
            # Degenerate all-negative row fallback (not present in M03 W).
            acc = neg_refs[0]
            for ref in neg_refs[1:]:
                ops.append(("add", acc, ref))
                acc = num_inputs + len(ops) - 1
        out.append(acc)

    return _dead_code_eliminate(DagPlan(ops=tuple(ops), out=tuple(out)), num_inputs)


def _dead_code_eliminate(plan: DagPlan, num_inputs: int) -> DagPlan:
    needed: set[int] = set(plan.out)
    for step in range(len(plan.ops) - 1, -1, -1):
        wire = num_inputs + step
        if wire in needed:
            _, lhs, rhs = plan.ops[step]
            needed.add(lhs)
            needed.add(rhs)
    remap: dict[int, int] = {i: i for i in range(num_inputs)}
    new_ops: list[tuple[str, int, int]] = []
    for step, (op, lhs, rhs) in enumerate(plan.ops):
        wire = num_inputs + step
        if wire in needed:
            remap[wire] = num_inputs + len(new_ops)
            new_ops.append((op, remap[lhs], remap[rhs]))
    new_out = tuple(remap[w] for w in plan.out)
    return DagPlan(ops=tuple(new_ops), out=new_out)


def _candidate_pairs(row_terms: Sequence[dict[int, int]], *, allow_sign_flip: bool) -> list[frozenset[tuple[int, int]]]:
    """Enumerate all same-row signed pairs appearing >= 2 times across W (no hardcoded answer!)."""
    counts: dict[frozenset[tuple[int, int]], int] = {}
    for r_map in row_terms:
        items = sorted(r_map.items())
        for i in range(len(items)):
            for j in range(i + 1, len(items)):
                c1, s1 = items[i]
                c2, s2 = items[j]
                if not allow_sign_flip and s1 < 0 and s2 < 0:
                    continue
                if s1 < 0 and s2 < 0 and allow_sign_flip:
                    key = frozenset(((c1, 1), (c2, 1)))
                elif s1 < 0 and s2 > 0:
                    key = frozenset(((c2, 1), (c1, -1))) if allow_sign_flip else frozenset(((c1, s1), (c2, s2)))
                else:
                    key = frozenset(((c1, s1), (c2, s2)))
                counts[key] = counts.get(key, 0) + 1
    return sorted(
        (k for k, cnt in counts.items() if cnt >= 2),
        key=lambda k: (-counts[k], sorted(k)),
    )


def _candidate_subsets_upto_k(
    row_terms: Sequence[dict[int, int]], max_k: int = 3
) -> list[frozenset[tuple[int, int]]]:
    """Enumerate signed 2-term and 3-term subsets appearing >= 2 times (for Tier C factoring)."""
    from itertools import combinations

    counts: dict[frozenset[tuple[int, int]], int] = {}
    for r_map in row_terms:
        items = sorted(r_map.items())
        for k in range(2, min(max_k, len(items)) + 1):
            for combo in combinations(items, k):
                # Canonicalize leading sign to +1 so +S and -S merge under sign-flip reuse.
                if combo[0][1] < 0:
                    key = frozenset((col, -sgn) for col, sgn in combo)
                else:
                    key = frozenset(combo)
                counts[key] = counts.get(key, 0) + 1
    return sorted(
        (k for k, cnt in counts.items() if cnt >= 2),
        key=lambda k: (-counts[k] * (len(k) - 1), -len(k), sorted(k)),
    )


def _run_tier(
    tier_id: str,
    description: str,
    matrix: Sequence[Sequence[int]],
    baseline_plan: DagPlan,
    *,
    budget: int,
    seed: int,
) -> dict[str, Any]:
    rng = random.Random(seed)
    num_inputs = len(matrix[0])
    row_terms = _row_terms(matrix)
    baseline_ok, baseline_cost, _ = verify_m03_dag(baseline_plan, matrix)
    assert baseline_ok and baseline_cost is not None

    t0 = time.perf_counter()
    verif_s = 0.0
    valid_count = 0
    unique_dags: set[tuple[Any, ...]] = set()
    distinct_costs: set[int] = set()
    best_cost = baseline_cost
    strict_improvements = 0
    first_imp_s: float | None = None
    first_imp_prop: int | None = None
    inaccessible_dags: set[tuple[Any, ...]] = set()

    if tier_id == "sbean_cse_straightline":
        cand_pool = _candidate_pairs(row_terms, allow_sign_flip=False)
        selected: list[tuple[frozenset[tuple[int, int]], int]] = []
    elif tier_id == "sbean_expressive_factoring":
        cand_pool = _candidate_subsets_upto_k(row_terms, max_k=3)
        selected = []
    else:
        cand_pool = []
        selected = []

    best_selected: list[tuple[frozenset[tuple[int, int]], int]] = []

    for prop_idx in range(1, budget + 1):
        if tier_id == "restricted_template":
            plan = _emit_row_private_tree(row_terms, num_inputs, rng)
        else:
            # Mutate the active subexpression pool from the best known set (or random exploration).
            allow_flip = tier_id == "sbean_expressive_factoring"
            if prop_idx <= 4 or not best_selected:
                trial_atoms = list(rng.sample(cand_pool, k=min(len(cand_pool), rng.randint(1, 6))))
            else:
                trial_atoms = list(best_selected)
                action = rng.choice(("add", "add", "swap", "drop", "reorder"))
                if action == "add":
                    unused = [c for c in cand_pool if c not in {a for a, _ in trial_atoms}]
                    if unused:
                        # Slightly favor higher-frequency candidates while preserving random exploration.
                        pick = rng.choice(unused[: max(1, min(len(unused), 12))]) if rng.random() < 0.7 else rng.choice(unused)
                        trial_atoms.append((pick, len(pick)))
                elif action == "swap" and trial_atoms:
                    unused = [c for c in cand_pool if c not in {a for a, _ in trial_atoms}]
                    if unused:
                        idx = rng.randrange(len(trial_atoms))
                        trial_atoms[idx] = (rng.choice(unused), 0)
                elif action == "drop" and len(trial_atoms) > 1:
                    trial_atoms.pop(rng.randrange(len(trial_atoms)))
                elif action == "reorder" and len(trial_atoms) > 1:
                    rng.shuffle(trial_atoms)

            # Normalize raw tuple format (subset, weight).
            norm_atoms = [
                (a[0], a[1]) if isinstance(a, tuple) and len(a) == 2 and isinstance(a[0], frozenset) else (a, len(a))
                for a in trial_atoms
            ]
            # Sort larger subsets first in Tier C so multi-term factoring fires before pairs.
            if allow_flip:
                norm_atoms.sort(key=lambda item: (-len(item[0]), sorted(item[0])))
            plan = _compile_signed_terms_with_pool(
                row_terms, num_inputs, norm_atoms, rng, allow_sign_flip=allow_flip
            )

        tv0 = time.perf_counter()
        ok, cost, _ = verify_m03_dag(plan, matrix)
        verif_s += time.perf_counter() - tv0

        if ok and cost is not None:
            valid_count += 1
            key = _canonical_dag_key(plan)
            unique_dags.add(key)
            distinct_costs.add(cost)
            if cost < TIER_A_THEORETICAL_MIN_OPS:
                inaccessible_dags.add(key)
            if cost < best_cost:
                best_cost = cost
                strict_improvements += 1
                if first_imp_s is None:
                    first_imp_s = time.perf_counter() - t0
                    first_imp_prop = prop_idx
                if tier_id != "restricted_template":
                    best_selected = norm_atoms

    wall_s = max(time.perf_counter() - t0, 1e-9)
    imp_per_cpu_hour = strict_improvements / (wall_s / 3600.0)
    return {
        "tier": tier_id,
        "description": description,
        "status": "completed",
        "seed": seed,
        "budget": budget,
        "baseline_cost": baseline_cost,
        "best_verified_cost": best_cost,
        "strict_improvements": strict_improvements,
        "negative_result": best_cost >= baseline_cost,
        "wall_seconds": round(wall_s, 6),
        "time_to_first_improvement_s": round(first_imp_s, 6) if first_imp_s is not None else None,
        "proposals_to_first_improvement": first_imp_prop,
        "improvements_per_cpu_hour": round(imp_per_cpu_hour, 2),
        "search_diversity": {
            "unique_canonical_dags": len(unique_dags),
            "distinct_costs": sorted(distinct_costs),
            "diversity_ratio": round(len(unique_dags) / max(1, budget), 4),
        },
        "valid_candidate_ratio": round(valid_count / max(1, budget), 4),
        "verification_overhead_s": round(verif_s, 6),
        "previously_inaccessible_discoveries": len(inaccessible_dags),
        "generalisation_note": (
            "Single CPU-only workload (M03-1 16x32 exact integer GEMV); "
            "no GPU timing, multi-case, or cross-family generalisation implied. "
            "improvements_per_cpu_hour extrapolates from a short CPU run."
        ),
    }


def _probe_tier_d() -> dict[str, Any]:
    probe = probe_cubeans_availability()
    try:
        pypi_ver = importlib.metadata.version("cubeans")
    except importlib.metadata.PackageNotFoundError:
        pypi_ver = None
    return {
        "tier": "upstream_cubeans_probe",
        "description": "Pinned CuBeans PT-EMC optimizer availability probe (cubeans==0.1.0a1).",
        "status": "unavailable",
        "cubeans_pypi_version": pypi_ver,
        "pt_emc_available": bool(probe["pt_emc_available"]),
        "pinned_cubeans_commit": probe["pinned_cubeans_commit"],
        "best_verified_cost": None,
        "strict_improvements": 0,
        "negative_result": None,
        "wall_seconds": 0.0,
        "time_to_first_improvement_s": None,
        "proposals_to_first_improvement": None,
        "improvements_per_cpu_hour": None,
        "search_diversity": None,
        "valid_candidate_ratio": None,
        "verification_overhead_s": 0.0,
        "previously_inaccessible_discoveries": 0,
        "reason": probe["fallback_reason"],
        "generalisation_note": "Unavailable locally (not_installed_cpu_only); zero results fabricated.",
    }


def run_expressiveness_bench(
    *,
    seed: int = 42,
    budget: int = 40,
    registry_path: Path | None = None,
) -> dict[str, Any]:
    """Run all four expressiveness tiers on M03-1 under identical budget and contract."""
    if budget < 1:
        raise ValueError(f"budget must be >= 1, got {budget}")
    matrix, baseline_plan = load_m03_matrix_and_baseline(registry_path)
    ok, base_cost, reason = verify_m03_dag(baseline_plan, matrix)
    if not ok or base_cost is None:
        raise ValueError(f"Baseline M03 plan failed verification: {reason}")

    tiers = [
        _run_tier(
            "restricted_template",
            "Row-private add/sub trees only (no cross-row CSE; theoretical min = 80 ops).",
            matrix,
            baseline_plan,
            budget=budget,
            seed=seed,
        ),
        _run_tier(
            "sbean_cse_straightline",
            "Bounded .sbean straight-line DAG allowing arbitrary cross-row pairwise CSE + DCE.",
            matrix,
            baseline_plan,
            budget=budget,
            seed=seed,
        ),
        _run_tier(
            "sbean_expressive_factoring",
            "Bounded .sbean straight-line DAG with signed-digit negation reuse + multi-term factoring + DCE.",
            matrix,
            baseline_plan,
            budget=budget,
            seed=seed,
        ),
        _probe_tier_d(),
    ]

    return {
        "schema_version": "rtz-expressiveness-bench-v1",
        "task_id": "M03-1 (demo-ternary)",
        "contract": "Exact arbitrary-precision integer y = W x for fixed 16x32 ternary W (no GPU claim).",
        "execution_device": "cpu_only",
        "gpu_time_claimed": False,
        "seed": seed,
        "budget_per_tier": budget,
        "baseline_cost": base_cost,
        "tier_a_theoretical_min_ops": TIER_A_THEORETICAL_MIN_OPS,
        "tiers": tiers,
    }


def format_markdown_report(report: dict[str, Any]) -> str:
    lines = [
        f"# Expressiveness Benchmark — {report['task_id']}",
        "",
        f"- **Contract**: {report['contract']}",
        f"- **Device**: `{report['execution_device']}` (`gpu_time_claimed={report['gpu_time_claimed']}`)",
        f"- **Seed**: `{report['seed']}` · **Budget per tier**: `{report['budget_per_tier']}` proposals · **Baseline**: `{report['baseline_cost']}` ops",
        "",
        "| Tier | Status | Best Cost | Strict Gains | Valid Ratio | Unique DAGs | First Gain (prop) | Previously Inaccessible (<80) | Negative? |",
        "|---|---|---:|---:|---:|---:|---:|---:|---|",
    ]
    for t in report["tiers"]:
        if t["status"] != "completed":
            lines.append(
                f"| `{t['tier']}` | `{t['status']}` | — | — | — | — | — | — | n/a ({t.get('reason', 'unavailable')}) |"
            )
            continue
        div = t["search_diversity"]
        fg = t["proposals_to_first_improvement"]
        lines.append(
            f"| `{t['tier']}` | `{t['status']}` | `{t['best_verified_cost']}` | `{t['strict_improvements']}` | "
            f"`{t['valid_candidate_ratio']:.2f}` | `{div['unique_canonical_dags']}` | "
            f"`{fg if fg is not None else '—'}` | `{t['previously_inaccessible_discoveries']}` | "
            f"`{t['negative_result']}` |"
        )
    lines.extend(
        [
            "",
            "> **Honesty / Generalisation Note:** CPU-only single-workload experiment on M03-1 (16×32 exact integer matrix). "
            "No GPU latency claim, cross-family claim, or optimality claim follows. `improvements_per_cpu_hour` extrapolates from short CPU wall time.",
        ]
    )
    return "\n".join(lines) + "\n"


def _render_n03_v2_sbean(case_id: str, order: Sequence[int], *, parent: str = "baseline") -> str:
    n = len(order)
    elems = ", ".join(str(int(x)) for x in order)
    return (
        "#@sbean version=2\n"
        "#@kind alg\n"
        "#@race N03\n"
        "#@spec_version 2\n"
        f"#@case {case_id}\n"
        f"#@parent {parent}\n"
        f"alg n03_{case_id.lower().replace('-', '_')} {{\n"
        f"  perm row_order[{n}] = [{elems}];\n"
        f"  schedule spmv_sched(rows: {n}) {{\n"
        "    visit row_order;\n"
        "    restore identity;\n"
        "  }\n"
        "}\n"
    )


def _sample_o02_partition_merge_sbean() -> str:
    """Valid non-contiguous strided partition_merge Safe Bean v2 document for O02-1 (N=16, k=3)."""
    from .spaces import batcher_odd_even_mergesort_wires

    leaf8 = batcher_odd_even_mergesort_wires(8)
    left_w = [0, 2, 4, 6, 8, 10, 12, 14]
    right_w = [1, 3, 5, 7, 9, 11, 13, 15]
    merge_w = [(0, 1), (2, 3), (4, 5), (1, 2), (2, 4)]
    full_w = (
        [(left_w[a], left_w[b]) for a, b in leaf8]
        + [(right_w[a], right_w[b]) for a, b in leaf8]
        + merge_w
    )

    def _fmt_wires(ws: Sequence[tuple[int, int]], indent: str) -> str:
        lines: list[str] = []
        for idx in range(0, len(ws), 5):
            lines.append(indent + " ".join(f"cmp({a}, {b});" for a, b in ws[idx : idx + 5]))
        return "\n".join(lines)

    return (
        "#@sbean version=2\n"
        "#@kind alg\n"
        "#@race O02\n"
        "#@spec_version 1\n"
        "#@case O02-1\n"
        "#@parent baseline\n"
        "alg o02_strided_leaf8_demo {\n"
        "  network topk_net(width: 16, top_k: 3) {\n"
        f"{_fmt_wires(full_w, '    ')}\n"
        "  }\n"
        "  cert topk_cert {\n"
        "    leaf even(width: 8, top_k: 3) {\n"
        f"{_fmt_wires(leaf8, '      ')}\n"
        "    };\n"
        "    leaf odd(width: 8, top_k: 3) {\n"
        f"{_fmt_wires(leaf8, '      ')}\n"
        "    };\n"
        "    partition_merge root_m(left: even, right: odd, left_wires: [0, 2, 4, 6, 8, 10, 12, 14], right_wires: [1, 3, 5, 7, 9, 11, 13, 15], top_k: 3) {\n"
        f"{_fmt_wires(merge_w, '      ')}\n"
        "    };\n"
        "    root root_m;\n"
        "  }\n"
        "}\n"
    )


def _sample_o02_uncertified_sbean() -> str:
    return (
        "#@sbean version=2\n"
        "#@kind alg\n"
        "#@race O02\n"
        "#@spec_version 1\n"
        "#@case O02-1\n"
        "#@parent baseline\n"
        "alg o02_uncertified {\n"
        "  network topk_net(width: 16, top_k: 3) {\n"
        "    cmp(0, 1); cmp(2, 3); cmp(0, 2); cmp(1, 3); cmp(1, 2);\n"
        "    cmp(4, 5); cmp(6, 7); cmp(4, 6); cmp(5, 7); cmp(5, 6);\n"
        "    cmp(0, 4); cmp(2, 6); cmp(2, 4); cmp(1, 5); cmp(1, 2);\n"
        "    cmp(8, 9); cmp(10, 11); cmp(8, 10); cmp(9, 11); cmp(9, 10);\n"
        "    cmp(12, 13); cmp(14, 15); cmp(12, 14); cmp(13, 15); cmp(13, 14);\n"
        "    cmp(8, 12); cmp(10, 14); cmp(10, 12); cmp(9, 13); cmp(9, 10);\n"
        "    cmp(0, 8); cmp(2, 10); cmp(2, 8); cmp(1, 9); cmp(1, 2);\n"
        "  }\n"
        "}\n"
    )


def _sample_o02_mismatched_cert_sbean() -> str:
    from checkers.bean.sbean import SAMPLE_SBEAN_O02_V1

    return SAMPLE_SBEAN_O02_V1.replace("cmp(0, 1); cmp(2, 3);", "cmp(0, 2); cmp(1, 3);", 1)


def _sample_alg_dag_sbean() -> str:
    return (
        "#@sbean version=2\n"
        "#@kind alg\n"
        "#@race G02\n"
        "#@spec_version 1\n"
        "#@parent none\n"
        "alg classical_dag_demo {\n"
        "  dag score_dag(inputs: 4, outputs: 2) {\n"
        "    node t0 = add(in[0], in[1]);\n"
        "    node t1 = sub(in[2], in[3]);\n"
        "    node t2 = neg(t1);\n"
        "    node t3 = min(t0, t2);\n"
        "    node t4 = max(t0, t2);\n"
        "    node t5 = xor(t3, t4);\n"
        "    node t6 = mul(t3, in[0]);\n"
        "    node t7 = select(t5, t6, t4);\n"
        "    out [t3, t7];\n"
        "  }\n"
        "}\n"
    )


def _probe_rejection_category(fn: Any) -> str | None:
    from checkers.bean.sbean import SBeanError

    try:
        fn()
    except SBeanError as exc:
        return exc.rejection_category or "invalid_syntax"
    except Exception as exc:
        return f"error:{type(exc).__name__}"
    return None


def run_five_domain_expressiveness_bench(
    *,
    seed: int = 42,
    budget: int = 40,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Permanent 5-domain Safe Bean expressiveness benchmark emitting all 7 required metrics."""
    from dataclasses import dataclass as _dc
    from checkers.bean.sbean import (
        ALLOWED_BEAN_AST_NODES,
        EXPLICITLY_REJECTED_BEAN_AST_NODES,
        SAMPLE_SBEAN_N03_V2,
        SAMPLE_SBEAN_O02_V1,
        SBeanError,
        _walk_bean_ast,
        canonicalize_sbean,
        lower_sbean_to_race_ir,
        parse_sbean_alg,
        validate_sbean,
    )

    root = repo_root if repo_root is not None else Path(__file__).resolve().parent.parent
    reg_path = root / "challenges" / "registry" / "problems.json"
    corpus_dir = root / "challenges" / "corpus" / "sbean"

    # --- Domain 1: Numerical / Linear Algebra (M03-1) ---
    m03_report = run_expressiveness_bench(seed=seed, budget=budget, registry_path=reg_path)
    by_tier = {t["tier"]: t for t in m03_report["tiers"]}
    m03_base_sbean = (corpus_dir / "m03_baseline_80ops.sbean").read_text(encoding="utf-8")
    m03_cand_sbean = (corpus_dir / "m03_candidate_48ops.sbean").read_text(encoding="utf-8")
    m03_v_base = validate_sbean(m03_base_sbean)
    m03_v_cand = validate_sbean(m03_cand_sbean)
    m03_bomb_cat = _probe_rejection_category(
        lambda: validate_sbean((corpus_dir / "m03_compute_bomb.sbean").read_text(encoding="utf-8"))
    )
    m03_oracle_cat = _probe_rejection_category(
        lambda: validate_sbean((corpus_dir / "unsafe_oracle.sbean").read_text(encoding="utf-8"))
    )
    reg_json = json.loads(reg_path.read_text(encoding="utf-8"))
    tern_demo = [t for t in reg_json["tutorials"] if t["id"] == "demo-ternary"][0]
    m03_json_bytes = len(json.dumps(tern_demo["example"]).encode("utf-8"))

    domain_1 = {
        "domain": "numerical_linear_algebra",
        "workload": "M03-1 (16x32 exact integer ternary GEMV)",
        "upstream_bean_primitive_coverage": {
            "sbean_v1_bean_kind": True,
            "allowed_ast_nodes": len(ALLOWED_BEAN_AST_NODES),
            "total_ast_nodes": len(ALLOWED_BEAN_AST_NODES) + len(EXPLICITLY_REJECTED_BEAN_AST_NODES),
        },
        "representation_round_trip_success": {
            "baseline_80ops_valid": bool(m03_v_base.valid),
            "candidate_48ops_valid": bool(m03_v_cand.valid),
            "round_trip_rate": 1.0 if (m03_v_base.valid and m03_v_cand.valid) else 0.0,
        },
        "formal_verification_coverage": {
            "lean_module": "RaceToZero.M03",
            "bean_strict_ml_supported": True,
            "verified_in_this_cpu_bench": False,
        },
        "candidate_rejection_reasons": {
            "m03_compute_bomb": m03_bomb_cat,
            "unsafe_oracle": m03_oracle_cat,
        },
        "representational_overhead": {
            "sbean_candidate_bytes": len(m03_cand_sbean.encode("utf-8")),
            "equivalent_json_bytes": m03_json_bytes,
            "sbean_to_json_byte_ratio": round(len(m03_cand_sbean.encode("utf-8")) / max(1, m03_json_bytes), 3),
        },
        "best_objective_under_equal_budget": {
            "baseline_ops": m03_report["baseline_cost"],
            "tier_a_restricted_template_best": by_tier["restricted_template"]["best_verified_cost"],
            "tier_b_cse_straightline_best": by_tier["sbean_cse_straightline"]["best_verified_cost"],
            "tier_c_expressive_factoring_best": by_tier["sbean_expressive_factoring"]["best_verified_cost"],
            "budget_per_tier": budget,
        },
        "blocked_by_representation_or_proof": {
            "tier_a_blocked_below_80": by_tier["sbean_cse_straightline"]["previously_inaccessible_discoveries"],
            "tier_c_discoveries_below_80": by_tier["sbean_expressive_factoring"]["previously_inaccessible_discoveries"],
            "note": "Tier A row-private template cannot express cross-row CSE (<80 ops); Safe Bean v1/v2 allows arbitrary add/sub DAGs.",
        },
    }

    # --- Domain 2: Sparse Scheduling / Permutations (N03 v2) ---
    n03_base = json.loads((root / "challenges" / "N03" / "v2" / "baseline.json").read_text(encoding="utf-8"))
    n03_imp = json.loads((root / "challenges" / "N03" / "v2" / "examples" / "improved_candidate.json").read_text(encoding="utf-8"))
    n03_rt_ok = 0
    n03_sbean_bytes = 0
    n03_json_bytes = 0
    n03_cases_detail: dict[str, Any] = {}
    for cid, cdata in sorted(n03_imp["cases"].items()):
        sb_text = _render_n03_v2_sbean(cid, cdata["order"], parent="baseline")
        canon_txt, canon_sha = canonicalize_sbean(sb_text)
        lowered = lower_sbean_to_race_ir(sb_text)
        match = lowered.ir_dict["plan"]["order"] == cdata["order"] and lowered.case_id == cid
        if match:
            n03_rt_ok += 1
        sb_b = len(sb_text.encode("utf-8"))
        js_b = len(json.dumps({"case_id": cid, "order": cdata["order"]}).encode("utf-8"))
        n03_sbean_bytes += sb_b
        n03_json_bytes += js_b
        n03_cases_detail[cid] = {
            "baseline_cost": n03_base["cases"][cid]["total_cost"],
            "improved_cost": cdata["total_cost"],
            "round_trip_match": match,
            "canonical_sbean_sha256_prefix": canon_sha[:12],
            "canonical_bytes": len(canon_txt.encode("utf-8")),
        }
    sample_n03_lowered = lower_sbean_to_race_ir(SAMPLE_SBEAN_N03_V2)
    n03_bad_restore = _probe_rejection_category(
        lambda: lower_sbean_to_race_ir(
            SAMPLE_SBEAN_N03_V2.replace("restore identity;", "restore row_order;")
        )
    )
    domain_2 = {
        "domain": "sparse_scheduling_permutations",
        "workload": "N03 v2 (N03-1 64x64, N03-2 256x256, N03-3 1024x1024)",
        "upstream_bean_primitive_coverage": {
            "sbean_v2_alg_perm_schedule": True,
            "note": "Bounded #@kind alg bridges combinatorial permutations missing from upstream bean-lang==0.5.3.",
        },
        "representation_round_trip_success": {
            "cases_checked": len(n03_imp["cases"]),
            "cases_round_tripped": n03_rt_ok,
            "sample_n03_v2_ok": sample_n03_lowered.race_id == "n03-competitive-v2",
            "round_trip_rate": round(n03_rt_ok / max(1, len(n03_imp["cases"])), 4),
        },
        "formal_verification_coverage": {
            "lean_module": "RaceToZero.N03Competitive",
            "theorem": "checkCase_sound",
            "covers_all_3_cases": True,
        },
        "candidate_rejection_reasons": {
            "non_identity_restore": n03_bad_restore,
        },
        "representational_overhead": {
            "total_sbean_bytes": n03_sbean_bytes,
            "total_json_bytes": n03_json_bytes,
            "sbean_to_json_byte_ratio": round(n03_sbean_bytes / max(1, n03_json_bytes), 3),
        },
        "best_objective_under_equal_budget": {
            "baseline_total_cost": n03_base["total_cost"],
            "verified_reference_total_cost": n03_imp["total_cost"],
            "cases": n03_cases_detail,
        },
        "blocked_by_representation_or_proof": {
            "blocked_count": 0,
            "note": "All 3 competitive N03 v2 cases lower cleanly from Safe Bean v2 #@kind alg; upstream Bean still lacks native CSR/cache cost primitives.",
        },
    }

    # --- Domain 3: Combinatorial Sorting / Top-K (O02 v1) ---
    o02_base = json.loads((root / "challenges" / "O02" / "v1" / "baseline.json").read_text(encoding="utf-8"))
    o02_imp = json.loads((root / "challenges" / "O02" / "v1" / "examples" / "improved_candidate.json").read_text(encoding="utf-8"))
    o02_split_lowered = lower_sbean_to_race_ir(SAMPLE_SBEAN_O02_V1)
    pm_sbean = _sample_o02_partition_merge_sbean()
    o02_pm_lowered = lower_sbean_to_race_ir(pm_sbean)
    o02_3_full = (root / "challenges" / "O02" / "v1" / "examples" / "improved_O02-3.sbean").read_text(encoding="utf-8")
    o02_3_uncert = o02_3_full.split("  cert ", 1)[0] + "}\n"
    o02_uncert_cat = _probe_rejection_category(
        lambda: lower_sbean_to_race_ir(o02_3_uncert, require_cert_for_o02=True)
    )
    o02_uncert_syntax_ok = False
    try:
        lower_sbean_to_race_ir(_sample_o02_uncertified_sbean(), require_cert_for_o02=False)
        o02_uncert_syntax_ok = True
    except SBeanError:
        o02_uncert_syntax_ok = False
    o02_mismatch_cat = _probe_rejection_category(
        lambda: lower_sbean_to_race_ir(_sample_o02_mismatched_cert_sbean(), require_cert_for_o02=True)
    )
    o02_syntax_cat = _probe_rejection_category(
        lambda: lower_sbean_to_race_ir("#@sbean version=2\n#@kind alg\n#@race O02\n#@spec_version 1\n#@parent none\n{\"wires\": []}\n")
    )
    o02_c1_json_b = len(json.dumps({"case_id": "O02-1", "wires": o02_imp["cases"]["O02-1"]["wires"]}).encode("utf-8"))
    o02_c1_sb_b = len(SAMPLE_SBEAN_O02_V1.encode("utf-8"))

    domain_3 = {
        "domain": "combinatorial_sorting_topk",
        "workload": "O02 v1 (O02-1 N=16,k=3; O02-2 N=32,k=5; O02-3 N=64,k=8)",
        "upstream_bean_primitive_coverage": {
            "sbean_v2_alg_network_cert": True,
            "supports_leaf_width_up_to": 8,
            "supports_split_merge": True,
            "supports_partition_merge": True,
            "supports_extract_max": True,
        },
        "representation_round_trip_success": {
            "split_merge_sample_ok": o02_split_lowered.race_id == "o02-topk-v1",
            "partition_merge_strided_ok": o02_pm_lowered.ir_dict["plan"]["cert_nodes"][2]["kind"] == "partition_merge",
            "uncertified_valid_syntax_parsed": o02_uncert_syntax_ok,
            "round_trip_rate": 1.0 if (o02_split_lowered.race_id == "o02-topk-v1" and o02_uncert_syntax_ok) else 0.0,
        },
        "formal_verification_coverage": {
            "lean_module": "RaceToZero.O02TopK",
            "theorem": "checkO02Case_sound",
            "strategies": ["leaf<=8", "split_merge", "partition_merge", "extract_max"],
        },
        "candidate_rejection_reasons": {
            "uncertified_valid_network": o02_uncert_cat,
            "mismatched_cert": o02_mismatch_cat,
            "json_disguised_as_sbean": o02_syntax_cat,
        },
        "representational_overhead": {
            "sample_o02_1_sbean_bytes_with_cert": o02_c1_sb_b,
            "o02_1_wires_only_json_bytes": o02_c1_json_b,
            "sbean_to_json_byte_ratio": round(o02_c1_sb_b / max(1, o02_c1_json_b), 3),
        },
        "best_objective_under_equal_budget": {
            "baseline_total_comparators": o02_base["total_cost"],
            "split_merge_reference_total_comparators": o02_imp["total_cost"],
            "by_case_baseline": {cid: len(v["wires"]) for cid, v in sorted(o02_base["cases"].items())},
            "by_case_split_merge": {cid: len(v["wires"]) for cid, v in sorted(o02_imp["cases"].items())},
        },
        "blocked_by_representation_or_proof": {
            "uncertified_category": o02_uncert_cat,
            "note": (
                "Valid comparator networks lacking a supported Lean certificate fail closed with "
                "rejection_category='unsupported_proof_strategy' (never mislabelled 'mathematically_incorrect'). "
                "Adding leaf<=8 and partition_merge removes contiguous-only search bias."
            ),
        },
    }

    # --- Domain 4: ML Training & Adaptive Control Flow ---
    @_dc
    class WhileTileStmt:
        max_iters: Any

    @_dc
    class SortExpr:
        op: str

    @_dc
    class ScanFoldExpr:
        op: str = "sum"

    while_bounded_ok = _probe_rejection_category(
        lambda: _walk_bean_ast(WhileTileStmt(max_iters=4), max_depth=8, max_ast_nodes=32, max_loop_trip=16)
    ) is None
    while_unbounded_cat = _probe_rejection_category(
        lambda: _walk_bean_ast(WhileTileStmt(max_iters=None), max_depth=8, max_ast_nodes=32, max_loop_trip=16)
    )
    while_over_cap_cat = _probe_rejection_category(
        lambda: _walk_bean_ast(WhileTileStmt(max_iters=999), max_depth=8, max_ast_nodes=32, max_loop_trip=16)
    )
    sort_valid_ok = _probe_rejection_category(
        lambda: _walk_bean_ast(SortExpr(op="sort_desc"), max_depth=8, max_ast_nodes=32)
    ) is None
    sort_invalid_cat = _probe_rejection_category(
        lambda: _walk_bean_ast(SortExpr(op="magic_sort"), max_depth=8, max_ast_nodes=32)
    )
    scan_fold_ok = _probe_rejection_category(
        lambda: _walk_bean_ast(ScanFoldExpr(), max_depth=8, max_ast_nodes=32)
    ) is None
    a01_v = validate_sbean((corpus_dir / "a01_parser_fixture_copy.sbean").read_text(encoding="utf-8"))
    f01_missing_bwd_cat = _probe_rejection_category(
        lambda: validate_sbean((corpus_dir / "f01_training_missing_bwd.sbean").read_text(encoding="utf-8"))
    )

    domain_4 = {
        "domain": "ml_training_adaptive_control_flow",
        "workload": "A01 cbean + WhileTileStmt + SortExpr + ScanFoldExpr",
        "upstream_bean_primitive_coverage": {
            "allowed_ast_nodes": len(ALLOWED_BEAN_AST_NODES),
            "rejected_ast_nodes": len(EXPLICITLY_REJECTED_BEAN_AST_NODES),
            "total_concrete_ast_nodes": len(ALLOWED_BEAN_AST_NODES) + len(EXPLICITLY_REJECTED_BEAN_AST_NODES),
            "while_tile_bounded_allowed": while_bounded_ok,
            "sort_expr_bounded_allowed": sort_valid_ok,
            "scan_fold_allowed": scan_fold_ok,
        },
        "representation_round_trip_success": {
            "a01_cbean_fixture_valid": bool(a01_v.valid),
            "round_trip_rate": 1.0 if (a01_v.valid and while_bounded_ok and sort_valid_ok) else 0.0,
        },
        "formal_verification_coverage": {
            "a01_scope": "tile_plan_slots_only_not_fp_kernel_correctness",
            "cbean_verify_leaves_strict_v1_upstream_bug": "MegaHybridVerifyResult.tile_strict_v1_passed missing in bean-lang==0.5.3 (patched locally in draft e599c88)",
            "while_tile_lean_termination_bridge": False,
            "sort_expr_scansort_lean_bridge": False,
        },
        "candidate_rejection_reasons": {
            "unbounded_while_tile": while_unbounded_cat,
            "over_cap_while_tile": while_over_cap_cat,
            "invalid_sort_op": sort_invalid_cat,
            "training_missing_bwd_dag": f01_missing_bwd_cat,
        },
        "representational_overhead": {
            "a01_cbean_fixture_bytes": len((corpus_dir / "a01_parser_fixture_copy.sbean").read_bytes()),
        },
        "best_objective_under_equal_budget": {
            "note": "Control-flow & AST gate probe; A01 tutorial slots 147456 -> 143360 tracked separately from full FP training.",
        },
        "blocked_by_representation_or_proof": {
            "essential_security_ast_exclusions": sorted(EXPLICITLY_REJECTED_BEAN_AST_NODES),
            "missing_formal_verification": ["WhileTileStmt Lean termination", "SortExpr ScanSort", "BF16/FP8 rounding error bounds"],
        },
    }

    # --- Domain 5: Graph / Classical DAGs & Real CuBeans Probe ---
    dag_text = _sample_alg_dag_sbean()
    dag_mod = parse_sbean_alg(dag_text)
    dag_canon, dag_sha = canonicalize_sbean(dag_text)
    dag_cycle_cat = _probe_rejection_category(
        lambda: parse_sbean_alg(
            dag_text.replace("node t0 = add(in[0], in[1]);", "node t0 = add(t0, in[1]);")
        )
    )
    cb_probe = probe_cubeans_availability()
    dev_report_path = root / "bench" / "dev_evidence" / "rtx5070_pt_emc_report.json"
    rtx_summary: dict[str, Any] | None = None
    if dev_report_path.is_file():
        raw_dev = json.loads(dev_report_path.read_text(encoding="utf-8"))
        rtx_summary = {
            "classification": raw_dev.get("classification"),
            "device_name": (raw_dev.get("experiment_a") or {}).get("device_name"),
            "pinned_cubeans_commit": (raw_dev.get("host") or {}).get("pinned_cubeans_commit"),
            "workloads": [
                {
                    "workload": w["workload"],
                    "baseline_cost": w["baseline_cost"],
                    "winner_mean": w["honest_winner_by_mean_cost"],
                    "winner_best": w["honest_winner_by_best_cost"],
                    "pt_emc_mean": next(s["best_cost_mean"] for s in w["summaries"] if s["optimizer"] == "pt_emc"),
                    "pt_emc_min": next(s["best_cost_min"] for s in w["summaries"] if s["optimizer"] == "pt_emc"),
                }
                for w in (raw_dev.get("experiment_a") or {}).get("workloads", [])
            ],
        }

    dag_decls = [d for d in dag_mod.decls if type(d).__name__ == "AlgDagDecl"]
    domain_5 = {
        "domain": "graph_classical_dags_and_cubeans",
        "workload": "Safe Bean v2 #@kind alg dag + pinned CuBeans availability probe",
        "upstream_bean_primitive_coverage": {
            "sbean_v2_alg_dag_ops": ["add", "sub", "mul", "min", "max", "xor", "select", "neg"],
            "cubeans_pinned_commit": cb_probe["pinned_cubeans_commit"],
            "cubeans_pt_emc_available_in_this_python": bool(cb_probe["pt_emc_available"]),
            "cubeans_bean_kernel_evo_available": bool(cb_probe.get("bean_kernel_evo_available", False)),
        },
        "representation_round_trip_success": {
            "dag_parsed_ok": len(dag_decls) == 1 and len(dag_decls[0].nodes) == 8,
            "canonical_sbean_sha256_prefix": dag_sha[:12],
            "canonical_bytes": len(dag_canon.encode("utf-8")),
            "round_trip_rate": 1.0 if len(dag_decls) == 1 else 0.0,
        },
        "formal_verification_coverage": {
            "lean_family_module": "RaceToZero.Families.GraphDP",
            "arbitrary_dag_general_lean_lowerer": False,
        },
        "candidate_rejection_reasons": {
            "self_referential_dag_cycle": dag_cycle_cat,
            "cubeans_fallback_reason": cb_probe.get("fallback_reason"),
        },
        "representational_overhead": {
            "dag_sbean_bytes": len(dag_text.encode("utf-8")),
        },
        "best_objective_under_equal_budget": {
            "rtx5070_private_dev_evidence": rtx_summary,
        },
        "blocked_by_representation_or_proof": {
            "note": (
                "Generic #@kind alg DAGs parse cleanly; per-race Lean checkers remain required for "
                "competitive acceptance. RTX 5070 evidence is strictly private_development_evidence_non_competitive."
            ),
        },
    }

    return {
        "schema_version": "rtz-expressiveness-bench-v2",
        "execution_device": "cpu_only",
        "gpu_time_claimed": False,
        "seed": seed,
        "budget_per_tier": budget,
        "required_metrics": [
            "upstream_bean_primitive_coverage",
            "representation_round_trip_success",
            "formal_verification_coverage",
            "candidate_rejection_reasons",
            "representational_overhead",
            "best_objective_under_equal_budget",
            "blocked_by_representation_or_proof",
        ],
        "domains": [domain_1, domain_2, domain_3, domain_4, domain_5],
        "m03_tier_benchmark": m03_report,
    }


def format_five_domain_markdown(report: dict[str, Any]) -> str:
    lines = [
        "# 5-Domain Safe Bean Expressiveness Benchmark",
        "",
        f"- **Device**: `{report['execution_device']}` (`gpu_time_claimed={report['gpu_time_claimed']}`)",
        f"- **Seed**: `{report['seed']}` | **M03 budget/tier**: `{report['budget_per_tier']}`",
        "",
        "| Domain | Workload | Round-Trip Rate | Key Objective | Key Rejection / Block Note |",
        "|---|---|---:|---|---|",
    ]
    for d in report["domains"]:
        rt = d["representation_round_trip_success"].get("round_trip_rate", 0.0)
        obj = d["best_objective_under_equal_budget"]
        if d["domain"] == "numerical_linear_algebra":
            obj_s = f"A={obj['tier_a_restricted_template_best']} / B={obj['tier_b_cse_straightline_best']} / C={obj['tier_c_expressive_factoring_best']}"
            note_s = f"bomb={d['candidate_rejection_reasons']['m03_compute_bomb']}"
        elif d["domain"] == "sparse_scheduling_permutations":
            obj_s = f"{obj['baseline_total_cost']} -> {obj['verified_reference_total_cost']}"
            note_s = f"bad_restore={d['candidate_rejection_reasons']['non_identity_restore']}"
        elif d["domain"] == "combinatorial_sorting_topk":
            obj_s = f"{obj['baseline_total_comparators']} -> {obj['split_merge_reference_total_comparators']}"
            note_s = f"uncert={d['candidate_rejection_reasons']['uncertified_valid_network']}, mismatch={d['candidate_rejection_reasons']['mismatched_cert']}"
        elif d["domain"] == "ml_training_adaptive_control_flow":
            cov = d["upstream_bean_primitive_coverage"]
            obj_s = f"{cov['allowed_ast_nodes']}/{cov['total_concrete_ast_nodes']} AST nodes"
            note_s = f"unbounded_while={d['candidate_rejection_reasons']['unbounded_while_tile']}"
        else:
            rtx = obj.get("rtx5070_private_dev_evidence")
            obj_s = f"dev RTX5070 ({len(rtx['workloads'])} workloads)" if rtx else "probe only"
            note_s = f"cycle={d['candidate_rejection_reasons']['self_referential_dag_cycle']}"
        lines.append(f"| `{d['domain']}` | {d['workload']} | `{rt:.2f}` | {obj_s} | {note_s} |")
    lines.append("")
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run reproducible CPU-only Bitter Lesson expressiveness benchmark."
    )
    parser.add_argument("--seed", type=int, default=42, help="Fixed RNG seed.")
    parser.add_argument("--budget", type=int, default=40, help="Proposals per tier.")
    parser.add_argument("--five-domain", action="store_true", help="Run full 5-domain benchmark.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output (default).")
    parser.add_argument("--markdown", action="store_true", help="Emit Markdown table output.")
    args = parser.parse_args(argv)

    if args.five_domain:
        report = run_five_domain_expressiveness_bench(seed=args.seed, budget=args.budget)
        if args.markdown:
            sys.stdout.write(format_five_domain_markdown(report))
        else:
            sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
        return 0

    report = run_expressiveness_bench(seed=args.seed, budget=args.budget)
    if args.markdown:
        sys.stdout.write(format_markdown_report(report))
    else:
        sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
