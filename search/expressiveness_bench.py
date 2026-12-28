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


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run reproducible CPU-only Bitter Lesson expressiveness benchmark on M03-1."
    )
    parser.add_argument("--seed", type=int, default=42, help="Fixed RNG seed.")
    parser.add_argument("--budget", type=int, default=40, help="Proposals per tier.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output (default).")
    parser.add_argument("--markdown", action="store_true", help="Emit Markdown table output.")
    args = parser.parse_args(argv)

    report = run_expressiveness_bench(seed=args.seed, budget=args.budget)
    if args.markdown:
        sys.stdout.write(format_markdown_report(report))
    else:
        sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
