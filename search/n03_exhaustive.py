# SPDX-License-Identifier: Apache-2.0
"""Exact lexicographic enumeration of all 8! = 40,320 N03 (demo-spmv) permutations.

Practice-only scope: optimality of 12 reads (17 tied orders, first reached at
trial 1,235 with [0, 2, 6, 3, 4, 7, 1, 5]) holds solely for the eight-row
demo-spmv tutorial under an empty 3-block fully associative LRU cache preserving
in-row access order. No GPU timing or competitive race claim follows.
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
import sys
import time
from typing import Any, Sequence

DEFAULT_REGISTRY_PATH = (
    Path(__file__).resolve().parent.parent / "challenges" / "registry" / "problems.json"
)

EXPECTED_TOTAL_PERMUTATIONS = 40_320
EXPECTED_BASELINE_COST = 21
EXPECTED_OPTIMAL_COST = 12
EXPECTED_TIED_OPTIMAL_COUNT = 17
EXPECTED_FIRST_OPTIMAL: tuple[int, ...] = (0, 2, 6, 3, 4, 7, 1, 5)
EXPECTED_STAIRCASE: tuple[tuple[int, int], ...] = (
    (1, 21),
    (3, 20),
    (5, 18),
    (61, 17),
    (74, 16),
    (472, 15),
    (781, 14),
    (1235, 12),
)


def load_n03_spec(registry_path: Path | None = None) -> dict[str, Any]:
    """Load and validate the demo-spmv tutorial specification from the registry JSON."""
    path = registry_path if registry_path is not None else DEFAULT_REGISTRY_PATH
    with path.open("r", encoding="utf-8") as fh:
        registry = json.load(fh)
    tutorials = registry.get("tutorials")
    if not isinstance(tutorials, list):
        raise ValueError("Registry missing 'tutorials' list")
    matches = [item for item in tutorials if isinstance(item, dict) and item.get("id") == "demo-spmv"]
    if len(matches) != 1:
        raise ValueError(f"Expected exactly one demo-spmv tutorial, found {len(matches)}")
    spec = matches[0]
    rows = spec.get("block_columns_by_row")
    if not isinstance(rows, list) or len(rows) != 8:
        raise ValueError("demo-spmv must define exactly 8 block rows")
    for idx, row in enumerate(rows):
        if not isinstance(row, list) or not all(isinstance(v, int) and not isinstance(v, bool) and 0 <= v < 8 for v in row):
            raise ValueError(f"Invalid block column list at row {idx}: {row!r}")
    return spec


def _lru_misses_cap3(perm: Sequence[int], rows: tuple[tuple[int, ...], ...]) -> int:
    # Fast exact 3-block fully associative LRU: c0 is LRU, c2 is MRU; -1 means empty.
    c0 = -1
    c1 = -1
    c2 = -1
    misses = 0
    for row_idx in perm:
        for block in rows[row_idx]:
            if block == c2:
                continue
            if block == c1:
                c1 = c2
                c2 = block
            elif block == c0:
                c0 = c1
                c1 = c2
                c2 = block
            else:
                misses += 1
                c0 = c1
                c1 = c2
                c2 = block
    return misses


def _lru_misses_generic(perm: Sequence[int], rows: tuple[tuple[int, ...], ...], cache_cap: int) -> int:
    cache: list[int] = []
    misses = 0
    for row_idx in perm:
        for block in rows[row_idx]:
            if block in cache:
                cache.remove(block)
                cache.append(block)
            else:
                misses += 1
                if len(cache) >= cache_cap:
                    cache.pop(0)
                cache.append(block)
    return misses


def evaluate_n03_permutation(
    perm: Sequence[int],
    rows: Sequence[Sequence[int]],
    *,
    cache_cap: int = 3,
) -> int:
    """Validate a permutation of 0..len(rows)-1 and return exact LRU miss count."""
    n = len(rows)
    if cache_cap < 1:
        raise ValueError(f"cache_cap must be >= 1, got {cache_cap}")
    if len(perm) != n:
        raise ValueError(f"Expected permutation of length {n}, got {len(perm)}")
    if any(isinstance(v, bool) or not isinstance(v, int) for v in perm):
        raise ValueError("Permutation entries must be integers")
    if set(perm) != set(range(n)):
        raise ValueError(f"Input is not a permutation of 0..{n - 1}: {list(perm)!r}")
    row_tuples = tuple(tuple(r) for r in rows)
    if cache_cap == 3:
        return _lru_misses_cap3(perm, row_tuples)
    return _lru_misses_generic(perm, row_tuples, cache_cap)


def enumerate_n03(
    *,
    registry_path: Path | None = None,
    cache_cap: int = 3,
    verify: bool = True,
) -> dict[str, Any]:
    """Enumerate all 8! = 40,320 demo-spmv permutations in exact lexicographic order."""
    spec = load_n03_spec(registry_path)
    raw_rows = spec["block_columns_by_row"]
    rows = tuple(tuple(int(b) for b in row) for row in raw_rows)
    n = len(rows)

    baseline_perm = list(spec.get("baseline", list(range(n))))
    baseline_cost = evaluate_n03_permutation(baseline_perm, rows, cache_cap=cache_cap)

    best_cost = 10**9
    staircase: list[dict[str, Any]] = []
    optimal_perms: list[list[int]] = []
    total = 0

    for trial, perm in enumerate(itertools.permutations(range(n)), start=1):
        total += 1
        cost = _lru_misses_cap3(perm, rows) if cache_cap == 3 else _lru_misses_generic(perm, rows, cache_cap)
        if cost < best_cost:
            best_cost = cost
            saving_pct = round(100.0 * (1.0 - cost / baseline_cost), 4)
            staircase.append(
                {
                    "trial": trial,
                    "cost": cost,
                    "permutation": list(perm),
                    "saving_pct": saving_pct,
                }
            )
            optimal_perms = [list(perm)]
        elif cost == best_cost:
            optimal_perms.append(list(perm))

    if verify:
        observed_pairs = tuple((entry["trial"], entry["cost"]) for entry in staircase)
        if total != EXPECTED_TOTAL_PERMUTATIONS:
            raise ValueError(f"Expected {EXPECTED_TOTAL_PERMUTATIONS} permutations, got {total}")
        if baseline_cost != EXPECTED_BASELINE_COST:
            raise ValueError(f"Expected baseline cost {EXPECTED_BASELINE_COST}, got {baseline_cost}")
        if observed_pairs != EXPECTED_STAIRCASE:
            raise ValueError(
                f"Staircase mismatch: expected {EXPECTED_STAIRCASE}, got {observed_pairs}"
            )
        if best_cost != EXPECTED_OPTIMAL_COST:
            raise ValueError(f"Expected optimal cost {EXPECTED_OPTIMAL_COST}, got {best_cost}")
        if len(optimal_perms) != EXPECTED_TIED_OPTIMAL_COUNT:
            raise ValueError(
                f"Expected {EXPECTED_TIED_OPTIMAL_COUNT} tied optimal orders, "
                f"got {len(optimal_perms)}"
            )
        if tuple(optimal_perms[0]) != EXPECTED_FIRST_OPTIMAL:
            raise ValueError(
                f"Expected first optimal order {list(EXPECTED_FIRST_OPTIMAL)}, "
                f"got {optimal_perms[0]}"
            )

    return {
        "schema_version": 1,
        "task_id": "demo-spmv",
        "related_case": spec.get("related_case", "N03-1"),
        "cache_policy": f"empty_{cache_cap}_block_fully_associative_lru",
        "cache_capacity": cache_cap,
        "rows": [list(row) for row in rows],
        "baseline_permutation": baseline_perm,
        "baseline_cost": baseline_cost,
        "total_permutations": total,
        "optimal_cost": best_cost,
        "tied_optimal_count": len(optimal_perms),
        "first_optimal_permutation": optimal_perms[0],
        "staircase": staircase,
        "all_optimal_permutations": optimal_perms,
        "scope": (
            "Practice puzzle only (x-block LRU misses, in-row order preserved). "
            "Optimality of 12 reads applies solely to this 8-row instance. "
            "No competitive record or GPU performance claim."
        ),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exhaustively enumerate all 40,320 N03 (demo-spmv) row permutations."
    )
    parser.add_argument(
        "--registry",
        type=Path,
        default=DEFAULT_REGISTRY_PATH,
        help="Path to challenges/registry/problems.json",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional output path for deterministic JSON report.",
    )
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    report = enumerate_n03(registry_path=args.registry, cache_cap=3, verify=True)
    elapsed = time.perf_counter() - t0
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"

    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(rendered, encoding="utf-8")
        print(
            f"Wrote {args.out} ({report['total_permutations']} permutations, "
            f"optimal={report['optimal_cost']}, ties={report['tied_optimal_count']}, "
            f"elapsed={elapsed:.3f}s)",
            file=sys.stderr,
        )
    else:
        sys.stdout.write(rendered)
        print(
            f"Verified {report['total_permutations']} permutations in {elapsed:.3f}s",
            file=sys.stderr,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
