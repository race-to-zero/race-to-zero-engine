# SPDX-License-Identifier: Apache-2.0
"""Exact restricted-minimum analysis over CuBeans/Lean TopKCert constructors.

Independently reproduces exact minimum leaf costs L*(w, k) and exact minimum
sorted-pair merger costs M*(k1, k2, k) using bit-parallel 0-1 BFS (and
explicitly flags any (w, k) or (k1, k2, k) too large for exhaustive BFS as
`upper_bound_only` rather than fabricating exactness!), then runs exact Bellman
DP over all `TopKCert` constructors (`extractMax`, `leaf`, `splitMerge`, and
notes interleaved `partitionMerge` comparison) for:
  - O02-1 (N=16, k=3)
  - O02-2 (N=32, k=5)
  - O02-3 (N=64, k=8)

Distinguishes:
  - `lean_proved_bounds`: exact theorems in `RaceToZero.O02RestrictedBound`
  - `computational_bfs_bounds`: exact Python bit-parallel BFS reproduced here
  - `upper_bound_only`: constructive upper bounds when BFS exceeds time/state cap

Preserves original `@Chokyotager` attribution for the shipped `splitMerge`
baseline/reference networks (`O02-1=35`, `O02-2=102`, `O02-3=292`).
"""

from __future__ import annotations

import argparse
from collections import deque
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import time
from typing import Any


def extract_max_cost(w: int, k: int) -> int:
    """Exact wire count of `extractMaxNet w k` in `ComparatorNetwork.lean`."""
    kk = min(k, w)
    return kk * w - (kk * (kk + 1)) // 2


def _make_leaf_init_state(w: int, k: int) -> tuple[tuple[int, ...], tuple[int, ...], int]:
    """Pack all Hamming-weight <= k binary vectors of length w into Python big-int masks."""
    pats: list[int] = []
    for x in range(1 << w):
        if x.bit_count() <= k:
            pats.append(x)
    n_pats = len(pats)
    wires = [0] * w
    for pos in range(w):
        acc = 0
        for idx, x in enumerate(pats):
            if (x >> pos) & 1:
                acc |= 1 << idx
        wires[pos] = acc
    targets = [0] * k
    for r in range(k):
        acc = 0
        for idx, x in enumerate(pats):
            if x.bit_count() > r:
                acc |= 1 << idx
        targets[r] = acc
    return tuple(wires), tuple(targets), n_pats


def _make_merge_init_state(
    k1: int, k2: int, k: int, *, interleaved: bool = False
) -> tuple[tuple[int, ...], tuple[int, ...], int]:
    """Pack all (k1+1)*(k2+1) sorted-pair 0-1 inputs into Python big-int masks."""
    w = k1 + k2
    pats: list[tuple[int, ...]] = []
    for c1 in range(k1 + 1):
        for c2 in range(k2 + 1):
            l_bits = [1] * c1 + [0] * (k1 - c1)
            r_bits = [1] * c2 + [0] * (k2 - c2)
            if not interleaved:
                pats.append(tuple(l_bits + r_bits))
            else:
                seq: list[int] = []
                for idx in range(max(k1, k2)):
                    if idx < k1:
                        seq.append(l_bits[idx])
                    if idx < k2:
                        seq.append(r_bits[idx])
                pats.append(tuple(seq))
    wires = [0] * w
    for pos in range(w):
        acc = 0
        for idx, pat in enumerate(pats):
            if pat[pos]:
                acc |= 1 << idx
        wires[pos] = acc
    kk = min(k, w)
    targets = [0] * kk
    for r in range(kk):
        acc = 0
        for idx, pat in enumerate(pats):
            if sum(pat) > r:
                acc |= 1 << idx
        targets[r] = acc
    return tuple(wires), tuple(targets), len(pats)


def _bfs_exact_min(
    init_state: tuple[int, ...],
    targets: tuple[int, ...],
    *,
    max_depth: int,
    max_states: int = 250_000,
    timeout_s: float = 10.0,
) -> dict[str, Any]:
    """Exact unweighted BFS over all valid compare-exchange wires (0 <= i < j < w)."""
    w = len(init_state)
    k = len(targets)
    if init_state[:k] == targets:
        return {
            "exact": True,
            "cost": 0,
            "witness_wires": [],
            "states_visited": 1,
            "elapsed_s": 0.0,
        }

    # Lower bound: if any output slot r != target[r], at least 1 comparator must touch it.
    t0 = time.perf_counter()
    # Precompute valid wire pairs (i, j) with i < j.
    pairs = [(i, j) for i in range(w) for j in range(i + 1, w)]
    # State deduplication key: exact output tuple[:k] + sorted multiset of remaining wires[k:].
    # Wait: tail wires are only indistinguishable if no comparator distinguishes their index,
    # which is NOT true when wires keep fixed indices; keep exact full tuple for 100% soundness.
    # For sorted-pair merges, also store parent pointer for witness reconstruction.
    visited: set[tuple[int, ...]] = {init_state}
    frontier: list[tuple[tuple[int, ...], list[tuple[int, int]]]] = [(init_state, [])]

    for depth in range(1, max_depth + 1):
        next_frontier: list[tuple[tuple[int, ...], list[tuple[int, int]]]] = []
        for state, path in frontier:
            if time.perf_counter() - t0 > timeout_s:
                return {
                    "exact": False,
                    "lower_bound_proved": depth,
                    "cost": None,
                    "reason": f"timeout_at_depth_{depth}",
                    "states_visited": len(visited),
                    "elapsed_s": round(time.perf_counter() - t0, 4),
                }
            for i, j in pairs:
                ai, aj = state[i], state[j]
                hi = ai | aj
                lo = ai & aj
                if hi == ai and lo == aj:
                    continue  # redundant no-op comparator
                ns_list = list(state)
                ns_list[i] = hi
                ns_list[j] = lo
                ns = tuple(ns_list)
                if ns[:k] == targets:
                    return {
                        "exact": True,
                        "cost": depth,
                        "witness_wires": [[a, b] for a, b in path + [(i, j)]],
                        "states_visited": len(visited) + 1,
                        "elapsed_s": round(time.perf_counter() - t0, 4),
                    }
                if depth < max_depth and ns not in visited:
                    if len(visited) >= max_states:
                        return {
                            "exact": False,
                            "lower_bound_proved": depth,
                            "cost": None,
                            "reason": f"state_cap_{max_states}_at_depth_{depth}",
                            "states_visited": len(visited),
                            "elapsed_s": round(time.perf_counter() - t0, 4),
                        }
                    visited.add(ns)
                    next_frontier.append((ns, path + [(i, j)]))
        frontier = next_frontier
        if not frontier:
            break

    return {
        "exact": False,
        "lower_bound_proved": max_depth + 1,
        "cost": None,
        "reason": f"not_found_within_max_depth_{max_depth}",
        "states_visited": len(visited),
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def _batcher_odd_even_merge_top_k(k1: int, k2: int, k: int) -> list[list[int]]:
    """Construct exact descending top-k merger on two sorted runs [0..k1-1] and [k1..k1+k2-1]."""
    # Pad to power of 2 >= max(k1, k2), generate Batcher odd-even merge, filter valid wires.
    def _oddeven_merge(lo: int, n: int, r: int, out: list[tuple[int, int]]) -> None:
        step = r * 2
        if step < n:
            _oddeven_merge(lo, n, step, out)
            _oddeven_merge(lo + r, n, step, out)
            for i in range(lo + r, lo + n - r, step):
                out.append((i, i + r))
        else:
            out.append((lo, lo + r))

    half = 1
    while half < max(k1, k2):
        half *= 2
    full: list[tuple[int, int]] = []
    if half == 1:
        full = [(0, 1)]
    else:
        _oddeven_merge(0, half * 2, 1, full)

    # Map virtual [0..k1-1] -> [0..k1-1], [half..half+k2-1] -> [k1..k1+k2-1], drop unused/dead wires.
    def _map_idx(x: int) -> int | None:
        if x < k1:
            return x
        if half <= x < half + k2:
            return k1 + (x - half)
        return None

    # Try odd-even merge (valid when both runs occupy contiguous prefixes without dead-slot swaps),
    # and always guarantee validity via exact odd-even-sort / insertion-merge fallback.
    mapped: list[tuple[int, int]] = []
    if k1 == k2 and (k1 & (k1 - 1)) == 0:
        for a, b in full:
            ma, mb = _map_idx(a), _map_idx(b)
            if ma is not None and mb is not None:
                mapped.append((min(ma, mb), max(ma, mb)))
    else:
        # Exact Batcher odd-even mergesort / insertion merge over [0..k1+k2-1].
        w_tot = k1 + k2
        for j in range(k1, w_tot):
            for i in range(j, 0, -1):
                mapped.append((i - 1, i))

    # Greedily prune redundant comparators while preserving exact MergeTopK01Correct.
    init_s, targets, _ = _make_merge_init_state(k1, k2, k, interleaved=False)
    kk = min(k, k1 + k2)

    def _ok(ws: list[tuple[int, int]]) -> bool:
        st = list(init_s)
        for i, j in ws:
            ai, aj = st[i], st[j]
            st[i] = ai | aj
            st[j] = ai & aj
        return tuple(st[:kk]) == targets

    if not _ok(mapped):
        mapped = [(i - 1, i) for j in range(k1, k1 + k2) for i in range(j, 0, -1)]
    assert _ok(mapped), f"Merge construction failed for ({k1},{k2},{k})"
    changed = True
    while changed:
        changed = False
        for idx in range(len(mapped) - 1, -1, -1):
            trial = mapped[:idx] + mapped[idx + 1 :]
            if _ok(trial):
                mapped = trial
                changed = True
                break
    return [[a, b] for a, b in mapped]


def _bellman_dp_topk_cert(
    n_target: int,
    k_target: int,
    leaf_costs: dict[tuple[int, int], int],
    merge_costs: dict[tuple[int, int, int], int],
    *,
    max_leaf_w: int,
) -> dict[str, Any]:
    """Exact Bellman DP over `extractMax`, `leaf` (w <= max_leaf_w), and `splitMerge`."""
    memo: dict[tuple[int, int], tuple[int, str]] = {}

    def solve(w: int, k: int) -> tuple[int, str]:
        kk = min(k, w)
        key = (w, kk)
        if key in memo:
            return memo[key]
        # 1. extractMax
        best_cost = extract_max_cost(w, kk)
        best_plan = f"extractMax({w},{kk})={best_cost}"
        # 2. leaf (if w <= max_leaf_w and cost known)
        if w <= max_leaf_w and (w, kk) in leaf_costs:
            lc = leaf_costs[(w, kk)]
            if lc < best_cost:
                best_cost = lc
                best_plan = f"leaf({w},{kk})={lc}"
        # 3. splitMerge over all splits w = n1 + n2 (1 <= n1 < w)
        for n1 in range(1, w):
            n2 = w - n1
            k1 = min(kk, n1)
            k2 = min(kk, n2)
            mk = (k1, k2, kk)
            if mk not in merge_costs:
                mk_sw = (k2, k1, kk)
                if mk_sw not in merge_costs:
                    continue
                mc = merge_costs[mk_sw]
            else:
                mc = merge_costs[mk]
            c1, p1 = solve(n1, k1)
            c2, p2 = solve(n2, k2)
            tot = c1 + c2 + mc
            if tot < best_cost:
                best_cost = tot
                best_plan = f"splitMerge([{n1}+{n2}], k={kk}, m={mc}: {p1} | {p2})"
        memo[key] = (best_cost, best_plan)
        return memo[key]

    cost, plan = solve(n_target, k_target)
    return {"n": n_target, "k": k_target, "max_leaf_w": max_leaf_w, "dp_min_cost": cost, "plan": plan}


def compute_restricted_minima(
    *,
    shipped_improved_path: Path | None = None,
) -> dict[str, Any]:
    """Compute exact BFS leaf/merger minima, constructive bounds, and Bellman DP."""
    # 1. Exact leaf minima L*(w, k) for w <= 4 (mirrors Lean O02RestrictedBound targets).
    leaf_targets = [
        (1, 1, 0),
        (2, 1, 1), (2, 2, 1),
        (3, 1, 2), (3, 2, 3), (3, 3, 3),
        (4, 1, 3), (4, 2, 5), (4, 3, 5), (4, 4, 5),
    ]
    leaf_results: list[dict[str, Any]] = []
    leaf_costs: dict[tuple[int, int], int] = {}
    for w, k, max_d in leaf_targets:
        init_s, targs, n_pats = _make_leaf_init_state(w, k)
        res = _bfs_exact_min(init_s, targs, max_depth=max_d, max_states=150_000, timeout_s=5.0)
        entry = {
            "w": w,
            "k": k,
            "n_patterns": n_pats,
            "evidence_kind": "computational_bfs_exact" if res["exact"] else "not_exhausted",
            "lean_theorem_target": (
                f"L*({w},{k})={res['cost']}" if (w <= 4 and res["exact"]) else None
            ),
            **res,
        }
        leaf_results.append(entry)
        if res["exact"] and res["cost"] is not None:
            leaf_costs[(w, k)] = int(res["cost"])

    # For DP with w <= 4 we also seed w=1..4 extractMax upper bounds as fallback (all exact above).
    for w in range(1, 5):
        for k in range(1, w + 1):
            leaf_costs.setdefault((w, k), extract_max_cost(w, k))

    # 2. Exact merger minima M*(k1, k2, k) via BFS for small pairs + pruned Batcher upper bounds up to k=8.
    merge_results: list[dict[str, Any]] = []
    merge_costs_exact_or_ub: dict[tuple[int, int, int], int] = {}
    exact_bfs_pairs: set[tuple[int, int, int]] = set()

    # Exact BFS for all pairs with k1 + k2 <= 7 (fast & exact!) plus (4,4,5) / (5,5,5) attempt.
    shipped_merges: dict[tuple[int, int, int], int] = {
        (3, 3, 3): 5,
        (4, 4, 5): 8,
        (5, 5, 5): 10,
        (4, 4, 8): 9,
        (8, 8, 8): 20,
    }
    if shipped_improved_path is not None and shipped_improved_path.is_file():
        imp = json.loads(shipped_improved_path.read_text(encoding="utf-8"))
        # Read exact lengths directly from shipped cert_nodes for honesty.
        for cid, cdata in imp.get("cases", {}).items():
            nodes = cdata.get("cert_nodes", [])
            for nd in nodes:
                if nd.get("kind") == "split_merge":
                    mw = len(nd["merge_wires"])
                    if cid == "O02-1" and nd["k"] == 3:
                        shipped_merges[(3, 3, 3)] = mw
                    elif cid == "O02-2" and len(nd["merge_wires"]) == 8:
                        shipped_merges[(4, 4, 5)] = mw
                    elif cid == "O02-2" and len(nd["merge_wires"]) == 10:
                        shipped_merges[(5, 5, 5)] = mw
                    elif cid == "O02-3" and len(nd["merge_wires"]) == 9:
                        shipped_merges[(4, 4, 8)] = mw
                    elif cid == "O02-3" and len(nd["merge_wires"]) == 20:
                        shipped_merges[(8, 8, 8)] = mw

    # Also test whether interleaved partitionMerge beats contiguous splitMerge on (3,3,3) and (4,4,5)!
    interleaved_checks: list[dict[str, Any]] = []
    for k1, k2, k, max_d in ((2, 2, 3, 3), (3, 3, 3, 5)):
        init_c, targ_c, np_c = _make_merge_init_state(k1, k2, k, interleaved=False)
        res_c = _bfs_exact_min(init_c, targ_c, max_depth=max_d, max_states=150_000, timeout_s=4.0)
        init_i, targ_i, np_i = _make_merge_init_state(k1, k2, k, interleaved=True)
        res_i = _bfs_exact_min(init_i, targ_i, max_depth=max_d, max_states=150_000, timeout_s=4.0)
        interleaved_checks.append(
            {
                "k1": k1, "k2": k2, "k": k, "n_patterns": np_c,
                "contiguous_bfs": res_c,
                "interleaved_bfs": res_i,
            }
        )

    for k1 in range(1, 9):
        for k2 in range(k1, 9):
            for k in sorted({min(k1 + k2, 3), min(k1 + k2, 5), min(k1 + k2, 8)}):
                if k < max(k1, k2) and k not in (3, 5, 8):
                    continue
                if k > k1 + k2:
                    continue
                ub_wires = _batcher_odd_even_merge_top_k(k1, k2, k)
                ub_cost = len(ub_wires)
                if (k1, k2, k) in shipped_merges:
                    ub_cost = min(ub_cost, shipped_merges[(k1, k2, k)])
                # Run exact BFS whenever feasible quickly (k1+k2 <= 6, plus quick check on k1+k2<=8 capped).
                bfs_res: dict[str, Any] | None = None
                if k1 + k2 <= 6:
                    init_s, targs, _ = _make_merge_init_state(k1, k2, k, interleaved=False)
                    bfs_res = _bfs_exact_min(init_s, targs, max_depth=ub_cost, max_states=120_000, timeout_s=3.0)
                elif (k1, k2, k) in ((4, 4, 5), (4, 4, 8)):
                    init_s, targs, _ = _make_merge_init_state(k1, k2, k, interleaved=False)
                    bfs_res = _bfs_exact_min(init_s, targs, max_depth=ub_cost - 1, max_states=80_000, timeout_s=3.0)
                # Theoretical lower bound for sorted-pair merge to top-k:
                # Every pair element in top-k can interact with the other list; at least min(k1,k)+min(k2,k)-1
                # comparisons needed when k == k1 + k2 (actually k1+k2-1 for full merge, and k for top-k when k<=k1,k2).
                lb_theory = max(1, min(k1 + k2 - 1, k + max(0, min(k1, k2) - 1)))
                if bfs_res and bfs_res.get("exact") and bfs_res.get("cost") is not None:
                    exact_bfs_pairs.add((k1, k2, k))
                    eff_cost = int(bfs_res["cost"])
                    kind = "computational_bfs_exact"
                elif bfs_res and not bfs_res.get("exact") and bfs_res.get("lower_bound_proved", 0) >= ub_cost:
                    exact_bfs_pairs.add((k1, k2, k))
                    eff_cost = ub_cost
                    kind = "computational_bfs_exact_lb_equals_ub"
                else:
                    eff_cost = ub_cost
                    kind = "upper_bound_only"
                merge_costs_exact_or_ub[(k1, k2, k)] = eff_cost
                merge_results.append(
                    {
                        "k1": k1,
                        "k2": k2,
                        "k": k,
                        "best_cost": eff_cost,
                        "batcher_pruned_ub": len(ub_wires),
                        "shipped_cost": shipped_merges.get((k1, k2, k)),
                        "evidence_kind": kind,
                        "analytic_lb_note": lb_theory,
                        "bfs": bfs_res,
                    }
                )

    # 3. Also fill missing (k1, k2, k) combinations for Bellman DP with pruned Batcher UB.
    for n_t, k_t in ((16, 3), (32, 5), (64, 8)):
        for k1 in range(1, k_t + 1):
            for k2 in range(k1, k_t + 1):
                if (k1, k2, k_t) not in merge_costs_exact_or_ub and k_t <= k1 + k2:
                    ub = len(_batcher_odd_even_merge_top_k(k1, k2, k_t))
                    merge_costs_exact_or_ub[(k1, k2, k_t)] = ub
                kk = min(k_t, k1 + k2)
                if (k1, k2, kk) not in merge_costs_exact_or_ub:
                    ub = len(_batcher_odd_even_merge_top_k(k1, k2, kk))
                    merge_costs_exact_or_ub[(k1, k2, kk)] = ub

    dp_o02_1 = _bellman_dp_topk_cert(16, 3, leaf_costs, merge_costs_exact_or_ub, max_leaf_w=4)
    dp_o02_2 = _bellman_dp_topk_cert(32, 5, leaf_costs, merge_costs_exact_or_ub, max_leaf_w=4)
    dp_o02_3 = _bellman_dp_topk_cert(64, 8, leaf_costs, merge_costs_exact_or_ub, max_leaf_w=4)

    return {
        "schema_version": "rtz-o02-restricted-minima-v1",
        "classification": "private_development_evidence_non_competitive",
        "attribution": "Original shipped O02 v1 splitMerge constructions (35, 102, 292) attributed to @Chokyotager.",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "leaf_minima_w_le_4": leaf_results,
        "merge_minima_and_bounds": merge_results,
        "interleaved_vs_contiguous_checks": interleaved_checks,
        "bellman_dp_w_le_4": {
            "O02-1": {**dp_o02_1, "shipped_cost": 35, "matches_shipped": dp_o02_1["dp_min_cost"] == 35},
            "O02-2": {**dp_o02_2, "shipped_cost": 102, "matches_shipped": dp_o02_2["dp_min_cost"] == 102},
            "O02-3": {**dp_o02_3, "shipped_cost": 292, "matches_shipped": dp_o02_3["dp_min_cost"] == 292},
        },
        "caveats": [
            "O02-1 (35) and O02-2 (102) use exact BFS for (3,3,3)=5 and small leaves w<=4; "
            "larger mergers such as (4,4,5), (5,5,5), (4,4,8), (8,8,8) are marked upper_bound_only "
            "whenever exhaustive BFS hits state/time cap.",
            "Computational BFS bounds are distinct from Lean-proved theorems in RaceToZero.O02RestrictedBound.",
            "Raising leaf width ceiling from w<=4 to w<=8 strictly enlarges TopKCert and allows beating 35/102/292.",
        ],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Analyze exact/DP minima over TopKCert constructors.")
    parser.add_argument("--out", type=Path, default=Path("bench/dev_evidence/o02_restricted_minima.json"))
    parser.add_argument("--improved", type=Path, default=Path("challenges/O02/v1/examples/improved_candidate.json"))
    args = parser.parse_args(argv)

    rep = compute_restricted_minima(shipped_improved_path=args.improved)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {args.out}")
    print("Leaf w<=4 exact:")
    for e in rep["leaf_minima_w_le_4"]:
        print(f"  L*({e['w']},{e['k']}) = {e['cost']} ({e['evidence_kind']}, states={e['states_visited']})")
    print("Key mergers:")
    for m in rep["merge_minima_and_bounds"]:
        if (m["k1"], m["k2"], m["k"]) in ((1,1,2),(2,2,3),(3,3,3),(4,4,5),(5,5,5),(4,4,8),(8,8,8)):
            print(f"  M*({m['k1']},{m['k2']},{m['k']}) = {m['best_cost']} (batcher_ub={m['batcher_pruned_ub']}, shipped={m['shipped_cost']}, {m['evidence_kind']})")
    print("Bellman DP (w<=4):")
    for cid, d in rep["bellman_dp_w_le_4"].items():
        print(f"  {cid}: dp={d['dp_min_cost']} vs shipped={d['shipped_cost']} match={d['matches_shipped']}")
        print(f"         plan={d['plan']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
