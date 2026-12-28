# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""CL-07 draft pilot: exact multi-iteration integer k-means (Lloyd & Elkan).

Extends K03 from one update to a fixed multi-iteration run:
- Exact integer coordinates (no floating-point rounding drift).
- Lowest-index tie rule for equidistant points.
- Empty centres are retained strictly unchanged.
- Fixed iteration cap or exact convergence stop.
- Integer-safe Elkan bounds using `math.isqrt` / ceil-isqrt and strict `<`
  produce trajectories bit-for-bit identical to Lloyd at every iteration.
"""

from __future__ import annotations

import math
from typing import Any, Mapping, Sequence

from .common import emit_pilot_receipt

MAX_POINTS = 512
MAX_DIM = 32
MAX_K = 32
MAX_ITERS = 20
WORK_METRIC = "coordinate_arithmetic_ops"


def _isqrt_ceil(n: int) -> int:
    if n <= 0:
        return 0
    r = math.isqrt(n - 1)
    return r + 1


def _sq_dist(a: Sequence[int], b: Sequence[int]) -> tuple[int, int]:
    """Return `(exact_squared_dist, coord_arithmetic_ops)` (sub + mul + add per dim)."""
    total = 0
    ops = 0
    for x, y in zip(a, b):
        diff = x - y
        total += diff * diff
        ops += 3
    return total, ops


def _validate_instance(inst: Mapping[str, Any]) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]], int]:
    pts_raw = inst.get("points")
    ctrs_raw = inst.get("initial_centres")
    max_iters = inst.get("max_iters")
    if not isinstance(pts_raw, (list, tuple)) or not (1 <= len(pts_raw) <= MAX_POINTS):
        raise ValueError(f"points must contain [1, {MAX_POINTS}] entries.")
    if not isinstance(ctrs_raw, (list, tuple)) or not (1 <= len(ctrs_raw) <= MAX_K):
        raise ValueError(f"initial_centres must contain [1, {MAX_K}] entries.")
    if isinstance(max_iters, bool) or not isinstance(max_iters, int) or not (1 <= max_iters <= MAX_ITERS):
        raise ValueError(f"max_iters must be in [1, {MAX_ITERS}].")
    dim = len(pts_raw[0])
    if not (1 <= dim <= MAX_DIM):
        raise ValueError(f"dimension must be in [1, {MAX_DIM}].")
    points = [tuple(int(v) for v in p) for p in pts_raw]
    centres = [tuple(int(v) for v in c) for c in ctrs_raw]
    if any(len(p) != dim for p in points) or any(len(c) != dim for c in centres):
        raise ValueError("All points and centres must share the same dimension.")
    return points, centres, max_iters


def _update_centres(
    points: Sequence[tuple[int, ...]],
    centres: Sequence[tuple[int, ...]],
    assignments: Sequence[int],
) -> tuple[list[tuple[int, ...]], list[int], int]:
    k = len(centres)
    d = len(points[0])
    sums = [[0] * d for _ in range(k)]
    counts = [0] * k
    ops = 0
    for i, p in enumerate(points):
        j = assignments[i]
        counts[j] += 1
        for a in range(d):
            sums[j][a] += p[a]
            ops += 1
    new_centres: list[tuple[int, ...]] = []
    for j in range(k):
        if counts[j] == 0:
            # Retain empty centre strictly unchanged!
            new_centres.append(centres[j])
        else:
            new_centres.append(tuple(sums[j][a] // counts[j] for a in range(d)))
            ops += d
    return new_centres, counts, ops


def solve_cl07_lloyd(instance: Mapping[str, Any]) -> dict[str, Any]:
    """Reference multi-iteration exact integer Lloyd k-means."""
    points, centres, max_iters = _validate_instance(instance)
    n, k = len(points), len(centres)
    d = len(points[0])
    ops = 0
    dist_evals = 0
    trajectory: list[dict[str, Any]] = []
    prev_assign: list[int] | None = None

    for it in range(max_iters):
        assign = [0] * n
        for i in range(n):
            best_j = 0
            best_d2, o = _sq_dist(points[i], centres[0])
            ops += o
            dist_evals += 1
            for j in range(1, k):
                d2, o = _sq_dist(points[i], centres[j])
                ops += o
                dist_evals += 1
                # Strict `<` enforces lowest-index tie-break!
                if d2 < best_d2:
                    best_d2 = d2
                    best_j = j
            assign[i] = best_j
        new_centres, counts, u_ops = _update_centres(points, centres, assign)
        ops += u_ops
        trajectory.append({
            "iter": it,
            "assignments": assign,
            "counts": counts,
            "centres": [list(c) for c in new_centres],
        })
        converged = (prev_assign == assign and new_centres == centres)
        centres = new_centres
        prev_assign = assign
        if converged:
            break

    return {
        "method": "lloyd",
        "trajectory": trajectory,
        "final_centres": [list(c) for c in centres],
        "final_assignments": trajectory[-1]["assignments"],
        "distance_evals": dist_evals,
        "derived_cost": ops,
        "scratch_bytes": (n + k * d) * 8,
    }


def solve_cl07_elkan(instance: Mapping[str, Any]) -> dict[str, Any]:
    """Integer-safe Elkan k-means using `isqrt` / ceil-isqrt bounds & strict `<`."""
    points, centres, max_iters = _validate_instance(instance)
    n, k = len(points), len(centres)
    d = len(points[0])
    ops = 0
    dist_evals = 0
    trajectory: list[dict[str, Any]] = []
    prev_assign: list[int] | None = None

    # Initialize assignments and exact integer bounds on iteration 0.
    assign = [0] * n
    lb = [[0] * k for _ in range(n)]
    ub = [0] * n
    for i in range(n):
        best_j = 0
        best_d2, o = _sq_dist(points[i], centres[0])
        ops += o
        dist_evals += 1
        lb[i][0] = math.isqrt(best_d2)
        ops += 1
        for j in range(1, k):
            d2, o = _sq_dist(points[i], centres[j])
            ops += o
            dist_evals += 1
            lb[i][j] = math.isqrt(d2)
            ops += 1
            if d2 < best_d2:
                best_d2 = d2
                best_j = j
        assign[i] = best_j
        ub[i] = _isqrt_ceil(best_d2)
        ops += 1

    new_centres, counts, u_ops = _update_centres(points, centres, assign)
    ops += u_ops
    trajectory.append({
        "iter": 0,
        "assignments": list(assign),
        "counts": counts,
        "centres": [list(c) for c in new_centres],
    })
    prev_assign = list(assign)
    old_centres = centres
    centres = new_centres

    for it in range(1, max_iters):
        if it == 1 and new_centres == old_centres:
            break
        # Centre drifts (ceil-isqrt guarantees valid upper bound on Euclidean shift).
        drift = [0] * k
        for j in range(k):
            dd2, o = _sq_dist(old_centres[j], centres[j])
            ops += o
            drift[j] = _isqrt_ceil(dd2)
            ops += 1

        # Update lower/upper bounds.
        for i in range(n):
            ub[i] += drift[assign[i]]
            ops += 1
            for j in range(k):
                nv = lb[i][j] - drift[j]
                lb[i][j] = nv if nv > 0 else 0
                ops += 1

        # Pairwise inter-centre floor distances & half-distance thresholds.
        dc_floor = [[0] * k for _ in range(k)]
        s_min = [0] * k
        for j in range(k):
            best_pair = None
            for l in range(k):
                if l == j:
                    continue
                if l < j:
                    df = dc_floor[l][j]
                else:
                    pd2, o = _sq_dist(centres[j], centres[l])
                    ops += o
                    df = math.isqrt(pd2)
                    ops += 1
                    dc_floor[j][l] = df
                if best_pair is None or df < best_pair:
                    best_pair = df
            s_min[j] = best_pair if best_pair is not None else 0

        for i in range(n):
            a = assign[i]
            # Strict `<`: 2 * ub[i] < min_dist_floor guarantees NO tie or closer centre exists!
            if k > 1 and 2 * ub[i] < s_min[a]:
                ops += 1
                continue
            cur_d2: int | None = None
            for j in range(k):
                if j == a:
                    continue
                # Integer-safe prune checks (strict `<` preserves lowest-index tie-breaks!).
                if ub[i] < lb[i][j] or 2 * ub[i] < dc_floor[min(a, j)][max(a, j)]:
                    ops += 2
                    continue
                if cur_d2 is None:
                    cur_d2, o = _sq_dist(points[i], centres[a])
                    ops += o
                    dist_evals += 1
                    lb[i][a] = math.isqrt(cur_d2)
                    ub[i] = _isqrt_ceil(cur_d2)
                    ops += 2
                d2_j, o = _sq_dist(points[i], centres[j])
                ops += o
                dist_evals += 1
                lb[i][j] = math.isqrt(d2_j)
                ops += 1
                if d2_j < cur_d2 or (d2_j == cur_d2 and j < a):
                    cur_d2 = d2_j
                    a = j
                    ub[i] = _isqrt_ceil(d2_j)
                    ops += 1
            assign[i] = a

        new_centres, counts, u_ops = _update_centres(points, centres, assign)
        ops += u_ops
        trajectory.append({
            "iter": it,
            "assignments": list(assign),
            "counts": counts,
            "centres": [list(c) for c in new_centres],
        })
        converged = (prev_assign == assign and new_centres == centres)
        old_centres = centres
        centres = new_centres
        prev_assign = list(assign)
        if converged:
            break

    return {
        "method": "elkan",
        "trajectory": trajectory,
        "final_centres": [list(c) for c in centres],
        "final_assignments": trajectory[-1]["assignments"],
        "distance_evals": dist_evals,
        "derived_cost": ops,
        "scratch_bytes": (n * (k + 1) + k * k + k * d) * 8,
    }


def verify_cl07_result(
    instance: Mapping[str, Any],
    candidate: Mapping[str, Any],
) -> tuple[bool, list[str]]:
    """Verify full multi-iteration trajectory, tie-breaks, empty-centre retention & centroids."""
    errors: list[str] = []
    ref = solve_cl07_lloyd(instance)
    ref_traj = ref["trajectory"]
    cand_traj = candidate.get("trajectory")
    if not isinstance(cand_traj, list) or len(cand_traj) != len(ref_traj):
        return False, [
            f"Trajectory length mismatch: got {len(cand_traj) if isinstance(cand_traj, list) else type(cand_traj)}, "
            f"expected {len(ref_traj)}."
        ]
    for it, (r_step, c_step) in enumerate(zip(ref_traj, cand_traj)):
        if c_step.get("assignments") != r_step["assignments"]:
            errors.append(f"iter {it}: assignments mismatch (tie-break or pruning error).")
        if c_step.get("counts") != r_step["counts"]:
            errors.append(f"iter {it}: counts mismatch.")
        if c_step.get("centres") != r_step["centres"]:
            errors.append(f"iter {it}: centres mismatch (empty-centre retention or update error).")
    if candidate.get("final_centres") != ref["final_centres"]:
        errors.append("final_centres mismatch.")
    return len(errors) == 0, errors


def _make_cases() -> dict[str, dict[str, Any]]:
    clustered_pts = []
    for base_x, base_y in ((0, 0), (1000, 0), (0, 1000), (1000, 1000)):
        for dx in range(-4, 5, 2):
            for dy in range(-4, 5, 2):
                clustered_pts.append([base_x + dx, base_y + dy])
    return {
        "duplicate_points": {
            "points": [[10, 10], [10, 10], [10, 10], [50, 50], [50, 50], [52, 48]],
            "initial_centres": [[0, 0], [100, 100]],
            "max_iters": 5,
        },
        "equidistant_tie": {
            # (5, 0) is strictly equidistant from centre 0 (0,0) and centre 1 (10,0) -> MUST pick 0!
            "points": [[0, 0], [5, 0], [10, 0], [20, 0]],
            "initial_centres": [[0, 0], [10, 0]],
            "max_iters": 4,
        },
        "empty_centre": {
            # Centre 2 at (9999, 9999) gets zero points and MUST remain unchanged across all updates!
            "points": [[0, 0], [2, 0], [100, 0], [102, 0]],
            "initial_centres": [[0, 0], [100, 0], [9999, 9999]],
            "max_iters": 5,
        },
        "clustered_multi_iter": {
            "points": clustered_pts,
            "initial_centres": [[15, -10], [985, 12], [-12, 988], [1012, 985]],
            "max_iters": 8,
        },
    }


CL07_CASES = _make_cases()


def run_cl07_pilot(case_id: str, *, method: str = "lloyd") -> dict[str, Any]:
    inst = CL07_CASES[case_id]
    if method == "lloyd":
        res = solve_cl07_lloyd(inst)
    elif method == "elkan":
        res = solve_cl07_elkan(inst)
    else:
        raise ValueError(f"Unknown CL-07 method: {method!r}.")
    ok, errs = verify_cl07_result(inst, res)
    return emit_pilot_receipt(
        pilot_id="CL-07",
        case_id=case_id,
        method=method,
        work_metric=WORK_METRIC,
        derived_cost=res["derived_cost"],
        scratch_bytes=res["scratch_bytes"],
        reference_match=ok,
        errors=errs,
        payload={"instance": inst, "result": res},
        extra={"distance_evals": res["distance_evals"], "iterations": len(res["trajectory"])},
    )
