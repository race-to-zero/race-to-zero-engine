#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Scientific Difficulty Audit tool (pure Python stdlib).

Evaluates a challenge race's cases using independent algorithmic methods
(strong baseline / greedy, multi-seed local search, simulated annealing /
evolutionary search, and bounded exact DP / branch-and-bound when tractable)
and emits an honest, structured JSON report classifying search headroom and
saturation WITHOUT weakening references or restricting valid solutions.

Computational evidence reported here is NEVER equivalent to a Lean 4.14.0
certified lower-bound theorem. ``known_lower_bound.kind`` strictly separates:
- ``"lean_certified"``: formally proved lower bound recorded in ``cases.json``
- ``"exact_dp_computational"``: exact subset DP / bounded exact search over the
  full discrete cost model (computational evidence, NOT Lean-certified)
- ``"structural_floor"``: elementary valid analytical lower bound
- ``"unknown"``: no bound established

Usage:
    python3 -m tools.difficulty_audit --race ML111 [--seeds 3] [--budget 500] [--out path.json]
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import importlib.util
import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.families.dynamic_mask_cover import (
    DynamicMaskCoverCase,
    MaskTileSpec,
    active_cells,
    check_dynamic_mask_cover,
    compute_tile_cost,
)
from checkers.families.quantized_linear import (
    QuantizedLinearCase,
    l1_norm,
    simulate_quant_linear_dag,
    sparse_add,
    sparse_neg,
    sparse_scale,
    sparse_sub,
)

CHALLENGES_DIR = REPO_ROOT / "challenges"

SCHEMA_VERSION = "rtz-difficulty-audit-v1"

LOWER_BOUND_KINDS: tuple[str, ...] = (
    "exact_dp_computational",
    "structural_floor",
    "lean_certified",
    "unknown",
)

SATURATION_CLASSIFICATIONS: tuple[str, ...] = (
    "trivial_educational",
    "saturated_exact_dp",
    "easy_headroom",
    "moderate_headroom",
    "frontier_hard",
    "unknown",
)

METHODOLOGY_NOTE = (
    "Computational difficulty audit only: exact DP, branch-and-bound, greedy, local search, "
    "simulated annealing, and evolutionary search results constitute computational evidence "
    "and MUST NOT be treated as Lean 4.14.0-certified global optimality. This tool never "
    "weakens shipped references, mutates ledger/challenge packages, or restricts the valid "
    "solution grammar."
)

# Safety caps so default CLI runs stay fast (<5s per race).
DEFAULT_GRAPH_DP_MAX_VERTICES = 18
DEFAULT_GRAPH_DP_MAX_STATES = 65_536
DEFAULT_DMC_BNB_MAX_ACTIVE = 24
DEFAULT_DMC_BNB_MAX_NODES = 12_000
MAX_CURVE_POINTS = 16


def _detect_optional_solvers() -> dict[str, bool]:
    """Detect optional external solvers without requiring them."""
    return {
        "scipy": importlib.util.find_spec("scipy") is not None,
        "ortools": importlib.util.find_spec("ortools") is not None,
    }


def _record_checkpoint(
    curve: list[list[int]],
    eval_count: int,
    best_cost: int,
    *,
    force: bool = False,
) -> None:
    """Append an ``[eval_count, best_cost]`` checkpoint on improvements or start."""
    if not curve or force or best_cost < curve[-1][1]:
        if curve and curve[-1][0] == eval_count:
            curve[-1][1] = min(curve[-1][1], best_cost)
        else:
            curve.append([eval_count, best_cost])


def _downsample_curve(curve: list[list[int]], max_points: int = MAX_CURVE_POINTS) -> list[list[int]]:
    if len(curve) <= max_points:
        return curve
    out = [curve[0]]
    step = (len(curve) - 2) / (max_points - 2)
    for i in range(1, max_points - 1):
        idx = int(round(i * step))
        idx = max(1, min(len(curve) - 2, idx))
        if curve[idx][0] != out[-1][0]:
            out.append(curve[idx])
    out.append(curve[-1])
    return out


def _format_method(
    method: str,
    best_cost: int | None,
    evals: int,
    wall_seconds: float,
    reference_cost: int,
    exact_certificate_note: str | None = None,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    row: dict[str, Any] = {
        "method": method,
        "best_cost": best_cost,
        "evals": evals,
        "wall_seconds": round(wall_seconds, 6),
        "improved_over_reference": (best_cost is not None and best_cost < reference_cost),
        "exact_certificate_note": exact_certificate_note,
    }
    if extra:
        row.update(extra)
    return row


def _log10_factorial(n: int) -> float:
    return math.lgamma(n + 1) / math.log(10.0)


def _format_space_estimate(log10_size: float, description: str) -> dict[str, Any]:
    if log10_size < 12:
        exact_ish: int | None = int(round(10.0 ** log10_size))
    else:
        exact_ish = None
    return {
        "approx_size": exact_ish,
        "log10_size": round(log10_size, 2),
        "description": description,
    }


def _classify_saturation(
    *,
    contract_classification: str | None,
    reference_cost: int,
    best_cost: int | None,
    lb_kind: str,
    lb_value: int | None,
    effective_space_log10: float | None,
    time_to_first_improvement: int | None,
    greedy_beat_ref: bool,
    exact_dp_solved: bool,
    budget: int,
) -> str:
    if contract_classification == "tutorial":
        return "trivial_educational"
    if effective_space_log10 is not None and effective_space_log10 <= math.log10(64.0) and exact_dp_solved:
        return "trivial_educational"

    if exact_dp_solved and lb_kind in ("exact_dp_computational", "lean_certified") and lb_value is not None:
        if reference_cost <= lb_value:
            return "saturated_exact_dp"

    if best_cost is not None and best_cost < reference_cost:
        if greedy_beat_ref:
            return "easy_headroom"
        easy_threshold = max(25, min(75, budget // 4))
        if time_to_first_improvement is not None and time_to_first_improvement <= easy_threshold:
            return "easy_headroom"
        return "moderate_headroom"

    if lb_kind == "unknown" or not exact_dp_solved:
        return "frontier_hard" if (effective_space_log10 is None or effective_space_log10 >= 4.0) else "unknown"
    return "frontier_hard"


def _compute_optimality_gap(
    reference_cost: int,
    best_cost: int | None,
    lb_value: int | None,
    lb_kind: str,
) -> dict[str, Any] | None:
    if lb_value is None or lb_kind == "unknown":
        return None
    eff_best = best_cost if best_cost is not None else reference_cost
    ref_gap = reference_cost - lb_value
    best_gap = eff_best - lb_value
    return {
        "reference_minus_bound": ref_gap,
        "best_minus_bound": best_gap,
        "reference_gap_pct": round(100.0 * ref_gap / reference_cost, 2) if reference_cost > 0 else 0.0,
        "best_gap_pct": round(100.0 * best_gap / eff_best, 2) if eff_best > 0 else 0.0,
        "bound_kind": lb_kind,
    }


def _read_case_lean_lb(case_data: dict[str, Any]) -> tuple[int | None, str, str | None]:
    lb = case_data.get("lower_bound")
    status = str(case_data.get("lower_bound_status") or "").lower()
    thm = case_data.get("lower_bound_theorem")
    if isinstance(lb, int) and not isinstance(lb, bool) and (
        thm or status in ("proven", "lean_certified", "proven_optimal")
    ):
        return lb, "lean_certified", str(thm or "Declared Lean lower bound in cases.json")
    return None, "unknown", None


def load_race_package(race_id: str, challenges_dir: Path = CHALLENGES_DIR) -> tuple[dict[str, Any], dict[str, Any]]:
    """Load ``cases.json`` and optional metadata from ``challenge.toml`` (no mutation)."""
    race_dir = challenges_dir / race_id / "v1"
    cases_path = race_dir / "cases.json"
    if not cases_path.is_file():
        raise FileNotFoundError(f"Challenge cases file not found: {cases_path}")
    cases_doc = json.loads(cases_path.read_text(encoding="utf-8"))
    meta: dict[str, Any] = {
        "race_dir": str(race_dir),
        "contract_classification": cases_doc.get("contract_classification"),
    }
    toml_path = race_dir / "challenge.toml"
    if toml_path.is_file():
        try:
            import tomllib  # Python 3.11+ stdlib

            parsed = tomllib.loads(toml_path.read_text(encoding="utf-8"))
            meta["title"] = parsed.get("title")
            meta["lifecycle_state"] = parsed.get("lifecycle_state")
            spec = parsed.get("spec")
            if isinstance(spec, dict) and spec.get("contract_classification"):
                meta["contract_classification"] = spec["contract_classification"]
        except Exception:
            pass
    return cases_doc, meta


# ============================================================================
# Family 1: GraphElimination (jacobian & fill_in)
# ============================================================================


def eval_jacobian_elim_exact(
    raw_edges: Sequence[tuple[int, int, int]],
    order: Sequence[int],
) -> int:
    """Exact mirror of ``RaceToZero.Families.GraphElimination.runJacobianElim``.

    Crucially preserves zero-weight entries after cancellation (matching Lean's
    list-based ``(u, t, prev + d) :: ...`` edge update rule).
    """
    adj = list(raw_edges)
    total_cost = 0
    for v in order:
        in_e = [e for e in adj if e[1] == v]
        out_e = [e for e in adj if e[0] == v]
        base = [e for e in adj if e[0] != v and e[1] != v]
        total_cost += len(in_e) * len(out_e)
        for ei in in_e:
            for eo in out_e:
                u, t, d = ei[0], eo[1], ei[2] * eo[2]
                prev = next((e[2] for e in base if e[0] == u and e[1] == t), 0)
                base = [(u, t, prev + d)] + [e for e in base if not (e[0] == u and e[1] == t)]
        adj = base
    return total_cost


def eval_fill_in_exact(
    num_vertices: int,
    raw_edges: Sequence[tuple[int, int]],
    order: Sequence[int],
) -> int:
    """Exact mirror of ``RaceToZero.Families.GraphElimination.checkFillInElim``."""
    active: set[tuple[int, int]] = set()
    for u, v in raw_edges:
        if u != v:
            active.add((min(u, v), max(u, v)))
    total_fill = 0
    for v in order:
        nbrs = [b if a == v else a for a, b in active if a == v or b == v]
        active = {e for e in active if e[0] != v and e[1] != v}
        ln = len(nbrs)
        for i in range(ln):
            ni = nbrs[i]
            for j in range(i + 1, ln):
                nj = nbrs[j]
                pair = (ni, nj) if ni < nj else (nj, ni)
                if pair not in active:
                    active.add(pair)
                    total_fill += 1
    return total_fill


def _jacobian_is_simple_dag(num_nodes: int, raw_edges: Sequence[tuple[int, int, int]]) -> bool:
    pairs = [(u, t) for u, t, _ in raw_edges]
    if len(pairs) != len(set(pairs)):
        return False
    indeg = [0] * num_nodes
    adj: list[list[int]] = [[] for _ in range(num_nodes)]
    for u, t in pairs:
        if not (0 <= u < num_nodes and 0 <= t < num_nodes) or u == t:
            return False
        adj[u].append(t)
        indeg[t] += 1
    q = [i for i in range(num_nodes) if indeg[i] == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for t in adj[u]:
            indeg[t] -= 1
            if indeg[t] == 0:
                q.append(t)
    return seen == num_nodes


def _jacobian_greedy_order(
    num_nodes: int,
    raw_edges: Sequence[tuple[int, int, int]],
    intermediates: Sequence[int],
    mode: str,
    rng: random.Random | None = None,
) -> list[int]:
    in_m = [0] * num_nodes
    out_m = [0] * num_nodes
    for u, t, _ in raw_edges:
        out_m[u] |= 1 << t
        in_m[t] |= 1 << u
    rem = list(intermediates)
    if mode == "forward":
        return sorted(rem)
    if mode == "reverse":
        return sorted(rem, reverse=True)
    order: list[int] = []
    while rem:
        if rng is not None:
            scored = [(in_m[v].bit_count() * out_m[v].bit_count(), rng.random(), v) for v in rem]
        else:
            scored = [(in_m[v].bit_count() * out_m[v].bit_count(), 0.0, v) for v in rem]
        scored.sort()
        v = scored[0][2]
        order.append(v)
        rem.remove(v)
        im, om = in_m[v], out_m[v]
        bit_v = 1 << v
        x = im
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            x ^= lsb
            out_m[u] = (out_m[u] & ~bit_v) | om
        y = om
        while y:
            lsb = y & -y
            t = lsb.bit_length() - 1
            y ^= lsb
            in_m[t] = (in_m[t] & ~bit_v) | im
        in_m[v] = 0
        out_m[v] = 0
    return order


def _jacobian_subset_dp(
    num_nodes: int,
    raw_edges: Sequence[tuple[int, int, int]],
    intermediates: Sequence[int],
    *,
    max_vertices: int = DEFAULT_GRAPH_DP_MAX_VERTICES,
    max_states: int = DEFAULT_GRAPH_DP_MAX_STATES,
) -> tuple[int, list[int], int] | None:
    """Exact Held-Karp subset DP over intermediate elimination sets.

    Returns ``(exact_opt_cost, opt_order, states_expanded)`` or ``None`` if
    outside cap or not a duplicate-free DAG.
    """
    m = len(intermediates)
    if m == 0 or m > max_vertices or (1 << m) > max_states:
        return None
    if not _jacobian_is_simple_dag(num_nodes, raw_edges):
        return None

    # Precompute bitmask adjacency for every subset? For M <= 16, compute step edge
    # presence directly from transitive closure inside subset S!
    # Wait: (u -> v) exists after eliminating S iff there exists a path from u to v
    # whose internal vertices are a subset of S.
    # For each intermediate i in 0..m-1, store node index `nodes_i[i]`.
    orig_in = [0] * num_nodes
    orig_out = [0] * num_nodes
    for u, t, _ in raw_edges:
        orig_out[u] |= 1 << t
        orig_in[t] |= 1 << u

    n_states = 1 << m
    # Maintain exact reachable masks for each mask incrementally via parent mask.
    inf = 10**18
    dp = [inf] * n_states
    parent = [-1] * n_states
    dp[0] = 0

    # Store per-mask (in_reach, out_reach) only for vertices NOT in mask?
    # Even faster: store flattened closures `out_m[mask]` only when small, OR
    # recompute in O(popcount(mask) + deg) using `pred` transition!
    # For m <= 12 (<=4096 states), storing tuple of in/out bitmasks per state is tiny and fast.
    if n_states <= 4096:
        in_state: list[tuple[int, ...] | None] = [None] * n_states
        out_state: list[tuple[int, ...] | None] = [None] * n_states
        in_state[0] = tuple(orig_in)
        out_state[0] = tuple(orig_out)
        inter_list = list(intermediates)
        inter_bits = [1 << v for v in inter_list]
        for mask in range(n_states - 1):
            base_cost = dp[mask]
            if base_cost >= inf:
                continue
            cur_in = in_state[mask]
            cur_out = out_state[mask]
            assert cur_in is not None and cur_out is not None
            for i in range(m):
                bit_i = 1 << i
                if mask & bit_i:
                    continue
                v = inter_list[i]
                im = cur_in[v]
                om = cur_out[v]
                step_cost = im.bit_count() * om.bit_count()
                nxt = mask | bit_i
                cand = base_cost + step_cost
                if cand < dp[nxt]:
                    dp[nxt] = cand
                    parent[nxt] = i
                if in_state[nxt] is None:
                    ni = list(cur_in)
                    no = list(cur_out)
                    bv = inter_bits[i]
                    x = im
                    while x:
                        lsb = x & -x
                        u = lsb.bit_length() - 1
                        x ^= lsb
                        no[u] = (no[u] & ~bv) | om
                    y = om
                    while y:
                        lsb = y & -y
                        t = lsb.bit_length() - 1
                        y ^= lsb
                        ni[t] = (ni[t] & ~bv) | im
                    ni[v] = 0
                    no[v] = 0
                    in_state[nxt] = tuple(ni)
                    out_state[nxt] = tuple(no)
            # Free state arrays promptly to keep peak memory low.
            in_state[mask] = None
            out_state[mask] = None
    else:
        # Memory-light closure computation for 13 <= m <= max_vertices.
        inter_list = list(intermediates)
        for mask in range(n_states - 1):
            base_cost = dp[mask]
            if base_cost >= inf:
                continue
            # Compute closure through vertices in mask once per state.
            cur_in = list(orig_in)
            cur_out = list(orig_out)
            mm = mask
            while mm:
                lsb = mm & -mm
                j = lsb.bit_length() - 1
                mm ^= lsb
                w = inter_list[j]
                im_w, om_w = cur_in[w], cur_out[w]
                bw = 1 << w
                x = im_w
                while x:
                    lx = x & -x
                    u = lx.bit_length() - 1
                    x ^= lx
                    cur_out[u] = (cur_out[u] & ~bw) | om_w
                y = om_w
                while y:
                    ly = y & -y
                    t = ly.bit_length() - 1
                    y ^= ly
                    cur_in[t] = (cur_in[t] & ~bw) | im_w
                cur_in[w] = 0
                cur_out[w] = 0
            for i in range(m):
                bit_i = 1 << i
                if mask & bit_i:
                    continue
                v = inter_list[i]
                cand = base_cost + cur_in[v].bit_count() * cur_out[v].bit_count()
                nxt = mask | bit_i
                if cand < dp[nxt]:
                    dp[nxt] = cand
                    parent[nxt] = i

    full = n_states - 1
    opt_cost = dp[full]
    order_rev: list[int] = []
    cur = full
    while cur:
        i = parent[cur]
        order_rev.append(intermediates[i])
        cur ^= 1 << i
    order_rev.reverse()
    # Independently confirm with literal Lean-mirrored evaluator.
    verified_cost = eval_jacobian_elim_exact(raw_edges, order_rev)
    if verified_cost != opt_cost:
        return None
    return opt_cost, order_rev, n_states


def _fill_in_greedy_order(
    num_vertices: int,
    raw_edges: Sequence[tuple[int, int]],
    mode: str,
    rng: random.Random | None = None,
) -> list[int]:
    adj = [0] * num_vertices
    for u, v in raw_edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    rem = list(range(num_vertices))
    order: list[int] = []
    while rem:
        scored: list[tuple[int, int, float, int]] = []
        for v in rem:
            nbrs = adj[v]
            deg = nbrs.bit_count()
            if mode == "min_degree":
                primary = deg
                secondary = 0
            else:
                # Exact fill count when eliminating v.
                fill = 0
                x = nbrs
                while x:
                    lx = x & -x
                    u = lx.bit_length() - 1
                    x ^= lx
                    fill += (nbrs & ~adj[u] & ~(1 << u)).bit_count()
                fill //= 2
                primary = fill
                secondary = deg
            tie = rng.random() if rng is not None else 0.0
            scored.append((primary, secondary, tie, v))
        scored.sort()
        v = scored[0][3]
        order.append(v)
        rem.remove(v)
        nbrs = adj[v]
        bv = 1 << v
        x = nbrs
        while x:
            lx = x & -x
            u = lx.bit_length() - 1
            x ^= lx
            adj[u] = (adj[u] & ~bv) | (nbrs & ~(1 << u))
        adj[v] = 0
    return order


def _fill_in_subset_dp(
    num_vertices: int,
    raw_edges: Sequence[tuple[int, int]],
    *,
    max_vertices: int = DEFAULT_GRAPH_DP_MAX_VERTICES,
    max_states: int = DEFAULT_GRAPH_DP_MAX_STATES,
) -> tuple[int, list[int], int] | None:
    """Exact Held-Karp subset DP for undirected minimum fill-in."""
    n = num_vertices
    if n == 0 or n > max_vertices or (1 << n) > max_states:
        return None
    orig_adj = [0] * n
    for u, v in raw_edges:
        if u != v:
            orig_adj[u] |= 1 << v
            orig_adj[v] |= 1 << u

    n_states = 1 << n
    inf = 10**18
    dp = [inf] * n_states
    parent = [-1] * n_states
    dp[0] = 0

    def _fill_state(mask: int) -> list[int]:
        adj = list(orig_adj)
        mm = mask
        while mm:
            lsb = mm & -mm
            w = lsb.bit_length() - 1
            mm ^= lsb
            nbrs = adj[w]
            bw = 1 << w
            x = nbrs
            while x:
                lx = x & -x
                u = lx.bit_length() - 1
                x ^= lx
                adj[u] = (adj[u] & ~bw) | (nbrs & ~(1 << u))
            adj[w] = 0
        return adj

    # Connected component check noted in caller; here run exact bitmask DP.
    for mask in range(n_states - 1):
        base_cost = dp[mask]
        if base_cost >= inf:
            continue
        adj = _fill_state(mask)
        for v in range(n):
            bit_v = 1 << v
            if mask & bit_v:
                continue
            nbrs = adj[v]
            fill = 0
            x = nbrs
            while x:
                lx = x & -x
                u = lx.bit_length() - 1
                x ^= lx
                fill += (nbrs & ~adj[u] & ~(1 << u)).bit_count()
            fill //= 2
            nxt = mask | bit_v
            cand = base_cost + fill
            if cand < dp[nxt]:
                dp[nxt] = cand
                parent[nxt] = v

    full = n_states - 1
    opt_cost = dp[full]
    order_rev: list[int] = []
    cur = full
    while cur:
        v = parent[cur]
        order_rev.append(v)
        cur ^= 1 << v
    order_rev.reverse()
    verified_cost = eval_fill_in_exact(num_vertices, raw_edges, order_rev)
    if verified_cost != opt_cost:
        return None
    return opt_cost, order_rev, n_states


def _mutate_perm(perm: list[int], rng: random.Random) -> list[int]:
    out = perm[:]
    if len(out) < 2:
        return out
    move = rng.randrange(3)
    i, j = rng.sample(range(len(out)), 2)
    if move == 0:
        out[i], out[j] = out[j], out[i]
    elif move == 1:
        val = out.pop(i)
        out.insert(j, val)
    else:
        if i > j:
            i, j = j, i
        out[i : j + 1] = reversed(out[i : j + 1])
    return out


def _order_crossover(a: Sequence[int], b: Sequence[int], rng: random.Random) -> list[int]:
    n = len(a)
    if n < 2:
        return list(a)
    i, j = sorted(rng.sample(range(n), 2))
    child: list[int | None] = [None] * n
    used: set[int] = set()
    for k in range(i, j + 1):
        child[k] = a[k]
        used.add(a[k])
    pos = (j + 1) % n
    for x in b:
        if x not in used:
            while child[pos] is not None:
                pos = (pos + 1) % n
            child[pos] = x
            used.add(x)
    return [x for x in child if x is not None]


def _count_undirected_components(num_vertices: int, edges: Sequence[tuple[int, int]]) -> int:
    parent = list(range(num_vertices))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u, v in edges:
        if 0 <= u < num_vertices and 0 <= v < num_vertices:
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv
    return len({find(i) for i in range(num_vertices)})


def audit_graph_elimination_case(
    race_id: str,
    case_data: dict[str, Any],
    meta: dict[str, Any],
    *,
    seeds: int,
    budget: int,
) -> dict[str, Any]:
    spec = case_data["spec_data"]
    mode = str(spec.get("mode") or "jacobian")
    case_id = str(case_data["case_id"])
    baseline_cost = int(case_data["baseline_cost"])
    reference_cost = int(case_data["reference_cost"])

    if mode == "jacobian":
        num_nodes = int(spec["num_nodes"])
        intermediates = [int(v) for v in spec["intermediates"]]
        raw_edges = [(int(e[0]), int(e[1]), int(e[2])) for e in spec["edges"]]
        n_perm = len(intermediates)

        def eval_fn(order: Sequence[int]) -> int:
            return eval_jacobian_elim_exact(raw_edges, order)

        def make_greedy(label: str, rng: random.Random | None = None) -> list[int]:
            return _jacobian_greedy_order(num_nodes, raw_edges, intermediates, label, rng=rng)

        n_comp = _count_undirected_components(num_nodes, [(u, t) for u, t, _ in raw_edges])
        sym_notes = (
            f"DAG with {num_nodes} nodes ({len(intermediates)} intermediates, {len(raw_edges)} edges, "
            f"{n_comp} undirected component(s)); elimination order inside a subset leaves the resulting "
            "edge-existence relation invariant (exact Held-Karp subset DP state)."
        )
        log10_space = _log10_factorial(n_perm)
        space_desc = f"{n_perm}! permutations of {n_perm} intermediate vertices"
    else:
        num_vertices = int(spec["num_vertices"])
        raw_uedges = [(int(e[0]), int(e[1])) for e in spec["edges"]]
        n_perm = num_vertices

        def eval_fn(order: Sequence[int]) -> int:
            return eval_fill_in_exact(num_vertices, raw_uedges, order)

        def make_greedy(label: str, rng: random.Random | None = None) -> list[int]:
            return _fill_in_greedy_order(num_vertices, raw_uedges, label, rng=rng)

        n_comp = _count_undirected_components(num_vertices, raw_uedges)
        sym_notes = (
            f"Undirected graph with {num_vertices} vertices, {len(raw_uedges)} edges, "
            f"{n_comp} connected component(s); fill-in graph state depends only on the eliminated subset."
        )
        log10_space = _log10_factorial(n_perm)
        space_desc = f"{n_perm}! elimination orderings over {n_perm} vertices"

    methods_run: list[dict[str, Any]] = []
    curve: list[list[int]] = []
    total_evals = 0
    first_imp_evals: list[int | None] = []
    overall_best: int | None = None

    # 1. Strong baseline / greedy
    t0 = time.perf_counter()
    greedy_candidates = (
        ["markowitz", "forward", "reverse"] if mode == "jacobian" else ["min_fill", "min_degree"]
    )
    g_best = 10**18
    g_evals = 0
    for strat in greedy_candidates:
        cand_order = make_greedy(strat)
        c = eval_fn(cand_order)
        g_evals += 1
        total_evals += 1
        if c < g_best:
            g_best = c
        _record_checkpoint(curve, total_evals, g_best if overall_best is None else min(overall_best, g_best))
    overall_best = g_best
    greedy_beat_ref = g_best < reference_cost
    methods_run.append(
        _format_method(
            "greedy_baseline",
            g_best,
            g_evals,
            time.perf_counter() - t0,
            reference_cost,
            extra={"strategies": greedy_candidates},
        )
    )

    # 2. Multi-seed local search
    t0 = time.perf_counter()
    ls_best = 10**18
    ls_evals = 0
    per_seed_budget = max(20, budget // max(1, seeds))
    for s in range(seeds):
        rng = random.Random(1000 + s * 37)
        cur = make_greedy("markowitz" if mode == "jacobian" else "min_fill", rng=rng)
        if s > 0:
            cur = cur[:]
            rng.shuffle(cur)
        cur_cost = eval_fn(cur)
        ls_evals += 1
        total_evals += 1
        seed_imp: int | None = 1 if cur_cost < reference_cost else None
        seed_evals = 1
        while seed_evals < per_seed_budget:
            cand = _mutate_perm(cur, rng)
            cand_cost = eval_fn(cand)
            ls_evals += 1
            seed_evals += 1
            total_evals += 1
            if cand_cost <= cur_cost:
                cur, cur_cost = cand, cand_cost
            if seed_imp is None and cur_cost < reference_cost:
                seed_imp = seed_evals
            if cur_cost < overall_best:
                overall_best = cur_cost
                _record_checkpoint(curve, total_evals, overall_best)
        if cur_cost < ls_best:
            ls_best = cur_cost
        first_imp_evals.append(seed_imp)
    methods_run.append(
        _format_method(
            "multi_seed_local_search",
            ls_best,
            ls_evals,
            time.perf_counter() - t0,
            reference_cost,
            extra={"seeds": seeds, "eval_budget": per_seed_budget * seeds},
        )
    )

    # 3. Simulated annealing / evolutionary search
    t0 = time.perf_counter()
    sa_best = 10**18
    sa_evals = 0
    sa_budget = max(30, budget)
    rng = random.Random(2026)
    pop_size = min(12, max(4, sa_budget // 25))
    pop: list[tuple[int, list[int]]] = []
    for i in range(pop_size):
        ord_i = make_greedy("markowitz" if mode == "jacobian" else "min_fill", rng=rng)
        if i >= 2:
            rng.shuffle(ord_i)
        c_i = eval_fn(ord_i)
        sa_evals += 1
        total_evals += 1
        pop.append((c_i, ord_i))
        if c_i < sa_best:
            sa_best = c_i
        if c_i < overall_best:
            overall_best = c_i
            _record_checkpoint(curve, total_evals, overall_best)
    pop.sort(key=lambda x: x[0])
    cur_c, cur_p = pop[0]
    while sa_evals < sa_budget:
        progress = sa_evals / max(1, sa_budget)
        temp = max(0.05, 5.0 * (1.0 - progress))
        if sa_evals % 3 == 0 and len(pop) >= 2:
            p1 = rng.choice(pop[: max(2, len(pop) // 2)])[1]
            p2 = rng.choice(pop)[1]
            cand = _mutate_perm(_order_crossover(p1, p2, rng), rng)
        else:
            cand = _mutate_perm(cur_p, rng)
        c_cand = eval_fn(cand)
        sa_evals += 1
        total_evals += 1
        delta = c_cand - cur_c
        if delta <= 0 or rng.random() < math.exp(-delta / temp):
            cur_c, cur_p = c_cand, cand
        pop.append((c_cand, cand))
        pop.sort(key=lambda x: x[0])
        del pop[pop_size:]
        if c_cand < sa_best:
            sa_best = c_cand
        if c_cand < overall_best:
            overall_best = c_cand
            _record_checkpoint(curve, total_evals, overall_best)
    methods_run.append(
        _format_method(
            "simulated_annealing_evolutionary",
            sa_best,
            sa_evals,
            time.perf_counter() - t0,
            reference_cost,
            extra={"population_size": pop_size, "eval_budget": sa_budget},
        )
    )

    # 4. Exact subset DP (when tractable within vertex/state cap)
    t0 = time.perf_counter()
    if mode == "jacobian":
        dp_res = _jacobian_subset_dp(num_nodes, raw_edges, intermediates)
    else:
        dp_res = _fill_in_subset_dp(num_vertices, raw_uedges)
    dp_wall = time.perf_counter() - t0
    exact_dp_solved = False
    lean_lb, lean_lb_kind, lean_lb_note = _read_case_lean_lb(case_data)
    if dp_res is not None:
        dp_cost, dp_order, dp_states = dp_res
        exact_dp_solved = True
        total_evals += dp_states
        if dp_cost < overall_best:
            overall_best = dp_cost
        _record_checkpoint(curve, total_evals, overall_best, force=True)
        methods_run.append(
            _format_method(
                "exact_subset_dp",
                dp_cost,
                dp_states,
                dp_wall,
                reference_cost,
                exact_certificate_note=(
                    "Exact Held-Karp subset DP over all intermediate elimination subsets "
                    "(computational evidence only; NOT a Lean-certified lower bound)."
                ),
                extra={"witness_order": dp_order, "dp_states": dp_states},
            )
        )
        if lean_lb is not None:
            lb_val, lb_kind, lb_note = lean_lb, lean_lb_kind, lean_lb_note
        else:
            lb_val = dp_cost
            lb_kind = "exact_dp_computational"
            lb_note = (
                f"Exact subset DP explored all {dp_states} subset states; verified witness "
                f"cost={dp_cost}. Computational evidence != Lean-certified optimality."
            )
    else:
        methods_run.append(
            _format_method(
                "exact_subset_dp",
                None,
                0,
                dp_wall,
                reference_cost,
                exact_certificate_note=(
                    f"Skipped: n_perm={n_perm} exceeds cap "
                    f"(max_vertices={DEFAULT_GRAPH_DP_MAX_VERTICES}, max_states={DEFAULT_GRAPH_DP_MAX_STATES}) "
                    "or graph is not a duplicate-free DAG."
                ),
            )
        )
        if lean_lb is not None:
            lb_val, lb_kind, lb_note = lean_lb, lean_lb_kind, lean_lb_note
        else:
            lb_val, lb_kind, lb_note = None, "unknown", "No tractable exact DP or Lean bound available."

    if curve and curve[-1][0] != total_evals:
        curve.append([total_evals, overall_best])
    found_imps = [x for x in first_imp_evals if x is not None]
    best_ttfi = min(found_imps) if found_imps else None

    sat = _classify_saturation(
        contract_classification=meta.get("contract_classification"),
        reference_cost=reference_cost,
        best_cost=overall_best,
        lb_kind=lb_kind,
        lb_value=lb_val,
        effective_space_log10=log10_space,
        time_to_first_improvement=best_ttfi,
        greedy_beat_ref=greedy_beat_ref,
        exact_dp_solved=exact_dp_solved,
        budget=budget,
    )
    return {
        "race_id": race_id,
        "case_id": case_id,
        "checker_family": "GraphElimination",
        "mode": mode,
        "baseline_cost": baseline_cost,
        "reference_cost": reference_cost,
        "best_cost_found": overall_best,
        "effective_search_space_estimate": _format_space_estimate(log10_space, space_desc),
        "symmetry_notes": sym_notes,
        "methods_run": methods_run,
        "known_lower_bound": {
            "value": lb_val,
            "kind": lb_kind,
            "scope": "full_contract" if lb_val is not None else "unknown",
            "note": lb_note,
        },
        "optimality_gap": _compute_optimality_gap(reference_cost, overall_best, lb_val, lb_kind),
        "time_to_first_improvement_evals": {
            "per_seed": first_imp_evals,
            "min_evals": best_ttfi,
        },
        "improvement_curve": _downsample_curve(curve),
        "saturation_classification": sat,
        "methodology_note": METHODOLOGY_NOTE,
    }


# ============================================================================
# Family 2: DynamicMaskCover
# ============================================================================


def _dmc_case_from_dict(race_id: str, case_data: dict[str, Any]) -> DynamicMaskCoverCase:
    s = case_data["spec_data"]
    return DynamicMaskCoverCase(
        race_id=race_id,
        case_id=str(case_data["case_id"]),
        num_q=int(s["num_q"]),
        num_k=int(s["num_k"]),
        doc_ids_q=tuple(int(x) for x in s["doc_ids_q"]),
        doc_ids_k=tuple(int(x) for x in s["doc_ids_k"]),
        causal=bool(s["causal"]),
        window_radius=int(s["window_radius"]),
        global_k=tuple(int(x) for x in s["global_k"]),
        allowed_tiles=tuple((int(h), int(w)) for h, w in s["allowed_tiles"]),
        build_cost_per_tile=int(s["build_cost_per_tile"]),
        meta_read_cost=int(s["meta_read_cost"]),
        partial_pred_overhead=int(s["partial_pred_overhead"]),
        max_tiles=int(s["max_tiles"]),
        max_cost=int(s["max_cost"]),
    )


def _dmc_structural_floor(case: DynamicMaskCoverCase, act: set[tuple[int, int]]) -> tuple[int, str]:
    """Provably valid universal amortized-packing lower bound over ALL valid covers.

    Includes cross-doc partial tiles so the floor can never falsely exclude a
    legal tile in the unrestricted ``DynamicMaskCover`` checker grammar.
    """
    if not act:
        return 0, "Empty active mask."
    bm = case.build_cost_per_tile + case.meta_read_cost
    po = case.partial_pred_overhead
    max_area = max(h * w for h, w in case.allowed_tiles)
    simple_lb = len(act) + bm * ((len(act) + max_area - 1) // max_area)

    # Prefix sums of active mask for O(1) rectangle active count.
    nq, nk = case.num_q, case.num_k
    ps = [[0] * (nk + 1) for _ in range(nq + 1)]
    for q, k in act:
        ps[q + 1][k + 1] = 1
    for q in range(1, nq + 1):
        row = ps[q]
        prev = ps[q - 1]
        for k in range(1, nk + 1):
            row[k] += row[k - 1] + prev[k] - prev[k - 1]

    def rect_act(r0: int, c0: int, h: int, w: int) -> int:
        r1, c1 = r0 + h, c0 + w
        return ps[r1][c1] - ps[r0][c1] - ps[r1][c0] + ps[r0][c0]

    # Minimum amortized cost per active cell over every valid full or partial tile covering it.
    best_amort: dict[tuple[int, int], float] = {cell: 1.0 + bm for cell in act}
    for h, w in case.allowed_tiles:
        area = h * w
        for r0 in range(0, nq - h + 1):
            for c0 in range(0, nk - w + 1):
                cnt = rect_act(r0, c0, h, w)
                if cnt == 0:
                    continue
                if cnt == area:
                    amort = (area + bm) / area
                else:
                    amort = (area + bm + po) / cnt
                if amort >= 1.0 + bm:
                    continue
                for q in range(r0, r0 + h):
                    for k in range(c0, c0 + w):
                        cell = (q, k)
                        if cell in best_amort and amort < best_amort[cell]:
                            best_amort[cell] = amort

    dual_lb = math.ceil(sum(best_amort.values()) - 1e-9)
    if dual_lb >= simple_lb:
        return dual_lb, (
            f"Universal fractional amortized-cost dual floor over all full+partial tiles "
            f"(including cross-doc partial tiles): ceil(sum min_t cost(t)/|rect(t)∩active|)={dual_lb}."
        )
    return simple_lb, (
        f"Universal area+tile-count floor: |active|={len(act)} + (build+meta={bm})*ceil({len(act)}/{max_area})={simple_lb}."
    )


def _dmc_build_prefix_and_docs(
    case: DynamicMaskCoverCase, act: set[tuple[int, int]]
) -> tuple[dict[int, set[tuple[int, int]]], bool]:
    """Partition active cells by doc_id and check if any allowed tile bridges doc_ids."""
    by_doc: dict[int, set[tuple[int, int]]] = defaultdict(set)
    for q, k in act:
        by_doc[case.doc_ids_q[q]].add((q, k))
    # Check whether any allowed tile rectangle can contain active cells from >=2 doc_ids.
    can_bridge = False
    max_h = max(h for h, _ in case.allowed_tiles)
    max_w = max(w for _, w in case.allowed_tiles)
    docs = sorted(by_doc.keys())
    if len(docs) >= 2:
        boxes = {}
        for d in docs:
            qs = [q for q, _ in by_doc[d]]
            ks = [k for _, k in by_doc[d]]
            boxes[d] = (min(qs), max(qs), min(ks), max(ks))
        for i, d1 in enumerate(docs):
            r1a, r1b, c1a, c1b = boxes[d1]
            for d2 in docs[i + 1 :]:
                r2a, r2b, c2a, c2b = boxes[d2]
                r_gap = max(0, max(r1a, r2a) - min(r1b, r2b)) + 1
                c_gap = max(0, max(c1a, c2a) - min(c1b, c2b)) + 1
                if r_gap <= max_h and c_gap <= max_w:
                    can_bridge = True
                    break
            if can_bridge:
                break
    return dict(by_doc), can_bridge


def _dmc_tile_for_rect(
    r0: int,
    c0: int,
    h: int,
    w: int,
    remaining: set[tuple[int, int]],
    allow_partial: bool,
) -> tuple[MaskTileSpec, list[tuple[int, int]]] | None:
    area = h * w
    cells: list[tuple[int, int]] = []
    for q in range(r0, r0 + h):
        for k in range(c0, c0 + w):
            if (q, k) in remaining:
                cells.append((q, k))
    if not cells:
        return None
    if len(cells) == area:
        return MaskTileSpec(r0=r0, c0=c0, h=h, w=w, is_partial=False, residual=()), cells
    if not allow_partial:
        return None
    return MaskTileSpec(r0=r0, c0=c0, h=h, w=w, is_partial=True, residual=tuple(cells)), cells


def _dmc_greedy_cover(
    case: DynamicMaskCoverCase,
    target_cells: set[tuple[int, int]],
    *,
    allow_partial: bool = True,
    rng: random.Random | None = None,
    randomize_top_k: int = 1,
) -> list[MaskTileSpec]:
    bm = case.build_cost_per_tile + case.meta_read_cost
    po = case.partial_pred_overhead
    rem = set(target_cells)
    tiles: list[MaskTileSpec] = []
    # Restrict candidate bounds to bbox of target_cells for speed.
    if not rem:
        return tiles
    min_r = min(q for q, _ in rem)
    max_r = max(q for q, _ in rem)
    min_c = min(k for _, k in rem)
    max_c = max(k for _, k in rem)
    shapes = sorted(case.allowed_tiles, key=lambda hw: -(hw[0] * hw[1]))

    while rem:
        # Build occupancy grid for fast lookup? Bounding box <= 48x48, so a set is fast,
        # especially when anchoring candidates around uncovered cells.
        best_cands: list[tuple[float, int, MaskTileSpec, list[tuple[int, int]]]] = []
        best_score = float("inf")
        seen_rects: set[tuple[int, int, int, int]] = set()
        # Only test rectangles that contain at least one remaining cell.
        # On large components sample up to 64 anchor cells if rng is given; otherwise iterate all.
        anchors = sorted(rem)
        for aq, ak in anchors:
            for h, w in shapes:
                area = h * w
                # Test anchored positions where (aq, ak) lies inside [r0, r0+h) x [c0, c0+w).
                r_lo = max(0, min_r, aq - h + 1)
                r_hi = min(case.num_q - h, max_r, aq)
                c_lo = max(0, min_c, ak - w + 1)
                c_hi = min(case.num_k - w, max_c, ak)
                if r_lo > r_hi or c_lo > c_hi:
                    continue
                for r0 in range(r_lo, r_hi + 1):
                    for c0 in range(c_lo, c_hi + 1):
                        key = (r0, c0, h, w)
                        if key in seen_rects:
                            continue
                        seen_rects.add(key)
                        res = _dmc_tile_for_rect(r0, c0, h, w, rem, allow_partial)
                        if res is None:
                            continue
                        spec_t, covered_cells = res
                        tcost = area + bm + (po if spec_t.is_partial else 0)
                        score = tcost / len(covered_cells)
                        # Require disjointness from already placed tiles (important for partial rects).
                        if tiles and any(
                            not (
                                spec_t.r0 + spec_t.h <= pt.r0
                                or pt.r0 + pt.h <= spec_t.r0
                                or spec_t.c0 + spec_t.w <= pt.c0
                                or pt.c0 + pt.w <= spec_t.c0
                            )
                            for pt in tiles
                        ):
                            continue
                        if randomize_top_k <= 1:
                            if score < best_score - 1e-12 or (
                                abs(score - best_score) <= 1e-12 and len(covered_cells) > (best_cands[0][1] if best_cands else -1)
                            ):
                                best_score = score
                                best_cands = [(score, len(covered_cells), spec_t, covered_cells)]
                        else:
                            best_cands.append((score, -len(covered_cells), spec_t, covered_cells))
            if randomize_top_k <= 1 and best_score <= 1.0 + bm / (shapes[0][0] * shapes[0][1]) + 1e-12:
                break
        if not best_cands:
            # Guaranteed fallback: cover one remaining cell with a 1x1 full tile.
            aq, ak = next(iter(sorted(rem)))
            tiles.append(MaskTileSpec(r0=aq, c0=ak, h=1, w=1, is_partial=False, residual=()))
            rem.remove((aq, ak))
            continue
        if randomize_top_k > 1 and rng is not None:
            best_cands.sort(key=lambda x: (x[0], x[1]))
            pick = rng.randrange(min(randomize_top_k, len(best_cands)))
            _, _, chosen, cov = best_cands[pick]
        else:
            _, _, chosen, cov = best_cands[0]
        tiles.append(chosen)
        for cell in cov:
            rem.discard(cell)
    return tiles


def _dmc_rects_overlap(a: MaskTileSpec, b: MaskTileSpec) -> bool:
    return not (
        a.r0 + a.h <= b.r0
        or b.r0 + b.h <= a.r0
        or a.c0 + a.w <= b.c0
        or b.c0 + b.w <= a.c0
    )


def _dmc_merge_polish(case: DynamicMaskCoverCase, tiles: list[MaskTileSpec]) -> list[MaskTileSpec]:
    """Iteratively replace any group of tiles completely inside an allowed rect if strictly cheaper."""
    bm = case.build_cost_per_tile + case.meta_read_cost
    po = case.partial_pred_overhead
    cur = list(tiles)
    shapes = [(h, w, h * w) for h, w in case.allowed_tiles if h * w > 1]
    improved = True
    while improved:
        improved = False
        bounds = [(t.r0, t.c0, t.r0 + t.h, t.c0 + t.w) for t in cur]
        tile_costs = [
            t.h * t.w + bm + (po if t.is_partial else 0) for t in cur
        ]
        min_r = min(b[0] for b in bounds)
        max_r = max(b[2] for b in bounds)
        min_c = min(b[1] for b in bounds)
        max_c = max(b[3] for b in bounds)
        corners_r = sorted({b[0] for b in bounds})
        corners_c = sorted({b[1] for b in bounds})
        best_gain = 0
        best_plan: tuple[list[int], int, int, int, int, int] | None = None
        for h, w, area in shapes:
            if h > max_r - min_r or w > max_c - min_c:
                continue
            for r0 in corners_r:
                r1 = r0 + h
                if r1 > case.num_q or r0 >= max_r:
                    continue
                row_cands = [i for i, b in enumerate(bounds) if b[0] < r1 and b[2] > r0]
                if len(row_cands) < 2:
                    continue
                for c0 in corners_c:
                    c1 = c0 + w
                    if c1 > case.num_k or c0 >= max_c:
                        continue
                    hit: list[int] = []
                    ok = True
                    for idx in row_cands:
                        br0, bc0, br1, bc1 = bounds[idx]
                        if bc0 < c1 and bc1 > c0:
                            if br0 < r0 or bc0 < c0 or br1 > r1 or bc1 > c1:
                                ok = False
                                break
                            hit.append(idx)
                    if not ok or len(hit) < 2:
                        continue
                    old_cost = sum(tile_costs[i] for i in hit)
                    act_cnt = sum(
                        len(cur[i].residual) if cur[i].is_partial else cur[i].h * cur[i].w
                        for i in hit
                    )
                    new_cost = area + bm + (po if act_cnt < area else 0)
                    gain = old_cost - new_cost
                    if gain > best_gain:
                        best_gain = gain
                        best_plan = (hit, r0, c0, h, w, area)
        if best_plan is not None:
            hit, r0, c0, h, w, area = best_plan
            merged_cells: list[tuple[int, int]] = []
            for i in hit:
                t = cur[i]
                if t.is_partial:
                    merged_cells.extend(t.residual)
                else:
                    for q in range(t.r0, t.r0 + t.h):
                        for k in range(t.c0, t.c0 + t.w):
                            merged_cells.append((q, k))
            merged_cells.sort()
            is_p = len(merged_cells) < area
            hit_set = set(hit)
            cur = [t for i, t in enumerate(cur) if i not in hit_set]
            cur.append(
                MaskTileSpec(
                    r0=r0,
                    c0=c0,
                    h=h,
                    w=w,
                    is_partial=is_p,
                    residual=(tuple(merged_cells) if is_p else ()),
                )
            )
            improved = True
    return cur


def _dmc_shift_tiles(tiles: Sequence[MaskTileSpec], dr: int, dc: int) -> list[MaskTileSpec]:
    out: list[MaskTileSpec] = []
    for t in tiles:
        if t.is_partial:
            out.append(
                MaskTileSpec(
                    r0=t.r0 + dr,
                    c0=t.c0 + dc,
                    h=t.h,
                    w=t.w,
                    is_partial=True,
                    residual=tuple((q + dr, k + dc) for q, k in t.residual),
                )
            )
        else:
            out.append(MaskTileSpec(r0=t.r0 + dr, c0=t.c0 + dc, h=t.h, w=t.w, is_partial=False))
    return out


def _dmc_signature(cells: set[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    r0 = min(q for q, _ in cells)
    c0 = min(k for _, k in cells)
    return tuple(sorted((q - r0, k - c0) for q, k in cells))


def _dmc_repack_neighborhood(
    case: DynamicMaskCoverCase,
    tiles: list[MaskTileSpec],
    rng: random.Random,
    *,
    allow_partial: bool = True,
    k_remove: int = 3,
) -> list[MaskTileSpec]:
    if not tiles:
        return tiles
    # Pick a random seed tile and remove it plus its k_remove-1 nearest neighbors.
    pivot = rng.choice(tiles)
    pr, pc = pivot.r0 + pivot.h / 2.0, pivot.c0 + pivot.w / 2.0
    indexed = sorted(
        range(len(tiles)),
        key=lambda i: abs(tiles[i].r0 + tiles[i].h / 2.0 - pr) + abs(tiles[i].c0 + tiles[i].w / 2.0 - pc),
    )
    remove_idx = set(indexed[: min(k_remove, len(tiles))])
    kept = [t for i, t in enumerate(tiles) if i not in remove_idx]
    hole_cells: set[tuple[int, int]] = set()
    for i in remove_idx:
        t = tiles[i]
        if t.is_partial:
            hole_cells.update(t.residual)
        else:
            for q in range(t.r0, t.r0 + t.h):
                for k in range(t.c0, t.c0 + t.w):
                    hole_cells.add((q, k))
    # Refill hole while staying disjoint from kept tiles.
    bm = case.build_cost_per_tile + case.meta_read_cost
    po = case.partial_pred_overhead
    rem = set(hole_cells)
    min_r = min(q for q, _ in rem)
    max_r = max(q for q, _ in rem)
    min_c = min(k for _, k in rem)
    max_c = max(k for _, k in rem)
    placed = list(kept)
    placed_bounds = [(t.r0, t.c0, t.r0 + t.h, t.c0 + t.w) for t in placed]
    shapes = list(case.allowed_tiles)
    while rem:
        cands: list[tuple[float, int, MaskTileSpec, list[tuple[int, int]]]] = []
        seen: set[tuple[int, int, int, int]] = set()
        for aq, ak in sorted(rem)[:8]:
            for h, w in shapes:
                area = h * w
                r_lo = max(0, min_r, aq - h + 1)
                r_hi = min(case.num_q - h, max_r, aq)
                c_lo = max(0, min_c, ak - w + 1)
                c_hi = min(case.num_k - w, max_c, ak)
                for r0 in range(r_lo, r_hi + 1):
                    r1 = r0 + h
                    for c0 in range(c_lo, c_hi + 1):
                        key = (r0, c0, h, w)
                        if key in seen:
                            continue
                        seen.add(key)
                        c1 = c0 + w
                        overlaps = False
                        for pr0, pc0, pr1, pc1 in placed_bounds:
                            if r0 < pr1 and r1 > pr0 and c0 < pc1 and c1 > pc0:
                                overlaps = True
                                break
                        if overlaps:
                            continue
                        res = _dmc_tile_for_rect(r0, c0, h, w, rem, allow_partial)
                        if res is None:
                            continue
                        spec_t, cov = res
                        tcost = area + bm + (po if spec_t.is_partial else 0)
                        cands.append((tcost / len(cov), -len(cov), spec_t, cov))
        if not cands:
            aq, ak = next(iter(sorted(rem)))
            placed.append(MaskTileSpec(r0=aq, c0=ak, h=1, w=1, is_partial=False))
            placed_bounds.append((aq, ak, aq + 1, ak + 1))
            rem.remove((aq, ak))
            continue
        cands.sort(key=lambda x: (x[0], x[1]))
        pick = rng.randrange(min(4, len(cands)))
        _, _, chosen, cov = cands[pick]
        placed.append(chosen)
        placed_bounds.append((chosen.r0, chosen.c0, chosen.r0 + chosen.h, chosen.c0 + chosen.w))
        for cell in cov:
            rem.discard(cell)
    return _dmc_merge_polish(case, placed)


def _dmc_component_bnb(
    case: DynamicMaskCoverCase,
    comp_cells: set[tuple[int, int]],
    upper_bound: int,
    *,
    max_nodes: int = DEFAULT_DMC_BNB_MAX_NODES,
) -> tuple[int | None, list[MaskTileSpec] | None, int, bool]:
    """Bounded branch-and-bound for exact document-isolated tile cover of one component.

    Returns ``(best_cost, best_tiles, nodes_visited, completed)``.
    """
    if len(comp_cells) > DEFAULT_DMC_BNB_MAX_ACTIVE:
        return None, None, 0, False
    bm = case.build_cost_per_tile + case.meta_read_cost
    po = case.partial_pred_overhead
    min_r = min(q for q, _ in comp_cells)
    max_r = max(q for q, _ in comp_cells)
    min_c = min(k for _, k in comp_cells)
    max_c = max(k for _, k in comp_cells)
    # Precompute bitmask mapping for component cells.
    cell_list = sorted(comp_cells)
    cell_idx = {c: i for i, c in enumerate(cell_list)}
    n = len(cell_list)
    full_mask = (1 << n) - 1

    # Candidate full and partial tiles that stay inside bounding box of component (for doc isolation).
    # Each entry: (cover_mask, rect_occ_cells_mask_or_rect, tile_cost, tile_spec)
    # Track rectangle conflict via bitmask over the bbox cells!
    bh = max_r - min_r + 1
    bw = max_c - min_c + 1
    if bh * bw > 256:
        return None, None, 0, False
    # For each cell, precompute candidate tiles covering it.
    tiles_by_cell: list[list[tuple[int, int, int, MaskTileSpec]]] = [[] for _ in range(n)]
    seen_rects: set[tuple[int, int, int, int]] = set()
    for h, w in case.allowed_tiles:
        area = h * w
        for r0 in range(min_r, max_r - h + 2):
            if r0 < 0 or r0 + h > case.num_q:
                continue
            for c0 in range(min_c, max_c - w + 2):
                if c0 < 0 or c0 + w > case.num_k:
                    continue
                if (r0, c0, h, w) in seen_rects:
                    continue
                seen_rects.add((r0, c0, h, w))
                cov_mask = 0
                cov_list: list[tuple[int, int]] = []
                for q in range(r0, r0 + h):
                    for k in range(c0, c0 + w):
                        idx = cell_idx.get((q, k))
                        if idx is not None:
                            cov_mask |= 1 << idx
                            cov_list.append((q, k))
                if cov_mask == 0:
                    continue
                is_p = len(cov_list) < area
                tcost = area + bm + (po if is_p else 0)
                if len(cov_list) > 1 and tcost >= len(cov_list) * (1 + bm):
                    continue
                rect_mask = 0
                for q in range(r0, r0 + h):
                    rq = (q - min_r) * bw
                    for k in range(c0, c0 + w):
                        rect_mask |= 1 << (rq + (k - min_c))
                spec_t = MaskTileSpec(
                    r0=r0,
                    c0=c0,
                    h=h,
                    w=w,
                    is_partial=is_p,
                    residual=(tuple(cov_list) if is_p else ()),
                )
                for q, k in cov_list:
                    tiles_by_cell[cell_idx[(q, k)]].append((cov_mask, rect_mask, tcost, spec_t))
    for lst in tiles_by_cell:
        lst.sort(key=lambda x: (x[2] / x[0].bit_count(), -x[0].bit_count()))

    best_cost = upper_bound
    best_tiles: list[MaskTileSpec] | None = None
    nodes = 0
    aborted = False
    max_area = max(h * w for h, w in case.allowed_tiles)

    def dfs(rem_mask: int, occ_rect: int, cur_cost: int, chosen: list[MaskTileSpec]) -> None:
        nonlocal best_cost, best_tiles, nodes, aborted
        if aborted:
            return
        nodes += 1
        if nodes > max_nodes:
            aborted = True
            return
        if rem_mask == 0:
            if cur_cost < best_cost:
                best_cost = cur_cost
                best_tiles = list(chosen)
            return
        rcnt = rem_mask.bit_count()
        lb = cur_cost + rcnt + bm * ((rcnt + max_area - 1) // max_area)
        if lb >= best_cost:
            return
        # Branch on first uncovered cell.
        lsb = rem_mask & -rem_mask
        ci = lsb.bit_length() - 1
        for cov_mask, rect_mask, tcost, spec_t in tiles_by_cell[ci]:
            if rect_mask & occ_rect:
                continue
            if (cov_mask & rem_mask) != cov_mask:
                continue
            if cur_cost + tcost >= best_cost:
                continue
            chosen.append(spec_t)
            dfs(rem_mask ^ cov_mask, occ_rect | rect_mask, cur_cost + tcost, chosen)
            chosen.pop()

    dfs(full_mask, 0, 0, [])
    return (best_cost if best_tiles is not None else None), best_tiles, nodes, (not aborted)


def audit_dynamic_mask_cover_case(
    race_id: str,
    case_data: dict[str, Any],
    meta: dict[str, Any],
    *,
    seeds: int,
    budget: int,
) -> dict[str, Any]:
    case = _dmc_case_from_dict(race_id, case_data)
    case_id = case.case_id
    baseline_cost = int(case_data["baseline_cost"])
    reference_cost = int(case_data["reference_cost"])
    act = active_cells(case)
    by_doc, can_bridge = _dmc_build_prefix_and_docs(case, act)
    sig_groups: dict[tuple[tuple[int, int], ...], list[int]] = defaultdict(list)
    for d, cells in by_doc.items():
        sig_groups[_dmc_signature(cells)].append(d)

    unique_sigs = len(sig_groups)
    max_comp_size = max((len(c) for c in by_doc.values()), default=0)
    # Conservative effective search-space estimate based on active cells & branching factor.
    log10_space = len(act) * math.log10(max(2, len(case.allowed_tiles))) / 2.0
    sym_notes = (
        f"Grid {case.num_q}x{case.num_k} with {len(act)} active cells across {len(by_doc)} doc_id "
        f"partition(s) ({unique_sigs} unique branch shape(s), max component={max_comp_size} active cells). "
        f"Cross-doc partial tiles possible in unrestricted grammar: {can_bridge}."
    )

    methods_run: list[dict[str, Any]] = []
    curve: list[list[int]] = []
    total_evals = 0
    first_imp_evals: list[int | None] = []
    overall_best: int | None = None
    overall_tiles: list[MaskTileSpec] | None = None

    def verify_and_record(tiles: list[MaskTileSpec]) -> int | None:
        ok, cost, _err, _det = check_dynamic_mask_cover(case, tiles)
        return cost if ok else None

    # Deduplicate work across identical branch signatures!
    def solve_by_component(allow_partial: bool, rng: random.Random | None = None, top_k: int = 1) -> list[MaskTileSpec]:
        cache: dict[tuple[tuple[int, int], ...], tuple[int, int, list[MaskTileSpec]]] = {}
        combined: list[MaskTileSpec] = []
        for d in sorted(by_doc.keys()):
            cells = by_doc[d]
            sig = _dmc_signature(cells)
            r0 = min(q for q, _ in cells)
            c0 = min(k for _, k in cells)
            if sig in cache:
                sr0, sc0, stiles = cache[sig]
                combined.extend(_dmc_shift_tiles(stiles, r0 - sr0, c0 - sc0))
            else:
                sub = _dmc_greedy_cover(case, cells, allow_partial=allow_partial, rng=rng, randomize_top_k=top_k)
                sub = _dmc_merge_polish(case, sub)
                cache[sig] = (r0, c0, sub)
                combined.extend(sub)
        return combined

    # 1. Strong baseline / greedy (full-only vs full+partial)
    t0 = time.perf_counter()
    g_best = 10**18
    g_evals = 0
    g_tiles: list[MaskTileSpec] | None = None
    for allow_p in (False, True):
        cand_tiles = solve_by_component(allow_partial=allow_p)
        c = verify_and_record(cand_tiles)
        g_evals += 1
        total_evals += 1
        if c is not None and c < g_best:
            g_best = c
            g_tiles = cand_tiles
            _record_checkpoint(curve, total_evals, g_best)
    overall_best = g_best if g_tiles is not None else None
    overall_tiles = g_tiles
    greedy_beat_ref = overall_best is not None and overall_best < reference_cost
    methods_run.append(
        _format_method(
            "greedy_baseline",
            overall_best,
            g_evals,
            time.perf_counter() - t0,
            reference_cost,
            extra={"variants": ["full_only", "full_plus_partial"], "unique_branch_templates": unique_sigs},
        )
    )

    # 2. Multi-seed local search (repack + merge polish per unique branch template)
    t0 = time.perf_counter()
    ls_best = 10**18
    ls_evals = 0
    per_seed = max(10, budget // max(1, seeds * 2))
    # Solve each unique branch template separately so multi-branch instances stay fast.
    template_docs = [sorted(ds)[0] for ds in sig_groups.values()]
    for s in range(seeds):
        rng = random.Random(3000 + s * 41)
        seed_imp: int | None = 1 if greedy_beat_ref else None
        seed_evals = 0
        seed_best_by_sig: dict[tuple[tuple[int, int], ...], tuple[int, int, int, list[MaskTileSpec]]] = {}
        for d in template_docs:
            cells = by_doc[d]
            sig = _dmc_signature(cells)
            r0 = min(q for q, _ in cells)
            c0 = min(k for _, k in cells)
            cur = _dmc_merge_polish(
                case,
                _dmc_greedy_cover(case, cells, allow_partial=True, rng=rng, randomize_top_k=(1 if s == 0 else 4)),
            )
            cur_cost = compute_tile_cost(case, cur)
            seed_evals += 1
            ls_evals += 1
            total_evals += 1
            for _ in range(max(1, per_seed // max(1, len(template_docs)))):
                cand = _dmc_repack_neighborhood(case, cur, rng, allow_partial=True, k_remove=rng.randint(2, 5))
                c_cost = compute_tile_cost(case, cand)
                seed_evals += 1
                ls_evals += 1
                total_evals += 1
                if c_cost <= cur_cost:
                    cur, cur_cost = cand, c_cost
            seed_best_by_sig[sig] = (cur_cost, r0, c0, cur)
        # Reconstruct full cover from templates.
        full_tiles: list[MaskTileSpec] = []
        for d in sorted(by_doc.keys()):
            cells = by_doc[d]
            sig = _dmc_signature(cells)
            _, sr0, sc0, stiles = seed_best_by_sig[sig]
            full_tiles.extend(_dmc_shift_tiles(stiles, min(q for q, _ in cells) - sr0, min(k for _, k in cells) - sc0))
        vc = verify_and_record(full_tiles)
        if vc is not None:
            if vc < ls_best:
                ls_best = vc
            if seed_imp is None and vc < reference_cost:
                seed_imp = seed_evals
            if overall_best is None or vc < overall_best:
                overall_best = vc
                overall_tiles = full_tiles
                _record_checkpoint(curve, total_evals, overall_best)
        first_imp_evals.append(seed_imp)
    methods_run.append(
        _format_method(
            "multi_seed_local_search",
            (ls_best if ls_best < 10**18 else None),
            ls_evals,
            time.perf_counter() - t0,
            reference_cost,
            extra={"seeds": seeds, "eval_budget": per_seed * seeds},
        )
    )

    # 3. Simulated annealing / evolutionary repack across unique branch templates
    t0 = time.perf_counter()
    sa_best = 10**18
    sa_evals = 0
    sa_budget = max(20, budget // 2)
    rng = random.Random(4040)
    sa_by_sig: dict[tuple[tuple[int, int], ...], tuple[int, int, int, list[MaskTileSpec]]] = {}
    for d in template_docs:
        cells = by_doc[d]
        sig = _dmc_signature(cells)
        r0 = min(q for q, _ in cells)
        c0 = min(k for _, k in cells)
        cur = _dmc_merge_polish(case, _dmc_greedy_cover(case, cells, allow_partial=True, rng=rng, randomize_top_k=3))
        cur_c = compute_tile_cost(case, cur)
        best_c, best_t = cur_c, cur
        steps = max(4, sa_budget // max(1, len(template_docs)))
        for step in range(steps):
            temp = max(0.05, 3.0 * (1.0 - step / max(1, steps)))
            cand = _dmc_repack_neighborhood(case, cur, rng, allow_partial=True, k_remove=rng.randint(2, 6))
            c_cost = compute_tile_cost(case, cand)
            sa_evals += 1
            total_evals += 1
            delta = c_cost - cur_c
            if delta <= 0 or rng.random() < math.exp(-delta / temp):
                cur, cur_c = cand, c_cost
            if c_cost < best_c:
                best_c, best_t = c_cost, cand
        sa_by_sig[sig] = (best_c, r0, c0, best_t)
    full_sa: list[MaskTileSpec] = []
    for d in sorted(by_doc.keys()):
        cells = by_doc[d]
        sig = _dmc_signature(cells)
        _, sr0, sc0, stiles = sa_by_sig[sig]
        full_sa.extend(_dmc_shift_tiles(stiles, min(q for q, _ in cells) - sr0, min(k for _, k in cells) - sc0))
    vc_sa = verify_and_record(full_sa)
    if vc_sa is not None:
        sa_best = vc_sa
        if overall_best is None or vc_sa < overall_best:
            overall_best = vc_sa
            overall_tiles = full_sa
            _record_checkpoint(curve, total_evals, overall_best)
    methods_run.append(
        _format_method(
            "simulated_annealing_evolutionary",
            (sa_best if sa_best < 10**18 else None),
            sa_evals,
            time.perf_counter() - t0,
            reference_cost,
            extra={"eval_budget": sa_budget},
        )
    )

    # 4. Component decomposition exact / bounded branch-and-bound check
    t0 = time.perf_counter()
    bnb_nodes_total = 0
    bnb_all_complete = True
    bnb_by_sig: dict[tuple[tuple[int, int], ...], tuple[int, int, int, list[MaskTileSpec]]] = {}
    for d in template_docs:
        cells = by_doc[d]
        sig = _dmc_signature(cells)
        r0 = min(q for q, _ in cells)
        c0 = min(k for _, k in cells)
        ub = sa_by_sig[sig][0] + 1
        bc, bt, bnodes, done = _dmc_component_bnb(case, cells, ub)
        bnb_nodes_total += bnodes
        if not done or bt is None:
            bnb_all_complete = False
            bnb_by_sig[sig] = sa_by_sig[sig]
        else:
            bnb_by_sig[sig] = (bc, r0, c0, bt)
    bnb_wall = time.perf_counter() - t0
    exact_dp_solved = False
    if bnb_all_complete:
        full_bnb: list[MaskTileSpec] = []
        for d in sorted(by_doc.keys()):
            cells = by_doc[d]
            sig = _dmc_signature(cells)
            _, sr0, sc0, stiles = bnb_by_sig[sig]
            full_bnb.extend(_dmc_shift_tiles(stiles, min(q for q, _ in cells) - sr0, min(k for _, k in cells) - sc0))
        vc_bnb = verify_and_record(full_bnb)
        exact_dp_solved = (vc_bnb is not None) and (not can_bridge)
        if vc_bnb is not None and (overall_best is None or vc_bnb < overall_best):
            overall_best = vc_bnb
            overall_tiles = full_bnb
            _record_checkpoint(curve, total_evals + bnb_nodes_total, overall_best)
        methods_run.append(
            _format_method(
                "component_decomposition_bnb",
                vc_bnb,
                bnb_nodes_total,
                bnb_wall,
                reference_cost,
                exact_certificate_note=(
                    "Completed bounded branch-and-bound per doc_id component"
                    + ("; NOTE: cross-doc partial tiles possible in unrestricted grammar." if can_bridge else ".")
                ),
                extra={"unique_branch_templates": unique_sigs, "cross_doc_partial_possible": can_bridge},
            )
        )
        total_evals += bnb_nodes_total
    else:
        methods_run.append(
            _format_method(
                "component_decomposition_bnb",
                None,
                bnb_nodes_total,
                bnb_wall,
                reference_cost,
                exact_certificate_note=(
                    f"Component decomposition capped/skipped (max_component_active={max_comp_size}, "
                    f"cap={DEFAULT_DMC_BNB_MAX_ACTIVE}, nodes={bnb_nodes_total}/{DEFAULT_DMC_BNB_MAX_NODES}); "
                    f"cross-doc partial tiles possible={can_bridge}."
                ),
                extra={"unique_branch_templates": unique_sigs, "cross_doc_partial_possible": can_bridge},
            )
        )

    # Lower bound: never claim document-isolated BnB as global LB if cross-doc bridging exists.
    lean_lb, lean_lb_kind, lean_lb_note = _read_case_lean_lb(case_data)
    floor_val, floor_note = _dmc_structural_floor(case, act)
    if lean_lb is not None:
        lb_val, lb_kind, lb_note = lean_lb, lean_lb_kind, lean_lb_note
    elif exact_dp_solved and overall_best is not None:
        lb_val, lb_kind = overall_best, "exact_dp_computational"
        lb_note = (
            "Exact document-isolated branch-and-bound completed with no cross-doc tiles possible "
            "(computational evidence != Lean-certified optimality)."
        )
    else:
        lb_val, lb_kind, lb_note = floor_val, "structural_floor", floor_note

    if curve and overall_best is not None and curve[-1][0] != total_evals:
        curve.append([total_evals, overall_best])
    found_imps = [x for x in first_imp_evals if x is not None]
    best_ttfi = min(found_imps) if found_imps else None

    tile_summary: dict[str, Any] = {}
    if overall_tiles is not None:
        tile_summary = {
            "num_tiles": len(overall_tiles),
            "num_full_tiles": sum(1 for t in overall_tiles if not t.is_partial),
            "num_partial_tiles": sum(1 for t in overall_tiles if t.is_partial),
            "verified_by_checker": True,
        }

    sat = _classify_saturation(
        contract_classification=meta.get("contract_classification"),
        reference_cost=reference_cost,
        best_cost=overall_best,
        lb_kind=lb_kind,
        lb_value=lb_val,
        effective_space_log10=log10_space,
        time_to_first_improvement=best_ttfi,
        greedy_beat_ref=greedy_beat_ref,
        exact_dp_solved=exact_dp_solved,
        budget=budget,
    )
    return {
        "race_id": race_id,
        "case_id": case_id,
        "checker_family": "DynamicMaskCover",
        "baseline_cost": baseline_cost,
        "reference_cost": reference_cost,
        "best_cost_found": overall_best,
        "best_solution_summary": tile_summary,
        "effective_search_space_estimate": _format_space_estimate(
            log10_space,
            f"Disjoint rectangular full+partial cover of {len(act)} active cells across {len(by_doc)} doc_id(s) "
            f"with {len(case.allowed_tiles)} allowed tile shapes",
        ),
        "symmetry_notes": sym_notes,
        "methods_run": methods_run,
        "known_lower_bound": {
            "value": lb_val,
            "kind": lb_kind,
            "scope": "full_contract",
            "note": lb_note,
        },
        "optimality_gap": _compute_optimality_gap(reference_cost, overall_best, lb_val, lb_kind),
        "time_to_first_improvement_evals": {
            "per_seed": first_imp_evals,
            "min_evals": best_ttfi,
        },
        "improvement_curve": _downsample_curve(curve),
        "saturation_classification": sat,
        "methodology_note": METHODOLOGY_NOTE,
    }


# ============================================================================
# Family 3: QuantizedLinear (shift-add DAG synthesis)
# ============================================================================


def _ql_case_from_dict(race_id: str, case_data: dict[str, Any]) -> QuantizedLinearCase:
    s = case_data["spec_data"]
    rows = tuple(
        tuple(sorted((int(idx), int(val)) for idx, val in row))
        for row in s["target_rows"]
    )
    return QuantizedLinearCase(
        race_id=race_id,
        case_id=str(case_data["case_id"]),
        n_in=int(s["n_in"]),
        n_out=int(s["n_out"]),
        target_rows=rows,
        max_ops=int(s["max_ops"]),
        max_depth=int(s["max_depth"]),
        max_l1_norm=int(s["max_l1_norm"]),
        max_shift=int(s.get("max_shift", 12)),
    )


def _ql_structural_floor(case: QuantizedLinearCase) -> tuple[int, str]:
    non_unit_distinct = {
        r for r in case.target_rows if not (len(r) == 1 and r[0][1] == 1)
    }
    max_supp = max((len(r) for r in case.target_rows), default=0)
    supp_lb = max(0, max_supp - 1)
    lb = max(len(non_unit_distinct), supp_lb)
    return lb, (
        f"Universal structural floor: max(distinct_non_input_rows={len(non_unit_distinct)}, "
        f"max_row_support-1={supp_lb})={lb}."
    )


def _ql_naf_terms(coeff: int, max_shift: int) -> list[tuple[int, int]]:
    """Decompose integer coeff into minimal signed power-of-two terms ``(sign, shift)``."""
    if coeff == 0:
        return []
    sign_global = -1 if coeff < 0 else 1
    x = abs(coeff)
    terms: list[tuple[int, int]] = []
    shift = 0
    while x > 0 and shift < max_shift:
        if x & 1:
            if x & 2:
                terms.append((-sign_global, shift))
                x = (x + 1) >> 1
            else:
                terms.append((sign_global, shift))
                x = (x - 1) >> 1
        else:
            x >>= 1
        shift += 1
    # Flush remainder with bounded shift chunks.
    while x > 0:
        terms.append((sign_global, min(shift, max_shift)))
        if shift <= max_shift:
            x -= 1
            if x == 0:
                break
        else:
            # Split oversize shift into repeated max_shift steps (rare).
            step = 1 << max_shift
            rem = x << (shift - max_shift)
            while rem >= step:
                terms.append((sign_global, max_shift))
                rem -= step
            if rem:
                terms.extend(_ql_naf_terms(sign_global * rem, max_shift))
            break
    return terms


def _ql_binary_terms(coeff: int, max_shift: int) -> list[tuple[int, int]]:
    if coeff == 0:
        return []
    s = -1 if coeff < 0 else 1
    x = abs(coeff)
    out: list[tuple[int, int]] = []
    sh = 0
    while x > 0:
        if x & 1:
            if sh <= max_shift:
                out.append((s, sh))
            else:
                return _ql_naf_terms(coeff, max_shift)
        x >>= 1
        sh += 1
    return out


def _ql_exact_scale_relation(
    src: tuple[tuple[int, int], ...], dst: tuple[tuple[int, int], ...], max_shift: int
) -> tuple[str, int] | None:
    """Return ``('same'|'neg'|'shl'|'neg_shl', shift)`` if ``dst = ±2^shift * src``."""
    if not src or not dst or len(src) != len(dst):
        return None
    if src == dst:
        return ("same", 0)
    if sparse_neg(src) == dst:
        return ("neg", 0)
    if src[0][0] != dst[0][0]:
        return None
    c0, d0 = src[0][1], dst[0][1]
    if abs(d0) <= abs(c0) or d0 % c0 != 0:
        return None
    q = d0 // c0
    aq = abs(q)
    if aq & (aq - 1):
        return None
    sh = aq.bit_length() - 1
    if sh > max_shift:
        return None
    if q > 0 and sparse_scale(1 << sh, src) == dst:
        return ("shl", sh)
    if q < 0 and sparse_scale(-(1 << sh), src) == dst:
        return ("neg_shl", sh)
    return None


def _ql_dce(
    n_in: int,
    ops: list[tuple[str, int, int | None]],
    out_refs: list[int],
) -> tuple[list[tuple[str, int, int | None]], list[int]]:
    """Remove unused operations and renumber DAG node indices."""
    needed: set[int] = set(out_refs)
    for idx in range(len(ops) - 1, -1, -1):
        node_id = n_in + idx
        if node_id not in needed:
            continue
        kind, a, b = ops[idx]
        needed.add(a)
        if kind in ("add", "sub") and b is not None:
            needed.add(b)
    remap: dict[int, int] = {i: i for i in range(n_in)}
    new_ops: list[tuple[str, int, int | None]] = []
    for idx, (kind, a, b) in enumerate(ops):
        node_id = n_in + idx
        if node_id not in needed:
            continue
        na = remap[a]
        nb = (remap[b] if (kind in ("add", "sub") and b is not None) else b)
        remap[node_id] = n_in + len(new_ops)
        new_ops.append((kind, na, nb))
    return new_ops, [remap[r] for r in out_refs]


def _ql_synthesize_dag(
    case: QuantizedLinearCase,
    *,
    use_naf: bool = True,
    use_row_diff: bool = True,
    use_cse: bool = True,
    rng: random.Random | None = None,
    cse_randomize_top_k: int = 1,
    row_diff_prob: float = 1.0,
) -> tuple[list[tuple[str, int, int | None]], list[int]] | None:
    """Pure-stdlib exact shift-add DAG synthesizer (factor/scale + row-diff + signed-pair CSE).

    Every emitted node checks ``max_l1_norm``, ``max_depth``, and ``max_shift``.
    """
    n_in = case.n_in
    ops: list[tuple[str, int, int | None]] = []
    vec_to_ref: dict[tuple[tuple[int, int], ...], int] = {((i, 1),): i for i in range(n_in)}
    ref_depth: list[int] = [0] * n_in
    ref_vec: list[tuple[tuple[int, int], ...]] = [((i, 1),) for i in range(n_in)]

    def emit(kind: str, a: int, b: int | None = None) -> int | None:
        if kind == "neg":
            v = sparse_neg(ref_vec[a])
            d = 1 + ref_depth[a]
        elif kind == "shl":
            assert b is not None
            if b == 0:
                return a
            if b > case.max_shift:
                return None
            v = sparse_scale(1 << b, ref_vec[a])
            d = 1 + ref_depth[a]
        elif kind == "add":
            assert b is not None
            v = sparse_add(ref_vec[a], ref_vec[b])
            d = 1 + max(ref_depth[a], ref_depth[b])
        elif kind == "sub":
            assert b is not None
            v = sparse_sub(ref_vec[a], ref_vec[b])
            d = 1 + max(ref_depth[a], ref_depth[b])
        else:
            return None
        if v in vec_to_ref:
            existing = vec_to_ref[v]
            if ref_depth[existing] <= d:
                return existing
        if d > case.max_depth or l1_norm(v) > case.max_l1_norm:
            return None
        if len(ops) >= case.max_ops:
            return None
        ref = n_in + len(ops)
        ops.append((kind, a, b))
        ref_vec.append(v)
        ref_depth.append(d)
        if v not in vec_to_ref:
            vec_to_ref[v] = ref
        return ref

    def ensure_scaled(src_ref: int, shift: int) -> int | None:
        if shift == 0:
            return src_ref
        return emit("shl", src_ref, shift)

    # Canonicalize target rows: detect exact ±2^k scalar multiples between target rows.
    unique_rows: list[tuple[tuple[int, int], ...]] = []
    seen_u: set[tuple[tuple[int, int], ...]] = set()
    for r in case.target_rows:
        if r not in seen_u:
            seen_u.add(r)
            unique_rows.append(r)

    # Map each unique row to a base row if it's an exact ±2^k multiple of a smaller row.
    row_base: dict[tuple[tuple[int, int], ...], tuple[tuple[tuple[int, int], ...], str, int]] = {}
    base_rows: list[tuple[tuple[int, int], ...]] = []
    for r in sorted(unique_rows, key=lambda v: (l1_norm(v), len(v), v)):
        if not r or r in vec_to_ref:
            continue
        found = None
        for b in base_rows:
            rel = _ql_exact_scale_relation(b, r, case.max_shift)
            if rel is not None:
                found = (b, rel[0], rel[1])
                break
        if found is not None:
            row_base[r] = found
        else:
            base_rows.append(r)

    # Build a vector->expression map over signed terms: dict[(vec_ref, shift), coeff_sign]
    # Actually represent each residual row as a list of signed basis refs:
    # (sign, input_idx, shift) where we share shifted inputs `(input_idx, shift)`.
    def decompose_row(v: tuple[tuple[int, int], ...]) -> Counter[tuple[int, int]]:
        """Return signed multiplicity map ``(input_idx, shift) -> ±1`` (multi-count allowed)."""
        c: Counter[tuple[int, int]] = Counter()
        for idx, coeff in v:
            terms = _ql_naf_terms(coeff, case.max_shift) if use_naf else _ql_binary_terms(coeff, case.max_shift)
            for s, sh in terms:
                c[(idx, sh)] += s
                if c[(idx, sh)] == 0:
                    del c[(idx, sh)]
        return c

    # Optionally build a greedy row-diff tree over base_rows to reduce residual terms!
    # An expression for base row i is either ("direct", terms_dict) or ("diff", parent_row, sign, shift, diff_terms_dict).
    row_plans: dict[tuple[tuple[int, int], ...], tuple[Any, ...]] = {}
    row_terms: dict[tuple[tuple[int, int], ...], list[tuple[int, int, int]]] = {}

    def counter_to_list(c: Counter[tuple[int, int]]) -> list[tuple[int, int, int]]:
        # Returns list of (sign, input_idx, shift)
        out: list[tuple[int, int, int]] = []
        for (idx, sh), cnt in sorted(c.items()):
            s = 1 if cnt > 0 else -1
            for _ in range(abs(cnt)):
                out.append((s, idx, sh))
        return out

    order_rows = list(base_rows)
    if rng is not None:
        # Mildly perturb processing order for multi-seed diversity.
        order_rows = sorted(base_rows, key=lambda v: (len(v) + rng.uniform(-0.8, 0.8), l1_norm(v)))

    built_order: list[tuple[tuple[int, int], ...]] = []
    for r in order_rows:
        direct_c = decompose_row(r)
        direct_cost = sum(abs(x) for x in direct_c.values())
        best_cost = direct_cost
        best_plan: tuple[Any, ...] = ("direct",)
        best_terms = direct_c
        if use_row_diff and built_order and (rng is None or rng.random() < row_diff_prob):
            for prev in built_order:
                for p_sign in (1, -1):
                    for p_sh in (0, 1):
                        scaled = sparse_scale(p_sign * (1 << p_sh), prev)
                        diff = sparse_sub(r, scaled)
                        if l1_norm(diff) >= l1_norm(r):
                            continue
                        dc = decompose_row(diff)
                        extra = 1 + (1 if p_sh else 0) + (1 if p_sign < 0 else 0)
                        d_cost = sum(abs(x) for x in dc.values()) + extra
                        if d_cost < best_cost:
                            best_cost = d_cost
                            best_plan = ("diff", prev, p_sign, p_sh)
                            best_terms = dc
        row_plans[r] = best_plan
        row_terms[r] = counter_to_list(best_terms)
        built_order.append(r)

    # Convert every (sign, input_idx, shift) into a canonical positive-atom list of (sign, atom_id).
    # Note: atoms initially are `(input_idx, shift)` for every shift used.
    # Also share shifts across all rows!
    atom_vec: list[tuple[tuple[int, int], ...]] = []
    atom_ref: dict[int, int] = {}
    atom_key_to_id: dict[tuple[int, int], int] = {}

    def get_shift_atom(input_idx: int, shift: int) -> int:
        key = (input_idx, shift)
        if key in atom_key_to_id:
            return atom_key_to_id[key]
        aid = len(atom_vec)
        atom_key_to_id[key] = aid
        atom_vec.append(((input_idx, 1 << shift),))
        return aid

    # Express each row's residual as list of (sign, atom_id).
    exprs: list[list[tuple[int, int]]] = []
    expr_target_row: list[tuple[tuple[int, int], ...]] = []
    for r in order_rows:
        tlist = row_terms[r]
        exprs.append([(s, get_shift_atom(idx, sh)) for s, idx, sh in tlist])
        expr_target_row.append(r)

    # Signed-pair CSE: repeatedly extract the most frequent canonical pair
    # ``(a, b, rel)`` representing ``a + b`` or ``a - b`` (with ``a <= b``).
    if use_cse:
        banned_pairs: set[tuple[int, int, int]] = set()
        while True:
            pair_counts: Counter[tuple[int, int, int]] = Counter()
            for ex in exprs:
                m = len(ex)
                if m < 2:
                    continue
                seen_in_ex: set[tuple[int, int, int]] = set()
                for i in range(m):
                    si, ai = ex[i]
                    for j in range(i + 1, m):
                        sj, aj = ex[j]
                        if ai == aj and si != sj:
                            continue
                        if ai <= aj:
                            s1, a1, s2, a2 = si, ai, sj, aj
                        else:
                            s1, a1, s2, a2 = sj, aj, si, ai
                        # Canonicalize leading sign to +1: rel = s1 * s2 in {+1, -1}
                        key = (a1, a2, 1 if s1 == s2 else -1)
                        if key not in seen_in_ex and key not in banned_pairs:
                            seen_in_ex.add(key)
                            pair_counts[key] += 1
            best_items = [(cnt, key) for key, cnt in pair_counts.items() if cnt >= 2]
            if not best_items:
                break
            best_items.sort(key=lambda x: (-x[0], x[1]))
            if cse_randomize_top_k > 1 and rng is not None:
                pick = rng.randrange(min(cse_randomize_top_k, len(best_items)))
                _, (a1, a2, rel) = best_items[pick]
            else:
                _, (a1, a2, rel) = best_items[0]
            # Check L1 ceiling before committing CSE atom.
            new_v = sparse_add(atom_vec[a1], atom_vec[a2]) if rel == 1 else sparse_sub(atom_vec[a1], atom_vec[a2])
            if not new_v or l1_norm(new_v) > case.max_l1_norm:
                banned_pairs.add((a1, a2, rel))
                continue
            new_aid = len(atom_vec)
            atom_vec.append(new_v)
            # Store creation rule on a side list.
            # Replace occurrences greedily in every expression.
            new_exprs: list[list[tuple[int, int]]] = []
            for ex in exprs:
                used = [False] * len(ex)
                out_ex: list[tuple[int, int]] = []
                for i in range(len(ex)):
                    if used[i]:
                        continue
                    si, ai = ex[i]
                    matched = False
                    for j in range(i + 1, len(ex)):
                        if used[j]:
                            continue
                        sj, aj = ex[j]
                        if ai == a1 and aj == a2 and (1 if si == sj else -1) == rel:
                            used[i] = used[j] = True
                            out_ex.append((si, new_aid))
                            matched = True
                            break
                        if ai == a2 and aj == a1 and (1 if si == sj else -1) == rel:
                            used[i] = used[j] = True
                            out_ex.append((sj, new_aid))
                            matched = True
                            break
                    if not matched:
                        out_ex.append((si, ai))
                new_exprs.append(out_ex)
            exprs = new_exprs
            if len(atom_vec) > case.max_ops + n_in * 6:
                break

    # Emit shift atoms lazily (in increasing shift order so shl(x, s) is emitted once).
    atom_rule: dict[int, tuple[int, int, int]] = {}
    # Reconstruct rules for CSE atoms using vector matching? Easier: record creation rule directly!
    # Wait: re-run lightweight rule capture via vector lookup inside `atom_vec`.
    # Base shift atoms are indexed in `atom_key_to_id`.
    base_atom_ids: dict[int, tuple[int, int]] = {aid: k for k, aid in atom_key_to_id.items()}

    def ensure_atom(aid: int) -> int | None:
        if aid in atom_ref:
            return atom_ref[aid]
        v = atom_vec[aid]
        if v in vec_to_ref:
            atom_ref[aid] = vec_to_ref[v]
            return atom_ref[aid]
        if aid in base_atom_ids:
            inp, sh = base_atom_ids[aid]
            ref = ensure_scaled(inp, sh)
            if ref is None:
                return None
            atom_ref[aid] = ref
            return ref
        # Find cheapest way to form v from already-known atoms/nodes via ±2^k relation or binary sum.
        for prev_aid in range(aid - 1, -1, -1):
            if prev_aid not in atom_ref:
                continue
            rel = _ql_exact_scale_relation(atom_vec[prev_aid], v, case.max_shift)
            if rel is not None:
                kind, sh = rel
                pref = atom_ref[prev_aid]
                if kind == "same":
                    ref = pref
                elif kind == "neg":
                    ref = emit("neg", pref)
                elif kind == "shl":
                    ref = emit("shl", pref, sh)
                else:
                    tmp = emit("shl", pref, sh)
                    ref = emit("neg", tmp) if tmp is not None else None
                if ref is not None:
                    atom_ref[aid] = ref
                    return ref
        # Exact binary split over earlier atoms.
        for i in range(aid):
            vi = atom_vec[i]
            rem_add = sparse_sub(v, vi)
            if rem_add in vec_to_ref:
                ri = ensure_atom(i)
                if ri is None:
                    return None
                ref = emit("add", ri, vec_to_ref[rem_add])
                if ref is not None:
                    atom_ref[aid] = ref
                    return ref
            rem_sub = sparse_add(v, vi)
            if rem_sub in vec_to_ref:
                ri = ensure_atom(i)
                if ri is None:
                    return None
                ref = emit("sub", vec_to_ref[rem_sub], ri)
                if ref is not None:
                    atom_ref[aid] = ref
                    return ref
        # Fallback: direct pairwise match over all earlier atom_vec entries.
        earlier_map: dict[tuple[tuple[int, int], ...], int] = {atom_vec[i]: i for i in range(aid)}
        for i in range(aid):
            vi = atom_vec[i]
            for sign_j in (1, -1):
                need = sparse_sub(v, vi) if sign_j == 1 else sparse_sub(vi, v)
                j = earlier_map.get(need)
                if j is not None:
                    ri = ensure_atom(i)
                    rj = ensure_atom(j)
                    if ri is None or rj is None:
                        return None
                    ref = emit("add", ri, rj) if sign_j == 1 else emit("sub", ri, rj)
                    if ref is not None:
                        atom_ref[aid] = ref
                        return ref
        return None

    # Emit each base row expression.
    def reduce_expr(ex: list[tuple[int, int]]) -> int | None:
        if not ex:
            return emit("sub", 0, 0)
        # Ensure all referenced atoms exist first.
        pos: list[int] = []
        neg: list[int] = []
        for s, aid in ex:
            # Check if atom can be obtained directly via 2^k shift from existing ref.
            r_id = ensure_atom(aid)
            if r_id is None:
                return None
            if s > 0:
                pos.append(r_id)
            else:
                neg.append(r_id)
        # Balanced pairwise tree to keep circuit depth small!
        def fold_add(items: list[int]) -> int | None:
            if not items:
                return None
            cur = list(items)
            while len(cur) > 1:
                nxt: list[int] = []
                for k in range(0, len(cur), 2):
                    if k + 1 < len(cur):
                        res = emit("add", cur[k], cur[k + 1])
                        if res is None:
                            return None
                        nxt.append(res)
                    else:
                        nxt.append(cur[k])
                cur = nxt
            return cur[0]

        p_ref = fold_add(pos)
        n_ref = fold_add(neg)
        if p_ref is not None and n_ref is not None:
            return emit("sub", p_ref, n_ref)
        if p_ref is not None:
            return p_ref
        assert n_ref is not None
        return emit("neg", n_ref)

    built_row_ref: dict[tuple[tuple[int, int], ...], int] = {}
    for r, ex in zip(expr_target_row, exprs):
        plan = row_plans[r]
        if r in vec_to_ref:
            built_row_ref[r] = vec_to_ref[r]
            continue
        if plan[0] == "direct":
            ref = reduce_expr(ex)
        else:
            _, prev_r, p_sign, p_sh = plan
            prev_ref = built_row_ref.get(prev_r)
            if prev_ref is None:
                return None
            base_scaled = ensure_scaled(prev_ref, p_sh)
            if base_scaled is None:
                return None
            if not ex:
                ref = base_scaled if p_sign > 0 else emit("neg", base_scaled)
            else:
                diff_ref = reduce_expr(ex)
                if diff_ref is None:
                    return None
                if p_sign > 0:
                    ref = emit("add", base_scaled, diff_ref)
                else:
                    ref = emit("sub", diff_ref, base_scaled)
        if ref is None:
            return None
        built_row_ref[r] = ref

    # Emit exact ±2^k scaled target rows.
    for r in sorted(row_base.keys(), key=lambda v: l1_norm(v)):
        b, kind, sh = row_base[r]
        bref = built_row_ref.get(b)
        if bref is None:
            return None
        if kind == "same":
            ref = bref
        elif kind == "neg":
            ref = emit("neg", bref)
        elif kind == "shl":
            ref = emit("shl", bref, sh)
        else:
            tmp = emit("shl", bref, sh)
            ref = emit("neg", tmp) if tmp is not None else None
        if ref is None:
            return None
        built_row_ref[r] = ref

    # Assemble final out_refs (handling zero rows and direct input rows).
    out_refs: list[int] = []
    for r in case.target_rows:
        if not r:
            z = vec_to_ref.get(())
            if z is None:
                z = emit("sub", 0, 0)
            if z is None:
                return None
            out_refs.append(z)
        elif r in vec_to_ref:
            out_refs.append(vec_to_ref[r])
        elif r in built_row_ref:
            out_refs.append(built_row_ref[r])
        else:
            return None

    ops_clean, out_clean = _ql_dce(n_in, ops, out_refs)
    return ops_clean, out_clean


def audit_quantized_linear_case(
    race_id: str,
    case_data: dict[str, Any],
    meta: dict[str, Any],
    *,
    seeds: int,
    budget: int,
) -> dict[str, Any]:
    case = _ql_case_from_dict(race_id, case_data)
    case_id = case.case_id
    baseline_cost = int(case_data["baseline_cost"])
    reference_cost = int(case_data["reference_cost"])
    nnz = sum(len(r) for r in case.target_rows)
    distinct_rows = len(set(case.target_rows))
    # Approximate DAG synthesis space log10 (super-exponential in max_ops).
    log10_space = min(200.0, case.n_out * math.log10(max(2, case.n_in)) * 1.5 + nnz * 0.6)
    sym_notes = (
        f"QuantizedLinear {case.n_in}->{case.n_out} matrix with nnz={nnz}, "
        f"{distinct_rows} distinct target row(s), max_shift={case.max_shift}, "
        f"max_depth={case.max_depth}, max_l1_norm={case.max_l1_norm}. "
        "Shift-by-2^k and sign relations allow factoring correlated rows and shared subexpressions."
    )

    methods_run: list[dict[str, Any]] = []
    curve: list[list[int]] = []
    total_evals = 0
    first_imp_evals: list[int | None] = []
    overall_best: int | None = None

    def try_verify(res: tuple[list[tuple[str, int, int | None]], list[int]] | None) -> int | None:
        if res is None:
            return None
        ops, out_refs = res
        ok, cost, _depth, _err, _nodes, _det = simulate_quant_linear_dag(case, ops, out_refs)
        return cost if ok else None

    # 1. Strong baseline / greedy (binary CSE, NAF CSE, row-diff + NAF + CSE)
    t0 = time.perf_counter()
    g_best = 10**18
    g_evals = 0
    configs = [
        (False, False, True),
        (True, False, True),
        (True, True, True),
        (False, True, True),
    ]
    for use_naf, use_rd, use_cse in configs:
        c = try_verify(_ql_synthesize_dag(case, use_naf=use_naf, use_row_diff=use_rd, use_cse=use_cse))
        g_evals += 1
        total_evals += 1
        if c is not None and c < g_best:
            g_best = c
        if c is not None and (overall_best is None or c < overall_best):
            overall_best = c
            _record_checkpoint(curve, total_evals, overall_best)
    greedy_beat_ref = overall_best is not None and overall_best < reference_cost
    methods_run.append(
        _format_method(
            "greedy_baseline",
            (g_best if g_best < 10**18 else None),
            g_evals,
            time.perf_counter() - t0,
            reference_cost,
            extra={"variants": ["binary_cse", "naf_cse", "naf_rowdiff_cse", "binary_rowdiff_cse"]},
        )
    )

    # 2. Multi-seed local search (randomized row ordering, NAF/binary mix, top-k CSE)
    t0 = time.perf_counter()
    ls_best = 10**18
    ls_evals = 0
    per_seed = max(8, min(40, budget // max(1, seeds * 4)))
    for s in range(seeds):
        rng = random.Random(5000 + s * 53)
        seed_imp: int | None = 1 if greedy_beat_ref else None
        seed_evals = 0
        for _ in range(per_seed):
            c = try_verify(
                _ql_synthesize_dag(
                    case,
                    use_naf=rng.choice([True, False]),
                    use_row_diff=True,
                    use_cse=True,
                    rng=rng,
                    cse_randomize_top_k=rng.randint(1, 5),
                    row_diff_prob=rng.choice([0.5, 0.8, 1.0]),
                )
            )
            seed_evals += 1
            ls_evals += 1
            total_evals += 1
            if c is not None:
                if c < ls_best:
                    ls_best = c
                if seed_imp is None and c < reference_cost:
                    seed_imp = seed_evals
                if overall_best is None or c < overall_best:
                    overall_best = c
                    _record_checkpoint(curve, total_evals, overall_best)
        first_imp_evals.append(seed_imp)
    methods_run.append(
        _format_method(
            "multi_seed_local_search",
            (ls_best if ls_best < 10**18 else None),
            ls_evals,
            time.perf_counter() - t0,
            reference_cost,
            extra={"seeds": seeds, "eval_budget": per_seed * seeds},
        )
    )

    # 3. Simulated annealing / evolutionary parameter tuning over synthesis hyper-decisions
    t0 = time.perf_counter()
    sa_best = 10**18
    sa_evals = 0
    sa_iters = max(12, min(60, budget // 8))
    rng = random.Random(6060)
    cur_cfg = {"use_naf": True, "use_rd": True, "top_k": 2, "rd_prob": 1.0}
    cur_cost = try_verify(
        _ql_synthesize_dag(
            case,
            use_naf=cur_cfg["use_naf"],
            use_row_diff=cur_cfg["use_rd"],
            use_cse=True,
            rng=rng,
            cse_randomize_top_k=cur_cfg["top_k"],
            row_diff_prob=cur_cfg["rd_prob"],
        )
    ) or 10**9
    sa_evals += 1
    total_evals += 1
    if cur_cost < sa_best:
        sa_best = cur_cost
    for step in range(sa_iters):
        cand_cfg = dict(cur_cfg)
        knob = rng.randrange(4)
        if knob == 0:
            cand_cfg["use_naf"] = not cand_cfg["use_naf"]
        elif knob == 1:
            cand_cfg["use_rd"] = rng.random() < 0.85
        elif knob == 2:
            cand_cfg["top_k"] = rng.randint(1, 6)
        else:
            cand_cfg["rd_prob"] = rng.choice([0.3, 0.6, 0.85, 1.0])
        c = try_verify(
            _ql_synthesize_dag(
                case,
                use_naf=cand_cfg["use_naf"],
                use_row_diff=cand_cfg["use_rd"],
                use_cse=True,
                rng=rng,
                cse_randomize_top_k=cand_cfg["top_k"],
                row_diff_prob=cand_cfg["rd_prob"],
            )
        )
        sa_evals += 1
        total_evals += 1
        if c is None:
            continue
        temp = max(0.1, 4.0 * (1.0 - step / max(1, sa_iters)))
        delta = c - cur_cost
        if delta <= 0 or rng.random() < math.exp(-delta / temp):
            cur_cfg, cur_cost = cand_cfg, c
        if c < sa_best:
            sa_best = c
        if overall_best is None or c < overall_best:
            overall_best = c
            _record_checkpoint(curve, total_evals, overall_best)
    methods_run.append(
        _format_method(
            "simulated_annealing_evolutionary",
            (sa_best if sa_best < 10**18 else None),
            sa_evals,
            time.perf_counter() - t0,
            reference_cost,
            extra={"eval_budget": sa_iters},
        )
    )

    # 4. Exact DP / enumeration check (intractable for shift-add DAG synthesis)
    methods_run.append(
        _format_method(
            "exact_dag_enumeration",
            None,
            0,
            0.0,
            reference_cost,
            exact_certificate_note=(
                f"Skipped: exact shift-add DAG synthesis over {case.n_in}->{case.n_out} "
                f"(nnz={nnz}, max_ops={case.max_ops}) exceeds bounded exact enumeration caps."
            ),
        )
    )

    lean_lb, lean_lb_kind, lean_lb_note = _read_case_lean_lb(case_data)
    floor_val, floor_note = _ql_structural_floor(case)
    if lean_lb is not None:
        lb_val, lb_kind, lb_note = lean_lb, lean_lb_kind, lean_lb_note
    else:
        lb_val, lb_kind, lb_note = floor_val, "structural_floor", floor_note

    if curve and overall_best is not None and curve[-1][0] != total_evals:
        curve.append([total_evals, overall_best])
    found_imps = [x for x in first_imp_evals if x is not None]
    best_ttfi = min(found_imps) if found_imps else None

    sat = _classify_saturation(
        contract_classification=meta.get("contract_classification"),
        reference_cost=reference_cost,
        best_cost=overall_best,
        lb_kind=lb_kind,
        lb_value=lb_val,
        effective_space_log10=log10_space,
        time_to_first_improvement=best_ttfi,
        greedy_beat_ref=greedy_beat_ref,
        exact_dp_solved=False,
        budget=budget,
    )
    return {
        "race_id": race_id,
        "case_id": case_id,
        "checker_family": "QuantizedLinear",
        "baseline_cost": baseline_cost,
        "reference_cost": reference_cost,
        "best_cost_found": overall_best,
        "effective_search_space_estimate": _format_space_estimate(
            log10_space,
            f"Shift-add DAG synthesis ({case.n_in}x{case.n_out}, nnz={nnz}, ops<= {case.max_ops})",
        ),
        "symmetry_notes": sym_notes,
        "methods_run": methods_run,
        "known_lower_bound": {
            "value": lb_val,
            "kind": lb_kind,
            "scope": "full_contract",
            "note": lb_note,
        },
        "optimality_gap": _compute_optimality_gap(reference_cost, overall_best, lb_val, lb_kind),
        "time_to_first_improvement_evals": {
            "per_seed": first_imp_evals,
            "min_evals": best_ttfi,
        },
        "improvement_curve": _downsample_curve(curve),
        "saturation_classification": sat,
        "methodology_note": METHODOLOGY_NOTE,
    }


# ============================================================================
# Generic fallback & top-level entry points
# ============================================================================


def _audit_generic_case(
    race_id: str,
    checker_family: str,
    case_data: dict[str, Any],
    meta: dict[str, Any],
) -> dict[str, Any]:
    lean_lb, lean_lb_kind, lean_lb_note = _read_case_lean_lb(case_data)
    reference_cost = int(case_data["reference_cost"])
    sat = (
        "trivial_educational"
        if meta.get("contract_classification") == "tutorial"
        else "unknown"
    )
    return {
        "race_id": race_id,
        "case_id": str(case_data["case_id"]),
        "checker_family": checker_family,
        "baseline_cost": int(case_data["baseline_cost"]),
        "reference_cost": reference_cost,
        "best_cost_found": None,
        "effective_search_space_estimate": {
            "approx_size": None,
            "log10_size": None,
            "description": f"No dedicated search-space estimator implemented for {checker_family}.",
        },
        "symmetry_notes": f"No family-specific symmetry analyzer for {checker_family}.",
        "methods_run": [
            _format_method(
                "unsupported_family",
                None,
                0,
                0.0,
                reference_cost,
                exact_certificate_note=f"No solver wired for checker_family={checker_family!r}.",
            )
        ],
        "known_lower_bound": {
            "value": lean_lb,
            "kind": lean_lb_kind,
            "scope": "full_contract" if lean_lb is not None else "unknown",
            "note": lean_lb_note or f"No lower-bound analyzer wired for {checker_family}.",
        },
        "optimality_gap": _compute_optimality_gap(reference_cost, None, lean_lb, lean_lb_kind),
        "time_to_first_improvement_evals": {"per_seed": [], "min_evals": None},
        "improvement_curve": [],
        "saturation_classification": sat,
        "methodology_note": METHODOLOGY_NOTE,
    }


def audit_case(
    race_id: str,
    checker_family: str,
    case_data: dict[str, Any],
    meta: dict[str, Any],
    *,
    seeds: int = 3,
    budget: int = 500,
) -> dict[str, Any]:
    """Audit a single challenge case according to its ``checker_family``."""
    if checker_family == "GraphElimination":
        return audit_graph_elimination_case(race_id, case_data, meta, seeds=seeds, budget=budget)
    if checker_family == "DynamicMaskCover":
        return audit_dynamic_mask_cover_case(race_id, case_data, meta, seeds=seeds, budget=budget)
    if checker_family == "QuantizedLinear":
        return audit_quantized_linear_case(race_id, case_data, meta, seeds=seeds, budget=budget)
    return _audit_generic_case(race_id, checker_family, case_data, meta)


def audit_race(
    race_id: str,
    *,
    seeds: int = 3,
    budget: int = 500,
    challenges_dir: Path = CHALLENGES_DIR,
) -> dict[str, Any]:
    """Run the Scientific Difficulty Audit over all cases in ``race_id``."""
    t0 = time.perf_counter()
    cases_doc, meta = load_race_package(race_id, challenges_dir=challenges_dir)
    checker_family = str(cases_doc.get("checker_family") or "unknown")
    case_reports = [
        audit_case(race_id, checker_family, c, meta, seeds=seeds, budget=budget)
        for c in cases_doc.get("cases", [])
    ]
    sat_counts = Counter(r["saturation_classification"] for r in case_reports)
    improved_cases = sum(
        1
        for r in case_reports
        if r["best_cost_found"] is not None and r["best_cost_found"] < r["reference_cost"]
    )
    return {
        "schema_version": SCHEMA_VERSION,
        "race_id": race_id,
        "checker_family": checker_family,
        "contract_classification": meta.get("contract_classification"),
        "seeds": seeds,
        "budget": budget,
        "optional_solvers_available": _detect_optional_solvers(),
        "wall_seconds": round(time.perf_counter() - t0, 6),
        "summary": {
            "total_cases": len(case_reports),
            "cases_improved_over_reference": improved_cases,
            "saturation_counts": dict(sorted(sat_counts.items())),
        },
        "cases": case_reports,
        "methodology_note": METHODOLOGY_NOTE,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Pure-stdlib Scientific Difficulty Audit for Race to Zero challenges."
    )
    parser.add_argument("--race", required=True, help="Race ID, e.g. ML111, ML105, ML108")
    parser.add_argument("--seeds", type=int, default=3, help="Number of local-search seeds (default: 3)")
    parser.add_argument("--budget", type=int, default=500, help="Evaluation budget per phase (default: 500)")
    parser.add_argument("--out", type=Path, default=None, help="Optional path to write JSON report")
    args = parser.parse_args(argv)

    if args.seeds < 1 or args.budget < 1:
        parser.error("--seeds and --budget must be >= 1")

    report = audit_race(args.race, seeds=args.seeds, budget=args.budget)
    text = json.dumps(report, indent=2) + "\n"
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
