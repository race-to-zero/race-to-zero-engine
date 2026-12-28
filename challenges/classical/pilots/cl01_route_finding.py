# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""CL-01 draft pilot: exact shortest route (or infeasibility cut witness).

Work metric: graph and heuristic data reads including preprocessing reads.
Accepts any equal-cost optimal route (does not mandate a unique path) and
verifies optimality via feasible LP dual potential `pot[v] - pot[u] <= w(u, v)`
with `pot[s] = 0` and `path_cost == pot[t]`.
"""

from __future__ import annotations

import heapq
from typing import Any, Mapping, Sequence

from .common import emit_pilot_receipt

MAX_NODES = 1024
MAX_EDGES = 16_384
MAX_WEIGHT = 10**9
WORK_METRIC = "graph_and_heuristic_data_reads_incl_preprocessing"


def _validate_graph(graph: Mapping[str, Any]) -> tuple[int, list[tuple[int, int, int]], int, int]:
    n = graph.get("num_nodes")
    edges_raw = graph.get("edges")
    s = graph.get("source")
    t = graph.get("target")
    if isinstance(n, bool) or not isinstance(n, int) or not (1 <= n <= MAX_NODES):
        raise ValueError(f"num_nodes must be an integer in [1, {MAX_NODES}].")
    if not isinstance(edges_raw, (list, tuple)) or len(edges_raw) > MAX_EDGES:
        raise ValueError(f"edges must be a list of length <= {MAX_EDGES}.")
    if isinstance(s, bool) or not isinstance(s, int) or not (0 <= s < n):
        raise ValueError("source out of bounds.")
    if isinstance(t, bool) or not isinstance(t, int) or not (0 <= t < n):
        raise ValueError("target out of bounds.")
    edges: list[tuple[int, int, int]] = []
    for idx, e in enumerate(edges_raw):
        u, v, w = e
        if any(isinstance(x, bool) or not isinstance(x, int) for x in (u, v, w)):
            raise ValueError(f"edge[{idx}] entries must be integers.")
        if not (0 <= u < n and 0 <= v < n and 0 <= w <= MAX_WEIGHT):
            raise ValueError(f"edge[{idx}] out of bounds: {e!r}.")
        edges.append((u, v, w))
    return n, edges, s, t


def solve_cl01_dijkstra(graph: Mapping[str, Any]) -> dict[str, Any]:
    """Baseline exact Dijkstra solver counting preprocessing + graph reads."""
    n, edges, s, t = _validate_graph(graph)
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    preprocessing_reads = 0
    for u, v, w in edges:
        adj[u].append((v, w))
        preprocessing_reads += 1

    dist: list[int | None] = [None] * n
    parent: list[int | None] = [None] * n
    dist[s] = 0
    pq: list[tuple[int, int]] = [(0, s)]
    graph_reads = 0
    settled: set[int] = set()

    while pq:
        d, u = heapq.heappop(pq)
        if u in settled:
            continue
        settled.add(u)
        for v, w in adj[u]:
            graph_reads += 1
            nd = d + w
            if dist[v] is None or nd < dist[v]:
                dist[v] = nd
                parent[v] = u
                heapq.heappush(pq, (nd, v))

    total_cost = preprocessing_reads + graph_reads
    if dist[t] is None:
        return {
            "method": "dijkstra",
            "reachable": False,
            "cut_set": sorted(settled),
            "preprocessing_cost": preprocessing_reads,
            "derived_cost": total_cost,
        }

    path: list[int] = []
    cur: int | None = t
    while cur is not None:
        path.append(cur)
        cur = parent[cur]
    path.reverse()
    return {
        "method": "dijkstra",
        "reachable": True,
        "path": path,
        "path_cost": dist[t],
        "potential": dist,
        "preprocessing_cost": preprocessing_reads,
        "derived_cost": total_cost,
    }


def solve_cl01_astar(
    graph: Mapping[str, Any],
    heuristic: Sequence[int] | None = None,
) -> dict[str, Any]:
    """A* solver with consistent integer heuristic and counted preprocessing reads."""
    n, edges, s, t = _validate_graph(graph)
    h = list(heuristic) if heuristic is not None else [int(x) for x in graph.get("heuristic", [0] * n)]
    if len(h) != n or any(isinstance(x, bool) or not isinstance(x, int) or x < 0 for x in h):
        raise ValueError("heuristic must be n non-negative integers.")
    if h[t] != 0:
        raise ValueError("heuristic[target] must equal 0.")

    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    preprocessing_reads = 0
    for u, v, w in edges:
        adj[u].append((v, w))
        preprocessing_reads += 1
        # Count consistency check honestly in preprocessing!
        if h[u] - h[v] > w:
            raise ValueError(f"Heuristic inconsistent on edge ({u}, {v}, {w}): h[{u}]={h[u]}, h[{v}]={h[v]}.")
        preprocessing_reads += 2

    g: list[int | None] = [None] * n
    parent: list[int | None] = [None] * n
    g[s] = 0
    pq: list[tuple[int, int, int]] = [(h[s], 0, s)]
    graph_reads = 1  # read h[s]
    settled: set[int] = set()

    while pq:
        f_val, d, u = heapq.heappop(pq)
        if u in settled:
            continue
        settled.add(u)
        if u == t:
            break
        for v, w in adj[u]:
            graph_reads += 2  # edge + h[v]
            nd = d + w
            if g[v] is None or nd < g[v]:
                g[v] = nd
                parent[v] = u
                heapq.heappush(pq, (nd + h[v], nd, v))

    total_cost = preprocessing_reads + graph_reads
    if g[t] is None:
        return {
            "method": "astar",
            "reachable": False,
            "cut_set": sorted(settled),
            "preprocessing_cost": preprocessing_reads,
            "derived_cost": total_cost,
        }

    f_stop = g[t]
    # Exact LP dual potential derived directly from consistent A* settlement:
    # settled nodes keep g[u]; unsettled nodes receive f_stop - h[v].
    potential: list[int] = [
        (g[v] if (v in settled and g[v] is not None) else (f_stop - h[v]))
        for v in range(n)
    ]
    path: list[int] = []
    cur: int | None = t
    while cur is not None:
        path.append(cur)
        cur = parent[cur]
    path.reverse()
    return {
        "method": "astar",
        "reachable": True,
        "path": path,
        "path_cost": f_stop,
        "potential": potential,
        "preprocessing_cost": preprocessing_reads,
        "derived_cost": total_cost,
    }


def verify_cl01_result(
    graph: Mapping[str, Any],
    candidate: Mapping[str, Any],
) -> tuple[bool, list[str]]:
    """Verify shortest-path optimality via LP dual potential or unreachable cut set."""
    errors: list[str] = []
    try:
        n, edges, s, t = _validate_graph(graph)
    except ValueError as exc:
        return False, [str(exc)]

    reachable = candidate.get("reachable")
    if not isinstance(reachable, bool):
        return False, ["candidate.reachable must be a boolean."]

    if not reachable:
        cut_raw = candidate.get("cut_set")
        if not isinstance(cut_raw, (list, tuple)):
            return False, ["Unreachable witness requires cut_set list."]
        if len(cut_raw) != len(set(cut_raw)):
            errors.append("cut_set contains duplicate node IDs.")
        cut: set[int] = set()
        for node in cut_raw:
            if isinstance(node, bool) or not isinstance(node, int) or not (0 <= node < n):
                errors.append(f"Invalid node in cut_set: {node!r}.")
            else:
                cut.add(node)
        if s not in cut:
            errors.append("Invalid cut_set: source must be inside cut_set.")
        if t in cut:
            errors.append("Invalid cut_set: target must not be inside cut_set.")
        for u, v, _ in edges:
            if u in cut and v not in cut:
                errors.append(f"Invalid cut_set: outgoing edge ({u} -> {v}) crosses cut.")
        return len(errors) == 0, errors

    path = candidate.get("path")
    claimed_cost = candidate.get("path_cost")
    pot = candidate.get("potential")
    if not isinstance(path, (list, tuple)) or not path:
        return False, ["Reachable witness requires non-empty path."]
    if path[0] != s or path[-1] != t:
        errors.append(f"Path must start at source={s} and end at target={t}.")
    if isinstance(claimed_cost, bool) or not isinstance(claimed_cost, int) or claimed_cost < 0:
        return False, ["path_cost must be a non-negative integer."]
    if not isinstance(pot, (list, tuple)) or len(pot) != n:
        return False, ["Optimality requires potential list of length num_nodes."]

    # Build min-weight lookup for multi-edges.
    min_edge: dict[tuple[int, int], int] = {}
    for u, v, w in edges:
        prev = min_edge.get((u, v))
        if prev is None or w < prev:
            min_edge[(u, v)] = w

    actual_cost = 0
    for i in range(len(path) - 1):
        u, v = path[i], path[i + 1]
        if (
            isinstance(u, bool) or not isinstance(u, int)
            or isinstance(v, bool) or not isinstance(v, int)
            or (u, v) not in min_edge
        ):
            errors.append(f"Invalid or missing edge ({u} -> {v}) in path.")
            continue
        actual_cost += min_edge[(u, v)]

    if actual_cost != claimed_cost:
        errors.append(f"Path weight sum {actual_cost} != claimed path_cost {claimed_cost}.")

    # Dual potential feasibility: pot[s] == 0, pot[v] - pot[u] <= w(u, v), pot[t] == path_cost.
    if pot[s] != 0:
        errors.append(f"Infeasible potential: pot[{s}]={pot[s]} != 0.")
    for idx, val in enumerate(pot):
        if val is not None and (isinstance(val, bool) or not isinstance(val, int)):
            errors.append(f"potential[{idx}] must be int or None.")
            return False, errors
    for u, v, w in edges:
        pu, pv = pot[u], pot[v]
        if pu is not None and pv is None:
            errors.append(f"Infeasible potential: edge ({u}->{v}) leaves finite potential to None.")
        elif pu is not None and pv is not None and pv - pu > w:
            errors.append(f"Infeasible potential on ({u}->{v}, w={w}): {pv} - {pu} > {w}.")
    if pot[t] is None:
        errors.append("Infeasible potential: pot[target] cannot be None for reachable witness.")
    elif pot[t] != actual_cost:
        errors.append(f"Suboptimal route: path cost {actual_cost} != optimal dual pot[t]={pot[t]}.")

    return len(errors) == 0, errors


def _make_cases() -> dict[str, dict[str, Any]]:
    return {
        "equal_cost_diff_hops": {
            "num_nodes": 5,
            "source": 0,
            "target": 4,
            "edges": [
                # Route A (1 hop): 0 -> 4 (cost 10)
                [0, 4, 10],
                # Route B (4 hops, equal cost): 0 -> 1 -> 2 -> 3 -> 4 (2+2+3+3 = 10)
                [0, 1, 2],
                [1, 2, 2],
                [2, 3, 3],
                [3, 4, 3],
            ],
            "heuristic": [10, 8, 6, 3, 0],
        },
        "disconnected_target": {
            "num_nodes": 6,
            "source": 0,
            "target": 5,
            "edges": [
                [0, 1, 3],
                [1, 2, 4],
                [2, 0, 1],
                [3, 4, 2],
                [4, 5, 5],
            ],
            "heuristic": [0, 0, 0, 0, 0, 0],
        },
        "grid_detour": {
            "num_nodes": 8,
            "source": 0,
            "target": 7,
            "edges": [
                [0, 1, 1], [1, 2, 1], [2, 3, 1], [3, 7, 1],
                [0, 4, 5], [4, 5, 5], [5, 6, 5], [6, 7, 5],
                [0, 5, 20], [1, 4, 1], [4, 6, 10],
            ],
            "heuristic": [4, 3, 2, 1, 12, 10, 5, 0],
        },
    }


CL01_CASES = _make_cases()


def run_cl01_pilot(case_id: str, *, method: str = "dijkstra") -> dict[str, Any]:
    graph = CL01_CASES[case_id]
    if method == "dijkstra":
        res = solve_cl01_dijkstra(graph)
    elif method == "astar":
        res = solve_cl01_astar(graph)
    else:
        raise ValueError(f"Unknown CL-01 method: {method!r}.")
    ok, errs = verify_cl01_result(graph, res)
    return emit_pilot_receipt(
        pilot_id="CL-01",
        case_id=case_id,
        method=method,
        work_metric=WORK_METRIC,
        derived_cost=res["derived_cost"],
        preprocessing_cost=res["preprocessing_cost"],
        reference_match=ok,
        errors=errs,
        payload={"graph": graph, "result": res},
    )
