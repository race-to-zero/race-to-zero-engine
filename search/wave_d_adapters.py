# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Pure-Python optional local search adapters for Wave D verifier representations.

Provides deterministic greedy baselines alongside Simulated Annealing (SA),
MAP-Elites behavior-archive search, and Large Neighborhood Search (LNS) for the
three proposed Wave D representations:
1. ``poly_dag_approx`` — 3-sort odd-polynomial matrix DAGs (``rect``, ``gram_l``,
   ``gram_r``) with rectangular FLOP costs, peak live memory, and exact rational
   interval enclosures matching ``docs/SUCCESSOR_CHALLENGES_DESIGN.md``.
2. ``hier_schedule`` — 3-tier memory hierarchy scheduling (``reg`` / ``sram`` /
   ``hbm``) with byte-weighted capacities, evict/spill costs, and optional
   recomputation.
3. ``comm_comp_schedule`` — Overlapping communication and computation DAG
   scheduling across ranks, chunks, port limits, edge costs, and alpha latency.

These adapters are strictly local CPU-only tools (stdlib only, no torch/numpy,
no autonomous promotion). They let the Wave D generator empirically verify that
naive greedy heuristics do NOT trivialize generated instances.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
import random
from typing import Any, Callable, Mapping, Sequence


# ---------------------------------------------------------------------------
# 1. poly_dag_approx (3-sort odd-polynomial matrix DAG)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PolyDAGNode:
    sort: str  # "rect" | "gram_l" | "gram_r"
    op: str  # "input" | "scale_id" | "lin_comb" | "gram_right" | "gram_left" | "mul_gg" | "mul_gr" | "mul_rg"
    args: tuple[int, ...] = ()
    terms: tuple[tuple[int, Fraction], ...] = ()
    scalar: Fraction = Fraction(0)


@dataclass(frozen=True)
class PolyDAGSpec:
    m: int
    n: int
    spectral_intervals: tuple[tuple[Fraction, Fraction], ...]
    eps_max: Fraction
    deriv_max: Fraction
    norm_max: Fraction
    max_live_mem: int
    max_nodes: int = 24
    max_lin_terms_per_node: int = 8
    sample_points: int = 9


def _buf_size(sort: str, m: int, n: int) -> int:
    if sort == "rect":
        return m * n
    if sort == "gram_l":
        return m * m
    if sort == "gram_r":
        return n * n
    raise ValueError(f"Unknown sort {sort!r}")


def _interval_poly_eval_and_deriv(
    nodes: Sequence[PolyDAGNode],
    out_idx: int,
    lo: Fraction,
    hi: Fraction,
) -> tuple[Fraction, Fraction, Fraction]:
    """Conservative rational interval enclosure for (|phi(s)-1|, |phi'(s)|, max |node(s)|) on [lo, hi].

    Uses exact interval arithmetic on polynomial evaluations (for ``rect``:
    ``s * q(s^2)``; for ``gram_*``: ``q(s^2)``) represented as coefficient tuples
    in ``x = s^2``, so exact polynomial cancellation is preserved before
    evaluating on ``[lo, hi]``!
    """
    # Exact polynomial representation: dict power -> Fraction coeff in s.
    def poly_add(a: dict[int, Fraction], b: dict[int, Fraction], scale: Fraction = Fraction(1)) -> dict[int, Fraction]:
        out = dict(a)
        for p, c in b.items():
            nv = out.get(p, Fraction(0)) + scale * c
            if nv:
                out[p] = nv
            else:
                out.pop(p, None)
        return out

    def poly_mul(a: dict[int, Fraction], b: dict[int, Fraction]) -> dict[int, Fraction]:
        out: dict[int, Fraction] = {}
        for p1, c1 in a.items():
            for p2, c2 in b.items():
                p = p1 + p2
                nv = out.get(p, Fraction(0)) + c1 * c2
                if nv:
                    out[p] = nv
                else:
                    out.pop(p, None)
        return out

    def poly_deriv(a: dict[int, Fraction]) -> dict[int, Fraction]:
        out: dict[int, Fraction] = {}
        for p, c in a.items():
            if p >= 1:
                out[p - 1] = c * p
        return out

    def eval_interval_bound(poly: dict[int, Fraction], a: Fraction, b: Fraction) -> tuple[Fraction, Fraction]:
        # Sample-free exact Bernstein/monotone interval enclosure on [a, b] via power shift t in [0, 1].
        # Expand p(a + (b-a)t) = sum_k c_k t^k, then bound over t in [0, 1] (tighter than raw power intervals
        # for subintervals and sound for all t in [0, 1]).
        if not poly:
            return Fraction(0), Fraction(0)
        w = b - a
        # Build p(a + w*t)
        shifted: dict[int, Fraction] = {}
        for deg, coeff in poly.items():
            term: dict[int, Fraction] = {0: coeff}
            base: dict[int, Fraction] = {}
            if a:
                base[0] = a
            if w:
                base[1] = w
            for _ in range(deg):
                term = poly_mul(term, base)
            shifted = poly_add(shifted, term)
        if not shifted:
            return Fraction(0), Fraction(0)
        lo_v = shifted.get(0, Fraction(0))
        hi_v = lo_v
        for p, c in shifted.items():
            if p == 0:
                continue
            if c > 0:
                hi_v += c
            else:
                lo_v += c
        return lo_v, hi_v

    polys: list[dict[int, Fraction]] = []
    for i, node in enumerate(nodes):
        if node.op == "input":
            polys.append({1: Fraction(1)})
        elif node.op == "scale_id":
            polys.append({0: node.scalar} if node.scalar else {})
        elif node.op == "lin_comb":
            acc: dict[int, Fraction] = {}
            for ref, coeff in node.terms:
                acc = poly_add(acc, polys[ref], coeff)
            polys.append(acc)
        elif node.op in ("gram_right", "gram_left"):
            polys.append(poly_mul(polys[node.args[0]], polys[node.args[0]]))
        elif node.op == "mul_gg":
            polys.append(poly_mul(polys[node.args[0]], polys[node.args[1]]))
        elif node.op in ("mul_gr", "mul_rg"):
            polys.append(poly_mul(polys[node.args[0]], polys[node.args[1]]))
        else:
            raise ValueError(f"Unsupported op {node.op!r} at node {i}")

    def poly_max_abs(poly: dict[int, Fraction], a: Fraction, b: Fraction, splits: int = 8) -> Fraction:
        # Subdivide [a, b] into rational subintervals for tight sound enclosure.
        worst = Fraction(0)
        step = (b - a) / splits if splits > 0 else b - a
        for k in range(splits):
            sa = a + step * k
            sb = b if k == splits - 1 else a + step * (k + 1)
            l, h = eval_interval_bound(poly, sa, sb)
            cand = max(abs(l), abs(h))
            if cand > worst:
                worst = cand
        return worst

    out_poly = polys[out_idx]
    err_poly = poly_add(out_poly, {0: Fraction(-1)})
    d_poly = poly_deriv(out_poly)
    max_err = poly_max_abs(err_poly, lo, hi, splits=12)
    max_deriv = poly_max_abs(d_poly, lo, hi, splits=12)
    max_norm = Fraction(0)
    for node, poly in zip(nodes, polys):
        if node.op in ("input", "scale_id"):
            continue
        nv = poly_max_abs(poly, lo, hi, splits=8)
        if nv > max_norm:
            max_norm = nv
    return max_err, max_deriv, max_norm


def evaluate_poly_dag(
    spec: PolyDAGSpec,
    nodes: Sequence[PolyDAGNode],
    out_idx: int,
) -> dict[str, Any]:
    """Validate and score a 3-sort ``poly_dag_approx`` DAG."""
    if not nodes or len(nodes) > spec.max_nodes:
        return {"valid": False, "error": f"node count {len(nodes)} out of [1, {spec.max_nodes}]"}
    if nodes[0].op != "input" or nodes[0].sort != "rect":
        return {"valid": False, "error": "node 0 must be input rect"}
    if out_idx < 0 or out_idx >= len(nodes) or nodes[out_idx].sort != "rect":
        return {"valid": False, "error": "output node must have sort rect (odd parity)"}

    m, n = spec.m, spec.n
    total_flops = 0
    lin_ops = 0
    last_use = [0] * len(nodes)
    last_use[out_idx] = len(nodes) - 1

    for i, node in enumerate(nodes):
        if node.op == "input":
            if i != 0:
                return {"valid": False, "error": "only node 0 may be input"}
        elif node.op == "scale_id":
            if node.sort not in ("gram_l", "gram_r"):
                return {"valid": False, "error": f"node {i}: scale_id requires gram sort"}
        elif node.op == "lin_comb":
            if not node.terms or len(node.terms) > spec.max_lin_terms_per_node:
                return {"valid": False, "error": f"node {i}: invalid lin_comb term count"}
            lin_ops += max(0, len(node.terms) - 1)
            for ref, _ in node.terms:
                if ref < 0 or ref >= i or nodes[ref].sort != node.sort:
                    return {"valid": False, "error": f"node {i}: invalid lin_comb ref {ref}"}
                last_use[ref] = max(last_use[ref], i)
        elif node.op == "gram_right":
            if len(node.args) != 1:
                return {"valid": False, "error": f"node {i}: gram_right expects 1 arg"}
            (a,) = node.args
            if a < 0 or a >= i or nodes[a].sort != "rect" or node.sort != "gram_r":
                return {"valid": False, "error": f"node {i}: gram_right type/acyclic violation"}
            total_flops += m * n * n
            last_use[a] = max(last_use[a], i)
        elif node.op == "gram_left":
            if len(node.args) != 1:
                return {"valid": False, "error": f"node {i}: gram_left expects 1 arg"}
            (a,) = node.args
            if a < 0 or a >= i or nodes[a].sort != "rect" or node.sort != "gram_l":
                return {"valid": False, "error": f"node {i}: gram_left type/acyclic violation"}
            total_flops += m * m * n
            last_use[a] = max(last_use[a], i)
        elif node.op == "mul_gg":
            if len(node.args) != 2:
                return {"valid": False, "error": f"node {i}: mul_gg expects 2 args"}
            a, b = node.args
            if (
                a < 0 or a >= i or b < 0 or b >= i
                or nodes[a].sort not in ("gram_l", "gram_r")
                or nodes[a].sort != nodes[b].sort
                or node.sort != nodes[a].sort
            ):
                return {"valid": False, "error": f"node {i}: mul_gg type/acyclic violation"}
            total_flops += (m ** 3) if node.sort == "gram_l" else (n ** 3)
            last_use[a] = max(last_use[a], i)
            last_use[b] = max(last_use[b], i)
        elif node.op == "mul_gr":
            if len(node.args) != 2:
                return {"valid": False, "error": f"node {i}: mul_gr expects 2 args"}
            g, r = node.args
            if g < 0 or g >= i or r < 0 or r >= i or nodes[g].sort != "gram_l" or nodes[r].sort != "rect" or node.sort != "rect":
                return {"valid": False, "error": f"node {i}: mul_gr type/acyclic violation"}
            total_flops += m * m * n
            last_use[g] = max(last_use[g], i)
            last_use[r] = max(last_use[r], i)
        elif node.op == "mul_rg":
            if len(node.args) != 2:
                return {"valid": False, "error": f"node {i}: mul_rg expects 2 args"}
            r, g = node.args
            if r < 0 or r >= i or g < 0 or g >= i or nodes[r].sort != "rect" or nodes[g].sort != "gram_r" or node.sort != "rect":
                return {"valid": False, "error": f"node {i}: mul_rg type/acyclic violation"}
            total_flops += m * n * n
            last_use[r] = max(last_use[r], i)
            last_use[g] = max(last_use[g], i)
        else:
            return {"valid": False, "error": f"node {i}: disallowed opcode {node.op!r}"}

    # Peak live memory across step indices.
    peak_live = 0
    for step in range(len(nodes)):
        live_mem = sum(
            _buf_size(nodes[j].sort, m, n)
            for j in range(step + 1)
            if nodes[j].op != "scale_id" and last_use[j] >= step
        )
        if live_mem > peak_live:
            peak_live = live_mem

    if peak_live > spec.max_live_mem:
        return {
            "valid": False,
            "error": f"peak_live_mem {peak_live} > max_live_mem {spec.max_live_mem}",
            "flops": total_flops,
            "peak_live_mem": peak_live,
        }

    sup_err = Fraction(0)
    max_deriv = Fraction(0)
    max_norm = Fraction(0)
    for lo, hi in spec.spectral_intervals:
        e, d, nm = _interval_poly_eval_and_deriv(nodes, out_idx, lo, hi)
        sup_err = max(sup_err, e)
        max_deriv = max(max_deriv, d)
        max_norm = max(max_norm, nm)

    feasible = (
        sup_err <= spec.eps_max
        and max_deriv <= spec.deriv_max
        and max_norm <= spec.norm_max
    )
    return {
        "valid": feasible,
        "type_ok": True,
        "flops": total_flops,
        "lin_ops": lin_ops,
        "peak_live_mem": peak_live,
        "sup_err": sup_err,
        "max_deriv": max_deriv,
        "max_norm": max_norm,
        "error": None if feasible else f"bounds failed: err={float(sup_err):.4g} deriv={float(max_deriv):.4g} norm={float(max_norm):.4g}",
    }


def _build_poly_dag_from_params(
    spec: PolyDAGSpec,
    *,
    mode: str,
    side: str,
    steps: int,
    coeffs_seq: Sequence[tuple[Fraction, Fraction, Fraction]],
) -> tuple[list[PolyDAGNode], int]:
    """Construct a valid typed 3-sort polynomial DAG for ``sequential_quintic`` or ``shared_knuth``."""
    g_sort = "gram_r" if side == "right" else "gram_l"
    gram_op = "gram_right" if side == "right" else "gram_left"
    mul_op = "mul_rg" if side == "right" else "mul_gr"

    nodes: list[PolyDAGNode] = [PolyDAGNode("rect", "input")]
    id_idx = len(nodes)
    nodes.append(PolyDAGNode(g_sort, "scale_id", scalar=Fraction(1)))
    cur = 0

    if mode == "shared_knuth":
        # Shared-intermediate factored degree-9 odd step: G, H = G*(G + aI), K = H*(H + bI + cG), X*(dI + eG + fK)
        a, b, c = coeffs_seq[0]
        g_idx = len(nodes)
        nodes.append(PolyDAGNode(g_sort, gram_op, args=(cur,)))
        gp = len(nodes)
        nodes.append(PolyDAGNode(g_sort, "lin_comb", terms=((g_idx, Fraction(1)), (id_idx, a))))
        h_idx = len(nodes)
        nodes.append(PolyDAGNode(g_sort, "mul_gg", args=(g_idx, gp)))
        hp = len(nodes)
        nodes.append(PolyDAGNode(g_sort, "lin_comb", terms=((h_idx, Fraction(1)), (g_idx, c), (id_idx, b))))
        k_idx = len(nodes)
        nodes.append(PolyDAGNode(g_sort, "mul_gg", args=(h_idx, hp)))
        poly_idx = len(nodes)
        # Mild linear combo anchored to Newton-Schulz style step coefficients in coeffs_seq[1]
        d0, d1, d2 = coeffs_seq[1] if len(coeffs_seq) > 1 else (Fraction(2), Fraction(-3, 2), Fraction(1, 2))
        nodes.append(PolyDAGNode(g_sort, "lin_comb", terms=((id_idx, d0), (g_idx, d1), (k_idx, d2))))
        out_idx = len(nodes)
        pair = (cur, poly_idx) if side == "right" else (poly_idx, cur)
        nodes.append(PolyDAGNode("rect", mul_op, args=pair))
        cur = out_idx
        return nodes, cur

    # Sequential quintic/cubic steps: X <- X * (aI + bG + cG^2) (or aI + bG when c==0)
    for t in range(steps):
        a, b, c = coeffs_seq[t]
        g_idx = len(nodes)
        nodes.append(PolyDAGNode(g_sort, gram_op, args=(cur,)))
        if c != 0:
            g2_idx = len(nodes)
            nodes.append(PolyDAGNode(g_sort, "mul_gg", args=(g_idx, g_idx)))
            p_idx = len(nodes)
            nodes.append(PolyDAGNode(g_sort, "lin_comb", terms=((id_idx, a), (g_idx, b), (g2_idx, c))))
        else:
            p_idx = len(nodes)
            nodes.append(PolyDAGNode(g_sort, "lin_comb", terms=((id_idx, a), (g_idx, b))))
        out_idx = len(nodes)
        pair = (cur, p_idx) if side == "right" else (p_idx, cur)
        nodes.append(PolyDAGNode("rect", mul_op, args=pair))
        cur = out_idx
    return nodes, cur


def _poly_dag_objective(res: dict[str, Any]) -> float:
    if res.get("valid"):
        return float(res["flops"])
    if not res.get("type_ok"):
        return 1e12
    return 1e6 + float(res["flops"]) + 1000.0 * float(res["sup_err"]) + 10.0 * float(res["max_deriv"]) + 10.0 * float(res["max_norm"])


def _canonical_poly_candidates(spec: PolyDAGSpec) -> list[dict[str, Any]]:
    # Standard Newton-Schulz cubic, Muon quintic, and symmetric/rectangular choices.
    ns_cubic = (Fraction(3, 2), Fraction(-1, 2), Fraction(0))
    muon_q = (Fraction(69, 20), Fraction(-19, 4), Fraction(2, 1))
    soft_q = (Fraction(2), Fraction(-3, 2), Fraction(1, 2))
    out: list[dict[str, Any]] = []
    # Naive greedy uses fixed left-side if m<=n else right? No, intentionally naive fixed "left" first!
    for side in ("left", "right"):
        out.append({"mode": "seq", "side": side, "steps": 1, "coeffs": [muon_q]})
        out.append({"mode": "seq", "side": side, "steps": 1, "coeffs": [soft_q]})
        out.append({"mode": "seq", "side": side, "steps": 2, "coeffs": [ns_cubic, ns_cubic]})
        out.append({"mode": "seq", "side": side, "steps": 3, "coeffs": [ns_cubic, ns_cubic, ns_cubic]})
        out.append({"mode": "seq", "side": side, "steps": 2, "coeffs": [muon_q, soft_q]})
        out.append({"mode": "shared_knuth", "side": side, "steps": 1, "coeffs": [(Fraction(1), Fraction(-1), Fraction(1)), (Fraction(3), Fraction(-2), Fraction(1, 2))]})
    return out


def _eval_poly_genome(spec: PolyDAGSpec, g: dict[str, Any]) -> dict[str, Any]:
    try:
        nodes, out_idx = _build_poly_dag_from_params(
            spec,
            mode=g["mode"],
            side=g["side"],
            steps=len(g["coeffs"]) if g["mode"] == "seq" else 1,
            coeffs_seq=g["coeffs"],
        )
        res = evaluate_poly_dag(spec, nodes, out_idx)
        res["nodes"] = nodes
        res["out_idx"] = out_idx
        return res
    except (ValueError, ZeroDivisionError) as exc:
        return {"valid": False, "type_ok": False, "error": str(exc), "flops": 10**9}


def _mutate_poly_genome(g: dict[str, Any], rng: random.Random) -> dict[str, Any]:
    mode = g["mode"]
    side = g["side"]
    coeffs = list(g["coeffs"])
    op = rng.choice(("side", "coeff", "step", "mode"))
    if op == "side":
        side = "right" if side == "left" else "left"
    elif op == "coeff":
        i = rng.randrange(len(coeffs))
        a, b, c = coeffs[i]
        delta = Fraction(rng.choice((-1, 1)), rng.choice((4, 8, 10, 16)))
        j = rng.randrange(3)
        vals = [a, b, c]
        vals[j] = vals[j] + delta
        coeffs[i] = (vals[0], vals[1], vals[2])
    elif op == "step" and mode == "seq":
        if rng.random() < 0.5 and len(coeffs) < 3:
            coeffs.append((Fraction(3, 2), Fraction(-1, 2), Fraction(0)))
        elif len(coeffs) > 1:
            coeffs.pop()
    elif op == "mode":
        if mode == "seq":
            mode = "shared_knuth"
            coeffs = [
                (Fraction(rng.randint(-4, 4), 4), Fraction(rng.randint(-4, 4), 4), Fraction(rng.randint(-4, 4), 4)),
                (Fraction(rng.randint(4, 16), 4), Fraction(rng.randint(-12, 0), 4), Fraction(rng.randint(-4, 8), 4)),
            ]
        else:
            mode = "seq"
            coeffs = [(Fraction(3, 2), Fraction(-1, 2), Fraction(0))]
    return {"mode": mode, "side": side, "coeffs": coeffs}


def greedy_poly_dag_search(spec: PolyDAGSpec, *, budget: int = 12) -> dict[str, Any]:
    """Naive fixed-left-side sequential Newton-Schulz greedy baseline."""
    best: dict[str, Any] | None = None
    best_obj = float("inf")
    evals = 0
    # Naive baseline always picks gram_l (ignoring rectangular asymmetry) and sequential steps.
    naive_coeffs = [
        [(Fraction(3, 2), Fraction(-1, 2), Fraction(0))],
        [(Fraction(3, 2), Fraction(-1, 2), Fraction(0))] * 2,
        [(Fraction(3, 2), Fraction(-1, 2), Fraction(0))] * 3,
        [(Fraction(69, 20), Fraction(-19, 4), Fraction(2, 1))],
        [(Fraction(2), Fraction(-3, 2), Fraction(1, 2))],
        [(Fraction(69, 20), Fraction(-19, 4), Fraction(2, 1)), (Fraction(3, 2), Fraction(-1, 2), Fraction(0))],
    ]
    for cs in naive_coeffs[:budget]:
        g = {"mode": "seq", "side": "left", "coeffs": cs}
        res = _eval_poly_genome(spec, g)
        evals += 1
        obj = _poly_dag_objective(res)
        if obj < best_obj:
            best_obj = obj
            best = {"genome": g, "result": res, "objective": obj}
    return {
        "method": "greedy",
        "evals": evals,
        "feasible": bool(best and best["result"].get("valid")),
        "best_cost": int(best["result"]["flops"]) if (best and best["result"].get("valid")) else None,
        "best": best,
    }


def _run_meta_search(
    *,
    method: str,
    seeds: Sequence[Any],
    eval_fn: Callable[[Any], dict[str, Any]],
    objective_fn: Callable[[dict[str, Any]], float],
    feasible_fn: Callable[[dict[str, Any]], bool],
    cost_fn: Callable[[dict[str, Any]], int],
    mutate_fn: Callable[[Any, random.Random], Any],
    lns_repair_fn: Callable[[Any, random.Random], Any],
    descriptor_fn: Callable[[Any, dict[str, Any]], tuple[int, int]],
    budget: int,
    seed: int,
) -> dict[str, Any]:
    rng = random.Random(seed)
    evals = 0
    best_g: Any = None
    best_res: dict[str, Any] | None = None
    best_obj = float("inf")
    first_feasible_eval: int | None = None
    archive: dict[tuple[int, int], tuple[float, Any, dict[str, Any]]] = {}

    def consider(g: Any) -> tuple[float, dict[str, Any]]:
        nonlocal evals, best_g, best_res, best_obj, first_feasible_eval
        res = eval_fn(g)
        evals += 1
        obj = objective_fn(res)
        if feasible_fn(res) and first_feasible_eval is None:
            first_feasible_eval = evals
        if obj < best_obj:
            best_obj = obj
            best_g = g
            best_res = res
        if method == "map_elites":
            desc = descriptor_fn(g, res)
            prev = archive.get(desc)
            if prev is None or obj < prev[0]:
                archive[desc] = (obj, g, res)
        return obj, res

    cur_g = seeds[0]
    cur_obj = float("inf")
    for s in seeds:
        if evals >= budget:
            break
        o, _ = consider(s)
        if o < cur_obj:
            cur_obj = o
            cur_g = s

    while evals < budget:
        if method == "sa":
            frac = evals / max(1, budget)
            temp = max(0.05, 10.0 * (1.0 - frac))
            cand_g = mutate_fn(cur_g, rng)
            cand_obj, _ = consider(cand_g)
            delta = cand_obj - cur_obj
            if delta <= 0 or rng.random() < math.exp(-min(50.0, delta / temp)):
                cur_g = cand_g
                cur_obj = cand_obj
        elif method == "map_elites":
            parent = rng.choice(list(archive.values()))[1] if archive else cur_g
            cand_g = mutate_fn(parent, rng)
            consider(cand_g)
        elif method == "lns":
            base = best_g if best_g is not None else cur_g
            cand_g = lns_repair_fn(base, rng)
            cand_obj, _ = consider(cand_g)
            if cand_obj <= cur_obj:
                cur_g = cand_g
                cur_obj = cand_obj
        else:
            raise ValueError(f"Unknown method {method!r}")

    ok = best_res is not None and feasible_fn(best_res)
    return {
        "method": method,
        "evals": evals,
        "feasible": ok,
        "best_cost": cost_fn(best_res) if ok and best_res is not None else None,
        "first_feasible_eval": first_feasible_eval,
        "archive_niches": len(archive) if method == "map_elites" else None,
        "best": {"genome": best_g, "result": best_res, "objective": best_obj} if best_res is not None else None,
    }


def sa_poly_dag_search(spec: PolyDAGSpec, *, budget: int = 80, seed: int = 0) -> dict[str, Any]:
    return _run_meta_search(
        method="sa",
        seeds=_canonical_poly_candidates(spec),
        eval_fn=lambda g: _eval_poly_genome(spec, g),
        objective_fn=_poly_dag_objective,
        feasible_fn=lambda r: bool(r.get("valid")),
        cost_fn=lambda r: int(r["flops"]),
        mutate_fn=_mutate_poly_genome,
        lns_repair_fn=lambda g, r: _mutate_poly_genome(_mutate_poly_genome(g, r), r),
        descriptor_fn=lambda g, r: (0 if g["side"] == "left" else 1, min(4, len(g["coeffs"]))),
        budget=budget,
        seed=seed,
    )


def map_elites_poly_dag_search(spec: PolyDAGSpec, *, budget: int = 80, seed: int = 0) -> dict[str, Any]:
    return _run_meta_search(
        method="map_elites",
        seeds=_canonical_poly_candidates(spec),
        eval_fn=lambda g: _eval_poly_genome(spec, g),
        objective_fn=_poly_dag_objective,
        feasible_fn=lambda r: bool(r.get("valid")),
        cost_fn=lambda r: int(r["flops"]),
        mutate_fn=_mutate_poly_genome,
        lns_repair_fn=lambda g, r: _mutate_poly_genome(_mutate_poly_genome(g, r), r),
        descriptor_fn=lambda g, r: (0 if g["side"] == "left" else 1, min(4, int(r.get("peak_live_mem", 0)) // max(1, spec.max_live_mem // 4))),
        budget=budget,
        seed=seed,
    )


def lns_poly_dag_search(spec: PolyDAGSpec, *, budget: int = 80, seed: int = 0) -> dict[str, Any]:
    return _run_meta_search(
        method="lns",
        seeds=_canonical_poly_candidates(spec),
        eval_fn=lambda g: _eval_poly_genome(spec, g),
        objective_fn=_poly_dag_objective,
        feasible_fn=lambda r: bool(r.get("valid")),
        cost_fn=lambda r: int(r["flops"]),
        mutate_fn=_mutate_poly_genome,
        lns_repair_fn=lambda g, r: _mutate_poly_genome(_mutate_poly_genome(g, r), r),
        descriptor_fn=lambda g, r: (0 if g["side"] == "left" else 1, min(4, len(g["coeffs"]))),
        budget=budget,
        seed=seed,
    )


# ---------------------------------------------------------------------------
# 2. hier_schedule (3-tier reg / sram / hbm memory hierarchy DAG schedule)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class HierOp:
    op_id: int
    size: int
    deps: tuple[int, ...] = ()
    is_input: bool = False
    is_output: bool = False
    recompute_cost: int = 0


@dataclass(frozen=True)
class HierScheduleSpec:
    ops: tuple[HierOp, ...]
    reg_cap: int
    sram_cap: int
    reg_sram_cost: int = 1
    sram_hbm_cost: int = 4
    allow_recompute: bool = True


def _topo_valid(spec: HierScheduleSpec, order: Sequence[int]) -> bool:
    seen: set[int] = set()
    all_ids = {op.op_id for op in spec.ops}
    if len(order) != len(all_ids) or set(order) != all_ids:
        return False
    op_map = {op.op_id: op for op in spec.ops}
    for oid in order:
        if any(d not in seen for d in op_map[oid].deps):
            return False
        seen.add(oid)
    return True


def evaluate_hier_schedule(
    spec: HierScheduleSpec,
    order: Sequence[int],
    *,
    remat_ids: frozenset[int] = frozenset(),
    pin_in_reg: frozenset[int] = frozenset(),
) -> dict[str, Any]:
    """Simulate a 3-tier (reg / sram / hbm) schedule with exact transfer + remat accounting."""
    if not _topo_valid(spec, order):
        return {"valid": False, "error": "invalid or non-topological execution order"}
    op_map = {op.op_id: op for op in spec.ops}
    if not spec.allow_recompute and remat_ids:
        return {"valid": False, "error": "recomputation disabled by contract"}

    # Precompute next-use distances for Belady-style tier eviction inside fixed order.
    uses: dict[int, list[int]] = {op.op_id: [] for op in spec.ops}
    for pos, oid in enumerate(order):
        for d in op_map[oid].deps:
            uses[d].append(pos)

    reg: set[int] = set()
    sram: set[int] = set()
    hbm: set[int] = {op.op_id for op in spec.ops if op.is_input}
    cost = 0
    remat_count = 0
    peak_reg = 0
    peak_sram = 0

    def reg_used() -> int:
        return sum(op_map[x].size for x in reg)

    def sram_used() -> int:
        return sum(op_map[x].size for x in sram)

    def next_use_after(x: int, pos: int) -> int:
        for u in uses[x]:
            if u > pos:
                return u
        return 10**9

    def evict_reg_for(need: int, pos: int, protect: set[int]) -> bool:
        nonlocal cost
        while reg_used() + need > spec.reg_cap:
            cands = [x for x in reg if x not in protect]
            if not cands:
                return False
            # Prefer evicting unpinned farthest-next-use items.
            vic = max(cands, key=lambda x: (0 if x in pin_in_reg else 1, next_use_after(x, pos)))
            reg.remove(vic)
            if next_use_after(vic, pos) < 10**9 or op_map[vic].is_output:
                if vic not in sram and vic not in hbm:
                    sram.add(vic)
                    cost += op_map[vic].size * spec.reg_sram_cost
        return True

    def evict_sram_for(need: int, pos: int, protect: set[int]) -> bool:
        nonlocal cost, remat_count
        while sram_used() + need > spec.sram_cap:
            cands = [x for x in sram if x not in protect]
            if not cands:
                return False
            vic = max(cands, key=lambda x: next_use_after(x, pos))
            sram.remove(vic)
            if next_use_after(vic, pos) < 10**9 or op_map[vic].is_output:
                if spec.allow_recompute and vic in remat_ids and not op_map[vic].is_input and not op_map[vic].is_output:
                    # Drop and recompute on next use instead of HBM spill.
                    pass
                elif vic not in hbm:
                    hbm.add(vic)
                    cost += op_map[vic].size * spec.sram_hbm_cost
        return True

    for pos, oid in enumerate(order):
        op = op_map[oid]
        protect = set(op.deps) | {oid}
        for d in op.deps:
            if d in reg:
                continue
            if d in sram:
                if not evict_reg_for(op_map[d].size, pos, protect):
                    return {"valid": False, "error": f"reg capacity {spec.reg_cap} exceeded loading {d}"}
                sram.remove(d)
                reg.add(d)
                cost += op_map[d].size * spec.reg_sram_cost
            elif d in hbm:
                if op_map[d].size > spec.sram_cap:
                    return {"valid": False, "error": f"tensor {d} size {op_map[d].size} exceeds sram_cap {spec.sram_cap}"}
                if not evict_sram_for(op_map[d].size, pos, protect):
                    return {"valid": False, "error": f"sram capacity {spec.sram_cap} exceeded loading {d}"}
                cost += op_map[d].size * spec.sram_hbm_cost
                sram.add(d)
                if not evict_reg_for(op_map[d].size, pos, protect):
                    return {"valid": False, "error": f"reg capacity {spec.reg_cap} exceeded loading {d}"}
                sram.remove(d)
                reg.add(d)
                cost += op_map[d].size * spec.reg_sram_cost
            elif spec.allow_recompute and d in remat_ids and not op_map[d].is_input:
                if not evict_reg_for(op_map[d].size, pos, protect):
                    return {"valid": False, "error": f"reg capacity {spec.reg_cap} exceeded recomputing {d}"}
                cost += op_map[d].recompute_cost
                remat_count += 1
                reg.add(d)
            else:
                return {"valid": False, "error": f"dependency {d} unavailable at op {oid}"}
        if not op.is_input:
            if op.size > spec.reg_cap:
                return {"valid": False, "error": f"op {oid} size {op.size} exceeds reg_cap {spec.reg_cap}"}
            if not evict_reg_for(op.size, pos, protect):
                return {"valid": False, "error": f"reg capacity {spec.reg_cap} exceeded computing {oid}"}
            reg.add(oid)
        peak_reg = max(peak_reg, reg_used())
        peak_sram = max(peak_sram, sram_used())

    for op in spec.ops:
        if op.is_output and op.op_id not in hbm:
            if op.op_id in reg:
                cost += op.size * spec.reg_sram_cost
                reg.remove(op.op_id)
                sram.add(op.op_id)
            if op.op_id in sram:
                cost += op.size * spec.sram_hbm_cost
                sram.remove(op.op_id)
                hbm.add(op.op_id)
            else:
                return {"valid": False, "error": f"output {op.op_id} missing at end"}

    return {
        "valid": True,
        "cost": cost,
        "remat_count": remat_count,
        "peak_reg": peak_reg,
        "peak_sram": peak_sram,
    }


def _decode_hier_order(spec: HierScheduleSpec, priorities: Mapping[int, float]) -> list[int]:
    op_map = {op.op_id: op for op in spec.ops}
    indeg = {op.op_id: len(op.deps) for op in spec.ops}
    children: dict[int, list[int]] = {op.op_id: [] for op in spec.ops}
    for op in spec.ops:
        for d in op.deps:
            children[d].append(op.op_id)
    ready = [oid for oid, d in indeg.items() if d == 0]
    order: list[int] = []
    while ready:
        ready.sort(key=lambda oid: (priorities.get(oid, float(oid)), oid))
        pick = ready.pop(0)
        order.append(pick)
        for ch in children[pick]:
            indeg[ch] -= 1
            if indeg[ch] == 0:
                ready.append(ch)
    return order


def _eval_hier_genome(spec: HierScheduleSpec, g: dict[str, Any]) -> dict[str, Any]:
    order = _decode_hier_order(spec, g["prio"])
    res = evaluate_hier_schedule(
        spec,
        order,
        remat_ids=frozenset(g["remat"]),
        pin_in_reg=frozenset(g["pin"]),
    )
    res["order"] = order
    return res


def _mutate_hier_genome(spec: HierScheduleSpec, g: dict[str, Any], rng: random.Random) -> dict[str, Any]:
    prio = dict(g["prio"])
    remat = set(g["remat"])
    pin = set(g["pin"])
    all_ids = [op.op_id for op in spec.ops]
    action = rng.choice(("swap_prio", "remat_flip", "pin_flip", "jitter"))
    if action == "swap_prio" and len(all_ids) >= 2:
        a, b = rng.sample(all_ids, 2)
        prio[a], prio[b] = prio[b], prio[a]
    elif action == "remat_flip" and spec.allow_recompute:
        cands = [op.op_id for op in spec.ops if not op.is_input and not op.is_output]
        if cands:
            x = rng.choice(cands)
            if x in remat:
                remat.remove(x)
            else:
                remat.add(x)
    elif action == "pin_flip":
        x = rng.choice(all_ids)
        if x in pin:
            pin.remove(x)
        else:
            pin.add(x)
    else:
        for x in rng.sample(all_ids, min(2, len(all_ids))):
            prio[x] = prio[x] + rng.uniform(-2.5, 2.5)
    return {"prio": prio, "remat": frozenset(remat), "pin": frozenset(pin)}


def _lns_hier_repair(spec: HierScheduleSpec, g: dict[str, Any], rng: random.Random) -> dict[str, Any]:
    prio = dict(g["prio"])
    remat = set(g["remat"])
    pin = set(g["pin"])
    all_ids = [op.op_id for op in spec.ops]
    k = max(2, len(all_ids) // 3)
    for x in rng.sample(all_ids, min(k, len(all_ids))):
        prio[x] = rng.uniform(0.0, float(len(all_ids)))
        if spec.allow_recompute and rng.random() < 0.35:
            if x in remat:
                remat.remove(x)
            else:
                remat.add(x)
    return {"prio": prio, "remat": frozenset(remat), "pin": frozenset(pin)}


def greedy_hier_schedule_search(spec: HierScheduleSpec) -> dict[str, Any]:
    """Naive ascending-ID topological order with zero recomputation and no register pinning."""
    prio = {op.op_id: float(op.op_id) for op in spec.ops}
    g = {"prio": prio, "remat": frozenset(), "pin": frozenset()}
    res = _eval_hier_genome(spec, g)
    return {
        "method": "greedy",
        "evals": 1,
        "feasible": bool(res.get("valid")),
        "best_cost": int(res["cost"]) if res.get("valid") else None,
        "best": {"genome": g, "result": res, "objective": float(res["cost"]) if res.get("valid") else 1e12},
    }


def _hier_seeds(spec: HierScheduleSpec) -> list[dict[str, Any]]:
    base = {op.op_id: float(op.op_id) for op in spec.ops}
    rev = {op.op_id: -float(op.op_id) for op in spec.ops}
    cheap_remat = frozenset(
        op.op_id
        for op in spec.ops
        if spec.allow_recompute and not op.is_input and not op.is_output and op.recompute_cost < op.size * spec.sram_hbm_cost
    )
    return [
        {"prio": base, "remat": frozenset(), "pin": frozenset()},
        {"prio": rev, "remat": frozenset(), "pin": frozenset()},
        {"prio": base, "remat": cheap_remat, "pin": frozenset()},
    ]


def sa_hier_schedule_search(spec: HierScheduleSpec, *, budget: int = 120, seed: int = 0) -> dict[str, Any]:
    return _run_meta_search(
        method="sa",
        seeds=_hier_seeds(spec),
        eval_fn=lambda g: _eval_hier_genome(spec, g),
        objective_fn=lambda r: float(r["cost"]) if r.get("valid") else 1e12,
        feasible_fn=lambda r: bool(r.get("valid")),
        cost_fn=lambda r: int(r["cost"]),
        mutate_fn=lambda g, r: _mutate_hier_genome(spec, g, r),
        lns_repair_fn=lambda g, r: _lns_hier_repair(spec, g, r),
        descriptor_fn=lambda g, r: (min(4, int(r.get("remat_count", 0))), min(4, int(r.get("peak_sram", 0)) // max(1, spec.sram_cap // 4))),
        budget=budget,
        seed=seed,
    )


def map_elites_hier_schedule_search(spec: HierScheduleSpec, *, budget: int = 120, seed: int = 0) -> dict[str, Any]:
    return _run_meta_search(
        method="map_elites",
        seeds=_hier_seeds(spec),
        eval_fn=lambda g: _eval_hier_genome(spec, g),
        objective_fn=lambda r: float(r["cost"]) if r.get("valid") else 1e12,
        feasible_fn=lambda r: bool(r.get("valid")),
        cost_fn=lambda r: int(r["cost"]),
        mutate_fn=lambda g, r: _mutate_hier_genome(spec, g, r),
        lns_repair_fn=lambda g, r: _lns_hier_repair(spec, g, r),
        descriptor_fn=lambda g, r: (min(4, int(r.get("remat_count", 0))), min(4, int(r.get("peak_sram", 0)) // max(1, spec.sram_cap // 4))),
        budget=budget,
        seed=seed,
    )


def lns_hier_schedule_search(spec: HierScheduleSpec, *, budget: int = 120, seed: int = 0) -> dict[str, Any]:
    return _run_meta_search(
        method="lns",
        seeds=_hier_seeds(spec),
        eval_fn=lambda g: _eval_hier_genome(spec, g),
        objective_fn=lambda r: float(r["cost"]) if r.get("valid") else 1e12,
        feasible_fn=lambda r: bool(r.get("valid")),
        cost_fn=lambda r: int(r["cost"]),
        mutate_fn=lambda g, r: _mutate_hier_genome(spec, g, r),
        lns_repair_fn=lambda g, r: _lns_hier_repair(spec, g, r),
        descriptor_fn=lambda g, r: (min(4, int(r.get("remat_count", 0))), min(4, int(r.get("peak_sram", 0)) // max(1, spec.sram_cap // 4))),
        budget=budget,
        seed=seed,
    )


# ---------------------------------------------------------------------------
# 3. comm_comp_schedule (overlapping communication + computation DAG)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CommCompTask:
    task_id: str
    kind: str  # "compute" | "transfer"
    rank: int  # compute rank, or dst rank for transfer
    src_rank: int  # same as rank for compute; src rank for transfer
    duration: int
    deps: tuple[str, ...] = ()
    chunk: int = 0
    alt_src_ranks: tuple[int, ...] = ()


@dataclass(frozen=True)
class CommCompSpec:
    num_ranks: int
    port_limit: int
    alpha: int
    tasks: tuple[CommCompTask, ...]
    edge_latency: Mapping[tuple[int, int], int] = field(default_factory=dict)


def evaluate_comm_comp_schedule(
    spec: CommCompSpec,
    task_order: Sequence[str],
    *,
    src_override: Mapping[str, int] | None = None,
    allow_overlap: bool = True,
) -> dict[str, Any]:
    """Simulate an overlapped (or serialized) compute+communication DAG and return makespan."""
    tmap = {t.task_id: t for t in spec.tasks}
    if len(task_order) != len(tmap) or set(task_order) != set(tmap.keys()):
        return {"valid": False, "error": "task_order must be a permutation of all tasks"}

    end_time: dict[str, int] = {}
    comp_free = [0] * spec.num_ranks
    in_slots: list[list[int]] = [[0] * spec.port_limit for _ in range(spec.num_ranks)]
    out_slots: list[list[int]] = [[0] * spec.port_limit for _ in range(spec.num_ranks)]
    global_free = 0
    comm_intervals: list[tuple[int, int]] = []
    comp_intervals: list[tuple[int, int]] = []

    for tid in task_order:
        task = tmap[tid]
        dep_ready = 0
        for d in task.deps:
            if d not in end_time:
                return {"valid": False, "error": f"dependency {d!r} not scheduled before {tid!r}"}
            dep_ready = max(dep_ready, end_time[d])

        if task.kind == "compute":
            start = max(dep_ready, comp_free[task.rank] if allow_overlap else global_free)
            finish = start + task.duration
            comp_free[task.rank] = finish
            global_free = max(global_free, finish)
            comp_intervals.append((start, finish))
            end_time[tid] = finish
        elif task.kind == "transfer":
            chosen_src = task.src_rank
            if src_override and tid in src_override:
                cand = int(src_override[tid])
                if cand != task.src_rank and cand not in task.alt_src_ranks:
                    return {"valid": False, "error": f"invalid src_rank {cand} for {tid!r}"}
                chosen_src = cand
            lat = int(spec.edge_latency.get((chosen_src, task.rank), spec.alpha))
            dur = lat + task.duration
            if allow_overlap:
                in_i = min(range(spec.port_limit), key=lambda k: in_slots[task.rank][k])
                out_i = min(range(spec.port_limit), key=lambda k: out_slots[chosen_src][k])
                start = max(dep_ready, in_slots[task.rank][in_i], out_slots[chosen_src][out_i])
                finish = start + dur
                in_slots[task.rank][in_i] = finish
                out_slots[chosen_src][out_i] = finish
            else:
                start = max(dep_ready, global_free)
                finish = start + dur
                global_free = finish
            comm_intervals.append((start, finish))
            end_time[tid] = finish
        else:
            return {"valid": False, "error": f"unknown task kind {task.kind!r}"}

    makespan = max(end_time.values(), default=0)
    # Compute overlap time (any time step where >=1 compute and >=1 transfer run concurrently).
    overlap = 0
    for cs, cf in comp_intervals:
        for ms, mf in comm_intervals:
            lo = max(cs, ms)
            hi = min(cf, mf)
            if hi > lo:
                overlap += hi - lo
    return {
        "valid": True,
        "makespan": makespan,
        "overlap_time": overlap,
        "end_times": end_time,
    }


def _decode_comm_comp_order(spec: CommCompSpec, priorities: Mapping[str, float]) -> list[str]:
    tmap = {t.task_id: t for t in spec.tasks}
    indeg = {t.task_id: len(t.deps) for t in spec.tasks}
    children: dict[str, list[str]] = {t.task_id: [] for t in spec.tasks}
    for t in spec.tasks:
        for d in t.deps:
            children[d].append(t.task_id)
    ready = [tid for tid, d in indeg.items() if d == 0]
    order: list[str] = []
    while ready:
        ready.sort(key=lambda tid: (priorities.get(tid, 0.0), tid))
        pick = ready.pop(0)
        order.append(pick)
        for ch in children[pick]:
            indeg[ch] -= 1
            if indeg[ch] == 0:
                ready.append(ch)
    return order


def _eval_cc_genome(spec: CommCompSpec, g: dict[str, Any]) -> dict[str, Any]:
    order = _decode_comm_comp_order(spec, g["prio"])
    res = evaluate_comm_comp_schedule(
        spec,
        order,
        src_override=g["src"],
        allow_overlap=bool(g.get("overlap", True)),
    )
    res["order"] = order
    return res


def _mutate_cc_genome(spec: CommCompSpec, g: dict[str, Any], rng: random.Random) -> dict[str, Any]:
    prio = dict(g["prio"])
    src = dict(g["src"])
    tids = [t.task_id for t in spec.tasks]
    act = rng.choice(("swap", "src", "jitter"))
    if act == "swap" and len(tids) >= 2:
        a, b = rng.sample(tids, 2)
        prio[a], prio[b] = prio[b], prio[a]
    elif act == "src":
        alt_tasks = [t for t in spec.tasks if t.kind == "transfer" and t.alt_src_ranks]
        if alt_tasks:
            t = rng.choice(alt_tasks)
            choices = (t.src_rank,) + t.alt_src_ranks
            src[t.task_id] = rng.choice(choices)
    else:
        for x in rng.sample(tids, min(2, len(tids))):
            prio[x] = prio[x] + rng.uniform(-3.0, 3.0)
    return {"prio": prio, "src": src, "overlap": True}


def _lns_cc_repair(spec: CommCompSpec, g: dict[str, Any], rng: random.Random) -> dict[str, Any]:
    prio = dict(g["prio"])
    src = dict(g["src"])
    tids = [t.task_id for t in spec.tasks]
    k = max(2, len(tids) // 3)
    for x in rng.sample(tids, min(k, len(tids))):
        prio[x] = rng.uniform(0.0, float(len(tids)))
    for t in spec.tasks:
        if t.kind == "transfer" and t.alt_src_ranks and rng.random() < 0.4:
            src[t.task_id] = rng.choice((t.src_rank,) + t.alt_src_ranks)
    return {"prio": prio, "src": src, "overlap": True}


def greedy_comm_comp_search(spec: CommCompSpec) -> dict[str, Any]:
    """Naive serialized wave greedy baseline (no compute-comm overlap, default routes)."""
    prio = {t.task_id: float(i) for i, t in enumerate(spec.tasks)}
    g = {"prio": prio, "src": {}, "overlap": False}
    res = _eval_cc_genome(spec, g)
    return {
        "method": "greedy",
        "evals": 1,
        "feasible": bool(res.get("valid")),
        "best_cost": int(res["makespan"]) if res.get("valid") else None,
        "best": {"genome": g, "result": res, "objective": float(res["makespan"]) if res.get("valid") else 1e12},
    }


def _cc_seeds(spec: CommCompSpec) -> list[dict[str, Any]]:
    asc = {t.task_id: float(i) for i, t in enumerate(spec.tasks)}
    comm_first = {t.task_id: (0.0 if t.kind == "transfer" else 10.0) + i * 0.01 for i, t in enumerate(spec.tasks)}
    return [
        {"prio": asc, "src": {}, "overlap": True},
        {"prio": comm_first, "src": {}, "overlap": True},
    ]


def sa_comm_comp_search(spec: CommCompSpec, *, budget: int = 120, seed: int = 0) -> dict[str, Any]:
    return _run_meta_search(
        method="sa",
        seeds=_cc_seeds(spec),
        eval_fn=lambda g: _eval_cc_genome(spec, g),
        objective_fn=lambda r: float(r["makespan"]) if r.get("valid") else 1e12,
        feasible_fn=lambda r: bool(r.get("valid")),
        cost_fn=lambda r: int(r["makespan"]),
        mutate_fn=lambda g, r: _mutate_cc_genome(spec, g, r),
        lns_repair_fn=lambda g, r: _lns_cc_repair(spec, g, r),
        descriptor_fn=lambda g, r: (min(4, int(r.get("overlap_time", 0)) // 5), len(g["src"])),
        budget=budget,
        seed=seed,
    )


def map_elites_comm_comp_search(spec: CommCompSpec, *, budget: int = 120, seed: int = 0) -> dict[str, Any]:
    return _run_meta_search(
        method="map_elites",
        seeds=_cc_seeds(spec),
        eval_fn=lambda g: _eval_cc_genome(spec, g),
        objective_fn=lambda r: float(r["makespan"]) if r.get("valid") else 1e12,
        feasible_fn=lambda r: bool(r.get("valid")),
        cost_fn=lambda r: int(r["makespan"]),
        mutate_fn=lambda g, r: _mutate_cc_genome(spec, g, r),
        lns_repair_fn=lambda g, r: _lns_cc_repair(spec, g, r),
        descriptor_fn=lambda g, r: (min(4, int(r.get("overlap_time", 0)) // 5), len(g["src"])),
        budget=budget,
        seed=seed,
    )


def lns_comm_comp_search(spec: CommCompSpec, *, budget: int = 120, seed: int = 0) -> dict[str, Any]:
    return _run_meta_search(
        method="lns",
        seeds=_cc_seeds(spec),
        eval_fn=lambda g: _eval_cc_genome(spec, g),
        objective_fn=lambda r: float(r["makespan"]) if r.get("valid") else 1e12,
        feasible_fn=lambda r: bool(r.get("valid")),
        cost_fn=lambda r: int(r["makespan"]),
        mutate_fn=lambda g, r: _mutate_cc_genome(spec, g, r),
        lns_repair_fn=lambda g, r: _lns_cc_repair(spec, g, r),
        descriptor_fn=lambda g, r: (min(4, int(r.get("overlap_time", 0)) // 5), len(g["src"])),
        budget=budget,
        seed=seed,
    )


# ---------------------------------------------------------------------------
# Unified Wave D Nontriviality Benchmark
# ---------------------------------------------------------------------------

def benchmark_wave_d_nontriviality(
    representation: str,
    spec: Any,
    *,
    budget: int = 100,
    seed: int = 0,
) -> dict[str, Any]:
    """Compare greedy baseline against SA, MAP-Elites, and LNS for Wave D QA.

    ``greedy_trivialized`` is ``True`` iff naive greedy finds a feasible solution
    and none of SA, MAP-Elites, or LNS strictly beats it.
    """
    if representation == "poly_dag_approx":
        greedy = greedy_poly_dag_search(spec)
        sa = sa_poly_dag_search(spec, budget=budget, seed=seed)
        me = map_elites_poly_dag_search(spec, budget=budget, seed=seed)
        lns = lns_poly_dag_search(spec, budget=budget, seed=seed)
    elif representation == "hier_schedule":
        greedy = greedy_hier_schedule_search(spec)
        sa = sa_hier_schedule_search(spec, budget=budget, seed=seed)
        me = map_elites_hier_schedule_search(spec, budget=budget, seed=seed)
        lns = lns_hier_schedule_search(spec, budget=budget, seed=seed)
    elif representation == "comm_comp_schedule":
        greedy = greedy_comm_comp_search(spec)
        sa = sa_comm_comp_search(spec, budget=budget, seed=seed)
        me = map_elites_comm_comp_search(spec, budget=budget, seed=seed)
        lns = lns_comm_comp_search(spec, budget=budget, seed=seed)
    else:
        raise ValueError(f"Unknown Wave D representation {representation!r}")

    g_cost = greedy["best_cost"]
    adv_costs = [r["best_cost"] for r in (sa, me, lns) if r["best_cost"] is not None]
    best_adv = min(adv_costs) if adv_costs else None
    strict_beat = best_adv is not None and (g_cost is None or best_adv < g_cost)
    return {
        "representation": representation,
        "seed": seed,
        "budget": budget,
        "greedy_cost": g_cost,
        "sa_cost": sa["best_cost"],
        "map_elites_cost": me["best_cost"],
        "lns_cost": lns["best_cost"],
        "best_advanced_cost": best_adv,
        "advanced_strictly_beat_greedy": strict_beat,
        "greedy_trivialized": (g_cost is not None) and (not strict_beat),
        "improvement_vs_greedy_abs": (g_cost - best_adv) if (g_cost is not None and best_adv is not None) else None,
        "improvement_vs_greedy_pct": (
            round(100.0 * (g_cost - best_adv) / g_cost, 2)
            if (g_cost is not None and g_cost > 0 and best_adv is not None)
            else None
        ),
    }
