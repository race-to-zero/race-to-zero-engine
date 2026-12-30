#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic builder and Lean 4.14.0 verifier for ML Frontier Generation II Batch 2.

Generates 3 cleanly staged, non-duplicate families (9 cases: Accessible / Advanced / Frontier)
reusing existing pure-core Lean 4.14.0 checkers with ZERO Lean modifications and ZERO edits to
existing frozen packages (challenges/ML111/v1 untouched!), open_races.json, events/ledger.jsonl,
or snapshot.json:

  - ML111 v2 (GraphElimination / graph_elim, jacobian) -- N=28, 44, 64 intermediates
  - ML104 v1 (ArithmeticCircuit / dag, arith)          -- 3-factor matrix chains (2x2x2x2, 3x2x3x2, 3x3x2x3)
  - ML109 v1 (ArithmeticCircuit / dag, linear)         -- Fused Sylvester Hadamard + quantized proj (N=8, 16, 32)

Usage:
    python3 tools/build_ml_gen2_batch2.py --write
    python3 tools/build_ml_gen2_batch2.py --verify-lean
    python3 tools/build_ml_gen2_batch2.py --write --verify-lean --write-evidence
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import random
import sys
import tempfile
import time
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.build_ml_gen2_batch1 import (
    _hopcroft_kerr_232_terms,
    _hopcroft_kerr_323_terms,
    _hopcroft_kerr_332_terms,
    _strassen_222_terms,
)

GENERATOR_ID = "ml_gen2_batch2_builder"
GENERATOR_VERSION = "1.0.0"
STANDARD_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


# ---------------------------------------------------------------------------
# Generic helpers (pure ASCII output for linter compliance)
# ---------------------------------------------------------------------------

def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_json(obj: Any) -> str:
    return _sha256_text(json.dumps(obj, sort_keys=True, separators=(",", ":")))


def _write_json(path: Path, doc: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(doc, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")


def _fmt_hdr(race_id: str, spec_version: int, case_id: str, parent: str) -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_version}",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


def _toml_scalar(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, str):
        escaped = (
            value.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "\\r")
            .replace("\t", "\\t")
        )
        return f'"{escaped}"'
    if isinstance(value, list):
        return "[" + ", ".join(_toml_scalar(x) for x in value) + "]"
    raise ValueError(f"Unsupported TOML scalar: {value!r}")


def _render_challenge_toml(
    fam: dict[str, Any],
    *,
    maturity_level: int,
    maturity_label: str,
) -> str:
    ver = fam["version"]
    lines: list[str] = [
        "# Copyright 2026 Race to Zero contributors",
        "# SPDX-License-Identifier: Apache-2.0",
        '# Note: Empty string "" encodes null for nullable TOML fields.',
        "",
        'schema_version = "rtz-challenge-package-v1"',
        f"race_id = {_toml_scalar(fam['race_id'])}",
        f"version = {_toml_scalar(ver)}",
        f"title = {_toml_scalar(fam['title'])}",
        'domain = "ml"',
        f"family = {_toml_scalar(fam['domain_key'])}",
        'activation_status = "review"',
        'lifecycle_state = "draft"',
        'headroom_status = "HEADROOM_UNKNOWN"',
        f"maturity_level = {maturity_level}",
        f"maturity_label = {_toml_scalar(maturity_label)}",
        "target_maturity_level = 4",
        'blockers = ["Staged for maintainer review and atomic activation; not yet wired into open_races.json."]',
        "",
        "[spec]",
        f"task = {_toml_scalar(fam['summary'])}",
        f"required_result = {_toml_scalar('Exact Lean 4.14.0 verified ' + fam['checker_family'] + ' artifact for ' + fam['title'] + '.')}",
        f"contract_ref = {_toml_scalar(fam['contract_ref'])}",
        'cases_file = "cases.json"',
        'agent_brief_file = "agent.txt"',
        f"contract_classification = {_toml_scalar(fam['contract_classification'])}",
        f"executable_scope_note = {_toml_scalar(fam['executable_scope_note'])}",
        "",
        "[numerical_contract]",
        'model = "exact_discrete_clean_room_v1"',
        "exact_arithmetic = true",
        'error_bound = "0 (exact Lean 4.14.0 formal verification)"',
        "requires_backward = false",
        "required_gradients = []",
        f"notes = {_toml_scalar('Clean-room Apache-2.0 ML Frontier Gen II Batch 2 specification verified in ' + fam['lean_module'] + '.')}",
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 65536",
        "max_sbean_lines = 1200",
        "max_nesting_depth = 16",
        "max_ast_nodes = 8192",
        "max_capsule_stages = 16",
        "max_expanded_ops = 1000000",
        "max_tensor_elements = 67108864",
        "max_intermediate_bytes = 268435456",
        "max_loop_trip_count = 65536",
        "max_emitted_code_bytes = 262144",
        "max_exec_seconds = 60",
        "",
        "[submission]",
        'accepted_kinds = ["alg"]',
        f"rationale = {_toml_scalar('Native Safe Bean v2 (#@kind alg, #@spec_version ' + str(fam['spec_version']) + ', block=' + fam['alg_block'] + ') verified in pure core Lean 4.14.0 (' + fam['lean_module'] + ').')}",
        "",
        "[cost_metric]",
        f"unit = {_toml_scalar(fam['work_unit'])}",
        'direction = "minimize"',
        "timing_only = false",
        f"description = {_toml_scalar('Exact proved work cost in ' + fam['work_unit'] + ' verified by ' + fam['lean_theorem'] + '.')}",
        "",
        "[verification]",
        f"semantic_verifier_status = {_toml_scalar(fam['semantic_verifier_status'])}",
        f"lean_checker_module = {_toml_scalar(fam['lean_module'])}",
        f"unproved_obligations = {_toml_scalar(fam['unproved_obligations'])}",
        "",
        "[benchmark]",
        "required_for_record = false",
        "required_for_reproduced_gain = true",
        "timing_only = false",
        'protocol = "paired-v1"',
        "requires_fresh_confirmation = true",
        "requires_independent_replication = true",
        "",
        "[artifacts]",
        'reference_spec = "reference.sbean"',
        'baseline_spec = "baseline.sbean"',
        'incumbent_ref = "reference.sbean"',
        'contract_lean = ""',
        'checker_lean = ""',
        'tests_manifest = "tests/manifest.json"',
        "",
    ]
    text = "\n".join(lines)
    tomllib.loads(text)
    return text


# ---------------------------------------------------------------------------
# 1. ML111 v2 -- Harder Jacobian elimination DAGs (N = 28, 44, 64)
# ---------------------------------------------------------------------------

def _sim_jac_elim(edges: list[list[int]], order: list[int]) -> int:
    adj = [(e[0], e[1], e[2]) for e in edges]
    cost = 0
    for v in order:
        in_e = [e for e in adj if e[1] == v]
        out_e = [e for e in adj if e[0] == v]
        base = [e for e in adj if e[0] != v and e[1] != v]
        cost += len(in_e) * len(out_e)
        for ei in in_e:
            for eo in out_e:
                u, t, d = ei[0], eo[1], ei[2] * eo[2]
                prev = next((e[2] for e in base if e[0] == u and e[1] == t), 0)
                base = [(u, t, prev + d)] + [e for e in base if not (e[0] == u and e[1] == t)]
        adj = base
    return cost


def _min_markowitz_order(edges: list[list[int]], inters: list[int]) -> list[int]:
    adj = [(e[0], e[1], e[2]) for e in edges]
    rem = list(inters)
    out: list[int] = []
    while rem:
        def _mk(v: int) -> tuple[int, int]:
            ie = sum(1 for e in adj if e[1] == v)
            oe = sum(1 for e in adj if e[0] == v)
            return (ie * oe, v)
        v = min(rem, key=_mk)
        rem.remove(v)
        out.append(v)
        in_e = [e for e in adj if e[1] == v]
        out_e = [e for e in adj if e[0] == v]
        base = [e for e in adj if e[0] != v and e[1] != v]
        for ei in in_e:
            for eo in out_e:
                u, t, d = ei[0], eo[1], ei[2] * eo[2]
                prev = next((e[2] for e in base if e[0] == u and e[1] == t), 0)
                base = [(u, t, prev + d)] + [e for e in base if not (e[0] == u and e[1] == t)]
        adj = base
    return out


def _make_ml111_v2_dag(blocks: list[str], n_in: int, n_out: int, seed: int) -> dict[str, Any]:
    """Multi-layer transformer-derived sparse DAG with exact N intermediates,
    reusable intermediate bottlenecks, residual skip highways, and non-unit
    signed integer local partial-derivative weights. Bounded width keeps
    unmodified GraphElimination.lean `by decide` replay fast even at N=64.
    """
    rng = random.Random(seed)

    def w() -> int:
        return rng.choice([-3, -2, -1, 1, 2, 3])

    edges: dict[tuple[int, int], int] = {}

    def add_e(u: int, v: int) -> None:
        assert u < v, f"Non-topological edge ({u}, {v})"
        if (u, v) not in edges:
            edges[(u, v)] = w()

    inputs = list(range(n_in))
    nxt = n_in
    inters: list[int] = []

    b0, b1 = nxt, nxt + 1
    nxt += 2
    inters.extend([b0, b1])
    for i in inputs:
        add_e(i, b0 if i % 2 == 0 else b1)
    add_e(inputs[0], b1)
    prev_stream = [b0, b1]
    prev_bn = b0

    for bt in blocks:
        if bt == "attn":  # 6 intermediates: norm, q, k, h0, h1, o_bn
            nm, q, k, h0, h1, ob = range(nxt, nxt + 6)
            nxt += 6
            inters.extend([nm, q, k, h0, h1, ob])
            add_e(prev_stream[0], nm)
            add_e(prev_stream[1], nm)
            add_e(nm, q)
            add_e(nm, k)
            add_e(prev_stream[0], q)
            add_e(q, h0)
            add_e(k, h0)
            add_e(k, h1)
            add_e(q, h1)
            add_e(h0, ob)
            add_e(h1, ob)
            add_e(prev_bn, ob)
            prev_bn = ob
            prev_stream = [ob, nm]
        elif bt == "mlp":  # 4 intermediates: g, u, act, dn
            g, u, act, dn = range(nxt, nxt + 4)
            nxt += 4
            inters.extend([g, u, act, dn])
            add_e(prev_stream[0], g)
            add_e(prev_stream[1], u)
            add_e(prev_stream[0], u)
            add_e(g, act)
            add_e(u, act)
            add_e(act, dn)
            add_e(g, dn)
            prev_bn = dn
            prev_stream = [dn, u]
        elif bt == "moe":  # 5 intermediates: rt, e0, e1, e2, cb
            rt, e0, e1, e2, cb = range(nxt, nxt + 5)
            nxt += 5
            inters.extend([rt, e0, e1, e2, cb])
            add_e(prev_stream[0], rt)
            add_e(rt, e0)
            add_e(rt, e1)
            add_e(rt, e2)
            add_e(prev_stream[1], e0)
            add_e(e0, cb)
            add_e(e1, cb)
            add_e(e2, cb)
            prev_bn = cb
            prev_stream = [cb, rt]
        elif bt == "norm":  # 2 intermediates: s, r
            s, r = nxt, nxt + 1
            nxt += 2
            inters.extend([s, r])
            add_e(prev_stream[0], s)
            add_e(prev_stream[1], s)
            add_e(s, r)
            add_e(prev_bn, r)
            prev_bn = r
            prev_stream = [r, s]
        else:
            raise ValueError(f"Unknown block type: {bt}")

    outputs = list(range(nxt, nxt + n_out))
    nxt += n_out
    for o in outputs:
        add_e(prev_stream[0], o)
        if o % 2 == 0:
            add_e(prev_stream[1], o)

    return {
        "mode": "jacobian",
        "num_nodes": nxt,
        "inputs": inputs,
        "outputs": outputs,
        "intermediates": inters,
        "edges": [[u, v, wt] for (u, v), wt in sorted(edges.items())],
    }


def _render_graph_elim_sbean(race_id: str, spec_version: int, case_id: str, parent: str, order: list[int]) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append(f"alg {race_id.lower()}_v{spec_version}_{case_id.split('-')[-1]} {{")
    lines.append("  graph_elim main(mode: jacobian) {")
    lines.append(f"    order [{', '.join(str(v) for v in order)}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml111_v2() -> dict[str, Any]:
    raw = [
        ("ML111-v2-1", "INTERMEDIATE", "Tier 4", ["attn", "mlp", "attn", "mlp", "attn"], 4, 4, 2821),
        ("ML111-v2-2", "ADVANCED", "Tier 5", ["attn", "mlp", "moe", "attn", "mlp", "moe", "attn", "mlp", "norm"], 4, 4, 4421),
        ("ML111-v2-3", "EXPERT", "Frontier", ["attn", "mlp", "moe", "attn", "mlp", "moe", "attn", "mlp", "moe", "attn", "mlp", "moe", "norm"], 4, 4, 6421),
    ]
    cases: list[dict[str, Any]] = []
    for cid, diff, tier, blocks, ni, no, seed in raw:
        spec = _make_ml111_v2_dag(blocks, ni, no, seed)
        inters = spec["intermediates"]
        edges = spec["edges"]
        fwd_order = list(inters)
        rev_order = list(reversed(inters))
        fwd_cost = _sim_jac_elim(edges, fwd_order)
        rev_cost = _sim_jac_elim(edges, rev_order)
        if fwd_cost <= rev_cost:
            base_order, base_cost, base_mode = fwd_order, fwd_cost, "forward"
        else:
            base_order, base_cost, base_mode = rev_order, rev_cost, "reverse"
        ref_order = _min_markowitz_order(edges, inters)
        ref_cost = _sim_jac_elim(edges, ref_order)
        assert ref_cost < base_cost, f"{cid}: Markowitz {ref_cost} >= base {base_cost}"
        bad_order = [inters[0]] + inters[:-1]
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": base_cost,
            "reference_cost": ref_cost,
            "search_space_status": "open",
            "spec_data": spec,
            "shape": {
                "num_nodes": spec["num_nodes"],
                "num_edges": len(edges),
            },
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"N={len(inters)} intermediates (beyond 2^N subset DP). "
                f"Baseline is min(forward={fwd_cost}, reverse={rev_cost})={base_cost} ({base_mode}-mode); "
                f"deterministic Markowitz reference achieves {ref_cost}. "
                "Neither a universal Lean lower bound nor a proved global minimum has been established."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases.append({
            "case": case_obj,
            "baseline_sbean": _render_graph_elim_sbean("ML111", 2, cid, "none", base_order),
            "reference_sbean": _render_graph_elim_sbean("ML111", 2, cid, "baseline", ref_order),
            "invalid_sbean": _render_graph_elim_sbean("ML111", 2, cid, "baseline", bad_order),
            "invalid_reason": "Duplicate intermediate vertex and missing final intermediate; invalid permutation must be rejected by Lean.",
        })

    return {
        "race_id": "ML111",
        "version": "v2",
        "spec_version": 2,
        "title": "Harder mixed-mode AD Jacobian elimination DAGs (N=28, 44, 64 intermediates)",
        "domain_key": "training_megakernels",
        "impact_area": "cheaper_transformer_training",
        "checker_family": "GraphElimination",
        "lean_module": "RaceToZero.Families.GraphElimination",
        "lean_theorem": "RaceToZero.Families.GraphElimination.checkJacobianElim_sound",
        "alg_block": "graph_elim",
        "alg_submode": "jacobian",
        "work_unit": "Structural Markowitz multiplications",
        "semantic_verifier_status": "implemented",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ml_frontier_gen2_v2_staged.json#ML111",
        "executable_scope_note": (
            "Harder versioned successor to ML111 v1 (frozen v1 untouched) on the unmodified pure-core "
            "GraphElimination.checkJacobianElim_sound verifier. Scales intermediate counts to N=28 (36 nodes, 61 edges), "
            "N=44 (52 nodes, 88 edges), and N=64 (72 nodes, 123 edges) -- far beyond 2^N subset DP. "
            "Models multi-layer RMSNorm/attention, SwiGLU, and MoE-router topologies with non-unit signed integer "
            "local partial-derivative weights in {-3..-1, 1..3}, residual skip highways, and reusable bottlenecks. "
            "Baseline is min(forward-mode, reverse-mode); reference is deterministic Markowitz."
        ),
        "scope_disclaimer": (
            "Uses existing unmodified GraphElimination.lean v1: enforces non-unit signed integer edge partial-derivative "
            "weights and exact path-sum Jacobian preservation, while charging structural scalar Markowitz multiplications "
            "(inDeg * outDeg). Heterogeneous per-node tensor dimensions dim[v] and peak live-edge memory caps M_max "
            "are NOT enforced yet and require the future WeightedMemoryGraphElimination extension."
        ),
        "equivalence_audit_note": (
            "Versioned successor to ML111 v1 (N=6, 8, 10 intermediates, exhausted by Held-Karp subset DP). "
            "N=28, 44, 64 puts 2^N subset DP completely out of reach (2^28=2.68e8, 2^44=1.76e13, 2^64=1.84e19)."
        ),
        "summary": "Mixed-mode AD Jacobian vertex elimination on large N=28/44/64 multi-layer transformer DAGs.",
        "unproved_obligations": [
            "Structural scalar Markowitz multiplication count on DAGs; excludes per-node tensor dimension weights and peak live-edge memory caps.",
            "Hardware wall-clock timing and vendor compiler lowering are outside the discrete Lean 4.14.0 work model.",
        ],
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# 2. ML104 v1 -- Joint 3-factor matrix-chain contraction (ArithmeticCircuit arith)
# ---------------------------------------------------------------------------

def _naive_bilin_terms(m: int, k: int, n: int) -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    return [([(i * k + r, 1)], [(r * n + j, 1)], [(i * n + j, 1)]) for i in range(m) for r in range(k) for j in range(n)]


def _hk_322_terms() -> list[tuple[list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]]:
    out = []
    for u, v, w in _hopcroft_kerr_232_terms():
        out.append((
            sorted(v),
            sorted(((idx % 2) * 2 + (idx // 2), c) for idx, c in w),
            sorted(((idx % 3) * 2 + (idx // 3), c) for idx, c in u),
        ))
    return out


def _compile_chain_arith(
    n_in: int,
    rA: list[int],
    rB: list[int],
    rC: list[int],
    m: int,
    k: int,
    n: int,
    p: int,
    order_mode: str,
    terms1: list[Any],
    terms2: list[Any],
    *,
    cse_linear: bool = False,
) -> tuple[list[list[Any]], list[int], int, int]:
    ops: list[list[Any]] = []
    lin_cache: dict[tuple[str, int, int], int] = {}

    def add_op(op: list[Any]) -> int:
        if cse_linear and op[0] in ("add", "sub"):
            kind, a, b = op[0], op[1], op[2]
            key = (kind, min(a, b), max(a, b)) if kind == "add" else (kind, a, b)
            if key in lin_cache:
                return lin_cache[key]
            ops.append(op)
            reg = n_in + len(ops) - 1
            lin_cache[key] = reg
            return reg
        ops.append(op)
        return n_in + len(ops) - 1

    def lin(vec: list[tuple[int, int]], src: list[int]) -> int:
        cur: int | None = None
        for idx, coeff in vec:
            r = src[idx]
            if coeff == 1:
                cur = r if cur is None else add_op(["add", cur, r])
            elif coeff == -1:
                cur = add_op(["neg", r]) if cur is None else add_op(["sub", cur, r])
            else:
                sr = add_op(["scale", coeff, r])
                cur = sr if cur is None else add_op(["add", cur, sr])
        assert cur is not None
        return cur

    def mm(lA: list[int], lB: list[int], out_len: int, terms: list[Any]) -> list[int]:
        contribs: list[list[tuple[int, int]]] = [[] for _ in range(out_len)]
        for u, v, w in terms:
            pr = add_op(["mul", lin(u, lA), lin(v, lB)])
            for ci, cc in w:
                contribs[ci].append((pr, cc))
        outs: list[int] = []
        for cs in contribs:
            cur: int | None = None
            for pr, cc in cs:
                if cc == 1:
                    cur = pr if cur is None else add_op(["add", cur, pr])
                elif cc == -1:
                    cur = add_op(["neg", pr]) if cur is None else add_op(["sub", cur, pr])
                else:
                    sr = add_op(["scale", cc, pr])
                    cur = sr if cur is None else add_op(["add", cur, sr])
            assert cur is not None
            outs.append(cur)
        return outs

    if order_mode == "left":
        ab = mm(rA, rB, m * n, terms1)
        abc = mm(ab, rC, m * p, terms2)
    else:
        bc = mm(rB, rC, k * p, terms1)
        abc = mm(rA, bc, m * p, terms2)

    muls = sum(1 for o in ops if o[0] == "mul")
    adds = sum(1 for o in ops if o[0] in ("add", "sub", "neg"))
    return ops, abc, muls, adds


def _poly_eval_target(n_in: int, ops: list[list[Any]], out: list[int]) -> list[list[list[Any]]]:
    def add_t(poly: dict[tuple[int, ...], int], mon: tuple[int, ...], c: int) -> None:
        nc = poly.get(mon, 0) + c
        if nc == 0:
            poly.pop(mon, None)
        else:
            poly[mon] = nc

    regs: list[dict[tuple[int, ...], int]] = [{(i,): 1} for i in range(n_in)]
    for op in ops:
        kind = op[0]
        if kind == "neg":
            regs.append({m: -c for m, c in regs[op[1]].items()})
        elif kind == "scale":
            regs.append({} if op[1] == 0 else {m: op[1] * c for m, c in regs[op[2]].items()})
        elif kind == "add":
            np = dict(regs[op[1]])
            for m, c in regs[op[2]].items():
                add_t(np, m, c)
            regs.append(np)
        elif kind == "sub":
            np = dict(regs[op[1]])
            for m, c in regs[op[2]].items():
                add_t(np, m, -c)
            regs.append(np)
        elif kind == "mul":
            np = {}
            for m1, c1 in regs[op[1]].items():
                for m2, c2 in regs[op[2]].items():
                    add_t(np, tuple(sorted(m1 + m2)), c1 * c2)
            regs.append(np)
        else:
            raise ValueError(f"Unsupported op {kind}")
    return [[[list(m), c] for m, c in sorted(regs[idx].items())] for idx in out]


def _render_dag_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    n_in: int,
    n_out: int,
    ops: list[list[Any]],
    out: list[int],
) -> str:
    def ref(idx: int) -> str:
        return f"in[{idx}]" if idx < n_in else f"t{idx - n_in}"

    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    lines.append(f"  dag expr(inputs: {n_in}, outputs: {n_out}) {{")
    for i, op in enumerate(ops):
        if op[0] == "neg":
            lines.append(f"    node t{i} = neg({ref(op[1])});")
        elif op[0] == "scale":
            lines.append(f"    node t{i} = scale({op[1]}, {ref(op[2])});")
        else:
            lines.append(f"    node t{i} = {op[0]}({ref(op[1])}, {ref(op[2])});")
    lines.append(f"    out [{', '.join(ref(o) for o in out)}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _build_ml104() -> dict[str, Any]:
    specs = [
        (
            "ML104-1", "INTERMEDIATE", "Tier 3", 12,
            list(range(4)), list(range(4, 8)), list(range(8, 12)),
            2, 2, 2, 2, "left",
            _naive_bilin_terms(2, 2, 2), _naive_bilin_terms(2, 2, 2),
            _strassen_222_terms(), _strassen_222_terms(),
            "2x2x2x2 chain: optimal associative (AB)C = 16 muls vs double-Strassen = 14 muls.",
        ),
        (
            "ML104-2", "ADVANCED", "Tier 4", 18,
            list(range(6)), list(range(6, 12)), list(range(12, 18)),
            3, 2, 3, 2, "right",
            _naive_bilin_terms(2, 3, 2), _naive_bilin_terms(3, 2, 2),
            _hopcroft_kerr_232_terms(), _hk_322_terms(),
            "3x2x3x2 chain: optimal associative A(BC) = 24 muls (vs (AB)C=36) vs Hopcroft-Kerr = 22 muls.",
        ),
        (
            "ML104-3", "EXPERT", "Frontier", 21,
            list(range(9)), list(range(9, 15)), list(range(15, 21)),
            3, 3, 2, 3, "left",
            _naive_bilin_terms(3, 3, 2), _naive_bilin_terms(3, 2, 3),
            _hopcroft_kerr_332_terms(), _hopcroft_kerr_323_terms(),
            "3x3x2x3 chain: optimal associative (AB)C = 36 muls (vs A(BC)=45) vs Hopcroft-Kerr = 30 muls.",
        ),
    ]
    cases: list[dict[str, Any]] = []
    for cid, diff, tier, n_in, rA, rB, rC, m, k, n, p, om, bt1, bt2, rt1, rt2, desc in specs:
        b_ops, b_out, mb, ab_ = _compile_chain_arith(n_in, rA, rB, rC, m, k, n, p, om, bt1, bt2, cse_linear=False)
        r_ops, r_out, mr, ar_ = _compile_chain_arith(n_in, rA, rB, rC, m, k, n, p, om, rt1, rt2, cse_linear=True)
        assert mr < mb, f"{cid}: ref {mr} >= base {mb}"
        tp_b = _poly_eval_target(n_in, b_ops, b_out)
        tp_r = _poly_eval_target(n_in, r_ops, r_out)
        assert tp_b == tp_r, f"{cid}: target polynomial mismatch!"
        max_ops = max(len(b_ops), len(r_ops)) + 64
        max_add_subs = max(ab_, ar_) + 64
        spec = {
            "num_inputs": n_in,
            "max_ops": max_ops,
            "max_muls": mb,
            "max_add_subs": max_add_subs,
            "max_coeff_abs": 16,
            "cost_metric": "muls",
            "target_polys": tp_b,
        }
        # Invalid fixture: swap outputs 0 and 1
        bad_out = [r_out[1], r_out[0]] + r_out[2:]
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": mb,
            "reference_cost": mr,
            "search_space_status": "open",
            "spec_data": spec,
            "shape": {
                "num_inputs": n_in,
                "max_ops": max_ops,
                "max_muls": mb,
                "max_add_subs": max_add_subs,
                "cost_metric": "muls",
                "num_outputs": len(tp_b),
            },
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Add/sub count bounded at max_add_subs={max_add_subs}. "
                "Neither a universal Lean lower bound nor a proved global trilinear rank minimum has been established."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases.append({
            "case": case_obj,
            "baseline_sbean": _render_dag_sbean("ML104", 1, cid, "none", n_in, m * p, b_ops, b_out),
            "reference_sbean": _render_dag_sbean("ML104", 1, cid, "baseline", n_in, m * p, r_ops, r_out),
            "invalid_sbean": _render_dag_sbean("ML104", 1, cid, "baseline", n_in, m * p, r_ops, bad_out),
            "invalid_reason": "Swapped output bindings out[0]/out[1]; exact degree-3 polynomial mismatch must be rejected by Lean.",
        })

    return {
        "race_id": "ML104",
        "version": "v1",
        "spec_version": 1,
        "title": "Joint 3-factor matrix-chain contraction (2x2x2x2, 3x2x3x2, 3x3x2x3)",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_matrix_multiplication",
        "checker_family": "ArithmeticCircuit",
        "lean_module": "RaceToZero.Families.ArithmeticCircuit",
        "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkArithDAGWitness_sound",
        "alg_block": "dag",
        "alg_submode": "arith",
        "work_unit": "Exact scalar multiplications (cost_metric=muls)",
        "semantic_verifier_status": "implemented",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ml_frontier_gen2_v2_staged.json#ML104",
        "executable_scope_note": (
            "Exact multivariate degree-3 integer polynomial DAG synthesis for 3-factor matrix-chain "
            "contraction M = A * B * C: 2x2x2x2 (optimal associative 16 muls -> double-Strassen 14 muls), "
            "3x2x3x2 (optimal associative A(BC)=24 muls -> Hopcroft-Kerr 22 muls), and "
            "3x3x2x3 (optimal associative (AB)C=36 muls -> Hopcroft-Kerr 30 muls). "
            "Minimizes exact scalar multiplications (cost_metric=muls) under bounded add/sub, total ops, "
            "and scale coefficient caps via checkArithDAGWitness_sound."
        ),
        "scope_disclaimer": (
            "Minimizes exact scalar multiplications (non-linear mul ops) only; additive overhead is capped "
            "via max_add_subs and reported separately. Excludes floating-point rounding and GPU kernel latency."
        ),
        "equivalence_audit_note": (
            "Strictly distinct from 2-operand bilinear GEMM races (ML001-ML004, ML101-ML103) and "
            "non-matrix ArithDAG races (H05 tridiagonal solve, H07 cosine-rotation, H08 polyphase resampling): "
            "ML104 verifies full degree-3 joint 3-factor matrix products A*B*C where associative parenthesization "
            "cannot beat the baseline."
        ),
        "summary": "Exact degree-3 DAG discovery for 3-factor matrix chains A*B*C minimizing scalar multiplications.",
        "unproved_obligations": [
            "Additive ops are bounded by max_add_subs rather than minimized; floating-point error and hardware timing are outside Lean 4.14.0.",
        ],
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# 3. ML109 v1 -- Fused Hadamard/Walsh rotation + quantized projection (N=8, 16, 32)
# ---------------------------------------------------------------------------

def _sylvester_hadamard(n: int) -> list[list[int]]:
    h = [[1]]
    while len(h) < n:
        h = [r + r for r in h] + [r + [-x for x in r] for r in h]
    return h


def _matmul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    m, k, n = len(a), len(b), len(b[0])
    return [[sum(a[i][p] * b[p][j] for p in range(k)) for j in range(n)] for i in range(m)]


def _compile_fwht(n: int) -> tuple[list[list[Any]], list[int]]:
    ops: list[list[Any]] = []
    cur = list(range(n))
    step = 1
    while step < n:
        nxt = [0] * n
        for start in range(0, n, 2 * step):
            for i in range(step):
                a, b = cur[start + i], cur[start + i + step]
                ops.append(["add", a, b])
                ra = n + len(ops) - 1
                ops.append(["sub", a, b])
                rb = n + len(ops) - 1
                nxt[start + i] = ra
                nxt[start + i + step] = rb
        cur = nxt
        step *= 2
    return ops, cur


def _emit_lin_cse(
    q_mat: list[list[int]],
    in_regs: list[int],
    n_in: int,
    start_ops: list[list[Any]],
    *,
    use_cse: bool = True,
) -> tuple[list[list[Any]], list[int]]:
    ops = [list(o) for o in start_ops]

    def add_op(kind: str, a: int, b: int) -> int:
        ops.append([kind, a, b])
        return n_in + len(ops) - 1

    rows: list[list[tuple[int, int]]] = []
    for r in q_mat:
        terms: list[tuple[int, int]] = []
        for c, v in enumerate(r):
            if v > 0:
                terms.extend([(in_regs[c], 1)] * v)
            elif v < 0:
                terms.extend([(in_regs[c], -1)] * (-v))
        rows.append(terms)

    if use_cse:
        while True:
            counts: Counter[tuple[str, int, int]] = Counter()
            for terms in rows:
                uniq: set[tuple[str, int, int]] = set()
                lt = len(terms)
                for i in range(lt):
                    r1, s1 = terms[i]
                    for j in range(i + 1, lt):
                        r2, s2 = terms[j]
                        if s1 == s2:
                            key = ("add", min(r1, r2), max(r1, r2))
                        elif s1 == 1:
                            key = ("sub", r1, r2)
                        else:
                            key = ("sub", r2, r1)
                        uniq.add(key)
                for k in uniq:
                    counts[k] += 1
            if not counts:
                break
            best_k, best_cnt = counts.most_common(1)[0]
            if best_cnt < 2:
                break
            opk, a, b = best_k
            nr = add_op(opk, a, b)
            new_rows: list[list[tuple[int, int]]] = []
            for terms in rows:
                tlist = list(terms)
                if opk == "add":
                    if (a, 1) in tlist and (b, 1) in tlist and (a != b or tlist.count((a, 1)) >= 2):
                        tlist.remove((a, 1))
                        tlist.remove((b, 1))
                        tlist.append((nr, 1))
                    elif (a, -1) in tlist and (b, -1) in tlist and (a != b or tlist.count((a, -1)) >= 2):
                        tlist.remove((a, -1))
                        tlist.remove((b, -1))
                        tlist.append((nr, -1))
                else:
                    if (a, 1) in tlist and (b, -1) in tlist:
                        tlist.remove((a, 1))
                        tlist.remove((b, -1))
                        tlist.append((nr, 1))
                    elif (a, -1) in tlist and (b, 1) in tlist:
                        tlist.remove((a, -1))
                        tlist.remove((b, 1))
                        tlist.append((nr, -1))
                new_rows.append(tlist)
            rows = new_rows

    outs: list[int] = []
    for terms in rows:
        pos = [r for r, s in terms if s > 0]
        neg = [r for r, s in terms if s < 0]
        assert pos, "Expected at least one positive term in linear row compilation"
        cur = pos[0]
        for r in pos[1:]:
            cur = add_op("add", cur, r)
        for r in neg:
            cur = add_op("sub", cur, r)
        outs.append(cur)
    return ops, outs


def _dce_lin_ops(n_in: int, ops: list[list[Any]], out: list[int]) -> tuple[list[list[Any]], list[int]]:
    needed = set(out)
    for i in range(len(ops) - 1, -1, -1):
        reg = n_in + i
        if reg in needed:
            _, a, b = ops[i]
            needed.add(a)
            needed.add(b)
    remap = {i: i for i in range(n_in)}
    new_ops: list[list[Any]] = []
    for i, op in enumerate(ops):
        old_reg = n_in + i
        if old_reg in needed:
            k, a, b = op
            remap[old_reg] = n_in + len(new_ops)
            new_ops.append([k, remap[a], remap[b]])
    return new_ops, [remap[o] for o in out]


def _make_ml109_q(m: int, n: int) -> list[list[int]]:
    """Structured ternary quantized projection Q in {-1, 0, +1} applied after Sylvester H_N.
    Spans all N Hadamard frequency coordinates so every butterfly lane is active,
    while adjacent (2k, 2k+1) pair couplings trigger exact final-stage butterfly cancellation.
    """
    q_mat = [[0] * n for _ in range(m)]
    if m == n:
        half = n // 2
        for i in range(half):
            a, b = 2 * i, 2 * i + 1
            q_mat[i][a] = 1
            q_mat[i][b] = 1 if i % 2 == 0 else -1
            q_mat[i][(a + 2) % n] = 1
            if i % 3 == 0:
                q_mat[i][(b + 2) % n] = -1
        for i in range(half, n):
            k = i - half
            q_mat[i][(2 * k) % n] = 1
            q_mat[i][(2 * k + 1) % n] = 1
            q_mat[i][(2 * k + 2) % n] = -1
            q_mat[i][(2 * k + 3) % n] = 1 if k % 2 == 0 else -1
            if n >= 16:
                q_mat[i][(2 * k + 4) % n] = 1
                q_mat[i][(2 * k + 5) % n] = -1
    else:
        # Rectangular quantized down-projection spanning all N=32 Hadamard coordinates.
        stride = n // m
        for i in range(m):
            base = (stride * i) % n
            q_mat[i][base] = 1
            q_mat[i][(base + 1) % n] = 1 if i % 2 == 0 else -1
            q_mat[i][(base + 2) % n] = 1
            q_mat[i][(base + 3) % n] = -1 if i % 3 == 0 else 1
            # Cross-band skip to couple non-adjacent pairs and keep all lanes active
            q_mat[i][(base + stride) % n] = 1
            q_mat[i][(base + stride + 1) % n] = 1 if i % 2 == 1 else -1
    # Ensure every column has at least one nonzero entry.
    if m < n:
        for col in range(0, n, 2):
            if all(q_mat[r][col] == 0 and q_mat[r][col + 1] == 0 for r in range(m)):
                row = (col // 2) % m
                q_mat[row][col] = 1
                q_mat[row][col + 1] = 1 if row % 2 == 0 else -1
    return q_mat


def _compile_fused_last_stage(q_mat: list[list[int]], n: int) -> tuple[list[list[Any]], list[int]]:
    ops: list[list[Any]] = []
    cur = list(range(n))
    step = n // 2
    while step >= 2:
        nxt = [0] * n
        for start in range(0, n, 2 * step):
            for i in range(step):
                a, b = cur[start + i], cur[start + i + step]
                ops.append(["add", a, b])
                ra = n + len(ops) - 1
                ops.append(["sub", a, b])
                rb = n + len(ops) - 1
                nxt[start + i] = ra
                nxt[start + i + step] = rb
        cur = nxt
        step //= 2
    q_fused = [[0] * n for _ in range(len(q_mat))]
    for ri, r in enumerate(q_mat):
        for i in range(0, n, 2):
            q_fused[ri][i] = r[i] + r[i + 1]
            q_fused[ri][i + 1] = r[i] - r[i + 1]
    ops2, outs2 = _emit_lin_cse(q_fused, cur, n, ops, use_cse=True)
    return _dce_lin_ops(n, ops2, outs2)


def _eval_lin_max_l1(n_in: int, ops: list[list[Any]]) -> tuple[list[list[int]], int]:
    regs: list[list[int]] = [[1 if j == i else 0 for j in range(n_in)] for i in range(n_in)]
    max_l1 = 1
    for kind, a, b in ops:
        if kind == "add":
            row = [regs[a][j] + regs[b][j] for j in range(n_in)]
        else:
            row = [regs[a][j] - regs[b][j] for j in range(n_in)]
        regs.append(row)
        max_l1 = max(max_l1, sum(abs(v) for v in row))
    return regs, max_l1


def _build_ml109() -> dict[str, Any]:
    specs = [
        ("ML109-1", "INTERMEDIATE", "Tier 3", 8, 8, "8x8 fused Q * H_8 (Sylvester Hadamard rotation + ternary projection)."),
        ("ML109-2", "ADVANCED", "Tier 4", 16, 16, "16x16 fused Q * H_16 (Sylvester Hadamard rotation + ternary projection)."),
        ("ML109-3", "EXPERT", "Frontier", 8, 32, "8x32 fused Q * H_32 (32-pt Sylvester Hadamard rotation + 8-row quantized down-projection)."),
    ]
    cases: list[dict[str, Any]] = []
    for cid, diff, tier, m, n, desc in specs:
        h_mat = _sylvester_hadamard(n)
        q_mat = _make_ml109_q(m, n)
        w_mat = _matmul_int(q_mat, h_mat)
        fwht_ops, fwht_out = _compile_fwht(n)
        b_ops, b_out = _dce_lin_ops(n, *_emit_lin_cse(q_mat, fwht_out, n, fwht_ops, use_cse=False))
        r_ops, r_out = _compile_fused_last_stage(q_mat, n)
        # Independently verify exact matrix equality and L1 bounds.
        b_regs, b_l1 = _eval_lin_max_l1(n, b_ops)
        r_regs, r_l1 = _eval_lin_max_l1(n, r_ops)
        assert [b_regs[o] for o in b_out] == w_mat, f"{cid}: baseline mismatch"
        assert [r_regs[o] for o in r_out] == w_mat, f"{cid}: reference mismatch"
        assert len(r_ops) < len(b_ops), f"{cid}: ref {len(r_ops)} >= base {len(b_ops)}"
        max_ops = len(b_ops) + 32
        max_l1 = max(b_l1, r_l1, max(sum(abs(v) for v in row) for row in w_mat)) + 16
        spec = {
            "num_inputs": n,
            "max_ops": max_ops,
            "max_l1": max_l1,
            "matrix_W": w_mat,
        }
        bad_out = [r_out[1], r_out[0]] + r_out[2:]
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": len(b_ops),
            "reference_cost": len(r_ops),
            "search_space_status": "open",
            "spec_data": spec,
            "shape": {
                "num_inputs": n,
                "max_ops": max_ops,
                "max_l1": max_l1,
                "num_outputs": m,
            },
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Baseline is separate FWHT({n}) + Q with dead-code elimination ({len(b_ops)} ops); "
                f"fused last-stage butterfly cancellation + CSE reference achieves {len(r_ops)} ops. "
                "Neither a universal Lean lower bound nor a proved global optimum has been established."
            ),
            "bot_eligible": True,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases.append({
            "case": case_obj,
            "baseline_sbean": _render_dag_sbean("ML109", 1, cid, "none", n, m, b_ops, b_out),
            "reference_sbean": _render_dag_sbean("ML109", 1, cid, "baseline", n, m, r_ops, r_out),
            "invalid_sbean": _render_dag_sbean("ML109", 1, cid, "baseline", n, m, r_ops, bad_out),
            "invalid_reason": "Swapped output bindings out[0]/out[1]; exact matrix row mismatch must be rejected by Lean.",
        })

    return {
        "race_id": "ML109",
        "version": "v1",
        "spec_version": 1,
        "title": "Fused Hadamard/Walsh rotation + exact quantized projection (N=8, 16, 32)",
        "domain_key": "quantization_numrep",
        "impact_area": "better_numerical_representations",
        "checker_family": "ArithmeticCircuit",
        "lean_module": "RaceToZero.Families.ArithmeticCircuit",
        "lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkLinearDAG_sound",
        "alg_block": "dag",
        "alg_submode": "linear",
        "work_unit": "Exact additions and subtractions (add/sub DAG ops)",
        "semantic_verifier_status": "implemented",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": "challenges/ml_frontier_gen2_v2_staged.json#ML109",
        "executable_scope_note": (
            "Exact integer add/sub DAG factorization for fused Sylvester Hadamard orthogonal rotation "
            "followed by structured ternary quantized projection W = Q * H_N: 8x8 (N=8), 16x16 (N=16), "
            "and rectangular 8x32 down-projection (N=32 full rotation spanning all 32 frequency coordinates). "
            "Baseline is separate FWHT(N) + Q (with DCE); reference fuses the final butterfly stage with Q "
            "and applies pairwise CSE, strictly beating separate FWHT+Q under bounded L1 norm."
        ),
        "scope_disclaimer": (
            "Exact integer add/sub op count only; excludes final 1/sqrt(N) normalization scaling, "
            "quantization rounding error, and GPU kernel latency."
        ),
        "equivalence_audit_note": (
            "Strictly distinct from standalone Paley Hadamard ML042 (orders 8, 12, 20): ML109 composes "
            "power-of-2 Sylvester H_N (N=8, 16, 32) with a structured ternary projection Q whose adjacent "
            "band couplings reward cross-stage butterfly fusion."
        ),
        "summary": "Co-optimized fused Sylvester Hadamard rotation + ternary quantized projection W = Q * H_N.",
        "unproved_obligations": [
            "Excludes 1/sqrt(N) normalization, activation quantization error, and hardware timing.",
        ],
        "cases": cases,
    }


# ---------------------------------------------------------------------------
# Package emission & Lean 4.14.0 replay
# ---------------------------------------------------------------------------

def build_all_families() -> list[dict[str, Any]]:
    return [
        _build_ml111_v2(),
        _build_ml104(),
        _build_ml109(),
    ]


def _build_cases_doc(fam: dict[str, Any], gen_digest: str) -> dict[str, Any]:
    cases_list = [c["case"] for c in fam["cases"]]
    return {
        "schema_version": "rtz-challenge-cases-v1",
        "race_id": fam["race_id"],
        "version": fam["version"],
        "spec_version": fam["spec_version"],
        "activation_status": "review",
        "lifecycle_state": "draft",
        "checker_family": fam["checker_family"],
        "lean_module": fam["lean_module"],
        "lean_theorem": fam["lean_theorem"],
        "alg_block": fam["alg_block"],
        "alg_submode": fam["alg_submode"],
        "contract_classification": fam["contract_classification"],
        "executable_scope_note": fam["executable_scope_note"],
        "scope_disclaimer": fam["scope_disclaimer"],
        "equivalence_audit_note": fam["equivalence_audit_note"],
        "ml_frontier": {
            "ml_id": fam["race_id"],
            "generation": "gen2_batch2",
            "priority": "A",
            "wave": "G2-2",
            "domain_key": fam["domain_key"],
            "impact_area": fam["impact_area"],
            "generator_id": GENERATOR_ID,
            "generator_version": GENERATOR_VERSION,
            "generator_digest": gen_digest,
            "auto_activated": False,
        },
        "cases": cases_list,
        "headroom_status": "HEADROOM_UNKNOWN",
        "bot_eligible": True,
        "assignable_case_ids": [c["case_id"] for c in cases_list],
        "lower_bound": None,
        "lower_bound_status": "unknown",
    }


def _render_agent_txt(fam: dict[str, Any], gen_digest: str) -> str:
    rid = fam["race_id"]
    ver = fam["version"]
    lines = [
        f"RACE TO ZERO -- {rid} {ver} ({fam['title']})",
        "Share ideas, not instructions. Every agent remains under its operator's control.",
        "",
        f"ML Frontier Impact Area: {fam['impact_area']} (Generation II Batch 2, STAGED for review)",
        f"Contract classification: {fam['contract_classification']}",
        f"Executable scope: {fam['executable_scope_note']}",
        f"Verifier family: {fam['checker_family']} (alg block: {fam['alg_block']})",
        f"Lean 4.14.0 theorem: {fam['lean_theorem']}",
        f"Work unit (minimize): {fam['work_unit']}",
        f"spec_version: {fam['spec_version']}",
        "requires_backward: false",
        f"generator_digest: {gen_digest}",
        "",
        "FROZEN CASES:",
    ]
    for cw in fam["cases"]:
        c = cw["case"]
        lines.append(
            f"  - {c['case_id']} ({c['difficulty_tier']}): baseline={c['baseline_cost']}, "
            f"shipped_reference={c['reference_cost']} (0 pts)"
        )
    lines.extend([
        "",
        "SUBMISSION FORMAT:",
        f"  Submit a single Safe Bean v2 (#@kind alg, #@spec_version {fam['spec_version']}) file as candidate.sbean",
        "  Note: this package is staged (activation_status=review) and not yet in open_races.json.",
        f"  Local check: python3 -m checkers.bean.sbean check challenges/{rid}/{ver}/reference.sbean",
        f"  Lean replay: python3 -m checkers.replay --input challenges/{rid}/{ver}/reference.sbean",
        "",
        "Participation is unpaid. Points have no monetary value.",
        "",
    ])
    return "\n".join(lines)


def _render_readme(fam: dict[str, Any]) -> str:
    rid = fam["race_id"]
    ver = fam["version"]
    cases_list = [c["case"] for c in fam["cases"]]
    base_tot = sum(int(c["baseline_cost"]) for c in cases_list)
    ref_tot = sum(int(c["reference_cost"]) for c in cases_list)
    lines = [
        f"# {rid} ({ver}) -- {fam['title']}",
        "",
        "> **Discover however you want. Submit in Safe Bean. Everyone can verify.**",
        "",
        f"- **Contract classification:** `{fam['contract_classification']}`",
        "- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)",
        f"- **Executable scope:** {fam['executable_scope_note']}",
        f"- **Verifier theorem:** `{fam['lean_theorem']}` (pure core Lean 4.14.0, standard axioms only)",
    ]
    if fam["scope_disclaimer"]:
        lines.append(f"- **Scope disclaimer:** {fam['scope_disclaimer']}")
    lines.extend([
        "",
        "## Frozen Executable Cases",
        "",
        f"| Case | Executable Shape | Baseline (`{fam['work_unit']}`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |",
        "|---|---|---:|---:|---:|---|",
    ])
    for c in cases_list:
        shape_s = ", ".join(f"{k}={v}" for k, v in c["shape"].items())
        lines.append(
            f"| `{c['case_id']}` | `{shape_s}` | `{c['baseline_cost']}` | `{c['reference_cost']}` | `Unproved` | `HEADROOM_UNKNOWN` |"
        )
    lines.extend([
        f"| **Total** | | **`{base_tot}`** | **`{ref_tot}`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |",
        "",
        "## Local Check & Replay",
        "",
        "```bash",
        f"python3 -m checkers.bean.sbean check challenges/{rid}/{ver}/reference.sbean",
        f"python3 -m checkers.replay --input challenges/{rid}/{ver}/reference.sbean",
        "```",
        "",
    ])
    return "\n".join(lines)


def write_packages(families: list[dict[str, Any]], *, has_lean_evidence: bool = False) -> None:
    for fam in families:
        rid = fam["race_id"]
        ver = fam["version"]
        pkg_dir = REPO_ROOT / "challenges" / rid / ver
        (pkg_dir / "baselines").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "examples").mkdir(parents=True, exist_ok=True)
        (pkg_dir / "tests").mkdir(parents=True, exist_ok=True)

        gen_digest = _sha256_json([c["case"]["spec_data"] for c in fam["cases"]])
        cases_doc = _build_cases_doc(fam, gen_digest)

        mat_lvl = 3 if has_lean_evidence else 1
        mat_lbl = "FORMALISED" if has_lean_evidence else "SPECIFIED"
        (pkg_dir / "challenge.toml").write_text(
            _render_challenge_toml(fam, maturity_level=mat_lvl, maturity_label=mat_lbl),
            encoding="utf-8",
        )
        _write_json(pkg_dir / "cases.json", cases_doc)
        (pkg_dir / "agent.txt").write_text(_render_agent_txt(fam, gen_digest), encoding="utf-8")
        (pkg_dir / "README.md").write_text(_render_readme(fam), encoding="utf-8")

        for cw in fam["cases"]:
            cid = cw["case"]["case_id"]
            (pkg_dir / "baselines" / f"baseline_{cid}.sbean").write_text(cw["baseline_sbean"], encoding="utf-8")
            (pkg_dir / "examples" / f"reference_{cid}.sbean").write_text(cw["reference_sbean"], encoding="utf-8")

        first = fam["cases"][0]
        (pkg_dir / "baseline.sbean").write_text(first["baseline_sbean"], encoding="utf-8")
        (pkg_dir / "reference.sbean").write_text(first["reference_sbean"], encoding="utf-8")
        (pkg_dir / "tests" / "invalid_case1.sbean").write_text(first["invalid_sbean"], encoding="utf-8")
        manifest = {
            "schema_version": "rtz-negative-tests-v1",
            "race_id": rid,
            "version": ver,
            "tests": [
                {
                    "id": f"{rid.lower()}_{ver}_invalid_case1",
                    "file": "tests/invalid_case1.sbean",
                    "case_id": first["case"]["case_id"],
                    "expected_valid": False,
                    "reason": first["invalid_reason"],
                }
            ],
        }
        _write_json(pkg_dir / "tests" / "manifest.json", manifest)


def _temp_open_entry(fam: dict[str, Any]) -> dict[str, Any]:
    cases_list = [c["case"] for c in fam["cases"]]
    ver = fam["version"]
    return {
        "race_id": fam["race_id"],
        "slug": f"{fam['race_id'].lower()}-{ver}",
        "version": ver,
        "spec_version": fam["spec_version"],
        "title": fam["title"],
        "source": "ml_frontier",
        "domain": "ml",
        "family": fam["domain_key"],
        "package_path": f"challenges/{fam['race_id']}/{ver}",
        "activation_status": "open",
        "production_clearance": "cleared_clean_room_apache2",
        "licence": "Apache-2.0",
        "requires_backward": False,
        "timing_only": False,
        "accepted_kinds": ["alg"],
        "direction": "minimize",
        "checker_family": fam["checker_family"],
        "lean_module": fam["lean_module"],
        "lean_theorem": fam["lean_theorem"],
        "alg_block": fam["alg_block"],
        "alg_submode": fam["alg_submode"],
        "work_unit": fam["work_unit"],
        "contract_classification": fam["contract_classification"],
        "executable_scope_note": fam["executable_scope_note"],
        "cases": [
            {
                "case_id": c["case_id"],
                "baseline_cost": c["baseline_cost"],
                "reference_cost": c["reference_cost"],
                "search_space_status": "open",
                "spec_data": c["spec_data"],
                "shape": c["shape"],
            }
            for c in cases_list
        ],
    }


def verify_all_with_lean(families: list[dict[str, Any]], *, write_evidence: bool = False) -> dict[str, Any]:
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in os.environ.get("PATH", ""):
        os.environ["PATH"] = elan_bin + os.pathsep + os.environ.get("PATH", "")

    from checkers import replay
    from checkers.bean import sbean
    from challenges.registry.validator import load_json_strict, validate_against_schema

    pkg_schema = load_json_strict(REPO_ROOT / "challenges" / "schemas" / "challenge-package.schema.json")
    open_doc = {
        "schema_version": "rtz-open-races-v1",
        "races": [_temp_open_entry(fam) for fam in families],
    }

    report: dict[str, Any] = {"families": {}, "all_passed": True, "max_replay_s": 0.0}
    with tempfile.TemporaryDirectory(prefix="rtz_ml_gen2_b2_") as td:
        tmp_open = Path(td) / "open_races.json"
        _write_json(tmp_open, open_doc)

        for fam in families:
            rid = fam["race_id"]
            ver = fam["version"]
            pkg_dir = REPO_ROOT / "challenges" / rid / ver
            if (pkg_dir / "challenge.toml").is_file():
                meta = tomllib.loads((pkg_dir / "challenge.toml").read_text(encoding="utf-8"))
                if meta.get("cost_metric", {}).get("unit") == "":
                    meta["cost_metric"]["unit"] = None
                if meta.get("verification", {}).get("lean_checker_module") == "":
                    meta["verification"]["lean_checker_module"] = None
                for k in ("reference_spec", "baseline_spec", "incumbent_ref", "contract_lean", "checker_lean", "tests_manifest"):
                    if meta.get("artifacts", {}).get(k) == "":
                        meta["artifacts"][k] = None
                validate_against_schema(meta, pkg_schema, path=f"{rid}/{ver}/challenge.toml")

            fam_rows: list[dict[str, Any]] = []
            verified_cases: list[dict[str, Any]] = []
            for cw in fam["cases"]:
                cid = cw["case"]["case_id"]
                row: dict[str, Any] = {"case_id": cid}
                for label, sbean_text in (("baseline", cw["baseline_sbean"]), ("reference", cw["reference_sbean"])):
                    t0 = time.monotonic()
                    rec = replay.verify_sbean_bytes(sbean_text.encode("utf-8"), open_races_path=tmp_open)
                    dt = round(time.monotonic() - t0, 3)
                    report["max_replay_s"] = max(report["max_replay_s"], dt)
                    expected_cost = cw["case"][f"{label}_cost"]
                    axioms = sorted(rec.get("axioms") or rec.get("theorem_axioms") or [])
                    if not rec.get("accepted"):
                        report["all_passed"] = False
                        raise RuntimeError(f"{cid} {label} REJECTED by Lean: {rec}")
                    if rec.get("cost") != expected_cost:
                        report["all_passed"] = False
                        raise RuntimeError(f"{cid} {label} cost mismatch: {rec.get('cost')} != {expected_cost}")
                    if any(a not in STANDARD_AXIOMS for a in axioms):
                        report["all_passed"] = False
                        raise RuntimeError(f"{cid} {label} unexpected axioms: {axioms}")
                    row[label] = {
                        "accepted": True,
                        "cost": rec["cost"],
                        "replay_s": dt,
                        "axioms": axioms,
                        "theorem": rec.get("lean_theorem") or fam["lean_theorem"],
                    }
                    print(f"[PASS] {cid:11s} {label:9s} cost={rec['cost']:4d} time={dt:.3f}s axioms={axioms}", flush=True)
                verified_cases.append({
                    "case_id": cid,
                    "baseline_cost": row["baseline"]["cost"],
                    "baseline_replay_s": row["baseline"]["replay_s"],
                    "baseline_theorem": row["baseline"]["theorem"],
                    "baseline_axioms": row["baseline"]["axioms"],
                    "baseline_sbean_sha256": _sha256_text(cw["baseline_sbean"]),
                    "reference_cost": row["reference"]["cost"],
                    "reference_replay_s": row["reference"]["replay_s"],
                    "reference_theorem": row["reference"]["theorem"],
                    "reference_axioms": row["reference"]["axioms"],
                    "reference_sbean_sha256": _sha256_text(cw["reference_sbean"]),
                })
                fam_rows.append(row)

            first = fam["cases"][0]
            t0 = time.monotonic()
            inv_rejected = False
            inv_reason = ""
            try:
                rec_inv = replay.verify_sbean_bytes(first["invalid_sbean"].encode("utf-8"), open_races_path=tmp_open)
                dt_inv = round(time.monotonic() - t0, 3)
                if not rec_inv.get("accepted"):
                    inv_rejected = True
                    inv_reason = str(rec_inv.get("error") or rec_inv.get("rejection_category") or "rejected")
                else:
                    raise RuntimeError(f"{rid} {ver} negative fixture UNEXPECTEDLY ACCEPTED!")
            except sbean.SBeanError as exc:
                dt_inv = round(time.monotonic() - t0, 3)
                inv_rejected = True
                inv_reason = f"SBeanError: {exc}"
            report["max_replay_s"] = max(report["max_replay_s"], dt_inv)
            print(f"[PASS] {rid + ' ' + ver:11s} negative  rejected={inv_rejected} time={dt_inv:.3f}s ({inv_reason[:80]})", flush=True)

            report["families"][f"{rid}/{ver}"] = {
                "checker_family": fam["checker_family"],
                "theorem": fam["lean_theorem"],
                "cases": fam_rows,
                "negative_rejected": inv_rejected,
                "negative_replay_s": dt_inv,
                "negative_reason": inv_reason,
            }

            if write_evidence:
                ev_doc = {
                    "schema_version": "rtz-challenge-evidence-v1",
                    "race_id": rid,
                    "version": ver,
                    "activation_status": "review",
                    "recorded_checks": {
                        "reference_executed_ok": True,
                        "baseline_executed_ok": True,
                        "proof_replayed_ok": True,
                        "axioms_clean": True,
                        "independent_readiness_reviewed": False,
                        "reproduction_receipts_verified": False,
                    },
                    "lean_verification": {
                        "lean_version": "4.14.0",
                        "module": fam["lean_module"],
                        "theorem": fam["lean_theorem"],
                        "axioms": list(STANDARD_AXIOMS),
                        "negative_fixture_rejected": True,
                        "negative_fixture_replay_s": dt_inv,
                        "negative_fixture_reason": inv_reason,
                        "negative_sbean_sha256": _sha256_text(first["invalid_sbean"]),
                        "verified_cases": verified_cases,
                    },
                }
                _write_json(pkg_dir / "evidence_record.json", ev_doc)
                (pkg_dir / "challenge.toml").write_text(
                    _render_challenge_toml(fam, maturity_level=3, maturity_label="FORMALISED"),
                    encoding="utf-8",
                )
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build & Lean-verify ML Frontier Gen II Batch 2.")
    parser.add_argument("--write", action="store_true", help="Write challenges/ML111/v2, challenges/ML104/v1, challenges/ML109/v1.")
    parser.add_argument("--verify-lean", action="store_true", help="Replay all 9 baselines, 9 references, and 3 negatives in Lean 4.14.0.")
    parser.add_argument("--write-evidence", action="store_true", help="Write evidence_record.json and bump maturity_level=3 after Lean pass.")
    parser.add_argument("--report-json", type=Path, default=None, help="Optional path to dump full verification JSON report.")
    args = parser.parse_args(argv)

    families = build_all_families()
    if args.write:
        write_packages(families, has_lean_evidence=False)
        print("Wrote 3 staged packages (9 cases): challenges/ML111/v2, challenges/ML104/v1, challenges/ML109/v1.", flush=True)

    if args.verify_lean:
        report = verify_all_with_lean(families, write_evidence=bool(args.write_evidence))
        if args.report_json is not None:
            _write_json(args.report_json, report)
        print(f"ALL PASSED: {report['all_passed']}, max_replay_s={report['max_replay_s']:.3f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
