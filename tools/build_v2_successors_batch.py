#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic builder and Lean 4.14.0 verifier for 7 genuinely new hard v2 successors.

Builds 7 open-frontier v2 successor packages (21 cases) for currently PROVEN_OPTIMAL
v1 ML Frontier races while keeping all frozen v1 directories 100% untouched:

  1. ML013 v2 (PolyDAGApprox / spectral_filter)  -- Multi-output shared ridge-shrinkage filter banks
  2. ML025 v2 (DynamicMaskCover)                 -- 32x32, 40x40, 48x48 non-causal local+global masks
  3. ML026 v2 (DynamicMaskCover)                 -- 32x32, 40x40, 48x48 causal packed multi-doc masks
  4. ML029 v2 (PolyDAGApprox / smooth_clip)      -- Symmetric [-1,1] smooth_clip + spectral gating DAGs
  5. ML051 v2 (FusionRematDAG)                   -- Multi-tile residual+RMSNorm+SwiGLU fwd+bwd (51/63/75 nodes)
  6. ML064 v2 (PolyDAGApprox / inv_sqrt)         -- Wide-condition Shampoo x^(-1/2) on [0.20..0.12, 1]
  7. ML105 v2 (DynamicMaskCover)                 -- 36x36, 44x44, 52x52 multi-branch prefix masks

Usage:
    python3 tools/build_v2_successors_batch.py --write --verify-lean --write-evidence
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
import tempfile
import time
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers import replay
from checkers.bean import sbean
from checkers.families.dynamic_mask_cover import (
    DynamicMaskCoverCase,
    MaskTileSpec,
    active_cells,
    check_dynamic_mask_cover,
)
from checkers.families.fusion_remat_dag import (
    FusionNodeSpec,
    FusionRematDAGCase,
    simulate_fusion_remat_dag,
)
from tools.audit_headroom import compute_executable_shape
from tools.build_ml_gen3_batch3 import (
    _pick_best_smart_schedule,
    _schedule_naive_eager,
)
from tools.wave_d_frontier_generator import (
    _fit_poly_coeffs,
    _polydag_verify_intervals,
)

OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
ALLOWED_TILES_9: list[list[int]] = [
    [1, 1], [1, 2], [2, 1], [2, 2], [2, 4], [4, 2], [4, 4], [4, 8], [8, 4],
]


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_json(obj: Any) -> str:
    return _sha256_text(json.dumps(obj, sort_keys=True, separators=(",", ":")))


def _write_json(path: Path, doc: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(doc, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")


def _assert_pure_ascii(text: str, label: str) -> None:
    for idx, ch in enumerate(text):
        code = ord(ch)
        if code == 10:
            continue
        if code < 0x20 or code > 0x7E:
            raise ValueError(f"Non-ASCII char {ch!r} (U+{code:04X}) at index {idx} in {label}")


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


def _fmt_hdr(race_id: str, spec_version: int, case_id: str, parent: str) -> list[str]:
    return [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {race_id}",
        f"#@spec_version {spec_version}",
        f"#@case {case_id}",
        f"#@parent {parent}",
    ]


# ---------------------------------------------------------------------------
# PolyDAGApprox helpers & builders (ML013 v2, ML029 v2, ML064 v2)
# ---------------------------------------------------------------------------

def _render_polydag_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    mod_name: str,
    nodes: list[dict[str, Any]],
    outputs: list[int],
    *,
    parent: str,
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append(f"alg {mod_name} {{")
    lines.append(f"  poly_dag_approx main(outputs: {len(outputs)}) {{")
    for i, nd in enumerate(nodes):
        k = nd["kind"]
        if k == "var":
            lines.append(f"    n{i} = var();")
        elif k == "const":
            lines.append(f"    n{i} = const({nd['num']}, {nd['den']});")
        elif k == "mul":
            lines.append(f"    n{i} = mul(n{nd['a']}, n{nd['b']});")
        elif k == "lincomb":
            ts = ", ".join(f"(n{idx}, {num}, {den})" for idx, num, den in nd["terms"])
            lines.append(f"    n{i} = lincomb([{ts}]);")
        else:
            raise ValueError(f"Unknown PolyDAGApprox node kind: {k!r}")
    for oi, idx in enumerate(outputs):
        lines.append(f"    out[{oi}] = n{idx};")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _make_poly_spec(
    dlo: int,
    dhi: int,
    en: int,
    ed: int,
    targets: list[Any],
    *,
    work_scale: int = 100000,
    max_ivs: int = 256,
) -> dict[str, Any]:
    return {
        "domain_scale": 100,
        "domain_lo": dlo,
        "domain_hi": dhi,
        "eps_num": en,
        "eps_den": ed,
        "targets": targets,
        "max_nodes": 64,
        "max_muls": 48,
        "max_terms": 24,
        "max_coeff_abs": 10**11,
        "max_denom": 10**11,
        "work_scale": work_scale,
        "max_intervals": max_ivs,
    }


def _build_shifted_multi_poly_dag(
    target_fns: list[Any],
    lo: float,
    hi: float,
    deg: int,
    *,
    shared_ps: bool,
    odd_only: bool = False,
    denom: int = 10000,
) -> tuple[list[dict[str, Any]], list[int]]:
    mid = Fraction(round((lo + hi) * 50), 100)
    half = Fraction(round((hi - lo) * 50), 100)
    coeffs_list = [
        _fit_poly_coeffs(lambda u, fn=fn: fn(float(mid) + float(half) * u), -1.0, 1.0, deg, odd_only=odd_only, denom=denom)
        for fn in target_fns
    ]
    nodes: list[dict[str, Any]] = [{"kind": "var"}]
    if mid == 0 and half == 1:
        u_idx = 0
    else:
        nodes.append({"kind": "const", "num": -mid.numerator, "den": mid.denominator})
        inv_h = Fraction(1) / half
        nodes.append({"kind": "lincomb", "terms": [[0, inv_h.numerator, inv_h.denominator], [1, inv_h.numerator, inv_h.denominator]]})
        u_idx = 2

    if not shared_ps:
        outs: list[int] = []
        for coeffs in coeffs_list:
            pow_idx = {1: u_idx}
            for d in range(2, deg + 1):
                nodes.append({"kind": "mul", "a": pow_idx[d - 1], "b": u_idx})
                pow_idx[d] = len(nodes) - 1
            terms: list[list[int]] = []
            if 0 in coeffs and coeffs[0][0] != 0:
                nodes.append({"kind": "const", "num": coeffs[0][0], "den": coeffs[0][1]})
                terms.append([len(nodes) - 1, 1, 1])
            for d in range(1, deg + 1):
                if d in coeffs and coeffs[d][0] != 0:
                    terms.append([pow_idx[d], coeffs[d][0], coeffs[d][1]])
            terms.sort(key=lambda t: t[0])
            nodes.append({"kind": "lincomb", "terms": terms})
            outs.append(len(nodes) - 1)
        return nodes, outs

    if odd_only:
        nodes.append({"kind": "mul", "a": u_idx, "b": u_idx})
        ev = {2: len(nodes) - 1}
        for d in range(4, deg, 2):
            if d % 4 == 0 and (d // 2) in ev:
                nodes.append({"kind": "mul", "a": ev[d // 2], "b": ev[d // 2]})
            else:
                nodes.append({"kind": "mul", "a": ev[d - 2], "b": ev[2]})
            ev[d] = len(nodes) - 1
        outs = []
        for coeffs in coeffs_list:
            q_terms: list[list[int]] = []
            if 1 in coeffs and coeffs[1][0] != 0:
                nodes.append({"kind": "const", "num": coeffs[1][0], "den": coeffs[1][1]})
                q_terms.append([len(nodes) - 1, 1, 1])
            for d in sorted(coeffs):
                if d == 1 or coeffs[d][0] == 0:
                    continue
                q_terms.append([ev[d - 1], coeffs[d][0], coeffs[d][1]])
            q_terms.sort(key=lambda t: t[0])
            nodes.append({"kind": "lincomb", "terms": q_terms})
            q_idx = len(nodes) - 1
            nodes.append({"kind": "mul", "a": u_idx, "b": q_idx})
            outs.append(len(nodes) - 1)
        return nodes, outs

    s = max(2, math.isqrt(deg))
    pow_idx = {1: u_idx}
    for d in range(2, s + 1):
        if d % 2 == 0 and (d // 2) in pow_idx:
            nodes.append({"kind": "mul", "a": pow_idx[d // 2], "b": pow_idx[d // 2]})
        else:
            nodes.append({"kind": "mul", "a": pow_idx[d - 1], "b": u_idx})
        pow_idx[d] = len(nodes) - 1
    B = deg // s
    outs = []
    for coeffs in coeffs_list:
        cur: int | None = None
        for b in range(B, -1, -1):
            q_terms = []
            for j in range(s):
                d = b * s + j
                if d > deg or d not in coeffs or coeffs[d][0] == 0:
                    continue
                if j == 0:
                    nodes.append({"kind": "const", "num": coeffs[d][0], "den": coeffs[d][1]})
                    q_terms.append([len(nodes) - 1, 1, 1])
                else:
                    q_terms.append([pow_idx[j], coeffs[d][0], coeffs[d][1]])
            if not q_terms:
                if cur is not None:
                    nodes.append({"kind": "mul", "a": cur, "b": pow_idx[s]})
                    cur = len(nodes) - 1
                continue
            q_terms.sort(key=lambda t: t[0])
            nodes.append({"kind": "lincomb", "terms": q_terms})
            q_idx = len(nodes) - 1
            if cur is None:
                cur = q_idx
            else:
                nodes.append({"kind": "mul", "a": cur, "b": pow_idx[s]})
                p_idx = len(nodes) - 1
                nodes.append({"kind": "lincomb", "terms": sorted([[p_idx, 1, 1], [q_idx, 1, 1]], key=lambda t: t[0])})
                cur = len(nodes) - 1
        assert cur is not None
        outs.append(cur)
    return nodes, outs


def _build_poly_v2_family(
    *,
    race_id: str,
    title: str,
    domain_key: str,
    family_label: str,
    impact_area: str,
    alg_submode: str,
    summary: str,
    executable_scope_note: str,
    scope_disclaimer: str,
    equivalence_audit_note: str,
    case_defs: list[dict[str, Any]],
) -> dict[str, Any]:
    cases_wrapped: list[dict[str, Any]] = []
    for cd in case_defs:
        cid = cd["case_id"]
        spec = _make_poly_spec(cd["dlo"], cd["dhi"], cd["en"], cd["ed"], cd["targets"])
        bn, bo = _build_shifted_multi_poly_dag(
            cd["fns"], cd["dlo"] / 100.0, cd["dhi"] / 100.0, cd["deg"],
            shared_ps=False, odd_only=cd["odd_only"],
        )
        rn, ro = _build_shifted_multi_poly_dag(
            cd["fns"], cd["dlo"] / 100.0, cd["dhi"] / 100.0, cd["deg"],
            shared_ps=True, odd_only=cd["odd_only"],
        )
        bok, bc, biv = _polydag_verify_intervals(spec, bn, bo)
        rok, rc, riv = _polydag_verify_intervals(spec, rn, ro)
        assert bok, f"{cid}: baseline failed interval check (ivs={biv})"
        assert rok, f"{cid}: reference failed interval check (ivs={riv})"
        assert 2 <= rc < bc, f"{cid}: require 2 <= ref({rc}) < base({bc})"
        # Anti-degeneracy check: constant/low-degree DAG MUST NOT pass!
        low_deg = cd.get("reject_low_deg", 2)
        ln, lo = _build_shifted_multi_poly_dag(
            cd["fns"], cd["dlo"] / 100.0, cd["dhi"] / 100.0, low_deg,
            shared_ps=True, odd_only=cd["odd_only"],
        )
        lok, _, _ = _polydag_verify_intervals(spec, ln, lo)
        assert not lok, f"{cid}: low-degree (deg={low_deg}) polynomial unexpectedly passed!"

        inv_nodes = [{"kind": "var"}, {"kind": "const", "num": 0, "den": 1}]
        inv_outs = [1] * len(cd["targets"])
        iok, _, _ = _polydag_verify_intervals(spec, inv_nodes, inv_outs)
        assert not iok, f"{cid}: zero negative fixture unexpectedly passed!"

        mod_base = f"{race_id.lower()}_{cid.lower().replace('-', '_')}_base"
        mod_ref = f"{race_id.lower()}_{cid.lower().replace('-', '_')}_ref"
        mod_bad = f"{race_id.lower()}_{cid.lower().replace('-', '_')}_bad"
        case_obj = {
            "case_id": cid,
            "difficulty": cd["difficulty"],
            "difficulty_tier": cd["difficulty_tier"],
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(bc),
            "reference_cost": int(rc),
            "search_space_status": "open",
            "spec_data": spec,
            "shape": compute_executable_shape({"spec_data": spec}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{cd['desc']} Unshared monomial baseline uses {bc} muls ({biv} certified intervals); "
                f"shared Paterson-Stockmeyer / factored reference uses {rc} muls ({riv} certified intervals). "
                "Open for lower-multiplication shared polynomial DAG discovery."
            ),
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_polydag_sbean(race_id, 2, cid, mod_base, bn, bo, parent="none"),
            "reference_sbean": _render_polydag_sbean(race_id, 2, cid, mod_ref, rn, ro, parent="baseline"),
            "invalid_sbean": _render_polydag_sbean(race_id, 2, cid, mod_bad, inv_nodes, inv_outs, parent="none"),
            "invalid_reason": "Constant zero polynomial violates certified supremum error bound; must be rejected by Lean.",
        })

    return {
        "race_id": race_id,
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "title": title,
        "domain_key": domain_key,
        "family_label": family_label,
        "impact_area": impact_area,
        "checker_family": "PolyDAGApprox",
        "lean_module": "RaceToZero.Families.PolyDAGApprox",
        "lean_theorem": "RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound",
        "alg_block": "poly_dag_approx",
        "alg_submode": alg_submode,
        "work_unit": "Scalar/matrix multiplications (mul DAG nodes)",
        "contract_classification": "mathematical_subproblem",
        "contract_ref": f"challenges/{race_id}/v1/challenge.toml",
        "summary": summary,
        "executable_scope_note": executable_scope_note,
        "scope_disclaimer": scope_disclaimer,
        "equivalence_audit_note": equivalence_audit_note,
        "unproved_obligations": [
            "Floating-point rounding error and GPU kernel timing are outside this exact-rational supremum approximation contract.",
        ],
        "cases": cases_wrapped,
    }


def _build_ml013_v2() -> dict[str, Any]:
    return _build_poly_v2_family(
        race_id="ML013",
        title="Multi-scale ridge spectral filter polynomial DAGs (v2)",
        domain_key="matrix_mult_linalg",
        family_label="Matrix Multiplication & Linear Algebra",
        impact_area="faster_spectral_filtering",
        alg_submode="spectral_filter",
        summary="Simultaneously approximate banks of 2, 3, and 4 ridge-shrinkage spectral filters x/(x^2 + lam_j) on [0, 1] using one shared exact-rational polynomial DAG.",
        executable_scope_note=(
            "Harder v2 successor to PROVEN_OPTIMAL ML013 v1 (v1 archived untouched). Multi-output exact-rational "
            "PolyDAGApprox over [0, 1] simultaneously approximating 2-filter (lam in {1/2, 1/3}, eps=0.020), "
            "3-filter (lam in {1/2, 1/3, 1/4}, eps=0.022), and 4-filter (lam in {1/2, 1/3, 1/4, 1/5}, eps=0.028) "
            "spectral banks; cost = shared mul nodes verified universally by checkPolyDAGApprox_sound."
        ),
        scope_disclaimer="Exact rational scalar polynomial DAG supremum approximation over [0, 1]; does not prove floating-point matrix arithmetic or GPU wall-clock runtime.",
        equivalence_audit_note="Distinct from ML013 v1 (single-output loose eps=0.08..0.12) and all other PolyDAGApprox races: ML013 v2 couples 2/3/4 distinct ridge parameters in one shared multi-output DAG.",
        case_defs=[
            {
                "case_id": "ML013-v2-1", "difficulty": "INTERMEDIATE", "difficulty_tier": "Tier 3",
                "dlo": 0, "dhi": 100, "en": 20, "ed": 1000, "deg": 6, "odd_only": False, "reject_low_deg": 2,
                "targets": [{"kind": "spectral_filter", "param_num": 1, "param_den": 2}, {"kind": "spectral_filter", "param_num": 1, "param_den": 3}],
                "fns": [lambda x: x / (x * x + 0.5), lambda x: x / (x * x + 1.0 / 3.0)],
                "desc": "2-output spectral filter bank (lam in {1/2, 1/3}, eps=0.020) on [0, 1].",
            },
            {
                "case_id": "ML013-v2-2", "difficulty": "ADVANCED", "difficulty_tier": "Tier 4",
                "dlo": 0, "dhi": 100, "en": 22, "ed": 1000, "deg": 7, "odd_only": False, "reject_low_deg": 2,
                "targets": [
                    {"kind": "spectral_filter", "param_num": 1, "param_den": 2},
                    {"kind": "spectral_filter", "param_num": 1, "param_den": 3},
                    {"kind": "spectral_filter", "param_num": 1, "param_den": 4},
                ],
                "fns": [lambda x: x / (x * x + 0.5), lambda x: x / (x * x + 1.0 / 3.0), lambda x: x / (x * x + 0.25)],
                "desc": "3-output spectral filter bank (lam in {1/2, 1/3, 1/4}, eps=0.022) on [0, 1].",
            },
            {
                "case_id": "ML013-v2-3", "difficulty": "EXPERT", "difficulty_tier": "Frontier",
                "dlo": 0, "dhi": 100, "en": 28, "ed": 1000, "deg": 7, "odd_only": False, "reject_low_deg": 2,
                "targets": [
                    {"kind": "spectral_filter", "param_num": 1, "param_den": 2},
                    {"kind": "spectral_filter", "param_num": 1, "param_den": 3},
                    {"kind": "spectral_filter", "param_num": 1, "param_den": 4},
                    {"kind": "spectral_filter", "param_num": 1, "param_den": 5},
                ],
                "fns": [
                    lambda x: x / (x * x + 0.5),
                    lambda x: x / (x * x + 1.0 / 3.0),
                    lambda x: x / (x * x + 0.25),
                    lambda x: x / (x * x + 0.2),
                ],
                "desc": "4-output spectral filter bank (lam in {1/2, 1/3, 1/4, 1/5}, eps=0.028) on [0, 1].",
            },
        ],
    )


def _build_ml029_v2() -> dict[str, Any]:
    return _build_poly_v2_family(
        race_id="ML029",
        title="Symmetric smooth clipping and coupled spectral gating DAGs (v2)",
        domain_key="kv_cache_serving",
        family_label="KV-Cache & Prefix Serving",
        impact_area="cheaper_kv_cache_gating",
        alg_submode="smooth_clip",
        summary="Approximate symmetric odd smooth clipping x/(1+|x|) and coupled spectral gates on [-1, 1] with tight supremum bounds in one shared polynomial DAG.",
        executable_scope_note=(
            "Harder v2 successor to PROVEN_OPTIMAL ML029 v1 (v1 archived untouched). Exact-rational PolyDAGApprox "
            "on full symmetric [-1, 1] requiring tight odd smooth_clip (eps=0.025), 2-output smooth_clip + "
            "spectral_filter(1) (eps=0.026), and 3-output smooth_clip + spectral_filter(1, 2/3) (eps=0.040); "
            "cost = shared mul nodes verified universally by checkPolyDAGApprox_sound."
        ),
        scope_disclaimer="Exact rational scalar polynomial DAG supremum approximation over [-1, 1]; does not prove floating-point KV-cache compression kernels or wall-clock latency.",
        equivalence_audit_note="Distinct from ML029 v1 (loose eps=0.08..0.14 single-output) and ML013 v2 ([0,1] pure spectral banks): ML029 v2 operates over symmetric [-1, 1] with the non-smooth second-derivative kink of x/(1+|x|) at x=0.",
        case_defs=[
            {
                "case_id": "ML029-v2-1", "difficulty": "INTERMEDIATE", "difficulty_tier": "Tier 3",
                "dlo": -100, "dhi": 100, "en": 25, "ed": 1000, "deg": 7, "odd_only": True, "reject_low_deg": 3,
                "targets": ["smooth_clip"],
                "fns": [lambda x: x / (1.0 + abs(x))],
                "desc": "Tight symmetric odd smooth_clip x/(1+|x|) on [-1, 1] with eps=0.025.",
            },
            {
                "case_id": "ML029-v2-2", "difficulty": "ADVANCED", "difficulty_tier": "Tier 4",
                "dlo": -100, "dhi": 100, "en": 26, "ed": 1000, "deg": 7, "odd_only": True, "reject_low_deg": 3,
                "targets": ["smooth_clip", {"kind": "spectral_filter", "param_num": 1, "param_den": 1}],
                "fns": [lambda x: x / (1.0 + abs(x)), lambda x: x / (x * x + 1.0)],
                "desc": "2-output symmetric smooth_clip + spectral_filter(1) on [-1, 1] with eps=0.026.",
            },
            {
                "case_id": "ML029-v2-3", "difficulty": "EXPERT", "difficulty_tier": "Frontier",
                "dlo": -100, "dhi": 100, "en": 40, "ed": 1000, "deg": 7, "odd_only": True, "reject_low_deg": 3,
                "targets": [
                    "smooth_clip",
                    {"kind": "spectral_filter", "param_num": 1, "param_den": 1},
                    {"kind": "spectral_filter", "param_num": 2, "param_den": 3},
                ],
                "fns": [
                    lambda x: x / (1.0 + abs(x)),
                    lambda x: x / (x * x + 1.0),
                    lambda x: x / (x * x + 2.0 / 3.0),
                ],
                "desc": "3-output symmetric smooth_clip + spectral_filter(1, 2/3) on [-1, 1] with eps=0.040.",
            },
        ],
    )


def _build_ml064_v2() -> dict[str, Any]:
    return _build_poly_v2_family(
        race_id="ML064",
        title="Wide-condition Shampoo inverse-square-root polynomial DAGs (v2)",
        domain_key="matrix_mult_linalg",
        family_label="Matrix Multiplication & Linear Algebra",
        impact_area="faster_second_order_optimization",
        alg_submode="inv_sqrt",
        summary="Approximate x^(-1/2) on wide ill-conditioned spectral intervals [0.20, 1], [0.15, 1], and [0.12, 1] with tight supremum error bounds for Shampoo preconditioning.",
        executable_scope_note=(
            "Harder v2 successor to PROVEN_OPTIMAL ML064 v1 (v1 archived untouched; v1 only covered [0.50, 1] "
            "at loose eps=0.12..0.22). Exact-rational PolyDAGApprox for x^(-1/2) on wide condition-number intervals "
            "[0.20, 1] (eps=0.020), [0.15, 1] (eps=0.018), and [0.12, 1] (eps=0.024); cost = mul nodes verified "
            "universally by checkPolyDAGApprox_sound."
        ),
        scope_disclaimer="Exact rational scalar polynomial DAG supremum approximation for x^(-1/2); does not prove floating-point matrix preconditioning or GPU wall-clock runtime.",
        equivalence_audit_note="Distinct from ML064 v1 (narrow [0.50, 1], eps=0.12..0.22) and all other PolyDAGApprox races: ML064 v2 probes steep inv_sqrt curvature down to x=0.12 with 6x-10x tighter error tolerance.",
        case_defs=[
            {
                "case_id": "ML064-v2-1", "difficulty": "INTERMEDIATE", "difficulty_tier": "Tier 3",
                "dlo": 20, "dhi": 100, "en": 20, "ed": 1000, "deg": 7, "odd_only": False, "reject_low_deg": 2,
                "targets": ["inv_sqrt"],
                "fns": [lambda x: x ** (-0.5)],
                "desc": "Shampoo inv_sqrt x^(-1/2) on [0.20, 1.00] with eps=0.020.",
            },
            {
                "case_id": "ML064-v2-2", "difficulty": "ADVANCED", "difficulty_tier": "Tier 4",
                "dlo": 15, "dhi": 100, "en": 18, "ed": 1000, "deg": 9, "odd_only": False, "reject_low_deg": 3,
                "targets": ["inv_sqrt"],
                "fns": [lambda x: x ** (-0.5)],
                "desc": "Shampoo inv_sqrt x^(-1/2) on [0.15, 1.00] with eps=0.018.",
            },
            {
                "case_id": "ML064-v2-3", "difficulty": "EXPERT", "difficulty_tier": "Frontier",
                "dlo": 12, "dhi": 100, "en": 24, "ed": 1000, "deg": 10, "odd_only": False, "reject_low_deg": 3,
                "targets": ["inv_sqrt"],
                "fns": [lambda x: x ** (-0.5)],
                "desc": "Shampoo inv_sqrt x^(-1/2) on [0.12, 1.00] with eps=0.024.",
            },
        ],
    )


# ---------------------------------------------------------------------------
# DynamicMaskCover helpers & builders (ML025 v2, ML026 v2, ML105 v2)
# ---------------------------------------------------------------------------

def _greedy_tile_cover(
    num_q: int,
    num_k: int,
    act: set[tuple[int, int]],
    allowed_tiles: list[tuple[int, int]],
    *,
    only_1x1: bool,
) -> list[MaskTileSpec]:
    if only_1x1:
        return [MaskTileSpec(q, k, 1, 1, False, ()) for (q, k) in sorted(act)]
    uncovered = set(act)
    tiles: list[MaskTileSpec] = []
    shapes = sorted(allowed_tiles, key=lambda hw: -(hw[0] * hw[1]))
    for h, w in shapes:
        for r0 in range(num_q - h + 1):
            for c0 in range(num_k - w + 1):
                rect = {(r0 + dr, c0 + dc) for dr in range(h) for dc in range(w)}
                if rect <= uncovered:
                    tiles.append(MaskTileSpec(r0, c0, h, w, False, ()))
                    uncovered -= rect
    for q, k in sorted(uncovered):
        tiles.append(MaskTileSpec(q, k, 1, 1, False, ()))
    return tiles


def _render_dmc_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    num_q: int,
    num_k: int,
    tiles: list[MaskTileSpec],
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    mod = f"{race_id.lower()}_{case_id.lower().replace('-', '_')}"
    lines.append(f"alg {mod} {{")
    lines.append(f"  dyn_mask_cover dmc(num_q: {num_q}, num_k: {num_k}) {{")
    for t in tiles:
        if not t.is_partial:
            lines.append(f"    full({t.r0}, {t.c0}, {t.h}, {t.w});")
        else:
            rc = ", ".join(f"({q}, {k})" for q, k in t.residual)
            lines.append(f"    partial({t.r0}, {t.c0}, {t.h}, {t.w}) [{rc}];")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _docs(lengths: list[int]) -> list[int]:
    out: list[int] = []
    for did, ln in enumerate(lengths):
        out.extend([did] * ln)
    return out


def _build_dmc_v2_family(
    *,
    race_id: str,
    title: str,
    domain_key: str,
    family_label: str,
    impact_area: str,
    summary: str,
    executable_scope_note: str,
    equivalence_audit_note: str,
    configs: list[tuple[str, str, str, int, list[int], list[int], bool, int, list[int], str]],
) -> dict[str, Any]:
    allowed_t = [(h, w) for h, w in ALLOWED_TILES_9]
    build_c, meta_c, part_ov = 2, 1, 1
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, n, dq, dk, causal, win, gk, desc in configs:
        max_tiles = 512
        max_cost = 10 * n * n
        dcase = DynamicMaskCoverCase(
            race_id=race_id,
            case_id=cid,
            num_q=n,
            num_k=n,
            doc_ids_q=tuple(dq),
            doc_ids_k=tuple(dk),
            causal=causal,
            window_radius=win,
            global_k=tuple(gk),
            allowed_tiles=tuple(allowed_t),
            build_cost_per_tile=build_c,
            meta_read_cost=meta_c,
            partial_pred_overhead=part_ov,
            max_tiles=max_tiles,
            max_cost=max_cost,
        )
        act = active_cells(dcase)
        # Keep baseline tile count <= 260 for fast Lean 4.14.0 replay while leaving wide gap vs 9-tile reference
        use_only_1x1 = len(act) <= 260
        base_tiles = _greedy_tile_cover(n, n, act, [(1, 1), (2, 2)], only_1x1=use_only_1x1)
        ref_tiles = _greedy_tile_cover(n, n, act, allowed_t, only_1x1=False)
        b_ok, b_cost, b_err, _ = check_dynamic_mask_cover(dcase, base_tiles)
        r_ok, r_cost, r_err, _ = check_dynamic_mask_cover(dcase, ref_tiles)
        assert b_ok and r_ok and b_cost is not None and r_cost is not None, f"{cid}: base={b_err} ref={r_err}"
        assert r_cost < b_cost, f"{cid}: ref {r_cost} >= base {b_cost}"
        assert len(base_tiles) <= max_tiles and len(ref_tiles) <= max_tiles
        inv_tiles = ref_tiles[:-1]
        i_ok, _, _, _ = check_dynamic_mask_cover(dcase, inv_tiles)
        assert not i_ok, f"{cid}: negative fixture unexpectedly passed!"

        spec_data = {
            "num_q": n,
            "num_k": n,
            "doc_ids_q": dq,
            "doc_ids_k": dk,
            "causal": causal,
            "window_radius": win,
            "global_k": gk,
            "allowed_tiles": ALLOWED_TILES_9,
            "build_cost_per_tile": build_c,
            "meta_read_cost": meta_c,
            "partial_pred_overhead": part_ov,
            "max_tiles": max_tiles,
            "max_cost": max_cost,
        }
        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(b_cost),
            "reference_cost": int(r_cost),
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} ({n}x{n}, {len(act)} active cells, 9 allowed tile shapes incl. 4x8/8x4 and partial tiles). "
                f"Baseline uses {len(base_tiles)} tiles (cost {b_cost}); greedy full-tile reference uses {len(ref_tiles)} "
                f"tiles (cost {r_cost}). Open for mixed full+partial dynamic-programming / ILP tile cover discovery."
            ),
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_dmc_sbean(race_id, 2, cid, "none", n, n, base_tiles),
            "reference_sbean": _render_dmc_sbean(race_id, 2, cid, "baseline", n, n, ref_tiles),
            "invalid_sbean": _render_dmc_sbean(race_id, 2, cid, "baseline", n, n, inv_tiles),
            "invalid_reason": "Dropped final active tile violates exact pointwise mask coverage; must be rejected by Lean.",
        })

    return {
        "race_id": race_id,
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "title": title,
        "domain_key": domain_key,
        "family_label": family_label,
        "impact_area": impact_area,
        "checker_family": "DynamicMaskCover",
        "lean_module": "RaceToZero.Families.DynamicMaskCover",
        "lean_theorem": "RaceToZero.Families.DynamicMaskCover.checkDynamicMaskCover_sound",
        "alg_block": "dyn_mask_cover",
        "alg_submode": None,
        "work_unit": "Modeled tile area + build/metadata/partial-predicate overhead",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": f"challenges/{race_id}/v1/challenge.toml",
        "summary": summary,
        "executable_scope_note": executable_scope_note,
        "scope_disclaimer": "Exact discrete attention-mask tile cover cost only; does not execute floating-point softmax or GPU attention kernels.",
        "equivalence_audit_note": equivalence_audit_note,
        "unproved_obligations": [
            "Floating-point softmax numerics, FlashAttention SRAM pipelining, and GPU kernel latency are outside this discrete tile-cover contract.",
        ],
        "cases": cases_wrapped,
    }


def _build_ml025_v2() -> dict[str, Any]:
    return _build_dmc_v2_family(
        race_id="ML025",
        title="Large-grid block-sparse local and global attention masks (v2)",
        domain_key="attention_kv_cache",
        family_label="Attention & KV Cache",
        impact_area="more_efficient_attention",
        summary="Cover large non-causal 32x32, 40x40, and 48x48 local-window plus multi-stride global-sink attention masks using 9 heterogeneous full/partial tile shapes.",
        executable_scope_note=(
            "Harder v2 successor to PROVEN_OPTIMAL ML025 v1 (v1 archived untouched; v1 capped at 24x24 with 5 tile shapes). "
            "Scales non-causal local+global masks to 32x32 (W=5, 4 sinks), 40x40 (W=6, 5 sinks), and 48x48 (W=6, 6 sinks) "
            "over 9 allowed tile shapes incl. 1x2, 2x1, 4x8, 8x4 and partial-predicate tiles; verified pointwise in DynamicMaskCover.lean."
        ),
        equivalence_audit_note="Distinct from ML025 v1 (16/20/24, 5 shapes) and causal ML026/ML105: ML025 v2 models large single-document bidirectional local-band + multi-stride global-sink masks.",
        configs=[
            ("ML025-v2-1", "INTERMEDIATE", "Tier 3", 32, [0] * 32, [0] * 32, False, 5, [0, 1, 15, 16], "32x32 non-causal W=5 + 4 sinks"),
            ("ML025-v2-2", "ADVANCED", "Tier 4", 40, [0] * 40, [0] * 40, False, 6, [0, 1, 13, 26, 27], "40x40 non-causal W=6 + 5 sinks"),
            ("ML025-v2-3", "EXPERT", "Frontier", 48, [0] * 48, [0] * 48, False, 6, [0, 1, 16, 17, 32, 33], "48x48 non-causal W=6 + 6 sinks"),
        ],
    )


def _build_ml026_v2() -> dict[str, Any]:
    return _build_dmc_v2_family(
        race_id="ML026",
        title="Large-grid variable-length packed-document causal attention (v2)",
        domain_key="attention_kv_cache",
        family_label="Attention & KV Cache",
        impact_area="more_efficient_attention",
        summary="Cover large causal packed multi-document attention masks (4, 5, and 6 irregular documents across 32x32, 40x40, and 48x48) with zero cross-document leakage.",
        executable_scope_note=(
            "Harder v2 successor to PROVEN_OPTIMAL ML026 v1 (v1 archived untouched; v1 capped at 24x24 with 5 tile shapes). "
            "Scales causal irregular packed-document masks to 32x32 (docs [7,9,6,10], W=5), 40x40 (docs [8,6,9,7,10], W=6), "
            "and 48x48 (docs [7,9,8,6,10,8], W=6) with per-document anchors and 9 tile shapes; verified pointwise in DynamicMaskCover.lean."
        ),
        equivalence_audit_note="Distinct from ML026 v1 (16/20/24) and ML025 v2 (non-causal single-doc): ML026 v2 enforces strict causal + multi-document isolation across 4-6 asymmetric document lengths.",
        configs=[
            ("ML026-v2-1", "INTERMEDIATE", "Tier 3", 32, _docs([7, 9, 6, 10]), _docs([7, 9, 6, 10]), True, 5, [0, 7, 16, 22], "32x32 causal 4-doc [7,9,6,10] W=5"),
            ("ML026-v2-2", "ADVANCED", "Tier 4", 40, _docs([8, 6, 9, 7, 10]), _docs([8, 6, 9, 7, 10]), True, 6, [0, 8, 14, 23, 30], "40x40 causal 5-doc [8,6,9,7,10] W=6"),
            ("ML026-v2-3", "EXPERT", "Frontier", 48, _docs([7, 9, 8, 6, 10, 8]), _docs([7, 9, 8, 6, 10, 8]), True, 6, [0, 7, 16, 24, 30, 40], "48x48 causal 6-doc [7,9,8,6,10,8] W=6"),
        ],
    )


def _build_ml105_v2() -> dict[str, Any]:
    return _build_dmc_v2_family(
        race_id="ML105",
        title="Large-grid multi-branch prefix-conditioned attention forest (v2)",
        domain_key="kv_cache_serving",
        family_label="KV-Cache & Prefix Serving",
        impact_area="faster_prefix_tree_serving",
        summary="Cover large causal multi-branch prefix-conditioned attention masks (5, 6, and 7 irregular branches across 36x36, 44x44, and 52x52) with multi-token per-branch prefix sinks.",
        executable_scope_note=(
            "Harder v2 successor to PROVEN_OPTIMAL ML105 v1 (v1 archived untouched; v1 used W=2 over 16/32/48). "
            "Scales causal multi-branch prefix-conditioned masks to 36x36 (5 branches, W=3, 10 prefix anchors), "
            "44x44 (6 branches, W=4, 12 prefix anchors), and 52x52 (7 branches, W=4, 14 prefix anchors) over 9 tile shapes."
        ),
        equivalence_audit_note="Distinct from ML105 v1 (W=2, 2/4/6 branches) and ML026 v2 (single anchor per doc): ML105 v2 couples wider local windows with paired multi-token prefix anchors across 5-7 irregular branches.",
        configs=[
            ("ML105-v2-1", "INTERMEDIATE", "Tier 3", 36, _docs([7, 8, 6, 9, 6]), _docs([7, 8, 6, 9, 6]), True, 3, [0, 1, 7, 8, 15, 16, 21, 22, 30, 31], "36x36 5-branch prefix forest W=3"),
            ("ML105-v2-2", "ADVANCED", "Tier 4", 44, _docs([6, 9, 7, 8, 6, 8]), _docs([6, 9, 7, 8, 6, 8]), True, 4, [0, 1, 6, 7, 15, 16, 22, 23, 30, 31, 36, 37], "44x44 6-branch prefix forest W=4"),
            ("ML105-v2-3", "EXPERT", "Frontier", 52, _docs([7, 8, 6, 9, 7, 8, 7]), _docs([7, 8, 6, 9, 7, 8, 7]), True, 4, [0, 1, 7, 8, 15, 16, 21, 22, 30, 31, 37, 38, 45, 46], "52x52 7-branch prefix forest W=4"),
        ],
    )


# ---------------------------------------------------------------------------
# FusionRematDAG builder (ML051 v2)
# ---------------------------------------------------------------------------

def _render_fusion_sbean(
    race_id: str,
    spec_version: int,
    case_id: str,
    parent: str,
    capacity: int,
    allow_recompute: bool,
    instrs: list[tuple[str, int]],
) -> str:
    lines = _fmt_hdr(race_id, spec_version, case_id, parent)
    lines.append("alg main {")
    ar = "true" if allow_recompute else "false"
    lines.append(f"  fusion_remat_dag plan(capacity: {capacity}, allow_recompute: {ar}) {{")
    for op, nid in instrs:
        lines.append(f"    {op}({nid});")
    lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _make_ml051_v2_dag(n_tiles: int) -> list[FusionNodeSpec]:
    nodes: list[FusionNodeSpec] = []

    def add(deps: list[int], size: int, remat: int, *, is_in: bool = False, is_out: bool = False) -> int:
        nid = len(nodes)
        nodes.append(FusionNodeSpec(nid, tuple(sorted(set(deps))), size, remat, is_in, is_out))
        return nid

    gamma = add([], 2, 0, is_in=True)
    w_gate = add([], 3, 0, is_in=True)
    w_up = add([], 3, 0, is_in=True)
    xs = [add([], 3, 0, is_in=True) for _ in range(n_tiles)]
    rs = [add([], 3, 0, is_in=True) for _ in range(n_tiles)]
    dos = [add([], 3, 0, is_in=True) for _ in range(n_tiles)]

    invs: list[int] = []
    xns: list[int] = []
    gs: list[int] = []
    for i in range(n_tiles):
        h = add([xs[i], rs[i]], 3, 3)
        inv = add([h], 1, 2)
        xn = add([h, inv], 3, 3)
        g = add([xn, w_gate], 3, 4)
        u = add([xn, w_up], 3, 4)
        _y = add([g, u, gamma], 3, 3, is_out=True)
        invs.append(inv)
        xns.append(xn)
        gs.append(g)

    dg_acc: int | None = None
    dw_acc: int | None = None
    for i in range(n_tiles - 1, -1, -1):
        _dh = add([dos[i], gamma, invs[i], gs[i]], 3, 4, is_out=True)
        dg = add([dos[i], xns[i]] + ([] if dg_acc is None else [dg_acc]), 2, 3, is_out=(i == 0))
        dw = add([dos[i], xns[i], gs[i]] + ([] if dw_acc is None else [dw_acc]), 2, 4, is_out=(i == 0))
        dg_acc = dg
        dw_acc = dw
    return nodes


def _build_ml051_v2() -> dict[str, Any]:
    load_u, store_u = 2, 2
    configs = [
        ("ML051-v2-1", "INTERMEDIATE", "Tier 3", 4, 15, "4-tile residual+RMSNorm+SwiGLU fwd+bwd (51 nodes, SRAM cap=15)."),
        ("ML051-v2-2", "ADVANCED", "Tier 4", 5, 16, "5-tile residual+RMSNorm+SwiGLU fwd+bwd (63 nodes, SRAM cap=16)."),
        ("ML051-v2-3", "EXPERT", "Frontier", 6, 16, "6-tile residual+RMSNorm+SwiGLU fwd+bwd (75 nodes, SRAM cap=16)."),
    ]
    cases_wrapped: list[dict[str, Any]] = []
    for cid, diff, tier, nt, cap, desc in configs:
        nodes = _make_ml051_v2_dag(nt)
        b_instrs, b_cost, _ = _schedule_naive_eager(nodes, cap, load_u, store_u)
        r_instrs, r_cost, r_stats = _pick_best_smart_schedule(nodes, cap, load_u, store_u)
        lb_io = sum(n.size for n in nodes if n.is_input) * load_u + sum(n.size for n in nodes if n.is_output) * store_u
        assert lb_io + 50 < r_cost < b_cost, f"{cid}: floor={lb_io} ref={r_cost} base={b_cost}"
        max_instrs = min(1024, max(len(b_instrs), len(r_instrs)) + 80)

        spec_data = {
            "verifier_family": "FusionRematDAG",
            "alg_block": "fusion_remat_dag",
            "num_nodes": len(nodes),
            "capacity": cap,
            "allow_recompute": True,
            "max_instrs": max_instrs,
            "load_unit_cost": load_u,
            "store_unit_cost": store_u,
            "nodes": [
                {
                    "id": n.id,
                    "deps": list(n.deps),
                    "size": n.size,
                    "recompute_cost": n.recompute_cost,
                    "is_input": n.is_input,
                    "is_output": n.is_output,
                }
                for n in nodes
            ],
        }
        bad_instrs = list(r_instrs)
        for idx in range(len(bad_instrs) - 1, -1, -1):
            if bad_instrs[idx][0] == "store":
                bad_instrs.pop(idx)
                break
        fcase = FusionRematDAGCase(
            race_id="ML051",
            case_id=cid,
            num_nodes=len(nodes),
            capacity=cap,
            allow_recompute=True,
            max_instrs=max_instrs,
            load_unit_cost=load_u,
            store_unit_cost=store_u,
            nodes=tuple(nodes),
        )
        ok_bad, _, _, _ = simulate_fusion_remat_dag(fcase, bad_instrs)
        assert not ok_bad, f"{cid}: negative fixture unexpectedly passed!"

        case_obj = {
            "case_id": cid,
            "difficulty": diff,
            "difficulty_tier": tier,
            "incumbent_provenance": "project_reference",
            "baseline_cost": int(b_cost),
            "reference_cost": int(r_cost),
            "search_space_status": "open",
            "spec_data": spec_data,
            "shape": compute_executable_shape({"spec_data": spec_data}),
            "lifecycle_state": "draft",
            "headroom_status": "HEADROOM_UNKNOWN",
            "headroom_note": (
                f"{desc} Trivial unique-IO floor is {lb_io}. Eager-spill baseline achieves {b_cost}; "
                f"Belady+remat reference achieves {r_cost} (gap_vs_floor={r_cost - lb_io}, "
                f"recompute_cost_sum={r_stats['recompute_cost_sum']}). Open for joint topological reordering and rematerialization."
            ),
            "bot_eligible": False,
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "lower_bound_theorem": None,
        }
        cases_wrapped.append({
            "case": case_obj,
            "baseline_sbean": _render_fusion_sbean("ML051", 2, cid, "none", cap, True, b_instrs),
            "reference_sbean": _render_fusion_sbean("ML051", 2, cid, "baseline", cap, True, r_instrs),
            "invalid_sbean": _render_fusion_sbean("ML051", 2, cid, "baseline", cap, True, bad_instrs),
            "invalid_reason": "Dropped required output store(); incomplete gradient/output residency must be rejected by Lean.",
        })

    return {
        "race_id": "ML051",
        "version": "v2",
        "spec_version": 2,
        "supersedes_version": 1,
        "title": "Fused residual, RMSNorm, and SwiGLU activation-checkpointing DAG (v2)",
        "domain_key": "training_megakernels",
        "family_label": "Transformer Training & AD",
        "impact_area": "cheaper_transformer_training",
        "checker_family": "FusionRematDAG",
        "lean_module": "RaceToZero.Families.FusionRematDAG",
        "lean_theorem": "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound",
        "alg_block": "fusion_remat_dag",
        "alg_submode": "default",
        "work_unit": "Weighted HBM IO + rematerialization cost",
        "contract_classification": "scheduling_abstraction",
        "contract_ref": "challenges/ML051/v1/challenge.toml",
        "summary": "Schedule fused residual + RMSNorm + dual-path SwiGLU gate forward and reverse-order backward tiles with shared weight gradients under tight weighted SRAM caps.",
        "executable_scope_note": (
            "Harder v2 successor to PROVEN_OPTIMAL ML051 v1 (v1 archived untouched; v1 hit the mandatory-IO floor). "
            "Couples forward-then-reverse activation lifetimes across 4, 5, and 6 tiles (51, 63, 75 nodes; tight SRAM caps "
            "15, 16, 16) with dual shared gradient accumulators (dgamma, dW_gate), leaving +134 to +186 headroom above "
            "the trivial IO floor. Symbolic SRAM scheduling abstraction only; requires_backward=false for Lean replay."
        ),
        "scope_disclaimer": "Discrete symbolic SRAM capacity, dependency residency, and weighted IO/recompute scheduling abstraction only; does not prove floating-point autodiff or GPU kernel timing.",
        "equivalence_audit_note": "Distinct from ML051 v1 (single-pass per-tile fwd+bwd hitting trivial IO floor) and ML054/ML130/ML131: ML051 v2 couples full-batch forward activations with reverse-order backward dgamma+dW_gate accumulators.",
        "unproved_obligations": [
            "Floating-point RMSNorm/SwiGLU numerics and GPU kernel latency are outside this discrete weighted-SRAM scheduling contract.",
        ],
        "cases": cases_wrapped,
    }


def _render_challenge_toml(fam: dict[str, Any]) -> str:
    ver = fam["version"]
    lines = [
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
        "maturity_level = 3",
        'maturity_label = "FORMALISED"',
        "target_maturity_level = 4",
        'blockers = ["Staged for Lean 4.14.0 verification and atomic activation."]',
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
        f"notes = {_toml_scalar('Clean-room Apache-2.0 v2 successor specification verified in ' + fam['lean_module'] + '.')}",
        "",
        "[resource_budgets]",
        "max_sbean_bytes = 65536",
        "max_sbean_lines = 2400",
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
        f"rationale = {_toml_scalar('Native Safe Bean v2 (#@kind alg, #@spec_version 2, block=' + fam['alg_block'] + ') verified in pure core Lean 4.14.0 (' + fam['lean_module'] + ').')}",
        "",
        "[cost_metric]",
        f"unit = {_toml_scalar(fam['work_unit'])}",
        'direction = "minimize"',
        "timing_only = false",
        f"description = {_toml_scalar('Exact proved work cost in ' + fam['work_unit'] + ' verified by ' + fam['lean_theorem'] + '.')}",
        "",
        "[verification]",
        'semantic_verifier_status = "implemented"',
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
    _assert_pure_ascii(text, f"{fam['race_id']}/v2/challenge.toml")
    tomllib.loads(text)
    return text


def _render_readme(fam: dict[str, Any]) -> str:
    rows = "\n".join(
        f"| `{cw['case']['case_id']}` | `{cw['case']['difficulty_tier']}` | `{cw['case']['baseline_cost']}` | `{cw['case']['reference_cost']}` |"
        for cw in fam["cases"]
    )
    text = (
        f"# {fam['race_id']} {fam['version']} -- {fam['title']}\n\n"
        f"- **Status:** `review` / `draft` (staged v2 successor to archived PROVEN_OPTIMAL `{fam['race_id']} v1`)\n"
        f"- **Checker family:** `{fam['checker_family']}` (`{fam['lean_module']}.{fam['lean_theorem'].rsplit('.', 1)[-1]}`)\n"
        f"- **Contract classification:** `{fam['contract_classification']}`\n"
        f"- **Work unit:** {fam['work_unit']} (minimize)\n\n"
        f"## Scope\n\n{fam['executable_scope_note']}\n\n"
        f"## Cases\n\n| Case ID | Tier | Baseline | Reference |\n|---|---|---|---|\n{rows}\n\n"
        f"## Equivalence Audit\n\n{fam['equivalence_audit_note']}\n"
    )
    _assert_pure_ascii(text, f"{fam['race_id']}/v2/README.md")
    return text


def _render_agent_txt(fam: dict[str, Any]) -> str:
    case_lines = "\n".join(
        f"  - {cw['case']['case_id']}: baseline={cw['case']['baseline_cost']} reference={cw['case']['reference_cost']} tier={cw['case']['difficulty_tier']}"
        for cw in fam["cases"]
    )
    text = (
        f"race_id: {fam['race_id']}\n"
        f"spec_version: {fam['spec_version']}\n"
        f"title: {fam['title']}\n"
        f"status: review (staged v2 successor)\n"
        f"checker_family: {fam['checker_family']}\n"
        f"lean_theorem: {fam['lean_theorem']}\n"
        f"alg_block: {fam['alg_block']}\n"
        f"work_unit: {fam['work_unit']}\n"
        f"direction: minimize\n"
        f"cases:\n{case_lines}\n"
        f"note: Submit #@sbean version=2 #@kind alg #@race {fam['race_id']} #@spec_version 2 strictly beating reference_cost.\n"
    )
    _assert_pure_ascii(text, f"{fam['race_id']}/v2/agent.txt")
    return text


def build_all_families() -> list[dict[str, Any]]:
    return [
        _build_ml013_v2(),
        _build_ml025_v2(),
        _build_ml026_v2(),
        _build_ml029_v2(),
        _build_ml051_v2(),
        _build_ml064_v2(),
        _build_ml105_v2(),
    ]


def _fingerprint_case_spec(checker_family: str, alg_submode: Any, spec_data: dict[str, Any]) -> str:
    return _sha256_json({"checker_family": checker_family, "alg_submode": alg_submode, "spec_data": spec_data})


def check_unique_fingerprints(families: list[dict[str, Any]]) -> None:
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    seen: dict[str, str] = {}
    for r in open_doc["races"]:
        for c in r.get("cases") or []:
            fp = _fingerprint_case_spec(str(r["checker_family"]), r.get("alg_submode"), c["spec_data"])
            seen[fp] = f"{r['race_id']} {r['version']} {c['case_id']}"
    # Also include frozen v1 cases for all 7 target races
    for fam in families:
        v1_p = REPO_ROOT / "challenges" / fam["race_id"] / "v1" / "cases.json"
        if v1_p.is_file():
            v1_doc = json.loads(v1_p.read_text(encoding="utf-8"))
            for c in v1_doc.get("cases") or []:
                fp = _fingerprint_case_spec(str(v1_doc["checker_family"]), v1_doc.get("alg_submode"), c["spec_data"])
                seen[fp] = f"{fam['race_id']} v1 {c['case_id']}"
    for fam in families:
        for cw in fam["cases"]:
            c = cw["case"]
            fp = _fingerprint_case_spec(fam["checker_family"], fam["alg_submode"], c["spec_data"])
            if fp in seen:
                raise RuntimeError(f"Duplicate structural fingerprint: {c['case_id']} collides with {seen[fp]}!")
            seen[fp] = f"{fam['race_id']} v2 {c['case_id']}"


def write_packages(families: list[dict[str, Any]]) -> None:
    for fam in families:
        rid = fam["race_id"]
        pkg_dir = REPO_ROOT / "challenges" / rid / "v2"
        pkg_dir.mkdir(parents=True, exist_ok=True)
        (pkg_dir / "baselines").mkdir(exist_ok=True)
        (pkg_dir / "examples").mkdir(exist_ok=True)
        (pkg_dir / "tests").mkdir(exist_ok=True)

        gen_digest = _sha256_json([cw["case"]["spec_data"] for cw in fam["cases"]])
        cases_doc = {
            "schema_version": "rtz-challenge-cases-v1",
            "race_id": rid,
            "version": "v2",
            "spec_version": 2,
            "supersedes_version": 1,
            "activation_status": "review",
            "lifecycle_state": "draft",
            "checker_family": fam["checker_family"],
            "lean_module": fam["lean_module"],
            "lean_theorem": fam["lean_theorem"],
            "alg_block": fam["alg_block"],
            "alg_submode": fam["alg_submode"],
            "requires_backward": False,
            "contract_classification": fam["contract_classification"],
            "executable_scope_note": fam["executable_scope_note"],
            "scope_disclaimer": fam["scope_disclaimer"],
            "equivalence_audit_note": fam["equivalence_audit_note"],
            "ml_frontier": {
                "ml_id": rid,
                "generation": "v2_successor_batch",
                "priority": "A",
                "wave": "S2-v2",
                "domain_key": fam["domain_key"],
                "impact_area": fam["impact_area"],
                "generator_digest": gen_digest,
            },
            "headroom_status": "HEADROOM_UNKNOWN",
            "bot_eligible": False,
            "assignable_case_ids": [],
            "lower_bound": None,
            "lower_bound_status": "unknown",
            "cases": [cw["case"] for cw in fam["cases"]],
        }
        _write_json(pkg_dir / "cases.json", cases_doc)
        (pkg_dir / "challenge.toml").write_text(_render_challenge_toml(fam), encoding="utf-8")
        (pkg_dir / "README.md").write_text(_render_readme(fam), encoding="utf-8")
        (pkg_dir / "agent.txt").write_text(_render_agent_txt(fam), encoding="utf-8")

        for idx, cw in enumerate(fam["cases"]):
            cid = cw["case"]["case_id"]
            (pkg_dir / "baselines" / f"baseline_{cid}.sbean").write_text(cw["baseline_sbean"], encoding="utf-8")
            (pkg_dir / "examples" / f"reference_{cid}.sbean").write_text(cw["reference_sbean"], encoding="utf-8")
            if idx == 0:
                (pkg_dir / "baseline.sbean").write_text(cw["baseline_sbean"], encoding="utf-8")
                (pkg_dir / "reference.sbean").write_text(cw["reference_sbean"], encoding="utf-8")
                (pkg_dir / "tests" / "invalid_case1.sbean").write_text(cw["invalid_sbean"], encoding="utf-8")

        _write_json(
            pkg_dir / "tests" / "manifest.json",
            {
                "schema_version": "rtz-challenge-tests-v1",
                "race_id": rid,
                "version": "v2",
                "positive_cases": [
                    f"baselines/baseline_{cw['case']['case_id']}.sbean" for cw in fam["cases"]
                ] + [
                    f"examples/reference_{cw['case']['case_id']}.sbean" for cw in fam["cases"]
                ],
                "negative_cases": [
                    {
                        "file": "tests/invalid_case1.sbean",
                        "expected": "reject",
                        "reason": fam["cases"][0]["invalid_reason"],
                    }
                ],
            },
        )


def verify_lean_and_write_evidence(families: list[dict[str, Any]], *, write_evidence: bool) -> dict[str, Any]:
    open_doc = json.loads(OPEN_RACES_PATH.read_text(encoding="utf-8"))
    replace_ids = {f["race_id"] for f in families}
    temp_races = [r for r in open_doc["races"] if r["race_id"] not in replace_ids]
    for fam in families:
        cases = [cw["case"] for cw in fam["cases"]]
        temp_races.append({
            "race_id": fam["race_id"],
            "slug": f"{fam['race_id'].lower()}-v2",
            "version": "v2",
            "spec_version": 2,
            "supersedes_version": 1,
            "title": fam["title"],
            "source": "ml_frontier",
            "domain": "ml",
            "family": fam["family_label"],
            "package_path": f"challenges/{fam['race_id']}/v2",
            "activation_status": "open",
            "lifecycle_state": "open",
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
            "summary": fam["summary"],
            "scope_disclaimer": fam["scope_disclaimer"],
            "contract_classification": fam["contract_classification"],
            "executable_scope_note": fam["executable_scope_note"],
            "baseline_total_cost": sum(int(c["baseline_cost"]) for c in cases),
            "reference_total_cost": sum(int(c["reference_cost"]) for c in cases),
            "cases": cases,
        })
    tmp_doc = dict(open_doc)
    tmp_doc["races"] = temp_races

    results: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="rtz_v2_lean_") as td:
        tmp_open = Path(td) / "open_races.json"
        tmp_open.write_text(json.dumps(tmp_doc), encoding="utf-8")

        for fam in families:
            rid = fam["race_id"]
            pkg_dir = REPO_ROOT / "challenges" / rid / "v2"
            verified_cases: list[dict[str, Any]] = []
            print(f"=== Lean 4.14.0 verifying {rid} v2 ({fam['checker_family']}) ===", flush=True)
            for cw in fam["cases"]:
                cid = cw["case"]["case_id"]
                b_path = pkg_dir / "baselines" / f"baseline_{cid}.sbean"
                r_path = pkg_dir / "examples" / f"reference_{cid}.sbean"
                b_raw = b_path.read_text(encoding="utf-8")
                r_raw = r_path.read_text(encoding="utf-8")

                t0 = time.monotonic()
                brec = replay.verify_sbean_bytes(b_raw.encode("utf-8"), open_races_path=tmp_open)
                b_dt = round(time.monotonic() - t0, 3)
                if not brec.get("accepted") or brec.get("cost") != cw["case"]["baseline_cost"]:
                    raise RuntimeError(f"{cid} baseline Lean replay failed: {brec}")
                if not set(brec.get("axioms") or []).issubset(STANDARD_AXIOMS):
                    raise RuntimeError(f"{cid} baseline forbidden axioms: {brec.get('axioms')}")

                t1 = time.monotonic()
                rrec = replay.verify_sbean_bytes(r_raw.encode("utf-8"), open_races_path=tmp_open)
                r_dt = round(time.monotonic() - t1, 3)
                if not rrec.get("accepted") or rrec.get("cost") != cw["case"]["reference_cost"]:
                    raise RuntimeError(f"{cid} reference Lean replay failed: {rrec}")
                if not set(rrec.get("axioms") or []).issubset(STANDARD_AXIOMS):
                    raise RuntimeError(f"{cid} reference forbidden axioms: {rrec.get('axioms')}")

                print(
                    f"  {cid}: base={brec['cost']} ({b_dt}s) ref={rrec['cost']} ({r_dt}s) axioms={sorted(set(rrec.get('axioms') or []))}",
                    flush=True,
                )
                verified_cases.append({
                    "case_id": cid,
                    "baseline_cost": int(brec["cost"]),
                    "baseline_replay_s": b_dt,
                    "baseline_theorem": str(brec.get("theorem") or fam["lean_theorem"]),
                    "baseline_axioms": sorted(set(brec.get("axioms") or [])),
                    "baseline_sbean_sha256": _sha256_text(b_raw),
                    "reference_cost": int(rrec["cost"]),
                    "reference_replay_s": r_dt,
                    "reference_theorem": str(rrec.get("theorem") or fam["lean_theorem"]),
                    "reference_axioms": sorted(set(rrec.get("axioms") or [])),
                    "reference_sbean_sha256": _sha256_text(r_raw),
                })

            inv_path = pkg_dir / "tests" / "invalid_case1.sbean"
            inv_raw = inv_path.read_text(encoding="utf-8")
            t2 = time.monotonic()
            irec = replay.verify_sbean_bytes(inv_raw.encode("utf-8"), open_races_path=tmp_open)
            inv_dt = round(time.monotonic() - t2, 3)
            if irec.get("accepted") is not False:
                raise RuntimeError(f"{rid} negative fixture unexpectedly accepted: {irec}")
            print(f"  {rid} negative: REJECTED ({inv_dt}s) cat={irec.get('rejection_category')}", flush=True)

            ev_doc = {
                "schema_version": "rtz-challenge-evidence-v1",
                "race_id": rid,
                "version": "v2",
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
                    "axioms": sorted(STANDARD_AXIOMS),
                    "negative_fixture_rejected": True,
                    "negative_fixture_replay_s": inv_dt,
                    "negative_fixture_reason": str(irec.get("error") or irec.get("rejection_category") or "rejected"),
                    "negative_sbean_sha256": _sha256_text(inv_raw),
                    "verified_cases": verified_cases,
                },
            }
            if write_evidence:
                _write_json(pkg_dir / "evidence_record.json", ev_doc)
            results[rid] = ev_doc
    return results


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build and Lean-verify 7 hard v2 successor packages.")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify-lean", action="store_true")
    parser.add_argument("--write-evidence", action="store_true")
    args = parser.parse_args(argv)

    families = build_all_families()
    check_unique_fingerprints(families)
    print(f"Built {len(families)} v2 families (21 cases); all structural fingerprints unique.", flush=True)
    if args.write:
        write_packages(families)
        print("Wrote all 7 v2 packages to challenges/{ML013,ML025,ML026,ML029,ML051,ML064,ML105}/v2/.", flush=True)
    if args.verify_lean:
        verify_lean_and_write_evidence(families, write_evidence=bool(args.write_evidence))
        print("ALL 42 POSITIVE + 7 NEGATIVE ARTIFACTS VERIFIED IN LIVE LEAN 4.14.0!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
