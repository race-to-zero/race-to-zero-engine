#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic generator and validator for staged v2 successor challenge proposals.

Generates `challenges/successors/proposals.json` strictly as staged proposals
(`status: "staged_proposal"`, `active: false`, `auto_activate: false`) while keeping
all frozen v1 challenges (`challenges/ML061/v1/*`, `challenges/ML062/v1/*`,
`challenges/ML014/v1/*`, `challenges/open_races.json`, `challenges/registry/problems.json`,
and `challenges/wave_c/manifest.json`) completely untouched.

Usage:
    python3 -m tools.generate_successors --write
    python3 -m tools.generate_successors --check
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
OPEN_RACES_PATH = REPO_ROOT / "challenges" / "open_races.json"
WAVE_C_MANIFEST_PATH = REPO_ROOT / "challenges" / "wave_c" / "manifest.json"
HEADROOM_REPORT_PATH = REPO_ROOT / "challenges" / "headroom_report.json"
OUTPUT_PATH = REPO_ROOT / "challenges" / "successors" / "proposals.json"

SCHEMA_VERSION = "rtz-successor-proposals-v1"
GENERATOR_ID = "tools/generate_successors.py"
GENERATOR_VERSION = "1.0.0"

ALLOWED_READINESS_STATUSES = frozenset(
    {"ready_for_lean_formalization", "design_stage", "research_stage"}
)
ALLOWED_CONTRACT_CLASSIFICATIONS = frozenset(
    {
        "complete_problem",
        "mathematical_subproblem",
        "scheduling_abstraction",
        "microbenchmark",
        "tutorial",
    }
)
REQUIRED_PROPOSAL_FIELDS = (
    "proposal_id",
    "race_id",
    "version",
    "spec_version",
    "title",
    "checker_family",
    "proposed_lean_module",
    "proposed_lean_theorem",
    "alg_block",
    "status",
    "active",
    "auto_activate",
    "preserves_v1_immutable",
    "supersedes_ref",
    "readiness_status",
    "contract_classification",
    "executable_scope_note",
    "honest_scope_disclaimer",
    "why_v1_is_insufficient",
    "key_distinctions_vs_v1",
    "cost_model",
    "io_semantics",
    "sbean_representation",
    "verification_strategy",
    "security_invariants",
    "cases",
    "baseline_and_reference_plan",
    "v1_snapshot",
)
REQUIRED_SECURITY_INVARIANTS = {
    "submission_format": "sbean_v2_only",
    "arbitrary_code_execution": False,
    "allow_external_imports_or_hooks": False,
    "allow_executable_uploads": False,
    "verification_backend": "pure_core_lean_4_14_0_cpu",
    "cpu_first_no_gpu_required": True,
    "claims_gpu_speedup_from_proxy_metric": False,
    "requires_signed_operator_approval_to_open": True,
}


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def _load_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _build_v1_snapshot(race_id: str, headroom_by_id: dict[str, Any]) -> dict[str, Any]:
    cases_path = REPO_ROOT / "challenges" / race_id / "v1" / "cases.json"
    if not cases_path.is_file():
        raise FileNotFoundError(f"Expected frozen v1 cases file missing: {cases_path}")
    cases_data = _load_json(cases_path)
    hr_entry = headroom_by_id.get(race_id, {})
    return {
        "v1_package_path": f"challenges/{race_id}/v1",
        "v1_cases_sha256": _sha256_file(cases_path),
        "v1_spec_version": cases_data.get("spec_version", 1),
        "v1_checker_family": cases_data.get("checker_family"),
        "v1_alg_block": cases_data.get("alg_block"),
        "v1_activation_status": cases_data.get("activation_status"),
        "v1_headroom_status": hr_entry.get("headroom_status") or cases_data.get("headroom_status"),
        "v1_case_ids": [c["case_id"] for c in cases_data.get("cases", [])],
        "v1_baseline_total_cost": hr_entry.get("baseline_total_cost"),
        "v1_reference_total_cost": hr_entry.get("reference_total_cost"),
    }


def _base_security_invariants() -> dict[str, Any]:
    return dict(REQUIRED_SECURITY_INVARIANTS)


def _polydag_cost_model(include_bf16_research_track: bool) -> dict[str, Any]:
    model: dict[str, Any] = {
        "primary_metric": "total_matmul_flops_normalized",
        "direction": "minimize",
        "exact_node_flop_formulas": {
            "scale_id": "0",
            "lin_comb": "0 (bounded by max_lin_ops and max_lin_terms)",
            "gram_right": "m * n * n (computes A^T A : n x n)",
            "gram_right_ab": "m * n * n (computes A^T B : n x n)",
            "gram_left": "m * m * n (computes A B^T : m x m)",
            "gram_left_ab": "m * m * n (computes A B^T : m x m)",
            "mul_gg_right": "n * n * n (gram_r * gram_r)",
            "mul_gg_left": "m * m * m (gram_l * gram_l)",
            "mul_gr": "m * m * n (gram_l * rect)",
            "mul_rg": "m * n * n (rect * gram_r)",
        },
        "rectangular_asymmetry_note": (
            "For m != n, G^T G (n x n) and G G^T (m x m) carry distinct FLOP costs "
            "(m*n^2 + n^3 vs m^2*n + m^3) and distinct buffer sizes (n^2 vs m^2). "
            "When m = n = 1, every matmul node has cost 1, collapsing cleanly to matmul count."
        ),
        "peak_live_memory_metric": {
            "name": "peak_live_matrix_elements",
            "buffer_sizes": {"rect": "m * n", "gram_l": "m * m", "gram_r": "n * n"},
            "liveness_rule": (
                "Each node occupies its buffer from definition through its final consumer "
                "(or explicit free instruction). Peak is max_t sum_{v in live(t)} buf_size(v)."
            ),
            "enforcement": (
                "Hard constraint peak_live_matrix_elements <= max_live_mem on primary cases; "
                "separate memory-weighted variant adds memory_weight * peak_live_matrix_elements "
                "only in explicitly tagged case contracts (never mixed with unweighted scores)."
            ),
        },
        "multi_objective_pareto_frontier": {
            "axes": [
                "total_matmul_flops_normalized (minimize)",
                "certified_sup_error_eps (minimize)",
                "certified_max_deriv_bound (minimize)",
                "certified_max_intermediate_norm (minimize)",
                "peak_live_matrix_elements (minimize)",
            ],
            "scoring_separation_rule": (
                "Record scoring uses fixed hard constraints (eps_max, L_max, M_max, max_live_mem) "
                "and minimizes total_matmul_flops_normalized alone. The Pareto frontier view is "
                "reported separately without scalarizing unrelated objectives."
            ),
        },
        "bf16_fp16_rounding_certificate_design": {
            "precision_models": {
                "bf16": {"unit_roundoff": "1/128 (2^-7)", "effective_inner_dim_param": "d_eff"},
                "fp16": {"unit_roundoff": "1/1024 (2^-10)", "effective_inner_dim_param": "d_eff"},
            },
            "perturbation_bound_model": (
                "Each matmul node fl(A * B) = A * B + E with assumed operator-norm bound "
                "||E||_2 <= gamma_d * ||A||_2 * ||B||_2, gamma_d = d_eff * u / (1 - d_eff * u) "
                "(or conservative sqrt(d_eff) factor noted per contract). Propagated per node via "
                "e_out = (|A| * e_b + |B| * e_a + e_a * e_b) + gamma_d * (|A| + e_a) * (|B| + e_b)."
            ),
            "pure_core_lean_feasible": (
                "Exact rational/integer propagation of (m_i, lin_i, r_i, e_i) under the assumed "
                "submultiplicative perturbation bound gamma_d * ||A||_2 * ||B||_2, proving "
                "total error |phi_out(s) - 1| + e_out <= eps_max over all s in S."
            ),
            "research_stage_not_yet_in_pure_core_lean": (
                "Bit-exact IEEE-754 BF16/FP16 rounding, subnormals, overflow/saturation, fused "
                "tensor-core FP32 accumulation, and non-commuting matrix eigenbasis drift bounds "
                "under nearly degenerate singular values are NOT proved by pure-core scalar Lean."
            ),
            "enabled_as_research_subtrack": include_bf16_research_track,
        },
        "proxy_metric_disclaimer": (
            "Normalized FLOP units and peak live matrix elements are discrete algebraic proxy "
            "metrics, NOT measured GPU kernel latency or wall-clock speedup claims."
        ),
    }
    return model


def _polydag_io_semantics() -> dict[str, Any]:
    return {
        "input": "Rectangular matrix X in R^{m x n} with singular values s in union_j [lo_j / dom_scale, hi_j / dom_scale] subset (0, 1].",
        "output": "Matrix Y = f(X) = U diag(phi_out(Sigma)) V^T of type rect (m x n), where odd parity is enforced structurally by the 3-sort matrix type system.",
        "matrix_sorts": {
            "rect": "m x n, odd scalar function phi(s) with phi(-s) = -phi(s)",
            "gram_l": "m x m, even scalar function psi(s^2) in U-basis (U psi(Sigma^2) U^T + c (I_m - U U^T))",
            "gram_r": "n x n, even scalar function psi(s^2) in V-basis (V psi(Sigma^2) V^T + c (I_n - V V^T))",
        },
        "spectral_domain_representation": "Finite disjoint union of closed rational intervals [lo_j / domain_scale, hi_j / domain_scale] covering [10^-4, 1] or bimodal/clustered spectra.",
        "cross_shape_generalization_track": {
            "status": "design_stage_empirical_separate_from_lean_records",
            "proof_scope": "empirical_sampled_generalisation",
            "alignment_ref": "challenges/generalisation/tracks.json",
            "description": (
                "Parameterized schedule generators choosing Gram side (gram_l vs gram_r), "
                "Paterson-Stockmeyer / Knuth splitting depth, and coefficient tables as a "
                "function of (aspect_ratio_class, spectral_class, eps_max), evaluated across "
                "public_dev, frozen_validation, and commit_reveal fresh_confirmation instances."
            ),
        },
    }


def _polydag_sbean_representation() -> dict[str, Any]:
    return {
        "sbean_version": 2,
        "header_kind": "alg",
        "alg_block": "poly_dag_approx",
        "reuses_upstream_bean_primitives": [
            "Bounded straight-line SSA DAG node table (no loops, no branches, no recursion)",
            "Signed scaled-integer rational coefficients (existing poly_approx scale convention)",
            "Explicit allowlisted opcodes matching existing Safe Bean v2 static parser discipline",
        ],
        "allowed_opcodes": [
            "scale_id(sort: gram_l|gram_r, coeff: sint)",
            "lin_comb(sort: rect|gram_l|gram_r, terms: [(node_id, sint), ...])",
            "gram_right(a: rect) -> gram_r",
            "gram_right_ab(a: rect, b: rect) -> gram_r",
            "gram_left(a: rect) -> gram_l",
            "gram_left_ab(a: rect, b: rect) -> gram_l",
            "mul_gg(a: gram_s, b: gram_s) -> gram_s",
            "mul_gr(g: gram_l, r: rect) -> rect",
            "mul_rg(r: rect, g: gram_r) -> rect",
        ],
        "optional_certificate_hint": "Covering subinterval partition [(lo_k, hi_k), ...] at work_scale S (untrusted hint; Lean independently checks coverage and enclosures).",
        "hard_structural_limits": {
            "max_nodes": 48,
            "max_mat_dim_ratio": 16,
            "max_lin_terms_per_node": 16,
            "max_lin_ops": 128,
            "max_poly_scale": 1_000_000_000,
            "max_coeff_abs": 1_000_000_000_000,
            "max_intervals": 1024,
            "max_sbean_bytes": 65_536,
        },
        "disallowed_constructs": [
            "arbitrary host code, Python/C++/CUDA/PTX, externs, imports, URLs",
            "cyclic references or forward node indices",
            "type-mismatched Gram multiplication or non-rect output",
            "unbounded floating-point literals or NaN/Infinity",
        ],
    }


def _polydag_verification_strategy() -> dict[str, Any]:
    return {
        "lean_version": "4.14.0",
        "dependencies": "zero Mathlib, zero sorry, zero native_decide, standard axioms {propext, Classical.choice, Quot.sound}",
        "core_enclosure_method": (
            "Pure-core exact scaled-integer / RatQ Taylor-model propagation (m_i, lin_i, r_i) "
            "per DAG node over each subinterval [lo_k/S, hi_k/S], generalizing "
            "CertifiedPolyApprox.stepEnclosure from scalar sequential compositions to arbitrary "
            "typed DAGs while mitigating the interval dependency/wrapping effect on shared nodes."
        ),
        "lockstep_derivative_propagation": (
            "Simultaneous Taylor-model propagation of (phi'_i) via exact sum/product rules to "
            "formally upper-bound sup_{s in S} |phi'_out(s)| <= L_max_num / L_max_den."
        ),
        "node_norm_guard": (
            "Every DAG node's enclosure satisfies |m_i| + |lin_i| * r_0 + r_i <= M_max, preventing "
            "hidden intermediate overflow across the entire continuous spectral set S."
        ),
        "multi_interval_cover_check": (
            "For each disjoint target interval [lo_j, hi_j], checkContiguous verifies complete "
            "rational coverage with zero gaps (generalizing CertifiedPolyApprox.checkPartitionCovers)."
        ),
        "formal_proof_boundary": (
            "Universal rational singular-value bound is fully pure-core Lean feasible. "
            "Floating-point BF16/FP16 bit-level IEEE-754 rounding and non-commuting matrix "
            "perturbation theory remain research-stage obligations."
        ),
        "estimated_lean_replay_budget": "< 8s CPU, < 4 GiB RSS for <= 32 DAG nodes, Taylor order 1-4, <= 512 subintervals (chunked per-interval theorems if needed).",
    }


def _build_proposals() -> list[dict[str, Any]]:
    headroom_by_id = _load_json(HEADROOM_REPORT_PATH).get("by_race_id", {})

    proposals: list[dict[str, Any]] = [
        # ------------------------------------------------------------------
        # 1. ML061 v2 — PolyDAGApprox (Muon Matrix Orthogonalization)
        # ------------------------------------------------------------------
        {
            "proposal_id": "ML061-v2-polydag",
            "race_id": "ML061",
            "version": "v2",
            "spec_version": 2,
            "title": "Muon expressive matrix polynomial orthogonalization DAGs (PolyDAGApprox)",
            "checker_family": "PolyDAGApprox",
            "proposed_lean_module": "RaceToZero.Families.PolyDAGApprox",
            "proposed_lean_theorem": "RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound",
            "alg_block": "poly_dag_approx",
            "status": "staged_proposal",
            "active": False,
            "auto_activate": False,
            "preserves_v1_immutable": True,
            "supersedes_ref": "challenges/ML061/v1",
            "readiness_status": "ready_for_lean_formalization",
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": (
                "Staged proposal: arbitrary typed 3-sort odd matrix-polynomial evaluation DAGs "
                "(rect, gram_l, gram_r) enabling Paterson-Stockmeyer, Knuth, baby-step/giant-step, "
                "and shared-intermediate schedules with rectangular G^T G vs G G^T cost asymmetry, "
                "peak live matrix buffer accounting, multi-interval/bimodal spectra down to 10^-3, "
                "and certified derivative/intermediate-norm stability bounds. Does not claim BF16/FP16 "
                "bit-exact IEEE-754 proof or GPU latency speedup."
            ),
            "honest_scope_disclaimer": (
                "Exact rational singular-value DAG bound over normalized FLOP units and buffer sizes; "
                "proxy metrics are not GPU wall-clock speedups. BF16/FP16 IEEE-754 rounding remains "
                "a research-stage sub-track."
            ),
            "why_v1_is_insufficient": (
                "ML061 v1 (CertifiedPolyApprox) restricts schedules to sequential compositions of "
                "degree <= 9 odd polynomials with a fixed matmul formula (deg + 1) / 2. It cannot "
                "represent Paterson-Stockmeyer or Knuth degree-9 (4 matmuls vs 5) / degree-15 "
                "(6 matmuls vs 8) shared-intermediate circuits, ignores m != n Gram-side asymmetry, "
                "omits peak live matrix memory, omits derivative/norm stability bounds, and covers "
                "only mild single intervals ([0.25,1], [0.15,1], [0.08,1])."
            ),
            "key_distinctions_vs_v1": [
                "Arbitrary acyclic 3-sort polynomial DAGs (no sequential degree <= 9 ceiling)",
                "Rectangular m x n cost asymmetry (gram_r: m*n^2 + n^3 vs gram_l: m^2*n + m^3)",
                "Peak live matrix buffer memory metric and cap (max_live_mem)",
                "Multi-interval and bimodal/clustered spectra down to sigma_min = 10^-3",
                "Certified derivative bound L_max and intermediate norm bound M_max",
                "Separated cross-shape generalization track (empirical_sampled_generalisation)",
                "Honest BF16/FP16 rounding certificate contract (pure-core assumption layer vs research-stage IEEE-754)",
            ],
            "cost_model": _polydag_cost_model(include_bf16_research_track=False),
            "io_semantics": _polydag_io_semantics(),
            "sbean_representation": _polydag_sbean_representation(),
            "verification_strategy": _polydag_verification_strategy(),
            "security_invariants": _base_security_invariants(),
            "cases": [
                {
                    "case_id": "ML061-v2-1",
                    "difficulty_tier": "Tier 4",
                    "m": 1,
                    "n": 1,
                    "domain_scale": 10000,
                    "spectral_intervals": [[100, 10000]],
                    "eps_num": 1,
                    "eps_den": 20,
                    "max_deriv_num": 12,
                    "max_deriv_den": 1,
                    "max_intermediate_norm_num": 4,
                    "max_intermediate_norm_den": 1,
                    "max_live_mem": 6,
                    "memory_weight": 0,
                    "max_nodes": 32,
                    "max_lin_ops": 64,
                    "track_mode": "exact_rational_core",
                    "rationale": "Square baseline with 10^-2 lower spectral cutoff rewarding shared-intermediate DAGs.",
                },
                {
                    "case_id": "ML061-v2-2",
                    "difficulty_tier": "Tier 5",
                    "m": 4,
                    "n": 1,
                    "domain_scale": 10000,
                    "spectral_intervals": [[10, 10000]],
                    "eps_num": 1,
                    "eps_den": 20,
                    "max_deriv_num": 20,
                    "max_deriv_den": 1,
                    "max_intermediate_norm_num": 8,
                    "max_intermediate_norm_den": 1,
                    "max_live_mem": 20,
                    "memory_weight": 0,
                    "max_nodes": 40,
                    "max_lin_ops": 96,
                    "track_mode": "exact_rational_core",
                    "rationale": "Tall rectangular 4:1 matrix over [10^-3, 1]; gram_r (G=X^T X) saves ~10x FLOPs and 6x memory vs gram_l.",
                },
                {
                    "case_id": "ML061-v2-3",
                    "difficulty_tier": "Frontier",
                    "m": 1,
                    "n": 4,
                    "domain_scale": 10000,
                    "spectral_intervals": [[10, 500], [5000, 10000]],
                    "eps_num": 1,
                    "eps_den": 25,
                    "max_deriv_num": 20,
                    "max_deriv_den": 1,
                    "max_intermediate_norm_num": 8,
                    "max_intermediate_norm_den": 1,
                    "max_live_mem": 20,
                    "memory_weight": 0,
                    "max_nodes": 44,
                    "max_lin_ops": 96,
                    "track_mode": "exact_rational_core",
                    "rationale": "Wide rectangular 1:4 matrix with bimodal spectrum [10^-3, 0.05] union [0.5, 1.0]; rewards gram_l and gap-aware DAGs.",
                },
            ],
            "baseline_and_reference_plan": {
                "baseline_strategy": "Sequential cubic Newton-Schulz x -> 1.5x - 0.5x^3 lowered naively into PolyDAGApprox (gram_r for m>=n, gram_l for m<n).",
                "reference_strategy": "Composed quintic Muon steps plus Knuth/Paterson-Stockmeyer degree-9 or degree-15 shared-intermediate DAGs; verified via exact Taylor-model checker prior to opening.",
                "numeric_costs_status": "unfrozen_pending_lean_formalization_and_independent_baseline_check",
            },
            "v1_snapshot": _build_v1_snapshot("ML061", headroom_by_id),
        },
        # ------------------------------------------------------------------
        # 2. ML062 v2 — PolyDAGApprox (Newton-Schulz Extreme Conditioning)
        # ------------------------------------------------------------------
        {
            "proposal_id": "ML062-v2-polydag",
            "race_id": "ML062",
            "version": "v2",
            "spec_version": 2,
            "title": "Tight-spectrum and extreme-condition Newton-Schulz DAG discovery (PolyDAGApprox)",
            "checker_family": "PolyDAGApprox",
            "proposed_lean_module": "RaceToZero.Families.PolyDAGApprox",
            "proposed_lean_theorem": "RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound",
            "alg_block": "poly_dag_approx",
            "status": "staged_proposal",
            "active": False,
            "auto_activate": False,
            "preserves_v1_immutable": True,
            "supersedes_ref": "challenges/ML062/v1",
            "readiness_status": "ready_for_lean_formalization",
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": (
                "Staged proposal extending PolyDAGApprox to extreme condition numbers ([10^-3, 1], "
                "[10^-4, 1], bimodal [10^-4, 0.02] union [0.4, 1.0]) with sharp supremum tolerances "
                "(0.02..0.05), strict stability bounds, and a clearly separated research-stage "
                "BF16 rounding-error certificate sub-track (assumed gamma_d operator-norm model)."
            ),
            "honest_scope_disclaimer": (
                "Exact rational singular-value bound on core cases. Case ML062-v2-3 optionally "
                "carries a research-stage BF16 operator-norm perturbation budget that is NOT "
                "equivalent to bit-level IEEE-754 matrix-multiply verification or GPU speedup."
            ),
            "why_v1_is_insufficient": (
                "ML062 v1 stops at sigma_min = 0.06 with sequential degree <= 9 compositions and "
                "no stability or rounding-error controls. At sigma_min = 10^-3 or 10^-4, high-degree "
                "non-stationary DAG sharing is critical, and unconstrained polynomial steepness "
                "blows up intermediate norms and BF16 rounding noise."
            ),
            "key_distinctions_vs_v1": [
                "Condition numbers up to 10^4 (sigma_min = 10^-4) and gapped bimodal spectra",
                "Arbitrary Paterson-Stockmeyer / Knuth / baby-step-giant-step polynomial DAGs",
                "Pareto frontier tracking over (FLOP cost, eps_max, max_deriv, peak_live_mem)",
                "Research-stage BF16/FP16 operator-norm perturbation sub-track explicitly tagged",
                "Zero modification to ML062 v1 or its frozen [0.20,1], [0.12,1], [0.06,1] cases",
            ],
            "cost_model": _polydag_cost_model(include_bf16_research_track=True),
            "io_semantics": _polydag_io_semantics(),
            "sbean_representation": _polydag_sbean_representation(),
            "verification_strategy": _polydag_verification_strategy(),
            "security_invariants": _base_security_invariants(),
            "cases": [
                {
                    "case_id": "ML062-v2-1",
                    "difficulty_tier": "Tier 5",
                    "m": 1,
                    "n": 1,
                    "domain_scale": 10000,
                    "spectral_intervals": [[10, 10000]],
                    "eps_num": 1,
                    "eps_den": 50,
                    "max_deriv_num": 15,
                    "max_deriv_den": 1,
                    "max_intermediate_norm_num": 4,
                    "max_intermediate_norm_den": 1,
                    "max_live_mem": 6,
                    "memory_weight": 0,
                    "max_nodes": 40,
                    "max_lin_ops": 96,
                    "track_mode": "exact_rational_core",
                    "rationale": "Sharp eps=0.02 convergence across [10^-3, 1] under tight derivative and norm limits.",
                },
                {
                    "case_id": "ML062-v2-2",
                    "difficulty_tier": "Frontier",
                    "m": 1,
                    "n": 1,
                    "domain_scale": 10000,
                    "spectral_intervals": [[1, 10000]],
                    "eps_num": 1,
                    "eps_den": 20,
                    "max_deriv_num": 25,
                    "max_deriv_den": 1,
                    "max_intermediate_norm_num": 6,
                    "max_intermediate_norm_den": 1,
                    "max_live_mem": 8,
                    "memory_weight": 0,
                    "max_nodes": 48,
                    "max_lin_ops": 128,
                    "track_mode": "exact_rational_core",
                    "rationale": "Extreme 10^4 condition number [10^-4, 1] stressing Taylor-model precision and DAG composition depth.",
                },
                {
                    "case_id": "ML062-v2-3",
                    "difficulty_tier": "Frontier",
                    "m": 2,
                    "n": 1,
                    "domain_scale": 10000,
                    "spectral_intervals": [[1, 200], [4000, 10000]],
                    "eps_num": 1,
                    "eps_den": 50,
                    "max_deriv_num": 25,
                    "max_deriv_den": 1,
                    "max_intermediate_norm_num": 6,
                    "max_intermediate_norm_den": 1,
                    "max_live_mem": 12,
                    "memory_weight": 0,
                    "max_nodes": 48,
                    "max_lin_ops": 128,
                    "track_mode": "research_stage_bf16_model",
                    "rounding_model": {
                        "dtype": "bf16",
                        "unit_roundoff_num": 1,
                        "unit_roundoff_den": 128,
                        "d_eff": 128,
                        "assumption": "operator_norm_perturbation_bound_not_ieee754_bit_exact",
                    },
                    "rationale": "Rectangular 2:1 bimodal [10^-4, 0.02] union [0.4, 1.0] with optional BF16 operator-norm perturbation track.",
                },
            ],
            "baseline_and_reference_plan": {
                "baseline_strategy": "Unoptimized cubic Newton-Schulz schedule meeting interval tolerance (or minimal Zolotarev-free odd chain).",
                "reference_strategy": "Non-stationary composed DAG schedules with Paterson-Stockmeyer high-degree blocks and norm-clamped scaling; frozen only after Lean 4.14.0 verification.",
                "numeric_costs_status": "unfrozen_pending_lean_formalization_and_independent_baseline_check",
            },
            "v1_snapshot": _build_v1_snapshot("ML062", headroom_by_id),
        },
        # ------------------------------------------------------------------
        # 3. ML014 v2 — CausalJointBilinear (Causal Fwd+Bwd Linear Layer)
        # ------------------------------------------------------------------
        {
            "proposal_id": "ML014-v2-causal-bilinear",
            "race_id": "ML014",
            "version": "v2",
            "spec_version": 2,
            "title": "Causally constrained joint forward+backward linear-layer bilinear DAG (CausalJointBilinear)",
            "checker_family": "CausalJointBilinear",
            "proposed_lean_module": "RaceToZero.Families.CausalJointBilinear",
            "proposed_lean_theorem": "RaceToZero.Families.CausalJointBilinear.checkCausalJointBilinear_sound",
            "alg_block": "causal_bilin_tensor",
            "status": "staged_proposal",
            "active": False,
            "auto_activate": False,
            "preserves_v1_immutable": True,
            "supersedes_ref": "challenges/ML014/v1",
            "readiness_status": "ready_for_lean_formalization",
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": (
                "Staged proposal enforcing strict two-phase runtime causality on exact integer "
                "rank-R bilinear decompositions of (Y=XW, dX=dY W^T, dW=X^T dY). Phase-1 products "
                "depend strictly on (X, W) with zero dY inputs; forward outputs Y depend strictly "
                "on Phase-1 products; Phase-2 products may use (X, W, dY) and backward outputs "
                "(dX, dW) may reuse Phase-1 intermediates plus Phase-2 products. Preserves identical "
                "shapes (2,2,2), (2,3,2), (2,3,3) for apples-to-apples comparison with ML014 v1 plus "
                "harder rectangular (3,2,4) and an activation-storage-weighted variant."
            ),
            "honest_scope_disclaimer": (
                "Exact integer bilinear forward+backward causality contract only; does not verify "
                "floating-point rounding, memory bandwidth, or GPU wall-clock speedup. ML014 v1 "
                "and its historical records remain completely immutable and separate."
            ),
            "why_v1_is_insufficient": (
                "ML014 v1 (BilinearTensor) checks only global algebraic equality of the stacked "
                "tensor (Y=XW, dX=dY W^T, dW=X^T dY) over xA=[X|dY], xB=[W|dY], C=[Y|dX|dW]. "
                "Because no phase partition is enforced, a submission may legally mix dY into "
                "products contributing to Y (for example m_r = (X_0 + dY_0) * W_0 contributing +1 to "
                "Y_0 and +1 to dX_0, cancelled at Y_0 by m_s = -dY_0 * W_0). That is algebraically "
                "exact yet physically impossible at runtime because dY = dL/dY does not exist "
                "during the forward pass."
            ),
            "key_distinctions_vs_v1": [
                "Explicit partition into phase1_terms and phase2_terms inside .sbean submission",
                "Formal Lean decidable predicate phase1UsesNoDY (u in [0, B*I), v in [0, I*O))",
                "Formal Lean decidable predicate forwardUsesOnlyPhase1 (phase2 w disjoint from [0, B*O))",
                "Corollary theorem causal_forward_independent_of_dY: forall dY1 dY2, eval(phase1, dY1) = eval(phase1, dY2) on Y",
                "Legal Phase-1 product reuse linearly into Phase-2 (dX, dW) outputs, tracked via saved_p1_prod_slots",
                "Apples-to-apples (2,2,2), (2,3,2), (2,3,3) cases matching ML014 v1 indices exactly",
                "Optional peak activation storage cost variant (activation_penalty_weight = 1) on ML014-v2-5",
            ],
            "cost_model": {
                "primary_metric": "causal_rank = |phase1_terms| + |phase2_terms|",
                "direction": "minimize",
                "secondary_constraints": {
                    "max_add_ops": "Same anti-cost-shifting sparse linear add/sub cap as BilinearTensor",
                    "max_coeff_abs": 1000,
                    "max_denom": 1000,
                    "max_saved_activation_slots": "Optional cap on saved_x_slots + saved_w_slots + saved_p1_prod_slots",
                },
                "saved_activation_storage_definition": {
                    "saved_x_slots": "Distinct X indices in [0, B*I) referenced by phase2 term u vectors",
                    "saved_w_slots": "Distinct W indices in [0, I*O) referenced by phase2 term v vectors",
                    "saved_p1_prod_slots": "Distinct Phase-1 terms r whose w vector has a nonzero entry in [B*O, n_c) (dX or dW)",
                    "formula": "saved_activation_slots = saved_x_slots + saved_w_slots + saved_p1_prod_slots",
                    "variant_cost_formula": "total_cost = causal_rank + activation_penalty_weight * saved_activation_slots",
                },
                "proxy_metric_disclaimer": (
                    "Causal bilinear rank and saved activation slots are exact algebraic proxy metrics; "
                    "they do not measure FP16/BF16 numerical error or GPU wall-clock runtime."
                ),
            },
            "io_semantics": {
                "layout_identical_to_ml014_v1": True,
                "input_xA": "concat(vec_rowmajor(X : B x I), vec_rowmajor(dY : B x O)), n_a = B*I + B*O",
                "input_xB": "concat(vec_rowmajor(W : I x O), vec_rowmajor(dY : B x O)), n_b = I*O + B*O",
                "output_C": "concat(vec_rowmajor(Y : B x O), vec_rowmajor(dX : B x I), vec_rowmajor(dW : I x O)), n_c = B*O + B*I + I*O",
                "targets": {"Y": "X @ W", "dX": "dY @ W^T", "dW": "X^T @ dY"},
                "causal_semantics": {
                    "phase1_allowed_inputs": ["X", "W"],
                    "phase1_allowed_outputs": ["Y", "saved_intermediates_to_dX_dW"],
                    "phase2_allowed_inputs": ["X", "W", "dY", "saved_phase1_intermediates"],
                    "phase2_allowed_outputs": ["dX", "dW"],
                },
            },
            "sbean_representation": {
                "sbean_version": 2,
                "header_kind": "alg",
                "alg_block": "causal_bilin_tensor",
                "reuses_upstream_bean_primitives": [
                    "Canonical strictly-increasing sparse vector format [(idx, coeff), ...] from bilin_tensor",
                    "Exact integer denom >= 1 scaling convention from BilinearTensor",
                ],
                "syntax_outline": (
                    "causal_bilin_tensor name(b: B, i: I, o: O, denom: D) { "
                    "phase1 { term(u, v, w); ... } "
                    "phase2 { term(u, v, w); ... } }"
                ),
                "hard_structural_limits": {
                    "max_dim": 64,
                    "max_total_rank": 128,
                    "max_denom": 1_000_000,
                    "max_coeff_abs": 1_000_000,
                    "max_sbean_bytes": 65_536,
                },
                "disallowed_constructs": [
                    "Any dY index in phase1 u or v vectors",
                    "Any Y index in phase2 w vectors",
                    "Unsorted, duplicate, or zero sparse vector entries",
                    "Arbitrary code, externs, imports, floats, or hooks",
                ],
            },
            "verification_strategy": {
                "lean_version": "4.14.0",
                "dependencies": "Reuses RaceToZero.Families.BilinearTensor sparse accumulator and soundness lemmas directly (zero Mathlib, zero sorry, zero native_decide).",
                "new_decidable_predicates": [
                    "sparseInRange lo hi v : Bool",
                    "sparseDisjointRange lo hi v : Bool",
                    "phase1UsesNoDY xLen wLen phase1 : Bool",
                    "forwardUsesOnlyPhase1 yLen phase2 : Bool",
                    "savedActivationSlots xLen wLen yLen phase1 phase2 : Nat",
                ],
                "soundness_theorems": [
                    "checkCausalJointBilinear_sound (reuses BilinearTensor.checkBilinearTensor_sound on phase1 ++ phase2)",
                    "causal_forward_independent_of_dY (evalBilinTerms phase1 invariant under arbitrary dY replacement on all c < yLen)",
                    "causal_rejects_dy_in_forward (witness theorem showing phase1UsesNoDY && forwardUsesOnlyPhase1 excludes dY-in-forward mixing)",
                ],
                "estimated_lean_replay_budget": "< 4s CPU for (2,2,2), (2,3,2), (2,3,3), (3,2,4) in 4-slice Lean chunks.",
            },
            "security_invariants": _base_security_invariants(),
            "cases": [
                {
                    "case_id": "ML014-v2-1",
                    "difficulty_tier": "Tier 3",
                    "batch": 2,
                    "in_dim": 2,
                    "out_dim": 2,
                    "n_a": 8,
                    "n_b": 8,
                    "n_c": 12,
                    "naive_rank": 24,
                    "v1_reference_rank": 21,
                    "activation_penalty_weight": 0,
                    "max_saved_activation_slots": 64,
                    "max_rank": 24,
                    "max_add_ops": 246,
                    "max_coeff_abs": 1000,
                    "max_denom": 1000,
                    "rationale": "Exact apples-to-apples match to ML014-1 (2,2,2); unrestricted vs causal rank directly comparable.",
                },
                {
                    "case_id": "ML014-v2-2",
                    "difficulty_tier": "Tier 4",
                    "batch": 2,
                    "in_dim": 3,
                    "out_dim": 2,
                    "n_a": 10,
                    "n_b": 10,
                    "n_c": 16,
                    "naive_rank": 36,
                    "v1_reference_rank": 33,
                    "activation_penalty_weight": 0,
                    "max_saved_activation_slots": 64,
                    "max_rank": 36,
                    "max_add_ops": 254,
                    "max_coeff_abs": 1000,
                    "max_denom": 1000,
                    "rationale": "Exact apples-to-apples match to ML014-2 (2,3,2).",
                },
                {
                    "case_id": "ML014-v2-3",
                    "difficulty_tier": "Frontier",
                    "batch": 2,
                    "in_dim": 3,
                    "out_dim": 3,
                    "n_a": 12,
                    "n_b": 15,
                    "n_c": 21,
                    "naive_rank": 54,
                    "v1_reference_rank": 45,
                    "activation_penalty_weight": 0,
                    "max_saved_activation_slots": 64,
                    "max_rank": 54,
                    "max_add_ops": 408,
                    "max_coeff_abs": 1000,
                    "max_denom": 1000,
                    "rationale": "Exact apples-to-apples match to ML014-3 (2,3,3).",
                },
                {
                    "case_id": "ML014-v2-4",
                    "difficulty_tier": "Frontier",
                    "batch": 3,
                    "in_dim": 2,
                    "out_dim": 4,
                    "n_a": 18,
                    "n_b": 20,
                    "n_c": 26,
                    "naive_rank": 72,
                    "v1_reference_rank": None,
                    "activation_penalty_weight": 0,
                    "max_saved_activation_slots": 96,
                    "max_rank": 72,
                    "max_add_ops": 640,
                    "max_coeff_abs": 1000,
                    "max_denom": 1000,
                    "rationale": "Harder rectangular (B,I,O) = (3,2,4) shape testing asymmetric fwd/bwd sharing without dY leakage.",
                },
                {
                    "case_id": "ML014-v2-5",
                    "difficulty_tier": "Frontier",
                    "batch": 2,
                    "in_dim": 3,
                    "out_dim": 3,
                    "n_a": 12,
                    "n_b": 15,
                    "n_c": 21,
                    "naive_rank": 54,
                    "v1_reference_rank": 45,
                    "activation_penalty_weight": 1,
                    "max_saved_activation_slots": 24,
                    "max_rank": 54,
                    "max_add_ops": 408,
                    "max_coeff_abs": 1000,
                    "max_denom": 1000,
                    "rationale": "Activation-storage-weighted variant (rank + saved_activation_slots) pricing Phase-1 intermediates kept for backward.",
                },
            ],
            "baseline_and_reference_plan": {
                "baseline_strategy": "Naive 3-GEMM schoolbook split (phase1 = XW, phase2 = dY W^T + X^T dY): 24 / 36 / 54 / 72 / 54+15.",
                "reference_strategy": "Separate fast-matmul causal baseline (Strassen 7+14=21 on 2x2x2, 11+22=33 on 2x3x2, Hopcroft-Kerr 15+30=45 on 2x3x3); strictly causal with 0 Phase-1 cross-reuse.",
                "open_question": "Whether causally reusing Phase-1 products linearly inside joint (dX, dW) Phase-2 factoring beats R(Y) + R(dX) + R(dW) without violating phase1UsesNoDY.",
                "numeric_costs_status": "naive_splits_and_ml014_v1_strassen_2x2x2_verified_by_prototype_rest_pending_lean",
            },
            "v1_snapshot": _build_v1_snapshot("ML014", headroom_by_id),
        },
        # ------------------------------------------------------------------
        # 4. Next-Step Design-Stage Successors (Crisp, Non-Duplicative w/ Wave C)
        # ------------------------------------------------------------------
        {
            "proposal_id": "ML042-v2-hadamard-conference",
            "race_id": "ML042",
            "version": "v2",
            "spec_version": 2,
            "title": "General-order Hadamard and conference matrix circuits (chunked ArithmeticCircuit)",
            "checker_family": "ArithmeticCircuit",
            "proposed_lean_module": "RaceToZero.Families.ArithmeticCircuit",
            "proposed_lean_theorem": "RaceToZero.Families.ArithmeticCircuit.checkLinearDAGWitness_sound",
            "alg_block": "dag",
            "status": "staged_proposal",
            "active": False,
            "auto_activate": False,
            "preserves_v1_immutable": True,
            "supersedes_ref": "challenges/ML042/v1",
            "readiness_status": "design_stage",
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": (
                "Design-stage successor extending ML042 v1 (Paley Hadamard orders 8, 12, 20) to "
                "non-power-of-two Hadamard orders 24, 28, 36 and symmetric/skew conference matrices "
                "(orders 14, 18, 26) using chunked ArithmeticCircuit witness replay, plus held-out "
                "orders. Non-duplicative with Wave C ML069/ML072/ML074/ML075 (recurrence/retention)."
            ),
            "honest_scope_disclaimer": "Exact integer add/sub op count only; does not verify floating-point rounding or GPU tensor-core latency.",
            "why_v1_is_insufficient": "ML042 v1 stops at order 20 without conference matrices (zero diagonal, +/-1 off-diagonal) or chunked scaling.",
            "key_distinctions_vs_v1": [
                "Orders 24, 28, 36 Hadamard matrices + Paley conference matrices C_14, C_18, C_26",
                "Uses chunked witness proofs (checkLinearDAGWitness_sound) past 64 ops",
                "Separates in-distribution orders from held-out order evaluation",
            ],
            "cost_model": {"primary_metric": "total_add_sub_ops", "direction": "minimize", "secondary_constraints": {"max_l1": "scaled per order", "max_depth": "optional depth-bounded variant"}},
            "io_semantics": {"input": "x in Z^n", "output": "H x or C x in Z^n (exact integer linear map)"},
            "sbean_representation": {"sbean_version": 2, "header_kind": "alg", "alg_block": "dag", "hard_structural_limits": {"max_nodes": 4096}},
            "verification_strategy": {"lean_version": "4.14.0", "method": "Existing chunked linear DAG witness verifier (no new Lean module required)."},
            "security_invariants": _base_security_invariants(),
            "cases": [
                {"case_id": "ML042-v2-1", "difficulty_tier": "Tier 5", "matrix_kind": "paley_conference", "order": 14},
                {"case_id": "ML042-v2-2", "difficulty_tier": "Frontier", "matrix_kind": "hadamard", "order": 28},
                {"case_id": "ML042-v2-3", "difficulty_tier": "Frontier", "matrix_kind": "paley_conference", "order": 26},
            ],
            "baseline_and_reference_plan": {"baseline_strategy": "Row-wise naive add/sub", "reference_strategy": "Signed-pair Paar CSE + cyclic symmetry", "numeric_costs_status": "design_stage_uncomputed"},
            "v1_snapshot": _build_v1_snapshot("ML042", headroom_by_id),
        },
        {
            "proposal_id": "ML005-v2-heldout-ternary",
            "race_id": "ML005",
            "version": "v2",
            "spec_version": 2,
            "title": "Structured ternary linear circuits over held-out unseen matrices",
            "checker_family": "QuantizedLinear",
            "proposed_lean_module": "RaceToZero.Families.QuantizedLinear",
            "proposed_lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
            "alg_block": "quant_linear",
            "status": "staged_proposal",
            "active": False,
            "auto_activate": False,
            "preserves_v1_immutable": True,
            "supersedes_ref": "challenges/ML005/v1",
            "readiness_status": "design_stage",
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": (
                "Design-stage successor adding held-out unseen structured ternary matrices (block-circulant, "
                "Kronecker, low-rank+sparse {-1,0,+1}) beyond ML005 v1's 3 fixed instances, with strict "
                "depth and L1 overflow bounds. Complements GEN03 (general Z sparse GEMV) and avoids Wave C ML008/ML035 (INT2/low-bit packing)."
            ),
            "honest_scope_disclaimer": "Exact integer shift-add circuit abstraction; held-out matrix ranking is empirical_sampled_generalisation, not a universal complexity proof.",
            "why_v1_is_insufficient": "ML005 v1 tests only 3 fixed matrices, allowing instance-specific lookup optimization rather than general ternary CSE structure.",
            "key_distinctions_vs_v1": [
                "Public + held-out structured ternary matrix split (commit-reveal confirmation)",
                "Distinct Kronecker and low-rank+sparse ternary families",
                "Non-duplicative with GEN03 (adds ternary depth/L1 constraints) and Wave C ML008/ML035",
            ],
            "cost_model": {"primary_metric": "total_shift_add_ops", "direction": "minimize", "secondary_constraints": {"max_depth": "bounded", "max_l1_norm": "bounded"}},
            "io_semantics": {"input": "x in Z^{n_in}", "output": "W x in Z^{n_out} with W in {-1, 0, +1}^{n_out x n_in}"},
            "sbean_representation": {"sbean_version": 2, "header_kind": "alg", "alg_block": "quant_linear", "hard_structural_limits": {"max_ops": 1024, "max_io": 128}},
            "verification_strategy": {"lean_version": "4.14.0", "method": "Per-instance QuantizedLinear replay on every public and revealed confirmation matrix."},
            "security_invariants": _base_security_invariants(),
            "cases": [
                {"case_id": "ML005-v2-1", "difficulty_tier": "Tier 4", "family_kind": "block_circulant_ternary", "n_in": 32, "n_out": 32},
                {"case_id": "ML005-v2-2", "difficulty_tier": "Tier 5", "family_kind": "kronecker_ternary", "n_in": 48, "n_out": 48},
                {"case_id": "ML005-v2-3", "difficulty_tier": "Frontier", "family_kind": "low_rank_plus_sparse_ternary", "n_in": 64, "n_out": 64},
            ],
            "baseline_and_reference_plan": {"baseline_strategy": "Row-wise naive add/sub", "reference_strategy": "Pairwise CSE within depth/L1 budget", "numeric_costs_status": "design_stage_uncomputed"},
            "v1_snapshot": _build_v1_snapshot("ML005", headroom_by_id),
        },
        {
            "proposal_id": "ML034-v2-heldout-int4",
            "race_id": "ML034",
            "version": "v2",
            "spec_version": 2,
            "title": "Structured INT4 linear circuits over held-out unseen matrices",
            "checker_family": "QuantizedLinear",
            "proposed_lean_module": "RaceToZero.Families.QuantizedLinear",
            "proposed_lean_theorem": "RaceToZero.Families.QuantizedLinear.checkQuantLinearDAG_sound",
            "alg_block": "quant_linear",
            "status": "staged_proposal",
            "active": False,
            "auto_activate": False,
            "preserves_v1_immutable": True,
            "supersedes_ref": "challenges/ML034/v1",
            "readiness_status": "design_stage",
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": (
                "Design-stage successor extending ML034 v1 (fixed 12x12, 16x16, 24x24 INT4 matrices) "
                "with held-out unseen signed INT4 matrices featuring outlier columns and CSD sharing "
                "opportunities. Distinct from Wave C ML008 (low-bit integer) and ML035 (INT2 packing)."
            ),
            "honest_scope_disclaimer": "Exact integer shift-add circuit abstraction only; excludes FP dequantization scales, bit-packing instructions, and GPU latency.",
            "why_v1_is_insufficient": "Three fixed instances encourage overfitting per-instance CSE tables rather than discovering reusable INT4 bit-plane/CSD reductions.",
            "key_distinctions_vs_v1": [
                "Held-out unseen INT4 matrices (outlier-column + block-correlated regimes)",
                "Harder shapes up to 32x32 subject to <8s Lean replay budget",
                "Explicitly avoids Wave C ML008 and ML035 packing contracts",
            ],
            "cost_model": {"primary_metric": "total_shift_add_ops", "direction": "minimize", "secondary_constraints": {"max_depth": "bounded", "max_l1_norm": "bounded", "max_shift": 6}},
            "io_semantics": {"input": "x in Z^{n_in}", "output": "W x in Z^{n_out} with W in [-8, 7]^{n_out x n_in}"},
            "sbean_representation": {"sbean_version": 2, "header_kind": "alg", "alg_block": "quant_linear", "hard_structural_limits": {"max_ops": 1024, "max_io": 128}},
            "verification_strategy": {"lean_version": "4.14.0", "method": "Per-instance QuantizedLinear replay with chunking if ops > 260."},
            "security_invariants": _base_security_invariants(),
            "cases": [
                {"case_id": "ML034-v2-1", "difficulty_tier": "Tier 4", "family_kind": "outlier_col_int4", "n_in": 20, "n_out": 20},
                {"case_id": "ML034-v2-2", "difficulty_tier": "Tier 5", "family_kind": "block_correlated_int4", "n_in": 24, "n_out": 24},
                {"case_id": "ML034-v2-3", "difficulty_tier": "Frontier", "family_kind": "mixed_outlier_int4", "n_in": 32, "n_out": 32},
            ],
            "baseline_and_reference_plan": {"baseline_strategy": "CSD per-entry shift-add without sharing", "reference_strategy": "Bit-plane + CSD CSE", "numeric_costs_status": "design_stage_uncomputed"},
            "v1_snapshot": _build_v1_snapshot("ML034", headroom_by_id),
        },
        {
            "proposal_id": "A01-v2-live-range-attn",
            "race_id": "A01",
            "version": "v2",
            "spec_version": 2,
            "title": "Capacity-constrained live-range causal attention fwd+bwd scheduling (FusionRematDAG)",
            "checker_family": "FusionRematDAG",
            "proposed_lean_module": "RaceToZero.Families.FusionRematDAG",
            "proposed_lean_theorem": "RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound",
            "alg_block": "fusion_remat_dag",
            "status": "staged_proposal",
            "active": False,
            "auto_activate": False,
            "preserves_v1_immutable": True,
            "supersedes_ref": "challenges/A01/v1",
            "readiness_status": "design_stage",
            "contract_classification": "scheduling_abstraction",
            "executable_scope_note": (
                "Design-stage successor upgrading A01 v1 from unit-slot MemorySchedule to byte-weighted "
                "FusionRematDAG with tight live-range SRAM pressure across Q/K/V/L/O/dO/dQ/dK/dV tiles "
                "and asymmetric per-node recomputation costs. Distinct from Wave C ML024 (sliding-window "
                "tiling) and existing ML017 v1 (single fixed tile-size tuple)."
            ),
            "honest_scope_disclaimer": "Discrete weighted-SRAM scheduling abstraction only; does not verify floating-point softmax, online LSE, autograd derivatives, or GPU wall-clock speedup.",
            "why_v1_is_insufficient": "A01 v1 models all activations as unit size 1 with uniform recompute_cost=1, erasing the huge size gap between LSE statistics (size 1) and attention score/probability matrices (size 4-8).",
            "key_distinctions_vs_v1": [
                "Byte-weighted heterogeneous tensor sizes (LSE vs Q/K/V/O vs S/P/dS/dP tiles)",
                "Per-node asymmetric recomputation costs matching FlashAttention vs materialized backward",
                "Tight live-range SRAM caps forcing genuine selective checkpointing choices",
                "Does not duplicate Wave C ML024 (ExactTilingSchedule) or ML017 v1 fixed topologies",
            ],
            "cost_model": {"primary_metric": "weighted_hbm_io_plus_remat_bytes", "direction": "minimize", "secondary_constraints": {"sram_capacity_bytes": "strict per-step resident sum cap"}},
            "io_semantics": {"input": "Static causal SDPA fwd+bwd DAG with heterogeneous tensor sizes and recompute flags", "output": "Valid load/compute/store/evict schedule producing O, dQ, dK, dV"},
            "sbean_representation": {"sbean_version": 2, "header_kind": "alg", "alg_block": "fusion_remat_dag", "hard_structural_limits": {"max_capacity": 256, "max_instrs": 512}},
            "verification_strategy": {"lean_version": "4.14.0", "method": "Existing FusionRematDAG Lean 4.14.0 simulation replay (no new Lean module required)."},
            "security_invariants": _base_security_invariants(),
            "cases": [
                {"case_id": "A01-v2-1", "difficulty_tier": "Tier 4", "num_tiles_q": 4, "num_tiles_k": 4, "sram_capacity_units": 16},
                {"case_id": "A01-v2-2", "difficulty_tier": "Tier 5", "num_tiles_q": 5, "num_tiles_k": 5, "sram_capacity_units": 18},
                {"case_id": "A01-v2-3", "difficulty_tier": "Frontier", "num_tiles_q": 6, "num_tiles_k": 6, "sram_capacity_units": 20},
            ],
            "baseline_and_reference_plan": {"baseline_strategy": "Materialize S/P in HBM", "reference_strategy": "Tile-fused FlashAttention-style LSE checkpoint + recompute", "numeric_costs_status": "design_stage_uncomputed"},
            "v1_snapshot": _build_v1_snapshot("A01", headroom_by_id),
        },
        {
            "proposal_id": "O02-v2-general-topk-cert",
            "race_id": "O02",
            "version": "v2",
            "spec_version": 2,
            "title": "Unrestricted oblivious top-k comparator network verification (lifting VERIFIER_LIMITED)",
            "checker_family": "ComparatorNetworkExt",
            "proposed_lean_module": "RaceToZero.Families.ComparatorNetworkExt",
            "proposed_lean_theorem": "RaceToZero.Families.ComparatorNetworkExt.checkTopKNetwork_sound",
            "alg_block": "network",
            "status": "staged_proposal",
            "active": False,
            "auto_activate": False,
            "preserves_v1_immutable": True,
            "supersedes_ref": "challenges/O02/v1",
            "readiness_status": "design_stage",
            "contract_classification": "mathematical_subproblem",
            "executable_scope_note": (
                "Design-stage successor addressing O02-2 (VERIFIER_LIMITED) and O02-3 "
                "(POTENTIALLY_VERIFIER_LIMITED), whose current TopKCert grammar rejects valid "
                "non-compositional oblivious top-k networks beyond leaf width 8. Replaces the "
                "restricted tree certificate with a bounded LRAT/UNSAT or symbolic-BDD proof "
                "checker verified in pure-core Lean 4.14.0."
            ),
            "honest_scope_disclaimer": "Oblivious comparator network exact 0-1 verification only; excludes data-dependent branching selection and GPU latency.",
            "why_v1_is_insufficient": "O02 v1's compositional TopKCert grammar cannot verify valid global non-tree top-k networks for width > 8 (documented as VERIFIER_LIMITED on O02-2).",
            "key_distinctions_vs_v1": [
                "Supports arbitrary valid oblivious top-k networks via checkable UNSAT/LRAT/BDD certificates",
                "Eliminates false rejection of globally optimal non-compositional networks",
                "Preserves O02 v1 historical records and VERIFIER_LIMITED audit classification untouched",
            ],
            "cost_model": {"primary_metric": "comparator_count", "direction": "minimize", "secondary_constraints": {"max_depth": "optional", "max_cert_bytes": 65536}},
            "io_semantics": {"input": "Wire sequence of length width", "output": "Top-k smallest elements sorted ascending on wires 0..k-1"},
            "sbean_representation": {"sbean_version": 2, "header_kind": "alg", "alg_block": "network", "hard_structural_limits": {"max_wires": 4096, "max_cert_steps": 65536}},
            "verification_strategy": {"lean_version": "4.14.0", "method": "Proposed pure-core Lean LRAT/RUP or ordered-BDD equivalence checker over the 0-1 principle."},
            "security_invariants": _base_security_invariants(),
            "cases": [
                {"case_id": "O02-v2-1", "difficulty_tier": "Tier 4", "width": 16, "top_k": 3},
                {"case_id": "O02-v2-2", "difficulty_tier": "Tier 5", "width": 32, "top_k": 5},
                {"case_id": "O02-v2-3", "difficulty_tier": "Frontier", "width": 64, "top_k": 8},
            ],
            "baseline_and_reference_plan": {"baseline_strategy": "Existing O02 v1 compositional reference", "reference_strategy": "Globally synthesized non-tree top-k networks with LRAT/BDD proof", "numeric_costs_status": "design_stage_uncomputed"},
            "v1_snapshot": _build_v1_snapshot("O02", headroom_by_id),
        },
        {
            "proposal_id": "H08-v2-scaled-pebbling",
            "race_id": "H08",
            "version": "v2",
            "spec_version": 2,
            "title": "Scaled DAG pebbling beyond solved H08-1 (PROVEN_OPTIMAL successor)",
            "checker_family": "MemorySchedule",
            "proposed_lean_module": "RaceToZero.Families.MemorySchedule",
            "proposed_lean_theorem": "RaceToZero.Families.MemorySchedule.checkMemSchedule_sound",
            "alg_block": "memsched",
            "status": "staged_proposal",
            "active": False,
            "auto_activate": False,
            "preserves_v1_immutable": True,
            "supersedes_ref": "challenges/H08/v1",
            "readiness_status": "design_stage",
            "contract_classification": "scheduling_abstraction",
            "executable_scope_note": (
                "Design-stage successor moving past H08-1 (PROVEN_OPTIMAL at cost 6) to deeper "
                "non-trivial fan-in/fan-out graphs requiring recompute-vs-spill tradeoffs within "
                "MemorySchedule's pure-core Lean replay envelope (~62 nodes / ~212 instrs)."
            ),
            "honest_scope_disclaimer": "Discrete unit-slot fast-memory pebbling abstraction only; does not verify floating-point kernel correctness or GPU latency.",
            "why_v1_is_insufficient": "H08-1 is formally PROVEN_OPTIMAL (lower bound = upper bound = 6), offering zero remaining discovery headroom.",
            "key_distinctions_vs_v1": [
                "Replaces solved tiny H08-1 topology with deeper diamond/butterfly/tree-DAG instances",
                "Uses fresh distinct DAG topologies to avoid equivalence_registry duplicate clusters",
            ],
            "cost_model": {"primary_metric": "fast_memory_transfer_plus_recompute_cost", "direction": "minimize"},
            "io_semantics": {"input": "Static computation DAG with SRAM capacity cap", "output": "Valid load/compute/store/evict schedule"},
            "sbean_representation": {"sbean_version": 2, "header_kind": "alg", "alg_block": "memsched", "hard_structural_limits": {"max_capacity": 64, "max_instrs": 512}},
            "verification_strategy": {"lean_version": "4.14.0", "method": "Existing MemorySchedule Lean 4.14.0 verifier."},
            "security_invariants": _base_security_invariants(),
            "cases": [
                {"case_id": "H08-v2-1", "difficulty_tier": "Tier 4", "num_nodes": 36, "capacity": 5},
                {"case_id": "H08-v2-2", "difficulty_tier": "Tier 5", "num_nodes": 48, "capacity": 6},
                {"case_id": "H08-v2-3", "difficulty_tier": "Frontier", "num_nodes": 60, "capacity": 7},
            ],
            "baseline_and_reference_plan": {"baseline_strategy": "Naive spill-every-value topological order", "reference_strategy": "Belady + selective rematerialisation", "numeric_costs_status": "design_stage_uncomputed"},
            "v1_snapshot": _build_v1_snapshot("H08", headroom_by_id),
        },
        # Wave D staged v2 tighter/coupled successors for shipped-ref optimal v1 families
        *[
            {
                "proposal_id": f"{rid}-v2-{suffix}",
                "race_id": rid,
                "version": "v2",
                "spec_version": 2,
                "title": title,
                "checker_family": fam,
                "proposed_lean_module": f"RaceToZero.Families.{fam}",
                "proposed_lean_theorem": f"RaceToZero.Families.{fam}.{thm}",
                "alg_block": block,
                "status": "staged_proposal",
                "active": False,
                "auto_activate": False,
                "preserves_v1_immutable": True,
                "supersedes_ref": f"challenges/{rid}/v1",
                "readiness_status": "ready_for_lean_formalization",
                "contract_classification": "scheduling_abstraction",
                "executable_scope_note": note,
                "honest_scope_disclaimer": (
                    "Discrete abstract-machine scheduling/packing metric only; does not establish "
                    "floating-point equivalence or measured GPU wall-clock latency speedup."
                ),
                "why_v1_is_insufficient": why,
                "key_distinctions_vs_v1": dists,
                "cost_model": {"primary_metric": metric, "direction": "minimize"},
                "io_semantics": io_sem,
                "sbean_representation": {"sbean_version": 2, "header_kind": "alg", "alg_block": block},
                "verification_strategy": {"lean_version": "4.14.0", "method": f"Pure core Lean 4.14.0 {fam}.{thm}."},
                "security_invariants": _base_security_invariants(),
                "cases": [
                    {"case_id": f"{rid}-v2-1", "difficulty_tier": "Tier 4"},
                    {"case_id": f"{rid}-v2-2", "difficulty_tier": "Tier 5"},
                    {"case_id": f"{rid}-v2-3", "difficulty_tier": "Frontier"},
                ],
                "baseline_and_reference_plan": {
                    "baseline_strategy": "Unoptimized naive v2 schedule",
                    "reference_strategy": "Coupled heuristic reference strictly above trivial lower bound",
                    "numeric_costs_status": "design_stage_uncomputed",
                },
                "v1_snapshot": _build_v1_snapshot(rid, headroom_by_id),
            }
            for rid, suffix, title, fam, thm, block, metric, note, why, dists, io_sem in (
                (
                    "ML024", "coupled-tiling-overlap",
                    "Coupled register/SRAM block-sparse tiling with tile-header overhead",
                    "CoupledHierarchySchedule", "checkHierSchedule_sound", "hier_schedule",
                    "weighted_hbm_sram_remat_cost",
                    "Staged v2 successor introducing tile-metadata HBM reads and SRAM/register reuse beyond ML024 v1 pure active-cell area cover (PROVEN_OPTIMAL at [50, 80, 117]).",
                    "ML024 v1 ExactTilingSchedule area cover equals activeCells with zero overlap or alignment penalty.",
                    ["Coupled HBM/SRAM/register hierarchy", "Includes tile-metadata reload overhead and capacity spills"],
                    {"input": "Block-sparse attention tile DAG", "output": "3-tier hier_schedule trace"},
                ),
                (
                    "ML031", "coupled-kv-hierarchy",
                    "Coupled 3-tier KV-cache paging and rematerialization schedule",
                    "CoupledHierarchySchedule", "checkHierSchedule_sound", "hier_schedule",
                    "weighted_hbm_sram_remat_cost",
                    "Staged v2 successor replacing ML031 v1 mandatory-IO-tight FusionRematDAG (PROVEN_OPTIMAL at [40, 52, 64]) with capacity-constrained 3-tier register/SRAM/HBM paging.",
                    "ML031 v1 SRAM capacity allowed keeping all live intermediates resident, collapsing cost to mandatory transitive IO.",
                    ["Tight register and SRAM capacity caps forcing genuine spill/remat tradeoffs", "Separate w_hbm, w_sram, w_remat weights"],
                    {"input": "KV-cache decode DAG with tight SRAM/reg caps", "output": "3-tier hier_schedule trace"},
                ),
                (
                    "ML032", "overlapped-ring-compute",
                    "Overlapped ring-attention communication and compute makespan",
                    "JointCommComputeSchedule", "checkCommCompSchedule_sound", "comm_comp_schedule",
                    "schedule_makespan",
                    "Staged v2 successor replacing ML032 v1 BSP port-bound ring (PROVEN_OPTIMAL at [48, 110, 196], minEdgeCost=2) with concurrent async send/exec overlap and makespan scoring.",
                    "ML032 v1 BSP cost equaled the exact weighted ingress/egress port lower bound.",
                    ["Asynchronous overlapped send/exec discrete-event makespan", "Coupled tile-attention compute durations and link latencies"],
                    {"input": "Multi-rank ring-attention DAG with link latencies", "output": "comm_comp_schedule event trace"},
                ),
                (
                    "ML053", "coupled-norm-gemm-remat",
                    "Capacity-constrained 3-tier fused RMSNorm/GEMM/SwiGLU rematerialization",
                    "CoupledHierarchySchedule", "checkHierSchedule_sound", "hier_schedule",
                    "weighted_hbm_sram_remat_cost",
                    "Staged v2 successor replacing ML053 v1 mandatory-IO-tight FusionRematDAG (PROVEN_OPTIMAL at [80, 104, 128]) with tight SRAM/register capacity caps requiring selective recomputation.",
                    "ML053 v1 shipped reference achieved the exact mandatory transitive IO lower bound.",
                    ["Strict register/SRAM capacity bottleneck", "Non-trivial rematerialization vs HBM spill Pareto surface"],
                    {"input": "Transformer MLP block DAG", "output": "3-tier hier_schedule trace"},
                ),
                (
                    "ML065", "coupled-adam-state-hierarchy",
                    "Capacity-constrained 3-tier AdamW state-update memory schedule",
                    "CoupledHierarchySchedule", "checkHierSchedule_sound", "hier_schedule",
                    "weighted_hbm_sram_remat_cost",
                    "Staged v2 successor replacing ML065 v1 mandatory-IO-tight FusionRematDAG (PROVEN_OPTIMAL at [52, 78, 104]) with tight 3-tier paging across weights, grads, m, and v tensors.",
                    "ML065 v1 cost matched mandatory input+output bytes with no capacity-induced spills.",
                    ["3-tier HBM/SRAM/register pressure across optimizer states", "Models intermediate register reuse across elementwise updates"],
                    {"input": "Optimizer update DAG", "output": "3-tier hier_schedule trace"},
                ),
                (
                    "ML066", "coupled-muon-state-hierarchy",
                    "Capacity-constrained 3-tier Muon momentum/Newton-Schulz staging schedule",
                    "CoupledHierarchySchedule", "checkHierSchedule_sound", "hier_schedule",
                    "weighted_hbm_sram_remat_cost",
                    "Staged v2 successor replacing ML066 v1 mandatory-IO-tight FusionRematDAG (PROVEN_OPTIMAL at [90, 120, 150]) with tight 3-tier SRAM/register staging and Gram-matrix recompute tradeoffs.",
                    "ML066 v1 cost matched mandatory transitive IO.",
                    ["Tight SRAM capacity requiring Gram-matrix spill vs recompute", "Coupled 3-tier bandwidth weights"],
                    {"input": "Muon optimizer step DAG", "output": "3-tier hier_schedule trace"},
                ),
                (
                    "ML081", "coupled-moe-dispatch-hierarchy",
                    "Coupled MoE token-dispatch buffer packing and SRAM staging",
                    "CoupledHierarchySchedule", "checkHierSchedule_sound", "hier_schedule",
                    "weighted_hbm_sram_remat_cost",
                    "Staged v2 successor replacing ML081 v1 aligned bucket-packing (PROVEN_OPTIMAL at [120, 220, 292]) with coupled dispatch/expert-compute/combine 3-tier memory scheduling.",
                    "ML081 v1 bucket packing achieved the exact minHeightAligned lower bound.",
                    ["Coupled dispatch/compute/combine DAG under tight SRAM/reg limits", "Penalizes unaligned padding via real HBM/SRAM transfers"],
                    {"input": "Grouped MoE dispatch-compute DAG", "output": "3-tier hier_schedule trace"},
                ),
                (
                    "ML085", "overlapped-allgather-compute",
                    "Overlapped tensor-parallel AllGather/ReduceScatter and GEMM makespan",
                    "JointCommComputeSchedule", "checkCommCompSchedule_sound", "comm_comp_schedule",
                    "schedule_makespan",
                    "Staged v2 successor replacing ML085 v1 BSP port-bound collective (PROVEN_OPTIMAL at [51, 115, 203]) with asynchronous overlapped communication-compute makespan scheduling.",
                    "ML085 v1 BSP cost equaled the exact ingress/egress port lower bound.",
                    ["Concurrent send/exec scheduling with port limits and compute slots", "Captures real overlap latency savings unavailable in BSP"],
                    {"input": "Multi-rank TP collective+GEMM DAG", "output": "comm_comp_schedule event trace"},
                ),
            )
        ],
    ]

    return proposals


def build_document() -> dict[str, Any]:
    open_races = _load_json(OPEN_RACES_PATH)
    wave_c = _load_json(WAVE_C_MANIFEST_PATH)
    proposals = _build_proposals()
    counts_by_readiness: dict[str, int] = {}
    for p in proposals:
        st = p["readiness_status"]
        counts_by_readiness[st] = counts_by_readiness.get(st, 0) + 1
    return {
        "schema_version": SCHEMA_VERSION,
        "generator_id": GENERATOR_ID,
        "generator_version": GENERATOR_VERSION,
        "status": "staged_proposal",
        "active": False,
        "auto_activate": False,
        "note": (
            "All entries are strictly staged v2 successor proposals. No frozen v1 challenge, "
            "open_races.json, registry/problems.json, or wave_c/manifest.json has been modified "
            "or activated. Promotion requires founder review, completed Lean 4.14.0 proofs, "
            "independent baseline checks, and explicit versioned release."
        ),
        "reference_open_race_count": open_races["open_race_count"],
        "reference_wave_c_family_count": wave_c["wave_c_family_count"],
        "proposal_count": len(proposals),
        "total_proposed_case_count": sum(len(p["cases"]) for p in proposals),
        "counts_by_readiness_status": dict(sorted(counts_by_readiness.items())),
        "proposals": proposals,
    }


def validate_document(doc: dict[str, Any]) -> list[str]:
    """Validate schema, staging flags, security invariants, v1 immutability, and zero collisions."""
    errors: list[str] = []

    if doc.get("schema_version") != SCHEMA_VERSION:
        errors.append(f"Unexpected schema_version: {doc.get('schema_version')!r}")
    if doc.get("status") != "staged_proposal":
        errors.append(f"Top-level status must be 'staged_proposal', got {doc.get('status')!r}")
    if doc.get("active") is not False:
        errors.append("Top-level active must be False")
    if doc.get("auto_activate") is not False:
        errors.append("Top-level auto_activate must be False")

    open_races = _load_json(OPEN_RACES_PATH)
    wave_c = _load_json(WAVE_C_MANIFEST_PATH)
    headroom_by_id = _load_json(HEADROOM_REPORT_PATH).get("by_race_id", {})

    open_versions: set[tuple[str, str]] = set()
    open_spec_versions: set[tuple[str, int]] = set()
    open_case_ids: set[str] = set()
    for r in open_races.get("races", []):
        rid = r["race_id"]
        open_versions.add((rid, r["version"]))
        open_spec_versions.add((rid, int(r["spec_version"])))
        for c in r.get("cases", []):
            open_case_ids.add(c["case_id"])

    wc_race_ids: set[str] = set()
    wc_versions: set[tuple[str, str]] = set()
    wc_case_ids: set[str] = set()
    for f in wave_c.get("families", []):
        rid = f["race_id"]
        wc_race_ids.add(rid)
        wc_versions.add((rid, "v1"))
        for c in f.get("cases", []):
            wc_case_ids.add(c["case_id"])

    seen_proposal_ids: set[str] = set()
    seen_race_versions: set[tuple[str, str]] = set()
    seen_case_ids: set[str] = set()

    proposals = doc.get("proposals", [])
    if not isinstance(proposals, list) or not proposals:
        errors.append("proposals must be a non-empty list")
        return errors

    for p in proposals:
        pid = p.get("proposal_id", "<missing>")
        for field in REQUIRED_PROPOSAL_FIELDS:
            if field not in p:
                errors.append(f"{pid}: missing required field '{field}'")

        if p.get("status") != "staged_proposal":
            errors.append(f"{pid}: status must be 'staged_proposal'")
        if p.get("active") is not False:
            errors.append(f"{pid}: active must be False")
        if p.get("auto_activate") is not False:
            errors.append(f"{pid}: auto_activate must be False")
        if p.get("preserves_v1_immutable") is not True:
            errors.append(f"{pid}: preserves_v1_immutable must be True")
        if p.get("readiness_status") not in ALLOWED_READINESS_STATUSES:
            errors.append(f"{pid}: invalid readiness_status {p.get('readiness_status')!r}")
        if p.get("contract_classification") not in ALLOWED_CONTRACT_CLASSIFICATIONS:
            errors.append(
                f"{pid}: invalid contract_classification {p.get('contract_classification')!r}"
            )

        # Security invariants
        sec = p.get("security_invariants", {})
        for k, expected in REQUIRED_SECURITY_INVARIANTS.items():
            if sec.get(k) != expected:
                errors.append(f"{pid}: security_invariants[{k!r}] must be {expected!r}, got {sec.get(k)!r}")

        # Unique proposal ID and (race_id, version) collision checks
        if pid in seen_proposal_ids:
            errors.append(f"Duplicate proposal_id: {pid}")
        seen_proposal_ids.add(pid)

        rid = p.get("race_id")
        ver = p.get("version")
        sver = p.get("spec_version")
        if (rid, ver) in seen_race_versions:
            errors.append(f"Duplicate proposed (race_id, version): {(rid, ver)}")
        seen_race_versions.add((rid, ver))

        if (rid, ver) in open_versions:
            errors.append(f"{pid}: collides with open_races (race_id, version)={(rid, ver)}")
        if isinstance(sver, int) and (rid, sver) in open_spec_versions:
            errors.append(f"{pid}: collides with open_races (race_id, spec_version)={(rid, sver)}")
        if (rid, ver) in wc_versions:
            errors.append(f"{pid}: overlaps with wave_c manifest (race_id, version)={(rid, ver)!r}")

        # Case ID uniqueness & collisions
        cases = p.get("cases", [])
        if not isinstance(cases, list) or not cases:
            errors.append(f"{pid}: cases must be a non-empty list")
        for c in cases:
            cid = c.get("case_id")
            if not cid:
                errors.append(f"{pid}: case missing case_id")
                continue
            if cid in seen_case_ids:
                errors.append(f"{pid}: duplicate case_id {cid}")
            if cid in open_case_ids:
                errors.append(f"{pid}: case_id {cid} collides with open_races.json")
            if cid in wc_case_ids:
                errors.append(f"{pid}: case_id {cid} collides with wave_c/manifest.json")
            seen_case_ids.add(cid)

        # Verify frozen v1 snapshot integrity
        if isinstance(rid, str):
            expected_snap = _build_v1_snapshot(rid, headroom_by_id)
            if p.get("v1_snapshot") != expected_snap:
                errors.append(f"{pid}: v1_snapshot mismatch against disk challenges/{rid}/v1/cases.json")

        # Exact cost model / scope disclaimer presence
        if not p.get("cost_model") or not p.get("cost_model", {}).get("primary_metric"):
            errors.append(f"{pid}: cost_model.primary_metric is required")
        if not p.get("honest_scope_disclaimer"):
            errors.append(f"{pid}: honest_scope_disclaimer must be non-empty")

    if doc.get("proposal_count") != len(proposals):
        errors.append("proposal_count does not match len(proposals)")
    if doc.get("total_proposed_case_count") != len(seen_case_ids):
        errors.append("total_proposed_case_count does not match total unique cases")

    return errors


def _render_json(doc: dict[str, Any]) -> str:
    return json.dumps(doc, indent=2, ensure_ascii=True) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="Write challenges/successors/proposals.json")
    mode.add_argument("--check", action="store_true", help="Validate schema, determinism, invariants, and collisions")
    args = parser.parse_args(argv)

    doc = build_document()
    errors = validate_document(doc)
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    rendered = _render_json(doc)
    if args.write:
        OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
        OUTPUT_PATH.write_text(rendered, encoding="utf-8")
        print(
            f"WROTE {OUTPUT_PATH} ({doc['proposal_count']} proposals, "
            f"{doc['total_proposed_case_count']} cases, status={doc['status']})"
        )
        return 0

    if not OUTPUT_PATH.is_file():
        print(f"ERROR: {OUTPUT_PATH} does not exist; run with --write first.", file=sys.stderr)
        return 1
    existing = OUTPUT_PATH.read_text(encoding="utf-8")
    if existing != rendered:
        print(
            f"ERROR: {OUTPUT_PATH} is out of date vs deterministic generator output.",
            file=sys.stderr,
        )
        return 1
    print(
        f"OK: {OUTPUT_PATH} verified ({doc['proposal_count']} staged proposals, "
        f"{doc['total_proposed_case_count']} proposed cases, 0 collisions, frozen v1 untouched)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
