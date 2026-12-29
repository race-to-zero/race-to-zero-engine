# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic generator for challenges/contracts/races.json.

Reads challenges/registry/problems.json and reviewed specs under
challenges/specs/ to emit the single authoritative contract registry
for all 144 proposed families plus the 3 unranked tutorials.

No metrics are fabricated and no draft race is ever activated: every
catalogue family emits activation_status="draft".

Usage:
    python3 -m challenges.contracts.generate_contracts
    python3 -m challenges.contracts.generate_contracts --check
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

from challenges.contracts import DEFAULT_RESOURCE_LIMITS, VERIFICATION_DIMENSIONS
from challenges.registry.validator import (
    DEFAULT_PROBLEMS_PATH,
    DEFAULT_SPECS_DIR,
    load_json_strict,
    validate_registry,
)

OUTPUT_PATH = Path(__file__).resolve().parent / "races.json"

# Exact training/gradient families audited against challenges/registry/problems.json
# (originally 35 from sbean.py; expanded to 36 after D05 student-derivative reconciliation).
TRAINING_BACKWARD_RATIONALE: dict[str, tuple[list[str], str]] = {
    "A01": (
        ["dQ", "dK", "dV"],
        "Causal SDPA training explicitly requires backward gradients dQ, dK, and dV alongside forward O.",
    ),
    "A02": (
        ["dQ", "dK", "dV"],
        "Grouped-query attention backward accumulates dK/dV across query-head groups and preserves dQ.",
    ),
    "A03": (
        ["dQ", "dK", "dV"],
        "Window plus prefix attention requires matching normalisation and gradients in backward.",
    ),
    "B02": (
        ["dX"],
        "Softmax backward explicitly computes input gradients via row Jacobian-vector product.",
    ),
    "B03": (
        ["d_residual", "d_input"],
        "Dropout and residual addition requires both backward branches for each supplied mask.",
    ),
    "B04": (
        ["dX", "dBias"],
        "Bias and GELU training requires input and bias derivatives.",
    ),
    "B06": (
        ["dImage", "dGrid"],
        "Grid sampling backward explicitly requires image and coordinate gradients.",
    ),
    "C01": (
        ["dW"],
        "Convolution weight gradient computes every filter gradient with frozen summation order.",
    ),
    "C05": (
        ["dX"],
        "Max pooling with backward accumulates input gradients to first winning indices.",
    ),
    "C08": (
        ["dX", "dScale", "dShift"],
        "Group normalisation training requires input, scale, and shift gradients in backward.",
    ),
    "D01": (
        ["dPolicy_logp"],
        "Direct preference optimisation requires policy gradients with frozen reference log probabilities.",
    ),
    "D02": (
        ["dLogits"],
        "Focal loss requires logits gradients including ignored labels.",
    ),
    "D04": (
        ["dEmbedA", "dEmbedB"],
        "Symmetric contrastive loss requires both embedding gradients at fixed temperature.",
    ),
    "D05": (
        ["dStudent_logits"],
        "Distillation KL divergence explicitly requires student derivatives alongside temperature-scaled divergence.",
    ),
    "D07": (
        ["dProbs"],
        "Soft Dice overlap loss requires probability gradients with fixed smoothing.",
    ),
    "D08": (
        ["dLogp"],
        "Group relative policy loss requires masked log-probability gradients.",
    ),
    "E02": (
        ["grad_in_coalesced"],
        "Optimiser step consuming sparse gradients; sbean bwd_dag guard enforced for gradient-path safety (not a forward-to-backward autograd derivative).",
    ),
    "E04": (
        ["gram_left_from_grad", "gram_right_from_grad"],
        "Shampoo statistics consumes gradients to compute Gram matrices; sbean bwd_dag guard enforced (gradient-path family).",
    ),
    "E07": (
        ["grad_scaled"],
        "Global gradient clipping consumes and rescales gradients across tensors; sbean bwd_dag guard enforced.",
    ),
    "F01": (
        ["dResidual", "dX", "dWeight"],
        "Residual plus RMSNorm explicitly requires all gradients alongside residual and normalised output.",
    ),
    "F02": (
        ["dW_gate", "dW_up", "dX"],
        "SwiGLU projection explicitly preserves both weight gradients and the sum of input gradients.",
    ),
    "F03": (
        ["dX", "dW"],
        "Linear cross-entropy explicitly requires stable loss, dX, and dW.",
    ),
    "F04": (
        ["dQ", "dK"],
        "Rotary embeddings with QKV packing requires inverse gradient rotation.",
    ),
    "F05": (
        ["dX", "dScale", "dBias"],
        "LayerNorm backward explicitly computes dX, dScale, and dBias.",
    ),
    "M02": (
        ["dX", "dW"],
        "GEMM training projection jointly schedules forward Y with backward dX and dW.",
    ),
    "M05": (
        ["dX", "dA", "dB"],
        "Low-rank adapter training returns Y and all three gradients for XAB.",
    ),
    "P01": (
        ["grad_reduced"],
        "Gradient all-reduce communicates and reduces gradient vectors across ranks; sbean bwd_dag guard enforced.",
    ),
    "P06": (
        ["dLogits_local"],
        "Vocabulary-parallel loss requires each shard's local logits gradient.",
    ),
    "P08": (
        ["backward_activation_grads"],
        "Pipeline activation rematerialisation must rebuild all backward dependencies without changing gradients.",
    ),
    "Q07": (
        ["dX_surrogate"],
        "Fake quantisation training requires the specified surrogate derivative in backward.",
    ),
    "Q08": (
        ["grad_quant_codes", "residual_updated"],
        "Gradient compression with residuals consumes gradients and updates error feedback; sbean bwd_dag guard enforced.",
    ),
    "R02": (
        ["dX", "dH_prev", "dC_prev", "dParams"],
        "LSTM training step requires input, state, and parameter gradients in reverse sweep.",
    ),
    "R06": (
        ["dW", "dX"],
        "Recurrent backpropagation requires all weight and input gradients with fixed derivative at zero.",
    ),
    "S04": (
        ["dX", "dWeight"],
        "Short causal convolution requires backward without using future samples.",
    ),
    "V02": (
        ["dTable"],
        "Embedding table backward requires deterministic per-row accumulated gradients.",
    ),
    "V03": (
        ["dX"],
        "Factorisation machine interactions requires feature gradients alongside pair score.",
    ),
}

FORWARD_DIRECTIONAL_DERIVATIVE_RATIONALE: dict[str, str] = {
    "K07": (
        "Forward directional derivative (Hessian-vector product, HVP) of the regularised "
        "logistic objective — requires_backward stays false; distinct from full logistic/softmax "
        "fitting (ML06) and from training backward DAGs."
    ),
}

# Families whose registry descriptions warrant explicit review notes (not silently changed)
REVIEW_NOTES: dict[str, str] = {
    "B01": "Title says 'Batch normalisation training', but required_result specifies normalised outputs and running buffers without explicit dX/dScale/dBias. Not in TRAINING_BACKWARD_RATIONALE; clarify before activation.",
    "D03": "CTC alignment specifies forward/reverse alignment tables returning loss and posteriors; confirm whether input logits gradient is also required before activation.",
    "V04": "Sampled dense matrix product references a 'sparse training pattern' but required_result describes forward dot-product values only; verify whether backward dX/dY is required before activation.",
    "K07": FORWARD_DIRECTIONAL_DERIVATIVE_RATIONALE["K07"],
    "E08": "proposed_work_unit is null in problems.json; timing-only until a non-trivial work metric is approved.",
    "M01": "proposed_work_unit is null in problems.json; timing-only until a modelled block-transfer metric is approved.",
}

# Curated exact input/output specifications for pilot & draft-spec families.
# All other families derive transparent draft entries directly from problems.json.
CURATED_IO: dict[str, dict[str, Any]] = {
    "A01": {
        "required_inputs": [
            "Q: contiguous BHSD bf16 [B, H, N, D]",
            "K: contiguous BHSD bf16 [B, H, N, D]",
            "V: contiguous BHSD bf16 [B, H, N, D]",
            "dO: contiguous BHSD bf16 [B, H, N, D] (upstream output gradient)",
            "causal_mask: j <= i (diagonal included), dropout=0",
        ],
        "required_outputs": [
            "O: contiguous BHSD bf16 [B, H, N, D]",
            "LSE: fp32 log-sum-exp statistics [B, H, N] (if needed by backward schedule)",
        ],
        "accepted_kinds": ["alg", "json_plan", "bean", "cbean"],
        "accepted_kinds_rationale": "Open discrete fwd+bwd activation-checkpointing v1 subproblem accepts native Safe Bean v2 (#@kind alg: memsched, RaceToZero.Families.MemorySchedule); draft tile plans use bounded JSON (RaceToZero.A01Training); full FP32/BF16 forward+backward kernels remain draft bean/cbean.",
        "numerical_contract": {
            "model": "bf16_io_fp32_accum_pending_freeze",
            "exact_arithmetic": False,
            "error_bound": "pending_review (rtol/atol not yet frozen)",
            "notes": "No inference of bitwise BF16 equivalence from real-arithmetic proof; reduction order must be explicit per plan.",
        },
    },
    "M01": {
        "required_inputs": [
            "W: row-major bf16 [out, in] (4096x4096 or 11008x4096), rotated beyond L2",
            "x: bf16 [in] single decoding vector",
        ],
        "required_outputs": [
            "y: bf16 [out] under matched fp32 accumulation and output policy",
        ],
        "accepted_kinds": ["cbean", "bean"],
        "accepted_kinds_rationale": "Timing-only streaming GEMV schedule search prefers CuBeans/cbean capsules; Bean source allowed under workspace cap.",
        "numerical_contract": {
            "model": "bf16_io_fp32_accum_pending_freeze",
            "exact_arithmetic": False,
            "error_bound": "pending_review (rtol/atol not yet frozen)",
            "notes": "Timing-only race (proposed_work_unit is null); L2 weight rotation mandatory for every timed call.",
        },
    },
    "M02": {
        "required_inputs": [
            "X: bf16 [M, 4096] (M in {128, 2048}), no bias",
            "W: bf16 [11008, 4096]",
            "dY: bf16 [M, 11008] (upstream output gradient)",
        ],
        "required_outputs": [
            "Y: bf16 [M, 11008] = X @ W^T with fixed strides",
        ],
        "accepted_kinds": ["bean", "cbean"],
        "accepted_kinds_rationale": "Training GEMM schedule and layout-conversion plans accepted as Bean or cbean capsules once checker and baseline are approved.",
        "numerical_contract": {
            "model": "bf16_io_fp32_accum_pending_freeze",
            "exact_arithmetic": False,
            "error_bound": "pending_review (rtol/atol not yet frozen)",
            "notes": "Forward-only savings may never be advertised as training performance; fixed strides required for Y, dX, and dW.",
        },
    },
    "M03": {
        "required_inputs": [
            "W: frozen ternary integer matrix in {-1, 0, 1} (16x32, 32x64, or 64x128; competitive matrices pending freeze)",
            "x: integer input vector over declared bounded input range (range pending freeze)",
        ],
        "required_outputs": [
            "y: exact integer vector W @ x matching every row coefficient with no overflow in declared range",
        ],
        "accepted_kinds": ["json_plan", "bean", "cbean"],
        "accepted_kinds_rationale": "M03-1 tutorial accepts bounded JSON add/sub DAG plans (RaceToZero.M03); Bean/cbean accepted once generalized bounded-width checker lands.",
        "numerical_contract": {
            "model": "exact_signed_integer_bounded_range_pending_freeze",
            "exact_arithmetic": True,
            "error_bound": "0 (exact integer equality required)",
            "notes": "M03-1 tutorial checker proves unbounded exact integer equality; competitive spec must freeze input range and prove no signed overflow.",
        },
    },
    "N03": {
        "required_inputs": [
            "W_blocks: frozen sparse block-matrix sparsity pattern (64x64, 256x256, or 1024x1024; competitive patterns pending freeze)",
            "x_blocks: vector blocks read in preserved intra-row order",
        ],
        "required_outputs": [
            "y: SpMV output restored to original row order preserving every nonzero contribution",
        ],
        "accepted_kinds": ["alg"],
        "accepted_kinds_rationale": "Open competitive N03 v2 accepts native Safe Bean v2 (#@kind alg: perm + schedule with restore identity;), independently verified in pure core Lean 4.14.0 (RaceToZero.N03Competitive). Unranked tutorial demo-spmv (N03 v1) remains local.",
        "numerical_contract": {
            "model": "exact_structural_permutation_and_cache_replay",
            "exact_arithmetic": True,
            "error_bound": "0 (exact bijection and cache-miss replay required)",
            "notes": "Tutorial demo-spmv ignores reordering writes and static W; competitive N03 contract explicitly includes reordering block transfers.",
        },
    },
    "A03": {
        "required_inputs": [
            "Q, K, V, dO tensors (B, H, D, dtype, layout pending freeze)",
            "causal_window_and_prefix: (N, window, prefix) in {(512,64,8), (1024,128,16), (2048,256,32)}",
        ],
        "required_outputs": [
            "O and softmax normaliser (LSE) respecting disjoint union of causal window and prefix",
        ],
        "accepted_kinds": ["alg", "bean", "cbean"],
        "accepted_kinds_rationale": "Open discrete tile-schedule v1 subproblem accepts native Safe Bean v2 (#@kind alg: tiles, RaceToZero.Families.ExactTilingSchedule); full FP32/BF16 forward+backward remains draft bean/cbean.",
        "numerical_contract": {
            "model": "bf16_pending_review",
            "exact_arithmetic": False,
            "error_bound": "pending_review (rtol/atol not yet frozen)",
            "notes": "Overlapping prefix/window keys must be covered exactly once; dtype, B, H, and D still pending freeze.",
        },
    },
    "E08": {
        "required_inputs": [
            "live_weights, shadow_weights, optimiser_update_inputs (shape counts in problems.json; dtype/seeds pending freeze)",
        ],
        "required_outputs": [
            "updated live weights and shadow weights using the new parameters",
        ],
        "accepted_kinds": ["cbean", "bean"],
        "accepted_kinds_rationale": "Timing-only candidate (proposed_work_unit is null); schedule-focused cbean capsules preferred alongside Bean.",
        "numerical_contract": {
            "model": "floating_point_pending_review",
            "exact_arithmetic": False,
            "error_bound": "pending_review (dtype, decay factor, and rtol/atol not yet frozen)",
            "notes": "Timing-only until a non-trivial modelled work metric is defined and reviewed.",
        },
    },
    "O02": {
        "required_inputs": [
            "values: sequence of N comparable elements with original indices ((N, k) in {(16,3), (32,5), (64,8)})",
        ],
        "required_outputs": [
            "top_k: ordered k largest (value, original_index) pairs with ascending original index tie-break",
        ],
        "accepted_kinds": ["alg"],
        "accepted_kinds_rationale": "Open competitive O02 v1 accepts native Safe Bean v2 (#@kind alg: network + compositional cert), independently verified in pure core Lean 4.14.0 (RaceToZero.O02TopK).",
        "numerical_contract": {
            "model": "exact_total_order_with_index_tiebreak",
            "exact_arithmetic": True,
            "error_bound": "0 (universal 0-1 principle + compositional soundness over all inputs)",
            "notes": "Clean-room Apache-2.0 contract: descending key order with ascending original index tie-break; every wire satisfies 0 <= i < j < N.",
        },
    },
}

# Exact-arithmetic / structural keywords for honest default numerical_contract inference
_EXACT_INT_OR_STRUCT_PREFIXES = ("O01", "O02", "O03", "O04", "O05", "O06", "L02", "L03", "L04", "L05", "L06", "G01", "G02", "G04", "G05", "G07", "G08", "S01", "H07")

# Wave A/B + Milestone 2 + Milestone 3 + Milestone 4 clean-room CPU+Lean primary catalogue races.
_WAVE_AB_PRIMARY_CHECKER_MAP: dict[str, tuple[str, str]] = {
    **{
        fid: ("implemented", "RaceToZero.Families.PermutationCache")
        for fid in (
            "L01", "L02", "L04",
            "G01", "G03", "G04", "G06", "G07",
            "H03", "H06",
            "T04", "V01",
            "E02", "V02", "B05", "D05",
        )
    },
    **{
        fid: ("implemented", "RaceToZero.Families.ArithmeticCircuit")
        for fid in (
            "S01", "S02", "S03", "I01", "I02", "I05", "I06",
            "N02", "N06", "H05", "H07", "H08", "K04", "K08",
            "C03", "C06", "N05", "V03", "V04", "R04", "E04", "K02",
            "R03", "R07", "R08", "T07", "V05", "Q01", "Q06",
            "K03", "K05", "K06", "K07",
            "B02", "Q04",
        )
    },
    **{
        fid: ("implemented", "RaceToZero.Families.ComparatorNetwork")
        for fid in ("O01", "O03", "S05", "S06")
    },
    **{
        fid: ("tile_plan_only", "RaceToZero.Families.ExactTilingSchedule")
        for fid in ("A03", "A04", "A06", "P05", "S04", "V07", "V08")
    },
    **{
        fid: ("implemented", "RaceToZero.Families.BitwiseCircuit")
        for fid in ("O04", "Q05", "L03", "B03", "Q03", "C05", "O05", "O06", "Q02", "I04", "K01", "Q07", "B04")
    },
    **{
        fid: ("implemented", "RaceToZero.Families.TropicalCircuit")
        for fid in ("D03", "G02", "T01", "T02", "B07", "R05", "D06", "G05", "G08", "T03", "T06", "B08", "D02")
    },
    **{
        fid: ("tile_plan_only", "RaceToZero.Families.MemorySchedule")
        for fid in (
            "F01", "F02", "F03", "F04", "F05", "F06", "A05", "I03", "N01", "N04", "P08",
            "C02", "C04", "C07", "E01", "E03", "E05", "E06", "R01", "T05", "T08", "H01", "H02",
            "A01", "A02", "C01", "C08", "D01", "D04", "D07", "D08", "R02", "R06",
            "B01", "V06", "H04", "B06",
        )
    },
    **{
        fid: ("tile_plan_only", "RaceToZero.Families.CommunicationSchedule")
        for fid in ("P01", "P02", "P03", "P04", "P06", "P07", "E07", "Q08")
    },
}


def _domain_code(domain: str) -> str:
    if domain == "Machine learning":
        return "ml"
    if domain == "General computing":
        return "general"
    raise ValueError(f"Unexpected domain: {domain!r}")


def _verification_info(fid: str, *, requires_backward: bool, timing_only: bool, exact_arithmetic: bool) -> dict[str, Any]:
    applicable = [
        "format_and_syntax",
        "structural_safety",
        "resource_boundedness",
        "mathematical_correctness",
    ]
    if requires_backward:
        applicable.append("gradient_correctness")
    if not exact_arithmetic or fid == "M03":
        applicable.append("numerical_correctness")
    if not timing_only:
        applicable.append("computational_cost_correctness")
    applicable.extend(
        [
            "compiler_and_lowering_correctness",
            "empirical_performance",
            "independent_reproduction",
        ]
    )

    if fid == "A01":
        return {
            "dimensions": list(VERIFICATION_DIMENSIONS),
            "applicable_dimensions": applicable,
            "semantic_verifier_status": "tile_plan_only",
            "lean_checker_module": "RaceToZero.A01Training",
            "unproved_obligations": [
                "BF16/FP32 floating-point rounding and error bounds (rtol/atol not yet frozen).",
                "Softmax transcendental arithmetic (exp, max, sum, division) and numerical stability.",
                "1/sqrt(D) scaling and dS elementwise backward arithmetic.",
                "Full mathematical equivalence of O, dQ, dK, and dV beyond tile coverage, multiplicity, reduction order, and scalar MAC count.",
                "HBM/cache traffic, vendor CUDA/PTX compilation lowering, and host preparation hooks.",
                "Frozen synthetic PRNG seeds, memory/scratch/launch budgets, baseline plan digest, and two-operator GPU replication.",
            ],
        }

    if fid == "M03":
        return {
            "dimensions": list(VERIFICATION_DIMENSIONS),
            "applicable_dimensions": applicable,
            "semantic_verifier_status": "implemented",
            "lean_checker_module": "RaceToZero.M03",
            "unproved_obligations": [
                "RaceToZero.M03 covers only the 16x32 unbounded-integer tutorial matrix (M03-1 / demo-ternary).",
                "Generalized competitive matrices for M03-1, M03-2 (32x64), and M03-3 (64x128) are not yet frozen.",
                "Bounded-width signed integer input ranges and intermediate overflow proofs are not yet implemented.",
                "Verified strong baselines (e.g., CSE/CSD), Lean kernel trust boundary, and two-reviewer approval remain pending.",
            ],
        }

    if fid == "N03":
        return {
            "dimensions": list(VERIFICATION_DIMENSIONS),
            "applicable_dimensions": applicable,
            "semantic_verifier_status": "implemented",
            "lean_checker_module": "RaceToZero.N03",
            "unproved_obligations": [
                "RaceToZero.N03 covers the 8-row N03-1 (demo-spmv) tutorial instance; competitive v2 (64x64, 256x256, 1024x1024 with reordering cost) is formalized in RaceToZero.N03Competitive (challenges/N03/v2/).",
                "Floating-point SpMV arithmetic and wall-clock hardware latency remain separate from modelled block transfers.",
                "Founder activation review under bootstrap_founder_governed remains pending before opening.",
            ],
        }

    if fid == "O02":
        return {
            "dimensions": list(VERIFICATION_DIMENSIONS),
            "applicable_dimensions": applicable,
            "semantic_verifier_status": "implemented",
            "lean_checker_module": "RaceToZero.O02TopK",
            "unproved_obligations": [
                "Hardware depth and wall-clock latency are excluded from compare-exchange work counts.",
                "Global minimum comparator counts for (16,3), (32,5), and (64,8) remain open discovery targets.",
                "Founder activation review under bootstrap_founder_governed remains pending before opening.",
            ],
        }

    if fid in _WAVE_AB_PRIMARY_CHECKER_MAP:
        sem_status, lean_mod = _WAVE_AB_PRIMARY_CHECKER_MAP[fid]
        unproved = [
            "Hardware wall-clock timing and vendor compiler lowering are outside the discrete Lean 4.14.0 work model.",
        ]
        if sem_status == "tile_plan_only":
            unproved.insert(
                0,
                "Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence.",
            )
        return {
            "dimensions": list(VERIFICATION_DIMENSIONS),
            "applicable_dimensions": applicable,
            "semantic_verifier_status": sem_status,
            "lean_checker_module": lean_mod,
            "unproved_obligations": unproved,
        }

    obligations = [
        "No pinned Lean semantic checker or soundness proof exists for this family yet.",
        "Frozen inputs/seeds, numerical tolerances (where applicable), resource caps, and strong baseline plan are pending review.",
    ]
    if requires_backward:
        obligations.append(
            "Backward/gradient obligations must be formally specified and independently checked before opening."
        )
    if timing_only:
        obligations.append(
            "Timing-only: proposed_work_unit is null, so no work-metric record eligibility exists."
        )
    else:
        obligations.append(
            "Modelled work-cost counter and non-triviality audit against the baseline are pending."
        )
    obligations.append(
        "Compiler/lowering translation boundary check, paired GPU measurements (if GPU family), and two-reviewer approval remain pending."
    )

    return {
        "dimensions": list(VERIFICATION_DIMENSIONS),
        "applicable_dimensions": applicable,
        "semantic_verifier_status": "unimplemented",
        "lean_checker_module": None,
        "unproved_obligations": obligations,
    }


def _build_resource_limits(fid: str) -> dict[str, int]:
    limits = dict(DEFAULT_RESOURCE_LIMITS)
    if fid == "M03":
        # Tighter exact bounds suited to 16x32, 32x64, 64x128 ternary DAGs
        limits["max_expanded_ops"] = 8192
        limits["max_tensor_elements"] = 8192
        limits["max_loop_trip_count"] = 1024
    elif fid == "O02":
        # Safe Bean v2 comparator-network + compositional cert ceilings for N<=64
        limits["max_sbean_bytes"] = 65536
        limits["max_sbean_lines"] = 1200
        limits["max_ast_nodes"] = 8192
    return limits


def _build_family_contract(fam: dict[str, Any], draft_spec: dict[str, Any] | None) -> dict[str, Any]:
    fid = fam["id"]
    work_unit = fam["proposed_work_unit"]
    timing_only = work_unit is None
    bwd_info = TRAINING_BACKWARD_RATIONALE.get(fid)
    requires_backward = bwd_info is not None
    required_gradients = list(bwd_info[0]) if bwd_info is not None else []
    backward_rationale = (
        bwd_info[1]
        if bwd_info is not None
        else "Forward/non-gradient family per problems.json and checkers/bean/sbean.py:TRAINING_RACES_REQUIRING_BWD."
    )
    if fid in REVIEW_NOTES:
        backward_rationale = f"{backward_rationale} [REVIEW NOTE: {REVIEW_NOTES[fid]}]"

    curated = CURATED_IO.get(fid)
    if curated is not None:
        required_inputs = list(curated["required_inputs"])
        required_outputs = list(curated["required_outputs"])
        accepted_kinds = list(curated["accepted_kinds"])
        accepted_kinds_rationale = curated["accepted_kinds_rationale"]
        numerical_contract = dict(curated["numerical_contract"])
    else:
        case_summary = ", ".join(c["case_id"] for c in fam["cases"])
        required_inputs = [
            f"Frozen case inputs for {case_summary} (exact generator, dtype, layout, and seeds pending review)"
        ]
        required_outputs = [fam["required_result"]]
        if fid in _WAVE_AB_PRIMARY_CHECKER_MAP:
            sem_status, lean_mod = _WAVE_AB_PRIMARY_CHECKER_MAP[fid]
            accepted_kinds = ["alg"]
            accepted_kinds_rationale = (
                f"Open clean-room competitive v1 race accepting native Safe Bean v2 (#@kind alg), "
                f"independently verified in pure core Lean 4.14.0 ({lean_mod})."
            )
            is_exact = True
            numerical_contract = {
                "model": (
                    "exact_discrete_tile_schedule_plan"
                    if sem_status == "tile_plan_only"
                    else "exact_discrete_clean_room_v1"
                ),
                "exact_arithmetic": True,
                "error_bound": "0 (exact Lean 4.14.0 discrete verification)",
                "notes": (
                    "Exact discrete work-slot/tile-schedule contract only; does not prove floating-point kernel numerical equivalence."
                    if sem_status == "tile_plan_only"
                    else f"Clean-room Apache-2.0 discrete v1 specification verified in {lean_mod}."
                ),
            }
        else:
            if timing_only:
                accepted_kinds = ["cbean", "bean"]
                accepted_kinds_rationale = "Timing-only race (proposed_work_unit is null); schedule-focused cbean capsules preferred alongside Bean."
            else:
                accepted_kinds = ["bean", "cbean"]
                accepted_kinds_rationale = "Draft catalogue contract accepts reviewed Bean or cbean capsule representations once a pinned checker exists."
            is_exact = fid in _EXACT_INT_OR_STRUCT_PREFIXES
            numerical_contract = {
                "model": "exact_discrete_pending_freeze" if is_exact else "pending_review",
                "exact_arithmetic": is_exact,
                "error_bound": "0 (exact contract pending formalisation)" if is_exact else "pending_review (dtype, reduction order, and tolerances not yet frozen)",
                "notes": (
                    "Derived from problems.json draft text; exact specification, seeds, and exclusions must be frozen before activation."
                ),
            }

    contract: dict[str, Any] = {
        "race_id": fid,
        "spec_version": draft_spec["spec_version"] if draft_spec else 1,
        "activation_status": "draft",
        "domain": _domain_code(fam["domain"]),
        "family": fam["family"],
        "title": fam["title"],
        "phase": fam["phase"],
        "accepted_kinds": accepted_kinds,
        "accepted_kinds_rationale": accepted_kinds_rationale,
        "requires_backward": requires_backward,
        "backward_rationale": backward_rationale,
        "required_inputs": required_inputs,
        "required_outputs": required_outputs,
        "required_gradients": required_gradients,
        "numerical_contract": numerical_contract,
        "resource_limits": _build_resource_limits(fid),
        "cost_metric": {
            "unit": work_unit,
            "direction": "none" if timing_only else "minimize",
            "timing_only": timing_only,
            "description": (
                "Timing only until a non-trivial modelled work metric is approved; ineligible for work records."
                if timing_only
                else f"Strict proved reduction in '{work_unit}' across all frozen cases required to earn a record."
            ),
        },
        "verification_requirements": _verification_info(
            fid,
            requires_backward=requires_backward,
            timing_only=timing_only,
            exact_arithmetic=numerical_contract["exact_arithmetic"],
        ),
        "benchmark_requirements": {
            "required_for_record": False,
            "required_for_reproduced_gain": True,
            "timing_only": timing_only,
            "protocol": "paired-v1",
            "requires_fresh_confirmation": True,
            "requires_independent_replication": True,
        },
    }
    return contract


def _build_tutorial_contract(tut: dict[str, Any]) -> dict[str, Any]:
    tid = tut["id"]
    if tid == "demo-spmv":
        return {
            "race_id": tid,
            "spec_version": 1,
            "activation_status": "tutorial",
            "domain": "general",
            "family": "Numerical and scientific computing",
            "title": "Practice: Sparse matrix-vector row permutation (N03-1)",
            "phase": "tutorial",
            "related_case": tut["related_case"],
            "accepted_kinds": ["json_plan"],
            "accepted_kinds_rationale": "Unranked local practice tutorial accepting a bounded JSON permutation of 0..7 only.",
            "requires_backward": False,
            "backward_rationale": "Forward x-block-read cache tutorial only; no gradients.",
            "required_inputs": [
                "8 fixed sparse block rows over 8x8 blocks (block_columns_by_row in problems.json)",
                "Empty, fully associative 3-block LRU cache",
            ],
            "required_outputs": [
                "Permutation of row indices 0..7 preserving intra-row block read order",
                "Exact LRU miss count (baseline 21, worked example 12)",
            ],
            "required_gradients": [],
            "numerical_contract": {
                "model": "exact_lru_cache_replay",
                "exact_arithmetic": True,
                "error_bound": "0 (exact integer miss count)",
                "notes": "Ignores static W reads and output-row reordering writes; no GPU latency claim.",
            },
            "resource_limits": {
                **DEFAULT_RESOURCE_LIMITS,
                "max_expanded_ops": 24,
                "max_tensor_elements": 4096,
                "max_loop_trip_count": 64,
                "max_exec_seconds": 10,
            },
            "cost_metric": {
                "unit": "Modelled x-block cache misses",
                "direction": "minimize",
                "timing_only": False,
                "description": "Local unranked exercise only (baseline 21, example 12; exhaustive enumeration minimum 12 with 17 tied orders across 40,320 permutations).",
            },
            "verification_requirements": {
                "dimensions": list(VERIFICATION_DIMENSIONS),
                "applicable_dimensions": [
                    "format_and_syntax",
                    "structural_safety",
                    "resource_boundedness",
                    "mathematical_correctness",
                    "computational_cost_correctness",
                ],
                "semantic_verifier_status": "implemented",
                "lean_checker_module": "RaceToZero.N03",
                "unproved_obligations": [
                    "Global optimality (12 reads, 17 ties) is established by external exhaustive enumeration over 40,320 permutations, not proved inside Lean.",
                    "Lean kernel, Lake, OS/Python runtime, and external receipt signing remain trusted.",
                ],
            },
            "benchmark_requirements": {
                "required_for_record": False,
                "required_for_reproduced_gain": False,
                "timing_only": False,
                "protocol": "paired-v1",
                "requires_fresh_confirmation": True,
                "requires_independent_replication": True,
            },
        }

    if tid == "demo-causal":
        return {
            "race_id": tid,
            "spec_version": 1,
            "activation_status": "tutorial",
            "domain": "ml",
            "family": "Attention and context",
            "title": "Practice: Causal band partitioning (A01-1 forward slots only)",
            "phase": "tutorial",
            "related_case": tut["related_case"],
            "accepted_kinds": ["json_plan"],
            "accepted_kinds_rationale": "Unranked local practice tutorial accepting at most 12 band heights in {16, 32, 64} summing to 512.",
            "requires_backward": False,
            "backward_rationale": "Tutorial scores forward score slots for one head only; excludes backward dQ, dK, dV (unlike competitive A01).",
            "required_inputs": [
                "512 consecutive causal query rows (one head, forward score slots only)",
                "Allowed band heights {16, 32, 64}, maximum 12 bands",
            ],
            "required_outputs": [
                "Contiguous disjoint partition covering [0, 512)",
                "Exact dense score slots sum(height * exclusive_end) (baseline 147456, example 143360)",
            ],
            "required_gradients": [],
            "numerical_contract": {
                "model": "exact_integer_slot_count",
                "exact_arithmetic": True,
                "error_bound": "0 (exact integer coverage and slot count)",
                "notes": "Does not score backward pass, softmax, BF16 rounding, or GPU latency; no optimality claim for 143,360.",
            },
            "resource_limits": {
                **DEFAULT_RESOURCE_LIMITS,
                "max_expanded_ops": 262144,
                "max_tensor_elements": 262144,
                "max_loop_trip_count": 512,
                "max_exec_seconds": 10,
            },
            "cost_metric": {
                "unit": "Forward dense score slots (one head)",
                "direction": "minimize",
                "timing_only": False,
                "description": "Local unranked exercise only (baseline 147456, example 143360; no optimality claim).",
            },
            "verification_requirements": {
                "dimensions": list(VERIFICATION_DIMENSIONS),
                "applicable_dimensions": [
                    "format_and_syntax",
                    "structural_safety",
                    "resource_boundedness",
                    "mathematical_correctness",
                    "computational_cost_correctness",
                ],
                "semantic_verifier_status": "implemented",
                "lean_checker_module": "RaceToZero.A01Tutorial",
                "unproved_obligations": [
                    "No optimality claim for 143,360 slots.",
                    "Excludes backward dQ/dK/dV, softmax, floating-point rounding, and GPU timings.",
                ],
            },
            "benchmark_requirements": {
                "required_for_record": False,
                "required_for_reproduced_gain": False,
                "timing_only": False,
                "protocol": "paired-v1",
                "requires_fresh_confirmation": True,
                "requires_independent_replication": True,
            },
        }

    if tid == "demo-ternary":
        return {
            "race_id": tid,
            "spec_version": 1,
            "activation_status": "tutorial",
            "domain": "ml",
            "family": "Matrix kernels",
            "title": "Practice: Exact integer ternary GEMV add/sub DAG (M03-1)",
            "phase": "tutorial",
            "related_case": tut["related_case"],
            "accepted_kinds": ["json_plan"],
            "accepted_kinds_rationale": "Unranked local practice tutorial accepting bounded JSON {'ops', 'out'} add/sub DAGs (<= 96 ops).",
            "requires_backward": False,
            "backward_rationale": "Fixed inference integer GEMV tutorial; no gradients.",
            "required_inputs": [
                "Frozen 16x32 ternary matrix W in problems.json",
                "Symbolic arbitrary-precision integer vector x of length 32 (registers 0..31)",
            ],
            "required_outputs": [
                "16 output register indices matching every row of W symbolically for every integer x",
                "Exact binary op count <= 96 (baseline 80, worked example 48)",
            ],
            "required_gradients": [],
            "numerical_contract": {
                "model": "unbounded_exact_integers",
                "exact_arithmetic": True,
                "error_bound": "0 (exact symbolic coefficient vector equality)",
                "notes": "No finite-width overflow claim, no optimality claim for 48 ops, and no GPU latency claim.",
            },
            "resource_limits": {
                **DEFAULT_RESOURCE_LIMITS,
                "max_expanded_ops": 8192,
                "max_tensor_elements": 512,
                "max_loop_trip_count": 96,
                "max_exec_seconds": 10,
            },
            "cost_metric": {
                "unit": "Binary additions and subtractions",
                "direction": "minimize",
                "timing_only": False,
                "description": "Local unranked exercise only (baseline 80, example 48; no optimality claim).",
            },
            "verification_requirements": {
                "dimensions": list(VERIFICATION_DIMENSIONS),
                "applicable_dimensions": [
                    "format_and_syntax",
                    "structural_safety",
                    "resource_boundedness",
                    "mathematical_correctness",
                    "computational_cost_correctness",
                ],
                "semantic_verifier_status": "implemented",
                "lean_checker_module": "RaceToZero.M03",
                "unproved_obligations": [
                    "No optimality claim for 48 operations.",
                    "Unbounded integer semantics only; finite-width overflow proofs belong to competitive M03.",
                ],
            },
            "benchmark_requirements": {
                "required_for_record": False,
                "required_for_reproduced_gain": False,
                "timing_only": False,
                "protocol": "paired-v1",
                "requires_fresh_confirmation": True,
                "requires_independent_replication": True,
            },
        }

    raise ValueError(f"Unexpected tutorial ID: {tid!r}")


def build_contracts(
    *,
    registry_path: Path = DEFAULT_PROBLEMS_PATH,
    specs_dir: Path = DEFAULT_SPECS_DIR,
) -> dict[str, Any]:
    """Build the complete authoritative rtz-race-contracts-v1 document."""
    raw_bytes = registry_path.read_bytes()
    registry_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    registry = load_json_strict(registry_path)
    validate_registry(registry, path=registry_path)

    draft_specs: dict[str, dict[str, Any]] = {}
    drafts_dir = specs_dir / "drafts"
    if drafts_dir.is_dir():
        for p in sorted(drafts_dir.glob("*.json")):
            spec = load_json_strict(p)
            draft_specs[spec["race_id"]] = spec

    races: dict[str, dict[str, Any]] = {}
    for fam in sorted(registry["families"], key=lambda item: item["id"]):
        fid = fam["id"]
        races[fid] = _build_family_contract(fam, draft_specs.get(fid))

    tutorials: dict[str, dict[str, Any]] = {}
    for tut in sorted(registry["tutorials"], key=lambda item: item["id"]):
        tid = tut["id"]
        tutorials[tid] = _build_tutorial_contract(tut)

    backward_count = sum(1 for c in races.values() if c["requires_backward"] is True)
    if backward_count != len(TRAINING_BACKWARD_RATIONALE):
        raise ValueError(
            f"Backward count mismatch: {backward_count} != {len(TRAINING_BACKWARD_RATIONALE)}"
        )

    return {
        "schema_version": "rtz-race-contracts-v1",
        "source_registry": "challenges/registry/problems.json",
        "source_registry_sha256": registry_sha256,
        "family_count": len(races),
        "training_backward_count": backward_count,
        "races": races,
        "tutorials": tutorials,
    }


def render_contracts_json(doc: dict[str, Any]) -> str:
    return json.dumps(doc, indent=2, ensure_ascii=False) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate or verify challenges/contracts/races.json deterministically."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify that races.json matches fresh generation byte-for-byte without writing.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=OUTPUT_PATH,
        help="Output path for races.json (default: challenges/contracts/races.json)",
    )
    args = parser.parse_args(argv)

    doc = build_contracts()
    rendered = render_contracts_json(doc).encode("utf-8")

    if args.check:
        if not args.output.is_file():
            print(f"CONTRACTS CHECK FAIL: missing {args.output}", file=sys.stderr)
            return 1
        existing = args.output.read_bytes()
        if existing != rendered:
            print(
                f"CONTRACTS CHECK FAIL: {args.output} differs from fresh generation",
                file=sys.stderr,
            )
            return 1
        print(
            f"CONTRACTS CHECK PASS: {doc['family_count']} families, "
            f"{len(doc['tutorials'])} tutorials, "
            f"{doc['training_backward_count']} training_backward"
        )
        return 0

    args.output.write_bytes(rendered)
    print(
        f"WROTE {args.output}: {doc['family_count']} families, "
        f"{len(doc['tutorials'])} tutorials, "
        f"{doc['training_backward_count']} training_backward"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
