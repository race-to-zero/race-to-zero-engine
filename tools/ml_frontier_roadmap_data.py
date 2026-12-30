#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Canonical 100-family ML Frontier Roadmap catalog (ML001-ML100).

Combines the 12 live Wave A open races with the 88 founder-aligned Wave B/C entries
from tools/ml_frontier_founder_items.py so every numbered entry ML001-ML100 matches
the founder Milestone 5 steering brief verbatim without altering the 144-family
primary registry in challenges/registry/problems.json.
"""

from __future__ import annotations

from typing import Any

from tools.ml_frontier_founder_items import founder_aligned_rows

ROADMAP_SCHEMA_VERSION = "rtz-ml-frontier-roadmap-v1"

WAVE_A_OPEN_IDS: tuple[str, ...] = (
    "ML001",
    "ML002",
    "ML005",
    "ML006",
    "ML007",
    "ML014",
    "ML016",
    "ML034",
    "ML047",
    "ML055",
    "ML061",
    "ML062",
)

WAVE_B_OPEN_IDS: tuple[str, ...] = (
    "ML004",
    "ML010",
    "ML015",
    "ML017",
    "ML018",
    "ML019",
    "ML020",
    "ML025",
    "ML026",
    "ML027",
    "ML028",
    "ML041",
    "ML042",
    "ML048",
    "ML049",
    "ML051",
    "ML052",
    "ML054",
    "ML058",
    "ML059",
)

WAVE_C_OPEN_WORKSTREAMS: dict[str, str] = {
    "ML003": "A", "ML008": "A", "ML009": "A", "ML011": "A", "ML012": "A", "ML035": "A",
    "ML069": "A", "ML072": "A", "ML074": "A", "ML075": "A", "ML078": "A",
    "ML021": "B", "ML022": "B", "ML023": "B", "ML024": "B", "ML031": "B", "ML032": "B",
    "ML050": "B", "ML053": "B", "ML056": "B", "ML057": "B", "ML065": "B", "ML066": "B",
    "ML067": "B", "ML071": "B", "ML073": "B", "ML076": "B", "ML077": "B", "ML079": "B",
    "ML080": "B", "ML081": "B", "ML082": "B", "ML085": "B", "ML086": "B", "ML093": "B",
    "ML094": "B",
}
WAVE_C_OPEN_IDS: tuple[str, ...] = tuple(sorted(WAVE_C_OPEN_WORKSTREAMS))

WAVE_D_OPEN_VERIFIERS: dict[str, str] = {
    "ML013": "PolyDAGApprox",
    "ML029": "PolyDAGApprox",
    "ML063": "PolyDAGApprox",
    "ML064": "PolyDAGApprox",
    "ML083": "CoupledHierarchySchedule",
    "ML089": "CoupledHierarchySchedule",
    "ML090": "CoupledHierarchySchedule",
    "ML091": "CoupledHierarchySchedule",
    "ML096": "CoupledHierarchySchedule",
    "ML099": "CoupledHierarchySchedule",
    "ML084": "JointCommComputeSchedule",
    "ML087": "JointCommComputeSchedule",
    "ML097": "JointCommComputeSchedule",
    "ML098": "JointCommComputeSchedule",
    "ML038": "BitwiseCircuit",
    "ML095": "ComparatorNetwork",
}
WAVE_D_OPEN_IDS: tuple[str, ...] = tuple(sorted(WAVE_D_OPEN_VERIFIERS))

ALL_ML_FRONTIER_OPEN_IDS: tuple[str, ...] = tuple(
    sorted(WAVE_A_OPEN_IDS + WAVE_B_OPEN_IDS + WAVE_C_OPEN_IDS + WAVE_D_OPEN_IDS)
)

_WAVE_B_FUSION_IDS: frozenset[str] = frozenset({
    "ML017", "ML018", "ML019", "ML020", "ML027",
    "ML049", "ML051", "ML052", "ML054", "ML058", "ML059",
})
_WAVE_B_DMC_IDS: frozenset[str] = frozenset({"ML025", "ML026"})

IMPACT_AREAS: tuple[dict[str, str], ...] = (
    {
        "key": "faster_matrix_multiplication",
        "label": "Faster matrix multiplication",
        "description": "Exact bilinear tensor rank reductions and shift-add circuits for dense, rectangular, quantized, and forward+backward GEMM.",
    },
    {
        "key": "cheaper_transformer_training",
        "label": "Cheaper transformer training",
        "description": "Cut cross-entropy IO schedules, Muon / Newton-Schulz orthogonalization polynomials, joint fwd+bwd linear layers, and distributed training collectives.",
    },
    {
        "key": "lower_cost_llm_inference",
        "label": "Lower-cost LLM inference",
        "description": "Ternary, binary, and INT4 weight-matrix circuits, speculative decoding, prefix reuse, and decode-stage memory/routing schedules.",
    },
    {
        "key": "more_efficient_attention",
        "label": "More efficient attention",
        "description": "Exact IO-minimal tiled SDPA schedules, GQA/MLA/paged-KV abstractions, sparse tiling, and linear/state-space sequence models.",
    },
    {
        "key": "better_numerical_representations",
        "label": "Better numerical representations",
        "description": "Exact INT4/ternary/binary linear circuits, MXFP4/FP8 packing, stochastic rounding, and certified continuous-domain polynomial approximations.",
    },
    {
        "key": "more_efficient_gpu_memory_use",
        "label": "More efficient GPU memory use",
        "description": "Whole-transformer-layer forward/backward fusion, activation checkpointing, rematerialization DAG scheduling, and SRAM-resident megakernels.",
    },
)

DOMAINS: tuple[dict[str, Any], ...] = (
    {"domain_key": "matrix_mult_linalg", "label": "Matrix Multiplication & Linear Algebra", "priority": "A", "range": "ML001-ML015", "count": 15},
    {"domain_key": "attention_kv_cache", "label": "Attention & KV Cache", "priority": "A", "range": "ML016-ML032", "count": 17},
    {"domain_key": "quantization_numrep", "label": "Quantization & Numerical Representations", "priority": "A", "range": "ML033-ML046", "count": 14},
    {"domain_key": "training_megakernels", "label": "Training & Megakernels", "priority": "A", "range": "ML047-ML058", "count": 12},
    {"domain_key": "optimizer_math", "label": "Optimizer Mathematics", "priority": "A", "range": "ML059-ML068", "count": 10},
    {"domain_key": "recurrent_alt_seq", "label": "Recurrent & Alternative Sequence Models", "priority": "B", "range": "ML069-ML078", "count": 10},
    {"domain_key": "distributed_moe", "label": "Distributed Training & MoE", "priority": "B", "range": "ML079-ML088", "count": 10},
    {"domain_key": "high_impact_inference", "label": "High-Impact LLM Inference", "priority": "B", "range": "ML089-ML100", "count": 12},
)

_WAVE_A_ENTRIES: list[dict[str, Any]] = [
    {
        "ml_id": "ML001",
        "number": 1,
        "priority": "A",
        "wave": "A",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_matrix_multiplication",
        "secondary_impact_areas": [
            "cheaper_transformer_training",
            "lower_cost_llm_inference"
        ],
        "title": "Dense GEMM exact bilinear rank (<2,2,2>, <2,3,3>, <3,3,3>)",
        "why_it_matters": "Every small-tile bilinear rank reduction recursively lowers asymptotic matrix-multiplication FLOPs across all neural-network training and inference layers.",
        "status": "open",
        "verifier_family": "BilinearTensor",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "H05"
        ],
        "difficulty_tiers": [
            "Tier 2",
            "Tier 4",
            "Tier 5",
            "Frontier"
        ],
        "discovery_levels": [
            "A",
            "B",
            "C"
        ],
        "contract_classification": "mathematical_subproblem",
        "baseline_methods": [
            "Naive triple-loop GEMM (8/18/27 muls)",
            "Strassen / Hopcroft-Kerr / Laderman (7/15/23 muls)"
        ],
        "multi_objective_metrics": {
            "primary": "Bilinear multiplications (rank R)",
            "secondary": [
                "Linear add/sub ops",
                "Scale denominator D",
                "Circuit depth"
            ]
        },
        "founder_item_text": "Exact dense GEMM bilinear algorithm discovery.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML002",
        "number": 2,
        "priority": "A",
        "wave": "A",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_matrix_multiplication",
        "secondary_impact_areas": [
            "cheaper_transformer_training"
        ],
        "title": "Rectangular GEMM exact bilinear rank (<2,3,2>, <2,2,4>, <2,4,4>)",
        "why_it_matters": "Transformer projections, FFN expansions, and KV-head shapes are overwhelmingly rectangular; rectangular bilinear tensors unlock savings unavailable to square Strassen tiles.",
        "status": "open",
        "verifier_family": "BilinearTensor",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "H05",
            "N06"
        ],
        "difficulty_tiers": [
            "Tier 2",
            "Tier 3",
            "Tier 4",
            "Frontier"
        ],
        "discovery_levels": [
            "A",
            "B",
            "C"
        ],
        "contract_classification": "mathematical_subproblem",
        "baseline_methods": [
            "Naive rectangular GEMM (12/16/32 muls)",
            "Block-Strassen / Hopcroft-Musinski (11/14/28 muls)"
        ],
        "multi_objective_metrics": {
            "primary": "Bilinear multiplications (rank R)",
            "secondary": [
                "Linear add/sub ops",
                "Scale denominator D"
            ]
        },
        "founder_item_text": "Rectangular GEMM bilinear algorithm discovery.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML005",
        "number": 5,
        "priority": "A",
        "wave": "A",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_matrix_multiplication",
        "secondary_impact_areas": [
            "lower_cost_llm_inference",
            "better_numerical_representations"
        ],
        "title": "Ternary ({-1,0,+1}) GEMV shift-add circuits (16x16, 32x32, 64x64)",
        "why_it_matters": "1.58-bit BitNet and ternary LLMs eliminate floating-point multipliers during decode; optimal shared-subexpression add/sub circuits directly cut CPU and NPU decode energy.",
        "status": "open",
        "verifier_family": "QuantizedLinear",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "Q01"
        ],
        "difficulty_tiers": [
            "Tier 2",
            "Tier 3",
            "Tier 4"
        ],
        "discovery_levels": [
            "A",
            "B"
        ],
        "contract_classification": "mathematical_subproblem",
        "baseline_methods": [
            "Direct row-wise add/sub accumulation",
            "Pairwise common-subexpression elimination (Mailman/CSE)"
        ],
        "multi_objective_metrics": {
            "primary": "Exact shift-add DAG operations (add/sub/shl/neg)",
            "secondary": [
                "Circuit depth",
                "Max intermediate L1 norm"
            ]
        },
        "founder_item_text": "Ternary GEMV exact arithmetic circuit discovery.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML006",
        "number": 6,
        "priority": "A",
        "wave": "A",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_matrix_multiplication",
        "secondary_impact_areas": [
            "lower_cost_llm_inference",
            "better_numerical_representations"
        ],
        "title": "Ternary ({-1,0,+1}) GEMM multi-column shared-CSE circuits",
        "why_it_matters": "Prefill and batched decode multiply ternary weight matrices by multi-column activation tiles, enabling simultaneous cross-row and cross-column subexpression sharing.",
        "status": "open",
        "verifier_family": "QuantizedLinear",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "Q01"
        ],
        "difficulty_tiers": [
            "Tier 3",
            "Tier 4",
            "Tier 5"
        ],
        "discovery_levels": [
            "A",
            "B"
        ],
        "contract_classification": "mathematical_subproblem",
        "baseline_methods": [
            "Independent per-column ternary GEMV",
            "Column-tiled pairwise CSE ternary GEMM"
        ],
        "multi_objective_metrics": {
            "primary": "Exact shift-add DAG operations",
            "secondary": [
                "Circuit depth",
                "Max intermediate L1 norm"
            ]
        },
        "founder_item_text": "Ternary GEMM exact arithmetic circuit discovery.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML007",
        "number": 7,
        "priority": "A",
        "wave": "A",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_matrix_multiplication",
        "secondary_impact_areas": [
            "lower_cost_llm_inference",
            "better_numerical_representations"
        ],
        "title": "Binary-weight ({-1,+1}) matrix multiplication circuits (16x16 dense; 32x32, 48x48 structured-support)",
        "why_it_matters": "1-bit sign-weight linear layers maximize memory bandwidth; {-1,+1} weights admit Gray-code and Four-Russians / Mailman add-sub factoring far below naive O(N^2). Wave A cases: 16x16 dense binary plus 32x32 / 48x48 binary weights on frozen structured (pruned) supports sized to the < 8s Lean 4.14.0 replay budget.",
        "status": "open",
        "verifier_family": "QuantizedLinear",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "S02",
            "S03"
        ],
        "difficulty_tiers": [
            "Tier 2",
            "Tier 3",
            "Tier 4"
        ],
        "discovery_levels": [
            "A",
            "B"
        ],
        "contract_classification": "mathematical_subproblem",
        "baseline_methods": [
            "Direct sign-sum accumulation",
            "Block-partitioned Four-Russians / Mailman CSE"
        ],
        "multi_objective_metrics": {
            "primary": "Exact shift-add DAG operations",
            "secondary": [
                "Circuit depth",
                "Max intermediate L1 norm"
            ]
        },
        "founder_item_text": "Binary-weight matrix multiplication circuits.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML014",
        "number": 14,
        "priority": "A",
        "wave": "A",
        "domain_key": "matrix_mult_linalg",
        "impact_area": "faster_matrix_multiplication",
        "secondary_impact_areas": [
            "cheaper_transformer_training"
        ],
        "title": "Joint forward+backward linear-layer bilinear computation (Y=XW, dX, dW)",
        "why_it_matters": "Training a linear layer evaluates three coupled GEMMs (Y=XW, dX=dY W^T, dW=X^T dY) sharing X, W, and dY; joint bilinear factoring breaks the 3x-forward barrier.",
        "status": "open",
        "verifier_family": "BilinearTensor",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "H05",
            "N06"
        ],
        "difficulty_tiers": [
            "Tier 3",
            "Tier 4",
            "Tier 5",
            "Frontier"
        ],
        "discovery_levels": [
            "A",
            "B",
            "C"
        ],
        "contract_classification": "mathematical_subproblem",
        "baseline_methods": [
            "3x independent naive GEMMs (Y, dX, dW)",
            "3x independent Strassen / coupled reuse reference"
        ],
        "multi_objective_metrics": {
            "primary": "Total joint fwd+bwd bilinear multiplications (rank R)",
            "secondary": [
                "Linear add/sub ops",
                "Scale denominator D"
            ]
        },
        "founder_item_text": "Joint forward and backward linear-layer computation.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML016",
        "number": 16,
        "priority": "A",
        "wave": "A",
        "domain_key": "attention_kv_cache",
        "impact_area": "more_efficient_attention",
        "secondary_impact_areas": [
            "more_efficient_gpu_memory_use",
            "cheaper_transformer_training"
        ],
        "title": "Exact SDPA forward IO minimization (tiled online-softmax schedule)",
        "why_it_matters": "Standard attention materializes O(N^2) score and probability matrices in HBM; FlashAttention-style tiled online-softmax schedules slash HBM transfers by keeping accumulators in SRAM.",
        "status": "open",
        "verifier_family": "MemorySchedule",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "A01",
            "A03",
            "A04"
        ],
        "difficulty_tiers": [
            "Tier 3",
            "Tier 4",
            "Tier 5"
        ],
        "discovery_levels": [
            "A",
            "B"
        ],
        "contract_classification": "scheduling_abstraction",
        "baseline_methods": [
            "Materialized S=QK^T and P=softmax(S) HBM schedule",
            "FlashAttention-style tiled online-softmax SRAM schedule"
        ],
        "multi_objective_metrics": {
            "primary": "Modeled HBM load/store + rematerialization IO cost",
            "secondary": [
                "Peak SRAM slot utilization",
                "Instruction count"
            ]
        },
        "founder_item_text": "Exact SDPA forward IO minimization.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML034",
        "number": 34,
        "priority": "A",
        "wave": "A",
        "domain_key": "quantization_numrep",
        "impact_area": "better_numerical_representations",
        "secondary_impact_areas": [
            "faster_matrix_multiplication",
            "lower_cost_llm_inference"
        ],
        "title": "INT4 shift-add linear multiplication circuits (signed [-8..7])",
        "why_it_matters": "4-bit weight quantization (GPTQ/AWQ/NF4-int) is the workhorse of low-cost LLM serving; exact shift-add DAG synthesis factors shared bit-planes and CSD partial sums across output rows.",
        "status": "open",
        "verifier_family": "QuantizedLinear",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "Q01",
            "Q06"
        ],
        "difficulty_tiers": [
            "Tier 3",
            "Tier 4",
            "Tier 5"
        ],
        "discovery_levels": [
            "A",
            "B"
        ],
        "contract_classification": "mathematical_subproblem",
        "baseline_methods": [
            "Direct per-weight CSD shift-add expansion",
            "Bit-plane / shared-subexpression shift-add CSE"
        ],
        "multi_objective_metrics": {
            "primary": "Exact shift-add DAG operations (add/sub/shl/neg)",
            "secondary": [
                "Circuit depth",
                "Max intermediate L1 norm"
            ]
        },
        "founder_item_text": "INT4 packing and matrix multiplication.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML047",
        "number": 47,
        "priority": "A",
        "wave": "A",
        "domain_key": "training_megakernels",
        "impact_area": "cheaper_transformer_training",
        "secondary_impact_areas": [
            "more_efficient_gpu_memory_use"
        ],
        "title": "Linear cross-entropy forward & backward (Cut Cross-Entropy IO schedule)",
        "why_it_matters": "Large-vocabulary LLMs (128k-256k tokens) blow up HBM by materializing B*T*V logits; Cut Cross-Entropy chunks the classifier projection and recomputes logits in SRAM during backward.",
        "status": "open",
        "verifier_family": "MemorySchedule",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "F03",
            "P06"
        ],
        "difficulty_tiers": [
            "Tier 3",
            "Tier 4",
            "Tier 5"
        ],
        "discovery_levels": [
            "A",
            "B"
        ],
        "contract_classification": "scheduling_abstraction",
        "baseline_methods": [
            "Materialized B*T*V logits + softmax HBM schedule",
            "Chunked Cut Cross-Entropy SRAM recomputation schedule"
        ],
        "multi_objective_metrics": {
            "primary": "Modeled fwd+bwd HBM transfer & rematerialization cost",
            "secondary": [
                "Peak SRAM slot count",
                "Instruction count"
            ]
        },
        "founder_item_text": "Linear cross-entropy forward and backward.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML055",
        "number": 55,
        "priority": "A",
        "wave": "A",
        "domain_key": "training_megakernels",
        "impact_area": "more_efficient_gpu_memory_use",
        "secondary_impact_areas": [
            "cheaper_transformer_training"
        ],
        "title": "Full transformer layer forward/backward fusion (RMSNorm+QKV+Attn+SwiGLU)",
        "why_it_matters": "Treating an entire transformer block (RMSNorm, QKV, attention, O-proj, residual, second RMSNorm, SwiGLU, residual, and full backward pass) as one whole-graph scheduling problem exposes cross-sublayer SRAM fusion and selective rematerialization invisible to single-op kernels.",
        "status": "open",
        "verifier_family": "MemorySchedule",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "A01",
            "F01",
            "F02",
            "F03"
        ],
        "difficulty_tiers": [
            "Tier 4",
            "Tier 5",
            "Frontier"
        ],
        "discovery_levels": [
            "A",
            "B"
        ],
        "contract_classification": "scheduling_abstraction",
        "baseline_methods": [
            "Unfused eager sublayer-by-sublayer HBM checkpointing",
            "Fused whole-block SRAM reuse + selective backward rematerialization"
        ],
        "multi_objective_metrics": {
            "primary": "Modeled whole-block fwd+bwd HBM IO + rematerialization cost",
            "secondary": [
                "Peak SRAM slots",
                "Instruction count"
            ]
        },
        "founder_item_text": "Full transformer layer forward/backward fusion.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML061",
        "number": 61,
        "priority": "A",
        "wave": "A",
        "domain_key": "optimizer_math",
        "impact_area": "cheaper_transformer_training",
        "secondary_impact_areas": [
            "faster_matrix_multiplication",
            "better_numerical_representations"
        ],
        "title": "Muon matrix orthogonalization odd polynomial schedule",
        "why_it_matters": "The Muon optimizer accelerates LLM training by orthogonalizing 2D momentum matrices via composed odd polynomials F = p_T o ... o p_1; better schedules achieve tighter certified supremum error sup_{[sigma_min, 1]} |F(s) - 1| <= eps in fewer matrix multiplications.",
        "status": "open",
        "verifier_family": "CertifiedPolyApprox",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "E04"
        ],
        "difficulty_tiers": [
            "Tier 3",
            "Tier 4",
            "Tier 5",
            "Frontier"
        ],
        "discovery_levels": [
            "A",
            "B",
            "C"
        ],
        "contract_classification": "mathematical_subproblem",
        "baseline_methods": [
            "Classical cubic Newton-Schulz iteration (1.5 s - 0.5 s^3)",
            "Quintic Muon polynomial schedule (a s + b s^3 + c s^5)"
        ],
        "multi_objective_metrics": {
            "primary": "Exact matrix-multiplication cost sum_t matmuls(p_t)",
            "secondary": [
                "Certified supremum error eps_max",
                "Spectral interval [sigma_min, 1]",
                "Lipschitz bound"
            ]
        },
        "founder_item_text": "Muon matrix orthogonalization.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    },
    {
        "ml_id": "ML062",
        "number": 62,
        "priority": "A",
        "wave": "A",
        "domain_key": "optimizer_math",
        "impact_area": "cheaper_transformer_training",
        "secondary_impact_areas": [
            "faster_matrix_multiplication",
            "better_numerical_representations"
        ],
        "title": "Newton-Schulz polynomial discovery under tight spectral intervals",
        "why_it_matters": "Ill-conditioned gradient matrices have small singular values sigma_min << 0.1; discovering non-stationary odd polynomial schedules that rapidly lift small singular values without overshooting 1 directly cuts orthogonalization compute.",
        "status": "open",
        "verifier_family": "CertifiedPolyApprox",
        "needed_verifier_semantics": None,
        "existing_related_races": [
            "E04",
            "ML061"
        ],
        "difficulty_tiers": [
            "Tier 4",
            "Tier 5",
            "Frontier"
        ],
        "discovery_levels": [
            "A",
            "B",
            "C"
        ],
        "contract_classification": "mathematical_subproblem",
        "baseline_methods": [
            "Stationary cubic Newton-Schulz baseline",
            "Non-stationary quintic / mixed-degree reference schedule"
        ],
        "multi_objective_metrics": {
            "primary": "Exact matrix-multiplication cost sum_t matmuls(p_t)",
            "secondary": [
                "Certified supremum error eps_max",
                "Lower spectral endpoint sigma_min"
            ]
        },
        "founder_item_text": "Newton-Schulz polynomial discovery.",
        "existing_verifier_sufficient": True,
        "related_registry_drafts": []
    }
]


def build_ml_frontier_families() -> list[dict[str, Any]]:
    """Return all 100 ML Frontier family definitions (ML001-ML100), founder-aligned."""
    wave_b_set = set(WAVE_B_OPEN_IDS)
    founder_rows = []
    for raw in founder_aligned_rows():
        e = dict(raw)
        mid = e["ml_id"]
        if mid in wave_b_set:
            e["status"] = "open"
            e["wave"] = "B"
            e["existing_verifier_sufficient"] = True
            e["needed_verifier_semantics"] = None
            if mid in _WAVE_B_FUSION_IDS:
                e["verifier_family"] = "FusionRematDAG"
            elif mid in _WAVE_B_DMC_IDS:
                e["verifier_family"] = "DynamicMaskCover"
        elif mid in WAVE_C_OPEN_WORKSTREAMS:
            e["status"] = "open"
            e["wave"] = "C"
            e["workstream"] = WAVE_C_OPEN_WORKSTREAMS[mid]
        elif mid in WAVE_D_OPEN_VERIFIERS:
            e["status"] = "open"
            e["wave"] = "D"
            e["workstream"] = "D"
            e["verifier_family"] = WAVE_D_OPEN_VERIFIERS[mid]
            e["existing_verifier_sufficient"] = True
            e["needed_verifier_semantics"] = None
        founder_rows.append(e)
    merged = [dict(e) for e in _WAVE_A_ENTRIES] + founder_rows
    merged.sort(key=lambda e: int(e["number"]))
    return merged


def build_roadmap_document() -> dict[str, Any]:
    """Assemble the complete rtz-ml-frontier-roadmap-v1 JSON document."""
    families = build_ml_frontier_families()
    assert len(families) == 100, f"Expected 100 families, got {len(families)}"
    ids = [e["ml_id"] for e in families]
    assert ids == [f"ML{i:03d}" for i in range(1, 101)], "ML001-ML100 sequence mismatch"

    open_ids = [e["ml_id"] for e in families if e["status"] == "open"]
    assert tuple(open_ids) == ALL_ML_FRONTIER_OPEN_IDS, f"Open IDs mismatch: {open_ids}"
    wave_a_ids = [e["ml_id"] for e in families if e["status"] == "open" and e["wave"] == "A"]
    wave_b_ids = [e["ml_id"] for e in families if e["status"] == "open" and e["wave"] == "B"]
    wave_c_ids = [e["ml_id"] for e in families if e["status"] == "open" and e["wave"] == "C"]
    wave_d_ids = [e["ml_id"] for e in families if e["status"] == "open" and e["wave"] == "D"]
    assert tuple(wave_a_ids) == WAVE_A_OPEN_IDS
    assert tuple(wave_b_ids) == WAVE_B_OPEN_IDS
    assert tuple(wave_c_ids) == WAVE_C_OPEN_IDS
    assert tuple(wave_d_ids) == WAVE_D_OPEN_IDS

    counts_by_status: dict[str, int] = {"open": 0, "needs_new_verifier": 0, "research_draft": 0}
    counts_by_priority: dict[str, int] = {"A": 0, "B": 0}
    counts_by_wave: dict[str, int] = {"A": 0, "B": 0, "C": 0, "D": 0}
    counts_by_verifier: dict[str, int] = {}
    for e in families:
        counts_by_status[e["status"]] += 1
        counts_by_priority[e["priority"]] += 1
        counts_by_wave[e["wave"]] += 1
        vf = e["verifier_family"]
        counts_by_verifier[vf] = counts_by_verifier.get(vf, 0) + 1

    impact_summary: list[dict[str, Any]] = []
    for area in IMPACT_AREAS:
        k = area["key"]
        primary_fams = [e["ml_id"] for e in families if e["impact_area"] == k]
        all_fams = [e["ml_id"] for e in families if e["impact_area"] == k or k in e["secondary_impact_areas"]]
        wave_a_fams = [e["ml_id"] for e in families if e["status"] == "open" and e["wave"] == "A" and (e["impact_area"] == k or k in e["secondary_impact_areas"])]
        wave_b_fams = [e["ml_id"] for e in families if e["status"] == "open" and e["wave"] == "B" and (e["impact_area"] == k or k in e["secondary_impact_areas"])]
        impact_summary.append({
            **area,
            "primary_family_count": len(primary_fams),
            "total_related_family_count": len(all_fams),
            "wave_a_open_ids": wave_a_fams,
            "wave_b_open_ids": wave_b_fams,
        })

    return {
        "schema_version": ROADMAP_SCHEMA_VERSION,
        "generated_by": "tools/ml_frontier_generator.py",
        "title": "Race to Zero ML Frontier Roadmap (ML001-ML100)",
        "invariant_note": (
            "Tracks all 100 ML Frontier families cleanly outside the frozen 144-family primary registry "
            "(challenges/registry/problems.json). 84 families (12 Wave A + 20 Wave B + 36 Wave C + 16 Wave D) "
            "are open for competitive intake; needs_new_verifier and research_draft entries never inflate open race counts."
        ),
        "total_families": len(families),
        "wave_a_open_count": len(wave_a_ids),
        "wave_a_open_ids": wave_a_ids,
        "wave_b_open_count": len(wave_b_ids),
        "wave_b_open_ids": wave_b_ids,
        "wave_c_open_count": len(wave_c_ids),
        "wave_c_open_ids": wave_c_ids,
        "wave_d_open_count": len(wave_d_ids),
        "wave_d_open_ids": wave_d_ids,
        "ml_frontier_open_count": len(open_ids),
        "ml_frontier_open_ids": open_ids,
        "counts_by_status": counts_by_status,
        "counts_by_priority": counts_by_priority,
        "counts_by_wave": counts_by_wave,
        "counts_by_verifier_family": dict(sorted(counts_by_verifier.items())),
        "impact_areas": impact_summary,
        "domains": list(DOMAINS),
        "families": families,
    }
