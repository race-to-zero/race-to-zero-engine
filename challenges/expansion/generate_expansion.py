# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Deterministic generator for proposal_map.json (120 IDs / 113 canonical) and coverage_audit.json."""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import sys
from typing import Any

from challenges.classical import load_backlog
from challenges.contracts import training_races_requiring_backward
from challenges.registry.validator import load_registry

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
OUT_DIR = Path(__file__).resolve().parent
PROPOSAL_MAP_OUT = OUT_DIR / "proposal_map.json"
COVERAGE_AUDIT_OUT = OUT_DIR / "coverage_audit.json"

# Exact deduplication pairs (CL canonical, ML secondary)
DEDUP_PAIRS: list[tuple[str, str, str]] = [
    ("CL07", "ML15", "Full k-means (Lloyd, Elkan, Hamerly) — canonical pilot CL07, alias ML15."),
    ("CL08", "ML16", "K-means++ seeding — canonical CL08, alias ML16."),
    ("CL09", "ML17", "Gaussian mixture EM — canonical CL09, alias ML17."),
    ("CL10", "ML18", "E-Means evolutionary clustering (Lu, Tong & Traore, NOT EM) — canonical research CL10, alias ML18."),
    ("CL11", "ML19", "DBSCAN density clustering — canonical CL11, alias ML19."),
    ("CL12", "ML20", "Hierarchical single-linkage clustering — canonical CL12, alias ML20."),
    ("CL35", "ML21", "Full PCA projection — canonical CL35, alias ML21."),
]
DUP_TO_CANON = {dup: canon for canon, dup, _ in DEDUP_PAIRS}
CANON_TO_DUP = {canon: dup for canon, dup, _ in DEDUP_PAIRS}

PILOT_MODULES: dict[str, str] = {
    "CL01": "challenges/classical/pilots/cl01_route_finding.py",
    "CL07": "challenges/classical/pilots/cl07_kmeans.py",
    "ML15": "challenges/classical/pilots/cl07_kmeans.py",
    "CL13": "challenges/classical/pilots/cl13_stable_sort.py",
    "CL19": "challenges/classical/pilots/cl19_edit_distance.py",
    "ML01": "challenges/expansion/pilots/ml01_linear_svm.py",
    "ML02": "challenges/expansion/pilots/ml02_kernel_svm_smo.py",
    "ML28": "challenges/expansion/pilots/ml28_decoder_block.py",
    "ML39": "challenges/expansion/pilots/ml39_moe_training.py",
}
PILOT_PRIORITY_IDS = frozenset({"CL01", "CL07", "CL13", "CL19", "ML01", "ML28", "ML39"})

# Verbatim Section B — Machine learning (ML01..ML78):
# (id, source_list, area, raw_priority, title, related_existing_ids, rationale, track, phases, expr, missing)
ML_ENTRIES: list[tuple[Any, ...]] = [
    # Classical machine learning (ML01-ML24)
    ("ML01", "classical_ml", "Classical machine learning", "first", "Linear SVM training", ["K06"], "Check a regularised binary squared-hinge objective and gap certificate. Freeze intercept treatment and scaling.", "exact_proved_work", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "bounded_convergence_loop"]),
    ("ML02", "classical_ml", "Classical machine learning", "first", "Kernel SVM training · SMO baseline", ["K06"], "Freeze the RBF kernel and C. Check dual feasibility and a certified primal–dual gap, allowing different valid support sets.", "exact_proved_work", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "bounded_convergence_loop"]),
    ("ML03", "classical_ml", "Classical machine learning", "later", "Linear and polynomial SVM prediction", ["K06"], "Check margins and multiclass decisions for frozen kernels, ties and class ordering.", "exact_proved_work", ["inference"], "partial_bounded_kernel", ["kernel_eval_bounds"]),
    ("ML04", "classical_ml", "Classical machine learning", "later", "Support vector regression · SVR (SVM)", ["K06"], "Verify epsilon-insensitive loss, regularisation and the fitted model's optimality gap.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["fp_error_bounds", "bounded_convergence_loop"]),
    ("ML05", "classical_ml", "Classical machine learning", "later", "One-class SVM", ["K06"], "Check the novelty score and decision threshold on boundary cases.", "approximate_proved_bound", ["forward", "inference"], "requires_new_primitives", ["fp_error_bounds"]),
    ("ML06", "classical_ml", "Classical machine learning", "first", "Logistic and softmax regression fitting", ["K07"], "Verify the regularised objective, intercept policy and termination certificate for binary and multiclass fits.", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["verified_exp_log_bounds", "bounded_convergence_loop"]),
    ("ML07", "classical_ml", "Classical machine learning", "first", "Ridge and ordinary least squares", ["K04"], "Check the fitted residual and optimality conditions. Treat rank deficiency as a separate case.", "approximate_proved_bound", ["forward"], "partial_bounded_kernel", ["fp_error_bounds"]),
    ("ML08", "classical_ml", "Classical machine learning", "later", "Lasso and elastic net", ["K07"], "Fix the penalty and verify the objective gap, with explicit zero-coordinate conditions.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["proximal_op_ir", "fp_error_bounds"]),
    ("ML09", "classical_ml", "Classical machine learning", "first", "Tree induction · CART", ["K08"], "Verify all splits, stopping rules, leaf values, ties and missing values for a complete bounded tree.", "exact_proved_work", ["forward"], "partial_bounded_kernel", ["tree_index_ir"]),
    ("ML10", "classical_ml", "Classical machine learning", "later", "Random forest training", ["K01", "K08"], "Freeze sample indices and feature subsets. Compare every prediction and out-of-bag aggregate.", "exact_proved_work", ["forward", "inference"], "requires_new_primitives", ["tree_index_ir", "seeded_prng_semantics"]),
    ("ML11", "classical_ml", "Classical machine learning", "first", "Gradient-boosted trees · XGBoost and LightGBM baselines", ["K01", "K08"], "Freeze bins, regularisation and tree policy per variant. Verify one boosting round, then a bounded sequence.", "exact_proved_work", ["forward", "backward"], "partial_bounded_kernel", ["tree_index_ir", "histogram_split_ir"]),
    ("ML12", "classical_ml", "Classical machine learning", "later", "Naive Bayes", [], "Check Gaussian or multinomial sufficient statistics, smoothing and class scores under separate contracts.", "approximate_proved_bound", ["forward", "inference"], "partial_bounded_kernel", ["verified_exp_log_bounds"]),
    ("ML13", "classical_ml", "Classical machine learning", "later", "Gaussian process regression", ["H01", "N04"], "Check predictive mean and variance under a fixed kernel, noise floor and conditioning bound.", "approximate_proved_bound", ["forward", "inference"], "requires_new_primitives", ["fp_error_bounds", "cholesky_error_bounds"]),
    ("ML14", "classical_ml", "Classical machine learning", "later", "Linear and quadratic discriminant analysis", ["K04"], "Check class statistics, covariance convention and discriminant scores.", "approximate_proved_bound", ["forward", "inference"], "requires_new_primitives", ["fp_error_bounds"]),
    ("ML15", "classical_ml", "Classical machine learning", "first", "Full k-means · Lloyd, Elkan, Hamerly", ["K03"], "With fixed starts, check all centre updates, empty clusters, ties and termination. Reuse classical backlog 07.", "exact_proved_work", ["forward"], "partial_bounded_kernel", ["fp_error_bounds", "bounded_convergence_loop"]),
    ("ML16", "classical_ml", "Classical machine learning", "later", "K-means++ seeding", ["K03"], "Freeze random draws and sampling conventions. Verify selected row IDs. Reuse classical backlog 08.", "approximate_proved_bound", ["forward"], "requires_new_primitives", ["seeded_prng_semantics", "probabilistic_bound_checker"]),
    ("ML17", "classical_ml", "Classical machine learning", "first", "Gaussian mixture EM", ["K05"], "Add the M-step and bounded iteration. Verify likelihood, means, weights, covariances and variance floor. Reuse backlog 09.", "approximate_proved_bound", ["forward", "state_update"], "requires_new_primitives", ["verified_exp_log_bounds", "bounded_convergence_loop"]),
    ("ML18", "classical_ml", "Classical machine learning", "research", "E-Means · evolutionary clustering", ["K03", "K05"], "Confirm the intended algorithm and cluster-count objective. Compare solution quality at fixed budget separately from proved cost. See backlog 10.", "quality_at_fixed_budget", ["forward"], "requires_new_primitives", ["agreed_mathematical_spec", "fp_error_bounds"]),
    ("ML19", "classical_ml", "Classical machine learning", "later", "DBSCAN", ["K02"], "Verify core points, connectivity, deterministic border policy and noise. Reuse backlog 11.", "exact_proved_work", ["forward"], "requires_new_primitives", ["spatial_index_ir", "union_find_ir"]),
    ("ML20", "classical_ml", "Classical machine learning", "later", "Hierarchical clustering", ["G08"], "Check merge heights and clusters at each threshold under single linkage. Reuse backlog 12.", "exact_proved_work", ["forward"], "requires_new_primitives", ["priority_queue_ir", "union_find_ir"]),
    ("ML21", "classical_ml", "Classical machine learning", "first", "Full PCA projection", ["K04"], "Verify centred projections and invariant subspaces, accounting for sign and repeated eigenvalues. Reuse backlog 35.", "approximate_proved_bound", ["forward"], "requires_new_primitives", ["fp_error_bounds", "spectral_solver_ir"]),
    ("ML22", "classical_ml", "Classical machine learning", "later", "Nearest-neighbour index construction and search", ["K02", "Q06"], "Count build and query costs. Give exact search and approximate recall targets distinct versions.", "exact_proved_work", ["inference"], "requires_new_primitives", ["spatial_index_ir"]),
    ("ML23", "classical_ml", "Classical machine learning", "later", "Non-negative matrix factorisation", ["M02"], "Freeze a nonnegative update, zero handling and initial factors. Check a bounded sequence and reconstruction.", "approximate_proved_bound", ["forward", "state_update"], "partial_bounded_kernel", ["fp_error_bounds"]),
    ("ML24", "classical_ml", "Classical machine learning", "later", "Hidden Markov models · Viterbi and forward–backward", ["D03"], "Separate most-likely path and marginal probabilities. Include zero probabilities and tie rules.", "exact_proved_work", ["forward", "backward", "inference"], "requires_new_primitives", ["dp_trellis_ir", "verified_exp_log_bounds"]),
    # Attention and transformer blocks (ML25-ML32)
    ("ML25", "modern_ml", "Attention and transformer blocks", "first", "Dense bidirectional and cross-attention training", ["A01", "A02"], "Support unequal query and context lengths, masking, fully masked rows, output and all three gradients.", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "verified_exp_log_bounds", "cbean_strict_hybrid_fix"]),
    ("ML26", "modern_ml", "Attention and transformer blocks", "first", "Grouped-query prefill and decode", ["A02", "A05"], "Check grouped head mapping, ragged prompts, KV appends and tail pages. Split prefill and decode measurements.", "approximate_proved_bound", ["inference", "state_update"], "partial_bounded_kernel", ["paged_kv_ir", "fp_error_bounds"]),
    ("ML27", "modern_ml", "Attention and transformer blocks", "first", "Sparse and variable-length attention training", ["A04", "A06"], "Add all backward outputs for packed documents and irregular block masks. Count mask generation and reordering.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["sparse_graph_csr", "fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML28", "modern_ml", "Attention and transformer blocks", "first", "Full transformer decoder layer", ["A01", "M02", "F01", "F02", "F04"], "Fuse attention, residuals, norms and MLP. Check forward, full backward and saved-state memory against the composition.", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "verified_exp_log_bounds", "cbean_strict_hybrid_fix"]),
    ("ML29", "modern_ml", "Attention and transformer blocks", "later", "Multi-head latent attention training", ["T07"], "Check compressed projections, rotary terms and weight gradients with recomputation counted.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML30", "modern_ml", "Attention and transformer blocks", "later", "Sliding KV cache and context eviction", ["A03", "A05", "T05"], "Match logical context, positions and updates after eviction. Charge page movement.", "exact_proved_work", ["inference", "state_update"], "requires_new_primitives", ["paged_kv_ir", "cache_line_cost_model"]),
    ("ML31", "modern_ml", "Attention and transformer blocks", "later", "Vision transformer block", ["C07", "B04"], "Check patch positions, bidirectional attention, normalisation, MLP and gradients.", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML32", "modern_ml", "Attention and transformer blocks", "later", "Encoder–decoder training step", ["A01", "F03"], "Verify cross-attention, padding, causal targets and gradients across both stacks.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    # Inference and retrieval (ML33-ML38)
    ("ML33", "modern_ml", "Inference and retrieval", "first", "Continuous batching and chunked prefill", ["A05", "T05"], "Use a fixed arrival trace and memory cap. Preserve sequence outputs. Compare latency and throughput separately.", "timing_only", ["inference", "state_update"], "requires_new_primitives", ["paged_kv_ir", "scheduler_trace_ir"]),
    ("ML34", "modern_ml", "Inference and retrieval", "first", "Speculative decoding end to end", ["T03"], "Include draft cost, verifier, cache rollback, sampling and fallback. Validate the specified acceptance distribution.", "approximate_proved_bound", ["inference", "state_update"], "requires_new_primitives", ["seeded_prng_semantics", "paged_kv_ir"]),
    ("ML35", "modern_ml", "Inference and retrieval", "later", "Quantised KV-cache decoding", ["A05", "Q02"], "Freeze the encoding and check decoded outputs, cache updates and storage. Separate lossy variants.", "approximate_proved_bound", ["inference", "state_update"], "requires_new_primitives", ["low_precision_format_ir", "paged_kv_ir"]),
    ("ML36", "modern_ml", "Inference and retrieval", "later", "Beam search to termination", ["T02"], "Check parent tracking, stopping, length penalties and final sequence ranking across multiple steps.", "exact_proved_work", ["inference"], "requires_new_primitives", ["bounded_while_termination", "priority_queue_ir"]),
    ("ML37", "modern_ml", "Inference and retrieval", "later", "Temperature, top-k and top-p sampling", ["O02", "T01"], "Check composed transforms, ties, valid-token masks, renormalisation and fixed random draws.", "approximate_proved_bound", ["inference"], "partial_bounded_kernel", ["seeded_prng_semantics", "sort_expr_strict_bridge"]),
    ("ML38", "modern_ml", "Inference and retrieval", "later", "Dense retrieval and reranking", ["K02", "Q06"], "Return exact top-k IDs and scores for a frozen embedding corpus. Charge index build separately from query work.", "exact_proved_work", ["inference"], "requires_new_primitives", ["spatial_index_ir", "sort_expr_strict_bridge"]),
    # Experts, sequences and recommendations (ML39-ML46)
    ("ML39", "modern_ml", "Experts, sequences and recommendations", "first", "Mixture-of-experts layer training", ["V07", "S05", "M04", "V08", "P05"], "Check routing, expert computation, aggregation, auxiliary loss and all gradients including dropped tokens.", "approximate_proved_bound", ["forward", "backward", "distributed"], "requires_new_primitives", ["collective_comm_ir", "fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML40", "modern_ml", "Experts, sequences and recommendations", "first", "Selective state-space model training · Mamba", ["R05", "S04"], "Verify scan and convolution gradients with chunk boundary states and variable lengths.", "approximate_proved_bound", ["forward", "backward", "state_update"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML41", "modern_ml", "Experts, sequences and recommendations", "first", "Gated DeltaNet training", ["R03", "R08"], "Check matrix-state recurrence, carried state, all parameter gradients and chunked equivalence.", "approximate_proved_bound", ["forward", "backward", "state_update"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML42", "modern_ml", "Experts, sequences and recommendations", "later", "Recurrent inference and state caching", ["R01", "R02", "R07"], "Verify incremental state and output over resets, ragged lengths and arbitrary chunk boundaries.", "approximate_proved_bound", ["inference", "state_update"], "partial_bounded_kernel", ["fp_error_bounds"]),
    ("ML43", "modern_ml", "Experts, sequences and recommendations", "later", "Graph message-passing training", ["V05", "V06"], "Check gradients with repeated edges, sampled neighbours, isolated nodes and stable sparse accumulation.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["sparse_graph_csr", "fp_error_bounds"]),
    ("ML44", "modern_ml", "Experts, sequences and recommendations", "later", "Recommendation model training · DLRM", ["V01", "V02", "V03"], "Compose embeddings, interactions, dense towers and loss. Check dense and sparse parameter updates.", "approximate_proved_bound", ["forward", "backward", "state_update"], "requires_new_primitives", ["sparse_embedding_ir", "fp_error_bounds"]),
    ("ML45", "modern_ml", "Experts, sequences and recommendations", "later", "Sequential recommendation · HSTU", ["V01", "A04"], "Verify jagged histories, temporal bias, normalisation and backward on a bounded stack.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["sparse_graph_csr", "fp_error_bounds"]),
    ("ML46", "modern_ml", "Experts, sequences and recommendations", "later", "Time-series forecasting", ["R05"], "Check a fixed causal forecast block, lag handling, masked loss and multi-horizon gradients.", "approximate_proved_bound", ["forward", "backward", "inference"], "partial_bounded_kernel", ["fp_error_bounds"]),
    # Precision, optimisation and distributed execution (ML47-ML58)
    ("ML47", "modern_ml", "Precision, optimisation and distributed execution", "first", "FP8 and FP4 scaled matrix multiplication", ["M06", "Q02"], "Specify formats separately, including scales, special values, rounding, accumulation and output casts. Include unpacking.", "approximate_proved_bound", ["forward", "inference"], "requires_new_primitives", ["low_precision_format_ir", "fp_error_bounds"]),
    ("ML48", "modern_ml", "Precision, optimisation and distributed execution", "first", "Low-precision training GEMMs", ["M02", "Q02"], "Cover forward, dX and dW including transposed operands and scaling. Distinguish frozen low-precision semantics from approximation.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["low_precision_format_ir", "fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML49", "modern_ml", "Precision, optimisation and distributed execution", "first", "Quantised adapter training · QLoRA", ["M05", "M06"], "Check frozen weight decoding, factor gradients, activation gradients and temporary memory.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["low_precision_format_ir", "fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML50", "modern_ml", "Precision, optimisation and distributed execution", "first", "Fused optimiser and mixed-precision step", ["F06", "E07"], "Verify unscaling, clipping, overflow skip, master weights, moments and step counters.", "approximate_proved_bound", ["state_update"], "partial_bounded_kernel", ["fp_error_bounds"]),
    ("ML51", "modern_ml", "Precision, optimisation and distributed execution", "later", "Orthogonalised momentum · Muon", ["E04"], "Freeze the matrix iteration, normalisation and coefficients. Check state updates for rectangular matrices.", "approximate_proved_bound", ["state_update"], "requires_new_primitives", ["fp_error_bounds"]),
    ("ML52", "modern_ml", "Precision, optimisation and distributed execution", "later", "Adaptive optimisers · RMSProp and Adafactor", ["E03", "F06"], "Specify each update separately. Check factors, schedules, clipping, epsilon placement and weight decay.", "approximate_proved_bound", ["state_update"], "partial_bounded_kernel", ["fp_error_bounds"]),
    ("ML53", "modern_ml", "Precision, optimisation and distributed execution", "later", "Full Shampoo update", ["E04"], "Verify preconditioner root, damping, refresh frequency and parameter step.", "approximate_proved_bound", ["state_update"], "requires_new_primitives", ["spectral_solver_ir", "fp_error_bounds"]),
    ("ML54", "modern_ml", "Precision, optimisation and distributed execution", "first", "Sharded training step · FSDP and ZeRO", ["P01", "P03", "P08"], "Check parameter gathering, gradient reductions, optimiser shards and state after one complete step.", "approximate_proved_bound", ["forward", "backward", "state_update", "distributed"], "requires_new_primitives", ["collective_comm_ir", "multi_device_host"]),
    ("ML55", "modern_ml", "Precision, optimisation and distributed execution", "later", "Context parallel and ring attention", ["T08", "P01"], "Verify distributed outputs and gradients across uneven partitions, with a fixed communication model.", "approximate_proved_bound", ["forward", "backward", "distributed"], "requires_new_primitives", ["collective_comm_ir", "multi_device_host"]),
    ("ML56", "modern_ml", "Precision, optimisation and distributed execution", "later", "Pipeline parallel scheduling", ["P08"], "Check dependency order, microbatch gradients, memory and recomputation. Freeze transfer and device budgets.", "exact_proved_work", ["forward", "backward", "distributed"], "requires_new_primitives", ["collective_comm_ir", "multi_device_host"]),
    ("ML57", "modern_ml", "Precision, optimisation and distributed execution", "later", "Sparse and block-sparse matrix multiplication", ["Q03", "H03"], "Check sparse structure, duplicates, gradients and metadata. Include packing and conversion costs.", "exact_proved_work", ["forward", "backward"], "requires_new_primitives", ["sparse_graph_csr"]),
    ("ML58", "modern_ml", "Precision, optimisation and distributed execution", "later", "Quantisation calibration and weight fitting", ["Q04", "Q07"], "Freeze calibration inputs, error objective and encoding rules. Keep quality trade-offs separate.", "quality_at_fixed_budget", ["state_update"], "requires_new_primitives", ["low_precision_format_ir", "fp_error_bounds"]),
    # Vision, audio and generative models (ML59-ML70)
    ("ML59", "modern_ml", "Vision, audio and generative models", "first", "Full 2D convolution training", ["C01", "C02"], "Pair forward with input, filter and bias gradients across groups, padding, dilation and stride.", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML60", "modern_ml", "Vision, audio and generative models", "first", "Residual CNN and U-Net blocks", ["C01", "C03", "C08"], "Verify skip connections, resize rules, normalisation, activations and all gradient paths.", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML61", "modern_ml", "Vision, audio and generative models", "first", "Diffusion denoising training", ["C08", "A01"], "Fix timestep, noise samples, conditioning and target parameterisation. Check prediction, loss and gradients.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["seeded_prng_semantics", "fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML62", "modern_ml", "Vision, audio and generative models", "first", "Diffusion and flow sampling", [], "Freeze each solver and schedule. Check bounded latent trajectories, guidance and denoiser call counts.", "approximate_proved_bound", ["inference"], "requires_new_primitives", ["ode_solver_bounds", "fp_error_bounds"]),
    ("ML63", "modern_ml", "Vision, audio and generative models", "later", "Diffusion transformer block · DiT", ["C07", "B04"], "Check timestep modulation, attention, gated residuals and conditioning gradients.", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML64", "modern_ml", "Vision, audio and generative models", "later", "Variational autoencoder · VAE", [], "Use fixed draws, check latent transformation, reconstruction, KL term and gradients.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["seeded_prng_semantics", "verified_exp_log_bounds"]),
    ("ML65", "modern_ml", "Vision, audio and generative models", "later", "Multimodal vision–language fusion", ["C07", "F03"], "Check image token ordering, masks, projection and gradient flow into both encoders.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML66", "modern_ml", "Vision, audio and generative models", "later", "Speech feature extraction", ["N05", "H07"], "Match windowing, STFT, mel projection, padding and log-floor policy.", "approximate_proved_bound", ["forward", "inference"], "requires_new_primitives", ["complex_arithmetic_ir", "fp_error_bounds"]),
    ("ML67", "modern_ml", "Vision, audio and generative models", "later", "Streaming speech recognition", ["D03", "S04"], "Verify chunk state, alignment and decoded tokens for a frozen streaming encoder and decoder.", "approximate_proved_bound", ["inference", "state_update"], "requires_new_primitives", ["dp_trellis_ir", "fp_error_bounds"]),
    ("ML68", "modern_ml", "Vision, audio and generative models", "later", "Image and volume segmentation", ["D07", "C04"], "Check complete 2D and 3D reference blocks, boundary padding, class mask and gradients.", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML69", "modern_ml", "Vision, audio and generative models", "later", "Object detection training", ["B07", "D02"], "Verify assignment, box loss, ignored labels and gradients before suppression.", "approximate_proved_bound", ["forward", "backward"], "requires_new_primitives", ["fp_error_bounds"]),
    ("ML70", "modern_ml", "Vision, audio and generative models", "research", "Adversarial generator training · GAN", [], "Verify one alternating update for fixed samples, loss and parameter state. Keep perceptual scores separate.", "quality_at_fixed_budget", ["forward", "backward", "state_update"], "requires_new_primitives", ["agreed_mathematical_spec", "fp_error_bounds"]),
    # Reinforcement learning and post-training (ML71-ML78)
    ("ML71", "modern_ml", "Reinforcement learning and post-training", "first", "PPO actor–critic update", ["D08"], "Check clipped policy and value losses, entropy, masks and gradients with fixed rollouts.", "approximate_proved_bound", ["forward", "backward", "state_update"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML72", "modern_ml", "Reinforcement learning and post-training", "first", "Generalised advantage estimation · GAE", ["S03"], "Verify discounted returns, truncation, terminal masks and bootstrapping on ragged trajectories.", "approximate_proved_bound", ["forward"], "partial_bounded_kernel", ["fp_error_bounds"]),
    ("ML73", "modern_ml", "Reinforcement learning and post-training", "later", "GRPO end-to-end loss and update", ["D08"], "Verify group rewards, normalisation, KL, token masks, gradients and optimiser state.", "approximate_proved_bound", ["forward", "backward", "state_update"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML74", "modern_ml", "Reinforcement learning and post-training", "later", "Reward modelling and preference ranking", ["D01"], "Check pairwise scores, loss, ties, padding and reward-head gradients.", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["fp_error_bounds", "cbean_strict_hybrid_fix"]),
    ("ML75", "modern_ml", "Reinforcement learning and post-training", "later", "Q-learning and DQN", [], "Freeze replay batch, target network and terminal flags. Verify targets, loss and one update.", "approximate_proved_bound", ["forward", "backward", "state_update"], "requires_new_primitives", ["fp_error_bounds"]),
    ("ML76", "modern_ml", "Reinforcement learning and post-training", "later", "Off-policy actor–critic · SAC", [], "Freeze random draws and target critics. Check critic, actor, entropy coefficient and target updates.", "approximate_proved_bound", ["forward", "backward", "state_update"], "requires_new_primitives", ["seeded_prng_semantics", "fp_error_bounds"]),
    ("ML77", "modern_ml", "Reinforcement learning and post-training", "later", "Distillation training", ["D05"], "Compare student derivatives and teacher masking. D05 student-derivative obligation reconciled in races.json (36 backward families).", "approximate_proved_bound", ["forward", "backward"], "partial_bounded_kernel", ["verified_exp_log_bounds", "fp_error_bounds"]),
    ("ML78", "modern_ml", "Reinforcement learning and post-training", "later", "Contrastive pretraining · CLIP", ["D04", "P01"], "Include distributed negatives, learned temperature and gradients through both encoders.", "approximate_proved_bound", ["forward", "backward", "distributed"], "requires_new_primitives", ["collective_comm_ir", "multi_device_host", "fp_error_bounds"]),
]


def _disposition_for(pid: str, *, duplicate_of: str | None, related: list[str], eval_track: str, raw_priority: str) -> str:
    if raw_priority == "research" or pid in ("CL10", "ML18", "ML70"):
        return "research_or_dependency_gap"
    if duplicate_of is not None:
        return "new_draft"
    if pid in ("ML77",):
        return "new_version"
    if related:
        return "extension_or_case"
    return "new_draft"


def _cl_phases(cl_id: str) -> list[str]:
    if cl_id in ("CL07", "CL09", "CL10"):
        return ["forward", "state_update"]
    if cl_id in ("CL16", "CL21", "CL22", "CL29", "CL38", "CL39", "CL40"):
        return ["inference"]
    return ["forward"]


def build_proposal_map() -> dict[str, Any]:
    bl = load_backlog()
    proposals: list[dict[str, Any]] = []

    for prop in bl["proposals"]:
        compact_id = prop["id"].replace("-", "")  # CL-01 -> CL01
        related = [ov["family_id"] for ov in prop["overlaps_existing_families"]]
        aliases = [prop["id"], *prop["search_aliases"]]
        if compact_id in CANON_TO_DUP:
            aliases.append(CANON_TO_DUP[compact_id])
        aliases = list(dict.fromkeys(aliases))
        raw_prio = "pilot" if compact_id in PILOT_PRIORITY_IDS else ("research" if prop["research_queue"] else "first" if prop["id"] in ("CL-02", "CL-03", "CL-04", "CL-05", "CL-08", "CL-09", "CL-14", "CL-15", "CL-20", "CL-21", "CL-25", "CL-31", "CL-32", "CL-34", "CL-35", "CL-41") else "later")
        pm = PILOT_MODULES.get(compact_id)
        pm_exists = pm is not None and (REPO_ROOT / pm).is_file()
        proposals.append(
            {
                "proposal_id": compact_id,
                "canonical_key": f"classical:{compact_id.lower()}",
                "duplicate_of": None,
                "source_list": "classical",
                "domain": "classical",
                "area": prop["area"],
                "title": prop["title"],
                "priority": raw_prio,
                "disposition": _disposition_for(compact_id, duplicate_of=None, related=related, eval_track=prop["evaluation_track"], raw_priority=raw_prio),
                "owner": "challenges-registry",
                "rationale": prop["notes"],
                "related_existing_ids": sorted(set(related)),
                "aliases": aliases,
                "evaluation_track": prop["evaluation_track"],
                "phases": _cl_phases(compact_id),
                "bean_expressibility": prop["bean_expressibility"],
                "missing_dependencies": list(prop["missing_bean_primitives"]),
                "pilot_module": pm,
                "maturity_level": 1 if pm_exists else 0,
                "test_evidence_status": "prototype_unit_tested" if pm_exists else "proposal_only",
                "publication": "draft",
                "record_enabled": False,
                "dispatch_enabled": False,
            }
        )

    for (mid, src, area, raw_prio, title, related, rationale, track, phases, expr, missing) in ML_ENTRIES:
        dup_of = DUP_TO_CANON.get(mid)
        prio = "pilot" if mid in PILOT_PRIORITY_IDS else raw_prio
        pm = PILOT_MODULES.get(mid)
        pm_exists = pm is not None and (REPO_ROOT / pm).is_file()
        aliases = [mid]
        if dup_of is not None:
            aliases.append(dup_of)
            aliases.append(f"{dup_of[:2]}-{dup_of[2:]}")
        proposals.append(
            {
                "proposal_id": mid,
                "canonical_key": f"classical:{dup_of.lower()}" if dup_of else f"ml:{mid.lower()}",
                "duplicate_of": dup_of,
                "source_list": src,
                "domain": "ml",
                "area": area,
                "title": title,
                "priority": prio,
                "disposition": _disposition_for(mid, duplicate_of=dup_of, related=related, eval_track=track, raw_priority=raw_prio),
                "owner": "challenges-registry",
                "rationale": rationale,
                "related_existing_ids": sorted(set(related)),
                "aliases": list(dict.fromkeys(aliases)),
                "evaluation_track": track,
                "phases": list(phases),
                "bean_expressibility": expr,
                "missing_dependencies": list(missing),
                "pilot_module": pm,
                "maturity_level": 1 if pm_exists else 0,
                "test_evidence_status": "prototype_unit_tested" if pm_exists else "proposal_only",
                "publication": "draft",
                "record_enabled": False,
                "dispatch_enabled": False,
            }
        )

    canonical = [p for p in proposals if p["duplicate_of"] is None]
    counts = {
        "by_source_list": dict(sorted(Counter(p["source_list"] for p in canonical).items())),
        "by_domain": dict(sorted(Counter(p["domain"] for p in canonical).items())),
        "by_area": dict(sorted(Counter(p["area"] for p in canonical).items())),
        "by_priority": dict(sorted(Counter(p["priority"] for p in canonical).items())),
        "by_disposition": dict(sorted(Counter(p["disposition"] for p in canonical).items())),
        "by_evaluation_track": dict(sorted(Counter(p["evaluation_track"] for p in canonical).items())),
        "by_maturity_level": dict(sorted(Counter(str(p["maturity_level"]) for p in canonical).items())),
    }
    return {
        "schema_version": "rtz-proposal-map-v1",
        "title": "Race to Zero Unified 120-Proposal Expansion Map",
        "total_proposal_ids": len(proposals),
        "unique_canonical_count": len(canonical),
        "duplicate_count": len(proposals) - len(canonical),
        "pilot_canonical_ids": sorted(PILOT_PRIORITY_IDS),
        "deduplication_pairs": [
            {"canonical_id": c, "duplicate_id": d, "reason": r} for c, d, r in DEDUP_PAIRS
        ],
        "counts": counts,
        "proposals": proposals,
    }


def _cell(status: str, ids: list[str], evidence: str) -> dict[str, Any]:
    return {"status": status, "linked_ids": ids, "evidence": evidence}


def build_coverage_audit() -> dict[str, Any]:
    reg = load_registry()
    ml_fams = [f for f in reg["families"] if f["domain"] == "Machine learning"]
    ml_cases = sum(len(f["cases"]) for f in ml_fams)
    bwd_count = len(training_races_requiring_backward())

    return {
        "schema_version": "rtz-coverage-audit-v1",
        "baseline": {
            "baseline_commit": "9394b99",
            "eng_commit": "fa67383",
            "site_commit": "6fbbd1a",
            "draft_families": len(reg["families"]),
            "cases": sum(len(f["cases"]) for f in reg["families"]),
            "ml_families": len(ml_fams),
            "ml_cases": ml_cases,
            "backward_contracts": bwd_count,
            "previous_backward_contracts": 35,
            "reconciliation_note": "D05 (Distillation KL divergence) added to requires_backward (35 -> 36). K07 (logistic HVP) kept forward directional derivative (requires_backward=false) with explicit rationale.",
        },
        "phases": ["forward", "backward", "inference", "state_update", "distributed"],
        "model_family_matrix": [
            {
                "model_family": "Dense LLM Transformer",
                "phases": {
                    "forward": _cell("partial", ["A01", "M02", "F01", "F02", "F04", "ML28"], "Draft kernels exist; fused decoder layer proposed (ML28)."),
                    "backward": _cell("partial", ["A01", "M02", "F01", "F02", "F04", "F05", "ML28"], "A01 tile_plan_only; full BF16/softmax/cbean proofs missing."),
                    "inference": _cell("partial", ["M01", "A05", "T01", "T02", "T03", "ML26", "ML33", "ML34"], "M01 timing-only; continuous batching/speculative decode proposed."),
                    "state_update": _cell("partial", ["F06", "E07", "ML50"], "AdamW & clipping drafted; fused mixed-precision step proposed."),
                    "distributed": _cell("missing", ["P01", "P03", "P08", "ML54", "ML55", "ML56"], "No multi-device host or collective IR."),
                },
            },
            {
                "model_family": "MoE LLM",
                "phases": {
                    "forward": _cell("partial", ["M04", "S05", "V07", "V08", "ML39"], "Component kernels drafted; full MoE layer proposed (ML39)."),
                    "backward": _cell("missing", ["ML39"], "Routing/drop-token backward composition unimplemented."),
                    "inference": _cell("partial", ["M04", "A05", "ML26"], "Grouped expert GEMM drafted; full MoE serving unimplemented."),
                    "state_update": _cell("partial", ["F06", "ML50"], "Shared optimiser drafts only."),
                    "distributed": _cell("missing", ["P05", "ML39", "ML54"], "All-to-all dispatch requires multi-device hosts."),
                },
            },
            {
                "model_family": "Long-Context / SSM / Mamba",
                "phases": {
                    "forward": _cell("partial", ["R03", "R04", "R05", "R07", "R08", "S04", "ML40", "ML41"], "Kernel drafts exist; full Mamba/DeltaNet proposed."),
                    "backward": _cell("missing", ["ML40", "ML41"], "Chunk-boundary backward proofs missing."),
                    "inference": _cell("partial", ["R01", "R02", "R07", "ML42"], "Incremental state caching proposed (ML42)."),
                    "state_update": _cell("missing", ["ML40", "ML41", "ML42"], "Carried matrix/conv state contracts unimplemented."),
                    "distributed": _cell("missing", ["ML55"], "Context-parallel scan/attention unimplemented."),
                },
            },
            {
                "model_family": "Vision Transformer / CNN",
                "phases": {
                    "forward": _cell("partial", ["C01", "C02", "C07", "C08", "B04", "ML31", "ML59", "ML60"], "Layer drafts exist; composed ViT/U-Net proposed."),
                    "backward": _cell("partial", ["C01", "C05", "C08", "ML59", "ML60"], "Weight grad/pool/norm drafted; full 2D conv bwd pending."),
                    "inference": _cell("partial", ["C02", "C07", "ML31"], "No frozen Vision reference baseline."),
                    "state_update": _cell("partial", ["F06", "E01"], "Optimiser drafts only."),
                    "distributed": _cell("missing", ["P04", "P07"], "Spatial halo / distributed BN unimplemented."),
                },
            },
            {
                "model_family": "Diffusion / DiT",
                "phases": {
                    "forward": _cell("missing", ["C08", "A01", "ML61", "ML63", "ML64"], "Composed DiT/denoising/VAE blocks not built."),
                    "backward": _cell("missing", ["ML61", "ML63", "ML64"], "Conditioning/noise-param backward missing."),
                    "inference": _cell("missing", ["ML62"], "ODE/flow solver & schedule contracts missing."),
                    "state_update": _cell("partial", ["E08"], "EMA weights timing-only (proposed_work_unit=null)."),
                    "distributed": _cell("missing", ["P01", "ML54"], "Multi-device hosts absent."),
                },
            },
            {
                "model_family": "Multimodal VLM",
                "phases": {
                    "forward": _cell("missing", ["C07", "F03", "ML65"], "Vision-language token fusion proposed (ML65)."),
                    "backward": _cell("missing", ["ML65"], "Cross-encoder gradient flow unimplemented."),
                    "inference": _cell("missing", ["ML65", "ML33"], "Ragged multimodal serving unimplemented."),
                    "state_update": _cell("partial", ["F06"], "Shared optimiser draft only."),
                    "distributed": _cell("missing", ["P01", "ML54"], "Multi-device hosts absent."),
                },
            },
            {
                "model_family": "Speech / ASR",
                "phases": {
                    "forward": _cell("partial", ["D03", "S04", "N05", "H07", "ML66"], "CTC & FFT drafts exist; STFT/mel feature extraction proposed."),
                    "backward": _cell("missing", ["D03", "ML67"], "D03 gradient requirement unresolved; streaming ASR unimplemented."),
                    "inference": _cell("missing", ["ML67"], "Streaming chunk decoder proposed (ML67)."),
                    "state_update": _cell("missing", ["ML67"], "Streaming chunk state unimplemented."),
                    "distributed": _cell("inapplicable", [], "Single-stream audio pilot scope."),
                },
            },
            {
                "model_family": "Recommender / DLRM",
                "phases": {
                    "forward": _cell("partial", ["V01", "V02", "V03", "ML44", "ML45"], "Embedding/FM drafts exist; full DLRM/HSTU proposed."),
                    "backward": _cell("partial", ["V02", "V03", "ML44"], "Sparse table scatter drafted; full composition missing."),
                    "inference": _cell("missing", ["ML44", "ML45", "ML38"], "No retrieval/ranking baseline."),
                    "state_update": _cell("partial", ["E02", "ML44"], "Sparse AdaGrad draft only."),
                    "distributed": _cell("missing", ["P05", "ML44"], "Embedding all-to-all absent."),
                },
            },
            {
                "model_family": "RL / PPO / GRPO",
                "phases": {
                    "forward": _cell("partial", ["D01", "D08", "S03", "ML71", "ML72", "ML73", "ML74"], "Loss drafts exist; full PPO/GAE/GRPO proposed."),
                    "backward": _cell("partial", ["D01", "D08", "ML71", "ML73"], "Policy grads drafted; critic/entropy/DQN/SAC missing."),
                    "inference": _cell("partial", ["T01", "ML34"], "Rollout generation uncomposed."),
                    "state_update": _cell("missing", ["ML71", "ML73", "ML75", "ML76"], "Target-network & replay updates unimplemented."),
                    "distributed": _cell("missing", ["P01", "ML54"], "Multi-device hosts absent."),
                },
            },
            {
                "model_family": "Classical Tabular / SVM / GBDT / Clustering",
                "phases": {
                    "forward": _cell("partial", ["K01", "K03", "K04", "K05", "K07", "K08", "CL07", "ML01", "ML02"], "Single-step K03/K04/K05/K08 drafts + CL07/ML01/ML02 proposed pilots; K07 HVP only."),
                    "backward": _cell("missing", ["ML01", "ML02", "ML04", "ML06", "ML08"], "Fitting/optimality-gap proofs pending."),
                    "inference": _cell("partial", ["K01", "K02", "K06", "ML03"], "Fixed forest/5-NN/RBF-SVM inference drafted."),
                    "state_update": _cell("missing", ["CL09", "CL10", "ML17", "ML18"], "Full EM and E-Means unimplemented."),
                    "distributed": _cell("inapplicable", [], "Single-host CPU classical pilot scope."),
                },
            },
        ],
        "external_references": [
            {
                "name": "MLCommons Training (MLPerf Training)",
                "url": "https://github.com/mlcommons/training",
                "version_or_edition": "v4.1 / v5.0 (reference guide only — unpinned)",
                "license": "Apache-2.0 (verify exact repo LICENSE before any future import)",
                "usage_boundary": "Coverage guide only for representative training workloads; zero imported code, weights, or datasets.",
                "imported_assets": False,
            },
            {
                "name": "MLCommons Inference (MLPerf Inference)",
                "url": "https://github.com/mlcommons/inference",
                "version_or_edition": "Reference guide only — unpinned",
                "license": "Apache-2.0 (verify exact repo LICENSE before any future import)",
                "usage_boundary": "Coverage guide only for serving/decode/retrieval phases; zero imported code, weights, or datasets.",
                "imported_assets": False,
            },
            {
                "name": "scikit-learn",
                "url": "https://github.com/scikit-learn/scikit-learn",
                "version_or_edition": "1.6 (reference guide only)",
                "license": "BSD-3-Clause (verify exact tag before reuse)",
                "usage_boundary": "Coverage guide for classical ML problem definitions (SVM, CART, clustering, PCA); zero imported code.",
                "imported_assets": False,
            },
            {
                "name": "NetworkX",
                "url": "https://github.com/networkx/networkx",
                "version_or_edition": "3.4 (reference guide only)",
                "license": "BSD-3-Clause (verify exact tag before reuse)",
                "usage_boundary": "Coverage guide for classical graph problem definitions; zero imported code.",
                "imported_assets": False,
            },
            {
                "name": "E-Means (Lu, Tong & Traore)",
                "url": "https://citeseerx.ist.psu.edu/",
                "version_or_edition": "Academic paper citation (exact PDF URL pending verification)",
                "license": "Publisher copyright — reference citation only",
                "usage_boundary": "Provisional research-queue citation for CL10/ML18; verify exact objective before any spec.",
                "imported_assets": False,
            },
        ],
        "orientation_gaps": {
            "label": "orientation_only_no_quotas",
            "target_orientation_total": 360,
            "areas": [
                {"area": "Modern ML", "orientation_count": 180, "current_existing_or_proposed": "84 existing ML + 54 proposed ML25-ML78 (drafts)", "note": "Orientation estimate only, no quota."},
                {"area": "Classical ML", "orientation_count": 40, "current_existing_or_proposed": "8 existing K01-K08 + 17 unique proposed ML01-ML14,ML22-ML24 (7 overlap CL)", "note": "Orientation estimate only, no quota."},
                {"area": "Classical algorithms", "orientation_count": 60, "current_existing_or_proposed": "24 existing + 36 non-compression/numerical CL drafts", "note": "Orientation estimate only, no quota."},
                {"area": "Numerical and scientific computing", "orientation_count": 40, "current_existing_or_proposed": "14 existing N/H + CL31-CL36 drafts", "note": "Orientation estimate only, no quota."},
                {"area": "Graphics and rendering", "orientation_count": 20, "current_existing_or_proposed": "6 existing I01-I06 + CL37-CL40 geometry/ray drafts", "note": "Orientation estimate only, no quota."},
                {"area": "Compression and data processing", "orientation_count": 20, "current_existing_or_proposed": "O04-O06 + CL25-CL30 drafts", "note": "Orientation estimate only, no quota."},
            ],
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate proposal_map.json (120 IDs / 113 canonical) and coverage_audit.json."
    )
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)

    pm = build_proposal_map()
    ca = build_coverage_audit()
    pm_bytes = (json.dumps(pm, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    ca_bytes = (json.dumps(ca, indent=2, ensure_ascii=False) + "\n").encode("utf-8")

    if args.check:
        ok = (
            PROPOSAL_MAP_OUT.is_file()
            and COVERAGE_AUDIT_OUT.is_file()
            and PROPOSAL_MAP_OUT.read_bytes() == pm_bytes
            and COVERAGE_AUDIT_OUT.read_bytes() == ca_bytes
        )
        if not ok:
            print("EXPANSION GEN CHECK FAIL: files differ from fresh generation", file=sys.stderr)
            return 1
        print(f"EXPANSION GEN CHECK PASS: total={pm['total_proposal_ids']} unique={pm['unique_canonical_count']} dups={pm['duplicate_count']}")
        return 0

    PROPOSAL_MAP_OUT.write_bytes(pm_bytes)
    COVERAGE_AUDIT_OUT.write_bytes(ca_bytes)
    print(f"WROTE {PROPOSAL_MAP_OUT} ({len(pm_bytes)} B) and {COVERAGE_AUDIT_OUT} ({len(ca_bytes)} B)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
