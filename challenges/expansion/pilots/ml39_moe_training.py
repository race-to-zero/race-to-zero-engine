# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""ML39 draft pilot: Mixture-of-Experts (MoE) layer training with dropped tokens & empty experts.

Exact float64 forward + full backward (`dX`, `dW_router`, `dW1_e`, `dW2_e`):
- Softmax top-k routing with explicit capacity factor.
- Dropped tokens produce exact 0 output and 0 main-loss gradient leakage.
- Empty experts (0 assigned tokens) never divide by zero, NaN, or crash.
- Switch-style auxiliary load-balancing loss `L_aux = alpha * E * sum_e f_e * P_e`.
- Verified against central finite differences on smooth inputs away from tie flips.
"""

from __future__ import annotations

import math
import random
from typing import Any, Mapping

from .common import emit_ml_pilot_receipt, max_rel_err_matrix_fd

WORK_METRIC = "expert_and_router_flops_with_capacity_accounting"

ML39_LARGER_DRAFT_SPECS: list[dict[str, Any]] = [
    {"case_id": "ML39-large-1", "T": 2048, "D": 1024, "E": 8, "top_k": 2, "capacity_factor": 1.25},
    {"case_id": "ML39-large-2", "T": 4096, "D": 2048, "E": 16, "top_k": 2, "capacity_factor": 1.0},
]


def _zeros(r: int, c: int) -> list[list[float]]:
    return [[0.0] * c for _ in range(r)]


def _softmax(row: list[float]) -> list[float]:
    mx = max(row)
    exps = [math.exp(v - mx) for v in row]
    s = sum(exps)
    return [e / s for e in exps]


def _make_moe_case() -> dict[str, Any]:
    rng = random.Random(39)
    T, D, H, E = 6, 4, 3, 4
    X = [[round(rng.uniform(-0.6, 0.6), 4) for _ in range(D)] for _ in range(T)]
    # Design X/W_router so tokens strongly prefer distinct experts WITH:
    # - 4 tokens preferring Expert 0 (capacity=2 -> 2 explicit DROPPED tokens!)
    # - 2 tokens preferring Expert 1
    # - 0 tokens preferring Expert 2 or Expert 3 (2 explicit EMPTY experts!)
    X[0] = [2.0, 0.1, 0.0, 0.2]
    X[1] = [2.1, -0.1, 0.1, 0.0]
    X[2] = [1.9, 0.2, -0.1, 0.1]
    X[3] = [2.2, 0.0, 0.2, -0.1]
    X[4] = [0.1, 2.0, 0.0, 0.1]
    X[5] = [-0.1, 2.1, 0.1, -0.1]
    # Clear logit margin (> 4.0) keeps top-1 routing strictly stable under eps=1e-6 FD!
    W_router = [
        [2.0, -1.0, -2.0, -2.0],
        [-1.0, 2.0, -2.0, -2.0],
        [0.0, 0.0, -1.5, -1.5],
        [0.0, 0.0, -1.5, -1.5],
    ]
    W1 = [
        [[round(rng.uniform(-0.3, 0.3), 4) for _ in range(H)] for _ in range(D)]
        for _ in range(E)
    ]
    W2 = [
        [[round(rng.uniform(-0.3, 0.3), 4) for _ in range(D)] for _ in range(H)]
        for _ in range(E)
    ]
    G = [[round(rng.uniform(-0.5, 0.5), 4) for _ in range(D)] for _ in range(T)]
    return {
        "T": T,
        "D": D,
        "H": H,
        "E": E,
        "top_k": 1,
        "capacity_factor": 1.0,
        "capacity": 2,
        "alpha_aux": 0.05,
        "X": X,
        "G": G,
        "W_router": W_router,
        "W1": W1,
        "W2": W2,
    }


ML39_CASES: dict[str, dict[str, Any]] = {
    "moe_dropped_and_empty": _make_moe_case(),
}


def run_ml39_forward_backward(
    case: Mapping[str, Any],
    *,
    leak_dropped_grad: bool = False,
    omit_router_grad: bool = False,
    corrupt_aux_loss: bool = False,
    allow_capacity_overflow: bool = False,
) -> dict[str, Any]:
    """Exact float64 MoE forward + backward handling dropped tokens and empty experts."""
    T, D, H, E = int(case["T"]), int(case["D"]), int(case["H"]), int(case["E"])
    top_k = int(case["top_k"])
    capacity = int(case["capacity"])
    alpha_aux = float(case["alpha_aux"])
    X, G = case["X"], case["G"]
    W_router, W1, W2 = case["W_router"], case["W1"], case["W2"]

    # Router logits & softmax probabilities.
    logits = [[sum(X[t][d] * W_router[d][e] for d in range(D)) for e in range(E)] for t in range(T)]
    probs = [_softmax(row) for row in logits]

    # Top-k selection & deterministic capacity enforcement.
    selected: list[list[int]] = []
    routed_counts = [0] * E
    accepted_counts = [0] * E
    assignments: list[tuple[int, int, float]] = []  # (token, expert, gate_weight)
    dropped_tokens: list[tuple[int, int]] = []
    raw_weights: dict[tuple[int, int], float] = {}

    for t in range(T):
        order = sorted(range(E), key=lambda e: (-probs[t][e], e))
        chosen = order[:top_k]
        selected.append(chosen)
        denom = sum(probs[t][e] for e in chosen)
        for e in chosen:
            routed_counts[e] += 1
            if allow_capacity_overflow or accepted_counts[e] < capacity:
                accepted_counts[e] += 1
                w_te = probs[t][e] / denom if top_k > 1 else probs[t][e]
                raw_weights[(t, e)] = w_te
                assignments.append((t, e, w_te))
            else:
                dropped_tokens.append((t, e))

    # Auxiliary load-balancing loss (Switch-style: f_e = routed_counts[e] / (T * top_k)).
    f_frac = [routed_counts[e] / (T * top_k) for e in range(E)]
    P_mean = [sum(probs[t][e] for t in range(T)) / T for e in range(E)]
    aux_loss = alpha_aux * E * sum(f_frac[e] * P_mean[e] for e in range(E))
    if corrupt_aux_loss:
        aux_loss += 1.0

    # Expert forward (smooth tanh FFN so central finite differences are exact).
    Y = _zeros(T, D)
    expert_cache: list[tuple[int, int, float, list[float], list[float], list[float]]] = []
    for t, e, w_te in assignments:
        pre = [sum(X[t][d] * W1[e][d][h] for d in range(D)) for h in range(H)]
        hid = [math.tanh(v) for v in pre]
        out_e = [sum(hid[h] * W2[e][h][d] for h in range(H)) for d in range(D)]
        for d in range(D):
            Y[t][d] += w_te * out_e[d]
        expert_cache.append((t, e, w_te, pre, hid, out_e))

    main_loss = sum(Y[t][d] * G[t][d] for t in range(T) for d in range(D))
    total_loss = main_loss + aux_loss

    # Backward.
    dX = _zeros(T, D)
    dW_router = _zeros(D, E)
    dW1 = [_zeros(D, H) for _ in range(E)]
    dW2 = [_zeros(H, D) for _ in range(E)]
    dProbs = _zeros(T, E)

    # Aux loss gradient w.r.t. probs.
    for t in range(T):
        for e in range(E):
            dProbs[t][e] += alpha_aux * E * f_frac[e] / T

    # Main loss gradient through accepted expert paths only.
    for t, e, w_te, _pre, hid, out_e in expert_cache:
        dOut_e = [G[t][d] * w_te for d in range(D)]
        dW_te = sum(G[t][d] * out_e[d] for d in range(D))
        if top_k == 1:
            dProbs[t][e] += dW_te
        else:
            chosen = selected[t]
            denom = sum(probs[t][c] for c in chosen)
            for c in chosen:
                if c == e:
                    dProbs[t][c] += dW_te * (denom - probs[t][e]) / (denom * denom)
                else:
                    dProbs[t][c] += dW_te * (-probs[t][e]) / (denom * denom)

        for h in range(H):
            for d in range(D):
                dW2[e][h][d] += hid[h] * dOut_e[d]
        dHid = [sum(dOut_e[d] * W2[e][h][d] for d in range(D)) for h in range(H)]
        dPre = [dHid[h] * (1.0 - hid[h] * hid[h]) for h in range(H)]
        for d in range(D):
            for h in range(H):
                dW1[e][d][h] += X[t][d] * dPre[h]
            dX[t][d] += sum(dPre[h] * W1[e][d][h] for h in range(H))

    # Optional negative-test fault: inject bogus gradient on dropped tokens.
    if leak_dropped_grad and dropped_tokens:
        t_drop, e_drop = dropped_tokens[0]
        for d in range(D):
            dX[t_drop][d] += 0.25
            for h in range(H):
                dW1[e_drop][d][h] += 0.25

    # Softmax backward into logits -> dX, dW_router.
    if not omit_router_grad:
        for t in range(T):
            dot_p = sum(probs[t][e] * dProbs[t][e] for e in range(E))
            for e in range(E):
                dLogit = probs[t][e] * (dProbs[t][e] - dot_p)
                for d in range(D):
                    dW_router[d][e] += X[t][d] * dLogit
                    dX[t][d] += dLogit * W_router[d][e]

    empty_experts = [e for e in range(E) if accepted_counts[e] == 0]
    return {
        "method": "moe_topk_capacity_tanh_exact",
        "Y": Y,
        "main_loss": main_loss,
        "aux_loss": aux_loss,
        "total_loss": total_loss,
        "accepted_counts": accepted_counts,
        "routed_counts": routed_counts,
        "dropped_tokens": [list(p) for p in dropped_tokens],
        "empty_experts": empty_experts,
        "capacity": capacity,
        "grads": {
            "dX": dX,
            "dW_router": dW_router,
            "dW1": dW1,
            "dW2": dW2,
        },
        "allow_capacity_overflow": allow_capacity_overflow,
        "corrupt_aux_loss": corrupt_aux_loss,
    }


def verify_ml39_result(
    case: Mapping[str, Any],
    candidate: Mapping[str, Any],
    *,
    fd_tol: float = 1e-5,
) -> tuple[bool, list[str]]:
    """Verify capacity, aux loss, dropped-token isolation, empty experts, and FD grads."""
    errors: list[str] = []
    T, E, capacity = int(case["T"]), int(case["E"]), int(case["capacity"])
    top_k = int(case["top_k"])
    alpha_aux = float(case["alpha_aux"])

    for e, cnt in enumerate(candidate["accepted_counts"]):
        if cnt > capacity:
            errors.append(f"Capacity overflow on expert {e}: {cnt} > {capacity}.")

    # Verify NaN/Inf absence across outputs and all gradients (critical for empty experts).
    for row in candidate["Y"]:
        if any(not math.isfinite(v) for v in row):
            errors.append("Non-finite value in MoE output Y.")
    for e in range(E):
        if any(not math.isfinite(v) for row in candidate["grads"]["dW1"][e] for v in row):
            errors.append(f"Non-finite gradient in dW1[{e}].")
        if any(not math.isfinite(v) for row in candidate["grads"]["dW2"][e] for v in row):
            errors.append(f"Non-finite gradient in dW2[{e}].")

    # Verify exact auxiliary loss independently.
    ref = run_ml39_forward_backward(case)
    if abs(candidate["aux_loss"] - ref["aux_loss"]) > 1e-9:
        errors.append(
            f"Auxiliary load-balancing loss mismatch: got {candidate['aux_loss']:.6f}, expected {ref['aux_loss']:.6f}."
        )

    # Verify dropped tokens receive ZERO main-loss gradient (test with alpha_aux=0).
    no_aux_case = dict(case)
    no_aux_case["alpha_aux"] = 0.0
    no_aux_res = run_ml39_forward_backward(no_aux_case)
    dropped_set = {t for t, _ in candidate["dropped_tokens"]}
    for t in dropped_set:
        # Check whether ALL top_k slots for token t were dropped.
        assigned_for_t = any(
            abs(v) > 0.0 for v in no_aux_res["Y"][t]
        )
        if not assigned_for_t:
            if any(abs(v) > 1e-12 for v in no_aux_res["grads"]["dX"][t]):
                errors.append(f"Dropped token {t} leaked non-zero main-loss dX gradient.")

    # Verify full analytic gradients against central finite differences!
    mut_case = {
        "T": T,
        "D": case["D"],
        "H": case["H"],
        "E": E,
        "top_k": top_k,
        "capacity_factor": case["capacity_factor"],
        "capacity": capacity,
        "alpha_aux": alpha_aux,
        "X": [list(r) for r in case["X"]],
        "G": [list(r) for r in case["G"]],
        "W_router": [list(r) for r in case["W_router"]],
        "W1": [[list(r) for r in m] for m in case["W1"]],
        "W2": [[list(r) for r in m] for m in case["W2"]],
    }
    def _loss() -> float:
        return run_ml39_forward_backward(mut_case)["total_loss"]

    grads = candidate["grads"]
    for p_key, g_key in (("X", "dX"), ("W_router", "dW_router")):
        err = max_rel_err_matrix_fd(_loss, mut_case[p_key], grads[g_key])
        if err > fd_tol:
            errors.append(f"Gradient check failed for {g_key}: max_rel_err={err:.3e} > {fd_tol}.")
    for e in range(E):
        e1 = max_rel_err_matrix_fd(_loss, mut_case["W1"][e], grads["dW1"][e])
        e2 = max_rel_err_matrix_fd(_loss, mut_case["W2"][e], grads["dW2"][e])
        if e1 > fd_tol:
            errors.append(f"Gradient check failed for dW1[{e}]: max_rel_err={e1:.3e} > {fd_tol}.")
        if e2 > fd_tol:
            errors.append(f"Gradient check failed for dW2[{e}]: max_rel_err={e2:.3e} > {fd_tol}.")

    return len(errors) == 0, errors


def run_ml39_pilot(case_id: str) -> dict[str, Any]:
    case = ML39_CASES[case_id]
    res = run_ml39_forward_backward(case)
    ok, errs = verify_ml39_result(case, res)

    mut_case = {
        **case,
        "X": [list(r) for r in case["X"]],
        "G": [list(r) for r in case["G"]],
        "W_router": [list(r) for r in case["W_router"]],
        "W1": [[list(r) for r in m] for m in case["W1"]],
        "W2": [[list(r) for r in m] for m in case["W2"]],
    }
    def _loss() -> float:
        return run_ml39_forward_backward(mut_case)["total_loss"]
    max_fd = max(
        max_rel_err_matrix_fd(_loss, mut_case["X"], res["grads"]["dX"]),
        max_rel_err_matrix_fd(_loss, mut_case["W_router"], res["grads"]["dW_router"]),
        *(max_rel_err_matrix_fd(_loss, mut_case["W1"][e], res["grads"]["dW1"][e]) for e in range(case["E"])),
        *(max_rel_err_matrix_fd(_loss, mut_case["W2"][e], res["grads"]["dW2"][e]) for e in range(case["E"])),
    )

    return emit_ml_pilot_receipt(
        pilot_id="ML39",
        case_id=case_id,
        method=res["method"],
        work_metric=WORK_METRIC,
        reference_match=ok,
        errors=errs,
        payload={"total_loss": res["total_loss"], "aux_loss": res["aux_loss"]},
        metrics={
            "main_loss": res["main_loss"],
            "aux_loss": res["aux_loss"],
            "total_loss": res["total_loss"],
            "accepted_counts": res["accepted_counts"],
            "dropped_token_count": len(res["dropped_tokens"]),
            "empty_experts": res["empty_experts"],
            "empty_expert_count": len(res["empty_experts"]),
            "max_fd_rel_err": max_fd,
        },
        larger_draft_specs=ML39_LARGER_DRAFT_SPECS,
    )
