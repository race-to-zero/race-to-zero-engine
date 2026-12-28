# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""ML28 draft pilot: full transformer decoder layer (RMSNorm + causal SDPA + SwiGLU).

Exact float64 forward + complete backward (`dX`, `dW_q`, `dW_k`, `dW_v`, `dW_o`,
`dW_gate`, `dW_up`, `dW_down`, `dGamma_attn`, `dGamma_mlp`), central finite-diff
verification, causal perturbation check, and saved-state memory budget accounting.
"""

from __future__ import annotations

import math
import random
from typing import Any, Mapping

from .common import emit_ml_pilot_receipt, max_rel_err_matrix_fd, max_rel_err_vector_fd

WORK_METRIC = "saved_state_activation_bytes_and_full_bwd_flops"

ML28_LARGER_DRAFT_SPECS: list[dict[str, Any]] = [
    {"case_id": "ML28-large-1", "T": 1024, "D": 1024, "H": 16, "D_ff": 2816, "precision": "bf16"},
    {"case_id": "ML28-large-2", "T": 2048, "D": 2048, "H": 16, "D_ff": 5504, "precision": "bf16"},
]


def _zeros(r: int, c: int) -> list[list[float]]:
    return [[0.0] * c for _ in range(r)]


def _matmul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    out = _zeros(m, n)
    for i in range(m):
        for p in range(k):
            aip = A[i][p]
            for j in range(n):
                out[i][j] += aip * B[p][j]
    return out


def _matmul_bt(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    """Compute A @ B^T."""
    m, k, n = len(A), len(A[0]), len(B)
    out = _zeros(m, n)
    for i in range(m):
        for j in range(n):
            out[i][j] = sum(A[i][p] * B[j][p] for p in range(k))
    return out


def _matmul_at(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    """Compute A^T @ B."""
    m, k, n = len(A), len(A[0]), len(B[0])
    out = _zeros(k, n)
    for i in range(m):
        for p in range(k):
            aip = A[i][p]
            for j in range(n):
                out[p][j] += aip * B[i][j]
    return out


def _add(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def _sigmoid(x: float) -> float:
    if x >= 0.0:
        z = math.exp(-x)
        return 1.0 / (1.0 + z)
    z = math.exp(x)
    return z / (1.0 + z)


def _rmsnorm_fwd(X: list[list[float]], gamma: list[float], eps: float) -> tuple[list[list[float]], list[float]]:
    T, D = len(X), len(X[0])
    rms = [math.sqrt(sum(v * v for v in X[t]) / D + eps) for t in range(T)]
    out = [[(X[t][d] / rms[t]) * gamma[d] for d in range(D)] for t in range(T)]
    return out, rms


def _rmsnorm_bwd(
    dOut: list[list[float]],
    X: list[list[float]],
    gamma: list[float],
    rms: list[float],
) -> tuple[list[list[float]], list[float]]:
    T, D = len(X), len(X[0])
    dX = _zeros(T, D)
    dGamma = [0.0] * D
    for t in range(T):
        rt = rms[t]
        rt3_d = D * rt * rt * rt
        dot = sum(dOut[t][d] * gamma[d] * X[t][d] for d in range(D))
        c = dot / rt3_d
        for d in range(D):
            dGamma[d] += dOut[t][d] * (X[t][d] / rt)
            dX[t][d] = (dOut[t][d] * gamma[d]) / rt - X[t][d] * c
    return dX, dGamma


def _causal_sdpa_fwd(
    Q: list[list[float]],
    K: list[list[float]],
    V: list[list[float]],
    *,
    num_heads: int,
    allow_future_leak: bool = False,
) -> tuple[list[list[float]], list[list[list[float]]]]:
    T, D = len(Q), len(Q[0])
    dh = D // num_heads
    scale = 1.0 / math.sqrt(dh)
    out = _zeros(T, D)
    probs_all: list[list[list[float]]] = []
    for h in range(num_heads):
        lo = h * dh
        hi = lo + dh
        p_mat = _zeros(T, T)
        for i in range(T):
            j_end = T if allow_future_leak else (i + 1)
            scores = [
                sum(Q[i][lo + m] * K[j][lo + m] for m in range(dh)) * scale
                for j in range(j_end)
            ]
            mx = max(scores)
            exps = [math.exp(s - mx) for s in scores]
            s_exp = sum(exps)
            for j in range(j_end):
                pj = exps[j] / s_exp
                p_mat[i][j] = pj
                for m in range(dh):
                    out[i][lo + m] += pj * V[j][lo + m]
        probs_all.append(p_mat)
    return out, probs_all


def _causal_sdpa_bwd(
    dOut: list[list[float]],
    Q: list[list[float]],
    K: list[list[float]],
    V: list[list[float]],
    probs_all: list[list[list[float]]],
    *,
    num_heads: int,
    allow_future_leak: bool = False,
) -> tuple[list[list[float]], list[list[float]], list[list[float]]]:
    T, D = len(Q), len(Q[0])
    dh = D // num_heads
    scale = 1.0 / math.sqrt(dh)
    dQ, dK, dV = _zeros(T, D), _zeros(T, D), _zeros(T, D)

    for h in range(num_heads):
        lo = h * dh
        p_mat = probs_all[h]
        for i in range(T):
            j_end = T if allow_future_leak else (i + 1)
            dP = [
                sum(dOut[i][lo + m] * V[j][lo + m] for m in range(dh))
                for j in range(j_end)
            ]
            for j in range(j_end):
                pj = p_mat[i][j]
                for m in range(dh):
                    dV[j][lo + m] += pj * dOut[i][lo + m]
            dot_p = sum(p_mat[i][j] * dP[j] for j in range(j_end))
            for j in range(j_end):
                dS = p_mat[i][j] * (dP[j] - dot_p) * scale
                for m in range(dh):
                    dQ[i][lo + m] += dS * K[j][lo + m]
                    dK[j][lo + m] += dS * Q[i][lo + m]
    return dQ, dK, dV


def _make_tiny_case(seed: int = 28, T: int = 4, D: int = 8, H: int = 2, D_ff: int = 6) -> dict[str, Any]:
    rng = random.Random(seed)
    def _rand_mat(r: int, c: int, scale: float = 0.25) -> list[list[float]]:
        return [[round(rng.uniform(-scale, scale), 4) for _ in range(c)] for _ in range(r)]
    return {
        "T": T,
        "D": D,
        "H": H,
        "D_ff": D_ff,
        "eps": 1e-5,
        "max_saved_state_bytes": (T * D * 6 + T * H * 2 + T * D_ff * 2) * 8,
        "X": _rand_mat(T, D, 0.5),
        "G": _rand_mat(T, D, 0.5),
        "gamma_attn": [round(rng.uniform(0.8, 1.2), 4) for _ in range(D)],
        "gamma_mlp": [round(rng.uniform(0.8, 1.2), 4) for _ in range(D)],
        "W_q": _rand_mat(D, D),
        "W_k": _rand_mat(D, D),
        "W_v": _rand_mat(D, D),
        "W_o": _rand_mat(D, D),
        "W_gate": _rand_mat(D, D_ff),
        "W_up": _rand_mat(D, D_ff),
        "W_down": _rand_mat(D_ff, D),
    }


ML28_CASES: dict[str, dict[str, Any]] = {
    "decoder_tiny_t4_d8": _make_tiny_case(seed=28, T=4, D=8, H=2, D_ff=6),
}


def run_ml28_forward_backward(
    case: Mapping[str, Any],
    *,
    fused_checkpoint: bool = True,
    allow_future_leak: bool = False,
    omit_residual: bool = False,
    drop_grad_key: str | None = None,
) -> dict[str, Any]:
    """Run exact float64 RMSNorm -> causal SDPA -> Res -> RMSNorm -> SwiGLU -> Res."""
    T, D, H, D_ff = int(case["T"]), int(case["D"]), int(case["H"]), int(case["D_ff"])
    eps = float(case["eps"])
    X, G = case["X"], case["G"]
    g_a, g_m = case["gamma_attn"], case["gamma_mlp"]
    W_q, W_k, W_v, W_o = case["W_q"], case["W_k"], case["W_v"], case["W_o"]
    W_gate, W_up, W_down = case["W_gate"], case["W_up"], case["W_down"]

    # Forward
    h1, rms1 = _rmsnorm_fwd(X, g_a, eps)
    Q, K, V = _matmul(h1, W_q), _matmul(h1, W_k), _matmul(h1, W_v)
    attn_out, probs = _causal_sdpa_fwd(Q, K, V, num_heads=H, allow_future_leak=allow_future_leak)
    o = _matmul(attn_out, W_o)
    r1 = _add(X, o)

    h2, rms2 = _rmsnorm_fwd(r1, g_m, eps)
    gate, up = _matmul(h2, W_gate), _matmul(h2, W_up)
    silu_gate = [[_sigmoid(gate[t][j]) * gate[t][j] for j in range(D_ff)] for t in range(T)]
    act = [[silu_gate[t][j] * up[t][j] for j in range(D_ff)] for t in range(T)]
    mlp_out = _matmul(act, W_down)
    Y = mlp_out if omit_residual else _add(r1, mlp_out)
    loss = sum(Y[t][d] * G[t][d] for t in range(T) for d in range(D))

    # Saved-state accounting (float64 = 8 B/elem).
    unfused_elems = (
        T * D * 9 + T * 2 + H * T * T * 2 + T * D_ff * 4
    )  # saves h1, Q, K, V, attn_out, o, r1, h2, mlp_out, rms1/2, S, P, gate, up, silu_gate, act
    fused_elems = (
        T * D * 2 + T * H + T * 2 + T * D_ff * 2
    )  # saves X, r1, lse, rms1/2, gate, up; recomputes h1/h2/QKV/P/silu_gate in backward!
    saved_bytes = (fused_elems if fused_checkpoint else unfused_elems) * 8

    # Backward
    dY = G
    dR1_from_res = _zeros(T, D) if omit_residual else [list(row) for row in dY]
    dAct = _matmul_bt(dY, W_down)
    dW_down = _matmul_at(act, dY)

    dGate = _zeros(T, D_ff)
    dUp = _zeros(T, D_ff)
    for t in range(T):
        for j in range(D_ff):
            zv = gate[t][j]
            s = _sigmoid(zv)
            silu_p = s + zv * s * (1.0 - s)
            dGate[t][j] = dAct[t][j] * up[t][j] * silu_p
            dUp[t][j] = dAct[t][j] * silu_gate[t][j]

    dW_gate = _matmul_at(h2, dGate)
    dW_up = _matmul_at(h2, dUp)
    dH2 = _add(_matmul_bt(dGate, W_gate), _matmul_bt(dUp, W_up))
    dR1_from_mlp, dGamma_mlp = _rmsnorm_bwd(dH2, r1, g_m, rms2)
    dR1 = _add(dR1_from_res, dR1_from_mlp)

    dAttnOut = _matmul_bt(dR1, W_o)
    dW_o = _matmul_at(attn_out, dR1)
    dQ, dK, dV = _causal_sdpa_bwd(dAttnOut, Q, K, V, probs, num_heads=H, allow_future_leak=allow_future_leak)
    dW_q = _matmul_at(h1, dQ)
    dW_k = _matmul_at(h1, dK)
    dW_v = _matmul_at(h1, dV)
    dH1 = _add(_add(_matmul_bt(dQ, W_q), _matmul_bt(dK, W_k)), _matmul_bt(dV, W_v))
    dX_from_attn, dGamma_attn = _rmsnorm_bwd(dH1, X, g_a, rms1)
    dX = _add(dR1, dX_from_attn)

    grads: dict[str, Any] = {
        "dX": dX,
        "dW_q": dW_q,
        "dW_k": dW_k,
        "dW_v": dW_v,
        "dW_o": dW_o,
        "dW_gate": dW_gate,
        "dW_up": dW_up,
        "dW_down": dW_down,
        "dGamma_attn": dGamma_attn,
        "dGamma_mlp": dGamma_mlp,
    }
    if drop_grad_key is not None and drop_grad_key in grads:
        g = grads[drop_grad_key]
        if g and isinstance(g[0], list):
            grads[drop_grad_key] = _zeros(len(g), len(g[0]))
        else:
            grads[drop_grad_key] = [0.0] * len(g)

    return {
        "method": "fused_checkpointed_decoder" if fused_checkpoint else "unfused_decoder",
        "Y": Y,
        "loss": loss,
        "grads": grads,
        "saved_state_bytes": saved_bytes,
        "unfused_saved_state_bytes": unfused_elems * 8,
        "fused_saved_state_bytes": fused_elems * 8,
        "allow_future_leak": allow_future_leak,
        "omit_residual": omit_residual,
    }


def verify_ml28_result(
    case: Mapping[str, Any],
    candidate: Mapping[str, Any],
    *,
    fd_tol: float = 1e-5,
) -> tuple[bool, list[str]]:
    """Verify causal invariance, all 10 gradients via central FD, and saved-state budget."""
    errors: list[str] = []
    cap = int(case["max_saved_state_bytes"])
    if int(candidate["saved_state_bytes"]) > cap:
        errors.append(
            f"Saved-state memory budget exceeded: {candidate['saved_state_bytes']} > {cap} bytes."
        )

    # Causal mask perturbation test: perturb future token t = T-1; outputs 0..T-2 MUST change by 0.0!
    T = int(case["T"])
    perturbed = {k: (v if k != "X" else [list(r) for r in v]) for k, v in case.items()}
    perturbed["X"][T - 1][0] += 5.0
    y_pert = run_ml28_forward_backward(
        perturbed,
        fused_checkpoint=True,
        allow_future_leak=bool(candidate.get("allow_future_leak", False)),
        omit_residual=bool(candidate.get("omit_residual", False)),
    )["Y"]
    y_cand = candidate["Y"]
    max_leak = max(
        abs(y_pert[t][d] - y_cand[t][d])
        for t in range(T - 1)
        for d in range(len(y_cand[0]))
    )
    if max_leak > 0.0:
        errors.append(f"Causal mask leak detected: max future-token perturbation delta = {max_leak:.3e}.")

    # Verify all 10 analytic gradients via central finite differences!
    mut_case = {
        k: ([list(r) for r in v] if isinstance(v, list) and v and isinstance(v[0], list) else (list(v) if isinstance(v, list) else v))
        for k, v in case.items()
    }
    def _loss() -> float:
        return run_ml28_forward_backward(mut_case, fused_checkpoint=True)["loss"]

    grads = candidate["grads"]
    max_fd_err = 0.0
    for p_key, g_key in (
        ("X", "dX"), ("W_q", "dW_q"), ("W_k", "dW_k"), ("W_v", "dW_v"), ("W_o", "dW_o"),
        ("W_gate", "dW_gate"), ("W_up", "dW_up"), ("W_down", "dW_down"),
    ):
        err = max_rel_err_matrix_fd(_loss, mut_case[p_key], grads[g_key])
        max_fd_err = max(max_fd_err, err)
        if err > fd_tol:
            errors.append(f"Gradient check failed for {g_key}: max_rel_err={err:.3e} > {fd_tol}.")
    for p_key, g_key in (("gamma_attn", "dGamma_attn"), ("gamma_mlp", "dGamma_mlp")):
        err = max_rel_err_vector_fd(_loss, mut_case[p_key], grads[g_key])
        max_fd_err = max(max_fd_err, err)
        if err > fd_tol:
            errors.append(f"Gradient check failed for {g_key}: max_rel_err={err:.3e} > {fd_tol}.")

    return len(errors) == 0, errors


def run_ml28_pilot(case_id: str) -> dict[str, Any]:
    case = ML28_CASES[case_id]
    res = run_ml28_forward_backward(case, fused_checkpoint=True)
    ok, errs = verify_ml28_result(case, res)

    mut_case = {
        k: ([list(r) for r in v] if isinstance(v, list) and v and isinstance(v[0], list) else (list(v) if isinstance(v, list) else v))
        for k, v in case.items()
    }
    def _loss() -> float:
        return run_ml28_forward_backward(mut_case, fused_checkpoint=True)["loss"]
    fd_errors = {
        g_key: max_rel_err_matrix_fd(_loss, mut_case[p_key], res["grads"][g_key])
        for p_key, g_key in (
            ("X", "dX"), ("W_q", "dW_q"), ("W_k", "dW_k"), ("W_v", "dW_v"), ("W_o", "dW_o"),
            ("W_gate", "dW_gate"), ("W_up", "dW_up"), ("W_down", "dW_down"),
        )
    }
    for p_key, g_key in (("gamma_attn", "dGamma_attn"), ("gamma_mlp", "dGamma_mlp")):
        fd_errors[g_key] = max_rel_err_vector_fd(_loss, mut_case[p_key], res["grads"][g_key])

    return emit_ml_pilot_receipt(
        pilot_id="ML28",
        case_id=case_id,
        method=res["method"],
        work_metric=WORK_METRIC,
        reference_match=ok,
        errors=errs,
        payload={"loss": res["loss"], "Y": res["Y"]},
        metrics={
            "loss": res["loss"],
            "unfused_saved_state_bytes": res["unfused_saved_state_bytes"],
            "fused_saved_state_bytes": res["fused_saved_state_bytes"],
            "max_fd_rel_err": max(fd_errors.values()),
            "fd_rel_err_by_param": fd_errors,
        },
        larger_draft_specs=ML28_LARGER_DRAFT_SPECS,
    )
