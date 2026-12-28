# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""ML02 draft pilot: RBF kernel SVM training (deterministic SMO baseline).

Dual problem (standard hinge loss):
    maximize  D(alpha) = sum_i alpha_i - 0.5 * sum_{i,j} alpha_i alpha_j y_i y_j K_ij
    s.t.      0 <= alpha_i <= C,  sum_i y_i alpha_i = 0
with frozen RBF kernel K(x_i, x_j) = exp(-gamma * ||x_i - x_j||^2).
"""

from __future__ import annotations

import math
from typing import Any, Mapping

from .common import emit_ml_pilot_receipt

WORK_METRIC = "kernel_evaluations_and_smo_steps"

ML02_LARGER_DRAFT_SPECS: list[dict[str, Any]] = [
    {"case_id": "ML02-large-1", "n": 4096, "d": 32, "gamma": 0.1, "C": 1.0},
    {"case_id": "ML02-large-2", "n": 16384, "d": 64, "gamma": 0.05, "C": 2.0},
]


def _rbf_matrix(X: list[list[float]], gamma: float) -> list[list[float]]:
    n = len(X)
    d = len(X[0])
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            sq = sum((X[i][m] - X[j][m]) ** 2 for m in range(d))
            val = math.exp(-gamma * sq)
            K[i][j] = val
            K[j][i] = val
    return K


def _dual_and_primal_gap(
    K: list[list[float]],
    y: list[int],
    alpha: list[float],
    b: float,
    C: float,
) -> tuple[float, float, float, float]:
    n = len(y)
    f_raw = [
        sum(alpha[j] * y[j] * K[i][j] for j in range(n))
        for i in range(n)
    ]
    quad = sum(alpha[i] * y[i] * f_raw[i] for i in range(n))
    dual = sum(alpha) - 0.5 * quad
    hinge = sum(max(0.0, 1.0 - y[i] * (f_raw[i] + b)) for i in range(n))
    primal = 0.5 * quad + C * hinge
    gap = primal - dual

    # Exact KKT violation: max(I_up) - min(I_low) where score_k = y_k - f_raw[k].
    up_vals = [
        y[i] - f_raw[i]
        for i in range(n)
        if (y[i] == 1 and alpha[i] < C - 1e-12) or (y[i] == -1 and alpha[i] > 1e-12)
    ]
    lo_vals = [
        y[i] - f_raw[i]
        for i in range(n)
        if (y[i] == -1 and alpha[i] < C - 1e-12) or (y[i] == 1 and alpha[i] > 1e-12)
    ]
    kkt_viol = (max(up_vals) - min(lo_vals)) if (up_vals and lo_vals) else 0.0
    return dual, primal, gap, kkt_viol


def solve_ml02_smo(instance: Mapping[str, Any], *, tol: float = 1e-8, max_iters: int = 5000) -> dict[str, Any]:
    """Deterministic WSS1 SMO solver for RBF hinge-dual kernel SVM."""
    X = [[float(v) for v in row] for row in instance["X"]]
    y = [int(v) for v in instance["y"]]
    gamma = float(instance["gamma"])
    C = float(instance["C"])
    n = len(y)
    K = _rbf_matrix(X, gamma)

    alpha = [0.0] * n
    f_raw = [0.0] * n
    steps = 0

    for it in range(1, max_iters + 1):
        # Choose i in I_up maximizing (y_i - f_raw[i]), j in I_low minimizing (y_j - f_raw[j]).
        best_i = -1
        b_lo = -float("inf")
        best_j = -1
        b_hi = float("inf")

        for k in range(n):
            score = y[k] - f_raw[k]
            if (y[k] == 1 and alpha[k] < C - 1e-12) or (y[k] == -1 and alpha[k] > 1e-12):
                if score > b_lo:
                    b_lo = score
                    best_i = k
            if (y[k] == -1 and alpha[k] < C - 1e-12) or (y[k] == 1 and alpha[k] > 1e-12):
                if score < b_hi:
                    b_hi = score
                    best_j = k

        if best_i < 0 or best_j < 0 or b_lo - b_hi <= tol:
            break

        steps = it
        i, j = best_i, best_j
        eta = K[i][i] + K[j][j] - 2.0 * K[i][j]
        delta = (y[i] - f_raw[i]) - (y[j] - f_raw[j])
        if eta <= 1e-15:
            break
        t = delta / eta

        # Clip t so 0 <= alpha_i + y_i * t <= C and 0 <= alpha_j - y_j * t <= C.
        t_lo = -float("inf")
        t_hi = float("inf")
        if y[i] == 1:
            t_lo = max(t_lo, -alpha[i])
            t_hi = min(t_hi, C - alpha[i])
        else:
            t_lo = max(t_lo, alpha[i] - C)
            t_hi = min(t_hi, alpha[i])
        if y[j] == 1:
            t_lo = max(t_lo, alpha[j] - C)
            t_hi = min(t_hi, alpha[j])
        else:
            t_lo = max(t_lo, -alpha[j])
            t_hi = min(t_hi, C - alpha[j])

        t = max(t_lo, min(t_hi, t))
        if abs(t) < 1e-15:
            break

        old_i, old_j = alpha[i], alpha[j]
        alpha[i] = max(0.0, min(C, old_i + y[i] * t))
        alpha[j] = max(0.0, min(C, old_j - y[j] * t))
        di = (alpha[i] - old_i) * y[i]
        dj = (alpha[j] - old_j) * y[j]
        for k in range(n):
            f_raw[k] += di * K[k][i] + dj * K[k][j]

    # Compute exact optimal intercept midpoint.
    up_vals = [
        y[k] - f_raw[k]
        for k in range(n)
        if (y[k] == 1 and alpha[k] < C - 1e-12) or (y[k] == -1 and alpha[k] > 1e-12)
    ]
    lo_vals = [
        y[k] - f_raw[k]
        for k in range(n)
        if (y[k] == -1 and alpha[k] < C - 1e-12) or (y[k] == 1 and alpha[k] > 1e-12)
    ]
    b = 0.5 * (max(up_vals) + min(lo_vals)) if (up_vals and lo_vals) else 0.0
    dual, primal, gap, kkt_viol = _dual_and_primal_gap(K, y, alpha, b, C)

    return {
        "method": "deterministic_smo_wss1",
        "alpha": alpha,
        "b": b,
        "support_indices": [k for k, a in enumerate(alpha) if a > 1e-8],
        "dual_value": dual,
        "primal_value": primal,
        "duality_gap": gap,
        "kkt_violation": kkt_viol,
        "smo_steps": steps,
    }


def verify_ml02_result(
    instance: Mapping[str, Any],
    candidate: Mapping[str, Any],
    *,
    gap_tol: float = 1e-5,
    feas_tol: float = 1e-6,
) -> tuple[bool, list[str]]:
    """Independently verify box constraints, equality constraint, KKT, and duality gap."""
    errors: list[str] = []
    X = [[float(v) for v in row] for row in instance["X"]]
    y = [int(v) for v in instance["y"]]
    gamma = float(instance["gamma"])
    C = float(instance["C"])
    n = len(y)

    alpha = candidate.get("alpha")
    b = candidate.get("b")
    if not isinstance(alpha, list) or len(alpha) != n:
        return False, ["alpha length mismatch."]
    if isinstance(b, bool) or not isinstance(b, (int, float)) or not math.isfinite(float(b)):
        return False, ["b must be a finite number."]

    for i, ai in enumerate(alpha):
        av = float(ai)
        if not math.isfinite(av) or av < -feas_tol or av > C + feas_tol:
            errors.append(f"Box constraint violated: alpha[{i}]={av} outside [0, {C}].")

    eq_res = abs(sum(float(ai) * yi for ai, yi in zip(alpha, y)))
    if eq_res > feas_tol:
        errors.append(f"Equality constraint violated: |sum(y_i * alpha_i)| = {eq_res:.3e} > {feas_tol}.")

    K = _rbf_matrix(X, gamma)
    dual, primal, gap, kkt_viol = _dual_and_primal_gap(K, y, [float(a) for a in alpha], float(b), C)
    if not math.isfinite(gap) or gap < -feas_tol or gap > gap_tol:
        errors.append(f"Duality gap too large: P-D = {gap:.3e} (tol={gap_tol}).")
    if not math.isfinite(kkt_viol) or kkt_viol > gap_tol:
        errors.append(f"KKT violation too large: {kkt_viol:.3e} (tol={gap_tol}).")

    return len(errors) == 0, errors


ML02_CASES: dict[str, dict[str, Any]] = {
    "xor_rbf": {
        "X": [[1.0, 1.0], [-1.0, -1.0], [1.0, -1.0], [-1.0, 1.0]],
        "y": [1, 1, -1, -1],
        "gamma": 0.5,
        "C": 4.0,
    },
    "ring_tiny": {
        "X": [
            [0.0, 0.0], [0.2, -0.1], [-0.2, 0.2], [0.1, 0.3],
            [2.0, 0.0], [-2.0, 0.0], [0.0, 2.0], [0.0, -2.0],
        ],
        "y": [1, 1, 1, 1, -1, -1, -1, -1],
        "gamma": 0.4,
        "C": 2.0,
    },
}


def run_ml02_pilot(case_id: str) -> dict[str, Any]:
    inst = ML02_CASES[case_id]
    res = solve_ml02_smo(inst)
    ok, errs = verify_ml02_result(inst, res)
    return emit_ml_pilot_receipt(
        pilot_id="ML02",
        case_id=case_id,
        method=res["method"],
        work_metric=WORK_METRIC,
        reference_match=ok,
        errors=errs,
        payload={"instance": inst, "result": res},
        metrics={
            "dual_value": res["dual_value"],
            "primal_value": res["primal_value"],
            "duality_gap": res["duality_gap"],
            "kkt_violation": res["kkt_violation"],
            "smo_steps": res["smo_steps"],
            "support_count": len(res["support_indices"]),
        },
        larger_draft_specs=ML02_LARGER_DRAFT_SPECS,
    )
