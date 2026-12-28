# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""ML01 draft pilot: regularised binary squared-hinge L2-SVM with exact duality check.

Primal (unpenalised intercept policy):
    P(w, b) = 0.5 * ||w||^2 + C * sum_i max(0, 1 - y_i * (w^T x_i + b))^2
Fenchel dual:
    D(alpha) = sum_i alpha_i - 0.5 * ||sum_i alpha_i y_i x_i||^2 - (1/(4C)) * sum_i alpha_i^2
    s.t. alpha_i >= 0 and sum_i alpha_i y_i = 0  (when include_intercept=True).
"""

from __future__ import annotations

import math
from typing import Any, Mapping, Sequence

from .common import emit_ml_pilot_receipt, solve_linear_system

WORK_METRIC = "primal_dual_flops_per_iteration"

ML01_LARGER_DRAFT_SPECS: list[dict[str, Any]] = [
    {"case_id": "ML01-large-1", "n": 10000, "d": 128, "C": 1.0, "feature_scaling": "zscore"},
    {"case_id": "ML01-large-2", "n": 50000, "d": 256, "C": 0.5, "feature_scaling": "l2_unit"},
]


def _scale_features(X: Sequence[Sequence[float]], mode: str) -> list[list[float]]:
    n = len(X)
    d = len(X[0])
    if mode == "none":
        return [[float(v) for v in row] for row in X]
    if mode == "zscore":
        means = [sum(X[i][j] for i in range(n)) / n for j in range(d)]
        stds = [
            math.sqrt(sum((X[i][j] - means[j]) ** 2 for i in range(n)) / n) or 1.0
            for j in range(d)
        ]
        return [[(X[i][j] - means[j]) / stds[j] for j in range(d)] for i in range(n)]
    raise ValueError(f"Unsupported feature_scaling mode: {mode!r}.")


def _primal_val(
    X: list[list[float]],
    y: list[int],
    w: list[float],
    b: float,
    C: float,
) -> float:
    reg = 0.5 * sum(v * v for v in w)
    loss = 0.0
    for xi, yi in zip(X, y):
        margin = yi * (sum(wj * xj for wj, xj in zip(w, xi)) + b)
        if margin < 1.0:
            diff = 1.0 - margin
            loss += diff * diff
    return reg + C * loss


def _dual_val(
    X: list[list[float]],
    y: list[int],
    alpha: list[float],
    C: float,
) -> float:
    d = len(X[0])
    w_dual = [0.0] * d
    for xi, yi, ai in zip(X, y, alpha):
        coeff = ai * yi
        for j in range(d):
            w_dual[j] += coeff * xi[j]
    return sum(alpha) - 0.5 * sum(v * v for v in w_dual) - (1.0 / (4.0 * C)) * sum(a * a for a in alpha)


def solve_ml01_linear_svm(instance: Mapping[str, Any]) -> dict[str, Any]:
    """Damped semismooth Newton solver for exact squared-hinge L2-SVM."""
    X = _scale_features(instance["X"], str(instance.get("feature_scaling", "none")))
    y = [int(v) for v in instance["y"]]
    C = float(instance["C"])
    include_intercept = bool(instance.get("include_intercept", True))
    n = len(X)
    d = len(X[0])
    dim = d + (1 if include_intercept else 0)

    w = [0.0] * d
    b = 0.0
    iters = 0
    for it in range(1, 51):
        iters = it
        grad = [w[j] for j in range(d)] + ([0.0] if include_intercept else [])
        hess = [[1.0 if i == j and i < d else 0.0 for j in range(dim)] for i in range(dim)]
        if include_intercept:
            hess[d][d] = 1e-12  # tiny stabilizer only if all points inactive

        active_count = 0
        for xi, yi in zip(X, y):
            pred = sum(w[j] * xi[j] for j in range(d)) + (b if include_intercept else 0.0)
            margin = yi * pred
            if margin < 1.0:
                active_count += 1
                viol = 1.0 - margin
                coeff = -2.0 * C * yi * viol
                for j in range(d):
                    grad[j] += coeff * xi[j]
                if include_intercept:
                    grad[d] += coeff
                h_coeff = 2.0 * C
                for j in range(d):
                    for k in range(d):
                        hess[j][k] += h_coeff * xi[j] * xi[k]
                if include_intercept:
                    for j in range(d):
                        hess[j][d] += h_coeff * xi[j]
                        hess[d][j] += h_coeff * xi[j]
                    hess[d][d] += h_coeff

        grad_norm = math.sqrt(sum(g * g for g in grad))
        if grad_norm < 1e-11:
            break
        step = solve_linear_system(hess, [-g for g in grad])
        # Backtracking Armijo line search.
        cur_p = _primal_val(X, y, w, b if include_intercept else 0.0, C)
        dir_deriv = sum(g * s for g, s in zip(grad, step))
        t = 1.0
        while t > 1e-10:
            nw = [w[j] + t * step[j] for j in range(d)]
            nb = (b + t * step[d]) if include_intercept else 0.0
            if _primal_val(X, y, nw, nb, C) <= cur_p + 1e-4 * t * dir_deriv:
                w, b = nw, nb
                break
            t *= 0.5
        else:
            break

    eff_b = b if include_intercept else 0.0
    alpha = [
        2.0 * C * max(0.0, 1.0 - yi * (sum(w[j] * xi[j] for j in range(d)) + eff_b))
        for xi, yi in zip(X, y)
    ]
    p_val = _primal_val(X, y, w, eff_b, C)
    d_val = _dual_val(X, y, alpha, C)
    return {
        "method": "semismooth_newton_squared_hinge",
        "w": w,
        "b": eff_b,
        "alpha": alpha,
        "include_intercept": include_intercept,
        "primal_value": p_val,
        "dual_value": d_val,
        "duality_gap": p_val - d_val,
        "iterations": iters,
    }


def verify_ml01_result(
    instance: Mapping[str, Any],
    candidate: Mapping[str, Any],
    *,
    gap_tol: float = 1e-6,
    feas_tol: float = 1e-6,
) -> tuple[bool, list[str]]:
    """Independently verify primal-dual feasibility, intercept policy, and duality gap."""
    errors: list[str] = []
    X = _scale_features(instance["X"], str(instance.get("feature_scaling", "none")))
    y = [int(v) for v in instance["y"]]
    C = float(instance["C"])
    expected_intercept = bool(instance.get("include_intercept", True))
    n, d = len(X), len(X[0])

    if bool(candidate.get("include_intercept")) != expected_intercept:
        errors.append(
            f"Intercept policy mismatch: got {candidate.get('include_intercept')}, expected {expected_intercept}."
        )
    w = candidate.get("w")
    alpha = candidate.get("alpha")
    b = candidate.get("b", 0.0)
    if not isinstance(w, list) or len(w) != d:
        return False, errors + ["w length mismatch."]
    if not isinstance(alpha, list) or len(alpha) != n:
        return False, errors + ["alpha length mismatch."]
    if not expected_intercept and abs(float(b)) > feas_tol:
        errors.append(f"Intercept b={b} must be 0.0 when include_intercept=False.")

    # Dual feasibility: alpha_i >= 0 and (if unpenalised intercept) sum_i alpha_i y_i == 0.
    for i, ai in enumerate(alpha):
        if not math.isfinite(float(ai)) or float(ai) < -feas_tol:
            errors.append(f"Negative or non-finite dual variable alpha[{i}]={ai}.")
    if expected_intercept:
        eq_res = abs(sum(float(ai) * yi for ai, yi in zip(alpha, y)))
        if eq_res > feas_tol:
            errors.append(f"Dual equality violated: |sum(y_i * alpha_i)| = {eq_res:.3e} > {feas_tol}.")

    p_val = _primal_val(X, y, [float(v) for v in w], float(b), C)
    d_val = _dual_val(X, y, [float(v) for v in alpha], C)
    gap = p_val - d_val
    if not math.isfinite(gap) or gap < -feas_tol or gap > gap_tol:
        errors.append(f"Duality gap out of bounds: P-D = {gap:.3e} (tol={gap_tol}).")

    return len(errors) == 0, errors


ML01_CASES: dict[str, dict[str, Any]] = {
    "separable": {
        "X": [[2.0, 2.0], [3.0, 1.0], [2.5, 2.5], [-2.0, -1.0], [-1.5, -2.5], [-3.0, -2.0]],
        "y": [1, 1, 1, -1, -1, -1],
        "C": 2.0,
        "include_intercept": True,
        "feature_scaling": "none",
    },
    "non_separable": {
        "X": [
            [1.0, 1.0], [2.0, 1.5], [0.2, 0.3], [-0.5, 0.2],
            [-1.0, -1.0], [-2.0, -1.5], [0.4, -0.2], [-0.2, -0.4],
        ],
        "y": [1, 1, -1, 1, -1, -1, -1, 1],
        "C": 1.0,
        "include_intercept": True,
        "feature_scaling": "none",
    },
    "scaled_features": {
        "X": [
            [1000.0, 0.01], [1200.0, 0.02], [950.0, 0.015],
            [-1000.0, -0.01], [-1150.0, -0.018], [-900.0, -0.012],
        ],
        "y": [1, 1, 1, -1, -1, -1],
        "C": 1.5,
        "include_intercept": True,
        "feature_scaling": "zscore",
    },
}


def run_ml01_pilot(case_id: str) -> dict[str, Any]:
    inst = ML01_CASES[case_id]
    res = solve_ml01_linear_svm(inst)
    ok, errs = verify_ml01_result(inst, res)
    return emit_ml_pilot_receipt(
        pilot_id="ML01",
        case_id=case_id,
        method=res["method"],
        work_metric=WORK_METRIC,
        reference_match=ok,
        errors=errs,
        payload={"instance": inst, "result": res},
        metrics={
            "primal_value": res["primal_value"],
            "dual_value": res["dual_value"],
            "duality_gap": res["duality_gap"],
            "iterations": res["iterations"],
        },
        larger_draft_specs=ML01_LARGER_DRAFT_SPECS,
    )
