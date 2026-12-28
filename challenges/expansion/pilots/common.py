# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Shared canonical hashing, receipt, matrix, and finite-difference helpers."""

from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Callable, Mapping, Sequence

PILOT_STATUS = "draft_pilot"


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


def sha256_obj(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def emit_ml_pilot_receipt(
    *,
    pilot_id: str,
    case_id: str,
    method: str,
    work_metric: str,
    reference_match: bool,
    errors: Sequence[str],
    payload: Mapping[str, Any],
    metrics: Mapping[str, Any],
    larger_draft_specs: Sequence[Mapping[str, Any]] = (),
) -> dict[str, Any]:
    """Emit a deterministic, strictly `draft_pilot` JSON evidence receipt."""
    body: dict[str, Any] = {
        "pilot_id": pilot_id,
        "status": PILOT_STATUS,
        "official_race_id": None,
        "spec_version": 1,
        "case_id": case_id,
        "method": method,
        "work_metric": work_metric,
        "reference_match": bool(reference_match),
        "errors": [str(e) for e in errors],
        "metrics": dict(metrics),
        "larger_draft_specs": [dict(s) for s in larger_draft_specs],
    }
    body["sha256"] = sha256_obj({"body": body, "payload": dict(payload)})
    return body


def solve_linear_system(A: list[list[float]], b: list[float]) -> list[float]:
    """Gaussian elimination with partial pivoting for small float64 systems."""
    n = len(b)
    mat = [list(row) + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(mat[r][col]))
        if abs(mat[pivot][col]) < 1e-14:
            mat[col][col] += 1e-12
        else:
            mat[col], mat[pivot] = mat[pivot], mat[col]
        piv = mat[col][col]
        for j in range(col, n + 1):
            mat[col][j] /= piv
        for r in range(n):
            if r == col:
                continue
            factor = mat[r][col]
            if factor == 0.0:
                continue
            for j in range(col, n + 1):
                mat[r][j] -= factor * mat[col][j]
    return [mat[i][n] for i in range(n)]


def max_rel_err_matrix_fd(
    loss_fn: Callable[[], float],
    mat: list[list[float]],
    analytic_grad: list[list[float]],
    *,
    eps: float = 1e-6,
) -> float:
    """Compute max relative error vs central finite differences for a 2D parameter."""
    worst = 0.0
    for i in range(len(mat)):
        for j in range(len(mat[0])):
            orig = mat[i][j]
            mat[i][j] = orig + eps
            lp = loss_fn()
            mat[i][j] = orig - eps
            lm = loss_fn()
            mat[i][j] = orig
            fd = (lp - lm) / (2.0 * eps)
            g = analytic_grad[i][j]
            denom = max(1.0, abs(g), abs(fd))
            rel = abs(g - fd) / denom
            if not math.isfinite(rel):
                return float("inf")
            if rel > worst:
                worst = rel
    return worst


def max_rel_err_vector_fd(
    loss_fn: Callable[[], float],
    vec: list[float],
    analytic_grad: list[float],
    *,
    eps: float = 1e-6,
) -> float:
    """Compute max relative error vs central finite differences for a 1D parameter."""
    worst = 0.0
    for i in range(len(vec)):
        orig = vec[i]
        vec[i] = orig + eps
        lp = loss_fn()
        vec[i] = orig - eps
        lm = loss_fn()
        vec[i] = orig
        fd = (lp - lm) / (2.0 * eps)
        g = analytic_grad[i]
        denom = max(1.0, abs(g), abs(fd))
        rel = abs(g - fd) / denom
        if not math.isfinite(rel):
            return float("inf")
        if rel > worst:
            worst = rel
    return worst
