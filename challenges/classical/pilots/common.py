# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Shared canonical hashing and structured receipt helpers for classical pilots."""

from __future__ import annotations

import hashlib
import json
from typing import Any, Mapping, Sequence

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


def emit_pilot_receipt(
    *,
    pilot_id: str,
    case_id: str,
    method: str,
    work_metric: str,
    derived_cost: int,
    reference_match: bool,
    errors: Sequence[str],
    payload: Mapping[str, Any],
    preprocessing_cost: int = 0,
    scratch_bytes: int = 0,
    extra: Mapping[str, Any] | None = None,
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
        "derived_cost": int(derived_cost),
        "preprocessing_cost": int(preprocessing_cost),
        "scratch_bytes": int(scratch_bytes),
        "reference_match": bool(reference_match),
        "errors": [str(e) for e in errors],
    }
    if extra is not None:
        body["extra"] = dict(extra)
    digest = sha256_obj({"body": body, "payload": dict(payload)})
    body["sha256"] = digest
    return body
