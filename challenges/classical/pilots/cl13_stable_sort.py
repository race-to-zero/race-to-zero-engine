# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""CL-13 draft pilot: exact stable integer sorting under a scratch-space cap.

Work metric: bytes moved under a fixed memory model (`RECORD_BYTES = 16`).
Strictly preserves original `(key, row_id)` multiset AND relative order of ties!
"""

from __future__ import annotations

from typing import Any, Mapping, Sequence

from .common import emit_pilot_receipt

RECORD_BYTES = 16  # 8-byte key + 8-byte row_id
MAX_RECORDS = 4096
WORK_METRIC = "bytes_moved_fixed_memory_model"


def _validate_records(records: Sequence[Sequence[int]]) -> list[tuple[int, int]]:
    if not isinstance(records, (list, tuple)) or len(records) > MAX_RECORDS:
        raise ValueError(f"records must have length <= {MAX_RECORDS}.")
    seen_ids: set[int] = set()
    out: list[tuple[int, int]] = []
    for idx, rec in enumerate(records):
        if len(rec) != 2:
            raise ValueError(f"record[{idx}] must be (key, row_id).")
        k, rid = rec
        if isinstance(k, bool) or not isinstance(k, int) or isinstance(rid, bool) or not isinstance(rid, int):
            raise ValueError(f"record[{idx}] key/row_id must be integers.")
        if rid in seen_ids:
            raise ValueError(f"Duplicate row_id {rid}.")
        seen_ids.add(rid)
        out.append((k, rid))
    return out


def sort_cl13_merge_stable(
    records: Sequence[Sequence[int]],
    *,
    max_scratch_bytes: int | None = None,
) -> dict[str, Any]:
    """Stable top-down merge sort counting exact record bytes moved."""
    items = _validate_records(records)
    n = len(items)
    scratch_bytes = n * RECORD_BYTES
    cap = max_scratch_bytes if max_scratch_bytes is not None else max(RECORD_BYTES, n * RECORD_BYTES + 1024)
    buf = list(items)
    work = list(items)
    bytes_moved = 0

    def _merge_sort(lo: int, hi: int) -> None:
        nonlocal bytes_moved
        if hi - lo <= 1:
            return
        mid = (lo + hi) // 2
        _merge_sort(lo, mid)
        _merge_sort(mid, hi)
        i, j, k = lo, mid, lo
        while i < mid and j < hi:
            # `<=` guarantees stability on equal keys!
            if buf[i][0] <= buf[j][0]:
                work[k] = buf[i]
                i += 1
            else:
                work[k] = buf[j]
                j += 1
            k += 1
            bytes_moved += RECORD_BYTES
        while i < mid:
            work[k] = buf[i]
            i += 1
            k += 1
            bytes_moved += RECORD_BYTES
        while j < hi:
            work[k] = buf[j]
            j += 1
            k += 1
            bytes_moved += RECORD_BYTES
        for idx in range(lo, hi):
            buf[idx] = work[idx]
            bytes_moved += RECORD_BYTES

    _merge_sort(0, n)
    return {
        "method": "stable_merge_sort",
        "sorted_records": [list(r) for r in buf],
        "derived_cost": bytes_moved,
        "scratch_bytes": scratch_bytes,
        "max_scratch_bytes": cap,
    }


def sort_cl13_radix_stable(
    records: Sequence[Sequence[int]],
    *,
    max_scratch_bytes: int | None = None,
) -> dict[str, Any]:
    """Stable LSD radix (base-256 counting) sort for nonnegative bounded integer keys."""
    items = _validate_records(records)
    n = len(items)
    if any(k < 0 for k, _ in items):
        raise ValueError("radix sort requires non-negative keys.")
    max_key = max((k for k, _ in items), default=0)
    radix = 256
    scratch_bytes = n * RECORD_BYTES + radix * 8
    cap = max_scratch_bytes if max_scratch_bytes is not None else max(RECORD_BYTES, scratch_bytes + 1024)
    if n <= 1:
        return {
            "method": "stable_radix_sort",
            "sorted_records": [list(r) for r in items],
            "derived_cost": 0,
            "scratch_bytes": scratch_bytes,
            "max_scratch_bytes": cap,
        }

    src = list(items)
    dst = [(0, 0)] * n
    bytes_moved = 0
    shift = 0
    while (max_key >> shift) > 0:
        counts = [0] * radix
        for k, _ in src:
            counts[(k >> shift) & 0xFF] += 1
        # Prefix sums (counting-array reads/writes counted as 8B each).
        total = 0
        for b in range(radix):
            c = counts[b]
            counts[b] = total
            total += c
            bytes_moved += 8
        for rec in src:
            digit = (rec[0] >> shift) & 0xFF
            pos = counts[digit]
            dst[pos] = rec
            counts[digit] = pos + 1
            bytes_moved += RECORD_BYTES
        src, dst = dst, src
        shift += 8

    return {
        "method": "stable_radix_sort",
        "sorted_records": [list(r) for r in src],
        "derived_cost": bytes_moved,
        "scratch_bytes": scratch_bytes,
        "max_scratch_bytes": cap,
    }


def verify_cl13_result(
    records: Sequence[Sequence[int]],
    candidate: Mapping[str, Any],
    *,
    max_scratch_bytes: int | None = None,
) -> tuple[bool, list[str]]:
    """Verify exact permutation, non-decreasing keys, strict stability, and scratch cap."""
    errors: list[str] = []
    orig = _validate_records(records)
    orig_pos = {rid: idx for idx, (_, rid) in enumerate(orig)}
    orig_key = {rid: k for k, rid in orig}

    scratch = candidate.get("scratch_bytes")
    cap = max_scratch_bytes if max_scratch_bytes is not None else candidate.get("max_scratch_bytes")
    if isinstance(scratch, bool) or not isinstance(scratch, int) or scratch < 0:
        errors.append("scratch_bytes must be a non-negative integer.")
    elif cap is not None and scratch > cap:
        errors.append(f"Scratch-space cap violated: {scratch} > {cap} bytes.")

    out_raw = candidate.get("sorted_records")
    if not isinstance(out_raw, (list, tuple)) or len(out_raw) != len(orig):
        return False, errors + ["sorted_records length mismatch."]

    seen: set[int] = set()
    parsed: list[tuple[int, int]] = []
    for idx, rec in enumerate(out_raw):
        if len(rec) != 2:
            errors.append(f"sorted_records[{idx}] malformed.")
            continue
        k, rid = rec
        if isinstance(k, bool) or not isinstance(k, int) or isinstance(rid, bool) or not isinstance(rid, int):
            errors.append(f"sorted_records[{idx}] key/row_id must be integers.")
            continue
        if rid not in orig_key:
            errors.append(f"Unknown or corrupted row_id {rid}.")
            continue
        if rid in seen:
            errors.append(f"Duplicate row_id {rid} in output.")
            continue
        if orig_key[rid] != k:
            errors.append(f"Key mutated for row_id {rid}: got {k}, expected {orig_key[rid]}.")
            continue
        seen.add(rid)
        parsed.append((k, rid))

    if len(seen) != len(orig):
        errors.append("Missing row_id(s) in output permutation.")

    for i in range(len(parsed) - 1):
        k1, r1 = parsed[i]
        k2, r2 = parsed[i + 1]
        if k1 > k2:
            errors.append(f"Unsorted output at index {i}: key {k1} > {k2}.")
        elif k1 == k2 and orig_pos[r1] > orig_pos[r2]:
            errors.append(
                f"Stability violated at index {i}: key={k1} reordered row_id {r1} before {r2}."
            )

    return len(errors) == 0, errors


def _make_cases() -> dict[str, dict[str, Any]]:
    return {
        "all_equal_keys": {
            "records": [[7, i] for i in range(24)],
            "max_scratch_bytes": 24 * RECORD_BYTES + 4096,
        },
        "mixed_duplicates": {
            "records": [
                [5, 0], [2, 1], [5, 2], [1, 3], [2, 4], [5, 5],
                [0, 6], [2, 7], [9, 8], [1, 9], [5, 10], [0, 11],
            ],
            "max_scratch_bytes": 12 * RECORD_BYTES + 4096,
        },
        "already_sorted": {
            "records": [[i * 3, i] for i in range(32)],
            "max_scratch_bytes": 32 * RECORD_BYTES + 4096,
        },
        "reverse_sorted": {
            "records": [[(31 - i) * 3, i] for i in range(32)],
            "max_scratch_bytes": 32 * RECORD_BYTES + 4096,
        },
    }


CL13_CASES = _make_cases()


def run_cl13_pilot(case_id: str, *, method: str = "merge") -> dict[str, Any]:
    case = CL13_CASES[case_id]
    recs = case["records"]
    cap = case["max_scratch_bytes"]
    if method == "merge":
        res = sort_cl13_merge_stable(recs, max_scratch_bytes=cap)
    elif method == "radix":
        res = sort_cl13_radix_stable(recs, max_scratch_bytes=cap)
    else:
        raise ValueError(f"Unknown CL-13 method: {method!r}.")
    ok, errs = verify_cl13_result(recs, res, max_scratch_bytes=cap)
    return emit_pilot_receipt(
        pilot_id="CL-13",
        case_id=case_id,
        method=res["method"],
        work_metric=WORK_METRIC,
        derived_cost=res["derived_cost"],
        scratch_bytes=res["scratch_bytes"],
        reference_match=ok,
        errors=errs,
        payload={"records": recs, "result": res},
    )
