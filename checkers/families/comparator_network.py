# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Reusable Checker Family 2: Comparator Networks (`ComparatorNetworkChecker`).

Covers `O02` (top-k), `O01` (median filter), `O03` (merge two sorted runs),
`O04`, `O05`, `O06`, and `CL13` (stable integer sorting).
Matches `RaceToZero.Families.ComparatorNetwork` and `RaceToZero.O02TopK`
semantics byte-for-byte, including stable `(key, orig_idx)` tie-breaking
and compositional `TopKCert` verification.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Sequence

from .base import CheckerResult, CheckerValidationError, require_strict_int


@dataclass(frozen=True)
class ComparatorCase:
    race_id: str
    case_id: str
    width: int
    top_k: int
    max_comparators: int
    mode: str = "topk"  # "topk" | "merge" | "median" | "sort"
    left_len: int | None = None
    right_len: int | None = None
    cost_unit: str = "Compare-exchanges"
    lean_module: str = "RaceToZero.Families.ComparatorNetwork"
    lean_theorem: str = "RaceToZero.Families.ComparatorNetwork.checkTopKCert_sound"


def validate_wire_list(raw_wires: Any, width: int, max_comparators: int) -> list[tuple[int, int]]:
    if not isinstance(raw_wires, list):
        raise CheckerValidationError("Comparator network must be a list of [i, j] pairs.")
    if len(raw_wires) > max_comparators:
        raise CheckerValidationError(
            f"Comparator count {len(raw_wires)} exceeds cap {max_comparators}."
        )
    out: list[tuple[int, int]] = []
    for idx, item in enumerate(raw_wires):
        if not isinstance(item, (list, tuple)) or len(item) != 2:
            raise CheckerValidationError(f"Wire {idx} must be a 2-element pair [i, j].")
        i = require_strict_int(item[0], f"wires[{idx}][0]", min_value=0, max_value=width - 1)
        j = require_strict_int(item[1], f"wires[{idx}][1]", min_value=0, max_value=width - 1)
        if not (i < j):
            raise CheckerValidationError(f"Wire {idx} ({i}, {j}) must satisfy 0 <= i < j < {width}.")
        out.append((i, j))
    return out


def apply_network_bool(net: Sequence[tuple[int, int]], bs: Sequence[int]) -> list[int]:
    arr = list(bs)
    for i, j in net:
        if arr[i] == 0 and arr[j] == 1:
            arr[i], arr[j] = 1, 0
    return arr


def apply_network_tagged_desc(
    net: Sequence[tuple[int, int]],
    items: Sequence[tuple[int, int]],
) -> list[tuple[int, int]]:
    """Stable descending comparator network on `(key, orig_idx)` pairs.
    Larger `key` wins; equal keys keep smaller `orig_idx` first.
    """
    arr = list(items)
    for i, j in net:
        ki, oi = arr[i]
        kj, oj = arr[j]
        if (kj > ki) or (kj == ki and oj < oi):
            arr[i], arr[j] = arr[j], arr[i]
    return arr


def _extract_pass(pos: int, width: int) -> list[tuple[int, int]]:
    return [(pos, pos + 1 + d) for d in range(max(0, width - pos - 1))]


def extract_max_net(width: int, k: int) -> list[tuple[int, int]]:
    wires: list[tuple[int, int]] = []
    for pos in range(min(k, width)):
        wires.extend(_extract_pass(pos, width))
    return wires


def _remap_net(wire_map: Sequence[int], net: Sequence[tuple[int, int]]) -> list[tuple[int, int]]:
    return [(wire_map[u], wire_map[v]) for (u, v) in net]


def check_topk_01_exhaustive(width: int, k: int, net: Sequence[tuple[int, int]]) -> bool:
    for mask in range(1 << width):
        bs = [(mask >> i) & 1 for i in range(width)]
        out = apply_network_bool(net, bs)
        ones = min(sum(bs), k)
        if out[:k] != [1] * ones + [0] * (k - ones):
            return False
    return True


def check_merge_topk_01(k1: int, k2: int, k: int, net: Sequence[tuple[int, int]]) -> bool:
    for c1 in range(k1 + 1):
        for c2 in range(k2 + 1):
            inp = [1] * c1 + [0] * (k1 - c1) + [1] * c2 + [0] * (k2 - c2)
            out = apply_network_bool(net, inp)
            ones = min(c1 + c2, k)
            if out[:k] != [1] * ones + [0] * (k - ones):
                return False
    return True


def check_median_01_exhaustive(width: int, net: Sequence[tuple[int, int]]) -> bool:
    mid = width // 2
    for mask in range(1 << width):
        bs = [(mask >> i) & 1 for i in range(width)]
        out = apply_network_bool(net, bs)
        expected_mid = 1 if sum(bs) > mid else 0
        if out[mid] != expected_mid:
            return False
    return True


def _merge_sorted(a: Sequence[int], b: Sequence[int]) -> list[int]:
    out: list[int] = []
    i = j = 0
    while i < len(a) and j < len(b):
        if a[i] < b[j]:
            out.append(a[i])
            i += 1
        else:
            out.append(b[j])
            j += 1
    out.extend(a[i:])
    out.extend(b[j:])
    return out


def build_partition_input(
    lw_surv: Sequence[int], rw_surv: Sequence[int], c1: int, c2: int
) -> list[int]:
    out: list[int] = []
    i = j = 0
    r1, r2 = c1, c2
    while i < len(lw_surv) and j < len(rw_surv):
        if lw_surv[i] < rw_surv[j]:
            out.append(1 if r1 > 0 else 0)
            r1 = max(0, r1 - 1)
            i += 1
        else:
            out.append(1 if r2 > 0 else 0)
            r2 = max(0, r2 - 1)
            j += 1
    while i < len(lw_surv):
        out.append(1 if r1 > 0 else 0)
        r1 = max(0, r1 - 1)
        i += 1
    while j < len(rw_surv):
        out.append(1 if r2 > 0 else 0)
        r2 = max(0, r2 - 1)
        j += 1
    return out


def check_partition_merge_topk_01(
    lw_surv: Sequence[int],
    rw_surv: Sequence[int],
    k: int,
    net: Sequence[tuple[int, int]],
) -> bool:
    k1, k2 = len(lw_surv), len(rw_surv)
    for c1 in range(k1 + 1):
        for c2 in range(k2 + 1):
            inp = build_partition_input(lw_surv, rw_surv, c1, c2)
            out = apply_network_bool(net, inp)
            ones = min(c1 + c2, k)
            if out[:k] != [1] * ones + [0] * (k - ones):
                return False
    return True


def verify_and_flatten_topk_cert(cert: Any, max_leaf_width: int = 8) -> tuple[int, int, list[tuple[int, int]]]:
    """Verify a compositional `TopKCert` dict and return `(width, out_k, flattened_wires)`."""
    if not isinstance(cert, dict) or "kind" not in cert:
        raise CheckerValidationError("Certificate must be a JSON object with a 'kind' field.")
    kind = cert["kind"]
    if kind == "leaf":
        w = require_strict_int(cert.get("width"), "cert.width", min_value=1, max_value=max_leaf_width)
        k = require_strict_int(cert.get("k"), "cert.k", min_value=1, max_value=w)
        wires = validate_wire_list(cert.get("wires"), w, w * w)
        if not check_topk_01_exhaustive(w, k, wires):
            raise CheckerValidationError(f"Leaf certificate ({w}, {k}) failed 0-1 Top-K check.")
        return w, k, wires
    if kind == "extract_max":
        w = require_strict_int(cert.get("width"), "cert.width", min_value=1, max_value=256)
        k = require_strict_int(cert.get("k"), "cert.k", min_value=1, max_value=w)
        return w, k, extract_max_net(w, k)
    if kind == "split_merge":
        n1, k1, left_net = verify_and_flatten_topk_cert(cert.get("left"), max_leaf_width=max_leaf_width)
        n2, k2, right_net = verify_and_flatten_topk_cert(cert.get("right"), max_leaf_width=max_leaf_width)
        k = require_strict_int(cert.get("k"), "cert.k", min_value=1, max_value=n1 + n2)
        if k1 != min(k, n1) or k2 != min(k, n2):
            raise CheckerValidationError(
                f"split_merge child out_k mismatch: got ({k1}, {k2}), expected ({min(k, n1)}, {min(k, n2)})."
            )
        merge_wires = validate_wire_list(cert.get("merge_wires"), k1 + k2, (k1 + k2) * (k1 + k2))
        out_k = min(k, n1 + n2)
        if not check_merge_topk_01(k1, k2, out_k, merge_wires):
            raise CheckerValidationError(
                f"split_merge gadget ({k1}, {k2}) -> {out_k} failed 0-1 sorted-pair merge check."
            )
        left_map = list(range(n1))
        right_map = list(range(n1, n1 + n2))
        surv_map = list(range(k1)) + list(range(n1, n1 + k2))
        flat = (
            _remap_net(left_map, left_net)
            + _remap_net(right_map, right_net)
            + _remap_net(surv_map, merge_wires)
        )
        return n1 + n2, out_k, flat
    if kind == "partition_merge":
        n1, k1, left_net = verify_and_flatten_topk_cert(cert.get("left"), max_leaf_width=max_leaf_width)
        n2, k2, right_net = verify_and_flatten_topk_cert(cert.get("right"), max_leaf_width=max_leaf_width)
        n = n1 + n2
        k = require_strict_int(cert.get("k"), "cert.k", min_value=1, max_value=n)
        if k1 != min(k, n1) or k2 != min(k, n2):
            raise CheckerValidationError(
                f"partition_merge child out_k mismatch: got ({k1}, {k2}), expected ({min(k, n1)}, {min(k, n2)})."
            )
        raw_lw = cert.get("left_wires")
        raw_rw = cert.get("right_wires")
        if not isinstance(raw_lw, list) or not isinstance(raw_rw, list):
            raise CheckerValidationError("partition_merge requires integer lists left_wires and right_wires.")
        lw = [require_strict_int(x, f"left_wires[{i}]", min_value=0, max_value=n - 1) for i, x in enumerate(raw_lw)]
        rw = [require_strict_int(x, f"right_wires[{i}]", min_value=0, max_value=n - 1) for i, x in enumerate(raw_rw)]
        if len(lw) != n1 or len(rw) != n2:
            raise CheckerValidationError(
                f"partition_merge wire-list lengths ({len(lw)}, {len(rw)}) != child widths ({n1}, {n2})."
            )
        if any(lw[i] >= lw[i + 1] for i in range(len(lw) - 1)) or any(rw[i] >= rw[i + 1] for i in range(len(rw) - 1)):
            raise CheckerValidationError("partition_merge left_wires and right_wires must be strictly increasing.")
        if _merge_sorted(lw, rw) != list(range(n)):
            raise CheckerValidationError(f"partition_merge left_wires and right_wires must partition 0..{n - 1}.")
        lw_surv = lw[:k1]
        rw_surv = rw[:k2]
        surv_map = _merge_sorted(lw_surv, rw_surv)
        out_k = min(k, n)
        if surv_map[:out_k] != list(range(out_k)):
            raise CheckerValidationError("partition_merge survivor prefix does not cover 0..out_k-1.")
        merge_wires = validate_wire_list(cert.get("merge_wires"), k1 + k2, (k1 + k2) * (k1 + k2))
        if not check_partition_merge_topk_01(lw_surv, rw_surv, out_k, merge_wires):
            raise CheckerValidationError(
                f"partition_merge gadget ({k1}, {k2}) -> {out_k} failed 0-1 interleaved merge check."
            )
        flat = (
            _remap_net(lw, left_net)
            + _remap_net(rw, right_net)
            + _remap_net(surv_map, merge_wires)
        )
        return n, out_k, flat
    raise CheckerValidationError(f"Unknown TopKCert kind: {kind!r}.")


class ComparatorNetworkChecker:
    """Reusable checker for comparator networks (`O02`, `O01`, `O03`, `CL13`, etc.)."""

    FAMILY_NAME = "ComparatorNetworkChecker"
    SUPPORTED_RACES: frozenset[str] = frozenset({"O02", "O01", "O03", "O04", "O05", "O06", "CL13"})

    def verify_case(
        self,
        case: ComparatorCase,
        plan: Any,
        *,
        claimed_cost: int | None = None,
    ) -> CheckerResult:
        try:
            if not isinstance(plan, dict):
                raise CheckerValidationError("Comparator plan must be a JSON object.")
            wires = validate_wire_list(plan.get("wires"), case.width, case.max_comparators)
            if claimed_cost is not None:
                require_strict_int(claimed_cost, "claimed_cost", min_value=0)

            if case.mode == "topk":
                cert = plan.get("certificate")
                if cert is not None:
                    cw, ck, flat = verify_and_flatten_topk_cert(cert)
                    if cw != case.width or ck != min(case.top_k, case.width):
                        raise CheckerValidationError(
                            f"Certificate shape ({cw}, {ck}) != expected ({case.width}, {min(case.top_k, case.width)})."
                        )
                    if flat != wires:
                        raise CheckerValidationError("Flattened certificate wires do not match submitted 'wires'.")
                else:
                    if case.width > 12:
                        raise CheckerValidationError(
                            f"Top-k network of width {case.width} requires a compositional 'certificate' for sound 0-1 proof."
                        )
                    if not check_topk_01_exhaustive(case.width, case.top_k, wires):
                        raise CheckerValidationError("Network failed exhaustive 0-1 Top-K verification.")

                # Additional concrete duplicate-key tie-breaking sanity check (all keys equal)
                dup_in = [(7, i) for i in range(case.width)]
                dup_out = apply_network_tagged_desc(wires, dup_in)
                if dup_out[: case.top_k] != [(7, i) for i in range(case.top_k)]:
                    raise CheckerValidationError("Duplicate-key original-index tie-breaking check failed.")

            elif case.mode == "merge":
                if case.left_len is None or case.right_len is None:
                    raise CheckerValidationError("Merge case requires left_len and right_len.")
                if case.left_len + case.right_len != case.width:
                    raise CheckerValidationError("left_len + right_len must equal width.")
                if not check_merge_topk_01(case.left_len, case.right_len, case.width, wires):
                    raise CheckerValidationError("Merge network failed 0-1 sorted-pair merge check.")

            elif case.mode == "median":
                if case.width > 13:
                    raise CheckerValidationError(
                        f"Exhaustive median 0-1 check bounded to width <= 13 (got {case.width})."
                    )
                if not check_median_01_exhaustive(case.width, wires):
                    raise CheckerValidationError("Median network failed exhaustive 0-1 median check.")

            elif case.mode == "sort":
                if case.width > 12:
                    raise CheckerValidationError(
                        f"Exhaustive sort 0-1 check bounded to width <= 12 (got {case.width})."
                    )
                if not check_topk_01_exhaustive(case.width, case.width, wires):
                    raise CheckerValidationError("Sorting network failed exhaustive 0-1 sort check.")
            else:
                raise CheckerValidationError(f"Unsupported comparator checker mode: {case.mode!r}.")

        except CheckerValidationError as exc:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=None,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=str(exc),
            )

        cost = len(wires)
        if claimed_cost is not None and claimed_cost != cost:
            return CheckerResult(
                family=self.FAMILY_NAME,
                race_id=case.race_id,
                case_id=case.case_id,
                valid=False,
                cost=cost,
                cost_unit=case.cost_unit,
                lean_module=case.lean_module,
                lean_theorem=case.lean_theorem,
                error=f"Claimed cost {claimed_cost} does not match exact compare-exchange count {cost}.",
            )

        return CheckerResult(
            family=self.FAMILY_NAME,
            race_id=case.race_id,
            case_id=case.case_id,
            valid=True,
            cost=cost,
            cost_unit=case.cost_unit,
            lean_module=case.lean_module,
            lean_theorem=case.lean_theorem,
            details={"compare_exchanges": cost, "width": case.width, "top_k": case.top_k, "mode": case.mode},
        )
