# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Declarative Wave C lower-bound certificate parser, validator, and credit attribution.

Pure Python stdlib only. Zero contributor Lean code execution!

Schema: ``rtz-lower-bound-cert-v1``.
Supported certificate kinds:
- ``bilinear_minor``   — matches ``RaceToZero.Families.BilinearLowerBound.checkBilinearMinorCert``
- ``pebbling_cut``     — matches ``RaceToZero.Families.PebblingLowerBound.checkPebblingCutCert``
- ``comm_cut``         — matches ``RaceToZero.Families.CommCutLowerBound.checkCommCutCert``
- ``arithmetic_rank``  — wraps existing ``RaceToZero.Families.ArithmeticLowerBound`` certificates
- ``restricted_dp``    — wraps existing ``RaceToZero.O02RestrictedBound`` Bellman DP bounds
                         (ALWAYS classified ``restricted_representation`` — NEVER closes a race!)

Hard invariants:
1. Strict scope gating: ONLY ``scope == "full_contract"`` certificates may trigger
   ``PROVEN_OPTIMAL`` race closure. ``restricted_representation`` and
   ``general_mathematical`` NEVER auto-close an executable race contract.
2. Strict anti-farming: rejects duplicate certificate SHA-256 hashes, non-strict
   bound improvements (``new_lb <= incumbent_lb``), trivial zero/negative bounds,
   out-of-range dimensions, duplicate JSON keys, NaN/Infinity, bool-as-int,
   float-as-int, unknown/extra fields, oversized payloads, and excessive depth.
3. Zero contributor code execution: only bounded declarative JSON numbers, strings,
   booleans, lists, and objects are accepted; any Lean/shell/code payload is rejected.
4. Separate 4-role credit attribution: ``algorithm_discoverer``,
   ``lower_bound_prover``, ``optimality_closer``, and ``independent_reproducer``
   (strictly zero self-reproduction credit, zero duplicate reproducer credit,
   zero shipped-reference credit).
"""

from __future__ import annotations

import hashlib
import json
import math
from typing import Any, Mapping, Sequence

CERT_SCHEMA_VERSION = "rtz-lower-bound-cert-v1"

ALLOWED_CERT_KINDS: frozenset[str] = frozenset(
    {
        "bilinear_minor",
        "pebbling_cut",
        "comm_cut",
        "arithmetic_rank",
        "restricted_dp",
    }
)

ALLOWED_SCOPES: tuple[str, ...] = (
    "restricted_representation",
    "full_contract",
    "general_mathematical",
)
ALLOWED_SCOPES_SET: frozenset[str] = frozenset(ALLOWED_SCOPES)

ALLOWED_FLATTEN_MODES: frozenset[str] = frozenset({"modeA", "modeB", "modeC"})
ALLOWED_PEBBLING_SCOPES: frozenset[str] = frozenset(
    {"full_contract", "restricted_no_recompute"}
)

SYSTEM_OWNERS: frozenset[str] = frozenset(
    {"", "system", "reference", "shipped_reference", "baseline"}
)

# Pilot point schedule (zero points for shipped references / self-reproduction).
DEFAULT_POINTS: dict[str, int] = {
    "algorithm_discoverer": 100,
    "lower_bound_prover": 100,
    "optimality_closer": 25,
    "independent_reproducer": 10,
}

# Hard safety / resource bounds.
MAX_CERT_BYTES = 131_072
MAX_JSON_DEPTH = 12
MAX_MINOR_RANK = 64
MAX_COEFF_ABS = 10**12
MAX_TENSOR_DIM = 256
MAX_NODES = 256
MAX_CAPACITY = 256
MAX_RANKS = 64
MAX_CHUNKS = 256
MAX_LIST_LEN = 4096
MAX_STRING_LEN = 256
MAX_BOUND_VALUE = 10**15

TOP_LEVEL_REQUIRED_FIELDS: frozenset[str] = frozenset(
    {
        "schema_version",
        "kind",
        "race_id",
        "case_id",
        "scope",
        "bound_value",
        "spec",
        "certificate",
    }
)
TOP_LEVEL_OPTIONAL_FIELDS: frozenset[str] = frozenset(
    {
        "metric",
        "spec_version",
        "notes",
        "prover_owner_id",
    }
)
TOP_LEVEL_ALLOWED_FIELDS = TOP_LEVEL_REQUIRED_FIELDS | TOP_LEVEL_OPTIONAL_FIELDS


class LowerBoundCertError(ValueError):
    """Raised when a lower-bound certificate fails parsing or validation."""


def _is_strict_int(value: Any) -> bool:
    return type(value) is int


def _require_int(
    value: Any,
    label: str,
    *,
    min_value: int | None = None,
    max_value: int | None = None,
) -> int:
    if not _is_strict_int(value):
        raise LowerBoundCertError(f"{label} must be a strict integer, got {type(value).__name__}.")
    if min_value is not None and value < min_value:
        raise LowerBoundCertError(f"{label} ({value}) must be >= {min_value}.")
    if max_value is not None and value > max_value:
        raise LowerBoundCertError(f"{label} ({value}) exceeds maximum {max_value}.")
    return value


def _require_bool(value: Any, label: str) -> bool:
    if type(value) is not bool:
        raise LowerBoundCertError(f"{label} must be a strict boolean, got {type(value).__name__}.")
    return value


def _require_str(value: Any, label: str, *, max_len: int = MAX_STRING_LEN, allow_empty: bool = False) -> str:
    if type(value) is not str:
        raise LowerBoundCertError(f"{label} must be a string, got {type(value).__name__}.")
    if not allow_empty and not value.strip():
        raise LowerBoundCertError(f"{label} must be non-empty.")
    if len(value) > max_len:
        raise LowerBoundCertError(f"{label} exceeds maximum length {max_len}.")
    if "\x00" in value:
        raise LowerBoundCertError(f"{label} contains forbidden NUL byte.")
    return value


def _require_dict_keys(
    obj: Any,
    label: str,
    required: frozenset[str],
    optional: frozenset[str] = frozenset(),
) -> dict[str, Any]:
    if type(obj) is not dict:
        raise LowerBoundCertError(f"{label} must be a JSON object.")
    keys = set(obj.keys())
    missing = sorted(required - keys)
    if missing:
        raise LowerBoundCertError(f"{label} missing required fields: {missing}.")
    extra = sorted(keys - (required | optional))
    if extra:
        raise LowerBoundCertError(f"{label} contains unknown/forbidden fields: {extra}.")
    return obj


def _require_list(obj: Any, label: str, *, max_len: int = MAX_LIST_LEN) -> list[Any]:
    if type(obj) is not list:
        raise LowerBoundCertError(f"{label} must be a JSON array.")
    if len(obj) > max_len:
        raise LowerBoundCertError(f"{label} length {len(obj)} exceeds maximum {max_len}.")
    return obj


def _check_depth(obj: Any, depth: int = 0) -> None:
    if depth > MAX_JSON_DEPTH:
        raise LowerBoundCertError(f"JSON nesting depth exceeds maximum {MAX_JSON_DEPTH}.")
    if type(obj) is dict:
        for k, v in obj.items():
            if type(k) is not str:
                raise LowerBoundCertError("Object keys must be strings.")
            _check_depth(v, depth + 1)
    elif type(obj) is list:
        for item in obj:
            _check_depth(item, depth + 1)
    elif type(obj) is float:
        if not math.isfinite(obj):
            raise LowerBoundCertError("Non-finite float values (NaN/Infinity) are forbidden.")


def _no_duplicate_keys_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise LowerBoundCertError(f"Duplicate JSON key {k!r} rejected.")
        out[k] = v
    return out


def _reject_constant(token: str) -> Any:
    raise LowerBoundCertError(f"Forbidden JSON constant {token!r} rejected.")


def canonical_cert_json(doc: Mapping[str, Any]) -> str:
    """Return canonical deterministic JSON representation (ASCII, sorted keys)."""
    return json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)


def cert_sha256(doc: Mapping[str, Any]) -> str:
    """Return canonical SHA-256 hex digest of a certificate document."""
    return hashlib.sha256(canonical_cert_json(doc).encode("utf-8")).hexdigest()


def parse_lower_bound_cert(raw: bytes | str | Mapping[str, Any]) -> tuple[dict[str, Any], str]:
    """Strictly parse and harden a declarative lower-bound certificate JSON payload."""
    if isinstance(raw, (bytes, bytearray)):
        if len(raw) > MAX_CERT_BYTES:
            raise LowerBoundCertError(f"Certificate payload {len(raw)} bytes exceeds maximum {MAX_CERT_BYTES}.")
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise LowerBoundCertError(f"Certificate payload is not valid UTF-8: {exc}") from exc
        doc = json.loads(
            text,
            object_pairs_hook=_no_duplicate_keys_hook,
            parse_constant=_reject_constant,
        )
    elif isinstance(raw, str):
        encoded = raw.encode("utf-8")
        if len(encoded) > MAX_CERT_BYTES:
            raise LowerBoundCertError(f"Certificate payload {len(encoded)} bytes exceeds maximum {MAX_CERT_BYTES}.")
        doc = json.loads(
            raw,
            object_pairs_hook=_no_duplicate_keys_hook,
            parse_constant=_reject_constant,
        )
    elif isinstance(raw, Mapping):
        doc = dict(raw)
        encoded = canonical_cert_json(doc).encode("utf-8")
        if len(encoded) > MAX_CERT_BYTES:
            raise LowerBoundCertError(f"Certificate payload {len(encoded)} bytes exceeds maximum {MAX_CERT_BYTES}.")
    else:
        raise LowerBoundCertError("Certificate input must be bytes, str, or mapping.")

    if type(doc) is not dict:
        raise LowerBoundCertError("Certificate root must be a JSON object.")
    _check_depth(doc)
    # Round-trip check ensures no nested non-JSON types or non-finite floats slipped in.
    digest = cert_sha256(doc)
    return doc, digest


# ----------------------------------------------------------------------------
# Family 1: Bilinear Tensor Flattening / Invertible Minor (`bilinear_minor`)
# ----------------------------------------------------------------------------

def _validate_bilinear_minor(
    spec: Any, cert: Any, claimed_lb: int, declared_scope: str
) -> dict[str, Any]:
    s = _require_dict_keys(spec, "spec", frozenset({"nA", "nB", "nC", "entries"}))
    nA = _require_int(s["nA"], "spec.nA", min_value=1, max_value=MAX_TENSOR_DIM)
    nB = _require_int(s["nB"], "spec.nB", min_value=1, max_value=MAX_TENSOR_DIM)
    nC = _require_int(s["nC"], "spec.nC", min_value=1, max_value=MAX_TENSOR_DIM)
    raw_entries = _require_list(s["entries"], "spec.entries")
    tensor: dict[tuple[int, int, int], int] = {}
    for idx, entry in enumerate(raw_entries):
        if type(entry) is dict:
            e = _require_dict_keys(entry, f"spec.entries[{idx}]", frozenset({"a", "b", "c", "coeff"}))
            a, b, c_i, coeff = e["a"], e["b"], e["c"], e["coeff"]
        elif type(entry) is list and len(entry) == 4:
            a, b, c_i, coeff = entry
        else:
            raise LowerBoundCertError(f"spec.entries[{idx}] must be [a,b,c,coeff] or object.")
        a = _require_int(a, f"spec.entries[{idx}].a", min_value=0, max_value=nA - 1)
        b = _require_int(b, f"spec.entries[{idx}].b", min_value=0, max_value=nB - 1)
        c_i = _require_int(c_i, f"spec.entries[{idx}].c", min_value=0, max_value=nC - 1)
        coeff = _require_int(coeff, f"spec.entries[{idx}].coeff", min_value=-MAX_COEFF_ABS, max_value=MAX_COEFF_ABS)
        key = (a, b, c_i)
        tensor[key] = tensor.get(key, 0) + coeff

    c = _require_dict_keys(
        cert,
        "certificate",
        frozenset({"mode", "row_indices", "col_indices", "submatrix", "left_inv", "det_scale"}),
    )
    mode = _require_str(c["mode"], "certificate.mode")
    if mode not in ALLOWED_FLATTEN_MODES:
        raise LowerBoundCertError(f"certificate.mode must be one of {sorted(ALLOWED_FLATTEN_MODES)}.")
    det_scale = _require_int(
        c["det_scale"], "certificate.det_scale", min_value=-MAX_COEFF_ABS, max_value=MAX_COEFF_ABS
    )
    if det_scale == 0:
        raise LowerBoundCertError("certificate.det_scale must be nonzero.")

    row_indices = _require_list(c["row_indices"], "certificate.row_indices", max_len=MAX_MINOR_RANK)
    col_indices = _require_list(c["col_indices"], "certificate.col_indices", max_len=MAX_MINOR_RANK)
    submatrix = _require_list(c["submatrix"], "certificate.submatrix", max_len=MAX_MINOR_RANK)
    left_inv = _require_list(c["left_inv"], "certificate.left_inv", max_len=MAX_MINOR_RANK)

    r = len(row_indices)
    if r < 1 or r > MAX_MINOR_RANK:
        raise LowerBoundCertError(f"Minor rank r={r} out of range [1, {MAX_MINOR_RANK}].")
    if len(col_indices) != r or len(submatrix) != r or len(left_inv) != r:
        raise LowerBoundCertError("row_indices, col_indices, submatrix, and left_inv must all have length r.")
    if claimed_lb != r:
        raise LowerBoundCertError(f"bound_value ({claimed_lb}) must equal verified minor rank r={r}.")

    rows: list[int] = [_require_int(v, f"certificate.row_indices[{i}]", min_value=0) for i, v in enumerate(row_indices)]
    cols: list[tuple[int, int]] = []
    for j, pair in enumerate(col_indices):
        if type(pair) is not list or len(pair) != 2:
            raise LowerBoundCertError(f"certificate.col_indices[{j}] must be [c1, c2].")
        cols.append(
            (
                _require_int(pair[0], f"certificate.col_indices[{j}][0]", min_value=0),
                _require_int(pair[1], f"certificate.col_indices[{j}][1]", min_value=0),
            )
        )

    M: list[list[int]] = []
    A: list[list[int]] = []
    for i in range(r):
        mr = _require_list(submatrix[i], f"certificate.submatrix[{i}]", max_len=MAX_MINOR_RANK)
        ar = _require_list(left_inv[i], f"certificate.left_inv[{i}]", max_len=MAX_MINOR_RANK)
        if len(mr) != r or len(ar) != r:
            raise LowerBoundCertError("submatrix and left_inv rows must all have length r.")
        M.append([_require_int(v, f"submatrix[{i}][{j}]", min_value=-MAX_COEFF_ABS, max_value=MAX_COEFF_ABS) for j, v in enumerate(mr)])
        A.append([_require_int(v, f"left_inv[{i}][{j}]", min_value=-MAX_COEFF_ABS, max_value=MAX_COEFF_ABS) for j, v in enumerate(ar)])

    # Check exact flattening coordinates & submatrix equality against tensor spec.
    for i in range(r):
        for j in range(r):
            ri = rows[i]
            c1, c2 = cols[j]
            if mode == "modeA":
                a, b, c_i = ri, c1, c2
            elif mode == "modeB":
                a, b, c_i = c1, ri, c2
            else:
                a, b, c_i = c1, c2, ri
            if not (0 <= a < nA and 0 <= b < nB and 0 <= c_i < nC):
                raise LowerBoundCertError(
                    f"Flattened coords ({a}, {b}, {c_i}) at ({i}, {j}) out of bounds ({nA}, {nB}, {nC})."
                )
            expected = tensor.get((a, b, c_i), 0)
            if M[i][j] != expected:
                raise LowerBoundCertError(
                    f"submatrix[{i}][{j}]={M[i][j]} does not match tensor entry {expected} at ({a},{b},{c_i})."
                )

    # Verify exact integer identity A * M = det_scale * I_r.
    for i in range(r):
        for j in range(r):
            acc = sum(A[i][u] * M[u][j] for u in range(r))
            target = det_scale if i == j else 0
            if acc != target:
                raise LowerBoundCertError(
                    f"Left-inverse identity failed at ({i}, {j}): (A*M)[i][j]={acc} != {target}."
                )

    if declared_scope == "restricted_representation":
        effective_scope = "restricted_representation"
    elif declared_scope == "general_mathematical":
        effective_scope = "general_mathematical"
    else:
        effective_scope = "full_contract"

    return {
        "effective_scope": effective_scope,
        "verified_lb": r,
        "lean_module": "RaceToZero.Families.BilinearLowerBound",
        "lean_theorem": "RaceToZero.Families.BilinearLowerBound.checkBilinearMinorCert_sound",
        "details": {"mode": mode, "rank": r, "det_scale": det_scale},
    }


# ----------------------------------------------------------------------------
# Family 2: Weighted Hong-Kung / Cut-Capacity Pebbling (`pebbling_cut`)
# ----------------------------------------------------------------------------

def _validate_pebbling_cut(
    spec: Any, cert: Any, claimed_lb: int, declared_scope: str
) -> dict[str, Any]:
    s = _require_dict_keys(
        spec,
        "spec",
        frozenset({"num_nodes", "capacity", "allow_recompute", "load_unit_cost", "store_unit_cost", "nodes"}),
    )
    num_nodes = _require_int(s["num_nodes"], "spec.num_nodes", min_value=1, max_value=MAX_NODES)
    capacity = _require_int(s["capacity"], "spec.capacity", min_value=1, max_value=MAX_CAPACITY)
    allow_recompute = _require_bool(s["allow_recompute"], "spec.allow_recompute")
    load_unit = _require_int(s["load_unit_cost"], "spec.load_unit_cost", min_value=0, max_value=MAX_COEFF_ABS)
    store_unit = _require_int(s["store_unit_cost"], "spec.store_unit_cost", min_value=0, max_value=MAX_COEFF_ABS)
    raw_nodes = _require_list(s["nodes"], "spec.nodes", max_len=MAX_NODES)
    if len(raw_nodes) != num_nodes:
        raise LowerBoundCertError("spec.nodes length must equal spec.num_nodes.")

    nodes: list[dict[str, Any]] = []
    for i, rn in enumerate(raw_nodes):
        n = _require_dict_keys(
            rn,
            f"spec.nodes[{i}]",
            frozenset({"id", "deps", "size", "recompute_cost", "is_input", "is_output"}),
        )
        nid = _require_int(n["id"], f"spec.nodes[{i}].id", min_value=0, max_value=num_nodes - 1)
        if nid != i:
            raise LowerBoundCertError(f"spec.nodes[{i}].id ({nid}) != {i}.")
        deps_raw = _require_list(n["deps"], f"spec.nodes[{i}].deps", max_len=MAX_NODES)
        deps = [_require_int(d, f"spec.nodes[{i}].deps", min_value=0, max_value=i - 1) for d in deps_raw]
        size = _require_int(n["size"], f"spec.nodes[{i}].size", min_value=1, max_value=MAX_CAPACITY)
        rec_cost = _require_int(n["recompute_cost"], f"spec.nodes[{i}].recompute_cost", min_value=0, max_value=MAX_COEFF_ABS)
        is_in = _require_bool(n["is_input"], f"spec.nodes[{i}].is_input")
        is_out = _require_bool(n["is_output"], f"spec.nodes[{i}].is_output")
        nodes.append(
            {"id": nid, "deps": deps, "size": size, "recompute_cost": rec_cost, "is_input": is_in, "is_output": is_out}
        )

    c = _require_dict_keys(
        cert,
        "certificate",
        frozenset(
            {
                "pebbling_scope",
                "required_inputs",
                "required_outputs",
                "epoch_targets",
                "boundary_inputs",
                "edge_flow",
                "min_demand_k",
                "max_supply_c",
                "s_max",
                "min_epochs",
                "spill_pairs",
            }
        ),
    )
    peb_scope = _require_str(c["pebbling_scope"], "certificate.pebbling_scope")
    if peb_scope not in ALLOWED_PEBBLING_SCOPES:
        raise LowerBoundCertError(f"certificate.pebbling_scope must be one of {sorted(ALLOWED_PEBBLING_SCOPES)}.")
    if peb_scope == "restricted_no_recompute" and allow_recompute:
        raise LowerBoundCertError("restricted_no_recompute certificate cannot apply when allow_recompute=true.")

    req_in = [_require_int(v, "required_inputs", min_value=0, max_value=num_nodes - 1) for v in _require_list(c["required_inputs"], "required_inputs", max_len=MAX_NODES)]
    req_out = [_require_int(v, "required_outputs", min_value=0, max_value=num_nodes - 1) for v in _require_list(c["required_outputs"], "required_outputs", max_len=MAX_NODES)]
    if len(set(req_in)) != len(req_in):
        raise LowerBoundCertError("required_inputs must be duplicate-free.")
    if len(set(req_out)) != len(req_out):
        raise LowerBoundCertError("required_outputs must be duplicate-free.")

    for d in req_in:
        nd = nodes[d]
        if not nd["is_input"]:
            raise LowerBoundCertError(f"required_inputs entry {d} is not an input node.")
        needed = nd["is_output"] or any(u["is_output"] and not u["is_input"] and d in u["deps"] for u in nodes)
        if not needed:
            raise LowerBoundCertError(f"required_inputs entry {d} is not required by any output.")
    for o in req_out:
        if not nodes[o]["is_output"]:
            raise LowerBoundCertError(f"required_outputs entry {o} is not an output node.")

    # Spill pairs (pairwise disjoint non-input non-output intermediates).
    spill_raw = _require_list(c["spill_pairs"], "spill_pairs", max_len=MAX_NODES)
    seen_spill_ids: set[int] = set()
    spill_lb = 0
    for idx, sp in enumerate(spill_raw):
        p = _require_dict_keys(sp, f"spill_pairs[{idx}]", frozenset({"x", "y", "out_id"}))
        x = _require_int(p["x"], f"spill_pairs[{idx}].x", min_value=0, max_value=num_nodes - 1)
        y = _require_int(p["y"], f"spill_pairs[{idx}].y", min_value=0, max_value=num_nodes - 1)
        out_id = _require_int(p["out_id"], f"spill_pairs[{idx}].out_id", min_value=0, max_value=num_nodes - 1)
        if x == y or x in seen_spill_ids or y in seen_spill_ids:
            raise LowerBoundCertError(f"spill_pairs[{idx}] node IDs must be pairwise distinct across all pairs.")
        seen_spill_ids.update((x, y))
        nx, ny, no = nodes[x], nodes[y], nodes[out_id]
        if nx["is_input"] or nx["is_output"] or ny["is_input"] or ny["is_output"]:
            raise LowerBoundCertError(f"spill_pairs[{idx}] x and y must be non-input non-output intermediates.")
        if not no["is_output"] or no["is_input"]:
            raise LowerBoundCertError(f"spill_pairs[{idx}] out_id must be a non-input output node.")
        if y in nx["deps"] or x in ny["deps"]:
            raise LowerBoundCertError(f"spill_pairs[{idx}] x and y cannot directly depend on each other.")
        if x not in no["deps"] or y not in no["deps"]:
            raise LowerBoundCertError(f"spill_pairs[{idx}] out_id must directly depend on both x and y.")
        need_x = sum(nodes[k]["size"] for k in set([x] + nx["deps"])) + ny["size"]
        need_y = sum(nodes[k]["size"] for k in set([y] + ny["deps"])) + nx["size"]
        if need_x <= capacity or need_y <= capacity:
            raise LowerBoundCertError(
                f"spill_pairs[{idx}] does not exceed SRAM capacity {capacity} (need_x={need_x}, need_y={need_y})."
            )
        io_x = (load_unit + store_unit) * nx["size"]
        io_y = (load_unit + store_unit) * ny["size"]
        cost_x = min(io_x, nx["recompute_cost"]) if allow_recompute else io_x
        cost_y = min(io_y, ny["recompute_cost"]) if allow_recompute else io_y
        spill_lb += min(cost_x, cost_y)

    # Weighted Hong-Kung epoch dual check.
    epoch_targets = [_require_int(v, "epoch_targets", min_value=0, max_value=num_nodes - 1) for v in _require_list(c["epoch_targets"], "epoch_targets", max_len=MAX_NODES)]
    boundary_inputs = [_require_int(v, "boundary_inputs", min_value=0, max_value=num_nodes - 1) for v in _require_list(c["boundary_inputs"], "boundary_inputs", max_len=MAX_NODES)]
    min_demand_k = _require_int(c["min_demand_k"], "min_demand_k", min_value=0, max_value=MAX_COEFF_ABS)
    max_supply_c = _require_int(c["max_supply_c"], "max_supply_c", min_value=0, max_value=MAX_COEFF_ABS)
    s_max = _require_int(c["s_max"], "s_max", min_value=0, max_value=MAX_NODES)
    min_epochs = _require_int(c["min_epochs"], "min_epochs", min_value=0, max_value=MAX_NODES)
    edge_flow_raw = _require_list(c["edge_flow"], "edge_flow", max_len=MAX_LIST_LEN)

    if not epoch_targets:
        if min_epochs != 0:
            raise LowerBoundCertError("min_epochs must be 0 when epoch_targets is empty.")
        epoch_load = 0
    else:
        if len(set(epoch_targets)) != len(epoch_targets):
            raise LowerBoundCertError("epoch_targets must be duplicate-free.")
        if len(set(boundary_inputs)) != len(boundary_inputs):
            raise LowerBoundCertError("boundary_inputs must be duplicate-free.")
        if min_demand_k < 1 or max_supply_c < 1 or s_max < 1 or min_epochs < 1:
            raise LowerBoundCertError("min_demand_k, max_supply_c, s_max, and min_epochs must all be >= 1.")
        tgt_set = set(epoch_targets)
        bnd_set = set(boundary_inputs)
        for v in epoch_targets:
            if not nodes[v]["is_output"] or nodes[v]["is_input"]:
                raise LowerBoundCertError(f"epoch_targets node {v} must be a non-input output.")
        for d in boundary_inputs:
            if not nodes[d]["is_input"]:
                raise LowerBoundCertError(f"boundary_inputs node {d} must be an input node.")
        out_flow: dict[int, int] = {v: 0 for v in epoch_targets}
        in_flow: dict[int, int] = {d: 0 for d in boundary_inputs}
        for idx, ef in enumerate(edge_flow_raw):
            if type(ef) is not list or len(ef) != 3:
                raise LowerBoundCertError(f"edge_flow[{idx}] must be [v, d, weight].")
            ev = _require_int(ef[0], f"edge_flow[{idx}][0]", min_value=0, max_value=num_nodes - 1)
            ed = _require_int(ef[1], f"edge_flow[{idx}][1]", min_value=0, max_value=num_nodes - 1)
            ew = _require_int(ef[2], f"edge_flow[{idx}][2]", min_value=0, max_value=MAX_COEFF_ABS)
            if ev not in tgt_set or ed not in bnd_set or ed not in nodes[ev]["deps"]:
                raise LowerBoundCertError(f"edge_flow[{idx}] ({ev}->{ed}) is not a valid target-to-boundary dependency edge.")
            out_flow[ev] += ew
            in_flow[ed] += ew
        for v, tot in out_flow.items():
            if tot < min_demand_k:
                raise LowerBoundCertError(f"epoch target {v} out-flow {tot} < min_demand_k {min_demand_k}.")
        for d, tot in in_flow.items():
            cap_d = max_supply_c * nodes[d]["size"]
            if tot > cap_d:
                raise LowerBoundCertError(f"boundary input {d} in-flow {tot} > max_supply_c * size ({cap_d}).")
        if not (2 * max_supply_c * capacity < min_demand_k * (s_max + 1)):
            raise LowerBoundCertError("Invalid Hong-Kung dual inequality: need 2*C*M < K*(s_max+1).")
        if not ((min_epochs - 1) * s_max < len(epoch_targets)):
            raise LowerBoundCertError("Invalid min_epochs: need (min_epochs - 1) * s_max < |epoch_targets|.")
        epoch_load = (min_epochs - 1) * (capacity + 1)

    comp_load = sum(nodes[d]["size"] for d in req_in)
    comp_store = sum(nodes[o]["size"] for o in req_out)
    base_lb = load_unit * comp_load + store_unit * comp_store + spill_lb
    epoch_lb = load_unit * epoch_load + store_unit * comp_store
    verified_lb = max(base_lb, epoch_lb)

    if claimed_lb > verified_lb:
        raise LowerBoundCertError(
            f"bound_value ({claimed_lb}) exceeds verified pebbling lower bound ({verified_lb})."
        )

    # A restricted_no_recompute certificate can NEVER escalate to full_contract!
    if peb_scope == "restricted_no_recompute":
        effective_scope = "restricted_representation"
    elif declared_scope == "restricted_representation":
        effective_scope = "restricted_representation"
    elif declared_scope == "general_mathematical":
        effective_scope = "general_mathematical"
    else:
        effective_scope = "full_contract"

    return {
        "effective_scope": effective_scope,
        "verified_lb": verified_lb,
        "lean_module": "RaceToZero.Families.PebblingLowerBound",
        "lean_theorem": "RaceToZero.Families.PebblingLowerBound.checkPebblingCutCert_sound",
        "details": {
            "pebbling_scope": peb_scope,
            "compulsory_load_bytes": comp_load,
            "compulsory_store_bytes": comp_store,
            "spill_lb": spill_lb,
            "epoch_load_bytes": epoch_load,
        },
    }


# ----------------------------------------------------------------------------
# Family 3: Collective Communication Cut Lower Bounds (`comm_cut`)
# ----------------------------------------------------------------------------

def _validate_comm_cut(
    spec: Any, cert: Any, claimed_lb: int, declared_scope: str
) -> dict[str, Any]:
    s = _require_dict_keys(
        spec,
        "spec",
        frozenset({"num_ranks", "num_chunks", "alpha", "edges", "init_masks", "target_masks"}),
    )
    num_ranks = _require_int(s["num_ranks"], "spec.num_ranks", min_value=2, max_value=MAX_RANKS)
    num_chunks = _require_int(s["num_chunks"], "spec.num_chunks", min_value=1, max_value=MAX_CHUNKS)
    alpha = _require_int(s["alpha"], "spec.alpha", min_value=0, max_value=MAX_COEFF_ABS)

    edges: list[tuple[int, int, int]] = []
    for idx, re in enumerate(_require_list(s["edges"], "spec.edges", max_len=MAX_LIST_LEN)):
        if type(re) is dict:
            e = _require_dict_keys(re, f"spec.edges[{idx}]", frozenset({"src", "dst", "cost"}))
            es, ed, ec = e["src"], e["dst"], e["cost"]
        elif type(re) is list and len(re) == 3:
            es, ed, ec = re
        else:
            raise LowerBoundCertError(f"spec.edges[{idx}] must be [src, dst, cost] or object.")
        es = _require_int(es, f"spec.edges[{idx}].src", min_value=0, max_value=num_ranks - 1)
        ed = _require_int(ed, f"spec.edges[{idx}].dst", min_value=0, max_value=num_ranks - 1)
        ec = _require_int(ec, f"spec.edges[{idx}].cost", min_value=0, max_value=MAX_COEFF_ABS)
        edges.append((es, ed, ec))

    def _parse_grid(raw_grid: Any, name: str) -> list[list[int]]:
        rows = _require_list(raw_grid, name, max_len=MAX_RANKS)
        if len(rows) != num_ranks:
            raise LowerBoundCertError(f"{name} must have {num_ranks} rows.")
        out: list[list[int]] = []
        for r, row in enumerate(rows):
            rl = _require_list(row, f"{name}[{r}]", max_len=MAX_CHUNKS)
            if len(rl) != num_chunks:
                raise LowerBoundCertError(f"{name}[{r}] must have {num_chunks} columns.")
            out.append([_require_int(m, f"{name}[{r}][{ci}]", min_value=0, max_value=(1 << num_ranks) - 1) for ci, m in enumerate(rl)])
        return out

    init_masks = _parse_grid(s["init_masks"], "spec.init_masks")
    target_masks = _parse_grid(s["target_masks"], "spec.target_masks")

    c = _require_dict_keys(
        cert,
        "certificate",
        frozenset(
            {
                "side_s",
                "require_balanced",
                "in_chunks",
                "out_chunks",
                "min_in_edge_cost",
                "min_out_edge_cost",
                "rank_ingress",
                "rank_egress",
                "hop_witness",
            }
        ),
    )
    side_s = [_require_int(r, "side_s", min_value=0, max_value=num_ranks - 1) for r in _require_list(c["side_s"], "side_s", max_len=MAX_RANKS)]
    if len(set(side_s)) != len(side_s):
        raise LowerBoundCertError("side_s must be duplicate-free.")
    require_balanced = _require_bool(c["require_balanced"], "require_balanced")
    if require_balanced:
        if not (1 <= len(side_s) < num_ranks and abs(2 * len(side_s) - num_ranks) <= 1):
            raise LowerBoundCertError(f"side_s of size {len(side_s)} is not a balanced bisection of {num_ranks} ranks.")
    side_set = set(side_s)

    min_in_cost = _require_int(c["min_in_edge_cost"], "min_in_edge_cost", min_value=0, max_value=MAX_COEFF_ABS)
    min_out_cost = _require_int(c["min_out_edge_cost"], "min_out_edge_cost", min_value=0, max_value=MAX_COEFF_ABS)
    for es, ed, ec in edges:
        if es not in side_set and ed in side_set and ec < min_in_cost:
            raise LowerBoundCertError(f"Edge ({es}->{ed}, cost={ec}) violates min_in_edge_cost={min_in_cost}.")
        if es in side_set and ed not in side_set and ec < min_out_cost:
            raise LowerBoundCertError(f"Edge ({es}->{ed}, cost={ec}) violates min_out_edge_cost={min_out_cost}.")

    def _test_bit(mask: int, k: int) -> bool:
        return bool((mask >> k) & 1)

    in_chunks = _require_list(c["in_chunks"], "in_chunks", max_len=MAX_CHUNKS)
    seen_in: set[int] = set()
    for idx, cw in enumerate(in_chunks):
        w = _require_dict_keys(cw, f"in_chunks[{idx}]", frozenset({"chunk", "target_rank", "bit_idx"}))
        ck = _require_int(w["chunk"], f"in_chunks[{idx}].chunk", min_value=0, max_value=num_chunks - 1)
        tr = _require_int(w["target_rank"], f"in_chunks[{idx}].target_rank", min_value=0, max_value=num_ranks - 1)
        bi = _require_int(w["bit_idx"], f"in_chunks[{idx}].bit_idx", min_value=0, max_value=num_ranks - 1)
        if ck in seen_in:
            raise LowerBoundCertError(f"Duplicate chunk {ck} in in_chunks.")
        seen_in.add(ck)
        if tr not in side_set or target_masks[tr][ck] == 0 or not _test_bit(target_masks[tr][ck], bi):
            raise LowerBoundCertError(f"in_chunks[{idx}] target does not require bit {bi} of chunk {ck}.")
        if any(_test_bit(init_masks[r][ck], bi) for r in side_set):
            raise LowerBoundCertError(f"in_chunks[{idx}] bit {bi} of chunk {ck} is already present on side_s.")

    out_chunks = _require_list(c["out_chunks"], "out_chunks", max_len=MAX_CHUNKS)
    seen_out: set[int] = set()
    for idx, cw in enumerate(out_chunks):
        w = _require_dict_keys(cw, f"out_chunks[{idx}]", frozenset({"chunk", "target_rank", "bit_idx"}))
        ck = _require_int(w["chunk"], f"out_chunks[{idx}].chunk", min_value=0, max_value=num_chunks - 1)
        tr = _require_int(w["target_rank"], f"out_chunks[{idx}].target_rank", min_value=0, max_value=num_ranks - 1)
        bi = _require_int(w["bit_idx"], f"out_chunks[{idx}].bit_idx", min_value=0, max_value=num_ranks - 1)
        if ck in seen_out:
            raise LowerBoundCertError(f"Duplicate chunk {ck} in out_chunks.")
        seen_out.add(ck)
        if tr in side_set or target_masks[tr][ck] == 0 or not _test_bit(target_masks[tr][ck], bi):
            raise LowerBoundCertError(f"out_chunks[{idx}] target does not require bit {bi} of chunk {ck}.")
        if any(_test_bit(init_masks[r][ck], bi) for r in range(num_ranks) if r not in side_set):
            raise LowerBoundCertError(f"out_chunks[{idx}] bit {bi} of chunk {ck} is already present outside side_s.")

    def _min_in(r: int) -> int:
        costs = [ec for _, ed, ec in edges if ed == r]
        return min(costs) if costs else 0

    def _min_out(r: int) -> int:
        costs = [ec for es, _, ec in edges if es == r]
        return min(costs) if costs else 0

    rank_ingress = _require_list(c["rank_ingress"], "rank_ingress", max_len=MAX_LIST_LEN)
    seen_ing: set[tuple[int, int]] = set()
    ing_lb = 0
    for idx, rw in enumerate(rank_ingress):
        w = _require_dict_keys(rw, f"rank_ingress[{idx}]", frozenset({"rank", "chunk", "bit_idx", "target_rank"}))
        rk = _require_int(w["rank"], f"rank_ingress[{idx}].rank", min_value=0, max_value=num_ranks - 1)
        ck = _require_int(w["chunk"], f"rank_ingress[{idx}].chunk", min_value=0, max_value=num_chunks - 1)
        bi = _require_int(w["bit_idx"], f"rank_ingress[{idx}].bit_idx", min_value=0, max_value=num_ranks - 1)
        _require_int(w["target_rank"], f"rank_ingress[{idx}].target_rank", min_value=0, max_value=num_ranks - 1)
        if (rk, ck) in seen_ing:
            raise LowerBoundCertError(f"Duplicate (rank, chunk)=({rk}, {ck}) in rank_ingress.")
        seen_ing.add((rk, ck))
        if target_masks[rk][ck] == 0 or not _test_bit(target_masks[rk][ck], bi) or _test_bit(init_masks[rk][ck], bi):
            raise LowerBoundCertError(f"rank_ingress[{idx}] does not witness a missing required bit.")
        ing_lb += _min_in(rk)

    rank_egress = _require_list(c["rank_egress"], "rank_egress", max_len=MAX_LIST_LEN)
    seen_eg: set[tuple[int, int]] = set()
    eg_lb = 0
    for idx, rw in enumerate(rank_egress):
        w = _require_dict_keys(rw, f"rank_egress[{idx}]", frozenset({"rank", "chunk", "bit_idx", "target_rank"}))
        rk = _require_int(w["rank"], f"rank_egress[{idx}].rank", min_value=0, max_value=num_ranks - 1)
        ck = _require_int(w["chunk"], f"rank_egress[{idx}].chunk", min_value=0, max_value=num_chunks - 1)
        bi = _require_int(w["bit_idx"], f"rank_egress[{idx}].bit_idx", min_value=0, max_value=num_ranks - 1)
        tr = _require_int(w["target_rank"], f"rank_egress[{idx}].target_rank", min_value=0, max_value=num_ranks - 1)
        if (rk, ck) in seen_eg:
            raise LowerBoundCertError(f"Duplicate (rank, chunk)=({rk}, {ck}) in rank_egress.")
        seen_eg.add((rk, ck))
        if tr == rk or target_masks[tr][ck] == 0 or not _test_bit(target_masks[tr][ck], bi):
            raise LowerBoundCertError(f"rank_egress[{idx}] target {tr} does not require bit {bi}.")
        if any(_test_bit(init_masks[r][ck], bi) for r in range(num_ranks) if r != rk):
            raise LowerBoundCertError(f"rank_egress[{idx}] bit {bi} is not exclusive to rank {rk}.")
        eg_lb += _min_out(rk)

    round_lb = 0
    hw_raw = c["hop_witness"]
    if hw_raw is not None:
        hw = _require_dict_keys(hw_raw, "hop_witness", frozenset({"chunk", "bit_idx", "target_rank", "min_rounds"}))
        ck = _require_int(hw["chunk"], "hop_witness.chunk", min_value=0, max_value=num_chunks - 1)
        bi = _require_int(hw["bit_idx"], "hop_witness.bit_idx", min_value=0, max_value=num_ranks - 1)
        tr = _require_int(hw["target_rank"], "hop_witness.target_rank", min_value=0, max_value=num_ranks - 1)
        mr = _require_int(hw["min_rounds"], "hop_witness.min_rounds", min_value=1, max_value=num_ranks)
        if target_masks[tr][ck] == 0 or not _test_bit(target_masks[tr][ck], bi):
            raise LowerBoundCertError("hop_witness target does not require bit_idx.")
        reached = {r for r in range(num_ranks) if _test_bit(init_masks[r][ck], bi)}
        for _ in range(mr - 1):
            nxt = set(reached)
            for es, ed, _ in edges:
                if es in reached:
                    nxt.add(ed)
            reached = nxt
        if tr in reached:
            raise LowerBoundCertError(f"hop_witness target {tr} IS reachable within {mr - 1} hops.")
        round_lb = mr

    bisection_lb = len(in_chunks) * min_in_cost + len(out_chunks) * min_out_cost
    bw_lb = max(bisection_lb, ing_lb, eg_lb)
    verified_lb = alpha * round_lb + bw_lb

    if claimed_lb > verified_lb:
        raise LowerBoundCertError(
            f"bound_value ({claimed_lb}) exceeds verified comm cut lower bound ({verified_lb})."
        )

    if declared_scope == "restricted_representation":
        effective_scope = "restricted_representation"
    elif declared_scope == "general_mathematical":
        effective_scope = "general_mathematical"
    else:
        effective_scope = "full_contract"

    return {
        "effective_scope": effective_scope,
        "verified_lb": verified_lb,
        "lean_module": "RaceToZero.Families.CommCutLowerBound",
        "lean_theorem": "RaceToZero.Families.CommCutLowerBound.checkCommCutCert_sound",
        "details": {
            "bisection_lb": bisection_lb,
            "ingress_lb": ing_lb,
            "egress_lb": eg_lb,
            "round_lb": round_lb,
        },
    }


# ----------------------------------------------------------------------------
# Wrappers for Existing `arithmetic_rank` and `restricted_dp` Proofs
# ----------------------------------------------------------------------------

def _validate_arithmetic_rank(
    spec: Any, cert: Any, claimed_lb: int, declared_scope: str
) -> dict[str, Any]:
    s = _require_dict_keys(spec, "spec", frozenset({"target_polys_count", "theorem_ref"}))
    _require_int(s["target_polys_count"], "spec.target_polys_count", min_value=1, max_value=MAX_LIST_LEN)
    theorem_ref = _require_str(s["theorem_ref"], "spec.theorem_ref")
    c = _require_dict_keys(
        cert,
        "certificate",
        frozenset({"rank", "det_scale", "lean_theorem", "axioms"}),
        frozenset({"mode"}),
    )
    r = _require_int(c["rank"], "certificate.rank", min_value=1, max_value=MAX_MINOR_RANK)
    det_scale = _require_int(c["det_scale"], "certificate.det_scale", min_value=-MAX_COEFF_ABS, max_value=MAX_COEFF_ABS)
    if det_scale == 0:
        raise LowerBoundCertError("certificate.det_scale must be nonzero.")
    lean_thm = _require_str(c["lean_theorem"], "certificate.lean_theorem")
    axioms = [_require_str(a, "certificate.axioms") for a in _require_list(c["axioms"], "certificate.axioms", max_len=8)]
    allowed_ax = {"propext", "Classical.choice", "Quot.sound"}
    if not set(axioms).issubset(allowed_ax):
        raise LowerBoundCertError(f"Disallowed axioms in certificate: {sorted(set(axioms) - allowed_ax)}.")
    if claimed_lb != r:
        raise LowerBoundCertError(f"bound_value ({claimed_lb}) must equal certificate.rank ({r}).")
    return {
        "effective_scope": declared_scope,
        "verified_lb": r,
        "lean_module": "RaceToZero.Families.ArithmeticLowerBound",
        "lean_theorem": lean_thm,
        "details": {"theorem_ref": theorem_ref, "det_scale": det_scale, "axioms": sorted(set(axioms))},
    }


def _validate_restricted_dp(
    spec: Any, cert: Any, claimed_lb: int, declared_scope: str
) -> dict[str, Any]:
    if declared_scope == "full_contract":
        raise LowerBoundCertError(
            "restricted_dp certificates are NEVER valid full_contract proofs; use scope='restricted_representation'."
        )
    s = _require_dict_keys(spec, "spec", frozenset({"width", "out_k", "restricted_family"}))
    _require_int(s["width"], "spec.width", min_value=1, max_value=MAX_NODES)
    _require_int(s["out_k"], "spec.out_k", min_value=1, max_value=MAX_NODES)
    family = _require_str(s["restricted_family"], "spec.restricted_family")
    c = _require_dict_keys(
        cert,
        "certificate",
        frozenset({"dp_bound", "method", "evidence_ref"}),
    )
    dp_bound = _require_int(c["dp_bound"], "certificate.dp_bound", min_value=1, max_value=MAX_BOUND_VALUE)
    method = _require_str(c["method"], "certificate.method")
    evidence_ref = _require_str(c["evidence_ref"], "certificate.evidence_ref")
    if claimed_lb > dp_bound:
        raise LowerBoundCertError(f"bound_value ({claimed_lb}) exceeds dp_bound ({dp_bound}).")
    # Force restricted_representation unconditionally.
    return {
        "effective_scope": "restricted_representation",
        "verified_lb": dp_bound,
        "lean_module": "RaceToZero.O02RestrictedBound",
        "lean_theorem": "RaceToZero.O02RestrictedBound.topKCert_dp_lower_bound",
        "details": {"restricted_family": family, "method": method, "evidence_ref": evidence_ref},
    }


# ----------------------------------------------------------------------------
# Master Validator, Anti-Farming Gate & Closure Check
# ----------------------------------------------------------------------------

def validate_lower_bound_cert(
    raw: bytes | str | Mapping[str, Any],
    *,
    incumbent_lb: int | None = None,
    seen_cert_sha256s: set[str] | frozenset[str] | None = None,
) -> dict[str, Any]:
    """Validate a declarative ``rtz-lower-bound-cert-v1`` certificate with anti-farming rules."""
    doc, digest = parse_lower_bound_cert(raw)
    _require_dict_keys(doc, "certificate_envelope", TOP_LEVEL_REQUIRED_FIELDS, TOP_LEVEL_OPTIONAL_FIELDS)

    schema = _require_str(doc["schema_version"], "schema_version")
    if schema != CERT_SCHEMA_VERSION:
        raise LowerBoundCertError(f"Unsupported schema_version {schema!r}; expected {CERT_SCHEMA_VERSION!r}.")
    kind = _require_str(doc["kind"], "kind")
    if kind not in ALLOWED_CERT_KINDS:
        raise LowerBoundCertError(f"Unsupported certificate kind {kind!r}.")
    race_id = _require_str(doc["race_id"], "race_id")
    case_id = _require_str(doc["case_id"], "case_id")
    declared_scope = _require_str(doc["scope"], "scope")
    if declared_scope not in ALLOWED_SCOPES_SET:
        raise LowerBoundCertError(f"Invalid scope {declared_scope!r}; expected one of {ALLOWED_SCOPES}.")
    bound_value = _require_int(doc["bound_value"], "bound_value", min_value=1, max_value=MAX_BOUND_VALUE)

    # Anti-farming: duplicate SHA-256 rejection.
    if seen_cert_sha256s is not None and digest in seen_cert_sha256s:
        raise LowerBoundCertError(f"Duplicate certificate rejected (sha256={digest}).")

    # Anti-farming: non-strict bound improvement rejection.
    if incumbent_lb is not None:
        inc = _require_int(incumbent_lb, "incumbent_lb", min_value=0)
        if bound_value <= inc:
            raise LowerBoundCertError(
                f"Non-strict lower-bound improvement rejected: bound_value={bound_value} <= incumbent_lb={inc}."
            )

    if kind == "bilinear_minor":
        res = _validate_bilinear_minor(doc["spec"], doc["certificate"], bound_value, declared_scope)
    elif kind == "pebbling_cut":
        res = _validate_pebbling_cut(doc["spec"], doc["certificate"], bound_value, declared_scope)
    elif kind == "comm_cut":
        res = _validate_comm_cut(doc["spec"], doc["certificate"], bound_value, declared_scope)
    elif kind == "arithmetic_rank":
        res = _validate_arithmetic_rank(doc["spec"], doc["certificate"], bound_value, declared_scope)
    else:
        res = _validate_restricted_dp(doc["spec"], doc["certificate"], bound_value, declared_scope)

    eff_scope = res["effective_scope"]
    return {
        "valid": True,
        "schema_version": CERT_SCHEMA_VERSION,
        "cert_sha256": digest,
        "kind": kind,
        "race_id": race_id,
        "case_id": case_id,
        "declared_scope": declared_scope,
        "scope": eff_scope,
        "bound_value": bound_value,
        "verified_lb": res["verified_lb"],
        "closure_eligible_scope": eff_scope == "full_contract",
        "lean_module": res["lean_module"],
        "lean_theorem": res["lean_theorem"],
        "details": res["details"],
    }


def evaluate_optimal_closure(
    cert_result: Mapping[str, Any],
    incumbent_upper_cost: int | None,
) -> dict[str, Any]:
    """Decide whether a validated certificate may trigger ``PROVEN_OPTIMAL`` closure.

    Hard invariants:
    - ONLY ``scope == "full_contract"`` may close a race as ``PROVEN_OPTIMAL``.
    - ``restricted_representation`` and ``general_mathematical`` NEVER close a race.
    - ``bound_value > incumbent_upper_cost`` signals contradiction ``quarantined``.
    """
    scope = str(cert_result.get("scope", ""))
    lb = _require_int(cert_result.get("bound_value"), "cert_result.bound_value", min_value=1)
    if incumbent_upper_cost is None:
        return {
            "closure_allowed": False,
            "lifecycle_state": "open",
            "classification": "HEADROOM_UNKNOWN",
            "reason": "no_incumbent_upper_bound",
        }
    ub = _require_int(incumbent_upper_cost, "incumbent_upper_cost", min_value=0)
    if scope != "full_contract":
        return {
            "closure_allowed": False,
            "lifecycle_state": "open",
            "classification": (
                "VERIFIER_LIMITED" if scope == "restricted_representation" else "HEADROOM_UNKNOWN"
            ),
            "reason": f"scope_{scope}_cannot_close_optimal",
        }
    if lb > ub:
        return {
            "closure_allowed": False,
            "lifecycle_state": "quarantined",
            "classification": "CONTRADICTION_QUARANTINED",
            "reason": f"lower_bound_{lb}_exceeds_upper_bound_{ub}",
        }
    if lb == ub:
        return {
            "closure_allowed": True,
            "lifecycle_state": "optimal",
            "classification": "PROVEN_OPTIMAL",
            "reason": "full_contract_frontiers_met",
        }
    return {
        "closure_allowed": False,
        "lifecycle_state": "open",
        "classification": "HEADROOM_DEMONSTRATED",
        "reason": f"gap_remaining_{ub - lb}",
    }


# ----------------------------------------------------------------------------
# 4-Role Credit Attribution Helper
# ----------------------------------------------------------------------------

def _is_system_owner(owner_id: str | None) -> bool:
    return owner_id is None or owner_id.strip().lower() in SYSTEM_OWNERS


def attribute_lower_bound_credits(
    *,
    cert_sha256_digest: str,
    scope: str,
    upper_cost: int,
    lower_cost: int,
    upper_owner_id: str | None,
    upper_event_order: tuple[str, int, str] | None,
    lower_owner_id: str | None,
    lower_event_order: tuple[str, int, str] | None,
    reproducers: Sequence[Mapping[str, Any]] = (),
    points_schedule: Mapping[str, int] | None = None,
) -> dict[str, Any]:
    """Compute separate 4-role credit attribution with strict anti-gaming rules.

    Roles:
    - ``algorithm_discoverer``: owner of the proved upper bound (`0` pts if shipped reference).
    - ``lower_bound_prover``: owner of the proved lower bound (`0` pts if shipped reference).
    - ``optimality_closer``: owner of the strictly later event closing `lower_cost == upper_cost`
      under `scope == "full_contract"` (`0` pts if shipped reference).
    - ``independent_reproducer``: independent owners who re-verified the certificate
      (strictly ZERO self-reproduction credit and ZERO duplicate credit per owner).
    """
    pts = {**DEFAULT_POINTS, **(dict(points_schedule) if points_schedule else {})}
    awards: list[dict[str, Any]] = []
    blocked: list[dict[str, Any]] = []

    if scope not in ALLOWED_SCOPES_SET:
        raise LowerBoundCertError(f"Invalid scope {scope!r}.")
    _require_int(upper_cost, "upper_cost", min_value=0)
    _require_int(lower_cost, "lower_cost", min_value=1)

    is_quarantined = scope == "full_contract" and lower_cost > upper_cost
    closure_eligible = scope == "full_contract" and lower_cost == upper_cost and not is_quarantined

    if is_quarantined:
        return {
            "closure_eligible": False,
            "quarantined": True,
            "roles": {
                "algorithm_discoverer": upper_owner_id,
                "lower_bound_prover": lower_owner_id,
                "optimality_closer": None,
                "independent_reproducers": [],
            },
            "awards": [],
            "blocked_reasons": [{"role": "all", "reason": "contradiction_quarantined"}],
            "total_points_by_owner": {},
        }

    # Role 1: algorithm_discoverer
    if upper_owner_id and not _is_system_owner(upper_owner_id):
        awards.append(
            {
                "role": "algorithm_discoverer",
                "owner_id": upper_owner_id,
                "points": int(pts["algorithm_discoverer"]),
                "cert_sha256": cert_sha256_digest,
            }
        )
    elif upper_owner_id:
        blocked.append({"role": "algorithm_discoverer", "owner_id": upper_owner_id, "reason": "shipped_reference_zero_points"})

    # Role 2: lower_bound_prover
    if lower_owner_id and not _is_system_owner(lower_owner_id):
        awards.append(
            {
                "role": "lower_bound_prover",
                "owner_id": lower_owner_id,
                "points": int(pts["lower_bound_prover"]),
                "cert_sha256": cert_sha256_digest,
            }
        )
    elif lower_owner_id:
        blocked.append({"role": "lower_bound_prover", "owner_id": lower_owner_id, "reason": "shipped_reference_zero_points"})

    # Role 3: optimality_closer (only when full_contract frontiers meet!)
    closer_owner: str | None = None
    if closure_eligible:
        if upper_event_order is not None and lower_event_order is not None:
            closer_owner = lower_owner_id if lower_event_order >= upper_event_order else upper_owner_id
        else:
            closer_owner = lower_owner_id or upper_owner_id
        if closer_owner and not _is_system_owner(closer_owner):
            awards.append(
                {
                    "role": "optimality_closer",
                    "owner_id": closer_owner,
                    "points": int(pts["optimality_closer"]),
                    "cert_sha256": cert_sha256_digest,
                }
            )
        elif closer_owner:
            blocked.append({"role": "optimality_closer", "owner_id": closer_owner, "reason": "shipped_reference_zero_points"})

    # Role 4: independent_reproducer (zero self-reproduction, zero duplicate credit).
    accepted_reproducers: list[str] = []
    seen_reproducers: set[str] = set()
    for rep in reproducers:
        rep_owner = str(rep.get("owner_id", "")).strip()
        rep_verified = rep.get("verified") is True
        if not rep_owner or _is_system_owner(rep_owner):
            blocked.append({"role": "independent_reproducer", "owner_id": rep_owner, "reason": "invalid_or_system_owner"})
            continue
        if not rep_verified:
            blocked.append({"role": "independent_reproducer", "owner_id": rep_owner, "reason": "unverified_reproduction"})
            continue
        if lower_owner_id and rep_owner == lower_owner_id:
            blocked.append({"role": "independent_reproducer", "owner_id": rep_owner, "reason": "self_reproduction_blocked"})
            continue
        if rep_owner in seen_reproducers:
            blocked.append({"role": "independent_reproducer", "owner_id": rep_owner, "reason": "duplicate_reproducer_blocked"})
            continue
        seen_reproducers.add(rep_owner)
        accepted_reproducers.append(rep_owner)
        awards.append(
            {
                "role": "independent_reproducer",
                "owner_id": rep_owner,
                "points": int(pts["independent_reproducer"]),
                "cert_sha256": cert_sha256_digest,
            }
        )

    totals: dict[str, int] = {}
    for aw in awards:
        ow = aw["owner_id"]
        totals[ow] = totals.get(ow, 0) + aw["points"]

    return {
        "closure_eligible": closure_eligible,
        "quarantined": False,
        "roles": {
            "algorithm_discoverer": upper_owner_id,
            "lower_bound_prover": lower_owner_id,
            "optimality_closer": closer_owner,
            "independent_reproducers": accepted_reproducers,
        },
        "awards": awards,
        "blocked_reasons": blocked,
        "total_points_by_owner": totals,
    }
