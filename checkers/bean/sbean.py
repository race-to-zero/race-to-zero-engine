# SPDX-License-Identifier: Apache-2.0
"""Safe Bean (.sbean v1) parser, positive allowlist gate, resource analyzer, and strict runner.

Supports two structured kinds under the same mandatory `#@sbean` header block:
- `#@kind bean`: bounded pure mathematical `.bean` program checked against an
  explicit positive AST node allowlist (no oracles, assumes, randomness, absent
  expressions, while-tile loops, externs, host hooks, imports, paths, URLs,
  inline assembly/PTX, or compiler flags).
- `#@kind cbean`: bounded safe `.cbean 1` operator capsule checked against an
  explicit positive JSON key/stage allowlist containing only `gbean_v2` stages
  (no `MegaExternNode` / extern stages, no `assumptions`, no `prepare_hook` /
  `custom_inits` / `init_kind='custom'`, acyclic DAGs, and mandatory non-empty
  `bwd_dag` whenever the authoritative contract in `challenges.contracts` sets
  `requires_backward = true`).

Security contract:
- Race contract rules (`requires_backward`, `accepted_kinds`, `resource_limits`)
  are read directly from `challenges.contracts` (no duplicate hardcoded race list).
- The pure-stdlib static safety gate and resource bound check ALWAYS run, even
  when `bean-lang` is not installed (e.g., clean CI checkouts).
- When `bean-lang==0.5.3` is installed, real `bean_ast`, `bean_typecheck`, and
  `bean_cbean` parsers run and their AST / `CBeanCapsule` structures are audited
  against the positive allowlists.
- Passing `.sbean` validation or Bean compilation/typechecking is NEVER a formal
  proof. `verify_sbean_strict` runs pinned `bean_verify_strict` only in an
  isolated subprocess when `bean-lang==0.5.3`, the matching `elan` Lean
  toolchain (`leanprover/lean4:v4.36.0`), and a matching Bean `lean/` workspace
  are all present; otherwise it fails closed with `status="unavailable"`.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, fields, is_dataclass
import importlib.metadata
import json
import math
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Mapping, Sequence

from .adapter import (
    AdapterRejectionError,
    load_upstream_pins,
    probe_host_toolchain,
    sha256_hex,
)

SBEAN_VERSION = 1
PINNED_BEAN_COMMIT = "5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7"
PINNED_BEAN_PYPI_VERSION = "0.5.3"
PINNED_BEAN_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
DEFAULT_BEAN_LEAN_CACHE_DIR = (
    Path.home() / ".cache" / "rtz-bean-lean" / PINNED_BEAN_COMMIT / "lean"
)
ALLOWED_STRICT_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

# Conservative structural ceilings (overridden by challenges.contracts limits).
MAX_SBEAN_BYTES = 32_768
MAX_SBEAN_LINES = 400
MAX_SBEAN_DEPTH = 16
MAX_SBEAN_CAPSULE_STAGES = 16
MAX_SBEAN_ARRAY_LEN = 256
DEFAULT_MAX_LOOP_NESTING_DEPTH = 4
DEFAULT_SYMBOLIC_DIM_BOUNDS: dict[str, int] = {"B": 16}

# For cbean io_sig tensor shape bounds only (NOT loop trip bounds), derive
# exact case max dimensions from the authoritative registry problems.json.
_REGISTRY_PROBLEMS_PATH = (
    Path(__file__).resolve().parent.parent.parent / "challenges" / "registry" / "problems.json"
)


def _contract_shape_bounds(race_id: str) -> dict[str, int]:
    bounds: dict[str, int] = {}
    if not _REGISTRY_PROBLEMS_PATH.is_file():
        return bounds
    try:
        reg = json.loads(_REGISTRY_PROBLEMS_PATH.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return bounds
    for fam in reg.get("families", ()):
        if isinstance(fam, Mapping) and fam.get("id") == race_id:
            for case in fam.get("cases", ()):
                shape = case.get("shape")
                if isinstance(shape, Mapping):
                    for k, v in shape.items():
                        if isinstance(v, int) and not isinstance(v, bool) and v > 0:
                            bounds[str(k)] = max(bounds.get(str(k), 0), v)
            break
    return bounds

# Estimated bytes per element by Bean dtype for static intermediate memory checks.
_DTYPE_BYTES: dict[str, int] = {
    "bool": 1,
    "i8": 1,
    "u8": 1,
    "fp8": 1,
    "f8": 1,
    "i16": 2,
    "u16": 2,
    "f16": 2,
    "bf16": 2,
    "i32": 4,
    "u32": 4,
    "f32": 4,
    "i64": 8,
    "u64": 8,
    "f64": 8,
}

REQUIRED_HEADER_KEYS: tuple[str, ...] = (
    "sbean",
    "kind",
    "race",
    "spec_version",
    "parent",
)
ALLOWED_KINDS: frozenset[str] = frozenset({"bean", "cbean"})

# Explicit positive AST allowlist verified against bean-lang==0.5.3 bean_ast.
# Keeps arithmetic simplification, CSE, algebraic reformulation, sparsity/masking,
# fusion/tiling, and recurrence parallelisation allowed while rejecting any
# unreviewed or unsafe AST node class (including WhileTileStmt and SortExpr).
ALLOWED_BEAN_AST_NODES: frozenset[str] = frozenset(
    {
        "BeanProgram",
        "Param",
        "ParStmt",
        "ForStmt",
        "IfStmt",
        "LetStmt",
        "LetExpr",
        "StoreStmt",
        "BinOp",
        "UnaryOp",
        "VarRef",
        "NumLit",
        "IndexExpr",
        "SliceRange",
        "TupleExpr",
        "MaskExpr",
        "ClampExpr",
        "SafeIdxExpr",
        "GatherExpr",
        "PermuteExpr",
        "TileFoldExpr",
        "ContractExpr",
        "ContractSp24Expr",
        "OuterExpr",
        "BlockScaleExpr",
        "BitOpExpr",
        "PopOpExpr",
        "ScanFoldExpr",
    }
)

EXPLICITLY_REJECTED_BEAN_AST_NODES: frozenset[str] = frozenset(
    {
        "OracleDecl",
        "OracleCallExpr",
        "AssumeClause",
        "RandExpr",
        "AbsentExpr",
    }
)

# Positive key allowlists for canonical bean-lang==0.5.3 .cbean capsule_json.
_CBEAN_TOP_KEYS: frozenset[str] = frozenset(
    {
        "format",
        "version",
        "name",
        "io_sig",
        "state_sig",
        "mut_state",
        "fwd_dag",
        "bwd_dag",
        "dim_args",
        "assumptions",
        "metadata",
    }
)
_CBEAN_IO_SIG_KEYS: frozenset[str] = frozenset({"inputs", "outputs"})
_CBEAN_PARAM_KEYS: frozenset[str] = frozenset({"name", "dtype", "shape"})
_CBEAN_STATE_KEYS: frozenset[str] = frozenset(
    {"name", "dtype", "shape", "init_kind", "source_input", "default_value"}
)
_CBEAN_MUT_STATE_KEYS: frozenset[str] = frozenset(
    {"name", "dtype", "shape", "init_kind", "reset_per_step", "zero_init"}
)
_CBEAN_DAG_KEYS: frozenset[str] = frozenset(
    {
        "name",
        "stages",
        "intermediates",
        "explicit_edges",
        "extra_io_inputs",
        "extra_io_outputs",
    }
)
_CBEAN_INTERMEDIATE_KEYS: frozenset[str] = frozenset(
    {"name", "dtype", "shape", "alignment_bytes"}
)
_CBEAN_STAGE_KEYS: frozenset[str] = frozenset(
    {
        "stage_id",
        "kind",
        "inputs",
        "outputs",
        "gbean_v2_text",
        "schedule_ir",
        "smem_fuse_group",
        "extern_kind",
        "extern_desc",
        "workspace_bytes",
        "fallback_bean_spec",
        "cute_layouts",
        "control",
        "regs_per_thread_est",
        "smem_bytes_override",
        "dim_bindings",
        "grid_dims",
    }
)
_CBEAN_CONTROL_KEYS: frozenset[str] = frozenset(
    {"kind", "cond_id", "first", "second", "max_iters", "smem_bytes"}
)
_CBEAN_ALLOWED_CONTROL_KINDS: frozenset[str] = frozenset(
    {"noop", "seq", "if", "while", "smem"}
)
_CBEAN_CUTE_LAYOUT_KEYS: frozenset[str] = frozenset(
    {"name", "shape", "stride", "buf_len"}
)
_CBEAN_ALLOWED_METADATA_KEYS: frozenset[str] = frozenset(
    {"description", "author_note", "target_race", "is_parser_fixture"}
)

_UTF8_BOM = b"\xef\xbb\xbf"
_HEADER_LINE_RE = re.compile(r"^#@([a-z_]+)\s+(.+?)\s*$")
_RACE_ID_RE = re.compile(r"^(?:[A-Z][0-9]{2}|demo-(?:spmv|causal|ternary))$")
_POSITIVE_INT_RE = re.compile(r"^[1-9][0-9]{0,5}$")
_ENTRY_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")
_RANGE_RE = re.compile(r"\b(?:0|[1-9][0-9]*)\.\.[A-Za-z0-9_]+\b")
_BEAN_DECL_RE = re.compile(r"^\s*bean\s+[A-Za-z_][A-Za-z0-9_]*\s*\(", re.MULTILINE)
_LOOP_HEADER_RE = re.compile(
    r"\b(?:for|par|tile_fold|scan_fold)\s+[A-Za-z_][A-Za-z0-9_]*\s+in\s+(0|[1-9][0-9]*)\.\.([A-Za-z0-9_]+)\b"
)
_PARAM_DECL_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([a-z0-9]+)\[([^\]]+)\]")
_INT_LITERAL_RE = re.compile(r"^[0-9]+$")
_FORBIDDEN_EXTERN_RE = re.compile(r"\bextern\b", re.IGNORECASE)

_FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("oracle", re.compile(r"\boracle(?:s)?\b", re.IGNORECASE)),
    ("assume", re.compile(r"\bassume\b", re.IGNORECASE)),
    ("mega_extern_node", re.compile(r"MegaExternNode", re.IGNORECASE)),
    ("prepare_hook", re.compile(r"\bprepare_hook\b", re.IGNORECASE)),
    ("custom_inits", re.compile(r"\bcustom_inits\b", re.IGNORECASE)),
    ("prepare", re.compile(r"\bprepare\b", re.IGNORECASE)),
    ("import", re.compile(r"\bimport\b", re.IGNORECASE)),
    ("include", re.compile(r"#\s*include\b", re.IGNORECASE)),
    ("uri_file", re.compile(r"file://", re.IGNORECASE)),
    ("uri_http", re.compile(r"https?://", re.IGNORECASE)),
    ("uri_other", re.compile(r"\b(?:ftp|ssh|git|data|javascript)://", re.IGNORECASE)),
    ("inline_asm_dunder", re.compile(r"__asm__")),
    ("inline_asm", re.compile(r"\basm\b", re.IGNORECASE)),
    ("cuda_global", re.compile(r"__global__")),
    ("cuda_device", re.compile(r"__device__")),
    ("ptx", re.compile(r"\bptx\b", re.IGNORECASE)),
    ("flag_allow", re.compile(r"--allow-", re.IGNORECASE)),
    ("flag_no_verify", re.compile(r"--no-verify", re.IGNORECASE)),
    ("flag_xptxas", re.compile(r"-Xptxas\b", re.IGNORECASE)),
    ("non_finite_nan", re.compile(r"(?<![A-Za-z0-9_])NaN(?![A-Za-z0-9_])")),
    ("non_finite_inf", re.compile(r"(?<![A-Za-z0-9_])-?Infinity(?![A-Za-z0-9_])")),
)

SAMPLE_SBEAN_BEAN: str = """\
#@sbean version=1
#@kind bean
#@race M03
#@spec_version 1
#@parent none
bean r2z_m03_sample(x: i32[B, 4]) -> (y: i32[B, 2]) {
  par p in 0..B {
    let x0 = x[p, 0]
    let x1 = x[p, 1]
    let x2 = x[p, 2]
    let x3 = x[p, 3]
    let s01 = x0 + x1
    let d01_2 = s01 - x2
    let s23 = x2 + x3
    y[p, 0] := d01_2
    y[p, 1] := s23
  }
}
"""

SAMPLE_SBEAN_CBEAN: str = """\
#@sbean version=1
#@kind cbean
#@race A01
#@spec_version 1
#@parent none
cbean 1
capsule r2z_safe_pair
io_sig (x:bf16[B,D]) -> (y:bf16[B,D])
state_sig ()
capsule_json <<EOF
{
  "assumptions": [],
  "bwd_dag": {
    "explicit_edges": [],
    "extra_io_inputs": [
      {
        "dtype": "bf16",
        "name": "dy",
        "shape": [
          "B",
          "D"
        ]
      }
    ],
    "extra_io_outputs": [
      {
        "dtype": "bf16",
        "name": "dx",
        "shape": [
          "B",
          "D"
        ]
      }
    ],
    "intermediates": [],
    "name": "bwd",
    "stages": [
      {
        "control": {
          "cond_id": 0,
          "first": null,
          "kind": "noop",
          "max_iters": 1,
          "second": null,
          "smem_bytes": 0
        },
        "cute_layouts": [],
        "dim_bindings": {},
        "extern_desc": {},
        "extern_kind": null,
        "fallback_bean_spec": null,
        "gbean_v2_text": "version 2\\nsig bwd_copy(dy: bf16[B, D]) -> (dx: bf16[B, D])\\nisa_dict 0:enter_par:1:1.2 1:load_tensor:1:1.6 2:store_out:1:1.5 3:end_block:1:1.4\\nconsts 0.0 1.0 -1.0 0.5 2.0 -0.5 0.25 0.1 0.79788456 0.044715 0.70710678 1e-05 -1e+30 10.0 0.01 -2.0\\niconsts 0 1 2 -1 4 8 16 32\\ngene 0 0 0 0 6 0 0 0 0 1 7 0 1 0 10 0 0 0 2 0 10 0 0 0 3 0 0 0 0 0 3 0 0 0 0 0\\n",
        "grid_dims": [
          "auto",
          "auto",
          "auto"
        ],
        "inputs": {
          "dy": "dy"
        },
        "kind": "gbean_v2",
        "outputs": {
          "dx": "dx"
        },
        "regs_per_thread_est": 64,
        "schedule_ir": null,
        "smem_bytes_override": null,
        "smem_fuse_group": null,
        "stage_id": "bwd_copy",
        "workspace_bytes": 0
      }
    ]
  },
  "dim_args": [],
  "format": "cbean",
  "fwd_dag": {
    "explicit_edges": [],
    "extra_io_inputs": [],
    "extra_io_outputs": [],
    "intermediates": [],
    "name": "fwd",
    "stages": [
      {
        "control": {
          "cond_id": 0,
          "first": null,
          "kind": "noop",
          "max_iters": 1,
          "second": null,
          "smem_bytes": 0
        },
        "cute_layouts": [],
        "dim_bindings": {},
        "extern_desc": {},
        "extern_kind": null,
        "fallback_bean_spec": null,
        "gbean_v2_text": "version 2\\nsig fwd_copy(x: bf16[B, D]) -> (y: bf16[B, D])\\nisa_dict 0:enter_par:1:1.2 1:load_tensor:1:1.6 2:store_out:1:1.5 3:end_block:1:1.4\\nconsts 0.0 1.0 -1.0 0.5 2.0 -0.5 0.25 0.1 0.79788456 0.044715 0.70710678 1e-05 -1e+30 10.0 0.01 -2.0\\niconsts 0 1 2 -1 4 8 16 32\\ngene 0 0 0 0 6 0 0 0 0 1 7 0 1 0 10 0 0 0 2 0 10 0 0 0 3 0 0 0 0 0 3 0 0 0 0 0\\n",
        "grid_dims": [
          "auto",
          "auto",
          "auto"
        ],
        "inputs": {
          "x": "x"
        },
        "kind": "gbean_v2",
        "outputs": {
          "y": "y"
        },
        "regs_per_thread_est": 64,
        "schedule_ir": null,
        "smem_bytes_override": null,
        "smem_fuse_group": null,
        "stage_id": "fwd_copy",
        "workspace_bytes": 0
      }
    ]
  },
  "io_sig": {
    "inputs": [
      {
        "dtype": "bf16",
        "name": "x",
        "shape": [
          "B",
          "D"
        ]
      }
    ],
    "outputs": [
      {
        "dtype": "bf16",
        "name": "y",
        "shape": [
          "B",
          "D"
        ]
      }
    ]
  },
  "metadata": {
    "is_parser_fixture": true
  },
  "mut_state": [],
  "name": "r2z_safe_pair",
  "state_sig": [],
  "version": 1
}
EOF
"""


class SBeanError(AdapterRejectionError):
    """Raised when a `.sbean` v1 document fails format, safety, allowlist, or DAG checks."""


@dataclass(frozen=True)
class SBeanHeader:
    """Validated `#@sbean` v1 header block."""

    version: int
    kind: str  # "bean" | "cbean"
    race: str
    spec_version: int
    parent: str | None

    def to_dict(self) -> dict[str, Any]:
        return {
            "version": self.version,
            "kind": self.kind,
            "race": self.race,
            "spec_version": self.spec_version,
            "parent": self.parent,
        }


@dataclass(frozen=True)
class SBeanDocument:
    """Parsed `.sbean` v1 document split into header and normalized body."""

    header: SBeanHeader
    body: str
    raw_bytes_len: int
    line_count: int
    sha256: str


@dataclass(frozen=True)
class SBeanValidationResult:
    """Result of validating a `.sbean` v1 document (never implies formal proof)."""

    valid: bool
    kind: str
    race: str
    spec_version: int
    parent: str | None
    sha256: str
    bean_lang_checked: bool
    ast_node_count: int | None
    max_depth: int
    stage_count: int | None
    has_bwd_dag: bool | None
    proof_verified: bool
    compilation_is_proof: bool
    reason: str
    header: dict[str, Any]
    resource_analysis: dict[str, Any] | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "valid": self.valid,
            "kind": self.kind,
            "race": self.race,
            "spec_version": self.spec_version,
            "parent": self.parent,
            "sha256": self.sha256,
            "bean_lang_checked": self.bean_lang_checked,
            "ast_node_count": self.ast_node_count,
            "max_depth": self.max_depth,
            "stage_count": self.stage_count,
            "has_bwd_dag": self.has_bwd_dag,
            "proof_verified": self.proof_verified,
            "compilation_is_proof": self.compilation_is_proof,
            "reason": self.reason,
            "header": self.header,
            "resource_analysis": self.resource_analysis,
        }


def _load_contracts_module() -> Any:
    try:
        from challenges import contracts
    except ImportError as exc:
        raise SBeanError(
            "Authoritative challenges.contracts module is unavailable; failing closed"
        ) from exc
    return contracts


def get_training_races_requiring_bwd() -> frozenset[str]:
    """Return training race IDs requiring backward coverage from challenges.contracts."""
    return frozenset(_load_contracts_module().training_races_requiring_backward())


def _get_contract_for_race(race_id: str) -> dict[str, Any]:
    contracts = _load_contracts_module()
    try:
        return dict(contracts.get_race_contract(race_id))
    except KeyError as exc:
        raise SBeanError(f"Unknown race/tutorial contract ID: {race_id!r}") from exc


def _require_strict_int(
    val: Any, name: str, *, min_val: int = 0, max_val: int | None = None
) -> int:
    if type(val) is not int:
        raise SBeanError(f"{name} must be an integer (got {type(val).__name__})")
    if val < min_val:
        raise SBeanError(f"{name}={val} must be >= {min_val}")
    if max_val is not None and val > max_val:
        raise SBeanError(f"{name}={val} exceeds maximum {max_val}")
    return val


def _require_optional_nonneg_int(val: Any, name: str) -> int | None:
    if val is None:
        return None
    return _require_strict_int(val, name, min_val=0)


_STRICT_INT_LIMIT_KEYS: frozenset[str] = frozenset(
    {
        "max_nesting_depth",
        "max_loop_nesting_depth",
        "max_loop_trip_count",
        "max_expanded_ops",
        "max_tensor_elements",
        "max_intermediate_bytes",
        "max_emitted_code_bytes",
        "max_ast_nodes",
        "max_capsule_stages",
    }
)


def _resolve_limits(
    race_id: str, overrides: Mapping[str, Any] | None = None, *, include_contract_case_dims: bool = False
) -> dict[str, Any]:
    contracts = _load_contracts_module()
    merged: dict[str, Any] = dict(contracts.DEFAULT_RESOURCE_LIMITS)
    contract = _get_contract_for_race(race_id)
    merged.update(contract.get("resource_limits", {}))
    merged.setdefault("max_loop_nesting_depth", DEFAULT_MAX_LOOP_NESTING_DEPTH)
    base_dims = dict(DEFAULT_SYMBOLIC_DIM_BOUNDS)
    if include_contract_case_dims:
        for dk, dv in _contract_shape_bounds(race_id).items():
            base_dims[dk] = max(base_dims.get(dk, 0), dv)
    merged.setdefault("symbolic_dim_bounds", base_dims)
    if overrides:
        for key, val in overrides.items():
            if key == "symbolic_dim_bounds":
                if not isinstance(val, Mapping):
                    raise SBeanError("symbolic_dim_bounds override must be a mapping")
                dims = dict(merged.get("symbolic_dim_bounds", {}))
                for dk, dv in val.items():
                    if not isinstance(dk, str) or not dk:
                        raise SBeanError(f"symbolic_dim_bounds key must be a non-empty string, got {dk!r}")
                    dims[dk] = _require_strict_int(dv, f"symbolic_dim_bounds.{dk}", min_val=1)
                merged["symbolic_dim_bounds"] = dims
            elif key in _STRICT_INT_LIMIT_KEYS:
                merged[key] = _require_strict_int(val, f"limits.{key}", min_val=0)
            else:
                merged[key] = val
    for lk in _STRICT_INT_LIMIT_KEYS:
        if lk in merged:
            merged[lk] = _require_strict_int(merged[lk], f"limits.{lk}", min_val=0)
    return merged


def _decode_sbean_text(
    raw: str | bytes,
    *,
    max_bytes: int = MAX_SBEAN_BYTES,
    max_lines: int = MAX_SBEAN_LINES,
) -> tuple[str, int]:
    if isinstance(raw, (bytes, bytearray)):
        raw_bytes = bytes(raw)
        if raw_bytes.startswith(_UTF8_BOM):
            raise SBeanError("UTF-8 BOM is forbidden in .sbean files")
        if b"\x00" in raw_bytes:
            raise SBeanError("NUL byte is forbidden in .sbean files")
        if len(raw_bytes) > max_bytes:
            raise SBeanError(f".sbean size {len(raw_bytes)} bytes exceeds limit {max_bytes}")
        try:
            text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise SBeanError(f"Invalid UTF-8 in .sbean file: {exc}") from exc
        byte_len = len(raw_bytes)
    elif isinstance(raw, str):
        if raw.startswith("\ufeff"):
            raise SBeanError("UTF-8 BOM is forbidden in .sbean files")
        if "\x00" in raw:
            raise SBeanError("NUL byte is forbidden in .sbean files")
        byte_len = len(raw.encode("utf-8"))
        if byte_len > max_bytes:
            raise SBeanError(f".sbean size {byte_len} bytes exceeds limit {max_bytes}")
        text = raw
    else:
        raise SBeanError(f"Expected str or bytes for .sbean input, got {type(raw).__name__}")

    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    lines = normalized.split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    if len(lines) > max_lines:
        raise SBeanError(f".sbean line count {len(lines)} exceeds limit {max_lines}")
    return normalized, byte_len


def _compute_canonical_digest(header: SBeanHeader, body: str) -> str:
    canonical = (
        f"#@sbean version={header.version}\n"
        f"#@kind {header.kind}\n"
        f"#@race {header.race}\n"
        f"#@spec_version {header.spec_version}\n"
        f"#@parent {header.parent if header.parent is not None else 'none'}\n"
        f"{body}"
    )
    if not canonical.endswith("\n"):
        canonical += "\n"
    return sha256_hex(canonical.encode("utf-8"))


def parse_sbean(raw: str | bytes) -> SBeanDocument:
    """Parse and validate the mandatory `#@sbean` v1 header block."""
    normalized, byte_len = _decode_sbean_text(raw)
    all_lines = normalized.split("\n")
    if all_lines and all_lines[-1] == "":
        all_lines = all_lines[:-1]
    if len(all_lines) < len(REQUIRED_HEADER_KEYS) + 1:
        raise SBeanError(".sbean file must include all 5 #@ header lines plus a body")

    seen: dict[str, str] = {}
    for idx in range(len(REQUIRED_HEADER_KEYS)):
        line = all_lines[idx]
        match = _HEADER_LINE_RE.match(line)
        if not match:
            raise SBeanError(
                f"Header line {idx + 1} must be a valid #@ directive, got {line!r}"
            )
        key, val = match.group(1), match.group(2)
        if key not in REQUIRED_HEADER_KEYS:
            raise SBeanError(f"Unknown #@ header directive: {key!r}")
        if key in seen:
            raise SBeanError(f"Duplicate #@ header directive: {key!r}")
        seen[key] = val

    for idx, line in enumerate(
        all_lines[len(REQUIRED_HEADER_KEYS) :], start=len(REQUIRED_HEADER_KEYS) + 1
    ):
        if line.lstrip().startswith("#@"):
            match = _HEADER_LINE_RE.match(line.lstrip())
            if match and match.group(1) in REQUIRED_HEADER_KEYS:
                raise SBeanError(
                    f"Duplicate #@ header directive {match.group(1)!r} at line {idx}"
                )
            raise SBeanError(f"Unexpected #@ directive at line {idx}: {line!r}")

    if seen["sbean"] != f"version={SBEAN_VERSION}":
        raise SBeanError(
            f"Unsupported #@sbean directive {seen['sbean']!r}; expected 'version={SBEAN_VERSION}'"
        )
    kind = seen["kind"]
    if kind not in ALLOWED_KINDS:
        raise SBeanError(f"Invalid #@kind {kind!r}; expected one of {sorted(ALLOWED_KINDS)}")

    race = seen["race"]
    if not _RACE_ID_RE.match(race):
        raise SBeanError(f"Invalid #@race ID {race!r}")

    spec_raw = seen["spec_version"]
    if not _POSITIVE_INT_RE.match(spec_raw):
        raise SBeanError(f"Invalid #@spec_version {spec_raw!r}; expected integer >= 1")
    spec_version = int(spec_raw)

    parent_raw = seen["parent"]
    if parent_raw == "none":
        parent: str | None = None
    else:
        if ".." in parent_raw or not _ENTRY_ID_RE.match(parent_raw):
            raise SBeanError(f"Invalid #@parent entry ID {parent_raw!r}")
        parent = parent_raw

    body = "\n".join(all_lines[len(REQUIRED_HEADER_KEYS) :])
    if not body.strip():
        raise SBeanError(".sbean body must not be empty")
    body_out = body + "\n"
    header = SBeanHeader(
        version=SBEAN_VERSION,
        kind=kind,
        race=race,
        spec_version=spec_version,
        parent=parent,
    )
    return SBeanDocument(
        header=header,
        body=body_out,
        raw_bytes_len=byte_len,
        line_count=len(all_lines),
        sha256=_compute_canonical_digest(header, body_out),
    )


def _scan_forbidden_text(
    text: str, *, allow_range_dotdot: bool, allow_extern_word: bool
) -> None:
    check_text = _RANGE_RE.sub("RANGE_EXPR", text) if allow_range_dotdot else text
    if ".." in check_text:
        raise SBeanError("Path traversal sequence '..' is forbidden in .sbean files")
    for label, pattern in _FORBIDDEN_PATTERNS:
        if pattern.search(text):
            raise SBeanError(f"Forbidden construct rejected by static safety gate: {label}")
    if not allow_extern_word and _FORBIDDEN_EXTERN_RE.search(text):
        raise SBeanError("Forbidden construct rejected by static safety gate: extern")


def _bracket_depth(text: str) -> int:
    depth = 0
    max_seen = 0
    in_str = False
    escaped = False
    for ch in text:
        if in_str:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch in "({[":
            depth += 1
            if depth > max_seen:
                max_seen = depth
        elif ch in ")}]":
            depth -= 1
            if depth < 0:
                raise SBeanError("Unbalanced closing delimiter in .sbean body")
    if depth != 0:
        raise SBeanError("Unbalanced opening delimiter in .sbean body")
    return max_seen


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise SBeanError(f"Duplicate JSON key rejected in capsule_json: {key!r}")
        out[key] = val
    return out


def _reject_non_finite(token: str) -> Any:
    raise SBeanError(f"Non-finite JSON constant rejected in capsule_json: {token!r}")


def _extract_cbean_json_block(body: str) -> tuple[str, str]:
    lines = body.splitlines()
    if not lines or lines[0].strip() != "cbean 1":
        raise SBeanError(".sbean kind=cbean body must begin with 'cbean 1'")
    start_idx = -1
    end_idx = -1
    for i, ln in enumerate(lines):
        if ln.strip() == "capsule_json <<EOF":
            start_idx = i + 1
            break
    if start_idx < 0:
        raise SBeanError("Missing 'capsule_json <<EOF' block in .sbean kind=cbean")
    for j in range(start_idx, len(lines)):
        if lines[j].strip() == "EOF":
            end_idx = j
            break
    if end_idx < 0:
        raise SBeanError("Missing closing 'EOF' for capsule_json block")
    trailing = [ln for ln in lines[end_idx + 1 :] if ln.strip()]
    if trailing:
        raise SBeanError("Unexpected trailing content after capsule_json EOF marker")
    preamble = "\n".join(lines[: start_idx - 1])
    if not any(ln.strip().startswith("capsule ") for ln in lines[: start_idx - 1]):
        raise SBeanError("Missing 'capsule <name>' header in .sbean kind=cbean")
    if not any(ln.strip().startswith("io_sig ") for ln in lines[: start_idx - 1]):
        raise SBeanError("Missing 'io_sig ...' header in .sbean kind=cbean")
    if not any(ln.strip().startswith("state_sig ") for ln in lines[: start_idx - 1]):
        raise SBeanError("Missing 'state_sig ...' header in .sbean kind=cbean")
    return preamble, "\n".join(lines[start_idx:end_idx])


def _require_allowed_keys(
    obj: Any, allowed: frozenset[str], *, context: str
) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping):
        raise SBeanError(f"{context} must be a JSON object")
    unknown = sorted(set(obj.keys()) - allowed)
    if unknown:
        raise SBeanError(f"Disallowed key(s) in {context} (positive allowlist): {unknown}")
    return obj


def _scan_safe_leaf(val: Any, *, depth: int, max_depth: int, path: str, allow_range: bool = False) -> int:
    if depth > max_depth:
        raise SBeanError(
            f"capsule_json nesting depth {depth} exceeds limit {max_depth} at {path}"
        )
    if val is None or isinstance(val, bool):
        return depth
    if isinstance(val, int):
        return depth
    if isinstance(val, float):
        if not math.isfinite(val):
            raise SBeanError(f"Non-finite float rejected at {path}")
        return depth
    if isinstance(val, str):
        _scan_forbidden_text(val, allow_range_dotdot=allow_range, allow_extern_word=False)
        return depth
    if isinstance(val, list):
        if len(val) > MAX_SBEAN_ARRAY_LEN:
            raise SBeanError(
                f"capsule_json array length {len(val)} exceeds limit {MAX_SBEAN_ARRAY_LEN} at {path}"
            )
        best = depth
        for idx, item in enumerate(val):
            best = max(best, _scan_safe_leaf(item, depth=depth + 1, max_depth=max_depth, path=f"{path}[{idx}]"))
        return best
    if isinstance(val, dict):
        best = depth
        for k, v in val.items():
            if not isinstance(k, str):
                raise SBeanError(f"Non-string key rejected at {path}")
            _scan_forbidden_text(k, allow_range_dotdot=False, allow_extern_word=False)
            best = max(best, _scan_safe_leaf(v, depth=depth + 1, max_depth=max_depth, path=f"{path}.{k}"))
        return best
    raise SBeanError(f"Unsupported value type {type(val).__name__} at {path}")


def _validate_capsule_allowlist(data: Mapping[str, Any], *, max_depth: int) -> int:
    """Enforce explicit positive key/value allowlist over `.cbean` capsule_json."""
    _require_allowed_keys(data, _CBEAN_TOP_KEYS, context="capsule_json")
    fmt_val = data["format"] if "format" in data else "cbean"
    ver_val = data.get("version")
    if fmt_val != "cbean" or type(ver_val) is not int or ver_val != 1:
        raise SBeanError("capsule_json must declare format='cbean' and integer version=1")
    if data.get("assumptions", []) != []:
        raise SBeanError("Capsule 'assumptions' must be empty [] in .sbean v1")
    if not isinstance(data.get("name"), str) or not data["name"]:
        raise SBeanError("capsule_json must declare a non-empty string 'name'")
    _scan_forbidden_text(data["name"], allow_range_dotdot=False, allow_extern_word=False)

    depth = 1
    # io_sig
    io_sig = _require_allowed_keys(data.get("io_sig"), _CBEAN_IO_SIG_KEYS, context="io_sig")
    for list_name in ("inputs", "outputs"):
        items = io_sig.get(list_name, [])
        if not isinstance(items, list) or len(items) > MAX_SBEAN_ARRAY_LEN:
            raise SBeanError(f"io_sig.{list_name} must be a bounded list")
        for idx, p in enumerate(items):
            _require_allowed_keys(p, _CBEAN_PARAM_KEYS, context=f"io_sig.{list_name}[{idx}]")
            if "dtype" in p and (not isinstance(p["dtype"], str) or not p["dtype"]):
                raise SBeanError(f"io_sig.{list_name}[{idx}].dtype must be a non-empty string")
            if "shape" in p:
                if not isinstance(p["shape"], list):
                    raise SBeanError(f"io_sig.{list_name}[{idx}].shape must be a list")
                for sd in p["shape"]:
                    if isinstance(sd, bool) or not isinstance(sd, (str, int)):
                        raise SBeanError(f"io_sig.{list_name}[{idx}].shape element must be str or int")
            depth = max(depth, _scan_safe_leaf(p, depth=3, max_depth=max_depth, path=f"$.io_sig.{list_name}[{idx}]"))

    # state_sig
    state_sig = data.get("state_sig", [])
    if not isinstance(state_sig, list) or len(state_sig) > MAX_SBEAN_ARRAY_LEN:
        raise SBeanError("state_sig must be a bounded list")
    for idx, sp in enumerate(state_sig):
        _require_allowed_keys(sp, _CBEAN_STATE_KEYS, context=f"state_sig[{idx}]")
        if "init_kind" in sp:
            if not isinstance(sp["init_kind"], str):
                raise SBeanError(f"state_sig[{idx}].init_kind must be a string")
            if sp["init_kind"].lower() == "custom":
                raise SBeanError(f"Custom state initialiser rejected at state_sig[{idx}]")
        depth = max(depth, _scan_safe_leaf(sp, depth=2, max_depth=max_depth, path=f"$.state_sig[{idx}]"))

    # mut_state
    mut_state = data.get("mut_state", [])
    if not isinstance(mut_state, list) or len(mut_state) > MAX_SBEAN_ARRAY_LEN:
        raise SBeanError("mut_state must be a bounded list")
    for idx, ms in enumerate(mut_state):
        _require_allowed_keys(ms, _CBEAN_MUT_STATE_KEYS, context=f"mut_state[{idx}]")
        if "init_kind" in ms:
            if not isinstance(ms["init_kind"], str):
                raise SBeanError(f"mut_state[{idx}].init_kind must be a string")
            if ms["init_kind"].lower() == "custom":
                raise SBeanError(f"Custom state initialiser rejected at mut_state[{idx}]")
        depth = max(depth, _scan_safe_leaf(ms, depth=2, max_depth=max_depth, path=f"$.mut_state[{idx}]"))

    # dim_args
    depth = max(depth, _scan_safe_leaf(data.get("dim_args", []), depth=1, max_depth=max_depth, path="$.dim_args"))

    # metadata positive allowlist (rejects hooks, externs, oracles, arbitrary keys, null, and type coercion)
    meta = data.get("metadata", {})
    _require_allowed_keys(meta, _CBEAN_ALLOWED_METADATA_KEYS, context="metadata")
    for mk, mv in meta.items():
        if mk == "is_parser_fixture":
            if type(mv) is not bool:
                raise SBeanError("metadata.is_parser_fixture must be a boolean")
        else:
            if not isinstance(mv, str):
                raise SBeanError(f"metadata.{mk} must be a string")
        depth = max(depth, _scan_safe_leaf(mv, depth=2, max_depth=max_depth, path=f"$.metadata.{mk}"))

    # fwd_dag and optional bwd_dag
    def _check_control(ctrl: Any, ctx: str, cur_depth: int) -> int:
        if ctrl is None:
            return cur_depth
        _require_allowed_keys(ctrl, _CBEAN_CONTROL_KEYS, context=ctx)
        if ctrl.get("kind") not in _CBEAN_ALLOWED_CONTROL_KINDS:
            raise SBeanError(f"Disallowed control.kind {ctrl.get('kind')!r} at {ctx}")
        for int_key in ("cond_id", "max_iters", "smem_bytes"):
            if int_key in ctrl:
                _require_strict_int(ctrl[int_key], f"{ctx}.{int_key}", min_val=0)
        if cur_depth > max_depth:
            raise SBeanError(f"Control nesting depth {cur_depth} exceeds limit {max_depth}")
        best = cur_depth
        for child_key in ("first", "second"):
            if ctrl.get(child_key) is not None:
                best = max(best, _check_control(ctrl[child_key], f"{ctx}.{child_key}", cur_depth + 1))
        return best

    def _validate_dag(dag: Any, dag_name: str) -> int:
        nonlocal depth
        _require_allowed_keys(dag, _CBEAN_DAG_KEYS, context=dag_name)
        depth = max(depth, _scan_safe_leaf(dag.get("name", ""), depth=2, max_depth=max_depth, path=f"$.{dag_name}.name"))
        for extra_k in ("extra_io_inputs", "extra_io_outputs"):
            items = dag.get(extra_k, [])
            if not isinstance(items, list):
                raise SBeanError(f"{dag_name}.{extra_k} must be a list")
            for idx, p in enumerate(items):
                _require_allowed_keys(p, _CBEAN_PARAM_KEYS, context=f"{dag_name}.{extra_k}[{idx}]")
                if "dtype" in p and (not isinstance(p["dtype"], str) or not p["dtype"]):
                    raise SBeanError(f"{dag_name}.{extra_k}[{idx}].dtype must be a non-empty string")
                if "shape" in p:
                    if not isinstance(p["shape"], list):
                        raise SBeanError(f"{dag_name}.{extra_k}[{idx}].shape must be a list")
                    for sd in p["shape"]:
                        if isinstance(sd, bool) or not isinstance(sd, (str, int)):
                            raise SBeanError(f"{dag_name}.{extra_k}[{idx}].shape element must be str or int")
                depth = max(depth, _scan_safe_leaf(p, depth=3, max_depth=max_depth, path=f"$.{dag_name}.{extra_k}[{idx}]"))
        inters = dag.get("intermediates", [])
        if not isinstance(inters, list):
            raise SBeanError(f"{dag_name}.intermediates must be a list")
        for idx, buf in enumerate(inters):
            _require_allowed_keys(buf, _CBEAN_INTERMEDIATE_KEYS, context=f"{dag_name}.intermediates[{idx}]")
            if "alignment_bytes" in buf:
                _require_strict_int(buf["alignment_bytes"], f"{dag_name}.intermediates[{idx}].alignment_bytes", min_val=0)
            if "dtype" in buf and (not isinstance(buf["dtype"], str) or not buf["dtype"]):
                raise SBeanError(f"{dag_name}.intermediates[{idx}].dtype must be a non-empty string")
            if "shape" in buf:
                if not isinstance(buf["shape"], list):
                    raise SBeanError(f"{dag_name}.intermediates[{idx}].shape must be a list")
                for sd in buf["shape"]:
                    if isinstance(sd, bool) or not isinstance(sd, (str, int)):
                        raise SBeanError(f"{dag_name}.intermediates[{idx}].shape element must be str or int")
            depth = max(depth, _scan_safe_leaf(buf, depth=3, max_depth=max_depth, path=f"$.{dag_name}.intermediates[{idx}]"))

        stages = dag.get("stages")
        if not isinstance(stages, list) or not stages:
            raise SBeanError(f"Capsule DAG {dag_name!r} must have at least 1 stage")
        for idx, st in enumerate(stages):
            ctx = f"{dag_name}.stages[{idx}]"
            _require_allowed_keys(st, _CBEAN_STAGE_KEYS, context=ctx)
            if st.get("kind") != "gbean_v2":
                raise SBeanError(
                    f"Stage {st.get('stage_id')!r} in {dag_name!r} has forbidden kind {st.get('kind')!r}; "
                    "only 'gbean_v2' stages are allowed in .sbean v1"
                )
            if st.get("extern_kind") is not None:
                raise SBeanError(f"Non-null extern_kind rejected at {ctx}")
            if st.get("extern_desc", {}) != {}:
                raise SBeanError(f"Non-empty extern_desc rejected at {ctx}")
            if st.get("fallback_bean_spec") is not None:
                raise SBeanError(f"fallback_bean_spec rejected at {ctx}")
            if st.get("schedule_ir") is not None:
                raise SBeanError(f"Unreviewed schedule_ir object rejected at {ctx}")
            if "workspace_bytes" in st:
                _require_strict_int(st["workspace_bytes"], f"{ctx}.workspace_bytes", min_val=0)
            if "regs_per_thread_est" in st:
                _require_strict_int(st["regs_per_thread_est"], f"{ctx}.regs_per_thread_est", min_val=0)
            if "smem_bytes_override" in st:
                _require_optional_nonneg_int(st["smem_bytes_override"], f"{ctx}.smem_bytes_override")
            gb_text = st.get("gbean_v2_text")
            if not isinstance(gb_text, str) or not gb_text.strip():
                raise SBeanError(f"Stage {st.get('stage_id')!r} must include non-empty gbean_v2_text")
            _scan_safe_leaf(gb_text, depth=3, max_depth=max_depth, path=f"$.{ctx}.gbean_v2_text", allow_range=True)
            depth = max(depth, _scan_safe_leaf(st.get("inputs", {}), depth=3, max_depth=max_depth, path=f"$.{ctx}.inputs"))
            depth = max(depth, _scan_safe_leaf(st.get("outputs", {}), depth=3, max_depth=max_depth, path=f"$.{ctx}.outputs"))
            depth = max(depth, _scan_safe_leaf(st.get("stage_id", ""), depth=3, max_depth=max_depth, path=f"$.{ctx}.stage_id"))
            depth = max(depth, _scan_safe_leaf(st.get("dim_bindings", {}), depth=3, max_depth=max_depth, path=f"$.{ctx}.dim_bindings"))
            depth = max(depth, _scan_safe_leaf(st.get("grid_dims", []), depth=3, max_depth=max_depth, path=f"$.{ctx}.grid_dims"))
            depth = max(depth, _check_control(st.get("control"), f"{ctx}.control", 4))
            for ly_idx, ly in enumerate(st.get("cute_layouts", [])):
                _require_allowed_keys(ly, _CBEAN_CUTE_LAYOUT_KEYS, context=f"{ctx}.cute_layouts[{ly_idx}]")
                depth = max(depth, _scan_safe_leaf(ly, depth=4, max_depth=max_depth, path=f"$.{ctx}.cute_layouts[{ly_idx}]"))
        return len(stages)

    _validate_dag(data.get("fwd_dag"), "fwd_dag")
    if data.get("bwd_dag") is not None:
        _validate_dag(data["bwd_dag"], "bwd_dag")
    return depth


def _check_dag_acyclic(dag: Mapping[str, Any], *, dag_name: str) -> int:
    stages = dag.get("stages")
    if not isinstance(stages, list) or not stages:
        raise SBeanError(f"Capsule DAG {dag_name!r} must have at least 1 stage")

    stage_ids: set[str] = set()
    producers: dict[str, set[str]] = {}
    consumers: dict[str, set[str]] = {}

    for idx, st in enumerate(stages):
        stage_id = st.get("stage_id")
        if not isinstance(stage_id, str) or not stage_id:
            raise SBeanError(f"Stage {dag_name}[{idx}] missing valid stage_id")
        if stage_id in stage_ids:
            raise SBeanError(f"Duplicate stage_id {stage_id!r} in DAG {dag_name!r}")
        stage_ids.add(stage_id)

        outputs = st.get("outputs", {})
        inputs = st.get("inputs", {})
        if not isinstance(outputs, Mapping) or not isinstance(inputs, Mapping):
            raise SBeanError(f"Stage {stage_id!r} inputs/outputs must be mappings")
        for buf in outputs.values():
            if isinstance(buf, str):
                producers.setdefault(buf, set()).add(stage_id)
        for buf in inputs.values():
            if isinstance(buf, str):
                consumers.setdefault(buf, set()).add(stage_id)

    adj: dict[str, set[str]] = {sid: set() for sid in stage_ids}
    indeg: dict[str, int] = {sid: 0 for sid in stage_ids}

    def _add_edge(src: str, dst: str) -> None:
        if src == dst:
            raise SBeanError(f"Self-cycle detected on stage {src!r} in DAG {dag_name!r}")
        if dst not in adj[src]:
            adj[src].add(dst)
            indeg[dst] += 1

    for buf, prod_set in producers.items():
        for src in prod_set:
            for dst in consumers.get(buf, ()):
                _add_edge(src, dst)

    explicit = dag.get("explicit_edges", [])
    if not isinstance(explicit, list):
        raise SBeanError(f"explicit_edges in {dag_name!r} must be a list")
    for edge in explicit:
        if not isinstance(edge, list) or len(edge) < 2:
            raise SBeanError(f"Malformed explicit edge in {dag_name!r}: {edge!r}")
        src, dst = edge[0], edge[1]
        if src not in stage_ids or dst not in stage_ids:
            raise SBeanError(
                f"Explicit edge ({src!r} -> {dst!r}) references unknown stage in {dag_name!r}"
            )
        _add_edge(src, dst)

    queue = sorted(sid for sid, deg in indeg.items() if deg == 0)
    visited = 0
    while queue:
        cur = queue.pop(0)
        visited += 1
        for nxt in sorted(adj[cur]):
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                queue.append(nxt)
    if visited != len(stage_ids):
        raise SBeanError(f"Cycle detected in capsule DAG {dag_name!r}")

    return len(stages)


def _walk_bean_ast(
    root: Any, *, max_depth: int, max_ast_nodes: int
) -> tuple[int, int]:
    """Audit a bean_ast.BeanProgram against the explicit positive AST allowlist."""
    count = 0
    max_seen = 0

    def _visit(node: Any, depth: int) -> None:
        nonlocal count, max_seen
        if node is None or isinstance(node, (str, int, float, bool, bytes)):
            return
        if depth > max_depth:
            raise SBeanError(f"Bean AST depth {depth} exceeds limit {max_depth}")
        if depth > max_seen:
            max_seen = depth

        cls_name = type(node).__name__
        if cls_name in EXPLICITLY_REJECTED_BEAN_AST_NODES:
            raise SBeanError(f"Forbidden Bean AST node rejected: {cls_name}")

        if is_dataclass(node) and not isinstance(node, type):
            if cls_name not in ALLOWED_BEAN_AST_NODES:
                raise SBeanError(
                    f"AST node {cls_name!r} is not in ALLOWED_BEAN_AST_NODES allowlist"
                )
            count += 1
            if count > max_ast_nodes:
                raise SBeanError(
                    f"Bean AST node count {count} exceeds limit {max_ast_nodes}"
                )
            for f in fields(node):
                _visit(getattr(node, f.name), depth + 1)
            return

        if isinstance(node, (list, tuple)):
            for item in node:
                _visit(item, depth)
            return

        if isinstance(node, dict):
            for val in node.values():
                _visit(val, depth)

    _visit(root, 0)
    return count, max_seen


def _shape_elements_and_bytes(
    shape: Sequence[Any],
    dtype: str,
    dim_bounds: Mapping[str, int],
    unbounded: set[str],
) -> tuple[int | None, int]:
    if not isinstance(dtype, str) or not dtype:
        unbounded.add(f"<invalid_dtype:{dtype!r}>")
        return None, 0
    elems = 1
    for dim in shape:
        if isinstance(dim, bool) or not isinstance(dim, (str, int)):
            unbounded.add(f"<invalid_dim:{dim!r}>")
            return None, 0
        dim_s = str(dim).strip()
        if _INT_LITERAL_RE.match(dim_s):
            val = int(dim_s)
        elif dim_s in dim_bounds:
            val = _require_strict_int(dim_bounds[dim_s], f"symbolic_dim_bounds.{dim_s}", min_val=0)
        else:
            unbounded.add(dim_s)
            return None, 0
        if val < 0:
            unbounded.add(dim_s)
            return None, 0
        elems *= val
    bpe = _DTYPE_BYTES.get(dtype.lower(), 4)
    return elems, elems * bpe


def _resolve_loop_bound(
    bound: Any, dim_bounds: Mapping[str, int], unbounded: set[str]
) -> int | None:
    s = str(bound).strip()
    if _INT_LITERAL_RE.match(s):
        return int(s)
    if s in dim_bounds:
        return _require_strict_int(dim_bounds[s], f"symbolic_dim_bounds.{s}", min_val=0)
    unbounded.add(s)
    return None


def analyze_sbean_resources(
    parsed_or_text: SBeanDocument | str | bytes,
    limits: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Compute static worst-case resource bounds for a `.sbean` v1 document.

    Works both with `bean-lang==0.5.3` installed (exact AST walk) and pure-stdlib
    (regex loop/shape scan). Fails closed on unbounded symbolic loop ranges or
    any exceeded ceiling.
    """
    doc = parsed_or_text if isinstance(parsed_or_text, SBeanDocument) else parse_sbean(parsed_or_text)
    eff = _resolve_limits(
        doc.header.race,
        limits,
        include_contract_case_dims=(doc.header.kind == "cbean"),
    )
    dim_bounds: dict[str, int] = dict(eff.get("symbolic_dim_bounds", {}))
    max_loop_depth = _require_strict_int(
        eff.get("max_loop_nesting_depth", DEFAULT_MAX_LOOP_NESTING_DEPTH),
        "limits.max_loop_nesting_depth",
        min_val=0,
    )
    max_loop_trip = _require_strict_int(eff["max_loop_trip_count"], "limits.max_loop_trip_count", min_val=0)
    max_expanded_ops = _require_strict_int(eff["max_expanded_ops"], "limits.max_expanded_ops", min_val=0)
    max_tensor_elems = _require_strict_int(eff["max_tensor_elements"], "limits.max_tensor_elements", min_val=0)
    max_inter_bytes = _require_strict_int(eff["max_intermediate_bytes"], "limits.max_intermediate_bytes", min_val=0)
    max_code_bytes = _require_strict_int(eff["max_emitted_code_bytes"], "limits.max_emitted_code_bytes", min_val=0)
    max_ast_nodes = _require_strict_int(eff["max_ast_nodes"], "limits.max_ast_nodes", min_val=0)
    max_stages = _require_strict_int(eff["max_capsule_stages"], "limits.max_capsule_stages", min_val=0)

    violations: list[str] = []
    unbounded_symbols: set[str] = set()
    loop_nesting_depth = 0
    max_loop_trip_product: int | None = 1
    estimated_expanded_ops: int | None = 0
    declared_tensor_elems: int | None = 0
    estimated_inter_bytes = 0
    estimated_code_bytes = 0
    ast_node_count: int | None = None
    capsule_stage_count: int | None = None

    if doc.header.kind == "bean":
        parsed_ast = None
        try:
            import bean_ast  # type: ignore[import-not-found]
        except ImportError:
            bean_ast = None

        if bean_ast is not None:
            try:
                parsed_ast = bean_ast.parse_bean_source(doc.body)
            except Exception as exc:
                violations.append(f"bean_ast parse failed during resource analysis: {exc}")

        if parsed_ast is not None:
            # Count AST nodes cleanly (without raising inside resource analyzer).
            n_count = 0

            def _count_nodes(n: Any) -> None:
                nonlocal n_count
                if n is None or isinstance(n, (str, int, float, bool, bytes)):
                    return
                if is_dataclass(n) and not isinstance(n, type):
                    n_count += 1
                    for f in fields(n):
                        _count_nodes(getattr(n, f.name))
                elif isinstance(n, (list, tuple)):
                    for it in n:
                        _count_nodes(it)
                elif isinstance(n, dict):
                    for v in n.values():
                        _count_nodes(v)

            _count_nodes(parsed_ast)
            ast_node_count = n_count
            if ast_node_count > max_ast_nodes:
                violations.append(
                    f"AST node count {ast_node_count} exceeds max_ast_nodes={max_ast_nodes}"
                )

            # Tensor elements across inputs, outputs, and states.
            total_elems = 0
            tensor_ok = True
            for p in (*parsed_ast.inputs, *parsed_ast.outputs, *parsed_ast.states):
                e, b = _shape_elements_and_bytes(p.shape, p.dtype, dim_bounds, unbounded_symbols)
                if e is None:
                    tensor_ok = False
                else:
                    total_elems += e
                    if getattr(p, "is_state", False):
                        estimated_inter_bytes += b
            declared_tensor_elems = total_elems if tensor_ok else None

            # Exact worst-case nested loop trip product and expanded op estimate.
            total_ops = 0
            ops_ok = True
            best_trip: int | None = 1
            best_depth = 0

            def _walk_stmt_or_expr(node: Any, cur_depth: int, cur_mult: int | None) -> None:
                nonlocal total_ops, ops_ok, best_trip, best_depth
                if node is None or isinstance(node, (str, int, float, bool, bytes)):
                    return
                cls_name = type(node).__name__
                if cls_name in ("ParStmt", "ForStmt", "TileFoldExpr", "ScanFoldExpr"):
                    new_depth = cur_depth + 1
                    if new_depth > best_depth:
                        best_depth = new_depth
                    trip = _resolve_loop_bound(node.bound, dim_bounds, unbounded_symbols)
                    new_mult = None if (trip is None or cur_mult is None) else cur_mult * trip
                    if new_mult is None:
                        best_trip = None
                    elif best_trip is not None and new_mult > best_trip:
                        best_trip = new_mult
                    body_items = node.body if hasattr(node, "body") else node.body_stmts
                    for item in body_items:
                        _walk_stmt_or_expr(item, new_depth, new_mult)
                    if hasattr(node, "result"):
                        _walk_stmt_or_expr(node.result, new_depth, new_mult)
                    return

                if cls_name in ("BinOp", "UnaryOp", "StoreStmt", "LetStmt", "ContractExpr", "ContractSp24Expr", "OuterExpr", "MaskExpr", "ClampExpr"):
                    if cur_mult is None:
                        ops_ok = False
                    else:
                        total_ops += cur_mult

                if is_dataclass(node) and not isinstance(node, type):
                    for f in fields(node):
                        _walk_stmt_or_expr(getattr(node, f.name), cur_depth, cur_mult)
                elif isinstance(node, (list, tuple)):
                    for it in node:
                        _walk_stmt_or_expr(it, cur_depth, cur_mult)

            for stmt in parsed_ast.body:
                _walk_stmt_or_expr(stmt, 0, 1)

            loop_nesting_depth = best_depth
            max_loop_trip_product = best_trip
            estimated_expanded_ops = total_ops if ops_ok else None
            estimated_code_bytes = ast_node_count * 128 + len(doc.body.encode("utf-8"))
        else:
            # Pure-stdlib fallback loop & shape scan (runs on CI without bean-lang).
            total_elems = 0
            tensor_ok = True
            for _, dtype, raw_dims in _PARAM_DECL_RE.findall(doc.body):
                dims = [d.strip() for d in raw_dims.split(",") if d.strip()]
                e, _ = _shape_elements_and_bytes(dims, dtype, dim_bounds, unbounded_symbols)
                if e is None:
                    tensor_ok = False
                else:
                    total_elems += e
            declared_tensor_elems = total_elems if tensor_ok else None

            brace_depth = 0
            loop_stack: list[tuple[int, int | None]] = []
            best_depth = 0
            best_trip = 1
            total_ops = 0
            ops_ok = True
            for ln in doc.body.splitlines():
                lm = _LOOP_HEADER_RE.search(ln)
                if lm:
                    trip = _resolve_loop_bound(lm.group(2), dim_bounds, unbounded_symbols)
                    loop_stack.append((brace_depth + 1, trip))
                    if len(loop_stack) > best_depth:
                        best_depth = len(loop_stack)
                    prod: int | None = 1
                    for _, tv in loop_stack:
                        prod = None if (tv is None or prod is None) else prod * tv
                    if prod is None:
                        best_trip = None
                    elif best_trip is not None and prod > best_trip:
                        best_trip = prod
                elif any(tok in ln for tok in ("let ", ":=", "+", "-", "*")):
                    prod = 1
                    for _, tv in loop_stack:
                        prod = None if (tv is None or prod is None) else prod * tv
                    if prod is None:
                        ops_ok = False
                    else:
                        total_ops += prod
                brace_depth += ln.count("{") - ln.count("}")
                while loop_stack and brace_depth < loop_stack[-1][0]:
                    loop_stack.pop()

            loop_nesting_depth = best_depth
            max_loop_trip_product = best_trip
            estimated_expanded_ops = total_ops if ops_ok else None
            non_empty = len([ln for ln in doc.body.splitlines() if ln.strip()])
            estimated_code_bytes = non_empty * 512 + len(doc.body.encode("utf-8"))
    else:
        # kind == "cbean"
        _, json_text = _extract_cbean_json_block(doc.body)
        data = json.loads(
            json_text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_non_finite,
        )
        total_elems = 0
        tensor_ok = True
        io_sig = data.get("io_sig", {})
        for p in (*io_sig.get("inputs", ()), *io_sig.get("outputs", ())):
            e, _ = _shape_elements_and_bytes(p.get("shape", ()), str(p.get("dtype", "f32")), dim_bounds, unbounded_symbols)
            if e is None:
                tensor_ok = False
            else:
                total_elems += e
        stage_count = 0
        gbean_bytes = 0
        for dag_key in ("fwd_dag", "bwd_dag"):
            dag = data.get(dag_key)
            if not isinstance(dag, Mapping):
                continue
            for buf in dag.get("intermediates", ()):
                e, b = _shape_elements_and_bytes(buf.get("shape", ()), str(buf.get("dtype", "f32")), dim_bounds, unbounded_symbols)
                if e is None:
                    tensor_ok = False
                else:
                    total_elems += e
                    estimated_inter_bytes += b
            for st in dag.get("stages", ()):
                stage_count += 1
                ws_raw = st["workspace_bytes"] if "workspace_bytes" in st else 0
                estimated_inter_bytes += _require_strict_int(
                    ws_raw, f"{dag_key}.stage.workspace_bytes", min_val=0
                )
                if "smem_bytes_override" in st and st["smem_bytes_override"] is not None:
                    estimated_inter_bytes += _require_strict_int(
                        st["smem_bytes_override"], f"{dag_key}.stage.smem_bytes_override", min_val=0
                    )
                gb_raw = st.get("gbean_v2_text", "")
                if not isinstance(gb_raw, str):
                    raise SBeanError(f"{dag_key}.stage.gbean_v2_text must be a string")
                gbean_bytes += len(gb_raw.encode("utf-8"))
        capsule_stage_count = stage_count
        declared_tensor_elems = total_elems if tensor_ok else None
        estimated_expanded_ops = stage_count * 64
        estimated_code_bytes = gbean_bytes * 8 + stage_count * 4096
        if capsule_stage_count > max_stages:
            violations.append(
                f"Capsule stage count {capsule_stage_count} exceeds max_capsule_stages={max_stages}"
            )

    if unbounded_symbols:
        violations.append(
            f"Unbounded symbolic dimension(s)/loop bound(s): {sorted(unbounded_symbols)}"
        )
    if loop_nesting_depth > max_loop_depth:
        violations.append(
            f"Loop nesting depth {loop_nesting_depth} exceeds max_loop_nesting_depth={max_loop_depth}"
        )
    if max_loop_trip_product is not None and max_loop_trip_product > max_loop_trip:
        violations.append(
            f"Worst-case loop trip product {max_loop_trip_product} exceeds max_loop_trip_count={max_loop_trip}"
        )
    if estimated_expanded_ops is not None and estimated_expanded_ops > max_expanded_ops:
        violations.append(
            f"Estimated expanded ops {estimated_expanded_ops} exceeds max_expanded_ops={max_expanded_ops}"
        )
    if declared_tensor_elems is not None and declared_tensor_elems > max_tensor_elems:
        violations.append(
            f"Declared tensor elements {declared_tensor_elems} exceeds max_tensor_elements={max_tensor_elems}"
        )
    if estimated_inter_bytes > max_inter_bytes:
        violations.append(
            f"Estimated intermediate bytes {estimated_inter_bytes} exceeds max_intermediate_bytes={max_inter_bytes}"
        )
    if estimated_code_bytes > max_code_bytes:
        violations.append(
            f"Estimated emitted code bytes {estimated_code_bytes} exceeds max_emitted_code_bytes={max_code_bytes}"
        )

    return {
        "within_limits": len(violations) == 0,
        "kind": doc.header.kind,
        "race": doc.header.race,
        "loop_nesting_depth": loop_nesting_depth,
        "max_loop_trip_product": max_loop_trip_product,
        "unbounded_symbols": sorted(unbounded_symbols),
        "estimated_expanded_ops": estimated_expanded_ops,
        "declared_tensor_elements": declared_tensor_elems,
        "estimated_intermediate_bytes": estimated_inter_bytes,
        "estimated_emitted_code_bytes": estimated_code_bytes,
        "ast_node_count": ast_node_count,
        "capsule_stage_count": capsule_stage_count,
        "limits_used": {
            "max_loop_nesting_depth": max_loop_depth,
            "max_loop_trip_count": max_loop_trip,
            "max_expanded_ops": max_expanded_ops,
            "max_tensor_elements": max_tensor_elems,
            "max_intermediate_bytes": max_inter_bytes,
            "max_emitted_code_bytes": max_code_bytes,
            "max_ast_nodes": max_ast_nodes,
            "max_capsule_stages": max_stages,
            "symbolic_dim_bounds": dim_bounds,
        },
        "violations": violations,
    }


def _validate_bean_kind(
    doc: SBeanDocument, eff_limits: Mapping[str, Any]
) -> SBeanValidationResult:
    max_depth = _require_strict_int(eff_limits["max_nesting_depth"], "limits.max_nesting_depth", min_val=0)
    max_ast_nodes = _require_strict_int(eff_limits["max_ast_nodes"], "limits.max_ast_nodes", min_val=0)
    _scan_forbidden_text(doc.body, allow_range_dotdot=True, allow_extern_word=False)
    delim_depth = _bracket_depth(doc.body)
    if delim_depth > max_depth:
        raise SBeanError(f".sbean delimiter nesting depth {delim_depth} exceeds limit {max_depth}")
    if not _BEAN_DECL_RE.search(doc.body):
        raise SBeanError(".sbean kind=bean body must declare a 'bean <name>(...)' program")

    bean_lang_checked = False
    ast_node_count: int | None = None
    observed_depth = delim_depth

    try:
        import bean_ast  # type: ignore[import-not-found]
        import bean_typecheck  # type: ignore[import-not-found]
    except ImportError:
        bean_ast = None
        bean_typecheck = None

    if bean_ast is not None and bean_typecheck is not None:
        try:
            prog = bean_ast.parse_bean_source(doc.body)
            bean_typecheck.typecheck_program(prog)
        except Exception as exc:
            raise SBeanError(f"bean-lang parse/typecheck failed: {type(exc).__name__}: {exc}") from exc
        if getattr(prog, "oracles", ()):
            raise SBeanError("Bean program declares forbidden oracle(s)")
        if getattr(prog, "assumptions", ()):
            raise SBeanError("Bean program declares forbidden assume clause(s)")
        ast_node_count, ast_depth = _walk_bean_ast(
            prog, max_depth=max_depth, max_ast_nodes=max_ast_nodes
        )
        observed_depth = max(observed_depth, ast_depth)
        bean_lang_checked = True

    res_report = analyze_sbean_resources(doc, limits=eff_limits)
    if res_report.get("within_limits") is not True:
        raise SBeanError(
            "Resource bounds exceeded: " + "; ".join(res_report.get("violations", ()))
        )

    return SBeanValidationResult(
        valid=True,
        kind=doc.header.kind,
        race=doc.header.race,
        spec_version=doc.header.spec_version,
        parent=doc.header.parent,
        sha256=doc.sha256,
        bean_lang_checked=bean_lang_checked,
        ast_node_count=ast_node_count,
        max_depth=observed_depth,
        stage_count=None,
        has_bwd_dag=None,
        proof_verified=False,
        compilation_is_proof=False,
        reason=(
            "Valid .sbean v1 (bean) — static safety, positive AST allowlist, resource bounds, and bean-lang typecheck passed (NOT a proof)"
            if bean_lang_checked
            else "Valid .sbean v1 (bean) — pure-stdlib static safety and resource bounds passed; bean-lang absent (NOT a proof)"
        ),
        header=doc.header.to_dict(),
        resource_analysis=res_report,
    )


def _validate_cbean_kind(
    doc: SBeanDocument,
    contract: Mapping[str, Any],
    eff_limits: Mapping[str, Any],
) -> SBeanValidationResult:
    max_depth = _require_strict_int(eff_limits["max_nesting_depth"], "limits.max_nesting_depth", min_val=0)
    max_stages = _require_strict_int(eff_limits["max_capsule_stages"], "limits.max_capsule_stages", min_val=0)
    preamble, json_text = _extract_cbean_json_block(doc.body)
    _scan_forbidden_text(preamble, allow_range_dotdot=False, allow_extern_word=False)

    raw_depth = _bracket_depth(json_text)
    if raw_depth > max_depth:
        raise SBeanError(f"capsule_json delimiter depth {raw_depth} exceeds limit {max_depth}")

    try:
        data = json.loads(
            json_text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_non_finite,
        )
    except SBeanError:
        raise
    except json.JSONDecodeError as exc:
        raise SBeanError(f"Invalid JSON in capsule_json: {exc}") from exc

    if not isinstance(data, dict):
        raise SBeanError("capsule_json root must be a JSON object")

    allow_depth = _validate_capsule_allowlist(data, max_depth=max_depth)
    observed_depth = max(raw_depth, allow_depth)

    fwd_stages = _check_dag_acyclic(data["fwd_dag"], dag_name="fwd_dag")
    has_bwd = data.get("bwd_dag") is not None
    bwd_stages = _check_dag_acyclic(data["bwd_dag"], dag_name="bwd_dag") if has_bwd else 0
    total_stages = fwd_stages + bwd_stages
    if total_stages > max_stages:
        raise SBeanError(f"Capsule stage count {total_stages} exceeds limit {max_stages}")

    req_bwd = contract.get("requires_backward")
    if type(req_bwd) is not bool:
        raise SBeanError(
            f"Contract for {doc.header.race!r} has invalid non-boolean requires_backward={req_bwd!r}; failing closed"
        )
    if req_bwd and not has_bwd:
        raise SBeanError(
            f"Training race {doc.header.race} requires a non-empty bwd_dag in .sbean kind=cbean "
            "(per authoritative challenges.contracts)"
        )

    bean_lang_checked = False
    try:
        import bean_cbean  # type: ignore[import-not-found]
    except ImportError:
        bean_cbean = None

    if bean_cbean is not None:
        try:
            capsule = bean_cbean.parse_cbean_text(doc.body)
        except Exception as exc:
            raise SBeanError(f"bean_cbean.parse_cbean_text failed: {type(exc).__name__}: {exc}") from exc
        if getattr(capsule, "assumptions", ()):
            raise SBeanError("Parsed CBeanCapsule has forbidden non-empty assumptions")
        if getattr(capsule, "metadata", {}):
            _require_allowed_keys(capsule.metadata, _CBEAN_ALLOWED_METADATA_KEYS, context="capsule.metadata")
        for sp in getattr(capsule, "state_sig", ()):
            if str(getattr(sp, "init_kind", "")).lower() == "custom":
                raise SBeanError(f"Capsule state_sig param {sp.name!r} uses forbidden init_kind='custom'")
        dags_to_check = [("fwd_dag", capsule.fwd_dag)]
        if capsule.bwd_dag is not None:
            dags_to_check.append(("bwd_dag", capsule.bwd_dag))
        parsed_total = 0
        for dag_label, dag_obj in dags_to_check:
            for st in dag_obj.stages:
                parsed_total += 1
                if type(st).__name__ == "MegaExternNode" or st.kind != "gbean_v2":
                    raise SBeanError(f"Forbidden non-gbean_v2 stage {st.stage_id!r} in {dag_label}")
                if st.extern_kind is not None or st.extern_desc:
                    raise SBeanError(f"Forbidden extern metadata on stage {st.stage_id!r}")
                gb = st.gbean_v2
                if gb is None or gb.version != 2:
                    raise SBeanError(f"Stage {st.stage_id!r} missing valid gbean_v2 leaf")
                if getattr(gb, "oracles", ()):
                    raise SBeanError(f"Stage {st.stage_id!r} gbean_v2 contains forbidden oracle(s)")
                if getattr(gb, "assumptions", ()):
                    raise SBeanError(f"Stage {st.stage_id!r} gbean_v2 contains forbidden assumption(s)")
        if parsed_total > max_stages:
            raise SBeanError(f"Parsed capsule stage count {parsed_total} exceeds limit {max_stages}")
        if req_bwd and capsule.bwd_dag is None:
            raise SBeanError(f"Training race {doc.header.race} requires a non-empty bwd_dag")
        bean_lang_checked = True

    res_report = analyze_sbean_resources(doc, limits=eff_limits)
    if res_report.get("within_limits") is not True:
        raise SBeanError(
            "Resource bounds exceeded: " + "; ".join(res_report.get("violations", ()))
        )

    return SBeanValidationResult(
        valid=True,
        kind=doc.header.kind,
        race=doc.header.race,
        spec_version=doc.header.spec_version,
        parent=doc.header.parent,
        sha256=doc.sha256,
        bean_lang_checked=bean_lang_checked,
        ast_node_count=None,
        max_depth=observed_depth,
        stage_count=total_stages,
        has_bwd_dag=has_bwd,
        proof_verified=False,
        compilation_is_proof=False,
        reason=(
            "Valid .sbean v1 (cbean) — static safety, positive capsule allowlist, resource bounds, and bean_cbean audit passed (NOT a proof)"
            if bean_lang_checked
            else "Valid .sbean v1 (cbean) — pure-stdlib static safety, allowlist, and resource bounds passed; bean-lang absent (NOT a proof)"
        ),
        header=doc.header.to_dict(),
        resource_analysis=res_report,
    )


def validate_sbean(
    raw: str | bytes,
    *,
    limits: Mapping[str, Any] | None = None,
) -> SBeanValidationResult:
    """Parse and run static safety, authoritative contract, positive allowlist, and resource gates."""
    doc = parse_sbean(raw)
    contract = _get_contract_for_race(doc.header.race)
    accepted_raw = contract.get("accepted_kinds")
    if not isinstance(accepted_raw, (list, tuple)) or not all(isinstance(k, str) for k in accepted_raw):
        raise SBeanError(
            f"Contract for {doc.header.race!r} has invalid accepted_kinds={accepted_raw!r}; failing closed"
        )
    accepted_kinds = list(accepted_raw)
    if doc.header.kind not in accepted_kinds:
        raise SBeanError(
            f"Race {doc.header.race!r} does not accept #@kind {doc.header.kind!r}; "
            f"accepted_kinds={accepted_kinds}"
        )
    eff_limits = _resolve_limits(
        doc.header.race,
        limits,
        include_contract_case_dims=(doc.header.kind == "cbean"),
    )
    if doc.header.kind == "bean":
        return _validate_bean_kind(doc, eff_limits)
    return _validate_cbean_kind(doc, contract, eff_limits)


def canonical_sbean_sha256(raw_or_doc: str | bytes | SBeanDocument) -> str:
    """Return canonical SHA-256 digest of a parsed or raw `.sbean` v1 document."""
    doc = raw_or_doc if isinstance(raw_or_doc, SBeanDocument) else parse_sbean(raw_or_doc)
    return doc.sha256


def _check_elan_toolchain_installed(toolchain: str) -> bool:
    elan = shutil.which("elan")
    if not elan:
        return False
    try:
        proc = subprocess.run(
            [elan, "toolchain", "list"],
            capture_output=True,
            text=True,
            timeout=5.0,
            check=False,
            shell=False,
        )
    except (OSError, subprocess.SubprocessError):
        return False
    if proc.returncode != 0:
        return False
    for line in proc.stdout.splitlines():
        token = line.strip().split()[0] if line.strip() else ""
        if token == toolchain:
            return True
    return False


def _resolve_bean_lean_dir(explicit: str | Path | None) -> Path | None:
    if explicit is not None:
        cand = Path(explicit).expanduser()
        has_lake = (cand / "lakefile.lean").is_file() or (cand / "lakefile.toml").is_file()
        return cand.resolve() if (has_lake and (cand / "Bean" / "Verified").is_dir()) else None
    candidates: list[Path] = []
    env_dir = os.environ.get("BEAN_LEAN_DIR")
    if env_dir:
        candidates.append(Path(env_dir).expanduser())
    candidates.append(DEFAULT_BEAN_LEAN_CACHE_DIR)
    for cand in candidates:
        has_lake = (cand / "lakefile.lean").is_file() or (cand / "lakefile.toml").is_file()
        if has_lake and (cand / "Bean" / "Verified").is_dir():
            return cand.resolve()
    return None


def _make_rlimit_preexec(timeout_s: int) -> Any:
    def _apply() -> None:
        cpu_cap = max(1, int(timeout_s))
        # Enforce CPU time and output file size via POSIX rlimits plus subprocess wall-clock timeout.
        # RLIMIT_NPROC (per-UID on Linux) and RLIMIT_AS/RLIMIT_DATA (multi-GB virtual arenas reserved
        # by Lean 4 worker threads) trigger spurious EAGAIN on spawn; production workers must enforce
        # memory and PID caps via cgroups/container isolation.
        for res_name, soft, hard in (
            ("RLIMIT_CPU", cpu_cap, cpu_cap + 2),
            ("RLIMIT_FSIZE", 64 * 1024 * 1024, 64 * 1024 * 1024),
        ):
            res_id = getattr(resource, res_name, None)
            if res_id is None:
                continue
            try:
                resource.setrlimit(res_id, (soft, hard))
            except (ValueError, OSError):
                # Container/host policies may forbid raising/setting specific rlimits.
                pass

    return _apply


_ISOLATED_WORKER_CODE = r"""
import json, sys, pathlib
payload = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
kind = payload["kind"]
body = payload["body"]
sbean_sha = payload["sha256"]
timeout_s = int(payload["timeout_s"])
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}

try:
    if kind == "bean":
        import bean_ast, bean_typecheck, bean_lower, bean_emit, bean_verify_strict
        prog = bean_ast.parse_bean_source(body)
        tp = bean_typecheck.typecheck_program(prog)
        km = bean_lower.lower_typed_program(tp, "cpu", {}, [])
        cpu_code = bean_emit.emit_cpu(km, prog.name)
        if any(type(s).__name__ == "ParStmt" for s in prog.body):
            vr = bean_verify_strict.verify_ml_strict(
                prog, km, cpu_code, kernel_name=prog.name, hw_contract="cpu", timeout_s=timeout_s
            )
        else:
            vr = bean_verify_strict.verify_alg_src_strict(
                prog, km, cpu_code, kernel_name=prog.name, hw_contract="cpu", timeout_s=timeout_s
            )
        axioms = sorted(str(a) for a in (getattr(vr, "axioms", None) or ()))
        axioms_ok = set(axioms).issubset(allowed_axioms) and ("sorryAx" not in axioms)
        out = {
            "ok": (vr.ok is True) and axioms_ok,
            "sbean_sha256": sbean_sha,
            "mode": str(vr.mode),
            "theorem_name": getattr(vr, "theorem_name", None),
            "axioms": axioms,
            "error": getattr(vr, "error", None),
            "scope": getattr(vr, "scope", None),
        }
    else:
        import bean_cbean
        cap = bean_cbean.parse_cbean_text(body)
        dims = {str(d): 16 for d in cap.inferred_dim_args()}
        rep = bean_cbean.verify_cbean_strict(
            cap, dims, verify_lean=True, verify_hybrid_plan=True, verify_leaves_strict_v1=True
        )
        out = {
            "ok": (rep.passed is True) and (rep.lean_verified is True) and (not rep.errors),
            "sbean_sha256": sbean_sha,
            "mode": "cbean_strict_v1",
            "theorem_name": getattr(rep, "cert_tier", None),
            "axioms": [],
            "error": "; ".join(str(e) for e in (rep.errors or ())) or None,
            "scope": "cbean capsule strict verification",
        }
except Exception as exc:
    out = {
        "ok": False,
        "sbean_sha256": sbean_sha,
        "mode": kind,
        "theorem_name": None,
        "axioms": [],
        "error": f"{type(exc).__name__}: {exc}",
        "scope": None,
    }

sys.stdout.write(json.dumps(out, sort_keys=True))
sys.exit(0 if out["ok"] else 1)
"""


def verify_sbean_strict(
    raw_or_doc: str | bytes | SBeanDocument,
    *,
    bean_lean_dir: str | Path | None = None,
    lean_toolchain: str = PINNED_BEAN_LEAN_TOOLCHAIN,
    timeout_s: int = 30,
    beanc_path: str | None = None,
    lean_path: str | None = None,
    pins_path: Path | None = None,
    limits: Mapping[str, Any] | None = None,
    require_hard_isolation: bool | None = None,
    require_cgroup_limits: bool | None = None,
    isolation_policy: Any | None = None,
) -> dict[str, Any]:
    """Run pinned Bean strict_v1 verification in an isolated subprocess, failing closed.

    Returns:
    - `status="failed"` if static safety, allowlist, resource bounds, or strict verification fails.
    - `status="unavailable"` if `bean-lang==0.5.3`, the pinned Lean toolchain
      (`leanprover/lean4:v4.36.0`), or the pinned Bean `lean/` workspace is absent.
    - `status="verified"` ONLY on genuine exit-0 strict verification bound to the
      exact canonical `sbean_sha256` with allowed core axioms only.
    """
    if type(timeout_s) is not int or timeout_s < 1:
        raise ValueError(f"timeout_s must be an integer >= 1, got {timeout_s!r}")
    if require_hard_isolation is not None and type(require_hard_isolation) is not bool:
        raise ValueError(f"require_hard_isolation must be a bool or None, got {require_hard_isolation!r}")
    if require_cgroup_limits is not None and type(require_cgroup_limits) is not bool:
        raise ValueError(f"require_cgroup_limits must be a bool or None, got {require_cgroup_limits!r}")
    doc = raw_or_doc if isinstance(raw_or_doc, SBeanDocument) else parse_sbean(raw_or_doc)
    reconstructed = (
        f"#@sbean version={doc.header.version}\n"
        f"#@kind {doc.header.kind}\n"
        f"#@race {doc.header.race}\n"
        f"#@spec_version {doc.header.spec_version}\n"
        f"#@parent {doc.header.parent if doc.header.parent is not None else 'none'}\n"
        f"{doc.body}"
    )
    pins = load_upstream_pins(pins_path)
    strict_mode = str(pins["bean"]["verifier_mode"])
    pinned_lean = str(pins["bean"]["required_lean_version"])

    try:
        validation = validate_sbean(reconstructed, limits=limits)
    except SBeanError as exc:
        return {
            "status": "failed",
            "verified": False,
            "downgraded": False,
            "strict_mode": strict_mode,
            "proof_verified": False,
            "compilation_is_proof": False,
            "sbean_valid": False,
            "sbean_kind": doc.header.kind,
            "sbean_sha256": doc.sha256,
            "bean_version": None,
            "beanc_installed": False,
            "observed_lean_version": None,
            "pinned_lean_version": pinned_lean,
            "lean_version_mismatch": False,
            "lean_workspace_present": False,
            "reason": str(exc),
        }

    from security import sandbox as rtz_sandbox

    if isolation_policy is not None:
        eff_policy: rtz_sandbox.IsolationPolicy | None = isolation_policy
        for attr in (
            "require_hard_isolation",
            "require_network_isolation",
            "require_fs_isolation",
            "require_cgroup_limits",
        ):
            val = getattr(eff_policy, attr, None)
            if type(val) is not bool:
                raise ValueError(f"isolation_policy.{attr} must be a bool, got {val!r}")
        eff_isolation = (
            eff_policy.require_hard_isolation
            or eff_policy.require_network_isolation
            or eff_policy.require_fs_isolation
        )
        eff_cgroup = eff_policy.require_cgroup_limits
    else:
        eff_isolation = (
            rtz_sandbox.is_production_isolation_required()
            if require_hard_isolation is None
            else bool(require_hard_isolation)
        )
        eff_cgroup = (
            rtz_sandbox.is_production_isolation_required()
            if require_cgroup_limits is None
            else bool(require_cgroup_limits)
        )
        if eff_isolation and eff_cgroup:
            eff_policy = rtz_sandbox.production_isolation_policy(
                wall_timeout_seconds=max(1, int(timeout_s)),
                cpu_seconds=max(1, int(timeout_s)),
            )
        elif eff_isolation or eff_cgroup:
            eff_policy = rtz_sandbox.development_isolation_policy(
                require_hard_isolation=eff_isolation,
                require_network_isolation=eff_isolation,
                require_fs_isolation=eff_isolation,
                require_cgroup_limits=eff_cgroup,
                wall_timeout_seconds=max(1, int(timeout_s)),
                cpu_seconds=max(1, int(timeout_s)),
            )
        else:
            eff_policy = None

    iso_receipt = rtz_sandbox.evaluate_isolation_policy(eff_policy)
    iso_dict = iso_receipt.to_dict()

    if eff_isolation or eff_cgroup:
        if iso_receipt.sandbox_status == "unavailable":
            return {
                "status": "unavailable",
                "verified": False,
                "downgraded": False,
                "strict_mode": strict_mode,
                "proof_verified": False,
                "compilation_is_proof": False,
                "sbean_valid": validation.valid,
                "sbean_kind": validation.kind,
                "sbean_sha256": validation.sha256,
                "bean_version": None,
                "beanc_installed": False,
                "observed_lean_version": None,
                "pinned_lean_version": pinned_lean,
                "lean_version_mismatch": False,
                "lean_workspace_present": False,
                "missing_preconditions": [iso_receipt.reason or "sandbox_unavailable"],
                "isolation_receipt": iso_dict,
                "reason": f"sandbox_unavailable: {iso_receipt.reason}",
            }

    probe = probe_host_toolchain(
        beanc_path=beanc_path,
        lean_path=lean_path,
        pins_path=pins_path,
    )
    try:
        installed_pypi = importlib.metadata.version("bean-lang")
    except importlib.metadata.PackageNotFoundError:
        installed_pypi = None

    resolved_lean_dir = _resolve_bean_lean_dir(bean_lean_dir)
    toolchain_ready = _check_elan_toolchain_installed(lean_toolchain)

    missing: list[str] = []
    if installed_pypi != PINNED_BEAN_PYPI_VERSION:
        missing.append(
            f"bean-lang=={PINNED_BEAN_PYPI_VERSION} (observed={installed_pypi!r})"
        )
    if probe.get("beanc_available") is not True:
        missing.append("beanc CLI binary")
    if not toolchain_ready:
        missing.append(f"elan toolchain {lean_toolchain}")
    if resolved_lean_dir is None:
        missing.append(
            f"pinned Bean lean/ workspace (BEAN_LEAN_DIR or {DEFAULT_BEAN_LEAN_CACHE_DIR})"
        )

    if missing:
        return {
            "status": "unavailable",
            "verified": False,
            "downgraded": False,
            "strict_mode": strict_mode,
            "proof_verified": False,
            "compilation_is_proof": False,
            "sbean_valid": validation.valid,
            "sbean_kind": validation.kind,
            "sbean_sha256": validation.sha256,
            "bean_version": probe["bean_version"],
            "beanc_installed": probe.get("beanc_available") is True,
            "observed_lean_version": probe["lean_version"],
            "pinned_lean_version": pinned_lean,
            "lean_version_mismatch": probe.get("lean_version_mismatch") is True,
            "lean_workspace_present": resolved_lean_dir is not None,
            "lean_toolchain_ready": toolchain_ready,
            "missing_preconditions": missing,
            "isolation_receipt": iso_dict,
            "reason": "Strict Bean verification unavailable — missing: " + ", ".join(missing),
        }

    assert resolved_lean_dir is not None
    req_json = json.dumps(
        {
            "kind": doc.header.kind,
            "body": doc.body,
            "sha256": doc.sha256,
            "timeout_s": int(timeout_s),
        }
    )
    if eff_isolation or eff_cgroup:
        assert eff_policy is not None
        tc_dir_name = lean_toolchain.replace("/", "--").replace(":", "---")
        elan_tc_dir = (Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan"))) / "toolchains" / tc_dir_name).resolve()
        sb = rtz_sandbox.run_isolated_cpu_command(
            [sys.executable, "-I", "-c", _ISOLATED_WORKER_CODE, "/work/request.json"],
            workdir_files={"request.json": req_json},
            isolation_policy=eff_policy,
            trusted_toolchain_binds=(
                (str(elan_tc_dir), "/opt/rtz-lean"),
                (str(resolved_lean_dir.resolve()), "/opt/rtz-bean-lean"),
            ),
            extra_env={
                "ELAN_TOOLCHAIN": lean_toolchain,
                "BEAN_LEAN_DIR": "/opt/rtz-bean-lean",
                "TMPDIR": "/tmp",
            },
        )
        if sb.isolation_receipt is not None:
            iso_dict = sb.isolation_receipt.to_dict()
        if sb.status == "unavailable":
            return {
                "status": "unavailable",
                "verified": False,
                "downgraded": False,
                "strict_mode": strict_mode,
                "proof_verified": False,
                "compilation_is_proof": False,
                "sbean_valid": True,
                "sbean_kind": validation.kind,
                "sbean_sha256": validation.sha256,
                "bean_version": probe["bean_version"],
                "beanc_installed": True,
                "observed_lean_version": lean_toolchain,
                "pinned_lean_version": pinned_lean,
                "lean_version_mismatch": False,
                "lean_workspace_present": True,
                "isolation_receipt": iso_dict,
                "reason": f"sandbox_unavailable: {sb.reason}",
            }
        if sb.status == "timeout":
            return {
                "status": "failed",
                "verified": False,
                "downgraded": False,
                "strict_mode": strict_mode,
                "proof_verified": False,
                "compilation_is_proof": False,
                "sbean_valid": True,
                "sbean_kind": validation.kind,
                "sbean_sha256": validation.sha256,
                "bean_version": probe["bean_version"],
                "beanc_installed": True,
                "observed_lean_version": lean_toolchain,
                "pinned_lean_version": pinned_lean,
                "lean_version_mismatch": False,
                "lean_workspace_present": True,
                "reason": f"Isolated strict Bean verification timed out after {timeout_s}s",
            }
        proc_returncode = sb.returncode if sb.returncode is not None else 1
        proc_stdout = sb.stdout
        proc_stderr = sb.stderr
    else:
        with tempfile.TemporaryDirectory(prefix="rtz_sbean_strict_") as tmpdir:
            req_path = Path(tmpdir) / "request.json"
            req_path.write_text(req_json, encoding="utf-8")
            env: dict[str, str] = {
                "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
                "HOME": os.environ.get("HOME", tmpdir),
                "ELAN_HOME": os.environ.get("ELAN_HOME", str(Path.home() / ".elan")),
                "ELAN_TOOLCHAIN": lean_toolchain,
                "BEAN_LEAN_DIR": str(resolved_lean_dir),
                "TMPDIR": tmpdir,
            }
            try:
                proc = subprocess.run(
                    [sys.executable, "-I", "-c", _ISOLATED_WORKER_CODE, str(req_path)],
                    cwd=tmpdir,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=max(1, int(timeout_s)),
                    check=False,
                    shell=False,
                    preexec_fn=_make_rlimit_preexec(int(timeout_s)) if os.name == "posix" else None,
                )
            except subprocess.TimeoutExpired:
                return {
                    "status": "failed",
                    "verified": False,
                    "downgraded": False,
                    "strict_mode": strict_mode,
                    "proof_verified": False,
                    "compilation_is_proof": False,
                    "sbean_valid": True,
                    "sbean_kind": validation.kind,
                    "sbean_sha256": validation.sha256,
                    "bean_version": probe["bean_version"],
                    "beanc_installed": True,
                    "observed_lean_version": lean_toolchain,
                    "pinned_lean_version": pinned_lean,
                    "lean_version_mismatch": False,
                    "lean_workspace_present": True,
                    "reason": f"Isolated strict Bean verification timed out after {timeout_s}s",
                }
            except OSError as exc:
                return {
                    "status": "failed",
                    "verified": False,
                    "downgraded": False,
                    "strict_mode": strict_mode,
                    "proof_verified": False,
                    "compilation_is_proof": False,
                    "sbean_valid": True,
                    "sbean_kind": validation.kind,
                    "sbean_sha256": validation.sha256,
                    "bean_version": probe["bean_version"],
                    "beanc_installed": True,
                    "observed_lean_version": lean_toolchain,
                    "pinned_lean_version": pinned_lean,
                    "lean_version_mismatch": False,
                    "lean_workspace_present": True,
                    "reason": f"Failed to spawn isolated verifier: {exc}",
                }
            proc_returncode = proc.returncode
            proc_stdout = proc.stdout
            proc_stderr = proc.stderr

    try:
        parsed_worker = json.loads(
            proc_stdout.strip() or "{}",
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_non_finite,
        )
    except (json.JSONDecodeError, SBeanError):
        parsed_worker = {}
    worker_out: dict[str, Any] = parsed_worker if isinstance(parsed_worker, dict) else {}

    raw_axioms = worker_out.get("axioms")
    axioms_shape_ok = isinstance(raw_axioms, list) and all(type(a) is str for a in raw_axioms)
    axioms: list[str] = list(raw_axioms) if axioms_shape_ok else []
    digest_val = worker_out.get("sbean_sha256")
    digest_ok = type(digest_val) is str and digest_val == doc.sha256
    axioms_ok = axioms_shape_ok and set(axioms).issubset(ALLOWED_STRICT_AXIOMS) and ("sorryAx" not in axioms)
    verified = proc_returncode == 0 and worker_out.get("ok") is True and digest_ok and axioms_ok

    return {
        "status": "verified" if verified else "failed",
        "verified": verified,
        "translation_verified": verified,
        "downgraded": False,
        "strict_mode": strict_mode,
        "proof_verified": False,  # Task-contract Lean proof is separate from Bean translation validation.
        "compilation_is_proof": False,
        "sbean_valid": True,
        "sbean_kind": validation.kind,
        "sbean_sha256": validation.sha256,
        "bean_version": probe["bean_version"],
        "beanc_installed": True,
        "observed_lean_version": lean_toolchain,
        "pinned_lean_version": pinned_lean,
        "lean_version_mismatch": False,
        "lean_workspace_present": True,
        "theorem_name": worker_out.get("theorem_name"),
        "axioms": axioms,
        "scope": worker_out.get("scope"),
        "isolation_receipt": iso_dict,
        "reason": (
            f"Isolated {strict_mode} translation validation succeeded for {doc.sha256} "
            "(independent task-contract Lean proof still required for a record)"
            if verified
            else str(worker_out.get("error") or proc_stderr.strip() or f"exit {proc_returncode}")
        ),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Validate a Safe Bean (.sbean v1) file.")
    sub = parser.add_subparsers(dest="command", required=True)
    check_p = sub.add_parser("check", help="Validate a .sbean file path or '-' for stdin.")
    check_p.add_argument("target", help="Path to .sbean file, or '-' for stdin.")
    args = parser.parse_args(argv)

    try:
        if args.target == "-":
            raw = sys.stdin.buffer.read(MAX_SBEAN_BYTES + 1)
        else:
            target_path = Path(args.target)
            with target_path.open("rb") as fh:
                raw = fh.read(MAX_SBEAN_BYTES + 1)
        result = validate_sbean(raw)
        sys.stdout.write(json.dumps(result.to_dict(), indent=2, sort_keys=True) + "\n")
        return 0
    except (OSError, SBeanError) as exc:
        err = {
            "valid": False,
            "proof_verified": False,
            "compilation_is_proof": False,
            "reason": str(exc),
        }
        sys.stdout.write(json.dumps(err, indent=2, sort_keys=True) + "\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
