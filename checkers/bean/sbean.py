# SPDX-License-Identifier: Apache-2.0
"""Safe Bean (.sbean v1) parser, static safety gate, AST/capsule validator, and CLI.

Supports two structured kinds under the same mandatory `#@sbean` header block:
- `#@kind bean`: bounded pure mathematical `.bean` program (no oracles, assumes,
  externs, host hooks, imports, paths, URLs, inline assembly/PTX, or flags).
- `#@kind cbean`: bounded safe `.cbean 1` operator capsule containing only
  `gbean_v2` stages (no `MegaExternNode` / extern stages, no `assumptions`, no
  `prepare_hook` / `custom_inits` / `init_kind='custom'`, acyclic DAGs, and
  mandatory non-empty `bwd_dag` on training races such as A01, M02, C08).

Security contract:
- The pure-stdlib static safety gate ALWAYS runs, even when `bean-lang` is not
  installed (e.g., clean CI checkouts).
- When `bean-lang==0.5.3` is installed, real `bean_ast`, `bean_typecheck`, and
  `bean_cbean` parsers run and their AST / `CBeanCapsule` structures are audited.
- Passing `.sbean` validation or Bean compilation/typechecking is NEVER a formal
  proof. `verify_sbean_strict` fails closed when `BEAN_LEAN_DIR` or Lean
  `v4.36.0` is unavailable and never downgrades or claims proof.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, fields, is_dataclass
import json
from pathlib import Path
import re
import sys
from typing import Any, Mapping, Sequence

from .adapter import (
    AdapterRejectionError,
    load_upstream_pins,
    probe_host_toolchain,
    sha256_hex,
)

SBEAN_VERSION = 1
MAX_SBEAN_BYTES = 32_768
MAX_SBEAN_LINES = 400
MAX_SBEAN_DEPTH = 16
MAX_SBEAN_AST_NODES = 256
MAX_SBEAN_CAPSULE_STAGES = 16

REQUIRED_HEADER_KEYS: tuple[str, ...] = (
    "sbean",
    "kind",
    "race",
    "spec_version",
    "parent",
)
ALLOWED_KINDS: frozenset[str] = frozenset({"bean", "cbean"})

# Training races from challenges/registry/problems.json requiring backward coverage.
TRAINING_RACES_REQUIRING_BWD: frozenset[str] = frozenset(
    {
        "A01",
        "A02",
        "A03",
        "B02",
        "B03",
        "B04",
        "B06",
        "C01",
        "C05",
        "C08",
        "D01",
        "D02",
        "D04",
        "D07",
        "D08",
        "E02",
        "E04",
        "E07",
        "F01",
        "F02",
        "F03",
        "F04",
        "F05",
        "M02",
        "M05",
        "P01",
        "P06",
        "P08",
        "Q07",
        "Q08",
        "R02",
        "R06",
        "S04",
        "V02",
        "V03",
    }
)

_UTF8_BOM = b"\xef\xbb\xbf"
_HEADER_LINE_RE = re.compile(r"^#@([a-z_]+)\s+(.+?)\s*$")
_RACE_ID_RE = re.compile(r"^(?:[A-Z][0-9]{2}|demo-(?:spmv|causal|ternary))$")
_POSITIVE_INT_RE = re.compile(r"^[1-9][0-9]{0,5}$")
_ENTRY_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")
_RANGE_RE = re.compile(r"\b(?:0|[1-9][0-9]*)\.\.[A-Za-z0-9_]+\b")
_BEAN_DECL_RE = re.compile(r"^\s*bean\s+[A-Za-z_][A-Za-z0-9_]*\s*\(", re.MULTILINE)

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

_FORBIDDEN_EXTERN_RE = re.compile(r"\bextern\b", re.IGNORECASE)

_FORBIDDEN_CAPSULE_KEYS: frozenset[str] = frozenset(
    {
        "oracle",
        "oracles",
        "assume",
        "assumptions",  # checked separately for exact [] before generic scan
        "prepare_hook",
        "prepare_hooks",
        "custom_inits",
        "custom_init",
        "prepare",
        "hook",
        "hooks",
        "host_hook",
        "host_hooks",
        "callback",
        "callbacks",
        "extern",
        "externs",
        "import",
        "imports",
        "include",
        "includes",
        "path",
        "paths",
        "file",
        "filename",
        "filepath",
        "url",
        "uri",
        "flags",
        "compiler_flags",
        "cache_blob",
        "plugin",
        "tactic",
    }
)

_FORBIDDEN_AST_CLASS_NAMES: frozenset[str] = frozenset(
    {"OracleDecl", "OracleCallExpr", "AssumeClause"}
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
  "metadata": {},
  "mut_state": [],
  "name": "r2z_safe_pair",
  "state_sig": [],
  "version": 1
}
EOF
"""


class SBeanError(AdapterRejectionError):
    """Raised when a `.sbean` v1 document fails format, safety, AST, or DAG checks."""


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
        }


def _decode_sbean_text(raw: str | bytes) -> tuple[str, int]:
    if isinstance(raw, (bytes, bytearray)):
        raw_bytes = bytes(raw)
        if raw_bytes.startswith(_UTF8_BOM):
            raise SBeanError("UTF-8 BOM is forbidden in .sbean files")
        if b"\x00" in raw_bytes:
            raise SBeanError("NUL byte is forbidden in .sbean files")
        if len(raw_bytes) > MAX_SBEAN_BYTES:
            raise SBeanError(
                f".sbean size {len(raw_bytes)} bytes exceeds limit {MAX_SBEAN_BYTES}"
            )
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
        encoded = raw.encode("utf-8")
        byte_len = len(encoded)
        if byte_len > MAX_SBEAN_BYTES:
            raise SBeanError(
                f".sbean size {byte_len} bytes exceeds limit {MAX_SBEAN_BYTES}"
            )
        text = raw
    else:
        raise SBeanError(f"Expected str or bytes for .sbean input, got {type(raw).__name__}")

    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    lines = normalized.split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    if len(lines) > MAX_SBEAN_LINES:
        raise SBeanError(f".sbean line count {len(lines)} exceeds limit {MAX_SBEAN_LINES}")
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

    # Reject any duplicate or unknown #@ directive later in the file too.
    for idx, line in enumerate(all_lines[len(REQUIRED_HEADER_KEYS) :], start=len(REQUIRED_HEADER_KEYS) + 1):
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


def _scan_forbidden_text(text: str, *, allow_range_dotdot: bool, allow_extern_word: bool) -> None:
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


def _scan_capsule_json(obj: Any, *, depth: int, path: str) -> int:
    if depth > MAX_SBEAN_DEPTH:
        raise SBeanError(
            f"capsule_json nesting depth {depth} exceeds limit {MAX_SBEAN_DEPTH} at {path}"
        )
    max_depth = depth
    if isinstance(obj, str):
        # Allow range syntax only inside gbean_v2_text; forbid everywhere else.
        is_gbean_field = path.endswith(".gbean_v2_text")
        _scan_forbidden_text(
            obj, allow_range_dotdot=is_gbean_field, allow_extern_word=False
        )
        return max_depth
    if isinstance(obj, list):
        if len(obj) > MAX_SBEAN_AST_NODES:
            raise SBeanError(
                f"capsule_json array length {len(obj)} exceeds limit {MAX_SBEAN_AST_NODES} at {path}"
            )
        for idx, item in enumerate(obj):
            sub = _scan_capsule_json(item, depth=depth + 1, path=f"{path}[{idx}]")
            if sub > max_depth:
                max_depth = sub
        return max_depth
    if isinstance(obj, dict):
        for key, val in obj.items():
            lk = key.lower()
            if lk == "assumptions":
                if val != []:
                    raise SBeanError("Capsule 'assumptions' must be empty [] in .sbean v1")
                continue
            if lk == "extern_kind":
                if val is not None:
                    raise SBeanError(f"Non-null extern_kind rejected at {path}: {val!r}")
                continue
            if lk == "extern_desc":
                if val != {}:
                    raise SBeanError(f"Non-empty extern_desc rejected at {path}")
                continue
            if lk == "init_kind" and str(val).lower() == "custom":
                raise SBeanError(f"Custom state initialiser rejected at {path}")
            if lk in _FORBIDDEN_CAPSULE_KEYS:
                raise SBeanError(f"Forbidden key {key!r} rejected in capsule_json at {path}")
            if _FORBIDDEN_EXTERN_RE.search(lk):
                raise SBeanError(f"Extern-related key {key!r} rejected in capsule_json at {path}")
            sub = _scan_capsule_json(val, depth=depth + 1, path=f"{path}.{key}")
            if sub > max_depth:
                max_depth = sub
        return max_depth
    return max_depth


def _check_dag_acyclic(dag: Mapping[str, Any], *, dag_name: str) -> int:
    stages = dag.get("stages")
    if not isinstance(stages, list) or not stages:
        raise SBeanError(f"Capsule DAG {dag_name!r} must have at least 1 stage")

    stage_ids: set[str] = set()
    producers: dict[str, set[str]] = {}
    consumers: dict[str, set[str]] = {}

    for idx, st in enumerate(stages):
        if not isinstance(st, Mapping):
            raise SBeanError(f"Stage {dag_name}[{idx}] must be an object")
        stage_id = st.get("stage_id")
        if not isinstance(stage_id, str) or not stage_id:
            raise SBeanError(f"Stage {dag_name}[{idx}] missing valid stage_id")
        if stage_id in stage_ids:
            raise SBeanError(f"Duplicate stage_id {stage_id!r} in DAG {dag_name!r}")
        stage_ids.add(stage_id)

        if st.get("kind") != "gbean_v2":
            raise SBeanError(
                f"Stage {stage_id!r} in {dag_name!r} has forbidden kind {st.get('kind')!r}; "
                "only 'gbean_v2' stages are allowed in .sbean v1"
            )
        if st.get("extern_kind") is not None or st.get("extern_desc") not in (None, {}):
            raise SBeanError(f"Extern stage configuration rejected on {stage_id!r}")
        if st.get("fallback_bean_spec") is not None:
            raise SBeanError(f"fallback_bean_spec rejected on stage {stage_id!r}")
        gb_text = st.get("gbean_v2_text")
        if not isinstance(gb_text, str) or not gb_text.strip():
            raise SBeanError(f"Stage {stage_id!r} must include non-empty gbean_v2_text")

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


def _walk_bean_ast(root: Any) -> tuple[int, int]:
    """Recursively inspect a bean_ast.BeanProgram for forbidden nodes, depth, and size."""
    count = 0
    max_depth = 0

    def _visit(node: Any, depth: int) -> None:
        nonlocal count, max_depth
        if node is None or isinstance(node, (str, int, float, bool, bytes)):
            return
        if depth > MAX_SBEAN_DEPTH:
            raise SBeanError(f"Bean AST depth {depth} exceeds limit {MAX_SBEAN_DEPTH}")
        if depth > max_depth:
            max_depth = depth

        cls_name = type(node).__name__
        if cls_name in _FORBIDDEN_AST_CLASS_NAMES:
            raise SBeanError(f"Forbidden Bean AST node rejected: {cls_name}")

        if is_dataclass(node) and not isinstance(node, type):
            count += 1
            if count > MAX_SBEAN_AST_NODES:
                raise SBeanError(
                    f"Bean AST node count exceeds limit {MAX_SBEAN_AST_NODES}"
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
    return count, max_depth


def _validate_bean_kind(doc: SBeanDocument) -> SBeanValidationResult:
    _scan_forbidden_text(doc.body, allow_range_dotdot=True, allow_extern_word=False)
    depth = _bracket_depth(doc.body)
    if depth > MAX_SBEAN_DEPTH:
        raise SBeanError(f".sbean delimiter nesting depth {depth} exceeds limit {MAX_SBEAN_DEPTH}")
    if not _BEAN_DECL_RE.search(doc.body):
        raise SBeanError(".sbean kind=bean body must declare a 'bean <name>(...)' program")

    # Estimate non-empty body line count as a pure-stdlib node cap even without bean-lang.
    non_empty_lines = [ln for ln in doc.body.splitlines() if ln.strip()]
    if len(non_empty_lines) > MAX_SBEAN_AST_NODES:
        raise SBeanError(
            f".sbean body line/statement count {len(non_empty_lines)} exceeds limit {MAX_SBEAN_AST_NODES}"
        )

    bean_lang_checked = False
    ast_node_count: int | None = None
    max_depth = depth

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
        ast_node_count, ast_depth = _walk_bean_ast(prog)
        if ast_depth > max_depth:
            max_depth = ast_depth
        bean_lang_checked = True

    return SBeanValidationResult(
        valid=True,
        kind=doc.header.kind,
        race=doc.header.race,
        spec_version=doc.header.spec_version,
        parent=doc.header.parent,
        sha256=doc.sha256,
        bean_lang_checked=bean_lang_checked,
        ast_node_count=ast_node_count,
        max_depth=max_depth,
        stage_count=None,
        has_bwd_dag=None,
        proof_verified=False,
        compilation_is_proof=False,
        reason=(
            "Valid .sbean v1 (bean) — static safety and bean-lang AST/typecheck passed (NOT a proof)"
            if bean_lang_checked
            else "Valid .sbean v1 (bean) — pure-stdlib static safety passed; bean-lang absent (NOT a proof)"
        ),
        header=doc.header.to_dict(),
    )


def _validate_cbean_kind(doc: SBeanDocument) -> SBeanValidationResult:
    preamble, json_text = _extract_cbean_json_block(doc.body)
    _scan_forbidden_text(preamble, allow_range_dotdot=False, allow_extern_word=False)

    # Check raw JSON delimiter depth before parsing.
    raw_depth = _bracket_depth(json_text)
    if raw_depth > MAX_SBEAN_DEPTH:
        raise SBeanError(
            f"capsule_json delimiter depth {raw_depth} exceeds limit {MAX_SBEAN_DEPTH}"
        )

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
    if data.get("format") not in (None, "cbean") or data.get("version") != 1:
        raise SBeanError("capsule_json must declare format='cbean' and version=1")
    if data.get("assumptions", []) != []:
        raise SBeanError("Capsule 'assumptions' must be empty [] in .sbean v1")

    max_depth = max(raw_depth, _scan_capsule_json(data, depth=0, path="$"))

    # Pure-stdlib stage & DAG checks (always run even if bean-lang is absent).
    fwd_dag = data.get("fwd_dag")
    if not isinstance(fwd_dag, dict):
        raise SBeanError("capsule_json missing required 'fwd_dag' object")
    fwd_stages = _check_dag_acyclic(fwd_dag, dag_name="fwd_dag")

    bwd_dag = data.get("bwd_dag")
    has_bwd = bwd_dag is not None
    bwd_stages = 0
    if has_bwd:
        if not isinstance(bwd_dag, dict):
            raise SBeanError("capsule_json 'bwd_dag' must be an object or null")
        bwd_stages = _check_dag_acyclic(bwd_dag, dag_name="bwd_dag")

    total_stages = fwd_stages + bwd_stages
    if total_stages > MAX_SBEAN_CAPSULE_STAGES:
        raise SBeanError(
            f"Capsule stage count {total_stages} exceeds limit {MAX_SBEAN_CAPSULE_STAGES}"
        )

    if doc.header.race in TRAINING_RACES_REQUIRING_BWD and not has_bwd:
        raise SBeanError(
            f"Training race {doc.header.race} requires a non-empty bwd_dag in .sbean kind=cbean"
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
            _scan_capsule_json(capsule.metadata, depth=0, path="$.metadata")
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
                    raise SBeanError(
                        f"Forbidden non-gbean_v2 stage {st.stage_id!r} in {dag_label}"
                    )
                if st.extern_kind is not None or st.extern_desc:
                    raise SBeanError(f"Forbidden extern metadata on stage {st.stage_id!r}")
                gb = st.gbean_v2
                if gb is None or gb.version != 2:
                    raise SBeanError(f"Stage {st.stage_id!r} missing valid gbean_v2 leaf")
                if getattr(gb, "oracles", ()):
                    raise SBeanError(f"Stage {st.stage_id!r} gbean_v2 contains forbidden oracle(s)")
                if getattr(gb, "assumptions", ()):
                    raise SBeanError(f"Stage {st.stage_id!r} gbean_v2 contains forbidden assumption(s)")
        if parsed_total > MAX_SBEAN_CAPSULE_STAGES:
            raise SBeanError(
                f"Parsed capsule stage count {parsed_total} exceeds limit {MAX_SBEAN_CAPSULE_STAGES}"
            )
        if doc.header.race in TRAINING_RACES_REQUIRING_BWD and capsule.bwd_dag is None:
            raise SBeanError(
                f"Training race {doc.header.race} requires a non-empty bwd_dag"
            )
        bean_lang_checked = True

    return SBeanValidationResult(
        valid=True,
        kind=doc.header.kind,
        race=doc.header.race,
        spec_version=doc.header.spec_version,
        parent=doc.header.parent,
        sha256=doc.sha256,
        bean_lang_checked=bean_lang_checked,
        ast_node_count=None,
        max_depth=max_depth,
        stage_count=total_stages,
        has_bwd_dag=has_bwd,
        proof_verified=False,
        compilation_is_proof=False,
        reason=(
            "Valid .sbean v1 (cbean) — static safety and bean_cbean audit passed (NOT a proof)"
            if bean_lang_checked
            else "Valid .sbean v1 (cbean) — pure-stdlib static safety passed; bean-lang absent (NOT a proof)"
        ),
        header=doc.header.to_dict(),
    )


def validate_sbean(raw: str | bytes) -> SBeanValidationResult:
    """Parse and run all static + (when installed) bean-lang safety gates on `.sbean` v1."""
    doc = parse_sbean(raw)
    if doc.header.kind == "bean":
        return _validate_bean_kind(doc)
    return _validate_cbean_kind(doc)


def canonical_sbean_sha256(raw_or_doc: str | bytes | SBeanDocument) -> str:
    """Return canonical SHA-256 digest of a parsed or raw `.sbean` v1 document."""
    doc = raw_or_doc if isinstance(raw_or_doc, SBeanDocument) else parse_sbean(raw_or_doc)
    return doc.sha256


def verify_sbean_strict(
    raw_or_doc: str | bytes | SBeanDocument,
    *,
    beanc_path: str | None = None,
    lean_path: str | None = None,
    pins_path: Path | None = None,
) -> dict[str, Any]:
    """Fail-closed strict_v1 check for a validated `.sbean` v1 document.

    Never claims proof or downgrades to non-strict compilation when `beanc`,
    Lean `v4.36.0`, or `BEAN_LEAN_DIR` is unavailable.
    """
    doc = raw_or_doc if isinstance(raw_or_doc, SBeanDocument) else parse_sbean(raw_or_doc)
    validation = validate_sbean(
        f"#@sbean version={doc.header.version}\n"
        f"#@kind {doc.header.kind}\n"
        f"#@race {doc.header.race}\n"
        f"#@spec_version {doc.header.spec_version}\n"
        f"#@parent {doc.header.parent if doc.header.parent is not None else 'none'}\n"
        f"{doc.body}"
    )
    pins = load_upstream_pins(pins_path)
    probe = probe_host_toolchain(
        beanc_path=beanc_path,
        lean_path=lean_path,
        pins_path=pins_path,
    )
    strict_mode = str(pins["bean"]["verifier_mode"])
    pinned_lean = str(probe["pinned_lean_version"])
    pinned_release = str(probe["pinned_bean_release"])

    if not probe["beanc_available"]:
        reason = f"Pinned beanc ({pinned_release}) is not installed on host"
    elif not probe["lean_matches_pin"]:
        reason = (
            f"Lean toolchain mismatch: observed {probe['lean_version']!r}, "
            f"expected pinned {pinned_lean} (leanprover/lean4:v{pinned_lean})"
        )
    elif not probe["lean_workspace_present"]:
        reason = (
            f"Bean {pinned_release} Lean Lake workspace not found "
            "(set BEAN_LEAN_DIR to pinned checkout)"
        )
    else:
        reason = (
            f"Isolated offline {strict_mode} sandbox for .sbean v1 is not yet enabled; "
            "refusing to claim proof or downgrade"
        )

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
        "beanc_installed": bool(probe["beanc_available"]),
        "observed_lean_version": probe["lean_version"],
        "pinned_lean_version": pinned_lean,
        "lean_version_mismatch": bool(probe["lean_version_mismatch"]),
        "lean_workspace_present": bool(probe["lean_workspace_present"]),
        "reason": reason,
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
