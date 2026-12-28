# SPDX-License-Identifier: Apache-2.0
"""Bounded JSON-to-template adapter and fail-closed Bean strict verifier wrapper.

Security boundary:
- Accepts only bounded, duplicate-key-free, finite JSON matching an allowlisted
  reviewed template schema.
- Rejects raw source/object uploads (.bean, .gbean, .cbean, .lean, .olean, .cu,
  .hip, .py, .so, .o, etc.), externs, custom initialisers, host hooks, callbacks,
  compiler flags, paths/URLs, oracles, and cache blobs.
- Lowering produces deterministic canonical IR metadata only; it never compiles
  or executes contributed content and NEVER treats Bean compilation as proof.
- ``verify_with_bean_strict`` fails closed with ``status="unavailable"`` when the
  pinned ``beanc`` binary or matching Lean toolchain (``v4.36.0``) is absent or
  mismatched. It never silently downgrades to non-strict compilation.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import importlib.metadata
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any, Mapping

ADAPTER_SCHEMA_VERSION = 1

DEFAULT_PINS_PATH = Path(__file__).with_name("upstream_pins.json")

ALLOWED_TEMPLATES: frozenset[str] = frozenset(
    {
        "a01_causal_tile",
        "m01_gemv_sched",
        "m02_gemm_sched",
        "m03_ternary_dag",
    }
)

FORBIDDEN_EXTENSIONS: tuple[str, ...] = (
    ".bean",
    ".gbean",
    ".cbean",
    ".lean",
    ".olean",
    ".cu",
    ".hip",
    ".py",
    ".so",
    ".o",
    ".a",
    ".dll",
    ".dylib",
    ".ptx",
    ".cubin",
    ".sh",
    ".exe",
)

FORBIDDEN_KEYS: frozenset[str] = frozenset(
    {
        "extern",
        "externs",
        "ffi",
        "import",
        "imports",
        "include",
        "includes",
        "module",
        "modules",
        "tactic",
        "tactics",
        "plugin",
        "plugins",
        "init",
        "initializer",
        "initialiser",
        "custom_init",
        "constructor",
        "setup",
        "hook",
        "hooks",
        "host_hook",
        "host_hooks",
        "pre_hook",
        "post_hook",
        "capsule_hook",
        "prepare",
        "callback",
        "callbacks",
        "flag",
        "flags",
        "compiler_flag",
        "compiler_flags",
        "nvcc_flags",
        "bean_flags",
        "cflags",
        "cxxflags",
        "ldflags",
        "options",
        "args",
        "argv",
        "cmd",
        "command",
        "env",
        "path",
        "paths",
        "file",
        "files",
        "filename",
        "filepath",
        "dir",
        "directory",
        "source",
        "source_code",
        "source_file",
        "code",
        "kernel",
        "binary",
        "url",
        "uri",
        "symlink",
        "oracle",
        "oracles",
        "cache",
        "cache_blob",
        "blob",
        "blobs",
        "checkpoint",
        "weights",
        "certificate",
        "proof",
        "lean_proof",
        "olean",
        "script",
        "shell",
        "exec",
    }
)

_EXT_REGEX = re.compile(
    r"(?:^|[^a-z0-9_])(" + "|".join(re.escape(ext) for ext in FORBIDDEN_EXTENSIONS) + r")(?=$|[^a-z0-9_])",
    re.IGNORECASE,
)
_URI_SCHEME_REGEX = re.compile(r"\b(?:https?|file|ftp|ssh|git|data|javascript):", re.IGNORECASE)
_CODE_TOKEN_REGEX = re.compile(
    r"\b(?:extern|import|include|unsafe|axiom|theorem|lemma|def\s+\w+|#eval|#print|IO\.)\b"
)
_COMPILER_FLAG_REGEX = re.compile(r"^-{1,2}[A-Za-z][A-Za-z0-9_=.-]*$")
_LEAN_VERSION_REGEX = re.compile(r"version\s+(\d+\.\d+\.\d+)")
_SEMVER_REGEX = re.compile(r"\b(\d+\.\d+\.\d+)\b")

_MAX_M03_COEFF_ABS = 1024
_DEFAULT_SHARED_MEM_LIMIT_BYTES = 228 * 1024
_DEFAULT_M02_SCRATCH_CAP_BYTES = 512 * 1024 * 1024


class AdapterRejectionError(ValueError):
    """Raised when a submission violates schema, safety, or resource limits."""


@dataclass(frozen=True)
class AdapterLimits:
    """Explicit byte, structural, integer, and expanded-work limits."""

    max_input_bytes: int = 65_536
    max_depth: int = 8
    max_array_length: int = 256
    max_int_abs: int = 1_000_000_000
    # A01 limits (causal SDPA tile plan)
    a01_max_bands: int = 128
    a01_max_tiles: int = 4_096
    a01_max_expanded_macs: int = 100_000_000_000
    a01_max_workspace_bytes: int = 256 * 1024 * 1024
    # M01 limits (streaming GEMV schedule)
    m01_max_workspace_bytes: int = 65_536
    m01_max_launch_blocks: int = 65_535
    # M02 limits (training GEMM schedule)
    m02_max_scratch_bytes: int = _DEFAULT_M02_SCRATCH_CAP_BYTES
    m02_max_shared_bytes: int = _DEFAULT_SHARED_MEM_LIMIT_BYTES
    m02_max_launch_blocks: int = 1_048_576
    # M03 limits (straight-line ternary add/sub DAG)
    m03_max_inputs: int = 128
    m03_max_outputs: int = 128
    m03_max_ops: int = 256
    m03_max_registers: int = 64
    m03_max_coeff_abs: int = _MAX_M03_COEFF_ABS


@dataclass(frozen=True)
class LoweredPlan:
    """Canonical deterministic IR representation produced from a validated plan."""

    adapter_schema_version: int
    template: str
    race_id: str
    timing_only: bool
    changes_work_metric: bool
    requires_lean_proof: bool
    proof_verified: bool
    compilation_is_proof: bool
    work_metric_name: str
    work_metric_value: int | None
    canonical_ir: dict[str, Any]
    canonical_ir_sha256: str
    resource_summary: dict[str, Any]
    trust_boundary_note: str


@dataclass(frozen=True)
class BeanStrictResult:
    """Result of attempting strict verification against pinned upstream beanc."""

    status: str  # "unavailable" (fail-closed)
    verified: bool
    strict_mode: str
    downgraded: bool
    reason: str
    pinned_bean_commit: str
    pinned_bean_release: str
    pinned_lean_version: str
    observed_bean_path: str | None
    observed_bean_version: str | None
    observed_lean_version: str | None
    plan_sha256: str
    bean_version: str | None = None
    beanc_installed: bool = False
    lean_version_mismatch: bool = False
    lean_workspace_present: bool = False
    typecheck_passed: bool | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "verified": self.verified,
            "strict_mode": self.strict_mode,
            "downgraded": self.downgraded,
            "reason": self.reason,
            "pinned_bean_commit": self.pinned_bean_commit,
            "pinned_bean_release": self.pinned_bean_release,
            "pinned_lean_version": self.pinned_lean_version,
            "observed_bean_path": self.observed_bean_path,
            "observed_bean_version": self.observed_bean_version,
            "observed_lean_version": self.observed_lean_version,
            "bean_version": self.bean_version,
            "beanc_installed": self.beanc_installed,
            "lean_version_mismatch": self.lean_version_mismatch,
            "lean_workspace_present": self.lean_workspace_present,
            "typecheck_passed": self.typecheck_passed,
            "plan_sha256": self.plan_sha256,
        }


def canonical_json_bytes(obj: Any) -> bytes:
    """Encode a JSON-compatible object deterministically as UTF-8 bytes."""
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    """Return lowercase hexadecimal SHA-256 digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def load_upstream_pins(pins_path: Path | None = None) -> dict[str, Any]:
    """Load the pinned upstream Bean/CuBeans metadata JSON."""
    path = pins_path if pins_path is not None else DEFAULT_PINS_PATH
    with path.open("r", encoding="utf-8") as fh:
        data = json.load(fh)
    if not isinstance(data, dict) or "bean" not in data or "cubeans" not in data:
        raise AdapterRejectionError("Malformed upstream_pins.json")
    return data


def validate_raw_upload_name(filename: str) -> None:
    """Reject raw source, binary, or path-traversing upload filenames."""
    if not isinstance(filename, str) or not filename:
        raise AdapterRejectionError("Upload filename must be a non-empty string")
    if "\x00" in filename or ".." in filename or "/" in filename or "\\" in filename:
        raise AdapterRejectionError(f"Rejected upload path syntax: {filename!r}")
    lower = filename.lower()
    for ext in FORBIDDEN_EXTENSIONS:
        if lower.endswith(ext):
            raise AdapterRejectionError(
                f"Raw {ext} uploads are forbidden; submit bounded template JSON or validated .sbean only"
            )
    if not (lower.endswith(".json") or lower.endswith(".sbean")):
        raise AdapterRejectionError(
            "Only bounded .json template plan inputs or validated .sbean v1 files are permitted"
        )


def validate_sbean_submission(
    raw: bytes | str,
    *,
    filename: str | None = None,
) -> Any:
    """Validate an untrusted `.sbean` v1 submission via `checkers.bean.sbean`.

    Raw `.bean`, `.cbean`, `.gbean`, `.lean`, `.cu`, etc. filenames remain rejected.
    """
    if filename is not None:
        validate_raw_upload_name(filename)
        if not filename.lower().endswith(".sbean"):
            raise AdapterRejectionError(
                f"Expected a .sbean filename for validate_sbean_submission, got {filename!r}"
            )
    from .sbean import validate_sbean

    return validate_sbean(raw)


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise AdapterRejectionError(f"Duplicate JSON key rejected: {key!r}")
        result[key] = value
    return result


def _reject_non_finite_constant(token: str) -> Any:
    raise AdapterRejectionError(f"Non-finite JSON constant rejected: {token!r}")


def _scan_value(value: Any, *, depth: int, limits: AdapterLimits, path: str) -> None:
    if depth > limits.max_depth:
        raise AdapterRejectionError(
            f"JSON nesting depth {depth} exceeds limit {limits.max_depth} at {path}"
        )
    if value is None or isinstance(value, bool):
        return
    if isinstance(value, int):
        if abs(value) > limits.max_int_abs:
            raise AdapterRejectionError(
                f"Integer {value} exceeds bound +/-{limits.max_int_abs} at {path}"
            )
        return
    if isinstance(value, float):
        if not math.isfinite(value):
            raise AdapterRejectionError(f"Non-finite float rejected at {path}")
        if abs(value) > limits.max_int_abs:
            raise AdapterRejectionError(f"Float {value} exceeds bound at {path}")
        return
    if isinstance(value, str):
        if "\x00" in value:
            raise AdapterRejectionError(f"Null byte rejected in string at {path}")
        if ".." in value or "/" in value or "\\" in value or value.startswith("~"):
            raise AdapterRejectionError(f"Path syntax rejected in string at {path}")
        if _URI_SCHEME_REGEX.search(value):
            raise AdapterRejectionError(f"URI scheme rejected in string at {path}")
        if _EXT_REGEX.search(value):
            raise AdapterRejectionError(
                f"Forbidden source/binary file extension referenced at {path}: {value!r}"
            )
        if _COMPILER_FLAG_REGEX.match(value):
            raise AdapterRejectionError(
                f"Compiler flag string rejected at {path}: {value!r}"
            )
        if _CODE_TOKEN_REGEX.search(value):
            raise AdapterRejectionError(
                f"Forbidden code/extern/import token rejected at {path}: {value!r}"
            )
        return
    if isinstance(value, list):
        if len(value) > limits.max_array_length:
            raise AdapterRejectionError(
                f"Array length {len(value)} exceeds limit {limits.max_array_length} at {path}"
            )
        for idx, item in enumerate(value):
            _scan_value(item, depth=depth + 1, limits=limits, path=f"{path}[{idx}]")
        return
    if isinstance(value, dict):
        for key, item in value.items():
            if not isinstance(key, str):
                raise AdapterRejectionError(f"Non-string JSON key rejected at {path}")
            lower_key = key.lower()
            if lower_key in FORBIDDEN_KEYS:
                raise AdapterRejectionError(
                    f"Forbidden key {key!r} rejected at {path}"
                )
            _scan_value(item, depth=depth + 1, limits=limits, path=f"{path}.{key}")
        return
    raise AdapterRejectionError(f"Unsupported value type {type(value).__name__} at {path}")


def parse_bounded_json(
    raw: bytes | str,
    *,
    limits: AdapterLimits | None = None,
) -> Any:
    """Parse raw UTF-8 JSON bytes/str with byte, depth, duplicate-key, and token guards."""
    eff = limits if limits is not None else AdapterLimits()
    if isinstance(raw, str):
        raw_bytes = raw.encode("utf-8")
    elif isinstance(raw, (bytes, bytearray)):
        raw_bytes = bytes(raw)
    else:
        raise AdapterRejectionError(f"Expected JSON bytes or str, got {type(raw).__name__}")

    if len(raw_bytes) > eff.max_input_bytes:
        raise AdapterRejectionError(
            f"Input size {len(raw_bytes)} bytes exceeds limit {eff.max_input_bytes}"
        )
    if b"\x00" in raw_bytes:
        raise AdapterRejectionError("Null byte rejected in raw input")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise AdapterRejectionError(f"Invalid UTF-8 input: {exc}") from exc

    try:
        parsed = json.loads(
            text,
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_non_finite_constant,
        )
    except AdapterRejectionError:
        raise
    except json.JSONDecodeError as exc:
        raise AdapterRejectionError(f"Invalid JSON input: {exc}") from exc

    _scan_value(parsed, depth=0, limits=eff, path="$")
    return parsed


def _require_strict_keys(
    obj: Any,
    *,
    required: frozenset[str],
    optional: frozenset[str] = frozenset(),
    context: str,
) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping):
        raise AdapterRejectionError(f"{context} must be a JSON object")
    keys = set(obj.keys())
    allowed = required | optional
    unknown = sorted(keys - allowed)
    if unknown:
        raise AdapterRejectionError(f"Unknown field(s) in {context}: {unknown}")
    missing = sorted(required - keys)
    if missing:
        raise AdapterRejectionError(f"Missing required field(s) in {context}: {missing}")
    return obj


def _require_int(value: Any, *, name: str, minimum: int, maximum: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise AdapterRejectionError(f"{name} must be an integer, got {type(value).__name__}")
    if value < minimum or value > maximum:
        raise AdapterRejectionError(f"{name}={value} out of bounds [{minimum}, {maximum}]")
    return value


def _require_bool(value: Any, *, name: str) -> bool:
    if not isinstance(value, bool):
        raise AdapterRejectionError(f"{name} must be a boolean, got {type(value).__name__}")
    return value


def _require_choice(value: Any, *, name: str, choices: tuple[Any, ...]) -> Any:
    if isinstance(value, bool):
        raise AdapterRejectionError(f"{name} must not be boolean")
    if value not in choices:
        raise AdapterRejectionError(f"{name}={value!r} not in allowed choices {choices!r}")
    return value


def _ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def _lower_a01_causal_tile(plan: Mapping[str, Any], limits: AdapterLimits) -> LoweredPlan:
    required = frozenset(
        {
            "batch",
            "heads",
            "seq_len",
            "head_dim",
            "q_tile_heights",
            "k_tile_width",
            "recompute_in_bwd",
            "precision",
            "include_backward",
        }
    )
    _require_strict_keys(plan, required=required, context="a01_causal_tile")

    batch = _require_int(plan["batch"], name="batch", minimum=1, maximum=16)
    heads = _require_int(plan["heads"], name="heads", minimum=1, maximum=64)
    seq_len = _require_choice(plan["seq_len"], name="seq_len", choices=(512, 1024, 2048))
    head_dim = _require_choice(plan["head_dim"], name="head_dim", choices=(64, 128))
    k_tile_width = _require_choice(plan["k_tile_width"], name="k_tile_width", choices=(16, 32, 64))
    recompute_in_bwd = _require_bool(plan["recompute_in_bwd"], name="recompute_in_bwd")
    precision = _require_choice(plan["precision"], name="precision", choices=("bf16",))
    include_backward = _require_bool(plan["include_backward"], name="include_backward")
    if not include_backward:
        raise AdapterRejectionError(
            "a01_causal_tile requires include_backward=true (dQ, dK, dV are mandatory for training)"
        )

    raw_heights = plan["q_tile_heights"]
    if not isinstance(raw_heights, list) or len(raw_heights) == 0:
        raise AdapterRejectionError("q_tile_heights must be a non-empty list")
    if len(raw_heights) > limits.a01_max_bands:
        raise AdapterRejectionError(
            f"q_tile_heights length {len(raw_heights)} exceeds limit {limits.a01_max_bands}"
        )
    heights = [
        _require_choice(h, name=f"q_tile_heights[{idx}]", choices=(16, 32, 64))
        for idx, h in enumerate(raw_heights)
    ]
    if sum(heights) != seq_len:
        raise AdapterRejectionError(
            f"q_tile_heights sum {sum(heights)} must equal seq_len {seq_len}"
        )

    bands: list[dict[str, int]] = []
    q_start = 0
    fwd_slots_per_head = 0
    tiles_per_head = 0
    for h in heights:
        q_end = q_start + h
        num_k_tiles = _ceil_div(q_end, k_tile_width)
        k_cols_evaluated = num_k_tiles * k_tile_width
        fwd_slots_per_head += h * k_cols_evaluated
        tiles_per_head += num_k_tiles
        bands.append(
            {
                "q_start": q_start,
                "q_end": q_end,
                "q_height": h,
                "k_tiles": num_k_tiles,
                "k_cols_evaluated": k_cols_evaluated,
            }
        )
        q_start = q_end

    total_tiles = batch * heads * tiles_per_head
    if total_tiles > limits.a01_max_tiles:
        raise AdapterRejectionError(
            f"Expanded tile count {total_tiles} exceeds limit {limits.a01_max_tiles}"
        )

    bh = batch * heads
    # Scored scalar MACs across forward (QK^T + PV) and backward (dP, dS->dQ, dK, dV)
    # plus score recomputation if recompute_in_bwd=True.
    fwd_macs_per_head = 2 * fwd_slots_per_head * head_dim
    bwd_recompute_macs_per_head = fwd_slots_per_head * head_dim if recompute_in_bwd else 0
    # dP = dO @ V^T (1), dQ = dS @ K (1), dK = dS^T @ Q (1), dV = P^T @ dO (1)
    bwd_core_macs_per_head = 4 * fwd_slots_per_head * head_dim
    total_macs = bh * (fwd_macs_per_head + bwd_recompute_macs_per_head + bwd_core_macs_per_head)
    if total_macs > limits.a01_max_expanded_macs:
        raise AdapterRejectionError(
            f"Expanded work {total_macs} MACs exceeds limit {limits.a01_max_expanded_macs}"
        )

    # Without recomputation, full masked score tiles would need to be materialized in workspace.
    bytes_per_elem = 2  # bf16
    if recompute_in_bwd:
        workspace_bytes = bh * seq_len * 4  # FP32 LSE vector only
    else:
        workspace_bytes = bh * fwd_slots_per_head * bytes_per_elem
    if workspace_bytes > limits.a01_max_workspace_bytes:
        raise AdapterRejectionError(
            f"Estimated workspace {workspace_bytes} bytes exceeds limit "
            f"{limits.a01_max_workspace_bytes}"
        )

    canonical_ir: dict[str, Any] = {
        "ir_kind": "r2z_bean_template_ir_v1",
        "template": "a01_causal_tile",
        "race_id": "A01",
        "precision": precision,
        "passes": ["fwd", "bwd_dq", "bwd_dk", "bwd_dv"],
        "causal_diagonal_included": True,
        "dropout": 0,
        "shape": {"B": batch, "H": heads, "N": seq_len, "D": head_dim},
        "k_tile_width": k_tile_width,
        "recompute_in_bwd": recompute_in_bwd,
        "bands": bands,
        "ops": [
            {"op": "causal_fwd_scores_and_pv", "slots_per_head": fwd_slots_per_head},
            {
                "op": "bwd_score_recompute" if recompute_in_bwd else "bwd_load_materialized_scores",
                "macs_per_head": bwd_recompute_macs_per_head,
            },
            {"op": "bwd_dq_dk_dv", "macs_per_head": bwd_core_macs_per_head},
        ],
    }
    digest = sha256_hex(canonical_json_bytes(canonical_ir))
    return LoweredPlan(
        adapter_schema_version=ADAPTER_SCHEMA_VERSION,
        template="a01_causal_tile",
        race_id="A01",
        timing_only=False,
        changes_work_metric=True,
        requires_lean_proof=True,
        proof_verified=False,
        compilation_is_proof=False,
        work_metric_name="scored_scalar_macs_fwd_bwd",
        work_metric_value=total_macs,
        canonical_ir=canonical_ir,
        canonical_ir_sha256=digest,
        resource_summary={
            "tiles_per_head": tiles_per_head,
            "total_tiles": total_tiles,
            "fwd_slots_per_head": fwd_slots_per_head,
            "total_macs": total_macs,
            "workspace_bytes": workspace_bytes,
            "includes_backward": True,
        },
        trust_boundary_note=(
            "Template lowering checks schema and resource bounds only. A Lean proof "
            "and pinned strict Bean verification are required before any record claim."
        ),
    )


def _lower_m01_gemv_sched(plan: Mapping[str, Any], limits: AdapterLimits) -> LoweredPlan:
    required = frozenset(
        {
            "out_dim",
            "in_dim",
            "row_group",
            "lanes_per_row",
            "block_threads",
            "load_width_elems",
            "reduction_layout",
            "workspace_bytes",
            "precision",
        }
    )
    _require_strict_keys(plan, required=required, context="m01_gemv_sched")

    out_dim = _require_choice(plan["out_dim"], name="out_dim", choices=(4096, 11008))
    in_dim = _require_choice(plan["in_dim"], name="in_dim", choices=(4096,))
    row_group = _require_choice(plan["row_group"], name="row_group", choices=(1, 2, 4, 8, 16))
    lanes_per_row = _require_choice(
        plan["lanes_per_row"], name="lanes_per_row", choices=(1, 2, 4, 8, 16, 32)
    )
    block_threads = _require_choice(
        plan["block_threads"], name="block_threads", choices=(32, 64, 128, 256, 512)
    )
    load_width_elems = _require_choice(
        plan["load_width_elems"], name="load_width_elems", choices=(1, 2, 4, 8)
    )
    reduction_layout = _require_choice(
        plan["reduction_layout"],
        name="reduction_layout",
        choices=("warp_shuffle", "shared_tree"),
    )
    workspace_bytes = _require_int(
        plan["workspace_bytes"],
        name="workspace_bytes",
        minimum=0,
        maximum=limits.m01_max_workspace_bytes,
    )
    precision = _require_choice(plan["precision"], name="precision", choices=("bf16",))

    min_threads = row_group * lanes_per_row
    if min_threads > block_threads:
        raise AdapterRejectionError(
            f"row_group*lanes_per_row={min_threads} exceeds block_threads={block_threads}"
        )
    if block_threads % (row_group * lanes_per_row) != 0:
        raise AdapterRejectionError(
            "block_threads must be an integer multiple of row_group * lanes_per_row"
        )
    if in_dim % (lanes_per_row * load_width_elems) != 0:
        raise AdapterRejectionError(
            "in_dim must be divisible by lanes_per_row * load_width_elems"
        )

    launch_blocks = _ceil_div(out_dim, row_group)
    if launch_blocks > limits.m01_max_launch_blocks:
        raise AdapterRejectionError(
            f"launch_blocks={launch_blocks} exceeds limit {limits.m01_max_launch_blocks}"
        )

    required_shared_bytes = block_threads * 4 if reduction_layout == "shared_tree" else 0
    if required_shared_bytes > workspace_bytes:
        raise AdapterRejectionError(
            f"reduction_layout={reduction_layout!r} requires {required_shared_bytes} bytes "
            f"workspace, exceeding declared workspace_bytes={workspace_bytes}"
        )

    fixed_macs = out_dim * in_dim
    canonical_ir: dict[str, Any] = {
        "ir_kind": "r2z_bean_template_ir_v1",
        "template": "m01_gemv_sched",
        "race_id": "M01",
        "timing_only": True,
        "changes_work_metric": False,
        "precision": precision,
        "shape": {"out": out_dim, "in": in_dim},
        "schedule": {
            "row_group": row_group,
            "lanes_per_row": lanes_per_row,
            "block_threads": block_threads,
            "load_width_elems": load_width_elems,
            "reduction_layout": reduction_layout,
            "workspace_bytes": workspace_bytes,
            "launch_blocks": launch_blocks,
        },
        "ops": [
            {"op": "stream_gemv_bf16_row_major", "logical_macs": fixed_macs},
            {"op": f"reduce_{reduction_layout}", "shared_bytes": required_shared_bytes},
        ],
    }
    digest = sha256_hex(canonical_json_bytes(canonical_ir))
    return LoweredPlan(
        adapter_schema_version=ADAPTER_SCHEMA_VERSION,
        template="m01_gemv_sched",
        race_id="M01",
        timing_only=True,
        changes_work_metric=False,
        requires_lean_proof=False,
        proof_verified=False,
        compilation_is_proof=False,
        work_metric_name="fixed_logical_macs_timing_only",
        work_metric_value=fixed_macs,
        canonical_ir=canonical_ir,
        canonical_ir_sha256=digest,
        resource_summary={
            "launch_blocks": launch_blocks,
            "block_threads": block_threads,
            "required_shared_bytes": required_shared_bytes,
            "workspace_bytes": workspace_bytes,
            "logical_macs": fixed_macs,
            "timing_only": True,
            "changes_work_metric": False,
        },
        trust_boundary_note=(
            "M01 schedule plans are timing_only and do not change the work metric. "
            "No GPU timing is implied by lowering."
        ),
    )


def _lower_m02_gemm_sched(plan: Mapping[str, Any], limits: AdapterLimits) -> LoweredPlan:
    required = frozenset(
        {
            "m",
            "k",
            "n",
            "tile_m",
            "tile_n",
            "tile_k",
            "stages",
            "split_k",
            "include_fwd",
            "include_dx",
            "include_dw",
            "layout_convert",
            "precision",
        }
    )
    _require_strict_keys(plan, required=required, context="m02_gemm_sched")

    m = _require_choice(plan["m"], name="m", choices=(128, 2048))
    k = _require_choice(plan["k"], name="k", choices=(4096,))
    n = _require_choice(plan["n"], name="n", choices=(11008,))
    tile_m = _require_choice(plan["tile_m"], name="tile_m", choices=(16, 32, 64, 128, 256))
    tile_n = _require_choice(plan["tile_n"], name="tile_n", choices=(16, 32, 64, 128, 256))
    tile_k = _require_choice(plan["tile_k"], name="tile_k", choices=(16, 32, 64))
    stages = _require_int(plan["stages"], name="stages", minimum=2, maximum=5)
    split_k = _require_choice(plan["split_k"], name="split_k", choices=(1, 2, 4, 8))
    include_fwd = _require_bool(plan["include_fwd"], name="include_fwd")
    include_dx = _require_bool(plan["include_dx"], name="include_dx")
    include_dw = _require_bool(plan["include_dw"], name="include_dw")
    layout_convert = _require_bool(plan["layout_convert"], name="layout_convert")
    precision = _require_choice(plan["precision"], name="precision", choices=("bf16",))

    if not (include_fwd and include_dx and include_dw):
        raise AdapterRejectionError(
            "m02_gemm_sched requires include_fwd=true, include_dx=true, and include_dw=true"
        )

    elem_bytes = 2  # bf16
    shared_bytes = stages * (tile_m * tile_k + tile_k * tile_n) * elem_bytes
    if shared_bytes > limits.m02_max_shared_bytes:
        raise AdapterRejectionError(
            f"Per-block shared memory {shared_bytes} bytes exceeds limit "
            f"{limits.m02_max_shared_bytes}"
        )

    # Scratch bytes allocated for split-K FP32 dW partials + optional layout conversion buffers.
    split_k_scratch_bytes = (split_k * n * k * 4) if split_k > 1 else 0
    layout_scratch_bytes = ((m * k + n * k + m * n) * elem_bytes) if layout_convert else 0
    total_scratch_bytes = split_k_scratch_bytes + layout_scratch_bytes
    if total_scratch_bytes > limits.m02_max_scratch_bytes:
        raise AdapterRejectionError(
            f"Scratch allocation {total_scratch_bytes} bytes exceeds cap "
            f"{limits.m02_max_scratch_bytes}"
        )

    # Temporary bytes written + read (write once + read once per split-K partial or conversion).
    temp_bytes_rw = 2 * total_scratch_bytes
    fwd_blocks = _ceil_div(m, tile_m) * _ceil_div(n, tile_n)
    dx_blocks = _ceil_div(m, tile_m) * _ceil_div(k, tile_n)
    dw_blocks = _ceil_div(n, tile_m) * _ceil_div(k, tile_n) * split_k
    total_launch_blocks = fwd_blocks + dx_blocks + dw_blocks
    if total_launch_blocks > limits.m02_max_launch_blocks:
        raise AdapterRejectionError(
            f"total_launch_blocks={total_launch_blocks} exceeds limit "
            f"{limits.m02_max_launch_blocks}"
        )

    canonical_ir: dict[str, Any] = {
        "ir_kind": "r2z_bean_template_ir_v1",
        "template": "m02_gemm_sched",
        "race_id": "M02",
        "precision": precision,
        "passes": ["fwd", "dx", "dw"],
        "timing_only": True,
        "changes_work_metric": False,
        "shape": {"M": m, "K": k, "N": n},
        "schedule": {
            "tile_m": tile_m,
            "tile_n": tile_n,
            "tile_k": tile_k,
            "stages": stages,
            "split_k": split_k,
            "layout_convert": layout_convert,
        },
        "ops": [
            {"op": "gemm_fwd_x_wt", "blocks": fwd_blocks},
            {"op": "gemm_bwd_dx_dy_w", "blocks": dx_blocks},
            {"op": "gemm_bwd_dw_dyt_x", "blocks": dw_blocks, "split_k": split_k},
        ],
    }
    digest = sha256_hex(canonical_json_bytes(canonical_ir))
    return LoweredPlan(
        adapter_schema_version=ADAPTER_SCHEMA_VERSION,
        template="m02_gemm_sched",
        race_id="M02",
        timing_only=True,
        changes_work_metric=False,
        requires_lean_proof=False,
        proof_verified=False,
        compilation_is_proof=False,
        work_metric_name="modelled_temp_tensor_bytes_rw_unverified",
        work_metric_value=temp_bytes_rw,
        canonical_ir=canonical_ir,
        canonical_ir_sha256=digest,
        resource_summary={
            "shared_bytes_per_block": shared_bytes,
            "split_k_scratch_bytes": split_k_scratch_bytes,
            "layout_scratch_bytes": layout_scratch_bytes,
            "total_scratch_bytes": total_scratch_bytes,
            "temp_bytes_rw": temp_bytes_rw,
            "fwd_blocks": fwd_blocks,
            "dx_blocks": dx_blocks,
            "dw_blocks": dw_blocks,
            "total_launch_blocks": total_launch_blocks,
            "covers_passes": ["fwd", "dx", "dw"],
        },
        trust_boundary_note=(
            "M02 schedule projection checks fwd+dX+dW coverage and scratch caps only. "
            "No work record is awarded without a formally proved M02 contract."
        ),
    )


def _compute_peak_registers(num_inputs: int, ops: list[tuple[str, int, int]], outputs: list[int]) -> int:
    """Compute peak live intermediate values across a straight-line DAG."""
    total_nodes = num_inputs + len(ops)
    last_use: dict[int, int] = {}
    for step, (_, lhs, rhs) in enumerate(ops):
        last_use[lhs] = step
        last_use[rhs] = step
    for out_idx in outputs:
        last_use[out_idx] = len(ops)

    live: set[int] = set(outputs) & set(range(num_inputs))
    for i in range(num_inputs):
        if i in last_use:
            live.add(i)
    peak = len(live)

    for step, (_, lhs, rhs) in enumerate(ops):
        node_idx = num_inputs + step
        if node_idx in last_use:
            live.add(node_idx)
        for src in (lhs, rhs):
            if src in live and last_use.get(src, -1) <= step:
                live.discard(src)
        if len(live) > peak:
            peak = len(live)
    return peak


def _lower_m03_ternary_dag(plan: Mapping[str, Any], limits: AdapterLimits) -> LoweredPlan:
    required = frozenset({"num_inputs", "ops", "out"})
    _require_strict_keys(plan, required=required, context="m03_ternary_dag")

    num_inputs = _require_int(
        plan["num_inputs"], name="num_inputs", minimum=1, maximum=limits.m03_max_inputs
    )
    raw_ops = plan["ops"]
    if not isinstance(raw_ops, list):
        raise AdapterRejectionError("ops must be a list of [op, lhs, rhs] triples")
    if len(raw_ops) > limits.m03_max_ops:
        raise AdapterRejectionError(
            f"ops length {len(raw_ops)} exceeds limit {limits.m03_max_ops}"
        )

    raw_out = plan["out"]
    if not isinstance(raw_out, list) or len(raw_out) == 0:
        raise AdapterRejectionError("out must be a non-empty list of wire indices")
    if len(raw_out) > limits.m03_max_outputs:
        raise AdapterRejectionError(
            f"out length {len(raw_out)} exceeds limit {limits.m03_max_outputs}"
        )

    ops: list[tuple[str, int, int]] = []
    # Symbolic coefficient vectors (exact integer arithmetic) with overflow guard.
    wires: list[list[int]] = [
        [1 if j == i else 0 for j in range(num_inputs)] for i in range(num_inputs)
    ]
    max_coeff_seen = 1

    for idx, entry in enumerate(raw_ops):
        if not isinstance(entry, list) or len(entry) != 3:
            raise AdapterRejectionError(f"ops[{idx}] must be a 3-element list [op, lhs, rhs]")
        op_name = _require_choice(entry[0], name=f"ops[{idx}][0]", choices=("add", "sub"))
        max_ref = num_inputs + idx - 1
        lhs = _require_int(entry[1], name=f"ops[{idx}][1]", minimum=0, maximum=max_ref)
        rhs = _require_int(entry[2], name=f"ops[{idx}][2]", minimum=0, maximum=max_ref)
        ops.append((op_name, lhs, rhs))

        vec_l = wires[lhs]
        vec_r = wires[rhs]
        if op_name == "add":
            vec_new = [a + b for a, b in zip(vec_l, vec_r)]
        else:
            vec_new = [a - b for a, b in zip(vec_l, vec_r)]
        local_max = max((abs(c) for c in vec_new), default=0)
        if local_max > limits.m03_max_coeff_abs:
            raise AdapterRejectionError(
                f"Coefficient magnitude {local_max} at ops[{idx}] exceeds bound "
                f"{limits.m03_max_coeff_abs}"
            )
        if local_max > max_coeff_seen:
            max_coeff_seen = local_max
        wires.append(vec_new)

    max_wire = num_inputs + len(ops) - 1
    outputs = [
        _require_int(out_idx, name=f"out[{i}]", minimum=0, maximum=max_wire)
        for i, out_idx in enumerate(raw_out)
    ]

    peak_registers = _compute_peak_registers(num_inputs, ops, outputs)
    if peak_registers > limits.m03_max_registers:
        raise AdapterRejectionError(
            f"Peak live registers {peak_registers} exceeds limit {limits.m03_max_registers}"
        )

    canonical_ir: dict[str, Any] = {
        "ir_kind": "r2z_bean_template_ir_v1",
        "template": "m03_ternary_dag",
        "race_id": "M03",
        "num_inputs": num_inputs,
        "ops": [[op_name, lhs, rhs] for op_name, lhs, rhs in ops],
        "out": outputs,
    }
    digest = sha256_hex(canonical_json_bytes(canonical_ir))
    return LoweredPlan(
        adapter_schema_version=ADAPTER_SCHEMA_VERSION,
        template="m03_ternary_dag",
        race_id="M03",
        timing_only=False,
        changes_work_metric=True,
        requires_lean_proof=True,
        proof_verified=False,
        compilation_is_proof=False,
        work_metric_name="binary_add_sub_ops",
        work_metric_value=len(ops),
        canonical_ir=canonical_ir,
        canonical_ir_sha256=digest,
        resource_summary={
            "num_inputs": num_inputs,
            "num_outputs": len(outputs),
            "op_count": len(ops),
            "peak_registers": peak_registers,
            "max_coeff_abs": max_coeff_seen,
        },
        trust_boundary_note=(
            "Lowering verifies acyclicity, op bounds, coefficient magnitudes, and "
            "live-register cap only. Matrix equivalence requires Lean proof replay."
        ),
    )


def lower_plan(
    template: str,
    raw_input: bytes | str | Mapping[str, Any],
    *,
    limits: AdapterLimits | None = None,
) -> LoweredPlan:
    """Validate bounded JSON against a reviewed template and produce canonical IR."""
    eff = limits if limits is not None else AdapterLimits()
    if template not in ALLOWED_TEMPLATES:
        raise AdapterRejectionError(
            f"Unsupported template {template!r}; allowed: {sorted(ALLOWED_TEMPLATES)}"
        )

    if isinstance(raw_input, (bytes, bytearray, str)):
        parsed = parse_bounded_json(raw_input, limits=eff)
    elif isinstance(raw_input, Mapping):
        # Round-trip through strict JSON serialization/deserialization to catch
        # non-finite floats, non-string keys, nested depth, and forbidden tokens.
        try:
            encoded = canonical_json_bytes(dict(raw_input))
        except (TypeError, ValueError) as exc:
            raise AdapterRejectionError(f"Plan mapping is not valid strict JSON: {exc}") from exc
        parsed = parse_bounded_json(encoded, limits=eff)
    else:
        raise AdapterRejectionError(
            f"Unsupported raw_input type {type(raw_input).__name__}; expected JSON or mapping"
        )

    if not isinstance(parsed, Mapping):
        raise AdapterRejectionError("Template plan payload must be a JSON object")

    if template == "a01_causal_tile":
        return _lower_a01_causal_tile(parsed, eff)
    if template == "m01_gemv_sched":
        return _lower_m01_gemv_sched(parsed, eff)
    if template == "m02_gemm_sched":
        return _lower_m02_gemm_sched(parsed, eff)
    if template == "m03_ternary_dag":
        return _lower_m03_ternary_dag(parsed, eff)
    raise AdapterRejectionError(f"Unhandled template: {template!r}")


def _run_version_probe(binary: str, timeout_seconds: float) -> str | None:
    try:
        proc = subprocess.run(
            [binary, "--version"],
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
            shell=False,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    output = (proc.stdout or proc.stderr or "").strip()
    return output.splitlines()[0] if output else None


def _installed_bean_lang_version() -> str | None:
    try:
        return importlib.metadata.version("bean-lang")
    except importlib.metadata.PackageNotFoundError:
        return None


def _check_bean_lean_workspace() -> tuple[bool, str | None]:
    env_dir = os.environ.get("BEAN_LEAN_DIR")
    if env_dir:
        cand = Path(env_dir).expanduser()
        has_lake = (cand / "lakefile.lean").is_file() or (cand / "lakefile.toml").is_file()
        return has_lake, str(cand)
    try:
        import bean_verify_strict  # type: ignore[import-not-found]
    except ImportError:
        return False, None
    lean_dir = getattr(bean_verify_strict, "LEAN_DIR", None)
    if lean_dir is None:
        return False, None
    cand = Path(lean_dir)
    has_lake = (cand / "lakefile.lean").is_file() or (cand / "lakefile.toml").is_file()
    return has_lake, str(cand)


def render_reviewed_bean_source(lowered_plan: LoweredPlan) -> str | None:
    """Render minimal reviewed .bean source from validated canonical integers only.

    Never interpolates participant strings. Returns None for templates whose full
    forward+backward Bean 0.5.3 source representation is not yet reviewed.
    Compilation or typechecking of the returned source is NEVER a proof.
    """
    if not isinstance(lowered_plan, LoweredPlan):
        raise AdapterRejectionError("render_reviewed_bean_source requires a LoweredPlan")
    ir = lowered_plan.canonical_ir

    if lowered_plan.template == "m03_ternary_dag":
        num_inputs = int(ir["num_inputs"])
        ops = ir["ops"]
        out = ir["out"]
        lines = [
            f"bean r2z_m03_dag(x: i32[B, {num_inputs}]) -> (y: i32[B, {len(out)}]) {{",
            "  par p in 0..B {",
        ]
        for idx in range(num_inputs):
            lines.append(f"    let w{idx} = x[p, {idx}]")
        for step, entry in enumerate(ops):
            op_name, lhs, rhs = entry[0], int(entry[1]), int(entry[2])
            if op_name not in ("add", "sub"):
                raise AdapterRejectionError(f"Unsupported op in canonical IR: {op_name!r}")
            sym = "+" if op_name == "add" else "-"
            lines.append(f"    let w{num_inputs + step} = w{lhs} {sym} w{rhs}")
        for out_idx, wire in enumerate(out):
            lines.append(f"    y[p, {out_idx}] := w{int(wire)}")
        lines.extend(["  }", "}"])
        return "\n".join(lines) + "\n"

    if lowered_plan.template == "m01_gemv_sched":
        # Semantics-only projection (schedule metadata sits outside Bean math semantics).
        return (
            "bean r2z_m01_gemv(W: bf16[M, K], x: bf16[1, K]) -> (y: bf16[M]) {\n"
            "  par row in 0..M {\n"
            "    let acc = contract(W[row, :], x[0, :]^T)\n"
            "    y[row] := acc\n"
            "  }\n"
            "}\n"
        )

    return None


def typecheck_with_bean_cpu(lowered_plan: LoweredPlan) -> dict[str, Any]:
    """Run CPU-only bean_ast + bean_typecheck on internally rendered template source.

    Does NOT invoke GPU backends, does NOT touch participant source files, and
    NEVER establishes formal correctness or a race record.
    """
    source = render_reviewed_bean_source(lowered_plan)
    if source is None:
        return {
            "available": _installed_bean_lang_version() is not None,
            "passed": None,
            "bean_version": _installed_bean_lang_version(),
            "reason": f"No reviewed CPU typecheck emitter for template {lowered_plan.template!r}",
            "is_proof": False,
            "compilation_is_proof": False,
        }
    try:
        import bean_ast  # type: ignore[import-not-found]
        import bean_typecheck  # type: ignore[import-not-found]
    except ImportError:
        return {
            "available": False,
            "passed": None,
            "bean_version": None,
            "reason": "bean-lang Python modules not installed",
            "is_proof": False,
            "compilation_is_proof": False,
        }

    try:
        program = bean_ast.parse_bean_source(source)
        bean_typecheck.typecheck_program(program)
    except Exception as exc:  # pragma: no cover - defensive boundary around upstream parser
        return {
            "available": True,
            "passed": False,
            "bean_version": _installed_bean_lang_version(),
            "reason": f"Bean CPU parse/typecheck failed: {type(exc).__name__}: {exc}",
            "is_proof": False,
            "compilation_is_proof": False,
        }

    return {
        "available": True,
        "passed": True,
        "bean_version": _installed_bean_lang_version(),
        "program_name": program.name,
        "reason": "CPU parse+typecheck passed on internal template source (NOT a proof)",
        "is_proof": False,
        "compilation_is_proof": False,
    }


def probe_host_toolchain(
    *,
    beanc_path: str | None = None,
    lean_path: str | None = None,
    pins_path: Path | None = None,
    timeout_seconds: float = 5.0,
) -> dict[str, Any]:
    """Probe local host availability of bean-lang, beanc, Lean, and Bean Lean workspace."""
    pins = load_upstream_pins(pins_path)
    bean_pin = pins["bean"]
    pinned_lean = str(bean_pin["required_lean_version"])
    pypi_version = _installed_bean_lang_version()

    resolved_beanc = beanc_path if beanc_path is not None else shutil.which("beanc")
    if resolved_beanc is not None and not Path(resolved_beanc).is_file():
        resolved_beanc = None
    beanc_version = (
        _run_version_probe(resolved_beanc, timeout_seconds) if resolved_beanc else None
    )

    resolved_lean = lean_path if lean_path is not None else shutil.which("lean")
    if resolved_lean is not None and not Path(resolved_lean).is_file():
        resolved_lean = None
    lean_raw = _run_version_probe(resolved_lean, timeout_seconds) if resolved_lean else None
    lean_match = _LEAN_VERSION_REGEX.search(lean_raw or "") or _SEMVER_REGEX.search(lean_raw or "")
    observed_lean_version = lean_match.group(1) if lean_match else None

    beanc_semver_match = _SEMVER_REGEX.search(beanc_version or "")
    parsed_beanc_semver = beanc_semver_match.group(1) if beanc_semver_match else None
    effective_bean_version = parsed_beanc_semver if beanc_path is not None else (pypi_version or parsed_beanc_semver)
    lean_workspace_present, lean_workspace_dir = _check_bean_lean_workspace()

    return {
        "pinned_bean_commit": bean_pin["commit"],
        "pinned_bean_release": bean_pin["release_tag"],
        "pinned_bean_pypi_version": bean_pin.get("pypi_version", bean_pin["release_tag"].lstrip("v")),
        "pinned_lean_version": pinned_lean,
        "bean_pypi_version": pypi_version,
        "bean_version": effective_bean_version,
        "beanc_path": resolved_beanc,
        "beanc_version": beanc_version,
        "beanc_available": resolved_beanc is not None and beanc_version is not None,
        "lean_path": resolved_lean,
        "lean_version": observed_lean_version,
        "lean_version_raw": lean_raw,
        "lean_matches_pin": observed_lean_version == pinned_lean,
        "lean_version_mismatch": observed_lean_version is not None and observed_lean_version != pinned_lean,
        "lean_workspace_present": lean_workspace_present,
        "lean_workspace_dir": lean_workspace_dir,
    }


def verify_with_bean_strict(
    lowered_plan: LoweredPlan,
    *,
    beanc_path: str | None = None,
    lean_path: str | None = None,
    pins_path: Path | None = None,
    timeout_seconds: float = 30.0,
) -> BeanStrictResult:
    """Attempt strict_v1 verification against pinned upstream bean-lang / beanc.

    Always fails closed with status="unavailable", verified=False, downgraded=False
    when beanc is missing, does not match the pinned revision, Lean does not match
    v4.36.0, the Bean Lean Lake workspace is absent, or the reviewed full-contract
    serializer/sandbox is not enabled. Never downgrades to non-strict compilation
    and never treats compilation or typechecking as proof.
    """
    if not isinstance(lowered_plan, LoweredPlan):
        raise AdapterRejectionError("verify_with_bean_strict requires a LoweredPlan")

    probe = probe_host_toolchain(
        beanc_path=beanc_path,
        lean_path=lean_path,
        pins_path=pins_path,
        timeout_seconds=min(timeout_seconds, 10.0),
    )
    pinned_commit = str(probe["pinned_bean_commit"])
    pinned_release = str(probe["pinned_bean_release"])
    pinned_lean = str(probe["pinned_lean_version"])
    strict_mode = str(load_upstream_pins(pins_path)["bean"]["verifier_mode"])
    beanc_installed = bool(probe["beanc_available"])
    lean_mismatch = bool(probe["lean_version_mismatch"])
    lean_workspace_present = bool(probe["lean_workspace_present"])
    bean_version = probe["bean_version"]

    typecheck_info = typecheck_with_bean_cpu(lowered_plan) if beanc_installed and beanc_path is None else None
    typecheck_passed = typecheck_info["passed"] if typecheck_info is not None else None

    def _unavailable(reason: str) -> BeanStrictResult:
        return BeanStrictResult(
            status="unavailable",
            verified=False,
            strict_mode=strict_mode,
            downgraded=False,
            reason=reason,
            pinned_bean_commit=pinned_commit,
            pinned_bean_release=pinned_release,
            pinned_lean_version=pinned_lean,
            observed_bean_path=probe["beanc_path"],
            observed_bean_version=probe["beanc_version"],
            observed_lean_version=probe["lean_version"],
            plan_sha256=lowered_plan.canonical_ir_sha256,
            bean_version=bean_version,
            beanc_installed=beanc_installed,
            lean_version_mismatch=lean_mismatch,
            lean_workspace_present=lean_workspace_present,
            typecheck_passed=typecheck_passed,
        )

    if not beanc_installed:
        return _unavailable(
            f"Pinned beanc ({pinned_release}, commit {pinned_commit[:12]}) is not installed on host"
        )

    observed_bean_version = str(probe["beanc_version"] or "")
    pin_version = pinned_release.lstrip("v")
    if (
        pinned_release not in observed_bean_version
        and pin_version not in observed_bean_version
        and pinned_commit[:12] not in observed_bean_version
    ):
        return _unavailable(
            f"beanc revision mismatch: observed {observed_bean_version!r}, "
            f"expected {pinned_release} / {pinned_commit[:12]}"
        )

    if not probe["lean_matches_pin"]:
        return _unavailable(
            f"Lean toolchain mismatch: observed {probe['lean_version']!r}, "
            f"expected pinned {pinned_lean} (leanprover/lean4:v{pinned_lean})"
        )

    if not lean_workspace_present:
        return _unavailable(
            f"Bean {pinned_release} Lean Lake workspace not found "
            "(PyPI wheel omits lean/; set BEAN_LEAN_DIR to pinned checkout)"
        )

    # Even if binaries and Lean workspace match, do not claim strict verification until
    # the reviewed full-contract serializer and isolated offline sandbox are approved.
    return _unavailable(
        f"Reviewed {pinned_release} beanc --verify-strict serializer and isolated sandbox are not yet "
        "enabled in this repository; refusing to downgrade or emit an unverified pass"
    )
