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
from checkers import new_family_adapters as _nfa

SBEAN_VERSION = 1
SBEAN_V2_VERSION = 2
SUPPORTED_SBEAN_VERSIONS: frozenset[int] = frozenset({1, 2})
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
MAX_SBEAN_V2_BYTES = 131_072
MAX_SBEAN_V2_LINES = 2_400
MAX_SBEAN_DEPTH = 16
MAX_SBEAN_CAPSULE_STAGES = 16
MAX_SBEAN_ARRAY_LEN = 256
DEFAULT_MAX_LOOP_NESTING_DEPTH = 4
DEFAULT_SYMBOLIC_DIM_BOUNDS: dict[str, int] = {"B": 16}

# Safe Bean v2 (#@kind alg / #@kind bound) structural ceilings.
MAX_ALG_PERM_LEN = 4_096
MAX_ALG_NET_WIDTH = 256
MAX_ALG_WIRES = 4_096
MAX_ALG_DAG_IO = 1_024
MAX_ALG_DAG_NODES = 4_096
MAX_ALG_SCALE_ABS = 1_000_000
MAX_ALG_CERT_NODES = 64
MAX_ALG_LEAF_WIDTH = 8
MAX_ALG_LEAF_WIRES = 64
MAX_ALG_MERGE_WIRES = 128
MAX_ALG_GRID_DIM = 65_536
MAX_ALG_TILES = 4_096
MAX_ALG_GROUPS = 1_024
MAX_ALG_GROUP_ROWS = 1_048_576
MAX_ALG_GROUP_TILE_H = 1_024
MAX_ALG_GROUP_TILE_COUNT = 65_536
MAX_ALG_CODEC_ITEMS = 4_096
MAX_ALG_CODEC_WORD_MAX = (1 << 64) - 1
MAX_ALG_CODEC_INT_ABS = 10**12
MAX_ALG_WITNESS_ITEMS = 4_096
MAX_ALG_WITNESS_MATRIX_DIM = 128
MAX_ALG_WITNESS_INT_ABS = 10**12
MAX_ALG_BITDAG_INPUTS = 8
MAX_ALG_BITDAG_OUTPUTS = 16
MAX_ALG_BITDAG_OPS = 256
MAX_ALG_TROPDAG_INPUTS = 16
MAX_ALG_TROPDAG_OUTPUTS = 16
MAX_ALG_TROPDAG_OPS = 256
MAX_ALG_TROPDAG_CONST_ABS = 10_000
MAX_ALG_MEMSCHED_CAPACITY = 64
MAX_ALG_MEMSCHED_INSTRS = 512
MAX_ALG_MEMSCHED_ID = 255
MAX_ALG_FUSION_CAPACITY = 256
MAX_ALG_FUSION_INSTRS = 1024
MAX_ALG_FUSION_ID = 255
MAX_ALG_COMMSCHED_RANKS = 32
MAX_ALG_COMMSCHED_CHUNKS = 64
MAX_ALG_COMMSCHED_ROUNDS = 64
MAX_ALG_COMMSCHED_TRANSFERS = 1024
MAX_ALG_BILIN_DIM = 128
MAX_ALG_BILIN_RANK = 256
MAX_ALG_BILIN_DENOM = 1_000_000
MAX_ALG_BILIN_COEFF_ABS = 1_000_000
MAX_ALG_POLY_SCALE = 1_000_000_000
MAX_ALG_POLY_STEPS = 20
MAX_ALG_POLY_DEGREE = 9
MAX_ALG_POLY_COEFF_ABS = 10**12
MAX_ALG_QUANT_IO = 128
MAX_ALG_QUANT_OPS = 1024
MAX_ALG_QUANT_SHIFT = 12
ALLOWED_QUANT_OPS: frozenset[str] = frozenset({"add", "sub", "neg", "shl"})
MAX_ALG_DYN_MASK_DIM = 64
MAX_ALG_DYN_MASK_TILES = 512
MAX_ALG_DYN_MASK_RESIDUAL = 4096
MAX_ALG_DYN_MASK_COST = 1_000_000_000
# Wave D expressive verifier ceilings.
MAX_ALG_POLY_DAG_NODES = 256
MAX_ALG_POLY_DAG_OUTPUTS = 16
MAX_ALG_POLY_DAG_TERMS = 64
MAX_ALG_POLY_DAG_COEFF_ABS = 10**12
MAX_ALG_POLY_DAG_DENOM = 10**12
MAX_ALG_HIER_REG_CAP = 512
MAX_ALG_HIER_SRAM_CAP = 4096
MAX_ALG_HIER_INSTRS = 1024
MAX_ALG_HIER_ID = 511
ALLOWED_HIER_OPS: frozenset[str] = frozenset(
    {
        "hbm_load",
        "hbm_store",
        "sram_load",
        "sram_store",
        "compute",
        "recompute",
        "free_reg",
        "free_sram",
    }
)
MAX_ALG_COMM_COMP_RANKS = 32
MAX_ALG_COMM_COMP_CHUNKS = 64
MAX_ALG_COMM_COMP_TASKS = 256
MAX_ALG_COMM_COMP_EVENTS = 1024
MAX_ALG_GRAPH_ELIM_LEN = 256
ALLOWED_GRAPH_ELIM_MODES: frozenset[str] = frozenset({"jacobian", "fill_in"})
MAX_ALG_COMM_COMP_SLOT = 100_000
_POLY_DAG_NODE_RE = re.compile(r"^n(0|[1-9][0-9]*)$")
ALLOWED_BITDAG_COST_MODES: frozenset[str] = frozenset({"total", "nonlinear"})
ALLOWED_BITDAG_OPS: dict[str, int] = {
    "and": 2,
    "or": 2,
    "xor": 2,
    "not": 1,
    "const": 1,
}
ALLOWED_TROPDAG_SEMIRINGS: frozenset[str] = frozenset({"min_plus", "max_plus"})
ALLOWED_MEMSCHED_OPS: frozenset[str] = frozenset({"load", "compute", "store", "evict"})
ALLOWED_COMMSCHED_OPS: frozenset[str] = frozenset({"send", "reduce"})
_BIT_TROP_VAR_RE = re.compile(r"^x(0|[1-9][0-9]*)$")
_BIT_TROP_TMP_RE = re.compile(r"^t(0|[1-9][0-9]*)$")
ALLOWED_DAG_OPS: dict[str, int] = {
    "neg": 1,
    "add": 2,
    "sub": 2,
    "mul": 2,
    "scale": 2,
    "min": 2,
    "max": 2,
    "xor": 2,
    "select": 3,
}
ALLOWED_ALG_CODEC_MODES: frozenset[str] = frozenset({"bitpack", "delta", "rle"})
ALLOWED_ALG_WITNESS_KINDS: frozenset[str] = frozenset(
    {
        "shortest_path",
        "apsp",
        "bellman_ford",
        "max_flow",
        "bipartite_matching",
        "scc",
        "triangle_count",
        "mst",
        "stable_sort",
        "edit_distance",
        "edit_script",
        "route_plan",
        "multi_path",
    }
)
_WITNESS_CANONICAL_FIELD_ORDER: dict[str, tuple[str, ...]] = {
    "shortest_path": ("path", "pot"),
    "apsp": ("dist", "parent"),
    "bellman_ford": ("mode", "dist", "parent", "reachPath", "cyclePath"),
    "max_flow": ("flow", "cut"),
    "bipartite_matching": ("matching", "coverLeft", "coverRight"),
    "scc": ("comp", "topo", "compWalks"),
    "triangle_count": ("triangles",),
    "mst": ("treeEdgeIndices", "depth", "parentEdge", "cyclePaths"),
    "stable_sort": ("perm",),
    "edit_distance": ("script", "dp"),
    "edit_script": ("script",),
    "route_plan": ("path",),
    "multi_path": ("paths",),
}
_OPEN_RACES_PATH = (
    Path(__file__).resolve().parent.parent.parent / "challenges" / "open_races.json"
)
ALLOWED_SORT_OPS: frozenset[str] = frozenset(
    {"sort_asc", "sort_desc", "argsort_asc", "argsort_desc"}
)
ALLOWED_BOUND_STRATEGIES: frozenset[str] = frozenset(
    {
        "exhaustive_finite",
        "inequality",
        "combinatorial",
        "sat_unsat",
        "compositional",
        "lean_theorem",
        "star_egress_tail_lb",
        "dynamic_mask_dual",
        "affine_midpoint",
        "pipeline_release_tail",
        "weighted_ingress_cut",
        "full_allreduce_transfer",
        "nonnegative_nat_zero_cost",
    }
)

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
V2_HEADER_KEYS_ORDER: tuple[str, ...] = (
    "sbean",
    "kind",
    "race",
    "spec_version",
    "case",
    "parent",
)
ALLOWED_KINDS: frozenset[str] = frozenset({"bean", "cbean"})
ALLOWED_V2_KINDS: frozenset[str] = frozenset({"alg", "bound", "bean", "cbean", "opt"})

# Explicit positive AST allowlist verified against bean-lang==0.5.3 bean_ast (30/35 classes).
# Includes bounded WhileTileStmt (strict constant max_iters) and bounded SortExpr
# (charged N*ceil(log2(max(2, N)))), while keeping Oracle/Assume/Rand/Absent strictly rejected.
ALLOWED_BEAN_AST_NODES: frozenset[str] = frozenset(
    {
        "BeanProgram",
        "Param",
        "ParStmt",
        "ForStmt",
        "WhileTileStmt",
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
        "SortExpr",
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
_RACE_ID_RE = re.compile(r"^(?:[A-Z][0-9]{2}|(?:CL|AD|SP)[0-9]{2}|ML[0-9]{3}|G4-[0-9]{2}|XLR8-[A-Z]{2}[0-9]{2}|demo-(?:spmv|causal|ternary))$")
_OPT_RACE_ID_RE = re.compile(r"^OPT-(?:[0-9]{2}|[A-Z0-9][A-Z0-9-]{0,15})$")
MAX_SBEAN_OPT_BYTES = 16_384
MAX_SBEAN_OPT_LINES = 256
MAX_SBEAN_OPT_DEPTH = 4
MAX_SBEAN_OPT_EXPR_LEN = 160
MAX_SBEAN_OPT_EXPR_NODES = 48
MAX_SBEAN_OPT_POP_SIZE = 64
MAX_SBEAN_OPT_ELITE_COUNT = 16
MAX_SBEAN_OPT_ISLANDS = 8
MAX_SBEAN_OPT_STATE_BYTES = 65_536
MAX_SBEAN_OPT_HISTORY_ENTRIES = 64
_OPT_IDENT_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")
_OPT_FORBIDDEN_RE = re.compile(
    r"(?:\b(?:exec|eval|import|open|subprocess|socket|callback|hook|oracle|assume|extern|"
    r"evaluator_source|hidden_optima|lambda|class|def|__import__|globals|locals)\b|"
    r"(?:https?|file|ftp|ssh)://|\.\.|__|(?<![A-Za-z0-9_])(?:NaN|-?Infinity)(?![A-Za-z0-9_]))",
    re.IGNORECASE,
)
_OPT_ALLOWED_EXPR_VARS: frozenset[str] = frozenset(
    {"step", "progress", "temp", "delta", "accept_rate", "scale", "stale", "diversity", "surrogate_err", "pi", "e"}
)
_OPT_ALLOWED_EXPR_FUNCS: frozenset[str] = frozenset(
    {"min", "max", "abs", "exp", "log", "cos", "sin", "sqrt", "if_lt"}
)
_OPT_CONTRACTS_PATH = (
    Path(__file__).resolve().parent.parent.parent / "challenges" / "rsi_at_home" / "contracts.json"
)
_CASE_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,31}$")
_POSITIVE_INT_RE = re.compile(r"^[1-9][0-9]{0,5}$")
_ENTRY_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")
_RANGE_RE = re.compile(r"\b(?:0|[1-9][0-9]*)\.\.[A-Za-z0-9_]+\b")
_BEAN_DECL_RE = re.compile(r"^\s*bean\s+[A-Za-z_][A-Za-z0-9_]*\s*\(", re.MULTILINE)
_LOOP_HEADER_RE = re.compile(
    r"\b(?:for|par|tile_fold|scan_fold)\s+[A-Za-z_][A-Za-z0-9_]*\s+in\s+(0|[1-9][0-9]*)\.\.([A-Za-z0-9_]+)\b"
)
_WHILE_TILE_INDEXED_RE = re.compile(
    r"\bwhile_tile\s+[A-Za-z_][A-Za-z0-9_]*\s+in\s+0\.\.([A-Za-z0-9_]+)\b"
)
_WHILE_TILE_MAX_ITERS_RE = re.compile(r"\bmax_iters\s+([A-Za-z0-9_-]+)\b")
_SORT_CALL_RE = re.compile(r"\b(sort_asc|sort_desc|argsort_asc|argsort_desc)\s*\(")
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


SAMPLE_SBEAN_N03_V2: str = """\
#@sbean version=2
#@kind alg
#@race N03
#@spec_version 2
#@case N03-1
#@parent baseline
alg n03_case1_example {
  perm row_order[16] = [13, 1, 5, 9, 6, 10, 2, 14, 7, 3, 11, 15, 0, 12, 4, 8];
  schedule spmv_sched(rows: 16) {
    visit row_order;
    restore identity;
  }
}
"""

SAMPLE_SBEAN_O02_V1: str = """\
#@sbean version=2
#@kind alg
#@race O02
#@spec_version 1
#@case O02-1
#@parent baseline
alg o02_case1_example {
  network topk_net(width: 16, top_k: 3) {
    cmp(0, 1); cmp(2, 3); cmp(0, 2); cmp(1, 3); cmp(1, 2);
    cmp(4, 5); cmp(6, 7); cmp(4, 6); cmp(5, 7); cmp(5, 6);
    cmp(0, 4); cmp(2, 6); cmp(2, 4); cmp(1, 5); cmp(1, 2);
    cmp(8, 9); cmp(10, 11); cmp(8, 10); cmp(9, 11); cmp(9, 10);
    cmp(12, 13); cmp(14, 15); cmp(12, 14); cmp(13, 15); cmp(13, 14);
    cmp(8, 12); cmp(10, 14); cmp(10, 12); cmp(9, 13); cmp(9, 10);
    cmp(0, 8); cmp(2, 10); cmp(2, 8); cmp(1, 9); cmp(1, 2);
  }
  cert topk_cert {
    leaf n0(width: 4, top_k: 3) {
      cmp(0, 1); cmp(2, 3); cmp(0, 2); cmp(1, 3); cmp(1, 2);
    };
    merge n1(left: n0, right: n0, top_k: 3) {
      cmp(0, 3); cmp(2, 5); cmp(2, 3); cmp(1, 4); cmp(1, 2);
    };
    merge n2(left: n1, right: n1, top_k: 3) {
      cmp(0, 3); cmp(2, 5); cmp(2, 3); cmp(1, 4); cmp(1, 2);
    };
    root n2;
  }
}
"""


class SBeanError(AdapterRejectionError):
    """Raised when a `.sbean` v1/v2 document fails format, safety, allowlist, or DAG checks."""

    def __init__(
        self,
        message: str,
        *,
        line: int | None = None,
        col: int | None = None,
        rejection_category: str = "invalid_syntax",
    ) -> None:
        self.line = line
        self.col = col
        self.rejection_category = rejection_category
        if line is not None and col is not None and not message.startswith(f"line {line}:{col}:"):
            full = f"line {line}:{col}: {message}"
        elif line is not None and not message.startswith(f"line {line}:"):
            full = f"line {line}: {message}"
        else:
            full = message
        super().__init__(full)


@dataclass(frozen=True)
class SBeanHeader:
    """Validated `#@sbean` v1 or v2 header block."""

    version: int
    kind: str  # "alg" | "bound" | "bean" | "cbean"
    race: str
    spec_version: int
    parent: str | None
    case: str | None = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "version": self.version,
            "kind": self.kind,
            "race": self.race,
            "spec_version": self.spec_version,
            "parent": self.parent,
        }
        if self.version >= 2 or self.case is not None:
            out["case"] = self.case
        return out


@dataclass(frozen=True)
class SBeanDocument:
    """Parsed `.sbean` v1/v2 document split into header and normalized body."""

    header: SBeanHeader
    body: str
    raw_bytes_len: int
    line_count: int
    sha256: str
    body_start_line: int = 6


@dataclass(frozen=True)
class AlgPermDecl:
    name: str
    length: int
    values: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgScheduleDecl:
    name: str
    rows: int
    visit_perm: str
    restore_mode: str  # "identity" or perm ident
    line: int
    col: int


@dataclass(frozen=True)
class AlgNetworkDecl:
    name: str
    width: int
    top_k: int
    wires: tuple[tuple[int, int], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgDagRef:
    kind: str  # "in" | "node"
    value: int | str


@dataclass(frozen=True)
class AlgDagNode:
    name: str
    op: str
    args: tuple[AlgDagRef, ...]
    line: int
    col: int
    coeff: int | None = None


@dataclass(frozen=True)
class AlgDagDecl:
    name: str
    inputs: int
    outputs: int
    nodes: tuple[AlgDagNode, ...]
    out_refs: tuple[AlgDagRef, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgTileRect:
    row_start: int
    row_end: int
    col_start: int
    col_end: int
    line: int
    col: int


@dataclass(frozen=True)
class AlgTilesDecl:
    name: str
    rows: int
    cols: int
    tiles: tuple[AlgTileRect, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgGroupEntry:
    group_id: int
    actual_rows: int
    tile_height: int
    tile_count: int
    line: int
    col: int


@dataclass(frozen=True)
class AlgGroupsDecl:
    name: str
    num_groups: int
    groups: tuple[AlgGroupEntry, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgCodecDecl:
    name: str
    mode: str  # "bitpack" | "delta" | "rle"
    length: int
    bit_width: int | None
    words: tuple[int, ...]
    first: int | None
    deltas: tuple[int, ...]
    runs: tuple[tuple[int, int], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgWitnessDecl:
    name: str
    kind: str
    fields: tuple[tuple[str, Any], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgCertLeaf:
    name: str
    width: int
    top_k: int
    wires: tuple[tuple[int, int], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgCertMerge:
    name: str
    left: str
    right: str
    top_k: int
    merge_wires: tuple[tuple[int, int], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgCertPartitionMerge:
    name: str
    left: str
    right: str
    left_wires: tuple[int, ...]
    right_wires: tuple[int, ...]
    top_k: int
    merge_wires: tuple[tuple[int, int], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgCertExtractMax:
    name: str
    width: int
    top_k: int
    line: int
    col: int


AlgCertNode = AlgCertLeaf | AlgCertMerge | AlgCertPartitionMerge | AlgCertExtractMax


@dataclass(frozen=True)
class AlgCertDecl:
    name: str
    nodes: tuple[AlgCertNode, ...]
    root: str
    line: int
    col: int


@dataclass(frozen=True)
class AlgBitDagOp:
    index: int
    op: str  # "and" | "or" | "xor" | "not" | "const"
    args: tuple[int, ...]  # register indices (0..N-1=x, N+k=t) or (0|1,) for const
    line: int
    col: int


@dataclass(frozen=True)
class AlgBitDagDecl:
    name: str
    inputs: int
    outputs: int
    cost_mode: str  # "total" | "nonlinear"
    ops: tuple[AlgBitDagOp, ...]
    out_refs: tuple[int, ...]  # length outputs, indexed by out[j]
    line: int
    col: int


@dataclass(frozen=True)
class AlgTropDagOp:
    index: int
    op: str  # "add" | "min" | "max"
    args: tuple[int, ...]  # (ref, signed_const) for add; (ref_a, ref_b) for min/max
    line: int
    col: int


@dataclass(frozen=True)
class AlgTropDagDecl:
    name: str
    inputs: int
    outputs: int
    semiring: str  # "min_plus" | "max_plus"
    ops: tuple[AlgTropDagOp, ...]
    out_refs: tuple[int, ...]  # length outputs, indexed by out[j]
    line: int
    col: int


@dataclass(frozen=True)
class AlgMemSchedInstr:
    op: str  # "load" | "compute" | "store" | "evict"
    item_id: int
    line: int
    col: int


@dataclass(frozen=True)
class AlgMemSchedDecl:
    name: str
    capacity: int
    allow_recompute: bool
    instrs: tuple[AlgMemSchedInstr, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgFusionRematDAGDecl:
    name: str
    capacity: int
    allow_recompute: bool
    instrs: tuple[AlgMemSchedInstr, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgCommOp:
    kind: str  # "send" | "reduce"
    src: int
    dst: int
    chunk: int
    line: int
    col: int


@dataclass(frozen=True)
class AlgCommRound:
    ops: tuple[AlgCommOp, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgCommSchedDecl:
    name: str
    ranks: int
    chunks: int
    rounds: tuple[AlgCommRound, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgBilinTerm:
    u: tuple[tuple[int, int], ...]
    v: tuple[tuple[int, int], ...]
    w: tuple[tuple[int, int], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgBilinTensorDecl:
    name: str
    n_a: int
    n_b: int
    n_c: int
    denom: int
    terms: tuple[AlgBilinTerm, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgPolyApproxStep:
    coeffs: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgPolyApproxDecl:
    name: str
    scale: int
    steps: tuple[AlgPolyApproxStep, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgQuantOp:
    index: int
    op: str  # "add" | "sub" | "neg" | "shl"
    args: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgQuantLinearDecl:
    name: str
    inputs: int
    outputs: int
    ops: tuple[AlgQuantOp, ...]
    out_refs: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgMaskTile:
    kind: str  # "full" | "partial"
    r0: int
    c0: int
    h: int
    w: int
    residual: tuple[tuple[int, int], ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgDynMaskCoverDecl:
    name: str
    num_q: int
    num_k: int
    tiles: tuple[AlgMaskTile, ...]
    claimed_cost: int | None
    line: int
    col: int


@dataclass(frozen=True)
class AlgPolyDagNode:
    index: int
    kind: str  # "var" | "const" | "lincomb" | "mul"
    num: int = 0
    den: int = 1
    terms: tuple[tuple[int, int, int], ...] = ()  # (idx, num, den)
    a: int = 0
    b: int = 0
    line: int = 0
    col: int = 0


@dataclass(frozen=True)
class AlgPolyDagApproxDecl:
    name: str
    outputs: int
    nodes: tuple[AlgPolyDagNode, ...]
    out_refs: tuple[int, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgHierInstr:
    op: str
    item_id: int
    line: int
    col: int


@dataclass(frozen=True)
class AlgHierScheduleDecl:
    name: str
    reg_capacity: int
    sram_capacity: int
    allow_recompute: bool
    instrs: tuple[AlgHierInstr, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgCommCompEvent:
    kind: str  # "send" | "exec"
    start_slot: int
    dur: int
    src: int = 0
    dst: int = 0
    chunk: int = 0
    rank: int = 0
    task_id: int = 0
    line: int = 0
    col: int = 0


@dataclass(frozen=True)
class AlgCommCompScheduleDecl:
    name: str
    ranks: int
    chunks: int
    tasks: int
    events: tuple[AlgCommCompEvent, ...]
    line: int
    col: int


@dataclass(frozen=True)
class AlgGraphElimDecl:
    name: str
    mode: str  # "jacobian" | "fill_in"
    order: tuple[int, ...]
    line: int
    col: int


AlgDecl = (
    AlgPermDecl
    | AlgScheduleDecl
    | AlgNetworkDecl
    | AlgDagDecl
    | AlgCertDecl
    | AlgTilesDecl
    | AlgGroupsDecl
    | AlgCodecDecl
    | AlgWitnessDecl
    | AlgBitDagDecl
    | AlgTropDagDecl
    | AlgMemSchedDecl
    | AlgFusionRematDAGDecl
    | AlgCommSchedDecl
    | AlgBilinTensorDecl
    | AlgPolyApproxDecl
    | AlgQuantLinearDecl
    | AlgDynMaskCoverDecl
    | AlgPolyDagApproxDecl
    | AlgHierScheduleDecl
    | AlgCommCompScheduleDecl
    | AlgGraphElimDecl
    | _nfa.NewFamilyAlgDecl
)


@dataclass(frozen=True)
class AlgModule:
    name: str
    decls: tuple[AlgDecl, ...]
    ast_node_count: int
    max_depth: int
    line: int
    col: int


@dataclass(frozen=True)
class BoundDecl:
    name: str
    strategy: str
    admissible_space: str
    lower_bound: int
    witness: str | None
    line: int
    col: int


@dataclass(frozen=True)
class LoweredRaceIR:
    race_id: str
    header_race: str
    spec_version: int
    case_id: str | None
    parent_id: str | None
    canonical_sbean_sha256: str
    ir_dict: dict[str, Any]
    lowered_ir_sha256: str
    canonical_network_sha256: str | None = None
    proof_strategy: str | None = None


@dataclass(frozen=True)
class SBeanValidationResult:
    """Result of validating a `.sbean` v1/v2 document (never implies formal proof)."""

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
    version: int = 1
    case: str | None = None
    canonical_sbean_sha256: str | None = None

    def to_dict(self) -> dict[str, Any]:
        out = {
            "valid": self.valid,
            "version": self.version,
            "kind": self.kind,
            "race": self.race,
            "spec_version": self.spec_version,
            "case": self.case,
            "parent": self.parent,
            "sha256": self.sha256,
            "canonical_sbean_sha256": self.canonical_sbean_sha256 or self.sha256,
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
        return out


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


def _get_contract_for_race(
    race_id: str,
    *,
    contracts_path: Path | None = None,
    open_races_path: Path | None = None,
) -> dict[str, Any]:
    contracts = _load_contracts_module()
    try:
        return dict(contracts.get_race_contract(race_id, path=contracts_path))
    except KeyError as exc:
        if contracts_path is None:
            open_entry = _load_open_race_entry(race_id, open_races_path=open_races_path)
            is_open_or_internal_pilot = open_entry is not None and (
                open_entry.get("activation_status") == "open"
                or (
                    open_races_path is not None
                    and open_entry.get("activation_status") == "research_backlog_draft"
                    and open_entry.get("internal_only") is True
                    and open_entry.get("source") == "xlr8_internal_pilot"
                )
            )
            if (
                is_open_or_internal_pilot
                and open_entry is not None
                and open_entry.get("source") in ("classical", "ml_frontier", "xlr8_internal_pilot")
                and open_entry.get("requires_backward") is False
                and open_entry.get("production_clearance") == "cleared_clean_room_apache2"
            ):
                return {
                    "accepted_kinds": list(open_entry.get("accepted_kinds", ["alg"])),
                    "requires_backward": False,
                    "resource_limits": {
                        "max_sbean_bytes": MAX_SBEAN_V2_BYTES,
                        "max_sbean_lines": MAX_SBEAN_V2_LINES,
                        "max_ast_nodes": 8192,
                    },
                }
            if re.fullmatch(r"(?:(?:CL|AD|SP)[0-9]{2}|ML[0-9]{3})", race_id):
                draft_cases = Path(__file__).resolve().parents[2] / "challenges" / race_id / "v1" / "cases.json"
                if draft_cases.is_file():
                    return {
                        "accepted_kinds": ["alg"],
                        "activation_status": "draft",
                        "requires_backward": False,
                        "resource_limits": {
                            "max_sbean_bytes": MAX_SBEAN_V2_BYTES,
                            "max_sbean_lines": MAX_SBEAN_V2_LINES,
                            "max_ast_nodes": 8192,
                        },
                    }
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
        "max_sbean_bytes",
        "max_sbean_lines",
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
    race_id: str,
    overrides: Mapping[str, Any] | None = None,
    *,
    include_contract_case_dims: bool = False,
    contracts_path: Path | None = None,
    open_races_path: Path | None = None,
) -> dict[str, Any]:
    contracts = _load_contracts_module()
    merged: dict[str, Any] = dict(contracts.DEFAULT_RESOURCE_LIMITS)
    contract = _get_contract_for_race(
        race_id,
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )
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
    max_bytes: int = MAX_SBEAN_V2_BYTES,
    max_lines: int = MAX_SBEAN_V2_LINES,
) -> tuple[str, int]:
    if isinstance(raw, (bytes, bytearray)):
        raw_bytes = bytes(raw)
        if raw_bytes.startswith(_UTF8_BOM):
            raise SBeanError("UTF-8 BOM is forbidden in .sbean files", line=1, col=1)
        if b"\x00" in raw_bytes:
            raise SBeanError("NUL byte is forbidden in .sbean files", line=1, col=1)
        if len(raw_bytes) > max_bytes:
            raise SBeanError(
                f".sbean size {len(raw_bytes)} bytes exceeds limit {max_bytes}",
                line=1,
                col=1,
                rejection_category="resource_limit_exceeded",
            )
        try:
            text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise SBeanError(f"Invalid UTF-8 in .sbean file: {exc}", line=1, col=1) from exc
        byte_len = len(raw_bytes)
    elif isinstance(raw, str):
        if raw.startswith("\ufeff"):
            raise SBeanError("UTF-8 BOM is forbidden in .sbean files", line=1, col=1)
        if "\x00" in raw:
            raise SBeanError("NUL byte is forbidden in .sbean files", line=1, col=1)
        byte_len = len(raw.encode("utf-8"))
        if byte_len > max_bytes:
            raise SBeanError(
                f".sbean size {byte_len} bytes exceeds limit {max_bytes}",
                line=1,
                col=1,
                rejection_category="resource_limit_exceeded",
            )
        text = raw
    else:
        raise SBeanError(f"Expected str or bytes for .sbean input, got {type(raw).__name__}")

    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    lines = normalized.split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    if len(lines) > max_lines:
        raise SBeanError(
            f".sbean line count {len(lines)} exceeds limit {max_lines}",
            line=max_lines + 1,
            col=1,
            rejection_category="resource_limit_exceeded",
        )
    return normalized, byte_len


def _format_header(header: SBeanHeader) -> str:
    lines = [
        f"#@sbean version={header.version}",
        f"#@kind {header.kind}",
        f"#@race {header.race}",
        f"#@spec_version {header.spec_version}",
    ]
    if header.version >= 2 and header.case is not None:
        lines.append(f"#@case {header.case}")
    lines.append(f"#@parent {header.parent if header.parent is not None else 'none'}")
    return "\n".join(lines) + "\n"


def _compute_canonical_digest(header: SBeanHeader, body: str) -> str:
    canonical = _format_header(header) + body
    if not canonical.endswith("\n"):
        canonical += "\n"
    return sha256_hex(canonical.encode("utf-8"))


def parse_sbean(raw: str | bytes) -> SBeanDocument:
    """Parse and validate the mandatory `#@sbean` v1 or v2 header block."""
    normalized, byte_len = _decode_sbean_text(
        raw, max_bytes=MAX_SBEAN_V2_BYTES, max_lines=MAX_SBEAN_V2_LINES
    )
    all_lines = normalized.split("\n")
    if all_lines and all_lines[-1] == "":
        all_lines = all_lines[:-1]
    if not all_lines:
        raise SBeanError("Empty .sbean file", line=1, col=1)
    first_stripped = all_lines[0].lstrip()
    if first_stripped.startswith("{") or first_stripped.startswith("["):
        raise SBeanError(
            "Raw JSON is forbidden in .sbean; missing '#@sbean' header",
            line=1,
            col=1,
        )
    if len(all_lines) < len(REQUIRED_HEADER_KEYS) + 1:
        raise SBeanError(
            ".sbean file must include all required #@ header lines plus a body",
            line=len(all_lines),
            col=1,
        )

    first_match = _HEADER_LINE_RE.match(all_lines[0])
    if not first_match:
        raise SBeanError(
            f"Header line 1 must be a valid #@ directive, got {all_lines[0]!r}",
            line=1,
            col=1,
        )
    if first_match.group(1) == "sbean" and first_match.group(2) == f"version={SBEAN_V2_VERSION}":
        # Strict ordered Safe Bean v2 header:
        # sbean, kind, race, spec_version, [case], parent
        seen: dict[str, str] = {"sbean": first_match.group(2)}
        expected_seq = ("kind", "race", "spec_version")
        for idx, exp_key in enumerate(expected_seq, start=2):
            line = all_lines[idx - 1]
            m = _HEADER_LINE_RE.match(line)
            if not m:
                raise SBeanError(
                    f"Header line {idx} must be '#@{exp_key} ...', got {line!r}",
                    line=idx,
                    col=1,
                )
            k, v = m.group(1), m.group(2)
            if k in seen:
                raise SBeanError(f"Duplicate #@ header directive: {k!r}", line=idx, col=1)
            if k != exp_key:
                raise SBeanError(
                    f"Expected '#@{exp_key}' on header line {idx}, got '#@{k}'",
                    line=idx,
                    col=1,
                )
            seen[k] = v

        cursor = 4  # 0-based index of line 5
        m5 = _HEADER_LINE_RE.match(all_lines[cursor])
        if not m5:
            raise SBeanError(
                f"Header line 5 must be '#@case ...' or '#@parent ...', got {all_lines[cursor]!r}",
                line=5,
                col=1,
            )
        k5, v5 = m5.group(1), m5.group(2)
        if k5 in seen:
            raise SBeanError(f"Duplicate #@ header directive: {k5!r}", line=5, col=1)
        case_val: str | None = None
        if k5 == "case":
            if ".." in v5 or not _CASE_ID_RE.match(v5):
                raise SBeanError(f"Invalid #@case ID {v5!r}", line=5, col=1)
            case_val = v5
            seen["case"] = v5
            cursor = 5  # line 6 must be #@parent
            if len(all_lines) < 7:
                raise SBeanError(
                    ".sbean v2 with #@case must include #@parent and a body",
                    line=6,
                    col=1,
                )
            m6 = _HEADER_LINE_RE.match(all_lines[cursor])
            if not m6:
                raise SBeanError(
                    f"Header line 6 must be '#@parent ...', got {all_lines[cursor]!r}",
                    line=6,
                    col=1,
                )
            k6, v6 = m6.group(1), m6.group(2)
            if k6 in seen:
                raise SBeanError(f"Duplicate #@ header directive: {k6!r}", line=6, col=1)
            if k6 != "parent":
                raise SBeanError(
                    f"Expected '#@parent' on header line 6, got '#@{k6}'",
                    line=6,
                    col=1,
                )
            seen["parent"] = v6
            header_count = 6
        elif k5 == "parent":
            seen["parent"] = v5
            header_count = 5
        else:
            raise SBeanError(
                f"Expected '#@case' or '#@parent' on header line 5, got '#@{k5}'",
                line=5,
                col=1,
            )

        for idx, line in enumerate(all_lines[header_count:], start=header_count + 1):
            if line.lstrip().startswith("#@"):
                m = _HEADER_LINE_RE.match(line.lstrip())
                if m and m.group(1) in V2_HEADER_KEYS_ORDER:
                    raise SBeanError(
                        f"Duplicate #@ header directive {m.group(1)!r} at line {idx}",
                        line=idx,
                        col=1,
                    )
                raise SBeanError(
                    f"Unexpected #@ directive at line {idx}: {line!r}",
                    line=idx,
                    col=1,
                )

        kind = seen["kind"]
        if kind not in ALLOWED_V2_KINDS:
            raise SBeanError(
                f"Invalid #@kind {kind!r}; expected one of {sorted(ALLOWED_V2_KINDS)}",
                line=2,
                col=1,
            )
        race = seen["race"]
        if kind == "opt":
            if not _OPT_RACE_ID_RE.match(race):
                raise SBeanError(
                    f"Invalid #@race ID {race!r} for #@kind opt (expected OPT-01..OPT-05 / OPT-*)",
                    line=3,
                    col=1,
                    rejection_category="wrong_profile_kind",
                )
            if case_val is not None:
                raise SBeanError(
                    "#@case is not permitted for #@kind opt",
                    line=5,
                    col=1,
                )
            if byte_len > MAX_SBEAN_OPT_BYTES:
                raise SBeanError(
                    f".sbean opt size {byte_len} bytes exceeds limit {MAX_SBEAN_OPT_BYTES}",
                    line=1,
                    col=1,
                    rejection_category="resource_limit_exceeded",
                )
            if len(all_lines) > MAX_SBEAN_OPT_LINES:
                raise SBeanError(
                    f".sbean opt line count {len(all_lines)} exceeds limit {MAX_SBEAN_OPT_LINES}",
                    line=MAX_SBEAN_OPT_LINES + 1,
                    col=1,
                    rejection_category="resource_limit_exceeded",
                )
        elif not _RACE_ID_RE.match(race):
            raise SBeanError(f"Invalid #@race ID {race!r}", line=3, col=1)
        spec_raw = seen["spec_version"]
        if not _POSITIVE_INT_RE.match(spec_raw):
            raise SBeanError(
                f"Invalid #@spec_version {spec_raw!r}; expected integer >= 1",
                line=4,
                col=1,
            )
        spec_version = int(spec_raw)
        parent_line = header_count
        parent_raw = seen["parent"]
        if parent_raw == "none":
            parent: str | None = None
        else:
            if ".." in parent_raw or not _ENTRY_ID_RE.match(parent_raw):
                raise SBeanError(
                    f"Invalid #@parent entry ID {parent_raw!r}",
                    line=parent_line,
                    col=1,
                )
            parent = parent_raw

        body = "\n".join(all_lines[header_count:])
        if not body.strip():
            raise SBeanError(".sbean body must not be empty", line=header_count + 1, col=1)
        body_out = body + "\n"
        header = SBeanHeader(
            version=SBEAN_V2_VERSION,
            kind=kind,
            race=race,
            spec_version=spec_version,
            parent=parent,
            case=case_val,
        )
        return SBeanDocument(
            header=header,
            body=body_out,
            raw_bytes_len=byte_len,
            line_count=len(all_lines),
            sha256=_compute_canonical_digest(header, body_out),
            body_start_line=header_count + 1,
        )

    # Safe Bean v1 header (100% backward compatible)
    if byte_len > MAX_SBEAN_BYTES:
        raise SBeanError(
            f".sbean size {byte_len} bytes exceeds limit {MAX_SBEAN_BYTES}",
            line=1,
            col=1,
            rejection_category="resource_limit_exceeded",
        )
    if len(all_lines) > MAX_SBEAN_LINES:
        raise SBeanError(
            f".sbean line count {len(all_lines)} exceeds limit {MAX_SBEAN_LINES}",
            line=MAX_SBEAN_LINES + 1,
            col=1,
            rejection_category="resource_limit_exceeded",
        )

    seen_v1: dict[str, str] = {}
    for idx in range(len(REQUIRED_HEADER_KEYS)):
        line = all_lines[idx]
        match = _HEADER_LINE_RE.match(line)
        if not match:
            raise SBeanError(
                f"Header line {idx + 1} must be a valid #@ directive, got {line!r}",
                line=idx + 1,
                col=1,
            )
        key, val = match.group(1), match.group(2)
        if key not in REQUIRED_HEADER_KEYS:
            raise SBeanError(f"Unknown #@ header directive: {key!r}", line=idx + 1, col=1)
        if key in seen_v1:
            raise SBeanError(f"Duplicate #@ header directive: {key!r}", line=idx + 1, col=1)
        seen_v1[key] = val

    for idx, line in enumerate(
        all_lines[len(REQUIRED_HEADER_KEYS) :], start=len(REQUIRED_HEADER_KEYS) + 1
    ):
        if line.lstrip().startswith("#@"):
            match = _HEADER_LINE_RE.match(line.lstrip())
            if match and match.group(1) in REQUIRED_HEADER_KEYS:
                raise SBeanError(
                    f"Duplicate #@ header directive {match.group(1)!r} at line {idx}",
                    line=idx,
                    col=1,
                )
            raise SBeanError(f"Unexpected #@ directive at line {idx}: {line!r}", line=idx, col=1)

    if seen_v1["sbean"] != f"version={SBEAN_VERSION}":
        raise SBeanError(
            f"Unsupported #@sbean directive {seen_v1['sbean']!r}; expected 'version={SBEAN_VERSION}' or 'version={SBEAN_V2_VERSION}'",
            line=1,
            col=1,
        )
    kind = seen_v1["kind"]
    if kind not in ALLOWED_KINDS:
        raise SBeanError(
            f"Invalid #@kind {kind!r}; expected one of {sorted(ALLOWED_KINDS)}",
            line=2,
            col=1,
        )

    race = seen_v1["race"]
    if not _RACE_ID_RE.match(race):
        raise SBeanError(f"Invalid #@race ID {race!r}", line=3, col=1)

    spec_raw = seen_v1["spec_version"]
    if not _POSITIVE_INT_RE.match(spec_raw):
        raise SBeanError(
            f"Invalid #@spec_version {spec_raw!r}; expected integer >= 1",
            line=4,
            col=1,
        )
    spec_version = int(spec_raw)

    parent_raw = seen_v1["parent"]
    if parent_raw == "none":
        parent = None
    else:
        if ".." in parent_raw or not _ENTRY_ID_RE.match(parent_raw):
            raise SBeanError(f"Invalid #@parent entry ID {parent_raw!r}", line=5, col=1)
        parent = parent_raw

    body = "\n".join(all_lines[len(REQUIRED_HEADER_KEYS) :])
    if not body.strip():
        raise SBeanError(".sbean body must not be empty", line=6, col=1)
    body_out = body + "\n"
    header = SBeanHeader(
        version=SBEAN_VERSION,
        kind=kind,
        race=race,
        spec_version=spec_version,
        parent=parent,
        case=None,
    )
    return SBeanDocument(
        header=header,
        body=body_out,
        raw_bytes_len=byte_len,
        line_count=len(all_lines),
        sha256=_compute_canonical_digest(header, body_out),
        body_start_line=6,
    )


def _offset_to_line_col(text: str, offset: int, start_line: int = 1) -> tuple[int, int]:
    prefix = text[:offset]
    ln = start_line + prefix.count("\n")
    last_nl = prefix.rfind("\n")
    col = offset + 1 if last_nl < 0 else offset - last_nl
    return ln, col


def _scan_forbidden_text(
    text: str,
    *,
    allow_range_dotdot: bool,
    allow_extern_word: bool,
    start_line: int = 1,
) -> None:
    check_text = _RANGE_RE.sub("RANGE_EXPR", text) if allow_range_dotdot else text
    dd_idx = check_text.find("..")
    if dd_idx >= 0:
        ln, col = _offset_to_line_col(check_text, dd_idx, start_line=start_line)
        raise SBeanError(
            "Path traversal sequence '..' is forbidden in .sbean files",
            line=ln,
            col=col,
        )
    for label, pattern in _FORBIDDEN_PATTERNS:
        m = pattern.search(text)
        if m:
            ln, col = _offset_to_line_col(text, m.start(), start_line=start_line)
            raise SBeanError(
                f"Forbidden construct rejected by static safety gate: {label}",
                line=ln,
                col=col,
            )
    if not allow_extern_word:
        m_ext = _FORBIDDEN_EXTERN_RE.search(text)
        if m_ext:
            ln, col = _offset_to_line_col(text, m_ext.start(), start_line=start_line)
            raise SBeanError(
                "Forbidden construct rejected by static safety gate: extern",
                line=ln,
                col=col,
            )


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
                raise SBeanError(f"Custom state initializer rejected at state_sig[{idx}]")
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
                raise SBeanError(f"Custom state initializer rejected at mut_state[{idx}]")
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
    root: Any, *, max_depth: int, max_ast_nodes: int, max_loop_trip: int = 65_536
) -> tuple[int, int]:
    """Audit a bean_ast.BeanProgram against the explicit positive AST allowlist."""
    count = 0
    max_seen = 0

    def _visit(node: Any, depth: int) -> None:
        nonlocal count, max_seen
        if node is None or isinstance(node, (str, int, float, bool, bytes)):
            return
        if depth > max_depth:
            raise SBeanError(
                f"Bean AST depth {depth} exceeds limit {max_depth}",
                rejection_category="resource_limit_exceeded",
            )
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
            if cls_name == "WhileTileStmt":
                mi = getattr(node, "max_iters", None)
                if type(mi) is not int or mi < 1:
                    raise SBeanError(
                        f"WhileTileStmt requires a strict constant positive integer max_iters >= 1 (got {mi!r})"
                    )
                if mi > max_loop_trip:
                    raise SBeanError(
                        f"WhileTileStmt max_iters={mi} exceeds max_loop_trip_count={max_loop_trip}",
                        rejection_category="resource_limit_exceeded",
                    )
            elif cls_name == "SortExpr":
                sop = getattr(node, "op", None)
                if type(sop) is not str or sop not in ALLOWED_SORT_OPS:
                    raise SBeanError(
                        f"SortExpr op {sop!r} not in allowed {sorted(ALLOWED_SORT_OPS)}"
                    )
            count += 1
            if count > max_ast_nodes:
                raise SBeanError(
                    f"Bean AST node count {count} exceeds limit {max_ast_nodes}",
                    rejection_category="resource_limit_exceeded",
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


# ============================================================================
# Safe Bean v2 (#@kind alg and #@kind bound) Lexer, Parser, Canonicalizer, Lowerer
# ============================================================================

@dataclass(frozen=True)
class _Tok:
    kind: str  # IDENT | INT | STRING | PUNCT | EOF
    text: str
    line: int
    col: int


class _AlgLexer:
    """Line:col-accurate pure-stdlib lexer for Safe Bean v2 `alg` and `bound`."""

    _PUNCTS = frozenset("{}()[];,:=")

    def __init__(self, text: str, *, start_line: int = 1) -> None:
        self._text = text
        self._n = len(text)
        self._pos = 0
        self._line = start_line
        self._col = 1

    def tokenize(self) -> list[_Tok]:
        tokens: list[_Tok] = []
        t = self._text
        n = self._n
        while self._pos < n:
            ch = t[self._pos]
            if ch in " \t\r":
                self._pos += 1
                self._col += 1
                continue
            if ch == "\n":
                self._pos += 1
                self._line += 1
                self._col = 1
                continue
            if ch == "/" and self._pos + 1 < n and t[self._pos + 1] == "/":
                while self._pos < n and t[self._pos] != "\n":
                    self._pos += 1
                    self._col += 1
                continue
            if ch == '"':
                start_l, start_c = self._line, self._col
                self._pos += 1
                self._col += 1
                buf: list[str] = []
                closed = False
                while self._pos < n:
                    c = t[self._pos]
                    if c == "\n":
                        raise SBeanError(
                            "Unterminated string literal", line=start_l, col=start_c
                        )
                    if c == "\\":
                        if self._pos + 1 >= n:
                            raise SBeanError(
                                "Unterminated string escape", line=self._line, col=self._col
                            )
                        nxt = t[self._pos + 1]
                        if nxt in ('"', "\\"):
                            buf.append(nxt)
                            self._pos += 2
                            self._col += 2
                            continue
                        raise SBeanError(
                            f"Unsupported escape sequence '\\{nxt}' in string literal",
                            line=self._line,
                            col=self._col,
                        )
                    if c == '"':
                        self._pos += 1
                        self._col += 1
                        closed = True
                        break
                    if ord(c) < 32 or ord(c) > 126:
                        raise SBeanError(
                            "Non-printable ASCII character in string literal",
                            line=self._line,
                            col=self._col,
                        )
                    buf.append(c)
                    self._pos += 1
                    self._col += 1
                if not closed:
                    raise SBeanError("Unterminated string literal", line=start_l, col=start_c)
                tokens.append(_Tok("STRING", "".join(buf), start_l, start_c))
                continue
            if ch in self._PUNCTS:
                tokens.append(_Tok("PUNCT", ch, self._line, self._col))
                self._pos += 1
                self._col += 1
                continue
            if ch.isalpha() or ch == "_":
                start_l, start_c = self._line, self._col
                start_p = self._pos
                while self._pos < n and (t[self._pos].isalnum() or t[self._pos] == "_"):
                    self._pos += 1
                    self._col += 1
                tokens.append(_Tok("IDENT", t[start_p : self._pos], start_l, start_c))
                continue
            if ch == "-" and self._pos + 1 < n and t[self._pos + 1] == ">":
                tokens.append(_Tok("PUNCT", "->", self._line, self._col))
                self._pos += 2
                self._col += 2
                continue
            if ch == "-" and self._pos + 1 < n and t[self._pos + 1].isdigit():
                start_l, start_c = self._line, self._col
                start_p = self._pos
                self._pos += 1
                self._col += 1
                while self._pos < n and t[self._pos].isdigit():
                    self._pos += 1
                    self._col += 1
                if self._pos < n and t[self._pos] == ".":
                    raise SBeanError(
                        "Floating-point literal is forbidden in Safe Bean v2",
                        line=start_l,
                        col=start_c,
                    )
                if self._pos < n and (t[self._pos].isalpha() or t[self._pos] == "_"):
                    raise SBeanError(
                        "Malformed signed integer literal", line=start_l, col=start_c
                    )
                tokens.append(_Tok("SINT", t[start_p : self._pos], start_l, start_c))
                continue
            if ch.isdigit():
                start_l, start_c = self._line, self._col
                start_p = self._pos
                while self._pos < n and t[self._pos].isdigit():
                    self._pos += 1
                    self._col += 1
                if self._pos < n and t[self._pos] == ".":
                    raise SBeanError(
                        "Floating-point literal is forbidden in Safe Bean v2",
                        line=start_l,
                        col=start_c,
                    )
                if self._pos < n and (t[self._pos].isalpha() or t[self._pos] == "_"):
                    raise SBeanError(
                        "Malformed integer literal", line=start_l, col=start_c
                    )
                tokens.append(_Tok("INT", t[start_p : self._pos], start_l, start_c))
                continue
            raise SBeanError(
                f"Unexpected character {ch!r} in Safe Bean v2 body",
                line=self._line,
                col=self._col,
            )
        tokens.append(_Tok("EOF", "", self._line, self._col))
        return tokens


class _TokenCursor:
    def __init__(self, tokens: list[_Tok]) -> None:
        self._tokens = tokens
        self._i = 0

    def peek(self, offset: int = 0) -> _Tok:
        idx = self._i + offset
        if idx >= len(self._tokens):
            return self._tokens[-1]
        return self._tokens[idx]

    def advance(self) -> _Tok:
        tok = self.peek()
        if self._i < len(self._tokens) - 1:
            self._i += 1
        return tok

    def expect_kw(self, kw: str) -> _Tok:
        tok = self.peek()
        if tok.kind != "IDENT" or tok.text != kw:
            raise SBeanError(
                f"Expected keyword {kw!r}, got {tok.text or tok.kind!r}",
                line=tok.line,
                col=tok.col,
            )
        return self.advance()

    def expect_punct(self, p: str) -> _Tok:
        tok = self.peek()
        if tok.kind != "PUNCT" or tok.text != p:
            raise SBeanError(
                f"Expected {p!r}, got {tok.text or tok.kind!r}",
                line=tok.line,
                col=tok.col,
            )
        return self.advance()

    def expect_ident(self, label: str = "identifier") -> _Tok:
        tok = self.peek()
        if tok.kind != "IDENT":
            raise SBeanError(
                f"Expected {label}, got {tok.text or tok.kind!r}",
                line=tok.line,
                col=tok.col,
            )
        return self.advance()

    def expect_nat(self, label: str = "integer", *, max_val: int | None = None) -> tuple[int, _Tok]:
        tok = self.peek()
        if tok.kind != "INT":
            raise SBeanError(
                f"Expected non-negative integer for {label}, got {tok.text or tok.kind!r}",
                line=tok.line,
                col=tok.col,
            )
        val = int(tok.text)
        if max_val is not None and val > max_val:
            raise SBeanError(
                f"{label}={val} exceeds maximum {max_val}",
                line=tok.line,
                col=tok.col,
            )
        self.advance()
        return val, tok

    def expect_sint(self, label: str = "signed integer", *, max_abs: int | None = None) -> tuple[int, _Tok]:
        tok = self.peek()
        if tok.kind not in ("INT", "SINT"):
            raise SBeanError(
                f"Expected integer for {label}, got {tok.text or tok.kind!r}",
                line=tok.line,
                col=tok.col,
            )
        val = int(tok.text)
        if max_abs is not None and abs(val) > max_abs:
            raise SBeanError(
                f"{label}={val} exceeds magnitude limit {max_abs}",
                line=tok.line,
                col=tok.col,
                rejection_category="resource_limit_exceeded",
            )
        self.advance()
        return val, tok

    def expect_string(self, label: str = "string") -> tuple[str, _Tok]:
        tok = self.peek()
        if tok.kind != "STRING":
            raise SBeanError(
                f"Expected quoted string for {label}, got {tok.text or tok.kind!r}",
                line=tok.line,
                col=tok.col,
            )
        self.advance()
        return tok.text, tok


def _parse_int_list(
    cur: _TokenCursor,
    label: str,
    *,
    max_len: int,
    allow_empty: bool = False,
    allow_signed: bool = False,
    allow_none: bool = False,
    max_val: int | None = None,
    max_abs: int | None = None,
) -> tuple[Any, ...]:
    open_tok = cur.expect_punct("[")
    vals: list[Any] = []
    if cur.peek().text != "]":
        while True:
            tok = cur.peek()
            if allow_none and tok.kind == "IDENT" and tok.text == "none":
                cur.advance()
                vals.append(None)
                vtok = tok
            elif allow_signed:
                v, vtok = cur.expect_sint(label, max_abs=max_abs)
                vals.append(v)
            else:
                v, vtok = cur.expect_nat(label, max_val=max_val)
                vals.append(v)
            if len(vals) > max_len:
                raise SBeanError(
                    f"{label} length exceeds maximum {max_len}",
                    line=vtok.line,
                    col=vtok.col,
                    rejection_category="resource_limit_exceeded",
                )
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    if not vals and not allow_empty:
        raise SBeanError(f"{label} must not be empty", line=open_tok.line, col=open_tok.col)
    return tuple(vals)


def _parse_int_matrix(
    cur: _TokenCursor,
    label: str,
    *,
    max_rows: int,
    max_cols: int,
    allow_empty_matrix: bool = False,
    allow_empty_row: bool = False,
    allow_signed: bool = False,
    allow_none: bool = False,
    rectangular: bool = True,
    square: bool = False,
    max_abs: int | None = None,
) -> tuple[tuple[Any, ...], ...]:
    open_tok = cur.expect_punct("[")
    rows: list[tuple[Any, ...]] = []
    if cur.peek().text != "]":
        while True:
            rtok = cur.peek()
            row = _parse_int_list(
                cur,
                f"{label}[{len(rows)}]",
                max_len=max_cols,
                allow_empty=allow_empty_row,
                allow_signed=allow_signed,
                allow_none=allow_none,
                max_abs=max_abs,
                max_val=max_abs if not allow_signed else None,
            )
            if len(rows) >= max_rows:
                raise SBeanError(
                    f"{label} row count exceeds maximum {max_rows}",
                    line=rtok.line,
                    col=rtok.col,
                    rejection_category="resource_limit_exceeded",
                )
            rows.append(row)
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    if not rows and not allow_empty_matrix:
        raise SBeanError(f"{label} must not be empty", line=open_tok.line, col=open_tok.col)
    if rectangular and rows:
        width = len(rows[0])
        for idx, r in enumerate(rows[1:], start=1):
            if len(r) != width:
                raise SBeanError(
                    f"{label} must be rectangular (row 0 len {width} != row {idx} len {len(r)})",
                    line=open_tok.line,
                    col=open_tok.col,
                )
        if square and len(rows) != width:
            raise SBeanError(
                f"{label} must be square ({len(rows)} rows != {width} cols)",
                line=open_tok.line,
                col=open_tok.col,
            )
    return tuple(rows)


def _parse_bool_list(
    cur: _TokenCursor, label: str, *, max_len: int, allow_empty: bool = False
) -> tuple[bool, ...]:
    open_tok = cur.expect_punct("[")
    vals: list[bool] = []
    if cur.peek().text != "]":
        while True:
            bt = cur.expect_ident(label)
            if bt.text == "true":
                vals.append(True)
            elif bt.text == "false":
                vals.append(False)
            else:
                raise SBeanError(
                    f"Expected 'true' or 'false' in {label}, got {bt.text!r}",
                    line=bt.line,
                    col=bt.col,
                )
            if len(vals) > max_len:
                raise SBeanError(
                    f"{label} length exceeds maximum {max_len}",
                    line=bt.line,
                    col=bt.col,
                    rejection_category="resource_limit_exceeded",
                )
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    if not vals and not allow_empty:
        raise SBeanError(f"{label} must not be empty", line=open_tok.line, col=open_tok.col)
    return tuple(vals)


def _parse_nat_tuple_list(
    cur: _TokenCursor,
    label: str,
    *,
    arity: int,
    max_len: int,
    strict_increasing: bool = False,
) -> tuple[tuple[int, ...], ...]:
    open_tok = cur.expect_punct("[")
    items: list[tuple[int, ...]] = []
    if cur.peek().text != "]":
        while True:
            ptok = cur.expect_punct("(")
            elems: list[int] = []
            for idx in range(arity):
                v, _ = cur.expect_nat(f"{label}[{idx}]", max_val=MAX_ALG_WITNESS_INT_ABS)
                elems.append(v)
                if idx + 1 < arity:
                    cur.expect_punct(",")
            cur.expect_punct(")")
            if strict_increasing:
                for idx in range(arity - 1):
                    if elems[idx] >= elems[idx + 1]:
                        raise SBeanError(
                            f"{label} tuple {tuple(elems)} must be strictly increasing",
                            line=ptok.line,
                            col=ptok.col,
                        )
            items.append(tuple(elems))
            if len(items) > max_len:
                raise SBeanError(
                    f"{label} length exceeds maximum {max_len}",
                    line=ptok.line,
                    col=ptok.col,
                    rejection_category="resource_limit_exceeded",
                )
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    return tuple(items)


def _parse_edit_list(cur: _TokenCursor, label: str, *, max_len: int) -> tuple[Any, ...]:
    cur.expect_punct("[")
    ops: list[Any] = []
    if cur.peek().text != "]":
        while True:
            ot = cur.expect_ident(label)
            if ot.text in ("match", "del"):
                ops.append(ot.text)
            elif ot.text in ("sub", "ins"):
                cur.expect_punct("(")
                sym, _ = cur.expect_nat(f"{label}.{ot.text}", max_val=1_114_111)
                cur.expect_punct(")")
                ops.append((ot.text, sym))
            else:
                raise SBeanError(
                    f"Unsupported edit op {ot.text!r} in {label}; expected match, sub(c), ins(c), or del",
                    line=ot.line,
                    col=ot.col,
                )
            if len(ops) > max_len:
                raise SBeanError(
                    f"{label} length exceeds maximum {max_len}",
                    line=ot.line,
                    col=ot.col,
                    rejection_category="resource_limit_exceeded",
                )
            if cur.peek().text == ",":
                cur.advance()
                continue
            break
    cur.expect_punct("]")
    return tuple(ops)


def _count_witness_items(decl: AlgWitnessDecl) -> int:
    total = 0
    for _, val in decl.fields:
        if isinstance(val, tuple):
            if val and isinstance(val[0], tuple):
                total += sum(len(row) for row in val)
            else:
                total += len(val)
        else:
            total += 1
    return total


def _format_witness_val(val: Any) -> str:
    if isinstance(val, bool):
        return "true" if val else "false"
    if isinstance(val, str):
        return val
    if isinstance(val, int):
        return str(val)
    if val is None:
        return "none"
    if isinstance(val, tuple):
        parts: list[str] = []
        for item in val:
            if isinstance(item, bool):
                parts.append("true" if item else "false")
            elif item is None:
                parts.append("none")
            elif isinstance(item, str):
                parts.append(item)
            elif isinstance(item, int):
                parts.append(str(item))
            elif isinstance(item, tuple):
                if len(item) == 2 and isinstance(item[0], str) and item[0] in ("sub", "ins"):
                    parts.append(f"{item[0]}({item[1]})")
                elif all(isinstance(x, int) and not isinstance(x, bool) for x in item):
                    # Distinguished later by field name in _format_witness_field
                    parts.append("(" + ", ".join(str(x) for x in item) + ")")
                else:
                    parts.append("[" + ", ".join("none" if x is None else str(x) for x in item) + "]")
            else:
                parts.append(str(item))
        return "[" + ", ".join(parts) + "]"
    return str(val)


def _format_witness_field(field_name: str, val: Any) -> str:
    if field_name in ("dist", "parent", "compWalks", "cyclePaths", "dp", "paths") and isinstance(val, tuple) and (not val or isinstance(val[0], tuple)):
        rows = ["[" + ", ".join("none" if x is None else str(x) for x in r) + "]" for r in val]
        return "[" + ", ".join(rows) + "]"
    if field_name in ("matching", "triangles") and isinstance(val, tuple):
        items = ["(" + ", ".join(str(x) for x in t) + ")" for t in val]
        return "[" + ", ".join(items) + "]"
    return _format_witness_val(val)


def _parse_cmp_block(
    cur: _TokenCursor, *, width: int, max_wires: int, context: str
) -> tuple[tuple[int, int], ...]:
    cur.expect_punct("{")
    wires: list[tuple[int, int]] = []
    while cur.peek().text != "}":
        if cur.peek().kind == "EOF":
            tok = cur.peek()
            raise SBeanError(f"Unterminated {context} block (missing '}}')", line=tok.line, col=tok.col)
        ctok = cur.expect_kw("cmp")
        cur.expect_punct("(")
        a, atok = cur.expect_nat(f"{context}.cmp[0]")
        cur.expect_punct(",")
        b, btok = cur.expect_nat(f"{context}.cmp[1]")
        cur.expect_punct(")")
        cur.expect_punct(";")
        if not (0 <= a < b < width):
            raise SBeanError(
                f"Invalid comparator wire cmp({a}, {b}) in {context}: must satisfy 0 <= i < j < {width}",
                line=ctok.line,
                col=ctok.col,
            )
        wires.append((a, b))
        if len(wires) > max_wires:
            raise SBeanError(
                f"Comparator count in {context} exceeds limit {max_wires}",
                line=ctok.line,
                col=ctok.col,
                rejection_category="resource_limit_exceeded",
            )
    cur.expect_punct("}")
    return tuple(wires)


def _check_strictly_increasing_partition(
    left_wires: Sequence[int],
    right_wires: Sequence[int],
    n: int,
    *,
    line: int,
    col: int,
    ctx: str,
) -> None:
    def _check_inc(ws: Sequence[int], label: str) -> None:
        prev = -1
        for w in ws:
            if w < 0 or w >= n:
                raise SBeanError(
                    f"{ctx}.{label} contains out-of-bounds wire {w} for width {n}",
                    line=line,
                    col=col,
                )
            if w <= prev:
                raise SBeanError(
                    f"{ctx}.{label} must be strictly increasing (got {prev} then {w})",
                    line=line,
                    col=col,
                )
            prev = w

    _check_inc(left_wires, "left_wires")
    _check_inc(right_wires, "right_wires")
    s_l = set(left_wires)
    s_r = set(right_wires)
    if s_l & s_r:
        raise SBeanError(
            f"{ctx} left_wires and right_wires overlap on {sorted(s_l & s_r)}",
            line=line,
            col=col,
        )
    if len(left_wires) + len(right_wires) != n or (s_l | s_r) != set(range(n)):
        raise SBeanError(
            f"{ctx} left_wires and right_wires must partition 0..{n - 1}",
            line=line,
            col=col,
        )


def parse_sbean_alg(doc_or_raw: SBeanDocument | str | bytes) -> AlgModule:
    """Parse and statically type/bounds/acyclicity-check a Safe Bean v2 `#@kind alg` body."""
    doc = doc_or_raw if isinstance(doc_or_raw, SBeanDocument) else parse_sbean(doc_or_raw)
    if doc.header.kind != "alg":
        raise SBeanError(
            f"Expected #@kind alg, got {doc.header.kind!r}",
            line=2,
            col=1,
        )
    _scan_forbidden_text(
        doc.body,
        allow_range_dotdot=False,
        allow_extern_word=False,
        start_line=doc.body_start_line,
    )
    delim_depth = _bracket_depth(doc.body)
    tokens = _AlgLexer(doc.body, start_line=doc.body_start_line).tokenize()
    cur = _TokenCursor(tokens)

    first = cur.peek()
    if first.text in ("{", "["):
        raise SBeanError(
            "Raw JSON is forbidden in .sbean; expected 'alg <ident> { ... }'",
            line=first.line,
            col=first.col,
        )

    alg_tok = cur.expect_kw("alg")
    mod_name_tok = cur.expect_ident("module name")
    cur.expect_punct("{")

    decls: list[AlgDecl] = []
    seen_decl_names: set[str] = set()
    perms_by_name: dict[str, AlgPermDecl] = {}
    ast_nodes = 1  # AlgModule

    while cur.peek().text != "}":
        tok = cur.peek()
        if tok.kind == "EOF":
            raise SBeanError("Unterminated 'alg' module (missing '}')", line=tok.line, col=tok.col)
        if tok.kind != "IDENT":
            raise SBeanError(
                f"Expected declaration keyword ('perm', 'schedule', 'network', 'dag', 'cert'), got {tok.text!r}",
                line=tok.line,
                col=tok.col,
            )

        kw = tok.text
        if kw == "perm":
            cur.advance()
            ntok = cur.expect_ident("perm name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("[")
            plen, ptok = cur.expect_nat("perm length", max_val=MAX_ALG_PERM_LEN)
            if plen < 1:
                raise SBeanError("perm length must be >= 1", line=ptok.line, col=ptok.col)
            cur.expect_punct("]")
            cur.expect_punct("=")
            vals = _parse_int_list(cur, f"perm {ntok.text}", max_len=MAX_ALG_PERM_LEN)
            if cur.peek().text == ";":
                cur.advance()
            if len(vals) != plen:
                raise SBeanError(
                    f"perm {ntok.text}[{plen}] has {len(vals)} elements (expected {plen})",
                    line=ntok.line,
                    col=ntok.col,
                )
            for idx, v in enumerate(vals):
                if v < 0 or v >= plen:
                    raise SBeanError(
                        f"perm {ntok.text}[{idx}]={v} out of bounds [0, {plen - 1}]",
                        line=ntok.line,
                        col=ntok.col,
                    )
            if len(set(vals)) != plen:
                raise SBeanError(
                    f"perm {ntok.text}[{plen}] contains duplicate entries (not a bijection of 0..{plen - 1})",
                    line=ntok.line,
                    col=ntok.col,
                )
            pdecl = AlgPermDecl(ntok.text, plen, vals, tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            perms_by_name[ntok.text] = pdecl
            decls.append(pdecl)
            ast_nodes += 1

        elif kw == "schedule":
            cur.advance()
            ntok = cur.expect_ident("schedule name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("rows")
            cur.expect_punct(":")
            nrows, rtok = cur.expect_nat("schedule rows", max_val=MAX_ALG_PERM_LEN)
            if nrows < 1:
                raise SBeanError("schedule rows must be >= 1", line=rtok.line, col=rtok.col)
            cur.expect_punct(")")
            cur.expect_punct("{")
            cur.expect_kw("visit")
            vtok = cur.expect_ident("visit perm")
            cur.expect_punct(";")
            cur.expect_kw("restore")
            rest_tok = cur.expect_ident("restore mode")
            cur.expect_punct(";")
            cur.expect_punct("}")
            if vtok.text not in perms_by_name:
                raise SBeanError(
                    f"schedule {ntok.text} references undefined perm {vtok.text!r}",
                    line=vtok.line,
                    col=vtok.col,
                )
            if perms_by_name[vtok.text].length != nrows:
                raise SBeanError(
                    f"schedule {ntok.text}(rows: {nrows}) visit perm {vtok.text!r} has length {perms_by_name[vtok.text].length}",
                    line=vtok.line,
                    col=vtok.col,
                )
            if rest_tok.text != "identity":
                if rest_tok.text not in perms_by_name:
                    raise SBeanError(
                        f"schedule {ntok.text} restore references undefined perm {rest_tok.text!r}",
                        line=rest_tok.line,
                        col=rest_tok.col,
                    )
                if perms_by_name[rest_tok.text].length != nrows:
                    raise SBeanError(
                        f"schedule {ntok.text} restore perm {rest_tok.text!r} has length {perms_by_name[rest_tok.text].length} != {nrows}",
                        line=rest_tok.line,
                        col=rest_tok.col,
                    )
            sdecl = AlgScheduleDecl(ntok.text, nrows, vtok.text, rest_tok.text, tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(sdecl)
            ast_nodes += 1

        elif kw == "network":
            cur.advance()
            ntok = cur.expect_ident("network name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("width")
            cur.expect_punct(":")
            w, wtok = cur.expect_nat("network width", max_val=MAX_ALG_NET_WIDTH)
            if w < 1:
                raise SBeanError("network width must be >= 1", line=wtok.line, col=wtok.col)
            cur.expect_punct(",")
            cur.expect_kw("top_k")
            cur.expect_punct(":")
            tk, tktok = cur.expect_nat("network top_k", max_val=w)
            if tk < 1:
                raise SBeanError("network top_k must be >= 1", line=tktok.line, col=tktok.col)
            cur.expect_punct(")")
            wires = _parse_cmp_block(cur, width=w, max_wires=MAX_ALG_WIRES, context=f"network {ntok.text}")
            ndecl = AlgNetworkDecl(ntok.text, w, tk, wires, tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(ndecl)
            ast_nodes += 1 + len(wires)

        elif kw == "dag":
            cur.advance()
            ntok = cur.expect_ident("dag name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("inputs")
            cur.expect_punct(":")
            n_in, itok = cur.expect_nat("dag inputs", max_val=MAX_ALG_DAG_IO)
            if n_in < 1:
                raise SBeanError("dag inputs must be >= 1", line=itok.line, col=itok.col)
            cur.expect_punct(",")
            cur.expect_kw("outputs")
            cur.expect_punct(":")
            n_out, otok = cur.expect_nat("dag outputs", max_val=MAX_ALG_DAG_IO)
            if n_out < 1:
                raise SBeanError("dag outputs must be >= 1", line=otok.line, col=otok.col)
            cur.expect_punct(")")
            cur.expect_punct("{")

            dnodes: list[AlgDagNode] = []
            seen_dag_nodes: set[str] = set()
            out_refs: tuple[AlgDagRef, ...] | None = None

            def _parse_dag_ref() -> AlgDagRef:
                rt = cur.peek()
                if rt.kind == "IDENT" and rt.text == "in" and cur.peek(1).text == "[":
                    cur.advance()
                    cur.expect_punct("[")
                    idx, idx_tok = cur.expect_nat("input index")
                    cur.expect_punct("]")
                    if idx >= n_in:
                        raise SBeanError(
                            f"dag {ntok.text} input reference in[{idx}] out of bounds [0, {n_in - 1}]",
                            line=idx_tok.line,
                            col=idx_tok.col,
                        )
                    return AlgDagRef("in", idx)
                id_tok = cur.expect_ident("dag node reference")
                if id_tok.text not in seen_dag_nodes:
                    raise SBeanError(
                        f"dag {ntok.text} references undefined or cyclic/forward node {id_tok.text!r}",
                        line=id_tok.line,
                        col=id_tok.col,
                    )
                return AlgDagRef("node", id_tok.text)

            while cur.peek().text != "}":
                dt = cur.peek()
                if dt.kind == "EOF":
                    raise SBeanError(f"Unterminated dag {ntok.text}", line=dt.line, col=dt.col)
                if dt.kind == "IDENT" and dt.text == "node":
                    if out_refs is not None:
                        raise SBeanError(
                            "dag node declaration cannot appear after 'out [...]'",
                            line=dt.line,
                            col=dt.col,
                        )
                    cur.advance()
                    dn_tok = cur.expect_ident("dag node id")
                    if dn_tok.text in seen_dag_nodes:
                        raise SBeanError(
                            f"Duplicate dag node id {dn_tok.text!r} in dag {ntok.text}",
                            line=dn_tok.line,
                            col=dn_tok.col,
                        )
                    cur.expect_punct("=")
                    op_tok = cur.expect_ident("dag op")
                    if op_tok.text not in ALLOWED_DAG_OPS:
                        raise SBeanError(
                            f"Unsupported dag op {op_tok.text!r}; allowed: {sorted(ALLOWED_DAG_OPS)}",
                            line=op_tok.line,
                            col=op_tok.col,
                        )
                    cur.expect_punct("(")
                    args: list[AlgDagRef] = []
                    coeff_val: int | None = None
                    if op_tok.text == "scale":
                        coeff_val, _ = cur.expect_sint("scale coefficient", max_abs=MAX_ALG_SCALE_ABS)
                        cur.expect_punct(",")
                        args.append(_parse_dag_ref())
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                    else:
                        if cur.peek().text != ")":
                            while True:
                                args.append(_parse_dag_ref())
                                if cur.peek().text == ",":
                                    cur.advance()
                                    continue
                                break
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                        exp_arity = ALLOWED_DAG_OPS[op_tok.text]
                        if len(args) != exp_arity:
                            raise SBeanError(
                                f"dag op {op_tok.text!r} expects {exp_arity} arg(s), got {len(args)}",
                                line=op_tok.line,
                                col=op_tok.col,
                            )
                    dnodes.append(
                        AlgDagNode(dn_tok.text, op_tok.text, tuple(args), dt.line, dt.col, coeff=coeff_val)
                    )
                    seen_dag_nodes.add(dn_tok.text)
                    if len(dnodes) > MAX_ALG_DAG_NODES:
                        raise SBeanError(
                            f"dag {ntok.text} node count exceeds limit {MAX_ALG_DAG_NODES}",
                            line=dt.line,
                            col=dt.col,
                            rejection_category="resource_limit_exceeded",
                        )
                elif dt.kind == "IDENT" and dt.text == "out":
                    if out_refs is not None:
                        raise SBeanError(
                            f"Duplicate 'out' statement in dag {ntok.text}",
                            line=dt.line,
                            col=dt.col,
                        )
                    cur.advance()
                    cur.expect_punct("[")
                    olist: list[AlgDagRef] = []
                    if cur.peek().text != "]":
                        while True:
                            olist.append(_parse_dag_ref())
                            if cur.peek().text == ",":
                                cur.advance()
                                continue
                            break
                    cur.expect_punct("]")
                    cur.expect_punct(";")
                    if len(olist) != n_out:
                        raise SBeanError(
                            f"dag {ntok.text} out list length {len(olist)} != declared outputs {n_out}",
                            line=dt.line,
                            col=dt.col,
                        )
                    out_refs = tuple(olist)
                else:
                    raise SBeanError(
                        f"Expected 'node' or 'out' in dag {ntok.text}, got {dt.text!r}",
                        line=dt.line,
                        col=dt.col,
                    )
            cur.expect_punct("}")
            if out_refs is None:
                raise SBeanError(
                    f"dag {ntok.text} missing required 'out [...];' declaration",
                    line=ntok.line,
                    col=ntok.col,
                )
            ddecl = AlgDagDecl(ntok.text, n_in, n_out, tuple(dnodes), out_refs, tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(ddecl)
            ast_nodes += 1 + len(dnodes)

        elif kw == "cert":
            cur.advance()
            ctok = cur.expect_ident("cert name")
            if ctok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ctok.text!r}", line=ctok.line, col=ctok.col)
            cur.expect_punct("{")

            cnodes: list[AlgCertNode] = []
            cert_widths: dict[str, int] = {}
            cert_out_ks: dict[str, int] = {}
            root_name: str | None = None

            while cur.peek().text != "}":
                nt = cur.peek()
                if nt.kind == "EOF":
                    raise SBeanError(f"Unterminated cert {ctok.text}", line=nt.line, col=nt.col)
                if nt.kind != "IDENT":
                    raise SBeanError(
                        f"Expected cert node ('leaf', 'merge', 'partition_merge', 'extract_max', 'root'), got {nt.text!r}",
                        line=nt.line,
                        col=nt.col,
                    )
                nkw = nt.text
                if nkw == "root":
                    if root_name is not None:
                        raise SBeanError(
                            f"Duplicate 'root' statement in cert {ctok.text}",
                            line=nt.line,
                            col=nt.col,
                        )
                    cur.advance()
                    rtok = cur.expect_ident("root node id")
                    cur.expect_punct(";")
                    if rtok.text not in cert_widths:
                        raise SBeanError(
                            f"cert {ctok.text} root references undefined node {rtok.text!r}",
                            line=rtok.line,
                            col=rtok.col,
                        )
                    root_name = rtok.text
                    continue

                if root_name is not None:
                    raise SBeanError(
                        "cert node declarations cannot appear after 'root'",
                        line=nt.line,
                        col=nt.col,
                    )

                if nkw == "leaf":
                    cur.advance()
                    id_tok = cur.expect_ident("leaf node id")
                    if id_tok.text in cert_widths:
                        raise SBeanError(
                            f"Duplicate cert node id {id_tok.text!r}", line=id_tok.line, col=id_tok.col
                        )
                    cur.expect_punct("(")
                    cur.expect_kw("width")
                    cur.expect_punct(":")
                    w, wtok = cur.expect_nat("leaf width", max_val=MAX_ALG_LEAF_WIDTH)
                    if w < 1:
                        raise SBeanError("leaf width must be >= 1", line=wtok.line, col=wtok.col)
                    cur.expect_punct(",")
                    cur.expect_kw("top_k")
                    cur.expect_punct(":")
                    tk, tktok = cur.expect_nat("leaf top_k", max_val=w)
                    if tk < 1:
                        raise SBeanError("leaf top_k must be >= 1", line=tktok.line, col=tktok.col)
                    cur.expect_punct(")")
                    lwires = _parse_cmp_block(
                        cur, width=w, max_wires=MAX_ALG_LEAF_WIRES, context=f"cert leaf {id_tok.text}"
                    )
                    if cur.peek().text == ";":
                        cur.advance()
                    cnodes.append(AlgCertLeaf(id_tok.text, w, tk, lwires, nt.line, nt.col))
                    cert_widths[id_tok.text] = w
                    cert_out_ks[id_tok.text] = min(tk, w)
                    ast_nodes += 1 + len(lwires)

                elif nkw == "extract_max":
                    cur.advance()
                    id_tok = cur.expect_ident("extract_max node id")
                    if id_tok.text in cert_widths:
                        raise SBeanError(
                            f"Duplicate cert node id {id_tok.text!r}", line=id_tok.line, col=id_tok.col
                        )
                    cur.expect_punct("(")
                    cur.expect_kw("width")
                    cur.expect_punct(":")
                    w, wtok = cur.expect_nat("extract_max width", max_val=64)
                    if w < 1:
                        raise SBeanError("extract_max width must be >= 1", line=wtok.line, col=wtok.col)
                    cur.expect_punct(",")
                    cur.expect_kw("top_k")
                    cur.expect_punct(":")
                    tk, tktok = cur.expect_nat("extract_max top_k", max_val=w)
                    if tk < 1:
                        raise SBeanError("extract_max top_k must be >= 1", line=tktok.line, col=tktok.col)
                    cur.expect_punct(")")
                    cur.expect_punct(";")
                    cnodes.append(AlgCertExtractMax(id_tok.text, w, tk, nt.line, nt.col))
                    cert_widths[id_tok.text] = w
                    cert_out_ks[id_tok.text] = min(tk, w)
                    ast_nodes += 1

                elif nkw == "merge":
                    cur.advance()
                    id_tok = cur.expect_ident("merge node id")
                    if id_tok.text in cert_widths:
                        raise SBeanError(
                            f"Duplicate cert node id {id_tok.text!r}", line=id_tok.line, col=id_tok.col
                        )
                    cur.expect_punct("(")
                    cur.expect_kw("left")
                    cur.expect_punct(":")
                    ltok = cur.expect_ident("left child")
                    cur.expect_punct(",")
                    cur.expect_kw("right")
                    cur.expect_punct(":")
                    rtok = cur.expect_ident("right child")
                    cur.expect_punct(",")
                    cur.expect_kw("top_k")
                    cur.expect_punct(":")
                    tk, tktok = cur.expect_nat("merge top_k", max_val=MAX_ALG_NET_WIDTH)
                    cur.expect_punct(")")
                    if ltok.text == id_tok.text or ltok.text not in cert_widths:
                        raise SBeanError(
                            f"Cyclic or undefined cert merge left reference {ltok.text!r} in node {id_tok.text!r}",
                            line=ltok.line,
                            col=ltok.col,
                        )
                    if rtok.text == id_tok.text or rtok.text not in cert_widths:
                        raise SBeanError(
                            f"Cyclic or undefined cert merge right reference {rtok.text!r} in node {id_tok.text!r}",
                            line=rtok.line,
                            col=rtok.col,
                        )
                    w1, w2 = cert_widths[ltok.text], cert_widths[rtok.text]
                    k1, k2 = cert_out_ks[ltok.text], cert_out_ks[rtok.text]
                    w_tot = w1 + w2
                    if w_tot > MAX_ALG_NET_WIDTH:
                        raise SBeanError(
                            f"cert merge {id_tok.text} total width {w_tot} exceeds {MAX_ALG_NET_WIDTH}",
                            line=nt.line,
                            col=nt.col,
                        )
                    if tk < 1 or tk > w_tot:
                        raise SBeanError(
                            f"cert merge {id_tok.text} top_k={tk} out of bounds [1, {w_tot}]",
                            line=tktok.line,
                            col=tktok.col,
                        )
                    if k1 != min(tk, w1) or k2 != min(tk, w2):
                        raise SBeanError(
                            f"cert merge {id_tok.text} child out_k mismatch: ({k1}, {k2}) != ({min(tk, w1)}, {min(tk, w2)})",
                            line=nt.line,
                            col=nt.col,
                        )
                    mwires = _parse_cmp_block(
                        cur,
                        width=k1 + k2,
                        max_wires=MAX_ALG_MERGE_WIRES,
                        context=f"cert merge {id_tok.text}",
                    )
                    if cur.peek().text == ";":
                        cur.advance()
                    cnodes.append(AlgCertMerge(id_tok.text, ltok.text, rtok.text, tk, mwires, nt.line, nt.col))
                    cert_widths[id_tok.text] = w_tot
                    cert_out_ks[id_tok.text] = min(tk, w_tot)
                    ast_nodes += 1 + len(mwires)

                elif nkw == "partition_merge":
                    cur.advance()
                    id_tok = cur.expect_ident("partition_merge node id")
                    if id_tok.text in cert_widths:
                        raise SBeanError(
                            f"Duplicate cert node id {id_tok.text!r}", line=id_tok.line, col=id_tok.col
                        )
                    cur.expect_punct("(")
                    cur.expect_kw("left")
                    cur.expect_punct(":")
                    ltok = cur.expect_ident("left child")
                    cur.expect_punct(",")
                    cur.expect_kw("right")
                    cur.expect_punct(":")
                    rtok = cur.expect_ident("right child")
                    cur.expect_punct(",")
                    cur.expect_kw("left_wires")
                    cur.expect_punct(":")
                    l_wires = _parse_int_list(cur, f"{id_tok.text}.left_wires", max_len=MAX_ALG_NET_WIDTH)
                    cur.expect_punct(",")
                    cur.expect_kw("right_wires")
                    cur.expect_punct(":")
                    r_wires = _parse_int_list(cur, f"{id_tok.text}.right_wires", max_len=MAX_ALG_NET_WIDTH)
                    cur.expect_punct(",")
                    cur.expect_kw("top_k")
                    cur.expect_punct(":")
                    tk, tktok = cur.expect_nat("partition_merge top_k", max_val=MAX_ALG_NET_WIDTH)
                    cur.expect_punct(")")
                    if ltok.text == id_tok.text or ltok.text not in cert_widths:
                        raise SBeanError(
                            f"Cyclic or undefined cert partition_merge left reference {ltok.text!r} in node {id_tok.text!r}",
                            line=ltok.line,
                            col=ltok.col,
                        )
                    if rtok.text == id_tok.text or rtok.text not in cert_widths:
                        raise SBeanError(
                            f"Cyclic or undefined cert partition_merge right reference {rtok.text!r} in node {id_tok.text!r}",
                            line=rtok.line,
                            col=rtok.col,
                        )
                    w1, w2 = cert_widths[ltok.text], cert_widths[rtok.text]
                    k1, k2 = cert_out_ks[ltok.text], cert_out_ks[rtok.text]
                    w_tot = w1 + w2
                    if len(l_wires) != w1 or len(r_wires) != w2:
                        raise SBeanError(
                            f"partition_merge {id_tok.text} wire-list lengths ({len(l_wires)}, {len(r_wires)}) != child widths ({w1}, {w2})",
                            line=nt.line,
                            col=nt.col,
                        )
                    _check_strictly_increasing_partition(
                        l_wires, r_wires, w_tot, line=nt.line, col=nt.col, ctx=f"partition_merge {id_tok.text}"
                    )
                    if tk < 1 or tk > w_tot:
                        raise SBeanError(
                            f"cert partition_merge {id_tok.text} top_k={tk} out of bounds [1, {w_tot}]",
                            line=tktok.line,
                            col=tktok.col,
                        )
                    if k1 != min(tk, w1) or k2 != min(tk, w2):
                        raise SBeanError(
                            f"cert partition_merge {id_tok.text} child out_k mismatch: ({k1}, {k2}) != ({min(tk, w1)}, {min(tk, w2)})",
                            line=nt.line,
                            col=nt.col,
                        )
                    mwires = _parse_cmp_block(
                        cur,
                        width=k1 + k2,
                        max_wires=MAX_ALG_MERGE_WIRES,
                        context=f"cert partition_merge {id_tok.text}",
                    )
                    if cur.peek().text == ";":
                        cur.advance()
                    cnodes.append(
                        AlgCertPartitionMerge(
                            id_tok.text,
                            ltok.text,
                            rtok.text,
                            l_wires,
                            r_wires,
                            tk,
                            mwires,
                            nt.line,
                            nt.col,
                        )
                    )
                    cert_widths[id_tok.text] = w_tot
                    cert_out_ks[id_tok.text] = min(tk, w_tot)
                    ast_nodes += 1 + len(mwires)

                else:
                    raise SBeanError(
                        f"Unsupported cert construct {nkw!r}", line=nt.line, col=nt.col
                    )

                if len(cnodes) > MAX_ALG_CERT_NODES:
                    raise SBeanError(
                        f"cert {ctok.text} node count exceeds limit {MAX_ALG_CERT_NODES}",
                        line=nt.line,
                        col=nt.col,
                        rejection_category="resource_limit_exceeded",
                    )

            cur.expect_punct("}")
            if not cnodes:
                raise SBeanError(f"cert {ctok.text} must declare at least 1 node", line=ctok.line, col=ctok.col)
            if root_name is None:
                raise SBeanError(f"cert {ctok.text} missing required 'root <nid>;' declaration", line=ctok.line, col=ctok.col)
            cdecl = AlgCertDecl(ctok.text, tuple(cnodes), root_name, tok.line, tok.col)
            seen_decl_names.add(ctok.text)
            decls.append(cdecl)
            ast_nodes += 1

        elif kw == "tiles":
            cur.advance()
            ntok = cur.expect_ident("tiles name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("rows")
            cur.expect_punct(":")
            n_rows, rtok = cur.expect_nat("tiles rows", max_val=MAX_ALG_GRID_DIM)
            if n_rows < 1:
                raise SBeanError("tiles rows must be >= 1", line=rtok.line, col=rtok.col)
            cur.expect_punct(",")
            cur.expect_kw("cols")
            cur.expect_punct(":")
            n_cols, ctok_g = cur.expect_nat("tiles cols", max_val=MAX_ALG_GRID_DIM)
            if n_cols < 1:
                raise SBeanError("tiles cols must be >= 1", line=ctok_g.line, col=ctok_g.col)
            cur.expect_punct(")")
            cur.expect_punct("{")
            rects: list[AlgTileRect] = []
            while cur.peek().text != "}":
                tt = cur.peek()
                if tt.kind == "EOF":
                    raise SBeanError(f"Unterminated tiles block {ntok.text}", line=tt.line, col=tt.col)
                cur.expect_kw("tile")
                cur.expect_punct("(")
                r0, _ = cur.expect_nat("tile row_start", max_val=n_rows)
                cur.expect_punct(",")
                r1, _ = cur.expect_nat("tile row_end", max_val=n_rows)
                cur.expect_punct(",")
                c0, _ = cur.expect_nat("tile col_start", max_val=n_cols)
                cur.expect_punct(",")
                c1, _ = cur.expect_nat("tile col_end", max_val=n_cols)
                cur.expect_punct(")")
                cur.expect_punct(";")
                if not (0 <= r0 < r1 <= n_rows) or not (0 <= c0 < c1 <= n_cols):
                    raise SBeanError(
                        f"Invalid tile({r0}, {r1}, {c0}, {c1}) for grid ({n_rows}, {n_cols}): "
                        "must satisfy 0 <= r0 < r1 <= rows and 0 <= c0 < c1 <= cols",
                        line=tt.line,
                        col=tt.col,
                    )
                rects.append(AlgTileRect(r0, r1, c0, c1, tt.line, tt.col))
                if len(rects) > MAX_ALG_TILES:
                    raise SBeanError(
                        f"tiles {ntok.text} count exceeds limit {MAX_ALG_TILES}",
                        line=tt.line,
                        col=tt.col,
                        rejection_category="resource_limit_exceeded",
                    )
            cur.expect_punct("}")
            tdecl = AlgTilesDecl(ntok.text, n_rows, n_cols, tuple(rects), tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(tdecl)
            ast_nodes += 1 + len(rects)

        elif kw == "groups":
            cur.advance()
            ntok = cur.expect_ident("groups name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("num_groups")
            cur.expect_punct(":")
            n_grp, gtok = cur.expect_nat("num_groups", max_val=MAX_ALG_GROUPS)
            if n_grp < 1:
                raise SBeanError("num_groups must be >= 1", line=gtok.line, col=gtok.col)
            cur.expect_punct(")")
            cur.expect_punct("{")
            entries: list[AlgGroupEntry] = []
            while cur.peek().text != "}":
                gt = cur.peek()
                if gt.kind == "EOF":
                    raise SBeanError(f"Unterminated groups block {ntok.text}", line=gt.line, col=gt.col)
                cur.expect_kw("group")
                cur.expect_punct("(")
                gid, gid_tok = cur.expect_nat("group_id", max_val=n_grp)
                if gid != len(entries):
                    raise SBeanError(
                        f"groups {ntok.text} expected sequential group_id {len(entries)}, got {gid}",
                        line=gid_tok.line,
                        col=gid_tok.col,
                    )
                cur.expect_punct(",")
                cur.expect_kw("actual")
                cur.expect_punct(":")
                actual_r, _ = cur.expect_nat("actual", max_val=MAX_ALG_GROUP_ROWS)
                cur.expect_punct(",")
                cur.expect_kw("tile_height")
                cur.expect_punct(":")
                tile_h, ht_tok = cur.expect_nat("tile_height", max_val=MAX_ALG_GROUP_TILE_H)
                if tile_h < 1:
                    raise SBeanError("tile_height must be >= 1", line=ht_tok.line, col=ht_tok.col)
                cur.expect_punct(",")
                cur.expect_kw("tile_count")
                cur.expect_punct(":")
                tile_c, _ = cur.expect_nat("tile_count", max_val=MAX_ALG_GROUP_TILE_COUNT)
                cur.expect_punct(")")
                cur.expect_punct(";")
                if actual_r > tile_h * tile_c:
                    raise SBeanError(
                        f"group({gid}) actual={actual_r} exceeds padded rows tile_height*tile_count={tile_h * tile_c}",
                        line=gt.line,
                        col=gt.col,
                    )
                entries.append(AlgGroupEntry(gid, actual_r, tile_h, tile_c, gt.line, gt.col))
                if len(entries) > n_grp:
                    raise SBeanError(
                        f"groups {ntok.text} declared more entries than num_groups={n_grp}",
                        line=gt.line,
                        col=gt.col,
                    )
            cur.expect_punct("}")
            if len(entries) != n_grp:
                raise SBeanError(
                    f"groups {ntok.text} has {len(entries)} entries (expected num_groups={n_grp})",
                    line=ntok.line,
                    col=ntok.col,
                )
            grdecl = AlgGroupsDecl(ntok.text, n_grp, tuple(entries), tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(grdecl)
            ast_nodes += 1 + len(entries)

        elif kw == "codec":
            cur.advance()
            ntok = cur.expect_ident("codec name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("mode")
            cur.expect_punct(":")
            mtok = cur.expect_ident("codec mode")
            if mtok.text not in ALLOWED_ALG_CODEC_MODES:
                raise SBeanError(
                    f"Unsupported codec mode {mtok.text!r}; allowed: {sorted(ALLOWED_ALG_CODEC_MODES)}",
                    line=mtok.line,
                    col=mtok.col,
                )
            mode = mtok.text
            cur.expect_punct(",")
            cur.expect_kw("length")
            cur.expect_punct(":")
            clen, ltok = cur.expect_nat("codec length", max_val=MAX_ALG_CODEC_ITEMS)
            bit_width: int | None = None
            if mode == "bitpack":
                cur.expect_punct(",")
                cur.expect_kw("bit_width")
                cur.expect_punct(":")
                bw, bwtok = cur.expect_nat("bit_width", max_val=64)
                if bw < 1:
                    raise SBeanError("codec bit_width must be >= 1", line=bwtok.line, col=bwtok.col)
                bit_width = bw
            cur.expect_punct(")")
            cur.expect_punct("{")

            words_val: tuple[int, ...] = ()
            saw_words = False
            first_val: int | None = None
            deltas_val: tuple[int, ...] = ()
            saw_deltas = False
            runs_val: list[tuple[int, int]] = []

            while cur.peek().text != "}":
                ft = cur.peek()
                if ft.kind == "EOF":
                    raise SBeanError(f"Unterminated codec block {ntok.text}", line=ft.line, col=ft.col)
                if mode == "bitpack":
                    if ft.kind == "IDENT" and ft.text == "words":
                        if saw_words:
                            raise SBeanError("Duplicate 'words' field in bitpack codec", line=ft.line, col=ft.col)
                        cur.advance()
                        words_val = _parse_int_list(
                            cur,
                            f"codec {ntok.text}.words",
                            max_len=MAX_ALG_CODEC_ITEMS,
                            allow_empty=(clen == 0),
                            max_val=MAX_ALG_CODEC_WORD_MAX,
                        )
                        cur.expect_punct(";")
                        saw_words = True
                    else:
                        raise SBeanError(
                            f"Expected 'words' in bitpack codec, got {ft.text!r}",
                            line=ft.line,
                            col=ft.col,
                        )
                elif mode == "delta":
                    if ft.kind == "IDENT" and ft.text == "first":
                        if first_val is not None:
                            raise SBeanError("Duplicate 'first' field in delta codec", line=ft.line, col=ft.col)
                        cur.advance()
                        first_val, _ = cur.expect_sint("delta first", max_abs=MAX_ALG_CODEC_INT_ABS)
                        cur.expect_punct(";")
                    elif ft.kind == "IDENT" and ft.text == "deltas":
                        if saw_deltas:
                            raise SBeanError("Duplicate 'deltas' field in delta codec", line=ft.line, col=ft.col)
                        cur.advance()
                        deltas_val = _parse_int_list(
                            cur,
                            f"codec {ntok.text}.deltas",
                            max_len=MAX_ALG_CODEC_ITEMS,
                            allow_empty=True,
                            allow_signed=True,
                            max_abs=MAX_ALG_CODEC_INT_ABS,
                        )
                        cur.expect_punct(";")
                        saw_deltas = True
                    else:
                        raise SBeanError(
                            f"Expected 'first' or 'deltas' in delta codec, got {ft.text!r}",
                            line=ft.line,
                            col=ft.col,
                        )
                else:  # rle
                    if ft.kind == "IDENT" and ft.text == "run":
                        cur.advance()
                        cur.expect_punct("(")
                        rv, _ = cur.expect_sint("rle value", max_abs=MAX_ALG_CODEC_INT_ABS)
                        cur.expect_punct(",")
                        rc, rctok = cur.expect_nat("rle count", max_val=MAX_ALG_CODEC_ITEMS)
                        if rc < 1:
                            raise SBeanError("rle run count must be >= 1", line=rctok.line, col=rctok.col)
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                        runs_val.append((rv, rc))
                        if len(runs_val) > MAX_ALG_CODEC_ITEMS:
                            raise SBeanError(
                                f"codec {ntok.text} run count exceeds limit {MAX_ALG_CODEC_ITEMS}",
                                line=ft.line,
                                col=ft.col,
                                rejection_category="resource_limit_exceeded",
                            )
                    else:
                        raise SBeanError(
                            f"Expected 'run(val, count);' in rle codec, got {ft.text!r}",
                            line=ft.line,
                            col=ft.col,
                        )
            cur.expect_punct("}")

            if mode == "bitpack":
                if not saw_words:
                    raise SBeanError(f"bitpack codec {ntok.text} missing required 'words [...];'", line=ntok.line, col=ntok.col)
                c_items = len(words_val)
            elif mode == "delta":
                if clen < 1:
                    raise SBeanError("delta codec length must be >= 1", line=ltok.line, col=ltok.col)
                if first_val is None:
                    raise SBeanError(f"delta codec {ntok.text} missing required 'first <int>;'", line=ntok.line, col=ntok.col)
                if not saw_deltas:
                    raise SBeanError(f"delta codec {ntok.text} missing required 'deltas [...];'", line=ntok.line, col=ntok.col)
                if len(deltas_val) != clen - 1:
                    raise SBeanError(
                        f"delta codec {ntok.text} deltas length {len(deltas_val)} != length - 1 ({clen - 1})",
                        line=ntok.line,
                        col=ntok.col,
                    )
                c_items = 1 + len(deltas_val)
            else:
                rle_sum = sum(rc for _, rc in runs_val)
                if rle_sum != clen:
                    raise SBeanError(
                        f"rle codec {ntok.text} total run count {rle_sum} != declared length {clen}",
                        line=ntok.line,
                        col=ntok.col,
                    )
                c_items = len(runs_val)
            cdecl_c = AlgCodecDecl(
                ntok.text,
                mode,
                clen,
                bit_width,
                words_val,
                first_val,
                deltas_val,
                tuple(runs_val),
                tok.line,
                tok.col,
            )
            seen_decl_names.add(ntok.text)
            decls.append(cdecl_c)
            ast_nodes += 1 + c_items

        elif kw == "witness":
            cur.advance()
            ntok = cur.expect_ident("witness name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("kind")
            cur.expect_punct(":")
            ktok = cur.expect_ident("witness kind")
            if ktok.text not in ALLOWED_ALG_WITNESS_KINDS:
                raise SBeanError(
                    f"Unsupported witness kind {ktok.text!r}; allowed: {sorted(ALLOWED_ALG_WITNESS_KINDS)}",
                    line=ktok.line,
                    col=ktok.col,
                )
            wkind = ktok.text
            allowed_fields = set(_WITNESS_CANONICAL_FIELD_ORDER[wkind])
            cur.expect_punct(")")
            cur.expect_punct("{")
            wfields: dict[str, Any] = {}
            while cur.peek().text != "}":
                ft = cur.peek()
                if ft.kind == "EOF":
                    raise SBeanError(f"Unterminated witness block {ntok.text}", line=ft.line, col=ft.col)
                f_tok = cur.expect_ident("witness field")
                fname = f_tok.text
                if fname not in allowed_fields:
                    raise SBeanError(
                        f"Disallowed field {fname!r} for witness kind {wkind!r}; allowed: {sorted(allowed_fields)}",
                        line=f_tok.line,
                        col=f_tok.col,
                    )
                if fname in wfields:
                    raise SBeanError(
                        f"Duplicate field {fname!r} in witness {ntok.text}",
                        line=f_tok.line,
                        col=f_tok.col,
                    )
                cur.expect_punct("=")
                ctx_f = f"witness {ntok.text}.{fname}"
                if wkind == "shortest_path":
                    fval: Any = _parse_int_list(
                        cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_empty=(fname == "pot"), max_val=MAX_ALG_WITNESS_INT_ABS
                    )
                elif wkind == "apsp":
                    fval = _parse_int_matrix(
                        cur,
                        ctx_f,
                        max_rows=MAX_ALG_WITNESS_MATRIX_DIM,
                        max_cols=MAX_ALG_WITNESS_MATRIX_DIM,
                        allow_none=True,
                        square=True,
                        max_abs=MAX_ALG_WITNESS_INT_ABS,
                    )
                elif wkind == "bellman_ford":
                    if fname == "mode":
                        mt = cur.expect_ident(ctx_f)
                        if mt.text not in ("distances", "neg_cycle"):
                            raise SBeanError(
                                f"bellman_ford mode must be 'distances' or 'neg_cycle', got {mt.text!r}",
                                line=mt.line,
                                col=mt.col,
                            )
                        fval = mt.text
                    elif fname == "dist":
                        fval = _parse_int_list(
                            cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_signed=True, allow_none=True, max_abs=MAX_ALG_WITNESS_INT_ABS
                        )
                    elif fname == "parent":
                        fval = _parse_int_list(
                            cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_none=True, max_val=MAX_ALG_WITNESS_ITEMS
                        )
                    else:
                        fval = _parse_int_list(
                            cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_empty=False, max_val=MAX_ALG_WITNESS_ITEMS
                        )
                elif wkind == "max_flow":
                    if fname == "flow":
                        fval = _parse_int_list(
                            cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_empty=True, max_val=MAX_ALG_WITNESS_INT_ABS
                        )
                    else:
                        fval = _parse_bool_list(cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_empty=False)
                elif wkind == "bipartite_matching":
                    if fname == "matching":
                        fval = _parse_nat_tuple_list(cur, ctx_f, arity=2, max_len=MAX_ALG_WITNESS_ITEMS)
                    else:
                        fval = _parse_int_list(
                            cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_empty=True, max_val=MAX_ALG_WITNESS_ITEMS
                        )
                elif wkind == "scc":
                    if fname in ("comp", "topo"):
                        fval = _parse_int_list(
                            cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_empty=True, max_val=MAX_ALG_WITNESS_ITEMS
                        )
                    else:
                        fval = _parse_int_matrix(
                            cur,
                            ctx_f,
                            max_rows=MAX_ALG_WITNESS_ITEMS,
                            max_cols=MAX_ALG_WITNESS_ITEMS,
                            allow_empty_matrix=True,
                            allow_empty_row=True,
                            rectangular=False,
                            max_abs=MAX_ALG_WITNESS_ITEMS,
                        )
                elif wkind == "triangle_count":
                    fval = _parse_nat_tuple_list(
                        cur, ctx_f, arity=3, max_len=MAX_ALG_WITNESS_ITEMS, strict_increasing=True
                    )
                elif wkind == "mst":
                    if fname in ("treeEdgeIndices", "depth"):
                        fval = _parse_int_list(
                            cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_empty=True, max_val=MAX_ALG_WITNESS_ITEMS
                        )
                    elif fname == "parentEdge":
                        fval = _parse_int_list(
                            cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_empty=True, allow_none=True, max_val=MAX_ALG_WITNESS_ITEMS
                        )
                    else:
                        fval = _parse_int_matrix(
                            cur,
                            ctx_f,
                            max_rows=MAX_ALG_WITNESS_ITEMS,
                            max_cols=MAX_ALG_WITNESS_ITEMS,
                            allow_empty_matrix=True,
                            allow_empty_row=True,
                            rectangular=False,
                            max_abs=MAX_ALG_WITNESS_ITEMS,
                        )
                elif wkind == "stable_sort":
                    fval = _parse_int_list(
                        cur, ctx_f, max_len=MAX_ALG_PERM_LEN, allow_empty=False, max_val=MAX_ALG_PERM_LEN
                    )
                    plen_w = len(fval)
                    if any(v >= plen_w for v in fval) or len(set(fval)) != plen_w:
                        raise SBeanError(
                            f"witness {ntok.text}.perm must be a bijection of 0..{plen_w - 1}",
                            line=f_tok.line,
                            col=f_tok.col,
                        )
                elif wkind == "edit_script":
                    fval = _parse_edit_list(cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS)
                elif wkind == "route_plan":
                    fval = _parse_int_list(
                        cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS, allow_empty=False, max_val=MAX_ALG_WITNESS_ITEMS
                    )
                elif wkind == "multi_path":
                    fval = _parse_int_matrix(
                        cur,
                        ctx_f,
                        max_rows=MAX_ALG_WITNESS_ITEMS,
                        max_cols=MAX_ALG_WITNESS_ITEMS,
                        allow_empty_matrix=False,
                        allow_empty_row=False,
                        rectangular=False,
                        max_abs=MAX_ALG_WITNESS_ITEMS,
                    )
                else:  # edit_distance
                    if fname == "script":
                        fval = _parse_edit_list(cur, ctx_f, max_len=MAX_ALG_WITNESS_ITEMS)
                    else:
                        fval = _parse_int_matrix(
                            cur,
                            ctx_f,
                            max_rows=MAX_ALG_WITNESS_MATRIX_DIM,
                            max_cols=MAX_ALG_WITNESS_MATRIX_DIM,
                            rectangular=True,
                            max_abs=MAX_ALG_WITNESS_INT_ABS,
                        )
                cur.expect_punct(";")
                wfields[fname] = fval
            cur.expect_punct("}")

            # Validate exact required field set per witness kind (and mode for bellman_ford)
            if wkind == "bellman_ford":
                if "mode" not in wfields:
                    raise SBeanError(f"bellman_ford witness {ntok.text} missing required 'mode'", line=ntok.line, col=ntok.col)
                expected_f = (
                    {"mode", "dist", "parent"}
                    if wfields["mode"] == "distances"
                    else {"mode", "reachPath", "cyclePath"}
                )
                if set(wfields.keys()) != expected_f:
                    raise SBeanError(
                        f"bellman_ford witness mode={wfields['mode']!r} requires exact fields {sorted(expected_f)}, "
                        f"got {sorted(wfields.keys())}",
                        line=ntok.line,
                        col=ntok.col,
                    )
                if wfields["mode"] == "distances" and len(wfields["dist"]) != len(wfields["parent"]):
                    raise SBeanError(
                        f"bellman_ford dist length {len(wfields['dist'])} != parent length {len(wfields['parent'])}",
                        line=ntok.line,
                        col=ntok.col,
                    )
                if wfields["mode"] == "neg_cycle" and len(wfields["cyclePath"]) < 2:
                    raise SBeanError(
                        "bellman_ford cyclePath must contain at least 2 vertices",
                        line=ntok.line,
                        col=ntok.col,
                    )
            else:
                if set(wfields.keys()) != allowed_fields:
                    missing_f = sorted(allowed_fields - set(wfields.keys()))
                    raise SBeanError(
                        f"witness {ntok.text} (kind: {wkind}) missing required field(s): {missing_f}",
                        line=ntok.line,
                        col=ntok.col,
                    )
                if wkind == "apsp" and len(wfields["dist"]) != len(wfields["parent"]):
                    raise SBeanError(
                        f"apsp dist dim {len(wfields['dist'])} != parent dim {len(wfields['parent'])}",
                        line=ntok.line,
                        col=ntok.col,
                    )
                if wkind == "mst" and len(wfields["depth"]) != len(wfields["parentEdge"]):
                    raise SBeanError(
                        f"mst depth length {len(wfields['depth'])} != parentEdge length {len(wfields['parentEdge'])}",
                        line=ntok.line,
                        col=ntok.col,
                    )

            ordered_fields = tuple(
                (fk, wfields[fk]) for fk in _WITNESS_CANONICAL_FIELD_ORDER[wkind] if fk in wfields
            )
            wdecl = AlgWitnessDecl(ntok.text, wkind, ordered_fields, tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(wdecl)
            ast_nodes += 1 + _count_witness_items(wdecl)

        elif kw == "bitdag":
            cur.advance()
            ntok = cur.expect_ident("bitdag name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("inputs")
            cur.expect_punct(":")
            n_in, itok = cur.expect_nat("bitdag inputs", max_val=MAX_ALG_BITDAG_INPUTS)
            if n_in < 1:
                raise SBeanError("bitdag inputs must be >= 1", line=itok.line, col=itok.col)
            cur.expect_punct(",")
            cur.expect_kw("outputs")
            cur.expect_punct(":")
            n_out, otok = cur.expect_nat("bitdag outputs", max_val=MAX_ALG_BITDAG_OUTPUTS)
            if n_out < 1:
                raise SBeanError("bitdag outputs must be >= 1", line=otok.line, col=otok.col)
            cur.expect_punct(",")
            cur.expect_kw("cost_mode")
            cur.expect_punct(":")
            cm_tok = cur.expect_ident("bitdag cost_mode")
            if cm_tok.text not in ALLOWED_BITDAG_COST_MODES:
                raise SBeanError(
                    f"Invalid bitdag cost_mode {cm_tok.text!r}; expected one of {sorted(ALLOWED_BITDAG_COST_MODES)}",
                    line=cm_tok.line,
                    col=cm_tok.col,
                )
            cur.expect_punct(")")
            cur.expect_punct("{")

            bops: list[AlgBitDagOp] = []
            bouts: dict[int, int] = {}

            def _parse_bitdag_ref(cur_idx: int) -> int:
                rt = cur.expect_ident("bitdag operand ref")
                mx = _BIT_TROP_VAR_RE.match(rt.text)
                if mx:
                    xi = int(mx.group(1))
                    if xi >= n_in:
                        raise SBeanError(
                            f"bitdag {ntok.text} input {rt.text!r} out of bounds [0, {n_in - 1}]",
                            line=rt.line,
                            col=rt.col,
                        )
                    return xi
                mt = _BIT_TROP_TMP_RE.match(rt.text)
                if mt:
                    tk = int(mt.group(1))
                    if tk >= cur_idx:
                        raise SBeanError(
                            f"bitdag {ntok.text} references forward/self/undefined temp {rt.text!r} at t{cur_idx}",
                            line=rt.line,
                            col=rt.col,
                        )
                    return n_in + tk
                raise SBeanError(
                    f"Invalid bitdag operand ref {rt.text!r}; expected x<i> or earlier t<k>",
                    line=rt.line,
                    col=rt.col,
                )

            while cur.peek().text != "}":
                st = cur.peek()
                if st.kind == "EOF":
                    raise SBeanError(f"Unterminated bitdag {ntok.text}", line=st.line, col=st.col)
                if st.kind == "IDENT" and st.text == "out":
                    cur.advance()
                    cur.expect_punct("[")
                    oj, oj_tok = cur.expect_nat("bitdag out index", max_val=n_out - 1)
                    cur.expect_punct("]")
                    if oj in bouts:
                        raise SBeanError(
                            f"Duplicate out[{oj}] assignment in bitdag {ntok.text}",
                            line=oj_tok.line,
                            col=oj_tok.col,
                        )
                    cur.expect_punct("=")
                    ref_reg = _parse_bitdag_ref(len(bops))
                    cur.expect_punct(";")
                    bouts[oj] = ref_reg
                else:
                    if bouts:
                        raise SBeanError(
                            f"bitdag op statement cannot appear after 'out[...]' in {ntok.text}",
                            line=st.line,
                            col=st.col,
                        )
                    lhs_tok = cur.expect_ident("bitdag temp assignment (t<idx>)")
                    mlhs = _BIT_TROP_TMP_RE.match(lhs_tok.text)
                    if not mlhs or int(mlhs.group(1)) != len(bops):
                        raise SBeanError(
                            f"bitdag {ntok.text} requires strictly sequential temp t{len(bops)}, got {lhs_tok.text!r}",
                            line=lhs_tok.line,
                            col=lhs_tok.col,
                        )
                    if len(bops) >= MAX_ALG_BITDAG_OPS:
                        raise SBeanError(
                            f"bitdag {ntok.text} op count exceeds limit {MAX_ALG_BITDAG_OPS}",
                            line=lhs_tok.line,
                            col=lhs_tok.col,
                            rejection_category="resource_limit_exceeded",
                        )
                    cur.expect_punct("=")
                    op_tok = cur.expect_ident("bitdag gate op")
                    if op_tok.text not in ALLOWED_BITDAG_OPS:
                        raise SBeanError(
                            f"Unsupported bitdag op {op_tok.text!r}; allowed: {sorted(ALLOWED_BITDAG_OPS)}",
                            line=op_tok.line,
                            col=op_tok.col,
                        )
                    cur.expect_punct("(")
                    if op_tok.text == "const":
                        cv, cv_tok = cur.expect_nat("bitdag const value", max_val=1)
                        if cv not in (0, 1):
                            raise SBeanError("bitdag const value must be 0 or 1", line=cv_tok.line, col=cv_tok.col)
                        bargs: tuple[int, ...] = (cv,)
                    elif op_tok.text == "not":
                        a0 = _parse_bitdag_ref(len(bops))
                        bargs = (a0,)
                    else:
                        a0 = _parse_bitdag_ref(len(bops))
                        cur.expect_punct(",")
                        a1 = _parse_bitdag_ref(len(bops))
                        bargs = (a0, a1)
                    cur.expect_punct(")")
                    cur.expect_punct(";")
                    bops.append(AlgBitDagOp(len(bops), op_tok.text, bargs, st.line, st.col))
            cur.expect_punct("}")
            if len(bouts) != n_out:
                missing_o = [j for j in range(n_out) if j not in bouts]
                raise SBeanError(
                    f"bitdag {ntok.text} missing required output assignment(s): {missing_o}",
                    line=ntok.line,
                    col=ntok.col,
                )
            bdecl = AlgBitDagDecl(
                ntok.text,
                n_in,
                n_out,
                cm_tok.text,
                tuple(bops),
                tuple(bouts[j] for j in range(n_out)),
                tok.line,
                tok.col,
            )
            seen_decl_names.add(ntok.text)
            decls.append(bdecl)
            ast_nodes += 1 + len(bops) + n_out

        elif kw == "tropdag":
            cur.advance()
            ntok = cur.expect_ident("tropdag name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("inputs")
            cur.expect_punct(":")
            n_in, itok = cur.expect_nat("tropdag inputs", max_val=MAX_ALG_TROPDAG_INPUTS)
            if n_in < 1:
                raise SBeanError("tropdag inputs must be >= 1", line=itok.line, col=itok.col)
            cur.expect_punct(",")
            cur.expect_kw("outputs")
            cur.expect_punct(":")
            n_out, otok = cur.expect_nat("tropdag outputs", max_val=MAX_ALG_TROPDAG_OUTPUTS)
            if n_out < 1:
                raise SBeanError("tropdag outputs must be >= 1", line=otok.line, col=otok.col)
            cur.expect_punct(",")
            cur.expect_kw("semiring")
            cur.expect_punct(":")
            sr_tok = cur.expect_ident("tropdag semiring")
            if sr_tok.text not in ALLOWED_TROPDAG_SEMIRINGS:
                raise SBeanError(
                    f"Invalid tropdag semiring {sr_tok.text!r}; expected one of {sorted(ALLOWED_TROPDAG_SEMIRINGS)}",
                    line=sr_tok.line,
                    col=sr_tok.col,
                )
            semiring = sr_tok.text
            cur.expect_punct(")")
            cur.expect_punct("{")

            tops: list[AlgTropDagOp] = []
            touts: dict[int, int] = {}

            def _parse_tropdag_ref(cur_idx: int) -> int:
                rt = cur.expect_ident("tropdag operand ref")
                mx = _BIT_TROP_VAR_RE.match(rt.text)
                if mx:
                    xi = int(mx.group(1))
                    if xi >= n_in:
                        raise SBeanError(
                            f"tropdag {ntok.text} input {rt.text!r} out of bounds [0, {n_in - 1}]",
                            line=rt.line,
                            col=rt.col,
                        )
                    return xi
                mt = _BIT_TROP_TMP_RE.match(rt.text)
                if mt:
                    tk = int(mt.group(1))
                    if tk >= cur_idx:
                        raise SBeanError(
                            f"tropdag {ntok.text} references forward/self/undefined temp {rt.text!r} at t{cur_idx}",
                            line=rt.line,
                            col=rt.col,
                        )
                    return n_in + tk
                raise SBeanError(
                    f"Invalid tropdag operand ref {rt.text!r}; expected x<i> or earlier t<k>",
                    line=rt.line,
                    col=rt.col,
                )

            while cur.peek().text != "}":
                st = cur.peek()
                if st.kind == "EOF":
                    raise SBeanError(f"Unterminated tropdag {ntok.text}", line=st.line, col=st.col)
                if st.kind == "IDENT" and st.text == "out":
                    cur.advance()
                    cur.expect_punct("[")
                    oj, oj_tok = cur.expect_nat("tropdag out index", max_val=n_out - 1)
                    cur.expect_punct("]")
                    if oj in touts:
                        raise SBeanError(
                            f"Duplicate out[{oj}] assignment in tropdag {ntok.text}",
                            line=oj_tok.line,
                            col=oj_tok.col,
                        )
                    cur.expect_punct("=")
                    ref_reg = _parse_tropdag_ref(len(tops))
                    cur.expect_punct(";")
                    touts[oj] = ref_reg
                else:
                    if touts:
                        raise SBeanError(
                            f"tropdag op statement cannot appear after 'out[...]' in {ntok.text}",
                            line=st.line,
                            col=st.col,
                        )
                    lhs_tok = cur.expect_ident("tropdag temp assignment (t<idx>)")
                    mlhs = _BIT_TROP_TMP_RE.match(lhs_tok.text)
                    if not mlhs or int(mlhs.group(1)) != len(tops):
                        raise SBeanError(
                            f"tropdag {ntok.text} requires strictly sequential temp t{len(tops)}, got {lhs_tok.text!r}",
                            line=lhs_tok.line,
                            col=lhs_tok.col,
                        )
                    if len(tops) >= MAX_ALG_TROPDAG_OPS:
                        raise SBeanError(
                            f"tropdag {ntok.text} op count exceeds limit {MAX_ALG_TROPDAG_OPS}",
                            line=lhs_tok.line,
                            col=lhs_tok.col,
                            rejection_category="resource_limit_exceeded",
                        )
                    cur.expect_punct("=")
                    op_tok = cur.expect_ident("tropdag op")
                    if op_tok.text == "add":
                        cur.expect_punct("(")
                        a0 = _parse_tropdag_ref(len(tops))
                        cur.expect_punct(",")
                        cval, _ = cur.expect_sint("tropdag add constant", max_abs=MAX_ALG_TROPDAG_CONST_ABS)
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                        targs: tuple[int, ...] = (a0, cval)
                    elif op_tok.text == "min":
                        if semiring != "min_plus":
                            raise SBeanError(
                                f"tropdag op 'min' is forbidden in semiring {semiring!r}",
                                line=op_tok.line,
                                col=op_tok.col,
                            )
                        cur.expect_punct("(")
                        a0 = _parse_tropdag_ref(len(tops))
                        cur.expect_punct(",")
                        a1 = _parse_tropdag_ref(len(tops))
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                        targs = (a0, a1)
                    elif op_tok.text == "max":
                        if semiring != "max_plus":
                            raise SBeanError(
                                f"tropdag op 'max' is forbidden in semiring {semiring!r}",
                                line=op_tok.line,
                                col=op_tok.col,
                            )
                        cur.expect_punct("(")
                        a0 = _parse_tropdag_ref(len(tops))
                        cur.expect_punct(",")
                        a1 = _parse_tropdag_ref(len(tops))
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                        targs = (a0, a1)
                    else:
                        allowed_sr_op = "min" if semiring == "min_plus" else "max"
                        raise SBeanError(
                            f"Unsupported tropdag op {op_tok.text!r} for semiring {semiring!r}; allowed: ['add', {allowed_sr_op!r}]",
                            line=op_tok.line,
                            col=op_tok.col,
                        )
                    tops.append(AlgTropDagOp(len(tops), op_tok.text, targs, st.line, st.col))
            cur.expect_punct("}")
            if len(touts) != n_out:
                missing_t = [j for j in range(n_out) if j not in touts]
                raise SBeanError(
                    f"tropdag {ntok.text} missing required output assignment(s): {missing_t}",
                    line=ntok.line,
                    col=ntok.col,
                )
            tdecl_tr = AlgTropDagDecl(
                ntok.text,
                n_in,
                n_out,
                semiring,
                tuple(tops),
                tuple(touts[j] for j in range(n_out)),
                tok.line,
                tok.col,
            )
            seen_decl_names.add(ntok.text)
            decls.append(tdecl_tr)
            ast_nodes += 1 + len(tops) + n_out

        elif kw == "memsched":
            cur.advance()
            ntok = cur.expect_ident("memsched name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("capacity")
            cur.expect_punct(":")
            cap, cap_tok = cur.expect_nat("memsched capacity", max_val=MAX_ALG_MEMSCHED_CAPACITY)
            if cap < 1:
                raise SBeanError("memsched capacity must be >= 1", line=cap_tok.line, col=cap_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("allow_recompute")
            cur.expect_punct(":")
            ar_tok = cur.expect_ident("memsched allow_recompute")
            if ar_tok.text == "true":
                allow_recompute = True
            elif ar_tok.text == "false":
                allow_recompute = False
            else:
                raise SBeanError(
                    f"memsched allow_recompute must be 'true' or 'false', got {ar_tok.text!r}",
                    line=ar_tok.line,
                    col=ar_tok.col,
                )
            cur.expect_punct(")")
            cur.expect_punct("{")
            instrs: list[AlgMemSchedInstr] = []
            while cur.peek().text != "}":
                it = cur.peek()
                if it.kind == "EOF":
                    raise SBeanError(f"Unterminated memsched {ntok.text}", line=it.line, col=it.col)
                op_tok = cur.expect_ident("memsched instruction")
                if op_tok.text not in ALLOWED_MEMSCHED_OPS:
                    raise SBeanError(
                        f"Unsupported memsched instruction {op_tok.text!r}; allowed: {sorted(ALLOWED_MEMSCHED_OPS)}",
                        line=op_tok.line,
                        col=op_tok.col,
                    )
                cur.expect_punct("(")
                item_id, _ = cur.expect_nat(f"memsched {op_tok.text} id", max_val=MAX_ALG_MEMSCHED_ID)
                cur.expect_punct(")")
                cur.expect_punct(";")
                instrs.append(AlgMemSchedInstr(op_tok.text, item_id, it.line, it.col))
                if len(instrs) > MAX_ALG_MEMSCHED_INSTRS:
                    raise SBeanError(
                        f"memsched {ntok.text} instruction count exceeds limit {MAX_ALG_MEMSCHED_INSTRS}",
                        line=it.line,
                        col=it.col,
                        rejection_category="resource_limit_exceeded",
                    )
            cur.expect_punct("}")
            if not instrs:
                raise SBeanError(
                    f"memsched {ntok.text} must contain at least 1 instruction",
                    line=ntok.line,
                    col=ntok.col,
                )
            mdecl = AlgMemSchedDecl(ntok.text, cap, allow_recompute, tuple(instrs), tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(mdecl)
            ast_nodes += 1 + len(instrs)

        elif kw == "fusion_remat_dag":
            cur.advance()
            ntok = cur.expect_ident("fusion_remat_dag name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("capacity")
            cur.expect_punct(":")
            cap, cap_tok = cur.expect_nat("fusion_remat_dag capacity", max_val=MAX_ALG_FUSION_CAPACITY)
            if cap < 1:
                raise SBeanError("fusion_remat_dag capacity must be >= 1", line=cap_tok.line, col=cap_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("allow_recompute")
            cur.expect_punct(":")
            ar_tok = cur.expect_ident("fusion_remat_dag allow_recompute")
            if ar_tok.text == "true":
                allow_recompute = True
            elif ar_tok.text == "false":
                allow_recompute = False
            else:
                raise SBeanError(
                    f"fusion_remat_dag allow_recompute must be 'true' or 'false', got {ar_tok.text!r}",
                    line=ar_tok.line,
                    col=ar_tok.col,
                )
            cur.expect_punct(")")
            cur.expect_punct("{")
            instrs = []
            while cur.peek().text != "}":
                it = cur.peek()
                if it.kind == "EOF":
                    raise SBeanError(f"Unterminated fusion_remat_dag {ntok.text}", line=it.line, col=it.col)
                op_tok = cur.expect_ident("fusion_remat_dag instruction")
                if op_tok.text not in ALLOWED_MEMSCHED_OPS:
                    raise SBeanError(
                        f"Unsupported fusion_remat_dag instruction {op_tok.text!r}; allowed: {sorted(ALLOWED_MEMSCHED_OPS)}",
                        line=op_tok.line,
                        col=op_tok.col,
                    )
                cur.expect_punct("(")
                item_id, _ = cur.expect_nat(f"fusion_remat_dag {op_tok.text} id", max_val=MAX_ALG_FUSION_ID)
                cur.expect_punct(")")
                cur.expect_punct(";")
                instrs.append(AlgMemSchedInstr(op_tok.text, item_id, it.line, it.col))
                if len(instrs) > MAX_ALG_FUSION_INSTRS:
                    raise SBeanError(
                        f"fusion_remat_dag {ntok.text} instruction count exceeds limit {MAX_ALG_FUSION_INSTRS}",
                        line=it.line,
                        col=it.col,
                        rejection_category="resource_limit_exceeded",
                    )
            cur.expect_punct("}")
            if not instrs:
                raise SBeanError(
                    f"fusion_remat_dag {ntok.text} must contain at least 1 instruction",
                    line=ntok.line,
                    col=ntok.col,
                )
            fdecl = AlgFusionRematDAGDecl(ntok.text, cap, allow_recompute, tuple(instrs), tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(fdecl)
            ast_nodes += 1 + len(instrs)

        elif kw == "commsched":
            cur.advance()
            ntok = cur.expect_ident("commsched name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("ranks")
            cur.expect_punct(":")
            n_ranks, r_tok = cur.expect_nat("commsched ranks", max_val=MAX_ALG_COMMSCHED_RANKS)
            if n_ranks < 2:
                raise SBeanError("commsched ranks must be >= 2", line=r_tok.line, col=r_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("chunks")
            cur.expect_punct(":")
            n_chunks, c_tok = cur.expect_nat("commsched chunks", max_val=MAX_ALG_COMMSCHED_CHUNKS)
            if n_chunks < 1:
                raise SBeanError("commsched chunks must be >= 1", line=c_tok.line, col=c_tok.col)
            cur.expect_punct(")")
            cur.expect_punct("{")
            rounds_list: list[AlgCommRound] = []
            total_xfers = 0
            while cur.peek().text != "}":
                rt = cur.peek()
                if rt.kind == "EOF":
                    raise SBeanError(f"Unterminated commsched {ntok.text}", line=rt.line, col=rt.col)
                cur.expect_kw("round")
                cur.expect_punct("{")
                ops_list: list[AlgCommOp] = []
                while cur.peek().text != "}":
                    ot = cur.peek()
                    if ot.kind == "EOF":
                        raise SBeanError(f"Unterminated round in commsched {ntok.text}", line=ot.line, col=ot.col)
                    op_tok = cur.expect_ident("commsched op")
                    if op_tok.text not in ALLOWED_COMMSCHED_OPS:
                        raise SBeanError(
                            f"Unsupported commsched op {op_tok.text!r}; allowed: {sorted(ALLOWED_COMMSCHED_OPS)}",
                            line=op_tok.line,
                            col=op_tok.col,
                        )
                    src_r, src_tok = cur.expect_nat(f"commsched {op_tok.text} src", max_val=n_ranks - 1)
                    cur.expect_punct("->")
                    dst_r, dst_tok = cur.expect_nat(f"commsched {op_tok.text} dst", max_val=n_ranks - 1)
                    if src_r == dst_r:
                        raise SBeanError(
                            f"commsched {op_tok.text} src and dst must differ (got {src_r})",
                            line=dst_tok.line,
                            col=dst_tok.col,
                        )
                    cur.expect_kw("chunk")
                    chk_id, _ = cur.expect_nat(f"commsched {op_tok.text} chunk", max_val=n_chunks - 1)
                    cur.expect_punct(";")
                    ops_list.append(AlgCommOp(op_tok.text, src_r, dst_r, chk_id, ot.line, ot.col))
                    total_xfers += 1
                    if total_xfers > MAX_ALG_COMMSCHED_TRANSFERS:
                        raise SBeanError(
                            f"commsched {ntok.text} total transfers exceed limit {MAX_ALG_COMMSCHED_TRANSFERS}",
                            line=ot.line,
                            col=ot.col,
                            rejection_category="resource_limit_exceeded",
                        )
                cur.expect_punct("}")
                if not ops_list:
                    raise SBeanError(
                        f"commsched {ntok.text} round must contain at least 1 transfer",
                        line=rt.line,
                        col=rt.col,
                    )
                rounds_list.append(AlgCommRound(tuple(ops_list), rt.line, rt.col))
                if len(rounds_list) > MAX_ALG_COMMSCHED_ROUNDS:
                    raise SBeanError(
                        f"commsched {ntok.text} round count exceeds limit {MAX_ALG_COMMSCHED_ROUNDS}",
                        line=rt.line,
                        col=rt.col,
                        rejection_category="resource_limit_exceeded",
                    )
            cur.expect_punct("}")
            cdecl = AlgCommSchedDecl(ntok.text, n_ranks, n_chunks, tuple(rounds_list), tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(cdecl)
            ast_nodes += 1 + len(rounds_list) + total_xfers

        elif kw == "bilin_tensor":
            cur.advance()
            ntok = cur.expect_ident("bilin_tensor name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("n_a")
            cur.expect_punct(":")
            n_a, na_tok = cur.expect_nat("bilin_tensor n_a", max_val=MAX_ALG_BILIN_DIM)
            if n_a < 1:
                raise SBeanError("bilin_tensor n_a must be >= 1", line=na_tok.line, col=na_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("n_b")
            cur.expect_punct(":")
            n_b, nb_tok = cur.expect_nat("bilin_tensor n_b", max_val=MAX_ALG_BILIN_DIM)
            if n_b < 1:
                raise SBeanError("bilin_tensor n_b must be >= 1", line=nb_tok.line, col=nb_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("n_c")
            cur.expect_punct(":")
            n_c, nc_tok = cur.expect_nat("bilin_tensor n_c", max_val=MAX_ALG_BILIN_DIM)
            if n_c < 1:
                raise SBeanError("bilin_tensor n_c must be >= 1", line=nc_tok.line, col=nc_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("denom")
            cur.expect_punct(":")
            denom_val, dn_tok = cur.expect_nat("bilin_tensor denom", max_val=MAX_ALG_BILIN_DENOM)
            if denom_val < 1:
                raise SBeanError("bilin_tensor denom must be >= 1", line=dn_tok.line, col=dn_tok.col)
            cur.expect_punct(")")
            cur.expect_punct("{")

            def _parse_sparse_pair_list(dim_limit: int, vec_label: str) -> tuple[tuple[int, int], ...]:
                cur.expect_punct("[")
                pairs: list[tuple[int, int]] = []
                prev_idx = -1
                if cur.peek().text == "]":
                    bt = cur.peek()
                    raise SBeanError(
                        f"bilin_tensor {ntok.text} {vec_label} sparse list must be non-empty",
                        line=bt.line,
                        col=bt.col,
                    )
                while True:
                    cur.expect_punct("(")
                    idx_v, idx_tok = cur.expect_nat(
                        f"bilin_tensor {vec_label} index", max_val=dim_limit - 1
                    )
                    if idx_v <= prev_idx:
                        raise SBeanError(
                            f"bilin_tensor {ntok.text} {vec_label} indices must be strictly increasing "
                            f"(got {idx_v} after {prev_idx})",
                            line=idx_tok.line,
                            col=idx_tok.col,
                        )
                    prev_idx = idx_v
                    cur.expect_punct(",")
                    c_v, c_tok = cur.expect_sint(
                        f"bilin_tensor {vec_label} coeff", max_abs=MAX_ALG_BILIN_COEFF_ABS
                    )
                    if c_v == 0:
                        raise SBeanError(
                            f"bilin_tensor {ntok.text} {vec_label} coefficient must be nonzero",
                            line=c_tok.line,
                            col=c_tok.col,
                        )
                    cur.expect_punct(")")
                    pairs.append((idx_v, c_v))
                    if cur.peek().text == ",":
                        cur.advance()
                        continue
                    break
                cur.expect_punct("]")
                return tuple(pairs)

            b_terms: list[AlgBilinTerm] = []
            b_pairs_total = 0
            while cur.peek().text != "}":
                tt = cur.peek()
                if tt.kind == "EOF":
                    raise SBeanError(f"Unterminated bilin_tensor {ntok.text}", line=tt.line, col=tt.col)
                cur.expect_kw("term")
                cur.expect_punct("(")
                u_vec = _parse_sparse_pair_list(n_a, "u")
                cur.expect_punct(",")
                v_vec = _parse_sparse_pair_list(n_b, "v")
                cur.expect_punct(",")
                w_vec = _parse_sparse_pair_list(n_c, "w")
                cur.expect_punct(")")
                cur.expect_punct(";")
                b_terms.append(AlgBilinTerm(u_vec, v_vec, w_vec, tt.line, tt.col))
                b_pairs_total += len(u_vec) + len(v_vec) + len(w_vec)
                if len(b_terms) > MAX_ALG_BILIN_RANK:
                    raise SBeanError(
                        f"bilin_tensor {ntok.text} term count exceeds limit {MAX_ALG_BILIN_RANK}",
                        line=tt.line,
                        col=tt.col,
                        rejection_category="resource_limit_exceeded",
                    )
            cur.expect_punct("}")
            if not b_terms:
                raise SBeanError(
                    f"bilin_tensor {ntok.text} must declare at least 1 term",
                    line=ntok.line,
                    col=ntok.col,
                )
            bdecl_bt = AlgBilinTensorDecl(
                ntok.text, n_a, n_b, n_c, denom_val, tuple(b_terms), tok.line, tok.col
            )
            seen_decl_names.add(ntok.text)
            decls.append(bdecl_bt)
            ast_nodes += 1 + len(b_terms) + b_pairs_total

        elif kw == "poly_approx":
            cur.advance()
            ntok = cur.expect_ident("poly_approx name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("scale")
            cur.expect_punct(":")
            scale_v, sc_tok = cur.expect_nat("poly_approx scale", max_val=MAX_ALG_POLY_SCALE)
            if scale_v < 1:
                raise SBeanError("poly_approx scale must be >= 1", line=sc_tok.line, col=sc_tok.col)
            cur.expect_punct(")")
            cur.expect_punct("{")
            p_steps: list[AlgPolyApproxStep] = []
            p_coeffs_total = 0
            while cur.peek().text != "}":
                st = cur.peek()
                if st.kind == "EOF":
                    raise SBeanError(f"Unterminated poly_approx {ntok.text}", line=st.line, col=st.col)
                cur.expect_kw("step")
                cur.expect_punct("(")
                step_cs: list[int] = []
                if cur.peek().text == ")":
                    raise SBeanError(
                        f"poly_approx {ntok.text} step must have at least 1 coefficient",
                        line=st.line,
                        col=st.col,
                    )
                while True:
                    cv, _ = cur.expect_sint("poly_approx coeff", max_abs=MAX_ALG_POLY_COEFF_ABS)
                    step_cs.append(cv)
                    if len(step_cs) > MAX_ALG_POLY_DEGREE + 1:
                        raise SBeanError(
                            f"poly_approx {ntok.text} step degree exceeds limit {MAX_ALG_POLY_DEGREE}",
                            line=st.line,
                            col=st.col,
                            rejection_category="resource_limit_exceeded",
                        )
                    if cur.peek().text == ",":
                        cur.advance()
                        continue
                    break
                cur.expect_punct(")")
                cur.expect_punct(";")
                if step_cs[-1] == 0:
                    raise SBeanError(
                        f"poly_approx {ntok.text} step leading coefficient must be nonzero",
                        line=st.line,
                        col=st.col,
                    )
                p_steps.append(AlgPolyApproxStep(tuple(step_cs), st.line, st.col))
                p_coeffs_total += len(step_cs)
                if len(p_steps) > MAX_ALG_POLY_STEPS:
                    raise SBeanError(
                        f"poly_approx {ntok.text} step count exceeds limit {MAX_ALG_POLY_STEPS}",
                        line=st.line,
                        col=st.col,
                        rejection_category="resource_limit_exceeded",
                    )
            cur.expect_punct("}")
            if not p_steps:
                raise SBeanError(
                    f"poly_approx {ntok.text} must declare at least 1 step",
                    line=ntok.line,
                    col=ntok.col,
                )
            pdecl = AlgPolyApproxDecl(ntok.text, scale_v, tuple(p_steps), tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(pdecl)
            ast_nodes += 1 + len(p_steps) + p_coeffs_total

        elif kw == "quant_linear":
            cur.advance()
            ntok = cur.expect_ident("quant_linear name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("inputs")
            cur.expect_punct(":")
            qn_in, qitok = cur.expect_nat("quant_linear inputs", max_val=MAX_ALG_QUANT_IO)
            if qn_in < 1:
                raise SBeanError("quant_linear inputs must be >= 1", line=qitok.line, col=qitok.col)
            cur.expect_punct(",")
            cur.expect_kw("outputs")
            cur.expect_punct(":")
            qn_out, qotok = cur.expect_nat("quant_linear outputs", max_val=MAX_ALG_QUANT_IO)
            if qn_out < 1:
                raise SBeanError("quant_linear outputs must be >= 1", line=qotok.line, col=qotok.col)
            cur.expect_punct(")")
            cur.expect_punct("{")

            def _parse_quant_ref(cur_op_count: int) -> int:
                rt = cur.expect_ident("quant_linear operand")
                mx = _BIT_TROP_VAR_RE.match(rt.text)
                if mx:
                    idx_v = int(mx.group(1))
                    if idx_v >= qn_in:
                        raise SBeanError(
                            f"quant_linear {ntok.text} input {rt.text} out of range [0, {qn_in - 1}]",
                            line=rt.line,
                            col=rt.col,
                        )
                    return idx_v
                mt = _BIT_TROP_TMP_RE.match(rt.text)
                if mt:
                    t_idx = int(mt.group(1))
                    if t_idx >= cur_op_count:
                        raise SBeanError(
                            f"quant_linear {ntok.text} references undefined/forward temp {rt.text}",
                            line=rt.line,
                            col=rt.col,
                        )
                    return qn_in + t_idx
                raise SBeanError(
                    f"quant_linear {ntok.text} invalid operand {rt.text!r}; expected x<i> or t<k>",
                    line=rt.line,
                    col=rt.col,
                )

            qops: list[AlgQuantOp] = []
            qouts: dict[int, int] = {}
            while cur.peek().text != "}":
                st = cur.peek()
                if st.kind == "EOF":
                    raise SBeanError(f"Unterminated quant_linear {ntok.text}", line=st.line, col=st.col)
                if st.kind == "IDENT" and st.text == "out":
                    cur.advance()
                    cur.expect_punct("[")
                    oj, oj_tok = cur.expect_nat("quant_linear output index", max_val=qn_out - 1)
                    cur.expect_punct("]")
                    if oj in qouts:
                        raise SBeanError(
                            f"quant_linear {ntok.text} duplicate output assignment out[{oj}]",
                            line=oj_tok.line,
                            col=oj_tok.col,
                        )
                    cur.expect_punct("=")
                    ref_v = _parse_quant_ref(len(qops))
                    cur.expect_punct(";")
                    qouts[oj] = ref_v
                else:
                    if qouts:
                        raise SBeanError(
                            f"quant_linear {ntok.text} ops cannot appear after out[...] assignments",
                            line=st.line,
                            col=st.col,
                        )
                    lhs_tok = cur.expect_ident("quant_linear temp name")
                    mt = _BIT_TROP_TMP_RE.match(lhs_tok.text)
                    if not mt or int(mt.group(1)) != len(qops):
                        raise SBeanError(
                            f"quant_linear {ntok.text} requires strictly sequential temp t{len(qops)}, got {lhs_tok.text!r}",
                            line=lhs_tok.line,
                            col=lhs_tok.col,
                        )
                    if len(qops) >= MAX_ALG_QUANT_OPS:
                        raise SBeanError(
                            f"quant_linear {ntok.text} op count exceeds limit {MAX_ALG_QUANT_OPS}",
                            line=lhs_tok.line,
                            col=lhs_tok.col,
                            rejection_category="resource_limit_exceeded",
                        )
                    cur.expect_punct("=")
                    op_tok = cur.expect_ident("quant_linear op")
                    if op_tok.text not in ALLOWED_QUANT_OPS:
                        raise SBeanError(
                            f"Unsupported quant_linear op {op_tok.text!r}; allowed: {sorted(ALLOWED_QUANT_OPS)}",
                            line=op_tok.line,
                            col=op_tok.col,
                        )
                    cur.expect_punct("(")
                    if op_tok.text == "neg":
                        a0 = _parse_quant_ref(len(qops))
                        qargs: tuple[int, ...] = (a0,)
                    elif op_tok.text == "shl":
                        a0 = _parse_quant_ref(len(qops))
                        cur.expect_punct(",")
                        sh_v, _ = cur.expect_nat("quant_linear shl shift", max_val=MAX_ALG_QUANT_SHIFT)
                        qargs = (a0, sh_v)
                    else:
                        a0 = _parse_quant_ref(len(qops))
                        cur.expect_punct(",")
                        a1 = _parse_quant_ref(len(qops))
                        qargs = (a0, a1)
                    cur.expect_punct(")")
                    cur.expect_punct(";")
                    qops.append(AlgQuantOp(len(qops), op_tok.text, qargs, st.line, st.col))
            cur.expect_punct("}")
            if len(qouts) != qn_out:
                missing_q = [j for j in range(qn_out) if j not in qouts]
                raise SBeanError(
                    f"quant_linear {ntok.text} missing required output assignment(s): {missing_q}",
                    line=ntok.line,
                    col=ntok.col,
                )
            qdecl = AlgQuantLinearDecl(
                ntok.text,
                qn_in,
                qn_out,
                tuple(qops),
                tuple(qouts[j] for j in range(qn_out)),
                tok.line,
                tok.col,
            )
            seen_decl_names.add(ntok.text)
            decls.append(qdecl)
            ast_nodes += 1 + len(qops) + qn_out

        elif kw == "dyn_mask_cover":
            cur.advance()
            ntok = cur.expect_ident("dyn_mask_cover name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("num_q")
            cur.expect_punct(":")
            dm_q, dq_tok = cur.expect_nat("dyn_mask_cover num_q", max_val=MAX_ALG_DYN_MASK_DIM)
            if dm_q < 1:
                raise SBeanError("dyn_mask_cover num_q must be >= 1", line=dq_tok.line, col=dq_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("num_k")
            cur.expect_punct(":")
            dm_k, dk_tok = cur.expect_nat("dyn_mask_cover num_k", max_val=MAX_ALG_DYN_MASK_DIM)
            if dm_k < 1:
                raise SBeanError("dyn_mask_cover num_k must be >= 1", line=dk_tok.line, col=dk_tok.col)
            dm_claimed: int | None = None
            if cur.peek().text == ",":
                cur.advance()
                cur.expect_kw("claimed_cost")
                cur.expect_punct(":")
                dm_claimed, _ = cur.expect_nat("dyn_mask_cover claimed_cost", max_val=MAX_ALG_DYN_MASK_COST)
            cur.expect_punct(")")
            cur.expect_punct("{")
            dm_tiles: list[AlgMaskTile] = []
            dm_res_total = 0
            while cur.peek().text != "}":
                tt = cur.peek()
                if tt.kind == "EOF":
                    raise SBeanError(f"Unterminated dyn_mask_cover {ntok.text}", line=tt.line, col=tt.col)
                kind_tok = cur.expect_ident("dyn_mask_cover tile kind")
                if kind_tok.text not in ("full", "partial"):
                    raise SBeanError(
                        f"dyn_mask_cover {ntok.text} expected 'full' or 'partial', got {kind_tok.text!r}",
                        line=kind_tok.line,
                        col=kind_tok.col,
                    )
                if len(dm_tiles) >= MAX_ALG_DYN_MASK_TILES:
                    raise SBeanError(
                        f"dyn_mask_cover {ntok.text} tile count exceeds limit {MAX_ALG_DYN_MASK_TILES}",
                        line=kind_tok.line,
                        col=kind_tok.col,
                        rejection_category="resource_limit_exceeded",
                    )
                cur.expect_punct("(")
                r0_v, _ = cur.expect_nat("dyn_mask_cover r0", max_val=dm_q - 1)
                cur.expect_punct(",")
                c0_v, _ = cur.expect_nat("dyn_mask_cover c0", max_val=dm_k - 1)
                cur.expect_punct(",")
                h_v, h_tok = cur.expect_nat("dyn_mask_cover h", max_val=dm_q)
                if h_v < 1 or r0_v + h_v > dm_q:
                    raise SBeanError(
                        f"dyn_mask_cover {ntok.text} tile row span [{r0_v}, {r0_v + h_v}) out of [0, {dm_q})",
                        line=h_tok.line,
                        col=h_tok.col,
                    )
                cur.expect_punct(",")
                w_v, w_tok = cur.expect_nat("dyn_mask_cover w", max_val=dm_k)
                if w_v < 1 or c0_v + w_v > dm_k:
                    raise SBeanError(
                        f"dyn_mask_cover {ntok.text} tile col span [{c0_v}, {c0_v + w_v}) out of [0, {dm_k})",
                        line=w_tok.line,
                        col=w_tok.col,
                    )
                cur.expect_punct(")")
                res_cells: list[tuple[int, int]] = []
                if kind_tok.text == "partial":
                    cur.expect_punct("[")
                    prev_key = -1
                    if cur.peek().text != "]":
                        while True:
                            cur.expect_punct("(")
                            rq, rq_tok = cur.expect_nat("dyn_mask_cover residual q", max_val=dm_q - 1)
                            cur.expect_punct(",")
                            rk, rk_tok = cur.expect_nat("dyn_mask_cover residual k", max_val=dm_k - 1)
                            cur.expect_punct(")")
                            if not (r0_v <= rq < r0_v + h_v and c0_v <= rk < c0_v + w_v):
                                raise SBeanError(
                                    f"dyn_mask_cover {ntok.text} residual cell ({rq}, {rk}) outside tile rect",
                                    line=rq_tok.line,
                                    col=rq_tok.col,
                                )
                            cell_key = rq * dm_k + rk
                            if cell_key <= prev_key:
                                raise SBeanError(
                                    f"dyn_mask_cover {ntok.text} residual cells must be strictly increasing row-major",
                                    line=rq_tok.line,
                                    col=rq_tok.col,
                                )
                            prev_key = cell_key
                            dm_res_total += 1
                            if dm_res_total > MAX_ALG_DYN_MASK_RESIDUAL:
                                raise SBeanError(
                                    f"dyn_mask_cover {ntok.text} total residual cells exceed limit {MAX_ALG_DYN_MASK_RESIDUAL}",
                                    line=rq_tok.line,
                                    col=rq_tok.col,
                                    rejection_category="resource_limit_exceeded",
                                )
                            res_cells.append((rq, rk))
                            if cur.peek().text == ",":
                                cur.advance()
                                continue
                            break
                    cur.expect_punct("]")
                cur.expect_punct(";")
                dm_tiles.append(
                    AlgMaskTile(
                        kind=kind_tok.text,
                        r0=r0_v,
                        c0=c0_v,
                        h=h_v,
                        w=w_v,
                        residual=tuple(res_cells),
                        line=kind_tok.line,
                        col=kind_tok.col,
                    )
                )
            cur.expect_punct("}")
            ddecl = AlgDynMaskCoverDecl(
                ntok.text,
                dm_q,
                dm_k,
                tuple(dm_tiles),
                dm_claimed,
                tok.line,
                tok.col,
            )
            seen_decl_names.add(ntok.text)
            decls.append(ddecl)
            ast_nodes += 1 + len(dm_tiles) + dm_res_total

        elif kw == "poly_dag_approx":
            cur.advance()
            ntok = cur.expect_ident("poly_dag_approx name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("outputs")
            cur.expect_punct(":")
            pd_out, po_tok = cur.expect_nat("poly_dag_approx outputs", max_val=MAX_ALG_POLY_DAG_OUTPUTS)
            if pd_out < 1:
                raise SBeanError("poly_dag_approx outputs must be >= 1", line=po_tok.line, col=po_tok.col)
            cur.expect_punct(")")
            cur.expect_punct("{")

            def _parse_pd_ref(cur_count: int) -> int:
                rt = cur.expect_ident("poly_dag_approx node ref")
                mn = _POLY_DAG_NODE_RE.match(rt.text)
                if not mn:
                    raise SBeanError(
                        f"poly_dag_approx {ntok.text} invalid node ref {rt.text!r}; expected n<k>",
                        line=rt.line,
                        col=rt.col,
                    )
                idx_v = int(mn.group(1))
                if idx_v >= cur_count:
                    raise SBeanError(
                        f"poly_dag_approx {ntok.text} references undefined/forward node {rt.text}",
                        line=rt.line,
                        col=rt.col,
                    )
                return idx_v

            pd_nodes: list[AlgPolyDagNode] = []
            pd_outs: dict[int, int] = {}
            pd_terms_total = 0
            while cur.peek().text != "}":
                st = cur.peek()
                if st.kind == "EOF":
                    raise SBeanError(f"Unterminated poly_dag_approx {ntok.text}", line=st.line, col=st.col)
                if st.kind == "IDENT" and st.text == "out":
                    cur.advance()
                    cur.expect_punct("[")
                    oj, oj_tok = cur.expect_nat("poly_dag_approx output index", max_val=pd_out - 1)
                    cur.expect_punct("]")
                    if oj in pd_outs:
                        raise SBeanError(
                            f"poly_dag_approx {ntok.text} duplicate output assignment out[{oj}]",
                            line=oj_tok.line,
                            col=oj_tok.col,
                        )
                    cur.expect_punct("=")
                    ref_v = _parse_pd_ref(len(pd_nodes))
                    cur.expect_punct(";")
                    pd_outs[oj] = ref_v
                else:
                    if pd_outs:
                        raise SBeanError(
                            f"poly_dag_approx {ntok.text} nodes cannot appear after out[...] assignments",
                            line=st.line,
                            col=st.col,
                        )
                    lhs_tok = cur.expect_ident("poly_dag_approx node name")
                    mn = _POLY_DAG_NODE_RE.match(lhs_tok.text)
                    if not mn or int(mn.group(1)) != len(pd_nodes):
                        raise SBeanError(
                            f"poly_dag_approx {ntok.text} requires strictly sequential node n{len(pd_nodes)}, got {lhs_tok.text!r}",
                            line=lhs_tok.line,
                            col=lhs_tok.col,
                        )
                    if len(pd_nodes) >= MAX_ALG_POLY_DAG_NODES:
                        raise SBeanError(
                            f"poly_dag_approx {ntok.text} node count exceeds limit {MAX_ALG_POLY_DAG_NODES}",
                            line=lhs_tok.line,
                            col=lhs_tok.col,
                            rejection_category="resource_limit_exceeded",
                        )
                    cur.expect_punct("=")
                    op_tok = cur.expect_ident("poly_dag_approx node kind")
                    cur.expect_punct("(")
                    if op_tok.text == "var":
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                        pd_nodes.append(AlgPolyDagNode(len(pd_nodes), "var", line=st.line, col=st.col))
                    elif op_tok.text == "const":
                        c_num, _ = cur.expect_sint("poly_dag_approx const num", max_abs=MAX_ALG_POLY_DAG_COEFF_ABS)
                        cur.expect_punct(",")
                        c_den, cd_tok = cur.expect_nat("poly_dag_approx const den", max_val=MAX_ALG_POLY_DAG_DENOM)
                        if c_den < 1:
                            raise SBeanError(
                                f"poly_dag_approx {ntok.text} const denominator must be >= 1",
                                line=cd_tok.line,
                                col=cd_tok.col,
                            )
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                        pd_nodes.append(AlgPolyDagNode(len(pd_nodes), "const", num=c_num, den=c_den, line=st.line, col=st.col))
                    elif op_tok.text == "mul":
                        a_ref = _parse_pd_ref(len(pd_nodes))
                        cur.expect_punct(",")
                        b_ref = _parse_pd_ref(len(pd_nodes))
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                        pd_nodes.append(AlgPolyDagNode(len(pd_nodes), "mul", a=a_ref, b=b_ref, line=st.line, col=st.col))
                    elif op_tok.text == "lincomb":
                        cur.expect_punct("[")
                        if cur.peek().text == "]":
                            bt = cur.peek()
                            raise SBeanError(
                                f"poly_dag_approx {ntok.text} lincomb term list must be non-empty",
                                line=bt.line,
                                col=bt.col,
                            )
                        lc_terms: list[tuple[int, int, int]] = []
                        prev_tidx = -1
                        while True:
                            cur.expect_punct("(")
                            t_tok = cur.peek()
                            t_idx = _parse_pd_ref(len(pd_nodes))
                            if t_idx <= prev_tidx:
                                raise SBeanError(
                                    f"poly_dag_approx {ntok.text} lincomb node indices must be strictly increasing "
                                    f"(got n{t_idx} after n{prev_tidx})",
                                    line=t_tok.line,
                                    col=t_tok.col,
                                )
                            prev_tidx = t_idx
                            cur.expect_punct(",")
                            t_num, tn_tok = cur.expect_sint(
                                "poly_dag_approx lincomb num", max_abs=MAX_ALG_POLY_DAG_COEFF_ABS
                            )
                            if t_num == 0:
                                raise SBeanError(
                                    f"poly_dag_approx {ntok.text} lincomb numerator must be nonzero",
                                    line=tn_tok.line,
                                    col=tn_tok.col,
                                )
                            cur.expect_punct(",")
                            t_den, td_tok = cur.expect_nat(
                                "poly_dag_approx lincomb den", max_val=MAX_ALG_POLY_DAG_DENOM
                            )
                            if t_den < 1:
                                raise SBeanError(
                                    f"poly_dag_approx {ntok.text} lincomb denominator must be >= 1",
                                    line=td_tok.line,
                                    col=td_tok.col,
                                )
                            cur.expect_punct(")")
                            lc_terms.append((t_idx, t_num, t_den))
                            if len(lc_terms) > MAX_ALG_POLY_DAG_TERMS:
                                raise SBeanError(
                                    f"poly_dag_approx {ntok.text} lincomb term count exceeds limit {MAX_ALG_POLY_DAG_TERMS}",
                                    line=t_tok.line,
                                    col=t_tok.col,
                                    rejection_category="resource_limit_exceeded",
                                )
                            if cur.peek().text == ",":
                                cur.advance()
                                continue
                            break
                        cur.expect_punct("]")
                        cur.expect_punct(")")
                        cur.expect_punct(";")
                        pd_terms_total += len(lc_terms)
                        pd_nodes.append(
                            AlgPolyDagNode(len(pd_nodes), "lincomb", terms=tuple(lc_terms), line=st.line, col=st.col)
                        )
                    else:
                        raise SBeanError(
                            f"Unsupported poly_dag_approx node kind {op_tok.text!r}; allowed: ['const', 'lincomb', 'mul', 'var']",
                            line=op_tok.line,
                            col=op_tok.col,
                        )
            cur.expect_punct("}")
            if not pd_nodes:
                raise SBeanError(
                    f"poly_dag_approx {ntok.text} must define at least 1 node",
                    line=ntok.line,
                    col=ntok.col,
                )
            if len(pd_outs) != pd_out:
                missing_po = [j for j in range(pd_out) if j not in pd_outs]
                raise SBeanError(
                    f"poly_dag_approx {ntok.text} missing required output assignment(s): {missing_po}",
                    line=ntok.line,
                    col=ntok.col,
                )
            pd_decl = AlgPolyDagApproxDecl(
                ntok.text,
                pd_out,
                tuple(pd_nodes),
                tuple(pd_outs[j] for j in range(pd_out)),
                tok.line,
                tok.col,
            )
            seen_decl_names.add(ntok.text)
            decls.append(pd_decl)
            ast_nodes += 1 + len(pd_nodes) + pd_terms_total + pd_out

        elif kw == "hier_schedule":
            cur.advance()
            ntok = cur.expect_ident("hier_schedule name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("reg_capacity")
            cur.expect_punct(":")
            reg_cap, rc_tok = cur.expect_nat("hier_schedule reg_capacity", max_val=MAX_ALG_HIER_REG_CAP)
            if reg_cap < 1:
                raise SBeanError("hier_schedule reg_capacity must be >= 1", line=rc_tok.line, col=rc_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("sram_capacity")
            cur.expect_punct(":")
            sram_cap, sc_tok = cur.expect_nat("hier_schedule sram_capacity", max_val=MAX_ALG_HIER_SRAM_CAP)
            if sram_cap < reg_cap:
                raise SBeanError(
                    f"hier_schedule sram_capacity ({sram_cap}) must be >= reg_capacity ({reg_cap})",
                    line=sc_tok.line,
                    col=sc_tok.col,
                )
            cur.expect_punct(",")
            cur.expect_kw("allow_recompute")
            cur.expect_punct(":")
            ar_tok = cur.expect_ident("hier_schedule allow_recompute")
            if ar_tok.text == "true":
                h_allow_rec = True
            elif ar_tok.text == "false":
                h_allow_rec = False
            else:
                raise SBeanError(
                    f"hier_schedule allow_recompute must be 'true' or 'false', got {ar_tok.text!r}",
                    line=ar_tok.line,
                    col=ar_tok.col,
                )
            cur.expect_punct(")")
            cur.expect_punct("{")
            h_instrs: list[AlgHierInstr] = []
            while cur.peek().text != "}":
                it = cur.peek()
                if it.kind == "EOF":
                    raise SBeanError(f"Unterminated hier_schedule {ntok.text}", line=it.line, col=it.col)
                op_tok = cur.expect_ident("hier_schedule instruction")
                if op_tok.text not in ALLOWED_HIER_OPS:
                    raise SBeanError(
                        f"Unsupported hier_schedule instruction {op_tok.text!r}; allowed: {sorted(ALLOWED_HIER_OPS)}",
                        line=op_tok.line,
                        col=op_tok.col,
                    )
                cur.expect_punct("(")
                item_id, _ = cur.expect_nat(f"hier_schedule {op_tok.text} id", max_val=MAX_ALG_HIER_ID)
                cur.expect_punct(")")
                cur.expect_punct(";")
                h_instrs.append(AlgHierInstr(op_tok.text, item_id, it.line, it.col))
                if len(h_instrs) > MAX_ALG_HIER_INSTRS:
                    raise SBeanError(
                        f"hier_schedule {ntok.text} instruction count exceeds limit {MAX_ALG_HIER_INSTRS}",
                        line=it.line,
                        col=it.col,
                        rejection_category="resource_limit_exceeded",
                    )
            cur.expect_punct("}")
            if not h_instrs:
                raise SBeanError(
                    f"hier_schedule {ntok.text} must contain at least 1 instruction",
                    line=ntok.line,
                    col=ntok.col,
                )
            h_decl = AlgHierScheduleDecl(
                ntok.text, reg_cap, sram_cap, h_allow_rec, tuple(h_instrs), tok.line, tok.col
            )
            seen_decl_names.add(ntok.text)
            decls.append(h_decl)
            ast_nodes += 1 + len(h_instrs)

        elif kw == "comm_comp_schedule":
            cur.advance()
            ntok = cur.expect_ident("comm_comp_schedule name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            cur.expect_kw("ranks")
            cur.expect_punct(":")
            cc_ranks, cr_tok = cur.expect_nat("comm_comp_schedule ranks", max_val=MAX_ALG_COMM_COMP_RANKS)
            if cc_ranks < 1:
                raise SBeanError("comm_comp_schedule ranks must be >= 1", line=cr_tok.line, col=cr_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("chunks")
            cur.expect_punct(":")
            cc_chunks, cc_tok = cur.expect_nat("comm_comp_schedule chunks", max_val=MAX_ALG_COMM_COMP_CHUNKS)
            if cc_chunks < 1:
                raise SBeanError("comm_comp_schedule chunks must be >= 1", line=cc_tok.line, col=cc_tok.col)
            cur.expect_punct(",")
            cur.expect_kw("tasks")
            cur.expect_punct(":")
            cc_tasks, _ = cur.expect_nat("comm_comp_schedule tasks", max_val=MAX_ALG_COMM_COMP_TASKS)
            cur.expect_punct(")")
            cur.expect_punct("{")
            cc_events: list[AlgCommCompEvent] = []
            while cur.peek().text != "}":
                et = cur.peek()
                if et.kind == "EOF":
                    raise SBeanError(f"Unterminated comm_comp_schedule {ntok.text}", line=et.line, col=et.col)
                ek_tok = cur.expect_ident("comm_comp_schedule event")
                if len(cc_events) >= MAX_ALG_COMM_COMP_EVENTS:
                    raise SBeanError(
                        f"comm_comp_schedule {ntok.text} event count exceeds limit {MAX_ALG_COMM_COMP_EVENTS}",
                        line=et.line,
                        col=et.col,
                        rejection_category="resource_limit_exceeded",
                    )
                cur.expect_punct("(")
                if ek_tok.text == "send":
                    src_r, _ = cur.expect_nat("comm_comp_schedule send src", max_val=cc_ranks - 1)
                    cur.expect_punct("->")
                    dst_r, dst_tok = cur.expect_nat("comm_comp_schedule send dst", max_val=cc_ranks - 1)
                    if src_r == dst_r:
                        raise SBeanError(
                            f"comm_comp_schedule send src and dst must differ (got {src_r})",
                            line=dst_tok.line,
                            col=dst_tok.col,
                        )
                    cur.expect_punct(",")
                    cur.expect_kw("chunk")
                    cur.expect_punct(":")
                    ch_id, _ = cur.expect_nat("comm_comp_schedule send chunk", max_val=cc_chunks - 1)
                    cur.expect_punct(",")
                    cur.expect_kw("start")
                    cur.expect_punct(":")
                    st_slot, _ = cur.expect_nat("comm_comp_schedule send start", max_val=MAX_ALG_COMM_COMP_SLOT)
                    cur.expect_punct(",")
                    cur.expect_kw("dur")
                    cur.expect_punct(":")
                    dur_v, dur_tok = cur.expect_nat("comm_comp_schedule send dur", max_val=MAX_ALG_COMM_COMP_SLOT)
                    if dur_v < 1:
                        raise SBeanError("comm_comp_schedule send dur must be >= 1", line=dur_tok.line, col=dur_tok.col)
                    cur.expect_punct(")")
                    cur.expect_punct(";")
                    cc_events.append(
                        AlgCommCompEvent(
                            kind="send", start_slot=st_slot, dur=dur_v,
                            src=src_r, dst=dst_r, chunk=ch_id, line=et.line, col=et.col,
                        )
                    )
                elif ek_tok.text == "exec":
                    if cc_tasks < 1:
                        raise SBeanError(
                            f"comm_comp_schedule {ntok.text} exec event requires tasks >= 1",
                            line=et.line,
                            col=et.col,
                        )
                    cur.expect_kw("rank")
                    cur.expect_punct(":")
                    rk_v, _ = cur.expect_nat("comm_comp_schedule exec rank", max_val=cc_ranks - 1)
                    cur.expect_punct(",")
                    cur.expect_kw("task")
                    cur.expect_punct(":")
                    tid_v, _ = cur.expect_nat("comm_comp_schedule exec task", max_val=cc_tasks - 1)
                    cur.expect_punct(",")
                    cur.expect_kw("start")
                    cur.expect_punct(":")
                    st_slot, _ = cur.expect_nat("comm_comp_schedule exec start", max_val=MAX_ALG_COMM_COMP_SLOT)
                    cur.expect_punct(",")
                    cur.expect_kw("dur")
                    cur.expect_punct(":")
                    dur_v, dur_tok = cur.expect_nat("comm_comp_schedule exec dur", max_val=MAX_ALG_COMM_COMP_SLOT)
                    if dur_v < 1:
                        raise SBeanError("comm_comp_schedule exec dur must be >= 1", line=dur_tok.line, col=dur_tok.col)
                    cur.expect_punct(")")
                    cur.expect_punct(";")
                    cc_events.append(
                        AlgCommCompEvent(
                            kind="exec", start_slot=st_slot, dur=dur_v,
                            rank=rk_v, task_id=tid_v, line=et.line, col=et.col,
                        )
                    )
                else:
                    raise SBeanError(
                        f"Unsupported comm_comp_schedule event {ek_tok.text!r}; allowed: ['exec', 'send']",
                        line=ek_tok.line,
                        col=ek_tok.col,
                    )
            cur.expect_punct("}")
            cc_decl = AlgCommCompScheduleDecl(
                ntok.text, cc_ranks, cc_chunks, cc_tasks, tuple(cc_events), tok.line, tok.col
            )
            seen_decl_names.add(ntok.text)
            decls.append(cc_decl)
            ast_nodes += 1 + len(cc_events)

        elif kw == "graph_elim":
            cur.advance()
            ntok = cur.expect_ident("graph_elim name")
            if ntok.text in seen_decl_names:
                raise SBeanError(f"Duplicate declaration name {ntok.text!r}", line=ntok.line, col=ntok.col)
            cur.expect_punct("(")
            mk = cur.expect_ident("graph_elim mode param")
            if mk.text != "mode":
                raise SBeanError(f"Expected 'mode' param in graph_elim, got {mk.text!r}", line=mk.line, col=mk.col)
            cur.expect_punct(":")
            m_tok = cur.expect_ident("graph_elim mode value")
            if m_tok.text not in ALLOWED_GRAPH_ELIM_MODES:
                raise SBeanError(
                    f"Unsupported graph_elim mode {m_tok.text!r}; allowed: {sorted(ALLOWED_GRAPH_ELIM_MODES)}",
                    line=m_tok.line,
                    col=m_tok.col,
                )
            cur.expect_punct(")")
            cur.expect_punct("{")
            ok_tok = cur.expect_ident("graph_elim order statement")
            if ok_tok.text != "order":
                raise SBeanError(f"Expected 'order' statement in graph_elim, got {ok_tok.text!r}", line=ok_tok.line, col=ok_tok.col)
            cur.expect_punct("[")
            ord_vals: list[int] = []
            seen_ord: set[int] = set()
            if cur.peek().text != "]":
                while True:
                    v, v_tok = cur.expect_nat("graph_elim vertex", max_val=MAX_ALG_GRAPH_ELIM_LEN - 1)
                    if v in seen_ord:
                        raise SBeanError(f"Duplicate vertex {v} in graph_elim order", line=v_tok.line, col=v_tok.col)
                    if len(ord_vals) >= MAX_ALG_GRAPH_ELIM_LEN:
                        raise SBeanError(f"graph_elim order exceeds limit {MAX_ALG_GRAPH_ELIM_LEN}", line=v_tok.line, col=v_tok.col)
                    seen_ord.add(v)
                    ord_vals.append(v)
                    if cur.peek().text == ",":
                        cur.advance()
                        continue
                    break
            cur.expect_punct("]")
            cur.expect_punct(";")
            cur.expect_punct("}")
            if not ord_vals:
                raise SBeanError(f"graph_elim {ntok.text} order must be non-empty", line=tok.line, col=tok.col)
            ge_decl = AlgGraphElimDecl(ntok.text, m_tok.text, tuple(ord_vals), tok.line, tok.col)
            seen_decl_names.add(ntok.text)
            decls.append(ge_decl)
            ast_nodes += 1 + len(ord_vals)

        elif kw in _nfa.NEW_FAMILY_ALG_BLOCKS:
            parsed_nf = _nfa.parse_new_family_decl(kw, cur, tok, seen_decl_names, SBeanError)
            assert parsed_nf is not None
            nf_decl, nf_nodes = parsed_nf
            seen_decl_names.add(nf_decl.name)
            decls.append(nf_decl)
            ast_nodes += nf_nodes

        else:
            raise SBeanError(
                f"Unsupported Safe Bean v2 alg construct {kw!r}",
                line=tok.line,
                col=tok.col,
            )

    cur.expect_punct("}")
    if cur.peek().kind != "EOF":
        extra = cur.peek()
        raise SBeanError(
            f"Unexpected trailing token {extra.text!r} after alg module",
            line=extra.line,
            col=extra.col,
        )
    if not decls:
        raise SBeanError(
            f"alg {mod_name_tok.text} must contain at least one declaration",
            line=alg_tok.line,
            col=alg_tok.col,
        )
    return AlgModule(
        name=mod_name_tok.text,
        decls=tuple(decls),
        ast_node_count=ast_nodes,
        max_depth=delim_depth,
        line=alg_tok.line,
        col=alg_tok.col,
    )


def parse_sbean_bound(doc_or_raw: SBeanDocument | str | bytes) -> BoundDecl:
    """Parse and statically validate a Safe Bean v2 `#@kind bound` lower-bound certificate."""
    doc = doc_or_raw if isinstance(doc_or_raw, SBeanDocument) else parse_sbean(doc_or_raw)
    if doc.header.kind != "bound":
        raise SBeanError(f"Expected #@kind bound, got {doc.header.kind!r}", line=2, col=1)
    _scan_forbidden_text(
        doc.body,
        allow_range_dotdot=False,
        allow_extern_word=False,
        start_line=doc.body_start_line,
    )
    _bracket_depth(doc.body)
    tokens = _AlgLexer(doc.body, start_line=doc.body_start_line).tokenize()
    cur = _TokenCursor(tokens)
    btok = cur.expect_kw("bound")
    ntok = cur.expect_ident("bound name")
    cur.expect_punct("{")

    strategy: str | None = None
    admissible_space: str | None = None
    lower_bound: int | None = None
    witness: str | None = None

    while cur.peek().text != "}":
        ft = cur.peek()
        if ft.kind == "EOF":
            raise SBeanError(f"Unterminated bound {ntok.text}", line=ft.line, col=ft.col)
        if ft.kind != "IDENT":
            raise SBeanError(
                f"Expected bound field ('strategy', 'admissible_space', 'lower_bound', 'witness'), got {ft.text!r}",
                line=ft.line,
                col=ft.col,
            )
        field_name = ft.text
        cur.advance()
        if field_name == "strategy":
            if strategy is not None:
                raise SBeanError("Duplicate 'strategy' field in bound", line=ft.line, col=ft.col)
            st = cur.expect_ident("bound strategy")
            if st.text not in ALLOWED_BOUND_STRATEGIES:
                raise SBeanError(
                    f"Unsupported bound strategy {st.text!r}; allowed: {sorted(ALLOWED_BOUND_STRATEGIES)}",
                    line=st.line,
                    col=st.col,
                )
            cur.expect_punct(";")
            strategy = st.text
        elif field_name == "admissible_space":
            if admissible_space is not None:
                raise SBeanError("Duplicate 'admissible_space' field in bound", line=ft.line, col=ft.col)
            val, vtok = cur.expect_string("admissible_space")
            if not val.strip():
                raise SBeanError("admissible_space must be a non-empty contract binding", line=vtok.line, col=vtok.col)
            cur.expect_punct(";")
            admissible_space = val
        elif field_name == "lower_bound":
            if lower_bound is not None:
                raise SBeanError("Duplicate 'lower_bound' field in bound", line=ft.line, col=ft.col)
            val_int, _ = cur.expect_nat("lower_bound", max_val=10**12)
            cur.expect_punct(";")
            lower_bound = val_int
        elif field_name == "witness":
            if witness is not None:
                raise SBeanError("Duplicate 'witness' field in bound", line=ft.line, col=ft.col)
            val, _ = cur.expect_string("witness")
            cur.expect_punct(";")
            witness = val
        else:
            raise SBeanError(f"Unknown field {field_name!r} in bound declaration", line=ft.line, col=ft.col)

    cur.expect_punct("}")
    if cur.peek().kind != "EOF":
        extra = cur.peek()
        raise SBeanError(f"Unexpected trailing token {extra.text!r} after bound", line=extra.line, col=extra.col)
    if strategy is None:
        raise SBeanError("bound declaration missing required 'strategy'", line=btok.line, col=btok.col)
    if admissible_space is None:
        raise SBeanError("bound declaration missing required 'admissible_space'", line=btok.line, col=btok.col)
    if lower_bound is None:
        raise SBeanError("bound declaration missing required 'lower_bound'", line=btok.line, col=btok.col)
    return BoundDecl(
        name=ntok.text,
        strategy=strategy,
        admissible_space=admissible_space,
        lower_bound=lower_bound,
        witness=witness,
        line=btok.line,
        col=btok.col,
    )


_TRUSTED_BOUND_THEOREMS: dict[tuple[str, int, str, str], dict[str, Any]] = {
    ("ML097", 1, "ML097-1", "star_egress_tail_lb"): {
        "lower_bound": 22,
        "theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_1",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.JointCommComputeOptimalCerts && python3 check_axioms.py",
    },
    ("ML097", 1, "ML097-2", "star_egress_tail_lb"): {
        "lower_bound": 32,
        "theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_2",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.JointCommComputeOptimalCerts && python3 check_axioms.py",
    },
    ("ML097", 1, "ML097-3", "star_egress_tail_lb"): {
        "lower_bound": 42,
        "theorem": "RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml097_3",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.JointCommComputeOptimalCerts && python3 check_axioms.py",
    },
    # Affine midpoint-deviation zero-mul impossibility bounds (PolyDAGAffineLowerBound).
    ("ML013", 1, "ML013-2", "affine_midpoint"): {
        "lower_bound": 1,
        "theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.opt_ml013_2",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py",
    },
    ("ML013", 1, "ML013-3", "affine_midpoint"): {
        "lower_bound": 1,
        "theorem": "RaceToZero.Families.PolyDAGAffineLowerBound.opt_ml013_3",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGAffineLowerBound && python3 check_axioms.py",
    },
    # Pipeline release + bottleneck-rank compute + tail lower bounds (JointCommPipelineLowerBound).
    ("ML098", 1, "ML098-1", "pipeline_release_tail"): {
        "lower_bound": 18,
        "theorem": "RaceToZero.Families.JointCommPipelineLowerBound.opt_ml098_1",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.JointCommPipelineLowerBound && python3 check_axioms.py",
    },
    ("ML098", 1, "ML098-2", "pipeline_release_tail"): {
        "lower_bound": 27,
        "theorem": "RaceToZero.Families.JointCommPipelineLowerBound.opt_ml098_2",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.JointCommPipelineLowerBound && python3 check_axioms.py",
    },
    ("ML098", 1, "ML098-3", "pipeline_release_tail"): {
        "lower_bound": 34,
        "theorem": "RaceToZero.Families.JointCommPipelineLowerBound.opt_ml098_3",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.JointCommPipelineLowerBound && python3 check_axioms.py",
    },
    # Weighted ingress + inter-island cut + port rounds (CommWeightedCutLowerBound).
    ("P04", 1, "P04-1", "weighted_ingress_cut"): {
        "lower_bound": 54,
        "theorem": "RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_1",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommWeightedCutLowerBound && python3 check_axioms.py",
    },
    ("P04", 1, "P04-2", "weighted_ingress_cut"): {
        "lower_bound": 66,
        "theorem": "RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_2",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommWeightedCutLowerBound && python3 check_axioms.py",
    },
    ("P04", 1, "P04-3", "weighted_ingress_cut"): {
        "lower_bound": 144,
        "theorem": "RaceToZero.Families.CommWeightedCutLowerBound.opt_p04_3",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommWeightedCutLowerBound && python3 check_axioms.py",
    },
    # Full all-reduce 2*(N-1) transfers per chunk + round-port bound (CommWeightedCutLowerBound).
    ("ML048", 1, "ML048-1", "full_allreduce_transfer"): {
        "lower_bound": 84,
        "theorem": "RaceToZero.Families.CommWeightedCutLowerBound.opt_ml048_1",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.CommWeightedCutLowerBound && python3 check_axioms.py",
    },
    # Exact-rational DynamicMaskCover LP dual certificates (DynamicMaskCoverOptimalCerts).
    ("ML025", 1, "ML025-1", "dynamic_mask_dual"): {
        "lower_bound": 191,
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_1",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
    },
    ("ML025", 1, "ML025-2", "dynamic_mask_dual"): {
        "lower_bound": 305,
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_2",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
    },
    ("ML025", 1, "ML025-3", "dynamic_mask_dual"): {
        "lower_bound": 384,
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml025_3",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
    },
    ("ML026", 1, "ML026-1", "dynamic_mask_dual"): {
        "lower_bound": 92,
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_1",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
    },
    ("ML026", 1, "ML026-2", "dynamic_mask_dual"): {
        "lower_bound": 112,
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_2",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
    },
    ("ML026", 1, "ML026-3", "dynamic_mask_dual"): {
        "lower_bound": 157,
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml026_3",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
    },
    ("ML105", 1, "ML105-1", "dynamic_mask_dual"): {
        "lower_bound": 110,
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_1",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
    },
    ("ML105", 1, "ML105-2", "dynamic_mask_dual"): {
        "lower_bound": 220,
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_2",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
    },
    ("ML105", 1, "ML105-3", "dynamic_mask_dual"): {
        "lower_bound": 336,
        "theorem": "RaceToZero.Families.DynamicMaskCoverOptimalCerts.opt_ml105_3",
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "admissible_space": "full_admissible_space",
        "replay_command": "cd checkers/lean && lake build RaceToZero.Families.DynamicMaskCoverOptimalCerts && python3 check_axioms.py",
    },
}

_TRUSTED_ZERO_COST_POLYDAG_CASES: frozenset[tuple[str, int, str]] = frozenset({
    ("ML013", 1, "ML013-1"),
    ("ML029", 1, "ML029-1"),
    ("ML029", 1, "ML029-2"),
    ("ML029", 1, "ML029-3"),
    ("ML063", 1, "ML063-1"),
    ("ML063", 1, "ML063-2"),
    ("ML063", 1, "ML063-3"),
    ("ML064", 1, "ML064-1"),
    ("ML064", 1, "ML064-2"),
    ("ML064", 1, "ML064-3"),
})


def _replay_bound_theorem_in_lean(
    theorem_name: str,
    *,
    lean_dir: Path | None = None,
    timeout_seconds: int = 60,
) -> dict[str, Any]:
    """Independently replay a pinned Lean 4.14.0 lower-bound theorem in isolation.

    Never accepts contributor-supplied Lean source, imports, or tactics: only
    imports the pinned module prefix of `theorem_name`, checks the theorem exists
    with `#check @<theorem>`, prints its axioms with `#print axioms <theorem>`,
    and verifies exit code 0 + standard axioms `{propext, Classical.choice, Quot.sound}`.
    """
    import shutil
    import subprocess
    import tempfile

    if not re.fullmatch(r"RaceToZero(?:\.[A-Za-z0-9_]+)+", theorem_name):
        return {
            "proof_replayed": False,
            "lean_version": None,
            "axioms": [],
            "error": f"Invalid pinned theorem identifier: {theorem_name!r}",
        }
    module_name = theorem_name.rsplit(".", 1)[0]
    eff_lean_dir = lean_dir or (Path(__file__).resolve().parents[1] / "lean")
    lake_bin = shutil.which("lake")
    if lake_bin is None or not eff_lean_dir.is_dir():
        return {
            "proof_replayed": False,
            "lean_version": None,
            "axioms": [],
            "error": "Pinned Lean 4.14.0 toolchain (`lake`) or checkers/lean directory unavailable.",
        }
    snippet = f"import {module_name}\n#check @{theorem_name}\n#print axioms {theorem_name}\n"
    try:
        with tempfile.TemporaryDirectory(prefix="rtz_lb_replay_") as td:
            f_path = Path(td) / "CheckBound.lean"
            f_path.write_text(snippet, encoding="utf-8")
            proc = subprocess.run(
                [lake_bin, "env", "lean", str(f_path)],
                cwd=str(eff_lean_dir),
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
                check=False,
            )
    except Exception as exc:
        return {
            "proof_replayed": False,
            "lean_version": None,
            "axioms": [],
            "error": f"Lean bound replay subprocess failed: {exc}",
        }
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        return {
            "proof_replayed": False,
            "lean_version": None,
            "axioms": [],
            "error": f"Lean bound replay exited {proc.returncode}: {combined.strip()[:400]}",
        }
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    found_axioms: list[str] = []
    if "does not depend on any axioms" in combined:
        found_axioms = []
    else:
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", combined)
        if not m:
            return {
                "proof_replayed": False,
                "lean_version": None,
                "axioms": [],
                "error": "Lean bound replay did not emit #print axioms confirmation.",
            }
        found_axioms = sorted({a.strip() for a in m.group(1).split(",") if a.strip()})
    extra = sorted(set(found_axioms) - allowed_axioms)
    if extra:
        return {
            "proof_replayed": False,
            "lean_version": "4.14.0",
            "axioms": found_axioms,
            "error": f"Disallowed axioms observed in bound replay: {extra}",
        }
    return {
        "proof_replayed": True,
        "lean_version": "4.14.0",
        "axioms": found_axioms,
        "error": None,
    }


def evaluate_bound_gate(
    doc_or_raw: SBeanDocument | str | bytes,
    *,
    replay_lean: bool = False,
    lean_dir: Path | None = None,
    timeout_seconds: int = 60,
) -> dict[str, Any]:
    """Trusted production gate for `#@kind bound` lower-bound submissions.

    Matches ONLY reviewed, pinned Lean theorems registered in the engine — never
    contributor-supplied Lean, Python, tactics, or arbitrary theorem names.
    When `replay_lean=True`, runs fresh isolated Lean 4.14.0 theorem & axiom
    replay and sets `proof_replayed=True` ONLY if the subprocess succeeds with
    standard axioms `{propext, Classical.choice, Quot.sound}`.
    Unregistered strategies/races fail closed with `disabled_pending_reviewed_verifier`.
    """
    doc = doc_or_raw if isinstance(doc_or_raw, SBeanDocument) else parse_sbean(doc_or_raw)
    decl = parse_sbean_bound(doc)
    _, canon_sha = canonicalize_sbean(doc)
    race = str(doc.header.race)
    ver = int(doc.header.spec_version)
    case_id = str(doc.header.case or "")
    strategy = str(decl.strategy)
    admissible = str(decl.admissible_space)
    claimed_lb = int(decl.lower_bound)

    import hashlib

    repo_root = Path(__file__).resolve().parents[2]
    cases_path = repo_root / "challenges" / race / f"v{ver}" / "cases.json"
    contract_sha256 = (
        hashlib.sha256(cases_path.read_bytes()).hexdigest() if cases_path.is_file() else None
    )

    trusted = _TRUSTED_BOUND_THEOREMS.get((race, ver, case_id, strategy))
    if trusted is not None:
        if admissible != trusted["admissible_space"]:
            return {
                "accepted": False,
                "status": "rejected",
                "rejection_category": "invalid_bound_scope",
                "race": race,
                "spec_version": ver,
                "case": case_id,
                "strategy": strategy,
                "admissible_space": admissible,
                "lower_bound": claimed_lb,
                "canonical_sbean_sha256": canon_sha,
                "contract_sha256": contract_sha256,
                "proof_replayed": False,
                "reason": f"Expected admissible_space={trusted['admissible_space']!r}, got {admissible!r}.",
            }
        if claimed_lb > int(trusted["lower_bound"]):
            return {
                "accepted": False,
                "status": "rejected",
                "rejection_category": "lower_bound_exceeds_proved_theorem",
                "race": race,
                "spec_version": ver,
                "case": case_id,
                "strategy": strategy,
                "admissible_space": admissible,
                "lower_bound": claimed_lb,
                "canonical_sbean_sha256": canon_sha,
                "contract_sha256": contract_sha256,
                "proof_replayed": False,
                "reason": (
                    f"Claimed lower_bound {claimed_lb} exceeds trusted proved bound "
                    f"{trusted['lower_bound']} ({trusted['theorem']})."
                ),
            }
        proof_replayed = False
        lean_version: str | None = None
        observed_axioms = list(trusted["axioms"])
        if replay_lean:
            rep = _replay_bound_theorem_in_lean(
                str(trusted["theorem"]),
                lean_dir=lean_dir,
                timeout_seconds=timeout_seconds,
            )
            if not rep["proof_replayed"]:
                return {
                    "accepted": False,
                    "status": "rejected",
                    "rejection_category": "lean_bound_replay_failed",
                    "race": race,
                    "spec_version": ver,
                    "case": case_id,
                    "strategy": strategy,
                    "admissible_space": trusted["admissible_space"],
                    "lower_bound": claimed_lb,
                    "canonical_sbean_sha256": canon_sha,
                    "contract_sha256": contract_sha256,
                    "proof_replayed": False,
                    "reason": str(rep.get("error") or "Fresh Lean replay of bound theorem failed."),
                }
            proof_replayed = True
            lean_version = rep["lean_version"]
            observed_axioms = list(rep["axioms"])
        return {
            "accepted": True,
            "status": "verified" if proof_replayed else "matched_pending_lean_replay",
            "rejection_category": None,
            "race": race,
            "spec_version": ver,
            "case": case_id,
            "strategy": strategy,
            "admissible_space": trusted["admissible_space"],
            "lower_bound": claimed_lb,
            "verified_lower_bound": claimed_lb,
            "proved_theorem_bound": int(trusted["lower_bound"]),
            "theorem": trusted["theorem"],
            "axioms": observed_axioms,
            "lean_version": lean_version,
            "proof_replayed": proof_replayed,
            "contract_sha256": contract_sha256,
            "replay_command": trusted["replay_command"],
            "canonical_sbean_sha256": canon_sha,
            "reason": (
                f"{'Freshly replayed' if proof_replayed else 'Matched'} trusted Lean 4.14.0 theorem "
                f"{trusted['theorem']} (claimed={claimed_lb} <= proved={trusted['lower_bound']})."
            ),
        }

    if (
        strategy == "nonnegative_nat_zero_cost"
        and (race, ver, case_id) in _TRUSTED_ZERO_COST_POLYDAG_CASES
        and admissible == "full_admissible_space"
        and claimed_lb == 0
    ):
        thm = "RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb"
        proof_replayed = False
        lean_version = None
        observed_axioms = ["Classical.choice", "Quot.sound", "propext"]
        if replay_lean:
            rep = _replay_bound_theorem_in_lean(thm, lean_dir=lean_dir, timeout_seconds=timeout_seconds)
            if not rep["proof_replayed"]:
                return {
                    "accepted": False,
                    "status": "rejected",
                    "rejection_category": "lean_bound_replay_failed",
                    "race": race,
                    "spec_version": ver,
                    "case": case_id,
                    "strategy": strategy,
                    "admissible_space": "full_admissible_space",
                    "lower_bound": 0,
                    "canonical_sbean_sha256": canon_sha,
                    "contract_sha256": contract_sha256,
                    "proof_replayed": False,
                    "reason": str(rep.get("error") or "Fresh Lean replay failed."),
                }
            proof_replayed = True
            lean_version = rep["lean_version"]
            observed_axioms = list(rep["axioms"])
        return {
            "accepted": True,
            "status": "verified" if proof_replayed else "matched_pending_lean_replay",
            "rejection_category": None,
            "race": race,
            "spec_version": ver,
            "case": case_id,
            "strategy": strategy,
            "admissible_space": "full_admissible_space",
            "lower_bound": 0,
            "verified_lower_bound": 0,
            "proved_theorem_bound": 0,
            "theorem": f"{thm}+Nat.zero_le",
            "axioms": observed_axioms,
            "lean_version": lean_version,
            "proof_replayed": proof_replayed,
            "contract_sha256": contract_sha256,
            "replay_command": "cd checkers/lean && lake build RaceToZero.Families.PolyDAGApprox && python3 check_axioms.py",
            "canonical_sbean_sha256": canon_sha,
            "reason": "Verified zero-cost lower bound (dagMulCost : Nat, Nat.zero_le) over full admissible space.",
        }

    return {
        "accepted": False,
        "status": "disabled_pending_reviewed_verifier",
        "rejection_category": "lower_bound_verifier_disabled",
        "race": race,
        "spec_version": ver,
        "case": case_id,
        "strategy": strategy,
        "admissible_space": admissible,
        "lower_bound": claimed_lb,
        "canonical_sbean_sha256": canon_sha,
        "contract_sha256": contract_sha256,
        "proof_replayed": False,
        "reason": (
            f"Lower-bound verifier for race {race!r} strategy {strategy!r} "
            "is disabled pending an independently reviewed formal verifier "
            "(disabled_pending_reviewed_verifier)."
        ),
    }


def _format_cmp_lines(wires: Sequence[tuple[int, int]], indent: str) -> list[str]:
    lines: list[str] = []
    chunk = 8
    for i in range(0, len(wires), chunk):
        parts = [f"cmp({a}, {b});" for a, b in wires[i : i + chunk]]
        lines.append(indent + " ".join(parts))
    return lines


def _format_alg_module(mod: AlgModule) -> str:
    lines: list[str] = [f"alg {mod.name} {{"]
    for d in mod.decls:
        if isinstance(d, AlgPermDecl):
            vals_s = ", ".join(str(v) for v in d.values)
            lines.append(f"  perm {d.name}[{d.length}] = [{vals_s}];")
        elif isinstance(d, AlgScheduleDecl):
            lines.append(f"  schedule {d.name}(rows: {d.rows}) {{")
            lines.append(f"    visit {d.visit_perm};")
            lines.append(f"    restore {d.restore_mode};")
            lines.append("  }")
        elif isinstance(d, AlgNetworkDecl):
            lines.append(f"  network {d.name}(width: {d.width}, top_k: {d.top_k}) {{")
            lines.extend(_format_cmp_lines(d.wires, "    "))
            lines.append("  }")
        elif isinstance(d, AlgDagDecl):
            lines.append(f"  dag {d.name}(inputs: {d.inputs}, outputs: {d.outputs}) {{")
            for nd in d.nodes:
                arg_s = ", ".join(
                    f"in[{a.value}]" if a.kind == "in" else str(a.value) for a in nd.args
                )
                if nd.op == "scale":
                    lines.append(f"    node {nd.name} = scale({nd.coeff}, {arg_s});")
                else:
                    lines.append(f"    node {nd.name} = {nd.op}({arg_s});")
            out_s = ", ".join(
                f"in[{a.value}]" if a.kind == "in" else str(a.value) for a in d.out_refs
            )
            lines.append(f"    out [{out_s}];")
            lines.append("  }")
        elif isinstance(d, AlgTilesDecl):
            lines.append(f"  tiles {d.name}(rows: {d.rows}, cols: {d.cols}) {{")
            for i in range(0, len(d.tiles), 4):
                parts = [
                    f"tile({t.row_start}, {t.row_end}, {t.col_start}, {t.col_end});"
                    for t in d.tiles[i : i + 4]
                ]
                lines.append("    " + " ".join(parts))
            lines.append("  }")
        elif isinstance(d, AlgGroupsDecl):
            lines.append(f"  groups {d.name}(num_groups: {d.num_groups}) {{")
            for g in d.groups:
                lines.append(
                    f"    group({g.group_id}, actual: {g.actual_rows}, tile_height: {g.tile_height}, tile_count: {g.tile_count});"
                )
            lines.append("  }")
        elif isinstance(d, AlgCodecDecl):
            if d.mode == "bitpack":
                lines.append(
                    f"  codec {d.name}(mode: bitpack, length: {d.length}, bit_width: {d.bit_width}) {{"
                )
                lines.append("    words [" + ", ".join(str(w) for w in d.words) + "];")
                lines.append("  }")
            elif d.mode == "delta":
                lines.append(f"  codec {d.name}(mode: delta, length: {d.length}) {{")
                lines.append(f"    first {d.first};")
                lines.append("    deltas [" + ", ".join(str(dv) for dv in d.deltas) + "];")
                lines.append("  }")
            else:
                lines.append(f"  codec {d.name}(mode: rle, length: {d.length}) {{")
                for i in range(0, len(d.runs), 8):
                    parts = [f"run({rv}, {rc});" for rv, rc in d.runs[i : i + 8]]
                    lines.append("    " + " ".join(parts))
                lines.append("  }")
        elif isinstance(d, AlgWitnessDecl):
            lines.append(f"  witness {d.name}(kind: {d.kind}) {{")
            for fname, fval in d.fields:
                lines.append(f"    {fname} = {_format_witness_field(fname, fval)};")
            lines.append("  }")
        elif isinstance(d, AlgBitDagDecl):
            def _fmt_bt_ref(reg: int, _n_in: int = d.inputs) -> str:
                return f"x{reg}" if reg < _n_in else f"t{reg - _n_in}"
            lines.append(
                f"  bitdag {d.name}(inputs: {d.inputs}, outputs: {d.outputs}, cost_mode: {d.cost_mode}) {{"
            )
            for op in d.ops:
                if op.op == "const":
                    lines.append(f"    t{op.index} = const({op.args[0]});")
                else:
                    args_s = ", ".join(_fmt_bt_ref(a) for a in op.args)
                    lines.append(f"    t{op.index} = {op.op}({args_s});")
            for j, reg in enumerate(d.out_refs):
                lines.append(f"    out[{j}] = {_fmt_bt_ref(reg)};")
            lines.append("  }")
        elif isinstance(d, AlgTropDagDecl):
            def _fmt_tr_ref(reg: int, _n_in: int = d.inputs) -> str:
                return f"x{reg}" if reg < _n_in else f"t{reg - _n_in}"
            lines.append(
                f"  tropdag {d.name}(inputs: {d.inputs}, outputs: {d.outputs}, semiring: {d.semiring}) {{"
            )
            for op in d.ops:
                if op.op == "add":
                    lines.append(f"    t{op.index} = add({_fmt_tr_ref(op.args[0])}, {op.args[1]});")
                else:
                    lines.append(
                        f"    t{op.index} = {op.op}({_fmt_tr_ref(op.args[0])}, {_fmt_tr_ref(op.args[1])});"
                    )
            for j, reg in enumerate(d.out_refs):
                lines.append(f"    out[{j}] = {_fmt_tr_ref(reg)};")
            lines.append("  }")
        elif isinstance(d, AlgMemSchedDecl):
            ar_s = "true" if d.allow_recompute else "false"
            lines.append(
                f"  memsched {d.name}(capacity: {d.capacity}, allow_recompute: {ar_s}) {{"
            )
            for instr in d.instrs:
                lines.append(f"    {instr.op}({instr.item_id});")
            lines.append("  }")
        elif isinstance(d, AlgFusionRematDAGDecl):
            ar_s = "true" if d.allow_recompute else "false"
            lines.append(
                f"  fusion_remat_dag {d.name}(capacity: {d.capacity}, allow_recompute: {ar_s}) {{"
            )
            for instr in d.instrs:
                lines.append(f"    {instr.op}({instr.item_id});")
            lines.append("  }")
        elif isinstance(d, AlgCommSchedDecl):
            lines.append(f"  commsched {d.name}(ranks: {d.ranks}, chunks: {d.chunks}) {{")
            for rnd in d.rounds:
                lines.append("    round {")
                for op in rnd.ops:
                    lines.append(f"      {op.kind} {op.src} -> {op.dst} chunk {op.chunk};")
                lines.append("    }")
            lines.append("  }")
        elif isinstance(d, AlgBilinTensorDecl):
            lines.append(
                f"  bilin_tensor {d.name}(n_a: {d.n_a}, n_b: {d.n_b}, n_c: {d.n_c}, denom: {d.denom}) {{"
            )
            for t in d.terms:
                us = "[" + ", ".join(f"({i}, {c})" for i, c in t.u) + "]"
                vs = "[" + ", ".join(f"({i}, {c})" for i, c in t.v) + "]"
                ws = "[" + ", ".join(f"({i}, {c})" for i, c in t.w) + "]"
                lines.append(f"    term({us}, {vs}, {ws});")
            lines.append("  }")
        elif isinstance(d, AlgPolyApproxDecl):
            lines.append(f"  poly_approx {d.name}(scale: {d.scale}) {{")
            for st in d.steps:
                cs = ", ".join(str(c) for c in st.coeffs)
                lines.append(f"    step({cs});")
            lines.append("  }")
        elif isinstance(d, AlgQuantLinearDecl):
            lines.append(f"  quant_linear {d.name}(inputs: {d.inputs}, outputs: {d.outputs}) {{")
            def _fmt_q_ref(reg: int, n_i: int = d.inputs) -> str:
                return f"x{reg}" if reg < n_i else f"t{reg - n_i}"
            for op in d.ops:
                if op.op == "neg":
                    lines.append(f"    t{op.index} = neg({_fmt_q_ref(op.args[0])});")
                elif op.op == "shl":
                    lines.append(f"    t{op.index} = shl({_fmt_q_ref(op.args[0])}, {op.args[1]});")
                else:
                    lines.append(
                        f"    t{op.index} = {op.op}({_fmt_q_ref(op.args[0])}, {_fmt_q_ref(op.args[1])});"
                    )
            for j, reg in enumerate(d.out_refs):
                lines.append(f"    out[{j}] = {_fmt_q_ref(reg)};")
            lines.append("  }")
        elif isinstance(d, AlgDynMaskCoverDecl):
            cc_suffix = f", claimed_cost: {d.claimed_cost}" if d.claimed_cost is not None else ""
            lines.append(f"  dyn_mask_cover {d.name}(num_q: {d.num_q}, num_k: {d.num_k}{cc_suffix}) {{")
            for t in d.tiles:
                if t.kind == "full":
                    lines.append(f"    full({t.r0}, {t.c0}, {t.h}, {t.w});")
                else:
                    rc_s = ", ".join(f"({q}, {k})" for q, k in t.residual)
                    lines.append(f"    partial({t.r0}, {t.c0}, {t.h}, {t.w}) [{rc_s}];")
            lines.append("  }")
        elif isinstance(d, AlgPolyDagApproxDecl):
            lines.append(f"  poly_dag_approx {d.name}(outputs: {d.outputs}) {{")
            for nd in d.nodes:
                if nd.kind == "var":
                    lines.append(f"    n{nd.index} = var();")
                elif nd.kind == "const":
                    lines.append(f"    n{nd.index} = const({nd.num}, {nd.den});")
                elif nd.kind == "mul":
                    lines.append(f"    n{nd.index} = mul(n{nd.a}, n{nd.b});")
                elif nd.kind == "lincomb":
                    ts = ", ".join(f"(n{idx}, {num}, {den})" for idx, num, den in nd.terms)
                    lines.append(f"    n{nd.index} = lincomb([{ts}]);")
            for j, ref in enumerate(d.out_refs):
                lines.append(f"    out[{j}] = n{ref};")
            lines.append("  }")
        elif isinstance(d, AlgHierScheduleDecl):
            ar_s = "true" if d.allow_recompute else "false"
            lines.append(
                f"  hier_schedule {d.name}(reg_capacity: {d.reg_capacity}, "
                f"sram_capacity: {d.sram_capacity}, allow_recompute: {ar_s}) {{"
            )
            for instr in d.instrs:
                lines.append(f"    {instr.op}({instr.item_id});")
            lines.append("  }")
        elif isinstance(d, AlgCommCompScheduleDecl):
            lines.append(
                f"  comm_comp_schedule {d.name}(ranks: {d.ranks}, chunks: {d.chunks}, tasks: {d.tasks}) {{"
            )
            for ev in d.events:
                if ev.kind == "send":
                    lines.append(
                        f"    send({ev.src} -> {ev.dst}, chunk: {ev.chunk}, start: {ev.start_slot}, dur: {ev.dur});"
                    )
                else:
                    lines.append(
                        f"    exec(rank: {ev.rank}, task: {ev.task_id}, start: {ev.start_slot}, dur: {ev.dur});"
                    )
            lines.append("  }")
        elif isinstance(d, AlgGraphElimDecl):
            ord_s = ", ".join(str(v) for v in d.order)
            lines.append(f"  graph_elim {d.name}(mode: {d.mode}) {{")
            lines.append(f"    order [{ord_s}];")
            lines.append("  }")
        elif (nf_lines := _nfa.format_new_family_decl(d)) is not None:
            lines.extend(nf_lines)
        elif isinstance(d, AlgCertDecl):
            lines.append(f"  cert {d.name} {{")
            for cn in d.nodes:
                if isinstance(cn, AlgCertLeaf):
                    lines.append(f"    leaf {cn.name}(width: {cn.width}, top_k: {cn.top_k}) {{")
                    lines.extend(_format_cmp_lines(cn.wires, "      "))
                    lines.append("    };")
                elif isinstance(cn, AlgCertExtractMax):
                    lines.append(f"    extract_max {cn.name}(width: {cn.width}, top_k: {cn.top_k});")
                elif isinstance(cn, AlgCertMerge):
                    lines.append(
                        f"    merge {cn.name}(left: {cn.left}, right: {cn.right}, top_k: {cn.top_k}) {{"
                    )
                    lines.extend(_format_cmp_lines(cn.merge_wires, "      "))
                    lines.append("    };")
                elif isinstance(cn, AlgCertPartitionMerge):
                    lw_s = ", ".join(str(x) for x in cn.left_wires)
                    rw_s = ", ".join(str(x) for x in cn.right_wires)
                    lines.append(
                        f"    partition_merge {cn.name}(left: {cn.left}, right: {cn.right}, "
                        f"left_wires: [{lw_s}], right_wires: [{rw_s}], top_k: {cn.top_k}) {{"
                    )
                    lines.extend(_format_cmp_lines(cn.merge_wires, "      "))
                    lines.append("    };")
            lines.append(f"    root {d.root};")
            lines.append("  }")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _format_bound_decl(decl: BoundDecl) -> str:
    esc_space = decl.admissible_space.replace("\\", "\\\\").replace('"', '\\"')
    lines = [
        f"bound {decl.name} {{",
        f"  strategy {decl.strategy};",
        f'  admissible_space "{esc_space}";',
        f"  lower_bound {decl.lower_bound};",
    ]
    if decl.witness is not None:
        esc_w = decl.witness.replace("\\", "\\\\").replace('"', '\\"')
        lines.append(f'  witness "{esc_w}";')
    lines.append("}")
    return "\n".join(lines) + "\n"


def canonicalize_sbean(raw_or_doc: str | bytes | SBeanDocument) -> tuple[str, str]:
    """Return `(canonical_text, canonical_sbean_sha256)` independent of comments/formatting for v2."""
    doc = raw_or_doc if isinstance(raw_or_doc, SBeanDocument) else parse_sbean(raw_or_doc)
    if doc.header.kind == "alg":
        mod = parse_sbean_alg(doc)
        canonical_text = _format_header(doc.header) + _format_alg_module(mod)
        return canonical_text, sha256_hex(canonical_text.encode("utf-8"))
    if doc.header.kind == "bound":
        decl = parse_sbean_bound(doc)
        canonical_text = _format_header(doc.header) + _format_bound_decl(decl)
        return canonical_text, sha256_hex(canonical_text.encode("utf-8"))
    if doc.header.kind == "opt":
        opt_name, opt_spec = parse_sbean_opt(doc)
        canonical_text = _format_header(doc.header) + format_sbean_opt_body(opt_name, opt_spec)
        return canonical_text, sha256_hex(canonical_text.encode("utf-8"))
    canonical_text = _format_header(doc.header) + doc.body
    if not canonical_text.endswith("\n"):
        canonical_text += "\n"
    return canonical_text, sha256_hex(canonical_text.encode("utf-8"))


_N03_V2_CASE_ROWS: dict[str, int] = {"N03-1": 16, "N03-2": 32, "N03-3": 64}
_O02_V1_CASE_SPECS: dict[str, tuple[int, int, int]] = {
    "O02-1": (16, 3, 256),
    "O02-2": (32, 5, 1024),
    "O02-3": (64, 8, 4096),
}


def _extract_max_wires(width: int, k: int) -> list[tuple[int, int]]:
    wires: list[tuple[int, int]] = []
    for pos in range(min(k, width)):
        for d in range(max(0, width - pos - 1)):
            wires.append((pos, pos + 1 + d))
    return wires


def _merge_sorted_unique(a: Sequence[int], b: Sequence[int]) -> list[int]:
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


def _flatten_alg_cert(cert: AlgCertDecl) -> tuple[int, int, list[tuple[int, int]], list[dict[str, Any]]]:
    """Flatten `AlgCertDecl` from `cert.root` and emit topological `cert_nodes` IR."""
    node_map: dict[str, AlgCertNode] = {n.name: n for n in cert.nodes}
    reachable: set[str] = set()

    def _mark(nid: str) -> None:
        if nid in reachable:
            return
        reachable.add(nid)
        nd = node_map[nid]
        if isinstance(nd, (AlgCertMerge, AlgCertPartitionMerge)):
            _mark(nd.left)
            _mark(nd.right)

    _mark(cert.root)

    # Preserve declaration order for reachable nodes, ensuring root is last.
    ordered = [n for n in cert.nodes if n.name in reachable and n.name != cert.root]
    ordered.append(node_map[cert.root])

    idx_by_name: dict[str, int] = {}
    widths: dict[str, int] = {}
    out_ks: dict[str, int] = {}
    flats: dict[str, list[tuple[int, int]]] = {}
    cert_nodes_ir: list[dict[str, Any]] = []

    for idx, nd in enumerate(ordered):
        idx_by_name[nd.name] = idx
        if isinstance(nd, AlgCertLeaf):
            widths[nd.name] = nd.width
            out_ks[nd.name] = min(nd.top_k, nd.width)
            flats[nd.name] = list(nd.wires)
            cert_nodes_ir.append(
                {
                    "kind": "leaf",
                    "width": nd.width,
                    "k": nd.top_k,
                    "wires": [[a, b] for a, b in nd.wires],
                }
            )
        elif isinstance(nd, AlgCertExtractMax):
            widths[nd.name] = nd.width
            out_ks[nd.name] = min(nd.top_k, nd.width)
            flats[nd.name] = _extract_max_wires(nd.width, nd.top_k)
            cert_nodes_ir.append(
                {
                    "kind": "extract_max",
                    "width": nd.width,
                    "k": nd.top_k,
                }
            )
        elif isinstance(nd, AlgCertMerge):
            n1, n2 = widths[nd.left], widths[nd.right]
            k1, k2 = out_ks[nd.left], out_ks[nd.right]
            left_map = list(range(n1))
            right_map = list(range(n1, n1 + n2))
            surv_map = list(range(k1)) + list(range(n1, n1 + k2))
            flat = (
                [(left_map[a], left_map[b]) for a, b in flats[nd.left]]
                + [(right_map[a], right_map[b]) for a, b in flats[nd.right]]
                + [(surv_map[a], surv_map[b]) for a, b in nd.merge_wires]
            )
            widths[nd.name] = n1 + n2
            out_ks[nd.name] = min(nd.top_k, n1 + n2)
            flats[nd.name] = flat
            cert_nodes_ir.append(
                {
                    "kind": "split_merge",
                    "left": idx_by_name[nd.left],
                    "right": idx_by_name[nd.right],
                    "k": nd.top_k,
                    "merge_wires": [[a, b] for a, b in nd.merge_wires],
                }
            )
        elif isinstance(nd, AlgCertPartitionMerge):
            n1, n2 = widths[nd.left], widths[nd.right]
            k1, k2 = out_ks[nd.left], out_ks[nd.right]
            l_map = list(nd.left_wires)
            r_map = list(nd.right_wires)
            surv_map = _merge_sorted_unique(l_map[:k1], r_map[:k2])
            flat = (
                [(l_map[a], l_map[b]) for a, b in flats[nd.left]]
                + [(r_map[a], r_map[b]) for a, b in flats[nd.right]]
                + [(surv_map[a], surv_map[b]) for a, b in nd.merge_wires]
            )
            widths[nd.name] = n1 + n2
            out_ks[nd.name] = min(nd.top_k, n1 + n2)
            flats[nd.name] = flat
            cert_nodes_ir.append(
                {
                    "kind": "partition_merge",
                    "left": idx_by_name[nd.left],
                    "right": idx_by_name[nd.right],
                    "left_wires": list(nd.left_wires),
                    "right_wires": list(nd.right_wires),
                    "k": nd.top_k,
                    "merge_wires": [[a, b] for a, b in nd.merge_wires],
                }
            )

    return widths[cert.root], out_ks[cert.root], flats[cert.root], cert_nodes_ir


def _quick_check_o02_network_counterexample(
    width: int, top_k: int, wires: Sequence[tuple[int, int]]
) -> tuple[str, list[int] | None] | None:
    """Fast deterministic counterexample probe for uncertified O02 networks.

    Returns `(error_msg, counterexample_bool_vector)` if the network is provably
    mathematically incorrect, or None if no quick counterexample was found.
    """
    # 1. Duplicate-key original-index tie-breaking check (all equal keys)
    arr = [(7, i) for i in range(width)]
    for i, j in wires:
        ki, oi = arr[i]
        kj, oj = arr[j]
        if (kj > ki) or (kj == ki and oj < oi):
            arr[i], arr[j] = arr[j], arr[i]
    if arr[:top_k] != [(7, i) for i in range(top_k)]:
        return "Network fails duplicate-key original-index tie-breaking.", None

    def _run_bool(bs: list[int]) -> list[int]:
        cur = list(bs)
        for i, j in wires:
            if cur[i] == 0 and cur[j] == 1:
                cur[i], cur[j] = 1, 0
        return cur

    # 2. Single-one tests (every single 1 must reach index 0)
    for idx in range(width):
        bs = [1 if p == idx else 0 for p in range(width)]
        if _run_bool(bs)[:top_k] != [1] + [0] * (top_k - 1):
            return f"Network fails 0-1 check for single-one vector at position {idx}.", bs

    # 3. Reverse-sorted threshold tests (0^(width-c) 1^c for c=1..top_k)
    for c in range(1, top_k + 1):
        bs = [0] * (width - c) + [1] * c
        if _run_bool(bs)[:top_k] != [1] * c + [0] * (top_k - c):
            return f"Network fails 0-1 reverse-threshold check for c={c} ones.", bs
    return None


def _canonical_o02_network_sha256(case_id: str, wires: Sequence[tuple[int, int]]) -> str:
    payload = json.dumps(
        {"case_id": case_id, "wires": [[a, b] for a, b in wires]},
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
    )
    return sha256_hex(payload.encode("utf-8"))


_O02_HAMMING_DIRECT_CASES: frozenset[str] = frozenset({"O02-1"})


def _witness_value_to_ir(field_name: str, val: Any) -> Any:
    if isinstance(val, bool) or isinstance(val, (str, int)) or val is None:
        return val
    if isinstance(val, tuple):
        if field_name == "script":
            return [[item[0], item[1]] if isinstance(item, tuple) else item for item in val]
        return [_witness_value_to_ir(field_name, item) for item in val]
    return val


def lower_alg_decl_to_ir(decl: AlgDecl) -> dict[str, Any]:
    """Lower a single typed `#@kind alg` declaration into deterministic Lean-aligned IR."""
    if isinstance(decl, AlgPermDecl):
        return {
            "decl": "perm",
            "name": decl.name,
            "length": decl.length,
            "values": list(decl.values),
        }
    if isinstance(decl, AlgScheduleDecl):
        return {
            "decl": "schedule",
            "name": decl.name,
            "rows": decl.rows,
            "visit": decl.visit_perm,
            "restore": decl.restore_mode,
        }
    if isinstance(decl, AlgNetworkDecl):
        return {
            "decl": "network",
            "name": decl.name,
            "width": decl.width,
            "top_k": decl.top_k,
            "wires": [[a, b] for a, b in decl.wires],
        }
    if isinstance(decl, AlgDagDecl):
        reg_by_name: dict[str, int] = {}
        ops_ir: list[list[Any]] = []

        def _ref_reg(ref: AlgDagRef) -> int:
            if ref.kind == "in":
                return int(ref.value)
            return reg_by_name[str(ref.value)]

        for nd in decl.nodes:
            if nd.op == "scale":
                ops_ir.append(["scale", nd.coeff, _ref_reg(nd.args[0])])
            else:
                ops_ir.append([nd.op, *(_ref_reg(a) for a in nd.args)])
            reg_by_name[nd.name] = decl.inputs + len(ops_ir) - 1
        return {
            "decl": "dag",
            "name": decl.name,
            "inputs": decl.inputs,
            "outputs": decl.outputs,
            "ops": ops_ir,
            "out": [_ref_reg(r) for r in decl.out_refs],
        }
    if isinstance(decl, AlgCertDecl):
        cw, ck, _, cert_nodes_ir = _flatten_alg_cert(decl)
        return {
            "decl": "cert",
            "name": decl.name,
            "width": cw,
            "out_k": ck,
            "cert_nodes": cert_nodes_ir,
        }
    if isinstance(decl, AlgTilesDecl):
        return {
            "decl": "tiles",
            "name": decl.name,
            "rows": decl.rows,
            "cols": decl.cols,
            "tiles": [[t.row_start, t.row_end, t.col_start, t.col_end] for t in decl.tiles],
        }
    if isinstance(decl, AlgGroupsDecl):
        return {
            "decl": "groups",
            "name": decl.name,
            "num_groups": decl.num_groups,
            "groups": [
                {
                    "group_id": g.group_id,
                    "actual_rows": g.actual_rows,
                    "tile_height": g.tile_height,
                    "tile_count": g.tile_count,
                }
                for g in decl.groups
            ],
        }
    if isinstance(decl, AlgCodecDecl):
        if decl.mode == "bitpack":
            return {
                "decl": "codec",
                "name": decl.name,
                "mode": "bitpack",
                "length": decl.length,
                "bit_width": decl.bit_width,
                "words": list(decl.words),
            }
        if decl.mode == "delta":
            return {
                "decl": "codec",
                "name": decl.name,
                "mode": "delta",
                "length": decl.length,
                "first": decl.first,
                "deltas": list(decl.deltas),
            }
        return {
            "decl": "codec",
            "name": decl.name,
            "mode": "rle",
            "length": decl.length,
            "runs": [[rv, rc] for rv, rc in decl.runs],
        }
    if isinstance(decl, AlgBitDagDecl):
        return {
            "decl": "bitdag",
            "name": decl.name,
            "inputs": decl.inputs,
            "outputs": decl.outputs,
            "cost_mode": decl.cost_mode,
            "ops": [[op.op, *op.args] for op in decl.ops],
            "out": list(decl.out_refs),
        }
    if isinstance(decl, AlgTropDagDecl):
        return {
            "decl": "tropdag",
            "name": decl.name,
            "inputs": decl.inputs,
            "outputs": decl.outputs,
            "semiring": decl.semiring,
            "ops": [[op.op, *op.args] for op in decl.ops],
            "out": list(decl.out_refs),
        }
    if isinstance(decl, AlgMemSchedDecl):
        return {
            "decl": "memsched",
            "name": decl.name,
            "capacity": decl.capacity,
            "allow_recompute": decl.allow_recompute,
            "instrs": [[instr.op, instr.item_id] for instr in decl.instrs],
        }
    if isinstance(decl, AlgFusionRematDAGDecl):
        return {
            "decl": "fusion_remat_dag",
            "name": decl.name,
            "capacity": decl.capacity,
            "allow_recompute": decl.allow_recompute,
            "instrs": [[instr.op, instr.item_id] for instr in decl.instrs],
        }
    if isinstance(decl, AlgCommSchedDecl):
        return {
            "decl": "commsched",
            "name": decl.name,
            "ranks": decl.ranks,
            "chunks": decl.chunks,
            "rounds": [
                [[op.kind, op.src, op.dst, op.chunk] for op in rnd.ops]
                for rnd in decl.rounds
            ],
        }
    if isinstance(decl, AlgBilinTensorDecl):
        return {
            "decl": "bilin_tensor",
            "name": decl.name,
            "n_a": decl.n_a,
            "n_b": decl.n_b,
            "n_c": decl.n_c,
            "denom": decl.denom,
            "terms": [
                {
                    "u": [[i, c] for i, c in t.u],
                    "v": [[i, c] for i, c in t.v],
                    "w": [[i, c] for i, c in t.w],
                }
                for t in decl.terms
            ],
        }
    if isinstance(decl, AlgPolyApproxDecl):
        return {
            "decl": "poly_approx",
            "name": decl.name,
            "scale": decl.scale,
            "steps": [list(st.coeffs) for st in decl.steps],
        }
    if isinstance(decl, AlgQuantLinearDecl):
        return {
            "decl": "quant_linear",
            "name": decl.name,
            "inputs": decl.inputs,
            "outputs": decl.outputs,
            "ops": [[op.op, *op.args] for op in decl.ops],
            "out": list(decl.out_refs),
        }
    if isinstance(decl, AlgDynMaskCoverDecl):
        ir_obj: dict[str, Any] = {
            "decl": "dyn_mask_cover",
            "name": decl.name,
            "num_q": decl.num_q,
            "num_k": decl.num_k,
            "tiles": [
                {
                    "kind": t.kind,
                    "r0": t.r0,
                    "c0": t.c0,
                    "h": t.h,
                    "w": t.w,
                    "residual": [[q, k] for q, k in t.residual],
                }
                for t in decl.tiles
            ],
        }
        if decl.claimed_cost is not None:
            ir_obj["claimed_cost"] = decl.claimed_cost
        return ir_obj
    if isinstance(decl, AlgPolyDagApproxDecl):
        ir_nodes: list[dict[str, Any]] = []
        for nd in decl.nodes:
            if nd.kind == "var":
                ir_nodes.append({"kind": "var"})
            elif nd.kind == "const":
                ir_nodes.append({"kind": "const", "num": nd.num, "den": nd.den})
            elif nd.kind == "mul":
                ir_nodes.append({"kind": "mul", "a": nd.a, "b": nd.b})
            else:
                ir_nodes.append({
                    "kind": "lincomb",
                    "terms": [[idx, num, den] for idx, num, den in nd.terms],
                })
        return {
            "decl": "poly_dag_approx",
            "name": decl.name,
            "outputs": list(decl.out_refs),
            "nodes": ir_nodes,
        }
    if isinstance(decl, AlgHierScheduleDecl):
        return {
            "decl": "hier_schedule",
            "name": decl.name,
            "reg_capacity": decl.reg_capacity,
            "sram_capacity": decl.sram_capacity,
            "allow_recompute": decl.allow_recompute,
            "instrs": [[instr.op, instr.item_id] for instr in decl.instrs],
        }
    if isinstance(decl, AlgCommCompScheduleDecl):
        ir_events: list[dict[str, Any]] = []
        for ev in decl.events:
            if ev.kind == "send":
                ir_events.append({
                    "kind": "send",
                    "src": ev.src,
                    "dst": ev.dst,
                    "chunk": ev.chunk,
                    "start_slot": ev.start_slot,
                    "dur": ev.dur,
                })
            else:
                ir_events.append({
                    "kind": "exec",
                    "rank": ev.rank,
                    "task_id": ev.task_id,
                    "start_slot": ev.start_slot,
                    "dur": ev.dur,
                })
        return {
            "decl": "comm_comp_schedule",
            "name": decl.name,
            "ranks": decl.ranks,
            "chunks": decl.chunks,
            "tasks": decl.tasks,
            "events": ir_events,
        }
    if isinstance(decl, AlgGraphElimDecl):
        return {
            "decl": "graph_elim",
            "name": decl.name,
            "mode": decl.mode,
            "order": list(decl.order),
        }
    nf_ir = _nfa.lower_new_family_decl_to_ir(decl)
    if nf_ir is not None:
        return nf_ir
    return {
        "decl": "witness",
        "name": decl.name,
        "kind": decl.kind,
        "fields": {fk: _witness_value_to_ir(fk, fv) for fk, fv in decl.fields},
    }


def lower_alg_module_to_ir(
    raw_or_doc_or_mod: str | bytes | SBeanDocument | AlgModule,
) -> dict[str, Any]:
    """Lower a validated `#@kind alg` module into deterministic canonical IR dicts."""
    if isinstance(raw_or_doc_or_mod, AlgModule):
        mod = raw_or_doc_or_mod
    else:
        mod = parse_sbean_alg(raw_or_doc_or_mod)
    return {
        "module": mod.name,
        "decls": [lower_alg_decl_to_ir(d) for d in mod.decls],
    }


def _load_open_race_entry(
    race_id: str, *, open_races_path: Path | None = None
) -> dict[str, Any] | None:
    target = _OPEN_RACES_PATH if open_races_path is None else Path(open_races_path)
    if not target.is_file():
        return None
    try:
        doc = json.loads(target.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None
    if not isinstance(doc, Mapping) or doc.get("schema_version") != "rtz-open-races-v1":
        return None
    for entry in doc.get("races", ()):
        if isinstance(entry, Mapping) and entry.get("race_id") == race_id:
            return dict(entry)
    return None


def _lower_open_race_alg(
    doc: SBeanDocument,
    mod: AlgModule,
    canon_sbean_sha: str,
    parent_ir: str | None,
    entry: Mapping[str, Any],
) -> LoweredRaceIR:
    exp_spec_ver = entry.get("spec_version")
    if doc.header.spec_version != exp_spec_ver:
        raise SBeanError(
            f"{doc.header.race} requires spec_version={exp_spec_ver}, got {doc.header.spec_version}",
            line=4,
            col=1,
        )
    case_ids = {
        str(c["case_id"])
        for c in entry.get("cases", ())
        if isinstance(c, Mapping) and "case_id" in c
    }
    case_id = doc.header.case
    if case_id not in case_ids:
        raise SBeanError(
            f"{doc.header.race} v{exp_spec_ver} requires #@case in {sorted(case_ids)}, got {case_id!r}",
            line=5,
            col=1,
        )
    alg_block = str(entry.get("alg_block", ""))
    submode = entry.get("alg_submode")
    slug = str(entry.get("slug", f"{doc.header.race.lower()}-v{exp_spec_ver}"))
    if alg_block == "perm_schedule":
        perms = {d.name: d for d in mod.decls if isinstance(d, AlgPermDecl)}
        scheds = [d for d in mod.decls if isinstance(d, AlgScheduleDecl)]
        others = [d for d in mod.decls if not isinstance(d, (AlgPermDecl, AlgScheduleDecl))]
        if others or len(scheds) != 1:
            raise SBeanError(
                f"{doc.header.race} requires perm + exactly 1 schedule declaration",
                line=mod.line,
                col=mod.col,
            )
        sched = scheds[0]
        if sched.restore_mode != "identity":
            raise SBeanError(
                f"{doc.header.race} requires 'restore identity;' (got 'restore {sched.restore_mode};')",
                line=sched.line,
                col=sched.col,
                rejection_category="mathematically_incorrect",
            )
        plan: dict[str, Any] = {"case_id": case_id, "order": list(perms[sched.visit_perm].values)}
    elif alg_block == "network":
        nets = [d for d in mod.decls if isinstance(d, AlgNetworkDecl)]
        certs = [d for d in mod.decls if isinstance(d, AlgCertDecl)]
        others = [d for d in mod.decls if not isinstance(d, (AlgNetworkDecl, AlgCertDecl))]
        if others or len(nets) != 1 or len(certs) > 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 network and at most 1 cert declaration",
                line=mod.line,
                col=mod.col,
            )
        net = nets[0]
        cert_ir: list[dict[str, Any]] = []
        if certs:
            cw, ck, flat_wires, cert_ir = _flatten_alg_cert(certs[0])
            if cw != net.width or ck != min(net.top_k, net.width) or flat_wires != list(net.wires):
                raise SBeanError(
                    f"{doc.header.race} cert {certs[0].name!r} does not flatten to submitted network {net.name!r}",
                    line=certs[0].line,
                    col=certs[0].col,
                    rejection_category="certificate_mismatch",
                )
        plan = {
            "case_id": case_id,
            "width": net.width,
            "top_k": net.top_k,
            "wires": [[a, b] for a, b in net.wires],
            "cert_nodes": cert_ir,
        }
    elif alg_block == "dag":
        dags = [d for d in mod.decls if isinstance(d, AlgDagDecl)]
        if len(dags) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 dag declaration",
                line=mod.line,
                col=mod.col,
            )
        dir_ir = lower_alg_decl_to_ir(dags[0])
        plan = {
            "case_id": case_id,
            "inputs": dir_ir["inputs"],
            "outputs": dir_ir["outputs"],
            "ops": dir_ir["ops"],
            "out": dir_ir["out"],
        }
    elif alg_block == "tiles":
        tblocks = [d for d in mod.decls if isinstance(d, AlgTilesDecl)]
        if len(tblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 tiles declaration",
                line=mod.line,
                col=mod.col,
            )
        t_ir = lower_alg_decl_to_ir(tblocks[0])
        plan = {"case_id": case_id, "rows": t_ir["rows"], "cols": t_ir["cols"], "tiles": t_ir["tiles"]}
    elif alg_block == "groups":
        gblocks = [d for d in mod.decls if isinstance(d, AlgGroupsDecl)]
        if len(gblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 groups declaration",
                line=mod.line,
                col=mod.col,
            )
        g_ir = lower_alg_decl_to_ir(gblocks[0])
        plan = {"case_id": case_id, "num_groups": g_ir["num_groups"], "groups": g_ir["groups"]}
    elif alg_block == "codec":
        cblocks = [d for d in mod.decls if isinstance(d, AlgCodecDecl)]
        if len(cblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 codec declaration",
                line=mod.line,
                col=mod.col,
            )
        cb = cblocks[0]
        if submode is not None and cb.mode != submode:
            raise SBeanError(
                f"{doc.header.race} requires codec mode {submode!r}, got {cb.mode!r}",
                line=cb.line,
                col=cb.col,
            )
        c_ir = lower_alg_decl_to_ir(cb)
        c_ir.pop("decl", None)
        c_ir.pop("name", None)
        plan = {"case_id": case_id, **c_ir}
    elif alg_block == "witness":
        wblocks = [d for d in mod.decls if isinstance(d, AlgWitnessDecl)]
        if len(wblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 witness declaration",
                line=mod.line,
                col=mod.col,
            )
        wb = wblocks[0]
        if submode is not None and wb.kind != submode:
            raise SBeanError(
                f"{doc.header.race} requires witness kind {submode!r}, got {wb.kind!r}",
                line=wb.line,
                col=wb.col,
            )
        w_ir = lower_alg_decl_to_ir(wb)
        plan = {"case_id": case_id, "kind": w_ir["kind"], **w_ir["fields"]}
    elif alg_block == "bitdag":
        bblocks = [d for d in mod.decls if isinstance(d, AlgBitDagDecl)]
        if len(bblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 bitdag declaration",
                line=mod.line,
                col=mod.col,
            )
        bb = bblocks[0]
        if submode is not None and bb.cost_mode != submode:
            raise SBeanError(
                f"{doc.header.race} requires bitdag cost_mode {submode!r}, got {bb.cost_mode!r}",
                line=bb.line,
                col=bb.col,
            )
        b_ir = lower_alg_decl_to_ir(bb)
        b_ir.pop("decl", None)
        b_ir.pop("name", None)
        plan = {"case_id": case_id, **b_ir}
    elif alg_block == "tropdag":
        tblocks_tr = [d for d in mod.decls if isinstance(d, AlgTropDagDecl)]
        if len(tblocks_tr) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 tropdag declaration",
                line=mod.line,
                col=mod.col,
            )
        tb = tblocks_tr[0]
        if submode is not None and tb.semiring != submode:
            raise SBeanError(
                f"{doc.header.race} requires tropdag semiring {submode!r}, got {tb.semiring!r}",
                line=tb.line,
                col=tb.col,
            )
        t_ir_tr = lower_alg_decl_to_ir(tb)
        t_ir_tr.pop("decl", None)
        t_ir_tr.pop("name", None)
        plan = {"case_id": case_id, **t_ir_tr}
    elif alg_block == "memsched":
        mblocks = [d for d in mod.decls if isinstance(d, AlgMemSchedDecl)]
        if len(mblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 memsched declaration",
                line=mod.line,
                col=mod.col,
            )
        m_ir = lower_alg_decl_to_ir(mblocks[0])
        m_ir.pop("decl", None)
        m_ir.pop("name", None)
        plan = {"case_id": case_id, **m_ir}
    elif alg_block == "fusion_remat_dag":
        fblocks = [d for d in mod.decls if isinstance(d, AlgFusionRematDAGDecl)]
        if len(fblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 fusion_remat_dag declaration",
                line=mod.line,
                col=mod.col,
            )
        f_ir = lower_alg_decl_to_ir(fblocks[0])
        f_ir.pop("decl", None)
        f_ir.pop("name", None)
        plan = {"case_id": case_id, **f_ir}
    elif alg_block == "commsched":
        cblocks = [d for d in mod.decls if isinstance(d, AlgCommSchedDecl)]
        if len(cblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 commsched declaration",
                line=mod.line,
                col=mod.col,
            )
        c_ir = lower_alg_decl_to_ir(cblocks[0])
        c_ir.pop("decl", None)
        c_ir.pop("name", None)
        plan = {"case_id": case_id, **c_ir}
    elif alg_block == "bilin_tensor":
        btblocks = [d for d in mod.decls if isinstance(d, AlgBilinTensorDecl)]
        if len(btblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 bilin_tensor declaration",
                line=mod.line,
                col=mod.col,
            )
        bt_ir = lower_alg_decl_to_ir(btblocks[0])
        bt_ir.pop("decl", None)
        bt_ir.pop("name", None)
        plan = {"case_id": case_id, **bt_ir}
    elif alg_block == "poly_approx":
        pblocks = [d for d in mod.decls if isinstance(d, AlgPolyApproxDecl)]
        if len(pblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 poly_approx declaration",
                line=mod.line,
                col=mod.col,
            )
        pa_ir = lower_alg_decl_to_ir(pblocks[0])
        pa_ir.pop("decl", None)
        pa_ir.pop("name", None)
        plan = {"case_id": case_id, **pa_ir}
    elif alg_block == "quant_linear":
        qblocks = [d for d in mod.decls if isinstance(d, AlgQuantLinearDecl)]
        if len(qblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 quant_linear declaration",
                line=mod.line,
                col=mod.col,
            )
        ql_ir = lower_alg_decl_to_ir(qblocks[0])
        ql_ir.pop("decl", None)
        ql_ir.pop("name", None)
        plan = {"case_id": case_id, **ql_ir}
    elif alg_block == "dyn_mask_cover":
        dblocks = [d for d in mod.decls if isinstance(d, AlgDynMaskCoverDecl)]
        if len(dblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 dyn_mask_cover declaration",
                line=mod.line,
                col=mod.col,
            )
        dm_ir = lower_alg_decl_to_ir(dblocks[0])
        dm_ir.pop("decl", None)
        dm_ir.pop("name", None)
        plan = {"case_id": case_id, **dm_ir}
    elif alg_block == "poly_dag_approx":
        pdblocks = [d for d in mod.decls if isinstance(d, AlgPolyDagApproxDecl)]
        if len(pdblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 poly_dag_approx declaration",
                line=mod.line,
                col=mod.col,
            )
        pd_ir = lower_alg_decl_to_ir(pdblocks[0])
        pd_ir.pop("decl", None)
        pd_ir.pop("name", None)
        plan = {"case_id": case_id, **pd_ir}
    elif alg_block == "hier_schedule":
        hblocks = [d for d in mod.decls if isinstance(d, AlgHierScheduleDecl)]
        if len(hblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 hier_schedule declaration",
                line=mod.line,
                col=mod.col,
            )
        h_ir = lower_alg_decl_to_ir(hblocks[0])
        h_ir.pop("decl", None)
        h_ir.pop("name", None)
        plan = {"case_id": case_id, **h_ir}
    elif alg_block == "comm_comp_schedule":
        ccblocks = [d for d in mod.decls if isinstance(d, AlgCommCompScheduleDecl)]
        if len(ccblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 comm_comp_schedule declaration",
                line=mod.line,
                col=mod.col,
            )
        cc_ir = lower_alg_decl_to_ir(ccblocks[0])
        cc_ir.pop("decl", None)
        cc_ir.pop("name", None)
        plan = {"case_id": case_id, **cc_ir}
    elif alg_block == "graph_elim":
        geblocks = [d for d in mod.decls if isinstance(d, AlgGraphElimDecl)]
        if len(geblocks) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                f"{doc.header.race} requires exactly 1 graph_elim declaration",
                line=mod.line,
                col=mod.col,
            )
        ge_ir = lower_alg_decl_to_ir(geblocks[0])
        ge_ir.pop("decl", None)
        ge_ir.pop("name", None)
        plan = {"case_id": case_id, **ge_ir}
    elif (nf_plan := _nfa.lower_open_race_new_family(alg_block, mod, case_id, doc.header.race, SBeanError)) is not None:
        plan = nf_plan
    else:
        raise SBeanError(
            f"Unsupported open_races alg_block {alg_block!r} for {doc.header.race}",
            line=3,
            col=1,
        )
    ir_dict: dict[str, Any] = {
        "race_id": slug,
        "spec_version": int(exp_spec_ver),
        "parent_id": parent_ir,
        "plan": plan,
    }
    canonical_ir = json.dumps(
        {"race_id": slug, "spec_version": int(exp_spec_ver), "plan": plan},
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
    )
    return LoweredRaceIR(
        race_id=slug,
        header_race=doc.header.race,
        spec_version=int(exp_spec_ver),
        case_id=case_id,
        parent_id=parent_ir,
        canonical_sbean_sha256=canon_sbean_sha,
        ir_dict=ir_dict,
        lowered_ir_sha256=sha256_hex(canonical_ir.encode("utf-8")),
    )


def lower_sbean_to_race_ir(
    raw_or_doc: str | bytes | SBeanDocument,
    *,
    require_cert_for_o02: bool = True,
    open_races_path: Path | None = None,
) -> LoweredRaceIR:
    """Trusted lowerer from validated Safe Bean v2 `#@kind alg` to Lean-replayable race IR."""
    doc = raw_or_doc if isinstance(raw_or_doc, SBeanDocument) else parse_sbean(raw_or_doc)
    if doc.header.kind != "alg":
        raise SBeanError(
            f"lower_sbean_to_race_ir expects #@kind alg, got {doc.header.kind!r}",
            line=2,
            col=1,
            rejection_category="wrong_profile_kind",
        )
    mod = parse_sbean_alg(doc)
    _, canon_sbean_sha = canonicalize_sbean(doc)
    parent_ir = None if doc.header.parent in (None, "baseline") else doc.header.parent

    if doc.header.race == "N03" and doc.header.spec_version == 2:
        case_id = doc.header.case
        if case_id not in _N03_V2_CASE_ROWS:
            raise SBeanError(
                f"N03 v2 requires #@case in {sorted(_N03_V2_CASE_ROWS)}, got {case_id!r}",
                line=5,
                col=1,
            )
        expected_rows = _N03_V2_CASE_ROWS[case_id]
        perms = {d.name: d for d in mod.decls if isinstance(d, AlgPermDecl)}
        scheds = [d for d in mod.decls if isinstance(d, AlgScheduleDecl)]
        others = [d for d in mod.decls if not isinstance(d, (AlgPermDecl, AlgScheduleDecl))]
        if others:
            raise SBeanError(
                f"N03 v2 only permits 'perm' and 'schedule' declarations (got {type(others[0]).__name__})",
                line=others[0].line,
                col=others[0].col,
            )
        if len(scheds) != 1:
            raise SBeanError(
                f"N03 v2 requires exactly 1 'schedule' declaration (found {len(scheds)})",
                line=mod.line,
                col=mod.col,
            )
        sched = scheds[0]
        if sched.restore_mode != "identity":
            raise SBeanError(
                f"N03 v2 requires 'restore identity;' (got 'restore {sched.restore_mode};')",
                line=sched.line,
                col=sched.col,
                rejection_category="mathematically_incorrect",
            )
        if sched.rows != expected_rows:
            raise SBeanError(
                f"N03 v2 case {case_id} requires rows: {expected_rows}, got {sched.rows}",
                line=sched.line,
                col=sched.col,
                rejection_category="mathematically_incorrect",
            )
        perm = perms[sched.visit_perm]
        plan = {"case_id": case_id, "order": list(perm.values)}
        ir_dict: dict[str, Any] = {
            "race_id": "n03-competitive-v2",
            "spec_version": 2,
            "parent_id": parent_ir,
            "plan": plan,
        }
        canonical_ir = json.dumps(
            {"race_id": "n03-competitive-v2", "spec_version": 2, "plan": plan},
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=True,
        )
        return LoweredRaceIR(
            race_id="n03-competitive-v2",
            header_race="N03",
            spec_version=2,
            case_id=case_id,
            parent_id=parent_ir,
            canonical_sbean_sha256=canon_sbean_sha,
            ir_dict=ir_dict,
            lowered_ir_sha256=sha256_hex(canonical_ir.encode("utf-8")),
        )

    if doc.header.race == "O02" and doc.header.spec_version == 1:
        case_id = doc.header.case
        if case_id not in _O02_V1_CASE_SPECS:
            raise SBeanError(
                f"O02 v1 requires #@case in {sorted(_O02_V1_CASE_SPECS)}, got {case_id!r}",
                line=5,
                col=1,
            )
        exp_w, exp_k, exp_max = _O02_V1_CASE_SPECS[case_id]
        nets = [d for d in mod.decls if isinstance(d, AlgNetworkDecl)]
        certs = [d for d in mod.decls if isinstance(d, AlgCertDecl)]
        others = [d for d in mod.decls if not isinstance(d, (AlgNetworkDecl, AlgCertDecl))]
        if others:
            raise SBeanError(
                f"O02 v1 only permits 'network' and 'cert' declarations (got {type(others[0]).__name__})",
                line=others[0].line,
                col=others[0].col,
            )
        if len(nets) != 1:
            raise SBeanError(
                f"O02 v1 requires exactly 1 'network' declaration (found {len(nets)})",
                line=mod.line,
                col=mod.col,
            )
        net = nets[0]
        if net.width != exp_w or net.top_k != exp_k:
            raise SBeanError(
                f"O02 v1 case {case_id} requires network(width: {exp_w}, top_k: {exp_k}), "
                f"got (width: {net.width}, top_k: {net.top_k})",
                line=net.line,
                col=net.col,
                rejection_category="mathematically_incorrect",
            )
        if len(net.wires) > exp_max:
            raise SBeanError(
                f"O02 v1 case {case_id} comparator count {len(net.wires)} exceeds max {exp_max}",
                line=net.line,
                col=net.col,
                rejection_category="resource_limit_exceeded",
            )
        net_sha = _canonical_o02_network_sha256(case_id, net.wires)
        if len(certs) == 0:
            # Unrestricted O02-1 (N=16, k=3, 697 Hamming-weight <= 3 vectors) is verified directly
            # in Lean 4.14.0 via `checkTopKHammingLeK_sound` without requiring a split-merge cert!
            if case_id in _O02_HAMMING_DIRECT_CASES or not require_cert_for_o02:
                plan_ham = {
                    "case_id": case_id,
                    "wires": [[a, b] for a, b in net.wires],
                    "cert_nodes": [],
                }
                ir_ham = {
                    "race_id": "o02-topk-v1",
                    "spec_version": 1,
                    "parent_id": parent_ir,
                    "plan": plan_ham,
                }
                canon_ham = json.dumps(
                    {"race_id": "o02-topk-v1", "spec_version": 1, "plan": plan_ham},
                    sort_keys=True,
                    separators=(",", ":"),
                    ensure_ascii=True,
                )
                return LoweredRaceIR(
                    race_id="o02-topk-v1",
                    header_race="O02",
                    spec_version=1,
                    case_id=case_id,
                    parent_id=parent_ir,
                    canonical_sbean_sha256=canon_sbean_sha,
                    ir_dict=ir_ham,
                    lowered_ir_sha256=sha256_hex(canon_ham.encode("utf-8")),
                    canonical_network_sha256=net_sha,
                    proof_strategy="hamming_le_k",
                )
            cex = _quick_check_o02_network_counterexample(net.width, net.top_k, net.wires)
            if cex is not None:
                err_msg, _ = cex
                raise SBeanError(
                    f"O02 v1 network rejected: {err_msg}",
                    line=net.line,
                    col=net.col,
                    rejection_category="mathematically_incorrect",
                )
            raise SBeanError(
                f"O02 v1 case {case_id} network {net.name!r} passed syntax and quick sanity checks "
                "but lacks a supported Lean compositional 'cert' (direct Hamming-weight <= k Lean replay "
                "is enabled for O02-1; larger cases O02-2/O02-3 currently require a compositional cert or future SAT/BDD verifier).",
                line=net.line,
                col=net.col,
                rejection_category="unsupported_proof_strategy",
            )

        if len(certs) > 1:
            raise SBeanError(
                f"O02 v1 requires at most 1 'cert' declaration (found {len(certs)})",
                line=certs[1].line,
                col=certs[1].col,
            )
        cert = certs[0]
        cw, ck, flat_wires, cert_nodes_ir = _flatten_alg_cert(cert)
        if cw != net.width or ck != min(net.top_k, net.width):
            raise SBeanError(
                f"O02 v1 cert {cert.name!r} shape (width={cw}, out_k={ck}) does not match "
                f"network {net.name!r} (width={net.width}, top_k={net.top_k})",
                line=cert.line,
                col=cert.col,
                rejection_category="certificate_mismatch",
            )
        if flat_wires != list(net.wires):
            raise SBeanError(
                f"O02 v1 cert {cert.name!r} flattens to a different comparator wire list than "
                f"submitted network {net.name!r} (certificate mismatch rejected fail-closed)",
                line=cert.line,
                col=cert.col,
                rejection_category="certificate_mismatch",
            )
        plan = {
            "case_id": case_id,
            "wires": [[a, b] for a, b in net.wires],
            "cert_nodes": cert_nodes_ir,
        }
        ir_dict = {
            "race_id": "o02-topk-v1",
            "spec_version": 1,
            "parent_id": parent_ir,
            "plan": plan,
        }
        canonical_ir = json.dumps(
            {"race_id": "o02-topk-v1", "spec_version": 1, "plan": plan},
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=True,
        )
        return LoweredRaceIR(
            race_id="o02-topk-v1",
            header_race="O02",
            spec_version=1,
            case_id=case_id,
            parent_id=parent_ir,
            canonical_sbean_sha256=canon_sbean_sha,
            ir_dict=ir_dict,
            lowered_ir_sha256=sha256_hex(canonical_ir.encode("utf-8")),
            canonical_network_sha256=net_sha,
            proof_strategy="compositional_cert",
        )

    if doc.header.race in ("M03", "demo-ternary") and doc.header.spec_version == 1:
        dags = [d for d in mod.decls if isinstance(d, AlgDagDecl)]
        if len(dags) != 1 or len(mod.decls) != 1:
            raise SBeanError(
                "M03 alg lowering requires exactly 1 'dag' declaration",
                line=mod.line,
                col=mod.col,
            )
        dag = dags[0]
        if dag.inputs != 32 or dag.outputs != 16:
            raise SBeanError(
                f"M03 dag requires (inputs: 32, outputs: 16), got ({dag.inputs}, {dag.outputs})",
                line=dag.line,
                col=dag.col,
            )
        reg_by_name: dict[str, int] = {}
        ops_ir: list[list[Any]] = []

        def _ref_reg(ref: AlgDagRef) -> int:
            if ref.kind == "in":
                return int(ref.value)
            return reg_by_name[str(ref.value)]

        for nd in dag.nodes:
            if nd.op not in ("add", "sub"):
                raise SBeanError(
                    f"M03 dag only supports 'add' and 'sub' ops (got {nd.op!r})",
                    line=nd.line,
                    col=nd.col,
                )
            ops_ir.append([nd.op, _ref_reg(nd.args[0]), _ref_reg(nd.args[1])])
            reg_by_name[nd.name] = 32 + len(ops_ir) - 1
        out_ir = [_ref_reg(r) for r in dag.out_refs]
        plan = {"ops": ops_ir, "out": out_ir}
        ir_dict = {
            "race_id": "demo-ternary",
            "spec_version": 1,
            "parent_id": parent_ir,
            "plan": plan,
        }
        canonical_ir = json.dumps(
            {"race_id": "demo-ternary", "spec_version": 1, "plan": plan},
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=True,
        )
        return LoweredRaceIR(
            race_id="demo-ternary",
            header_race=doc.header.race,
            spec_version=1,
            case_id=doc.header.case,
            parent_id=parent_ir,
            canonical_sbean_sha256=canon_sbean_sha,
            ir_dict=ir_dict,
            lowered_ir_sha256=sha256_hex(canonical_ir.encode("utf-8")),
        )

    open_entry = _load_open_race_entry(doc.header.race, open_races_path=open_races_path)
    if open_entry is not None and (
        open_entry.get("activation_status") == "open"
        or (
            open_races_path is not None
            and open_entry.get("activation_status") == "research_backlog_draft"
            and open_entry.get("internal_only") is True
            and open_entry.get("source") == "xlr8_internal_pilot"
        )
    ):
        return _lower_open_race_alg(doc, mod, canon_sbean_sha, parent_ir, open_entry)

    raise SBeanError(
        f"No trusted #@kind alg lowerer implemented for race={doc.header.race!r} spec_version={doc.header.spec_version}",
        line=3,
        col=1,
    )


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
    *,
    contracts_path: Path | None = None,
    open_races_path: Path | None = None,
) -> dict[str, Any]:
    """Compute static worst-case resource bounds for a `.sbean` v1/v2 document.

    Works for all four kinds (`alg`, `bound`, `bean`, `cbean`) both with
    `bean-lang==0.5.3` installed (exact AST walk) and pure-stdlib. Fails closed
    on unbounded symbolic loop ranges, unbounded `while_tile`, or any exceeded ceiling.
    """
    doc = parsed_or_text if isinstance(parsed_or_text, SBeanDocument) else parse_sbean(parsed_or_text)
    eff = _resolve_limits(
        doc.header.race,
        limits,
        include_contract_case_dims=(doc.header.kind == "cbean"),
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )
    dim_bounds: dict[str, int] = dict(eff.get("symbolic_dim_bounds", {}))
    max_sbean_bytes = _require_strict_int(
        eff.get("max_sbean_bytes", MAX_SBEAN_V2_BYTES if doc.header.version >= 2 else MAX_SBEAN_BYTES),
        "limits.max_sbean_bytes",
        min_val=0,
    )
    max_sbean_lines = _require_strict_int(
        eff.get("max_sbean_lines", MAX_SBEAN_V2_LINES if doc.header.version >= 2 else MAX_SBEAN_LINES),
        "limits.max_sbean_lines",
        min_val=0,
    )
    max_nesting_depth = _require_strict_int(
        eff.get("max_nesting_depth", MAX_SBEAN_DEPTH),
        "limits.max_nesting_depth",
        min_val=0,
    )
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

    if doc.raw_bytes_len > max_sbean_bytes:
        violations.append(
            f"Source size {doc.raw_bytes_len} bytes exceeds max_sbean_bytes={max_sbean_bytes}"
        )
    if doc.line_count > max_sbean_lines:
        violations.append(
            f"Line count {doc.line_count} exceeds max_sbean_lines={max_sbean_lines}"
        )

    if doc.header.kind == "alg":
        mod = parse_sbean_alg(doc)
        ast_node_count = mod.ast_node_count
        if mod.max_depth > max_nesting_depth:
            violations.append(
                f"Nesting depth {mod.max_depth} exceeds max_nesting_depth={max_nesting_depth}"
            )
        if ast_node_count > max_ast_nodes:
            violations.append(
                f"AST node count {ast_node_count} exceeds max_ast_nodes={max_ast_nodes}"
            )
        wire_count = 0
        perm_elems = 0
        dag_nodes = 0
        extra_items = 0
        for d in mod.decls:
            if isinstance(d, AlgPermDecl):
                perm_elems += d.length
            elif isinstance(d, AlgNetworkDecl):
                wire_count += len(d.wires)
            elif isinstance(d, AlgDagDecl):
                dag_nodes += len(d.nodes)
            elif isinstance(d, AlgCertDecl):
                for cn in d.nodes:
                    if isinstance(cn, AlgCertLeaf):
                        wire_count += len(cn.wires)
                    elif isinstance(cn, (AlgCertMerge, AlgCertPartitionMerge)):
                        wire_count += len(cn.merge_wires)
            elif isinstance(d, AlgTilesDecl):
                extra_items += len(d.tiles)
            elif isinstance(d, AlgGroupsDecl):
                extra_items += len(d.groups)
            elif isinstance(d, AlgCodecDecl):
                extra_items += len(d.words) + len(d.deltas) + len(d.runs) + (1 if d.first is not None else 0)
                perm_elems += d.length
            elif isinstance(d, AlgWitnessDecl):
                extra_items += _count_witness_items(d)
            elif isinstance(d, AlgBitDagDecl):
                dag_nodes += len(d.ops)
                extra_items += len(d.out_refs)
            elif isinstance(d, AlgTropDagDecl):
                dag_nodes += len(d.ops)
                extra_items += len(d.out_refs)
            elif isinstance(d, (AlgMemSchedDecl, AlgFusionRematDAGDecl)):
                extra_items += len(d.instrs)
            elif isinstance(d, AlgCommSchedDecl):
                extra_items += sum(len(r.ops) for r in d.rounds)
            elif isinstance(d, AlgBilinTensorDecl):
                extra_items += sum(len(t.u) + len(t.v) + len(t.w) for t in d.terms)
            elif isinstance(d, AlgPolyApproxDecl):
                extra_items += sum(len(s.coeffs) for s in d.steps)
            elif isinstance(d, AlgQuantLinearDecl):
                dag_nodes += len(d.ops)
                extra_items += len(d.out_refs)
            elif isinstance(d, AlgPolyDagApproxDecl):
                dag_nodes += len(d.nodes)
                extra_items += sum(len(nd.terms) for nd in d.nodes) + len(d.out_refs)
            elif isinstance(d, AlgHierScheduleDecl):
                extra_items += len(d.instrs)
            elif isinstance(d, AlgCommCompScheduleDecl):
                extra_items += len(d.events)
        declared_tensor_elems = perm_elems
        estimated_expanded_ops = wire_count + dag_nodes + perm_elems + extra_items
        estimated_inter_bytes = (wire_count + dag_nodes + perm_elems + extra_items) * 8
        estimated_code_bytes = ast_node_count * 32 + doc.raw_bytes_len

    elif doc.header.kind == "bound":
        parse_sbean_bound(doc)
        ast_node_count = 1
        declared_tensor_elems = 0
        estimated_expanded_ops = 1
        estimated_inter_bytes = 0
        estimated_code_bytes = doc.raw_bytes_len

    elif doc.header.kind == "bean":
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
            param_max_extent = 1
            for p in (*parsed_ast.inputs, *parsed_ast.outputs, *parsed_ast.states):
                e, b = _shape_elements_and_bytes(p.shape, p.dtype, dim_bounds, unbounded_symbols)
                if e is None:
                    tensor_ok = False
                else:
                    total_elems += e
                    if e > param_max_extent:
                        param_max_extent = e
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

                if cls_name == "WhileTileStmt":
                    new_depth = cur_depth + 1
                    if new_depth > best_depth:
                        best_depth = new_depth
                    mi = getattr(node, "max_iters", None)
                    if type(mi) is not int or mi < 1:
                        violations.append(
                            f"WhileTileStmt requires a strict constant positive int max_iters >= 1 (got {mi!r})"
                        )
                        trip_wt: int | None = None
                    else:
                        trip_wt = mi
                    new_mult = None if (trip_wt is None or cur_mult is None) else cur_mult * trip_wt
                    if new_mult is None:
                        best_trip = None
                    elif best_trip is not None and new_mult > best_trip:
                        best_trip = new_mult
                    _walk_stmt_or_expr(getattr(node, "cond", None), new_depth, new_mult)
                    for item in getattr(node, "body", ()):
                        _walk_stmt_or_expr(item, new_depth, new_mult)
                    for _, ce in getattr(node, "carry_inits", ()):
                        _walk_stmt_or_expr(ce, cur_depth, cur_mult)
                    for _, cu in getattr(node, "carry_updates", ()):
                        _walk_stmt_or_expr(cu, new_depth, new_mult)
                    return

                if cls_name == "SortExpr":
                    sop = getattr(node, "op", None)
                    if type(sop) is not str or sop not in ALLOWED_SORT_OPS:
                        violations.append(f"Unsupported SortExpr op {sop!r}")
                    if cur_mult is None or not tensor_ok:
                        ops_ok = False
                    else:
                        n_sort = max(1, param_max_extent)
                        sort_cost = n_sort * math.ceil(math.log2(max(2, n_sort)))
                        total_ops += cur_mult * sort_cost
                    _walk_stmt_or_expr(getattr(node, "expr", None), cur_depth, cur_mult)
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
            param_max_extent = 1
            for _, dtype, raw_dims in _PARAM_DECL_RE.findall(doc.body):
                dims = [d.strip() for d in raw_dims.split(",") if d.strip()]
                e, _ = _shape_elements_and_bytes(dims, dtype, dim_bounds, unbounded_symbols)
                if e is None:
                    tensor_ok = False
                else:
                    total_elems += e
                    if e > param_max_extent:
                        param_max_extent = e
            declared_tensor_elems = total_elems if tensor_ok else None

            brace_depth = 0
            loop_stack: list[tuple[int, int | None]] = []
            best_depth = 0
            best_trip = 1
            total_ops = 0
            ops_ok = True
            for ln in doc.body.splitlines():
                lm = _LOOP_HEADER_RE.search(ln)
                is_wt = bool(re.search(r"\bwhile_tile\b", ln))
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
                elif is_wt:
                    m_idx = _WHILE_TILE_INDEXED_RE.search(ln)
                    m_mi = _WHILE_TILE_MAX_ITERS_RE.search(ln)
                    raw_bound = m_idx.group(1) if m_idx else (m_mi.group(1) if m_mi else None)
                    if raw_bound is None or not _INT_LITERAL_RE.match(raw_bound) or int(raw_bound) < 1:
                        violations.append(
                            f"while_tile requires a strict constant positive integer max_iters >= 1 (got {raw_bound!r})"
                        )
                        trip_w: int | None = None
                    else:
                        trip_w = int(raw_bound)
                    loop_stack.append((brace_depth + 1, trip_w))
                    if len(loop_stack) > best_depth:
                        best_depth = len(loop_stack)
                    prod = 1
                    for _, tv in loop_stack:
                        prod = None if (tv is None or prod is None) else prod * tv
                    if prod is None:
                        best_trip = None
                    elif best_trip is not None and prod > best_trip:
                        best_trip = prod
                else:
                    if _SORT_CALL_RE.search(ln):
                        prod = 1
                        for _, tv in loop_stack:
                            prod = None if (tv is None or prod is None) else prod * tv
                        if prod is None or not tensor_ok:
                            ops_ok = False
                        else:
                            n_sort = max(1, param_max_extent)
                            total_ops += prod * n_sort * math.ceil(math.log2(max(2, n_sort)))
                    if any(tok in ln for tok in ("let ", ":=", "+", "-", "*")):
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
            prog,
            max_depth=max_depth,
            max_ast_nodes=max_ast_nodes,
            max_loop_trip=_require_strict_int(
                eff_limits["max_loop_trip_count"], "limits.max_loop_trip_count", min_val=0
            ),
        )
        observed_depth = max(observed_depth, ast_depth)
        bean_lang_checked = True

    res_report = analyze_sbean_resources(doc, limits=eff_limits)
    if res_report.get("within_limits") is not True:
        raise SBeanError(
            "Resource bounds exceeded: " + "; ".join(res_report.get("violations", ())),
            rejection_category="resource_limit_exceeded",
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
            f"Valid .sbean v{doc.header.version} (bean) — static safety, positive AST allowlist, resource bounds, and bean-lang typecheck passed (NOT a proof)"
            if bean_lang_checked
            else f"Valid .sbean v{doc.header.version} (bean) — pure-stdlib static safety and resource bounds passed; bean-lang absent (NOT a proof)"
        ),
        header=doc.header.to_dict(),
        resource_analysis=res_report,
        version=doc.header.version,
        case=doc.header.case,
        canonical_sbean_sha256=doc.sha256,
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


def _validate_alg_kind(
    doc: SBeanDocument,
    eff_limits: Mapping[str, Any],
    *,
    contracts_path: Path | None = None,
    open_races_path: Path | None = None,
) -> SBeanValidationResult:
    mod = parse_sbean_alg(doc)
    _, canon_sha = canonicalize_sbean(doc)
    res_report = analyze_sbean_resources(
        doc,
        limits=eff_limits,
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )
    if res_report.get("within_limits") is not True:
        raise SBeanError(
            "Resource bounds exceeded: " + "; ".join(res_report.get("violations", ())),
            rejection_category="resource_limit_exceeded",
        )
    return SBeanValidationResult(
        valid=True,
        kind=doc.header.kind,
        race=doc.header.race,
        spec_version=doc.header.spec_version,
        parent=doc.header.parent,
        sha256=canon_sha,
        bean_lang_checked=False,
        ast_node_count=mod.ast_node_count,
        max_depth=mod.max_depth,
        stage_count=None,
        has_bwd_dag=None,
        proof_verified=False,
        compilation_is_proof=False,
        reason=(
            "Valid .sbean v2 (alg) — static syntax, type, bounds, acyclicity, and resource gates passed "
            "(preliminary check only; NOT a formal Lean 4 proof)"
        ),
        header=doc.header.to_dict(),
        resource_analysis=res_report,
        version=doc.header.version,
        case=doc.header.case,
        canonical_sbean_sha256=canon_sha,
    )


def _validate_bound_kind(
    doc: SBeanDocument,
    eff_limits: Mapping[str, Any],
    *,
    contracts_path: Path | None = None,
    open_races_path: Path | None = None,
) -> SBeanValidationResult:
    parse_sbean_bound(doc)
    _, canon_sha = canonicalize_sbean(doc)
    res_report = analyze_sbean_resources(
        doc,
        limits=eff_limits,
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )
    if res_report.get("within_limits") is not True:
        raise SBeanError(
            "Resource bounds exceeded: " + "; ".join(res_report.get("violations", ())),
            rejection_category="resource_limit_exceeded",
        )
    return SBeanValidationResult(
        valid=True,
        kind=doc.header.kind,
        race=doc.header.race,
        spec_version=doc.header.spec_version,
        parent=doc.header.parent,
        sha256=canon_sha,
        bean_lang_checked=False,
        ast_node_count=1,
        max_depth=1,
        stage_count=None,
        has_bwd_dag=None,
        proof_verified=False,
        compilation_is_proof=False,
        reason=(
            "Valid .sbean v2 (bound) syntax — lower-bound verifier remains disabled_pending_reviewed_verifier (NOT a proof)"
        ),
        header=doc.header.to_dict(),
        resource_analysis=res_report,
        version=doc.header.version,
        case=doc.header.case,
        canonical_sbean_sha256=canon_sha,
    )


def _opt_validate_expr(expr: str, *, context: str) -> None:
    import ast as _ast

    if not isinstance(expr, str) or not expr.strip():
        raise SBeanError(f"{context} must be a non-empty string")
    if len(expr) > MAX_SBEAN_OPT_EXPR_LEN:
        raise SBeanError(f"{context} length exceeds {MAX_SBEAN_OPT_EXPR_LEN}")
    if _OPT_FORBIDDEN_RE.search(expr):
        raise SBeanError(f"Forbidden token in {context}: {expr!r}")
    try:
        tree = _ast.parse(expr, mode="eval")
    except SyntaxError as exc:
        raise SBeanError(f"Invalid expression syntax in {context}: {exc}") from exc
    node_count = 0
    for node in _ast.walk(tree):
        node_count += 1
        if node_count > MAX_SBEAN_OPT_EXPR_NODES:
            raise SBeanError(f"{context} exceeds {MAX_SBEAN_OPT_EXPR_NODES} AST nodes")
        if isinstance(
            node,
            (
                _ast.Expression,
                _ast.Load,
                _ast.Add,
                _ast.Sub,
                _ast.Mult,
                _ast.Div,
                _ast.Pow,
                _ast.UAdd,
                _ast.USub,
            ),
        ):
            continue
        if isinstance(node, _ast.BinOp) and isinstance(
            node.op, (_ast.Add, _ast.Sub, _ast.Mult, _ast.Div, _ast.Pow)
        ):
            continue
        if isinstance(node, _ast.UnaryOp) and isinstance(node.op, (_ast.UAdd, _ast.USub)):
            continue
        if isinstance(node, _ast.Constant):
            if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
                raise SBeanError(f"Disallowed constant type in {context}")
            if not math.isfinite(float(node.value)):
                raise SBeanError(f"Non-finite constant in {context}")
            continue
        if isinstance(node, _ast.Name):
            if node.id not in _OPT_ALLOWED_EXPR_VARS and node.id not in _OPT_ALLOWED_EXPR_FUNCS:
                raise SBeanError(f"Disallowed identifier {node.id!r} in {context}")
            continue
        if isinstance(node, _ast.Call):
            if (
                not isinstance(node.func, _ast.Name)
                or node.func.id not in _OPT_ALLOWED_EXPR_FUNCS
                or node.keywords
            ):
                raise SBeanError(f"Disallowed call in {context}")
            if node.func.id == "if_lt" and len(node.args) != 4:
                raise SBeanError(f"if_lt() requires exactly 4 arguments in {context}")
            continue
        raise SBeanError(f"Disallowed AST node {type(node).__name__} in {context}")


_OPT_SECTION_ORDER: tuple[str, ...] = (
    "capabilities",
    "population_size",
    "elite_count",
    "num_islands",
    "migration_interval",
    "migration_rate",
    "mutation",
    "recombination",
    "acceptance",
    "schedule",
    "memory",
    "diversity",
    "surrogate",
    "exploration_split",
    "restart",
    "budget_split",
    "state_budget",
    "expr_clauses",
)


def _opt_tokenize(body: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    i = 0
    n = len(body)
    while i < n:
        ch = body[i]
        if ch in " \t\n\r":
            i += 1
            continue
        if ch == "/" and i + 1 < n and body[i + 1] == "/":
            while i < n and body[i] != "\n":
                i += 1
            continue
        if ch in "{};":
            tokens.append(("SYM", ch))
            i += 1
            continue
        if ch == '"':
            j = i + 1
            buf: list[str] = []
            while j < n and body[j] != '"':
                if body[j] == "\\" and j + 1 < n and body[j + 1] in ('"', "\\"):
                    buf.append(body[j + 1])
                    j += 2
                    continue
                if body[j] == "\n":
                    raise SBeanError("Unterminated string literal in .sbean opt block")
                buf.append(body[j])
                j += 1
            if j >= n or body[j] != '"':
                raise SBeanError("Unterminated string literal in .sbean opt block")
            tokens.append(("STR", "".join(buf)))
            i = j + 1
            continue
        if ch.isdigit() or (ch == "-" and i + 1 < n and body[i + 1].isdigit()):
            j = i + 1
            has_dot = False
            while j < n and (body[j].isdigit() or (body[j] == "." and not has_dot)):
                if body[j] == ".":
                    has_dot = True
                j += 1
            if j < n and body[j] in "eE":
                has_dot = True
                j += 1
                if j < n and body[j] in "+-":
                    j += 1
                while j < n and body[j].isdigit():
                    j += 1
            raw_num = body[i:j]
            tokens.append(("NUM", raw_num))
            i = j
            continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (body[j].isalnum() or body[j] in "_.-"):
                j += 1
            tokens.append(("ID", body[i:j]))
            i = j
            continue
        raise SBeanError(f"Unexpected character {ch!r} in .sbean opt body")
    return tokens


def _parse_opt_block(tokens: list[tuple[str, str]], pos: int, depth: int) -> tuple[dict[str, Any], int]:
    if depth > MAX_SBEAN_OPT_DEPTH:
        raise SBeanError(
            f".sbean opt block nesting depth exceeds {MAX_SBEAN_OPT_DEPTH}",
            rejection_category="resource_limit_exceeded",
        )
    out: dict[str, Any] = {}
    while pos < len(tokens):
        kind, val = tokens[pos]
        if kind == "SYM" and val == "}":
            return out, pos + 1
        if kind != "ID":
            raise SBeanError(f"Expected identifier in .sbean opt block, got {kind}:{val!r}")
        key = val
        if key in out:
            raise SBeanError(f"Duplicate key {key!r} in .sbean opt block")
        pos += 1
        if pos >= len(tokens):
            raise SBeanError(f"Unexpected EOF after key {key!r} in .sbean opt block")
        vkind, vval = tokens[pos]
        if vkind == "SYM" and vval == "{":
            sub, pos = _parse_opt_block(tokens, pos + 1, depth + 1)
            out[key] = sub
            continue
        if vkind == "STR":
            parsed_val: Any = vval
        elif vkind == "NUM":
            if "." in vval or "e" in vval or "E" in vval:
                fv = float(vval)
                if not math.isfinite(fv):
                    raise SBeanError(f"Non-finite number {vval!r} for key {key!r}")
                parsed_val = fv
            else:
                parsed_val = int(vval)
        elif vkind == "ID":
            if vval == "true":
                parsed_val = True
            elif vval == "false":
                parsed_val = False
            else:
                parsed_val = vval
        else:
            raise SBeanError(f"Invalid value token {vkind}:{vval!r} for key {key!r}")
        pos += 1
        if pos >= len(tokens) or tokens[pos] != ("SYM", ";"):
            raise SBeanError(f"Expected ';' after value for key {key!r} in .sbean opt block")
        pos += 1
        out[key] = parsed_val
    raise SBeanError("Unterminated '{' in .sbean opt block")


def _opt_req_keys(obj: Any, allowed: frozenset[str], required: frozenset[str], ctx: str) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping):
        raise SBeanError(f"{ctx} must be a block")
    keys = set(obj.keys())
    unknown = sorted(keys - allowed)
    if unknown:
        raise SBeanError(f"Unknown key(s) in {ctx}: {unknown}")
    missing = sorted(required - keys)
    if missing:
        raise SBeanError(f"Missing key(s) in {ctx}: {missing}")
    return obj


def _opt_req_num(v: Any, name: str, lo: float, hi: float, *, strict_lo: bool = False, strict_hi: bool = False) -> float:
    if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(float(v)):
        raise SBeanError(f"{name} must be a finite number")
    fv = float(v)
    if (fv <= lo if strict_lo else fv < lo) or (fv >= hi if strict_hi else fv > hi):
        raise SBeanError(f"{name}={fv} out of bounds")
    return fv


def _opt_req_int(v: Any, name: str, lo: int, hi: int) -> int:
    if isinstance(v, bool) or not isinstance(v, int):
        raise SBeanError(f"{name} must be an integer")
    if v < lo or v > hi:
        raise SBeanError(f"{name}={v} out of bounds [{lo}, {hi}]")
    return v


def _opt_req_bool(v: Any, name: str) -> bool:
    if not isinstance(v, bool):
        raise SBeanError(f"{name} must be a boolean")
    return v


def _validate_opt_spec(spec: Mapping[str, Any]) -> dict[str, Any]:
    allowed_top = frozenset(_OPT_SECTION_ORDER)
    req_top = allowed_top - {"expr_clauses"}
    _opt_req_keys(spec, allowed_top, req_top, "opt")
    if spec["capabilities"] != "eval_objective":
        raise SBeanError(f"Only capabilities eval_objective is allowed, got {spec['capabilities']!r}")
    pop_size = _opt_req_int(spec["population_size"], "population_size", 1, MAX_SBEAN_OPT_POP_SIZE)
    elite_count = _opt_req_int(spec["elite_count"], "elite_count", 1, MAX_SBEAN_OPT_ELITE_COUNT)
    if elite_count > pop_size:
        raise SBeanError("elite_count cannot exceed population_size")
    _opt_req_int(spec["num_islands"], "num_islands", 1, MAX_SBEAN_OPT_ISLANDS)
    _opt_req_int(spec["migration_interval"], "migration_interval", 1, 100)
    _opt_req_num(spec["migration_rate"], "migration_rate", 0.0, 1.0)

    mut_req = frozenset({"scale", "rate", "swap_count", "adaptive_step", "kind_weights"})
    mut_allowed = mut_req | {"coord_cursor"}
    mut = _opt_req_keys(
        spec["mutation"],
        mut_allowed,
        mut_req,
        "mutation",
    )
    _opt_req_num(mut["scale"], "mutation.scale", 0.0, 1.0, strict_lo=True)
    _opt_req_num(mut["rate"], "mutation.rate", 0.0, 1.0)
    _opt_req_int(mut["swap_count"], "mutation.swap_count", 1, 8)
    _opt_req_bool(mut["adaptive_step"], "mutation.adaptive_step")
    if "coord_cursor" in mut:
        _opt_req_bool(mut["coord_cursor"], "mutation.coord_cursor")
    kw_req = frozenset({"gaussian", "swap", "scramble", "coordinate"})
    kw_allowed = kw_req | {"reverse_2opt"}
    kw = _opt_req_keys(mut["kind_weights"], kw_allowed, kw_req, "mutation.kind_weights")
    for k in kw:
        _opt_req_num(kw[k], f"mutation.kind_weights.{k}", 0.0, 10.0)

    rec = _opt_req_keys(
        spec["recombination"],
        frozenset({"enabled", "rate", "blend_alpha", "mode"}),
        frozenset({"enabled", "rate", "blend_alpha", "mode"}),
        "recombination",
    )
    _opt_req_bool(rec["enabled"], "recombination.enabled")
    _opt_req_num(rec["rate"], "recombination.rate", 0.0, 1.0)
    _opt_req_num(rec["blend_alpha"], "recombination.blend_alpha", 0.0, 1.0)
    if rec["mode"] not in ("none", "arithmetic", "uniform", "order"):
        raise SBeanError(f"Invalid recombination.mode: {rec['mode']!r}")

    acc = _opt_req_keys(
        spec["acceptance"],
        frozenset({"kind", "threshold", "expr"}),
        frozenset({"kind", "threshold"}),
        "acceptance",
    )
    if acc["kind"] not in ("greedy", "metropolis", "threshold", "boltzmann", "archive"):
        raise SBeanError(f"Invalid acceptance.kind: {acc['kind']!r}")
    _opt_req_num(acc["threshold"], "acceptance.threshold", 0.0, 1000.0)
    if "expr" in acc:
        _opt_validate_expr(acc["expr"], context="acceptance.expr")

    sch = _opt_req_keys(
        spec["schedule"],
        frozenset({"kind", "temp_start", "temp_end", "decay", "cooldown_expr"}),
        frozenset({"kind", "temp_start", "temp_end", "decay"}),
        "schedule",
    )
    if sch["kind"] not in ("constant", "linear", "exponential", "cosine", "adaptive"):
        raise SBeanError(f"Invalid schedule.kind: {sch['kind']!r}")
    _opt_req_num(sch["temp_start"], "schedule.temp_start", 0.0, 10_000.0, strict_lo=True)
    _opt_req_num(sch["temp_end"], "schedule.temp_end", 0.0, 10_000.0, strict_lo=True)
    _opt_req_num(sch["decay"], "schedule.decay", 0.0, 1.0, strict_lo=True)
    if "cooldown_expr" in sch:
        _opt_validate_expr(sch["cooldown_expr"], context="schedule.cooldown_expr")

    mem = _opt_req_keys(
        spec["memory"],
        frozenset({"momentum", "history_window", "covariance_adapt", "step_adapt_rate", "target_accept_rate"}),
        frozenset({"momentum", "history_window", "covariance_adapt", "step_adapt_rate", "target_accept_rate"}),
        "memory",
    )
    _opt_req_num(mem["momentum"], "memory.momentum", 0.0, 0.99)
    _opt_req_int(mem["history_window"], "memory.history_window", 1, 64)
    _opt_req_bool(mem["covariance_adapt"], "memory.covariance_adapt")
    _opt_req_num(mem["step_adapt_rate"], "memory.step_adapt_rate", 0.0, 0.5)
    _opt_req_num(mem["target_accept_rate"], "memory.target_accept_rate", 0.0, 1.0, strict_lo=True, strict_hi=True)

    div = _opt_req_keys(spec["diversity"], frozenset({"novelty_weight", "archive_bins"}), frozenset({"novelty_weight", "archive_bins"}), "diversity")
    _opt_req_num(div["novelty_weight"], "diversity.novelty_weight", 0.0, 1.0)
    _opt_req_int(div["archive_bins"], "diversity.archive_bins", 1, 64)

    sur = _opt_req_keys(spec["surrogate"], frozenset({"enabled", "blend_weight", "min_samples"}), frozenset({"enabled", "blend_weight", "min_samples"}), "surrogate")
    _opt_req_bool(sur["enabled"], "surrogate.enabled")
    _opt_req_num(sur["blend_weight"], "surrogate.blend_weight", 0.0, 1.0)
    _opt_req_int(sur["min_samples"], "surrogate.min_samples", 2, 64)

    exp_s = _opt_req_keys(spec["exploration_split"], frozenset({"explore_fraction", "exploit_fraction", "dynamic_shift"}), frozenset({"explore_fraction", "exploit_fraction", "dynamic_shift"}), "exploration_split")
    _opt_req_num(exp_s["explore_fraction"], "exploration_split.explore_fraction", 0.0, 1.0)
    _opt_req_num(exp_s["exploit_fraction"], "exploration_split.exploit_fraction", 0.0, 1.0)
    _opt_req_num(exp_s["dynamic_shift"], "exploration_split.dynamic_shift", -1.0, 1.0)

    rst = _opt_req_keys(spec["restart"], frozenset({"stale_steps", "keep_best"}), frozenset({"stale_steps", "keep_best"}), "restart")
    _opt_req_int(rst["stale_steps"], "restart.stale_steps", 1, 1000)
    _opt_req_bool(rst["keep_best"], "restart.keep_best")

    bs = _opt_req_keys(spec["budget_split"], frozenset({"warmup_fraction", "search_fraction", "refine_fraction"}), frozenset({"warmup_fraction", "search_fraction", "refine_fraction"}), "budget_split")
    _opt_req_num(bs["warmup_fraction"], "budget_split.warmup_fraction", 0.0, 1.0)
    _opt_req_num(bs["search_fraction"], "budget_split.search_fraction", 0.0, 1.0)
    _opt_req_num(bs["refine_fraction"], "budget_split.refine_fraction", 0.0, 1.0)

    sb = _opt_req_keys(spec["state_budget"], frozenset({"max_state_bytes", "max_history_entries"}), frozenset({"max_state_bytes", "max_history_entries"}), "state_budget")
    max_sb = _opt_req_int(sb["max_state_bytes"], "state_budget.max_state_bytes", 256, MAX_SBEAN_OPT_STATE_BYTES)
    max_he = _opt_req_int(sb["max_history_entries"], "state_budget.max_history_entries", 1, MAX_SBEAN_OPT_HISTORY_ENTRIES)

    if "expr_clauses" in spec:
        clauses = spec["expr_clauses"]
        if not isinstance(clauses, Mapping) or len(clauses) > 16:
            raise SBeanError("expr_clauses must be a block of <= 16 expressions")
        for ck, cv in clauses.items():
            if not isinstance(ck, str) or not _OPT_IDENT_RE.match(ck):
                raise SBeanError(f"Invalid expr_clauses key: {ck!r}")
            _opt_validate_expr(cv, context=f"expr_clauses.{ck}")

    return {
        "max_bytes": MAX_SBEAN_OPT_BYTES,
        "max_lines": MAX_SBEAN_OPT_LINES,
        "max_state_bytes": max_sb,
        "max_history_entries": max_he,
        "population_size": pop_size,
    }


def _fmt_opt_scalar(val: Any) -> str:
    if isinstance(val, bool):
        return "true" if val else "false"
    if isinstance(val, int):
        return str(val)
    if isinstance(val, float):
        s = repr(round(val, 6)) if math.isfinite(val) else "0.0"
        return s
    if isinstance(val, str):
        if _OPT_IDENT_RE.match(val) and not any(c in val for c in " \t\n;{}()+-*/"):
            return val
        esc = val.replace("\\", "\\\\").replace('"', '\\"')
        return f'"{esc}"'
    raise SBeanError(f"Unsupported scalar in .sbean opt: {type(val).__name__}")


def _fmt_opt_block(mapping: Mapping[str, Any], indent: int, key_order: Sequence[str] | None = None) -> list[str]:
    pad = "  " * indent
    lines: list[str] = []
    keys = [k for k in key_order if k in mapping] if key_order else []
    for k in sorted(mapping.keys()):
        if k not in keys:
            keys.append(k)
    for k in keys:
        v = mapping[k]
        if isinstance(v, Mapping):
            lines.append(f"{pad}{k} {{")
            lines.extend(_fmt_opt_block(v, indent + 1))
            lines.append(f"{pad}}}")
        else:
            lines.append(f"{pad}{k} {_fmt_opt_scalar(v)};")
    return lines


def format_sbean_opt_body(name: str, spec: Mapping[str, Any]) -> str:
    """Format a validated `#@kind opt` body into canonical `.sbean` v2 syntax."""
    if not _OPT_IDENT_RE.match(name):
        raise SBeanError(f"Invalid opt name: {name!r}")
    _validate_opt_spec(spec)
    lines = [f"opt {name} {{"]
    lines.extend(_fmt_opt_block(spec, 1, _OPT_SECTION_ORDER))
    lines.append("}")
    return "\n".join(lines) + "\n"


def parse_sbean_opt(raw_or_doc: str | bytes | SBeanDocument) -> tuple[str, dict[str, Any]]:
    """Parse and validate a `#@sbean version=2` / `#@kind opt` body into `(name, spec)`."""
    doc = raw_or_doc if isinstance(raw_or_doc, SBeanDocument) else parse_sbean(raw_or_doc)
    if doc.header.version != SBEAN_V2_VERSION or doc.header.kind != "opt":
        raise SBeanError(
            f"Expected .sbean version=2 #@kind opt, got version={doc.header.version} kind={doc.header.kind!r}",
            line=2,
            col=1,
            rejection_category="wrong_profile_kind",
        )
    if not _OPT_RACE_ID_RE.match(doc.header.race):
        raise SBeanError(
            f"Invalid #@race {doc.header.race!r} for #@kind opt",
            line=3,
            col=1,
            rejection_category="wrong_profile_kind",
        )
    if _OPT_FORBIDDEN_RE.search(doc.body):
        raise SBeanError("Forbidden token rejected in .sbean opt body")
    tokens = _opt_tokenize(doc.body)
    if len(tokens) < 4 or tokens[0] != ("ID", "opt") or tokens[1][0] != "ID" or tokens[2] != ("SYM", "{"):
        raise SBeanError("Expected 'opt <name> { ... }' body in .sbean opt document")
    name = tokens[1][1]
    if not _OPT_IDENT_RE.match(name):
        raise SBeanError(f"Invalid opt identifier {name!r}")
    spec, next_pos = _parse_opt_block(tokens, 3, 1)
    if next_pos != len(tokens):
        raise SBeanError("Unexpected trailing tokens after closing '}' in .sbean opt document")
    _validate_opt_spec(spec)
    return name, spec


def _validate_opt_kind(doc: SBeanDocument) -> SBeanValidationResult:
    name, spec = parse_sbean_opt(doc)
    bounds = _validate_opt_spec(spec)
    _, canon_sha = canonicalize_sbean(doc)
    return SBeanValidationResult(
        valid=True,
        kind=doc.header.kind,
        race=doc.header.race,
        spec_version=doc.header.spec_version,
        parent=doc.header.parent,
        sha256=canon_sha,
        bean_lang_checked=False,
        ast_node_count=len(spec),
        max_depth=MAX_SBEAN_OPT_DEPTH,
        stage_count=None,
        has_bwd_dag=None,
        proof_verified=False,
        compilation_is_proof=False,
        reason=(
            f"Valid .sbean v2 (opt:{name}) profile — empirical optimizer only "
            "(NOT eligible for Lean algorithm records)"
        ),
        header=doc.header.to_dict(),
        resource_analysis={"within_limits": True, "violations": [], "bounds": bounds},
        version=doc.header.version,
        case=None,
        canonical_sbean_sha256=canon_sha,
    )


def validate_sbean(
    raw: str | bytes,
    *,
    limits: Mapping[str, Any] | None = None,
    contracts_path: Path | None = None,
    open_races_path: Path | None = None,
) -> SBeanValidationResult:
    """Parse and run static safety, authoritative contract, positive allowlist, and resource gates."""
    doc = parse_sbean(raw)
    if doc.header.kind == "opt":
        if not _OPT_RACE_ID_RE.match(doc.header.race):
            raise SBeanError(
                f"Race {doc.header.race!r} does not accept #@kind opt",
                line=2,
                col=1,
                rejection_category="wrong_profile_kind",
            )
        return _validate_opt_kind(doc)
    if _OPT_RACE_ID_RE.match(doc.header.race):
        raise SBeanError(
            f"Optimizer race {doc.header.race!r} requires #@kind opt, got #@kind {doc.header.kind!r}",
            line=2,
            col=1,
            rejection_category="wrong_profile_kind",
        )
    contract = _get_contract_for_race(
        doc.header.race,
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )
    accepted_raw = contract.get("accepted_kinds")
    if not isinstance(accepted_raw, (list, tuple)) or not all(isinstance(k, str) for k in accepted_raw):
        raise SBeanError(
            f"Contract for {doc.header.race!r} has invalid accepted_kinds={accepted_raw!r}; failing closed"
        )
    accepted_kinds = list(accepted_raw)
    if doc.header.kind == "bound" and "bound" not in accepted_kinds:
        raise SBeanError(
            f"Race {doc.header.race!r} lower-bound verifier is disabled_pending_reviewed_verifier "
            f"(accepted_kinds={accepted_kinds})",
            line=2,
            col=1,
            rejection_category="lower_bound_verifier_disabled",
        )
    if doc.header.kind not in accepted_kinds:
        raise SBeanError(
            f"Race {doc.header.race!r} does not accept #@kind {doc.header.kind!r}; "
            f"accepted_kinds={accepted_kinds}",
            line=2,
            col=1,
        )
    eff_limits = _resolve_limits(
        doc.header.race,
        limits,
        include_contract_case_dims=(doc.header.kind == "cbean"),
        contracts_path=contracts_path,
        open_races_path=open_races_path,
    )
    if doc.header.kind == "alg":
        return _validate_alg_kind(
            doc,
            eff_limits,
            contracts_path=contracts_path,
            open_races_path=open_races_path,
        )
    if doc.header.kind == "bound":
        return _validate_bound_kind(
            doc,
            eff_limits,
            contracts_path=contracts_path,
            open_races_path=open_races_path,
        )
    if doc.header.kind == "bean":
        return _validate_bean_kind(doc, eff_limits)
    return _validate_cbean_kind(doc, contract, eff_limits)


def canonical_sbean_sha256(raw_or_doc: str | bytes | SBeanDocument) -> str:
    """Return canonical SHA-256 digest of a parsed or raw `.sbean` v1/v2 document."""
    _, digest = canonicalize_sbean(raw_or_doc)
    return digest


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
    if doc.header.kind in ("alg", "bound", "opt"):
        return {
            "status": "failed",
            "verified": False,
            "downgraded": False,
            "strict_mode": "not_applicable",
            "proof_verified": False,
            "compilation_is_proof": False,
            "sbean_valid": False,
            "sbean_kind": doc.header.kind,
            "sbean_sha256": doc.sha256,
            "bean_version": None,
            "beanc_installed": False,
            "observed_lean_version": None,
            "pinned_lean_version": None,
            "lean_version_mismatch": False,
            "lean_workspace_present": False,
            "rejection_category": "wrong_profile_kind",
            "reason": f"verify_sbean_strict only supports #@kind bean/cbean, not #@kind {doc.header.kind!r}.",
        }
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
            raw = sys.stdin.buffer.read(MAX_SBEAN_V2_BYTES + 1)
        else:
            target_path = Path(args.target)
            with target_path.open("rb") as fh:
                raw = fh.read(MAX_SBEAN_V2_BYTES + 1)
        result = validate_sbean(raw)
        sys.stdout.write(json.dumps(result.to_dict(), indent=2, sort_keys=True) + "\n")
        return 0
    except (OSError, SBeanError) as exc:
        err = {
            "valid": False,
            "proof_verified": False,
            "compilation_is_proof": False,
            "rejection_category": getattr(exc, "rejection_category", "invalid_syntax"),
            "reason": str(exc),
        }
        sys.stdout.write(json.dumps(err, indent=2, sort_keys=True) + "\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
