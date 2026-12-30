# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Declarative generalisable algorithm validator and bounded evaluator (`rtz-gen-algo-v1`).

Security & scientific contract:
- Pure Python stdlib ONLY.
- ZERO arbitrary contributor code execution: zero `eval`, `exec`, `import`,
  filesystem, network, host hooks, or external binaries.
- Submissions are declarative, terminating, parameterised algorithm specifications
  wrapped in safe `.obean` v1 (`#@obean version=1`, `#@kind gen_algo`) or
  `.sbean` v2 (`#@sbean version=2`, `#@kind gen_algo`) header envelopes with
  explicit positive allowlists per track (`GEN01`..`GEN05`).
- Explicit anti-memorisation checks reject lookup tables keyed by instance ID,
  hash, seed, or integer index, reject oversized constant tables, and enforce
  descriptor complexity strictly smaller than the target instance set description.
- Explicit bounded execution tracks `gen_ops` (deterministic generation cost),
  `memory_items`, and `output_bytes`, failing closed on budget exhaustion.
- Honest scope labels are enforced everywhere:
  - `proof_scope`: `"empirical_sampled_generalisation"` (NEVER universal proof!)
  - `autonomous_production_optimiser_promotion`: `"disabled_by_policy"`
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
import json
import math
import re
from typing import Any, Mapping, Sequence

GEN_ALGO_SCHEMA_VERSION = "rtz-gen-algo-v1"
PROOF_SCOPE_EMPIRICAL = "empirical_sampled_generalisation"
AUTONOMOUS_PROMOTION_POLICY = "disabled_by_policy"
SUPPORTED_TRACK_IDS: tuple[str, ...] = ("GEN01", "GEN02", "GEN03", "GEN04", "GEN05")
PILOT_TRACK_IDS: tuple[str, ...] = ("GEN06",)
ALL_TRACK_IDS: tuple[str, ...] = SUPPORTED_TRACK_IDS + PILOT_TRACK_IDS

# Hard structural ceilings on declarative generator submissions.
MAX_GEN_ALGO_BYTES = 16_384
MAX_GEN_ALGO_LINES = 256
MAX_GEN_ALGO_DEPTH = 10
MAX_LIST_LEN = 32
MAX_STRING_LEN = 128
MAX_DICT_KEYS = 16
MAX_TOTAL_SCALARS = 48
MAX_AST_EXPR_LEN = 160
MAX_AST_EXPR_NODES = 32
MAX_COMPLEXITY_RATIO = 0.999999  # strictly smaller than instance set bytes

# Hard default runtime budgets for bounded deterministic generation.
DEFAULT_MAX_STEPS = 250_000
DEFAULT_MAX_MEMORY_ITEMS = 65_536
DEFAULT_MAX_OUTPUT_BYTES = 262_144

_UTF8_BOM = b"\xef\xbb\xbf"
_HEADER_LINE_RE = re.compile(r"^#@([a-z_]+)\s+(.+?)\s*$")
_IDENT_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_HEX_LIKE_KEY_RE = re.compile(r"^(?:0x)?[0-9a-fA-F]{12,}$")
_INT_KEY_RE = re.compile(r"^-?[0-9]+$")
_INSTANCE_ID_KEY_RE = re.compile(
    r"^(?:gen0[1-6][-_]|case[-_]|inst[-_]|instance[-_]|seed[-_]|hash[-_]|task[-_])",
    re.IGNORECASE,
)

_FORBIDDEN_TEXT_RE = re.compile(
    r"(?:\b(?:exec|eval|import|open|subprocess|socket|callback|hook|oracle|assume|extern|"
    r"evaluator_source|hidden_optima|hidden_seed|revealed_seed|getattr|setattr|delattr|"
    r"compile|globals|locals|builtins|lambda|class|def|__import__)\b|"
    r"(?:https?|file|ftp|ssh|git|data|javascript)://|\.\.|__|"
    r"(?<![A-Za-z0-9_])(?:NaN|-?Infinity)(?![A-Za-z0-9_]))",
    re.IGNORECASE,
)

# Explicit anti-memorisation key deny-list (defense in depth on top of positive allowlist).
_MEMORISATION_KEY_DENYLIST: frozenset[str] = frozenset(
    {
        "instance",
        "instances",
        "instance_id",
        "instance_ids",
        "case_id",
        "seed",
        "seeds",
        "hash",
        "hashes",
        "sha256",
        "digest",
        "lookup",
        "lookup_table",
        "lut",
        "rom",
        "table",
        "memo_table",
        "cache",
        "answers",
        "solutions",
        "precomputed",
        "override",
        "overrides",
        "mapping",
        "by_id",
        "by_seed",
        "by_hash",
        "by_case",
        "per_instance",
        "hardcoded",
    }
)

_ALLOWED_TOP_SPEC_KEYS: frozenset[str] = frozenset(
    {"schema_version", "track_id", "algorithm_id", "description", "strategy"}
)
_REQUIRED_TOP_SPEC_KEYS: frozenset[str] = frozenset(
    {"schema_version", "track_id", "algorithm_id", "strategy"}
)

# Safe arithmetic expression functions with exact (min_arity, max_arity) bounds.
_EXPR_FUNC_ARITY: dict[str, tuple[int, int]] = {
    "min": (2, 4),
    "max": (2, 4),
    "abs": (1, 1),
    "sqrt": (1, 1),
    "log": (1, 1),
    "floor": (1, 1),
    "ceil": (1, 1),
    "clamp": (3, 3),
}


def _safe_expr_func(name: str, args: Sequence[float]) -> float:
    if name == "min":
        return min(args)
    if name == "max":
        return max(args)
    if name == "abs":
        return abs(args[0])
    if name == "sqrt":
        return math.sqrt(max(0.0, args[0]))
    if name == "log":
        return math.log(max(1e-12, args[0]))
    if name == "floor":
        return float(math.floor(max(-1e12, min(1e12, args[0]))))
    if name == "ceil":
        return float(math.ceil(max(-1e12, min(1e12, args[0]))))
    if name == "clamp":
        x, lo, hi = args[0], args[1], args[2]
        if lo > hi:
            lo, hi = hi, lo
        return min(hi, max(lo, x))
    raise GeneralisationError(f"Unsupported expression function: {name!r}")


# Track-specific expression variables (strict positive allowlist).
TRACK_EXPR_VARS: dict[str, frozenset[str]] = {
    "GEN01": frozenset(
        {"d0", "d1", "d2", "cost", "span", "left_span", "right_span", "min_outer", "max_outer", "ratio", "n"}
    ),
    "GEN02": frozenset(
        {
            "size",
            "in_deg",
            "out_deg",
            "rem_deg",
            "ready_preds",
            "depth",
            "height",
            "live_bytes",
            "free_bytes",
            "sram_cap",
            "is_output",
            "n",
        }
    ),
    "GEN03": frozenset(
        {"freq", "saved", "is_same_sign", "row_span", "deg_a", "deg_b", "num_rows", "num_vars"}
    ),
    "GEN04": frozenset(
        {"bq", "bk", "seq_len", "head_dim", "window", "sram_budget", "overhead", "waste_est", "causal"}
    ),
    "GEN05": frozenset({"width", "top_k", "stage", "gap", "i", "j"}),
    "GEN06": frozenset({"in_deg", "out_deg", "deg", "markowitz", "fill_added", "elim_step", "remaining", "n"}),
}

# Positive strategy allowlist per track.
TRACK_ALLOWED_STRATEGIES: dict[str, frozenset[str]] = {
    "GEN01": frozenset(
        {"left_to_right", "right_to_left", "greedy_min_dim", "greedy_min_cost", "memo_dp", "recursive_split"}
    ),
    "GEN02": frozenset({"topo_naive", "priority_lru", "weighted_priority", "critical_path"}),
    "GEN03": frozenset({"naive_row_by_row", "cse_greedy", "cse_beam", "cse_grouped"}),
    "GEN04": frozenset({"fixed_tile", "adaptive_max_tile", "diagonal_split", "dp_q_partition"}),
    "GEN05": frozenset(
        {"bubble_full", "selection_topk", "odd_even_merge", "bitonic_topk", "pairwise_tournament", "insertion_topk"}
    ),
    "GEN06": frozenset(
        {"min_markowitz", "min_fill", "min_degree", "forward_order", "reverse_order", "weighted_priority"}
    ),
}


class GeneralisationError(ValueError):
    """Raised when a declarative generalisation submission fails validation or safety checks."""

    def __init__(self, message: str, *, rejection_category: str = "invalid_submission") -> None:
        self.rejection_category = rejection_category
        super().__init__(message)


class BudgetExceededError(GeneralisationError):
    """Raised when bounded generation exceeds step, memory, or output-byte limits."""

    def __init__(self, message: str, *, rejection_category: str = "budget_exceeded") -> None:
        super().__init__(message, rejection_category=rejection_category)


def canonical_json_bytes(obj: Any) -> bytes:
    """Serialize JSON canonically with sorted keys, compact separators, and strict finite numbers."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode(
        "utf-8"
    )


def sha256_hex(data: bytes | str) -> str:
    """Return lowercase 64-hex SHA-256 digest."""
    raw = data.encode("utf-8") if isinstance(data, str) else data
    return hashlib.sha256(raw).hexdigest()


@dataclass(frozen=True)
class GenAlgoHeader:
    """Validated `#@obean` v1 or `#@sbean` v2 envelope header for `rtz-gen-algo-v1`."""

    envelope_format: str  # "obean" | "sbean"
    envelope_version: int
    kind: str  # "gen_algo"
    schema: str  # "rtz-gen-algo-v1"
    track: str
    name: str
    parent: str | None
    capabilities: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "envelope_format": self.envelope_format,
            "envelope_version": self.envelope_version,
            "kind": self.kind,
            "schema": self.schema,
            "track": self.track,
            "name": self.name,
            "parent": self.parent,
            "capabilities": self.capabilities,
        }


@dataclass(frozen=True)
class GenAlgoProgram:
    """Parsed, validated, immutable declarative generalisable algorithm."""

    header: GenAlgoHeader
    spec: dict[str, Any]
    canonical_text: str
    descriptor_bytes: int
    param_scalar_count: int
    sha256: str
    proof_scope: str = PROOF_SCOPE_EMPIRICAL
    autonomous_production_optimiser_promotion: str = AUTONOMOUS_PROMOTION_POLICY

    @property
    def track_id(self) -> str:
        return self.header.track

    @property
    def algorithm_id(self) -> str:
        return str(self.spec["algorithm_id"])

    @property
    def strategy(self) -> dict[str, Any]:
        return self.spec["strategy"]

    def to_summary_dict(self) -> dict[str, Any]:
        return {
            "schema_version": GEN_ALGO_SCHEMA_VERSION,
            "track_id": self.track_id,
            "algorithm_id": self.algorithm_id,
            "strategy_kind": self.strategy["kind"],
            "header": self.header.to_dict(),
            "descriptor_bytes": self.descriptor_bytes,
            "param_scalar_count": self.param_scalar_count,
            "sha256": self.sha256,
            "proof_scope": self.proof_scope,
            "autonomous_production_optimiser_promotion": self.autonomous_production_optimiser_promotion,
        }


@dataclass
class ExecutionBudget:
    """Deterministic step, memory, and output-byte accounting for generator execution."""

    max_steps: int = DEFAULT_MAX_STEPS
    max_memory_items: int = DEFAULT_MAX_MEMORY_ITEMS
    max_output_bytes: int = DEFAULT_MAX_OUTPUT_BYTES
    gen_ops: int = 0
    peak_memory_items: int = 0

    def charge(self, ops: int = 1) -> None:
        if ops < 0:
            raise BudgetExceededError("Negative op charge is forbidden.")
        self.gen_ops += ops
        if self.gen_ops > self.max_steps:
            raise BudgetExceededError(
                f"Generation step budget exceeded ({self.gen_ops} > {self.max_steps}).",
                rejection_category="step_budget_exceeded",
            )

    def note_memory(self, items: int) -> None:
        if items > self.peak_memory_items:
            self.peak_memory_items = items
        if items > self.max_memory_items:
            raise BudgetExceededError(
                f"Generation memory budget exceeded ({items} > {self.max_memory_items} items).",
                rejection_category="memory_budget_exceeded",
            )

    def check_output(self, payload: Any) -> int:
        size = len(canonical_json_bytes(payload))
        if size > self.max_output_bytes:
            raise BudgetExceededError(
                f"Generated solution output exceeds byte limit ({size} > {self.max_output_bytes}).",
                rejection_category="output_budget_exceeded",
            )
        return size


@dataclass(frozen=True)
class GeneratedSolution:
    """Result of executing a declarative generator on one problem instance."""

    track_id: str
    instance_id: str
    solution: dict[str, Any]
    gen_ops: int
    peak_memory_items: int
    output_bytes: int
    solution_sha256: str


# ---------------------------------------------------------------------------
# Strict JSON parsing & anti-memorisation checks
# ---------------------------------------------------------------------------


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise GeneralisationError(
                f"Duplicate JSON key rejected: {key!r}",
                rejection_category="duplicate_json_key",
            )
        out[key] = val
    return out


def _reject_non_finite(token: str) -> Any:
    raise GeneralisationError(
        f"Non-finite JSON constant rejected: {token!r}",
        rejection_category="non_finite_constant",
    )


def _check_json_structure_and_anti_memo(obj: Any, *, depth: int = 0, path: str = "$") -> int:
    """Enforce JSON depth, container bounds, and strict anti-memorisation rules.

    Returns total scalar leaf count.
    """
    if depth > MAX_GEN_ALGO_DEPTH:
        raise GeneralisationError(
            f"JSON depth exceeds {MAX_GEN_ALGO_DEPTH} at {path}.",
            rejection_category="depth_exceeded",
        )
    if isinstance(obj, dict):
        if len(obj) > MAX_DICT_KEYS:
            raise GeneralisationError(
                f"Object at {path} exceeds {MAX_DICT_KEYS} keys ({len(obj)}).",
                rejection_category="memorisation_table_rejected",
            )
        total = 0
        for k, v in obj.items():
            if not isinstance(k, str):
                raise GeneralisationError(f"Non-string key at {path}.")
            kl = k.lower()
            if kl in _MEMORISATION_KEY_DENYLIST:
                raise GeneralisationError(
                    f"Memorisation/lookup key rejected at {path}.{k}",
                    rejection_category="memorisation_key_rejected",
                )
            if _INT_KEY_RE.match(k):
                raise GeneralisationError(
                    f"Integer-indexed lookup key rejected at {path}.{k}",
                    rejection_category="memorisation_key_rejected",
                )
            if _HEX_LIKE_KEY_RE.match(k):
                raise GeneralisationError(
                    f"Hash/digest-like lookup key rejected at {path}.{k}",
                    rejection_category="memorisation_key_rejected",
                )
            if _INSTANCE_ID_KEY_RE.match(k):
                raise GeneralisationError(
                    f"Instance-specific lookup key rejected at {path}.{k}",
                    rejection_category="memorisation_key_rejected",
                )
            total += _check_json_structure_and_anti_memo(v, depth=depth + 1, path=f"{path}.{k}")
        return total
    if isinstance(obj, list):
        if len(obj) > MAX_LIST_LEN:
            raise GeneralisationError(
                f"Constant list at {path} exceeds {MAX_LIST_LEN} entries ({len(obj)}).",
                rejection_category="memorisation_table_rejected",
            )
        total = 0
        for i, v in enumerate(obj):
            total += _check_json_structure_and_anti_memo(v, depth=depth + 1, path=f"{path}[{i}]")
        return total
    if isinstance(obj, str):
        if len(obj) > MAX_STRING_LEN:
            raise GeneralisationError(
                f"String at {path} exceeds {MAX_STRING_LEN} chars.",
                rejection_category="constant_size_exceeded",
            )
        return 1
    if isinstance(obj, bool) or obj is None:
        return 1
    if isinstance(obj, (int, float)):
        if not math.isfinite(float(obj)):
            raise GeneralisationError(
                f"Non-finite number at {path}.",
                rejection_category="non_finite_constant",
            )
        return 1
    raise GeneralisationError(f"Unsupported value type at {path}: {type(obj).__name__}.")


def _req_keys(
    obj: Any, allowed: frozenset[str], required: frozenset[str], ctx: str
) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping):
        raise GeneralisationError(f"{ctx} must be an object.")
    keys = set(obj.keys())
    unknown = sorted(keys - allowed)
    if unknown:
        raise GeneralisationError(f"Unknown key(s) in {ctx}: {unknown}", rejection_category="unknown_key")
    missing = sorted(required - keys)
    if missing:
        raise GeneralisationError(f"Missing key(s) in {ctx}: {missing}", rejection_category="missing_key")
    return obj


def _req_int(v: Any, name: str, lo: int, hi: int) -> int:
    if isinstance(v, bool) or not isinstance(v, int):
        raise GeneralisationError(f"{name} must be an integer.")
    if v < lo or v > hi:
        raise GeneralisationError(f"{name}={v} out of bounds [{lo}, {hi}].")
    return v


def _req_opt_int(v: Any, name: str, lo: int, hi: int) -> int | None:
    if v is None:
        return None
    return _req_int(v, name, lo, hi)


def _req_num(v: Any, name: str, lo: float, hi: float) -> float:
    if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(float(v)):
        raise GeneralisationError(f"{name} must be a finite number.")
    fv = float(v)
    if fv < lo or fv > hi:
        raise GeneralisationError(f"{name}={fv} out of bounds [{lo}, {hi}].")
    return fv


def _req_bool(v: Any, name: str) -> bool:
    if not isinstance(v, bool):
        raise GeneralisationError(f"{name} must be a boolean.")
    return v


def _req_enum(v: Any, name: str, allowed: frozenset[str]) -> str:
    if not isinstance(v, str) or v not in allowed:
        raise GeneralisationError(f"{name}={v!r} not in allowed set {sorted(allowed)}.")
    return v


def _req_int_list(v: Any, name: str, *, min_len: int, max_len: int, lo: int, hi: int) -> list[int]:
    if not isinstance(v, list):
        raise GeneralisationError(f"{name} must be a list of integers.")
    if not (min_len <= len(v) <= max_len):
        raise GeneralisationError(f"{name} length {len(v)} out of bounds [{min_len}, {max_len}].")
    return [_req_int(x, f"{name}[{i}]", lo, hi) for i, x in enumerate(v)]


def _req_num_list(v: Any, name: str, *, exact_len: int, lo: float, hi: float) -> list[float]:
    if not isinstance(v, list) or len(v) != exact_len:
        raise GeneralisationError(f"{name} must be a list of exactly {exact_len} numbers.")
    return [_req_num(x, f"{name}[{i}]", lo, hi) for i, x in enumerate(v)]


# ---------------------------------------------------------------------------
# Safe pure-arithmetic expression parser & bounded AST evaluator
# ---------------------------------------------------------------------------


def validate_safe_expr(expr: str, *, track_id: str, context: str) -> ast.Expression:
    """Parse and validate a pure arithmetic priority expression with static arity checks."""
    if not isinstance(expr, str) or not expr.strip():
        raise GeneralisationError(f"{context} must be a non-empty string.")
    if len(expr) > MAX_AST_EXPR_LEN:
        raise GeneralisationError(f"{context} length exceeds {MAX_AST_EXPR_LEN}.")
    if _FORBIDDEN_TEXT_RE.search(expr):
        raise GeneralisationError(f"Forbidden token in {context}.", rejection_category="forbidden_token")
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError as exc:
        raise GeneralisationError(f"Invalid expression syntax in {context}: {exc}") from exc

    allowed_vars = TRACK_EXPR_VARS[track_id]
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if node_count > MAX_AST_EXPR_NODES:
            raise GeneralisationError(
                f"{context} exceeds {MAX_AST_EXPR_NODES} AST nodes.",
                rejection_category="ast_complexity_exceeded",
            )
        if isinstance(
            node,
            (
                ast.Expression,
                ast.Load,
                ast.Add,
                ast.Sub,
                ast.Mult,
                ast.Div,
                ast.Pow,
                ast.UAdd,
                ast.USub,
            ),
        ):
            continue
        if isinstance(node, ast.BinOp):
            if not isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.Pow)):
                raise GeneralisationError(
                    f"Disallowed binary op in {context}: {type(node.op).__name__}",
                    rejection_category="forbidden_ast_node",
                )
            continue
        if isinstance(node, ast.UnaryOp):
            if not isinstance(node.op, (ast.UAdd, ast.USub)):
                raise GeneralisationError(
                    f"Disallowed unary op in {context}: {type(node.op).__name__}",
                    rejection_category="forbidden_ast_node",
                )
            continue
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
                raise GeneralisationError(
                    f"Disallowed constant type in {context}: {type(node.value).__name__}",
                    rejection_category="forbidden_ast_node",
                )
            if not math.isfinite(float(node.value)):
                raise GeneralisationError(f"Non-finite constant in {context}.")
            continue
        if isinstance(node, ast.Name):
            if node.id not in allowed_vars and node.id not in _EXPR_FUNC_ARITY:
                raise GeneralisationError(
                    f"Disallowed identifier {node.id!r} in {context} for {track_id}.",
                    rejection_category="forbidden_identifier",
                )
            continue
        if isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name) or node.func.id not in _EXPR_FUNC_ARITY:
                raise GeneralisationError(
                    f"Disallowed call in {context}.",
                    rejection_category="forbidden_ast_node",
                )
            if node.keywords:
                raise GeneralisationError(
                    f"Keyword arguments disallowed in {context}.",
                    rejection_category="forbidden_ast_node",
                )
            min_a, max_a = _EXPR_FUNC_ARITY[node.func.id]
            if not (min_a <= len(node.args) <= max_a):
                raise GeneralisationError(
                    f"Function {node.func.id} in {context} expects {min_a}..{max_a} args, got {len(node.args)}.",
                    rejection_category="invalid_arity",
                )
            continue
        raise GeneralisationError(
            f"Disallowed AST node {type(node).__name__} in {context}.",
            rejection_category="forbidden_ast_node",
        )
    return tree


def _eval_safe_expr(tree: ast.Expression, env: Mapping[str, float], budget: ExecutionBudget) -> float:
    def _eval(node: ast.AST) -> float:
        budget.charge(1)
        if isinstance(node, ast.Expression):
            return _eval(node.body)
        if isinstance(node, ast.Constant):
            return float(node.value)  # type: ignore[arg-type]
        if isinstance(node, ast.Name):
            return float(env.get(node.id, 0.0))
        if isinstance(node, ast.UnaryOp):
            v = _eval(node.operand)
            return v if isinstance(node.op, ast.UAdd) else -v
        if isinstance(node, ast.BinOp):
            a, b = _eval(node.left), _eval(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if isinstance(node.op, ast.Div):
                denom = b if abs(b) > 1e-12 else (1e-12 if b >= 0.0 else -1e-12)
                return a / denom
            if isinstance(node.op, ast.Pow):
                bc = max(-4.0, min(4.0, b))
                if a < 0.0 and not bc.is_integer():
                    return math.pow(0.0, max(1e-6, abs(bc)))
                ac = max(-1e3, min(1e3, a))
                if ac == 0.0 and bc < 0.0:
                    return 0.0
                return math.pow(ac, bc)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            args = [_eval(arg) for arg in node.args]
            return _safe_expr_func(node.func.id, args)
        return 0.0

    val = _eval(tree)
    return val if math.isfinite(val) else 0.0


# ---------------------------------------------------------------------------
# Strategy validation per track (strict positive allowlist)
# ---------------------------------------------------------------------------


def _validate_strategy(track_id: str, strategy: Any) -> dict[str, Any]:
    if not isinstance(strategy, Mapping):
        raise GeneralisationError("strategy must be an object.")
    kind = strategy.get("kind")
    if not isinstance(kind, str) or kind not in TRACK_ALLOWED_STRATEGIES[track_id]:
        raise GeneralisationError(
            f"Strategy kind {kind!r} not allowed for {track_id}; allowed={sorted(TRACK_ALLOWED_STRATEGIES[track_id])}.",
            rejection_category="disallowed_strategy_kind",
        )

    if track_id == "GEN01":
        if kind in ("left_to_right", "right_to_left"):
            _req_keys(strategy, frozenset({"kind"}), frozenset({"kind"}), "strategy")
            return {"kind": kind}
        if kind in ("greedy_min_dim", "greedy_min_cost"):
            _req_keys(strategy, frozenset({"kind", "score_expr", "tie_break"}), frozenset({"kind"}), "strategy")
            out: dict[str, Any] = {"kind": kind}
            if "score_expr" in strategy and strategy["score_expr"] is not None:
                validate_safe_expr(strategy["score_expr"], track_id=track_id, context="strategy.score_expr")
                out["score_expr"] = strategy["score_expr"]
            if "tie_break" in strategy:
                out["tie_break"] = _req_enum(strategy["tie_break"], "tie_break", frozenset({"left", "right"}))
            return out
        if kind == "memo_dp":
            _req_keys(strategy, frozenset({"kind", "tie_break", "band_width"}), frozenset({"kind"}), "strategy")
            out = {
                "kind": kind,
                "tie_break": _req_enum(
                    strategy.get("tie_break", "left"),
                    "tie_break",
                    frozenset({"left", "right", "balanced"}),
                ),
                "band_width": _req_opt_int(strategy.get("band_width"), "band_width", 1, 64),
            }
            return out
        if kind == "recursive_split":
            _req_keys(
                strategy,
                frozenset({"kind", "score_expr", "lookahead"}),
                frozenset({"kind", "score_expr"}),
                "strategy",
            )
            validate_safe_expr(strategy["score_expr"], track_id=track_id, context="strategy.score_expr")
            return {
                "kind": kind,
                "score_expr": strategy["score_expr"],
                "lookahead": _req_int(strategy.get("lookahead", 0), "lookahead", 0, 2),
            }

    if track_id == "GEN02":
        evict_allowed = frozenset({"lru", "belady_furthest", "largest", "lowest_use", "remat_cheap"})
        if kind == "topo_naive":
            _req_keys(strategy, frozenset({"kind"}), frozenset({"kind"}), "strategy")
            return {"kind": kind}
        if kind == "priority_lru":
            _req_keys(
                strategy,
                frozenset({"kind", "evict_policy", "score_expr", "eager_store", "allow_remat"}),
                frozenset({"kind"}),
                "strategy",
            )
            out = {
                "kind": kind,
                "evict_policy": _req_enum(strategy.get("evict_policy", "lru"), "evict_policy", evict_allowed),
                "eager_store": _req_bool(strategy.get("eager_store", False), "eager_store"),
                "allow_remat": _req_bool(strategy.get("allow_remat", False), "allow_remat"),
            }
            if "score_expr" in strategy and strategy["score_expr"] is not None:
                validate_safe_expr(strategy["score_expr"], track_id=track_id, context="strategy.score_expr")
                out["score_expr"] = strategy["score_expr"]
            return out
        if kind == "weighted_priority":
            _req_keys(
                strategy,
                frozenset({"kind", "weights", "evict_policy", "eager_store", "allow_remat"}),
                frozenset({"kind", "weights"}),
                "strategy",
            )
            return {
                "kind": kind,
                "weights": _req_num_list(strategy["weights"], "weights", exact_len=7, lo=-100.0, hi=100.0),
                "evict_policy": _req_enum(
                    strategy.get("evict_policy", "belady_furthest"), "evict_policy", evict_allowed
                ),
                "eager_store": _req_bool(strategy.get("eager_store", False), "eager_store"),
                "allow_remat": _req_bool(strategy.get("allow_remat", False), "allow_remat"),
            }
        if kind == "critical_path":
            _req_keys(
                strategy,
                frozenset({"kind", "height_weight", "free_weight", "evict_policy", "eager_store", "allow_remat"}),
                frozenset({"kind"}),
                "strategy",
            )
            return {
                "kind": kind,
                "height_weight": _req_num(strategy.get("height_weight", 1.0), "height_weight", -100.0, 100.0),
                "free_weight": _req_num(strategy.get("free_weight", 0.5), "free_weight", -100.0, 100.0),
                "evict_policy": _req_enum(
                    strategy.get("evict_policy", "belady_furthest"), "evict_policy", evict_allowed
                ),
                "eager_store": _req_bool(strategy.get("eager_store", False), "eager_store"),
                "allow_remat": _req_bool(strategy.get("allow_remat", False), "allow_remat"),
            }

    if track_id == "GEN03":
        pair_policies = frozenset({"most_frequent", "first_frequent", "balanced_freq", "weighted_expr"})
        if kind == "naive_row_by_row":
            _req_keys(strategy, frozenset({"kind"}), frozenset({"kind"}), "strategy")
            return {"kind": kind}
        if kind == "cse_greedy":
            _req_keys(
                strategy,
                frozenset({"kind", "pair_policy", "score_expr", "max_rounds", "allow_negation_sharing"}),
                frozenset({"kind"}),
                "strategy",
            )
            pp = _req_enum(strategy.get("pair_policy", "most_frequent"), "pair_policy", pair_policies)
            out = {
                "kind": kind,
                "pair_policy": pp,
                "max_rounds": _req_int(strategy.get("max_rounds", 64), "max_rounds", 0, 256),
                "allow_negation_sharing": _req_bool(
                    strategy.get("allow_negation_sharing", False), "allow_negation_sharing"
                ),
            }
            if pp == "weighted_expr":
                if "score_expr" not in strategy or strategy["score_expr"] is None:
                    raise GeneralisationError("weighted_expr requires score_expr.")
                validate_safe_expr(strategy["score_expr"], track_id=track_id, context="strategy.score_expr")
                out["score_expr"] = strategy["score_expr"]
            elif "score_expr" in strategy and strategy["score_expr"] is not None:
                validate_safe_expr(strategy["score_expr"], track_id=track_id, context="strategy.score_expr")
                out["score_expr"] = strategy["score_expr"]
            return out
        if kind == "cse_beam":
            _req_keys(
                strategy,
                frozenset({"kind", "beam_width", "depth_limit", "max_rounds", "allow_negation_sharing"}),
                frozenset({"kind"}),
                "strategy",
            )
            return {
                "kind": kind,
                "beam_width": _req_int(strategy.get("beam_width", 2), "beam_width", 1, 4),
                "depth_limit": _req_int(strategy.get("depth_limit", 2), "depth_limit", 1, 3),
                "max_rounds": _req_int(strategy.get("max_rounds", 64), "max_rounds", 0, 256),
                "allow_negation_sharing": _req_bool(
                    strategy.get("allow_negation_sharing", True), "allow_negation_sharing"
                ),
            }
        if kind == "cse_grouped":
            _req_keys(
                strategy,
                frozenset({"kind", "row_order", "max_rounds", "allow_negation_sharing"}),
                frozenset({"kind"}),
                "strategy",
            )
            return {
                "kind": kind,
                "row_order": _req_enum(
                    strategy.get("row_order", "similarity"),
                    "row_order",
                    frozenset({"nnz_desc", "nnz_asc", "similarity"}),
                ),
                "max_rounds": _req_int(strategy.get("max_rounds", 64), "max_rounds", 0, 256),
                "allow_negation_sharing": _req_bool(
                    strategy.get("allow_negation_sharing", True), "allow_negation_sharing"
                ),
            }

    if track_id == "GEN04":
        if kind == "fixed_tile":
            _req_keys(
                strategy,
                frozenset({"kind", "q_tile", "kv_tile", "skip_empty"}),
                frozenset({"kind", "q_tile", "kv_tile"}),
                "strategy",
            )
            return {
                "kind": kind,
                "q_tile": _req_int(strategy["q_tile"], "q_tile", 1, 1024),
                "kv_tile": _req_int(strategy["kv_tile"], "kv_tile", 1, 1024),
                "skip_empty": _req_bool(strategy.get("skip_empty", True), "skip_empty"),
            }
        if kind == "adaptive_max_tile":
            _req_keys(
                strategy,
                frozenset({"kind", "candidate_tiles", "score_expr", "skip_empty", "clip_to_mask"}),
                frozenset({"kind"}),
                "strategy",
            )
            out = {
                "kind": kind,
                "candidate_tiles": _req_int_list(
                    strategy.get("candidate_tiles", [1, 2, 4, 8, 16, 32]),
                    "candidate_tiles",
                    min_len=1,
                    max_len=16,
                    lo=1,
                    hi=1024,
                ),
                "skip_empty": _req_bool(strategy.get("skip_empty", True), "skip_empty"),
                "clip_to_mask": _req_bool(strategy.get("clip_to_mask", False), "clip_to_mask"),
            }
            if "score_expr" in strategy and strategy["score_expr"] is not None:
                validate_safe_expr(strategy["score_expr"], track_id=track_id, context="strategy.score_expr")
                out["score_expr"] = strategy["score_expr"]
            return out
        if kind == "diagonal_split":
            _req_keys(
                strategy,
                frozenset({"kind", "diag_q_tile", "diag_kv_tile", "bulk_q_tile", "bulk_kv_tile", "clip_to_mask"}),
                frozenset({"kind", "diag_q_tile", "diag_kv_tile", "bulk_q_tile", "bulk_kv_tile"}),
                "strategy",
            )
            return {
                "kind": kind,
                "diag_q_tile": _req_int(strategy["diag_q_tile"], "diag_q_tile", 1, 1024),
                "diag_kv_tile": _req_int(strategy["diag_kv_tile"], "diag_kv_tile", 1, 1024),
                "bulk_q_tile": _req_int(strategy["bulk_q_tile"], "bulk_q_tile", 1, 1024),
                "bulk_kv_tile": _req_int(strategy["bulk_kv_tile"], "bulk_kv_tile", 1, 1024),
                "clip_to_mask": _req_bool(strategy.get("clip_to_mask", True), "clip_to_mask"),
            }
        if kind == "dp_q_partition":
            _req_keys(
                strategy,
                frozenset({"kind", "candidate_q_tiles", "clip_to_mask", "prefer_square"}),
                frozenset({"kind"}),
                "strategy",
            )
            return {
                "kind": kind,
                "candidate_q_tiles": _req_int_list(
                    strategy.get("candidate_q_tiles", [1, 2, 4, 8, 16]),
                    "candidate_q_tiles",
                    min_len=1,
                    max_len=16,
                    lo=1,
                    hi=1024,
                ),
                "clip_to_mask": _req_bool(strategy.get("clip_to_mask", True), "clip_to_mask"),
                "prefer_square": _req_bool(strategy.get("prefer_square", False), "prefer_square"),
            }

    if track_id == "GEN05":
        if kind in ("bubble_full", "selection_topk", "insertion_topk"):
            _req_keys(strategy, frozenset({"kind"}), frozenset({"kind"}), "strategy")
            return {"kind": kind}
        if kind in ("odd_even_merge", "bitonic_topk"):
            _req_keys(strategy, frozenset({"kind", "prune_beyond_k"}), frozenset({"kind"}), "strategy")
            return {
                "kind": kind,
                "prune_beyond_k": _req_bool(strategy.get("prune_beyond_k", True), "prune_beyond_k"),
            }
        if kind == "pairwise_tournament":
            _req_keys(
                strategy,
                frozenset({"kind", "leaf_size", "merge_strategy"}),
                frozenset({"kind"}),
                "strategy",
            )
            return {
                "kind": kind,
                "leaf_size": _req_int(strategy.get("leaf_size", 4), "leaf_size", 2, 4),
                "merge_strategy": _req_enum(
                    strategy.get("merge_strategy", "odd_even"),
                    "merge_strategy",
                    frozenset({"odd_even", "bitonic_cross"}),
                ),
            }

    if track_id == "GEN06":
        tie_allowed = frozenset({"lowest_id", "highest_id"})
        if kind in ("forward_order", "reverse_order"):
            _req_keys(strategy, frozenset({"kind"}), frozenset({"kind"}), "strategy")
            return {"kind": kind}
        if kind in ("min_markowitz", "min_fill", "min_degree"):
            _req_keys(
                strategy,
                frozenset({"kind", "tie_break", "score_expr"}),
                frozenset({"kind"}),
                "strategy",
            )
            out = {
                "kind": kind,
                "tie_break": _req_enum(strategy.get("tie_break", "lowest_id"), "tie_break", tie_allowed),
            }
            if "score_expr" in strategy and strategy["score_expr"] is not None:
                validate_safe_expr(strategy["score_expr"], track_id=track_id, context="strategy.score_expr")
                out["score_expr"] = strategy["score_expr"]
            return out
        if kind == "weighted_priority":
            _req_keys(
                strategy,
                frozenset({"kind", "weights", "tie_break"}),
                frozenset({"kind", "weights"}),
                "strategy",
            )
            return {
                "kind": kind,
                # Lower weighted score over [in_deg, out_deg, deg, markowitz, fill_added] is eliminated first.
                "weights": _req_num_list(strategy["weights"], "weights", exact_len=5, lo=-100.0, hi=100.0),
                "tie_break": _req_enum(strategy.get("tie_break", "lowest_id"), "tie_break", tie_allowed),
            }

    raise GeneralisationError(f"Unsupported track/strategy: {track_id}/{kind}")


# ---------------------------------------------------------------------------
# Header parsing & full program validation
# ---------------------------------------------------------------------------


def format_gen_algo_obean(
    *,
    track_id: str,
    name: str,
    spec: Mapping[str, Any],
    parent: str | None = None,
    envelope_format: str = "obean",
) -> str:
    """Format a canonical `.obean` v1 (or `.sbean` v2) `rtz-gen-algo-v1` document."""
    if envelope_format == "obean":
        env_line = "#@obean version=1"
    elif envelope_format == "sbean":
        env_line = "#@sbean version=2"
    else:
        raise GeneralisationError(f"Invalid envelope_format: {envelope_format!r}")
    body = json.dumps(spec, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False)
    return (
        f"{env_line}\n"
        "#@kind gen_algo\n"
        f"#@schema {GEN_ALGO_SCHEMA_VERSION}\n"
        f"#@track {track_id}\n"
        f"#@name {name}\n"
        f"#@parent {parent if parent else 'none'}\n"
        "#@capabilities generate_solution\n"
        f"{body}\n"
    )


def parse_gen_algo(raw: str | bytes, *, expected_track: str | None = None) -> GenAlgoProgram:
    """Parse and strictly validate a declarative `rtz-gen-algo-v1` submission."""
    if isinstance(raw, str):
        raw_bytes = raw.encode("utf-8")
        text = raw
    elif isinstance(raw, (bytes, bytearray)):
        raw_bytes = bytes(raw)
        if raw_bytes.startswith(_UTF8_BOM):
            raise GeneralisationError("UTF-8 BOM rejected.", rejection_category="encoding_rejected")
        if b"\x00" in raw_bytes:
            raise GeneralisationError("NUL byte rejected.", rejection_category="encoding_rejected")
        try:
            text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise GeneralisationError(f"Invalid UTF-8: {exc}", rejection_category="encoding_rejected") from exc
    else:
        raise GeneralisationError("Submission must be str or bytes.")

    if text.startswith("\ufeff"):
        raise GeneralisationError("UTF-8 BOM rejected.", rejection_category="encoding_rejected")
    if "\x00" in text:
        raise GeneralisationError("NUL byte rejected.", rejection_category="encoding_rejected")
    if "\r" in text:
        raise GeneralisationError("CR/CRLF line endings rejected; use LF.", rejection_category="encoding_rejected")
    if len(raw_bytes) > MAX_GEN_ALGO_BYTES:
        raise GeneralisationError(
            f"Submission exceeds {MAX_GEN_ALGO_BYTES} bytes ({len(raw_bytes)}).",
            rejection_category="size_exceeded",
        )
    lines = text.splitlines()
    if len(lines) > MAX_GEN_ALGO_LINES:
        raise GeneralisationError(
            f"Submission exceeds {MAX_GEN_ALGO_LINES} lines ({len(lines)}).",
            rejection_category="size_exceeded",
        )
    if _FORBIDDEN_TEXT_RE.search(text):
        raise GeneralisationError(
            "Submission contains forbidden authority/code/URI token.",
            rejection_category="forbidden_token",
        )

    directives: dict[str, str] = {}
    body_idx = 0
    for idx, line in enumerate(lines):
        if line.startswith("#@"):
            m = _HEADER_LINE_RE.match(line)
            if not m:
                raise GeneralisationError(f"Malformed header directive at line {idx + 1}: {line!r}")
            dk, dv = m.group(1), m.group(2)
            if dk in directives:
                raise GeneralisationError(f"Duplicate header directive #{dk!r}.")
            directives[dk] = dv
            body_idx = idx + 1
        else:
            break

    if "obean" in directives and "sbean" in directives:
        raise GeneralisationError("Cannot specify both #@obean and #@sbean headers.")
    if "obean" in directives:
        env_fmt = "obean"
        if directives["obean"] != "version=1":
            raise GeneralisationError(f"Unsupported #@obean directive: {directives['obean']!r}")
        env_ver = 1
        env_key = "obean"
    elif "sbean" in directives:
        env_fmt = "sbean"
        if directives["sbean"] != "version=2":
            raise GeneralisationError(f"Unsupported #@sbean directive: {directives['sbean']!r}")
        env_ver = 2
        env_key = "sbean"
    else:
        raise GeneralisationError("Missing #@obean version=1 or #@sbean version=2 header.")

    required_dirs = {env_key, "kind", "schema", "track", "name", "parent", "capabilities"}
    unknown_dirs = sorted(set(directives.keys()) - required_dirs)
    if unknown_dirs:
        raise GeneralisationError(f"Unknown header directive(s): {unknown_dirs}")
    missing_dirs = sorted(required_dirs - set(directives.keys()))
    if missing_dirs:
        raise GeneralisationError(f"Missing header directive(s): {missing_dirs}")

    if directives["kind"] != "gen_algo":
        raise GeneralisationError(f"Invalid #@kind: {directives['kind']!r}; expected 'gen_algo'.")
    if directives["schema"] != GEN_ALGO_SCHEMA_VERSION:
        raise GeneralisationError(f"Invalid #@schema: {directives['schema']!r}.")
    track = directives["track"]
    if track not in TRACK_ALLOWED_STRATEGIES:
        raise GeneralisationError(f"Unknown #@track: {track!r}.")
    if expected_track is not None and track != expected_track:
        raise GeneralisationError(f"Track mismatch: header has {track!r}, expected {expected_track!r}.")
    name = directives["name"]
    if not _IDENT_RE.match(name):
        raise GeneralisationError(f"Invalid #@name: {name!r}.")
    parent_raw = directives["parent"]
    parent: str | None
    if parent_raw == "none":
        parent = None
    elif _IDENT_RE.match(parent_raw) or _SHA256_RE.match(parent_raw):
        parent = parent_raw
    else:
        raise GeneralisationError(f"Invalid #@parent: {parent_raw!r}.")
    if directives["capabilities"] != "generate_solution":
        raise GeneralisationError(
            f"Disallowed #@capabilities: {directives['capabilities']!r}; only 'generate_solution' is allowed."
        )

    body = "\n".join(lines[body_idx:]).strip()
    if not body:
        raise GeneralisationError("Empty declarative generator JSON body.")
    try:
        raw_spec = json.loads(
            body,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_non_finite,
        )
    except json.JSONDecodeError as exc:
        raise GeneralisationError(f"Invalid JSON body: {exc}") from exc

    if not isinstance(raw_spec, dict):
        raise GeneralisationError("Top-level declarative generator body must be a JSON object.")

    scalar_count = _check_json_structure_and_anti_memo(raw_spec)
    if scalar_count > MAX_TOTAL_SCALARS:
        raise GeneralisationError(
            f"Total parameter scalar count {scalar_count} exceeds cap {MAX_TOTAL_SCALARS}.",
            rejection_category="memorisation_complexity_exceeded",
        )

    _req_keys(raw_spec, _ALLOWED_TOP_SPEC_KEYS, _REQUIRED_TOP_SPEC_KEYS, "gen_algo_spec")
    if raw_spec["schema_version"] != GEN_ALGO_SCHEMA_VERSION:
        raise GeneralisationError(f"Unsupported spec schema_version: {raw_spec['schema_version']!r}.")
    if raw_spec["track_id"] != track:
        raise GeneralisationError(
            f"spec.track_id ({raw_spec['track_id']!r}) != header #@track ({track!r})."
        )
    alg_id = raw_spec["algorithm_id"]
    if not isinstance(alg_id, str) or not _IDENT_RE.match(alg_id):
        raise GeneralisationError(f"Invalid algorithm_id: {alg_id!r}.")
    if "description" in raw_spec:
        desc = raw_spec["description"]
        if not isinstance(desc, str) or len(desc) > MAX_STRING_LEN:
            raise GeneralisationError(f"description must be a string <= {MAX_STRING_LEN} chars.")

    norm_strategy = _validate_strategy(track, raw_spec["strategy"])
    norm_spec: dict[str, Any] = {
        "schema_version": GEN_ALGO_SCHEMA_VERSION,
        "track_id": track,
        "algorithm_id": alg_id,
    }
    if "description" in raw_spec:
        norm_spec["description"] = raw_spec["description"]
    norm_spec["strategy"] = norm_strategy

    canonical_text = format_gen_algo_obean(
        track_id=track,
        name=name,
        spec=norm_spec,
        parent=parent,
        envelope_format=env_fmt,
    )
    descriptor_bytes = len(canonical_json_bytes(norm_strategy))
    header = GenAlgoHeader(
        envelope_format=env_fmt,
        envelope_version=env_ver,
        kind="gen_algo",
        schema=GEN_ALGO_SCHEMA_VERSION,
        track=track,
        name=name,
        parent=parent,
        capabilities="generate_solution",
    )
    return GenAlgoProgram(
        header=header,
        spec=norm_spec,
        canonical_text=canonical_text,
        descriptor_bytes=descriptor_bytes,
        param_scalar_count=scalar_count,
        sha256=sha256_hex(canonical_text),
    )


def check_complexity_against_instances(
    program: GenAlgoProgram,
    instances: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    """Enforce that declarative strategy complexity is strictly smaller than the instance set description."""
    instance_set_bytes = len(canonical_json_bytes(list(instances)))
    ratio = program.descriptor_bytes / max(1, instance_set_bytes)
    if program.descriptor_bytes >= instance_set_bytes or ratio > MAX_COMPLEXITY_RATIO:
        raise GeneralisationError(
            f"Anti-memorisation complexity check failed: strategy descriptor ({program.descriptor_bytes} bytes) "
            f"must be strictly smaller than instance set description ({instance_set_bytes} bytes).",
            rejection_category="memorisation_complexity_exceeded",
        )
    return {
        "descriptor_bytes": program.descriptor_bytes,
        "param_scalar_count": program.param_scalar_count,
        "instance_set_bytes": instance_set_bytes,
        "complexity_ratio": round(ratio, 6),
        "strictly_smaller": True,
    }


# ---------------------------------------------------------------------------
# Bounded deterministic interpreters for GEN01..GEN05
# ---------------------------------------------------------------------------


def _run_gen01(strategy: Mapping[str, Any], instance: Mapping[str, Any], budget: ExecutionBudget) -> dict[str, Any]:
    dims = [int(x) for x in instance["dims"]]
    n = len(dims) - 1
    kind = strategy["kind"]

    if n <= 1:
        return {"splits": []}

    if kind == "left_to_right":
        splits = []
        for j in range(1, n):
            budget.charge(1)
            splits.append([0, j - 1, j])
        budget.note_memory(len(splits))
        return {"splits": splits}

    if kind == "right_to_left":
        splits = []
        for i in range(n - 2, -1, -1):
            budget.charge(1)
            splits.append([i, i, n - 1])
        budget.note_memory(len(splits))
        return {"splits": splits}

    if kind in ("greedy_min_dim", "greedy_min_cost"):
        score_tree = (
            validate_safe_expr(strategy["score_expr"], track_id="GEN01", context="score_expr")
            if "score_expr" in strategy
            else None
        )
        tie_break = strategy.get("tie_break", "left")
        # Each active item represents matrix interval [lo, hi] with dims (d_lo, d_hi).
        chain: list[tuple[int, int]] = [(i, i) for i in range(n)]
        budget.note_memory(len(chain))
        splits: list[list[int]] = []
        while len(chain) > 1:
            best_idx = 0
            best_score: float | None = None
            for idx in range(len(chain) - 1):
                budget.charge(1)
                i_lo, i_hi = chain[idx]
                _, j_hi = chain[idx + 1]
                d0, d1, d2 = dims[i_lo], dims[i_hi + 1], dims[j_hi + 1]
                cost = float(d0 * d1 * d2)
                if score_tree is not None:
                    env = {
                        "d0": float(d0),
                        "d1": float(d1),
                        "d2": float(d2),
                        "cost": cost,
                        "span": float(j_hi - i_lo + 1),
                        "left_span": float(i_hi - i_lo + 1),
                        "right_span": float(j_hi - i_hi),
                        "min_outer": float(min(d0, d2)),
                        "max_outer": float(max(d0, d2)),
                        "ratio": float(d1) / float(max(1, min(d0, d2))),
                        "n": float(n),
                    }
                    # Lower score wins for greedy minimisation if score_expr omitted; with score_expr, HIGHER wins.
                    sc = _eval_safe_expr(score_tree, env, budget)
                elif kind == "greedy_min_dim":
                    sc = float(d1)
                else:
                    sc = cost
                better = False
                if best_score is None:
                    better = True
                elif score_tree is not None:
                    better = sc > best_score or (sc == best_score and tie_break == "right")
                else:
                    better = sc < best_score or (sc == best_score and tie_break == "right")
                if better:
                    best_score = sc
                    best_idx = idx
            i_lo, i_hi = chain[best_idx]
            _, j_hi = chain[best_idx + 1]
            splits.append([i_lo, i_hi, j_hi])
            chain[best_idx : best_idx + 2] = [(i_lo, j_hi)]
        return {"splits": splits}

    if kind == "memo_dp":
        tie_break = strategy.get("tie_break", "left")
        band = strategy.get("band_width")
        budget.note_memory(n * n * 2)
        dp: list[list[int]] = [[0] * n for _ in range(n)]
        split_at: list[list[int]] = [[0] * n for _ in range(n)]
        for length in range(2, n + 1):
            for i in range(0, n - length + 1):
                j = i + length - 1
                mid_f = (i + j) / 2.0
                if band is not None and (j - i) > 2 * band:
                    # Bounded-band DP considers splits near left edge, center, and right edge within band.
                    cand_ks: list[int] = sorted(
                        {
                            k
                            for k in list(range(i, min(j, i + band)))
                            + list(range(max(i, j - band), j))
                        }
                    )
                else:
                    cand_ks = list(range(i, j))
                best_cost: int | None = None
                best_k = i
                for k in cand_ks:
                    budget.charge(1)
                    c = dp[i][k] + dp[k + 1][j] + dims[i] * dims[k + 1] * dims[j + 1]
                    if best_cost is None or c < best_cost:
                        best_cost = c
                        best_k = k
                    elif c == best_cost:
                        if tie_break == "right":
                            best_k = k
                        elif tie_break == "balanced" and abs(k - mid_f) < abs(best_k - mid_f):
                            best_k = k
                dp[i][j] = int(best_cost or 0)
                split_at[i][j] = best_k

        splits = []

        def _emit(i: int, j: int) -> None:
            if i == j:
                return
            k = split_at[i][j]
            _emit(i, k)
            _emit(k + 1, j)
            splits.append([i, k, j])

        _emit(0, n - 1)
        return {"splits": splits}

    if kind == "recursive_split":
        score_tree = validate_safe_expr(strategy["score_expr"], track_id="GEN01", context="score_expr")
        lookahead = int(strategy.get("lookahead", 0))
        splits = []

        def _score_k(i: int, k: int, j: int) -> float:
            d0, d1, d2 = dims[i], dims[k + 1], dims[j + 1]
            env = {
                "d0": float(d0),
                "d1": float(d1),
                "d2": float(d2),
                "cost": float(d0 * d1 * d2),
                "span": float(j - i + 1),
                "left_span": float(k - i + 1),
                "right_span": float(j - k),
                "min_outer": float(min(d0, d2)),
                "max_outer": float(max(d0, d2)),
                "ratio": float(d1) / float(max(1, min(d0, d2))),
                "n": float(n),
            }
            return _eval_safe_expr(score_tree, env, budget)

        def _solve(i: int, j: int, depth_rem: int) -> int:
            if i == j:
                return 0
            best_k = i
            best_sc: float | None = None
            for k in range(i, j):
                budget.charge(1)
                sc = _score_k(i, k, j)
                if depth_rem > 0:
                    # Bounded local lookahead adjusts heuristic by negative best child immediate split cost.
                    sc -= 0.0001 * (
                        (dims[i] * dims[(i + k) // 2 + 1] * dims[k + 1] if k > i else 0)
                        + (dims[k + 1] * dims[(k + 1 + j) // 2 + 1] * dims[j + 1] if j > k + 1 else 0)
                    )
                if best_sc is None or sc > best_sc:
                    best_sc = sc
                    best_k = k
            c_left = _solve(i, best_k, max(0, depth_rem - 1))
            c_right = _solve(best_k + 1, j, max(0, depth_rem - 1))
            splits.append([i, best_k, j])
            return c_left + c_right + dims[i] * dims[best_k + 1] * dims[j + 1]

        budget.note_memory(n * 2)
        _solve(0, n - 1, lookahead)
        return {"splits": splits}

    raise GeneralisationError(f"Unsupported GEN01 strategy: {kind}")


def _run_gen02(strategy: Mapping[str, Any], instance: Mapping[str, Any], budget: ExecutionBudget) -> dict[str, Any]:
    num_nodes = int(instance["num_nodes"])
    sizes = [int(x) for x in instance["node_sizes"]]
    edges = [(int(u), int(v)) for u, v in instance["edges"]]
    inputs = set(int(x) for x in instance["inputs"])
    outputs = set(int(x) for x in instance["outputs"])
    cap = int(instance["sram_capacity"])

    preds: list[list[int]] = [[] for _ in range(num_nodes)]
    succs: list[list[int]] = [[] for _ in range(num_nodes)]
    for u, v in edges:
        preds[v].append(u)
        succs[u].append(v)

    # Precompute static depths & critical-path heights.
    depths = [0] * num_nodes
    heights = [sizes[i] for i in range(num_nodes)]
    for v in range(num_nodes):
        budget.charge(1)
        if preds[v]:
            depths[v] = max(depths[p] + 1 for p in preds[v])
    for v in range(num_nodes - 1, -1, -1):
        budget.charge(1)
        if succs[v]:
            heights[v] = sizes[v] + max(heights[s] for s in succs[v])

    budget.note_memory(num_nodes * 4)
    kind = strategy["kind"]

    if kind == "topo_naive":
        # Safe naive baseline: for each non-input node in topological order, load all preds, compute, store, evict all.
        instrs: list[dict[str, Any]] = []
        in_sram: set[int] = set()
        for v in range(num_nodes):
            if v in inputs:
                continue
            for p in preds[v]:
                budget.charge(1)
                if p not in in_sram:
                    instrs.append({"op": "load", "node": p})
                    in_sram.add(p)
            budget.charge(1)
            instrs.append({"op": "compute", "node": v})
            in_sram.add(v)
            if v in outputs or succs[v]:
                instrs.append({"op": "store", "node": v})
            for x in sorted(in_sram):
                budget.charge(1)
                instrs.append({"op": "evict", "node": x})
            in_sram.clear()
        return {"instructions": instrs}

    evict_policy = str(strategy.get("evict_policy", "belady_furthest"))
    eager_store = bool(strategy.get("eager_store", False))
    allow_remat = bool(strategy.get("allow_remat", False))
    score_tree = (
        validate_safe_expr(strategy["score_expr"], track_id="GEN02", context="score_expr")
        if strategy.get("score_expr")
        else None
    )

    in_sram: set[int] = set()
    in_hbm: set[int] = set(inputs)
    computed: set[int] = set(inputs)
    stored_outputs: set[int] = set()
    last_used: dict[int, int] = {}
    instrs = []
    step_clock = 0

    def _live_bytes() -> int:
        return sum(sizes[x] for x in in_sram)

    def _rem_succ_count(u: int) -> int:
        return sum(1 for s in succs[u] if s not in computed)

    def _ensure_hbm_before_evict(u: int) -> None:
        nonlocal step_clock
        if u not in in_hbm:
            # If remat is disallowed or node is an output or expensive, spill to HBM before evicting.
            if not allow_remat or u in outputs or len(preds[u]) >= 2:
                instrs.append({"op": "store", "node": u})
                in_hbm.add(u)
                if u in outputs:
                    stored_outputs.add(u)
                step_clock += 1

    def _evict_one(protected: set[int], target_order: list[int]) -> None:
        nonlocal step_clock
        candidates = [u for u in in_sram if u not in protected]
        if not candidates:
            raise BudgetExceededError("No evictable SRAM node found while respecting capacity.", rejection_category="schedule_stuck")

        def _next_use_dist(u: int) -> int:
            rem_s = [s for s in succs[u] if s not in computed]
            if not rem_s:
                return 10**9
            best = 10**9
            for s in rem_s:
                try:
                    d = target_order.index(s)
                except ValueError:
                    d = 10**8
                if d < best:
                    best = d
            return best

        def _evict_key(u: int) -> tuple[Any, ...]:
            budget.charge(1)
            dead = 1 if (_rem_succ_count(u) == 0 and (u not in outputs or u in in_hbm)) else 0
            if dead:
                return (0, -sizes[u], u)
            if evict_policy == "lru":
                return (1, last_used.get(u, -1), u)
            if evict_policy == "largest":
                return (1, -sizes[u], u)
            if evict_policy == "lowest_use":
                return (1, _rem_succ_count(u), -sizes[u], u)
            if evict_policy == "remat_cheap":
                return (1, 0 if (allow_remat and u not in in_hbm and u not in outputs) else 1, -sizes[u], u)
            # belady_furthest
            return (1, -_next_use_dist(u), -sizes[u], u)

        victim = min(candidates, key=_evict_key)
        _ensure_hbm_before_evict(victim)
        instrs.append({"op": "evict", "node": victim})
        in_sram.remove(victim)
        step_clock += 1

    def _free_space_for(needed: int, protected: set[int], target_order: list[int]) -> None:
        while _live_bytes() + needed > cap:
            budget.charge(1)
            _evict_one(protected, target_order)

    def _bring_to_sram(u: int, protected: set[int], target_order: list[int], depth_guard: int = 0) -> None:
        nonlocal step_clock
        budget.charge(1)
        if depth_guard > num_nodes:
            raise BudgetExceededError("Rematerialisation recursion cap reached.", rejection_category="step_budget_exceeded")
        if u in in_sram:
            last_used[u] = step_clock
            return
        if u in in_hbm:
            _free_space_for(sizes[u], protected, target_order)
            instrs.append({"op": "load", "node": u})
            in_sram.add(u)
            last_used[u] = step_clock
            step_clock += 1
            return
        # Node was evicted without spill; rematerialise its preds then recompute u.
        sub_prot = set(protected)
        for p in preds[u]:
            _bring_to_sram(p, sub_prot, target_order, depth_guard + 1)
            sub_prot.add(p)
        _free_space_for(sizes[u], sub_prot, target_order)
        instrs.append({"op": "compute", "node": u})
        in_sram.add(u)
        last_used[u] = step_clock
        step_clock += 1

    def _node_score(v: int) -> float:
        budget.charge(1)
        free_b = float(max(0, cap - _live_bytes()))
        ready_p = float(sum(1 for p in preds[v] if p in in_sram))
        rem_d = float(_rem_succ_count(v))
        in_d = float(len(preds[v]))
        out_d = float(len(succs[v]))
        sz = float(sizes[v])
        dp = float(depths[v])
        ht = float(heights[v])
        is_out = 1.0 if v in outputs else 0.0
        if kind == "weighted_priority":
            w = strategy["weights"]
            return (
                w[0] * in_d
                + w[1] * out_d
                + w[2] * rem_d
                + w[3] * sz
                + w[4] * ready_p
                + w[5] * dp
                + w[6] * is_out
            )
        if kind == "critical_path":
            hw = float(strategy.get("height_weight", 1.0))
            fw = float(strategy.get("free_weight", 0.5))
            return hw * ht + fw * (ready_p / max(1.0, in_d)) * sz - 0.1 * sz
        if score_tree is not None:
            env = {
                "size": sz,
                "in_deg": in_d,
                "out_deg": out_d,
                "rem_deg": rem_d,
                "ready_preds": ready_p,
                "depth": dp,
                "height": ht,
                "live_bytes": float(_live_bytes()),
                "free_bytes": free_b,
                "sram_cap": float(cap),
                "is_output": is_out,
                "n": float(num_nodes),
            }
            return _eval_safe_expr(score_tree, env, budget)
        # Default priority_lru heuristic: prefer nodes whose predecessors are already resident in SRAM.
        return 100.0 * (ready_p / max(1.0, in_d)) + out_d - 0.01 * dp

    non_inputs = [v for v in range(num_nodes) if v not in inputs]
    scheduled_order: list[int] = []
    remaining = set(non_inputs)
    while remaining:
        ready = sorted(v for v in remaining if all(p in computed for p in preds[v]))
        if not ready:
            raise GeneralisationError("DAG has a cycle or unsatisfied dependency.")
        best_v = max(ready, key=lambda v: (_node_score(v), -v))
        # Build a rough lookahead ordering for Belady eviction.
        lookahead_order = [best_v] + sorted(remaining - {best_v})
        # Bring preds sorted so resident ones stay protected first.
        prot: set[int] = set(preds[best_v]) & in_sram
        for p in sorted(preds[best_v], key=lambda x: (0 if x in in_sram else 1, -sizes[x], x)):
            _bring_to_sram(p, prot, lookahead_order)
            prot.add(p)
        _free_space_for(sizes[best_v], prot, lookahead_order)
        instrs.append({"op": "compute", "node": best_v})
        in_sram.add(best_v)
        computed.add(best_v)
        last_used[best_v] = step_clock
        step_clock += 1
        for p in preds[best_v]:
            last_used[p] = step_clock
        remaining.remove(best_v)
        scheduled_order.append(best_v)

        if best_v in outputs or (eager_store and succs[best_v]):
            if best_v not in in_hbm:
                instrs.append({"op": "store", "node": best_v})
                in_hbm.add(best_v)
                if best_v in outputs:
                    stored_outputs.add(best_v)
                step_clock += 1

        # Immediately evict dead nodes that are outputs already stored or have zero remaining consumers.
        for u in sorted(list(in_sram)):
            if _rem_succ_count(u) == 0 and (u not in outputs or u in stored_outputs):
                instrs.append({"op": "evict", "node": u})
                in_sram.remove(u)
                step_clock += 1

    # Ensure every output is stored (defensive).
    for o in sorted(outputs - stored_outputs):
        _bring_to_sram(o, set(), [])
        instrs.append({"op": "store", "node": o})
        in_hbm.add(o)
        stored_outputs.add(o)

    return {"instructions": instrs}


def _extract_cse_circuit(
    rows_input: Sequence[Sequence[tuple[int, int]]],
    num_vars: int,
    *,
    max_rounds: int,
    allow_negation_sharing: bool,
    pair_policy: str,
    score_tree: ast.Expression | None,
    budget: ExecutionBudget,
) -> dict[str, Any]:
    """Iterative exact signed common-subexpression extraction over integer linear rows."""
    # Represent each active row as a dict[sym_id, coeff] where coeff in {-1, +1}
    # and sym_id < num_vars -> f"x{sym_id}", sym_id >= num_vars -> f"t{sym_id - num_vars}".
    rows: list[dict[int, int]] = []
    for r in rows_input:
        d: dict[int, int] = {}
        for col, coeff in r:
            d[int(col)] = d.get(int(col), 0) + int(coeff)
            if d[int(col)] == 0:
                del d[int(col)]
        rows.append(d)

    nodes: list[dict[str, Any]] = []
    next_sym = num_vars
    budget.note_memory(num_vars + sum(len(r) for r in rows))

    def _ref(sym: int) -> str:
        return f"x{sym}" if sym < num_vars else f"t{sym - num_vars}"

    def _canon_pair(a: int, ca: int, b: int, cb: int) -> tuple[int, int, int, int]:
        # Canonicalize (a, b) with a < b; if negation sharing enabled, also normalize ca = +1.
        if a > b:
            a, b, ca, cb = b, a, cb, ca
        if allow_negation_sharing and ca < 0:
            return (a, 1, b, -cb)
        return (a, ca, b, cb)

    for _rnd in range(max_rounds):
        # Count occurrences of canonical signed pairs across active rows.
        pair_counts: dict[tuple[int, int, int, int], int] = {}
        sym_deg: dict[int, int] = {}
        for r in rows:
            items = sorted(r.items())
            if len(items) < 2:
                continue
            for s, _ in items:
                sym_deg[s] = sym_deg.get(s, 0) + 1
            for ii in range(len(items)):
                a, ca = items[ii]
                if abs(ca) != 1:
                    continue
                for jj in range(ii + 1, len(items)):
                    budget.charge(1)
                    b, cb = items[jj]
                    if abs(cb) != 1:
                        continue
                    key = _canon_pair(a, ca, b, cb)
                    pair_counts[key] = pair_counts.get(key, 0) + 1
        budget.note_memory(len(nodes) + len(pair_counts) + sum(len(r) for r in rows))
        best_key: tuple[int, int, int, int] | None = None
        best_score: float | None = None
        for key, freq in pair_counts.items():
            if freq < 2:
                continue
            a, ca, b, cb = key
            saved = freq - 1
            same_sign = 1.0 if ca == cb else 0.0
            if pair_policy == "weighted_expr" and score_tree is not None:
                env = {
                    "freq": float(freq),
                    "saved": float(saved),
                    "is_same_sign": same_sign,
                    "row_span": float(b - a),
                    "deg_a": float(sym_deg.get(a, 0)),
                    "deg_b": float(sym_deg.get(b, 0)),
                    "num_rows": float(len(rows)),
                    "num_vars": float(num_vars),
                }
                sc = _eval_safe_expr(score_tree, env, budget)
            elif pair_policy == "balanced_freq":
                sc = float(freq) - 0.001 * float(abs(sym_deg.get(a, 0) - sym_deg.get(b, 0)))
            else:
                sc = float(freq)
            if best_score is None or sc > best_score:
                best_score = sc
                best_key = key
            elif sc == best_score and pair_policy != "first_frequent":
                assert best_key is not None
                if key < best_key:
                    best_key = key
        if best_key is None:
            break
        a, ca, b, cb = best_key
        tid = f"t{next_sym - num_vars}"
        if ca == 1 and cb == 1:
            nodes.append({"id": tid, "op": "add", "args": [_ref(a), _ref(b)]})
        elif ca == 1 and cb == -1:
            nodes.append({"id": tid, "op": "sub", "args": [_ref(a), _ref(b)]})
        elif ca == -1 and cb == 1:
            nodes.append({"id": tid, "op": "sub", "args": [_ref(b), _ref(a)]})
        else:
            # (-a - b) -> sub(neg(a), b)
            nid = f"t{next_sym - num_vars}"
            nodes.append({"id": nid, "op": "neg", "args": [_ref(a)]})
            next_sym += 1
            tid = f"t{next_sym - num_vars}"
            nodes.append({"id": tid, "op": "sub", "args": [nid, _ref(b)]})
        new_sym = next_sym
        next_sym += 1

        # Substitute new_sym into every matching row.
        for r in rows:
            budget.charge(1)
            if a in r and b in r:
                if r[a] == ca and r[b] == cb:
                    del r[a]
                    del r[b]
                    r[new_sym] = r.get(new_sym, 0) + 1
                elif allow_negation_sharing and r[a] == -ca and r[b] == -cb:
                    del r[a]
                    del r[b]
                    r[new_sym] = r.get(new_sym, 0) - 1

    # Emit exact remainder fold for each row.
    out_refs: list[str] = []
    for r in rows:
        pos = sorted(s for s, c in r.items() if c > 0 for _ in range(c))
        neg = sorted(s for s, c in r.items() if c < 0 for _ in range(-c))
        if not pos and not neg:
            # Zero row not expected, handle cleanly via sub(x0, x0).
            tid = f"t{next_sym - num_vars}"
            nodes.append({"id": tid, "op": "sub", "args": ["x0", "x0"]})
            next_sym += 1
            out_refs.append(tid)
            continue
        if pos:
            cur_sym = pos[0]
            cur_ref = _ref(cur_sym)
            for s in pos[1:]:
                budget.charge(1)
                tid = f"t{next_sym - num_vars}"
                nodes.append({"id": tid, "op": "add", "args": [cur_ref, _ref(s)]})
                next_sym += 1
                cur_ref = tid
            for s in neg:
                budget.charge(1)
                tid = f"t{next_sym - num_vars}"
                nodes.append({"id": tid, "op": "sub", "args": [cur_ref, _ref(s)]})
                next_sym += 1
                cur_ref = tid
            out_refs.append(cur_ref)
        else:
            tid = f"t{next_sym - num_vars}"
            nodes.append({"id": tid, "op": "neg", "args": [_ref(neg[0])]})
            next_sym += 1
            cur_ref = tid
            for s in neg[1:]:
                budget.charge(1)
                tid = f"t{next_sym - num_vars}"
                nodes.append({"id": tid, "op": "sub", "args": [cur_ref, _ref(s)]})
                next_sym += 1
                cur_ref = tid
            out_refs.append(cur_ref)
    return {"nodes": nodes, "outputs": out_refs}


def _run_gen03(strategy: Mapping[str, Any], instance: Mapping[str, Any], budget: ExecutionBudget) -> dict[str, Any]:
    num_vars = int(instance["num_vars"])
    raw_rows = [[(int(c), int(v)) for c, v in row] for row in instance["rows"]]
    kind = strategy["kind"]

    if kind == "naive_row_by_row":
        return _extract_cse_circuit(
            raw_rows,
            num_vars,
            max_rounds=0,
            allow_negation_sharing=False,
            pair_policy="most_frequent",
            score_tree=None,
            budget=budget,
        )

    if kind == "cse_greedy":
        st = (
            validate_safe_expr(strategy["score_expr"], track_id="GEN03", context="score_expr")
            if strategy.get("score_expr")
            else None
        )
        return _extract_cse_circuit(
            raw_rows,
            num_vars,
            max_rounds=int(strategy.get("max_rounds", 64)),
            allow_negation_sharing=bool(strategy.get("allow_negation_sharing", False)),
            pair_policy=str(strategy.get("pair_policy", "most_frequent")),
            score_tree=st,
            budget=budget,
        )

    if kind == "cse_grouped":
        row_order = str(strategy.get("row_order", "similarity"))
        indexed = list(enumerate(raw_rows))
        if row_order == "nnz_desc":
            indexed.sort(key=lambda t: (-len(t[1]), t[0]))
        elif row_order == "nnz_asc":
            indexed.sort(key=lambda t: (len(t[1]), t[0]))
        else:
            # Sort by overlap signature (lexicographic col support) to group similar rows.
            indexed.sort(key=lambda t: (tuple(c for c, _ in t[1]), t[0]))
        reordered = [r for _, r in indexed]
        circ = _extract_cse_circuit(
            reordered,
            num_vars,
            max_rounds=int(strategy.get("max_rounds", 64)),
            allow_negation_sharing=bool(strategy.get("allow_negation_sharing", True)),
            pair_policy="most_frequent",
            score_tree=None,
            budget=budget,
        )
        # Restore original output row ordering!
        inv_outs = [""] * len(raw_rows)
        for new_idx, (orig_idx, _) in enumerate(indexed):
            inv_outs[orig_idx] = circ["outputs"][new_idx]
        return {"nodes": circ["nodes"], "outputs": inv_outs}

    if kind == "cse_beam":
        beam_width = int(strategy.get("beam_width", 2))
        depth_limit = int(strategy.get("depth_limit", 2))
        max_rounds = int(strategy.get("max_rounds", 64))
        allow_neg = bool(strategy.get("allow_negation_sharing", True))

        def _ref(sym: int) -> str:
            return f"x{sym}" if sym < num_vars else f"t{sym - num_vars}"

        def _canon(a: int, ca: int, b: int, cb: int) -> tuple[int, int, int, int]:
            if a > b:
                a, b, ca, cb = b, a, cb, ca
            if allow_neg and ca < 0:
                return (a, 1, b, -cb)
            return (a, ca, b, cb)

        def _top_pairs(rows_state: list[dict[int, int]], k: int) -> list[tuple[tuple[int, int, int, int], int]]:
            counts: dict[tuple[int, int, int, int], int] = {}
            for r in rows_state:
                items = sorted(r.items())
                for ii in range(len(items)):
                    a, ca = items[ii]
                    if abs(ca) != 1:
                        continue
                    for jj in range(ii + 1, len(items)):
                        budget.charge(1)
                        b, cb = items[jj]
                        if abs(cb) != 1:
                            continue
                        key = _canon(a, ca, b, cb)
                        counts[key] = counts.get(key, 0) + 1
            cand = [(key, cnt) for key, cnt in counts.items() if cnt >= 2]
            cand.sort(key=lambda t: (-t[1], t[0]))
            return cand[:k]

        def _apply(
            rows_state: list[dict[int, int]],
            nodes_state: list[dict[str, Any]],
            next_sym: int,
            key: tuple[int, int, int, int],
        ) -> tuple[list[dict[int, int]], list[dict[str, Any]], int]:
            a, ca, b, cb = key
            n_nodes = list(nodes_state)
            tid = f"t{next_sym - num_vars}"
            if ca == 1 and cb == 1:
                n_nodes.append({"id": tid, "op": "add", "args": [_ref(a), _ref(b)]})
            elif ca == 1 and cb == -1:
                n_nodes.append({"id": tid, "op": "sub", "args": [_ref(a), _ref(b)]})
            else:
                n_nodes.append({"id": tid, "op": "sub", "args": [_ref(b), _ref(a)]})
            new_sym = next_sym
            n_rows: list[dict[int, int]] = []
            for r in rows_state:
                nr = dict(r)
                if a in nr and b in nr:
                    if nr[a] == ca and nr[b] == cb:
                        del nr[a]
                        del nr[b]
                        nr[new_sym] = nr.get(new_sym, 0) + 1
                    elif allow_neg and nr[a] == -ca and nr[b] == -cb:
                        del nr[a]
                        del nr[b]
                        nr[new_sym] = nr.get(new_sym, 0) - 1
                n_rows.append(nr)
            return n_rows, n_nodes, next_sym + 1

        def _est_ops(rows_state: list[dict[int, int]], n_nodes: int) -> int:
            rem = 0
            for r in rows_state:
                tot = sum(abs(v) for v in r.values())
                if tot > 0:
                    rem += tot - 1
                    if all(v < 0 for v in r.values()):
                        rem += 1
            return n_nodes + rem

        cur_rows = [{int(c): int(v) for c, v in row} for row in raw_rows]
        cur_nodes: list[dict[str, Any]] = []
        cur_sym = num_vars

        for _ in range(max_rounds):
            top = _top_pairs(cur_rows, beam_width)
            if not top:
                break
            # Evaluate each top choice with bounded depth_limit lookahead.
            best_choice = top[0][0]
            best_est: int | None = None
            for key, _cnt in top:
                beam = [_apply(cur_rows, cur_nodes, cur_sym, key)]
                for _d in range(depth_limit - 1):
                    nxt_beam = []
                    for r_s, n_s, s_s in beam:
                        tp = _top_pairs(r_s, beam_width)
                        if not tp:
                            nxt_beam.append((r_s, n_s, s_s))
                        else:
                            for k2, _ in tp:
                                nxt_beam.append(_apply(r_s, n_s, s_s, k2))
                    nxt_beam.sort(key=lambda st: _est_ops(st[0], len(st[1])))
                    beam = nxt_beam[:beam_width]
                    budget.note_memory(len(beam) * (len(cur_nodes) + num_vars + len(cur_rows)))
                est = min(_est_ops(r_s, len(n_s)) for r_s, n_s, _ in beam)
                if best_est is None or est < best_est:
                    best_est = est
                    best_choice = key
            cur_rows, cur_nodes, cur_sym = _apply(cur_rows, cur_nodes, cur_sym, best_choice)

        # Finalize remainder fold using 0 extra CSE rounds.
        out_refs: list[str] = []
        for r in cur_rows:
            pos = sorted(s for s, c in r.items() if c > 0 for _ in range(c))
            neg = sorted(s for s, c in r.items() if c < 0 for _ in range(-c))
            if not pos and not neg:
                tid = f"t{cur_sym - num_vars}"
                cur_nodes.append({"id": tid, "op": "sub", "args": ["x0", "x0"]})
                cur_sym += 1
                out_refs.append(tid)
                continue
            if pos:
                cur_ref = _ref(pos[0])
                for s in pos[1:]:
                    tid = f"t{cur_sym - num_vars}"
                    cur_nodes.append({"id": tid, "op": "add", "args": [cur_ref, _ref(s)]})
                    cur_sym += 1
                    cur_ref = tid
                for s in neg:
                    tid = f"t{cur_sym - num_vars}"
                    cur_nodes.append({"id": tid, "op": "sub", "args": [cur_ref, _ref(s)]})
                    cur_sym += 1
                    cur_ref = tid
                out_refs.append(cur_ref)
            else:
                tid = f"t{cur_sym - num_vars}"
                cur_nodes.append({"id": tid, "op": "neg", "args": [_ref(neg[0])]})
                cur_sym += 1
                cur_ref = tid
                for s in neg[1:]:
                    tid = f"t{cur_sym - num_vars}"
                    cur_nodes.append({"id": tid, "op": "sub", "args": [cur_ref, _ref(s)]})
                    cur_sym += 1
                    cur_ref = tid
                out_refs.append(cur_ref)
        return {"nodes": cur_nodes, "outputs": out_refs}

    raise GeneralisationError(f"Unsupported GEN03 strategy: {kind}")


def _attn_kv_active_range(i: int, seq_len: int, causal: bool, window: int | None) -> tuple[int, int]:
    """Return half-open active KV interval [lo, hi) for query row i."""
    lo = 0
    hi = seq_len
    if causal:
        hi = min(hi, i + 1)
        if window is not None:
            lo = max(lo, i - window + 1)
    else:
        if window is not None:
            lo = max(lo, i - window + 1)
            hi = min(hi, i + window)
    return (lo, max(lo, hi))


def _attn_sram_elems(bq: int, bk: int, head_dim: int) -> int:
    return bq * head_dim + 2 * bk * head_dim + bq * bk


def _attn_block_kv_tiles(
    q_start: int,
    q_end: int,
    kv_tile: int,
    instance: Mapping[str, Any],
    *,
    skip_empty: bool,
    clip_to_mask: bool,
    budget: ExecutionBudget,
) -> list[dict[str, int]]:
    seq_len = int(instance["seq_len"])
    causal = bool(instance["causal"])
    window = instance["window_size"]
    if window is not None:
        window = int(window)
    # Union of active KV indices across q in [q_start, q_end).
    kv_min = seq_len
    kv_max = 0
    for q in range(q_start, q_end):
        budget.charge(1)
        lo, hi = _attn_kv_active_range(q, seq_len, causal, window)
        if hi > lo:
            kv_min = min(kv_min, lo)
            kv_max = max(kv_max, hi)
    if kv_max <= kv_min:
        return []
    start = kv_min if (skip_empty and clip_to_mask) else (kv_min if skip_empty else 0)
    end = kv_max if (skip_empty and clip_to_mask) else (kv_max if skip_empty else seq_len)
    tiles: list[dict[str, int]] = []
    pos = start
    while pos < end:
        budget.charge(1)
        nxt = min(end, pos + kv_tile)
        if skip_empty:
            any_active = False
            for q in range(q_start, q_end):
                lo, hi = _attn_kv_active_range(q, seq_len, causal, window)
                if max(lo, pos) < min(hi, nxt):
                    any_active = True
                    break
            if not any_active:
                pos = nxt
                continue
        tiles.append({"q_start": q_start, "q_end": q_end, "kv_start": pos, "kv_end": nxt})
        pos = nxt
    return tiles


def _score_attn_tiles(tiles: Sequence[Mapping[str, int]], instance: Mapping[str, Any]) -> int:
    seq_len = int(instance["seq_len"])
    head_dim = int(instance["head_dim"])
    causal = bool(instance["causal"])
    window = int(instance["window_size"]) if instance["window_size"] is not None else None
    overhead = int(instance["kv_tile_overhead_elems"])
    seen_q: set[tuple[int, int]] = set()
    hbm_io = 0
    wasted = 0
    for t in tiles:
        qs, qe, ks, ke = int(t["q_start"]), int(t["q_end"]), int(t["kv_start"]), int(t["kv_end"])
        qr = (qs, qe)
        if qr not in seen_q:
            seen_q.add(qr)
            hbm_io += 2 * (qe - qs) * head_dim
        hbm_io += 2 * (ke - ks) * head_dim + overhead
        for q in range(qs, qe):
            lo, hi = _attn_kv_active_range(q, seq_len, causal, window)
            active = max(0, min(hi, ke) - max(lo, ks))
            wasted += (ke - ks) - active
    return hbm_io + wasted


def _max_feasible_kv(bq: int, head_dim: int, sram_budget: int, seq_len: int) -> int:
    rem = sram_budget - bq * head_dim
    denom = 2 * head_dim + bq
    if rem <= 0 or denom <= 0:
        return 0
    return min(seq_len, rem // denom)


def _run_gen04(strategy: Mapping[str, Any], instance: Mapping[str, Any], budget: ExecutionBudget) -> dict[str, Any]:
    seq_len = int(instance["seq_len"])
    head_dim = int(instance["head_dim"])
    sram = int(instance["sram_budget_elems"])
    causal = bool(instance["causal"])
    window = int(instance["window_size"]) if instance["window_size"] is not None else None
    overhead = int(instance["kv_tile_overhead_elems"])
    kind = strategy["kind"]

    if kind == "fixed_tile":
        qt = min(int(strategy["q_tile"]), seq_len)
        kt = min(int(strategy["kv_tile"]), seq_len)
        if _attn_sram_elems(qt, kt, head_dim) > sram:
            # Clamp conservatively to fit SRAM while preserving valid output.
            while qt > 1 and _max_feasible_kv(qt, head_dim, sram, seq_len) < 1:
                qt -= 1
            kt = max(1, min(kt, _max_feasible_kv(qt, head_dim, sram, seq_len)))
        skip_empty = bool(strategy.get("skip_empty", True))
        tiles: list[dict[str, int]] = []
        for qs in range(0, seq_len, qt):
            qe = min(seq_len, qs + qt)
            tiles.extend(
                _attn_block_kv_tiles(qs, qe, kt, instance, skip_empty=skip_empty, clip_to_mask=False, budget=budget)
            )
        budget.note_memory(len(tiles))
        return {"tiles": tiles}

    if kind == "adaptive_max_tile":
        cands = sorted(set(int(x) for x in strategy.get("candidate_tiles", [1, 2, 4, 8, 16, 32])))
        skip_empty = bool(strategy.get("skip_empty", True))
        clip_to_mask = bool(strategy.get("clip_to_mask", False))
        score_tree = (
            validate_safe_expr(strategy["score_expr"], track_id="GEN04", context="score_expr")
            if strategy.get("score_expr")
            else None
        )
        best_pair: tuple[int, int] = (1, max(1, _max_feasible_kv(1, head_dim, sram, seq_len)))
        best_sc: float | None = None
        for bq in cands:
            if bq > seq_len:
                continue
            for bk in cands:
                budget.charge(1)
                if bk > seq_len or _attn_sram_elems(bq, bk, head_dim) > sram:
                    continue
                if score_tree is not None:
                    win_val = float(window) if window is not None else float(seq_len)
                    waste_est = 0.5 * bq * bk if (causal and bk >= bq) else 0.0
                    env = {
                        "bq": float(bq),
                        "bk": float(bk),
                        "seq_len": float(seq_len),
                        "head_dim": float(head_dim),
                        "window": win_val,
                        "sram_budget": float(sram),
                        "overhead": float(overhead),
                        "waste_est": waste_est,
                        "causal": 1.0 if causal else 0.0,
                    }
                    sc = _eval_safe_expr(score_tree, env, budget)
                else:
                    # Simple analytical proxy balancing K/V tile overhead vs wasted triangular area.
                    sc = float(bq * bk) - 0.1 * (float(bq * bk) if causal else 0.0)
                if best_sc is None or sc > best_sc:
                    best_sc = sc
                    best_pair = (bq, bk)
        bq, bk = best_pair
        tiles = []
        for qs in range(0, seq_len, bq):
            qe = min(seq_len, qs + bq)
            tiles.extend(
                _attn_block_kv_tiles(
                    qs, qe, bk, instance, skip_empty=skip_empty, clip_to_mask=clip_to_mask, budget=budget
                )
            )
        budget.note_memory(len(tiles))
        return {"tiles": tiles}

    if kind == "diagonal_split":
        clip = bool(strategy.get("clip_to_mask", True))
        dq = min(int(strategy["diag_q_tile"]), seq_len)
        dk = min(int(strategy["diag_kv_tile"]), seq_len)
        while dq > 1 and _max_feasible_kv(dq, head_dim, sram, seq_len) < 1:
            dq -= 1
        dk = max(1, min(dk, _max_feasible_kv(dq, head_dim, sram, seq_len)))

        bq_bulk = min(int(strategy["bulk_q_tile"]), seq_len)
        bk_bulk = min(int(strategy["bulk_kv_tile"]), seq_len)
        while bq_bulk > 1 and _max_feasible_kv(bq_bulk, head_dim, sram, seq_len) < 1:
            bq_bulk -= 1
        bk_bulk = max(1, min(bk_bulk, _max_feasible_kv(bq_bulk, head_dim, sram, seq_len)))

        tiles = []
        qs = 0
        while qs < seq_len:
            budget.charge(1)
            qe = min(seq_len, qs + bq_bulk)
            lo0, hi0 = _attn_kv_active_range(qs, seq_len, causal, window)
            lo1, hi1 = _attn_kv_active_range(qe - 1, seq_len, causal, window)
            # Bulk interior: rows share a large common active span.
            common_lo = max(lo0, lo1)
            common_hi = min(hi0, hi1)
            if common_hi - common_lo >= bk_bulk and _attn_sram_elems(bq_bulk, bk_bulk, head_dim) <= sram:
                # Partition interior columns with bulk tile and ragged boundary edges with tighter diag tile.
                pos = common_lo
                while pos < common_hi:
                    budget.charge(1)
                    nxt = min(common_hi, pos + bk_bulk)
                    tiles.append({"q_start": qs, "q_end": qe, "kv_start": pos, "kv_end": nxt})
                    pos = nxt
                # Cover remaining edge cells row-grouped by dq!
                for sq in range(qs, qe, dq):
                    sqe = min(qe, sq + dq)
                    for r_side in ("left", "right"):
                        e_min, e_max = seq_len, 0
                        for q in range(sq, sqe):
                            lo, hi = _attn_kv_active_range(q, seq_len, causal, window)
                            if r_side == "left":
                                s0, s1 = lo, min(hi, common_lo)
                            else:
                                s0, s1 = max(lo, common_hi), hi
                            if s1 > s0:
                                e_min = min(e_min, s0)
                                e_max = max(e_max, s1)
                        pos = e_min
                        while pos < e_max:
                            budget.charge(1)
                            nxt = min(e_max, pos + dk)
                            tiles.append({"q_start": sq, "q_end": sqe, "kv_start": pos, "kv_end": nxt})
                            pos = nxt
                qs = qe
            else:
                qe_d = min(seq_len, qs + dq)
                tiles.extend(
                    _attn_block_kv_tiles(qs, qe_d, dk, instance, skip_empty=True, clip_to_mask=clip, budget=budget)
                )
                qs = qe_d
        budget.note_memory(len(tiles))
        return {"tiles": tiles}

    if kind == "dp_q_partition":
        cands_q = sorted(set(int(x) for x in strategy.get("candidate_q_tiles", [1, 2, 4, 8, 16])))
        clip = bool(strategy.get("clip_to_mask", True))
        prefer_square = bool(strategy.get("prefer_square", False))
        dp = [10**18] * (seq_len + 1)
        dp[0] = 0
        choice: list[tuple[int, int, list[dict[str, int]]]] = [(0, 1, [])] * (seq_len + 1)
        budget.note_memory(seq_len * 4)
        for end_q in range(1, seq_len + 1):
            for bq in cands_q:
                start_q = end_q - bq
                if start_q < 0:
                    continue
                max_bk = _max_feasible_kv(bq, head_dim, sram, seq_len)
                if max_bk < 1:
                    continue
                bk_opts = [max_bk]
                if prefer_square and bq < max_bk:
                    bk_opts.append(bq)
                # Also try halving max_bk to trade overhead vs diagonal waste.
                if max_bk // 2 >= 1:
                    bk_opts.append(max_bk // 2)
                for bk in sorted(set(bk_opts)):
                    budget.charge(1)
                    block_tiles = _attn_block_kv_tiles(
                        start_q, end_q, bk, instance, skip_empty=True, clip_to_mask=clip, budget=budget
                    )
                    cost_b = _score_attn_tiles(block_tiles, instance)
                    if dp[start_q] + cost_b < dp[end_q]:
                        dp[end_q] = dp[start_q] + cost_b
                        choice[end_q] = (start_q, bk, block_tiles)
        tiles_rev: list[list[dict[str, int]]] = []
        pos = seq_len
        while pos > 0:
            prev, _bk, bt = choice[pos]
            tiles_rev.append(bt)
            pos = prev
        tiles = [t for chunk in reversed(tiles_rev) for t in chunk]
        budget.note_memory(len(tiles))
        return {"tiles": tiles}

    raise GeneralisationError(f"Unsupported GEN04 strategy: {kind}")


def _emit_cmp(out: list[list[int]], u: int, v: int, budget: ExecutionBudget) -> None:
    budget.charge(1)
    if u == v:
        return
    out.append([u, v] if u < v else [v, u])


def _merge_sorted_oddeven_topk(
    out: list[list[int]], left: list[int], right: list[int], top_k: int, budget: ExecutionBudget
) -> list[int]:
    """Merge two sorted ascending wire lists via Batcher odd-even merge, keeping Top-k."""
    l_cap = left[:top_k]
    r_cap = right[:top_k]
    half = max(len(l_cap), len(r_cap))
    if half == 0:
        return []
    p_half = 1 << (half - 1).bit_length()
    l_pad: list[int | None] = list(l_cap) + [None] * (p_half - len(l_cap))
    r_pad: list[int | None] = list(r_cap) + [None] * (p_half - len(r_cap))
    # Map logical merge positions onto a fresh wire array, emitting comparators in-place
    # by tracking which physical wire index occupies each logical slot? Wait: comparator
    # (a, b) puts min into physical slot `min(a, b)`! So we maintain canonical sorted physical
    # order where logical slot order matches ascending physical wire index.
    # For general non-contiguous subsets, simply reassign sorted physical indices after each
    # comparator? No: a comparator `(i, j)` writes min->i, max->j in place! If `i < j`,
    # logical slot `pos_a` (holding `a`) gets min and `pos_b` (holding `b`) gets max.
    # When we ALWAYS keep `wires[pos]` sorted so `pos_a < pos_b => phys_a < phys_b`?
    # Even simpler: emit `(a, b)` and swap `wires[i], wires[j]` when `a > b`!
    # Wait: let's prove that! A comparator on physical wires `(min(a,b), max(a,b))` places
    # the minimum at `min(a,b)`. If we want the minimum in logical slot `i`, then slot `i`
    # holds `min(a,b)` and slot `i+r` holds `max(a,b)`!
    combined: list[int | None] = l_pad + r_pad
    _oddeven_merge_idx_logical(out, combined, 0, len(combined), 1, budget)
    real = [w for w in combined if w is not None]
    return real[:top_k]


def _oddeven_merge_idx_logical(
    out: list[list[int]], wires: list[int | None], lo: int, n: int, r: int, budget: ExecutionBudget
) -> None:
    step = r * 2
    if step < n:
        _oddeven_merge_idx_logical(out, wires, lo, n, step, budget)
        _oddeven_merge_idx_logical(out, wires, lo + r, n, step, budget)
        for i in range(lo + r, lo + n - r, step):
            _cmp_logical(out, wires, i, i + r, budget)
    else:
        _cmp_logical(out, wires, lo, lo + r, budget)


def _cmp_logical(
    out: list[list[int]], wires: list[int | None], i: int, j: int, budget: ExecutionBudget
) -> None:
    budget.charge(1)
    a, b = wires[i], wires[j]
    if a is None and b is None:
        return
    if a is None:
        # Real value b < +inf (a): move b into lower logical slot i, +inf into j.
        wires[i], wires[j] = b, None
        return
    if b is None:
        return
    # Emit comparator on physical wires putting min in min(a, b), max in max(a, b),
    # and track that min now resides in physical wire min(a, b) (placed in logical slot i).
    lo_w, hi_w = (a, b) if a < b else (b, a)
    out.append([lo_w, hi_w])
    wires[i] = lo_w
    wires[j] = hi_w


def _bitonic_merge_logical(
    out: list[list[int]], wires: list[int | None], lo: int, n: int, budget: ExecutionBudget
) -> None:
    if n <= 1:
        return
    half = n // 2
    for i in range(lo, lo + half):
        _cmp_logical(out, wires, i, i + half, budget)
    _bitonic_merge_logical(out, wires, lo, half, budget)
    _bitonic_merge_logical(out, wires, lo + half, half, budget)


def _merge_sorted_bitonic_cross_topk(
    out: list[list[int]], left: list[int], right: list[int], top_k: int, budget: ExecutionBudget
) -> list[int]:
    """Cross-compare sorted L and reversed sorted R to isolate p smallest, then bitonic merge."""
    l_cap = left[:top_k]
    r_cap = right[:top_k]
    m = max(len(l_cap), len(r_cap))
    if m == 0:
        return []
    p = 1 << (m - 1).bit_length()
    # Cross-pruning to p elements is sound when top_k <= p and both halves are padded to exact power-of-2 p.
    if p != m or top_k > p or len(l_cap) + len(r_cap) <= p:
        return _merge_sorted_oddeven_topk(out, left, right, top_k, budget)
    l_pad: list[int | None] = list(l_cap) + [None] * (p - len(l_cap))
    r_rev: list[int | None] = list(reversed(list(r_cap) + [None] * (p - len(r_cap))))
    mins: list[int | None] = []
    for i in range(p):
        pair = [l_pad[i], r_rev[i]]
        _cmp_logical(out, pair, 0, 1, budget)
        mins.append(pair[0])
    _bitonic_merge_logical(out, mins, 0, p, budget)
    return [w for w in mins if w is not None][:top_k]


def _sort_leaf_logical(out: list[list[int]], wires: list[int], budget: ExecutionBudget) -> list[int]:
    """Textbook minimal sorting networks for leaves of width 1..4."""
    w = list(wires)
    n = len(w)
    if n <= 1:
        return w
    if n == 2:
        _cmp_logical(out, w, 0, 1, budget)
        return w
    if n == 3:
        _cmp_logical(out, w, 0, 2, budget)
        _cmp_logical(out, w, 0, 1, budget)
        _cmp_logical(out, w, 1, 2, budget)
        return w
    # Optimal 4-wire 5-comparator network.
    _cmp_logical(out, w, 0, 2, budget)
    _cmp_logical(out, w, 1, 3, budget)
    _cmp_logical(out, w, 0, 1, budget)
    _cmp_logical(out, w, 2, 3, budget)
    _cmp_logical(out, w, 1, 2, budget)
    return w


def _finalize_topk_placement(out: list[list[int]], top_wires: list[int], width: int, budget: ExecutionBudget) -> None:
    """Ensure the returned sorted Top-k logical wires physically occupy wires 0..k-1.

    Because logical tracking only relabels wire identities when a comparator swaps
    min into the lower physical index, wait — if `top_wires[0]` is physical wire 5
    and physical wire 0 holds a larger element, we must emit `(0, 5)` so the value
    physically moves to wire 0!
    """
    k = len(top_wires)
    # Build current logical order by scanning final wires.
    placed = list(top_wires)
    for target in range(k):
        cur = placed[target]
        if cur != target:
            _emit_cmp(out, target, cur, budget)
            # Update any wire referencing `target` -> `cur` (the larger value moved to `cur`).
            for j in range(target + 1, k):
                if placed[j] == target:
                    placed[j] = cur
            placed[target] = target


def _run_gen05(strategy: Mapping[str, Any], instance: Mapping[str, Any], budget: ExecutionBudget) -> dict[str, Any]:
    width = int(instance["width"])
    top_k = int(instance["top_k"])
    kind = strategy["kind"]
    cmps: list[list[int]] = []

    if width <= 1:
        return {"comparators": []}

    if kind == "bubble_full":
        for i in range(width):
            for j in range(width - 1, i, -1):
                _emit_cmp(cmps, j - 1, j, budget)
        budget.note_memory(len(cmps))
        return {"comparators": cmps}

    if kind == "selection_topk":
        # Runs only `min(top_k, width - 1)` right-to-left bubble passes to put smallest k in 0..k-1.
        passes = min(top_k, width - 1)
        for i in range(passes):
            for j in range(width - 1, i, -1):
                _emit_cmp(cmps, j - 1, j, budget)
        budget.note_memory(len(cmps))
        return {"comparators": cmps}

    if kind == "insertion_topk":
        # Maintains sorted prefix of size min(i, top_k) and inserts wire i.
        for i in range(1, width):
            if i < top_k:
                for j in range(i, 0, -1):
                    _emit_cmp(cmps, j - 1, j, budget)
            else:
                _emit_cmp(cmps, top_k - 1, i, budget)
                for j in range(top_k - 1, 0, -1):
                    _emit_cmp(cmps, j - 1, j, budget)
        budget.note_memory(len(cmps))
        return {"comparators": cmps}

    if kind == "odd_even_merge":
        prune = bool(strategy.get("prune_beyond_k", True))
        eff_k = top_k if prune else width

        def _oe(wires: list[int]) -> list[int]:
            n = len(wires)
            if n <= 1:
                return wires
            m = n // 2
            left = _oe(wires[:m])
            right = _oe(wires[m:])
            return _merge_sorted_oddeven_topk(cmps, left, right, eff_k, budget)

        res = _oe(list(range(width)))
        _finalize_topk_placement(cmps, res[:top_k], width, budget)
        budget.note_memory(len(cmps))
        return {"comparators": cmps}

    if kind == "bitonic_topk":
        prune = bool(strategy.get("prune_beyond_k", True))
        eff_k = top_k if prune else width

        def _bt(wires: list[int]) -> list[int]:
            n = len(wires)
            if n <= 1:
                return wires
            m = n // 2
            left = _bt(wires[:m])
            right = _bt(wires[m:])
            # Form a power-of-2 bitonic sequence from sorted left[:eff_k] and reversed right[:eff_k].
            l_c = left[:eff_k]
            r_c = right[:eff_k]
            p_half = 1 << (max(len(l_c), len(r_c)) - 1).bit_length()
            l_pad: list[int | None] = list(l_c) + [None] * (p_half - len(l_c))
            r_rev: list[int | None] = list(reversed(list(r_c) + [None] * (p_half - len(r_c))))
            if prune and eff_k <= p_half and len(l_c) + len(r_c) > p_half:
                # Cross-compare padded halves to isolate exact p_half smallest as a bitonic sequence.
                mins: list[int | None] = []
                for i in range(p_half):
                    pair = [l_pad[i], r_rev[i]]
                    _cmp_logical(cmps, pair, 0, 1, budget)
                    mins.append(pair[0])
                _bitonic_merge_logical(cmps, mins, 0, p_half, budget)
                return [w for w in mins if w is not None][:eff_k]
            # Full bitonic merge of length 2 * p_half (required whenever eff_k > p_half).
            comb: list[int | None] = l_pad + r_rev
            _bitonic_merge_logical(cmps, comb, 0, len(comb), budget)
            return [w for w in comb if w is not None][:eff_k]

        res = _bt(list(range(width)))
        _finalize_topk_placement(cmps, res[:top_k], width, budget)
        budget.note_memory(len(cmps))
        return {"comparators": cmps}

    if kind == "pairwise_tournament":
        leaf_size = int(strategy.get("leaf_size", 4))
        merge_strategy = str(strategy.get("merge_strategy", "odd_even"))

        def _pt(wires: list[int]) -> list[int]:
            if len(wires) <= leaf_size:
                return _sort_leaf_logical(cmps, wires, budget)[:top_k]
            m = len(wires) // 2
            left = _pt(wires[:m])
            right = _pt(wires[m:])
            if merge_strategy == "bitonic_cross":
                return _merge_sorted_bitonic_cross_topk(cmps, left, right, top_k, budget)
            return _merge_sorted_oddeven_topk(cmps, left, right, top_k, budget)

        res = _pt(list(range(width)))
        _finalize_topk_placement(cmps, res[:top_k], width, budget)
        budget.note_memory(len(cmps))
        return {"comparators": cmps}

    raise GeneralisationError(f"Unsupported GEN05 strategy: {kind}")


def _run_gen06(strategy: Mapping[str, Any], instance: Mapping[str, Any], budget: ExecutionBudget) -> dict[str, Any]:
    """Bounded deterministic vertex elimination policy for AD Jacobian DAGs and sparse Cholesky fill-in."""
    kind = strategy["kind"]
    tie_break = str(strategy.get("tie_break", "lowest_id"))
    score_tree = (
        validate_safe_expr(strategy["score_expr"], track_id="GEN06", context="score_expr")
        if strategy.get("score_expr")
        else None
    )
    mode = str(instance.get("mode", "jacobian" if "intermediates" in instance else "fill_in"))
    if mode not in ("jacobian", "fill_in"):
        raise GeneralisationError(f"Unsupported GEN06 mode: {mode!r}")

    def _tie_key(v: int) -> int:
        return v if tie_break == "lowest_id" else -v

    if mode == "jacobian":
        candidates = sorted(int(v) for v in instance["intermediates"])
        total_n = int(instance.get("num_nodes", len(candidates)))
        adj: set[tuple[int, int]] = set()
        for edge in instance["edges"]:
            budget.charge(1)
            adj.add((int(edge[0]), int(edge[1])))
        budget.note_memory(len(candidates) + len(adj))

        if kind == "forward_order":
            budget.charge(len(candidates))
            return {"elim_order": candidates}
        if kind == "reverse_order":
            budget.charge(len(candidates))
            return {"elim_order": list(reversed(candidates))}

        remaining = list(candidates)
        elim_order: list[int] = []
        for step_idx in range(len(candidates)):
            best_v: int | None = None
            best_key: tuple[float, int] | None = None
            for v in remaining:
                budget.charge(1)
                ins = [u for (u, d) in adj if d == v]
                outs = [t for (s, t) in adj if s == v]
                in_deg = len(ins)
                out_deg = len(outs)
                deg = in_deg + out_deg
                markowitz = in_deg * out_deg
                fill_added = 0
                for u in ins:
                    for t in outs:
                        budget.charge(1)
                        if (u, t) not in adj:
                            fill_added += 1
                if kind == "weighted_priority":
                    w = strategy["weights"]
                    sc = (
                        w[0] * float(in_deg)
                        + w[1] * float(out_deg)
                        + w[2] * float(deg)
                        + w[3] * float(markowitz)
                        + w[4] * float(fill_added)
                    )
                elif score_tree is not None:
                    env = {
                        "in_deg": float(in_deg),
                        "out_deg": float(out_deg),
                        "deg": float(deg),
                        "markowitz": float(markowitz),
                        "fill_added": float(fill_added),
                        "elim_step": float(step_idx),
                        "remaining": float(len(remaining)),
                        "n": float(total_n),
                    }
                    sc = _eval_safe_expr(score_tree, env, budget)
                elif kind == "min_markowitz":
                    sc = float(markowitz)
                elif kind == "min_fill":
                    sc = float(fill_added)
                else:  # min_degree
                    sc = float(deg)
                cand_key = (sc, _tie_key(v))
                if best_key is None or cand_key < best_key:
                    best_key = cand_key
                    best_v = v
            assert best_v is not None
            elim_order.append(best_v)
            remaining.remove(best_v)
            ins = [u for (u, d) in adj if d == best_v]
            outs = [t for (s, t) in adj if s == best_v]
            adj = {(s, d) for (s, d) in adj if s != best_v and d != best_v}
            for u in ins:
                for t in outs:
                    budget.charge(1)
                    adj.add((u, t))
            budget.note_memory(len(elim_order) + len(remaining) + len(adj))
        return {"elim_order": elim_order}

    # Sparse symmetric symbolic Cholesky fill-in mode.
    num_v = int(instance["num_vertices"])
    candidates = list(range(num_v))
    u_edges: set[tuple[int, int]] = set()
    for edge in instance["edges"]:
        budget.charge(1)
        a, b = int(edge[0]), int(edge[1])
        u_edges.add((a, b) if a < b else (b, a))
    budget.note_memory(num_v + len(u_edges))

    if kind == "forward_order":
        budget.charge(len(candidates))
        return {"elim_order": candidates}
    if kind == "reverse_order":
        budget.charge(len(candidates))
        return {"elim_order": list(reversed(candidates))}

    remaining = list(candidates)
    elim_order = []
    for step_idx in range(num_v):
        best_v = None
        best_key = None
        for v in remaining:
            budget.charge(1)
            nbrs = sorted({b if a == v else a for (a, b) in u_edges if a == v or b == v})
            deg = len(nbrs)
            markowitz = (deg * (deg - 1)) // 2
            fill_added = 0
            for i in range(deg):
                ni = nbrs[i]
                for j in range(i + 1, deg):
                    budget.charge(1)
                    nj = nbrs[j]
                    e = (ni, nj) if ni < nj else (nj, ni)
                    if e not in u_edges:
                        fill_added += 1
            if kind == "weighted_priority":
                w = strategy["weights"]
                sc = (
                    w[0] * float(deg)
                    + w[1] * float(deg)
                    + w[2] * float(deg)
                    + w[3] * float(markowitz)
                    + w[4] * float(fill_added)
                )
            elif score_tree is not None:
                env = {
                    "in_deg": float(deg),
                    "out_deg": float(deg),
                    "deg": float(deg),
                    "markowitz": float(markowitz),
                    "fill_added": float(fill_added),
                    "elim_step": float(step_idx),
                    "remaining": float(len(remaining)),
                    "n": float(num_v),
                }
                sc = _eval_safe_expr(score_tree, env, budget)
            elif kind == "min_markowitz":
                sc = float(markowitz)
            elif kind == "min_fill":
                sc = float(fill_added)
            else:  # min_degree
                sc = float(deg)
            cand_key = (sc, _tie_key(v))
            if best_key is None or cand_key < best_key:
                best_key = cand_key
                best_v = v
        assert best_v is not None
        elim_order.append(best_v)
        remaining.remove(best_v)
        nbrs = sorted({b if a == best_v else a for (a, b) in u_edges if a == best_v or b == best_v})
        u_edges = {(a, b) for (a, b) in u_edges if a != best_v and b != best_v}
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                budget.charge(1)
                ni, nj = nbrs[i], nbrs[j]
                u_edges.add((ni, nj) if ni < nj else (nj, ni))
        budget.note_memory(len(elim_order) + len(remaining) + len(u_edges))
    return {"elim_order": elim_order}


def execute_generator(
    program: GenAlgoProgram,
    instance: Mapping[str, Any],
    *,
    max_steps: int = DEFAULT_MAX_STEPS,
    max_memory_items: int = DEFAULT_MAX_MEMORY_ITEMS,
    max_output_bytes: int = DEFAULT_MAX_OUTPUT_BYTES,
) -> GeneratedSolution:
    """Execute a validated declarative generator on one instance under hard resource limits."""
    track = program.track_id
    inst_track = instance.get("track_id", track)
    if inst_track != track:
        raise GeneralisationError(f"Instance track {inst_track!r} does not match program track {track!r}.")

    budget = ExecutionBudget(
        max_steps=max_steps,
        max_memory_items=max_memory_items,
        max_output_bytes=max_output_bytes,
    )
    strat = program.strategy

    if track == "GEN01":
        sol = _run_gen01(strat, instance, budget)
    elif track == "GEN02":
        sol = _run_gen02(strat, instance, budget)
    elif track == "GEN03":
        sol = _run_gen03(strat, instance, budget)
    elif track == "GEN04":
        sol = _run_gen04(strat, instance, budget)
    elif track == "GEN05":
        sol = _run_gen05(strat, instance, budget)
    elif track == "GEN06":
        sol = _run_gen06(strat, instance, budget)
    else:
        raise GeneralisationError(f"Unknown track: {track!r}")

    out_bytes = budget.check_output(sol)
    sol_sha = sha256_hex(canonical_json_bytes(sol))
    return GeneratedSolution(
        track_id=track,
        instance_id=str(instance["instance_id"]),
        solution=sol,
        gen_ops=budget.gen_ops,
        peak_memory_items=budget.peak_memory_items,
        output_bytes=out_bytes,
        solution_sha256=sol_sha,
    )
