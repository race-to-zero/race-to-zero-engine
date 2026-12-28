# SPDX-License-Identifier: Apache-2.0
"""Safe `.obean` v1 optimiser-strategy profile, validator, interpreter, and mutator.

`.obean` v1 is a compatible restricted Bean profile (`#@obean version=1` /
`#@kind obean`) separating expressive meta-optimisation mathematics (population
dynamics, mutation/recombination, adaptive acceptance, annealing schedules,
momentum/memory, covariance/step adaptation, islands/migration, novelty weight,
surrogate blending, restart policy, and dynamic budget split) from execution
authority (project-owned `eval_objective` budget ONLY — zero callbacks, zero
evaluator access, zero FS/network/exec/imports).
"""

from __future__ import annotations

import ast
import copy
from dataclasses import dataclass
import json
import math
import random
import re
from typing import Any, Mapping, Sequence

from .interface import (
    EvaluationFeedback,
    EvaluationRequest,
    Optimiser,
    OptimiserCapabilities,
    OptimiserState,
    SearchSpace,
    canonical_json_bytes,
    rng_state_from_json,
    rng_state_to_json,
    sha256_hex,
)
from .library import (
    ALL_SPACES,
    _behavior_descriptor,
    _continuous_spans,
    _crossover_candidates,
    _mutate_candidate,
)

OBEAN_VERSION = 1
OBEAN_SCHEMA_VERSION = "rtz-obean-v1"
MAX_OBEAN_BYTES = 16_384
MAX_OBEAN_LINES = 256
MAX_OBEAN_DEPTH = 12
MAX_OBEAN_EXPR_LEN = 160
MAX_OBEAN_EXPR_NODES = 32
REQUIRED_OBEAN_HEADERS: tuple[str, ...] = (
    "obean",
    "kind",
    "name",
    "parent",
    "capabilities",
)

_HEADER_RE = re.compile(r"^#@([a-z_]+)\s+(.+?)\s*$")
_IDENT_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")
_FORBIDDEN_TEXT_RE = re.compile(
    r"(?:\b(?:exec|eval|import|open|subprocess|socket|callback|hook|oracle|assume|extern|"
    r"evaluator_source|hidden_optima|lambda|class|def|__import__|globals|locals)\b|"
    r"(?:https?|file|ftp|ssh)://|\.\.|__|(?<![A-Za-z0-9_])(?:NaN|-?Infinity)(?![A-Za-z0-9_]))",
    re.IGNORECASE,
)

_ALLOWED_TOP_KEYS: frozenset[str] = frozenset(
    {
        "schema_version",
        "strategy_id",
        "description",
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
        "bean_expr_clauses",
    }
)
_ALLOWED_EXPR_VARS: frozenset[str] = frozenset(
    {"step", "progress", "temp", "delta", "accept_rate", "scale", "stale", "pi", "e"}
)
_ALLOWED_EXPR_FUNCS: dict[str, Any] = {
    "min": min,
    "max": max,
    "abs": abs,
    "exp": lambda x: math.exp(max(-700.0, min(700.0, float(x)))),
    "log": lambda x: math.log(max(1e-12, float(x))),
    "cos": math.cos,
    "sin": math.sin,
    "sqrt": lambda x: math.sqrt(max(0.0, float(x))),
}


class ObeanError(ValueError):
    """Raised when an `.obean` v1 document fails format, safety, or bound validation."""


@dataclass(frozen=True)
class ObeanHeader:
    version: int
    kind: str
    name: str
    parent: str | None
    capabilities: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "version": self.version,
            "kind": self.kind,
            "name": self.name,
            "parent": self.parent,
            "capabilities": self.capabilities,
        }


@dataclass(frozen=True)
class ObeanProgram:
    header: ObeanHeader
    spec: dict[str, Any]
    canonical_text: str
    sha256: str


@dataclass(frozen=True)
class ObeanValidationResult:
    valid: bool
    sha256: str
    errors: tuple[str, ...]
    ast_checked: bool
    bounds: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return {
            "valid": self.valid,
            "sha256": self.sha256,
            "errors": list(self.errors),
            "ast_checked": self.ast_checked,
            "bounds": self.bounds,
        }


def _format_obean(
    *,
    name: str,
    parent: str | None,
    spec: Mapping[str, Any],
) -> str:
    body = json.dumps(spec, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False)
    return (
        f"#@obean version={OBEAN_VERSION}\n"
        "#@kind obean\n"
        f"#@name {name}\n"
        f"#@parent {parent if parent else 'none'}\n"
        "#@capabilities eval_objective\n"
        f"{body}\n"
    )


def _base_spec(strategy_id: str, description: str, **overrides: Any) -> dict[str, Any]:
    spec: dict[str, Any] = {
        "schema_version": OBEAN_SCHEMA_VERSION,
        "strategy_id": strategy_id,
        "description": description,
        "population_size": 1,
        "elite_count": 1,
        "num_islands": 1,
        "migration_interval": 16,
        "migration_rate": 0.0,
        "mutation": {
            "scale": 0.12,
            "rate": 0.5,
            "swap_count": 1,
            "adaptive_step": False,
            "kind_weights": {"gaussian": 1.0, "swap": 1.0, "scramble": 0.2, "coordinate": 0.3},
        },
        "recombination": {"enabled": False, "rate": 0.0, "blend_alpha": 0.5, "mode": "none"},
        "acceptance": {"kind": "metropolis", "threshold": 0.0},
        "schedule": {"kind": "constant", "temp_start": 1.0, "temp_end": 1.0, "decay": 1.0},
        "memory": {
            "momentum": 0.0,
            "history_window": 16,
            "covariance_adapt": False,
            "step_adapt_rate": 0.05,
            "target_accept_rate": 0.25,
        },
        "diversity": {"novelty_weight": 0.0, "archive_bins": 4},
        "surrogate": {"enabled": False, "blend_weight": 0.0, "min_samples": 8},
        "exploration_split": {"explore_fraction": 0.2, "exploit_fraction": 0.8, "dynamic_shift": 0.0},
        "restart": {"stale_steps": 64, "keep_best": True},
        "budget_split": {"warmup_fraction": 0.1, "search_fraction": 0.7, "refine_fraction": 0.2},
        "state_budget": {"max_state_bytes": 32_768, "max_history_entries": 64},
    }
    for k, v in overrides.items():
        if isinstance(v, dict) and isinstance(spec.get(k), dict):
            spec[k] = {**spec[k], **v}
        else:
            spec[k] = v
    return spec


BUILTIN_OBEAN_PROGRAMS: dict[str, str] = {
    "obean_metropolis_v1": _format_obean(
        name="obean_metropolis_v1",
        parent=None,
        spec=_base_spec(
            "obean_metropolis_v1",
            "Single-chain Metropolis with bounded acceptance history and mild step adaptation.",
            acceptance={"kind": "metropolis", "threshold": 0.0},
            schedule={"kind": "constant", "temp_start": 0.8, "temp_end": 0.8, "decay": 1.0},
            mutation={"scale": 0.1, "rate": 0.5, "swap_count": 1, "adaptive_step": True},
        ),
    ),
    "obean_sa_adaptive_v1": _format_obean(
        name="obean_sa_adaptive_v1",
        parent=None,
        spec=_base_spec(
            "obean_sa_adaptive_v1",
            "Adaptive simulated annealing with cosine/exp cooling, restart policy, and archive diversity.",
            acceptance={"kind": "boltzmann", "threshold": 0.0, "expr": "exp(-delta / max(temp, 0.001))"},
            schedule={
                "kind": "adaptive",
                "temp_start": 4.0,
                "temp_end": 0.05,
                "decay": 0.94,
                "cooldown_expr": "max(0.05, temp * (0.94 + 0.03 * (1 - accept_rate)))",
            },
            mutation={"scale": 0.14, "rate": 0.6, "swap_count": 1, "adaptive_step": True},
            diversity={"novelty_weight": 0.15, "archive_bins": 4},
            restart={"stale_steps": 24, "keep_best": True},
            bean_expr_clauses={"step_mod": "max(0.01, min(1.0, scale * (1.0 - 0.5 * progress)))"},
        ),
    ),
    "obean_es_momentum_v1": _format_obean(
        name="obean_es_momentum_v1",
        parent=None,
        spec=_base_spec(
            "obean_es_momentum_v1",
            "Multi-island momentum evolution strategy with recombination, step adaptation, and novelty weighting.",
            population_size=12,
            elite_count=4,
            num_islands=2,
            migration_interval=10,
            migration_rate=0.25,
            mutation={"scale": 0.15, "rate": 0.45, "swap_count": 1, "adaptive_step": True},
            recombination={"enabled": True, "rate": 0.6, "blend_alpha": 0.5, "mode": "arithmetic"},
            acceptance={"kind": "archive", "threshold": 0.0},
            schedule={"kind": "cosine", "temp_start": 1.5, "temp_end": 0.1, "decay": 0.96},
            memory={
                "momentum": 0.45,
                "history_window": 32,
                "covariance_adapt": True,
                "step_adapt_rate": 0.1,
                "target_accept_rate": 0.25,
            },
            diversity={"novelty_weight": 0.2, "archive_bins": 4},
            exploration_split={"explore_fraction": 0.3, "exploit_fraction": 0.7, "dynamic_shift": -0.2},
            restart={"stale_steps": 32, "keep_best": True},
        ),
    ),
}


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise ObeanError(f"Duplicate JSON key rejected in .obean: {key!r}")
        out[key] = val
    return out


def _reject_non_finite(token: str) -> Any:
    raise ObeanError(f"Non-finite JSON constant rejected in .obean: {token!r}")


def _validate_safe_expr(expr: str, *, context: str) -> ast.Expression:
    if not isinstance(expr, str) or not expr.strip():
        raise ObeanError(f"{context} must be a non-empty string")
    if len(expr) > MAX_OBEAN_EXPR_LEN:
        raise ObeanError(f"{context} length exceeds {MAX_OBEAN_EXPR_LEN}")
    if _FORBIDDEN_TEXT_RE.search(expr):
        raise ObeanError(f"Forbidden token in {context}: {expr!r}")
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError as exc:
        raise ObeanError(f"Invalid expression syntax in {context}: {exc}") from exc

    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if node_count > MAX_OBEAN_EXPR_NODES:
            raise ObeanError(f"{context} exceeds {MAX_OBEAN_EXPR_NODES} AST nodes")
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
                raise ObeanError(f"Disallowed binary op in {context}: {type(node.op).__name__}")
            continue
        if isinstance(node, ast.UnaryOp):
            if not isinstance(node.op, (ast.UAdd, ast.USub)):
                raise ObeanError(f"Disallowed unary op in {context}: {type(node.op).__name__}")
            continue
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
                raise ObeanError(f"Disallowed constant type in {context}: {type(node.value).__name__}")
            if not math.isfinite(float(node.value)):
                raise ObeanError(f"Non-finite constant in {context}")
            continue
        if isinstance(node, ast.Name):
            if node.id not in _ALLOWED_EXPR_VARS and node.id not in _ALLOWED_EXPR_FUNCS:
                raise ObeanError(f"Disallowed identifier {node.id!r} in {context}")
            continue
        if isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name) or node.func.id not in _ALLOWED_EXPR_FUNCS:
                raise ObeanError(f"Disallowed call in {context}")
            if node.keywords:
                raise ObeanError(f"Keyword arguments disallowed in {context}")
            continue
        raise ObeanError(f"Disallowed AST node {type(node).__name__} in {context}")
    return tree


def _eval_safe_expr(tree: ast.Expression, env: Mapping[str, float]) -> float:
    def _eval(node: ast.AST) -> float:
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
                return a / (b if abs(b) > 1e-12 else (1e-12 if b >= 0 else -1e-12))
            if isinstance(node.op, ast.Pow):
                b_clamped = max(-4.0, min(4.0, b))
                return math.pow(max(0.0, a), b_clamped) if a < 0 and not b_clamped.is_integer() else math.pow(max(-1e3, min(1e3, a)), b_clamped)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            fn = _ALLOWED_EXPR_FUNCS[node.func.id]
            args = [_eval(a) for a in node.args]
            return float(fn(*args))
        return 0.0

    val = _eval(tree)
    return val if math.isfinite(val) else 0.0


def _json_depth(obj: Any, cur: int = 0) -> int:
    if cur > MAX_OBEAN_DEPTH:
        raise ObeanError(f".obean JSON depth exceeds {MAX_OBEAN_DEPTH}")
    if isinstance(obj, dict):
        return max((_json_depth(v, cur + 1) for v in obj.values()), default=cur)
    if isinstance(obj, list):
        return max((_json_depth(v, cur + 1) for v in obj), default=cur)
    return cur


def _req_keys(obj: Any, allowed: frozenset[str], required: frozenset[str], ctx: str) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping):
        raise ObeanError(f"{ctx} must be an object")
    keys = set(obj.keys())
    unknown = sorted(keys - allowed)
    if unknown:
        raise ObeanError(f"Unknown key(s) in {ctx}: {unknown}")
    missing = sorted(required - keys)
    if missing:
        raise ObeanError(f"Missing key(s) in {ctx}: {missing}")
    return obj


def _req_num(v: Any, name: str, lo: float, hi: float, *, strict_lo: bool = False, strict_hi: bool = False) -> float:
    if isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(float(v)):
        raise ObeanError(f"{name} must be a finite number")
    fv = float(v)
    if (fv <= lo if strict_lo else fv < lo) or (fv >= hi if strict_hi else fv > hi):
        raise ObeanError(f"{name}={fv} out of bounds")
    return fv


def _req_int(v: Any, name: str, lo: int, hi: int) -> int:
    if isinstance(v, bool) or not isinstance(v, int):
        raise ObeanError(f"{name} must be an integer")
    if v < lo or v > hi:
        raise ObeanError(f"{name}={v} out of bounds [{lo}, {hi}]")
    return v


def _req_bool(v: Any, name: str) -> bool:
    if not isinstance(v, bool):
        raise ObeanError(f"{name} must be a boolean")
    return v


def _validate_spec_dict(spec: Mapping[str, Any]) -> dict[str, Any]:
    req_top = _ALLOWED_TOP_KEYS - {"description", "bean_expr_clauses"}
    _req_keys(spec, _ALLOWED_TOP_KEYS, req_top, "obean_spec")
    if spec["schema_version"] != OBEAN_SCHEMA_VERSION:
        raise ObeanError(f"Unsupported schema_version: {spec['schema_version']!r}")
    if not isinstance(spec["strategy_id"], str) or not _IDENT_RE.match(spec["strategy_id"]):
        raise ObeanError(f"Invalid strategy_id: {spec['strategy_id']!r}")
    if "description" in spec and (not isinstance(spec["description"], str) or len(spec["description"]) > 240):
        raise ObeanError("description must be a string <= 240 chars")

    pop_size = _req_int(spec["population_size"], "population_size", 1, 64)
    elite_count = _req_int(spec["elite_count"], "elite_count", 1, 16)
    if elite_count > pop_size:
        raise ObeanError("elite_count cannot exceed population_size")
    _req_int(spec["num_islands"], "num_islands", 1, 8)
    _req_int(spec["migration_interval"], "migration_interval", 1, 100)
    _req_num(spec["migration_rate"], "migration_rate", 0.0, 1.0)

    mut = _req_keys(
        spec["mutation"],
        frozenset({"scale", "rate", "swap_count", "adaptive_step", "kind_weights"}),
        frozenset({"scale", "rate", "swap_count", "adaptive_step", "kind_weights"}),
        "mutation",
    )
    _req_num(mut["scale"], "mutation.scale", 0.0, 1.0, strict_lo=True)
    _req_num(mut["rate"], "mutation.rate", 0.0, 1.0)
    _req_int(mut["swap_count"], "mutation.swap_count", 1, 8)
    _req_bool(mut["adaptive_step"], "mutation.adaptive_step")
    kw_keys = frozenset({"gaussian", "swap", "scramble", "coordinate"})
    kw = _req_keys(mut["kind_weights"], kw_keys, kw_keys, "mutation.kind_weights")
    for k in kw_keys:
        _req_num(kw[k], f"mutation.kind_weights.{k}", 0.0, 10.0)

    rec = _req_keys(
        spec["recombination"],
        frozenset({"enabled", "rate", "blend_alpha", "mode"}),
        frozenset({"enabled", "rate", "blend_alpha", "mode"}),
        "recombination",
    )
    _req_bool(rec["enabled"], "recombination.enabled")
    _req_num(rec["rate"], "recombination.rate", 0.0, 1.0)
    _req_num(rec["blend_alpha"], "recombination.blend_alpha", 0.0, 1.0)
    if rec["mode"] not in ("none", "arithmetic", "uniform", "order"):
        raise ObeanError(f"Invalid recombination.mode: {rec['mode']!r}")

    acc = _req_keys(
        spec["acceptance"],
        frozenset({"kind", "threshold", "expr"}),
        frozenset({"kind", "threshold"}),
        "acceptance",
    )
    if acc["kind"] not in ("greedy", "metropolis", "threshold", "boltzmann", "archive"):
        raise ObeanError(f"Invalid acceptance.kind: {acc['kind']!r}")
    _req_num(acc["threshold"], "acceptance.threshold", 0.0, 1000.0)
    if "expr" in acc:
        _validate_safe_expr(acc["expr"], context="acceptance.expr")

    sch = _req_keys(
        spec["schedule"],
        frozenset({"kind", "temp_start", "temp_end", "decay", "cooldown_expr"}),
        frozenset({"kind", "temp_start", "temp_end", "decay"}),
        "schedule",
    )
    if sch["kind"] not in ("constant", "linear", "exponential", "cosine", "adaptive"):
        raise ObeanError(f"Invalid schedule.kind: {sch['kind']!r}")
    _req_num(sch["temp_start"], "schedule.temp_start", 0.0, 10_000.0, strict_lo=True)
    _req_num(sch["temp_end"], "schedule.temp_end", 0.0, 10_000.0, strict_lo=True)
    _req_num(sch["decay"], "schedule.decay", 0.0, 1.0, strict_lo=True)
    if "cooldown_expr" in sch:
        _validate_safe_expr(sch["cooldown_expr"], context="schedule.cooldown_expr")

    mem = _req_keys(
        spec["memory"],
        frozenset({"momentum", "history_window", "covariance_adapt", "step_adapt_rate", "target_accept_rate"}),
        frozenset({"momentum", "history_window", "covariance_adapt", "step_adapt_rate", "target_accept_rate"}),
        "memory",
    )
    _req_num(mem["momentum"], "memory.momentum", 0.0, 0.99)
    _req_int(mem["history_window"], "memory.history_window", 1, 64)
    _req_bool(mem["covariance_adapt"], "memory.covariance_adapt")
    _req_num(mem["step_adapt_rate"], "memory.step_adapt_rate", 0.0, 0.5)
    _req_num(mem["target_accept_rate"], "memory.target_accept_rate", 0.0, 1.0, strict_lo=True, strict_hi=True)

    div = _req_keys(spec["diversity"], frozenset({"novelty_weight", "archive_bins"}), frozenset({"novelty_weight", "archive_bins"}), "diversity")
    _req_num(div["novelty_weight"], "diversity.novelty_weight", 0.0, 1.0)
    _req_int(div["archive_bins"], "diversity.archive_bins", 1, 64)

    sur = _req_keys(spec["surrogate"], frozenset({"enabled", "blend_weight", "min_samples"}), frozenset({"enabled", "blend_weight", "min_samples"}), "surrogate")
    _req_bool(sur["enabled"], "surrogate.enabled")
    _req_num(sur["blend_weight"], "surrogate.blend_weight", 0.0, 1.0)
    _req_int(sur["min_samples"], "surrogate.min_samples", 2, 64)

    exp_s = _req_keys(spec["exploration_split"], frozenset({"explore_fraction", "exploit_fraction", "dynamic_shift"}), frozenset({"explore_fraction", "exploit_fraction", "dynamic_shift"}), "exploration_split")
    _req_num(exp_s["explore_fraction"], "exploration_split.explore_fraction", 0.0, 1.0)
    _req_num(exp_s["exploit_fraction"], "exploration_split.exploit_fraction", 0.0, 1.0)
    _req_num(exp_s["dynamic_shift"], "exploration_split.dynamic_shift", -1.0, 1.0)

    rst = _req_keys(spec["restart"], frozenset({"stale_steps", "keep_best"}), frozenset({"stale_steps", "keep_best"}), "restart")
    _req_int(rst["stale_steps"], "restart.stale_steps", 1, 1000)
    _req_bool(rst["keep_best"], "restart.keep_best")

    bs = _req_keys(spec["budget_split"], frozenset({"warmup_fraction", "search_fraction", "refine_fraction"}), frozenset({"warmup_fraction", "search_fraction", "refine_fraction"}), "budget_split")
    _req_num(bs["warmup_fraction"], "budget_split.warmup_fraction", 0.0, 1.0)
    _req_num(bs["search_fraction"], "budget_split.search_fraction", 0.0, 1.0)
    _req_num(bs["refine_fraction"], "budget_split.refine_fraction", 0.0, 1.0)

    sb = _req_keys(spec["state_budget"], frozenset({"max_state_bytes", "max_history_entries"}), frozenset({"max_state_bytes", "max_history_entries"}), "state_budget")
    max_sb = _req_int(sb["max_state_bytes"], "state_budget.max_state_bytes", 256, 65_536)
    max_he = _req_int(sb["max_history_entries"], "state_budget.max_history_entries", 1, 64)

    if "bean_expr_clauses" in spec:
        clauses = spec["bean_expr_clauses"]
        if not isinstance(clauses, Mapping) or len(clauses) > 16:
            raise ObeanError("bean_expr_clauses must be a mapping of <= 16 expressions")
        for ck, cv in clauses.items():
            if not isinstance(ck, str) or not _IDENT_RE.match(ck):
                raise ObeanError(f"Invalid bean_expr_clauses key: {ck!r}")
            _validate_safe_expr(cv, context=f"bean_expr_clauses.{ck}")

    return {
        "max_bytes": MAX_OBEAN_BYTES,
        "max_lines": MAX_OBEAN_LINES,
        "max_state_bytes": max_sb,
        "max_history_entries": max_he,
        "population_size": pop_size,
    }


def parse_obean(text: str | bytes) -> ObeanProgram:
    """Parse and validate a `.obean` v1 document into canonical form."""
    if isinstance(text, (bytes, bytearray)):
        raw_bytes = bytes(text)
        if raw_bytes.startswith(b"\xef\xbb\xbf"):
            raise ObeanError("UTF-8 BOM forbidden in .obean")
        if b"\x00" in raw_bytes:
            raise ObeanError("NUL byte forbidden in .obean")
        if len(raw_bytes) > MAX_OBEAN_BYTES:
            raise ObeanError(f".obean size {len(raw_bytes)} exceeds {MAX_OBEAN_BYTES}")
        decoded = raw_bytes.decode("utf-8")
    elif isinstance(text, str):
        if text.startswith("\ufeff") or "\x00" in text:
            raise ObeanError("BOM/NUL byte forbidden in .obean")
        if len(text.encode("utf-8")) > MAX_OBEAN_BYTES:
            raise ObeanError(f".obean size exceeds {MAX_OBEAN_BYTES}")
        decoded = text
    else:
        raise ObeanError(f"Expected str or bytes for .obean, got {type(text).__name__}")

    norm = decoded.replace("\r\n", "\n").replace("\r", "\n")
    lines = norm.split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    if len(lines) > MAX_OBEAN_LINES:
        raise ObeanError(f".obean line count {len(lines)} exceeds {MAX_OBEAN_LINES}")
    if len(lines) < len(REQUIRED_OBEAN_HEADERS) + 1:
        raise ObeanError(".obean must include all 5 #@ header lines plus JSON body")

    seen: dict[str, str] = {}
    for i in range(len(REQUIRED_OBEAN_HEADERS)):
        m = _HEADER_RE.match(lines[i])
        if not m:
            raise ObeanError(f"Invalid header line {i + 1}: {lines[i]!r}")
        k, v = m.group(1), m.group(2)
        if k not in REQUIRED_OBEAN_HEADERS or k in seen:
            raise ObeanError(f"Unknown or duplicate header directive: {k!r}")
        seen[k] = v

    if seen["obean"] != f"version={OBEAN_VERSION}":
        raise ObeanError(f"Unsupported #@obean directive: {seen['obean']!r}")
    if seen["kind"] != "obean":
        raise ObeanError(f"Invalid #@kind: {seen['kind']!r}")
    if not _IDENT_RE.match(seen["name"]):
        raise ObeanError(f"Invalid #@name: {seen['name']!r}")
    parent = None if seen["parent"] == "none" else seen["parent"]
    if parent is not None and (".." in parent or not _IDENT_RE.match(parent)):
        raise ObeanError(f"Invalid #@parent: {parent!r}")
    if seen["capabilities"] != "eval_objective":
        raise ObeanError(
            f"Only #@capabilities eval_objective is allowed, got {seen['capabilities']!r}"
        )

    body_text = "\n".join(lines[len(REQUIRED_OBEAN_HEADERS) :])
    if _FORBIDDEN_TEXT_RE.search(body_text):
        raise ObeanError("Forbidden token rejected in .obean body")
    try:
        spec = json.loads(
            body_text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_non_finite,
        )
    except ObeanError:
        raise
    except json.JSONDecodeError as exc:
        raise ObeanError(f"Invalid JSON in .obean body: {exc}") from exc

    _json_depth(spec, 0)
    _validate_spec_dict(spec)
    header = ObeanHeader(OBEAN_VERSION, "obean", seen["name"], parent, "eval_objective")
    canonical = _format_obean(name=header.name, parent=header.parent, spec=spec)
    return ObeanProgram(
        header=header,
        spec=spec,
        canonical_text=canonical,
        sha256=sha256_hex(canonical.encode("utf-8")),
    )


def validate_obean(text: str | bytes) -> ObeanValidationResult:
    """Validate an `.obean` v1 document without raising on untrusted input."""
    try:
        prog = parse_obean(text)
    except (ObeanError, UnicodeDecodeError, ValueError) as exc:
        raw_b = text if isinstance(text, bytes) else str(text).encode("utf-8", errors="replace")
        return ObeanValidationResult(
            valid=False,
            sha256=sha256_hex(raw_b),
            errors=(str(exc),),
            ast_checked=False,
            bounds={},
        )
    bounds = _validate_spec_dict(prog.spec)
    return ObeanValidationResult(
        valid=True,
        sha256=prog.sha256,
        errors=(),
        ast_checked=True,
        bounds=bounds,
    )


def mutate_obean_program(
    obean_text: str,
    rng: random.Random,
    *,
    mutation_kind: str | None = None,
    parent_id: str | None = None,
) -> str:
    """Produce a valid canonical `.obean` v1 successor referencing immutable parent SHA-256."""
    parent_prog = parse_obean(obean_text)
    spec = copy.deepcopy(parent_prog.spec)
    kinds = (
        "mutation_scale",
        "schedule",
        "acceptance",
        "population",
        "memory",
        "diversity",
        "recombination",
        "restart",
    )
    choice = mutation_kind if mutation_kind in kinds else rng.choice(kinds)

    if choice == "mutation_scale":
        cur = float(spec["mutation"]["scale"])
        spec["mutation"]["scale"] = round(max(0.01, min(0.6, cur * rng.uniform(0.6, 1.5))), 4)
        spec["mutation"]["swap_count"] = rng.choice((1, 2, 3))
    elif choice == "schedule":
        spec["schedule"]["kind"] = rng.choice(("constant", "linear", "exponential", "cosine", "adaptive"))
        spec["schedule"]["temp_start"] = round(max(0.1, min(20.0, float(spec["schedule"]["temp_start"]) * rng.uniform(0.6, 1.6))), 4)
        spec["schedule"]["decay"] = round(max(0.75, min(0.995, float(spec["schedule"]["decay"]) + rng.uniform(-0.04, 0.04))), 4)
    elif choice == "acceptance":
        spec["acceptance"]["kind"] = rng.choice(("greedy", "metropolis", "threshold", "boltzmann", "archive"))
        if spec["acceptance"]["kind"] == "threshold":
            spec["acceptance"]["threshold"] = round(rng.uniform(0.01, 2.0), 4)
        else:
            spec["acceptance"]["threshold"] = 0.0
    elif choice == "population":
        pop = max(1, min(32, int(spec["population_size"]) + rng.choice((-4, -2, 2, 4))))
        spec["population_size"] = pop
        spec["elite_count"] = max(1, min(pop, int(spec["elite_count"])))
    elif choice == "memory":
        spec["memory"]["momentum"] = round(max(0.0, min(0.9, float(spec["memory"]["momentum"]) + rng.uniform(-0.15, 0.15))), 4)
        spec["memory"]["covariance_adapt"] = not bool(spec["memory"]["covariance_adapt"])
    elif choice == "diversity":
        spec["diversity"]["novelty_weight"] = round(max(0.0, min(0.8, float(spec["diversity"]["novelty_weight"]) + rng.uniform(-0.1, 0.15))), 4)
        spec["diversity"]["archive_bins"] = rng.choice((2, 4, 8))
    elif choice == "recombination":
        enabled = not bool(spec["recombination"]["enabled"])
        spec["recombination"]["enabled"] = enabled
        spec["recombination"]["rate"] = round(rng.uniform(0.2, 0.9), 4) if enabled else 0.0
        spec["recombination"]["mode"] = rng.choice(("arithmetic", "uniform", "order")) if enabled else "none"
    elif choice == "restart":
        spec["restart"]["stale_steps"] = max(4, min(200, int(spec["restart"]["stale_steps"]) + rng.choice((-8, -4, 4, 8))))

    new_name = f"{parent_prog.header.name[:40]}_m{rng.randint(100, 999)}"
    spec["strategy_id"] = new_name
    ref_parent = parent_id if parent_id is not None else parent_prog.sha256[:16]
    candidate = _format_obean(name=new_name, parent=ref_parent, spec=spec)
    return parse_obean(candidate).canonical_text


class ObeanOptimiser(Optimiser):
    """Deterministic interpreter executing a validated Safe `.obean` v1 strategy."""

    def __init__(self, obean_text: str, space: SearchSpace, *, seed: int = 0) -> None:
        super().__init__(space, seed=seed)
        res = validate_obean(obean_text)
        if not res.valid:
            raise ObeanError("Invalid .obean program: " + "; ".join(res.errors))
        self.program = parse_obean(obean_text)
        self._spec = self.program.spec
        self._acc_expr = (
            _validate_safe_expr(self._spec["acceptance"]["expr"], context="acceptance.expr")
            if "expr" in self._spec["acceptance"]
            else None
        )
        self._cool_expr = (
            _validate_safe_expr(self._spec["schedule"]["cooldown_expr"], context="schedule.cooldown_expr")
            if "cooldown_expr" in self._spec["schedule"]
            else None
        )
        self._init_runtime_state()

    def _init_runtime_state(self) -> None:
        self._pop: list[tuple[float, Any]] = []
        self._cur: Any = None
        self._cur_obj: float | None = None
        self._temp = float(self._spec["schedule"]["temp_start"])
        self._scale = float(self._spec["mutation"]["scale"])
        self._momentum_vec = [0.0] * self.space.dimension
        self._accept_history: list[int] = []
        self._stale = 0
        self._archive: dict[str, tuple[float, Any]] = {}

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._init_runtime_state()

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities(
            name=f"obean:{self.program.header.name}",
            family="obean_meta",
            supported_spaces=ALL_SPACES,
            requires_population=int(self._spec["population_size"]) > 1,
            requires_gradients=False,
            supports_batch=True,
            supports_checkpoint=True,
            availability="available",
            compute_notes=f"Safe .obean v1 sha256={self.program.sha256[:12]} (CPU-only stdlib)",
            is_fallback=False,
        )

    def _current_temp(self) -> float:
        sch = self._spec["schedule"]
        kind = sch["kind"]
        t0, t1, decay = float(sch["temp_start"]), float(sch["temp_end"]), float(sch["decay"])
        progress = min(1.0, self._step / 100.0)
        if kind == "constant":
            return t0
        if kind == "linear":
            return max(t1, t0 + (t1 - t0) * progress)
        if kind == "cosine":
            return max(t1, t1 + 0.5 * (t0 - t1) * (1.0 + math.cos(math.pi * progress)))
        if kind == "adaptive" and self._cool_expr is not None:
            acc_rate = (sum(self._accept_history) / len(self._accept_history)) if self._accept_history else 0.5
            env = {
                "step": float(self._step),
                "progress": progress,
                "temp": self._temp,
                "accept_rate": acc_rate,
                "scale": self._scale,
                "stale": float(self._stale),
                "pi": math.pi,
                "e": math.e,
            }
            return max(1e-6, min(10_000.0, _eval_safe_expr(self._cool_expr, env)))
        return max(t1, t0 * (decay ** self._step))

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        pop_target = int(self._spec["population_size"])
        rec = self._spec["recombination"]
        mut = self._spec["mutation"]
        rst_stale = int(self._spec["restart"]["stale_steps"])
        reqs: list[EvaluationRequest] = []

        for _ in range(max(1, n)):
            if self._cur is None or (len(self._pop) < pop_target and self._step < pop_target) or self._stale >= rst_stale:
                tag = "restart" if self._stale >= rst_stale else "init"
                if tag == "restart":
                    self._stale = 0
                reqs.append(EvaluationRequest(self.space.sample(self._rng), tag=tag))
                continue

            if pop_target > 1 and self._pop:
                parent = self._pop[self._rng.randrange(min(len(self._pop), max(1, int(self._spec["elite_count"]))))][1]
                if rec["enabled"] and len(self._pop) >= 2 and self._rng.random() < float(rec["rate"]):
                    mate = self._pop[self._rng.randrange(len(self._pop))][1]
                    parent = _crossover_candidates(self.space, parent, mate, self._rng)
            elif self._spec["diversity"]["novelty_weight"] > 0 and self._archive and self._rng.random() < float(self._spec["diversity"]["novelty_weight"]):
                key = self._rng.choice(sorted(self._archive.keys()))
                parent = self._archive[key][1]
            else:
                parent = self._cur

            cand = _mutate_candidate(
                self.space,
                parent,
                self._rng,
                scale=self._scale,
                rate=float(mut["rate"]),
                swap_count=int(mut["swap_count"]),
            )
            if self.space.space_type == "continuous" and float(self._spec["memory"]["momentum"]) > 0:
                mom = float(self._spec["memory"]["momentum"])
                spans = _continuous_spans(self.space)
                cand = [
                    float(c) + mom * self._momentum_vec[i] * spans[i]
                    for i, c in enumerate(cand)
                ]
                cand = self.space.clip_or_repair(cand, self._rng)
            reqs.append(EvaluationRequest(cand, tag="obean"))
        return reqs

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        acc_spec = self._spec["acceptance"]
        acc_kind = acc_spec["kind"]
        hist_win = int(self._spec["memory"]["history_window"])
        pop_cap = int(self._spec["population_size"])
        bins = int(self._spec["diversity"]["archive_bins"])
        adapt_rate = float(self._spec["memory"]["step_adapt_rate"])
        target_acc = float(self._spec["memory"]["target_accept_rate"])

        for req, fb in zip(requests, feedbacks):
            self._step += 1
            prev_best = self._best_objective
            fb_ok = (
                fb.valid is True
                and not isinstance(fb.objective, bool)
                and isinstance(fb.objective, (int, float))
                and math.isfinite(float(fb.objective))
            )
            improved_best = self._update_best(req.candidate, fb) if fb_ok else False
            accepted = False

            if not fb_ok:
                self._stale += 1
                self._accept_history.append(0)
            else:
                obj = float(fb.objective)
                # Update diversity archive.
                key = ",".join(str(x) for x in _behavior_descriptor(self.space, req.candidate, max(2, bins)))
                prev_arch = self._archive.get(key)
                if prev_arch is None or obj < prev_arch[0]:
                    self._archive[key] = (obj, copy.deepcopy(req.candidate))
                    if len(self._archive) > 32:
                        worst_k = max(self._archive.keys(), key=lambda k: self._archive[k][0])
                        del self._archive[worst_k]

                self._temp = self._current_temp()
                if self._cur_obj is None:
                    accepted = True
                else:
                    delta = obj - self._cur_obj
                    if delta <= 0.0:
                        accepted = True
                    elif acc_kind == "greedy":
                        accepted = False
                    elif acc_kind == "threshold":
                        accepted = delta <= float(acc_spec["threshold"])
                    elif acc_kind == "archive":
                        accepted = prev_arch is None or obj < prev_arch[0]
                    elif acc_kind == "boltzmann" and self._acc_expr is not None:
                        env = {
                            "step": float(self._step),
                            "progress": min(1.0, self._step / 100.0),
                            "temp": max(1e-6, self._temp),
                            "delta": delta,
                            "accept_rate": (sum(self._accept_history) / len(self._accept_history)) if self._accept_history else 0.5,
                            "scale": self._scale,
                            "stale": float(self._stale),
                            "pi": math.pi,
                            "e": math.e,
                        }
                        prob = max(0.0, min(1.0, _eval_safe_expr(self._acc_expr, env)))
                        accepted = self._rng.random() < prob
                    else:
                        accepted = self._rng.random() < math.exp(-min(700.0, delta / max(1e-6, self._temp)))

                if accepted:
                    if (
                        self.space.space_type == "continuous"
                        and self._cur is not None
                        and float(self._spec["memory"]["momentum"]) > 0
                    ):
                        spans = _continuous_spans(self.space)
                        self._momentum_vec = [
                            0.5 * self._momentum_vec[i] + 0.5 * ((float(req.candidate[i]) - float(self._cur[i])) / max(1e-9, spans[i]))
                            for i in range(self.space.dimension)
                        ]
                    self._cur = copy.deepcopy(req.candidate)
                    self._cur_obj = obj

                self._pop.append((obj, copy.deepcopy(req.candidate)))
                if len(self._pop) > max(4, pop_cap):
                    self._pop.sort(key=lambda x: x[0])
                    self._pop = self._pop[: max(4, pop_cap)]

                if improved_best or (prev_best is not None and obj < prev_best):
                    self._stale = 0
                else:
                    self._stale += 1
                self._accept_history.append(1 if accepted else 0)

            if len(self._accept_history) > hist_win:
                self._accept_history = self._accept_history[-hist_win:]

            if self._spec["mutation"]["adaptive_step"] and adapt_rate > 0 and self._accept_history:
                acc_rate = sum(self._accept_history) / len(self._accept_history)
                if acc_rate > target_acc:
                    self._scale = min(0.6, self._scale * (1.0 + adapt_rate))
                else:
                    self._scale = max(0.005, self._scale * (1.0 - adapt_rate * 0.5))

    def state_dict(self) -> OptimiserState:
        payload: dict[str, Any] = {
            "obean_sha256": self.program.sha256,
            "rng": rng_state_to_json(self._rng),
            "best_candidate": self._best_candidate,
            "best_objective": self._best_objective,
            "cur": self._cur,
            "cur_obj": self._cur_obj,
            "temp": self._temp,
            "scale": self._scale,
            "momentum_vec": self._momentum_vec,
            "accept_history": self._accept_history,
            "stale": self._stale,
            "pop": [[f, c] for f, c in self._pop],
            "archive": {k: [f, c] for k, (f, c) in self._archive.items()},
        }
        max_sb = int(self._spec["state_budget"]["max_state_bytes"])
        if len(canonical_json_bytes(payload)) > max_sb:
            payload["archive"] = {}
            payload["pop"] = payload["pop"][:4]
        return OptimiserState(
            name=self.capabilities.name, seed=self.seed, step=self._step, payload=payload
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        obj = state if isinstance(state, OptimiserState) else OptimiserState.from_dict(state)
        if obj.name != self.capabilities.name:
            raise ValueError(f"State name mismatch: expected {self.capabilities.name!r}, got {obj.name!r}")
        p = obj.payload
        if p.get("obean_sha256") != self.program.sha256:
            raise ValueError("State obean_sha256 mismatch")
        self.seed = obj.seed
        self._step = obj.step
        self._rng.setstate(rng_state_from_json(p["rng"]))
        self._best_candidate = copy.deepcopy(p["best_candidate"])
        self._best_objective = p["best_objective"]
        self._cur = copy.deepcopy(p["cur"])
        self._cur_obj = p["cur_obj"]
        self._temp = float(p["temp"])
        self._scale = float(p["scale"])
        self._momentum_vec = list(p["momentum_vec"])
        self._accept_history = [int(x) for x in p["accept_history"]]
        self._stale = int(p["stale"])
        self._pop = [(float(f), copy.deepcopy(c)) for f, c in p["pop"]]
        self._archive = {k: (float(v[0]), copy.deepcopy(v[1])) for k, v in p["archive"].items()}
