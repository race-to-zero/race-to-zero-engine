# SPDX-License-Identifier: Apache-2.0
"""Safe Bean v2 optimizer profile (`.sbean` `#@kind opt`), interpreter, migrator, and mutator.

Consolidates the retired `.obean` v1 format into canonical `.sbean` v2 (`#@kind opt`)
reusing `checkers.bean.sbean` for parsing, validation, AST checks, and canonicalization.
A minimal compatibility reader (`migrate_obean_to_sbean_opt` / `parse_optimiser_source`)
preserves reproducibility for legacy `.obean` v1 documents without admitting `.obean`
on new competitive submissions.

Expressive search capabilities executed deterministically within strict bounds:
  - Multi-island Parallel Tempering + Evolutionary Monte Carlo (replica ladder & MH swaps)
  - Adaptive mutation operator weights (`gaussian`, `swap`, `scramble`, `coordinate`)
  - Recombination modes (`arithmetic` with `blend_alpha`, `uniform`, `order`)
  - Diagonal covariance/step adaptation + momentum velocity
  - MAP-Elites behavioral archive + novelty-weighted parent selection
  - Pure-stdlib bounded RBF/IDW surrogate pre-screening (timed into `optimiser_overhead_s`)
  - Exploration/exploitation budget split & adaptive phase transitions
  - Live bounded math expressions (`acceptance.expr`, `schedule.cooldown_expr`, `expr_clauses`)
    using true `progress = evals_used / budget_evals`
  - Hard `state_budget.max_state_bytes` enforcement & deterministic checkpointing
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

from checkers.bean import sbean as rtz_sbean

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
SBEAN_OPT_VERSION = 2
SBEAN_OPT_KIND = "opt"
DEFAULT_OPT_RACE = "OPT-01"
MAX_OBEAN_BYTES = rtz_sbean.MAX_SBEAN_OPT_BYTES
MAX_OBEAN_LINES = rtz_sbean.MAX_SBEAN_OPT_LINES
MAX_OBEAN_DEPTH = 12
MAX_OBEAN_EXPR_LEN = rtz_sbean.MAX_SBEAN_OPT_EXPR_LEN
MAX_OBEAN_EXPR_NODES = rtz_sbean.MAX_SBEAN_OPT_EXPR_NODES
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
_ALLOWED_EXPR_FUNCS: dict[str, Any] = {
    "min": min,
    "max": max,
    "abs": abs,
    "exp": lambda x: math.exp(max(-700.0, min(700.0, float(x)))),
    "log": lambda x: math.log(max(1e-12, float(x))),
    "cos": math.cos,
    "sin": math.sin,
    "sqrt": lambda x: math.sqrt(max(0.0, float(x))),
    "if_lt": lambda a, b, t, f: float(t) if float(a) < float(b) else float(f),
}
_BASE_MUT_KINDS: tuple[str, ...] = ("gaussian", "swap", "scramble", "coordinate")
_MUT_KINDS: tuple[str, ...] = ("gaussian", "swap", "scramble", "coordinate", "reverse_2opt")
SBEAN_OPT_FEATURE_DIM = 25
_RECOMB_MODE_MAP: dict[str, float] = {
    "none": 0.0,
    "arithmetic": 0.33,
    "uniform": 0.67,
    "order": 1.0,
}


class ObeanError(ValueError):
    """Raised when an optimizer `.sbean` (`#@kind opt`) or legacy `.obean` fails validation."""


@dataclass(frozen=True)
class ObeanHeader:
    version: int
    kind: str
    name: str
    parent: str | None
    capabilities: str
    race: str = DEFAULT_OPT_RACE
    spec_version: int = 1

    def to_dict(self) -> dict[str, Any]:
        return {
            "version": self.version,
            "kind": self.kind,
            "name": self.name,
            "parent": self.parent,
            "capabilities": self.capabilities,
            "race": self.race,
            "spec_version": self.spec_version,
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
    profile: str = "sbean_v2_opt"

    def to_dict(self) -> dict[str, Any]:
        return {
            "valid": self.valid,
            "sha256": self.sha256,
            "errors": list(self.errors),
            "ast_checked": self.ast_checked,
            "bounds": self.bounds,
            "profile": self.profile,
        }


def _safe_opt_name(raw: str, max_len: int = 48) -> str:
    """Collapse repeated underscores and trim edge underscores so `_OPT_FORBIDDEN_RE` never trips on `__`."""
    cleaned = re.sub(r"_+", "_", raw.strip()).strip("_")
    cleaned = re.sub(r"[^A-Za-z0-9._-]", "_", cleaned)
    cleaned = re.sub(r"_+", "_", cleaned).strip("_.-")
    if not cleaned:
        cleaned = "opt_cand"
    if len(cleaned) > max_len:
        cleaned = cleaned[:max_len].rstrip("_.-")
    return cleaned or "opt_cand"


def _strip_legacy_meta(spec: Mapping[str, Any]) -> dict[str, Any]:
    out = copy.deepcopy(dict(spec))
    out.pop("schema_version", None)
    out.pop("strategy_id", None)
    out.pop("description", None)
    clauses = out.pop("bean_expr_clauses", None)
    if clauses is not None and "expr_clauses" not in out:
        out["expr_clauses"] = clauses
    out.setdefault("capabilities", "eval_objective")
    return out


def _format_sbean_opt(
    *,
    name: str,
    parent: str | None,
    spec: Mapping[str, Any],
    race: str = DEFAULT_OPT_RACE,
    spec_version: int = 1,
) -> str:
    clean_spec = _strip_legacy_meta(spec)
    body = rtz_sbean.format_sbean_opt_body(name, clean_spec)
    return (
        f"#@sbean version={SBEAN_OPT_VERSION}\n"
        f"#@kind {SBEAN_OPT_KIND}\n"
        f"#@race {race}\n"
        f"#@spec_version {spec_version}\n"
        f"#@parent {parent if parent else 'none'}\n"
        f"{body}"
    )


def _base_spec(**overrides: Any) -> dict[str, Any]:
    spec: dict[str, Any] = {
        "capabilities": "eval_objective",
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


BUILTIN_SBEAN_OPT_PROGRAMS: dict[str, str] = {
    "opt_metropolis_v1": _format_sbean_opt(
        name="opt_metropolis_v1",
        parent=None,
        spec=_base_spec(
            acceptance={"kind": "metropolis", "threshold": 0.0},
            schedule={"kind": "constant", "temp_start": 0.8, "temp_end": 0.8, "decay": 1.0},
            mutation={"scale": 0.1, "rate": 0.5, "swap_count": 1, "adaptive_step": True},
        ),
    ),
    "opt_sa_adaptive_v1": _format_sbean_opt(
        name="opt_sa_adaptive_v1",
        parent=None,
        spec=_base_spec(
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
            expr_clauses={"step_mod": "max(0.01, min(1.0, scale * (1.0 - 0.5 * progress)))"},
        ),
    ),
    "opt_es_momentum_v1": _format_sbean_opt(
        name="opt_es_momentum_v1",
        parent=None,
        spec=_base_spec(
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
    "opt_pt_emc_archive_v1": _format_sbean_opt(
        name="opt_pt_emc_archive_v1",
        parent=None,
        race="OPT-02",
        spec=_base_spec(
            population_size=16,
            elite_count=4,
            num_islands=4,
            migration_interval=6,
            migration_rate=0.5,
            mutation={
                "scale": 0.16,
                "rate": 0.55,
                "swap_count": 2,
                "adaptive_step": True,
                "kind_weights": {"gaussian": 1.2, "swap": 1.5, "scramble": 0.4, "coordinate": 0.8},
            },
            recombination={"enabled": True, "rate": 0.5, "blend_alpha": 0.4, "mode": "order"},
            acceptance={"kind": "metropolis", "threshold": 0.0},
            schedule={"kind": "exponential", "temp_start": 3.0, "temp_end": 0.05, "decay": 0.96},
            memory={
                "momentum": 0.2,
                "history_window": 32,
                "covariance_adapt": True,
                "step_adapt_rate": 0.08,
                "target_accept_rate": 0.3,
            },
            diversity={"novelty_weight": 0.35, "archive_bins": 6},
            exploration_split={"explore_fraction": 0.35, "exploit_fraction": 0.65, "dynamic_shift": -0.25},
            restart={"stale_steps": 28, "keep_best": True},
            budget_split={"warmup_fraction": 0.12, "search_fraction": 0.68, "refine_fraction": 0.2},
            expr_clauses={"step_mod": "max(0.015, scale * (1.0 - 0.65 * progress + 0.15 * diversity))"},
        ),
    ),
    "opt_surrogate_qd_v1": _format_sbean_opt(
        name="opt_surrogate_qd_v1",
        parent=None,
        race="OPT-01",
        spec=_base_spec(
            population_size=10,
            elite_count=4,
            num_islands=2,
            migration_interval=8,
            migration_rate=0.3,
            mutation={
                "scale": 0.14,
                "rate": 0.5,
                "swap_count": 1,
                "adaptive_step": True,
                "kind_weights": {"gaussian": 1.5, "swap": 0.8, "scramble": 0.2, "coordinate": 1.0},
            },
            recombination={"enabled": True, "rate": 0.5, "blend_alpha": 0.35, "mode": "uniform"},
            acceptance={"kind": "boltzmann", "threshold": 0.0, "expr": "exp(-delta / max(temp, 0.005))"},
            schedule={
                "kind": "adaptive",
                "temp_start": 2.0,
                "temp_end": 0.04,
                "decay": 0.95,
                "cooldown_expr": "max(0.04, temp * (0.93 + 0.05 * (1 - accept_rate)))",
            },
            memory={
                "momentum": 0.3,
                "history_window": 24,
                "covariance_adapt": True,
                "step_adapt_rate": 0.1,
                "target_accept_rate": 0.25,
            },
            diversity={"novelty_weight": 0.25, "archive_bins": 5},
            surrogate={"enabled": True, "blend_weight": 0.7, "min_samples": 6},
            exploration_split={"explore_fraction": 0.25, "exploit_fraction": 0.75, "dynamic_shift": -0.2},
            restart={"stale_steps": 24, "keep_best": True},
            budget_split={"warmup_fraction": 0.15, "search_fraction": 0.6, "refine_fraction": 0.25},
            expr_clauses={"step_mod": "max(0.01, scale * (1.0 - 0.55 * progress + 0.1 * surrogate_err))"},
        ),
    ),
}

# Compatibility aliases pointing to canonical `.sbean` v2 `#@kind opt` strings.
BUILTIN_OBEAN_PROGRAMS: dict[str, str] = {
    "obean_metropolis_v1": BUILTIN_SBEAN_OPT_PROGRAMS["opt_metropolis_v1"],
    "obean_sa_adaptive_v1": BUILTIN_SBEAN_OPT_PROGRAMS["opt_sa_adaptive_v1"],
    "obean_es_momentum_v1": BUILTIN_SBEAN_OPT_PROGRAMS["opt_es_momentum_v1"],
}


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if key in out:
            raise ObeanError(f"Duplicate JSON key rejected in legacy .obean: {key!r}")
        out[key] = val
    return out


def _reject_non_finite(token: str) -> Any:
    raise ObeanError(f"Non-finite JSON constant rejected in legacy .obean: {token!r}")


def _validate_safe_expr(expr: str, *, context: str) -> ast.Expression:
    try:
        rtz_sbean._opt_validate_expr(expr, context=context)
    except rtz_sbean.SBeanError as exc:
        raise ObeanError(str(exc)) from exc
    return ast.parse(expr, mode="eval")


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
                if a < 0 and not b_clamped.is_integer():
                    return math.pow(0.0, max(0.0, b_clamped))
                return math.pow(max(-1e3, min(1e3, a)), b_clamped)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id == "if_lt" and len(node.args) == 4:
                a_v = _eval(node.args[0])
                b_v = _eval(node.args[1])
                return _eval(node.args[2]) if a_v < b_v else _eval(node.args[3])
            fn = _ALLOWED_EXPR_FUNCS[node.func.id]
            args = [_eval(a) for a in node.args]
            return float(fn(*args))
        return 0.0

    val = _eval(tree)
    return val if math.isfinite(val) else 0.0


def _json_depth(obj: Any, cur: int = 0) -> int:
    if cur > MAX_OBEAN_DEPTH:
        raise ObeanError(f"Legacy .obean JSON depth exceeds {MAX_OBEAN_DEPTH}")
    if isinstance(obj, dict):
        return max((_json_depth(v, cur + 1) for v in obj.values()), default=cur)
    if isinstance(obj, list):
        return max((_json_depth(v, cur + 1) for v in obj), default=cur)
    return cur


def _parse_legacy_obean_to_program(
    text: str | bytes,
    *,
    race: str = DEFAULT_OPT_RACE,
    spec_version: int = 1,
) -> ObeanProgram:
    """Compatibility reader for historical `.obean` v1 documents."""
    if isinstance(text, (bytes, bytearray)):
        raw_bytes = bytes(text)
        if raw_bytes.startswith(b"\xef\xbb\xbf") or b"\x00" in raw_bytes:
            raise ObeanError("BOM/NUL byte forbidden in legacy .obean")
        if len(raw_bytes) > MAX_OBEAN_BYTES:
            raise ObeanError(f"Legacy .obean size {len(raw_bytes)} exceeds {MAX_OBEAN_BYTES}")
        decoded = raw_bytes.decode("utf-8")
    elif isinstance(text, str):
        if text.startswith("\ufeff") or "\x00" in text:
            raise ObeanError("BOM/NUL byte forbidden in legacy .obean")
        if len(text.encode("utf-8")) > MAX_OBEAN_BYTES:
            raise ObeanError(f"Legacy .obean size exceeds {MAX_OBEAN_BYTES}")
        decoded = text
    else:
        raise ObeanError(f"Expected str or bytes, got {type(text).__name__}")

    norm = decoded.replace("\r\n", "\n").replace("\r", "\n")
    lines = norm.split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    if len(lines) > MAX_OBEAN_LINES or len(lines) < len(REQUIRED_OBEAN_HEADERS) + 1:
        raise ObeanError("Invalid legacy .obean line count")

    seen: dict[str, str] = {}
    for i in range(len(REQUIRED_OBEAN_HEADERS)):
        m = _HEADER_RE.match(lines[i])
        if not m:
            raise ObeanError(f"Invalid header line {i + 1}: {lines[i]!r}")
        k, v = m.group(1), m.group(2)
        if k not in REQUIRED_OBEAN_HEADERS or k in seen:
            raise ObeanError(f"Unknown or duplicate header directive: {k!r}")
        seen[k] = v

    if seen["obean"] != f"version={OBEAN_VERSION}" or seen["kind"] != "obean":
        raise ObeanError("Unsupported legacy .obean header")
    if not _IDENT_RE.match(seen["name"]):
        raise ObeanError(f"Invalid #@name: {seen['name']!r}")
    parent = None if seen["parent"] == "none" else seen["parent"]
    if parent is not None and (".." in parent or not _IDENT_RE.match(parent)):
        raise ObeanError(f"Invalid #@parent: {parent!r}")
    if seen["capabilities"] != "eval_objective":
        raise ObeanError("Only #@capabilities eval_objective is allowed")

    body_text = "\n".join(lines[len(REQUIRED_OBEAN_HEADERS) :])
    if _FORBIDDEN_TEXT_RE.search(body_text):
        raise ObeanError("Forbidden token rejected in legacy .obean body")
    try:
        raw_spec = json.loads(
            body_text,
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_non_finite,
        )
    except ObeanError:
        raise
    except json.JSONDecodeError as exc:
        raise ObeanError(f"Invalid JSON in legacy .obean body: {exc}") from exc
    _json_depth(raw_spec, 0)
    if not isinstance(raw_spec, Mapping) or raw_spec.get("schema_version") != OBEAN_SCHEMA_VERSION:
        raise ObeanError("Unsupported legacy .obean schema_version")
    clean_spec = _strip_legacy_meta(raw_spec)
    try:
        rtz_sbean._validate_opt_spec(clean_spec)
        canonical = _format_sbean_opt(
            name=seen["name"], parent=parent, spec=clean_spec, race=race, spec_version=spec_version
        )
    except rtz_sbean.SBeanError as exc:
        raise ObeanError(str(exc)) from exc
    header = ObeanHeader(SBEAN_OPT_VERSION, SBEAN_OPT_KIND, seen["name"], parent, "eval_objective", race, spec_version)
    return ObeanProgram(
        header=header,
        spec=clean_spec,
        canonical_text=canonical,
        sha256=sha256_hex(canonical.encode("utf-8")),
    )


def migrate_obean_to_sbean_opt(
    text: str | bytes,
    *,
    race: str = DEFAULT_OPT_RACE,
    spec_version: int = 1,
) -> str:
    """Convert a historical `.obean` v1 document into canonical `.sbean` v2 (`#@kind opt`)."""
    return _parse_legacy_obean_to_program(text, race=race, spec_version=spec_version).canonical_text


def parse_optimiser_source(
    text: str | bytes,
    *,
    allow_legacy_obean: bool = False,
) -> ObeanProgram:
    """Parse canonical `.sbean` v2 (`#@kind opt`), optionally migrating legacy `.obean` v1."""
    decoded = text.decode("utf-8") if isinstance(text, (bytes, bytearray)) else text
    if not isinstance(decoded, str):
        raise ObeanError(f"Expected str or bytes, got {type(text).__name__}")
    first = decoded.lstrip().splitlines()[0].strip() if decoded.strip() else ""
    if first.startswith("#@obean "):
        if not allow_legacy_obean:
            raise ObeanError(
                "Legacy .obean format is retired; submit .sbean version=2 with #@kind opt "
                "(or use migrate_obean_to_sbean_opt for historical migration)."
            )
        return _parse_legacy_obean_to_program(text)
    try:
        doc = rtz_sbean.parse_sbean(text)
        name, spec = rtz_sbean.parse_sbean_opt(doc)
        canonical, canon_sha = rtz_sbean.canonicalize_sbean(doc)
    except (rtz_sbean.SBeanError, UnicodeDecodeError, ValueError) as exc:
        raise ObeanError(str(exc)) from exc
    header = ObeanHeader(
        version=doc.header.version,
        kind=doc.header.kind,
        name=name,
        parent=doc.header.parent,
        capabilities=str(spec["capabilities"]),
        race=doc.header.race,
        spec_version=doc.header.spec_version,
    )
    return ObeanProgram(header=header, spec=spec, canonical_text=canonical, sha256=canon_sha)


def parse_obean(text: str | bytes, *, allow_legacy_obean: bool = True) -> ObeanProgram:
    """Parse canonical `.sbean` v2 (`#@kind opt`) or legacy `.obean` v1 (compat helper)."""
    return parse_optimiser_source(text, allow_legacy_obean=allow_legacy_obean)


def validate_obean(text: str | bytes, *, allow_legacy_obean: bool = True) -> ObeanValidationResult:
    """Validate an optimizer `.sbean` v2 (`#@kind opt`) document without raising."""
    try:
        prog = parse_optimiser_source(text, allow_legacy_obean=allow_legacy_obean)
        bounds = rtz_sbean._validate_opt_spec(prog.spec)
    except (ObeanError, rtz_sbean.SBeanError, UnicodeDecodeError, ValueError) as exc:
        raw_b = text if isinstance(text, bytes) else str(text).encode("utf-8", errors="replace")
        return ObeanValidationResult(
            valid=False,
            sha256=sha256_hex(raw_b),
            errors=(str(exc),),
            ast_checked=False,
            bounds={},
            profile="invalid",
        )
    decoded = text.decode("utf-8", errors="replace") if isinstance(text, (bytes, bytearray)) else str(text)
    is_legacy = decoded.lstrip().startswith("#@obean ")
    return ObeanValidationResult(
        valid=True,
        sha256=prog.sha256,
        errors=(),
        ast_checked=True,
        bounds=bounds,
        profile="legacy_obean_v1_migrated" if is_legacy else "sbean_v2_opt",
    )


def _crossover_by_mode(
    space: SearchSpace,
    a: Any,
    b: Any,
    rng: random.Random,
    *,
    mode: str,
    blend_alpha: float,
) -> Any:
    if mode == "none":
        return copy.deepcopy(a)
    if space.space_type == "continuous":
        if mode == "arithmetic":
            w = max(0.0, min(1.0, blend_alpha))
            child = [w * float(x) + (1.0 - w) * float(y) for x, y in zip(a, b)]
            return space.clip_or_repair(child, rng)
        if mode == "uniform":
            child = [float(x) if rng.random() < blend_alpha else float(y) for x, y in zip(a, b)]
            return space.clip_or_repair(child, rng)
    if space.space_type == "permutation" and mode == "order":
        return _crossover_candidates(space, a, b, rng)
    if space.space_type == "discrete" and mode in ("uniform", "arithmetic"):
        child = [x if rng.random() < blend_alpha else y for x, y in zip(a, b)]
        return space.clip_or_repair(child, rng)
    return _crossover_candidates(space, a, b, rng)


def _mutate_by_kind(
    space: SearchSpace,
    cand: Any,
    rng: random.Random,
    *,
    kind: str,
    scale: float,
    coord_scales: Sequence[float] | None,
    rate: float,
    swap_count: int,
    coord_index: int | None = None,
) -> Any:
    if space.space_type == "continuous":
        spans = _continuous_spans(space)
        out = [float(x) for x in cand]
        if kind == "coordinate":
            i = (coord_index % len(out)) if (coord_index is not None and len(out) > 0) else rng.randrange(len(out))
            step_s = scale * (coord_scales[i] if coord_scales else 1.0)
            out[i] += rng.gauss(0.0, step_s * spans[i])
            return space.clip_or_repair(out, rng)
        if kind == "reverse_2opt" and len(out) >= 2:
            lo, hi = sorted(rng.sample(range(len(out)), 2))
            seg = list(reversed(out[lo : hi + 1]))
            for idx, val in enumerate(seg, start=lo):
                cs = coord_scales[idx] if coord_scales else 1.0
                out[idx] = val + rng.gauss(0.0, 0.35 * scale * cs * spans[idx])
            return space.clip_or_repair(out, rng)
        eff_scale = scale * (1.8 if kind == "scramble" else 1.0)
        for i in range(len(out)):
            if rng.random() < max(rate, 1.0 / max(1, len(out))):
                cs = coord_scales[i] if coord_scales else 1.0
                out[i] += rng.gauss(0.0, eff_scale * cs * spans[i])
        return space.clip_or_repair(out, rng)
    if space.space_type == "permutation":
        out_p = list(cand)
        if kind == "coordinate" and coord_index is not None and len(out_p) >= 2:
            i = coord_index % len(out_p)
            j = (i + 1) % len(out_p)
            out_p[i], out_p[j] = out_p[j], out_p[i]
            return out_p
        if kind == "reverse_2opt" and len(out_p) >= 2:
            lo, hi = sorted(rng.sample(range(len(out_p)), 2))
            out_p[lo : hi + 1] = reversed(out_p[lo : hi + 1])
            return out_p
        if kind == "scramble" and len(out_p) >= 3:
            lo = rng.randrange(len(out_p) - 1)
            hi = rng.randint(lo + 1, min(len(out_p) - 1, lo + max(2, swap_count + 1)))
            seg = out_p[lo : hi + 1]
            rng.shuffle(seg)
            out_p[lo : hi + 1] = seg
            return out_p
        return _mutate_candidate(space, cand, rng, scale=scale, rate=rate, swap_count=swap_count)
    if space.space_type == "discrete":
        out_d = list(cand)
        if kind == "coordinate" and len(out_d) > 0:
            i = (coord_index % len(out_d)) if coord_index is not None else rng.randrange(len(out_d))
            ch = space.choices[i]
            if len(ch) > 1:
                alts = [c for c in ch if c != out_d[i]]
                out_d[i] = rng.choice(alts)
            return out_d
        if kind == "reverse_2opt" and len(out_d) > 0:
            k = max(1, min(len(out_d), max(2, swap_count)))
            for i in rng.sample(range(len(out_d)), k):
                ch = space.choices[i]
                if len(ch) > 1:
                    out_d[i] = rng.choice([c for c in ch if c != out_d[i]])
            return out_d
    return _mutate_candidate(space, cand, rng, scale=scale, rate=rate, swap_count=swap_count)


_SAFE_ACCEPT_EXPRS: tuple[str, ...] = (
    "exp(-delta / max(temp, 0.001))",
    "exp(-1.5 * delta / max(temp, 0.005))",
    "exp(-0.7 * delta / max(temp, 0.005))",
    "min(1.0, exp(-delta / max(temp, 0.002)) + 0.05 * diversity)",
)
_SAFE_COOLDOWN_EXPRS: tuple[str, ...] = (
    "max(0.05, temp * (0.94 + 0.03 * (1 - accept_rate)))",
    "max(0.02, temp * (0.90 + 0.06 * (1 - accept_rate)))",
    "max(0.01, temp * (1.0 - 0.5 * progress))",
    "max(0.03, temp * (0.95 - 0.04 * (accept_rate - 0.25)))",
)
_SAFE_STEP_MOD_EXPRS: tuple[str, ...] = (
    "max(0.01, min(1.0, scale * (1.0 - 0.5 * progress)))",
    "max(0.01, min(1.0, scale * (1.0 - 0.7 * progress + 0.15 * diversity)))",
    "max(0.005, min(1.0, scale * (0.8 + 0.4 * cos(progress * pi))))",
)
_SAFE_TEMP_MOD_EXPRS: tuple[str, ...] = (
    "if_lt(stale, 8, 1.0, 1.35)",
    "max(0.25, 1.2 - 0.6 * progress)",
)
_SAFE_ACCEPT_MOD_EXPRS: tuple[str, ...] = (
    "max(0.1, min(1.0, 1.0 - 0.4 * progress))",
    "if_lt(accept_rate, 0.2, 1.0, 0.75)",
)
_SAFE_EXPLORE_MOD_EXPRS: tuple[str, ...] = (
    "if_lt(progress, 0.5, 0.35, 0.05)",
    "max(0.0, min(1.0, 0.3 * (1.0 - progress) + 0.1 * diversity))",
)


def _median_pairwise_dsq(xs: Sequence[Sequence[float]]) -> float:
    """Pure-stdlib median squared Euclidean distance across vectors (clamped > 0)."""
    n = len(xs)
    if n < 2:
        return 1.0
    dists: list[float] = []
    for i in range(n):
        xi = xs[i]
        for j in range(i + 1, n):
            xj = xs[j]
            if len(xi) != len(xj):
                continue
            dists.append(sum((float(a) - float(b)) ** 2 for a, b in zip(xi, xj)))
    if not dists:
        return 1.0
    dists.sort()
    mid = len(dists) // 2
    med = dists[mid] if (len(dists) % 2 == 1) else 0.5 * (dists[mid - 1] + dists[mid])
    return max(1e-6, float(med))


def nw_rbf_predict(
    samples: Sequence[tuple[Sequence[float], float]],
    query_vec: Sequence[float],
    *,
    exclude_index: int | None = None,
) -> tuple[float, float, float]:
    """Fold-safe Nadaraya-Watson RBF prediction with scale-adaptive bandwidth.

    Computes `y_mean`, `y_sd`, and median-pairwise-distance bandwidth strictly
    over the held-in fold (excluding `exclude_index` when supplied), preventing
    the full-sample-centering negative LOO rank-correlation artifact.
    Returns `(pred_norm_mean, weighted_norm_var, min_dist)`.
    """
    fold_xs: list[Sequence[float]] = []
    fold_ys: list[float] = []
    q_len = len(query_vec)
    for idx, (x, y) in enumerate(samples):
        if exclude_index is not None and idx == exclude_index:
            continue
        if len(x) != q_len:
            continue
        fold_xs.append(x)
        fold_ys.append(float(y))
    if not fold_ys:
        return 0.0, 0.0, 0.0
    n = len(fold_ys)
    y_mean = sum(fold_ys) / n
    y_var = sum((y - y_mean) ** 2 for y in fold_ys) / n
    y_sd = max(1e-9, math.sqrt(y_var))
    bw = _median_pairwise_dsq(fold_xs)
    num = 0.0
    den = 0.0
    min_d = 1e9
    norm_objs: list[float] = []
    ws: list[float] = []
    for x, y in zip(fold_xs, fold_ys):
        dsq = sum((float(c) - float(xi)) ** 2 for c, xi in zip(query_vec, x))
        d = math.sqrt(dsq)
        if d < min_d:
            min_d = d
        w = math.exp(-dsq / bw) + 1e-12
        yn = max(-4.0, min(4.0, (y - y_mean) / y_sd))
        num += w * yn
        den += w
        norm_objs.append(yn)
        ws.append(w)
    if den <= 1e-15:
        return 0.0, 0.0, 0.0
    mean = num / den
    var = sum(w * (yn - mean) ** 2 for w, yn in zip(ws, norm_objs)) / den
    return mean, max(0.0, var), (0.0 if min_d >= 1e9 else min_d)


def surrogate_select_candidate(
    pool: Sequence[tuple[Any, Sequence[float]]],
    archive: Sequence[tuple[Sequence[float], float]],
    *,
    min_samples: int = 6,
    blend_weight: float = 0.7,
    maximize: bool = True,
) -> tuple[int, dict[str, Any]]:
    """Select a candidate from `pool = [(cand, feat_vec), ...]` using fold-safe NW-RBF.

    When `len(archive) < min_samples` or `blend_weight <= 0.0`, falls back to index `0`
    (`used=False`). Returns `(chosen_index, diagnostics)`.
    """
    if not pool:
        raise ValueError("pool must be non-empty")
    if len(archive) < int(min_samples) or float(blend_weight) <= 0.0:
        return 0, {
            "used": False,
            "pool_size": len(pool),
            "chosen_index": 0,
            "pred_chosen": None,
            "pred_first": None,
            "pred_spread": 0.0,
            "changed_from_first": False,
        }
    bw = max(0.0, min(1.0, float(blend_weight)))
    scores: list[float] = []
    for _cand, vec in pool:
        mean, var, min_d = nw_rbf_predict(archive, vec)
        bonus = 0.4 * math.sqrt(max(0.0, var)) + 0.1 * min_d
        # Higher acquisition is better when maximize=True; lower is better when maximize=False.
        acq = (bw * mean + (1.0 - bw) * bonus) if maximize else (bw * mean - (1.0 - bw) * bonus)
        scores.append(float(acq))
    chosen_idx = (
        max(range(len(scores)), key=lambda i: scores[i])
        if maximize
        else min(range(len(scores)), key=lambda i: scores[i])
    )
    return chosen_idx, {
        "used": True,
        "pool_size": len(pool),
        "chosen_index": int(chosen_idx),
        "pred_chosen": round(scores[chosen_idx], 6),
        "pred_first": round(scores[0], 6),
        "pred_spread": round(max(scores) - min(scores), 6),
        "changed_from_first": bool(chosen_idx != 0),
    }


def _rank_values_tie_aware(values: Sequence[float]) -> list[float]:
    """Assign 1-based average ranks to handle ties accurately."""
    indexed = sorted(enumerate(values), key=lambda p: float(p[1]))
    ranks = [0.0] * len(values)
    i = 0
    while i < len(indexed):
        j = i
        while j + 1 < len(indexed) and indexed[j + 1][1] == indexed[i][1]:
            j += 1
        avg_rank = 0.5 * (i + j) + 1.0
        for k in range(i, j + 1):
            ranks[indexed[k][0]] = avg_rank
        i = j + 1
    return ranks


def spearman_tie_aware(xs: Sequence[float], ys: Sequence[float]) -> float | None:
    """Pure-stdlib tie-aware Spearman rank correlation (average ranks for ties)."""
    if len(xs) != len(ys) or len(xs) < 3:
        return None
    rx = _rank_values_tie_aware(xs)
    ry = _rank_values_tie_aware(ys)
    mx = sum(rx) / len(rx)
    my = sum(ry) / len(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    if dx <= 1e-12 or dy <= 1e-12:
        return None
    return num / (dx * dy)


def pairwise_ranking_accuracy(preds: Sequence[float], trues: Sequence[float]) -> float | None:
    """Fraction of non-tied pairs where predicted ordering agrees with true ordering."""
    if len(preds) != len(trues) or len(preds) < 2:
        return None
    concordant = 0
    total = 0
    n = len(preds)
    for i in range(n):
        for j in range(i + 1, n):
            dt = float(trues[i]) - float(trues[j])
            if abs(dt) <= 1e-12:
                continue
            dp = float(preds[i]) - float(preds[j])
            total += 1
            if (dp > 0.0 and dt > 0.0) or (dp < 0.0 and dt < 0.0):
                concordant += 1
            elif abs(dp) <= 1e-12:
                concordant += 0.5  # type: ignore[assignment]
    if total == 0:
        return None
    return float(concordant) / float(total)


def _propose_float(
    cur: float,
    lo: float,
    hi: float,
    rng: random.Random,
    *,
    log_scale: bool = False,
    strict_lo: bool = False,
    strict_hi: bool = False,
    step_frac: float = 0.15,
    log_sigma: float = 0.85,
    boundary_eps: float = 1e-4,
    precision: int = 6,
) -> float:
    """Mixture proposal over `[lo, hi]`: logarithmic, local, global, and boundary-aware.

    Covers the full valid parameter domain without artificial interior clamps or
    absorbing boundaries (e.g., jumping cleanly out of `0.0` and reaching endpoints).
    """
    eff_lo = (lo + boundary_eps) if strict_lo else lo
    eff_hi = (hi - boundary_eps) if strict_hi else hi
    if eff_lo >= eff_hi:
        return round(eff_lo, precision)
    pos_lo = max(eff_lo, boundary_eps)
    span = eff_hi - eff_lo
    u = rng.random()
    if u < 0.15:
        # Boundary-aware: sample exact endpoints (or strict-safe interior epsilon).
        val = eff_lo if rng.random() < 0.5 else eff_hi
    elif u < 0.40:
        # Global: log-uniform when log_scale and span is wide, else uniform.
        if log_scale and eff_hi > pos_lo * 2.0:
            log_lo = math.log(pos_lo)
            log_hi = math.log(eff_hi)
            val = math.exp(rng.uniform(log_lo, log_hi))
        else:
            val = rng.uniform(eff_lo, eff_hi)
    elif u < 0.72 and (log_scale or (cur > 0.0 and eff_hi / max(pos_lo, 1e-12) >= 8.0)):
        # Logarithmic step; escapes zero cleanly via log-uniform draw.
        if cur <= pos_lo * 0.5:
            log_lo = math.log(pos_lo)
            log_hi = math.log(eff_hi)
            val = math.exp(rng.uniform(log_lo, log_hi))
        else:
            val = cur * math.exp(rng.gauss(0.0, log_sigma))
    else:
        # Local additive Gaussian step.
        local_sd = max(boundary_eps, step_frac * span)
        if log_scale and cur > 0.0:
            local_sd = min(local_sd, max(boundary_eps, cur * 0.6))
        val = cur + rng.gauss(0.0, local_sd)

    val = max(eff_lo, min(eff_hi, val))
    rounded = round(val, precision)
    if strict_lo and rounded <= lo:
        rounded = eff_lo
    if strict_hi and rounded >= hi:
        rounded = eff_hi
    return max(eff_lo, min(eff_hi, rounded))


def _propose_int(
    cur: int,
    lo: int,
    hi: int,
    rng: random.Random,
    *,
    log_scale: bool = False,
    step_span: int = 4,
) -> int:
    """Mixture integer proposal over `[lo, hi]`: local (including odd ±1), log, global, boundary."""
    if lo >= hi:
        return lo
    u = rng.random()
    if u < 0.14:
        val = lo if rng.random() < 0.5 else hi
    elif u < 0.36:
        val = rng.randint(lo, hi)
    elif u < 0.62 and log_scale and hi >= max(2, lo * 4):
        base = max(1, cur)
        val = int(round(base * math.exp(rng.gauss(0.0, 0.75))))
    else:
        span = max(1, min(step_span, hi - lo))
        delta = rng.randint(1, span)
        val = cur + (delta if rng.random() < 0.5 else -delta)
    return max(lo, min(hi, int(val)))


def _propose_budget_split(rng: random.Random) -> tuple[float, float, float]:
    """Full-simplex + corner-aware proposal for `(warmup, search, refine)` summing to 1.0."""
    u = rng.random()
    if u < 0.15:
        corners = ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0))
        return rng.choice(corners)
    if u < 0.35:
        # Edge sample (one phase set to 0.0).
        drop = rng.randrange(3)
        a = round(rng.random(), 6)
        b = round(1.0 - a, 6)
        vals = [0.0, 0.0, 0.0]
        others = [i for i in range(3) if i != drop]
        vals[others[0]], vals[others[1]] = a, b
        return (vals[0], vals[1], vals[2])
    # Dirichlet(1,1,1) uniform over the full simplex.
    xs = [-math.log(max(1e-12, rng.random())) for _ in range(3)]
    tot = sum(xs)
    w = round(xs[0] / tot, 6)
    r = round(xs[2] / tot, 6)
    s_f = round(max(0.0, 1.0 - w - r), 6)
    if w + r > 1.0:
        r = round(max(0.0, 1.0 - w), 6)
        s_f = 0.0
    return (w, s_f, r)


def _apply_mutation_choice(
    spec: dict[str, Any],
    choice: str,
    rng: random.Random,
    *,
    scale_factor: float = 1.0,
    rate_factor: float = 1.0,
    jump_mode: bool = False,
) -> None:
    """Apply one unbiased, full-domain mutation operator honoring `_validate_opt_spec` bounds."""
    if choice == "mutation_scale":
        cur_scale = float(spec["mutation"]["scale"])
        cur_rate = float(spec["mutation"]["rate"])
        spec["mutation"]["scale"] = _propose_float(
            cur_scale, 0.0, 1.0, rng,
            log_scale=True, strict_lo=True, step_frac=0.15 * scale_factor + 0.03,
            log_sigma=0.85 * scale_factor + 0.25, boundary_eps=1e-4,
        )
        spec["mutation"]["rate"] = _propose_float(
            cur_rate, 0.0, 1.0, rng,
            log_scale=True, strict_lo=False, step_frac=0.18 * rate_factor + 0.02,
            log_sigma=1.0 * rate_factor + 0.3, boundary_eps=1e-4,
        )
        spec["mutation"]["swap_count"] = _propose_int(
            int(spec["mutation"]["swap_count"]), 1, 8, rng, step_span=3 if jump_mode else 2
        )
        if rng.random() < 0.35:
            spec["mutation"]["adaptive_step"] = not bool(spec["mutation"]["adaptive_step"])
        if rng.random() < 0.35:
            spec["mutation"]["coord_cursor"] = not bool(spec["mutation"].get("coord_cursor", False))
    elif choice == "kind_weights":
        kw = spec["mutation"]["kind_weights"]
        target = rng.choice(_MUT_KINDS)
        cur_w = float(kw.get(target, 0.0))
        kw[target] = _propose_float(
            cur_w, 0.0, 10.0, rng,
            log_scale=True, strict_lo=False, step_frac=0.18 * scale_factor + 0.02,
            log_sigma=0.9 * scale_factor + 0.25, boundary_eps=1e-4,
        )
    elif choice == "schedule":
        spec["schedule"]["kind"] = rng.choice(("constant", "linear", "exponential", "cosine", "adaptive"))
        new_t0 = _propose_float(
            float(spec["schedule"]["temp_start"]), 0.0, 10_000.0, rng,
            log_scale=True, strict_lo=True, step_frac=0.15, log_sigma=1.2, boundary_eps=1e-4,
        )
        spec["schedule"]["temp_start"] = new_t0
        spec["schedule"]["temp_end"] = _propose_float(
            float(spec["schedule"]["temp_end"]), 0.0, new_t0, rng,
            log_scale=True, strict_lo=True, step_frac=0.15, log_sigma=1.0, boundary_eps=1e-4,
        )
        spec["schedule"]["decay"] = _propose_float(
            float(spec["schedule"]["decay"]), 0.0, 1.0, rng,
            log_scale=True, strict_lo=True, step_frac=0.08, log_sigma=0.45, boundary_eps=1e-4,
        )
        if spec["schedule"]["kind"] == "adaptive":
            spec["schedule"]["cooldown_expr"] = rng.choice(_SAFE_COOLDOWN_EXPRS)
        else:
            spec["schedule"].pop("cooldown_expr", None)
    elif choice == "acceptance":
        cur_acc = str(spec["acceptance"]["kind"])
        if cur_acc in ("threshold", "boltzmann") and rng.random() < 0.4:
            new_acc = cur_acc
        else:
            all_acc = ("greedy", "metropolis", "threshold", "boltzmann", "archive")
            new_acc = rng.choice([a for a in all_acc if a != cur_acc])
        spec["acceptance"]["kind"] = new_acc
        if new_acc == "threshold":
            spec["acceptance"]["threshold"] = _propose_float(
                float(spec["acceptance"]["threshold"]), 0.0, 1000.0, rng,
                log_scale=True, strict_lo=False, step_frac=0.15, log_sigma=1.1, boundary_eps=1e-4,
            )
            spec["acceptance"].pop("expr", None)
        elif new_acc == "boltzmann":
            spec["acceptance"]["threshold"] = 0.0
            spec["acceptance"]["expr"] = rng.choice(_SAFE_ACCEPT_EXPRS)
        else:
            spec["acceptance"]["threshold"] = 0.0
            spec["acceptance"].pop("expr", None)
    elif choice == "population":
        cur_pop = int(spec["population_size"])
        pop = _propose_int(cur_pop, 1, rtz_sbean.MAX_SBEAN_OPT_POP_SIZE, rng, log_scale=True, step_span=6 if jump_mode else 4)
        spec["population_size"] = pop
        max_elite = min(rtz_sbean.MAX_SBEAN_OPT_ELITE_COUNT, pop)
        spec["elite_count"] = _propose_int(
            max(1, min(max_elite, int(spec["elite_count"]))), 1, max_elite, rng, log_scale=True, step_span=3
        )
        if int(spec["num_islands"]) > 1 and pop < int(spec["num_islands"]) * 2:
            spec["num_islands"] = max(1, pop // 2)
            if spec["num_islands"] == 1:
                spec["migration_rate"] = 0.0
    elif choice == "islands":
        isl = _propose_int(int(spec["num_islands"]), 1, rtz_sbean.MAX_SBEAN_OPT_ISLANDS, rng, step_span=2)
        spec["num_islands"] = isl
        spec["migration_interval"] = _propose_int(
            int(spec["migration_interval"]), 1, 100, rng, log_scale=True, step_span=6
        )
        if isl > 1:
            spec["migration_rate"] = _propose_float(
                float(spec["migration_rate"]), 0.0, 1.0, rng,
                log_scale=True, strict_lo=False, step_frac=0.2, log_sigma=0.8, boundary_eps=1e-4,
            )
            if int(spec["population_size"]) < isl * 2:
                spec["population_size"] = min(rtz_sbean.MAX_SBEAN_OPT_POP_SIZE, isl * 2)
                spec["elite_count"] = max(1, min(rtz_sbean.MAX_SBEAN_OPT_ELITE_COUNT, int(spec["population_size"]), int(spec["elite_count"])))
        else:
            spec["migration_rate"] = 0.0
    elif choice == "memory":
        spec["memory"]["momentum"] = _propose_float(
            float(spec["memory"]["momentum"]), 0.0, 0.99, rng,
            log_scale=True, strict_lo=False, step_frac=0.18, log_sigma=0.75, boundary_eps=1e-4,
        )
        spec["memory"]["history_window"] = _propose_int(
            int(spec["memory"]["history_window"]), 1, 64, rng, log_scale=True, step_span=6
        )
        spec["memory"]["covariance_adapt"] = not bool(spec["memory"]["covariance_adapt"])
        spec["memory"]["step_adapt_rate"] = _propose_float(
            float(spec["memory"]["step_adapt_rate"]), 0.0, 0.5, rng,
            log_scale=True, strict_lo=False, step_frac=0.2, log_sigma=0.85, boundary_eps=1e-4,
        )
        spec["memory"]["target_accept_rate"] = _propose_float(
            float(spec["memory"]["target_accept_rate"]), 0.0, 1.0, rng,
            log_scale=False, strict_lo=True, strict_hi=True, step_frac=0.18, boundary_eps=1e-4,
        )
    elif choice == "diversity":
        spec["diversity"]["novelty_weight"] = _propose_float(
            float(spec["diversity"]["novelty_weight"]), 0.0, 1.0, rng,
            log_scale=True, strict_lo=False, step_frac=0.2, log_sigma=0.85, boundary_eps=1e-4,
        )
        spec["diversity"]["archive_bins"] = _propose_int(
            int(spec["diversity"]["archive_bins"]), 1, 64, rng, log_scale=True, step_span=6
        )
    elif choice == "recombination":
        was_enabled = bool(spec["recombination"]["enabled"])
        enabled = (not was_enabled) if (not was_enabled or rng.random() < 0.45) else True
        spec["recombination"]["enabled"] = enabled
        if enabled:
            if int(spec["population_size"]) < 2:
                spec["population_size"] = _propose_int(2, 2, rtz_sbean.MAX_SBEAN_OPT_POP_SIZE, rng, log_scale=True, step_span=4)
                spec["elite_count"] = max(1, min(rtz_sbean.MAX_SBEAN_OPT_ELITE_COUNT, int(spec["population_size"]), int(spec["elite_count"])))
            spec["recombination"]["rate"] = _propose_float(
                float(spec["recombination"]["rate"]), 0.0, 1.0, rng,
                log_scale=True, strict_lo=False, step_frac=0.2, log_sigma=0.85, boundary_eps=1e-4,
            )
            spec["recombination"]["blend_alpha"] = _propose_float(
                float(spec["recombination"]["blend_alpha"]), 0.0, 1.0, rng,
                log_scale=False, strict_lo=False, step_frac=0.2, boundary_eps=1e-4,
            )
            spec["recombination"]["mode"] = rng.choice(("arithmetic", "uniform", "order"))
        else:
            spec["recombination"]["rate"] = 0.0
            spec["recombination"]["mode"] = "none"
    elif choice == "surrogate":
        enabled = not bool(spec["surrogate"]["enabled"]) if rng.random() < 0.65 else bool(spec["surrogate"]["enabled"])
        spec["surrogate"]["enabled"] = enabled
        if enabled:
            spec["surrogate"]["blend_weight"] = _propose_float(
                float(spec["surrogate"]["blend_weight"]), 0.0, 1.0, rng,
                log_scale=False, strict_lo=False, step_frac=0.2, boundary_eps=1e-4,
            )
        else:
            spec["surrogate"]["blend_weight"] = 0.0
        spec["surrogate"]["min_samples"] = _propose_int(
            int(spec["surrogate"]["min_samples"]), 2, 64, rng, log_scale=True, step_span=6
        )
    elif choice == "exploration_split":
        ef = _propose_float(
            float(spec["exploration_split"]["explore_fraction"]), 0.0, 1.0, rng,
            log_scale=True, strict_lo=False, step_frac=0.2, log_sigma=0.85, boundary_eps=1e-4,
        )
        spec["exploration_split"]["explore_fraction"] = ef
        spec["exploration_split"]["exploit_fraction"] = round(max(0.0, min(1.0, 1.0 - ef)), 6)
        spec["exploration_split"]["dynamic_shift"] = _propose_float(
            float(spec["exploration_split"]["dynamic_shift"]), -1.0, 1.0, rng,
            log_scale=False, strict_lo=False, step_frac=0.2, boundary_eps=1e-4,
        )
    elif choice == "budget_split":
        w, s_f, r = _propose_budget_split(rng)
        spec["budget_split"]["warmup_fraction"] = w
        spec["budget_split"]["search_fraction"] = s_f
        spec["budget_split"]["refine_fraction"] = r
    elif choice == "expr_clauses":
        clauses = dict(spec.get("expr_clauses") or {})
        slot = rng.choice(("step_mod", "temp_mod", "accept_mod", "explore_mod"))
        cur_expr = clauses.get(slot)
        if slot in clauses and rng.random() < 0.25:
            clauses.pop(slot, None)
        else:
            pool_map = {
                "step_mod": _SAFE_STEP_MOD_EXPRS,
                "temp_mod": _SAFE_TEMP_MOD_EXPRS,
                "accept_mod": _SAFE_ACCEPT_MOD_EXPRS,
                "explore_mod": _SAFE_EXPLORE_MOD_EXPRS,
            }
            expr_pool = pool_map[slot]
            alts = [e for e in expr_pool if e != cur_expr] or list(expr_pool)
            clauses[slot] = rng.choice(alts)
        if clauses:
            spec["expr_clauses"] = clauses
        else:
            spec.pop("expr_clauses", None)
    elif choice == "restart":
        spec["restart"]["stale_steps"] = _propose_int(
            int(spec["restart"]["stale_steps"]), 1, 1000, rng, log_scale=True, step_span=16
        )
        spec["restart"]["keep_best"] = rng.choice((True, False))


def mutate_obean_program(
    source_text: str,
    rng: random.Random,
    *,
    mutation_kind: str | None = None,
    parent_id: str | None = None,
    race: str | None = None,
) -> str:
    """Produce a valid canonical `.sbean` v2 (`#@kind opt`) successor referencing immutable parent SHA-256."""
    parent_prog = parse_optimiser_source(source_text, allow_legacy_obean=True)
    spec = copy.deepcopy(parent_prog.spec)
    choice = mutation_kind if mutation_kind in _GUIDED_MUTATION_KINDS else rng.choice(_GUIDED_MUTATION_KINDS)
    _apply_mutation_choice(spec, choice, rng)

    new_name = _safe_opt_name(f"{parent_prog.header.name[:40].rstrip('_')}_m{rng.randint(100, 999)}")
    ref_parent = parent_id if parent_id is not None else parent_prog.sha256[:16]
    eff_race = race if race is not None else parent_prog.header.race
    return _format_sbean_opt(
        name=new_name,
        parent=ref_parent,
        spec=spec,
        race=eff_race,
        spec_version=parent_prog.header.spec_version,
    )


def mutate_sbean_opt(
    source_text: str,
    rng: random.Random,
    *,
    mutation_kind: str | None = None,
    parent_id: str | None = None,
    race: str | None = None,
) -> str:
    return mutate_obean_program(
        source_text, rng, mutation_kind=mutation_kind, parent_id=parent_id, race=race
    )


def sbean_opt_feature_vector(source_text: str) -> list[float]:
    """Bounded 25-dim normalized structural feature vector for `.sbean` v2 `#@kind opt` surrogates.

    Indices 0..15 preserve the original structural features. Indices 16..24 capture
    `recombination`, `migration_rate`, `budget_split`, and a compact deterministic
    `expr_clauses` active-slot/weight summary (backward-compatible if omitted).
    """
    try:
        prog = parse_optimiser_source(source_text, allow_legacy_obean=True)
    except Exception:
        return [0.0] * SBEAN_OPT_FEATURE_DIM
    s = prog.spec
    acc_map = {"greedy": 0.0, "metropolis": 0.25, "threshold": 0.5, "boltzmann": 0.75, "archive": 1.0}
    sch_map = {"constant": 0.0, "linear": 0.25, "exponential": 0.5, "cosine": 0.75, "adaptive": 1.0}
    kw = (s.get("mutation") or {}).get("kind_weights") or {}
    kw_sum = max(1e-6, sum(float(kw.get(k, 0.0)) for k in _MUT_KINDS))
    rec = s.get("recombination") or {}
    rec_on = bool(rec.get("enabled", False))
    bs = s.get("budget_split") or {}
    clauses = s.get("expr_clauses") or {}
    if isinstance(clauses, Mapping) and clauses:
        clauses_active_frac = min(1.0, len(clauses) / 4.0)
        clauses_digest = sha256_hex(
            json.dumps(sorted((str(k), str(v)) for k, v in clauses.items()), separators=(",", ":")).encode("utf-8")
        )
        clauses_weight_summary = (int(clauses_digest[:8], 16) + 1) / float(0xFFFFFFFF + 1)
    else:
        clauses_active_frac = 0.0
        clauses_weight_summary = 0.0
    return [
        min(1.0, float(s["population_size"]) / float(rtz_sbean.MAX_SBEAN_OPT_POP_SIZE)),
        min(1.0, float(s["elite_count"]) / max(1.0, float(s["population_size"]))),
        min(1.0, float(s["num_islands"]) / float(rtz_sbean.MAX_SBEAN_OPT_ISLANDS)),
        min(1.0, float(s["mutation"]["scale"]) / 1.0),
        min(1.0, float(s["mutation"]["rate"])),
        float(kw.get("gaussian", 0.0)) / kw_sum,
        float(kw.get("coordinate", 0.0)) / kw_sum,
        acc_map.get(str(s["acceptance"]["kind"]), 0.25),
        sch_map.get(str(s["schedule"]["kind"]), 0.0),
        min(1.0, math.log1p(max(0.0, float(s["schedule"]["temp_start"]))) / math.log1p(10_000.0)),
        min(1.0, float(s["memory"]["momentum"])),
        1.0 if bool(s["memory"]["covariance_adapt"]) else 0.0,
        min(1.0, float(s["diversity"]["novelty_weight"])),
        1.0 if bool(s["surrogate"]["enabled"]) else 0.0,
        min(1.0, float(s["exploration_split"]["explore_fraction"])),
        min(1.0, float(s["restart"]["stale_steps"]) / 1000.0),
        max(0.0, min(1.0, float(rec.get("rate", 0.0)))) if rec_on else 0.0,
        max(0.0, min(1.0, float(rec.get("blend_alpha", 0.5)))) if rec_on else 0.0,
        _RECOMB_MODE_MAP.get(str(rec.get("mode", "none")), 0.0) if rec_on else 0.0,
        max(0.0, min(1.0, float(s.get("migration_rate", 0.0)))),
        max(0.0, min(1.0, float(bs.get("warmup_fraction", 0.1)))),
        max(0.0, min(1.0, float(bs.get("search_fraction", 0.7)))),
        max(0.0, min(1.0, float(bs.get("refine_fraction", 0.2)))),
        clauses_active_frac,
        clauses_weight_summary,
    ]


def sbean_opt_behavior_descriptor(source_text: str, bins: int = 4) -> tuple[int, int]:
    """2D MAP-Elites niche descriptor capturing `(population/island regime, acceptance/surrogate regime)`."""
    try:
        prog = parse_optimiser_source(source_text, allow_legacy_obean=True)
    except Exception:
        return (0, 0)
    s = prog.spec
    max_pop_span = float(rtz_sbean.MAX_SBEAN_OPT_POP_SIZE) + 4.0 * float(rtz_sbean.MAX_SBEAN_OPT_ISLANDS - 1)
    pop_frac = min(0.999, (float(s["population_size"]) + 4.0 * (float(s["num_islands"]) - 1.0)) / max_pop_span)
    acc_idx = {"greedy": 0.0, "threshold": 0.2, "archive": 0.4, "metropolis": 0.65, "boltzmann": 0.85}.get(
        str(s["acceptance"]["kind"]), 0.5
    )
    if bool(s["surrogate"]["enabled"]):
        acc_idx = min(0.999, acc_idx + 0.14)
    return (int(pop_frac * bins), int(acc_idx * bins))


_GUIDED_MUTATION_KINDS: tuple[str, ...] = (
    "mutation_scale",
    "kind_weights",
    "schedule",
    "acceptance",
    "population",
    "islands",
    "memory",
    "diversity",
    "recombination",
    "surrogate",
    "exploration_split",
    "budget_split",
    "expr_clauses",
    "restart",
)


def eligible_sbean_opt_mutation_kinds(
    spec: Mapping[str, Any],
    *,
    active_budget: int | None = None,
    neutral_counts: Mapping[str, tuple[int, int]] | None = None,
    neutral_rate_threshold: float = 0.9,
    min_trials: int = 3,
) -> list[str]:
    """Return mutation kinds that are reachable under `active_budget` and not behaviorally neutral.

    IMPORTANT: `neutral_counts` MUST record verified behavioral-equivalence counts
    (identical candidate/action trajectories), NOT aggregate fitness ties.
    Always falls back cleanly (first to budget-reachable kinds, then to all kinds)
    so search can never deadlock.
    """
    budget_ok: list[str] = []
    stale_steps = int((spec.get("restart") or {}).get("stale_steps", 0))
    for k in _GUIDED_MUTATION_KINDS:
        if active_budget is not None and active_budget > 0:
            if k == "restart" and stale_steps >= active_budget:
                continue
            if k == "islands" and active_budget < 4:
                continue
        budget_ok.append(k)
    if not budget_ok:
        budget_ok = list(_GUIDED_MUTATION_KINDS)
    if not neutral_counts:
        return budget_ok
    filtered: list[str] = []
    for k in budget_ok:
        stats = neutral_counts.get(k)
        if stats is not None:
            n_neutral, n_trials = int(stats[0]), int(stats[1])
            if n_trials >= min_trials and (n_neutral / n_trials) >= neutral_rate_threshold:
                continue
        filtered.append(k)
    return filtered if filtered else budget_ok


def mutate_sbean_opt_guided(
    source_text: str,
    rng: random.Random,
    *,
    scale: float = 0.15,
    rate: float = 0.5,
    swap_count: int = 1,
    op_kind: str = "gaussian",
    parent_id: str | None = None,
    race: str | None = None,
    active_budget: int | None = None,
    neutral_counts: Mapping[str, tuple[int, int]] | None = None,
    chosen_kinds_out: list[str] | None = None,
) -> str:
    """Full-domain, behavior-aware mutation operator honoring outer search scale/rate/op_kind.

    Uses logarithmic, local, global, and boundary-aware proposals over the entire
    valid `_validate_opt_spec` domain without artificial interior clamps (e.g., no
    `>= 0.1` clamp on `mutation.rate` and no absorbing trap at `0.0`).
    Prunes mutation kinds that cannot fire inside `active_budget` (e.g., `restart`
    when `stale_steps >= active_budget`) or are verified behaviorally neutral via
    `neutral_counts` (never aggregate fitness ties!), with a non-empty fallback.
    """
    parent_prog = parse_optimiser_source(source_text, allow_legacy_obean=True)
    spec = copy.deepcopy(parent_prog.spec)
    eff_scale = max(1e-4, min(1.0, float(scale)))
    eff_rate = max(0.0, min(1.0, float(rate)))

    active_kinds = eligible_sbean_opt_mutation_kinds(
        spec,
        active_budget=active_budget,
        neutral_counts=neutral_counts,
    )
    n_edits = 1 if op_kind == "coordinate" else max(1, min(4, int(swap_count) + (1 if op_kind == "scramble" else 0)))
    chosen = rng.sample(active_kinds, k=min(n_edits, len(active_kinds)))
    if chosen_kinds_out is not None:
        chosen_kinds_out.extend(chosen)
    jump_mode = op_kind == "scramble"
    for choice in chosen:
        _apply_mutation_choice(
            spec,
            choice,
            rng,
            scale_factor=eff_scale,
            rate_factor=eff_rate,
            jump_mode=jump_mode,
        )

    new_name = _safe_opt_name(f"{parent_prog.header.name[:36].rstrip('_')}_g{rng.randint(100, 999)}")
    ref_parent = parent_id if parent_id is not None else parent_prog.sha256[:16]
    eff_race = race if race is not None else parent_prog.header.race
    return _format_sbean_opt(
        name=new_name,
        parent=ref_parent,
        spec=spec,
        race=eff_race,
        spec_version=parent_prog.header.spec_version,
    )


def crossover_sbean_opt(
    parent_a: str,
    parent_b: str,
    rng: random.Random,
    *,
    mode: str = "uniform",
    blend_alpha: float = 0.5,
    parent_id: str | None = None,
    race: str | None = None,
) -> str:
    """Valid block/numeric crossover between two `.sbean` v2 `#@kind opt` programs."""
    pa = parse_optimiser_source(parent_a, allow_legacy_obean=True)
    pb = parse_optimiser_source(parent_b, allow_legacy_obean=True)
    spec = copy.deepcopy(pa.spec)
    w = max(0.0, min(1.0, float(blend_alpha)))
    for block in (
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
    ):
        if rng.random() < (1.0 - w if mode == "arithmetic" else 0.5):
            spec[block] = copy.deepcopy(pb.spec[block])
    # Repair cross-field invariants matching full `_validate_opt_spec` bounds.
    spec["population_size"] = max(1, min(rtz_sbean.MAX_SBEAN_OPT_POP_SIZE, int(spec["population_size"])))
    spec["elite_count"] = max(1, min(rtz_sbean.MAX_SBEAN_OPT_ELITE_COUNT, int(spec["population_size"]), int(spec["elite_count"])))
    if int(spec["num_islands"]) > 1 and int(spec["population_size"]) < int(spec["num_islands"]) * 2:
        spec["num_islands"] = max(1, int(spec["population_size"]) // 2)
    if int(spec["num_islands"]) == 1:
        spec["migration_rate"] = 0.0
    if not bool(spec["recombination"]["enabled"]):
        spec["recombination"]["rate"] = 0.0
        spec["recombination"]["mode"] = "none"
    if not bool(spec["surrogate"]["enabled"]):
        spec["surrogate"]["blend_weight"] = 0.0
    if spec["acceptance"]["kind"] != "threshold":
        spec["acceptance"]["threshold"] = 0.0
    if spec["acceptance"]["kind"] != "boltzmann":
        spec["acceptance"].pop("expr", None)
    if spec["schedule"]["kind"] != "adaptive":
        spec["schedule"].pop("cooldown_expr", None)
    new_name = _safe_opt_name(f"{pa.header.name[:24].rstrip('_')}_x_{pb.header.name[:12].strip('_')}_{rng.randint(10, 99)}")
    return _format_sbean_opt(
        name=new_name,
        parent=parent_id if parent_id is not None else pa.sha256[:16],
        spec=spec,
        race=race if race is not None else pa.header.race,
        spec_version=pa.header.spec_version,
    )


class SbeanOptimiser(Optimiser):
    """Deterministic interpreter executing a validated `.sbean` v2 (`#@kind opt`) strategy."""

    def __init__(
        self,
        source_text: str,
        space: SearchSpace,
        *,
        seed: int = 0,
        budget_evals: int | None = None,
        allow_legacy_obean: bool = True,
    ) -> None:
        super().__init__(space, seed=seed)
        self._budget_evals = int(budget_evals) if (isinstance(budget_evals, int) and budget_evals > 0) else 100
        self.program = parse_optimiser_source(source_text, allow_legacy_obean=allow_legacy_obean)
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
        self._expr_clauses: dict[str, ast.Expression] = {
            k: _validate_safe_expr(v, context=f"expr_clauses.{k}")
            for k, v in (self._spec.get("expr_clauses") or {}).items()
        }
        self._init_runtime_state()

    def _init_runtime_state(self) -> None:
        num_islands = max(1, int(self._spec["num_islands"]))
        t_start = float(self._spec["schedule"]["temp_start"])
        t_end = float(self._spec["schedule"]["temp_end"])
        if num_islands == 1:
            self._island_temps = [t_start]
        else:
            ratio = (max(1e-4, t_start) / max(1e-4, min(t_end, t_start * 0.99))) ** (1.0 / max(1, num_islands - 1))
            self._island_temps = [max(1e-4, min(t_end, t_start)) * (ratio ** i) for i in range(num_islands)]
        self._islands: list[list[tuple[float, Any]]] = [[] for _ in range(num_islands)]
        self._island_cur: list[Any] = [None] * num_islands
        self._island_cur_obj: list[float | None] = [None] * num_islands
        self._last_island = 0
        self._last_op = _MUT_KINDS[0]
        self._scale = float(self._spec["mutation"]["scale"])
        self._momentum_vec = [0.0] * self.space.dimension
        self._coord_scales = [1.0] * self.space.dimension
        self._accept_history: list[int] = []
        self._stale = 0
        self._coord_cursor = 0
        self._archive: dict[str, tuple[float, Any]] = {}
        self._surrogate_hist: list[tuple[list[float], float]] = []
        self._surrogate_err = 0.0
        self._op_stats: dict[str, list[float]] = {k: [1.0, 0.5] for k in _MUT_KINDS}  # [pulls, reward]
        self._pending_meta: dict[int, tuple[int, str]] = {}
        self._pending_surrogate_pred: dict[int, float] = {}
        self._last_surrogate_info: dict[str, Any] = {
            "used": False,
            "pool_size": 1,
            "chosen_index": 0,
            "pred_chosen": None,
            "pred_first": None,
            "pred_spread": 0.0,
            "changed_from_first": False,
        }
        self._n_surrogate_selections = 0
        self._n_surrogate_changed_from_first = 0
        self._prospective_preds: list[tuple[float, float]] = []

    def reset(self, seed: int) -> None:
        super().reset(seed)
        self._init_runtime_state()

    @property
    def capabilities(self) -> OptimiserCapabilities:
        return OptimiserCapabilities(
            name=f"sbean_opt:{self.program.header.name}",
            family="sbean_opt",
            supported_spaces=ALL_SPACES,
            requires_population=int(self._spec["population_size"]) > 1,
            requires_gradients=False,
            supports_batch=True,
            supports_checkpoint=True,
            availability="available",
            compute_notes=(
                f"Safe .sbean v2 #@kind opt sha256={self.program.sha256[:12]} "
                f"(islands={self._spec['num_islands']}, surrogate={self._spec['surrogate']['enabled']}, CPU-only stdlib)"
            ),
            is_fallback=False,
        )

    def _progress(self) -> float:
        return max(0.0, min(1.0, self._step / max(1, self._budget_evals)))

    def _expr_env(self, *, temp: float, delta: float = 0.0) -> dict[str, float]:
        acc_rate = (sum(self._accept_history) / len(self._accept_history)) if self._accept_history else 0.5
        return {
            "step": float(self._step),
            "progress": self._progress(),
            "temp": max(1e-6, temp),
            "delta": delta,
            "accept_rate": acc_rate,
            "scale": self._scale,
            "stale": float(self._stale),
            "diversity": min(1.0, len(self._archive) / 32.0),
            "surrogate_err": min(10.0, self._surrogate_err),
            "pi": math.pi,
            "e": math.e,
        }

    def _current_temp(self, island_idx: int) -> float:
        sch = self._spec["schedule"]
        kind = sch["kind"]
        t0, t1, decay = float(sch["temp_start"]), float(sch["temp_end"]), float(sch["decay"])
        progress = self._progress()
        cur_t = self._island_temps[island_idx]
        if kind == "constant":
            base = cur_t
        elif kind == "linear":
            base = max(t1, t0 + (t1 - t0) * progress)
        elif kind == "cosine":
            base = max(t1, t1 + 0.5 * (t0 - t1) * (1.0 + math.cos(math.pi * progress)))
        elif kind == "adaptive" and self._cool_expr is not None:
            env = self._expr_env(temp=cur_t)
            base = max(1e-6, min(10_000.0, _eval_safe_expr(self._cool_expr, env)))
        else:
            base = max(t1, t0 * (decay ** self._step))
        if "temp_mod" in self._expr_clauses:
            t_mult = max(0.05, min(20.0, _eval_safe_expr(self._expr_clauses["temp_mod"], self._expr_env(temp=base))))
            base = max(1e-6, min(10_000.0, base * t_mult))
        if kind == "constant":
            return max(1e-6, min(10_000.0, base))
        num_islands = len(self._island_temps)
        if num_islands == 1:
            return base
        ladder_factor = 1.0 + 2.5 * (island_idx / max(1, num_islands - 1))
        return max(1e-6, min(10_000.0, base * ladder_factor))

    def _choose_mut_kind(self) -> str:
        kw = self._spec["mutation"]["kind_weights"]
        active_ops = list(_BASE_MUT_KINDS)
        if float(kw.get("reverse_2opt", 0.0)) > 0.0:
            active_ops.append("reverse_2opt")
        weights: list[float] = []
        total_pulls = sum(self._op_stats.get(k, [1.0, 0.5])[0] for k in active_ops)
        for k in active_ops:
            base_w = float(kw.get(k, 0.0))
            pulls, rew = self._op_stats.get(k, [1.0, 0.5])
            ucb = (rew / pulls) + 0.35 * math.sqrt(math.log(total_pulls + 1.0) / pulls)
            weights.append(max(1e-4, base_w * (0.5 + ucb)))
        r = self._rng.random() * sum(weights)
        acc = 0.0
        for k, w in zip(active_ops, weights):
            acc += w
            if r <= acc:
                return k
        return active_ops[-1]

    def _extract_surrogate_vec(self, cand: Any) -> list[float] | None:
        custom = self.space.metadata.get("features")
        if callable(custom):
            try:
                return [float(x) for x in custom(cand)]
            except Exception:
                return None
        if self.space.space_type == "continuous":
            spans = _continuous_spans(self.space)
            return [
                (float(c) - lo) / max(1e-9, s)
                for c, (lo, _hi), s in zip(cand, self.space.bounds, spans)
            ]
        return None

    def _surrogate_enabled_for_space(self) -> bool:
        return bool(self._spec["surrogate"]["enabled"]) and (
            self.space.space_type == "continuous" or callable(self.space.metadata.get("features"))
        )

    def _surrogate_predict(self, cand: Any, *, exclude_index: int | None = None) -> float:
        vec = self._extract_surrogate_vec(cand)
        if vec is None or not self._surrogate_hist:
            return 0.0
        mean, var, min_d = nw_rbf_predict(self._surrogate_hist, vec, exclude_index=exclude_index)
        bw = float(self._spec["surrogate"]["blend_weight"])
        return bw * mean - (1.0 - bw) * (0.4 * math.sqrt(max(0.0, var)) + 0.1 * min_d)

    def _budget_boundaries(self) -> tuple[float, float]:
        """Return normalized `(warmup_end, search_end)` phase boundaries in `[0, 1]`."""
        bs = self._spec["budget_split"]
        w = max(0.0, float(bs["warmup_fraction"]))
        s_f = max(0.0, float(bs["search_fraction"]))
        r = max(0.0, float(bs["refine_fraction"]))
        tot = w + s_f + r
        if tot <= 1e-9:
            return 0.1, 0.8
        return w / tot, (w + s_f) / tot

    def _effective_scale(self, island_idx: int) -> float:
        base = self._scale
        if "step_mod" in self._expr_clauses:
            env = self._expr_env(temp=self._island_temps[island_idx])
            base = max(1e-4, min(1.0, _eval_safe_expr(self._expr_clauses["step_mod"], env)))
        _warmup_end, search_end = self._budget_boundaries()
        if self._progress() >= search_end:
            base *= 0.6
        return max(1e-4, min(1.0, base))

    def _propose_one(self, island_idx: int) -> tuple[Any, str, str]:
        pop_target = int(self._spec["population_size"])
        rec = self._spec["recombination"]
        mut = self._spec["mutation"]
        rst_stale = int(self._spec["restart"]["stale_steps"])
        es = self._spec["exploration_split"]
        prog = self._progress()
        warmup_end, search_end = self._budget_boundaries()
        isl_pop = self._islands[island_idx]
        cur = self._island_cur[island_idx]

        # Warmup phase / initial population / restart on stagnation.
        in_warmup = prog < warmup_end and len(isl_pop) < max(2, pop_target // len(self._islands))
        if cur is None or in_warmup or self._stale >= rst_stale:
            tag = "restart" if self._stale >= rst_stale else "init"
            if tag == "restart":
                self._stale = 0
                if self._spec["restart"]["keep_best"] and self._best_candidate is not None and self._rng.random() < 0.35:
                    return copy.deepcopy(self._best_candidate), "restart_elite", _MUT_KINDS[0]
            return self.space.sample(self._rng), tag, _MUT_KINDS[0]

        # Exploration vs exploitation split (honoring search_fraction / refine boundary and explore_mod).
        explore_p = max(0.0, min(1.0, float(es["explore_fraction"]) + float(es["dynamic_shift"]) * prog))
        if "explore_mod" in self._expr_clauses:
            explore_p = max(0.0, min(1.0, _eval_safe_expr(self._expr_clauses["explore_mod"], self._expr_env(temp=self._island_temps[island_idx]))))
        if prog >= search_end:
            explore_p *= 0.25
        if self._rng.random() < explore_p * 0.5:
            return self.space.sample(self._rng), "explore", _MUT_KINDS[0]

        # Parent selection (population / cross-island / MAP-Elites novelty archive / chain).
        if pop_target > 1 and isl_pop:
            elite_cap = min(len(isl_pop), max(1, int(self._spec["elite_count"])))
            parent = isl_pop[self._rng.randrange(elite_cap)][1]
            if rec["enabled"] and self._rng.random() < float(rec["rate"]):
                other_idx = self._rng.randrange(len(self._islands))
                mate_pool = self._islands[other_idx] if self._islands[other_idx] else isl_pop
                if mate_pool:
                    mate = mate_pool[self._rng.randrange(len(mate_pool))][1]
                    custom_x = self.space.metadata.get("crossover")
                    if callable(custom_x):
                        try:
                            parent = self.space.clip_or_repair(
                                custom_x(parent, mate, self._rng, mode=str(rec["mode"]), blend_alpha=float(rec["blend_alpha"])),
                                self._rng,
                            )
                        except TypeError:
                            parent = self.space.clip_or_repair(custom_x(parent, mate, self._rng), self._rng)
                    else:
                        parent = _crossover_by_mode(
                            self.space,
                            parent,
                            mate,
                            self._rng,
                            mode=str(rec["mode"]),
                            blend_alpha=float(rec["blend_alpha"]),
                        )
        elif (
            float(self._spec["diversity"]["novelty_weight"]) > 0
            and self._archive
            and self._rng.random() < float(self._spec["diversity"]["novelty_weight"])
        ):
            key = self._rng.choice(sorted(self._archive.keys()))
            parent = self._archive[key][1]
        else:
            parent = cur

        op_kind = self._choose_mut_kind()
        eff_scale = self._effective_scale(island_idx)
        coord_s = self._coord_scales if self._spec["memory"]["covariance_adapt"] else None
        coord_idx: int | None = None
        if op_kind == "coordinate" and bool(mut.get("coord_cursor", False)):
            coord_idx = self._coord_cursor
            self._coord_cursor = (self._coord_cursor + 1) % max(1, self.space.dimension)
        custom_mut = self.space.metadata.get("mutator")
        if self.space.space_type in ("program", "graph") and callable(custom_mut):
            try:
                cand = custom_mut(
                    parent,
                    self._rng,
                    scale=eff_scale,
                    rate=float(mut["rate"]),
                    swap_count=int(mut["swap_count"]),
                    op_kind=op_kind,
                )
            except TypeError:
                cand = custom_mut(parent, self._rng)
            cand = self.space.clip_or_repair(cand, self._rng)
        else:
            cand = _mutate_by_kind(
                self.space,
                parent,
                self._rng,
                kind=op_kind,
                scale=eff_scale,
                coord_scales=coord_s,
                rate=float(mut["rate"]),
                swap_count=int(mut["swap_count"]),
                coord_index=coord_idx,
            )
        if self.space.space_type == "continuous" and float(self._spec["memory"]["momentum"]) > 0:
            mom = float(self._spec["memory"]["momentum"])
            spans = _continuous_spans(self.space)
            cand = [float(c) + mom * self._momentum_vec[i] * spans[i] for i, c in enumerate(cand)]
            cand = self.space.clip_or_repair(cand, self._rng)
        return cand, "sbean_opt", op_kind

    def ask(self, n: int = 1) -> list[EvaluationRequest]:
        self._ensure_space_supported()
        num_islands = len(self._islands)
        sur_cfg = self._spec["surrogate"]
        use_surrogate = (
            self._surrogate_enabled_for_space()
            and len(self._surrogate_hist) >= int(sur_cfg["min_samples"])
        )
        reqs: list[EvaluationRequest] = []
        for k in range(max(1, n)):
            isl = (self._step + k) % num_islands
            if use_surrogate:
                pool = [self._propose_one(isl) for _ in range(6)]
                scores = [self._surrogate_predict(item[0]) for item in pool]
                best_idx = min(range(len(pool)), key=lambda i: scores[i])
                chosen_cand, tag, op_kind = pool[best_idx]
                pred_chosen = float(scores[best_idx])
                pred_first = float(scores[0])
                pred_spread = float(max(scores) - min(scores))
                changed = best_idx != 0
                self._n_surrogate_selections += 1
                if changed:
                    self._n_surrogate_changed_from_first += 1
                self._last_surrogate_info = {
                    "used": True,
                    "pool_size": len(pool),
                    "chosen_index": best_idx,
                    "pred_chosen": round(pred_chosen, 6),
                    "pred_first": round(pred_first, 6),
                    "pred_spread": round(pred_spread, 6),
                    "changed_from_first": changed,
                }
            else:
                chosen_cand, tag, op_kind = self._propose_one(isl)
                pred_chosen = None
                self._last_surrogate_info = {
                    "used": False,
                    "pool_size": 1,
                    "chosen_index": 0,
                    "pred_chosen": None,
                    "pred_first": None,
                    "pred_spread": 0.0,
                    "changed_from_first": False,
                }
            self._last_island = isl
            self._last_op = op_kind
            req = EvaluationRequest(chosen_cand, tag=tag)
            self._pending_meta[id(req)] = (isl, op_kind)
            if pred_chosen is not None:
                self._pending_surrogate_pred[id(req)] = pred_chosen
            reqs.append(req)
        return reqs

    def surrogate_diagnostics(self) -> dict[str, Any]:
        """Return prospective (out-of-sample) surrogate selection and ranking diagnostics."""
        preds = [p for p, _y in self._prospective_preds]
        trues = [y for _p, y in self._prospective_preds]
        rho = spearman_tie_aware(preds, trues)
        pw_acc = pairwise_ranking_accuracy(preds, trues)
        return {
            "enabled": bool(self._spec["surrogate"]["enabled"]),
            "active_for_space": self._surrogate_enabled_for_space(),
            "n_samples": len(self._surrogate_hist),
            "n_surrogate_selections": self._n_surrogate_selections,
            "n_changed_from_first": self._n_surrogate_changed_from_first,
            "n_prospective": len(self._prospective_preds),
            "prospective_spearman_tie_aware": round(rho, 4) if rho is not None else None,
            "prospective_pairwise_accuracy": round(pw_acc, 4) if pw_acc is not None else None,
        }

    def _maybe_exchange_islands(self) -> None:
        num_islands = len(self._islands)
        if num_islands < 2:
            return
        mig_int = int(self._spec["migration_interval"])
        if mig_int <= 0 or self._step % mig_int != 0:
            return
        mig_rate = float(self._spec["migration_rate"])
        parity = (self._step // mig_int) % 2
        for i in range(parity, num_islands - 1, 2):
            oi = self._island_cur_obj[i]
            oj = self._island_cur_obj[i + 1]
            if oi is None or oj is None:
                continue
            ti = max(1e-6, self._island_temps[i])
            tj = max(1e-6, self._island_temps[i + 1])
            # Exact Parallel Tempering Metropolis-Hastings replica swap.
            log_alpha = (1.0 / ti - 1.0 / tj) * (oi - oj)
            if log_alpha >= 0.0 or (self._rng.random() < min(1.0, math.exp(max(-700.0, log_alpha))) * max(0.1, mig_rate)):
                self._island_cur[i], self._island_cur[i + 1] = self._island_cur[i + 1], self._island_cur[i]
                self._island_cur_obj[i], self._island_cur_obj[i + 1] = oj, oi

    def tell(self, requests: Sequence[EvaluationRequest], feedbacks: Sequence[EvaluationFeedback]) -> None:
        acc_spec = self._spec["acceptance"]
        acc_kind = acc_spec["kind"]
        hist_win = min(int(self._spec["memory"]["history_window"]), int(self._spec["state_budget"]["max_history_entries"]))
        pop_cap = max(4, int(self._spec["population_size"]))
        bins = int(self._spec["diversity"]["archive_bins"])
        adapt_rate = float(self._spec["memory"]["step_adapt_rate"])
        target_acc = float(self._spec["memory"]["target_accept_rate"])
        sur_cap = min(64, int(self._spec["state_budget"]["max_history_entries"]))

        for req, fb in zip(requests, feedbacks):
            self._step += 1
            isl, op_kind = self._pending_meta.pop(id(req), (self._last_island, self._last_op))
            pre_eval_pred = self._pending_surrogate_pred.pop(id(req), None)
            prev_best = self._best_objective
            fb_ok = (
                fb.valid is True
                and not isinstance(fb.objective, bool)
                and isinstance(fb.objective, (int, float))
                and math.isfinite(float(fb.objective))
            )
            improved_best = self._update_best(req.candidate, fb) if fb_ok else False
            accepted = False
            reward = 0.0

            if not fb_ok:
                self._stale += 1
                self._accept_history.append(0)
            else:
                obj = float(fb.objective)
                if self._surrogate_enabled_for_space():
                    vec = self._extract_surrogate_vec(req.candidate)
                    if vec is not None:
                        if pre_eval_pred is not None:
                            self._prospective_preds.append((float(pre_eval_pred), float(obj)))
                            if len(self._prospective_preds) > sur_cap:
                                self._prospective_preds = self._prospective_preds[-sur_cap:]
                        if len(self._surrogate_hist) >= int(self._spec["surrogate"]["min_samples"]):
                            pred = pre_eval_pred if pre_eval_pred is not None else self._surrogate_predict(req.candidate)
                            self._surrogate_err = 0.8 * self._surrogate_err + 0.2 * min(10.0, abs(obj - pred))
                        self._surrogate_hist.append((vec, obj))
                        if len(self._surrogate_hist) > sur_cap:
                            self._surrogate_hist = self._surrogate_hist[-sur_cap:]

                # Update MAP-Elites diversity archive.
                key = ",".join(str(x) for x in _behavior_descriptor(self.space, req.candidate, max(2, bins)))
                prev_arch = self._archive.get(key)
                if prev_arch is None or obj < prev_arch[0]:
                    self._archive[key] = (obj, copy.deepcopy(req.candidate))
                    reward = max(reward, 0.5)
                    if len(self._archive) > 32:
                        worst_k = max(self._archive.keys(), key=lambda k: self._archive[k][0])
                        del self._archive[worst_k]

                cur_t = self._current_temp(isl)
                self._island_temps[isl] = cur_t
                cur_obj = self._island_cur_obj[isl]
                if cur_obj is None:
                    accepted = True
                else:
                    delta = obj - cur_obj
                    if delta <= 0.0:
                        accepted = True
                        reward = max(reward, 0.8)
                    elif acc_kind == "greedy":
                        accepted = False
                    elif acc_kind == "threshold":
                        accepted = delta <= float(acc_spec["threshold"])
                    elif acc_kind == "archive":
                        accepted = prev_arch is None or obj < prev_arch[0]
                    elif acc_kind == "boltzmann" and self._acc_expr is not None:
                        env = self._expr_env(temp=cur_t, delta=delta)
                        prob = max(0.0, min(1.0, _eval_safe_expr(self._acc_expr, env)))
                        if "accept_mod" in self._expr_clauses:
                            prob = max(0.0, min(1.0, prob * max(0.0, min(1.0, _eval_safe_expr(self._expr_clauses["accept_mod"], env)))))
                        accepted = self._rng.random() < prob
                    else:
                        prob = math.exp(-min(700.0, delta / max(1e-6, cur_t)))
                        if "accept_mod" in self._expr_clauses:
                            env = self._expr_env(temp=cur_t, delta=delta)
                            prob = max(0.0, min(1.0, prob * max(0.0, min(1.0, _eval_safe_expr(self._expr_clauses["accept_mod"], env)))))
                        accepted = self._rng.random() < prob

                if accepted:
                    prev_cur = self._island_cur[isl]
                    if self.space.space_type == "continuous" and prev_cur is not None:
                        spans = _continuous_spans(self.space)
                        step_norm = [
                            (float(req.candidate[i]) - float(prev_cur[i])) / max(1e-9, spans[i])
                            for i in range(self.space.dimension)
                        ]
                        if float(self._spec["memory"]["momentum"]) > 0:
                            self._momentum_vec = [
                                0.5 * self._momentum_vec[i] + 0.5 * step_norm[i]
                                for i in range(self.space.dimension)
                            ]
                        if bool(self._spec["memory"]["covariance_adapt"]):
                            for i in range(self.space.dimension):
                                mag = abs(step_norm[i]) / max(0.01, self._scale)
                                self._coord_scales[i] = max(0.25, min(3.0, 0.85 * self._coord_scales[i] + 0.15 * mag))
                    self._island_cur[isl] = copy.deepcopy(req.candidate)
                    self._island_cur_obj[isl] = obj

                isl_pop = self._islands[isl]
                isl_pop.append((obj, copy.deepcopy(req.candidate)))
                per_isl_cap = max(2, pop_cap // len(self._islands))
                if len(isl_pop) > per_isl_cap:
                    isl_pop.sort(key=lambda x: x[0])
                    self._islands[isl] = isl_pop[:per_isl_cap]

                if improved_best or (prev_best is not None and obj < prev_best):
                    self._stale = 0
                    reward = 1.0
                else:
                    self._stale += 1
                self._accept_history.append(1 if accepted else 0)

            self._op_stats[op_kind][0] += 1.0
            self._op_stats[op_kind][1] += reward
            if len(self._accept_history) > hist_win:
                self._accept_history = self._accept_history[-hist_win:]

            if self._spec["mutation"]["adaptive_step"] and adapt_rate > 0 and self._accept_history:
                acc_rate = sum(self._accept_history) / len(self._accept_history)
                if acc_rate > target_acc:
                    self._scale = min(1.0, self._scale * (1.0 + adapt_rate))
                else:
                    self._scale = max(1e-4, self._scale * (1.0 - adapt_rate * 0.5))
            self._maybe_exchange_islands()

    def state_dict(self) -> OptimiserState:
        payload: dict[str, Any] = {
            "sbean_sha256": self.program.sha256,
            "rng": rng_state_to_json(self._rng),
            "best_candidate": self._best_candidate,
            "best_objective": self._best_objective,
            "island_temps": self._island_temps,
            "island_cur": self._island_cur,
            "island_cur_obj": self._island_cur_obj,
            "scale": self._scale,
            "momentum_vec": self._momentum_vec,
            "coord_scales": self._coord_scales,
            "accept_history": self._accept_history,
            "stale": self._stale,
            "coord_cursor": self._coord_cursor,
            "islands": [[[f, c] for f, c in pop] for pop in self._islands],
            "archive": {k: [f, c] for k, (f, c) in self._archive.items()},
            "op_stats": self._op_stats,
            "surrogate_hist": [[list(x), float(y)] for x, y in self._surrogate_hist],
            "surrogate_err": float(self._surrogate_err),
        }
        max_sb = int(self._spec["state_budget"]["max_state_bytes"])
        if len(canonical_json_bytes(payload)) > max_sb:
            payload["surrogate_hist"] = payload["surrogate_hist"][-16:]
            payload["archive"] = {}
            payload["islands"] = [pop[:2] for pop in payload["islands"]]
        if len(canonical_json_bytes(payload)) > max_sb:
            payload["surrogate_hist"] = []
            payload["islands"] = []
            payload["accept_history"] = payload["accept_history"][-8:]
        return OptimiserState(
            name=self.capabilities.name, seed=self.seed, step=self._step, payload=payload
        )

    def load_state_dict(self, state: OptimiserState | Mapping[str, Any]) -> None:
        obj = state if isinstance(state, OptimiserState) else OptimiserState.from_dict(state)
        if obj.name != self.capabilities.name:
            raise ValueError(f"State name mismatch: expected {self.capabilities.name!r}, got {obj.name!r}")
        p = obj.payload
        if p.get("sbean_sha256") != self.program.sha256:
            raise ValueError("State sbean_sha256 mismatch")
        self.seed = obj.seed
        self._step = obj.step
        self._rng.setstate(rng_state_from_json(p["rng"]))
        self._best_candidate = copy.deepcopy(p["best_candidate"])
        self._best_objective = p["best_objective"]
        self._island_temps = [float(t) for t in p["island_temps"]]
        self._island_cur = [copy.deepcopy(c) for c in p["island_cur"]]
        self._island_cur_obj = [None if v is None else float(v) for v in p["island_cur_obj"]]
        self._scale = float(p["scale"])
        self._momentum_vec = [float(v) for v in p["momentum_vec"]]
        self._coord_scales = [float(v) for v in p["coord_scales"]]
        self._accept_history = [int(x) for x in p["accept_history"]]
        self._stale = int(p["stale"])
        self._coord_cursor = int(p.get("coord_cursor", 0))
        self._islands = [[(float(f), copy.deepcopy(c)) for f, c in pop] for pop in p["islands"]]
        self._archive = {k: (float(v[0]), copy.deepcopy(v[1])) for k, v in p["archive"].items()}
        self._op_stats = {k: [float(v[0]), float(v[1])] for k, v in p["op_stats"].items()}
        self._surrogate_hist = [([float(c) for c in x], float(y)) for x, y in p.get("surrogate_hist", [])]
        self._surrogate_err = float(p.get("surrogate_err", 0.0))


# Compatibility alias for existing imports.
ObeanOptimiser = SbeanOptimiser
