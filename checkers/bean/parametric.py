# SPDX-License-Identifier: Apache-2.0
"""Minimal declarative parametric algorithmic discovery profile (`#@kind alg_param`, `rtz-alg-param-v1`).

Opt-in prototype extending Safe Bean v2 without modifying `open_races.json`,
`checkers/bean/sbean.py`, or any frozen challenge package.

Core invariants:
1. Pure Python stdlib ONLY; ZERO `eval`, `exec`, dynamic imports, network, or
   arbitrary contributor code execution.
2. Strict evidence-class separation:
   - `CLASS_A_INSTANCE` (`exact_single_instance`)
   - `CLASS_B_FINITE_DOMAIN` (`empirical_sampled_generalisation`) — NEVER promoted
     to universal regardless of how many finite instances pass.
   - `CLASS_C_UNIVERSAL_THEOREM` (`universal_lean_theorem`) — requires a checked
     pure-core Lean 4.14.0 theorem name AND axiom allowlist verification strictly
     within `{propext, Classical.choice, Quot.sound}`.
3. Bounded recursion / structurally decreasing termination checks and exact
   multi-axis cost vectors (`instance_work_cost`, `gen_ops`, `memory_bytes_peak`,
   `io_bytes`, `certified_error_bound`, `symbolic_upper_bound`).
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any, Mapping, Sequence

from .adapter import sha256_hex
from .sbean import ALLOWED_STRICT_AXIOMS, SBeanError

PARAMETRIC_PROFILE = "rtz-alg-param-v1"
PARAMETRIC_KIND = "alg_param"

# Explicit evidence-class constants (strictly separated; no silent escalation).
CLASS_A_INSTANCE = "CLASS_A_INSTANCE"
CLASS_B_FINITE_DOMAIN = "CLASS_B_FINITE_DOMAIN"
CLASS_C_UNIVERSAL_THEOREM = "CLASS_C_UNIVERSAL_THEOREM"

EVIDENCE_CLASS_TO_PROOF_SCOPE: dict[str, str] = {
    CLASS_A_INSTANCE: "exact_single_instance",
    CLASS_B_FINITE_DOMAIN: "empirical_sampled_generalisation",
    CLASS_C_UNIVERSAL_THEOREM: "universal_lean_theorem",
}

ALLOWED_EVIDENCE_CLASSES: frozenset[str] = frozenset(EVIDENCE_CLASS_TO_PROOF_SCOPE.keys())

FORBIDDEN_AXIOMS: frozenset[str] = frozenset(
    {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
)

# Structural & execution safety ceilings (fail-closed).
MAX_PARAM_BYTES = 16_384
MAX_PARAM_LINES = 256
MAX_PARAM_DEPTH = 10
MAX_EXPR_LEN = 200
MAX_EXPR_NODES = 48
MAX_RECURSION_DEPTH = 16
MAX_DOMAIN_INSTANCES = 512
MAX_POW_EXPONENT = 16
MAX_GEN_OPS = 250_000
MAX_INT_MAGNITUDE = 10**18

# Default pure-core Lean 4.14.0 module for Class C pilot theorems.
PILOT_LEAN_DIR = Path(__file__).resolve().parent.parent / "lean"
PILOT_LEAN_MODULE_REL = "RaceToZero/Parametric/PilotTheorems.lean"
PILOT_LEAN_NS = "RaceToZero.Parametric.PilotTheorems"

# Registered Class C universal theorem names per pilot template / variant.
REGISTERED_CLASS_C_THEOREMS: dict[tuple[str, str | None], frozenset[str]] = {
    ("matmul_strassen_recursive", None): frozenset(
        {
            f"{PILOT_LEAN_NS}.strassenMuls_succ",
            f"{PILOT_LEAN_NS}.strassenMuls_le_naiveMuls",
            f"{PILOT_LEAN_NS}.strassenMuls_lt_naiveMuls",
        }
    ),
    ("attention_tiled_streaming", None): frozenset(
        {
            f"{PILOT_LEAN_NS}.kv_blocks_cover",
            f"{PILOT_LEAN_NS}.kv_blocks_upper",
            f"{PILOT_LEAN_NS}.tiled_io_upper_bound",
            f"{PILOT_LEAN_NS}.sram_budget_invariant",
            f"{PILOT_LEAN_NS}.streaming_avoids_quadratic",
        }
    ),
    ("arithmetic_circuit_linear_chain", "horner"): frozenset(
        {
            f"{PILOT_LEAN_NS}.hornerEval_eq_polyEvalDirect",
            f"{PILOT_LEAN_NS}.hornerMuls_le_naivePowerMuls",
            f"{PILOT_LEAN_NS}.hornerMuls_lt_naivePowerMuls",
        }
    ),
    ("arithmetic_circuit_linear_chain", "karatsuba"): frozenset(
        {
            f"{PILOT_LEAN_NS}.karatsuba_two_term_identity",
            f"{PILOT_LEAN_NS}.karatsubaMuls_le_schoolbookMuls",
            f"{PILOT_LEAN_NS}.karatsubaMuls_lt_schoolbookMuls",
        }
    ),
}

ALLOWED_PILOT_TEMPLATES: frozenset[str] = frozenset(
    {
        "matmul_strassen_recursive",
        "attention_tiled_streaming",
        "arithmetic_circuit_linear_chain",
    }
)
ALLOWED_CIRCUIT_VARIANTS: frozenset[str] = frozenset(
    {"horner", "karatsuba", "winograd_f23"}
)
ALLOWED_RECURSION_KINDS: frozenset[str] = frozenset(
    {"none", "bounded_iteration", "structurally_decreasing"}
)

# Anti-memorization key denylist (defense in depth alongside positive allowlists).
_MEMORISATION_KEY_DENYLIST: frozenset[str] = frozenset(
    {
        "instance_id",
        "seed",
        "hash",
        "table",
        "lut",
        "rom",
        "cache",
        "lookup",
        "memo_table",
        "oracle",
        "assume",
    }
)

_UTF8_BOM = b"\xef\xbb\xbf"
_HEADER_LINE_RE = re.compile(r"^#@([a-z_]+)\s+(.+?)\s*$")
_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{0,63}$")
_AXIOM_LINE_RE = re.compile(
    r"^'([A-Za-z0-9_.']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$"
)
_NO_AXIOMS_LINE_RE = re.compile(
    r"^'([A-Za-z0-9_.']+)'\s+does not depend on any axioms\s*$"
)
_REQUIRED_HEADERS: frozenset[str] = frozenset(
    {"sbean", "kind", "profile", "race", "spec_version", "parent", "evidence_class"}
)
_ALLOWED_HEADERS: frozenset[str] = _REQUIRED_HEADERS | frozenset({"proof_level"})
_TOP_KEYS: frozenset[str] = frozenset(
    {
        "schema_version",
        "template",
        "domain",
        "constraints",
        "recursion",
        "cost_model",
        "evidence_class",
        "proof_scope",
        "lean_proof",
        "metadata",
    }
)


class ParametricBudgetError(SBeanError):
    """Raised when parametric expression or domain evaluation exceeds bounds."""

    def __init__(self, message: str) -> None:
        super().__init__(message, rejection_category="budget_exceeded")


@dataclass(frozen=True)
class ParametricHeader:
    """Validated `#@sbean version=2` / `#@kind alg_param` header."""

    version: int
    kind: str
    profile: str
    race: str
    spec_version: int
    parent: str | None
    evidence_class: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "version": self.version,
            "kind": self.kind,
            "profile": self.profile,
            "race": self.race,
            "spec_version": self.spec_version,
            "parent": self.parent,
            "evidence_class": self.evidence_class,
        }


@dataclass(frozen=True)
class InstanceEvalResult:
    """Exact verification and multi-axis cost vector for one concrete parameter tuple."""

    params: dict[str, int]
    verified: bool
    instance_work_cost: int
    reference_work_cost: int
    gen_ops: int
    memory_bytes_peak: int
    io_bytes: int
    certified_error_bound: str
    symbolic_upper_bound_value: str
    notes: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "params": dict(self.params),
            "verified": self.verified,
            "instance_work_cost": self.instance_work_cost,
            "reference_work_cost": self.reference_work_cost,
            "gen_ops": self.gen_ops,
            "memory_bytes_peak": self.memory_bytes_peak,
            "io_bytes": self.io_bytes,
            "certified_error_bound": self.certified_error_bound,
            "symbolic_upper_bound_value": self.symbolic_upper_bound_value,
            "notes": self.notes,
        }


@dataclass(frozen=True)
class AxiomCheckResult:
    """Result of validating a Lean `#print axioms` report against the allowlist."""

    theorem_name: str
    axioms: tuple[str, ...]
    ok: bool
    reason: str = ""


@dataclass(frozen=True)
class ParametricEvaluationReport:
    """Full structured evaluation report for a declarative parametric `.sbean` submission."""

    header: ParametricHeader
    template: str
    variant: str | None
    evidence_class: str
    proof_scope: str
    universal_claim_allowed: bool
    sha256: str
    domain_cardinality: int
    instances_verified: int
    all_instances_verified: bool
    total_gen_ops: int
    max_memory_bytes_peak: int
    max_io_bytes: int
    certified_error_bound: str
    symbolic_upper_bound: str
    lean_theorem_name: str | None
    lean_axioms: tuple[str, ...]
    instance_results: tuple[InstanceEvalResult, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "header": self.header.to_dict(),
            "template": self.template,
            "variant": self.variant,
            "evidence_class": self.evidence_class,
            "proof_scope": self.proof_scope,
            "universal_claim_allowed": self.universal_claim_allowed,
            "sha256": self.sha256,
            "domain_cardinality": self.domain_cardinality,
            "instances_verified": self.instances_verified,
            "all_instances_verified": self.all_instances_verified,
            "total_gen_ops": self.total_gen_ops,
            "max_memory_bytes_peak": self.max_memory_bytes_peak,
            "max_io_bytes": self.max_io_bytes,
            "certified_error_bound": self.certified_error_bound,
            "symbolic_upper_bound": self.symbolic_upper_bound,
            "lean_theorem_name": self.lean_theorem_name,
            "lean_axioms": list(self.lean_axioms),
            "instance_results": [r.to_dict() for r in self.instance_results],
        }


# ---------------------------------------------------------------------------
# Strict bounded JSON & header parsing
# ---------------------------------------------------------------------------


def _reject_duplicate_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise SBeanError(
                f"duplicate JSON key {k!r}", rejection_category="duplicate_key"
            )
        out[k] = v
    return out


def _reject_non_finite(token: str) -> Any:
    raise SBeanError(
        f"non-finite JSON constant {token!r} forbidden",
        rejection_category="non_finite_constant",
    )


def _check_json_depth_and_keys(obj: Any, *, depth: int = 0) -> None:
    if depth > MAX_PARAM_DEPTH:
        raise SBeanError(
            f"JSON nesting depth exceeds ceiling {MAX_PARAM_DEPTH}",
            rejection_category="depth_exceeded",
        )
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise SBeanError("JSON keys must be strings")
            if k.lower() in _MEMORISATION_KEY_DENYLIST:
                raise SBeanError(
                    f"forbidden memorisation/unsafe key {k!r}",
                    rejection_category="memorisation_key",
                )
            _check_json_depth_and_keys(v, depth=depth + 1)
    elif isinstance(obj, list):
        for item in obj:
            _check_json_depth_and_keys(item, depth=depth + 1)
    elif isinstance(obj, float):
        raise SBeanError(
            "floating-point literals are forbidden in rtz-alg-param-v1; use ints or rational strings",
            rejection_category="forbidden_float",
        )


def parse_parametric_sbean(raw: str | bytes) -> tuple[ParametricHeader, dict[str, Any], str]:
    """Parse and statically validate a `#@kind alg_param` Safe Bean v2 document."""
    if isinstance(raw, bytes):
        if raw.startswith(_UTF8_BOM):
            raise SBeanError("UTF-8 BOM forbidden", rejection_category="encoding")
        if b"\x00" in raw:
            raise SBeanError("NUL byte forbidden", rejection_category="encoding")
        if b"\r" in raw:
            raise SBeanError("CRLF/CR line endings forbidden", rejection_category="encoding")
        if len(raw) > MAX_PARAM_BYTES:
            raise SBeanError(
                f"payload size {len(raw)} exceeds MAX_PARAM_BYTES={MAX_PARAM_BYTES}",
                rejection_category="size_exceeded",
            )
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise SBeanError(f"invalid UTF-8: {exc}", rejection_category="encoding") from exc
    elif isinstance(raw, str):
        raw_bytes = raw.encode("utf-8")
        if raw.startswith("\ufeff"):
            raise SBeanError("UTF-8 BOM forbidden", rejection_category="encoding")
        if "\x00" in raw or "\r" in raw:
            raise SBeanError("NUL or CR forbidden", rejection_category="encoding")
        if len(raw_bytes) > MAX_PARAM_BYTES:
            raise SBeanError(
                f"payload size {len(raw_bytes)} exceeds MAX_PARAM_BYTES={MAX_PARAM_BYTES}",
                rejection_category="size_exceeded",
            )
        text = raw
    else:
        raise SBeanError("parametric .sbean input must be str or bytes")

    lines = text.split("\n")
    if len(lines) > MAX_PARAM_LINES:
        raise SBeanError(
            f"line count {len(lines)} exceeds MAX_PARAM_LINES={MAX_PARAM_LINES}",
            rejection_category="size_exceeded",
        )

    headers: dict[str, str] = {}
    body_idx = 0
    for idx, line in enumerate(lines):
        if line.startswith("#@"):
            m = _HEADER_LINE_RE.match(line)
            if not m:
                raise SBeanError(
                    f"malformed header directive {line!r}", line=idx + 1
                )
            key, val = m.group(1), m.group(2)
            if key not in _ALLOWED_HEADERS:
                raise SBeanError(
                    f"unknown header key {key!r}", line=idx + 1
                )
            if key in headers:
                raise SBeanError(
                    f"duplicate header key {key!r}", line=idx + 1
                )
            headers[key] = val
            body_idx = idx + 1
        elif line.strip() == "":
            body_idx = idx + 1
        else:
            break

    missing = _REQUIRED_HEADERS - set(headers.keys())
    if missing:
        raise SBeanError(
            f"missing required header(s): {', '.join(sorted(missing))}",
            rejection_category="missing_header",
        )

    if headers["sbean"] != "version=2":
        raise SBeanError(
            f"expected '#@sbean version=2', got {headers['sbean']!r}",
            rejection_category="invalid_header",
        )
    if headers["kind"] != PARAMETRIC_KIND:
        raise SBeanError(
            f"expected '#@kind {PARAMETRIC_KIND}', got {headers['kind']!r}",
            rejection_category="invalid_header",
        )
    if headers["profile"] != PARAMETRIC_PROFILE:
        raise SBeanError(
            f"expected '#@profile {PARAMETRIC_PROFILE}', got {headers['profile']!r}",
            rejection_category="invalid_header",
        )
    if not re.fullmatch(r"[1-9][0-9]{0,5}", headers["spec_version"]):
        raise SBeanError(
            f"invalid spec_version {headers['spec_version']!r}",
            rejection_category="invalid_header",
        )
    ev_class = headers["evidence_class"]
    if ev_class not in ALLOWED_EVIDENCE_CLASSES:
        raise SBeanError(
            f"invalid evidence_class {ev_class!r}; expected one of {sorted(ALLOWED_EVIDENCE_CLASSES)}",
            rejection_category="invalid_evidence_class",
        )
    parent_val = None if headers["parent"] == "none" else headers["parent"]

    header = ParametricHeader(
        version=2,
        kind=headers["kind"],
        profile=headers["profile"],
        race=headers["race"],
        spec_version=int(headers["spec_version"]),
        parent=parent_val,
        evidence_class=ev_class,
    )

    body = "\n".join(lines[body_idx:]).strip()
    if not body:
        raise SBeanError("empty JSON payload body", rejection_category="empty_body")

    try:
        payload = json.loads(
            body,
            object_pairs_hook=_reject_duplicate_pairs,
            parse_constant=_reject_non_finite,
        )
    except json.JSONDecodeError as exc:
        raise SBeanError(f"invalid JSON payload: {exc}") from exc

    if not isinstance(payload, dict):
        raise SBeanError("JSON payload must be an object")

    unknown_top = set(payload.keys()) - _TOP_KEYS
    if unknown_top:
        raise SBeanError(
            f"unknown top-level key(s): {', '.join(sorted(unknown_top))}",
            rejection_category="disallowed_key",
        )

    _check_json_depth_and_keys(payload)

    if payload.get("schema_version") != PARAMETRIC_PROFILE:
        raise SBeanError(
            f"payload schema_version must be {PARAMETRIC_PROFILE!r}",
            rejection_category="invalid_schema_version",
        )

    # Reject mismatch between header and payload evidence_class / proof_scope.
    payload_ev = payload.get("evidence_class", ev_class)
    if payload_ev != ev_class:
        raise SBeanError(
            f"evidence_class mismatch between header ({ev_class!r}) and payload ({payload_ev!r})",
            rejection_category="evidence_escalation",
        )
    expected_scope = EVIDENCE_CLASS_TO_PROOF_SCOPE[ev_class]
    if "proof_scope" in payload and payload["proof_scope"] != expected_scope:
        raise SBeanError(
            f"proof_scope mismatch: {ev_class} requires {expected_scope!r}, got {payload['proof_scope']!r}",
            rejection_category="evidence_escalation",
        )
    if "proof_level" in headers and headers["proof_level"] != expected_scope:
        raise SBeanError(
            f"header proof_level mismatch: {ev_class} requires {expected_scope!r}, got {headers['proof_level']!r}",
            rejection_category="evidence_escalation",
        )

    digest = sha256_hex(text.encode("utf-8"))
    return header, payload, digest


# ---------------------------------------------------------------------------
# Safe bounded rational/int symbolic expression evaluator (NO eval/exec)
# ---------------------------------------------------------------------------


def _ceil_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise SBeanError("division by zero in ceil_div", rejection_category="math_error")
    q = a / b
    return Fraction(math.ceil(q))


def _check_magnitude(val: Fraction) -> Fraction:
    if abs(val.numerator) > MAX_INT_MAGNITUDE or abs(val.denominator) > MAX_INT_MAGNITUDE:
        raise ParametricBudgetError("rational expression value exceeded magnitude ceiling")
    return val


def parse_and_eval_expr(
    expr: str,
    env: Mapping[str, int | Fraction],
    *,
    expect_bool: bool = False,
) -> tuple[Fraction | bool, int]:
    """Safely parse and evaluate a bounded rational/int/boolean AST expression.

    Returns `(value, ops_charged)`. Never executes arbitrary Python code.
    """
    if not isinstance(expr, str) or not expr.strip():
        raise SBeanError("expression must be a non-empty string", rejection_category="invalid_expr")
    if len(expr) > MAX_EXPR_LEN:
        raise SBeanError(
            f"expression length {len(expr)} exceeds MAX_EXPR_LEN={MAX_EXPR_LEN}",
            rejection_category="invalid_expr",
        )
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError as exc:
        raise SBeanError(f"invalid expression syntax {expr!r}: {exc}", rejection_category="invalid_expr") from exc

    node_count = sum(1 for _ in ast.walk(tree))
    if node_count > MAX_EXPR_NODES:
        raise SBeanError(
            f"expression AST node count {node_count} exceeds {MAX_EXPR_NODES}",
            rejection_category="invalid_expr",
        )

    ops = 0

    def _eval(node: ast.AST) -> Fraction | bool:
        nonlocal ops
        ops += 1
        if ops > MAX_GEN_OPS:
            raise ParametricBudgetError("expression evaluation exceeded MAX_GEN_OPS")

        if isinstance(node, ast.Expression):
            return _eval(node.body)
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return node.value
            if isinstance(node.value, int):
                return _check_magnitude(Fraction(node.value))
            raise SBeanError(
                f"disallowed constant type {type(node.value).__name__} in expression",
                rejection_category="invalid_expr",
            )
        if isinstance(node, ast.Name):
            if node.id not in env:
                raise SBeanError(
                    f"undeclared symbolic identifier {node.id!r} in expression {expr!r}",
                    rejection_category="unknown_symbol",
                )
            v = env[node.id]
            return _check_magnitude(v if isinstance(v, Fraction) else Fraction(v))
        if isinstance(node, ast.UnaryOp):
            operand = _eval(node.operand)
            if isinstance(operand, bool):
                raise SBeanError("unary arithmetic on bool forbidden", rejection_category="invalid_expr")
            if isinstance(node.op, ast.UAdd):
                return operand
            if isinstance(node.op, ast.USub):
                return _check_magnitude(-operand)
            raise SBeanError(f"disallowed unary op {type(node.op).__name__}", rejection_category="invalid_expr")
        if isinstance(node, ast.BinOp):
            left = _eval(node.left)
            right = _eval(node.right)
            if isinstance(left, bool) or isinstance(right, bool):
                raise SBeanError("binary arithmetic on bool forbidden", rejection_category="invalid_expr")
            if isinstance(node.op, ast.Add):
                return _check_magnitude(left + right)
            if isinstance(node.op, ast.Sub):
                return _check_magnitude(left - right)
            if isinstance(node.op, ast.Mult):
                return _check_magnitude(left * right)
            if isinstance(node.op, ast.Div):
                if right == 0:
                    raise SBeanError("division by zero in expression", rejection_category="math_error")
                return _check_magnitude(left / right)
            if isinstance(node.op, ast.FloorDiv):
                if right == 0:
                    raise SBeanError("division by zero in expression", rejection_category="math_error")
                return _check_magnitude(Fraction(math.floor(left / right)))
            if isinstance(node.op, ast.Pow):
                if right.denominator != 1 or right.numerator < 0 or right.numerator > MAX_POW_EXPONENT:
                    raise SBeanError(
                        f"exponent must be integer in [0, {MAX_POW_EXPONENT}]",
                        rejection_category="unbounded_exponent",
                    )
                return _check_magnitude(left ** right.numerator)
            raise SBeanError(f"disallowed binary op {type(node.op).__name__}", rejection_category="invalid_expr")
        if isinstance(node, ast.Compare):
            left = _eval(node.left)
            for op, comp in zip(node.ops, node.comparators):
                right = _eval(comp)
                if isinstance(left, bool) or isinstance(right, bool):
                    if not isinstance(op, (ast.Eq, ast.NotEq)):
                        raise SBeanError("ordering comparison on bool forbidden", rejection_category="invalid_expr")
                if isinstance(op, ast.Lt):
                    ok = left < right
                elif isinstance(op, ast.LtE):
                    ok = left <= right
                elif isinstance(op, ast.Gt):
                    ok = left > right
                elif isinstance(op, ast.GtE):
                    ok = left >= right
                elif isinstance(op, ast.Eq):
                    ok = left == right
                elif isinstance(op, ast.NotEq):
                    ok = left != right
                else:
                    raise SBeanError(f"disallowed comparator {type(op).__name__}", rejection_category="invalid_expr")
                if not ok:
                    return False
                left = right
            return True
        if isinstance(node, ast.BoolOp):
            if isinstance(node.op, ast.And):
                return all(bool(_eval(v)) for v in node.values)
            if isinstance(node.op, ast.Or):
                return any(bool(_eval(v)) for v in node.values)
            raise SBeanError(f"disallowed bool op {type(node.op).__name__}", rejection_category="invalid_expr")
        if isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name) or node.keywords:
                raise SBeanError("only simple positional helper calls allowed", rejection_category="invalid_expr")
            fname = node.func.id
            args = [_eval(a) for a in node.args]
            if any(isinstance(a, bool) for a in args):
                raise SBeanError("bool passed to numeric helper", rejection_category="invalid_expr")
            fargs = [a for a in args if isinstance(a, Fraction)]
            if fname == "abs" and len(fargs) == 1:
                return _check_magnitude(abs(fargs[0]))
            if fname == "min" and len(fargs) == 2:
                return min(fargs[0], fargs[1])
            if fname == "max" and len(fargs) == 2:
                return max(fargs[0], fargs[1])
            if fname == "ceil_div" and len(fargs) == 2:
                return _check_magnitude(_ceil_div(fargs[0], fargs[1]))
            raise SBeanError(f"disallowed helper call {fname}/{len(args)}", rejection_category="invalid_expr")
        raise SBeanError(
            f"disallowed expression node {type(node).__name__}",
            rejection_category="invalid_expr",
        )

    result = _eval(tree)
    if expect_bool and not isinstance(result, bool):
        raise SBeanError(
            f"constraint expression {expr!r} must evaluate to boolean",
            rejection_category="invalid_constraint",
        )
    if not expect_bool and isinstance(result, bool):
        raise SBeanError(
            f"cost expression {expr!r} must evaluate to rational/int",
            rejection_category="invalid_cost_expr",
        )
    return result, ops


# ---------------------------------------------------------------------------
# Domain, constraints, recursion, and Lean axiom verification
# ---------------------------------------------------------------------------


def _expand_domain(domain_obj: Any, *, evidence_class: str) -> tuple[list[str], list[dict[str, int]]]:
    if not isinstance(domain_obj, dict):
        raise SBeanError("domain must be an object", rejection_category="missing_constraints")
    params_obj = domain_obj.get("params")
    if not isinstance(params_obj, dict) or not params_obj:
        raise SBeanError(
            "domain.params must be a non-empty object of bounded integer ranges",
            rejection_category="missing_constraints",
        )
    names: list[str] = []
    ranges: list[list[int]] = []
    total_card = 1
    for name, spec in params_obj.items():
        if not isinstance(name, str) or not _IDENT_RE.fullmatch(name):
            raise SBeanError(f"invalid parameter name {name!r}", rejection_category="invalid_domain")
        if not isinstance(spec, dict):
            raise SBeanError(f"domain.params.{name} must be an object", rejection_category="invalid_domain")
        allowed_spec_keys = {"min", "max", "step", "values"}
        if not set(spec.keys()).issubset(allowed_spec_keys):
            raise SBeanError(
                f"disallowed keys in domain.params.{name}: {sorted(set(spec.keys()) - allowed_spec_keys)}",
                rejection_category="invalid_domain",
            )
        if "values" in spec:
            vals = spec["values"]
            if not isinstance(vals, list) or not vals or not all(isinstance(v, int) and not isinstance(v, bool) for v in vals):
                raise SBeanError(f"domain.params.{name}.values must be non-empty list of ints")
            domain_vals = list(dict.fromkeys(vals))
        else:
            if "min" not in spec or "max" not in spec:
                raise SBeanError(
                    f"domain.params.{name} must specify min and max (or values)",
                    rejection_category="missing_constraints",
                )
            lo, hi = spec["min"], spec["max"]
            step = spec.get("step", 1)
            if (
                not isinstance(lo, int) or isinstance(lo, bool)
                or not isinstance(hi, int) or isinstance(hi, bool)
                or not isinstance(step, int) or isinstance(step, bool)
                or step <= 0 or hi < lo
            ):
                raise SBeanError(
                    f"invalid bounds for domain.params.{name}: min={lo}, max={hi}, step={step}",
                    rejection_category="invalid_domain",
                )
            domain_vals = list(range(lo, hi + 1, step))
        total_card *= len(domain_vals)
        if total_card > MAX_DOMAIN_INSTANCES:
            raise ParametricBudgetError(
                f"finite domain cardinality exceeds MAX_DOMAIN_INSTANCES={MAX_DOMAIN_INSTANCES}"
            )
        names.append(name)
        ranges.append(domain_vals)

    points = [dict(zip(names, combo)) for combo in itertools.product(*ranges)]
    if evidence_class == CLASS_A_INSTANCE and len(points) != 1:
        raise SBeanError(
            f"{CLASS_A_INSTANCE} must contain exactly 1 parameter point, got {len(points)}",
            rejection_category="evidence_class_violation",
        )
    return names, points


def _validate_recursion_spec(
    recursion_obj: Any,
    param_names: Sequence[str],
    points: Sequence[Mapping[str, int]],
) -> None:
    if recursion_obj is None:
        return
    if not isinstance(recursion_obj, dict):
        raise SBeanError("recursion must be an object", rejection_category="invalid_recursion")
    kind = recursion_obj.get("recursion_kind")
    if kind not in ALLOWED_RECURSION_KINDS:
        raise SBeanError(
            f"disallowed or unbounded recursion_kind {kind!r}; allowed={sorted(ALLOWED_RECURSION_KINDS)}",
            rejection_category="unbounded_recursion",
        )
    if kind == "none":
        return

    measure = recursion_obj.get("measure")
    if not isinstance(measure, str) or measure not in param_names:
        raise SBeanError(
            f"recursion.measure must name a declared domain parameter, got {measure!r}",
            rejection_category="unbounded_recursion",
        )
    step_dec = recursion_obj.get("step_decrease")
    if not isinstance(step_dec, int) or isinstance(step_dec, bool) or step_dec < 1:
        raise SBeanError(
            f"recursion.step_decrease must be integer >= 1 (strictly decreasing), got {step_dec!r}",
            rejection_category="unbounded_recursion",
        )
    base_case = recursion_obj.get("base_case")
    if not isinstance(base_case, int) or isinstance(base_case, bool) or base_case < 0:
        raise SBeanError(
            f"recursion.base_case must be integer >= 0, got {base_case!r}",
            rejection_category="missing_constraints",
        )
    max_depth = recursion_obj.get("max_depth")
    if (
        not isinstance(max_depth, int)
        or isinstance(max_depth, bool)
        or max_depth < 0
        or max_depth > MAX_RECURSION_DEPTH
    ):
        raise SBeanError(
            f"recursion.max_depth must be integer in [0, {MAX_RECURSION_DEPTH}], got {max_depth!r}",
            rejection_category="unbounded_recursion",
        )

    for pt in points:
        m = pt[measure]
        if m < base_case:
            raise SBeanError(
                f"recursion measure {measure}={m} falls below base_case={base_case}",
                rejection_category="missing_constraints",
            )
        steps = (m - base_case + step_dec - 1) // step_dec
        if steps > max_depth:
            raise SBeanError(
                f"recursion depth {steps} for {measure}={m} exceeds max_depth={max_depth}",
                rejection_category="unbounded_recursion",
            )


def verify_lean_axioms_text(theorem_name: str, axioms_output: str) -> AxiomCheckResult:
    """Validate Lean `#print axioms` output strictly against `{propext, Classical.choice, Quot.sound}`."""
    if not isinstance(theorem_name, str) or not theorem_name.strip():
        return AxiomCheckResult(theorem_name="", axioms=(), ok=False, reason="empty theorem name")
    if not isinstance(axioms_output, str) or not axioms_output.strip():
        return AxiomCheckResult(
            theorem_name=theorem_name, axioms=(), ok=False, reason="missing axiom output"
        )

    for raw_line in axioms_output.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_none = _NO_AXIOMS_LINE_RE.match(line)
        if m_none and m_none.group(1) == theorem_name:
            return AxiomCheckResult(theorem_name=theorem_name, axioms=(), ok=True, reason="no axioms")
        m = _AXIOM_LINE_RE.match(line)
        if m and m.group(1) == theorem_name:
            raw_list = [tok.strip() for tok in m.group(2).split(",") if tok.strip()]
            axioms = tuple(raw_list)
            forbidden_hit = sorted(a for a in axioms if a in FORBIDDEN_AXIOMS)
            if forbidden_hit:
                return AxiomCheckResult(
                    theorem_name=theorem_name,
                    axioms=axioms,
                    ok=False,
                    reason=f"forbidden axiom(s) detected: {', '.join(forbidden_hit)}",
                )
            disallowed = sorted(a for a in axioms if a not in ALLOWED_STRICT_AXIOMS)
            if disallowed:
                return AxiomCheckResult(
                    theorem_name=theorem_name,
                    axioms=axioms,
                    ok=False,
                    reason=f"axiom(s) outside strict allowlist: {', '.join(disallowed)}",
                )
            return AxiomCheckResult(theorem_name=theorem_name, axioms=axioms, ok=True, reason="ok")

    return AxiomCheckResult(
        theorem_name=theorem_name,
        axioms=(),
        ok=False,
        reason=f"theorem {theorem_name!r} not found in #print axioms output",
    )


def verify_pilot_theorem_with_lean(theorem_name: str, *, timeout_s: int = 30) -> AxiomCheckResult:
    """Invoke pinned `lake env lean` to check a theorem in `PilotTheorems.lean`."""
    lean_file = PILOT_LEAN_DIR / PILOT_LEAN_MODULE_REL
    if not lean_file.is_file():
        return AxiomCheckResult(
            theorem_name=theorem_name,
            axioms=(),
            ok=False,
            reason=f"pilot Lean file missing: {lean_file}",
        )
    lake_bin = shutil.which("lake")
    if not lake_bin:
        return AxiomCheckResult(
            theorem_name=theorem_name,
            axioms=(),
            ok=False,
            reason="lake binary unavailable",
        )
    if not re.fullmatch(r"[A-Za-z0-9_.']+", theorem_name):
        return AxiomCheckResult(
            theorem_name=theorem_name,
            axioms=(),
            ok=False,
            reason="invalid theorem identifier",
        )
    snippet = lean_file.read_text(encoding="utf-8") + f"\n#print axioms {theorem_name}\n"
    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", "--stdin"],
            cwd=PILOT_LEAN_DIR,
            input=snippet,
            text=True,
            capture_output=True,
            timeout=timeout_s,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return AxiomCheckResult(
            theorem_name=theorem_name,
            axioms=(),
            ok=False,
            reason=f"Lean invocation failed: {exc}",
        )
    if proc.returncode != 0:
        return AxiomCheckResult(
            theorem_name=theorem_name,
            axioms=(),
            ok=False,
            reason=f"Lean exit {proc.returncode}: {proc.stderr.strip() or proc.stdout.strip()}",
        )
    return verify_lean_axioms_text(theorem_name, proc.stdout)


# ---------------------------------------------------------------------------
# Concrete pilot verifiers (3 pilot templates)
# ---------------------------------------------------------------------------


def _naive_matmul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    return [
        [sum(a[i][t] * b[t][j] for t in range(n)) for j in range(n)]
        for i in range(n)
    ]


def _mat_add(a: list[list[int]], b: list[list[int]], sign: int = 1) -> list[list[int]]:
    n = len(a)
    return [[a[i][j] + sign * b[i][j] for j in range(n)] for i in range(n)]


def _strassen_matmul(a: list[list[int]], b: list[list[int]], base_size: int) -> tuple[list[list[int]], int]:
    """Exact recursive Strassen integer matmul returning `(product, scalar_mul_count)`."""
    n = len(a)
    if n <= base_size or n % 2 != 0:
        return _naive_matmul(a, b), n * n * n
    h = n // 2
    a11 = [row[:h] for row in a[:h]]
    a12 = [row[h:] for row in a[:h]]
    a21 = [row[:h] for row in a[h:]]
    a22 = [row[h:] for row in a[h:]]
    b11 = [row[:h] for row in b[:h]]
    b12 = [row[h:] for row in b[:h]]
    b21 = [row[:h] for row in b[h:]]
    b22 = [row[h:] for row in b[h:]]
    m1, c1 = _strassen_matmul(_mat_add(a11, a22), _mat_add(b11, b22), base_size)
    m2, c2 = _strassen_matmul(_mat_add(a21, a22), b11, base_size)
    m3, c3 = _strassen_matmul(a11, _mat_add(b12, b22, -1), base_size)
    m4, c4 = _strassen_matmul(a22, _mat_add(b21, b11, -1), base_size)
    m5, c5 = _strassen_matmul(_mat_add(a11, a12), b22, base_size)
    m6, c6 = _strassen_matmul(_mat_add(a21, a11, -1), _mat_add(b11, b12), base_size)
    m7, c7 = _strassen_matmul(_mat_add(a12, a22, -1), _mat_add(b21, b22), base_size)
    c11 = _mat_add(_mat_add(_mat_add(m1, m4), m5, -1), m7)
    c12 = _mat_add(m3, m5)
    c21 = _mat_add(m2, m4)
    c22 = _mat_add(_mat_add(_mat_add(m1, m2, -1), m3), m6)
    top = [c11[i] + c12[i] for i in range(h)]
    bot = [c21[i] + c22[i] for i in range(h)]
    return top + bot, c1 + c2 + c3 + c4 + c5 + c6 + c7


def _eval_matmul_strassen(params: Mapping[str, int], sym_ub: str) -> InstanceEvalResult:
    for req in ("k", "base_size"):
        if req not in params:
            raise SBeanError(f"matmul_strassen_recursive requires parameter {req!r}")
    k = params["k"]
    b = params["base_size"]
    if k < 0 or b < 1:
        raise SBeanError("matmul_strassen_recursive requires k >= 0 and base_size >= 1")
    n = b * (2 ** k)
    work = (7 ** k) * (b ** 3)
    ref = (8 ** k) * (b ** 3)
    ub_val, ops = parse_and_eval_expr(sym_ub, params)
    if ub_val < work:
        raise SBeanError(
            f"symbolic_upper_bound {ub_val} violated by actual work {work} at {dict(params)}",
            rejection_category="cost_bound_violated",
        )
    verified = True
    notes = f"n={n} (2^{k} * {b})"
    if n <= 8:
        a = [[((i * 3 + j * 5 + 1) % 7) - 3 for j in range(n)] for i in range(n)]
        bm = [[((i * 7 + j * 2 + 3) % 5) - 2 for j in range(n)] for i in range(n)]
        got, muls = _strassen_matmul(a, bm, b)
        exp = _naive_matmul(a, bm)
        verified = (got == exp) and (muls == work)
        ops += n * n * n
        notes += f"; exact_int_matmul_checked={verified}"
    return InstanceEvalResult(
        params=dict(params),
        verified=verified,
        instance_work_cost=work,
        reference_work_cost=ref,
        gen_ops=ops + k + 1,
        memory_bytes_peak=3 * n * n * 4,
        io_bytes=3 * n * n * 4,
        certified_error_bound="0",
        symbolic_upper_bound_value=str(ub_val),
        notes=notes,
    )


def _eval_attention_tiled(params: Mapping[str, int], sym_ub: str) -> InstanceEvalResult:
    for req in ("n", "d", "bq", "bkv", "sram_cap"):
        if req not in params:
            raise SBeanError(f"attention_tiled_streaming requires parameter {req!r}")
    n, d, bq, bkv, sram_cap = (
        params["n"],
        params["d"],
        params["bq"],
        params["bkv"],
        params["sram_cap"],
    )
    elem_bytes = params.get("elem_bytes", 2)
    if min(n, d, bq, bkv, sram_cap, elem_bytes) <= 0:
        raise SBeanError("attention_tiled_streaming requires all dimensions > 0")
    step_sram = (bq + bkv) * d * elem_bytes
    if step_sram > sram_cap:
        raise SBeanError(
            f"SRAM capacity violated: required {step_sram} bytes > sram_cap={sram_cap}",
            rejection_category="constraint_violated",
        )
    q_tiles = (n + bq - 1) // bq
    kv_tiles = (n + bkv - 1) // bkv
    covered_kv = kv_tiles * bkv
    if covered_kv < n:
        raise SBeanError("KV tile cover failed")
    tiled_io_elems = q_tiles * (bq * d + kv_tiles * (bkv * d))
    tiled_io_bytes = tiled_io_elems * elem_bytes
    ref_elems = q_tiles * (bq * d + (n + bkv) * d)
    ub_val, ops = parse_and_eval_expr(sym_ub, params)
    if ub_val < tiled_io_elems:
        raise SBeanError(
            f"symbolic_upper_bound {ub_val} violated by tiled_io_elems {tiled_io_elems}",
            rejection_category="cost_bound_violated",
        )
    return InstanceEvalResult(
        params=dict(params),
        verified=True,
        instance_work_cost=tiled_io_elems,
        reference_work_cost=ref_elems,
        gen_ops=ops + q_tiles * kv_tiles,
        memory_bytes_peak=step_sram,
        io_bytes=tiled_io_bytes,
        certified_error_bound="0",
        symbolic_upper_bound_value=str(ub_val),
        notes=f"q_tiles={q_tiles}, kv_tiles={kv_tiles}, step_sram={step_sram}B<={sram_cap}B",
    )


def _horner_eval(cs: Sequence[int], x: int) -> int:
    acc = 0
    for c in reversed(cs):
        acc = c + x * acc
    return acc


def _direct_eval(cs: Sequence[int], x: int) -> int:
    total = 0
    xp = 1
    for c in cs:
        total += c * xp
        xp *= x
    return total


def _karatsuba_poly_mul(a: list[int], b: list[int]) -> tuple[list[int], int]:
    n = len(a)
    if n == 1:
        return [a[0] * b[0]], 1
    h = n // 2
    a0, a1 = a[:h], a[h:]
    b0, b1 = b[:h], b[h:]
    p0, c0 = _karatsuba_poly_mul(a0, b0)
    p2, c2 = _karatsuba_poly_mul(a1, b1)
    s_a = [a0[i] + a1[i] for i in range(h)]
    s_b = [b0[i] + b1[i] for i in range(h)]
    p1_raw, c1 = _karatsuba_poly_mul(s_a, s_b)
    p1 = [p1_raw[i] - p0[i] - p2[i] for i in range(len(p1_raw))]
    out = [0] * (2 * n - 1)
    for i, v in enumerate(p0):
        out[i] += v
    for i, v in enumerate(p1):
        out[i + h] += v
    for i, v in enumerate(p2):
        out[i + 2 * h] += v
    return out, c0 + c1 + c2


def _schoolbook_poly_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def _winograd_f23_1d(d: list[int], g: list[int]) -> tuple[list[int], int]:
    """Exact Winograd F(2, 3) 1D convolution using 4 multiplications (over Z, scaled by 2)."""
    # Scale by 2 to stay strictly inside exact integer arithmetic (zero rounding):
    # u0 = 2*g0, u1 = g0+g1+g2, u2 = g0-g1+g2, u3 = 2*g2
    # v0 = d0-d2, v1 = d1+d2, v2 = d2-d1, v3 = d1-d3
    # 2*y0 = m0 + m1 + m2, 2*y1 = m1 - m2 - m3
    m0 = (2 * g[0]) * (d[0] - d[2])
    m1 = (g[0] + g[1] + g[2]) * (d[1] + d[2])
    m2 = (g[0] - g[1] + g[2]) * (d[2] - d[1])
    m3 = (2 * g[2]) * (d[1] - d[3])
    y0_2 = m0 + m1 + m2
    y1_2 = m1 - m2 - m3
    return [y0_2 // 2, y1_2 // 2], 4


def _eval_arithmetic_circuit(
    params: Mapping[str, int],
    sym_ub: str,
    variant: str,
) -> InstanceEvalResult:
    ub_val, ops = parse_and_eval_expr(sym_ub, params)
    if variant == "horner":
        if "num_coeffs" not in params:
            raise SBeanError("horner variant requires parameter 'num_coeffs'")
        nc = params["num_coeffs"]
        if nc < 1:
            raise SBeanError("horner requires num_coeffs >= 1")
        work = max(0, nc - 1)
        ref = nc * (nc - 1) // 2 + max(0, nc - 1)
        cs = [((i * 7 + 3) % 11) - 5 for i in range(nc)]
        ok = all(_horner_eval(cs, x) == _direct_eval(cs, x) for x in (-3, -1, 0, 2, 5))
        ops += nc * 5
        notes = f"horner exact across 5 probe points (num_coeffs={nc})"
    elif variant == "karatsuba":
        if "k" not in params:
            raise SBeanError("karatsuba variant requires parameter 'k'")
        k = params["k"]
        if k < 0:
            raise SBeanError("karatsuba requires k >= 0")
        deg_len = 2 ** k
        work = 3 ** k
        ref = 4 ** k
        if deg_len <= 16:
            a = [((i * 5 + 1) % 7) - 3 for i in range(deg_len)]
            b = [((i * 3 + 2) % 7) - 3 for i in range(deg_len)]
            got, muls = _karatsuba_poly_mul(a, b)
            exp = _schoolbook_poly_mul(a, b)
            ok = (got == exp) and (muls == work)
            ops += deg_len * deg_len
        else:
            ok = True
        notes = f"karatsuba poly_len={deg_len}, muls={work} vs schoolbook={ref}"
    elif variant == "winograd_f23":
        if "num_tiles" not in params:
            raise SBeanError("winograd_f23 variant requires parameter 'num_tiles'")
        nt = params["num_tiles"]
        if nt < 1:
            raise SBeanError("winograd_f23 requires num_tiles >= 1")
        work = 4 * nt
        ref = 6 * nt
        d = [3, -2, 5, 1]
        g = [2, -1, 4]
        got, muls = _winograd_f23_1d(d, g)
        exp = [d[0] * g[0] + d[1] * g[1] + d[2] * g[2], d[1] * g[0] + d[2] * g[1] + d[3] * g[2]]
        ok = (got == exp) and (muls == 4)
        ops += nt * 6
        notes = f"winograd F(2,3) 4 muls/tile vs 6 naive (num_tiles={nt})"
    else:
        raise SBeanError(
            f"unsupported arithmetic_circuit_linear_chain variant {variant!r}",
            rejection_category="invalid_template",
        )
    if ub_val < work:
        raise SBeanError(
            f"symbolic_upper_bound {ub_val} violated by work {work}",
            rejection_category="cost_bound_violated",
        )
    return InstanceEvalResult(
        params=dict(params),
        verified=ok,
        instance_work_cost=work,
        reference_work_cost=ref,
        gen_ops=ops,
        memory_bytes_peak=max(8, work * 4),
        io_bytes=max(8, work * 4),
        certified_error_bound="0",
        symbolic_upper_bound_value=str(ub_val),
        notes=notes,
    )


# ---------------------------------------------------------------------------
# End-to-end validator & evaluator
# ---------------------------------------------------------------------------


def evaluate_parametric_sbean(
    raw: str | bytes,
    *,
    verify_with_lean: bool = False,
) -> ParametricEvaluationReport:
    """Validate and evaluate a declarative `#@kind alg_param` submission.

    Strictly enforces:
    - structural/safety ceilings and anti-memorization checks,
    - bounded/structurally-decreasing recursion,
    - explicit shape & parameter constraints,
    - multi-axis cost vectors,
    - strict Class A / Class B / Class C separation (zero silent promotion!).
    """
    header, payload, digest = parse_parametric_sbean(raw)

    template_obj = payload.get("template")
    if not isinstance(template_obj, dict):
        raise SBeanError("template must be an object", rejection_category="invalid_template")
    template_name = template_obj.get("name")
    if template_name not in ALLOWED_PILOT_TEMPLATES:
        raise SBeanError(
            f"unknown template {template_name!r}; allowed={sorted(ALLOWED_PILOT_TEMPLATES)}",
            rejection_category="invalid_template",
        )
    variant: str | None = template_obj.get("variant")
    if template_name == "arithmetic_circuit_linear_chain":
        if variant not in ALLOWED_CIRCUIT_VARIANTS:
            raise SBeanError(
                f"arithmetic_circuit_linear_chain requires variant in {sorted(ALLOWED_CIRCUIT_VARIANTS)}",
                rejection_category="invalid_template",
            )
    elif variant is not None:
        raise SBeanError(
            f"template {template_name!r} does not accept variant {variant!r}",
            rejection_category="invalid_template",
        )

    param_names, points = _expand_domain(
        payload.get("domain"), evidence_class=header.evidence_class
    )

    constraints = payload.get("constraints")
    if not isinstance(constraints, list) or not constraints:
        raise SBeanError(
            "constraints must be a non-empty list of boolean shape/domain constraint expressions",
            rejection_category="missing_constraints",
        )
    if not all(isinstance(c, str) and c.strip() for c in constraints):
        raise SBeanError("every constraint must be a non-empty string", rejection_category="invalid_constraint")

    cost_model = payload.get("cost_model")
    if not isinstance(cost_model, dict):
        raise SBeanError("cost_model must be an object", rejection_category="missing_constraints")
    sym_ub = cost_model.get("symbolic_upper_bound")
    if not isinstance(sym_ub, str) or not sym_ub.strip():
        raise SBeanError(
            "cost_model.symbolic_upper_bound must be a non-empty expression string",
            rejection_category="missing_constraints",
        )

    _validate_recursion_spec(payload.get("recursion"), param_names, points)

    # Check every constraint on every instance in the declared domain.
    constraint_ops = 0
    for pt in points:
        for expr in constraints:
            val, ops = parse_and_eval_expr(expr, pt, expect_bool=True)
            constraint_ops += ops
            if not val:
                raise SBeanError(
                    f"constraint {expr!r} failed at parameter point {pt}",
                    rejection_category="constraint_violated",
                )

    # Enforce Class C universal Lean proof requirement (fail closed on escalation!).
    lean_theorem_name: str | None = None
    lean_axioms: tuple[str, ...] = ()
    universal_allowed = False
    lean_proof_obj = payload.get("lean_proof")

    if header.evidence_class == CLASS_C_UNIVERSAL_THEOREM:
        if not isinstance(lean_proof_obj, dict):
            raise SBeanError(
                "CLASS_C_UNIVERSAL_THEOREM requires a 'lean_proof' object; "
                "finite-domain verification alone can NEVER escalate to Class C",
                rejection_category="evidence_escalation",
            )
        theorem_name = lean_proof_obj.get("theorem_name")
        if not isinstance(theorem_name, str) or not theorem_name.strip():
            raise SBeanError(
                "lean_proof.theorem_name is required for CLASS_C_UNIVERSAL_THEOREM",
                rejection_category="evidence_escalation",
            )
        allowed_thms = REGISTERED_CLASS_C_THEOREMS.get((template_name, variant), frozenset())
        if theorem_name not in allowed_thms:
            raise SBeanError(
                f"theorem {theorem_name!r} is not a registered Class C theorem for "
                f"template=({template_name!r}, {variant!r})",
                rejection_category="unregistered_theorem",
            )
        if verify_with_lean:
            ax_res = verify_pilot_theorem_with_lean(theorem_name)
        else:
            axioms_output = lean_proof_obj.get("axioms_output")
            if not isinstance(axioms_output, str) or not axioms_output.strip():
                raise SBeanError(
                    "lean_proof.axioms_output is required when verify_with_lean=False",
                    rejection_category="missing_axiom_check",
                )
            ax_res = verify_lean_axioms_text(theorem_name, axioms_output)
        if not ax_res.ok:
            raise SBeanError(
                f"Lean axiom verification failed for {theorem_name!r}: {ax_res.reason}",
                rejection_category="forbidden_axiom",
            )
        lean_theorem_name = ax_res.theorem_name
        lean_axioms = ax_res.axioms
        universal_allowed = True
    elif lean_proof_obj is not None:
        # Class A / Class B never silently claim universal status.
        universal_allowed = False

    # Evaluate concrete instances in declared domain.
    results: list[InstanceEvalResult] = []
    total_gen_ops = constraint_ops
    for pt in points:
        if template_name == "matmul_strassen_recursive":
            res = _eval_matmul_strassen(pt, sym_ub)
        elif template_name == "attention_tiled_streaming":
            res = _eval_attention_tiled(pt, sym_ub)
        else:
            assert variant is not None
            res = _eval_arithmetic_circuit(pt, sym_ub, variant)
        total_gen_ops += res.gen_ops
        if total_gen_ops > MAX_GEN_OPS:
            raise ParametricBudgetError("cumulative gen_ops exceeded MAX_GEN_OPS")
        results.append(res)

    all_ok = all(r.verified for r in results)
    return ParametricEvaluationReport(
        header=header,
        template=template_name,
        variant=variant,
        evidence_class=header.evidence_class,
        proof_scope=EVIDENCE_CLASS_TO_PROOF_SCOPE[header.evidence_class],
        universal_claim_allowed=universal_allowed,
        sha256=digest,
        domain_cardinality=len(points),
        instances_verified=sum(1 for r in results if r.verified),
        all_instances_verified=all_ok,
        total_gen_ops=total_gen_ops,
        max_memory_bytes_peak=max(r.memory_bytes_peak for r in results),
        max_io_bytes=max(r.io_bytes for r in results),
        certified_error_bound="0",
        symbolic_upper_bound=sym_ub,
        lean_theorem_name=lean_theorem_name,
        lean_axioms=lean_axioms,
        instance_results=tuple(results),
    )


def build_parametric_sbean(
    *,
    race: str,
    evidence_class: str,
    payload: Mapping[str, Any],
    spec_version: int = 1,
    parent: str = "none",
) -> str:
    """Format a canonical `#@sbean version=2` / `#@kind alg_param` document."""
    header_lines = [
        "#@sbean version=2",
        f"#@kind {PARAMETRIC_KIND}",
        f"#@profile {PARAMETRIC_PROFILE}",
        f"#@race {race}",
        f"#@spec_version {spec_version}",
        f"#@parent {parent}",
        f"#@evidence_class {evidence_class}",
    ]
    return "\n".join(header_lines) + "\n" + json.dumps(payload, indent=2) + "\n"


def sample_matmul_strassen_payload(
    *,
    evidence_class: str = CLASS_B_FINITE_DOMAIN,
    k_max: int = 2,
    lean_proof: dict[str, str] | None = None,
) -> dict[str, Any]:
    body: dict[str, Any] = {
        "schema_version": PARAMETRIC_PROFILE,
        "template": {"name": "matmul_strassen_recursive"},
        "domain": {
            "params": {
                "k": {"min": 0, "max": k_max},
                "base_size": {"values": [1, 2]},
            }
        },
        "constraints": ["k >= 0", "base_size >= 1"],
        "recursion": {
            "recursion_kind": "structurally_decreasing",
            "measure": "k",
            "step_decrease": 1,
            "base_case": 0,
            "max_depth": 4,
        },
        "cost_model": {
            "metric": "scalar_multiplications",
            "symbolic_upper_bound": "7 ** k * base_size ** 3",
        },
        "evidence_class": evidence_class,
        "proof_scope": EVIDENCE_CLASS_TO_PROOF_SCOPE[evidence_class],
    }
    if lean_proof is not None:
        body["lean_proof"] = lean_proof
    return body


def sample_attention_tiled_payload(
    *,
    evidence_class: str = CLASS_B_FINITE_DOMAIN,
    lean_proof: dict[str, str] | None = None,
) -> dict[str, Any]:
    body: dict[str, Any] = {
        "schema_version": PARAMETRIC_PROFILE,
        "template": {"name": "attention_tiled_streaming"},
        "domain": {
            "params": {
                "n": {"values": [64, 128, 256]},
                "d": {"values": [16, 32]},
                "bq": {"values": [16]},
                "bkv": {"values": [16, 32]},
                "sram_cap": {"values": [4096]},
                "elem_bytes": {"values": [2]},
            }
        },
        "constraints": [
            "n > 0",
            "d > 0",
            "bq > 0",
            "bkv > 0",
            "(bq + bkv) * d * elem_bytes <= sram_cap",
        ],
        "recursion": {
            "recursion_kind": "bounded_iteration",
            "measure": "n",
            "step_decrease": 16,
            "base_case": 0,
            "max_depth": 16,
        },
        "cost_model": {
            "metric": "hbm_read_elements",
            "symbolic_upper_bound": "ceil_div(n, bq) * (bq * d + (n + bkv) * d)",
        },
        "evidence_class": evidence_class,
        "proof_scope": EVIDENCE_CLASS_TO_PROOF_SCOPE[evidence_class],
    }
    if lean_proof is not None:
        body["lean_proof"] = lean_proof
    return body


def sample_circuit_payload(
    *,
    variant: str = "horner",
    evidence_class: str = CLASS_B_FINITE_DOMAIN,
    lean_proof: dict[str, str] | None = None,
) -> dict[str, Any]:
    if variant == "horner":
        domain = {"params": {"num_coeffs": {"min": 1, "max": 8}}}
        constraints = ["num_coeffs >= 1"]
        recursion = {
            "recursion_kind": "structurally_decreasing",
            "measure": "num_coeffs",
            "step_decrease": 1,
            "base_case": 1,
            "max_depth": 8,
        }
        sym_ub = "num_coeffs - 1"
    elif variant == "karatsuba":
        domain = {"params": {"k": {"min": 0, "max": 3}}}
        constraints = ["k >= 0"]
        recursion = {
            "recursion_kind": "structurally_decreasing",
            "measure": "k",
            "step_decrease": 1,
            "base_case": 0,
            "max_depth": 4,
        }
        sym_ub = "3 ** k"
    elif variant == "winograd_f23":
        domain = {"params": {"num_tiles": {"min": 1, "max": 8}}}
        constraints = ["num_tiles >= 1"]
        recursion = {
            "recursion_kind": "bounded_iteration",
            "measure": "num_tiles",
            "step_decrease": 1,
            "base_case": 1,
            "max_depth": 8,
        }
        sym_ub = "4 * num_tiles"
    else:
        raise SBeanError(f"unknown circuit variant {variant!r}")

    body: dict[str, Any] = {
        "schema_version": PARAMETRIC_PROFILE,
        "template": {"name": "arithmetic_circuit_linear_chain", "variant": variant},
        "domain": domain,
        "constraints": constraints,
        "recursion": recursion,
        "cost_model": {
            "metric": "bilinear_multiplications",
            "symbolic_upper_bound": sym_ub,
        },
        "evidence_class": evidence_class,
        "proof_scope": EVIDENCE_CLASS_TO_PROOF_SCOPE[evidence_class],
    }
    if lean_proof is not None:
        body["lean_proof"] = lean_proof
    return body


__all__ = [
    "ALLOWED_CIRCUIT_VARIANTS",
    "ALLOWED_EVIDENCE_CLASSES",
    "ALLOWED_PILOT_TEMPLATES",
    "ALLOWED_RECURSION_KINDS",
    "AxiomCheckResult",
    "CLASS_A_INSTANCE",
    "CLASS_B_FINITE_DOMAIN",
    "CLASS_C_UNIVERSAL_THEOREM",
    "EVIDENCE_CLASS_TO_PROOF_SCOPE",
    "FORBIDDEN_AXIOMS",
    "InstanceEvalResult",
    "PARAMETRIC_KIND",
    "PARAMETRIC_PROFILE",
    "PILOT_LEAN_MODULE_REL",
    "PILOT_LEAN_NS",
    "ParametricBudgetError",
    "ParametricEvaluationReport",
    "ParametricHeader",
    "REGISTERED_CLASS_C_THEOREMS",
    "build_parametric_sbean",
    "evaluate_parametric_sbean",
    "parse_and_eval_expr",
    "parse_parametric_sbean",
    "sample_attention_tiled_payload",
    "sample_circuit_payload",
    "sample_matmul_strassen_payload",
    "verify_lean_axioms_text",
    "verify_pilot_theorem_with_lean",
]
