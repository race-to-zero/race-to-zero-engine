# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Bounded, fail-closed replay bridge for Generation IV races ``G4-01`` and ``G4-02``.

Bridges:
- ``G4-01`` (``ExactLowPrecArith``) -> ``checkers/exact_lowprec.py`` + optional Lean 4.14.0 replay.
- ``G4-02`` (``UnbiasedEstimator``) -> ``checkers/unbiased_estimator.py`` + optional Lean 4.14.0 replay.

Security & trust properties:
- Pure Python standard library only.
- Strict byte cap, pre-parse nesting-depth limit, duplicate-key rejection, float/NaN/Infinity
  rejection, strict int/bool separation, BOM/NUL rejection.
- Frozen case specifications are resolved strictly from ``challenges/G4-01/v1/cases.json``
  and ``challenges/G4-02/v1/cases.json``; participants cannot weaken domains, tolerances,
  variance bounds, or oracle charges.
- Canonical ``.sbean`` v2 header parser enforces ``#@sbean version=2``, ``#@kind alg``,
  ``#@race``, ``#@spec_version 1``, ``#@case``, and optional ``#@parent`` while rejecting
  raw JSON disguised as ``.sbean`` and duplicate/unknown directives.
- Optional Lean replay generates strictly data-only snippets (validated ints/rationals and
  whitelisted constructors only), runs ``lake env lean --stdin`` with a hard timeout, and
  checks ``#print axioms`` allows only ``{propext, Classical.choice, Quot.sound}``.
- Fails closed on any parsing, domain, numerical, cost, timeout, or axiom error.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
import pathlib
import re
import shutil
import subprocess
from typing import Any, Mapping, Sequence

from checkers import exact_lowprec as elp
from checkers import unbiased_estimator as ue

RECEIPT_VERSION = "rtz-receipt-v1"
EXPECTED_LEAN_VERSION = "4.14.0"
MAX_PAYLOAD_BYTES = 131_072
MAX_SBEAN_LINES = 1_200
MAX_JSON_DEPTH = 10
MAX_PRODUCTS = 64
MAX_DOMAIN_SIZE = 512
MAX_OUTCOMES = 4_096
MAX_COORDS = 256
LEAN_TIMEOUT_SECONDS = 120

SUPPORTED_G4_RACES: frozenset[str] = frozenset({"G4-01", "G4-02"})

_REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
_CHALLENGES_DIR = _REPO_ROOT / "challenges"
_LEAN_DIR = pathlib.Path(__file__).resolve().parent / "lean"
_CHECK_AXIOMS_PATH = _LEAN_DIR / "check_axioms.py"

_THEOREM_BY_RACE: dict[str, str] = {
    "G4-01": "RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound",
    "G4-02": "RaceToZero.Families.UnbiasedEstimator.checkUnbiasedEstimator_sound",
}

_ASSUMPTIONS_BY_RACE: dict[str, list[str]] = {
    "G4-01": [
        "Lean 4.14.0 kernel and Lake toolchain trusted (pure core, zero Mathlib).",
        "Exact fixed-set FP4 E2M1 scaled-by-2 bilinear decomposition over the FULL declared two's-complement domain.",
        "Scalar exactness lifts algebraically to GEMM via lift_scalar_to_gemm; excludes tensor-core latency, MXFP4 shared-exponent scaling, and Safe Bean runtime lowering.",
    ],
    "G4-02": [
        "Lean 4.14.0 kernel and Lake toolchain trusted (pure core, zero Mathlib).",
        "Finite discrete exact rational normalisation, coordinate-wise unbiasedness, trace variance bound, and charged expected work only.",
        "Excludes floating-point rounding, Monte Carlo concentration, PRNG hardware cost, and end-to-end training convergence.",
    ],
}

_G4_01_REVIEWED_SCHEMES: dict[str, tuple[str, Any]] = {
    "int4_outer_2x2_hi_lo": ("G4-01-1", elp.build_int4_x_int4_baseline),
    "int4_karatsuba_3prod_hi_lo_sum": ("G4-01-1", elp.build_int4_x_int4_reference),
    "int4_int8_baseline_6prod": ("G4-01-2", elp.build_int4_x_int8_baseline),
    "int4_int8_hybrid_karatsuba_5prod": ("G4-01-2", elp.build_int4_x_int8_reference),
    "int8_baseline_9prod": ("G4-01-3", lambda: elp.build_int8_x_int8_baseline(symmetric=False)),
    "int8_karatsuba_6prod": ("G4-01-3", lambda: elp.build_int8_x_int8_reference(symmetric=False)),
    "int8_karatsuba_6prod_r1_7_56": (
        "G4-01-3",
        lambda: elp.build_int8_x_int8_reference(symmetric=False, radix=(1, 7, 56)),
    ),
    "ternary_int8_3prod": ("G4-01-4", lambda: elp.build_ternary_x_int8_reference(symmetric=False)),
}

_G4_01_LEAN_THEOREM_OVERRIDES: dict[str, str] = {
    "int4_karatsuba_3prod_hi_lo_sum": "RaceToZero.Families.ExactLowPrecArith.int4xInt4_3prod_verified",
}

_HEADER_KEYS_REQUIRED: frozenset[str] = frozenset({
    "sbean",
    "kind",
    "race",
    "spec_version",
    "case",
})
_HEADER_KEYS_OPTIONAL: frozenset[str] = frozenset({"parent"})
_PARENT_ID_RE = re.compile(r"^[A-Za-z0-9._:-]{1,64}$")
_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{0,63}$")
_INT_LIST_RE = re.compile(r"^\[(?:\s*-?\d+(?:\s*,\s*-?\d+)*\s*)?\]$")
_FRAC_STR_RE = re.compile(r"^-?\d+(?:/[1-9]\d*)?$")


class G4ReplayError(ValueError):
    """Structured fail-closed error carrying a canonical ``rejection_category``."""

    def __init__(self, message: str, *, rejection_category: str = "invalid_syntax") -> None:
        super().__init__(message)
        self.rejection_category = rejection_category


# ============================================================================
# Canonical hashing, receipt construction & axiom checking
# ============================================================================


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _sha256_hex(data: str | bytes) -> str:
    raw = data.encode("utf-8") if isinstance(data, str) else data
    return hashlib.sha256(raw).hexdigest()


def _frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def _finalize_receipt(receipt: dict[str, Any]) -> dict[str, Any]:
    out = dict(receipt)
    out.pop("receipt_sha256", None)
    out["receipt_sha256"] = _sha256_hex(_canonical_json(out))
    return out


def _make_receipt(
    *,
    race_id: str | None,
    case_id: str | None,
    spec_version: int | None,
    accepted: bool,
    cost: int | str | None,
    secondary_metrics: dict[str, Any],
    rejection_category: str | None,
    error: str | None,
    lean_verified: bool,
    theorem: str | None,
    axioms: Sequence[str],
    canonical_plan_sha256: str | None,
    source_kind: str,
    parser_mode: str,
    lean_version: str = "not_requested",
    canonical_sbean_sha256: str | None = None,
) -> dict[str, Any]:
    body: dict[str, Any] = {
        "receipt_version": RECEIPT_VERSION,
        "race_id": race_id,
        "case_id": case_id,
        "spec_version": spec_version,
        "canonical_plan_sha256": canonical_plan_sha256,
        "accepted": accepted,
        "cost": cost if accepted else None,
        "secondary_metrics": secondary_metrics,
        "rejection_category": None if accepted else (rejection_category or "mathematically_incorrect"),
        "lean_verified": lean_verified,
        "theorem": theorem,
        "axioms": sorted(set(axioms)),
        "lean_version": lean_version,
        "assumptions": list(_ASSUMPTIONS_BY_RACE.get(race_id or "", [
            "Submission rejected before verifier execution."
        ])),
        "replay_command": f"python3 -m checkers.g4_replay --input <candidate.{source_kind}>",
        "error": None if accepted else error,
        "source_kind": source_kind,
        "parser_mode": parser_mode,
        "signing_note": (
            "Unsigned local receipt digest only; production receipts require "
            "an external operator signing key outside workers."
        ),
    }
    if canonical_sbean_sha256 is not None:
        body["canonical_sbean_sha256"] = canonical_sbean_sha256
    return _finalize_receipt(body)


def _load_check_axioms():
    spec = importlib.util.spec_from_file_location("rtz_g4_check_axioms", _CHECK_AXIOMS_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load {_CHECK_AXIOMS_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = pathlib.Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file():
        return str(elan_lake)
    raise FileNotFoundError("Could not locate 'lake' binary on PATH or ~/.elan/bin/lake.")


def _run_lean_snippet(
    snippet: str,
    required_theorems: Sequence[str],
    timeout_seconds: int = LEAN_TIMEOUT_SECONDS,
) -> tuple[bool, list[str], str, str | None, str | None]:
    """Run a data-only Lean 4.14.0 snippet and verify ``#print axioms``.

    Returns ``(ok, axioms, lean_version, error, rejection_category)``.
    """
    try:
        lake = _find_lake()
    except FileNotFoundError as exc:
        return False, [], "unavailable", str(exc), "lean_verification_failed"

    try:
        vproc = subprocess.run(
            [lake, "env", "lean", "--version"],
            cwd=_LEAN_DIR,
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        lean_version = vproc.stdout.strip() if vproc.returncode == 0 else "unknown"
    except (subprocess.TimeoutExpired, OSError):
        lean_version = "unknown"

    try:
        proc = subprocess.run(
            [lake, "env", "lean", "--stdin"],
            input=snippet,
            cwd=_LEAN_DIR,
            capture_output=True,
            text=True,
            timeout=timeout_seconds,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return (
            False,
            [],
            lean_version,
            f"Lean replay timed out after {timeout_seconds}s.",
            "lean_verification_failed",
        )
    except OSError as exc:
        return False, [], lean_version, f"Lean invocation failed: {exc}", "lean_verification_failed"

    combined = "\n".join(part for part in (proc.stdout, proc.stderr) if part)
    if proc.returncode != 0:
        return (
            False,
            [],
            lean_version,
            f"Lean replay failed (exit {proc.returncode}): {combined.strip()}",
            "lean_verification_failed",
        )

    checker = _load_check_axioms()
    parsed, errors = checker.verify_axioms_output(combined, set(required_theorems))
    if errors:
        cat = "disallowed_axiom" if any("axiom" in e.lower() for e in errors) else "lean_verification_failed"
        return False, [], lean_version, "; ".join(errors), cat

    axioms = sorted({ax for axs in parsed.values() for ax in axs})
    return True, axioms, lean_version, None, None


# ============================================================================
# Trusted frozen spec loader (challenges/G4-01/v1/cases.json, G4-02/v1/cases.json)
# ============================================================================


def load_g4_case_spec(
    race_id: str,
    case_id: str,
    *,
    challenges_dir: pathlib.Path | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Return ``(package_meta, case_entry)`` for a frozen G4-01 or G4-02 case."""
    if race_id not in SUPPORTED_G4_RACES:
        raise G4ReplayError(
            f"Unsupported G4 race_id {race_id!r}; expected one of {sorted(SUPPORTED_G4_RACES)}.",
            rejection_category="unsupported_race",
        )
    root = challenges_dir if challenges_dir is not None else _CHALLENGES_DIR
    cases_path = root / race_id / "v1" / "cases.json"
    if not cases_path.is_file():
        raise G4ReplayError(
            f"Missing frozen spec file {cases_path}.",
            rejection_category="unsupported_race",
        )
    pkg = json.loads(cases_path.read_text(encoding="utf-8"))
    for entry in pkg.get("cases", []):
        if entry.get("case_id") == case_id:
            return pkg, entry
    raise G4ReplayError(
        f"Unknown case_id {case_id!r} for race {race_id}.",
        rejection_category="unsupported_case",
    )


# ============================================================================
# Strict bounded JSON parsing
# ============================================================================


def _check_json_depth(text: str, max_depth: int) -> None:
    depth = 0
    in_string = False
    escaped = False
    for ch in text:
        if in_string:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            continue
        if ch == '"':
            in_string = True
        elif ch in "{[":
            depth += 1
            if depth > max_depth:
                raise G4ReplayError(
                    f"JSON nesting depth exceeds limit ({max_depth}).",
                    rejection_category="depth_exceeded",
                )
        elif ch in "}]":
            depth = max(0, depth - 1)


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        if key in obj:
            raise G4ReplayError(
                f"Duplicate JSON key rejected: {key!r}.",
                rejection_category="duplicate_key",
            )
        obj[key] = val
    return obj


def _reject_float(token: str) -> Any:
    raise G4ReplayError(
        f"Floating-point value rejected in exact G4 plan: {token!r}.",
        rejection_category="forbidden_float",
    )


def _reject_constant(token: str) -> Any:
    raise G4ReplayError(
        f"Non-standard JSON constant rejected: {token!r}.",
        rejection_category="non_finite_constant",
    )


def parse_bounded_json(raw_bytes: bytes, *, max_bytes: int = MAX_PAYLOAD_BYTES) -> dict[str, Any]:
    """Parse strictly bounded UTF-8 JSON object with zero floats/duplicates/constants."""
    if not isinstance(raw_bytes, (bytes, bytearray)):
        raise G4ReplayError("Input payload must be bytes.", rejection_category="encoding")
    if len(raw_bytes) == 0:
        raise G4ReplayError("Input payload is empty.", rejection_category="invalid_syntax")
    if len(raw_bytes) > max_bytes:
        raise G4ReplayError(
            f"Payload size {len(raw_bytes)} bytes exceeds limit ({max_bytes}).",
            rejection_category="budget_exceeded",
        )
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise G4ReplayError("UTF-8 BOM forbidden.", rejection_category="encoding")
    if b"\x00" in raw_bytes:
        raise G4ReplayError("NUL byte forbidden.", rejection_category="encoding")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise G4ReplayError(f"Invalid UTF-8 payload: {exc}.", rejection_category="encoding") from exc

    _check_json_depth(text, MAX_JSON_DEPTH)
    try:
        data = json.loads(
            text,
            object_pairs_hook=_reject_duplicate_keys,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
        )
    except G4ReplayError:
        raise
    except (json.JSONDecodeError, RecursionError) as exc:
        raise G4ReplayError(f"Malformed JSON: {exc}.", rejection_category="invalid_syntax") from exc

    if not isinstance(data, dict):
        raise G4ReplayError("Top-level JSON value must be an object.", rejection_category="invalid_syntax")
    return data


def _require_strict_int(value: Any, lo: int, hi: int, label: str) -> int:
    if type(value) is not int:
        raise G4ReplayError(
            f"{label} must be a strict integer (got {type(value).__name__}).",
            rejection_category="invalid_syntax",
        )
    if value < lo or value > hi:
        raise G4ReplayError(
            f"{label} value {value} out of bounds [{lo}, {hi}].",
            rejection_category="budget_exceeded",
        )
    return value


def _require_exact_keys(
    obj: Any,
    required: frozenset[str],
    optional: frozenset[str] = frozenset(),
    label: str = "object",
) -> dict[str, Any]:
    if not isinstance(obj, dict):
        raise G4ReplayError(f"{label} must be a JSON object.", rejection_category="invalid_syntax")
    keys = set(obj.keys())
    unknown = sorted(keys - (required | optional))
    if unknown:
        raise G4ReplayError(
            f"Unknown key(s) in {label}: {', '.join(repr(k) for k in unknown)}.",
            rejection_category="invalid_syntax",
        )
    missing = sorted(required - keys)
    if missing:
        raise G4ReplayError(
            f"Missing required key(s) in {label}: {', '.join(repr(k) for k in missing)}.",
            rejection_category="invalid_syntax",
        )
    return obj


def _parse_int_pair(val: Any, label: str) -> tuple[int, int]:
    if not isinstance(val, list) or len(val) != 2:
        raise G4ReplayError(f"{label} must be a 2-element integer list.", rejection_category="invalid_syntax")
    lo = _require_strict_int(val[0], -4096, 4096, f"{label}[0]")
    hi = _require_strict_int(val[1], -4096, 4096, f"{label}[1]")
    if lo > hi:
        raise G4ReplayError(f"{label} has lo > hi ({lo} > {hi}).", rejection_category="invalid_syntax")
    if hi - lo + 1 > MAX_DOMAIN_SIZE:
        raise G4ReplayError(
            f"{label} size {hi - lo + 1} exceeds MAX_DOMAIN_SIZE={MAX_DOMAIN_SIZE}.",
            rejection_category="budget_exceeded",
        )
    return (lo, hi)


def _parse_q(val: Any, label: str) -> Fraction:
    try:
        return ue.parse_exact_fraction(val, label=label)
    except ue.EstimatorError as exc:
        msg = str(exc)
        if "float" in msg.lower():
            cat = "forbidden_float"
        elif "non-exact" in msg.lower():
            cat = "non_finite_constant"
        else:
            cat = "invalid_syntax"
        raise G4ReplayError(msg, rejection_category=cat) from exc


# ============================================================================
# Canonical .sbean v2 header & body parsing (G4-01 / G4-02 alg blocks)
# ============================================================================


def parse_sbean_v2_header(raw_bytes: bytes) -> tuple[dict[str, Any], list[str], str]:
    """Validate and parse a canonical ``#@sbean version=2`` header block.

    Returns ``(header_dict, body_lines, canonical_sbean_sha256)``.
    """
    if not isinstance(raw_bytes, (bytes, bytearray)):
        raise G4ReplayError("Input payload must be bytes.", rejection_category="encoding")
    if len(raw_bytes) == 0:
        raise G4ReplayError("Empty .sbean input.", rejection_category="invalid_syntax")
    if len(raw_bytes) > MAX_PAYLOAD_BYTES:
        raise G4ReplayError(
            f".sbean size {len(raw_bytes)} exceeds limit ({MAX_PAYLOAD_BYTES}).",
            rejection_category="budget_exceeded",
        )
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise G4ReplayError("UTF-8 BOM forbidden in .sbean.", rejection_category="encoding")
    if b"\x00" in raw_bytes:
        raise G4ReplayError("NUL byte forbidden in .sbean.", rejection_category="encoding")
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise G4ReplayError(f"Invalid UTF-8 in .sbean: {exc}.", rejection_category="encoding") from exc

    stripped = text.lstrip()
    if stripped.startswith("{") or stripped.startswith("["):
        raise G4ReplayError(
            "Raw JSON is forbidden in .sbean; missing '#@sbean' header.",
            rejection_category="invalid_syntax",
        )
    if not text.startswith("#@sbean"):
        raise G4ReplayError(
            "Missing mandatory '#@sbean version=2' header on line 1.",
            rejection_category="invalid_syntax",
        )

    lines = text.splitlines()
    if len(lines) > MAX_SBEAN_LINES:
        raise G4ReplayError(
            f".sbean line count {len(lines)} exceeds limit ({MAX_SBEAN_LINES}).",
            rejection_category="budget_exceeded",
        )

    header: dict[str, str] = {}
    body_start = len(lines)
    for idx, raw_line in enumerate(lines):
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("#@"):
            parts = line[2:].split(None, 1)
            if len(parts) != 2:
                raise G4ReplayError(
                    f"Malformed header directive on line {idx + 1}: {raw_line!r}.",
                    rejection_category="invalid_syntax",
                )
            key, val = parts[0].strip(), parts[1].strip()
            if key not in (_HEADER_KEYS_REQUIRED | _HEADER_KEYS_OPTIONAL):
                raise G4ReplayError(
                    f"Unknown #@ header directive {key!r}.",
                    rejection_category="invalid_syntax",
                )
            if key in header:
                raise G4ReplayError(
                    f"Duplicate #@ header directive {key!r}.",
                    rejection_category="duplicate_key",
                )
            header[key] = val
        else:
            body_start = idx
            break

    missing = sorted(_HEADER_KEYS_REQUIRED - set(header.keys()))
    if missing:
        raise G4ReplayError(
            f"Missing required .sbean v2 header directive(s): {', '.join(missing)}.",
            rejection_category="invalid_syntax",
        )
    if header["sbean"] != "version=2":
        raise G4ReplayError(
            f"Unsupported .sbean header {header['sbean']!r}; expected 'version=2'.",
            rejection_category="invalid_syntax",
        )
    if header["kind"] != "alg":
        raise G4ReplayError(
            f"Unsupported #@kind {header['kind']!r} for G4 replay; expected 'alg'.",
            rejection_category="invalid_syntax",
        )
    if header["race"] not in SUPPORTED_G4_RACES:
        raise G4ReplayError(
            f"Unsupported #@race {header['race']!r}; expected one of {sorted(SUPPORTED_G4_RACES)}.",
            rejection_category="unsupported_race",
        )
    if header["spec_version"] != "1":
        raise G4ReplayError(
            f"Unsupported #@spec_version {header['spec_version']!r}; expected '1'.",
            rejection_category="invalid_syntax",
        )
    parent = header.get("parent")
    if parent is not None and not _PARENT_ID_RE.match(parent):
        raise G4ReplayError(
            f"Invalid #@parent identifier {parent!r}.",
            rejection_category="invalid_syntax",
        )

    body_lines = [ln.strip() for ln in lines[body_start:] if ln.strip() and not ln.strip().startswith("//")]
    parsed_hdr = {
        "version": 2,
        "kind": "alg",
        "race": header["race"],
        "spec_version": 1,
        "case": header["case"],
        "parent": parent,
    }
    canon_lines = [
        "#@sbean version=2",
        "#@kind alg",
        f"#@race {parsed_hdr['race']}",
        "#@spec_version 1",
        f"#@case {parsed_hdr['case']}",
    ]
    if parent is not None:
        canon_lines.append(f"#@parent {parent}")
    canon_lines.extend(body_lines)
    canon_sha = _sha256_hex("\n".join(canon_lines))
    return parsed_hdr, body_lines, canon_sha


def _parse_int_list_token(text: str, label: str) -> list[int]:
    if not _INT_LIST_RE.match(text):
        raise G4ReplayError(f"Invalid integer list syntax for {label}: {text!r}.", rejection_category="invalid_syntax")
    inner = text.strip()[1:-1].strip()
    if not inner:
        return []
    return [int(tok.strip()) for tok in inner.split(",")]


def _parse_g4_01_sbean_body(body_lines: list[str]) -> dict[str, Any]:
    body = "\n".join(body_lines)
    m = re.match(
        r"^alg\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{\s*"
        r"exact_lowprec\s+main\s*\(([^)]*)\)\s*\{(.*)\}\s*\}\s*$",
        body,
        re.DOTALL,
    )
    if not m:
        raise G4ReplayError(
            "Malformed G4-01 exact_lowprec alg block in .sbean.",
            rejection_category="invalid_syntax",
        )
    params_raw, stmts_raw = m.group(2), m.group(3)
    params: dict[str, str] = {}
    for item in params_raw.split(","):
        if not item.strip():
            continue
        kv = item.split(":", 1)
        if len(kv) != 2:
            raise G4ReplayError(f"Malformed exact_lowprec parameter: {item!r}.", rejection_category="invalid_syntax")
        k, v = kv[0].strip(), kv[1].strip()
        if k in params:
            raise G4ReplayError(f"Duplicate exact_lowprec parameter {k!r}.", rejection_category="duplicate_key")
        params[k] = v

    if params.get("format") != "fp4_e2m1_scaled2":
        raise G4ReplayError(
            f"Unsupported format {params.get('format')!r}; expected 'fp4_e2m1_scaled2'.",
            rejection_category="non_fp4_value",
        )
    try:
        recon_den = int(params["recon_den"])
        acc_bits = int(params["acc_bits"])
    except (KeyError, ValueError) as exc:
        raise G4ReplayError(
            "exact_lowprec requires integer recon_den and acc_bits parameters.",
            rejection_category="invalid_syntax",
        ) from exc

    plan: dict[str, Any] = {
        "recon_den": recon_den,
        "acc_bits": acc_bits,
    }
    for raw_stmt in stmts_raw.split(";"):
        stmt = raw_stmt.strip()
        if not stmt:
            continue
        if stmt.startswith("dom_a "):
            plan["dom_a"] = _parse_int_list_token(stmt[6:].strip(), "dom_a")
        elif stmt.startswith("dom_b "):
            plan["dom_b"] = _parse_int_list_token(stmt[6:].strip(), "dom_b")
        elif stmt.startswith("products "):
            try:
                plan["products"] = int(stmt[9:].strip())
            except ValueError as exc:
                raise G4ReplayError("Invalid products integer.", rejection_category="invalid_syntax") from exc
        elif stmt.startswith("scales "):
            plan["scales"] = _parse_int_list_token(stmt[7:].strip(), "scales")
        elif stmt.startswith("scheme "):
            sm = re.match(r'^"([A-Za-z0-9_.-]+)"$', stmt[7:].strip())
            if not sm:
                raise G4ReplayError(f"Invalid scheme literal: {stmt!r}.", rejection_category="invalid_syntax")
            plan["scheme"] = sm.group(1)
        elif stmt.startswith("slice_invalid_value "):
            try:
                bad_val = int(stmt[len("slice_invalid_value "):].strip())
            except ValueError as exc:
                raise G4ReplayError("Invalid slice_invalid_value integer.", rejection_category="invalid_syntax") from exc
            if bad_val not in elp.FP4_SCALED2_SET:
                raise G4ReplayError(
                    f"Slice value {bad_val} is not in FP4 E2M1 scaled-by-2 set {list(elp.FP4_SCALED2)}.",
                    rejection_category="non_fp4_value",
                )
        else:
            raise G4ReplayError(
                f"Unknown exact_lowprec statement: {stmt!r}.",
                rejection_category="invalid_syntax",
            )
    return plan


def _parse_g4_02_sbean_body(body_lines: list[str]) -> dict[str, Any]:
    body = "\n".join(body_lines)
    m = re.match(
        r"^alg\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{\s*"
        r"unbiased_estimator\s+main\s*\(([^)]*)\)\s*\{(.*)\}\s*\}\s*$",
        body,
        re.DOTALL,
    )
    if not m:
        raise G4ReplayError(
            "Malformed G4-02 unbiased_estimator alg block in .sbean.",
            rejection_category="invalid_syntax",
        )
    params_raw, stmts_raw = m.group(2), m.group(3)
    params: dict[str, str] = {}
    for item in params_raw.split(","):
        if not item.strip():
            continue
        kv = item.split(":", 1)
        if len(kv) != 2:
            raise G4ReplayError(f"Malformed parameter: {item!r}.", rejection_category="invalid_syntax")
        k, v = kv[0].strip(), kv[1].strip()
        if k in params:
            raise G4ReplayError(f"Duplicate parameter {k!r}.", rejection_category="duplicate_key")
        params[k] = v

    if params.get("mode") != "exact_rational":
        raise G4ReplayError(
            f"Unsupported mode {params.get('mode')!r}; expected 'exact_rational'.",
            rejection_category="invalid_syntax",
        )

    plan: dict[str, Any] = {}
    outcomes: list[dict[str, Any]] = []
    sel_cost = "0"
    read_cost = "0"
    for raw_stmt in stmts_raw.split(";"):
        stmt = raw_stmt.strip()
        if not stmt:
            continue
        if stmt.startswith("strategy "):
            st = stmt[9:].strip()
            if not _IDENT_RE.match(st):
                raise G4ReplayError(f"Invalid strategy token: {st!r}.", rejection_category="invalid_syntax")
            plan["strategy_tag"] = st
        elif stmt.startswith("strata "):
            try:
                strata = json.loads(stmt[7:].strip())
            except json.JSONDecodeError as exc:
                raise G4ReplayError(f"Invalid strata literal: {exc}.", rejection_category="invalid_syntax") from exc
            plan["strata"] = strata
        elif stmt.startswith("per_stratum_k "):
            plan["per_stratum_k"] = _parse_int_list_token(stmt[14:].strip(), "per_stratum_k")
        elif stmt.startswith("prob_overhead "):
            plan["prob_overhead"] = stmt[14:].strip()
        elif stmt.startswith("sel_cost "):
            sel_cost = stmt[9:].strip()
        elif stmt.startswith("read_cost "):
            read_cost = stmt[10:].strip()
        elif stmt.startswith("outcome "):
            om = re.match(
                r'^outcome\s+p="([^"]+)"\s+mask=\[([^\]]*)\]\s+weights=\[([^\]]*)\]$',
                stmt,
            )
            if not om:
                raise G4ReplayError(f"Malformed outcome line: {stmt!r}.", rejection_category="invalid_syntax")
            prob_s = om.group(1).strip()
            mask_tokens = [tok.strip() for tok in om.group(2).split(",") if tok.strip()]
            mask: list[bool] = []
            for tok in mask_tokens:
                if tok == "true":
                    mask.append(True)
                elif tok == "false":
                    mask.append(False)
                else:
                    raise G4ReplayError(f"Invalid bool mask entry {tok!r}.", rejection_category="invalid_syntax")
            weight_tokens = [tok.strip() for tok in om.group(3).split(",") if tok.strip()]
            weights: list[str] = []
            for tok in weight_tokens:
                wm = re.match(r'^"([^"]+)"$', tok)
                if not wm:
                    raise G4ReplayError(f"Weights must be quoted exact rationals: {tok!r}.", rejection_category="invalid_syntax")
                weights.append(wm.group(1).strip())
            outcomes.append({
                "prob": prob_s,
                "active_mask": mask,
                "weights": weights,
                "sel_cost": sel_cost,
                "read_cost": read_cost,
            })
        else:
            raise G4ReplayError(f"Unknown unbiased_estimator statement: {stmt!r}.", rejection_category="invalid_syntax")

    plan["outcomes"] = outcomes
    return plan


# ============================================================================
# Lean 4.14.0 data-only snippet builders (zero participant string interpolation)
# ============================================================================


def _lean_int_lit(n: int) -> str:
    return f"({n})" if n < 0 else str(n)


def _lean_int_array(vals: Sequence[int]) -> str:
    return "#[" + ", ".join(_lean_int_lit(v) for v in vals) + "]"


def _build_g4_01_lean_snippet(
    decomp: elp.LowPrecDecomp,
    scheme: str | None = None,
) -> tuple[str, list[str], str]:
    if scheme in _G4_01_LEAN_THEOREM_OVERRIDES:
        thm = _G4_01_LEAN_THEOREM_OVERRIDES[scheme]
        snippet = "\n".join([
            "import RaceToZero.Families.ExactLowPrecArith",
            f"#print axioms {thm}",
            "#print axioms RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound",
            "",
        ])
        return snippet, [thm, "RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound"], thm

    def _mk_match_fn(name: str, table: Mapping[int, tuple[int, ...]]) -> list[str]:
        lines = [f"private def {name} (x : Int) : Array Int :="]
        items = sorted(table.items())
        for k, vals in items:
            lines.append(f"  if x == {_lean_int_lit(k)} then {_lean_int_array(vals)} else")
        lines.append("  #[]")
        return lines

    lines = ["import RaceToZero.Families.ExactLowPrecArith"]
    lines.extend(_mk_match_fn("replayEncA", decomp.enc_a))
    lines.extend(_mk_match_fn("replayEncB", decomp.enc_b))
    lines.extend([
        "private def replayDecomp : RaceToZero.Families.ExactLowPrecArith.LowPrecDecomp :=",
        f"  {{ domA := ({_lean_int_lit(decomp.dom_a[0])}, {_lean_int_lit(decomp.dom_a[1])}),",
        f"    domB := ({_lean_int_lit(decomp.dom_b[0])}, {_lean_int_lit(decomp.dom_b[1])}),",
        f"    numProducts := {decomp.num_products},",
        "    encA := replayEncA,",
        "    encB := replayEncB,",
        f"    scales := {_lean_int_array(decomp.scales)},",
        f"    reconDen := {decomp.recon_den},",
        f"    accBits := {decomp.acc_bits} }}",
        "theorem replay_check : RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec replayDecomp = true := by decide",
        "#print axioms replay_check",
        "#print axioms RaceToZero.Families.ExactLowPrecArith.checkExactLowPrec_sound",
        "",
    ])
    master = _THEOREM_BY_RACE["G4-01"]
    return "\n".join(lines), ["replay_check", master], master


def _build_g4_02_lean_snippet(
    spec: ue.EstimatorSpec,
    outcomes: Sequence[ue.SampleOutcome],
    control: Sequence[Fraction] | None,
) -> tuple[str, list[str], str]:
    body = ue.render_lean_estimator_defs("replay", spec, outcomes, control=control)
    master = _THEOREM_BY_RACE["G4-02"]
    snippet = "\n".join([
        "import RaceToZero.Families.UnbiasedEstimator",
        "open RaceToZero.Families.UnbiasedEstimator",
        body,
        "theorem replay_check : checkUnbiasedEstimator replaySpec replayControl replayOutcomes = true := by decide",
        "#print axioms replay_check",
        f"#print axioms {master}",
        "",
    ])
    return snippet, ["replay_check", master], master


# ============================================================================
# Core verifiers for G4-01 (ExactLowPrecArith) & G4-02 (UnbiasedEstimator)
# ============================================================================


def _classify_g4_01_errors(errors: Sequence[str]) -> str:
    joined = " ".join(errors).lower()
    if "partial-domain" in joined or "does not cover required domain" in joined:
        return "partial_domain"
    if "not in fp4_scaled2" in joined:
        return "non_fp4_value"
    if "accumulator overflow" in joined:
        return "accumulator_overflow"
    if "reconstruction mismatch" in joined:
        return "reconstruction_mismatch"
    return "mathematically_incorrect"


def _parse_enc_table(raw_tbl: Any, label: str) -> dict[int, tuple[int, ...]]:
    if not isinstance(raw_tbl, dict):
        raise G4ReplayError(f"{label} must be an object mapping integer strings to slice lists.", rejection_category="invalid_syntax")
    if len(raw_tbl) > MAX_DOMAIN_SIZE:
        raise G4ReplayError(f"{label} size {len(raw_tbl)} exceeds MAX_DOMAIN_SIZE={MAX_DOMAIN_SIZE}.", rejection_category="budget_exceeded")
    out: dict[int, tuple[int, ...]] = {}
    for k_str, v_list in raw_tbl.items():
        if not isinstance(k_str, str) or not re.match(r"^-?\d+$", k_str):
            raise G4ReplayError(f"{label} key {k_str!r} must be a decimal integer string.", rejection_category="invalid_syntax")
        k = int(k_str)
        if not isinstance(v_list, list) or len(v_list) > MAX_PRODUCTS:
            raise G4ReplayError(f"{label}[{k_str}] must be a list of at most {MAX_PRODUCTS} integers.", rejection_category="invalid_syntax")
        out[k] = tuple(_require_strict_int(x, -1024, 1024, f"{label}[{k_str}][{i}]") for i, x in enumerate(v_list))
    return out


def _verify_g4_01_plan(
    case_id: str,
    plan: dict[str, Any],
    *,
    source_kind: str,
    parser_mode: str,
    canonical_sbean_sha256: str | None = None,
    verify_lean: bool = False,
    lean_timeout_seconds: int = LEAN_TIMEOUT_SECONDS,
    challenges_dir: pathlib.Path | None = None,
) -> dict[str, Any]:
    plan_sha = _sha256_hex(_canonical_json({"race_id": "G4-01", "case_id": case_id, "plan": plan}))
    master_thm = _THEOREM_BY_RACE["G4-01"]
    _, case_entry = load_g4_case_spec("G4-01", case_id, challenges_dir=challenges_dir)
    spec_data = case_entry["spec_data"]
    req_dom_a = (int(spec_data["dom_a"][0]), int(spec_data["dom_a"][1]))
    req_dom_b = (int(spec_data["dom_b"][0]), int(spec_data["dom_b"][1]))
    req_recon_den = int(spec_data["recon_den"])

    # Determine whether this is an explicit witness or a reviewed scheme reference.
    scheme: str | None = plan.get("scheme")
    if "enc_a" in plan or "enc_b" in plan:
        _require_exact_keys(
            plan,
            frozenset({"dom_a", "dom_b", "scales", "recon_den", "acc_bits", "enc_a", "enc_b"}),
            frozenset({"encode_ops_a", "encode_ops_b", "name", "gemm_check"}),
            label="G4-01 plan",
        )
        dom_a = _parse_int_pair(plan["dom_a"], "plan.dom_a")
        dom_b = _parse_int_pair(plan["dom_b"], "plan.dom_b")
        if not isinstance(plan["scales"], list) or not (1 <= len(plan["scales"]) <= MAX_PRODUCTS):
            raise G4ReplayError("plan.scales must be a non-empty bounded integer list.", rejection_category="invalid_syntax")
        scales = tuple(_require_strict_int(s, -1_000_000, 1_000_000, f"plan.scales[{i}]") for i, s in enumerate(plan["scales"]))
        recon_den = _require_strict_int(plan["recon_den"], 1, 1024, "plan.recon_den")
        acc_bits = _require_strict_int(plan["acc_bits"], 1, 64, "plan.acc_bits")
        enc_a = _parse_enc_table(plan["enc_a"], "plan.enc_a")
        enc_b = _parse_enc_table(plan["enc_b"], "plan.enc_b")
        encode_ops_a = _require_strict_int(plan.get("encode_ops_a", 0), 0, 1000, "plan.encode_ops_a")
        encode_ops_b = _require_strict_int(plan.get("encode_ops_b", 0), 0, 1000, "plan.encode_ops_b")
        decomp = elp.LowPrecDecomp(
            name=f"{case_id}_explicit",
            dom_a=dom_a,
            dom_b=dom_b,
            num_products=len(scales),
            enc_a=enc_a,
            enc_b=enc_b,
            scales=scales,
            recon_den=recon_den,
            acc_bits=acc_bits,
            encode_ops_a=encode_ops_a,
            encode_ops_b=encode_ops_b,
        )
    else:
        if type(scheme) is not str or scheme not in _G4_01_REVIEWED_SCHEMES:
            raise G4ReplayError(
                f"Unknown G4-01 scheme {scheme!r}; submit an explicit enc_a/enc_b witness or a reviewed scheme.",
                rejection_category="invalid_syntax",
            )
        scheme_case_id, builder = _G4_01_REVIEWED_SCHEMES[scheme]
        if scheme_case_id != case_id:
            raise G4ReplayError(
                f"Scheme {scheme!r} belongs to {scheme_case_id}, not {case_id}.",
                rejection_category="invalid_syntax",
            )
        ref = builder()
        # Apply submitted declarations so tampered headers/domains/scales/acc_bits are caught!
        dom_a = _parse_int_pair(plan["dom_a"], "plan.dom_a") if "dom_a" in plan else ref.dom_a
        dom_b = _parse_int_pair(plan["dom_b"], "plan.dom_b") if "dom_b" in plan else ref.dom_b
        recon_den = _require_strict_int(plan.get("recon_den", ref.recon_den), 1, 1024, "plan.recon_den")
        acc_bits = _require_strict_int(plan.get("acc_bits", ref.acc_bits), 1, 64, "plan.acc_bits")
        if "scales" in plan:
            if not isinstance(plan["scales"], list) or not (1 <= len(plan["scales"]) <= MAX_PRODUCTS):
                raise G4ReplayError("plan.scales must be a non-empty bounded integer list.", rejection_category="invalid_syntax")
            scales = tuple(_require_strict_int(s, -1_000_000, 1_000_000, f"plan.scales[{i}]") for i, s in enumerate(plan["scales"]))
        else:
            scales = ref.scales
        num_products = _require_strict_int(plan.get("products", ref.num_products), 1, MAX_PRODUCTS, "plan.products")
        if num_products != len(scales):
            raise G4ReplayError(
                f"Declared products={num_products} does not match len(scales)={len(scales)}.",
                rejection_category="invalid_syntax",
            )
        decomp = elp.LowPrecDecomp(
            name=ref.name,
            dom_a=dom_a,
            dom_b=dom_b,
            num_products=num_products,
            enc_a=ref.enc_a,
            enc_b=ref.enc_b,
            scales=scales,
            recon_den=recon_den,
            acc_bits=acc_bits,
            encode_ops_a=ref.encode_ops_a,
            encode_ops_b=ref.encode_ops_b,
            notes=ref.notes,
        )

    if decomp.recon_den != req_recon_den:
        return _make_receipt(
            race_id="G4-01",
            case_id=case_id,
            spec_version=1,
            accepted=False,
            cost=None,
            secondary_metrics={"declared_recon_den": decomp.recon_den, "required_recon_den": req_recon_den},
            rejection_category="reconstruction_mismatch",
            error=f"recon_den={decomp.recon_den} does not match frozen spec recon_den={req_recon_den}.",
            lean_verified=False,
            theorem=master_thm,
            axioms=[],
            canonical_plan_sha256=plan_sha,
            source_kind=source_kind,
            parser_mode=parser_mode,
            canonical_sbean_sha256=canonical_sbean_sha256,
        )

    res = elp.verify_lowprec_decomp(
        decomp,
        required_dom_a=req_dom_a,
        required_dom_b=req_dom_b,
    )
    secondary: dict[str, Any] = {
        "scheme_or_name": decomp.name,
        "fp4_product_count": res.fp4_product_count,
        "total_charged_ops": res.total_charged_ops,
        "pairs_checked": res.pairs_checked,
        "max_abs_partial_acc": res.max_abs_partial_acc,
        "min_signed_acc_bits_needed": res.min_signed_acc_bits_needed,
        "acc_bits": res.acc_bits,
        "recon_den": decomp.recon_den,
        "scales": list(decomp.scales),
        "cost_breakdown": res.cost_breakdown,
        "asymmetric_endpoints_verified": res.asymmetric_endpoints_verified,
    }

    if not res.valid:
        return _make_receipt(
            race_id="G4-01",
            case_id=case_id,
            spec_version=1,
            accepted=False,
            cost=None,
            secondary_metrics=secondary,
            rejection_category=_classify_g4_01_errors(res.errors),
            error="; ".join(res.errors[:4]),
            lean_verified=False,
            theorem=master_thm,
            axioms=[],
            canonical_plan_sha256=plan_sha,
            source_kind=source_kind,
            parser_mode=parser_mode,
            canonical_sbean_sha256=canonical_sbean_sha256,
        )

    # Optional concrete GEMM lift cross-check
    if "gemm_check" in plan:
        gc = _require_exact_keys(plan["gemm_check"], frozenset({"mat_a", "mat_b"}), label="plan.gemm_check")
        try:
            lift = elp.verify_gemm_lift(decomp, gc["mat_a"], gc["mat_b"])
        except (ValueError, TypeError) as exc:
            return _make_receipt(
                race_id="G4-01",
                case_id=case_id,
                spec_version=1,
                accepted=False,
                cost=None,
                secondary_metrics=secondary,
                rejection_category="reconstruction_mismatch",
                error=f"GEMM lift check failed: {exc}",
                lean_verified=False,
                theorem=master_thm,
                axioms=[],
                canonical_plan_sha256=plan_sha,
                source_kind=source_kind,
                parser_mode=parser_mode,
                canonical_sbean_sha256=canonical_sbean_sha256,
            )
        secondary["gemm_lift_verified"] = bool(lift["exact_match"])
        secondary["gemm_lift_shape"] = lift["shape"]
        if not lift["exact_match"]:
            return _make_receipt(
                race_id="G4-01",
                case_id=case_id,
                spec_version=1,
                accepted=False,
                cost=None,
                secondary_metrics=secondary,
                rejection_category="reconstruction_mismatch",
                error="Lifted GEMM result does not match direct scaled GEMM.",
                lean_verified=False,
                theorem=master_thm,
                axioms=[],
                canonical_plan_sha256=plan_sha,
                source_kind=source_kind,
                parser_mode=parser_mode,
                canonical_sbean_sha256=canonical_sbean_sha256,
            )

    lean_verified = False
    axioms: list[str] = []
    lean_version = "not_requested"
    thm_out = _G4_01_LEAN_THEOREM_OVERRIDES.get(scheme or "", master_thm)
    if verify_lean:
        snippet, req_thms, thm_out = _build_g4_01_lean_snippet(decomp, scheme=scheme)
        ok_lean, axioms, lean_version, lean_err, lean_cat = _run_lean_snippet(
            snippet, req_thms, timeout_seconds=lean_timeout_seconds
        )
        if not ok_lean:
            return _make_receipt(
                race_id="G4-01",
                case_id=case_id,
                spec_version=1,
                accepted=False,
                cost=None,
                secondary_metrics=secondary,
                rejection_category=lean_cat or "lean_verification_failed",
                error=lean_err,
                lean_verified=False,
                theorem=thm_out,
                axioms=[],
                canonical_plan_sha256=plan_sha,
                source_kind=source_kind,
                parser_mode=parser_mode,
                lean_version=lean_version,
                canonical_sbean_sha256=canonical_sbean_sha256,
            )
        lean_verified = True

    return _make_receipt(
        race_id="G4-01",
        case_id=case_id,
        spec_version=1,
        accepted=True,
        cost=res.fp4_product_count,
        secondary_metrics=secondary,
        rejection_category=None,
        error=None,
        lean_verified=lean_verified,
        theorem=thm_out,
        axioms=axioms,
        canonical_plan_sha256=plan_sha,
        source_kind=source_kind,
        parser_mode=parser_mode,
        lean_version=lean_version,
        canonical_sbean_sha256=canonical_sbean_sha256,
    )


def _verify_g4_02_plan(
    case_id: str,
    plan: dict[str, Any],
    *,
    source_kind: str,
    parser_mode: str,
    canonical_sbean_sha256: str | None = None,
    verify_lean: bool = False,
    lean_timeout_seconds: int = LEAN_TIMEOUT_SECONDS,
    challenges_dir: pathlib.Path | None = None,
) -> dict[str, Any]:
    plan_sha = _sha256_hex(_canonical_json({"race_id": "G4-02", "case_id": case_id, "plan": plan}))
    master_thm = _THEOREM_BY_RACE["G4-02"]
    _, case_entry = load_g4_case_spec("G4-02", case_id, challenges_dir=challenges_dir)
    sd = case_entry["spec_data"]
    mode = sd["mode"]
    target_grad = tuple(_parse_q(x, f"spec.target_grad[{i}]") for i, x in enumerate(sd["target_grad"]))
    num_coords = len(target_grad)
    eps_sq = _parse_q(sd["eps_sq"], "spec.eps_sq")
    min_sel_cost = _parse_q(sd["min_sel_cost"], "spec.min_sel_cost")
    min_read_per_active = _parse_q(sd["min_read_per_active"], "spec.min_read_per_active")
    min_control_per_coord = _parse_q(sd.get("min_control_per_coord", "0"), "spec.min_control_per_coord")
    spec_prob_overhead = _parse_q(sd["prob_overhead"], "spec.prob_overhead")
    baseline_cost = _parse_q(case_entry["baseline_cost"], "spec.baseline_cost")
    default_control: tuple[Fraction, ...] | None = None
    if "control_anchor" in sd:
        default_control = tuple(_parse_q(x, f"spec.control_anchor[{i}]") for i, x in enumerate(sd["control_anchor"]))

    # Allow explicit control override only if caller supplies one; overhead charge still applies!
    control: tuple[Fraction, ...] | None = default_control
    if "control" in plan and plan["control"] is not None:
        if not isinstance(plan["control"], list) or len(plan["control"]) != num_coords:
            raise G4ReplayError(
                f"plan.control must be a list of length {num_coords}.",
                rejection_category="invalid_syntax",
            )
        control = tuple(_parse_q(x, f"plan.control[{i}]") for i, x in enumerate(plan["control"]))

    prob_overhead = _parse_q(plan.get("prob_overhead", _frac_str(spec_prob_overhead)), "plan.prob_overhead")
    enforce_ht = bool(plan.get("enforce_horvitz_thompson", False))
    if "enforce_horvitz_thompson" in plan and type(plan["enforce_horvitz_thompson"]) is not bool:
        raise G4ReplayError("enforce_horvitz_thompson must be a strict bool.", rejection_category="invalid_syntax")

    # Build outcomes from explicit outcome list or reviewed strategy constructor.
    if "outcomes" in plan and plan.get("outcomes"):
        raw_outs = plan["outcomes"]
        if not isinstance(raw_outs, list) or len(raw_outs) > MAX_OUTCOMES:
            raise G4ReplayError(
                f"plan.outcomes must be a list of at most {MAX_OUTCOMES} entries.",
                rejection_category="budget_exceeded",
            )
        outcomes_list: list[ue.SampleOutcome] = []
        for idx, ro in enumerate(raw_outs):
            o = _require_exact_keys(
                ro,
                frozenset({"prob", "active_mask", "weights", "sel_cost", "read_cost"}),
                frozenset({"label"}),
                label=f"plan.outcomes[{idx}]",
            )
            prob = _parse_q(o["prob"], f"plan.outcomes[{idx}].prob")
            mask = o["active_mask"]
            if not isinstance(mask, list) or not all(type(b) is bool for b in mask):
                raise G4ReplayError(
                    f"plan.outcomes[{idx}].active_mask must be a list of strict booleans.",
                    rejection_category="invalid_syntax",
                )
            if len(mask) != num_coords:
                raise G4ReplayError(
                    f"plan.outcomes[{idx}].active_mask length {len(mask)} != {num_coords}.",
                    rejection_category="invalid_syntax",
                )
            wts = o["weights"]
            if not isinstance(wts, list) or len(wts) != num_coords:
                raise G4ReplayError(
                    f"plan.outcomes[{idx}].weights must be a list of length {num_coords}.",
                    rejection_category="invalid_syntax",
                )
            weights = tuple(_parse_q(w, f"plan.outcomes[{idx}].weights[{i}]") for i, w in enumerate(wts))
            sc = _parse_q(o["sel_cost"], f"plan.outcomes[{idx}].sel_cost")
            rc = _parse_q(o["read_cost"], f"plan.outcomes[{idx}].read_cost")
            outcomes_list.append(ue.SampleOutcome(
                prob=prob,
                active_mask=tuple(mask),
                weights=weights,
                sel_cost=sc,
                read_cost=rc,
                label=str(o.get("label", ""))[:64],
            ))
        outcomes = tuple(outcomes_list)
        # Note: reject full_deterministic strategy claiming lower overhead? No, baseline has
        # prob_overhead=0, sel_cost=0, read_cost=40 which is a valid full deterministic evaluation!
        strategy_tag = plan.get("strategy_tag", "explicit_outcomes")
        is_full_deterministic = (
            strategy_tag == "full_deterministic"
            and len(outcomes) == 1
            and all(outcomes[0].active_mask)
            and outcomes[0].prob == Fraction(1)
            and outcomes[0].read_cost >= baseline_cost
        )
        eff_min_sel = Fraction(0) if is_full_deterministic else min_sel_cost
        eff_prob_overhead = prob_overhead
    elif plan.get("strategy") == "stratified_wor":
        if mode != "stratified_wor_scalar_sum":
            raise G4ReplayError(
                f"stratified_wor strategy requires case mode stratified_wor_scalar_sum (got {mode}).",
                rejection_category="invalid_syntax",
            )
        values = tuple(_parse_q(x, f"spec.values[{i}]") for i, x in enumerate(sd["values"]))
        read_per_unit = _parse_q(sd["read_cost_per_unit"], "spec.read_cost_per_unit")
        sel_c = _parse_q(plan.get("sel_cost", _frac_str(min_sel_cost)), "plan.sel_cost")
        try:
            _, outcomes = ue.build_stratified_wor_scalar_sum_outcomes(
                values,
                plan["strata"],
                plan["per_stratum_k"],
                sel_cost=sel_c,
                read_cost_per_unit=read_per_unit,
            )
        except (KeyError, TypeError, ue.EstimatorError) as exc:
            raise G4ReplayError(str(exc), rejection_category="invalid_syntax") from exc
        control = None
        eff_min_sel = min_sel_cost
        eff_prob_overhead = prob_overhead
    elif plan.get("strategy") == "uniform_wor":
        if mode != "stratified_wor_scalar_sum":
            raise G4ReplayError(
                f"uniform_wor strategy requires case mode stratified_wor_scalar_sum (got {mode}).",
                rejection_category="invalid_syntax",
            )
        values = tuple(_parse_q(x, f"spec.values[{i}]") for i, x in enumerate(sd["values"]))
        read_per_unit = _parse_q(sd["read_cost_per_unit"], "spec.read_cost_per_unit")
        sel_c = _parse_q(plan.get("sel_cost", _frac_str(min_sel_cost)), "plan.sel_cost")
        k = _require_strict_int(plan.get("k"), 1, len(values), "plan.k")
        try:
            _, outcomes = ue.build_uniform_wor_scalar_sum_outcomes(
                values,
                k,
                sel_cost=sel_c,
                read_cost_per_unit=read_per_unit,
            )
        except ue.EstimatorError as exc:
            raise G4ReplayError(str(exc), rejection_category="invalid_syntax") from exc
        control = None
        eff_min_sel = min_sel_cost
        eff_prob_overhead = prob_overhead
    elif plan.get("strategy") == "control_variate":
        ctrl_vec = control if control is not None else tuple(Fraction(0) for _ in range(num_coords))
        raw_asp = plan.get("active_subset_probs")
        if not isinstance(raw_asp, list) or not raw_asp or len(raw_asp) > MAX_OUTCOMES:
            raise G4ReplayError("plan.active_subset_probs must be a non-empty bounded list.", rejection_category="invalid_syntax")
        asp: list[tuple[tuple[int, ...], Fraction]] = []
        for idx, item in enumerate(raw_asp):
            entry = _require_exact_keys(item, frozenset({"active", "prob"}), label=f"plan.active_subset_probs[{idx}]")
            if not isinstance(entry["active"], list):
                raise G4ReplayError("active must be a list of coordinate indices.", rejection_category="invalid_syntax")
            idxs = tuple(_require_strict_int(x, 0, num_coords - 1, f"active[{i}]") for i, x in enumerate(entry["active"]))
            asp.append((idxs, _parse_q(entry["prob"], f"active_subset_probs[{idx}].prob")))
        sel_c = _parse_q(plan.get("sel_cost", _frac_str(min_sel_cost)), "plan.sel_cost")
        read_per_active = _parse_q(plan.get("read_cost_per_active", _frac_str(min_read_per_active)), "plan.read_cost_per_active")
        try:
            outcomes = ue.build_control_variate_outcomes(
                target_grad,
                ctrl_vec,
                asp,
                sel_cost_per_outcome=sel_c,
                read_cost_per_active=read_per_active,
            )
        except ue.EstimatorError as exc:
            raise G4ReplayError(str(exc), rejection_category="invalid_syntax") from exc
        control = ctrl_vec
        eff_min_sel = min_sel_cost
        eff_prob_overhead = prob_overhead
    else:
        raise G4ReplayError(
            "G4-02 plan must supply non-empty 'outcomes' or a supported 'strategy' "
            "('stratified_wor', 'uniform_wor', 'control_variate').",
            rejection_category="invalid_syntax",
        )

    # Anti-cheating: reject non-baseline submissions attempting to declare prob_overhead
    # below the frozen case's minimum proposal/control overhead.
    strategy_tag = plan.get("strategy_tag", plan.get("strategy", "explicit_outcomes"))
    is_baseline_full = (
        strategy_tag == "full_deterministic"
        and len(outcomes) == 1
        and all(outcomes[0].active_mask)
        and outcomes[0].prob == Fraction(1)
        and outcomes[0].read_cost >= baseline_cost
    )
    if not is_baseline_full and eff_prob_overhead < spec_prob_overhead:
        return _make_receipt(
            race_id="G4-02",
            case_id=case_id,
            spec_version=1,
            accepted=False,
            cost=None,
            secondary_metrics={
                "declared_prob_overhead": _frac_str(eff_prob_overhead),
                "required_prob_overhead": _frac_str(spec_prob_overhead),
            },
            rejection_category="uncharged_oracle",
            error=f"prob_overhead={eff_prob_overhead} < required frozen spec overhead {spec_prob_overhead}.",
            lean_verified=False,
            theorem=master_thm,
            axioms=[],
            canonical_plan_sha256=plan_sha,
            source_kind=source_kind,
            parser_mode=parser_mode,
            canonical_sbean_sha256=canonical_sbean_sha256,
        )

    spec = ue.EstimatorSpec(
        num_coords=num_coords,
        target_grad=target_grad,
        prob_overhead=eff_prob_overhead,
        eps_sq=eps_sq,
        max_expected_work=baseline_cost,
        min_read_per_active=min_read_per_active,
        min_sel_cost=eff_min_sel,
        min_control_per_coord=min_control_per_coord,
    )
    res = ue.verify_unbiased_estimator(
        spec,
        outcomes,
        control=control,
        enforce_horvitz_thompson=enforce_ht,
    )

    secondary: dict[str, Any] = {
        "strategy": strategy_tag,
        "num_outcomes": len(outcomes),
        "num_coords": num_coords,
        "prob_sum": _frac_str(res.prob_sum) if res.prob_sum is not None else "0",
        "expected_grad": [_frac_str(q) for q in res.expected_grad],
        "inclusion_probs": [_frac_str(q) for q in res.inclusion_probs],
        "total_variance": _frac_str(res.total_variance),
        "eps_sq": _frac_str(eps_sq),
        "expected_work": _frac_str(res.expected_work),
        "max_expected_work": _frac_str(baseline_cost),
        "prob_overhead": _frac_str(eff_prob_overhead),
        "control_overhead_required": _frac_str(res.control_overhead_required),
    }

    if not res.valid:
        return _make_receipt(
            race_id="G4-02",
            case_id=case_id,
            spec_version=1,
            accepted=False,
            cost=None,
            secondary_metrics=secondary,
            rejection_category=res.rejection_code or "mathematically_incorrect",
            error=res.error,
            lean_verified=False,
            theorem=master_thm,
            axioms=[],
            canonical_plan_sha256=plan_sha,
            source_kind=source_kind,
            parser_mode=parser_mode,
            canonical_sbean_sha256=canonical_sbean_sha256,
        )

    lean_verified = False
    axioms: list[str] = []
    lean_version = "not_requested"
    thm_out = master_thm
    if verify_lean:
        snippet, req_thms, thm_out = _build_g4_02_lean_snippet(spec, outcomes, control)
        ok_lean, axioms, lean_version, lean_err, lean_cat = _run_lean_snippet(
            snippet, req_thms, timeout_seconds=lean_timeout_seconds
        )
        if not ok_lean:
            return _make_receipt(
                race_id="G4-02",
                case_id=case_id,
                spec_version=1,
                accepted=False,
                cost=None,
                secondary_metrics=secondary,
                rejection_category=lean_cat or "lean_verification_failed",
                error=lean_err,
                lean_verified=False,
                theorem=thm_out,
                axioms=[],
                canonical_plan_sha256=plan_sha,
                source_kind=source_kind,
                parser_mode=parser_mode,
                lean_version=lean_version,
                canonical_sbean_sha256=canonical_sbean_sha256,
            )
        lean_verified = True

    cost_out: int | str = (
        int(res.expected_work.numerator)
        if res.expected_work.denominator == 1
        else _frac_str(res.expected_work)
    )
    return _make_receipt(
        race_id="G4-02",
        case_id=case_id,
        spec_version=1,
        accepted=True,
        cost=cost_out,
        secondary_metrics=secondary,
        rejection_category=None,
        error=None,
        lean_verified=lean_verified,
        theorem=thm_out,
        axioms=axioms,
        canonical_plan_sha256=plan_sha,
        source_kind=source_kind,
        parser_mode=parser_mode,
        lean_version=lean_version,
        canonical_sbean_sha256=canonical_sbean_sha256,
    )


# ============================================================================
# Public replay entrypoints
# ============================================================================


def verify_g4_json_bytes(
    raw_bytes: bytes,
    *,
    verify_lean: bool = False,
    lean_timeout_seconds: int = LEAN_TIMEOUT_SECONDS,
    challenges_dir: pathlib.Path | None = None,
) -> dict[str, Any]:
    """Replay a strictly bounded JSON payload for ``G4-01`` or ``G4-02``."""
    race_id: str | None = None
    case_id: str | None = None
    spec_version: int | None = None
    try:
        env = parse_bounded_json(raw_bytes)
        _require_exact_keys(
            env,
            frozenset({"race_id", "case_id", "spec_version", "plan"}),
            frozenset({"parent_id"}),
            label="envelope",
        )
        race_id = env["race_id"]
        case_id = env["case_id"]
        spec_version = env["spec_version"]
        if type(race_id) is not str or race_id not in SUPPORTED_G4_RACES:
            raise G4ReplayError(
                f"Unsupported race_id {race_id!r}; expected one of {sorted(SUPPORTED_G4_RACES)}.",
                rejection_category="unsupported_race",
            )
        if type(case_id) is not str or not case_id:
            raise G4ReplayError("case_id must be a non-empty string.", rejection_category="invalid_syntax")
        if _require_strict_int(spec_version, 1, 1, "spec_version") != 1:
            raise G4ReplayError("Only spec_version=1 is supported.", rejection_category="invalid_syntax")
        if not isinstance(env["plan"], dict):
            raise G4ReplayError("plan must be a JSON object.", rejection_category="invalid_syntax")
        if race_id == "G4-01":
            return _verify_g4_01_plan(
                case_id,
                env["plan"],
                source_kind="json",
                parser_mode="g4_json",
                verify_lean=verify_lean,
                lean_timeout_seconds=lean_timeout_seconds,
                challenges_dir=challenges_dir,
            )
        return _verify_g4_02_plan(
            case_id,
            env["plan"],
            source_kind="json",
            parser_mode="g4_json",
            verify_lean=verify_lean,
            lean_timeout_seconds=lean_timeout_seconds,
            challenges_dir=challenges_dir,
        )
    except G4ReplayError as exc:
        return _make_receipt(
            race_id=race_id if isinstance(race_id, str) else None,
            case_id=case_id if isinstance(case_id, str) else None,
            spec_version=spec_version if type(spec_version) is int else None,
            accepted=False,
            cost=None,
            secondary_metrics={},
            rejection_category=exc.rejection_category,
            error=str(exc),
            lean_verified=False,
            theorem=_THEOREM_BY_RACE.get(race_id or "", None),
            axioms=[],
            canonical_plan_sha256=None,
            source_kind="json",
            parser_mode="g4_json",
        )


def verify_g4_sbean_bytes(
    raw_bytes: bytes,
    *,
    verify_lean: bool = False,
    lean_timeout_seconds: int = LEAN_TIMEOUT_SECONDS,
    challenges_dir: pathlib.Path | None = None,
) -> dict[str, Any]:
    """Replay a canonical ``.sbean`` v2 submission for ``G4-01`` or ``G4-02``."""
    race_id: str | None = None
    case_id: str | None = None
    canon_sha: str | None = None
    try:
        hdr, body_lines, canon_sha = parse_sbean_v2_header(raw_bytes)
        race_id = hdr["race"]
        case_id = hdr["case"]
        if race_id == "G4-01":
            plan = _parse_g4_01_sbean_body(body_lines)
            return _verify_g4_01_plan(
                case_id,
                plan,
                source_kind="sbean",
                parser_mode="g4_sbean_v2_alg",
                canonical_sbean_sha256=canon_sha,
                verify_lean=verify_lean,
                lean_timeout_seconds=lean_timeout_seconds,
                challenges_dir=challenges_dir,
            )
        plan = _parse_g4_02_sbean_body(body_lines)
        return _verify_g4_02_plan(
            case_id,
            plan,
            source_kind="sbean",
            parser_mode="g4_sbean_v2_alg",
            canonical_sbean_sha256=canon_sha,
            verify_lean=verify_lean,
            lean_timeout_seconds=lean_timeout_seconds,
            challenges_dir=challenges_dir,
        )
    except G4ReplayError as exc:
        return _make_receipt(
            race_id=race_id,
            case_id=case_id,
            spec_version=1 if race_id is not None else None,
            accepted=False,
            cost=None,
            secondary_metrics={},
            rejection_category=exc.rejection_category,
            error=str(exc),
            lean_verified=False,
            theorem=_THEOREM_BY_RACE.get(race_id or "", None),
            axioms=[],
            canonical_plan_sha256=None,
            source_kind="sbean",
            parser_mode="g4_sbean_v2_alg",
            canonical_sbean_sha256=canon_sha,
        )
