# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Bounded, inert, declarative validator for `.sbean` / JSON lower-bound certificates.

Never executes contributor-supplied Lean, Python, native code, solver plugins,
or proof scripts. Parsing/validation alone NEVER grants ``PROVEN_OPTIMAL`` —
every certificate still requires trusted Lean 4.14.0 replay with clean axioms.
"""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any, Mapping

LB_CERT_SCHEMA_VERSION = "rtz-lb-cert-v1"
MAX_LB_CERT_BYTES = 262_144
MAX_LB_CERT_DEPTH = 12
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")

SUPPORTED_LB_PROOF_FAMILIES: dict[str, str] = {
    "resource_capacity": "RaceToZero.Families.JointCommComputeLowerBound.checkRankComputeLB_sound",
    "critical_path": "RaceToZero.Families.JointCommComputeLowerBound.checkRankComputeLB_sound",
    "communication_info_flow": "RaceToZero.Families.CommCutLowerBound",
    "counting_pigeonhole": "RaceToZero.LowerBoundCerts.checkLinearDistinctLowerBound_sound",
    "rank_dimension": "RaceToZero.Families.BilinearLowerBound",
    "lp_ip_dual": "RaceToZero.Families.DualCert",
    "infeasibility": "RaceToZero.LowerBoundCerts",
    "exhaustive_finite_domain": "RaceToZero.LowerBoundCerts",
    "dp_optimality": "RaceToZero.Families.PolyApproxLowerBound",
    "symmetry_reduction": "RaceToZero.LowerBoundCerts",
    "compositional_parametric": "RaceToZero.Families.JointCommComputeLowerBound",
}

VALID_PROOF_SCOPES: frozenset[str] = frozenset(
    {"full_admissible_space", "restricted_model"}
)

_FORBIDDEN_KEYS: frozenset[str] = frozenset(
    {
        "lean_code",
        "python_code",
        "script",
        "shell",
        "exec",
        "plugin",
        "binary",
        "tactic",
        "proof_script",
        "command",
    }
)


class LBCertError(ValueError):
    """Raised when a declarative lower-bound certificate violates policy bounds."""


def _check_depth_and_forbidden(obj: Any, depth: int = 0) -> None:
    if depth > MAX_LB_CERT_DEPTH:
        raise LBCertError(f"Certificate nesting exceeds max depth {MAX_LB_CERT_DEPTH}.")
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            kl = str(k).lower()
            if kl in _FORBIDDEN_KEYS:
                raise LBCertError(f"Forbidden executable field {k!r} in declarative certificate.")
            _check_depth_and_forbidden(v, depth + 1)
    elif isinstance(obj, list):
        for item in obj:
            _check_depth_and_forbidden(item, depth + 1)
    elif isinstance(obj, str) and ("```lean" in obj or "import Lean" in obj or "def main" in obj):
        raise LBCertError("Executable source snippet detected inside declarative certificate.")


def parse_lb_cert_text(raw_text: str) -> dict[str, Any]:
    """Parse an inert JSON or `#@kind lb-cert` `.sbean` envelope into a validated dict."""
    raw_bytes = raw_text.encode("utf-8")
    if len(raw_bytes) > MAX_LB_CERT_BYTES:
        raise LBCertError(f"Certificate size {len(raw_bytes)} exceeds limit {MAX_LB_CERT_BYTES}.")
    stripped = raw_text.strip()
    if stripped.startswith("#@"):
        lines = stripped.splitlines()
        header = lines[0].strip()
        if "lb-cert" not in header:
            raise LBCertError("Expected #@kind lb-cert header for .sbean lower-bound certificate.")
        body = "\n".join(line for line in lines[1:] if not line.strip().startswith("#")).strip()
    else:
        body = stripped
    try:
        doc = json.loads(body)
    except json.JSONDecodeError as exc:
        raise LBCertError(f"Invalid JSON payload in lower-bound certificate: {exc}") from exc
    if not isinstance(doc, dict):
        raise LBCertError("Lower-bound certificate payload must be a JSON object.")
    return validate_lb_cert(doc)


def validate_lb_cert(doc: Mapping[str, Any]) -> dict[str, Any]:
    """Validate structure, bounds, and safety invariants of a lower-bound certificate."""
    _check_depth_and_forbidden(doc)
    required = (
        "schema_version",
        "race_id",
        "spec_version",
        "case_id",
        "contract_sha256",
        "proof_family",
        "proof_scope",
        "claimed_lower_bound",
        "assumptions",
        "payload",
    )
    missing = [k for k in required if k not in doc]
    if missing:
        raise LBCertError(f"Missing required certificate fields: {missing}")
    if doc["schema_version"] != LB_CERT_SCHEMA_VERSION:
        raise LBCertError(f"Unsupported schema_version {doc['schema_version']!r}.")
    if type(doc["spec_version"]) is not int or doc["spec_version"] < 1:
        raise LBCertError("spec_version must be a positive integer.")
    if type(doc["claimed_lower_bound"]) is not int or doc["claimed_lower_bound"] < 0:
        raise LBCertError("claimed_lower_bound must be a non-negative integer.")
    if not isinstance(doc["contract_sha256"], str) or not _SHA256_RE.match(doc["contract_sha256"]):
        raise LBCertError("contract_sha256 must be a 64-character lowercase hex SHA-256 digest.")
    fam = str(doc["proof_family"])
    if fam not in SUPPORTED_LB_PROOF_FAMILIES:
        raise LBCertError(f"Unsupported proof_family {fam!r}.")
    scope = str(doc["proof_scope"])
    if scope not in VALID_PROOF_SCOPES:
        raise LBCertError(f"Unsupported proof_scope {scope!r}.")
    if not isinstance(doc["assumptions"], list) or not all(isinstance(a, str) for a in doc["assumptions"]):
        raise LBCertError("assumptions must be a list of strings.")
    if not isinstance(doc["payload"], dict):
        raise LBCertError("payload must be a declarative JSON object.")

    canonical = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode("utf-8")
    cert_sha = hashlib.sha256(canonical).hexdigest()
    return {
        "valid_structure": True,
        "certificate_sha256": cert_sha,
        "race_id": str(doc["race_id"]),
        "spec_version": doc["spec_version"],
        "case_id": str(doc["case_id"]),
        "contract_sha256": doc["contract_sha256"],
        "proof_family": fam,
        "proof_scope": scope,
        "claimed_lower_bound": doc["claimed_lower_bound"],
        "expected_checker_module": SUPPORTED_LB_PROOF_FAMILIES[fam],
        "requires_lean_replay": True,
        "grants_proven_optimal": False,
    }


_FAMILY_TO_BOUND_STRATEGY: dict[str, str] = {
    "lp_ip_dual": "dynamic_mask_dual",
    "critical_path": "star_egress_tail_lb",
    "resource_capacity": "pipeline_release_tail",
    "communication_info_flow": "weighted_ingress_cut",
    "counting_pigeonhole": "combinatorial",
    "rank_dimension": "inequality",
    "infeasibility": "affine_midpoint",
    "exhaustive_finite_domain": "exhaustive_finite",
    "dp_optimality": "compositional",
    "symmetry_reduction": "combinatorial",
    "compositional_parametric": "compositional",
}


def lb_cert_to_sbean_bound(
    doc: Mapping[str, Any],
    *,
    strategy_override: str | None = None,
) -> str:
    """Lower a validated `rtz-lb-cert-v1` JSON witness into canonical `.sbean` v2 `#@kind bound`.

    Eliminates parallel certificate ecosystems: every JSON research witness lowers
    into the single canonical `#@kind bound` submission surface.
    """
    meta = validate_lb_cert(doc)
    strat = strategy_override or _FAMILY_TO_BOUND_STRATEGY.get(meta["proof_family"], "lean_theorem")
    safe_ident = re.sub(r"[^A-Za-z0-9_]", "_", f"{meta['case_id']}_{strat}").lower()
    if not safe_ident or not safe_ident[0].isalpha():
        safe_ident = f"lb_{safe_ident}"
    return (
        "#@sbean version=2\n"
        "#@kind bound\n"
        f"#@race {meta['race_id']}\n"
        f"#@spec_version {meta['spec_version']}\n"
        f"#@case {meta['case_id']}\n"
        "#@parent none\n"
        f"bound {safe_ident} {{\n"
        f"  strategy {strat};\n"
        f'  admissible_space "{meta["proof_scope"]}";\n'
        f"  lower_bound {meta['claimed_lower_bound']};\n"
        f'  witness "cert_sha256:{meta["certificate_sha256"]}";\n'
        "}\n"
    )
