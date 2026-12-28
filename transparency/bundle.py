# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Portable, self-contained, offline-verifiable verification bundle (`rtz-verification-bundle-v1`).

Security & scientific contract:
- NEVER trusts a bundle's self-reported `verification_dimensions`, `derived_cost`,
  or `signatures` alone.
- Independently recomputes `canonical_submission.sha256`, `spec_sha256`, and
  `bundle_sha256`, validates strict schema keys (rejecting unknown or executable
  fields such as `proof_script`, `shell`, `imports`, or a collapsed `verified`
  flag), and re-runs `checkers.pipeline.run_sbean_pipeline(...)` (including real
  Lean 4.14.0 kernel replay when `replay_lean=True`).
- Verifies signatures strictly as provenance, NEVER substituting signature
  validity for mathematical correctness.
- Never executes participant-provided proof scripts, imports, plugins, or host code.
"""

from __future__ import annotations

import base64
from pathlib import Path
import re
from typing import Any

from challenges import contracts as race_contracts
from challenges.registry.validator import load_json_strict
from checkers import pipeline
from checkers.bean.adapter import load_upstream_pins

from . import signing
from .cas import canonical_json_bytes, sha256_bytes

BUNDLE_SCHEMA_VERSION = "rtz-verification-bundle-v1"
CHECKER_IDENTITY = "race-to-zero/checkers.pipeline+lean4"
CHECKER_VERSION = pipeline.PIPELINE_RECEIPT_VERSION
_BUNDLE_SIG_DOMAIN = b"rtz-bundle-v1\n"
_MAX_BUNDLE_BYTES = 262_144
_MAX_BUNDLE_DEPTH = 16

_ENTRY_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")
_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
_COMMIT_PIN_RE = re.compile(r"^[0-9a-f]{40}$")

_TOP_KEYS: frozenset[str] = frozenset({
    "schema_version",
    "bundle_sha256",
    "discovery_id",
    "parent_discovery_id",
    "canonical_submission",
    "race_specification",
    "checker",
    "formal_proof_evidence",
    "declared_assumptions",
    "derived_cost",
    "verification_dimensions",
    "reproduction_instructions",
    "provenance_attestations",
    "signatures",
})
_SUBMISSION_KEYS: frozenset[str] = frozenset({"format", "content_utf8", "sha256"})
_SPEC_KEYS: frozenset[str] = frozenset({"race_id", "spec_version", "spec_sha256", "contract"})
_CHECKER_KEYS: frozenset[str] = frozenset({
    "identity",
    "version",
    "lean_toolchain_version",
    "bean_toolchain_version",
    "bean_commit_pin",
})
_PROOF_KEYS: frozenset[str] = frozenset({
    "status",
    "parser_mode",
    "theorems",
    "axioms",
    "unproved_obligations",
    "proof_payload_sha256",
})
_COST_KEYS: frozenset[str] = frozenset({
    "value",
    "unit",
    "incumbent_cost",
    "strict_reduction",
    "savings_pct",
})
_DIM_KEYS: frozenset[str] = frozenset({"status", "label", "method", "evidence", "detail"})
_ATTESTATION_REQUIRED: frozenset[str] = frozenset({"kind", "reference"})
_ATTESTATION_OPTIONAL: frozenset[str] = frozenset({"sha256", "note"})


def _is_exact_int(value: Any) -> bool:
    return type(value) is int


def _compute_bundle_sha256(bundle: dict[str, Any]) -> str:
    body = {k: v for k, v in bundle.items() if k not in ("bundle_sha256", "signatures")}
    return sha256_bytes(canonical_json_bytes(body))


def _bundle_signing_payload(bundle: dict[str, Any]) -> bytes:
    body = {k: v for k, v in bundle.items() if k not in ("signatures",)}
    return _BUNDLE_SIG_DOMAIN + canonical_json_bytes(body)


def _check_exact_keys(
    obj: Any,
    required: frozenset[str],
    optional: frozenset[str] = frozenset(),
    label: str = "object",
    errors: list[str] | None = None,
) -> bool:
    errs = errors if errors is not None else []
    if not isinstance(obj, dict):
        errs.append(f"{label} must be a JSON object.")
        return False
    allowed = required | optional
    keys = set(obj.keys())
    unknown = sorted(keys - allowed)
    missing = sorted(required - keys)
    if unknown:
        errs.append(f"Unknown key(s) in {label}: {unknown}.")
    if missing:
        errs.append(f"Missing required key(s) in {label}: {missing}.")
    return not unknown and not missing


def _load_race_contract_or_none(race_id: str) -> dict[str, Any] | None:
    try:
        return race_contracts.get_race_contract(race_id)
    except (KeyError, ValueError, FileNotFoundError, OSError):
        return None


def _sign_bundle_entry(bundle_body_with_hash: dict[str, Any], signer: dict[str, Any]) -> dict[str, Any]:
    alg = signing.normalize_algorithm(signer.get("algorithm", signing.ALG_ED25519))
    payload = _bundle_signing_payload(bundle_body_with_hash)
    payload_sha256 = sha256_bytes(payload)

    if alg == signing.ALG_HYBRID:
        ed_priv = Path(signer["private_key_path"])
        ed_key_id = str(signer["key_id"])
        pq_priv = Path(signer["pq_private_key_path"])
        pq_key_id = str(signer["pq_key_id"])
        ed_sig = signing.sign_bytes(payload, ed_priv, algorithm=signing.ALG_ED25519)
        pq_sig = signing.sign_bytes(payload, pq_priv, algorithm=signing.ALG_ML_DSA_65)
        return {
            "algorithm": signing.ALG_HYBRID,
            "payload_sha256": payload_sha256,
            "signatures": [
                {
                    "algorithm": signing.ALG_ED25519,
                    "key_id": ed_key_id,
                    "sig_b64": base64.b64encode(ed_sig).decode("ascii"),
                },
                {
                    "algorithm": signing.ALG_ML_DSA_65,
                    "key_id": pq_key_id,
                    "sig_b64": base64.b64encode(pq_sig).decode("ascii"),
                },
            ],
        }

    priv = Path(signer["private_key_path"])
    key_id = str(signer["key_id"])
    sig = signing.sign_bytes(payload, priv, algorithm=alg)
    return {
        "algorithm": alg,
        "key_id": key_id,
        "payload_sha256": payload_sha256,
        "sig_b64": base64.b64encode(sig).decode("ascii"),
    }


def _verify_bundle_signature_entry(
    bundle: dict[str, Any],
    sig_block: Any,
    keyring: dict[str, Any],
    required_role: str = "verifier",
) -> tuple[bool, str | None]:
    if not isinstance(sig_block, dict):
        return False, "Signature entry must be an object."
    try:
        alg = signing.normalize_algorithm(sig_block.get("algorithm"))
    except signing.SigningError as exc:
        return False, str(exc)

    payload = _bundle_signing_payload(bundle)
    expected_digest = sig_block.get("payload_sha256")
    if expected_digest != sha256_bytes(payload):
        return False, "Signature payload_sha256 does not match bundle contents."

    if alg == signing.ALG_HYBRID:
        if not signing.supports_ml_dsa_65():
            return False, signing.ML_DSA_65_REQUIRED_MSG
        legs = sig_block.get("signatures")
        if not isinstance(legs, list) or len(legs) != 2:
            return False, "Hybrid bundle signature must contain exactly 2 legs (Ed25519 and ML-DSA-65)."
        seen_algs: set[str] = set()
        for leg in legs:
            if not isinstance(leg, dict):
                return False, "Hybrid signature leg must be an object."
            try:
                l_alg = signing.normalize_algorithm(leg.get("algorithm"))
            except signing.SigningError as exc:
                return False, str(exc)
            if l_alg in seen_algs or l_alg not in signing.ALLOWED_KEY_ALGORITHMS:
                return False, "Hybrid signature must include exactly one Ed25519 and one ML-DSA-65 leg."
            seen_algs.add(l_alg)
            ok, err = signing._verify_one_sig_entry(
                payload, l_alg, leg.get("key_id"), leg.get("sig_b64"), keyring, required_role
            )
            if not ok:
                return False, err
        if seen_algs != signing.ALLOWED_KEY_ALGORITHMS:
            return False, "Hybrid signature missing required algorithm leg."
        return True, None

    return signing._verify_one_sig_entry(
        payload,
        alg,
        sig_block.get("key_id"),
        sig_block.get("sig_b64"),
        keyring,
        required_role,
    )


def validate_bundle_schema(bundle: Any) -> list[str]:
    """Validate structural shape and forbid unknown/executable/collapsed keys."""
    errors: list[str] = []
    if not _check_exact_keys(bundle, _TOP_KEYS, label="bundle", errors=errors):
        return errors

    if bundle["schema_version"] != BUNDLE_SCHEMA_VERSION:
        errors.append(
            f"Unsupported schema_version {bundle['schema_version']!r}; expected {BUNDLE_SCHEMA_VERSION!r}."
        )
    if type(bundle["bundle_sha256"]) is not str or not _SHA256_HEX_RE.match(bundle["bundle_sha256"]):
        errors.append("bundle_sha256 must be 64 lowercase hex characters.")
    if type(bundle["discovery_id"]) is not str or not _ENTRY_ID_RE.match(bundle["discovery_id"]):
        errors.append(f"Invalid discovery_id: {bundle['discovery_id']!r}.")
    parent_id = bundle["parent_discovery_id"]
    if parent_id is not None and (type(parent_id) is not str or not _ENTRY_ID_RE.match(parent_id)):
        errors.append(f"Invalid parent_discovery_id: {parent_id!r}.")

    sub = bundle["canonical_submission"]
    if _check_exact_keys(sub, _SUBMISSION_KEYS, label="canonical_submission", errors=errors):
        if sub["format"] != "sbean":
            errors.append(f"Unsupported canonical_submission.format: {sub['format']!r}.")
        if type(sub["content_utf8"]) is not str:
            errors.append("canonical_submission.content_utf8 must be a string.")
        if type(sub["sha256"]) is not str or not _SHA256_HEX_RE.match(sub["sha256"]):
            errors.append("canonical_submission.sha256 must be 64 lowercase hex characters.")

    spec = bundle["race_specification"]
    if _check_exact_keys(spec, _SPEC_KEYS, label="race_specification", errors=errors):
        if type(spec["race_id"]) is not str or not spec["race_id"]:
            errors.append("race_specification.race_id must be a non-empty string.")
        if not _is_exact_int(spec["spec_version"]) or spec["spec_version"] < 1:
            errors.append("race_specification.spec_version must be an integer >= 1.")
        if type(spec["spec_sha256"]) is not str or not _SHA256_HEX_RE.match(spec["spec_sha256"]):
            errors.append("race_specification.spec_sha256 must be 64 lowercase hex characters.")
        if spec["contract"] is not None and not isinstance(spec["contract"], dict):
            errors.append("race_specification.contract must be an object or null.")

    chk = bundle["checker"]
    if _check_exact_keys(chk, _CHECKER_KEYS, label="checker", errors=errors):
        if type(chk["bean_commit_pin"]) is not str or not _COMMIT_PIN_RE.match(chk["bean_commit_pin"]):
            errors.append("checker.bean_commit_pin must be a 40-char lowercase git commit SHA.")

    proof = bundle["formal_proof_evidence"]
    if _check_exact_keys(proof, _PROOF_KEYS, label="formal_proof_evidence", errors=errors):
        if proof["status"] not in pipeline.ALLOWED_DIMENSION_STATUSES:
            errors.append(f"Invalid formal_proof_evidence.status: {proof['status']!r}.")
        for field in ("theorems", "axioms", "unproved_obligations"):
            if not isinstance(proof[field], list) or not all(type(x) is str for x in proof[field]):
                errors.append(f"formal_proof_evidence.{field} must be a list of strings.")
        pps = proof["proof_payload_sha256"]
        if pps is not None and (type(pps) is not str or not _SHA256_HEX_RE.match(pps)):
            errors.append("formal_proof_evidence.proof_payload_sha256 must be sha256 hex or null.")

    if not isinstance(bundle["declared_assumptions"], list) or not all(
        type(x) is str for x in bundle["declared_assumptions"]
    ):
        errors.append("declared_assumptions must be a list of strings.")

    cost = bundle["derived_cost"]
    if _check_exact_keys(cost, _COST_KEYS, label="derived_cost", errors=errors):
        for field in ("value", "incumbent_cost"):
            if cost[field] is not None and (not _is_exact_int(cost[field]) or cost[field] < 0):
                errors.append(f"derived_cost.{field} must be a non-negative integer or null.")
        if cost["strict_reduction"] is not None and type(cost["strict_reduction"]) is not bool:
            errors.append("derived_cost.strict_reduction must be a boolean or null.")

    dims = bundle["verification_dimensions"]
    if _check_exact_keys(dims, frozenset(pipeline.TEN_DIMENSIONS), label="verification_dimensions", errors=errors):
        for dim_key in pipeline.TEN_DIMENSIONS:
            entry = dims[dim_key]
            if _check_exact_keys(entry, _DIM_KEYS, label=f"verification_dimensions.{dim_key}", errors=errors):
                if entry["status"] not in pipeline.ALLOWED_DIMENSION_STATUSES:
                    errors.append(
                        f"Invalid status {entry['status']!r} in verification_dimensions.{dim_key}."
                    )

    if not isinstance(bundle["reproduction_instructions"], list) or not all(
        type(x) is str for x in bundle["reproduction_instructions"]
    ):
        errors.append("reproduction_instructions must be a list of strings.")

    if not isinstance(bundle["provenance_attestations"], list):
        errors.append("provenance_attestations must be a list.")
    else:
        for i, att in enumerate(bundle["provenance_attestations"]):
            _check_exact_keys(
                att, _ATTESTATION_REQUIRED, _ATTESTATION_OPTIONAL,
                label=f"provenance_attestations[{i}]", errors=errors,
            )

    if not isinstance(bundle["signatures"], list):
        errors.append("signatures must be a list.")

    return errors


def build_verification_bundle(
    sbean_input: str | bytes | Path,
    *,
    discovery_id: str,
    parent_id: str | None = "none",
    incumbent_cost: int | None = None,
    replay_lean: bool = True,
    strict_bean: bool = False,
    attestations: list[dict[str, Any]] | None = None,
    signer: dict[str, Any] | None = None,
    isolation_policy: Any | None = None,
) -> dict[str, Any]:
    """Run the 10-dimension pipeline and package a portable offline verification bundle."""
    if type(discovery_id) is not str or not _ENTRY_ID_RE.match(discovery_id):
        raise ValueError(f"Invalid discovery_id: {discovery_id!r}.")
    if parent_id is not None and (type(parent_id) is not str or not _ENTRY_ID_RE.match(parent_id)):
        raise ValueError(f"Invalid parent_id: {parent_id!r}.")

    if isinstance(sbean_input, Path):
        content_bytes = sbean_input.read_bytes()
    elif isinstance(sbean_input, bytes):
        content_bytes = sbean_input
    elif isinstance(sbean_input, str):
        content_bytes = sbean_input.encode("utf-8")
    else:
        raise TypeError(f"Unsupported sbean_input type: {type(sbean_input).__name__}.")
    content_utf8 = content_bytes.decode("utf-8")
    content_sha256 = sha256_bytes(content_bytes)

    result = pipeline.run_sbean_pipeline(
        content_bytes,
        incumbent_cost=incumbent_cost,
        replay_lean=replay_lean,
        strict_bean=strict_bean,
        isolation_policy=isolation_policy,
    )

    pins = load_upstream_pins()
    bean_pins = pins.get("bean", {})
    replay_rec = result.get("replay_receipt") or {}
    theorems = [replay_rec["theorem"]] if replay_rec.get("theorem") else []
    axioms = sorted(set(replay_rec.get("axioms", [])))
    lean_version = replay_rec.get("lean_version") or (
        f"leanprover/lean4:v{pins.get('host_observed', {}).get('lean_version', '4.14.0')}"
    )

    assumptions: list[str] = list(replay_rec.get("assumptions", []))
    default_assumptions = [
        "Verification bundle contains data and source text only; no executable proof scripts or plugins.",
        "Independent verifiers MUST re-run the pinned checker locally rather than trusting bundle fields.",
        "Signature validity establishes provenance only and NEVER proves mathematical correctness or GPU speedup.",
    ]
    for note in default_assumptions:
        if note not in assumptions:
            assumptions.append(note)

    contract = _load_race_contract_or_none(result["race_id"])
    inc_flag = f" --incumbent-cost {incumbent_cost}" if incumbent_cost is not None else ""
    replay_flag = " --replay-lean" if replay_lean else ""
    repro_cmds = [
        f"python3 -m transparency.cli verify --bundle <bundle.json>{replay_flag}",
        f"python3 -m transparency.cli verify-sbean <submission.sbean>{replay_flag}{inc_flag}",
        "python3 checkers/lean/check_axioms.py",
    ]

    bundle: dict[str, Any] = {
        "schema_version": BUNDLE_SCHEMA_VERSION,
        "discovery_id": discovery_id,
        "parent_discovery_id": parent_id,
        "canonical_submission": {
            "format": "sbean",
            "content_utf8": content_utf8,
            "sha256": content_sha256,
        },
        "race_specification": {
            "race_id": result["race_id"],
            "spec_version": result["spec_version"],
            "spec_sha256": result["spec_sha256"],
            "contract": contract,
        },
        "checker": {
            "identity": CHECKER_IDENTITY,
            "version": CHECKER_VERSION,
            "lean_toolchain_version": lean_version,
            "bean_toolchain_version": str(bean_pins.get("pypi_version", "0.5.3")),
            "bean_commit_pin": str(bean_pins.get("commit", "0" * 40)),
        },
        "formal_proof_evidence": {
            "status": result["dimensions"]["mathematical_correctness"]["status"],
            "parser_mode": result["parser_mode"],
            "theorems": theorems,
            "axioms": axioms,
            "unproved_obligations": list(result["unproved_obligations"]),
            "proof_payload_sha256": replay_rec.get("receipt_sha256"),
        },
        "declared_assumptions": assumptions,
        "derived_cost": {
            "value": result["derived_cost"],
            "unit": result["cost_metric"],
            "incumbent_cost": result["incumbent_cost"],
            "strict_reduction": result["strict_reduction"],
            "savings_pct": result["savings_pct"],
        },
        "verification_dimensions": result["dimensions"],
        "reproduction_instructions": repro_cmds,
        "provenance_attestations": list(attestations or []),
        "signatures": [],
    }
    bundle["bundle_sha256"] = _compute_bundle_sha256(bundle)

    if signer is not None:
        sig_entry = _sign_bundle_entry(bundle, signer)
        bundle["signatures"].append(sig_entry)

    return bundle


def verify_bundle_offline(
    bundle: dict[str, Any],
    *,
    replay_lean: bool = True,
    strict_bean: bool = False,
    keyring: dict[str, Any] | None = None,
    isolation_policy: Any | None = None,
) -> dict[str, Any]:
    """Independently verify a bundle offline without trusting any self-reported claims."""
    from security import sandbox as rtz_sandbox

    schema_errors = validate_bundle_schema(bundle)
    if schema_errors:
        return {
            "schema_version": BUNDLE_SCHEMA_VERSION,
            "discovery_id": bundle.get("discovery_id") if isinstance(bundle, dict) else None,
            "race_id": None,
            "spec_version": None,
            "status": "failed",
            "tampered_or_disagreement": True,
            "discrepancies": schema_errors,
            "provenance_status": "unchecked",
            "provenance_errors": [],
            "signature_results": [],
            "bundle_sha256_valid": False,
            "submission_sha256_valid": False,
            "spec_sha256_valid": False,
            "replayed_locally": False,
            "derived_cost": None,
            "dimensions": {},
            "unproved_obligations": [],
            "eligible_for_record": False,
            "eligibility_note": "Bundle rejected on schema validation before replay.",
            "isolation_receipt": rtz_sandbox.evaluate_isolation_policy(isolation_policy).to_dict(),
        }

    discrepancies: list[str] = []

    # 1. Recompute canonical submission SHA-256.
    sub = bundle["canonical_submission"]
    content_bytes = sub["content_utf8"].encode("utf-8")
    actual_sub_sha = sha256_bytes(content_bytes)
    sub_sha_ok = actual_sub_sha == sub["sha256"]
    if not sub_sha_ok:
        discrepancies.append(
            f"canonical_submission.sha256 mismatch: bundle claims {sub['sha256']}, "
            f"computed {actual_sub_sha}."
        )

    # 2. Recompute bundle_sha256 over canonical bundle excluding bundle_sha256 & signatures.
    actual_bundle_sha = _compute_bundle_sha256(bundle)
    bundle_sha_ok = actual_bundle_sha == bundle["bundle_sha256"]
    if not bundle_sha_ok:
        discrepancies.append(
            f"bundle_sha256 mismatch: bundle claims {bundle['bundle_sha256']}, "
            f"computed {actual_bundle_sha}."
        )

    # 3. Independently re-run the 10-dimension pipeline (incl. Lean 4.14.0 replay!).
    claimed_cost_obj = bundle["derived_cost"]
    fresh = pipeline.run_sbean_pipeline(
        content_bytes,
        incumbent_cost=claimed_cost_obj["incumbent_cost"],
        replay_lean=replay_lean,
        strict_bean=strict_bean,
        isolation_policy=isolation_policy,
    )

    # 4. Compare spec metadata & spec_sha256.
    claimed_spec = bundle["race_specification"]
    spec_sha_ok = fresh["spec_sha256"] == claimed_spec["spec_sha256"]
    if fresh["race_id"] != claimed_spec["race_id"]:
        discrepancies.append(
            f"race_id mismatch: bundle claims {claimed_spec['race_id']!r}, "
            f"re-parsed {fresh['race_id']!r}."
        )
    if fresh["spec_version"] != claimed_spec["spec_version"]:
        discrepancies.append(
            f"spec_version mismatch: bundle claims {claimed_spec['spec_version']!r}, "
            f"re-parsed {fresh['spec_version']!r}."
        )
    if not spec_sha_ok:
        discrepancies.append(
            f"spec_sha256 mismatch: bundle claims {claimed_spec['spec_sha256']}, "
            f"independent registry digest is {fresh['spec_sha256']}."
        )

    # 5. Compare independently derived cost & reduction claims.
    if fresh["derived_cost"] != claimed_cost_obj["value"]:
        discrepancies.append(
            f"derived_cost.value mismatch: bundle claims {claimed_cost_obj['value']!r}, "
            f"independent replay produced {fresh['derived_cost']!r}."
        )
    if fresh["cost_metric"] != claimed_cost_obj["unit"]:
        discrepancies.append(
            f"derived_cost.unit mismatch: bundle claims {claimed_cost_obj['unit']!r}, "
            f"independent replay produced {fresh['cost_metric']!r}."
        )
    if fresh["strict_reduction"] != claimed_cost_obj["strict_reduction"]:
        discrepancies.append(
            f"derived_cost.strict_reduction mismatch: bundle claims "
            f"{claimed_cost_obj['strict_reduction']!r}, independent replay produced "
            f"{fresh['strict_reduction']!r}."
        )
    if fresh["savings_pct"] != claimed_cost_obj["savings_pct"]:
        discrepancies.append(
            f"derived_cost.savings_pct mismatch: bundle claims "
            f"{claimed_cost_obj['savings_pct']!r}, independent replay produced "
            f"{fresh['savings_pct']!r}."
        )

    # 6. Compare proof evidence & key dimension statuses.
    claimed_dims = bundle["verification_dimensions"]
    fresh_dims = fresh["dimensions"]
    for dim_key in (
        "format_and_syntax",
        "structural_safety",
        "resource_boundedness",
        "mathematical_correctness",
        "gradient_correctness",
        "numerical_correctness",
        "computational_cost_correctness",
    ):
        if fresh_dims[dim_key]["status"] != claimed_dims[dim_key]["status"]:
            discrepancies.append(
                f"Dimension '{dim_key}' status mismatch: bundle claims "
                f"{claimed_dims[dim_key]['status']!r}, independent replay produced "
                f"{fresh_dims[dim_key]['status']!r}."
            )

    claimed_proof = bundle["formal_proof_evidence"]
    fresh_math_status = fresh_dims["mathematical_correctness"]["status"]
    if claimed_proof["status"] != fresh_math_status:
        discrepancies.append(
            f"formal_proof_evidence.status mismatch: bundle claims {claimed_proof['status']!r}, "
            f"independent replay produced {fresh_math_status!r}."
        )
    fresh_rec = fresh.get("replay_receipt") or {}
    if replay_lean and claimed_proof["proof_payload_sha256"] is not None:
        fresh_rec_sha = fresh_rec.get("receipt_sha256")
        if fresh_rec_sha is None or fresh_rec_sha != claimed_proof["proof_payload_sha256"]:
            discrepancies.append(
                f"proof_payload_sha256 mismatch: bundle claims "
                f"{claimed_proof['proof_payload_sha256']}, independent replay produced "
                f"{fresh_rec_sha}."
            )

    # 7. Verify signatures separately as provenance (never substitutes for math proof!).
    sigs = bundle["signatures"]
    sig_results: list[dict[str, Any]] = []
    prov_errors: list[str] = []
    if not sigs:
        provenance_status = "unsigned"
    elif keyring is None:
        provenance_status = "no_keyring"
    else:
        for idx, sig_block in enumerate(sigs):
            ok_s, err_s = _verify_bundle_signature_entry(bundle, sig_block, keyring, "verifier")
            sig_results.append({
                "index": idx,
                "algorithm": sig_block.get("algorithm") if isinstance(sig_block, dict) else None,
                "valid": ok_s,
                "error": err_s,
            })
            if not ok_s:
                prov_errors.append(f"signature[{idx}]: {err_s}")
        provenance_status = "verified" if not prov_errors else "failed"

    tampered_or_disagreement = len(discrepancies) > 0
    has_failed_dim = any(d["status"] == "failed" for d in fresh_dims.values())
    overall_ok = (
        not tampered_or_disagreement
        and not has_failed_dim
        and provenance_status != "failed"
    )

    return {
        "schema_version": BUNDLE_SCHEMA_VERSION,
        "discovery_id": bundle["discovery_id"],
        "race_id": fresh["race_id"],
        "spec_version": fresh["spec_version"],
        "status": "passed" if overall_ok else "failed",
        "tampered_or_disagreement": tampered_or_disagreement,
        "discrepancies": discrepancies,
        "provenance_status": provenance_status,
        "provenance_errors": prov_errors,
        "signature_results": sig_results,
        "bundle_sha256_valid": bundle_sha_ok,
        "submission_sha256_valid": sub_sha_ok,
        "spec_sha256_valid": spec_sha_ok,
        "replayed_locally": bool(replay_lean),
        "derived_cost": {
            "value": fresh["derived_cost"],
            "unit": fresh["cost_metric"],
            "incumbent_cost": fresh["incumbent_cost"],
            "strict_reduction": fresh["strict_reduction"],
            "savings_pct": fresh["savings_pct"],
        },
        "dimensions": fresh_dims,
        "unproved_obligations": fresh["unproved_obligations"],
        "eligible_for_record": fresh["eligible_for_record"] if overall_ok else False,
        "eligibility_note": fresh["eligibility_note"],
        "isolation_receipt": fresh.get("isolation_receipt"),
    }


def verify_bundle_file(
    path: str | Path,
    *,
    replay_lean: bool = True,
    strict_bean: bool = False,
    keyring: dict[str, Any] | None = None,
    isolation_policy: Any | None = None,
) -> dict[str, Any]:
    """Load a bundle strictly (bounded size/depth, no duplicate keys) and verify offline."""
    from security import sandbox as rtz_sandbox

    bundle_path = Path(path)
    try:
        loaded = load_json_strict(
            bundle_path,
            max_bytes=_MAX_BUNDLE_BYTES,
            max_depth=_MAX_BUNDLE_DEPTH,
        )
    except Exception as exc:
        return {
            "schema_version": BUNDLE_SCHEMA_VERSION,
            "discovery_id": None,
            "race_id": None,
            "spec_version": None,
            "status": "failed",
            "tampered_or_disagreement": True,
            "discrepancies": [f"Failed to load bundle strictly: {exc}"],
            "provenance_status": "unchecked",
            "provenance_errors": [],
            "signature_results": [],
            "bundle_sha256_valid": False,
            "submission_sha256_valid": False,
            "spec_sha256_valid": False,
            "replayed_locally": False,
            "derived_cost": None,
            "dimensions": {},
            "unproved_obligations": [],
            "eligible_for_record": False,
            "eligibility_note": "Bundle rejected before offline replay.",
            "isolation_receipt": rtz_sandbox.evaluate_isolation_policy(isolation_policy).to_dict(),
        }
    return verify_bundle_offline(
        loaded,
        replay_lean=replay_lean,
        strict_bean=strict_bean,
        keyring=keyring,
        isolation_policy=isolation_policy,
    )
