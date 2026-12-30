# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""End-to-end 10-dimension verification pipeline for Race to Zero `.sbean` submissions.

Design rules:
- Every stage is bound to the exact same `(canonical_sbean_sha256, spec_sha256,
  race_id, spec_version)`.
- Tracks all 10 verification dimensions independently; NEVER collapses them into
  a single misleading `verified: true` flag.
- `eligible_for_record` is strictly True only when format, structural safety,
  resource bounds, mathematical correctness, computational cost, and applicable
  gradient/numerical dimensions pass/prove AND (when `incumbent_cost` is given)
  `derived_cost < incumbent_cost` strictly.
- Record eligibility explicitly does NOT establish GPU speedup or independent
  reproduction.
"""

from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from typing import Any, Callable

from .bean import sbean
from .semantic import SemanticResult, verify_race_semantics

PIPELINE_RECEIPT_VERSION = "rtz-pipeline-receipt-v1"
REPO_ROOT = Path(__file__).resolve().parent.parent

TEN_DIMENSIONS: tuple[str, ...] = (
    "format_and_syntax",
    "structural_safety",
    "resource_boundedness",
    "mathematical_correctness",
    "gradient_correctness",
    "numerical_correctness",
    "computational_cost_correctness",
    "compiler_and_lowering_correctness",
    "empirical_performance",
    "independent_reproduction",
)

DIMENSION_LABELS: dict[str, str] = {
    "format_and_syntax": "Format validated",
    "structural_safety": "Structural safety gate",
    "resource_boundedness": "Resource bounds",
    "mathematical_correctness": "Mathematical correctness",
    "gradient_correctness": "Gradient correctness",
    "numerical_correctness": "Numerical correctness",
    "computational_cost_correctness": "Computational cost",
    "compiler_and_lowering_correctness": "Compiler & lowering",
    "empirical_performance": "GPU benchmark",
    "independent_reproduction": "Independent reproduction",
}

ALLOWED_DIMENSION_STATUSES: frozenset[str] = frozenset({
    "passed",
    "proved",
    "failed",
    "pending",
    "unavailable",
    "not_applicable",
    "unimplemented",
})

_PASS_OR_PROVED = frozenset({"passed", "proved"})
_REQUIRED_FOR_RECORD = frozenset({"passed", "proved", "not_applicable"})


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)


def _dim(status: str, dim_key: str, method: str, evidence: str, detail: str) -> dict[str, str]:
    if status not in ALLOWED_DIMENSION_STATUSES:
        raise ValueError(f"Invalid dimension status {status!r} for {dim_key}.")
    return {
        "status": status,
        "label": DIMENSION_LABELS[dim_key],
        "method": method,
        "evidence": evidence,
        "detail": detail,
    }


def _resolve_spec_sha256(race_id: str, spec_version: int) -> str:
    """Resolve deterministic frozen spec digest from the in-repo registry."""
    registry_path = REPO_ROOT / "challenges" / "registry" / "problems.json"
    if registry_path.is_file():
        data = json.loads(registry_path.read_text(encoding="utf-8"))
        for fam in data.get("families", []):
            if fam.get("id") == race_id:
                canonical = _canonical_json({
                    "race_id": race_id,
                    "spec_version": spec_version,
                    "family": fam,
                }).encode("utf-8")
                return _sha256_bytes(canonical)
        for tut in data.get("tutorials", []):
            if tut.get("id") == race_id:
                canonical = _canonical_json({
                    "race_id": race_id,
                    "spec_version": spec_version,
                    "tutorial": tut,
                }).encode("utf-8")
                return _sha256_bytes(canonical)
    return _sha256_bytes(_canonical_json({
        "race_id": race_id,
        "spec_version": spec_version,
    }).encode("utf-8"))


def _check_resources(
    raw_bytes: bytes,
    val_result: sbean.SBeanValidationResult,
) -> tuple[str, str, str]:
    """Use `sbean.analyze_sbean_resources` when available; else fallback check."""
    analyze_fn = getattr(sbean, "analyze_sbean_resources", None)
    if callable(analyze_fn):
        try:
            res = analyze_fn(raw_bytes)
            if isinstance(res, dict):
                within = res["within_limits"] if "within_limits" in res else res.get("ok")
            else:
                within = getattr(res, "within_limits", getattr(res, "ok", None))
            ok = within is True
            detail = _canonical_json(res) if isinstance(res, dict) else str(res)
            return ("passed" if ok else "failed", "sbean.analyze_sbean_resources", detail)
        except Exception as exc:
            return ("failed", "sbean.analyze_sbean_resources", f"Resource analyzer failed: {exc}")

    line_count = len(raw_bytes.splitlines())
    byte_count = len(raw_bytes)
    violations: list[str] = []
    if byte_count > sbean.MAX_SBEAN_BYTES:
        violations.append(f"bytes {byte_count} > {sbean.MAX_SBEAN_BYTES}")
    if line_count > sbean.MAX_SBEAN_LINES:
        violations.append(f"lines {line_count} > {sbean.MAX_SBEAN_LINES}")
    if val_result.max_depth is not None and val_result.max_depth > sbean.MAX_SBEAN_DEPTH:
        violations.append(f"depth {val_result.max_depth} > {sbean.MAX_SBEAN_DEPTH}")
    from challenges.contracts import DEFAULT_RESOURCE_LIMITS

    max_ast_nodes = DEFAULT_RESOURCE_LIMITS["max_ast_nodes"]
    if val_result.ast_node_count is not None and val_result.ast_node_count > max_ast_nodes:
        violations.append(f"ast_nodes {val_result.ast_node_count} > {max_ast_nodes}")
    if val_result.stage_count is not None and val_result.stage_count > sbean.MAX_SBEAN_CAPSULE_STAGES:
        violations.append(f"stages {val_result.stage_count} > {sbean.MAX_SBEAN_CAPSULE_STAGES}")

    detail = (
        f"bytes={byte_count}/{sbean.MAX_SBEAN_BYTES}, "
        f"lines={line_count}/{sbean.MAX_SBEAN_LINES}, "
        f"depth={val_result.max_depth}/{sbean.MAX_SBEAN_DEPTH}, "
        f"ast_nodes={val_result.ast_node_count}/{max_ast_nodes}, "
        f"stages={val_result.stage_count}/{sbean.MAX_SBEAN_CAPSULE_STAGES}"
    )
    if violations:
        return ("failed", "sbean_static_resource_caps", "Exceeded limits: " + "; ".join(violations))
    return ("passed", "sbean_static_resource_caps", detail)


def run_sbean_pipeline(
    sbean_input: str | bytes | Path,
    *,
    incumbent_cost: int | None = None,
    replay_lean: bool = True,
    strict_bean: bool = False,
    tile_plan: dict[str, Any] | None = None,
    isolation_policy: Any | None = None,
) -> dict[str, Any]:
    """Execute the full 10-dimension verification pipeline on a `.sbean` submission."""
    from security import sandbox as rtz_sandbox

    if isinstance(sbean_input, Path):
        raw_bytes = sbean_input.read_bytes()
        source_ref = str(sbean_input)
    elif isinstance(sbean_input, bytes):
        raw_bytes = sbean_input
        source_ref = "<bytes>"
    elif isinstance(sbean_input, str):
        raw_bytes = sbean_input.encode("utf-8")
        source_ref = "<string>"
    else:
        raise TypeError(f"Unsupported sbean_input type: {type(sbean_input).__name__}.")

    if type(replay_lean) is not bool:
        raise ValueError(f"replay_lean must be a strict bool (got {type(replay_lean).__name__}).")
    if type(strict_bean) is not bool:
        raise ValueError(f"strict_bean must be a strict bool (got {type(strict_bean).__name__}).")
    if incumbent_cost is not None and (type(incumbent_cost) is not int or incumbent_cost < 0):
        raise ValueError("incumbent_cost must be a non-negative integer or None.")

    # Stage 1 & 2: format, syntax, and structural safety gate via `checkers.bean.sbean`.
    parse_error: str | None = None
    doc: sbean.SBeanDocument | None = None
    try:
        doc = sbean.parse_sbean(raw_bytes)
    except sbean.SBeanError as exc:
        parse_error = str(exc)

    val_result: sbean.SBeanValidationResult | None = None
    val_error: str | None = None
    try:
        val_result = sbean.validate_sbean(raw_bytes)
    except sbean.SBeanError as exc:
        val_error = str(exc)

    canonical_sha = (
        val_result.sha256
        if val_result is not None and val_result.sha256
        else _sha256_bytes(raw_bytes)
    )
    race_id = (
        (doc.header.race if doc is not None else None)
        or (val_result.race if val_result is not None else None)
        or "unknown"
    )
    spec_version = (
        (doc.header.spec_version if doc is not None else None)
        or (val_result.spec_version if val_result is not None else None)
        or 1
    )
    spec_sha256 = _resolve_spec_sha256(race_id, spec_version)

    binding_evidence = (
        f"sbean_sha256={canonical_sha[:16]}... spec_sha256={spec_sha256[:16]}... "
        f"race={race_id} v{spec_version}"
    )

    dims: dict[str, dict[str, str]] = {}

    if parse_error is not None:
        dims["format_and_syntax"] = _dim(
            "failed",
            "format_and_syntax",
            "sbean.parse_sbean",
            binding_evidence,
            parse_error,
        )
    else:
        dims["format_and_syntax"] = _dim(
            "passed",
            "format_and_syntax",
            "sbean.parse_sbean",
            binding_evidence,
            f"Valid .sbean v{doc.header.version} header (kind={doc.header.kind}, race={race_id}).",  # type: ignore[union-attr]
        )

    is_resource_limit_err = (
        val_error is not None
        and any(tok in val_error.lower() for tok in ("exceeds limit", "node count", "depth", "lines", "bytes"))
    )

    if val_result is not None and val_result.valid is True:
        safety_detail = (
            f"Static safety gate passed (bean_lang_checked={val_result.bean_lang_checked}; "
            "no forbidden externs/oracles/assumes/hooks/paths)."
        )
        dims["structural_safety"] = _dim(
            "passed",
            "structural_safety",
            "sbean.validate_sbean",
            binding_evidence,
            safety_detail,
        )
    elif is_resource_limit_err:
        dims["structural_safety"] = _dim(
            "passed",
            "structural_safety",
            "sbean.validate_sbean",
            binding_evidence,
            f"No forbidden construct reported prior to resource cap halt ({val_error}).",
        )
    else:
        dims["structural_safety"] = _dim(
            "failed",
            "structural_safety",
            "sbean.validate_sbean",
            binding_evidence,
            val_error or (val_result.reason if val_result is not None else None) or "Static safety gate rejected submission.",
        )

    # Stage 3: resource boundedness.
    if val_result is not None:
        res_status, res_method, res_detail = _check_resources(raw_bytes, val_result)
    else:
        res_status = "failed"
        res_method = "sbean.validate_sbean"
        res_detail = val_error or "Validation halted on resource limit."
    dims["resource_boundedness"] = _dim(
        res_status,
        "resource_boundedness",
        res_method,
        binding_evidence,
        res_detail,
    )

    # Stages 4–7: race-specific semantic verification (ONLY if format+safety+resources pass!).
    sem_result: SemanticResult | None = None
    if (
        dims["format_and_syntax"]["status"] == "passed"
        and dims["structural_safety"]["status"] == "passed"
        and dims["resource_boundedness"]["status"] == "passed"
    ):
        sem_result = verify_race_semantics(
            race_id,
            raw_bytes,
            replay_lean=replay_lean,
            tile_plan=tile_plan,
            isolation_policy=isolation_policy,
        )
        math_ev = (
            f"theorem={sem_result.theorem} lean={sem_result.lean_version} "
            f"axioms={list(sem_result.axioms)}"
            if sem_result.theorem
            else binding_evidence
        )
        dims["mathematical_correctness"] = _dim(
            sem_result.status,
            "mathematical_correctness",
            f"semantic:{sem_result.parser_mode}" + ("+lean4" if replay_lean and sem_result.replay_receipt else ""),
            math_ev,
            sem_result.detail,
        )
        dims["gradient_correctness"] = _dim(
            sem_result.gradient_status,
            "gradient_correctness",
            f"semantic:{race_id}",
            binding_evidence,
            (
                "No backward pass in this task contract."
                if sem_result.gradient_status == "not_applicable"
                else (
                    "Gradient dQ, dK, dV correctness failed."
                    if sem_result.gradient_status == "failed"
                    else "Gradient correctness unimplemented for this family."
                )
            ),
        )
        dims["numerical_correctness"] = _dim(
            sem_result.numerical_status,
            "numerical_correctness",
            f"semantic:{race_id}",
            math_ev if sem_result.numerical_status == "proved" else binding_evidence,
            sem_result.numerical_detail or "Numerical contract not yet verified.",
        )

        # Cost dimension derived solely from semantic checker / Lean proof.
        if sem_result.math_ok is True and type(sem_result.derived_cost) is int and sem_result.derived_cost >= 0:
            cost_status = "proved" if sem_result.status == "proved" else "passed"
            cost_detail = (
                f"Derived cost = {sem_result.derived_cost} {sem_result.cost_metric or 'units'}"
            )
            if incumbent_cost is not None:
                if sem_result.derived_cost < incumbent_cost:
                    pct = round(100.0 * (1.0 - sem_result.derived_cost / incumbent_cost), 4)
                    cost_detail += f" (strict reduction vs incumbent {incumbent_cost}: -{pct}%)."
                elif sem_result.derived_cost == incumbent_cost:
                    cost_detail += f" (tie with incumbent {incumbent_cost}; ties preserve earlier entry)."
                else:
                    cost_detail += f" (higher than incumbent {incumbent_cost}; no record)."
            dims["computational_cost_correctness"] = _dim(
                cost_status,
                "computational_cost_correctness",
                "lean4_kernel" if cost_status == "proved" else "python_reference",
                f"cost={sem_result.derived_cost} metric={sem_result.cost_metric}",
                cost_detail,
            )
        else:
            cost_status = "unimplemented" if sem_result.status == "unimplemented" else "failed"
            dims["computational_cost_correctness"] = _dim(
                cost_status,
                "computational_cost_correctness",
                f"semantic:{race_id}",
                binding_evidence,
                "Cannot certify work metric without passing semantic verification.",
            )
    else:
        blocked_reason = "Skipped because format, safety, or resource gate failed."
        dims["mathematical_correctness"] = _dim(
            "failed", "mathematical_correctness", "pipeline_gate", binding_evidence, blocked_reason
        )
        dims["gradient_correctness"] = _dim(
            "failed", "gradient_correctness", "pipeline_gate", binding_evidence, blocked_reason
        )
        dims["numerical_correctness"] = _dim(
            "failed", "numerical_correctness", "pipeline_gate", binding_evidence, blocked_reason
        )
        dims["computational_cost_correctness"] = _dim(
            "failed", "computational_cost_correctness", "pipeline_gate", binding_evidence, blocked_reason
        )

    # Stage 8: compiler and lowering correctness (Bean strict v4.36.0 when requested).
    strict_iso_receipt: dict[str, Any] | None = None
    if strict_bean and doc is not None and val_result is not None and val_result.valid is True:
        try:
            strict_res = sbean.verify_sbean_strict(doc, isolation_policy=isolation_policy)
            strict_iso_receipt = strict_res.get("isolation_receipt")
            strict_status = strict_res.get("status")
            if strict_status == "verified" and strict_res.get("translation_verified") is True:
                thm = strict_res.get("theorem_name") or "strict_v1"
                axioms = strict_res.get("axioms") or []
                lean_ver = strict_res.get("observed_lean_version") or "leanprover/lean4:v4.36.0"
                dims["compiler_and_lowering_correctness"] = _dim(
                    "proved",
                    "compiler_and_lowering_correctness",
                    "bean_strict_v4.36.0",
                    f"{binding_evidence} theorem={thm} axioms={axioms} lean={lean_ver}",
                    f"Bean strict_v1 translation verified ({thm}, {lean_ver}; lowering soundness only, separate from task-contract proof).",
                )
            elif strict_status == "failed":
                dims["compiler_and_lowering_correctness"] = _dim(
                    "failed",
                    "compiler_and_lowering_correctness",
                    "bean_strict_v4.36.0",
                    binding_evidence,
                    str(strict_res.get("reason", "Bean strict translation verification failed.")),
                )
            else:
                dims["compiler_and_lowering_correctness"] = _dim(
                    "unavailable",
                    "compiler_and_lowering_correctness",
                    "bean_strict_v4.36.0",
                    binding_evidence,
                    str(strict_res.get("reason", "Bean strict Lean v4.36.0 verifier unavailable.")),
                )
        except Exception as exc:
            dims["compiler_and_lowering_correctness"] = _dim(
                "unavailable",
                "compiler_and_lowering_correctness",
                "bean_strict_v4.36.0",
                binding_evidence,
                f"Bean strict check unavailable (fail-closed): {exc}",
            )
    else:
        dims["compiler_and_lowering_correctness"] = _dim(
            "unavailable",
            "compiler_and_lowering_correctness",
            "bean_strict_v4.36.0",
            binding_evidence,
            "Bean strict lowering check requires BEAN_LEAN_DIR and Lean v4.36.0 (host has Lean 4.14.0).",
        )

    # Stages 9 & 10: strictly pending until measured on isolated GPU & replicated independently!
    dims["empirical_performance"] = _dim(
        "pending",
        "empirical_performance",
        "paired_gpu_benchmark",
        "unmeasured",
        "GPU benchmark pending; proof never implies runtime speedup.",
    )
    dims["independent_reproduction"] = _dim(
        "pending",
        "independent_reproduction",
        "second_operator_replication",
        "unreproduced",
        "Independent reproduction pending.",
    )

    derived_cost = (
        sem_result.derived_cost
        if (
            sem_result is not None
            and sem_result.math_ok is True
            and type(sem_result.derived_cost) is int
            and sem_result.derived_cost >= 0
        )
        else None
    )
    strict_reduction: bool | None = None
    savings_pct: float | None = None
    if derived_cost is not None and incumbent_cost is not None:
        strict_reduction = derived_cost < incumbent_cost
        if incumbent_cost > 0:
            savings_pct = round(100.0 * (1.0 - derived_cost / incumbent_cost), 4)

    core_ok = (
        dims["format_and_syntax"]["status"] in _PASS_OR_PROVED
        and dims["structural_safety"]["status"] in _PASS_OR_PROVED
        and dims["resource_boundedness"]["status"] in _PASS_OR_PROVED
        and dims["mathematical_correctness"]["status"] in _PASS_OR_PROVED
        and dims["computational_cost_correctness"]["status"] in _PASS_OR_PROVED
        and dims["gradient_correctness"]["status"] in _REQUIRED_FOR_RECORD
        and dims["numerical_correctness"]["status"] in _REQUIRED_FOR_RECORD
    )
    eligible_for_record = bool(
        core_ok
        and (doc is None or doc.header.kind != "opt")
        and derived_cost is not None
        and (strict_reduction is True if incumbent_cost is not None else True)
    )

    if eligible_for_record:
        pipeline_status = "eligible_for_record"
    elif core_ok and incumbent_cost is not None and strict_reduction is False:
        pipeline_status = "proved_no_strict_reduction"
    elif any(dims[k]["status"] == "unimplemented" for k in ("mathematical_correctness", "gradient_correctness")):
        if dims["mathematical_correctness"]["status"] == "failed" or dims["gradient_correctness"]["status"] == "failed":
            pipeline_status = "rejected"
        else:
            pipeline_status = "incomplete"
    else:
        pipeline_status = "rejected"

    ordered_dimensions = {key: dims[key] for key in TEN_DIMENSIONS}
    iso_receipt = (
        (sem_result.isolation_receipt if sem_result is not None else None)
        or strict_iso_receipt
        or rtz_sandbox.evaluate_isolation_policy(isolation_policy).to_dict()
    )

    return {
        "pipeline_version": PIPELINE_RECEIPT_VERSION,
        "source_ref": source_ref,
        "race_id": race_id,
        "spec_version": spec_version,
        "canonical_sbean_sha256": canonical_sha,
        "spec_sha256": spec_sha256,
        "status": pipeline_status,
        "eligible_for_record": eligible_for_record,
        "eligibility_note": (
            "Record eligibility covers formally proved work reduction only; "
            "it does NOT establish GPU speedup or independent reproduction."
        ),
        "cost_metric": sem_result.cost_metric if sem_result is not None else None,
        "derived_cost": derived_cost,
        "incumbent_cost": incumbent_cost,
        "strict_reduction": strict_reduction,
        "savings_pct": savings_pct,
        "dimensions": ordered_dimensions,
        "unproved_obligations": list(sem_result.unproved_obligations) if sem_result is not None else [],
        "parser_mode": sem_result.parser_mode if sem_result is not None else "none",
        "replay_receipt": sem_result.replay_receipt if sem_result is not None else None,
        "isolation_receipt": iso_receipt,
    }


def emit_pipeline_receipt(
    result: dict[str, Any],
    *,
    timestamp_utc: str | None = None,
    signing_key_ref: str | None = None,
    signer: Callable[[bytes], dict[str, Any]] | dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Produce a canonical content-addressed receipt compatible with `transparency/`.

    Optional `signer` may be either:
    - a callable `(payload_bytes: bytes) -> signature_block_dict`, or
    - a dict referencing external key files (`algorithm`, `private_key_path`,
      `key_id`, and for `hybrid-ed25519-ml-dsa-65`: `pq_private_key_path`,
      `pq_key_id`). Zero keys are ever embedded or hardcoded here.
    """
    ts = timestamp_utc or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    body: dict[str, Any] = {
        "receipt_version": PIPELINE_RECEIPT_VERSION,
        "race_id": result["race_id"],
        "spec_version": result["spec_version"],
        "canonical_sbean_sha256": result["canonical_sbean_sha256"],
        "spec_sha256": result["spec_sha256"],
        "status": result["status"],
        "eligible_for_record": result["eligible_for_record"],
        "eligibility_note": result["eligibility_note"],
        "cost_metric": result["cost_metric"],
        "derived_cost": result["derived_cost"],
        "incumbent_cost": result["incumbent_cost"],
        "strict_reduction": result["strict_reduction"],
        "savings_pct": result["savings_pct"],
        "dimensions": result["dimensions"],
        "unproved_obligations": result["unproved_obligations"],
        "signing_key_ref": signing_key_ref,
        "timestamp_utc": ts,
    }
    content_sha256 = _sha256_bytes(_canonical_json(body).encode("utf-8"))
    receipt = dict(body)
    receipt["content_sha256"] = content_sha256

    if callable(signer):
        payload = b"rtz-receipt-v1\n" + _canonical_json(receipt).encode("utf-8")
        receipt["signature"] = signer(payload)
    elif isinstance(signer, dict):
        from transparency import signing as t_signing  # local import keeps checkers decoupled

        signed = t_signing.sign_receipt(
            receipt,
            Path(signer["private_key_path"]),
            str(signer["key_id"]),
            algorithm=str(signer.get("algorithm", t_signing.ALG_ED25519)),
            pq_private_key_path=(
                Path(signer["pq_private_key_path"])
                if signer.get("pq_private_key_path") is not None
                else None
            ),
            pq_key_id=(
                str(signer["pq_key_id"]) if signer.get("pq_key_id") is not None else None
            ),
        )
        receipt = signed

    return receipt
