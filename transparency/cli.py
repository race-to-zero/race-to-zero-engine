#!/usr/bin/env python3
# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Public `rtz` CLI for independently verifying Race to Zero discoveries.

Entry point: `rtz = "transparency.cli:main"` or `python3 -m transparency.cli`.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from checkers.bean import sbean
from checkers.bean import convert as sbean_convert
from checkers import pipeline as sbean_pipeline
from checkers import replay as lean_replay
from tools import scoring

from . import BENCHMARK_INTEGRITY_DISCLAIMER, TRANSPARENCY_ORIGIN
from .cas import (
    CASError,
    CASTamperError,
    ContentStore,
    canonical_json_bytes,
    parse_strict_json_bytes,
    sha256_bytes,
    validate_discovery_id,
)
from .checkpoint import (
    detect_history_rewrite,
    verify_checkpoint,
)
from .log import (
    EMPTY_TREE_ROOT,
    ZERO_HASH,
    compute_inclusion_proof,
    event_leaf_bytes,
    events_merkle_root,
    load_log_events,
    verify_hash_chain,
    verify_inclusion_proof,
)
from .signing import (
    BENCHMARK_RECEIPT_VERSION,
    VERIFICATION_RECEIPT_VERSION,
    SigningError,
    detect_supported_algorithms,
    load_keyring,
    verify_receipt_signature,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LEDGER = REPO_ROOT / "events" / "ledger.jsonl"
DEFAULT_OBJECTS_ROOT = REPO_ROOT / "transparency"
DEFAULT_KEYRING = REPO_ROOT / "transparency" / "keys" / "keyring.json"
DEFAULT_CHECKPOINT = REPO_ROOT / "transparency" / "checkpoints" / "latest.checkpoint"

ALLOWED_LEAN_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})


def _emit(data: dict[str, Any], as_json: bool) -> None:
    if as_json:
        print(json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False))
        return
    _print_human(data)


def _print_human(data: dict[str, Any], indent: int = 0) -> None:
    pad = "  " * indent
    for key, val in data.items():
        if isinstance(val, dict):
            print(f"{pad}{key}:")
            _print_human(val, indent + 1)
        elif isinstance(val, list):
            if not val:
                print(f"{pad}{key}: []")
            else:
                print(f"{pad}{key}:")
                for item in val:
                    if isinstance(item, dict):
                        print(f"{pad}  -")
                        _print_human(item, indent + 2)
                    else:
                        print(f"{pad}  - {item}")
        else:
            print(f"{pad}{key}: {val}")


def _gh_attestation_command(source_ref: str | None, source_sha256: str) -> str:
    target = source_ref if source_ref else f"sha256:{source_sha256}"
    return (
        f"gh attestation verify {target} "
        f"--repo race-to-zero/race-to-zero-engine"
    )


def _verify_discovery(args: argparse.Namespace) -> int:
    try:
        target_id = validate_discovery_id(args.discovery_id)
    except CASError as exc:
        _emit({"command": "verify", "status": "error", "error": str(exc)}, args.json)
        return 1

    ledger_path = Path(args.ledger)
    store = ContentStore(Path(args.objects))
    keyring_path = Path(args.keyring)
    checkpoint_path = Path(args.checkpoint)

    try:
        events = load_log_events(ledger_path)
    except Exception as exc:
        _emit({"command": "verify", "discovery_id": target_id, "status": "error", "error": str(exc)}, args.json)
        return 1

    ok_chain, chain_errors = verify_hash_chain(events)
    if not ok_chain:
        _emit({
            "command": "verify",
            "discovery_id": target_id,
            "status": "failed",
            "error": "Transparency log hash chain failed verification.",
            "chain_errors": chain_errors,
        }, args.json)
        return 1

    try:
        keyring = load_keyring(keyring_path)
    except Exception as exc:
        _emit({"command": "verify", "discovery_id": target_id, "status": "error", "error": str(exc)}, args.json)
        return 1

    cp_errors: list[str] = []
    checkpoint_obj = None
    if checkpoint_path.is_file():
        cp_text = checkpoint_path.read_text(encoding="utf-8")
        require_sig = len(events) > 0
        ok_cp, checkpoint_obj, cp_errs = verify_checkpoint(
            cp_text, keyring=keyring, require_signature=require_sig
        )
        if not ok_cp:
            cp_errors.extend(cp_errs)
        elif checkpoint_obj is not None:
            if checkpoint_obj.tree_size > len(events):
                cp_errors.append(
                    f"Checkpoint tree_size={checkpoint_obj.tree_size} exceeds ledger length={len(events)}."
                )
            else:
                prefix_root = events_merkle_root(events[: checkpoint_obj.tree_size])
                if prefix_root != checkpoint_obj.root_hash_hex:
                    cp_errors.append("Checkpoint Merkle root does not match ledger prefix.")

    # Locate original discovery event plus any linked corrections or revocations.
    disc_index: int | None = None
    disc_event: dict[str, Any] | None = None
    corrections: list[dict[str, Any]] = []
    revocations: list[dict[str, Any]] = []

    for idx, ev in enumerate(events):
        if ev["discovery_id"] == target_id and ev["event_type"] == "discovery":
            if disc_event is None:
                disc_index = idx
                disc_event = ev
        payload = ev.get("payload", {})
        if ev["event_type"] == "correction" and payload.get("corrects_discovery_id") == target_id:
            corrections.append({
                "discovery_id": ev["discovery_id"],
                "seq": ev["seq"],
                "event_sha256": ev["event_sha256"],
                "content_sha256": ev["content_sha256"],
                "timestamp_utc": ev["timestamp_utc"],
                "reason": payload.get("reason"),
            })
        if ev["event_type"] == "revocation" and payload.get("revokes_discovery_id") == target_id:
            revocations.append({
                "discovery_id": ev["discovery_id"],
                "seq": ev["seq"],
                "event_sha256": ev["event_sha256"],
                "content_sha256": ev["content_sha256"],
                "timestamp_utc": ev["timestamp_utc"],
                "reason": payload.get("reason"),
            })

    if disc_event is None or disc_index is None:
        _emit({
            "command": "verify",
            "discovery_id": target_id,
            "status": "not_found",
            "error": f"No discovery event found for {target_id} in {ledger_path}.",
        }, args.json)
        return 1

    # Dimension 2: artifact integrity (CAS + Merkle inclusion).
    artifact_errors: list[str] = list(cp_errors)
    record: dict[str, Any] | None = None
    try:
        record = store.get_json(disc_event["content_sha256"])
    except (FileNotFoundError, CASTamperError, CASError) as exc:
        artifact_errors.append(f"Discovery record integrity failed: {exc}")

    merkle_verified = False
    if checkpoint_obj is not None and disc_index < checkpoint_obj.tree_size and not cp_errors:
        leaves = [event_leaf_bytes(ev) for ev in events[: checkpoint_obj.tree_size]]
        proof = compute_inclusion_proof(leaves, disc_index)
        merkle_verified = verify_inclusion_proof(
            leaves[disc_index],
            disc_index,
            checkpoint_obj.tree_size,
            proof,
            checkpoint_obj.root_hash_hex,
        )
        if not merkle_verified:
            artifact_errors.append("Merkle inclusion proof failed against checkpoint root.")
    elif checkpoint_obj is not None and disc_index >= checkpoint_obj.tree_size:
        artifact_errors.append(
            f"Discovery event index {disc_index} is beyond checkpoint tree_size {checkpoint_obj.tree_size}."
        )

    source_digest = ""
    source_ref: str | None = None
    source_obj: Any = None
    if record is not None:
        src = record.get("source", {})
        source_digest = str(src.get("source_sha256", ""))
        source_ref = src.get("source_ref")
        if source_digest and store.exists(source_digest):
            try:
                source_obj = store.get_json(source_digest)
            except (CASTamperError, CASError) as exc:
                artifact_errors.append(f"Source object integrity failed: {exc}")
        elif args.replay_lean:
            artifact_errors.append(f"Source object missing in CAS for Lean replay: {source_digest}")

    # Load verification receipt if present in CAS.
    proof_receipt: dict[str, Any] | None = None
    proof_meta = record.get("proof") if record is not None else None
    if isinstance(proof_meta, dict) and proof_meta.get("receipt_sha256"):
        try:
            proof_receipt = store.get_json(proof_meta["receipt_sha256"])
        except (FileNotFoundError, CASTamperError, CASError) as exc:
            artifact_errors.append(f"Verification receipt integrity failed: {exc}")

    # Load benchmark receipts if present in CAS.
    bench_receipts: list[dict[str, Any]] = []
    if record is not None:
        for bmeta in record.get("benchmarks", []):
            try:
                bench_receipts.append(store.get_json(bmeta["receipt_sha256"]))
            except (FileNotFoundError, CASTamperError, CASError) as exc:
                artifact_errors.append(f"Benchmark receipt integrity failed: {exc}")

    artifact_dim = {
        "status": "passed" if not artifact_errors else "failed",
        "content_sha256": disc_event["content_sha256"],
        "source_sha256": source_digest or None,
        "merkle_inclusion_verified": merkle_verified,
        "errors": artifact_errors,
    }

    # Dimension 1: mathematical correctness (kept separate from provenance & GPU!).
    math_errors: list[str] = []
    math_status = "unverified"
    replayed_cost: int | None = None
    replayed_theorem: str | None = None
    replayed_axioms: list[str] = []

    if proof_receipt is not None:
        if proof_receipt.get("receipt_version") != VERIFICATION_RECEIPT_VERSION:
            math_errors.append("Unexpected verification receipt version.")
        elif proof_receipt.get("accepted") is not True:
            math_errors.append("Verification receipt records accepted=false.")
        else:
            axioms = proof_receipt.get("axioms", [])
            bad_axioms = [a for a in axioms if a not in ALLOWED_LEAN_AXIOMS]
            if bad_axioms:
                math_errors.append(f"Disallowed axioms in verification receipt: {bad_axioms}.")
            else:
                math_status = "receipt_present"
                replayed_cost = proof_receipt.get("cost")
                replayed_theorem = proof_receipt.get("theorem")
                replayed_axioms = sorted(set(axioms))

    if args.replay_lean:
        if record is None or record.get("source", {}).get("source_kind") != "json_plan":
            math_errors.append("Lean replay currently supports source_kind='json_plan' only.")
            math_status = "failed"
        elif source_obj is None:
            math_errors.append("Cannot replay in Lean: source JSON plan missing from CAS.")
            math_status = "failed"
        else:
            replay_result = lean_replay.verify_payload_bytes(canonical_json_bytes(source_obj))
            if not replay_result.get("accepted"):
                math_errors.append(f"Lean 4 replay rejected plan: {replay_result.get('error')}")
                math_status = "failed"
            else:
                r_axioms = replay_result.get("axioms", [])
                bad_r_axioms = [a for a in r_axioms if a not in ALLOWED_LEAN_AXIOMS]
                if bad_r_axioms:
                    math_errors.append(f"Lean 4 replay reported disallowed axioms: {bad_r_axioms}.")
                    math_status = "failed"
                elif proof_receipt is not None and proof_receipt.get("cost") != replay_result.get("cost"):
                    math_errors.append(
                        f"Lean 4 replay cost {replay_result.get('cost')} disagrees with receipt cost "
                        f"{proof_receipt.get('cost')}."
                    )
                    math_status = "failed"
                elif proof_receipt is not None and proof_receipt.get("theorem") != replay_result.get("theorem"):
                    math_errors.append(
                        f"Lean 4 replay theorem {replay_result.get('theorem')!r} disagrees with receipt "
                        f"theorem {proof_receipt.get('theorem')!r}."
                    )
                    math_status = "failed"
                else:
                    math_status = "verified_lean4_replay"
                    replayed_cost = replay_result.get("cost")
                    replayed_theorem = replay_result.get("theorem")
                    replayed_axioms = sorted(set(r_axioms))
    elif math_errors:
        math_status = "failed"

    math_dim = {
        "status": math_status,
        "cost": replayed_cost,
        "theorem": replayed_theorem,
        "axioms": replayed_axioms,
        "replayed_locally": bool(args.replay_lean),
        "errors": math_errors,
    }

    # Dimension 3: provenance (Ed25519 signatures + active unrevoked keys + role binding).
    prov_errors: list[str] = []
    verifier_sig_ok = False
    if proof_receipt is not None:
        ok_sig, sig_err = verify_receipt_signature(proof_receipt, keyring, "verifier")
        verifier_sig_ok = ok_sig
        if not ok_sig:
            prov_errors.append(f"Verification receipt signature invalid: {sig_err}")
    else:
        prov_errors.append("No signed verification receipt present.")

    bench_sig_results: list[dict[str, Any]] = []
    for idx, brec in enumerate(bench_receipts):
        if brec.get("receipt_version") != BENCHMARK_RECEIPT_VERSION:
            prov_errors.append(f"Benchmark receipt[{idx}] has unexpected version.")
            bench_sig_results.append({"index": idx, "valid": False, "error": "bad version"})
            continue
        ok_bsig, bsig_err = verify_receipt_signature(brec, keyring, "benchmark_operator")
        bench_sig_results.append({"index": idx, "valid": ok_bsig, "error": bsig_err})
        if not ok_bsig:
            prov_errors.append(f"Benchmark receipt[{idx}] signature invalid: {bsig_err}")

    provenance_dim = {
        "status": "passed" if not prov_errors else "failed",
        "verifier_signature_valid": verifier_sig_ok,
        "verifier_signature_algorithm": (
            proof_receipt.get("signature", {}).get("algorithm")
            if isinstance(proof_receipt, dict) and isinstance(proof_receipt.get("signature"), dict)
            else None
        ),
        "benchmark_signatures": bench_sig_results,
        "host_supported_algorithms": detect_supported_algorithms(),
        "gh_attestation_verify": _gh_attestation_command(source_ref, source_digest or ("0" * 64)),
        "errors": prov_errors,
    }

    # Dimension 4: empirical GPU performance (never inferred from proof or signature!).
    if not bench_receipts:
        gpu_dim: dict[str, Any] = {
            "status": "not_measured",
            "evidence_level": "T0",
            "evidence_label": "T0 — Unmeasured (GPU pending)",
            "authenticated_report_note": (
                "No GPU measurement attached. Authenticated measurement reports prove "
                "signature and payload integrity only — never independent proof that the "
                "measurement actually occurred or reached T1–T3 reproduction."
            ),
            "reports": [],
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        }
    else:
        reports = []
        for brec in bench_receipts:
            reports.append({
                "status": brec.get("status"),
                "operator_id": brec.get("operator_id"),
                "hardware_class": brec.get("hardware_class"),
                "precision": brec.get("precision"),
                "includes_backward": brec.get("includes_backward"),
                "metrics": brec.get("metrics"),
                "disclaimer": brec.get("disclaimer"),
            })
        has_exact_disclaimer = all(
            brec.get("disclaimer") == BENCHMARK_INTEGRITY_DISCLAIMER for brec in bench_receipts
        )
        gpu_dim = {
            "status": "reported" if has_exact_disclaimer else "invalid_disclaimer",
            "evidence_level": "T0",
            "evidence_label": (
                "T0 — Authenticated report only (not independently reproduced; use `rtz verify-bench` for T0–T3 evaluation)"
            ),
            "authenticated_report_note": (
                "Authenticated measurement integrity proves signature and payload integrity only — "
                "never independent proof that the measurement actually occurred or reached T1–T3 reproduction."
            ),
            "reports": reports,
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        }

    is_revoked = len(revocations) > 0
    overall_ok = (
        not is_revoked
        and artifact_dim["status"] == "passed"
        and provenance_dim["status"] == "passed"
        and math_dim["status"] in ("verified_lean4_replay", "receipt_present")
        and gpu_dim["status"] != "invalid_disclaimer"
    )
    if is_revoked:
        overall_status = "revoked"
    elif overall_ok:
        overall_status = "verified"
    else:
        overall_status = "failed"

    out = {
        "command": "verify",
        "discovery_id": target_id,
        "status": overall_status,
        "revoked": is_revoked,
        "dimensions": {
            "mathematical_correctness": math_dim,
            "artifact_integrity": artifact_dim,
            "provenance": provenance_dim,
            "empirical_gpu_performance": gpu_dim,
        },
        "corrections": corrections,
        "revocations": revocations,
    }
    _emit(out, args.json)
    return 0 if overall_ok else 1


def _log_verify(args: argparse.Namespace) -> int:
    ledger_path = Path(args.ledger)
    checkpoint_path = Path(args.checkpoint)
    keyring_path = Path(args.keyring)

    try:
        events = load_log_events(ledger_path)
    except Exception as exc:
        _emit({"command": "log verify", "status": "failed", "error": str(exc)}, args.json)
        return 1

    ok_chain, chain_errors = verify_hash_chain(events)
    if not ok_chain:
        _emit({
            "command": "log verify",
            "status": "failed",
            "tree_size": len(events),
            "errors": chain_errors,
        }, args.json)
        return 1

    root = events_merkle_root(events)
    head = events[-1]["event_sha256"] if events else ZERO_HASH

    try:
        keyring = load_keyring(keyring_path)
    except Exception as exc:
        _emit({"command": "log verify", "status": "failed", "error": str(exc)}, args.json)
        return 1

    cp_text = checkpoint_path.read_text(encoding="utf-8") if checkpoint_path.is_file() else None
    if cp_text is None:
        _emit({
            "command": "log verify",
            "status": "failed",
            "error": f"Checkpoint file not found: {checkpoint_path}",
        }, args.json)
        return 1

    is_empty_genesis = len(events) == 0
    ok_cp, cp, cp_errors = verify_checkpoint(
        cp_text,
        keyring=keyring,
        require_signature=not is_empty_genesis,
    )
    errors = list(cp_errors)
    if cp is not None:
        if cp.tree_size != len(events):
            errors.append(
                f"Checkpoint tree_size={cp.tree_size} does not match ledger length={len(events)}."
            )
        if cp.root_hash_hex != root:
            errors.append(f"Checkpoint root {cp.root_hash_hex} != computed Merkle root {root}.")
        if cp.head_event_sha256 != head:
            errors.append(f"Checkpoint head {cp.head_event_sha256} != ledger head {head}.")

    if errors:
        _emit({
            "command": "log verify",
            "status": "failed",
            "origin": TRANSPARENCY_ORIGIN,
            "tree_size": len(events),
            "merkle_root": root,
            "head_event_sha256": head,
            "errors": errors,
        }, args.json)
        return 1

    if is_empty_genesis and cp is not None and not cp.signatures:
        status_label = "GENESIS (unsigned — awaiting founder offline key provisioning)"
    else:
        status_label = "verified"

    _emit({
        "command": "log verify",
        "status": status_label,
        "origin": TRANSPARENCY_ORIGIN,
        "tree_size": len(events),
        "merkle_root": root,
        "empty_tree_root_match": (root == EMPTY_TREE_ROOT) if is_empty_genesis else None,
        "head_event_sha256": head,
        "keyring_status": keyring.get("status", "configured"),
        "keyring_key_count": len(keyring.get("keys", [])),
        "recommended_algorithm": keyring.get("recommended_algorithm"),
        "host_supported_algorithms": detect_supported_algorithms(),
    }, args.json)
    return 0


def _reconstruct(args: argparse.Namespace) -> int:
    ledger_path = Path(args.ledger)
    try:
        events = load_log_events(ledger_path)
    except Exception as exc:
        _emit({"command": "reconstruct", "status": "failed", "error": str(exc)}, args.json)
        return 1

    ok_chain, chain_errors = verify_hash_chain(events)
    if not ok_chain:
        _emit({
            "command": "reconstruct",
            "status": "failed",
            "errors": chain_errors,
        }, args.json)
        return 1

    scoring_events: list[dict[str, Any]] = []
    for ev in events:
        payload = ev.get("payload", {})
        if isinstance(payload.get("scoring_event"), dict):
            scoring_events.append(payload["scoring_event"])

    try:
        result = scoring.replay_events(scoring_events)
    except scoring.ScoringError as exc:
        _emit({"command": "reconstruct", "status": "failed", "error": str(exc)}, args.json)
        return 1

    incumbents = {
        f"{race_id}:v{spec_version}": entry
        for (race_id, spec_version), entry in sorted(result.incumbents.items())
    }
    projection = {
        "entries": result.entries,
        "incumbents": incumbents,
        "contributors": result.contributors,
        "awards": result.awards,
        "corrections": result.corrections,
        "gpu_timings": result.gpu_timings,
        "revoked_entries": sorted(result.revoked_entries),
        "revoked_jobs": sorted(result.revoked_jobs),
    }
    projection_sha256 = sha256_bytes(canonical_json_bytes(projection))

    snapshot_match: bool | None = None
    snapshot_mismatches: list[str] = []
    if args.verify_snapshot is not None:
        snap_path = Path(args.verify_snapshot)
        try:
            snap = parse_strict_json_bytes(snap_path.read_bytes())
        except Exception as exc:
            _emit({"command": "reconstruct", "status": "failed", "error": str(exc)}, args.json)
            return 1
        for field in ("entries", "contributors", "corrections", "gpu_timings"):
            if field in snap and snap[field] != projection[field]:
                snapshot_mismatches.append(f"Snapshot field '{field}' differs from reconstructed state.")
        snapshot_match = len(snapshot_mismatches) == 0

    ok = snapshot_match is not False
    _emit({
        "command": "reconstruct",
        "status": "ok" if ok else "mismatch",
        "tree_size": len(events),
        "merkle_root": events_merkle_root(events),
        "scoring_events_replayed": len(scoring_events),
        "projection_sha256": projection_sha256,
        "snapshot_match": snapshot_match,
        "snapshot_mismatches": snapshot_mismatches,
        "projection": projection,
    }, args.json)
    return 0 if ok else 1


def _checkpoint_verify(args: argparse.Namespace) -> int:
    try:
        old_text = Path(args.old).read_text(encoding="utf-8")
        new_text = Path(args.new).read_text(encoding="utf-8")
        keyring = load_keyring(Path(args.keyring))
        events = load_log_events(Path(args.ledger)) if args.ledger else None
    except Exception as exc:
        _emit({"command": "checkpoint verify", "status": "failed", "error": str(exc)}, args.json)
        return 1

    ok, errors = detect_history_rewrite(
        old_text,
        new_text,
        events=events,
        keyring=keyring,
        require_signature=not args.allow_unsigned,
    )
    _emit({
        "command": "checkpoint verify",
        "status": "passed" if ok else "failed",
        "errors": errors,
    }, args.json)
    return 0 if ok else 1


def _sbean_check(args: argparse.Namespace) -> int:
    path = Path(args.file)
    try:
        raw = path.read_bytes()
    except OSError as exc:
        _emit({"command": "sbean check", "status": "error", "error": str(exc)}, args.json)
        return 1

    result = sbean.validate_sbean(raw)
    payload = {
        "command": "sbean check",
        "file": str(path),
        "accepted": result.valid,
        "kind": result.kind,
        "sha256": result.sha256,
        "proof_verified": result.proof_verified,
        "compilation_is_proof": result.compilation_is_proof,
        "reason": result.reason,
        "note": "Static .sbean safety validation only; NOT a formal Lean proof.",
    }
    _emit(payload, args.json)
    return 0 if result.valid else 1


_STATUS_SYMBOL: dict[str, str] = {
    "passed": "✓",
    "proved": "✓",
    "failed": "✗",
    "pending": "○",
    "unavailable": "○",
    "unimplemented": "○",
    "not_applicable": "—",
}


def _verify_sbean_cmd(args: argparse.Namespace) -> int:
    path = Path(args.file)
    if not path.is_file():
        _emit({"command": "verify-sbean", "status": "error", "error": f"File not found: {path}"}, args.json)
        return 1

    try:
        result = sbean_pipeline.run_sbean_pipeline(
            path,
            incumbent_cost=args.incumbent_cost,
            replay_lean=bool(args.replay_lean),
            strict_bean=bool(args.strict_bean),
        )
    except Exception as exc:
        _emit({"command": "verify-sbean", "status": "error", "error": str(exc)}, args.json)
        return 1

    has_failure = any(
        dim["status"] == "failed" for dim in result["dimensions"].values()
    )
    ok = (not has_failure) and result["status"] != "rejected"

    if args.json:
        _emit(result, True)
    else:
        print(f"Race: {result['race_id']} v{result['spec_version']} ({result['source_ref']})")
        print(f"sbean_sha256: {result['canonical_sbean_sha256']}")
        print(f"spec_sha256:  {result['spec_sha256']}")
        if result["derived_cost"] is not None:
            line = f"Derived cost: {result['derived_cost']} {result['cost_metric'] or ''}".strip()
            if result["incumbent_cost"] is not None:
                line += f" (incumbent: {result['incumbent_cost']}"
                if result["savings_pct"] is not None:
                    line += f", reduction: {result['savings_pct']}%"
                line += ")"
            print(line)
        print(f"Pipeline status: {result['status']}")
        print(f"Eligible for record: {result['eligible_for_record']}")
        print(f"Note: {result['eligibility_note']}")
        print("Verification dimensions:")
        for key in sbean_pipeline.TEN_DIMENSIONS:
            dim = result["dimensions"][key]
            sym = _STATUS_SYMBOL.get(dim["status"], "○")
            print(f"  {sym} {dim['label']} {dim['status']}: {dim['detail']}")
        if result["unproved_obligations"]:
            print("Unproved obligations:")
            for ob in result["unproved_obligations"]:
                print(f"  - {ob}")

    return 0 if ok else 1


def _load_worker_policy_opt(policy_path: str | None) -> Any:
    from worker.policy import build_default_policy, load_worker_policy

    if policy_path:
        return load_worker_policy(Path(policy_path))
    return build_default_policy()


def _verify_dispatch(args: argparse.Namespace) -> int:
    # Preserve discovery-ID verification whenever a positional RTZ-... ID is passed
    # without --bundle, --time, or --targets (including `rtz verify RTZ-000184 --offline`).
    is_rtz_id = isinstance(args.discovery_id, str) and args.discovery_id.startswith("RTZ-")
    if (
        args.discovery_id is not None
        and args.bundle is None
        and args.time is None
        and not args.targets
        and (is_rtz_id or (not args.strict_bean and args.snapshot is None and not args.offline))
    ):
        return _verify_discovery(args)
    return _verify_worker_cmd(args)


def _verify_worker_cmd(args: argparse.Namespace) -> int:
    from worker.policy import WorkerPolicyError
    from worker.session import parse_duration, run_verify_session

    try:
        policy = _load_worker_policy_opt(args.policy)
        time_budget_s = parse_duration(args.time) if args.time is not None else None
        targets: list[str] = list(args.targets or [])
        if args.discovery_id is not None:
            targets.insert(0, args.discovery_id)
        report = run_verify_session(
            policy=policy,
            bundle_path=args.bundle,
            targets=targets or None,
            time_budget_seconds=time_budget_s,
            replay_lean=bool(args.replay_lean),
            strict_bean=bool(args.strict_bean),
            keyring_path=args.keyring if args.bundle is not None else None,
            snapshot_path=args.snapshot,
            state_dir=args.state_dir,
            offline=bool(args.offline) or True,
        )
    except (WorkerPolicyError, ValueError, FileNotFoundError) as exc:
        _emit({"command": "verify", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit(report, args.json)
    return 0 if report.get("status") in ("passed", "incomplete") else 1


def _discover_cmd(args: argparse.Namespace) -> int:
    from worker.policy import WorkerPolicyError
    from worker.session import parse_duration, run_discover_session

    try:
        policy = _load_worker_policy_opt(args.policy)
        time_budget_s = parse_duration(args.time) if args.time is not None else None
        report = run_discover_session(
            policy=policy,
            race_id=args.race,
            time_budget_seconds=time_budget_s,
            budget_iters=args.budget_iters,
            snapshot_path=args.snapshot,
            state_dir=args.state_dir,
            out_dir=args.out_dir,
            offline=bool(args.offline) or True,
            seed=args.seed,
        )
    except (WorkerPolicyError, ValueError, FileNotFoundError) as exc:
        _emit({"command": "discover", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit(report, args.json)
    return 0 if report.get("status") in ("completed", "halted") else 1


def _benchmark_cmd(args: argparse.Namespace) -> int:
    from worker.policy import WorkerPolicyError
    from worker.session import parse_duration, run_benchmark_session

    try:
        policy = _load_worker_policy_opt(args.policy)
        time_budget_s = parse_duration(args.time) if args.time is not None else None
        report = run_benchmark_session(
            policy=policy,
            race_id=args.race,
            time_budget_seconds=time_budget_s,
            state_dir=args.state_dir,
        )
    except (WorkerPolicyError, ValueError) as exc:
        _emit({"command": "benchmark", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit(report, args.json)
    # Fail closed: GPU dispatch is disabled by default.
    return 1


def _status_cmd(args: argparse.Namespace) -> int:
    from security.capabilities import compact_capabilities_summary
    from worker.session import read_status

    payload = dict(read_status(args.state_dir))
    payload["capabilities"] = compact_capabilities_summary()
    _emit(payload, args.json)
    return 0


def _capabilities_cmd(args: argparse.Namespace) -> int:
    from security.capabilities import load_capabilities

    try:
        cfg = load_capabilities(args.path)
    except Exception as exc:
        _emit({"command": "capabilities", "status": "error", "error": str(exc)}, args.json)
        return 1
    payload = {
        "command": "capabilities",
        "schema_version": cfg["schema_version"],
        "launch_profile": cfg["launch_profile"],
        "gpu_required": cfg["gpu_required"],
        "autonomous_production_promotion_allowed": cfg["autonomous_production_promotion_allowed"],
        "public_notices": cfg["public_notices"],
        "capabilities": cfg["capabilities"],
    }
    _emit(payload, args.json)
    return 0


def _stop_cmd(args: argparse.Namespace) -> int:
    from worker.session import request_stop

    res = request_stop(args.state_dir, reason=args.reason)
    _emit({"command": "stop", "status": "stop_requested", **res}, args.json)
    return 0


# ---------------------------------------------------------------------------
# Optimizer & federated benchmark evidence CLI commands (lazy imports)
# ---------------------------------------------------------------------------

def _parse_seeds(raw: str) -> tuple[int, ...]:
    parts = [p.strip() for p in raw.split(",") if p.strip()]
    if not parts:
        raise ValueError("seeds must contain at least one integer.")
    out: list[int] = []
    seen: set[int] = set()
    for part in parts:
        val = int(part)
        if val not in seen:
            seen.add(val)
            out.append(val)
    return tuple(out)


def _resolve_optimizer_factory(spec: str) -> tuple[str, Any]:
    from optimisers import library as opt_lib
    from optimisers import obean as opt_obean

    if spec in opt_obean.BUILTIN_SBEAN_OPT_PROGRAMS:
        text = opt_obean.BUILTIN_SBEAN_OPT_PROGRAMS[spec]
        return spec, lambda space, seed=0, budget_evals=100, _t=text: opt_obean.SbeanOptimiser(
            _t, space, seed=seed, budget_evals=budget_evals, allow_legacy_obean=True
        )
    if spec in opt_obean.BUILTIN_OBEAN_PROGRAMS:
        text = opt_obean.BUILTIN_OBEAN_PROGRAMS[spec]
        return spec, lambda space, seed=0, budget_evals=100, _t=text: opt_obean.SbeanOptimiser(
            _t, space, seed=seed, budget_evals=budget_evals, allow_legacy_obean=True
        )

    candidate_path = Path(spec)
    if candidate_path.is_file():
        text = candidate_path.read_text(encoding="utf-8")
        val = opt_obean.validate_obean(text, allow_legacy_obean=True)
        if not val.valid:
            raise ValueError(f"Invalid .sbean opt file {candidate_path}: {'; '.join(val.errors)}")
        return candidate_path.stem, lambda space, seed=0, budget_evals=100, _t=text: opt_obean.SbeanOptimiser(
            _t, space, seed=seed, budget_evals=budget_evals, allow_legacy_obean=True
        )

    if spec in opt_lib.OPTIMISER_REGISTRY:
        return spec, lambda space, seed=0, _n=spec: opt_lib.get_optimiser(_n, space, seed=seed)

    raise ValueError(
        f"Unknown optimizer engine or .obean file: {spec!r}. "
        f"Built-in library: {sorted(opt_lib.OPTIMISER_REGISTRY.keys())}; "
        f"built-in .obean: {sorted(opt_obean.BUILTIN_OBEAN_PROGRAMS.keys())}."
    )


def _resolve_obean_source(parent_spec: str) -> tuple[str, str]:
    from optimisers import obean as opt_obean

    if parent_spec in opt_obean.BUILTIN_SBEAN_OPT_PROGRAMS:
        return parent_spec, opt_obean.BUILTIN_SBEAN_OPT_PROGRAMS[parent_spec]
    if parent_spec in opt_obean.BUILTIN_OBEAN_PROGRAMS:
        return parent_spec, opt_obean.BUILTIN_OBEAN_PROGRAMS[parent_spec]

    candidate_path = Path(parent_spec)
    if candidate_path.is_file():
        text = candidate_path.read_text(encoding="utf-8")
        val = opt_obean.validate_obean(text)
        if not val.valid:
            raise ValueError(f"Invalid parent .obean file {candidate_path}: {'; '.join(val.errors)}")
        return candidate_path.stem, text

    raise ValueError(
        f"Unknown parent optimizer or .obean file: {parent_spec!r}. "
        f"Built-in .obean parents: {sorted(opt_obean.BUILTIN_OBEAN_PROGRAMS.keys())}."
    )


def _resolve_optimizer_task(race_or_task_id: str, seed: int) -> Any:
    from optimisers import benchmarks as opt_bench

    if race_or_task_id == "M03":
        return opt_bench.get_m03_optimiser_task(seed=seed, split="dev")
    if race_or_task_id in ("N03", "demo-spmv"):
        return opt_bench.get_n03_optimiser_task(seed=seed, split="dev")
    for split in ("dev", "validation", "fresh_confirmation"):
        for task in opt_bench.get_benchmark_suite(split, seed=seed):
            if task.task_id == race_or_task_id:
                return task
    return None


def _optimize_cmd(args: argparse.Namespace) -> int:
    from optimisers import evaluator as opt_eval

    try:
        task = _resolve_optimizer_task(args.race, args.seed)
        if task is None:
            _emit({
                "command": "optimise",
                "race": args.race,
                "status": "unsupported",
                "error": (
                    f"No optimizer task adapter implemented for {args.race!r}. "
                    "Supported: M03, N03 (demo-spmv), or built-in benchmark task IDs."
                ),
            }, args.json)
            return 1
        eng_name, factory = _resolve_optimizer_factory(args.engine)
        report = opt_eval.evaluate_optimiser(
            factory,
            [task],
            budget_evals=args.budget,
            seeds=(args.seed,),
            optimiser_name=eng_name,
        )
    except Exception as exc:
        _emit({"command": "optimise", "race": args.race, "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit({
        "command": "optimise",
        "status": "completed",
        "race": args.race,
        "task_id": task.task_id,
        "engine": eng_name,
        "budget_evals": args.budget,
        "seed": args.seed,
        "auto_submitted": False,
        "report": report,
    }, args.json)
    return 0


def _discover_optimizer_cmd(args: argparse.Namespace) -> int:
    from optimisers import meta_evolve
    from worker.session import parse_duration

    try:
        wall_s = float(parse_duration(args.time))
        parent_id, parent_text = _resolve_obean_source(args.parent)
        state_dir = Path(args.out_dir)
        cfg = meta_evolve.MetaEvolveConfig(
            parent_id=parent_id,
            max_generations=args.generations,
            candidates_per_gen=args.candidates,
            budget_evals=args.budget,
            wall_budget_s=wall_s,
            state_dir=state_dir,
            rng_seed=args.seed,
        )
        result = meta_evolve.run_meta_evolution(parent_text, cfg)
    except Exception as exc:
        _emit({"command": "discover-optimiser", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit({
        "command": "discover-optimiser",
        "status": "completed",
        "research_archive_only": True,
        "auto_deployed": False,
        "parent_id": parent_id,
        "out_dir": str(state_dir),
        "result": result,
    }, args.json)
    return 0


def _benchmark_optimizer_cmd(args: argparse.Namespace) -> int:
    from optimisers import benchmarks as opt_bench
    from optimisers import evaluator as opt_eval

    try:
        seeds = _parse_seeds(args.seeds)
        eng_name, factory = _resolve_optimizer_factory(args.engine)
        tasks = opt_bench.get_benchmark_suite(args.split, seed=seeds[0])
        report = opt_eval.evaluate_optimiser(
            factory,
            tasks,
            budget_evals=args.budget,
            seeds=seeds,
            optimiser_name=eng_name,
        )
    except Exception as exc:
        _emit({"command": "benchmark-optimiser", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit({
        "command": "benchmark-optimiser",
        "status": "completed",
        "split": args.split,
        "engine": eng_name,
        "report": report,
    }, args.json)
    return 0


def _compare_optimizers_cmd(args: argparse.Namespace) -> int:
    from optimisers import benchmarks as opt_bench
    from optimisers import evaluator as opt_eval

    try:
        if len(args.engines) < 2:
            raise ValueError("Provide at least two optimizer IDs or .obean paths to compare.")
        seeds = _parse_seeds(args.seeds)
        factories: dict[str, Any] = {}
        for spec in args.engines:
            name, factory = _resolve_optimizer_factory(spec)
            key = name
            suffix = 2
            while key in factories:
                key = f"{name}_{suffix}"
                suffix += 1
            factories[key] = factory
        tasks = opt_bench.get_benchmark_suite(args.split, seed=seeds[0])
        report = opt_eval.compare_optimisers(
            factories,
            tasks,
            budget_evals=args.budget,
            seeds=seeds,
        )
    except Exception as exc:
        _emit({"command": "compare-optimisers", "status": "error", "error": str(exc)}, args.json)
        return 1

    eval_count_track: dict[str, Any] = {}
    wall_clock_track: dict[str, Any] = {}
    for name, res in report.get("results", {}).items():
        agg = res.get("aggregate", {}) if isinstance(res, dict) else {}
        runs = res.get("runs", []) if isinstance(res, dict) else []
        eval_count_track[name] = {
            "mean_nauc": agg.get("mean_nauc"),
            "median_nauc": agg.get("median_nauc"),
            "total_evals": sum(int(r.get("evals_used", 0)) for r in runs if isinstance(r, dict)),
        }
        wall_clock_track[name] = {
            "total_wall_seconds": agg.get("total_wall_seconds"),
            "mean_wall_seconds": (
                round(sum(float(r.get("wall_seconds", 0.0)) for r in runs if isinstance(r, dict)) / len(runs), 6)
                if runs else 0.0
            ),
        }

    _emit({
        "command": "compare-optimisers",
        "status": "completed",
        "split": args.split,
        "tracks": {
            "eval_count_track": eval_count_track,
            "wall_clock_track": wall_clock_track,
        },
        "paired_deltas": report.get("paired_deltas"),
        "report": report,
    }, args.json)
    return 0


def _evolve_optimizer_cmd(args: argparse.Namespace) -> int:
    from optimisers import meta_evolve

    try:
        parent_id, parent_text = _resolve_obean_source(args.parent)
        state_dir = Path(args.out_dir)
        cfg = meta_evolve.MetaEvolveConfig(
            parent_id=parent_id,
            max_generations=args.generations,
            candidates_per_gen=args.candidates,
            budget_evals=args.budget,
            state_dir=state_dir,
            rng_seed=args.seed,
            stop_file=Path(args.stop_file) if args.stop_file else None,
        )
        result = meta_evolve.run_meta_evolution(parent_text, cfg)
    except Exception as exc:
        _emit({"command": "evolve-optimiser", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit({
        "command": "evolve-optimiser",
        "status": "completed",
        "research_archive_only": True,
        "auto_deployed": False,
        "parent_id": parent_id,
        "out_dir": str(state_dir),
        "result": result,
    }, args.json)
    return 0


def _load_operator_registry(path: Path) -> Any:
    from bench.federation import OperatorRegistry

    parsed = parse_strict_json_bytes(path.read_bytes())
    reg = OperatorRegistry()
    if isinstance(parsed, list):
        records = parsed
    elif isinstance(parsed, dict) and isinstance(parsed.get("operators"), list):
        records = parsed["operators"]
    elif isinstance(parsed, dict) and parsed.get("schema_version") == "rtz-operator-v1":
        records = [parsed]
    else:
        raise ValueError(
            f"Unsupported operator registry format at {path}: expected operator record, "
            "list of records, or {'operators': [...]}."
        )
    for rec in records:
        reg.register(rec)
    return reg


def _verify_bench_cmd(args: argparse.Namespace) -> int:
    from bench import federation as fed

    target_path = Path(args.file)
    if not target_path.is_file():
        _emit({"command": "verify-bench", "status": "error", "error": f"File not found: {target_path}"}, args.json)
        return 1

    try:
        payload = parse_strict_json_bytes(target_path.read_bytes())
    except Exception as exc:
        _emit({"command": "verify-bench", "status": "error", "error": str(exc)}, args.json)
        return 1

    contributor_user_id: int | None = None
    contributor_org: str | None = None
    attestation_reports = None
    calibration_results = None
    compilation_modes = None
    target_hw_cfg = None
    embedded_operators = None

    if isinstance(payload, dict) and isinstance(payload.get("receipts"), list):
        receipts = payload["receipts"]
        contributor_user_id = payload.get("contributor_user_id")
        contributor_org = payload.get("contributor_org")
        attestation_reports = payload.get("attestation_reports")
        calibration_results = payload.get("calibration_results")
        compilation_modes = payload.get("compilation_modes")
        target_hw_cfg = payload.get("target_hardware_config")
        embedded_operators = payload.get("operators")
    elif isinstance(payload, dict):
        receipts = [payload]
    elif isinstance(payload, list):
        receipts = payload
    else:
        _emit({"command": "verify-bench", "status": "error", "error": "Expected receipt object or bundle JSON."}, args.json)
        return 1

    # Always independently recalculate paired statistics from raw samples (never trust summaries).
    recalc_results: list[dict[str, Any]] = []
    stats_errors: list[str] = []
    for idx, rec in enumerate(receipts):
        rid = str(rec.get("receipt_id", f"index:{idx}")) if isinstance(rec, dict) else f"index:{idx}"
        samples = rec.get("raw_measurement_samples_ms") if isinstance(rec, dict) else None
        if isinstance(samples, dict) and isinstance(samples.get("baseline_ms"), list) and isinstance(samples.get("candidate_ms"), list):
            try:
                stats = fed.recalculate_paired_statistics(samples["baseline_ms"], samples["candidate_ms"])
                recalc_results.append({"receipt_id": rid, **stats})
            except Exception as exc:
                stats_errors.append(f"{rid}: raw sample recalculation failed: {exc}")
        else:
            stats_errors.append(f"{rid}: missing raw_measurement_samples_ms.baseline_ms / candidate_ms.")

    registry = None
    if args.registry:
        try:
            registry = _load_operator_registry(Path(args.registry))
        except Exception as exc:
            _emit({"command": "verify-bench", "status": "error", "error": str(exc)}, args.json)
            return 1
    elif isinstance(embedded_operators, list):
        try:
            registry = fed.OperatorRegistry()
            for op_rec in embedded_operators:
                registry.register(op_rec)
        except Exception as exc:
            _emit({"command": "verify-bench", "status": "error", "error": str(exc)}, args.json)
            return 1

    keyring_loaded = False
    if args.keyring and Path(args.keyring).is_file():
        try:
            load_keyring(Path(args.keyring))
            keyring_loaded = True
        except Exception as exc:
            _emit({"command": "verify-bench", "status": "error", "error": str(exc)}, args.json)
            return 1

    if registry is None:
        _emit({
            "command": "verify-bench",
            "status": "unverified_no_registry",
            "signature_integrity_valid": False,
            "evidence_level": "T0",
            "evidence_label": "T0 — Unverified (no OperatorRegistry supplied)",
            "keyring_loaded": keyring_loaded,
            "recalculated_samples": recalc_results,
            "stats_errors": stats_errors,
            "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
        }, args.json)
        return 1

    sig_checks: list[dict[str, Any]] = []
    for idx, rec in enumerate(receipts):
        rid = str(rec.get("receipt_id", f"index:{idx}")) if isinstance(rec, dict) else f"index:{idx}"
        try:
            verified = fed.verify_federated_receipt(rec, registry)
            sig_checks.append({
                "receipt_id": rid,
                "operator_id": verified.get("operator_id"),
                "signature_valid": True,
                "algorithm": (
                    verified.get("signature", {}).get("algorithm")
                    if isinstance(verified.get("signature"), dict)
                    else None
                ),
            })
        except Exception as exc:
            sig_checks.append({"receipt_id": rid, "signature_valid": False, "error": str(exc)})

    all_sigs_valid = bool(sig_checks) and all(c["signature_valid"] for c in sig_checks)
    evidence = fed.evaluate_performance_evidence(
        receipts,
        registry,
        contributor_user_id=contributor_user_id,
        contributor_org=contributor_org,
        target_hardware_config=target_hw_cfg,
        attestation_reports=attestation_reports,
        calibration_results=calibration_results,
        compilation_modes=compilation_modes,
    )

    _emit({
        "command": "verify-bench",
        "status": "passed" if (all_sigs_valid and not stats_errors) else "failed",
        "signature_integrity_valid": all_sigs_valid,
        "signature_note": (
            "Signature validity proves payload integrity only — independent reproduction "
            "and calibration determine evidence_level (T0–T3)."
        ),
        "signature_checks": sig_checks,
        "evidence_level": evidence["evidence_level"],
        "evidence_label": evidence["evidence_label"],
        "outcome": evidence["outcome"],
        "flags": evidence["flags"],
        "evidence": evidence,
        "recalculated_samples": recalc_results,
        "stats_errors": stats_errors,
        "disclaimer": BENCHMARK_INTEGRITY_DISCLAIMER,
    }, args.json)
    return 0 if (all_sigs_valid and not stats_errors) else 1


# ---------------------------------------------------------------------------
# Standardized challenge package CLI commands (`rtz challenge ...`)
# ---------------------------------------------------------------------------

def _challenge_list_cmd(args: argparse.Namespace) -> int:
    from challenges.packages import list_challenge_packages

    try:
        items = list_challenge_packages()
        if args.maturity is not None:
            items = [i for i in items if i["live_maturity_level"] == args.maturity]
    except Exception as exc:
        _emit({"command": "challenge list", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit({
        "command": "challenge list",
        "status": "ok",
        "count": len(items),
        "packages": items,
    }, args.json)
    return 0


def _challenge_show_cmd(args: argparse.Namespace) -> int:
    from challenges.packages import load_challenge_package

    try:
        pkg = load_challenge_package(args.race_id, version=args.version)
    except Exception as exc:
        _emit({"command": "challenge show", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit({"command": "challenge show", "status": "ok", **pkg}, args.json)
    return 0


def _challenge_init_cmd(args: argparse.Namespace) -> int:
    from challenges.packages import init_challenge_scaffold

    try:
        pkg_dir = init_challenge_scaffold(args.race_id, args.out_dir, version=args.version)
    except Exception as exc:
        _emit({"command": "challenge init", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit({
        "command": "challenge init",
        "status": "ok",
        "race_id": args.race_id,
        "version": args.version,
        "path": str(pkg_dir),
    }, args.json)
    return 0


def _challenge_validate_cmd(args: argparse.Namespace) -> int:
    from challenges.packages import load_challenge_package, validate_challenge_package

    try:
        pkg = load_challenge_package(args.race_id, version=args.version)
        res = validate_challenge_package(pkg["path"])
    except Exception as exc:
        _emit({"command": "challenge validate", "status": "failed", "error": str(exc)}, args.json)
        return 1

    _emit({"command": "challenge validate", "status": "passed", **res}, args.json)
    return 0


def _challenge_print_sbean(args: argparse.Namespace, filename: str, label: str) -> int:
    from challenges.packages import load_challenge_package

    try:
        pkg = load_challenge_package(args.race_id, version=args.version)
        target = Path(pkg["path"]) / filename
        if not target.is_file():
            print(
                f"No {filename} authored yet for {args.race_id} {args.version}.",
                file=sys.stderr,
            )
            return 1
        print(target.read_text(encoding="utf-8"), end="")
        return 0
    except Exception as exc:
        print(f"Error loading {label} for {args.race_id} {args.version}: {exc}", file=sys.stderr)
        return 1


def _challenge_reference_cmd(args: argparse.Namespace) -> int:
    return _challenge_print_sbean(args, "reference.sbean", "reference")


def _challenge_baseline_cmd(args: argparse.Namespace) -> int:
    return _challenge_print_sbean(args, "baseline.sbean", "baseline")


def _challenge_incumbent_cmd(args: argparse.Namespace) -> int:
    from challenges.packages import load_challenge_package

    try:
        pkg = load_challenge_package(args.race_id, version=args.version)
    except Exception as exc:
        print(f"Error loading incumbent for {args.race_id} {args.version}: {exc}", file=sys.stderr)
        return 1

    inc_ref = pkg.get("metadata", {}).get("artifacts", {}).get("incumbent_ref")
    if inc_ref:
        inc_path = Path(pkg["path"]) / str(inc_ref)
        if inc_path.is_file():
            print(inc_path.read_text(encoding="utf-8"), end="")
            return 0
        print(f"Incumbent reference recorded: {inc_ref}")
        return 0

    status = str(pkg.get("metadata", {}).get("activation_status", "draft"))
    print(f"No accepted competitive incumbent yet; race remains {status}.")
    return 0


def _challenge_verify_cmd(args: argparse.Namespace) -> int:
    from challenges.packages import load_challenge_package, validate_challenge_package

    try:
        pkg = load_challenge_package(args.race_id, version=args.version)
        pkg_dir = Path(pkg["path"])
        val = validate_challenge_package(pkg_dir)
    except Exception as exc:
        _emit({"command": "challenge verify", "status": "failed", "error": str(exc)}, args.json)
        return 1

    targets: list[Path] = []
    for rel in ("reference.sbean", "baseline.sbean"):
        p = pkg_dir / rel
        if p.is_file():
            targets.append(p)
    examples_dir = pkg_dir / "examples"
    if examples_dir.is_dir():
        targets.extend(sorted(p for p in examples_dir.glob("*.sbean") if p.is_file()))

    pipeline_results: list[dict[str, Any]] = []
    any_failed = False
    for tp in targets:
        try:
            pres = sbean_pipeline.run_sbean_pipeline(
                tp,
                replay_lean=bool(args.replay_lean),
                strict_bean=bool(args.strict_bean),
            )
            has_fail = any(
                dim.get("status") == "failed" for dim in pres.get("dimensions", {}).values()
            )
            if has_fail:
                any_failed = True
            pipeline_results.append({
                "file": str(tp.relative_to(pkg_dir)),
                "status": "failed" if has_fail else "passed",
                "pipeline_status": pres.get("status"),
                "derived_cost": pres.get("derived_cost"),
                "eligible_for_record": pres.get("eligible_for_record"),
                "dimensions": pres.get("dimensions"),
            })
        except Exception as exc:
            any_failed = True
            pipeline_results.append({"file": str(tp.relative_to(pkg_dir)), "status": "failed", "error": str(exc)})

    _emit({
        "command": "challenge verify",
        "race_id": args.race_id,
        "version": args.version,
        "status": "failed" if any_failed else "passed",
        "validation": val,
        "sbean_checked_count": len(pipeline_results),
        "sbean_results": pipeline_results,
    }, args.json)
    return 1 if any_failed else 0


def _challenge_export_cmd(args: argparse.Namespace) -> int:
    from challenges.packages import export_offline_research_package

    try:
        res = export_offline_research_package(args.race_id, args.out_dir, version=args.version)
    except Exception as exc:
        _emit({"command": "challenge export", "status": "error", "error": str(exc)}, args.json)
        return 1

    _emit({"command": "challenge export", "status": "ok", **res}, args.json)
    return 0


def build_parser() -> argparse.ArgumentParser:
    from worker.session import DEFAULT_STATE_DIR

    parser = argparse.ArgumentParser(
        prog="rtz",
        description="Race to Zero public cryptographic transparency verifier and decentralized worker.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_ver = sub.add_parser(
        "verify",
        help="Audit a discovery ID (RTZ-NNNNNN), offline verification bundle, or .sbean targets.",
    )
    p_ver.add_argument("discovery_id", nargs="?", default=None, help="Permanent discovery ID (e.g. RTZ-000184).")
    p_ver.add_argument("--ledger", default=str(DEFAULT_LEDGER))
    p_ver.add_argument("--objects", default=str(DEFAULT_OBJECTS_ROOT))
    p_ver.add_argument("--keyring", default=str(DEFAULT_KEYRING))
    p_ver.add_argument("--checkpoint", default=str(DEFAULT_CHECKPOINT))
    p_ver.add_argument("--bundle", default=None, help="Verify an offline verification bundle JSON file.")
    p_ver.add_argument("--targets", nargs="*", default=None, help="Optional .sbean files or directories to verify.")
    p_ver.add_argument("--time", default=None, help="Worker time budget (e.g. 30m, 90s, 2h).")
    p_ver.add_argument("--replay-lean", action="store_true", help="Replay plan/semantics in Lean 4 kernel.")
    p_ver.add_argument("--strict-bean", action="store_true", help="Attempt strict Bean/Lean v4.36.0 check.")
    p_ver.add_argument("--snapshot", default=None, help="Optional snapshot JSON path.")
    p_ver.add_argument("--state-dir", default=str(DEFAULT_STATE_DIR), help="Worker state/cache directory.")
    p_ver.add_argument("--policy", default=None, help="Optional local worker-policy JSON file.")
    p_ver.add_argument("--offline", action="store_true", help="Operate strictly offline from cache/local files.")
    p_ver.add_argument("--json", action="store_true", help="Output JSON.")
    p_ver.set_defaults(func=_verify_dispatch)

    p_disc = sub.add_parser(
        "discover",
        help="Run a bounded pull-based local CPU discovery session (no auto-submit, no GPU).",
    )
    p_disc.add_argument("--race", default=None, help="Explicit race ID (e.g. M03, N03).")
    p_disc.add_argument("--time", default=None, help="Session time budget (e.g. 30m, 90s, 2h).")
    p_disc.add_argument("--budget-iters", type=int, default=16, help="Max search iterations.")
    p_disc.add_argument("--snapshot", default=None, help="Optional snapshot JSON path.")
    p_disc.add_argument("--state-dir", default=str(DEFAULT_STATE_DIR), help="Worker state/cache directory.")
    p_disc.add_argument("--policy", default=None, help="Optional local worker-policy JSON file.")
    p_disc.add_argument("--offline", action="store_true", help="Operate strictly offline from cache/local files.")
    p_disc.add_argument("--seed", type=int, default=0, help="Deterministic RNG seed.")
    p_disc.add_argument("--out-dir", default=None, help="Directory for staged candidates.")
    p_disc.add_argument("--json", action="store_true", help="Output JSON.")
    p_disc.set_defaults(func=_discover_cmd)

    p_bench = sub.add_parser(
        "benchmark",
        help="GPU benchmark dry-run (disabled_by_policy: GPU benchmarking is planned for a future release).",
    )
    p_bench.add_argument("--race", default=None, help="Optional race ID.")
    p_bench.add_argument("--time", default=None, help="Optional time budget (e.g. 30m).")
    p_bench.add_argument("--state-dir", default=str(DEFAULT_STATE_DIR), help="Worker state directory.")
    p_bench.add_argument("--policy", default=None, help="Optional local worker-policy JSON file.")
    p_bench.add_argument("--json", action="store_true", help="Output JSON.")
    p_bench.set_defaults(func=_benchmark_cmd)

    p_stat = sub.add_parser("status", help="Inspect local worker status, checkpoints, and STOP flag.")
    p_stat.add_argument("--state-dir", default=str(DEFAULT_STATE_DIR), help="Worker state directory.")
    p_stat.add_argument("--json", action="store_true", help="Output JSON.")
    p_stat.set_defaults(func=_status_cmd)

    p_caps = sub.add_parser(
        "capabilities",
        help="Show authoritative CPU-first launch profile, public notices, and capability statuses.",
    )
    p_caps.add_argument("--path", default=None, help="Optional path to capabilities JSON file.")
    p_caps.add_argument("--json", action="store_true", help="Output JSON.")
    p_caps.set_defaults(func=_capabilities_cmd)

    p_stop = sub.add_parser("stop", help="Write local STOP file to halt worker gracefully.")
    p_stop.add_argument("--state-dir", default=str(DEFAULT_STATE_DIR), help="Worker state directory.")
    p_stop.add_argument("--reason", default="operator_stop_requested", help="Stop reason.")
    p_stop.add_argument("--json", action="store_true", help="Output JSON.")
    p_stop.set_defaults(func=_stop_cmd)

    p_opt = sub.add_parser("optimise", help="Run a single optimizer on M03, N03, or a benchmark task ID.")
    p_opt.add_argument("--race", required=True, help="Race or task ID (e.g. M03, N03, sphere_dev_d4).")
    p_opt.add_argument("--engine", default="simulated_annealing", help="Optimizer ID or path to .obean file.")
    p_opt.add_argument("--budget", type=int, default=40, help="Evaluation budget.")
    p_opt.add_argument("--seed", type=int, default=0, help="Deterministic RNG seed.")
    p_opt.add_argument("--json", action="store_true", help="Output JSON.")
    p_opt.set_defaults(func=_optimize_cmd)

    p_dopt = sub.add_parser(
        "discover-optimiser",
        help="Run bounded meta-evolution to propose candidate .obean optimizers (research archive only).",
    )
    p_dopt.add_argument("--time", default="30m", help="Wall-clock budget (e.g. 30m, 90s).")
    p_dopt.add_argument("--generations", type=int, default=2, help="Max generations.")
    p_dopt.add_argument("--candidates", type=int, default=3, help="Candidates per generation.")
    p_dopt.add_argument("--budget", type=int, default=20, help="Eval budget per candidate task.")
    p_dopt.add_argument("--seed", type=int, default=42, help="Deterministic RNG seed.")
    p_dopt.add_argument("--out-dir", default="meta_evolve_state", help="Archive output directory.")
    p_dopt.add_argument("--parent", default="obean_metropolis_v1", help="Parent .obean ID or file path.")
    p_dopt.add_argument("--json", action="store_true", help="Output JSON.")
    p_dopt.set_defaults(func=_discover_optimizer_cmd)

    p_bopt = sub.add_parser("benchmark-optimiser", help="Evaluate one optimizer with frozen normalization.")
    p_bopt.add_argument("engine", help="Optimizer ID or path to .obean file.")
    p_bopt.add_argument("--split", default="dev", choices=("dev", "validation", "fresh_confirmation"))
    p_bopt.add_argument("--budget", type=int, default=25, help="Eval budget per task.")
    p_bopt.add_argument("--seeds", default="1,2,3", help="Comma-separated RNG seeds.")
    p_bopt.add_argument("--json", action="store_true", help="Output JSON.")
    p_bopt.set_defaults(func=_benchmark_optimizer_cmd)

    p_copt = sub.add_parser("compare-optimisers", help="Compare two or more optimizers with paired deltas & CIs.")
    p_copt.add_argument("engines", nargs="+", help="Two or more optimizer IDs or .obean paths.")
    p_copt.add_argument("--split", default="dev", choices=("dev", "validation", "fresh_confirmation"))
    p_copt.add_argument("--budget", type=int, default=25, help="Eval budget per task.")
    p_copt.add_argument("--seeds", default="1,2,3", help="Comma-separated RNG seeds.")
    p_copt.add_argument("--json", action="store_true", help="Output JSON.")
    p_copt.set_defaults(func=_compare_optimizers_cmd)

    p_eopt = sub.add_parser(
        "evolve-optimiser",
        help="Evolve a parent .obean optimizer (research_only: CPU research archive; production promotion disabled by policy).",
    )
    p_eopt.add_argument("--parent", required=True, help="Parent .obean ID or file path.")
    p_eopt.add_argument("--generations", type=int, required=True, help="Max generations.")
    p_eopt.add_argument("--candidates", type=int, default=3, help="Candidates per generation.")
    p_eopt.add_argument("--budget", type=int, default=20, help="Eval budget per candidate task.")
    p_eopt.add_argument("--seed", type=int, default=42, help="Deterministic RNG seed.")
    p_eopt.add_argument("--out-dir", default="meta_evolve_state", help="Archive output directory.")
    p_eopt.add_argument("--stop-file", default=None, help="Optional emergency stop file path.")
    p_eopt.add_argument("--json", action="store_true", help="Output JSON.")
    p_eopt.set_defaults(func=_evolve_optimizer_cmd)

    p_vb = sub.add_parser(
        "verify-bench",
        help="Independently verify federated benchmark receipt(s), raw samples, and T0–T3 evidence level.",
    )
    p_vb.add_argument("file", help="Path to federated receipt or bundle JSON.")
    p_vb.add_argument("--registry", default=None, help="Path to OperatorRegistry JSON.")
    p_vb.add_argument("--keyring", default=None, help="Optional public keyring JSON.")
    p_vb.add_argument("--json", action="store_true", help="Output JSON.")
    p_vb.set_defaults(func=_verify_bench_cmd)

    p_ch = sub.add_parser("challenge", help="Inspect, scaffold, validate, verify, and export challenge packages.")
    ch_sub = p_ch.add_subparsers(dest="challenge_command", required=True)

    p_ch_list = ch_sub.add_parser("list", help="List standardized challenge packages.")
    p_ch_list.add_argument("--maturity", type=int, default=None, help="Filter by live maturity level.")
    p_ch_list.add_argument("--json", action="store_true")
    p_ch_list.set_defaults(func=_challenge_list_cmd)

    p_ch_show = ch_sub.add_parser("show", help="Show a challenge package.")
    p_ch_show.add_argument("race_id")
    p_ch_show.add_argument("--version", default="v1")
    p_ch_show.add_argument("--json", action="store_true")
    p_ch_show.set_defaults(func=_challenge_show_cmd)

    p_ch_init = ch_sub.add_parser("init", help="Scaffold a draft challenge package (zero fake .sbean/.lean).")
    p_ch_init.add_argument("race_id")
    p_ch_init.add_argument("--out-dir", required=True)
    p_ch_init.add_argument("--version", default="v1")
    p_ch_init.add_argument("--json", action="store_true")
    p_ch_init.set_defaults(func=_challenge_init_cmd)

    p_ch_val = ch_sub.add_parser("validate", help="Validate a challenge package directory.")
    p_ch_val.add_argument("race_id")
    p_ch_val.add_argument("--version", default="v1")
    p_ch_val.add_argument("--json", action="store_true")
    p_ch_val.set_defaults(func=_challenge_validate_cmd)

    p_ch_ref = ch_sub.add_parser("reference", help="Print reference.sbean for a challenge package.")
    p_ch_ref.add_argument("race_id")
    p_ch_ref.add_argument("--version", default="v1")
    p_ch_ref.set_defaults(func=_challenge_reference_cmd)

    p_ch_base = ch_sub.add_parser("baseline", help="Print baseline.sbean for a challenge package.")
    p_ch_base.add_argument("race_id")
    p_ch_base.add_argument("--version", default="v1")
    p_ch_base.set_defaults(func=_challenge_baseline_cmd)

    p_ch_inc = ch_sub.add_parser("incumbent", help="Print accepted competitive incumbent or honest draft notice.")
    p_ch_inc.add_argument("race_id")
    p_ch_inc.add_argument("--version", default="v1")
    p_ch_inc.set_defaults(func=_challenge_incumbent_cmd)

    p_ch_ver = ch_sub.add_parser("verify", help="Validate package and run verification pipeline on present .sbean files.")
    p_ch_ver.add_argument("race_id")
    p_ch_ver.add_argument("--version", default="v1")
    p_ch_ver.add_argument("--replay-lean", action="store_true")
    p_ch_ver.add_argument("--strict-bean", action="store_true")
    p_ch_ver.add_argument("--json", action="store_true")
    p_ch_ver.set_defaults(func=_challenge_verify_cmd)

    p_ch_exp = ch_sub.add_parser("export", help="Export offline research package with manifest.sha256.")
    p_ch_exp.add_argument("race_id")
    p_ch_exp.add_argument("--out-dir", required=True)
    p_ch_exp.add_argument("--version", default="v1")
    p_ch_exp.add_argument("--json", action="store_true")
    p_ch_exp.set_defaults(func=_challenge_export_cmd)

    p_log = sub.add_parser("log", help="Transparency log commands.")
    log_sub = p_log.add_subparsers(dest="log_command", required=True)
    p_log_ver = log_sub.add_parser("verify", help="Verify hash chain, Merkle root, and checkpoint.")
    p_log_ver.add_argument("--ledger", default=str(DEFAULT_LEDGER))
    p_log_ver.add_argument("--checkpoint", default=str(DEFAULT_CHECKPOINT))
    p_log_ver.add_argument("--keyring", default=str(DEFAULT_KEYRING))
    p_log_ver.add_argument("--json", action="store_true", help="Output JSON.")
    p_log_ver.set_defaults(func=_log_verify)

    p_rec = sub.add_parser("reconstruct", help="Deterministically rebuild scoring state from event log.")
    p_rec.add_argument("--ledger", default=str(DEFAULT_LEDGER))
    p_rec.add_argument("--verify-snapshot", default=None, help="Compare against snapshot JSON.")
    p_rec.add_argument("--json", action="store_true", help="Output JSON.")
    p_rec.set_defaults(func=_reconstruct)

    p_cp = sub.add_parser("checkpoint", help="Checkpoint verification commands.")
    cp_sub = p_cp.add_subparsers(dest="checkpoint_command", required=True)
    p_cp_ver = cp_sub.add_parser("verify", help="Detect history rewrites or split views between checkpoints.")
    p_cp_ver.add_argument("old", help="Older checkpoint file.")
    p_cp_ver.add_argument("new", help="Newer checkpoint file.")
    p_cp_ver.add_argument("--ledger", default=None, help="Optional event log JSONL.")
    p_cp_ver.add_argument("--keyring", default=str(DEFAULT_KEYRING))
    p_cp_ver.add_argument("--allow-unsigned", action="store_true", help="Allow unsigned genesis inspection.")
    p_cp_ver.add_argument("--json", action="store_true", help="Output JSON.")
    p_cp_ver.set_defaults(func=_checkpoint_verify)

    p_cont = sub.add_parser("continuity", help="Signed continuity manifest inspection and verification.")
    cont_sub = p_cont.add_subparsers(dest="continuity_command", required=True)

    p_cont_show = cont_sub.add_parser("show", help="Print the continuity manifest.")
    p_cont_show.add_argument("--manifest", default=None, help="Path to continuity_manifest.json.")
    p_cont_show.add_argument("--json", action="store_true", help="Output JSON.")
    p_cont_show.set_defaults(func=_continuity_show_cmd)

    p_cont_ver = cont_sub.add_parser("verify", help="Verify continuity manifest schema, digests, and signatures.")
    p_cont_ver.add_argument("--manifest", default=None, help="Path to continuity_manifest.json.")
    p_cont_ver.add_argument("--keyring", default=str(DEFAULT_KEYRING), help="Path to public keyring JSON.")
    p_cont_ver.add_argument("--require-signature", action="store_true", help="Fail if manifest is unsigned.")
    p_cont_ver.add_argument("--no-check-policies", action="store_true", help="Skip local file SHA-256 verification.")
    p_cont_ver.add_argument("--replacement-origin", default=None, help="Verify candidate replacement origin is approved.")
    p_cont_ver.add_argument("--json", action="store_true", help="Output JSON.")
    p_cont_ver.set_defaults(func=_continuity_verify_cmd)

    p_cont_stat = cont_sub.add_parser("status", help="Show concise continuity readiness summary.")
    p_cont_stat.add_argument("--manifest", default=None, help="Path to continuity_manifest.json.")
    p_cont_stat.add_argument("--keyring", default=str(DEFAULT_KEYRING), help="Path to public keyring JSON.")
    p_cont_stat.add_argument("--json", action="store_true", help="Output JSON.")
    p_cont_stat.set_defaults(func=_continuity_status_cmd)

    p_sb = sub.add_parser("sbean", help="Safe Bean (.sbean) commands.")
    sb_sub = p_sb.add_subparsers(dest="sbean_command", required=True)
    p_sb_chk = sb_sub.add_parser("check", help="Validate a .sbean file statically.")
    p_sb_chk.add_argument("file", help="Path to .sbean file.")
    p_sb_chk.add_argument("--json", action="store_true", help="Output JSON.")
    p_sb_chk.set_defaults(func=_sbean_check)

    p_vsb = sub.add_parser(
        "verify-sbean",
        help="Run the 10-dimension verification pipeline on a .sbean submission.",
    )
    p_vsb.add_argument("file", help="Path to .sbean file.")
    p_vsb.add_argument("--replay-lean", action="store_true", help="Replay semantics in Lean 4.14.0 kernel.")
    p_vsb.add_argument("--strict-bean", action="store_true", help="Attempt strict Bean/Lean v4.36.0 lowering check.")
    p_vsb.add_argument("--incumbent-cost", type=int, default=None, help="Current incumbent integer cost.")
    p_vsb.add_argument("--json", action="store_true", help="Output JSON.")
    p_vsb.set_defaults(func=_verify_sbean_cmd)

    p_conv = sub.add_parser(
        "convert",
        help="Convert between .sbean, .bean, .gbean, and .cbean with explicit loss/safety reporting.",
    )
    p_conv.add_argument("--from", dest="source_format", required=True, choices=("sbean", "bean", "gbean", "cbean"))
    p_conv.add_argument("--to", dest="target_format", required=True, choices=("sbean", "bean", "gbean", "cbean"))
    p_conv.add_argument("--input", required=True, help="Input file path.")
    p_conv.add_argument("--output", default=None, help="Optional output file path.")
    p_conv.add_argument("--race", default=None, help="Target race ID (required when wrapping raw .bean/.gbean/.cbean).")
    p_conv.add_argument("--spec-version", type=int, default=1, help="Spec version integer (default 1).")
    p_conv.add_argument("--parent", default=None, help="Optional parent entry ID.")
    p_conv.add_argument("--stage", default=None, help="Stage ID when extracting a single leaf from a .cbean capsule.")
    p_conv.add_argument("--extract-stages", action="store_true", help="Extract all embedded gbean_v2 stages as JSON.")
    p_conv.add_argument("--reverify", action="store_true", help="Run semantic reverification on the converted output.")
    p_conv.add_argument("--json", action="store_true", help="Output JSON.")
    p_conv.set_defaults(func=_convert_cmd)

    return parser


def _continuity_show_cmd(args: argparse.Namespace) -> int:
    from .continuity import DEFAULT_CONTINUITY_MANIFEST, load_continuity_manifest

    path = Path(args.manifest) if args.manifest else DEFAULT_CONTINUITY_MANIFEST
    try:
        manifest = load_continuity_manifest(path)
    except Exception as exc:
        _emit({"command": "continuity show", "status": "error", "error": str(exc)}, args.json)
        return 1
    _emit(manifest, args.json)
    return 0


def _continuity_verify_cmd(args: argparse.Namespace) -> int:
    from .continuity import (
        DEFAULT_CONTINUITY_MANIFEST,
        load_continuity_manifest,
        verify_continuity_manifest,
    )

    manifest_path = Path(args.manifest) if args.manifest else DEFAULT_CONTINUITY_MANIFEST
    try:
        manifest = load_continuity_manifest(manifest_path)
        keyring = load_keyring(Path(args.keyring)) if args.keyring and Path(args.keyring).is_file() else None
        result = verify_continuity_manifest(
            manifest,
            repo_root=REPO_ROOT,
            keyring=keyring,
            require_signature=bool(args.require_signature),
            check_policy_files=not bool(args.no_check_policies),
            replacement_origin=args.replacement_origin,
        )
    except Exception as exc:
        _emit({"command": "continuity verify", "status": "error", "error": str(exc)}, args.json)
        return 1
    result["command"] = "continuity verify"
    _emit(result, args.json)
    return 0 if result["ok"] else 1


def _continuity_status_cmd(args: argparse.Namespace) -> int:
    from .continuity import DEFAULT_CONTINUITY_MANIFEST, get_continuity_status

    manifest_path = Path(args.manifest) if args.manifest else DEFAULT_CONTINUITY_MANIFEST
    try:
        keyring = load_keyring(Path(args.keyring)) if args.keyring and Path(args.keyring).is_file() else None
        result = get_continuity_status(manifest_path, keyring=keyring, repo_root=REPO_ROOT)
    except Exception as exc:
        _emit({"command": "continuity status", "status": "error", "error": str(exc)}, args.json)
        return 1
    result["command"] = "continuity status"
    _emit(result, args.json)
    return 0 if not result["errors"] else 1


def _convert_cmd(args: argparse.Namespace) -> int:
    in_path = Path(args.input)
    try:
        raw = in_path.read_bytes()
    except OSError as exc:
        _emit({"command": "convert", "status": "rejected", "error": str(exc)}, args.json)
        return 1

    if args.extract_stages:
        try:
            stages = sbean_convert.extract_gbean_stages(raw)
        except Exception as exc:
            _emit({"command": "convert", "status": "rejected", "error": str(exc)}, args.json)
            return 1
        _emit({"command": "convert", "status": "ok", "stages": stages}, args.json)
        return 0

    report = sbean_convert.convert_format(
        raw,
        args.source_format,
        args.target_format,
        race=args.race,
        spec_version=args.spec_version,
        parent=args.parent,
        stage=args.stage,
        reverify=bool(args.reverify),
    )
    wrote_output = False
    if args.output and report.output_text is not None and report.status in ("ok", "lossy"):
        out_path = Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(report.output_text, encoding="utf-8")
        wrote_output = True

    payload = report.to_dict(include_output=not wrote_output)
    payload["command"] = "convert"
    if wrote_output:
        payload["output_path"] = str(args.output)
    _emit(payload, args.json)
    return 0 if report.status in ("ok", "lossy") else 1


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())


# Backward-compatible aliases for internal CLI helpers.
_resolve_optimiser_factory = _resolve_optimizer_factory
_resolve_optimiser_task = _resolve_optimizer_task
_optimise_cmd = _optimize_cmd
_discover_optimiser_cmd = _discover_optimizer_cmd
_benchmark_optimiser_cmd = _benchmark_optimizer_cmd
_compare_optimisers_cmd = _compare_optimizers_cmd
_evolve_optimiser_cmd = _evolve_optimizer_cmd
