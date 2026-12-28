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
        f"--repo race-to-zero/open-algorithm-agents"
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


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="rtz",
        description="Race to Zero public cryptographic transparency verifier.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_ver = sub.add_parser("verify", help="Audit all 4 dimensions of a discovery ID.")
    p_ver.add_argument("discovery_id", help="Permanent discovery ID (e.g. RTZ-000184).")
    p_ver.add_argument("--ledger", default=str(DEFAULT_LEDGER))
    p_ver.add_argument("--objects", default=str(DEFAULT_OBJECTS_ROOT))
    p_ver.add_argument("--keyring", default=str(DEFAULT_KEYRING))
    p_ver.add_argument("--checkpoint", default=str(DEFAULT_CHECKPOINT))
    p_ver.add_argument("--replay-lean", action="store_true", help="Replay json_plan in Lean 4 kernel.")
    p_ver.add_argument("--json", action="store_true", help="Output JSON.")
    p_ver.set_defaults(func=_verify_discovery)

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

    p_sb = sub.add_parser("sbean", help="Safe Bean (.sbean) commands.")
    sb_sub = p_sb.add_subparsers(dest="sbean_command", required=True)
    p_sb_chk = sb_sub.add_parser("check", help="Validate a .sbean file statically.")
    p_sb_chk.add_argument("file", help="Path to .sbean file.")
    p_sb_chk.add_argument("--json", action="store_true", help="Output JSON.")
    p_sb_chk.set_defaults(func=_sbean_check)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
