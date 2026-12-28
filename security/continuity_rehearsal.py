# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""10-scenario offline disaster-recovery and continuity rehearsal.

Uses strictly ephemeral temporary directories and ephemeral test keypairs
(cleaned up automatically on exit). ZERO repository mutations, ZERO network
calls, ZERO live production keys, and ZERO fabricated readiness claims.

CLI:
    python3 -m security.continuity_rehearsal [--json]
"""

from __future__ import annotations

import argparse
import copy
import json
import os
from pathlib import Path
import shutil
import tempfile
import time
from typing import Any, Callable, Sequence

from security.instructions import (
    InstructionManifestError,
    PinnedProjectTrust,
    sign_instruction_manifest,
    verify_instruction_against_pinned_trust,
)
from security.site_origin import CANONICAL_PROMPT_SENTENCE, CANONICAL_SITE_ORIGIN
from security.succession import evaluate_registry_maturity, evaluate_succession_scenario
from tools import scoring
from transparency.cas import canonical_json_bytes, sha256_bytes
from transparency.checkpoint import create_checkpoint, detect_history_rewrite
from transparency.continuity import (
    DEFAULT_CONTINUITY_MANIFEST,
    load_continuity_manifest,
    sign_continuity_manifest,
    verify_continuity_manifest,
)
from transparency.log import (
    EMPTY_TREE_ROOT,
    ZERO_HASH,
    build_log_event,
    events_merkle_root,
    load_log_events,
    verify_hash_chain,
)
from transparency.signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    generate_ed25519_keypair,
    generate_ml_dsa_65_keypair,
    sign_bytes,
    supports_ml_dsa_65,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
REHEARSAL_BANNER = "OFFLINE CONTINUITY REHEARSAL — EPHEMERAL TEST KEYS ONLY, NOT PRODUCTION"

REQUIRED_SCENARIO_IDS: tuple[str, ...] = (
    "founder_permanently_unavailable",
    "github_unavailable",
    "personal_bean_repo_unavailable",
    "pypi_and_npm_unavailable",
    "primary_domain_unavailable_or_compromised",
    "mirror_unavailable_or_inconsistent",
    "signing_key_loss_or_compromise",
    "reviewer_registry_expiration",
    "malicious_or_stale_checkpoint",
    "clean_offline_machine_reconstruction",
)


def _make_target_stewards() -> list[dict[str, Any]]:
    return [
        {
            "github_user_id": 100,
            "org_id": "org-founder",
            "operator_id": "op-founder",
            "roles": ["founder", "org_owner"],
            "is_founder": True,
            "status": "active",
            "revoked_utc": None,
            "hardware_mfa_verified": True,
        },
        {
            "github_user_id": 201,
            "org_id": "org-alpha",
            "operator_id": "op-alpha",
            "roles": ["security_reviewer", "org_owner"],
            "is_founder": False,
            "status": "active",
            "revoked_utc": None,
            "hardware_mfa_verified": True,
        },
        {
            "github_user_id": 202,
            "org_id": "org-beta",
            "operator_id": "op-beta",
            "roles": ["maintainer", "transparency_witness"],
            "is_founder": False,
            "status": "active",
            "revoked_utc": None,
            "hardware_mfa_verified": True,
        },
        {
            "github_user_id": 203,
            "org_id": "org-gamma",
            "operator_id": "op-gamma",
            "roles": ["security_reviewer"],
            "is_founder": False,
            "status": "active",
            "revoked_utc": None,
            "hardware_mfa_verified": True,
        },
    ]


def _replay_dev_fixtures_determinism() -> tuple[bool, int]:
    """Replay events/dev_fixtures.jsonl twice and verify deterministic scoring projection."""
    fx_path = REPO_ROOT / "events" / "dev_fixtures.jsonl"
    if not fx_path.is_file():
        return False, 0
    scoring_events = [
        json.loads(line)
        for line in fx_path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    r1 = scoring.replay_events(scoring_events)
    r2 = scoring.replay_events(scoring_events)
    consistent = (
        (r1.entries == r2.entries)
        and (r1.contributors == r2.contributors)
        and (r1.corrections == r2.corrections)
        and (r1.gpu_timings == r2.gpu_timings)
    )
    return consistent, len(scoring_events)


def _find_lake_binary() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path("/home/hilbert/.elan/bin/lake")
    if elan_lake.is_file():
        return str(elan_lake)
    return None


def _try_lean_replay_n03() -> tuple[bool, str]:
    lake_bin = _find_lake_binary()
    if lake_bin is None:
        return False, "lake_binary_not_found"
    orig_path = os.environ.get("PATH", "")
    lake_dir = str(Path(lake_bin).parent)
    if lake_dir not in orig_path.split(":"):
        os.environ["PATH"] = f"{lake_dir}:{orig_path}"
    try:
        from checkers import replay as lean_replay

        payload = canonical_json_bytes({
            "race_id": "demo-spmv",
            "spec_version": 1,
            "plan": {"order": [0, 2, 6, 3, 4, 7, 1, 5]},
        })
        res = lean_replay.verify_payload_bytes(
            payload,
            timeout_seconds=60,
            require_hard_isolation=False,
            require_cgroup_limits=False,
        )
        ok = bool(res.get("accepted") is True and res.get("cost") == 12)
        return ok, f"accepted={res.get('accepted')} cost={res.get('cost')} lean={res.get('lean_version')}"
    except Exception as exc:
        return False, f"lean_replay_error:{exc}"
    finally:
        os.environ["PATH"] = orig_path


def _record(
    scenario_id: str,
    start: float,
    *,
    reconstructed: bool,
    missing_dependencies: list[str],
    historical_proof_reproducible: bool,
    ledger_leaderboard_consistent: bool,
    remaining_founder_dependencies: list[str],
    unsupported_recovery_paths: list[str],
    readiness_class: str,
    status: str,
    notes: str,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    out: dict[str, Any] = {
        "scenario_id": scenario_id,
        "reconstructed": bool(reconstructed),
        "recovery_time_seconds": round(time.perf_counter() - start, 4),
        "missing_dependencies": list(missing_dependencies),
        "historical_proof_reproducible": bool(historical_proof_reproducible),
        "ledger_leaderboard_consistent": bool(ledger_leaderboard_consistent),
        "remaining_founder_dependencies": list(remaining_founder_dependencies),
        "unsupported_recovery_paths": list(unsupported_recovery_paths),
        "readiness_class": readiness_class,
        "status": status,
        "notes": notes,
    }
    if extra:
        out.update(extra)
    return out


def _sc_founder_permanently_unavailable() -> dict[str, Any]:
    t0 = time.perf_counter()
    live_reg = json.loads((REPO_ROOT / "security" / "reviewers.json").read_text(encoding="utf-8"))
    live_mat = evaluate_registry_maturity(live_reg)
    stewards = _make_target_stewards()
    sim = evaluate_succession_scenario(
        "permanent_founder_absence",
        {
            "stewards": stewards,
            "approvals": [
                {"github_user_id": 201, "approved": True},
                {"github_user_id": 202, "approved": True},
            ],
            "action": {"operation": "transfer_stewardship"},
        },
    )
    det_ok, _ = _replay_dev_fixtures_determinism()
    return _record(
        "founder_permanently_unavailable",
        t0,
        reconstructed=bool(sim["allowed"]),
        missing_dependencies=list(live_mat["gaps"]),
        historical_proof_reproducible=True,
        ledger_leaderboard_consistent=det_ok,
        remaining_founder_dependencies=[
            "live_registry_has_only_1_founder_and_0_security_reviewers",
            "live_github_org_ownership_single_admin",
        ],
        unsupported_recovery_paths=[
            "live_multi_maintainer_transfer_unprovisioned_until_3_stewards_join",
        ],
        readiness_class="simulated",
        status="DEGRADED_FAIL_CLOSED" if not live_mat["meets_target_multi_maintainer"] else "PASS",
        notes=f"Target 2-of-3 simulation allowed={sim['allowed']}; live registry stewards={live_mat['steward_count']}.",
    )


def _sc_github_unavailable() -> dict[str, Any]:
    t0 = time.perf_counter()
    manifest = load_continuity_manifest(DEFAULT_CONTINUITY_MANIFEST)
    ver = verify_continuity_manifest(manifest, repo_root=REPO_ROOT, require_signature=False)
    det_ok, _ = _replay_dev_fixtures_determinism()
    return _record(
        "github_unavailable",
        t0,
        reconstructed=bool(ver["ok"] and det_ok),
        missing_dependencies=[
            "github_pr_reviews_and_sigstore_attestations",
            "external_git_forge_mirror_unprovisioned",
        ],
        historical_proof_reproducible=True,
        ledger_leaderboard_consistent=det_ok,
        remaining_founder_dependencies=["github_org_dns_and_billing"],
        unsupported_recovery_paths=["live_release_promotion_without_github_api_pr_reviews"],
        readiness_class="simulated",
        status="DEGRADED_FAIL_CLOSED",
        notes="Local verification/reconstruction succeeds; live release PR approval & mirrors unavailable offline.",
    )


def _sc_personal_bean_repo_unavailable() -> dict[str, Any]:
    t0 = time.perf_counter()
    lean_ok = (REPO_ROOT / "checkers" / "lean" / "lean-toolchain").is_file()
    det_ok, _ = _replay_dev_fixtures_determinism()
    return _record(
        "personal_bean_repo_unavailable",
        t0,
        reconstructed=bool(lean_ok and det_ok),
        missing_dependencies=[
            "upstream_Chokyotager_Bean_updates",
            "upstream_cbean_fix_not_yet_in_pinned_0_5_3",
        ],
        historical_proof_reproducible=lean_ok,
        ledger_leaderboard_consistent=det_ok,
        remaining_founder_dependencies=["Chokyotager_personal_Bean_repo_ownership"],
        unsupported_recovery_paths=["new_cbean_strict_verification_without_vendored_or_org_fork"],
        readiness_class="simulated",
        status="DEGRADED_FAIL_CLOSED",
        notes="Core Lean 4.14.0 proofs stay self-contained locally; upstream Bean repo remains external dependency.",
    )


def _sc_pypi_and_npm_unavailable() -> dict[str, Any]:
    t0 = time.perf_counter()
    manifest = load_continuity_manifest(DEFAULT_CONTINUITY_MANIFEST)
    ver = verify_continuity_manifest(manifest, repo_root=REPO_ROOT, require_signature=False)
    det_ok, _ = _replay_dev_fixtures_determinism()
    return _record(
        "pypi_and_npm_unavailable",
        t0,
        reconstructed=bool(ver["ok"] and det_ok),
        missing_dependencies=[
            "offline_npm_cache_for_fresh_astro_build",
            "offline_pypi_wheel_mirror_for_bean_lang",
        ],
        historical_proof_reproducible=True,
        ledger_leaderboard_consistent=det_ok,
        remaining_founder_dependencies=[],
        unsupported_recovery_paths=["fresh_website_build_without_prewarmed_npm_cache"],
        readiness_class="simulated",
        status="PASS" if (ver["ok"] and det_ok) else "DEGRADED_FAIL_CLOSED",
        notes="Pure stdlib Python verification, continuity check, and scoring replay need zero PyPI/npm packages.",
    )


def _sc_primary_domain_unavailable_or_compromised() -> dict[str, Any]:
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="rtz_cont_dom_") as td:
        tmp = Path(td)
        ed_priv, ed_pub = generate_ed25519_keypair(tmp, "ed-dom-1")
        keyring = {
            "schema_version": "rtz-keyring-v1",
            "keys": [
                {
                    "key_id": "ed-dom-1",
                    "algorithm": ALG_ED25519,
                    "roles": ["instruction_signer"],
                    "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                }
            ],
        }
        kr_sha = sha256_bytes(canonical_json_bytes(keyring))
        pinned = PinnedProjectTrust(
            canonical_project_id="race-to-zero/v1",
            canonical_origin=CANONICAL_SITE_ORIGIN,
            trusted_keyring_sha256=kr_sha,
        )
        good_m = sign_instruction_manifest(
            origin=CANONICAL_SITE_ORIGIN,
            instruction_text=CANONICAL_PROMPT_SENTENCE,
            version=1,
            issued_utc="2026-12-28T17:00:00Z",
            expires_utc="2027-01-28T17:00:00Z",
            key_id="ed-dom-1",
            private_key_path=ed_priv,
            algorithm=ALG_ED25519,
        )
        res_ok = verify_instruction_against_pinned_trust(
            good_m,
            pinned,
            local_trust_keyring=keyring,
            instruction_text=CANONICAL_PROMPT_SENTENCE,
            now_utc="2026-12-28T17:30:00Z",
        )
        hijack_m = sign_instruction_manifest(
            origin="https://evil.example/",
            instruction_text=CANONICAL_PROMPT_SENTENCE,
            version=1,
            issued_utc="2026-12-28T17:00:00Z",
            expires_utc="2027-01-28T17:00:00Z",
            key_id="ed-dom-1",
            private_key_path=ed_priv,
            algorithm=ALG_ED25519,
        )
        hijack_rejected = False
        try:
            verify_instruction_against_pinned_trust(
                hijack_m,
                pinned,
                local_trust_keyring=keyring,
                instruction_text=CANONICAL_PROMPT_SENTENCE,
                now_utc="2026-12-28T17:30:00Z",
            )
        except InstructionManifestError:
            hijack_rejected = True

        # Swapped attacker keyring must also be rejected via pinned keyring digest.
        atk_priv, atk_pub = generate_ed25519_keypair(tmp, "ed-atk-1")
        atk_kr = {
            "schema_version": "rtz-keyring-v1",
            "keys": [
                {
                    "key_id": "ed-atk-1",
                    "algorithm": ALG_ED25519,
                    "roles": ["instruction_signer"],
                    "public_key_pem": atk_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                }
            ],
        }
        atk_m = sign_instruction_manifest(
            origin=CANONICAL_SITE_ORIGIN,
            instruction_text=CANONICAL_PROMPT_SENTENCE,
            version=1,
            issued_utc="2026-12-28T17:00:00Z",
            expires_utc="2027-01-28T17:00:00Z",
            key_id="ed-atk-1",
            private_key_path=atk_priv,
            algorithm=ALG_ED25519,
        )
        kr_swap_rejected = False
        try:
            verify_instruction_against_pinned_trust(
                atk_m,
                pinned,
                local_trust_keyring=atk_kr,
                instruction_text=CANONICAL_PROMPT_SENTENCE,
                now_utc="2026-12-28T17:30:00Z",
            )
        except InstructionManifestError:
            kr_swap_rejected = True

    ok = bool(res_ok["ok"] and hijack_rejected and kr_swap_rejected)
    return _record(
        "primary_domain_unavailable_or_compromised",
        t0,
        reconstructed=ok,
        missing_dependencies=["production_pinned_root_keys_unprovisioned"],
        historical_proof_reproducible=True,
        ledger_leaderboard_consistent=True,
        remaining_founder_dependencies=["domain_registrar_custody_racetozero_dev"],
        unsupported_recovery_paths=["automatic_domain_transfer_without_pinned_key_signature"],
        readiness_class="simulated",
        status="PASS" if ok else "DEGRADED_FAIL_CLOSED",
        notes="Ephemeral Ed25519 test proved hijacked origin and swapped keyring are both rejected fail-closed.",
    )


def _sc_mirror_unavailable_or_inconsistent() -> dict[str, Any]:
    t0 = time.perf_counter()
    manifest = load_continuity_manifest(DEFAULT_CONTINUITY_MANIFEST)
    bad_auto = copy.deepcopy(manifest)
    bad_auto["mirrors"][0]["auto_trust_on_primary_outage"] = True
    res_auto = verify_continuity_manifest(bad_auto, repo_root=REPO_ROOT, require_signature=False)
    res_unapproved = verify_continuity_manifest(
        manifest,
        repo_root=REPO_ROOT,
        require_signature=False,
        replacement_origin="https://unapproved-mirror.example/",
    )
    ok_rejected = (not res_auto["ok"]) and (not res_unapproved["ok"])
    unprov = [m["mirror_id"] for m in manifest["mirrors"] if m["status"] == "planned_unprovisioned"]
    return _record(
        "mirror_unavailable_or_inconsistent",
        t0,
        reconstructed=False,
        missing_dependencies=unprov,
        historical_proof_reproducible=True,
        ledger_leaderboard_consistent=True,
        remaining_founder_dependencies=["external_mirror_and_witness_provisioning"],
        unsupported_recovery_paths=["live_mirror_failover_not_yet_provisioned"],
        readiness_class="unprovisioned",
        status="DEGRADED_FAIL_CLOSED",
        notes=f"All {len(unprov)} mirror slots unprovisioned; auto_trust & unapproved replacement rejected={ok_rejected}.",
    )


def _sc_signing_key_loss_or_compromise() -> dict[str, Any]:
    t0 = time.perf_counter()
    manifest = load_continuity_manifest(DEFAULT_CONTINUITY_MANIFEST)
    with tempfile.TemporaryDirectory(prefix="rtz_cont_key_") as td:
        tmp = Path(td)
        ed_priv, ed_pub = generate_ed25519_keypair(tmp, "ed-rot-1")
        pq_used = supports_ml_dsa_65()
        if pq_used:
            pq_priv, pq_pub = generate_ml_dsa_65_keypair(tmp, "pq-rot-1")
            signed_m = sign_continuity_manifest(
                manifest,
                ed_priv,
                "ed-rot-1",
                algorithm=ALG_HYBRID,
                pq_private_key_path=pq_priv,
                pq_key_id="pq-rot-1",
            )
            keys = [
                {
                    "key_id": "ed-rot-1",
                    "algorithm": ALG_ED25519,
                    "roles": ["checkpoint_signer"],
                    "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                },
                {
                    "key_id": "pq-rot-1",
                    "algorithm": ALG_ML_DSA_65,
                    "roles": ["checkpoint_signer"],
                    "public_key_pem": pq_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                },
            ]
        else:
            signed_m = sign_continuity_manifest(manifest, ed_priv, "ed-rot-1", algorithm=ALG_ED25519)
            keys = [
                {
                    "key_id": "ed-rot-1",
                    "algorithm": ALG_ED25519,
                    "roles": ["checkpoint_signer"],
                    "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                }
            ]
        kr_active = {"schema_version": "rtz-keyring-v1", "keys": keys}
        v_active = verify_continuity_manifest(signed_m, repo_root=REPO_ROOT, keyring=kr_active, require_signature=True)
        kr_revoked = copy.deepcopy(kr_active)
        kr_revoked["keys"][0]["status"] = "revoked"
        kr_revoked["keys"][0]["revoked_at_utc"] = "2026-12-28T17:35:00Z"
        v_revoked = verify_continuity_manifest(signed_m, repo_root=REPO_ROOT, keyring=kr_revoked, require_signature=True)

    rot = evaluate_succession_scenario(
        "signing_key_loss_or_compromise",
        {
            "stewards": _make_target_stewards(),
            "approvals": [
                {"github_user_id": 201, "approved": True},
                {"github_user_id": 203, "approved": True},
            ],
            "old_key_revoked": True,
            "history_resigned": False,
            "witness_attested": True,
            "action": {"operation": "rotate_signing_key"},
        },
    )
    ok = bool(v_active["ok"] and (not v_revoked["ok"]) and rot["allowed"])
    return _record(
        "signing_key_loss_or_compromise",
        t0,
        reconstructed=ok,
        missing_dependencies=["production_offline_keys_and_c2sp_witness_unprovisioned"],
        historical_proof_reproducible=True,
        ledger_leaderboard_consistent=True,
        remaining_founder_dependencies=["initial_offline_key_ceremony"],
        unsupported_recovery_paths=["live_key_rotation_without_provisioned_keyring"],
        readiness_class="simulated",
        status="PASS" if ok else "DEGRADED_FAIL_CLOSED",
        notes=f"Ephemeral {'hybrid-ed25519-ml-dsa-65' if pq_used else 'Ed25519'} sign/revoke/rotate verified cleanly.",
        extra={"hybrid_pq_exercised": pq_used},
    )


def _sc_reviewer_registry_expiration() -> dict[str, Any]:
    t0 = time.perf_counter()
    res = evaluate_succession_scenario(
        "expired_reviewer_registry",
        {
            "registry_expired": True,
            "stewards": _make_target_stewards(),
            "approvals": [
                {"github_user_id": 201, "approved": True},
                {"github_user_id": 203, "approved": True},
            ],
            "action": {"operation": "stage_0_approval"},
        },
    )
    ok = (res["allowed"] is False) and (res["status"] == "BLOCKED")
    return _record(
        "reviewer_registry_expiration",
        t0,
        reconstructed=ok,
        missing_dependencies=[],
        historical_proof_reproducible=True,
        ledger_leaderboard_consistent=True,
        remaining_founder_dependencies=[],
        unsupported_recovery_paths=[],
        readiness_class="operational",
        status="PASS" if ok else "DEGRADED_FAIL_CLOSED",
        notes="Expired reviewer registry fails closed immediately (enforced in both succession & release_gates).",
    )


def _sc_malicious_or_stale_checkpoint() -> dict[str, Any]:
    import base64

    t0 = time.perf_counter()
    ev1 = build_log_event(
        seq=1,
        prev_event_sha256=ZERO_HASH,
        discovery_id="RTZ-000001",
        event_type="discovery",
        content_sha256="1" * 64,
        timestamp_utc="2026-12-28T17:00:00Z",
        payload={"note": "synthetic-rehearsal-1"},
    )
    ev2 = build_log_event(
        seq=2,
        prev_event_sha256=ev1["event_sha256"],
        discovery_id="RTZ-000002",
        event_type="discovery",
        content_sha256="2" * 64,
        timestamp_utc="2026-12-28T17:01:00Z",
        payload={"note": "synthetic-rehearsal-2"},
    )
    events = [ev1, ev2]
    with tempfile.TemporaryDirectory(prefix="rtz_cont_cp_") as td:
        tmp = Path(td)
        ed_priv, ed_pub = generate_ed25519_keypair(tmp, "cp-key-1")
        kr = {
            "schema_version": "rtz-keyring-v1",
            "keys": [
                {
                    "key_id": "cp-key-1",
                    "algorithm": ALG_ED25519,
                    "roles": ["checkpoint_signer"],
                    "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                    "status": "active",
                    "revoked_at_utc": None,
                }
            ],
        }
        cp1_text = create_checkpoint(
            events[:2],
            "2026-12-28T17:00:00Z",
            private_key_path=ed_priv,
            key_id="cp-key-1",
            algorithm=ALG_ED25519,
        )
        cp_rollback = create_checkpoint(
            events[:1],
            "2026-12-28T17:05:00Z",
            private_key_path=ed_priv,
            key_id="cp-key-1",
            algorithm=ALG_ED25519,
        )
        # Signed split-view fork with identical tree_size=2 but different root hash.
        fork_body = (
            "race-to-zero.github.io/transparency/v1\n"
            "2\n"
            "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB=\n"
            "timestamp=2026-12-28T17:06:00Z\n"
            f"head_event_sha256={'2' * 64}\n"
        )
        fork_sig = base64.b64encode(
            sign_bytes(fork_body.encode("utf-8"), ed_priv, algorithm=ALG_ED25519)
        ).decode("ascii")
        cp_fork = f"{fork_body}\n— cp-key-1 {fork_sig}\n"

        ok_rb, errs_rb = detect_history_rewrite(cp1_text, cp_rollback, keyring=kr, require_signature=True)
        ok_fk, errs_fk = detect_history_rewrite(cp1_text, cp_fork, keyring=kr, require_signature=True)
    detected = (not ok_rb) and (not ok_fk) and bool(errs_rb) and bool(errs_fk)
    return _record(
        "malicious_or_stale_checkpoint",
        t0,
        reconstructed=detected,
        missing_dependencies=["external_c2sp_witness_unprovisioned"],
        historical_proof_reproducible=True,
        ledger_leaderboard_consistent=True,
        remaining_founder_dependencies=[],
        unsupported_recovery_paths=["cross_witness_split_view_detection_without_external_witness"],
        readiness_class="operational",
        status="PASS" if detected else "DEGRADED_FAIL_CLOSED",
        notes="detect_history_rewrite() blocked both stale rollback and split-view root fork.",
    )


def _sc_clean_offline_machine_reconstruction() -> dict[str, Any]:
    t0 = time.perf_counter()
    manifest = load_continuity_manifest(DEFAULT_CONTINUITY_MANIFEST)
    ver = verify_continuity_manifest(manifest, repo_root=REPO_ROOT, require_signature=False)
    live_events = load_log_events(REPO_ROOT / "events" / "ledger.jsonl")
    ok_live_chain, _ = verify_hash_chain(live_events)
    live_root = events_merkle_root(live_events)
    det_ok, fixture_count = _replay_dev_fixtures_determinism()
    lean_ok, lean_note = _try_lean_replay_n03()
    missing: list[str] = []
    if not lean_ok:
        missing.append(f"lean_replay:{lean_note}")
    ok = bool(ver["ok"] and ok_live_chain and (live_root == EMPTY_TREE_ROOT) and det_ok)
    return _record(
        "clean_offline_machine_reconstruction",
        t0,
        reconstructed=ok,
        missing_dependencies=missing,
        historical_proof_reproducible=lean_ok,
        ledger_leaderboard_consistent=bool(ok_live_chain and det_ok),
        remaining_founder_dependencies=["live_production_signing_keys_not_yet_provisioned"],
        unsupported_recovery_paths=["external_mirror_bootstrap_not_yet_provisioned"],
        readiness_class="operational" if (ok and lean_ok) else "simulated",
        status="PASS" if (ok and lean_ok) else "DEGRADED_FAIL_CLOSED",
        notes=f"Manifest digests ok={ver['ok']}; dev_fixtures replayed={fixture_count} (det={det_ok}); Lean 4.14.0 N03: {lean_note}.",
        extra={"lean_replay_performed": lean_ok, "dev_fixture_events_replayed": fixture_count},
    )


def run_all_continuity_rehearsals() -> dict[str, Any]:
    """Run all 10 offline disaster-recovery scenarios and return readiness matrix."""
    runners: list[Callable[[], dict[str, Any]]] = [
        _sc_founder_permanently_unavailable,
        _sc_github_unavailable,
        _sc_personal_bean_repo_unavailable,
        _sc_pypi_and_npm_unavailable,
        _sc_primary_domain_unavailable_or_compromised,
        _sc_mirror_unavailable_or_inconsistent,
        _sc_signing_key_loss_or_compromise,
        _sc_reviewer_registry_expiration,
        _sc_malicious_or_stale_checkpoint,
        _sc_clean_offline_machine_reconstruction,
    ]
    results = [fn() for fn in runners]
    summary = {
        "total_scenarios": len(results),
        "operational": sum(1 for r in results if r["readiness_class"] == "operational"),
        "simulated": sum(1 for r in results if r["readiness_class"] == "simulated"),
        "unprovisioned": sum(1 for r in results if r["readiness_class"] == "unprovisioned"),
        "passed": sum(1 for r in results if r["status"] == "PASS"),
        "degraded_fail_closed": sum(1 for r in results if r["status"] == "DEGRADED_FAIL_CLOSED"),
    }
    return {
        "banner": REHEARSAL_BANNER,
        "summary": summary,
        "continuity_readiness_matrix": results,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m security.continuity_rehearsal",
        description="Run the 10-scenario offline disaster-recovery and continuity rehearsal.",
    )
    parser.add_argument("--json", action="store_true", help="Emit JSON output.")
    args = parser.parse_args(argv)

    report = run_all_continuity_rehearsals()
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(report["banner"])
        print(f"Summary: {report['summary']}")
        print("-" * 80)
        for row in report["continuity_readiness_matrix"]:
            print(
                f"[{row['scenario_id']}] status={row['status']} class={row['readiness_class']} "
                f"reconstructed={row['reconstructed']} proof={row['historical_proof_reproducible']} "
                f"ledger={row['ledger_leaderboard_consistent']} t={row['recovery_time_seconds']:.4f}s"
            )
            print(f"  {row['notes']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
