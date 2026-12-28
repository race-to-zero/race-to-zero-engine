# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Tests for signed continuity manifest, CLI subcommands, and domain-loss key pinning."""

from __future__ import annotations

import copy
import io
import json
from contextlib import redirect_stdout
from pathlib import Path
import tempfile
import unittest

from security.instructions import (
    InstructionManifestError,
    PinnedProjectTrust,
    sign_instruction_manifest,
    verify_instruction_against_pinned_trust,
)
from security.site_origin import CANONICAL_PROMPT_SENTENCE, CANONICAL_SITE_ORIGIN
from transparency.cas import canonical_json_bytes, sha256_bytes
from transparency.cli import main as rtz_main
from transparency.continuity import (
    DEFAULT_CONTINUITY_MANIFEST,
    load_continuity_manifest,
    sign_continuity_manifest,
    verify_continuity_manifest,
)
from transparency.signing import (
    ALG_ED25519,
    ALG_HYBRID,
    ALG_ML_DSA_65,
    generate_ed25519_keypair,
    generate_ml_dsa_65_keypair,
    supports_ml_dsa_65,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestContinuityManifest(unittest.TestCase):
    def test_genesis_manifest_schema_policy_digests_and_honesty(self) -> None:
        manifest = load_continuity_manifest(DEFAULT_CONTINUITY_MANIFEST)
        self.assertEqual(manifest["schema_version"], "rtz-continuity-manifest-v1")
        self.assertEqual(manifest["canonical_project_id"], "race-to-zero/v1")
        self.assertEqual(manifest["canonical_origin"], "https://racetozero.dev/")
        self.assertEqual(manifest["signatures"], [])
        self.assertEqual(manifest["signing_keys"]["provisioned_key_count"], 0)
        self.assertFalse(manifest["latest_checkpoint"]["witnessed_by_external"])
        for m in manifest["mirrors"]:
            self.assertEqual(m["status"], "planned_unprovisioned")
            self.assertIsNone(m["url"])
            self.assertIs(m["auto_trust_on_primary_outage"], False)

        res = verify_continuity_manifest(manifest, repo_root=REPO_ROOT, require_signature=False)
        self.assertTrue(res["ok"], res["errors"])
        self.assertEqual(res["status"], "unsigned_genesis")
        self.assertEqual(res["signature_status"], "unsigned_genesis")
        self.assertNotEqual(res["signature_status"], "signed_verified")
        self.assertTrue(all(res["policy_checks"].values()))

        req_sig = verify_continuity_manifest(manifest, repo_root=REPO_ROOT, require_signature=True)
        self.assertFalse(req_sig["ok"])
        self.assertIn("continuity_manifest_unsigned", req_sig["errors"])

    def test_rejects_auto_trust_unapproved_origin_and_tampered_policy_digest(self) -> None:
        manifest = load_continuity_manifest(DEFAULT_CONTINUITY_MANIFEST)

        bad_auto = copy.deepcopy(manifest)
        bad_auto["mirrors"][0]["auto_trust_on_primary_outage"] = True
        r_auto = verify_continuity_manifest(bad_auto, repo_root=REPO_ROOT)
        self.assertFalse(r_auto["ok"])
        self.assertTrue(any("mirror_auto_trust_forbidden" in e for e in r_auto["errors"]))

        bad_url = copy.deepcopy(manifest)
        bad_url["mirrors"][0]["url"] = "https://hypothetical.example/mirror"
        r_url = verify_continuity_manifest(bad_url, repo_root=REPO_ROOT)
        self.assertFalse(r_url["ok"])
        self.assertTrue(any("unprovisioned_mirror_must_have_null_url" in e for e in r_url["errors"]))

        r_origin = verify_continuity_manifest(
            manifest, repo_root=REPO_ROOT, replacement_origin="https://evil-replacement.example/"
        )
        self.assertFalse(r_origin["ok"])
        self.assertTrue(any("unapproved_replacement_origin" in e for e in r_origin["errors"]))

        r_legacy = verify_continuity_manifest(
            manifest, repo_root=REPO_ROOT, replacement_origin="https://race-to-zero.github.io/"
        )
        self.assertTrue(r_legacy["ok"], r_legacy["errors"])

        bad_dig = copy.deepcopy(manifest)
        bad_dig["policies"]["reviewer_registry"]["sha256"] = "0" * 64
        r_dig = verify_continuity_manifest(bad_dig, repo_root=REPO_ROOT)
        self.assertFalse(r_dig["ok"])
        self.assertTrue(any("policy_digest_mismatch:policies.reviewer_registry" in e for e in r_dig["errors"]))

    def test_ephemeral_ed25519_and_hybrid_signing(self) -> None:
        manifest = load_continuity_manifest(DEFAULT_CONTINUITY_MANIFEST)
        with tempfile.TemporaryDirectory(prefix="rtz_test_cont_") as td:
            tmp = Path(td)
            ed_priv, ed_pub = generate_ed25519_keypair(tmp, "ed-cont-1")
            kr_ed = {
                "schema_version": "rtz-keyring-v1",
                "keys": [
                    {
                        "key_id": "ed-cont-1",
                        "algorithm": ALG_ED25519,
                        "roles": ["checkpoint_signer"],
                        "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                        "status": "active",
                        "revoked_at_utc": None,
                    }
                ],
            }
            signed_ed = sign_continuity_manifest(manifest, ed_priv, "ed-cont-1", algorithm=ALG_ED25519)
            ver_ed = verify_continuity_manifest(signed_ed, repo_root=REPO_ROOT, keyring=kr_ed, require_signature=True)
            self.assertTrue(ver_ed["ok"], ver_ed["errors"])
            self.assertEqual(ver_ed["signature_status"], "signed_verified")
            self.assertEqual(ver_ed["verified_signatures"], 1)

            # Tampering after signing must fail closed.
            tampered = copy.deepcopy(signed_ed)
            tampered["manifest_version"] = 99
            ver_tampered = verify_continuity_manifest(tampered, repo_root=REPO_ROOT, keyring=kr_ed, require_signature=True)
            self.assertFalse(ver_tampered["ok"])

            # Revoked key must fail closed.
            kr_rev = copy.deepcopy(kr_ed)
            kr_rev["keys"][0]["status"] = "revoked"
            kr_rev["keys"][0]["revoked_at_utc"] = "2026-12-28T17:45:00Z"
            ver_rev = verify_continuity_manifest(signed_ed, repo_root=REPO_ROOT, keyring=kr_rev, require_signature=True)
            self.assertFalse(ver_rev["ok"])

            if supports_ml_dsa_65():
                pq_priv, pq_pub = generate_ml_dsa_65_keypair(tmp, "pq-cont-1")
                kr_hyb = {
                    "schema_version": "rtz-keyring-v1",
                    "keys": kr_ed["keys"] + [
                        {
                            "key_id": "pq-cont-1",
                            "algorithm": ALG_ML_DSA_65,
                            "roles": ["checkpoint_signer"],
                            "public_key_pem": pq_pub.read_text(encoding="utf-8"),
                            "status": "active",
                            "revoked_at_utc": None,
                        }
                    ],
                }
                signed_hyb = sign_continuity_manifest(
                    manifest,
                    ed_priv,
                    "ed-cont-1",
                    algorithm=ALG_HYBRID,
                    pq_private_key_path=pq_priv,
                    pq_key_id="pq-cont-1",
                )
                ver_hyb = verify_continuity_manifest(signed_hyb, repo_root=REPO_ROOT, keyring=kr_hyb, require_signature=True)
                self.assertTrue(ver_hyb["ok"], ver_hyb["errors"])
                self.assertEqual(ver_hyb["signature_status"], "signed_verified")

    def test_cli_continuity_subcommands(self) -> None:
        for cmd, expected_rc in (
            (["continuity", "show", "--json"], 0),
            (["continuity", "status", "--json"], 0),
            (["continuity", "verify", "--json"], 0),
            (["continuity", "verify", "--require-signature", "--json"], 1),
        ):
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = rtz_main(cmd)
            self.assertEqual(rc, expected_rc, cmd)
            parsed = json.loads(buf.getvalue())
            if cmd[1] == "verify" and "--require-signature" not in cmd:
                self.assertEqual(parsed["signature_status"], "unsigned_genesis")

    def test_domain_loss_pinned_trust_in_instructions(self) -> None:
        with tempfile.TemporaryDirectory(prefix="rtz_pin_") as td:
            tmp = Path(td)
            ed_priv, ed_pub = generate_ed25519_keypair(tmp, "ed-pin-1")
            atk_priv, atk_pub = generate_ed25519_keypair(tmp, "ed-atk-1")
            keyring = {
                "schema_version": "rtz-keyring-v1",
                "keys": [
                    {
                        "key_id": "ed-pin-1",
                        "algorithm": ALG_ED25519,
                        "roles": ["instruction_signer"],
                        "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                        "status": "active",
                        "revoked_at_utc": None,
                    }
                ],
            }
            pinned = PinnedProjectTrust(
                canonical_project_id="race-to-zero/v1",
                canonical_origin=CANONICAL_SITE_ORIGIN,
                trusted_keyring_sha256=sha256_bytes(canonical_json_bytes(keyring)),
            )
            good = sign_instruction_manifest(
                origin=CANONICAL_SITE_ORIGIN,
                instruction_text=CANONICAL_PROMPT_SENTENCE,
                version=1,
                issued_utc="2026-12-28T17:00:00Z",
                expires_utc="2027-01-28T17:00:00Z",
                key_id="ed-pin-1",
                private_key_path=ed_priv,
                algorithm=ALG_ED25519,
            )
            res = verify_instruction_against_pinned_trust(
                good,
                pinned,
                local_trust_keyring=keyring,
                instruction_text=CANONICAL_PROMPT_SENTENCE,
                now_utc="2026-12-28T17:30:00Z",
            )
            self.assertTrue(res["pinned_trust_verified"])
            self.assertTrue(res["domain_matches_primary"])

            # Hijacked domain rejected even if signed with the same key.
            hijack = sign_instruction_manifest(
                origin="https://hijacked-racetozero.example/",
                instruction_text=CANONICAL_PROMPT_SENTENCE,
                version=1,
                issued_utc="2026-12-28T17:00:00Z",
                expires_utc="2027-01-28T17:00:00Z",
                key_id="ed-pin-1",
                private_key_path=ed_priv,
                algorithm=ALG_ED25519,
            )
            with self.assertRaises(InstructionManifestError):
                verify_instruction_against_pinned_trust(
                    hijack,
                    pinned,
                    local_trust_keyring=keyring,
                    instruction_text=CANONICAL_PROMPT_SENTENCE,
                    now_utc="2026-12-28T17:30:00Z",
                )

            # Attacker-substituted keyring rejected by pinned SHA-256 digest.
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
            forged = sign_instruction_manifest(
                origin=CANONICAL_SITE_ORIGIN,
                instruction_text=CANONICAL_PROMPT_SENTENCE,
                version=1,
                issued_utc="2026-12-28T17:00:00Z",
                expires_utc="2027-01-28T17:00:00Z",
                key_id="ed-atk-1",
                private_key_path=atk_priv,
                algorithm=ALG_ED25519,
            )
            with self.assertRaises(InstructionManifestError):
                verify_instruction_against_pinned_trust(
                    forged,
                    pinned,
                    local_trust_keyring=atk_kr,
                    instruction_text=CANONICAL_PROMPT_SENTENCE,
                    now_utc="2026-12-28T17:30:00Z",
                )

    def test_invalid_signatures_and_continuity_cannot_bypass_pinned_trust(self) -> None:
        manifest = load_continuity_manifest(DEFAULT_CONTINUITY_MANIFEST)
        # Non-empty unverified / malformed signature entries MUST report ok=False and invalid_signature.
        bad_sig = copy.deepcopy(manifest)
        bad_sig["signatures"] = [
            {
                "algorithm": ALG_ED25519,
                "key_id": "ed-fake-1",
                "payload_sha256": "0" * 64,
                "sig_b64": "AAAAAAAAAAAAAAAAAAAAAA==",
            }
        ]
        r_no_kr = verify_continuity_manifest(bad_sig, repo_root=REPO_ROOT, keyring=None)
        self.assertFalse(r_no_kr["ok"])
        self.assertEqual(r_no_kr["signature_status"], "invalid_signature")
        self.assertNotEqual(r_no_kr["signature_status"], "signed_verified")

        r_bad_kr = verify_continuity_manifest(
            bad_sig,
            repo_root=REPO_ROOT,
            keyring={"schema_version": "rtz-keyring-v1", "keys": []},
        )
        self.assertFalse(r_bad_kr["ok"])
        self.assertEqual(r_bad_kr["signature_status"], "invalid_signature")
        self.assertNotEqual(r_bad_kr["signature_status"], "signed_verified")

        bad_type = copy.deepcopy(manifest)
        bad_type["signatures"] = "not-a-list"  # type: ignore[assignment]
        r_bad_type = verify_continuity_manifest(bad_type, repo_root=REPO_ROOT)
        self.assertFalse(r_bad_type["ok"])
        self.assertEqual(r_bad_type["signature_status"], "invalid_signature")

        # continuity_manifest.json and snapshot.continuity MUST NOT work as agent instructions or bypass PinnedProjectTrust.
        with tempfile.TemporaryDirectory(prefix="rtz_cont_instr_") as td:
            _, ed_pub = generate_ed25519_keypair(Path(td), "ed-pin-2")
            keyring = {
                "schema_version": "rtz-keyring-v1",
                "keys": [
                    {
                        "key_id": "ed-pin-2",
                        "algorithm": ALG_ED25519,
                        "roles": ["instruction_signer"],
                        "public_key_pem": ed_pub.read_text(encoding="utf-8"),
                        "status": "active",
                        "revoked_at_utc": None,
                    }
                ],
            }
            pinned = PinnedProjectTrust(
                canonical_project_id="race-to-zero/v1",
                canonical_origin=CANONICAL_SITE_ORIGIN,
                trusted_keyring_sha256=sha256_bytes(canonical_json_bytes(keyring)),
            )
            with self.assertRaises(InstructionManifestError):
                verify_instruction_against_pinned_trust(
                    manifest,
                    pinned,
                    local_trust_keyring=keyring,
                    now_utc="2026-12-28T17:30:00Z",
                )
            with self.assertRaises(InstructionManifestError):
                verify_instruction_against_pinned_trust(
                    {"continuity": manifest, "origin": CANONICAL_SITE_ORIGIN},
                    pinned,
                    local_trust_keyring=keyring,
                    now_utc="2026-12-28T17:30:00Z",
                )


if __name__ == "__main__":
    unittest.main()
