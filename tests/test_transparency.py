# Copyright 2026 Race to Zero contributors
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive tests for Race to Zero public cryptographic transparency layer.

Uses ephemeral temporary directories for all generated Ed25519 / ML-DSA-65 keys;
all private keys are destroyed in tearDown. ZERO private keys are ever committed.
"""

from __future__ import annotations

import base64
import copy
import hashlib
import io
import json
import os
import pathlib
import re
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest import mock

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from checkers.bean import sbean  # noqa: E402
from transparency import BENCHMARK_INTEGRITY_DISCLAIMER, TRANSPARENCY_ORIGIN  # noqa: E402
from transparency import cas, checkpoint, cli, log, signing  # noqa: E402

ZERO_HASH = "0" * 64
DUMMY_SPEC_SHA = hashlib.sha256(b"spec-v1").hexdigest()
EMPTY_ROOT_B64 = base64.b64encode(hashlib.sha256(b"").digest()).decode("ascii")


def _make_keyring_doc(entries: list[dict]) -> dict:
    return {
        "schema_version": signing.KEYRING_SCHEMA_VERSION,
        "status": "test_ephemeral",
        "recommended_algorithm": signing.RECOMMENDED_ALGORITHM,
        "keys": entries,
    }


def _keyring_entry(
    key_id: str,
    pub_path: pathlib.Path,
    roles: list[str],
    algorithm: str = signing.ALG_ED25519,
    status: str = "active",
    revoked_at_utc: str | None = None,
) -> dict:
    return {
        "key_id": key_id,
        "algorithm": algorithm,
        "roles": roles,
        "public_key_pem": pub_path.read_text(encoding="utf-8"),
        "status": status,
        "revoked_at_utc": revoked_at_utc,
    }


def _run_cli(argv: list[str]) -> tuple[int, dict]:
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = cli.main(argv)
    return rc, json.loads(buf.getvalue())


class TestCAS(unittest.TestCase):
    """Content-addressed storage and discovery record invariants."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="rtz_test_cas_")
        self.store = cas.ContentStore(pathlib.Path(self.tmp.name))

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_discovery_id_validation(self) -> None:
        self.assertEqual(cas.format_discovery_id(1), "RTZ-000001")
        self.assertEqual(cas.format_discovery_id(184), "RTZ-000184")
        self.assertEqual(cas.format_discovery_id(1_234_567), "RTZ-1234567")
        for bad in ("RTZ-12345", "rtz-000001", "RTZ-00000A", "../RTZ-000001", 184):
            with self.assertRaises(cas.CASError):
                cas.validate_discovery_id(bad)

    def test_rtz_000184_cas_roundtrip_and_tamper_detection(self) -> None:
        plan_obj = {
            "race_id": "demo-spmv",
            "spec_version": 1,
            "parent_id": None,
            "plan": {"order": [0, 2, 6, 3, 4, 7, 1, 5]},
        }
        src_sha = self.store.put_json(plan_obj)
        rec = cas.build_discovery_record(
            discovery_id="RTZ-000184",
            event_type="discovery",
            owner_id="12345",
            owner_handle="alice",
            agent_name="WREN",
            slot=1,
            race_id="demo-spmv",
            spec_version=1,
            spec_sha256=DUMMY_SPEC_SHA,
            source_kind="json_plan",
            source_sha256=src_sha,
            source_ref="plans/n03-example.json",
            timestamp_utc="2026-12-28T14:00:00Z",
        )
        digest = self.store.put_json(rec)
        loaded = self.store.get_json(digest)
        self.assertEqual(loaded, rec)
        self.assertEqual(loaded["discovery_id"], "RTZ-000184")

        # Tamper with stored object bytes and verify CASTamperError.
        obj_path = self.store.object_path(digest)
        obj_path.write_bytes(obj_path.read_bytes().replace(b"WREN", b"CROW"))
        with self.assertRaises(cas.CASTamperError):
            self.store.get_json(digest)

    def test_path_traversal_and_symlink_blocked(self) -> None:
        for bad in ("../" * 5 + "etc/passwd", "A" * 64, "a" * 63):
            with self.assertRaises(cas.CASError):
                self.store.object_path(bad)
        fake_digest = "ab" + "0" * 62
        target = pathlib.Path(self.tmp.name) / "outside.json"
        target.write_text("{}", encoding="utf-8")
        obj_path = self.store.objects_dir / "ab" / f"{fake_digest}.json"
        obj_path.parent.mkdir(parents=True, exist_ok=True)
        os.symlink(target, obj_path)
        with self.assertRaises(cas.CASError):
            self.store.object_path(fake_digest)

    def test_canonical_json_key_order_independent(self) -> None:
        a = {"b": 1, "a": {"y": 2, "x": "café"}}
        b = {"a": {"x": "café", "y": 2}, "b": 1}
        self.assertEqual(cas.sha256_obj(a), cas.sha256_obj(b))


class TestHashChainAndMerkle(unittest.TestCase):
    """Append-only hash chain and RFC 6962 Merkle inclusion proofs."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="rtz_test_log_")
        self.ledger = pathlib.Path(self.tmp.name) / "ledger.jsonl"

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def _populate(self, count: int) -> list[dict]:
        events = []
        for i in range(1, count + 1):
            content_sha = hashlib.sha256(f"obj-{i}".encode()).hexdigest()
            ev = log.append_event(
                self.ledger,
                discovery_id=cas.format_discovery_id(i),
                event_type="discovery",
                content_sha256=content_sha,
                timestamp_utc=f"2026-12-28T14:00:{i:02d}Z",
                payload={"index": i},
            )
            events.append(ev)
        return events

    def test_empty_tree_root(self) -> None:
        self.assertEqual(
            log.EMPTY_TREE_ROOT,
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        )
        self.assertEqual(log.compute_merkle_root([]), log.EMPTY_TREE_ROOT)
        self.assertEqual(EMPTY_ROOT_B64, "47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU=")

    def test_hash_chain_tamper_reorder_truncate_rejected(self) -> None:
        events = self._populate(5)
        ok, errs = log.verify_hash_chain(events)
        self.assertTrue(ok, errs)

        # Payload tamper.
        tampered = copy.deepcopy(events)
        tampered[2]["payload"]["index"] = 999
        ok, _ = log.verify_hash_chain(tampered)
        self.assertFalse(ok)

        # Reorder.
        reordered = [events[1], events[0], *events[2:]]
        ok, _ = log.verify_hash_chain(reordered)
        self.assertFalse(ok)

        # Deletion / gap.
        deleted = [events[0], *events[2:]]
        ok, _ = log.verify_hash_chain(deleted)
        self.assertFalse(ok)

        # Truncation via prefix consistency.
        ok, _ = log.verify_prefix_consistency(events, events[:3])
        self.assertFalse(ok)

        # Prefix rewrite rejected.
        rewritten = copy.deepcopy(events)
        rewritten[1]["payload"]["index"] = 777
        rewritten[1]["event_sha256"] = log.compute_event_sha256(rewritten[1])
        for k in range(2, len(rewritten)):
            rewritten[k]["prev_event_sha256"] = rewritten[k - 1]["event_sha256"]
            rewritten[k]["event_sha256"] = log.compute_event_sha256(rewritten[k])
        ok, _ = log.verify_prefix_consistency(events[:2], rewritten)
        self.assertFalse(ok)

    def test_merkle_inclusion_proofs_various_sizes(self) -> None:
        for size in (1, 2, 3, 5, 8):
            leaves = [hashlib.sha256(f"leaf-{size}-{i}".encode()).digest() for i in range(size)]
            root = log.compute_merkle_root(leaves)
            for idx in range(size):
                proof = log.compute_inclusion_proof(leaves, idx)
                self.assertTrue(
                    log.verify_inclusion_proof(leaves[idx], idx, size, proof, root),
                    msg=f"Failed valid proof for size={size}, idx={idx}",
                )
                # Mutated leaf must fail.
                bad_leaf = bytes([leaves[idx][0] ^ 0xFF]) + leaves[idx][1:]
                self.assertFalse(
                    log.verify_inclusion_proof(bad_leaf, idx, size, proof, root)
                )
                # Mutated sibling or flipped position must fail when proof non-empty.
                if proof:
                    bad_proof = copy.deepcopy(proof)
                    bad_proof[0]["position"] = (
                        "left" if bad_proof[0]["position"] == "right" else "right"
                    )
                    self.assertFalse(
                        log.verify_inclusion_proof(leaves[idx], idx, size, bad_proof, root)
                    )
                    bad_proof2 = copy.deepcopy(proof)
                    bad_proof2[0]["hash"] = ZERO_HASH
                    self.assertFalse(
                        log.verify_inclusion_proof(leaves[idx], idx, size, bad_proof2, root)
                    )
                    # Truncated proof must fail.
                    self.assertFalse(
                        log.verify_inclusion_proof(leaves[idx], idx, size, proof[:-1], root)
                    )


class TestSigningAndCheckpoints(unittest.TestCase):
    """Ed25519, NIST FIPS 204 ML-DSA-65, hybrid, revocation, role, and checkpoint checks."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="rtz_test_sig_")
        self.td = pathlib.Path(self.tmp.name)
        self.ed_ver_priv, self.ed_ver_pub = signing.generate_ed25519_keypair(self.td, "ver-ed-1")
        self.ed_bench_priv, self.ed_bench_pub = signing.generate_ed25519_keypair(self.td, "bench-ed-1")
        self.ed_cp_priv, self.ed_cp_pub = signing.generate_ed25519_keypair(self.td, "cp-ed-1")
        self.ed_rev_priv, self.ed_rev_pub = signing.generate_ed25519_keypair(self.td, "ver-ed-rev")

        self.entries = [
            _keyring_entry("ver-ed-1", self.ed_ver_pub, ["verifier"]),
            _keyring_entry("bench-ed-1", self.ed_bench_pub, ["benchmark_operator"]),
            _keyring_entry("cp-ed-1", self.ed_cp_pub, ["checkpoint_signer"]),
            _keyring_entry(
                "ver-ed-rev",
                self.ed_rev_pub,
                ["verifier"],
                status="revoked",
                revoked_at_utc="2026-12-28T13:00:00Z",
            ),
        ]
        self.keyring = _make_keyring_doc(self.entries)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def _sample_ver_receipt(self, key_id: str = "ver-ed-1") -> dict:
        return signing.build_verification_receipt(
            discovery_id="RTZ-000184",
            race_id="demo-spmv",
            spec_version=1,
            spec_sha256=DUMMY_SPEC_SHA,
            source_kind="json_plan",
            source_sha256=hashlib.sha256(b"plan").hexdigest(),
            proof_engine="lean4",
            accepted=True,
            cost=12,
            theorem="RaceToZero.N03.checkN03_full_sound",
            axioms=["Quot.sound", "propext"],
            lean_version="4.14.0",
            assumptions=["Lean 4.14.0 kernel trusted."],
            verifier_key_id=key_id,
            timestamp_utc="2026-12-28T14:00:00Z",
        )

    def _sample_bench_receipt(self, key_id: str = "bench-ed-1") -> dict:
        return signing.build_benchmark_receipt(
            discovery_id="RTZ-000184",
            race_id="demo-spmv",
            spec_version=1,
            spec_sha256=DUMMY_SPEC_SHA,
            source_sha256=hashlib.sha256(b"plan").hexdigest(),
            operator_id="op-pilot-1",
            hardware_class="reference-gpu",
            precision="bf16",
            workload_suite="demo-only",
            includes_backward=False,
            metrics={"median_ratio": 1.0},
            status="provisional",
            operator_key_id=key_id,
            timestamp_utc="2026-12-28T14:01:00Z",
        )

    def test_ed25519_receipts_roles_revocation_and_disclaimer(self) -> None:
        vrec = signing.sign_receipt(self._sample_ver_receipt(), self.ed_ver_priv, "ver-ed-1")
        ok, err = signing.verify_receipt_signature(vrec, self.keyring, "verifier")
        self.assertTrue(ok, err)

        # Role mismatch: verifier key cannot satisfy benchmark_operator role.
        ok, err = signing.verify_receipt_signature(vrec, self.keyring, "benchmark_operator")
        self.assertFalse(ok)
        self.assertIn("not authorized", (err or "").lower())

        # Tampered payload fails.
        tampered = copy.deepcopy(vrec)
        tampered["cost"] = 1
        ok, _ = signing.verify_receipt_signature(tampered, self.keyring, "verifier")
        self.assertFalse(ok)

        # Revoked key rejected.
        rev_rec = signing.sign_receipt(
            self._sample_ver_receipt("ver-ed-rev"), self.ed_rev_priv, "ver-ed-rev"
        )
        ok, err = signing.verify_receipt_signature(rev_rec, self.keyring, "verifier")
        self.assertFalse(ok)
        self.assertIn("revoked", (err or "").lower())

        # Benchmark receipt enforces mandatory verbatim disclaimer.
        brec = signing.sign_receipt(self._sample_bench_receipt(), self.ed_bench_priv, "bench-ed-1")
        self.assertEqual(brec["disclaimer"], BENCHMARK_INTEGRITY_DISCLAIMER)
        ok, err = signing.verify_receipt_signature(brec, self.keyring, "benchmark_operator")
        self.assertTrue(ok, err)

        bad_disc = copy.deepcopy(brec)
        bad_disc["disclaimer"] = "Independent proof verified."
        ok, err = signing.verify_receipt_signature(bad_disc, self.keyring, "benchmark_operator")
        self.assertFalse(ok)
        self.assertIn("disclaimer", (err or "").lower())

    def test_keyring_rejects_private_key_material(self) -> None:
        bad_kr = self.td / "bad_keyring.json"
        bad_kr.write_text(
            json.dumps(_make_keyring_doc([{
                "key_id": "bad",
                "algorithm": "Ed25519",
                "roles": ["verifier"],
                "public_key_pem": self.ed_ver_priv.read_text(encoding="utf-8"),
                "status": "active",
                "revoked_at_utc": None,
            }])),
            encoding="utf-8",
        )
        with self.assertRaises(signing.SigningError):
            signing.load_keyring(bad_kr)

    def test_checkpoint_split_view_and_rewrite_detection(self) -> None:
        ledger = self.td / "ledger.jsonl"
        ev1 = log.append_event(
            ledger,
            discovery_id="RTZ-000001",
            event_type="discovery",
            content_sha256=hashlib.sha256(b"d1").hexdigest(),
            timestamp_utc="2026-12-28T14:00:01Z",
            payload={},
        )
        cp1 = checkpoint.create_checkpoint(
            [ev1], "2026-12-28T14:00:02Z", private_key_path=self.ed_cp_priv, key_id="cp-ed-1"
        )
        ev2 = log.append_event(
            ledger,
            discovery_id="RTZ-000002",
            event_type="discovery",
            content_sha256=hashlib.sha256(b"d2").hexdigest(),
            timestamp_utc="2026-12-28T14:00:03Z",
            payload={},
        )
        cp2 = checkpoint.create_checkpoint(
            [ev1, ev2], "2026-12-28T14:00:04Z", private_key_path=self.ed_cp_priv, key_id="cp-ed-1"
        )

        # Valid monotonic progression.
        ok, errs = checkpoint.detect_history_rewrite(cp1, cp2, [ev1, ev2], self.keyring)
        self.assertTrue(ok, errs)

        # Non-monotonic shrinkage rejected.
        ok, errs = checkpoint.detect_history_rewrite(cp2, cp1, [ev1, ev2], self.keyring)
        self.assertFalse(ok)
        self.assertTrue(any("non-monotonic" in e.lower() for e in errs), errs)

        # Split-view fork at tree_size=1 rejected.
        fork_ev1 = log.build_log_event(
            seq=1,
            prev_event_sha256=ZERO_HASH,
            discovery_id="RTZ-000001",
            event_type="discovery",
            content_sha256=hashlib.sha256(b"FORK").hexdigest(),
            timestamp_utc="2026-12-28T14:00:01Z",
            payload={},
        )
        cp1_fork = checkpoint.create_checkpoint(
            [fork_ev1], "2026-12-28T14:00:02Z", private_key_path=self.ed_cp_priv, key_id="cp-ed-1"
        )
        ok, errs = checkpoint.detect_history_rewrite(cp1, cp1_fork, None, self.keyring)
        self.assertFalse(ok)
        self.assertTrue(any("split-view" in e.lower() for e in errs), errs)

        # Unsigned non-genesis checkpoint rejected.
        cp_unsigned = checkpoint.create_checkpoint([ev1], "2026-12-28T14:00:02Z")
        ok, _, errs = checkpoint.verify_checkpoint(cp_unsigned, self.keyring, require_signature=True)
        self.assertFalse(ok)
        self.assertTrue(any("unsigned" in e.lower() for e in errs), errs)

        # Log rewritten past event fails against cp1.
        ok, errs = checkpoint.detect_history_rewrite(cp1, cp2, [fork_ev1, ev2], self.keyring)
        self.assertFalse(ok)

    def test_pq_fail_closed_when_openssl_lacks_ml_dsa_65(self) -> None:
        """Unskipped test: older OpenSSL (< 3.5) MUST fail closed on ML-DSA-65 / hybrid."""
        fake_pq_pub = "-----BEGIN PUBLIC KEY-----\nMCowBQYDK2VwAyEAFAKE\n-----END PUBLIC KEY-----\n"
        kr = _make_keyring_doc([
            _keyring_entry("ver-ed-1", self.ed_ver_pub, ["verifier"], signing.ALG_ED25519),
            {
                "key_id": "ver-pq-1",
                "algorithm": signing.ALG_ML_DSA_65,
                "roles": ["verifier", "checkpoint_signer"],
                "public_key_pem": fake_pq_pub,
                "status": "active",
                "revoked_at_utc": None,
            },
        ])
        fake_pq_sig = base64.b64encode(b"\x01" * 3309).decode("ascii")
        rec_pq = self._sample_ver_receipt("ver-pq-1")
        rec_pq["signature"] = {
            "algorithm": signing.ALG_ML_DSA_65,
            "key_id": "ver-pq-1",
            "sig_b64": fake_pq_sig,
        }
        rec_hybrid = self._sample_ver_receipt("ver-ed-1")
        rec_hybrid["signature"] = {
            "algorithm": signing.ALG_HYBRID,
            "signatures": [
                {"algorithm": signing.ALG_ED25519, "key_id": "ver-ed-1", "sig_b64": base64.b64encode(b"\x02" * 64).decode("ascii")},
                {"algorithm": signing.ALG_ML_DSA_65, "key_id": "ver-pq-1", "sig_b64": fake_pq_sig},
            ],
        }
        cp_pq = (
            f"{TRANSPARENCY_ORIGIN}\n"
            f"0\n"
            f"{EMPTY_ROOT_B64}\n"
            f"timestamp=2026-12-28T14:00:00Z\n"
            f"head_event_sha256={ZERO_HASH}\n"
            f"\n"
            f"— ver-pq-1 {fake_pq_sig}\n"
        )

        with mock.patch.object(signing, "supports_ml_dsa_65", return_value=False), \
             mock.patch.object(checkpoint, "supports_ml_dsa_65", return_value=False):
            ok, err = signing.verify_receipt_signature(rec_pq, kr, "verifier")
            self.assertFalse(ok)
            self.assertEqual(err, signing.ML_DSA_65_REQUIRED_MSG)

            ok, err = signing.verify_receipt_signature(rec_hybrid, kr, "verifier")
            self.assertFalse(ok)
            self.assertEqual(err, signing.ML_DSA_65_REQUIRED_MSG)

            ok, _, errs = checkpoint.verify_checkpoint(cp_pq, kr, require_signature=True)
            self.assertFalse(ok)
            self.assertTrue(any(signing.ML_DSA_65_REQUIRED_MSG in e for e in errs), errs)

    @unittest.skipUnless(
        signing.supports_ml_dsa_65(),
        "Host OpenSSL lacks NIST FIPS 204 ML-DSA-65 (requires OpenSSL >= 3.5)",
    )
    def test_ml_dsa_65_and_hybrid_live(self) -> None:
        pq_ver_priv, pq_ver_pub = signing.generate_ml_dsa_65_keypair(self.td, "ver-pq-1")
        pq_cp_priv, pq_cp_pub = signing.generate_ml_dsa_65_keypair(self.td, "cp-pq-1")
        pq_rev_priv, pq_rev_pub = signing.generate_ml_dsa_65_keypair(self.td, "ver-pq-rev")

        kr = _make_keyring_doc(self.entries + [
            _keyring_entry("ver-pq-1", pq_ver_pub, ["verifier"], signing.ALG_ML_DSA_65),
            _keyring_entry("cp-pq-1", pq_cp_pub, ["checkpoint_signer"], signing.ALG_ML_DSA_65),
            _keyring_entry(
                "ver-pq-rev",
                pq_rev_pub,
                ["verifier"],
                signing.ALG_ML_DSA_65,
                status="revoked",
                revoked_at_utc="2026-12-28T13:30:00Z",
            ),
        ])

        # Raw ML-DSA-65 sign/verify (3,309-byte FIPS 204 signature).
        msg = b"Race to Zero NIST FIPS 204 test"
        sig = signing.sign_bytes(msg, pq_ver_priv, algorithm=signing.ALG_ML_DSA_65)
        self.assertEqual(len(sig), 3309)
        self.assertTrue(signing.verify_signature(msg, sig, pq_ver_pub, algorithm=signing.ALG_ML_DSA_65))
        self.assertFalse(
            signing.verify_signature(msg + b"!", sig, pq_ver_pub, algorithm=signing.ALG_ML_DSA_65)
        )

        # Single ML-DSA-65 signed receipt.
        rec_pq = signing.sign_receipt(
            self._sample_ver_receipt("ver-pq-1"),
            pq_ver_priv,
            "ver-pq-1",
            algorithm=signing.ALG_ML_DSA_65,
        )
        ok, err = signing.verify_receipt_signature(rec_pq, kr, "verifier")
        self.assertTrue(ok, err)
        tampered_pq = copy.deepcopy(rec_pq)
        tampered_pq["cost"] = 99
        ok, _ = signing.verify_receipt_signature(tampered_pq, kr, "verifier")
        self.assertFalse(ok)

        # Hybrid Ed25519 + ML-DSA-65 signed receipt (BOTH must pass!).
        rec_hyb = signing.sign_receipt(
            self._sample_ver_receipt("ver-ed-1"),
            self.ed_ver_priv,
            "ver-ed-1",
            algorithm=signing.ALG_HYBRID,
            pq_private_key_path=pq_ver_priv,
            pq_key_id="ver-pq-1",
        )
        ok, err = signing.verify_receipt_signature(rec_hyb, kr, "verifier")
        self.assertTrue(ok, err)

        # Tamper Ed25519 leg only -> rejected.
        bad_ed = copy.deepcopy(rec_hyb)
        raw_ed = bytearray(base64.b64decode(bad_ed["signature"]["signatures"][0]["sig_b64"]))
        raw_ed[0] ^= 0x01
        bad_ed["signature"]["signatures"][0]["sig_b64"] = base64.b64encode(bytes(raw_ed)).decode("ascii")
        ok, _ = signing.verify_receipt_signature(bad_ed, kr, "verifier")
        self.assertFalse(ok)

        # Tamper ML-DSA-65 leg only -> rejected.
        bad_pq = copy.deepcopy(rec_hyb)
        raw_pq = bytearray(base64.b64decode(bad_pq["signature"]["signatures"][1]["sig_b64"]))
        raw_pq[0] ^= 0x01
        bad_pq["signature"]["signatures"][1]["sig_b64"] = base64.b64encode(bytes(raw_pq)).decode("ascii")
        ok, _ = signing.verify_receipt_signature(bad_pq, kr, "verifier")
        self.assertFalse(ok)

        # Revoked PQ key in hybrid receipt -> rejected.
        rec_hyb_rev = signing.sign_receipt(
            self._sample_ver_receipt("ver-ed-1"),
            self.ed_ver_priv,
            "ver-ed-1",
            algorithm=signing.ALG_HYBRID,
            pq_private_key_path=pq_rev_priv,
            pq_key_id="ver-pq-rev",
        )
        ok, err = signing.verify_receipt_signature(rec_hyb_rev, kr, "verifier")
        self.assertFalse(ok)
        self.assertIn("revoked", (err or "").lower())

        # Multi-line hybrid C2SP checkpoint.
        ev = log.build_log_event(
            seq=1,
            prev_event_sha256=ZERO_HASH,
            discovery_id="RTZ-000001",
            event_type="discovery",
            content_sha256=hashlib.sha256(b"hyb").hexdigest(),
            timestamp_utc="2026-12-28T14:05:00Z",
            payload={},
        )
        cp_hyb = checkpoint.create_checkpoint(
            [ev],
            "2026-12-28T14:05:01Z",
            private_key_path=self.ed_cp_priv,
            key_id="cp-ed-1",
            algorithm=signing.ALG_HYBRID,
            pq_private_key_path=pq_cp_priv,
            pq_key_id="cp-pq-1",
        )
        parsed = checkpoint.parse_checkpoint(cp_hyb)
        self.assertEqual(len(parsed.signatures), 2)
        ok, _, errs = checkpoint.verify_checkpoint(cp_hyb, kr, require_signature=True, require_hybrid=True)
        self.assertTrue(ok, errs)

        # Dropping PQ signature line fails require_hybrid=True!
        cp_only_ed = "\n".join(cp_hyb.splitlines()[:-1]) + "\n"
        ok, _, errs = checkpoint.verify_checkpoint(cp_only_ed, kr, require_signature=True, require_hybrid=True)
        self.assertFalse(ok)
        self.assertTrue(any("both" in e.lower() for e in errs), errs)


class TestCLIEndToEnd(unittest.TestCase):
    """End-to-end `rtz` CLI tests including real Lean 4 replay and genesis check."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory(prefix="rtz_test_cli_")
        self.td = pathlib.Path(self.tmp.name)
        self.store = cas.ContentStore(self.td)
        self.ledger = self.td / "ledger.jsonl"
        self.keyring_path = self.td / "keyring.json"
        self.cp_path = self.td / "latest.checkpoint"

        self.ed_ver_priv, self.ed_ver_pub = signing.generate_ed25519_keypair(self.td, "ver-ed-1")
        self.ed_bench_priv, self.ed_bench_pub = signing.generate_ed25519_keypair(self.td, "bench-ed-1")
        self.ed_cp_priv, self.ed_cp_pub = signing.generate_ed25519_keypair(self.td, "cp-ed-1")

        entries = [
            _keyring_entry("ver-ed-1", self.ed_ver_pub, ["verifier"]),
            _keyring_entry("bench-ed-1", self.ed_bench_pub, ["benchmark_operator"]),
            _keyring_entry("cp-ed-1", self.ed_cp_pub, ["checkpoint_signer"]),
        ]
        self.use_hybrid = signing.supports_ml_dsa_65()
        if self.use_hybrid:
            self.pq_ver_priv, self.pq_ver_pub = signing.generate_ml_dsa_65_keypair(self.td, "ver-pq-1")
            self.pq_cp_priv, self.pq_cp_pub = signing.generate_ml_dsa_65_keypair(self.td, "cp-pq-1")
            entries.extend([
                _keyring_entry("ver-pq-1", self.pq_ver_pub, ["verifier"], signing.ALG_ML_DSA_65),
                _keyring_entry("cp-pq-1", self.pq_cp_pub, ["checkpoint_signer"], signing.ALG_ML_DSA_65),
            ])
        self.keyring_path.write_text(json.dumps(_make_keyring_doc(entries)), encoding="utf-8")

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def _sign_cp(self, events: list[dict], ts: str) -> str:
        if self.use_hybrid:
            return checkpoint.create_checkpoint(
                events,
                ts,
                private_key_path=self.ed_cp_priv,
                key_id="cp-ed-1",
                algorithm=signing.ALG_HYBRID,
                pq_private_key_path=self.pq_cp_priv,
                pq_key_id="cp-pq-1",
            )
        return checkpoint.create_checkpoint(
            events, ts, private_key_path=self.ed_cp_priv, key_id="cp-ed-1"
        )

    def test_committed_empty_genesis_log_verify(self) -> None:
        rc, out = _run_cli(["log", "verify", "--json"])
        self.assertEqual(rc, 0, out)
        self.assertEqual(out["tree_size"], 0)
        self.assertEqual(out["merkle_root"], log.EMPTY_TREE_ROOT)
        self.assertTrue(out["empty_tree_root_match"])
        self.assertIn("awaiting founder", out["status"].lower())
        self.assertEqual(out["keyring_key_count"], 2)

    def test_verify_rtz_000184_with_real_lean4_replay_correction_and_revocation(self) -> None:
        # Store real N03 example plan (cost 12).
        n03_plan = {
            "race_id": "demo-spmv",
            "spec_version": 1,
            "parent_id": None,
            "plan": {"order": [0, 2, 6, 3, 4, 7, 1, 5]},
        }
        src_sha = self.store.put_json(n03_plan)

        vrec = signing.build_verification_receipt(
            discovery_id="RTZ-000184",
            race_id="demo-spmv",
            spec_version=1,
            spec_sha256=DUMMY_SPEC_SHA,
            source_kind="json_plan",
            source_sha256=src_sha,
            canonical_plan_sha256=src_sha,
            proof_engine="lean4",
            accepted=True,
            cost=12,
            theorem="RaceToZero.N03.checkN03_full_sound",
            axioms=["Quot.sound", "propext"],
            lean_version="4.14.0",
            assumptions=["Lean 4.14.0 kernel trusted."],
            verifier_key_id="ver-ed-1",
            timestamp_utc="2026-12-28T14:10:00Z",
        )
        if self.use_hybrid:
            vrec_signed = signing.sign_receipt(
                vrec,
                self.ed_ver_priv,
                "ver-ed-1",
                algorithm=signing.ALG_HYBRID,
                pq_private_key_path=self.pq_ver_priv,
                pq_key_id="ver-pq-1",
            )
        else:
            vrec_signed = signing.sign_receipt(vrec, self.ed_ver_priv, "ver-ed-1")
        vrec_sha = self.store.put_json(vrec_signed)

        brec = signing.build_benchmark_receipt(
            discovery_id="RTZ-000184",
            race_id="demo-spmv",
            spec_version=1,
            spec_sha256=DUMMY_SPEC_SHA,
            source_sha256=src_sha,
            operator_id="op-1",
            hardware_class="unmeasured-tutorial",
            precision="int",
            workload_suite="demo-spmv",
            includes_backward=False,
            metrics={"note": "tutorial only"},
            status="pending",
            operator_key_id="bench-ed-1",
            timestamp_utc="2026-12-28T14:10:05Z",
        )
        brec_signed = signing.sign_receipt(brec, self.ed_bench_priv, "bench-ed-1")
        brec_sha = self.store.put_json(brec_signed)

        disc_rec = cas.build_discovery_record(
            discovery_id="RTZ-000184",
            event_type="discovery",
            owner_id="1001",
            owner_handle="alice",
            agent_name="WREN",
            slot=1,
            race_id="demo-spmv",
            spec_version=1,
            spec_sha256=DUMMY_SPEC_SHA,
            source_kind="json_plan",
            source_sha256=src_sha,
            source_ref="plans/n03-184.json",
            proof={
                "receipt_sha256": vrec_sha,
                "theorem": "RaceToZero.N03.checkN03_full_sound",
                "axioms": ["Quot.sound", "propext"],
                "cost": 12,
                "lean_version": "4.14.0",
            },
            benchmarks=[{
                "receipt_sha256": brec_sha,
                "operator_id": "op-1",
                "hardware_class": "unmeasured-tutorial",
                "precision": "int",
                "status": "pending",
            }],
            timestamp_utc="2026-12-28T14:10:10Z",
        )
        disc_sha = self.store.put_json(disc_rec)
        ev1 = log.append_event(
            self.ledger,
            discovery_id="RTZ-000184",
            event_type="discovery",
            content_sha256=disc_sha,
            timestamp_utc="2026-12-28T14:10:10Z",
            payload={"source_sha256": src_sha},
        )
        self.cp_path.write_text(self._sign_cp([ev1], "2026-12-28T14:10:11Z"), encoding="utf-8")

        rc, out = _run_cli([
            "verify",
            "RTZ-000184",
            "--ledger", str(self.ledger),
            "--objects", str(self.td),
            "--keyring", str(self.keyring_path),
            "--checkpoint", str(self.cp_path),
            "--replay-lean",
            "--json",
        ])
        self.assertEqual(rc, 0, out)
        self.assertEqual(out["status"], "verified")
        dims = out["dimensions"]
        self.assertEqual(dims["mathematical_correctness"]["status"], "verified_lean4_replay")
        self.assertEqual(dims["mathematical_correctness"]["cost"], 12)
        self.assertEqual(dims["artifact_integrity"]["status"], "passed")
        self.assertTrue(dims["artifact_integrity"]["merkle_inclusion_verified"])
        self.assertEqual(dims["provenance"]["status"], "passed")
        self.assertIn("gh attestation verify", dims["provenance"]["gh_attestation_verify"])
        if self.use_hybrid:
            self.assertEqual(dims["provenance"]["verifier_signature_algorithm"], signing.ALG_HYBRID)
        self.assertEqual(dims["empirical_gpu_performance"]["disclaimer"], BENCHMARK_INTEGRITY_DISCLAIMER)

        # Append linked correction & revocation WITHOUT modifying original event!
        corr_rec = cas.build_discovery_record(
            discovery_id="RTZ-000185",
            event_type="correction",
            owner_id="1002",
            owner_handle="bob",
            agent_name="FINCH",
            slot=1,
            race_id="demo-spmv",
            spec_version=1,
            spec_sha256=DUMMY_SPEC_SHA,
            source_kind="json_plan",
            source_sha256=src_sha,
            corrects_discovery_id="RTZ-000184",
            reason="Updated metadata note only.",
            timestamp_utc="2026-12-28T14:11:00Z",
        )
        corr_sha = self.store.put_json(corr_rec)
        ev2 = log.append_event(
            self.ledger,
            discovery_id="RTZ-000185",
            event_type="correction",
            content_sha256=corr_sha,
            timestamp_utc="2026-12-28T14:11:00Z",
            payload={"corrects_discovery_id": "RTZ-000184", "reason": "Updated metadata note only."},
        )
        rev_rec = cas.build_discovery_record(
            discovery_id="RTZ-000186",
            event_type="revocation",
            owner_id="1002",
            owner_handle="bob",
            agent_name="FINCH",
            slot=1,
            race_id="demo-spmv",
            spec_version=1,
            spec_sha256=DUMMY_SPEC_SHA,
            source_kind="json_plan",
            source_sha256=src_sha,
            revokes_discovery_id="RTZ-000184",
            reason="Synthetic test revocation.",
            timestamp_utc="2026-12-28T14:12:00Z",
        )
        rev_sha = self.store.put_json(rev_rec)
        ev3 = log.append_event(
            self.ledger,
            discovery_id="RTZ-000186",
            event_type="revocation",
            content_sha256=rev_sha,
            timestamp_utc="2026-12-28T14:12:00Z",
            payload={"revokes_discovery_id": "RTZ-000184", "reason": "Synthetic test revocation."},
        )
        self.cp_path.write_text(self._sign_cp([ev1, ev2, ev3], "2026-12-28T14:12:01Z"), encoding="utf-8")

        # Original event preserved verbatim.
        all_events = log.load_log_events(self.ledger)
        self.assertEqual(all_events[0], ev1)

        rc2, out2 = _run_cli([
            "verify",
            "RTZ-000184",
            "--ledger", str(self.ledger),
            "--objects", str(self.td),
            "--keyring", str(self.keyring_path),
            "--checkpoint", str(self.cp_path),
            "--json",
        ])
        self.assertEqual(rc2, 1)
        self.assertEqual(out2["status"], "revoked")
        self.assertTrue(out2["revoked"])
        self.assertEqual(len(out2["corrections"]), 1)
        self.assertEqual(len(out2["revocations"]), 1)

    def test_reconstruct_determinism_and_snapshot_check(self) -> None:
        # Empty genesis reconstruction works cleanly.
        rc1, out1 = _run_cli(["reconstruct", "--json"])
        rc2, out2 = _run_cli(["reconstruct", "--json"])
        self.assertEqual(rc1, 0)
        self.assertEqual(rc2, 0)
        self.assertEqual(out1["projection_sha256"], out2["projection_sha256"])
        self.assertEqual(out1["tree_size"], 0)

        # Synthetic snapshot mismatch fails closed.
        bad_snap = self.td / "bad_snapshot.json"
        bad_snap.write_text(json.dumps({"entries": [{"fake": True}]}), encoding="utf-8")
        rc3, out3 = _run_cli(["reconstruct", "--verify-snapshot", str(bad_snap), "--json"])
        self.assertEqual(rc3, 1)
        self.assertFalse(out3["snapshot_match"])

        # Real scoring event inside transparency payload reconstructs deterministically.
        log.append_event(
            self.ledger,
            discovery_id="RTZ-000001",
            event_type="discovery",
            content_sha256=hashlib.sha256(b"race").hexdigest(),
            timestamp_utc="2026-12-28T14:00:00Z",
            payload={
                "scoring_event": {
                    "event_id": "ev-race-1",
                    "type": "race_registered",
                    "recorded_at": "2026-12-28T14:00:00Z",
                    "race_id": "demo-spmv",
                    "spec_version": 1,
                    "work_unit": "lru_misses",
                    "baseline_cost": 21,
                    "baseline_plan_digest": "0" * 64,
                }
            },
        )
        rc4, out4 = _run_cli(["reconstruct", "--ledger", str(self.ledger), "--json"])
        self.assertEqual(rc4, 0, out4)
        self.assertEqual(out4["scoring_events_replayed"], 1)

    def test_sbean_check_cli(self) -> None:
        sb_path = self.td / "sample.sbean"
        sb_path.write_text(sbean.SAMPLE_SBEAN_BEAN, encoding="utf-8")
        rc, out = _run_cli(["sbean", "check", str(sb_path), "--json"])
        self.assertEqual(rc, 0, out)
        self.assertTrue(out["accepted"])
        self.assertFalse(out["proof_verified"])
        self.assertFalse(out["compilation_is_proof"])

    def test_zero_private_keys_in_transparency_dir(self) -> None:
        priv_re = re.compile(r"BEGIN\s+(?:[A-Z0-9 ]+\s+)?PRIVATE\s+KEY")
        trans_dir = REPO_ROOT / "transparency"
        for path in trans_dir.rglob("*"):
            if not path.is_file() or path.suffix in (".pyc",):
                continue
            text = path.read_text(encoding="utf-8", errors="ignore")
            self.assertIsNone(
                priv_re.search(text),
                msg=f"Private key marker found in {path}!",
            )


if __name__ == "__main__":
    unittest.main()
