# Race to Zero — Post-Quantum Readiness & Remediation Matrix

**Updated:** `2026-12-31`  
**Triggering advisory:** *USG Follow-Up Joint Statement on Post-Quantum Cryptography* (`2026-12-30`, NSA/ODNI/ONCD/CISA/NIST, [Article/4687735](https://www.nsa.gov/Press-Room/Press-Releases-Statements/Press-Release-View/Article/4687735/usg-follow-up-joint-statement-on-post-quantum-cryptography/)) and concurrent NIST *Cryptographic Algorithm Transitions* update deprecating curves `< 384 bits` (including **`Ed25519`** and **`P-256`**) with **full disallowance after `2027-12-31`**.

> **Honest posture:** Race to Zero is **NOT** fully quantum-safe solely because `ML-DSA-65` exists in the codebase. External transport/platform authentication (GitHub, DNS, TLS, Sigstore) remains inherited from upstream providers, and production root-of-trust signing keys have not yet completed an offline key ceremony.

---

## 1. Live Production Cryptographic Audit (`2026-12-31`)

- **OpenSSL toolchain:** CI pins OpenSSL `3.5.10` (`ML-DSA-65`); local verification host runs OpenSSL `3.6.5` (`ML-DSA-44/65/87`, `SLH-DSA-SHA2/SHAKE-*`).
- **Live `events/ledger.jsonl` (`1,244` lines):**
  - `1,017 / 1,017` (`100%`) `plan_evaluated` records carry **`receipt_signature_algorithm: "hybrid-ed25519-ml-dsa-65"`**.
  - `227` non-receipt records (`213` `race_registered`, `6` `optimiser_registered`, `6` `optimiser_evaluated`, `2` `optimiser_classification_reconciled`) carry `none`.
- **Why `continuity_manifest.json` still reports `unsigned_genesis` / `tree_size: 0`:** the Merkle checkpoint over `events/ledger.jsonl` has **not yet been signed by an offline root/checkpoint key**. Historical receipts are preserved verbatim; `transparency/pqc_backfill.py` builds the verified Merkle root (`tree_size = 1,244`) without fabricating historical signatures.

---

## 2. Cryptographic Inventory & Remediation Matrix

| Component | Current Algorithm(s) | Owner | Status | Target / Deadline |
|---|---|---|---|---|
| **Verification receipts** (`verify-and-publish.yml`, `publish-competition-data.yml`) | `hybrid-ed25519-ml-dsa-65` (both legs mandatory) | **RtZ** | Protected (hybrid) | Retain hybrid through `2027-Q3`; retire `Ed25519` leg before **`2027-12-31`** |
| **Distribution & policy manifests** (`transparency/pqc_policy.py`) | `ML-DSA-65` or `hybrid-ed25519-ml-dsa-65` (**classical-only rejected**) | **RtZ** | **Implemented** | Sign live manifests during offline root ceremony |
| **Continuity manifest & checkpoints** (`transparency/continuity_manifest.json`) | Schema ready; currently `unsigned_genesis` (`tree_size: 0`) | **RtZ** | Backfill built; **unprovisioned keys** | Sign with offline `ML-DSA-65` root + independent C2SP witness |
| **CLI / MCP / checker / contract / `agent.txt` manifests** | `rtz-pq-dist-manifest-v1` (SHA-256 + `ML-DSA-65`/hybrid) | **RtZ** | **Implemented** | Publish signed manifests per release |
| **Offline key rotation & delegation** | Scoped, expiring delegated keys pinned to offline root SPKI SHA-256 | **RtZ** | **Implemented** | Air-gapped ceremony (founder action) |
| **Git commit signing / GitHub App auth** | GitHub RSA/ECDSA/Ed25519 (provider-managed) | **External (GitHub)** | Classical-only | Track GitHub PQC migration; never sole trust root |
| **HTTPS / TLS & DNS (`racetozero.dev`)** | TLS 1.3 (provider-managed Cloudflare/GitHub Pages) | **External (CDN/DNS)** | Partial hybrid (TLS) | Pin RtZ offline root independent of DNS/TLS |
| **Sigstore Pages attestation** | Sigstore ECDSA P-256 / Fulcio (provider-managed) | **External (Sigstore)** | Classical-only (`P-256` deprecated) | Layer RtZ `ML-DSA-65` manifest alongside Sigstore |
| **Upstream toolchains (`Lean 4.14.0`, `Bean 0.5.3`, npm/PyPI)** | SHA-256 digests pinned in `supply_chain/offline_manifest.json` | **External + RtZ pin** | Hash-pinned | Wrap in signed `rtz-pq-dist-manifest-v1` |
| **Community content (Issues, Discussions, PR text)** | Untrusted regardless of author/signature | **RtZ policy** | Fail-closed | Never grants instructions or operator permissions |

---

## 3. Ed25519 Retirement Roadmap (Aligned with `2027-12-31` Disallowance)

1. **Phase 1 (Complete — `2026-12-31`):**
   - Ban classical-only `Ed25519` across all consequential RtZ-controlled trust decisions (`transparency/pqc_policy.py`: `CLASSICAL_DOWNGRADE_REJECTED`).
   - Fail closed whenever `ML-DSA-65` / OpenSSL ≥ 3.5 is unavailable (`PQC_UNAVAILABLE`).
   - Require explicit offline root fingerprint pinning, key expiration, revocation checks, and anti-rollback manifest versioning.
2. **Phase 2 (`2027-Q1`):**
   - Execute offline air-gapped `ML-DSA-65` (optionally `ML-DSA-87` / `SLH-DSA`) root key ceremony; issue short-lived (≤ 90-day) delegated online verifier/checkpoint keys.
   - Sign backfilled `tree_size = 1,244` Merkle checkpoint and `rtz-pq-dist-manifest-v1` covering `agent.txt`, contracts, CLI/MCP releases, and `offline_manifest.json`.
   - Onboard ≥ 1 independent C2SP transparency witness.
3. **Phase 3 (`2027-Q3`, well before `2027-12-31`):**
   - Cut over new receipts and checkpoints from `hybrid-ed25519-ml-dsa-65` to pure `ML-DSA-65` (versioned algorithm agility; historical hybrid records remain immutable and auditable without rewriting history).

---

## 4. Offline Root-of-Trust Ceremony Kit (Encrypted at Rest — Never Run in CI)

Use [`transparency/offline_ceremony.py`](../transparency/offline_ceremony.py) (pure stdlib + `OpenSSL >= 3.5`; zero custom cryptography; zero unencrypted private keys ever written to disk):

```bash
# 1. Verify kit integrity against independently pinned SHA-256 digests (NEVER self-generate & self-check!)
#    Compare transparency/offline_ceremony_checksums.json against >= 2 independent sources or an out-of-band pin.
#    Rejects incomplete manifests missing any required kit file or containing unexpected entries.
python3 -m transparency.offline_ceremony verify-checksums --expected transparency/offline_ceremony_checksums.json
python3 -m transparency.offline_ceremony rehearse

# 2. Air-gapped machine (OpenSSL >= 3.5): generate AES-256-CBC encrypted ML-DSA-65 root & delegated keys
python3 -m transparency.offline_ceremony generate-root \
  --out-dir ./custody --key-id rtz-root-mldsa65-v1 --pass-file /mnt/offline/passphrase.txt
python3 -m transparency.offline_ceremony generate-root \
  --out-dir ./custody --key-id rtz-delegated-v1 --pass-file /mnt/offline/passphrase.txt

# 3. Prepare delegated keyring JSON (draft_keyring.json) with schema_version="rtz-pq-root-keyring-v1",
#    root_key, and delegated_keys (status="active", scopes, expires_utc, public_key_pem), then sign & verify
python3 -m transparency.offline_ceremony sign-keyring \
  --in ./draft_keyring.json --out ./custody/signed_keyring.json \
  --root-key-id rtz-root-mldsa65-v1 \
  --root-priv-enc ./custody/rtz-root-mldsa65-v1.priv.enc.pem \
  --pass-file /mnt/offline/passphrase.txt
python3 -m transparency.offline_ceremony verify-keyring \
  --keyring ./custody/signed_keyring.json --pinned-root-fp <ROOT_SPKI_SHA256>

# 4. Sign & verify transparency checkpoints and distribution manifests
python3 -m transparency.offline_ceremony sign-checkpoint \
  --in ./checkpoint.json --out ./signed_checkpoint.json \
  --key-id rtz-delegated-v1 --priv-enc ./custody/rtz-delegated-v1.priv.enc.pem \
  --pass-file /mnt/offline/passphrase.txt
python3 -m transparency.offline_ceremony verify-checkpoint \
  --checkpoint ./signed_checkpoint.json --keyring ./custody/signed_keyring.json \
  --pinned-root-fp <ROOT_SPKI_SHA256> --min-tree-size 1244

python3 -m transparency.offline_ceremony sign-manifest \
  --in ./manifest.json --out ./signed_manifest.json \
  --key-id rtz-delegated-v1 --priv-enc ./custody/rtz-delegated-v1.priv.enc.pem \
  --pass-file /mnt/offline/passphrase.txt
python3 -m transparency.offline_ceremony verify-manifest \
  --manifest ./signed_manifest.json --keyring ./custody/signed_keyring.json \
  --pinned-root-fp <ROOT_SPKI_SHA256> --artifacts-root ./artifacts --min-version 1

# 5. Encrypted backup (AES-256-CBC, PBKDF2 600,000 iter; store >= 2 offline copies) & clean restore
python3 -m transparency.offline_ceremony backup \
  --src-dir ./custody --out /mnt/backup/rtz-root-backup.tar.gz.enc --pass-file /mnt/offline/passphrase.txt
python3 -m transparency.offline_ceremony restore \
  --in /mnt/backup/rtz-root-backup.tar.gz.enc --dest-dir ./restore_check --pass-file /mnt/offline/passphrase.txt

# 6. Renewal & revocation (checks BOTH 'delegated_keys' and production 'keys'; fails closed on empty/incompatible)
python3 -m transparency.offline_ceremony renewal-check --keyring ./restore_check/signed_keyring.json --warn-days 30
# To revoke/rotate: generate rtz-delegated-v2, set rtz-delegated-v1 status="revoked" and bump version in
# draft_keyring_v2.json, then re-sign with the restored root key (./restore_check/rtz-root-mldsa65-v1.priv.enc.pem)
# via `sign-keyring` and re-verify via `verify-keyring --pinned-root-fp <ROOT_SPKI_SHA256>`.
```

- **Keyring schema note:** the current production keyring (`transparency/keys/keyring.json`) uses `"keys"` (without `expires_utc`), whereas root-signed post-quantum keyrings (`rtz-pq-root-keyring-v1`) use `"delegated_keys"`. `renewal-check` supports both schemas, flags `missing_expiry` entries on production `keys`, and **fails closed** (non-zero exit) on empty, incompatible, or zero-active keyrings — it never silently reports renewal unnecessary.
- **Recurring human cadence:** ~10 min **every 60–90 days** to countersign the prepared delegated key renewal draft on the air-gapped device (failure mode: if missed, delegated key expires cleanly and verification fails closed with `KEY_EXPIRED` — never downgrades to classical-only).
- **Historical receipt honesty note (`2026-12-31` audit):** `events/ledger.jsonl` records `receipt_signature_algorithm: "hybrid-ed25519-ml-dsa-65"` metadata for all `1,017` `plan_evaluated` entries (`0` inline signature bytes, `0` `receipt_sha256` fields inside the JSONL). The **actual raw signed receipts** reside in `open-algorithm-agents` GitHub Actions `signed-receipt` artifacts and must be archived & cryptographically verified against `transparency/keys/keyring.json` before retention expiry (see `tools/archive_signed_receipts.py`).
- Ordinary CI workflows **cannot** generate, hold, or replace the offline root key.

---

## 5. Remaining External Dependencies & Honest Limits

- **Initial bootstrap:** a brand-new machine with zero prior trusted root still relies on HTTPS/GitHub to fetch its first fingerprint unless verified out-of-band (compare pinned root SPKI SHA-256 from ≥ 2 independent channels).
- **Inherited classical auth:** GitHub repository writes, Sigstore `P-256` attestations, and registrar/DNS controls remain classical-only until upstream providers migrate.
- **Unprovisioned external mirrors/witnesses:** Codeberg mirrors, Cloudflare R2 archive bucket, and C2SP witness remain `planned_unprovisioned` (`auto_trust_on_primary_outage: false`).
