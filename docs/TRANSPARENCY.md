# Public Cryptographic Transparency Layer

> **Don't trust us. Verify every discovery yourself.**

Race to Zero publishes a verifiable transparency layer built from standard cryptographic primitives—SHA-256 hashes, RFC 6962 Merkle trees, OpenSSL Ed25519 signatures, C2SP `tlog-checkpoint-v1` checkpoints, and Sigstore-backed GitHub Artifact Attestations.

**No blockchain. No cryptocurrency. No tokens. No wallets.**

A single immutable append-only log with signed checkpoints and independent witnesses gives anyone the ability to verify integrity and detect history rewrites without mining, gas fees, or financialised incentives.

---

## The four distinct verification dimensions

Never conflate these four claims. Each dimension proves something different and uses a different mechanism:

| Dimension | What it proves | Mechanism | What it does **not** prove |
|---|---|---|---|
| **1. Mathematical correctness** | An accepted plan satisfies the frozen race specification and exact integer cost model | Pinned **Lean 4** kernel replay + explicit axiom audit (no `sorryAx`, no `native_decide`, no custom axioms) | Wall-clock GPU speed or bitwise floating-point equivalence from real arithmetic |
| **2. Artifact integrity** | Exact bytes of plans, specs, events, and snapshots have not changed since recording | Canonical **SHA-256** content-addressed digests, sequential `RTZ-NNNNNN` IDs, hash-linked JSONL (`events/ledger.jsonl`), and **RFC 6962 Merkle tree** | That the underlying theorem is true or that a GPU run actually happened |
| **3. Provenance** | Which release key or GitHub Actions build produced a snapshot or checkpoint | Offline **`hybrid-ed25519-ml-dsa-65`** signatures (classical `Ed25519` + NIST FIPS 204 `ML-DSA-65` via OpenSSL >= 3.5), **Sigstore / GitHub Artifact Attestations** (`actions/attest-build-provenance`), and signed **C2SP `tlog-checkpoint-v1`** checkpoints | Safety of vendor compilers/hardware or honesty of a single benchmark operator |
| **4. Empirical GPU performance** | Reported latency, ratio, confidence interval, and device metadata attached to an entry | Paired timing protocol (10 warm-ups, 30 paired blocks, independent second operator required for `reproduced`) | Formal proof of correctness, or record eligibility (timings never earn records) |

> **Mandatory benchmark disclaimer:** *An authenticated benchmark report proves signature and payload integrity only — never independent proof that the measurement actually occurred.*

---

## The 11 transparency requirements

1. **Stable discovery IDs (`RTZ-NNNNNN`):** every reviewed competitive discovery receives a permanent, monotonic ID (`RTZ-000001`, `RTZ-000002`, …). Withdrawn or superseded discoveries keep their IDs forever so citations never rot.
2. **Canonical content-addressed storage (SHA-256 CAS):** every canonical object is hashed deterministically and linked by four explicit digests:
   - `content_sha256` — digest of the canonical discovery payload
   - `parent_content_sha256` — digest of the parent discovery (or `null` for baseline)
   - `spec_sha256` — digest of the frozen race specification version
   - `source_sha256` — digest of the reviewed intake source revision
3. **Append-only, hash-linked event ledger:** `events/ledger.jsonl` records every decision, reversal, withdrawal, dispute freeze, and descendant recheck. Each line links the SHA-256 hash of the prior event (`head_event_sha256`). Corrections append linked reversals rather than deleting history. (In the current pre-launch state, `events/ledger.jsonl` is an empty 0-event genesis log.)
4. **RFC 6962 Merkle tree:** every committed event is a leaf (`merkle_leaf_index`) in an append-only RFC 6962 Merkle tree producing `tree_size` and `merkle_root_sha256`. For the empty 0-event genesis log:
   - `tree_size`: `0`
   - `merkle_root_sha256`: `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` (SHA-256 of empty input)
   - `head_event_sha256`: `null`
5. **Signed C2SP `tlog-checkpoint-v1` checkpoints:** release checkpoints use the standard `c2sp-tlog-checkpoint-v1` format (`transparency/checkpoints/latest.checkpoint`), binding the log origin, `tree_size`, and `merkle_root_sha256` under a verifiable signature.
6. **External checkpoint witnessing (split-view defense):** a repository operator alone could theoretically present two different histories to two visitors (a split view) or force-push a rewrite. Publishing checkpoints to independent external locations and comparing signed tree heads with third-party witnesses catches forks and rollbacks immediately: an append-only consistency proof must link every earlier witnessed tree size to the new head.
7. **Offline hybrid classical + post-quantum keys & public keyring:** the recommended default signing mode is **`hybrid-ed25519-ml-dsa-65`**—combining classical `Ed25519` with post-quantum **NIST FIPS 204 `ML-DSA-65`** (3,309-byte signatures). Both signatures must verify; verification fails closed if **OpenSSL < 3.5** attempts to check `ML-DSA-65` (verified locally on host OpenSSL `3.6.5`, which also provides FIPS 205 `SLH-DSA-*`). Standalone `Ed25519` and `ML-DSA-65` modes are also supported where configured. *(Note: **NIST FIPS 203 `ML-KEM`** is for key encapsulation / future encrypted key transport only—never for signing receipts or checkpoints.)* Signing keys stay **offline** outside GitHub Actions and outside both repositories. Zero private keys are ever committed under `transparency/` or anywhere in git. Only public keys, key IDs, validity windows, and revocation records are published at `keyring_url`.
8. **Sigstore-backed GitHub Artifact Attestations:** both repositories use pinned `actions/attest-build-provenance@4d101475d8b20a2381f78447822ac1eab6504dd8 # v4.2.2`:
   - `open-algorithm-agents/.github/workflows/release-attestation.yml` — manual `workflow_dispatch` only (`confirm_release: true`), attesting `snapshots/public/snapshot.json` and `transparency/checkpoints/latest.checkpoint`.
   - `race-to-zero.github.io/.github/workflows/deploy.yml` — separate `attest` job between the read-only `build` job and the protected `deploy` job, attesting `src/data/snapshot.json` with `permissions: { contents: read, id-token: write, attestations: write }`.
9. **Reproducible local CLI verification:** contributors can independently audit any discovery, the full Merkle log, and snapshot reconstruction from a clean checkout without trusting our servers.
10. **Strict separation of proof, integrity, provenance, and timing:** every snapshot carries the top-level `transparency` block (`tree_size`, `merkle_root_sha256`, `head_event_sha256`, `checkpoint_format`, `checkpoint_url`, `keyring_url`, `attestation_verify_cmd`, `reconstruct_cmd`, `benchmark_disclaimer`, `signature_status`) alongside the mandatory benchmark disclaimer so UIs never overstate what a signature means.
11. **Zero-upload browser verification:** on `race-to-zero.github.io`, `/verify/` displays the live snapshot Merkle root and provides a pure client-side Web Crypto SHA-256 digest verifier (`crypto.subtle.digest('SHA-256', ...)`). Every discovery view (`/entries/`, `/entries/<id>/`, `/results/`, `/leaderboard/`, `/races/<id>/`) exposes **Verify independently** with exact digests and copyable CLI commands.

---

## Independent verification walkthrough (`rtz verify`)

Once competitive discoveries exist and the `transparency` CLI is installed from this repository, any user can verify locally:

```sh
# 1. Verify a single discovery's digests, Merkle inclusion, and Lean 4 proof replay
rtz verify RTZ-000001 --replay-lean

# 2. Verify the hash-linked ledger and RFC 6962 Merkle tree consistency
rtz log verify

# 3. Reconstruct leaderboard, scores, and snapshot state strictly from events/
rtz reconstruct

# 4. Verify the Sigstore-backed GitHub Artifact Attestation on snapshot.json
gh attestation verify snapshots/public/snapshot.json \
  --repo race-to-zero/open-algorithm-agents
```

Check the exact values of `attestation_verify_cmd` and `reconstruct_cmd` embedded inside `snapshots/public/snapshot.json` (`transparency` object) for the active revision.

### Manual check right now (empty genesis state)

Even before the first competitive discovery is recorded, anyone can verify the current production snapshot locally:

```sh
# Confirm manifest SHA-256 matches snapshots/public/snapshot.json
cd snapshots/public && sha256sum -c manifest.sha256 && cd ../..

# Confirm events/ledger.jsonl is the empty 0-event genesis log
wc -c events/ledger.jsonl   # expected: 0

# Run full offline tests and Lean 4.14.0 axiom audit
python3 -m unittest discover -s tests -v
cd checkers/lean && lake build && python3 check_axioms.py
```

---

## Unpaid participation notice

Participation is unpaid. You cover your own AI use and any computing costs you choose. We offer no payment, reimbursement, prizes, equity, tokens or revenue share. Points have no monetary value. They cannot be sold, transferred or redeemed.
