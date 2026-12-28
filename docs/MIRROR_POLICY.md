# Mirror & Transparency Witness Policy

> **A mirror is never trusted simply because the primary host is down.** Every mirror, archival bundle, and successor origin must verify against signed `rtz-continuity-manifest-v1` metadata and pinned trust roots.

---

## 1. Target diversity model (vs current unprovisioned state)

To survive single-provider outages, takedowns, or silent history rewrites, Race to Zero targets **`>= 2` independently administered, geographically and institutionally diverse mirrors** plus independent C2SP-compatible transparency witnesses.

**Current honest state in [`transparency/continuity_manifest.json`](../transparency/continuity_manifest.json) (`rtz-continuity-manifest-v1`):**

| Slot ID | Kind | Provider hint | Status | URL | `auto_trust_on_primary_outage` |
|---|---|---|---|---|---|
| `codeberg_git_mirror` | `git_forge` | `codeberg` | **`planned_unprovisioned`** | `null` | **`false`** |
| `archival_bundle_mirror` | `archival` | `independent_archive` | **`planned_unprovisioned`** | `null` | **`false`** |
| `c2sp_external_witness` | `c2sp_witness` | `independent_c2sp_witness` | **`planned_unprovisioned`** | `null` | **`false`** |

*Zero live external mirrors or witnesses exist yet. Do not invent or publish placeholder mirror URLs.*

---

## 2. Verifying continuity manifests (`rtz continuity verify`)

Before trusting any mirrored repository, snapshot, or checkpoint:

```sh
rtz continuity verify
```

The verifier validates `transparency/continuity_manifest.json` (`rtz-continuity-manifest-v1`), checking:
- `canonical_project_id` (`"race-to-zero/v1"`), approved repository list (`open-algorithm-agents`, `race-to-zero.github.io`), and `canonical_origin` (`https://racetozero.dev/` with legacy fallback `https://race-to-zero.github.io/`).
- `keyring_sha256` matches `transparency/keys/keyring.json` (`provisioned_key_count: 0` today — unsigned genesis until offline key ceremony completes).
- `auto_trust_on_primary_outage` remains **`false`** on every slot.
- Consistency between witnessed `c2sp-tlog-checkpoint-v1` tree heads and local `events/ledger.jsonl` (catching split views, equivocation, and rollback).

---

## 3. Rules during primary outage or domain loss

1. **No automatic failover trust:** if GitHub or `https://racetozero.dev/` goes offline, clients MUST NOT automatically trust a newly advertised domain, fork, or mirror merely because the primary stopped responding.
2. **Domain-loss key pinning (`PinnedProjectTrust` in `security/instructions.py`):** instruction and continuity verification pins the project's canonical identity and authorised trust roots. A successor domain requires explicit verification against pinned keys/witnesses and maintainer succession records—never DNS alone.
3. **Offline read-only continuity:** clean local clones continue to support `rtz log verify`, `rtz reconstruct`, `checkers/lean` replay (`v4.14.0`), and static site rebuilds with `PUBLIC_SITE_ORIGIN` set to a verified host.
4. **Onboarding a real mirror later:** require (a) a distinct administering person/organisation, (b) documented update cadence & retention, (c) explicit review PR updating `transparency/continuity_manifest.json` with exact HTTPS URL and verified key fingerprint, and (d) active consistency checks against `events/ledger.jsonl`.
