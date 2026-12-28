# Offline Reconstruction & Lean Toolchain Preservation

> **Never claim indefinite reproducibility without tested evidence.**

This runbook explains how to verify Race to Zero artifacts offline from pinned manifests, how historical Lean toolchains are preserved without silent upgrades, and what our empirical Lean `v4.36.0` evaluation actually found.

---

## 1. Check the offline supply-chain manifest

Verify pinned toolchains, repositories, and offline metadata locally:

```sh
python3 -m tools.offline_manifest --check --include-site
```

Authoritative manifest: [`supply_chain/offline_manifest.json`](../supply_chain/offline_manifest.json) (paired with `tools/sbom.py --check --include-site`).

### Clean offline reconstruction steps

1. Obtain clean clones of `open-algorithm-agents` (e.g. `bb45172`) and `race-to-zero.github.io` (e.g. `6ad0ee2`).
2. Verify `snapshots/public/manifest.sha256` (`sha256sum -c manifest.sha256`) and `transparency/continuity_manifest.json` (`rtz continuity verify`).
3. Verify the pinned Lean `4.14.0` release tarball (`lean-4.14.0-linux.tar.zst`) matches SHA-256 **`320f18e7d58271d95fced740522b5a5ed41b85b2af5bf0e8ab9a8dbc380e450a`** — **no `curl | sh` installer scripts**.
4. Build and audit the Lean `4.14.0` checkers:
   ```sh
   cd checkers/lean && lake build && python3 check_axioms.py
   ```
   Expected: **`62` theorems verified** (`39` core + `12` `ClassicalPilots` + `11` `ExpansionPilots`), standard axioms only (`Classical.choice`, `Quot.sound`, `propext`).
5. Run deterministic ledger reconstruction & verification:
   ```sh
   rtz log verify
   rtz reconstruct
   python3 -m tools.export_snapshot --check   # or rebuild and compare SHA-256
   ```
6. Run pure-stdlib Python tests (`/usr/bin/python3 -m unittest discover -s tests`) and offline Astro static build (`npm ci --offline` if cache populated, `npm run sync-snapshot && npm test && npm run build`).

---

## 2. Historical toolchain preservation (`checkers/lean/toolchain_registry.json`)

- **Active authoritative toolchain:** `leanprover/lean4:v4.14.0` (`epoch-1-lean-4.14.0`, tarball SHA-256 `320f18e7d58271d95fced740522b5a5ed41b85b2af5bf0e8ab9a8dbc380e450a`).
- **`silent_migration_allowed: false`** globally and per epoch. Every proof receipt records the exact toolchain epoch it was checked under; historical replays must use the matching epoch rather than silently upgrading to a newer Lean release.

---

## 3. Empirical Lean `v4.36.0` compatibility evaluation (`2026-12-28`)

Tested on a read-only temporary copy of `checkers/lean` (`/tmp/rtz-lean436-eval`) with `lean-toolchain` overridden to `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release). Repo `lean-toolchain` remained untouched at **`v4.14.0`**.

- **Result:** **`BUILD_RC=1`** (`check_axioms.py` skipped because build failed). **`leanprover/lean4:v4.14.0` stays pinned.**
- **`2 / 6` modules built cleanly:**
  - `RaceToZero.ExpansionPilots`: `0` errors, `0` warnings.
  - `RaceToZero.ClassicalPilots`: `0` errors, `2` deprecation warnings (`if_pos` / `if_neg` → `ite_eq_left` / `ite_eq_right`).
- **`4 / 6` modules failed (`13` total compile errors):**
  - `RaceToZero.A01Tutorial`: **`3` errors** (`List.mem_cons_self` signature change, `if_neg` transparency mismatch, `omega` constraints).
  - `RaceToZero.N03`: **`1` error** (`simp` max recursion depth).
  - `RaceToZero.M03`: **`1` error**.
  - `RaceToZero.A01Training`: **`8` errors**.

*(Exact record lives in [`checkers/lean/toolchain_registry.json`](../checkers/lean/toolchain_registry.json).)*

---

## 4. Authenticated upstream SHA-256 digests & offline `bean-lang==0.5.3` posture

Recorded in [`supply_chain/offline_manifest.json`](../supply_chain/offline_manifest.json) (**`local_archive_cached=false`** for all **3** archives; mirrors unprovisioned):

| Artifact | Pinned SHA-256 | Notes |
|---|---|---|
| **Lean `v4.14.0`** (`lean-4.14.0-linux.tar.zst`) | `320f18e7d58271d95fced740522b5a5ed41b85b2af5bf0e8ab9a8dbc380e450a` | Authoritative active epoch (`62` theorems); `local_archive_cached=false` |
| **Lean `v4.36.0`** (`lean-4.36.0-linux.tar.zst`) | `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` | Companion only (`BUILD_RC=1`, 13 errors in 4/6 modules); `local_archive_cached=false` |
| **`bean-lang==0.5.3` wheel** (`bean_lang-0.5.3-py3-none-any.whl`) | `35af6e5036eb583db641b535cf015990f966302625bced841270d0db433f3e87` | `0` mandatory deps / `10` optional extras; omits `lean/` Lake workspace; `local_archive_cached=false` |
| **`bean-lang==0.5.3` sdist** | `12b27cad45169c570dc873b6afe121890e3907831c4e57927b31cafb64ffd367` | PyPI source archive digest |
| **`bean-lang==0.5.3` `dist-info/RECORD`** | `6d2eda0cc89f3a417ac39cce03edf9d596f576e2a99e772a13ad789d2601261e` | Wheel contents integrity digest |
| **`bean-lang==0.5.3` `dist-info/METADATA`** | `6739b3a42e1516739285e9c3354a3f17fee3f6d871bd48d9e6ead89ded9aabb3` | Package metadata digest |
| **`cubeans==0.1.0a1`** | `null` | `not_installed_cpu_only`; direct `LICENSE` inspection required at pinned checkout |

Offline Bean `strict_v1` verification fails closed (`status="unavailable"`) unless the pinned wheel, Lean `v4.36.0`, and matching Bean `lean/` workspace are explicitly staged.

### Honest 5-tier offline-reconstruction classification (`security/continuity_rehearsal.py`)

- `existing_installation_offline_replay`: **`operational`**
- `cached_dependency_reconstruction`: **`unprovisioned`** (`local_archive_cached=false`)
- `clean_environment_offline_reconstruction`: **`unprovisioned`** (`bwrap --unshare-net` available; missing locally cached `lean-4.14.0-linux.tar.zst`)
- `independent_external_mirror_recovery`: **`unprovisioned`** (3 mirror/witness slots `planned_unprovisioned`)
- `production_disaster_recovery`: **`unprovisioned_blocked`** (missing offline keys, mirrors/witnesses, and multi-org stewards)

---

## 5. Honest reproducibility caveat

Hardware, OS libc updates, external package registries, and future compiler releases all drift over time. **Never claim indefinite reproducibility without tested evidence**: record exact SHA-256 digests, rerun full replay checks whenever any epoch changes, and keep missing offline archives visibly unpinned (`null`) until verified.
