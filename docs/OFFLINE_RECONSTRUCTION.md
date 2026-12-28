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

## 4. Offline `bean-lang==0.5.3` posture

- `bean-lang==0.5.3` (MIT, `dependencies = []`, tag `v0.5.3`, commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`) requires Lean `v4.36.0` for `strict_v1`.
- In `supply_chain/offline_manifest.json`, **`pypi_wheel_sha256` is currently `null`** (wheel digest not yet fetched/pinned into an offline archive), and the PyPI wheel omits the `lean/` Lake workspace (`docs/BEAN_REQUIREMENTS.md` #2).
- Therefore, offline Bean `strict_v1` verification fails closed (`status="unavailable"`) unless the pinned wheel, Lean `v4.36.0`, and matching Bean `lean/` workspace are explicitly staged.

---

## 5. Honest reproducibility caveat

Hardware, OS libc updates, external package registries, and future compiler releases all drift over time. **Never claim indefinite reproducibility without tested evidence**: record exact SHA-256 digests, rerun full replay checks whenever any epoch changes, and keep missing offline archives visibly unpinned (`null`) until verified.
