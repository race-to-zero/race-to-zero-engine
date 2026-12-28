# Licence & Provenance Audit Summary

> **Zero upstream code or test datasets have been imported from catalogue references.** Clean-room rewrites never automatically clear restrictive reciprocity or copyleft licences.

Machine-readable source of truth: [`challenges/provenance/licence_provenance.json`](../challenges/provenance/licence_provenance.json) (`rtz-licence-provenance-v1`), validated by [`challenges/provenance/validator.py`](../challenges/provenance/validator.py).

---

## 1. Audit headline counts (`2026-12-28`)

| Category | Count | Verified status |
|---|---:|---|
| Registry catalogue references (`problems.json`) | **`21`** | `5` reviewed (`cu`, `kb`, `tb`, `fi`, `gm` — note `cu` metadata review pending direct `LICENSE` checkout); **`16` uninspected secondary refs** pending upstream `LICENSE` review |
| Existing catalogue families | **`144`** | All `draft`; zero imported code/data |
| Unified expansion + classical proposals | **`113` + `42`** | `draft`, `human_verified: 0` |
| Local Apache-2.0 tutorials | **`3`** | `demo-spmv`, `demo-causal`, `demo-ternary` (original Race to Zero material) |
| Pinned engineering/site dependencies | **`10`** | Audited separately in `THIRD_PARTY_NOTICES.md` and `tools/sbom.py` |
| `code_imported_count` | **`0`** | No external kernel/benchmark code vendored |
| `test_data_imported_count` | **`0`** | No external test dataset imported |
| `qualified_human_legal_reviews_completed` | **`0`** | Legal review gates remain open |

---

## 2. Explicit `gpu-mode/reference-kernels` (`gm`) flag

| Field | Recorded value |
|---|---|
| Upstream reference | `https://github.com/gpu-mode/reference-kernels` (`gm`) |
| Licence observed | **June 9 Researcher Reciprocity License** *(Open RAIL adaptation — **NOT** MIT / Apache-2.0 / BSD)* |
| Families citing `gm` (**`8`**) | **`L05`**, **`L06`**, **`M01`**, **`M02`**, **`M03`**, **`M04`**, **`M05`**, **`M06`** |
| `code_imported` / `test_data_imported` | `false` / `false` |
| `production_clearance` | **`"excluded_pending_legal_review"`** |
| `rewrite_does_not_clear_licence` | **`true`** *(a clean-room rewrite does NOT waive licence review of reciprocity / AI-training restrictions)* |
| Action required | **Qualified human legal review** before adopting any derived code, contract, or test data citing `gm` |

---

## 3. Reviewed permissive references vs pending secondary references

- **Reviewed permissive leads (unpinned, no imported code/data):**
  - `ScalingIntelligence/KernelBench` (`kb`) — MIT License.
  - `meta-pytorch/tritonbench` (`tb`) — BSD 3-Clause License.
  - `flashinfer-ai/flashinfer-trace` (`fi`) — Apache License 2.0.
  - `Chokyotager/Bean` (`bean-lang==0.5.3`, commit `5460ec9e0fa2b2b91e6f12a751043a94eefbe0a7`) — MIT License (optional `bean` extra; not vendored).
  - `Chokyotager/CuBeans` (`cubeans==0.1.0a1`, commit `1e50b009b4e177789c77592bb48b115f80156b9e`, `cu`) — MIT reported in metadata; direct `LICENSE` inspection at pinned checkout still pending before importing specs.
- **`16` uninspected secondary refs (`ao`, `cc`, `ct`, `fl`, `ga`, `la`, `lg`, `nc`, `nn`, `on`, `op`, `pb`, `pg`, `ra`, `sc`, `sk`):** honestly marked `UNVERIFIED — needs upstream LICENSE inspection`, `revision_pin: null`, `production_clearance: "pending_upstream_review"`, `redistribution_permission: "unverified_do_not_redistribute"`.

---

## 4. Bundled fonts & original code

- Original Race to Zero code, schemas, specs, Lean checkers, and docs: **Apache-2.0** ([`LICENSE`](../LICENSE)).
- Bundled fonts in sibling `race-to-zero.github.io`: **Space Grotesk Bold** (SIL OFL 1.1, Copyright 2020 The Space Grotesk Project Authors) and **Roboto Regular & Bold** (SIL OFL 1.1, Copyright 2011 The Roboto Project Authors). See [`THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md).
