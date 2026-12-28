# Coverage Audit Report (`CL01–CL42` & `ML01–ML78`)

> **Human-readable companion to `challenges/expansion/coverage_audit.json`.**
> Baselines cited: commit **`9394b99`** (pre-classical P0 baseline) vs Phase 2 **`fa67383`** (`open-algorithm-agents`) and **`6fbbd1a`** (`race-to-zero.github.io`).

**Status:** **All new proposals are `draft`.** Active competitive races: **`0`**. Human-verified new entries: **`human_verified: 0`**. Existing 144-family `challenges/registry/problems.json` remains preserved byte-for-byte.

---

## 1. Proposal deduplication summary (`120` → `113` canonical proposals)

| Pool | Proposal IDs | Count | Notes |
|---|---|---:|---|
| Classical algorithms backlog | `CL01–CL42` | `42` | Curated across 7 areas (`official_race_id: null`; pilots `CL01`, `CL07`, `CL13`, `CL19`; `CL10` E-Means research queue) |
| ML expansion proposals | `ML01–ML78` | `78` | Complements the 100 existing ML families in `problems.json` |
| **Combined raw proposal IDs** | `CL01–CL42` + `ML01–ML78` | **`120`** | Before deduplication |
| Exact cross-pool overlaps resolved | See table below | **`−7`** | Canonicalised once, preserving both alias IDs |
| **Unique canonical proposals** | Unified expansion map | **`113`** | Distinct mathematical objectives (`draft`, `human_verified: 0`) |

### The 7 exact overlaps deduplicated

| Classical ID | ML ID | Canonical overlap |
|---|---|---|
| `CL07` | `ML15` | Deduplicated exact proposal pair |
| `CL08` | `ML16` | Deduplicated exact proposal pair |
| `CL09` | `ML17` | Deduplicated exact proposal pair |
| `CL10` | `ML18` | Deduplicated exact proposal pair (`CL10` E-Means research queue citing Lu, Tong & Traore) |
| `CL11` | `ML19` | Deduplicated exact proposal pair |
| `CL12` | `ML20` | Deduplicated exact proposal pair |
| `CL35` | `ML21` | Deduplicated exact proposal pair |

### Partial / related overlaps with existing `problems.json` families (NOT collapsed)

| Existing family | Related proposal | Relationship |
|---|---|---|
| `H04` (Conjugate gradient step) | `CL34` | Partial — single iteration step vs broader solver objective |
| `N05` (FFT butterfly layout) | `CL31` | Partial — rescheduling fixed radix-2 butterfly graph vs broader transform task |
| `K02` (Nearest-neighbour classification) | `ML22` | Partial / related — fixed 5-NN certified pruning vs broader neighbour-search scope |
| `D05` (Distillation KL divergence) | `ML77` | Related — see `D05` backward reconciliation below |

---

## 2. Explicit `D05` vs `K07` audit findings

Inspecting `challenges/registry/problems.json` directly resolved two subtle backward-obligation cases:

| Family | Title | Verbatim `required_result` | Audit determination | Effect on derived count |
|---|---|---|---|---|
| **`D05`** | Distillation KL divergence | *"Match temperature-scaled divergence and student derivatives."* | **`requires_backward: true`** (must compute **`dStudent_logits`**) | Moves derived training-backward count **`35` → `36`** (derived dynamically from contract, never hardcoded) |
| **`K07`** | Logistic regression curvature | *"Match the directional derivative of the regularised gradient."* | **`requires_backward: false`** (forward directional derivative / Hessian-vector product, distinct from full fitting **`ML06`**) | Correctly remains excluded from backward-pass training count |

---

## 3. Evidence-backed maturity model (`Level 0..5`)

Maturity reflects **recorded verified checks**, never file presence alone. Importantly, there is **no circular open-race requirement for Level 4**: a family can reach Level 4 while remaining `activation_status: draft`.

| Level | Requirement (evidence-backed, not filename-based) | Open race required? |
|---|---|---|
| **Level 0** | Catalogue entry / draft proposal only | No |
| **Level 1** | Structured contract validated against `race-contracts.schema.json` | No |
| **Level 2** | Executable reference + negative counterexample tests passing | No |
| **Level 3** | Frozen baseline + deterministic scorer verified against reference | No |
| **Level 4** | Sound Lean checker + axiom audit passing (plus isolated lowering/timing harness if GPU) | **No** (no circular open-race prerequisite) |
| **Level 5** | Two-reviewer sign-off, held-out confirmation suite, portable bundle, and real matched evidence | Separate `activation_status` decision |

---

## 4. Coverage across 10 representative model families

*Statuses reflect **draft family coverage** inside `problems.json` (not open races or proved kernels): `covered` = dedicated draft family exists · `partial` = subset/sub-op only · `missing` = gap tracked in expansion · `inapplicable` = not a standard stage for that family.*

| Representative model family | `forward` | `backward` | `inference` | `state_update` | `distributed` | Anchor draft families |
|---|---|---|---|---|---|---|
| **1. Dense autoregressive LLM / Transformer** | `covered` | `covered` | `covered` | `covered` | `partial` | `A01`, `M01`, `M02`, `F01–F06`, `T01–T08`, `P01–P03`, `P06` |
| **2. Mixture-of-Experts (MoE) Transformer** | `covered` | `partial` | `partial` | `partial` | `covered` | `M04`, `S05`, `V07`, `V08`, `P05` |
| **3. Vision CNN / ResNet-like** | `covered` | `covered` | `partial` | `covered` | `partial` | `C01–C03`, `C05`, `C06`, `C08`, `B01`, `E01`, `F06`, `P04`, `P07` |
| **4. Vision Transformer / Patch + Video** | `partial` | `partial` | `partial` | `covered` | `partial` | `C04`, `C07`, `A01`, `A03`, `F05`, `P08` |
| **5. Recurrent / State-Space / Linear Attention** | `covered` | `partial` | `missing` | `covered` | `missing` | `R01–R08`, `S04` |
| **6. Graph Neural Networks (GNN)** | `covered` | `missing` | `partial` | `inapplicable` | `missing` | `V04–V06` |
| **7. Contrastive / Embedding / RecSys** | `covered` | `partial` | `partial` | `partial` | `missing` | `D04`, `D06`, `V01–V03`, `E02` |
| **8. Post-Training / RLHF / Distillation** | `covered` | `partial` (`D05` needs `dStudent_logits`) | `inapplicable` | `covered` | `missing` | `D01`, `D05`, `D08`, `F03`, `F06` |
| **9. Quantised / Low-Precision Serving** | `covered` | `partial` | `covered` | `inapplicable` | `missing` | `M06`, `Q01–Q08`, `T03`, `T05`, `T07` |
| **10. Classical ML (Trees, Clustering, SVM, PCA)** | `covered` | `partial` (`K07` = HVP only) | `covered` | `partial` | `missing` | `K01–K08` |

---

## 5. Consulted external references & licences

These sources served as **coverage guides only**. **Zero code, weights, or datasets** were imported from them.

| Reference | Role | Licence note / caveat |
|---|---|---|
| **MLPerf Training** | Reference training workload coverage guide | Coverage guide only; no imported harness or weights |
| **MLPerf Inference** | Reference serving/inference coverage guide | Coverage guide only; no imported harness or weights |
| **scikit-learn** | Classical ML operator coverage guide | Coverage guide only (see `problems.json` ref `sk`) |
| **NetworkX** | Classical graph algorithm coverage guide | Coverage guide only |
| **Lu, Tong & Traore (E-Means)** | Research citation for `CL10` E-Means clustering objective | Paper citation only; provisional objective pending agreement |

*(For benchmark-code licence warnings such as `gpu-mode/reference-kernels` under the June 9 Researcher Reciprocity License, see `challenges/BENCHMARK_INVENTORY.md` and `THIRD_PARTY_NOTICES.md`.)*

---

## 6. 360-family orientation gaps *(orientation only — no quotas or padding)*

These rough target bands help spot blind spots across domains. They are **not** quotas, and proposals should **never** be padded to hit a number.

| Domain | Orientation band *(non-quota)* | Existing `problems.json` | Key observation |
|---|---:|---:|---|
| Modern ML *(excl. `K01–K08`)* | `180` | `92` | Largest headroom in GNN backward, SSM inference, distributed collectives, and multimodal/diffusion ops |
| Classical ML (`K01–K08`) | `40` | `8` | `CL07–CL12` / `ML15–ML21` expansion closes major gaps (`92 + 8 = 100` total ML) |
| Classical algorithms *(`G`, general `S`, `O01–O03`, `L01–L06`)* | `60` | `21` | `8` graph + `4` general sequences + `3` ordering + `6` layout/hardware primitives; `CL01–CL42` covers remaining core gaps |
| Numerical / scientific (`N01–N06`, `H01–H08`) | `40` | `14` | High-value sparse, solver, and transform families (`N05`/`CL31`, `H04`/`CL34`) |
| Graphics / rendering (`I01–I06`) | `20` | `6` | BVH/ray traversal remains an open `.sbean`/Bean gap (`docs/BEAN_REQUIREMENTS.md` #22) |
| Compression / data processing (`O04–O06`) | `20` | `3` | Bitstreams/Huffman/LZ77/range coding remain explicit `.sbean`/Bean gaps (`#21`) |
| **Total orientation** | **`360`** | **`144`** *(exact sum)* | *Orientation only — zero active races, `human_verified: 0`.* |
