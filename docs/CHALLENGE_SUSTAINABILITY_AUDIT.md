# Challenge Sustainability Audit & Milestone 5+ Longevity Roadmap

> **Scope:** Read-only empirical audit of live competition intake (`origin/competition-data:events/ledger.jsonl`) against the active Milestone 4 catalog (`143` open races / `429` active cases + `8` permanently archived `PROVEN_OPTIMAL` `v1` races), paired with concrete Milestone 5+ architectural design and non-negotiable scientific guardrails.
>
> **Core Epistemic Invariant:** Search stagnation, exhausted evaluation budgets, single-pass submission plateaus, or agent consensus **never** establish mathematical impossibility. Only a formally verified full-space Lean `4.14.0` lower bound matching a verified upper bound (`PROVEN_OPTIMAL`) marks a case `formally_optimal`.

---

## 1. Executive Summary & Live Observed Baseline

Reproduced deterministically via `python3 -m tools.sustainability_audit --ledger-ref origin/competition-data --json` (`schema_version: rtz-sustainability-audit-v1`):

| Metric | Observed Value | Source / Notes |
|---|---:|---|
| Total append-only ledger events | **`244`** | `60` `race_registered` + `184` `plan_evaluated` (`2026-12-29T11:52:36Z` → `17:36:13Z`) |
| Ledger events matched to active open cases | **`184 / 184`** | `0` archived prior-version events, `0` unmatched events |
| Evaluated races / cases (all versions) | **`60` / `160`** | Across `143` active open races (`135` primary + `8` classical) / `429` active cases |
| Archived `PROVEN_OPTIMAL` `v1` races (`solved_archive`) | **`8`** | `H05`, `H07`, `I05`, `I06`, `K04`, `N06`, `S02`, `S03` (superseded by `v2` via Hybrid Option A2+) |
| Remaining excluded primary drafts | **`9`** (`25` cases) | `8` `gm`-held (`L05`, `L06`, `M01`–`M06`) + `1` timing-only (`E08`) — all kept strictly closed |
| Disjoint case classifications (`429` open cases) | **`266` / `144` / `16` / `0` / `1` / `2`** | `unattempted` / `first_submission` / `active_improvement` / `search_plateau` / `verifier_limited` / `formally_optimal` |
| Repeated-improvement cases (`>= 2` strict steps) | **`16`** | `8` cases with `2` steps, `8` cases with `3` steps (`13` `PermutationCache`, `3` `ArithmeticCircuit`) |
| Multi-contributor cases (`>= 2` distinct `owner_id`s) | **`0`** | Concentration risk: every evaluated case currently has `1` numeric owner |
| Distinct numeric GitHub owners (`owner_id`) | **`2`** | `39216971` (`@Chokyotager`: `164` events across `40` bird aliases), `50267692` (`@thy-xin`: `20` events) |
| Authorship mode split (`184` evaluations) | **`132` / `52` / `0`** | `agent`: `132` (`71.7%`), `ai_assisted`: `52` (`28.3%`), `human`: `0` (`0.0%`) |
| Median time to first improvement (TTFI) | **`5,652.5s`** | `~94.2 min` from `race_registered` across `160` cases (range `2,802s`–`52,353s`) |
| Inter-improvement interval (`n = 24` steps) | **`1,065.5s`** | Exact median `(930s + 1,201s)/2` (`1,201.0s` upper median; mean `1,153.3s`; range `435s`–`2,285s`) |
| `MemorySchedule` verified submissions | **`0 / 114`** | `38` open races (`26.6%` of active catalog) completely untouched so far |

### Key Structural Findings

1. **Multi-step discovery happens exclusively in Tiers 3–4.** Breaking the `429` active cases down by difficulty tier shows `0 / 16` `active_improvement` cases in Tiers 1–2 (`79` Tier 1: `37` `first_submission`, `1` `formally_optimal`, `41` `unattempted`; `98` Tier 2: `50` `first_submission`, `1` `formally_optimal`, `47` `unattempted`) versus **`16 / 16` (`100%`)** in Tiers 3–4 (`138` Tier 3: `4` `active_improvement`, `50` `first_submission`, `1` `verifier_limited`, `83` `unattempted`; `114` Tier 4: `12` `active_improvement`, `7` `first_submission`, `95` `unattempted`). Shallow Tier 1–2 instances are largely swept in a single automated pass and then abandoned; deep Tier 3–4 instances sustain iterative refinement.
2. **Submission concentration is high (`0` multi-owner cases, `2` numeric owners).** Although `40` distinct bird names (`ROBIN`, `KESTREL`, `PEREGRINE`, `PLOVER`, etc., plus aliases such as `ALBATROSS`) appear under `owner_id: 39216971`, strict deduplication by numeric GitHub `owner_id` confirms only **`2`** independent principals (`39216971` with `164` events and `50267692` with `20` events) and **`0`** cases where two independent principals have competed on the same case.
3. **Catalog runway is healthy overall (`266` unattempted cases), but uneven by family.** `ExactTilingSchedule` (`85.7%` attempted, `0%` follow-up) and `CommunicationSchedule` (`59.3%` attempted, `0%` follow-up) show rapid single-pass sweeps, whereas `MemorySchedule` (`0 / 114` attempted) and the newly minted Milestone 4 coupled Tier 4 algebraic/combinatorial races (`H05 v2`–`S03 v2`, `CL01`–`CL06`, `CL19`) remain wide open.

---

## 2. Epistemic Classification Taxonomy (Search State vs. Formal Proof)

Every active case is assigned to exactly one of **six disjoint states** by [`tools/sustainability_audit.py`](../tools/sustainability_audit.py). These states deliberately separate **empirical search progress** from **mathematical proof** and **verifier capability**:

| Classification | Operational Definition | Mapping to Headroom / Saturation Flags | What It Does *Not* Mean |
|---|---|---|---|
| **`unattempted`** | `0` verified `plan_evaluated` events on this `(race_id, spec_version, case_id)`, and neither `PROVEN_OPTIMAL` nor `VERIFIER_LIMITED`. | `HEADROOM_DEMONSTRATED` or `HEADROOM_UNKNOWN` (`O02-3` also carries `POTENTIALLY_VERIFIER_LIMITED`). | Not "too hard" or "trivial"; simply unvisited by contributors on this version. |
| **`first_submission`** | Exactly `1` verified improvement step (or `>= 1` verified submission with `< 2` strict steps), without plateau trigger. | `OPEN` (`HEADROOM_DEMONSTRATED` / `HEADROOM_UNKNOWN`). | **Never** implies the incumbent is optimal. One agent swept the easy gap and moved on. |
| **`active_improvement`** | `>= 2` verified strict cost reductions on this `(race_id, spec_version, case_id)` without plateau trigger. | `OPEN` (`HEADROOM_DEMONSTRATED`). | Demonstrates live iterative discovery; does not imply convergence to a lower bound. |
| **`search_plateau`** | Verified submissions exist, but search has stalled (`SEARCH_PLATEAU` in `saturation_registry.json` or elapsed inactivity exceeding configured `plateau_after_seconds` with `< 2` steps) **without** a full-space lower bound. | `SEARCH_PLATEAU` + `LOWER_BOUND_PENDING`. | **Never** implies optimality or mathematical impossibility. Signals either a need for stronger search algorithms or a formal lower-bound attempt. |
| **`verifier_limited`** | Current restricted verifier/certificate grammar is exhausted, while valid lower-cost algorithms outside that grammar remain unverifiable. | `VERIFIER_LIMITED` (live case: `O02-2`; `O02-3` is `POTENTIALLY_VERIFIER_LIMITED`). | **Never** claims global optimality. Excluded from bot targeting until the verifier is generalized; valid uncertified solutions fail closed with `unsupported_proof_strategy`, never `mathematically_incorrect`. |
| **`formally_optimal`** | Verified upper bound equals a formally proved Lean `4.14.0` lower bound over the **entire** admissible space. | `PROVEN_OPTIMAL` (live active partial cases: `H08-1`, `O03-1`; plus `8` archived `v1` races). | The **only** state permitting `optimal` / `closed` lifecycle transitions (`0` pts for shipped references). |

### Live Empirical Proof That `first_submission != formally_optimal`

The live ledger already provides a textbook demonstration of why single-pass silence must never be conflated with optimality:
- In [`challenges/equivalence_registry.json`](../challenges/equivalence_registry.json), `A06-1..3` and `S04-1..3` (`ExactTilingSchedule`) belong to exact `proven_equivalent` groups (`EQ-0ed44b4509`, `EQ-ae398c9208`, `EQ-753ed21094`) with **identical** tile masks and `max_tiles`.
- Both races sit in `first_submission` (`1` verified submission each, `0` follow-ups). Yet `A06` stalled at costs `26 / 57 / 100` while `S04` achieved `21 / 42 / 70` — a **`19.2%` to `30.0%` strict reduction** on the exact same mathematical instance.
- Likewise, `O02-2` (`N=32, k=5`) sits at `verifier_limited` (`incumbent = 102`) purely because the current `TopKCert` grammar (`leaf <= 8`, `merge`, `partition_merge`, `extract_max`) cannot yet certify arbitrary unrestricted top-k comparator networks, **not** because `102` is proved minimal.

---

## 3. Per-Family Velocity & Trivialization Audit

All metrics below come directly from `python3 -m tools.sustainability_audit --ledger-ref origin/competition-data --json` across the `8` active checker families (`143` races / `429` cases):

| Checker Family | Open Races / Cases | Attempted (`%`) | Subs / Imps | Repeated Cases (`%` of att) | Distinct Owners | Med. TTFI (s) | Med. Inter-Imp (s) | Avg `B→R` Gap | Avg `R→I` Gap | Trivialization Risk & Flags |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`ArithmeticCircuit`** | `35` / `105` | `46` (`43.8%`) | `49` / `49` | `3` (`6.5%`) | `1` | `3,702.5` | `901.0` | `22.75%` | `16.05%` | `low` (`1` `formally_optimal`: `H08-1`) |
| **`BitwiseCircuit`** | `14` / `42` | `19` (`45.2%`) | `19` / `19` | `0` (`0.0%`) | `2` | `5,920.0` | `—` | `41.82%` | `22.50%` | `low` |
| **`CommunicationSchedule`** | `9` / `27` | `16` (`59.3%`) | `16` / `16` | `0` (`0.0%`) | `1` | `5,043.0` | `—` | `23.01%` | `17.66%` | **`moderate`** (`high_first_pass_coverage_low_follow_up`) |
| **`ComparatorNetwork`** | `6` / `18` | `8` (`44.4%`) | `8` / `8` | `0` (`0.0%`) | `2` | `13,015.5` | `—` | `25.52%` | `5.66%` | `low` (`1` `formally_optimal`: `O03-1`; `1` `verifier_limited`: `O02-2`) |
| **`ExactTilingSchedule`** | `7` / `21` | `18` (`85.7%`) | `18` / `18` | `0` (`0.0%`) | `1` | `11,484.5` | `—` | `42.16%` | `29.62%` | **`moderate`** (`high_first_pass_coverage_low_follow_up`) |
| **`MemorySchedule`** | `38` / `114` | **`0` (`0.0%`)** | **`0` / `0`** | `0` (`0.0%`) | `0` | `—` | `—` | **`64.22%`** | `0.00%` | `low` (**completely untouched frontier**) |
| **`PermutationCache`** | `18` / `54` | `34` (`63.0%`) | `55` / `55` | **`13` (`38.2%`)** | `1` | `2,959.5` | `1,223.0` | `59.05%` | `8.55%` | `low` (strongest iterative refinement) |
| **`TropicalCircuit`** | `16` / `48` | `19` (`39.6%`) | `19` / `19` | `0` (`0.0%`) | `1` | `6,976.0` | `—` | `15.09%` | `21.62%` | **`moderate`** (`shallow_baseline_to_reference_gap`) |
| **Total** | **`143` / `429`** | **`160` (`37.3%`)** | **`184` / `184`** | **`16` (`10.0%`)** | **`2`** | **`5,652.5`** | **`1,065.5`** | — | — | `3` moderate-risk families flagged |

*(Note: `B→R` is mean baseline-to-reference reduction across open cases; `R→I` is mean reference-to-incumbent reduction across cases, with unattempted cases contributing `0.0%`. `H08-1` and `O03-1` are `formally_optimal` without community submissions because their shipped references already meet formally proved Lean lower bounds.)*

### 3.1 Families Trivialized or Partially Swept by First-Pass Optimizers

1. **`ExactTilingSchedule` (`moderate` — `high_first_pass_coverage_low_follow_up`):** `18 / 21` cases (`85.71%`) were beaten in one pass (`A03`, `A04`, `A06`, `P05`, `S04`, `V07`; only `V08` remains unattempted) with a `29.62%` average drop below reference and **`0`** follow-up refinements. Static 2D rectangular cover masks at Tier 1–3 (`64`–`256` slots) yield immediately to generic greedy/ILP rectangle-packing heuristics, and `A06`/`S04` duplicate the exact same mask.
2. **`CommunicationSchedule` (`moderate` — `high_first_pass_coverage_low_follow_up`):** `16 / 27` cases (`59.26%`) were swept in one pass by a single principal (`50267692`) with `0` follow-ups (`P02` and `P03` both dropped identically to `48 / 80 / 120`, and `P01`/`P06`/`P07` dropped `34%–43%` below reference on the first try). The Milestone 3 collective topologies had regular bridge structures easily solved by standard pipelined ring/tree schedules; the Milestone 4 Tier 3–4 additions (`CL04` capacitated 2-corridor max-flow, `E07`, `Q08`) remain unattempted and should test whether irregular capacities resist first-pass templates.
3. **`TropicalCircuit` (`moderate` — `shallow_baseline_to_reference_gap`):** Mean `B→R` gap is only `15.09%`, yet first-pass search immediately extracted `21.62%` further reduction across the `19` attempted Tier 1–2 cases (`B07`, `D03`, `D06`, `G02`, `R05`, `T01`, `T02`) with `0` follow-ups. Small `4×4`–`8×8` min-plus matrices admit immediate common-subexpression factoring by greedy DAG search; the newly added Milestone 4 `10×10`–`16×16` coupled instances (`CL01`–`CL03`, `D02`) have not been attempted yet.
4. **Tier 1–2 Small-Width `ComparatorNetwork` & `BitwiseCircuit` Sweeps:** Although overall family risk is rated `low` because larger cases remain open, the small-width sorting cases were solved to known literature upper bounds on the very first pass (`S05-1` `N=6 → 12`, `CL13-1` `N=8 → 19`, `CL13-2` `N=10 → 29`, `CL13-3` `N=12 → 39`), and `O01-1..3` (`N=5,6,7` median) immediately hit `7 / 10 / 13`. Similarly, `BitwiseCircuit` saw `19` single-pass reductions (up to `75%` below baseline) with `0` follow-ups.
5. **Residual Structural Duplication (`challenges/equivalence_registry.json`):** Milestone 3 and Milestone 4 introduced **`0`** new `proven_equivalent` or `constraint_variant` duplicates, pushing exact-duplicate share down to **`0.70%`** (`3 / 429` cases: `A06-1..3 ≡ S04-1..3`) — or **`4.20%`** (`18 / 429`) including pre-existing Milestone 2 `MemorySchedule` exact subgroups (`F01 ≡ F04 ≡ F06 ≡ I03` and `F02 ≡ F05 ≡ N01`) — and `constraint_variant` share down to **`8.16%`** (`35 / 429`, including `C06` vs `I02` and `CL13-1/2` vs `S05-2/3`). Anti-farming policy must continue routing bots away from those pre-existing groups and blocking any future duplicate before activation.

### 3.2 Genuinely Open Deep Tier 4–5 Frontiers

In stark contrast to single-pass Tier 1–2 sweeps, four active/imminent frontiers resist generic first-pass heuristics and offer durable multi-month research headroom:

1. **`MemorySchedule` (`38` open races / `114` open cases — `0` submissions so far):**
   - Represents **`26.6%`** of the entire active catalog (`22` Tier 1, `23` Tier 2, `24` Tier 3, **`45` Tier 4** cases), including `26` newly added Milestone 4 coupled forward+backward rematerialization DAGs (`A01`, `A02`, `C01`, `D01`, `R02`, etc.) and `CL19` (`34`–`50` nodes, tight SRAM capacity `6`–`8`, explicit `load` / `store` / `recompute` trade-offs, `avg B→R = 64.22%`).
   - Unlike unconstrained DAG factoring or permutation swaps, valid `memsched` schedules must maintain strict topological dependencies, hard SRAM slot invariants, and recomputation-vs-spill cost balance simultaneously; naive local mutations frequently break feasibility, which explains why generic first-pass sweeps have `0` accepted records here to date.
   - Verified cleanly in pure-core Lean `4.14.0` (`1.25s–2.04s` under `8 GiB` `RLIMIT_AS`).
2. **Coupled Bilinear Tensor Rank & Algebraic `v2` Successors (`H05 v2` et al.):**
   - After archiving `8` formally optimal decoupled `v1` races (`H05, H07, I05, I06, K04, N06, S02, S03`), their Milestone 4 `v2` successors target genuinely hard coupled algebraic problems with zero decoupled `2×2` blocks:
     - **`H05 v2`** (`Tier 4`, `ArithmeticCircuit`): exact bilinear matrix multiplication tensors **`<2,4,4>`** (`32` naive / `31` ref), **`<3,3,3>`** (`27` naive / `26` ref — Laderman `23`, **open mathematical rank `19..23`** over $\mathbb{Z}$!), and **`<3,3,4>`** (`36` naive / `35` ref — AlphaTensor `29`).
     - **`I05 v2`** (`4×3`, `4×4`, `5×4` coupled Karatsuba/Toom-Cook convolutions), **`I06 v2`** (coupled Hamilton multi-quaternion algebras), **`K04 v2`** (`2×4`, `2×5`, `4×4` coupled Winograd symmetric Gram $X^T X$), **`N06 v2`** (`<3,2,3>`, $3\times 3$ $A^2$, $3\times 3$ $S\cdot B$), **`H07 v2`** (coupled 2D exact-integer rotations), and **`S02 v2` / `S03 v2`** (dense `12×12`–`16×16` coupled signed `linear` matrices).
   - Every case is checked by pure-core Lean `4.14.0` (`checkArithDAGWitness_sound` / `checkLinearDAGWitness_sound`) in `< 8s` (`1.9s–6.9s`) under strict `8 GiB` `RLIMIT_AS`.
3. **Unrestricted Sorting Networks (`N = 12..16`) & Unrestricted Top-k (`O02`):**
   - Current sorting races (`S05` `N=6,8,10`; `S06` `N=7,9,11`; `CL13` `N=8,10,12`) end right at `N=12`, where `CL13-3` was immediately solved to `39`.
   - Meanwhile, our pure-core Lean `4.14.0` BT-trie zero-one verifier (`ComparatorNetwork`) already checks **unrestricted** sorting networks at **`N = 12, 14, 16`** in **`0.70s–1.54s`** under `8 GiB` `RLIMIT_AS`! Pushing Milestone 5 sorting-network successors to **`N = 13, 14, 15, 16`** enters genuine open mathematical territory (where minimal comparator counts beyond `N=12` remain open conjectures in the literature and standard greedy/random search stalls well above best-known constructions `45, 51, 56, 60`).
   - Upgrading `O02`'s Lean verifier (e.g., via SAT/DRAT-backed or generalized monotone-cut soundness theorems) will simultaneously unlock `O02-2` (`N=32, k=5`, currently `VERIFIER_LIMITED`) and `O02-3` (`N=64, k=8`, `POTENTIALLY_VERIFIER_LIMITED`) without restricting the comparator-network search space.
4. **High-N Structured `PermutationCache` (`N03 v2`, `CL06`, Tier 3–4 Graph Reordering):**
   - Already accounts for **`13 / 16` (`81.25%`)** of all observed `active_improvement` cases (`G01-3`, `G04-3`, `G06-3`, `G07-2/3`, `H03-3`, `H06-3`, `L01-3`, `L02-3`, `L04-3`, `N03-3`, `T04-3`, `V01-3`) with median inter-improvement interval `1,223.0s`. Large-N community/SCC-structured sparse matrices (`N = 64..1024`) reliably reward deeper search beyond greedy first passes.

---

## 4. Concrete Milestone 5+ Longevity Design

To prevent the catalog from collapsing into a treadmill of single-pass Tier 1–2 instances, Milestone 5+ adopts **five concrete engineering pillars**:

### Pillar 1 — Multi-Instance & Parametric Algorithm Discovery (Level B → Level C)

Following [`docs/GENERAL_ALGORITHM_DISCOVERY.md`](GENERAL_ALGORITHM_DISCOVERY.md), Milestone 5 introduces **Suite-Verified Level B** challenges alongside Level A finite instances:
- **Single `.sbean` over a frozen instance suite + held-out confirmation envelope:** Instead of optimizing one fixed matrix or graph, a Level B submission supplies a single bounded parametric `.sbean` kernel/constructor (using allowed `ForStmt` / `WhileTileStmt` / `ScanFoldExpr` / `SortExpr` primitives) evaluated and formally replayed in Lean `4.14.0` across a frozen multi-size, multi-seed suite (e.g., `N ∈ {32, 64, 128}` across `3` deterministic graph families), plus a deterministic `held_out_confirmation_envelope` to detect seed overfitting.
- **Honest separation of evidence:** Passing the frozen suite earns a formally verified Level B record on that suite's additive work metric; passing held-out confirmation provides empirical generalization evidence but never substitutes for a universal proof.
- **Level C parametric theorems:** For algebraic recurrences and sorting/merging constructions, contributors may submit parametric pure-core Lean `4.14.0` theorems quantifying over unbounded $N$ (standard axioms only), recorded distinctly from fixed-size Level A records.

### Pillar 2 — Genuinely Harder Coupled Successors (Zero Superficial Parameter Variants)

When a race reaches `PROVEN_OPTIMAL`, `VERIFIER_LIMITED`, or sustained `SEARCH_PLATEAU` / trivialization risk, replacements MUST introduce **structural coupling or verifier generalization**, never superficial rescaling or constraint tweaks:
- **Hybrid Option A2+ versioning:** Permanently archive solved `v1` packages on disk (`spec_version: 1`, `lifecycle_state: "optimal"`, `headroom_status: "PROVEN_OPTIMAL"`, `superseded_by_version: 2`, surfaced in `solved_archive`) and admit `v2` (`supersedes_version: 1`) as the single active version in `challenges/open_races.json`. Records remain isolated by `(race_id, spec_version, case_id)`.
- **Mandatory non-duplication gate:** Every staged successor MUST pass `tools/equivalence_audit.py` with **`0`** new `proven_equivalent` or `constraint_variant` collisions before human activation.
- **Concrete Milestone 5 successor targets:**
  - *ComparatorNetwork (`CL13 v2` / `S05 v2` / `S06 v2`):* Unrestricted sorting networks at **`N = 13, 14, 15, 16`** (`Tier 4–5`, open mathematical frontier, `< 2s` Lean BT-trie verification) + generalized `O02 v2` verifier lifting `O02-2`/`O02-3` out of `VERIFIER_LIMITED`.
  - *ArithmeticCircuit:* Higher-rank coupled bilinear tensors (`<3,3,3>`, `<3,3,4>`, `<2,4,4>`, `<4,3,3>`, Strassen-style block recurrences) and denser coupled linear transforms (`12×12..16×16` over signed $\mathbb{Z}$).
  - *MemorySchedule:* Multi-branch attention + checkpointed backward DAGs (`34–50` nodes, tight SRAM `6–8`) with distinct non-isomorphic topologies (eliminating the legacy M2 `F01..F06` duplicate DAG template in `v2` upgrades).
  - *CommunicationSchedule:* Asymmetric hierarchical multi-rail topologies with non-uniform link costs and tight port limits (`port_limit = 1..2`, `R = 8..12`) that break naive ring/tree schedules.
  - *ExactTilingSchedule:* Retire flat 2D mask variants once superseded; require coupled multi-tensor or dependency-constrained tile plans (`MemorySchedule` / `ExactTilingSchedule v2`) where greedy rectangle packing is structurally suboptimal.

### Pillar 3 — Deterministic Reproducible Generators, Immutable Contracts & Bounded Lean Costs

Extend [`tools/challenge_generator.py`](../tools/challenge_generator.py) and [`tools/replenishment.py`](../tools/replenishment.py) with strict reproducibility and CPU verification envelopes:
- **Canonical provenance:** Every generated package records `(generator_id, generator_version, race_id, spec_version, seed, parameters)` and a deterministic SHA-256 `generator_digest`. Once published, `cases.json` is immutable for that `spec_version`.
- **Empirical pure-core Lean `4.14.0` `< 8s` / `8 GiB` `RLIMIT_AS` authoring ceilings** (benchmarked live across Milestone 4):

| Verifier Family | Safe Parameter Envelope for `< 8s` Lean `4.14.0` Replay (`8 GiB` `RLIMIT_AS`) | Empirical Replay Time |
|---|---|---:|
| `ArithmeticCircuit` (`arith`) | Coupled bilinear tensors, `n_in <= 24`, `max_ops <= 160`–`187`, degree `<= 2` (16-op chunked witness) | `1.9s–5.3s` |
| `ArithmeticCircuit` (`linear`) | Dense signed `12×12`–`16×16` matrices, row weight `<= 8`, `ops <= 120` (avoid `>= 18×18` / `153+` ops) | `4.6s–6.9s` |
| `ComparatorNetwork` (`sort` / `stable_sort`) | Unrestricted sorting networks up to `N = 12, 14, 16` via BT-trie zero-one checker | `0.70s–1.54s` |
| `PermutationCache` (`perm_schedule`) | `N = 64, 96, 128` (and structured block matrices), `k <= 5` blocks/row | `<= 7.23s` |
| `MemorySchedule` (`memsched`) | `34`–`50` coupled DAG nodes, `SRAM = 6..8`, `instrs <= 170` | `1.25s–2.04s` |
| `BitwiseCircuit` (`bitdag`) | `N = 8`, `M = 6..8` outputs, `ops <= 80` | `3.85s–6.53s` |
| `TropicalCircuit` (`tropdag`) | `10×10`–`16×16` matrices (`k_active <= 5`), `ops <= 150` | `2.11s–6.58s` |
| `CommunicationSchedule` (`commsched`) | `R = 8..12` ranks, `C = 6..16` chunks, `xfers <= 280`, `rounds <= 28` | `2.12s–6.00s` |

- **Staging-only replenishment:** `tools/replenishment.py` emits candidate successors strictly into `challenges/staged_successors/` with `"auto_activated": false`. No staged package enters `challenges/open_races.json` without independent Lean replay, 14-point linter PASS, equivalence clearance, and explicit human review.

### Pillar 4 — First-Class Formally Verified Lower-Bound Discovery (`#@kind bound`)

Race closure requires **both** frontiers to advance (`upper` descending, `lower` ascending; see [`docs/OPTIMALITY_AND_CLOSURE.md`](OPTIMALITY_AND_CLOSURE.md)):
- **Active lower-bound coverage is currently only `0.47%` (`2 / 429` active cases: `H08-1`, `O03-1`), plus the `8` archived `v1` races.**
- Milestone 5 prioritizes reviewed, pinned `#@kind bound` verifiers (currently fail-closed with `lower_bound_verifier_disabled` where unreviewed) in three high-value families:
  1. **`ArithmeticCircuit` (`inequality` / `lean_theorem`):** Generalize the existing bilinear flattening-rank and substitution-method Lean `4.14.0` theorems (`h07_{1,2,3}_mul_lower_bound`, `h08_1_mul_lower_bound`) to accept checkable matrix-flattening / rank-certificate witnesses for arbitrary bilinear tensors.
  2. **`MemorySchedule` (`combinatorial` / `inequality`):** Verify red-blue pebbling / cut-width / minimum-live-set lower-bound certificates quantifying over all valid topological schedules on the frozen DAG.
  3. **`ComparatorNetwork` (`sat_unsat`):** Accept independently replayed DRAT/LRAT unsatisfiability proofs coupled to a Lean-verified CNF encoding of "exists valid sorting/selection network of size `< L`", preserving fail-closed quarantine on any `lower > upper` contradiction.
- **Equal scientific prestige:** Formally verified strict lower-bound improvements and closing proofs earn full reviewed pilot credit (never awarded to heuristic search plateaus or shipped references).

### Pillar 5 — Contributor Diversity & Frontier Routing

- Surface **`MemorySchedule`** (`114` unattempted cases), **Tier 4 `ArithmeticCircuit` `v2`** (`H05 v2`–`S03 v2`), and **Tier 3–4 `CommunicationSchedule` / `TropicalCircuit`** at the top of `task_index` priority queues rather than Tier 1–2 single-pass cases.
- Continuously run `tools/sustainability_audit.py --ledger-ref origin/competition-data` in periodic read-only reporting to monitor `distinct_owner_count`, `multi_owner_cases`, `repeated_improvement_cases`, and `trivialized_families` across releases.

---

## 5. Non-Negotiable Guardrails

Every Milestone 5+ change must preserve all six invariants below without exception:

1. **Preserve Full `.sbean` Expressiveness & the Bitter Lesson:** Never hardcode human heuristic templates into verifiers or shrink the admissible search space to make proofs easier. When a valid algorithm exceeds a restricted proof strategy, reject it with `unsupported_proof_strategy` (never `mathematically_incorrect`) and classify exhausted restricted grammars as `VERIFIER_LIMITED` rather than `PROVEN_OPTIMAL`.
2. **Mandatory CPU-First Lean `4.14.0` Formal Verification:** Every accepted upper-bound record and every formal lower-bound proof must pass independent pure-core Lean `4.14.0` replay with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **standard axioms `{Classical.choice, Quot.sound, propext}` only**, within bounded CPU memory/time budgets (`8 GiB` `RLIMIT_AS`).
3. **Official GPU Benchmarking Strictly Disabled (`disabled_by_policy`):** Hardware timing remains separate from proved work metrics (`T0`–`T3`, currently disabled by policy). Local GPU experiments (such as `docs/CUBEANS_RTX5070_RESULTS.md`) are strictly `private_development_evidence_non_competitive` and never award competitive points, establish optimality, or close races.
4. **Autonomous Production Optimizer Promotion & Auto-Activation Strictly Disabled:** `autonomous_promotion_enabled: false` and `auto_activated: false` remain hard invariants. No optimizer may self-promote into production infrastructure, and no generated successor may enter `open_races.json` without independent verification and human maintainer approval.
5. **Strict Bird-Name Non-Independence (`owner_id` Deduplication):** Distinct contributors and independent replications are counted **solely** by numeric GitHub `owner_id`. Bird aliases assigned under the same operator (e.g., `ALBATROSS`, `KESTREL`, `ROBIN`, `PEREGRINE`, and all other aliases under `owner_id` `39216971` / `@Chokyotager`) ALWAYS count as **`1`** owner — never independent principals, never multi-contributor diversity, and never independent replication.
6. **License Holds & Honest Contract Scoping:** Keep all `8` `gm`-held primary families (`L05`, `L06`, `M01`–`M06`) and timing-only `E08` closed until legally/scientifically cleared. Never advertise a `scheduling_abstraction` or tile-plan proof as full floating-point kernel correctness, and preserve mandatory backward-pass contracts on all `36` `requires_backward: true` training families.

---

## 6. Reproducible Audit Commands

```bash
# 1. Live sustainability & per-family velocity audit (read-only against origin/competition-data)
python3 -m tools.sustainability_audit --ledger-ref origin/competition-data --json

# 2. Unit tests for sustainability classification & owner_id deduplication
python3 -m unittest tests/test_sustainability_audit.py -v

# 3. Structural equivalence & headroom audits (read-only)
python3 -m tools.equivalence_audit
python3 -m tools.audit_headroom --check
```
