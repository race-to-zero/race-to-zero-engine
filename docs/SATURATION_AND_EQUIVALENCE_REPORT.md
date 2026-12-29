# Saturation, Canonical Equivalence & Optimiser Research Report (Wave A2)

> **Classification:** Read-only analysis over the current 60 packaged races (`180` cases) plus live `origin/competition-data` (`75` `plan_evaluated` events). Optimiser saturation benchmark outputs are **`private_development_evidence_non_competitive`** with **`autonomous_promotion_enabled: false`**.
>
> **Core invariant:** Eval count, agent consensus, elapsed time, and unverified lower-bound leads may ONLY set `SEARCH_PLATEAU` / `LOWER_BOUND_PENDING`. **Never** `PROVEN_OPTIMAL`.

---

## 1. Canonical Structural Equivalence Findings (`tools/equivalence_audit.py`)

Persisted in [`challenges/equivalence_registry.json`](../challenges/equivalence_registry.json) (`63,519 B`) across **110 packaged races / 330 cases** (Milestone 3 complete — **`0` new `proven_equivalent` or `constraint_variant` duplicates introduced by the 50 new M3 races!**):

- **Exact `proven_equivalent` groups:** `3` (`redundant_exact_cases = 3`, **`0.91%`**, down from `1.67%` at M2)
- **Exact-duplicate subgroups *inside* `constraint_variant` groups:** `15` pre-existing M2 cases → **`18 / 330 = 5.45%` total exact duplicates** (down from `10.00%` at M2)
- **`constraint_variant` groups:** `8` (`redundant_variant_cases = 35`, **`10.61%`**, down from `19.44%` at M2)
- **`heuristic_similar` groups:** `61` (up from `32` at M2 — same family/submode + shape, distinct operator payloads)

### Exact Findings

| Relationship | Group(s) | Cases | Exact Difference / Finding |
|---|---|---|---|
| **`proven_equivalent`** | `EQ-0ed44b4509`, `EQ-ae398c9208`, `EQ-753ed21094` (`tiles`) | `A06-1..3 ≡ S04-1..3` | **Identical** mask and `max_tiles` (exact duplicate!) |
| **`constraint_variant` (with exact subgroups!)** | `EQ-d424d03724`, `EQ-67a2e4c06a`, `EQ-cee8cc793a` (`memsched`) | `A05, F01..F06, I03, N01, N04, P08` (all 3 cases) | Identical DAG topology across 11 races! Within them, **`F01 ≡ F04 ≡ F06 ≡ I03`** and **`F02 ≡ F05 ≡ N01`** share **identical** `allow_recompute`, `load_cost`, `store_cost`, and `recompute_cost` on all 3 cases (`15` exact duplicates!) |
| **`constraint_variant`** | `EQ-f651ff167b`, `EQ-92f75fdb91`, `EQ-fdbc66d752` (`dag/linear`) | `C06-1..3` vs `I02-1..3` | Identical `matrix_W`; differs only in `max_l1` (`12/14/16` vs `10/12/14`) |
| **`constraint_variant`** | `EQ-a2234ef5c3`, `EQ-b193336b3b` (`network/stable_sort`) | `CL13-1` vs `S05-2`, `CL13-2` vs `S05-3` | Identical sort width; differs only in `max_comparators` (`64` vs `60`, `96` vs `77`) |

**Anti-farming recommendation:** Route contributors away from `proven_equivalent` duplicates (`A06`/`S04`, `F01`/`F04`/`F06`/`I03`, `F02`/`F05`/`N01`), award zero duplicate discovery points across identical `(core, constraints)` tuples, and diversify future `memsched` / `tiles` generators with distinct graph/mask topologies in Wave B / Milestone 3.

---

## 2. Saturation Registry & Inventory Health (`tools/saturation_registry.py`)

Persisted in [`challenges/saturation_registry.json`](../challenges/saturation_registry.json) (`253,569 B`), evaluated against M3 `challenges/open_races.json` (**110 races / 330 cases**), `challenges/headroom_report.json`, `challenges/registry/problems.json`, and read-only `origin/competition-data:events/ledger.jsonl` (`75` `plan_evaluated` events; `main`'s `events/ledger.jsonl` remains `0` B):

| Metric | M2 (60 races / 180 cases) | M3 (110 races / 330 cases) |
|---|---:|---:|
| Packaged races / cases | `60` / `180` | **`110` / `330`** |
| Draft families / cases remaining | `85` / `256` | **`35` / `106`** |
| `search_ready_cases` | `157` | **`306`** |
| `formally_optimal_cases` (`PROVEN_OPTIMAL`) | `22` (`12.22%` LB coverage) | **`23` (`6.97%` LB coverage)** |
| `verifier_limited_cases` (`VERIFIER_LIMITED`) | `1` (`POTENTIALLY_VERIFIER_LIMITED`: `1`) | **`1` (`POTENTIALLY_VERIFIER_LIMITED`: `1`)** |
| `HEADROOM_DEMONSTRATED` / `HEADROOM_UNKNOWN` | `146` / `12` | **`296` / `11`** |
| `SEARCH_PLATEAU` / `LOWER_BOUND_PENDING` | `0` / `0` | **`0` / `0`** *(at `plateau_min_submissions=3`)* |
| `equivalent_instance_pct` (`proven_equivalent` / incl. subgroups) | `1.67%` / `10.00%` | **`0.91%` / `5.45%`** |
| `constraint_variant_pct` | `19.44%` | **`10.61%`** |
| Tier distribution (`tier_0..5`) | `0 / 84 / 56 / 38 / 2 / 0` | **`0 / 89 / 97 / 114 / 30 / 0`** |
| Estimated runway at current solve rate | `7.1` days | **`13.3` days** |

*(Includes `H07 v2` active at `spec_version=2, tier=3`, `H07 v1` archived on disk as `PROVEN_OPTIMAL`, and `H08-1` closed as `PROVEN_OPTIMAL`.)*

---

## 3. CPU-Only Research Optimiser Saturation Benchmark (`bench/optimiser_saturation_bench.py`)

Deterministic pure-stdlib benchmark (`seeds=(11, 23, 37)`, `budget_small=120`, `budget_scaled=180`, 2 families: `perm_cache` + `bit_xor_cover`, 2 scales, `autonomous_promotion_enabled=false`):

| Optimiser | Mean Gain % | Evals to 1st Gain | Time to 1st Gain (ms) | Plateau Escape Rate | Cross-Family Transfer Δ% | Archive Diversity | Seed Std % | Scale Gen Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`hill_climb`** | **`38.377%`** | **`1.92`** | **`0.022`** | `0.618` | `-3.031%` | `7.75` | `10.873%` | `0.950` |
| **`sa_archive`** | `35.501%` | `5.50` | `0.065` | **`0.747`** | **`-1.515%`** | **`8.83`** | `12.217%` | **`1.021`** |
| `random_search` | `19.711%` | `4.83` | `0.081` | `0.584` | `-2.651%` | `8.08` | `9.008%` | `0.618` |

**Honest takeaway:** Simple greedy `hill_climb` achieved the best mean fixed-budget gain (`38.38%`) and fastest first gain (`1.92` evals) on short budgets, whereas `sa_archive` (MAP-Elites-style behaviour archive + simulated annealing) escaped plateaus more reliably (`0.747` vs `0.618`), covered more niches (`8.83` vs `7.75`), and generalized better to scaled instances (`1.021` vs `0.950`). Naive cross-family permutation warm-start (`perm_cache → bit_xor_cover`) hurt all three optimisers (`-1.515%` to `-3.031%`), confirming that feature-less permutation reuse does not transfer across unrelated row semantics.

---

## 4. Reproducible Commands

```bash
# Unit tests (pure stdlib)
/usr/bin/python3 -m unittest tests/test_saturation_and_equivalence.py -v

# Equivalence audit (read-only; add --write in Wave B to emit challenges/equivalence_registry.json)
/usr/bin/python3 -m tools.equivalence_audit

# Saturation registry vs live origin/competition-data (read-only)
TMP_LED="$(mktemp)"
git show origin/competition-data:events/ledger.jsonl > "$TMP_LED"
/usr/bin/python3 -m tools.saturation_registry --ledger "$TMP_LED"
rm -f "$TMP_LED"

# CPU-only research optimiser benchmark (autonomous_promotion_enabled=false)
/usr/bin/python3 -m bench.optimiser_saturation_bench --budget-small 120 --budget-scaled 180
```
