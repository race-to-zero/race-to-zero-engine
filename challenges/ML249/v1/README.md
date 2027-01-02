# ML249 (v1): Multi-script lossless subword merge-table optimization with coupled frequency weights

- **Checker family:** `ExhaustiveMergeTable` (`RaceToZero.Families.ExhaustiveMergeTable`)
- **Soundness theorem:** `RaceToZero.Families.ExhaustiveMergeTable.checkExhaustiveMergeTable_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact post-merge corpus token count
- **Baseline total:** 500 | **Reference total:** 496

## Executable Scope
Exact ordered BPE bottom-up merge-rule table synthesis (20/24/28 merges) with deterministic left-to-right non-overlapping rewrite semantics.

## Provenance
Clean-room multi-script lossless BPE merge-table benchmark with coupled cross-script bridge symbols and 20-28 sequential merge rules. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML249-1` | `Tier 4` | 124 | 122 |
| `ML249-2` | `Tier 4` | 166 | 165 |
| `ML249-3` | `Tier 5` | 210 | 209 |
