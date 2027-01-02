# ML248 (v1): Deep-DAG BPE exhaustive merge-table synthesis with conflicting merge priorities

- **Checker family:** `ExhaustiveMergeTable` (`RaceToZero.Families.ExhaustiveMergeTable`)
- **Soundness theorem:** `RaceToZero.Families.ExhaustiveMergeTable.checkExhaustiveMergeTable_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact post-merge corpus token count
- **Baseline total:** 424 | **Reference total:** 416

## Executable Scope
Exact ordered BPE bottom-up merge-rule table synthesis (18/22/26 merges) with deterministic left-to-right non-overlapping rewrite semantics.

## Provenance
Clean-room APX-hard deep-DAG sequential BPE merge-table benchmark scaling to 18-26 merges and 260-420 symbols with conflicting overlapping merge chains. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML248-1` | `Tier 4` | 113 | 111 |
| `ML248-2` | `Tier 4` | 141 | 140 |
| `ML248-3` | `Tier 5` | 170 | 165 |
