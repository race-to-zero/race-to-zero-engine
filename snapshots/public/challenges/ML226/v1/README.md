# ML226 (v1): Exact sequential bottom-up BPE merge-rule table synthesis

- **Checker family:** `ExhaustiveMergeTable` (`RaceToZero.Families.ExhaustiveMergeTable`)
- **Soundness theorem:** `RaceToZero.Families.ExhaustiveMergeTable.checkExhaustiveMergeTable_sound`
- **Safe Bean v2 block:** `exhaustive_merge_table` (`bpe_merge_table`)
- **Contract classification:** `complete_problem`
- **Work unit:** Exact post-merge corpus token count
- **Baseline total:** 170 | **Reference total:** 162

## Executable Scope
Exact ordered BPE bottom-up merge-rule table synthesis (8/12/16 merges) with deterministic left-to-right non-overlapping rewrite semantics.

## Provenance
- **Source benchmark:** Exact BPE complexity analysis (Nov 2026)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room APX-hard sequential bottom-up BPE merge-rule table synthesis benchmark grounded in 2026 formal BPE complexity theory.

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML226-1` | INTERMEDIATE (Tier 2) | 46 | 44 |
| `ML226-2` | ADVANCED (Tier 3) | 57 | 55 |
| `ML226-3` | FRONTIER (Tier 4) | 67 | 63 |
