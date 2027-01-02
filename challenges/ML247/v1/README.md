# ML247 (v1): High-overlap scientific and mathematical formula tokenizer vocabulary cover

- **Checker family:** `DirectVocabCover` (`RaceToZero.Families.DirectVocabCover`)
- **Soundness theorem:** `RaceToZero.Families.DirectVocabCover.checkDirectVocabCover_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact corpus token count
- **Baseline total:** 911 | **Reference total:** 556

## Executable Scope
Exact dictionary selection (|V| <= K) + symbol-exact multi-document corpus segmentation minimizing total token count (44/56/68 overlapping candidate tokens).

## Provenance
Clean-room high-overlap scientific and LaTeX/formula vocabulary cover benchmark with tight vocabulary budgets K=10/12/14 across 44-68 competing candidates. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML247-1` | `Tier 4` | 238 | 130 |
| `ML247-2` | `Tier 4` | 305 | 181 |
| `ML247-3` | `Tier 5` | 368 | 245 |
