# ML225 (v1): Exact vocabulary selection and shortest-path corpus segmentation

- **Checker family:** `DirectVocabCover` (`RaceToZero.Families.DirectVocabCover`)
- **Soundness theorem:** `RaceToZero.Families.DirectVocabCover.checkDirectVocabCover_sound`
- **Safe Bean v2 block:** `direct_vocab_cover` (`dag_vocab_cover`)
- **Contract classification:** `complete_problem`
- **Work unit:** Exact corpus token count
- **Baseline total:** 334 | **Reference total:** 173

## Executable Scope
Exact dictionary selection (|V| <= K) + symbol-exact multi-document corpus segmentation minimizing total token count (18/24/32 candidate tokens).

## Provenance
- **Source benchmark:** ConvexTok / MinGram (2026)
- **Licence:** Apache-2.0 (clean-room mathematical specification)
- **Notes:** Clean-room exact Tokenisation DAG vocabulary cover benchmark grounded in ConvexTok (2026) and MinGram (2026).

## Cases
| Case | Difficulty | Baseline | Reference |
|---|---|---:|---:|
| `ML225-1` | INTERMEDIATE (Tier 2) | 72 | 34 |
| `ML225-2` | ADVANCED (Tier 3) | 116 | 64 |
| `ML225-3` | FRONTIER (Tier 4) | 146 | 75 |
