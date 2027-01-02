# ML246 (v1): Hard multilingual + code corpus overlapping byte/subword direct vocabulary cover

- **Checker family:** `DirectVocabCover` (`RaceToZero.Families.DirectVocabCover`)
- **Soundness theorem:** `RaceToZero.Families.DirectVocabCover.checkDirectVocabCover_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact corpus token count
- **Baseline total:** 812 | **Reference total:** 520

## Executable Scope
Exact dictionary selection (|V| <= K) + symbol-exact multi-document corpus segmentation minimizing total token count (40/52/64 overlapping candidate tokens).

## Provenance
Clean-room hard multilingual + source-code overlapping vocabulary cover benchmark scaling candidate pools to 40-64 overlapping subwords. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML246-1` | `Tier 4` | 211 | 135 |
| `ML246-2` | `Tier 4` | 272 | 190 |
| `ML246-3` | `Tier 5` | 329 | 195 |
