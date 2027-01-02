# ML158 (v1): Sequence alignment Levenshtein edit-script synthesis

- **Checker family:** `GraphDP` (`RaceToZero.Families.GraphDP`)
- **Soundness theorem:** `RaceToZero.Families.GraphDP.checkEditScript_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact edit-script operations (sub + ins + del)
- **Baseline total:** 51 | **Reference total:** 10

## Executable Scope
Exact sequence-alignment edit-script synthesis over shifted/indel token streams (lengths 14/18/22, alphabet 6).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML158-1` | 15 | 3 |
| `ML158-2` | 17 | 4 |
| `ML158-3` | 19 | 3 |
