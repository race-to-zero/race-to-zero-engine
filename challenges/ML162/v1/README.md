# ML162 (v1): Banded biological DNA/protein sequence edit-script alignment

- **Checker family:** `GraphDP` (`RaceToZero.Families.GraphDP`)
- **Soundness theorem:** `RaceToZero.Families.GraphDP.checkEditScript_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact edit-script operations (sub + ins + del)
- **Baseline total:** 52 | **Reference total:** 10

## Executable Scope
Exact banded biological sequence edit-script alignment over 4-symbol nucleotide sequences with indels (lengths 16/20/24).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML162-1` | 13 | 4 |
| `ML162-2` | 20 | 3 |
| `ML162-3` | 19 | 3 |
