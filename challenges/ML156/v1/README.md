# ML156 (v1): Token-merge BPE segmentation edit-script alignment

- **Checker family:** `GraphDP` (`RaceToZero.Families.GraphDP`)
- **Soundness theorem:** `RaceToZero.Families.GraphDP.checkEditScript_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact edit-script operations (sub + ins + del)
- **Baseline total:** 45 | **Reference total:** 9

## Executable Scope
Exact integer-token edit-script alignment modeling BPE subword merge/split sequences (lengths 12/16/20, alphabet 8).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML156-1` | 11 | 3 |
| `ML156-2` | 17 | 3 |
| `ML156-3` | 17 | 3 |
