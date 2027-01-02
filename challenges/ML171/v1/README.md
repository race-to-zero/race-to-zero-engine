# ML171 (v1): LDPC quasi-cyclic syndrome-check XOR sharing

- **Checker family:** `ExactLinearCode` (`RaceToZero.Families.ExactLinearCode`)
- **Soundness theorem:** `RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact 2-input XOR gates over GF(2)
- **Baseline total:** 166 | **Reference total:** 110

## Executable Scope
Exact straight-line XOR circuit synthesis over GF(2) for quasi-cyclic LDPC syndrome parity-check matrices (8x10, 10x12, 12x16).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML171-1` | 32 | 23 |
| `ML171-2` | 50 | 35 |
| `ML171-3` | 84 | 52 |
