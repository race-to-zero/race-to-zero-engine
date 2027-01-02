# ML173 (v1): Polar-code Arikan butterfly factorisation over GF(2)

- **Checker family:** `ExactLinearCode` (`RaceToZero.Families.ExactLinearCode`)
- **Soundness theorem:** `RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact 2-input XOR gates over GF(2)
- **Baseline total:** 148 | **Reference total:** 72

## Executable Scope
Exact straight-line XOR circuit synthesis over GF(2) for Arikan Kronecker polar-code generator matrices (7x8, 10x12, 12x16).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML173-1` | 27 | 16 |
| `ML173-2` | 50 | 21 |
| `ML173-3` | 71 | 35 |
