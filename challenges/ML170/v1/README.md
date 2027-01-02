# ML170 (v1): Walsh-Hadamard & Reed-Muller linear transform over GF(2)

- **Checker family:** `ExactLinearCode` (`RaceToZero.Families.ExactLinearCode`)
- **Soundness theorem:** `RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact 2-input XOR gates over GF(2)
- **Baseline total:** 171 | **Reference total:** 87

## Executable Scope
Exact straight-line XOR circuit synthesis over GF(2) for structured Walsh-Hadamard / Reed-Muller parity transforms (8x8, 10x10, 12x12).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML170-1` | 35 | 17 |
| `ML170-2` | 54 | 30 |
| `ML170-3` | 82 | 40 |
