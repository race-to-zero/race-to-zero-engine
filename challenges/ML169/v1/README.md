# ML169 (v1): Binary neural network XNOR-parity linear layer over GF(2)

- **Checker family:** `ExactLinearCode` (`RaceToZero.Families.ExactLinearCode`)
- **Soundness theorem:** `RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact 2-input XOR gates over GF(2)
- **Baseline total:** 132 | **Reference total:** 59

## Executable Scope
Exact straight-line XOR circuit synthesis over GF(2) for correlated binary neural net XNOR-parity linear layers (8x8, 10x10, 12x12).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML169-1` | 24 | 13 |
| `ML169-2` | 42 | 19 |
| `ML169-3` | 66 | 27 |
