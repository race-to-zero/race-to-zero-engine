# ML172 (v1): MDS / AES-style GF(2) diffusion matrix synthesis

- **Checker family:** `ExactLinearCode` (`RaceToZero.Families.ExactLinearCode`)
- **Soundness theorem:** `RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact 2-input XOR gates over GF(2)
- **Baseline total:** 130 | **Reference total:** 74

## Executable Scope
Exact straight-line XOR circuit synthesis over GF(2) for dense high-branch-number MDS cryptographic diffusion matrices (8x8, 10x10, 12x12).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML172-1` | 33 | 17 |
| `ML172-2` | 39 | 25 |
| `ML172-3` | 58 | 32 |
