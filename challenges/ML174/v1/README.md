# ML174 (v1): Error-correcting KV-cache SEC-DED parity encoder

- **Checker family:** `ExactLinearCode` (`RaceToZero.Families.ExactLinearCode`)
- **Soundness theorem:** `RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact 2-input XOR gates over GF(2)
- **Baseline total:** 184 | **Reference total:** 97

## Executable Scope
Exact straight-line XOR circuit synthesis over GF(2) for systematic KV-cache SEC-DED error-correcting parity encoders (6x10, 8x12, 10x16).

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML174-1` | 32 | 20 |
| `ML174-2` | 54 | 31 |
| `ML174-3` | 98 | 46 |
