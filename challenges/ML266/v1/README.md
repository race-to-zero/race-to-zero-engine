# ML266 (v1): High-rate structured Reed-Muller & syndrome-decoding GF(2) XOR circuits (14x20, 16x24, 20x32)

- **Checker family:** `ExactLinearCode` (`RaceToZero.Families.ExactLinearCode`)
- **Soundness theorem:** `RaceToZero.Families.ExactLinearCode.checkExactLinearCode_sound`
- **Safe Bean block:** `linear_code`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact 2-input XOR gates over GF(2)
- **Baseline total:** 508 | **Reference total:** 248
- **Provenance:** Clean-room Apache-2.0 - High-Rate Reed-Muller & Golay/BCH GF(2) Weight/Activation Compression Circuits (clean-room frontier extension)

## Executable Scope
Exact straight-line 2-input XOR circuit synthesis over GF(2) for frontier high-rate Reed-Muller, Golay/BCH syndrome, and activation-compression matrices (14x20, 16x24, 20x32).

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML266-1` | Tier 4 | 121 | 64 |
| `ML266-2` | Tier 4 | 111 | 58 |
| `ML266-3` | Tier 5 | 276 | 126 |
