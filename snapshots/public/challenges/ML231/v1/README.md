# ML231 v1 -- Causal block-triangular attention and Kronecker mixed-dimension contractions

- **Checker family:** `BilinearTensor` (`RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Bilinear multiplications (tensor rank R) (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact integer/rational bilinear tensor rank for causal block-upper-triangular multiplications (4x4: 32->28, 6x6: 80->70) and mixed-dimension Kronecker <4,6,4> (96->77). Distinct from disjoint direct sums (ML102) and symmetric Gram forms (ML103).

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML231-1` | `Tier 4` | `32` | `28` |
| `ML231-2` | `Tier 5` | `80` | `70` |
| `ML231-3` | `Frontier` | `96` | `77` |

## Scope Disclaimer

Exact integer/rational non-commutative bilinear tensor rank only; excludes addition latency beyond max_add_ops, floating-point rounding, backward gradients, and GPU kernel timing.
