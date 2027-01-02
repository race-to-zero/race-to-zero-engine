# ML230 v1 -- Large fused SwiGLU dual-projection and QKV shared-operand bilinear tensors

- **Checker family:** `BilinearTensor` (`RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Bilinear multiplications (tensor rank R) (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact non-commutative integer/rational bilinear tensor rank for large Transformer shared-operand projections strictly exceeding ML118: fused SwiGLU <2,4,8> (64->56), QKV <2,4,9> (72->63), and QKV <3,3,9> (81->69). Sorted mode triples (8,16,32), (8,18,36), and (9,27,27) are unique across the entire catalogue.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML230-1` | `Tier 4` | `64` | `56` |
| `ML230-2` | `Tier 5` | `72` | `63` |
| `ML230-3` | `Frontier` | `81` | `69` |

## Scope Disclaimer

Exact integer/rational non-commutative bilinear tensor rank only; excludes addition latency beyond max_add_ops, floating-point rounding, backward gradients, and GPU kernel timing.
