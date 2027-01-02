# ML229 v1 -- Complex and quaternion block-algebra matrix multiplication tensors

- **Checker family:** `BilinearTensor` (`RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Bilinear multiplications (tensor rank R) (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact real-embedded integer/rational (denom>=1) bilinear tensor rank for non-commutative block algebras: C^{2x2}xC^{2x3} (48->33), C^{2x3}xC^{3x3} (72->45), and H^{2x2}xH^{2x2} (128->56 at denom=2). Signed +-1 algebraic tensor structure is strictly distinct from all existing dense/sparse GEMM races.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML229-1` | `Tier 4` | `48` | `33` |
| `ML229-2` | `Tier 5` | `72` | `45` |
| `ML229-3` | `Frontier` | `128` | `56` |

## Scope Disclaimer

Exact integer/rational non-commutative bilinear tensor rank only; excludes addition latency beyond max_add_ops, floating-point rounding, backward gradients, and GPU kernel timing.
