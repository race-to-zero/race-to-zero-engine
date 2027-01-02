# ML228 v1 -- Open-research rectangular GEMM bilinear rank (<2,4,5>, <3,3,5>, <3,4,4>)

- **Checker family:** `BilinearTensor` (`RaceToZero.Families.BilinearTensor.checkBilinearTensor_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Bilinear multiplications (tensor rank R) (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact non-commutative integer/rational (denom>=1) bilinear tensor rank decompositions for open-research rectangular GEMM tiles <2,4,5> (40->35), <3,3,5> (45->38), and <3,4,4> (48->42). Sorted mode triples (8,10,20), (9,15,15), and (12,12,16) are strictly non-duplicate across open_races.json.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML228-1` | `Tier 4` | `40` | `35` |
| `ML228-2` | `Tier 5` | `45` | `38` |
| `ML228-3` | `Frontier` | `48` | `42` |

## Scope Disclaimer

Exact integer/rational non-commutative bilinear tensor rank only; excludes addition latency beyond max_add_ops, floating-point rounding, backward gradients, and GPU kernel timing.
