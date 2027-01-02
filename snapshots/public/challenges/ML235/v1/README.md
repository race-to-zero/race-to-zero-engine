# ML235 v1 -- Block-coupled MXFP4 asymmetric outlier smoothing circuits (H4/H8 ceiling)

- **Checker family:** `HadamardOrthogonalCircuit` (`RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact worst-case squared outlier incoherence (x1000 ceiling) (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact integer orthogonal smoothing under strict small-block hardware constraint (allowed_blocks=[4,8] only, depth 3) on n=32, 48, 64 asymmetric positive/negative SwiGLU outlier ensembles; forces cross-block scattering permutations.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML235-1` | `Tier 3` | `18578` | `4106` |
| `ML235-2` | `Tier 4` | `27746` | `5276` |
| `ML235-3` | `Frontier` | `36841` | `5252` |

## Scope Disclaimer

Exact integer orthogonal rotation norm preservation and worst-case squared incoherence ceiling only; excludes FP4 rounding noise and GPU warp-shuffle latency.
