# ML234 v1 -- Large-scale n=32/48/64 SpinQuant and QuaRot multi-outlier rotation circuits

- **Checker family:** `HadamardOrthogonalCircuit` (`RaceToZero.Families.HadamardOrthogonalCircuit.checkHadamardOrthogonal_sound`)
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact worst-case squared outlier incoherence (x1000 ceiling) (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Exact integer orthogonal rotation coherence minimization over large dimensions (n=32, 48, 64; allowed_blocks up to 32; depth 3) on multi-scale 3-outlier + harmonic ensembles; distinct from ML210-ML212.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML234-1` | `Tier 3` | `11160` | `4793` |
| `ML234-2` | `Tier 4` | `16425` | `5203` |
| `ML234-3` | `Frontier` | `23220` | `5286` |

## Scope Disclaimer

Exact integer orthogonal rotation norm preservation and worst-case squared incoherence ceiling only; excludes FP4 rounding noise and GPU warp-shuffle latency.
