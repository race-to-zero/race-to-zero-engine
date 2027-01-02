# ML236 v1 -- Tight-SRAM Transformer+Mamba-hybrid fwd+bwd rematerialization DAGs

- **Checker family:** `FusionRematDAG` (`RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Weighted HBM IO + rematerialization cost (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Symbolic weighted-SRAM fusion and rematerialization scheduling across 4, 5, and 6 interleaved Transformer+Mamba-hybrid fwd+bwd tiles (48, 59, 70 nodes; tight SRAM caps 16, 17, 17) with forward SSM state carry and reverse state-gradient carry chains.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML236-1` | `Tier 3` | `612` | `406` |
| `ML236-2` | `Tier 4` | `766` | `456` |
| `ML236-3` | `Frontier` | `920` | `546` |

## Scope Disclaimer

Discrete symbolic SRAM capacity, dependency residency, and weighted IO/recompute scheduling abstraction only; does not prove floating-point autodiff or GPU kernel timing.
