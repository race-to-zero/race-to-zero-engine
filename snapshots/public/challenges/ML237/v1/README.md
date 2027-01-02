# ML237 v1 -- Tight-SRAM MoE router and dual-expert SwiGLU checkpointing DAGs

- **Checker family:** `FusionRematDAG` (`RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Weighted HBM IO + rematerialization cost (minimize)
- **Licence:** Apache-2.0 (clean-room specification)

## Scope

Symbolic weighted-SRAM scheduling for MoE router + dual-expert SwiGLU fwd+bwd chunks with global auxiliary load-balance barrier and dual expert weight-gradient accumulators across 4, 5, and 6 chunks (50, 61, 72 nodes; tight SRAM caps 16, 17, 18).

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML237-1` | `Tier 3` | `582` | `426` |
| `ML237-2` | `Tier 4` | `726` | `538` |
| `ML237-3` | `Frontier` | `870` | `602` |

## Scope Disclaimer

Discrete symbolic SRAM capacity, dependency residency, and weighted IO/recompute scheduling abstraction only; does not prove floating-point autodiff or GPU kernel timing.
