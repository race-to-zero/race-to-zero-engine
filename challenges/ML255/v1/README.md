# ML255 (v1): Dense cyclic e-graph fused-attention + RoPE + RMSNorm rewrite extraction

- **Checker family:** `EGraphIRRewrite` (`RaceToZero.Families.EGraphIRRewrite`)
- **Soundness theorem:** `RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact unique shared e-node cost
- **Baseline total:** 860 | **Reference total:** 573

## Executable Scope
Dense multi-tier cyclic e-graph extraction (17/18/20 e-classes, 83-103 competing e-nodes, ~5.1 rules/class) enforcing strict acyclicity, CSE sharing, and tight peak tensor memory bounds.

## Provenance
Clean-room high-density multi-tier cyclic e-graph benchmark with 4-6 competing rewrite rules per class, nested norm/RoPE CSE diamonds, and tight memory caps. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML255-1` | `Tier 4` | 247 | 183 |
| `ML255-2` | `Tier 4` | 290 | 183 |
| `ML255-3` | `Tier 5` | 323 | 207 |
