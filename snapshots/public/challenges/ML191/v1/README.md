# ML191 (v1): Cyclic multi-branch MoE + LayerNorm/GeLU compiler IR extraction

- **Checker family:** `EGraphIRRewrite` (`RaceToZero.Families.EGraphIRRewrite`)
- **Soundness theorem:** `RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact unique shared e-node cost
- **Baseline total:** 986 | **Reference total:** 649

## Executable Scope
Certified cyclic e-graph DAG extraction (10-27 e-classes, 24-78 e-nodes) with common-subexpression sharing, strict topological rank acyclicity, and universal peak tensor memory liveness bounds.

## Provenance
Clean-room multi-branch MoE + normalization/activation cyclic e-graph extraction benchmark derived from MLIR eqsat (2025) and DialEgg (CGO 2025). (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML191-1` | 217 | 137 |
| `ML191-2` | 321 | 222 |
| `ML191-3` | 448 | 290 |
