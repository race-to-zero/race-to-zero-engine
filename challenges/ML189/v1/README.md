# ML189 (v1): MLIR eqsat shared-subexpression tensor algebra DAG extraction

- **Checker family:** `EGraphIRRewrite` (`RaceToZero.Families.EGraphIRRewrite`)
- **Soundness theorem:** `RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact unique shared e-node cost
- **Baseline total:** 774 | **Reference total:** 526

## Executable Scope
Certified cyclic e-graph DAG extraction (10-27 e-classes, 24-78 e-nodes) with common-subexpression sharing, strict topological rank acyclicity, and universal peak tensor memory liveness bounds.

## Provenance
Clean-room cyclic e-graph CSE extraction benchmark derived from MLIR eqsat (2025) and DialEgg (CGO 2025). (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML189-1` | 166 | 116 |
| `ML189-2` | 265 | 163 |
| `ML189-3` | 343 | 247 |
