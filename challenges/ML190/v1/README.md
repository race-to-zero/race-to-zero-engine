# ML190 (v1): DialEgg fused matmul/quantization rewrite extraction under memory cap

- **Checker family:** `EGraphIRRewrite` (`RaceToZero.Families.EGraphIRRewrite`)
- **Soundness theorem:** `RaceToZero.Families.EGraphIRRewrite.checkEGraphIRRewrite_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact unique shared e-node cost
- **Baseline total:** 869 | **Reference total:** 566

## Executable Scope
Certified cyclic e-graph DAG extraction (10-27 e-classes, 24-78 e-nodes) with common-subexpression sharing, strict topological rank acyclicity, and universal peak tensor memory liveness bounds.

## Provenance
Clean-room memory-constrained cyclic e-graph rewrite extraction benchmark derived from DialEgg (CGO 2025) and Triton/XLA fused quantization rewrites. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML190-1` | 188 | 117 |
| `ML190-2` | 275 | 191 |
| `ML190-3` | 406 | 258 |
