# ML188 (v1): Cross-layer high-sparsity 2:8 & 2:4 conflicting-outlier channel permutation

- **Checker family:** `NMChannelPermMask` (`RaceToZero.Families.NMChannelPermMask`)
- **Soundness theorem:** `RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact pruned integer saliency loss
- **Baseline total:** 29848 | **Reference total:** 20128

## Executable Scope
Coupled multi-layer Transformer channel permutation and hardware N:M (2:4, 4:8, 2:8) block-sparse mask synthesis (d_in=16/24/32, 2-4 coupled layers) minimizing exact pruned saliency loss.

## Provenance
Clean-room high-sparsity coupled 2:8 and 2:4 channel-permutation benchmark with conflicting multi-layer Wanda saliency distributions. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML188-1` | 6952 | 4813 |
| `ML188-2` | 7194 | 2999 |
| `ML188-3` | 15702 | 12316 |
