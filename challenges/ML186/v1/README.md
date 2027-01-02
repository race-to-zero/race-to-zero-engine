# ML186 (v1): Coupled Attention QKV 2:4 Sparse Tensor Core channel permutation

- **Checker family:** `NMChannelPermMask` (`RaceToZero.Families.NMChannelPermMask`)
- **Soundness theorem:** `RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact pruned integer saliency loss
- **Baseline total:** 26073 | **Reference total:** 8999

## Executable Scope
Coupled multi-layer Transformer channel permutation and hardware N:M (2:4, 4:8, 2:8) block-sparse mask synthesis (d_in=16/24/32, 2-4 coupled layers) minimizing exact pruned saliency loss.

## Provenance
Clean-room coupled QKV 2:4 channel-permutation pruning benchmark derived from Wanda and zero-overhead Transformer channel permutation literature (2025-2026). (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML186-1` | 4493 | 1556 |
| `ML186-2` | 8172 | 2877 |
| `ML186-3` | 13408 | 4566 |
