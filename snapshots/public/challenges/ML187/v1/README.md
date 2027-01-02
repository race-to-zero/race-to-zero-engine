# ML187 (v1): Blackwell 4:8 NVFP4 SwiGLU coupled {W_up, W_gate} channel permutation

- **Checker family:** `NMChannelPermMask` (`RaceToZero.Families.NMChannelPermMask`)
- **Soundness theorem:** `RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact pruned integer saliency loss
- **Baseline total:** 20646 | **Reference total:** 7269

## Executable Scope
Coupled multi-layer Transformer channel permutation and hardware N:M (2:4, 4:8, 2:8) block-sparse mask synthesis (d_in=16/24/32, 2-4 coupled layers) minimizing exact pruned saliency loss.

## Provenance
Clean-room Blackwell pairwise 4:8 NVFP4 coupled SwiGLU pruning benchmark derived from Blackwell sparse tensor-core studies (2026). (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML187-1` | 3497 | 1346 |
| `ML187-2` | 5933 | 1586 |
| `ML187-3` | 11216 | 4337 |
