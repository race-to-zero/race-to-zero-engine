# ML254 (v1): Coupled 4:8 and 2:8 wide-matrix channel-permutation structured sparsity

- **Checker family:** `NMChannelPermMask` (`RaceToZero.Families.NMChannelPermMask`)
- **Soundness theorem:** `RaceToZero.Families.NMChannelPermMask.checkNMChannelPermMask_sound`
- **Contract classification:** `mathematical_subproblem`
- **Work unit:** Exact pruned integer saliency loss
- **Baseline total:** 59642 | **Reference total:** 32782

## Executable Scope
Wide coupled 4-layer channel permutation and 4:8 / 2:8 block-sparse mask synthesis (d_in=40/40/48, 20/24/24 total rows) minimizing exact pruned Wanda saliency loss.

## Provenance
Clean-room wide-matrix coupled 4:8 and 2:8 structured sparsity benchmark scaling beyond ML186-ML188 to d_in=40-48 and 4 conflicting coupled layers. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML254-1` | `Tier 4` | 12487 | 4620 |
| `ML254-2` | `Tier 4` | 26195 | 19084 |
| `ML254-3` | `Tier 5` | 20960 | 9078 |
