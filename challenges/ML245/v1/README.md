# ML245 v1 -- High-locality sparse SpMV and MoE token-bucket permutation cache ordering

- **Status:** `review` / `draft` (staged Anti-Saturation Stream B open race (`ML245 v1`))
- **Checker family:** `PermutationCache` (`RaceToZero.Families.PermutationCache.checkPermCache_sound`)
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Total modeled block transfers (LRU misses + permutation table + output restoration) (minimize)

## Scope

Large-scale PermutationCache ordering over n=48, 64, and 80 token buckets (n! > 10^61..10^118, completely defeating brute-force search) with overlapping top-2 expert weight blocks, bridge blocks, and explicit permutation-table + output-restoration overhead; verified universally for bijection and exact output restoration by checkPermCache_sound.

## Cases

| Case ID | Tier | Baseline | Reference |
|---|---|---|---|
| `ML245-1` | `Tier 3` | `188` | `39` |
| `ML245-2` | `Tier 4` | `315` | `61` |
| `ML245-3` | `Frontier` | `431` | `72` |

## Equivalence Audit

Distinct access topology (MoE top-2 expert-pair clusters + shared bridges at n=48, 64, 80) with zero structural overlap against N03 v2, ML028/ML093/ML094, or any classical PermutationCache race.
