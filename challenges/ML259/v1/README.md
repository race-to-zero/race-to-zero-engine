# ML259 (v1): Heavy-tailed multi-document causal ring-attention buddy pairing (32-128 GPUs)

- **Checker family:** `BuddyRingAttentionBalance` (`RaceToZero.Families.BuddyRingAttentionBalance`)
- **Soundness theorem:** `RaceToZero.Families.BuddyRingAttentionBalance.checkBuddyRingBalance_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact scaled Ring-Attention KV communication proxy
- **Baseline total:** 40484864 | **Reference total:** 38764544

## Executable Scope
Heavy-tailed multi-document causal ring-attention buddy pairing (32/64/128 GPUs, 56/72/88 sequences with 32x-128x length skew, tight 7-8% dual linear and quadratic causal tolerances).

## Provenance
Clean-room heavy-tailed multi-document causal ring-attention buddy-pairing benchmark scaling beyond ML201-ML203 to 32-128 GPUs and 56-88 extreme-skew documents. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML259-1` | `Tier 4` | 1736704 | 1351680 |
| `ML259-2` | `Tier 4` | 7487488 | 7036928 |
| `ML259-3` | `Tier 5` | 31260672 | 30375936 |
