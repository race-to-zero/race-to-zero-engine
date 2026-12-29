# O04 (v1) — Integer bit packing

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.BitwiseCodec.checkBitPack_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Fixed-width logical and shift operations`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `O04-1` | `4` | `2` | `potentially_verifier_limited` |
| `O04-2` | `5` | `3` | `potentially_verifier_limited` |
| `O04-3` | `6` | `4` | `potentially_verifier_limited` |
| **Total** | **`15`** | **`9`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/O04/v1/reference.sbean
python3 -m checkers.replay --input challenges/O04/v1/reference.sbean
```
