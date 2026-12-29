# O06 (v1) — Run-length encoding

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.BitwiseCodec.checkRleCodec_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Temporary word transfers`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `O06-1` | `6` | `4` | `potentially_verifier_limited` |
| `O06-2` | `8` | `6` | `potentially_verifier_limited` |
| `O06-3` | `10` | `8` | `potentially_verifier_limited` |
| **Total** | **`24`** | **`18`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/O06/v1/reference.sbean
python3 -m checkers.replay --input challenges/O06/v1/reference.sbean
```
