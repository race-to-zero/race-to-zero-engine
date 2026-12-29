# O05 (v1) — Delta decoding

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

Clean-room Apache-2.0 specification verified in pure core Lean 4.14.0 (`RaceToZero.Families.BitwiseCodec.checkDeltaCodec_sound`, zero `sorry`, zero `native_decide`, standard axioms only).

## Frozen Cases & Verified Baselines

| Case | Baseline (`Scratch words read and written`) | Verified Reference Floor | Search Space |
|---|---:|---:|---|
| `O05-1` | `30` | `30` | `potentially_verifier_limited` |
| `O05-2` | `41` | `41` | `potentially_verifier_limited` |
| `O05-3` | `61` | `61` | `potentially_verifier_limited` |
| **Total** | **`132`** | **`132`** | |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/O05/v1/reference.sbean
python3 -m checkers.replay --input challenges/O05/v1/reference.sbean
```
