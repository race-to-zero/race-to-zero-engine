# Q05 (v1) — Stochastic rounding

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Exact Boolean fixed-point stochastic-rounding bit-circuits (N = 4, 5, 6 inputs combining value and PRNG threshold bits; M = 2, 3, 4 rounded outputs; cost = nonlinear AND/OR gates).
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 7). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Nonlinear Boolean gates (AND/OR)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `Q05-1` | `num_inputs=4, max_ops=64, cost_mode=nonlinear, num_outputs=3` | `15` | `6` | `2` | `PROVEN_OPTIMAL` | `no` |
| `Q05-2` | `num_inputs=5, max_ops=64, cost_mode=nonlinear, num_outputs=3` | `22` | `10` | `2` | `PROVEN_OPTIMAL` | `no` |
| `Q05-3` | `num_inputs=6, max_ops=64, cost_mode=nonlinear, num_outputs=4` | `26` | `11` | `3` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`63`** | **`27`** | **`7`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `Q05-1` (`>= 2`): `RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one`
- `Q05-2` (`>= 2`): `RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one`
- `Q05-3` (`>= 3`): `RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/Q05/v1/reference.sbean
python3 -m checkers.replay --input challenges/Q05/v1/reference.sbean
```
