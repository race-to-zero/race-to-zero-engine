# C05 (v1) — Max pooling with backward

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete Boolean priority-winner (first-argmax one-hot gradient routing mask + pooled OR) circuits over all 2^N inputs (N = 4, 5, 6; outputs = N+1; cost = nonlinear AND/OR gates). Does not verify floating-point max-pooling backward kernels.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 12). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.BitwiseCircuit.checkBitDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete Boolean circuit subproblem verified in pure core Lean 4.14.0; does not verify floating-point forward/backward training kernels.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Nonlinear Boolean gates (AND/OR)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `C05-1` | `num_inputs=4, max_ops=64, cost_mode=nonlinear, num_outputs=5` | `9` | `7` | `3` | `PROVEN_OPTIMAL` | `no` |
| `C05-2` | `num_inputs=5, max_ops=64, cost_mode=nonlinear, num_outputs=6` | `14` | `9` | `4` | `PROVEN_OPTIMAL` | `no` |
| `C05-3` | `num_inputs=6, max_ops=64, cost_mode=nonlinear, num_outputs=7` | `20` | `11` | `5` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`43`** | **`27`** | **`12`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `C05-1` (`>= 3`): `RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one`
- `C05-2` (`>= 4`): `RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one`
- `C05-3` (`>= 5`): `RaceToZero.Families.BitwiseDegreeLowerBound.bitwiseCircuit_nonlinear_ge_maxAnfDegree_sub_one`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/C05/v1/reference.sbean
python3 -m checkers.replay --input challenges/C05/v1/reference.sbean
```
