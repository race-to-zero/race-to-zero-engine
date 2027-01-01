# ML013 (v1) — Low-rank matrix factorization under certified error bounds

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Unrestricted rational-coefficient polynomial DAGs approximating odd ridge-shrinkage spectral filters x/(x^2+lam) on [0,1] for lam in {1, 1/2, 7/20} under certified interval error bounds. Scalar mul count only; does not prove SVD truncation or GPU latency.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 2). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact rational interval-enclosure polynomial DAG verification only; scalar multiplications are proxy units, not IEEE-754 rounding proofs or GPU kernel speedups.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Scalar DAG multiplications (mul nodes)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML013-1` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=0, domain_hi=100, eps_num=8, eps_den=100` | `4` | `3` | `0` | `PROVEN_OPTIMAL` | `no` |
| `ML013-2` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=0, domain_hi=100, eps_num=8, eps_den=100` | `6` | `4` | `1` | `PROVEN_OPTIMAL` | `no` |
| `ML013-3` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=0, domain_hi=100, eps_num=12, eps_den=100` | `6` | `4` | `1` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`16`** | **`11`** | **`2`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML013-1` (`>= 0`): `RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb`
- `ML013-2` (`>= 1`): `RaceToZero.Families.PolyDAGAffineLowerBound.opt_ml013_2`
- `ML013-3` (`>= 1`): `RaceToZero.Families.PolyDAGAffineLowerBound.opt_ml013_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML013/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML013/v1/reference.sbean
```
