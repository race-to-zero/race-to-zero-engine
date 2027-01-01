# ML064 (v1) — Shampoo matrix preconditioning

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Unrestricted rational-coefficient polynomial DAGs approximating x^(-1/2) on positive spectral intervals [0.60,1], [0.55,1], and [0.50,1] for Shampoo-style matrix preconditioning. Scalar mul count only; does not prove matrix eigenspace drift or GPU latency.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 0). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact rational interval-enclosure polynomial DAG verification only; scalar multiplications are proxy units, not IEEE-754 rounding proofs or GPU kernel speedups.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Scalar DAG multiplications (mul nodes)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML064-1` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=60, domain_hi=100, eps_num=12, eps_den=100` | `4` | `3` | `0` | `PROVEN_OPTIMAL` | `no` |
| `ML064-2` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=55, domain_hi=100, eps_num=18, eps_den=100` | `4` | `3` | `0` | `PROVEN_OPTIMAL` | `no` |
| `ML064-3` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=50, domain_hi=100, eps_num=22, eps_den=100` | `4` | `3` | `0` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`12`** | **`9`** | **`0`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML064-1` (`>= 0`): `RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb`
- `ML064-2` (`>= 0`): `RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb`
- `ML064-3` (`>= 0`): `RaceToZero.Families.PolyDAGAffineLowerBound.polyDAG_zero_cost_lb`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML064/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML064/v1/reference.sbean
```
