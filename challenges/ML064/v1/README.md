# ML064 (v1) — Shampoo matrix preconditioning

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Unrestricted rational-coefficient polynomial DAGs approximating x^(-1/2) on positive spectral intervals [0.60,1], [0.55,1], and [0.50,1] for Shampoo-style matrix preconditioning. Scalar mul count only; does not prove matrix eigenspace drift or GPU latency.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact rational interval-enclosure polynomial DAG verification only; scalar multiplications are proxy units, not IEEE-754 rounding proofs or GPU kernel speedups.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Scalar DAG multiplications (mul nodes)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML064-1` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=60, domain_hi=100, eps_num=12, eps_den=100` | `4` | `3` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML064-2` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=55, domain_hi=100, eps_num=18, eps_den=100` | `4` | `3` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML064-3` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=50, domain_hi=100, eps_num=22, eps_den=100` | `4` | `3` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`12`** | **`9`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML064/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML064/v1/reference.sbean
```
