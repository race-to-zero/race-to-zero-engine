# ML063 (v1) — Adaptive polynomial/rational matrix orthogonalization

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Unrestricted acyclic rational-coefficient polynomial DAGs approximating sign(x)=1 on [0.55,1], [0.45,1], and [0.42,1] with certified Taylor/Lipschitz interval enclosures. Removes the sequential degree<=9 cap of ML061/ML062 v1 (allowing Paterson-Stockmeyer, composed, and factored DAGs). Does not prove IEEE-754 rounding or GPU latency.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.PolyDAGApprox.checkPolyDAGApprox_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Exact rational interval-enclosure polynomial DAG verification only; scalar multiplications are proxy units, not IEEE-754 rounding proofs or GPU kernel speedups.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Scalar DAG multiplications (mul nodes)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML063-1` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=55, domain_hi=100, eps_num=15, eps_den=100` | `8` | `4` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML063-2` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=45, domain_hi=100, eps_num=15, eps_den=100` | `6` | `4` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML063-3` | `max_muls=32, max_denom=100000000000, domain_scale=100, domain_lo=42, domain_hi=100, eps_num=18, eps_den=100` | `6` | `4` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`20`** | **`12`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML063/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML063/v1/reference.sbean
```
