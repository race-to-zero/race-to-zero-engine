# ML032 (v2) — Distributed context-parallel attention (v2)

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Discrete-event overlapped ring-attention communication and causal block-attention compute makespan across 4, 5, and 6 bidirectional-ring ranks (multi-hop KV forwarding + compute overlap).
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 48). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML032-v2-1` | `num_ranks=4, num_chunks=4, port_limit=1, num_edges=8` | `76` | `13` | `13` | `PROVEN_OPTIMAL` | `no` |
| `ML032-v2-2` | `num_ranks=5, num_chunks=5, port_limit=1, num_edges=10` | `120` | `16` | `16` | `PROVEN_OPTIMAL` | `no` |
| `ML032-v2-3` | `num_ranks=6, num_chunks=6, port_limit=1, num_edges=12` | `162` | `19` | `19` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`358`** | **`48`** | **`48`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML032-v2-1` (`>= 13`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml032_v2_1`
- `ML032-v2-2` (`>= 16`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml032_v2_2`
- `ML032-v2-3` (`>= 19`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml032_v2_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML032/v2/reference.sbean
python3 -m checkers.replay --input challenges/ML032/v2/reference.sbean
```
