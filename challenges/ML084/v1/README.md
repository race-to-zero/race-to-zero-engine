# ML084 (v1) — Joint MoE communication and compute scheduling

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `optimal` / `PROVEN_OPTIMAL`
- **Executable scope:** Joint MoE dispatch send and expert-GEMM/combine overlapped makespan scheduling over 3, 4, and 5 bidirectional-ring ranks with port_limit=1 and compute_slots=1.
- **Headroom note:** All 3 cases formally proved optimal in pure core Lean 4.14.0 (upper = lower = 27). Shipped reference earns 0 pts; archived and excluded from bot search.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.
- **Lower-bound replay:** `cd checkers/lean && lake build RaceToZero.LowerBoundCerts && python3 check_axioms.py` (shipped reference earns `0` pts; archived and excluded from bot search)

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML084-1` | `num_ranks=3, num_chunks=6, port_limit=1, num_edges=6` | `30` | `7` | `7` | `PROVEN_OPTIMAL` | `no` |
| `ML084-2` | `num_ranks=4, num_chunks=8, port_limit=1, num_edges=8` | `48` | `9` | `9` | `PROVEN_OPTIMAL` | `no` |
| `ML084-3` | `num_ranks=5, num_chunks=10, port_limit=1, num_edges=10` | `75` | `11` | `11` | `PROVEN_OPTIMAL` | `no` |
| **Total** | | **`153`** | **`27`** | **`27`** | **`PROVEN_OPTIMAL`** | **`no`** |

## Formally Verified Lower-Bound Theorems

- `ML084-1` (`>= 7`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml084_1`
- `ML084-2` (`>= 9`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml084_2`
- `ML084-3` (`>= 11`): `RaceToZero.Families.JointCommComputeOptimalCerts.opt_ml084_3`

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML084/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML084/v1/reference.sbean
```
