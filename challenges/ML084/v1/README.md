# ML084 (v1) — Joint MoE communication and compute scheduling

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Joint MoE dispatch send and expert-GEMM/combine overlapped makespan scheduling over 3, 4, and 5 bidirectional-ring ranks with port_limit=1 and compute_slots=1.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML084-1` | `num_ranks=3, num_chunks=6, port_limit=1, num_edges=6` | `30` | `7` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML084-2` | `num_ranks=4, num_chunks=8, port_limit=1, num_edges=8` | `48` | `9` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML084-3` | `num_ranks=5, num_chunks=10, port_limit=1, num_edges=10` | `75` | `11` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`153`** | **`27`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML084/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML084/v1/reference.sbean
```
