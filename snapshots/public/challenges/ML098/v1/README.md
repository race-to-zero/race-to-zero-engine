# ML098 (v1) — Joint model partitioning under constrained device memory

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Pipeline-parallel microbatch execution across 3 and 4 partitioned model stages with overlapped inter-stage activation transfers and single-slot stage compute limits.
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.JointCommComputeSchedule.checkCommCompSchedule_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Discrete-event overlapped send/exec makespan metric on a synthetic link topology; does not prove collective numerical bitwise equality or real cluster wall-clock speedup.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Discrete-event schedule makespan (slots)`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML098-1` | `num_ranks=3, num_chunks=8, port_limit=1, num_edges=2` | `28` | `18` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML098-2` | `num_ranks=3, num_chunks=12, port_limit=1, num_edges=2` | `51` | `27` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML098-3` | `num_ranks=4, num_chunks=15, port_limit=1, num_edges=3` | `72` | `34` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`151`** | **`79`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML098/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML098/v1/reference.sbean
```
