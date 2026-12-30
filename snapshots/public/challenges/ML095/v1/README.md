# ML095 (v1) — Exact top-k and nucleus sampling primitives

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `mathematical_subproblem`
- **Lifecycle / Headroom status:** `open` / `HEADROOM_UNKNOWN`
- **Executable scope:** Unrestricted oblivious top-3 selection comparator networks over widths 10, 12, and 14 verified by exact Hamming-weight <= 3 zero-one reduction (checkTopKHammingLeK_sound). No TopKCert topology restriction; distinct widths from O02 (16/32/64).
- **Headroom note:** Open for algorithmic discovery; neither a tight Lean lower bound nor a strictly better valid candidate has been established yet.
- **Verifier theorem:** `RaceToZero.Families.ComparatorNetwork.checkTopKHammingLeK_sound` (pure core Lean 4.14.0, standard axioms only)
- **Scope disclaimer:** Oblivious compare-exchange count only; excludes data-dependent branching selection and GPU latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Compare-exchanges`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status | Bot Eligible |
|---|---|---:|---:|---:|---|---|
| `ML095-1` | `width=10, top_k=3, max_comparators=128` | `24` | `21` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML095-2` | `width=12, top_k=3, max_comparators=128` | `30` | `26` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| `ML095-3` | `width=14, top_k=3, max_comparators=128` | `36` | `32` | `Unproved` | `HEADROOM_UNKNOWN` | `yes` |
| **Total** | | **`90`** | **`79`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** | **`yes`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML095/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML095/v1/reference.sbean
```
