# ML131 (v1) -- Multimodal vision-audio-text encoder/decoder fusion SRAM scheduling

> **Discover however you want. Submit in Safe Bean. Everyone can verify.**

- **Contract classification:** `scheduling_abstraction`
- **Status:** `review` / `draft` (staged for maintainer review; NOT yet in `open_races.json`)
- **Requires backward:** `false`
- **Executable scope:** Discrete weighted-SRAM prefill/inference scheduling abstraction for multimodal vision-audio-text encoder/decoder fusion DAGs (24, 30, and 36 nodes; SRAM byte caps 14, 15, and 16). Enforces sharp heterogeneous tile widths (vision patch tiles size=4/remat=5, audio frame tiles size=3/remat=4, cross-modal alignment bridges size=2/remat=3, text token tiles size=1/remat=2) inside ONE shared SRAM byte pool. Honesty upgrade: ml_frontier_gen3_portfolio.json originally tagged ML131 as unit-slot MemorySchedule, which cannot represent heterogeneous tensor widths; FusionRematDAG.lean enforces exact per-node byte widths and weighted HBM traffic. Requires storing the final fused decoder output plus vision/audio summary tokens. requires_backward=false -- does not cover backward training gradients, dynamic sequence lengths, or GPU kernel latency.
- **Verifier theorem:** `RaceToZero.Families.FusionRematDAG.checkFusionRematDAG_sound` (pure core Lean 4.14.0, standard axioms only)
- **Equivalence audit:** Keyword and topology audit against all 242 open races (all 23 FusionRematDAG + 42 MemorySchedule + 12 CoupledHierarchySchedule): zero prior multimodal vision-audio-text fusion races exist. Upgraded honestly from unit-slot MemorySchedule to FusionRematDAG to preserve exact heterogeneous tile widths (4:3:2:1) across modalities.
- **Scope disclaimer:** Discrete symbolic weighted-SRAM capacity, cross-modal dependency order, and byte-weighted IO/recompute cost model for fixed-length multimodal prefill only; does not cover backward gradients, dynamic lengths, or wall-clock latency.

## Frozen Executable Cases

| Case | Executable Shape | Baseline (`Weighted HBM IO + rematerialization cost`) | Shipped Reference (`0` pts) | Lower Bound | Headroom Status |
|---|---|---:|---:|---:|---|
| `ML131-1` | `num_nodes=24, capacity=14, allow_recompute=true` | `252` | `155` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML131-2` | `num_nodes=30, capacity=15, allow_recompute=true` | `350` | `196` | `Unproved` | `HEADROOM_UNKNOWN` |
| `ML131-3` | `num_nodes=36, capacity=16, allow_recompute=true` | `434` | `220` | `Unproved` | `HEADROOM_UNKNOWN` |
| **Total** | | **`1036`** | **`571`** | **`Unproved`** | **`HEADROOM_UNKNOWN`** |

## Local Check & Replay

```bash
python3 -m checkers.bean.sbean check challenges/ML131/v1/reference.sbean
python3 -m checkers.replay --input challenges/ML131/v1/reference.sbean
```
