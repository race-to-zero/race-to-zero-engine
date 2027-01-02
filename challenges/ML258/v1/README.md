# ML258 (v1): Non-power-of-2 (n=24,30,36) Pareto Mamba-2/DeltaNet parallel prefix circuits

- **Checker family:** `NonCommPrefixCircuit` (`RaceToZero.Families.NonCommPrefixCircuit`)
- **Soundness theorem:** `RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound`
- **Contract classification:** `complete_problem`
- **Work unit:** Exact weighted gate + cross-rank communication cost
- **Baseline total:** 455 | **Reference total:** 406

## Executable Scope
Non-power-of-2 (n=24/30/36) non-commutative associative parallel prefix circuits (1-rank full prefix + 6-rank distributed zigzag Mamba-2/DeltaNet scan) with exact abutment, depth, fanout, and live-buffer verification.

## Provenance
Clean-room non-power-of-2 (n=24, 30, 36) non-commutative parallel prefix circuit benchmark scaling beyond ML198-ML200. (Clean-room Apache-2.0 specification; no proprietary code copied.)

## Cases
| Case | Tier | Baseline | Reference |
|---|---|---:|---:|
| `ML258-1` | `Tier 4` | 52 | 41 |
| `ML258-2` | `Tier 4` | 315 | 301 |
| `ML258-3` | `Tier 5` | 88 | 64 |
