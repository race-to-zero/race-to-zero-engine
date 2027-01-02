# ML199 (v1): Distributed zigzag context-parallel non-commutative prefix scans (BFPS / RWKV-7 / KDA)

- **Checker family:** `NonCommPrefixCircuit` (`RaceToZero.Families.NonCommPrefixCircuit`)
- **Soundness theorem:** `RaceToZero.Families.NonCommPrefixCircuit.checkNonCommPrefix_sound`
- **Contract classification:** `scheduling_abstraction`
- **Work unit:** Exact weighted gate + cross-rank transfer cost
- **Baseline total:** 567 | **Reference total:** 333
- **Provenance:** Clean-room Apache-2.0 (BFPS Zigzag CP & RWKV-7 / KDA)

## Executable Scope
Exact distributed zigzag CP non-commutative prefix scan circuits across P=4, 6, 8 ranks (8, 12, 16 zigzag chunks) with per-target rank delivery constraints.

## Cases
| Case | Baseline | Reference |
|---|---:|---:|
| `ML199-1` | 109 | 60 |
| `ML199-2` | 189 | 111 |
| `ML199-3` | 269 | 162 |
