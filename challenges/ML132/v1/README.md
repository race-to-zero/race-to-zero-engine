# ML132 v1 - Contention-coupled ring all-to-all compute overlap (REGRESSION BENCHMARK)

All three cases (`ML132-1`, `ML132-2`, `ML132-3`) have **valid, Lean 4.14.0-verified baselines** strictly within `max_makespan` (`72`, `81`, `81`) and **Lean 4.14.0-verified references** (`19`, `22`, `22`, including the independent makespan-`19` improvement on `ML132-1`).

**Any-routing optimality finding:** all three candidate optima (`19`, `22`, `22`) are tightly constrained even under arbitrary multi-hop ring relaying (`ms = 18/21/21` eliminated). Retain as a regression benchmark rather than activating as an open search race.
