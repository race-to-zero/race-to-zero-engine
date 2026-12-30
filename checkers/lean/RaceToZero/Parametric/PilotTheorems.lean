-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Parametric Algorithmic Discovery — Class C Universal Pilot Theorems

Standalone pure-core Lean 4.14.0 proof module backing the three pilot families
in `checkers/bean/parametric.py`:

1. **Matrix multiplication Strassen / recursive block template**
   - Exact recurrence: `strassenMuls (k + 1) b = 7 * strassenMuls k b`
   - Universal upper bound: `∀ k b, strassenMuls k b ≤ naiveMuls k b`
   - Strict universal savings: `∀ k b, 1 ≤ k → 1 ≤ b → strassenMuls k b < naiveMuls k b`

2. **Attention tiled streaming schedule template**
   - Exact ceiling-division block cover: `∀ n bkv, 0 < bkv → n ≤ kvTileCount n bkv * bkv`
   - Universal tiled streaming I/O bound:
     `∀ qTiles n d bq bkv, 0 < bkv → tiledIoCost qTiles n d bq bkv ≤ qTiles * (bq * d + (n + bkv) * d)`
   - Universal SRAM residency invariant for tiled streaming step
   - Avoidance of quadratic score-matrix materialization when `2 * d ≤ n`

3. **Arithmetic circuit Horner & Karatsuba templates**
   - **Horner's rule** exact evaluation equivalence for ALL `cs : List Int` and ALL `x : Int`:
     `hornerEval cs x = polyEvalDirect cs x`
   - **Horner** universal multiplication bound vs naive termwise power evaluation:
     `∀ n, hornerMuls n ≤ naivePowerMuls n`
   - **Karatsuba** universal 2-term bilinear identity over ALL `Int`:
     `∀ a0 a1 b0 b1 x, p0 + p1 * x + p2 * x * x = (a0 + a1 * x) * (b0 + b1 * x)`
   - **Karatsuba** recursive cost recurrence & strict universal savings:
     `∀ k, 1 ≤ k → 3^k < 4^k`

ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`.
Standard axioms `{propext, Classical.choice, Quot.sound}` only.
-/

namespace RaceToZero.Parametric.PilotTheorems

/-! ## Pilot 1: Matrix Multiplication Strassen / Recursive Block Template -/

/-- Exact scalar multiplication count of `k`-level recursive Strassen with `b × b` base case. -/
def strassenMuls (k b : Nat) : Nat := 7 ^ k * b ^ 3

/-- Exact scalar multiplication count of `k`-level recursive naive block matmul with `b × b` base case. -/
def naiveMuls (k b : Nat) : Nat := 8 ^ k * b ^ 3

theorem strassenMuls_zero (b : Nat) : strassenMuls 0 b = b ^ 3 := by
  simp [strassenMuls]

theorem strassenMuls_succ (k b : Nat) : strassenMuls (k + 1) b = 7 * strassenMuls k b := by
  simp [strassenMuls, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem naiveMuls_succ (k b : Nat) : naiveMuls (k + 1) b = 8 * naiveMuls k b := by
  simp [naiveMuls, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem pow_seven_le_pow_eight (k : Nat) : 7 ^ k ≤ 8 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih (by decide : 7 ≤ 8)

theorem pow_seven_lt_pow_eight {k : Nat} (hk : 1 ≤ k) : 7 ^ k < 8 ^ k := by
  cases k with
  | zero => omega
  | succ n =>
    simp only [Nat.pow_succ]
    have hle : 7 ^ n ≤ 8 ^ n := pow_seven_le_pow_eight n
    have hpos : 0 < 8 ^ n := Nat.pow_pos (by decide : 0 < 8)
    have h1 : 7 ^ n * 7 ≤ 8 ^ n * 7 := Nat.mul_le_mul_right 7 hle
    have h2 : 8 ^ n * 7 < 8 ^ n * 8 := Nat.mul_lt_mul_of_pos_left (by decide : 7 < 8) hpos
    exact Nat.lt_of_le_of_lt h1 h2

/-- Universal Class C upper bound: Strassen recursion never exceeds naive block matmul. -/
theorem strassenMuls_le_naiveMuls (k b : Nat) : strassenMuls k b ≤ naiveMuls k b := by
  exact Nat.mul_le_mul_right (b ^ 3) (pow_seven_le_pow_eight k)

/-- Strict universal savings for any non-trivial recursion depth `k ≥ 1` and base size `b ≥ 1`. -/
theorem strassenMuls_lt_naiveMuls {k b : Nat} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    strassenMuls k b < naiveMuls k b := by
  have hlt : 7 ^ k < 8 ^ k := pow_seven_lt_pow_eight hk
  have hbpos : 0 < b ^ 3 := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 1) hb)
  exact Nat.mul_lt_mul_of_pos_right hlt hbpos

/-! ## Pilot 2: Attention Tiled Streaming Schedule Template -/

/-- Number of KV tiles needed to cover sequence length `n` with tile size `bkv`. -/
def kvTileCount (n bkv : Nat) : Nat := (n + bkv - 1) / bkv

/-- Exact tiled streaming HBM read elements (Q tile + K/V tiles per Q-tile iteration). -/
def tiledIoCost (qTiles n d bq bkv : Nat) : Nat :=
  qTiles * (bq * d + kvTileCount n bkv * (bkv * d))

/-- One-step SRAM residency requirement for loading 1 Q tile and 1 K/V tile pair. -/
def stepSramBytes (bq bkv d elemBytes : Nat) : Nat :=
  (bq * d + bkv * d) * elemBytes

/-- Every ceiling-divided KV tiling covers the entire sequence `n` with zero dropped tokens. -/
theorem kv_blocks_cover (n bkv : Nat) (hb : 0 < bkv) :
    n ≤ kvTileCount n bkv * bkv := by
  unfold kvTileCount
  have hdiv : (n + bkv - 1) / bkv * bkv + (n + bkv - 1) % bkv = n + bkv - 1 := by
    have := Nat.div_add_mod (n + bkv - 1) bkv
    rw [Nat.mul_comm] at this
    exact this
  have hmod : (n + bkv - 1) % bkv < bkv := Nat.mod_lt _ hb
  omega

/-- KV tile expansion adds strictly less than one full tile of padding overhead. -/
theorem kv_blocks_upper (n bkv : Nat) (hb : 0 < bkv) :
    kvTileCount n bkv * bkv ≤ n + bkv := by
  unfold kvTileCount
  have hdiv : (n + bkv - 1) / bkv * bkv + (n + bkv - 1) % bkv = n + bkv - 1 := by
    have := Nat.div_add_mod (n + bkv - 1) bkv
    rw [Nat.mul_comm] at this
    exact this
  omega

/-- Universal Class C I/O upper bound for tiled streaming attention. -/
theorem tiled_io_upper_bound (qTiles n d bq bkv : Nat) (hb : 0 < bkv) :
    tiledIoCost qTiles n d bq bkv ≤ qTiles * (bq * d + (n + bkv) * d) := by
  unfold tiledIoCost
  have hkv : kvTileCount n bkv * bkv ≤ n + bkv := kv_blocks_upper n bkv hb
  have hmul : kvTileCount n bkv * (bkv * d) ≤ (n + bkv) * d := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right d hkv
  exact Nat.mul_le_mul_left qTiles (Nat.add_le_add_left hmul (bq * d))

/-- Universal SRAM residency invariant: if 1 Q tile + 1 KV tile fits initially, every step fits. -/
theorem sram_budget_invariant (bq bkv d elemBytes sramCap : Nat)
    (hCap : (bq + bkv) * d * elemBytes ≤ sramCap) :
    stepSramBytes bq bkv d elemBytes ≤ sramCap := by
  unfold stepSramBytes
  rw [← Nat.add_mul]
  exact hCap

/-- Tiled linear-in-`n` attention memory (`2 * n * d`) avoids quadratic score materialization (`n * n`). -/
theorem streaming_avoids_quadratic (n d : Nat) (h : 2 * d ≤ n) :
    2 * n * d ≤ n * n := by
  have h1 : 2 * n * d = n * (2 * d) := by
    rw [Nat.mul_comm 2 n, Nat.mul_assoc]
  rw [h1]
  exact Nat.mul_le_mul_left n h

/-! ## Pilot 3: Arithmetic Circuit Horner & Karatsuba Universal Identities -/

/-- Integer power `x^k`. -/
def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * intPow x k

/-- Direct power-sum polynomial evaluation: `Σ_{i} c_i * x^{offset + i}`. -/
def polyEvalDirectAux (cs : List Int) (x : Int) (offset : Nat) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c * intPow x offset + polyEvalDirectAux rest x (offset + 1)

/-- Direct evaluation of polynomial with lowest-degree coefficient first. -/
def polyEvalDirect (cs : List Int) (x : Int) : Int :=
  polyEvalDirectAux cs x 0

/-- Horner's nested evaluation scheme over lowest-degree-first coefficients. -/
def hornerEval (cs : List Int) (x : Int) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c + x * hornerEval rest x

private theorem polyEvalDirectAux_factor (cs : List Int) (x : Int) (offset : Nat) :
    polyEvalDirectAux cs x (offset + 1) = x * polyEvalDirectAux cs x offset := by
  induction cs generalizing offset with
  | nil =>
    simp [polyEvalDirectAux]
  | cons c rest ih =>
    simp only [polyEvalDirectAux, intPow]
    rw [ih (offset + 1)]
    rw [Int.mul_add]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm c x, Int.mul_assoc]

/-- Universal Class C theorem: Horner's rule equals direct polynomial evaluation for ALL `cs, x`. -/
theorem hornerEval_eq_polyEvalDirect (cs : List Int) (x : Int) :
    hornerEval cs x = polyEvalDirect cs x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold hornerEval polyEvalDirect polyEvalDirectAux
    rw [intPow, Int.mul_one]
    rw [polyEvalDirectAux_factor rest x 0]
    change c + x * hornerEval rest x = c + x * polyEvalDirect rest x
    rw [ih]

/-- Multiplication count of Horner evaluation for `n` coefficients (`n - 1`, or `0` for `n = 0`). -/
def hornerMuls : Nat → Nat
  | 0 => 0
  | n + 1 => n

/-- Multiplication count of naive separate power evaluation `Σ_{i=0}^{n-1} (1 + i)` for `i ≥ 1`. -/
def naivePowerMuls : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 1 => naivePowerMuls n + (n + 1)

/-- Horner never performs more multiplications than naive termwise power evaluation. -/
theorem hornerMuls_le_naivePowerMuls (n : Nat) : hornerMuls n ≤ naivePowerMuls n := by
  induction n with
  | zero => simp [hornerMuls, naivePowerMuls]
  | succ k ih =>
    cases k with
    | zero => simp [hornerMuls, naivePowerMuls]
    | succ m =>
      simp only [hornerMuls, naivePowerMuls] at *
      omega

/-- Horner strictly beats naive termwise power evaluation for every degree `≥ 2` (`n ≥ 3`). -/
theorem hornerMuls_lt_naivePowerMuls {n : Nat} (hn : 3 ≤ n) :
    hornerMuls n < naivePowerMuls n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ j =>
        simp only [hornerMuls, naivePowerMuls]
        have hle := hornerMuls_le_naivePowerMuls (j + 2)
        simp only [hornerMuls] at hle
        omega

/-- Universal Class C theorem: 2-term Karatsuba uses 3 bilinear products and is exact over ALL `Int`. -/
theorem karatsuba_two_term_identity (a0 a1 b0 b1 x : Int) :
    let p0 := a0 * b0
    let p2 := a1 * b1
    let p1 := (a0 + a1) * (b0 + b1) - p0 - p2
    p0 + p1 * x + p2 * x * x = (a0 + a1 * x) * (b0 + b1 * x) := by
  dsimp only
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  rw [Int.sub_mul, Int.sub_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : a1 * x * b0 = a1 * b0 * x := by
    rw [Int.mul_assoc, Int.mul_comm x b0, ← Int.mul_assoc]
  have h2 : a0 * (b1 * x) = a0 * b1 * x := by
    rw [← Int.mul_assoc]
  have h3 : a1 * x * (b1 * x) = a1 * b1 * x * x := by
    rw [Int.mul_assoc, ← Int.mul_assoc x b1 x, Int.mul_comm x b1, Int.mul_assoc b1 x x,
        ← Int.mul_assoc a1 b1 (x * x), ← Int.mul_assoc]
  rw [h1, h2, h3]
  omega

/-- Karatsuba recursive multiplication count at depth `k`: `3^k`. -/
def karatsubaMuls (k : Nat) : Nat := 3 ^ k

/-- Schoolbook recursive multiplication count at depth `k`: `4^k`. -/
def schoolbookMuls (k : Nat) : Nat := 4 ^ k

theorem karatsubaMuls_le_schoolbookMuls (k : Nat) : karatsubaMuls k ≤ schoolbookMuls k := by
  unfold karatsubaMuls schoolbookMuls
  induction k with
  | zero => simp
  | succ n ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih (by decide : 3 ≤ 4)

theorem karatsubaMuls_lt_schoolbookMuls {k : Nat} (hk : 1 ≤ k) :
    karatsubaMuls k < schoolbookMuls k := by
  unfold karatsubaMuls schoolbookMuls
  cases k with
  | zero => omega
  | succ n =>
    simp only [Nat.pow_succ]
    have hle : 3 ^ n ≤ 4 ^ n := karatsubaMuls_le_schoolbookMuls n
    have hpos : 0 < 4 ^ n := Nat.pow_pos (by decide : 0 < 4)
    have h1 : 3 ^ n * 3 ≤ 4 ^ n * 3 := Nat.mul_le_mul_right 3 hle
    have h2 : 4 ^ n * 3 < 4 ^ n * 4 := Nat.mul_lt_mul_of_pos_left (by decide : 3 < 4) hpos
    exact Nat.lt_of_le_of_lt h1 h2

end RaceToZero.Parametric.PilotTheorems
