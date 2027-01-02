-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Dual-Objective Buddy Ring-Attention Context-Parallel Balance (`BuddyRingAttentionBalance`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for aligned
power-of-two buddy GPU group partitioning `(s_i, g_i)` jointly balancing linear
tokenwise load `T_r` AND quadratic causal attention load `W_r` across `N = 2^k`
GPUs (LiquidCP).

All arithmetic is 100% exact cross-multiplied `Nat` arithmetic (ZERO floating point):
- Each sequence `i` has length `L_i > 0` and causal work `a_i = L_i * (L_i + 1) / 2`.
- Group size `g_i` is a power of 2 in `1 .. N` (so `g_i ∣ N` exactly), buddy-aligned
  (`s_i % g_i = 0`, `s_i + g_i ≤ N`), and chunk-aligned (`(chunkAlign * g_i) ∣ L_i`
  whenever `g_i > 1`).
- Scaled per-rank loads `N * T_r = ∑_{i : r ∈ [s_i, s_i + g_i)} L_i * (N / g_i)` and
  `N * W_r = ∑_{i : r ∈ [s_i, s_i + g_i)} a_i * (N / g_i)` are exact integers with
  means `sum_L = ∑_i L_i` and `sum_A = ∑_i a_i`.
- Exact cross-multiplied dual balance tolerances on every rank `r < N`:
  - `|N * T_r - sum_L| * tolDen ≤ sum_L * tolTNum`
  - `|N * W_r - sum_A| * tolDen ≤ sum_A * tolWNum`
- Exact integer scaled communication proxy:
  `∑_i (L_i * (g_i - 1) * N) / g_i = ∑_i L_i * (g_i - 1) * (N / g_i)`.
-/

namespace RaceToZero.Families.BuddyRingAttentionBalance

/-- Specification of a dual-objective buddy ring-attention context-parallel balance instance. -/
structure BuddyRingSpec where
  numGpus : Nat
  seqLengths : List Nat
  chunkAlign : Nat
  tolTNum : Nat
  tolWNum : Nat
  tolDen : Nat
  maxCost : Nat
  deriving Repr, BEq, DecidableEq

/-- Boolean universal check over `0 .. n - 1`. -/
def allNat : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allNat k p && p k

theorem allNat_sound (n : Nat) (p : Nat → Bool) (h : allNat n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro i hi
    by_cases hlt : i < k
    · exact ih h.1 i hlt
    · have heq : i = k := by omega
      subst heq; exact h.2

/-- Exact fuel-bounded power-of-two predicate on `Nat`. -/
def isPow2Aux : Nat → Nat → Bool
  | 0, _ => false
  | _, 0 => false
  | _, 1 => true
  | fuel + 1, n => if n % 2 == 0 then isPow2Aux fuel (n / 2) else false

/-- `isPow2 n = true` iff `n = 2^k` for some `k : Nat`. -/
def isPow2 (n : Nat) : Bool :=
  isPow2Aux n n

private theorem isPow2Aux_exists_pow (fuel n : Nat) (h : isPow2Aux fuel n = true) :
    ∃ k, n = 2 ^ k := by
  induction fuel generalizing n with
  | zero => simp [isPow2Aux] at h
  | succ f ih =>
    match n with
    | 0 => simp [isPow2Aux] at h
    | 1 => exact ⟨0, rfl⟩
    | m + 2 =>
      simp only [isPow2Aux] at h
      split at h
      · rename_i heven
        have hmod : (m + 2) % 2 = 0 := beq_iff_eq.mp heven
        rcases ih ((m + 2) / 2) h with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        rw [Nat.pow_succ]
        omega
      · contradiction

/-- Soundness of `isPow2`: any `n` with `isPow2 n = true` equals `2^k` for some `k`. -/
theorem isPow2_exists_pow (n : Nat) (h : isPow2 n = true) : ∃ k, n = 2 ^ k :=
  isPow2Aux_exists_pow n n h

private theorem pow2_lt_of_lt (a b : Nat) (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b' ih =>
    rw [Nat.pow_succ]
    by_cases heq : a = b'
    · subst heq
      have hpos : 0 < 2 ^ a := Nat.pow_pos (by omega)
      omega
    · have hlt : a < b' := by omega
      have h1 := ih hlt
      omega

/-- Any power of two `g ≤ N` divides a power of two `N`. -/
theorem pow2_dvd_of_le (g N : Nat) (hg : isPow2 g = true) (hN : isPow2 N = true) (hle : g ≤ N) :
    g ∣ N := by
  rcases isPow2_exists_pow g hg with ⟨k1, rfl⟩
  rcases isPow2_exists_pow N hN with ⟨k2, rfl⟩
  have hk : k1 ≤ k2 := by
    by_cases hle' : k1 ≤ k2
    · exact hle'
    · have hgt : k2 < k1 := by omega
      have hpow : 2 ^ k2 < 2 ^ k1 := pow2_lt_of_lt k2 k1 hgt
      omega
  refine ⟨2 ^ (k2 - k1), ?_⟩
  rw [← Nat.pow_add]
  have hadd : k1 + (k2 - k1) = k2 := by omega
  rw [hadd]

/-- Exact divisibility rewrite: when `g ∣ N` and `0 < g`, `(L * (g - 1) * N) / g = L * (g - 1) * (N / g)`. -/
theorem scaledCommTerm_exact (L g N : Nat) (hg : 0 < g) (hdvd : g ∣ N) :
    (L * (g - 1) * N) / g = L * (g - 1) * (N / g) := by
  rcases hdvd with ⟨q, rfl⟩
  have h1 : L * (g - 1) * (g * q) = (L * (g - 1) * q) * g := by
    rw [Nat.mul_comm g q, ← Nat.mul_assoc]
  rw [h1, Nat.mul_div_cancel _ hg, Nat.mul_div_cancel_left q hg]

/-- Exact causal quadratic attention work for sequence length `L`: `L * (L + 1) / 2`. -/
def causalWork (L : Nat) : Nat :=
  L * (L + 1) / 2

/-- Absolute difference `|a - b|` in `Nat`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Sum of linear sequence lengths `∑_i L_i`. -/
def sumLengths : List Nat → Nat
  | [] => 0
  | l :: rest => l + sumLengths rest

/-- Sum of causal quadratic attention works `∑_i a_i`. -/
def sumCausalWork : List Nat → Nat
  | [] => 0
  | l :: rest => causalWork l + sumCausalWork rest

/-- Scaled exact linear token load `N * T_r = ∑_{i : r ∈ [s_i, s_i + g_i)} L_i * (N / g_i)` on rank `r`. -/
def scaledTokenLoad (N : Nat) (seqs : List Nat) (groups : List (Nat × Nat)) (r : Nat) : Nat :=
  (seqs.zip groups).foldl (fun acc item =>
    let L := item.1
    let s := item.2.1
    let g := item.2.2
    if s ≤ r && r < s + g && 0 < g then acc + L * (N / g) else acc) 0

/-- Scaled exact quadratic causal load `N * W_r = ∑_{i : r ∈ [s_i, s_i + g_i)} a_i * (N / g_i)` on rank `r`. -/
def scaledCausalLoad (N : Nat) (seqs : List Nat) (groups : List (Nat × Nat)) (r : Nat) : Nat :=
  (seqs.zip groups).foldl (fun acc item =>
    let a := causalWork item.1
    let s := item.2.1
    let g := item.2.2
    if s ≤ r && r < s + g && 0 < g then acc + a * (N / g) else acc) 0

/-- Exact integer scaled communication proxy `∑_i (L_i * (g_i - 1) * N) / g_i`. -/
def scaledCommProxy (N : Nat) (seqs : List Nat) (groups : List (Nat × Nat)) : Nat :=
  (seqs.zip groups).foldl (fun acc item =>
    let L := item.1
    let g := item.2.2
    if 0 < g then acc + L * (g - 1) * (N / g) else acc) 0

/-- Check validity of a single sequence's buddy group `(s_i, g_i)`. -/
def checkSingleGroup (N alpha L s g : Nat) : Bool :=
  isPow2 g &&
  decide (1 ≤ g) &&
  decide (g ≤ N) &&
  (s % g == 0) &&
  decide (s + g ≤ N) &&
  (if 1 < g then L % (alpha * g) == 0 else true)

private theorem mem_zip_of_getElem? {α β : Type} (xs : List α) (ys : List β)
    (j : Nat) (a : α) (b : β)
    (hx : xs[j]? = some a) (hy : ys[j]? = some b) :
    (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys j with
  | nil => simp at hx
  | cons x xr ih =>
    cases ys with
    | nil => simp at hy
    | cons y yr =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
        subst hx; subst hy
        simp [List.zip_cons_cons]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hx hy
        simp only [List.zip_cons_cons, List.mem_cons]
        exact Or.inr (ih yr k hx hy)

/-- Executable pure-core verifier for `BuddyRingAttentionBalance`. -/
def checkBuddyRingBalance
    (spec : BuddyRingSpec)
    (groups : List (Nat × Nat))
    (claimedCost : Nat) : Bool :=
  let N := spec.numGpus
  let sumL := sumLengths spec.seqLengths
  let sumA := sumCausalWork spec.seqLengths
  -- 1. Spec well-formedness
  isPow2 N &&
  decide (2 ≤ N) &&
  decide (0 < spec.chunkAlign) &&
  decide (0 < spec.tolDen) &&
  decide (0 < spec.seqLengths.length) &&
  spec.seqLengths.all (fun L => decide (0 < L)) &&
  (groups.length == spec.seqLengths.length) &&
  -- 2. Per-sequence power-of-two buddy & chunk alignment
  (spec.seqLengths.zip groups).all (fun item =>
    checkSingleGroup N spec.chunkAlign item.1 item.2.1 item.2.2) &&
  -- 3. Dual cross-multiplied exact linear & quadratic balance tolerances across all ranks
  allNat N (fun r =>
    let tLoad := scaledTokenLoad N spec.seqLengths groups r
    let wLoad := scaledCausalLoad N spec.seqLengths groups r
    decide (natAbsDiff tLoad sumL * spec.tolDen ≤ sumL * spec.tolTNum) &&
    decide (natAbsDiff wLoad sumA * spec.tolDen ≤ sumA * spec.tolWNum)) &&
  -- 4. Exact scaled communication proxy
  (scaledCommProxy N spec.seqLengths groups == claimedCost) &&
  decide (claimedCost ≤ spec.maxCost)

/--
**Master Soundness Theorem (`checkBuddyRingBalance_sound`):**
Whenever `checkBuddyRingBalance spec groups claimedCost = true`, ALL of the
following invariants hold universally:
1. Valid power-of-two cluster `N = 2^k ≥ 2`, positive `chunkAlign`, positive `tolDen`,
   positive sequence lengths, and `groups.length = seqLengths.length`.
2. For EVERY sequence `i < seqLengths.length` with length `L_i` and buddy group `(s_i, g_i)`:
   - `g_i` is a power of 2 in `1 .. N` and `g_i ∣ N`,
   - `s_i % g_i = 0` and `s_i + g_i ≤ N`,
   - whenever `g_i > 1`, `(chunkAlign * g_i) ∣ L_i`.
3. **Universal exact dual linear + quadratic balance** for EVERY rank `r < N`:
   - `natAbsDiff (scaledTokenLoad N seqLengths groups r) sumL * tolDen ≤ sumL * tolTNum`
   - `natAbsDiff (scaledCausalLoad N seqLengths groups r) sumA * tolDen ≤ sumA * tolWNum`
4. Exact scaled communication proxy `scaledCommProxy N seqLengths groups = claimedCost ≤ spec.maxCost`.
-/
theorem checkBuddyRingBalance_sound
    (spec : BuddyRingSpec)
    (groups : List (Nat × Nat))
    (claimedCost : Nat)
    (h : checkBuddyRingBalance spec groups claimedCost = true) :
    isPow2 spec.numGpus = true ∧
    2 ≤ spec.numGpus ∧
    0 < spec.chunkAlign ∧
    0 < spec.tolDen ∧
    0 < spec.seqLengths.length ∧
    groups.length = spec.seqLengths.length ∧
    (∀ i (hi : i < spec.seqLengths.length) (hg : i < groups.length),
      let L := spec.seqLengths[i]'hi
      let sg := groups[i]'hg
      isPow2 sg.2 = true ∧
      1 ≤ sg.2 ∧ sg.2 ≤ spec.numGpus ∧
      sg.2 ∣ spec.numGpus ∧
      sg.1 % sg.2 = 0 ∧
      sg.1 + sg.2 ≤ spec.numGpus ∧
      (1 < sg.2 → (spec.chunkAlign * sg.2) ∣ L)) ∧
    (∀ r, r < spec.numGpus →
      natAbsDiff (scaledTokenLoad spec.numGpus spec.seqLengths groups r) (sumLengths spec.seqLengths) * spec.tolDen
        ≤ sumLengths spec.seqLengths * spec.tolTNum ∧
      natAbsDiff (scaledCausalLoad spec.numGpus spec.seqLengths groups r) (sumCausalWork spec.seqLengths) * spec.tolDen
        ≤ sumCausalWork spec.seqLengths * spec.tolWNum) ∧
    scaledCommProxy spec.numGpus spec.seqLengths groups = claimedCost ∧
    claimedCost ≤ spec.maxCost := by
  unfold checkBuddyRingBalance at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPowN, hN2⟩, hAlpha⟩, hDen⟩, hSeqPos⟩, _⟩, hGLen⟩, hGrp⟩, hBal⟩, hCostEq⟩, hCostLe⟩
  refine ⟨hPowN, hN2, hAlpha, hDen, hSeqPos, hGLen, ?_, ?_, hCostEq, hCostLe⟩
  · -- Per-sequence buddy & alignment properties
    intro i hi hg
    dsimp only
    have hLget : spec.seqLengths[i]? = some (spec.seqLengths[i]'hi) := List.getElem?_eq_getElem hi
    have hGget : groups[i]? = some (groups[i]'hg) := List.getElem?_eq_getElem hg
    have hmem := mem_zip_of_getElem? spec.seqLengths groups i _ _ hLget hGget
    have h1 := hGrp _ hmem
    unfold checkSingleGroup at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ⟨⟨⟨⟨⟨hPowG, hG1⟩, hGN⟩, hMod⟩, hEnd⟩, hAlign⟩
    refine ⟨hPowG, hG1, hGN, pow2_dvd_of_le _ _ hPowG hPowN hGN, hMod, hEnd, ?_⟩
    intro hgt1
    simp only [hgt1, ↓reduceIte, beq_iff_eq] at hAlign
    exact Nat.dvd_of_mod_eq_zero hAlign
  · -- Dual linear + quadratic balance across all ranks r < N
    intro r hr
    have h1 := allNat_sound spec.numGpus _ hBal r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 4-GPU LiquidCP instance with 4 sequences `[1024, 1024, 512, 512]`, `alpha = 128`,
    25% linear and 25% quadratic tolerances (`25 / 100`). -/
private def exBuddySpec : BuddyRingSpec :=
  { numGpus := 4
    seqLengths := [1024, 1024, 512, 512]
    chunkAlign := 128
    tolTNum := 25
    tolWNum := 25
    tolDen := 100
    maxCost := 12000 }

/-- All-CP-4 baseline: every sequence split across all 4 GPUs `(0, 4)`:
    perfect balance (0% deviation), comm proxy = sum L_i * 3 * 1 = 3072 * 3 = 9216. -/
private def exBuddyBaseline : List (Nat × Nat) :=
  [(0, 4), (0, 4), (0, 4), (0, 4)]

/-- Hybrid buddy-group plan: long 1024 seqs on pairs `(0, 2)` and `(2, 2)`,
    short 512 seqs kept local on `(0, 1)` and `(2, 1)` — wait, keep all 4 ranks balanced:
    `(0, 2)` for 1024, `(2, 2)` for 1024, `(0, 2)` for 512? No:
    `(0, 2)` + `(2, 2)` for the two 1024s => each rank gets 512 tokens;
    `(0, 2)` + `(2, 2)` for the two 512s => each rank gets 256 tokens => total 768 per rank!
    comm proxy = (1024+1024+512+512) * (2-1) * (4/2) = 3072 * 2 = 6144 < 9216! -/
private def exBuddyRef : List (Nat × Nat) :=
  [(0, 2), (2, 2), (0, 2), (2, 2)]

/-- Invalid plan: misaligned buddy start `(1, 2)` (1 % 2 != 0). -/
private def exBuddyMisaligned : List (Nat × Nat) :=
  [(1, 2), (2, 2), (0, 2), (2, 2)]

/-- Invalid plan: puts both 1024 seqs on `(0, 2)` -> ranks 0,1 overloaded (violates dual balance). -/
private def exBuddyUnbalanced : List (Nat × Nat) :=
  [(0, 2), (0, 2), (2, 2), (2, 2)]

theorem ex_buddy_baseline_verified : checkBuddyRingBalance exBuddySpec exBuddyBaseline 9216 = true := by decide
theorem ex_buddy_ref_verified : checkBuddyRingBalance exBuddySpec exBuddyRef 6144 = true := by decide
theorem ex_buddy_misaligned_rejected : checkBuddyRingBalance exBuddySpec exBuddyMisaligned 6144 = false := by decide
theorem ex_buddy_unbalanced_rejected : checkBuddyRingBalance exBuddySpec exBuddyUnbalanced 6144 = false := by decide

end RaceToZero.Families.BuddyRingAttentionBalance
