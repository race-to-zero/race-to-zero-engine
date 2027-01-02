-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Multi-Pattern F2 Shared-Memory Swizzle (`BankFreeSwizzle`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for general
$\mathbb{F}_2^{m \times m}$ XOR-matrix shared-memory swizzle layouts with optional
row padding across simultaneous hardware access patterns (NVIDIA 32-bank Hopper /
Blackwell TMA + `ldmatrix` + `tcgen05` transpose + epilogue, sub-byte FP4/BF16,
and AMD CDNA3/4 32/64-bank LDS crossbars).

Key guarantees proved in `checkBankFreeSwizzle_sound`:
1. **Universal $\mathbb{F}_2^{m \times m}$ bijectivity** on `{0, ..., 2^m - 1}`
   via explicit $\mathbb{F}_2$ left/right matrix inverse verification (`inv * A = I`
   and `A * inv = I`), implying both injectivity and surjectivity on all `2^m`
   logical addresses in $O(m^3)$ verification time.
2. **Universal padded physical-address injectivity** (zero aliasing) for every
   valid `padWords` under Euclidean row-strided padding `padMap`.
3. **Hardware alignment & padding bounds**: lowest `alignBits` rows equal identity
   basis vectors `2^i`, `padWords` is aligned to `2^alignBits`, and
   `paddingBytes ≤ maxPadBytes`.
4. **Exact bank-conflict multiplicity across ALL simultaneous access patterns**
   (counting distinct word-granule addresses per bank, matching hardware broadcast
   semantics) and exact integer objective:
   `claimedCost = maxConflictWay * 10000 + paddingBytes * 100 + xorGateCount`.
-/

namespace RaceToZero.Families.BankFreeSwizzle

/-- One simultaneous warp/wavefront shared-memory access pattern. -/
structure AccessPattern where
  bankCount : Nat
  bankShift : Nat
  addresses : List Nat
  deriving Repr, BEq, DecidableEq

/-- Specification of a multi-pattern $\mathbb{F}_2$ shared-memory swizzle instance. -/
structure SwizzleSpec where
  numBits : Nat
  colBits : Nat
  alignBits : Nat
  wordBytes : Nat
  maxPadBytes : Nat
  maxConflictWay : Nat
  maxCost : Nat
  patterns : List AccessPattern
  deriving Repr, BEq, DecidableEq

/-- Candidate general $\mathbb{F}_2^{m \times m}$ swizzle matrix and optional row padding. -/
structure SwizzlePlan where
  rows : List Nat
  padWords : Nat
  deriving Repr, BEq, DecidableEq

/-- Exact $\mathbb{F}_2$ bit-dot-product of the lowest `k` bits of `a` and `b`. -/
def parityDotMask : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, a, b => Bool.xor (parityDotMask k a b) (a.testBit k && b.testBit k)

/-- Build the `m`-bit vector whose bit `i` is `parityDotMask m (rows.getD i 0) x`. -/
def applyF2MatrixAux (m : Nat) (rows : List Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let rest := applyF2MatrixAux m rows x i
    if parityDotMask m (rows.getD i 0) x then rest ||| (2 ^ i) else rest

/-- Apply $\mathbb{F}_2^{m \times m}$ matrix `rows` to `m`-bit vector `x`. -/
def applyF2Matrix (m : Nat) (rows : List Nat) (x : Nat) : Nat :=
  applyF2MatrixAux m rows x m

/-- Build column `c` of `m × m` matrix `A` as an `m`-bit mask. -/
def colMaskAux (A : List Nat) (c : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    let rest := colMaskAux A c j
    if (A.getD j 0).testBit c then rest ||| (2 ^ j) else rest

/-- Column `c` of `m × m` matrix `A`. -/
def colMask (m : Nat) (A : List Nat) (c : Nat) : Nat :=
  colMaskAux A c m

/-- Build row `i` of $\mathbb{F}_2$ matrix product `B * A`. -/
def matMulRowAux (m : Nat) (rowB : Nat) (A : List Nat) : Nat → Nat
  | 0 => 0
  | c + 1 =>
    let rest := matMulRowAux m rowB A c
    if parityDotMask m rowB (colMask m A c) then rest ||| (2 ^ c) else rest

/-- Exact $\mathbb{F}_2$ matrix multiplication `B * A` for `m × m` bitmask-row matrices. -/
def matMulF2 (m : Nat) (B A : List Nat) : List Nat :=
  (List.range m).map (fun i => matMulRowAux m (B.getD i 0) A m)

/-- `m × m` identity bitmask-row matrix `[2^0, 2^1, ..., 2^(m-1)]`. -/
def idMatrix (m : Nat) : List Nat :=
  (List.range m).map (fun i => 2 ^ i)

/-- Structurally recursive pivot search in rows `r .. r + fuel - 1` for column `col`. -/
def findPivotAux (aug : Array (Nat × Nat)) (col r : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if (aug.getD r (0, 0)).1.testBit col then some r
    else findPivotAux aug col (r + 1) fuel

def findPivot (aug : Array (Nat × Nat)) (col m : Nat) : Option Nat :=
  findPivotAux aug col col (m - col)

/-- Structurally recursive Gauss-Jordan elimination sweep over rows `r .. r + fuel - 1`. -/
def sweepColAux (col : Nat) (pivotVal : Nat × Nat) (r : Nat) (acc : Array (Nat × Nat)) :
    Nat → Array (Nat × Nat)
  | 0 => acc
  | fuel + 1 =>
    let acc' :=
      if r == col then acc
      else
        let rv := acc.getD r (0, 0)
        if rv.1.testBit col then
          acc.set! r (rv.1 ^^^ pivotVal.1, rv.2 ^^^ pivotVal.2)
        else acc
    sweepColAux col pivotVal (r + 1) acc' fuel

def elimCol (aug : Array (Nat × Nat)) (col m : Nat) : Option (Array (Nat × Nat)) :=
  match findPivot aug col m with
  | none => none
  | some piv =>
    let curRow := aug.getD col (0, 0)
    let pivRow := aug.getD piv (0, 0)
    let swapped :=
      if piv == col then aug
      else (aug.set! col pivRow).set! piv curRow
    let pivotVal := swapped.getD col (0, 0)
    some (sweepColAux col pivotVal 0 swapped m)

/-- Structurally recursive Gauss-Jordan column loop over `col .. col + fuel - 1`. -/
def invertLoopAux (m col : Nat) (aug : Array (Nat × Nat)) : Nat → Option (Array (Nat × Nat))
  | 0 => some aug
  | fuel + 1 =>
    match elimCol aug col m with
    | none => none
    | some aug' => invertLoopAux m (col + 1) aug' fuel

/-- Compute $\mathbb{F}_2$ inverse via structurally recursive Gauss-Jordan elimination
    (kernel-reducible under `by decide`; soundness relies solely on verified
    `inv * A = I ∧ A * inv = I`). -/
def invertF2Matrix (m : Nat) (rows : List Nat) : Option (List Nat) :=
  let init : Array (Nat × Nat) :=
    (List.range m).toArray.map (fun i => (rows.getD i 0, 2 ^ i))
  match invertLoopAux m 0 init m with
  | none => none
  | some finalAug => some (finalAug.toList.map Prod.snd)

/-- Check that `rows` is an invertible `m × m` matrix over $\mathbb{F}_2$ by computing
    `inv` and verifying both `matMulF2 m inv rows = idMatrix m` and
    `matMulF2 m rows inv = idMatrix m`. -/
def checkF2Invertible (m : Nat) (rows : List Nat) : Bool :=
  (rows.length == m) &&
  rows.all (fun r => decide (r < 2 ^ m)) &&
  match invertF2Matrix m rows with
  | none => false
  | some inv =>
    (inv.length == m) &&
    inv.all (fun r => decide (r < 2 ^ m)) &&
    (matMulF2 m inv rows == idMatrix m) &&
    (matMulF2 m rows inv == idMatrix m)

/-- Euclidean row-strided padding map: maps logical/swizzled address `y = q * 2^colBits + r`
    to physical word address `q * (2^colBits + padWords) + r`.
    Always injective for any `padWords ≥ 0`! -/
def padMap (colBits padWords y : Nat) : Nat :=
  let stride := 2 ^ colBits
  (y / stride) * (stride + padWords) + (y % stride)

/-- Full swizzled + padded physical word address for logical address `x`. -/
def paddedPhysAddr (spec : SwizzleSpec) (plan : SwizzlePlan) (x : Nat) : Nat :=
  padMap spec.colBits plan.padWords (applyF2Matrix spec.numBits plan.rows x)

/-- Popcount of the lowest `k` bits of `n`. -/
def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => popcountAux k n + (if n.testBit k then 1 else 0)

/-- Number of 2-input XOR gates needed to realize $\mathbb{F}_2$ matrix `rows`
    (`∑_i (popcount(rows[i]) - 1)`). -/
def xorGateCount (m : Nat) (rows : List Nat) : Nat :=
  rows.foldl (fun acc r => acc + (popcountAux m r - 1)) 0

/-- Per-row padding bytes (`padWords * wordBytes`). -/
def paddingBytes (spec : SwizzleSpec) (plan : SwizzlePlan) : Nat :=
  plan.padWords * spec.wordBytes

/-- Deduplicate a `List Nat` while preserving membership. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if rest.contains x then rest else x :: rest

/-- Exact hardware bank-conflict multiplicity of a single simultaneous access pattern:
    maximum number of distinct word-granule addresses (`physAddr >>> bankShift`)
    mapping to the same bank `b ∈ 0 .. bankCount - 1`. -/
def patternConflictWay (spec : SwizzleSpec) (plan : SwizzlePlan) (pat : AccessPattern) : Nat :=
  if pat.bankCount == 0 then 0
  else
    let wordAddrs := dedupNat (pat.addresses.map (fun a => (paddedPhysAddr spec plan a) >>> pat.bankShift))
    let banks := wordAddrs.map (fun w => w % pat.bankCount)
    (List.range pat.bankCount).foldl (fun best b =>
      let cnt := banks.foldl (fun c x => if x == b then c + 1 else c) 0
      max best cnt) 0

/-- Maximum bank-conflict multiplicity across all simultaneous access patterns. -/
def maxConflictWay (spec : SwizzleSpec) (plan : SwizzlePlan) : Nat :=
  spec.patterns.foldl (fun acc pat => max acc (patternConflictWay spec plan pat)) 0

/-- Exact integer objective: `maxConflictWay * 10000 + paddingBytes * 100 + xorGateCount`. -/
def swizzleCost (spec : SwizzleSpec) (plan : SwizzlePlan) : Nat :=
  maxConflictWay spec plan * 10000 + paddingBytes spec plan * 100 + xorGateCount spec.numBits plan.rows

/-- Boolean check over `0 .. n - 1`. -/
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

/-- Executable pure-core verifier for `BankFreeSwizzle`. -/
def checkBankFreeSwizzle (spec : SwizzleSpec) (plan : SwizzlePlan) (claimedCost : Nat) : Bool :=
  decide (2 ≤ spec.numBits) &&
  decide (spec.colBits ≤ spec.numBits) &&
  decide (spec.alignBits ≤ spec.colBits) &&
  decide (0 < spec.wordBytes) &&
  decide (0 < spec.patterns.length) &&
  spec.patterns.all (fun pat =>
    decide (0 < pat.bankCount) &&
    decide (0 < pat.addresses.length) &&
    pat.addresses.all (fun a => decide (a < 2 ^ spec.numBits))) &&
  checkF2Invertible spec.numBits plan.rows &&
  allNat spec.alignBits (fun i => plan.rows.getD i 0 == 2 ^ i) &&
  (plan.padWords % (2 ^ spec.alignBits) == 0) &&
  decide (paddingBytes spec plan ≤ spec.maxPadBytes) &&
  decide (maxConflictWay spec plan ≤ spec.maxConflictWay) &&
  (swizzleCost spec plan == claimedCost) &&
  decide (claimedCost ≤ spec.maxCost)

-- ============================================================================
-- Algebraic Soundness Proofs (pure Init, zero Mathlib, zero sorry)
-- ============================================================================

private theorem testBit_applyF2MatrixAux (m : Nat) (rows : List Nat) (x : Nat) :
    ∀ k j, (applyF2MatrixAux m rows x k).testBit j =
      if j < k then parityDotMask m (rows.getD j 0) x else false := by
  intro k
  induction k with
  | zero =>
    intro j
    simp [applyF2MatrixAux]
  | succ k ih =>
    intro j
    simp only [applyF2MatrixAux]
    by_cases hp : parityDotMask m (rows.getD k 0) x = true
    · simp only [hp, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases hjk : j < k
      · have hlt : j < k + 1 := by omega
        have hne : k ≠ j := by omega
        simp [hjk, hlt, hne]
      · by_cases hjeq : j = k
        · subst hjeq
          have hlt : j < j + 1 := by omega
          simp only [hjk, hlt, ↓reduceIte, Bool.false_or, beq_self_eq_true]
          exact hp.symm
        · have hnotlt : ¬ j < k + 1 := by omega
          have hne : k ≠ j := by omega
          simp [hjk, hnotlt, hne]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hjk : j < k
      · have hlt : j < k + 1 := by omega
        simp [hjk, hlt]
      · by_cases hjeq : j = k
        · subst hjeq
          have hfalse : parityDotMask m (rows.getD j 0) x = false := by
            cases hval : parityDotMask m (rows.getD j 0) x
            · rfl
            · exact False.elim (hp hval)
          have hlt : j < j + 1 := by omega
          simp only [hjk, hlt, ↓reduceIte]
          exact hfalse.symm
        · have hnotlt : ¬ j < k + 1 := by omega
          simp [hjk, hnotlt]

private theorem testBit_colMaskAux (A : List Nat) (c : Nat) :
    ∀ k j, (colMaskAux A c k).testBit j =
      if j < k then (A.getD j 0).testBit c else false := by
  intro k
  induction k with
  | zero => intro j; simp [colMaskAux]
  | succ k ih =>
    intro j
    simp only [colMaskAux]
    by_cases hp : (A.getD k 0).testBit c = true
    · simp only [hp, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases hjk : j < k
      · have hlt : j < k + 1 := by omega
        have hne : k ≠ j := by omega
        simp [hjk, hlt, hne]
      · by_cases hjeq : j = k
        · subst hjeq
          have hlt : j < j + 1 := by omega
          simp only [hjk, hlt, ↓reduceIte, Bool.false_or, beq_self_eq_true]
          exact hp.symm
        · have hnotlt : ¬ j < k + 1 := by omega
          have hne : k ≠ j := by omega
          simp [hjk, hnotlt, hne]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hjk : j < k
      · have hlt : j < k + 1 := by omega
        simp [hjk, hlt]
      · by_cases hjeq : j = k
        · subst hjeq
          have hfalse : (A.getD j 0).testBit c = false := by
            cases hval : (A.getD j 0).testBit c
            · rfl
            · exact False.elim (hp hval)
          have hlt : j < j + 1 := by omega
          simp only [hjk, hlt, ↓reduceIte]
          exact hfalse.symm
        · have hnotlt : ¬ j < k + 1 := by omega
          simp [hjk, hnotlt]

private theorem testBit_matMulRowAux (m : Nat) (rowB : Nat) (A : List Nat) :
    ∀ k c, (matMulRowAux m rowB A k).testBit c =
      if c < k then parityDotMask m rowB (colMask m A c) else false := by
  intro k
  induction k with
  | zero => intro c; simp [matMulRowAux]
  | succ k ih =>
    intro c
    simp only [matMulRowAux]
    by_cases hp : parityDotMask m rowB (colMask m A k) = true
    · simp only [hp, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases hck : c < k
      · have hlt : c < k + 1 := by omega
        have hne : k ≠ c := by omega
        simp [hck, hlt, hne]
      · by_cases hceq : c = k
        · subst hceq; simp [hp]
        · have hnotlt : ¬ c < k + 1 := by omega
          have hne : k ≠ c := by omega
          simp [hck, hnotlt, hne]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hck : c < k
      · have hlt : c < k + 1 := by omega
        simp [hck, hlt]
      · by_cases hceq : c = k
        · subst hceq
          have hfalse : parityDotMask m rowB (colMask m A c) = false := by
            cases hval : parityDotMask m rowB (colMask m A c)
            · rfl
            · exact False.elim (hp hval)
          simp [hfalse]
        · have hnotlt : ¬ c < k + 1 := by omega
          simp [hck, hnotlt]

private theorem parityDotMask_two_pow_of_le (k i x : Nat) (h : k ≤ i) :
    parityDotMask k (2 ^ i) x = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parityDotMask, ih (by omega), Nat.testBit_two_pow]
    have hne : i ≠ k := by omega
    simp [hne]

private theorem parityDotMask_two_pow (m i x : Nat) (hi : i < m) :
    parityDotMask m (2 ^ i) x = x.testBit i := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [parityDotMask, Nat.testBit_two_pow]
    by_cases hlt : i < k
    · have hne : i ≠ k := by omega
      simp [ih hlt, hne]
    · have heq : i = k := by omega
      subst heq
      rw [parityDotMask_two_pow_of_le i i x (Nat.le_refl i)]
      simp

private def bilSumRow (rowB : Nat) (A : List Nat) (x : Nat) (k2 : Nat) : Nat → Bool
  | 0 => false
  | j + 1 => Bool.xor (bilSumRow rowB A x k2 j) (rowB.testBit j && parityDotMask k2 (A.getD j 0) x)

private def bilSumCol (m rowB : Nat) (A : List Nat) (x : Nat) (k1 : Nat) : Nat → Bool
  | 0 => false
  | c + 1 => Bool.xor (bilSumCol m rowB A x k1 c) (parityDotMask k1 rowB (colMask m A c) && x.testBit c)

/-- Bilinear Fubini swap for finite $\mathbb{F}_2$ double parity sums. -/
private theorem parityDotMask_bilinear (m : Nat) (rowB : Nat) (A : List Nat) (x : Nat) :
    ∀ k1 k2, k1 ≤ m → k2 ≤ m →
      bilSumRow rowB A x k2 k1 = bilSumCol m rowB A x k1 k2 := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 _ _
    induction k2 with
    | zero => rfl
    | succ c ihc =>
      simp only [bilSumRow, bilSumCol, parityDotMask, Bool.false_and, Bool.xor_false]
      exact ihc (by omega)
  | succ j ihj =>
    intro k2 hj hk2
    induction k2 with
    | zero =>
      simp only [bilSumRow, bilSumCol, parityDotMask, Bool.and_false, Bool.xor_false]
      exact ihj 0 (by omega) (by omega)
    | succ c ihc =>
      have h1 := ihj (c + 1) (by omega) hk2
      have h2 := ihc (by omega)
      have h3 := ihj c (by omega) (by omega)
      have hcol : (colMask m A c).testBit j = (A.getD j 0).testBit c := by
        unfold colMask
        rw [testBit_colMaskAux]
        have hjlt : j < m := by omega
        simp [hjlt]
      have hdist1 : ∀ a b t : Bool, (t && Bool.xor a b) = Bool.xor (t && a) (t && b) := by
        intro a b t; cases a <;> cases b <;> cases t <;> rfl
      have hdist2 : ∀ a b t : Bool, (Bool.xor a b && t) = Bool.xor (a && t) (b && t) := by
        intro a b t; cases a <;> cases b <;> cases t <;> rfl
      have hand3 : ∀ a b c : Bool, (a && (b && c)) = ((a && b) && c) := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      simp only [bilSumRow, bilSumCol, parityDotMask] at h1 h2 ⊢
      rw [hcol, hdist1, hdist2, hand3, h1, ← h2]
      simp only [bilSumRow, bilSumCol, h3]
      cases bilSumCol m rowB A x j c <;>
        cases (rowB.testBit j && parityDotMask c (A.getD j 0) x) <;>
        cases (parityDotMask j rowB (colMask m A c) && x.testBit c) <;>
        cases (rowB.testBit j && (A.getD j 0).testBit c && x.testBit c) <;> rfl

/-- Core matrix-composition lemma: `parityDotMask m rowB (applyF2Matrix m A x)` equals
    `parityDotMask m (matMulRowAux m rowB A m) x`. -/
private theorem parityDotMask_applyF2Matrix (m : Nat) (rowB : Nat) (A : List Nat) (x : Nat) :
    parityDotMask m rowB (applyF2Matrix m A x) =
      parityDotMask m (matMulRowAux m rowB A m) x := by
  have hlhs : ∀ k, k ≤ m →
      parityDotMask k rowB (applyF2Matrix m A x) = bilSumRow rowB A x m k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [parityDotMask, bilSumRow, ih (by omega)]
      rw [applyF2Matrix, testBit_applyF2MatrixAux]
      have hjlt : j < m := by omega
      simp [hjlt]
  have hrhs : ∀ k, k ≤ m →
      parityDotMask k (matMulRowAux m rowB A m) x = bilSumCol m rowB A x m k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ c ih =>
      simp only [parityDotMask, bilSumCol, ih (by omega), testBit_matMulRowAux]
      have hclt : c < m := by omega
      simp [hclt]
  rw [hlhs m (Nat.le_refl m), hrhs m (Nat.le_refl m)]
  exact parityDotMask_bilinear m rowB A x m m (Nat.le_refl m) (Nat.le_refl m)

private theorem getD_matMulF2 (m : Nat) (B A : List Nat) (i : Nat) (hi : i < m) :
    (matMulF2 m B A).getD i 0 = matMulRowAux m (B.getD i 0) A m := by
  unfold matMulF2
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

private theorem getD_idMatrix (m i : Nat) (hi : i < m) :
    (idMatrix m).getD i 0 = 2 ^ i := by
  unfold idMatrix
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

/-- Any `x < 2 ^ m` has all bits `≥ m` equal to `false`. -/
private theorem testBit_eq_false_of_lt_two_pow (x m j : Nat) (hx : x < 2 ^ m) (hj : m ≤ j) :
    x.testBit j = false := by
  apply Nat.testBit_lt_two_pow
  have hpow : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  omega

/-- Every `applyF2MatrixAux m rows x k` is strictly `< 2 ^ k`. -/
private theorem applyF2MatrixAux_lt (m : Nat) (rows : List Nat) (x : Nat) :
    ∀ k, applyF2MatrixAux m rows x k < 2 ^ k := by
  intro k
  induction k with
  | zero => simp [applyF2MatrixAux]
  | succ k ih =>
    simp only [applyF2MatrixAux]
    split
    · have h1 : applyF2MatrixAux m rows x k ||| 2 ^ k < 2 ^ (k + 1) := by
        apply Nat.or_lt_two_pow
        · have : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          omega
        · rw [Nat.pow_succ]; omega
      exact h1
    · rw [Nat.pow_succ]; omega

theorem applyF2Matrix_lt (m : Nat) (rows : List Nat) (x : Nat) :
    applyF2Matrix m rows x < 2 ^ m :=
  applyF2MatrixAux_lt m rows x m

/-- If `matMulF2 m B A = idMatrix m`, then `applyF2Matrix m B (applyF2Matrix m A x) = x`
    for EVERY `x < 2 ^ m`! -/
theorem applyF2Matrix_left_inv (m : Nat) (B A : List Nat)
    (hBA : matMulF2 m B A = idMatrix m) :
    ∀ x, x < 2 ^ m → applyF2Matrix m B (applyF2Matrix m A x) = x := by
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro j
  rw [applyF2Matrix, testBit_applyF2MatrixAux]
  by_cases hjm : j < m
  · simp only [hjm, ↓reduceIte]
    rw [parityDotMask_applyF2Matrix]
    have hrow : matMulRowAux m (B.getD j 0) A m = 2 ^ j := by
      have h1 := getD_matMulF2 m B A j hjm
      rw [hBA, getD_idMatrix m j hjm] at h1
      exact h1.symm
    rw [hrow, parityDotMask_two_pow m j x hjm]
  · simp only [hjm, ↓reduceIte]
    exact (testBit_eq_false_of_lt_two_pow x m j hx (Nat.le_of_not_lt hjm)).symm

/-- `padMap` is universally injective on all `Nat` inputs! -/
theorem padMap_injective (colBits padWords y1 y2 : Nat)
    (h : padMap colBits padWords y1 = padMap colBits padWords y2) :
    y1 = y2 := by
  unfold padMap at h
  dsimp only at h
  have hs : 0 < 2 ^ colBits := Nat.two_pow_pos colBits
  have hr1 : y1 % 2 ^ colBits < 2 ^ colBits := Nat.mod_lt y1 hs
  have hr2 : y2 % 2 ^ colBits < 2 ^ colBits := Nat.mod_lt y2 hs
  have hq : y1 / 2 ^ colBits = y2 / 2 ^ colBits := by
    by_cases heq : y1 / 2 ^ colBits = y2 / 2 ^ colBits
    · exact heq
    · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
      · have hle : (y1 / 2 ^ colBits + 1) * (2 ^ colBits + padWords) ≤
                   (y2 / 2 ^ colBits) * (2 ^ colBits + padWords) :=
          Nat.mul_le_mul_right (2 ^ colBits + padWords) hlt
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      · have hle : (y2 / 2 ^ colBits + 1) * (2 ^ colBits + padWords) ≤
                   (y1 / 2 ^ colBits) * (2 ^ colBits + padWords) :=
          Nat.mul_le_mul_right (2 ^ colBits + padWords) hgt
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
  have hr : y1 % 2 ^ colBits = y2 % 2 ^ colBits := by
    rw [hq] at h; omega
  have hd1 := Nat.div_add_mod y1 (2 ^ colBits)
  have hd2 := Nat.div_add_mod y2 (2 ^ colBits)
  rw [← hd1, ← hd2, hq, hr]

/-- Helper: `foldl max` upper-bounds every element in the list. -/
private theorem foldl_max_ge_elem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat) (x : α), x ∈ xs → f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  intro xs
  induction xs with
  | nil => intro init x hx; cases hx
  | cons a rest ih =>
    intro init x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hmono : ∀ (ys : List α) (acc : Nat), acc ≤ ys.foldl (fun acc y => max acc (f y)) acc := by
        intro ys
        induction ys with
        | nil => intro acc; exact Nat.le_refl acc
        | cons b bs ihb =>
          intro acc
          simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left acc (f b)) (ihb _)
      exact Nat.le_trans (Nat.le_max_right init (f x)) (hmono rest (max init (f x)))
    · exact ih (max init (f a)) x hmem

/--
**Master Soundness Theorem (`checkBankFreeSwizzle_sound`):**
Whenever `checkBankFreeSwizzle spec plan claimedCost = true`, ALL of the following hold:
1. Valid spec parameters (`2 ≤ numBits`, `colBits ≤ numBits`, `alignBits ≤ colBits`,
   nonempty patterns with positive `bankCount` and in-bounds addresses).
2. **Universal $\mathbb{F}_2^{m \times m}$ bijectivity** on `0 .. 2^m - 1`:
   - Injective: `∀ x y < 2^m, applyF2Matrix m rows x = applyF2Matrix m rows y → x = y`.
   - Surjective: `∀ y < 2^m, ∃ x < 2^m, applyF2Matrix m rows x = y`.
3. **Universal padded physical-address non-aliasing:**
   `∀ x y < 2^m, paddedPhysAddr spec plan x = paddedPhysAddr spec plan y → x = y`.
4. Hardware alignment & padding cap: lowest `alignBits` rows are identity `2^i`,
   `padWords % 2^alignBits = 0`, and `paddingBytes spec plan ≤ spec.maxPadBytes`.
5. Every simultaneous access pattern `pat ∈ spec.patterns` satisfies
   `patternConflictWay spec plan pat ≤ maxConflictWay spec plan ≤ spec.maxConflictWay`.
6. Exact integer cost accounting:
   `claimedCost = maxConflictWay spec plan * 10000 + paddingBytes spec plan * 100 + xorGateCount spec.numBits plan.rows`
   and `claimedCost ≤ spec.maxCost`.
-/
theorem checkBankFreeSwizzle_sound
    (spec : SwizzleSpec)
    (plan : SwizzlePlan)
    (claimedCost : Nat)
    (h : checkBankFreeSwizzle spec plan claimedCost = true) :
    2 ≤ spec.numBits ∧
    spec.colBits ≤ spec.numBits ∧
    spec.alignBits ≤ spec.colBits ∧
    0 < spec.patterns.length ∧
    (∀ x y, x < 2 ^ spec.numBits → y < 2 ^ spec.numBits →
      applyF2Matrix spec.numBits plan.rows x = applyF2Matrix spec.numBits plan.rows y → x = y) ∧
    (∀ y, y < 2 ^ spec.numBits →
      ∃ x, x < 2 ^ spec.numBits ∧ applyF2Matrix spec.numBits plan.rows x = y) ∧
    (∀ x y, x < 2 ^ spec.numBits → y < 2 ^ spec.numBits →
      paddedPhysAddr spec plan x = paddedPhysAddr spec plan y → x = y) ∧
    (∀ i, i < spec.alignBits → plan.rows.getD i 0 = 2 ^ i) ∧
    plan.padWords % (2 ^ spec.alignBits) = 0 ∧
    paddingBytes spec plan ≤ spec.maxPadBytes ∧
    (∀ pat ∈ spec.patterns, patternConflictWay spec plan pat ≤ maxConflictWay spec plan) ∧
    maxConflictWay spec plan ≤ spec.maxConflictWay ∧
    claimedCost = maxConflictWay spec plan * 10000 + paddingBytes spec plan * 100 + xorGateCount spec.numBits plan.rows ∧
    claimedCost ≤ spec.maxCost := by
  unfold checkBankFreeSwizzle at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hBits, hCol⟩, hAlign⟩, _⟩, hPats⟩, _⟩, hInv⟩, hAlignRows⟩, hPadAlign⟩, hPadCap⟩, hMaxCW⟩, hCostEq⟩, hCostMax⟩
  unfold checkF2Invertible at hInv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hInv
  rcases hInv with ⟨⟨_, _⟩, hInvMatch⟩
  cases hInvRes : invertF2Matrix spec.numBits plan.rows with
  | none => simp [hInvRes] at hInvMatch
  | some inv =>
    simp only [hInvRes, Bool.and_eq_true, beq_iff_eq] at hInvMatch
    rcases hInvMatch with ⟨⟨⟨_, _⟩, hLeft⟩, hRight⟩
    have hInj : ∀ x y, x < 2 ^ spec.numBits → y < 2 ^ spec.numBits →
        applyF2Matrix spec.numBits plan.rows x = applyF2Matrix spec.numBits plan.rows y → x = y := by
      intro x y hx hy heq
      have hx' := applyF2Matrix_left_inv spec.numBits inv plan.rows hLeft x hx
      have hy' := applyF2Matrix_left_inv spec.numBits inv plan.rows hLeft y hy
      rw [← hx', ← hy', heq]
    have hSurj : ∀ y, y < 2 ^ spec.numBits →
        ∃ x, x < 2 ^ spec.numBits ∧ applyF2Matrix spec.numBits plan.rows x = y := by
      intro y hy
      refine ⟨applyF2Matrix spec.numBits inv y, applyF2Matrix_lt spec.numBits inv y, ?_⟩
      exact applyF2Matrix_left_inv spec.numBits plan.rows inv hRight y hy
    have hPadInj : ∀ x y, x < 2 ^ spec.numBits → y < 2 ^ spec.numBits →
        paddedPhysAddr spec plan x = paddedPhysAddr spec plan y → x = y := by
      intro x y hx hy heq
      exact hInj x y hx hy (padMap_injective spec.colBits plan.padWords _ _ heq)
    refine ⟨hBits, hCol, hAlign, hPats, hInj, hSurj, hPadInj, ?_, hPadAlign, hPadCap, ?_, hMaxCW, ?_, hCostMax⟩
    · intro i hi
      exact beq_iff_eq.mp (allNat_sound spec.alignBits _ hAlignRows i hi)
    · intro pat hpat
      exact foldl_max_ge_elem (patternConflictWay spec plan) spec.patterns 0 pat hpat
    · unfold swizzleCost at hCostEq
      exact hCostEq.symm

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 4-bit (16-word, 4-bank) toy tile with row-major + column-major simultaneous patterns. -/
private def exSwizSpec : SwizzleSpec :=
  { numBits := 4
    colBits := 2
    alignBits := 0
    wordBytes := 4
    maxPadBytes := 16
    maxConflictWay := 4
    maxCost := 50000
    patterns := [
      { bankCount := 4, bankShift := 0, addresses := [0, 1, 2, 3] },
      { bankCount := 4, bankShift := 0, addresses := [0, 4, 8, 12] }
    ] }

/-- Identity layout: column-major `[0, 4, 8, 12]` all hit bank 0 -> 4-way conflict -> cost 40000. -/
private def exSwizBase : SwizzlePlan :=
  { rows := [1, 2, 4, 8], padWords := 0 }

/-- XOR swizzle `col ^= row`: `[1^4=5, 2^8=10, 4, 8]` -> 1-way conflict on both -> 2 XOR gates -> cost 10002. -/
private def exSwizOpt : SwizzlePlan :=
  { rows := [5, 10, 4, 8], padWords := 0 }

/-- Singular (non-bijective) matrix: row 0 = row 2 = 4 -> rejected! -/
private def exSwizSingular : SwizzlePlan :=
  { rows := [4, 2, 4, 8], padWords := 0 }

theorem ex_swiz_base_verified : checkBankFreeSwizzle exSwizSpec exSwizBase 40000 = true := by decide
theorem ex_swiz_opt_verified : checkBankFreeSwizzle exSwizSpec exSwizOpt 10002 = true := by decide
theorem ex_swiz_singular_rejected : checkBankFreeSwizzle exSwizSpec exSwizSingular 10000 = false := by decide

end RaceToZero.Families.BankFreeSwizzle
