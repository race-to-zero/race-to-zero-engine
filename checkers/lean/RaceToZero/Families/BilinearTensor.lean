-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 11: Exact Bilinear Tensor Decompositions (`BilinearTensor`)

Pure core Lean 4.14.0 verifier (zero Mathlib, zero `sorry`, zero `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for exact rank-`R`
bilinear tensor decompositions over `Int` with positive integer scale denominator `D >= 1`:

```
  sum_{r=0}^{R-1} w[r,c] * (sum_a u[r,a] * A_a) * (sum_b v[r,b] * B_b)
    = D * sum_{(a,b,c,t) in spec} t * A_a * B_b
```

Supports dense GEMM `<m, k, n>`, rectangular GEMM, batched/multi-output GEMM,
structured sparse GEMM, and joint forward+backward linear layers (`Y = XW`,
`dX = dY W^T`, `dW = X^T dY`).

Uses a canonical sorted sparse accumulator keyed by `a * nB + b` per output slice `c`
so kernel `decide` verifies `<3,3,3>` (729 entries, rank 23) and `<2,4,4>` (1024 entries,
rank 32) in well under 8 seconds and 8 GiB RSS.
-/

namespace RaceToZero.Families.BilinearTensor

/-- Canonical sparse integer vector: list of `(index, coeff)` pairs. -/
abbrev SparseVec := List (Nat × Int)

/-- One rank-1 bilinear term `w[r] ⊗ (u[r] · A) * (v[r] · B)`. -/
structure BilinTerm where
  u : SparseVec
  v : SparseVec
  w : SparseVec
deriving Repr, DecidableEq

/-- One nonzero target tensor entry `(a, b, c, coeff)`. -/
structure TensorEntry where
  a : Nat
  b : Nat
  c : Nat
  coeff : Int
deriving Repr, DecidableEq

/-- Immutable bilinear tensor specification for a single case. -/
structure BilinSpec where
  nA : Nat
  nB : Nat
  nC : Nat
  entries : List TensorEntry
  maxRank : Nat
  maxAddOps : Nat
  maxCoeffAbs : Nat
  maxDenom : Nat
deriving Repr, DecidableEq

/-! ## Finite Integer Sums (`finSum`) -/

def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k f + f k

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih]

theorem finSum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih]
    omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.mul_add]

theorem finSum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.add_mul]

theorem finSum_single_out (n i : Nat) (v : Int) (hge : n ≤ i) :
    finSum n (fun j => if i == j then v else 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    have hne : (i == k) = false := by
      cases h : (i == k)
      · rfl
      · have heq : i = k := eq_of_beq h
        omega
    rw [hne, ih (Nat.le_of_succ_le hge)]
    simp

theorem finSum_single (n i : Nat) (v : Int) (hi : i < n) :
    finSum n (fun j => if i == j then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [finSum]
    by_cases heq : i = k
    · subst heq
      have h1 : (i == i) = true := beq_self_eq_true i
      rw [h1, finSum_single_out i i v (Nat.le_refl i)]
      simp
    · have hne : (i == k) = false := by
        cases h : (i == k)
        · rfl
        · exact absurd (eq_of_beq h) heq
      have hlt : i < k := by omega
      rw [hne, ih hlt]
      simp

/-! ## Sparse Vector Semantics -/

def evalSparse (v : SparseVec) (x : Nat → Int) : Int :=
  match v with
  | [] => 0
  | (i, c) :: rest => c * x i + evalSparse rest x

def coeffSparse (v : SparseVec) (idx : Nat) : Int :=
  match v with
  | [] => 0
  | (i, c) :: rest => (if i == idx then c else 0) + coeffSparse rest idx

def sparseIndicesLt (dim : Nat) : SparseVec → Bool
  | [] => true
  | (i, _) :: rest => decide (i < dim) && sparseIndicesLt dim rest

theorem evalSparse_eq_finSum (dim : Nat) (v : SparseVec) (x : Nat → Int)
    (hlt : sparseIndicesLt dim v = true) :
    evalSparse v x = finSum dim (fun i => coeffSparse v i * x i) := by
  induction v with
  | nil =>
    simp [evalSparse, coeffSparse, finSum_zero]
  | cons hd rest ih =>
    rcases hd with ⟨idx, c⟩
    simp only [sparseIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hlt
    rcases hlt with ⟨hidx, hrest⟩
    simp only [evalSparse, coeffSparse]
    rw [ih hrest]
    have hsplit : finSum dim (fun j => ((if idx == j then c else 0) + coeffSparse rest j) * x j) =
        finSum dim (fun j => (if idx == j then c * x idx else 0) + coeffSparse rest j * x j) := by
      apply finSum_congr
      intro j _
      by_cases hEq : idx = j
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Int.add_mul]
      · have hbf : (idx == j) = false := by
          cases hb : (idx == j)
          · rfl
          · exact absurd (eq_of_beq hb) hEq
        simp [hbf]
    rw [hsplit, finSum_add, finSum_single dim idx (c * x idx) hidx]

/-! ## Bilinear Decomposition and Target Tensor Semantics -/

def evalBilinTerms (terms : List BilinTerm) (xA xB : Nat → Int) (c : Nat) : Int :=
  match terms with
  | [] => 0
  | t :: rest =>
    coeffSparse t.w c * (evalSparse t.u xA * evalSparse t.v xB) + evalBilinTerms rest xA xB c

def termsCoeff (terms : List BilinTerm) (a b c : Nat) : Int :=
  match terms with
  | [] => 0
  | t :: rest =>
    coeffSparse t.w c * (coeffSparse t.u a * coeffSparse t.v b) + termsCoeff rest a b c

def evalTensorSpec (entries : List TensorEntry) (xA xB : Nat → Int) (c : Nat) : Int :=
  match entries with
  | [] => 0
  | e :: rest =>
    (if e.c == c then e.coeff * (xA e.a * xB e.b) else 0) + evalTensorSpec rest xA xB c

def targetCoeff (entries : List TensorEntry) (a b c : Nat) : Int :=
  match entries with
  | [] => 0
  | e :: rest =>
    (if e.a == a && e.b == b && e.c == c then e.coeff else 0) + targetCoeff rest a b c

def termsIndicesLt (nA nB : Nat) : List BilinTerm → Bool
  | [] => true
  | t :: rest =>
    sparseIndicesLt nA t.u && sparseIndicesLt nB t.v && termsIndicesLt nA nB rest

def entriesIndicesLt (nA nB nC : Nat) : List TensorEntry → Bool
  | [] => true
  | e :: rest =>
    decide (e.a < nA) && decide (e.b < nB) && decide (e.c < nC) && entriesIndicesLt nA nB nC rest

theorem evalBilinTerms_eq_finSum (nA nB : Nat) (terms : List BilinTerm) (xA xB : Nat → Int) (c : Nat)
    (hlt : termsIndicesLt nA nB terms = true) :
    evalBilinTerms terms xA xB c =
      finSum nA (fun a => finSum nB (fun b => termsCoeff terms a b c * (xA a * xB b))) := by
  induction terms with
  | nil =>
    simp only [evalBilinTerms, termsCoeff, Int.zero_mul]
    rw [show (fun a => finSum nB (fun _ => (0 : Int))) = (fun _ => 0) from funext (fun _ => finSum_zero nB)]
    rw [finSum_zero]
  | cons t rest ih =>
    simp only [termsIndicesLt, Bool.and_eq_true] at hlt
    rcases hlt with ⟨⟨hu, hv⟩, hrest⟩
    simp only [evalBilinTerms, termsCoeff]
    rw [ih hrest]
    rw [evalSparse_eq_finSum nA t.u xA hu, evalSparse_eq_finSum nB t.v xB hv]
    have hprod : coeffSparse t.w c * (finSum nA (fun a => coeffSparse t.u a * xA a) *
          finSum nB (fun b => coeffSparse t.v b * xB b)) =
        finSum nA (fun a => finSum nB (fun b =>
          (coeffSparse t.w c * (coeffSparse t.u a * coeffSparse t.v b)) * (xA a * xB b))) := by
      rw [← finSum_mul_right nA (fun a => coeffSparse t.u a * xA a)]
      rw [← finSum_mul_left nA (coeffSparse t.w c)]
      apply finSum_congr
      intro a _
      rw [← finSum_mul_left nB (coeffSparse t.u a * xA a)]
      rw [← finSum_mul_left nB (coeffSparse t.w c)]
      apply finSum_congr
      intro b _
      have h1 : coeffSparse t.w c * ((coeffSparse t.u a * xA a) * (coeffSparse t.v b * xB b)) =
          (coeffSparse t.w c * (coeffSparse t.u a * coeffSparse t.v b)) * (xA a * xB b) := by
        rw [Int.mul_assoc (coeffSparse t.u a) (xA a) (coeffSparse t.v b * xB b)]
        rw [← Int.mul_assoc (xA a) (coeffSparse t.v b) (xB b)]
        rw [Int.mul_comm (xA a) (coeffSparse t.v b)]
        rw [Int.mul_assoc (coeffSparse t.v b) (xA a) (xB b)]
        rw [← Int.mul_assoc (coeffSparse t.u a) (coeffSparse t.v b) (xA a * xB b)]
        rw [← Int.mul_assoc (coeffSparse t.w c) (coeffSparse t.u a * coeffSparse t.v b) (xA a * xB b)]
      exact h1
    rw [hprod]
    rw [← finSum_add nA]
    apply finSum_congr
    intro a _
    rw [← finSum_add nB]
    apply finSum_congr
    intro b _
    rw [Int.add_mul]

theorem evalTensorSpec_eq_finSum (nA nB nC : Nat) (entries : List TensorEntry)
    (xA xB : Nat → Int) (c : Nat)
    (hlt : entriesIndicesLt nA nB nC entries = true) :
    evalTensorSpec entries xA xB c =
      finSum nA (fun a => finSum nB (fun b => targetCoeff entries a b c * (xA a * xB b))) := by
  induction entries with
  | nil =>
    simp only [evalTensorSpec, targetCoeff, Int.zero_mul]
    rw [show (fun a => finSum nB (fun _ => (0 : Int))) = (fun _ => 0) from funext (fun _ => finSum_zero nB)]
    rw [finSum_zero]
  | cons e rest ih =>
    simp only [entriesIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hlt
    rcases hlt with ⟨⟨⟨ha, hb⟩, _⟩, hrest⟩
    simp only [evalTensorSpec, targetCoeff]
    rw [ih hrest]
    have hsingle : (if e.c == c then e.coeff * (xA e.a * xB e.b) else 0) =
        finSum nA (fun a => finSum nB (fun b =>
          (if e.a == a && e.b == b && e.c == c then e.coeff else 0) * (xA a * xB b))) := by
      have hinner : ∀ a,
          finSum nB (fun b =>
            (if e.a == a && e.b == b && e.c == c then e.coeff else 0) * (xA a * xB b)) =
          (if e.a == a then (if e.c == c then e.coeff * (xA e.a * xB e.b) else 0) else 0) := by
        intro a
        by_cases hEa : e.a = a
        · subst hEa
          have hbeq : (e.a == e.a) = true := beq_self_eq_true e.a
          simp only [hbeq, Bool.true_and, ite_true]
          have hrewrite :
              finSum nB (fun b => (if (e.b == b) && (e.c == c) then e.coeff else 0) * (xA e.a * xB b)) =
              finSum nB (fun b => if e.b == b then (if e.c == c then e.coeff * (xA e.a * xB e.b) else 0) else 0) := by
            apply finSum_congr
            intro b _
            by_cases hEb : e.b = b
            · subst hEb
              cases hc : (e.c == c) <;> simp
            · have hbf : (e.b == b) = false := by
                cases h : (e.b == b)
                · rfl
                · exact absurd (eq_of_beq h) hEb
              simp [hbf]
          rw [hrewrite, finSum_single nB e.b _ hb]
        · have hbf : (e.a == a) = false := by
            cases h : (e.a == a)
            · rfl
            · exact absurd (eq_of_beq h) hEa
          simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
          exact finSum_zero nB
      rw [finSum_congr (fun a _ => hinner a)]
      rw [finSum_single nA e.a _ ha]
    rw [hsingle, ← finSum_add nA]
    apply finSum_congr
    intro a _
    rw [← finSum_add nB]
    apply finSum_congr
    intro b _
    rw [Int.add_mul]

/-! ## Sorted Sparse Key-Value Accumulator for Fast Slice Verification -/

def isSortedFrom (lo : Nat) : List (Nat × Int) → Bool
  | [] => true
  | (k, _) :: rest => decide (lo ≤ k) && isSortedFrom (k + 1) rest

theorem isSortedFrom_mono {lo1 lo2 : Nat} {acc : List (Nat × Int)}
    (hle : lo1 ≤ lo2) (hs : isSortedFrom lo2 acc = true) :
    isSortedFrom lo1 acc = true := by
  cases acc with
  | nil => rfl
  | cons hd rest =>
    rcases hd with ⟨k, v⟩
    simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
    exact ⟨Nat.le_trans hle hs.1, hs.2⟩

def lookupKey (acc : List (Nat × Int)) (q : Nat) : Int :=
  match acc with
  | [] => 0
  | (k, v) :: rest => if k == q then v else lookupKey rest q

theorem lookupKey_eq_zero_of_lt {lo q : Nat} {acc : List (Nat × Int)}
    (hs : isSortedFrom lo acc = true) (hlt : q < lo) :
    lookupKey acc q = 0 := by
  induction acc generalizing lo with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [lookupKey]
    have hne : (k == q) = false := by
      cases h : (k == q)
      · rfl
      · have heq : k = q := eq_of_beq h
        omega
    rw [hne]
    exact ih hs.2 (by omega)

def addKeyVal (acc : List (Nat × Int)) (k : Nat) (v : Int) : List (Nat × Int) :=
  if v == 0 then acc
  else
    match acc with
    | [] => [(k, v)]
    | (k', v') :: rest =>
      if k < k' then (k, v) :: (k', v') :: rest
      else if k == k' then
        let s := v' + v
        if s == 0 then rest else (k', s) :: rest
      else (k', v') :: addKeyVal rest k v

theorem isSortedFrom_addKeyVal {lo k : Nat} {v : Int} {acc : List (Nat × Int)}
    (hs : isSortedFrom lo acc = true) (hk : lo ≤ k) :
    isSortedFrom lo (addKeyVal acc k v) = true := by
  induction acc generalizing lo with
  | nil =>
    unfold addKeyVal
    by_cases hv : (v == 0) = true
    · simp [hv, isSortedFrom]
    · simp [hv, isSortedFrom, hk]
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    unfold addKeyVal
    by_cases hv : (v == 0) = true
    · simp [hv, isSortedFrom, hs.1, hs.2]
    · simp only [hv, ↓reduceIte]
      by_cases hlt : k < k'
      · simp only [hlt, ↓reduceIte, isSortedFrom, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hk, ⟨hlt, hs.2⟩⟩
      · simp only [hlt, ↓reduceIte]
        by_cases heq : (k == k') = true
        · simp only [heq, ↓reduceIte]
          by_cases hsum : (v' + v == 0) = true
          · simp only [hsum, ↓reduceIte]
            exact isSortedFrom_mono (by omega) hs.2
          · simp only [hsum, ↓reduceIte, isSortedFrom, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hs.1, hs.2⟩
        · simp only [heq, ↓reduceIte, isSortedFrom, Bool.and_eq_true, decide_eq_true_eq]
          have hgt : k' + 1 ≤ k := by
            have hne : k ≠ k' := by
              intro h
              subst h
              exact heq (beq_self_eq_true k)
            omega
          exact ⟨hs.1, ih hs.2 hgt⟩

theorem lookupKey_addKeyVal {lo k : Nat} {v : Int} {acc : List (Nat × Int)}
    (hs : isSortedFrom lo acc = true) (q : Nat) :
    lookupKey (addKeyVal acc k v) q = (if q == k then v else 0) + lookupKey acc q := by
  induction acc generalizing lo with
  | nil =>
    unfold addKeyVal
    by_cases hv : (v == 0) = true
    · have hv0 : v = 0 := eq_of_beq hv
      subst hv0
      simp [lookupKey]
    · simp only [hv, ↓reduceIte, lookupKey]
      by_cases hEq : q = k
      · subst hEq
        simp
      · have h1 : (k == q) = false := by
          cases h : (k == q)
          · rfl
          · exact absurd (eq_of_beq h).symm hEq
        have h2 : (q == k) = false := by
          cases h : (q == k)
          · rfl
          · exact absurd (eq_of_beq h) hEq
        simp [h1, h2]
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    unfold addKeyVal
    by_cases hv : (v == 0) = true
    · have hv0 : v = 0 := eq_of_beq hv
      subst hv0
      simp
    · simp only [hv, ↓reduceIte]
      by_cases hlt : k < k'
      · simp only [hlt, ↓reduceIte, lookupKey]
        by_cases hEq : q = k
        · subst hEq
          have hne' : (k' == q) = false := by
            cases h : (k' == q)
            · rfl
            · have := eq_of_beq h; omega
          have hrest0 : lookupKey rest q = 0 := lookupKey_eq_zero_of_lt hs.2 (by omega)
          simp [hne', hrest0]
        · have h1 : (k == q) = false := by
            cases h : (k == q)
            · rfl
            · exact absurd (eq_of_beq h).symm hEq
          have h2 : (q == k) = false := by
            cases h : (q == k)
            · rfl
            · exact absurd (eq_of_beq h) hEq
          simp [h1, h2]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : (k == k') = true
        · have hkk : k = k' := eq_of_beq heq
          subst hkk
          simp only [heq, ↓reduceIte]
          by_cases hsum : (v' + v == 0) = true
          · have hsum0 : v' + v = 0 := eq_of_beq hsum
            simp only [hsum, ↓reduceIte]
            by_cases hq : q = k
            · subst hq
              have hrest0 : lookupKey rest q = 0 := lookupKey_eq_zero_of_lt hs.2 (Nat.lt_succ_self q)
              have hkl : lookupKey ((q, v') :: rest) q = v' := by simp [lookupKey]
              simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
              rw [hrest0, hkl]
              omega
            · have h1 : (k == q) = false := by
                cases h : (k == q)
                · rfl
                · exact absurd (eq_of_beq h).symm hq
              have h2 : (q == k) = false := by
                cases h : (q == k)
                · rfl
                · exact absurd (eq_of_beq h) hq
              simp [lookupKey, h1, h2]
          · simp only [hsum, ↓reduceIte, lookupKey]
            by_cases hq : q = k
            · subst hq
              simp only [beq_self_eq_true, ↓reduceIte]
              omega
            · have h1 : (k == q) = false := by
                cases h : (k == q)
                · rfl
                · exact absurd (eq_of_beq h).symm hq
              have h2 : (q == k) = false := by
                cases h : (q == k)
                · rfl
                · exact absurd (eq_of_beq h) hq
              simp [h1, h2]
        · simp only [heq, ↓reduceIte, lookupKey]
          by_cases hq : q = k'
          · subst hq
            have hne : (q == k) = false := by
              cases h : (q == k)
              · rfl
              · exact absurd (eq_of_beq h).symm (fun he => heq (by subst he; exact beq_self_eq_true _))
            simp [hne]
          · have h1 : (k' == q) = false := by
              cases h : (k' == q)
              · rfl
              · exact absurd (eq_of_beq h).symm hq
            simp only [h1, ↓reduceIte]
            exact ih hs.2

/-! ## Slice Accumulation and Exact Key Injectivity -/

theorem pair_key_eq_iff {nB a1 b1 a2 b2 : Nat} (hb1 : b1 < nB) (hb2 : b2 < nB) :
    a1 * nB + b1 = a2 * nB + b2 ↔ a1 = a2 ∧ b1 = b2 := by
  constructor
  · intro h
    have hpos : 0 < nB := by omega
    have hq1 : (a1 * nB + b1) / nB = a1 := by
      rw [Nat.mul_comm a1 nB, Nat.mul_add_div hpos, Nat.div_eq_of_lt hb1, Nat.add_zero]
    have hq2 : (a2 * nB + b2) / nB = a2 := by
      rw [Nat.mul_comm a2 nB, Nat.mul_add_div hpos, Nat.div_eq_of_lt hb2, Nat.add_zero]
    have ha : a1 = a2 := by rw [← hq1, h, hq2]
    subst ha
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def accSparseMul (nB a : Nat) (scale : Int) : SparseVec → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | (b, vb) :: rest, acc =>
    accSparseMul nB a scale rest (addKeyVal acc (a * nB + b) (scale * vb))

theorem isSortedFrom_accSparseMul (nB a : Nat) (scale : Int) (v : SparseVec) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) :
    isSortedFrom 0 (accSparseMul nB a scale v acc) = true := by
  induction v generalizing acc with
  | nil => exact hs
  | cons hd rest ih =>
    rcases hd with ⟨b, vb⟩
    exact ih _ (isSortedFrom_addKeyVal hs (Nat.zero_le _))

theorem lookupKey_accSparseMul (nB a : Nat) (scale : Int) (v : SparseVec) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) (hv : sparseIndicesLt nB v = true)
    (qa qb : Nat) (hqb : qb < nB) :
    lookupKey (accSparseMul nB a scale v acc) (qa * nB + qb) =
      (if a == qa then scale * coeffSparse v qb else 0) + lookupKey acc (qa * nB + qb) := by
  induction v generalizing acc with
  | nil =>
    simp [accSparseMul, coeffSparse]
  | cons hd rest ih =>
    rcases hd with ⟨b, vb⟩
    simp only [sparseIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨hb, hrest⟩
    simp only [accSparseMul, coeffSparse]
    have hs1 : isSortedFrom 0 (addKeyVal acc (a * nB + b) (scale * vb)) = true :=
      isSortedFrom_addKeyVal hs (Nat.zero_le _)
    rw [ih _ hs1 hrest]
    rw [lookupKey_addKeyVal hs (qa * nB + qb)]
    by_cases hA : a = qa
    · subst hA
      have hba : (a == a) = true := beq_self_eq_true a
      simp only [hba, ↓reduceIte, Int.mul_add]
      by_cases hB : b = qb
      · subst hB
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hkb : (a * nB + qb == a * nB + b) = false := by
          cases h : (a * nB + qb == a * nB + b)
          · rfl
          · have heq := (pair_key_eq_iff hqb hb).mp (eq_of_beq h)
            exact absurd heq.2.symm hB
        have hbb : (b == qb) = false := by
          cases h : (b == qb)
          · rfl
          · exact absurd (eq_of_beq h) hB
        simp [hkb, hbb]
    · have hba : (a == qa) = false := by
        cases h : (a == qa)
        · rfl
        · exact absurd (eq_of_beq h) hA
      have hka : (qa * nB + qb == a * nB + b) = false := by
        cases h : (qa * nB + qb == a * nB + b)
        · rfl
        · have heq := (pair_key_eq_iff hqb hb).mp (eq_of_beq h)
          exact absurd heq.1.symm hA
      simp [hba, hka]

def accOuterProd (nB : Nat) (wc : Int) : SparseVec → SparseVec → List (Nat × Int) → List (Nat × Int)
  | [], _, acc => acc
  | (a, ua) :: rest, v, acc =>
    accOuterProd nB wc rest v (accSparseMul nB a (wc * ua) v acc)

theorem isSortedFrom_accOuterProd (nB : Nat) (wc : Int) (u v : SparseVec) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) :
    isSortedFrom 0 (accOuterProd nB wc u v acc) = true := by
  induction u generalizing acc with
  | nil => exact hs
  | cons hd rest ih =>
    rcases hd with ⟨a, ua⟩
    exact ih _ (isSortedFrom_accSparseMul nB a (wc * ua) v acc hs)

theorem lookupKey_accOuterProd (nB : Nat) (wc : Int) (u v : SparseVec) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) (hv : sparseIndicesLt nB v = true)
    (qa qb : Nat) (hqb : qb < nB) :
    lookupKey (accOuterProd nB wc u v acc) (qa * nB + qb) =
      wc * (coeffSparse u qa * coeffSparse v qb) + lookupKey acc (qa * nB + qb) := by
  induction u generalizing acc with
  | nil =>
    simp [accOuterProd, coeffSparse]
  | cons hd rest ih =>
    rcases hd with ⟨a, ua⟩
    simp only [accOuterProd, coeffSparse]
    have hs1 : isSortedFrom 0 (accSparseMul nB a (wc * ua) v acc) = true :=
      isSortedFrom_accSparseMul nB a (wc * ua) v acc hs
    rw [ih _ hs1]
    rw [lookupKey_accSparseMul nB a (wc * ua) v acc hs hv qa qb hqb]
    by_cases hA : a = qa
    · subst hA
      simp only [beq_self_eq_true, ↓reduceIte, Int.add_mul, Int.mul_add, Int.mul_assoc]
      omega
    · have hba : (a == qa) = false := by
        cases h : (a == qa)
        · rfl
        · exact absurd (eq_of_beq h) hA
      simp [hba]

def accTermsSlice (nB c : Nat) : List BilinTerm → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | t :: rest, acc =>
    let wc := coeffSparse t.w c
    if wc == 0 then accTermsSlice nB c rest acc
    else accTermsSlice nB c rest (accOuterProd nB wc t.u t.v acc)

theorem isSortedFrom_accTermsSlice (nB c : Nat) (terms : List BilinTerm) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) :
    isSortedFrom 0 (accTermsSlice nB c terms acc) = true := by
  induction terms generalizing acc with
  | nil => exact hs
  | cons t rest ih =>
    simp only [accTermsSlice]
    by_cases hwc : (coeffSparse t.w c == 0) = true
    · simp only [hwc, ↓reduceIte]
      exact ih acc hs
    · simp only [hwc, ↓reduceIte]
      exact ih _ (isSortedFrom_accOuterProd nB (coeffSparse t.w c) t.u t.v acc hs)

theorem lookupKey_accTermsSlice (nA nB c : Nat) (terms : List BilinTerm) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) (hlt : termsIndicesLt nA nB terms = true)
    (qa qb : Nat) (hqb : qb < nB) :
    lookupKey (accTermsSlice nB c terms acc) (qa * nB + qb) =
      termsCoeff terms qa qb c + lookupKey acc (qa * nB + qb) := by
  induction terms generalizing acc with
  | nil =>
    simp [accTermsSlice, termsCoeff]
  | cons t rest ih =>
    simp only [termsIndicesLt, Bool.and_eq_true] at hlt
    rcases hlt with ⟨⟨_, hv⟩, hrest⟩
    simp only [accTermsSlice, termsCoeff]
    by_cases hwc : (coeffSparse t.w c == 0) = true
    · have hwc0 : coeffSparse t.w c = 0 := eq_of_beq hwc
      simp only [hwc, ↓reduceIte]
      rw [ih acc hs hrest, hwc0]
      simp
    · have hwcF : (coeffSparse t.w c == 0) = false := by
        cases h : (coeffSparse t.w c == 0)
        · rfl
        · exact absurd h hwc
      simp only [hwcF, Bool.false_eq_true, ↓reduceIte]
      have hs1 : isSortedFrom 0 (accOuterProd nB (coeffSparse t.w c) t.u t.v acc) = true :=
        isSortedFrom_accOuterProd nB (coeffSparse t.w c) t.u t.v acc hs
      rw [ih _ hs1 hrest]
      rw [lookupKey_accOuterProd nB (coeffSparse t.w c) t.u t.v acc hs hv qa qb hqb]
      omega

def accTargetSlice (nB c denom : Nat) : List TensorEntry → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | e :: rest, acc =>
    if e.c == c then
      accTargetSlice nB c denom rest (addKeyVal acc (e.a * nB + e.b) (-(Int.ofNat denom * e.coeff)))
    else
      accTargetSlice nB c denom rest acc

theorem isSortedFrom_accTargetSlice (nB c denom : Nat) (entries : List TensorEntry) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) :
    isSortedFrom 0 (accTargetSlice nB c denom entries acc) = true := by
  induction entries generalizing acc with
  | nil => exact hs
  | cons e rest ih =>
    simp only [accTargetSlice]
    by_cases hc : (e.c == c) = true
    · simp only [hc, ↓reduceIte]
      exact ih _ (isSortedFrom_addKeyVal hs (Nat.zero_le _))
    · simp only [hc, ↓reduceIte]
      exact ih acc hs

theorem lookupKey_accTargetSlice (nA nB nC c denom : Nat) (entries : List TensorEntry)
    (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) (hlt : entriesIndicesLt nA nB nC entries = true)
    (qa qb : Nat) (hqb : qb < nB) :
    lookupKey (accTargetSlice nB c denom entries acc) (qa * nB + qb) =
      -(Int.ofNat denom * targetCoeff entries qa qb c) + lookupKey acc (qa * nB + qb) := by
  induction entries generalizing acc with
  | nil =>
    simp [accTargetSlice, targetCoeff]
  | cons e rest ih =>
    simp only [entriesIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hlt
    rcases hlt with ⟨⟨⟨_, hb⟩, _⟩, hrest⟩
    simp only [accTargetSlice, targetCoeff]
    by_cases hc : (e.c == c) = true
    · simp only [hc, ↓reduceIte, Bool.and_true]
      have hs1 : isSortedFrom 0 (addKeyVal acc (e.a * nB + e.b) (-(Int.ofNat denom * e.coeff))) = true :=
        isSortedFrom_addKeyVal hs (Nat.zero_le _)
      rw [ih _ hs1 hrest]
      rw [lookupKey_addKeyVal hs (qa * nB + qb)]
      by_cases hAB : e.a = qa ∧ e.b = qb
      · rcases hAB with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Int.mul_add]
        omega
      · have hkeyf : (qa * nB + qb == e.a * nB + e.b) = false := by
          cases h : (qa * nB + qb == e.a * nB + e.b)
          · rfl
          · have heq := (pair_key_eq_iff hqb hb).mp (eq_of_beq h)
            exact absurd ⟨heq.1.symm, heq.2.symm⟩ hAB
        have habf : (e.a == qa && e.b == qb) = false := by
          cases h : (e.a == qa && e.b == qb)
          · rfl
          · simp only [Bool.and_eq_true] at h
            exact absurd ⟨eq_of_beq h.1, eq_of_beq h.2⟩ hAB
        simp [hkeyf, habf]
    · have hcF : (e.c == c) = false := by
        cases h : (e.c == c)
        · rfl
        · exact absurd h hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      rw [ih acc hs hrest]
      simp

/-! ## Validation, Secondary `add_ops` Accounting, and Executable Checker -/

def sparseValidFrom (lo dim maxAbs : Nat) : SparseVec → Bool
  | [] => true
  | (i, c) :: rest =>
    decide (lo ≤ i) && decide (i < dim) && (c != 0) &&
    decide (c.natAbs ≤ maxAbs) && sparseValidFrom (i + 1) dim maxAbs rest

theorem sparseValidFrom_implies_lt {lo dim maxAbs : Nat} {v : SparseVec}
    (hv : sparseValidFrom lo dim maxAbs v = true) :
    sparseIndicesLt dim v = true := by
  induction v generalizing lo with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨i, c⟩
    simp only [sparseValidFrom, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [sparseIndicesLt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hv.1.1.1.2, ih hv.2⟩

def sparseValid (dim maxAbs : Nat) (v : SparseVec) : Bool :=
  (!v.isEmpty) && sparseValidFrom 0 dim maxAbs v

def termValid (nA nB nC maxAbs : Nat) (t : BilinTerm) : Bool :=
  sparseValid nA maxAbs t.u && sparseValid nB maxAbs t.v && sparseValid nC maxAbs t.w

def allTermsValid (nA nB nC maxAbs : Nat) : List BilinTerm → Bool
  | [] => true
  | t :: rest => termValid nA nB nC maxAbs t && allTermsValid nA nB nC maxAbs rest

theorem allTermsValid_implies_lt {nA nB nC maxAbs : Nat} {terms : List BilinTerm}
    (hv : allTermsValid nA nB nC maxAbs terms = true) :
    termsIndicesLt nA nB terms = true := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    simp only [allTermsValid, termValid, sparseValid, Bool.and_eq_true] at hv
    simp only [termsIndicesLt, Bool.and_eq_true]
    exact ⟨⟨sparseValidFrom_implies_lt hv.1.1.1.2, sparseValidFrom_implies_lt hv.1.1.2.2⟩, ih hv.2⟩

def sparseAddOps (v : SparseVec) : Nat :=
  if v.length == 0 then 0 else v.length - 1

def outputFanin (terms : List BilinTerm) (c : Nat) : Nat :=
  terms.foldl (fun acc t => if coeffSparse t.w c != 0 then acc + 1 else acc) 0

def sumOutputAddOps (terms : List BilinTerm) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let fan := outputFanin terms k
    sumOutputAddOps terms k + (if fan == 0 then 0 else fan - 1)

def totalAddOps (nC : Nat) (terms : List BilinTerm) : Nat :=
  terms.foldl (fun acc t => acc + sparseAddOps t.u + sparseAddOps t.v) 0 +
  sumOutputAddOps terms nC

def checkSlice (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm) (c : Nat) : Bool :=
  let acc0 := accTermsSlice spec.nB c terms []
  let acc1 := accTargetSlice spec.nB c denom spec.entries acc0
  acc1.isEmpty

def checkSlicesList (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm) : List Nat → Bool
  | [] => true
  | c :: rest => checkSlice spec denom terms c && checkSlicesList spec denom terms rest

theorem checkSlicesList_append (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm)
    (l1 l2 : List Nat)
    (h1 : checkSlicesList spec denom terms l1 = true)
    (h2 : checkSlicesList spec denom terms l2 = true) :
    checkSlicesList spec denom terms (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons c rest ih =>
    simp only [List.cons_append, checkSlicesList, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

theorem checkSlicesList_mem {spec : BilinSpec} {denom : Nat} {terms : List BilinTerm}
    {cs : List Nat} {c : Nat}
    (h : checkSlicesList spec denom terms cs = true) (hmem : c ∈ cs) :
    checkSlice spec denom terms c = true := by
  induction cs with
  | nil => cases hmem
  | cons hd rest ih =>
    simp only [checkSlicesList, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl

def checkBilinMeta (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm)
    (expectedRank expectedAddOps : Nat) : Bool :=
  decide (0 < spec.nA) &&
  decide (0 < spec.nB) &&
  decide (0 < spec.nC) &&
  decide (1 ≤ denom) &&
  decide (denom ≤ spec.maxDenom) &&
  entriesIndicesLt spec.nA spec.nB spec.nC spec.entries &&
  allTermsValid spec.nA spec.nB spec.nC spec.maxCoeffAbs terms &&
  (terms.length == expectedRank) &&
  decide (expectedRank ≤ spec.maxRank) &&
  (totalAddOps spec.nC terms == expectedAddOps) &&
  decide (expectedAddOps ≤ spec.maxAddOps)

/-- Complete executable verifier for `BilinearTensor`. -/
def checkBilinearTensor (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm)
    (expectedRank expectedAddOps : Nat) : Bool :=
  checkBilinMeta spec denom terms expectedRank expectedAddOps &&
  checkSlicesList spec denom terms (List.range spec.nC)

theorem checkBilinearTensor_intro (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm)
    (expectedRank expectedAddOps : Nat)
    (hMeta : checkBilinMeta spec denom terms expectedRank expectedAddOps = true)
    (hSlices : checkSlicesList spec denom terms (List.range spec.nC) = true) :
    checkBilinearTensor spec denom terms expectedRank expectedAddOps = true := by
  simp [checkBilinearTensor, hMeta, hSlices]

theorem checkBilinearTensor_false_of_meta_false (spec : BilinSpec) (denom : Nat)
    (terms : List BilinTerm) (expectedRank expectedAddOps : Nat)
    (hMeta : checkBilinMeta spec denom terms expectedRank expectedAddOps = false) :
    checkBilinearTensor spec denom terms expectedRank expectedAddOps = false := by
  simp [checkBilinearTensor, hMeta]

theorem checkSlice_sound (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm) (c : Nat)
    (hTerms : termsIndicesLt spec.nA spec.nB terms = true)
    (hEntries : entriesIndicesLt spec.nA spec.nB spec.nC spec.entries = true)
    (hSlice : checkSlice spec denom terms c = true) :
    ∀ a b, a < spec.nA → b < spec.nB →
      termsCoeff terms a b c = Int.ofNat denom * targetCoeff spec.entries a b c := by
  intro a b _ hb
  unfold checkSlice at hSlice
  have hEmpty :
      accTargetSlice spec.nB c denom spec.entries (accTermsSlice spec.nB c terms []) = [] := by
    cases hacc : accTargetSlice spec.nB c denom spec.entries (accTermsSlice spec.nB c terms []) with
    | nil => rfl
    | cons _ _ => simp [hacc] at hSlice
  have hs0 : isSortedFrom 0 ([] : List (Nat × Int)) = true := rfl
  have hs1 : isSortedFrom 0 (accTermsSlice spec.nB c terms []) = true :=
    isSortedFrom_accTermsSlice spec.nB c terms [] hs0
  have hlook := lookupKey_accTargetSlice spec.nA spec.nB spec.nC c denom spec.entries
    (accTermsSlice spec.nB c terms []) hs1 hEntries a b hb
  rw [hEmpty] at hlook
  rw [lookupKey_accTermsSlice spec.nA spec.nB c terms [] hs0 hTerms a b hb] at hlook
  simp only [lookupKey] at hlook
  omega

/--
Main soundness theorem for `BilinearTensor`:
If `checkBilinearTensor spec denom terms expectedRank expectedAddOps = true`, then:
- `1 ≤ denom ≤ spec.maxDenom`
- exact rank `terms.length = expectedRank ≤ spec.maxRank`
- exact linear-addition accounting `totalAddOps spec.nC terms = expectedAddOps ≤ spec.maxAddOps`
- for ALL integer inputs `xA, xB : Nat → Int` and EVERY output `c < spec.nC`,
  `evalBilinTerms terms xA xB c = Int.ofNat denom * evalTensorSpec spec.entries xA xB c`.
-/
theorem checkBilinearTensor_sound
    (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm)
    (expectedRank expectedAddOps : Nat)
    (h : checkBilinearTensor spec denom terms expectedRank expectedAddOps = true) :
    1 ≤ denom ∧
    denom ≤ spec.maxDenom ∧
    terms.length = expectedRank ∧
    expectedRank ≤ spec.maxRank ∧
    totalAddOps spec.nC terms = expectedAddOps ∧
    expectedAddOps ≤ spec.maxAddOps ∧
    (∀ (xA xB : Nat → Int) (c : Nat), c < spec.nC →
      evalBilinTerms terms xA xB c = Int.ofNat denom * evalTensorSpec spec.entries xA xB c) := by
  simp only [checkBilinearTensor, checkBilinMeta, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hD1⟩, hDmax⟩, hEnt⟩, hTval⟩, hRank⟩, hRankLe⟩, hAdd⟩, hAddLe⟩, hSlices⟩
  refine ⟨hD1, hDmax, hRank, hRankLe, hAdd, hAddLe, ?_⟩
  have hTlt : termsIndicesLt spec.nA spec.nB terms = true := allTermsValid_implies_lt hTval
  intro xA xB c hc
  have hmem : c ∈ List.range spec.nC := List.mem_range.mpr hc
  have hSc : checkSlice spec denom terms c = true := checkSlicesList_mem hSlices hmem
  have hCoeff := checkSlice_sound spec denom terms c hTlt hEnt hSc
  rw [evalBilinTerms_eq_finSum spec.nA spec.nB terms xA xB c hTlt]
  rw [evalTensorSpec_eq_finSum spec.nA spec.nB spec.nC spec.entries xA xB c hEnt]
  rw [← finSum_mul_left spec.nA (Int.ofNat denom)]
  apply finSum_congr
  intro a ha
  rw [← finSum_mul_left spec.nB (Int.ofNat denom)]
  apply finSum_congr
  intro b hb
  rw [hCoeff a b ha hb, Int.mul_assoc]

/-! ## Row-Wise Filtered Sparse Accumulator & Exact Slice Composition

Verifies each output slice `c` row-by-row over `a ∈ [0, nA)` with pre-filtered
term/entry lists so each sorted accumulator has length at most `nB` (instead of
`nA * nB`). Bridges directly back to `checkSlice` and `checkBilinearTensor`
via `checkSlice_of_checkSliceFast` and `checkBilinearTensor_of_fast`, keeping
`checkBilinearTensor_sound` unchanged as the single master theorem.
-/

def allNonZero : List (Nat × Int) → Bool
  | [] => true
  | (_, v) :: rest => (v != 0) && allNonZero rest

def allKeysLt (bound : Nat) : List (Nat × Int) → Bool
  | [] => true
  | (k, _) :: rest => decide (k < bound) && allKeysLt bound rest

theorem allNonZero_addKeyVal {acc : List (Nat × Int)} {k : Nat} {v : Int}
    (hnz : allNonZero acc = true) :
    allNonZero (addKeyVal acc k v) = true := by
  induction acc with
  | nil =>
    unfold addKeyVal
    by_cases hv : (v == 0) = true
    · simp [hv, allNonZero]
    · have hne : (v != 0) = true := by
        cases h : (v == 0)
        · simp [bne, h]
        · exact absurd h hv
      simp [hv, allNonZero, hne]
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [allNonZero, Bool.and_eq_true] at hnz
    unfold addKeyVal
    by_cases hv : (v == 0) = true
    · simp [hv, allNonZero, hnz.1, hnz.2]
    · simp only [hv, ↓reduceIte]
      by_cases hlt : k < k'
      · have hne : (v != 0) = true := by
          cases h : (v == 0)
          · simp [bne, h]
          · exact absurd h hv
        simp [hlt, allNonZero, hne, hnz.1, hnz.2]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : (k == k') = true
        · simp only [heq, ↓reduceIte]
          by_cases hsum : (v' + v == 0) = true
          · simp [hsum, hnz.2]
          · have hne : (v' + v != 0) = true := by
              cases h : (v' + v == 0)
              · simp [bne, h]
              · exact absurd h hsum
            simp [hsum, allNonZero, hne, hnz.2]
        · simp only [heq, ↓reduceIte, allNonZero, Bool.and_eq_true]
          exact ⟨hnz.1, ih hnz.2⟩

theorem allKeysLt_addKeyVal {bound k : Nat} {v : Int} {acc : List (Nat × Int)}
    (hkl : allKeysLt bound acc = true) (hk : k < bound) :
    allKeysLt bound (addKeyVal acc k v) = true := by
  induction acc with
  | nil =>
    unfold addKeyVal
    by_cases hv : (v == 0) = true
    · simp [hv, allKeysLt]
    · simp [hv, allKeysLt, hk]
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [allKeysLt, Bool.and_eq_true, decide_eq_true_eq] at hkl
    unfold addKeyVal
    by_cases hv : (v == 0) = true
    · simp [hv, allKeysLt, hkl.1, hkl.2]
    · simp only [hv, ↓reduceIte]
      by_cases hlt : k < k'
      · simp [hlt, allKeysLt, hk, hkl.1, hkl.2]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : (k == k') = true
        · simp only [heq, ↓reduceIte]
          by_cases hsum : (v' + v == 0) = true
          · simp [hsum, hkl.2]
          · simp [hsum, allKeysLt, hkl.1, hkl.2]
        · simp only [heq, ↓reduceIte, allKeysLt, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hkl.1, ih hkl.2⟩

theorem allNonZero_accSparseMul (nB a : Nat) (scale : Int) (v : SparseVec) (acc : List (Nat × Int))
    (hnz : allNonZero acc = true) :
    allNonZero (accSparseMul nB a scale v acc) = true := by
  induction v generalizing acc with
  | nil => exact hnz
  | cons hd rest ih =>
    rcases hd with ⟨b, vb⟩
    exact ih _ (allNonZero_addKeyVal hnz)

theorem allKeysLt_accSparseMul (nA nB a : Nat) (scale : Int) (v : SparseVec) (acc : List (Nat × Int))
    (ha : a < nA) (hv : sparseIndicesLt nB v = true)
    (hkl : allKeysLt (nA * nB) acc = true) :
    allKeysLt (nA * nB) (accSparseMul nB a scale v acc) = true := by
  induction v generalizing acc with
  | nil => exact hkl
  | cons hd rest ih =>
    rcases hd with ⟨b, vb⟩
    simp only [sparseIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hkey : a * nB + b < nA * nB := by
      have h1 : a + 1 ≤ nA := ha
      have h2 : (a + 1) * nB ≤ nA * nB := Nat.mul_le_mul_right nB h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    exact ih _ hv.2 (allKeysLt_addKeyVal hkl hkey)

theorem allNonZero_accOuterProd (nB : Nat) (wc : Int) (u v : SparseVec) (acc : List (Nat × Int))
    (hnz : allNonZero acc = true) :
    allNonZero (accOuterProd nB wc u v acc) = true := by
  induction u generalizing acc with
  | nil => exact hnz
  | cons hd rest ih =>
    rcases hd with ⟨a, ua⟩
    exact ih _ (allNonZero_accSparseMul nB a (wc * ua) v acc hnz)

theorem allKeysLt_accOuterProd (nA nB : Nat) (wc : Int) (u v : SparseVec) (acc : List (Nat × Int))
    (hu : sparseIndicesLt nA u = true) (hv : sparseIndicesLt nB v = true)
    (hkl : allKeysLt (nA * nB) acc = true) :
    allKeysLt (nA * nB) (accOuterProd nB wc u v acc) = true := by
  induction u generalizing acc with
  | nil => exact hkl
  | cons hd rest ih =>
    rcases hd with ⟨a, ua⟩
    simp only [sparseIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hu
    exact ih _ hu.2 (allKeysLt_accSparseMul nA nB a (wc * ua) v acc hu.1 hv hkl)

theorem allNonZero_accTermsSlice (nB c : Nat) (terms : List BilinTerm) (acc : List (Nat × Int))
    (hnz : allNonZero acc = true) :
    allNonZero (accTermsSlice nB c terms acc) = true := by
  induction terms generalizing acc with
  | nil => exact hnz
  | cons t rest ih =>
    simp only [accTermsSlice]
    by_cases hwc : (coeffSparse t.w c == 0) = true
    · simp only [hwc, ↓reduceIte]
      exact ih acc hnz
    · simp only [hwc, ↓reduceIte]
      exact ih _ (allNonZero_accOuterProd nB (coeffSparse t.w c) t.u t.v acc hnz)

theorem allKeysLt_accTermsSlice (nA nB c : Nat) (terms : List BilinTerm) (acc : List (Nat × Int))
    (hlt : termsIndicesLt nA nB terms = true)
    (hkl : allKeysLt (nA * nB) acc = true) :
    allKeysLt (nA * nB) (accTermsSlice nB c terms acc) = true := by
  induction terms generalizing acc with
  | nil => exact hkl
  | cons t rest ih =>
    simp only [termsIndicesLt, Bool.and_eq_true] at hlt
    rcases hlt with ⟨⟨hu, hv⟩, hrest⟩
    simp only [accTermsSlice]
    by_cases hwc : (coeffSparse t.w c == 0) = true
    · simp only [hwc, ↓reduceIte]
      exact ih acc hrest hkl
    · simp only [hwc, ↓reduceIte]
      exact ih _ hrest (allKeysLt_accOuterProd nA nB (coeffSparse t.w c) t.u t.v acc hu hv hkl)

theorem allNonZero_accTargetSlice (nB c denom : Nat) (entries : List TensorEntry) (acc : List (Nat × Int))
    (hnz : allNonZero acc = true) :
    allNonZero (accTargetSlice nB c denom entries acc) = true := by
  induction entries generalizing acc with
  | nil => exact hnz
  | cons e rest ih =>
    simp only [accTargetSlice]
    by_cases hc : (e.c == c) = true
    · simp only [hc, ↓reduceIte]
      exact ih _ (allNonZero_addKeyVal hnz)
    · simp only [hc, ↓reduceIte]
      exact ih acc hnz

theorem allKeysLt_accTargetSlice (nA nB nC c denom : Nat) (entries : List TensorEntry)
    (acc : List (Nat × Int))
    (hlt : entriesIndicesLt nA nB nC entries = true)
    (hkl : allKeysLt (nA * nB) acc = true) :
    allKeysLt (nA * nB) (accTargetSlice nB c denom entries acc) = true := by
  induction entries generalizing acc with
  | nil => exact hkl
  | cons e rest ih =>
    simp only [entriesIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hlt
    rcases hlt with ⟨⟨⟨ha, hb⟩, _⟩, hrest⟩
    simp only [accTargetSlice]
    by_cases hc : (e.c == c) = true
    · simp only [hc, ↓reduceIte]
      have hkey : e.a * nB + e.b < nA * nB := by
        have h1 : e.a + 1 ≤ nA := ha
        have h2 : (e.a + 1) * nB ≤ nA * nB := Nat.mul_le_mul_right nB h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      exact ih _ hrest (allKeysLt_addKeyVal hkl hkey)
    · simp only [hc, ↓reduceIte]
      exact ih acc hrest hkl

theorem eq_nil_of_lookup_zero_pairs {nA nB : Nat} {acc : List (Nat × Int)}
    (hpos : 0 < nB)
    (hnz : allNonZero acc = true)
    (hkl : allKeysLt (nA * nB) acc = true)
    (hz : ∀ a b, a < nA → b < nB → lookupKey acc (a * nB + b) = 0) :
    acc = [] := by
  cases acc with
  | nil => rfl
  | cons hd rest =>
    rcases hd with ⟨k, v⟩
    simp only [allNonZero, allKeysLt, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hnz hkl
    have ha : k / nB < nA := by
      have hk' : k < nB * nA := by rw [Nat.mul_comm]; exact hkl.1
      exact Nat.div_lt_of_lt_mul hk'
    have hb : k % nB < nB := Nat.mod_lt k hpos
    have heq : (k / nB) * nB + k % nB = k := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have h0 := hz (k / nB) (k % nB) ha hb
    rw [heq] at h0
    simp only [lookupKey, beq_self_eq_true, ↓reduceIte] at h0
    exact absurd h0 hnz.1

theorem eq_nil_of_lookup_zero_bound {bound : Nat} {acc : List (Nat × Int)}
    (hnz : allNonZero acc = true)
    (hkl : allKeysLt bound acc = true)
    (hz : ∀ b, b < bound → lookupKey acc b = 0) :
    acc = [] := by
  cases acc with
  | nil => rfl
  | cons hd rest =>
    rcases hd with ⟨k, v⟩
    simp only [allNonZero, allKeysLt, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hnz hkl
    have h0 := hz k hkl.1
    simp only [lookupKey, beq_self_eq_true, ↓reduceIte] at h0
    exact absurd h0 hnz.1

abbrev SliceTerm := Int × SparseVec × SparseVec
abbrev SliceEntry := Nat × Nat × Int

def filterSliceTerms (c : Nat) : List BilinTerm → List SliceTerm
  | [] => []
  | t :: rest =>
    let wc := coeffSparse t.w c
    if wc == 0 then filterSliceTerms c rest
    else (wc, t.u, t.v) :: filterSliceTerms c rest

def sliceTermsCoeff (ft : List SliceTerm) (a b : Nat) : Int :=
  match ft with
  | [] => 0
  | (wc, u, v) :: rest =>
    wc * (coeffSparse u a * coeffSparse v b) + sliceTermsCoeff rest a b

theorem sliceTermsCoeff_filter (c : Nat) (terms : List BilinTerm) (a b : Nat) :
    sliceTermsCoeff (filterSliceTerms c terms) a b = termsCoeff terms a b c := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    simp only [filterSliceTerms, termsCoeff]
    by_cases hwc : (coeffSparse t.w c == 0) = true
    · have h0 : coeffSparse t.w c = 0 := eq_of_beq hwc
      simp only [hwc, ↓reduceIte, h0, Int.zero_mul, Int.zero_add]
      exact ih
    · simp only [hwc, ↓reduceIte, sliceTermsCoeff]
      rw [ih]

def sliceTermsIndicesLt (nB : Nat) : List SliceTerm → Bool
  | [] => true
  | (_, _, v) :: rest => sparseIndicesLt nB v && sliceTermsIndicesLt nB rest

theorem sliceTermsIndicesLt_filter {nA nB c : Nat} {terms : List BilinTerm}
    (hlt : termsIndicesLt nA nB terms = true) :
    sliceTermsIndicesLt nB (filterSliceTerms c terms) = true := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    simp only [termsIndicesLt, Bool.and_eq_true] at hlt
    simp only [filterSliceTerms]
    by_cases hwc : (coeffSparse t.w c == 0) = true
    · simp only [hwc, ↓reduceIte]
      exact ih hlt.2
    · simp only [hwc, ↓reduceIte, sliceTermsIndicesLt, Bool.and_eq_true]
      exact ⟨hlt.1.2, ih hlt.2⟩

def filterSliceEntries (c : Nat) : List TensorEntry → List SliceEntry
  | [] => []
  | e :: rest =>
    if e.c == c then (e.a, e.b, e.coeff) :: filterSliceEntries c rest
    else filterSliceEntries c rest

def sliceEntriesCoeff (fe : List SliceEntry) (a b : Nat) : Int :=
  match fe with
  | [] => 0
  | (ea, eb, coeff) :: rest =>
    (if ea == a && eb == b then coeff else 0) + sliceEntriesCoeff rest a b

theorem sliceEntriesCoeff_filter (c : Nat) (entries : List TensorEntry) (a b : Nat) :
    sliceEntriesCoeff (filterSliceEntries c entries) a b = targetCoeff entries a b c := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    simp only [filterSliceEntries, targetCoeff]
    by_cases hc : (e.c == c) = true
    · simp only [hc, ↓reduceIte, Bool.and_true, sliceEntriesCoeff]
      rw [ih]
    · have hcf : (e.c == c) = false := by
        cases h : (e.c == c)
        · rfl
        · exact absurd h hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Int.zero_add]
      exact ih

def sliceEntriesIndicesLt (nB : Nat) : List SliceEntry → Bool
  | [] => true
  | (_, eb, _) :: rest => decide (eb < nB) && sliceEntriesIndicesLt nB rest

theorem sliceEntriesIndicesLt_filter {nA nB nC c : Nat} {entries : List TensorEntry}
    (hlt : entriesIndicesLt nA nB nC entries = true) :
    sliceEntriesIndicesLt nB (filterSliceEntries c entries) = true := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    simp only [entriesIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hlt
    simp only [filterSliceEntries]
    by_cases hc : (e.c == c) = true
    · simp only [hc, ↓reduceIte, sliceEntriesIndicesLt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt.1.1.2, ih hlt.2⟩
    · simp only [hc, ↓reduceIte]
      exact ih hlt.2

def accRowVec (scale : Int) : SparseVec → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | (b, vb) :: rest, acc =>
    accRowVec scale rest (addKeyVal acc b (scale * vb))

theorem isSortedFrom_accRowVec (scale : Int) (v : SparseVec) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) :
    isSortedFrom 0 (accRowVec scale v acc) = true := by
  induction v generalizing acc with
  | nil => exact hs
  | cons hd rest ih =>
    rcases hd with ⟨b, vb⟩
    exact ih _ (isSortedFrom_addKeyVal hs (Nat.zero_le _))

theorem allNonZero_accRowVec (scale : Int) (v : SparseVec) (acc : List (Nat × Int))
    (hnz : allNonZero acc = true) :
    allNonZero (accRowVec scale v acc) = true := by
  induction v generalizing acc with
  | nil => exact hnz
  | cons hd rest ih =>
    rcases hd with ⟨b, vb⟩
    exact ih _ (allNonZero_addKeyVal hnz)

theorem allKeysLt_accRowVec (nB : Nat) (scale : Int) (v : SparseVec) (acc : List (Nat × Int))
    (hv : sparseIndicesLt nB v = true) (hkl : allKeysLt nB acc = true) :
    allKeysLt nB (accRowVec scale v acc) = true := by
  induction v generalizing acc with
  | nil => exact hkl
  | cons hd rest ih =>
    rcases hd with ⟨b, vb⟩
    simp only [sparseIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ih _ hv.2 (allKeysLt_addKeyVal hkl hv.1)

theorem lookupKey_accRowVec (scale : Int) (v : SparseVec) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) (qb : Nat) :
    lookupKey (accRowVec scale v acc) qb = scale * coeffSparse v qb + lookupKey acc qb := by
  induction v generalizing acc with
  | nil => simp [accRowVec, coeffSparse]
  | cons hd rest ih =>
    rcases hd with ⟨b, vb⟩
    simp only [accRowVec, coeffSparse]
    have hs1 : isSortedFrom 0 (addKeyVal acc b (scale * vb)) = true :=
      isSortedFrom_addKeyVal hs (Nat.zero_le _)
    rw [ih _ hs1, lookupKey_addKeyVal hs qb]
    by_cases hB : b = qb
    · subst hB
      simp only [beq_self_eq_true, ↓reduceIte, Int.mul_add]
      omega
    · have h1 : (qb == b) = false := by
        cases h : (qb == b)
        · rfl
        · exact absurd (eq_of_beq h).symm hB
      have h2 : (b == qb) = false := by
        cases h : (b == qb)
        · rfl
        · exact absurd (eq_of_beq h) hB
      simp [h1, h2]

def accSliceRowTerms (a : Nat) : List SliceTerm → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | (wc, u, v) :: rest, acc =>
    let ua := coeffSparse u a
    if ua == 0 then accSliceRowTerms a rest acc
    else accSliceRowTerms a rest (accRowVec (wc * ua) v acc)

theorem isSortedFrom_accSliceRowTerms (a : Nat) (ft : List SliceTerm) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) :
    isSortedFrom 0 (accSliceRowTerms a ft acc) = true := by
  induction ft generalizing acc with
  | nil => exact hs
  | cons hd rest ih =>
    rcases hd with ⟨wc, u, v⟩
    simp only [accSliceRowTerms]
    by_cases hua : (coeffSparse u a == 0) = true
    · simp only [hua, ↓reduceIte]
      exact ih acc hs
    · simp only [hua, ↓reduceIte]
      exact ih _ (isSortedFrom_accRowVec (wc * coeffSparse u a) v acc hs)

theorem allNonZero_accSliceRowTerms (a : Nat) (ft : List SliceTerm) (acc : List (Nat × Int))
    (hnz : allNonZero acc = true) :
    allNonZero (accSliceRowTerms a ft acc) = true := by
  induction ft generalizing acc with
  | nil => exact hnz
  | cons hd rest ih =>
    rcases hd with ⟨wc, u, v⟩
    simp only [accSliceRowTerms]
    by_cases hua : (coeffSparse u a == 0) = true
    · simp only [hua, ↓reduceIte]
      exact ih acc hnz
    · simp only [hua, ↓reduceIte]
      exact ih _ (allNonZero_accRowVec (wc * coeffSparse u a) v acc hnz)

theorem allKeysLt_accSliceRowTerms (nB a : Nat) (ft : List SliceTerm) (acc : List (Nat × Int))
    (hft : sliceTermsIndicesLt nB ft = true) (hkl : allKeysLt nB acc = true) :
    allKeysLt nB (accSliceRowTerms a ft acc) = true := by
  induction ft generalizing acc with
  | nil => exact hkl
  | cons hd rest ih =>
    rcases hd with ⟨wc, u, v⟩
    simp only [sliceTermsIndicesLt, Bool.and_eq_true] at hft
    simp only [accSliceRowTerms]
    by_cases hua : (coeffSparse u a == 0) = true
    · simp only [hua, ↓reduceIte]
      exact ih acc hft.2 hkl
    · simp only [hua, ↓reduceIte]
      exact ih _ hft.2 (allKeysLt_accRowVec nB (wc * coeffSparse u a) v acc hft.1 hkl)

theorem lookupKey_accSliceRowTerms (a : Nat) (ft : List SliceTerm) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) (qb : Nat) :
    lookupKey (accSliceRowTerms a ft acc) qb = sliceTermsCoeff ft a qb + lookupKey acc qb := by
  induction ft generalizing acc with
  | nil => simp [accSliceRowTerms, sliceTermsCoeff]
  | cons hd rest ih =>
    rcases hd with ⟨wc, u, v⟩
    simp only [accSliceRowTerms, sliceTermsCoeff]
    by_cases hua : (coeffSparse u a == 0) = true
    · have h0 : coeffSparse u a = 0 := eq_of_beq hua
      simp only [hua, ↓reduceIte, h0, Int.zero_mul, Int.mul_zero, Int.zero_add]
      exact ih acc hs
    · have huaf : (coeffSparse u a == 0) = false := by
        cases h : (coeffSparse u a == 0)
        · rfl
        · exact absurd h hua
      simp only [huaf, Bool.false_eq_true, ↓reduceIte]
      have hs1 : isSortedFrom 0 (accRowVec (wc * coeffSparse u a) v acc) = true :=
        isSortedFrom_accRowVec (wc * coeffSparse u a) v acc hs
      rw [ih _ hs1, lookupKey_accRowVec (wc * coeffSparse u a) v acc hs qb]
      rw [Int.mul_assoc]
      omega

def accSliceRowEntries (a denom : Nat) : List SliceEntry → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | (ea, eb, coeff) :: rest, acc =>
    if ea == a then
      accSliceRowEntries a denom rest (addKeyVal acc eb (-(Int.ofNat denom * coeff)))
    else
      accSliceRowEntries a denom rest acc

theorem isSortedFrom_accSliceRowEntries (a denom : Nat) (fe : List SliceEntry) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) :
    isSortedFrom 0 (accSliceRowEntries a denom fe acc) = true := by
  induction fe generalizing acc with
  | nil => exact hs
  | cons hd rest ih =>
    rcases hd with ⟨ea, eb, coeff⟩
    simp only [accSliceRowEntries]
    by_cases ha : (ea == a) = true
    · simp only [ha, ↓reduceIte]
      exact ih _ (isSortedFrom_addKeyVal hs (Nat.zero_le _))
    · simp only [ha, ↓reduceIte]
      exact ih acc hs

theorem allNonZero_accSliceRowEntries (a denom : Nat) (fe : List SliceEntry) (acc : List (Nat × Int))
    (hnz : allNonZero acc = true) :
    allNonZero (accSliceRowEntries a denom fe acc) = true := by
  induction fe generalizing acc with
  | nil => exact hnz
  | cons hd rest ih =>
    rcases hd with ⟨ea, eb, coeff⟩
    simp only [accSliceRowEntries]
    by_cases ha : (ea == a) = true
    · simp only [ha, ↓reduceIte]
      exact ih _ (allNonZero_addKeyVal hnz)
    · simp only [ha, ↓reduceIte]
      exact ih acc hnz

theorem allKeysLt_accSliceRowEntries (nB a denom : Nat) (fe : List SliceEntry) (acc : List (Nat × Int))
    (hfe : sliceEntriesIndicesLt nB fe = true) (hkl : allKeysLt nB acc = true) :
    allKeysLt nB (accSliceRowEntries a denom fe acc) = true := by
  induction fe generalizing acc with
  | nil => exact hkl
  | cons hd rest ih =>
    rcases hd with ⟨ea, eb, coeff⟩
    simp only [sliceEntriesIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hfe
    simp only [accSliceRowEntries]
    by_cases ha : (ea == a) = true
    · simp only [ha, ↓reduceIte]
      exact ih _ hfe.2 (allKeysLt_addKeyVal hkl hfe.1)
    · simp only [ha, ↓reduceIte]
      exact ih acc hfe.2 hkl

theorem lookupKey_accSliceRowEntries (a denom : Nat) (fe : List SliceEntry) (acc : List (Nat × Int))
    (hs : isSortedFrom 0 acc = true) (qb : Nat) :
    lookupKey (accSliceRowEntries a denom fe acc) qb =
      -(Int.ofNat denom * sliceEntriesCoeff fe a qb) + lookupKey acc qb := by
  induction fe generalizing acc with
  | nil => simp [accSliceRowEntries, sliceEntriesCoeff]
  | cons hd rest ih =>
    rcases hd with ⟨ea, eb, coeff⟩
    simp only [accSliceRowEntries, sliceEntriesCoeff]
    by_cases ha : (ea == a) = true
    · simp only [ha, ↓reduceIte, Bool.true_and]
      have hs1 : isSortedFrom 0 (addKeyVal acc eb (-(Int.ofNat denom * coeff))) = true :=
        isSortedFrom_addKeyVal hs (Nat.zero_le _)
      rw [ih _ hs1, lookupKey_addKeyVal hs qb]
      by_cases hB : eb = qb
      · subst hB
        simp only [beq_self_eq_true, ↓reduceIte, Int.mul_add]
        omega
      · have h1 : (qb == eb) = false := by
          cases h : (qb == eb)
          · rfl
          · exact absurd (eq_of_beq h).symm hB
        have h2 : (eb == qb) = false := by
          cases h : (eb == qb)
          · rfl
          · exact absurd (eq_of_beq h) hB
        simp [h1, h2]
    · have haf : (ea == a) = false := by
        cases h : (ea == a)
        · rfl
        · exact absurd h ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Int.zero_add]
      exact ih acc hs

def checkRowFast (fe : List SliceEntry) (ft : List SliceTerm) (denom a : Nat) : Bool :=
  (accSliceRowEntries a denom fe (accSliceRowTerms a ft [])).isEmpty

def checkRowsList (fe : List SliceEntry) (ft : List SliceTerm) (denom : Nat) : List Nat → Bool
  | [] => true
  | a :: rest => checkRowFast fe ft denom a && checkRowsList fe ft denom rest

theorem checkRowsList_mem {fe : List SliceEntry} {ft : List SliceTerm} {denom : Nat}
    {as : List Nat} {a : Nat}
    (h : checkRowsList fe ft denom as = true) (hmem : a ∈ as) :
    checkRowFast fe ft denom a = true := by
  induction as with
  | nil => cases hmem
  | cons hd rest ih =>
    simp only [checkRowsList, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl

theorem checkRowFast_sound (fe : List SliceEntry) (ft : List SliceTerm) (denom a : Nat)
    (hRow : checkRowFast fe ft denom a = true) :
    ∀ b, sliceTermsCoeff ft a b = Int.ofNat denom * sliceEntriesCoeff fe a b := by
  intro b
  unfold checkRowFast at hRow
  have hEmpty : accSliceRowEntries a denom fe (accSliceRowTerms a ft []) = [] := by
    cases hacc : accSliceRowEntries a denom fe (accSliceRowTerms a ft []) with
    | nil => rfl
    | cons _ _ => simp [hacc] at hRow
  have hs0 : isSortedFrom 0 ([] : List (Nat × Int)) = true := rfl
  have hs1 : isSortedFrom 0 (accSliceRowTerms a ft []) = true :=
    isSortedFrom_accSliceRowTerms a ft [] hs0
  have hlook := lookupKey_accSliceRowEntries a denom fe (accSliceRowTerms a ft []) hs1 b
  rw [hEmpty, lookupKey_accSliceRowTerms a ft [] hs0 b] at hlook
  simp only [lookupKey] at hlook
  omega

/-- Row-wise filtered slice checker; keeps each accumulator bounded by `nB`. -/
def checkSliceFast (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm) (c : Nat) : Bool :=
  let ft := filterSliceTerms c terms
  let fe := filterSliceEntries c spec.entries
  checkRowsList fe ft denom (List.range spec.nA)

def checkSlicesFastList (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm) : List Nat → Bool
  | [] => true
  | c :: rest => checkSliceFast spec denom terms c && checkSlicesFastList spec denom terms rest

theorem checkSlicesFastList_append (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm)
    (l1 l2 : List Nat)
    (h1 : checkSlicesFastList spec denom terms l1 = true)
    (h2 : checkSlicesFastList spec denom terms l2 = true) :
    checkSlicesFastList spec denom terms (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons c rest ih =>
    simp only [List.cons_append, checkSlicesFastList, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

theorem checkSlicesFastList_mem {spec : BilinSpec} {denom : Nat} {terms : List BilinTerm}
    {cs : List Nat} {c : Nat}
    (h : checkSlicesFastList spec denom terms cs = true) (hmem : c ∈ cs) :
    checkSliceFast spec denom terms c = true := by
  induction cs with
  | nil => cases hmem
  | cons hd rest ih =>
    simp only [checkSlicesFastList, Bool.and_eq_true] at h
    cases hmem with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl

theorem checkSliceFast_sound (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm) (c : Nat)
    (hFast : checkSliceFast spec denom terms c = true) :
    ∀ a b, a < spec.nA → b < spec.nB →
      termsCoeff terms a b c = Int.ofNat denom * targetCoeff spec.entries a b c := by
  intro a b ha _
  unfold checkSliceFast at hFast
  have hRow : checkRowFast (filterSliceEntries c spec.entries) (filterSliceTerms c terms) denom a = true :=
    checkRowsList_mem hFast (List.mem_range.mpr ha)
  have hEq := checkRowFast_sound _ _ denom a hRow b
  rw [sliceTermsCoeff_filter, sliceEntriesCoeff_filter] at hEq
  exact hEq

theorem checkSlice_of_checkSliceFast (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm) (c : Nat)
    (hBpos : 0 < spec.nB)
    (hTerms : termsIndicesLt spec.nA spec.nB terms = true)
    (hEntries : entriesIndicesLt spec.nA spec.nB spec.nC spec.entries = true)
    (hFast : checkSliceFast spec denom terms c = true) :
    checkSlice spec denom terms c = true := by
  have hCoeff := checkSliceFast_sound spec denom terms c hFast
  unfold checkSlice
  have hs0 : isSortedFrom 0 ([] : List (Nat × Int)) = true := rfl
  have hnz0 : allNonZero ([] : List (Nat × Int)) = true := rfl
  have hkl0 : allKeysLt (spec.nA * spec.nB) ([] : List (Nat × Int)) = true := rfl
  have hs1 : isSortedFrom 0 (accTermsSlice spec.nB c terms []) = true :=
    isSortedFrom_accTermsSlice spec.nB c terms [] hs0
  have hnz1 : allNonZero (accTermsSlice spec.nB c terms []) = true :=
    allNonZero_accTermsSlice spec.nB c terms [] hnz0
  have hkl1 : allKeysLt (spec.nA * spec.nB) (accTermsSlice spec.nB c terms []) = true :=
    allKeysLt_accTermsSlice spec.nA spec.nB c terms [] hTerms hkl0
  have hnz2 : allNonZero (accTargetSlice spec.nB c denom spec.entries (accTermsSlice spec.nB c terms [])) = true :=
    allNonZero_accTargetSlice spec.nB c denom spec.entries _ hnz1
  have hkl2 : allKeysLt (spec.nA * spec.nB) (accTargetSlice spec.nB c denom spec.entries (accTermsSlice spec.nB c terms [])) = true :=
    allKeysLt_accTargetSlice spec.nA spec.nB spec.nC c denom spec.entries _ hEntries hkl1
  have hEmpty := eq_nil_of_lookup_zero_pairs hBpos hnz2 hkl2 (fun a b ha hb => by
    rw [lookupKey_accTargetSlice spec.nA spec.nB spec.nC c denom spec.entries _ hs1 hEntries a b hb]
    rw [lookupKey_accTermsSlice spec.nA spec.nB c terms [] hs0 hTerms a b hb]
    simp only [lookupKey]
    have hEq := hCoeff a b ha hb
    omega)
  dsimp only
  rw [hEmpty]
  rfl

theorem checkSliceFast_of_checkSlice (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm) (c : Nat)
    (hTerms : termsIndicesLt spec.nA spec.nB terms = true)
    (hEntries : entriesIndicesLt spec.nA spec.nB spec.nC spec.entries = true)
    (hSlice : checkSlice spec denom terms c = true) :
    checkSliceFast spec denom terms c = true := by
  have hCoeff := checkSlice_sound spec denom terms c hTerms hEntries hSlice
  unfold checkSliceFast
  have hft : sliceTermsIndicesLt spec.nB (filterSliceTerms c terms) = true :=
    sliceTermsIndicesLt_filter hTerms
  have hfe : sliceEntriesIndicesLt spec.nB (filterSliceEntries c spec.entries) = true :=
    sliceEntriesIndicesLt_filter hEntries
  have hAllRows : ∀ as : List Nat, (∀ a, a ∈ as → a < spec.nA) →
      checkRowsList (filterSliceEntries c spec.entries) (filterSliceTerms c terms) denom as = true := by
    intro as hlt
    induction as with
    | nil => rfl
    | cons a rest ih =>
      simp only [checkRowsList, Bool.and_eq_true]
      refine ⟨?_, ih (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
      have ha : a < spec.nA := hlt a (List.mem_cons_self a rest)
      unfold checkRowFast
      have hs0 : isSortedFrom 0 ([] : List (Nat × Int)) = true := rfl
      have hnz0 : allNonZero ([] : List (Nat × Int)) = true := rfl
      have hkl0 : allKeysLt spec.nB ([] : List (Nat × Int)) = true := rfl
      have hs1 := isSortedFrom_accSliceRowTerms a (filterSliceTerms c terms) [] hs0
      have hnz1 := allNonZero_accSliceRowTerms a (filterSliceTerms c terms) [] hnz0
      have hkl1 := allKeysLt_accSliceRowTerms spec.nB a (filterSliceTerms c terms) [] hft hkl0
      have hnz2 := allNonZero_accSliceRowEntries a denom (filterSliceEntries c spec.entries) _ hnz1
      have hkl2 := allKeysLt_accSliceRowEntries spec.nB a denom (filterSliceEntries c spec.entries) _ hfe hkl1
      have hEmpty := eq_nil_of_lookup_zero_bound hnz2 hkl2 (fun b hb => by
        rw [lookupKey_accSliceRowEntries a denom (filterSliceEntries c spec.entries) _ hs1 b]
        rw [lookupKey_accSliceRowTerms a (filterSliceTerms c terms) [] hs0 b]
        simp only [lookupKey, sliceTermsCoeff_filter, sliceEntriesCoeff_filter]
        have hEq := hCoeff a b ha hb
        omega)
      rw [hEmpty]
      rfl
  exact hAllRows (List.range spec.nA) (fun a ha => List.mem_range.mp ha)

theorem checkSlicesList_of_checkSlicesFastList (spec : BilinSpec) (denom : Nat)
    (terms : List BilinTerm) (cs : List Nat)
    (hBpos : 0 < spec.nB)
    (hTerms : termsIndicesLt spec.nA spec.nB terms = true)
    (hEntries : entriesIndicesLt spec.nA spec.nB spec.nC spec.entries = true)
    (hFast : checkSlicesFastList spec denom terms cs = true) :
    checkSlicesList spec denom terms cs = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [checkSlicesFastList, checkSlicesList, Bool.and_eq_true] at hFast ⊢
    exact ⟨checkSlice_of_checkSliceFast spec denom terms c hBpos hTerms hEntries hFast.1, ih hFast.2⟩

/-- Exact coverage composition: any duplicate-free list covering `0..nC-1` proves all `List.range nC` slices. -/
theorem checkSlicesFastList_of_cover (spec : BilinSpec) (denom : Nat)
    (terms : List BilinTerm) (cs : List Nat)
    (hCover : ∀ c, c < spec.nC → c ∈ cs)
    (hOk : checkSlicesFastList spec denom terms cs = true) :
    checkSlicesFastList spec denom terms (List.range spec.nC) = true := by
  have hGen : ∀ rs : List Nat, (∀ c, c ∈ rs → c ∈ cs) →
      checkSlicesFastList spec denom terms rs = true := by
    intro rs hsub
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      simp only [checkSlicesFastList, Bool.and_eq_true]
      exact ⟨checkSlicesFastList_mem hOk (hsub r (List.mem_cons_self r rest)),
             ih (fun x hx => hsub x (List.mem_cons_of_mem r hx))⟩
  exact hGen (List.range spec.nC) (fun c hc => hCover c (List.mem_range.mp hc))

/-- Exact composition theorem: global meta constraints + all row-wise slices prove `checkBilinearTensor = true`. -/
theorem checkBilinearTensor_of_fast (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm)
    (expectedRank expectedAddOps : Nat)
    (hMeta : checkBilinMeta spec denom terms expectedRank expectedAddOps = true)
    (hSlices : checkSlicesFastList spec denom terms (List.range spec.nC) = true) :
    checkBilinearTensor spec denom terms expectedRank expectedAddOps = true := by
  have hMeta' := hMeta
  simp only [checkBilinMeta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMeta'
  rcases hMeta' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hBpos⟩, _⟩, _⟩, _⟩, hEnt⟩, hTval⟩, _⟩, _⟩, _⟩, _⟩
  have hTlt : termsIndicesLt spec.nA spec.nB terms = true := allTermsValid_implies_lt hTval
  exact checkBilinearTensor_intro spec denom terms expectedRank expectedAddOps hMeta
    (checkSlicesList_of_checkSlicesFastList spec denom terms (List.range spec.nC) hBpos hTlt hEnt hSlices)

/-- Fail-closed composition theorem: a single failing slice `c < nC` refutes `checkBilinearTensor`. -/
theorem checkBilinearTensor_false_of_sliceFast_false (spec : BilinSpec) (denom : Nat)
    (terms : List BilinTerm) (expectedRank expectedAddOps c : Nat)
    (hMeta : checkBilinMeta spec denom terms expectedRank expectedAddOps = true)
    (hc : c < spec.nC)
    (hBad : checkSliceFast spec denom terms c = false) :
    checkBilinearTensor spec denom terms expectedRank expectedAddOps = false := by
  cases h : checkBilinearTensor spec denom terms expectedRank expectedAddOps with
  | false => rfl
  | true =>
    exfalso
    simp only [checkBilinearTensor, Bool.and_eq_true] at h
    simp only [checkBilinMeta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMeta
    rcases hMeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hEnt⟩, hTval⟩, _⟩, _⟩, _⟩, _⟩
    have hTlt : termsIndicesLt spec.nA spec.nB terms = true := allTermsValid_implies_lt hTval
    have hSc : checkSlice spec denom terms c = true :=
      checkSlicesList_mem h.2 (List.mem_range.mpr hc)
    have hFastTrue : checkSliceFast spec denom terms c = true :=
      checkSliceFast_of_checkSlice spec denom terms c hTlt hEnt hSc
    rw [hFastTrue] at hBad
    cases hBad

/-- Exact composition soundness theorem covering EVERY output coordinate and ALL global constraints. -/
theorem checkBilinearTensor_sound_of_fast (spec : BilinSpec) (denom : Nat) (terms : List BilinTerm)
    (expectedRank expectedAddOps : Nat)
    (hMeta : checkBilinMeta spec denom terms expectedRank expectedAddOps = true)
    (hSlices : checkSlicesFastList spec denom terms (List.range spec.nC) = true) :
    1 ≤ denom ∧
    denom ≤ spec.maxDenom ∧
    terms.length = expectedRank ∧
    expectedRank ≤ spec.maxRank ∧
    totalAddOps spec.nC terms = expectedAddOps ∧
    expectedAddOps ≤ spec.maxAddOps ∧
    (∀ (xA xB : Nat → Int) (c : Nat), c < spec.nC →
      evalBilinTerms terms xA xB c = Int.ofNat denom * evalTensorSpec spec.entries xA xB c) :=
  checkBilinearTensor_sound spec denom terms expectedRank expectedAddOps
    (checkBilinearTensor_of_fast spec denom terms expectedRank expectedAddOps hMeta hSlices)

end RaceToZero.Families.BilinearTensor
