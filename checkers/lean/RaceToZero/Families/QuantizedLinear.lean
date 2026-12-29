-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 13: Sparse Shift-Add Quantized Linear DAGs (`QuantizedLinear`)

Pure core Lean 4.14.0 verifier (zero Mathlib, zero `sorry`, zero `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for exact shift-add
linear circuits (`add`, `sub`, `neg`, `shl`) over ternary (`{-1,0,+1}`), binary
(`{-1,+1}`), and INT4 quantized weight matrices up to `64x64` (and multi-column GEMM
with shared CSE).

Uses a frozen complete binary witness tree `WTree (SparseVec × Nat)` indexed by LSB
bit-paths so every operand lookup takes `O(log N)` steps in Lean kernel `decide`
and operations/outputs can be verified in 16-op chunks well under 8 seconds and 8 GiB RSS.

Proves:
- universal exact equivalence `evalQuantVal nIn ops x outRef_j = evalSparse targetRow_j x`
  for ALL `x : Nat → Int`,
- exact op count `ops.length = expectedOps ≤ spec.maxOps`,
- exact circuit depth `≤ expectedDepth ≤ spec.maxDepth`, and
- bounded L1 intermediate register width (overflow freedom): for every node `k` and every
  bounded input `|x_i| ≤ M`, `|evalQuantVal nIn ops x k| ≤ spec.maxL1Norm * M`.
-/

namespace RaceToZero.Families.QuantizedLinear

/-- Canonical sparse integer vector: list of `(colIndex, coeff)` pairs. -/
abbrev SparseVec := List (Nat × Int)

/-- Shift-add linear circuit operation. -/
inductive QuantOp where
  | add (a b : Nat)
  | sub (a b : Nat)
  | neg (a : Nat)
  | shl (a shift : Nat)
deriving Repr, DecidableEq

/-- Immutable specification for a `QuantizedLinear` case. -/
structure QuantSpec where
  nIn : Nat
  nOut : Nat
  targetRows : List SparseVec
  maxOps : Nat
  maxDepth : Nat
  maxL1Norm : Nat
  maxShift : Nat
deriving Repr, DecidableEq

/-- 8-way witness tree indexed by base-8 LSB digits for O(log_8 N) kernel lookup (depth 3 = 512 nodes, depth 4 = 4096 nodes). -/
inductive WTree (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : WTree α)
deriving Repr, DecidableEq

def wtreeGet {α : Type} : Nat → WTree α → Nat → α → α
  | 0, WTree.leaf v, _, _ => v
  | 0, WTree.node _ _ _ _ _ _ _ _, _, d => d
  | k + 1, WTree.node c0 c1 c2 c3 c4 c5 c6 c7, idx, d =>
    let q := Nat.div idx 8
    match Nat.mod idx 8 with
    | 0 => wtreeGet k c0 q d
    | 1 => wtreeGet k c1 q d
    | 2 => wtreeGet k c2 q d
    | 3 => wtreeGet k c3 q d
    | 4 => wtreeGet k c4 q d
    | 5 => wtreeGet k c5 q d
    | 6 => wtreeGet k c6 q d
    | _ => wtreeGet k c7 q d
  | _ + 1, WTree.leaf v, _, _ => v

/-! ## Sparse Vector Arithmetic & L1 Norm Bounds -/

def evalSparse (v : SparseVec) (x : Nat → Int) : Int :=
  match v with
  | [] => 0
  | (i, c) :: rest => c * x i + evalSparse rest x

def intEq : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

private theorem natBeq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem intEq_iff (a b : Int) : intEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intEq, natBeq_iff] <;> omega

def l1Norm : SparseVec → Nat
  | [] => 0
  | (_, c) :: rest => c.natAbs + l1Norm rest

def sparseIndicesLt (nIn : Nat) : SparseVec → Bool
  | [] => true
  | (i, _) :: rest => Nat.blt i nIn && sparseIndicesLt nIn rest

def sparseNeg : SparseVec → SparseVec
  | [] => []
  | (i, c) :: rest => (i, -c) :: sparseNeg rest

def sparseScale (k : Int) : SparseVec → SparseVec
  | [] => []
  | (i, c) :: rest =>
    let p := k * c
    if intEq p 0 then sparseScale k rest else (i, p) :: sparseScale k rest

def sparseMergeFuel : Nat → SparseVec → SparseVec → SparseVec
  | 0, u, v => u ++ v
  | _ + 1, [], v => v
  | _ + 1, u, [] => u
  | fuel + 1, (i, a) :: us, (j, b) :: vs =>
    if Nat.blt i j then (i, a) :: sparseMergeFuel fuel us ((j, b) :: vs)
    else if Nat.blt j i then (j, b) :: sparseMergeFuel fuel ((i, a) :: us) vs
    else
      let s := a + b
      if intEq s 0 then sparseMergeFuel fuel us vs
      else (i, s) :: sparseMergeFuel fuel us vs

def sparseAdd (u v : SparseVec) : SparseVec :=
  sparseMergeFuel (u.length + v.length) u v

def sparseSub (u v : SparseVec) : SparseVec :=
  sparseAdd u (sparseNeg v)

theorem evalSparse_sparseNeg (v : SparseVec) (x : Nat → Int) :
    evalSparse (sparseNeg v) x = -(evalSparse v x) := by
  induction v with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨i, c⟩
    simp only [sparseNeg, evalSparse, ih, Int.neg_mul]
    omega

theorem evalSparse_sparseScale (k : Int) (v : SparseVec) (x : Nat → Int) :
    evalSparse (sparseScale k v) x = k * evalSparse v x := by
  induction v with
  | nil => simp [sparseScale, evalSparse]
  | cons hd rest ih =>
    rcases hd with ⟨i, c⟩
    simp only [sparseScale, evalSparse, Int.mul_add]
    by_cases hp : intEq (k * c) 0 = true
    · have hp0 : k * c = 0 := (intEq_iff _ _).mp hp
      simp only [hp, ↓reduceIte, ih]
      rw [← Int.mul_assoc, hp0, Int.zero_mul, Int.zero_add]
    · simp only [hp, ↓reduceIte, evalSparse, ih, Int.mul_assoc]

private theorem evalSparse_append (u v : SparseVec) (x : Nat → Int) :
    evalSparse (u ++ v) x = evalSparse u x + evalSparse v x := by
  induction u with
  | nil => simp [evalSparse]
  | cons hd us ih =>
    rcases hd with ⟨i, a⟩
    rw [List.cons_append]
    simp only [evalSparse]
    rw [ih]
    omega

theorem evalSparse_sparseMergeFuel (fuel : Nat) (u v : SparseVec) (x : Nat → Int) :
    evalSparse (sparseMergeFuel fuel u v) x = evalSparse u x + evalSparse v x := by
  induction fuel generalizing u v with
  | zero => exact evalSparse_append u v x
  | succ f ih =>
    cases u with
    | nil => simp [sparseMergeFuel, evalSparse]
    | cons hdu us =>
      cases v with
      | nil => simp [sparseMergeFuel, evalSparse]
      | cons hdv vs =>
        rcases hdu with ⟨i, a⟩
        rcases hdv with ⟨j, b⟩
        simp only [sparseMergeFuel]
        by_cases hlt : Nat.blt i j = true
        · simp only [hlt, ↓reduceIte, evalSparse, ih us ((j, b) :: vs)]
          omega
        · simp only [hlt, ↓reduceIte]
          by_cases hgt : Nat.blt j i = true
          · simp only [hgt, ↓reduceIte, evalSparse, ih ((i, a) :: us) vs]
            omega
          · have hlt' : ¬ i < j := fun h => hlt (Nat.blt_eq.mpr h)
            have hgt' : ¬ j < i := fun h => hgt (Nat.blt_eq.mpr h)
            have hij : i = j := by omega
            subst hij
            have hblt_self : Nat.blt i i = false := by
              cases h : Nat.blt i i
              · rfl
              · have := Nat.blt_eq.mp h; omega
            simp only [hblt_self, Bool.false_eq_true, ↓reduceIte]
            by_cases h0 : intEq (a + b) 0 = true
            · have hs0 : a + b = 0 := (intEq_iff _ _).mp h0
              simp only [h0, ↓reduceIte, ih us vs, evalSparse]
              have hpair : a * x i + b * x i = 0 := by rw [← Int.add_mul, hs0, Int.zero_mul]
              omega
            · simp only [h0, ↓reduceIte, evalSparse, ih us vs, Int.add_mul]
              omega

theorem evalSparse_sparseAdd (u v : SparseVec) (x : Nat → Int) :
    evalSparse (sparseAdd u v) x = evalSparse u x + evalSparse v x :=
  evalSparse_sparseMergeFuel (u.length + v.length) u v x

theorem evalSparse_sparseSub (u v : SparseVec) (x : Nat → Int) :
    evalSparse (sparseSub u v) x = evalSparse u x - evalSparse v x := by
  unfold sparseSub
  rw [evalSparse_sparseAdd, evalSparse_sparseNeg]
  omega

theorem sparseIndicesLt_sparseNeg (nIn : Nat) (v : SparseVec)
    (hv : sparseIndicesLt nIn v = true) :
    sparseIndicesLt nIn (sparseNeg v) = true := by
  induction v with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨i, c⟩
    simp only [sparseIndicesLt, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [sparseNeg, sparseIndicesLt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hv.1, ih hv.2⟩

theorem sparseIndicesLt_sparseScale (nIn : Nat) (k : Int) (v : SparseVec)
    (hv : sparseIndicesLt nIn v = true) :
    sparseIndicesLt nIn (sparseScale k v) = true := by
  induction v with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨i, c⟩
    simp only [sparseIndicesLt, Bool.and_eq_true, Nat.blt_eq] at hv
    simp only [sparseScale]
    by_cases hp : intEq (k * c) 0 = true
    · simp only [hp, ↓reduceIte]; exact ih hv.2
    · simp only [hp, ↓reduceIte, sparseIndicesLt, Bool.and_eq_true, Nat.blt_eq]
      exact ⟨hv.1, ih hv.2⟩

private theorem sparseIndicesLt_append (nIn : Nat) (u v : SparseVec)
    (hu : sparseIndicesLt nIn u = true) (hv : sparseIndicesLt nIn v = true) :
    sparseIndicesLt nIn (u ++ v) = true := by
  induction u with
  | nil => exact hv
  | cons hd us ih =>
    rcases hd with ⟨i, a⟩
    simp only [List.cons_append, sparseIndicesLt, Bool.and_eq_true] at hu ⊢
    exact ⟨hu.1, ih hu.2⟩

theorem sparseIndicesLt_sparseMergeFuel (nIn fuel : Nat) (u v : SparseVec)
    (hu : sparseIndicesLt nIn u = true) (hv : sparseIndicesLt nIn v = true) :
    sparseIndicesLt nIn (sparseMergeFuel fuel u v) = true := by
  induction fuel generalizing u v with
  | zero => exact sparseIndicesLt_append nIn u v hu hv
  | succ f ih =>
    cases u with
    | nil => simpa [sparseMergeFuel] using hv
    | cons hdu us =>
      cases v with
      | nil => simpa [sparseMergeFuel] using hu
      | cons hdv vs =>
        rcases hdu with ⟨i, a⟩
        rcases hdv with ⟨j, b⟩
        simp only [sparseIndicesLt, Bool.and_eq_true, Nat.blt_eq] at hu hv
        simp only [sparseMergeFuel]
        by_cases hlt : Nat.blt i j = true
        · simp only [hlt, ↓reduceIte, sparseIndicesLt, Bool.and_eq_true, Nat.blt_eq]
          exact ⟨hu.1, ih us ((j, b) :: vs) hu.2 (by simp [sparseIndicesLt, Nat.blt_eq, hv.1, hv.2])⟩
        · simp only [hlt, ↓reduceIte]
          by_cases hgt : Nat.blt j i = true
          · simp only [hgt, ↓reduceIte, sparseIndicesLt, Bool.and_eq_true, Nat.blt_eq]
            exact ⟨hv.1, ih ((i, a) :: us) vs (by simp [sparseIndicesLt, Nat.blt_eq, hu.1, hu.2]) hv.2⟩
          · simp only [hgt, ↓reduceIte]
            by_cases h0 : intEq (a + b) 0 = true
            · simp only [h0, ↓reduceIte]
              exact ih us vs hu.2 hv.2
            · simp only [h0, ↓reduceIte, sparseIndicesLt, Bool.and_eq_true, Nat.blt_eq]
              exact ⟨hu.1, ih us vs hu.2 hv.2⟩

theorem sparseIndicesLt_sparseAdd (nIn : Nat) (u v : SparseVec)
    (hu : sparseIndicesLt nIn u = true) (hv : sparseIndicesLt nIn v = true) :
    sparseIndicesLt nIn (sparseAdd u v) = true :=
  sparseIndicesLt_sparseMergeFuel nIn (u.length + v.length) u v hu hv

theorem sparseIndicesLt_sparseSub (nIn : Nat) (u v : SparseVec)
    (hu : sparseIndicesLt nIn u = true) (hv : sparseIndicesLt nIn v = true) :
    sparseIndicesLt nIn (sparseSub u v) = true :=
  sparseIndicesLt_sparseAdd nIn u (sparseNeg v) hu (sparseIndicesLt_sparseNeg nIn v hv)

theorem evalSparse_natAbs_le_l1Norm (nIn M : Nat) (v : SparseVec) (x : Nat → Int)
    (hv : sparseIndicesLt nIn v = true) (hx : ∀ i, i < nIn → (x i).natAbs ≤ M) :
    (evalSparse v x).natAbs ≤ l1Norm v * M := by
  induction v with
  | nil => simp [evalSparse, l1Norm]
  | cons hd rest ih =>
    rcases hd with ⟨i, c⟩
    simp only [sparseIndicesLt, Bool.and_eq_true, Nat.blt_eq] at hv
    simp only [evalSparse, l1Norm, Nat.add_mul]
    have htri := Int.natAbs_add_le (c * x i) (evalSparse rest x)
    have hmul : (c * x i).natAbs ≤ c.natAbs * M := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left c.natAbs (hx i hv.1)
    have hrest := ih hv.2
    omega

/-! ## Exact Circuit Value & Depth Semantics -/

def pow2Nat : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2Nat k

def evalQuantVal (nIn : Nat) (ops : List QuantOp) (x : Nat → Int) (idx : Nat) : Int :=
  if idx < nIn then x idx
  else
    match ops[idx - nIn]? with
    | none => 0
    | some (QuantOp.add a b) =>
      if _ : a < idx ∧ b < idx then
        evalQuantVal nIn ops x a + evalQuantVal nIn ops x b
      else 0
    | some (QuantOp.sub a b) =>
      if _ : a < idx ∧ b < idx then
        evalQuantVal nIn ops x a - evalQuantVal nIn ops x b
      else 0
    | some (QuantOp.neg a) =>
      if _ : a < idx then -(evalQuantVal nIn ops x a) else 0
    | some (QuantOp.shl a s) =>
      if _ : a < idx then Int.ofNat (pow2Nat s) * evalQuantVal nIn ops x a else 0
termination_by idx

def evalQuantDepth (nIn : Nat) (ops : List QuantOp) (idx : Nat) : Nat :=
  if idx < nIn then 0
  else
    match ops[idx - nIn]? with
    | none => 0
    | some (QuantOp.add a b) =>
      if _ : a < idx ∧ b < idx then
        1 + Nat.max (evalQuantDepth nIn ops a) (evalQuantDepth nIn ops b)
      else 0
    | some (QuantOp.sub a b) =>
      if _ : a < idx ∧ b < idx then
        1 + Nat.max (evalQuantDepth nIn ops a) (evalQuantDepth nIn ops b)
      else 0
    | some (QuantOp.neg a) =>
      if _ : a < idx then 1 + evalQuantDepth nIn ops a else 0
    | some (QuantOp.shl a _) =>
      if _ : a < idx then 1 + evalQuantDepth nIn ops a else 0
termination_by idx

/-! ## Chunked Witness Tree Verifier -/

def sparseEq : SparseVec → SparseVec → Bool
  | [], [] => true
  | (i, a) :: us, (j, b) :: vs => Nat.beq i j && intEq a b && sparseEq us vs
  | _, _ => false

theorem sparseEq_iff (u v : SparseVec) : sparseEq u v = true ↔ u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [sparseEq]
    | cons _ _ => simp [sparseEq]
  | cons hd us ih =>
    rcases hd with ⟨i, a⟩
    cases v with
    | nil => simp [sparseEq]
    | cons hd' vs =>
      rcases hd' with ⟨j, b⟩
      simp only [sparseEq, Bool.and_eq_true, natBeq_iff, intEq_iff, ih,
        List.cons.injEq, Prod.mk.injEq]

def checkQuantInputs (tree : WTree (SparseVec × Nat)) (tDepth : Nat) (start : Nat) : Nat → Bool
  | 0 => true
  | count + 1 =>
    let (v, d) := wtreeGet tDepth tree start ([], 0)
    sparseEq v [(start, Int.ofNat 1)] && Nat.beq d 0 && checkQuantInputs tree tDepth (start + 1) count

theorem checkQuantInputs_append (tree : WTree (SparseVec × Nat)) (tDepth start c1 c2 : Nat)
    (h1 : checkQuantInputs tree tDepth start c1 = true)
    (h2 : checkQuantInputs tree tDepth (start + c1) c2 = true) :
    checkQuantInputs tree tDepth start (c1 + c2) = true := by
  induction c1 generalizing start with
  | zero =>
    simpa [Nat.zero_add, Nat.add_zero] using h2
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [checkQuantInputs, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (start + 1) h1.2 ?_⟩
    have heq : start + 1 + k = start + (k + 1) := by omega
    rwa [heq]

theorem checkQuantInputs_get {tree : WTree (SparseVec × Nat)} {tDepth start count i : Nat}
    (h : checkQuantInputs tree tDepth start count = true)
    (hlo : start ≤ i) (hhi : i < start + count) :
    wtreeGet tDepth tree i ([], 0) = ([(i, 1)], 0) := by
  induction count generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkQuantInputs, Bool.and_eq_true, sparseEq_iff, natBeq_iff] at h
    by_cases hEq : i = start
    · subst hEq
      have hp : wtreeGet tDepth tree i ([], 0) =
          ((wtreeGet tDepth tree i ([], 0)).1, (wtreeGet tDepth tree i ([], 0)).2) := rfl
      rw [hp, h.1.1, h.1.2]
      rfl
    · exact ih h.2 (by omega) (by omega)

def checkQuantOpStep (tree : WTree (SparseVec × Nat)) (tDepth maxShift maxL1Norm maxDepth : Nat)
    (nodeIdx : Nat) (op : QuantOp) : Bool :=
  let (vWit, dWit) := wtreeGet tDepth tree nodeIdx ([], 0)
  match op with
  | QuantOp.add a b =>
    if Nat.blt a nodeIdx && Nat.blt b nodeIdx then
      let (va, da) := wtreeGet tDepth tree a ([], 0)
      let (vb, db) := wtreeGet tDepth tree b ([], 0)
      sparseEq vWit (sparseAdd va vb) &&
      Nat.beq dWit (1 + Nat.max da db) &&
      Nat.ble (l1Norm vWit) maxL1Norm &&
      Nat.ble dWit maxDepth
    else false
  | QuantOp.sub a b =>
    if Nat.blt a nodeIdx && Nat.blt b nodeIdx then
      let (va, da) := wtreeGet tDepth tree a ([], 0)
      let (vb, db) := wtreeGet tDepth tree b ([], 0)
      sparseEq vWit (sparseSub va vb) &&
      Nat.beq dWit (1 + Nat.max da db) &&
      Nat.ble (l1Norm vWit) maxL1Norm &&
      Nat.ble dWit maxDepth
    else false
  | QuantOp.neg a =>
    if Nat.blt a nodeIdx then
      let (va, da) := wtreeGet tDepth tree a ([], 0)
      sparseEq vWit (sparseNeg va) &&
      Nat.beq dWit (1 + da) &&
      Nat.ble (l1Norm vWit) maxL1Norm &&
      Nat.ble dWit maxDepth
    else false
  | QuantOp.shl a s =>
    if Nat.blt a nodeIdx && Nat.ble s maxShift then
      let (va, da) := wtreeGet tDepth tree a ([], 0)
      sparseEq vWit (sparseScale (Int.ofNat (pow2Nat s)) va) &&
      Nat.beq dWit (1 + da) &&
      Nat.ble (l1Norm vWit) maxL1Norm &&
      Nat.ble dWit maxDepth
    else false

def checkQuantOpsChunk (tree : WTree (SparseVec × Nat)) (tDepth nIn maxShift maxL1Norm maxDepth : Nat)
    (startK : Nat) : List QuantOp → Bool
  | [] => true
  | op :: rest =>
    checkQuantOpStep tree tDepth maxShift maxL1Norm maxDepth (nIn + startK) op &&
    checkQuantOpsChunk tree tDepth nIn maxShift maxL1Norm maxDepth (startK + 1) rest

theorem checkQuantOpsChunk_append (tree : WTree (SparseVec × Nat))
    (tDepth nIn maxShift maxL1Norm maxDepth startK : Nat) (l1 l2 : List QuantOp)
    (h1 : checkQuantOpsChunk tree tDepth nIn maxShift maxL1Norm maxDepth startK l1 = true)
    (h2 : checkQuantOpsChunk tree tDepth nIn maxShift maxL1Norm maxDepth (startK + l1.length) l2 = true) :
    checkQuantOpsChunk tree tDepth nIn maxShift maxL1Norm maxDepth startK (l1 ++ l2) = true := by
  induction l1 generalizing startK with
  | nil =>
    simpa [Nat.add_zero] using h2
  | cons op rest ih =>
    simp only [List.cons_append, checkQuantOpsChunk, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (startK + 1) h1.2 ?_⟩
    simp only [List.length_cons] at h2
    have heq : startK + 1 + rest.length = startK + (rest.length + 1) := by omega
    rwa [heq]

theorem checkQuantOpsChunk_get {tree : WTree (SparseVec × Nat)}
    {tDepth nIn maxShift maxL1Norm maxDepth startK k : Nat} {ops : List QuantOp} {op : QuantOp}
    (h : checkQuantOpsChunk tree tDepth nIn maxShift maxL1Norm maxDepth startK ops = true)
    (hget : ops[k]? = some op) :
    checkQuantOpStep tree tDepth maxShift maxL1Norm maxDepth (nIn + (startK + k)) op = true := by
  induction ops generalizing startK k with
  | nil => simp at hget
  | cons hd rest ih =>
    simp only [checkQuantOpsChunk, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simpa [Nat.add_zero] using h.1
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hget
      have hres := ih h.2 hget
      have heq : nIn + (startK + 1 + k') = nIn + (startK + (k' + 1)) := by omega
      rwa [heq] at hres

def checkQuantOutputs (tree : WTree (SparseVec × Nat)) (tDepth totalNodes expectedDepth : Nat) :
    List Nat → List SparseVec → Bool
  | [], [] => true
  | r :: rs, row :: rows =>
    let (vWit, dWit) := wtreeGet tDepth tree r ([], 0)
    Nat.blt r totalNodes && sparseEq vWit row && Nat.ble dWit expectedDepth &&
    checkQuantOutputs tree tDepth totalNodes expectedDepth rs rows
  | _, _ => false

theorem checkQuantOutputs_append (tree : WTree (SparseVec × Nat))
    (tDepth totalNodes expectedDepth : Nat)
    (rs1 rs2 : List Nat) (rows1 rows2 : List SparseVec)
    (h1 : checkQuantOutputs tree tDepth totalNodes expectedDepth rs1 rows1 = true)
    (h2 : checkQuantOutputs tree tDepth totalNodes expectedDepth rs2 rows2 = true) :
    checkQuantOutputs tree tDepth totalNodes expectedDepth (rs1 ++ rs2) (rows1 ++ rows2) = true := by
  induction rs1 generalizing rows1 with
  | nil =>
    cases rows1 with
    | nil => exact h2
    | cons _ _ => simp [checkQuantOutputs] at h1
  | cons r rs ih =>
    cases rows1 with
    | nil => simp [checkQuantOutputs] at h1
    | cons row rows =>
      simp only [List.cons_append, checkQuantOutputs, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih rows h1.2⟩

theorem checkQuantOutputs_get {tree : WTree (SparseVec × Nat)}
    {tDepth totalNodes expectedDepth j : Nat}
    {rs : List Nat} {rows : List SparseVec} {r : Nat} {row : SparseVec}
    (h : checkQuantOutputs tree tDepth totalNodes expectedDepth rs rows = true)
    (hr : rs[j]? = some r) (hrow : rows[j]? = some row) :
    r < totalNodes ∧
    (wtreeGet tDepth tree r ([], 0)).1 = row ∧
    (wtreeGet tDepth tree r ([], 0)).2 ≤ expectedDepth := by
  induction rs generalizing rows j with
  | nil => simp at hr
  | cons r0 rs' ih =>
    cases rows with
    | nil => simp [checkQuantOutputs] at h
    | cons row0 rows' =>
      simp only [checkQuantOutputs, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, sparseEq_iff] at h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hrow
        subst hr; subst hrow
        exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hr hrow
        exact ih h.2 hr hrow

def checkQuantMeta (spec : QuantSpec) (ops : List QuantOp) (outRefs : List Nat)
    (expectedOps expectedDepth : Nat) : Bool :=
  decide (0 < spec.nIn) &&
  decide (0 < spec.nOut) &&
  decide (1 ≤ spec.maxL1Norm) &&
  (spec.targetRows.length == spec.nOut) &&
  (outRefs.length == spec.nOut) &&
  (ops.length == expectedOps) &&
  decide (expectedOps ≤ spec.maxOps) &&
  decide (expectedDepth ≤ spec.maxDepth)

/-- Complete executable verifier for `QuantizedLinear`. -/
def checkQuantLinearDAG (spec : QuantSpec) (ops : List QuantOp) (outRefs : List Nat)
    (tree : WTree (SparseVec × Nat)) (tDepth : Nat)
    (expectedOps expectedDepth : Nat) : Bool :=
  checkQuantMeta spec ops outRefs expectedOps expectedDepth &&
  checkQuantInputs tree tDepth 0 spec.nIn &&
  checkQuantOpsChunk tree tDepth spec.nIn spec.maxShift spec.maxL1Norm spec.maxDepth 0 ops &&
  checkQuantOutputs tree tDepth (spec.nIn + ops.length) expectedDepth outRefs spec.targetRows

theorem checkQuantLinearDAG_intro (spec : QuantSpec) (ops : List QuantOp) (outRefs : List Nat)
    (tree : WTree (SparseVec × Nat)) (tDepth expectedOps expectedDepth : Nat)
    (hMeta : checkQuantMeta spec ops outRefs expectedOps expectedDepth = true)
    (hIn : checkQuantInputs tree tDepth 0 spec.nIn = true)
    (hOps : checkQuantOpsChunk tree tDepth spec.nIn spec.maxShift spec.maxL1Norm spec.maxDepth 0 ops = true)
    (hOut : checkQuantOutputs tree tDepth (spec.nIn + ops.length) expectedDepth outRefs spec.targetRows = true) :
    checkQuantLinearDAG spec ops outRefs tree tDepth expectedOps expectedDepth = true := by
  simp [checkQuantLinearDAG, hMeta, hIn, hOps, hOut]

theorem checkQuantLinearDAG_false_of_meta_false (spec : QuantSpec) (ops : List QuantOp)
    (outRefs : List Nat) (tree : WTree (SparseVec × Nat)) (tDepth expectedOps expectedDepth : Nat)
    (hMeta : checkQuantMeta spec ops outRefs expectedOps expectedDepth = false) :
    checkQuantLinearDAG spec ops outRefs tree tDepth expectedOps expectedDepth = false := by
  simp [checkQuantLinearDAG, hMeta]

theorem checkQuantLinearDAG_false_of_ops_false (spec : QuantSpec) (ops : List QuantOp)
    (outRefs : List Nat) (tree : WTree (SparseVec × Nat)) (tDepth expectedOps expectedDepth : Nat)
    (hOps : checkQuantOpsChunk tree tDepth spec.nIn spec.maxShift spec.maxL1Norm spec.maxDepth 0 ops = false) :
    checkQuantLinearDAG spec ops outRefs tree tDepth expectedOps expectedDepth = false := by
  simp [checkQuantLinearDAG, hOps]

theorem checkQuantLinearDAG_false_of_out_false (spec : QuantSpec) (ops : List QuantOp)
    (outRefs : List Nat) (tree : WTree (SparseVec × Nat)) (tDepth expectedOps expectedDepth : Nat)
    (hOut : checkQuantOutputs tree tDepth (spec.nIn + ops.length) expectedDepth outRefs spec.targetRows = false) :
    checkQuantLinearDAG spec ops outRefs tree tDepth expectedOps expectedDepth = false := by
  simp [checkQuantLinearDAG, hOut]

/-! ## Inductive Witness Correctness & Main Soundness Theorem -/

private theorem witness_node_invariant
    (spec : QuantSpec) (ops : List QuantOp) (tree : WTree (SparseVec × Nat)) (tDepth : Nat)
    (hL1 : 1 ≤ spec.maxL1Norm)
    (hIn : checkQuantInputs tree tDepth 0 spec.nIn = true)
    (hOps : checkQuantOpsChunk tree tDepth spec.nIn spec.maxShift spec.maxL1Norm spec.maxDepth 0 ops = true) :
    ∀ k, k < spec.nIn + ops.length →
      let (vk, dk) := wtreeGet tDepth tree k ([], 0)
      sparseIndicesLt spec.nIn vk = true ∧
      l1Norm vk ≤ spec.maxL1Norm ∧
      evalQuantDepth spec.nIn ops k = dk ∧
      (∀ x : Nat → Int, evalQuantVal spec.nIn ops x k = evalSparse vk x) := by
  intro k
  -- Strong induction on k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hlt : k < spec.nIn
    · have hget := checkQuantInputs_get hIn (Nat.zero_le k) (by omega)
      rw [hget]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [sparseIndicesLt, hlt]
      · simp [l1Norm]; exact hL1
      · unfold evalQuantDepth; simp [hlt]
      · intro x; unfold evalQuantVal; simp [hlt, evalSparse]
    · have hidx : k - spec.nIn < ops.length := by omega
      obtain ⟨op, hop⟩ : ∃ op, ops[k - spec.nIn]? = some op := by
        exact ⟨ops[k - spec.nIn]'hidx, List.getElem?_eq_getElem hidx⟩
      have hstep := checkQuantOpsChunk_get hOps hop
      have hkeq : spec.nIn + (0 + (k - spec.nIn)) = k := by omega
      rw [hkeq] at hstep
      unfold checkQuantOpStep at hstep
      cases op with
      | add a b =>
        by_cases hab : a < k ∧ b < k
        · have haT : Nat.blt a k = true := Nat.blt_eq.mpr hab.1
          have hbT : Nat.blt b k = true := Nat.blt_eq.mpr hab.2
          simp only [haT, hbT, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
            sparseEq_iff, natBeq_iff, Nat.ble_eq] at hstep
          rcases hstep with ⟨⟨⟨hvEq, hdEq⟩, hl1Le⟩, _⟩
          have iha := ih a hab.1 (by omega)
          have ihb := ih b hab.2 (by omega)
          dsimp only
          refine ⟨by rw [hvEq]; exact sparseIndicesLt_sparseAdd spec.nIn _ _ iha.1 ihb.1, hl1Le, ?_, ?_⟩
          · rw [hdEq]; unfold evalQuantDepth
            simp only [hlt, ↓reduceIte, hop, hab, and_self, ↓reduceDIte, iha.2.2.1, ihb.2.2.1]
          · intro x; rw [hvEq]; unfold evalQuantVal
            simp only [hlt, ↓reduceIte, hop, hab, and_self, ↓reduceDIte, iha.2.2.2 x, ihb.2.2.2 x, evalSparse_sparseAdd]
        · have hbf : (Nat.blt a k && Nat.blt b k) = false := by
            cases ha : Nat.blt a k
            · rfl
            · cases hb : Nat.blt b k
              · rfl
              · exact absurd ⟨Nat.blt_eq.mp ha, Nat.blt_eq.mp hb⟩ hab
          simp [hbf] at hstep
      | sub a b =>
        by_cases hab : a < k ∧ b < k
        · have haT : Nat.blt a k = true := Nat.blt_eq.mpr hab.1
          have hbT : Nat.blt b k = true := Nat.blt_eq.mpr hab.2
          simp only [haT, hbT, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
            sparseEq_iff, natBeq_iff, Nat.ble_eq] at hstep
          rcases hstep with ⟨⟨⟨hvEq, hdEq⟩, hl1Le⟩, _⟩
          have iha := ih a hab.1 (by omega)
          have ihb := ih b hab.2 (by omega)
          dsimp only
          refine ⟨by rw [hvEq]; exact sparseIndicesLt_sparseSub spec.nIn _ _ iha.1 ihb.1, hl1Le, ?_, ?_⟩
          · rw [hdEq]; unfold evalQuantDepth
            simp only [hlt, ↓reduceIte, hop, hab, and_self, ↓reduceDIte, iha.2.2.1, ihb.2.2.1]
          · intro x; rw [hvEq]; unfold evalQuantVal
            simp only [hlt, ↓reduceIte, hop, hab, and_self, ↓reduceDIte, iha.2.2.2 x, ihb.2.2.2 x, evalSparse_sparseSub]
        · have hbf : (Nat.blt a k && Nat.blt b k) = false := by
            cases ha : Nat.blt a k
            · rfl
            · cases hb : Nat.blt b k
              · rfl
              · exact absurd ⟨Nat.blt_eq.mp ha, Nat.blt_eq.mp hb⟩ hab
          simp [hbf] at hstep
      | neg a =>
        by_cases ha : a < k
        · have haT : Nat.blt a k = true := Nat.blt_eq.mpr ha
          simp only [haT, ↓reduceIte, Bool.and_eq_true, sparseEq_iff, natBeq_iff, Nat.ble_eq] at hstep
          rcases hstep with ⟨⟨⟨hvEq, hdEq⟩, hl1Le⟩, _⟩
          have iha := ih a ha (by omega)
          dsimp only
          refine ⟨by rw [hvEq]; exact sparseIndicesLt_sparseNeg spec.nIn _ iha.1, hl1Le, ?_, ?_⟩
          · rw [hdEq]; unfold evalQuantDepth
            simp only [hlt, ↓reduceIte, hop, ha, ↓reduceDIte, iha.2.2.1]
          · intro x; rw [hvEq]; unfold evalQuantVal
            simp only [hlt, ↓reduceIte, hop, ha, ↓reduceDIte, iha.2.2.2 x, evalSparse_sparseNeg]
        · have haf : Nat.blt a k = false := by
            cases hb : Nat.blt a k
            · rfl
            · exact absurd (Nat.blt_eq.mp hb) ha
          simp [haf] at hstep
      | shl a s =>
        by_cases has : a < k ∧ s ≤ spec.maxShift
        · have haT : Nat.blt a k = true := Nat.blt_eq.mpr has.1
          have hsT : Nat.ble s spec.maxShift = true := Nat.ble_eq.mpr has.2
          simp only [haT, hsT, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
            sparseEq_iff, natBeq_iff, Nat.ble_eq] at hstep
          rcases hstep with ⟨⟨⟨hvEq, hdEq⟩, hl1Le⟩, _⟩
          have iha := ih a has.1 (by omega)
          dsimp only
          refine ⟨by rw [hvEq]; exact sparseIndicesLt_sparseScale spec.nIn _ _ iha.1, hl1Le, ?_, ?_⟩
          · rw [hdEq]; unfold evalQuantDepth
            simp only [hlt, ↓reduceIte, hop, has.1, ↓reduceDIte, iha.2.2.1]
          · intro x; rw [hvEq]; unfold evalQuantVal
            simp only [hlt, ↓reduceIte, hop, has.1, ↓reduceDIte, iha.2.2.2 x, evalSparse_sparseScale]
        · have hbf : (Nat.blt a k && Nat.ble s spec.maxShift) = false := by
            cases ha : Nat.blt a k
            · rfl
            · cases hs : Nat.ble s spec.maxShift
              · rfl
              · exact absurd ⟨Nat.blt_eq.mp ha, Nat.ble_eq.mp hs⟩ has
          simp [hbf] at hstep

/--
Main soundness theorem for `QuantizedLinear`:
If `checkQuantLinearDAG spec ops outRefs tree tDepth expectedOps expectedDepth = true`, then:
- exact op count `ops.length = expectedOps ≤ spec.maxOps`,
- exact circuit depth bound `expectedDepth ≤ spec.maxDepth`,
- for EVERY output `j < spec.nOut`, every `x : Nat → Int`, the circuit evaluates identically
  to the target sparse row (`evalQuantVal spec.nIn ops x r = evalSparse row x`) with depth `≤ expectedDepth`,
- for EVERY node `k < spec.nIn + ops.length` and every bounded input `∀ i < nIn, |x i| ≤ M`,
  `|evalQuantVal spec.nIn ops x k| ≤ spec.maxL1Norm * M` (guaranteed overflow freedom).
-/
theorem checkQuantLinearDAG_sound
    (spec : QuantSpec) (ops : List QuantOp) (outRefs : List Nat)
    (tree : WTree (SparseVec × Nat)) (tDepth expectedOps expectedDepth : Nat)
    (h : checkQuantLinearDAG spec ops outRefs tree tDepth expectedOps expectedDepth = true) :
    ops.length = expectedOps ∧
    expectedOps ≤ spec.maxOps ∧
    expectedDepth ≤ spec.maxDepth ∧
    (∀ (j r : Nat) (row : SparseVec),
      outRefs[j]? = some r → spec.targetRows[j]? = some row →
      r < spec.nIn + ops.length ∧
      evalQuantDepth spec.nIn ops r ≤ expectedDepth ∧
      (∀ x : Nat → Int, evalQuantVal spec.nIn ops x r = evalSparse row x)) ∧
    (∀ (k M : Nat) (x : Nat → Int),
      k < spec.nIn + ops.length →
      (∀ i, i < spec.nIn → (x i).natAbs ≤ M) →
      (evalQuantVal spec.nIn ops x k).natAbs ≤ spec.maxL1Norm * M) := by
  simp only [checkQuantLinearDAG, checkQuantMeta, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hL1⟩, _⟩, _⟩, hOpsLen⟩, hOpsLe⟩, hDepthLe⟩, hIn⟩, hOps⟩, hOut⟩
  have hInv := witness_node_invariant spec ops tree tDepth hL1 hIn hOps
  refine ⟨hOpsLen, hOpsLe, hDepthLe, ?_, ?_⟩
  · intro j r row hr hrow
    rcases checkQuantOutputs_get hOut hr hrow with ⟨hrLt, hvRow, hdLe⟩
    have hNode := hInv r hrLt
    refine ⟨hrLt, ?_, ?_⟩
    · rw [hNode.2.2.1]; exact hdLe
    · intro x
      rw [hNode.2.2.2 x, hvRow]
  · intro k M x hk hx
    have hNode := hInv k hk
    rw [hNode.2.2.2 x]
    have hAbs := evalSparse_natAbs_le_l1Norm spec.nIn M (wtreeGet tDepth tree k ([], 0)).1 x hNode.1 hx
    have hMul := Nat.mul_le_mul_right M hNode.2.1
    exact Nat.le_trans hAbs hMul

end RaceToZero.Families.QuantizedLinear
