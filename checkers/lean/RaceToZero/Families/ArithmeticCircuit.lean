-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 3: Arithmetic Circuits (`ArithmeticCircuit`)

General parameterized formal checker for exact straight-line integer linear
and add/sub DAGs (`M03`, `M04`, `M05`, `M06`, `H01`–`H04`, `N02`) with
exact symbolic coefficient verification AND bounded-width signed interval
overflow checking.

Pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms).
-/

namespace RaceToZero.Families.ArithmeticCircuit

inductive OpKind where
  | add
  | sub
  deriving Repr, BEq, DecidableEq

structure Op where
  kind : OpKind
  lhs : Nat
  rhs : Nat
  deriving Repr, BEq, DecidableEq

structure LinearDAG where
  ops : List Op
  out : List Nat
  deriving Repr, BEq, DecidableEq

def applyOp : OpKind → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def matVec (W : List (List Int)) (x : List Int) : List Int :=
  W.map (fun row => dot row x)

/-- Acyclicity check: op at register `idx` only reads registers `< idx`. -/
def opsAcyclic (nextReg : Nat) : List Op → Bool
  | [] => true
  | op :: rest => (op.lhs < nextReg) && (op.rhs < nextReg) && opsAcyclic (nextReg + 1) rest

/-- Concrete evaluation of a linear DAG on integer vector `x`. -/
def evalOps (regs : List Int) : List Op → Option (List Int)
  | [] => some regs
  | op :: rest =>
    match regs[op.lhs]?, regs[op.rhs]? with
    | some a, some b => evalOps (regs ++ [applyOp op.kind a b]) rest
    | _, _ => none

def evalDAG (p : LinearDAG) (x : List Int) : Option (List Int) :=
  match evalOps x p.ops with
  | none => none
  | some regs =>
    p.out.foldr (fun idx acc =>
      match regs[idx]?, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some [])

/-- Basis vector `e_j` of length `n`. -/
def basisVec (n j : Nat) : List Int :=
  (List.range n).map (fun i => if i == j then 1 else 0)

/-- Symbolic coefficient row tracking through `ops`. -/
def symEvalOps (rows : List (List Int)) : List Op → Option (List (List Int))
  | [] => some rows
  | op :: rest =>
    match rows[op.lhs]?, rows[op.rhs]? with
    | some ra, some rb =>
      symEvalOps (rows ++ [List.zipWith (applyOp op.kind) ra rb]) rest
    | _, _ => none

/-- Initial symbolic basis `[e_0, ..., e_{n-1}]`. -/
def initBasis (n : Nat) : List (List Int) :=
  (List.range n).map (basisVec n)

/-- L1 norm of an integer coefficient row. -/
def rowL1 : List Int → Nat
  | [] => 0
  | a :: as => a.natAbs + rowL1 as

/-- Executable checker verifying:
    1. `p.ops.length ≤ maxOps`, `p.out.length = W.length`, `opsAcyclic numInputs p.ops`.
    2. Symbolic execution reproduces every row of `W` exactly.
    3. Every intermediate register has L1 norm `≤ maxL1` (so for `|x_j| ≤ B`,
       every intermediate value satisfies `|reg| ≤ maxL1 * B`, proving bounded-width
       overflow freedom!).
    4. Exact binary op count equals `expectedCost`. -/
def checkLinearDAG
    (numInputs maxOps maxL1 : Nat)
    (W : List (List Int))
    (p : LinearDAG)
    (expectedCost : Nat) : Bool :=
  (p.ops.length <= maxOps) &&
  (p.ops.length == expectedCost) &&
  (p.out.length == W.length) &&
  opsAcyclic numInputs p.ops &&
  match symEvalOps (initBasis numInputs) p.ops with
  | none => false
  | some rows =>
    rows.all (fun r => r.length == numInputs && Nat.ble (rowL1 r) maxL1) &&
    (p.out.zip W).all (fun pair =>
      match rows[pair.1]? with
      | some r => r == pair.2
      | none => false)

-- ============================================================================
-- Soundness theorems
-- ============================================================================

theorem dot_zipWith_applyOp (k : OpKind) (a b x : List Int)
    (ha : a.length = x.length) (hb : b.length = x.length) :
    dot (List.zipWith (applyOp k) a b) x = applyOp k (dot a x) (dot b x) := by
  induction a generalizing b x with
  | nil =>
    cases x with
    | nil => cases b <;> cases k <;> simp [dot, applyOp]
    | cons _ _ => simp at ha
  | cons a0 as ih =>
    cases x with
    | nil => simp at ha
    | cons x0 xs =>
      cases b with
      | nil => simp at hb
      | cons b0 bs =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        simp only [List.zipWith_cons_cons, dot]
        rw [ih bs xs ha hb]
        cases k <;> simp [applyOp, Int.add_mul, Int.sub_mul] <;> omega

private theorem dot_basisVec_aux (n j : Nat) (x : List Int) (offset : Nat)
    (hx : x.length = n) :
    dot ((List.range' offset n).map (fun i => if i == j then (1 : Int) else 0)) x =
    if offset ≤ j ∧ j < offset + n then x.getD (j - offset) 0 else 0 := by
  induction n generalizing x offset with
  | zero =>
    cases x with
    | nil => simp [dot]
    | cons _ _ => simp at hx
  | succ m ih =>
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      simp only [List.range', List.map_cons, dot]
      rw [ih xs (offset + 1) hx]
      by_cases heq : offset = j
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Int.one_mul]
        have hnot : ¬ (offset + 1 ≤ offset ∧ offset < offset + 1 + m) := by omega
        have hin : offset ≤ offset ∧ offset < offset + (m + 1) := by omega
        simp [hnot, hin]
      · have hbeq : (offset == j) = false := by
          cases h : (offset == j)
          · rfl
          · exact absurd (eq_of_beq h) heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add]
        by_cases h1 : offset + 1 ≤ j ∧ j < offset + 1 + m
        · have h2 : offset ≤ j ∧ j < offset + (m + 1) := by omega
          simp only [h1, h2, ↓reduceIte]
          have hsub : j - offset = (j - (offset + 1)) + 1 := by omega
          rw [hsub]
          rfl
        · have h2 : ¬ (offset ≤ j ∧ j < offset + (m + 1)) := by omega
          simp [h1, h2]

theorem dot_basisVec (x : List Int) (j : Nat) (hj : j < x.length) :
    dot (basisVec x.length j) x = x[j]'hj := by
  unfold basisVec
  rw [List.range_eq_range', dot_basisVec_aux x.length j x 0 rfl]
  simp [hj, List.getD]

private theorem dot_natAbs_le (row x : List Int) (bound : Nat)
    (hx : ∀ v ∈ x, v.natAbs ≤ bound) :
    (dot row x).natAbs ≤ rowL1 row * bound := by
  induction row generalizing x with
  | nil => simp [dot, rowL1]
  | cons a as ih =>
    cases x with
    | nil => simp [dot, rowL1]
    | cons v vs =>
      simp only [dot, rowL1]
      have hv : v.natAbs ≤ bound := hx v (List.mem_cons_self _ _)
      have hvs : ∀ w ∈ vs, w.natAbs ≤ bound := fun w hw => hx w (List.mem_cons_of_mem _ hw)
      have hih := ih vs hvs
      have htri := Int.natAbs_add_le (a * v) (dot as vs)
      have hmul := Int.natAbs_mul a v
      have hle1 := Nat.mul_le_mul_left a.natAbs hv
      have hdist := Nat.add_mul a.natAbs (rowL1 as) bound
      omega

private theorem mem_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; exact List.mem_cons_self _ _
    | succ k => exact List.mem_cons_of_mem _ (ih (by simpa using h))

private theorem evalOps_sym_agree (x : List Int) (ops : List Op)
    (rows : List (List Int)) (regs : List Int)
    (hrel : regs = rows.map (fun r => dot r x))
    (hrowlen : ∀ r ∈ rows, r.length = x.length) :
    ∀ srows, symEvalOps rows ops = some srows →
      evalOps regs ops = some (srows.map (fun r => dot r x)) ∧
      (∀ r ∈ srows, r.length = x.length) := by
  induction ops generalizing rows regs with
  | nil =>
    intro srows hs
    simp only [symEvalOps, Option.some.injEq] at hs
    subst hs
    exact ⟨by simp [evalOps, hrel], hrowlen⟩
  | cons op rest ih =>
    intro srows hs
    simp only [symEvalOps] at hs
    cases hl : rows[op.lhs]? with
    | none => rw [hl] at hs; cases hs
    | some ra =>
      rw [hl] at hs
      cases hr : rows[op.rhs]? with
      | none => rw [hr] at hs; cases hs
      | some rb =>
        rw [hr] at hs
        have hregs_l : regs[op.lhs]? = some (dot ra x) := by
          rw [hrel, List.getElem?_map, hl]; rfl
        have hregs_r : regs[op.rhs]? = some (dot rb x) := by
          rw [hrel, List.getElem?_map, hr]; rfl
        have hra_mem : ra ∈ rows := mem_of_getElem?_eq_some hl
        have hrb_mem : rb ∈ rows := mem_of_getElem?_eq_some hr
        have hra_len : ra.length = x.length := hrowlen ra hra_mem
        have hrb_len : rb.length = x.length := hrowlen rb hrb_mem
        have hdot_eq := dot_zipWith_applyOp op.kind ra rb x hra_len hrb_len
        have hrel' : regs ++ [applyOp op.kind (dot ra x) (dot rb x)] =
            (rows ++ [List.zipWith (applyOp op.kind) ra rb]).map (fun r => dot r x) := by
          rw [List.map_append, List.map_singleton, hrel, hdot_eq]
        have hrowlen' : ∀ r ∈ rows ++ [List.zipWith (applyOp op.kind) ra rb], r.length = x.length := by
          intro r hr_mem
          simp only [List.mem_append, List.mem_singleton] at hr_mem
          rcases hr_mem with h1 | rfl
          · exact hrowlen r h1
          · simp [hra_len, hrb_len]
        simp only [evalOps, hregs_l, hregs_r]
        exact ih (rows ++ [List.zipWith (applyOp op.kind) ra rb])
          (regs ++ [applyOp op.kind (dot ra x) (dot rb x)]) hrel' hrowlen' srows hs

private theorem foldr_out_eq (out : List Nat) (W : List (List Int))
    (srows : List (List Int)) (x : List Int)
    (hlen : out.length = W.length)
    (hall : (out.zip W).all (fun pair =>
      match srows[pair.1]? with
      | some r => r == pair.2
      | none => false) = true) :
    out.foldr (fun idx acc =>
      match (srows.map (fun r => dot r x))[idx]?, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some []) = some (matVec W x) := by
  induction out generalizing W with
  | nil =>
    cases W with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons idx rest ih =>
    cases W with
    | nil => simp at hlen
    | cons wrow wrest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      rcases hall with ⟨hhead, htail⟩
      cases hget : srows[idx]? with
      | none => rw [hget] at hhead; cases hhead
      | some r =>
        rw [hget] at hhead
        have hrw : r = wrow := eq_of_beq hhead
        subst hrw
        simp only [List.foldr_cons, matVec, List.map_cons]
        rw [ih wrest hlen htail]
        simp [List.getElem?_map, hget, matVec]

/-- **Master Soundness Theorem (`checkLinearDAG_sound`)**:
    Acceptance proves exact extensional equivalence `evalDAG p x = some (matVec W x)`
    for EVERY integer input vector `x` of length `numInputs`, exact op count
    `p.ops.length = expectedCost`, AND bounded intermediate register magnitude
    `|v| ≤ maxL1 * bound` whenever every input satisfies `|x_j| ≤ bound`! -/
theorem checkLinearDAG_sound
    (numInputs maxOps maxL1 : Nat)
    (W : List (List Int))
    (p : LinearDAG)
    (expectedCost : Nat)
    (h : checkLinearDAG numInputs maxOps maxL1 W p expectedCost = true) :
    p.ops.length ≤ maxOps ∧
    p.ops.length = expectedCost ∧
    opsAcyclic numInputs p.ops = true ∧
    (∀ x : List Int, x.length = numInputs → evalDAG p x = some (matVec W x)) ∧
    (∀ (x : List Int) (bound : Nat), x.length = numInputs →
      (∀ v ∈ x, v.natAbs ≤ bound) →
      ∃ regs, evalOps x p.ops = some regs ∧ ∀ v ∈ regs, v.natAbs ≤ maxL1 * bound) := by
  simp only [checkLinearDAG, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hmax, hcost⟩, houtlen⟩, hacyc⟩, hmatch⟩
  cases hsym : symEvalOps (initBasis numInputs) p.ops with
  | none => rw [hsym] at hmatch; cases hmatch
  | some srows =>
    rw [hsym] at hmatch
    simp only [Bool.and_eq_true] at hmatch
    rcases hmatch with ⟨hbounds, houtmatch⟩
    have hinit_len : ∀ r ∈ initBasis numInputs, r.length = numInputs := by
      intro r hr
      simp only [initBasis, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨j, _, rfl⟩
      simp [basisVec]
    have hinit_eval : ∀ x : List Int, x.length = numInputs →
        x = (initBasis numInputs).map (fun r => dot r x) := by
      intro x hx
      apply List.ext_getElem
      · simp [initBasis, hx]
      · intro i hi1 hi2
        have hin : i < numInputs := by omega
        simp only [initBasis, List.map_map, Function.comp_def, List.getElem_map, List.getElem_range]
        rw [← hx]
        exact (dot_basisVec x i hi1).symm
    refine ⟨hmax, hcost, hacyc, ?_, ?_⟩
    · intro x hx
      have ⟨heval, _⟩ := evalOps_sym_agree x p.ops (initBasis numInputs) x
        (hinit_eval x hx) (fun r hr => (hinit_len r hr).trans hx.symm) srows hsym
      unfold evalDAG
      rw [heval]
      exact foldr_out_eq p.out W srows x houtlen houtmatch
    · intro x bound hx hxb
      have ⟨heval, _⟩ := evalOps_sym_agree x p.ops (initBasis numInputs) x
        (hinit_eval x hx) (fun r hr => (hinit_len r hr).trans hx.symm) srows hsym
      refine ⟨srows.map (fun r => dot r x), heval, ?_⟩
      intro v hv
      simp only [List.mem_map] at hv
      rcases hv with ⟨r, hr_mem, rfl⟩
      simp only [List.all_eq_true, Bool.and_eq_true, Nat.ble_eq] at hbounds
      have hl1 : rowL1 r ≤ maxL1 := (hbounds r hr_mem).2
      have hdot := dot_natAbs_le r x bound hxb
      have hmul := Nat.mul_le_mul_right bound hl1
      omega

end RaceToZero.Families.ArithmeticCircuit
