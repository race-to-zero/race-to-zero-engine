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

-- ============================================================================
-- Part B: General Integer Arithmetic DAG (`ArithOp`, `ArithDAG`, `checkArithDAG`)
-- Supports `add`, `sub`, `neg`, `mul`, `scale` with exact symbolic multivariate
-- polynomial equivalence across all integer inputs (`S01..S03`, `I01,I02,I05,I06`,
-- `N02,N06`, `H05,H07,H08`, `K04,K08`).
-- ============================================================================

inductive ArithOp where
  | add (lhs rhs : Nat)
  | sub (lhs rhs : Nat)
  | neg (src : Nat)
  | mul (lhs rhs : Nat)
  | scale (coeff : Int) (src : Nat)
  deriving Repr, BEq, DecidableEq

structure ArithDAG where
  ops : List ArithOp
  out : List Nat
  deriving Repr, BEq, DecidableEq

/-- Count exact `.mul` operations in `ops`. -/
def arithMulCount : List ArithOp → Nat
  | [] => 0
  | .mul _ _ :: rest => 1 + arithMulCount rest
  | _ :: rest => arithMulCount rest

/-- Count exact additive operations (`.add`, `.sub`, `.neg`) in `ops`. -/
def arithAddSubCount : List ArithOp → Nat
  | [] => 0
  | .add _ _ :: rest => 1 + arithAddSubCount rest
  | .sub _ _ :: rest => 1 + arithAddSubCount rest
  | .neg _ :: rest => 1 + arithAddSubCount rest
  | _ :: rest => arithAddSubCount rest

/-- Count exact `.scale` operations in `ops`. -/
def arithScaleCount : List ArithOp → Nat
  | [] => 0
  | .scale _ _ :: rest => 1 + arithScaleCount rest
  | _ :: rest => arithScaleCount rest

/-- Acyclicity check: every operand register index is strictly `< nextReg`. -/
def arithOpsAcyclic (nextReg : Nat) : List ArithOp → Bool
  | [] => true
  | .add l r :: rest => (l < nextReg) && (r < nextReg) && arithOpsAcyclic (nextReg + 1) rest
  | .sub l r :: rest => (l < nextReg) && (r < nextReg) && arithOpsAcyclic (nextReg + 1) rest
  | .neg s :: rest => (s < nextReg) && arithOpsAcyclic (nextReg + 1) rest
  | .mul l r :: rest => (l < nextReg) && (r < nextReg) && arithOpsAcyclic (nextReg + 1) rest
  | .scale _ s :: rest => (s < nextReg) && arithOpsAcyclic (nextReg + 1) rest

/-- Check all `.scale` coefficients have `|coeff| ≤ maxCoeffAbs`. -/
def arithScalesBounded (maxCoeffAbs : Nat) : List ArithOp → Bool
  | [] => true
  | .scale c _ :: rest => decide (c.natAbs ≤ maxCoeffAbs) && arithScalesBounded maxCoeffAbs rest
  | _ :: rest => arithScalesBounded maxCoeffAbs rest

/-- Concrete evaluation of a single `ArithOp` on register file `regs`. -/
def evalArithOp (regs : List Int) : ArithOp → Option Int
  | .add l r =>
    match regs[l]?, regs[r]? with
    | some a, some b => some (a + b)
    | _, _ => none
  | .sub l r =>
    match regs[l]?, regs[r]? with
    | some a, some b => some (a - b)
    | _, _ => none
  | .neg s =>
    match regs[s]? with
    | some a => some (-a)
    | none => none
  | .mul l r =>
    match regs[l]?, regs[r]? with
    | some a, some b => some (a * b)
    | _, _ => none
  | .scale c s =>
    match regs[s]? with
    | some a => some (c * a)
    | none => none

/-- Concrete evaluation of an `ArithOp` sequence starting from `regs`. -/
def evalArithOps (regs : List Int) : List ArithOp → Option (List Int)
  | [] => some regs
  | op :: rest =>
    match evalArithOp regs op with
    | some v => evalArithOps (regs ++ [v]) rest
    | none => none

/-- Concrete evaluation of an `ArithDAG` on input vector `x`. -/
def evalArithDAG (p : ArithDAG) (x : List Int) : Option (List Int) :=
  match evalArithOps x p.ops with
  | none => none
  | some regs =>
    p.out.foldr (fun idx acc =>
      match regs[idx]?, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some [])

-- Exact canonical sparse multivariate integer polynomials for universal soundness.

/-- A monomial is a sorted list of input variable indices; a polynomial is a list
    of `(monomial, coefficient)` terms. -/
abbrev Poly := List (List Nat × Int)

def evalMon (x : List Int) : List Nat → Int
  | [] => 1
  | i :: is => x.getD i 0 * evalMon x is

def evalPoly (x : List Int) : Poly → Int
  | [] => 0
  | (m, c) :: ts => c * evalMon x m + evalPoly x ts

def mergeMonFuel : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, [], bs => bs
  | _ + 1, as, [] => as
  | fuel + 1, a :: as, b :: bs =>
    if a ≤ b then a :: mergeMonFuel fuel as (b :: bs)
    else b :: mergeMonFuel fuel (a :: as) bs

def mergeMon (m1 m2 : List Nat) : List Nat :=
  mergeMonFuel (m1.length + m2.length) m1 m2

def monLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else monLt as bs

/-- Insert `(m, c)` into a canonical polynomial, merging equal monomials and
    dropping zero-coefficient terms. -/
def insertTerm (m : List Nat) (c : Int) : Poly → Poly
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := c + c'
      if s == 0 then rest else (m', s) :: rest
    else if monLt m m' then
      if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: insertTerm m c rest

def polyAdd (p q : Poly) : Poly :=
  q.foldl (fun acc t => insertTerm t.1 t.2 acc) p

def polyScale (k : Int) (p : Poly) : Poly :=
  if k == 0 then []
  else p.foldl (fun acc t => insertTerm t.1 (k * t.2) acc) []

def polyNeg (p : Poly) : Poly :=
  polyScale (-1) p

def polySub (p q : Poly) : Poly :=
  polyAdd p (polyNeg q)

def polyMul (p q : Poly) : Poly :=
  p.foldl (fun acc t1 =>
    q.foldl (fun acc2 t2 => insertTerm (mergeMon t1.1 t2.1) (t1.2 * t2.2) acc2) acc) []

/-- Canonical initial variable polynomials `[x_0, x_1, ..., x_{n-1}]`. -/
def initPolyBasis (n : Nat) : List Poly :=
  (List.range n).map (fun i => [([i], 1)])

/-- Lift a linear coefficient row `row` into a canonical degree-1 polynomial. -/
def linearRowToPoly (row : List Int) : Poly :=
  ((List.range row.length).zip row).foldl (fun acc p => insertTerm [p.1] p.2 acc) []

/-- Symbolic polynomial execution of a single `ArithOp`. -/
def symEvalArithOp (polys : List Poly) : ArithOp → Option Poly
  | .add l r =>
    match polys[l]?, polys[r]? with
    | some pa, some pb => some (polyAdd pa pb)
    | _, _ => none
  | .sub l r =>
    match polys[l]?, polys[r]? with
    | some pa, some pb => some (polySub pa pb)
    | _, _ => none
  | .neg s =>
    match polys[s]? with
    | some pa => some (polyNeg pa)
    | none => none
  | .mul l r =>
    match polys[l]?, polys[r]? with
    | some pa, some pb => some (polyMul pa pb)
    | _, _ => none
  | .scale c s =>
    match polys[s]? with
    | some pa => some (polyScale c pa)
    | none => none

/-- Symbolic polynomial execution of an `ArithOp` sequence. -/
def symEvalArithOps (polys : List Poly) : List ArithOp → Option (List Poly)
  | [] => some polys
  | op :: rest =>
    match symEvalArithOp polys op with
    | some p => symEvalArithOps (polys ++ [p]) rest
    | none => none

/-- Executable checker for general integer arithmetic DAGs (`checkArithDAG`):
    verifies op budget, exact multiply count `expectedMuls`, exact add/sub/neg
    count `expectedAddSubs`, bounded `.scale` coefficients, acyclicity, and
    exact symbolic polynomial equivalence to `targetPolys` (normalised canonically). -/
def checkArithDAG
    (numInputs maxOps maxMuls maxAddSubs maxCoeffAbs : Nat)
    (targetPolys : List Poly)
    (p : ArithDAG)
    (expectedMuls expectedAddSubs : Nat) : Bool :=
  (p.ops.length <= maxOps) &&
  (arithMulCount p.ops <= maxMuls) &&
  (arithMulCount p.ops == expectedMuls) &&
  (arithAddSubCount p.ops <= maxAddSubs) &&
  (arithAddSubCount p.ops == expectedAddSubs) &&
  (p.out.length == targetPolys.length) &&
  arithOpsAcyclic numInputs p.ops &&
  arithScalesBounded maxCoeffAbs p.ops &&
  match symEvalArithOps (initPolyBasis numInputs) p.ops with
  | none => false
  | some spolys =>
    (p.out.zip targetPolys).all (fun pair =>
      match spolys[pair.1]? with
      | some sp => sp == pair.2
      | none => false)

-- Soundness proofs for symbolic polynomial evaluation

private theorem evalMon_mergeMonFuel (x : List Int) (fuel : Nat) (m1 m2 : List Nat)
    (hfuel : m1.length + m2.length ≤ fuel) :
    evalMon x (mergeMonFuel fuel m1 m2) = evalMon x m1 * evalMon x m2 := by
  induction fuel generalizing m1 m2 with
  | zero =>
    have h1 : m1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : m2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2
    simp [mergeMonFuel, evalMon]
  | succ f ih =>
    cases m1 with
    | nil => simp [mergeMonFuel, evalMon]
    | cons a as =>
      cases m2 with
      | nil => simp [mergeMonFuel, evalMon]
      | cons b bs =>
        simp only [mergeMonFuel]
        split
        · simp only [evalMon]
          rw [ih as (b :: bs) (by simp at hfuel ⊢; omega)]
          simp only [evalMon]
          rw [Int.mul_assoc]
        · simp only [evalMon]
          rw [ih (a :: as) bs (by simp at hfuel ⊢; omega)]
          simp only [evalMon]
          rw [← Int.mul_assoc, Int.mul_comm (x.getD b 0) (x.getD a 0 * evalMon x as), Int.mul_assoc]

private theorem evalMon_mergeMon (x : List Int) (m1 m2 : List Nat) :
    evalMon x (mergeMon m1 m2) = evalMon x m1 * evalMon x m2 :=
  evalMon_mergeMonFuel x (m1.length + m2.length) m1 m2 (Nat.le_refl _)

private theorem evalPoly_insertTerm (x : List Int) (m : List Nat) (c : Int) (p : Poly) :
    evalPoly x (insertTerm m c p) = c * evalMon x m + evalPoly x p := by
  induction p with
  | nil =>
    unfold insertTerm
    by_cases hc : c = 0
    · subst hc; simp [evalPoly]
    · have hb : (c == 0) = false := by
        cases h : (c == 0)
        · rfl
        · exact absurd (eq_of_beq h) hc
      simp [hb, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩
    unfold insertTerm
    by_cases hmeq : m = m'
    · subst hmeq
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : c + c' = 0
      · have hbs : ((c + c') == 0) = true := by simp [hs]
        simp only [hbs, ↓reduceIte, evalPoly]
        have hmul : (c + c') * evalMon x m = 0 := by rw [hs, Int.zero_mul]
        rw [Int.add_mul] at hmul
        omega
      · have hbs : ((c + c') == 0) = false := by
          cases h : ((c + c') == 0)
          · rfl
          · exact absurd (eq_of_beq h) hs
        simp only [hbs, Bool.false_eq_true, ↓reduceIte, evalPoly]
        rw [Int.add_mul]
        omega
    · have hbm : (m == m') = false := by
        cases h : (m == m')
        · rfl
        · exact absurd (eq_of_beq h) hmeq
      simp only [hbm, Bool.false_eq_true, ↓reduceIte]
      split
      · by_cases hc : c = 0
        · subst hc; simp [evalPoly]
        · have hb : (c == 0) = false := by
            cases h : (c == 0)
            · rfl
            · exact absurd (eq_of_beq h) hc
          simp only [hb, Bool.false_eq_true, ↓reduceIte, evalPoly]
      · simp only [evalPoly, ih]
        omega

private theorem evalPoly_polyAdd (x : List Int) (p q : Poly) :
    evalPoly x (polyAdd p q) = evalPoly x p + evalPoly x q := by
  unfold polyAdd
  induction q generalizing p with
  | nil => simp [evalPoly]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [List.foldl_cons, evalPoly]
    rw [ih (insertTerm m c p), evalPoly_insertTerm]
    omega

private theorem evalPoly_polyScale_aux (x : List Int) (k : Int) (acc p : Poly) :
    evalPoly x (p.foldl (fun a t => insertTerm t.1 (k * t.2) a) acc) =
    evalPoly x acc + k * evalPoly x p := by
  induction p generalizing acc with
  | nil => simp [evalPoly]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [List.foldl_cons, evalPoly]
    rw [ih (insertTerm m (k * c) acc), evalPoly_insertTerm, Int.mul_add, Int.mul_assoc]
    omega

private theorem evalPoly_polyScale (x : List Int) (k : Int) (p : Poly) :
    evalPoly x (polyScale k p) = k * evalPoly x p := by
  unfold polyScale
  by_cases hk : k = 0
  · subst hk; simp [evalPoly]
  · have hb : (k == 0) = false := by
      cases h : (k == 0)
      · rfl
      · exact absurd (eq_of_beq h) hk
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [evalPoly_polyScale_aux]
    simp [evalPoly]

private theorem evalPoly_polyNeg (x : List Int) (p : Poly) :
    evalPoly x (polyNeg p) = -evalPoly x p := by
  unfold polyNeg
  rw [evalPoly_polyScale]
  omega

private theorem evalPoly_polySub (x : List Int) (p q : Poly) :
    evalPoly x (polySub p q) = evalPoly x p - evalPoly x q := by
  unfold polySub
  rw [evalPoly_polyAdd, evalPoly_polyNeg]
  omega

private theorem evalPoly_polyMul_inner (x : List Int) (m1 : List Nat) (c1 : Int) (acc q : Poly) :
    evalPoly x (q.foldl (fun a t2 => insertTerm (mergeMon m1 t2.1) (c1 * t2.2) a) acc) =
    evalPoly x acc + (c1 * evalMon x m1) * evalPoly x q := by
  induction q generalizing acc with
  | nil => simp [evalPoly]
  | cons t2 ts ih =>
    rcases t2 with ⟨m2, c2⟩
    simp only [List.foldl_cons, evalPoly]
    rw [ih, evalPoly_insertTerm, evalMon_mergeMon, Int.mul_add]
    have hterm : (c1 * c2) * (evalMon x m1 * evalMon x m2) =
        (c1 * evalMon x m1) * (c2 * evalMon x m2) := by
      rw [Int.mul_assoc c1 c2 _, ← Int.mul_assoc c2 (evalMon x m1) _,
          Int.mul_comm c2 (evalMon x m1), Int.mul_assoc (evalMon x m1) c2 _,
          ← Int.mul_assoc c1 (evalMon x m1) _]
    omega

private theorem evalPoly_polyMul_outer (x : List Int) (acc p q : Poly) :
    evalPoly x (p.foldl (fun a t1 =>
      q.foldl (fun a2 t2 => insertTerm (mergeMon t1.1 t2.1) (t1.2 * t2.2) a2) a) acc) =
    evalPoly x acc + evalPoly x p * evalPoly x q := by
  induction p generalizing acc with
  | nil => simp [evalPoly]
  | cons t1 ts ih =>
    rcases t1 with ⟨m1, c1⟩
    simp only [List.foldl_cons, evalPoly]
    rw [ih, evalPoly_polyMul_inner, Int.add_mul]
    omega

private theorem evalPoly_polyMul (x : List Int) (p q : Poly) :
    evalPoly x (polyMul p q) = evalPoly x p * evalPoly x q := by
  unfold polyMul
  rw [evalPoly_polyMul_outer]
  simp [evalPoly]

private theorem evalArithOps_sym_agree (x : List Int) (ops : List ArithOp)
    (polys : List Poly) (regs : List Int)
    (hrel : regs = polys.map (evalPoly x)) :
    ∀ spolys, symEvalArithOps polys ops = some spolys →
      evalArithOps regs ops = some (spolys.map (evalPoly x)) := by
  induction ops generalizing polys regs with
  | nil =>
    intro spolys hs
    simp only [symEvalArithOps, Option.some.injEq] at hs
    subst hs
    simp [evalArithOps, hrel]
  | cons op rest ih =>
    intro spolys hs
    simp only [symEvalArithOps] at hs
    cases hop : symEvalArithOp polys op with
    | none => rw [hop] at hs; cases hs
    | some p =>
      rw [hop] at hs
      have hstep : evalArithOp regs op = some (evalPoly x p) := by
        cases op with
        | add l r =>
          simp only [symEvalArithOp] at hop
          cases hl : polys[l]? with
          | none => rw [hl] at hop; cases hop
          | some pa =>
            rw [hl] at hop
            cases hr : polys[r]? with
            | none => rw [hr] at hop; cases hop
            | some pb =>
              rw [hr, Option.some.injEq] at hop
              subst hop
              simp [evalArithOp, hrel, List.getElem?_map, hl, hr, evalPoly_polyAdd]
        | sub l r =>
          simp only [symEvalArithOp] at hop
          cases hl : polys[l]? with
          | none => rw [hl] at hop; cases hop
          | some pa =>
            rw [hl] at hop
            cases hr : polys[r]? with
            | none => rw [hr] at hop; cases hop
            | some pb =>
              rw [hr, Option.some.injEq] at hop
              subst hop
              simp [evalArithOp, hrel, List.getElem?_map, hl, hr, evalPoly_polySub]
        | neg s =>
          simp only [symEvalArithOp] at hop
          cases hs' : polys[s]? with
          | none => rw [hs'] at hop; cases hop
          | some pa =>
            rw [hs', Option.some.injEq] at hop
            subst hop
            simp [evalArithOp, hrel, List.getElem?_map, hs', evalPoly_polyNeg]
        | mul l r =>
          simp only [symEvalArithOp] at hop
          cases hl : polys[l]? with
          | none => rw [hl] at hop; cases hop
          | some pa =>
            rw [hl] at hop
            cases hr : polys[r]? with
            | none => rw [hr] at hop; cases hop
            | some pb =>
              rw [hr, Option.some.injEq] at hop
              subst hop
              simp [evalArithOp, hrel, List.getElem?_map, hl, hr, evalPoly_polyMul]
        | scale c s =>
          simp only [symEvalArithOp] at hop
          cases hs' : polys[s]? with
          | none => rw [hs'] at hop; cases hop
          | some pa =>
            rw [hs', Option.some.injEq] at hop
            subst hop
            simp [evalArithOp, hrel, List.getElem?_map, hs', evalPoly_polyScale]
      simp only [evalArithOps, hstep]
      have hrel' : regs ++ [evalPoly x p] = (polys ++ [p]).map (evalPoly x) := by
        rw [List.map_append, List.map_singleton, hrel]
      exact ih (polys ++ [p]) (regs ++ [evalPoly x p]) hrel' spolys hs

private theorem foldr_arith_out_eq (out : List Nat) (targetPolys : List Poly)
    (spolys : List Poly) (x : List Int)
    (hlen : out.length = targetPolys.length)
    (hall : (out.zip targetPolys).all (fun pair =>
      match spolys[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = true) :
    out.foldr (fun idx acc =>
      match (spolys.map (evalPoly x))[idx]?, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some []) = some (targetPolys.map (evalPoly x)) := by
  induction out generalizing targetPolys with
  | nil =>
    cases targetPolys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons idx rest ih =>
    cases targetPolys with
    | nil => simp at hlen
    | cons tp trest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      rcases hall with ⟨hhead, htail⟩
      cases hget : spolys[idx]? with
      | none => rw [hget] at hhead; cases hhead
      | some sp =>
        rw [hget] at hhead
        have hsp : sp = tp := eq_of_beq hhead
        subst hsp
        simp only [List.foldr_cons, List.map_cons]
        rw [ih trest hlen htail]
        simp [List.getElem?_map, hget]

/-- **Master Soundness Theorem (`checkArithDAG_sound`)**:
    Acceptance proves bounded total ops, exact multiply count `expectedMuls`,
    exact add/sub/neg count `expectedAddSubs`, acyclicity, bounded `.scale`
    coefficients, AND universal exact polynomial equivalence
    `∀ x, x.length = numInputs → evalArithDAG p x = some (targetPolys.map (evalPoly x))`
    across ALL integer input vectors `x`! -/
theorem checkArithDAG_sound
    (numInputs maxOps maxMuls maxAddSubs maxCoeffAbs : Nat)
    (targetPolys : List Poly)
    (p : ArithDAG)
    (expectedMuls expectedAddSubs : Nat)
    (h : checkArithDAG numInputs maxOps maxMuls maxAddSubs maxCoeffAbs
          targetPolys p expectedMuls expectedAddSubs = true) :
    p.ops.length ≤ maxOps ∧
    arithMulCount p.ops ≤ maxMuls ∧
    arithMulCount p.ops = expectedMuls ∧
    arithAddSubCount p.ops ≤ maxAddSubs ∧
    arithAddSubCount p.ops = expectedAddSubs ∧
    arithOpsAcyclic numInputs p.ops = true ∧
    arithScalesBounded maxCoeffAbs p.ops = true ∧
    (∀ x : List Int, x.length = numInputs →
      evalArithDAG p x = some (targetPolys.map (evalPoly x))) := by
  simp only [checkArithDAG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hmaxOps, hmaxMuls⟩, hexpMuls⟩, hmaxAdds⟩, hexpAdds⟩, houtlen⟩, hacyc⟩, hsc⟩, hmatch⟩
  cases hsym : symEvalArithOps (initPolyBasis numInputs) p.ops with
  | none => rw [hsym] at hmatch; cases hmatch
  | some spolys =>
    rw [hsym] at hmatch
    refine ⟨hmaxOps, hmaxMuls, hexpMuls, hmaxAdds, hexpAdds, hacyc, hsc, ?_⟩
    intro x hx
    have hinit : x = (initPolyBasis numInputs).map (evalPoly x) := by
      have hget : ∀ (l : List Int) (idx : Nat) (hidx : idx < l.length), l[idx]'hidx = l.getD idx 0 := by
        intro l
        induction l with
        | nil => intro _ h; simp at h
        | cons a as ih =>
          intro idx hidx
          cases idx with
          | zero => rfl
          | succ k => exact ih k (by simp at hidx; omega)
      apply List.ext_getElem
      · simp [initPolyBasis, hx]
      · intro i hi1 hi2
        simp only [initPolyBasis, List.map_map, Function.comp_def, List.getElem_map,
          List.getElem_range, evalPoly, evalMon, Int.one_mul, Int.mul_one, Int.add_zero]
        exact hget x i hi1
    have heval := evalArithOps_sym_agree x p.ops (initPolyBasis numInputs) x hinit spolys hsym
    unfold evalArithDAG
    rw [heval]
    exact foldr_arith_out_eq p.out targetPolys spolys x houtlen hmatch

/-- Linear-time witness checker for a single `ArithOp`: verifies `symEvalArithOp witness op = some witness[idx]`. -/
def checkArithWitnessOps (witness : List Poly) (idx : Nat) : List ArithOp → Bool
  | [] => true
  | op :: rest =>
    match symEvalArithOp witness op, witness[idx]? with
    | some p, some w => (p == w) && checkArithWitnessOps witness (idx + 1) rest
    | _, _ => false

/-- Linear-time witness-backed checker for general integer arithmetic DAGs.
    Avoids exponential re-evaluation of shared DAG nodes in kernel `by decide`
    by validating each step directly against its literal canonical polynomial in `witness`. -/
def checkArithDAGWitness
    (numInputs maxOps maxMuls maxAddSubs maxCoeffAbs : Nat)
    (targetPolys : List Poly)
    (p : ArithDAG)
    (witness : List Poly)
    (expectedMuls expectedAddSubs : Nat) : Bool :=
  (p.ops.length <= maxOps) &&
  (arithMulCount p.ops <= maxMuls) &&
  (arithMulCount p.ops == expectedMuls) &&
  (arithAddSubCount p.ops <= maxAddSubs) &&
  (arithAddSubCount p.ops == expectedAddSubs) &&
  (p.out.length == targetPolys.length) &&
  arithOpsAcyclic numInputs p.ops &&
  arithScalesBounded maxCoeffAbs p.ops &&
  (witness.length == numInputs + p.ops.length) &&
  (witness.take numInputs == initPolyBasis numInputs) &&
  checkArithWitnessOps witness numInputs p.ops &&
  (p.out.zip targetPolys).all (fun pair =>
    match witness[pair.1]? with
    | some sp => sp == pair.2
    | none => false)

private theorem getElem?_take_of_lt (l : List Poly) (k i : Nat) (hi : i < k) :
    (l.take k)[i]? = l[i]? := by
  simp [List.getElem?_take, hi]

private theorem take_succ_of_getElem? (l : List Poly) (k : Nat) (w : Poly)
    (h : l[k]? = some w) :
    l.take (k + 1) = l.take k ++ [w] := by
  induction l generalizing k with
  | nil => simp at h
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
    | succ k' =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (hd :: ·) (ih k' h)

private theorem evalArithOps_witness_agree (x : List Int) (witness : List Poly)
    (ops : List ArithOp) (k : Nat) (regs : List Int)
    (hrel : regs = (witness.take k).map (evalPoly x))
    (hacyc : arithOpsAcyclic k ops = true)
    (hwit : checkArithWitnessOps witness k ops = true) :
    evalArithOps regs ops = some ((witness.take (k + ops.length)).map (evalPoly x)) := by
  induction ops generalizing k regs with
  | nil =>
    simp [evalArithOps, hrel]
  | cons op rest ih =>
    simp only [checkArithWitnessOps] at hwit
    cases hsym : symEvalArithOp witness op with
    | none => rw [hsym] at hwit; cases hwit
    | some p =>
      rw [hsym] at hwit
      cases hwk : witness[k]? with
      | none => rw [hwk] at hwit; cases hwit
      | some w =>
        rw [hwk, Bool.and_eq_true] at hwit
        have hpw : p = w := eq_of_beq hwit.1
        subst hpw
        have hrest_wit : checkArithWitnessOps witness (k + 1) rest = true := hwit.2
        have hstep : evalArithOp regs op = some (evalPoly x p) := by
          cases op with
          | add l r =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp] at hsym
            cases hl : witness[l]? with
            | none => rw [hl] at hsym; cases hsym
            | some pa =>
              rw [hl] at hsym
              cases hr : witness[r]? with
              | none => rw [hr] at hsym; cases hsym
              | some pb =>
                rw [hr, Option.some.injEq] at hsym
                subst hsym
                have htl : (witness.take k)[l]? = some pa := (getElem?_take_of_lt witness k l hacyc.1.1).trans hl
                have htr : (witness.take k)[r]? = some pb := (getElem?_take_of_lt witness k r hacyc.1.2).trans hr
                simp [evalArithOp, hrel, List.getElem?_map, ← List.map_take, htl, htr, evalPoly_polyAdd]
          | sub l r =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp] at hsym
            cases hl : witness[l]? with
            | none => rw [hl] at hsym; cases hsym
            | some pa =>
              rw [hl] at hsym
              cases hr : witness[r]? with
              | none => rw [hr] at hsym; cases hsym
              | some pb =>
                rw [hr, Option.some.injEq] at hsym
                subst hsym
                have htl : (witness.take k)[l]? = some pa := (getElem?_take_of_lt witness k l hacyc.1.1).trans hl
                have htr : (witness.take k)[r]? = some pb := (getElem?_take_of_lt witness k r hacyc.1.2).trans hr
                simp [evalArithOp, hrel, List.getElem?_map, ← List.map_take, htl, htr, evalPoly_polySub]
          | neg s =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp] at hsym
            cases hs' : witness[s]? with
            | none => rw [hs'] at hsym; cases hsym
            | some pa =>
              rw [hs', Option.some.injEq] at hsym
              subst hsym
              have hts : (witness.take k)[s]? = some pa := (getElem?_take_of_lt witness k s hacyc.1).trans hs'
              simp [evalArithOp, hrel, List.getElem?_map, ← List.map_take, hts, evalPoly_polyNeg]
          | mul l r =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp] at hsym
            cases hl : witness[l]? with
            | none => rw [hl] at hsym; cases hsym
            | some pa =>
              rw [hl] at hsym
              cases hr : witness[r]? with
              | none => rw [hr] at hsym; cases hsym
              | some pb =>
                rw [hr, Option.some.injEq] at hsym
                subst hsym
                have htl : (witness.take k)[l]? = some pa := (getElem?_take_of_lt witness k l hacyc.1.1).trans hl
                have htr : (witness.take k)[r]? = some pb := (getElem?_take_of_lt witness k r hacyc.1.2).trans hr
                simp [evalArithOp, hrel, List.getElem?_map, ← List.map_take, htl, htr, evalPoly_polyMul]
          | scale c s =>
            simp only [arithOpsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
            simp only [symEvalArithOp] at hsym
            cases hs' : witness[s]? with
            | none => rw [hs'] at hsym; cases hsym
            | some pa =>
              rw [hs', Option.some.injEq] at hsym
              subst hsym
              have hts : (witness.take k)[s]? = some pa := (getElem?_take_of_lt witness k s hacyc.1).trans hs'
              simp [evalArithOp, hrel, List.getElem?_map, ← List.map_take, hts, evalPoly_polyScale]
        have hacyc_rest : arithOpsAcyclic (k + 1) rest = true := by
          cases op <;> simp only [arithOpsAcyclic, Bool.and_eq_true] at hacyc <;> exact hacyc.2
        have hrel' : regs ++ [evalPoly x p] = (witness.take (k + 1)).map (evalPoly x) := by
          rw [take_succ_of_getElem? witness k p hwk, List.map_append, List.map_singleton, hrel]
        simp only [evalArithOps, hstep]
        have hrec := ih (k + 1) (regs ++ [evalPoly x p]) hrel' hacyc_rest hrest_wit
        have hlen : (k + 1) + rest.length = k + (op :: rest).length := by
          simp only [List.length_cons]; omega
        rw [hlen] at hrec
        exact hrec

/-- **Master Soundness Theorem (`checkArithDAGWitness_sound`)**:
    Identical universal soundness guarantee as `checkArithDAG_sound`, verified
    in linear steps over the literal canonical polynomial witness. -/
theorem checkArithDAGWitness_sound
    (numInputs maxOps maxMuls maxAddSubs maxCoeffAbs : Nat)
    (targetPolys : List Poly)
    (p : ArithDAG)
    (witness : List Poly)
    (expectedMuls expectedAddSubs : Nat)
    (h : checkArithDAGWitness numInputs maxOps maxMuls maxAddSubs maxCoeffAbs
          targetPolys p witness expectedMuls expectedAddSubs = true) :
    p.ops.length ≤ maxOps ∧
    arithMulCount p.ops ≤ maxMuls ∧
    arithMulCount p.ops = expectedMuls ∧
    arithAddSubCount p.ops ≤ maxAddSubs ∧
    arithAddSubCount p.ops = expectedAddSubs ∧
    arithOpsAcyclic numInputs p.ops = true ∧
    arithScalesBounded maxCoeffAbs p.ops = true ∧
    (∀ x : List Int, x.length = numInputs →
      evalArithDAG p x = some (targetPolys.map (evalPoly x))) := by
  simp only [checkArithDAGWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmaxOps, hmaxMuls⟩, hexpMuls⟩, hmaxAdds⟩, hexpAdds⟩, houtlen⟩, hacyc⟩, hsc⟩, hwlen⟩, hinitw⟩, hwit⟩, hmatch⟩
  refine ⟨hmaxOps, hmaxMuls, hexpMuls, hmaxAdds, hexpAdds, hacyc, hsc, ?_⟩
  intro x hx
  have hinit : x = (witness.take numInputs).map (evalPoly x) := by
    rw [hinitw]
    have hget : ∀ (l : List Int) (idx : Nat) (hidx : idx < l.length), l[idx]'hidx = l.getD idx 0 := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a as ih =>
        intro idx hidx
        cases idx with
        | zero => rfl
        | succ k => exact ih k (by simp at hidx; omega)
    apply List.ext_getElem
    · simp [initPolyBasis, hx]
    · intro i hi1 hi2
      simp only [initPolyBasis, List.map_map, Function.comp_def, List.getElem_map,
        List.getElem_range, evalPoly, evalMon, Int.one_mul, Int.mul_one, Int.add_zero]
      exact hget x i hi1
  have heval := evalArithOps_witness_agree x witness p.ops numInputs x hinit hacyc hwit
  have htake_all : witness.take (numInputs + p.ops.length) = witness := by
    rw [← hwlen, List.take_length]
  rw [htake_all] at heval
  unfold evalArithDAG
  rw [heval]
  exact foldr_arith_out_eq p.out targetPolys witness x houtlen hmatch

-- Compositional per-op witness proof builders so Lean 4 kernel checks each
-- operation in O(1) isolated memory (no monolithic `by decide` over 100+ polys).

theorem checkArithWitnessOps_nil (witness : List Poly) (idx : Nat) :
    checkArithWitnessOps witness idx [] = true := rfl

theorem checkArithWitnessOps_append (witness : List Poly) (idx : Nat) (ops1 ops2 : List ArithOp)
    (h1 : checkArithWitnessOps witness idx ops1 = true)
    (h2 : checkArithWitnessOps witness (idx + ops1.length) ops2 = true) :
    checkArithWitnessOps witness idx (ops1 ++ ops2) = true := by
  induction ops1 generalizing idx with
  | nil => simpa using h2
  | cons op rest ih =>
    simp only [List.cons_append, checkArithWitnessOps] at h1 ⊢
    cases hsym : symEvalArithOp witness op with
    | none => rw [hsym] at h1; cases h1
    | some p =>
      rw [hsym] at h1
      cases hwk : witness[idx]? with
      | none => rw [hwk] at h1; cases h1
      | some w =>
        rw [hwk, Bool.and_eq_true] at h1
        simp only [h1.1, Bool.true_and]
        have hlen : idx + 1 + rest.length = idx + (op :: rest).length := by
          simp only [List.length_cons]; omega
        rw [← hlen] at h2
        exact ih (idx + 1) h1.2 h2

theorem checkArithWitnessStep_add (witness : List Poly) (idx l r : Nat)
    (pa pb pw : Poly) (rest : List ArithOp)
    (hl : witness[l]? = some pa) (hr : witness[r]? = some pb) (hw : witness[idx]? = some pw)
    (hpoly : polyAdd pa pb = pw)
    (hrest : checkArithWitnessOps witness (idx + 1) rest = true) :
    checkArithWitnessOps witness idx (.add l r :: rest) = true := by
  simp only [checkArithWitnessOps, symEvalArithOp, hl, hr, hw, hpoly, beq_self_eq_true, Bool.true_and]
  exact hrest

theorem checkArithWitnessStep_sub (witness : List Poly) (idx l r : Nat)
    (pa pb pw : Poly) (rest : List ArithOp)
    (hl : witness[l]? = some pa) (hr : witness[r]? = some pb) (hw : witness[idx]? = some pw)
    (hpoly : polySub pa pb = pw)
    (hrest : checkArithWitnessOps witness (idx + 1) rest = true) :
    checkArithWitnessOps witness idx (.sub l r :: rest) = true := by
  simp only [checkArithWitnessOps, symEvalArithOp, hl, hr, hw, hpoly, beq_self_eq_true, Bool.true_and]
  exact hrest

theorem checkArithWitnessStep_neg (witness : List Poly) (idx s : Nat)
    (pa pw : Poly) (rest : List ArithOp)
    (hs : witness[s]? = some pa) (hw : witness[idx]? = some pw)
    (hpoly : polyNeg pa = pw)
    (hrest : checkArithWitnessOps witness (idx + 1) rest = true) :
    checkArithWitnessOps witness idx (.neg s :: rest) = true := by
  simp only [checkArithWitnessOps, symEvalArithOp, hs, hw, hpoly, beq_self_eq_true, Bool.true_and]
  exact hrest

theorem checkArithWitnessStep_mul (witness : List Poly) (idx l r : Nat)
    (pa pb pw : Poly) (rest : List ArithOp)
    (hl : witness[l]? = some pa) (hr : witness[r]? = some pb) (hw : witness[idx]? = some pw)
    (hpoly : polyMul pa pb = pw)
    (hrest : checkArithWitnessOps witness (idx + 1) rest = true) :
    checkArithWitnessOps witness idx (.mul l r :: rest) = true := by
  simp only [checkArithWitnessOps, symEvalArithOp, hl, hr, hw, hpoly, beq_self_eq_true, Bool.true_and]
  exact hrest

theorem checkArithWitnessStep_scale (witness : List Poly) (idx s : Nat) (c : Int)
    (pa pw : Poly) (rest : List ArithOp)
    (hs : witness[s]? = some pa) (hw : witness[idx]? = some pw)
    (hpoly : polyScale c pa = pw)
    (hrest : checkArithWitnessOps witness (idx + 1) rest = true) :
    checkArithWitnessOps witness idx (.scale c s :: rest) = true := by
  simp only [checkArithWitnessOps, symEvalArithOp, hs, hw, hpoly, beq_self_eq_true, Bool.true_and]
  exact hrest

theorem checkArithOutputs_nil (witness : List Poly) :
    (([] : List Nat).zip ([] : List Poly)).all (fun pair =>
      match witness[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = true := rfl

theorem checkArithOutputs_cons (witness : List Poly) (idx : Nat) (tp sp : Poly)
    (orest : List Nat) (trest : List Poly)
    (hw : witness[idx]? = some sp)
    (heq : sp = tp)
    (hrest : (orest.zip trest).all (fun pair =>
      match witness[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = true) :
    ((idx :: orest).zip (tp :: trest)).all (fun pair =>
      match witness[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = true := by
  simp only [List.zip_cons_cons, List.all_cons, hw, heq, beq_self_eq_true, Bool.true_and]
  exact hrest

theorem checkArithDAGWitness_intro
    (numInputs maxOps maxMuls maxAddSubs maxCoeffAbs : Nat)
    (targetPolys : List Poly) (p : ArithDAG) (witness : List Poly)
    (expectedMuls expectedAddSubs : Nat)
    (hmeta :
      ((p.ops.length <= maxOps) &&
       (arithMulCount p.ops <= maxMuls) &&
       (arithMulCount p.ops == expectedMuls) &&
       (arithAddSubCount p.ops <= maxAddSubs) &&
       (arithAddSubCount p.ops == expectedAddSubs) &&
       (p.out.length == targetPolys.length) &&
       arithOpsAcyclic numInputs p.ops &&
       arithScalesBounded maxCoeffAbs p.ops &&
       (witness.length == numInputs + p.ops.length)) = true)
    (hinit : (witness.take numInputs == initPolyBasis numInputs) = true)
    (hwit : checkArithWitnessOps witness numInputs p.ops = true)
    (hout : (p.out.zip targetPolys).all (fun pair =>
      match witness[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = true) :
    checkArithDAGWitness numInputs maxOps maxMuls maxAddSubs maxCoeffAbs
      targetPolys p witness expectedMuls expectedAddSubs = true := by
  unfold checkArithDAGWitness
  simp only [hmeta, hinit, hwit, hout, Bool.true_and]

theorem checkArithDAGWitness_false_of_meta_false
    (numInputs maxOps maxMuls maxAddSubs maxCoeffAbs : Nat)
    (targetPolys : List Poly) (p : ArithDAG) (witness : List Poly)
    (expectedMuls expectedAddSubs : Nat)
    (hmeta :
      ((p.ops.length <= maxOps) &&
       (arithMulCount p.ops <= maxMuls) &&
       (arithMulCount p.ops == expectedMuls) &&
       (arithAddSubCount p.ops <= maxAddSubs) &&
       (arithAddSubCount p.ops == expectedAddSubs) &&
       (p.out.length == targetPolys.length) &&
       arithOpsAcyclic numInputs p.ops &&
       arithScalesBounded maxCoeffAbs p.ops &&
       (witness.length == numInputs + p.ops.length)) = false) :
    checkArithDAGWitness numInputs maxOps maxMuls maxAddSubs maxCoeffAbs
      targetPolys p witness expectedMuls expectedAddSubs = false := by
  unfold checkArithDAGWitness
  simp only [hmeta, Bool.false_and]

theorem checkArithDAGWitness_false_of_out_false
    (numInputs maxOps maxMuls maxAddSubs maxCoeffAbs : Nat)
    (targetPolys : List Poly) (p : ArithDAG) (witness : List Poly)
    (expectedMuls expectedAddSubs : Nat)
    (hout : (p.out.zip targetPolys).all (fun pair =>
      match witness[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = false) :
    checkArithDAGWitness numInputs maxOps maxMuls maxAddSubs maxCoeffAbs
      targetPolys p witness expectedMuls expectedAddSubs = false := by
  unfold checkArithDAGWitness
  simp only [hout, Bool.and_false]

theorem checkArithOutputs_false_here (witness : List Poly) (idx : Nat) (tp : Poly)
    (orest : List Nat) (trest : List Poly)
    (hfail : (match witness[idx]? with | some sp => sp == tp | none => false) = false) :
    ((idx :: orest).zip (tp :: trest)).all (fun pair =>
      match witness[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = false := by
  simp only [List.zip_cons_cons, List.all_cons, hfail, Bool.false_and]

theorem checkArithOutputs_false_tail (witness : List Poly) (idx : Nat) (tp : Poly)
    (orest : List Nat) (trest : List Poly)
    (hrest : (orest.zip trest).all (fun pair =>
      match witness[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = false) :
    ((idx :: orest).zip (tp :: trest)).all (fun pair =>
      match witness[pair.1]? with
      | some sp => sp == pair.2
      | none => false) = false := by
  simp only [List.zip_cons_cons, List.all_cons, hrest, Bool.and_false]

theorem checkArithDAGWitness_false_of_wit_false
    (numInputs maxOps maxMuls maxAddSubs maxCoeffAbs : Nat)
    (targetPolys : List Poly) (p : ArithDAG) (witness : List Poly)
    (expectedMuls expectedAddSubs : Nat)
    (hwit : checkArithWitnessOps witness numInputs p.ops = false) :
    checkArithDAGWitness numInputs maxOps maxMuls maxAddSubs maxCoeffAbs
      targetPolys p witness expectedMuls expectedAddSubs = false := by
  unfold checkArithDAGWitness
  simp only [hwit, Bool.and_false, Bool.false_and]

-- ============================================================================
-- Part C: Chunked Linear-DAG Witness Checker (`checkLinearDAGWitness`)
-- Scales dense 16×16 / 20×20 `LinearDAG` verification (`200+` ops) to < 4s
-- under 8 GiB `RLIMIT_AS` by checking `16`-op witness chunks independently.
-- ============================================================================

/-- Single-step linear witness check: verifies `witness[idx] = zipWith (applyOp op.kind) witness[op.lhs] witness[op.rhs]`. -/
def checkLinearWitnessOps (witness : List (List Int)) (idx : Nat) : List Op → Bool
  | [] => true
  | op :: rest =>
    match witness[op.lhs]?, witness[op.rhs]?, witness[idx]? with
    | some ra, some rb, some rw_row =>
      (List.zipWith (applyOp op.kind) ra rb == rw_row) &&
      checkLinearWitnessOps witness (idx + 1) rest
    | _, _, _ => false

/-- Linear-time witness-backed checker for `LinearDAG` (exact equivalent of `checkLinearDAG`). -/
def checkLinearDAGWitness
    (numInputs maxOps maxL1 : Nat)
    (W : List (List Int))
    (p : LinearDAG)
    (witness : List (List Int))
    (expectedCost : Nat) : Bool :=
  (p.ops.length <= maxOps) &&
  (p.ops.length == expectedCost) &&
  (p.out.length == W.length) &&
  opsAcyclic numInputs p.ops &&
  (witness.length == numInputs + p.ops.length) &&
  (witness.take numInputs == initBasis numInputs) &&
  checkLinearWitnessOps witness numInputs p.ops &&
  witness.all (fun r => r.length == numInputs && Nat.ble (rowL1 r) maxL1) &&
  (p.out.zip W).all (fun pair =>
    match witness[pair.1]? with
    | some r => r == pair.2
    | none => false)

private theorem take_succ_row_of_getElem? (l : List (List Int)) (k : Nat) (w : List Int)
    (h : l[k]? = some w) : l.take (k + 1) = l.take k ++ [w] := by
  induction l generalizing k with
  | nil => simp at h
  | cons hd tl ih =>
    cases k with
    | zero => simp at h; subst h; simp
    | succ k' =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (hd :: ·) (ih k' h)

private theorem symEvalOps_of_linear_witness (witness : List (List Int)) (ops : List Op) (k : Nat)
    (hacyc : opsAcyclic k ops = true)
    (hwit : checkLinearWitnessOps witness k ops = true) :
    symEvalOps (witness.take k) ops = some (witness.take (k + ops.length)) := by
  induction ops generalizing k with
  | nil => simp [symEvalOps]
  | cons op rest ih =>
    simp only [opsAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hacyc
    rcases hacyc with ⟨⟨hl_lt, hr_lt⟩, hacyc_rest⟩
    simp only [checkLinearWitnessOps] at hwit
    cases hl : witness[op.lhs]? with
    | none => rw [hl] at hwit; cases hwit
    | some ra =>
      rw [hl] at hwit
      cases hr : witness[op.rhs]? with
      | none => rw [hr] at hwit; cases hwit
      | some rb =>
        rw [hr] at hwit
        cases hw : witness[k]? with
        | none => rw [hw] at hwit; cases hwit
        | some rw_row =>
          rw [hw, Bool.and_eq_true] at hwit
          have heq_row : List.zipWith (applyOp op.kind) ra rb = rw_row := eq_of_beq hwit.1
          have htl : (witness.take k)[op.lhs]? = some ra := by
            simp [List.getElem?_take, hl_lt, hl]
          have htr : (witness.take k)[op.rhs]? = some rb := by
            simp [List.getElem?_take, hr_lt, hr]
          simp only [symEvalOps, htl, htr, heq_row]
          rw [← take_succ_row_of_getElem? witness k rw_row hw]
          have hrec := ih (k + 1) hacyc_rest hwit.2
          have hlen : (k + 1) + rest.length = k + (op :: rest).length := by
            simp only [List.length_cons]; omega
          rw [hlen] at hrec
          exact hrec

theorem checkLinearDAGWitness_implies_checkLinearDAG
    (numInputs maxOps maxL1 : Nat)
    (W : List (List Int))
    (p : LinearDAG)
    (witness : List (List Int))
    (expectedCost : Nat)
    (h : checkLinearDAGWitness numInputs maxOps maxL1 W p witness expectedCost = true) :
    checkLinearDAG numInputs maxOps maxL1 W p expectedCost = true := by
  simp only [checkLinearDAGWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hmax, hcost⟩, houtlen⟩, hacyc⟩, hwlen⟩, hinit⟩, hwit⟩, hbounds⟩, hout⟩
  have hsym := symEvalOps_of_linear_witness witness p.ops numInputs hacyc hwit
  rw [hinit, ← hwlen, List.take_length] at hsym
  unfold checkLinearDAG
  simp only [hcost, houtlen, hacyc, hsym, hbounds, hout, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]
  omega

/-- **Master Soundness Theorem (`checkLinearDAGWitness_sound`)**:
    Identical universal integer equivalence and bounded-width overflow guarantee as
    `checkLinearDAG_sound`, verified in chunked linear witness steps. -/
theorem checkLinearDAGWitness_sound
    (numInputs maxOps maxL1 : Nat)
    (W : List (List Int))
    (p : LinearDAG)
    (witness : List (List Int))
    (expectedCost : Nat)
    (h : checkLinearDAGWitness numInputs maxOps maxL1 W p witness expectedCost = true) :
    p.ops.length ≤ maxOps ∧
    p.ops.length = expectedCost ∧
    opsAcyclic numInputs p.ops = true ∧
    (∀ x : List Int, x.length = numInputs → evalDAG p x = some (matVec W x)) ∧
    (∀ (x : List Int) (bound : Nat), x.length = numInputs →
      (∀ v ∈ x, v.natAbs ≤ bound) →
      ∃ regs, evalOps x p.ops = some regs ∧ ∀ v ∈ regs, v.natAbs ≤ maxL1 * bound) :=
  checkLinearDAG_sound numInputs maxOps maxL1 W p expectedCost
    (checkLinearDAGWitness_implies_checkLinearDAG numInputs maxOps maxL1 W p witness expectedCost h)

theorem checkLinearWitnessOps_nil (witness : List (List Int)) (idx : Nat) :
    checkLinearWitnessOps witness idx [] = true := rfl

theorem checkLinearWitnessOps_append (witness : List (List Int)) (idx : Nat) (ops1 ops2 : List Op)
    (h1 : checkLinearWitnessOps witness idx ops1 = true)
    (h2 : checkLinearWitnessOps witness (idx + ops1.length) ops2 = true) :
    checkLinearWitnessOps witness idx (ops1 ++ ops2) = true := by
  induction ops1 generalizing idx with
  | nil => simpa using h2
  | cons op rest ih =>
    simp only [List.cons_append, checkLinearWitnessOps] at h1 ⊢
    cases hl : witness[op.lhs]? with
    | none => rw [hl] at h1; cases h1
    | some ra =>
      rw [hl] at h1
      cases hr : witness[op.rhs]? with
      | none => rw [hr] at h1; cases h1
      | some rb =>
        rw [hr] at h1
        cases hw : witness[idx]? with
        | none => rw [hw] at h1; cases h1
        | some rw_row =>
          rw [hw, Bool.and_eq_true] at h1
          simp only [h1.1, Bool.true_and]
          have hlen : idx + 1 + rest.length = idx + (op :: rest).length := by
            simp only [List.length_cons]; omega
          rw [← hlen] at h2
          exact ih (idx + 1) h1.2 h2

theorem checkLinearDAGWitness_intro
    (numInputs maxOps maxL1 : Nat)
    (W : List (List Int)) (p : LinearDAG) (witness : List (List Int)) (expectedCost : Nat)
    (hmeta :
      ((p.ops.length <= maxOps) &&
       (p.ops.length == expectedCost) &&
       (p.out.length == W.length) &&
       opsAcyclic numInputs p.ops &&
       (witness.length == numInputs + p.ops.length)) = true)
    (hinit : (witness.take numInputs == initBasis numInputs) = true)
    (hwit : checkLinearWitnessOps witness numInputs p.ops = true)
    (hbounds : witness.all (fun r => r.length == numInputs && Nat.ble (rowL1 r) maxL1) = true)
    (hout : (p.out.zip W).all (fun pair =>
      match witness[pair.1]? with
      | some r => r == pair.2
      | none => false) = true) :
    checkLinearDAGWitness numInputs maxOps maxL1 W p witness expectedCost = true := by
  unfold checkLinearDAGWitness
  simp only [hmeta, hinit, hwit, hbounds, hout, Bool.true_and]

theorem checkLinearDAGWitness_false_of_meta_false
    (numInputs maxOps maxL1 : Nat)
    (W : List (List Int)) (p : LinearDAG) (witness : List (List Int)) (expectedCost : Nat)
    (hmeta :
      ((p.ops.length <= maxOps) &&
       (p.ops.length == expectedCost) &&
       (p.out.length == W.length) &&
       opsAcyclic numInputs p.ops &&
       (witness.length == numInputs + p.ops.length)) = false) :
    checkLinearDAGWitness numInputs maxOps maxL1 W p witness expectedCost = false := by
  unfold checkLinearDAGWitness
  simp only [hmeta, Bool.false_and]

theorem checkLinearDAGWitness_false_of_bounds_false
    (numInputs maxOps maxL1 : Nat)
    (W : List (List Int)) (p : LinearDAG) (witness : List (List Int)) (expectedCost : Nat)
    (hbounds : witness.all (fun r => r.length == numInputs && Nat.ble (rowL1 r) maxL1) = false) :
    checkLinearDAGWitness numInputs maxOps maxL1 W p witness expectedCost = false := by
  unfold checkLinearDAGWitness
  simp only [hbounds, Bool.and_false, Bool.false_and]

theorem checkLinearDAGWitness_false_of_out_false
    (numInputs maxOps maxL1 : Nat)
    (W : List (List Int)) (p : LinearDAG) (witness : List (List Int)) (expectedCost : Nat)
    (hout : (p.out.zip W).all (fun pair =>
      match witness[pair.1]? with
      | some r => r == pair.2
      | none => false) = false) :
    checkLinearDAGWitness numInputs maxOps maxL1 W p witness expectedCost = false := by
  unfold checkLinearDAGWitness
  simp only [hout, Bool.and_false]

end RaceToZero.Families.ArithmeticCircuit
