-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# M03 Tutorial Checker (`demo-ternary`)

Unranked tutorial: find a short binary add/subtract straight-line program
computing `y = W x` for every arbitrary-precision integer vector `x` of length 32,
where `W` is the fixed 16×32 ternary matrix embedded verbatim from
`Race-to-Zero-Problems.json` (`demo-ternary`).

Scope and limits:
- Exact arbitrary-precision integer (`Int`) semantics only.
- No finite-width overflow bound, floating-point claim, optimality claim, or
  GPU latency claim follows from this tutorial.
-/

namespace RaceToZero.M03

/-- Number of input elements (registers `0..31`). -/
def numInputs : Nat := 32

/-- Number of output rows of `m03W`. -/
def numOutputs : Nat := 16

/-- Maximum number of operations allowed by the tutorial contract. -/
def maxOps : Nat := 96

/-- Fixed 16×32 ternary matrix `W` from `Race-to-Zero-Problems.json` (`demo-ternary`). -/
def m03W : List (List Int) :=
  [ [1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  , [0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0]
  , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0]
  , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0]
  , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1]
  , [-1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0]
  , [0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
  , [1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]
  ]

/-- Allowed binary operations. -/
inductive OpKind where
  | add
  | sub
  deriving Repr, BEq, DecidableEq

/-- One straight-line instruction reading two strictly earlier registers. -/
structure Op where
  kind : OpKind
  left : Nat
  right : Nat
  deriving Repr, BEq, DecidableEq

/-- Straight-line add/subtract program with explicit output register indices. -/
structure Prog where
  ops : List Op
  out : List Nat
  deriving Repr, BEq, DecidableEq

/-- Scalar integer evaluation of an operation. -/
def applyOp : OpKind → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b

/-- Elementwise operation on coefficient vectors (direct structural recursion). -/
def vecApplyOp (k : OpKind) : List Int → List Int → List Int
  | a :: as, b :: bs => applyOp k a b :: vecApplyOp k as bs
  | _, _ => []

/-- Exact integer dot product. -/
def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- Matrix-vector product over exact integers. -/
def matVec (mat : List (List Int)) (x : List Int) : List Int :=
  mat.map (fun row => dot row x)

/-- Standard basis row `e_i` of length `n`. -/
def basisRow (n i : Nat) : List Int :=
  (List.range n).map (fun j => if j == i then (1 : Int) else 0)

/-- Standard basis rows `e_0 .. e_{n-1}` of length `n`. -/
def basisRows (n : Nat) : List (List Int) :=
  (List.range n).map (basisRow n)

/-- Explicitly check that every op reads only strictly earlier registers. -/
def opsAcyclic (numRegs : Nat) : List Op → Bool
  | [] => true
  | op :: rest =>
    Nat.blt op.left numRegs && Nat.blt op.right numRegs && opsAcyclic (numRegs + 1) rest

/-- Run concrete integer evaluation starting from register file `regs`. -/
def evalOps (regs : List Int) : List Op → Option (List Int)
  | [] => some regs
  | op :: rest =>
    match regs[op.left]?, regs[op.right]? with
    | some lv, some rv => evalOps (regs ++ [applyOp op.kind lv rv]) rest
    | _, _ => none

/-- Evaluate a program on concrete integer vector `x` (length must be `32`). -/
def evalProg (p : Prog) (x : List Int) : Option (List Int) :=
  if x.length == numInputs then
    match evalOps x p.ops with
    | some regs => p.out.mapM (fun idx => regs[idx]?)
    | none => none
  else
    none

/-- Standard basis rows stored in reverse order (`e_{n-1}` at head) for O(1) extension. -/
def basisRowsRev (n : Nat) : List (List Int) :=
  (basisRows n).reverse

/-- Look up register `idx` in a reverse-ordered register list of length `n`. -/
def getRev (n : Nat) (rev : List (List Int)) (idx : Nat) : Option (List Int) :=
  if idx < n then rev[n - 1 - idx]? else none

/-- Run symbolic coefficient evaluation with O(1) reverse-list prepend.
    Produces identical coefficient rows to textbook register indexing `0..n-1`. -/
def evalSymRev (n : Nat) (rev : List (List Int)) : List Op → Option (Nat × List (List Int))
  | [] => some (n, rev)
  | op :: rest =>
    match getRev n rev op.left, getRev n rev op.right with
    | some lv, some rv => evalSymRev (n + 1) (vecApplyOp op.kind lv rv :: rev) rest
    | _, _ => none

/-- Evaluate symbolic output coefficient matrix of program `p`. -/
def evalSym (p : Prog) : Option (List (List Int)) :=
  match evalSymRev numInputs (basisRowsRev numInputs) p.ops with
  | some (n, rev) => p.out.mapM (fun idx => getRev n rev idx)
  | none => none

/-- Boolean checker accepting `(p, cost)` iff `p.ops.length ≤ 96`,
    `p.out.length = 16`, `p.ops.length = cost`, all register references are
    strictly earlier (acyclic) and in-bounds, and `evalSym p = some m03W`. -/
def checkM03 (p : Prog) (cost : Nat) : Bool :=
  Nat.ble p.ops.length maxOps &&
  (p.out.length == numOutputs) &&
  (p.ops.length == cost) &&
  opsAcyclic numInputs p.ops &&
  match evalSym p with
  | some rows => rows == m03W
  | none => false

-- Algebraic lemmas for exact integer linearity.

theorem applyOp_mul_right (k : OpKind) (a b c : Int) :
    applyOp k a b * c = applyOp k (a * c) (b * c) := by
  cases k <;> simp [applyOp, Int.add_mul, Int.sub_mul]

theorem applyOp_add_dist (k : OpKind) (a b c d : Int) :
    applyOp k a b + applyOp k c d = applyOp k (a + c) (b + d) := by
  cases k <;> simp only [applyOp] <;> omega

theorem dot_zipWith_applyOp (k : OpKind) (a b x : List Int)
    (hlen : a.length = b.length) :
    dot (vecApplyOp k a b) x = applyOp k (dot a x) (dot b x) := by
  induction a generalizing b x with
  | nil =>
    cases b with
    | nil =>
      cases k <;> simp [vecApplyOp, dot, applyOp]
    | cons _ _ => simp at hlen
  | cons ah at_ ih =>
    cases b with
    | nil => simp at hlen
    | cons bh bt =>
      cases x with
      | nil =>
        cases k <;> simp [vecApplyOp, dot, applyOp]
      | cons xh xt =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [vecApplyOp, dot]
        have hih := ih bt xt hlen
        rw [hih, applyOp_mul_right, applyOp_add_dist]

theorem vecApplyOp_length (k : OpKind) (a b : List Int) (hlen : a.length = b.length) :
    (vecApplyOp k a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [vecApplyOp] at hlen ⊢
  | cons ah at_ ih =>
    cases b with
    | nil => simp at hlen
    | cons bh bt =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [vecApplyOp, ih bt hlen]

private theorem dot_indicator_aux (x : List Int) (start idx : Nat) :
    dot ((List.range' start x.length).map (fun j => if j == idx then (1 : Int) else 0)) x =
      if start ≤ idx ∧ idx < start + x.length then x[idx - start]! else 0 := by
  induction x generalizing start with
  | nil =>
    simp [List.range', dot]
  | cons xh xt ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons, dot]
    rw [ih (start + 1)]
    by_cases h0 : start = idx
    · subst h0
      have hnot : ¬ (start + 1 ≤ start ∧ start < start + 1 + xt.length) := by omega
      have hok : start ≤ start ∧ start < start + (xt.length + 1) := by omega
      simp [hnot, hok]
    · have hbeq : (start == idx) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ite_false, Int.zero_mul, Int.zero_add]
      by_cases h1 : start + 1 ≤ idx ∧ idx < start + 1 + xt.length
      · have hok : start ≤ idx ∧ idx < start + (xt.length + 1) := by omega
        simp only [h1, ite_true, hok]
        have hsub : idx - start = (idx - (start + 1)) + 1 := by omega
        rw [hsub]
        simp [getElem!_pos, List.getElem_cons_succ]
      · have hnot : ¬ (start ≤ idx ∧ idx < start + (xt.length + 1)) := by omega
        simp [h1, hnot]

private theorem dot_basisRow (n i : Nat) (x : List Int) (hn : x.length = n) (hi : i < n) :
    dot (basisRow n i) x = x[i]! := by
  unfold basisRow
  rw [← hn, List.range_eq_range', dot_indicator_aux]
  have hok : 0 ≤ i ∧ i < 0 + x.length := by omega
  rw [if_pos hok, Nat.sub_zero]

private theorem dot_basisRow_some (n i : Nat) (x : List Int) (hn : x.length = n) (hi : i < n) :
    x[i]? = some (dot (basisRow n i) x) := by
  rw [dot_basisRow n i x hn hi]
  have hlt : i < x.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  simp [getElem!_pos, hlt]

private theorem basisRow_length (n i : Nat) : (basisRow n i).length = n := by
  simp [basisRow]

/-- Simulation invariant linking reverse-ordered symbolic rows and concrete registers. -/
private def RegistersMatchRev (n : Nat) (symRev : List (List Int)) (val : List Int) (x : List Int) : Prop :=
  symRev.length = n ∧
  val.length = n ∧
  ∀ (i : Nat) (row : List Int),
    getRev n symRev i = some row → row.length = x.length ∧ val[i]? = some (dot row x)

private theorem getRev_basisRowsRev (n i : Nat) :
    getRev n (basisRowsRev n) i = (basisRows n)[i]? := by
  unfold getRev basisRowsRev
  have hlen : (basisRows n).length = n := by simp [basisRows]
  by_cases hi : i < n
  · rw [if_pos hi, List.getElem?_reverse (by omega)]
    have hidx : (basisRows n).length - 1 - (n - 1 - i) = i := by omega
    rw [hidx]
  · rw [if_neg hi, List.getElem?_eq_none (by omega)]

private theorem registersMatchRev_init (x : List Int) (hx : x.length = numInputs) :
    RegistersMatchRev numInputs (basisRowsRev numInputs) x x := by
  unfold RegistersMatchRev
  refine ⟨by simp [basisRowsRev, basisRows], hx, ?_⟩
  intro i row hrow
  rw [getRev_basisRowsRev] at hrow
  simp only [basisRows, List.getElem?_map] at hrow
  by_cases hi : i < numInputs
  · rw [List.getElem?_range hi] at hrow
    cases hrow
    exact ⟨by rw [basisRow_length, hx], dot_basisRow_some numInputs i x hx hi⟩
  · have hnone : (List.range numInputs)[i]? = none := by
      rw [List.getElem?_eq_none]
      simp only [List.length_range]
      omega
    rw [hnone] at hrow
    cases hrow

private theorem getElem?_append_singleton {α : Type} (xs : List α) (v : α) (i : Nat) :
    (xs ++ [v])[i]? = if i < xs.length then xs[i]? else if i = xs.length then some v else none := by
  rw [List.getElem?_append]
  split
  · rfl
  · rename_i hge
    by_cases heq : i = xs.length
    · subst heq; simp
    · have hlen : ¬ (i - xs.length < 1) := by omega
      simp [heq, hlen]
      omega

private theorem getRev_cons (n : Nat) (rev : List (List Int)) (r : List Int) (i : Nat) :
    getRev (n + 1) (r :: rev) i =
      if i < n then getRev n rev i else if i = n then some r else none := by
  unfold getRev
  by_cases hlt : i < n
  · have hlt1 : i < n + 1 := by omega
    rw [if_pos hlt1, if_pos hlt, if_pos hlt]
    have hsub : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
    rw [hsub]
    exact List.getElem?_cons_succ
  · by_cases heq : i = n
    · subst heq
      rw [if_pos (by omega), if_neg hlt, if_pos rfl]
      have hsub : i + 1 - 1 - i = 0 := by omega
      rw [hsub]
      exact List.getElem?_cons_zero
    · rw [if_neg (by omega), if_neg hlt, if_neg heq]

private theorem registersMatchRev_step (n : Nat) (symRev : List (List Int)) (val : List Int)
    (x : List Int) (hmatch : RegistersMatchRev n symRev val x) (op : Op)
    (rl rr : List Int) (hl : getRev n symRev op.left = some rl)
    (hr : getRev n symRev op.right = some rr) :
    ∃ vl vr,
      val[op.left]? = some vl ∧
      val[op.right]? = some vr ∧
      RegistersMatchRev (n + 1) (vecApplyOp op.kind rl rr :: symRev)
        (val ++ [applyOp op.kind vl vr]) x := by
  have ⟨hsym_len, hval_len, hinv⟩ := hmatch
  have ⟨hl_len, hl_val⟩ := hinv op.left rl hl
  have ⟨hr_len, hr_val⟩ := hinv op.right rr hr
  refine ⟨dot rl x, dot rr x, hl_val, hr_val, by simp [hsym_len], by simp [hval_len], ?_⟩
  intro i row hrow
  rw [getRev_cons] at hrow
  rw [getElem?_append_singleton, hval_len]
  by_cases hlt : i < n
  · rw [if_pos hlt] at hrow ⊢
    exact hinv i row hrow
  · by_cases heq : i = n
    · rw [if_neg hlt, if_pos heq] at hrow ⊢
      cases hrow
      have hlen_eq : rl.length = rr.length := by rw [hl_len, hr_len]
      exact ⟨by rw [vecApplyOp_length _ _ _ hlen_eq, hl_len],
             by rw [dot_zipWith_applyOp _ _ _ _ hlen_eq]⟩
    · rw [if_neg hlt, if_neg heq] at hrow
      cases hrow

private theorem evalSymRev_sound (ops : List Op) (n : Nat) (symRev : List (List Int))
    (val : List Int) (x : List Int) (hmatch : RegistersMatchRev n symRev val x)
    (n' : Nat) (symRev' : List (List Int))
    (hsym : evalSymRev n symRev ops = some (n', symRev')) :
    ∃ val', evalOps val ops = some val' ∧ RegistersMatchRev n' symRev' val' x := by
  induction ops generalizing n symRev val with
  | nil =>
    simp only [evalSymRev, Option.some.injEq, Prod.mk.injEq] at hsym
    obtain ⟨hn, hsr⟩ := hsym
    subst hn; subst hsr
    exact ⟨val, rfl, hmatch⟩
  | cons op rest ih =>
    simp only [evalSymRev] at hsym
    cases hl : getRev n symRev op.left with
    | none => rw [hl] at hsym; cases hsym
    | some rl =>
      cases hr : getRev n symRev op.right with
      | none => rw [hl, hr] at hsym; cases hsym
      | some rr =>
        rw [hl, hr] at hsym
        dsimp only at hsym
        have ⟨vl, vr, hvl, hvr, hmatch'⟩ :=
          registersMatchRev_step n symRev val x hmatch op rl rr hl hr
        have ⟨val', hval', hm'⟩ := ih _ _ _ hmatch' hsym
        refine ⟨val', ?_, hm'⟩
        simp only [evalOps, hvl, hvr, hval']

private theorem mapM_lookup_sound (idxs : List Nat) (n : Nat) (symRev : List (List Int))
    (val : List Int) (x : List Int) (hmatch : RegistersMatchRev n symRev val x)
    (rows : List (List Int))
    (hmap : idxs.mapM (fun idx => getRev n symRev idx) = some rows) :
    idxs.mapM (fun idx => val[idx]?) = some (matVec rows x) := by
  induction idxs generalizing rows with
  | nil =>
    rw [List.mapM_nil] at hmap ⊢
    cases hmap
    rfl
  | cons i is ih =>
    rw [List.mapM_cons] at hmap ⊢
    cases hi : getRev n symRev i with
    | none =>
      rw [hi] at hmap
      cases hmap
    | some row =>
      rw [hi] at hmap
      dsimp only [bind, Option.bind] at hmap
      cases hrest : is.mapM (fun idx => getRev n symRev idx) with
      | none =>
        rw [hrest] at hmap
        cases hmap
      | some rrows =>
        rw [hrest] at hmap
        cases hmap
        have ⟨_, hval⟩ := hmatch.2.2 i row hi
        have hih := ih rrows hrest
        rw [hval]
        dsimp only [bind, Option.bind]
        rw [hih]
        rfl

/-- Full mathematical soundness theorem for `checkM03`:
    If `checkM03 p cost = true`, then `p` has at most `96` operations, exactly
    `cost` operations, strictly acyclic register references, `16` outputs, and
    for EVERY arbitrary-precision integer vector `x` of length `32`, evaluating
    `p` on `x` succeeds and returns `matVec m03W x`. -/
theorem checkM03_sound (p : Prog) (cost : Nat) (x : List Int)
    (hx : x.length = numInputs) (hcheck : checkM03 p cost = true) :
    p.ops.length ≤ maxOps ∧
    p.out.length = numOutputs ∧
    p.ops.length = cost ∧
    opsAcyclic numInputs p.ops = true ∧
    evalProg p x = some (matVec m03W x) := by
  unfold checkM03 at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hlen, hout⟩, hcost⟩, hacyc⟩, hsym_eq⟩
  have hlen' : p.ops.length ≤ maxOps := Nat.le_of_ble_eq_true hlen
  refine ⟨hlen', hout, hcost, hacyc, ?_⟩
  cases hsym : evalSym p with
  | none =>
    rw [hsym] at hsym_eq
    cases hsym_eq
  | some rows =>
    rw [hsym] at hsym_eq
    dsimp only at hsym_eq
    have hrows_eq : rows = m03W := eq_of_beq hsym_eq
    subst hrows_eq
    unfold evalSym at hsym
    cases hregs : evalSymRev numInputs (basisRowsRev numInputs) p.ops with
    | none =>
      rw [hregs] at hsym
      cases hsym
    | some pair =>
      obtain ⟨n', symRev'⟩ := pair
      rw [hregs] at hsym
      dsimp only at hsym
      have ⟨valRegs, hval, hm⟩ :=
        evalSymRev_sound p.ops numInputs (basisRowsRev numInputs) x x
          (registersMatchRev_init x hx) n' symRev' hregs
      have hmap := mapM_lookup_sound p.out n' symRev' valRegs x hm m03W hsym
      unfold evalProg
      rw [hx, if_pos (beq_self_eq_true _), hval]
      exact hmap

/-- Embedded baseline program (`80` ops) from `Race-to-Zero-Problems.json`. -/
def m03Baseline : Prog :=
  { ops :=
      [ Op.mk .add 0 1, Op.mk .add 32 2, Op.mk .add 33 3, Op.mk .sub 34 6, Op.mk .sub 35 7
      , Op.mk .add 2 3, Op.mk .add 37 4, Op.mk .add 38 5, Op.mk .sub 39 8, Op.mk .sub 40 9
      , Op.mk .add 4 5, Op.mk .add 42 6, Op.mk .add 43 7, Op.mk .sub 44 10, Op.mk .sub 45 11
      , Op.mk .add 6 7, Op.mk .add 47 8, Op.mk .add 48 9, Op.mk .sub 49 12, Op.mk .sub 50 13
      , Op.mk .add 8 9, Op.mk .add 52 10, Op.mk .add 53 11, Op.mk .sub 54 14, Op.mk .sub 55 15
      , Op.mk .add 10 11, Op.mk .add 57 12, Op.mk .add 58 13, Op.mk .sub 59 16, Op.mk .sub 60 17
      , Op.mk .add 12 13, Op.mk .add 62 14, Op.mk .add 63 15, Op.mk .sub 64 18, Op.mk .sub 65 19
      , Op.mk .add 14 15, Op.mk .add 67 16, Op.mk .add 68 17, Op.mk .sub 69 20, Op.mk .sub 70 21
      , Op.mk .add 16 17, Op.mk .add 72 18, Op.mk .add 73 19, Op.mk .sub 74 22, Op.mk .sub 75 23
      , Op.mk .add 18 19, Op.mk .add 77 20, Op.mk .add 78 21, Op.mk .sub 79 24, Op.mk .sub 80 25
      , Op.mk .add 20 21, Op.mk .add 82 22, Op.mk .add 83 23, Op.mk .sub 84 26, Op.mk .sub 85 27
      , Op.mk .add 22 23, Op.mk .add 87 24, Op.mk .add 88 25, Op.mk .sub 89 28, Op.mk .sub 90 29
      , Op.mk .add 24 25, Op.mk .add 92 26, Op.mk .add 93 27, Op.mk .sub 94 30, Op.mk .sub 95 31
      , Op.mk .add 26 27, Op.mk .add 97 28, Op.mk .add 98 29, Op.mk .sub 99 0, Op.mk .sub 100 1
      , Op.mk .add 28 29, Op.mk .add 102 30, Op.mk .add 103 31, Op.mk .sub 104 2, Op.mk .sub 105 3
      , Op.mk .add 30 31, Op.mk .add 107 0, Op.mk .add 108 1, Op.mk .sub 109 4, Op.mk .sub 110 5
      ]
    out := [36, 41, 46, 51, 56, 61, 66, 71, 76, 81, 86, 91, 96, 101, 106, 111]
  }

/-- Embedded example program (`48` ops) from `Race-to-Zero-Problems.json`. -/
def m03Example : Prog :=
  { ops :=
      [ Op.mk .add 0 1, Op.mk .add 2 3, Op.mk .add 4 5, Op.mk .add 6 7
      , Op.mk .add 8 9, Op.mk .add 10 11, Op.mk .add 12 13, Op.mk .add 14 15
      , Op.mk .add 16 17, Op.mk .add 18 19, Op.mk .add 20 21, Op.mk .add 22 23
      , Op.mk .add 24 25, Op.mk .add 26 27, Op.mk .add 28 29, Op.mk .add 30 31
      , Op.mk .add 32 33, Op.mk .sub 48 35, Op.mk .add 33 34, Op.mk .sub 50 36
      , Op.mk .add 34 35, Op.mk .sub 52 37, Op.mk .add 35 36, Op.mk .sub 54 38
      , Op.mk .add 36 37, Op.mk .sub 56 39, Op.mk .add 37 38, Op.mk .sub 58 40
      , Op.mk .add 38 39, Op.mk .sub 60 41, Op.mk .add 39 40, Op.mk .sub 62 42
      , Op.mk .add 40 41, Op.mk .sub 64 43, Op.mk .add 41 42, Op.mk .sub 66 44
      , Op.mk .add 42 43, Op.mk .sub 68 45, Op.mk .add 43 44, Op.mk .sub 70 46
      , Op.mk .add 44 45, Op.mk .sub 72 47, Op.mk .add 45 46, Op.mk .sub 74 32
      , Op.mk .add 46 47, Op.mk .sub 76 33, Op.mk .add 47 32, Op.mk .sub 78 34
      ]
    out := [49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79]
  }

-- Concrete kernel-checked tutorial theorems (via `decide`, NOT `native_decide`).

theorem m03_baseline : checkM03 m03Baseline 80 = true := by decide

theorem m03_example : checkM03 m03Example 48 = true := by decide

theorem m03_reject_bad_out0 :
    checkM03 { m03Example with out := 0 :: m03Example.out.tail } 48 = false := by decide

theorem m03_reject_forward_ref :
    opsAcyclic numInputs [{ kind := .add, left := 0, right := 32 }] = false := by decide

end RaceToZero.M03
