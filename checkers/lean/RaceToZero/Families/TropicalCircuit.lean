-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 8: Tropical Circuits (`TropicalCircuit`)

General formal checker for straight-line `(min, +)` and `(max, +)` tropical
semiring DAGs (`tropdag`) in pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms).

Mathematical foundation:
- Values live in `Option Int` (`none = +∞` under `.minPlus`, `none = -∞` under `.maxPlus`).
- Every tropical circuit over `{addConst, minOp}` (or `{addConst, maxOp}`) is
  universally equivalent to a tropical matrix-vector product `W ⊗ x` via exact
  impulse-row symbolic execution (`symEvalTropOps`).
- `checkMinPlusDAG_sound` and `checkMaxPlusDAG_sound` prove that for EVERY
  integer input vector `x : List Int` of length `numInputs` (infinite domain `ℤ^N`!),
  `evalTropDAG sr p x = some (tropMatVec sr W x)` with exact op count `expectedCost`!
-/

namespace RaceToZero.Families.TropicalCircuit

inductive TropSemiring where
  | minPlus
  | maxPlus
  deriving Repr, BEq, DecidableEq

inductive TropOp where
  | addConst (src : Nat) (c : Int)
  | minOp (lhs rhs : Nat)
  | maxOp (lhs rhs : Nat)
  deriving Repr, BEq, DecidableEq

structure TropDAG where
  ops : List TropOp
  out : List Nat
  deriving Repr, BEq, DecidableEq

/-- Semiring addition `⊕`: `min` for `.minPlus`, `max` for `.maxPlus`,
    with `none` as exact absorbing identity (`+∞` / `-∞`). -/
def tropCombine (sr : TropSemiring) : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some x, some y =>
    some (match sr with
      | .minPlus => min x y
      | .maxPlus => max x y)

/-- Semiring multiplication `⊗` by a finite integer constant `c`. -/
def tropAdd (a : Option Int) (c : Int) : Option Int :=
  match a with
  | none => none
  | some x => some (x + c)

/-- Tropical inner product `⊕_j (row[j] + x[j])`. -/
def tropDot (sr : TropSemiring) : List (Option Int) → List Int → Option Int
  | [], _ => none
  | _, [] => none
  | w :: ws, v :: vs => tropCombine sr (tropAdd w v) (tropDot sr ws vs)

/-- Tropical matrix-vector product `W ⊗ x`. -/
def tropMatVec (sr : TropSemiring) (W : List (List (Option Int))) (x : List Int) : List (Option Int) :=
  W.map (fun row => tropDot sr row x)

/-- Acyclicity, semiring-op allowlist, and constant-magnitude check. -/
def tropOpsValid (sr : TropSemiring) (nextReg maxConstAbs : Nat) : List TropOp → Bool
  | [] => true
  | .addConst s c :: rest =>
    decide (s < nextReg) && decide (c.natAbs ≤ maxConstAbs) &&
    tropOpsValid sr (nextReg + 1) maxConstAbs rest
  | .minOp l r :: rest =>
    (sr == .minPlus) && decide (l < nextReg) && decide (r < nextReg) &&
    tropOpsValid sr (nextReg + 1) maxConstAbs rest
  | .maxOp l r :: rest =>
    (sr == .maxPlus) && decide (l < nextReg) && decide (r < nextReg) &&
    tropOpsValid sr (nextReg + 1) maxConstAbs rest

/-- Concrete evaluation of a single `TropOp` on `Option Int` register file. -/
def evalTropOp (sr : TropSemiring) (regs : List (Option Int)) : TropOp → Option (Option Int)
  | .addConst s c =>
    match regs[s]? with
    | some v => some (tropAdd v c)
    | none => none
  | .minOp l r =>
    match sr with
    | .minPlus =>
      match regs[l]?, regs[r]? with
      | some a, some b => some (tropCombine .minPlus a b)
      | _, _ => none
    | .maxPlus => none
  | .maxOp l r =>
    match sr with
    | .maxPlus =>
      match regs[l]?, regs[r]? with
      | some a, some b => some (tropCombine .maxPlus a b)
      | _, _ => none
    | .minPlus => none

/-- Concrete evaluation of a `TropOp` sequence starting from `regs`. -/
def evalTropOps (sr : TropSemiring) (regs : List (Option Int)) :
    List TropOp → Option (List (Option Int))
  | [] => some regs
  | op :: rest =>
    match evalTropOp sr regs op with
    | some v => evalTropOps sr (regs ++ [v]) rest
    | none => none

/-- Concrete evaluation of a `TropDAG` on any integer input vector `x : List Int`. -/
def evalTropDAG (sr : TropSemiring) (p : TropDAG) (x : List Int) : Option (List (Option Int)) :=
  match evalTropOps sr (x.map some) p.ops with
  | none => none
  | some regs =>
    p.out.foldr (fun idx acc =>
      match regs[idx]?, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some [])

/-- Tropical impulse basis vector `e_j`: `some 0` at index `j`, `none` (`±∞`) elsewhere. -/
def tropBasisVec (n j : Nat) : List (Option Int) :=
  (List.range n).map (fun i => if i == j then some (0 : Int) else none)

/-- Initial tropical impulse basis `[e_0, ..., e_{n-1}]`. -/
def tropInitBasis (n : Nat) : List (List (Option Int)) :=
  (List.range n).map (tropBasisVec n)

/-- Symbolic impulse-row evaluation of a single `TropOp`. -/
def symEvalTropOp (sr : TropSemiring) (rows : List (List (Option Int))) :
    TropOp → Option (List (Option Int))
  | .addConst s c =>
    match rows[s]? with
    | some ra => some (ra.map (fun w => tropAdd w c))
    | none => none
  | .minOp l r =>
    match sr with
    | .minPlus =>
      match rows[l]?, rows[r]? with
      | some ra, some rb => some (List.zipWith (tropCombine .minPlus) ra rb)
      | _, _ => none
    | .maxPlus => none
  | .maxOp l r =>
    match sr with
    | .maxPlus =>
      match rows[l]?, rows[r]? with
      | some ra, some rb => some (List.zipWith (tropCombine .maxPlus) ra rb)
      | _, _ => none
    | .minPlus => none

/-- Symbolic impulse-row evaluation of a `TropOp` sequence. -/
def symEvalTropOps (sr : TropSemiring) (rows : List (List (Option Int))) :
    List TropOp → Option (List (List (Option Int)))
  | [] => some rows
  | op :: rest =>
    match symEvalTropOp sr rows op with
    | some rnew => symEvalTropOps sr (rows ++ [rnew]) rest
    | none => none

/-- General executable checker for tropical semiring DAGs (`min_plus` or `max_plus`). -/
def checkTropDAG
    (sr : TropSemiring)
    (numInputs maxOps maxConstAbs : Nat)
    (W : List (List (Option Int)))
    (p : TropDAG)
    (expectedCost : Nat) : Bool :=
  decide (1 ≤ numInputs) &&
  decide (p.ops.length ≤ maxOps) &&
  (p.ops.length == expectedCost) &&
  (p.out.length == W.length) &&
  tropOpsValid sr numInputs maxConstAbs p.ops &&
  match symEvalTropOps sr (tropInitBasis numInputs) p.ops with
  | none => false
  | some srows =>
    (p.out.zip W).all (fun pair =>
      match srows[pair.1]? with
      | some r => r == pair.2
      | none => false)

/-- Executable checker for `(min, +)` tropical DAGs. -/
def checkMinPlusDAG
    (numInputs maxOps maxConstAbs : Nat)
    (W : List (List (Option Int)))
    (p : TropDAG)
    (expectedCost : Nat) : Bool :=
  checkTropDAG .minPlus numInputs maxOps maxConstAbs W p expectedCost

/-- Executable checker for `(max, +)` tropical DAGs. -/
def checkMaxPlusDAG
    (numInputs maxOps maxConstAbs : Nat)
    (W : List (List (Option Int)))
    (p : TropDAG)
    (expectedCost : Nat) : Bool :=
  checkTropDAG .maxPlus numInputs maxOps maxConstAbs W p expectedCost

-- ============================================================================
-- Tropical Semiring Laws & Universal Soundness Theorems
-- ============================================================================

private theorem tropCombine_none_left (sr : TropSemiring) (a : Option Int) :
    tropCombine sr none a = a := by
  cases a <;> rfl

private theorem tropCombine_none_right (sr : TropSemiring) (a : Option Int) :
    tropCombine sr a none = a := by
  cases a <;> rfl

private theorem tropCombine_comm (sr : TropSemiring) (a b : Option Int) :
    tropCombine sr a b = tropCombine sr b a := by
  cases a <;> cases b <;> cases sr <;> simp [tropCombine] <;> omega

private theorem tropCombine_assoc (sr : TropSemiring) (a b c : Option Int) :
    tropCombine sr (tropCombine sr a b) c = tropCombine sr a (tropCombine sr b c) := by
  cases a <;> cases b <;> cases c <;> cases sr <;> simp [tropCombine] <;> omega

private theorem tropAdd_tropAdd (a : Option Int) (c1 c2 : Int) :
    tropAdd (tropAdd a c1) c2 = tropAdd a (c1 + c2) := by
  cases a with
  | none => rfl
  | some x => simp [tropAdd, Int.add_assoc]

private theorem tropAdd_comm_shift (a : Option Int) (v c : Int) :
    tropAdd (tropAdd a c) v = tropAdd (tropAdd a v) c := by
  cases a with
  | none => rfl
  | some x =>
    simp only [tropAdd, Option.some.injEq]
    omega

private theorem tropAdd_tropCombine (sr : TropSemiring) (a b : Option Int) (c : Int) :
    tropAdd (tropCombine sr a b) c = tropCombine sr (tropAdd a c) (tropAdd b c) := by
  cases a <;> cases b <;> cases sr <;> simp [tropAdd, tropCombine] <;> omega

private theorem tropDot_map_tropAdd (sr : TropSemiring) (row : List (Option Int)) (x : List Int) (c : Int) :
    tropDot sr (row.map (fun w => tropAdd w c)) x = tropAdd (tropDot sr row x) c := by
  induction row generalizing x with
  | nil => simp [tropDot, tropAdd]
  | cons w ws ih =>
    cases x with
    | nil => simp [tropDot, tropAdd]
    | cons v vs =>
      simp only [List.map_cons, tropDot]
      rw [ih vs, tropAdd_comm_shift, ← tropAdd_tropCombine]

private theorem tropDot_zipWith_tropCombine (sr : TropSemiring)
    (a b : List (Option Int)) (x : List Int)
    (ha : a.length = x.length) (hb : b.length = x.length) :
    tropDot sr (List.zipWith (tropCombine sr) a b) x =
    tropCombine sr (tropDot sr a x) (tropDot sr b x) := by
  induction a generalizing b x with
  | nil =>
    cases x with
    | nil =>
      cases b with
      | nil => simp [tropDot, tropCombine]
      | cons _ _ => simp at hb
    | cons _ _ => simp at ha
  | cons a0 as ih =>
    cases x with
    | nil => simp at ha
    | cons x0 xs =>
      cases b with
      | nil => simp at hb
      | cons b0 bs =>
        simp only [List.length_cons, Nat.succ.injEq] at ha hb
        simp only [List.zipWith_cons_cons, tropDot]
        rw [ih bs xs ha hb, tropAdd_tropCombine]
        -- Reassociate: (a ⊕ b) ⊕ (c ⊕ d) = (a ⊕ c) ⊕ (b ⊕ d)
        rw [tropCombine_assoc, ← tropCombine_assoc sr (tropAdd b0 x0),
            tropCombine_comm sr (tropAdd b0 x0) (tropDot sr as xs),
            tropCombine_assoc sr (tropDot sr as xs), ← tropCombine_assoc]

private theorem tropDot_basisVec_aux (sr : TropSemiring) (n j : Nat) (x : List Int) (offset : Nat)
    (hx : x.length = n) :
    tropDot sr ((List.range' offset n).map (fun i => if i == j then some (0 : Int) else none)) x =
    if offset ≤ j ∧ j < offset + n then some (x.getD (j - offset) 0) else none := by
  induction n generalizing x offset with
  | zero =>
    cases x with
    | nil =>
      simp only [List.range', List.map_nil, tropDot, Nat.add_zero]
      have hnot : ¬ (offset ≤ j ∧ j < offset) := by omega
      simp [hnot]
    | cons _ _ => simp at hx
  | succ m ih =>
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      simp only [List.range', List.map_cons, tropDot]
      rw [ih xs (offset + 1) hx]
      by_cases heq : offset = j
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, tropAdd, Int.zero_add]
        have hnot : ¬ (offset + 1 ≤ offset ∧ offset < offset + 1 + m) := by omega
        have hin : offset ≤ offset ∧ offset < offset + (m + 1) := by omega
        simp [hnot, hin, tropCombine_none_right]
      · have hbeq : (offset == j) = false := by
          cases h : (offset == j)
          · rfl
          · exact absurd (eq_of_beq h) heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, tropAdd, tropCombine_none_left]
        by_cases h1 : offset + 1 ≤ j ∧ j < offset + 1 + m
        · have h2 : offset ≤ j ∧ j < offset + (m + 1) := by omega
          simp only [h1, h2, ↓reduceIte]
          have hsub : j - offset = (j - (offset + 1)) + 1 := by omega
          rw [hsub]
          rfl
        · have h2 : ¬ (offset ≤ j ∧ j < offset + (m + 1)) := by omega
          simp [h1, h2]

theorem tropDot_basisVec (sr : TropSemiring) (x : List Int) (j : Nat) (hj : j < x.length) :
    tropDot sr (tropBasisVec x.length j) x = some (x[j]'hj) := by
  unfold tropBasisVec
  rw [List.range_eq_range', tropDot_basisVec_aux sr x.length j x 0 rfl]
  simp [hj, List.getD]

private theorem mem_of_getElem?_some_t {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; exact List.mem_cons_self _ _
    | succ k => exact List.mem_cons_of_mem _ (ih (by simpa using h))

private theorem evalTropOps_sym_agree (sr : TropSemiring) (x : List Int)
    (ops : List TropOp) (rows : List (List (Option Int))) (regs : List (Option Int))
    (hrel : regs = rows.map (fun r => tropDot sr r x))
    (hrowlen : ∀ r ∈ rows, r.length = x.length) :
    ∀ srows, symEvalTropOps sr rows ops = some srows →
      evalTropOps sr regs ops = some (srows.map (fun r => tropDot sr r x)) ∧
      (∀ r ∈ srows, r.length = x.length) := by
  induction ops generalizing rows regs with
  | nil =>
    intro srows hs
    simp only [symEvalTropOps, Option.some.injEq] at hs
    subst hs
    exact ⟨by simp [evalTropOps, hrel], hrowlen⟩
  | cons op rest ih =>
    intro srows hs
    simp only [symEvalTropOps] at hs
    cases hop : symEvalTropOp sr rows op with
    | none => rw [hop] at hs; cases hs
    | some rnew =>
      rw [hop] at hs
      have hstep : evalTropOp sr regs op = some (tropDot sr rnew x) ∧ rnew.length = x.length := by
        cases op with
        | addConst s c =>
          simp only [symEvalTropOp] at hop
          cases hs' : rows[s]? with
          | none => rw [hs'] at hop; cases hop
          | some ra =>
            rw [hs', Option.some.injEq] at hop
            subst hop
            have hla := hrowlen ra (mem_of_getElem?_some_t hs')
            constructor
            · simp only [evalTropOp, hrel, List.getElem?_map, hs', Option.map_some']
              rw [tropDot_map_tropAdd]
            · simp [hla]
        | minOp l r =>
          cases sr with
          | maxPlus => simp [symEvalTropOp] at hop
          | minPlus =>
            simp only [symEvalTropOp] at hop
            cases hl : rows[l]? with
            | none => rw [hl] at hop; cases hop
            | some ra =>
              rw [hl] at hop
              cases hr : rows[r]? with
              | none => rw [hr] at hop; cases hop
              | some rb =>
                rw [hr, Option.some.injEq] at hop
                subst hop
                have hla := hrowlen ra (mem_of_getElem?_some_t hl)
                have hlb := hrowlen rb (mem_of_getElem?_some_t hr)
                constructor
                · simp only [evalTropOp, hrel, List.getElem?_map, hl, hr, Option.map_some']
                  rw [tropDot_zipWith_tropCombine .minPlus ra rb x hla hlb]
                · simp [hla, hlb]
        | maxOp l r =>
          cases sr with
          | minPlus => simp [symEvalTropOp] at hop
          | maxPlus =>
            simp only [symEvalTropOp] at hop
            cases hl : rows[l]? with
            | none => rw [hl] at hop; cases hop
            | some ra =>
              rw [hl] at hop
              cases hr : rows[r]? with
              | none => rw [hr] at hop; cases hop
              | some rb =>
                rw [hr, Option.some.injEq] at hop
                subst hop
                have hla := hrowlen ra (mem_of_getElem?_some_t hl)
                have hlb := hrowlen rb (mem_of_getElem?_some_t hr)
                constructor
                · simp only [evalTropOp, hrel, List.getElem?_map, hl, hr, Option.map_some']
                  rw [tropDot_zipWith_tropCombine .maxPlus ra rb x hla hlb]
                · simp [hla, hlb]
      simp only [evalTropOps, hstep.1]
      have hrel' : regs ++ [tropDot sr rnew x] =
          (rows ++ [rnew]).map (fun r => tropDot sr r x) := by
        rw [List.map_append, List.map_singleton, hrel]
      have hrowlen' : ∀ r ∈ rows ++ [rnew], r.length = x.length := by
        intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with h1 | rfl
        · exact hrowlen r h1
        · exact hstep.2
      exact ih (rows ++ [rnew]) (regs ++ [tropDot sr rnew x]) hrel' hrowlen' srows hs

private theorem foldr_trop_out_eq (sr : TropSemiring) (out : List Nat)
    (W : List (List (Option Int))) (srows : List (List (Option Int))) (x : List Int)
    (hlen : out.length = W.length)
    (hall : (out.zip W).all (fun pair =>
      match srows[pair.1]? with
      | some r => r == pair.2
      | none => false) = true) :
    out.foldr (fun idx acc =>
      match (srows.map (fun r => tropDot sr r x))[idx]?, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some []) = some (tropMatVec sr W x) := by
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
        simp only [List.foldr_cons, tropMatVec, List.map_cons]
        rw [ih wrest hlen htail]
        simp [List.getElem?_map, hget, tropMatVec]

/-- **General Master Soundness Theorem (`checkTropDAG_sound`)**:
    Acceptance proves exact universal tropical matrix-vector equivalence
    `∀ x : List Int, x.length = numInputs → evalTropDAG sr p x = some (tropMatVec sr W x)`
    for ALL integer input vectors `x ∈ ℤ^numInputs`, exact op count `expectedCost`,
    and valid semiring/acyclicity/constant bounds! -/
theorem checkTropDAG_sound
    (sr : TropSemiring)
    (numInputs maxOps maxConstAbs : Nat)
    (W : List (List (Option Int)))
    (p : TropDAG)
    (expectedCost : Nat)
    (h : checkTropDAG sr numInputs maxOps maxConstAbs W p expectedCost = true) :
    1 ≤ numInputs ∧
    p.ops.length ≤ maxOps ∧
    p.ops.length = expectedCost ∧
    tropOpsValid sr numInputs maxConstAbs p.ops = true ∧
    (∀ x : List Int, x.length = numInputs →
      evalTropDAG sr p x = some (tropMatVec sr W x)) := by
  simp only [checkTropDAG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hge1, hmax⟩, hcost⟩, houtlen⟩, hvalid⟩, hmatch⟩
  cases hsym : symEvalTropOps sr (tropInitBasis numInputs) p.ops with
  | none => rw [hsym] at hmatch; cases hmatch
  | some srows =>
    rw [hsym] at hmatch
    refine ⟨hge1, hmax, hcost, hvalid, ?_⟩
    intro x hxlen
    have hinit_len : ∀ r ∈ tropInitBasis numInputs, r.length = x.length := by
      intro r hr
      simp only [tropInitBasis, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨j, _, rfl⟩
      simp [tropBasisVec, hxlen]
    have hinit_rel : x.map some = (tropInitBasis numInputs).map (fun r => tropDot sr r x) := by
      apply List.ext_getElem
      · simp [tropInitBasis, hxlen]
      · intro i hi1 hi2
        have hin : i < x.length := by simpa using hi1
        simp only [tropInitBasis, List.map_map, Function.comp_def, List.getElem_map, List.getElem_range]
        rw [← hxlen]
        exact (tropDot_basisVec sr x i hin).symm
    have ⟨heval, _⟩ := evalTropOps_sym_agree sr x p.ops (tropInitBasis numInputs)
      (x.map some) hinit_rel hinit_len srows hsym
    unfold evalTropDAG
    rw [heval]
    exact foldr_trop_out_eq sr p.out W srows x houtlen hmatch

/-- **Master Soundness Theorem for `(min, +)` Tropical DAGs (`checkMinPlusDAG_sound`)**. -/
theorem checkMinPlusDAG_sound
    (numInputs maxOps maxConstAbs : Nat)
    (W : List (List (Option Int)))
    (p : TropDAG)
    (expectedCost : Nat)
    (h : checkMinPlusDAG numInputs maxOps maxConstAbs W p expectedCost = true) :
    1 ≤ numInputs ∧
    p.ops.length ≤ maxOps ∧
    p.ops.length = expectedCost ∧
    tropOpsValid .minPlus numInputs maxConstAbs p.ops = true ∧
    (∀ x : List Int, x.length = numInputs →
      evalTropDAG .minPlus p x = some (tropMatVec .minPlus W x)) :=
  checkTropDAG_sound .minPlus numInputs maxOps maxConstAbs W p expectedCost h

/-- **Master Soundness Theorem for `(max, +)` Tropical DAGs (`checkMaxPlusDAG_sound`)**. -/
theorem checkMaxPlusDAG_sound
    (numInputs maxOps maxConstAbs : Nat)
    (W : List (List (Option Int)))
    (p : TropDAG)
    (expectedCost : Nat)
    (h : checkMaxPlusDAG numInputs maxOps maxConstAbs W p expectedCost = true) :
    1 ≤ numInputs ∧
    p.ops.length ≤ maxOps ∧
    p.ops.length = expectedCost ∧
    tropOpsValid .maxPlus numInputs maxConstAbs p.ops = true ∧
    (∀ x : List Int, x.length = numInputs →
      evalTropDAG .maxPlus p x = some (tropMatVec .maxPlus W x)) :=
  checkTropDAG_sound .maxPlus numInputs maxOps maxConstAbs W p expectedCost h

end RaceToZero.Families.TropicalCircuit
