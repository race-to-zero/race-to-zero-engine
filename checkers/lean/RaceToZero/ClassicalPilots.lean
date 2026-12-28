-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Classical Pilot Soundness Obligations (`CL-01`, `CL-07`, `CL-13`, `CL-19`)

General-purpose formal checker soundness theorems for the four classical
Race to Zero pilots in pure core Lean `4.14.0` (NO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms).

Covered obligations:
- **CL-01 (Route finding):** feasible potential lower bound on every valid
  directed path, optimal witness soundness, and reachability cut soundness.
- **CL-13 (Stable integer sorting):** adjacent-pair stability check implies
  full pairwise key-and-original-position ordering for all `i < j`.
- **CL-19 (Edit distance):** empty match soundness, exact deletion script cost
  for empty target, general script cost upper bound, and head-preservation for
  `match` operations.
- **CL-07 (K-means deterministic nearest-centre tie-break):** non-negative
  squared distance, exact attainment of returned minimum distance, global
  minimality across all centres, and deterministic lowest-index tie-breaking.

Explicitly UNPROVED here (separate future modules / contracts):
- Full dynamic-program optimality proof for CL-19 (edit distance lower bounds).
- Full multi-iteration K-means termination and trajectory proof for CL-07.
- Frozen memory-model cost accounting and permutation/content preservation
  checkers for CL-13.
- Bean lowering, hardware timing, and GPU execution trust boundaries.
-/

namespace RaceToZero.ClassicalPilots

-- ============================================================================
-- CL-01 — Route finding (potential lower bound, optimal witness, cut soundness)
-- ============================================================================

/-- Directed weighted edge. -/
structure Edge where
  src : Nat
  dst : Nat
  weight : Int
  deriving Repr, BEq, DecidableEq

/-- Non-negativity predicate for graph edge weights. -/
def nonnegWeights (edges : List Edge) : Prop :=
  ∀ e ∈ edges, 0 ≤ e.weight

/-- Feasible integer potential (dual witness): `pot(dst) - pot(src) ≤ weight`. -/
def feasiblePotential (edges : List Edge) (pot : Nat → Int) : Prop :=
  ∀ e ∈ edges, pot e.dst - pot e.src ≤ e.weight

/-- Valid directed path from `s` to `t` with total edge weight `w`. -/
inductive ValidPath (edges : List Edge) : Nat → Nat → List Nat → Int → Prop where
  | single (v : Nat) : ValidPath edges v v [v] 0
  | step {u v t : Nat} {w rw : Int} {rest : List Nat} :
      Edge.mk u v w ∈ edges →
      ValidPath edges v t (v :: rest) rw →
      ValidPath edges u t (u :: v :: rest) (w + rw)

/-- Potential lower bound: every valid `s → t` path has weight `≥ pot t - pot s`. -/
theorem cl01_potential_lower_bound (edges : List Edge) (pot : Nat → Int)
    (s t : Nat) (path : List Nat) (w : Int)
    (hpot : feasiblePotential edges pot)
    (hpath : ValidPath edges s t path w) :
    pot t - pot s ≤ w := by
  induction hpath with
  | single v => omega
  | @step u v t ew rw rest he _ ih =>
    have hstep : pot v - pot u ≤ ew := hpot (Edge.mk u v ew) he
    omega

/-- Optimal witness soundness: if a valid `s → t` path achieves `pot t - pot s`
    under a feasible potential, NO valid `s → t` path has strictly smaller weight. -/
theorem cl01_optimal_witness_sound (edges : List Edge) (pot : Nat → Int)
    (s t : Nat) (witness : List Nat) (wStar : Int)
    (hpot : feasiblePotential edges pot)
    (_hwit : ValidPath edges s t witness wStar)
    (htight : wStar = pot t - pot s) :
    ∀ (otherPath : List Nat) (otherW : Int),
      ValidPath edges s t otherPath otherW → wStar ≤ otherW := by
  intro otherPath otherW hother
  rw [htight]
  exact cl01_potential_lower_bound edges pot s t otherPath otherW hpot hother

/-- Unreachability cut soundness: a forward-closed cut separating `s` (`true`)
    from `t` (`false`) proves that NO valid `s → t` path exists. -/
theorem cl01_unreachable_cut_sound (edges : List Edge) (cut : Nat → Bool)
    (s t : Nat)
    (hs : cut s = true) (ht : cut t = false)
    (hclosed : ∀ e ∈ edges, cut e.src = true → cut e.dst = true) :
    ∀ (path : List Nat) (w : Int), ¬ ValidPath edges s t path w := by
  intro path w hpath
  induction hpath with
  | single v =>
    rw [hs] at ht
    cases ht
  | @step u v t ew rw rest he _ ih =>
    have hv : cut v = true := hclosed (Edge.mk u v ew) he hs
    exact ih hv ht

-- ============================================================================
-- CL-13 — Stable integer sorting (adjacent check implies pairwise stability)
-- ============================================================================

/-- Sortable record carrying an integer key and its original input position. -/
structure Row where
  key : Int
  rowId : Nat
  deriving Repr, BEq, DecidableEq

/-- Stable non-decreasing order: strictly smaller key, or equal key with
    non-decreasing original row index. -/
def orderedPair (a b : Row) : Prop :=
  a.key < b.key ∨ (a.key = b.key ∧ a.rowId ≤ b.rowId)

theorem orderedPair_refl (a : Row) : orderedPair a a :=
  Or.inr ⟨rfl, Nat.le_refl a.rowId⟩

theorem orderedPair_trans {a b c : Row}
    (hab : orderedPair a b) (hbc : orderedPair b c) :
    orderedPair a c := by
  rcases hab with hlt1 | ⟨heq1, hle1⟩ <;> rcases hbc with hlt2 | ⟨heq2, hle2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

/-- Adjacent-pair check for stable non-decreasing order. -/
def isSortedStable : List Row → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => orderedPair a b ∧ isSortedStable (b :: rest)

private theorem head_ordered_all (a : Row) (rest : List Row)
    (hs : isSortedStable (a :: rest)) :
    ∀ b ∈ rest, orderedPair a b := by
  induction rest generalizing a with
  | nil => intro b hb; cases hb
  | cons x xs ih =>
    simp only [isSortedStable] at hs
    obtain ⟨hax, hxs⟩ := hs
    intro b hb
    cases hb with
    | head => exact hax
    | tail _ hmem => exact orderedPair_trans hax (ih x hxs b hmem)

private theorem mem_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact List.Mem.head xs
    | succ i' =>
      simp only [List.getElem?_cons_succ] at h
      exact List.Mem.tail x (ih h)

/-- Pairwise stability soundness: if every adjacent pair satisfies `orderedPair`,
    then every pair `(i, j)` with `i < j` satisfies `orderedPair`. -/
theorem cl13_chain_sorted_stable (rows : List Row) (hs : isSortedStable rows) :
    ∀ (i j : Nat) (a b : Row),
      i < j → rows[i]? = some a → rows[j]? = some b → orderedPair a b := by
  induction rows with
  | nil =>
    intro i j a b _ hi _
    simp at hi
  | cons r rs ih =>
    intro i j a b hij hi hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp only [List.getElem?_cons_succ] at hj
        have hmem : b ∈ rs := mem_of_getElem?_some hj
        exact head_ordered_all r rs hs b hmem
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have htail : isSortedStable rs := by
          cases rs with
          | nil => trivial
          | cons _ _ => exact hs.2
        simp only [List.getElem?_cons_succ] at hi hj
        exact ih htail i' j' a b (by omega) hi hj

-- ============================================================================
-- CL-19 — Edit distance (edit script semantics and cost bounds)
-- ============================================================================

/-- Elementary edit operation over sequences of natural-number tokens. -/
inductive EditOp where
  | match
  | sub (ch : Nat)
  | ins (ch : Nat)
  | del
  deriving Repr, BEq, DecidableEq

/-- Cost of one edit operation (`0` for `match`, `1` for `sub`/`ins`/`del`). -/
def editOpCost : EditOp → Nat
  | .match => 0
  | .sub _ => 1
  | .ins _ => 1
  | .del => 1

/-- Total edit cost of an edit script. -/
def editCost : List EditOp → Nat
  | [] => 0
  | op :: rest => editOpCost op + editCost rest

/-- Apply an edit script to source sequence `src`. Returns `none` if the script
    fails to consume `src` exactly. -/
def applyEditScript : List EditOp → List Nat → Option (List Nat)
  | [], [] => some []
  | [], _ :: _ => none
  | .match :: ops, c :: src => (applyEditScript ops src).map (c :: ·)
  | .sub c' :: ops, _ :: src => (applyEditScript ops src).map (c' :: ·)
  | .ins c' :: ops, src => (applyEditScript ops src).map (c' :: ·)
  | .del :: ops, _ :: src => applyEditScript ops src
  | .match :: _, [] => none
  | .sub _ :: _, [] => none
  | .del :: _, [] => none

/-- Empty-to-empty script succeeds with cost `0`. -/
theorem cl19_empty_match_sound :
    applyEditScript [] [] = some [] ∧ editCost [] = 0 := by
  exact ⟨rfl, rfl⟩

/-- Deleting all `n` tokens transforms any length-`n` sequence to `[]` at cost `n`. -/
theorem cl19_empty_target_cost (src : List Nat) :
    applyEditScript (List.replicate src.length .del) src = some [] ∧
    editCost (List.replicate src.length .del) = src.length := by
  induction src with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    simp only [List.length_cons, List.replicate_succ, applyEditScript, editCost, editOpCost]
    exact ⟨ih.1, by rw [ih.2]; omega⟩

private theorem editCost_le_length (ops : List EditOp) : editCost ops ≤ ops.length := by
  induction ops with
  | nil => simp [editCost]
  | cons op rest ih =>
    simp only [editCost, List.length_cons]
    have hop : editOpCost op ≤ 1 := by
      cases op <;> simp [editOpCost]
    have hstep := Nat.add_le_add hop ih
    rw [Nat.add_comm 1 rest.length] at hstep
    exact hstep

/-- General cost upper bound: every valid edit script has `editCost ops ≤ ops.length`. -/
theorem cl19_edit_script_cost_bound (ops : List EditOp) (src dst : List Nat)
    (_h : applyEditScript ops src = some dst) :
    editCost ops ≤ ops.length :=
  editCost_le_length ops

/-- A leading `match` operation preserves the head character of `src` in `dst`. -/
theorem cl19_match_preserves_head (ops : List EditOp) (c : Nat) (src dst : List Nat)
    (h : applyEditScript (.match :: ops) (c :: src) = some dst) :
    ∃ tail, dst = c :: tail ∧ applyEditScript ops src = some tail := by
  simp only [applyEditScript] at h
  cases hsub : applyEditScript ops src with
  | none =>
    rw [hsub] at h
    cases h
  | some tail =>
    rw [hsub] at h
    change some (c :: tail) = some dst at h
    injection h with hEq
    exact ⟨tail, hEq.symm, rfl⟩

-- ============================================================================
-- CL-07 — K-means deterministic nearest-centre lowest-index tie-break
-- ============================================================================

/-- Exact squared Euclidean distance over integer coordinate vectors. -/
def distSq : List Int → List Int → Int
  | a :: as, b :: bs => (a - b) * (a - b) + distSq as bs
  | _, _ => 0

theorem distSq_nonneg (p c : List Int) : 0 ≤ distSq p c := by
  induction p generalizing c with
  | nil => simp [distSq]
  | cons a as ih =>
    cases c with
    | nil => simp [distSq]
    | cons b bs =>
      simp only [distSq]
      have hsq : 0 ≤ (a - b) * (a - b) := by
        rcases Int.le_total 0 (a - b) with h | h
        · exact Int.mul_nonneg h h
        · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
      have hrest := ih bs
      omega

/-- Tail-recursive scan retaining the strictly smallest distance (ties keep lower index). -/
def selectNearestAux (p : List Int) (idx bestIdx : Nat) (bestDist : Int) :
    List (List Int) → Nat × Int
  | [] => (bestIdx, bestDist)
  | c :: cs =>
    let d := distSq p c
    if d < bestDist then
      selectNearestAux p (idx + 1) idx d cs
    else
      selectNearestAux p (idx + 1) bestIdx bestDist cs

/-- Deterministic nearest-centre selector (`none` on empty centre list). -/
def selectNearest (p : List Int) : List (List Int) → Option (Nat × Int)
  | [] => none
  | c :: cs => some (selectNearestAux p 1 0 (distSq p c) cs)

private theorem selectNearestAux_sound (p : List Int) (idx bestIdx : Nat) (bestDist : Int)
    (cs : List (List Int)) (hbi : bestIdx < idx) :
    let res := selectNearestAux p idx bestIdx bestDist cs
    res.2 ≤ bestDist ∧
    (res.2 = bestDist → res.1 = bestIdx) ∧
    ((res.1 = bestIdx ∧ res.2 = bestDist) ∨
      ∃ (k : Nat) (c : List Int), cs[k]? = some c ∧ res.1 = idx + k ∧ res.2 = distSq p c) ∧
    (∀ (k : Nat) (c : List Int), cs[k]? = some c → res.2 ≤ distSq p c) ∧
    (∀ (k : Nat) (c : List Int), cs[k]? = some c → distSq p c = res.2 → res.1 ≤ idx + k) := by
  induction cs generalizing idx bestIdx bestDist with
  | nil =>
    dsimp only [selectNearestAux]
    refine ⟨Int.le_refl _, fun _ => rfl, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro k c hk; simp at hk
    · intro k c hk; simp at hk
  | cons c0 rest ih =>
    simp only [selectNearestAux]
    by_cases hlt : distSq p c0 < bestDist
    · rw [if_pos hlt]
      have ⟨hle, heq, hatt, hmin, htie⟩ := ih (idx + 1) idx (distSq p c0) (by omega)
      refine ⟨by omega, fun h => by omega, ?_, ?_, ?_⟩
      · rcases hatt with ⟨hi, hd⟩ | ⟨k, c, hk, hi, hd⟩
        · exact Or.inr ⟨0, c0, by simp, by omega, hd⟩
        · exact Or.inr ⟨k + 1, c, by simpa using hk, by omega, hd⟩
      · intro k c hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk; exact hle
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          exact hmin k' c hk
      · intro k c hk hdeq
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          have := heq hdeq.symm
          omega
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          have := htie k' c hk hdeq
          omega
    · rw [if_neg hlt]
      have ⟨hle, heq, hatt, hmin, htie⟩ := ih (idx + 1) bestIdx bestDist (by omega)
      refine ⟨hle, heq, ?_, ?_, ?_⟩
      · rcases hatt with hstay | ⟨k, c, hk, hi, hd⟩
        · exact Or.inl hstay
        · exact Or.inr ⟨k + 1, c, by simpa using hk, by omega, hd⟩
      · intro k c hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk; omega
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          exact hmin k' c hk
      · intro k c hk hdeq
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          have hbd_eq : (selectNearestAux p (idx + 1) bestIdx bestDist rest).2 = bestDist := by
            omega
          have hbi_eq := heq hbd_eq
          omega
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          have := htie k' c hk hdeq
          omega

/-- Soundness of `selectNearest`: returned `(bestIdx, bestDist)` lies in bounds,
    attains `bestDist` at `centres[bestIdx]`, achieves minimum squared distance
    across every candidate centre, breaks ties strictly toward the lowest index,
    and is non-negative. -/
theorem cl07_select_nearest_sound (p : List Int) (centres : List (List Int))
    (bestIdx : Nat) (bestDist : Int)
    (h : selectNearest p centres = some (bestIdx, bestDist)) :
    bestIdx < centres.length ∧
    (∃ (c : List Int), centres[bestIdx]? = some c ∧ distSq p c = bestDist) ∧
    (∀ (i : Nat) (c : List Int), centres[i]? = some c → bestDist ≤ distSq p c) ∧
    (∀ (i : Nat) (c : List Int), centres[i]? = some c → distSq p c = bestDist → bestIdx ≤ i) ∧
    0 ≤ bestDist := by
  cases centres with
  | nil => simp [selectNearest] at h
  | cons c0 cs =>
    simp only [selectNearest, Option.some.injEq] at h
    have ⟨hle, heq, hatt, hmin, htie⟩ := selectNearestAux_sound p 1 0 (distSq p c0) cs (by omega)
    rw [h] at hle heq hatt hmin htie
    dsimp only at hle heq hatt hmin htie
    have hatt' : (bestIdx = 0 ∧ bestDist = distSq p c0) ∨
        ∃ (k : Nat) (c : List Int), cs[k]? = some c ∧ bestIdx = 1 + k ∧ bestDist = distSq p c := hatt
    have hbound : bestIdx < (c0 :: cs).length := by
      rcases hatt' with ⟨hi, _⟩ | ⟨k, c, hk, hi, _⟩
      · simp [hi]
      · have hlt : k < cs.length := by
          cases List.getElem?_eq_some_iff.mp hk with
          | intro hklt _ => exact hklt
        simp only [List.length_cons]
        omega
    have hev : ∃ (c : List Int), (c0 :: cs)[bestIdx]? = some c ∧ distSq p c = bestDist := by
      rcases hatt' with ⟨hi, hd⟩ | ⟨k, c, hk, hi, hd⟩
      · exact ⟨c0, by simp [hi], hd.symm⟩
      · have hsub : bestIdx = k + 1 := by omega
        exact ⟨c, by simpa [hsub] using hk, hd.symm⟩
    have hmin_all : ∀ (i : Nat) (c : List Int), (c0 :: cs)[i]? = some c → bestDist ≤ distSq p c := by
      intro i c hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; exact hle
      | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        exact hmin k c hi
    have htie_all : ∀ (i : Nat) (c : List Int), (c0 :: cs)[i]? = some c → distSq p c = bestDist → bestIdx ≤ i := by
      intro i c hi hdeq
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        have := heq hdeq.symm
        omega
      | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        have := htie k c hi hdeq
        omega
    have hnn : 0 ≤ bestDist := by
      obtain ⟨c, _, hdc⟩ := hev
      rw [← hdc]
      exact distSq_nonneg p c
    exact ⟨hbound, hev, hmin_all, htie_all, hnn⟩

end RaceToZero.ClassicalPilots
