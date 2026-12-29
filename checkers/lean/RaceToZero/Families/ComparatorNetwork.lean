-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 2: Comparator Networks (`ComparatorNetwork`)

General formal checker for stable top-k, sorting, median, and merge comparator
networks (`O02`, `O01`, `O03`, `O04`, `O05`, `O06`, `CL13`) in pure core
Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).

Mathematical foundation:
1. **Stable `(key, origIdx)` semantics**: `TaggedItem` carries an integer `key`
   and original input index `origIdx`. For descending top-k selection,
   `itemGeDesc a b` holds iff `a.key > b.key ∨ (a.key = b.key ∧ a.origIdx ≤ b.origIdx)`.
2. **Knuth's 0-1 Principle (`applyNet_map_monotone`)**: Every monotone boolean
   threshold `f : TaggedItem → Bool` commutes with compare-exchange networks:
   `applyNetBool net (xs.map f) = (applyNetDesc net xs).map f`.
3. **Compositional Top-K Certificate (`TopKCert`)**:
   Any comparator network constructed from:
   - `extractMax n k`: sequential max-extraction passes (bubble-selection baseline),
   - `leaf n k wires`: small leaf subnetworks (`n ≤ 6`, verified exhaustively
     on all `2^n` boolean vectors), and
   - `splitMerge leftCert rightCert k mergeWires`: dividing a contiguous wire
     range `[l, l + n1 + n2)` into `[l, l + n1)` and `[l + n1, l + n1 + n2)`
     and applying ANY verified top-`k` merger on the `(k1 + k2)` surviving
     wires (verified exhaustively on all `(k1 + 1) * (k2 + 1)` sorted-pair
     boolean inputs!)
   is **formally proved sound** (`checkTopKCert_sound`) for ALL inputs of ANY
   key values with exact duplicate-key original-index tie-breaking!
-/

namespace RaceToZero.Families.ComparatorNetwork

/-- Tagged input item preserving original position for deterministic tie-breaking. -/
structure TaggedItem where
  key : Int
  origIdx : Nat
  deriving Repr, BEq, DecidableEq

/-- Descending top-k total order: larger key wins; ties break to smaller `origIdx`. -/
def itemGeDesc (a b : TaggedItem) : Bool :=
  (b.key < a.key) || (a.key == b.key && a.origIdx <= b.origIdx)

/-- Boolean descending order on `Bool`: `true ≥ false`. -/
def boolGeDesc (a b : Bool) : Bool :=
  a || !b

/-- A wire `(i, j)` is valid for width `n` iff `0 ≤ i < j < n`. -/
def validWire (n : Nat) (w : Nat × Nat) : Bool :=
  (w.1 < w.2) && (w.2 < n)

/-- Every wire in `net` is valid and `net.length ≤ maxComps`. -/
def validNetwork (n maxComps : Nat) (net : List (Nat × Nat)) : Bool :=
  (net.length <= maxComps) && net.all (validWire n)

/-- Generic compare-exchange on a list using ordering predicate `ge`.
    If `w.1 < w.2 < xs.length` and `¬ ge xs[w.1] xs[w.2]`, swaps positions `w.1` and `w.2`. -/
def applyWire {α : Type} [Inhabited α] (ge : α → α → Bool) (xs : List α) (w : Nat × Nat) : List α :=
  if w.1 < w.2 && w.2 < xs.length then
    if ge (xs.getD w.1 default) (xs.getD w.2 default) then xs
    else (xs.set w.1 (xs.getD w.2 default)).set w.2 (xs.getD w.1 default)
  else xs

/-- Apply a comparator network left-to-right. -/
def applyNet {α : Type} [Inhabited α] (ge : α → α → Bool) (net : List (Nat × Nat)) (xs : List α) : List α :=
  net.foldl (applyWire ge) xs

instance : Inhabited TaggedItem := ⟨⟨0, 0⟩⟩

/-- Apply a descending comparator network to `TaggedItem`s. -/
def applyNetDesc (net : List (Nat × Nat)) (xs : List TaggedItem) : List TaggedItem :=
  applyNet itemGeDesc net xs

/-- Apply a descending comparator network to `Bool`s. -/
def applyNetBool (net : List (Nat × Nat)) (bs : List Bool) : List Bool :=
  applyNet boolGeDesc net bs

-- ============================================================================
-- Length preservation and Knuth's 0-1 Principle (Monotonicity)
-- ============================================================================

theorem applyWire_length {α : Type} [Inhabited α] (ge : α → α → Bool)
    (xs : List α) (w : Nat × Nat) :
    (applyWire ge xs w).length = xs.length := by
  unfold applyWire
  split
  · split
    · rfl
    · simp [List.length_set]
  · rfl

theorem applyNet_length {α : Type} [Inhabited α] (ge : α → α → Bool)
    (net : List (Nat × Nat)) (xs : List α) :
    (applyNet ge net xs).length = xs.length := by
  unfold applyNet
  induction net generalizing xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [ih, applyWire_length]

private theorem getD_map {α β : Type} (f : α → β) (xs : List α) (i : Nat)
    (da : α) (db : β) (hi : i < xs.length) :
    (xs.map f).getD i db = f (xs.getD i da) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih k (by simp at hi; omega)

private theorem set_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) (v : α) :
    (xs.map f).set i (f v) = (xs.set i v).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.map_cons, List.set_cons_succ, ih]

private theorem list_set_eq_self {α : Type} [Inhabited α] (l : List α) (idx : Nat) (val : α)
    (hidx : idx < l.length) (hget : l.getD idx default = val) :
    l.set idx val = l := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons y ys ih =>
    cases idx with
    | zero => simp [List.getD] at hget; subst hget; rfl
    | succ m =>
      simp only [List.set_cons_succ]
      rw [ih m (by simp at hidx; omega) (by simpa using hget)]

/-- A predicate `f : TaggedItem → Bool` is monotone for `itemGeDesc` if
    `itemGeDesc a b = true → boolGeDesc (f a) (f b) = true`. -/
def IsMonotone (f : TaggedItem → Bool) : Prop :=
  ∀ a b : TaggedItem, itemGeDesc a b = true → boolGeDesc (f a) (f b) = true

theorem itemGeDesc_total (a b : TaggedItem) :
    itemGeDesc a b = true ∨ itemGeDesc b a = true := by
  unfold itemGeDesc
  by_cases h1 : b.key < a.key
  · left; simp [h1]
  · by_cases h2 : a.key < b.key
    · right; simp [h2]
    · have heq : a.key = b.key := by omega
      by_cases h3 : a.origIdx ≤ b.origIdx
      · left; simp [heq, h3]
      · right
        have h4 : b.origIdx ≤ a.origIdx := by omega
        simp [heq, h4]

/-- Single wire commutes with every monotone boolean threshold `f`. -/
theorem applyWire_map_monotone (f : TaggedItem → Bool) (hf : IsMonotone f)
    (xs : List TaggedItem) (w : Nat × Nat) :
    applyWire boolGeDesc (xs.map f) w = (applyWire itemGeDesc xs w).map f := by
  unfold applyWire
  simp only [List.length_map]
  split
  · rename_i hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
    rcases hlt with ⟨hij, hj⟩
    have hi : w.1 < xs.length := Nat.lt_trans hij hj
    rw [getD_map f xs w.1 default default hi, getD_map f xs w.2 default default hj]
    cases hge : itemGeDesc (xs.getD w.1 default) (xs.getD w.2 default)
    · have hge_rev : itemGeDesc (xs.getD w.2 default) (xs.getD w.1 default) = true := by
        rcases itemGeDesc_total (xs.getD w.1 default) (xs.getD w.2 default) with h | h
        · rw [h] at hge; cases hge
        · exact h
      have hmono := hf _ _ hge_rev
      cases hfi : f (xs.getD w.1 default) <;> cases hfj : f (xs.getD w.2 default)
      · simp only [boolGeDesc, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.false_eq_true]
        rw [← set_map, ← set_map, hfj, hfi]
        have h1 : (xs.map f).getD w.1 default = false := by
          rw [getD_map f xs w.1 default default hi, hfi]
        have h2 : (xs.map f).getD w.2 default = false := by
          rw [getD_map f xs w.2 default default hj, hfj]
        rw [list_set_eq_self (xs.map f) w.1 false (by simp [hi]) h1]
        exact (list_set_eq_self (xs.map f) w.2 false (by simp [hj]) h2).symm
      · simp only [boolGeDesc, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [← set_map, ← set_map, hfj, hfi]
      · rw [hfi, hfj] at hmono
        simp [boolGeDesc] at hmono
      · simp only [boolGeDesc, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
        rw [← set_map, ← set_map, hfj, hfi]
        have h1 : (xs.map f).getD w.1 default = true := by
          rw [getD_map f xs w.1 default default hi, hfi]
        have h2 : (xs.map f).getD w.2 default = true := by
          rw [getD_map f xs w.2 default default hj, hfj]
        rw [list_set_eq_self (xs.map f) w.1 true (by simp [hi]) h1]
        exact (list_set_eq_self (xs.map f) w.2 true (by simp [hj]) h2).symm
    · have hmono := hf _ _ hge
      simp only [hmono, ↓reduceIte]
  · rfl

/-- **Knuth's 0-1 Principle**: Every comparator network commutes with every
    monotone boolean threshold predicate `f : TaggedItem → Bool`. -/
theorem applyNet_map_monotone (f : TaggedItem → Bool) (hf : IsMonotone f)
    (net : List (Nat × Nat)) (xs : List TaggedItem) :
    applyNetBool net (xs.map f) = (applyNetDesc net xs).map f := by
  unfold applyNetBool applyNetDesc applyNet
  induction net generalizing xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [applyWire_map_monotone f hf xs w]
    exact ih (applyWire itemGeDesc xs w)

-- ============================================================================
-- Exact 0-1 Top-K Specification & Compositional Certificate Checker
-- ============================================================================

def countTrue (bs : List Bool) : Nat :=
  bs.count true

def expectedTopKBool (k c : Nat) : List Bool :=
  let ones := min c k
  List.replicate ones true ++ List.replicate (k - ones) false

def TopK01Correct (n k : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ bs : List Bool, bs.length = n →
    (applyNetBool net bs).take k = expectedTopKBool k (countTrue bs)

def MergeTopK01Correct (k1 k2 k : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ c1 c2 : Nat, c1 ≤ k1 → c2 ≤ k2 →
    let inp :=
      List.replicate c1 true ++ List.replicate (k1 - c1) false ++
      List.replicate c2 true ++ List.replicate (k2 - c2) false
    (applyNetBool net inp).take k = expectedTopKBool k (c1 + c2)

def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 =>
    let sub := allBoolLists m
    sub.map (fun l => false :: l) ++ sub.map (fun l => true :: l)

private theorem mem_allBoolLists (n : Nat) (bs : List Bool) (h : bs.length = n) :
    bs ∈ allBoolLists n := by
  induction n generalizing bs with
  | zero =>
    cases bs with
    | nil => simp [allBoolLists]
    | cons _ _ => simp at h
  | succ m ih =>
    cases bs with
    | nil => simp at h
    | cons b tl =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have htl := ih tl h
      simp only [allBoolLists, List.mem_append, List.mem_map]
      cases b
      · left; exact ⟨tl, htl, rfl⟩
      · right; exact ⟨tl, htl, rfl⟩

def checkTopK01Exhaustive (n k : Nat) (net : List (Nat × Nat)) : Bool :=
  (allBoolLists n).all (fun bs =>
    (applyNetBool net bs).take k == expectedTopKBool k (countTrue bs))

theorem checkTopK01Exhaustive_sound (n k : Nat) (net : List (Nat × Nat))
    (h : checkTopK01Exhaustive n k net = true) :
    TopK01Correct n k net := by
  intro bs hlen
  simp only [checkTopK01Exhaustive, List.all_eq_true, beq_iff_eq] at h
  exact h bs (mem_allBoolLists n bs hlen)

def checkMergeTopK01 (k1 k2 k : Nat) (net : List (Nat × Nat)) : Bool :=
  (List.range (k1 + 1)).all (fun c1 =>
    (List.range (k2 + 1)).all (fun c2 =>
      let inp :=
        List.replicate c1 true ++ List.replicate (k1 - c1) false ++
        List.replicate c2 true ++ List.replicate (k2 - c2) false
      (applyNetBool net inp).take k == expectedTopKBool k (c1 + c2)))

theorem checkMergeTopK01_sound (k1 k2 k : Nat) (net : List (Nat × Nat))
    (h : checkMergeTopK01 k1 k2 k net = true) :
    MergeTopK01Correct k1 k2 k net := by
  intro c1 c2 hc1 hc2
  simp only [checkMergeTopK01, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h c1 (by omega) c2 (by omega)

-- ============================================================================
-- Wire Remapping on Disjoint / Strictly-Increasing Wire Lists
-- ============================================================================

def remapNet (wires : List Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map (fun w => (wires.getD w.1 0, wires.getD w.2 0))

def gather {α : Type} [Inhabited α] (wires : List Nat) (xs : List α) : List α :=
  wires.map (fun idx => xs.getD idx default)

def strictlyIncreasing (n : Nat) : List Nat → Prop
  | [] => True
  | [x] => x < n
  | x :: y :: rest => x < y ∧ strictlyIncreasing n (y :: rest)

private theorem getD_set_eq {α : Type} [Inhabited α] (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    (xs.set i v).getD i default = v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.set_cons_succ, List.getD_cons_succ]
      exact ih k (by simp at hi; omega)

private theorem getD_set_ne {α : Type} [Inhabited α] (xs : List α) (i j : Nat) (v : α)
    (hne : i ≠ j) :
    (xs.set i v).getD j default = xs.getD j default := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => rfl
    | succ k =>
      cases j with
      | zero => rfl
      | succ m =>
        simp only [List.set_cons_succ, List.getD_cons_succ]
        exact ih k m (fun h => hne (by omega))

private theorem strictlyIncreasing_lt_of_lt (n : Nat) (wires : List Nat)
    (hinc : strictlyIncreasing n wires) :
    (∀ u, u < wires.length → wires.getD u 0 < n) ∧
    (∀ u v, u < v → v < wires.length → wires.getD u 0 < wires.getD v 0) := by
  induction wires with
  | nil =>
    constructor
    · intro u hu; simp at hu
    · intro u v _ hv; simp at hv
  | cons x xs ih =>
    cases xs with
    | nil =>
      constructor
      · intro u hu
        cases u with
        | zero => exact hinc
        | succ _ => simp at hu
      · intro u v huv hv
        simp at hv
        omega
    | cons y ys =>
      rcases hinc with ⟨hxy, htail⟩
      have ⟨hlt_tail, hord_tail⟩ := ih htail
      constructor
      · intro u hu
        cases u with
        | zero =>
          have hy : y < n := hlt_tail 0 (by simp)
          exact Nat.lt_trans hxy hy
        | succ k =>
          have hk : k < (y :: ys).length := by simp only [List.length_cons] at hu ⊢; omega
          exact hlt_tail k hk
      · intro u v huv hv
        cases u with
        | zero =>
          cases v with
          | zero => omega
          | succ m =>
            cases m with
            | zero => exact hxy
            | succ m' =>
              have hm' : m' + 1 < (y :: ys).length := by simp only [List.length_cons] at hv ⊢; omega
              have h1 : y < (y :: ys).getD (m' + 1) 0 := hord_tail 0 (m' + 1) (by omega) hm'
              exact Nat.lt_trans hxy h1
        | succ k =>
          cases v with
          | zero => omega
          | succ m =>
            have hm : m < (y :: ys).length := by simp only [List.length_cons] at hv ⊢; omega
            exact hord_tail k m (by omega) hm

private theorem getElem_eq_getD {α : Type} [Inhabited α] (xs : List α) (i : Nat) (h : i < xs.length) :
    xs[i]'h = xs.getD i default := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (by simp at h; omega)

private theorem gather_applyWire_remap (wires : List Nat) (n : Nat)
    (hinc : strictlyIncreasing n wires)
    (bs : List Bool) (hlen : bs.length = n)
    (w : Nat × Nat) (hw : validWire wires.length w = true) :
    gather wires (applyWire boolGeDesc bs (wires.getD w.1 0, wires.getD w.2 0)) =
    applyWire boolGeDesc (gather wires bs) w := by
  have ⟨hlt_n, hord⟩ := strictlyIncreasing_lt_of_lt n wires hinc
  simp only [validWire, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨hw12, hw2⟩
  have hw1 : w.1 < wires.length := Nat.lt_trans hw12 hw2
  have hpq : wires.getD w.1 0 < wires.getD w.2 0 := hord w.1 w.2 hw12 hw2
  have hqn : wires.getD w.2 0 < n := hlt_n w.2 hw2
  have hpn : wires.getD w.1 0 < n := Nat.lt_trans hpq hqn
  have hgl : (gather wires bs).length = wires.length := List.length_map _ _
  have hget1 : (gather wires bs).getD w.1 default = bs.getD (wires.getD w.1 0) default := by
    unfold gather
    rw [getD_map (fun idx => bs.getD idx default) wires w.1 0 default hw1]
  have hget2 : (gather wires bs).getD w.2 default = bs.getD (wires.getD w.2 0) default := by
    unfold gather
    rw [getD_map (fun idx => bs.getD idx default) wires w.2 0 default hw2]
  unfold applyWire
  have hcA : (decide (wires.getD w.1 0 < wires.getD w.2 0) && decide (wires.getD w.2 0 < bs.length)) = true := by
    rw [hlen, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hpq, hqn⟩
  have hcB : (decide (w.1 < w.2) && decide (w.2 < (gather wires bs).length)) = true := by
    rw [hgl, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hw12, hw2⟩
  simp only [hcA, hcB, ↓reduceIte, hget1, hget2]
  cases hge : boolGeDesc (bs.getD (wires.getD w.1 0) default) (bs.getD (wires.getD w.2 0) default)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply List.ext_getElem
    · simp [gather]
    · intro idx hidx1 hidx2
      have hidx : idx < wires.length := by simpa [gather] using hidx1
      have hL : (gather wires ((bs.set (wires.getD w.1 0) (bs.getD (wires.getD w.2 0) default)).set
          (wires.getD w.2 0) (bs.getD (wires.getD w.1 0) default)))[idx]'hidx1 =
          ((bs.set (wires.getD w.1 0) (bs.getD (wires.getD w.2 0) default)).set
          (wires.getD w.2 0) (bs.getD (wires.getD w.1 0) default)).getD (wires.getD idx 0) default := by
        unfold gather
        simp only [List.getElem_map]
        have hwget : wires[idx]'hidx = wires.getD idx 0 := getElem_eq_getD wires idx hidx
        rw [hwget]
      have hR : (((gather wires bs).set w.1 (bs.getD (wires.getD w.2 0) default)).set
          w.2 (bs.getD (wires.getD w.1 0) default))[idx]'hidx2 =
          (((gather wires bs).set w.1 (bs.getD (wires.getD w.2 0) default)).set
          w.2 (bs.getD (wires.getD w.1 0) default)).getD idx default :=
        getElem_eq_getD _ idx hidx2
      rw [hL, hR]
      by_cases hi2 : idx = w.2
      · subst hi2
        rw [getD_set_eq _ (wires.getD w.2 0) _ (by rw [List.length_set, hlen]; exact hqn),
            getD_set_eq _ w.2 _ (by rw [List.length_set, hgl]; exact hw2)]
      · have hwi_ne_q : wires.getD idx 0 ≠ wires.getD w.2 0 := by
          intro heq
          rcases Nat.lt_trichotomy idx w.2 with hlt | he | hgt
          · have := hord idx w.2 hlt hw2; omega
          · exact hi2 he
          · have := hord w.2 idx hgt hidx; omega
        rw [getD_set_ne _ (wires.getD w.2 0) _ _ (Ne.symm hwi_ne_q),
            getD_set_ne _ w.2 _ _ (Ne.symm hi2)]
        by_cases hi1 : idx = w.1
        · subst hi1
          rw [getD_set_eq _ (wires.getD w.1 0) _ (by rw [hlen]; exact hpn),
              getD_set_eq _ w.1 _ (by rw [hgl]; exact hw1)]
        · have hwi_ne_p : wires.getD idx 0 ≠ wires.getD w.1 0 := by
            intro heq
            rcases Nat.lt_trichotomy idx w.1 with hlt | he | hgt
            · have := hord idx w.1 hlt hw1; omega
            · exact hi1 he
            · have := hord w.1 idx hgt hidx; omega
          rw [getD_set_ne _ (wires.getD w.1 0) _ _ (Ne.symm hwi_ne_p),
              getD_set_ne _ w.1 _ _ (Ne.symm hi1)]
          unfold gather
          rw [getD_map (fun i => bs.getD i default) wires idx 0 default hidx]
  · rfl

theorem gather_applyNet_remap (wires : List Nat) (n : Nat)
    (hinc : strictlyIncreasing n wires)
    (net : List (Nat × Nat))
    (hvalid : net.all (validWire wires.length) = true)
    (bs : List Bool) (hlen : bs.length = n) :
    gather wires (applyNetBool (remapNet wires net) bs) =
    applyNetBool net (gather wires bs) := by
  unfold applyNetBool applyNet remapNet
  induction net generalizing bs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons]
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hw, hws⟩
    have hstep := gather_applyWire_remap wires n hinc bs hlen w hw
    have hlen' : (applyWire boolGeDesc bs (wires.getD w.1 0, wires.getD w.2 0)).length = n := by
      rw [applyWire_length, hlen]
    rw [ih hws _ hlen', hstep]

theorem untouched_applyWire_remap (wires : List Nat) (n : Nat)
    (_hinc : strictlyIncreasing n wires)
    (bs : List Bool) (w : Nat × Nat) (hw : validWire wires.length w = true)
    (j : Nat) (hj : ∀ u, u < wires.length → wires.getD u 0 ≠ j) :
    (applyWire boolGeDesc bs (wires.getD w.1 0, wires.getD w.2 0)).getD j default =
    bs.getD j default := by
  simp only [validWire, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hw1 : w.1 < wires.length := Nat.lt_trans hw.1 hw.2
  have hp_ne : wires.getD w.1 0 ≠ j := hj w.1 hw1
  have hq_ne : wires.getD w.2 0 ≠ j := hj w.2 hw.2
  unfold applyWire
  split
  · split
    · rfl
    · rw [getD_set_ne _ _ _ _ hq_ne, getD_set_ne _ _ _ _ hp_ne]
  · rfl

theorem untouched_applyNet_remap (wires : List Nat) (n : Nat)
    (hinc : strictlyIncreasing n wires)
    (net : List (Nat × Nat)) (hvalid : net.all (validWire wires.length) = true)
    (bs : List Bool) (j : Nat) (hj : ∀ u, u < wires.length → wires.getD u 0 ≠ j) :
    (applyNetBool (remapNet wires net) bs).getD j default = bs.getD j default := by
  unfold applyNetBool applyNet remapNet
  induction net generalizing bs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.foldl_cons]
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    rw [ih hvalid.2, untouched_applyWire_remap wires n hinc bs w hvalid.1 j hj]

-- ============================================================================
-- Compositional Top-K Proof Tree (`TopKCert`)
-- ============================================================================

inductive TopKCert where
  | leaf (width : Nat) (k : Nat) (wires : List (Nat × Nat))
  | extractMax (width : Nat) (k : Nat)
  | splitMerge (left : TopKCert) (right : TopKCert) (k : Nat) (mergeWires : List (Nat × Nat))
  | partitionMerge (leftWires rightWires : List Nat) (left : TopKCert) (right : TopKCert)
      (k : Nat) (mergeWires : List (Nat × Nat))
  deriving Repr

def TopKCert.width : TopKCert → Nat
  | .leaf w _ _ => w
  | .extractMax w _ => w
  | .splitMerge l r _ _ => l.width + r.width
  | .partitionMerge _ _ l r _ _ => l.width + r.width

def TopKCert.outK : TopKCert → Nat
  | .leaf w k _ => min k w
  | .extractMax w k => min k w
  | .splitMerge l r k _ => min k (l.width + r.width)
  | .partitionMerge _ _ l r k _ => min k (l.width + r.width)

def strictlyIncreasingB (n : Nat) : List Nat → Bool
  | [] => true
  | [x] => decide (x < n)
  | x :: y :: rest => decide (x < y) && strictlyIncreasingB n (y :: rest)

def mergeSortedFuel : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, [], bs => bs
  | _ + 1, as, [] => as
  | fuel + 1, a :: as, b :: bs =>
    if a < b then a :: mergeSortedFuel fuel as (b :: bs)
    else b :: mergeSortedFuel fuel (a :: as) bs

def mergeSorted (lw rw : List Nat) : List Nat :=
  mergeSortedFuel (lw.length + rw.length) lw rw

def buildPartitionInputFuel : Nat → List Nat → List Nat → Nat → Nat → List Bool
  | 0, _, _, _, _ => []
  | _ + 1, [], rw, _, c2 => List.replicate c2 true ++ List.replicate (rw.length - c2) false
  | _ + 1, lw, [], c1, _ => List.replicate c1 true ++ List.replicate (lw.length - c1) false
  | fuel + 1, a :: as, b :: bs, c1, c2 =>
    if a < b then
      decide (0 < c1) :: buildPartitionInputFuel fuel as (b :: bs) (c1 - 1) c2
    else
      decide (0 < c2) :: buildPartitionInputFuel fuel (a :: as) bs c1 (c2 - 1)

def buildPartitionInput (lw rw : List Nat) (c1 c2 : Nat) : List Bool :=
  buildPartitionInputFuel (lw.length + rw.length) lw rw c1 c2

def PartitionMergeTopK01Correct (lwSurv rwSurv : List Nat) (k : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ c1 c2 : Nat, c1 ≤ lwSurv.length → c2 ≤ rwSurv.length →
    (applyNetBool net (buildPartitionInput lwSurv rwSurv c1 c2)).take k =
      expectedTopKBool k (c1 + c2)

def checkPartitionMergeTopK01 (lwSurv rwSurv : List Nat) (k : Nat) (net : List (Nat × Nat)) : Bool :=
  (List.range (lwSurv.length + 1)).all (fun c1 =>
    (List.range (rwSurv.length + 1)).all (fun c2 =>
      (applyNetBool net (buildPartitionInput lwSurv rwSurv c1 c2)).take k ==
        expectedTopKBool k (c1 + c2)))

theorem checkPartitionMergeTopK01_sound (lwSurv rwSurv : List Nat) (k : Nat) (net : List (Nat × Nat))
    (h : checkPartitionMergeTopK01 lwSurv rwSurv k net = true) :
    PartitionMergeTopK01Correct lwSurv rwSurv k net := by
  intro c1 c2 hc1 hc2
  simp only [checkPartitionMergeTopK01, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h c1 (by omega) c2 (by omega)

def extractPass (pos width : Nat) : List (Nat × Nat) :=
  (List.range (width - pos - 1)).map (fun d => (pos, pos + 1 + d))

def extractMaxNet (width k : Nat) : List (Nat × Nat) :=
  (List.range (min k width)).flatMap (fun pos => extractPass pos width)

def TopKCert.flatten : TopKCert → List (Nat × Nat)
  | .leaf _ _ wires => wires
  | .extractMax w k => extractMaxNet w k
  | .splitMerge l r _ mergeWires =>
    let n1 := l.width
    let n2 := r.width
    let k1 := l.outK
    let k2 := r.outK
    let leftWires := List.range n1
    let rightWires := List.range' n1 n2
    let survWires := List.range k1 ++ List.range' n1 k2
    remapNet leftWires l.flatten ++
    remapNet rightWires r.flatten ++
    remapNet survWires mergeWires
  | .partitionMerge leftWires rightWires l r _ mergeWires =>
    let k1 := l.outK
    let k2 := r.outK
    let survWires := mergeSorted (leftWires.take k1) (rightWires.take k2)
    remapNet leftWires l.flatten ++
    remapNet rightWires r.flatten ++
    remapNet survWires mergeWires

def TopKCert.check : TopKCert → Bool
  | .leaf w k wires =>
    (k <= w) && (w <= 8) &&
    wires.all (validWire w) &&
    checkTopK01Exhaustive w k wires
  | .extractMax w k => k <= w
  | .splitMerge l r k mergeWires =>
    let k1 := l.outK
    let k2 := r.outK
    (k <= l.width + r.width) &&
    (k1 == min k l.width) &&
    (k2 == min k r.width) &&
    l.check && r.check &&
    mergeWires.all (validWire (k1 + k2)) &&
    checkMergeTopK01 k1 k2 (min k (l.width + r.width)) mergeWires
  | .partitionMerge leftWires rightWires l r k mergeWires =>
    let n := l.width + r.width
    let k1 := l.outK
    let k2 := r.outK
    let lwSurv := leftWires.take k1
    let rwSurv := rightWires.take k2
    let survWires := mergeSorted lwSurv rwSurv
    (k <= n) &&
    (leftWires.length == l.width) &&
    (rightWires.length == r.width) &&
    strictlyIncreasingB n leftWires &&
    strictlyIncreasingB n rightWires &&
    (mergeSorted leftWires rightWires == List.range n) &&
    strictlyIncreasingB n survWires &&
    (survWires.take (min k n) == List.range (min k n)) &&
    (k1 == min k l.width) &&
    (k2 == min k r.width) &&
    l.check && r.check &&
    mergeWires.all (validWire (k1 + k2)) &&
    checkPartitionMergeTopK01 lwSurv rwSurv (min k n) mergeWires

-- Helper lemmas for `extractMax` soundness on 0-1 sequences.

private theorem applyNet_append {α : Type} [Inhabited α] (ge : α → α → Bool)
    (net1 net2 : List (Nat × Nat)) (xs : List α) :
    applyNet ge (net1 ++ net2) xs = applyNet ge net2 (applyNet ge net1 xs) := by
  unfold applyNet
  exact List.foldl_append (applyWire ge) xs net1 net2

private theorem applyWire_bool_countTrue (bs : List Bool) (w : Nat × Nat) :
    countTrue (applyWire boolGeDesc bs w) = countTrue bs := by
  unfold applyWire
  split
  · rename_i hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
    rcases hlt with ⟨hij, hj⟩
    have hi : w.1 < bs.length := Nat.lt_trans hij hj
    cases hge : boolGeDesc (bs.getD w.1 default) (bs.getD w.2 default)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbi : bs.getD w.1 default = false := by
        cases h1 : bs.getD w.1 default
        · rfl
        · rw [h1] at hge; simp [boolGeDesc] at hge
      have hbj : bs.getD w.2 default = true := by
        cases h2 : bs.getD w.2 default
        · rw [hbi, h2] at hge; simp [boolGeDesc] at hge
        · rfl
      rw [hbi, hbj]
      have count_set : ∀ (l : List Bool) (idx : Nat) (v : Bool),
          idx < l.length →
          countTrue (l.set idx v) + (if l.getD idx default then 1 else 0) =
          countTrue l + (if v then 1 else 0) := by
        intro l idx v hidx
        induction l generalizing idx with
        | nil => simp at hidx
        | cons x xs ih =>
          cases idx with
          | zero =>
            simp only [List.set_cons_zero, List.getD_cons_zero, countTrue, List.count_cons]
            cases x <;> cases v <;> simp [beq_iff_eq] <;> omega
          | succ m =>
            simp only [List.set_cons_succ, List.getD_cons_succ, countTrue, List.count_cons]
            have hrec := ih m (by simp at hidx; omega)
            unfold countTrue at hrec
            cases x
            · simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hrec ⊢
              omega
            · simp only [beq_self_eq_true, ↓reduceIte] at hrec ⊢
              omega
      have h1 := count_set bs w.1 true hi
      have h2 := count_set (bs.set w.1 true) w.2 false (by simp [hj])
      have hget_j : (bs.set w.1 true).getD w.2 default = true := by
        rw [getD_set_ne bs w.1 w.2 true (by omega), hbj]
      rw [hbi] at h1
      rw [hget_j] at h2
      simp at h1 h2
      omega
    · rfl
  · rfl

theorem applyNetBool_countTrue (net : List (Nat × Nat)) (bs : List Bool) :
    countTrue (applyNetBool net bs) = countTrue bs := by
  unfold applyNetBool applyNet
  induction net generalizing bs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [ih, applyWire_bool_countTrue]

private theorem extractPass_preserves_prefix (pos width : Nat) (bs : List Bool)
    (j : Nat) (hj : j < pos) :
    (applyNetBool (extractPass pos width) bs).getD j default = bs.getD j default := by
  unfold extractPass applyNetBool applyNet
  have hgen : ∀ (ds : List Nat) (cur : List Bool),
      ((ds.map (fun d => (pos, pos + 1 + d))).foldl (applyWire boolGeDesc) cur).getD j default =
      cur.getD j default := by
    intro ds
    induction ds with
    | nil => intro cur; rfl
    | cons d ds ih =>
      intro cur
      simp only [List.map_cons, List.foldl_cons]
      rw [ih]
      unfold applyWire
      split
      · split
        · rfl
        · rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
      · rfl
  exact hgen _ bs

private theorem extractPass_lifts_true (pos width : Nat) (bs : List Bool)
    (hlen : bs.length = width) (hpos : pos < width) :
    ((applyNetBool (extractPass pos width) bs).getD pos default = true) ↔
    (∃ j, pos ≤ j ∧ j < width ∧ bs.getD j default = true) := by
  have hstep : ∀ (m : Nat) (cur : List Bool),
      cur.length = width → pos + m < width →
      ((((List.range m).map (fun d => (pos, pos + 1 + d))).foldl (applyWire boolGeDesc) cur).getD pos default = true ↔
      (∃ j, pos ≤ j ∧ j ≤ pos + m ∧ cur.getD j default = true)) := by
    intro m
    induction m with
    | zero =>
      intro cur _ _
      simp only [List.range_zero, List.map_nil, List.foldl_nil, Nat.add_zero]
      constructor
      · intro h; exact ⟨pos, Nat.le_refl _, Nat.le_refl _, h⟩
      · rintro ⟨j, h1, h2, hj⟩
        have hjp : j = pos := by omega
        rw [hjp] at hj
        exact hj
    | succ m ih =>
      intro cur hcl hlt
      rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      let prev := ((List.range m).map (fun d => (pos, pos + 1 + d))).foldl (applyWire boolGeDesc) cur
      have hplen : prev.length = width := by
        have := applyNet_length boolGeDesc ((List.range m).map (fun d => (pos, pos + 1 + d))) cur
        simpa [prev, applyNet, hcl] using this
      have huntouched : prev.getD (pos + 1 + m) default = cur.getD (pos + 1 + m) default := by
        have haux : ∀ (ds : List Nat) (c : List Bool),
            (∀ d ∈ ds, d < m) →
            ((ds.map (fun d => (pos, pos + 1 + d))).foldl (applyWire boolGeDesc) c).getD (pos + 1 + m) default =
            c.getD (pos + 1 + m) default := by
          intro ds
          induction ds with
          | nil => intro c _; rfl
          | cons d ds ihd =>
            intro c hds
            simp only [List.map_cons, List.foldl_cons]
            rw [ihd _ (fun x hx => hds x (List.mem_cons_of_mem _ hx))]
            have hdm : d < m := hds d (List.mem_cons_self _ _)
            unfold applyWire
            split
            · split
              · rfl
              · rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
            · rfl
        exact haux (List.range m) cur (fun d hd => List.mem_range.mp hd)
      have hwire : (applyWire boolGeDesc prev (pos, pos + 1 + m)).getD pos default =
          (prev.getD pos default || prev.getD (pos + 1 + m) default) := by
        unfold applyWire
        have hc : (decide (pos < pos + 1 + m) && decide (pos + 1 + m < prev.length)) = true := by
          simp [hplen]; omega
        simp only [hc, ↓reduceIte]
        cases hp : prev.getD pos default <;> cases hq : prev.getD (pos + 1 + m) default
        · simp only [boolGeDesc, Bool.not_false, Bool.or_true, Bool.or_false, ↓reduceIte, hp]
        · simp only [boolGeDesc, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rw [getD_set_ne _ (pos + 1 + m) pos _ (by omega), getD_set_eq _ pos _ (by omega)]
          rfl
        · simp only [boolGeDesc, Bool.true_or, Bool.or_false, ↓reduceIte, hp]
        · simp only [boolGeDesc, Bool.true_or, ↓reduceIte, hp]
      change (applyWire boolGeDesc prev (pos, pos + 1 + m)).getD pos default = true ↔ _
      rw [hwire, Bool.or_eq_true, huntouched, ih cur hcl (by omega)]
      constructor
      · rintro (⟨j, h1, h2, hj⟩ | hlast)
        · exact ⟨j, h1, by omega, hj⟩
        · exact ⟨pos + 1 + m, by omega, by omega, hlast⟩
      · rintro ⟨j, h1, h2, hj⟩
        by_cases heq : j = pos + 1 + m
        · right; subst heq; exact hj
        · left; exact ⟨j, h1, by omega, hj⟩
  unfold extractPass applyNetBool applyNet
  have h := hstep (width - pos - 1) bs hlen (by omega)
  constructor
  · intro ht
    obtain ⟨j, h1, h2, hj⟩ := h.mp ht
    exact ⟨j, h1, by omega, hj⟩
  · rintro ⟨j, h1, h2, hj⟩
    exact h.mpr ⟨j, h1, by omega, hj⟩

private theorem countTrue_take_plus_drop (bs : List Bool) (p : Nat) :
    countTrue (bs.take p) + countTrue (bs.drop p) = countTrue bs := by
  unfold countTrue
  rw [← List.count_append, List.take_append_drop]

private theorem exists_true_of_countTrue_drop_pos (bs : List Bool) (p : Nat)
    (hpos : 0 < countTrue (bs.drop p)) :
    ∃ j, p ≤ j ∧ j < bs.length ∧ bs.getD j default = true := by
  have hmem : true ∈ bs.drop p := List.count_pos_iff.mp hpos
  obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hmem
  have hlt : p + idx < bs.length := by simp only [List.length_drop] at hidx; omega
  refine ⟨p + idx, by omega, hlt, ?_⟩
  rw [← getElem_eq_getD bs (p + idx) hlt]
  simpa [List.getElem_drop] using hval

private theorem countTrue_expectedTopKBool (k c : Nat) :
    countTrue (expectedTopKBool k c) = min c k := by
  unfold expectedTopKBool countTrue
  rw [List.count_append, List.count_replicate_self]
  have hz : (List.replicate (k - min c k) false).count true = 0 := by
    rw [List.count_eq_zero]
    intro h
    have := List.eq_of_mem_replicate h
    cases this
  omega

private theorem take_succ_eq_append_getD (bs : List Bool) (p : Nat) (hp : p < bs.length) :
    bs.take (p + 1) = bs.take p ++ [bs.getD p default] := by
  induction bs generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    cases p with
    | zero => rfl
    | succ m =>
      simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
      rw [ih m (by simp at hp; omega)]

private theorem replicate_succ_append {α : Type} (n : Nat) (a : α) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change a :: List.replicate (m + 1) a = a :: List.replicate m a ++ [a]
    rw [ih]
    rfl

/-- Soundness of `extractMaxNet` (bubble-selection top-`k`) on ALL widths `n` and `k ≤ n`. -/
theorem extractMaxNet_sound (n k : Nat) (hk : k ≤ n) :
    TopK01Correct n k (extractMaxNet n k) := by
  intro bs hlen
  unfold extractMaxNet
  have hmin : min k n = k := Nat.min_eq_left hk
  rw [hmin]
  have hind : ∀ m, m ≤ k →
      (applyNetBool ((List.range m).flatMap (fun pos => extractPass pos n)) bs).take m =
      expectedTopKBool m (countTrue bs) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [expectedTopKBool]
    | succ m ih =>
      intro hmk
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      unfold applyNetBool
      rw [applyNet_append]
      let prev := applyNetBool ((List.range m).flatMap (fun pos => extractPass pos n)) bs
      have hprev_take : prev.take m = expectedTopKBool m (countTrue bs) := ih (by omega)
      have hprev_len : prev.length = n :=
        (applyNet_length boolGeDesc ((List.range m).flatMap (fun pos => extractPass pos n)) bs).trans hlen
      have hprev_cnt : countTrue prev = countTrue bs := applyNetBool_countTrue _ bs
      let cur := applyNetBool (extractPass m n) prev
      have hcur_len : cur.length = n :=
        (applyNet_length boolGeDesc (extractPass m n) prev).trans hprev_len
      have hcur_take_m : cur.take m = prev.take m := by
        apply List.ext_getElem
        · simp [hcur_len, hprev_len]
        · intro j hj1 hj2
          have hjm : j < m := by simp only [List.length_take] at hj1; omega
          have hjn : j < n := by omega
          have h1 : (cur.take m)[j]'hj1 = cur.getD j default := by
            rw [List.getElem_take, getElem_eq_getD cur j (by omega)]
          have h2 : (prev.take m)[j]'hj2 = prev.getD j default := by
            rw [List.getElem_take, getElem_eq_getD prev j (by omega)]
          rw [h1, h2]
          exact extractPass_preserves_prefix m n prev j hjm
      have hsplit := countTrue_take_plus_drop prev m
      rw [hprev_take, countTrue_expectedTopKBool, hprev_cnt] at hsplit
      have hslot : cur.getD m default = decide (m < countTrue bs) := by
        by_cases hgt : m < countTrue bs
        · simp only [decide_eq_true hgt]
          have hdrop_pos : 0 < countTrue (prev.drop m) := by omega
          have hex := exists_true_of_countTrue_drop_pos prev m hdrop_pos
          rw [hprev_len] at hex
          exact (extractPass_lifts_true m n prev hprev_len (by omega)).mpr hex
        · simp only [decide_eq_false hgt]
          cases hcm : cur.getD m default
          · rfl
          · exfalso
            obtain ⟨j, hj1, hj2, hjt⟩ := (extractPass_lifts_true m n prev hprev_len (by omega)).mp hcm
            have hzero : countTrue (prev.drop m) = 0 := by omega
            have hmem : true ∈ prev.drop m := by
              have hjidx : j - m < (prev.drop m).length := by simp [hprev_len]; omega
              have hval : (prev.drop m)[j - m]'hjidx = true := by
                simp only [List.getElem_drop]
                have hadd : m + (j - m) = j := by omega
                have hlt : j < prev.length := by omega
                have hlt' : m + (j - m) < prev.length := by omega
                have heq : prev[m + (j - m)]'hlt' = prev.getD (m + (j - m)) default :=
                  getElem_eq_getD prev (m + (j - m)) hlt'
                rw [heq, hadd]
                exact hjt
              exact List.mem_iff_getElem.mpr ⟨j - m, hjidx, hval⟩
            have hpos := List.count_pos_iff.mpr hmem
            unfold countTrue at hzero
            omega
      change cur.take (m + 1) = expectedTopKBool (m + 1) (countTrue bs)
      rw [take_succ_eq_append_getD cur m (by omega), hcur_take_m, hprev_take, hslot]
      unfold expectedTopKBool
      by_cases hgt : m < countTrue bs
      · simp only [decide_eq_true hgt]
        have h1 : min (countTrue bs) m = m := by omega
        have h2 : min (countTrue bs) (m + 1) = m + 1 := by omega
        rw [h1, h2]
        simp [replicate_succ_append]
      · simp only [decide_eq_false hgt]
        have h1 : min (countTrue bs) m = countTrue bs := by omega
        have h2 : min (countTrue bs) (m + 1) = countTrue bs := by omega
        rw [h1, h2]
        have hsub : m + 1 - countTrue bs = (m - countTrue bs) + 1 := by omega
        rw [hsub, replicate_succ_append, ← List.append_assoc]
  exact hind k (Nat.le_refl k)

-- Helpers for `splitMerge` soundness.

private theorem strictlyIncreasing_range' (start len n : Nat) (h : start + len ≤ n) :
    strictlyIncreasing n (List.range' start len) := by
  induction len generalizing start with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero =>
      simp only [List.range', strictlyIncreasing]
      omega
    | succ m' =>
      simp only [List.range', strictlyIncreasing]
      exact ⟨by omega, ih (start + 1) (by omega)⟩

private theorem strictlyIncreasing_surv (k1 n1 k2 n2 : Nat)
    (hk1 : k1 ≤ n1) (hk2 : k2 ≤ n2) :
    strictlyIncreasing (n1 + n2) (List.range k1 ++ List.range' n1 k2) := by
  rw [List.range_eq_range']
  have haux : ∀ (s len : Nat), s + len ≤ n1 →
      strictlyIncreasing (n1 + n2) (List.range' s len ++ List.range' n1 k2) := by
    intro s len
    induction len generalizing s with
    | zero =>
      intro _
      simp only [List.range', List.nil_append]
      exact strictlyIncreasing_range' n1 k2 (n1 + n2) (by omega)
    | succ m ih =>
      intro hle
      cases m with
      | zero =>
        simp only [List.range', List.singleton_append]
        cases k2 with
        | zero =>
          simp only [List.range', strictlyIncreasing]; omega
        | succ k2' =>
          simp only [List.range', strictlyIncreasing]
          exact ⟨by omega, strictlyIncreasing_range' n1 (k2' + 1) (n1 + n2) (by omega)⟩
      | succ m' =>
        simp only [List.range', List.cons_append, strictlyIncreasing]
        exact ⟨by omega, ih (s + 1) (by omega)⟩
  exact haux 0 k1 (by omega)

private theorem gather_range_eq_take (k : Nat) (bs : List Bool) (hk : k ≤ bs.length) :
    gather (List.range k) bs = bs.take k := by
  apply List.ext_getElem
  · simp [gather]; omega
  · intro i hi1 hi2
    have hik : i < k := by simpa [gather] using hi1
    have hib : i < bs.length := by omega
    simp only [gather, List.getElem_map, List.getElem_range, List.getElem_take]
    exact (getElem_eq_getD bs i hib).symm

private theorem gather_range'_eq_slice (s len : Nat) (bs : List Bool) (hle : s + len ≤ bs.length) :
    gather (List.range' s len) bs = (bs.drop s).take len := by
  apply List.ext_getElem
  · simp [gather]; omega
  · intro i hi1 hi2
    have hil : i < len := by simpa [gather] using hi1
    have hib : s + i < bs.length := by omega
    simp only [gather, List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_drop, Nat.one_mul]
    exact (getElem_eq_getD bs (s + i) hib).symm

private theorem strictlyIncreasingB_sound (n : Nat) (ws : List Nat)
    (h : strictlyIncreasingB n ws = true) :
    strictlyIncreasing n ws := by
  induction ws with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [strictlyIncreasingB, decide_eq_true_eq] at h
      exact h
    | cons y ys =>
      simp only [strictlyIncreasingB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, ih h.2⟩

private theorem mergeSortedFuel_length (fuel : Nat) (lw rw : List Nat)
    (hfuel : lw.length + rw.length ≤ fuel) :
    (mergeSortedFuel fuel lw rw).length = lw.length + rw.length := by
  induction fuel generalizing lw rw with
  | zero =>
    cases lw with
    | nil =>
      cases rw with
      | nil => rfl
      | cons _ _ => simp at hfuel
    | cons _ _ => simp at hfuel
  | succ f ih =>
    cases lw with
    | nil => simp [mergeSortedFuel]
    | cons a as =>
      cases rw with
      | nil => simp [mergeSortedFuel]
      | cons b bs =>
        simp only [mergeSortedFuel]
        split
        · simp only [List.length_cons]
          rw [ih as (b :: bs) (by simp only [List.length_cons] at hfuel ⊢; omega)]
          simp only [List.length_cons]; omega
        · simp only [List.length_cons]
          rw [ih (a :: as) bs (by simp only [List.length_cons] at hfuel ⊢; omega)]
          simp only [List.length_cons]; omega

private theorem mergeSorted_length (lw rw : List Nat) :
    (mergeSorted lw rw).length = lw.length + rw.length :=
  mergeSortedFuel_length (lw.length + rw.length) lw rw (Nat.le_refl _)

private theorem mergeSortedFuel_count (fuel : Nat) (lw rw : List Nat)
    (hfuel : lw.length + rw.length ≤ fuel) (x : Nat) :
    (mergeSortedFuel fuel lw rw).count x = lw.count x + rw.count x := by
  induction fuel generalizing lw rw with
  | zero =>
    cases lw with
    | nil =>
      cases rw with
      | nil => rfl
      | cons _ _ => simp at hfuel
    | cons _ _ => simp at hfuel
  | succ f ih =>
    cases lw with
    | nil => simp [mergeSortedFuel]
    | cons a as =>
      cases rw with
      | nil => simp [mergeSortedFuel]
      | cons b bs =>
        simp only [mergeSortedFuel]
        split
        · simp only [List.count_cons]
          rw [ih as (b :: bs) (by simp only [List.length_cons] at hfuel ⊢; omega)]
          simp only [List.count_cons]; omega
        · simp only [List.count_cons]
          rw [ih (a :: as) bs (by simp only [List.length_cons] at hfuel ⊢; omega)]
          simp only [List.count_cons]; omega

private theorem mergeSorted_count (lw rw : List Nat) (x : Nat) :
    (mergeSorted lw rw).count x = lw.count x + rw.count x :=
  mergeSortedFuel_count (lw.length + rw.length) lw rw (Nat.le_refl _) x

private theorem range_count_le_one (n x : Nat) : (List.range n).count x ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.count_append, List.count_singleton]
    by_cases hxm : x = m
    · subst hxm
      have hzero : (List.range x).count x = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        have := List.mem_range.mp hmem
        omega
      simp [hzero]
    · have hne : (m == x) = false := beq_false_of_ne (Ne.symm hxm)
      simp [hne]
      exact ih

private theorem partition_disjoint (lw rw : List Nat) (n : Nat)
    (hpart : mergeSorted lw rw = List.range n)
    (u v : Nat) (hu : u < lw.length) (hv : v < rw.length) :
    lw.getD u 0 ≠ rw.getD v 0 := by
  intro heq
  let x := lw.getD u 0
  have hmemL : x ∈ lw := by
    have h1 : lw[u]'hu = x := getElem_eq_getD lw u hu
    exact h1 ▸ List.getElem_mem hu
  have hmemR : x ∈ rw := by
    have h2 : rw[v]'hv = x := (getElem_eq_getD rw v hv).trans heq.symm
    exact h2 ▸ List.getElem_mem hv
  have hcL : 1 ≤ lw.count x := List.count_pos_iff.mpr hmemL
  have hcR : 1 ≤ rw.count x := List.count_pos_iff.mpr hmemR
  have hsum : (mergeSorted lw rw).count x = lw.count x + rw.count x := mergeSorted_count lw rw x
  rw [hpart] at hsum
  have hle := range_count_le_one n x
  omega

private theorem countTrue_gather_mergeSortedFuel (fuel : Nat) (lw rw : List Nat)
    (hfuel : lw.length + rw.length ≤ fuel) (bs : List Bool) :
    countTrue (gather (mergeSortedFuel fuel lw rw) bs) =
    countTrue (gather lw bs) + countTrue (gather rw bs) := by
  induction fuel generalizing lw rw with
  | zero =>
    cases lw with
    | nil =>
      cases rw with
      | nil => rfl
      | cons _ _ => simp at hfuel
    | cons _ _ => simp at hfuel
  | succ f ih =>
    cases lw with
    | nil => simp [mergeSortedFuel, gather, countTrue]
    | cons a as =>
      cases rw with
      | nil => simp [mergeSortedFuel, gather, countTrue]
      | cons b bs_r =>
        simp only [mergeSortedFuel]
        split
        · simp only [gather, List.map_cons, countTrue, List.count_cons]
          have h := ih as (b :: bs_r) (by simp only [List.length_cons] at hfuel ⊢; omega)
          simp only [gather, List.map_cons, countTrue, List.count_cons] at h
          omega
        · simp only [gather, List.map_cons, countTrue, List.count_cons]
          have h := ih (a :: as) bs_r (by simp only [List.length_cons] at hfuel ⊢; omega)
          simp only [gather, List.map_cons, countTrue, List.count_cons] at h
          omega

private theorem countTrue_gather_mergeSorted (lw rw : List Nat) (bs : List Bool) :
    countTrue (gather (mergeSorted lw rw) bs) =
    countTrue (gather lw bs) + countTrue (gather rw bs) :=
  countTrue_gather_mergeSortedFuel (lw.length + rw.length) lw rw (Nat.le_refl _) bs

private theorem gather_mergeSortedFuel_eq_buildPartitionInputFuel
    (fuel : Nat) (lw rw : List Nat) (hfuel : lw.length + rw.length ≤ fuel)
    (s : List Bool) (c1 c2 : Nat)
    (hl : gather lw s = List.replicate c1 true ++ List.replicate (lw.length - c1) false)
    (hr : gather rw s = List.replicate c2 true ++ List.replicate (rw.length - c2) false)
    (hc1 : c1 ≤ lw.length) (hc2 : c2 ≤ rw.length) :
    gather (mergeSortedFuel fuel lw rw) s = buildPartitionInputFuel fuel lw rw c1 c2 := by
  induction fuel generalizing lw rw c1 c2 with
  | zero =>
    cases lw with
    | nil =>
      cases rw with
      | nil => rfl
      | cons _ _ => simp at hfuel
    | cons _ _ => simp at hfuel
  | succ f ih =>
    cases lw with
    | nil =>
      simp only [mergeSortedFuel, buildPartitionInputFuel]
      exact hr
    | cons a as =>
      cases rw with
      | nil =>
        simp only [mergeSortedFuel, buildPartitionInputFuel]
        exact hl
      | cons b bs_r =>
        simp only [mergeSortedFuel, buildPartitionInputFuel]
        split
        · simp only [gather, List.map_cons]
          cases c1 with
          | zero =>
            simp only [List.length_cons, Nat.sub_zero, List.replicate_zero, List.nil_append,
              List.replicate_succ, gather, List.map_cons, List.cons.injEq] at hl
            have hlt0 : decide (0 < 0) = false := rfl
            simp only [hlt0, Nat.zero_sub, List.cons.injEq]
            exact ⟨hl.1, ih as (b :: bs_r) (by simp only [List.length_cons] at hfuel ⊢; omega) 0 c2
              (by simpa [gather] using hl.2) hr (Nat.zero_le _) hc2⟩
          | succ c1' =>
            simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, List.replicate_succ,
              List.cons_append, gather, List.map_cons, List.cons.injEq] at hl
            have hgt : decide (0 < c1' + 1) = true := decide_eq_true (Nat.zero_lt_succ c1')
            simp only [hgt, Nat.add_sub_cancel, List.cons.injEq]
            exact ⟨hl.1, ih as (b :: bs_r) (by simp only [List.length_cons] at hfuel ⊢; omega) c1' c2
              (by simpa [gather] using hl.2) hr (by simp at hc1; omega) hc2⟩
        · simp only [gather, List.map_cons]
          cases c2 with
          | zero =>
            simp only [List.length_cons, Nat.sub_zero, List.replicate_zero, List.nil_append,
              List.replicate_succ, gather, List.map_cons, List.cons.injEq] at hr
            have hlt0 : decide (0 < 0) = false := rfl
            simp only [hlt0, Nat.zero_sub, List.cons.injEq]
            exact ⟨hr.1, ih (a :: as) bs_r (by simp only [List.length_cons] at hfuel ⊢; omega) c1 0
              hl (by simpa [gather] using hr.2) hc1 (Nat.zero_le _)⟩
          | succ c2' =>
            simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, List.replicate_succ,
              List.cons_append, gather, List.map_cons, List.cons.injEq] at hr
            have hgt : decide (0 < c2' + 1) = true := decide_eq_true (Nat.zero_lt_succ c2')
            simp only [hgt, Nat.add_sub_cancel, List.cons.injEq]
            exact ⟨hr.1, ih (a :: as) bs_r (by simp only [List.length_cons] at hfuel ⊢; omega) c1 c2'
              hl (by simpa [gather] using hr.2) hc1 (by simp at hc2; omega)⟩

private theorem gather_mergeSorted_eq_buildPartitionInput
    (lw rw : List Nat) (s : List Bool) (c1 c2 : Nat)
    (hl : gather lw s = List.replicate c1 true ++ List.replicate (lw.length - c1) false)
    (hr : gather rw s = List.replicate c2 true ++ List.replicate (rw.length - c2) false)
    (hc1 : c1 ≤ lw.length) (hc2 : c2 ≤ rw.length) :
    gather (mergeSorted lw rw) s = buildPartitionInput lw rw c1 c2 :=
  gather_mergeSortedFuel_eq_buildPartitionInputFuel
    (lw.length + rw.length) lw rw (Nat.le_refl _) s c1 c2 hl hr hc1 hc2

private theorem gather_take_eq_take_gather (ws : List Nat) (k : Nat) (bs : List Bool) :
    gather (ws.take k) bs = (gather ws bs).take k := by
  unfold gather
  exact List.map_take _ _ _

/-- Validity of `TopKCert.flatten`: every wire satisfies `0 ≤ i < j < cert.width`. -/
theorem TopKCert.flatten_valid (c : TopKCert) (hc : c.check = true) :
    c.flatten.all (validWire c.width) = true := by
  have hremap_valid : ∀ (wires : List Nat) (n : Nat) (net : List (Nat × Nat)),
      strictlyIncreasing n wires → net.all (validWire wires.length) = true →
      (remapNet wires net).all (validWire n) = true := by
    intro wires n net hinc hnet
    have ⟨hlt_n, hord⟩ := strictlyIncreasing_lt_of_lt n wires hinc
    simp only [remapNet, List.all_eq_true, List.mem_map] at hnet ⊢
    rintro w' ⟨w, hw_mem, rfl⟩
    have hwv := hnet w hw_mem
    simp only [validWire, Bool.and_eq_true, decide_eq_true_eq] at hwv ⊢
    exact ⟨hord w.1 w.2 hwv.1 hwv.2, hlt_n w.2 hwv.2⟩
  induction c with
  | leaf w k wires =>
    simp only [TopKCert.check, Bool.and_eq_true] at hc
    exact hc.1.2
  | extractMax w k =>
    simp only [TopKCert.flatten, TopKCert.width, extractMaxNet, List.all_eq_true]
    intro wire hmem
    simp only [List.mem_flatMap, List.mem_range, extractPass, List.mem_map] at hmem
    rcases hmem with ⟨pos, hpos, d, hd, rfl⟩
    simp only [validWire, Bool.and_eq_true, decide_eq_true_eq]
    omega
  | splitMerge l r k mergeWires ihl ihr =>
    simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨hk, hk1⟩, hk2⟩, hlc⟩, hrc⟩, hmw⟩, _⟩
    have hlv := ihl hlc
    have hrv := ihr hrc
    simp only [TopKCert.flatten, TopKCert.width, List.all_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply hremap_valid (List.range l.width) (l.width + r.width) l.flatten
      · rw [List.range_eq_range']; exact strictlyIncreasing_range' 0 l.width (l.width + r.width) (by omega)
      · simpa [List.length_range] using hlv
    · apply hremap_valid (List.range' l.width r.width) (l.width + r.width) r.flatten
      · exact strictlyIncreasing_range' l.width r.width (l.width + r.width) (by omega)
      · simpa [List.length_range'] using hrv
    · apply hremap_valid (List.range l.outK ++ List.range' l.width r.outK) (l.width + r.width) mergeWires
      · exact strictlyIncreasing_surv l.outK l.width r.outK r.width (by omega) (by omega)
      · simpa [List.length_append, List.length_range, List.length_range'] using hmw
  | partitionMerge leftWires rightWires l r k mergeWires ihl ihr =>
    simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hlw_len⟩, hrw_len⟩, hincL_b⟩, hincR_b⟩, _⟩, hincS_b⟩, _⟩, hk1⟩, hk2⟩, hlc⟩, hrc⟩, hmw⟩, _⟩
    have hlv := ihl hlc
    have hrv := ihr hrc
    have hincL := strictlyIncreasingB_sound (l.width + r.width) leftWires hincL_b
    have hincR := strictlyIncreasingB_sound (l.width + r.width) rightWires hincR_b
    have hincS := strictlyIncreasingB_sound (l.width + r.width)
      (mergeSorted (leftWires.take l.outK) (rightWires.take r.outK)) hincS_b
    simp only [TopKCert.flatten, TopKCert.width, List.all_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply hremap_valid leftWires (l.width + r.width) l.flatten hincL
      simpa [hlw_len] using hlv
    · apply hremap_valid rightWires (l.width + r.width) r.flatten hincR
      simpa [hrw_len] using hrv
    · apply hremap_valid (mergeSorted (leftWires.take l.outK) (rightWires.take r.outK))
        (l.width + r.width) mergeWires hincS
      have hlen_s : (mergeSorted (leftWires.take l.outK) (rightWires.take r.outK)).length = l.outK + r.outK := by
        rw [mergeSorted_length, List.length_take, List.length_take, hlw_len, hrw_len]
        have : l.outK ≤ l.width := by omega
        have : r.outK ≤ r.width := by omega
        omega
      simpa [hlen_s] using hmw

/-- **Master Compositional 0-1 Soundness Theorem**: any verified `TopKCert`
    flattens to a comparator network satisfying `TopK01Correct c.width c.outK`. -/
theorem TopKCert.check_sound (c : TopKCert) (hc : c.check = true) :
    TopK01Correct c.width c.outK c.flatten := by
  induction c with
  | leaf w k wires =>
    simp only [TopKCert.check, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hkw, _⟩, _⟩, hexh⟩
    simp only [TopKCert.width, TopKCert.outK, TopKCert.flatten, Nat.min_eq_left hkw]
    exact checkTopK01Exhaustive_sound w k wires hexh
  | extractMax w k =>
    simp only [TopKCert.check, decide_eq_true_eq] at hc
    simp only [TopKCert.width, TopKCert.outK, TopKCert.flatten, Nat.min_eq_left hc]
    exact extractMaxNet_sound w k hc
  | splitMerge l r k mergeWires ihl ihr =>
    simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨hk, hk1⟩, hk2⟩, hlc⟩, hrc⟩, hmw⟩, hmcheck⟩
    have hl_sound := ihl hlc
    have hr_sound := ihr hrc
    have hl_valid := TopKCert.flatten_valid l hlc
    have hr_valid := TopKCert.flatten_valid r hrc
    have hm_sound := checkMergeTopK01_sound l.outK r.outK (min k (l.width + r.width)) mergeWires hmcheck
    intro bs hlen
    simp only [TopKCert.width] at hlen
    change (applyNetBool
      (remapNet (List.range l.width) l.flatten ++
       remapNet (List.range' l.width r.width) r.flatten ++
       remapNet (List.range l.outK ++ List.range' l.width r.outK) mergeWires) bs).take (min k (l.width + r.width)) =
      expectedTopKBool (min k (l.width + r.width)) (countTrue bs)
    let n1 := l.width
    let n2 := r.width
    let k1 := l.outK
    let k2 := r.outK
    let leftW := List.range n1
    let rightW := List.range' n1 n2
    let survW := List.range k1 ++ List.range' n1 k2
    have hincL : strictlyIncreasing (n1 + n2) leftW := by
      change strictlyIncreasing (n1 + n2) (List.range n1)
      rw [List.range_eq_range']
      exact strictlyIncreasing_range' 0 n1 (n1 + n2) (by omega)
    have hincR : strictlyIncreasing (n1 + n2) rightW :=
      strictlyIncreasing_range' n1 n2 (n1 + n2) (by omega)
    have hincS : strictlyIncreasing (n1 + n2) survW :=
      strictlyIncreasing_surv k1 n1 k2 n2 (by omega) (by omega)
    have hsplit_apply :
        applyNetBool (remapNet leftW l.flatten ++ remapNet rightW r.flatten ++ remapNet survW mergeWires) bs =
        applyNetBool (remapNet survW mergeWires)
          (applyNetBool (remapNet rightW r.flatten)
            (applyNetBool (remapNet leftW l.flatten) bs)) := by
      unfold applyNetBool
      rw [applyNet_append, applyNet_append]
    rw [hsplit_apply]
    let s1 := applyNetBool (remapNet leftW l.flatten) bs
    let s2 := applyNetBool (remapNet rightW r.flatten) s1
    let s3 := applyNetBool (remapNet survW mergeWires) s2
    change s3.take (min k (n1 + n2)) = expectedTopKBool (min k (n1 + n2)) (countTrue bs)
    have hs1_len : s1.length = n1 + n2 :=
      (applyNet_length boolGeDesc _ bs).trans hlen
    have hs2_len : s2.length = n1 + n2 :=
      (applyNet_length boolGeDesc _ s1).trans hs1_len
    have hs3_len : s3.length = n1 + n2 :=
      (applyNet_length boolGeDesc _ s2).trans hs2_len
    -- Step 1: Left half `0..n1-1` is sorted top-`k1` of `bs.take n1`
    have hs1_L : gather leftW s1 = applyNetBool l.flatten (bs.take n1) := by
      have h1 := gather_applyNet_remap leftW (n1 + n2) hincL l.flatten
        (by simpa [leftW, List.length_range] using hl_valid) bs hlen
      rw [show gather leftW bs = bs.take n1 from gather_range_eq_take n1 bs (by omega)] at h1
      exact h1
    have hs1_L_take : s1.take k1 = expectedTopKBool k1 (countTrue (bs.take n1)) := by
      have htk := hl_sound (bs.take n1) (by simp [hlen])
      have htake_eq : s1.take k1 = (gather leftW s1).take k1 := by
        rw [show gather leftW s1 = s1.take n1 from gather_range_eq_take n1 s1 (by omega),
            List.take_take, Nat.min_eq_left (by omega)]
      rw [htake_eq, hs1_L, htk]
    -- Step 1b: Right half `n1..n1+n2-1` is untouched by left network
    have hs1_R : gather rightW s1 = bs.drop n1 := by
      apply List.ext_getElem
      · simp [gather, rightW, hlen]; omega
      · intro i hi1 hi2
        have hin2 : i < n2 := by simpa [gather, rightW] using hi1
        have hgetL : (gather rightW s1)[i]'hi1 = s1.getD (n1 + i) default := by
          simp [gather, rightW, Nat.one_mul]
        have hgetR : (bs.drop n1)[i]'hi2 = bs.getD (n1 + i) default := by
          rw [List.getElem_drop, getElem_eq_getD bs (n1 + i) (by omega)]
        rw [hgetL, hgetR]
        apply untouched_applyNet_remap leftW (n1 + n2) hincL l.flatten
          (by simpa [leftW, List.length_range] using hl_valid) bs (n1 + i)
        intro u hu
        simp only [leftW, List.length_range] at hu
        have hlu : leftW.getD u default = u := by
          rw [← getElem_eq_getD leftW u (by simp [leftW, hu])]
          simp [leftW]
        change leftW.getD u default ≠ n1 + i
        omega
    -- Step 2: Right half is sorted top-`k2` of `bs.drop n1`, while left half is untouched
    have hs2_R : gather rightW s2 = applyNetBool r.flatten (bs.drop n1) := by
      have h2 := gather_applyNet_remap rightW (n1 + n2) hincR r.flatten
        (by simpa [rightW, List.length_range'] using hr_valid) s1 hs1_len
      rw [hs1_R] at h2
      exact h2
    have hs2_R_take : (s2.drop n1).take k2 = expectedTopKBool k2 (countTrue (bs.drop n1)) := by
      have htk := hr_sound (bs.drop n1) (by simp [hlen]; omega)
      have htake_eq : (s2.drop n1).take k2 = (gather rightW s2).take k2 := by
        rw [show gather rightW s2 = (s2.drop n1).take n2 from gather_range'_eq_slice n1 n2 s2 (by omega),
            List.take_take, Nat.min_eq_left (by omega)]
      rw [htake_eq, hs2_R, htk]
    have hs2_L_take : s2.take k1 = expectedTopKBool k1 (countTrue (bs.take n1)) := by
      rw [← hs1_L_take]
      apply List.ext_getElem
      · simp [hs2_len, hs1_len]
      · intro i hi1 hi2
        have hik1 : i < k1 := by simp only [List.length_take] at hi1; omega
        have hi_lt : i < n1 + n2 := by omega
        have h1 : (s2.take k1)[i]'hi1 = s2.getD i default := by
          rw [List.getElem_take, getElem_eq_getD s2 i (by omega)]
        have h2 : (s1.take k1)[i]'hi2 = s1.getD i default := by
          rw [List.getElem_take, getElem_eq_getD s1 i (by omega)]
        rw [h1, h2]
        apply untouched_applyNet_remap rightW (n1 + n2) hincR r.flatten
          (by simpa [rightW, List.length_range'] using hr_valid) s1 i
        intro u hu
        simp only [rightW, List.length_range'] at hu
        have hru : rightW.getD u default = n1 + u := by
          rw [← getElem_eq_getD rightW u (by simp [rightW, hu])]
          simp [rightW, Nat.one_mul]
        change rightW.getD u default ≠ i
        omega
    -- Step 3: Gather survivors `survW = [0..k1-1] ++ [n1..n1+k2-1]`
    let c1 := min (countTrue (bs.take n1)) k1
    let c2 := min (countTrue (bs.drop n1)) k2
    have hsurv_s2 : gather survW s2 =
        List.replicate c1 true ++ List.replicate (k1 - c1) false ++
        List.replicate c2 true ++ List.replicate (k2 - c2) false := by
      change (List.range k1 ++ List.range' n1 k2).map (fun idx => s2.getD idx default) = _
      rw [List.map_append]
      change gather (List.range k1) s2 ++ gather (List.range' n1 k2) s2 = _
      rw [gather_range_eq_take k1 s2 (by omega),
          gather_range'_eq_slice n1 k2 s2 (by omega),
          hs2_L_take, hs2_R_take]
      simp [expectedTopKBool, c1, c2, List.append_assoc]
    have hs3_surv : gather survW s3 = applyNetBool mergeWires (gather survW s2) :=
      gather_applyNet_remap survW (n1 + n2) hincS mergeWires
        (by simpa [survW, List.length_append, List.length_range, List.length_range'] using hmw)
        s2 hs2_len
    have hm_res := hm_sound c1 c2 (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    dsimp only at hm_res
    rw [← hsurv_s2, ← hs3_surv] at hm_res
    -- Step 4: Index geometry: `survW.take (min k (n1+n2)) = List.range (min k (n1+n2))`
    have hsurv_prefix : survW.take (min k (n1 + n2)) = List.range (min k (n1 + n2)) := by
      have hmink : min k (n1 + n2) = k := Nat.min_eq_left hk
      rw [hmink]
      change (List.range k1 ++ List.range' n1 k2).take k = List.range k
      by_cases hkn1 : k ≤ n1
      · have hk1_eq : k1 = k := by omega
        rw [hk1_eq, List.take_append_of_le_length (by simp)]
        simpa using List.take_length (l := List.range k)
      · have hk1_eq : k1 = n1 := by omega
        have hk2_eq : k2 = min k n2 := hk2
        have hk_le_sum : k ≤ n1 + k2 := by omega
        have hcat : List.range n1 ++ List.range' n1 k2 = List.range (n1 + k2) := by
          rw [List.range_eq_range', List.range_eq_range']
          have hadd := List.range'_append 0 n1 k2 1
          simpa [Nat.one_mul, Nat.zero_add, Nat.add_comm] using hadd
        rw [hk1_eq, hcat]
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          have hik : i < k := by simp at hi2; exact hi2
          simp [hik]
    have htake_surv : (gather survW s3).take (min k (n1 + n2)) = s3.take (min k (n1 + n2)) := by
      unfold gather
      rw [← List.map_take, hsurv_prefix]
      exact gather_range_eq_take (min k (n1 + n2)) s3 (by omega)
    rw [htake_surv] at hm_res
    -- Step 5: Arithmetic identity: `min (c1 + c2) (min k (n1+n2)) = min (countTrue bs) (min k (n1+n2))`
    have hcount_split := countTrue_take_plus_drop bs n1
    have hcount_eq : min (c1 + c2) (min k (n1 + n2)) = min (countTrue bs) (min k (n1 + n2)) := by
      have hmink : min k (n1 + n2) = k := Nat.min_eq_left hk
      rw [hmink]
      have htake_le : countTrue (bs.take n1) ≤ n1 := by
        unfold countTrue
        have := List.count_le_length (a := true) (l := bs.take n1)
        simp [hlen] at this
        omega
      have hdrop_le : countTrue (bs.drop n1) ≤ n2 := by
        unfold countTrue
        have := List.count_le_length (a := true) (l := bs.drop n1)
        simp [hlen] at this
        omega
      omega
    have hexp_eq : expectedTopKBool (min k (n1 + n2)) (c1 + c2) =
        expectedTopKBool (min k (n1 + n2)) (countTrue bs) := by
      unfold expectedTopKBool
      rw [hcount_eq]
    rw [hexp_eq] at hm_res
    exact hm_res
  | partitionMerge leftWires rightWires l r k mergeWires ihl ihr =>
    simp only [TopKCert.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hlw_len⟩, hrw_len⟩, hincL_b⟩, hincR_b⟩, hpart⟩, hincS_b⟩, hsurv_pref⟩, hk1⟩, hk2⟩, hlc⟩, hrc⟩, hmw⟩, hmcheck⟩
    have hl_sound := ihl hlc
    have hr_sound := ihr hrc
    have hl_valid := TopKCert.flatten_valid l hlc
    have hr_valid := TopKCert.flatten_valid r hrc
    let n1 := l.width
    let n2 := r.width
    let k1 := l.outK
    let k2 := r.outK
    let lwSurv := leftWires.take k1
    let rwSurv := rightWires.take k2
    let survW := mergeSorted lwSurv rwSurv
    have hm_sound := checkPartitionMergeTopK01_sound lwSurv rwSurv (min k (n1 + n2)) mergeWires hmcheck
    intro bs hlen
    simp only [TopKCert.width] at hlen
    have hincL := strictlyIncreasingB_sound (n1 + n2) leftWires hincL_b
    have hincR := strictlyIncreasingB_sound (n1 + n2) rightWires hincR_b
    have hincS := strictlyIncreasingB_sound (n1 + n2) survW hincS_b
    have hlw_surv_len : lwSurv.length = k1 := by
      simp [lwSurv, hlw_len]; omega
    have hrw_surv_len : rwSurv.length = k2 := by
      simp [rwSurv, hrw_len]; omega
    have hsurv_len : survW.length = k1 + k2 := by
      simp [survW, mergeSorted_length, hlw_surv_len, hrw_surv_len]
    change (applyNetBool
      (remapNet leftWires l.flatten ++
       remapNet rightWires r.flatten ++
       remapNet survW mergeWires) bs).take (min k (n1 + n2)) =
      expectedTopKBool (min k (n1 + n2)) (countTrue bs)
    have hsplit_apply :
        applyNetBool (remapNet leftWires l.flatten ++ remapNet rightWires r.flatten ++ remapNet survW mergeWires) bs =
        applyNetBool (remapNet survW mergeWires)
          (applyNetBool (remapNet rightWires r.flatten)
            (applyNetBool (remapNet leftWires l.flatten) bs)) := by
      unfold applyNetBool
      rw [applyNet_append, applyNet_append]
    rw [hsplit_apply]
    let s1 := applyNetBool (remapNet leftWires l.flatten) bs
    let s2 := applyNetBool (remapNet rightWires r.flatten) s1
    let s3 := applyNetBool (remapNet survW mergeWires) s2
    change s3.take (min k (n1 + n2)) = expectedTopKBool (min k (n1 + n2)) (countTrue bs)
    have hs1_len : s1.length = n1 + n2 :=
      (applyNet_length boolGeDesc _ bs).trans hlen
    have hs2_len : s2.length = n1 + n2 :=
      (applyNet_length boolGeDesc _ s1).trans hs1_len
    -- Step 1: Left subset `leftWires` is sorted top-`k1` of `gather leftWires bs`
    have hs1_L : gather leftWires s1 = applyNetBool l.flatten (gather leftWires bs) :=
      gather_applyNet_remap leftWires (n1 + n2) hincL l.flatten
        (by simpa [hlw_len] using hl_valid) bs hlen
    have hs1_L_take : gather lwSurv s1 = expectedTopKBool k1 (countTrue (gather leftWires bs)) := by
      rw [gather_take_eq_take_gather, hs1_L]
      exact hl_sound (gather leftWires bs) (by simp [gather, hlw_len])
    -- Step 1b: Right subset `rightWires` is untouched by left network
    have hs1_R : gather rightWires s1 = gather rightWires bs := by
      apply List.ext_getElem
      · simp [gather]
      · intro i hi1 hi2
        have hir : i < rightWires.length := by simpa [gather] using hi1
        simp only [gather, List.getElem_map]
        have hri : rightWires[i]'hir = rightWires.getD i 0 := getElem_eq_getD rightWires i hir
        rw [hri]
        exact untouched_applyNet_remap leftWires (n1 + n2) hincL l.flatten
          (by simpa [hlw_len] using hl_valid) bs (rightWires.getD i 0)
          (fun u hu => partition_disjoint leftWires rightWires (n1 + n2) hpart u i hu hir)
    -- Step 2: Right subset is sorted top-`k2`, while left subset is untouched
    have hs2_R : gather rightWires s2 = applyNetBool r.flatten (gather rightWires bs) := by
      have h2 := gather_applyNet_remap rightWires (n1 + n2) hincR r.flatten
        (by simpa [hrw_len] using hr_valid) s1 hs1_len
      rw [hs1_R] at h2
      exact h2
    have hs2_R_take : gather rwSurv s2 = expectedTopKBool k2 (countTrue (gather rightWires bs)) := by
      rw [gather_take_eq_take_gather, hs2_R]
      exact hr_sound (gather rightWires bs) (by simp [gather, hrw_len])
    have hs2_L_take : gather lwSurv s2 = expectedTopKBool k1 (countTrue (gather leftWires bs)) := by
      rw [← hs1_L_take]
      apply List.ext_getElem
      · simp [gather]
      · intro i hi1 hi2
        have hil : i < lwSurv.length := by simpa [gather] using hi1
        have hil_full : i < leftWires.length := by omega
        simp only [gather, List.getElem_map]
        have hli : lwSurv[i]'hil = leftWires.getD i 0 := by
          simp only [lwSurv, List.getElem_take]
          exact getElem_eq_getD leftWires i hil_full
        rw [hli]
        exact untouched_applyNet_remap rightWires (n1 + n2) hincR r.flatten
          (by simpa [hrw_len] using hr_valid) s1 (leftWires.getD i 0)
          (fun u hu => (partition_disjoint leftWires rightWires (n1 + n2) hpart i u hil_full hu).symm)
    -- Step 3: Gather interleaved survivors `survW = mergeSorted lwSurv rwSurv`
    let c1 := min (countTrue (gather leftWires bs)) k1
    let c2 := min (countTrue (gather rightWires bs)) k2
    have hsurv_s2 : gather survW s2 = buildPartitionInput lwSurv rwSurv c1 c2 := by
      apply gather_mergeSorted_eq_buildPartitionInput lwSurv rwSurv s2 c1 c2
      · rw [hs2_L_take, hlw_surv_len]; rfl
      · rw [hs2_R_take, hrw_surv_len]; rfl
      · rw [hlw_surv_len]; exact Nat.min_le_right _ _
      · rw [hrw_surv_len]; exact Nat.min_le_right _ _
    have hs3_surv : gather survW s3 = applyNetBool mergeWires (gather survW s2) :=
      gather_applyNet_remap survW (n1 + n2) hincS mergeWires
        (by simpa [hsurv_len] using hmw) s2 hs2_len
    have hm_res := hm_sound c1 c2
      (by rw [hlw_surv_len]; exact Nat.min_le_right _ _)
      (by rw [hrw_surv_len]; exact Nat.min_le_right _ _)
    rw [← hsurv_s2, ← hs3_surv] at hm_res
    -- Step 4: Prefix geometry from `hsurv_pref`
    have htake_surv : (gather survW s3).take (min k (n1 + n2)) = s3.take (min k (n1 + n2)) := by
      unfold gather
      rw [← List.map_take, hsurv_pref]
      exact gather_range_eq_take (min k (n1 + n2)) s3 (by
        have hs3_len : s3.length = n1 + n2 :=
          (applyNet_length boolGeDesc _ s2).trans hs2_len
        omega)
    rw [htake_surv] at hm_res
    -- Step 5: Exact countTrue partition identity
    have hcount_split : countTrue (gather leftWires bs) + countTrue (gather rightWires bs) = countTrue bs := by
      rw [← countTrue_gather_mergeSorted, hpart, ← hlen, gather_range_eq_take bs.length bs (Nat.le_refl _), List.take_length]
    have hcount_eq : min (c1 + c2) (min k (n1 + n2)) = min (countTrue bs) (min k (n1 + n2)) := by
      have hmink : min k (n1 + n2) = k := Nat.min_eq_left hk
      rw [hmink]
      have htake_le : countTrue (gather leftWires bs) ≤ n1 := by
        unfold countTrue
        have hle := List.count_le_length (a := true) (l := gather leftWires bs)
        have hlen_g : (gather leftWires bs).length = n1 := by
          unfold gather; rw [List.length_map, hlw_len]
        omega
      have hdrop_le : countTrue (gather rightWires bs) ≤ n2 := by
        unfold countTrue
        have hle := List.count_le_length (a := true) (l := gather rightWires bs)
        have hlen_g : (gather rightWires bs).length = n2 := by
          unfold gather; rw [List.length_map, hrw_len]
        omega
      omega
    have hexp_eq : expectedTopKBool (min k (n1 + n2)) (c1 + c2) =
        expectedTopKBool (min k (n1 + n2)) (countTrue bs) := by
      unfold expectedTopKBool
      rw [hcount_eq]
    rw [hexp_eq] at hm_res
    exact hm_res

-- ============================================================================
-- Master Checker Interface & Full 0-1 + Structural Soundness
-- ============================================================================

def checkTopKCert (n k maxComps : Nat) (net : List (Nat × Nat))
    (cert : TopKCert) (expectedCost : Nat) : Bool :=
  (cert.width == n) &&
  (cert.outK == min k n) &&
  (cert.flatten == net) &&
  (net.length == expectedCost) &&
  (net.length <= maxComps) &&
  cert.check

theorem checkTopKCert_sound (n k maxComps : Nat) (net : List (Nat × Nat))
    (cert : TopKCert) (expectedCost : Nat)
    (h : checkTopKCert n k maxComps net cert expectedCost = true) :
    validNetwork n maxComps net = true ∧
    net.length = expectedCost ∧
    TopK01Correct n (min k n) net ∧
    (∀ (xs : List TaggedItem) (f : TaggedItem → Bool),
      xs.length = n → IsMonotone f →
      ((applyNetDesc net xs).map f).take (min k n) =
      expectedTopKBool (min k n) (countTrue (xs.map f))) := by
  simp only [checkTopKCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hw, hk⟩, hflat⟩, hcost⟩, hmax⟩, hchk⟩
  have hvalid_wires := TopKCert.flatten_valid cert hchk
  have h01 := TopKCert.check_sound cert hchk
  rw [hw, hflat] at hvalid_wires
  rw [hw, hk, hflat] at h01
  refine ⟨?_, hcost, h01, ?_⟩
  · simp [validNetwork, hmax, hvalid_wires]
  · intro xs f hxlen hf
    rw [← applyNet_map_monotone f hf net xs]
    exact h01 (xs.map f) (by simp [hxlen])

-- ============================================================================
-- Universal Hamming-Weight <= k Top-K 0-1 Principle (Unrestricted Networks!)
-- ============================================================================

/-- Pointwise boolean domination: `a ≤ b` componentwise with equal length. -/
def ListLe (a b : List Bool) : Prop :=
  a.length = b.length ∧ ∀ i, i < a.length → a.getD i false = true → b.getD i false = true

private theorem applyWire_bool_getD (xs : List Bool) (w : Nat × Nat)
    (hlt : w.1 < w.2) (hj : w.2 < xs.length) (i : Nat) :
    (applyWire boolGeDesc xs w).getD i false =
      if i = w.1 then (xs.getD w.1 false || xs.getD w.2 false)
      else if i = w.2 then (xs.getD w.1 false && xs.getD w.2 false)
      else xs.getD i false := by
  have hi : w.1 < xs.length := Nat.lt_trans hlt hj
  unfold applyWire
  have hcond : (decide (w.1 < w.2) && decide (w.2 < xs.length)) = true := by
    simp [hlt, hj]
  simp only [hcond, ↓reduceIte]
  change (if boolGeDesc (xs.getD w.1 false) (xs.getD w.2 false) = true then xs
    else (xs.set w.1 (xs.getD w.2 false)).set w.2 (xs.getD w.1 false)).getD i false = _
  cases h1 : xs.getD w.1 false <;> cases h2 : xs.getD w.2 false
  · simp only [boolGeDesc, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.or_false, Bool.and_false]
    split
    · next heq => subst heq; exact h1
    · split
      · next heq => subst heq; exact h2
      · rfl
  · simp only [boolGeDesc, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      Bool.or_true, Bool.false_and]
    split
    · next heq =>
      subst heq
      change ((xs.set w.1 true).set w.2 false).getD w.1 default = true
      rw [getD_set_ne _ w.2 w.1 _ (by omega), getD_set_eq _ w.1 _ hi]
    · split
      · next heq =>
        subst heq
        change ((xs.set w.1 true).set w.2 false).getD w.2 default = false
        rw [getD_set_eq _ w.2 _ (by rw [List.length_set]; exact hj)]
      · next hne1 hne2 =>
        change ((xs.set w.1 true).set w.2 false).getD i default = xs.getD i default
        rw [getD_set_ne _ w.2 i _ (Ne.symm hne2), getD_set_ne _ w.1 i _ (Ne.symm hne1)]
  · simp only [boolGeDesc, Bool.true_or, ↓reduceIte, Bool.and_false]
    split
    · next heq => subst heq; exact h1
    · split
      · next heq => subst heq; exact h2
      · rfl
  · simp only [boolGeDesc, Bool.true_or, ↓reduceIte, Bool.and_true]
    split
    · next heq => subst heq; exact h1
    · split
      · next heq => subst heq; exact h2
      · rfl

/-- Every boolean comparator wire is pointwise monotone. -/
theorem applyWire_mono_bool (w : Nat × Nat) (a b : List Bool) (hle : ListLe a b) :
    ListLe (applyWire boolGeDesc a w) (applyWire boolGeDesc b w) := by
  rcases hle with ⟨hlen, hmono⟩
  constructor
  · rw [applyWire_length, applyWire_length, hlen]
  · intro i hi hval
    rw [applyWire_length] at hi
    by_cases hcond : w.1 < w.2 ∧ w.2 < a.length
    · rcases hcond with ⟨hw12, hw2⟩
      have hw1 : w.1 < a.length := Nat.lt_trans hw12 hw2
      have hw2b : w.2 < b.length := hlen ▸ hw2
      rw [applyWire_bool_getD a w hw12 hw2 i] at hval
      rw [applyWire_bool_getD b w hw12 hw2b i]
      by_cases hi1 : i = w.1
      · simp only [hi1, ↓reduceIte, Bool.or_eq_true] at hval ⊢
        rcases hval with h | h
        · left; exact hmono w.1 hw1 h
        · right; exact hmono w.2 hw2 h
      · simp only [hi1, ↓reduceIte] at hval ⊢
        by_cases hi2 : i = w.2
        · simp only [hi2, ↓reduceIte, Bool.and_eq_true] at hval ⊢
          exact ⟨hmono w.1 hw1 hval.1, hmono w.2 hw2 hval.2⟩
        · simp only [hi2, ↓reduceIte] at hval ⊢
          exact hmono i hi hval
    · have hca : (decide (w.1 < w.2) && decide (w.2 < a.length)) = false := by
        by_cases h1 : w.1 < w.2
        · have h2 : ¬ (w.2 < a.length) := fun h => hcond ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      have hcb : (decide (w.1 < w.2) && decide (w.2 < b.length)) = false := by
        rw [← hlen]; exact hca
      unfold applyWire at hval ⊢
      simp only [hca, hcb, Bool.false_eq_true, ↓reduceIte] at hval ⊢
      exact hmono i hi hval

/-- Every comparator network is pointwise monotone on boolean vectors. -/
theorem applyNetBool_mono (net : List (Nat × Nat)) (a b : List Bool) (hle : ListLe a b) :
    ListLe (applyNetBool net a) (applyNetBool net b) := by
  unfold applyNetBool applyNet
  induction net generalizing a b with
  | nil => exact hle
  | cons w ws ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (applyWire_mono_bool w a b hle)

def keepFirstTrue : Nat → List Bool → List Bool
  | _, [] => []
  | 0, _ :: tl => false :: keepFirstTrue 0 tl
  | k + 1, false :: tl => false :: keepFirstTrue (k + 1) tl
  | k + 1, true :: tl => true :: keepFirstTrue k tl

private theorem keepFirstTrue_length (k : Nat) (bs : List Bool) :
    (keepFirstTrue k bs).length = bs.length := by
  induction bs generalizing k with
  | nil => cases k <;> rfl
  | cons b tl ih =>
    cases k with
    | zero => simp [keepFirstTrue, ih]
    | succ k' =>
      cases b <;> simp [keepFirstTrue, ih]

private theorem keepFirstTrue_le (k : Nat) (bs : List Bool) :
    ListLe (keepFirstTrue k bs) bs := by
  constructor
  · exact keepFirstTrue_length k bs
  · intro i hi hval
    induction bs generalizing k i with
    | nil => simp [keepFirstTrue] at hi
    | cons b tl ih =>
      cases k with
      | zero =>
        cases i with
        | zero => simp [keepFirstTrue] at hval
        | succ m =>
          simp only [keepFirstTrue, List.getD_cons_succ] at hval ⊢
          exact ih 0 m (by simp [keepFirstTrue] at hi; omega) hval
      | succ k' =>
        cases b with
        | false =>
          cases i with
          | zero => simp [keepFirstTrue] at hval
          | succ m =>
            simp only [keepFirstTrue, List.getD_cons_succ] at hval ⊢
            exact ih (k' + 1) m (by simp [keepFirstTrue] at hi; omega) hval
        | true =>
          cases i with
          | zero => rfl
          | succ m =>
            simp only [keepFirstTrue, List.getD_cons_succ] at hval ⊢
            exact ih k' m (by simp [keepFirstTrue] at hi; omega) hval

private theorem keepFirstTrue_countTrue (k : Nat) (bs : List Bool) :
    countTrue (keepFirstTrue k bs) = min k (countTrue bs) := by
  induction bs generalizing k with
  | nil => simp [keepFirstTrue, countTrue]
  | cons b tl ih =>
    cases k with
    | zero =>
      simp only [keepFirstTrue, countTrue, List.count_cons, show (false == true) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h0 := ih 0
      unfold countTrue at h0
      omega
    | succ k' =>
      cases b with
      | false =>
        simp only [keepFirstTrue, countTrue, List.count_cons, show (false == true) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih (k' + 1)
      | true =>
        simp only [keepFirstTrue, countTrue, List.count_cons, beq_self_eq_true, ↓reduceIte]
        have h := ih k'
        unfold countTrue at h
        omega

/-- Every boolean vector with `≥ k` ones dominates a sub-vector of exact Hamming weight `k`. -/
theorem exists_weight_k_le (k : Nat) (bs : List Bool) (hge : k ≤ countTrue bs) :
    ∃ bs' : List Bool, bs'.length = bs.length ∧ ListLe bs' bs ∧ countTrue bs' = k := by
  refine ⟨keepFirstTrue k bs, keepFirstTrue_length k bs, keepFirstTrue_le k bs, ?_⟩
  rw [keepFirstTrue_countTrue, Nat.min_eq_left hge]

/-- **Universal Hamming-Weight ≤ k Top-K 0-1 Principle**:
    Checking ONLY boolean vectors of Hamming weight `≤ k` suffices to prove
    `TopK01Correct n k net` across ALL `2^n` boolean vectors (for ANY unrestricted
    comparator network, with zero split-merge or certificate-structure restriction!). -/
theorem topK01Correct_of_hamming_le_k (n k : Nat) (net : List (Nat × Nat)) (hk : k ≤ n)
    (h : ∀ bs : List Bool, bs.length = n → countTrue bs ≤ k →
      (applyNetBool net bs).take k = expectedTopKBool k (countTrue bs)) :
    TopK01Correct n k net := by
  intro bs hlen
  by_cases hwt : countTrue bs ≤ k
  · exact h bs hlen hwt
  · have hge : k ≤ countTrue bs := by omega
    obtain ⟨bs', hlen', hle, hcnt'⟩ := exists_weight_k_le k bs hge
    have hbs'_ok := h bs' (hlen'.trans hlen) (by omega)
    have hnet_le := applyNetBool_mono net bs' bs hle
    have hnet_len : (applyNetBool net bs).length = n :=
      (applyNet_length boolGeDesc net bs).trans hlen
    have hnet'_len : (applyNetBool net bs').length = n :=
      (applyNet_length boolGeDesc net bs').trans (hlen'.trans hlen)
    have hexp_bs : expectedTopKBool k (countTrue bs) = List.replicate k true := by
      unfold expectedTopKBool
      have hmin : min (countTrue bs) k = k := by omega
      simp [hmin]
    have hexp_bs' : expectedTopKBool k (countTrue bs') = List.replicate k true := by
      unfold expectedTopKBool
      rw [hcnt']
      simp
    rw [hexp_bs]
    rw [hexp_bs'] at hbs'_ok
    apply List.ext_getElem
    · simp [hnet_len]; omega
    · intro i hi1 hi2
      have hik : i < k := by simpa using hi2
      have hin : i < n := by omega
      have hR : (List.replicate k true)[i]'hi2 = true := by simp
      rw [hR, List.getElem_take, getElem_eq_getD (applyNetBool net bs) i (by omega)]
      apply hnet_le.2 i (by omega)
      have hget' : (applyNetBool net bs').getD i false = true := by
        change (applyNetBool net bs').getD i default = true
        rw [← getElem_eq_getD (applyNetBool net bs') i (by omega)]
        have hi1' : i < ((applyNetBool net bs').take k).length := by simp [hnet'_len]; omega
        have hstep : ((applyNetBool net bs').take k)[i]'hi1' = true := by
          simp only [hbs'_ok, List.getElem_replicate]
        simpa [List.getElem_take] using hstep
      exact hget'

/-- Enumerate all boolean vectors of length `n` with Hamming weight `≤ w`. -/
def boolListsOfWeightLe : Nat → Nat → List (List Bool)
  | 0, _ => [[]]
  | m + 1, 0 => [List.replicate (m + 1) false]
  | m + 1, w + 1 =>
    (boolListsOfWeightLe m (w + 1)).map (fun l => false :: l) ++
    (boolListsOfWeightLe m w).map (fun l => true :: l)

private theorem mem_boolListsOfWeightLe (n w : Nat) (bs : List Bool)
    (hlen : bs.length = n) (hwt : countTrue bs ≤ w) :
    bs ∈ boolListsOfWeightLe n w := by
  induction n generalizing w bs with
  | zero =>
    cases bs with
    | nil => simp [boolListsOfWeightLe]
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases bs with
    | nil => simp at hlen
    | cons b tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases w with
      | zero =>
        simp only [countTrue, List.count_cons] at hwt
        cases b with
        | true => simp at hwt
        | false =>
          have htl_zero : countTrue tl = 0 := by
            unfold countTrue
            simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwt
            omega
          have htl_rep : tl = List.replicate m false := by
            apply List.ext_getElem
            · simp [hlen]
            · intro i hi1 hi2
              have htrue_not_mem : true ∉ tl := by
                intro hmem
                have hpos := List.count_pos_iff.mpr hmem
                unfold countTrue at htl_zero
                omega
              cases hti : tl[i]'hi1
              · simp
              · exfalso; exact htrue_not_mem (hti ▸ List.getElem_mem hi1)
          subst htl_rep
          simp [boolListsOfWeightLe, List.replicate_succ]
      | succ w' =>
        simp only [boolListsOfWeightLe, List.mem_append, List.mem_map]
        cases b with
        | false =>
          left
          refine ⟨tl, ih (w' + 1) tl hlen ?_, rfl⟩
          simp only [countTrue, List.count_cons, show (false == true) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwt
          exact hwt
        | true =>
          right
          refine ⟨tl, ih w' tl hlen ?_, rfl⟩
          simp only [countTrue, List.count_cons, beq_self_eq_true, ↓reduceIte] at hwt
          unfold countTrue
          omega

set_option maxRecDepth 8192 in
/-- Exact count for `O02-1` (`N = 16, k = 3`): `C(16,0)+C(16,1)+C(16,2)+C(16,3) = 697`. -/
theorem boolListsOfWeightLe_16_3_len :
    (boolListsOfWeightLe 16 3).length = 697 := by
  decide

/-- Executable universal checker for ANY unrestricted comparator network using
    the Hamming-weight `≤ k` Top-K 0-1 Principle (zero split-merge restriction!). -/
def checkTopKHammingLeK (n k maxComps : Nat) (net : List (Nat × Nat)) (expectedCost : Nat) : Bool :=
  validNetwork n maxComps net &&
  (net.length == expectedCost) &&
  (k <= n) &&
  (boolListsOfWeightLe n k).all (fun bs =>
    (applyNetBool net bs).take k == expectedTopKBool k (countTrue bs))

/-- **Master Unrestricted Top-K Soundness Theorem (`checkTopKHammingLeK_sound`)**:
    Acceptance proves valid wire bounds, exact compare-exchange cost, universal
    0-1 Top-K correctness across all `2^n` boolean vectors, and universal
    monotone threshold correctness over ALL `TaggedItem` inputs with exact
    duplicate-key original-index tie-breaking! -/
theorem checkTopKHammingLeK_sound (n k maxComps : Nat) (net : List (Nat × Nat)) (expectedCost : Nat)
    (h : checkTopKHammingLeK n k maxComps net expectedCost = true) :
    validNetwork n maxComps net = true ∧
    net.length = expectedCost ∧
    TopK01Correct n (min k n) net ∧
    (∀ (xs : List TaggedItem) (f : TaggedItem → Bool),
      xs.length = n → IsMonotone f →
      ((applyNetDesc net xs).map f).take (min k n) =
      expectedTopKBool (min k n) (countTrue (xs.map f))) := by
  simp only [checkTopKHammingLeK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hval, hcost⟩, hk⟩, hall⟩
  have h01 : TopK01Correct n k net := by
    apply topK01Correct_of_hamming_le_k n k net hk
    intro bs hlen hwt
    simp only [List.all_eq_true, beq_iff_eq] at hall
    exact hall bs (mem_boolListsOfWeightLe n k bs hlen hwt)
  have hmin : min k n = k := Nat.min_eq_left hk
  rw [hmin]
  refine ⟨hval, hcost, h01, ?_⟩
  intro xs f hxlen hf
  rw [← applyNet_map_monotone f hf net xs]
  exact h01 (xs.map f) (by simp [hxlen])

-- ============================================================================
-- Part C: Median (`O01`), Depth-Bounded Merge (`O03`), and Full Sorting
-- (`I04`, `K01`, plus `B07`/`T02` top-k/sort reuse)
-- ============================================================================

/-- Advance per-wire parallel circuit layer heights across one comparator `(i, j)`. -/
def wireLayerStep (layers : List Nat) (w : Nat × Nat) : List Nat :=
  let d := max (layers.getD w.1 0) (layers.getD w.2 0) + 1
  (layers.set w.1 d).set w.2 d

/-- Per-wire completion layer after applying `net` on `n` wires. -/
def netLayers (n : Nat) (net : List (Nat × Nat)) : List Nat :=
  net.foldl wireLayerStep (List.replicate n 0)

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Exact parallel critical-path depth of comparator network `net` on `n` wires. -/
def netDepth (n : Nat) (net : List (Nat × Nat)) : Nat :=
  listMax (netLayers n net)

-- O01: Exact 0-1 Principle Median / Order-Statistic Network

/-- Descending order-statistic specification at output index `mid` (for odd `n`,
    `mid = n / 2` is the exact median): output wire `mid` is `true` iff strictly
    more than `mid` inputs are `true`. -/
def Median01Correct (n mid : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ bs : List Bool, bs.length = n →
    (applyNetBool net bs).getD mid false = decide (mid < countTrue bs)

/-- Executable checker for `O01` median / order-statistic comparator networks. -/
def checkMedian01
    (n mid maxComps : Nat)
    (net : List (Nat × Nat))
    (expectedCost : Nat) : Bool :=
  validNetwork n maxComps net &&
  (net.length == expectedCost) &&
  decide (mid < n) &&
  (allBoolLists n).all (fun bs =>
    (applyNetBool net bs).getD mid false == decide (mid < countTrue bs))

/-- **Master Soundness Theorem (`checkMedian01_sound`, `O01`)**:
    Acceptance proves valid wires, exact compare-exchange cost `expectedCost`,
    universal 0-1 median correctness across all `2^n` boolean vectors, and
    universal monotone-threshold median correctness over ALL `TaggedItem` inputs
    with exact duplicate-key tie-breaking! -/
theorem checkMedian01_sound
    (n mid maxComps : Nat)
    (net : List (Nat × Nat))
    (expectedCost : Nat)
    (h : checkMedian01 n mid maxComps net expectedCost = true) :
    validNetwork n maxComps net = true ∧
    net.length = expectedCost ∧
    mid < n ∧
    Median01Correct n mid net ∧
    (∀ (xs : List TaggedItem) (f : TaggedItem → Bool),
      xs.length = n → IsMonotone f →
      ((applyNetDesc net xs).map f).getD mid false =
      decide (mid < countTrue (xs.map f))) := by
  simp only [checkMedian01, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨hval, hcost⟩, hmid⟩, hall⟩
  have hmed : Median01Correct n mid net := by
    intro bs hlen
    exact hall bs (mem_allBoolLists n bs hlen)
  refine ⟨hval, hcost, hmid, hmed, ?_⟩
  intro xs f hxlen hf
  rw [← applyNet_map_monotone f hf net xs]
  exact hmed (xs.map f) (by simp [hxlen])

-- O03: Depth-Bounded Merge of Two Sorted Runs

/-- Executable checker for `O03` merging two sorted runs of lengths `n1` and `n2`
    into a single fully sorted output of length `n1 + n2`, verifying both exact
    comparator count `expectedComps` and exact parallel depth `expectedDepth ≤ maxDepth`. -/
def checkMergeSortedRunsDepth
    (n1 n2 maxComps maxDepth : Nat)
    (net : List (Nat × Nat))
    (expectedComps expectedDepth : Nat) : Bool :=
  let n := n1 + n2
  validNetwork n maxComps net &&
  (net.length == expectedComps) &&
  decide (netDepth n net ≤ maxDepth) &&
  (netDepth n net == expectedDepth) &&
  checkMergeTopK01 n1 n2 n net

/-- **Master Soundness Theorem (`checkMergeSortedRunsDepth_sound`, `O03`)**:
    Acceptance proves valid wires, exact comparator count `expectedComps`,
    exact parallel circuit depth `expectedDepth ≤ maxDepth`, exact 0-1 sorted-run
    merge correctness across all `(n1 + 1) * (n2 + 1)` sorted boolean pairs, and
    universal monotone-threshold merge correctness over ALL pairs of sorted
    `TaggedItem` runs! -/
theorem checkMergeSortedRunsDepth_sound
    (n1 n2 maxComps maxDepth : Nat)
    (net : List (Nat × Nat))
    (expectedComps expectedDepth : Nat)
    (h : checkMergeSortedRunsDepth n1 n2 maxComps maxDepth net expectedComps expectedDepth = true) :
    validNetwork (n1 + n2) maxComps net = true ∧
    net.length = expectedComps ∧
    netDepth (n1 + n2) net ≤ maxDepth ∧
    netDepth (n1 + n2) net = expectedDepth ∧
    MergeTopK01Correct n1 n2 (n1 + n2) net ∧
    (∀ (xs1 xs2 : List TaggedItem) (f : TaggedItem → Bool) (c1 c2 : Nat),
      xs1.length = n1 → xs2.length = n2 → IsMonotone f →
      c1 ≤ n1 → c2 ≤ n2 →
      xs1.map f = List.replicate c1 true ++ List.replicate (n1 - c1) false →
      xs2.map f = List.replicate c2 true ++ List.replicate (n2 - c2) false →
      (applyNetDesc net (xs1 ++ xs2)).map f = expectedTopKBool (n1 + n2) (c1 + c2)) := by
  simp only [checkMergeSortedRunsDepth, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hval, hcomps⟩, hdmax⟩, hdepth⟩, hmerge⟩
  have hm := checkMergeTopK01_sound n1 n2 (n1 + n2) net hmerge
  refine ⟨hval, hcomps, hdmax, hdepth, hm, ?_⟩
  intro xs1 xs2 f c1 c2 hlen1 hlen2 hf hc1 hc2 hm1 hm2
  rw [← applyNet_map_monotone f hf net (xs1 ++ xs2)]
  rw [List.map_append, hm1, hm2]
  have hspec := hm c1 c2 hc1 hc2
  have hinp_len :
      (List.replicate c1 true ++ List.replicate (n1 - c1) false ++
       (List.replicate c2 true ++ List.replicate (n2 - c2) false)).length = n1 + n2 := by
    simp; omega
  have hout_len :
      (applyNetBool net
        (List.replicate c1 true ++ List.replicate (n1 - c1) false ++
         (List.replicate c2 true ++ List.replicate (n2 - c2) false))).length = n1 + n2 := by
    unfold applyNetBool
    rw [applyNet_length, hinp_len]
  have htake : (applyNetBool net
        (List.replicate c1 true ++ List.replicate (n1 - c1) false ++
         (List.replicate c2 true ++ List.replicate (n2 - c2) false))).take (n1 + n2) =
      applyNetBool net
        (List.replicate c1 true ++ List.replicate (n1 - c1) false ++
         (List.replicate c2 true ++ List.replicate (n2 - c2) false)) := by
    exact List.take_of_length_le (Nat.le_of_eq hout_len)
  have hassoc :
      List.replicate c1 true ++ List.replicate (n1 - c1) false ++
      (List.replicate c2 true ++ List.replicate (n2 - c2) false) =
      List.replicate c1 true ++ List.replicate (n1 - c1) false ++
      List.replicate c2 true ++ List.replicate (n2 - c2) false := by
    simp [List.append_assoc]
  rw [hassoc]
  rw [hassoc] at htake
  rw [← htake]
  exact hspec

-- I04, K01, B07, T02: Full 0-1 Sorting Network Checker (Direct + Compositional)
-- Note: `B07` and `T02` top-k selection races can directly reuse
-- `checkTopKHammingLeK_sound` / `checkTopKCert_sound`, while full sorting
-- (`I04`, `K01`, or full-order `B07`/`T02` variants) uses `checkSort01_sound`
-- (direct exhaustive 0-1 check) or `checkSort01Cert_sound` (compositional `TopKCert`).

def Sort01Correct (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ bs : List Bool, bs.length = n →
    applyNetBool net bs = expectedTopKBool n (countTrue bs)

/-- Executable exhaustive 0-1 checker for full sorting networks on `n` wires. -/
def checkSort01
    (n maxComps : Nat)
    (net : List (Nat × Nat))
    (expectedCost : Nat) : Bool :=
  validNetwork n maxComps net &&
  (net.length == expectedCost) &&
  checkTopK01Exhaustive n n net

/-- **Master Soundness Theorem (`checkSort01_sound`, `I04`/`K01`/`B07`/`T02`)**:
    Acceptance proves valid wires, exact compare-exchange cost `expectedCost`,
    universal 0-1 full sorting correctness across all `2^n` boolean vectors, and
    universal stable sorting correctness over ALL `TaggedItem` inputs via Knuth's
    0-1 Principle! -/
theorem checkSort01_sound
    (n maxComps : Nat)
    (net : List (Nat × Nat))
    (expectedCost : Nat)
    (h : checkSort01 n maxComps net expectedCost = true) :
    validNetwork n maxComps net = true ∧
    net.length = expectedCost ∧
    Sort01Correct n net ∧
    (∀ (xs : List TaggedItem) (f : TaggedItem → Bool),
      xs.length = n → IsMonotone f →
      (applyNetDesc net xs).map f = expectedTopKBool n (countTrue (xs.map f))) := by
  simp only [checkSort01, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hval, hcost⟩, hexh⟩
  have htk := checkTopK01Exhaustive_sound n n net hexh
  have hsort : Sort01Correct n net := by
    intro bs hlen
    have h1 := htk bs hlen
    have hout : (applyNetBool net bs).length = n := by
      unfold applyNetBool
      rw [applyNet_length, hlen]
    rw [List.take_of_length_le (Nat.le_of_eq hout)] at h1
    exact h1
  refine ⟨hval, hcost, hsort, ?_⟩
  intro xs f hxlen hf
  rw [← applyNet_map_monotone f hf net xs]
  exact hsort (xs.map f) (by simp [hxlen])

/-- Compositional full-sort certificate checker for larger `n` via `TopKCert` (`k = n`). -/
def checkSort01Cert (n maxComps : Nat) (net : List (Nat × Nat))
    (cert : TopKCert) (expectedCost : Nat) : Bool :=
  checkTopKCert n n maxComps net cert expectedCost

/-- Soundness of compositional full-sort certificate (`checkSort01Cert_sound`). -/
theorem checkSort01Cert_sound
    (n maxComps : Nat) (net : List (Nat × Nat)) (cert : TopKCert) (expectedCost : Nat)
    (h : checkSort01Cert n maxComps net cert expectedCost = true) :
    validNetwork n maxComps net = true ∧
    net.length = expectedCost ∧
    Sort01Correct n net ∧
    (∀ (xs : List TaggedItem) (f : TaggedItem → Bool),
      xs.length = n → IsMonotone f →
      (applyNetDesc net xs).map f = expectedTopKBool n (countTrue (xs.map f))) := by
  have ⟨hval, hcost, htk, _⟩ := checkTopKCert_sound n n maxComps net cert expectedCost h
  simp only [Nat.min_self] at htk
  have hsort : Sort01Correct n net := by
    intro bs hlen
    have h1 := htk bs hlen
    have hout : (applyNetBool net bs).length = n := by
      unfold applyNetBool
      rw [applyNet_length, hlen]
    rw [List.take_of_length_le (Nat.le_of_eq hout)] at h1
    exact h1
  refine ⟨hval, hcost, hsort, ?_⟩
  intro xs f hxlen hf
  rw [← applyNet_map_monotone f hf net xs]
  exact hsort (xs.map f) (by simp [hxlen])

-- ============================================================================
-- Part D: Stable Sorting Networks via Compressed Binary Decision Trie (`CL13`)
-- Proves universal ascending `(key, origIdx)` stability and exact multiset
-- preservation across ALL `2^n` Boolean inputs in sub-second kernel `decide`
-- (e.g. `N = 8, 10, 12` in < 1s, ZERO `native_decide`, standard axioms only).
-- ============================================================================

/-- Ascending stable total order on `TaggedItem`: smaller `key` comes first;
    equal keys preserve strictly smaller `origIdx` (stable tie-breaking). -/
def itemLeAsc (a b : TaggedItem) : Bool :=
  (a.key < b.key) || (a.key == b.key && a.origIdx <= b.origIdx)

/-- Apply an ascending stable comparator network to `TaggedItem`s. -/
def applyNetAsc (net : List (Nat × Nat)) (xs : List TaggedItem) : List TaggedItem :=
  applyNet itemLeAsc net xs

/-- A threshold `f : TaggedItem → Bool` is antitone-monotone from `itemLeAsc` to
    `boolGeDesc` iff `itemLeAsc a b = true → boolGeDesc (f a) (f b) = true`
    (e.g., `f x := itemLeAsc x pivot`). -/
def IsAscThreshold (f : TaggedItem → Bool) : Prop :=
  ∀ a b : TaggedItem, itemLeAsc a b = true → boolGeDesc (f a) (f b) = true

theorem itemLeAsc_refl (a : TaggedItem) : itemLeAsc a a = true := by
  simp [itemLeAsc]

theorem itemLeAsc_total (a b : TaggedItem) :
    itemLeAsc a b = true ∨ itemLeAsc b a = true := by
  unfold itemLeAsc
  by_cases h1 : a.key < b.key
  · left; simp [h1]
  · by_cases h2 : b.key < a.key
    · right; simp [h2]
    · have heq : a.key = b.key := by omega
      by_cases h3 : a.origIdx ≤ b.origIdx
      · left; simp [heq, h3]
      · right
        have h4 : b.origIdx ≤ a.origIdx := by omega
        simp [heq, h4]

theorem itemLeAsc_trans {a b c : TaggedItem}
    (hab : itemLeAsc a b = true) (hbc : itemLeAsc b c = true) :
    itemLeAsc a c = true := by
  simp only [itemLeAsc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨he1, hle1⟩ <;> rcases hbc with h2 | ⟨he2, hle2⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, by omega⟩

/-- Single wire commutes with every ascending threshold `f : TaggedItem → Bool`. -/
theorem applyWire_map_asc_threshold (f : TaggedItem → Bool) (hf : IsAscThreshold f)
    (xs : List TaggedItem) (w : Nat × Nat) :
    applyWire boolGeDesc (xs.map f) w = (applyWire itemLeAsc xs w).map f := by
  unfold applyWire
  simp only [List.length_map]
  split
  · rename_i hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
    rcases hlt with ⟨hij, hj⟩
    have hi : w.1 < xs.length := Nat.lt_trans hij hj
    rw [getD_map f xs w.1 default default hi, getD_map f xs w.2 default default hj]
    cases hle : itemLeAsc (xs.getD w.1 default) (xs.getD w.2 default)
    · have hle_rev : itemLeAsc (xs.getD w.2 default) (xs.getD w.1 default) = true := by
        rcases itemLeAsc_total (xs.getD w.1 default) (xs.getD w.2 default) with h | h
        · rw [h] at hle; cases hle
        · exact h
      have hmono := hf _ _ hle_rev
      cases hfi : f (xs.getD w.1 default) <;> cases hfj : f (xs.getD w.2 default)
      · simp only [boolGeDesc, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.false_eq_true]
        rw [← set_map, ← set_map, hfj, hfi]
        have h1 : (xs.map f).getD w.1 default = false := by
          rw [getD_map f xs w.1 default default hi, hfi]
        have h2 : (xs.map f).getD w.2 default = false := by
          rw [getD_map f xs w.2 default default hj, hfj]
        rw [list_set_eq_self (xs.map f) w.1 false (by simp [hi]) h1]
        exact (list_set_eq_self (xs.map f) w.2 false (by simp [hj]) h2).symm
      · simp only [boolGeDesc, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [← set_map, ← set_map, hfj, hfi]
      · rw [hfi, hfj] at hmono
        simp [boolGeDesc] at hmono
      · simp only [boolGeDesc, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
        rw [← set_map, ← set_map, hfj, hfi]
        have h1 : (xs.map f).getD w.1 default = true := by
          rw [getD_map f xs w.1 default default hi, hfi]
        have h2 : (xs.map f).getD w.2 default = true := by
          rw [getD_map f xs w.2 default default hj, hfj]
        rw [list_set_eq_self (xs.map f) w.1 true (by simp [hi]) h1]
        exact (list_set_eq_self (xs.map f) w.2 true (by simp [hj]) h2).symm
    · have hmono := hf _ _ hle
      simp only [hmono, ↓reduceIte]
  · rfl

/-- **Knuth 0-1 Principle for Ascending Stable Order (`itemLeAsc`)**. -/
theorem applyNetAsc_map_threshold (f : TaggedItem → Bool) (hf : IsAscThreshold f)
    (net : List (Nat × Nat)) (xs : List TaggedItem) :
    applyNetBool net (xs.map f) = (applyNetAsc net xs).map f := by
  unfold applyNetBool applyNetAsc applyNet
  induction net generalizing xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [applyWire_map_asc_threshold f hf xs w]
    exact ih (applyWire itemLeAsc xs w)

private theorem count_set_eq_tagged
    (l : List TaggedItem) (idx : Nat) (v x : TaggedItem) (hidx : idx < l.length) :
    (l.set idx v).count x + (if l.getD idx default == x then 1 else 0) =
    l.count x + (if v == x then 1 else 0) := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons y ys ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.getD_cons_zero, List.count_cons]
      omega
    | succ m =>
      simp only [List.set_cons_succ, List.getD_cons_succ, List.count_cons]
      have hrec := ih m (by simp at hidx; omega)
      omega

/-- Every compare-exchange wire preserves exact `TaggedItem` multiplicities (permutation). -/
theorem applyWire_count (ge : TaggedItem → TaggedItem → Bool)
    (xs : List TaggedItem) (w : Nat × Nat) (x : TaggedItem) :
    (applyWire ge xs w).count x = xs.count x := by
  unfold applyWire
  split
  · rename_i hlt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
    rcases hlt with ⟨hij, hj⟩
    have hi : w.1 < xs.length := Nat.lt_trans hij hj
    split
    · rfl
    · have h1 := count_set_eq_tagged xs w.1 (xs.getD w.2 default) x hi
      have h2 := count_set_eq_tagged (xs.set w.1 (xs.getD w.2 default)) w.2 (xs.getD w.1 default) x
        (by simp [hj])
      have hget2 : (xs.set w.1 (xs.getD w.2 default)).getD w.2 default = xs.getD w.2 default :=
        getD_set_ne xs w.1 w.2 _ (by omega)
      rw [hget2] at h2
      omega
  · rfl

/-- Every comparator network preserves exact `TaggedItem` multiplicities (permutation). -/
theorem applyNet_count (ge : TaggedItem → TaggedItem → Bool)
    (net : List (Nat × Nat)) (xs : List TaggedItem) (x : TaggedItem) :
    (applyNet ge net xs).count x = xs.count x := by
  unfold applyNet
  induction net generalizing xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [ih, applyWire_count]

-- Compressed Binary Decision Trie (`BT`) for fast kernel 0-1 exhaustive verification

/-- Binary decision trie representing sets of `List Bool` vectors. -/
inductive BT where
  | empty
  | leaf
  | node (f t : BT)
  deriving Repr, BEq

def btNode : BT → BT → BT
  | .empty, .empty => .empty
  | f, t => .node f t

def btUnion : BT → BT → BT
  | .empty, b => b
  | a, .empty => a
  | .leaf, .leaf => .leaf
  | .node f1 t1, .node f2 t2 => .node (btUnion f1 f2) (btUnion t1 t2)
  | a, _ => a

def btAll : Nat → BT
  | 0 => .leaf
  | k + 1 => let s := btAll k; .node s s

def btSplitAt : Nat → BT → BT × BT
  | _, .empty => (.empty, .empty)
  | _, .leaf => (.empty, .empty)
  | 0, .node f t => (f, t)
  | d + 1, .node f t =>
    let (ff, ft) := btSplitAt d f
    let (tf, tt) := btSplitAt d t
    (btNode ff tf, btNode ft tt)

def btSetFalseAt : Nat → BT → BT
  | _, .empty => .empty
  | 0, s => .node s .empty
  | d + 1, .node f t => .node (btSetFalseAt d f) (btSetFalseAt d t)
  | _, s => s

def btApplyWireAux (i d : Nat) : BT → BT
  | .empty => .empty
  | .leaf => .leaf
  | .node f t =>
    match i with
    | 0 =>
      let (f0, f1) := btSplitAt d f
      let keepF := btSetFalseAt d f0
      let movedT := btSetFalseAt d f1
      btNode keepF (btUnion t movedT)
    | im + 1 =>
      btNode (btApplyWireAux im d f) (btApplyWireAux im d t)

def btApplyNet (net : List (Nat × Nat)) (t : BT) : BT :=
  net.foldl (fun acc w => btApplyWireAux w.1 (w.2 - w.1 - 1) acc) t

def btAllFalse : BT → Bool
  | .empty => true
  | .leaf => true
  | .node f .empty => btAllFalse f
  | .node _ _ => false

def btAllSorted : BT → Bool
  | .empty => true
  | .leaf => true
  | .node f t => btAllFalse f && btAllSorted t

/-- Fast exact 0-1 sorting check using compressed `BT` state-set propagation. -/
def checkSortBT (n : Nat) (net : List (Nat × Nat)) : Bool :=
  btAllSorted (btApplyNet net (btAll n))

/-- Membership semantics of a `BT` binary decision trie. -/
def btMem : List Bool → BT → Prop
  | _, .empty => False
  | bs, .leaf => bs = []
  | [], .node _ _ => False
  | false :: rest, .node f _ => btMem rest f
  | true :: rest, .node _ t => btMem rest t

private theorem btMem_btNode (bs : List Bool) (f t : BT) :
    btMem bs (btNode f t) ↔ btMem bs (.node f t) := by
  cases f <;> cases t <;> cases bs with
  | nil => simp [btNode, btMem]
  | cons b rest => cases b <;> simp [btNode, btMem]

/-- Uniform-depth invariant for well-formed `BT` tries. -/
def btDepth : Nat → BT → Prop
  | _, .empty => True
  | 0, .leaf => True
  | _ + 1, .leaf => False
  | 0, .node _ _ => False
  | k + 1, .node f t => btDepth k f ∧ btDepth k t

private theorem btDepth_btNode (k : Nat) (f t : BT) (hf : btDepth k f) (ht : btDepth k t) :
    btDepth (k + 1) (btNode f t) := by
  cases f <;> cases t <;> simp [btNode, btDepth] at hf ht ⊢ <;> first | trivial | exact ⟨hf, ht⟩

private theorem btDepth_btUnion (k : Nat) (a b : BT) (ha : btDepth k a) (hb : btDepth k b) :
    btDepth k (btUnion a b) := by
  induction k generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp [btUnion, btDepth] at ha hb ⊢
  | succ m ih =>
    cases a with
    | empty => simpa [btUnion] using hb
    | leaf => simp [btDepth] at ha
    | node f1 t1 =>
      cases b with
      | empty => simpa [btUnion] using ha
      | leaf => simp [btDepth] at hb
      | node f2 t2 =>
        simp only [btDepth] at ha hb
        exact ⟨ih f1 f2 ha.1 hb.1, ih t1 t2 ha.2 hb.2⟩

private theorem btMem_btUnion_left (k : Nat) (a b : BT) (ha : btDepth k a) (hb : btDepth k b)
    (bs : List Bool) (hm : btMem bs a) : btMem bs (btUnion a b) := by
  induction k generalizing a b bs with
  | zero =>
    cases a <;> cases b <;> simp [btUnion, btDepth, btMem] at ha hb hm ⊢ <;> exact hm
  | succ m ih =>
    cases a <;> cases b <;> simp [btUnion, btDepth, btMem] at ha hb hm ⊢
    · cases bs with
      | nil => cases hm
      | cons c rest =>
        cases c <;> exact hm
    · cases bs with
      | nil => cases hm
      | cons c rest =>
        cases c
        · exact ih _ _ ha.1 hb.1 rest hm
        · exact ih _ _ ha.2 hb.2 rest hm

private theorem btMem_btUnion_right (k : Nat) (a b : BT) (ha : btDepth k a) (hb : btDepth k b)
    (bs : List Bool) (hm : btMem bs b) : btMem bs (btUnion a b) := by
  induction k generalizing a b bs with
  | zero =>
    cases a <;> cases b <;> simp [btUnion, btDepth, btMem] at ha hb hm ⊢ <;> exact hm
  | succ m ih =>
    cases a <;> cases b <;> simp [btUnion, btDepth, btMem] at ha hb hm ⊢
    · cases bs with
      | nil => cases hm
      | cons c rest =>
        cases c <;> exact hm
    · cases bs with
      | nil => cases hm
      | cons c rest =>
        cases c
        · exact ih _ _ ha.1 hb.1 rest hm
        · exact ih _ _ ha.2 hb.2 rest hm

private theorem btDepth_btAll (n : Nat) : btDepth n (btAll n) := by
  induction n with
  | zero => simp [btAll, btDepth]
  | succ m ih => simp [btAll, btDepth, ih]

private theorem btMem_btAll (n : Nat) (bs : List Bool) (hlen : bs.length = n) :
    btMem bs (btAll n) := by
  induction n generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases b <;> exact ih rest hlen

private theorem btDepth_btSplitAt (d k : Nat) (hd : d < k) (t : BT) (ht : btDepth k t) :
    btDepth (k - 1) (btSplitAt d t).1 ∧ btDepth (k - 1) (btSplitAt d t).2 := by
  induction d generalizing k t with
  | zero =>
    cases k with
    | zero => omega
    | succ m =>
      cases t with
      | empty => simp [btSplitAt, btDepth]
      | leaf => simp [btDepth] at ht
      | node f g =>
        simp only [btDepth] at ht
        simpa [btSplitAt] using ht
  | succ d' ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases t with
      | empty => simp [btSplitAt, btDepth]
      | leaf => simp [btDepth] at ht
      | node f g =>
        simp only [btDepth] at ht
        have hm : m = (m - 1) + 1 := by omega
        have ⟨hf0, hf1⟩ := ih m (by omega) f ht.1
        have ⟨hg0, hg1⟩ := ih m (by omega) g ht.2
        simp only [btSplitAt, Nat.add_sub_cancel]
        rw [hm]
        exact ⟨btDepth_btNode (m - 1) _ _ hf0 hg0, btDepth_btNode (m - 1) _ _ hf1 hg1⟩

private theorem btDepth_btSetFalseAt (d k : Nat) (hd : d ≤ k) (s : BT) (hs : btDepth k s) :
    btDepth (k + 1) (btSetFalseAt d s) := by
  induction d generalizing k s with
  | zero =>
    cases s with
    | empty => simp [btSetFalseAt, btDepth]
    | leaf => simp [btSetFalseAt, btDepth] at hs ⊢; exact hs
    | node f g => simp [btSetFalseAt, btDepth] at hs ⊢; exact hs
  | succ d' ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases s with
      | empty => simp [btSetFalseAt, btDepth]
      | leaf => simp [btDepth] at hs
      | node f g =>
        simp only [btDepth] at hs
        simp only [btSetFalseAt, btDepth]
        exact ⟨ih m (by omega) f hs.1, ih m (by omega) g hs.2⟩

private theorem btDepth_btApplyWireAux (i d n : Nat) (h : i + 1 + d < n)
    (t : BT) (ht : btDepth n t) :
    btDepth n (btApplyWireAux i d t) := by
  induction i generalizing n t with
  | zero =>
    cases n with
    | zero => omega
    | succ m =>
      cases t with
      | empty => simp [btApplyWireAux, btDepth]
      | leaf => simp [btDepth] at ht
      | node f g =>
        simp only [btDepth] at ht
        have ⟨hf0, hf1⟩ := btDepth_btSplitAt d m (by omega) f ht.1
        have hk0 : btDepth m (btSetFalseAt d (btSplitAt d f).1) := by
          have hm : (m - 1) + 1 = m := by omega
          rw [← hm]
          exact btDepth_btSetFalseAt d (m - 1) (by omega) _ hf0
        have hk1 : btDepth m (btSetFalseAt d (btSplitAt d f).2) := by
          have hm : (m - 1) + 1 = m := by omega
          rw [← hm]
          exact btDepth_btSetFalseAt d (m - 1) (by omega) _ hf1
        have hu : btDepth m (btUnion g (btSetFalseAt d (btSplitAt d f).2)) :=
          btDepth_btUnion m g _ ht.2 hk1
        simp only [btApplyWireAux]
        exact btDepth_btNode m _ _ hk0 hu
  | succ im ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases t with
      | empty => simp [btApplyWireAux, btDepth]
      | leaf => simp [btDepth] at ht
      | node f g =>
        simp only [btDepth] at ht
        simp only [btApplyWireAux]
        exact btDepth_btNode m _ _ (ih m (by omega) f ht.1) (ih m (by omega) g ht.2)

private theorem btMem_btSplitAt_of_false (d : Nat) (t : BT) (bs : List Bool)
    (hd : d < bs.length) (hbit : bs.getD d false = false) (hm : btMem bs t) :
    btMem (bs.take d ++ bs.drop (d + 1)) (btSplitAt d t).1 := by
  induction d generalizing t bs with
  | zero =>
    cases bs with
    | nil => simp at hd
    | cons b rest =>
      simp only [List.getD_cons_zero] at hbit
      subst hbit
      cases t with
      | empty => simp [btMem] at hm
      | leaf => simp [btMem] at hm
      | node f g => simpa [btSplitAt, btMem] using hm
  | succ d' ih =>
    cases bs with
    | nil => simp at hd
    | cons b rest =>
      simp only [List.length_cons] at hd
      simp only [List.getD_cons_succ] at hbit
      cases t with
      | empty => simp [btMem] at hm
      | leaf => simp [btMem] at hm
      | node f g =>
        simp only [btSplitAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        rw [btMem_btNode]
        cases b
        · exact ih f rest (by omega) hbit hm
        · exact ih g rest (by omega) hbit hm

private theorem btMem_btSplitAt_of_true (d : Nat) (t : BT) (bs : List Bool)
    (hd : d < bs.length) (hbit : bs.getD d false = true) (hm : btMem bs t) :
    btMem (bs.take d ++ bs.drop (d + 1)) (btSplitAt d t).2 := by
  induction d generalizing t bs with
  | zero =>
    cases bs with
    | nil => simp at hd
    | cons b rest =>
      simp only [List.getD_cons_zero] at hbit
      subst hbit
      cases t with
      | empty => simp [btMem] at hm
      | leaf => simp [btMem] at hm
      | node f g => simpa [btSplitAt, btMem] using hm
  | succ d' ih =>
    cases bs with
    | nil => simp at hd
    | cons b rest =>
      simp only [List.length_cons] at hd
      simp only [List.getD_cons_succ] at hbit
      cases t with
      | empty => simp [btMem] at hm
      | leaf => simp [btMem] at hm
      | node f g =>
        simp only [btSplitAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        rw [btMem_btNode]
        cases b
        · exact ih f rest (by omega) hbit hm
        · exact ih g rest (by omega) hbit hm

private theorem btMem_btSetFalseAt (d : Nat) (s : BT) (bs : List Bool)
    (hd : d < bs.length) (hm : btMem (bs.take d ++ bs.drop (d + 1)) s) :
    btMem (bs.set d false) (btSetFalseAt d s) := by
  induction d generalizing s bs with
  | zero =>
    cases bs with
    | nil => simp at hd
    | cons b rest =>
      simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append] at hm
      cases s with
      | empty => simp [btMem] at hm
      | leaf => simpa [btSetFalseAt, btMem] using hm
      | node f g => simpa [btSetFalseAt, btMem] using hm
  | succ d' ih =>
    cases bs with
    | nil => simp at hd
    | cons b rest =>
      simp only [List.length_cons] at hd
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append] at hm
      cases s with
      | empty => simp [btMem] at hm
      | leaf => simp [btMem] at hm
      | node f g =>
        simp only [List.set_cons_succ, btSetFalseAt]
        cases b
        · exact ih f rest (by omega) hm
        · exact ih g rest (by omega) hm

private theorem btMem_btApplyWireAux (i d n : Nat) (h : i + 1 + d < n)
    (t : BT) (ht : btDepth n t) (bs : List Bool) (hlen : bs.length = n) (hm : btMem bs t) :
    btMem (applyWire boolGeDesc bs (i, i + 1 + d)) (btApplyWireAux i d t) := by
  induction i generalizing n t bs with
  | zero =>
    cases n with
    | zero => omega
    | succ m =>
      cases bs with
      | nil => simp at hlen
      | cons b rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases t with
        | empty => simp [btMem] at hm
        | leaf => simp [btDepth] at ht
        | node f g =>
          simp only [btDepth] at ht
          have hdm : d < rest.length := by omega
          have hcond : (decide (0 < 0 + 1 + d) && decide (0 + 1 + d < (b :: rest).length)) = true := by
            simp [hlen]; omega
          simp only [btApplyWireAux]
          rw [btMem_btNode]
          have ⟨_, hf1⟩ := btDepth_btSplitAt d m (by omega) f ht.1
          have hk1 : btDepth m (btSetFalseAt d (btSplitAt d f).2) := by
            have hm' : (m - 1) + 1 = m := by omega
            rw [← hm']
            exact btDepth_btSetFalseAt d (m - 1) (by omega) _ hf1
          cases b with
          | true =>
            unfold applyWire
            simp only [hcond, ↓reduceIte, List.getD_cons_zero, boolGeDesc, Bool.true_or]
            exact btMem_btUnion_left m g _ ht.2 hk1 rest hm
          | false =>
            unfold applyWire
            simp only [hcond, ↓reduceIte, List.getD_cons_zero]
            have hgetd : (false :: rest).getD (0 + 1 + d) default = rest.getD d false := by
              have hidx : 0 + 1 + d = d + 1 := by omega
              rw [hidx]; rfl
            rw [hgetd]
            cases hdj : rest.getD d false with
            | false =>
              simp only [boolGeDesc, Bool.not_false, Bool.or_true, ↓reduceIte]
              have hset : rest.set d false = rest :=
                list_set_eq_self rest d false hdm hdj
              rw [← hset]
              exact btMem_btSetFalseAt d _ rest hdm (btMem_btSplitAt_of_false d f rest hdm hdj hm)
            | true =>
              simp only [boolGeDesc, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
              have hidx : 0 + 1 + d = d + 1 := by omega
              rw [hidx]
              simp only [List.set_cons_zero, List.set_cons_succ]
              exact btMem_btUnion_right m g _ ht.2 hk1 (rest.set d false)
                (btMem_btSetFalseAt d _ rest hdm (btMem_btSplitAt_of_true d f rest hdm hdj hm))
  | succ im ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases bs with
      | nil => simp at hlen
      | cons b rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases t with
        | empty => simp [btMem] at hm
        | leaf => simp [btDepth] at ht
        | node f g =>
          simp only [btDepth] at ht
          simp only [btApplyWireAux]
          rw [btMem_btNode]
          have hwire_cons :
              applyWire boolGeDesc (b :: rest) (im + 1, im + 1 + 1 + d) =
              b :: applyWire boolGeDesc rest (im, im + 1 + d) := by
            unfold applyWire
            have hidx : im + 1 + 1 + d = (im + 1 + d) + 1 := by omega
            have hc1 : (decide (im + 1 < (im + 1 + d) + 1) && decide ((im + 1 + d) + 1 < (b :: rest).length)) = true := by
              simp [hlen]; omega
            have hc2 : (decide (im < im + 1 + d) && decide (im + 1 + d < rest.length)) = true := by
              simp [hlen]; omega
            rw [hidx]
            simp only [hc1, hc2, ↓reduceIte, List.getD_cons_succ]
            cases boolGeDesc (rest.getD im default) (rest.getD (im + 1 + d) default) <;>
              simp only [↓reduceIte, Bool.false_eq_true, List.set_cons_succ]
          rw [hwire_cons]
          cases b
          · exact ih m (by omega) f ht.1 rest hlen hm
          · exact ih m (by omega) g ht.2 rest hlen hm

private theorem btMem_btApplyNet (n : Nat) (net : List (Nat × Nat))
    (hvalid : net.all (validWire n) = true)
    (t : BT) (ht : btDepth n t) (bs : List Bool) (hlen : bs.length = n) (hm : btMem bs t) :
    btMem (applyNetBool net bs) (btApplyNet net t) := by
  unfold btApplyNet applyNetBool applyNet
  induction net generalizing t bs with
  | nil => exact hm
  | cons w ws ih =>
    rcases w with ⟨a, b⟩
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hw, hws⟩
    simp only [validWire, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hb_eq : a + 1 + (b - a - 1) = b := by omega
    have hlt : a + 1 + (b - a - 1) < n := by omega
    simp only [List.foldl_cons]
    have ht' : btDepth n (btApplyWireAux a (b - a - 1) t) :=
      btDepth_btApplyWireAux a (b - a - 1) n hlt t ht
    have hm' : btMem (applyWire boolGeDesc bs (a, b)) (btApplyWireAux a (b - a - 1) t) := by
      have hstep := btMem_btApplyWireAux a (b - a - 1) n hlt t ht bs hlen hm
      rwa [hb_eq] at hstep
    have hlen' : (applyWire boolGeDesc bs (a, b)).length = n := by
      rw [applyWire_length, hlen]
    exact ih hws _ ht' _ hlen' hm'

private theorem btAllFalse_sound (t : BT) (hf : btAllFalse t = true) (bs : List Bool)
    (hm : btMem bs t) : bs = List.replicate bs.length false := by
  induction t generalizing bs with
  | empty => simp [btMem] at hm
  | leaf =>
    simp only [btMem] at hm
    subst hm; rfl
  | node f g ihf _ =>
    cases g with
    | empty =>
      simp only [btAllFalse] at hf
      cases bs with
      | nil => simp [btMem] at hm
      | cons b rest =>
        cases b with
        | true => simp [btMem] at hm
        | false =>
          simp only [List.length_cons, List.replicate_succ]
          exact congrArg (false :: ·) (ihf hf rest hm)
    | leaf => simp [btAllFalse] at hf
    | node _ _ => simp [btAllFalse] at hf

private theorem btAllSorted_sound (t : BT) (hs : btAllSorted t = true) (bs : List Bool)
    (hm : btMem bs t) : bs = expectedTopKBool bs.length (countTrue bs) := by
  induction t generalizing bs with
  | empty => simp [btMem] at hm
  | leaf =>
    simp only [btMem] at hm
    subst hm; rfl
  | node f g _ ihg =>
    simp only [btAllSorted, Bool.and_eq_true] at hs
    rcases hs with ⟨hf, hg⟩
    cases bs with
    | nil => simp [btMem] at hm
    | cons b rest =>
      cases b with
      | false =>
        have hrep := btAllFalse_sound f hf rest hm
        have hcnt_zero : countTrue rest = 0 := by
          rw [hrep]
          clear hrep hm hf hg ihg
          induction rest.length with
          | zero => rfl
          | succ k ih =>
            simp only [List.replicate_succ, countTrue, List.count_cons,
              show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ih
        unfold expectedTopKBool
        have hc : countTrue (false :: rest) = 0 := by
          simp only [countTrue, List.count_cons, show (false == true) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hcnt_zero
        rw [hc]
        simp only [Nat.zero_min, List.replicate_zero, Nat.sub_zero, List.nil_append,
          List.length_cons, List.replicate_succ]
        exact congrArg (false :: ·) hrep
      | true =>
        have hrec := ihg hg rest hm
        have hc_le : countTrue rest ≤ rest.length := List.count_le_length true rest
        unfold expectedTopKBool at hrec ⊢
        have hc : countTrue (true :: rest) = countTrue rest + 1 := by
          simp [countTrue, List.count_cons]
        rw [hc]
        have hmin1 : min (countTrue rest) rest.length = countTrue rest := Nat.min_eq_left hc_le
        have hmin2 : min (countTrue rest + 1) (true :: rest).length = countTrue rest + 1 := by
          simp only [List.length_cons]
          exact Nat.min_eq_left (by omega)
        rw [hmin1] at hrec
        rw [hmin2]
        simp only [List.length_cons, Nat.add_sub_add_right, List.replicate_succ, List.cons_append]
        exact congrArg (true :: ·) hrec

theorem checkSortBT_sound (n : Nat) (net : List (Nat × Nat))
    (hvalid : net.all (validWire n) = true)
    (hbt : checkSortBT n net = true) :
    Sort01Correct n net := by
  intro bs hlen
  have hmem := btMem_btApplyNet n net hvalid (btAll n) (btDepth_btAll n) bs hlen (btMem_btAll n bs hlen)
  have hsorted := btAllSorted_sound _ hbt (applyNetBool net bs) hmem
  have hout_len : (applyNetBool net bs).length = n := by
    unfold applyNetBool; rw [applyNet_length, hlen]
  have hout_cnt : countTrue (applyNetBool net bs) = countTrue bs :=
    applyNetBool_countTrue net bs
  rw [hout_len, hout_cnt] at hsorted
  exact hsorted

/-- Executable checker for `CL13` stable sorting networks:
    verifies wire bounds, exact compare-exchange cost `expectedCost`, and
    exhaustive 0-1 sortedness across all `2^n` Boolean inputs via compressed `BT`
    state-set propagation. -/
def checkStableSortNet
    (n maxComps : Nat)
    (net : List (Nat × Nat))
    (expectedCost : Nat) : Bool :=
  validNetwork n maxComps net &&
  (net.length == expectedCost) &&
  checkSortBT n net

/-- **Master Soundness Theorem (`checkStableSortNet_sound`, `CL13`)**:
    Acceptance proves:
    1. Valid wires and exact compare-exchange cost `net.length = expectedCost`.
    2. Universal 0-1 sorting correctness `Sort01Correct n net` across all `2^n`
       Boolean inputs.
    3. Exact length & multiset/permutation preservation for EVERY `xs : List TaggedItem`
       of length `n`.
    4. Full pairwise ascending `(key, origIdx)` stability:
       `∀ i < j < n, itemLeAsc (ys[i]) (ys[j]) = true`, and in particular
       whenever `ys[i].key = ys[j].key`, `ys[i].origIdx ≤ ys[j].origIdx`! -/
theorem checkStableSortNet_sound
    (n maxComps : Nat)
    (net : List (Nat × Nat))
    (expectedCost : Nat)
    (h : checkStableSortNet n maxComps net expectedCost = true) :
    validNetwork n maxComps net = true ∧
    net.length = expectedCost ∧
    Sort01Correct n net ∧
    (∀ xs : List TaggedItem, xs.length = n →
      let ys := applyNetAsc net xs
      ys.length = n ∧
      (∀ x : TaggedItem, ys.count x = xs.count x) ∧
      (∀ i j, i < j → j < n →
        itemLeAsc (ys.getD i default) (ys.getD j default) = true) ∧
      (∀ i j, i < j → j < n →
        (ys.getD i default).key = (ys.getD j default).key →
        (ys.getD i default).origIdx ≤ (ys.getD j default).origIdx)) := by
  simp only [checkStableSortNet, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hval, hcost⟩, hbt⟩
  have hwires : net.all (validWire n) = true := by
    simp only [validNetwork, Bool.and_eq_true] at hval
    exact hval.2
  have hsort : Sort01Correct n net := checkSortBT_sound n net hwires hbt
  refine ⟨hval, hcost, hsort, ?_⟩
  intro xs hxlen
  have hylen : (applyNetAsc net xs).length = n := by
    unfold applyNetAsc; rw [applyNet_length, hxlen]
  have hcnt : ∀ x : TaggedItem, (applyNetAsc net xs).count x = xs.count x := by
    intro x; exact applyNet_count itemLeAsc net xs x
  have hpair : ∀ i j, i < j → j < n →
      itemLeAsc ((applyNetAsc net xs).getD i default) ((applyNetAsc net xs).getD j default) = true := by
    intro i j hij hj
    let ys := applyNetAsc net xs
    let pivot := ys.getD j default
    let f : TaggedItem → Bool := fun x => itemLeAsc x pivot
    have hf : IsAscThreshold f := by
      intro a b hab
      unfold boolGeDesc f
      cases hbp : itemLeAsc b pivot
      · simp
      · simp [itemLeAsc_trans hab hbp]
    have hmap := applyNetAsc_map_threshold f hf net xs
    have h01 := hsort (xs.map f) (by simp [hxlen])
    rw [hmap] at h01
    let c := countTrue (xs.map f)
    have hc_le : c ≤ n := by
      have := List.count_le_length true (xs.map f)
      simpa [c, hxlen] using this
    have hexp : expectedTopKBool n c = List.replicate c true ++ List.replicate (n - c) false := by
      unfold expectedTopKBool
      rw [Nat.min_eq_left hc_le]
    rw [hexp] at h01
    have hyslen : ys.length = n := hylen
    have hj_true : (ys.map f).getD j false = true := by
      rw [getD_map f ys j default false (by omega)]
      exact itemLeAsc_refl pivot
    have hget_rep : ∀ (k : Nat), k < n →
        (List.replicate c true ++ List.replicate (n - c) false).getD k false = decide (k < c) := by
      intro k hk
      have hlen_r : (List.replicate c true ++ List.replicate (n - c) false).length = n := by
        simp; omega
      change (List.replicate c true ++ List.replicate (n - c) false).getD k default = decide (k < c)
      rw [← getElem_eq_getD _ k (by omega)]
      by_cases hkc : k < c
      · rw [List.getElem_append_left (by simp; omega)]
        simp [hkc]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [hkc]
    have hj_lt_c : j < c := by
      rw [h01, hget_rep j hj] at hj_true
      exact of_decide_eq_true hj_true
    have hi_true : (ys.map f).getD i false = true := by
      rw [h01, hget_rep i (by omega)]
      exact decide_eq_true (by omega)
    rw [getD_map f ys i default false (by omega)] at hi_true
    exact hi_true
  refine ⟨hylen, hcnt, hpair, ?_⟩
  intro i j hij hj hkeq
  have hp := hpair i j hij hj
  simp only [itemLeAsc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with hlt | ⟨_, hle⟩
  · omega
  · exact hle

end RaceToZero.Families.ComparatorNetwork
