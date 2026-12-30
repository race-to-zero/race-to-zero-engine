-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 18: Graph Elimination (`GraphElimination`)

Pure core Lean 4.14.0 verifier for optimal vertex elimination orders across
two foundational computational-graph problems:

1. **Exact Cross-Country Jacobian Accumulation (Automatic Differentiation):**
   - Frozen acyclic computational DAG (`JacobianDAGSpec`) with strictly
     topological edges (`src < dst < numNodes`), pairwise-disjoint node sets
     (`inputs`, `outputs`, `intermediates`) partitioning `{0, ..., numNodes-1}`,
     inputs having in-degree `0`, outputs having out-degree `0`, distinct
     `(src, dst)` pairs, and non-zero initial integer edge weights (representing
     exact local partial derivatives).
   - Candidate witness: `elimOrder : List Nat`, a permutation of
     `spec.intermediates`.
   - **Exact structural cost semantics:** when eliminating vertex `v`,
     `inEdges` is the list of currently active structural edges `(u, v, w_uv)`
     and `outEdges` is the list of currently active structural edges `(v, t, w_vt)`.
     All edges incident to `v` are removed, `w_uv * w_vt` is added to edge
     `(u, t)` (keeping `(u, t)` structurally active even if a numerical sum
     cancels to `0`, matching Griewank–Naumann structural Markowitz accounting
     so cancellation cannot cheat future degree counts), and exact scalar
     multiplication cost `inEdges.length * outEdges.length` is charged.
   - Soundness theorem `checkJacobianElim_sound` proves:
     - `validJacobianSpec spec = true`,
     - `elimOrder.Nodup` and `elimOrder.Perm spec.intermediates`,
     - `totalElimMulCost spec.edges elimOrder = expectedCost`,
     - no remaining edge touches any intermediate vertex, and
     - for every `i ∈ spec.inputs` and `o ∈ spec.outputs`, the final edge
       weight equals the exact original DAG path-sum Jacobian
       `jacobianMatrix spec i o` (the sum of edge-weight products over all
       strictly increasing directed paths through `spec.intermediates`).

2. **Sparse Symbolic Elimination / Fill-In Mode (Cholesky Elimination):**
   - Frozen undirected simple graph (`FillInGraphSpec`) with canonical edges
     `u < v < numVertices` and no duplicates.
   - Candidate witness: `elimOrder : List Nat`, a permutation of
     `0 .. numVertices - 1`.
   - When eliminating vertex `v` of current degree `d_v`, all edges incident to
     `v` are removed, every missing unordered pair `{a, b}` among `v`'s current
     neighbors is added as a fill-in edge (`+1` fill edge), and exact Cholesky
     column-elimination FLOP cost `d_v * (d_v + 1)` is charged.
   - Soundness theorem `checkFillInElim_sound` proves:
     - `validFillInSpec spec = true`,
     - `elimOrder.Nodup` and `elimOrder.Perm (List.range spec.numVertices)`,
     - exact filled graph `filled` contains every original edge, has no
       duplicates, satisfies `filled.length = spec.edges.length + expectedFillEdges`,
     - active remaining edges are empty after eliminating all vertices,
     - inductive chordal clique-completion invariant (`ValidFillTrace`) holds at
       every step, and
     - exact fill-edge count equals `expectedFillEdges` and exact Cholesky FLOP
       count `∑ d_v * (d_v + 1)` equals `expectedCholFlops`.

NO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`.
Standard axioms `{propext, Classical.choice, Quot.sound}` only.
-/

namespace RaceToZero.Families.GraphElimination

-- ============================================================================
-- Shared Permutation & Membership Helpers
-- ============================================================================

/-- Executable duplicate-free check on `List Nat`. -/
def nodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

/-- Executable permutation check: same length, duplicate-free, identical elements. -/
def isPermOf (target xs : List Nat) : Bool :=
  (xs.length == target.length) &&
  nodupBool xs &&
  xs.all (fun x => target.contains x) &&
  target.all (fun x => xs.contains x)

theorem contains_iff_mem_nat (xs : List Nat) (a : Nat) :
    xs.contains a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [List.contains]
  | cons x xs ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    cases h : (a == x)
    · have hne : a ≠ x := fun heq => by rw [heq, beq_self_eq_true] at h; cases h
      simp only [hne, false_or]
      exact ih
    · have heq : a = x := eq_of_beq h
      simp [heq]

theorem nodupBool_sound {xs : List Nat} (h : nodupBool xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have hc := (contains_iff_mem_nat xs x).mpr hmem
    rw [hc] at h
    cases h.1

theorem perm_of_nodup_mem_iff {α : Type} [DecidableEq α]
    {xs ys : List α} (hxs : xs.Nodup) (hys : ys.Nodup)
    (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons y ys =>
      have : y ∈ ([] : List α) := (hmem y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    rw [List.nodup_cons] at hxs
    have hx_ys : x ∈ ys := (hmem x).mp (List.mem_cons_self ..)
    have hperm_y : ys.Perm (x :: ys.erase x) := List.perm_cons_erase hx_ys
    have hys_erase_nd : (ys.erase x).Nodup := hys.erase x
    have hmem' : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := by
      intro a
      constructor
      · intro ha
        have hne : a ≠ x := fun heq => hxs.1 (heq ▸ ha)
        have ha_ys : a ∈ ys := (hmem a).mp (List.mem_cons_of_mem x ha)
        exact (List.mem_erase_of_ne hne).mpr ha_ys
      · intro ha
        have hne : a ≠ x := by
          intro heq
          subst heq
          have hnd_cons : (a :: ys.erase a).Nodup := hperm_y.nodup_iff.mp hys
          exact (List.nodup_cons.mp hnd_cons).1 ha
        have ha_ys : a ∈ ys := List.mem_of_mem_erase ha
        rcases List.mem_cons.mp ((hmem a).mpr ha_ys) with rfl | hrest
        · exact absurd rfl hne
        · exact hrest
    exact (List.Perm.cons x (ih hxs.2 hys_erase_nd hmem')).trans hperm_y.symm

theorem isPermOf_sound {target xs : List Nat}
    (htnd : nodupBool target = true)
    (h : isPermOf target xs = true) :
    xs.Nodup ∧ xs.length = target.length ∧ (∀ x, x ∈ xs ↔ x ∈ target) ∧ xs.Perm target := by
  simp only [isPermOf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hlen, hxnd⟩, hsub1⟩, hsub2⟩
  have hx_nodup : xs.Nodup := nodupBool_sound hxnd
  have ht_nodup : target.Nodup := nodupBool_sound htnd
  have hiff : ∀ x, x ∈ xs ↔ x ∈ target := fun x =>
    ⟨fun hx => (contains_iff_mem_nat target x).mp (hsub1 x hx),
     fun ht => (contains_iff_mem_nat xs x).mp (hsub2 x ht)⟩
  exact ⟨hx_nodup, hlen, hiff, perm_of_nodup_mem_iff hx_nodup ht_nodup hiff⟩

-- ============================================================================
-- Part 1: Exact Cross-Country Jacobian Accumulation (AD Mode)
-- ============================================================================

/-- Directed weighted edge representing exact integer local partial derivative. -/
structure WEdge where
  src : Nat
  dst : Nat
  weight : Int
  deriving Repr, BEq, DecidableEq

/-- Frozen computational DAG specification for cross-country Jacobian accumulation. -/
structure JacobianDAGSpec where
  numNodes : Nat
  inputs : List Nat
  outputs : List Nat
  intermediates : List Nat
  edges : List WEdge
  deriving Repr, BEq, DecidableEq

/-- True iff `(u, v)` appears in `edges`. -/
def hasEdgePair (edges : List WEdge) (u v : Nat) : Bool :=
  edges.any (fun e => (e.src == u) && (e.dst == v))

/-- Executable duplicate-`(src, dst)` check on directed weighted edges. -/
def noDupWPairs : List WEdge → Bool
  | [] => true
  | e :: rest => !(hasEdgePair rest e.src e.dst) && noDupWPairs rest

/-- Lookup unique edge weight `(u, v)` in `adj` (`0` if absent). -/
def edgeWeight (adj : List WEdge) (u v : Nat) : Int :=
  match adj.find? (fun e => (e.src == u) && (e.dst == v)) with
  | some e => e.weight
  | none => 0

/-- Structurally set weight of edge `(u, v)` to `w` (retains `(u, v, 0)` if created). -/
def setEdge (adj : List WEdge) (u v : Nat) (w : Int) : List WEdge :=
  { src := u, dst := v, weight := w } ::
    adj.filter (fun e => !((e.src == u) && (e.dst == v)))

/-- Structurally add `delta` to edge `(u, v)`. -/
def addEdge (adj : List WEdge) (u v : Nat) (delta : Int) : List WEdge :=
  setEdge adj u v (edgeWeight adj u v + delta)

/-- Build product updates `(ei.src, eo.dst, ei.weight * eo.weight)` for incoming and outgoing edges. -/
def buildUpdatesForIn (ei : WEdge) : List WEdge → List (Nat × Nat × Int)
  | [] => []
  | eo :: rest => (ei.src, eo.dst, ei.weight * eo.weight) :: buildUpdatesForIn ei rest

def buildUpdates : List WEdge → List WEdge → List (Nat × Nat × Int)
  | [], _ => []
  | ei :: rest, outs => buildUpdatesForIn ei outs ++ buildUpdates rest outs

/-- Apply a list of `(u, v, delta)` additive updates sequentially. -/
def applyUpdates (adj : List WEdge) : List (Nat × Nat × Int) → List WEdge
  | [] => adj
  | (u, v, d) :: rest => applyUpdates (addEdge adj u v d) rest

/-- Single cross-country vertex elimination step on `adj`.
    Returns `(newAdj, inDeg * outDeg)` using structural incident edges. -/
def eliminateVertex (adj : List WEdge) (v : Nat) : List WEdge × Nat :=
  let inEdges := adj.filter (fun e => e.dst == v)
  let outEdges := adj.filter (fun e => e.src == v)
  let base := adj.filter (fun e => (e.src != v) && (e.dst != v))
  let updates := buildUpdates inEdges outEdges
  (applyUpdates base updates, inEdges.length * outEdges.length)

/-- Run a sequence of vertex eliminations, returning `(finalAdj, totalMulCost)`. -/
def runJacobianElim (adj : List WEdge) : List Nat → List WEdge × Nat
  | [] => (adj, 0)
  | v :: rest =>
    let step := eliminateVertex adj v
    let tail := runJacobianElim step.1 rest
    (tail.1, step.2 + tail.2)

/-- Exact total scalar multiplication cost of eliminating `elimOrder`. -/
def totalElimMulCost (edges : List WEdge) (elimOrder : List Nat) : Nat :=
  (runJacobianElim edges elimOrder).2

/-- Well-formedness check for `JacobianDAGSpec`:
    - `inputs`, `outputs`, `intermediates` are duplicate-free, `< numNodes`,
      pairwise disjoint, and partition `{0, ..., numNodes - 1}`;
    - `edges` has no duplicate `(src, dst)` pairs;
    - every edge satisfies `src < dst < numNodes`, `weight ≠ 0`,
      `src ∉ outputs`, and `dst ∉ inputs`. -/
def validJacobianSpec (spec : JacobianDAGSpec) : Bool :=
  nodupBool spec.inputs &&
  nodupBool spec.outputs &&
  nodupBool spec.intermediates &&
  spec.inputs.all (fun i => decide (i < spec.numNodes)) &&
  spec.outputs.all (fun o => decide (o < spec.numNodes)) &&
  spec.intermediates.all (fun v => decide (v < spec.numNodes)) &&
  spec.inputs.all (fun i => !(spec.outputs.contains i) && !(spec.intermediates.contains i)) &&
  spec.outputs.all (fun o => !(spec.intermediates.contains o)) &&
  (List.range spec.numNodes).all (fun n =>
    spec.inputs.contains n || spec.outputs.contains n || spec.intermediates.contains n) &&
  noDupWPairs spec.edges &&
  spec.edges.all (fun e =>
    decide (e.src < e.dst) &&
    decide (e.dst < spec.numNodes) &&
    (e.weight != 0) &&
    !(spec.outputs.contains e.src) &&
    !(spec.inputs.contains e.dst))

/-- Canonical strictly ascending list of all intermediate vertices in `spec`. -/
def sortedIntermediates (spec : JacobianDAGSpec) : List Nat :=
  (List.range spec.numNodes).filter (fun i => spec.intermediates.contains i)

/-- Weight of a single directed path `u -> p₀ -> ... -> pₖ -> v`. -/
def pathWeight (w : Nat → Nat → Int) : Nat → List Nat → Nat → Int
  | u, [], v => w u v
  | u, m :: rest, v => w u m * pathWeight w m rest v

/-- All sublists of `xs` (preserving order). For strictly increasing `xs`,
    these are all strictly increasing internal vertex sequences drawn from `xs`. -/
def sublists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: rest =>
    let sub := sublists rest
    sub ++ sub.map (fun p => x :: p)

/-- Explicit sum of path weights over all strictly increasing internal vertex
    sequences drawn from `via`. -/
def allPathsWeightSum (w : Nat → Nat → Int) (via : List Nat) (u v : Nat) : Int :=
  (sublists via).foldl (fun acc p => acc + pathWeight w u p v) 0

/-- Exact original DAG path-sum Jacobian matrix entry `J[o, i] = ∂y_o / ∂x_i`. -/
def jacobianMatrix (spec : JacobianDAGSpec) (i o : Nat) : Int :=
  allPathsWeightSum (edgeWeight spec.edges) (sortedIntermediates spec) i o

/-- McNaughton–Yamada / Gauss-DAG path-sum recurrence through allowed intermediate list `via`. -/
def pathSumThrough (w : Nat → Nat → Int) : List Nat → Nat → Nat → Int
  | [], u, v => w u v
  | m :: rest, u, v =>
    pathSumThrough w rest u v + pathSumThrough w rest u m * pathSumThrough w rest m v

/-- Functional single-vertex elimination operator on a weight matrix. -/
def elimFn (w : Nat → Nat → Int) (m u v : Nat) : Int :=
  if (u == m) || (v == m) then 0 else w u v + w u m * w m v

/-- Executable verifier for exact cross-country Jacobian accumulation. -/
def checkJacobianElim
    (spec : JacobianDAGSpec)
    (elimOrder : List Nat)
    (expectedCost : Nat) : Bool :=
  validJacobianSpec spec &&
  isPermOf spec.intermediates elimOrder &&
  (totalElimMulCost spec.edges elimOrder == expectedCost)

-- ----------------------------------------------------------------------------
-- Proofs: `edgeWeight` and `eliminateVertex` refine `elimFn`
-- ----------------------------------------------------------------------------

private def lookupUpdate : List (Nat × Nat × Int) → Nat → Nat → Int
  | [], _, _ => 0
  | (u, v, d) :: rest, x, y =>
    if (x == u) && (y == v) then d else lookupUpdate rest x y

private def hasUpdatePair (ups : List (Nat × Nat × Int)) (x y : Nat) : Bool :=
  ups.any (fun p => (p.1 == x) && (p.2.1 == y))

private def noDupUpdatePairs : List (Nat × Nat × Int) → Bool
  | [] => true
  | (u, v, _) :: rest => !(hasUpdatePair rest u v) && noDupUpdatePairs rest

private theorem find_filter_not_eq {adj : List WEdge} {u v x y : Nat}
    (hne : x ≠ u ∨ y ≠ v) :
    (adj.filter (fun e => !((e.src == u) && (e.dst == v)))).find?
      (fun e => (e.src == x) && (e.dst == y)) =
    adj.find? (fun e => (e.src == x) && (e.dst == y)) := by
  induction adj with
  | nil => rfl
  | cons e rest ih =>
    rw [List.filter_cons]
    cases he : ((e.src == u) && (e.dst == v))
    · simp only [Bool.not_false, ↓reduceIte, List.find?_cons]
      cases ((e.src == x) && (e.dst == y))
      · exact ih
      · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsrc_dst : e.src = u ∧ e.dst = v := by
        cases hs : (e.src == u) <;> cases hd : (e.dst == v)
        · simp [hs, hd] at he
        · simp [hs, hd] at he
        · simp [hs, hd] at he
        · exact ⟨eq_of_beq hs, eq_of_beq hd⟩
      have hxy : ((e.src == x) && (e.dst == y)) = false := by
        cases hne with
        | inl h =>
          have : (e.src == x) = false := beq_false_of_ne (by rw [hsrc_dst.1]; exact Ne.symm h)
          simp [this]
        | inr h =>
          have : (e.dst == y) = false := beq_false_of_ne (by rw [hsrc_dst.2]; exact Ne.symm h)
          simp [this]
      rw [List.find?_cons, hxy, ih]

private theorem edgeWeight_setEdge_eq (adj : List WEdge) (u v : Nat) (w : Int) :
    edgeWeight (setEdge adj u v w) u v = w := by
  simp [edgeWeight, setEdge, List.find?_cons]

private theorem edgeWeight_setEdge_ne (adj : List WEdge) {u v x y : Nat} (w : Int)
    (hne : x ≠ u ∨ y ≠ v) :
    edgeWeight (setEdge adj u v w) x y = edgeWeight adj x y := by
  simp only [edgeWeight, setEdge, List.find?_cons]
  have hfalse : ((u == x) && (v == y)) = false := by
    cases hne with
    | inl h => simp [beq_false_of_ne (Ne.symm h)]
    | inr h => simp [beq_false_of_ne (Ne.symm h)]
  simp only [hfalse, find_filter_not_eq hne]

private theorem lookupUpdate_eq_zero_of_absent {ups : List (Nat × Nat × Int)} {x y : Nat}
    (h : hasUpdatePair ups x y = false) : lookupUpdate ups x y = 0 := by
  induction ups with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, v, d⟩
    simp only [hasUpdatePair, List.any_cons, Bool.or_eq_false_iff] at h
    have hne : ((x == u) && (y == v)) = false := by
      cases h1 : (x == u) <;> cases h2 : (y == v) <;> simp_all [beq_iff_eq]
    simp only [lookupUpdate, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

private theorem edgeWeight_applyUpdates
    (adj : List WEdge) (ups : List (Nat × Nat × Int))
    (hnd : noDupUpdatePairs ups = true) (x y : Nat) :
    edgeWeight (applyUpdates adj ups) x y = edgeWeight adj x y + lookupUpdate ups x y := by
  induction ups generalizing adj with
  | nil => simp [applyUpdates, lookupUpdate]
  | cons p rest ih =>
    rcases p with ⟨u, v, d⟩
    simp only [noDupUpdatePairs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [applyUpdates]
    rw [ih (addEdge adj u v d) hnd.2]
    simp only [lookupUpdate]
    by_cases hxy : x = u ∧ y = v
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [lookupUpdate_eq_zero_of_absent hnd.1]
      simp [addEdge, edgeWeight_setEdge_eq]
    · have hne : x ≠ u ∨ y ≠ v := by
        by_cases hx : x = u
        · right; intro hy; exact hxy ⟨hx, hy⟩
        · left; exact hx
      have hbf : ((x == u) && (y == v)) = false := by
        cases hne with
        | inl h => simp [beq_false_of_ne h]
        | inr h => simp [beq_false_of_ne h]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [addEdge, edgeWeight_setEdge_ne adj _ hne]

private theorem hasEdgePair_iff_exists (edges : List WEdge) (u v : Nat) :
    hasEdgePair edges u v = true ↔ ∃ e ∈ edges, e.src = u ∧ e.dst = v := by
  simp only [hasEdgePair, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

private theorem edgeWeight_eq_of_mem_nodup {edges : List WEdge} {e : WEdge}
    (hnd : noDupWPairs edges = true) (hmem : e ∈ edges) :
    edgeWeight edges e.src e.dst = e.weight := by
  induction edges with
  | nil => cases hmem
  | cons hd rest ih =>
    simp only [noDupWPairs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [edgeWeight, List.find?_cons]
    · have hne : ((hd.src == e.src) && (hd.dst == e.dst)) = false := by
        cases hchk : (hd.src == e.src) && (hd.dst == e.dst)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          have hex : hasEdgePair rest hd.src hd.dst = true :=
            (hasEdgePair_iff_exists rest hd.src hd.dst).mpr ⟨e, hrest, hchk.1.symm, hchk.2.symm⟩
          rw [hex] at hnd; cases hnd.1
      simp only [edgeWeight, List.find?_cons, hne]
      exact ih hnd.2 hrest

private theorem edgeWeight_eq_zero_of_absent {edges : List WEdge} {u v : Nat}
    (habs : hasEdgePair edges u v = false) :
    edgeWeight edges u v = 0 := by
  induction edges with
  | nil => rfl
  | cons hd rest ih =>
    simp only [hasEdgePair, List.any_cons, Bool.or_eq_false_iff] at habs
    simp only [edgeWeight, List.find?_cons, habs.1]
    exact ih habs.2

private theorem noDupWPairs_filter (edges : List WEdge) (p : WEdge → Bool)
    (hnd : noDupWPairs edges = true) :
    noDupWPairs (edges.filter p) = true := by
  induction edges with
  | nil => rfl
  | cons hd rest ih =>
    simp only [noDupWPairs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [List.filter_cons]
    split
    · simp only [noDupWPairs, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, ih hnd.2⟩
      cases hh : hasEdgePair (rest.filter p) hd.src hd.dst
      · rfl
      · exfalso
        obtain ⟨e, he, hs, ht⟩ := (hasEdgePair_iff_exists _ _ _).mp hh
        have hmem_rest : e ∈ rest := (List.mem_filter.mp he).1
        have hex : hasEdgePair rest hd.src hd.dst = true :=
          (hasEdgePair_iff_exists _ _ _).mpr ⟨e, hmem_rest, hs, ht⟩
        rw [hex] at hnd; cases hnd.1
    · exact ih hnd.2

private theorem noDupWPairs_setEdge (adj : List WEdge) (u v : Nat) (w : Int)
    (hnd : noDupWPairs adj = true) :
    noDupWPairs (setEdge adj u v w) = true := by
  simp only [setEdge, noDupWPairs, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, noDupWPairs_filter adj _ hnd⟩
  cases hh : hasEdgePair (adj.filter (fun e => !((e.src == u) && (e.dst == v)))) u v
  · rfl
  · exfalso
    obtain ⟨e, he, hs, ht⟩ := (hasEdgePair_iff_exists _ _ _).mp hh
    have hp := (List.mem_filter.mp he).2
    simp [hs, ht] at hp

private theorem noDupWPairs_applyUpdates (adj : List WEdge) (ups : List (Nat × Nat × Int))
    (hnd : noDupWPairs adj = true) :
    noDupWPairs (applyUpdates adj ups) = true := by
  induction ups generalizing adj with
  | nil => exact hnd
  | cons p rest ih =>
    rcases p with ⟨u, v, d⟩
    exact ih (addEdge adj u v d) (noDupWPairs_setEdge adj u v _ hnd)

private theorem hasUpdatePair_buildUpdatesForIn_iff (ei : WEdge) (outs : List WEdge) (x y : Nat) :
    hasUpdatePair (buildUpdatesForIn ei outs) x y = true ↔
    ei.src = x ∧ ∃ eo ∈ outs, eo.dst = y := by
  induction outs with
  | nil => simp [buildUpdatesForIn, hasUpdatePair]
  | cons eo rest ih =>
    simp only [buildUpdatesForIn, hasUpdatePair, List.any_cons, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h
      rcases h with ⟨h1, h2⟩ | hrest
      · exact ⟨h1, eo, List.mem_cons_self .., h2⟩
      · obtain ⟨hx, eo', hmem, hy⟩ := ih.mp hrest
        exact ⟨hx, eo', List.mem_cons_of_mem _ hmem, hy⟩
    · rintro ⟨hx, eo', hmem, hy⟩
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (ih.mpr ⟨hx, eo', hrest, hy⟩)

private theorem hasUpdatePair_append (a b : List (Nat × Nat × Int)) (x y : Nat) :
    hasUpdatePair (a ++ b) x y = (hasUpdatePair a x y || hasUpdatePair b x y) := by
  simp [hasUpdatePair, List.any_append]

private theorem hasUpdatePair_buildUpdates_iff (ins outs : List WEdge) (x y : Nat) :
    hasUpdatePair (buildUpdates ins outs) x y = true ↔
    (∃ ei ∈ ins, ei.src = x) ∧ (∃ eo ∈ outs, eo.dst = y) := by
  induction ins with
  | nil => simp [buildUpdates, hasUpdatePair]
  | cons ei rest ih =>
    rw [buildUpdates, hasUpdatePair_append, Bool.or_eq_true,
        hasUpdatePair_buildUpdatesForIn_iff, ih]
    constructor
    · rintro (⟨hx, ho⟩ | ⟨⟨ei', hmem, hx⟩, ho⟩)
      · exact ⟨⟨ei, List.mem_cons_self .., hx⟩, ho⟩
      · exact ⟨⟨ei', List.mem_cons_of_mem _ hmem, hx⟩, ho⟩
    · rintro ⟨⟨ei', hmem, hx⟩, ho⟩
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl ⟨hx, ho⟩
      · exact Or.inr ⟨⟨ei', hrest, hx⟩, ho⟩

private theorem noDupUpdatePairs_append {a b : List (Nat × Nat × Int)}
    (ha : noDupUpdatePairs a = true) (hb : noDupUpdatePairs b = true)
    (hdisj : ∀ x y, hasUpdatePair a x y = true → hasUpdatePair b x y = false) :
    noDupUpdatePairs (a ++ b) = true := by
  induction a with
  | nil => simpa using hb
  | cons p rest ih =>
    rcases p with ⟨u, v, d⟩
    simp only [noDupUpdatePairs, Bool.and_eq_true, Bool.not_eq_true'] at ha
    simp only [List.cons_append, noDupUpdatePairs, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ih ha.2 (fun x y hx => hdisj x y (by rw [hasUpdatePair, List.any_cons, Bool.or_eq_true]; exact Or.inr hx))⟩
    change hasUpdatePair (rest ++ b) u v = false
    rw [hasUpdatePair_append, ha.1, Bool.false_or]
    exact hdisj u v (by simp [hasUpdatePair])

private theorem noDupUpdatePairs_buildUpdatesForIn
    (ei : WEdge) (outs : List WEdge)
    (hnd : (outs.map (·.dst)).Nodup) :
    noDupUpdatePairs (buildUpdatesForIn ei outs) = true := by
  induction outs with
  | nil => rfl
  | cons eo rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [buildUpdatesForIn, noDupUpdatePairs, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ih hnd.2⟩
    cases hh : hasUpdatePair (buildUpdatesForIn ei rest) ei.src eo.dst
    · rfl
    · exfalso
      obtain ⟨_, eo', hmem, hd⟩ := (hasUpdatePair_buildUpdatesForIn_iff ei rest ei.src eo.dst).mp hh
      have : eo.dst ∈ rest.map (·.dst) := by
        rw [← hd]; exact List.mem_map_of_mem (·.dst) hmem
      exact hnd.1 this

private theorem noDupUpdatePairs_buildUpdates
    (ins outs : List WEdge)
    (hin_nd : (ins.map (·.src)).Nodup)
    (hout_nd : (outs.map (·.dst)).Nodup) :
    noDupUpdatePairs (buildUpdates ins outs) = true := by
  induction ins with
  | nil => rfl
  | cons ei rest ih =>
    rw [List.map_cons, List.nodup_cons] at hin_nd
    rw [buildUpdates]
    refine noDupUpdatePairs_append
      (noDupUpdatePairs_buildUpdatesForIn ei outs hout_nd)
      (ih hin_nd.2) ?_
    intro x y hx
    obtain ⟨hsrc, _⟩ := (hasUpdatePair_buildUpdatesForIn_iff ei outs x y).mp hx
    cases hh : hasUpdatePair (buildUpdates rest outs) x y
    · rfl
    · exfalso
      obtain ⟨⟨ei', hmem, hsrc'⟩, _⟩ := (hasUpdatePair_buildUpdates_iff rest outs x y).mp hh
      have : ei.src ∈ rest.map (·.src) := by
        rw [hsrc, ← hsrc']; exact List.mem_map_of_mem (·.src) hmem
      exact hin_nd.1 this

private theorem lookupUpdate_buildUpdatesForIn_of_mem
    (ei : WEdge) (outs : List WEdge) {x y : Nat} {eo : WEdge}
    (hx : ei.src = x) (hmem : eo ∈ outs) (hy : eo.dst = y)
    (hnd : (outs.map (·.dst)).Nodup) :
    lookupUpdate (buildUpdatesForIn ei outs) x y = ei.weight * eo.weight := by
  induction outs with
  | nil => cases hmem
  | cons hd rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [buildUpdatesForIn, lookupUpdate, hx, hy]
    · have hne : hd.dst ≠ y := by
        intro heq
        apply hnd.1
        rw [heq, ← hy]
        exact List.mem_map_of_mem (·.dst) hrest
      have hbf : ((x == ei.src) && (y == hd.dst)) = false := by
        simp [beq_false_of_ne (Ne.symm hne)]
      simp only [buildUpdatesForIn, lookupUpdate, hbf, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest hnd.2

private theorem lookupUpdate_append
    (a b : List (Nat × Nat × Int)) (x y : Nat) :
    lookupUpdate (a ++ b) x y =
      if hasUpdatePair a x y then lookupUpdate a x y else lookupUpdate b x y := by
  induction a with
  | nil => simp [hasUpdatePair, lookupUpdate]
  | cons p rest ih =>
    rcases p with ⟨u, v, d⟩
    simp only [List.cons_append, lookupUpdate, hasUpdatePair, List.any_cons]
    by_cases hxy : x = u ∧ y = v
    · rcases hxy with ⟨rfl, rfl⟩
      simp
    · have hne : x ≠ u ∨ y ≠ v := by
        by_cases hx : x = u
        · right; intro hy; exact hxy ⟨hx, hy⟩
        · left; exact hx
      have hbf1 : ((x == u) && (y == v)) = false := by
        cases hne with
        | inl h => simp [beq_false_of_ne h]
        | inr h => simp [beq_false_of_ne h]
      have hbf2 : ((u == x) && (v == y)) = false := by
        cases hne with
        | inl h => simp [beq_false_of_ne (Ne.symm h)]
        | inr h => simp [beq_false_of_ne (Ne.symm h)]
      simp only [hbf1, hbf2, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact ih

private theorem lookupUpdate_buildUpdates_of_mem
    (ins outs : List WEdge) {x y : Nat} {ei eo : WEdge}
    (hmi : ei ∈ ins) (hsi : ei.src = x)
    (hmo : eo ∈ outs) (hdo : eo.dst = y)
    (hin_nd : (ins.map (·.src)).Nodup)
    (hout_nd : (outs.map (·.dst)).Nodup) :
    lookupUpdate (buildUpdates ins outs) x y = ei.weight * eo.weight := by
  induction ins with
  | nil => cases hmi
  | cons hd rest ih =>
    rw [List.map_cons, List.nodup_cons] at hin_nd
    rw [buildUpdates, lookupUpdate_append]
    rcases List.mem_cons.mp hmi with rfl | hrest
    · have hh : hasUpdatePair (buildUpdatesForIn ei outs) x y = true :=
        (hasUpdatePair_buildUpdatesForIn_iff ei outs x y).mpr ⟨hsi, eo, hmo, hdo⟩
      simp only [hh, ↓reduceIte]
      exact lookupUpdate_buildUpdatesForIn_of_mem ei outs hsi hmo hdo hout_nd
    · have hne : hd.src ≠ x := by
        intro heq
        apply hin_nd.1
        rw [heq, ← hsi]
        exact List.mem_map_of_mem (·.src) hrest
      have hh : hasUpdatePair (buildUpdatesForIn hd outs) x y = false := by
        cases hchk : hasUpdatePair (buildUpdatesForIn hd outs) x y
        · rfl
        · exact absurd ((hasUpdatePair_buildUpdatesForIn_iff hd outs x y).mp hchk).1 hne
      simp only [hh, Bool.false_eq_true, ↓reduceIte]
      exact ih hrest hin_nd.2

private theorem nodup_src_of_same_dst {edges : List WEdge} {v : Nat}
    (hnd : noDupWPairs edges = true)
    (hdst : ∀ e ∈ edges, e.dst = v) :
    (edges.map (·.src)).Nodup := by
  induction edges with
  | nil => exact List.nodup_nil
  | cons hd rest ih =>
    simp only [noDupWPairs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun e he => hdst e (List.mem_cons_of_mem _ he))⟩
    intro hmem
    obtain ⟨e, he, hs⟩ := List.mem_map.mp hmem
    have hd1 := hdst hd (List.mem_cons_self ..)
    have hd2 := hdst e (List.mem_cons_of_mem _ he)
    have hex : hasEdgePair rest hd.src hd.dst = true :=
      (hasEdgePair_iff_exists _ _ _).mpr ⟨e, he, hs, hd2.trans hd1.symm⟩
    rw [hex] at hnd; cases hnd.1

private theorem nodup_dst_of_same_src {edges : List WEdge} {v : Nat}
    (hnd : noDupWPairs edges = true)
    (hsrc : ∀ e ∈ edges, e.src = v) :
    (edges.map (·.dst)).Nodup := by
  induction edges with
  | nil => exact List.nodup_nil
  | cons hd rest ih =>
    simp only [noDupWPairs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun e he => hsrc e (List.mem_cons_of_mem _ he))⟩
    intro hmem
    obtain ⟨e, he, hdt⟩ := List.mem_map.mp hmem
    have hs1 := hsrc hd (List.mem_cons_self ..)
    have hs2 := hsrc e (List.mem_cons_of_mem _ he)
    have hex : hasEdgePair rest hd.src hd.dst = true :=
      (hasEdgePair_iff_exists _ _ _).mpr ⟨e, he, hs2.trans hs1.symm, hdt⟩
    rw [hex] at hnd; cases hnd.1

private theorem find_filter_sat {adj : List WEdge} {p : WEdge → Bool} {u v : Nat}
    (hp : ∀ e ∈ adj, e.src = u → e.dst = v → p e = true) :
    (adj.filter p).find? (fun e => (e.src == u) && (e.dst == v)) =
    adj.find? (fun e => (e.src == u) && (e.dst == v)) := by
  induction adj with
  | nil => rfl
  | cons hd rest ih =>
    rw [List.filter_cons]
    have ih' := ih (fun e he => hp e (List.mem_cons_of_mem _ he))
    cases h1 : (hd.src == u) <;> cases h2 : (hd.dst == v)
    · cases hphd : p hd
      · simp [List.find?_cons, h1, ih']
      · simp [List.find?_cons, h1, ih']
    · cases hphd : p hd
      · simp [List.find?_cons, h1, ih']
      · simp [List.find?_cons, h1, ih']
    · cases hphd : p hd
      · simp [List.find?_cons, h1, h2, ih']
      · simp [List.find?_cons, h1, h2, ih']
    · have hphd := hp hd (List.mem_cons_self ..) (eq_of_beq h1) (eq_of_beq h2)
      simp [hphd, List.find?_cons, h1, h2]

private theorem find_filter_unsat {adj : List WEdge} {p : WEdge → Bool} {u v : Nat}
    (hp : ∀ e ∈ adj, e.src = u → e.dst = v → p e = false) :
    (adj.filter p).find? (fun e => (e.src == u) && (e.dst == v)) = none := by
  induction adj with
  | nil => rfl
  | cons hd rest ih =>
    simp only [List.filter_cons]
    have ih' := ih (fun e he => hp e (List.mem_cons_of_mem _ he))
    cases hphd : p hd
    · exact ih'
    · have hne : ((hd.src == u) && (hd.dst == v)) = false := by
        cases hchk : (hd.src == u) && (hd.dst == v)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          have hf := hp hd (List.mem_cons_self ..) hchk.1 hchk.2
          rw [hphd] at hf; cases hf
      simp [List.find?_cons, hne, ih']

private theorem edgeWeight_elimVertex
    (adj : List WEdge) (v : Nat)
    (hnd : noDupWPairs adj = true)
    (hacyc : ∀ e ∈ adj, e.src < e.dst) :
    noDupWPairs (eliminateVertex adj v).1 = true ∧
    (∀ e ∈ (eliminateVertex adj v).1, e.src < e.dst) ∧
    (∀ x y, edgeWeight (eliminateVertex adj v).1 x y = elimFn (edgeWeight adj) v x y) := by
  let inEdges := adj.filter (fun e => e.dst == v)
  let outEdges := adj.filter (fun e => e.src == v)
  let base := adj.filter (fun e => (e.src != v) && (e.dst != v))
  let updates := buildUpdates inEdges outEdges
  have hin_nd : (inEdges.map (·.src)).Nodup :=
    nodup_src_of_same_dst (noDupWPairs_filter adj _ hnd)
      (fun e he => eq_of_beq (List.mem_filter.mp he).2)
  have hout_nd : (outEdges.map (·.dst)).Nodup :=
    nodup_dst_of_same_src (noDupWPairs_filter adj _ hnd)
      (fun e he => eq_of_beq (List.mem_filter.mp he).2)
  have hup_nd : noDupUpdatePairs updates = true :=
    noDupUpdatePairs_buildUpdates inEdges outEdges hin_nd hout_nd
  have hnd_base : noDupWPairs base = true := noDupWPairs_filter adj _ hnd
  have hnd_final : noDupWPairs (applyUpdates base updates) = true :=
    noDupWPairs_applyUpdates base updates hnd_base
  have hlt_apply : ∀ b us, (∀ e ∈ b, e.src < e.dst) → (∀ p ∈ us, p.1 < p.2.1) →
      ∀ e ∈ applyUpdates b us, e.src < e.dst := by
    intro b us hb hus
    induction us generalizing b with
    | nil => exact hb
    | cons p rest ih =>
      rcases p with ⟨u, t, d⟩
      apply ih
      · intro e he
        simp only [addEdge, setEdge, List.mem_cons, List.mem_filter] at he
        rcases he with rfl | ⟨heb, _⟩
        · exact hus (u, t, d) (List.mem_cons_self ..)
        · exact hb e heb
      · intro q hq; exact hus q (List.mem_cons_of_mem _ hq)
  have hup_lt : ∀ p ∈ updates, p.1 < p.2.1 := by
    intro p hp
    rcases p with ⟨x, y, d⟩
    have hh : hasUpdatePair updates x y = true := by
      have : ∀ l : List (Nat × Nat × Int), (x, y, d) ∈ l → hasUpdatePair l x y = true := by
        intro l hl
        simp only [hasUpdatePair, List.any_eq_true]
        exact ⟨(x, y, d), hl, by simp⟩
      exact this updates hp
    obtain ⟨⟨ei, hmi, hsi⟩, ⟨eo, hmo, hdo⟩⟩ := (hasUpdatePair_buildUpdates_iff inEdges outEdges x y).mp hh
    have hmi' := List.mem_filter.mp hmi
    have hmo' := List.mem_filter.mp hmo
    have h1 : x < v := by
      have := hacyc ei hmi'.1
      have hd : ei.dst = v := eq_of_beq hmi'.2
      omega
    have h2 : v < y := by
      have := hacyc eo hmo'.1
      have hs : eo.src = v := eq_of_beq hmo'.2
      omega
    dsimp only
    omega
  have hacyc_final : ∀ e ∈ applyUpdates base updates, e.src < e.dst :=
    hlt_apply base updates (fun e he => hacyc e (List.mem_filter.mp he).1) hup_lt
  refine ⟨hnd_final, hacyc_final, ?_⟩
  intro x y
  show edgeWeight (applyUpdates base updates) x y = elimFn (edgeWeight adj) v x y
  rw [edgeWeight_applyUpdates base updates hup_nd x y]
  by_cases htouch : x = v ∨ y = v
  · have hcond : ((x == v) || (y == v)) = true := by
      rcases htouch with rfl | rfl <;> simp
    simp only [elimFn, hcond, ↓reduceIte]
    have hb_none : edgeWeight base x y = 0 := by
      have hf : base.find? (fun e => (e.src == x) && (e.dst == y)) = none :=
        find_filter_unsat (by
          intro e _ hs hd
          rcases htouch with rfl | rfl <;> simp [hs, hd])
      simp [edgeWeight, hf]
    have hu_none : lookupUpdate updates x y = 0 := by
      apply lookupUpdate_eq_zero_of_absent
      cases hchk : hasUpdatePair updates x y
      · rfl
      · exfalso
        obtain ⟨⟨ei, hmi, hsi⟩, ⟨eo, hmo, hdo⟩⟩ :=
          (hasUpdatePair_buildUpdates_iff inEdges outEdges x y).mp hchk
        have h1 : x < v := by
          have := hacyc ei (List.mem_filter.mp hmi).1
          have hd : ei.dst = v := eq_of_beq (List.mem_filter.mp hmi).2
          omega
        have h2 : v < y := by
          have := hacyc eo (List.mem_filter.mp hmo).1
          have hs : eo.src = v := eq_of_beq (List.mem_filter.mp hmo).2
          omega
        omega
    omega
  · have hxv : x ≠ v := fun h => htouch (Or.inl h)
    have hyv : y ≠ v := fun h => htouch (Or.inr h)
    have hcond : ((x == v) || (y == v)) = false := by
      simp [beq_false_of_ne hxv, beq_false_of_ne hyv]
    simp only [elimFn, hcond, Bool.false_eq_true, ↓reduceIte]
    have hb_eq : edgeWeight base x y = edgeWeight adj x y := by
      simp only [edgeWeight]
      rw [find_filter_sat]
      intro e _ hs hd
      simp [hs, hd, bne_iff_ne, hxv, hyv]
    rw [hb_eq]
    by_cases h1 : hasEdgePair adj x v = true
    · by_cases h2 : hasEdgePair adj v y = true
      · obtain ⟨ei, hmi_adj, hsi, hdi⟩ := (hasEdgePair_iff_exists adj x v).mp h1
        obtain ⟨eo, hmo_adj, hso, hdo⟩ := (hasEdgePair_iff_exists adj v y).mp h2
        have hmi : ei ∈ inEdges := List.mem_filter.mpr ⟨hmi_adj, by simp [hdi]⟩
        have hmo : eo ∈ outEdges := List.mem_filter.mpr ⟨hmo_adj, by simp [hso]⟩
        rw [lookupUpdate_buildUpdates_of_mem inEdges outEdges hmi hsi hmo hdo hin_nd hout_nd]
        have hw1 : edgeWeight adj x v = ei.weight := by
          rw [← hsi, ← hdi]; exact edgeWeight_eq_of_mem_nodup hnd hmi_adj
        have hw2 : edgeWeight adj v y = eo.weight := by
          rw [← hso, ← hdo]; exact edgeWeight_eq_of_mem_nodup hnd hmo_adj
        rw [hw1, hw2]
      · have h2f : hasEdgePair adj v y = false := Bool.eq_false_iff.mpr h2
        have hw2 : edgeWeight adj v y = 0 := edgeWeight_eq_zero_of_absent h2f
        have hu : lookupUpdate updates x y = 0 := by
          apply lookupUpdate_eq_zero_of_absent
          cases hchk : hasUpdatePair updates x y
          · rfl
          · exfalso
            obtain ⟨_, ⟨eo, hmo, hdo⟩⟩ := (hasUpdatePair_buildUpdates_iff inEdges outEdges x y).mp hchk
            have hm := List.mem_filter.mp hmo
            have hex : hasEdgePair adj v y = true :=
              (hasEdgePair_iff_exists adj v y).mpr ⟨eo, hm.1, eq_of_beq hm.2, hdo⟩
            rw [h2f] at hex; cases hex
        rw [hu, hw2, Int.mul_zero]
    · have h1f : hasEdgePair adj x v = false := Bool.eq_false_iff.mpr h1
      have hw1 : edgeWeight adj x v = 0 := edgeWeight_eq_zero_of_absent h1f
      have hu : lookupUpdate updates x y = 0 := by
        apply lookupUpdate_eq_zero_of_absent
        cases hchk : hasUpdatePair updates x y
        · rfl
        · exfalso
          obtain ⟨⟨ei, hmi, hsi⟩, _⟩ := (hasUpdatePair_buildUpdates_iff inEdges outEdges x y).mp hchk
          have hm := List.mem_filter.mp hmi
          have hex : hasEdgePair adj x v = true :=
            (hasEdgePair_iff_exists adj x v).mpr ⟨ei, hm.1, hsi, eq_of_beq hm.2⟩
          rw [h1f] at hex; cases hex
      rw [hu, hw1, Int.zero_mul]

-- ----------------------------------------------------------------------------
-- Proofs: `pathSumThrough` order independence & equivalence to `allPathsWeightSum`
-- ----------------------------------------------------------------------------

private theorem pathSumThrough_acyc (w : Nat → Nat → Int) (via : List Nat)
    (hacyc : ∀ u v, w u v ≠ 0 → u < v) :
    ∀ u v, pathSumThrough w via u v ≠ 0 → u < v := by
  induction via with
  | nil => exact hacyc
  | cons m rest ih =>
    intro u v hne
    simp only [pathSumThrough] at hne
    by_cases h1 : pathSumThrough w rest u v ≠ 0
    · exact ih u v h1
    · have h1z : pathSumThrough w rest u v = 0 := by
        cases hchk : pathSumThrough w rest u v == 0
        · exfalso; exact h1 (fun h0 => by rw [h0] at hchk; cases hchk)
        · exact eq_of_beq hchk
      rw [h1z, Int.zero_add] at hne
      have hm1 : pathSumThrough w rest u m ≠ 0 := fun h0 => hne (by rw [h0, Int.zero_mul])
      have hm2 : pathSumThrough w rest m v ≠ 0 := fun h0 => hne (by rw [h0, Int.mul_zero])
      have hlt1 := ih u m hm1
      have hlt2 := ih m v hm2
      omega

private theorem pathSumThrough_swap (w : Nat → Nat → Int) (m1 m2 : Nat) (rest : List Nat)
    (hacyc : ∀ u v, w u v ≠ 0 → u < v) (u v : Nat) :
    pathSumThrough w (m1 :: m2 :: rest) u v = pathSumThrough w (m2 :: m1 :: rest) u v := by
  have hf := pathSumThrough_acyc w rest hacyc
  let f := pathSumThrough w rest
  have hzero : f m2 m1 * f m1 m2 = 0 := by
    by_cases h1 : f m2 m1 = 0
    · rw [h1, Int.zero_mul]
    · by_cases h2 : f m1 m2 = 0
      · rw [h2, Int.mul_zero]
      · have hlt1 := hf m2 m1 h1
        have hlt2 := hf m1 m2 h2
        omega
  have hzero' : f m1 m2 * f m2 m1 = 0 := by rw [Int.mul_comm]; exact hzero
  show (f u v + f u m2 * f m2 v) +
        (f u m1 + f u m2 * f m2 m1) * (f m1 v + f m1 m2 * f m2 v) =
       (f u v + f u m1 * f m1 v) +
        (f u m2 + f u m1 * f m1 m2) * (f m2 v + f m2 m1 * f m1 v)
  have hlhs :
      (f u v + f u m2 * f m2 v) +
        (f u m1 + f u m2 * f m2 m1) * (f m1 v + f m1 m2 * f m2 v) =
      f u v + f u m2 * f m2 v + f u m1 * f m1 v +
        f u m1 * (f m1 m2 * f m2 v) + f u m2 * (f m2 m1 * f m1 v) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have hkill : f u m2 * (f m2 m1 * (f m1 m2 * f m2 v)) = 0 := by
      rw [← Int.mul_assoc (f m2 m1), hzero, Int.zero_mul, Int.mul_zero]
    rw [hkill, Int.add_zero]
    omega
  have hrhs :
      (f u v + f u m1 * f m1 v) +
        (f u m2 + f u m1 * f m1 m2) * (f m2 v + f m2 m1 * f m1 v) =
      f u v + f u m2 * f m2 v + f u m1 * f m1 v +
        f u m1 * (f m1 m2 * f m2 v) + f u m2 * (f m2 m1 * f m1 v) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have hkill : f u m1 * (f m1 m2 * (f m2 m1 * f m1 v)) = 0 := by
      rw [← Int.mul_assoc (f m1 m2), hzero', Int.zero_mul, Int.mul_zero]
    rw [hkill, Int.add_zero]
    omega
  rw [hlhs, hrhs]

private theorem pathSumThrough_perm (w : Nat → Nat → Int) {xs ys : List Nat}
    (hacyc : ∀ u v, w u v ≠ 0 → u < v) (hp : xs.Perm ys) :
    ∀ u v, pathSumThrough w xs u v = pathSumThrough w ys u v := by
  induction hp with
  | nil => intro u v; rfl
  | cons m _ ih =>
    intro u v
    simp only [pathSumThrough, ih u v, ih u m, ih m v]
  | swap m1 m2 rest =>
    intro u v
    exact pathSumThrough_swap w m2 m1 rest hacyc u v
  | trans _ _ ih1 ih2 =>
    intro u v
    exact (ih1 u v).trans (ih2 u v)

private theorem pathSumThrough_elimFn (w : Nat → Nat → Int) (m : Nat) (rest : List Nat)
    (hm_notin : m ∉ rest) :
    ∀ u v, u ≠ m → v ≠ m →
      pathSumThrough (elimFn w m) rest u v = pathSumThrough w (rest ++ [m]) u v := by
  induction rest with
  | nil =>
    intro u v hu hv
    have hcond : ((u == m) || (v == m)) = false := by
      simp [beq_false_of_ne hu, beq_false_of_ne hv]
    simp [pathSumThrough, elimFn, hcond]
  | cons k rest ih =>
    intro u v hu hv
    have hkm : k ≠ m := fun heq => hm_notin (heq ▸ List.mem_cons_self ..)
    have hnot : m ∉ rest := fun h => hm_notin (List.mem_cons_of_mem k h)
    simp only [List.cons_append, pathSumThrough]
    rw [ih hnot u v hu hv, ih hnot u k hu hkm, ih hnot k v hkm hv]
    rfl

private theorem pathSumThrough_congr {w1 w2 : Nat → Nat → Int} (via : List Nat)
    (h : ∀ u v, w1 u v = w2 u v) :
    ∀ u v, pathSumThrough w1 via u v = pathSumThrough w2 via u v := by
  induction via with
  | nil => exact h
  | cons m rest ih =>
    intro u v
    simp only [pathSumThrough, ih u v, ih u m, ih m v]

private theorem runJacobianElim_sound
    (adj : List WEdge) (order : List Nat)
    (hnd_adj : noDupWPairs adj = true)
    (hacyc : ∀ e ∈ adj, e.src < e.dst)
    (hnd_ord : order.Nodup) :
    noDupWPairs (runJacobianElim adj order).1 = true ∧
    (∀ e ∈ (runJacobianElim adj order).1, e.src < e.dst) ∧
    (∀ u v, u ∉ order → v ∉ order →
      edgeWeight (runJacobianElim adj order).1 u v =
      pathSumThrough (edgeWeight adj) order.reverse u v) ∧
    (∀ e ∈ (runJacobianElim adj order).1, e.src ∉ order ∧ e.dst ∉ order) := by
  induction order generalizing adj with
  | nil =>
    refine ⟨hnd_adj, hacyc, fun u v _ _ => rfl, fun e _ => ⟨by simp, by simp⟩⟩
  | cons m rest ih =>
    rw [List.nodup_cons] at hnd_ord
    obtain ⟨hnd1, hacyc1, hw1⟩ := edgeWeight_elimVertex adj m hnd_adj hacyc
    have htail := ih (eliminateVertex adj m).1 hnd1 hacyc1 hnd_ord.2
    refine ⟨htail.1, htail.2.1, ?_, ?_⟩
    · intro u v hu hv
      have hum : u ≠ m := fun h => hu (h ▸ List.mem_cons_self ..)
      have hvm : v ≠ m := fun h => hv (h ▸ List.mem_cons_self ..)
      have hur : u ∉ rest := fun h => hu (List.mem_cons_of_mem m h)
      have hvr : v ∉ rest := fun h => hv (List.mem_cons_of_mem m h)
      show edgeWeight (runJacobianElim (eliminateVertex adj m).1 rest).1 u v = _
      rw [htail.2.2.1 u v hur hvr]
      rw [pathSumThrough_congr rest.reverse hw1 u v]
      have hm_not_rev : m ∉ rest.reverse := by
        intro h; exact hnd_ord.1 (List.mem_reverse.mp h)
      rw [pathSumThrough_elimFn (edgeWeight adj) m rest.reverse hm_not_rev u v hum hvm]
      simp [List.reverse_cons]
    · intro e he
      have ⟨hsr, hdr⟩ := htail.2.2.2 e he
      -- Also show `m` cannot appear in `(runJacobianElim (eliminateVertex adj m).1 rest).1`
      -- because `edgeWeight` is `0` on `m` after eliminating `m` and stays absent.
      have hm_gone : (runJacobianElim (eliminateVertex adj m).1 rest).1.all
          (fun ed => (ed.src != m) && (ed.dst != m)) = true := by
        have hstep_pres : ∀ (l : List WEdge) (ord : List Nat),
            (∀ ed ∈ l, ed.src ≠ m ∧ ed.dst ≠ m) →
            (∀ ed ∈ (runJacobianElim l ord).1, ed.src ≠ m ∧ ed.dst ≠ m) := by
          intro l ord hl
          induction ord generalizing l with
          | nil => exact hl
          | cons k ks ihk =>
            apply ihk
            intro ed hed
            have hlt_apply : ∀ b us,
                (∀ x ∈ b, x.src ≠ m ∧ x.dst ≠ m) →
                (∀ p ∈ us, p.1 ≠ m ∧ p.2.1 ≠ m) →
                ∀ x ∈ applyUpdates b us, x.src ≠ m ∧ x.dst ≠ m := by
              intro b us hb hus
              induction us generalizing b with
              | nil => exact hb
              | cons p ps ihp =>
                rcases p with ⟨p1, p2, pd⟩
                apply ihp
                · intro x hx
                  simp only [addEdge, setEdge, List.mem_cons, List.mem_filter] at hx
                  rcases hx with rfl | ⟨hxb, _⟩
                  · exact hus (p1, p2, pd) (List.mem_cons_self ..)
                  · exact hb x hxb
                · intro q hq; exact hus q (List.mem_cons_of_mem _ hq)
            apply hlt_apply _ _ _ _ ed hed
            · intro x hx; exact hl x (List.mem_filter.mp hx).1
            · intro p hp
              rcases p with ⟨px, py, pd⟩
              have hh : hasUpdatePair (buildUpdates (l.filter (fun z => z.dst == k))
                  (l.filter (fun z => z.src == k))) px py = true := by
                simp only [hasUpdatePair, List.any_eq_true]
                exact ⟨(px, py, pd), hp, by simp⟩
              obtain ⟨⟨ei, hmi, hsi⟩, ⟨eo, hmo, hdo⟩⟩ :=
                (hasUpdatePair_buildUpdates_iff _ _ px py).mp hh
              exact ⟨hsi ▸ (hl ei (List.mem_filter.mp hmi).1).1,
                     hdo ▸ (hl eo (List.mem_filter.mp hmo).1).2⟩
        have hbase_m : ∀ ed ∈ (eliminateVertex adj m).1, ed.src ≠ m ∧ ed.dst ≠ m := by
          intro ed hed
          have hlt_apply : ∀ b us,
              (∀ x ∈ b, x.src ≠ m ∧ x.dst ≠ m) →
              (∀ p ∈ us, p.1 ≠ m ∧ p.2.1 ≠ m) →
              ∀ x ∈ applyUpdates b us, x.src ≠ m ∧ x.dst ≠ m := by
            intro b us hb hus
            induction us generalizing b with
            | nil => exact hb
            | cons p ps ihp =>
              rcases p with ⟨p1, p2, pd⟩
              apply ihp
              · intro x hx
                simp only [addEdge, setEdge, List.mem_cons, List.mem_filter] at hx
                rcases hx with rfl | ⟨hxb, _⟩
                · exact hus (p1, p2, pd) (List.mem_cons_self ..)
                · exact hb x hxb
              · intro q hq; exact hus q (List.mem_cons_of_mem _ hq)
          apply hlt_apply _ _ _ _ ed hed
          · intro x hx
            have hf := (List.mem_filter.mp hx).2
            simp only [Bool.and_eq_true, bne_iff_ne] at hf
            exact hf
          · intro p hp
            rcases p with ⟨px, py, pd⟩
            have hh : hasUpdatePair (buildUpdates (adj.filter (fun z => z.dst == m))
                (adj.filter (fun z => z.src == m))) px py = true := by
              simp only [hasUpdatePair, List.any_eq_true]
              exact ⟨(px, py, pd), hp, by simp⟩
            obtain ⟨⟨ei, hmi, hsi⟩, ⟨eo, hmo, hdo⟩⟩ :=
              (hasUpdatePair_buildUpdates_iff _ _ px py).mp hh
            have h1 : px < m := by
              have := hacyc ei (List.mem_filter.mp hmi).1
              have hd : ei.dst = m := eq_of_beq (List.mem_filter.mp hmi).2
              omega
            have h2 : m < py := by
              have := hacyc eo (List.mem_filter.mp hmo).1
              have hs : eo.src = m := eq_of_beq (List.mem_filter.mp hmo).2
              omega
            dsimp only
            exact ⟨by omega, by omega⟩
        simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne]
        intro x hx; exact hstep_pres (eliminateVertex adj m).1 rest hbase_m x hx
      have hchk := (List.all_eq_true.mp hm_gone) e he
      simp only [Bool.and_eq_true, bne_iff_ne] at hchk
      exact ⟨fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hchk.1 rfl; exact hsr hr,
             fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hchk.2 rfl; exact hdr hr⟩

private theorem foldl_add_zero_map (f : List Nat → Int) (xs : List (List Nat)) (acc : Int) :
    xs.foldl (fun a p => a + f p) acc = acc + xs.foldl (fun a p => a + f p) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (acc + f p), ih (f p)]
    omega

private theorem foldl_add_append (f : List Nat → Int) (xs ys : List (List Nat)) :
    (xs ++ ys).foldl (fun a p => a + f p) 0 =
    xs.foldl (fun a p => a + f p) 0 + ys.foldl (fun a p => a + f p) 0 := by
  rw [List.foldl_append, foldl_add_zero_map]

private theorem foldl_add_map_mul_aux (c : Int) (f : List Nat → Int) (xs : List (List Nat)) (acc : Int) :
    xs.foldl (fun a p => a + c * f p) (c * acc) =
    c * xs.foldl (fun a p => a + f p) acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, ← Int.mul_add]
    exact ih (acc + f p)

private theorem foldl_add_map_mul (c : Int) (f : List Nat → Int) (xs : List (List Nat)) :
    xs.foldl (fun a p => a + c * f p) 0 =
    c * xs.foldl (fun a p => a + f p) 0 := by
  simpa [Int.mul_zero] using foldl_add_map_mul_aux c f xs 0

private theorem pathSumThrough_eq_direct_of_gt (w : Nat → Nat → Int) (rest : List Nat) (m : Nat)
    (hacyc : ∀ a b, w a b ≠ 0 → a < b) (hgt : ∀ r ∈ rest, m < r) :
    ∀ u, pathSumThrough w rest u m = w u m := by
  induction rest with
  | nil => intro u; rfl
  | cons k ks ih =>
    intro u
    have hmk : m < k := hgt k (List.mem_cons_self ..)
    have hks : ∀ r ∈ ks, m < r := fun r hr => hgt r (List.mem_cons_of_mem k hr)
    simp only [pathSumThrough, ih hks u]
    have hzero : pathSumThrough w ks k m = 0 := by
      cases hchk : pathSumThrough w ks k m == 0
      · exfalso
        have hne : pathSumThrough w ks k m ≠ 0 := by
          intro h0; rw [h0] at hchk; cases hchk
        have hlt := pathSumThrough_acyc w ks hacyc k m hne
        omega
      · exact eq_of_beq hchk
    rw [hzero, Int.mul_zero, Int.add_zero]

private theorem pathSumThrough_eq_allPathsWeightSum (w : Nat → Nat → Int) (via : List Nat)
    (hacyc : ∀ a b, w a b ≠ 0 → a < b) (hsorted : via.Pairwise (· < ·)) :
    ∀ u v, pathSumThrough w via u v = allPathsWeightSum w via u v := by
  induction via with
  | nil =>
    intro u v
    simp [pathSumThrough, allPathsWeightSum, sublists, pathWeight]
  | cons m rest ih =>
    rw [List.pairwise_cons] at hsorted
    intro u v
    simp only [pathSumThrough, allPathsWeightSum, sublists]
    rw [pathSumThrough_eq_direct_of_gt w rest m hacyc hsorted.1 u,
        ih hsorted.2 u v, ih hsorted.2 m v,
        foldl_add_append]
    simp only [allPathsWeightSum]
    congr 1
    rw [List.foldl_map]
    exact (foldl_add_map_mul (w u m) (fun p => pathWeight w m p v) (sublists rest)).symm

private theorem edgeWeight_acyc_of_spec {edges : List WEdge}
    (hacyc : ∀ e ∈ edges, e.src < e.dst) :
    ∀ u v, edgeWeight edges u v ≠ 0 → u < v := by
  intro u v hne
  simp only [edgeWeight] at hne
  cases hf : edges.find? (fun e => (e.src == u) && (e.dst == v)) with
  | none => rw [hf] at hne; exact absurd rfl hne
  | some e =>
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [← hp.1, ← hp.2]
    exact hacyc e hmem

private theorem sortedIntermediates_perm (spec : JacobianDAGSpec)
    (hv : validJacobianSpec spec = true) :
    (sortedIntermediates spec).Pairwise (· < ·) ∧
    (sortedIntermediates spec).Perm spec.intermediates := by
  have hrange_pw : (List.range spec.numNodes).Pairwise (· < ·) :=
    List.pairwise_lt_range spec.numNodes
  have hpw : (sortedIntermediates spec).Pairwise (· < ·) :=
    hrange_pw.filter (fun i => spec.intermediates.contains i)
  have hsnd : (sortedIntermediates spec).Nodup :=
    hpw.imp (fun h => Nat.ne_of_lt h)
  simp only [validJacobianSpec, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  have hind : spec.intermediates.Nodup := nodupBool_sound hv.1.1.1.1.1.1.1.1.2
  have hlt_inter : ∀ v ∈ spec.intermediates, v < spec.numNodes := hv.1.1.1.1.1.2
  have hiff : ∀ x, x ∈ sortedIntermediates spec ↔ x ∈ spec.intermediates := by
    intro x
    simp only [sortedIntermediates, List.mem_filter, List.mem_range, contains_iff_mem_nat]
    exact ⟨fun h => h.2, fun hx => ⟨hlt_inter x hx, hx⟩⟩
  exact ⟨hpw, perm_of_nodup_mem_iff hsnd hind hiff⟩

/-- **Master Soundness Theorem 1 (`checkJacobianElim_sound`)**:
    Acceptance proves:
    1. Valid acyclic computational DAG (`validJacobianSpec spec = true`).
    2. `elimOrder` is a duplicate-free permutation of `spec.intermediates`.
    3. `totalElimMulCost spec.edges elimOrder = expectedCost`.
    4. No edge remaining after elimination touches any intermediate vertex.
    5. For EVERY input `i ∈ spec.inputs` and output `o ∈ spec.outputs`, the
       final edge weight equals BOTH `pathSumThrough (edgeWeight spec.edges) spec.intermediates i o`
       AND the exact original DAG path-sum Jacobian `jacobianMatrix spec i o`! -/
theorem checkJacobianElim_sound
    (spec : JacobianDAGSpec)
    (elimOrder : List Nat)
    (expectedCost : Nat)
    (h : checkJacobianElim spec elimOrder expectedCost = true) :
    validJacobianSpec spec = true ∧
    elimOrder.Nodup ∧
    elimOrder.Perm spec.intermediates ∧
    totalElimMulCost spec.edges elimOrder = expectedCost ∧
    (let finalAdj := (runJacobianElim spec.edges elimOrder).1
     (∀ e ∈ finalAdj, e.src ∉ spec.intermediates ∧ e.dst ∉ spec.intermediates) ∧
     (∀ i ∈ spec.inputs, ∀ o ∈ spec.outputs,
       edgeWeight finalAdj i o =
         pathSumThrough (edgeWeight spec.edges) spec.intermediates i o ∧
       edgeWeight finalAdj i o = jacobianMatrix spec i o)) := by
  simp only [checkJacobianElim, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hv, hpermB⟩, hcost⟩
  have hv' := hv
  simp only [validJacobianSpec, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hv'
  rcases hv' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hinter_nd⟩, _⟩, _⟩, _⟩, hdisj_i⟩, hdisj_o⟩, _⟩, hnd_edges⟩, hedges⟩
  obtain ⟨hord_nd, _, hord_iff, hord_perm⟩ := isPermOf_sound hinter_nd hpermB
  have hacyc_edges : ∀ e ∈ spec.edges, e.src < e.dst := fun e he => (hedges e he).1.1.1.1
  have hrun := runJacobianElim_sound spec.edges elimOrder hnd_edges hacyc_edges hord_nd
  have hw_acyc : ∀ u v, edgeWeight spec.edges u v ≠ 0 → u < v :=
    edgeWeight_acyc_of_spec hacyc_edges
  obtain ⟨hsort_pw, hsort_perm⟩ := sortedIntermediates_perm spec hv
  refine ⟨hv, hord_nd, hord_perm, hcost, ?_, ?_⟩
  · intro e he
    have ⟨hs, hd⟩ := hrun.2.2.2 e he
    exact ⟨fun hm => hs ((hord_iff e.src).mpr hm), fun hm => hd ((hord_iff e.dst).mpr hm)⟩
  · intro i hi o ho
    have hi_not_inter : i ∉ spec.intermediates := by
      intro hm
      have hbad := (hdisj_i i hi).2
      rw [(contains_iff_mem_nat _ _).mpr hm] at hbad; cases hbad
    have ho_not_inter : o ∉ spec.intermediates := by
      intro hm
      have hbad := hdisj_o o ho
      rw [(contains_iff_mem_nat _ _).mpr hm] at hbad; cases hbad
    have hi_not_ord : i ∉ elimOrder := fun hm => hi_not_inter ((hord_iff i).mp hm)
    have ho_not_ord : o ∉ elimOrder := fun hm => ho_not_inter ((hord_iff o).mp hm)
    have heq_rev := hrun.2.2.1 i o hi_not_ord ho_not_ord
    have heq_inter :
        pathSumThrough (edgeWeight spec.edges) elimOrder.reverse i o =
        pathSumThrough (edgeWeight spec.edges) spec.intermediates i o :=
      pathSumThrough_perm (edgeWeight spec.edges) hw_acyc ((List.reverse_perm elimOrder).trans hord_perm) i o
    have heq_sort :
        pathSumThrough (edgeWeight spec.edges) spec.intermediates i o =
        pathSumThrough (edgeWeight spec.edges) (sortedIntermediates spec) i o :=
      pathSumThrough_perm (edgeWeight spec.edges) hw_acyc hsort_perm.symm i o
    have heq_all := pathSumThrough_eq_allPathsWeightSum
      (edgeWeight spec.edges) (sortedIntermediates spec) hw_acyc hsort_pw i o
    exact ⟨heq_rev.trans heq_inter, heq_rev.trans (heq_inter.trans (heq_sort.trans heq_all))⟩

-- ============================================================================
-- Part 2: Sparse Symbolic Elimination / Fill-In Mode (Cholesky)
-- ============================================================================

/-- Canonical undirected edge with invariant `u < v`. -/
structure UEdge where
  u : Nat
  v : Nat
  deriving Repr, BEq, DecidableEq

/-- Construct canonical undirected edge. -/
def mkUEdge (a b : Nat) : UEdge :=
  if a < b then { u := a, v := b } else { u := b, v := a }

/-- Frozen undirected simple graph specification for sparse symbolic elimination. -/
structure FillInGraphSpec where
  numVertices : Nat
  edges : List UEdge
  deriving Repr, BEq, DecidableEq

/-- Executable duplicate check on undirected edges. -/
def noDupUEdges : List UEdge → Bool
  | [] => true
  | e :: rest => !(rest.contains e) && noDupUEdges rest

/-- Well-formedness check for `FillInGraphSpec`. -/
def validFillInSpec (spec : FillInGraphSpec) : Bool :=
  noDupUEdges spec.edges &&
  spec.edges.all (fun e => decide (e.u < e.v) && decide (e.v < spec.numVertices))

/-- Extract all neighbors of `v` from active undirected edge list. -/
def neighborsOf (edges : List UEdge) (v : Nat) : List Nat :=
  edges.filterMap (fun e =>
    if e.u == v then some e.v
    else if e.v == v then some e.u
    else none)

/-- All unordered pairs `{a, b}` from a vertex list as canonical `UEdge`s. -/
def pairWith (a : Nat) : List Nat → List UEdge
  | [] => []
  | b :: rest => mkUEdge a b :: pairWith a rest

def allPairs : List Nat → List UEdge
  | [] => []
  | a :: rest => pairWith a rest ++ allPairs rest

/-- Insert candidate fill edges into `(active, filled)` counting strictly new additions. -/
def insertFillEdges (active filled : List UEdge) : List UEdge → List UEdge × List UEdge × Nat
  | [] => (active, filled, 0)
  | e :: rest =>
    if active.contains e then
      insertFillEdges active filled rest
    else
      let res := insertFillEdges (e :: active) (e :: filled) rest
      (res.1, res.2.1, res.2.2 + 1)

/-- Single symbolic Cholesky elimination step on vertex `v`.
    Returns `(newActive, newFilled, newFillEdges, cholFlops)` where
    `cholFlops = d_v * (d_v + 1)` for current degree `d_v = (neighborsOf active v).length`. -/
def elimFillVertex (active filled : List UEdge) (v : Nat) :
    List UEdge × List UEdge × Nat × Nat :=
  let nbrs := neighborsOf active v
  let d := nbrs.length
  let flops := d * (d + 1)
  let rem := active.filter (fun e => (e.u != v) && (e.v != v))
  let ins := insertFillEdges rem filled (allPairs nbrs)
  (ins.1, ins.2.1, ins.2.2, flops)

/-- Run symbolic Cholesky elimination across `order`, returning
    `(finalActive, finalFilled, totalFillEdges, totalCholFlops)`. -/
def runFillElimFull (active filled : List UEdge) :
    List Nat → List UEdge × List UEdge × Nat × Nat
  | [] => (active, filled, 0, 0)
  | v :: rest =>
    let step := elimFillVertex active filled v
    let tail := runFillElimFull step.1 step.2.1 rest
    (tail.1, tail.2.1, step.2.2.1 + tail.2.2.1, step.2.2.2 + tail.2.2.2)

/-- Total newly added fill-in edges for `elimOrder`. -/
def totalFillEdges (edges : List UEdge) (elimOrder : List Nat) : Nat :=
  (runFillElimFull edges edges elimOrder).2.2.1

/-- Total Cholesky column-elimination FLOPs `∑ d_v * (d_v + 1)` for `elimOrder`. -/
def totalCholFlops (edges : List UEdge) (elimOrder : List Nat) : Nat :=
  (runFillElimFull edges edges elimOrder).2.2.2

/-- Executable verifier for sparse symbolic elimination / fill-in mode. -/
def checkFillInElim
    (spec : FillInGraphSpec)
    (elimOrder : List Nat)
    (expectedFillEdges : Nat)
    (expectedCholFlops : Nat) : Bool :=
  validFillInSpec spec &&
  isPermOf (List.range spec.numVertices) elimOrder &&
  match runFillElimFull spec.edges spec.edges elimOrder with
  | (finalActive, _, fillCnt, flopCnt) =>
    finalActive.isEmpty &&
    (fillCnt == expectedFillEdges) &&
    (flopCnt == expectedCholFlops)

-- ----------------------------------------------------------------------------
-- Inductive Chordal Clique-Completion Trace & Soundness Theorem
-- ----------------------------------------------------------------------------

/-- Step-by-step chordal clique-completion invariant across the elimination order:
    at every step eliminating `v`, every unordered pair `{a, b}` of distinct
    active neighbors of `v` is adjacent in `active'` and `filled'`, all edges
    incident to `v` are removed from `active'`, and exact fill-edge & FLOP counts
    are recorded. -/
inductive ValidFillTrace :
    List UEdge → List UEdge → List Nat → List UEdge → Nat → Nat → Prop where
  | nil {active filled : List UEdge} :
      active = [] →
      ValidFillTrace active filled [] filled 0 0
  | cons {active filled active' filled' filledFinal : List UEdge}
      {v : Nat} {rest : List Nat} {fStep cStep fRest cRest : Nat} :
      (∀ e ∈ active', e.u ≠ v ∧ e.v ≠ v) →
      (∀ a ∈ neighborsOf active v, ∀ b ∈ neighborsOf active v, a ≠ b →
        mkUEdge a b ∈ active' ∧ mkUEdge a b ∈ filled') →
      (∀ e ∈ filled, e ∈ filled') →
      filled'.length = filled.length + fStep →
      cStep = (neighborsOf active v).length * ((neighborsOf active v).length + 1) →
      ValidFillTrace active' filled' rest filledFinal fRest cRest →
      ValidFillTrace active filled (v :: rest) filledFinal (fStep + fRest) (cStep + cRest)

private theorem uedge_beq_iff_eq (a b : UEdge) : (a == b) = true ↔ a = b := by
  cases a with
  | mk u1 v1 =>
    cases b with
    | mk u2 v2 =>
      change ((u1 == u2) && (v1 == v2)) = true ↔ UEdge.mk u1 v1 = UEdge.mk u2 v2
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; injection h with hu hv; exact ⟨hu, hv⟩

private theorem contains_iff_mem_uedge (xs : List UEdge) (e : UEdge) :
    xs.contains e = true ↔ e ∈ xs := by
  induction xs with
  | nil => simp [List.contains]
  | cons x xs ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    cases h : (e == x)
    · have hne : e ≠ x := fun heq => by
        have ht := (uedge_beq_iff_eq e x).mpr heq
        rw [ht] at h; cases h
      simp only [hne, false_or]
      exact ih
    · have heq : e = x := (uedge_beq_iff_eq e x).mp h
      simp [heq]

private theorem noDupUEdges_sound {xs : List UEdge} (h : noDupUEdges xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [noDupUEdges, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hm
    have hc := (contains_iff_mem_uedge xs x).mpr hm
    rw [hc] at h; cases h.1

private theorem mem_pairWith_iff (a : Nat) (xs : List Nat) (e : UEdge) :
    e ∈ pairWith a xs ↔ ∃ b ∈ xs, e = mkUEdge a b := by
  induction xs with
  | nil => simp [pairWith]
  | cons b rest ih =>
    simp only [pairWith, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨b', hb', he⟩)
      · exact ⟨b, Or.inl rfl, rfl⟩
      · exact ⟨b', Or.inr hb', he⟩
    · rintro ⟨b', rfl | hb', he⟩
      · exact Or.inl he
      · exact Or.inr ⟨b', hb', he⟩

private theorem mkUEdge_symm (a b : Nat) : mkUEdge a b = mkUEdge b a := by
  unfold mkUEdge
  by_cases h1 : a < b
  · have h2 : ¬(b < a) := by omega
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · have : a = b := by omega
      subst this; rfl

private theorem mkUEdge_mem_allPairs {xs : List Nat} {a b : Nat}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    mkUEdge a b ∈ allPairs xs := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [allPairs, List.mem_append]
    rcases List.mem_cons.mp ha with rfl | har
    · rcases List.mem_cons.mp hb with rfl | hbr
      · exact absurd rfl hne
      · exact Or.inl ((mem_pairWith_iff a rest _).mpr ⟨b, hbr, rfl⟩)
    · rcases List.mem_cons.mp hb with rfl | hbr
      · left
        rw [mkUEdge_symm]
        exact (mem_pairWith_iff b rest _).mpr ⟨a, har, rfl⟩
      · exact Or.inr (ih har hbr)

private theorem allPairs_avoid {xs : List Nat} {bad : Nat → Prop}
    (hxs : ∀ x ∈ xs, ¬ bad x) {e : UEdge} (he : e ∈ allPairs xs) :
    ¬ bad e.u ∧ ¬ bad e.v := by
  induction xs with
  | nil => cases he
  | cons x rest ih =>
    have hx : ¬ bad x := hxs x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, ¬ bad y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    rw [allPairs, List.mem_append] at he
    rcases he with hp | hr
    · obtain ⟨b, hb, rfl⟩ := (mem_pairWith_iff x rest e).mp hp
      have hb' : ¬ bad b := hrest b hb
      unfold mkUEdge
      split <;> exact ⟨by assumption, by assumption⟩
    · exact ih hrest hr

private theorem neighborsOf_avoid {edges : List UEdge} {v : Nat} {bad : Nat → Prop}
    (hedges : ∀ e ∈ edges, ¬ bad e.u ∧ ¬ bad e.v) :
    ∀ x ∈ neighborsOf edges v, ¬ bad x := by
  intro x hx
  simp only [neighborsOf, List.mem_filterMap] at hx
  obtain ⟨e, he, hf⟩ := hx
  have ⟨hu, hv⟩ := hedges e he
  split at hf
  · simp only [Option.some.injEq] at hf; exact hf ▸ hv
  · split at hf
    · simp only [Option.some.injEq] at hf; exact hf ▸ hu
    · cases hf

private theorem neighborsOf_ne_self {edges : List UEdge}
    (hlt : ∀ e ∈ edges, e.u < e.v) {v : Nat} :
    v ∉ neighborsOf edges v := by
  intro hv
  simp only [neighborsOf, List.mem_filterMap] at hv
  obtain ⟨e, he, hf⟩ := hv
  have huv := hlt e he
  split at hf
  · rename_i hu
    simp only [Option.some.injEq] at hf
    have := eq_of_beq hu
    omega
  · split at hf
    · rename_i hnv
      simp only [Option.some.injEq] at hf
      have := eq_of_beq hnv
      omega
    · cases hf

private theorem insertFillEdges_props
    (active filled : List UEdge) (cands : List UEdge) (elim : List Nat)
    (hsub : ∀ e ∈ active, e ∈ filled)
    (hcover : ∀ e ∈ filled, e.u ∉ elim → e.v ∉ elim → e ∈ active)
    (hact_avoid : ∀ e ∈ active, e.u ∉ elim ∧ e.v ∉ elim)
    (hcands_avoid : ∀ e ∈ cands, e.u ∉ elim ∧ e.v ∉ elim)
    (hact_nd : active.Nodup) (hfil_nd : filled.Nodup) :
    let res := insertFillEdges active filled cands
    res.1.Nodup ∧ res.2.1.Nodup ∧
    (∀ e ∈ active, e ∈ res.1) ∧
    (∀ e ∈ filled, e ∈ res.2.1) ∧
    (∀ e ∈ cands, e ∈ res.1 ∧ e ∈ res.2.1) ∧
    (∀ e ∈ res.1, e ∈ res.2.1) ∧
    (∀ e ∈ res.1, e ∈ active ∨ e ∈ cands) ∧
    (∀ e ∈ res.2.1, e.u ∉ elim → e.v ∉ elim → e ∈ res.1) ∧
    (∀ e ∈ res.1, e.u ∉ elim ∧ e.v ∉ elim) ∧
    res.2.1.length = filled.length + res.2.2 := by
  induction cands generalizing active filled with
  | nil =>
    simp only [insertFillEdges]
    exact ⟨hact_nd, hfil_nd, fun _ h => h, fun _ h => h, fun _ h => False.elim (by cases h),
           hsub, fun _ h => Or.inl h, hcover, hact_avoid, by simp⟩
  | cons e rest ih =>
    have he_av := hcands_avoid e (List.mem_cons_self ..)
    have hrest_av : ∀ c ∈ rest, c.u ∉ elim ∧ c.v ∉ elim :=
      fun c hc => hcands_avoid c (List.mem_cons_of_mem e hc)
    simp only [insertFillEdges]
    cases hmem : active.contains e
    · have hnot_act : e ∉ active := fun hm => by
        have := (contains_iff_mem_uedge active e).mpr hm
        rw [hmem] at this; cases this
      have hnot_fil : e ∉ filled := fun hm => hnot_act (hcover e hm he_av.1 he_av.2)
      have hsub' : ∀ x ∈ e :: active, x ∈ e :: filled := fun x hx =>
        match List.mem_cons.mp hx with
        | Or.inl rfl => List.mem_cons_self ..
        | Or.inr ha => List.mem_cons_of_mem e (hsub x ha)
      have hcover' : ∀ x ∈ e :: filled, x.u ∉ elim → x.v ∉ elim → x ∈ e :: active := fun x hx hu hv =>
        match List.mem_cons.mp hx with
        | Or.inl rfl => List.mem_cons_self ..
        | Or.inr hf => List.mem_cons_of_mem e (hcover x hf hu hv)
      have hact_av' : ∀ x ∈ e :: active, x.u ∉ elim ∧ x.v ∉ elim := fun x hx =>
        match List.mem_cons.mp hx with
        | Or.inl rfl => he_av
        | Or.inr ha => hact_avoid x ha
      have hact_nd' : (e :: active).Nodup := List.nodup_cons.mpr ⟨hnot_act, hact_nd⟩
      have hfil_nd' : (e :: filled).Nodup := List.nodup_cons.mpr ⟨hnot_fil, hfil_nd⟩
      have hr := ih (e :: active) (e :: filled) hsub' hcover' hact_av' hrest_av hact_nd' hfil_nd'
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hr.1, hr.2.1,
              fun x hx => hr.2.2.1 x (List.mem_cons_of_mem e hx),
              fun x hx => hr.2.2.2.1 x (List.mem_cons_of_mem e hx), ?_,
              hr.2.2.2.2.2.1, ?_, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcr
        · exact ⟨hr.2.2.1 c (List.mem_cons_self ..), hr.2.2.2.1 c (List.mem_cons_self ..)⟩
        · exact hr.2.2.2.2.1 c hcr
      · intro c hc
        rcases hr.2.2.2.2.2.2.1 c hc with ha | hcr
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl ha'
        · exact Or.inr (List.mem_cons_of_mem e hcr)
      · have hlen := hr.2.2.2.2.2.2.2.2.2
        simp only [List.length_cons] at hlen
        omega
    · simp only [↓reduceIte]
      have he_act : e ∈ active := (contains_iff_mem_uedge active e).mp hmem
      have hr := ih active filled hsub hcover hact_avoid hrest_av hact_nd hfil_nd
      refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_, hr.2.2.2.2.2.1, ?_,
              hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcr
        · exact ⟨hr.2.2.1 c he_act, hr.2.2.2.1 c (hsub c he_act)⟩
        · exact hr.2.2.2.2.1 c hcr
      · intro c hc
        rcases hr.2.2.2.2.2.2.1 c hc with ha | hcr
        · exact Or.inl ha
        · exact Or.inr (List.mem_cons_of_mem e hcr)

private theorem allPairs_lt {xs : List Nat} (hnd : xs.Nodup) :
    ∀ ed ∈ allPairs xs, ed.u < ed.v := by
  induction xs with
  | nil => intro _ h; cases h
  | cons a rs ihx =>
    intro ed hed
    rw [List.nodup_cons] at hnd
    rw [allPairs, List.mem_append] at hed
    rcases hed with hp | hrr
    · obtain ⟨b, hb, rfl⟩ := (mem_pairWith_iff a rs ed).mp hp
      have hne : a ≠ b := fun heq => hnd.1 (heq ▸ hb)
      unfold mkUEdge
      by_cases hab : a < b
      · simp [hab]
      · simp [hab]; omega
    · exact ihx hnd.2 ed hrr

private theorem neighborsOf_nodup (es : List UEdge) (v : Nat)
    (hnde : es.Nodup) (hlte : ∀ ed ∈ es, ed.u < ed.v) :
    (neighborsOf es v).Nodup := by
  induction es with
  | nil => exact List.nodup_nil
  | cons ed rest ihe =>
    rw [List.nodup_cons] at hnde
    have hlr : ∀ x ∈ rest, x.u < x.v := fun x hx => hlte x (List.mem_cons_of_mem ed hx)
    have ih_nd := ihe hnde.2 hlr
    have he1_lt := hlte ed (List.mem_cons_self ..)
    simp only [neighborsOf, List.filterMap_cons]
    cases h1 : (ed.u == v)
    · cases h2 : (ed.v == v)
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact ih_nd
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        refine List.nodup_cons.mpr ⟨?_, ih_nd⟩
        intro hmem
        simp only [neighborsOf, List.mem_filterMap] at hmem
        obtain ⟨e2, he2, hf2⟩ := hmem
        have hv1 : ed.v = v := eq_of_beq h2
        have he2_lt := hlr e2 he2
        cases h2u : (e2.u == v)
        · cases h2v : (e2.v == v)
          · simp [h2u, h2v] at hf2
          · simp [h2u, h2v] at hf2
            have heq : ed = e2 := by
              cases ed; cases e2
              simp_all [eq_of_beq]
            exact hnde.1 (heq ▸ he2)
        · simp [h2u] at hf2
          have := eq_of_beq h2u
          omega
    · simp only [h1, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, ih_nd⟩
      intro hmem
      simp only [neighborsOf, List.mem_filterMap] at hmem
      obtain ⟨e2, he2, hf2⟩ := hmem
      have hu1 : ed.u = v := eq_of_beq h1
      have he2_lt := hlr e2 he2
      cases h2u : (e2.u == v)
      · cases h2v : (e2.v == v)
        · simp [h2u, h2v] at hf2
        · simp [h2u, h2v] at hf2
          have := eq_of_beq h2v
          omega
      · simp [h2u] at hf2
        have heq : ed = e2 := by
          cases ed; cases e2
          simp_all [eq_of_beq]
        exact hnde.1 (heq ▸ he2)

private theorem runFillElimFull_sound
    (active filled : List UEdge) (order elim : List Nat)
    (hsub : ∀ e ∈ active, e ∈ filled)
    (hcover : ∀ e ∈ filled, e.u ∉ elim → e.v ∉ elim → e ∈ active)
    (hact_avoid : ∀ e ∈ active, e.u ∉ elim ∧ e.v ∉ elim)
    (hact_nd : active.Nodup) (hfil_nd : filled.Nodup)
    (hact_lt : ∀ e ∈ active, e.u < e.v)
    (hord_nd : order.Nodup)
    (hord_disj : ∀ v ∈ order, v ∉ elim) :
    let res := runFillElimFull active filled order
    res.2.1.Nodup ∧
    (∀ e ∈ filled, e ∈ res.2.1) ∧
    res.2.1.length = filled.length + res.2.2.1 ∧
    (∀ e ∈ res.1, e.u ∉ elim ++ order ∧ e.v ∉ elim ++ order) ∧
    (res.1 = [] → ValidFillTrace active filled order res.2.1 res.2.2.1 res.2.2.2) := by
  induction order generalizing active filled elim with
  | nil =>
    refine ⟨hfil_nd, fun _ h => h, by simp [runFillElimFull], ?_, ?_⟩
    · intro e he; simpa using hact_avoid e he
    · intro hempty; exact ValidFillTrace.nil hempty
  | cons v rest ih =>
    rw [List.nodup_cons] at hord_nd
    have hv_not_elim : v ∉ elim := hord_disj v (List.mem_cons_self ..)
    let nbrs := neighborsOf active v
    let rem := active.filter (fun e => (e.u != v) && (e.v != v))
    let cands := allPairs nbrs
    let ins := insertFillEdges rem filled cands
    let elim' := v :: elim
    have hrem_nd : rem.Nodup := hact_nd.filter _
    have hrem_sub : ∀ e ∈ rem, e ∈ filled := fun e he => hsub e (List.mem_filter.mp he).1
    have hrem_avoid : ∀ e ∈ rem, e.u ∉ elim' ∧ e.v ∉ elim' := by
      intro e he
      have hf := List.mem_filter.mp he
      have ha := hact_avoid e hf.1
      have hne := hf.2
      simp only [Bool.and_eq_true, bne_iff_ne] at hne
      exact ⟨fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hne.1 rfl; exact ha.1 hr,
             fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hne.2 rfl; exact ha.2 hr⟩
    have hrem_cover : ∀ e ∈ filled, e.u ∉ elim' → e.v ∉ elim' → e ∈ rem := by
      intro e he hu hv
      have hu_v : e.u ≠ v := fun h => hu (h ▸ List.mem_cons_self ..)
      have hv_v : e.v ≠ v := fun h => hv (h ▸ List.mem_cons_self ..)
      have hu_e : e.u ∉ elim := fun h => hu (List.mem_cons_of_mem v h)
      have hv_e : e.v ∉ elim := fun h => hv (List.mem_cons_of_mem v h)
      exact List.mem_filter.mpr ⟨hcover e he hu_e hv_e, by simp [bne_iff_ne, hu_v, hv_v]⟩
    have hnbrs_av : ∀ x ∈ nbrs, ¬ (x ∈ elim') := by
      intro x hx hm
      rcases List.mem_cons.mp hm with rfl | hre
      · exact neighborsOf_ne_self hact_lt hx
      · exact neighborsOf_avoid hact_avoid x hx hre
    have hcands_av : ∀ e ∈ cands, e.u ∉ elim' ∧ e.v ∉ elim' :=
      fun e he => allPairs_avoid hnbrs_av he
    have hins := insertFillEdges_props rem filled cands elim'
      hrem_sub hrem_cover hrem_avoid hcands_av hrem_nd hfil_nd
    have hlt_ins : ∀ e ∈ ins.1, e.u < e.v := by
      intro e he
      rcases hins.2.2.2.2.2.2.1 e he with hr | hc
      · exact hact_lt e (List.mem_filter.mp hr).1
      · exact allPairs_lt (neighborsOf_nodup active v hact_nd hact_lt) e hc
    have hrest_disj : ∀ x ∈ rest, x ∉ elim' := by
      intro x hx hm
      rcases List.mem_cons.mp hm with rfl | hr
      · exact hord_nd.1 hx
      · exact hord_disj x (List.mem_cons_of_mem v hx) hr
    have htail := ih ins.1 ins.2.1 elim'
      hins.2.2.2.2.2.1 hins.2.2.2.2.2.2.2.1 hins.2.2.2.2.2.2.2.2.1
      hins.1 hins.2.1 hlt_ins hord_nd.2 hrest_disj
    refine ⟨htail.1, fun e he => htail.2.1 e (hins.2.2.2.1 e he), ?_, ?_, ?_⟩
    · have hl1 : ins.2.1.length = filled.length + ins.2.2 := hins.2.2.2.2.2.2.2.2.2
      have hl2 := htail.2.2.1
      change (runFillElimFull ins.1 ins.2.1 rest).2.1.length =
        filled.length + (ins.2.2 + (runFillElimFull ins.1 ins.2.1 rest).2.2.1)
      omega
    · intro e he
      have ⟨hu, hv⟩ := htail.2.2.2.1 e he
      refine ⟨?_, ?_⟩
      · intro hm; apply hu
        simp only [elim', List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h1 | (rfl | h2)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h2
      · intro hm; apply hv
        simp only [elim', List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h1 | (rfl | h2)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h2
    · intro hempty
      have htrace := htail.2.2.2.2 hempty
      refine ValidFillTrace.cons ?_ ?_ hins.2.2.2.1 hins.2.2.2.2.2.2.2.2.2 rfl htrace
      · intro e he
        have hav := hins.2.2.2.2.2.2.2.2.1 e he
        exact ⟨fun h => hav.1 (h ▸ List.mem_cons_self ..),
               fun h => hav.2 (h ▸ List.mem_cons_self ..)⟩
      · intro a ha b hb hne
        exact hins.2.2.2.2.1 (mkUEdge a b) (mkUEdge_mem_allPairs ha hb hne)

/-- **Master Soundness Theorem 2 (`checkFillInElim_sound`)**:
    Acceptance proves:
    1. Valid simple undirected graph (`validFillInSpec spec = true`).
    2. `elimOrder` is a duplicate-free permutation of `0 .. numVertices - 1`.
    3. Final active remaining edge list is empty (`[]`).
    4. Exact filled graph `filled` is duplicate-free, contains every original edge,
       and satisfies `filled.length = spec.edges.length + expectedFillEdges`.
    5. Exact inductive chordal clique-completion invariant (`ValidFillTrace`)
       holds across every elimination step.
    6. Exact fill-edge count equals `expectedFillEdges` and exact Cholesky FLOP
       count `∑ d_v * (d_v + 1)` equals `expectedCholFlops`. -/
theorem checkFillInElim_sound
    (spec : FillInGraphSpec)
    (elimOrder : List Nat)
    (expectedFillEdges : Nat)
    (expectedCholFlops : Nat)
    (h : checkFillInElim spec elimOrder expectedFillEdges expectedCholFlops = true) :
    validFillInSpec spec = true ∧
    elimOrder.Nodup ∧
    elimOrder.Perm (List.range spec.numVertices) ∧
    (let res := runFillElimFull spec.edges spec.edges elimOrder
     res.1 = [] ∧
     res.2.1.Nodup ∧
     (∀ e ∈ spec.edges, e ∈ res.2.1) ∧
     res.2.1.length = spec.edges.length + expectedFillEdges ∧
     res.2.2.1 = expectedFillEdges ∧
     res.2.2.2 = expectedCholFlops ∧
     ValidFillTrace spec.edges spec.edges elimOrder res.2.1 expectedFillEdges expectedCholFlops) := by
  simp only [checkFillInElim, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hv, hpermB⟩, hmatch⟩
  have hrange_nd : nodupBool (List.range spec.numVertices) = true := by
    have hpw : (List.range spec.numVertices).Pairwise (· < ·) :=
      List.pairwise_lt_range spec.numVertices
    have hnd : (List.range spec.numVertices).Nodup := hpw.imp (fun hx => Nat.ne_of_lt hx)
    have hnb : ∀ xs : List Nat, xs.Nodup → nodupBool xs = true := by
      intro xs hxn
      induction xs with
      | nil => rfl
      | cons x rs ih =>
        rw [List.nodup_cons] at hxn
        simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, ih hxn.2⟩
        cases hc : rs.contains x
        · rfl
        · exact absurd ((contains_iff_mem_nat rs x).mp hc) hxn.1
    exact hnb _ hnd
  have hv' := hv
  simp only [validFillInSpec, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv'
  obtain ⟨hord_nd, _, _, hord_perm⟩ := isPermOf_sound hrange_nd hpermB
  have hnd_e : spec.edges.Nodup := noDupUEdges_sound hv'.1
  have hlt_e : ∀ e ∈ spec.edges, e.u < e.v := fun e he => (hv'.2 e he).1
  cases hres : runFillElimFull spec.edges spec.edges elimOrder with
  | mk rem rest =>
    rcases rest with ⟨filled, fillCnt, flopCnt⟩
    rw [hres] at hmatch
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨hrem_empty, hfc⟩, hfl⟩
    subst hfc hfl
    have hrun := runFillElimFull_sound spec.edges spec.edges elimOrder []
      (fun _ hm => hm) (fun _ hm _ _ => hm) (fun _ _ => ⟨by simp, by simp⟩)
      hnd_e hnd_e hlt_e hord_nd (fun _ _ => by simp)
    rw [hres] at hrun
    refine ⟨hv, hord_nd, hord_perm, hrem_empty, hrun.1, hrun.2.1, hrun.2.2.1, rfl, rfl,
            hrun.2.2.2.2 hrem_empty⟩

-- ============================================================================
-- Concrete `by decide` Proofs & Adversarial Rejection Theorems
-- ============================================================================

/-- Classic 14-node paired bowtie computational DAG:
    - Component 1 (fan-out, favors forward): `0 -> 4 -> {5, 6} -> {10, 11, 12}`
    - Component 2 (fan-in, favors reverse): `{1, 2, 3} -> {7, 8} -> 9 -> 13`
    Cross-country order `[4, 5, 6, 9, 8, 7]` costs `16` scalar mults,
    STRICTLY beating BOTH forward `[4, 5, 6, 7, 8, 9]` (`17`)
    AND reverse `[9, 8, 7, 6, 5, 4]` (`17`)! -/
def bowtiePairSpec : JacobianDAGSpec :=
  { numNodes := 14
    inputs := [0, 1, 2, 3]
    outputs := [10, 11, 12, 13]
    intermediates := [4, 5, 6, 7, 8, 9]
    edges :=
      [ { src := 0, dst := 4, weight := 2 }
      , { src := 4, dst := 5, weight := 3 }, { src := 4, dst := 6, weight := -1 }
      , { src := 5, dst := 10, weight := 1 }, { src := 5, dst := 11, weight := 2 }, { src := 5, dst := 12, weight := -1 }
      , { src := 6, dst := 10, weight := 2 }, { src := 6, dst := 11, weight := -1 }, { src := 6, dst := 12, weight := 3 }
      , { src := 1, dst := 7, weight := 1 }, { src := 2, dst := 7, weight := 2 }, { src := 3, dst := 7, weight := -1 }
      , { src := 1, dst := 8, weight := -2 }, { src := 2, dst := 8, weight := 1 }, { src := 3, dst := 8, weight := 3 }
      , { src := 7, dst := 9, weight := 2 }, { src := 8, dst := 9, weight := -1 }
      , { src := 9, dst := 13, weight := 4 } ] }

theorem bowtiePair_fwd_check :
    checkJacobianElim bowtiePairSpec [4, 5, 6, 7, 8, 9] 17 = true := by decide

theorem bowtiePair_rev_check :
    checkJacobianElim bowtiePairSpec [9, 8, 7, 6, 5, 4] 17 = true := by decide

theorem bowtiePair_cross_check :
    checkJacobianElim bowtiePairSpec [4, 5, 6, 9, 8, 7] 16 = true := by decide

theorem bowtiePair_cross_beats_fwd_and_rev :
    totalElimMulCost bowtiePairSpec.edges [4, 5, 6, 9, 8, 7] <
      totalElimMulCost bowtiePairSpec.edges [4, 5, 6, 7, 8, 9] ∧
    totalElimMulCost bowtiePairSpec.edges [4, 5, 6, 9, 8, 7] <
      totalElimMulCost bowtiePairSpec.edges [9, 8, 7, 6, 5, 4] := by decide

theorem bowtiePair_reject_missing_intermediate :
    checkJacobianElim bowtiePairSpec [4, 5, 6, 9, 8] 16 = false := by decide

theorem bowtiePair_reject_duplicate_intermediate :
    checkJacobianElim bowtiePairSpec [4, 5, 6, 9, 8, 8] 16 = false := by decide

theorem bowtiePair_reject_non_intermediate :
    checkJacobianElim bowtiePairSpec [0, 4, 5, 6, 9, 8] 16 = false := by decide

theorem bowtiePair_reject_wrong_cost :
    checkJacobianElim bowtiePairSpec [4, 5, 6, 9, 8, 7] 15 = false := by decide

/-- 5-vertex star graph `K_{1,4}` centered at vertex `0`. -/
def star5Spec : FillInGraphSpec :=
  { numVertices := 5
    edges := [ { u := 0, v := 1 }, { u := 0, v := 2 }, { u := 0, v := 3 }, { u := 0, v := 4 } ] }

theorem star5_natural_check :
    checkFillInElim star5Spec [0, 1, 2, 3, 4] 6 40 = true := by decide

theorem star5_mindeg_check :
    checkFillInElim star5Spec [1, 2, 3, 4, 0] 0 8 = true := by decide

theorem star5_mindeg_beats_natural :
    totalFillEdges star5Spec.edges [1, 2, 3, 4, 0] <
      totalFillEdges star5Spec.edges [0, 1, 2, 3, 4] ∧
    totalCholFlops star5Spec.edges [1, 2, 3, 4, 0] <
      totalCholFlops star5Spec.edges [0, 1, 2, 3, 4] := by decide

/-- 3×3 grid graph (9 vertices, 12 edges): nested dissection `[0,2,6,8,1,3,5,7,4]`
    achieves `5` fill edges / `56` FLOPs vs natural `[0..8]` `8` fill edges / `74` FLOPs! -/
def grid3Spec : FillInGraphSpec :=
  { numVertices := 9
    edges :=
      [ { u := 0, v := 1 }, { u := 1, v := 2 }
      , { u := 3, v := 4 }, { u := 4, v := 5 }
      , { u := 6, v := 7 }, { u := 7, v := 8 }
      , { u := 0, v := 3 }, { u := 3, v := 6 }
      , { u := 1, v := 4 }, { u := 4, v := 7 }
      , { u := 2, v := 5 }, { u := 5, v := 8 } ] }

theorem grid3_natural_check :
    checkFillInElim grid3Spec [0, 1, 2, 3, 4, 5, 6, 7, 8] 8 74 = true := by decide

theorem grid3_nd_check :
    checkFillInElim grid3Spec [0, 2, 6, 8, 1, 3, 5, 7, 4] 5 56 = true := by decide

theorem grid3_nd_beats_natural :
    totalFillEdges grid3Spec.edges [0, 2, 6, 8, 1, 3, 5, 7, 4] <
      totalFillEdges grid3Spec.edges [0, 1, 2, 3, 4, 5, 6, 7, 8] ∧
    totalCholFlops grid3Spec.edges [0, 2, 6, 8, 1, 3, 5, 7, 4] <
      totalCholFlops grid3Spec.edges [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide

theorem star5_reject_duplicate_vertex :
    checkFillInElim star5Spec [1, 2, 3, 4, 4] 0 8 = false := by decide

theorem star5_reject_missing_vertex :
    checkFillInElim star5Spec [1, 2, 3, 4] 0 8 = false := by decide

theorem star5_reject_wrong_fill :
    checkFillInElim star5Spec [0, 1, 2, 3, 4] 5 40 = false := by decide

end RaceToZero.Families.GraphElimination
