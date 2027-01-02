-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family: Non-Commutative Parallel Prefix Scan Circuits (`NonCommPrefixCircuit`)

Pure core Lean 4.14.0 verifier (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) for ordered
contiguous-interval DAGs over associative **non-commutative** (possibly non-invertible)
semigroups—directly modeling chunkwise affine state scans in Mamba-2, Gated DeltaNet,
RWKV-7, KDA, and distributed BFPS zigzag Context Parallelism.

Singleton leaves `0 .. n-1` carry interval `[i, i]` and depth `0`.
Internal gate `k` writes wire `n + k` from an **ordered** predecessor pair `(u_L, u_R)`
satisfying strict DAG acyclicity (`u_L < n + k`, `u_R < n + k`) AND strict contiguous
non-commutative abutment `r(u_L) + 1 = l(u_R)` (rejecting swapped order `(u_R, u_L)`!),
producing interval `[l(u_L), r(u_R)]` and depth `max(depth(u_L), depth(u_R)) + 1`.

The checker `checkNonCommPrefix` verifies:
1. Strict acyclicity and ordered contiguous non-commutative abutment on every gate.
2. Exact realization of every required target interval `(l_k, r_k)` (and required rank
   if specified in distributed CP mode).
3. Circuit depth `≤ maxDepth`, max wire fan-out `≤ maxFanout`, and peak live
   intermediate buffers `≤ maxLiveBuffers`.
4. Exact weighted cost `gateWeight * |gates| + commWeight * crossRankTransfers = claimedCost ≤ maxCost`.

The master soundness theorem `checkNonCommPrefix_sound` ALSO proves **universal
algebraic soundness over EVERY associative (not necessarily commutative!) semigroup
`(α, op)` and EVERY input sequence `xs : Nat → α`**: every output wire `k` evaluates
to the exact ordered contiguous product `xs[l_k] ⊗ xs[l_k+1] ⊗ ... ⊗ xs[r_k]`.
-/

namespace RaceToZero.Families.NonCommPrefixCircuit

/-- A required output contiguous interval `[lo, hi]` with optional rank residency requirement. -/
structure TargetInterval where
  lo : Nat
  hi : Nat
  reqRank : Option Nat
  deriving Repr, BEq, DecidableEq

/-- Specification of a non-commutative parallel prefix circuit synthesis instance. -/
structure NonCommPrefixSpec where
  numLeaves : Nat
  targets : List TargetInterval
  maxDepth : Nat
  maxFanout : Nat
  maxLiveBuffers : Nat
  numRanks : Nat
  leafRanks : List Nat
  gateWeight : Nat
  commWeight : Nat
  maxCost : Nat
  deriving Repr, BEq, DecidableEq

/-- A single ordered binary combine gate `left ⊗ right` executed on `rank`. -/
structure PrefixGate where
  left : Nat
  right : Nat
  rank : Nat
  deriving Repr, BEq, DecidableEq

/-- Candidate non-commutative prefix circuit DAG. -/
structure PrefixCircuit where
  gates : List PrefixGate
  outputWires : List Nat
  deriving Repr, BEq, DecidableEq

/-- Symbolic metadata tracked per wire during verification. -/
structure WireInfo where
  lo : Nat
  hi : Nat
  depth : Nat
  rank : Nat
  deriving Repr, BEq, DecidableEq

/-- Boolean universal check over `0 .. n - 1`. -/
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

/-- Exact ordered contiguous semigroup product `xs[l] ⊗ xs[l+1] ⊗ ... ⊗ xs[l + len]`
    over ANY binary operation `op : α → α → α`. -/
def rangeProd {α : Type} (op : α → α → α) (xs : Nat → α) (l : Nat) : Nat → α
  | 0 => xs l
  | k + 1 => op (rangeProd op xs l k) (xs (l + k + 1))

/-- Associativity concatenation lemma (requires ONLY associativity, NEVER commutativity!). -/
theorem rangeProd_append {α : Type} (op : α → α → α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (xs : Nat → α) (l k1 k2 : Nat) :
    op (rangeProd op xs l k1) (rangeProd op xs (l + k1 + 1) k2) =
    rangeProd op xs l (k1 + k2 + 1) := by
  induction k2 with
  | zero =>
    simp [rangeProd]
  | succ k2' ih =>
    have hlen : k1 + (k2' + 1) + 1 = (k1 + k2' + 1) + 1 := by omega
    rw [hlen]
    simp only [rangeProd]
    rw [← hassoc, ih]
    have hidx : l + k1 + 1 + k2' + 1 = l + (k1 + k2' + 1) + 1 := by omega
    rw [hidx]
    simp only [rangeProd]

/-- Initial leaf wire info `[i, i]` with depth `0` and assigned leaf rank. -/
def initLeafInfos (numLeaves : Nat) (leafRanks : List Nat) : List WireInfo :=
  (List.range numLeaves).map (fun i =>
    { lo := i, hi := i, depth := 0, rank := leafRanks.getD i 0 })

/-- Initial concrete leaf values `[xs 0, ..., xs (numLeaves - 1)]`. -/
def initLeafVals {α : Type} (numLeaves : Nat) (xs : Nat → α) : List α :=
  (List.range numLeaves).map xs

/-- Propagate exact contiguous intervals, depths, and ranks through `gates`,
    enforcing strict DAG acyclicity AND strict ordered non-commutative abutment `il.hi + 1 = ir.lo`. -/
def evalGateInfosAux (infos : List WireInfo) (numRanks : Nat) : List PrefixGate → Option (List WireInfo)
  | [] => some infos
  | g :: rest =>
    if g.rank < numRanks then
      match infos[g.left]?, infos[g.right]? with
      | some il, some ir =>
        if il.hi + 1 == ir.lo then
          let w : WireInfo :=
            { lo := il.lo
              hi := ir.hi
              depth := max il.depth ir.depth + 1
              rank := g.rank }
          evalGateInfosAux (infos ++ [w]) numRanks rest
        else
          none
      | _, _ => none
    else
      none

/-- Compute all wire intervals/depths/ranks for a prefix circuit. -/
def evalWireInfos (spec : NonCommPrefixSpec) (gates : List PrefixGate) : Option (List WireInfo) :=
  evalGateInfosAux (initLeafInfos spec.numLeaves spec.leafRanks) spec.numRanks gates

/-- Concrete evaluation of a non-commutative prefix circuit over ANY semigroup `(α, op)`. -/
def evalGateValsAux {α : Type} (op : α → α → α) (vals : List α) : List PrefixGate → Option (List α)
  | [] => some vals
  | g :: rest =>
    match vals[g.left]?, vals[g.right]? with
    | some vl, some vr => evalGateValsAux op (vals ++ [op vl vr]) rest
    | _, _ => none

/-- Evaluate output `k` of a prefix circuit over `(α, op)` on input `xs`. -/
def evalPrefixOutput {α : Type} (op : α → α → α) (numLeaves : Nat)
    (circ : PrefixCircuit) (xs : Nat → α) (k : Nat) : Option α :=
  match evalGateValsAux op (initLeafVals numLeaves xs) circ.gates, circ.outputWires[k]? with
  | some vals, some w => vals[w]?
  | _, _ => none

/-- Propositional acyclicity & abutment predicate on `gates` given `w` existing wires. -/
def GatesAcyclic : Nat → List PrefixGate → Prop
  | _, [] => True
  | w, g :: rest => g.left < w ∧ g.right < w ∧ GatesAcyclic (w + 1) rest

private theorem getElem?_append_new {α : Type} (xs : List α) (v : α) (idx : Nat) :
    (xs ++ [v])[idx]? = if idx < xs.length then xs[idx]? else if idx = xs.length then some v else none := by
  by_cases hlt : idx < xs.length
  · simp [hlt, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    have hge : xs.length ≤ idx := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge]
    by_cases heq : idx = xs.length
    · subst heq; simp
    · have hlen : [v].length ≤ idx - xs.length := by simp; omega
      simp [heq, List.getElem?_eq_none hlen]

/-- Fundamental lockstep soundness theorem for non-commutative prefix circuits:
    whenever `evalGateInfosAux` succeeds, every wire `k` has `lo ≤ hi`, gates are strictly
    acyclic, AND concrete evaluation over ANY associative (non-commutative) semigroup `(α, op)`
    computes the exact contiguous ordered product `rangeProd op xs info.lo (info.hi - info.lo)`. -/
private theorem evalGateInfosAux_sound {α : Type}
    (op : α → α → α) (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (xs : Nat → α) (numRanks : Nat)
    (infos : List WireInfo) (vals : List α) (gates : List PrefixGate)
    (finalInfos : List WireInfo)
    (hlen : vals.length = infos.length)
    (hwf : ∀ k, k < infos.length → ∀ w, infos[k]? = some w → w.lo ≤ w.hi)
    (hagree : ∀ k, k < infos.length →
      vals[k]? = (infos[k]?).map (fun w => rangeProd op xs w.lo (w.hi - w.lo)))
    (heval : evalGateInfosAux infos numRanks gates = some finalInfos) :
    GatesAcyclic infos.length gates ∧
    finalInfos.length = infos.length + gates.length ∧
    (∀ k, k < finalInfos.length → ∀ w, finalInfos[k]? = some w → w.lo ≤ w.hi) ∧
    ∃ finalVals,
      evalGateValsAux op vals gates = some finalVals ∧
      finalVals.length = finalInfos.length ∧
      ∀ k, k < finalInfos.length →
        finalVals[k]? = (finalInfos[k]?).map (fun w => rangeProd op xs w.lo (w.hi - w.lo)) := by
  induction gates generalizing infos vals with
  | nil =>
    simp only [evalGateInfosAux, Option.some.injEq] at heval
    subst heval
    refine ⟨trivial, by simp, hwf, vals, rfl, hlen, hagree⟩
  | cons g rest ih =>
    simp only [evalGateInfosAux] at heval
    split at heval
    · cases hil : infos[g.left]? with
      | none => simp [hil] at heval
      | some il =>
        cases hir : infos[g.right]? with
        | none => simp [hil, hir] at heval
        | some ir =>
          simp only [hil, hir] at heval
          split at heval
          · rename_i hrk habut
            have habutEq : il.hi + 1 = ir.lo := beq_iff_eq.mp habut
            have hl_lt : g.left < infos.length := by
              cases Nat.lt_or_ge g.left infos.length with
              | inl h => exact h
              | inr hge => rw [List.getElem?_eq_none hge] at hil; contradiction
            have hr_lt : g.right < infos.length := by
              cases Nat.lt_or_ge g.right infos.length with
              | inl h => exact h
              | inr hge => rw [List.getElem?_eq_none hge] at hir; contradiction
            have hl_le : il.lo ≤ il.hi := hwf g.left hl_lt il hil
            have hr_le : ir.lo ≤ ir.hi := hwf g.right hr_lt ir hir
            have hvl : vals[g.left]? = some (rangeProd op xs il.lo (il.hi - il.lo)) := by
              rw [hagree g.left hl_lt, hil]; rfl
            have hvr : vals[g.right]? = some (rangeProd op xs ir.lo (ir.hi - ir.lo)) := by
              rw [hagree g.right hr_lt, hir]; rfl
            let newW : WireInfo :=
              { lo := il.lo, hi := ir.hi, depth := max il.depth ir.depth + 1, rank := g.rank }
            let newV : α := op (rangeProd op xs il.lo (il.hi - il.lo)) (rangeProd op xs ir.lo (ir.hi - ir.lo))
            have hprodEq : newV = rangeProd op xs newW.lo (newW.hi - newW.lo) := by
              dsimp only [newV, newW]
              have hloEq : il.lo + (il.hi - il.lo) + 1 = ir.lo := by omega
              have hspan : (il.hi - il.lo) + (ir.hi - ir.lo) + 1 = ir.hi - il.lo := by omega
              have hcat := rangeProd_append op hassoc xs il.lo (il.hi - il.lo) (ir.hi - ir.lo)
              rw [hloEq, hspan] at hcat
              exact hcat
            have hlen' : (vals ++ [newV]).length = (infos ++ [newW]).length := by simp [hlen]
            have hwf' : ∀ k, k < (infos ++ [newW]).length → ∀ w, (infos ++ [newW])[k]? = some w → w.lo ≤ w.hi := by
              intro k hk w hw
              rw [getElem?_append_new] at hw
              by_cases hlt : k < infos.length
              · simp only [hlt, ↓reduceIte] at hw
                exact hwf k hlt w hw
              · simp only [List.length_append, List.length_singleton] at hk
                have heq : k = infos.length := by omega
                subst heq
                simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq] at hw
                subst hw
                dsimp only [newW]
                omega
            have hagree' : ∀ k, k < (infos ++ [newW]).length →
                (vals ++ [newV])[k]? = ((infos ++ [newW])[k]?).map (fun w => rangeProd op xs w.lo (w.hi - w.lo)) := by
              intro k hk
              rw [getElem?_append_new, getElem?_append_new, hlen]
              by_cases hlt : k < infos.length
              · simp [hlt, hagree k hlt]
              · simp only [List.length_append, List.length_singleton] at hk
                have heq : k = infos.length := by omega
                simp [hlt, heq, hprodEq]
            have ⟨hacyc, hflen, hfwf, finalVals, hveval, hvlen, hvagree⟩ :=
              ih (infos ++ [newW]) (vals ++ [newV]) hlen' hwf' hagree' heval
            refine ⟨⟨hl_lt, hr_lt, ?_⟩, ?_, hfwf, finalVals, ?_, hvlen, hvagree⟩
            · simpa [List.length_append, List.length_singleton] using hacyc
            · simp only [List.length_append, List.length_cons, List.length_nil] at hflen ⊢
              omega
            · simp only [evalGateValsAux, hvl, hvr]
              exact hveval
          · contradiction
    · contradiction

/-- Fan-out (number of consumer input slots) of wire `u` across `gates`. -/
def wireFanout : List PrefixGate → Nat → Nat
  | [], _ => 0
  | g :: rest, u =>
    (if g.left == u then 1 else 0) + (if g.right == u then 1 else 0) + wireFanout rest u

/-- Whether wire `w` is referenced by any gate at index `≥ t` in `gates`. -/
def usedAtOrAfter (gates : List PrefixGate) (w t : Nat) : Bool :=
  (gates.drop t).any (fun g => g.left == w || g.right == w)

/-- Count of live intermediate buffers (`w = numLeaves + j`, `0 ≤ j ≤ t`) at step `t`:
    live iff produced at or before step `t` AND either an output wire or consumed at some step `≥ t`. -/
def liveIntermediatesAt (numLeaves : Nat) (gates : List PrefixGate) (outputWires : List Nat) (t : Nat) : Nat :=
  (List.range (t + 1)).foldl (fun acc j =>
    let w := numLeaves + j
    let isLive := outputWires.any (fun ow => ow == w) || usedAtOrAfter gates w t
    if isLive then acc + 1 else acc) 0

/-- Exact weighted gate + cross-rank communication transfer cost across all gates. -/
def circuitCost (infos : Array WireInfo) (gates : List PrefixGate) (gateWeight commWeight : Nat) : Nat :=
  gates.foldl (fun acc g =>
    let rl := (infos.getD g.left { lo := 0, hi := 0, depth := 0, rank := 0 }).rank
    let rr := (infos.getD g.right { lo := 0, hi := 0, depth := 0, rank := 0 }).rank
    let xfer := (if rl != g.rank then 1 else 0) + (if rr != g.rank then 1 else 0)
    acc + gateWeight + commWeight * xfer) 0

/-- Check that output wire `k` realizes target interval `targets[k]` (and `reqRank` if present). -/
def checkOutputs (infos : List WireInfo) (outputWires : List Nat) (targets : List TargetInterval) : Bool :=
  (outputWires.length == targets.length) &&
  (outputWires.zip targets).all (fun pair =>
    match infos[pair.1]? with
    | none => false
    | some w =>
      w.lo == pair.2.lo &&
      w.hi == pair.2.hi &&
      match pair.2.reqRank with
      | none => true
      | some rk => w.rank == rk)

private theorem mem_zip_of_getElem? {α β : Type} (xs : List α) (ys : List β)
    (j : Nat) (a : α) (b : β)
    (hx : xs[j]? = some a) (hy : ys[j]? = some b) :
    (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys j with
  | nil => simp at hx
  | cons x xr ih =>
    cases ys with
    | nil => simp at hy
    | cons y yr =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
        subst hx; subst hy
        simp [List.zip_cons_cons]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hx hy
        simp only [List.zip_cons_cons, List.mem_cons]
        exact Or.inr (ih yr k hx hy)

/-- Executable pure-core verifier for `NonCommPrefixCircuit`. -/
def checkNonCommPrefix
    (spec : NonCommPrefixSpec)
    (circ : PrefixCircuit)
    (claimedCost : Nat) : Bool :=
  decide (2 ≤ spec.numLeaves) &&
  decide (0 < spec.targets.length) &&
  decide (0 < spec.numRanks) &&
  decide (0 < spec.maxFanout) &&
  decide (0 < spec.maxLiveBuffers) &&
  decide (0 < spec.gateWeight) &&
  (spec.leafRanks.length == spec.numLeaves) &&
  spec.leafRanks.all (fun rk => decide (rk < spec.numRanks)) &&
  spec.targets.all (fun t =>
    decide (t.lo ≤ t.hi) &&
    decide (t.hi < spec.numLeaves) &&
    match t.reqRank with
    | none => true
    | some rk => decide (rk < spec.numRanks)) &&
  (circ.outputWires.length == spec.targets.length) &&
  match evalWireInfos spec circ.gates with
  | none => false
  | some infos =>
    let totalWires := spec.numLeaves + circ.gates.length
    let infosArr := infos.toArray
    checkOutputs infos circ.outputWires spec.targets &&
    infos.all (fun w => decide (w.depth ≤ spec.maxDepth)) &&
    allNat totalWires (fun u => decide (wireFanout circ.gates u ≤ spec.maxFanout)) &&
    allNat circ.gates.length (fun t =>
      decide (liveIntermediatesAt spec.numLeaves circ.gates circ.outputWires t ≤ spec.maxLiveBuffers)) &&
    (circuitCost infosArr circ.gates spec.gateWeight spec.commWeight == claimedCost) &&
    decide (claimedCost ≤ spec.maxCost)

/--
**Master Soundness Theorem (`checkNonCommPrefix_sound`):**
Whenever `checkNonCommPrefix spec circ claimedCost = true`, ALL of the following hold:
1. Valid spec (`2 ≤ numLeaves`, `0 < targets.length`, `0 < numRanks`, `outputWires.length = targets.length`).
2. Strict DAG acyclicity (`GatesAcyclic spec.numLeaves circ.gates`).
3. Every wire satisfies depth `≤ maxDepth`, every wire `u < numLeaves + |gates|` has
   fan-out `≤ maxFanout`, and every step `t < |gates|` has peak live intermediate
   buffers `≤ maxLiveBuffers`.
4. Exact weighted gate + transfer cost equals `claimedCost ≤ spec.maxCost`.
5. **Universal non-commutative semigroup algebraic soundness:** for EVERY type `α`,
   EVERY associative (not necessarily commutative!) binary operation `op : α → α → α`,
   EVERY input sequence `xs : Nat → α`, and EVERY target index `k < spec.targets.length`,
   `evalPrefixOutput op spec.numLeaves circ xs k` equals
   `some (rangeProd op xs t.lo (t.hi - t.lo))` where `t = spec.targets[k]`!
-/
theorem checkNonCommPrefix_sound
    (spec : NonCommPrefixSpec)
    (circ : PrefixCircuit)
    (claimedCost : Nat)
    (h : checkNonCommPrefix spec circ claimedCost = true) :
    2 ≤ spec.numLeaves ∧
    0 < spec.targets.length ∧
    0 < spec.numRanks ∧
    circ.outputWires.length = spec.targets.length ∧
    GatesAcyclic spec.numLeaves circ.gates ∧
    (∃ infos,
      evalWireInfos spec circ.gates = some infos ∧
      (∀ w ∈ infos, w.depth ≤ spec.maxDepth) ∧
      (∀ u, u < spec.numLeaves + circ.gates.length → wireFanout circ.gates u ≤ spec.maxFanout) ∧
      (∀ t, t < circ.gates.length →
        liveIntermediatesAt spec.numLeaves circ.gates circ.outputWires t ≤ spec.maxLiveBuffers) ∧
      circuitCost infos.toArray circ.gates spec.gateWeight spec.commWeight = claimedCost ∧
      claimedCost ≤ spec.maxCost) ∧
    (∀ (α : Type) (op : α → α → α),
      (∀ a b c, op (op a b) c = op a (op b c)) →
      ∀ (xs : Nat → α) (k : Nat) (hk : k < spec.targets.length),
        let t := spec.targets[k]'hk
        evalPrefixOutput op spec.numLeaves circ xs k =
          some (rangeProd op xs t.lo (t.hi - t.lo))) := by
  unfold checkNonCommPrefix at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hTpos⟩, hRpos⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hOlen⟩, hEval⟩
  cases hInfos : evalWireInfos spec circ.gates with
  | none => simp [hInfos] at hEval
  | some infos =>
    simp only [hInfos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hEval
    rcases hEval with ⟨⟨⟨⟨⟨hOut, hDepth⟩, hFan⟩, hLive⟩, hCostEq⟩, hCostLe⟩
    have hInitLen : (initLeafInfos spec.numLeaves spec.leafRanks).length = spec.numLeaves := by
      simp [initLeafInfos]
    have hInitWf : ∀ k, k < (initLeafInfos spec.numLeaves spec.leafRanks).length →
        ∀ w, (initLeafInfos spec.numLeaves spec.leafRanks)[k]? = some w → w.lo ≤ w.hi := by
      intro k hk w hw
      simp only [initLeafInfos, List.length_map, List.length_range] at hk
      simp only [initLeafInfos, List.getElem?_map, List.getElem?_range hk, Option.map_some', Option.some.injEq] at hw
      subst hw; exact Nat.le_refl k
    have hInitAgree : ∀ {α : Type} (op : α → α → α) (xs : Nat → α),
        (initLeafVals spec.numLeaves xs).length = (initLeafInfos spec.numLeaves spec.leafRanks).length ∧
        ∀ k, k < (initLeafInfos spec.numLeaves spec.leafRanks).length →
          (initLeafVals spec.numLeaves xs)[k]? =
          ((initLeafInfos spec.numLeaves spec.leafRanks)[k]?).map (fun w => rangeProd op xs w.lo (w.hi - w.lo)) := by
      intro α op xs
      refine ⟨by simp [initLeafVals, initLeafInfos], ?_⟩
      intro k hk
      simp only [initLeafInfos, List.length_map, List.length_range] at hk
      simp only [initLeafVals, initLeafInfos, List.getElem?_map, List.getElem?_range hk, Option.map_some', Nat.sub_self, rangeProd]
    have hAcycAux := evalGateInfosAux_sound (fun (a _ : Unit) => a) (fun _ _ _ => rfl)
      (fun _ => ()) spec.numRanks
      (initLeafInfos spec.numLeaves spec.leafRanks) (initLeafVals spec.numLeaves (fun _ => ()))
      circ.gates infos (hInitAgree (fun (a _ : Unit) => a) (fun _ => ())).1 hInitWf
      (hInitAgree (fun (a _ : Unit) => a) (fun _ => ())).2 hInfos
    have hAcyc : GatesAcyclic spec.numLeaves circ.gates := by
      simpa [hInitLen] using hAcycAux.1
    refine ⟨hL, hTpos, hRpos, hOlen, hAcyc,
      ⟨infos, rfl, hDepth, ?_, ?_, hCostEq, hCostLe⟩, ?_⟩
    · intro u hu
      exact of_decide_eq_true (allNat_sound (spec.numLeaves + circ.gates.length) _ hFan u hu)
    · intro t ht
      exact of_decide_eq_true (allNat_sound circ.gates.length _ hLive t ht)
    · intro α op hassoc xs k hk
      dsimp only
      have hSound := evalGateInfosAux_sound op hassoc xs spec.numRanks
        (initLeafInfos spec.numLeaves spec.leafRanks) (initLeafVals spec.numLeaves xs)
        circ.gates infos (hInitAgree op xs).1 hInitWf (hInitAgree op xs).2 hInfos
      rcases hSound with ⟨_, _, _, finalVals, hveval, _, hvagree⟩
      unfold checkOutputs at hOut
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hOut
      have hk_out : k < circ.outputWires.length := by omega
      have hwo : circ.outputWires[k]? = some (circ.outputWires[k]'hk_out) :=
        List.getElem?_eq_getElem hk_out
      have htg : spec.targets[k]? = some (spec.targets[k]'hk) :=
        List.getElem?_eq_getElem hk
      have hpair_mem : (circ.outputWires[k]'hk_out, spec.targets[k]'hk) ∈
          circ.outputWires.zip spec.targets :=
        mem_zip_of_getElem? circ.outputWires spec.targets k _ _ hwo htg
      have hchk := hOut.2 _ hpair_mem
      cases hw_info : infos[circ.outputWires[k]'hk_out]? with
      | none => simp [hw_info] at hchk
      | some wi =>
        simp only [hw_info, Bool.and_eq_true, beq_iff_eq] at hchk
        have hw_lt : circ.outputWires[k]'hk_out < infos.length := by
          cases Nat.lt_or_ge (circ.outputWires[k]'hk_out) infos.length with
          | inl h => exact h
          | inr hge => rw [List.getElem?_eq_none hge] at hw_info; contradiction
        have hval_w : finalVals[circ.outputWires[k]'hk_out]? = some (rangeProd op xs wi.lo (wi.hi - wi.lo)) := by
          rw [hvagree _ hw_lt, hw_info]; rfl
        simp only [evalPrefixOutput, hveval, hwo, hval_w, hchk.1.1, hchk.1.2]

-- ============================================================================
-- Kernel-verified positive & negative smoke checks (pure `by decide`)
-- ============================================================================

/-- 4-leaf full non-commutative prefix scan `[0,0], [0,1], [0,2], [0,3]` with `D_max = 2, F_max = 2, M_max = 4`. -/
private def exPrefixSpec : NonCommPrefixSpec :=
  { numLeaves := 4
    targets := [
      { lo := 0, hi := 0, reqRank := none },
      { lo := 0, hi := 1, reqRank := none },
      { lo := 0, hi := 2, reqRank := none },
      { lo := 0, hi := 3, reqRank := none }
    ]
    maxDepth := 2
    maxFanout := 2
    maxLiveBuffers := 4
    numRanks := 1
    leafRanks := [0, 0, 0, 0]
    gateWeight := 1
    commWeight := 0
    maxCost := 8 }

/-- Kogge-Stone style depth-2 circuit: 5 internal gates
    w4=[0,1], w5=[1,2], w6=[2,3], w7=[0,2]=w4⊗2? Wait: w7=[0,1]⊗[2,2]=w4⊗2, w8=w4⊗w6=[0,3].
    (Here redundant w5=[1,2] makes 5 gates; Sklansky uses 4 gates!). -/
private def exPrefixBaseline : PrefixCircuit :=
  { gates := [
      { left := 0, right := 1, rank := 0 },  -- w4 = [0,1], d=1
      { left := 1, right := 2, rank := 0 },  -- w5 = [1,2], d=1
      { left := 2, right := 3, rank := 0 },  -- w6 = [2,3], d=1
      { left := 0, right := 5, rank := 0 },  -- w7 = [0,2], d=2
      { left := 4, right := 6, rank := 0 }   -- w8 = [0,3], d=2
    ]
    outputWires := [0, 4, 7, 8] }

/-- Sklansky depth-2 circuit: 4 internal gates. -/
private def exPrefixOpt : PrefixCircuit :=
  { gates := [
      { left := 0, right := 1, rank := 0 },  -- w4 = [0,1], d=1
      { left := 2, right := 3, rank := 0 },  -- w5 = [2,3], d=1
      { left := 4, right := 2, rank := 0 },  -- w6 = [0,2], d=2
      { left := 4, right := 5, rank := 0 }   -- w7 = [0,3], d=2
    ]
    outputWires := [0, 4, 6, 7] }

/-- Invalid circuit: reversed non-commutative operand order `(1, 0)` instead of `(0, 1)`. -/
private def exPrefixSwapped : PrefixCircuit :=
  { gates := [
      { left := 1, right := 0, rank := 0 },
      { left := 2, right := 3, rank := 0 },
      { left := 4, right := 2, rank := 0 },
      { left := 4, right := 5, rank := 0 }
    ]
    outputWires := [0, 4, 6, 7] }

/-- Invalid circuit: ripple chain exceeds `maxDepth = 2` (depth 3). -/
private def exPrefixTooDeep : PrefixCircuit :=
  { gates := [
      { left := 0, right := 1, rank := 0 },  -- w4 = [0,1], d=1
      { left := 4, right := 2, rank := 0 },  -- w5 = [0,2], d=2
      { left := 5, right := 3, rank := 0 }   -- w6 = [0,3], d=3 > 2
    ]
    outputWires := [0, 4, 5, 6] }

theorem ex_prefix_baseline_verified : checkNonCommPrefix exPrefixSpec exPrefixBaseline 5 = true := by decide
theorem ex_prefix_opt_verified : checkNonCommPrefix exPrefixSpec exPrefixOpt 4 = true := by decide
theorem ex_prefix_swapped_rejected : checkNonCommPrefix exPrefixSpec exPrefixSwapped 4 = false := by decide
theorem ex_prefix_toodeep_rejected : checkNonCommPrefix exPrefixSpec exPrefixTooDeep 3 = false := by decide

end RaceToZero.Families.NonCommPrefixCircuit
