-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 4: Graph & Dynamic Programming Certificates (`GraphDP`)

General formal checker for graph shortest-path primal-dual certificates
(`G01`–`G08`, `CL01`) and edit-distance DP/script certificates (`CL19`, `L01`–`L04`,
`S01`–`S06`) in pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`,
ZERO `native_decide`, ZERO custom axioms).
-/

namespace RaceToZero.Families.GraphDP

-- ============================================================================
-- Part A: Primal-Dual Shortest-Path Certificate (`G02` / `CL01`)
-- ============================================================================

structure Edge where
  src : Nat
  dst : Nat
  weight : Nat
  deriving Repr, BEq, DecidableEq

/-- Valid directed path in `edges` with exact nonnegative total weight. -/
inductive ValidPath (edges : List Edge) : Nat → Nat → List Nat → Nat → Prop where
  | single (v : Nat) : ValidPath edges v v [v] 0
  | step {u v t : Nat} {w rw : Nat} {rest : List Nat} :
      Edge.mk u v w ∈ edges →
      ValidPath edges v t (v :: rest) rw →
      ValidPath edges u t (u :: v :: rest) (w + rw)

/-- Executable feasibility check for vertex potentials `pot : List Nat`:
    every edge `(u, v, w)` satisfies `pot[v] ≤ pot[u] + w`. -/
def checkFeasiblePotential (edges : List Edge) (pot : List Nat) : Bool :=
  edges.all (fun e =>
    match pot[e.src]?, pot[e.dst]? with
    | some pu, some pv => pv <= pu + e.weight
    | _, _ => false)

/-- Executable path verification returning `some totalWeight` iff `path` is a
    valid directed walk from `s` to `t` using edges in `edges`. -/
def checkPathWeight (edges : List Edge) : Nat → List Nat → Option Nat
  | t, [v] => if v == t then some 0 else none
  | t, u :: v :: rest =>
    match edges.find? (fun e => e.src == u && e.dst == v) with
    | none => none
    | some e =>
      match checkPathWeight edges t (v :: rest) with
      | none => none
      | some rw => some (e.weight + rw)
  | _, [] => none

/-- Full executable shortest-path optimality checker (primal path + dual potential):
    checks `path` starts at `s`, ends at `t`, has exact weight `wStar`, `pot` is
    feasible on all edges, `pot[s] = 0`, and `pot[t] = wStar`. -/
def checkShortestPathCert
    (edges : List Edge) (s t : Nat)
    (path : List Nat) (pot : List Nat) (wStar : Nat) : Bool :=
  match path, pot[s]?, pot[t]? with
  | u :: _, some ps, some pt =>
    (u == s) &&
    (ps == 0) &&
    (pt == wStar) &&
    checkFeasiblePotential edges pot &&
    (checkPathWeight edges t path == some wStar)
  | _, _, _ => false

theorem checkPathWeight_sound (edges : List Edge) (t : Nat) (path : List Nat) (w : Nat) :
    ∀ u, path.head? = some u → checkPathWeight edges t path = some w →
      ValidPath edges u t path w := by
  induction path generalizing w with
  | nil =>
    intro u h _; cases h
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro u hu hchk
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      simp only [checkPathWeight] at hchk
      cases h : (a == t)
      · rw [h] at hchk; cases hchk
      · rw [h] at hchk
        have hat : a = t := eq_of_beq h
        subst hat
        simp only [↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        exact ValidPath.single a
    | cons b tail =>
      intro u hu hchk
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      simp only [checkPathWeight] at hchk
      cases hfind : edges.find? (fun e => e.src == a && e.dst == b) with
      | none => rw [hfind] at hchk; cases hchk
      | some e =>
        rw [hfind] at hchk
        have he_mem : e ∈ edges := List.mem_of_find?_eq_some hfind
        have he_pred : (e.src == a && e.dst == b) = true :=
          List.find?_some (p := fun (e : Edge) => e.src == a && e.dst == b) hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        rcases he_pred with ⟨hsrc, hdst⟩
        cases hsub : checkPathWeight edges t (b :: tail) with
        | none => rw [hsub] at hchk; cases hchk
        | some rw_val =>
          rw [hsub, Option.some.injEq] at hchk
          subst hchk
          have hrest := ih rw_val b rfl hsub
          have he_eq : Edge.mk a b e.weight = e := by
            cases e; simp only at hsrc hdst; subst hsrc; subst hdst; rfl
          rw [← he_eq] at he_mem
          exact ValidPath.step he_mem hrest

theorem feasiblePotential_lower_bound (edges : List Edge) (pot : List Nat)
    (hpot : checkFeasiblePotential edges pot = true)
    (s t : Nat) (path : List Nat) (w : Nat)
    (hpath : ValidPath edges s t path w) :
    ∀ ps pt, pot[s]? = some ps → pot[t]? = some pt → pt ≤ ps + w := by
  induction hpath with
  | single v =>
    intro ps pt h1 h2
    rw [h1] at h2
    simp only [Option.some.injEq] at h2
    omega
  | @step u v t ew rw rest he _ ih =>
    intro pu pt hpu hpt
    simp only [checkFeasiblePotential, List.all_eq_true] at hpot
    have hedge := hpot (Edge.mk u v ew) he
    simp only at hedge
    rw [hpu] at hedge
    cases hpv : pot[v]? with
    | none => rw [hpv] at hedge; cases hedge
    | some pv =>
      rw [hpv] at hedge
      simp only [decide_eq_true_eq] at hedge
      have hih := ih pv pt hpv hpt
      omega

/-- **Master Soundness Theorem (`checkShortestPathCert_sound`)**:
    Acceptance proves `path` is a valid `s → t` directed path of weight `wStar`
    AND NO valid `s → t` directed path in `edges` has strictly smaller weight! -/
theorem checkShortestPathCert_sound
    (edges : List Edge) (s t : Nat)
    (path : List Nat) (pot : List Nat) (wStar : Nat)
    (h : checkShortestPathCert edges s t path pot wStar = true) :
    ValidPath edges s t path wStar ∧
    (∀ otherPath otherW, ValidPath edges s t otherPath otherW → wStar ≤ otherW) := by
  unfold checkShortestPathCert at h
  cases path with
  | nil => cases h
  | cons u rest =>
    cases hps : pot[s]? with
    | none => simp [hps] at h
    | some ps =>
      cases hpt : pot[t]? with
      | none => simp [hps, hpt] at h
      | some pt =>
        simp only [hps, hpt, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨hu, hps0⟩, hptw⟩, hpot⟩, hpw⟩
        subst hps0; subst hptw
        rw [hu] at *
        constructor
        · exact checkPathWeight_sound edges t (s :: rest) pt s rfl hpw
        · intro otherPath otherW hother
          have hlb := feasiblePotential_lower_bound edges pot hpot s t otherPath otherW hother 0 pt hps hpt
          omega

-- ============================================================================
-- Part B: Edit-Distance Script & Cost Checker (`CL19` / `L01`–`L04` / `S01`–`S06`)
-- ============================================================================

inductive EditOp where
  | matchChar
  | subChar (c : Nat)
  | insChar (c : Nat)
  | delChar
  deriving Repr, BEq, DecidableEq

def editOpCost : EditOp → Nat
  | .matchChar => 0
  | .subChar _ => 1
  | .insChar _ => 1
  | .delChar => 1

def scriptCost : List EditOp → Nat
  | [] => 0
  | op :: rest => editOpCost op + scriptCost rest

def applyEditScript : List EditOp → List Nat → Option (List Nat)
  | [], [] => some []
  | [], _ :: _ => none
  | .matchChar :: rest, a :: src =>
    (applyEditScript rest src).map (a :: ·)
  | .subChar c :: rest, _ :: src =>
    (applyEditScript rest src).map (c :: ·)
  | .insChar c :: rest, src =>
    (applyEditScript rest src).map (c :: ·)
  | .delChar :: rest, _ :: src =>
    applyEditScript rest src
  | _ :: _, [] => none

def checkEditScript (src tgt : List Nat) (script : List EditOp) (expectedCost : Nat) : Bool :=
  (applyEditScript script src == some tgt) && (scriptCost script == expectedCost)

theorem checkEditScript_sound (src tgt : List Nat) (script : List EditOp) (expectedCost : Nat)
    (h : checkEditScript src tgt script expectedCost = true) :
    applyEditScript script src = some tgt ∧ scriptCost script = expectedCost := by
  simp only [checkEditScript, Bool.and_eq_true, beq_iff_eq] at h
  exact h

end RaceToZero.Families.GraphDP
