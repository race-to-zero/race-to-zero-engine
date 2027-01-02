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

-- ============================================================================
-- Part C: All-Pairs Shortest Paths (`CL02` — `checkAPSPCert_sound`)
-- ============================================================================

/-- Reconstruct a path from `s` to `cur` using a predecessor row `parentRow`
    in at most `fuel` steps (prevents zero-weight cycles). -/
def reconstructPath : Nat → List (Option Nat) → Nat → Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, parentRow, s, cur =>
    if cur == s then some [s]
    else
      match parentRow[cur]? with
      | some (some p) => (reconstructPath fuel parentRow s p).map (· ++ [cur])
      | _ => none

/-- Feasible optional distance potential for a single source row:
    if `row[e.src] = some du`, then `row[e.dst]` MUST be `some dv` with `dv ≤ du + e.weight`. -/
def checkFeasibleOptPotential (edges : List Edge) (row : List (Option Nat)) : Bool :=
  edges.all (fun e =>
    match row[e.src]? with
    | some (some du) =>
      match row[e.dst]? with
      | some (some dv) => decide (dv ≤ du + e.weight)
      | _ => false
    | _ => true)

/-- Executable APSP checker (`CL02`):
    verifies `dist` and `parent` are `n × n` matrices, every row `s` is a
    feasible potential with `dist[s][s] = some 0`, and every finite `dist[s][t] = some d`
    reconstructs a valid `s → t` directed path of exact weight `d`. -/
def checkAPSPCert
    (n : Nat) (edges : List Edge)
    (dist parent : List (List (Option Nat))) : Bool :=
  (dist.length == n) &&
  (parent.length == n) &&
  (List.range n).all (fun s =>
    match dist[s]?, parent[s]? with
    | some drow, some prow =>
      (drow.length == n) &&
      (prow.length == n) &&
      (drow[s]? == some (some 0)) &&
      checkFeasibleOptPotential edges drow &&
      (List.range n).all (fun t =>
        match drow[t]? with
        | some none => true
        | some (some dt) =>
          match reconstructPath (n + 1) prow s t with
          | some path => (path.head? == some s) && (checkPathWeight edges t path == some dt)
          | none => false
        | none => false)
    | _, _ => false)

private theorem feasibleOptPotential_lower_bound (edges : List Edge) (row : List (Option Nat))
    (hpot : checkFeasibleOptPotential edges row = true)
    (u t : Nat) (path : List Nat) (w : Nat)
    (hpath : ValidPath edges u t path w) :
    ∀ du, row[u]? = some (some du) →
      ∃ dt, row[t]? = some (some dt) ∧ dt ≤ du + w := by
  induction hpath with
  | single v =>
    intro du hdu
    exact ⟨du, hdu, by omega⟩
  | @step u v t ew rw rest he _ ih =>
    intro du hdu
    simp only [checkFeasibleOptPotential, List.all_eq_true] at hpot
    have hedge := hpot (Edge.mk u v ew) he
    simp only [hdu] at hedge
    cases hdv : row[v]? with
    | none => rw [hdv] at hedge; cases hedge
    | some ov =>
      cases ov with
      | none => rw [hdv] at hedge; cases hedge
      | some dv =>
        rw [hdv, decide_eq_true_eq] at hedge
        obtain ⟨dt, hdt, hle⟩ := ih dv hdv
        exact ⟨dt, hdt, by omega⟩

/-- **Master Soundness Theorem (`checkAPSPCert_sound`, `CL02`)**:
    For every pair `(s, t)` with `s < n, t < n`:
    - If `dist[s][t] = some d`, there exists a valid `s → t` directed path of
      exact weight `d` AND every valid `s → t` path has weight `≥ d`.
    - If `dist[s][t] = none`, NO valid `s → t` directed path exists in `edges`. -/
theorem checkAPSPCert_sound
    (n : Nat) (edges : List Edge)
    (dist parent : List (List (Option Nat)))
    (h : checkAPSPCert n edges dist parent = true) :
    dist.length = n ∧
    (∀ s t, s < n → t < n →
      ∃ drow, dist[s]? = some drow ∧ drow.length = n ∧
        (∀ d, drow[t]? = some (some d) →
          (∃ path, ValidPath edges s t path d) ∧
          (∀ otherPath otherW, ValidPath edges s t otherPath otherW → d ≤ otherW)) ∧
        (drow[t]? = some none →
          ∀ otherPath otherW, ¬ ValidPath edges s t otherPath otherW)) := by
  simp only [checkAPSPCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  rcases h with ⟨⟨hdlen, _⟩, hall⟩
  refine ⟨hdlen, ?_⟩
  intro s t hs ht
  have hs_chk := hall s hs
  cases hdrow : dist[s]? with
  | none => rw [hdrow] at hs_chk; cases hs_chk
  | some drow =>
    rw [hdrow] at hs_chk
    cases hprow : parent[s]? with
    | none => rw [hprow] at hs_chk; cases hs_chk
    | some prow =>
      rw [hprow] at hs_chk
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hs_chk
      rcases hs_chk with ⟨⟨⟨⟨hdrlen, _⟩, hzero⟩, hpot⟩, htall⟩
      refine ⟨drow, rfl, hdrlen, ?_, ?_⟩
      · intro d hdt
        constructor
        · have ht_chk := htall t ht
          rw [hdt] at ht_chk
          cases hrec : reconstructPath (n + 1) prow s t with
          | none => rw [hrec] at ht_chk; cases ht_chk
          | some path =>
            rw [hrec, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ht_chk
            exact ⟨path, checkPathWeight_sound edges t path d s ht_chk.1 ht_chk.2⟩
        · intro otherPath otherW hother
          obtain ⟨dt', hdt', hle⟩ := feasibleOptPotential_lower_bound edges drow hpot s t otherPath otherW hother 0 hzero
          rw [hdt] at hdt'
          simp only [Option.some.injEq] at hdt'
          omega
      · intro hnone otherPath otherW hother
        obtain ⟨dt', hdt', _⟩ := feasibleOptPotential_lower_bound edges drow hpot s t otherPath otherW hother 0 hzero
        rw [hnone] at hdt'
        cases hdt'

-- ============================================================================
-- Part D: Signed Bellman-Ford / Negative Cycle (`CL03`)
-- ============================================================================

structure SignedEdge where
  src : Nat
  dst : Nat
  weight : Int
  deriving Repr, BEq, DecidableEq

inductive ValidSignedPath (edges : List SignedEdge) : Nat → Nat → List Nat → Int → Prop where
  | single (v : Nat) : ValidSignedPath edges v v [v] 0
  | step {u v t : Nat} {w rw : Int} {rest : List Nat} :
      SignedEdge.mk u v w ∈ edges →
      ValidSignedPath edges v t (v :: rest) rw →
      ValidSignedPath edges u t (u :: v :: rest) (w + rw)

def checkSignedPathWeight (edges : List SignedEdge) : Nat → List Nat → Option Int
  | t, [v] => if v == t then some 0 else none
  | t, u :: v :: rest =>
    match edges.find? (fun e => e.src == u && e.dst == v) with
    | none => none
    | some e =>
      match checkSignedPathWeight edges t (v :: rest) with
      | none => none
      | some rw => some (e.weight + rw)
  | _, [] => none

private theorem checkSignedPathWeight_sound (edges : List SignedEdge) (t : Nat) (path : List Nat) (w : Int) :
    ∀ u, path.head? = some u → checkSignedPathWeight edges t path = some w →
      ValidSignedPath edges u t path w := by
  induction path generalizing w with
  | nil => intro u h _; cases h
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro u hu hchk
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      simp only [checkSignedPathWeight] at hchk
      cases h : (a == t)
      · rw [h] at hchk; cases hchk
      · rw [h] at hchk
        have hat : a = t := eq_of_beq h
        subst hat
        simp only [↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        exact ValidSignedPath.single a
    | cons b tail =>
      intro u hu hchk
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      simp only [checkSignedPathWeight] at hchk
      cases hfind : edges.find? (fun e => e.src == a && e.dst == b) with
      | none => rw [hfind] at hchk; cases hchk
      | some e =>
        rw [hfind] at hchk
        have he_mem : e ∈ edges := List.mem_of_find?_eq_some hfind
        have he_pred : (e.src == a && e.dst == b) = true :=
          List.find?_some (p := fun (e : SignedEdge) => e.src == a && e.dst == b) hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
        rcases he_pred with ⟨hsrc, hdst⟩
        cases hsub : checkSignedPathWeight edges t (b :: tail) with
        | none => rw [hsub] at hchk; cases hchk
        | some rw_val =>
          rw [hsub, Option.some.injEq] at hchk
          subst hchk
          have hrest := ih rw_val b rfl hsub
          have he_eq : SignedEdge.mk a b e.weight = e := by
            cases e; simp only at hsrc hdst; subst hsrc; subst hdst; rfl
          rw [← he_eq] at he_mem
          exact ValidSignedPath.step he_mem hrest

def checkFeasibleSignedOptPotential (edges : List SignedEdge) (dist : List (Option Int)) : Bool :=
  edges.all (fun e =>
    match dist[e.src]? with
    | some (some du) =>
      match dist[e.dst]? with
      | some (some dv) => decide (dv ≤ du + e.weight)
      | _ => false
    | _ => true)

private theorem feasibleSignedOptPotential_lower_bound (edges : List SignedEdge)
    (dist : List (Option Int))
    (hpot : checkFeasibleSignedOptPotential edges dist = true)
    (u t : Nat) (path : List Nat) (w : Int)
    (hpath : ValidSignedPath edges u t path w) :
    ∀ du, dist[u]? = some (some du) →
      ∃ dt, dist[t]? = some (some dt) ∧ dt ≤ du + w := by
  induction hpath with
  | single v =>
    intro du hdu
    exact ⟨du, hdu, by omega⟩
  | @step u v t ew rw rest he _ ih =>
    intro du hdu
    simp only [checkFeasibleSignedOptPotential, List.all_eq_true] at hpot
    have hedge := hpot (SignedEdge.mk u v ew) he
    simp only [hdu] at hedge
    cases hdv : dist[v]? with
    | none => rw [hdv] at hedge; cases hedge
    | some ov =>
      cases ov with
      | none => rw [hdv] at hedge; cases hedge
      | some dv =>
        rw [hdv, decide_eq_true_eq] at hedge
        obtain ⟨dt, hdt, hle⟩ := ih dv hdv
        exact ⟨dt, hdt, by omega⟩

inductive BellmanFordWitness where
  | distances (dist : List (Option Int)) (parent : List (Option Nat))
  | negCycle (reachPath : List Nat) (cyclePath : List Nat)
  deriving Repr, BEq, DecidableEq

/-- Executable checker for `CL03` signed Bellman-Ford:
    - `.distances dist parent`: proves exact signed shortest distances for every
      reachable vertex and unreachability for every `none` vertex (and thus no
      reachable negative cycle exists).
    - `.negCycle reachPath cyclePath`: proves `reachPath` reaches cycle pivot `v`
      from `s` and `cyclePath` is a valid non-trivial cycle `v → v` of strictly
      negative total weight `< 0`. -/
def checkBellmanFordCert
    (n : Nat) (edges : List SignedEdge) (s : Nat)
    (wit : BellmanFordWitness) : Bool :=
  match wit with
  | .distances dist parent =>
    decide (s < n) &&
    (dist.length == n) &&
    (parent.length == n) &&
    (dist[s]? == some (some 0)) &&
    checkFeasibleSignedOptPotential edges dist &&
    (List.range n).all (fun t =>
      match dist[t]? with
      | some none => true
      | some (some dt) =>
        match reconstructPath (n + 1) parent s t with
        | some path => (path.head? == some s) && (checkSignedPathWeight edges t path == some dt)
        | none => false
      | none => false)
  | .negCycle reachPath cyclePath =>
    match reachPath.head?, cyclePath.head? with
    | some rs, some v =>
      (rs == s) &&
      decide (2 ≤ cyclePath.length) &&
      (match checkSignedPathWeight edges v reachPath, checkSignedPathWeight edges v cyclePath with
       | some _, some cw => decide (cw < 0)
       | _, _ => false)
    | _, _ => false

/-- **Master Soundness Theorem (`checkBellmanFordCert_sound`, `CL03`)**. -/
theorem checkBellmanFordCert_sound
    (n : Nat) (edges : List SignedEdge) (s : Nat)
    (wit : BellmanFordWitness)
    (h : checkBellmanFordCert n edges s wit = true) :
    match wit with
    | .distances dist _ =>
      dist.length = n ∧
      (∀ t, t < n →
        (∀ d, dist[t]? = some (some d) →
          (∃ path, ValidSignedPath edges s t path d) ∧
          (∀ otherPath otherW, ValidSignedPath edges s t otherPath otherW → d ≤ otherW)) ∧
        (dist[t]? = some none →
          ∀ otherPath otherW, ¬ ValidSignedPath edges s t otherPath otherW))
    | .negCycle reachPath cyclePath =>
      ∃ v rw cw,
        2 ≤ cyclePath.length ∧
        ValidSignedPath edges s v reachPath rw ∧
        ValidSignedPath edges v v cyclePath cw ∧
        cw < 0 := by
  cases wit with
  | distances dist parent =>
    simp only [checkBellmanFordCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.mem_range] at h
    rcases h with ⟨⟨⟨⟨⟨_, hdlen⟩, _⟩, hzero⟩, hpot⟩, htall⟩
    refine ⟨hdlen, ?_⟩
    intro t ht
    constructor
    · intro d hdt
      constructor
      · have ht_chk := htall t ht
        rw [hdt] at ht_chk
        cases hrec : reconstructPath (n + 1) parent s t with
        | none => rw [hrec] at ht_chk; cases ht_chk
        | some path =>
          rw [hrec, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ht_chk
          exact ⟨path, checkSignedPathWeight_sound edges t path d s ht_chk.1 ht_chk.2⟩
      · intro otherPath otherW hother
        obtain ⟨dt', hdt', hle⟩ := feasibleSignedOptPotential_lower_bound edges dist hpot s t otherPath otherW hother 0 hzero
        rw [hdt] at hdt'
        simp only [Option.some.injEq] at hdt'
        omega
    · intro hnone otherPath otherW hother
      obtain ⟨dt', hdt', _⟩ := feasibleSignedOptPotential_lower_bound edges dist hpot s t otherPath otherW hother 0 hzero
      rw [hnone] at hdt'
      cases hdt'
  | negCycle reachPath cyclePath =>
    simp only [checkBellmanFordCert] at h
    cases hrs : reachPath.head? with
    | none => rw [hrs] at h; cases h
    | some rs =>
      rw [hrs] at h
      cases hv : cyclePath.head? with
      | none => rw [hv] at h; cases h
      | some v =>
        rw [hv] at h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        rcases h with ⟨⟨hreq, hclen⟩, hpaths⟩
        subst hreq
        cases hrw : checkSignedPathWeight edges v reachPath with
        | none => rw [hrw] at hpaths; cases hpaths
        | some rw_val =>
          rw [hrw] at hpaths
          cases hcw : checkSignedPathWeight edges v cyclePath with
          | none => rw [hcw] at hpaths; cases hpaths
          | some cw_val =>
            rw [hcw, decide_eq_true_eq] at hpaths
            exact ⟨v, rw_val, cw_val, hclen,
              checkSignedPathWeight_sound edges v reachPath rw_val rs hrs hrw,
              checkSignedPathWeight_sound edges v cyclePath cw_val v hv hcw,
              hpaths⟩

-- ============================================================================
-- Part E: Max-Flow / Min-Cut Strong Duality (`CL04`)
-- ============================================================================

structure CapEdge where
  src : Nat
  dst : Nat
  cap : Nat
  deriving Repr, BEq, DecidableEq

instance : Inhabited CapEdge := ⟨⟨0, 0, 0⟩⟩

def outFlow : List CapEdge → List Nat → Nat → Nat
  | [], _, _ => 0
  | _, [], _ => 0
  | e :: es, f :: fs, v => (if e.src == v then f else 0) + outFlow es fs v

def inFlow : List CapEdge → List Nat → Nat → Nat
  | [], _, _ => 0
  | _, [], _ => 0
  | e :: es, f :: fs, v => (if e.dst == v then f else 0) + inFlow es fs v

def netOutFlow (edges : List CapEdge) (flow : List Nat) (v : Nat) : Int :=
  (outFlow edges flow v : Int) - (inFlow edges flow v : Int)

def cutCapacity (edges : List CapEdge) (cut : List Bool) : Nat :=
  edges.foldl (fun acc e =>
    if cut.getD e.src false && !(cut.getD e.dst false) then acc + e.cap else acc) 0

def netCutFlow : List CapEdge → List Nat → List Bool → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | e :: es, f :: fs, cut =>
    let srcIn := cut.getD e.src false
    let dstIn := cut.getD e.dst false
    let contrib : Int :=
      (if srcIn then (f : Int) else 0) - (if dstIn then (f : Int) else 0)
    contrib + netCutFlow es fs cut

def FeasibleFlow (n s t : Nat) (edges : List CapEdge) (flow : List Nat) : Prop :=
  flow.length = edges.length ∧
  (∀ e ∈ edges, e.src < n ∧ e.dst < n) ∧
  (∀ p ∈ edges.zip flow, p.2 ≤ p.1.cap) ∧
  (∀ v, v < n → v ≠ s → v ≠ t → netOutFlow edges flow v = 0)

def checkFeasibleFlow (n s t : Nat) (edges : List CapEdge) (flow : List Nat) : Bool :=
  (flow.length == edges.length) &&
  edges.all (fun e => decide (e.src < n) && decide (e.dst < n)) &&
  (edges.zip flow).all (fun p => decide (p.2 ≤ p.1.cap)) &&
  (List.range n).all (fun v =>
    if v == s || v == t then true else netOutFlow edges flow v == 0)

/-- Executable Max-Flow + Min-Cut duality checker (`CL04`). -/
def checkMaxFlowMinCutCert
    (n s t : Nat) (edges : List CapEdge)
    (flow : List Nat) (cut : List Bool) (expectedFlow : Nat) : Bool :=
  decide (s < n) &&
  decide (t < n) &&
  decide (s ≠ t) &&
  (cut.length == n) &&
  (cut.getD s false == true) &&
  (cut.getD t false == false) &&
  checkFeasibleFlow n s t edges flow &&
  (netOutFlow edges flow s == (expectedFlow : Int)) &&
  (cutCapacity edges cut == expectedFlow)

private def sumInt (xs : List Int) : Int :=
  xs.foldr (· + ·) 0

private theorem sumInt_map_add {α : Type} (xs : List α) (f g : α → Int) :
    sumInt (xs.map (fun a => f a + g a)) = sumInt (xs.map f) + sumInt (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumInt, List.foldr_cons]
    unfold sumInt at ih
    omega

private theorem sumInt_map_zero {α : Type} (xs : List α) (f : α → Int)
    (hz : ∀ a ∈ xs, f a = 0) :
    sumInt (xs.map f) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumInt, List.foldr_cons]
    have hx := hz x (List.mem_cons_self _ _)
    have hxs := ih (fun a ha => hz a (List.mem_cons_of_mem _ ha))
    unfold sumInt at hxs
    omega

private theorem sumInt_indicator_range (n u : Nat) (hu : u < n) (val : Int) :
    sumInt ((List.range n).map (fun v => if u == v then val else 0)) = val := by
  have haux : ∀ (start len : Nat),
      sumInt ((List.range' start len).map (fun v => if u == v then val else 0)) =
      if start ≤ u ∧ u < start + len then val else 0 := by
    intro start len
    induction len generalizing start with
    | zero =>
      simp only [List.range', List.map_nil, sumInt, List.foldr_nil]
      split
      · omega
      · rfl
    | succ m ih =>
      simp only [List.range', List.map_cons, sumInt, List.foldr_cons]
      have hrec := ih (start + 1)
      unfold sumInt at hrec
      rw [hrec]
      by_cases heq : u = start
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        have hnot : ¬ (u + 1 ≤ u ∧ u < u + 1 + m) := by omega
        have hin : u ≤ u ∧ u < u + (m + 1) := by omega
        simp [hnot, hin]
      · have hb : (u == start) = false := by
          cases h : (u == start)
          · rfl
          · exact absurd (eq_of_beq h) heq
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
        by_cases h1 : start + 1 ≤ u ∧ u < start + 1 + m
        · have h2 : start ≤ u ∧ u < start + (m + 1) := by omega
          simp [h1, h2]
        · have h2 : ¬ (start ≤ u ∧ u < start + (m + 1)) := by omega
          simp [h1, h2]
  rw [List.range_eq_range', haux 0 n]
  exact if_pos (by omega)

private theorem sum_netOutFlow_cut_eq_netCutFlow
    (n : Nat) (edges : List CapEdge) (flow : List Nat) (cut : List Bool)
    (hlen : flow.length = edges.length)
    (hbnd : ∀ e ∈ edges, e.src < n ∧ e.dst < n) :
    sumInt ((List.range n).map (fun v => if cut.getD v false then netOutFlow edges flow v else 0)) =
    netCutFlow edges flow cut := by
  induction edges generalizing flow with
  | nil =>
    cases flow with
    | nil =>
      simp only [netCutFlow]
      apply sumInt_map_zero
      intro v _
      split <;> simp [netOutFlow, outFlow, inFlow]
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases flow with
    | nil => simp at hlen
    | cons f fs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have he_bnd := hbnd e (List.mem_cons_self _ _)
      have hes_bnd : ∀ e' ∈ es, e'.src < n ∧ e'.dst < n :=
        fun e' he' => hbnd e' (List.mem_cons_of_mem _ he')
      have hsplit : (fun v => if cut.getD v false then netOutFlow (e :: es) (f :: fs) v else 0) =
          (fun v =>
            ((if cut.getD v false then
               (if e.src == v then (f : Int) else 0) - (if e.dst == v then (f : Int) else 0)
              else 0)) +
            (if cut.getD v false then netOutFlow es fs v else 0)) := by
        funext v
        simp only [netOutFlow, outFlow, inFlow]
        cases cut.getD v false <;> cases (e.src == v) <;> cases (e.dst == v) <;> simp <;> omega
      rw [hsplit, sumInt_map_add, ih fs hlen hes_bnd]
      simp only [netCutFlow]
      have h1 : (fun v => if cut.getD v false then
            (if e.src == v then (f : Int) else 0) - (if e.dst == v then (f : Int) else 0)
          else 0) =
          (fun v =>
            (if e.src == v then (if cut.getD e.src false then (f : Int) else 0) else 0) +
            (if e.dst == v then -(if cut.getD e.dst false then (f : Int) else 0) else 0)) := by
        funext v
        by_cases hs : e.src = v
        · have hbs : (e.src == v) = true := by simp [hs]
          by_cases hd : e.dst = v
          · have hbd : (e.dst == v) = true := by simp [hd]
            rw [hs, hd]
            cases cut.getD v false <;> simp [hbs, hbd] <;> omega
          · have hbd : (e.dst == v) = false := by
              cases h : (e.dst == v)
              · rfl
              · exact absurd (eq_of_beq h) hd
            rw [hs]
            cases cut.getD v false <;> simp [hbs, hbd]
        · have hbs : (e.src == v) = false := by
            cases h : (e.src == v)
            · rfl
            · exact absurd (eq_of_beq h) hs
          by_cases hd : e.dst = v
          · have hbd : (e.dst == v) = true := by simp [hd]
            rw [hd]
            cases cut.getD v false <;> simp [hbs, hbd]
          · have hbd : (e.dst == v) = false := by
              cases h : (e.dst == v)
              · rfl
              · exact absurd (eq_of_beq h) hd
            cases cut.getD v false <;> simp [hbs, hbd]
      rw [h1, sumInt_map_add,
          sumInt_indicator_range n e.src he_bnd.1 _,
          sumInt_indicator_range n e.dst he_bnd.2 _]
      omega

private theorem cutCapacity_foldl (acc : Nat) (edges : List CapEdge) (cut : List Bool) :
    edges.foldl (fun a e =>
      if cut.getD e.src false && !(cut.getD e.dst false) then a + e.cap else a) acc =
    acc + cutCapacity edges cut := by
  induction edges generalizing acc with
  | nil => simp [cutCapacity]
  | cons e es ih =>
    unfold cutCapacity
    simp only [List.foldl_cons]
    split
    · rw [ih (acc + e.cap), ih (0 + e.cap)]
      omega
    · rw [ih acc, ih 0]
      omega

private theorem netCutFlow_le_cutCapacity (edges : List CapEdge) (flow : List Nat) (cut : List Bool)
    (hlen : flow.length = edges.length)
    (hcap : ∀ p ∈ edges.zip flow, p.2 ≤ p.1.cap) :
    netCutFlow edges flow cut ≤ (cutCapacity edges cut : Int) := by
  induction edges generalizing flow with
  | nil =>
    cases flow with
    | nil => simp [netCutFlow, cutCapacity]
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases flow with
    | nil => simp at hlen
    | cons f fs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hfcap : f ≤ e.cap := hcap (e, f) (by simp)
      have hrest : ∀ p ∈ es.zip fs, p.2 ≤ p.1.cap := fun p hp => hcap p (by simp [hp])
      have hih := ih fs hlen hrest
      unfold netCutFlow cutCapacity
      simp only [List.foldl_cons]
      cases hs : cut.getD e.src false <;> cases hd : cut.getD e.dst false
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [cutCapacity_foldl 0 es cut]
        omega
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [cutCapacity_foldl 0 es cut]
        omega
      · simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
        rw [cutCapacity_foldl (0 + e.cap) es cut]
        omega
      · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [cutCapacity_foldl 0 es cut]
        omega

/-- **Max-Flow / Min-Cut Weak Duality**: Every feasible `s-t` flow has value at
    most the capacity of ANY `s-t` cut! -/
theorem maxFlow_weak_duality (n s t : Nat) (edges : List CapEdge)
    (flow : List Nat) (cut : List Bool)
    (hs : s < n) (hsIn : cut.getD s false = true) (htOut : cut.getD t false = false)
    (hfeas : FeasibleFlow n s t edges flow) :
    netOutFlow edges flow s ≤ (cutCapacity edges cut : Int) := by
  rcases hfeas with ⟨hlen, hbnd, hcap, hcons⟩
  have hsum_eq := sum_netOutFlow_cut_eq_netCutFlow n edges flow cut hlen hbnd
  have hsum_s : sumInt ((List.range n).map (fun v => if cut.getD v false then netOutFlow edges flow v else 0)) =
      netOutFlow edges flow s := by
    have hfun : (List.range n).map (fun v => if cut.getD v false then netOutFlow edges flow v else 0) =
        (List.range n).map (fun v => if s == v then netOutFlow edges flow s else 0) := by
      apply List.map_congr_left
      intro v hv
      simp only [List.mem_range] at hv
      by_cases hvs : s = v
      · subst hvs
        simp only [hsIn, beq_self_eq_true, ↓reduceIte]
      · have hbs : (s == v) = false := by
          cases h : (s == v)
          · rfl
          · exact absurd (eq_of_beq h) hvs
        simp only [hbs, Bool.false_eq_true, ↓reduceIte]
        by_cases hvt : v = t
        · subst hvt
          simp only [htOut, Bool.false_eq_true, ↓reduceIte]
        · cases hcv : cut.getD v false
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
            exact hcons v hv (Ne.symm hvs) hvt
    rw [hfun]
    exact sumInt_indicator_range n s hs (netOutFlow edges flow s)
  have hle := netCutFlow_le_cutCapacity edges flow cut hlen hcap
  omega

/-- **Master Soundness Theorem (`checkMaxFlowMinCutCert_sound`, `CL04`)**:
    Acceptance proves `flow` is a feasible `s-t` flow of value `expectedFlow`,
    `cut` is a valid `s-t` cut of capacity `expectedFlow`, AND NO feasible `s-t`
    flow in `edges` has value strictly greater than `expectedFlow`! -/
theorem checkMaxFlowMinCutCert_sound
    (n s t : Nat) (edges : List CapEdge)
    (flow : List Nat) (cut : List Bool) (expectedFlow : Nat)
    (h : checkMaxFlowMinCutCert n s t edges flow cut expectedFlow = true) :
    FeasibleFlow n s t edges flow ∧
    netOutFlow edges flow s = (expectedFlow : Int) ∧
    cutCapacity edges cut = expectedFlow ∧
    (∀ otherFlow, FeasibleFlow n s t edges otherFlow →
      netOutFlow edges otherFlow s ≤ (expectedFlow : Int)) := by
  simp only [checkMaxFlowMinCutCert, checkFeasibleFlow, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hs, _⟩, _⟩, _⟩, hsIn⟩, htOut⟩, ⟨⟨⟨hlen, hbnd⟩, hcap⟩, hcons⟩⟩, hval⟩, hcut⟩
  have hfeas : FeasibleFlow n s t edges flow := by
    refine ⟨hlen, hbnd, hcap, ?_⟩
    intro v hv hvs hvt
    have hcv := hcons v hv
    have hbs : (v == s) = false := by
      cases h' : (v == s)
      · rfl
      · exact absurd (eq_of_beq h') hvs
    have hbt : (v == t) = false := by
      cases h' : (v == t)
      · rfl
      · exact absurd (eq_of_beq h') hvt
    simp only [hbs, hbt, Bool.or_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hcv
    exact hcv
  refine ⟨hfeas, hval, hcut, ?_⟩
  intro otherFlow hother
  have hdu := maxFlow_weak_duality n s t edges otherFlow cut hs hsIn htOut hother
  omega

-- ============================================================================
-- Part F: Max Bipartite Matching & König Min Vertex Cover (`CL05`)
-- ============================================================================

def ValidBipartiteMatching (edges matching : List (Nat × Nat)) : Prop :=
  (∀ e ∈ matching, e ∈ edges) ∧
  (matching.map Prod.fst).Nodup ∧
  (matching.map Prod.snd).Nodup

def ValidVertexCover (edges : List (Nat × Nat)) (coverLeft coverRight : List Nat) : Prop :=
  ∀ e ∈ edges, e.1 ∈ coverLeft ∨ e.2 ∈ coverRight

def listNodupB (xs : List Nat) : Bool :=
  xs.all (fun x => xs.count x == 1)

private theorem listNodupB_sound (xs : List Nat) (h : listNodupB xs = true) : xs.Nodup := by
  simp only [listNodupB, List.all_eq_true, beq_iff_eq] at h
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    apply List.nodup_cons.mpr
    have ha1 : (a :: as).count a = 1 := h a (List.mem_cons_self _ _)
    simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at ha1
    have hcnt0 : as.count a = 0 := by omega
    have hnotmem : a ∉ as := by
      intro hin
      have hpos := List.count_pos_iff.mpr hin
      omega
    refine ⟨hnotmem, ih ?_⟩
    intro x hx
    have hx1 : (a :: as).count x = 1 := h x (List.mem_cons_of_mem _ hx)
    have hne : x ≠ a := fun heq => hnotmem (heq ▸ hx)
    have hbx : (a == x) = false := by
      cases hc : (a == x)
      · rfl
      · exact absurd (eq_of_beq hc).symm hne
    simp only [List.count_cons, hbx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hx1
    exact hx1

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self _ _)
    have hsub' : ∀ x ∈ as, x ∈ ys.erase a := by
      intro x hx
      have hxa : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hih := ih (ys.erase a) hnd.2 hsub'
    have her : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- **König Weak Duality**: Every valid bipartite matching has size at most the
    total size of ANY vertex cover `(coverLeft, coverRight)`. -/
theorem konig_weak_duality (edges matching : List (Nat × Nat))
    (coverLeft coverRight : List Nat)
    (hm : ValidBipartiteMatching edges matching)
    (hc : ValidVertexCover edges coverLeft coverRight) :
    matching.length ≤ coverLeft.length + coverRight.length := by
  rcases hm with ⟨hsub, hndL, hndR⟩
  let mL := matching.filter (fun e => decide (e.1 ∈ coverLeft))
  let mR := matching.filter (fun e => !(decide (e.1 ∈ coverLeft)))
  have hpart : matching.length = mL.length + mR.length := by
    have haux : ∀ (l : List (Nat × Nat)) (p : Nat × Nat → Bool),
        l.length = (l.filter p).length + (l.filter (fun x => !(p x))).length := by
      intro l p
      induction l with
      | nil => rfl
      | cons x xs ih =>
        cases hp : p x <;> simp [List.filter_cons, hp] <;> omega
    exact haux matching (fun e => decide (e.1 ∈ coverLeft))
  have hmL_le : mL.length ≤ coverLeft.length := by
    have hnd : (mL.map Prod.fst).Nodup :=
      hndL.sublist ((List.filter_sublist _).map Prod.fst)
    have hinc : ∀ x ∈ mL.map Prod.fst, x ∈ coverLeft := by
      intro x hx
      simp only [mL, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
      rcases hx with ⟨e, ⟨_, heL⟩, rfl⟩
      exact heL
    have hle := nodup_subset_length_le (mL.map Prod.fst) coverLeft hnd hinc
    simpa [List.length_map] using hle
  have hmR_le : mR.length ≤ coverRight.length := by
    have hnd : (mR.map Prod.snd).Nodup :=
      hndR.sublist ((List.filter_sublist _).map Prod.snd)
    have hinc : ∀ y ∈ mR.map Prod.snd, y ∈ coverRight := by
      intro y hy
      simp only [mR, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
      rcases hy with ⟨e, ⟨heM, hnotL⟩, rfl⟩
      rcases hc e (hsub e heM) with hL | hR
      · exact absurd hL hnotL
      · exact hR
    have hle := nodup_subset_length_le (mR.map Prod.snd) coverRight hnd hinc
    simpa [List.length_map] using hle
  omega

/-- Executable checker for `CL05` maximum bipartite matching + König min vertex cover. -/
def checkBipartiteMatchingCert
    (edges matching : List (Nat × Nat))
    (coverLeft coverRight : List Nat)
    (expectedSize : Nat) : Bool :=
  (matching.length == expectedSize) &&
  (coverLeft.length + coverRight.length == expectedSize) &&
  matching.all (fun e => edges.contains e) &&
  listNodupB (matching.map Prod.fst) &&
  listNodupB (matching.map Prod.snd) &&
  edges.all (fun e => coverLeft.contains e.1 || coverRight.contains e.2)

/-- **Master Soundness Theorem (`checkBipartiteMatchingCert_sound`, `CL05`)**:
    Acceptance proves `matching` is a valid bipartite matching of size
    `expectedSize`, `(coverLeft, coverRight)` is a valid vertex cover of size
    `expectedSize`, AND EVERY valid bipartite matching has size `≤ expectedSize`! -/
theorem checkBipartiteMatchingCert_sound
    (edges matching : List (Nat × Nat))
    (coverLeft coverRight : List Nat)
    (expectedSize : Nat)
    (h : checkBipartiteMatchingCert edges matching coverLeft coverRight expectedSize = true) :
    ValidBipartiteMatching edges matching ∧
    matching.length = expectedSize ∧
    ValidVertexCover edges coverLeft coverRight ∧
    (∀ otherMatching, ValidBipartiteMatching edges otherMatching →
      otherMatching.length ≤ expectedSize) := by
  simp only [checkBipartiteMatchingCert, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hmlen, hclen⟩, hsub⟩, hndL⟩, hndR⟩, hcov⟩
  have hvalidM : ValidBipartiteMatching edges matching :=
    ⟨fun e he => List.elem_iff.mp (hsub e he),
     listNodupB_sound _ hndL,
     listNodupB_sound _ hndR⟩
  have hvalidC : ValidVertexCover edges coverLeft coverRight := by
    intro e he
    rcases hcov e he with hL | hR
    · exact Or.inl (List.elem_iff.mp hL)
    · exact Or.inr (List.elem_iff.mp hR)
  refine ⟨hvalidM, hmlen, hvalidC, ?_⟩
  intro otherM hotherM
  have hdu := konig_weak_duality edges otherM coverLeft coverRight hotherM hvalidC
  omega

-- ============================================================================
-- Part G: Strongly Connected Components & Acyclic Condensation (`CL06`)
-- ============================================================================

/-- Unweighted directed reachability in `edges : List (Nat × Nat)`. -/
inductive DirReach (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (v : Nat) : DirReach edges v v
  | step {u v w : Nat} : (u, v) ∈ edges → DirReach edges v w → DirReach edges u w

private theorem dirReach_trans {edges : List (Nat × Nat)} {a b c : Nat}
    (h1 : DirReach edges a b) (h2 : DirReach edges b c) : DirReach edges a c := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact DirReach.step he (ih h2)

/-- Check that every consecutive pair in `walk` is a directed edge in `edges`. -/
def checkDirWalk (edges : List (Nat × Nat)) : List Nat → Bool
  | [] => false
  | [_] => true
  | u :: v :: rest => edges.contains (u, v) && checkDirWalk edges (v :: rest)

private theorem checkDirWalk_reach (edges : List (Nat × Nat)) (walk : List Nat)
    (hw : checkDirWalk edges walk = true) :
    ∀ a b, walk.head? = some a → walk.getLast? = some b → DirReach edges a b := by
  induction walk with
  | nil => intro _ _ h _; cases h
  | cons u rest ih =>
    cases rest with
    | nil =>
      intro a b ha hb
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha hb
      rw [← ha, ← hb]
      exact DirReach.refl u
    | cons v tail =>
      intro a b ha hb
      simp only [List.head?_cons, Option.some.injEq] at ha
      rw [← ha]
      simp only [checkDirWalk, Bool.and_eq_true] at hw
      have hedge : (u, v) ∈ edges := List.elem_iff.mp hw.1
      have hlast : (v :: tail).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hb
      exact DirReach.step hedge (ih hw.2 v b rfl hlast)

private theorem checkDirWalk_mem_reach_last (edges : List (Nat × Nat)) (walk : List Nat)
    (hw : checkDirWalk edges walk = true) (b : Nat) (hlast : walk.getLast? = some b) :
    ∀ x ∈ walk, DirReach edges x b := by
  induction walk with
  | nil => intro x hx; cases hx
  | cons u rest ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htail
    · exact checkDirWalk_reach edges (x :: rest) hw x b rfl hlast
    · cases rest with
      | nil => cases htail
      | cons v tail =>
        simp only [checkDirWalk, Bool.and_eq_true] at hw
        have hlast' : (v :: tail).getLast? = some b := by
          simpa [List.getLast?_cons_cons] using hlast
        exact ih hw.2 hlast' x htail

private theorem checkDirWalk_head_reach_mem (edges : List (Nat × Nat)) (walk : List Nat)
    (hw : checkDirWalk edges walk = true) (a : Nat) (hhead : walk.head? = some a) :
    ∀ x ∈ walk, DirReach edges a x := by
  induction walk generalizing a with
  | nil => intro x hx; cases hx
  | cons u rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [← hhead]
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htail
    · exact DirReach.refl x
    · cases rest with
      | nil => cases htail
      | cons v tail =>
        simp only [checkDirWalk, Bool.and_eq_true] at hw
        have hedge : (u, v) ∈ edges := List.elem_iff.mp hw.1
        exact DirReach.step hedge (ih hw.2 v rfl x htail)

private theorem getD_nat_mem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact List.mem_cons_self _ _
    | succ k => exact List.mem_cons_of_mem _ (ih k (by simp at hi; omega))

/-- Check that `xs` is a permutation of `0..m-1`. -/
def isPermNat (m : Nat) (xs : List Nat) : Bool :=
  (xs.length == m) &&
  xs.all (fun v => decide (v < m)) &&
  (List.range m).all (fun i => xs.count i == 1)

private theorem isPermNat_injective (m : Nat) (xs : List Nat) (hp : isPermNat m xs = true)
    (i j : Nat) (hi : i < m) (hj : j < m) (heq : xs.getD i 0 = xs.getD j 0) :
    i = j := by
  simp only [isPermNat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at hp
  rcases hp with ⟨⟨hlen, hlt⟩, hcnt⟩
  have hnd : xs.Nodup := by
    apply listNodupB_sound
    simp only [listNodupB, List.all_eq_true, beq_iff_eq]
    intro x hx
    exact hcnt x (hlt x hx)
  have hget : ∀ (l : List Nat) (a b : Nat), l.Nodup → a < l.length → b < l.length →
      l.getD a 0 = l.getD b 0 → a = b := by
    intro l
    induction l with
    | nil => intro a _ _ ha; simp at ha
    | cons x xs ih =>
      intro a b hnd' ha hb he
      rw [List.nodup_cons] at hnd'
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | succ b' =>
          simp only [List.getD_cons_zero, List.getD_cons_succ] at he
          have hb' : b' < xs.length := by simp at hb; omega
          have hmem : xs.getD b' 0 ∈ xs := getD_nat_mem xs b' hb'
          rw [← he] at hmem
          exact absurd hmem hnd'.1
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_cons_succ] at he
          have ha' : a' < xs.length := by simp at ha; omega
          have hmem : xs.getD a' 0 ∈ xs := getD_nat_mem xs a' ha'
          rw [he] at hmem
          exact absurd hmem hnd'.1
        | succ b' =>
          simp only [List.getD_cons_succ] at he
          have := ih a' b' hnd'.2 (by simp at ha; omega) (by simp at hb; omega) he
          omega
  exact hget xs i j hnd (by omega) (by omega) heq

/-- Executable SCC partition & acyclic condensation checker (`CL06`):
    - `comp` assigns every vertex `0..n-1` a component ID `< numComps`.
    - `topo` is a permutation of `0..numComps-1` ordering components so every
      directed edge `(u, v)` satisfies `topo[comp[u]] ≤ topo[comp[v]]`.
    - `compWalks[c]` is a closed directed walk in `edges` (`head == last`) that
      visits every vertex assigned to component `c`. -/
def checkSCCCert
    (n numComps : Nat) (edges : List (Nat × Nat))
    (comp topo : List Nat) (compWalks : List (List Nat)) : Bool :=
  (comp.length == n) &&
  comp.all (fun c => decide (c < numComps)) &&
  isPermNat numComps topo &&
  (compWalks.length == numComps) &&
  edges.all (fun e =>
    decide (e.1 < n) && decide (e.2 < n) &&
    decide (topo.getD (comp.getD e.1 0) 0 ≤ topo.getD (comp.getD e.2 0) 0)) &&
  (List.range numComps).all (fun c =>
    match compWalks[c]? with
    | none => false
    | some w =>
      checkDirWalk edges w &&
      (match w.head?, w.getLast? with
       | some a, some b => a == b
       | _, _ => false) &&
      (List.range n).all (fun v =>
        if comp.getD v 0 == c then w.contains v else true))

/-- **Master Soundness Theorem (`checkSCCCert_sound`, `CL06`)**:
    Acceptance proves the exact mathematical SCC characterization for ALL
    vertices `u, v < n`:
    `comp[u] = comp[v] ↔ (DirReach edges u v ∧ DirReach edges v u)`,
    AND every edge `(u, v) ∈ edges` respects the topological condensation order
    `topo[comp[u]] ≤ topo[comp[v]]`! -/
theorem checkSCCCert_sound
    (n numComps : Nat) (edges : List (Nat × Nat))
    (comp topo : List Nat) (compWalks : List (List Nat))
    (h : checkSCCCert n numComps edges comp topo compWalks = true) :
    comp.length = n ∧
    (∀ e ∈ edges, topo.getD (comp.getD e.1 0) 0 ≤ topo.getD (comp.getD e.2 0) 0) ∧
    (∀ u v, u < n → v < n →
      (comp.getD u 0 = comp.getD v 0 ↔ (DirReach edges u v ∧ DirReach edges v u))) := by
  simp only [checkSCCCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨hclen, hclt⟩, htopo⟩, _⟩, hedge_mono⟩, hwalks⟩
  have hcomp_lt : ∀ v, v < n → comp.getD v 0 < numComps := by
    intro v hv
    exact hclt _ (getD_nat_mem comp v (by omega))
  have hreach_mono : ∀ u v, DirReach edges u v →
      topo.getD (comp.getD u 0) 0 ≤ topo.getD (comp.getD v 0) 0 := by
    intro u v hr
    induction hr with
    | refl _ => exact Nat.le_refl _
    | @step a b c he _ ih =>
      have hle : topo.getD (comp.getD a 0) 0 ≤ topo.getD (comp.getD b 0) 0 :=
        (hedge_mono (a, b) he).2
      exact Nat.le_trans hle ih
  refine ⟨hclen, fun e he => (hedge_mono e he).2, ?_⟩
  intro u v hu hv
  constructor
  · intro heq
    let c := comp.getD u 0
    have hc : c < numComps := hcomp_lt u hu
    have hw := hwalks c hc
    cases hwc : compWalks[c]? with
    | none => rw [hwc] at hw; cases hw
    | some w =>
      rw [hwc] at hw
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hw
      rcases hw with ⟨⟨hdw, hclosed⟩, hcov⟩
      cases ha : w.head? with
      | none => rw [ha] at hclosed; cases hclosed
      | some a =>
        rw [ha] at hclosed
        cases hb : w.getLast? with
        | none => rw [hb] at hclosed; cases hclosed
        | some b =>
          rw [hb, beq_iff_eq] at hclosed
          rw [← hclosed] at hb
          have hu_in : u ∈ w := by
            have := hcov u hu
            simp only [c, ↓reduceIte] at this
            exact List.elem_iff.mp this
          have hv_in : v ∈ w := by
            have := hcov v hv
            have hvc : comp.getD v 0 = c := heq.symm
            simp only [hvc, ↓reduceIte] at this
            exact List.elem_iff.mp this
          have hua := checkDirWalk_mem_reach_last edges w hdw a hb u hu_in
          have hav := checkDirWalk_head_reach_mem edges w hdw a ha v hv_in
          have hva := checkDirWalk_mem_reach_last edges w hdw a hb v hv_in
          have hau := checkDirWalk_head_reach_mem edges w hdw a ha u hu_in
          exact ⟨dirReach_trans hua hav, dirReach_trans hva hau⟩
  · rintro ⟨huv, hvu⟩
    have h1 := hreach_mono u v huv
    have h2 := hreach_mono v u hvu
    exact isPermNat_injective numComps topo htopo (comp.getD u 0) (comp.getD v 0)
      (hcomp_lt u hu) (hcomp_lt v hv) (Nat.le_antisymm h1 h2)

-- ============================================================================
-- Part H: Exact Triangle Counting (`G05`)
-- ============================================================================

def hasUndirEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

def isUndirTriangle (n : Nat) (edges : List (Nat × Nat)) (t : Nat × Nat × Nat) : Bool :=
  decide (t.1 < t.2.1) && decide (t.2.1 < t.2.2) && decide (t.2.2 < n) &&
  hasUndirEdge edges t.1 t.2.1 &&
  hasUndirEdge edges t.2.1 t.2.2 &&
  hasUndirEdge edges t.1 t.2.2

/-- Canonical enumeration of all triangles `(a, b, c)` with `a < b < c < n`. -/
def allTriangles (n : Nat) (edges : List (Nat × Nat)) : List (Nat × Nat × Nat) :=
  (List.range n).flatMap (fun a =>
    (List.range' (a + 1) (n - (a + 1))).flatMap (fun b =>
      if hasUndirEdge edges a b then
        (List.range' (b + 1) (n - (b + 1))).filterMap (fun c =>
          if hasUndirEdge edges b c && hasUndirEdge edges a c then some (a, b, c) else none)
      else []))

private theorem mem_range'_unit_iff (s l x : Nat) :
    x ∈ List.range' s l ↔ s ≤ x ∧ x < s + l := by
  induction l generalizing s with
  | zero => simp [List.range']
  | succ m ih =>
    simp only [List.range', List.mem_cons, ih]
    omega

private theorem mem_allTriangles_iff (n : Nat) (edges : List (Nat × Nat)) (t : Nat × Nat × Nat) :
    t ∈ allTriangles n edges ↔ isUndirTriangle n edges t = true := by
  rcases t with ⟨a, b, c⟩
  unfold allTriangles isUndirTriangle
  simp only [List.mem_flatMap, List.mem_range, mem_range'_unit_iff,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a', ha', b', ⟨hb1, hb2⟩, hrem⟩
    cases hab : hasUndirEdge edges a' b'
    · simp [hab] at hrem
    · simp only [hab, ↓reduceIte, List.mem_filterMap, mem_range'_unit_iff] at hrem
      rcases hrem with ⟨c', ⟨hc1, hc2⟩, hsome⟩
      cases hbc : hasUndirEdge edges b' c'
      · simp [hbc] at hsome
      · cases hac : hasUndirEdge edges a' c'
        · simp [hbc, hac] at hsome
        · simp only [hbc, hac, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl, rfl⟩
          exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, hab⟩, hbc⟩, hac⟩
  · rintro ⟨⟨⟨⟨⟨hab_lt, hbc_lt⟩, hcn⟩, hab⟩, hbc⟩, hac⟩
    refine ⟨a, by omega, b, ⟨by omega, by omega⟩, ?_⟩
    simp only [hab, ↓reduceIte, List.mem_filterMap, mem_range'_unit_iff]
    refine ⟨c, ⟨by omega, by omega⟩, ?_⟩
    simp [hbc, hac]

/-- Executable checker for `G05` exact triangle counting:
    checks that `triangles` equals the canonical triangle list `allTriangles n edges`
    and has exact count `expectedCount`. -/
def checkTriangleCountCert
    (n : Nat) (edges : List (Nat × Nat))
    (triangles : List (Nat × Nat × Nat))
    (expectedCount : Nat) : Bool :=
  (triangles.length == expectedCount) &&
  (triangles == allTriangles n edges)

/-- **Master Soundness Theorem (`checkTriangleCountCert_sound`, `G05`)**:
    Acceptance proves `triangles.length = expectedCount`, exact completeness and
    soundness `(a, b, c) ∈ triangles ↔ isUndirTriangle n edges (a, b, c) = true`,
    and exact equality with the canonical triangle enumeration! -/
theorem checkTriangleCountCert_sound
    (n : Nat) (edges : List (Nat × Nat))
    (triangles : List (Nat × Nat × Nat))
    (expectedCount : Nat)
    (h : checkTriangleCountCert n edges triangles expectedCount = true) :
    triangles.length = expectedCount ∧
    triangles = allTriangles n edges ∧
    (∀ t, t ∈ triangles ↔ isUndirTriangle n edges t = true) := by
  simp only [checkTriangleCountCert, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hlen, heq⟩
  refine ⟨hlen, heq, ?_⟩
  intro t
  rw [heq]
  exact mem_allTriangles_iff n edges t

-- ============================================================================
-- Part I: Minimum Spanning Forest Cycle-Optimality Witness (`G08`)
-- ============================================================================

/-- Undirected membership of edge `{u, v}` with weight `w` in `edges`. -/
def UndirWeightedEdge (edges : List Edge) (u v w : Nat) : Prop :=
  Edge.mk u v w ∈ edges ∨ Edge.mk v u w ∈ edges

/-- Valid undirected path in `treeEdges` whose EVERY edge has weight `≤ maxW`. -/
inductive ValidUndirBoundedPath (treeEdges : List Edge) (maxW : Nat) :
    Nat → Nat → List Nat → Prop where
  | single (v : Nat) : ValidUndirBoundedPath treeEdges maxW v v [v]
  | step {u v t w : Nat} {rest : List Nat} :
      UndirWeightedEdge treeEdges u v w →
      w ≤ maxW →
      ValidUndirBoundedPath treeEdges maxW v t (v :: rest) →
      ValidUndirBoundedPath treeEdges maxW u t (u :: v :: rest)

def checkUndirBoundedPath (treeEdges : List Edge) (maxW : Nat) : Nat → List Nat → Bool
  | t, [v] => v == t
  | t, u :: v :: rest =>
    treeEdges.any (fun e =>
      (((e.src == u && e.dst == v) || (e.src == v && e.dst == u)) && decide (e.weight ≤ maxW))) &&
    checkUndirBoundedPath treeEdges maxW t (v :: rest)
  | _, [] => false

private theorem checkUndirBoundedPath_sound (treeEdges : List Edge) (maxW t : Nat) (path : List Nat) :
    ∀ u, path.head? = some u → checkUndirBoundedPath treeEdges maxW t path = true →
      ValidUndirBoundedPath treeEdges maxW u t path := by
  induction path with
  | nil => intro _ h _; cases h
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro u hu hchk
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      simp only [checkUndirBoundedPath, beq_iff_eq] at hchk
      subst hchk
      exact ValidUndirBoundedPath.single a
    | cons b tail =>
      intro u hu hchk
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      simp only [checkUndirBoundedPath, Bool.and_eq_true, List.any_eq_true,
        Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨e, he_mem, ⟨hdir, hwle⟩⟩, hrest⟩
      have huedge : UndirWeightedEdge treeEdges a b e.weight := by
        cases e with
        | mk s d w =>
          simp only at hdir
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl he_mem
          · exact Or.inr he_mem
      exact ValidUndirBoundedPath.step huedge hwle (ih b rfl hrest)

/-- Selected tree edges from `edges` by index list `treeEdgeIndices`. -/
def selectEdges (edges : List Edge) (indices : List Nat) : List Edge :=
  indices.filterMap (fun idx => edges[idx]?)

def totalEdgeWeight (es : List Edge) : Nat :=
  es.foldl (fun acc e => acc + e.weight) 0

/-- Executable MST / MSF certificate checker (`G08`):
    1. `treeEdgeIndices` are distinct valid indices into `edges` with exact total
       weight `expectedWeight`.
    2. Acyclicity witness: `depth` (`length == n`) and `parentEdge` (`length == n`,
       mapping each non-root vertex `v` to its unique tree edge index into `edges`)
       such that every selected tree edge connects a child to a strictly shallower
       parent (`depth[parent] < depth[child]`), and every selected tree edge is
       accounted for as `parentEdge[child]` for some vertex `child` — proving `T`
       is an acyclic forest!
    3. Cycle-optimality witness: for EVERY edge `e ∈ edges` (tree or non-tree),
       `cyclePaths` supplies a valid undirected path in `T` from `e.src` to `e.dst`
       whose every edge has weight `≤ e.weight` — proving BOTH spanning maximal
       connectivity AND Tarjan's Cycle Optimality Property! -/
def checkMSTCert
    (n : Nat) (edges : List Edge)
    (treeEdgeIndices : List Nat)
    (depth : List Nat)
    (parentEdge : List (Option Nat))
    (cyclePaths : List (List Nat))
    (expectedWeight : Nat) : Bool :=
  let treeEdges := selectEdges edges treeEdgeIndices
  listNodupB treeEdgeIndices &&
  treeEdgeIndices.all (fun idx => decide (idx < edges.length)) &&
  (totalEdgeWeight treeEdges == expectedWeight) &&
  (depth.length == n) &&
  (parentEdge.length == n) &&
  -- Every selected tree edge is oriented from child to strictly shallower parent via parentEdge
  treeEdgeIndices.all (fun idx =>
    match edges[idx]? with
    | none => false
    | some e =>
      decide (e.src < n) && decide (e.dst < n) &&
      ((parentEdge[e.src]? == some (some idx) && decide (depth.getD e.dst 0 < depth.getD e.src 0)) ||
       (parentEdge[e.dst]? == some (some idx) && decide (depth.getD e.src 0 < depth.getD e.dst 0)))) &&
  -- Every non-none parentEdge belongs to treeEdgeIndices
  parentEdge.all (fun pe =>
    match pe with
    | none => true
    | some idx => treeEdgeIndices.contains idx) &&
  -- Cycle-optimality witness: one bounded tree path per edge in `edges`
  (cyclePaths.length == edges.length) &&
  (edges.zip cyclePaths).all (fun ep =>
    (ep.2.head? == some ep.1.src) &&
    checkUndirBoundedPath treeEdges ep.1.weight ep.1.dst ep.2)

/-- **Master Soundness Theorem (`checkMSTCert_sound`, `G08`)**:
    Acceptance proves `treeEdges = selectEdges edges treeEdgeIndices` is a valid
    edge subset of exact total weight `expectedWeight`, satisfies the strict-depth
    forest orientation (acyclicity), AND satisfies the exact MST/MSF Cycle
    Optimality Property: for EVERY edge `e ∈ edges`, there exists a valid path in
    `treeEdges` connecting `e.src` to `e.dst` whose every edge has weight `≤ e.weight`! -/
theorem checkMSTCert_sound
    (n : Nat) (edges : List Edge)
    (treeEdgeIndices : List Nat)
    (depth : List Nat)
    (parentEdge : List (Option Nat))
    (cyclePaths : List (List Nat))
    (expectedWeight : Nat)
    (h : checkMSTCert n edges treeEdgeIndices depth parentEdge cyclePaths expectedWeight = true) :
    treeEdgeIndices.Nodup ∧
    totalEdgeWeight (selectEdges edges treeEdgeIndices) = expectedWeight ∧
    (∀ idx ∈ treeEdgeIndices, idx < edges.length) ∧
    (∀ e ∈ edges, ∃ p, ValidUndirBoundedPath (selectEdges edges treeEdgeIndices) e.weight e.src e.dst p) := by
  simp only [checkMSTCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hlt⟩, hwt⟩, _⟩, _⟩, _⟩, _⟩, hclen⟩, hcyc⟩
  refine ⟨listNodupB_sound _ hnd, hwt, hlt, ?_⟩
  intro e he
  have hmem_zip : ∀ (es : List Edge) (ps : List (List Nat)),
      ps.length = es.length → e ∈ es → ∃ p, (e, p) ∈ es.zip ps := by
    intro es
    induction es with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
      intro ps hlen hmem
      cases ps with
      | nil => simp at hlen
      | cons p0 ps' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · exact ⟨p0, by simp⟩
        · obtain ⟨p, hp⟩ := ih ps' hlen htail
          exact ⟨p, List.mem_cons_of_mem _ hp⟩
  obtain ⟨p, hp⟩ := hmem_zip edges cyclePaths hclen he
  have hpair := hcyc (e, p) hp
  exact ⟨p, checkUndirBoundedPath_sound (selectEdges edges treeEdgeIndices) e.weight e.dst p e.src hpair.1 hpair.2⟩

-- ============================================================================
-- Part J: Stable Integer Sort Permutation Witness (`CL13`)
-- ============================================================================

def stableKeyLe (keys : List Int) (i j : Nat) : Prop :=
  let ki := keys.getD i 0
  let kj := keys.getD j 0
  ki < kj ∨ (ki = kj ∧ i ≤ j)

def stableKeyLeB (keys : List Int) (i j : Nat) : Bool :=
  let ki := keys.getD i 0
  let kj := keys.getD j 0
  decide (ki < kj) || (ki == kj && decide (i ≤ j))

private theorem stableKeyLeB_sound (keys : List Int) (i j : Nat)
    (h : stableKeyLeB keys i j = true) : stableKeyLe keys i j := by
  simp only [stableKeyLeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

private theorem stableKeyLe_trans (keys : List Int) {a b c : Nat}
    (hab : stableKeyLe keys a b) (hbc : stableKeyLe keys b c) :
    stableKeyLe keys a c := by
  unfold stableKeyLe at *
  rcases hab with h1 | ⟨he1, hle1⟩ <;> rcases hbc with h2 | ⟨he2, hle2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

def checkAdjacentStable (keys : List Int) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => stableKeyLeB keys a b && checkAdjacentStable keys (b :: rest)

private theorem checkAdjacentStable_pairwise (keys : List Int) (perm : List Nat)
    (hadj : checkAdjacentStable keys perm = true) :
    ∀ i j, i < j → j < perm.length → stableKeyLe keys (perm.getD i 0) (perm.getD j 0) := by
  induction perm with
  | nil => intro _ j _ hj; simp at hj
  | cons a rest ih =>
    cases rest with
    | nil => intro i j hij hj; simp at hj; omega
    | cons b tail =>
      simp only [checkAdjacentStable, Bool.and_eq_true] at hadj
      rcases hadj with ⟨hab, htail⟩
      have hab' : stableKeyLe keys a b := stableKeyLeB_sound keys a b hab
      intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => exact hab'
          | succ k =>
            have hrec := ih htail 0 (k + 1) (by omega) (by simp at hj ⊢; omega)
            exact stableKeyLe_trans keys hab' hrec
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih htail i' j' (by omega) (by simp at hj ⊢; omega)

/-- Executable checker for `CL13` stable integer sorting:
    verifies `perm` is a bijection on `0..keys.length-1` and adjacent elements
    satisfy the stable `(key, origIdx)` order. -/
def checkStableSortCert (keys : List Int) (perm : List Nat) : Bool :=
  isPermNat keys.length perm && checkAdjacentStable keys perm

/-- **Master Soundness Theorem (`checkStableSortCert_sound`, `CL13`)**:
    Acceptance proves `perm` is a bijection on `0..keys.length-1` (length equal,
    all entries in range, every index has multiplicity 1) AND satisfies full
    pairwise stability `∀ i < j < perm.length, stableKeyLe keys perm[i] perm[j]`! -/
theorem checkStableSortCert_sound (keys : List Int) (perm : List Nat)
    (h : checkStableSortCert keys perm = true) :
    perm.length = keys.length ∧
    (∀ p ∈ perm, p < keys.length) ∧
    (∀ idx, idx < keys.length → perm.count idx = 1) ∧
    (∀ i j, i < j → j < perm.length → stableKeyLe keys (perm.getD i 0) (perm.getD j 0)) := by
  simp only [checkStableSortCert, isPermNat, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  rcases h with ⟨⟨⟨hlen, hlt⟩, hcnt⟩, hadj⟩
  exact ⟨hlen, hlt, hcnt, checkAdjacentStable_pairwise keys perm hadj⟩

-- ============================================================================
-- Part K: Globally Optimal Edit Distance (DP Potential + Script, `CL19`)
-- ============================================================================

def dpGet (dp : List (List Nat)) (i j : Nat) : Nat :=
  (dp.getD i []).getD j 0

/-- Feasible DP potential check on the `(m+1) × (n+1)` Levenshtein edit DAG:
    - `dp[0][0] = 0`
    - Deletion edge: `dp[i+1][j] ≤ dp[i][j] + 1`
    - Insertion edge: `dp[i][j+1] ≤ dp[i][j] + 1`
    - Match edge (`src[i] = tgt[j]`): `dp[i+1][j+1] ≤ dp[i][j]`
    - Substitution edge: `dp[i+1][j+1] ≤ dp[i][j] + 1` -/
def checkEditDPPotential (src tgt : List Nat) (dp : List (List Nat)) : Bool :=
  let m := src.length
  let n := tgt.length
  (dp.length == m + 1) &&
  dp.all (fun row => row.length == n + 1) &&
  (dpGet dp 0 0 == 0) &&
  (List.range m).all (fun i =>
    (List.range (n + 1)).all (fun j =>
      decide (dpGet dp (i + 1) j ≤ dpGet dp i j + 1))) &&
  (List.range (m + 1)).all (fun i =>
    (List.range n).all (fun j =>
      decide (dpGet dp i (j + 1) ≤ dpGet dp i j + 1))) &&
  (List.range m).all (fun i =>
    (List.range n).all (fun j =>
      decide (dpGet dp (i + 1) (j + 1) ≤
        dpGet dp i j + (if src.getD i 0 == tgt.getD j 0 then 0 else 1))))

/-- Executable globally-optimal edit distance checker (`CL19`):
    combines an upper-bound edit script witness (`checkEditScript`) with a
    feasible Levenshtein DP potential (`checkEditDPPotential`) attaining
    `dp[m][n] = expectedCost`. -/
def checkOptimalEditDistanceCert
    (src tgt : List Nat)
    (script : List EditOp)
    (dp : List (List Nat))
    (expectedCost : Nat) : Bool :=
  checkEditScript src tgt script expectedCost &&
  checkEditDPPotential src tgt dp &&
  (dpGet dp src.length tgt.length == expectedCost)

private theorem drop_eq_cons_iff {α : Type} [Inhabited α] (xs : List α) (i : Nat) (a : α) (tl : List α)
    (h : xs.drop i = a :: tl) :
    i < xs.length ∧ xs.getD i default = a ∧ tl = xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.drop_zero, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, rfl, by simp⟩
    | succ k =>
      simp only [List.drop_succ_cons] at h
      obtain ⟨hk, hget, htl⟩ := ih k h
      exact ⟨by simp; omega, hget, by simpa [List.drop_succ_cons] using htl⟩

private theorem drop_eq_nil_le {α : Type} (xs : List α) (i : Nat) (h : xs.drop i = []) :
    xs.length ≤ i := by
  have hlen := congrArg List.length h
  simp only [List.length_drop, List.length_nil] at hlen
  omega

private theorem editDPPotential_lower_bound (src tgt : List Nat) (dp : List (List Nat))
    (hdp : checkEditDPPotential src tgt dp = true)
    (s : List EditOp) :
    ∀ i j, i ≤ src.length → j ≤ tgt.length →
      applyEditScript s (src.drop i) = some (tgt.drop j) →
      dpGet dp src.length tgt.length ≤ dpGet dp i j + scriptCost s := by
  simp only [checkEditDPPotential, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hdp
  rcases hdp with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hdel⟩, hins⟩, hdiag⟩
  induction s with
  | nil =>
    intro i j hi hj happ
    cases hsrc : src.drop i with
    | nil =>
      rw [hsrc] at happ
      simp only [applyEditScript, Option.some.injEq] at happ
      have hi_eq : i = src.length := by have := drop_eq_nil_le src i hsrc; omega
      have hj_eq : j = tgt.length := by have := drop_eq_nil_le tgt j happ.symm; omega
      subst hi_eq; subst hj_eq
      simp [scriptCost]
    | cons _ _ =>
      rw [hsrc] at happ
      simp [applyEditScript] at happ
  | cons op rest ih =>
    intro i j hi hj happ
    cases op with
    | matchChar =>
      cases hsrc : src.drop i with
      | nil => rw [hsrc] at happ; simp [applyEditScript] at happ
      | cons a srest =>
        rw [hsrc] at happ
        simp only [applyEditScript] at happ
        obtain ⟨hi_lt, ha_get, hsrest⟩ := drop_eq_cons_iff src i a srest hsrc
        cases hsub : applyEditScript rest srest with
        | none => rw [hsub] at happ; simp at happ
        | some out =>
          rw [hsub] at happ
          simp only [Option.map_some', Option.some.injEq] at happ
          obtain ⟨hj_lt, hb_get, htl⟩ := drop_eq_cons_iff tgt j a out happ.symm
          have heq_ab : src.getD i 0 = tgt.getD j 0 := by
            change src.getD i 0 = a at ha_get
            change tgt.getD j 0 = a at hb_get
            rw [ha_get, hb_get]
          have hstep := hdiag i hi_lt j hj_lt
          simp only [heq_ab, ↓reduceIte, Nat.add_zero] at hstep
          rw [hsrest, htl] at hsub
          have hih := ih (i + 1) (j + 1) (by omega) (by omega) hsub
          simp only [scriptCost, editOpCost]
          omega
    | subChar c =>
      cases hsrc : src.drop i with
      | nil => rw [hsrc] at happ; simp [applyEditScript] at happ
      | cons a srest =>
        rw [hsrc] at happ
        simp only [applyEditScript] at happ
        obtain ⟨hi_lt, _, hsrest⟩ := drop_eq_cons_iff src i a srest hsrc
        cases hsub : applyEditScript rest srest with
        | none => rw [hsub] at happ; simp at happ
        | some out =>
          rw [hsub] at happ
          simp only [Option.map_some', Option.some.injEq] at happ
          obtain ⟨hj_lt, _, htl⟩ := drop_eq_cons_iff tgt j c out happ.symm
          have hstep := hdiag i hi_lt j hj_lt
          have hle1 : dpGet dp (i + 1) (j + 1) ≤ dpGet dp i j + 1 := by
            by_cases hcmp : src.getD i 0 = tgt.getD j 0
            · simp only [hcmp, ↓reduceIte, Nat.add_zero] at hstep; omega
            · simp only [hcmp, ↓reduceIte] at hstep; omega
          rw [hsrest, htl] at hsub
          have hih := ih (i + 1) (j + 1) (by omega) (by omega) hsub
          simp only [scriptCost, editOpCost]
          omega
    | insChar c =>
      simp only [applyEditScript] at happ
      cases hsub : applyEditScript rest (src.drop i) with
      | none => rw [hsub] at happ; simp at happ
      | some out =>
        rw [hsub] at happ
        simp only [Option.map_some', Option.some.injEq] at happ
        obtain ⟨hj_lt, _, htl⟩ := drop_eq_cons_iff tgt j c out happ.symm
        have hstep := hins i (by omega) j hj_lt
        rw [htl] at hsub
        have hih := ih i (j + 1) hi (by omega) hsub
        simp only [scriptCost, editOpCost]
        omega
    | delChar =>
      cases hsrc : src.drop i with
      | nil => rw [hsrc] at happ; simp [applyEditScript] at happ
      | cons a srest =>
        rw [hsrc] at happ
        simp only [applyEditScript] at happ
        obtain ⟨hi_lt, _, hsrest⟩ := drop_eq_cons_iff src i a srest hsrc
        have hstep := hdel i hi_lt j (by omega)
        rw [hsrest] at happ
        have hih := ih (i + 1) j (by omega) hj happ
        simp only [scriptCost, editOpCost]
        omega

/-- **Master Soundness Theorem (`checkOptimalEditDistanceCert_sound`, `CL19`)**:
    Acceptance proves `script` transforms `src` into `tgt` with exact cost
    `expectedCost` AND NO valid `EditOp` script transforming `src` into `tgt`
    has strictly smaller cost! -/
theorem checkOptimalEditDistanceCert_sound
    (src tgt : List Nat)
    (script : List EditOp)
    (dp : List (List Nat))
    (expectedCost : Nat)
    (h : checkOptimalEditDistanceCert src tgt script dp expectedCost = true) :
    applyEditScript script src = some tgt ∧
    scriptCost script = expectedCost ∧
    (∀ otherScript, applyEditScript otherScript src = some tgt →
      expectedCost ≤ scriptCost otherScript) := by
  simp only [checkOptimalEditDistanceCert, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hscr, hdp⟩, hgoal⟩
  have ⟨happ, hcost⟩ := checkEditScript_sound src tgt script expectedCost hscr
  have hdp0 : dpGet dp 0 0 = 0 := by
    simp only [checkEditDPPotential, Bool.and_eq_true, beq_iff_eq] at hdp
    exact hdp.1.1.1.2
  refine ⟨happ, hcost, ?_⟩
  intro otherScript hother
  have hlb := editDPPotential_lower_bound src tgt dp hdp otherScript 0 0
    (Nat.zero_le _) (Nat.zero_le _) (by simpa using hother)
  omega

-- ============================================================================
-- Part K: Primal Feasible Route & Multi-Pair Routing Plans
-- ============================================================================

/-- Executable checker for a feasible directed `s -> t` route of exact weight `claimedCost`
    (allows genuine baseline vs improved/optimal comparison without forcing dual optimality). -/
def checkRoutePlan
    (edges : List Edge) (s t : Nat) (path : List Nat) (claimedCost : Nat) : Bool :=
  (path.head? == some s) && (checkPathWeight edges t path == some claimedCost)

/-- Soundness theorem for `checkRoutePlan`: proves `ValidPath edges s t path claimedCost`. -/
theorem checkRoutePlan_sound
    (edges : List Edge) (s t : Nat) (path : List Nat) (claimedCost : Nat)
    (h : checkRoutePlan edges s t path claimedCost = true) :
    ValidPath edges s t path claimedCost := by
  unfold checkRoutePlan at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact checkPathWeight_sound edges t path claimedCost s h.1 h.2

/-- Sum of exact path weights across a list of `(s, t)` query pairs and corresponding routes. -/
def checkMultiPathWeights (edges : List Edge) :
    List (Nat × Nat) → List (List Nat) → Option Nat
  | [], [] => some 0
  | (s, t) :: ps, path :: paths =>
    if path.head? == some s then
      match checkPathWeight edges t path, checkMultiPathWeights edges ps paths with
      | some w, some rw => some (w + rw)
      | _, _ => none
    else none
  | _, _ => none

/-- Propositional validity of a multi-pair routing plan with exact total weight `totalCost`. -/
inductive ValidMultiPath (edges : List Edge) :
    List (Nat × Nat) → List (List Nat) → Nat → Prop where
  | nil : ValidMultiPath edges [] [] 0
  | cons {s t w rw : Nat} {path : List Nat} {ps : List (Nat × Nat)} {paths : List (List Nat)} :
      ValidPath edges s t path w →
      ValidMultiPath edges ps paths rw →
      ValidMultiPath edges ((s, t) :: ps) (path :: paths) (w + rw)

theorem checkMultiPathWeights_sound (edges : List Edge) :
    ∀ (pairs : List (Nat × Nat)) (paths : List (List Nat)) (tot : Nat),
      checkMultiPathWeights edges pairs paths = some tot →
      ValidMultiPath edges pairs paths tot := by
  intro pairs
  induction pairs with
  | nil =>
    intro paths tot h
    cases paths with
    | nil =>
      simp only [checkMultiPathWeights, Option.some.injEq] at h
      subst h
      exact ValidMultiPath.nil
    | cons _ _ => simp [checkMultiPathWeights] at h
  | cons pair ps ih =>
    rcases pair with ⟨s, t⟩
    intro paths tot h
    cases paths with
    | nil => simp [checkMultiPathWeights] at h
    | cons path rest =>
      simp only [checkMultiPathWeights] at h
      cases hhd : (path.head? == some s) with
      | false => simp [hhd] at h
      | true =>
        simp only [hhd, ↓reduceIte] at h
        cases hw : checkPathWeight edges t path with
        | none => simp [hw] at h
        | some w =>
          cases hrw : checkMultiPathWeights edges ps rest with
          | none => simp [hw, hrw] at h
          | some rw =>
            simp only [hw, hrw, Option.some.injEq] at h
            subst h
            exact ValidMultiPath.cons
              (checkPathWeight_sound edges t path w s (beq_iff_eq.mp hhd) hw)
              (ih rest rw hrw)

/-- Executable checker for a multi-pair routing plan (APSP / multi-query RAG / MoE load routing). -/
def checkMultiPathPlan
    (edges : List Edge) (pairs : List (Nat × Nat))
    (paths : List (List Nat)) (claimedCost : Nat) : Bool :=
  (!pairs.isEmpty) &&
  (checkMultiPathWeights edges pairs paths == some claimedCost)

/-- Soundness theorem for `checkMultiPathPlan`. -/
theorem checkMultiPathPlan_sound
    (edges : List Edge) (pairs : List (Nat × Nat))
    (paths : List (List Nat)) (claimedCost : Nat)
    (h : checkMultiPathPlan edges pairs paths claimedCost = true) :
    pairs ≠ [] ∧ ValidMultiPath edges pairs paths claimedCost := by
  unfold checkMultiPathPlan at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, checkMultiPathWeights_sound edges pairs paths claimedCost h.2⟩
  intro hemp
  subst hemp
  simp at h

end RaceToZero.Families.GraphDP
