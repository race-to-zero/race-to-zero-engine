-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reusable Checker Family 7: Bitwise Boolean Circuits (`BitwiseCircuit`)

General formal checker for straight-line Boolean logic DAGs (`bitdag`) with
exact universal equivalence across all `2^N` Boolean input vectors (`1 ≤ N ≤ 8`,
`1 ≤ M ≤ 16`, `0 ≤ ops ≤ 256`) and exact gate-count cost (`total` or `nonlinear`)
in pure core Lean 4.14.0 (NO Mathlib, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms).

Formal obligations proved here:
- `bitOpsAcyclic`: strict topological acyclicity of `and`, `or`, `xor`, `not`, `const`.
- `ttEvalBitOps_agree`: bit-sliced truth-table execution agrees pointwise with
  concrete `evalBitOps` on EVERY Boolean input vector `xs` of length `numInputs`.
- `checkBitDAG_sound`: acceptance proves bounded op count, exact gate cost
  (`total` or `nonlinear` = count of `and`/`or`), acyclicity, and universal
  exact equivalence `∀ xs : List Bool, xs.length = numInputs →
  evalBitDAG p xs = some (evalBitTarget target xs)` across ALL `2^N` inputs!
-/

namespace RaceToZero.Families.BitwiseCircuit

inductive BitOp where
  | andOp (lhs rhs : Nat)
  | orOp (lhs rhs : Nat)
  | xorOp (lhs rhs : Nat)
  | notOp (src : Nat)
  | constOp (val : Bool)
  deriving Repr, BEq, DecidableEq

inductive BitCostMode where
  | total
  | nonlinear
  deriving Repr, BEq, DecidableEq

structure BitDAG where
  ops : List BitOp
  out : List Nat
  deriving Repr, BEq, DecidableEq

/-- Exact gate cost: `total` counts all ops; `nonlinear` counts `and` + `or` gates. -/
def bitCost (mode : BitCostMode) (ops : List BitOp) : Nat :=
  match mode with
  | .total => ops.length
  | .nonlinear =>
    ops.countP (fun op =>
      match op with
      | .andOp _ _ => true
      | .orOp _ _ => true
      | _ => false)

/-- Acyclicity check: every operand register index is strictly `< nextReg`. -/
def bitOpsAcyclic (nextReg : Nat) : List BitOp → Bool
  | [] => true
  | .andOp l r :: rest => (l < nextReg) && (r < nextReg) && bitOpsAcyclic (nextReg + 1) rest
  | .orOp l r :: rest => (l < nextReg) && (r < nextReg) && bitOpsAcyclic (nextReg + 1) rest
  | .xorOp l r :: rest => (l < nextReg) && (r < nextReg) && bitOpsAcyclic (nextReg + 1) rest
  | .notOp s :: rest => (s < nextReg) && bitOpsAcyclic (nextReg + 1) rest
  | .constOp _ :: rest => bitOpsAcyclic (nextReg + 1) rest

/-- Concrete evaluation of a single `BitOp` on Boolean register file `regs`. -/
def evalBitOp (regs : List Bool) : BitOp → Option Bool
  | .andOp l r =>
    match regs[l]?, regs[r]? with
    | some a, some b => some (a && b)
    | _, _ => none
  | .orOp l r =>
    match regs[l]?, regs[r]? with
    | some a, some b => some (a || b)
    | _, _ => none
  | .xorOp l r =>
    match regs[l]?, regs[r]? with
    | some a, some b => some (xor a b)
    | _, _ => none
  | .notOp s =>
    match regs[s]? with
    | some a => some (!a)
    | none => none
  | .constOp v => some v

/-- Concrete evaluation of a `BitOp` sequence starting from input bits `regs`. -/
def evalBitOps (regs : List Bool) : List BitOp → Option (List Bool)
  | [] => some regs
  | op :: rest =>
    match evalBitOp regs op with
    | some v => evalBitOps (regs ++ [v]) rest
    | none => none

/-- Concrete evaluation of a `BitDAG` on Boolean input vector `xs`. -/
def evalBitDAG (p : BitDAG) (xs : List Bool) : Option (List Bool) :=
  match evalBitOps xs p.ops with
  | none => none
  | some regs =>
    p.out.foldr (fun idx acc =>
      match regs[idx]?, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some [])

/-- Little-endian mask index of Boolean input vector `xs`: bit `i` is `xs[i]`. -/
def boolsToMask : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * boolsToMask rest

/-- Evaluate a list of truth tables (each of length `2^numInputs`) at input `xs`. -/
def evalBitTarget (target : List (List Bool)) (xs : List Bool) : List Bool :=
  let mask := boolsToMask xs
  target.map (fun tt => tt.getD mask false)

/-- Initial truth table for input bit `j` across all `2^n` masks `0..2^n-1`. -/
def inputTruthTable (n j : Nat) : List Bool :=
  (List.range (2 ^ n)).map (fun mask => (mask / (2 ^ j)) % 2 == 1)

/-- Initial truth-table basis `[tt_0, ..., tt_{n-1}]`. -/
def initBitTT (n : Nat) : List (List Bool) :=
  (List.range n).map (inputTruthTable n)

/-- Bit-sliced truth-table evaluation of a single `BitOp`. -/
def ttEvalBitOp (ttLen : Nat) (tts : List (List Bool)) : BitOp → Option (List Bool)
  | .andOp l r =>
    match tts[l]?, tts[r]? with
    | some ta, some tb => some (List.zipWith (· && ·) ta tb)
    | _, _ => none
  | .orOp l r =>
    match tts[l]?, tts[r]? with
    | some ta, some tb => some (List.zipWith (· || ·) ta tb)
    | _, _ => none
  | .xorOp l r =>
    match tts[l]?, tts[r]? with
    | some ta, some tb => some (List.zipWith xor ta tb)
    | _, _ => none
  | .notOp s =>
    match tts[s]? with
    | some ta => some (ta.map (!·))
    | none => none
  | .constOp v => some (List.replicate ttLen v)

/-- Bit-sliced truth-table evaluation of a `BitOp` sequence. -/
def ttEvalBitOps (ttLen : Nat) (tts : List (List Bool)) : List BitOp → Option (List (List Bool))
  | [] => some tts
  | op :: rest =>
    match ttEvalBitOp ttLen tts op with
    | some tnew => ttEvalBitOps ttLen (tts ++ [tnew]) rest
    | none => none

/-- Executable checker for `bitdag` (`BitwiseCircuit`):
    1. `1 ≤ numInputs ≤ 8`, `p.ops.length ≤ maxOps`, `bitCost mode p.ops == expectedCost`.
    2. `p.out.length == target.length`, every truth table in `target` has length `2^numInputs`.
    3. `bitOpsAcyclic numInputs p.ops = true`.
    4. Bit-sliced truth-table execution matches every output truth table in `target`
       at all `2^numInputs` input assignments. -/
def checkBitDAG
    (numInputs maxOps : Nat)
    (mode : BitCostMode)
    (target : List (List Bool))
    (p : BitDAG)
    (expectedCost : Nat) : Bool :=
  let ttLen := 2 ^ numInputs
  decide (1 ≤ numInputs) &&
  decide (numInputs ≤ 8) &&
  decide (p.ops.length ≤ maxOps) &&
  (bitCost mode p.ops == expectedCost) &&
  (p.out.length == target.length) &&
  bitOpsAcyclic numInputs p.ops &&
  target.all (fun tt => tt.length == ttLen) &&
  match ttEvalBitOps ttLen (initBitTT numInputs) p.ops with
  | none => false
  | some stts =>
    (p.out.zip target).all (fun pair =>
      match stts[pair.1]? with
      | some tt => tt == pair.2
      | none => false)

-- ============================================================================
-- Soundness Proofs
-- ============================================================================

private theorem boolsToMask_lt (xs : List Bool) : boolsToMask xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [boolsToMask]
  | cons b rest ih =>
    simp only [boolsToMask, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem boolsToMask_bit (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    ((boolsToMask xs / (2 ^ i)) % 2 == 1) = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [boolsToMask, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
      cases b <;> simp <;> omega
    | succ k =>
      simp only [boolsToMask, List.getElem_cons_succ]
      have hdiv : ((if b then 1 else 0) + 2 * boolsToMask rest) / (2 ^ (k + 1)) =
          boolsToMask rest / (2 ^ k) := by
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        have hstep : ((if b then 1 else 0) + 2 * boolsToMask rest) / 2 = boolsToMask rest := by
          cases b <;> simp <;> omega
        rw [hstep]
      rw [hdiv]
      exact ih k (by simp at hi; omega)

private theorem getD_zipWith_bool (f : Bool → Bool → Bool) (a b : List Bool)
    (k : Nat) (ha : k < a.length) (hb : k < b.length) :
    (List.zipWith f a b).getD k false = f (a.getD k false) (b.getD k false) := by
  induction a generalizing b k with
  | nil => simp at ha
  | cons a0 as ih =>
    cases b with
    | nil => simp at hb
    | cons b0 bs =>
      cases k with
      | zero => rfl
      | succ m =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih bs m (by simp at ha; omega) (by simp at hb; omega)

private theorem getD_map_bool (f : Bool → Bool) (a : List Bool) (k : Nat) (ha : k < a.length) :
    (a.map f).getD k false = f (a.getD k false) := by
  induction a generalizing k with
  | nil => simp at ha
  | cons a0 as ih =>
    cases k with
    | zero => rfl
    | succ m =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih m (by simp at ha; omega)

private theorem getD_replicate_bool (n : Nat) (v : Bool) (k : Nat) (hk : k < n) :
    (List.replicate n v).getD k false = v := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.replicate_succ, List.getD_cons_succ]
      exact ih j (by omega)

private theorem mem_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp at h; subst h; exact List.mem_cons_self _ _
    | succ k => exact List.mem_cons_of_mem _ (ih (by simpa using h))

private theorem ttEvalBitOps_agree (ttLen mask : Nat) (hmask : mask < ttLen)
    (ops : List BitOp) (tts : List (List Bool)) (regs : List Bool)
    (hrel : regs = tts.map (fun tt => tt.getD mask false))
    (httlen : ∀ tt ∈ tts, tt.length = ttLen) :
    ∀ stts, ttEvalBitOps ttLen tts ops = some stts →
      evalBitOps regs ops = some (stts.map (fun tt => tt.getD mask false)) ∧
      (∀ tt ∈ stts, tt.length = ttLen) := by
  induction ops generalizing tts regs with
  | nil =>
    intro stts hs
    simp only [ttEvalBitOps, Option.some.injEq] at hs
    subst hs
    exact ⟨by simp [evalBitOps, hrel], httlen⟩
  | cons op rest ih =>
    intro stts hs
    simp only [ttEvalBitOps] at hs
    cases hop : ttEvalBitOp ttLen tts op with
    | none => rw [hop] at hs; cases hs
    | some tnew =>
      rw [hop] at hs
      have hstep : evalBitOp regs op = some (tnew.getD mask false) ∧ tnew.length = ttLen := by
        cases op with
        | andOp l r =>
          simp only [ttEvalBitOp] at hop
          cases hl : tts[l]? with
          | none => rw [hl] at hop; cases hop
          | some ta =>
            rw [hl] at hop
            cases hr : tts[r]? with
            | none => rw [hr] at hop; cases hop
            | some tb =>
              rw [hr, Option.some.injEq] at hop
              subst hop
              have hla := httlen ta (mem_of_getElem?_some hl)
              have hlb := httlen tb (mem_of_getElem?_some hr)
              constructor
              · simp only [evalBitOp, hrel, List.getElem?_map, hl, hr, Option.map_some']
                rw [getD_zipWith_bool (· && ·) ta tb mask (by omega) (by omega)]
              · simp [hla, hlb]
        | orOp l r =>
          simp only [ttEvalBitOp] at hop
          cases hl : tts[l]? with
          | none => rw [hl] at hop; cases hop
          | some ta =>
            rw [hl] at hop
            cases hr : tts[r]? with
            | none => rw [hr] at hop; cases hop
            | some tb =>
              rw [hr, Option.some.injEq] at hop
              subst hop
              have hla := httlen ta (mem_of_getElem?_some hl)
              have hlb := httlen tb (mem_of_getElem?_some hr)
              constructor
              · simp only [evalBitOp, hrel, List.getElem?_map, hl, hr, Option.map_some']
                rw [getD_zipWith_bool (· || ·) ta tb mask (by omega) (by omega)]
              · simp [hla, hlb]
        | xorOp l r =>
          simp only [ttEvalBitOp] at hop
          cases hl : tts[l]? with
          | none => rw [hl] at hop; cases hop
          | some ta =>
            rw [hl] at hop
            cases hr : tts[r]? with
            | none => rw [hr] at hop; cases hop
            | some tb =>
              rw [hr, Option.some.injEq] at hop
              subst hop
              have hla := httlen ta (mem_of_getElem?_some hl)
              have hlb := httlen tb (mem_of_getElem?_some hr)
              constructor
              · simp only [evalBitOp, hrel, List.getElem?_map, hl, hr, Option.map_some']
                rw [getD_zipWith_bool xor ta tb mask (by omega) (by omega)]
              · simp [hla, hlb]
        | notOp s =>
          simp only [ttEvalBitOp] at hop
          cases hs' : tts[s]? with
          | none => rw [hs'] at hop; cases hop
          | some ta =>
            rw [hs', Option.some.injEq] at hop
            subst hop
            have hla := httlen ta (mem_of_getElem?_some hs')
            constructor
            · simp only [evalBitOp, hrel, List.getElem?_map, hs', Option.map_some']
              rw [getD_map_bool (!·) ta mask (by omega)]
            · simp [hla]
        | constOp v =>
          simp only [ttEvalBitOp, Option.some.injEq] at hop
          subst hop
          constructor
          · simp only [evalBitOp]
            rw [getD_replicate_bool ttLen v mask hmask]
          · simp
      simp only [evalBitOps, hstep.1]
      have hrel' : regs ++ [tnew.getD mask false] =
          (tts ++ [tnew]).map (fun tt => tt.getD mask false) := by
        rw [List.map_append, List.map_singleton, hrel]
      have httlen' : ∀ tt ∈ tts ++ [tnew], tt.length = ttLen := by
        intro tt htt
        simp only [List.mem_append, List.mem_singleton] at htt
        rcases htt with h1 | rfl
        · exact httlen tt h1
        · exact hstep.2
      exact ih (tts ++ [tnew]) (regs ++ [tnew.getD mask false]) hrel' httlen' stts hs

private theorem foldr_bit_out_eq (out : List Nat) (target : List (List Bool))
    (stts : List (List Bool)) (mask : Nat)
    (hlen : out.length = target.length)
    (hall : (out.zip target).all (fun pair =>
      match stts[pair.1]? with
      | some tt => tt == pair.2
      | none => false) = true) :
    out.foldr (fun idx acc =>
      match (stts.map (fun tt => tt.getD mask false))[idx]?, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some []) = some (target.map (fun tt => tt.getD mask false)) := by
  induction out generalizing target with
  | nil =>
    cases target with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons idx rest ih =>
    cases target with
    | nil => simp at hlen
    | cons tt trest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      rcases hall with ⟨hhead, htail⟩
      cases hget : stts[idx]? with
      | none => rw [hget] at hhead; cases hhead
      | some t =>
        rw [hget] at hhead
        have htt : t = tt := eq_of_beq hhead
        subst htt
        simp only [List.foldr_cons, List.map_cons]
        rw [ih trest hlen htail]
        simp [List.getElem?_map, hget]

private theorem getD_inputTruthTable (n j mask : Nat) (hmask : mask < 2 ^ n) :
    (inputTruthTable n j).getD mask false = ((mask / (2 ^ j)) % 2 == 1) := by
  unfold inputTruthTable
  have hlen : ((List.range (2 ^ n)).map (fun m => (m / (2 ^ j)) % 2 == 1)).length = 2 ^ n := by
    simp
  have hget : ∀ (l : List Bool) (k : Nat) (hk : k < l.length), l.getD k false = l[k]'hk := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro k hk
      cases k with
      | zero => rfl
      | succ m => exact ih m (by simp at hk; omega)
  rw [hget _ mask (by omega)]
  simp [hmask]

/-- **Master Soundness Theorem (`checkBitDAG_sound`)**:
    Acceptance proves bounded op count, exact gate cost (`total` or `nonlinear`),
    acyclicity, AND universal exact Boolean equivalence across ALL `2^numInputs`
    input vectors:
    `∀ xs : List Bool, xs.length = numInputs → evalBitDAG p xs = some (evalBitTarget target xs)`! -/
theorem checkBitDAG_sound
    (numInputs maxOps : Nat)
    (mode : BitCostMode)
    (target : List (List Bool))
    (p : BitDAG)
    (expectedCost : Nat)
    (h : checkBitDAG numInputs maxOps mode target p expectedCost = true) :
    1 ≤ numInputs ∧
    numInputs ≤ 8 ∧
    p.ops.length ≤ maxOps ∧
    bitCost mode p.ops = expectedCost ∧
    bitOpsAcyclic numInputs p.ops = true ∧
    (∀ xs : List Bool, xs.length = numInputs →
      evalBitDAG p xs = some (evalBitTarget target xs)) := by
  simp only [checkBitDAG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hge1, hle8⟩, hmax⟩, hcost⟩, houtlen⟩, hacyc⟩, _⟩, hmatch⟩
  cases htt : ttEvalBitOps (2 ^ numInputs) (initBitTT numInputs) p.ops with
  | none => rw [htt] at hmatch; cases hmatch
  | some stts =>
    rw [htt] at hmatch
    refine ⟨hge1, hle8, hmax, hcost, hacyc, ?_⟩
    intro xs hxlen
    let mask := boolsToMask xs
    have hmask : mask < 2 ^ numInputs := by
      have := boolsToMask_lt xs
      simpa [mask, hxlen] using this
    have hinit_len : ∀ tt ∈ initBitTT numInputs, tt.length = 2 ^ numInputs := by
      intro tt htt_mem
      simp only [initBitTT, List.mem_map, List.mem_range] at htt_mem
      rcases htt_mem with ⟨j, _, rfl⟩
      simp [inputTruthTable]
    have hinit_rel : xs = (initBitTT numInputs).map (fun tt => tt.getD mask false) := by
      apply List.ext_getElem
      · simp [initBitTT, hxlen]
      · intro i hi1 hi2
        have hin : i < numInputs := by omega
        simp only [initBitTT, List.map_map, Function.comp_def, List.getElem_map, List.getElem_range]
        rw [getD_inputTruthTable numInputs i mask hmask]
        exact (boolsToMask_bit xs i hi1).symm
    have ⟨heval, _⟩ := ttEvalBitOps_agree (2 ^ numInputs) mask hmask p.ops
      (initBitTT numInputs) xs hinit_rel hinit_len stts htt
    unfold evalBitDAG evalBitTarget
    rw [heval]
    exact foldr_bit_out_eq p.out target stts mask houtlen hmatch

end RaceToZero.Families.BitwiseCircuit
