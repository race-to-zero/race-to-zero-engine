-- Copyright 2026 Race to Zero contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# A01 Causal SDPA Training Tile-Plan Contract (`a01-training-tile`)

Formal checker for the pilot A01 causal scaled dot-product attention training
tile-plan contract (forward `O` plus backward `dQ`, `dK`, `dV`).

What this module proves:
- Every tile has allowed dimensions drawn from `{16, 32, 64}` bounded by
  `(plan.tileM, plan.tileN)`, lies within `[0, seqLen)²`, and intersects the
  causal lower triangle (`kStart < qEnd`, skipping fully masked blocks).
- Forward tiles and backward tiles are each pairwise disjoint, cover every valid
  causal pair `(q, k)` with `0 ≤ k ≤ q < seqLen` with multiplicity EXACTLY `1`
  (no missing pairs, no duplicate writes), and satisfy an explicit reduction
  order (`kMajor` for forward; declared `kMajor` or `qMajor` for backward).
- Launch count (`fwdTiles.length + bwdTiles.length`) is within `spec.maxLaunches`.
- Per-tile modelled working SRAM bytes fit within `spec.memCapBytes`.
- Accepted cost equals exact modelled scalar multiply-adds (MACs) across both
  forward (`Q K^T`, `P V`) and backward (optional `Q K^T` recomputation,
  `dO V^T`, `P^T dO`, `dS K`, `dS^T Q`), including padded work inside diagonal
  tiles and across `batch * heads`.

What remains UNPROVED / outside this Lean trust boundary:
- Floating-point rounding and BF16/FP32 error bounds (no inference of bitwise
  floating-point equivalence from real arithmetic or tile-count equality).
- Softmax numerical stability (`exp`, row `max`, row `sum`, division), scaling
  by `1 / sqrt(D)`, `D_i = dot(dO_i, O_i)`, and `dS = P * (dP - D)` are excluded
  from the contraction MAC metric and not verified here.
- Memory bandwidth, cache policy, HBM traffic, and actual GPU kernel latency.
- Vendor CUDA/PTX/NVCC compilation, host preparation hooks, and hardware execution.
-/

namespace RaceToZero.A01Training

/-- Frozen workload specification for one A01 training shape. -/
structure A01Spec where
  batch : Nat
  heads : Nat
  seqLen : Nat
  headDim : Nat
  memCapBytes : Nat
  maxLaunches : Nat
  deriving Repr, BEq, DecidableEq

/-- Axis-aligned half-open tile `[qStart, qEnd) × [kStart, kEnd)`. -/
structure Tile2D where
  qStart : Nat
  qEnd : Nat
  kStart : Nat
  kEnd : Nat
  deriving Repr, BEq, DecidableEq

/-- Explicit reduction ordering for backward accumulation tiles. -/
inductive BwdOrder where
  /-- Within any overlapping query row, tiles are ordered left-to-right by key. -/
  | kMajor
  /-- Within any overlapping key column, tiles are ordered top-to-bottom by query. -/
  | qMajor
  deriving Repr, BEq, DecidableEq

/-- Candidate tile plan for one head (replicated identically across `batch * heads`). -/
structure A01Plan where
  tileM : Nat
  tileN : Nat
  fwdTiles : List Tile2D
  bwdTiles : List Tile2D
  recomputeForwardScores : Bool
  bwdOrder : BwdOrder
  deriving Repr, BEq, DecidableEq

/-- Allowed tile side lengths. -/
def tileDimAllowed (d : Nat) : Bool :=
  d == 16 || d == 32 || d == 64

/-- Total valid causal `(q, k)` pairs with `0 ≤ k ≤ q < n`. -/
def tri (n : Nat) : Nat :=
  n * (n + 1) / 2

def causalPairCount (seqLen : Nat) : Nat :=
  tri seqLen

/-- Membership of pair `(q, k)` in tile rectangle `t`. -/
def coversPair (t : Tile2D) (q k : Nat) : Bool :=
  Nat.ble t.qStart q && Nat.blt q t.qEnd && Nat.ble t.kStart k && Nat.blt k t.kEnd

/-- Disjointness of two half-open axis-aligned rectangles. -/
def tilesDisjoint (a b : Tile2D) : Bool :=
  Nat.ble a.qEnd b.qStart || Nat.ble b.qEnd a.qStart ||
  Nat.ble a.kEnd b.kStart || Nat.ble b.kEnd a.kStart

/-- Pairwise disjointness over a list of tiles. -/
def tilesPairwiseDisjoint : List Tile2D → Bool
  | [] => true
  | t :: ts => ts.all (fun u => tilesDisjoint t u) && tilesPairwiseDisjoint ts

/-- Key-major order check: whenever two tiles overlap in query rows, the earlier
    tile lies strictly to the left in key columns. -/
def keyOrderPair (a b : Tile2D) : Bool :=
  if Nat.blt a.qStart b.qEnd && Nat.blt b.qStart a.qEnd then
    Nat.ble a.kEnd b.kStart
  else
    true

/-- Query-major order check: whenever two tiles overlap in key columns, the earlier
    tile lies strictly above in query rows. -/
def queryOrderPair (a b : Tile2D) : Bool :=
  if Nat.blt a.kStart b.kEnd && Nat.blt b.kStart a.kEnd then
    Nat.ble a.qEnd b.qStart
  else
    true

def tilesOrderedWith (rel : Tile2D → Tile2D → Bool) : List Tile2D → Bool
  | [] => true
  | t :: ts => ts.all (fun u => rel t u) && tilesOrderedWith rel ts

def tilesKeyOrdered (tiles : List Tile2D) : Bool :=
  tilesOrderedWith keyOrderPair tiles

def bwdTilesOrdered (order : BwdOrder) (tiles : List Tile2D) : Bool :=
  match order with
  | .kMajor => tilesOrderedWith keyOrderPair tiles
  | .qMajor => tilesOrderedWith queryOrderPair tiles

/-- Validity of a single tile against `seqLen`, nominal `(tileM, tileN)`.
    `kStart < qEnd` enforces skipping fully masked upper-triangle tiles. -/
def tileValid (seqLen tileM tileN : Nat) (t : Tile2D) : Bool :=
  Nat.blt t.qStart t.qEnd &&
  Nat.blt t.kStart t.kEnd &&
  Nat.ble t.qEnd seqLen &&
  Nat.ble t.kEnd seqLen &&
  Nat.blt t.kStart t.qEnd &&
  tileDimAllowed (t.qEnd - t.qStart) &&
  tileDimAllowed (t.kEnd - t.kStart) &&
  Nat.ble (t.qEnd - t.qStart) tileM &&
  Nat.ble (t.kEnd - t.kStart) tileN

/-- Number of valid causal keys covered by tile `t` on query row `q`. -/
def rowCausalOverlap (t : Tile2D) (q : Nat) : Nat :=
  if t.qStart ≤ q ∧ q < t.qEnd then
    min t.kEnd (q + 1) - t.kStart
  else
    0

/-- Closed-form O(1) count of valid causal pairs `(q, k)` with `k ≤ q` in tile `t`. -/
def tileCausalPairs (t : Tile2D) : Nat :=
  if t.qEnd ≤ t.qStart ∨ t.kEnd ≤ t.kStart then
    0
  else
    let a := max t.qStart t.kStart - t.kStart
    let b := min t.qEnd t.kEnd - t.kStart
    let diag := if a < b then tri b - tri a else 0
    let fullStart := max t.qStart t.kEnd
    let full := if fullStart < t.qEnd then (t.qEnd - fullStart) * (t.kEnd - t.kStart) else 0
    diag + full

/-- Dense score slots (including padded upper-triangle entries) in a tile list. -/
def tileSlots (tiles : List Tile2D) : Nat :=
  (tiles.map (fun t => (t.qEnd - t.qStart) * (t.kEnd - t.kStart))).sum

/-- Forward contraction scalar MACs per head: `Q K^T` + `P V` (`2 * slots * D`). -/
def fwdMACs (headDim : Nat) (tiles : List Tile2D) : Nat :=
  2 * tileSlots tiles * headDim

/-- Backward contraction scalar MACs per head:
    optional `Q K^T` recompute + `dO V^T` + `P^T dO` + `dS K` + `dS^T Q`. -/
def bwdMACs (headDim : Nat) (recompute : Bool) (tiles : List Tile2D) : Nat :=
  let factor := if recompute then 5 else 4
  factor * tileSlots tiles * headDim

/-- Total modelled forward+backward scalar MACs across `batch * heads`. -/
def totalTrainingMACs (spec : A01Spec) (plan : A01Plan) : Nat :=
  spec.batch * spec.heads *
    (fwdMACs spec.headDim plan.fwdTiles +
     bwdMACs spec.headDim plan.recomputeForwardScores plan.bwdTiles)

/-- Modelled per-tile SRAM working bytes:
    BF16 `Q` (`m*D*2`) + BF16 `K` (`n*D*2`) + BF16 `V` (`n*D*2`) + FP32 score/prob (`m*n*4`). -/
def tileWorkingBytes (t : Tile2D) (headDim : Nat) : Nat :=
  let m := t.qEnd - t.qStart
  let n := t.kEnd - t.kStart
  2 * m * headDim + 4 * n * headDim + 4 * m * n

/-- Exact causal lower-triangle coverage checker (O(tiles²) via finite pigeonhole). -/
def allLowerTriPairsCovered (seqLen : Nat) (tiles : List Tile2D) : Bool :=
  tiles.all (fun t => Nat.ble t.qEnd seqLen && Nat.ble t.kEnd seqLen) &&
  tilesPairwiseDisjoint tiles &&
  ((tiles.map tileCausalPairs).sum == causalPairCount seqLen)

/-- Boolean checker for the A01 training tile-plan contract. -/
def checkA01Training (spec : A01Spec) (plan : A01Plan) (cost : Nat) : Bool :=
  tileDimAllowed plan.tileM &&
  tileDimAllowed plan.tileN &&
  plan.fwdTiles.all (tileValid spec.seqLen plan.tileM plan.tileN) &&
  plan.bwdTiles.all (tileValid spec.seqLen plan.tileM plan.tileN) &&
  allLowerTriPairsCovered spec.seqLen plan.fwdTiles &&
  allLowerTriPairsCovered spec.seqLen plan.bwdTiles &&
  tilesKeyOrdered plan.fwdTiles &&
  bwdTilesOrdered plan.bwdOrder plan.bwdTiles &&
  Nat.ble (plan.fwdTiles.length + plan.bwdTiles.length) spec.maxLaunches &&
  plan.fwdTiles.all (fun t => Nat.ble (tileWorkingBytes t spec.headDim) spec.memCapBytes) &&
  plan.bwdTiles.all (fun t => Nat.ble (tileWorkingBytes t spec.headDim) spec.memCapBytes) &&
  (totalTrainingMACs spec plan == cost)

-- ============================================================================
-- Exact mathematical soundness proofs (pure core Lean 4, zero Mathlib).
-- ============================================================================

private theorem tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by
    have h1 : (n + 1) * (n + 1 + 1) = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
    rw [h1, Nat.mul_comm (n + 1) n]
  rw [h, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]

private theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [tri_succ]
    omega

private theorem nat_sum_append (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.sum_cons, ih]
    omega

private theorem range'_add_split (start a b : Nat) :
    List.range' start (a + b) = List.range' start a ++ List.range' (start + a) b := by
  induction a generalizing start with
  | zero => simp [List.range']
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1, List.range'_succ, List.range'_succ, List.cons_append, ih (start + 1)]
    have h2 : start + 1 + a = start + (a + 1) := by omega
    rw [h2]

private theorem range_sum_succ (n : Nat) :
    ((List.range n).map (fun q => q + 1)).sum = tri n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [List.range_succ, List.map_append, nat_sum_append, ih, tri_succ]
    simp

private theorem sum_range_shift (a b : Nat) (h : a ≤ b) :
    ((List.range' a (b - a)).map (fun q => q + 1)).sum = tri b - tri a := by
  induction h with
  | refl => simp [List.range']
  | @step m hm ih =>
    have hm' : a ≤ m := hm
    have hsub : m + 1 - a = (m - a) + 1 := by omega
    rw [hsub, range'_add_split a (m - a) 1, List.map_append, nat_sum_append, ih,
        Nat.succ_eq_add_one, tri_succ]
    have hadd : a + (m - a) = m := by omega
    have hle : tri a ≤ tri m := tri_mono hm'
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
               List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_mul, hadd]
    omega

private theorem sum_range'_const (start len c : Nat) :
    ((List.range' start len).map (fun _ => c)).sum = len * c := by
  induction len generalizing start with
  | zero => simp [List.range']
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (start + 1)]
    rw [Nat.succ_mul]
    omega

private theorem sum_range'_zero (start len : Nat) :
    ((List.range' start len).map (fun _ => (0 : Nat))).sum = 0 := by
  rw [sum_range'_const, Nat.mul_zero]

private theorem sum_range'_add (start a b : Nat) (f : Nat → Nat) :
    ((List.range' start (a + b)).map f).sum =
      ((List.range' start a).map f).sum + ((List.range' (start + a) b).map f).sum := by
  rw [range'_add_split, List.map_append, nat_sum_append]

private theorem sum_range'_congr (start len : Nat) (f g : Nat → Nat)
    (h : ∀ q, start ≤ q → q < start + len → f q = g q) :
    ((List.range' start len).map f).sum = ((List.range' start len).map g).sum := by
  induction len generalizing start with
  | zero => simp [List.range']
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have h0 := h start (Nat.le_refl _) (by omega)
    have hrest := ih (start + 1) (fun q h1 h2 => h q (by omega) (by omega))
    rw [h0, hrest]

private theorem sum_rowCausalOverlap_eq_tileCausalPairs (seqLen : Nat) (t : Tile2D)
    (hqEnd : t.qEnd ≤ seqLen) :
    ((List.range seqLen).map (rowCausalOverlap t)).sum = tileCausalPairs t := by
  by_cases hempty : t.qEnd ≤ t.qStart ∨ t.kEnd ≤ t.kStart
  · unfold tileCausalPairs
    rw [if_pos hempty]
    have hzero : ∀ q, rowCausalOverlap t q = 0 := by
      intro q
      unfold rowCausalOverlap
      split
      · cases hempty with
        | inl hq => omega
        | inr hk => omega
      · rfl
    rw [List.range_eq_range', sum_range'_congr 0 seqLen _ (fun _ => 0) (fun q _ _ => hzero q)]
    exact sum_range'_zero 0 seqLen
  · unfold tileCausalPairs
    rw [if_neg hempty]
    have hqlt : t.qStart < t.qEnd := by omega
    have hklt : t.kStart < t.kEnd := by omega
    have hseq : seqLen = t.qStart + (t.qEnd - t.qStart) + (seqLen - t.qEnd) := by omega
    rw [List.range_eq_range', hseq, sum_range'_add, sum_range'_add]
    have hpre : ((List.range' 0 t.qStart).map (rowCausalOverlap t)).sum = 0 := by
      rw [sum_range'_congr 0 t.qStart _ (fun _ => 0) (fun q _ hlt => by
        unfold rowCausalOverlap; rw [if_neg (by omega)])]
      exact sum_range'_zero _ _
    have hpost : ((List.range' t.qEnd (seqLen - t.qEnd)).map
        (rowCausalOverlap t)).sum = 0 := by
      rw [sum_range'_congr _ _ _ (fun _ => 0) (fun q hge _ => by
        unfold rowCausalOverlap; rw [if_neg (by omega)])]
      exact sum_range'_zero _ _
    have hstart1 : 0 + t.qStart = t.qStart := Nat.zero_add _
    have hstart2 : 0 + (t.qStart + (t.qEnd - t.qStart)) = t.qEnd := by omega
    rw [hpre, hstart1, hstart2, hpost, Nat.zero_add, Nat.add_zero]
    -- Now split `[t.qStart, t.qEnd)` at `lo = max qStart kStart` and `mid = min qEnd kEnd`
    -- (clamped to `[qStart, qEnd]`).
    let lo := min t.qEnd (max t.qStart t.kStart)
    let mid := max t.qStart (min t.qEnd t.kEnd)
    let fs := max t.qStart t.kEnd
    have hsplit_len : t.qEnd - t.qStart = (lo - t.qStart) + ((mid - lo) + (t.qEnd - mid)) := by
      omega
    -- Rewrite the three pieces: below kStart (0), diagonal ramp, and full width.
    have hmid_val :
        ((List.range' t.qStart (t.qEnd - t.qStart)).map (rowCausalOverlap t)).sum =
          ((List.range' t.qStart (t.qEnd - t.qStart)).map
            (fun q => min t.kEnd (q + 1) - t.kStart)).sum := by
      apply sum_range'_congr
      intro q h1 h2
      unfold rowCausalOverlap
      rw [if_pos ⟨h1, by omega⟩]
    rw [hmid_val]
    have hcut1 : t.qEnd - t.qStart = (min t.qEnd (max t.qStart t.kStart) - t.qStart) +
        (t.qEnd - min t.qEnd (max t.qStart t.kStart)) := by omega
    rw [hcut1, sum_range'_add]
    have hp1 : ((List.range' t.qStart (min t.qEnd (max t.qStart t.kStart) - t.qStart)).map
        (fun q => min t.kEnd (q + 1) - t.kStart)).sum = 0 := by
      rw [sum_range'_congr _ _ _ (fun _ => 0) (fun q _ hlt => by dsimp only; omega)]
      exact sum_range'_zero _ _
    rw [hp1, Nat.zero_add]
    by_cases hdiag_nonempty : max t.qStart t.kStart < min t.qEnd t.kEnd
    · -- Tile intersects diagonal band `[max q0 k0, min q1 k1)`.
      have hlo : min t.qEnd (max t.qStart t.kStart) = max t.qStart t.kStart := by omega
      have hstart : t.qStart + (max t.qStart t.kStart - t.qStart) = max t.qStart t.kStart := by omega
      rw [hlo, hstart]
      have hcut2 : t.qEnd - max t.qStart t.kStart =
          (min t.qEnd t.kEnd - max t.qStart t.kStart) + (t.qEnd - min t.qEnd t.kEnd) := by omega
      rw [hcut2, sum_range'_add]
      have hdiag : ((List.range' (max t.qStart t.kStart)
            (min t.qEnd t.kEnd - max t.qStart t.kStart)).map
            (fun q => min t.kEnd (q + 1) - t.kStart)).sum =
          tri (min t.qEnd t.kEnd - t.kStart) - tri (max t.qStart t.kStart - t.kStart) := by
        let a := max t.qStart t.kStart - t.kStart
        let b := min t.qEnd t.kEnd - t.kStart
        have hab : a ≤ b := by omega
        have hlen_eq : min t.qEnd t.kEnd - max t.qStart t.kStart = b - a := by omega
        have heq_shift : ∀ len s,
            ((List.range' (t.kStart + s) len).map (fun q => q + 1 - t.kStart)).sum =
              ((List.range' s len).map (fun r => r + 1)).sum := by
          intro len
          induction len with
          | zero => intro s; simp [List.range']
          | succ len ih =>
            intro s
            rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons,
                List.sum_cons, List.sum_cons]
            have h1 : t.kStart + s + 1 - t.kStart = s + 1 := by omega
            have h2 : t.kStart + s + 1 = t.kStart + (s + 1) := by omega
            rw [h1, h2, ih (s + 1)]
        rw [sum_range'_congr _ _ _ (fun q => q + 1 - t.kStart) (fun q _ hlt => by dsimp only; omega)]
        have hks : max t.qStart t.kStart = t.kStart + a := by omega
        rw [hlen_eq, hks, heq_shift, sum_range_shift a b hab]
        change tri b - tri a = tri b - tri (t.kStart + a - t.kStart)
        rw [Nat.add_sub_cancel_left]
      have hfull_eq : ((List.range' (max t.qStart t.kStart + (min t.qEnd t.kEnd - max t.qStart t.kStart))
            (t.qEnd - min t.qEnd t.kEnd)).map
            (fun q => min t.kEnd (q + 1) - t.kStart)).sum =
          if max t.qStart t.kEnd < t.qEnd then (t.qEnd - max t.qStart t.kEnd) * (t.kEnd - t.kStart) else 0 := by
        have hadd : max t.qStart t.kStart + (min t.qEnd t.kEnd - max t.qStart t.kStart) =
            min t.qEnd t.kEnd := by omega
        rw [hadd]
        by_cases hf : max t.qStart t.kEnd < t.qEnd
        · rw [if_pos hf]
          have hmin : min t.qEnd t.kEnd = t.kEnd := by omega
          have hmax : max t.qStart t.kEnd = t.kEnd := by omega
          rw [hmin, hmax]
          rw [sum_range'_congr _ _ _ (fun _ => t.kEnd - t.kStart) (fun q hge _ => by dsimp only; omega)]
          exact sum_range'_const _ _ _
        · rw [if_neg hf]
          have hlen0 : t.qEnd - min t.qEnd t.kEnd = 0 := by omega
          rw [hlen0]; simp [List.range']
      have hif_diag : max t.qStart t.kStart - t.kStart < min t.qEnd t.kEnd - t.kStart := by omega
      dsimp only
      rw [hdiag, hfull_eq, if_pos hif_diag]
    · -- No diagonal segment: either strictly upper (`qEnd ≤ kStart`) or strictly lower (`kEnd ≤ qStart`).
      have hnot_diag : ¬ (max t.qStart t.kStart - t.kStart < min t.qEnd t.kEnd - t.kStart) := by omega
      dsimp only
      rw [if_neg hnot_diag, Nat.zero_add]
      by_cases hf : max t.qStart t.kEnd < t.qEnd
      · rw [if_pos hf]
        have hmin : min t.qEnd (max t.qStart t.kStart) = t.qStart := by omega
        have hmax : max t.qStart t.kEnd = t.qStart := by omega
        rw [hmin, hmax, Nat.sub_self, Nat.add_zero]
        rw [sum_range'_congr _ _ _ (fun _ => t.kEnd - t.kStart) (fun q hge _ => by dsimp only; omega)]
        exact sum_range'_const _ _ _
      · rw [if_neg hf]
        have hlen0 : t.qEnd - min t.qEnd (max t.qStart t.kStart) = 0 := by omega
        rw [hlen0]; simp [List.range']

private theorem range_countP_interval (n a b : Nat) (hb : b ≤ n) :
    (List.range n).countP (fun k => Nat.ble a k && Nat.blt k b) = b - a := by
  induction n generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, Nat.add_zero]
    by_cases hbn : b ≤ n
    · rw [ih b hbn]
      have hfalse : (Nat.ble a n && Nat.blt n b) = false := by
        cases h1 : Nat.ble a n <;> cases h2 : Nat.blt n b
        · rfl
        · have := Nat.blt_eq.mp h2; omega
        · rfl
        · have := Nat.blt_eq.mp h2; omega
      simp [hfalse]
    · have hbeq : b = n + 1 := by omega
      subst hbeq
      have hlt_eq : Nat.blt n (n + 1) = true := Nat.blt_eq.mpr (by omega)
      rw [hlt_eq, Bool.and_true]
      have hcongr : (List.range n).countP (fun k => Nat.ble a k && Nat.blt k (n + 1)) =
          (List.range n).countP (fun k => Nat.ble a k && Nat.blt k n) := by
        apply List.countP_congr
        intro k hk
        rw [List.mem_range] at hk
        have h1 : Nat.blt k (n + 1) = true := Nat.blt_eq.mpr (by omega)
        have h2 : Nat.blt k n = true := Nat.blt_eq.mpr hk
        simp [h1, h2]
      rw [hcongr, ih n (Nat.le_refl n)]
      by_cases han : a ≤ n
      · rw [Nat.ble_eq.mpr han]; simp; omega
      · have hble_f : Nat.ble a n = false := by
          cases h : Nat.ble a n
          · rfl
          · have := Nat.le_of_ble_eq_true h; omega
        rw [hble_f]; simp; omega

private theorem countP_coversPair_row (t : Tile2D) (q : Nat) :
    (List.range (q + 1)).countP (fun k => coversPair t q k) = rowCausalOverlap t q := by
  unfold coversPair rowCausalOverlap
  by_cases hq : t.qStart ≤ q ∧ q < t.qEnd
  · rw [if_pos hq]
    have h1 : Nat.ble t.qStart q = true := Nat.ble_eq.mpr hq.1
    have h2 : Nat.blt q t.qEnd = true := Nat.blt_eq.mpr hq.2
    have hcongr : (List.range (q + 1)).countP
        (fun k => Nat.ble t.qStart q && Nat.blt q t.qEnd && Nat.ble t.kStart k && Nat.blt k t.kEnd) =
        (List.range (q + 1)).countP
        (fun k => Nat.ble t.kStart k && Nat.blt k (min t.kEnd (q + 1))) := by
      apply List.countP_congr
      intro k hk
      rw [List.mem_range] at hk
      rw [h1, h2, Bool.true_and, Bool.true_and]
      have hmin_eq : Nat.blt k t.kEnd = Nat.blt k (min t.kEnd (q + 1)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Nat.blt_eq]
        omega
      rw [hmin_eq]
    rw [hcongr]
    exact range_countP_interval (q + 1) t.kStart (min t.kEnd (q + 1)) (Nat.min_le_right _ _)
  · rw [if_neg hq]
    have hf : (Nat.ble t.qStart q && Nat.blt q t.qEnd) = false := by
      cases h1 : Nat.ble t.qStart q <;> cases h2 : Nat.blt q t.qEnd
      · rfl
      · rfl
      · rfl
      · have a := Nat.le_of_ble_eq_true h1
        have b := Nat.blt_eq.mp h2
        exact absurd ⟨a, b⟩ hq
    have hcongr : (List.range (q + 1)).countP
        (fun k => Nat.ble t.qStart q && Nat.blt q t.qEnd && Nat.ble t.kStart k && Nat.blt k t.kEnd) = 0 := by
      apply List.countP_eq_zero.mpr
      intro k _
      simp [hf]
    exact hcongr

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_countP_eq_sum_overlap (tiles : List Tile2D) (q : Nat) :
    ((List.range (q + 1)).map (fun k => tiles.countP (fun t => coversPair t q k))).sum =
      (tiles.map (fun t => rowCausalOverlap t q)).sum := by
  induction tiles with
  | nil =>
    simp only [List.countP_nil, List.map_nil, List.sum_nil]
    rw [List.range_eq_range', sum_range'_zero]
  | cons t ts ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    have hsplit := sum_map_add (List.range (q + 1))
      (fun k => ts.countP (fun u => coversPair u q k))
      (fun k => if coversPair t q k then 1 else 0)
    rw [hsplit, ih]
    have hif : ((List.range (q + 1)).map (fun k => if coversPair t q k then 1 else 0)).sum =
        (List.range (q + 1)).countP (fun k => coversPair t q k) := by
      induction (List.range (q + 1)) with
      | nil => simp
      | cons k ks ihk =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ihk]
        cases coversPair t q k <;> simp <;> omega
    rw [hif, countP_coversPair_row]
    omega

private theorem sum_rows_eq_sum_tiles (seqLen : Nat) (tiles : List Tile2D)
    (hbounds : ∀ t ∈ tiles, t.qEnd ≤ seqLen) :
    ((List.range seqLen).map (fun q => (tiles.map (fun t => rowCausalOverlap t q)).sum)).sum =
      (tiles.map tileCausalPairs).sum := by
  induction tiles with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [List.range_eq_range', sum_range'_zero]
  | cons t ts ih =>
    have ht : t.qEnd ≤ seqLen := hbounds t (List.mem_cons_self _ _)
    have hts : ∀ u ∈ ts, u.qEnd ≤ seqLen := fun u hu => hbounds u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add, sum_rowCausalOverlap_eq_tileCausalPairs seqLen t ht, ih hts]

private theorem disjoint_excludes_both (a b : Tile2D) (q k : Nat)
    (hd : tilesDisjoint a b = true) (ha : coversPair a q k = true) :
    coversPair b q k = false := by
  simp only [coversPair, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ha
  simp only [tilesDisjoint, Bool.or_eq_true, Nat.ble_eq] at hd
  cases hb : coversPair b q k
  · rfl
  · simp only [coversPair, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb
    omega

private theorem pairwiseDisjoint_countP_le_one (tiles : List Tile2D) (q k : Nat)
    (hd : tilesPairwiseDisjoint tiles = true) :
    tiles.countP (fun t => coversPair t q k) ≤ 1 := by
  induction tiles with
  | nil => simp
  | cons t ts ih =>
    simp only [tilesPairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at hd
    obtain ⟨hall, hrest⟩ := hd
    rw [List.countP_cons]
    cases ht : coversPair t q k
    · simpa using ih hrest
    · have hzero : ts.countP (fun u => coversPair u q k) = 0 := by
        apply List.countP_eq_zero.mpr
        intro u hu
        simp [disjoint_excludes_both t u q k (hall u hu) ht]
      simp [hzero]

private theorem list_sum_eq_cap {α : Type} (xs : List α) (f cap : α → Nat)
    (hle : ∀ a ∈ xs, f a ≤ cap a)
    (hsum : (xs.map f).sum = (xs.map cap).sum) :
    ∀ a ∈ xs, f a = cap a := by
  induction xs with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    have hx_le : f x ≤ cap x := hle x (List.mem_cons_self _ _)
    have hxs_le : ∀ a ∈ xs, f a ≤ cap a := fun a ha => hle a (List.mem_cons_of_mem _ ha)
    have hsum_le : (xs.map f).sum ≤ (xs.map cap).sum := by
      clear hsum hx_le hle ih
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons]
        have := hxs_le y (List.mem_cons_self _ _)
        have := ihy (fun a ha => hxs_le a (List.mem_cons_of_mem _ ha))
        omega
    simp only [List.map_cons, List.sum_cons] at hsum
    have hx_eq : f x = cap x := by omega
    have hxs_eq : (xs.map f).sum = (xs.map cap).sum := by omega
    intro a ha
    cases ha with
    | head => exact hx_eq
    | tail _ hmem => exact ih hxs_le hxs_eq a hmem

/-- Soundness of `allLowerTriPairsCovered`:
    Every valid causal pair `(q, k)` with `0 ≤ k ≤ q < seqLen` is covered by
    EXACTLY ONE tile (complete lower-triangle coverage AND unique writes). -/
theorem allLowerTriPairsCovered_sound (seqLen : Nat) (tiles : List Tile2D)
    (h : allLowerTriPairsCovered seqLen tiles = true) :
    tilesPairwiseDisjoint tiles = true ∧
    (∀ q k, k ≤ q → q < seqLen → tiles.countP (fun t => coversPair t q k) = 1) := by
  simp only [allLowerTriPairsCovered, Bool.and_eq_true, List.all_eq_true,
    Nat.ble_eq, beq_iff_eq] at h
  obtain ⟨⟨hbounds, hdisj⟩, htotal⟩ := h
  refine ⟨hdisj, ?_⟩
  have hqBounds : ∀ t ∈ tiles, t.qEnd ≤ seqLen := fun t ht => (hbounds t ht).1
  let fRow := fun q => ((List.range (q + 1)).map (fun k => tiles.countP (fun t => coversPair t q k))).sum
  have hrow_le : ∀ q ∈ List.range seqLen, fRow q ≤ q + 1 := by
    intro q _
    show ((List.range (q + 1)).map (fun k => tiles.countP (fun t => coversPair t q k))).sum ≤ q + 1
    have hle1 : ∀ k ∈ List.range (q + 1), tiles.countP (fun t => coversPair t q k) ≤ 1 :=
      fun k _ => pairwiseDisjoint_countP_le_one tiles q k hdisj
    have hbound : ∀ (xs : List Nat), (∀ k ∈ xs, tiles.countP (fun t => coversPair t q k) ≤ 1) →
        (xs.map (fun k => tiles.countP (fun t => coversPair t q k))).sum ≤ xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hxs x (List.mem_cons_self _ _)
        have := ih (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
        omega
    have := hbound (List.range (q + 1)) hle1
    simpa [List.length_range] using this
  have hrow_sum : ((List.range seqLen).map fRow).sum =
      ((List.range seqLen).map (fun q => q + 1)).sum := by
    have h1 : ((List.range seqLen).map fRow).sum =
        ((List.range seqLen).map (fun q => (tiles.map (fun t => rowCausalOverlap t q)).sum)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro q _
      exact sum_countP_eq_sum_overlap tiles q
    rw [h1, sum_rows_eq_sum_tiles seqLen tiles hqBounds, htotal, range_sum_succ]
    rfl
  intro q k hkq hq
  have hq_mem : q ∈ List.range seqLen := List.mem_range.mpr hq
  have hrow_exact : fRow q = q + 1 := list_sum_eq_cap (List.range seqLen) fRow (fun q => q + 1)
    hrow_le hrow_sum q hq_mem
  have hcap_sum : ((List.range (q + 1)).map (fun _ => (1 : Nat))).sum = q + 1 := by
    rw [List.range_eq_range', sum_range'_const, Nat.mul_one]
  have hrow_eq_cap : ((List.range (q + 1)).map (fun k => tiles.countP (fun t => coversPair t q k))).sum =
      ((List.range (q + 1)).map (fun _ => (1 : Nat))).sum := by
    rw [hcap_sum]
    exact hrow_exact
  have hk_mem : k ∈ List.range (q + 1) := List.mem_range.mpr (by omega)
  exact list_sum_eq_cap (List.range (q + 1))
    (fun k => tiles.countP (fun t => coversPair t q k)) (fun _ => 1)
    (fun k' _ => pairwiseDisjoint_countP_le_one tiles q k' hdisj) hrow_eq_cap k hk_mem

/-- Soundness theorem for the full A01 training tile-plan contract. -/
theorem checkA01Training_sound (spec : A01Spec) (plan : A01Plan) (cost : Nat)
    (h : checkA01Training spec plan cost = true) :
    tileDimAllowed plan.tileM = true ∧
    tileDimAllowed plan.tileN = true ∧
    (∀ t ∈ plan.fwdTiles, tileValid spec.seqLen plan.tileM plan.tileN t = true) ∧
    (∀ t ∈ plan.bwdTiles, tileValid spec.seqLen plan.tileM plan.tileN t = true) ∧
    tilesPairwiseDisjoint plan.fwdTiles = true ∧
    tilesPairwiseDisjoint plan.bwdTiles = true ∧
    (∀ q k, k ≤ q → q < spec.seqLen → plan.fwdTiles.countP (fun t => coversPair t q k) = 1) ∧
    (∀ q k, k ≤ q → q < spec.seqLen → plan.bwdTiles.countP (fun t => coversPair t q k) = 1) ∧
    tilesKeyOrdered plan.fwdTiles = true ∧
    bwdTilesOrdered plan.bwdOrder plan.bwdTiles = true ∧
    plan.fwdTiles.length + plan.bwdTiles.length ≤ spec.maxLaunches ∧
    (∀ t ∈ plan.fwdTiles, tileWorkingBytes t spec.headDim ≤ spec.memCapBytes) ∧
    (∀ t ∈ plan.bwdTiles, tileWorkingBytes t spec.headDim ≤ spec.memCapBytes) ∧
    cost = totalTrainingMACs spec plan := by
  simp only [checkA01Training, Bool.and_eq_true, List.all_eq_true,
    Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨htm, htn⟩, hfv⟩, hbv⟩, hfcov⟩, hbcov⟩, hford⟩, hbord⟩, hlaunch⟩, hfmem⟩, hbmem⟩, hcost⟩
  obtain ⟨hfdisj, hfc⟩ := allLowerTriPairsCovered_sound spec.seqLen plan.fwdTiles hfcov
  obtain ⟨hbdisj, hbc⟩ := allLowerTriPairsCovered_sound spec.seqLen plan.bwdTiles hbcov
  exact ⟨htm, htn, hfv, hbv, hfdisj, hbdisj, hfc, hbc, hford, hbord,
         hlaunch, hfmem, hbmem, hcost.symm⟩

-- ============================================================================
-- Concrete unit check: A01-1 (`B=2, H=8, N=512, D=64`) 64×64 causal baseline.
-- ============================================================================

/-- Generate the `36` lower-triangle `64×64` tiles for `N = 512` in key-major order. -/
def baseline64Tiles (numBlocks block : Nat) : List Tile2D :=
  (List.range numBlocks).flatMap (fun bi =>
    (List.range (bi + 1)).map (fun bj =>
      { qStart := bi * block
      , qEnd := (bi + 1) * block
      , kStart := bj * block
      , kEnd := (bj + 1) * block
      }))

def a01_1Spec : A01Spec :=
  { batch := 2
  , heads := 8
  , seqLen := 512
  , headDim := 64
  , memCapBytes := 65536
  , maxLaunches := 128
  }

def a01_1BaselineTiles : List Tile2D :=
  baseline64Tiles 8 64

def a01_1BaselinePlan : A01Plan :=
  { tileM := 64
  , tileN := 64
  , fwdTiles := a01_1BaselineTiles
  , bwdTiles := a01_1BaselineTiles
  , recomputeForwardScores := true
  , bwdOrder := .kMajor
  }

theorem a01_1_baseline_tile_count : a01_1BaselineTiles.length = 36 := by decide
theorem a01_1_baseline_fwd_slots : tileSlots a01_1BaselineTiles = 147456 := by decide
theorem a01_1_baseline_causal_pairs : causalPairCount 512 = 131328 := by decide
theorem a01_1_baseline_check :
    checkA01Training a01_1Spec a01_1BaselinePlan 1056964608 = true := by decide

theorem a01_1_reject_missing_tile :
    allLowerTriPairsCovered 512 a01_1BaselineTiles.tail = false := by decide

end RaceToZero.A01Training
