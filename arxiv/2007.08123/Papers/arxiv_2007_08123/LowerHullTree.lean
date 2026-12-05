module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LowerHullGeom
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Rake-and-Compress Query Tree on 3D Lower-Hull Triangulations

This module builds the deterministic `O(k)`-time, `O(log k)`-query hierarchical search tree
(`MinQueryTree`) over any valid locally convex `ArcTri` triangulation of a convex lower-left hull
chain `H`, using binary-tree Rake-and-Compress contraction (`RCClusterTree`).

## Main definitions

* `MinQueryTree`, `MinQueryTree.queryMinM`: balanced diagonal-split query tree.
* `RCClusterTree`, `RCClusterTree.rakePassM`, `RCClusterTree.compressPassM`,
  `RCClusterTree.rcLoopM`.
* `buildMinQueryM`: deterministic `O(k)` query-tree constructor.

## Main results

* `MinQueryTree.queryMinM_spec`: worst-case `≤ height + 1` ticks exact minimization.
* `buildMinQueryM_spec`: `≤ 12 * H.size` build ticks, height `≤ 12 * Nat.log 2 H.size + 9`,
  and `≤ 12 * Nat.log 2 H.size + 10` query ticks per `(a, b)`.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

/-- Balanced query tree for shifted-product minimization over a convex chain `H`. -/
inductive MinQueryTree : Type where
  /-- Leaf storing a single triangle `(a, b, c)` of the lower-hull triangulation. -/
  | leaf (a b c : ℕ) : MinQueryTree
  /-- Internal diagonal split: descends to `qIn` if `diagonalGoInM` returns `true`, else `qOut`. -/
  | split (d : DiagInfo) (qIn qOut : MinQueryTree) : MinQueryTree

namespace MinQueryTree

/-- Height (maximum root-to-leaf edge count) of a `MinQueryTree`. -/
@[expose] def height : MinQueryTree → ℕ
  | .leaf _ _ _ => 0
  | .split _ l r => 1 + max l.height r.height

/-- Vertex set covered by a `MinQueryTree` (union of all leaf triangle vertices). -/
@[expose] def HasVertex : MinQueryTree → ℕ → Prop
  | .leaf a b c, v => v = a ∨ v = b ∨ v = c
  | .split _ l r, v => l.HasVertex v ∨ r.HasVertex v

/-- Semantic validity of a `MinQueryTree` with respect to a full triangulation `t` of `H`. -/
@[expose] def Valid (H : Array Point2D) (t : ArcTri) : MinQueryTree → Prop
  | .leaf a b c => a < H.size ∧ b < H.size ∧ c < H.size
  | .split d qIn qOut =>
      d.Valid H t ∧ qIn.Valid H t ∧ qOut.Valid H t ∧
      qIn.HasVertex d.u ∧ qIn.HasVertex d.v ∧
      qOut.HasVertex d.u ∧ qOut.HasVertex d.v ∧
      (∀ w, qIn.HasVertex w → d.u ≤ w ∧ w ≤ d.v) ∧
      (∀ w, qOut.HasVertex w → w < H.size ∧ (w ≤ d.u ∨ d.v ≤ w))

theorem hasVertex_lt {H : Array Point2D} {t : ArcTri} {q : MinQueryTree}
    (hv : q.Valid H t) {v : ℕ} (h : q.HasVertex v) : v < H.size := by
  induction q with
  | leaf a b c =>
    rcases hv with ⟨ha, hb, hc⟩
    rcases h with rfl | rfl | rfl <;> assumption
  | split d qIn qOut ihIn ihOut =>
    rcases hv with ⟨_, hvIn, hvOut, _⟩
    rcases h with h1 | h2
    · exact ihIn hvIn h1
    · exact ihOut hvOut h2

/-- Query `MinQueryTree` for `(a, b)`: descends one root-to-leaf path in `≤ height + 1` ticks. -/
noncomputable def queryMinM (H : Array Point2D) (a b : ℝ) : MinQueryTree → TimeM ℕ ℕ
  | .leaf a' b' c' => do
    TimeM.tick 1
    let g := fun p ↦ diagramFn p (a, b)
    let best1 := if g H[a']! ≤ g H[b']! then a' else b'
    pure (if g H[best1]! ≤ g H[c']! then best1 else c')
  | .split d qIn qOut => do
    let goIn ← diagonalGoInM H d a b
    if goIn then queryMinM H a b qIn else queryMinM H a b qOut

/-- Exact correctness and worst-case time bound of `MinQueryTree.queryMinM`. -/
theorem queryMinM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {t : ArcTri} (hvt : t.Valid H.size 0 (H.size - 1)) (hloc : t.LocallyConvex H)
    {q : MinQueryTree} (hvq : q.Valid H t) (a b : ℝ)
    (hmin : ∃ pStar, q.HasVertex pStar ∧
      ∀ w, w < H.size → diagramFn H[pStar]! (a, b) ≤ diagramFn H[w]! (a, b)) :
    let ans := (q.queryMinM H a b).ret
    ans < H.size ∧
    (∀ w, w < H.size → diagramFn H[ans]! (a, b) ≤ diagramFn H[w]! (a, b)) ∧
    (q.queryMinM H a b).time ≤ q.height + 1 := by
  induction q with
  | leaf a' b' c' =>
    rcases hvq with ⟨ha', hb', hc'⟩
    obtain ⟨pStar, hpS, hpMin⟩ := hmin
    simp only [queryMinM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero, height]
    refine ⟨by split_ifs <;> assumption, ?_, le_rfl⟩
    intro w hw
    set ans := if diagramFn H[if diagramFn H[a']! (a, b) ≤ diagramFn H[b']! (a, b)
        then a' else b']! (a, b) ≤ diagramFn H[c']! (a, b)
      then if diagramFn H[a']! (a, b) ≤ diagramFn H[b']! (a, b) then a' else b' else c'
    have hle_all : diagramFn H[ans]! (a, b) ≤ diagramFn H[a']! (a, b) ∧
        diagramFn H[ans]! (a, b) ≤ diagramFn H[b']! (a, b) ∧
        diagramFn H[ans]! (a, b) ≤ diagramFn H[c']! (a, b) := by
      simp only [ans]; split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩
    have hpS_le : diagramFn H[ans]! (a, b) ≤ diagramFn H[pStar]! (a, b) := by
      rcases hpS with rfl | rfl | rfl
      · exact hle_all.1
      · exact hle_all.2.1
      · exact hle_all.2.2
    exact hpS_le.trans (hpMin w hw)
  | split d qIn qOut ihIn ihOut =>
    rcases hvq with ⟨hd, hvIn, hvOut, huIn, hvIn', huOut, hvOut', hsubIn, hsubOut⟩
    obtain ⟨pStar, hpS, hpMin⟩ := hmin
    have hor := diagonal_oracle_sound hH hvt hloc hd a b
    dsimp only at hor
    set pE := if diagramFn H[d.u]! (a, b) ≤ diagramFn H[d.v]! (a, b) then d.u else d.v
    have hpE_in : qIn.HasVertex pE := by
      simp only [pE]
      split_ifs
      · exact huIn
      · exact hvIn'
    have hpE_out : qOut.HasVertex pE := by
      simp only [pE]
      split_ifs
      · exact huOut
      · exact hvOut'
    simp only [queryMinM, TimeM.ret_bind, TimeM.time_bind, height]
    cases hgo : (diagonalGoInM H d a b).ret with
    | true =>
      have hminIn : ∃ p, qIn.HasVertex p ∧
          ∀ w, w < H.size → diagramFn H[p]! (a, b) ≤ diagramFn H[w]! (a, b) := by
        rcases hpS with h1 | h2
        · exact ⟨pStar, h1, hpMin⟩
        · have hout := hsubOut pStar h2
          have hle := hor.2.1 hgo pStar hout.1 hout.2
          exact ⟨pE, hpE_in, fun w hw ↦ hle.trans (hpMin w hw)⟩
      have hrec := ihIn hvIn hminIn
      simp only [↓reduceIte]
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      have := hor.1; have := hrec.2.2; omega
    | false =>
      have hminOut : ∃ p, qOut.HasVertex p ∧
          ∀ w, w < H.size → diagramFn H[p]! (a, b) ≤ diagramFn H[w]! (a, b) := by
        rcases hpS with h1 | h2
        · have hin := hsubIn pStar h1
          have hle := hor.2.2 hgo pStar hin.1 hin.2
          exact ⟨pE, hpE_out, fun w hw ↦ hle.trans (hpMin w hw)⟩
        · exact ⟨pStar, h2, hpMin⟩
      have hrec := ihOut hvOut hminOut
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      have := hor.1; have := hrec.2.2; omega

end MinQueryTree

/-- Non-nested contracted dual binary tree used during Rake-and-Compress: each node holds a
cluster `MinQueryTree` and `0`, `1` (left or right), or `2` child subtrees tagged with their
separating internal `DiagInfo`. -/
inductive RCClusterTree : Type where
  /-- Leaf cluster (0 children). -/
  | leaf (q : MinQueryTree) : RCClusterTree
  /-- Single left child subtree across diagonal `d`. -/
  | oneL (q : MinQueryTree) (d : DiagInfo) (l : RCClusterTree) : RCClusterTree
  /-- Single right child subtree across diagonal `d`. -/
  | oneR (q : MinQueryTree) (d : DiagInfo) (r : RCClusterTree) : RCClusterTree
  /-- Two disjoint child subtrees across diagonals `dL` and `dR` (`dL.v ≤ dR.u`). -/
  | two (q : MinQueryTree) (dL : DiagInfo) (l : RCClusterTree)
      (dR : DiagInfo) (r : RCClusterTree) : RCClusterTree

namespace RCClusterTree

/-- Number of cluster nodes in an `RCClusterTree`. -/
@[expose] def size : RCClusterTree → ℕ
  | .leaf _ => 1
  | .oneL _ _ l => 1 + l.size
  | .oneR _ _ r => 1 + r.size
  | .two _ _ l _ r => 1 + l.size + r.size

/-- Number of leaves in an `RCClusterTree`. -/
@[expose] def leaves : RCClusterTree → ℕ
  | .leaf _ => 1
  | .oneL _ _ l => l.leaves
  | .oneR _ _ r => r.leaves
  | .two _ _ l _ r => l.leaves + r.leaves

/-- Maximum `MinQueryTree.height` across all clusters in an `RCClusterTree`. -/
@[expose] def maxH : RCClusterTree → ℕ
  | .leaf q => q.height
  | .oneL q _ l => max q.height l.maxH
  | .oneR q _ r => max q.height r.maxH
  | .two q _ l _ r => max q.height (max l.maxH r.maxH)

/-- Root cluster of an `RCClusterTree`. -/
@[expose] def rootQ : RCClusterTree → MinQueryTree
  | .leaf q => q
  | .oneL q _ _ => q
  | .oneR q _ _ => q
  | .two q _ _ _ _ => q

/-- All vertices contained anywhere in an `RCClusterTree`. -/
@[expose] def HasVertex : RCClusterTree → ℕ → Prop
  | .leaf q, v => q.HasVertex v
  | .oneL q _ l, v => q.HasVertex v ∨ l.HasVertex v
  | .oneR q _ r, v => q.HasVertex v ∨ r.HasVertex v
  | .two q _ l _ r, v => q.HasVertex v ∨ l.HasVertex v ∨ r.HasVertex v

/-- Child-edge invariant between parent cluster `q` on `[lo, hi]` and child `c` across `d`. -/
@[expose] def EdgeValid (H : Array Point2D) (t : ArcTri) (q : MinQueryTree) (lo hi : ℕ)
    (d : DiagInfo) (c : RCClusterTree) : Prop :=
  d.Valid H t ∧ lo ≤ d.u ∧ d.v ≤ hi ∧
  q.HasVertex d.u ∧ q.HasVertex d.v ∧
  c.rootQ.HasVertex d.u ∧ c.rootQ.HasVertex d.v ∧
  (∀ w, q.HasVertex w → w ≤ d.u ∨ d.v ≤ w)

/-- Subtree invariant for `RCClusterTree`. -/
@[expose] def Valid (H : Array Point2D) (t : ArcTri) : RCClusterTree → ℕ → ℕ → Prop
  | .leaf q, lo, hi =>
      q.Valid H t ∧ (∀ w, q.HasVertex w → lo ≤ w ∧ w ≤ hi)
  | .oneL q d l, lo, hi =>
      q.Valid H t ∧ (∀ w, q.HasVertex w → lo ≤ w ∧ w ≤ hi) ∧
      EdgeValid H t q lo hi d l ∧ l.Valid H t d.u d.v
  | .oneR q d r, lo, hi =>
      q.Valid H t ∧ (∀ w, q.HasVertex w → lo ≤ w ∧ w ≤ hi) ∧
      EdgeValid H t q lo hi d r ∧ r.Valid H t d.u d.v
  | .two q dL l dR r, lo, hi =>
      q.Valid H t ∧ (∀ w, q.HasVertex w → lo ≤ w ∧ w ≤ hi) ∧
      EdgeValid H t q lo hi dL l ∧ EdgeValid H t q lo hi dR r ∧
      dL.v ≤ dR.u ∧ l.Valid H t dL.u dL.v ∧ r.Valid H t dR.u dR.v

theorem size_pos (c : RCClusterTree) : 1 ≤ c.size := by
  cases c <;> simp [size]
  omega

theorem leaves_pos (c : RCClusterTree) : 1 ≤ c.leaves := by
  induction c with
  | leaf _ => simp [leaves]
  | oneL _ _ _ ih => exact ih
  | oneR _ _ _ ih => exact ih
  | two _ _ _ _ _ ihL ihR => simp only [leaves]; omega

theorem leaves_le_size (c : RCClusterTree) : c.leaves ≤ c.size := by
  induction c with
  | leaf _ => simp [leaves, size]
  | oneL _ _ _ ih => simp only [leaves, size]; omega
  | oneR _ _ _ ih => simp only [leaves, size]; omega
  | two _ _ _ _ _ ihL ihR => simp only [leaves, size]; omega

theorem rootQ_valid {H : Array Point2D} {t : ArcTri} {c : RCClusterTree} {lo hi : ℕ}
    (hv : c.Valid H t lo hi) : c.rootQ.Valid H t := by
  cases c <;> exact hv.1

theorem rootQ_bounds {H : Array Point2D} {t : ArcTri} {c : RCClusterTree} {lo hi : ℕ}
    (hv : c.Valid H t lo hi) : ∀ w, c.rootQ.HasVertex w → lo ≤ w ∧ w ≤ hi := by
  cases c with
  | leaf _ => exact hv.2
  | oneL _ _ _ => exact hv.2.1
  | oneR _ _ _ => exact hv.2.1
  | two _ _ _ _ _ => exact hv.2.1

/-- Convert an `ArcTri` into an initial `RCClusterTree` in linear time. -/
def ofArcTriM : ArcTri → TimeM ℕ (Option RCClusterTree)
  | .edge _ _ => do TimeM.tick 1; pure none
  | .tri l m r L R => do
    TimeM.tick 1
    let cL ← ofArcTriM L
    let cR ← ofArcTriM R
    let q := MinQueryTree.leaf l m r
    match L, cL, R, cR with
    | .tri _ mL _ _ _, some cl, .tri _ mR _ _ _, some cr =>
      pure (some (.two q { u := l, v := m, wIn := mL, wOut := r } cl
        { u := m, v := r, wIn := mR, wOut := l } cr))
    | .tri _ mL _ _ _, some cl, _, _ =>
      pure (some (.oneL q { u := l, v := m, wIn := mL, wOut := r } cl))
    | _, _, .tri _ mR _ _ _, some cr =>
      pure (some (.oneR q { u := m, v := r, wIn := mR, wOut := l } cr))
    | _, _, _, _ => pure (some (.leaf q))

/-- Exact specification of `ofArcTriM`. -/
theorem ofArcTriM_correct {H : Array Point2D} {tFull : ArcTri} :
    ∀ (t : ArcTri) (l r : ℕ), t.Valid H.size l r →
      (∀ a b c, t.HasTri a b c → tFull.HasTri a b c) →
      (ofArcTriM t).time ≤ 2 * t.numTris + 1 ∧
      match t with
      | .edge _ _ => (ofArcTriM t).ret = none
      | .tri l' m' r' _ _ =>
          ∃ c, (ofArcTriM t).ret = some c ∧
            c.size = t.numTris ∧ c.maxH = 0 ∧
            c.Valid H tFull l r ∧
            c.rootQ = .leaf l' m' r' ∧
            (∀ w, l ≤ w → w ≤ r → c.HasVertex w) := by
  intro t
  induction t with
  | edge l' r' => intro l r _ _; simp [ofArcTriM, ArcTri.numTris_edge]
  | tri l' m' r' L R ihL ihR =>
    intro l r hv hsub
    rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
    have hsubL : ∀ a b c, L.HasTri a b c → tFull.HasTri a b c :=
      fun a b c h ↦ hsub a b c (Or.inr (Or.inl h))
    have hsubR : ∀ a b c, R.HasTri a b c → tFull.HasTri a b c :=
      fun a b c h ↦ hsub a b c (Or.inr (Or.inr h))
    have hL := ihL l' m' hvL hsubL
    have hR := ihR m' r' hvR hsubR
    have hroot : tFull.HasTri l' m' r' := hsub l' m' r' (Or.inl ⟨rfl, rfl, rfl⟩)
    have hqv : (MinQueryTree.leaf l' m' r').Valid H tFull := ⟨by omega, by omega, hrk⟩
    have hqb : ∀ w, (MinQueryTree.leaf l' m' r').HasVertex w → l' ≤ w ∧ w ≤ r' :=
      fun w hw ↦ by rcases hw with rfl | rfl | rfl <;> omega
    cases L with
    | edge lL rL =>
      rcases hvL with ⟨_, _, h1L, _⟩
      cases R with
      | edge lR rR =>
        rcases hvR with ⟨_, _, h1R, _⟩
        rw [ofArcTriM]
        simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
          TimeM.ret_pure]
        have htL := hL.1; have htR := hR.1
        refine ⟨by rw [ArcTri.numTris_tri]; omega, .leaf (.leaf l' m' r'), rfl,
          by simp [size, ArcTri.numTris_edge, ArcTri.numTris_tri], rfl, ⟨hqv, hqb⟩, rfl, ?_⟩
        intro w hlw hwr
        change w = l' ∨ w = m' ∨ w = r'; omega
      | tri lR mR rR RL RR =>
        obtain ⟨cr, hcr_eq, hcr_sz, hcr_h, hcr_v, hcr_r, hcr_cov⟩ := hR.2
        rcases hvR with ⟨hlR, hrR, hlmR, hmRr, _, _, _⟩
        subst lR; subst rR
        have hdR : ({ u := m', v := r', wIn := mR, wOut := l' } : DiagInfo).Valid H tFull :=
          ⟨hlmR, hmRr, hrk, show l' < H.size by omega, Or.inl hlm,
            hsubR m' mR r' (Or.inl ⟨rfl, rfl, rfl⟩), by simpa [hlm] using hroot⟩
        rw [ofArcTriM]
        simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
          TimeM.ret_pure, hcr_eq]
        have htL := hL.1; have htR := hR.1
        refine ⟨by rw [ArcTri.numTris_tri]; omega, .oneR (.leaf l' m' r') _ cr, rfl,
          by rw [ArcTri.numTris_tri]; simp [size, hcr_sz, ArcTri.numTris_edge, ArcTri.numTris_tri],
          by simp [maxH, MinQueryTree.height, hcr_h],
          ⟨hqv, hqb, ⟨hdR, hlm.le, le_rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
            by rw [hcr_r]; exact Or.inl rfl, by rw [hcr_r]; exact Or.inr (Or.inr rfl),
            fun w hw ↦ by dsimp; rcases hw with rfl | rfl | rfl <;> omega⟩, hcr_v⟩, rfl, ?_⟩
        intro w hlw hwr
        by_cases hwl : w = l'
        · exact Or.inl (Or.inl hwl)
        · exact Or.inr (hcr_cov w (by omega) hwr)
    | tri lL mL rL LL LR =>
      obtain ⟨cl, hcl_eq, hcl_sz, hcl_h, hcl_v, hcl_r, hcl_cov⟩ := hL.2
      rcases hvL with ⟨hlL, hrL, hlmL, hmLm, _, _, _⟩
      subst lL; subst rL
      have hdL : ({ u := l', v := m', wIn := mL, wOut := r' } : DiagInfo).Valid H tFull :=
        ⟨hlmL, hmLm, show m' < H.size by omega, hrk, Or.inr hmr,
          hsubL l' mL m' (Or.inl ⟨rfl, rfl, rfl⟩),
          by simpa [show ¬(r' < l') by omega] using hroot⟩
      cases R with
      | edge lR rR =>
        rcases hvR with ⟨_, _, h1R, _⟩
        rw [ofArcTriM]
        simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
          TimeM.ret_pure, hcl_eq]
        have htL := hL.1; have htR := hR.1
        refine ⟨by rw [ArcTri.numTris_tri]; omega, .oneL (.leaf l' m' r') _ cl, rfl,
          by rw [ArcTri.numTris_tri]; simp [size, hcl_sz, ArcTri.numTris_edge, ArcTri.numTris_tri],
          by simp [maxH, MinQueryTree.height, hcl_h],
          ⟨hqv, hqb, ⟨hdL, le_rfl, hmr.le, Or.inl rfl, Or.inr (Or.inl rfl),
            by rw [hcl_r]; exact Or.inl rfl, by rw [hcl_r]; exact Or.inr (Or.inr rfl),
            fun w hw ↦ by dsimp; rcases hw with rfl | rfl | rfl <;> omega⟩, hcl_v⟩, rfl, ?_⟩
        intro w hlw hwr
        by_cases hwr' : w = r'
        · exact Or.inl (Or.inr (Or.inr hwr'))
        · exact Or.inr (hcl_cov w hlw (by omega))
      | tri lR mR rR RL RR =>
        obtain ⟨cr, hcr_eq, hcr_sz, hcr_h, hcr_v, hcr_r, hcr_cov⟩ := hR.2
        rcases hvR with ⟨hlR, hrR, hlmR, hmRr, _, _, _⟩
        subst lR; subst rR
        have hdR : ({ u := m', v := r', wIn := mR, wOut := l' } : DiagInfo).Valid H tFull :=
          ⟨hlmR, hmRr, hrk, show l' < H.size by omega, Or.inl hlm,
            hsubR m' mR r' (Or.inl ⟨rfl, rfl, rfl⟩), by simpa [hlm] using hroot⟩
        rw [ofArcTriM]
        simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, TimeM.time_pure,
          TimeM.ret_pure, hcl_eq, hcr_eq]
        have htL := hL.1; have htR := hR.1
        refine ⟨by rw [ArcTri.numTris_tri]; omega, .two (.leaf l' m' r') _ cl _ cr, rfl,
          by rw [ArcTri.numTris_tri]; simp [size, hcl_sz, hcr_sz],
          by simp [maxH, MinQueryTree.height, hcl_h, hcr_h],
          ⟨hqv, hqb,
            ⟨hdL, le_rfl, hmr.le, Or.inl rfl, Or.inr (Or.inl rfl),
              by rw [hcl_r]; exact Or.inl rfl, by rw [hcl_r]; exact Or.inr (Or.inr rfl),
              fun w hw ↦ by dsimp; rcases hw with rfl | rfl | rfl <;> omega⟩,
            ⟨hdR, hlm.le, le_rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
              by rw [hcr_r]; exact Or.inl rfl, by rw [hcr_r]; exact Or.inr (Or.inr rfl),
              fun w hw ↦ by dsimp; rcases hw with rfl | rfl | rfl <;> omega⟩,
            le_rfl, hcl_v, hcr_v⟩, rfl, ?_⟩
        intro w hlw hwr
        by_cases hwm : w ≤ m'
        · exact Or.inr (Or.inl (hcl_cov w hlw hwm))
        · exact Or.inr (Or.inr (hcr_cov w (by omega) hwr))

/-- Pass A (**Rake**): absorb every leaf child into its parent cluster; recurse on non-leaf
children. -/
def rakePassM : RCClusterTree → TimeM ℕ RCClusterTree
  | .leaf q => do TimeM.tick 1; pure (.leaf q)
  | .oneL q d (.leaf ql) => do TimeM.tick 2; pure (.leaf (.split d ql q))
  | .oneL q d l => do TimeM.tick 1; let l' ← rakePassM l; pure (.oneL q d l')
  | .oneR q d (.leaf qr) => do TimeM.tick 2; pure (.leaf (.split d qr q))
  | .oneR q d r => do TimeM.tick 1; let r' ← rakePassM r; pure (.oneR q d r')
  | .two q dL (.leaf ql) dR (.leaf qr) => do
    TimeM.tick 3
    pure (.leaf (.split dR qr (.split dL ql q)))
  | .two q dL (.leaf ql) dR r => do
    TimeM.tick 2
    let r' ← rakePassM r
    pure (.oneR (.split dL ql q) dR r')
  | .two q dL l dR (.leaf qr) => do
    TimeM.tick 2
    let l' ← rakePassM l
    pure (.oneL (.split dR qr q) dL l')
  | .two q dL l dR r => do
    TimeM.tick 1
    let l' ← rakePassM l
    let r' ← rakePassM r
    pure (.two q dL l' dR r')

/-- Pass B (**Compress**): merge non-overlapping adjacent 1-child pairs `(u → v → w)`. -/
def compressPassM : RCClusterTree → TimeM ℕ RCClusterTree
  | .oneL q d1 (.oneL qv d2 w) => do
    TimeM.tick 2; let w' ← compressPassM w; pure (.oneL (.split d1 qv q) d2 w')
  | .oneL q d1 (.oneR qv d2 w) => do
    TimeM.tick 2; let w' ← compressPassM w; pure (.oneL (.split d1 qv q) d2 w')
  | .oneR q d1 (.oneL qv d2 w) => do
    TimeM.tick 2; let w' ← compressPassM w; pure (.oneR (.split d1 qv q) d2 w')
  | .oneR q d1 (.oneR qv d2 w) => do
    TimeM.tick 2; let w' ← compressPassM w; pure (.oneR (.split d1 qv q) d2 w')
  | .leaf q => do TimeM.tick 1; pure (.leaf q)
  | .oneL q d l => do TimeM.tick 1; let l' ← compressPassM l; pure (.oneL q d l')
  | .oneR q d r => do TimeM.tick 1; let r' ← compressPassM r; pure (.oneR q d r')
  | .two q dL l dR r => do
    TimeM.tick 1
    let l' ← compressPassM l
    let r' ← compressPassM r
    pure (.two q dL l' dR r')

/-- Helper: splitting a leaf child `ql` (inside `[d.u, d.v]`) into parent `q` (outside `[d.u, d.v]`,
bounded in `[lo, hi]`) yields a valid `MinQueryTree` bounded in `[lo, hi]`. -/
private theorem split_valid_of_edge {H : Array Point2D} {t : ArcTri} {q ql : MinQueryTree}
    {lo hi : ℕ} {d : DiagInfo} (hhi : hi < H.size)
    (hqv : q.Valid H t) (hqb : ∀ w, q.HasVertex w → lo ≤ w ∧ w ≤ hi)
    (hqlv : ql.Valid H t) (hqlb : ∀ w, ql.HasVertex w → d.u ≤ w ∧ w ≤ d.v)
    (he : d.Valid H t ∧ lo ≤ d.u ∧ d.v ≤ hi ∧
      q.HasVertex d.u ∧ q.HasVertex d.v ∧
      ql.HasVertex d.u ∧ ql.HasVertex d.v ∧
      (∀ w, q.HasVertex w → w ≤ d.u ∨ d.v ≤ w)) :
    (MinQueryTree.split d ql q).Valid H t ∧
    (∀ w, (MinQueryTree.split d ql q).HasVertex w → lo ≤ w ∧ w ≤ hi) := by
  rcases he with ⟨hdv, hlo, hhiD, hqu, hqv', hlu, hlv, hqout⟩
  refine ⟨⟨hdv, hqlv, hqv, hlu, hlv, hqu, hqv', hqlb,
    fun w hw ↦ ⟨by have := hqb w hw; omega, hqout w hw⟩⟩, ?_⟩
  intro w hw
  rcases hw with h1 | h2
  · have := hqlb w h1; omega
  · exact hqb w h2

/-- Specification of `rakePassM`. -/
theorem rakePassM_spec {H : Array Point2D} {t : ArcTri} :
    ∀ (c : RCClusterTree) (lo hi : ℕ), c.Valid H t lo hi → hi < H.size →
      let c' := (rakePassM c).ret
      (rakePassM c).time ≤ c.size ∧
      c'.Valid H t lo hi ∧
      (2 ≤ c.size → c'.size + c.leaves = c.size) ∧
      c'.size ≤ c.size ∧
      c'.leaves ≤ c.leaves ∧
      c'.maxH ≤ c.maxH + 2 ∧
      (∀ w, c.rootQ.HasVertex w → c'.rootQ.HasVertex w) ∧
      (∀ w, c'.HasVertex w ↔ c.HasVertex w) := by
  intro c
  induction c with
  | leaf q =>
    intro lo hi hv _
    simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero, size, leaves, maxH, rootQ]
    exact ⟨le_rfl, hv, fun h ↦ by omega, le_rfl, le_rfl, by omega, fun _ h ↦ h, fun _ ↦ trivial⟩
  | oneL q d l ih =>
    intro lo hi hv hhi
    rcases hv with ⟨hqv, hqb, he, hvl⟩
    cases l with
    | leaf ql =>
      have hsp := split_valid_of_edge hhi hqv hqb hvl.1 hvl.2 he
      simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero, size, leaves, maxH, rootQ, MinQueryTree.height]
      refine ⟨le_rfl, hsp, fun _ ↦ trivial, by omega, le_rfl, by omega, fun _ h ↦ Or.inr h, ?_⟩
      intro w; simp [HasVertex, MinQueryTree.HasVertex, or_comm]
    | oneL q1 d1 c1 =>
      have hge2 : 2 ≤ (oneL q1 d1 c1).size := by have := c1.size_pos; simp [size]; omega
      have hr := ih d.u d.v hvl (by have := he.2.2.1; omega)
      dsimp only at hr
      simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hsz := hr.2.2.1 hge2
      have ht := hr.1; have hs := hr.2.2.2.1; have hl := hr.2.2.2.2.1; have hm := hr.2.2.2.2.2.1
      refine ⟨by change 1 + _ ≤ 1 + (oneL q1 d1 c1).size; omega,
        ⟨hqv, hqb, ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
          hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.1, hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.2.1,
          he.2.2.2.2.2.2.2⟩, hr.2.1⟩,
        fun _ ↦ by change 1 + _ + (oneL q1 d1 c1).leaves = 1 + (oneL q1 d1 c1).size; omega,
        by change 1 + _ ≤ 1 + (oneL q1 d1 c1).size; omega, hl,
        by change max q.height _ ≤ max q.height (oneL q1 d1 c1).maxH + 2; omega,
        fun _ h ↦ h, fun w ↦ by simp only [HasVertex, hr.2.2.2.2.2.2.2 w]⟩
    | oneR q1 d1 c1 =>
      have hge2 : 2 ≤ (oneR q1 d1 c1).size := by have := c1.size_pos; simp [size]; omega
      have hr := ih d.u d.v hvl (by have := he.2.2.1; omega)
      dsimp only at hr
      simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hsz := hr.2.2.1 hge2
      have ht := hr.1; have hs := hr.2.2.2.1; have hl := hr.2.2.2.2.1; have hm := hr.2.2.2.2.2.1
      refine ⟨by change 1 + _ ≤ 1 + (oneR q1 d1 c1).size; omega,
        ⟨hqv, hqb, ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
          hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.1, hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.2.1,
          he.2.2.2.2.2.2.2⟩, hr.2.1⟩,
        fun _ ↦ by change 1 + _ + (oneR q1 d1 c1).leaves = 1 + (oneR q1 d1 c1).size; omega,
        by change 1 + _ ≤ 1 + (oneR q1 d1 c1).size; omega, hl,
        by change max q.height _ ≤ max q.height (oneR q1 d1 c1).maxH + 2; omega,
        fun _ h ↦ h, fun w ↦ by simp only [HasVertex, hr.2.2.2.2.2.2.2 w]⟩
    | two q1 d1 c1 d2 c2 =>
      have hge2 : 2 ≤ (two q1 d1 c1 d2 c2).size := by have := c1.size_pos; simp [size]; omega
      have hr := ih d.u d.v hvl (by have := he.2.2.1; omega)
      dsimp only at hr
      simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hsz := hr.2.2.1 hge2
      have ht := hr.1; have hs := hr.2.2.2.1; have hl := hr.2.2.2.2.1; have hm := hr.2.2.2.2.2.1
      refine ⟨by change 1 + _ ≤ 1 + (two q1 d1 c1 d2 c2).size; omega,
        ⟨hqv, hqb, ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
          hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.1, hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.2.1,
          he.2.2.2.2.2.2.2⟩, hr.2.1⟩,
        fun _ ↦ by
          change 1 + _ + (two q1 d1 c1 d2 c2).leaves = 1 + (two q1 d1 c1 d2 c2).size
          omega,
        by change 1 + _ ≤ 1 + (two q1 d1 c1 d2 c2).size; omega, hl,
        by change max q.height _ ≤ max q.height (two q1 d1 c1 d2 c2).maxH + 2; omega,
        fun _ h ↦ h, fun w ↦ by simp only [HasVertex, hr.2.2.2.2.2.2.2 w]⟩
  | oneR q d r ih =>
    intro lo hi hv hhi
    rcases hv with ⟨hqv, hqb, he, hvr⟩
    cases r with
    | leaf qr =>
      have hsp := split_valid_of_edge hhi hqv hqb hvr.1 hvr.2 he
      simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero, size, leaves, maxH, rootQ, MinQueryTree.height]
      refine ⟨le_rfl, hsp, fun _ ↦ trivial, by omega, le_rfl, by omega, fun _ h ↦ Or.inr h, ?_⟩
      intro w; simp [HasVertex, MinQueryTree.HasVertex, or_comm]
    | oneL q1 d1 c1 =>
      have hge2 : 2 ≤ (oneL q1 d1 c1).size := by have := c1.size_pos; simp [size]; omega
      have hr := ih d.u d.v hvr (by have := he.2.2.1; omega)
      dsimp only at hr
      simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hsz := hr.2.2.1 hge2
      have ht := hr.1; have hs := hr.2.2.2.1; have hl := hr.2.2.2.2.1; have hm := hr.2.2.2.2.2.1
      refine ⟨by change 1 + _ ≤ 1 + (oneL q1 d1 c1).size; omega,
        ⟨hqv, hqb, ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
          hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.1, hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.2.1,
          he.2.2.2.2.2.2.2⟩, hr.2.1⟩,
        fun _ ↦ by change 1 + _ + (oneL q1 d1 c1).leaves = 1 + (oneL q1 d1 c1).size; omega,
        by change 1 + _ ≤ 1 + (oneL q1 d1 c1).size; omega, hl,
        by change max q.height _ ≤ max q.height (oneL q1 d1 c1).maxH + 2; omega,
        fun _ h ↦ h, fun w ↦ by simp only [HasVertex, hr.2.2.2.2.2.2.2 w]⟩
    | oneR q1 d1 c1 =>
      have hge2 : 2 ≤ (oneR q1 d1 c1).size := by have := c1.size_pos; simp [size]; omega
      have hr := ih d.u d.v hvr (by have := he.2.2.1; omega)
      dsimp only at hr
      simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hsz := hr.2.2.1 hge2
      have ht := hr.1; have hs := hr.2.2.2.1; have hl := hr.2.2.2.2.1; have hm := hr.2.2.2.2.2.1
      refine ⟨by change 1 + _ ≤ 1 + (oneR q1 d1 c1).size; omega,
        ⟨hqv, hqb, ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
          hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.1, hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.2.1,
          he.2.2.2.2.2.2.2⟩, hr.2.1⟩,
        fun _ ↦ by change 1 + _ + (oneR q1 d1 c1).leaves = 1 + (oneR q1 d1 c1).size; omega,
        by change 1 + _ ≤ 1 + (oneR q1 d1 c1).size; omega, hl,
        by change max q.height _ ≤ max q.height (oneR q1 d1 c1).maxH + 2; omega,
        fun _ h ↦ h, fun w ↦ by simp only [HasVertex, hr.2.2.2.2.2.2.2 w]⟩
    | two q1 d1 c1 d2 c2 =>
      have hge2 : 2 ≤ (two q1 d1 c1 d2 c2).size := by have := c1.size_pos; simp [size]; omega
      have hr := ih d.u d.v hvr (by have := he.2.2.1; omega)
      dsimp only at hr
      simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hsz := hr.2.2.1 hge2
      have ht := hr.1; have hs := hr.2.2.2.1; have hl := hr.2.2.2.2.1; have hm := hr.2.2.2.2.2.1
      refine ⟨by change 1 + _ ≤ 1 + (two q1 d1 c1 d2 c2).size; omega,
        ⟨hqv, hqb, ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
          hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.1, hr.2.2.2.2.2.2.1 _ he.2.2.2.2.2.2.1,
          he.2.2.2.2.2.2.2⟩, hr.2.1⟩,
        fun _ ↦ by
          change 1 + _ + (two q1 d1 c1 d2 c2).leaves = 1 + (two q1 d1 c1 d2 c2).size
          omega,
        by change 1 + _ ≤ 1 + (two q1 d1 c1 d2 c2).size; omega, hl,
        by change max q.height _ ≤ max q.height (two q1 d1 c1 d2 c2).maxH + 2; omega,
        fun _ h ↦ h, fun w ↦ by simp only [HasVertex, hr.2.2.2.2.2.2.2 w]⟩
  | two q dL l dR r ihL ihR =>
    intro lo hi hv hhi
    rcases hv with ⟨hqv, hqb, heL, heR, hlr, hvl, hvr⟩
    -- Helper when left is leaf and right is non-leaf (2 ≤ r.size):
    have hLleaf_Rnon : ∀ (ql : MinQueryTree), l = .leaf ql → 2 ≤ r.size →
        (rakePassM (.two q dL (.leaf ql) dR r)).ret =
          .oneR (.split dL ql q) dR (rakePassM r).ret ∧
        (rakePassM (.two q dL (.leaf ql) dR r)).time = 2 + (rakePassM r).time := by
      intro ql _ hr2
      cases r with
      | leaf _ => simp [size] at hr2
      | oneL _ _ _ => simp [rakePassM]
      | oneR _ _ _ => simp [rakePassM]
      | two _ _ _ _ _ => simp [rakePassM]
    -- Helper when left is non-leaf (2 ≤ l.size) and right is leaf:
    have hLnon_Rleaf : ∀ (qr : MinQueryTree), r = .leaf qr → 2 ≤ l.size →
        (rakePassM (.two q dL l dR (.leaf qr))).ret =
          .oneL (.split dR qr q) dL (rakePassM l).ret ∧
        (rakePassM (.two q dL l dR (.leaf qr))).time = 2 + (rakePassM l).time := by
      intro qr _ hl2
      cases l with
      | leaf _ => simp [size] at hl2
      | oneL _ _ _ => simp [rakePassM]
      | oneR _ _ _ => simp [rakePassM]
      | two _ _ _ _ _ => simp [rakePassM]
    -- Helper when both are non-leaf:
    have hBothNon : 2 ≤ l.size → 2 ≤ r.size →
        (rakePassM (.two q dL l dR r)).ret = .two q dL (rakePassM l).ret dR (rakePassM r).ret ∧
        (rakePassM (.two q dL l dR r)).time = 1 + ((rakePassM l).time + (rakePassM r).time) := by
      intro hl2 hr2
      cases l with
      | leaf _ => simp [size] at hl2
      | oneL _ _ _ => cases r with | leaf _ => simp [size] at hr2 | _ => simp [rakePassM]
      | oneR _ _ _ => cases r with | leaf _ => simp [size] at hr2 | _ => simp [rakePassM]
      | two _ _ _ _ _ => cases r with | leaf _ => simp [size] at hr2 | _ => simp [rakePassM]
    by_cases hl1 : l.size = 1
    · have hl_leaf : ∃ ql, l = .leaf ql := by
        cases l with
        | leaf ql => exact ⟨ql, rfl⟩
        | oneL _ _ c1 => have := c1.size_pos; simp [size] at hl1; omega
        | oneR _ _ c1 => have := c1.size_pos; simp [size] at hl1; omega
        | two _ _ c1 _ _ => have := c1.size_pos; simp [size] at hl1; omega
      obtain ⟨ql, rfl⟩ := hl_leaf
      have hsp1 := split_valid_of_edge hhi hqv hqb hvl.1 hvl.2 heL
      have hq1_outR : ∀ w, (MinQueryTree.split dL ql q).HasVertex w → w ≤ dR.u ∨ dR.v ≤ w := by
        intro w hw
        rcases hw with h1 | h2
        · have := hvl.2 w h1; exact Or.inl (by omega)
        · exact heR.2.2.2.2.2.2.2 w h2
      by_cases hr1 : r.size = 1
      · have hr_leaf : ∃ qr, r = .leaf qr := by
          cases r with
          | leaf qr => exact ⟨qr, rfl⟩
          | oneL _ _ c1 => have := c1.size_pos; simp [size] at hr1; omega
          | oneR _ _ c1 => have := c1.size_pos; simp [size] at hr1; omega
          | two _ _ c1 _ _ => have := c1.size_pos; simp [size] at hr1; omega
        obtain ⟨qr, rfl⟩ := hr_leaf
        have hsp2 := split_valid_of_edge hhi hsp1.1 hsp1.2 hvr.1 hvr.2
          ⟨heR.1, heR.2.1, heR.2.2.1, Or.inr heR.2.2.2.1, Or.inr heR.2.2.2.2.1,
            heR.2.2.2.2.2.1, heR.2.2.2.2.2.2.1, hq1_outR⟩
        simp only [rakePassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
          TimeM.time_pure, add_zero, size, leaves, maxH, rootQ, MinQueryTree.height]
        refine ⟨le_rfl, hsp2, fun _ ↦ trivial, by omega, by omega, by omega,
          fun _ h ↦ Or.inr (Or.inr h), ?_⟩
        intro w; simp only [HasVertex, MinQueryTree.HasVertex]; tauto
      · have hr2 : 2 ≤ r.size := by have := r.size_pos; omega
        obtain ⟨hret, htime⟩ := hLleaf_Rnon ql rfl hr2
        have hrr := ihR dR.u dR.v hvr (by have := heR.2.2.1; omega)
        dsimp only at hrr
        rw [hret, htime]
        refine ⟨by simp only [size]; omega,
          ⟨hsp1.1, hsp1.2, ⟨heR.1, heR.2.1, heR.2.2.1, Or.inr heR.2.2.2.1, Or.inr heR.2.2.2.2.1,
            hrr.2.2.2.2.2.2.1 _ heR.2.2.2.2.2.1, hrr.2.2.2.2.2.2.1 _ heR.2.2.2.2.2.2.1,
            hq1_outR⟩, hrr.2.1⟩,
          fun _ ↦ by have := hrr.2.2.1 hr2; simp only [size, leaves]; omega,
          by simp only [size]; omega, by simp only [leaves]; omega,
          by simp only [maxH, MinQueryTree.height]; omega,
          fun _ h ↦ Or.inr h,
          fun w ↦ by simp only [HasVertex, MinQueryTree.HasVertex, hrr.2.2.2.2.2.2.2 w]; tauto⟩
    · have hl2 : 2 ≤ l.size := by have := l.size_pos; omega
      by_cases hr1 : r.size = 1
      · have hr_leaf : ∃ qr, r = .leaf qr := by
          cases r with
          | leaf qr => exact ⟨qr, rfl⟩
          | oneL _ _ c1 => have := c1.size_pos; simp [size] at hr1; omega
          | oneR _ _ c1 => have := c1.size_pos; simp [size] at hr1; omega
          | two _ _ c1 _ _ => have := c1.size_pos; simp [size] at hr1; omega
        obtain ⟨qr, rfl⟩ := hr_leaf
        have hsp1 := split_valid_of_edge hhi hqv hqb hvr.1 hvr.2 heR
        have hq1_outL : ∀ w, (MinQueryTree.split dR qr q).HasVertex w → w ≤ dL.u ∨ dL.v ≤ w := by
          intro w hw
          rcases hw with h1 | h2
          · have := hvr.2 w h1; exact Or.inr (by omega)
          · exact heL.2.2.2.2.2.2.2 w h2
        obtain ⟨hret, htime⟩ := hLnon_Rleaf qr rfl hl2
        have hrl := ihL dL.u dL.v hvl (by have := heL.2.2.1; omega)
        dsimp only at hrl
        rw [hret, htime]
        refine ⟨by simp only [size]; omega,
          ⟨hsp1.1, hsp1.2, ⟨heL.1, heL.2.1, heL.2.2.1, Or.inr heL.2.2.2.1, Or.inr heL.2.2.2.2.1,
            hrl.2.2.2.2.2.2.1 _ heL.2.2.2.2.2.1, hrl.2.2.2.2.2.2.1 _ heL.2.2.2.2.2.2.1,
            hq1_outL⟩, hrl.2.1⟩,
          fun _ ↦ by have := hrl.2.2.1 hl2; simp only [size, leaves]; omega,
          by simp only [size]; omega, by simp only [leaves]; omega,
          by simp only [maxH, MinQueryTree.height]; omega,
          fun _ h ↦ Or.inr h,
          fun w ↦ by simp only [HasVertex, MinQueryTree.HasVertex, hrl.2.2.2.2.2.2.2 w]; tauto⟩
      · have hr2 : 2 ≤ r.size := by have := r.size_pos; omega
        obtain ⟨hret, htime⟩ := hBothNon hl2 hr2
        have hrl := ihL dL.u dL.v hvl (by have := heL.2.2.1; omega)
        have hrr := ihR dR.u dR.v hvr (by have := heR.2.2.1; omega)
        dsimp only at hrl hrr
        rw [hret, htime]
        refine ⟨by simp only [size]; omega,
          ⟨hqv, hqb,
            ⟨heL.1, heL.2.1, heL.2.2.1, heL.2.2.2.1, heL.2.2.2.2.1,
              hrl.2.2.2.2.2.2.1 _ heL.2.2.2.2.2.1, hrl.2.2.2.2.2.2.1 _ heL.2.2.2.2.2.2.1,
              heL.2.2.2.2.2.2.2⟩,
            ⟨heR.1, heR.2.1, heR.2.2.1, heR.2.2.2.1, heR.2.2.2.2.1,
              hrr.2.2.2.2.2.2.1 _ heR.2.2.2.2.2.1, hrr.2.2.2.2.2.2.1 _ heR.2.2.2.2.2.2.1,
              heR.2.2.2.2.2.2.2⟩,
            hlr, hrl.2.1, hrr.2.1⟩,
          fun _ ↦ by
            have := hrl.2.2.1 hl2; have := hrr.2.2.1 hr2
            simp only [size, leaves]; omega,
          by simp only [size]; omega, by simp only [leaves]; omega,
          by simp only [maxH]; omega, fun _ h ↦ h,
          fun w ↦ by simp only [HasVertex, hrl.2.2.2.2.2.2.2 w, hrr.2.2.2.2.2.2.2 w]⟩

/-- Specification of `compressPassM`. -/
theorem compressPassM_spec {H : Array Point2D} {t : ArcTri} :
    ∀ (c : RCClusterTree) (lo hi : ℕ), c.Valid H t lo hi → hi < H.size →
      let c' := (compressPassM c).ret
      (compressPassM c).time ≤ c.size ∧
      c'.Valid H t lo hi ∧
      c'.size ≤ c.size ∧
      2 * c'.size ≤ c.size + 4 * c.leaves - 2 ∧
      c'.maxH ≤ c.maxH + 1 ∧
      (∀ w, c.rootQ.HasVertex w → c'.rootQ.HasVertex w) ∧
      (∀ w, c'.HasVertex w ↔ c.HasVertex w) := by
  suffices h : ∀ (n : ℕ) (c : RCClusterTree) (lo hi : ℕ), c.size ≤ n →
      c.Valid H t lo hi → hi < H.size →
      let c' := (compressPassM c).ret
      (compressPassM c).time ≤ c.size ∧
      c'.Valid H t lo hi ∧
      c'.size ≤ c.size ∧
      2 * c'.size ≤ c.size + 4 * c.leaves - 2 ∧
      c'.maxH ≤ c.maxH + 1 ∧
      (∀ w, c.rootQ.HasVertex w → c'.rootQ.HasVertex w) ∧
      (∀ w, c'.HasVertex w ↔ c.HasVertex w) from
    fun c lo hi hv hhi ↦ h c.size c lo hi le_rfl hv hhi
  intro n
  induction n with
  | zero => intro c _ _ hle; have := c.size_pos; omega
  | succ n ih =>
    intro c lo hi hle hv hhi
    -- Shared helper for all 4 compress cases: merging `q` with child `qv` above grandchild `w`.
    have hcomp_merge : ∀ (q qv : MinQueryTree) (d1 d2 : DiagInfo) (w : RCClusterTree),
        w.size ≤ n → q.Valid H t → (∀ x, q.HasVertex x → lo ≤ x ∧ x ≤ hi) →
        EdgeValid H t q lo hi d1 (RCClusterTree.leaf qv) →
        qv.Valid H t → (∀ x, qv.HasVertex x → d1.u ≤ x ∧ x ≤ d1.v) →
        EdgeValid H t qv d1.u d1.v d2 w → w.Valid H t d2.u d2.v →
        let w' := (compressPassM w).ret
        let qm := MinQueryTree.split d1 qv q
        (compressPassM w).time ≤ w.size ∧
        qm.Valid H t ∧ (∀ x, qm.HasVertex x → lo ≤ x ∧ x ≤ hi) ∧
        EdgeValid H t qm lo hi d2 w' ∧ w'.Valid H t d2.u d2.v ∧
        w'.size ≤ w.size ∧ 2 * w'.size ≤ w.size + 4 * w.leaves - 2 ∧
        w'.maxH ≤ w.maxH + 1 ∧ (∀ x, q.HasVertex x → qm.HasVertex x) ∧
        (∀ x, (qm.HasVertex x ∨ w'.HasVertex x) ↔
          (q.HasVertex x ∨ qv.HasVertex x ∨ w.HasVertex x)) := by
      intro q qv d1 d2 w hwsz hqv hqb he1 hqvv hqvb he2 hvw
      have hsp := split_valid_of_edge hhi hqv hqb hqvv hqvb he1
      have hr := ih w d2.u d2.v hwsz hvw (by have := he1.2.2.1; have := he2.2.2.1; omega)
      dsimp only at hr
      refine ⟨hr.1, hsp.1, hsp.2,
        ⟨he2.1, by have := he1.2.1; have := he2.2.1; omega,
          by have := he1.2.2.1; have := he2.2.2.1; omega,
          Or.inl he2.2.2.2.1, Or.inl he2.2.2.2.2.1,
          hr.2.2.2.2.2.1 _ he2.2.2.2.2.2.1, hr.2.2.2.2.2.1 _ he2.2.2.2.2.2.2.1, ?_⟩,
        hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, fun _ hx ↦ Or.inr hx,
        fun x ↦ by simp only [MinQueryTree.HasVertex, hr.2.2.2.2.2.2 x]; tauto⟩
      intro x hx
      rcases hx with h1 | h2
      · exact he2.2.2.2.2.2.2.2 x h1
      · rcases he1.2.2.2.2.2.2.2 x h2 with hle1 | hge1
        · exact Or.inl (by have := he2.2.1; omega)
        · exact Or.inr (by have := he2.2.2.1; omega)
    match c with
    | .leaf q =>
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero, size, leaves, maxH, rootQ]
      exact ⟨le_rfl, hv, le_rfl, by omega, by omega, fun _ h ↦ h, fun _ ↦ trivial⟩
    | .oneL q d1 (.oneL qv d2 w) =>
      rcases hv with ⟨hqv, hqb, he1, hqvv, hqvb, he2, hvw⟩
      have hm := hcomp_merge q qv d1 d2 w (by simp only [size] at hle; omega) hqv hqb he1 hqvv
        hqvb he2 hvw
      dsimp only at hm
      have hwl := w.leaves_pos
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      refine ⟨by simp only [size]; omega, ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩,
        by simp only [size]; omega, by simp only [size, leaves]; omega,
        by simp only [maxH, MinQueryTree.height]; omega, hm.2.2.2.2.2.2.2.2.1,
        fun x ↦ by simp only [HasVertex]; exact hm.2.2.2.2.2.2.2.2.2 x⟩
    | .oneL q d1 (.oneR qv d2 w) =>
      rcases hv with ⟨hqv, hqb, he1, hqvv, hqvb, he2, hvw⟩
      have hm := hcomp_merge q qv d1 d2 w (by simp only [size] at hle; omega) hqv hqb he1 hqvv
        hqvb he2 hvw
      dsimp only at hm
      have hwl := w.leaves_pos
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      refine ⟨by simp only [size]; omega, ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩,
        by simp only [size]; omega, by simp only [size, leaves]; omega,
        by simp only [maxH, MinQueryTree.height]; omega, hm.2.2.2.2.2.2.2.2.1,
        fun x ↦ by simp only [HasVertex]; exact hm.2.2.2.2.2.2.2.2.2 x⟩
    | .oneR q d1 (.oneL qv d2 w) =>
      rcases hv with ⟨hqv, hqb, he1, hqvv, hqvb, he2, hvw⟩
      have hm := hcomp_merge q qv d1 d2 w (by simp only [size] at hle; omega) hqv hqb he1 hqvv
        hqvb he2 hvw
      dsimp only at hm
      have hwl := w.leaves_pos
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      refine ⟨by simp only [size]; omega, ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩,
        by simp only [size]; omega, by simp only [size, leaves]; omega,
        by simp only [maxH, MinQueryTree.height]; omega, hm.2.2.2.2.2.2.2.2.1,
        fun x ↦ by simp only [HasVertex]; exact hm.2.2.2.2.2.2.2.2.2 x⟩
    | .oneR q d1 (.oneR qv d2 w) =>
      rcases hv with ⟨hqv, hqb, he1, hqvv, hqvb, he2, hvw⟩
      have hm := hcomp_merge q qv d1 d2 w (by simp only [size] at hle; omega) hqv hqb he1 hqvv
        hqvb he2 hvw
      dsimp only at hm
      have hwl := w.leaves_pos
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      refine ⟨by simp only [size]; omega, ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1⟩,
        by simp only [size]; omega, by simp only [size, leaves]; omega,
        by simp only [maxH, MinQueryTree.height]; omega, hm.2.2.2.2.2.2.2.2.1,
        fun x ↦ by simp only [HasVertex]; exact hm.2.2.2.2.2.2.2.2.2 x⟩
    | .oneL q d1 (.leaf qv) =>
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero, size, leaves, maxH, rootQ]
      exact ⟨by omega, hv, le_rfl, by omega, by omega, fun _ h ↦ h, fun _ ↦ trivial⟩
    | .oneR q d1 (.leaf qv) =>
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero, size, leaves, maxH, rootQ]
      exact ⟨by omega, hv, le_rfl, by omega, by omega, fun _ h ↦ h, fun _ ↦ trivial⟩
    | .oneL q d1 (.two qv dL cl dR cr) =>
      rcases hv with ⟨hqv, hqb, he1, hqvv, hqvb, heL, heR, hlr, hvL, hvR⟩
      have hL := ih cl dL.u dL.v (by simp only [size] at hle; omega) hvL
        (by have := he1.2.2.1; have := heL.2.2.1; omega)
      have hR := ih cr dR.u dR.v (by simp only [size] at hle; omega) hvR
        (by have := he1.2.2.1; have := heR.2.2.1; omega)
      dsimp only at hL hR
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hpL := cl.leaves_pos; have hpR := cr.leaves_pos
      refine ⟨by simp only [size]; omega,
        ⟨hqv, hqb, he1, hqvv, hqvb,
          ⟨heL.1, heL.2.1, heL.2.2.1, heL.2.2.2.1, heL.2.2.2.2.1,
            hL.2.2.2.2.2.1 _ heL.2.2.2.2.2.1, hL.2.2.2.2.2.1 _ heL.2.2.2.2.2.2.1,
            heL.2.2.2.2.2.2.2⟩,
          ⟨heR.1, heR.2.1, heR.2.2.1, heR.2.2.2.1, heR.2.2.2.2.1,
            hR.2.2.2.2.2.1 _ heR.2.2.2.2.2.1, hR.2.2.2.2.2.1 _ heR.2.2.2.2.2.2.1,
            heR.2.2.2.2.2.2.2⟩,
          hlr, hL.2.1, hR.2.1⟩,
        by simp only [size]; omega, by simp only [size, leaves]; omega,
        by simp only [maxH]; omega, fun _ h ↦ h,
        fun x ↦ by simp only [HasVertex, hL.2.2.2.2.2.2 x, hR.2.2.2.2.2.2 x]⟩
    | .oneR q d1 (.two qv dL cl dR cr) =>
      rcases hv with ⟨hqv, hqb, he1, hqvv, hqvb, heL, heR, hlr, hvL, hvR⟩
      have hL := ih cl dL.u dL.v (by simp only [size] at hle; omega) hvL
        (by have := he1.2.2.1; have := heL.2.2.1; omega)
      have hR := ih cr dR.u dR.v (by simp only [size] at hle; omega) hvR
        (by have := he1.2.2.1; have := heR.2.2.1; omega)
      dsimp only at hL hR
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hpL := cl.leaves_pos; have hpR := cr.leaves_pos
      refine ⟨by simp only [size]; omega,
        ⟨hqv, hqb, he1, hqvv, hqvb,
          ⟨heL.1, heL.2.1, heL.2.2.1, heL.2.2.2.1, heL.2.2.2.2.1,
            hL.2.2.2.2.2.1 _ heL.2.2.2.2.2.1, hL.2.2.2.2.2.1 _ heL.2.2.2.2.2.2.1,
            heL.2.2.2.2.2.2.2⟩,
          ⟨heR.1, heR.2.1, heR.2.2.1, heR.2.2.2.1, heR.2.2.2.2.1,
            hR.2.2.2.2.2.1 _ heR.2.2.2.2.2.1, hR.2.2.2.2.2.1 _ heR.2.2.2.2.2.2.1,
            heR.2.2.2.2.2.2.2⟩,
          hlr, hL.2.1, hR.2.1⟩,
        by simp only [size]; omega, by simp only [size, leaves]; omega,
        by simp only [maxH]; omega, fun _ h ↦ h,
        fun x ↦ by simp only [HasVertex, hL.2.2.2.2.2.2 x, hR.2.2.2.2.2.2 x]⟩
    | .two q dL cl dR cr =>
      rcases hv with ⟨hqv, hqb, heL, heR, hlr, hvL, hvR⟩
      have hL := ih cl dL.u dL.v (by simp only [size] at hle; omega) hvL
        (by have := heL.2.2.1; omega)
      have hR := ih cr dR.u dR.v (by simp only [size] at hle; omega) hvR
        (by have := heR.2.2.1; omega)
      dsimp only at hL hR
      simp only [compressPassM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero]
      have hpL := cl.leaves_pos; have hpR := cr.leaves_pos
      refine ⟨by simp only [size]; omega,
        ⟨hqv, hqb,
          ⟨heL.1, heL.2.1, heL.2.2.1, heL.2.2.2.1, heL.2.2.2.2.1,
            hL.2.2.2.2.2.1 _ heL.2.2.2.2.2.1, hL.2.2.2.2.2.1 _ heL.2.2.2.2.2.2.1,
            heL.2.2.2.2.2.2.2⟩,
          ⟨heR.1, heR.2.1, heR.2.2.1, heR.2.2.2.1, heR.2.2.2.2.1,
            hR.2.2.2.2.2.1 _ heR.2.2.2.2.2.1, hR.2.2.2.2.2.1 _ heR.2.2.2.2.2.2.1,
            heR.2.2.2.2.2.2.2⟩,
          hlr, hL.2.1, hR.2.1⟩,
        by simp only [size]; omega, by simp only [size, leaves]; omega,
        by simp only [maxH]; omega, fun _ h ↦ h,
        fun x ↦ by simp only [HasVertex, hL.2.2.2.2.2.2 x, hR.2.2.2.2.2.2 x]⟩

/-- One complete Rake-and-Compress round: `rakePassM` followed by `compressPassM`. -/
def rcRoundM (c : RCClusterTree) : TimeM ℕ RCClusterTree := do
  let c1 ← rakePassM c
  compressPassM c1

/-- Specification of one Rake-and-Compress round: shrinks `size` by at least `4/5` when
`2 ≤ c.size`, increases `maxH` by `≤ 3`, and takes `≤ 2 * c.size` ticks. -/
theorem rcRoundM_spec {H : Array Point2D} {t : ArcTri} {c : RCClusterTree} {lo hi : ℕ}
    (hv : c.Valid H t lo hi) (hhi : hi < H.size) :
    let c' := (rcRoundM c).ret
    (rcRoundM c).time ≤ 2 * c.size ∧
    c'.Valid H t lo hi ∧
    (2 ≤ c.size → 5 * c'.size ≤ 4 * c.size - 2) ∧
    c'.maxH ≤ c.maxH + 3 ∧
    (∀ w, c'.HasVertex w ↔ c.HasVertex w) := by
  have h1 := rakePassM_spec c lo hi hv hhi
  dsimp only at h1
  set c1 := (rakePassM c).ret
  have h2 := compressPassM_spec c1 lo hi h1.2.1 hhi
  dsimp only at h2
  have hret_eq : (rcRoundM c).ret = (compressPassM c1).ret := by
    simp only [rcRoundM, TimeM.ret_bind, c1]
  have htime_eq : (rcRoundM c).time = (rakePassM c).time + (compressPassM c1).time := by
    simp only [rcRoundM, TimeM.time_bind, c1]
  rw [hret_eq, htime_eq]
  refine ⟨by omega, h2.2.1, ?_, by omega, fun w ↦ (h2.2.2.2.2.2.2 w).trans (h1.2.2.2.2.2.2.2 w)⟩
  intro hge2
  have hs1 := h1.2.2.1 hge2
  have hl1 := h1.2.2.2.2.1
  have hs2 := h2.2.2.1
  have hcomp := h2.2.2.2.1
  have hl_pos := c1.leaves_pos
  omega

/-- Iterated Rake-and-Compress contraction loop with explicit fuel `≥ c.size`. -/
def rcLoopM : ℕ → RCClusterTree → TimeM ℕ MinQueryTree
  | 0, c => do TimeM.tick 1; pure c.rootQ
  | fuel + 1, c =>
    match c with
    | .leaf q => do TimeM.tick 1; pure q
    | c => do
      let c' ← rcRoundM c
      rcLoopM fuel c'

private theorem pow_five_four_bound {r s : ℕ} (h : 5 ^ r ≤ 4 ^ r * s) :
    r ≤ 4 * Nat.log 2 s + 3 := by
  set q := r / 4
  set rem := r % 4
  have hr : r = 4 * q + rem := (Nat.div_add_mod r 4).symm
  have hrem : rem < 4 := Nat.mod_lt r (by omega)
  have hpow4 : 2 * 4 ^ 4 ≤ 5 ^ 4 := by norm_num
  have hq_le : 2 ^ q * 4 ^ (4 * q) ≤ 5 ^ (4 * q) := by
    calc 2 ^ q * 4 ^ (4 * q)
        = 2 ^ q * (4 ^ 4) ^ q := by rw [pow_mul]
      _ = (2 * 4 ^ 4) ^ q := (mul_pow 2 (4 ^ 4) q).symm
      _ ≤ (5 ^ 4) ^ q := Nat.pow_le_pow_left hpow4 q
      _ = 5 ^ (4 * q) := (pow_mul 5 4 q).symm
  have hrem_le : 4 ^ rem ≤ 5 ^ rem := Nat.pow_le_pow_left (by omega) rem
  have hmul : 2 ^ q * 4 ^ r ≤ 5 ^ r := by
    rw [hr, pow_add, pow_add]
    calc 2 ^ q * (4 ^ (4 * q) * 4 ^ rem)
        = (2 ^ q * 4 ^ (4 * q)) * 4 ^ rem := (mul_assoc _ _ _).symm
      _ ≤ 5 ^ (4 * q) * 5 ^ rem := Nat.mul_le_mul hq_le hrem_le
  have hle_s : 2 ^ q ≤ s := by
    have h4pos : 0 < 4 ^ r := by positivity
    have hcomb : 2 ^ q * 4 ^ r ≤ s * 4 ^ r := by
      calc 2 ^ q * 4 ^ r ≤ 5 ^ r := hmul
        _ ≤ 4 ^ r * s := h
        _ = s * 4 ^ r := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hcomb h4pos
  have hlog : q ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by omega) hle_s
  omega

/-- Specification of `rcLoopM`. -/
theorem rcLoopM_spec {H : Array Point2D} {t : ArcTri} :
    ∀ (fuel : ℕ) (c : RCClusterTree) (lo hi : ℕ), c.size ≤ fuel →
      c.Valid H t lo hi → hi < H.size →
      let q := (rcLoopM fuel c).ret
      (rcLoopM fuel c).time ≤ 10 * c.size ∧
      q.Valid H t ∧
      (∀ w, q.HasVertex w ↔ c.HasVertex w) ∧
      ∃ r : ℕ, 5 ^ r ≤ 4 ^ r * c.size ∧ q.height ≤ c.maxH + 3 * r := by
  intro fuel
  induction fuel with
  | zero => intro c _ _ hle; have := c.size_pos; omega
  | succ fuel ih =>
    intro c lo hi hle hv hhi
    -- Helper for any non-leaf `c` (`2 ≤ c.size`):
    have hstep_nonleaf : 2 ≤ c.size →
        (rcLoopM (fuel + 1) c).ret = (rcLoopM fuel (rcRoundM c).ret).ret →
        (rcLoopM (fuel + 1) c).time = (rcRoundM c).time + (rcLoopM fuel (rcRoundM c).ret).time →
        (rcLoopM (fuel + 1) c).time ≤ 10 * c.size ∧
        (rcLoopM (fuel + 1) c).ret.Valid H t ∧
        (∀ w, (rcLoopM (fuel + 1) c).ret.HasVertex w ↔ c.HasVertex w) ∧
        ∃ r : ℕ, 5 ^ r ≤ 4 ^ r * c.size ∧ (rcLoopM (fuel + 1) c).ret.height ≤ c.maxH + 3 * r := by
      intro hge2 hret_eq htime_eq
      have hnd := rcRoundM_spec hv hhi
      dsimp only at hnd
      set c' := (rcRoundM c).ret
      have hshrink := hnd.2.2.1 hge2
      have hrec := ih c' lo hi (by omega) hnd.2.1 hhi
      dsimp only at hrec
      obtain ⟨r, hr_pow, hr_h⟩ := hrec.2.2.2
      rw [hret_eq, htime_eq]
      refine ⟨by omega, hrec.2.1, fun w ↦ (hrec.2.2.1 w).trans (hnd.2.2.2.2 w), r + 1, ?_,
        by omega⟩
      calc 5 ^ (r + 1) = 5 ^ r * 5 := pow_succ 5 r
        _ ≤ (4 ^ r * c'.size) * 5 := Nat.mul_le_mul_right 5 hr_pow
        _ = 4 ^ r * (5 * c'.size) := by ring
        _ ≤ 4 ^ r * (4 * c.size) := Nat.mul_le_mul_left (4 ^ r) (by omega)
        _ = 4 ^ (r + 1) * c.size := by rw [pow_succ]; ring
    cases c with
    | leaf q =>
      simp only [rcLoopM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
        TimeM.time_pure, add_zero, size, maxH, HasVertex]
      exact ⟨by omega, hv.1, fun _ ↦ trivial, 0, by simp, by simp⟩
    | oneL q d l =>
      have := l.size_pos
      exact hstep_nonleaf (by simp [size]; omega) (by simp [rcLoopM]) (by simp [rcLoopM])
    | oneR q d r =>
      have := r.size_pos
      exact hstep_nonleaf (by simp [size]; omega) (by simp [rcLoopM]) (by simp [rcLoopM])
    | two q dL l dR r =>
      have := l.size_pos
      exact hstep_nonleaf (by simp [size]; omega) (by simp [rcLoopM]) (by simp [rcLoopM])

end RCClusterTree

/-- Top-level deterministic `O(k)` construction of a `MinQueryTree` from a valid lower-hull
triangulation `t` of a convex chain `H` (`H.size ≥ 3`). -/
def buildMinQueryM (t : ArcTri) : TimeM ℕ (Option MinQueryTree) := do
  let cOpt ← RCClusterTree.ofArcTriM t
  match cOpt with
  | none => pure none
  | some c =>
    let q ← RCClusterTree.rcLoopM t.numTris c
    pure (some q)

/-- **Deterministic `O(k)` Build & `O(log k)` Worst-Case Query Specification**:
Given any strictly convex chain `H` (`3 ≤ H.size`) and any valid locally convex lower-hull
triangulation `t` of `H`, `buildMinQueryM t` runs in `≤ 12 * H.size` ticks and produces a
`MinQueryTree` `q` of height `≤ 12 * Nat.log 2 H.size + 9` such that `q.queryMinM H a b` finds
a global minimizer of `shiftedProduct a b` over `H` in `≤ 12 * Nat.log 2 H.size + 10` ticks. -/
theorem buildMinQueryM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    (hH3 : 3 ≤ H.size) {t : ArcTri} (hv : t.Valid H.size 0 (H.size - 1))
    (hloc : t.LocallyConvex H) :
    (buildMinQueryM t).time ≤ 12 * H.size ∧
    ∃ q : MinQueryTree, (buildMinQueryM t).ret = some q ∧
      q.height ≤ 12 * Nat.log 2 H.size + 9 ∧
      ∀ a b : ℝ,
        let idx := (q.queryMinM H a b).ret
        idx < H.size ∧
        (∀ w, w < H.size → shiftedProduct a b H[idx]! ≤ shiftedProduct a b H[w]!) ∧
        (q.queryMinM H a b).time ≤ 12 * Nat.log 2 H.size + 10 := by
  have hnt : t.numTris = H.size - 2 := by
    have := t.numTris_eq hv; omega
  cases t with
  | edge l r =>
    rcases hv with ⟨rfl, rfl, h1, _⟩; omega
  | tri l m r L R =>
    have hof := RCClusterTree.ofArcTriM_correct (tFull := .tri l m r L R)
      (.tri l m r L R) 0 (H.size - 1) hv (fun _ _ _ h ↦ h)
    obtain ⟨c, hc_eq, hc_sz, hc_h, hc_v, _, hc_cov⟩ := hof.2
    have hloop := RCClusterTree.rcLoopM_spec (ArcTri.tri l m r L R).numTris c 0 (H.size - 1)
      (by omega) hc_v (by omega)
    dsimp only at hloop
    obtain ⟨r_cnt, hr_pow, hr_h⟩ := hloop.2.2.2
    set q := (RCClusterTree.rcLoopM (ArcTri.tri l m r L R).numTris c).ret
    have hr_le : r_cnt ≤ 4 * Nat.log 2 c.size + 3 := RCClusterTree.pow_five_four_bound hr_pow
    have hlog_le : Nat.log 2 c.size ≤ Nat.log 2 H.size := Nat.log_mono_right (by omega)
    have hqh : q.height ≤ 12 * Nat.log 2 H.size + 9 := by omega
    simp only [buildMinQueryM, TimeM.time_bind, TimeM.ret_bind, hc_eq, TimeM.time_pure,
      TimeM.ret_pure, add_zero]
    refine ⟨by omega, q, rfl, hqh, ?_⟩
    intro a b
    have hex_min : ∃ pStar, q.HasVertex pStar ∧
        ∀ w, w < H.size → diagramFn H[pStar]! (a, b) ≤ diagramFn H[w]! (a, b) := by
      have hne : (Finset.univ : Finset (Fin H.size)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨pFin, _, hpMin⟩ :=
        Finset.exists_min_image Finset.univ (fun i : Fin H.size ↦ diagramFn H[i.1]! (a, b)) hne
      refine ⟨pFin.1, (hloop.2.2.1 pFin.1).mpr (hc_cov pFin.1 (Nat.zero_le _) (by omega)), ?_⟩
      intro w hw
      exact hpMin ⟨w, hw⟩ (Finset.mem_univ _)
    have hqspec := q.queryMinM_spec hH hv hloc hloop.2.1 a b hex_min
    dsimp only at hqspec
    refine ⟨hqspec.1, ?_, by omega⟩
    intro w hw
    rw [shiftedProduct_le_iff_diagramFn]
    exact hqspec.2.1 w hw

end Papers.arxiv_2007_08123
