module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09152.LarsTwoTreeState

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LARS Two-Tree Crossing, Joining, and KKT Uniqueness Bounds (Section 5)

This module proves that under the two-tree inductive invariant `TwoTreeInv` and Assumption A1
(`HasUniqueShortestPaths`), LARS active-edge crossing times vanish identically (Section 5(b)),
LARS joining times coincide with `twoTreesJoinVal` (Section 5(a)), and `larsBeta` is the unique
Lasso minimizer on `(twoTreesNextJoin, lamMax]` for Dong, Taghvaei, and Georgiou (*Lasso
formulation of the shortest path problem*, `arXiv:2005.09152v1`, Section 5) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2005_09152.twoTrees_signedBeta_nonneg`,
  `twoTrees_signedBeta_pos_of_lt`: nonnegativity on `[0, lamMax]` and positivity on `[0, lamMax)`.
* `Papers.arxiv_2005_09152.twoTrees_larsCrossTime_eq_zero`,
  `twoTrees_larsNextCross_eq_zero`: Section 5(b) vanishing of two-tree crossing times.
* `Papers.arxiv_2005_09152.twoTrees_larsJoinTime_eq_twoTreesJoinVal`,
  `twoTrees_larsNextBreak_eq`: Section 5(a) joining time and next breakpoint characterization.
* `Papers.arxiv_2005_09152.twoTrees_kkt_on_Icc`, `twoTrees_equicorr_eq_on_Ioc`,
  `twoTrees_equicorr_subset_at_break`, `twoTrees_unique_on_Ioc`: KKT optimality on
  `[twoTreesNextJoin, lamMax]`, equicorrelation equality on `(twoTreesNextJoin, lamMax]`,
  breakpoint equicorrelation inclusion, and uniqueness on `(twoTreesNextJoin, lamMax]`.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

section TwoTreeIntervalBounds

variable {V : Type*} {G : SimpleGraph V}

private lemma sum_treeDist_eq {w : V → V → ℝ} {r : V} {S : Finset V} {A : Finset G.edgeSet}
    (hSPT : IsShortestPathTree G w r S A) :
    ∑ v ∈ S, treeDist S A hSPT.isTree r hSPT.root_mem w v = ∑ v ∈ S, G.weightedDist w r v :=
  Finset.sum_congr rfl fun v hv ↦ by
    rw [treeDist_mem S A hSPT.isTree r hSPT.root_mem w hv, hSPT.treeDist_eq_weightedDist v hv]

private lemma treeDist_eq_of_spt {w : V → V → ℝ} {r : V} {S : Finset V} {A : Finset G.edgeSet}
    (hSPT : IsShortestPathTree G w r S A) {v : V} (hv : v ∈ S) :
    treeDist S A hSPT.isTree r hSPT.root_mem w v = G.weightedDist w r v := by
  rw [treeDist_mem S A hSPT.isTree r hSPT.root_mem w hv, hSPT.treeDist_eq_weightedDist v hv]

private lemma edge_cross_cases [DecidableEq V] {o : EdgeOrientation G} {Ts Tt : Finset V}
    {e : G.edgeSet}
    (hcross : ¬ ((o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
      (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt))) :
    (o.src e ∈ Ts ∧ o.dst e ∈ Tt) ∨
    (o.dst e ∈ Ts ∧ o.src e ∈ Tt) ∨
    (o.src e ∈ Ts ∧ o.dst e ∉ Ts ∪ Tt) ∨
    (o.dst e ∈ Ts ∧ o.src e ∉ Ts ∪ Tt) ∨
    (o.src e ∈ Tt ∧ o.dst e ∉ Ts ∪ Tt) ∨
    (o.dst e ∈ Tt ∧ o.src e ∉ Ts ∪ Tt) := by
  by_cases hts : o.src e ∈ Ts
  · by_cases hhs : o.dst e ∈ Ts
    · exact absurd (Or.inl ⟨hts, hhs⟩) hcross
    · by_cases hht : o.dst e ∈ Tt
      · exact Or.inl ⟨hts, hht⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hts, by rw [Finset.mem_union]; exact not_or.mpr ⟨hhs, hht⟩⟩))
  · by_cases htt : o.src e ∈ Tt
    · by_cases hhs : o.dst e ∈ Ts
      · exact Or.inr (Or.inl ⟨hhs, htt⟩)
      · by_cases hht : o.dst e ∈ Tt
        · exact absurd (Or.inr (Or.inl ⟨htt, hht⟩)) hcross
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨htt, by rw [Finset.mem_union]; exact not_or.mpr ⟨hhs, hht⟩⟩))))
    · have ht_u : o.src e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hts, htt⟩
      by_cases hhs : o.dst e ∈ Ts
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hhs, ht_u⟩)))
      · by_cases hht : o.dst e ∈ Tt
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hht, ht_u⟩))))
        · have hh_u : o.dst e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hhs, hht⟩
          exact absurd (Or.inr (Or.inr ⟨ht_u, hh_u⟩)) hcross

private lemma twoTrees_signedBeta_factor (R S : Finset V) (d : V → ℝ) (we lam : ℝ)
    (hS : (S.card : ℝ) ≠ 0) :
    we * (R.card : ℝ) / (S.card : ℝ) -
        lam * (we * (∑ v ∈ R, d v - (R.card : ℝ) / (S.card : ℝ) * ∑ u ∈ S, d u)) =
      we * (S.card : ℝ)⁻¹ *
        ∑ v ∈ R, (1 - lam * ((S.card : ℝ) * d v - ∑ u ∈ S, d u)) := by
  have hsum_exp : ∑ v ∈ R, (1 - lam * ((S.card : ℝ) * d v - ∑ u ∈ S, d u)) =
      (R.card : ℝ) - lam * ((S.card : ℝ) * ∑ v ∈ R, d v -
        (R.card : ℝ) * ∑ u ∈ S, d u) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [hsum_exp]
  field_simp [hS]

variable [Fintype V] [DecidableEq V]

private lemma twoTrees_signedBeta_eq_s [Finite G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) (lam : ℝ)
    (e : (As ∪ At : Finset G.edgeSet)) (hes : e.1 ∈ As) :
    twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem e *
      larsBeta o w s t (As ∪ At)
        (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
          hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam e.1 =
      edgeWeight o w e.1 * (Ts.card : ℝ)⁻¹ *
        ∑ v ∈ treeSubtree o Ts As hstate.hsSPT.isTree s hstate.hsSPT.root_mem ⟨e.1, hes⟩,
          (1 - lam * ((Ts.card : ℝ) * G.weightedDist w s v -
            ∑ u ∈ Ts, G.weightedDist w s u)) := by
  let sgn := twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
    hstate.hsSPT.root_mem hstate.htSPT.root_mem
  set R := treeSubtree o Ts As hstate.hsSPT.isTree s hstate.hsSPT.root_mem ⟨e.1, hes⟩
  have hTs_ne : (Ts.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s, hstate.hsSPT.root_mem⟩).ne'
  rw [larsBeta_apply_mem o w s t (As ∪ At) sgn lam e.2, larsBetaActive_apply, mul_sub,
    mul_left_comm (sgn e) lam _,
    twoTrees_larsA_s o hw Ts Tt hstate.hdisj As At (As ∪ At) rfl
      (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
      hstate.hsSPT.isTree hstate.htSPT.isTree s t hstate.hsSPT.root_mem hstate.htSPT.root_mem e hes,
    twoTrees_larsB_s o hw Ts Tt hstate.hdisj As At (As ∪ At) rfl
      (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
      hstate.hsSPT.isTree hstate.htSPT.isTree s t hstate.hsSPT.root_mem hstate.htSPT.root_mem e hes,
    Finset.sum_congr rfl (fun v hv ↦ treeDist_eq_of_spt hstate.hsSPT
      (treeSubtree_subset o Ts As hstate.hsSPT.isTree s hstate.hsSPT.root_mem _ hv)),
    sum_treeDist_eq hstate.hsSPT]
  exact twoTrees_signedBeta_factor R Ts (G.weightedDist w s) (edgeWeight o w e.1) lam hTs_ne

private lemma twoTrees_signedBeta_eq_t [Finite G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) (lam : ℝ)
    (e : (As ∪ At : Finset G.edgeSet)) (het : e.1 ∈ At) :
    twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem e *
      larsBeta o w s t (As ∪ At)
        (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
          hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam e.1 =
      edgeWeight o w e.1 * (Tt.card : ℝ)⁻¹ *
        ∑ v ∈ treeSubtree o Tt At hstate.htSPT.isTree t hstate.htSPT.root_mem ⟨e.1, het⟩,
          (1 - lam * ((Tt.card : ℝ) * G.weightedDist w t v -
            ∑ u ∈ Tt, G.weightedDist w t u)) := by
  let sgn := twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
    hstate.hsSPT.root_mem hstate.htSPT.root_mem
  set R := treeSubtree o Tt At hstate.htSPT.isTree t hstate.htSPT.root_mem ⟨e.1, het⟩
  have hTt_ne : (Tt.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨t, hstate.htSPT.root_mem⟩).ne'
  rw [larsBeta_apply_mem o w s t (As ∪ At) sgn lam e.2, larsBetaActive_apply, mul_sub,
    mul_left_comm (sgn e) lam _,
    twoTrees_larsA_t o hw Ts Tt hstate.hdisj As At (As ∪ At) rfl
      (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
      hstate.hsSPT.isTree hstate.htSPT.isTree s t hstate.hsSPT.root_mem hstate.htSPT.root_mem e het,
    twoTrees_larsB_t o hw Ts Tt hstate.hdisj As At (As ∪ At) rfl
      (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
      hstate.hsSPT.isTree hstate.htSPT.isTree s t hstate.hsSPT.root_mem hstate.htSPT.root_mem e het,
    Finset.sum_congr rfl (fun v hv ↦ treeDist_eq_of_spt hstate.htSPT
      (treeSubtree_subset o Tt At hstate.htSPT.isTree t hstate.htSPT.root_mem _ hv)),
    sum_treeDist_eq hstate.htSPT]
  exact twoTrees_signedBeta_factor R Tt (G.weightedDist w t) (edgeWeight o w e.1) lam hTt_ne

lemma twoTrees_signedBeta_nonneg [Finite G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {lam : ℝ}
    (h0 : 0 ≤ lam) (hlam : lam ≤ lamMax) (e : (As ∪ At : Finset G.edgeSet)) :
    0 ≤ twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem e *
      larsBeta o w s t (As ∪ At)
        (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
          hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam e.1 := by
  have hs := hstate.hsSPT.root_mem
  have ht := hstate.htSPT.root_mem
  rcases Finset.mem_union.mp e.2 with hes | het
  · rw [twoTrees_signedBeta_eq_s o hw hstate lam e hes]
    have hc : 0 ≤ edgeWeight o w e.1 * (Ts.card : ℝ)⁻¹ :=
      mul_nonneg (edgeWeight_pos o hw e.1).le (by positivity)
    refine mul_nonneg hc (Finset.sum_nonneg fun v hv ↦ ?_)
    have hvTs := treeSubtree_subset o Ts As hstate.hsSPT.isTree s hs _ hv
    have hbnd := hstate.hbound_s v hvTs
    set diff := (Ts.card : ℝ) * G.weightedDist w s v - ∑ u ∈ Ts, G.weightedDist w s u
    have h1 : lam * diff ≤ 1 := by
      by_cases hd : 0 ≤ diff
      · exact le_trans (mul_le_mul_of_nonneg_right hlam hd) hbnd
      · push Not at hd; exact le_trans (mul_nonpos_of_nonneg_of_nonpos h0 hd.le) zero_le_one
    linarith
  · rw [twoTrees_signedBeta_eq_t o hw hstate lam e het]
    have hc : 0 ≤ edgeWeight o w e.1 * (Tt.card : ℝ)⁻¹ :=
      mul_nonneg (edgeWeight_pos o hw e.1).le (by positivity)
    refine mul_nonneg hc (Finset.sum_nonneg fun v hv ↦ ?_)
    have hvTt := treeSubtree_subset o Tt At hstate.htSPT.isTree t ht _ hv
    have hbnd := hstate.hbound_t v hvTt
    set diff := (Tt.card : ℝ) * G.weightedDist w t v - ∑ u ∈ Tt, G.weightedDist w t u
    have h1 : lam * diff ≤ 1 := by
      by_cases hd : 0 ≤ diff
      · exact le_trans (mul_le_mul_of_nonneg_right hlam hd) hbnd
      · push Not at hd; exact le_trans (mul_nonpos_of_nonneg_of_nonpos h0 hd.le) zero_le_one
    linarith

lemma twoTrees_signedBeta_pos_of_lt [Finite G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {lam : ℝ}
    (h0 : 0 ≤ lam) (hlam : lam < lamMax) (e : (As ∪ At : Finset G.edgeSet)) :
    0 < twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem e *
      larsBeta o w s t (As ∪ At)
        (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
          hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam e.1 := by
  have hs := hstate.hsSPT.root_mem
  have ht := hstate.htSPT.root_mem
  have hterm_pos : ∀ {r : V} {S : Finset V}
      (hb : ∀ a ∈ S, lamMax * ((S.card : ℝ) * G.weightedDist w r a -
        ∑ u ∈ S, G.weightedDist w r u) ≤ 1)
      (R : Finset V) (hRne : R.Nonempty) (hRsub : R ⊆ S),
      0 < ∑ v ∈ R, (1 - lam * ((S.card : ℝ) * G.weightedDist w r v -
        ∑ u ∈ S, G.weightedDist w r u)) := by
    intro r S hb R hRne hRsub
    refine Finset.sum_pos (fun v hv ↦ ?_) hRne
    have h1 : lam * ((S.card : ℝ) * G.weightedDist w r v - ∑ u ∈ S, G.weightedDist w r u) < 1 := by
      set diff := (S.card : ℝ) * G.weightedDist w r v - ∑ u ∈ S, G.weightedDist w r u
      by_cases hd : 0 < diff
      · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlam hd) (hb v (hRsub hv))
      · push Not at hd; exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos h0 hd) one_pos
    linarith
  rcases Finset.mem_union.mp e.2 with hes | het
  · rw [twoTrees_signedBeta_eq_s o hw hstate lam e hes]
    have hc : 0 < edgeWeight o w e.1 * (Ts.card : ℝ)⁻¹ :=
      mul_pos (edgeWeight_pos o hw e.1)
        (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩)))
    exact mul_pos hc (hterm_pos hstate.hbound_s
      (treeSubtree o Ts As hstate.hsSPT.isTree s hs ⟨e.1, hes⟩)
      (treeSubtree_nonempty o Ts As (hstate.hsSPT.src_dst_mem o) hstate.hsSPT.isTree s hs _)
      (treeSubtree_subset o Ts As hstate.hsSPT.isTree s hs _))
  · rw [twoTrees_signedBeta_eq_t o hw hstate lam e het]
    have hc : 0 < edgeWeight o w e.1 * (Tt.card : ℝ)⁻¹ :=
      mul_pos (edgeWeight_pos o hw e.1)
        (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, ht⟩)))
    exact mul_pos hc (hterm_pos hstate.hbound_t
      (treeSubtree o Tt At hstate.htSPT.isTree t ht ⟨e.1, het⟩)
      (treeSubtree_nonempty o Tt At (hstate.htSPT.src_dst_mem o) hstate.htSPT.isTree t ht _)
      (treeSubtree_subset o Tt At hstate.htSPT.isTree t ht _))

/-- Section 5(b): every active edge has zero crossing time below `lamMax`. -/
theorem twoTrees_larsCrossTime_eq_zero [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    (e : (As ∪ At : Finset G.edgeSet)) :
    larsCrossTime o w s t (As ∪ At)
      (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem) (lamMax : WithTop ℝ) e = 0 := by
  rw [larsCrossTime_def]; dsimp only
  split_ifs with h
  · exfalso
    rcases h with ⟨h0, hlt⟩
    rw [WithTop.coe_lt_coe] at hlt
    set r := larsA o w s t (As ∪ At) e /
      larsB o w (As ∪ At) (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree
        hstate.htSPT.isTree s t hstate.hsSPT.root_mem hstate.htSPT.root_mem) e
    have hb_ne : larsB o w (As ∪ At)
        (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
          hstate.hsSPT.root_mem hstate.htSPT.root_mem) e ≠ 0 := by
      intro hb0; simp [r, hb0] at h0
    have hpos := twoTrees_signedBeta_pos_of_lt o hw hstate h0.le hlt e
    rw [larsBeta_apply_mem o w s t (As ∪ At) _ r e.2, larsBetaActive_apply,
      div_mul_cancel₀ _ hb_ne, sub_self, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · rfl

/-- Section 5(b): the aggregate two-tree crossing time vanishes identically. -/
theorem twoTrees_larsNextCross_eq_zero [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    larsNextCross o w s t (As ∪ At)
      (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem) (lamMax : WithTop ℝ) = 0 := by
  refine le_antisymm ?_ (larsNextCross_nonneg o w s t (As ∪ At) _ lamMax)
  rw [larsNextCross_le_iff]
  exact ⟨le_rfl, fun e ↦ le_of_eq (twoTrees_larsCrossTime_eq_zero o hw hstate e)⟩

omit [Fintype V] [DecidableEq V] in
private lemma negCand_not_in_Ioo_front {w : V → V → ℝ} {r : V} {S : Finset V}
    (hr : r ∈ S) {lamMax : ℝ} (hlam : 0 < lamMax)
    (hb : ∀ a ∈ S, lamMax * ((S.card : ℝ) * G.weightedDist w r a -
      ∑ x ∈ S, G.weightedDist w r x) ≤ 1)
    {u : V} (hu : u ∈ S) {we : ℝ} (hwe : 0 < we) :
    let c := 1 / ((S.card : ℝ) * (G.weightedDist w r u - we) - ∑ x ∈ S, G.weightedDist w r x)
    ¬ (0 < c ∧ c < lamMax) := by
  intro c ⟨hc0, hclt⟩
  set den := (S.card : ℝ) * (G.weightedDist w r u - we) - ∑ x ∈ S, G.weightedDist w r x
  have hden_pos : 0 < den := by
    by_contra hle; push Not at hle
    exact absurd hc0 (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos zero_le_one hle))
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨r, hr⟩)
  have h1 : 1 < lamMax * den := by
    have hmul := mul_lt_mul_of_pos_right hclt hden_pos
    rw [one_div_mul_cancel hden_pos.ne'] at hmul
    linarith
  have hdiff : den = ((S.card : ℝ) * G.weightedDist w r u - ∑ x ∈ S, G.weightedDist w r x) -
      (S.card : ℝ) * we := by simp only [den]; ring
  have h2 : lamMax * den < lamMax *
      ((S.card : ℝ) * G.weightedDist w r u - ∑ x ∈ S, G.weightedDist w r x) := by
    rw [hdiff, mul_sub]; linarith [mul_pos hlam (mul_pos hS_pos hwe)]
  linarith [hb u hu]

omit [Fintype V] in
private lemma negCand_not_in_Ioo_bridge {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {u v : V} (hu : u ∈ Ts) (hv : v ∈ Tt) {we : ℝ} (hwe : 0 < we) :
    let c := ((Ts.card : ℝ) + (Tt.card : ℝ)) /
      ((Ts.card : ℝ) * (Tt.card : ℝ) *
          (G.weightedDist w s u - we + G.weightedDist w t v) -
        (Tt.card : ℝ) * ∑ x ∈ Ts, G.weightedDist w s x -
        (Ts.card : ℝ) * ∑ y ∈ Tt, G.weightedDist w t y)
    ¬ (0 < c ∧ c < lamMax) := by
  intro c ⟨hc0, hclt⟩
  set den := (Ts.card : ℝ) * (Tt.card : ℝ) *
      (G.weightedDist w s u - we + G.weightedDist w t v) -
    (Tt.card : ℝ) * ∑ x ∈ Ts, G.weightedDist w s x -
    (Ts.card : ℝ) * ∑ y ∈ Tt, G.weightedDist w t y
  have hTs_pos : (0 : ℝ) < (Ts.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hstate.hsSPT.root_mem⟩)
  have hTt_pos : (0 : ℝ) < (Tt.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, hstate.htSPT.root_mem⟩)
  have hsum_pos : (0 : ℝ) < (Ts.card : ℝ) + (Tt.card : ℝ) := add_pos hTs_pos hTt_pos
  have hden_pos : 0 < den := by
    by_contra hle; push Not at hle
    exact absurd hc0 (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hsum_pos.le hle))
  have h1 : (Ts.card : ℝ) + (Tt.card : ℝ) < lamMax * den := by
    have hmul := mul_lt_mul_of_pos_right hclt hden_pos
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith
  have hdiff : lamMax * den =
      (Tt.card : ℝ) * (lamMax * ((Ts.card : ℝ) * G.weightedDist w s u -
        ∑ x ∈ Ts, G.weightedDist w s x)) +
      (Ts.card : ℝ) * (lamMax * ((Tt.card : ℝ) * G.weightedDist w t v -
        ∑ y ∈ Tt, G.weightedDist w t y)) -
      lamMax * (Ts.card : ℝ) * (Tt.card : ℝ) * we := by
    simp only [den]; ring
  have hbs := mul_le_mul_of_nonneg_left (hstate.hbound_s u hu) hTt_pos.le
  have hbt := mul_le_mul_of_nonneg_left (hstate.hbound_t v hv) hTs_pos.le
  have hwe_pos : 0 < lamMax * (Ts.card : ℝ) * (Tt.card : ℝ) * we :=
    mul_pos (mul_pos (mul_pos hstate.hlam_pos hTs_pos) hTt_pos) hwe
  linarith

omit [DecidableEq V] in
private lemma larsJoinTime_neg_sign (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V)
    (A : Finset G.edgeSet) (sgn : A → ℝ) (lamMax : ℝ) (e : G.edgeSet) :
    larsJoinTime o w s t A sgn (lamMax : WithTop ℝ) e =
      max (if 0 < larsJoinCandidate o w s t A sgn e (-1) ∧
          (larsJoinCandidate o w s t A sgn e (-1) : WithTop ℝ) < lamMax then
          larsJoinCandidate o w s t A sgn e (-1) else 0)
        (if 0 < larsJoinCandidate o w s t A sgn e 1 ∧
          (larsJoinCandidate o w s t A sgn e 1 : WithTop ℝ) < lamMax then
          larsJoinCandidate o w s t A sgn e 1 else 0) := by
  rw [larsJoinTime_def, max_comm]

/-- Section 5(a): under `TwoTreeInv`, `larsJoinTime` coincides identically with `twoTreesJoinVal`
on every edge `e : G.edgeSet`. -/
theorem twoTrees_larsJoinTime_eq_twoTreesJoinVal [Finite G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) (e : G.edgeSet) :
    larsJoinTime o w s t (As ∪ At)
      (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem) (lamMax : WithTop ℝ) e =
      twoTreesJoinVal o w s t Ts Tt e := by
  classical
  have hs := hstate.hsSPT.root_mem
  have ht := hstate.htSPT.root_mem
  have hAs := hstate.hsSPT.src_dst_mem o
  have hAt := hstate.htSPT.src_dst_mem o
  set sgn := twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht
  have hd_s : ∀ v ∈ Ts, treeDist Ts As hstate.hsSPT.isTree s hs w v = G.weightedDist w s v :=
    fun _ hv ↦ treeDist_eq_of_spt hstate.hsSPT hv
  have hd_t : ∀ v ∈ Tt, treeDist Tt At hstate.htSPT.isTree t ht w v = G.weightedDist w t v :=
    fun _ hv ↦ treeDist_eq_of_spt hstate.htSPT hv
  have hsum_s := sum_treeDist_eq hstate.hsSPT
  have hsum_t := sum_treeDist_eq hstate.htSPT
  have hTs_pos : (0 : ℝ) < (Ts.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩)
  have hTt_pos : (0 : ℝ) < (Tt.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, ht⟩)
  have hsame : ∀ σ : ℝ,
      ((o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
        (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)) →
      larsJoinCandidate o w s t (As ∪ At) sgn e σ = 0 := fun σ h ↦ by
    rcases h with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩
    · exact twoTrees_larsJoinCandidate_same_tree_s o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e ht1 hh1 σ
    · exact twoTrees_larsJoinCandidate_same_tree_t o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e ht1 hh1 σ
    · rw [Finset.mem_union, not_or] at ht1 hh1
      exact twoTrees_larsJoinCandidate_omega_omega o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e ht1.1 ht1.2 hh1.1 hh1.2 σ
  have hlt_val := twoTreesJoinVal_lt_lamMax o hstate e
  by_cases hsame_case : (o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
      (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)
  · rw [larsJoinTime_def, hsame 1 hsame_case, hsame (-1) hsame_case,
      twoTreesJoinVal_eq_zero_of_same_or_omega o w hstate.hdisj hsame_case]
    simp
  · rcases edge_cross_cases hsame_case with ⟨ht_s, hh_t⟩ | ⟨hh_s, ht_t⟩ |
        ⟨ht_s, hz⟩ | ⟨hh_s, hz⟩ | ⟨ht_t, hz⟩ | ⟨hh_t, hz⟩
    · rw [larsJoinTime_def]; dsimp only
      have hpos := twoTrees_larsJoinCandidate_ts_tt o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e (o.mk_eq e).symm ht_s hh_t
      have hneg := twoTrees_larsJoinCandidate_ts_tt_neg o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e (o.mk_eq e).symm ht_s hh_t
      dsimp only at hpos hneg; simp only [↓reduceIte] at hpos hneg
      rw [hd_s _ ht_s, hd_t _ hh_t, hsum_s, hsum_t, edgeWeight_def o w e] at hpos hneg
      rw [← bridgeDen_def] at hpos
      have hval := twoTreesJoinVal_ts_tt (s := s) (t := t) o w hstate.hdisj (o.mk_eq e).symm
        ht_s hh_t
      rw [← hval] at hpos
      have hden_pos := bridgeDen_pos hstate ht_s hh_t (o.adj_src_dst e)
      have hc_pos : 0 < larsJoinCandidate o w s t (As ∪ At) sgn e 1 := by
        rw [hpos, hval]; exact div_pos (add_pos hTs_pos hTt_pos) hden_pos
      have hc_lt : (larsJoinCandidate o w s t (As ∪ At) sgn e 1 : WithTop ℝ) < lamMax := by
        rw [WithTop.coe_lt_coe, hpos]; exact hlt_val
      have hc_neg := negCand_not_in_Ioo_bridge hstate ht_s hh_t (hw.pos (o.adj_src_dst e))
      dsimp only at hc_neg
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc_pos, hc_lt⟩ h,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, WithTop.coe_lt_coe.mp h.2⟩ (hneg ▸ hc_neg),
        hpos, max_eq_left (hval ▸ div_nonneg (add_pos hTs_pos hTt_pos).le hden_pos.le)]
    · rw [larsJoinTime_neg_sign]
      have hmk : e.1 = s(o.dst e, o.src e) := by rw [Sym2.eq_swap, o.mk_eq]
      have hpos := twoTrees_larsJoinCandidate_ts_tt o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e hmk hh_s ht_t
      have hneg := twoTrees_larsJoinCandidate_ts_tt_neg o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e hmk hh_s ht_t
      dsimp only at hpos hneg; simp only [o.src_ne_dst e, ↓reduceIte, neg_neg] at hpos hneg
      rw [hd_s _ hh_s, hd_t _ ht_t, hsum_s, hsum_t, edgeWeight_eq_of_eq_mk o hw.symm hmk]
        at hpos hneg
      rw [← bridgeDen_def] at hpos
      have hval := twoTreesJoinVal_ts_tt (s := s) (t := t) o w hstate.hdisj hmk hh_s ht_t
      rw [← hval] at hpos
      have hden_pos := bridgeDen_pos hstate hh_s ht_t (o.adj_src_dst e).symm
      have hc_pos : 0 < larsJoinCandidate o w s t (As ∪ At) sgn e (-1) := by
        rw [hpos, hval]; exact div_pos (add_pos hTs_pos hTt_pos) hden_pos
      have hc_lt : (larsJoinCandidate o w s t (As ∪ At) sgn e (-1) : WithTop ℝ) < lamMax := by
        rw [WithTop.coe_lt_coe, hpos]; exact hlt_val
      have hc_neg := negCand_not_in_Ioo_bridge hstate hh_s ht_t (hw.pos (o.adj_src_dst e).symm)
      dsimp only at hc_neg
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc_pos, hc_lt⟩ h,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, WithTop.coe_lt_coe.mp h.2⟩ (hneg ▸ hc_neg),
        hpos, max_eq_left (hval ▸ div_nonneg (add_pos hTs_pos hTt_pos).le hden_pos.le)]
    · rw [Finset.mem_union, not_or] at hz
      rw [larsJoinTime_def]; dsimp only
      have hpos := twoTrees_larsJoinCandidate_ts_omega o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e (o.mk_eq e).symm
        ht_s hz.1 hz.2
      have hneg := twoTrees_larsJoinCandidate_ts_omega_neg o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e (o.mk_eq e).symm
        ht_s hz.1 hz.2
      dsimp only at hpos hneg; simp only [↓reduceIte] at hpos hneg
      rw [hd_s _ ht_s, hsum_s, edgeWeight_def o w e] at hpos hneg
      rw [← tsFrontDen_def] at hpos
      have hval := twoTreesJoinVal_ts_omega (s := s) (t := t) o w (o.mk_eq e).symm ht_s hz.1 hz.2
      rw [← hval] at hpos
      have hz' : o.dst e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr hz
      have hden_pos := tsFrontDen_pos hstate ht_s hz' (o.adj_src_dst e)
      have hc_pos : 0 < larsJoinCandidate o w s t (As ∪ At) sgn e 1 := by
        rw [hpos, hval]; exact one_div_pos.mpr hden_pos
      have hc_lt : (larsJoinCandidate o w s t (As ∪ At) sgn e 1 : WithTop ℝ) < lamMax := by
        rw [WithTop.coe_lt_coe, hpos]; exact hlt_val
      have hc_neg := negCand_not_in_Ioo_front hs hstate.hlam_pos hstate.hbound_s ht_s
        (hw.pos (o.adj_src_dst e))
      dsimp only at hc_neg
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc_pos, hc_lt⟩ h,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, WithTop.coe_lt_coe.mp h.2⟩ (hneg ▸ hc_neg),
        hpos, max_eq_left (hval ▸ one_div_nonneg.mpr hden_pos.le)]
    · rw [Finset.mem_union, not_or] at hz
      rw [larsJoinTime_neg_sign]
      have hmk : e.1 = s(o.dst e, o.src e) := by rw [Sym2.eq_swap, o.mk_eq]
      have hpos := twoTrees_larsJoinCandidate_ts_omega o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e hmk hh_s hz.1 hz.2
      have hneg := twoTrees_larsJoinCandidate_ts_omega_neg o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e hmk hh_s hz.1 hz.2
      dsimp only at hpos hneg; simp only [o.src_ne_dst e, ↓reduceIte, neg_neg] at hpos hneg
      rw [hd_s _ hh_s, hsum_s, edgeWeight_eq_of_eq_mk o hw.symm hmk] at hpos hneg
      rw [← tsFrontDen_def] at hpos
      have hval := twoTreesJoinVal_ts_omega (s := s) (t := t) o w hmk hh_s hz.1 hz.2
      rw [← hval] at hpos
      have hz' : o.src e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr hz
      have hden_pos := tsFrontDen_pos hstate hh_s hz' (o.adj_src_dst e).symm
      have hc_pos : 0 < larsJoinCandidate o w s t (As ∪ At) sgn e (-1) := by
        rw [hpos, hval]; exact one_div_pos.mpr hden_pos
      have hc_lt : (larsJoinCandidate o w s t (As ∪ At) sgn e (-1) : WithTop ℝ) < lamMax := by
        rw [WithTop.coe_lt_coe, hpos]; exact hlt_val
      have hc_neg := negCand_not_in_Ioo_front hs hstate.hlam_pos hstate.hbound_s hh_s
        (hw.pos (o.adj_src_dst e).symm)
      dsimp only at hc_neg
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc_pos, hc_lt⟩ h,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, WithTop.coe_lt_coe.mp h.2⟩ (hneg ▸ hc_neg),
        hpos, max_eq_left (hval ▸ one_div_nonneg.mpr hden_pos.le)]
    · rw [Finset.mem_union, not_or] at hz
      rw [larsJoinTime_neg_sign]
      have hpos := twoTrees_larsJoinCandidate_tt_omega o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e (o.mk_eq e).symm
        ht_t hz.1 hz.2
      have hneg := twoTrees_larsJoinCandidate_tt_omega_neg o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e (o.mk_eq e).symm
        ht_t hz.1 hz.2
      dsimp only at hpos hneg
      simp only [(o.src_ne_dst e).symm, ↓reduceIte, neg_neg] at hpos hneg
      rw [hd_t _ ht_t, hsum_t, edgeWeight_def o w e] at hpos hneg
      rw [← tsFrontDen_def] at hpos
      have hval := twoTreesJoinVal_tt_omega (s := s) (t := t) o w hstate.hdisj (o.mk_eq e).symm
        ht_t hz.1 hz.2
      rw [← hval] at hpos
      have hz' : o.dst e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr hz
      have hden_pos := ttFrontDen_pos hstate ht_t hz' (o.adj_src_dst e)
      have hc_pos : 0 < larsJoinCandidate o w s t (As ∪ At) sgn e (-1) := by
        rw [hpos, hval]; exact one_div_pos.mpr hden_pos
      have hc_lt : (larsJoinCandidate o w s t (As ∪ At) sgn e (-1) : WithTop ℝ) < lamMax := by
        rw [WithTop.coe_lt_coe, hpos]; exact hlt_val
      have hc_neg := negCand_not_in_Ioo_front ht hstate.hlam_pos hstate.hbound_t ht_t
        (hw.pos (o.adj_src_dst e))
      dsimp only at hc_neg
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc_pos, hc_lt⟩ h,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, WithTop.coe_lt_coe.mp h.2⟩ (hneg ▸ hc_neg),
        hpos, max_eq_left (hval ▸ one_div_nonneg.mpr hden_pos.le)]
    · rw [Finset.mem_union, not_or] at hz
      rw [larsJoinTime_def]; dsimp only
      have hmk : e.1 = s(o.dst e, o.src e) := by rw [Sym2.eq_swap, o.mk_eq]
      have hpos := twoTrees_larsJoinCandidate_tt_omega o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e hmk hh_t hz.1 hz.2
      have hneg := twoTrees_larsJoinCandidate_tt_omega_neg o hw Ts Tt hstate.hdisj As At (As ∪ At)
        rfl hAs hAt hstate.hsSPT.isTree hstate.htSPT.isTree s t hs ht e hmk hh_t hz.1 hz.2
      dsimp only at hpos hneg; simp only [↓reduceIte] at hpos hneg
      rw [hd_t _ hh_t, hsum_t, edgeWeight_eq_of_eq_mk o hw.symm hmk] at hpos hneg
      rw [← tsFrontDen_def] at hpos
      have hval := twoTreesJoinVal_tt_omega (s := s) (t := t) o w hstate.hdisj hmk hh_t hz.1 hz.2
      rw [← hval] at hpos
      have hz' : o.src e ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr hz
      have hden_pos := ttFrontDen_pos hstate hh_t hz' (o.adj_src_dst e).symm
      have hc_pos : 0 < larsJoinCandidate o w s t (As ∪ At) sgn e 1 := by
        rw [hpos, hval]; exact one_div_pos.mpr hden_pos
      have hc_lt : (larsJoinCandidate o w s t (As ∪ At) sgn e 1 : WithTop ℝ) < lamMax := by
        rw [WithTop.coe_lt_coe, hpos]; exact hlt_val
      have hc_neg := negCand_not_in_Ioo_front ht hstate.hlam_pos hstate.hbound_t hh_t
        (hw.pos (o.adj_src_dst e).symm)
      dsimp only at hc_neg
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc_pos, hc_lt⟩ h,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, WithTop.coe_lt_coe.mp h.2⟩ (hneg ▸ hc_neg),
        hpos, max_eq_left (hval ▸ one_div_nonneg.mpr hden_pos.le)]

/-- Under `TwoTreeInv`, the next LARS breakpoint `larsNextBreak` equals `twoTreesNextJoin`. -/
theorem twoTrees_larsNextBreak_eq [Fintype G.edgeSet] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    larsNextBreak o w s t (As ∪ At)
      (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem) (lamMax : WithTop ℝ) =
      twoTreesNextJoin o w s t Ts Tt (As ∪ At) := by
  classical
  rw [larsNextBreak_def, twoTrees_larsNextCross_eq_zero o hw hstate,
    max_eq_left (larsNextJoin_nonneg o w s t (As ∪ At) _ lamMax),
    larsNextJoin_def, twoTreesNextJoin_def]
  congr 1; ext e
  by_cases h1 : e ∈ As <;> by_cases h2 : e ∈ At <;>
    simp [h1, h2, twoTrees_larsJoinTime_eq_twoTreesJoinVal o hw hstate e]

private lemma twoTrees_transpose_scaledIncidence_res [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) (lam : ℝ) (e : G.edgeSet) :
    ((scaledIncidence o w)ᵀ *ᵥ (demandVec s t - scaledIncidence o w *ᵥ
      larsBeta o w s t (As ∪ At) (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree
        hstate.htSPT.isTree s t hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam)) e =
      (twoTreesRes G w s t Ts Tt lam (o.src e) - twoTreesRes G w s t Ts Tt lam (o.dst e)) *
        (edgeWeight o w e)⁻¹ := by
  let sgn := twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
    hstate.hsSPT.root_mem hstate.htSPT.root_mem
  have hres : ∀ v : V,
      (demandVec s t - scaledIncidence o w *ᵥ larsBeta o w s t (As ∪ At) sgn lam) v =
      twoTreesRes G w s t Ts Tt lam v := fun v ↦ by
    rw [Pi.sub_apply, scaledIncidence_mulVec_larsBeta, larsBetaActive_def, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Pi.sub_apply]
    have hQa := twoTrees_Qa_sub_y o hw Ts Tt hstate.hdisj As At (As ∪ At) rfl
      (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
      hstate.hsSPT.isTree hstate.htSPT.isTree s t hstate.hsSPT.root_mem hstate.htSPT.root_mem v
    have hQb := twoTrees_Qb o hw Ts Tt hstate.hdisj As At (As ∪ At) rfl
      (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
      hstate.hsSPT.isTree hstate.htSPT.isTree s t hstate.hsSPT.root_mem hstate.htSPT.root_mem v
    have hdiff : demandVec s t v - ((activeScaledIncidence o w (As ∪ At) *ᵥ
          larsA o w s t (As ∪ At)) v -
        (lam • (activeScaledIncidence o w (As ∪ At) *ᵥ larsB o w (As ∪ At) sgn)) v) =
        -(activeScaledIncidence o w (As ∪ At) *ᵥ larsA o w s t (As ∪ At) - demandVec s t) v +
        lam * (activeScaledIncidence o w (As ∪ At) *ᵥ larsB o w (As ∪ At) sgn) v := by
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
    rw [hdiff, hQa, hQb, sum_treeDist_eq hstate.hsSPT, sum_treeDist_eq hstate.htSPT]
    by_cases hvs : v ∈ Ts
    · have hvt : v ∉ Tt := Finset.disjoint_left.mp hstate.hdisj hvs
      rw [twoTreesRes_of_mem_left hvs, treeDist_eq_of_spt hstate.hsSPT hvs]
      simp [hvs]; ring
    · by_cases hvt : v ∈ Tt
      · rw [twoTreesRes_of_mem_right hstate.hdisj hvt, treeDist_eq_of_spt hstate.htSPT hvt]
        simp [hvs, hvt]
      · rw [twoTreesRes_of_not_mem hvs hvt]; simp [hvs, hvt]
  rw [transpose_scaledIncidence_mulVec o, hres (o.src e), hres (o.dst e)]

private lemma twoTrees_inactive_corr_same_lt [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V}
    (huniq : HasUniqueShortestPaths G w s t) {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {lam : ℝ} (h0 : 0 < lam) {e : G.edgeSet} (he : e ∉ As ∪ At)
    (hsame : (o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
      (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)) :
    |((scaledIncidence o w)ᵀ *ᵥ (demandVec s t - scaledIncidence o w *ᵥ
      larsBeta o w s t (As ∪ At) (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree
        hstate.htSPT.isTree s t hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam)) e| < lam := by
  have hwt_pos : 0 < edgeWeight o w e := edgeWeight_pos o hw e
  have hwt1 : w (o.src e) (o.dst e) = edgeWeight o w e := (edgeWeight_def o w e).symm
  have hwt2 : w (o.dst e) (o.src e) = edgeWeight o w e := (hw.symm _ _).trans hwt1
  rw [twoTrees_transpose_scaledIncidence_res o hw hstate lam e, abs_mul,
    abs_of_pos (inv_pos.mpr hwt_pos)]
  rcases hsame with ⟨ht_s, hh_s⟩ | ⟨ht_t, hh_t⟩ | ⟨ht_u, hh_u⟩
  · have hnotAs : e ∉ As := fun h ↦ he (Finset.mem_union_left _ h)
    have hdiff_eq : twoTreesRes G w s t Ts Tt lam (o.src e) -
        twoTreesRes G w s t Ts Tt lam (o.dst e) =
        lam * (G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)) := by
      rw [twoTreesRes_of_mem_left ht_s, twoTreesRes_of_mem_left hh_s]; ring
    rw [hdiff_eq, abs_mul, abs_of_pos h0]
    have h1 := weightedDist_lt_add_of_notMem_tree hG hw huniq hstate.hsSPT hh_s
      (o.mk_eq e).symm hnotAs
    have h2 := weightedDist_lt_add_of_notMem_tree hG hw huniq hstate.hsSPT ht_s
      (by rw [Sym2.eq_swap, o.mk_eq]) hnotAs
    rw [hwt1] at h1; rw [hwt2] at h2
    have hlt_abs : |G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)| <
        edgeWeight o w e := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc lam * |G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)| *
          (edgeWeight o w e)⁻¹
        < lam * edgeWeight o w e * (edgeWeight o w e)⁻¹ :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt_abs h0) (inv_pos.mpr hwt_pos)
      _ = lam := mul_inv_cancel_right₀ hwt_pos.ne' _
  · have hnotAt : e ∉ At := fun h ↦ he (Finset.mem_union_right _ h)
    have hdiff_eq : twoTreesRes G w s t Ts Tt lam (o.src e) -
        twoTreesRes G w s t Ts Tt lam (o.dst e) =
        lam * (G.weightedDist w t (o.src e) - G.weightedDist w t (o.dst e)) := by
      rw [twoTreesRes_of_mem_right hstate.hdisj ht_t, twoTreesRes_of_mem_right hstate.hdisj hh_t]
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos h0]
    have h1 := weightedDist_lt_add_of_notMem_tree hG hw huniq.symm hstate.htSPT hh_t
      (o.mk_eq e).symm hnotAt
    have h2 := weightedDist_lt_add_of_notMem_tree hG hw huniq.symm hstate.htSPT ht_t
      (by rw [Sym2.eq_swap, o.mk_eq]) hnotAt
    rw [hwt1] at h1; rw [hwt2] at h2
    have hlt_abs : |G.weightedDist w t (o.src e) - G.weightedDist w t (o.dst e)| <
        edgeWeight o w e := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc lam * |G.weightedDist w t (o.src e) - G.weightedDist w t (o.dst e)| *
          (edgeWeight o w e)⁻¹
        < lam * edgeWeight o w e * (edgeWeight o w e)⁻¹ :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt_abs h0) (inv_pos.mpr hwt_pos)
      _ = lam := mul_inv_cancel_right₀ hwt_pos.ne' _
  · rw [Finset.mem_union, not_or] at ht_u hh_u
    rw [twoTreesRes_of_not_mem ht_u.1 ht_u.2, twoTreesRes_of_not_mem hh_u.1 hh_u.2,
      sub_zero, abs_zero, zero_mul]
    exact h0

private lemma twoTrees_inactive_corr_cross_sub [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {lam : ℝ}
    (h0 : 0 ≤ lam) (hlam : lam ≤ lamMax) {e : G.edgeSet}
    (hcross : ¬ ((o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
      (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt))) :
    ∃ K : ℝ, 0 < K ∧
      lam - |((scaledIncidence o w)ᵀ *ᵥ (demandVec s t - scaledIncidence o w *ᵥ larsBeta o w s t
        (As ∪ At) (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree
          s t hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam)) e| =
        K * (lam - twoTreesJoinVal o w s t Ts Tt e) := by
  have hs := hstate.hsSPT.root_mem
  have ht := hstate.htSPT.root_mem
  have hTs_pos : (0 : ℝ) < (Ts.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩)
  have hTt_pos : (0 : ℝ) < (Tt.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, ht⟩)
  have hw_pos : 0 < edgeWeight o w e := edgeWeight_pos o hw e
  rw [twoTrees_transpose_scaledIncidence_res o hw hstate lam e, abs_mul,
    abs_of_pos (inv_pos.mpr hw_pos)]
  have hfront_diff : ∀ {r : V} {S : Finset V} {u z : V} (hr : r ∈ S)
      (hden : 0 < tsFrontDen G w r S u z) (he_mk : e.1 = s(u, z)) (res_u : ℝ)
      (hres : res_u = (S.card : ℝ)⁻¹ - lam * (G.weightedDist w r u -
        (S.card : ℝ)⁻¹ * ∑ x ∈ S, G.weightedDist w r x)) (hnonneg : 0 ≤ res_u),
      lam - |res_u| * (edgeWeight o w e)⁻¹ =
        (tsFrontDen G w r S u z / ((S.card : ℝ) * edgeWeight o w e)) *
          (lam - 1 / tsFrontDen G w r S u z) := by
    intro r S u z hr hden he_mk res_u hres hnonneg
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨r, hr⟩)
    have hwe : edgeWeight o w e = w u z := edgeWeight_eq_of_eq_mk o hw.symm he_mk
    have hden_ne : (S.card : ℝ) * (G.weightedDist w r u + w u z) -
        ∑ x ∈ S, G.weightedDist w r x ≠ 0 := by rw [← tsFrontDen_def]; exact hden.ne'
    have hwu_ne : w u z ≠ 0 := (hwe ▸ hw_pos).ne'
    rw [abs_of_nonneg hnonneg, hres, tsFrontDen_def, hwe]
    field_simp [hS_pos.ne', hwu_ne, hden_ne]
    ring
  have hbridge_diff : ∀ {u v : V} (hden : 0 < bridgeDen G w s t Ts Tt u v)
      (he_mk : e.1 = s(u, v)) (res_u res_v : ℝ)
      (hru : res_u = (Ts.card : ℝ)⁻¹ - lam * (G.weightedDist w s u -
        (Ts.card : ℝ)⁻¹ * ∑ x ∈ Ts, G.weightedDist w s x))
      (hrv : res_v = -(Tt.card : ℝ)⁻¹ + lam * (G.weightedDist w t v -
        (Tt.card : ℝ)⁻¹ * ∑ y ∈ Tt, G.weightedDist w t y))
      (hru0 : 0 ≤ res_u) (hrv0 : res_v ≤ 0),
      lam - |res_u - res_v| * (edgeWeight o w e)⁻¹ =
        (bridgeDen G w s t Ts Tt u v / ((Ts.card : ℝ) * (Tt.card : ℝ) * edgeWeight o w e)) *
          (lam - ((Ts.card : ℝ) + (Tt.card : ℝ)) / bridgeDen G w s t Ts Tt u v) := by
    intro u v hden he_mk res_u res_v hru hrv hru0 hrv0
    have hwe : edgeWeight o w e = w u v := edgeWeight_eq_of_eq_mk o hw.symm he_mk
    have hwu_ne : w u v ≠ 0 := (hwe ▸ hw_pos).ne'
    rw [abs_of_nonneg (sub_nonneg.mpr (le_trans hrv0 hru0)), hru, hrv, hwe]
    calc lam - ((Ts.card : ℝ)⁻¹ - lam * (G.weightedDist w s u -
              (Ts.card : ℝ)⁻¹ * ∑ x ∈ Ts, G.weightedDist w s x) -
            (-(Tt.card : ℝ)⁻¹ + lam * (G.weightedDist w t v -
              (Tt.card : ℝ)⁻¹ * ∑ y ∈ Tt, G.weightedDist w t y))) * (w u v)⁻¹
        = (lam * bridgeDen G w s t Ts Tt u v - ((Ts.card : ℝ) + (Tt.card : ℝ))) /
            ((Ts.card : ℝ) * (Tt.card : ℝ) * w u v) := by
          rw [bridgeDen_def]; field_simp [hTs_pos.ne', hTt_pos.ne', hwu_ne]; ring
      _ = (bridgeDen G w s t Ts Tt u v / ((Ts.card : ℝ) * (Tt.card : ℝ) * w u v)) *
            (lam - ((Ts.card : ℝ) + (Tt.card : ℝ)) / bridgeDen G w s t Ts Tt u v) := by
          field_simp [hTs_pos.ne', hTt_pos.ne', hwu_ne, hden.ne']
  rcases edge_cross_cases hcross with ⟨ht_s, hh_t⟩ | ⟨hh_s, ht_t⟩ |
      ⟨ht_s, hz⟩ | ⟨hh_s, hz⟩ | ⟨ht_t, hz⟩ | ⟨hh_t, hz⟩
  · have hden := bridgeDen_pos hstate ht_s hh_t (o.adj_src_dst e)
    refine ⟨bridgeDen G w s t Ts Tt (o.src e) (o.dst e) /
      ((Ts.card : ℝ) * (Tt.card : ℝ) * edgeWeight o w e),
      div_pos hden (mul_pos (mul_pos hTs_pos hTt_pos) hw_pos), ?_⟩
    rw [twoTreesJoinVal_ts_tt o w hstate.hdisj (o.mk_eq e).symm ht_s hh_t]
    exact hbridge_diff hden (o.mk_eq e).symm _ _ (twoTreesRes_of_mem_left ht_s)
      (twoTreesRes_of_mem_right hstate.hdisj hh_t)
      (twoTreesRes_nonneg_of_mem_left hstate h0 hlam ht_s)
      (twoTreesRes_nonpos_of_mem_right hstate h0 hlam hh_t)
  · have hmk : e.1 = s(o.dst e, o.src e) := by rw [Sym2.eq_swap, o.mk_eq]
    have hden := bridgeDen_pos hstate hh_s ht_t (o.adj_src_dst e).symm
    refine ⟨bridgeDen G w s t Ts Tt (o.dst e) (o.src e) /
      ((Ts.card : ℝ) * (Tt.card : ℝ) * edgeWeight o w e),
      div_pos hden (mul_pos (mul_pos hTs_pos hTt_pos) hw_pos), ?_⟩
    rw [← abs_neg, neg_sub, twoTreesJoinVal_ts_tt o w hstate.hdisj hmk hh_s ht_t]
    exact hbridge_diff hden hmk _ _ (twoTreesRes_of_mem_left hh_s)
      (twoTreesRes_of_mem_right hstate.hdisj ht_t)
      (twoTreesRes_nonneg_of_mem_left hstate h0 hlam hh_s)
      (twoTreesRes_nonpos_of_mem_right hstate h0 hlam ht_t)
  · have hz' := not_or.mp (Finset.mem_union.not.mp hz)
    have hden := tsFrontDen_pos hstate ht_s hz (o.adj_src_dst e)
    refine ⟨tsFrontDen G w s Ts (o.src e) (o.dst e) / ((Ts.card : ℝ) * edgeWeight o w e),
      div_pos hden (mul_pos hTs_pos hw_pos), ?_⟩
    rw [twoTreesRes_of_not_mem hz'.1 hz'.2, sub_zero,
      twoTreesJoinVal_ts_omega o w (o.mk_eq e).symm ht_s hz'.1 hz'.2]
    exact hfront_diff hs hden (o.mk_eq e).symm _ (twoTreesRes_of_mem_left ht_s)
      (twoTreesRes_nonneg_of_mem_left hstate h0 hlam ht_s)
  · have hmk : e.1 = s(o.dst e, o.src e) := by rw [Sym2.eq_swap, o.mk_eq]
    have hz' := not_or.mp (Finset.mem_union.not.mp hz)
    have hden := tsFrontDen_pos hstate hh_s hz (o.adj_src_dst e).symm
    refine ⟨tsFrontDen G w s Ts (o.dst e) (o.src e) / ((Ts.card : ℝ) * edgeWeight o w e),
      div_pos hden (mul_pos hTs_pos hw_pos), ?_⟩
    rw [twoTreesRes_of_not_mem hz'.1 hz'.2, zero_sub, abs_neg,
      twoTreesJoinVal_ts_omega o w hmk hh_s hz'.1 hz'.2]
    exact hfront_diff hs hden hmk _ (twoTreesRes_of_mem_left hh_s)
      (twoTreesRes_nonneg_of_mem_left hstate h0 hlam hh_s)
  · have hz' := not_or.mp (Finset.mem_union.not.mp hz)
    have hden := ttFrontDen_pos hstate ht_t hz (o.adj_src_dst e)
    refine ⟨tsFrontDen G w t Tt (o.src e) (o.dst e) / ((Tt.card : ℝ) * edgeWeight o w e),
      div_pos hden (mul_pos hTt_pos hw_pos), ?_⟩
    rw [twoTreesRes_of_not_mem hz'.1 hz'.2, sub_zero, ← abs_neg,
      twoTreesJoinVal_tt_omega o w hstate.hdisj (o.mk_eq e).symm ht_t hz'.1 hz'.2]
    have hneg_r : -twoTreesRes G w s t Ts Tt lam (o.src e) =
        (Tt.card : ℝ)⁻¹ - lam * (G.weightedDist w t (o.src e) -
          (Tt.card : ℝ)⁻¹ * ∑ x ∈ Tt, G.weightedDist w t x) := by
      rw [twoTreesRes_of_mem_right hstate.hdisj ht_t]; ring
    exact hfront_diff ht hden (o.mk_eq e).symm _ hneg_r
      (neg_nonneg.mpr (twoTreesRes_nonpos_of_mem_right hstate h0 hlam ht_t))
  · have hmk : e.1 = s(o.dst e, o.src e) := by rw [Sym2.eq_swap, o.mk_eq]
    have hz' := not_or.mp (Finset.mem_union.not.mp hz)
    have hden := ttFrontDen_pos hstate hh_t hz (o.adj_src_dst e).symm
    refine ⟨tsFrontDen G w t Tt (o.dst e) (o.src e) / ((Tt.card : ℝ) * edgeWeight o w e),
      div_pos hden (mul_pos hTt_pos hw_pos), ?_⟩
    rw [twoTreesRes_of_not_mem hz'.1 hz'.2, zero_sub,
      twoTreesJoinVal_tt_omega o w hstate.hdisj hmk hh_t hz'.1 hz'.2]
    have hneg_r : -twoTreesRes G w s t Ts Tt lam (o.dst e) =
        (Tt.card : ℝ)⁻¹ - lam * (G.weightedDist w t (o.dst e) -
          (Tt.card : ℝ)⁻¹ * ∑ x ∈ Tt, G.weightedDist w t x) := by
      rw [twoTreesRes_of_mem_right hstate.hdisj hh_t]; ring
    exact hfront_diff ht hden hmk _ hneg_r
      (neg_nonneg.mpr (twoTreesRes_nonpos_of_mem_right hstate h0 hlam hh_t))

omit [Fintype V] in
private lemma twoTreesSign_eq_one_or_neg_one [Finite V] [Finite G.edgeSet]
    (o : EdgeOrientation G) {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) (e : (As ∪ At : Finset G.edgeSet)) :
    twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem e = 1 ∨
      twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem e = -1 := by
  rcases Finset.mem_union.mp e.2 with hes | het
  · rw [twoTreesSign_of_mem_left o Ts Tt As At (As ∪ At) _ _ s t _ _ e hes]
    exact treeAwaySign_eq_one_or_neg_one o Ts As (hstate.hsSPT.src_dst_mem o)
      hstate.hsSPT.isTree s hstate.hsSPT.root_mem _
  · rw [twoTreesSign_of_mem_right o Ts Tt As At (As ∪ At) _ _ s t _ _ hstate.hdisj
      (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o) e het]
    rcases treeAwaySign_eq_one_or_neg_one o Tt At (hstate.htSPT.src_dst_mem o)
        hstate.htSPT.isTree t hstate.htSPT.root_mem ⟨e.1, het⟩ with h | h <;> simp [h]

/-- Under `TwoTreeInv` and `HasUniqueShortestPaths`, `larsBeta` satisfies the Lasso KKT conditions
for every `λ ∈ [twoTreesNextJoin, lamMax]`. -/
theorem twoTrees_kkt_on_Icc [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {lam : ℝ}
    (hlo : twoTreesNextJoin o w s t Ts Tt (As ∪ At) ≤ lam) (hhi : lam ≤ lamMax) :
    IsLassoKKT (scaledIncidence o w) (demandVec s t) lam (larsBeta o w s t (As ∪ At)
      (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam) := by
  let sgn := twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
    hstate.hsSPT.root_mem hstate.htSPT.root_mem
  have hlam_pos : 0 < lam := lt_of_lt_of_le (twoTreesNextJoin_pos hG o hstate) hlo
  have hD := activeIncidence_mulVec_injective_of_twoTrees o Ts Tt hstate.hdisj As At (As ∪ At)
    rfl (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
    hstate.hsSPT.isTree hstate.htSPT.isTree
  rw [isLassoKKT_iff_pointwise hlam_pos.le]
  intro e
  by_cases he : e ∈ As ∪ At
  · have hakt := active_kkt_eq_of_injective o hw s t (As ∪ At) hD sgn lam ⟨e, he⟩
    have hsβ := twoTrees_signedBeta_nonneg o hw hstate hlam_pos.le hhi ⟨e, he⟩
    change 0 ≤ sgn ⟨e, he⟩ * larsBeta o w s t (As ∪ At) sgn lam e at hsβ
    have hs_pm : sgn ⟨e, he⟩ = 1 ∨ sgn ⟨e, he⟩ = -1 :=
      twoTreesSign_eq_one_or_neg_one o hstate ⟨e, he⟩
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun _ ↦ ?_⟩
    · rcases hs_pm with h1 | h1
      · rw [hakt, h1, mul_one]
      · rw [h1, neg_one_mul] at hsβ; linarith
    · rcases hs_pm with h1 | h1
      · rw [h1, one_mul] at hsβ; linarith
      · rw [hakt, h1, mul_neg_one]
    · rw [hakt, abs_mul, abs_of_pos hlam_pos]
      rcases hs_pm with h1 | h1 <;> simp [h1]
  · refine ⟨fun hpos ↦ by
        rw [larsBeta_apply_not_mem o w s t (As ∪ At) sgn lam he] at hpos; linarith,
      fun hneg ↦ by rw [larsBeta_apply_not_mem o w s t (As ∪ At) sgn lam he] at hneg; linarith,
      fun _ ↦ ?_⟩
    by_cases hsame : (o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
        (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)
    · exact (twoTrees_inactive_corr_same_lt hG o hw huniq hstate hlam_pos he hsame).le
    · obtain ⟨K, hK, hsub⟩ := twoTrees_inactive_corr_cross_sub o hw hstate hlam_pos.le hhi hsame
      have hle_j : twoTreesJoinVal o w s t Ts Tt e ≤ lam :=
        le_trans (le_twoTreesNextJoin o w s t Ts Tt he) hlo
      have hdiff : 0 ≤ K * (lam - twoTreesJoinVal o w s t Ts Tt e) :=
        mul_nonneg hK.le (sub_nonneg.mpr hle_j)
      linarith

/-- For every `λ ∈ (twoTreesNextJoin, lamMax]`, the equicorrelation set equals `As ∪ At`. -/
theorem twoTrees_equicorr_eq_on_Ioc [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {lam : ℝ}
    (hlo : twoTreesNextJoin o w s t Ts Tt (As ∪ At) < lam) (hhi : lam ≤ lamMax) :
    equicorrSet (scaledIncidence o w) (demandVec s t) lam (larsBeta o w s t (As ∪ At)
      (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam) = As ∪ At := by
  let sgn := twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
    hstate.hsSPT.root_mem hstate.htSPT.root_mem
  have hlam_pos : 0 < lam := lt_trans (twoTreesNextJoin_pos hG o hstate) hlo
  have hD := activeIncidence_mulVec_injective_of_twoTrees o Ts Tt hstate.hdisj As At (As ∪ At)
    rfl (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
    hstate.hsSPT.isTree hstate.htSPT.isTree
  ext e
  rw [mem_equicorrSet]
  constructor
  · intro heq
    by_contra he
    by_cases hsame : (o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
        (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)
    · linarith [twoTrees_inactive_corr_same_lt hG o hw huniq hstate hlam_pos he hsame]
    · obtain ⟨K, hK, hsub⟩ := twoTrees_inactive_corr_cross_sub o hw hstate hlam_pos.le hhi hsame
      have hlt_j : twoTreesJoinVal o w s t Ts Tt e < lam :=
        lt_of_le_of_lt (le_twoTreesNextJoin o w s t Ts Tt he) hlo
      have hdiff : 0 < K * (lam - twoTreesJoinVal o w s t Ts Tt e) :=
        mul_pos hK (sub_pos.mpr hlt_j)
      linarith
  · intro he
    rw [active_kkt_eq_of_injective o hw s t (As ∪ At) hD sgn lam ⟨e, he⟩, abs_mul,
      abs_of_pos hlam_pos]
    rcases twoTreesSign_eq_one_or_neg_one o hstate ⟨e, he⟩ with h | h
    · dsimp only [sgn]; rw [h]; norm_num
    · dsimp only [sgn]; rw [h]; norm_num

/-- At the lower breakpoint `lamNext = twoTreesNextJoin`, every equicorrelation edge belongs to
`A ∪ {e ∉ A | twoTreesJoinVal e = lamNext}`. -/
theorem twoTrees_equicorr_subset_at_break [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V}
    (huniq : HasUniqueShortestPaths G w s t) {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let J := Finset.univ.filter fun e : G.edgeSet ↦
      e ∉ As ∪ At ∧ twoTreesJoinVal o w s t Ts Tt e = lamNext
    equicorrSet (scaledIncidence o w) (demandVec s t) lamNext (larsBeta o w s t (As ∪ At)
      (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
        hstate.hsSPT.root_mem hstate.htSPT.root_mem) lamNext) ⊆ (As ∪ At) ∪ J := by
  classical
  intro lamNext J e he
  rw [mem_equicorrSet] at he
  by_cases heA : e ∈ As ∪ At
  · exact Finset.mem_union_left _ heA
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heA, ?_⟩)
    have hlam_pos : 0 < lamNext := twoTreesNextJoin_pos hG o hstate
    have hhi : lamNext ≤ lamMax := (twoTreesNextJoin_lt_lamMax o hstate).le
    by_cases hsame : (o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
        (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)
    · exfalso
      linarith [twoTrees_inactive_corr_same_lt hG o hw huniq hstate hlam_pos heA hsame]
    · obtain ⟨K, hK, hsub⟩ := twoTrees_inactive_corr_cross_sub o hw hstate hlam_pos.le hhi hsame
      have h0 : K * (lamNext - twoTreesJoinVal o w s t Ts Tt e) = 0 := by linarith
      have hdiff : lamNext - twoTreesJoinVal o w s t Ts Tt e = 0 :=
        (mul_eq_zero.mp h0).resolve_left hK.ne'
      linarith

/-- For every `λ ∈ (twoTreesNextJoin, lamMax]`, `larsBeta` is the unique global minimizer of the
shortest-path Lasso problem. -/
theorem twoTrees_unique_on_Ioc [Fintype G.edgeSet] (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (huniq : HasUniqueShortestPaths G w s t)
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {lam : ℝ}
    (hlo : twoTreesNextJoin o w s t Ts Tt (As ∪ At) < lam) (hhi : lam ≤ lamMax) :
    ∀ β' : G.edgeSet → ℝ, IsLassoMinimizer o w s t lam β' →
      β' = larsBeta o w s t (As ∪ At)
        (twoTreesSign o Ts Tt As At (As ∪ At) hstate.hsSPT.isTree hstate.htSPT.isTree s t
          hstate.hsSPT.root_mem hstate.htSPT.root_mem) lam := by
  classical
  set A := As ∪ At
  set sgn := twoTreesSign o Ts Tt As At A hstate.hsSPT.isTree hstate.htSPT.isTree s t
    hstate.hsSPT.root_mem hstate.htSPT.root_mem
  have hlam_pos : 0 < lam := lt_trans (twoTreesNextJoin_pos hG o hstate) hlo
  have hmin : IsLassoMinimizer o w s t lam (larsBeta o w s t A sgn lam) :=
    (isLassoMinimizer_iff_isLassoKKT hlam_pos.le).mpr
      (twoTrees_kkt_on_Icc hG o hw huniq hstate hlo.le hhi)
  have heqE := twoTrees_equicorr_eq_on_Ioc hG o hw huniq hstate hlo hhi
  have hD := activeIncidence_mulVec_injective_of_twoTrees o Ts Tt hstate.hdisj As At A
    rfl (hstate.hsSPT.src_dst_mem o) (hstate.htSPT.src_dst_mem o)
    hstate.hsSPT.isTree hstate.htSPT.isTree
  have hinjQ : Function.Injective (activeScaledIncidence o w A).mulVec := by
    intro x y hxy
    have hrewrite : ∀ z : A → ℝ,
        activeScaledIncidence o w A *ᵥ z =
          activeIncidence o A *ᵥ (fun e ↦ (edgeWeight o w e.1)⁻¹ * z e) := fun z ↦ by
      ext v
      simp only [Matrix.mulVec, dotProduct, activeScaledIncidence_apply, scaledIncidence_apply,
        activeIncidence_apply]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hrewrite x, hrewrite y] at hxy
    have hscaled := hD hxy
    ext e
    exact mul_left_cancel₀ (inv_ne_zero (edgeWeight_ne_zero o hw e.1)) (congrFun hscaled e)
  have hinjE : Function.Injective
      ((scaledIncidence o w).submatrix id (Subtype.val :
        equicorrSet (scaledIncidence o w) (demandVec s t) lam (larsBeta o w s t A sgn lam) →
          G.edgeSet)).mulVec := by
    rw [heqE, ← activeScaledIncidence_def]
    exact hinjQ
  intro β' hβ'
  exact lasso_unique_of_equicorr_injective hlam_pos
    (Eq.mp (isLassoMinimizer_def o w s t lam (larsBeta o w s t A sgn lam)) hmin) hinjE β'
    (Eq.mp (isLassoMinimizer_def o w s t lam β') hβ')

end TwoTreeIntervalBounds

end Papers.arxiv_2005_09152
