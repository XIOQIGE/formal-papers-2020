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

public import Papers.arxiv_2005_09152.LarsFormulas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Tree LARS Joining and Crossing Time Formulas (Section 5, Appendices A–B)

This module formalizes the closed-form LARS intercept, slope, residual, joining time (Eq. (15)),
and crossing ratio (Eq. (16)) formulas when the active set `A = As ∪ At` partitions into two
vertex-disjoint trees `Ts` (rooted at `s`) and `Tt` (rooted at `t`), following Dong, Taghvaei, and
Georgiou (*Lasso formulation of the shortest path problem*, `arXiv:2005.09152v1`, Section 5 and
Appendices A–B) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.twoTreesSign`: away-from-`s` / toward-`t` active edge sign vector.
* `Papers.arxiv_2005_09152.twoTrees_Qa_sub_y`, `twoTrees_Qb`: residual `Q_A a - y` and slope fit
  `Q_A b` (Appendix B).
* `Papers.arxiv_2005_09152.twoTrees_larsA_s`, `twoTrees_larsA_t`, `twoTrees_larsB_s`,
  `twoTrees_larsB_t`: signed intercept and slope components (Appendix A).
* `Papers.arxiv_2005_09152.twoTrees_larsA_div_larsB_s`, `twoTrees_larsA_div_larsB_t`: exact
  two-tree crossing ratio (Eq. (16)).
* `Papers.arxiv_2005_09152.twoTrees_larsJoinCandidate_omega_omega`,
  `twoTrees_larsJoinCandidate_same_tree_s`, `twoTrees_larsJoinCandidate_same_tree_t`,
  `twoTrees_larsJoinCandidate_ts_omega`, `twoTrees_larsJoinCandidate_tt_omega`,
  `twoTrees_larsJoinCandidate_ts_tt`: exact two-tree joining candidates for all five edge classes
  (Eq. (15), addressing the bridge/index discrepancies in `main-ArXiv.tex:978-983`).
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

/-! ### Exact LARS joining and crossing time formulas for two disjoint trees (Appendices A–B) -/

section TwoTreesSignDef

variable {V : Type*} {G : SimpleGraph V}
variable (o : EdgeOrientation G) (Ts Tt : Finset V) (As At A : Finset G.edgeSet)
  (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
  (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
  (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt)

/-- Active-set sign vector `s_k` on two disjoint active trees `As` (away from `s`) and `At`
(toward `t`). -/
noncomputable def twoTreesSign (e : A) : ℝ := by
  classical exact if hes : e.1 ∈ As then treeAwaySign o Ts As hTs s hs ⟨e.1, hes⟩
    else if het : e.1 ∈ At then -treeAwaySign o Tt At hTt t ht ⟨e.1, het⟩ else 0

/-- Definitional formula for `twoTreesSign`. -/
lemma twoTreesSign_def [DecidableEq G.edgeSet] (e : A) :
    twoTreesSign o Ts Tt As At A hTs hTt s t hs ht e =
      if hes : e.1 ∈ As then treeAwaySign o Ts As hTs s hs ⟨e.1, hes⟩
      else if het : e.1 ∈ At then -treeAwaySign o Tt At hTt t ht ⟨e.1, het⟩ else 0 := by
  unfold twoTreesSign; split_ifs <;> rfl

/-- Evaluation of `twoTreesSign` on an edge in the `s`-tree `As`. -/
lemma twoTreesSign_of_mem_left (e : A) (hes : e.1 ∈ As) :
    twoTreesSign o Ts Tt As At A hTs hTt s t hs ht e =
      treeAwaySign o Ts As hTs s hs ⟨e.1, hes⟩ := by
  classical rw [twoTreesSign_def]; simp only [hes, ↓reduceDIte]

/-- Evaluation of `twoTreesSign` on an edge in the `t`-tree `At`. -/
lemma twoTreesSign_of_mem_right (hdisjV : Disjoint Ts Tt)
    (hAs : ∀ e ∈ As, o.src e ∈ Ts ∧ o.dst e ∈ Ts)
    (hAt : ∀ e ∈ At, o.src e ∈ Tt ∧ o.dst e ∈ Tt) (e : A) (het : e.1 ∈ At) :
    twoTreesSign o Ts Tt As At A hTs hTt s t hs ht e =
      -treeAwaySign o Tt At hTt t ht ⟨e.1, het⟩ := by
  classical
  have hnot : e.1 ∉ As := fun hes ↦ Finset.disjoint_left.mp hdisjV (hAs e.1 hes).1 (hAt e.1 het).1
  rw [twoTreesSign_def]; simp only [hnot, ↓reduceDIte, het]

end TwoTreesSignDef

section TwoTreesHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma sum_union_sub_eq [DecidableEq G.edgeSet] {A B C : Finset G.edgeSet}
    (hA : A = B ∪ C) (hdisj : Disjoint B C) {g : A → ℝ} {h : B → ℝ}
    (hB : ∀ (e : A) (he : e.1 ∈ B), g e = h ⟨e.1, he⟩)
    (hC : ∀ e : A, e.1 ∉ B → g e = 0) : ∑ e : A, g e = ∑ e : B, h e := by
  let f : G.edgeSet → ℝ := fun e ↦ if he : e ∈ B then h ⟨e, he⟩ else 0
  have h1 : ∑ e : A, g e = ∑ e ∈ A, f e := by
    rw [← Finset.sum_coe_sort A f]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e.1 ∈ B <;> simp [f, he, hB, hC]
  have h2 : ∑ e ∈ C, f e = 0 := Finset.sum_eq_zero fun e heC ↦ by
    simp [f, Finset.disjoint_right.mp hdisj heC]
  rw [h1, hA, Finset.sum_union hdisj, h2, add_zero, ← Finset.sum_coe_sort B f]
  exact Finset.sum_congr rfl fun e _ ↦ by simp only [f, e.2, ↓reduceDIte]

private lemma join_single_neg_aux {n d s w : ℝ} (hn : n ≠ 0) :
    (-n⁻¹) / (-d + n⁻¹ * s - w) = 1 / (n * (d + w) - s) := by
  have h : -d + n⁻¹ * s - w = (-n⁻¹) * (n * (d + w) - s) := by field_simp [hn]; ring
  rw [h, ← div_div, div_self (neg_ne_zero.mpr (inv_ne_zero hn))]

private lemma join_single_pos_aux {n d s w : ℝ} (hn : n ≠ 0) :
    n⁻¹ / (d - n⁻¹ * s + w) = 1 / (n * (d + w) - s) := by
  have h : d - n⁻¹ * s + w = n⁻¹ * (n * (d + w) - s) := by field_simp [hn]; ring
  rw [h, ← div_div, div_self (inv_ne_zero hn)]

private lemma join_bridge_neg_aux {ns nt ds dt ss st w : ℝ} (hns : ns ≠ 0) (hnt : nt ≠ 0) :
    (-ns⁻¹ - nt⁻¹) / (-ds + ns⁻¹ * ss - (dt - nt⁻¹ * st) - w) =
      (ns + nt) / (ns * nt * (ds + w + dt) - nt * ss - ns * st) := by
  have h1 : -ns⁻¹ - nt⁻¹ = (-(ns * nt)⁻¹) * (ns + nt) := by field_simp [hns, hnt]; ring
  have h2 : -ds + ns⁻¹ * ss - (dt - nt⁻¹ * st) - w =
      (-(ns * nt)⁻¹) * (ns * nt * (ds + w + dt) - nt * ss - ns * st) := by
    field_simp [hns, hnt]; ring
  rw [h1, h2, mul_div_mul_left _ _ (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hns hnt)))]

private lemma join_bridge_pos_aux {ns nt ds dt ss st w : ℝ} (hns : ns ≠ 0) (hnt : nt ≠ 0) :
    (nt⁻¹ + ns⁻¹) / (dt - nt⁻¹ * st - (-ds + ns⁻¹ * ss) + w) =
      (ns + nt) / (ns * nt * (ds + w + dt) - nt * ss - ns * st) := by
  have h1 : nt⁻¹ + ns⁻¹ = (ns * nt)⁻¹ * (ns + nt) := by field_simp [hns, hnt]
  have h2 : dt - nt⁻¹ * st - (-ds + ns⁻¹ * ss) + w =
      (ns * nt)⁻¹ * (ns * nt * (ds + w + dt) - nt * ss - ns * st) := by
    field_simp [hns, hnt]; ring
  rw [h1, h2, mul_div_mul_left _ _ (inv_ne_zero (mul_ne_zero hns hnt))]

end TwoTreesHelpers

section TwoTreesFormulas

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
variable (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
variable (Ts Tt : Finset V) (hdisjV : Disjoint Ts Tt) (As At A : Finset G.edgeSet)
  (hA : A = As ∪ At) (hAs : ∀ e ∈ As, o.src e ∈ Ts ∧ o.dst e ∈ Ts)
  (hAt : ∀ e ∈ At, o.src e ∈ Tt ∧ o.dst e ∈ Tt)
  (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
  (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
  (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt)

include hw hdisjV hA hAs hAt hTs hTt hs ht

/-- Appendix B (`main-ArXiv.tex:2281-2285`): `Q_A a - y^{(s,t)}` on two disjoint trees equals
`-|T^{(s)}|⁻¹` on `Ts`, `+|T^{(t)}|⁻¹` on `Tt`, and `0` outside `Ts ∪ Tt`. -/
theorem twoTrees_Qa_sub_y (v : V) :
    (activeScaledIncidence o w A *ᵥ larsA o w s t A - demandVec s t) v =
      if v ∈ Ts then -(Ts.card : ℝ)⁻¹ else if v ∈ Tt then (Tt.card : ℝ)⁻¹ else 0 := by
  classical
  have hst : s ≠ t := fun h ↦ Finset.disjoint_left.mp hdisjV hs (h ▸ ht)
  rw [Pi.sub_apply, activeScaledIncidence_mulVec_larsA o hw s t A]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ ({s, t} : Finset V)) (fun u _ hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      rw [demandVec_apply_of_ne hu.1 hu.2, mul_zero]),
    Finset.sum_pair hst, demandVec_apply_left hst, demandVec_apply_right hst,
    activeIncidence_mul_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt v s,
    activeIncidence_mul_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt v t,
    demandVec_apply]
  by_cases hvTs : v ∈ Ts
  · have hvTt : v ∉ Tt := Finset.disjoint_left.mp hdisjV hvTs
    simp only [hvTs, hs, ht, hvTt, Finset.disjoint_right.mp hdisjV ht,
      show v ≠ t from fun h ↦ hvTt (h ▸ ht), and_self, false_and, ↓reduceIte,
      mul_one, mul_neg, sub_zero]
    by_cases hvs : v = s <;> simp [hvs]
  · by_cases hvTt : v ∈ Tt
    · simp only [hvTs, hvTt, hs, ht, show v ≠ s from fun h ↦ hvTs (h ▸ hs),
        Finset.disjoint_left.mp hdisjV hs, and_self, false_and, ↓reduceIte,
        mul_one, mul_neg, zero_sub]
      by_cases hvt : v = t <;> simp [hvt]
    · simp [hvTs, hvTt, show v ≠ s from fun h ↦ hvTs (h ▸ hs),
        show v ≠ t from fun h ↦ hvTt (h ▸ ht)]

variable [Finite G.edgeSet]

/-- Appendix A (`main-ArXiv.tex:2140`): `s_e a_e = w_e |R_e^{(s)}| / |T^{(s)}|` for `e ∈ As`. -/
theorem twoTrees_larsA_s (e : A) (hes : e.1 ∈ As) :
    twoTreesSign o Ts Tt As At A hTs hTt s t hs ht e * larsA o w s t A e =
      edgeWeight o w e.1 *
        ((treeSubtree o Ts As hTs s hs ⟨e.1, hes⟩).card : ℝ) / (Ts.card : ℝ) := by
  classical
  have hD := activeIncidence_mulVec_injective_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt
  have hst : s ≠ t := fun h ↦ Finset.disjoint_left.mp hdisjV hs (h ▸ ht)
  rw [twoTreesSign_of_mem_left o Ts Tt As At A hTs hTt s t hs ht e hes,
    larsA_apply_eq o hw s t A hD e]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ ({s, t} : Finset V)) (fun v _ hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [demandVec_apply_of_ne hv.1 hv.2, mul_zero]),
    Finset.sum_pair hst, demandVec_apply_left hst, demandVec_apply_right hst,
    activeIncidence_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e s,
    activeIncidence_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e t]
  simp only [hes, ↓reduceDIte, hs, Finset.disjoint_right.mp hdisjV ht, ↓reduceIte,
    subsetPathMatrix_apply_root]
  rw [sum_subsetPathMatrix_eq o Ts As hAs hTs s hs ⟨e.1, hes⟩]
  have hsq := treeAwaySign_mul_self o Ts As hAs hTs s hs ⟨e.1, hes⟩
  set sgnE := treeAwaySign o Ts As hTs s hs ⟨e.1, hes⟩
  calc sgnE * (edgeWeight o w e.1 *
        ((0 - (Ts.card : ℝ)⁻¹ * (-sgnE * ((treeSubtree o Ts As hTs s hs ⟨e.1, hes⟩).card : ℝ))) *
          1 + 0 * -1))
      = edgeWeight o w e.1 * (sgnE * sgnE) *
          ((treeSubtree o Ts As hTs s hs ⟨e.1, hes⟩).card : ℝ) / (Ts.card : ℝ) := by ring
    _ = _ := by rw [hsq, mul_one]

/-- Appendix A (`main-ArXiv.tex:2141`): `s_e a_e = w_e |R_e^{(t)}| / |T^{(t)}|` for `e ∈ At`. -/
theorem twoTrees_larsA_t (e : A) (het : e.1 ∈ At) :
    twoTreesSign o Ts Tt As At A hTs hTt s t hs ht e * larsA o w s t A e =
      edgeWeight o w e.1 *
        ((treeSubtree o Tt At hTt t ht ⟨e.1, het⟩).card : ℝ) / (Tt.card : ℝ) := by
  classical
  have hD := activeIncidence_mulVec_injective_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt
  have hnot_As : e.1 ∉ As := fun hes ↦
    Finset.disjoint_left.mp hdisjV (hAs e.1 hes).1 (hAt e.1 het).1
  have hst : s ≠ t := fun h ↦ Finset.disjoint_left.mp hdisjV hs (h ▸ ht)
  rw [twoTreesSign_of_mem_right o Ts Tt As At A hTs hTt s t hs ht hdisjV hAs hAt e het,
    larsA_apply_eq o hw s t A hD e]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ ({s, t} : Finset V)) (fun v _ hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [demandVec_apply_of_ne hv.1 hv.2, mul_zero]),
    Finset.sum_pair hst, demandVec_apply_left hst, demandVec_apply_right hst,
    activeIncidence_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e s,
    activeIncidence_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e t]
  simp only [hnot_As, ↓reduceDIte, het, Finset.disjoint_left.mp hdisjV hs, ht, ↓reduceIte,
    subsetPathMatrix_apply_root]
  rw [sum_subsetPathMatrix_eq o Tt At hAt hTt t ht ⟨e.1, het⟩]
  have hsq := treeAwaySign_mul_self o Tt At hAt hTt t ht ⟨e.1, het⟩
  set sgnE := treeAwaySign o Tt At hTt t ht ⟨e.1, het⟩
  calc -sgnE * (edgeWeight o w e.1 *
        (0 * 1 + (0 - (Tt.card : ℝ)⁻¹ *
          (-sgnE * ((treeSubtree o Tt At hTt t ht ⟨e.1, het⟩).card : ℝ))) * -1))
      = edgeWeight o w e.1 * (sgnE * sgnE) *
          ((treeSubtree o Tt At hTt t ht ⟨e.1, het⟩).card : ℝ) / (Tt.card : ℝ) := by ring
    _ = _ := by rw [hsq, mul_one]

/-- Appendix B (`main-ArXiv.tex:2291-2293`): fitted slope vector `Q_A b` on two disjoint trees. -/
theorem twoTrees_Qb (v : V) :
    (activeScaledIncidence o w A *ᵥ
        larsB o w A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht)) v =
      if v ∈ Ts then
        -treeDist Ts As hTs s hs w v +
          (Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, treeDist Ts As hTs s hs w u
      else if v ∈ Tt then
        treeDist Tt At hTt t ht w v -
          (Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, treeDist Tt At hTt t ht w u
      else 0 := by
  classical
  have hD := activeIncidence_mulVec_injective_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt
  have hdisjE : Disjoint As At := Finset.disjoint_left.mpr fun e hes het ↦
    Finset.disjoint_left.mp hdisjV (hAs e hes).1 (hAt e het).1
  rw [activeScaledIncidence_mulVec_larsB o hw A hD]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hpinv := fun e : A ↦
    activeIncidence_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e v
  by_cases hvTs : v ∈ Ts
  · have hvTt : v ∉ Tt := Finset.disjoint_left.mp hdisjV hvTs
    simp only [hvTs, ↓reduceIte]
    rw [sum_union_sub_eq hA hdisjE
      (h := fun e : As ↦ (subsetPathMatrix o Ts As hTs s hs e v -
        (Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, subsetPathMatrix o Ts As hTs s hs e u) *
        (edgeWeight o w e.1 * treeAwaySign o Ts As hTs s hs e))
      (fun e hes ↦ by
        rw [hpinv e, twoTreesSign_of_mem_left o Ts Tt As At A hTs hTt s t hs ht e hes]
        simp only [hes, ↓reduceDIte, hvTs, ↓reduceIte])
      (fun e hnot ↦ by rw [hpinv e]; simp only [hnot, ↓reduceDIte, hvTt, ↓reduceIte]
                       split_ifs <;> simp)]
    exact sum_singleTreePinvRow_mul_weight_awaySign o Ts As hAs hTs s hs hw.symm hvTs
  · by_cases hvTt : v ∈ Tt
    · simp only [hvTs, hvTt, ↓reduceIte]
      rw [sum_union_sub_eq (hA.trans (Finset.union_comm As At)) hdisjE.symm
        (h := fun e : At ↦ -((subsetPathMatrix o Tt At hTt t ht e v -
          (Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, subsetPathMatrix o Tt At hTt t ht e u) *
          (edgeWeight o w e.1 * treeAwaySign o Tt At hTt t ht e)))
        (fun e het ↦ by
          have hnot : e.1 ∉ As := Finset.disjoint_right.mp hdisjE het
          rw [hpinv e,
            twoTreesSign_of_mem_right o Ts Tt As At A hTs hTt s t hs ht hdisjV hAs hAt e het]
          simp only [hnot, ↓reduceDIte, het, hvTt, ↓reduceIte]; ring)
        (fun e hnot ↦ by rw [hpinv e]; simp only [hnot, ↓reduceDIte, hvTs, ↓reduceIte]
                         split_ifs <;> simp),
        Finset.sum_neg_distrib,
        sum_singleTreePinvRow_mul_weight_awaySign o Tt At hAt hTt t ht hw.symm hvTt]; ring
    · simp only [hvTs, hvTt, ↓reduceIte]
      exact Finset.sum_eq_zero fun e _ ↦ by rw [hpinv e]; split_ifs <;> simp

/-- Appendix A (`main-ArXiv.tex:2181`): signed LARS slope `s_e b_e` for an edge `e ∈ As`. -/
theorem twoTrees_larsB_s (e : A) (hes : e.1 ∈ As) :
    twoTreesSign o Ts Tt As At A hTs hTt s t hs ht e *
        larsB o w A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e =
      edgeWeight o w e.1 *
        (∑ v ∈ treeSubtree o Ts As hTs s hs ⟨e.1, hes⟩, treeDist Ts As hTs s hs w v -
          ((treeSubtree o Ts As hTs s hs ⟨e.1, hes⟩).card : ℝ) / (Ts.card : ℝ) *
            ∑ v ∈ Ts, treeDist Ts As hTs s hs w v) := by
  classical
  have hD := activeIncidence_mulVec_injective_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt
  rw [twoTreesSign_of_mem_left o Ts Tt As At A hTs hTt s t hs ht e hes,
    larsB_apply_eq_pinv_mulVec_Qb o hw A hD _ e]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ Ts) (fun v _ hv ↦ by
    rw [activeIncidence_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e v]
    simp only [hes, ↓reduceDIte, hv, ↓reduceIte, zero_mul])]
  have hterm : ∀ v ∈ Ts,
      (activeIncidence o A).pinv e v *
          (∑ u, activeScaledIncidence o w A v u *
            larsB o w A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) u) =
        (subsetPathMatrix o Ts As hTs s hs ⟨e.1, hes⟩ v -
          (Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, subsetPathMatrix o Ts As hTs s hs ⟨e.1, hes⟩ u) *
        ((Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, treeDist Ts As hTs s hs w u -
          treeDist Ts As hTs s hs w v) := fun v hv ↦ by
    change (activeIncidence o A).pinv e v *
      (activeScaledIncidence o w A *ᵥ larsB o w A _) v = _
    rw [activeIncidence_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt
      s t hs ht e v, twoTrees_Qb o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht v]
    simp only [hes, ↓reduceDIte, hv, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl hterm,
    sum_centered_mul_treePot o Ts As hAs hTs s hs ⟨e.1, hes⟩ _ (treeDist Ts As hTs s hs w)]
  have hsq := treeAwaySign_mul_self o Ts As hAs hTs s hs ⟨e.1, hes⟩
  set sgnE := treeAwaySign o Ts As hTs s hs ⟨e.1, hes⟩
  set diff := ∑ v ∈ treeSubtree o Ts As hTs s hs ⟨e.1, hes⟩, treeDist Ts As hTs s hs w v -
    ((treeSubtree o Ts As hTs s hs ⟨e.1, hes⟩).card : ℝ) / (Ts.card : ℝ) *
      ∑ v ∈ Ts, treeDist Ts As hTs s hs w v
  calc sgnE * (edgeWeight o w e.1 * (sgnE * diff))
      = (sgnE * sgnE) * (edgeWeight o w e.1 * diff) := by ring
    _ = edgeWeight o w e.1 * diff := by rw [hsq, one_mul]

/-- Appendix A (`main-ArXiv.tex:2182`): signed LARS slope `s_e b_e` for an edge `e ∈ At`. -/
theorem twoTrees_larsB_t (e : A) (het : e.1 ∈ At) :
    twoTreesSign o Ts Tt As At A hTs hTt s t hs ht e *
        larsB o w A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e =
      edgeWeight o w e.1 *
        (∑ v ∈ treeSubtree o Tt At hTt t ht ⟨e.1, het⟩, treeDist Tt At hTt t ht w v -
          ((treeSubtree o Tt At hTt t ht ⟨e.1, het⟩).card : ℝ) / (Tt.card : ℝ) *
            ∑ v ∈ Tt, treeDist Tt At hTt t ht w v) := by
  classical
  have hD := activeIncidence_mulVec_injective_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt
  have hnot_As : e.1 ∉ As := fun hes ↦
    Finset.disjoint_left.mp hdisjV (hAs e.1 hes).1 (hAt e.1 het).1
  rw [twoTreesSign_of_mem_right o Ts Tt As At A hTs hTt s t hs ht hdisjV hAs hAt e het,
    larsB_apply_eq_pinv_mulVec_Qb o hw A hD _ e]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ Tt) (fun v _ hv ↦ by
    rw [activeIncidence_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e v]
    simp only [hnot_As, ↓reduceDIte, het, hv, ↓reduceIte, zero_mul])]
  have hterm : ∀ v ∈ Tt,
      (activeIncidence o A).pinv e v *
          (∑ u, activeScaledIncidence o w A v u *
            larsB o w A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) u) =
        -((subsetPathMatrix o Tt At hTt t ht ⟨e.1, het⟩ v -
            (Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, subsetPathMatrix o Tt At hTt t ht ⟨e.1, het⟩ u) *
          ((Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, treeDist Tt At hTt t ht w u -
            treeDist Tt At hTt t ht w v)) := fun v hv ↦ by
    change (activeIncidence o A).pinv e v *
      (activeScaledIncidence o w A *ᵥ larsB o w A _) v = _
    rw [activeIncidence_pinv_of_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt
      s t hs ht e v, twoTrees_Qb o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht v]
    simp only [hnot_As, ↓reduceDIte, het, hv, Finset.disjoint_right.mp hdisjV hv, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
    sum_centered_mul_treePot o Tt At hAt hTt t ht ⟨e.1, het⟩ _ (treeDist Tt At hTt t ht w)]
  have hsq := treeAwaySign_mul_self o Tt At hAt hTt t ht ⟨e.1, het⟩
  set sgnE := treeAwaySign o Tt At hTt t ht ⟨e.1, het⟩
  set diff := ∑ v ∈ treeSubtree o Tt At hTt t ht ⟨e.1, het⟩, treeDist Tt At hTt t ht w v -
    ((treeSubtree o Tt At hTt t ht ⟨e.1, het⟩).card : ℝ) / (Tt.card : ℝ) *
      ∑ v ∈ Tt, treeDist Tt At hTt t ht w v
  calc -sgnE * (edgeWeight o w e.1 * -(sgnE * diff))
      = (sgnE * sgnE) * (edgeWeight o w e.1 * diff) := by ring
    _ = edgeWeight o w e.1 * diff := by rw [hsq, one_mul]

/-- Equation (16) (`main-ArXiv.tex:997`): crossing ratio `a_e / b_e` for `e ∈ As`. -/
theorem twoTrees_larsA_div_larsB_s (e : A) (hes : e.1 ∈ As) :
    larsA o w s t A e /
        larsB o w A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e =
      1 / ((Ts.card : ℝ) / ((treeSubtree o Ts As hTs s hs ⟨e.1, hes⟩).card : ℝ) *
          (∑ v ∈ treeSubtree o Ts As hTs s hs ⟨e.1, hes⟩, treeDist Ts As hTs s hs w v) -
        ∑ v ∈ Ts, treeDist Ts As hTs s hs w v) := by
  have hsgn_ne : twoTreesSign o Ts Tt As At A hTs hTt s t hs ht e ≠ 0 := by
    rw [twoTreesSign_of_mem_left o Ts Tt As At A hTs hTt s t hs ht e hes]
    exact treeAwaySign_ne_zero o Ts As hAs hTs s hs ⟨e.1, hes⟩
  rw [← mul_div_mul_left _ _ hsgn_ne,
    twoTrees_larsA_s o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e hes,
    twoTrees_larsB_s o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e hes]
  exact larsA_div_larsB_tree_aux (edgeWeight_ne_zero o hw e.1)
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      (treeSubtree_nonempty o Ts As hAs hTs s hs ⟨e.1, hes⟩)).ne')
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s, hs⟩).ne')

/-- Equation (16) (`main-ArXiv.tex:998`): crossing ratio `a_e / b_e` for `e ∈ At`. -/
theorem twoTrees_larsA_div_larsB_t (e : A) (het : e.1 ∈ At) :
    larsA o w s t A e /
        larsB o w A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e =
      1 / ((Tt.card : ℝ) / ((treeSubtree o Tt At hTt t ht ⟨e.1, het⟩).card : ℝ) *
          (∑ v ∈ treeSubtree o Tt At hTt t ht ⟨e.1, het⟩, treeDist Tt At hTt t ht w v) -
        ∑ v ∈ Tt, treeDist Tt At hTt t ht w v) := by
  have hsgn_ne : twoTreesSign o Ts Tt As At A hTs hTt s t hs ht e ≠ 0 := by
    rw [twoTreesSign_of_mem_right o Ts Tt As At A hTs hTt s t hs ht hdisjV hAs hAt e het]
    exact neg_ne_zero.mpr (treeAwaySign_ne_zero o Tt At hAt hTt t ht ⟨e.1, het⟩)
  rw [← mul_div_mul_left _ _ hsgn_ne,
    twoTrees_larsA_t o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e het,
    twoTrees_larsB_t o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e het]
  exact larsA_div_larsB_tree_aux (edgeWeight_ne_zero o hw e.1)
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      (treeSubtree_nonempty o Tt At hAt hTt t ht ⟨e.1, het⟩)).ne')
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨t, ht⟩).ne')

private lemma twoTrees_larsJoinCandidate_eq (e : G.edgeSet) (σ : ℝ) :
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      ((if o.src e ∈ Ts then -(Ts.card : ℝ)⁻¹ else if o.src e ∈ Tt then (Tt.card : ℝ)⁻¹ else 0) -
       (if o.dst e ∈ Ts then -(Ts.card : ℝ)⁻¹ else if o.dst e ∈ Tt then (Tt.card : ℝ)⁻¹ else 0)) /
      ((if o.src e ∈ Ts then -treeDist Ts As hTs s hs w (o.src e) +
          (Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, treeDist Ts As hTs s hs w u
        else if o.src e ∈ Tt then treeDist Tt At hTt t ht w (o.src e) -
          (Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, treeDist Tt At hTt t ht w u
        else 0) -
       (if o.dst e ∈ Ts then -treeDist Ts As hTs s hs w (o.dst e) +
          (Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, treeDist Ts As hTs s hs w u
        else if o.dst e ∈ Tt then treeDist Tt At hTt t ht w (o.dst e) -
          (Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, treeDist Tt At hTt t ht w u
        else 0) - σ * edgeWeight o w e) := by
  classical
  have hw_ne := edgeWeight_ne_zero o hw e
  rw [larsJoinCandidate_def]; dsimp only
  rw [transpose_scaledIncidence_mulVec o, transpose_scaledIncidence_mulVec o,
    twoTrees_Qa_sub_y o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht (o.src e),
    twoTrees_Qa_sub_y o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht (o.dst e),
    twoTrees_Qb o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht (o.src e),
    twoTrees_Qb o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht (o.dst e)]
  have hden : ∀ x : ℝ, x * (edgeWeight o w e)⁻¹ - σ =
      (x - σ * edgeWeight o w e) * (edgeWeight o w e)⁻¹ := fun x ↦ by field_simp [hw_ne]
  rw [hden, mul_div_mul_right _ _ (inv_ne_zero hw_ne)]

private lemma twoTrees_larsJoinCandidate_ts_omega_sign (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Ts) (hv_s : v ∉ Ts) (hv_t : v ∉ Tt) (c : ℝ) :
    let σ : ℝ := by classical exact c * (if o.src e = u then 1 else -1)
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      1 / ((Ts.card : ℝ) * (treeDist Ts As hTs s hs w u + c * edgeWeight o w e) -
        ∑ x ∈ Ts, treeDist Ts As hTs s hs w x) := by
  classical dsimp only
  have hT_ne : (Ts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s, hs⟩).ne'
  rw [twoTrees_larsJoinCandidate_eq o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht]
  rcases (eq_endpoints_iff o e).mp he with ⟨ht_eq, hh_eq⟩ | ⟨ht_eq, hh_eq⟩
  · simp only [ht_eq, hh_eq, ↓reduceIte, hu, hv_s, hv_t, sub_zero, mul_one]
    exact join_single_neg_aux hT_ne
  · simp only [ht_eq, hh_eq, show v ≠ u from fun h ↦ hv_s (h ▸ hu), ↓reduceIte, hu, hv_s, hv_t,
      zero_sub, mul_neg, mul_one, neg_mul, sub_neg_eq_add, zero_add]
    rw [show -(-treeDist Ts As hTs s hs w u +
        (Ts.card : ℝ)⁻¹ * ∑ x ∈ Ts, treeDist Ts As hTs s hs w x) + c * edgeWeight o w e =
      treeDist Ts As hTs s hs w u - (Ts.card : ℝ)⁻¹ * ∑ x ∈ Ts, treeDist Ts As hTs s hs w x +
        c * edgeWeight o w e by ring]
    exact join_single_pos_aux hT_ne

private lemma twoTrees_larsJoinCandidate_tt_omega_sign (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Tt) (hv_s : v ∉ Ts) (hv_t : v ∉ Tt) (c : ℝ) :
    let σ : ℝ := by classical exact c * (if o.dst e = u then 1 else -1)
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      1 / ((Tt.card : ℝ) * (treeDist Tt At hTt t ht w u + c * edgeWeight o w e) -
        ∑ x ∈ Tt, treeDist Tt At hTt t ht w x) := by
  classical dsimp only
  have hu_s : u ∉ Ts := Finset.disjoint_right.mp hdisjV hu
  have hT_ne : (Tt.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨t, ht⟩).ne'
  rw [twoTrees_larsJoinCandidate_eq o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht]
  rcases (eq_endpoints_iff o e).mp he with ⟨ht_eq, hh_eq⟩ | ⟨ht_eq, hh_eq⟩
  · simp only [ht_eq, hh_eq, show v ≠ u from fun h ↦ hv_t (h ▸ hu), ↓reduceIte, hu, hu_s, hv_s,
      hv_t, sub_zero, mul_neg, mul_one, neg_mul, sub_neg_eq_add]
    exact join_single_pos_aux hT_ne
  · simp only [ht_eq, hh_eq, ↓reduceIte, hu, hu_s, hv_s, hv_t, zero_sub, mul_one]
    rw [show -(treeDist Tt At hTt t ht w u -
        (Tt.card : ℝ)⁻¹ * ∑ x ∈ Tt, treeDist Tt At hTt t ht w x) - c * edgeWeight o w e =
      -treeDist Tt At hTt t ht w u + (Tt.card : ℝ)⁻¹ * ∑ x ∈ Tt, treeDist Tt At hTt t ht w x -
        c * edgeWeight o w e by ring]
    exact join_single_neg_aux hT_ne

private lemma twoTrees_larsJoinCandidate_ts_tt_sign (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Ts) (hv : v ∈ Tt) (c : ℝ) :
    let σ : ℝ := by classical exact c * (if o.src e = u then 1 else -1)
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      ((Ts.card : ℝ) + (Tt.card : ℝ)) /
        ((Ts.card : ℝ) * (Tt.card : ℝ) *
            (treeDist Ts As hTs s hs w u + c * edgeWeight o w e + treeDist Tt At hTt t ht w v) -
          (Tt.card : ℝ) * ∑ x ∈ Ts, treeDist Ts As hTs s hs w x -
          (Ts.card : ℝ) * ∑ x ∈ Tt, treeDist Tt At hTt t ht w x) := by
  classical dsimp only
  have hv_s : v ∉ Ts := Finset.disjoint_right.mp hdisjV hv
  have hTs_ne : (Ts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s, hs⟩).ne'
  have hTt_ne : (Tt.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨t, ht⟩).ne'
  rw [twoTrees_larsJoinCandidate_eq o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht]
  rcases (eq_endpoints_iff o e).mp he with ⟨ht_eq, hh_eq⟩ | ⟨ht_eq, hh_eq⟩
  · simp only [ht_eq, hh_eq, ↓reduceIte, hu, hv, hv_s, mul_one]
    exact join_bridge_neg_aux hTs_ne hTt_ne
  · simp only [ht_eq, hh_eq, show v ≠ u from fun h ↦ hv_s (h ▸ hu), ↓reduceIte, hu, hv, hv_s,
      mul_neg, mul_one, neg_mul, sub_neg_eq_add]; exact join_bridge_pos_aux hTs_ne hTt_ne

/-- Equation (15) (Case 1): joining candidate vanishes for an edge in `Ω²`. -/
theorem twoTrees_larsJoinCandidate_omega_omega (e : G.edgeSet)
    (hsrc_s : o.src e ∉ Ts) (hsrc_t : o.src e ∉ Tt)
    (hdst_s : o.dst e ∉ Ts) (hdst_t : o.dst e ∉ Tt) (σ : ℝ) :
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ = 0 := by
  classical
  rw [twoTrees_larsJoinCandidate_eq o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht]
  simp [hsrc_s, hsrc_t, hdst_s, hdst_t]

/-- Equation (15) (Case 2a): joining candidate vanishes for an edge inside `Ts`. -/
theorem twoTrees_larsJoinCandidate_same_tree_s (e : G.edgeSet)
    (hsrc : o.src e ∈ Ts) (hdst : o.dst e ∈ Ts) (σ : ℝ) :
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ = 0 := by
  classical
  rw [twoTrees_larsJoinCandidate_eq o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht]
  simp [hsrc, hdst]

/-- Equation (15) (Case 2b): joining candidate vanishes for an edge inside `Tt`. -/
theorem twoTrees_larsJoinCandidate_same_tree_t (e : G.edgeSet)
    (hsrc : o.src e ∈ Tt) (hdst : o.dst e ∈ Tt) (σ : ℝ) :
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ = 0 := by
  classical
  rw [twoTrees_larsJoinCandidate_eq o hw Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht]
  simp [Finset.disjoint_right.mp hdisjV hsrc, Finset.disjoint_right.mp hdisjV hdst, hsrc, hdst]

/-- Equation (15) (Case 3a): joining candidate for `e = s(u, v)`, `u ∈ Ts`, `v ∈ Ω`
at `σ = if o.src e = u then 1 else -1`. -/
theorem twoTrees_larsJoinCandidate_ts_omega (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Ts) (hv_s : v ∉ Ts) (hv_t : v ∉ Tt) :
    let σ : ℝ := by classical exact if o.src e = u then 1 else -1
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      1 / ((Ts.card : ℝ) * (treeDist Ts As hTs s hs w u + edgeWeight o w e) -
        ∑ x ∈ Ts, treeDist Ts As hTs s hs w x) := by
  simpa only [one_mul] using twoTrees_larsJoinCandidate_ts_omega_sign o hw Ts Tt hdisjV As At A
    hA hAs hAt hTs hTt s t hs ht e he hu hv_s hv_t 1

/-- Equation (15) (Case 3b): joining candidate for `e = s(u, v)`, `u ∈ Ts`, `v ∈ Ω`
at the opposite sign `-(if o.src e = u then 1 else -1)`. -/
theorem twoTrees_larsJoinCandidate_ts_omega_neg (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Ts) (hv_s : v ∉ Ts) (hv_t : v ∉ Tt) :
    let σ : ℝ := by classical exact -(if o.src e = u then 1 else -1)
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      1 / ((Ts.card : ℝ) * (treeDist Ts As hTs s hs w u - edgeWeight o w e) -
        ∑ x ∈ Ts, treeDist Ts As hTs s hs w x) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using twoTrees_larsJoinCandidate_ts_omega_sign o hw
    Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e he hu hv_s hv_t (-1)

/-- Equation (15) (Case 4a): joining candidate for `e = s(u, v)`, `u ∈ Tt`, `v ∈ Ω`
at `σ = if o.dst e = u then 1 else -1`. -/
theorem twoTrees_larsJoinCandidate_tt_omega (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Tt) (hv_s : v ∉ Ts) (hv_t : v ∉ Tt) :
    let σ : ℝ := by classical exact if o.dst e = u then 1 else -1
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      1 / ((Tt.card : ℝ) * (treeDist Tt At hTt t ht w u + edgeWeight o w e) -
        ∑ x ∈ Tt, treeDist Tt At hTt t ht w x) := by
  simpa only [one_mul] using twoTrees_larsJoinCandidate_tt_omega_sign o hw Ts Tt hdisjV As At A
    hA hAs hAt hTs hTt s t hs ht e he hu hv_s hv_t 1

/-- Equation (15) (Case 4b): joining candidate for `e = s(u, v)`, `u ∈ Tt`, `v ∈ Ω`
at the opposite sign `-(if o.dst e = u then 1 else -1)`. -/
theorem twoTrees_larsJoinCandidate_tt_omega_neg (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Tt) (hv_s : v ∉ Ts) (hv_t : v ∉ Tt) :
    let σ : ℝ := by classical exact -(if o.dst e = u then 1 else -1)
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      1 / ((Tt.card : ℝ) * (treeDist Tt At hTt t ht w u - edgeWeight o w e) -
        ∑ x ∈ Tt, treeDist Tt At hTt t ht w x) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using twoTrees_larsJoinCandidate_tt_omega_sign o hw
    Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e he hu hv_s hv_t (-1)

/-- Equation (15) (Case 5a): joining candidate for bridge `e = s(u, v)`,
`u ∈ Ts`, `v ∈ Tt` at `σ = if o.src e = u then 1 else -1`. -/
theorem twoTrees_larsJoinCandidate_ts_tt (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Ts) (hv : v ∈ Tt) :
    let σ : ℝ := by classical exact if o.src e = u then 1 else -1
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      ((Ts.card : ℝ) + (Tt.card : ℝ)) /
        ((Ts.card : ℝ) * (Tt.card : ℝ) *
            (treeDist Ts As hTs s hs w u + edgeWeight o w e + treeDist Tt At hTt t ht w v) -
          (Tt.card : ℝ) * ∑ x ∈ Ts, treeDist Ts As hTs s hs w x -
          (Ts.card : ℝ) * ∑ x ∈ Tt, treeDist Tt At hTt t ht w x) := by
  simpa only [one_mul] using twoTrees_larsJoinCandidate_ts_tt_sign o hw Ts Tt hdisjV As At A
    hA hAs hAt hTs hTt s t hs ht e he hu hv 1

/-- Equation (15) (Case 5b): joining candidate for bridge `e = s(u, v)`,
`u ∈ Ts`, `v ∈ Tt` at the opposite sign `-(if o.src e = u then 1 else -1)`. -/
theorem twoTrees_larsJoinCandidate_ts_tt_neg (e : G.edgeSet) {u v : V}
    (he : e.1 = s(u, v)) (hu : u ∈ Ts) (hv : v ∈ Tt) :
    let σ : ℝ := by classical exact -(if o.src e = u then 1 else -1)
    larsJoinCandidate o w s t A (twoTreesSign o Ts Tt As At A hTs hTt s t hs ht) e σ =
      ((Ts.card : ℝ) + (Tt.card : ℝ)) /
        ((Ts.card : ℝ) * (Tt.card : ℝ) *
            (treeDist Ts As hTs s hs w u - edgeWeight o w e + treeDist Tt At hTt t ht w v) -
          (Tt.card : ℝ) * ∑ x ∈ Ts, treeDist Ts As hTs s hs w x -
          (Ts.card : ℝ) * ∑ x ∈ Tt, treeDist Tt At hTt t ht w x) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using twoTrees_larsJoinCandidate_ts_tt_sign o hw
    Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht e he hu hv (-1)

end TwoTreesFormulas

end Papers.arxiv_2005_09152
