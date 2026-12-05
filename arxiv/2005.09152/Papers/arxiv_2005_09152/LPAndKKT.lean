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

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2005_09152.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Programming Formulation, KKT Conditions, and Uniqueness Criteria

This module establishes the linear programming relaxation of the shortest path problem, its exact
integrality under unique shortest paths, the first-order KKT characterization of Lasso minimizers,
and the equicorrelation uniqueness criterion (Tibshirani 2013, Lemma 2) used in Dong, Taghvaei,
and Georgiou (*Lasso formulation of the shortest path problem*, `arXiv:2005.09152v1`, Sections
3.1, 3.3, 4.1, and Appendix C), proved completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.virtualEdgeMatrix`, `virtualEdgeMatrix_mulVec_eq_zero_iff`:
  augmented incidence matrix `[D, -y^{(s,t)}]` with a virtual direct edge between `s` and `t`.
* `Papers.arxiv_2005_09152.incidenceMatrix_mulVec_convex_comb`: affine combinations of path
  incidence vectors satisfy the flow constraint `D x = y^{(s,t)}`.
* `Papers.arxiv_2005_09152.lp_weak_duality`, `lp_minimizer_of_shortestPath`,
  `lp_unique_minimizer_of_unique_shortestPath`: weak duality, optimality of shortest-path
  incidence vectors, and unique integrality of the LP relaxation when the shortest path is unique.
* `Papers.arxiv_2005_09152.IsLassoSubgrad`, `IsLassoKKT`, `activeSet`,
  `isLassoKKT_iff_pointwise`, `isLassoKKT_iff_active_split`, `isWeightedLassoMin_iff_isLassoKKT`,
  `isLassoMinimizer_iff_isLassoKKT`: subdifferential KKT characterization of Lasso minimizers.
* `Papers.arxiv_2005_09152.lasso_fit_eq_of_isWeightedLassoMin`, `equicorrSet`,
  `lasso_support_subset_equicorr`, `lasso_unique_of_equicorr_injective`,
  `isLassoMinimizer_unique_zero_of_eq`, `existsUnique_isLassoMinimizer_of_injective`:
  uniqueness of fitted values, Tibshirani's equicorrelation uniqueness criterion, and full-column-
  rank uniqueness of the shortest-path Lasso minimizer.

## Source correspondence

* Section 3.1, Remark 3.1 (`main-ArXiv.tex:595-603`):
  `virtualEdgeMatrix`, `virtualEdgeMatrix_mulVec_eq_zero_iff`.
* Section 3.1, Eq. (4) (`main-ArXiv.tex:605-613`):
  `incidenceMatrix_mulVec_convex_comb`, `lp_weak_duality`, `lp_minimizer_of_shortestPath`,
  `lp_unique_minimizer_of_unique_shortestPath`.
* Section 4.1, Eqs. (6)–(9) (`main-ArXiv.tex:694-724`):
  `IsLassoSubgrad`, `IsLassoKKT`, `isLassoKKT_iff_pointwise`, `isLassoKKT_iff_active_split`,
  `isWeightedLassoMin_iff_isLassoKKT`, `isLassoMinimizer_iff_isLassoKKT`.
* Section 3.3 and Appendix C (`main-ArXiv.tex:646-658`, `2402-2415`):
  `lasso_fit_eq_of_isWeightedLassoMin`, `equicorrSet`, `lasso_support_subset_equicorr`,
  `lasso_unique_of_equicorr_injective`, `isLassoMinimizer_unique_zero_of_eq`,
  `existsUnique_isLassoMinimizer_of_injective`.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

/-! ### Virtual edge incidence matrix -/

section VirtualEdge

variable {V : Type*} {G : SimpleGraph V}

/-- The augmented incidence matrix `[D, -y^{(s,t)}]` obtained by appending a virtual direct link
between `s` and `t` to the oriented incidence matrix `D`. -/
noncomputable def virtualEdgeMatrix (o : EdgeOrientation G) (s t : V) :
    Matrix V (G.edgeSet ⊕ Unit) ℝ :=
  Matrix.of fun v j ↦ Sum.elim (incidenceMatrix o v) (fun _ ↦ -demandVec s t v) j

/-- Definitional formula for `virtualEdgeMatrix`. -/
lemma virtualEdgeMatrix_def (o : EdgeOrientation G) (s t : V) :
    virtualEdgeMatrix o s t =
      Matrix.of fun v j ↦ Sum.elim (incidenceMatrix o v) (fun _ ↦ -demandVec s t v) j := by
  rfl

/-- Evaluation of `virtualEdgeMatrix` on an original edge column. -/
@[simp]
lemma virtualEdgeMatrix_apply_inl (o : EdgeOrientation G) (s t v : V) (e : G.edgeSet) :
    virtualEdgeMatrix o s t v (Sum.inl e) = incidenceMatrix o v e := by
  rfl

/-- Evaluation of `virtualEdgeMatrix` on the virtual edge column. -/
@[simp]
lemma virtualEdgeMatrix_apply_inr (o : EdgeOrientation G) (s t v : V) (u : Unit) :
    virtualEdgeMatrix o s t v (Sum.inr u) = -demandVec s t v := by
  rfl

/-- Applying `[D, -y^{(s,t)}]` to `[x; 1]` produces `D x - y^{(s,t)}`. -/
lemma virtualEdgeMatrix_mulVec_elim_one [Fintype G.edgeSet] (o : EdgeOrientation G) (s t : V)
    (x : G.edgeSet → ℝ) :
    virtualEdgeMatrix o s t *ᵥ Sum.elim x (fun _ ↦ 1) =
      incidenceMatrix o *ᵥ x - demandVec s t := by
  ext v
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, virtualEdgeMatrix_apply_inl,
    virtualEdgeMatrix_apply_inr, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, mul_one,
    Pi.sub_apply, sub_eq_add_neg]

/-- A vector `x` satisfies the flow constraint `D x = y^{(s,t)}` if and only if `[x; 1]` lies in
the null space of the virtual-edge incidence matrix `[D, -y^{(s,t)}]`. -/
theorem virtualEdgeMatrix_mulVec_eq_zero_iff [Fintype G.edgeSet] (o : EdgeOrientation G)
    (s t : V) (x : G.edgeSet → ℝ) :
    virtualEdgeMatrix o s t *ᵥ Sum.elim x (fun _ ↦ 1) = 0 ↔
      incidenceMatrix o *ᵥ x = demandVec s t := by
  rw [virtualEdgeMatrix_mulVec_elim_one, sub_eq_zero]

/-- For every walk `p` from `s` to `t`, `[x^{(p)}; 1]` lies in the null space of the augmented
incidence matrix `[D, -y^{(s,t)}]`. -/
theorem virtualEdgeMatrix_mulVec_walkIncidence [Fintype G.edgeSet] (o : EdgeOrientation G)
    {s t : V} (p : G.Walk s t) :
    virtualEdgeMatrix o s t *ᵥ Sum.elim (walkIncidence o p) (fun _ ↦ 1) = 0 := by
  rw [virtualEdgeMatrix_mulVec_eq_zero_iff]
  exact incidenceMatrix_mulVec_walkIncidence o p

end VirtualEdge

/-! ### Linear programming formulation and integrality -/

section LinearProgram

variable {V : Type*} {G : SimpleGraph V}

/-- Every affine combination of incidence vectors of two walks from `s` to `t` satisfies the
linear flow constraint `D x = y^{(s,t)}`. -/
theorem incidenceMatrix_mulVec_convex_comb [Fintype G.edgeSet] (o : EdgeOrientation G)
    {s t : V} (p₁ p₂ : G.Walk s t) (a : ℝ) :
    incidenceMatrix o *ᵥ (a • walkIncidence o p₁ + (1 - a) • walkIncidence o p₂) =
      demandVec s t := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    incidenceMatrix_mulVec_walkIncidence o p₁, incidenceMatrix_mulVec_walkIncidence o p₂]
  ext v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma abs_weightedDist_sub_edge_le (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (s : V) (e : G.edgeSet) :
    |G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)| ≤ edgeWeight o w e := by
  calc
    |G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)|
      ≤ G.weightedDist w (o.dst e) (o.src e) := G.abs_weightedDist_sub_le hG hw s _ _
    _ ≤ w (o.dst e) (o.src e) :=
      G.weightedDist_adj_le (fun _ _ h ↦ hw.nonneg h) (o.adj_src_dst e).symm
    _ = edgeWeight o w e := by rw [edgeWeight_def, hw.symm]

private lemma potential_edge_term_le (hG : G.Connected) (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (s : V) (x : G.edgeSet → ℝ) (e : G.edgeSet) :
    (G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)) * x e ≤
      edgeWeight o w e * |x e| := by
  calc
    (G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)) * x e
      ≤ |(G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)) * x e| := le_abs_self _
    _ = |G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)| * |x e| := abs_mul _ _
    _ ≤ edgeWeight o w e * |x e| :=
      mul_le_mul_of_nonneg_right (abs_weightedDist_sub_edge_le hG o hw s e) (abs_nonneg _)

private lemma sum_potential_mul_flow_eq [Finite V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} {x : G.edgeSet → ℝ}
    (hx : incidenceMatrix o *ᵥ x = demandVec s t) :
    ∑ e : G.edgeSet, (G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)) * x e =
      G.weightedDist w s t := by
  have : Fintype V := Fintype.ofFinite V
  let π : V → ℝ := fun v ↦ G.weightedDist w s v
  have hdot := dotProduct_incidenceMatrix_mulVec o (-π) x
  rw [hx, dotProduct_demandVec] at hdot
  simp only [Pi.neg_apply, sub_neg_eq_add] at hdot
  have hπs : π s = 0 := G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) s
  calc
    ∑ e : G.edgeSet, (π (o.dst e) - π (o.src e)) * x e
      = ∑ e : G.edgeSet, (-π (o.src e) + π (o.dst e)) * x e :=
        Finset.sum_congr rfl fun e _ ↦ by ring
    _ = -π s + π t := hdot.symm
    _ = G.weightedDist w s t := by simp [π, hπs]

/-- Weak LP duality: every flow `x` satisfying `D x = y^{(s,t)}` has weighted `ℓ₁` cost at least
the shortest-path distance from `s` to `t`. -/
theorem lp_weak_duality [Finite V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (s t : V)
    {x : G.edgeSet → ℝ} (hx : incidenceMatrix o *ᵥ x = demandVec s t) :
    G.weightedDist w s t ≤ ∑ e : G.edgeSet, edgeWeight o w e * |x e| := by
  rw [← sum_potential_mul_flow_eq o hw hx]
  exact Finset.sum_le_sum fun e _ ↦ potential_edge_term_le hG o hw s x e

/-- Every shortest path from `s` to `t` yields a feasible minimizer of the weighted `ℓ₁` linear
program. -/
theorem lp_minimizer_of_shortestPath [Finite V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V}
    {p : G.Walk s t} (hp : p.IsPath) (hlen : p.weight w = G.weightedDist w s t) :
    incidenceMatrix o *ᵥ walkIncidence o p = demandVec s t ∧
      ∀ x : G.edgeSet → ℝ, incidenceMatrix o *ᵥ x = demandVec s t →
        ∑ e : G.edgeSet, edgeWeight o w e * |walkIncidence o p e| ≤
          ∑ e : G.edgeSet, edgeWeight o w e * |x e| := by
  refine ⟨incidenceMatrix_mulVec_walkIncidence o p, fun x hx ↦ ?_⟩
  rw [sum_edgeWeight_mul_abs_walkIncidence o hw.symm hp.isTrail, hlen]
  exact lp_weak_duality hG o hw s t hx

private def IsTightFlow (o : EdgeOrientation G) (w : V → V → ℝ) (s : V)
    (f : G.edgeSet → ℝ) : Prop :=
  ∀ e : G.edgeSet,
    (0 < f e → G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e) = edgeWeight o w e) ∧
    (f e < 0 → G.weightedDist w s (o.src e) - G.weightedDist w s (o.dst e) = edgeWeight o w e)

private lemma isTightFlow_of_lp_opt [Finite V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V}
    {x : G.edgeSet → ℝ} (hx : incidenceMatrix o *ᵥ x = demandVec s t)
    (hopt : ∑ e : G.edgeSet, edgeWeight o w e * |x e| = G.weightedDist w s t) :
    IsTightFlow o w s x := by
  have hdual := sum_potential_mul_flow_eq o hw hx
  have hdiff_zero :
      ∑ e : G.edgeSet,
        (edgeWeight o w e * |x e| -
          (G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)) * x e) = 0 := by
    rw [Finset.sum_sub_distrib, hopt, hdual, sub_self]
  have hdiff_nonneg :
      ∀ e ∈ (Finset.univ : Finset G.edgeSet),
        0 ≤ edgeWeight o w e * |x e| -
          (G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)) * x e :=
    fun e _ ↦ sub_nonneg.mpr (potential_edge_term_le hG o hw s x e)
  have hpoint := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_zero
  intro e
  have heq :
      (G.weightedDist w s (o.dst e) - G.weightedDist w s (o.src e)) * x e =
        edgeWeight o w e * |x e| :=
    (sub_eq_zero.mp (hpoint e (Finset.mem_univ e))).symm
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [abs_of_pos hpos] at heq
    exact mul_right_cancel₀ hpos.ne' heq
  · rw [abs_of_neg hneg] at heq
    have hmul :
        (G.weightedDist w s (o.src e) - G.weightedDist w s (o.dst e)) * x e =
          edgeWeight o w e * x e := by linarith
    exact mul_right_cancel₀ hneg.ne hmul

private lemma tightFlow_out_edge (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s : V} {f : G.edgeSet → ℝ} (hf : IsTightFlow o w s f)
    {u : V} {e : G.edgeSet} (hpos : 0 < incidenceMatrix o u e * f e) :
    ∃ v : V, G.Adj u v ∧ e.1 = s(u, v) ∧
      G.weightedDist w s v - G.weightedDist w s u = w u v ∧
      0 < f e * stepIndicator o u v e ∧ incidenceMatrix o v e * f e < 0 := by
  by_cases htu : o.src e = u
  · have hDu : incidenceMatrix o u e = 1 := by rw [← htu, incidenceMatrix_apply_src]
    have hfe : 0 < f e := by rw [hDu, one_mul] at hpos; exact hpos
    refine ⟨o.dst e, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htu]; exact o.adj_src_dst e
    · rw [← o.mk_eq e, htu]
    · have ht := (hf e).1 hfe
      rw [edgeWeight_def, htu] at ht
      exact ht
    · rw [← htu, stepIndicator_apply_src, mul_one]
      exact hfe
    · rw [incidenceMatrix_apply_dst]
      linarith
  · by_cases hhu : o.dst e = u
    · have hDu : incidenceMatrix o u e = -1 := by rw [← hhu, incidenceMatrix_apply_dst]
      have hfe : f e < 0 := by rw [hDu] at hpos; linarith
      refine ⟨o.src e, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hhu]; exact (o.adj_src_dst e).symm
      · rw [← o.mk_eq e, hhu, Sym2.eq_swap]
      · have ht := (hf e).2 hfe
        rw [edgeWeight_def, hw.symm, hhu] at ht
        exact ht
      · rw [← hhu, stepIndicator_apply_dst]
        linarith
      · rw [incidenceMatrix_apply_src, one_mul]
        exact hfe
    · rw [incidenceMatrix_apply_of_ne o htu hhu, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)

private lemma tightFlow_in_edge (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s : V} {f : G.edgeSet → ℝ} (hf : IsTightFlow o w s f)
    {u : V} {e : G.edgeSet} (hneg : incidenceMatrix o u e * f e < 0) :
    f e ≠ 0 ∧ ∃ v : V, (v = o.src e ∨ v = o.dst e) ∧
      G.weightedDist w s v < G.weightedDist w s u := by
  have hwpos : 0 < edgeWeight o w e := edgeWeight_pos o hw e
  by_cases htu : o.src e = u
  · have hDu : incidenceMatrix o u e = 1 := by rw [← htu, incidenceMatrix_apply_src]
    have hfe : f e < 0 := by rw [hDu, one_mul] at hneg; exact hneg
    have ht := (hf e).2 hfe
    rw [htu] at ht
    exact ⟨hfe.ne, o.dst e, Or.inr rfl, by linarith⟩
  · by_cases hhu : o.dst e = u
    · have hDu : incidenceMatrix o u e = -1 := by rw [← hhu, incidenceMatrix_apply_dst]
      have hfe : 0 < f e := by rw [hDu] at hneg; linarith
      have ht := (hf e).1 hfe
      rw [hhu] at ht
      exact ⟨hfe.ne', o.src e, Or.inl rfl, by linarith⟩
    · rw [incidenceMatrix_apply_of_ne o htu hhu, zero_mul] at hneg
      exact absurd hneg (lt_irrefl 0)

private lemma tightFlow_source_term_nonneg (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s : V} {f : G.edgeSet → ℝ} (hf : IsTightFlow o w s f)
    (e : G.edgeSet) : 0 ≤ incidenceMatrix o s e * f e := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, v, _, hv⟩ := tightFlow_in_edge o hw hf hlt
  have hπs : G.weightedDist w s s = 0 := G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) s
  have hπv : 0 ≤ G.weightedDist w s v := G.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) s v
  linarith

private lemma tightFlow_eq_zero_of_mulVec_zero [Finite V] [Fintype G.edgeSet]
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s : V}
    {f : G.edgeSet → ℝ} (hf : IsTightFlow o w s f) (hker : incidenceMatrix o *ᵥ f = 0) :
    f = 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hne
  have hex : ∃ e : G.edgeSet, f e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let S : Finset G.edgeSet := Finset.univ.filter fun e ↦ f e ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨e, he⟩ := hex
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  let U : Finset V := Finset.univ.filter fun v ↦ ∃ e ∈ S, v = o.src e ∨ v = o.dst e
  have hU : U.Nonempty := by
    obtain ⟨e, he⟩ := hS
    exact ⟨o.src e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩⟩
  obtain ⟨u, huU, hmin⟩ := Finset.exists_min_image U (fun v ↦ G.weightedDist w s v) hU
  have hnonneg : ∀ e : G.edgeSet, 0 ≤ incidenceMatrix o u e * f e := by
    intro e
    by_contra hlt
    push Not at hlt
    obtain ⟨hfe, v, hv_end, hv_lt⟩ := tightFlow_in_edge o hw hf hlt
    have hvU : v ∈ U :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, e,
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, hfe⟩, hv_end⟩
    exact not_lt_of_ge (hmin v hvU) hv_lt
  obtain ⟨e₀, he₀S, hu_end⟩ := (Finset.mem_filter.mp huU).2
  have hfe₀ : f e₀ ≠ 0 := (Finset.mem_filter.mp he₀S).2
  have hpos₀ : 0 < incidenceMatrix o u e₀ * f e₀ := by
    have hnz : incidenceMatrix o u e₀ * f e₀ ≠ 0 := by
      rcases hu_end with rfl | rfl
      · rw [incidenceMatrix_apply_src, one_mul]; exact hfe₀
      · rw [incidenceMatrix_apply_dst]; exact mul_ne_zero (by norm_num) hfe₀
    exact lt_of_le_of_ne (hnonneg e₀) hnz.symm
  have hsum_pos : 0 < ∑ e : G.edgeSet, incidenceMatrix o u e * f e :=
    lt_of_lt_of_le hpos₀
      (Finset.single_le_sum (fun e _ ↦ hnonneg e) (Finset.mem_univ e₀))
  have hzero : ∑ e : G.edgeSet, incidenceMatrix o u e * f e = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hker u
  linarith

private def IsTightActiveWalk (o : EdgeOrientation G) (w : V → V → ℝ) (s : V)
    (f : G.edgeSet → ℝ) : ∀ {u v : V}, G.Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons (v := v) _ r =>
      G.weightedDist w s v - G.weightedDist w s u = w u v ∧
      (∀ e : G.edgeSet, e.1 = s(u, v) → 0 < f e * stepIndicator o u v e) ∧
      IsTightActiveWalk o w s f r

private lemma isTightActiveWalk_weight (o : EdgeOrientation G) {w : V → V → ℝ} {s : V}
    {f : G.edgeSet → ℝ} {u v : V} {q : G.Walk u v} (hq : IsTightActiveWalk o w s f q) :
    q.weight w = G.weightedDist w s v - G.weightedDist w s u := by
  induction q with
  | nil => simp [Walk.weight_nil]
  | cons h r ih =>
    rcases hq with ⟨hstep, _, hr⟩
    rw [Walk.weight_cons, ih hr]
    linarith

private lemma isTightActiveWalk_le_support (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s : V} {f : G.edgeSet → ℝ} {u v : V} {q : G.Walk u v}
    (hq : IsTightActiveWalk o w s f q) :
    ∀ z ∈ q.support, G.weightedDist w s u ≤ G.weightedDist w s z := by
  induction q with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact le_rfl
  | cons h r ih =>
    rcases hq with ⟨hstep, _, hr⟩
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact le_rfl
    · have hwpos := hw.pos h
      have hle := ih hr z hz
      linarith

private lemma isTightActiveWalk_isPath (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s : V} {f : G.edgeSet → ℝ} {u v : V} {q : G.Walk u v}
    (hq : IsTightActiveWalk o w s f q) : q.IsPath := by
  rw [Walk.isPath_def]
  induction q with
  | nil => simp
  | cons h r ih =>
    rcases hq with ⟨hstep, _, hr⟩
    rw [Walk.support_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih hr⟩
    have hle := isTightActiveWalk_le_support o hw hr _ hmem
    have hwpos := hw.pos h
    linarith

private lemma isTightActiveWalk_walkIncidence (o : EdgeOrientation G) {w : V → V → ℝ} {s : V}
    {f : G.edgeSet → ℝ} {u v : V} {q : G.Walk u v} (hq_trail : q.IsTrail)
    (hq_act : IsTightActiveWalk o w s f q) {e : G.edgeSet} (he : e.1 ∈ q.edges) :
    0 < f e * walkIncidence o q e ∧
      (walkIncidence o q e = 1 ∨ walkIncidence o q e = -1) := by
  classical
  induction q with
  | nil => simp at he
  | cons h r ih =>
    rename_i u₁ v₁ w₁
    rw [Walk.isTrail_cons] at hq_trail
    rcases hq_trail with ⟨hr_trail, hnot⟩
    rcases hq_act with ⟨_, hstep, hr_act⟩
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · have hr0 : walkIncidence o r e = 0 :=
        walkIncidence_apply_of_not_mem_edges o r (by rwa [heq])
      rw [walkIncidence_cons, Pi.add_apply, hr0, add_zero]
      refine ⟨hstep e heq, ?_⟩
      rw [stepIndicator_apply]
      simp only [heq, ↓reduceIte]
      split_ifs <;> simp
    · have hne : e.1 ≠ s(u₁, v₁) := fun heq ↦ hnot (heq ▸ hmem)
      rw [walkIncidence_cons, Pi.add_apply, stepIndicator_apply_of_ne o hne, zero_add]
      exact ih hr_trail hr_act hmem

private lemma exists_tightActiveWalk_to_target [Finite V] [Fintype G.edgeSet]
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (hst : s ≠ t)
    {c : ℝ} (hc : 0 < c) {f : G.edgeSet → ℝ} (hf : IsTightFlow o w s f)
    (hflow : incidenceMatrix o *ᵥ f = c • demandVec s t) :
    ∃ q : G.Walk s t, IsTightActiveWalk o w s f q := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ (k : ℕ) (u : V),
      (Finset.univ.filter fun z : V ↦ G.weightedDist w s u < G.weightedDist w s z).card = k →
      (u = s ∨ ∃ e : G.edgeSet, incidenceMatrix o u e * f e < 0) →
      ∃ q : G.Walk u t, IsTightActiveWalk o w s f q from
    this _ s rfl (Or.inl rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hk hu
    by_cases hut : u = t
    · subst hut
      exact ⟨Walk.nil, trivial⟩
    · have hex_out : ∃ e : G.edgeSet, 0 < incidenceMatrix o u e * f e := by
        by_cases hus : u = s
        · subst hus
          have hs : ∑ e : G.edgeSet, incidenceMatrix o u e * f e = c := by
            have := congrFun hflow u
            simpa [Matrix.mulVec, dotProduct, demandVec_apply_left hst] using this
          by_contra hall
          push Not at hall
          have hle : ∑ e : G.edgeSet, incidenceMatrix o u e * f e ≤ 0 :=
            Finset.sum_nonpos fun e _ ↦ hall e
          linarith
        · obtain ⟨e_in, he_in⟩ := hu.resolve_left hus
          have hu0 : ∑ e : G.edgeSet, incidenceMatrix o u e * f e = 0 := by
            have := congrFun hflow u
            simpa [Matrix.mulVec, dotProduct, demandVec_apply_of_ne hus hut] using this
          by_contra hall
          push Not at hall
          have hle : ∑ e ∈ Finset.univ.erase e_in, incidenceMatrix o u e * f e ≤ 0 :=
            Finset.sum_nonpos fun e _ ↦ hall e
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun e ↦ incidenceMatrix o u e * f e) (Finset.mem_univ e_in)
          linarith
      obtain ⟨e, he_pos⟩ := hex_out
      obtain ⟨v, hadj, he_eq, hπ, hstep, hin⟩ := tightFlow_out_edge o hw hf he_pos
      have hv_gt : G.weightedDist w s u < G.weightedDist w s v := by
        have := hw.pos hadj; linarith
      have hssub :
          (Finset.univ.filter fun z : V ↦ G.weightedDist w s v < G.weightedDist w s z) ⊂
            (Finset.univ.filter fun z : V ↦ G.weightedDist w s u < G.weightedDist w s z) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_gt⟩, by simp⟩
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_univ z, lt_trans hv_gt hz.2⟩
      obtain ⟨r, hr⟩ := ih _ (hk ▸ Finset.card_lt_card hssub) v rfl (Or.inr ⟨e, hin⟩)
      refine ⟨Walk.cons hadj r, hπ, fun e' he' ↦ ?_, hr⟩
      have hsub : e' = e := Subtype.ext (he'.trans he_eq.symm)
      subst hsub
      exact hstep

private lemma tightFlow_eq_smul_walkIncidence [Finite V] [Fintype G.edgeSet]
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V} (hst : s ≠ t)
    {p : G.Walk s t}
    (huniq : ∀ q : G.Walk s t, q.IsPath → q.weight w = G.weightedDist w s t → q = p) :
    ∀ (c : ℝ) (f : G.edgeSet → ℝ),
      0 ≤ c → IsTightFlow o w s f → incidenceMatrix o *ᵥ f = c • demandVec s t →
      f = c • walkIncidence o p := by
  classical
  suffices ∀ (m : ℕ) (c : ℝ) (f : G.edgeSet → ℝ),
      (Finset.univ.filter fun e : G.edgeSet ↦ f e ≠ 0).card = m →
      0 ≤ c → IsTightFlow o w s f → incidenceMatrix o *ᵥ f = c • demandVec s t →
      f = c • walkIncidence o p from
    fun c f hc hf hflow ↦ this _ c f rfl hc hf hflow
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c f hm hc hf hflow
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_smul] at hflow ⊢
      exact tightFlow_eq_zero_of_mulVec_zero o hw hf hflow
    · obtain ⟨q, hq_act⟩ := exists_tightActiveWalk_to_target o hw hst hc_pos hf hflow
      have hq_path : q.IsPath := isTightActiveWalk_isPath o hw hq_act
      have hq_len : q.weight w = G.weightedDist w s t := by
        rw [isTightActiveWalk_weight o hq_act,
          G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) s, sub_zero]
      have hqp : q = p := huniq q hq_path hq_len
      subst hqp
      let Ep : Finset G.edgeSet := Finset.univ.filter fun e ↦ e.1 ∈ q.edges
      cases hq_cases : q with
      | nil => exact absurd rfl hst
      | cons h₁ r₁ =>
        rename_i v₁
        let e₁ : G.edgeSet := ⟨s(s, v₁), G.mem_edgeSet.mpr h₁⟩
        have he₁_Ep : e₁ ∈ Ep := by
          simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and, hq_cases, Walk.edges_cons,
            List.mem_cons]
          exact Or.inl rfl
        have hEp_nonempty : Ep.Nonempty := ⟨e₁, he₁_Ep⟩
        obtain ⟨e_min, he_min_Ep, hmin⟩ :=
          Finset.exists_min_image Ep (fun e ↦ |f e|) hEp_nonempty
        let δ : ℝ := |f e_min|
        have h_act_e : ∀ e ∈ Ep,
            0 < f e * walkIncidence o q e ∧
              (walkIncidence o q e = 1 ∨ walkIncidence o q e = -1) := fun e he ↦
          isTightActiveWalk_walkIncidence o hq_path.isTrail hq_act (Finset.mem_filter.mp he).2
        have hδ_pos : 0 < δ := by
          have hpos := (h_act_e e_min he_min_Ep).1
          have hne : f e_min ≠ 0 := fun h0 ↦ by simp [h0] at hpos
          exact abs_pos.mpr hne
        have hδ_le_c : δ ≤ c := by
          have hD_eq : incidenceMatrix o s e₁ = stepIndicator o s v₁ e₁ := by
            rcases (eq_endpoints_iff o e₁).mp rfl with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · rw [← ht, incidenceMatrix_apply_src, ← hh, stepIndicator_apply_src]
            · rw [← hh, incidenceMatrix_apply_dst, ← ht, stepIndicator_apply_dst]
          have hstep₁ : 0 < f e₁ * stepIndicator o s v₁ e₁ := by
            rw [hq_cases] at hq_act
            exact hq_act.2.1 e₁ rfl
          have hterm₁ : incidenceMatrix o s e₁ * f e₁ = |f e₁| := by
            rw [hD_eq, mul_comm]
            have hsign : stepIndicator o s v₁ e₁ = 1 ∨ stepIndicator o s v₁ e₁ = -1 := by
              rw [stepIndicator_apply]
              simp only [e₁, ↓reduceIte]
              split_ifs <;> simp
            rcases hsign with hs1 | hs1
            · rw [hs1, mul_one] at hstep₁ ⊢
              exact (abs_of_pos hstep₁).symm
            · rw [hs1] at hstep₁ ⊢
              rw [abs_of_neg (by linarith)]
              ring
          have hc_eq : c = ∑ e : G.edgeSet, incidenceMatrix o s e * f e := by
            have := congrFun hflow s
            simpa [Matrix.mulVec, dotProduct, demandVec_apply_left hst] using this.symm
          calc
            δ ≤ |f e₁| := hmin e₁ he₁_Ep
            _ = incidenceMatrix o s e₁ * f e₁ := hterm₁.symm
            _ ≤ ∑ e : G.edgeSet, incidenceMatrix o s e * f e :=
              Finset.single_le_sum (fun e _ ↦ tightFlow_source_term_nonneg o hw hf e)
                (Finset.mem_univ e₁)
            _ = c := hc_eq.symm
        let f' : G.edgeSet → ℝ := f - δ • walkIncidence o q
        have hflow' : incidenceMatrix o *ᵥ f' = (c - δ) • demandVec s t := by
          simp only [f', Matrix.mulVec_sub, Matrix.mulVec_smul, hflow,
            incidenceMatrix_mulVec_walkIncidence o q, sub_smul]
        have hf'_tight_and_sub : IsTightFlow o w s f' ∧ ∀ e : G.edgeSet, f' e ≠ 0 → f e ≠ 0 := by
          have hcases : ∀ e : G.edgeSet,
              ((0 < f' e → 0 < f e) ∧ (f' e < 0 → f e < 0)) := by
            intro e
            by_cases he : e ∈ Ep
            · obtain ⟨hpos, hpm⟩ := h_act_e e he
              have hδe : δ ≤ |f e| := hmin e he
              rcases hpm with h1 | h1
              · have hfe : 0 < f e := by rw [h1, mul_one] at hpos; exact hpos
                rw [abs_of_pos hfe] at hδe
                have hf'e : f' e = f e - δ := by simp [f', h1]
                exact ⟨fun _ ↦ hfe, fun hlt ↦ by linarith⟩
              · have hfe : f e < 0 := by rw [h1] at hpos; linarith
                rw [abs_of_neg hfe] at hδe
                have hf'e : f' e = f e + δ := by simp [f', h1]
                exact ⟨fun hgt ↦ by linarith, fun _ ↦ hfe⟩
            · have hnot : e.1 ∉ q.edges := by
                simpa [Ep, Finset.mem_filter] using he
              have hq0 : walkIncidence o q e = 0 := walkIncidence_apply_of_not_mem_edges o q hnot
              have hf'e : f' e = f e := by simp [f', hq0]
              rw [hf'e]
              exact ⟨id, id⟩
          refine ⟨fun e ↦ ⟨fun h ↦ (hf e).1 ((hcases e).1 h), fun h ↦ (hf e).2 ((hcases e).2 h)⟩,
            fun e hne ↦ ?_⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ((hcases e).2 hlt).ne
          · exact ((hcases e).1 hgt).ne'
        have hf'_min_zero : f' e_min = 0 := by
          obtain ⟨hpos, hpm⟩ := h_act_e e_min he_min_Ep
          rcases hpm with h1 | h1
          · have hfe : 0 < f e_min := by rw [h1, mul_one] at hpos; exact hpos
            simp [f', δ, h1, abs_of_pos hfe]
          · have hfe : f e_min < 0 := by rw [h1] at hpos; linarith
            simp [f', δ, h1, abs_of_neg hfe]
        have hssub :
            (Finset.univ.filter fun e : G.edgeSet ↦ f' e ≠ 0) ⊂
              (Finset.univ.filter fun e : G.edgeSet ↦ f e ≠ 0) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨e_min, Finset.mem_filter.mpr ⟨Finset.mem_univ e_min, ?_⟩,
              by simp [hf'_min_zero]⟩
            exact abs_pos.mp hδ_pos
          · intro e he
            rw [Finset.mem_filter] at he ⊢
            exact ⟨Finset.mem_univ e, hf'_tight_and_sub.2 e he.2⟩
        have hih := ih _ (hm ▸ Finset.card_lt_card hssub) (c - δ) f' rfl
          (sub_nonneg.mpr hδ_le_c) hf'_tight_and_sub.1 hflow'
        ext e
        have heq := congrFun hih e
        simp only [f', Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at heq ⊢
        rw [← hq_cases]
        linarith

/-- LP integrality theorem: if `p` is the unique shortest path from `s` to `t`, then `x^{(p)}` is
the unique minimizer of the weighted `ℓ₁` linear program `min ‖W x‖₁` subject to `D x = y^{(s,t)}`.
-/
theorem lp_unique_minimizer_of_unique_shortestPath [Finite V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} {p : G.Walk s t} (hp : p.IsPath) (hlen : p.weight w = G.weightedDist w s t)
    (huniq : ∀ q : G.Walk s t, q.IsPath → q.weight w = G.weightedDist w s t → q = p)
    {x : G.edgeSet → ℝ} (hx : incidenceMatrix o *ᵥ x = demandVec s t)
    (hopt : ∑ e : G.edgeSet, edgeWeight o w e * |x e| = G.weightedDist w s t) :
    x = walkIncidence o p := by
  by_cases hst : s = t
  · subst hst
    have hzero : ∑ e : G.edgeSet, edgeWeight o w e * |x e| = 0 := by
      rw [hopt, G.weightedDist_self (fun _ _ h ↦ hw.nonneg h) s]
    have hx0 : x = 0 := by
      ext e
      have hnonneg : ∀ e' ∈ (Finset.univ : Finset G.edgeSet), 0 ≤ edgeWeight o w e' * |x e'| :=
        fun e' _ ↦ mul_nonneg (edgeWeight_pos o hw e').le (abs_nonneg _)
      have he0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero e (Finset.mem_univ e)
      have habs : |x e| = 0 := (mul_eq_zero.mp he0).resolve_left (edgeWeight_ne_zero o hw e)
      exact abs_eq_zero.mp habs
    have hp_nil : p = Walk.nil := by
      cases p with
      | nil => rfl
      | cons h r =>
        rw [Walk.weight_cons, G.weightedDist_self (fun _ _ h' ↦ hw.nonneg h') s] at hlen
        have hpos := hw.pos h
        have hr := r.weight_nonneg (fun _ _ h' ↦ hw.nonneg h')
        linarith
    rw [hx0, hp_nil, walkIncidence_nil]
  · have htight : IsTightFlow o w s x := isTightFlow_of_lp_opt hG o hw hx hopt
    have hres := tightFlow_eq_smul_walkIncidence o hw hst huniq 1 x zero_le_one htight
      (by rwa [one_smul])
    rwa [one_smul] at hres

end LinearProgram

/-! ### KKT conditions for the Lasso problem -/

section LassoKKT

/-- Subdifferential membership `γ ∈ ∂‖β‖₁`: `γ j = 1` where `β j > 0`, `γ j = -1` where
`β j < 0`, and `γ j ∈ [-1, 1]` where `β j = 0`. -/
def IsLassoSubgrad {J : Type*} (β γ : J → ℝ) : Prop :=
  ∀ j, (0 < β j → γ j = 1) ∧ (β j < 0 → γ j = -1) ∧ (β j = 0 → γ j ∈ Set.Icc (-1 : ℝ) 1)

/-- Definitional equality for `IsLassoSubgrad`. -/
lemma isLassoSubgrad_def {J : Type*} (β γ : J → ℝ) :
    IsLassoSubgrad β γ =
      ∀ j, (0 < β j → γ j = 1) ∧ (β j < 0 → γ j = -1) ∧
        (β j = 0 → γ j ∈ Set.Icc (-1 : ℝ) 1) := by
  rfl

/-- Characterization of `IsLassoSubgrad`. -/
lemma isLassoSubgrad_iff {J : Type*} {β γ : J → ℝ} :
    IsLassoSubgrad β γ ↔
      ∀ j, (0 < β j → γ j = 1) ∧ (β j < 0 → γ j = -1) ∧
        (β j = 0 → γ j ∈ Set.Icc (-1 : ℝ) 1) := by
  rfl

/-- First-order KKT optimality condition `Qᵀ (y - Q β) = λ γ` with `γ ∈ ∂‖β‖₁` for the Lasso
problem. -/
def IsLassoKKT {m n : Type*} [Fintype m] [Fintype n] (Q : Matrix m n ℝ) (y : m → ℝ)
    (lam : ℝ) (β : n → ℝ) : Prop :=
  ∃ γ : n → ℝ, IsLassoSubgrad β γ ∧ Qᵀ *ᵥ (y - Q *ᵥ β) = lam • γ

/-- Definitional equality for `IsLassoKKT`. -/
lemma isLassoKKT_def {m n : Type*} [Fintype m] [Fintype n] (Q : Matrix m n ℝ) (y : m → ℝ)
    (lam : ℝ) (β : n → ℝ) :
    IsLassoKKT Q y lam β =
      ∃ γ : n → ℝ, IsLassoSubgrad β γ ∧ Qᵀ *ᵥ (y - Q *ᵥ β) = lam • γ := by
  rfl

/-- Characterization of `IsLassoKKT`. -/
lemma isLassoKKT_iff {m n : Type*} [Fintype m] [Fintype n] {Q : Matrix m n ℝ} {y : m → ℝ}
    {lam : ℝ} {β : n → ℝ} :
    IsLassoKKT Q y lam β ↔
      ∃ γ : n → ℝ, IsLassoSubgrad β γ ∧ Qᵀ *ᵥ (y - Q *ᵥ β) = lam • γ := by
  rfl

/-- The active set `{j | β j ≠ 0}` of nonzero coordinates of `β`. -/
noncomputable def activeSet {n : Type*} [Fintype n] (β : n → ℝ) : Finset n := by
  classical
  exact Finset.univ.filter fun j ↦ β j ≠ 0

/-- Definitional equality for `activeSet`. -/
lemma activeSet_def {n : Type*} [Fintype n] (β : n → ℝ) [DecidablePred fun j ↦ β j ≠ 0] :
    activeSet β = Finset.univ.filter fun j ↦ β j ≠ 0 := by
  ext j
  unfold activeSet
  simp

/-- Membership in `activeSet β` holds iff the corresponding entry of `β` is nonzero. -/
@[simp]
lemma mem_activeSet {n : Type*} [Fintype n] {β : n → ℝ} {j : n} :
    j ∈ activeSet β ↔ β j ≠ 0 := by
  classical
  simp [activeSet_def]

/-- Restricting a matrix-vector product `Q *ᵥ u` to any index subset `S` containing the support
of `u` leaves the product unchanged. -/
lemma mulVec_submatrix_eq_of_support_subset {m n : Type*} [Fintype n] (Q : Matrix m n ℝ)
    {S : Finset n} {u : n → ℝ} (hsupp : ∀ j, j ∉ S → u j = 0) :
    Q.submatrix id (Subtype.val : S → n) *ᵥ (fun j : S ↦ u j.1) = Q *ᵥ u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort S (fun j ↦ Q i j * u j)]
  exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hsupp j hj]

/-- Pointwise form of the Lasso KKT conditions for `λ ≥ 0`. -/
theorem isLassoKKT_iff_pointwise {m n : Type*} [Fintype m] [Fintype n]
    {Q : Matrix m n ℝ} {y : m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {β : n → ℝ} :
    IsLassoKKT Q y lam β ↔
      ∀ j, (0 < β j → (Qᵀ *ᵥ (y - Q *ᵥ β)) j = lam) ∧
           (β j < 0 → (Qᵀ *ᵥ (y - Q *ᵥ β)) j = -lam) ∧
           (β j = 0 → |(Qᵀ *ᵥ (y - Q *ᵥ β)) j| ≤ lam) := by
  constructor
  · rintro ⟨γ, hγ, heq⟩ j
    have hj : (Qᵀ *ᵥ (y - Q *ᵥ β)) j = lam * γ j := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun heq j
    rw [hj]
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun hzero ↦ ?_⟩
    · rw [(hγ j).1 hpos, mul_one]
    · rw [(hγ j).2.1 hneg, mul_neg_one]
    · have hIcc := (hγ j).2.2 hzero
      rw [abs_mul, abs_of_nonneg hlam]
      have habs : |γ j| ≤ 1 := abs_le.mpr ⟨hIcc.1, hIcc.2⟩
      nlinarith
  · intro h
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · refine ⟨fun j ↦ Real.sign (β j), fun j ↦ ⟨fun hpos ↦ Real.sign_of_pos hpos,
        fun hneg ↦ Real.sign_of_neg hneg, fun hzero ↦ ?_⟩, ?_⟩
      · dsimp only
        rw [hzero, Real.sign_zero]
        exact ⟨by norm_num, by norm_num⟩
      · ext j
        simp only [zero_smul, Pi.zero_apply]
        rcases lt_trichotomy (β j) 0 with hneg | hzero | hpos
        · rw [(h j).2.1 hneg, neg_zero]
        · exact abs_nonpos_iff.mp ((h j).2.2 hzero)
        · exact (h j).1 hpos
    · refine ⟨fun j ↦ (Qᵀ *ᵥ (y - Q *ᵥ β)) j / lam, fun j ↦ ⟨fun hpos ↦ ?_, fun hneg ↦ ?_,
        fun hzero ↦ ?_⟩, ?_⟩
      · dsimp only
        rw [(h j).1 hpos, div_self hlam_pos.ne']
      · dsimp only
        rw [(h j).2.1 hneg, neg_div, div_self hlam_pos.ne']
      · dsimp only
        have habs := abs_le.mp ((h j).2.2 hzero)
        exact ⟨(le_div_iff₀ hlam_pos).mpr (by linarith), (div_le_iff₀ hlam_pos).mpr (by linarith)⟩
      · ext j
        simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hlam_pos.ne']

/-- Active-set and non-active-set splitting of the Lasso KKT conditions on `A = {j | β j ≠ 0}`
and its complement. -/
theorem isLassoKKT_iff_active_split {m n : Type*} [Fintype m] [Fintype n]
    {Q : Matrix m n ℝ} {y : m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {β : n → ℝ} :
    IsLassoKKT Q y lam β ↔
      (∀ j ∈ activeSet β,
        (Qᵀ *ᵥ (y - Q.submatrix id (Subtype.val : activeSet β → n) *ᵥ
          (fun k : activeSet β ↦ β k.1))) j = Real.sign (β j) * lam) ∧
      (∀ j, j ∉ activeSet β →
        (Qᵀ *ᵥ (y - Q.submatrix id (Subtype.val : activeSet β → n) *ᵥ
          (fun k : activeSet β ↦ β k.1))) j ∈ Set.Icc (-lam) lam) := by
  have hsub :
      Q.submatrix id (Subtype.val : activeSet β → n) *ᵥ (fun k : activeSet β ↦ β k.1) =
        Q *ᵥ β :=
    mulVec_submatrix_eq_of_support_subset Q fun j hj ↦ by
      simpa [mem_activeSet] using hj
  rw [hsub, isLassoKKT_iff_pointwise hlam]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hne : β j ≠ 0 := mem_activeSet.mp hj
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [Real.sign_of_neg hneg, neg_one_mul]
        exact (h j).2.1 hneg
      · rw [Real.sign_of_pos hpos, one_mul]
        exact (h j).1 hpos
    · have h0 : β j = 0 := by simpa [mem_activeSet] using hj
      exact abs_le.mp ((h j).2.2 h0)
  · rintro ⟨hA, hAc⟩ j
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun hzero ↦ ?_⟩
    · have h1 := hA j (mem_activeSet.mpr hpos.ne')
      rwa [Real.sign_of_pos hpos, one_mul] at h1
    · have h1 := hA j (mem_activeSet.mpr hneg.ne)
      rwa [Real.sign_of_neg hneg, neg_one_mul] at h1
    · have h1 := hAc j (by simp [mem_activeSet, hzero])
      exact abs_le.mpr h1

private lemma dotProduct_transpose_mulVec_eq {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n ℝ) (r : m → ℝ) (δ : n → ℝ) :
    dotProduct (Qᵀ *ᵥ r) δ = dotProduct r (Q *ᵥ δ) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma weightedLassoObj_add_sub {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) (β δ : n → ℝ) :
    Optimization.weightedLassoObj Q y (fun _ ↦ lam) (β + δ) -
        Optimization.weightedLassoObj Q y (fun _ ↦ lam) β =
      (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (Q *ᵥ δ) +
        ∑ j : n, (lam * (|β j + δ j| - |β j|) - (Qᵀ *ᵥ (y - Q *ᵥ β)) j * δ j) := by
  rw [Optimization.weightedLassoObj_def, Optimization.weightedLassoObj_def]
  have hquad :
      PaperLib.Matrix.vecL2NormSq (y - Q *ᵥ (β + δ)) - PaperLib.Matrix.vecL2NormSq (y - Q *ᵥ β) =
        -2 * dotProduct (Qᵀ *ᵥ (y - Q *ᵥ β)) δ + PaperLib.Matrix.vecL2NormSq (Q *ᵥ δ) := by
    have hsub : y - Q *ᵥ (β + δ) = (y - Q *ᵥ β) - Q *ᵥ δ := by
      rw [Matrix.mulVec_add, sub_sub]
    rw [hsub, dotProduct_transpose_mulVec_eq]
    simp only [PaperLib.Matrix.vecL2NormSq_def, Pi.sub_apply, dotProduct, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum :
      ∑ j : n, (lam * (|β j + δ j| - |β j|) - (Qᵀ *ᵥ (y - Q *ᵥ β)) j * δ j) =
        (∑ j : n, lam * |β j + δ j|) - (∑ j : n, lam * |β j|) -
          dotProduct (Qᵀ *ᵥ (y - Q *ᵥ β)) δ := by
    simp only [dotProduct, Finset.sum_sub_distrib, mul_sub]
  rw [hsum]
  simp only [Pi.add_apply]
  linarith

private lemma le_zero_of_forall_pos_lt_le_mul {a C ε : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t < ε → a ≤ t * C) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  let t : ℝ := min (ε / 2) (a / (2 * (C + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_le : t ≤ a / (2 * (C + 1)) := min_le_right _ _
  have h1 : a ≤ t * C := h t ht_pos ht_lt
  have h2 : t * C ≤ a / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right ht_le hC
  have h3 : a / (2 * (C + 1)) * C < a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Global optimality for the uniform-weight Lasso problem is equivalent to the first-order KKT
conditions whenever `λ ≥ 0`. -/
theorem isWeightedLassoMin_iff_isLassoKKT {m n : Type*} [Fintype m] [Fintype n]
    {Q : Matrix m n ℝ} {y : m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {β : n → ℝ} :
    Optimization.IsWeightedLassoMin Q y (fun _ ↦ lam) β ↔ IsLassoKKT Q y lam β := by
  constructor
  · intro hmin
    classical
    rw [isLassoKKT_iff_pointwise hlam]
    intro j
    let r : n → ℝ := Qᵀ *ᵥ (y - Q *ᵥ β)
    let C : ℝ := (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (Q *ᵥ Pi.single j (1 : ℝ))
    have hC : 0 ≤ C := mul_nonneg (by positivity) (PaperLib.Matrix.vecL2NormSq_nonneg _)
    have hstep : ∀ s : ℝ, 0 ≤ s ^ 2 * C + lam * (|β j + s| - |β j|) - r j * s := by
      intro s
      let δ : n → ℝ := s • Pi.single j (1 : ℝ)
      have hge : 0 ≤ Optimization.weightedLassoObj Q y (fun _ ↦ lam) (β + δ) -
          Optimization.weightedLassoObj Q y (fun _ ↦ lam) β :=
        sub_nonneg.mpr (Optimization.isWeightedLassoMin_iff.mp hmin (β + δ))
      rw [weightedLassoObj_add_sub] at hge
      have hQδ : (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (Q *ᵥ δ) = s ^ 2 * C := by
        simp only [δ, C, Matrix.mulVec_smul, PaperLib.Matrix.vecL2NormSq_smul]
        ring
      have hsum :
          ∑ k : n, (lam * (|β k + δ k| - |β k|) - r k * δ k) =
            lam * (|β j + s| - |β j|) - r j * s := by
        rw [Finset.sum_eq_single j]
        · simp [δ]
        · intro k _ hkj
          simp [δ, Pi.single_eq_of_ne hkj]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      change 0 ≤ (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (Q *ᵥ δ) +
          ∑ k : n, (lam * (|β k + δ k| - |β k|) - r k * δ k) at hge
      rw [hQδ, hsum] at hge
      linarith
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun hzero ↦ ?_⟩
    · have hle : r j - lam ≤ 0 :=
        le_zero_of_forall_pos_lt_le_mul hpos hC fun t ht hlt ↦ by
          have h1 := hstep t
          rw [abs_of_pos (by linarith), abs_of_pos hpos] at h1
          have h2 : t * (r j - lam) ≤ t * (t * C) := by nlinarith
          exact le_of_mul_le_mul_left h2 ht
      have hge : lam - r j ≤ 0 :=
        le_zero_of_forall_pos_lt_le_mul hpos hC fun t ht hlt ↦ by
          have h1 := hstep (-t)
          rw [abs_of_pos (by linarith), abs_of_pos hpos] at h1
          have h2 : t * (lam - r j) ≤ t * (t * C) := by nlinarith
          exact le_of_mul_le_mul_left h2 ht
      linarith
    · have hε : 0 < -β j := neg_pos.mpr hneg
      have hle : r j + lam ≤ 0 :=
        le_zero_of_forall_pos_lt_le_mul hε hC fun t ht hlt ↦ by
          have h1 := hstep t
          rw [abs_of_neg (by linarith), abs_of_neg hneg] at h1
          have h2 : t * (r j + lam) ≤ t * (t * C) := by nlinarith
          exact le_of_mul_le_mul_left h2 ht
      have hge : -lam - r j ≤ 0 :=
        le_zero_of_forall_pos_lt_le_mul hε hC fun t ht hlt ↦ by
          have h1 := hstep (-t)
          rw [abs_of_neg (by linarith), abs_of_neg hneg] at h1
          have h2 : t * (-lam - r j) ≤ t * (t * C) := by nlinarith
          exact le_of_mul_le_mul_left h2 ht
      linarith
    · have hle : r j - lam ≤ 0 :=
        le_zero_of_forall_pos_lt_le_mul zero_lt_one hC fun t ht _ ↦ by
          have h1 := hstep t
          rw [hzero, zero_add, abs_zero, sub_zero, abs_of_pos ht] at h1
          have h2 : t * (r j - lam) ≤ t * (t * C) := by nlinarith
          exact le_of_mul_le_mul_left h2 ht
      have hge : -r j - lam ≤ 0 :=
        le_zero_of_forall_pos_lt_le_mul zero_lt_one hC fun t ht _ ↦ by
          have h1 := hstep (-t)
          rw [hzero, zero_add, abs_zero, sub_zero, abs_neg, abs_of_pos ht] at h1
          have h2 : t * (-r j - lam) ≤ t * (t * C) := by nlinarith
          exact le_of_mul_le_mul_left h2 ht
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨γ, hγ, heq⟩
    rw [Optimization.isWeightedLassoMin_iff]
    intro β'
    have hsub : β' = β + (β' - β) := by abel
    rw [hsub]
    refine le_of_sub_nonneg ?_
    rw [weightedLassoObj_add_sub]
    refine add_nonneg (mul_nonneg (by positivity) (PaperLib.Matrix.vecL2NormSq_nonneg _)) ?_
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj : (Qᵀ *ᵥ (y - Q *ᵥ β)) j = lam * γ j := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun heq j
    rw [hj, mul_assoc, ← mul_sub]
    refine mul_nonneg hlam ?_
    let d : ℝ := (β' - β) j
    change 0 ≤ |β j + d| - |β j| - γ j * d
    rcases lt_trichotomy (β j) 0 with hneg | hzero | hpos
    · rw [(hγ j).2.1 hneg, abs_of_neg hneg]
      linarith [neg_le_abs (β j + d)]
    · have hIcc := (hγ j).2.2 hzero
      rw [hzero, zero_add, abs_zero, sub_zero]
      have habs : |γ j| ≤ 1 := abs_le.mpr ⟨hIcc.1, hIcc.2⟩
      have hmul : γ j * d ≤ |d| := by
        calc
          γ j * d ≤ |γ j * d| := le_abs_self _
          _ = |γ j| * |d| := abs_mul _ _
          _ ≤ 1 * |d| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          _ = |d| := one_mul _
      linarith
    · rw [(hγ j).1 hpos, abs_of_pos hpos]
      linarith [le_abs_self (β j + d)]

/-- A vector `β` minimizes the shortest-path Lasso problem if and only if it satisfies the KKT
conditions for `Q = D W⁻¹` and `y = y^{(s,t)}`. -/
theorem isLassoMinimizer_iff_isLassoKKT {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {o : EdgeOrientation G} {w : V → V → ℝ} {s t : V} {lam : ℝ}
    (hlam : 0 ≤ lam) {β : G.edgeSet → ℝ} :
    IsLassoMinimizer o w s t lam β ↔
      IsLassoKKT (scaledIncidence o w) (demandVec s t) lam β := by
  rw [isLassoMinimizer_def, isWeightedLassoMin_iff_isLassoKKT hlam]

end LassoKKT

/-! ### Uniqueness of fitted values and Tibshirani's equicorrelation criterion -/

section LassoUniqueness

/-- All global minimizers of a Lasso problem with `λ ≥ 0` produce the same fitted vector `Q β`. -/
theorem lasso_fit_eq_of_isWeightedLassoMin {m n : Type*} [Fintype m] [Fintype n]
    {Q : Matrix m n ℝ} {y : m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {β₁ β₂ : n → ℝ}
    (h₁ : Optimization.IsWeightedLassoMin Q y (fun _ ↦ lam) β₁)
    (h₂ : Optimization.IsWeightedLassoMin Q y (fun _ ↦ lam) β₂) :
    Q *ᵥ β₁ = Q *ᵥ β₂ := by
  have hmid := Optimization.tikhonovWeightedLassoObj_midpoint_le
    (A := Q) (y := y) (W := (0 : Matrix (Fin 0) n ℝ)) (d := 0) (κ := 0)
    (fun _ ↦ hlam) β₁ β₂
  simp only [Optimization.tikhonovWeightedLassoObj_zero_kappa, zero_div, zero_mul,
    add_zero] at hmid
  have hle₁ := Optimization.isWeightedLassoMin_iff.mp h₁ ((1 / 2 : ℝ) • (β₁ + β₂))
  have hle₂ := Optimization.isWeightedLassoMin_iff.mp h₂ ((1 / 2 : ℝ) • (β₁ + β₂))
  have hnorm_le : PaperLib.Matrix.vecL2NormSq (Q *ᵥ (β₁ - β₂)) ≤ 0 := by linarith
  have hnorm_eq : PaperLib.Matrix.vecL2NormSq (Q *ᵥ (β₁ - β₂)) = 0 :=
    le_antisymm hnorm_le (PaperLib.Matrix.vecL2NormSq_nonneg _)
  have hsub : Q *ᵥ (β₁ - β₂) = 0 := PaperLib.Matrix.vecL2NormSq_eq_zero_iff.mp hnorm_eq
  rw [Matrix.mulVec_sub, sub_eq_zero] at hsub
  exact hsub

/-- The equicorrelation set `{j | |(Qᵀ (y - Q β))_j| = λ}` of coordinates attaining maximal
absolute correlation with the residual. -/
noncomputable def equicorrSet {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) (β : n → ℝ) : Finset n := by
  classical
  exact Finset.univ.filter fun j ↦ |(Qᵀ *ᵥ (y - Q *ᵥ β)) j| = lam

/-- Definitional equality for `equicorrSet`. -/
lemma equicorrSet_def {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) (β : n → ℝ)
    [DecidablePred fun j ↦ |(Qᵀ *ᵥ (y - Q *ᵥ β)) j| = lam] :
    equicorrSet Q y lam β = Finset.univ.filter fun j ↦ |(Qᵀ *ᵥ (y - Q *ᵥ β)) j| = lam := by
  ext j
  unfold equicorrSet
  simp

/-- Membership in `equicorrSet Q y lam β`. -/
@[simp]
lemma mem_equicorrSet {m n : Type*} [Fintype m] [Fintype n] {Q : Matrix m n ℝ} {y : m → ℝ}
    {lam : ℝ} {β : n → ℝ} {j : n} :
    j ∈ equicorrSet Q y lam β ↔ |(Qᵀ *ᵥ (y - Q *ᵥ β)) j| = lam := by
  classical
  simp [equicorrSet_def]

/-- Every nonzero coordinate of a KKT-optimal Lasso vector lies in the equicorrelation set. -/
theorem lasso_support_subset_equicorr {m n : Type*} [Fintype m] [Fintype n]
    {Q : Matrix m n ℝ} {y : m → ℝ} {lam : ℝ} (hlam : 0 < lam) {β : n → ℝ}
    (hKKT : IsLassoKKT Q y lam β) {j : n} (hj : β j ≠ 0) :
    j ∈ equicorrSet Q y lam β := by
  rw [mem_equicorrSet]
  have hpt := (isLassoKKT_iff_pointwise hlam.le).mp hKKT j
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · rw [hpt.2.1 hneg, abs_neg, abs_of_pos hlam]
  · rw [hpt.1 hpos, abs_of_pos hlam]

/-- Equicorrelation uniqueness criterion: if `λ > 0` and the submatrix of `Q` on the
equicorrelation columns of a Lasso minimizer `β` has trivial kernel, then `β` is the unique
Lasso minimizer. -/
theorem lasso_unique_of_equicorr_injective {m n : Type*} [Fintype m] [Fintype n]
    {Q : Matrix m n ℝ} {y : m → ℝ} {lam : ℝ} (hlam : 0 < lam) {β : n → ℝ}
    (hβ : Optimization.IsWeightedLassoMin Q y (fun _ ↦ lam) β)
    (hinj : Function.Injective
      (Q.submatrix id (Subtype.val : equicorrSet Q y lam β → n)).mulVec) :
    ∀ β' : n → ℝ, Optimization.IsWeightedLassoMin Q y (fun _ ↦ lam) β' → β' = β := by
  intro β' hβ'
  have hfit : Q *ᵥ β' = Q *ᵥ β := lasso_fit_eq_of_isWeightedLassoMin hlam.le hβ' hβ
  have heqE : equicorrSet Q y lam β' = equicorrSet Q y lam β := by
    ext j
    simp [mem_equicorrSet, hfit]
  have hKKT : IsLassoKKT Q y lam β := (isWeightedLassoMin_iff_isLassoKKT hlam.le).mp hβ
  have hKKT' : IsLassoKKT Q y lam β' := (isWeightedLassoMin_iff_isLassoKKT hlam.le).mp hβ'
  have hsupp : ∀ j, j ∉ equicorrSet Q y lam β → β j = 0 := fun j hj ↦ by
    by_contra hne
    exact hj (lasso_support_subset_equicorr hlam hKKT hne)
  have hsupp' : ∀ j, j ∉ equicorrSet Q y lam β → β' j = 0 := fun j hj ↦ by
    by_contra hne
    exact hj (heqE ▸ lasso_support_subset_equicorr hlam hKKT' hne)
  let v : equicorrSet Q y lam β → ℝ := fun j ↦ β j.1
  let v' : equicorrSet Q y lam β → ℝ := fun j ↦ β' j.1
  have hv_eq :
      (Q.submatrix id (Subtype.val : equicorrSet Q y lam β → n)).mulVec v' =
        (Q.submatrix id (Subtype.val : equicorrSet Q y lam β → n)).mulVec v := by
    rw [mulVec_submatrix_eq_of_support_subset Q hsupp',
      mulVec_submatrix_eq_of_support_subset Q hsupp, hfit]
  have hv : v' = v := hinj hv_eq
  ext j
  by_cases hj : j ∈ equicorrSet Q y lam β
  · exact congrFun hv ⟨j, hj⟩
  · rw [hsupp' j hj, hsupp j hj]

/-- When source and target coincide (`s = t`) and `λ > 0`, the zero vector is the unique minimizer
of the shortest-path Lasso problem. -/
theorem isLassoMinimizer_unique_zero_of_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ) (s : V) {lam : ℝ}
    (hlam : 0 < lam) (β : G.edgeSet → ℝ) :
    IsLassoMinimizer o w s s lam β ↔ β = 0 := by
  have h0 : lassoObj o w s s lam 0 = 0 := by
    simp [lassoObj_eq, PaperLib.Matrix.vecL2NormSq_zero]
  constructor
  · intro hmin
    have hle : lassoObj o w s s lam β ≤ 0 := by
      have := (isLassoMinimizer_iff.mp hmin) 0
      rwa [h0] at this
    rw [lassoObj_eq] at hle
    have hnorm :
        0 ≤ (1 / 2 : ℝ) * PaperLib.Matrix.vecL2NormSq (demandVec s s - scaledIncidence o w *ᵥ β) :=
      mul_nonneg (by positivity) (PaperLib.Matrix.vecL2NormSq_nonneg _)
    have hsum_le : ∑ e : G.edgeSet, |β e| ≤ 0 := by nlinarith
    have hsum_eq : ∑ e : G.edgeSet, |β e| = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun e _ ↦ abs_nonneg _)
    ext e
    exact abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ abs_nonneg (β e')).mp hsum_eq e
        (Finset.mem_univ e))
  · rintro rfl
    rw [isLassoMinimizer_iff]
    intro β'
    rw [h0, lassoObj_def]
    exact Optimization.weightedLassoObj_nonneg (fun _ ↦ hlam.le) β'

/-- If `λ > 0` and the scaled incidence matrix `Q = D W⁻¹` has full column rank (injective
`mulVec`), then the shortest-path Lasso problem admits a unique global minimizer. -/
theorem existsUnique_isLassoMinimizer_of_injective {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) {lam : ℝ}
    (hlam : 0 < lam) (hinj : Function.Injective (scaledIncidence o w).mulVec) :
    ∃! β : G.edgeSet → ℝ, IsLassoMinimizer o w s t lam β := by
  obtain ⟨β, hβ⟩ := exists_isLassoMinimizer o w s t hlam
  refine ⟨β, hβ, fun β' hβ' ↦ ?_⟩
  rw [isLassoMinimizer_def] at hβ hβ'
  exact hinj (lasso_fit_eq_of_isWeightedLassoMin hlam.le hβ' hβ)

end LassoUniqueness

end Papers.arxiv_2005_09152
