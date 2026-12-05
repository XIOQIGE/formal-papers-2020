module

/- Source paper attribution (adapted work):
   Title: Local-to-Global Contraction in Simplicial Complexes
   Authors: Heng Guo and Giorgos Mousa
   Source: https://arxiv.org/abs/2012.14317 (arXiv:2012.14317v1, 28 Dec 2020)
   Copyright © 2020 Heng Guo and Giorgos Mousa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint,
   provided as-is without warranties (see Section 5 of CC BY 4.0) and without endorsement. -/

public import PaperLib.Combinatorics.SpectralGraph.TricklingDown
public import Papers.arxiv_2012_14317.LocalSpectralExpanders

/-!
# Oppenheim's Trickling Down Theorem on Simplicial Complex Links

Connects the non-lazy local random walk `G_S` on any `(k - 1)`-face link (`1 ≤ k ≤ d - 2`) of a
pure weighted simplicial complex `C` with the 1-skeleton walk of a `WeightedSimplicial2Complex`
to deduce Oppenheim's trickling down theorem `tricklingDown_localWalk` (`thm:trickling-down`).

## Main declarations

* `Papers.arxiv_2012_14317.WeightedSimplicialComplex.tricklingDown_localWalk`:
  if `λ_2(G_T) ≤ γ < 1` for all `T ∈ C(k)` (`1 ≤ k ≤ d - 2`) and `λ_2(G_S) < 1` for some
  `S ∈ C(k - 1)`, then `λ_2(G_S) ≤ γ / (1 - γ)`.

## Source correspondence

* `local_contraction_simplicial.tex` (Section 2.2):
  - `tricklingDown_localWalk` (`thm:trickling-down`).
-/

@[expose] public section

open Finset Matrix ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2012_14317

namespace WeightedSimplicialComplex

section TricklingDownLink

variable {V : Type*} [Fintype V] [DecidableEq V] (C : WeightedSimplicialComplex V)

omit [DecidableEq V] in
private lemma disjoint_face_one {K : WeightedSimplicialComplex V} {u v : K.Face 1} (huv : u ≠ v) :
    Disjoint u.1 v.1 := by
  classical
  rw [Finset.disjoint_left]
  intro x hxu hxv
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.2.2
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp v.2.2
  rw [ha, Finset.mem_singleton] at hxu
  rw [hb, Finset.mem_singleton] at hxv
  exact huv (Subtype.ext (by rw [ha, hb, ← hxu, ← hxv]))

private lemma disjoint_union_face_one {K : WeightedSimplicialComplex V} {u v w : K.Face 1}
    (huw : u ≠ w) (hvw : v ≠ w) : Disjoint (u.1 ∪ v.1) w.1 :=
  Finset.disjoint_union_left.mpr ⟨disjoint_face_one huw, disjoint_face_one hvw⟩

private noncomputable def walkMatrix {α : Type*} [Fintype α] (G : WeightedGraph α) :
    Matrix α α ℝ :=
  Matrix.of fun u v ↦ G.w₁ u v / G.w₀ u

private lemma walkMatrix_mulVec {α : Type*} [Fintype α] (G : WeightedGraph α) (f : α → ℝ) :
    (walkMatrix G) *ᵥ f = G.walkOp f := by
  ext u
  simp only [walkMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, G.walkOp_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

private lemma isStochasticMatrix_walkMatrix {α : Type*} [Fintype α] (G : WeightedGraph α) :
    IsStochasticMatrix (walkMatrix G) := by
  refine ⟨fun u v ↦ div_nonneg (G.w₁_nonneg u v) (G.w₀_nonneg u), fun u ↦ ?_⟩
  simp only [walkMatrix, Matrix.of_apply, ← Finset.sum_div, ← G.w₀_def u]
  exact div_self (G.w₀_ne_zero u)

private lemma isReversibleMeasure_walkMatrix {α : Type*} [Fintype α] (G : WeightedGraph α) :
    IsReversibleMeasure (walkMatrix G) G.w₀ := fun u v ↦ by
  simp only [walkMatrix, Matrix.of_apply, mul_div_cancel₀ _ (G.w₀_ne_zero u),
    mul_div_cancel₀ _ (G.w₀_ne_zero v), G.w₁_symm u v]

private lemma isProbDist_w₀ {α : Type*} [Fintype α] (G : WeightedGraph α) : IsProbDist G.w₀ :=
  ⟨G.w₀_nonneg, G.sum_w₀⟩

private lemma l2Inner_w₀_eq {α : Type*} [Fintype α] (G : WeightedGraph α) (f g : α → ℝ) :
    l2Inner G.w₀ f g = G.wInner f g := by
  simp only [l2Inner_def, WeightedGraph.wInner_def, mul_assoc]

private lemma dirichletEnergy_walkMatrix {α : Type*} [Fintype α] (G : WeightedGraph α)
    (f : α → ℝ) :
    (walkMatrix G).dirichletEnergy G.w₀ f = G.wNormSq f - G.wInner f (G.walkOp f) := by
  rw [Matrix.dirichletEnergy_def, Matrix.dirichletForm_def, walkMatrix_mulVec]
  simp only [l2Inner_def, WeightedGraph.wNormSq_def, WeightedGraph.wInner_def, Pi.sub_apply,
    mul_sub, Finset.sum_sub_distrib, mul_assoc]

private lemma secondEigenvalue_walkMatrix_le_iff_hasSpectralBound {α : Type*} [Fintype α]
    [DecidableEq α] (G : WeightedGraph α) (lam : ℝ) :
    (walkMatrix G).secondEigenvalue ≤ lam ↔ G.HasSpectralBound lam := by
  have : Nontrivial α := G.nontrivial
  have hiff := Matrix.le_spectralGap_iff_forall_mul_l2Var_le (isStochasticMatrix_walkMatrix G)
    (isReversibleMeasure_walkMatrix G) (isProbDist_w₀ G) G.w₀_pos (γ := 1 - lam)
  rw [Matrix.spectralGap_def] at hiff
  constructor
  · intro hle f hf
    have h1 := hiff.mp (by linarith) f
    have hvar : l2Var G.w₀ f = G.wNormSq f := by
      simp only [l2Var_def, l2Inner_w₀_eq, ← Pi.one_def, hf, WeightedGraph.wNormSq_def]
      ring
    rw [hvar, dirichletEnergy_walkMatrix] at h1
    linarith
  · intro hspec
    have h1 : 1 - lam ≤ 1 - (walkMatrix G).secondEigenvalue := by
      rw [hiff]
      intro f
      let μ : ℝ := G.wInner f 1
      let g : α → ℝ := fun x ↦ f x - μ
      have hg_orth : G.wInner g 1 = 0 := by
        simp only [g, WeightedGraph.wInner_def, Pi.one_apply, mul_one, mul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_mul, G.sum_w₀]
        simp [μ, WeightedGraph.wInner_def]
      have hg_spec := hspec g hg_orth
      have hvar_g : G.wNormSq g = l2Var G.w₀ f := by
        rw [l2Var_eq_l2Inner_sub_mean (isProbDist_w₀ G)]
        simp only [g, μ, l2Inner_w₀_eq, ← Pi.one_def, WeightedGraph.wNormSq_def]
      have hdir_g : G.wNormSq g - G.wInner g (G.walkOp g) =
          (walkMatrix G).dirichletEnergy G.w₀ f := by
        rw [← dirichletEnergy_walkMatrix]
        exact Matrix.dirichletEnergy_sub_const (isStochasticMatrix_walkMatrix G)
          ((isReversibleMeasure_walkMatrix G).isStationaryMeasure
            (isStochasticMatrix_walkMatrix G)) f μ
      rw [hvar_g] at hg_spec
      linarith
    linarith

private lemma secondEigenvalue_walkMatrix_lt_one_iff_isConnected {α : Type*} [Fintype α]
    [DecidableEq α] (G : WeightedGraph α) :
    (walkMatrix G).secondEigenvalue < 1 ↔ G.IsConnected := by
  classical
  constructor
  · intro hlt
    rw [WeightedGraph.isConnected_iff, SimpleGraph.connected_iff]
    refine ⟨?_, G.nonempty⟩
    by_contra hnot
    have hpair : ∃ u₀ v₀ : α, ¬ G.toSimpleGraph.Reachable u₀ v₀ := by
      by_contra hall
      push Not at hall
      exact hnot hall
    obtain ⟨u₀, v₀, huv₀⟩ := hpair
    let Cfin : Finset α := Finset.univ.filter fun w : α ↦ G.toSimpleGraph.Reachable u₀ w
    let f : α → ℝ := Set.indicator (Cfin : Set α) 1
    have hdir0 : (walkMatrix G).dirichletEnergy G.w₀ f = 0 := by
      rw [Matrix.dirichletEnergy_indicator (isStochasticMatrix_walkMatrix G)
        (isReversibleMeasure_walkMatrix G) (Cfin : Set α)]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with huv
      · simp only [Finset.mem_coe, Cfin, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        have hadj : ¬ G.toSimpleGraph.Adj u v := fun h ↦ huv.2 (huv.1.trans h.reachable)
        rw [WeightedGraph.toSimpleGraph_adj, not_lt] at hadj
        have hw0 : G.w₁ u v = 0 := le_antisymm hadj (G.w₁_nonneg u v)
        simp [walkMatrix, hw0]
      · rfl
    have hvar_pos : 0 < l2Var G.w₀ f := by
      have hu₀ : u₀ ∈ Cfin :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, SimpleGraph.Reachable.refl u₀⟩
      have hm_pos : 0 < ∑ x ∈ Cfin, G.w₀ x :=
        Finset.sum_pos' (fun x _ ↦ G.w₀_nonneg x) ⟨u₀, hu₀, G.w₀_pos u₀⟩
      have hm_lt : ∑ x ∈ Cfin, G.w₀ x < 1 := by
        have hcomp := Finset.sum_add_sum_compl Cfin G.w₀
        rw [G.sum_w₀] at hcomp
        have hcomp_pos : 0 < ∑ x ∈ Cfinᶜ, G.w₀ x :=
          Finset.sum_pos' (fun x _ ↦ G.w₀_nonneg x)
            ⟨v₀, Finset.mem_compl.mpr (by simp [Cfin, huv₀]), G.w₀_pos v₀⟩
        linarith
      rw [l2Var_indicator_finset G.w₀ Cfin]
      exact mul_pos hm_pos (sub_pos.mpr hm_lt)
    have hpoinc := Matrix.spectralGap_mul_l2Var_le_dirichletEnergy
      (isStochasticMatrix_walkMatrix G) (isReversibleMeasure_walkMatrix G)
      (isProbDist_w₀ G) G.w₀_pos f
    rw [Matrix.spectralGap_def, hdir0] at hpoinc
    nlinarith
  · intro hconn
    obtain ⟨μ, _, hμ_lt, _, _, _, hspec_μ⟩ := hconn.exists_lt_one_hasSpectralBound
    exact ((secondEigenvalue_walkMatrix_le_iff_hasSpectralBound G μ).mpr hspec_μ).trans_lt hμ_lt

private noncomputable def link2ComplexW2
    (C' : WeightedSimplicialComplex V) (u v w : C'.Face 1) : ℝ :=
  if u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ C'.IsFace (u.1 ∪ v.1 ∪ w.1) then
    C'.weight (u.1 ∪ v.1 ∪ w.1) / C'.weight ∅
  else 0

private lemma sum_link2ComplexW2
    (C' : WeightedSimplicialComplex V) (hdim' : 3 ≤ C'.dim) (u v : C'.Face 1) :
    (∑ w : C'.Face 1, link2ComplexW2 C' u v w) =
      if u ≠ v ∧ C'.IsFace (u.1 ∪ v.1) then C'.weight (u.1 ∪ v.1) / C'.weight ∅ else 0 := by
  by_cases huv : u = v
  · subst huv; simp [link2ComplexW2]
  · have hdisj : Disjoint u.1 v.1 := disjoint_face_one huv
    have hcard2 : (u.1 ∪ v.1).card = 2 := by
      rw [Finset.card_union_of_disjoint hdisj, u.2.2, v.2.2]
    split_ifs with hcond
    · obtain ⟨_, hface⟩ := hcond
      have hsum_w : (∑ w : C'.Face 1, link2ComplexW2 C' u v w) =
          (Finset.univ.filter fun w : C'.Face 1 ↦
            u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ C'.IsFace (u.1 ∪ v.1 ∪ w.1)).sum
            fun w ↦ C'.weight (u.1 ∪ v.1 ∪ w.1) / C'.weight ∅ := by
        simp only [link2ComplexW2, ← Finset.sum_filter]
      rw [hsum_w, C'.weight_of_card_lt (by omega : (u.1 ∪ v.1).card < C'.dim), Finset.sum_div]
      refine Finset.sum_bij (fun w _ ↦ u.1 ∪ v.1 ∪ w.1) (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_) (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨_, hvw, huw, hface3⟩ := (Finset.mem_filter.mp hw).2
        have hdisj_w : Disjoint (u.1 ∪ v.1) w.1 := disjoint_union_face_one huw hvw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface3, Finset.subset_union_left, ?_⟩
        rw [Finset.card_union_of_disjoint hdisj_w, hcard2, w.2.2]
      · obtain ⟨_, hvw₁, huw₁, _⟩ := (Finset.mem_filter.mp hw₁).2
        obtain ⟨_, hvw₂, huw₂, _⟩ := (Finset.mem_filter.mp hw₂).2
        have hdisj₁ : Disjoint (u.1 ∪ v.1) w₁.1 := disjoint_union_face_one huw₁ hvw₁
        have hdisj₂ : Disjoint (u.1 ∪ v.1) w₂.1 := disjoint_union_face_one huw₂ hvw₂
        have a1 : (u.1 ∪ v.1 ∪ w₁.1) \ (u.1 ∪ v.1) = w₁.1 :=
          Finset.union_sdiff_cancel_left hdisj₁
        have a2 : (u.1 ∪ v.1 ∪ w₂.1) \ (u.1 ∪ v.1) = w₂.1 :=
          Finset.union_sdiff_cancel_left hdisj₂
        exact Subtype.ext (by rw [← a1, hEq, a2])
      · obtain ⟨hTface, huvT, hTc⟩ := (Finset.mem_filter.mp hT).2
        have hcard1 : (T \ (u.1 ∪ v.1)).card = 1 := by
          rw [Finset.card_sdiff_of_subset huvT, hTc, hcard2]
        let w : C'.Face 1 := ⟨T \ (u.1 ∪ v.1), C'.isFace_subset hTface Finset.sdiff_subset, hcard1⟩
        have hne_uw : u ≠ w := fun h ↦ by
          have hmem : u.1 ⊆ T \ (u.1 ∪ v.1) := (congrArg Subtype.val h).subset
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp u.2.2
          have h1 := hmem (hx ▸ Finset.mem_singleton_self x)
          exact (Finset.mem_sdiff.mp h1).2
            (Finset.mem_union_left _ (hx ▸ Finset.mem_singleton_self x))
        have hne_vw : v ≠ w := fun h ↦ by
          have hmem : v.1 ⊆ T \ (u.1 ∪ v.1) := (congrArg Subtype.val h).subset
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp v.2.2
          have h1 := hmem (hx ▸ Finset.mem_singleton_self x)
          exact (Finset.mem_sdiff.mp h1).2
            (Finset.mem_union_right _ (hx ▸ Finset.mem_singleton_self x))
        have hunion : u.1 ∪ v.1 ∪ w.1 = T := Finset.union_sdiff_of_subset huvT
        exact ⟨w, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, huv, hne_vw, hne_uw, hunion ▸ hTface⟩, hunion⟩
    · exact Finset.sum_eq_zero fun w _ ↦ by
        simp only [link2ComplexW2]
        split_ifs with hc
        · exact absurd ⟨hc.1, C'.isFace_subset hc.2.2.2 Finset.subset_union_left⟩ hcond
        · rfl

private lemma sum_sum_link2ComplexW2
    (C' : WeightedSimplicialComplex V) (hdim' : 3 ≤ C'.dim) (u : C'.Face 1) :
    (∑ v : C'.Face 1, ∑ w : C'.Face 1, link2ComplexW2 C' u v w) =
      C'.weight u.1 / C'.weight ∅ := by
  simp_rw [sum_link2ComplexW2 C' hdim' u, ← Finset.sum_filter]
  rw [C'.weight_of_card_lt (by omega : u.1.card < C'.dim), Finset.sum_div]
  refine Finset.sum_bij (fun v _ ↦ u.1 ∪ v.1) (fun v hv ↦ ?_)
    (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_) (fun E hE ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨huv, hface⟩ := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint u.1 v.1 := disjoint_face_one huv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface, Finset.subset_union_left, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, u.2.2, v.2.2]
  · obtain ⟨huv₁, _⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨huv₂, _⟩ := (Finset.mem_filter.mp hv₂).2
    have hdisj₁ : Disjoint u.1 v₁.1 := disjoint_face_one huv₁
    have hdisj₂ : Disjoint u.1 v₂.1 := disjoint_face_one huv₂
    exact Subtype.ext (by
      rw [← Finset.union_sdiff_cancel_left hdisj₁,
        ← Finset.union_sdiff_cancel_left hdisj₂, hEq])
  · obtain ⟨hEface, huE, hEc⟩ := (Finset.mem_filter.mp hE).2
    have hcard1 : (E \ u.1).card = 1 := by rw [Finset.card_sdiff_of_subset huE, hEc, u.2.2]
    let v : C'.Face 1 := ⟨E \ u.1, C'.isFace_subset hEface Finset.sdiff_subset, hcard1⟩
    have huv : u ≠ v := fun h ↦ by
      have hmem : u.1 ⊆ E \ u.1 := (congrArg Subtype.val h).subset
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp u.2.2
      exact (Finset.mem_sdiff.mp (hmem (hx ▸ Finset.mem_singleton_self x))).2
        (hx ▸ Finset.mem_singleton_self x)
    have hunion : u.1 ∪ v.1 = E := Finset.union_sdiff_of_subset huE
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hunion ▸ hEface⟩, hunion⟩

private noncomputable def linkSimplicial2Complex
    (C' : WeightedSimplicialComplex V) (hdim' : 3 ≤ C'.dim) :
    WeightedSimplicial2Complex (C'.Face 1) where
  w₂ := link2ComplexW2 C'
  w₂_nonneg u v w := by
    dsimp only [link2ComplexW2]
    split_ifs with hc
    · exact div_nonneg (C'.weight_pos hc.2.2.2).le (C'.weight_pos C'.isFace_empty).le
    · exact le_rfl
  w₂_diag₁₂ u w := by simp [link2ComplexW2]
  w₂_diag₂₃ u v := by simp [link2ComplexW2]
  w₂_swap₁₂ u v w := by
    dsimp only [link2ComplexW2]
    have hiff : (u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ C'.IsFace (u.1 ∪ v.1 ∪ w.1)) ↔
        (v ≠ u ∧ u ≠ w ∧ v ≠ w ∧ C'.IsFace (v.1 ∪ u.1 ∪ w.1)) := by
      rw [Finset.union_comm u.1 v.1]; tauto
    split_ifs with h1 h2 h2
    · rw [Finset.union_comm u.1 v.1]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  w₂_swap₂₃ u v w := by
    dsimp only [link2ComplexW2]
    have hiff : (u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ C'.IsFace (u.1 ∪ v.1 ∪ w.1)) ↔
        (u ≠ w ∧ w ≠ v ∧ u ≠ v ∧ C'.IsFace (u.1 ∪ w.1 ∪ v.1)) := by
      rw [Finset.union_right_comm u.1 v.1 w.1]; tauto
    split_ifs with h1 h2 h2
    · rw [Finset.union_right_comm u.1 v.1 w.1]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  sum_w₂ := by
    simp_rw [sum_sum_link2ComplexW2 C' hdim', ← Finset.sum_div]
    have hsum_w1 : ∑ u : C'.Face 1, C'.weight u.1 = C'.weight ∅ := by
      rw [C'.weight_of_card_lt (by simp; omega : (∅ : Finset V).card < C'.dim)]
      refine Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun E hE ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2.1, Finset.empty_subset _, u.2.2⟩
      · obtain ⟨hEf, _, hEc⟩ := (Finset.mem_filter.mp hE).2
        exact ⟨⟨E, hEf, by simpa using hEc⟩, Finset.mem_univ _, rfl⟩
    rw [hsum_w1]
    exact div_self (C'.weight_pos C'.isFace_empty).ne'
  w₀_pos' u := by
    rw [sum_sum_link2ComplexW2 C' hdim' u]
    exact div_pos (C'.weight_pos u.2.1) (C'.weight_pos C'.isFace_empty)

private lemma linkSimplicial2Complex_w₁
    (C' : WeightedSimplicialComplex V) (hdim' : 3 ≤ C'.dim) (u v : C'.Face 1) :
    (linkSimplicial2Complex C' hdim').w₁ u v =
      if u ≠ v ∧ C'.IsFace (u.1 ∪ v.1) then C'.weight (u.1 ∪ v.1) / C'.weight ∅ else 0 :=
  sum_link2ComplexW2 C' hdim' u v

private lemma linkSimplicial2Complex_w₀
    (C' : WeightedSimplicialComplex V) (hdim' : 3 ≤ C'.dim) (u : C'.Face 1) :
    (linkSimplicial2Complex C' hdim').w₀ u = C'.weight u.1 / C'.weight ∅ := by
  rw [WeightedSimplicial2Complex.w₀_def]
  have h1 : (∑ v : C'.Face 1, (linkSimplicial2Complex C' hdim').w₁ u v) =
      ∑ v : C'.Face 1, ∑ w : C'.Face 1, link2ComplexW2 C' u v w :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [linkSimplicial2Complex_w₁ C' hdim' u v, ← sum_link2ComplexW2 C' hdim' u v]
  rw [h1, sum_sum_link2ComplexW2 C' hdim' u]

/-- Oppenheim's trickling down theorem (`\cref{thm:trickling-down}`, [Opp18]):
if `λ_2(G_T) ≤ γ < 1` for all `T ∈ C(k)` (`1 ≤ k ≤ d - 2`) and `λ_2(G_S) < 1` for some
`S ∈ C(k - 1)`, then `λ_2(G_S) ≤ γ / (1 - γ)`. -/
theorem tricklingDown_localWalk {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ C.dim)
    {γ : ℝ} (hγ : γ < 1)
    (hT : ∀ T : C.Face k,
      (C.link T.2.1 (by have := T.2.2; omega : T.1.card < C.dim)).localWalk.secondEigenvalue ≤ γ)
    {S : C.Face (k - 1)}
    (hS : (C.link S.2.1
      (by have := S.2.2; omega : S.1.card < C.dim)).localWalk.secondEigenvalue < 1) :
    (C.link S.2.1
      (by have := S.2.2; omega : S.1.card < C.dim)).localWalk.secondEigenvalue ≤ γ / (1 - γ) := by
  have hS' : S.1.card < C.dim := by have := S.2.2; omega
  let C' := C.link S.2.1 hS'
  have hdim' : 3 ≤ C'.dim := by change 3 ≤ C.dim - S.1.card; have := S.2.2; omega
  let W := C'.Face 1
  let X := linkSimplicial2Complex C' hdim'
  have hskel_eq : walkMatrix X.skeleton1 = C'.localWalk := by
    ext u v
    simp only [walkMatrix, Matrix.of_apply, X.skeleton1_w₁, X.skeleton1_w₀]
    dsimp only [X]
    rw [linkSimplicial2Complex_w₁ C' hdim' u v, linkSimplicial2Complex_w₀ C' hdim' u]
    by_cases huv : u = v
    · subst huv
      simp [C'.localWalk_apply_self (by omega : 2 ≤ C'.dim) u]
    · rw [C'.localWalk_apply_of_ne u v huv]
      split_ifs with h1 h2 h2
      · have hw0 : C'.weight ∅ ≠ 0 := (C'.weight_pos C'.isFace_empty).ne'
        field_simp [hw0]
      · exact absurd h1.2 h2
      · exact absurd ⟨huv, h2⟩ h1
      · simp
  have hlink : ∀ u : W, (X.linkGraph u).HasSpectralBound γ := fun u ↦ by
    have hdisj_Su := ((C.link_isFace_iff S.2.1 hS').mp u.2.1).1
    have hface_Su := ((C.link_isFace_iff S.2.1 hS').mp u.2.1).2
    let Tu : C.Face k := ⟨S.1 ∪ u.1, hface_Su, by
      rw [Finset.card_union_of_disjoint hdisj_Su.symm, S.2.2, u.2.2]; omega⟩
    have hTu' : Tu.1.card < C.dim := by have := Tu.2.2; omega
    let C_Tu := C.link Tu.2.1 hTu'
    have hdim_Tu : 2 ≤ C_Tu.dim := by change 2 ≤ C.dim - Tu.1.card; have := Tu.2.2; omega
    let e_u : C_Tu.Face 1 ≃ X.LinkVertex u :=
      { toFun := fun v ↦
          have hv1 := (C.link_isFace_iff Tu.2.1 hTu').mp v.2.1
          have hdisj_uv : Disjoint u.1 v.1 :=
            Finset.disjoint_of_subset_left Finset.subset_union_right hv1.1.symm
          have hdisj_S_uv : Disjoint (u.1 ∪ v.1) S.1 :=
            Finset.disjoint_union_left.mpr
              ⟨hdisj_Su, Finset.disjoint_of_subset_right Finset.subset_union_left hv1.1⟩
          have hface_C'v : C'.IsFace v.1 := (C.link_isFace_iff S.2.1 hS').mpr
            ⟨Finset.disjoint_of_subset_right Finset.subset_union_left hv1.1,
              C.isFace_subset hv1.2 (Finset.union_subset
                (Finset.subset_union_left.trans Finset.subset_union_left)
                Finset.subset_union_right)⟩
          let v' : W := ⟨v.1, hface_C'v, v.2.2⟩
          have huv' : u ≠ v' := fun h ↦ by
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp u.2.2
            exact (Finset.disjoint_left.mp hdisj_uv (hx ▸ Finset.mem_singleton_self x))
              ((congrArg Subtype.val h) ▸ hx ▸ Finset.mem_singleton_self x)
          have hface_uv' : C'.IsFace (u.1 ∪ v'.1) :=
            (C.link_isFace_iff S.2.1 hS').mpr
              ⟨hdisj_S_uv, by simpa [Tu, Finset.union_assoc] using hv1.2⟩
          ⟨v', by
            have hcond : u ≠ v' ∧ C'.IsFace (u.1 ∪ v'.1) := ⟨huv', hface_uv'⟩
            change 0 < (linkSimplicial2Complex C' hdim').w₁ u v'
            rw [linkSimplicial2Complex_w₁ C' hdim' u v', ite_eq_left_of_eq_true _ _ (eq_true hcond)]
            exact div_pos (C'.weight_pos hface_uv') (C'.weight_pos C'.isFace_empty)⟩
        invFun := fun v ↦
          have hv2 : u ≠ v.1 ∧ C'.IsFace (u.1 ∪ v.1.1) := by
            have h0 : 0 < (linkSimplicial2Complex C' hdim').w₁ u v.1 := v.2
            rw [linkSimplicial2Complex_w₁ C' hdim' u v.1] at h0
            split_ifs at h0 with hc
            · exact hc
            · exact absurd h0 (lt_irrefl 0)
          have hface_S_uv := (C.link_isFace_iff S.2.1 hS').mp hv2.2
          have hdisj_uv : Disjoint v.1.1 u.1 := disjoint_face_one hv2.1.symm
          ⟨v.1.1, (C.link_isFace_iff Tu.2.1 hTu').mpr
            ⟨Finset.disjoint_union_right.mpr
              ⟨Finset.disjoint_of_subset_left Finset.subset_union_right hface_S_uv.1, hdisj_uv⟩,
              by simpa [Tu, Finset.union_assoc] using hface_S_uv.2⟩, v.1.2.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    have hlink_mat : Matrix.reindex e_u e_u C_Tu.localWalk = walkMatrix (X.linkGraph u) := by
      ext v w
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, walkMatrix, Matrix.of_apply,
        WeightedSimplicial2Complex.linkGraph_w₁, WeightedSimplicial2Complex.linkGraph_w₀]
      dsimp only [X]
      rw [linkSimplicial2Complex_w₁ C' hdim' u v.1, linkSimplicial2Complex_w₀ C' hdim' u]
      have hvw_iff : (e_u.symm v ≠ e_u.symm w) ↔ (v ≠ w) := e_u.symm.injective.ne_iff
      by_cases hvw : v = w
      · subst hvw
        rw [C_Tu.localWalk_apply_self hdim_Tu (e_u.symm v)]
        simp [linkSimplicial2Complex]
      · have hne' : e_u.symm v ≠ e_u.symm w := hvw_iff.mpr hvw
        rw [C_Tu.localWalk_apply_of_ne (e_u.symm v) (e_u.symm w) hne']
        have hv_cond : u ≠ v.1 ∧ C'.IsFace (u.1 ∪ v.1.1) := by
          have h0 : 0 < (linkSimplicial2Complex C' hdim').w₁ u v.1 := v.2
          rw [linkSimplicial2Complex_w₁ C' hdim' u v.1] at h0
          split_ifs at h0 with hc
          · exact hc
          · exact absurd h0 (lt_irrefl 0)
        have hw_cond : u ≠ w.1 ∧ C'.IsFace (u.1 ∪ w.1.1) := by
          have h0 : 0 < (linkSimplicial2Complex C' hdim').w₁ u w.1 := w.2
          rw [linkSimplicial2Complex_w₁ C' hdim' u w.1] at h0
          split_ifs at h0 with hc
          · exact hc
          · exact absurd h0 (lt_irrefl 0)
        have hvw_val_ne : v.1 ≠ w.1 := fun h ↦ hvw (Subtype.ext h)
        have hface_iff : C_Tu.IsFace ((e_u.symm v).1 ∪ (e_u.symm w).1) ↔
            C'.IsFace (u.1 ∪ v.1.1 ∪ w.1.1) := by
          change (C.link Tu.2.1 hTu').IsFace ((e_u.symm v).1 ∪ (e_u.symm w).1) ↔
            (C.link S.2.1 hS').IsFace (u.1 ∪ v.1.1 ∪ w.1.1)
          rw [C.link_isFace_iff, C.link_isFace_iff]
          have h1 := (C.link_isFace_iff S.2.1 hS').mp hv_cond.2
          have h2 := (C.link_isFace_iff S.2.1 hS').mp hw_cond.2
          have hdisj_vu : Disjoint v.1.1 u.1 := disjoint_face_one hv_cond.1.symm
          have hdisj_wu : Disjoint w.1.1 u.1 := disjoint_face_one hw_cond.1.symm
          have hdisj_S_v : Disjoint v.1.1 S.1 :=
            Finset.disjoint_of_subset_left Finset.subset_union_right h1.1
          have hdisj_S_w : Disjoint w.1.1 S.1 :=
            Finset.disjoint_of_subset_left Finset.subset_union_right h2.1
          have hunion_eq : Tu.1 ∪ ((e_u.symm v).1 ∪ (e_u.symm w).1) =
              S.1 ∪ (u.1 ∪ v.1.1 ∪ w.1.1) := by
            change (S.1 ∪ u.1) ∪ (v.1.1 ∪ w.1.1) = S.1 ∪ (u.1 ∪ v.1.1 ∪ w.1.1)
            ext x; simp only [Finset.mem_union]; tauto
          rw [hunion_eq]
          refine ⟨fun ⟨_, hf⟩ ↦ ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hdisj_Su, hdisj_S_v⟩, hdisj_S_w⟩, hf⟩,
            fun ⟨_, hf⟩ ↦ ⟨Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_right.mpr ⟨hdisj_S_v, hdisj_vu⟩,
               Finset.disjoint_union_right.mpr ⟨hdisj_S_w, hdisj_wu⟩⟩, hf⟩⟩
        dsimp only [linkSimplicial2Complex, link2ComplexW2]
        split_ifs with h1 h2 h2
        · have hunion1 : Tu.1 ∪ (e_u.symm v).1 = S.1 ∪ (u.1 ∪ v.1.1) := by
            change (S.1 ∪ u.1) ∪ v.1.1 = S.1 ∪ (u.1 ∪ v.1.1)
            exact Finset.union_assoc _ _ _
          have hunion2 : Tu.1 ∪ ((e_u.symm v).1 ∪ (e_u.symm w).1) =
              S.1 ∪ (u.1 ∪ v.1.1 ∪ w.1.1) := by
            change (S.1 ∪ u.1) ∪ (v.1.1 ∪ w.1.1) = S.1 ∪ (u.1 ∪ v.1.1 ∪ w.1.1)
            ext x; simp only [Finset.mem_union]; tauto
          rw [C.link_weight_eq Tu.2.1 hTu' h1,
            C.link_weight_eq Tu.2.1 hTu' (e_u.symm v).2.1,
            C.link_weight_eq S.2.1 hS' h2.2.2.2,
            C.link_weight_eq S.2.1 hS' hv_cond.2,
            hunion1, hunion2]
          have hf1 : ((C.dim - Tu.1.card).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf2 : ((C.dim - S.1.card).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hwTu : C.weight Tu.1 ≠ 0 := (C.weight_pos Tu.2.1).ne'
          have hwS : C.weight S.1 ≠ 0 := (C.weight_pos S.2.1).ne'
          have hw0 : C'.weight ∅ ≠ 0 := (C'.weight_pos C'.isFace_empty).ne'
          have hwu : C'.weight u.1 ≠ 0 := (C'.weight_pos u.2.1).ne'
          have hw_uv : C.weight (S.1 ∪ (u.1 ∪ v.1.1)) ≠ 0 :=
            (C.weight_pos ((C.link_isFace_iff S.2.1 hS').mp hv_cond.2).2).ne'
          field_simp [hf1, hf2, hwTu, hwS, hw0, hwu, hw_uv]
        · exact absurd ⟨hv_cond.1, hvw_val_ne, hw_cond.1, hface_iff.mp h1⟩ h2
        · exact absurd (hface_iff.mpr h2.2.2.2) h1
        · simp
    rw [← secondEigenvalue_walkMatrix_le_iff_hasSpectralBound, ← hlink_mat,
      Matrix.secondEigenvalue_reindex]
    exact hT Tu
  have hconn : X.skeleton1.IsConnected := by
    rw [← secondEigenvalue_walkMatrix_lt_one_iff_isConnected, hskel_eq]
    exact hS
  have htd := X.hasSpectralBound_tricklingDown hconn hγ hlink
  rw [← secondEigenvalue_walkMatrix_le_iff_hasSpectralBound, hskel_eq] at htd
  exact htd

end TricklingDownLink

end WeightedSimplicialComplex

end Papers.arxiv_2012_14317
