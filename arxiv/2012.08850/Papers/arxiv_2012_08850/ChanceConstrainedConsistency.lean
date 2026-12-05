module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Cherukuri, Ashish R. Hota,
   "Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
   Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ashish Cherukuri and Ashish R. Hota,
"Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets", arXiv:2012.08850 (v1), https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08850.ChanceConstrained
public import Papers.arxiv_2012_08850.EmpiricalConvergence

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Set-Valued Regularity and Asymptotic Consistency of DRCCPs

This module formalizes Painlevé–Kuratowski set-valued continuity, the CCP regularity assumption,
and the asymptotic consistency theorem for data-driven distributionally robust
chance-constrained programs
and Hota, *Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets* (`arXiv:2012.08850v1`), proved under standard Lean axioms:

1. **Set-Valued Semicontinuity and CCP Regularity**: Painlevé–Kuratowski inner and outer
   semicontinuity (`Papers.arxiv_2012_08850.IsInnerSemicontinuousSetMap`,
   `Papers.arxiv_2012_08850.IsOuterSemicontinuousSetMap`,
   `Papers.arxiv_2012_08850.IsContinuousSetMap`), the two-branch regularity condition
   `Papers.arxiv_2012_08850.IsRegularCCP` over Euclidean uncertainty subspaces
   `Ξsub : Set (EuclideanSpace ℝ (Fin m))`, and boundary nullity under both branches
   (`Papers.arxiv_2012_08850.IsRegularCCP.measure_frontier_eq_zero`).
2. **Asymptotic Consistency of Data-Driven DRCCP**: almost-sure eventual conservative dominance
   `Papers.arxiv_2012_08850.prob_eventually_drccpProbFn_le_ccpProbFn`, Portmanteau convergence
   `Papers.arxiv_2012_08850.prob_tendsto_drccpProbFn`, and full asymptotic consistency of optimal
   values and optimizer accumulation points on Polish Borel metric spaces
   (`Papers.arxiv_2012_08850.asymptotic_consistency_drccp_of_null_frontier`), complete Euclidean
   uncertainty subspaces (`Papers.arxiv_2012_08850.asymptotic_consistency_drccp`), and compact
   localizations (`Papers.arxiv_2012_08850.asymptotic_consistency_drccp_compact`).

## Main declarations

* `Papers.arxiv_2012_08850.IsInnerSemicontinuousSetMap`,
  `Papers.arxiv_2012_08850.isInnerSemicontinuousSetMap_def`,
  `Papers.arxiv_2012_08850.isInnerSemicontinuousSetMap_iff`,
  `Papers.arxiv_2012_08850.IsOuterSemicontinuousSetMap`,
  `Papers.arxiv_2012_08850.isOuterSemicontinuousSetMap_def`,
  `Papers.arxiv_2012_08850.isOuterSemicontinuousSetMap_iff`,
  `Papers.arxiv_2012_08850.IsContinuousSetMap`,
  `Papers.arxiv_2012_08850.isContinuousSetMap_def`,
  `Papers.arxiv_2012_08850.isContinuousSetMap_iff`,
  `Papers.arxiv_2012_08850.isOuterSemicontinuousSetMap_sublevel_of_continuous`.
* `Papers.arxiv_2012_08850.frontier_sublevel_subset_zero_locus`.
* `Papers.arxiv_2012_08850.IsRegularCCP`,
  `Papers.arxiv_2012_08850.isRegularCCP_def`,
  `Papers.arxiv_2012_08850.isRegularCCP_iff`,
  `Papers.arxiv_2012_08850.IsRegularCCP.uniformContinuous_F`,
  `Papers.arxiv_2012_08850.IsRegularCCP.continuous_F`,
  `Papers.arxiv_2012_08850.IsRegularCCP.measure_frontier_eq_zero`.
* `Papers.arxiv_2012_08850.ae_eventually_drccpProbFn_le_ccpProbFn`,
  `Papers.arxiv_2012_08850.prob_eventually_drccpProbFn_le_ccpProbFn`,
  `Papers.arxiv_2012_08850.ae_tendsto_drccpProbFn`,
  `Papers.arxiv_2012_08850.prob_tendsto_drccpProbFn`,
  `Papers.arxiv_2012_08850.asymptotic_consistency_drccp_of_null_frontier`,
  `Papers.arxiv_2012_08850.asymptotic_consistency_drccp`,
  `Papers.arxiv_2012_08850.asymptotic_consistency_drccp_compact`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section IV:

* : `IsInnerSemicontinuousSetMap`, `IsOuterSemicontinuousSetMap`,
  `IsContinuousSetMap`, `isOuterSemicontinuousSetMap_sublevel_of_continuous`,
  `frontier_sublevel_subset_zero_locus`, `IsRegularCCP`, `IsRegularCCP.uniformContinuous_F`,
  `IsRegularCCP.continuous_F`, `IsRegularCCP.measure_frontier_eq_zero`.
* : `ae_eventually_drccpProbFn_le_ccpProbFn`,
  `prob_eventually_drccpProbFn_le_ccpProbFn`, `ae_tendsto_drccpProbFn`,
  `prob_tendsto_drccpProbFn`, `asymptotic_consistency_drccp_of_null_frontier`,
  `asymptotic_consistency_drccp`, `asymptotic_consistency_drccp_compact`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Set-Valued Semicontinuity and CCP Regularity -/

section SetValuedContinuity

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- Painlevé–Kuratowski **inner semicontinuity** (lower hemicontinuity) of `H : α → Set β` on
`X`. -/
def IsInnerSemicontinuousSetMap (X : Set α) (H : α → Set β) : Prop :=
  ∀ x ∈ X, ∀ y ∈ H x, ∀ U : Set β, U ∈ 𝓝 y → ∀ᶠ x' in 𝓝[X] x, (H x' ∩ U).Nonempty

/-- Definitional unfolding of `IsInnerSemicontinuousSetMap`. -/
theorem isInnerSemicontinuousSetMap_def (X : Set α) (H : α → Set β) :
    IsInnerSemicontinuousSetMap X H ↔
      ∀ x ∈ X, ∀ y ∈ H x, ∀ U : Set β, U ∈ 𝓝 y → ∀ᶠ x' in 𝓝[X] x, (H x' ∩ U).Nonempty := Iff.rfl

/-- Equivalence characterization of `IsInnerSemicontinuousSetMap`. -/
@[simp, grind =] theorem isInnerSemicontinuousSetMap_iff {X : Set α} {H : α → Set β} :
    IsInnerSemicontinuousSetMap X H ↔
      ∀ x ∈ X, ∀ y ∈ H x, ∀ U : Set β, U ∈ 𝓝 y → ∀ᶠ x' in 𝓝[X] x, (H x' ∩ U).Nonempty := Iff.rfl

/-- Sequential **outer semicontinuity** of `H : α → Set β` relative to `X : Set α`. -/
def IsOuterSemicontinuousSetMap (X : Set α) (H : α → Set β) : Prop :=
  ∀ (xSeq : ℕ → α) (ySeq : ℕ → β) (x : α) (y : β),
    (∀ k, xSeq k ∈ X) → (∀ k, ySeq k ∈ H (xSeq k)) → x ∈ X →
    Tendsto xSeq atTop (𝓝 x) → Tendsto ySeq atTop (𝓝 y) → y ∈ H x

/-- Definitional unfolding of `IsOuterSemicontinuousSetMap`. -/
theorem isOuterSemicontinuousSetMap_def (X : Set α) (H : α → Set β) :
    IsOuterSemicontinuousSetMap X H ↔
      ∀ (xSeq : ℕ → α) (ySeq : ℕ → β) (x : α) (y : β),
        (∀ k, xSeq k ∈ X) → (∀ k, ySeq k ∈ H (xSeq k)) → x ∈ X →
        Tendsto xSeq atTop (𝓝 x) → Tendsto ySeq atTop (𝓝 y) → y ∈ H x := Iff.rfl

/-- Equivalence characterization of `IsOuterSemicontinuousSetMap`. -/
@[simp, grind =] theorem isOuterSemicontinuousSetMap_iff {X : Set α} {H : α → Set β} :
    IsOuterSemicontinuousSetMap X H ↔
      ∀ (xSeq : ℕ → α) (ySeq : ℕ → β) (x : α) (y : β),
        (∀ k, xSeq k ∈ X) → (∀ k, ySeq k ∈ H (xSeq k)) → x ∈ X →
        Tendsto xSeq atTop (𝓝 x) → Tendsto ySeq atTop (𝓝 y) → y ∈ H x := Iff.rfl

/-- **Continuity** of a set-valued map `H : α → Set β` over `X`, combining inner and outer
semicontinuity. -/
def IsContinuousSetMap (X : Set α) (H : α → Set β) : Prop :=
  IsInnerSemicontinuousSetMap X H ∧ IsOuterSemicontinuousSetMap X H

/-- Definitional unfolding of `IsContinuousSetMap`. -/
theorem isContinuousSetMap_def (X : Set α) (H : α → Set β) :
    IsContinuousSetMap X H ↔
      IsInnerSemicontinuousSetMap X H ∧ IsOuterSemicontinuousSetMap X H := Iff.rfl

/-- Equivalence characterization of `IsContinuousSetMap`. -/
@[simp, grind =] theorem isContinuousSetMap_iff {X : Set α} {H : α → Set β} :
    IsContinuousSetMap X H ↔
      IsInnerSemicontinuousSetMap X H ∧ IsOuterSemicontinuousSetMap X H := Iff.rfl

/-- For jointly continuous `F : α × β → ℝ`, `x ↦ {y : β | F (x, y) ≤ 0}` is outer semicontinuous. -/
theorem isOuterSemicontinuousSetMap_sublevel_of_continuous (X : Set α) {F : α × β → ℝ}
    (hF : Continuous F) : IsOuterSemicontinuousSetMap X (fun x ↦ {y : β | F (x, y) ≤ 0}) :=
  fun _ _ x y _ hy_mem _ hx_lim hy_lim ↦
    le_of_tendsto ((hF.tendsto (x, y)).comp (hx_lim.prodMk_nhds hy_lim))
      (Eventually.of_forall hy_mem)

end SetValuedContinuity

/-- For continuous `g : Y → ℝ`, `frontier {y : Y | g y ≤ 0} ⊆ {y : Y | g y = 0}`. -/
theorem frontier_sublevel_subset_zero_locus {Y : Type*} [TopologicalSpace Y] {g : Y → ℝ}
    (hg : Continuous g) : frontier {y : Y | g y ≤ 0} ⊆ {y : Y | g y = 0} := by
  intro y hy
  have hcl : IsClosed {z : Y | g z ≤ 0} := isClosed_Iic.preimage hg
  have hop : IsOpen {z : Y | g z < 0} := isOpen_Iio.preimage hg
  have hsub : {z : Y | g z < 0} ⊆ {z : Y | g z ≤ 0} := fun _ (hz : g _ < 0) ↦ le_of_lt hz
  have hle : g y ≤ 0 := by have hy_cl := hy.1; rwa [hcl.closure_eq] at hy_cl
  have hge : 0 ≤ g y := by
    by_contra hlt; push Not at hlt; exact hy.2 (interior_maximal hsub hop hlt)
  exact le_antisymm hle hge

section RegularCCP

variable {n m : ℕ} {Ξsub : Set (EuclideanSpace ℝ (Fin m))}

/-- Regularity condition for chance-constrained programs over
`Ξsub : Set (EuclideanSpace ℝ (Fin m))`: `F` is uniformly continuous and either
`P {ξ | F(x, ξ) = 0} = 0` for all `x ∈ X`, or the sublevel multifunction
`H(x) = {ξ : Ξsub | F(x, ξ) ≤ 0}` has convex images in `ℝ^m`, is continuous on `X`, and satisfies
`P (frontier (H x)) = 0` for all `x ∈ X`. -/
def IsRegularCCP (X : Set (EuclideanSpace ℝ (Fin n))) (P : TauCeti.WassersteinSpace 1 Ξsub)
    (F : EuclideanSpace ℝ (Fin n) × Ξsub → ℝ) : Prop :=
  UniformContinuous F ∧
    ((∀ x ∈ X, ((P : ProbabilityMeasure Ξsub) : Measure Ξsub) {ξ : Ξsub | F (x, ξ) = 0} = 0) ∨
      ((∀ x ∈ X, Convex ℝ ((Subtype.val : Ξsub → EuclideanSpace ℝ (Fin m)) ''
          {ξ : Ξsub | F (x, ξ) ≤ 0})) ∧
        IsContinuousSetMap X (fun x ↦ {ξ : Ξsub | F (x, ξ) ≤ 0}) ∧
        ∀ x ∈ X, ((P : ProbabilityMeasure Ξsub) : Measure Ξsub)
          (frontier {ξ : Ξsub | F (x, ξ) ≤ 0}) = 0))

/-- Definitional unfolding of `IsRegularCCP`. -/
theorem isRegularCCP_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : TauCeti.WassersteinSpace 1 Ξsub) (F : EuclideanSpace ℝ (Fin n) × Ξsub → ℝ) :
    IsRegularCCP X P F ↔
      UniformContinuous F ∧
        ((∀ x ∈ X, ((P : ProbabilityMeasure Ξsub) : Measure Ξsub) {ξ | F (x, ξ) = 0} = 0) ∨
          ((∀ x ∈ X, Convex ℝ ((Subtype.val : Ξsub → EuclideanSpace ℝ (Fin m)) ''
              {ξ | F (x, ξ) ≤ 0})) ∧
            IsContinuousSetMap X (fun x ↦ {ξ | F (x, ξ) ≤ 0}) ∧
            ∀ x ∈ X, ((P : ProbabilityMeasure Ξsub) : Measure Ξsub)
              (frontier {ξ | F (x, ξ) ≤ 0}) = 0)) := Iff.rfl

/-- Equivalence characterization of `IsRegularCCP`. -/
@[simp, grind =] theorem isRegularCCP_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξsub} {F : EuclideanSpace ℝ (Fin n) × Ξsub → ℝ} :
    IsRegularCCP X P F ↔
      UniformContinuous F ∧
        ((∀ x ∈ X, ((P : ProbabilityMeasure Ξsub) : Measure Ξsub) {ξ | F (x, ξ) = 0} = 0) ∨
          ((∀ x ∈ X, Convex ℝ ((Subtype.val : Ξsub → EuclideanSpace ℝ (Fin m)) ''
              {ξ | F (x, ξ) ≤ 0})) ∧
            IsContinuousSetMap X (fun x ↦ {ξ | F (x, ξ) ≤ 0}) ∧
            ∀ x ∈ X, ((P : ProbabilityMeasure Ξsub) : Measure Ξsub)
              (frontier {ξ | F (x, ξ) ≤ 0}) = 0)) := Iff.rfl

/-- `IsRegularCCP X P F` implies uniform continuity of `F`. -/
theorem IsRegularCCP.uniformContinuous_F {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξsub} {F : EuclideanSpace ℝ (Fin n) × Ξsub → ℝ}
    (h : IsRegularCCP X P F) : UniformContinuous F := h.1

/-- `IsRegularCCP X P F` implies joint continuity of `F`. -/
theorem IsRegularCCP.continuous_F {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξsub} {F : EuclideanSpace ℝ (Fin n) × Ξsub → ℝ}
    (h : IsRegularCCP X P F) : Continuous F := h.1.continuous

/-- Under either branch of `IsRegularCCP X P F`, `P (frontier {ξ | F(x, ξ) ≤ 0}) = 0` on `X`. -/
theorem IsRegularCCP.measure_frontier_eq_zero {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξsub} {F : EuclideanSpace ℝ (Fin n) × Ξsub → ℝ}
    (h : IsRegularCCP X P F) :
    ∀ x ∈ X, ((P : ProbabilityMeasure Ξsub) : Measure Ξsub)
      (frontier {ξ : Ξsub | F (x, ξ) ≤ 0}) = 0 := by
  intro x hx; rcases h.2 with hzero | ⟨_, _, hbd⟩
  · have hF_x : Continuous fun ξ : Ξsub ↦ F (x, ξ) :=
      h.continuous_F.comp (continuous_const.prodMk continuous_id)
    exact measure_mono_null (frontier_sublevel_subset_zero_locus hF_x) (hzero x hx)
  · exact hbd x hx

end RegularCCP

/-! ### 2. Asymptotic Consistency of Distributionally Robust Chance-Constrained Programs -/

private lemma coe_sInf_eq_sInf_image {s : Set ℝ} (hs : s.Nonempty) (hbdd : BddBelow s) :
    ((sInf s : ℝ) : EReal) = sInf ((fun r : ℝ ↦ (r : EReal)) '' s) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨r, hr, rfl⟩; exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd hr)
  · have ⟨B, hB⟩ := hbdd
    have ⟨r₀, hr₀⟩ := hs
    set z : EReal := sInf ((fun r : ℝ ↦ (r : EReal)) '' s)
    have hz_ge : (B : EReal) ≤ z := by
      refine le_sInf ?_; rintro _ ⟨r, hr, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hB hr)
    have hz_bot : z ≠ ⊥ := fun h ↦ not_le_of_gt (EReal.bot_lt_coe B) (h ▸ hz_ge)
    have hz_top : z ≠ ⊤ := fun h ↦ not_le_of_gt (EReal.coe_lt_top r₀) (h ▸ sInf_le ⟨r₀, hr₀, rfl⟩)
    lift z to ℝ using ⟨hz_top, hz_bot⟩ with w hw
    exact EReal.coe_le_coe_iff.mpr
      (le_csInf hs fun r hr ↦ EReal.coe_le_coe_iff.mp (hw ▸ sInf_le ⟨r, hr, rfl⟩))

private lemma prob_eq_one_of_ae_inf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s) : μ s = 1 := by
  have hc : μ sᶜ = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
    _ = μ s := by rw [hc, add_zero]

private lemma tendsto_one_div_pnat : Tendsto (fun N : ℕ+ ↦ 1 / ((N : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hpnat : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
      ⟨⟨b + 1, Nat.succ_pos b⟩, fun N (hN : b + 1 ≤ (N : ℕ)) ↦ by omega⟩
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hpnat)

private lemma mem_closed_of_eventually_of_mapClusterPt {α γ : Type*} [TopologicalSpace γ]
    {l : Filter α} {s : Set γ} (hs : IsClosed s) {f : α → γ} (hf : ∀ᶠ a in l, f a ∈ s)
    {y : γ} (hy : MapClusterPt y l f) : y ∈ s := by
  rw [← hs.closure_eq, mem_closure_iff_nhds]; intro U hU
  exact Filter.nonempty_of_mem (hf := hy) (Filter.inter_mem_inf hU (Filter.mem_map.mpr hf))

private lemma eq_of_mapClusterPt_of_tendsto_comp {α γ δ : Type*} [TopologicalSpace γ]
    [TopologicalSpace δ] [T2Space δ] {l : Filter α} {f : α → γ} {g : γ → δ}
    (hg : Continuous g) {y : γ} (hy : MapClusterPt y l f) {d : δ}
    (hlim : Tendsto (fun a ↦ g (f a)) l (𝓝 d)) : g y = d := by
  have hmap_le : Filter.map g (𝓝 y ⊓ Filter.map f l) ≤ 𝓝 (g y) ⊓ 𝓝 d := by
    rw [le_inf_iff]
    refine ⟨(Filter.map_mono inf_le_left).trans (hg.tendsto y), ?_⟩
    calc Filter.map g (𝓝 y ⊓ Filter.map f l)
        ≤ Filter.map g (Filter.map f l) := Filter.map_mono inf_le_right
      _ = Filter.map (fun a ↦ g (f a)) l := Filter.map_map
      _ ≤ 𝓝 d := hlim
  exact eq_of_nhds_neBot (Filter.neBot_of_le (hf := Filter.map_neBot (hf := hy) (m := g)) hmap_le)

section PolishConsistency

variable {n : ℕ} {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ]

private lemma tendsto_drccpProbFn_of_eventually_mem_of_tendsto_sup_dist
    {P : TauCeti.WassersteinSpace 1 Ξ} {ω : ℕ → Ξ} {ε : ℕ+ → ℝ}
    (hmem : ∀ᶠ N : ℕ+ in atTop, P ∈ wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N))
    (hdist : Tendsto (fun N : ℕ+ ↦ sSup ((fun Q ↦ dist Q P) ''
      wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N))) atTop (𝓝 0))
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hfront : ((P : ProbabilityMeasure Ξ) : Measure Ξ) (frontier {ξ : Ξ | F (x, ξ) ≤ 0}) = 0) :
    Tendsto (fun N : ℕ+ ↦ drccpProbFn N (samplePrefix N ω) (ε N) F x)
      atTop (𝓝 (ccpProbFn P F x)) := by
  let S : ℕ+ → Set (TauCeti.WassersteinSpace 1 Ξ) := fun N ↦
    wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N)
  let E : Set Ξ := {ξ : Ξ | F (x, ξ) ≤ 0}
  have hex_Q : ∀ N : ℕ+, ∃ Q : TauCeti.WassersteinSpace 1 Ξ, P ∈ S N → Q ∈ S N ∧
      ((Q : ProbabilityMeasure Ξ) : Measure Ξ).real E <
        drccpProbFn N (samplePrefix N ω) (ε N) F x + 1 / ((N : ℕ) : ℝ) := fun N ↦ by
    by_cases hPN : P ∈ S N
    · have hlt : drccpProbFn N (samplePrefix N ω) (ε N) F x <
          drccpProbFn N (samplePrefix N ω) (ε N) F x + 1 / ((N : ℕ) : ℝ) := by
        linarith [show (0 : ℝ) < 1 / ((N : ℕ) : ℝ) by positivity]
      rw [drccpProbFn_apply] at hlt
      obtain ⟨_, ⟨Q, hQS, rfl⟩, hQ_lt⟩ :=
        exists_lt_of_csInf_lt ((Set.nonempty_of_mem hPN).image _) hlt
      rw [← drccpProbFn_apply] at hQ_lt; exact ⟨Q, fun _ ↦ ⟨hQS, hQ_lt⟩⟩
    · exact ⟨P, fun h ↦ False.elim (hPN h)⟩
  choose Q hQ using hex_Q
  have hQ_dist : Tendsto (fun N : ℕ+ ↦ dist (Q N) P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdist
      (Eventually.of_forall fun _ ↦ dist_nonneg) (hmem.mono fun N hPN ↦ le_csSup
        (bddAbove_dist_wassersteinAmbiguityBall1 P N (samplePrefix N ω) (ε N))
        ⟨Q N, (hQ N hPN).1, rfl⟩)
  have hQ_weak : Tendsto (fun N : ℕ+ ↦ (Q N : ProbabilityMeasure Ξ)) atTop
      (𝓝 (P : ProbabilityMeasure Ξ)) :=
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto P).comp
      (tendsto_iff_dist_tendsto_zero.mpr hQ_dist)
  have hQ_real : Tendsto (fun N : ℕ+ ↦ ((Q N : ProbabilityMeasure Ξ) : Measure Ξ).real E) atTop
      (𝓝 (ccpProbFn P F x)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ E)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ_weak hfront)
  have hlow_lim : Tendsto
      (fun N : ℕ+ ↦ ((Q N : ProbabilityMeasure Ξ) : Measure Ξ).real E - 1 / ((N : ℕ) : ℝ))
      atTop (𝓝 (ccpProbFn P F x)) := by simpa only [sub_zero] using hQ_real.sub tendsto_one_div_pnat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    (hmem.mono fun N hPN ↦ by linarith [(hQ N hPN).2])
    (hmem.mono fun N hPN ↦ drccpProbFn_le_of_mem hPN F x)

/-- Under `IsFiniteSampleGuarantee P β ε`, almost surely `drccpProbFn ≤ ccpProbFn` eventually for
all `x` simultaneously. -/
theorem ae_eventually_drccpProbFn_le_ccpProbFn {P : TauCeti.WassersteinSpace 1 Ξ}
    {β ε : ℕ+ → ℝ} (hfs : IsFiniteSampleGuarantee P β ε) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)),
      ∀ᶠ N : ℕ+ in atTop, ∀ x : EuclideanSpace ℝ (Fin n),
        drccpProbFn N (samplePrefix N ω) (ε N) F x ≤ ccpProbFn P F x := by
  filter_upwards [ae_eventually_mem_wassersteinAmbiguityBall1 hfs] with ω hω
  exact hω.mono fun N hPN x ↦ drccpProbFn_le_of_mem hPN F x

/-- Probability-`1` conservative bound
`drccpProbFn N (samplePrefix N ω) (ε N) F x ≤ ccpProbFn P F x` for all sufficiently large `N`. -/
theorem prob_eventually_drccpProbFn_le_ccpProbFn {P : TauCeti.WassersteinSpace 1 Ξ}
    {β ε : ℕ+ → ℝ} (hfs : IsFiniteSampleGuarantee P β ε)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ | ∀ᶠ N : ℕ+ in atTop,
        drccpProbFn N (samplePrefix N ω) (ε N) F x ≤ ccpProbFn P F x} = 1 := by
  refine prob_eq_one_of_ae_inf ?_
  filter_upwards [ae_eventually_drccpProbFn_le_ccpProbFn hfs F] with ω hω
  exact hω.mono fun N hN ↦ hN x

/-- Almost-sure Portmanteau convergence of `drccpProbFn` at any `x` with null sublevel frontier. -/
theorem ae_tendsto_drccpProbFn {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ}
    (hfs : IsFiniteSampleGuarantee P β ε) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hfront : ((P : ProbabilityMeasure Ξ) : Measure Ξ) (frontier {ξ : Ξ | F (x, ξ) ≤ 0}) = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ)),
      Tendsto (fun N : ℕ+ ↦ drccpProbFn N (samplePrefix N ω) (ε N) F x)
        atTop (𝓝 (ccpProbFn P F x)) := by
  filter_upwards [ae_eventually_mem_wassersteinAmbiguityBall1 hfs,
    ae_tendsto_sup_dist_wassersteinAmbiguityBall1 hfs] with ω hmem hdist
  exact tendsto_drccpProbFn_of_eventually_mem_of_tendsto_sup_dist hmem hdist hfront

/-- Probability-`1` Portmanteau convergence of `drccpProbFn` at any `x` with null sublevel
frontier. -/
theorem prob_tendsto_drccpProbFn {P : TauCeti.WassersteinSpace 1 Ξ} {β ε : ℕ+ → ℝ}
    (hfs : IsFiniteSampleGuarantee P β ε) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hfront : ((P : ProbabilityMeasure Ξ) : Measure Ξ) (frontier {ξ : Ξ | F (x, ξ) ≤ 0}) = 0) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ | Tendsto (fun N : ℕ+ ↦ drccpProbFn N (samplePrefix N ω) (ε N) F x)
        atTop (𝓝 (ccpProbFn P F x))} = 1 :=
  prob_eq_one_of_ae_inf (ae_tendsto_drccpProbFn hfs hfront)

private lemma consistency_drccp_pathwise
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X)
    {c : EuclideanSpace ℝ (Fin n)} {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF_cont : Continuous F)
    (hfront : ∀ x ∈ X, ((P : ProbabilityMeasure Ξ) : Measure Ξ)
      (frontier {ξ : Ξ | F (x, ξ) ≤ 0}) = 0)
    (hxStar : ∃ xStar ∈ ccpOptimizers X c P α F,
      xStar ∈ closure {x ∈ X | 1 - α < ccpProbFn P F x}) {ω : ℕ → Ξ} {ε : ℕ+ → ℝ}
    (hmem : ∀ᶠ N : ℕ+ in atTop, P ∈ wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N))
    (hdist : Tendsto (fun N : ℕ+ ↦ sSup ((fun Q ↦ dist Q P) ''
      wassersteinAmbiguityBall1 N (samplePrefix N ω) (ε N))) atTop (𝓝 0)) :
    (∀ᶠ N : ℕ+ in atTop, (drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty ∧
      ccpOptimalValue X c P α F ≤ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F ∧
      ccpOptimalValueReal X c P α F ≤ drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F) ∧
    Tendsto (fun N : ℕ+ ↦ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
      atTop (𝓝 (ccpOptimalValue X c P α F)) ∧
    Tendsto (fun N : ℕ+ ↦ drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
      atTop (𝓝 (ccpOptimalValueReal X c P α F)) ∧
    ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin n),
      (∀ᶠ N : ℕ+ in atTop, xSeq N ∈ drccpOptimizers X c N (samplePrefix N ω) (ε N) α F) →
      ∀ xBar : EuclideanSpace ℝ (Fin n),
        MapClusterPt xBar atTop xSeq → xBar ∈ ccpOptimizers X c P α F := by
  obtain ⟨xStar, hxStar_opt, hxStar_cl⟩ := hxStar
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hxStar_cl
  have hJ_real := ccpOptimalValueReal_eq_of_mem_ccpOptimizers hxStar_opt
  have hJ_ereal := ccpOptimalValue_eq_coe_of_mem_ccpOptimizers hxStar_opt
  have hF_ccp_closed := isClosed_ccpFeasibleSet hX_closed P α hF_cont
  have hu_feas : ∀ k : ℕ, ∀ᶠ N : ℕ+ in atTop,
      u k ∈ drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F := fun k ↦
    ((tendsto_drccpProbFn_of_eventually_mem_of_tendsto_sup_dist hmem hdist
      (hfront (u k) (hu_mem k).1)).eventually (eventually_gt_nhds (hu_mem k).2)).mono
      fun N hN ↦ ⟨(hu_mem k).1, hN.le⟩
  have hsub_ev : ∀ᶠ N : ℕ+ in atTop,
      drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F ⊆ ccpFeasibleSet X P α F :=
    hmem.mono fun N hPN ↦ drccpFeasibleSet_subset_ccpFeasibleSet_of_mem hPN α F
  have hbdd_of_sub : ∀ {N : ℕ+},
      drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F ⊆ ccpFeasibleSet X P α F →
      BddBelow ((fun y ↦ inner ℝ c y) '' drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F) :=
    fun hsub ↦ by
      refine ⟨inner ℝ c xStar, ?_⟩; rintro _ ⟨y, hy, rfl⟩; exact hxStar_opt.2 y (hsub hy)
  have hpart1 : ∀ᶠ N : ℕ+ in atTop, (drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty ∧
      ccpOptimalValue X c P α F ≤ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F ∧
      ccpOptimalValueReal X c P α F ≤ drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F := by
    refine ((hu_feas 0).and hsub_ev).mono fun N ⟨hu0, hsub⟩ ↦
      ⟨⟨u 0, hu0⟩, sInf_le_sInf (Set.image_mono hsub), ?_⟩
    rw [hJ_real, drccpOptimalValueReal_apply]
    refine le_csInf ⟨_, u 0, hu0, rfl⟩ ?_; rintro _ ⟨y, hy, rfl⟩; exact hxStar_opt.2 y (hsub hy)
  have hcont_obj : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y :=
    continuous_const.inner continuous_id
  have hlim_real : Tendsto
      (fun N : ℕ+ ↦ drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
      atTop (𝓝 (ccpOptimalValueReal X c P α F)) := by
    rw [hJ_real, Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨k, hk⟩ := (((hcont_obj.tendsto xStar).comp hu_lim).eventually
      (eventually_lt_nhds (lt_add_of_pos_right _ hδ))).exists
    change inner ℝ c (u k) < inner ℝ c xStar + δ at hk
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hu_feas k).and (hsub_ev.and hpart1))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨huk_N, hsub_N, _, _, hlow_N⟩ := hN₀ N hN
    rw [hJ_real] at hlow_N
    have hup_N : drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F ≤ inner ℝ c (u k) :=
      csInf_le (hbdd_of_sub hsub_N) ⟨u k, huk_N, rfl⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hlim_ereal : Tendsto
      (fun N : ℕ+ ↦ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
      atTop (𝓝 (ccpOptimalValue X c P α F)) := by
    rw [hJ_ereal, ← hJ_real]
    refine ((continuous_coe_real_ereal.tendsto _).comp hlim_real).congr'
      (((hu_feas 0).and hsub_ev).mono fun N ⟨hu0, hsub⟩ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [drccpOptimalValueReal_apply,
      coe_sInf_eq_sInf_image ((Set.nonempty_of_mem hu0).image _) (hbdd_of_sub hsub),
      ← Set.image_comp]
    rfl
  refine ⟨hpart1, hlim_ereal, hlim_real, fun xSeq hxSeq xBar hxBar ↦ ?_⟩
  have hxBar_feas : xBar ∈ ccpFeasibleSet X P α F :=
    mem_closed_of_eventually_of_mapClusterPt hF_ccp_closed
      ((hxSeq.and hsub_ev).mono fun N ⟨hxN, hsub⟩ ↦ hsub hxN.1) hxBar
  have hxBar_val : inner ℝ c xBar = ccpOptimalValueReal X c P α F :=
    eq_of_mapClusterPt_of_tendsto_comp hcont_obj hxBar (hlim_real.congr'
      (hxSeq.mono fun N hxN ↦ drccpOptimalValueReal_eq_of_mem_drccpOptimizers hxN))
  rw [hJ_real] at hxBar_val
  exact ⟨hxBar_feas, fun y hy ↦ hxBar_val.trans_le (hxStar_opt.2 y hy)⟩

/-- **Asymptotic consistency of DRCCP on Polish Borel metric spaces**: if `X` is closed, `F` is
jointly continuous, `P (frontier {ξ | F (x, ξ) ≤ 0}) = 0` for all `x ∈ X`,
`IsFiniteSampleGuarantee P β ε` holds, and there exists `xStar ∈ ccpOptimizers X c P α F` in
`closure {x ∈ X | 1 - α < ccpProbFn P F x}`, then `P^⊗∞`-almost surely the DRCCP is eventually
feasible, its optimal value converges to the CCP optimal value from above in both `EReal` and `ℝ`,
and every accumulation point of any sequence of DRCCP optimizers is a CCP optimizer. -/
theorem asymptotic_consistency_drccp_of_null_frontier
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X)
    {c : EuclideanSpace ℝ (Fin n)} {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF_cont : Continuous F)
    (hfront : ∀ x ∈ X, ((P : ProbabilityMeasure Ξ) : Measure Ξ)
      (frontier {ξ : Ξ | F (x, ξ) ≤ 0}) = 0)
    {β ε : ℕ+ → ℝ} (hfs : IsFiniteSampleGuarantee P β ε)
    (hxStar : ∃ xStar ∈ ccpOptimizers X c P α F,
      xStar ∈ closure {x ∈ X | 1 - α < ccpProbFn P F x}) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ))
      {ω : ℕ → Ξ |
        (∀ᶠ N : ℕ+ in atTop, (drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty ∧
          ccpOptimalValue X c P α F ≤ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F ∧
          ccpOptimalValueReal X c P α F ≤
            drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F) ∧
        Tendsto (fun N : ℕ+ ↦ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (ccpOptimalValue X c P α F)) ∧
        Tendsto (fun N : ℕ+ ↦ drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (ccpOptimalValueReal X c P α F)) ∧
        ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin n),
          (∀ᶠ N : ℕ+ in atTop, xSeq N ∈ drccpOptimizers X c N (samplePrefix N ω) (ε N) α F) →
          ∀ xBar : EuclideanSpace ℝ (Fin n),
            MapClusterPt xBar atTop xSeq → xBar ∈ ccpOptimizers X c P α F} = 1 := by
  refine prob_eq_one_of_ae_inf ?_
  filter_upwards [ae_eventually_mem_wassersteinAmbiguityBall1 hfs,
    ae_tendsto_sup_dist_wassersteinAmbiguityBall1 hfs] with ω hmem hdist
  exact consistency_drccp_pathwise hX_closed hF_cont hfront hxStar hmem hdist

end PolishConsistency

section EuclideanConsistency

variable {n m : ℕ} {Ξsub : Set (EuclideanSpace ℝ (Fin m))} [CompleteSpace Ξsub]

/-- **Asymptotic consistency of the Wasserstein DRCCP** over a complete Euclidean uncertainty
subspace `Ξsub : Set (EuclideanSpace ℝ (Fin m))` under `IsRegularCCP X P F` and
`IsFiniteSampleGuarantee P β ε`. -/
theorem asymptotic_consistency_drccp
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X)
    {c : EuclideanSpace ℝ (Fin n)} {P : TauCeti.WassersteinSpace 1 Ξsub} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξsub → ℝ} (hreg : IsRegularCCP X P F)
    {β ε : ℕ+ → ℝ} (hfs : IsFiniteSampleGuarantee P β ε)
    (hxStar : ∃ xStar ∈ ccpOptimizers X c P α F,
      xStar ∈ closure {x ∈ X | 1 - α < ccpProbFn P F x}) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξsub) : Measure Ξsub))
      {ω : ℕ → Ξsub |
        (∀ᶠ N : ℕ+ in atTop, (drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty ∧
          ccpOptimalValue X c P α F ≤ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F ∧
          ccpOptimalValueReal X c P α F ≤
            drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F) ∧
        Tendsto (fun N : ℕ+ ↦ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (ccpOptimalValue X c P α F)) ∧
        Tendsto (fun N : ℕ+ ↦ drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (ccpOptimalValueReal X c P α F)) ∧
        ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin n),
          (∀ᶠ N : ℕ+ in atTop, xSeq N ∈ drccpOptimizers X c N (samplePrefix N ω) (ε N) α F) →
          ∀ xBar : EuclideanSpace ℝ (Fin n),
            MapClusterPt xBar atTop xSeq → xBar ∈ ccpOptimizers X c P α F} = 1 :=
  asymptotic_consistency_drccp_of_null_frontier hX_closed hreg.continuous_F
    hreg.measure_frontier_eq_zero hfs hxStar

/-- Compact-localization corollary for DRCCP consistency: when DRCCP optimizers eventually remain
in a compact set `Y`, every such sequence admits an accumulation point in
`ccpOptimizers X c P α F ∩ Y`, and all its accumulation points lie in
`ccpOptimizers X c P α F ∩ Y`, with `P^⊗∞`-probability `1`. -/
theorem asymptotic_consistency_drccp_compact
    {X Y : Set (EuclideanSpace ℝ (Fin n))} (hX_closed : IsClosed X) (hY_compact : IsCompact Y)
    {c : EuclideanSpace ℝ (Fin n)} {P : TauCeti.WassersteinSpace 1 Ξsub} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξsub → ℝ} (hreg : IsRegularCCP X P F)
    {β ε : ℕ+ → ℝ} (hfs : IsFiniteSampleGuarantee P β ε)
    (hxStar : ∃ xStar ∈ ccpOptimizers X c P α F,
      xStar ∈ closure {x ∈ X | 1 - α < ccpProbFn P F x}) :
    (Measure.infinitePi fun _ : ℕ ↦ ((P : ProbabilityMeasure Ξsub) : Measure Ξsub))
      {ω : ℕ → Ξsub |
        (∀ᶠ N : ℕ+ in atTop, (drccpFeasibleSet X N (samplePrefix N ω) (ε N) α F).Nonempty ∧
          ccpOptimalValue X c P α F ≤ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F ∧
          ccpOptimalValueReal X c P α F ≤
            drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F) ∧
        Tendsto (fun N : ℕ+ ↦ drccpOptimalValue X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (ccpOptimalValue X c P α F)) ∧
        Tendsto (fun N : ℕ+ ↦ drccpOptimalValueReal X c N (samplePrefix N ω) (ε N) α F)
          atTop (𝓝 (ccpOptimalValueReal X c P α F)) ∧
        ∀ xSeq : ℕ+ → EuclideanSpace ℝ (Fin n),
          (∀ᶠ N : ℕ+ in atTop, xSeq N ∈ drccpOptimizers X c N (samplePrefix N ω) (ε N) α F ∩ Y) →
          (∃ xBar ∈ ccpOptimizers X c P α F ∩ Y, MapClusterPt xBar atTop xSeq) ∧
            ∀ xBar : EuclideanSpace ℝ (Fin n),
              MapClusterPt xBar atTop xSeq → xBar ∈ ccpOptimizers X c P α F ∩ Y} = 1 := by
  refine prob_eq_one_of_ae_inf ?_
  filter_upwards [ae_eventually_mem_wassersteinAmbiguityBall1 hfs,
    ae_tendsto_sup_dist_wassersteinAmbiguityBall1 hfs] with ω hmem hdist
  obtain ⟨h1, h2, h3, h4⟩ := consistency_drccp_pathwise hX_closed hreg.continuous_F
    hreg.measure_frontier_eq_zero hxStar hmem hdist
  refine ⟨h1, h2, h3, fun xSeq hxSeq ↦ ?_⟩
  have hxY : ∀ᶠ N : ℕ+ in atTop, xSeq N ∈ Y := hxSeq.mono fun _ h ↦ h.2
  have hxOpt : ∀ᶠ N : ℕ+ in atTop,
      xSeq N ∈ drccpOptimizers X c N (samplePrefix N ω) (ε N) α F := hxSeq.mono fun _ h ↦ h.1
  obtain ⟨xBar, hxBar_Y, hxBar_cl⟩ :=
    hY_compact (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hxY))
  refine ⟨⟨xBar, ⟨h4 xSeq hxOpt xBar hxBar_cl, hxBar_Y⟩, hxBar_cl⟩, fun z hz ↦ ?_⟩
  exact ⟨h4 xSeq hxOpt z hz, mem_closed_of_eventually_of_mapClusterPt hY_compact.isClosed hxY hz⟩

end EuclideanConsistency

end Papers.arxiv_2012_08850
