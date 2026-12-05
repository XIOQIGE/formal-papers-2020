module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02522.Defs

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Properties of Composite Objectives, Weighted Proximal Maps, and Line Search

Foundational properties of `Γ₀` regularizers (`IsGammaZero`), local `L`-smoothness
(`IsLocallyLSmoothAt`), composite solution sets and optimality gaps, `weightedProx`, and the
algorithmic predicates `SatisfiesArmijo`, `SatisfiesMultiplicativeInexact`, and
`IsBacktrackingStep`.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

section GammaZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `Γ₀` functional is proper (`TauCeti.IsProper`). -/
theorem IsGammaZero.isProper {ψ : E → EReal} (h : IsGammaZero ψ) : TauCeti.IsProper ψ :=
  TauCeti.InGamma0.isProper h

/-- A `Γ₀` functional is a proper potential (`VariationalAnalysis.IsProperPotential`). -/
theorem IsGammaZero.isProperPotential {ψ : E → EReal} (h : IsGammaZero ψ) :
    VariationalAnalysis.IsProperPotential ψ :=
  VariationalAnalysis.isProperPotential_iff.mpr
    (TauCeti.isProper_iff.mp (TauCeti.InGamma0.isProper h))

/-- A `Γ₀` functional has a convex epigraph. -/
theorem IsGammaZero.convex_epigraph {ψ : E → EReal} (h : IsGammaZero ψ) :
    Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} :=
  TauCeti.InGamma0.convex_epigraph h

/-- A `Γ₀` functional is lower semicontinuous. -/
theorem IsGammaZero.lowerSemicontinuous {ψ : E → EReal} (h : IsGammaZero ψ) :
    LowerSemicontinuous ψ :=
  TauCeti.InGamma0.lowerSemicontinuous h

/-- A `Γ₀` functional never takes the value `⊥`. -/
theorem IsGammaZero.ne_bot {ψ : E → EReal} (h : IsGammaZero ψ) (x : E) : ψ x ≠ ⊥ :=
  h.isProper.ne_bot x

/-- The real-valued restriction `(ψ ·).toReal` of a `Γ₀` functional is convex on its effective
domain `{x | ψ x ≠ ⊤}`. -/
theorem IsGammaZero.convexOn_toReal {ψ : E → EReal} (h : IsGammaZero ψ) :
    ConvexOn ℝ {x | ψ x ≠ ⊤} (fun x ↦ (ψ x).toReal) :=
  TauCeti.convexOn_toReal h.convex_epigraph h.ne_bot

/-- Rockafellar's maximal monotonicity of the convex subdifferential of a `Γ₀` functional on a
real Hilbert space. -/
theorem IsGammaZero.isMaximalMonotone_subdifferential [CompleteSpace E] {ψ : E → EReal}
    (h : IsGammaZero ψ) :
    MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ E) ψ) :=
  MonotoneOperator.isMaximalMonotone_subdifferential
    h.isProperPotential h.convex_epigraph h.lowerSemicontinuous

end GammaZero

section LocalSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The smoothness constant `L` in `IsLocallyLSmoothAt` is strictly positive. -/
theorem IsLocallyLSmoothAt.pos {L : ℝ} {f : E → ℝ} {grad : E → E} {xStar : E}
    (h : IsLocallyLSmoothAt L f grad xStar) : 0 < L :=
  (isLocallyLSmoothAt_iff.mp h).1

/-- Local `L`-smoothness at `xStar` implies Fréchet differentiability with gradient `grad xStar`
at `xStar`. -/
theorem IsLocallyLSmoothAt.hasFDerivAt_self {L : ℝ} {f : E → ℝ} {grad : E → E} {xStar : E}
    (h : IsLocallyLSmoothAt L f grad xStar) :
    HasFDerivAt f (innerSL ℝ (grad xStar)) xStar := by
  rcases (isLocallyLSmoothAt_iff.mp h).2 with ⟨U, hU, hderiv, _⟩
  exact hderiv xStar (mem_of_mem_nhds hU)

/-- Local `L`-smoothness at `xStar` implies continuity of `grad` at `xStar`. -/
theorem IsLocallyLSmoothAt.continuousAt_grad {L : ℝ} {f : E → ℝ} {grad : E → E} {xStar : E}
    (h : IsLocallyLSmoothAt L f grad xStar) : ContinuousAt grad xStar := by
  rcases isLocallyLSmoothAt_iff.mp h with ⟨hL, U, hU, _, hlip⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hrU⟩
  refine ⟨min r (ε / L), lt_min hr (div_pos hε hL), fun x hx ↦ ?_⟩
  have hxU : x ∈ U := hrU (lt_of_lt_of_le hx (min_le_left _ _))
  have hxStarU : xStar ∈ U := hrU (Metric.mem_ball_self hr)
  have hdist : dist x xStar < ε / L := lt_of_lt_of_le hx (min_le_right _ _)
  calc dist (grad x) (grad xStar)
      = ‖grad x - grad xStar‖ := dist_eq_norm _ _
    _ ≤ L * ‖x - xStar‖ := hlip x hxU xStar hxStarU
    _ = L * dist x xStar := by rw [dist_eq_norm]
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Local `L`-smoothness at `xStar` implies continuity of `f` at `xStar`. -/
theorem IsLocallyLSmoothAt.continuousAt_fun {L : ℝ} {f : E → ℝ} {grad : E → E} {xStar : E}
    (h : IsLocallyLSmoothAt L f grad xStar) : ContinuousAt f xStar :=
  h.hasFDerivAt_self.continuousAt

/-- Global `L`-smoothness (`TauCeti.HasLipschitzGrad`) with `0 < L` implies local `L`-smoothness
at every point. -/
theorem isLocallyLSmoothAt_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} {grad : E → E}
    (h : TauCeti.HasLipschitzGrad L f grad) (hL : 0 < L) (xStar : E) :
    IsLocallyLSmoothAt L f grad xStar :=
  isLocallyLSmoothAt_iff.mpr
    ⟨hL, Set.univ, Filter.univ_mem, fun x _ ↦ h.hasFDerivAt x, fun x _ y _ ↦ h.lipschitz x y⟩

end LocalSmoothness

section CompositeProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper: adding a continuous real-valued function to a lower-semicontinuous `EReal` function
that avoids `⊥` yields a lower-semicontinuous `EReal` function. -/
private lemma lowerSemicontinuous_coe_add {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    {φ : X → EReal} (hg : Continuous g) (hφ : LowerSemicontinuous φ)
    (hbot : ∀ x, φ x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ (g x : EReal) + φ x) := by
  intro x₀ c hc
  dsimp only at hc
  induction c with
  | bot =>
    refine Filter.Eventually.of_forall fun x ↦ ?_
    exact bot_lt_iff_ne_bot.mpr (fun h ↦
      (EReal.add_eq_bot_iff.mp h).elim (EReal.coe_ne_bot _) (hbot x))
  | top => exact (not_top_lt hc).elim
  | coe r =>
    have hlt_sub : ((r - g x₀ : ℝ) : EReal) < φ x₀ := by
      rcases eq_or_ne (φ x₀) ⊤ with htop | htop
      · rw [htop]; exact EReal.coe_lt_top _
      · set s := (φ x₀).toReal
        have hcoe : φ x₀ = (s : EReal) := (EReal.coe_toReal htop (hbot x₀)).symm
        rw [hcoe, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hc
        rw [hcoe, EReal.coe_lt_coe_iff]
        linarith
    obtain ⟨ε, hε, hlt_eps⟩ : ∃ ε : ℝ, 0 < ε ∧ ((r - g x₀ + ε : ℝ) : EReal) < φ x₀ := by
      rcases eq_or_ne (φ x₀) ⊤ with htop | htop
      · exact ⟨1, zero_lt_one, by rw [htop]; exact EReal.coe_lt_top _⟩
      · set s := (φ x₀).toReal
        have hcoe : φ x₀ = (s : EReal) := (EReal.coe_toReal htop (hbot x₀)).symm
        rw [hcoe, EReal.coe_lt_coe_iff] at hlt_sub
        refine ⟨(s - (r - g x₀)) / 2, by linarith, ?_⟩
        rw [hcoe, EReal.coe_lt_coe_iff]
        linarith
    have h1 : ∀ᶠ x in 𝓝 x₀, ((r - g x₀ + ε : ℝ) : EReal) < φ x := hφ x₀ _ hlt_eps
    have h2 : ∀ᶠ x in 𝓝 x₀, g x₀ - ε < g x :=
      hg.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [h1, h2] with x hx1 hx2
    rcases eq_or_ne (φ x) ⊤ with htop | htop
    · rw [htop, EReal.coe_add_top]; exact EReal.coe_lt_top _
    · set sx := (φ x).toReal
      have hcoe : φ x = (sx : EReal) := (EReal.coe_toReal htop (hbot x)).symm
      rw [hcoe, EReal.coe_lt_coe_iff] at hx1
      rw [hcoe, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff]
      linarith

/-- Any minimizer of the composite objective lies in the effective domain of `ψ`. -/
theorem ne_top_of_mem_solutionSet {f : E → ℝ} {ψ : E → EReal} (hψ : IsGammaZero ψ) {xStar : E}
    (hx : xStar ∈ solutionSet f ψ) : ψ xStar ≠ ⊤ := by
  intro htop
  obtain ⟨x₀, hx₀⟩ := hψ.isProper.exists_ne_top
  have hle : TauCeti.erealCompositeObj f ψ xStar ≤ TauCeti.erealCompositeObj f ψ x₀ :=
    (mem_solutionSet_iff.mp hx) (mem_univ x₀)
  rw [TauCeti.erealCompositeObj_eq_top_iff.mpr htop, top_le_iff,
    TauCeti.erealCompositeObj_eq_top_iff] at hle
  exact hx₀ hle

/-- At any minimizer `xStar ∈ solutionSet f ψ`, `compositeMinVal f ψ` equals
`TauCeti.compositeObj f ψ xStar`. -/
theorem compositeMinVal_eq_of_mem_solutionSet {f : E → ℝ} {ψ : E → EReal} (hψ : IsGammaZero ψ)
    {xStar : E} (hx : xStar ∈ solutionSet f ψ) :
    compositeMinVal f ψ = TauCeti.compositeObj f ψ xStar := by
  have hx_top : ψ xStar ≠ ⊤ := ne_top_of_mem_solutionSet hψ hx
  rw [compositeMinVal_def]
  refine IsLeast.csInf_eq ⟨⟨xStar, hx_top, rfl⟩, ?_⟩
  rintro _ ⟨y, hy_top, rfl⟩
  have hle : TauCeti.erealCompositeObj f ψ xStar ≤ TauCeti.erealCompositeObj f ψ y :=
    (mem_solutionSet_iff.mp hx) (mem_univ y)
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xStar) hx_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot y) hy_top,
    EReal.coe_le_coe_iff] at hle
  exact hle

/-- The optimality gap `objGap f ψ x` is nonnegative on `dom(ψ)` whenever a minimizer exists. -/
theorem objGap_nonneg {f : E → ℝ} {ψ : E → EReal} (hψ : IsGammaZero ψ)
    (hΩ : (solutionSet f ψ).Nonempty) {x : E} (hx : ψ x ≠ ⊤) :
    0 ≤ objGap f ψ x := by
  obtain ⟨xStar, hxStar⟩ := hΩ
  have hxStar_top : ψ xStar ≠ ⊤ := ne_top_of_mem_solutionSet hψ hxStar
  rw [objGap_apply, compositeMinVal_eq_of_mem_solutionSet hψ hxStar, sub_nonneg]
  have hle : TauCeti.erealCompositeObj f ψ xStar ≤ TauCeti.erealCompositeObj f ψ x :=
    (mem_solutionSet_iff.mp hxStar) (mem_univ x)
  rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xStar) hxStar_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) hx,
    EReal.coe_le_coe_iff] at hle

/-- On `dom(ψ)`, `objGap f ψ x = 0` iff `x ∈ solutionSet f ψ` whenever a minimizer exists. -/
theorem objGap_eq_zero_iff {f : E → ℝ} {ψ : E → EReal} (hψ : IsGammaZero ψ)
    (hΩ : (solutionSet f ψ).Nonempty) {x : E} (hx : ψ x ≠ ⊤) :
    objGap f ψ x = 0 ↔ x ∈ solutionSet f ψ := by
  refine ⟨fun hgap ↦ ?_, fun hx_sol ↦ ?_⟩
  · obtain ⟨xStar, hxStar⟩ := hΩ
    have hxStar_top : ψ xStar ≠ ⊤ := ne_top_of_mem_solutionSet hψ hxStar
    rw [objGap_apply, compositeMinVal_eq_of_mem_solutionSet hψ hxStar, sub_eq_zero] at hgap
    rw [mem_solutionSet_iff]
    intro y _
    have hEq : TauCeti.erealCompositeObj f ψ x = TauCeti.erealCompositeObj f ψ xStar := by
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) hx,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xStar) hxStar_top, hgap]
    rw [hEq]
    exact (mem_solutionSet_iff.mp hxStar) (mem_univ y)
  · rw [objGap_apply, compositeMinVal_eq_of_mem_solutionSet hψ hx_sol, sub_self]

/-- The solution set of a continuous smooth term plus a `Γ₀` regularizer is closed. -/
theorem isClosed_solutionSet {f : E → ℝ} {ψ : E → EReal} (hf : Continuous f)
    (hψ : IsGammaZero ψ) : IsClosed (solutionSet f ψ) := by
  have hlsc : LowerSemicontinuous (TauCeti.erealCompositeObj f ψ) := by
    have heq : TauCeti.erealCompositeObj f ψ = fun x ↦ (f x : EReal) + ψ x :=
      funext fun x ↦ TauCeti.erealCompositeObj_def f ψ x
    rw [heq]
    exact lowerSemicontinuous_coe_add hf hψ.lowerSemicontinuous hψ.ne_bot
  have hEq : solutionSet f ψ =
      ⋂ y : E, {x | TauCeti.erealCompositeObj f ψ x ≤ TauCeti.erealCompositeObj f ψ y} := by
    ext x
    simp [mem_solutionSet_iff, IsMinOn, IsMinFilter]
  rw [hEq]
  exact isClosed_iInter fun y ↦ hlsc.isClosed_preimage (TauCeti.erealCompositeObj f ψ y)

/-- The solution set of a convex smooth term plus a `Γ₀` regularizer is convex. -/
theorem convex_solutionSet {f : E → ℝ} {ψ : E → EReal} (hf : ConvexOn ℝ Set.univ f)
    (hψ : IsGammaZero ψ) : Convex ℝ (solutionSet f ψ) := by
  intro x hx y hy a b ha hb hab
  have hx_top : ψ x ≠ ⊤ := ne_top_of_mem_solutionSet hψ hx
  have hy_top : ψ y ≠ ⊤ := ne_top_of_mem_solutionSet hψ hy
  have hconv_dom : Convex ℝ {z | ψ z ≠ ⊤} := TauCeti.convex_setOf_ne_top hψ.convex_epigraph
  have hxy_top : ψ (a • x + b • y) ≠ ⊤ := hconv_dom hx_top hy_top ha hb hab
  have hconv_obj := TauCeti.convexOn_compositeObj hf hψ.convex_epigraph hψ.ne_bot
  have hle := hconv_obj.2 hx_top hy_top ha hb hab
  have hΩ : (solutionSet f ψ).Nonempty := ⟨x, hx⟩
  have hgap_nonneg := objGap_nonneg hψ hΩ hxy_top
  have hgap_le : objGap f ψ (a • x + b • y) ≤ 0 := by
    rw [objGap_apply]
    have hfx := (compositeMinVal_eq_of_mem_solutionSet hψ hx).symm
    have hfy := (compositeMinVal_eq_of_mem_solutionSet hψ hy).symm
    rw [hfx, hfy] at hle
    simp only [smul_eq_mul] at hle
    have hmul : a * compositeMinVal f ψ + b * compositeMinVal f ψ = compositeMinVal f ψ := by
      rw [← add_mul, hab, one_mul]
    linarith
  exact (objGap_eq_zero_iff hψ hΩ hxy_top).mp (le_antisymm hgap_le hgap_nonneg)

/-- Membership characterization for `compositeSubdiff`. -/
@[simp]
theorem mem_compositeSubdiff_iff {grad : E → E} {ψ : E → EReal} {x g : E} :
    g ∈ compositeSubdiff grad ψ x ↔ g - grad x ∈ TauCeti.subdifferential (innerₗ E) ψ x := by
  rw [compositeSubdiff_def]
  exact ⟨fun ⟨v, hv, hvg⟩ ↦ by rwa [← hvg, add_sub_cancel_left],
    fun h ↦ ⟨g - grad x, h, add_sub_cancel _ _⟩⟩

/-- First-order stationarity characterization `0 ∈ ∂F(x) ↔ -∇f(x) ∈ ∂Ψ(x)`. -/
theorem zero_mem_compositeSubdiff_iff {grad : E → E} {ψ : E → EReal} {x : E} :
    (0 : E) ∈ compositeSubdiff grad ψ x ↔ -grad x ∈ TauCeti.subdifferential (innerₗ E) ψ x := by
  simp

end CompositeProperties

section WeightedProx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Optimality condition characterizing `w = weightedProx ψ Λ τ z`. -/
theorem eq_weightedProx_iff [CompleteSpace E] {ψ : E → EReal} {Λ : E →L[ℝ] E} {lMin lMax τ : ℝ}
    (hψ : IsGammaZero ψ) (hΛ : MonotoneOperator.IsMetricOperator Λ lMin lMax) (hτ : 0 < τ)
    {w z : E} :
    w = weightedProx ψ Λ τ z ↔ (1 / τ) • Λ (z - w) ∈ TauCeti.subdifferential (innerₗ E) ψ w := by
  rw [weightedProx_def]
  exact hψ.isMaximalMonotone_subdifferential.eq_precondResolvent_iff hΛ hτ

/-- Subdifferential inclusion satisfied by `weightedProx ψ Λ τ z`. -/
theorem weightedProx_spec [CompleteSpace E] {ψ : E → EReal} {Λ : E →L[ℝ] E} {lMin lMax τ : ℝ}
    (hψ : IsGammaZero ψ) (hΛ : MonotoneOperator.IsMetricOperator Λ lMin lMax) (hτ : 0 < τ)
    (z : E) :
    (1 / τ) • Λ (z - weightedProx ψ Λ τ z) ∈
      TauCeti.subdifferential (innerₗ E) ψ (weightedProx ψ Λ τ z) := by
  rw [weightedProx_def]
  exact hψ.isMaximalMonotone_subdifferential.precondResolvent_mem hΛ hτ z

/-- `weightedProx ψ Λ τ z` always lies in the effective domain of `ψ`. -/
theorem weightedProx_ne_top [CompleteSpace E] {ψ : E → EReal} {Λ : E →L[ℝ] E} {lMin lMax τ : ℝ}
    (hψ : IsGammaZero ψ) (hΛ : MonotoneOperator.IsMetricOperator Λ lMin lMax) (hτ : 0 < τ)
    (z : E) :
    ψ (weightedProx ψ Λ τ z) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (weightedProx_spec hψ hΛ hτ z)

/-- Strong variational inequality for `weightedProx ψ Λ τ z` on `dom(ψ)`. -/
private lemma weightedProx_strong_le [CompleteSpace E] {ψ : E → EReal} {Λ : E →L[ℝ] E}
    {lMin lMax τ : ℝ} (hψ : IsGammaZero ψ) (hΛ : MonotoneOperator.IsMetricOperator Λ lMin lMax)
    (hτ : 0 < τ) (z : E) {y : E} (hy : ψ y ≠ ⊤) :
    (1 / 2 : ℝ) * ⟪z - weightedProx ψ Λ τ z, Λ (z - weightedProx ψ Λ τ z)⟫_ℝ +
      τ * (ψ (weightedProx ψ Λ τ z)).toReal +
      (1 / 2 : ℝ) * ⟪y - weightedProx ψ Λ τ z, Λ (y - weightedProx ψ Λ τ z)⟫_ℝ ≤
    (1 / 2 : ℝ) * ⟪z - y, Λ (z - y)⟫_ℝ + τ * (ψ y).toReal := by
  set w := weightedProx ψ Λ τ z
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
    (weightedProx_spec hψ hΛ hτ z) hy
  simp only [innerₗ_apply_apply, inner_smul_right] at hsub
  have hsub_mul : τ * (ψ w).toReal + ⟪y - w, Λ (z - w)⟫_ℝ ≤ τ * (ψ y).toReal := by
    have h1 := mul_le_mul_of_nonneg_left hsub hτ.le
    have h2 : τ * (1 / τ * ⟪y - w, Λ (z - w)⟫_ℝ) = ⟪y - w, Λ (z - w)⟫_ℝ := by
      field_simp [hτ.ne']
    linarith
  have hquad : ⟪z - y, Λ (z - y)⟫_ℝ =
      ⟪z - w, Λ (z - w)⟫_ℝ - 2 * ⟪y - w, Λ (z - w)⟫_ℝ + ⟪y - w, Λ (y - w)⟫_ℝ := by
    have hzy : z - y = (z - w) - (y - w) := by abel
    rw [hzy, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hΛ.inner_comm (y - w) (z - w)]
    ring
  linarith

/-- Exact variational minimization characterization of `weightedProx ψ Λ τ z`:
`w = prox^Λ_{τ Ψ}(z)` iff `w` minimizes `(1/2) ⟪z - y, Λ (z - y)⟫ + τ Ψ(y)`. -/
theorem weightedProx_isMin [CompleteSpace E] {ψ : E → EReal} {Λ : E →L[ℝ] E} {lMin lMax τ : ℝ}
    (hψ : IsGammaZero ψ) (hΛ : MonotoneOperator.IsMetricOperator Λ lMin lMax) (hτ : 0 < τ)
    {w z : E} :
    w = weightedProx ψ Λ τ z ↔
      ∀ y : E,
        (((1 / 2 : ℝ) * ⟪z - w, Λ (z - w)⟫_ℝ : ℝ) : EReal) + (τ : EReal) * ψ w ≤
        (((1 / 2 : ℝ) * ⟪z - y, Λ (z - y)⟫_ℝ : ℝ) : EReal) + (τ : EReal) * ψ y := by
  set wStar := weightedProx ψ Λ τ z
  have hwStar_top : ψ wStar ≠ ⊤ := weightedProx_ne_top hψ hΛ hτ z
  have hwStar_bot : ψ wStar ≠ ⊥ := hψ.ne_bot wStar
  constructor
  · rintro rfl y
    rcases eq_or_ne (ψ y) ⊤ with hy | hy
    · rw [hy, EReal.coe_mul_top_of_pos hτ, EReal.coe_add_top]; exact le_top
    · have hle := weightedProx_strong_le hψ hΛ hτ z hy
      have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪y - wStar, Λ (y - wStar)⟫_ℝ :=
        mul_nonneg (by norm_num) (hΛ.inner_nonneg _)
      rw [← EReal.coe_toReal hwStar_top hwStar_bot, ← EReal.coe_toReal hy (hψ.ne_bot y),
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · intro hmin
    have hle_wStar := hmin wStar
    have hw_top : ψ w ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_mul_top_of_pos hτ, EReal.coe_add_top, top_le_iff] at hle_wStar
      rw [← EReal.coe_toReal hwStar_top hwStar_bot, ← EReal.coe_mul, ← EReal.coe_add] at hle_wStar
      exact EReal.coe_ne_top _ hle_wStar
    rw [← EReal.coe_toReal hw_top (hψ.ne_bot w), ← EReal.coe_toReal hwStar_top hwStar_bot,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle_wStar
    have hstrong := weightedProx_strong_le hψ hΛ hτ z hw_top
    have hinner_le : ⟪w - wStar, Λ (w - wStar)⟫_ℝ ≤ 0 := by linarith
    have hlow := hΛ.lower_le (w - wStar)
    have hnorm_sq : ‖w - wStar‖ ^ 2 ≤ 0 := by nlinarith [hΛ.pos_lower, sq_nonneg ‖w - wStar‖]
    have hnorm : ‖w - wStar‖ = 0 := by nlinarith [norm_nonneg (w - wStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end WeightedProx

section AlgorithmicPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Armijo-type sufficient-decrease condition (Eq. (6)):
`F(x + α p) ≤ F(x) + γ α Q_H(p; x)` with `x, x + p ∈ dom(Ψ)`. -/
def SatisfiesArmijo (f : E → ℝ) (ψ : E → EReal) (grad : E → E) (H : E →L[ℝ] E)
    (γ : ℝ) (x p : E) (α : ℝ) : Prop :=
  ψ x ≠ ⊤ ∧ ψ (x + p) ≠ ⊤ ∧
    TauCeti.erealCompositeObj f ψ (x + α • p) ≤
      TauCeti.erealCompositeObj f ψ x + ((γ * α * quadApproxReal grad ψ H x p : ℝ) : EReal)

/-- Defining formula for `SatisfiesArmijo`. -/
theorem satisfiesArmijo_def (f : E → ℝ) (ψ : E → EReal) (grad : E → E) (H : E →L[ℝ] E)
    (γ : ℝ) (x p : E) (α : ℝ) :
    SatisfiesArmijo f ψ grad H γ x p α =
      (ψ x ≠ ⊤ ∧ ψ (x + p) ≠ ⊤ ∧
        TauCeti.erealCompositeObj f ψ (x + α • p) ≤
          TauCeti.erealCompositeObj f ψ x + ((γ * α * quadApproxReal grad ψ H x p : ℝ) : EReal)) :=
  (rfl)

/-- Characterization of `SatisfiesArmijo`. -/
@[simp, grind =]
theorem satisfiesArmijo_iff {f : E → ℝ} {ψ : E → EReal} {grad : E → E} {H : E →L[ℝ] E}
    {γ : ℝ} {x p : E} {α : ℝ} :
    SatisfiesArmijo f ψ grad H γ x p α ↔
      ψ x ≠ ⊤ ∧ ψ (x + p) ≠ ⊤ ∧
        TauCeti.erealCompositeObj f ψ (x + α • p) ≤
          TauCeti.erealCompositeObj f ψ x + ((γ * α * quadApproxReal grad ψ H x p : ℝ) : EReal) :=
  Iff.rfl

/-- If the Armijo condition holds, the trial point `x + α • p` lies in `dom(Ψ)`. -/
theorem SatisfiesArmijo.ne_top_next {f : E → ℝ} {ψ : E → EReal} {grad : E → E} {H : E →L[ℝ] E}
    {γ : ℝ} {x p : E} {α : ℝ} (hψ : IsGammaZero ψ) (h : SatisfiesArmijo f ψ grad H γ x p α) :
    ψ (x + α • p) ≠ ⊤ := by
  intro htop
  have hle := h.2.2
  rw [TauCeti.erealCompositeObj_eq_top_iff.mpr htop, top_le_iff,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) h.1, ← EReal.coe_add] at hle
  exact EReal.coe_ne_top _ hle

/-- Real-valued Armijo descent inequality when `SatisfiesArmijo` holds. -/
theorem SatisfiesArmijo.compositeObj_le {f : E → ℝ} {ψ : E → EReal} {grad : E → E} {H : E →L[ℝ] E}
    {γ : ℝ} {x p : E} {α : ℝ} (hψ : IsGammaZero ψ) (h : SatisfiesArmijo f ψ grad H γ x p α) :
    TauCeti.compositeObj f ψ (x + α • p) ≤
      TauCeti.compositeObj f ψ x + γ * α * quadApproxReal grad ψ H x p := by
  have hle := h.2.2
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot _) (h.ne_top_next hψ),
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) h.1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Multiplicative inexact subproblem stopping condition (Eqs. (8) & (15)):
`Q_H(p; x) - Q_H*(x) ≤ -η Q_H*(x)` with `x, x + p ∈ dom(Ψ)`. -/
def SatisfiesMultiplicativeInexact (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E)
    (x p : E) (η : ℝ) : Prop :=
  ψ x ≠ ⊤ ∧ ψ (x + p) ≠ ⊤ ∧
    quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x ≤
      -η * quadApproxMinVal grad ψ H x

/-- Defining formula for `SatisfiesMultiplicativeInexact`. -/
theorem satisfiesMultiplicativeInexact_def (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E)
    (x p : E) (η : ℝ) :
    SatisfiesMultiplicativeInexact grad ψ H x p η =
      (ψ x ≠ ⊤ ∧ ψ (x + p) ≠ ⊤ ∧
        quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x ≤
          -η * quadApproxMinVal grad ψ H x) :=
  (rfl)

/-- Characterization of `SatisfiesMultiplicativeInexact`. -/
@[simp, grind =]
theorem satisfiesMultiplicativeInexact_iff {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E}
    {x p : E} {η : ℝ} :
    SatisfiesMultiplicativeInexact grad ψ H x p η ↔
      ψ x ≠ ⊤ ∧ ψ (x + p) ≠ ⊤ ∧
        quadApproxReal grad ψ H x p - quadApproxMinVal grad ψ H x ≤
          -η * quadApproxMinVal grad ψ H x :=
  Iff.rfl

/-- Equivalent upper bound `Q_H(p; x) ≤ (1 - η) Q_H*(x)` from `SatisfiesMultiplicativeInexact`. -/
theorem SatisfiesMultiplicativeInexact.quadApproxReal_le {grad : E → E} {ψ : E → EReal}
    {H : E →L[ℝ] E} {x p : E} {η : ℝ} (h : SatisfiesMultiplicativeInexact grad ψ H x p η) :
    quadApproxReal grad ψ H x p ≤ (1 - η) * quadApproxMinVal grad ψ H x := by
  linarith [h.2.2]

/-- Backtracking line search predicate: `α` is the largest step size in `{β^0, β^1, ...}`
satisfying the Armijo condition `SatisfiesArmijo`. -/
def IsBacktrackingStep (f : E → ℝ) (ψ : E → EReal) (grad : E → E) (H : E →L[ℝ] E)
    (γ β : ℝ) (x p : E) (α : ℝ) : Prop :=
  ∃ k : ℕ, α = β ^ k ∧ SatisfiesArmijo f ψ grad H γ x p (β ^ k) ∧
    ∀ j < k, ¬ SatisfiesArmijo f ψ grad H γ x p (β ^ j)

/-- Defining formula for `IsBacktrackingStep`. -/
theorem isBacktrackingStep_def (f : E → ℝ) (ψ : E → EReal) (grad : E → E) (H : E →L[ℝ] E)
    (γ β : ℝ) (x p : E) (α : ℝ) :
    IsBacktrackingStep f ψ grad H γ β x p α =
      (∃ k : ℕ, α = β ^ k ∧ SatisfiesArmijo f ψ grad H γ x p (β ^ k) ∧
        ∀ j < k, ¬ SatisfiesArmijo f ψ grad H γ x p (β ^ j)) :=
  (rfl)

/-- Characterization of `IsBacktrackingStep`. -/
@[simp, grind =]
theorem isBacktrackingStep_iff {f : E → ℝ} {ψ : E → EReal} {grad : E → E} {H : E →L[ℝ] E}
    {γ β : ℝ} {x p : E} {α : ℝ} :
    IsBacktrackingStep f ψ grad H γ β x p α ↔
      ∃ k : ℕ, α = β ^ k ∧ SatisfiesArmijo f ψ grad H γ x p (β ^ k) ∧
        ∀ j < k, ¬ SatisfiesArmijo f ψ grad H γ x p (β ^ j) :=
  Iff.rfl

/-- Any backtracking step size satisfies the Armijo condition. -/
theorem IsBacktrackingStep.satisfiesArmijo {f : E → ℝ} {ψ : E → EReal} {grad : E → E}
    {H : E →L[ℝ] E} {γ β : ℝ} {x p : E} {α : ℝ}
    (h : IsBacktrackingStep f ψ grad H γ β x p α) :
    SatisfiesArmijo f ψ grad H γ x p α := by
  rcases h with ⟨k, rfl, hk, _⟩
  exact hk

/-- A backtracking step size with `0 < β` is strictly positive. -/
theorem IsBacktrackingStep.pos {f : E → ℝ} {ψ : E → EReal} {grad : E → E} {H : E →L[ℝ] E}
    {γ β : ℝ} {x p : E} {α : ℝ} (h : IsBacktrackingStep f ψ grad H γ β x p α) (hβ : 0 < β) :
    0 < α := by
  rcases h with ⟨k, rfl, _, _⟩
  exact pow_pos hβ k

/-- A backtracking step size with `0 ≤ β ≤ 1` satisfies `α ≤ 1`. -/
theorem IsBacktrackingStep.le_one {f : E → ℝ} {ψ : E → EReal} {grad : E → E} {H : E →L[ℝ] E}
    {γ β : ℝ} {x p : E} {α : ℝ} (h : IsBacktrackingStep f ψ grad H γ β x p α)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : α ≤ 1 := by
  rcases h with ⟨k, rfl, _, _⟩
  exact pow_le_one₀ hβ0 hβ1

end AlgorithmicPredicates

section Sharpness

variable {E : Type*} [NormedAddCommGroup E]

/-- Local sharpness / Łojasiewicz error-bound condition (Eq. (16)):
`ζ dist(x, Ω) ≤ (F(x) - F*)^θ` for all `x ∈ Lev(ξ)`. -/
def SatisfiesSharpness (f : E → ℝ) (ψ : E → EReal) (ζ ξ θ : ℝ) : Prop :=
  0 < ζ ∧ 0 < ξ ∧
    ∀ x ∈ levelSet f ψ ξ, ζ * Metric.infDist x (solutionSet f ψ) ≤ (objGap f ψ x) ^ θ

/-- Defining formula for `SatisfiesSharpness`. -/
theorem satisfiesSharpness_def (f : E → ℝ) (ψ : E → EReal) (ζ ξ θ : ℝ) :
    SatisfiesSharpness f ψ ζ ξ θ =
      (0 < ζ ∧ 0 < ξ ∧
        ∀ x ∈ levelSet f ψ ξ, ζ * Metric.infDist x (solutionSet f ψ) ≤ (objGap f ψ x) ^ θ) :=
  (rfl)

/-- Characterization of `SatisfiesSharpness`. -/
@[simp, grind =]
theorem satisfiesSharpness_iff {f : E → ℝ} {ψ : E → EReal} {ζ ξ θ : ℝ} :
    SatisfiesSharpness f ψ ζ ξ θ ↔
      0 < ζ ∧ 0 < ξ ∧
        ∀ x ∈ levelSet f ψ ξ, ζ * Metric.infDist x (solutionSet f ψ) ≤ (objGap f ψ x) ^ θ :=
  Iff.rfl

end Sharpness

end Papers.arxiv_2012_02522
