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

public import PaperLib.Optimization.VariationalAnalysis.ManifoldIdentification
public import Papers.arxiv_2012_02522.DescentBounds

import PaperLib.Dynamics.HybridSystem.BasicCondition
import PaperLib.Optimization.NonsmoothOptimization.CompositeWeakMoreau
import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Nondegeneracy and Active-Manifold Identification Criteria

Nondegeneracy predicates (`SatisfiesNondegeneracy`, `SatisfiesLimitingNondegeneracy`) and
sequential active-manifold identification criteria (`lemma_identify0`, `lemma_identify`,
`eventually_mem_of_exists_tendsto_mem_compositeSubdiff`) for composite optimization `F = f + Ψ`
under `VariationalAnalysis.IsEmbeddedPartlySmoothAt`, proved under standard Lean axioms.

## Main declarations

- `SatisfiesNondegeneracy`, `SatisfiesLimitingNondegeneracy`,
  `satisfiesNondegeneracy_iff_neg_grad_mem_intrinsicInterior`,
  `satisfiesLimitingNondegeneracy_iff_neg_grad_mem`,
  `satisfiesLimitingNondegeneracy_iff_satisfiesNondegeneracy`.
- `lemma_identify0`, `lemma_identify`, `eventually_mem_of_exists_tendsto_mem_compositeSubdiff`.

## Source correspondence

Anchored to `vmmanifold-arxiv.tex` (`arXiv:2012.02522v5`):

-  (`vmmanifold-arxiv.tex:704`): `SatisfiesNondegeneracy`,
  `SatisfiesLimitingNondegeneracy`, `satisfiesNondegeneracy_iff_neg_grad_mem_intrinsicInterior`,
  `satisfiesLimitingNondegeneracy_iff_neg_grad_mem`.
-  (`vmmanifold-arxiv.tex:694–714`): `lemma_identify0`.
-  (`vmmanifold-arxiv.tex:753–764`): `lemma_identify`,
  `eventually_mem_of_exists_tendsto_mem_compositeSubdiff`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Private Helpers -/

private lemma mem_intrinsicInterior_add_image {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {a w : E} :
    w ∈ intrinsicInterior ℝ ((fun v ↦ a + v) '' S) ↔ w - a ∈ intrinsicInterior ℝ S := by
  let φ : E →ᵃⁱ[ℝ] E := (AffineIsometryEquiv.constVAdd ℝ E a).toAffineIsometry
  have hfun : (fun v ↦ a + v) = (φ : E → E) := funext fun _ ↦ rfl
  rw [hfun, φ.intrinsicInterior_image S]
  refine ⟨?_, fun h ↦ ⟨w - a, h, by change a + (w - a) = w; abel⟩⟩
  rintro ⟨v, hv, hvw⟩
  have hEq : a + v = w := hvw
  rwa [← hEq, add_sub_cancel_left]

private lemma exists_tendsto_mem_iff_tendsto_infDist_zero {E : Type*} [NormedAddCommGroup E]
    {S : ℕ → Set E} {vBar : E} :
    (∃ v : ℕ → E, (∀ᶠ t in atTop, v t ∈ S t) ∧ Tendsto v atTop (𝓝 vBar)) ↔
      (Tendsto (fun t ↦ Metric.infDist vBar (S t)) atTop (𝓝 0) ∧
        ∀ᶠ t in atTop, (S t).Nonempty) := by
  classical
  constructor
  · rintro ⟨v, hv_mem, hv_lim⟩
    have hdist : Tendsto (fun t ↦ dist vBar (v t)) atTop (𝓝 0) := by
      simpa [dist_self] using (tendsto_const_nhds (x := vBar)).dist hv_lim
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdist
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
      (hv_mem.mono fun t ht ↦ Metric.infDist_le_dist_of_mem ht),
      hv_mem.mono fun t ht ↦ ⟨v t, ht⟩⟩
  · rintro ⟨hinf, hne⟩
    have hchoose : ∀ t, (S t).Nonempty →
        ∃ w ∈ S t, dist vBar w < Metric.infDist vBar (S t) + 1 / ((t : ℝ) + 1) := fun t ht ↦
      (Metric.infDist_lt_iff ht).1
        (by linarith [show (0 : ℝ) < 1 / ((t : ℝ) + 1) by positivity])
    let v : ℕ → E := fun t ↦ if ht : (S t).Nonempty then (hchoose t ht).choose else vBar
    have hv_mem : ∀ᶠ t in atTop, v t ∈ S t := hne.mono fun t ht ↦ by
      simp only [v, dite_eq_left ht]
      exact (hchoose t ht).choose_spec.1
    have hsum : Tendsto (fun t ↦ Metric.infDist vBar (S t) + 1 / ((t : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using hinf.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hv_dist : Tendsto (fun t ↦ dist (v t) vBar) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun _ ↦ dist_nonneg)
        (hne.mono fun t ht ↦ by
          simp only [v, dite_eq_left ht]
          rw [dist_comm]
          exact (hchoose t ht).choose_spec.2.le)
    exact ⟨v, hv_mem, tendsto_iff_dist_tendsto_zero.2 hv_dist⟩

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  have hsum : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) + dist (b k) c) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add (tendsto_iff_dist_tendsto_zero.1 hbc)
  exact tendsto_iff_dist_tendsto_zero.2 <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.of_forall fun k ↦
        (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))

private lemma innerSL_toDual_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ξ : E →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ E).symm ξ) = ξ := by
  have htoDual : ∀ v : E, InnerProductSpace.toDual ℝ E v = innerSL ℝ v := fun _ ↦ by ext _; rfl
  rw [← htoDual, LinearIsometryEquiv.apply_symm_apply]

/-! ### 1. Nondegeneracy Conditions -/

section Nondegeneracy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex nondegeneracy condition `0 ∈ ri(∂F(x*))` for the composite subdifferential
`∂F(x*) = ∇f(x*) + ∂Ψ(x*)`. -/
def SatisfiesNondegeneracy (grad : E → E) (ψ : E → EReal) (xStar : E) : Prop :=
  (0 : E) ∈ intrinsicInterior ℝ (compositeSubdiff grad ψ xStar)

/-- Defining formula for `SatisfiesNondegeneracy`. -/
theorem satisfiesNondegeneracy_def (grad : E → E) (ψ : E → EReal) (xStar : E) :
    SatisfiesNondegeneracy grad ψ xStar =
      ((0 : E) ∈ intrinsicInterior ℝ (compositeSubdiff grad ψ xStar)) :=
  (rfl)

/-- Characterization of `SatisfiesNondegeneracy`. -/
@[simp, grind =]
theorem satisfiesNondegeneracy_iff {grad : E → E} {ψ : E → EReal} {xStar : E} :
    SatisfiesNondegeneracy grad ψ xStar ↔
      (0 : E) ∈ intrinsicInterior ℝ (compositeSubdiff grad ψ xStar) :=
  Iff.rfl

/-- Translation characterization of convex nondegeneracy: `0 ∈ ri(∇f(x*) + ∂Ψ(x*))` if and only if
`-∇f(x*) ∈ ri(∂Ψ(x*))`. -/
theorem satisfiesNondegeneracy_iff_neg_grad_mem_intrinsicInterior
    {grad : E → E} {ψ : E → EReal} {xStar : E} :
    SatisfiesNondegeneracy grad ψ xStar ↔
      -grad xStar ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ E) ψ xStar) := by
  rw [satisfiesNondegeneracy_iff, compositeSubdiff_def, mem_intrinsicInterior_add_image, zero_sub]

/-- Nondegeneracy implies first-order stationarity `0 ∈ ∂F(x*)`. -/
theorem SatisfiesNondegeneracy.zero_mem_compositeSubdiff {grad : E → E} {ψ : E → EReal}
    {xStar : E} (h : SatisfiesNondegeneracy grad ψ xStar) :
    (0 : E) ∈ compositeSubdiff grad ψ xStar :=
  intrinsicInterior_subset h

/-- Limiting-subdifferential nondegeneracy condition `0 ∈ ri(∂_L(f + Ψ)(x*))` for possibly
nonconvex regularizers `ψ`. -/
def SatisfiesLimitingNondegeneracy (f : E → ℝ) (ψ : E → EReal) (xStar : E) : Prop :=
  (0 : E) ∈ intrinsicInterior ℝ
    (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f ψ) xStar)

/-- Defining formula for `SatisfiesLimitingNondegeneracy`. -/
theorem satisfiesLimitingNondegeneracy_def (f : E → ℝ) (ψ : E → EReal) (xStar : E) :
    SatisfiesLimitingNondegeneracy f ψ xStar =
      ((0 : E) ∈ intrinsicInterior ℝ
        (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f ψ) xStar)) :=
  (rfl)

/-- Characterization of `SatisfiesLimitingNondegeneracy`. -/
@[simp, grind =]
theorem satisfiesLimitingNondegeneracy_iff {f : E → ℝ} {ψ : E → EReal} {xStar : E} :
    SatisfiesLimitingNondegeneracy f ψ xStar ↔
      (0 : E) ∈ intrinsicInterior ℝ
        (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f ψ) xStar) :=
  Iff.rfl

/-- Translation characterization of limiting nondegeneracy when `f` is locally Fréchet
differentiable near `xStar` with gradient continuous at `xStar`. -/
theorem satisfiesLimitingNondegeneracy_iff_neg_grad_mem
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {xStar : E}
    (hgrad : ∀ᶠ y in 𝓝 xStar, HasFDerivAt f (innerSL ℝ (grad y)) y)
    (hcont : ContinuousAt grad xStar) :
    SatisfiesLimitingNondegeneracy f ψ xStar ↔
      -grad xStar ∈ intrinsicInterior ℝ (VariationalAnalysis.innerLimitingSubdiff ψ xStar) := by
  have hF : TauCeti.erealCompositeObj f ψ = fun y ↦ ψ y + (f y : EReal) :=
    funext fun y ↦ by rw [TauCeti.erealCompositeObj_def, add_comm]
  have hdiff : ∀ᶠ y in 𝓝 xStar, DifferentiableAt ℝ f y :=
    hgrad.mono fun _ hy ↦ hy.differentiableAt
  have hcont_fd : ContinuousAt (fderiv ℝ f) xStar :=
    ((innerSL ℝ (E := E)).continuous.continuousAt.comp hcont).congr_of_eventuallyEq
      (hgrad.mono fun _ hy ↦ hy.fderiv)
  have hset : VariationalAnalysis.innerLimitingSubdiff (fun y ↦ ψ y + (f y : EReal)) xStar =
      (fun v ↦ grad xStar + v) '' VariationalAnalysis.innerLimitingSubdiff ψ xStar := by
    ext w
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_add_coe_iff_of_hasFDerivAt
      hgrad.self_of_nhds hdiff hcont_fd]
    refine ⟨fun hw ↦ ⟨w - grad xStar, hw, add_sub_cancel _ _⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    simpa [add_sub_cancel_left] using hv
  rw [satisfiesLimitingNondegeneracy_iff, hF, hset, mem_intrinsicInterior_add_image, zero_sub]

/-- For a `Γ₀` regularizer `ψ`, limiting nondegeneracy coincides with convex nondegeneracy. -/
theorem satisfiesLimitingNondegeneracy_iff_satisfiesNondegeneracy
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {xStar : E}
    (hgrad : ∀ᶠ y in 𝓝 xStar, HasFDerivAt f (innerSL ℝ (grad y)) y)
    (hcont : ContinuousAt grad xStar) (hψ : IsGammaZero ψ) :
    SatisfiesLimitingNondegeneracy f ψ xStar ↔ SatisfiesNondegeneracy grad ψ xStar := by
  have hccp : NonsmoothOptimization.IsClosedConvexProper ψ :=
    NonsmoothOptimization.isClosedConvexProper_iff.2
      ⟨hψ.isProper, hψ.lowerSemicontinuous, hψ.convex_epigraph⟩
  rw [satisfiesLimitingNondegeneracy_iff_neg_grad_mem hgrad hcont,
    satisfiesNondegeneracy_iff_neg_grad_mem_intrinsicInterior,
    NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
      hccp xStar]

end Nondegeneracy

/-! ### 2. Active-Manifold Identification Criteria -/

section IdentificationCriteria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma exists_seq_tendsto_of_lscWithinAt {F : E → Set E} {M : Set E} {xBar vBar : E}
    (hlsc : Dynamics.IsLowerSemicontinuousSetValuedWithinAt F M xBar)
    (hvBar : vBar ∈ F xBar) {y : ℕ → E}
    (hyM : ∀ᶠ n in atTop, y n ∈ M) (hy : Tendsto y atTop (𝓝 xBar)) :
    ∃ w : ℕ → E, (∀ᶠ n in atTop, w n ∈ F (y n)) ∧ Tendsto w atTop (𝓝 vBar) := by
  rw [exists_tendsto_mem_iff_tendsto_infDist_zero]
  have hspec := Dynamics.isLowerSemicontinuousSetValuedWithinAt_iff_metric.1 hlsc vBar hvBar
  refine ⟨Metric.tendsto_nhds.2 fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := hspec ε hε
    filter_upwards [hyM, hy.eventually (Metric.ball_mem_nhds xBar hδ)] with n hnM hnb
    obtain ⟨w, hw, hdw⟩ := hball (y n) hnM hnb
    rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_le_dist_of_mem hw).trans_lt (by rwa [dist_comm])
  · obtain ⟨δ, hδ, hball⟩ := hspec 1 zero_lt_one
    filter_upwards [hyM, hy.eventually (Metric.ball_mem_nhds xBar hδ)] with n hnM hnb
    obtain ⟨w, hw, -⟩ := hball (y n) hnM hnb
    exact ⟨w, hw⟩

private lemma isProxRegularAt_of_isGammaZero {ψ : E → EReal} {xStar : E}
    (hψ : IsGammaZero ψ) (hx : ψ xStar ≠ ⊤) :
    VariationalAnalysis.IsProxRegularAt ψ xStar := by
  have hccp : NonsmoothOptimization.IsClosedConvexProper ψ :=
    NonsmoothOptimization.isClosedConvexProper_iff.2
      ⟨hψ.isProper, hψ.lowerSemicontinuous, hψ.convex_epigraph⟩
  have hlsc := hψ.lowerSemicontinuous.isLocallyLowerSemicontinuousAt (hψ.ne_bot xStar) hx
  rw [VariationalAnalysis.isProxRegularAt_iff]
  refine ⟨hlsc, fun vBar hvBar ↦ ?_⟩
  rw [VariationalAnalysis.isProxRegularAtFor_iff]
  refine ⟨hlsc, hvBar, 1, zero_lt_one, 0, le_rfl, fun x _ x' _ _ v hv ↦ ?_⟩
  have hv_sub : v ∈ TauCeti.subdifferential (innerₗ E) ψ x := by
    have h1 := hv.1
    rwa [NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper hccp]
      at h1
  rcases eq_or_ne (ψ x') ⊤ with hx' | hx'
  · rw [hx']; exact le_top
  · have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv_sub hx'
    simp only [innerₗ_apply_apply] at hle; rw [real_inner_comm] at hle
    rw [← EReal.coe_toReal hx' (hψ.ne_bot x'), EReal.coe_le_coe_iff]
    linarith

private lemma isSubdiffContinuousAt_of_isGammaZero {ψ : E → EReal} {xStar : E}
    (hψ : IsGammaZero ψ) (hx : ψ xStar ≠ ⊤) :
    VariationalAnalysis.IsSubdiffContinuousAt ψ xStar := by
  have hccp : NonsmoothOptimization.IsClosedConvexProper ψ :=
    NonsmoothOptimization.isClosedConvexProper_iff.2
      ⟨hψ.isProper, hψ.lowerSemicontinuous, hψ.convex_epigraph⟩
  rw [VariationalAnalysis.isSubdiffContinuousAt_iff]
  intro vBar hvBar
  rw [VariationalAnalysis.isSubdiffContinuousAtFor_iff]
  refine ⟨hvBar, fun x v hv hx_lim hv_lim ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  have hlow_lt : (((ψ xStar).toReal - ε : ℝ) : EReal) < ψ xStar := by
    conv_rhs => rw [← EReal.coe_toReal hx (hψ.ne_bot xStar)]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hlsc_ev : ∀ᶠ n in atTop, (((ψ xStar).toReal - ε : ℝ) : EReal) < ψ (x n) :=
    hx_lim.eventually (hψ.lowerSemicontinuous xStar _ hlow_lt)
  have hinner_lim : Tendsto (fun n ↦ ⟪v n, xStar - x n⟫_ℝ) atTop (𝓝 0) := by
    simpa using hv_lim.inner ((tendsto_const_nhds (x := xStar)).sub hx_lim)
  have hinner_ev : ∀ᶠ n in atTop, |⟪v n, xStar - x n⟫_ℝ| < ε := by
    simpa [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.1 hinner_lim ε hε
  filter_upwards [hlsc_ev, hinner_ev] with n hn_lsc hn_in
  have hvn : v n ∈ TauCeti.subdifferential (innerₗ E) ψ (x n) := by
    have h1 := hv n
    rwa [NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper hccp]
      at h1
  have hxn_top : ψ (x n) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hvn
  rw [← EReal.coe_toReal hxn_top (hψ.ne_bot (x n)), EReal.coe_lt_coe_iff] at hn_lsc
  have hup := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hvn hx
  simp only [innerₗ_apply_apply] at hup; rw [real_inner_comm] at hup
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [(abs_lt.1 hn_in).1]⟩

private lemma eventually_mem_of_tendsto_toReal_of_isProxRegularAt [FiniteDimensional ℝ E]
    {ψ : E → EReal} {M : Set E} {xStar vBar : E}
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hprox : VariationalAnalysis.IsProxRegularAt ψ xStar)
    (hri : vBar ∈ intrinsicInterior ℝ (VariationalAnalysis.innerLimitingSubdiff ψ xStar))
    {x v : ℕ → E} (hx : Tendsto x atTop (𝓝 xStar))
    (hfx : Tendsto (fun n ↦ (ψ (x n)).toReal) atTop (𝓝 (ψ xStar).toReal))
    (hv : ∀ᶠ n in atTop, v n ∈ VariationalAnalysis.innerLimitingSubdiff ψ (x n))
    (hvt : Tendsto v atTop (𝓝 vBar)) :
    ∀ᶠ n in atTop, x n ∈ M := by
  by_contra hnot
  obtain ⟨φ, hφ_mono, hφ_prop⟩ :=
    Filter.extraction_of_frequently_atTop ((Filter.not_eventually.1 hnot).and_eventually hv)
  let x₁ : ℕ → E := x ∘ φ; let v₁ : ℕ → E := v ∘ φ
  have hx₁_not : ∀ n, x₁ n ∉ M := fun n ↦ (hφ_prop n).1
  have hv₁_mem : ∀ n, v₁ n ∈ VariationalAnalysis.innerLimitingSubdiff ψ (x₁ n) :=
    fun n ↦ (hφ_prop n).2
  have hx₁ : Tendsto x₁ atTop (𝓝 xStar) := hx.comp hφ_mono.tendsto_atTop
  have hv₁ : Tendsto v₁ atTop (𝓝 vBar) := hvt.comp hφ_mono.tendsto_atTop
  have hfx₁ : Tendsto (fun n ↦ (ψ (x₁ n)).toReal) atTop (𝓝 (ψ xStar).toReal) :=
    hfx.comp hφ_mono.tendsto_atTop
  obtain ⟨U, hU, hxU, d, hM, g, hg, hfg⟩ := hps.exists_isEmbeddedSubmanifold_and_contDiffOn
  obtain ⟨V, C, hV_open, hC_closed, hMU_eq⟩ := hM.isLocallyClosed
  have hxUV : xStar ∈ U ∩ V := ⟨hxU, (hMU_eq ▸ ⟨hps.mem, hxU⟩ : xStar ∈ V ∩ C).1⟩
  obtain ⟨r₁, hr₁, hball_UV⟩ := Metric.isOpen_iff.1 (hU.inter hV_open) xStar hxUV
  let r₀ : ℝ := r₁ / 2; have hr₀ : 0 < r₀ := half_pos hr₁
  have hcb_UV : Metric.closedBall xStar r₀ ⊆ U ∩ V :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hball_UV
  let K : Set E := M ∩ Metric.closedBall xStar r₀
  have hK_closed : IsClosed K := by
    have hK_eq_C : K = C ∩ Metric.closedBall xStar r₀ := by
      ext z
      refine ⟨fun ⟨hzM, hzcb⟩ ↦ ⟨(hMU_eq ▸ ⟨hzM, (hcb_UV hzcb).1⟩ : z ∈ V ∩ C).2, hzcb⟩,
        fun ⟨hzC, hzcb⟩ ↦ ⟨(hMU_eq.symm ▸ ⟨(hcb_UV hzcb).2, hzC⟩ : z ∈ M ∩ U).1, hzcb⟩⟩
    rw [hK_eq_C]; exact hC_closed.inter Metric.isClosed_closedBall
  have hxStarK : xStar ∈ K := ⟨hps.mem, Metric.mem_closedBall_self hr₀.le⟩
  choose y hyK hy_dist hy_fnorm using fun n ↦
    VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed hK_closed ⟨xStar, hxStarK⟩
      (x₁ n)
  have hxy_zero : Tendsto (fun n ↦ ‖x₁ n - y n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hx₁)
    rw [hy_dist n, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hxStarK
  have hy_lim : Tendsto y atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hxy_zero.add (tendsto_iff_norm_sub_tendsto_zero.1 hx₁))
    have htri := dist_triangle (y n) (x₁ n) xStar
    rwa [dist_eq_norm, dist_comm (y n) (x₁ n), dist_eq_norm, dist_eq_norm] at htri
  have hxy_pos : ∀ n, 0 < ‖x₁ n - y n‖ := fun n ↦
    norm_pos_iff.2 (sub_ne_zero.2 fun hEq ↦ hx₁_not n (hEq ▸ (hyK n).1))
  let u : ℕ → E := fun n ↦ (‖x₁ n - y n‖)⁻¹ • (x₁ n - y n)
  have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (hxy_pos n).ne']
  have hu_fnorm_ev :
      ∀ᶠ n in atTop, u n ∈ VariationalAnalysis.innerFrechetNormalCone M (y n) := by
    filter_upwards [hy_lim.eventually (Metric.ball_mem_nhds xStar hr₀)] with n hyn
    have hK_ball : K ∩ Metric.ball xStar r₀ = M ∩ Metric.ball xStar r₀ := by
      ext z; simp only [K, mem_inter_iff]
      exact ⟨fun ⟨⟨hzM, _⟩, hzb⟩ ↦ ⟨hzM, hzb⟩,
        fun ⟨hzM, hzb⟩ ↦ ⟨⟨hzM, Metric.ball_subset_closedBall hzb⟩, hzb⟩⟩
    rw [← VariationalAnalysis.innerFrechetNormalCone_inter_isOpen Metric.isOpen_ball hyn, ← hK_ball,
      VariationalAnalysis.innerFrechetNormalCone_inter_isOpen Metric.isOpen_ball hyn]
    exact VariationalAnalysis.smul_mem_innerFrechetNormalCone (inv_nonneg.2 (norm_nonneg _))
      (hy_fnorm n)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hu_fnorm_ev
  obtain ⟨uBar, huBar_sp, σ, hσ_mono, hu_sub⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq fun n ↦ hu_sphere (n + N₀)
  let τ : ℕ → ℕ := fun k ↦ σ k + N₀
  have hτ_tendsto : Tendsto τ atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hσ_mono.tendsto_atTop
  have hyτ_lim : Tendsto (y ∘ τ) atTop (𝓝 xStar) := hy_lim.comp hτ_tendsto
  have huBar_lnorm : uBar ∈ VariationalAnalysis.innerLimitingNormalCone M xStar :=
    VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.2
      ⟨y ∘ τ, u ∘ τ, fun k ↦ (hyK (τ k)).1, hyτ_lim, hu_sub,
        fun k ↦ hN₀ (τ k) (Nat.le_add_left N₀ (σ k))⟩
  have huBar_dir :
      uBar ∈ (affineSpan ℝ (VariationalAnalysis.innerLimitingSubdiff ψ xStar)).direction := by
    change uBar ∈
      ((affineSpan ℝ (VariationalAnalysis.innerLimitingSubdiff ψ xStar)).direction : Set E)
    rwa [hps.direction_affineSpan_eq_innerLimitingNormalCone]
  have huBar_norm : ‖uBar‖ = 1 := mem_sphere_zero_iff_norm.1 huBar_sp
  obtain ⟨_, _, ε, hε, r, _, hquad⟩ :=
    VariationalAnalysis.isProxRegularAtFor_iff.1 (hprox.for_mem (intrinsicInterior_subset hri))
  obtain ⟨δ₀, hδ₀, hδ₀_mem⟩ := Metric.eventually_nhds_iff.1
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hri huBar_dir)
  let δ : ℝ := min (δ₀ / 2) (ε / 2); have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hε)
  let wBar : E := vBar + δ • uBar
  have hwBar_mem : wBar ∈ VariationalAnalysis.innerLimitingSubdiff ψ xStar := hδ₀_mem (by
    rw [Real.dist_0_eq_abs, abs_of_pos hδ]; exact (min_le_left _ _).trans_lt (half_lt_self hδ₀))
  have hwBar_dist : dist wBar vBar < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le, huBar_norm,
      mul_one]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  obtain ⟨w, hw_mem_ev, hw_lim⟩ := exists_seq_tendsto_of_lscWithinAt
    hps.isLowerSemicontinuousSetValuedWithinAt hwBar_mem
    (Eventually.of_forall fun k ↦ (hyK (τ k)).1) hyτ_lim
  have hfyτ : Tendsto (fun k ↦ (ψ (y (τ k))).toReal) atTop (𝓝 (ψ xStar).toReal) := by
    have hEq : ∀ k, (ψ (y (τ k))).toReal = g (y (τ k)) := fun k ↦ by
      rw [hfg (y (τ k)) ⟨(hyK (τ k)).1, (hcb_UV (hyK (τ k)).2).1⟩, EReal.toReal_coe]
    have hxStar_eq : (ψ xStar).toReal = g xStar := by
      rw [hfg xStar ⟨hps.mem, hxU⟩, EReal.toReal_coe]
    simpa only [hEq, hxStar_eq, Function.comp_def] using
      (hg.contDiffAt (hU.mem_nhds hxU)).continuousAt.tendsto.comp hyτ_lim
  have hxτ := hx₁.comp hτ_tendsto; have hvτ := hv₁.comp hτ_tendsto
  have hfxτ := hfx₁.comp hτ_tendsto; have hxyτ_zero := hxy_zero.comp hτ_tendsto
  have hev_ineq : ∀ᶠ k in atTop, ⟪w k - v₁ (τ k), u (τ k)⟫_ℝ ≤ r * ‖x₁ (τ k) - y (τ k)‖ := by
    filter_upwards [hxτ.eventually (Metric.closedBall_mem_nhds xStar hε),
      hyτ_lim.eventually (Metric.closedBall_mem_nhds xStar hε),
      hvτ.eventually (Metric.closedBall_mem_nhds vBar hε),
      hw_lim.eventually (Metric.isOpen_ball.mem_nhds hwBar_dist), hw_mem_ev,
      hfxτ.eventually (Iio_mem_nhds (lt_add_of_pos_right (ψ xStar).toReal hε)),
      hfyτ.eventually (Iio_mem_nhds (lt_add_of_pos_right (ψ xStar).toReal hε))] with
      k hxk_cb hyk_cb hvk_cb hwk_b hwk_mem hfxk_lt hfyk_lt
    have hbx := VariationalAnalysis.ne_bot_of_mem_limitingSubdiff (hv₁_mem (τ k))
    have htx := VariationalAnalysis.ne_top_of_mem_limitingSubdiff (hv₁_mem (τ k))
    have hby := VariationalAnalysis.ne_bot_of_mem_limitingSubdiff hwk_mem
    have hty := VariationalAnalysis.ne_top_of_mem_limitingSubdiff hwk_mem
    have hfxk_le : ψ (x₁ (τ k)) ≤ (((ψ xStar).toReal + ε : ℝ) : EReal) := by
      rw [← EReal.coe_toReal htx hbx, EReal.coe_le_coe_iff]; exact le_of_lt hfxk_lt
    have hfyk_le : ψ (y (τ k)) ≤ (((ψ xStar).toReal + ε : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hty hby, EReal.coe_le_coe_iff]; exact le_of_lt hfyk_lt
    have h1 := hquad (x₁ (τ k)) hxk_cb (y (τ k)) hyk_cb hfxk_le (v₁ (τ k)) ⟨hv₁_mem (τ k), hvk_cb⟩
    have h2 := hquad (y (τ k)) hyk_cb (x₁ (τ k)) hxk_cb hfyk_le (w k)
      ⟨hwk_mem, Metric.ball_subset_closedBall hwk_b⟩
    rw [← EReal.coe_toReal hty hby, EReal.coe_le_coe_iff, norm_sub_rev (y (τ k)) (x₁ (τ k))] at h1
    rw [← EReal.coe_toReal htx hbx, EReal.coe_le_coe_iff] at h2
    have hsum : ⟪w k - v₁ (τ k), x₁ (τ k) - y (τ k)⟫_ℝ ≤ r * ‖x₁ (τ k) - y (τ k)‖ ^ 2 := by
      have hinner : ⟪w k - v₁ (τ k), x₁ (τ k) - y (τ k)⟫_ℝ =
          ⟪w k, x₁ (τ k) - y (τ k)⟫_ℝ + ⟪v₁ (τ k), y (τ k) - x₁ (τ k)⟫_ℝ := by
        rw [inner_sub_left, ← neg_sub (x₁ (τ k)) (y (τ k)), inner_neg_right]; ring
      linarith
    have hpos := hxy_pos (τ k)
    simpa only [u, Function.comp_apply, inner_smul_right,
      show (‖x₁ (τ k) - y (τ k)‖)⁻¹ * (r * ‖x₁ (τ k) - y (τ k)‖ ^ 2) =
        r * ‖x₁ (τ k) - y (τ k)‖ by field_simp [hpos.ne']] using
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)
  have hlhs : Tendsto (fun k ↦ ⟪w k - v₁ (τ k), u (τ k)⟫_ℝ) atTop (𝓝 δ) := by
    have htarget : ⟪wBar - vBar, uBar⟫_ℝ = δ := by
      rw [show wBar - vBar = δ • uBar from add_sub_cancel_left vBar (δ • uBar),
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, huBar_norm, one_pow,
        mul_one]
    rw [← htarget]; exact Tendsto.inner (hw_lim.sub hvτ) hu_sub
  have hrhs : Tendsto (fun k ↦ r * ‖x₁ (τ k) - y (τ k)‖) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul hxyτ_zero
  linarith [le_of_tendsto_of_tendsto hlhs hrhs hev_ineq]

variable [FiniteDimensional ℝ E]

/-- Active-manifold identification equivalence for composite functions `F = f + Ψ` where `f` is
locally differentiable with gradient continuous at `xStar` and `Ψ` is prox-regular and partly
smooth at `xStar` relative to `M`. -/
theorem lemma_identify0 {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E}
    {xStar : E} {x : ℕ → E}
    (hgrad : ∀ᶠ y in 𝓝 xStar, HasFDerivAt f (innerSL ℝ (grad y)) y)
    (hcont : ContinuousAt grad xStar)
    (hprox : VariationalAnalysis.IsProxRegularAt ψ xStar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : SatisfiesLimitingNondegeneracy f ψ xStar)
    (hx : Tendsto x atTop (𝓝 xStar))
    (hval : Tendsto (fun t ↦ TauCeti.compositeObj f ψ (x t)) atTop
      (𝓝 (TauCeti.compositeObj f ψ xStar)))
    (hfin : ∀ᶠ t in atTop, ψ (x t) ≠ ⊥ ∧ ψ (x t) ≠ ⊤) :
    (Tendsto (fun t ↦ Metric.infDist (0 : E)
        (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f ψ) (x t)))
        atTop (𝓝 0) ∧
      ∀ᶠ t in atTop,
        (VariationalAnalysis.innerLimitingSubdiff
          (TauCeti.erealCompositeObj f ψ) (x t)).Nonempty) ↔
      ∀ᶠ t in atTop, x t ∈ M := by
  have hf_cont : ContinuousAt f xStar := hgrad.self_of_nhds.continuousAt
  have hf_lim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f xStar)) := hf_cont.tendsto.comp hx
  have hval_ψ : Tendsto (fun t ↦ (ψ (x t)).toReal) atTop (𝓝 (ψ xStar).toReal) := by
    have hsub := hval.sub hf_lim
    rw [TauCeti.compositeObj_def, add_sub_cancel_left] at hsub
    exact hsub.congr fun t ↦ by rw [TauCeti.compositeObj_def, add_sub_cancel_left]
  have hnod' :
      -grad xStar ∈ intrinsicInterior ℝ (VariationalAnalysis.innerLimitingSubdiff ψ xStar) :=
    (satisfiesLimitingNondegeneracy_iff_neg_grad_mem hgrad hcont).mp hnod
  have hF_comm : TauCeti.erealCompositeObj f ψ = fun y ↦ ψ y + (f y : EReal) :=
    funext fun y ↦ by rw [TauCeti.erealCompositeObj_def, add_comm]
  rw [← exists_tendsto_mem_iff_tendsto_infDist_zero]
  constructor
  · rintro ⟨w, hw_mem, hw_lim⟩
    by_contra hnotM
    have hfreq : ∃ᶠ t in atTop, x t ∉ M := Filter.not_eventually.1 hnotM
    obtain ⟨U, hU, hxU, _, hsub, _, _, _⟩ := hps.exists_isEmbeddedSubmanifold_and_contDiffOn
    obtain ⟨V, W, hV_open, hW_closed, hMU_eq⟩ := hsub.isLocallyClosed
    have hxV : xStar ∈ V := by
      have hmem : xStar ∈ V ∩ W := hMU_eq ▸ (⟨hps.mem, hxU⟩ : xStar ∈ M ∩ U)
      exact hmem.1
    let D : Set E := interior {z | HasFDerivAt f (innerSL ℝ (grad z)) z}
    have hD_open : IsOpen D := isOpen_interior
    have hxD : xStar ∈ D := mem_interior_iff_mem_nhds.2 hgrad
    let O : Set E := V ∩ U
    have hO_open : IsOpen O := hV_open.inter hU
    have hO_sdiff_open : IsOpen (O \ M) := by
      have hEq : O \ M = O ∩ Wᶜ := by
        ext z
        constructor
        · rintro ⟨⟨hzV, hzU⟩, hzM⟩
          refine ⟨⟨hzV, hzU⟩, fun hzW ↦ hzM ?_⟩
          have hmem : z ∈ M ∩ U := hMU_eq.symm ▸ (⟨hzV, hzW⟩ : z ∈ V ∩ W)
          exact hmem.1
        · rintro ⟨⟨hzV, hzU⟩, hzW⟩
          refine ⟨⟨hzV, hzU⟩, fun hzM ↦ hzW ?_⟩
          have hmem : z ∈ V ∩ W := hMU_eq ▸ (⟨hzM, hzU⟩ : z ∈ M ∩ U)
          exact hmem.2
      rw [hEq]
      exact hO_open.inter hW_closed.isOpen_compl
    have hx_OD : ∀ᶠ t in atTop, x t ∈ O ∩ D :=
      hx.eventually ((hO_open.inter hD_open).mem_nhds ⟨⟨hxV, hxU⟩, hxD⟩)
    obtain ⟨σ, hσ_mono, hσ_prop⟩ := Filter.extraction_of_frequently_atTop
      (hfreq.and_eventually (hw_mem.and (hfin.and hx_OD)))
    have hσ_top : Tendsto σ atTop atTop := hσ_mono.tendsto_atTop
    have hpick : ∀ k : ℕ, ∃ (y : E) (ζ : E →L[ℝ] ℝ),
        y ∉ M ∧
        HasFDerivAt f (innerSL ℝ (grad y)) y ∧
        dist y (x (σ k)) < (1 : ℝ) / ((k : ℝ) + 1) ∧
        dist (TauCeti.erealCompositeObj f ψ y).toReal
          (TauCeti.erealCompositeObj f ψ (x (σ k))).toReal < (1 : ℝ) / ((k : ℝ) + 1) ∧
        dist ζ (innerSL ℝ (w (σ k))) < (1 : ℝ) / ((k : ℝ) + 1) ∧
        ζ ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ ψ z + (f z : EReal)) y := by
      intro k
      have hk_notM : x (σ k) ∉ M := (hσ_prop k).1
      have hk_w : w (σ k) ∈
          VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f ψ) (x (σ k)) :=
        (hσ_prop k).2.1
      have hk_O : x (σ k) ∈ O := (hσ_prop k).2.2.2.1
      have hk_D : x (σ k) ∈ D := (hσ_prop k).2.2.2.2
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hF_comm,
        VariationalAnalysis.mem_limitingSubdiff_iff] at hk_w
      rcases hk_w with ⟨_, _, u, η, hmem_u, hu_lim, hu_val, hη_lim⟩
      have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      have h1 : ∀ᶠ n in atTop, u n ∈ O \ M :=
        hu_lim.eventually (hO_sdiff_open.mem_nhds ⟨hk_O, hk_notM⟩)
      have h2 : ∀ᶠ n in atTop, u n ∈ D := hu_lim.eventually (hD_open.mem_nhds hk_D)
      have h3 : ∀ᶠ n in atTop, dist (u n) (x (σ k)) < (1 : ℝ) / ((k : ℝ) + 1) :=
        hu_lim.eventually (Metric.ball_mem_nhds _ hpos)
      have h4 : ∀ᶠ n in atTop,
          dist (ψ (u n) + (f (u n) : EReal)).toReal
            (ψ (x (σ k)) + (f (x (σ k)) : EReal)).toReal < (1 : ℝ) / ((k : ℝ) + 1) :=
        hu_val.eventually (Metric.ball_mem_nhds _ hpos)
      have h5 : ∀ᶠ n in atTop, dist (η n) (innerSL ℝ (w (σ k))) < (1 : ℝ) / ((k : ℝ) + 1) :=
        hη_lim.eventually (Metric.ball_mem_nhds _ hpos)
      obtain ⟨N, hN1, hN2, hN3, hN4, hN5⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
      refine ⟨u N, η N, hN1.2, interior_subset hN2, hN3, ?_, hN5, hmem_u N⟩
      simpa [hF_comm] using hN4
    choose y ζ hy_notM hy_grad hy_dist hy_val hy_sub hy_frech using hpick
    have hxσ_lim : Tendsto (fun k ↦ x (σ k)) atTop (𝓝 xStar) := hx.comp hσ_top
    have hy_lim : Tendsto y atTop (𝓝 xStar) := tendsto_of_dist_lt_one_div hy_dist hxσ_lim
    have hψ_frech : ∀ k,
        ζ k - innerSL ℝ (grad (y k)) ∈ VariationalAnalysis.frechetSubdiff ψ (y k) := fun k ↦
      (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt (hy_grad k)).1 (hy_frech k)
    let v : ℕ → E := fun k ↦ (InnerProductSpace.toDual ℝ E).symm (ζ k) - grad (y k)
    have hv_mem : ∀ k, v k ∈ VariationalAnalysis.innerLimitingSubdiff ψ (y k) := fun k ↦ by
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
      refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff ψ (y k) ?_
      have hEq : innerSL ℝ (v k) = ζ k - innerSL ℝ (grad (y k)) := by
        simp only [v, map_sub, innerSL_toDual_symm]
      rw [hEq]
      exact hψ_frech k
    have hζ_lim : Tendsto ζ atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
      have hwσ_lim : Tendsto (fun k ↦ innerSL ℝ (w (σ k))) atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
        simpa [Function.comp_def] using
          ((innerSL ℝ (E := E)).continuous.tendsto (0 : E)).comp (hw_lim.comp hσ_top)
      exact tendsto_of_dist_lt_one_div hy_sub hwσ_lim
    have hv_lim : Tendsto v atTop (𝓝 (-grad xStar)) := by
      have hdual_lim :
          Tendsto (fun k ↦ (InnerProductSpace.toDual ℝ E).symm (ζ k)) atTop (𝓝 (0 : E)) := by
        simpa [Function.comp_def] using
          ((InnerProductSpace.toDual ℝ E).symm.continuous.tendsto 0).comp hζ_lim
      simpa [v] using hdual_lim.sub (hcont.tendsto.comp hy_lim)
    have hF_xσ_lim :
        Tendsto (fun k ↦ (TauCeti.erealCompositeObj f ψ (x (σ k))).toReal) atTop
          (𝓝 (TauCeti.compositeObj f ψ xStar)) := by
      refine (hval.comp hσ_top).congr fun k ↦ ?_
      have hfk := (hσ_prop k).2.2.1
      rw [Function.comp_apply, TauCeti.erealCompositeObj_eq_coe_compositeObj hfk.1 hfk.2,
        EReal.toReal_coe]
    have hF_y_lim :
        Tendsto (fun k ↦ (TauCeti.erealCompositeObj f ψ (y k)).toReal) atTop
          (𝓝 (TauCeti.compositeObj f ψ xStar)) :=
      tendsto_of_dist_lt_one_div hy_val hF_xσ_lim
    have hy_ψ_val : Tendsto (fun k ↦ (ψ (y k)).toReal) atTop (𝓝 (ψ xStar).toReal) := by
      have hsub := hF_y_lim.sub (hf_cont.tendsto.comp hy_lim)
      rw [TauCeti.compositeObj_def, add_sub_cancel_left] at hsub
      refine hsub.congr fun k ↦ ?_
      have hfk : ψ (y k) ≠ ⊥ ∧ ψ (y k) ≠ ⊤ := ⟨(hψ_frech k).1, (hψ_frech k).2.1⟩
      rw [Function.comp_apply, TauCeti.erealCompositeObj_eq_coe_compositeObj hfk.1 hfk.2,
        EReal.toReal_coe, TauCeti.compositeObj_def, add_sub_cancel_left]
    have hmem_ev := eventually_mem_of_tendsto_toReal_of_isProxRegularAt
      hps hprox hnod' hy_lim hy_ψ_val (Eventually.of_forall hv_mem) hv_lim
    obtain ⟨k, hk⟩ := hmem_ev.exists
    exact hy_notM k hk
  · intro hxM
    obtain ⟨v, hv_mem, hv_lim⟩ := exists_seq_tendsto_of_lscWithinAt
      hps.isLowerSemicontinuousSetValuedWithinAt (intrinsicInterior_subset hnod') hxM hx
    have hx_within : Tendsto x atTop (𝓝[M] xStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx hxM
    have hreg_ev := hx_within.eventually hps.eventually_regular
    have hgrad_ev : ∀ᶠ t in atTop, HasFDerivAt f (innerSL ℝ (grad (x t))) (x t) :=
      hx.eventually hgrad
    refine ⟨fun t ↦ grad (x t) + v t, ?_, ?_⟩
    · filter_upwards [hv_mem, hreg_ev, hgrad_ev] with t hvt hreg hgt
      have hvf : v t ∈ VariationalAnalysis.innerFrechetSubdiff ψ (x t) :=
        hreg.2.2.2 ▸ hvt
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff] at hvf
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hF_comm]
      refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ (x t) ?_
      rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hgt]
      simpa [map_add] using hvf
    · simpa using (hcont.tendsto.comp hx).add hv_lim

/-- Active-manifold identification for a `Γ₀` regularizer `ψ` without requiring separate value
convergence `F(x^t) → F(x*)`, deduced from convex prox-regularity, subdifferential continuity, and
`lemma_identify0`. -/
theorem lemma_identify {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E}
    {xStar : E} {x : ℕ → E}
    (hgrad : ∀ᶠ y in 𝓝 xStar, HasFDerivAt f (innerSL ℝ (grad y)) y)
    (hcont : ContinuousAt grad xStar)
    (hψ : IsGammaZero ψ)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : SatisfiesNondegeneracy grad ψ xStar)
    (hx : Tendsto x atTop (𝓝 xStar))
    (hinf : Tendsto (fun t ↦ Metric.infDist (0 : E) (compositeSubdiff grad ψ (x t)))
      atTop (𝓝 0))
    (hne : ∀ᶠ t in atTop, (compositeSubdiff grad ψ (x t)).Nonempty) :
    ∀ᶠ t in atTop, x t ∈ M := by
  obtain ⟨g, hg_mem, hg_lim⟩ := exists_tendsto_mem_iff_tendsto_infDist_zero.2 ⟨hinf, hne⟩
  let v : ℕ → E := fun t ↦ g t - grad (x t)
  have hv_mem : ∀ᶠ t in atTop, v t ∈ TauCeti.subdifferential (innerₗ E) ψ (x t) :=
    hg_mem.mono fun t ht ↦ mem_compositeSubdiff_iff.mp ht
  have hv_lim : Tendsto v atTop (𝓝 (-grad xStar)) := by
    simpa [v] using hg_lim.sub (hcont.tendsto.comp hx)
  have hψxStar : ψ xStar ≠ ⊤ := (hps.eventually_regular.self_of_nhdsWithin hps.mem).2.1
  have hccp : NonsmoothOptimization.IsClosedConvexProper ψ :=
    NonsmoothOptimization.isClosedConvexProper_iff.2
      ⟨hψ.isProper, hψ.lowerSemicontinuous, hψ.convex_epigraph⟩
  have hprox : VariationalAnalysis.IsProxRegularAt ψ xStar :=
    isProxRegularAt_of_isGammaZero hψ hψxStar
  have hsub : VariationalAnalysis.IsSubdiffContinuousAt ψ xStar :=
    isSubdiffContinuousAt_of_isGammaZero hψ hψxStar
  have hv_lim_mem : ∀ᶠ t in atTop, v t ∈ VariationalAnalysis.innerLimitingSubdiff ψ (x t) :=
    hv_mem.mono fun t ht ↦ by
      rwa [NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
        hccp (x t)]
  have hvBar_mem : -grad xStar ∈ VariationalAnalysis.innerLimitingSubdiff ψ xStar := by
    rw [NonsmoothOptimization.innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper
      hccp xStar]
    exact intrinsicInterior_subset
      (satisfiesNondegeneracy_iff_neg_grad_mem_intrinsicInterior.mp hnod)
  have hψ_val : Tendsto (fun t ↦ (ψ (x t)).toReal) atTop (𝓝 (ψ xStar).toReal) :=
    (hsub.for_mem hvBar_mem).tendsto_toReal hv_lim_mem hx hv_lim
  have hfin : ∀ᶠ t in atTop, ψ (x t) ≠ ⊥ ∧ ψ (x t) ≠ ⊤ :=
    hv_mem.mono fun t ht ↦
      ⟨hψ.ne_bot (x t), TauCeti.ne_top_of_mem_subdifferential (innerₗ E) ht⟩
  have hf_lim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f xStar)) :=
    hgrad.self_of_nhds.continuousAt.tendsto.comp hx
  have hval : Tendsto (fun t ↦ TauCeti.compositeObj f ψ (x t)) atTop
      (𝓝 (TauCeti.compositeObj f ψ xStar)) := by
    simpa only [TauCeti.compositeObj_def] using hf_lim.add hψ_val
  have hnod_lim : SatisfiesLimitingNondegeneracy f ψ xStar :=
    (satisfiesLimitingNondegeneracy_iff_satisfiesNondegeneracy hgrad hcont hψ).2 hnod
  have hF_comm : TauCeti.erealCompositeObj f ψ = fun y ↦ ψ y + (f y : EReal) :=
    funext fun y ↦ by rw [TauCeti.erealCompositeObj_def, add_comm]
  have hg_lim_mem : ∀ᶠ t in atTop,
      g t ∈ VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f ψ) (x t) := by
    filter_upwards [hv_mem, hx.eventually hgrad] with t hvt hgt
    have hvf : v t ∈ VariationalAnalysis.innerFrechetSubdiff ψ (x t) := by
      rwa [NonsmoothOptimization.innerFrechetSubdiff_eq_subdifferential_of_isClosedConvexProper
        hccp (x t)]
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff] at hvf
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hF_comm]
    refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ (x t) ?_
    rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hgt]
    simpa [v, map_sub] using hvf
  exact (lemma_identify0 hgrad hcont hprox hps hnod_lim hx hval hfin).mp
    (exists_tendsto_mem_iff_tendsto_infDist_zero.1 ⟨g, hg_lim_mem, hg_lim⟩)

/-- Sequence form of convex active-manifold identification: any convergent sequence `x t → xStar`
carrying composite subgradients `g t ∈ ∂F(x t)` with `g t → 0` eventually lies in `M`. -/
theorem eventually_mem_of_exists_tendsto_mem_compositeSubdiff
    {f : E → ℝ} {grad : E → E} {ψ : E → EReal} {M : Set E} {xStar : E} {x : ℕ → E}
    (hgrad : ∀ᶠ y in 𝓝 xStar, HasFDerivAt f (innerSL ℝ (grad y)) y)
    (hcont : ContinuousAt grad xStar)
    (hψ : IsGammaZero ψ)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M xStar)
    (hnod : SatisfiesNondegeneracy grad ψ xStar)
    (hx : Tendsto x atTop (𝓝 xStar))
    (hg : ∃ g : ℕ → E, (∀ᶠ t in atTop, g t ∈ compositeSubdiff grad ψ (x t)) ∧
      Tendsto g atTop (𝓝 0)) :
    ∀ᶠ t in atTop, x t ∈ M := by
  obtain ⟨hinf, hne⟩ := exists_tendsto_mem_iff_tendsto_infDist_zero.1 hg
  exact lemma_identify hgrad hcont hψ hps hnod hx hinf hne

end IdentificationCriteria

end Papers.arxiv_2012_02522
