module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, "Optimal
   management of harvested population at the edge of extinction", arXiv:2007.11785v1,
   https://arxiv.org/abs/2007.11785v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_11785.GalerkinPMP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.L2Space

/-!
# One-Dimensional Reduced Galerkin System, Phase-Line Separatrix, and Control Saturation

Formalizes Sections 4.3 and 4.5 of `arXiv:2007.11785v1`:

- The `N = 1` scalar Galerkin reduction (eq. (4.5)), projected
  harvesting map `g_ε(X) = ⟪ρ_ε(X e₁), e₁⟫` and derivative `k_ε(X) = ⟪ρ'_ε(X e₁) e₁, e₁⟫`,
  `C¹` regularity via differentiation under the integral sign, plateau and normalization
  properties, and the 1D PMP two-point boundary value problem derived directly from
  `galerkin_pmp_necessity`.
- Exact analysis and compiling counterexamples for two discrepancies in Section 4.3 of
  `arXiv:2007.11785v1`: the plateau value of `g_ε` on `[ε / min e₁, ∞)` and the sign and missing
  costate factor in the 1D costate equation of eq. (4.7).
- Section 4.5 phase-line convergence and separatrix dichotomy for the autonomous projected KPPH
  equation eq. (4.10), the critical safe reserve fraction `\underline{\alpha}`
  (eq. (4.11)), and constraint-inactivity saturation above `\overline{\alpha}` for
  uniform reserve bounds eq. (2.23)–eq. (4.4).

## Main declarations

- `reducedHarvestFunc`, `reducedHarvestDeriv`, `reducedGalerkinField`, `reducedCostateField`,
  `reducedCoordCost`, `galerkinField_one_eq_reduced`, `galerkinCostateField_one_eq_reduced`,
  `galerkinCoordCost_one_eq_reduced`, `hasDerivAt_reducedHarvestFunc`,
  `continuous_reducedHarvestDeriv`, `contDiff_reducedHarvestFunc`, `reducedHarvestDeriv_nonneg`,
  `reducedHarvestFunc_eq_zero_of_nonpos`, `reducedHarvestFunc_eq_integral_of_ge`,
  `isHarvestingFunc_normalized_reducedHarvestFunc`, `reduced_pmp_bvp_necessity`.
- `paperReducedHarvestFunc`, `integral_lt_one_of_sq_integral_eq_one`, `unitIntervalOpen`,
  `erratum2WitnessMode`, `erratum2_paperReducedHarvestFunc_not_continuous`,
  `erratum2_paperReducedHarvestFunc_not_isHarvestingFunc`.
- `paperReducedCostateField`, `reducedCostateField_sub_paperReducedCostateField`,
  `reducedHarvestDeriv_sinHarvestFunc_const_one`,
  `erratum3_paperReducedCostateField_ne_galerkinCostateField`,
  `erratum3_paperReducedCostateField_sub_at_one`.
- `reducedAutonField`, `contDiff_reducedAutonField`, `tendsto_of_mem_Ioo_neg`,
  `tendsto_of_mem_Ioo_pos`, `tendsto_of_gt_neg`, `reduced_kpph_separatrix_dichotomy`,
  `criticalSafeAlpha`, `lt_criticalSafeAlpha_imp_le`, `gt_criticalSafeAlpha_imp_gt`,
  `criticalSafeAlpha_mem_Icc`, `uniformReserveBound`, `unsupervisedRelease_uniformReserveBound`,
  `galerkinControlLaw_eq_unconstrained_of_alpha_ge`, `galerkinControlLaw_saturates_of_alpha_ge`.

## Source correspondence

Formalizes Sections 4.3 and 4.5 of `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`, lines 849–898 and 1024–1103):

- eq. (4.5): `reducedGalerkinField`, `galerkinField_one_eq_reduced`,
  `reducedHarvestFunc`, `hasDerivAt_reducedHarvestFunc`, `contDiff_reducedHarvestFunc`,
  `isHarvestingFunc_normalized_reducedHarvestFunc`.
- eq. (4.7): `reducedCostateField`, `galerkinCostateField_one_eq_reduced`,
  `reducedHarvestDeriv`, `reduced_pmp_bvp_necessity`.
- eq. (4.10): `reducedAutonField`, `tendsto_of_mem_Ioo_neg`,
  `tendsto_of_mem_Ioo_pos`, `tendsto_of_gt_neg`, `reduced_kpph_separatrix_dichotomy`.
- eq. (4.11), eq. (2.23), eq. (4.4), Section 4.5 (`\overline{\alpha}`):
  `criticalSafeAlpha`, `lt_criticalSafeAlpha_imp_le`, `gt_criticalSafeAlpha_imp_gt`,
  `uniformReserveBound`, `unsupervisedRelease_uniformReserveBound`,
  `galerkinControlLaw_eq_unconstrained_of_alpha_ge`, `galerkinControlLaw_saturates_of_alpha_ge`.

## Formalization notes

Two formulas in Section 4.3 of `arXiv:2007.11785v1` (`KPP_optimal_control_arXiv.tex`) require
correction to match the `N = 1` Galerkin projection and PMP equations:

1. **Plateau value of `g_ε` (`KPP_optimal_control_arXiv.tex`, lines 867–874):** For
   `X ≥ ε / min e₁`, `⟨ρ_ε(X e₁), e₁⟩ = ∫_Ω e₁` rather than `1`. On a unit-volume domain with
   `‖e₁‖_{L²(Ω)} = 1` and non-constant `e₁`, Cauchy–Schwarz gives `∫_Ω e₁ < 1`
   (`integral_lt_one_of_sq_integral_eq_one`), so setting the upper branch to `1` creates a jump
   discontinuity at `X = ε / min e₁` (`erratum2_paperReducedHarvestFunc_not_continuous`).
   Normalizing by `(∫_Ω e₁)⁻¹` yields `IsHarvestingFunc (ε / e₁Min)`
   (`isHarvestingFunc_normalized_reducedHarvestFunc`).
2. **1D costate equation (`KPP_optimal_control_arXiv.tex`, line 887, eq. (4.7)):**
   Specializing eq. (3.21) to `N = 1` gives `+ δ z* k_ε(X*)`
   (`galerkinCostateField_one_eq_reduced`, `reduced_pmp_bvp_necessity`), whereas line 887 prints
   `- δ k_ε(X*)`, omitting `z*` and inverting the sign
   (`erratum3_paperReducedCostateField_ne_galerkinCostateField`).
-/

@[expose] public section

namespace Papers.arxiv_2007_11785

open MeasureTheory Set Filter TopologicalSpace Matrix
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### One-dimensional Galerkin reduction, `g_ε`, `k_ε`, and 1D PMP BVP -/

section ReducedGalerkin

variable {d K : ℕ}

/-- Projected scalar harvesting term `g_ε(X) = ⟪ρ(X e₁), e₁⟫_{L²(Ω)}` of the `N = 1` Galerkin
system. -/
noncomputable def reducedHarvestFunc (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ → ℝ) (e₁ : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ρ (X * e₁ x) * e₁ x

theorem reducedHarvestFunc_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ → ℝ) (e₁ : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ) :
    reducedHarvestFunc Ω ρ e₁ X =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ρ (X * e₁ x) * e₁ x := rfl

/-- Derivative integral `k_ε(X) = ⟪ρ'(X e₁) e₁, e₁⟫_{L²(Ω)}` of `reducedHarvestFunc`. -/
noncomputable def reducedHarvestDeriv (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ → ℝ) (e₁ : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), deriv ρ (X * e₁ x) * (e₁ x) ^ 2

theorem reducedHarvestDeriv_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ → ℝ) (e₁ : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ) :
    reducedHarvestDeriv Ω ρ e₁ X =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), deriv ρ (X * e₁ x) * (e₁ x) ^ 2 := rfl

/-- Controlled scalar Galerkin vector field
`X (a - b X) - δ g(X) + ∑ j, d_j Γ_j` (eq. (4.5)). -/
def reducedGalerkinField (a b δ : ℝ) (g : ℝ → ℝ) (dVec : Fin K → ℝ)
    (X : ℝ) (Γ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  X * (a - b * X) - δ * g X + ∑ j : Fin K, dVec j * Γ j

theorem reducedGalerkinField_def (a b δ : ℝ) (g : ℝ → ℝ) (dVec : Fin K → ℝ)
    (X : ℝ) (Γ : EuclideanSpace ℝ (Fin K)) :
    reducedGalerkinField a b δ g dVec X Γ =
      X * (a - b * X) - δ * g X + ∑ j : Fin K, dVec j * Γ j := rfl

/-- Corrected 1D costate vector field `-(X - P₁) - z (a - 2 b X) + δ z k(X)` obtained by
specializing `galerkinCostateField` (eq. (3.21)) to `N = 1`. -/
def reducedCostateField (a b δ : ℝ) (k : ℝ → ℝ) (P₁ X z : ℝ) : ℝ :=
  -(X - P₁) - z * (a - 2 * b * X) + δ * z * k X

theorem reducedCostateField_def (a b δ : ℝ) (k : ℝ → ℝ) (P₁ X z : ℝ) :
    reducedCostateField a b δ k P₁ X z =
      -(X - P₁) - z * (a - 2 * b * X) + δ * z * k X := rfl

/-- Scalar 1D Galerkin coordinate cost functional
`(1 / 2) ∫_τ^T (X(t) - P₁)² dt + (κ / 2) ∫_τ^T ‖Γ(t)‖² dt`. -/
noncomputable def reducedCoordCost (τ T κ P₁ : ℝ) (X : ℝ → ℝ)
    (Γ : ℝ → EuclideanSpace ℝ (Fin K)) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in τ..T, (X t - P₁) ^ 2) + (κ / 2) * (∫ t in τ..T, ‖Γ t‖ ^ 2)

theorem reducedCoordCost_def (τ T κ P₁ : ℝ) (X : ℝ → ℝ)
    (Γ : ℝ → EuclideanSpace ℝ (Fin K)) :
    reducedCoordCost τ T κ P₁ X Γ =
      (1 / 2 : ℝ) * (∫ t in τ..T, (X t - P₁) ^ 2) + (κ / 2) * (∫ t in τ..T, ‖Γ t‖ ^ 2) := rfl

/-- The `N = 1` specialization of `galerkinField` coincides with `reducedGalerkinField` for
`a = -λ₁`, `b = -B₁₁¹`, `g = reducedHarvestFunc`, and `d_j = M_{j1}`. -/
theorem galerkinField_one_eq_reduced (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin 1 → ℝ) (B : Fin 1 → Fin 1 → Fin 1 → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ) (M : Matrix (Fin K) (Fin 1) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) (Γ : EuclideanSpace ℝ (Fin K)) :
    galerkinField Ω lam B δ ρ e M ξ Γ 0 =
      reducedGalerkinField (-lam 0) (-B 0 0 0) δ (reducedHarvestFunc Ω ρ (e 0))
        (fun j ↦ M j 0) (ξ 0) Γ := by
  simp only [galerkinField_apply, reducedGalerkinField_def, reducedHarvestFunc_def,
    Fin.sum_univ_one]
  ring

/-- The `N = 1` specialization of `galerkinCostateField` coincides with `reducedCostateField`
(including the exact `+ δ z k_ε(X)` harvesting-derivative term). -/
theorem galerkinCostateField_one_eq_reduced (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (lam : Fin 1 → ℝ) (B : Fin 1 → Fin 1 → Fin 1 → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (e : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ) (P ξ z : EuclideanSpace ℝ (Fin 1)) :
    galerkinCostateField Ω lam B δ ρ e P ξ z 0 =
      reducedCostateField (-lam 0) (-B 0 0 0) δ (reducedHarvestDeriv Ω ρ (e 0))
        (P 0) (ξ 0) (z 0) := by
  simp only [galerkinCostateField_apply, reducedCostateField_def, reducedHarvestDeriv_def,
    Fin.sum_univ_one, ↓reduceIte]
  have hint :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          deriv ρ (ξ 0 * e 0 x) * e 0 x * e 0 x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          deriv ρ (ξ 0 * e 0 x) * (e 0 x) ^ 2 :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun _ _ ↦ by ring
  rw [hint]
  ring

/-- The `N = 1` specialization of `galerkinCoordCost` coincides with `reducedCoordCost`. -/
theorem galerkinCoordCost_one_eq_reduced (τ T κ : ℝ) (P : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ → EuclideanSpace ℝ (Fin 1)) (Γ : ℝ → EuclideanSpace ℝ (Fin K)) :
    galerkinCoordCost τ T κ P ξ Γ = reducedCoordCost τ T κ (P 0) (fun t ↦ ξ t 0) Γ := by
  rw [galerkinCoordCost_def, reducedCoordCost_def]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs]

/-- Differentiation under the integral sign: the derivative of `reducedHarvestFunc Ω ρ e₁` at `X`
is `reducedHarvestDeriv Ω ρ e₁ X` whenever `Ω` has finite volume, `ρ` is a harvesting function
with `0 ≤ ε`, and `e₁ ∈ L²(Ω)`. -/
theorem hasDerivAt_reducedHarvestFunc {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he : MemLp e₁ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (X : ℝ) :
    HasDerivAt (reducedHarvestFunc Ω ρ e₁) (reducedHarvestDeriv Ω ρ e₁ X) X := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply_univ] using hΩ.lt_top⟩
  obtain ⟨K_ρ, hK_ρ⟩ := hρ.exists_lipschitzWith hε
  have he_int : Integrable e₁ μ := he.integrable one_le_two
  have he_sq_int : Integrable (fun x ↦ ‖e₁ x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun Y x ↦ ρ (Y * e₁ x) * e₁ x
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun Y x ↦ deriv ρ (Y * e₁ x) * (e₁ x) ^ 2
  have hF_meas : ∀ Y : ℝ, AEStronglyMeasurable (F Y) μ := fun Y ↦
    (hρ.differentiable.continuous.comp_aestronglyMeasurable
      (he.aestronglyMeasurable.const_mul Y)).mul he.aestronglyMeasurable
  have hF_int : Integrable (F X) μ := by
    refine he_int.norm.mono' (hF_meas X) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |ρ (X * e₁ x)| * ‖e₁ x‖ ≤ 1 * ‖e₁ x‖ :=
          mul_le_mul_of_nonneg_right (hρ.abs_le_one _) (norm_nonneg _)
      _ = ‖e₁ x‖ := one_mul _
  have hF'_meas : AEStronglyMeasurable (F' X) μ :=
    (hρ.continuous_deriv.comp_aestronglyMeasurable
      (he.aestronglyMeasurable.const_mul X)).mul (he.aestronglyMeasurable.pow 2)
  have hF'_bd : ∀ᵐ x ∂μ, ∀ Y ∈ (univ : Set ℝ), ‖F' Y x‖ ≤ (K_ρ : ℝ) * ‖e₁ x‖ ^ 2 :=
    Eventually.of_forall fun x Y _ ↦ by
      dsimp only [F']
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hK_ρ) (sq_nonneg _)
  have hdiff : ∀ᵐ x ∂μ, ∀ Y ∈ (univ : Set ℝ), HasDerivAt (F · x) (F' Y x) Y :=
    Eventually.of_forall fun x Y _ ↦ by
      have hlin : HasDerivAt (fun Z : ℝ ↦ Z * e₁ x) (e₁ x) Y := by
        simpa only [one_mul] using (hasDerivAt_id' Y).mul_const (e₁ x)
      exact (((hρ.differentiable (Y * e₁ x)).hasDerivAt.comp Y hlin).mul_const (e₁ x)).congr_deriv
        (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas hF'_bd (he_sq_int.const_mul (K_ρ : ℝ)) hdiff).2

/-- Continuity of `reducedHarvestDeriv Ω ρ e₁` on `ℝ` via dominated convergence. -/
theorem continuous_reducedHarvestDeriv {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he : MemLp e₁ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Continuous (reducedHarvestDeriv Ω ρ e₁) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply_univ] using hΩ.lt_top⟩
  obtain ⟨K_ρ, hK_ρ⟩ := hρ.exists_lipschitzWith hε
  have he_sq_int : Integrable (fun x ↦ ‖e₁ x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he
  refine continuous_of_dominated (bound := fun x ↦ (K_ρ : ℝ) * ‖e₁ x‖ ^ 2) ?_ ?_
    (he_sq_int.const_mul (K_ρ : ℝ)) ?_
  · intro X
    exact (hρ.continuous_deriv.comp_aestronglyMeasurable
      (he.aestronglyMeasurable.const_mul X)).mul (he.aestronglyMeasurable.pow 2)
  · intro X
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hK_ρ) (sq_nonneg _)
  · exact Eventually.of_forall fun _ ↦
      (hρ.continuous_deriv.comp (continuous_id.mul continuous_const)).mul continuous_const

/-- The projected harvesting map `reducedHarvestFunc Ω ρ e₁` is continuously differentiable
on `ℝ`. -/
theorem contDiff_reducedHarvestFunc {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he : MemLp e₁ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ContDiff ℝ 1 (reducedHarvestFunc Ω ρ e₁) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun X ↦ (hasDerivAt_reducedHarvestFunc hΩ hε hρ he X).differentiableAt, ?_⟩
  rw [show deriv (reducedHarvestFunc Ω ρ e₁) = reducedHarvestDeriv Ω ρ e₁ from
    funext fun X ↦ (hasDerivAt_reducedHarvestFunc hΩ hε hρ he X).deriv]
  exact continuous_reducedHarvestDeriv hΩ hε hρ he

/-- Nonnegativity of `reducedHarvestDeriv Ω ρ e₁` everywhere on `ℝ`. -/
theorem reducedHarvestDeriv_nonneg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    (e₁ : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℝ) :
    0 ≤ reducedHarvestDeriv Ω ρ e₁ X :=
  integral_nonneg fun x ↦ mul_nonneg (hρ.2.1 (X * e₁ x)) (sq_nonneg (e₁ x))

/-- For a.e. nonnegative `e₁` and `X ≤ 0`, `reducedHarvestFunc Ω ρ e₁ X = 0`. -/
theorem reducedHarvestFunc_eq_zero_of_nonpos {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ e₁ x)
    {X : ℝ} (hX : X ≤ 0) :
    reducedHarvestFunc Ω ρ e₁ X = 0 := by
  rw [reducedHarvestFunc_def]
  have hae : (fun x ↦ ρ (X * e₁ x) * e₁ x) =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [he_nn] with x hx
    rw [hρ.2.2.1 _ (mul_nonpos_of_nonpos_of_nonneg hX hx), zero_mul]
  rw [integral_congr_ae hae, integral_zero]

/-- Plateau value of `reducedHarvestFunc`: when `e₁ ≥ e₁Min > 0` a.e. on `Ω` and `X ≥ ε / e₁Min`,
`reducedHarvestFunc Ω ρ e₁ X = ∫ x in Ω, e₁ x`. -/
theorem reducedHarvestFunc_eq_integral_of_ge {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ} {e₁Min : ℝ} (heMin_pos : 0 < e₁Min)
    (heMin : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), e₁Min ≤ e₁ x)
    {X : ℝ} (hX : ε / e₁Min ≤ X) :
    reducedHarvestFunc Ω ρ e₁ X = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), e₁ x := by
  rw [reducedHarvestFunc_def]
  refine integral_congr_ae ?_
  filter_upwards [heMin] with x hx
  have hε_nn : 0 ≤ ε := by
    by_contra hlt
    push Not at hlt
    linarith [hρ.2.2.1 0 le_rfl, hρ.2.2.2 0 hlt.le]
  have hge : ε ≤ X * e₁ x :=
    ((div_le_iff₀ heMin_pos).mp hX).trans
      (mul_le_mul_of_nonneg_left hx ((div_nonneg hε_nn heMin_pos.le).trans hX))
  rw [hρ.2.2.2 _ hge, one_mul]

/-- Normalizing `reducedHarvestFunc Ω ρ e₁` by `(∫ x in Ω, e₁ x)⁻¹` yields a harvesting function
satisfying `IsHarvestingFunc (ε / e₁Min)` (repaired statement for Section 4.3). -/
theorem isHarvestingFunc_normalized_reducedHarvestFunc {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he : MemLp e₁ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {e₁Min : ℝ} (heMin_pos : 0 < e₁Min)
    (heMin : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), e₁Min ≤ e₁ x)
    (hInt_pos : 0 < ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), e₁ x) :
    IsHarvestingFunc (ε / e₁Min)
      (fun X ↦ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), e₁ x)⁻¹ *
        reducedHarvestFunc Ω ρ e₁ X) := by
  set c : ℝ := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), e₁ x
  refine ⟨contDiff_const.mul (contDiff_reducedHarvestFunc hΩ hε hρ he), ?_, ?_, ?_⟩
  · intro X
    rw [((hasDerivAt_reducedHarvestFunc hΩ hε hρ he X).const_mul c⁻¹).deriv]
    exact mul_nonneg (inv_nonneg.mpr hInt_pos.le) (reducedHarvestDeriv_nonneg hρ e₁ X)
  · intro X hX
    dsimp only
    rw [reducedHarvestFunc_eq_zero_of_nonpos hρ (heMin.mono fun _ hx ↦ heMin_pos.le.trans hx) hX,
      mul_zero]
  · intro X hX
    dsimp only
    rw [reducedHarvestFunc_eq_integral_of_ge hρ heMin_pos heMin hX]
    exact inv_mul_cancel₀ hInt_pos.ne'

/-- **One-dimensional PMP BVP necessity (corrected eq. (4.7)):** derived directly
from `galerkin_pmp_necessity` for `N = 1`, showing that every optimal scalar pair `(X*, Γ*)`
admits a continuous backward costate `z*` with `z*(T) = 0`, solving
`(z*)' = -(X* - P₁) - z*(a - 2 b X*) + δ z* k_ε(X*)` on `(τ, T)`, satisfying
`Γ*(t) = galerkinControlLaw κ C (z*(t) • dVec)` a.e., and solving the coupled scalar BVP on
`(τ, T)`. -/
theorem reduced_pmp_bvp_necessity {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (a b δ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he_meas : AEStronglyMeasurable e₁ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (he_bdd : ∃ C_e : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e₁ x‖ ≤ C_e)
    (dVec : Fin K → ℝ) {τ T κ : ℝ} (hτT : τ ≤ T) (hκ : 0 < κ)
    {C : Fin K → ℝ} (hC : ∀ j, 0 ≤ C j) (P₁ X₀ : ℝ)
    {X_star : ℝ → ℝ} {Γ_star : ℝ → EuclideanSpace ℝ (Fin K)}
    (hΓ_star : Γ_star ∈ admissibleCoeffControls τ T C)
    (hX_star_cont : ContinuousOn X_star (Icc τ T))
    (hX_star_sol : ∀ t ∈ Icc τ T,
      X_star t = X₀ +
        ∫ s in τ..t, reducedGalerkinField a b δ (reducedHarvestFunc Ω ρ e₁) dVec
          (X_star s) (Γ_star s))
    (h_opt : ∀ (Γ : ℝ → EuclideanSpace ℝ (Fin K)) (X : ℝ → ℝ),
      Γ ∈ admissibleCoeffControls τ T C → ContinuousOn X (Icc τ T) →
      (∀ t ∈ Icc τ T, X t = X₀ +
        ∫ s in τ..t, reducedGalerkinField a b δ (reducedHarvestFunc Ω ρ e₁) dVec (X s) (Γ s)) →
      reducedCoordCost τ T κ P₁ X_star Γ_star ≤ reducedCoordCost τ T κ P₁ X Γ) :
    ∃ z_star : ℝ → ℝ,
      ContinuousOn z_star (Icc τ T) ∧
      z_star T = 0 ∧
      (∀ t ∈ Ioo τ T,
        HasDerivAt z_star
          (reducedCostateField a b δ (reducedHarvestDeriv Ω ρ e₁) P₁ (X_star t) (z_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc τ T),
        Γ_star t = galerkinControlLaw κ C (WithLp.toLp 2 fun j ↦ z_star t * dVec j)) ∧
      (∀ t ∈ Ioo τ T,
        HasDerivAt X_star
          (reducedGalerkinField a b δ (reducedHarvestFunc Ω ρ e₁) dVec (X_star t)
            (galerkinControlLaw κ C (WithLp.toLp 2 fun j ↦ z_star t * dVec j))) t) := by
  let lam : Fin 1 → ℝ := fun _ ↦ -a
  let B : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ -b
  let e : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ e₁
  let M : Matrix (Fin K) (Fin 1) ℝ := Matrix.of fun j _ ↦ dVec j
  let P : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ P₁
  let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ X₀
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  have hL_apply : ∀ r : ℝ, L r = WithLp.toLp 2 fun _ : Fin 1 ↦ r := fun r ↦ by ext i; simp [L]
  let ξ_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ L (X_star t)
  have he_meas1 : ∀ i : Fin 1, AEStronglyMeasurable (e i) (volume.restrict (Ω : Set _)) :=
    fun _ ↦ he_meas
  have he_bdd1 : ∃ C_e : ℝ, ∀ i : Fin 1, ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖e i x‖ ≤ C_e := by
    obtain ⟨C_e, hC_e⟩ := he_bdd; exact ⟨C_e, fun _ ↦ hC_e⟩
  have hdrift_cont : Continuous (galerkinDriftField Ω lam B δ ρ e) :=
    (contDiff_galerkinDriftField hΩ lam B δ hε hρ he_meas1 he_bdd1).continuous
  have hfield_eq : ∀ (ξ : EuclideanSpace ℝ (Fin 1)) (Γ : EuclideanSpace ℝ (Fin K)),
      galerkinField Ω lam B δ ρ e M ξ Γ 0 =
        reducedGalerkinField a b δ (reducedHarvestFunc Ω ρ e₁) dVec (ξ 0) Γ := fun ξ Γ ↦ by
    simpa only [lam, B, e, M, neg_neg, Matrix.of_apply] using
      galerkinField_one_eq_reduced Ω lam B δ ρ e M ξ Γ
  have hfield_intOn : ∀ (ξ : ℝ → EuclideanSpace ℝ (Fin 1)) (Γ : ℝ → EuclideanSpace ℝ (Fin K)),
      ContinuousOn ξ (Icc τ T) → Γ ∈ admissibleCoeffControls τ T C →
      IntegrableOn (fun s ↦ galerkinField Ω lam B δ ρ e M (ξ s) (Γ s)) (Icc τ T) := by
    intro ξ Γ hξ hΓ
    have h1 : IntegrableOn (fun s ↦ galerkinDriftField Ω lam B δ ρ e (ξ s)) (Icc τ T) :=
      (hdrift_cont.comp_continuousOn hξ).integrableOn_Icc
    have h2 : IntegrableOn (fun s ↦ galerkinControlOp M (Γ s)) (Icc τ T) :=
      (galerkinControlOp M).integrable_comp
        (hΓ.1.integrable (μ := volume.restrict (Icc τ T)) one_le_two)
    exact h1.add h2
  have hξ_star_cont : ContinuousOn ξ_star (Icc τ T) := L.continuous.comp_continuousOn hX_star_cont
  have hξ_star_sol : ∀ t ∈ Icc τ T,
      ξ_star t = ξ₀ + ∫ s in τ..t, galerkinField Ω lam B δ ρ e M (ξ_star s) (Γ_star s) := by
    intro t ht
    have hscal_int : IntervalIntegrable
        (fun s ↦ reducedGalerkinField a b δ (reducedHarvestFunc Ω ρ e₁) dVec
          (X_star s) (Γ_star s)) volume τ t := by
      have hon : IntegrableOn (fun s ↦ proj0 (galerkinField Ω lam B δ ρ e M (ξ_star s) (Γ_star s)))
          (Icc τ t) :=
        proj0.integrable_comp ((hfield_intOn ξ_star Γ_star hξ_star_cont hΓ_star).mono_set
          (Icc_subset_Icc_right ht.2))
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hon).congr fun s _ ↦ by
        change galerkinField Ω lam B δ ρ e M (ξ_star s) (Γ_star s) 0 = _
        rw [hfield_eq]; simp [ξ_star, hL_apply]
    have hcomm := L.intervalIntegral_comp_comm hscal_int
    have hpt : (fun s ↦ L (reducedGalerkinField a b δ (reducedHarvestFunc Ω ρ e₁) dVec
          (X_star s) (Γ_star s))) =
        fun s ↦ galerkinField Ω lam B δ ρ e M (ξ_star s) (Γ_star s) := by
      ext s i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [hL_apply, hfield_eq]; simp [ξ_star, hL_apply]
    rw [hpt] at hcomm
    have hsol := congrArg L (hX_star_sol t ht)
    rw [map_add, ← hcomm] at hsol
    simpa only [ξ_star, hL_apply] using hsol
  have h_opt_vec : ∀ (Γ : ℝ → EuclideanSpace ℝ (Fin K)) (ξ : ℝ → EuclideanSpace ℝ (Fin 1)),
      Γ ∈ admissibleCoeffControls τ T C → ContinuousOn ξ (Icc τ T) →
      (∀ t ∈ Icc τ T, ξ t = ξ₀ + ∫ s in τ..t, galerkinField Ω lam B δ ρ e M (ξ s) (Γ s)) →
      galerkinCoordCost τ T κ P ξ_star Γ_star ≤ galerkinCoordCost τ T κ P ξ Γ := by
    intro Γ ξ hΓ hξ hξ_sol
    rw [galerkinCoordCost_one_eq_reduced, galerkinCoordCost_one_eq_reduced]
    have hX_cont : ContinuousOn (fun t ↦ ξ t 0) (Icc τ T) := proj0.continuous.comp_continuousOn hξ
    have hX_sol : ∀ t ∈ Icc τ T, ξ t 0 = X₀ +
        ∫ s in τ..t, reducedGalerkinField a b δ (reducedHarvestFunc Ω ρ e₁) dVec
          (ξ s 0) (Γ s) := by
      intro t ht
      have hvec_int : IntervalIntegrable
          (fun s ↦ galerkinField Ω lam B δ ρ e M (ξ s) (Γ s)) volume τ t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hfield_intOn ξ Γ hξ hΓ).mono_set (Icc_subset_Icc_right ht.2))
      have hcomm := proj0.intervalIntegral_comp_comm hvec_int
      have hpt : (fun s ↦ proj0 (galerkinField Ω lam B δ ρ e M (ξ s) (Γ s))) =
          fun s ↦ reducedGalerkinField a b δ (reducedHarvestFunc Ω ρ e₁) dVec (ξ s 0) (Γ s) :=
        funext fun s ↦ hfield_eq (ξ s) (Γ s)
      rw [hpt] at hcomm
      have h0 := congrArg proj0 (hξ_sol t ht)
      rw [map_add, ← hcomm] at h0
      simpa only [proj0, PiLp.proj_apply, ξ₀] using h0
    simpa only [P, ξ_star, hL_apply] using h_opt Γ (fun t ↦ ξ t 0) hΓ hX_cont hX_sol
  obtain ⟨z_vec, hz_cont, hz_T, hz_deriv, -, hae_eq, hξ_bvp⟩ :=
    galerkin_pmp_necessity hΩ lam B δ hε hρ he_meas1 he_bdd1 M hτT hκ hC P ξ₀
      hΓ_star hξ_star_cont hξ_star_sol h_opt_vec
  have hMz : ∀ t, WithLp.toLp 2 (M *ᵥ WithLp.ofLp (z_vec t)) =
      WithLp.toLp 2 fun j : Fin K ↦ z_vec t 0 * dVec j := fun t ↦ by
    ext j; simp [M, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨fun t ↦ z_vec t 0, proj0.continuous.comp_continuousOn hz_cont,
    by simpa only [PiLp.zero_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hz_T,
    fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have hd := proj0.hasFDerivAt.comp_hasDerivAt t (hz_deriv t ht)
    rw [Function.comp_def] at hd
    refine hd.congr_deriv ?_
    change galerkinCostateField Ω lam B δ ρ e P (ξ_star t) (z_vec t) 0 = _
    rw [galerkinCostateField_one_eq_reduced]
    simp [lam, B, e, P, ξ_star, hL_apply]
  · filter_upwards [hae_eq] with t ht
    rwa [hMz t] at ht
  · have hd := proj0.hasFDerivAt.comp_hasDerivAt t (hξ_bvp t ht)
    rw [Function.comp_def] at hd
    have hfun : (fun s ↦ proj0 (ξ_star s)) = X_star :=
      funext fun s ↦ by simp [proj0, ξ_star, hL_apply]
    rw [hfun, hMz t] at hd
    have hval : proj0 (galerkinField Ω lam B δ ρ e M (ξ_star t)
          (galerkinControlLaw κ C (WithLp.toLp 2 fun j ↦ z_vec t 0 * dVec j))) =
        reducedGalerkinField a b δ (reducedHarvestFunc Ω ρ e₁) dVec (X_star t)
          (galerkinControlLaw κ C (WithLp.toLp 2 fun j ↦ z_vec t 0 * dVec j)) := by
      change galerkinField Ω lam B δ ρ e M (ξ_star t) _ 0 = _
      rw [hfield_eq]; simp [ξ_star, hL_apply]
    rwa [hval] at hd

end ReducedGalerkin

/-! ### Erratum 2: Piecewise plateau discontinuity of `g_ε` -/

section Erratum2

variable {d : ℕ}

/-- The piecewise formula for `g_ε` printed in Section 4.3 (`KPP_optimal_control_arXiv.tex`,
lines 867–872), setting the upper branch to `1` on `[ε / e₁Min, ∞)`. -/
noncomputable def paperReducedHarvestFunc (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (ρ : ℝ → ℝ) (e₁ : EuclideanSpace ℝ (Fin d) → ℝ) (e₁Min X : ℝ) : ℝ :=
  if ε / e₁Min ≤ X then 1 else reducedHarvestFunc Ω ρ e₁ X

theorem paperReducedHarvestFunc_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (ρ : ℝ → ℝ) (e₁ : EuclideanSpace ℝ (Fin d) → ℝ) (e₁Min X : ℝ) :
    paperReducedHarvestFunc Ω ε ρ e₁ e₁Min X =
      if ε / e₁Min ≤ X then 1 else reducedHarvestFunc Ω ρ e₁ X := rfl

/-- Strict Cauchy–Schwarz inequality on a unit-volume domain: any non-constant `e₁ ∈ L²(Ω)` with
`∫_Ω e₁² = 1` satisfies `∫_Ω e₁ < 1`. -/
theorem integral_lt_one_of_sq_integral_eq_one {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hvol : volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) = 1)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he : MemLp e₁ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hnorm : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (e₁ x) ^ 2 = 1)
    (hnc : ¬ ∃ c : ℝ, e₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), e₁ x < 1 := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hΩ_ne : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := fun htop ↦ by
    rw [Measure.real, htop, ENNReal.toReal_top] at hvol; norm_num at hvol
  have : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply_univ] using hΩ_ne.lt_top⟩
  have hμ_univ : μ.real univ = 1 := by
    simpa [μ, Measure.real, Measure.restrict_apply_univ] using hvol
  set c : ℝ := ∫ x, e₁ x ∂μ
  have he_int : Integrable e₁ μ := he.integrable one_le_two
  have he_sq_int : Integrable (fun x ↦ (e₁ x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he
  have hsub_int : Integrable (fun x ↦ (e₁ x) ^ 2 - (2 * c) * e₁ x) μ :=
    he_sq_int.sub (he_int.const_mul (2 * c))
  have hexp : (fun x ↦ (e₁ x - c) ^ 2) = fun x ↦ ((e₁ x) ^ 2 - (2 * c) * e₁ x) + c ^ 2 :=
    funext fun x ↦ by ring
  have hdiff_sq_int : Integrable (fun x ↦ (e₁ x - c) ^ 2) μ := by
    rw [hexp]; exact hsub_int.add (integrable_const _)
  have hvar_eq : (∫ x, (e₁ x - c) ^ 2 ∂μ) = 1 - c ^ 2 := by
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub he_sq_int (he_int.const_mul (2 * c)), integral_const_mul, integral_const,
      smul_eq_mul, hμ_univ, hnorm]
    ring
  have hvar_pos : 0 < ∫ x, (e₁ x - c) ^ 2 ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ hnc ⟨c, ?_⟩
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hdiff_sq_int).mp h0.symm
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  nlinarith

/-- Whenever `∫_Ω e₁ < 1`, the piecewise function `paperReducedHarvestFunc` has a jump
discontinuity at `X₀ = ε / e₁Min` and is therefore not continuous on `ℝ`. -/
theorem erratum2_paperReducedHarvestFunc_not_continuous_of_lt_one
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he : MemLp e₁ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {e₁Min : ℝ} (heMin_pos : 0 < e₁Min)
    (heMin : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), e₁Min ≤ e₁ x)
    (hlt : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), e₁ x < 1) :
    ¬ Continuous (paperReducedHarvestFunc Ω ε ρ e₁ e₁Min) := by
  intro hcont
  set X₀ : ℝ := ε / e₁Min
  have hleft_g : Tendsto (reducedHarvestFunc Ω ρ e₁) (𝓝[<] X₀)
      (𝓝 (reducedHarvestFunc Ω ρ e₁ X₀)) :=
    ((contDiff_reducedHarvestFunc hΩ hε hρ he).continuous.tendsto X₀).mono_left nhdsWithin_le_nhds
  have hev : paperReducedHarvestFunc Ω ε ρ e₁ e₁Min =ᶠ[𝓝[<] X₀] reducedHarvestFunc Ω ρ e₁ := by
    filter_upwards [self_mem_nhdsWithin] with X hX
    have hlt' : X < ε / e₁Min := hX
    simp only [paperReducedHarvestFunc_def, not_le.mpr hlt', ↓reduceIte]
  have hlim1 : Tendsto (paperReducedHarvestFunc Ω ε ρ e₁ e₁Min) (𝓝[<] X₀)
      (𝓝 (reducedHarvestFunc Ω ρ e₁ X₀)) := hleft_g.congr' hev.symm
  have hlim2 : Tendsto (paperReducedHarvestFunc Ω ε ρ e₁ e₁Min) (𝓝[<] X₀) (𝓝 1) := by
    have hval : paperReducedHarvestFunc Ω ε ρ e₁ e₁Min X₀ = 1 := by
      simp only [paperReducedHarvestFunc_def, X₀, le_rfl, ↓reduceIte]
    rw [← hval]
    exact (hcont.tendsto X₀).mono_left nhdsWithin_le_nhds
  have heq : reducedHarvestFunc Ω ρ e₁ X₀ = 1 := tendsto_nhds_unique hlim1 hlim2
  rw [reducedHarvestFunc_eq_integral_of_ge hρ heMin_pos heMin le_rfl] at heq
  linarith

/-- The unit open interval `Ω = (0, 1) ⊂ ℝ¹` as an open set in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalOpen : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1}, isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous⟩

private noncomputable def coordEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_coordEquiv : MeasurePreserving coordEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- The unit open interval `unitIntervalOpen` has Lebesgue volume `1`. -/
theorem volume_unitIntervalOpen :
    volume (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
  change volume (coordEquiv ⁻¹' Ioo (0 : ℝ) 1) = 1
  rw [volume_preserving_coordEquiv.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

private lemma setIntegral_unitIntervalOpen (f : ℝ → ℝ) :
    (∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), f (x 0)) =
      ∫ t in (0 : ℝ)..1, f t := by
  have h1 := volume_preserving_coordEquiv.setIntegral_preimage_emb coordEquiv.measurableEmbedding
    f (Ioo (0 : ℝ) 1)
  change (∫ x in coordEquiv ⁻¹' Ioo (0 : ℝ) 1, f (coordEquiv x)) = _
  rw [h1, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Concrete smooth, positive, `L²`-normalized, non-constant mode `e₁(x) = √(3 / 7) * (1 + x₀)`
on `Ω = (0, 1) ⊂ ℝ¹`. -/
noncomputable def erratum2WitnessMode (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sqrt (3 / 7 : ℝ) * (1 + x 0)

theorem erratum2WitnessMode_def (x : EuclideanSpace ℝ (Fin 1)) :
    erratum2WitnessMode x = Real.sqrt (3 / 7 : ℝ) * (1 + x 0) := rfl

/-- Lower bound `e₁(x) ≥ √(3 / 7) > 0` for `erratum2WitnessMode` on `Ω = (0, 1)`. -/
theorem erratum2WitnessMode_ge {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :
    Real.sqrt (3 / 7 : ℝ) ≤ erratum2WitnessMode x := by
  rw [erratum2WitnessMode_def]
  have hx0 : 0 < x 0 := hx.1
  nlinarith [Real.sqrt_nonneg (3 / 7 : ℝ)]

/-- Unit `L²(0, 1)` normalization of `erratum2WitnessMode`: `∫_0^1 e₁(x)² dx = 1`. -/
theorem integral_sq_erratum2WitnessMode :
    ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
      (erratum2WitnessMode x) ^ 2 = 1 := by
  have hpt : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (erratum2WitnessMode x) ^ 2) =
      fun x ↦ (3 / 7 : ℝ) * (1 + x 0) ^ 2 := funext fun x ↦ by
    rw [erratum2WitnessMode_def, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hpt, setIntegral_unitIntervalOpen (fun t ↦ (3 / 7 : ℝ) * (1 + t) ^ 2),
    intervalIntegral.integral_const_mul]
  have hint : (∫ t in (0 : ℝ)..1, (1 + t) ^ 2) = 7 / 3 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 3 / 3) ((1 + t) ^ 2) t := fun t _ ↦ by
      exact ((((hasDerivAt_id' t).const_add 1).pow 3).div_const (3 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.add continuous_id).pow 2).intervalIntegrable 0 1)]
    norm_num
  rw [hint]
  norm_num

/-- Exact integral of `erratum2WitnessMode` on `(0, 1)`: `∫_0^1 e₁(x) dx = (3 / 2) √(3 / 7)`. -/
theorem integral_erratum2WitnessMode :
    ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
      erratum2WitnessMode x = (3 / 2 : ℝ) * Real.sqrt (3 / 7 : ℝ) := by
  rw [show erratum2WitnessMode = fun x ↦ Real.sqrt (3 / 7 : ℝ) * (1 + x 0) from rfl,
    setIntegral_unitIntervalOpen (fun t ↦ Real.sqrt (3 / 7 : ℝ) * (1 + t)),
    intervalIntegral.integral_const_mul]
  have hint : (∫ t in (0 : ℝ)..1, (1 + t)) = 3 / 2 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + t) t := fun t _ ↦
      ((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).div_const (2 : ℝ))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.add continuous_id).intervalIntegrable 0 1)]
    norm_num
  rw [hint]
  ring

/-- Strict bound `∫_0^1 erratum2WitnessMode < 1`. -/
theorem integral_erratum2WitnessMode_lt_one :
    ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
      erratum2WitnessMode x < 1 := by
  rw [integral_erratum2WitnessMode]
  have hsq : ((3 / 2 : ℝ) * Real.sqrt (3 / 7 : ℝ)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg (3 / 7 : ℝ)]

/-- **Erratum 2 compiling counterexample (`KPP_optimal_control_arXiv.tex`, lines 867–874):**
on `Ω = (0, 1) ⊂ ℝ¹` with the smooth positive `L²`-normalized non-constant mode
`e₁(x) = √(3 / 7) * (1 + x₀)`, `paperReducedHarvestFunc` is discontinuous at `X = ε / √(3 / 7)`
for every `ε > 0` and every `ρ` satisfying `IsHarvestingFunc ε ρ`. -/
theorem erratum2_paperReducedHarvestFunc_not_continuous {ε : ℝ} (hε : 0 < ε)
    {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ) :
    ¬ Continuous (paperReducedHarvestFunc unitIntervalOpen ε ρ erratum2WitnessMode
      (Real.sqrt (3 / 7 : ℝ))) := by
  have hΩ_ne : volume (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) ≠ ⊤ := by
    rw [volume_unitIntervalOpen]; exact ENNReal.one_ne_top
  have he_cont : Continuous erratum2WitnessMode :=
    continuous_const.mul (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
  have he_memLp : MemLp erratum2WitnessMode 2
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) := by
    refine (memLp_two_iff_integrable_sq_norm
      (he_cont.continuousOn.aestronglyMeasurable unitIntervalOpen.isOpen.measurableSet)).mpr ?_
    refine (integrableOn_const (C := 4 * (3 / 7 : ℝ)) hΩ_ne).mono'
      ((he_cont.norm.pow 2).continuousOn.aestronglyMeasurable
        unitIntervalOpen.isOpen.measurableSet) ?_
    filter_upwards [ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs,
      erratum2WitnessMode_def, mul_pow, Real.sq_sqrt (by norm_num)]
    have h1 : (1 + x 0) ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    linarith
  have heMin : ∀ᵐ x ∂volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
      Real.sqrt (3 / 7 : ℝ) ≤ erratum2WitnessMode x :=
    ae_restrict_of_forall_mem unitIntervalOpen.isOpen.measurableSet fun _ hx ↦
      erratum2WitnessMode_ge hx
  exact erratum2_paperReducedHarvestFunc_not_continuous_of_lt_one hΩ_ne hε.le hρ he_memLp
    (Real.sqrt_pos.mpr (by norm_num)) heMin integral_erratum2WitnessMode_lt_one

/-- Corollary: `paperReducedHarvestFunc` on `erratum2WitnessMode` fails `IsHarvestingFunc ε'`
for every threshold `ε' : ℝ`. -/
theorem erratum2_paperReducedHarvestFunc_not_isHarvestingFunc {ε : ℝ} (hε : 0 < ε)
    {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ) (ε' : ℝ) :
    ¬ IsHarvestingFunc ε' (paperReducedHarvestFunc unitIntervalOpen ε ρ erratum2WitnessMode
      (Real.sqrt (3 / 7 : ℝ))) :=
  fun h ↦ erratum2_paperReducedHarvestFunc_not_continuous hε hρ h.1.continuous

end Erratum2

/-! ### Erratum 3: Sign and missing costate factor in the 1D costate equation -/

section Erratum3

/-- The 1D costate vector field as printed in eq. (4.7)
(`KPP_optimal_control_arXiv.tex`, line 887), printing `- δ k(X)` instead of `+ δ z k(X)`. -/
def paperReducedCostateField (a b δ : ℝ) (k : ℝ → ℝ) (P₁ X z : ℝ) : ℝ :=
  -(X - P₁) - z * (a - 2 * b * X) - δ * k X

theorem paperReducedCostateField_def (a b δ : ℝ) (k : ℝ → ℝ) (P₁ X z : ℝ) :
    paperReducedCostateField a b δ k P₁ X z =
      -(X - P₁) - z * (a - 2 * b * X) - δ * k X := rfl

/-- Exact discrepancy: `reducedCostateField - paperReducedCostateField = δ (z + 1) k(X)`. -/
theorem reducedCostateField_sub_paperReducedCostateField (a b δ : ℝ) (k : ℝ → ℝ) (P₁ X z : ℝ) :
    reducedCostateField a b δ k P₁ X z - paperReducedCostateField a b δ k P₁ X z =
      δ * (z + 1) * k X := by
  rw [reducedCostateField_def, paperReducedCostateField_def]
  ring

/-- For `sinHarvestFunc ε` (`ε > 0`) and the constant `L²`-normalized Neumann mode `e₁ ≡ 1` on
`Ω = (0, 1)`, `k_ε(ε / 2) = π / (2 ε)`. -/
theorem reducedHarvestDeriv_sinHarvestFunc_const_one {ε : ℝ} (hε : 0 < ε) :
    reducedHarvestDeriv unitIntervalOpen (sinHarvestFunc ε) (fun _ ↦ 1) (ε / 2) =
      Real.pi / (2 * ε) := by
  have hd_mid : HasDerivAt (sinHarvestFunc ε) (Real.pi / (2 * ε)) (ε / 2) := by
    have hev : sinHarvestFunc ε =ᶠ[𝓝 (ε / 2)]
        fun s ↦ (1 / 2 : ℝ) * Real.sin (Real.pi * (s - (1 / 2 : ℝ) * ε) / ε) + (1 / 2 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun s hs ↦
        sinHarvestFunc_of_mem_Ioo hs.1 hs.2
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (s - (1 / 2 : ℝ) * ε) / ε)
        (Real.pi / ε) (ε / 2) := by
      simpa only [mul_one] using
        (((hasDerivAt_id' (ε / 2)).sub_const _).const_mul Real.pi).div_const ε
    have hsin := (hlin.sin.const_mul (1 / 2 : ℝ)).add_const (1 / 2 : ℝ)
    have harg : Real.pi * (ε / 2 - (1 / 2 : ℝ) * ε) / ε = 0 := by ring
    rw [harg, Real.cos_zero] at hsin
    exact (hsin.congr_of_eventuallyEq hev).congr_deriv (by ring)
  rw [reducedHarvestDeriv_def]
  simp only [mul_one, one_pow, hd_mid.deriv, setIntegral_const, Measure.real,
    volume_unitIntervalOpen, ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- **Erratum 3 compiling counterexample (`KPP_optimal_control_arXiv.tex`, line 887):**
on `Ω = (0, 1)` with `ρ = sinHarvestFunc ε` (`ε > 0`), `e₁ ≡ 1`, `δ > 0`, and `X = ε / 2`,
`paperReducedCostateField` disagrees with `galerkinCostateField` for `N = 1` at `z = 0` (the
terminal condition `z*(T) = 0`), and more generally at every `z ≠ -1`. -/
theorem erratum3_paperReducedCostateField_ne_galerkinCostateField
    (lam : Fin 1 → ℝ) (B : Fin 1 → Fin 1 → Fin 1 → ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (P : EuclideanSpace ℝ (Fin 1)) {z : ℝ} (hz : z ≠ -1) :
    paperReducedCostateField (-lam 0) (-B 0 0 0) δ
        (reducedHarvestDeriv unitIntervalOpen (sinHarvestFunc ε) (fun _ ↦ 1))
        (P 0) (ε / 2) z ≠
      galerkinCostateField unitIntervalOpen lam B δ (sinHarvestFunc ε) (fun _ _ ↦ 1)
        P (WithLp.toLp 2 fun _ ↦ ε / 2) (WithLp.toLp 2 fun _ ↦ z) 0 := by
  rw [galerkinCostateField_one_eq_reduced]
  intro heq
  have hdiff := reducedCostateField_sub_paperReducedCostateField (-lam 0) (-B 0 0 0) δ
    (reducedHarvestDeriv unitIntervalOpen (sinHarvestFunc ε) (fun _ ↦ 1)) (P 0) (ε / 2) z
  rw [reducedHarvestDeriv_sinHarvestFunc_const_one hε] at hdiff
  have hzero : δ * (z + 1) * (Real.pi / (2 * ε)) = 0 := by
    have : paperReducedCostateField (-lam 0) (-B 0 0 0) δ
          (reducedHarvestDeriv unitIntervalOpen (sinHarvestFunc ε) (fun _ ↦ 1)) (P 0) (ε / 2) z =
        reducedCostateField (-lam 0) (-B 0 0 0) δ
          (reducedHarvestDeriv unitIntervalOpen (sinHarvestFunc ε) (fun _ ↦ 1)) (P 0) (ε / 2) z :=
      heq
    linarith
  have hpi : (0 : ℝ) < Real.pi / (2 * ε) := by positivity
  exact mul_ne_zero (mul_ne_zero hδ.ne' fun h ↦ hz (by linarith)) hpi.ne' hzero

/-- At `z = 1`, the corrected and printed 1D costate fields differ by `2 δ k_ε(ε / 2) > 0`. -/
theorem erratum3_paperReducedCostateField_sub_at_one
    (a b P₁ : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let k := reducedHarvestDeriv unitIntervalOpen (sinHarvestFunc ε) (fun _ ↦ 1)
    reducedCostateField a b δ k P₁ (ε / 2) 1 - paperReducedCostateField a b δ k P₁ (ε / 2) 1 =
      2 * δ * k (ε / 2) ∧ 0 < 2 * δ * k (ε / 2) := by
  intro k
  refine ⟨by rw [reducedCostateField_sub_paperReducedCostateField]; ring, ?_⟩
  rw [show k (ε / 2) = Real.pi / (2 * ε) from reducedHarvestDeriv_sinHarvestFunc_const_one hε]
  positivity

end Erratum3

/-! ### Section 4.5: 1D Phase-Line Separatrix, `\underline{\alpha}`, and `\overline{\alpha}` -/

section PhaseLineAndAlpha

variable {d K : ℕ}

/-- Autonomous 1D projected KPPH vector field `X (a - b X) - δ' g(X)` (eq. (4.10)). -/
def reducedAutonField (a b δ' : ℝ) (g : ℝ → ℝ) (X : ℝ) : ℝ :=
  X * (a - b * X) - δ' * g X

theorem reducedAutonField_def (a b δ' : ℝ) (g : ℝ → ℝ) (X : ℝ) :
    reducedAutonField a b δ' g X = X * (a - b * X) - δ' * g X := rfl

/-- The autonomous projected KPPH field `reducedAutonField a b δ' (reducedHarvestFunc Ω ρ e₁)` is
continuously differentiable on `ℝ`. -/
theorem contDiff_reducedAutonField {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (a b δ' : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he : MemLp e₁ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ContDiff ℝ 1 (reducedAutonField a b δ' (reducedHarvestFunc Ω ρ e₁)) :=
  (contDiff_id.mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).sub
    (contDiff_const.mul (contDiff_reducedHarvestFunc hΩ hε hρ he))

private lemma exists_lip_bound_on_Icc {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M, |F x - F y| ≤ L * |x - y| := by
  obtain ⟨L_raw, hL_raw⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (contDiff_one_iff_deriv.mp hF).2.continuousOn
  refine ⟨max L_raw 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le (C := max L_raw 0)
      (fun z _ ↦ (contDiff_one_iff_deriv.mp hF).1 z)
      (fun z hz ↦ (hL_raw z hz).trans (le_max_left _ _)) hy hx

private lemma eq_zero_of_mul_deriv_le {u : ℝ → ℝ} {L t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hu_cont : ContinuousOn u (Icc 0 t₀)) (hu0 : u 0 = 0)
    (hderiv : ∀ s ∈ Ioo 0 t₀, ∃ u' : ℝ, HasDerivAt u u' s ∧ u s * u' ≤ L * (u s) ^ 2) :
    u t₀ = 0 := by
  let φ : ℝ → ℝ := fun s ↦ (u s) ^ 2 * Real.exp (-2 * L * s)
  have hφ_cont : ContinuousOn φ (Icc 0 t₀) :=
    (hu_cont.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hφ_deriv : ∀ s ∈ Ioo 0 t₀, ∃ d : ℝ, HasDerivAt φ d s ∧ d ≤ 0 := fun s hs ↦ by
    obtain ⟨u', hu', hle⟩ := hderiv s hs
    have h1 : HasDerivAt (fun r ↦ (u r) ^ 2) (2 * u s * u') s :=
      (hu'.pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun r ↦ Real.exp (-2 * L * r)) (-2 * L * Real.exp (-2 * L * s)) s := by
      have hl : HasDerivAt (fun r ↦ -2 * L * r) (-2 * L) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-2 * L)
      exact hl.exp.congr_deriv (by ring)
    refine ⟨(2 * u s * u' - 2 * L * (u s) ^ 2) * Real.exp (-2 * L * s),
      (h1.mul h2).congr_deriv (by ring),
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)⟩
  have hφ_anti : AntitoneOn φ (Icc 0 t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) hφ_cont
      (fun s hs ↦ by
        obtain ⟨_, hd, _⟩ := hφ_deriv s (by simpa [interior_Icc] using hs)
        exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        obtain ⟨_, hd, hle⟩ := hφ_deriv s (by simpa [interior_Icc] using hs)
        rwa [hd.deriv])
  have hle : φ t₀ ≤ φ 0 := hφ_anti (left_mem_Icc.mpr ht₀) (right_mem_Icc.mpr ht₀) ht₀
  have hφ0 : φ 0 = 0 := by simp [φ, hu0]
  rw [hφ0] at hle
  exact sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_left hle (Real.exp_pos _)) (sq_nonneg _))

private lemma eq_or_ne_equilibrium_lip {F X : ℝ → ℝ} {c t₀ : ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : F c = 0)
    (hX : ∀ t ≥ 0, HasDerivAt X (F (X t)) t) :
    ∃ L : ℝ, ∀ t ∈ Icc 0 t₀, |F (X t)| ≤ L * |X t - c| := by
  have hX_cont : ContinuousOn X (Icc 0 t₀) := fun t ht ↦ (hX t ht.1).continuousAt.continuousWithinAt
  obtain ⟨R_raw, hR_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
  let M : ℝ := max (max R_raw 0) |c|
  obtain ⟨L, _, hLip⟩ := exists_lip_bound_on_Icc hF M
  refine ⟨L, fun t ht ↦ ?_⟩
  have hXt : X t ∈ Icc (-M) M := abs_le.mp
    ((Real.norm_eq_abs (X t) ▸ hR_raw t ht).trans ((le_max_left _ _).trans (le_max_left _ _)))
  simpa only [hFc, sub_zero] using hLip (X t) hXt c (abs_le.mp (le_max_right _ _))

private lemma ne_of_equilibrium {F X : ℝ → ℝ} {c : ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : F c = 0)
    (hX : ∀ t ≥ 0, HasDerivAt X (F (X t)) t) (h0 : X 0 ≠ c) :
    ∀ t ≥ 0, X t ≠ c := by
  intro t₀ ht₀ hEq
  obtain ⟨L, hL⟩ := eq_or_ne_equilibrium_lip (t₀ := t₀) hF hFc hX
  have hX_cont : ContinuousOn X (Icc 0 t₀) := fun t ht ↦ (hX t ht.1).continuousAt.continuousWithinAt
  have hrev_cont : ContinuousOn (fun s ↦ X (t₀ - s) - c) (Icc 0 t₀) :=
    (hX_cont.comp (continuous_sub_left t₀).continuousOn
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).sub continuousOn_const
  have hres := eq_zero_of_mul_deriv_le (u := fun s ↦ X (t₀ - s) - c) (L := L) ht₀ hrev_cont
    (by simp [hEq]) fun s hs ↦ by
      have hts : t₀ - s ∈ Icc 0 t₀ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have h1 : HasDerivAt (fun r ↦ t₀ - r) (-1) s :=
        ((hasDerivAt_const s t₀).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      refine ⟨-F (X (t₀ - s)),
        (((hX (t₀ - s) hts.1).comp s h1).sub_const c).congr_deriv (by ring), ?_⟩
      calc (X (t₀ - s) - c) * (-F (X (t₀ - s)))
          ≤ |(X (t₀ - s) - c) * (-F (X (t₀ - s)))| := le_abs_self _
        _ = |X (t₀ - s) - c| * |F (X (t₀ - s))| := by rw [abs_mul, abs_neg]
        _ ≤ |X (t₀ - s) - c| * (L * |X (t₀ - s) - c|) :=
            mul_le_mul_of_nonneg_left (hL (t₀ - s) hts) (abs_nonneg _)
        _ = L * (X (t₀ - s) - c) ^ 2 := by
            rw [← mul_assoc, mul_comm |X (t₀ - s) - c| L, mul_assoc, ← sq, sq_abs]
  exact h0 (sub_eq_zero.mp (by simpa only [sub_self] using hres))

private lemma eq_const_of_equilibrium {F X : ℝ → ℝ} {c : ℝ}
    (hF : ContDiff ℝ 1 F) (hFc : F c = 0)
    (hX : ∀ t ≥ 0, HasDerivAt X (F (X t)) t) (h0 : X 0 = c) :
    ∀ t ≥ 0, X t = c := by
  intro t₀ ht₀
  obtain ⟨L, hL⟩ := eq_or_ne_equilibrium_lip (t₀ := t₀) hF hFc hX
  have hX_cont : ContinuousOn X (Icc 0 t₀) := fun t ht ↦ (hX t ht.1).continuousAt.continuousWithinAt
  have hres := eq_zero_of_mul_deriv_le (u := fun s ↦ X s - c) (L := L) ht₀
    (hX_cont.sub continuousOn_const) (by simp [h0]) fun s hs ↦ by
      refine ⟨F (X s), (hX s hs.1.le).sub_const c, ?_⟩
      calc (X s - c) * F (X s) ≤ |(X s - c) * F (X s)| := le_abs_self _
        _ = |X s - c| * |F (X s)| := abs_mul _ _
        _ ≤ |X s - c| * (L * |X s - c|) :=
            mul_le_mul_of_nonneg_left (hL s (Ioo_subset_Icc_self hs)) (abs_nonneg _)
        _ = L * (X s - c) ^ 2 := by rw [← mul_assoc, mul_comm |X s - c| L, mul_assoc, ← sq, sq_abs]
  exact sub_eq_zero.mp hres

private lemma equilibrium_of_tendsto {F X : ℝ → ℝ} {L : ℝ}
    (hF_cont : Continuous F) (hX : ∀ t ≥ 0, HasDerivAt X (F (X t)) t)
    (hlim : Tendsto X atTop (𝓝 L)) : F L = 0 := by
  have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo (n : ℝ) ((n : ℝ) + 1), F (X c) = X ((n : ℝ) + 1) - X (n : ℝ) := by
    intro n
    have hcont : ContinuousOn X (Icc (n : ℝ) ((n : ℝ) + 1)) := fun t ht ↦
      (hX t ((Nat.cast_nonneg n).trans ht.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope X (fun t ↦ F (X t)) (lt_add_one _) hcont
      (fun t ht ↦ hX t ((Nat.cast_nonneg n).trans ht.1.le))
    exact ⟨c, hc, by simpa only [add_sub_cancel_left, div_one] using hslope⟩
  choose c hc hFc using hmvt
  have hc_top : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hc n).1.le) tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ F (X (c n))) atTop (𝓝 (F L)) :=
    (hF_cont.tendsto L).comp (hlim.comp hc_top)
  have h2 : Tendsto (fun n : ℕ ↦ X ((n : ℝ) + 1) - X (n : ℝ)) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using
      (hlim.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).sub
        (hlim.comp tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (hFc n).symm)

private lemma tendsto_of_antitoneOn_bddBelow {X : ℝ → ℝ} {B : ℝ}
    (hanti : AntitoneOn X (Ici 0)) (hbdd : ∀ t ≥ 0, B ≤ X t) :
    ∃ L : ℝ, B ≤ L ∧ (∀ t ≥ 0, L ≤ X t) ∧ Tendsto X atTop (𝓝 L) := by
  let S : Set ℝ := X '' Ici 0
  have hSne : S.Nonempty := ⟨X 0, 0, le_rfl, rfl⟩
  have hSbdd : BddBelow S := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  refine ⟨sInf S, le_csInf hSne (by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht),
    fun t ht ↦ csInf_le hSbdd ⟨t, ht, rfl⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) hε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := ht₀.trans ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hSbdd ⟨t, ht_nn, rfl⟩))]
  linarith [hanti ht₀ ht_nn ht]

/-- **Phase-line convergence (negative region):** for a `C¹` autonomous ODE `X' = F(X)` with
equilibria `F(X_low) = F(X_sep) = 0` and `F < 0` on `(X_low, X_sep)`, every trajectory starting in
`(X_low, X_sep)` stays in `(X_low, X_sep)`, decreases strictly, and converges to `X_low`. -/
theorem tendsto_of_mem_Ioo_neg {F X : ℝ → ℝ} {X_low X_sep : ℝ}
    (hF : ContDiff ℝ 1 F) (hlow : F X_low = 0) (hsep : F X_sep = 0)
    (hneg : ∀ x ∈ Ioo X_low X_sep, F x < 0)
    (hX : ∀ t ≥ 0, HasDerivAt X (F (X t)) t) (h0 : X 0 ∈ Ioo X_low X_sep) :
    (∀ t ≥ 0, X t ∈ Ioo X_low X_sep) ∧ StrictAntiOn X (Ici 0) ∧ Tendsto X atTop (𝓝 X_low) := by
  have hne_low := ne_of_equilibrium hF hlow hX h0.1.ne'
  have hne_sep := ne_of_equilibrium hF hsep hX h0.2.ne
  have hinv : ∀ t ≥ 0, X t ∈ Ioo X_low X_sep := fun t ht ↦ by
    have hcont : ContinuousOn X (Icc 0 t) := fun s hs ↦ (hX s hs.1).continuousAt.continuousWithinAt
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      obtain ⟨s, hs, hXs⟩ := intermediate_value_Icc' ht hcont ⟨hle, h0.1.le⟩
      exact hne_low s hs.1 hXs
    · by_contra hge; push Not at hge
      obtain ⟨s, hs, hXs⟩ := intermediate_value_Icc ht hcont ⟨h0.2.le, hge⟩
      exact hne_sep s hs.1 hXs
  have hanti : StrictAntiOn X (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t ht ↦ (hX t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        have ht' : 0 < t := by simpa [interior_Ici] using ht
        rw [(hX t ht'.le).deriv]; exact hneg (X t) (hinv t ht'.le)
  obtain ⟨L, hL_ge, hL_le, hlim⟩ :=
    tendsto_of_antitoneOn_bddBelow hanti.antitoneOn fun t ht ↦ (hinv t ht).1.le
  have hFL : F L = 0 := equilibrium_of_tendsto hF.continuous hX hlim
  have hL_eq : L = X_low := by
    refine le_antisymm ?_ hL_ge
    by_contra hgt; push Not at hgt
    linarith [hneg L ⟨hgt, (hL_le 0 le_rfl).trans_lt h0.2⟩]
  exact ⟨hinv, hanti, hL_eq ▸ hlim⟩

/-- **Phase-line convergence (positive region):** for a `C¹` autonomous ODE `X' = F(X)` with
equilibria `F(X_sep) = F(X_high) = 0` and `F > 0` on `(X_sep, X_high)`, every trajectory starting
in `(X_sep, X_high)` stays in `(X_sep, X_high)`, increases strictly, and converges to `X_high`. -/
theorem tendsto_of_mem_Ioo_pos {F X : ℝ → ℝ} {X_sep X_high : ℝ}
    (hF : ContDiff ℝ 1 F) (hsep : F X_sep = 0) (hhigh : F X_high = 0)
    (hpos : ∀ x ∈ Ioo X_sep X_high, 0 < F x)
    (hX : ∀ t ≥ 0, HasDerivAt X (F (X t)) t) (h0 : X 0 ∈ Ioo X_sep X_high) :
    (∀ t ≥ 0, X t ∈ Ioo X_sep X_high) ∧ StrictMonoOn X (Ici 0) ∧ Tendsto X atTop (𝓝 X_high) := by
  let F' : ℝ → ℝ := fun x ↦ -F (-x)
  let X' : ℝ → ℝ := fun t ↦ -X t
  have hF' : ContDiff ℝ 1 F' := (hF.comp contDiff_neg).neg
  have hX' : ∀ t ≥ 0, HasDerivAt X' (F' (X' t)) t := fun t ht ↦ by
    have h := (hX t ht).fun_neg
    simpa only [X', F', neg_neg] using h
  obtain ⟨hinv', hanti', hlim'⟩ :=
    tendsto_of_mem_Ioo_neg (X_low := -X_high) (X_sep := -X_sep) hF'
      (by simp [F', hhigh]) (by simp [F', hsep])
      (fun x hx ↦ neg_lt_zero.mpr (hpos (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩))
      hX' ⟨by linarith [h0.2], by linarith [h0.1]⟩
  refine ⟨fun t ht ↦ ⟨by linarith [(hinv' t ht).2], by linarith [(hinv' t ht).1]⟩,
    fun s hs t ht hst ↦ by linarith [hanti' hs ht hst], ?_⟩
  simpa only [X', neg_neg] using hlim'.neg

/-- **Phase-line convergence (upper region):** for a `C¹` autonomous ODE `X' = F(X)` with
`F(X_high) = 0` and `F < 0` on `(X_high, ∞)`, every trajectory starting above `X_high` stays above
`X_high`, decreases strictly, and converges to `X_high`. -/
theorem tendsto_of_gt_neg {F X : ℝ → ℝ} {X_high : ℝ}
    (hF : ContDiff ℝ 1 F) (hhigh : F X_high = 0) (hneg : ∀ x > X_high, F x < 0)
    (hX : ∀ t ≥ 0, HasDerivAt X (F (X t)) t) (h0 : X_high < X 0) :
    (∀ t ≥ 0, X_high < X t) ∧ StrictAntiOn X (Ici 0) ∧ Tendsto X atTop (𝓝 X_high) := by
  have hne := ne_of_equilibrium hF hhigh hX h0.ne'
  have hinv : ∀ t ≥ 0, X_high < X t := fun t ht ↦ by
    by_contra hle; push Not at hle
    have hcont : ContinuousOn X (Icc 0 t) := fun s hs ↦ (hX s hs.1).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hXs⟩ := intermediate_value_Icc' ht hcont ⟨hle, h0.le⟩
    exact hne s hs.1 hXs
  have hanti : StrictAntiOn X (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t ht ↦ (hX t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        have ht' : 0 < t := by simpa [interior_Ici] using ht
        rw [(hX t ht'.le).deriv]; exact hneg (X t) (hinv t ht'.le)
  obtain ⟨L, hL_ge, _, hlim⟩ :=
    tendsto_of_antitoneOn_bddBelow hanti.antitoneOn fun t ht ↦ (hinv t ht).le
  have hFL : F L = 0 := equilibrium_of_tendsto hF.continuous hX hlim
  have hL_eq : L = X_high := by
    refine le_antisymm ?_ hL_ge
    by_contra hgt; push Not at hgt
    linarith [hneg L hgt]
  exact ⟨hinv, hanti, hL_eq ▸ hlim⟩

/-- **Separatrix dichotomy for the autonomous projected KPPH equation eq. (4.10):**
given a remnant steady state `X_rem`, unstable separatrix `X_sep = \underline{X_ε}`, and
significant steady state `X_sig` with bistable sign profile, solutions starting in
`[X_rem, X_sep)` converge to `X_rem`, while solutions starting above `X_sep` converge to `X_sig`. -/
theorem reduced_kpph_separatrix_dichotomy {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (a b δ' : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ)
    {e₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (he : MemLp e₁ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {X_rem X_sep X_sig : ℝ}
    (hrem : reducedAutonField a b δ' (reducedHarvestFunc Ω ρ e₁) X_rem = 0)
    (hsep : reducedAutonField a b δ' (reducedHarvestFunc Ω ρ e₁) X_sep = 0)
    (hsig : reducedAutonField a b δ' (reducedHarvestFunc Ω ρ e₁) X_sig = 0)
    (hneg_lo : ∀ x ∈ Ioo X_rem X_sep,
      reducedAutonField a b δ' (reducedHarvestFunc Ω ρ e₁) x < 0)
    (hpos_mid : ∀ x ∈ Ioo X_sep X_sig,
      0 < reducedAutonField a b δ' (reducedHarvestFunc Ω ρ e₁) x)
    (hneg_hi : ∀ x > X_sig,
      reducedAutonField a b δ' (reducedHarvestFunc Ω ρ e₁) x < 0)
    {X : ℝ → ℝ}
    (hX : ∀ t ≥ 0,
      HasDerivAt X (reducedAutonField a b δ' (reducedHarvestFunc Ω ρ e₁) (X t)) t) :
    (X 0 ∈ Ico X_rem X_sep → Tendsto X atTop (𝓝 X_rem)) ∧
    (X_sep < X 0 → Tendsto X atTop (𝓝 X_sig)) := by
  have hF := contDiff_reducedAutonField hΩ a b δ' hε hρ he
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rcases eq_or_lt_of_le h0.1 with hEq | hlt
    · have hconst := eq_const_of_equilibrium hF hrem hX hEq.symm
      exact tendsto_const_nhds.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hconst t ht).symm)
    · exact (tendsto_of_mem_Ioo_neg hF hrem hsep hneg_lo hX ⟨hlt, h0.2⟩).2.2
  · rcases lt_trichotomy (X 0) X_sig with hlt | hEq | hgt
    · exact (tendsto_of_mem_Ioo_pos hF hsep hsig hpos_mid hX ⟨h0, hlt⟩).2.2
    · have hconst := eq_const_of_equilibrium hF hsig hX hEq
      exact tendsto_const_nhds.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hconst t ht).symm)
    · exact (tendsto_of_gt_neg hF hsig hneg_hi hX hgt).2.2

/-- Critical safe reserve fraction `\underline{\alpha}` (eq. (4.11)): infimum of
allowable fractions `α ∈ (0, 1]` whose terminal first-mode projection `yTProj α` exceeds the
separatrix `X_sep`. -/
noncomputable def criticalSafeAlpha (yTProj : ℝ → ℝ) (X_sep : ℝ) : ℝ :=
  sInf {α ∈ Ioc (0 : ℝ) 1 | X_sep < yTProj α}

theorem criticalSafeAlpha_def (yTProj : ℝ → ℝ) (X_sep : ℝ) :
    criticalSafeAlpha yTProj X_sep = sInf {α ∈ Ioc (0 : ℝ) 1 | X_sep < yTProj α} := rfl

/-- Below `\underline{\alpha}`, no reserve fraction `α ∈ (0, 1]` crosses the separatrix `X_sep`. -/
theorem lt_criticalSafeAlpha_imp_le {yTProj : ℝ → ℝ} {X_sep α : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) 1) (hlt : α < criticalSafeAlpha yTProj X_sep) :
    yTProj α ≤ X_sep := by
  by_contra hgt; push Not at hgt
  have hb : BddBelow {β ∈ Ioc (0 : ℝ) 1 | X_sep < yTProj β} := ⟨0, fun _ h ↦ h.1.1.le⟩
  exact not_le_of_gt hlt (csInf_le hb ⟨hα, hgt⟩)

/-- Above `\underline{\alpha}`, monotonicity of `yTProj` on `(0, 1]` and nonemptiness of the safe
set guarantee that the terminal projection strictly exceeds `X_sep` (eq. (4.11)). -/
theorem gt_criticalSafeAlpha_imp_gt {yTProj : ℝ → ℝ} {X_sep α : ℝ}
    (hmono : MonotoneOn yTProj (Ioc (0 : ℝ) 1))
    (hne : ({β ∈ Ioc (0 : ℝ) 1 | X_sep < yTProj β}).Nonempty)
    (hα : α ∈ Ioc (0 : ℝ) 1) (hgt : criticalSafeAlpha yTProj X_sep < α) :
    X_sep < yTProj α := by
  obtain ⟨α₀, ⟨hα₀_mem, hα₀_gt⟩, hα₀_lt⟩ := exists_lt_of_csInf_lt hne hgt
  exact hα₀_gt.trans_le (hmono hα₀_mem hα hα₀_lt.le)

/-- When the safe reserve set is nonempty, `\underline{\alpha}` lies in `[0, 1]`. -/
theorem criticalSafeAlpha_mem_Icc {yTProj : ℝ → ℝ} {X_sep : ℝ}
    (hne : ({β ∈ Ioc (0 : ℝ) 1 | X_sep < yTProj β}).Nonempty) :
    criticalSafeAlpha yTProj X_sep ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨α₀, hα₀⟩ := hne
  have hb : BddBelow {β ∈ Ioc (0 : ℝ) 1 | X_sep < yTProj β} := ⟨0, fun _ h ↦ h.1.1.le⟩
  exact ⟨le_csInf ⟨α₀, hα₀⟩ fun _ h ↦ h.1.1.le, (csInf_le hb hα₀).trans hα₀.1.2⟩

/-- Uniform control bound `C(α) = α M_tot / (K √|Λ₀| (T - τ))` derived from eq. (2.23). -/
noncomputable def uniformReserveBound (K : ℕ) (volLam Mtot τ T α : ℝ) : ℝ :=
  α * Mtot / ((K : ℝ) * Real.sqrt volLam * (T - τ))

theorem uniformReserveBound_def (K : ℕ) (volLam Mtot τ T α : ℝ) :
    uniformReserveBound K volLam Mtot τ T α =
      α * Mtot / ((K : ℝ) * Real.sqrt volLam * (T - τ)) := rfl

/-- Monotonicity of `uniformReserveBound` in the allowable reserve fraction `α`. -/
theorem uniformReserveBound_mono {volLam Mtot τ T α₁ α₂ : ℝ}
    (hK : 0 < K) (hvol : 0 < volLam) (hM : 0 ≤ Mtot) (hτT : τ < T) (hα : α₁ ≤ α₂) :
    uniformReserveBound K volLam Mtot τ T α₁ ≤ uniformReserveBound K volLam Mtot τ T α₂ := by
  rw [uniformReserveBound_def, uniformReserveBound_def]
  have hden : 0 < (K : ℝ) * Real.sqrt volLam * (T - τ) := by
    have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hT : 0 < T - τ := sub_pos.mpr hτT
    positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα hM) hden.le

/-- Verification of eq. (2.23): setting `C_j = uniformReserveBound K volLam Mtot τ T α` on `K`
equal-volume subdomains `|Λ_j| = volLam` yields unsupervised release `M_T = α M_tot`. -/
theorem unsupervisedRelease_uniformReserveBound
    {Λ : Fin K → Set (EuclideanSpace ℝ (Fin d))} {volLam Mtot τ T α : ℝ}
    (hK : 0 < K) (hvol : 0 < volLam) (hτT : τ < T)
    (hΛ : ∀ j : Fin K, volume.real (Λ j) = volLam) :
    unsupervisedRelease (fun _ ↦ uniformReserveBound K volLam Mtot τ T α) Λ τ T = α * Mtot := by
  rw [unsupervisedRelease_def, uniformReserveBound_def]
  simp_rw [hΛ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsq : Real.sqrt volLam ≠ 0 := (Real.sqrt_pos.mpr hvol).ne'
  have hT : T - τ ≠ 0 := (sub_pos.mpr hτT).ne'
  field_simp [hK', hsq, hT]

/-- Specialization to eq. (4.4) (`K = 8`, `|Λ_j| = 1 / 16`):
`C(α) = α M_tot / (2 (T - τ))`. -/
theorem uniformReserveBound_paper_case (Mtot τ T α : ℝ) :
    uniformReserveBound 8 (1 / 16 : ℝ) Mtot τ T α = α * Mtot / (2 * (T - τ)) := by
  rw [uniformReserveBound_def]
  have hsq : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

/-- **Constraint-inactivity saturation (`\overline{\alpha}`, Section 4.5):** when `C(α_bar)` exceeds
the maximal unconstrained control amplitude `-(w*(t)_j) / κ ≥ 0` across all `t ∈ [τ, T]` and
`j : Fin K`, for every `α ≥ α_bar` the box-constrained control law coincides identically with the
unconstrained control law `-(1 / κ) • w*(t)`. -/
theorem galerkinControlLaw_eq_unconstrained_of_alpha_ge
    {volLam Mtot τ T κ α_bar α : ℝ}
    (hK : 0 < K) (hvol : 0 < volLam) (hM : 0 ≤ Mtot) (hτT : τ < T) (hκ : 0 < κ)
    (w_star : ℝ → EuclideanSpace ℝ (Fin K))
    (hnonneg : ∀ t ∈ Icc τ T, ∀ j : Fin K, 0 ≤ -(w_star t j))
    (hupper : ∀ t ∈ Icc τ T, ∀ j : Fin K,
      -(w_star t j) / κ ≤ uniformReserveBound K volLam Mtot τ T α_bar)
    (hα : α_bar ≤ α) :
    ∀ t ∈ Icc τ T,
      galerkinControlLaw κ (fun _ ↦ uniformReserveBound K volLam Mtot τ T α) (w_star t) =
        -(1 / κ) • w_star t := by
  intro t ht
  have hC_le := uniformReserveBound_mono (K := K) hK hvol hM hτT hα
  ext j
  have h1 : 0 ≤ -(w_star t j) := hnonneg t ht j
  have h2 : -(w_star t j) ≤ κ * uniformReserveBound K volLam Mtot τ T α :=
    ((div_le_iff₀ hκ).mp ((hupper t ht j).trans hC_le)).trans_eq (mul_comm _ _)
  simp only [galerkinControlLaw_apply, PiLp.smul_apply, smul_eq_mul,
    not_lt.mpr h1, ↓reduceIte, h2]

/-- **Upper-constraint saturation without sign assumption:** once `C(α_bar)` exceeds `-(w*(t)_j)/κ`
on `[τ, T]`, the box-constrained control law is independent of `α` for all `α ≥ α_bar`. -/
theorem galerkinControlLaw_saturates_of_alpha_ge
    {volLam Mtot τ T κ α_bar α : ℝ}
    (hK : 0 < K) (hvol : 0 < volLam) (hM : 0 ≤ Mtot) (hτT : τ < T) (hκ : 0 < κ)
    (w_star : ℝ → EuclideanSpace ℝ (Fin K))
    (hupper : ∀ t ∈ Icc τ T, ∀ j : Fin K,
      -(w_star t j) / κ ≤ uniformReserveBound K volLam Mtot τ T α_bar)
    (hα : α_bar ≤ α) :
    ∀ t ∈ Icc τ T,
      galerkinControlLaw κ (fun _ ↦ uniformReserveBound K volLam Mtot τ T α) (w_star t) =
        galerkinControlLaw κ (fun _ ↦ uniformReserveBound K volLam Mtot τ T α_bar) (w_star t) := by
  intro t ht
  have hC_le := uniformReserveBound_mono (K := K) hK hvol hM hτT hα
  ext j
  have hbar : -(w_star t j) ≤ κ * uniformReserveBound K volLam Mtot τ T α_bar :=
    ((div_le_iff₀ hκ).mp (hupper t ht j)).trans_eq (mul_comm _ _)
  have hal : -(w_star t j) ≤ κ * uniformReserveBound K volLam Mtot τ T α :=
    hbar.trans (mul_le_mul_of_nonneg_left hC_le hκ.le)
  simp only [galerkinControlLaw_apply, hbar, hal, ↓reduceIte]

end PhaseLineAndAlpha

end Papers.arxiv_2007_11785
