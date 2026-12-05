module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSemigroup
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSmooth
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Positivity, Bivariate Stein's Lemma, and 1D Ornstein–Uhlenbeck Semigroup

This module provides the analytic primitives used in the Mossel–Neeman heat-flow proof of the
one-dimensional Two-Function Borell Isoperimetric Inequality:

1. Strict positivity of the standard Gaussian quadrant function `Λ_ρ(α, β)` for `|ρ| < 1` and
   `α, β > 0`.
2. Bivariate Stein's integration-by-parts identities for correlated Gaussian pairs
   `(X, Y) ∼ N(0, [[1, s], [s, 1]])`.
3. Smoothness, the Fokker–Planck / Ornstein–Uhlenbeck heat equation
   `σ ∂_σ (U_σ f)(x) = x ∂_x (U_σ f)(x) - ∂_{xx} (U_σ f)(x)`, global derivative bounds, and
   `σ → 0⁺` / `σ → 1⁻` limits for the one-dimensional Gaussian noise operator `U_σ`.

## Main definitions

* `Papers.lipics_icalp_2020_62.noise1D`: one-dimensional Gaussian noise operator
  `(U_σ f)(x) = E[f(σ x + √(1 - σ²) g)]`.
* `Papers.lipics_icalp_2020_62.noise1DDerivX`: spatial first derivative `∂_x (U_σ f)(x)`.
* `Papers.lipics_icalp_2020_62.noise1DDerivXX`: spatial second derivative `∂_{xx} (U_σ f)(x)`.
* `Papers.lipics_icalp_2020_62.noise1DDerivSigma`: noise-parameter derivative `∂_σ (U_σ f)(x)`.

## Main results

* `Papers.lipics_icalp_2020_62.gaussianQuadrant_pos`: `0 < Λ_ρ(α, β)` for `|ρ| < 1`, `α, β > 0`.
* `Papers.lipics_icalp_2020_62.correlatedGaussian_bivariate_stein_fst` and
  `Papers.lipics_icalp_2020_62.correlatedGaussian_bivariate_stein_snd`: bivariate Stein lemmas.
* `Papers.lipics_icalp_2020_62.noise1D_heat_eq`: the one-dimensional Ornstein–Uhlenbeck PDE.
* `Papers.lipics_icalp_2020_62.tendsto_noise1D_zero` and
  `Papers.lipics_icalp_2020_62.tendsto_integral_abs_noise1D_sub`: endpoint limits.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

namespace Papers.lipics_icalp_2020_62

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### Strict positivity of the standard Gaussian CDF and quadrant function -/

private theorem cdf_gaussianReal_pos (x : ℝ) : 0 < Φ x := by
  rw [cdf_gaussianReal_eq_integral 0 one_ne_zero]
  set c : ℝ := φ (|x| + 1)
  have hc : 0 < c := gaussianPDFReal_pos 0 1 (|x| + 1) one_ne_zero
  have hsub : Icc (x - 1) x ⊆ Iic x := fun y hy => hy.2
  have hbound : ∀ y ∈ Icc (x - 1) x, c ≤ φ y := by
    intro y hy
    have habs : |y| ≤ |x| + 1 := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, le_abs_self x, neg_abs_le x]
    have hsq : y ^ 2 ≤ (|x| + 1) ^ 2 := by
      rw [← sq_abs y]
      exact sq_le_sq' (by linarith [abs_nonneg y, abs_nonneg x]) habs
    simp only [c, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    gcongr
  have hint_Iic : IntegrableOn φ (Iic x) := (integrable_gaussianPDFReal 0 1).integrableOn
  have hint_Icc : IntegrableOn φ (Icc (x - 1) x) := (integrable_gaussianPDFReal 0 1).integrableOn
  have h1 : ∫ _ in Icc (x - 1) x, c ≤ ∫ y in Icc (x - 1) x, φ y :=
    setIntegral_mono_on (integrableOn_const (by simp)) hint_Icc measurableSet_Icc hbound
  have h2 : ∫ y in Icc (x - 1) x, φ y ≤ ∫ y in Iic x, φ y :=
    setIntegral_mono_set hint_Iic (ae_of_all _ fun y => gaussianPDFReal_nonneg 0 1 y)
      (Eventually.of_forall hsub)
  have hvol : ∫ _ in Icc (x - 1) x, c = c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
    norm_num
  linarith

/-- For `|ρ| < 1` and `α, β > 0`, the Gaussian quadrant probability `Λ_ρ(α, β)` is strictly
positive. -/
theorem gaussianQuadrant_pos {ρ α β : ℝ} (hρ : |ρ| < 1) (hα : 0 < α) (hβ : 0 < β) :
    0 < gaussianQuadrant ρ α β := by
  set a := min (α / 2) (1 / 2)
  set b := min (β / 2) (1 / 2)
  have ha : a ∈ Ioo 0 1 :=
    ⟨lt_min (half_pos hα) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hb : b ∈ Ioo 0 1 :=
    ⟨lt_min (half_pos hβ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hmono : gaussianQuadrant ρ a b ≤ gaussianQuadrant ρ α β :=
    gaussianQuadrant_mono ρ ((min_le_left _ _).trans (by linarith))
      ((min_le_left _ _).trans (by linarith))
  refine lt_of_lt_of_le ?_ hmono
  set t := gaussianQuantile a
  set t' := gaussianQuantile b
  rw [← cdf_gaussianQuantile ha, ← cdf_gaussianQuantile hb, gaussianQuadrant_cdf_cdf,
    measureReal_correlatedGaussian_setOf_le_and_le hρ]
  have hs : 0 < √(1 - ρ ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ))
  set m : ℝ := φ (|t| + 1) * Φ ((t' - |ρ| * (|t| + 1)) / √(1 - ρ ^ 2))
  have hm : 0 < m := mul_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (cdf_gaussianReal_pos _)
  have hint : Integrable (fun x => φ x * Φ ((t' - ρ * x) / √(1 - ρ ^ 2))) := by
    refine (integrable_gaussianPDFReal 0 1).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((continuous_gaussianPDFReal 0 1).mul
        ((continuous_cdf_gaussianReal 0 one_ne_zero).comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
        abs_of_nonneg (cdf_nonneg _ _)]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 x) (cdf_le_one _ _)
  have hbound : ∀ x ∈ Icc (t - 1) t, m ≤ φ x * Φ ((t' - ρ * x) / √(1 - ρ ^ 2)) := by
    intro x hx
    have habs : |x| ≤ |t| + 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, le_abs_self t, neg_abs_le t]
    have hφ : φ (|t| + 1) ≤ φ x := by
      have hsq : x ^ 2 ≤ (|t| + 1) ^ 2 := by
        rw [← sq_abs x]
        exact sq_le_sq' (by linarith [abs_nonneg x, abs_nonneg t]) habs
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      gcongr
    have hΦ : Φ ((t' - |ρ| * (|t| + 1)) / √(1 - ρ ^ 2)) ≤ Φ ((t' - ρ * x) / √(1 - ρ ^ 2)) := by
      refine monotone_cdf (gaussianReal 0 1) ?_
      have hρx : ρ * x ≤ |ρ| * (|t| + 1) :=
        (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg ρ))
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    exact mul_le_mul hφ hΦ (cdf_nonneg _ _) (gaussianPDFReal_nonneg 0 1 x)
  have h1 : ∫ _ in Icc (t - 1) t, m ≤
      ∫ x in Icc (t - 1) t, φ x * Φ ((t' - ρ * x) / √(1 - ρ ^ 2)) :=
    setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc hbound
  have h2 : ∫ x in Icc (t - 1) t, φ x * Φ ((t' - ρ * x) / √(1 - ρ ^ 2)) ≤
      ∫ x in Iic t, φ x * Φ ((t' - ρ * x) / √(1 - ρ ^ 2)) :=
    setIntegral_mono_set hint.integrableOn
      (ae_of_all _ fun x => mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (cdf_nonneg _ _))
      (Eventually.of_forall fun _ hx => hx.2)
  have hvol : ∫ _ in Icc (t - 1) t, m = m := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
    norm_num
  linarith

/-! ### Bivariate Stein's lemma for correlated Gaussians -/

/-- Bivariate Stein's identity with respect to the first coordinate of an `s`-correlated standard
Gaussian pair. -/
theorem correlatedGaussian_bivariate_stein_fst {s : ℝ}
    {F F₁ F₂ : ℝ × ℝ → ℝ}
    (hF : ∀ p, HasFDerivAt F
      (F₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + F₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hFi : Integrable F (correlatedGaussian s))
    (hxF : Integrable (fun p => p.1 * F p) (correlatedGaussian s))
    (hF₁i : Integrable F₁ (correlatedGaussian s))
    (hF₂i : Integrable F₂ (correlatedGaussian s)) :
    ∫ p, p.1 * F p ∂correlatedGaussian s = ∫ p, (F₁ p + s * F₂ p) ∂correlatedGaussian s := by
  let T : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, s * q.1 + √(1 - s ^ 2) * q.2)
  have hTm : Measurable T := by fun_prop
  have hμ : correlatedGaussian s = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map T :=
    correlatedGaussian_def s
  have hsum_i : Integrable (fun p => F₁ p + s * F₂ p) (correlatedGaussian s) :=
    hF₁i.add (hF₂i.const_mul s)
  rw [hμ] at hFi hxF hF₁i hF₂i hsum_i ⊢
  have hFi' : Integrable (F ∘ T) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_map_measure hFi.1 hTm.aemeasurable).mp hFi
  have hxF' : Integrable (fun q => q.1 * F (T q)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_map_measure hxF.1 hTm.aemeasurable).mp hxF
  have hsum_i' : Integrable (fun q => F₁ (T q) + s * F₂ (T q))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_map_measure hsum_i.1 hTm.aemeasurable).mp hsum_i
  rw [integral_map hTm.aemeasurable hxF.1, integral_map hTm.aemeasurable hsum_i.1,
    integral_prod_symm _ hxF', integral_prod_symm _ hsum_i']
  refine integral_congr_ae ?_
  filter_upwards [hFi'.prod_left_ae, hxF'.prod_left_ae, hsum_i'.prod_left_ae] with z h1 h2 h3
  have hd : ∀ x : ℝ, HasDerivAt (fun x => F (x, s * x + √(1 - s ^ 2) * z))
      (F₁ (x, s * x + √(1 - s ^ 2) * z) + s * F₂ (x, s * x + √(1 - s ^ 2) * z)) x := by
    intro x
    have hlin : HasDerivAt (fun x : ℝ => (x, s * x + √(1 - s ^ 2) * z)) (1, s) x := by
      have hfst : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id' x
      have hsnd : HasDerivAt (fun x : ℝ => s * x + √(1 - s ^ 2) * z) s x := by
        exact (((hasDerivAt_id' x).const_mul s).add_const (√(1 - s ^ 2) * z)).congr_deriv (by ring)
      exact hfst.prodMk hsnd
    have hcomp := (hF (x, s * x + √(1 - s ^ 2) * z)).comp_hasDerivAt x hlin
    exact hcomp.congr_deriv (by simp; ring)
  have hstein := integral_sub_mul_gaussianReal (μ := 0) (v := 1) hd h1
    (h2.congr (ae_of_all _ fun x => by simp [T])) h3
  simpa [T] using hstein

/-- Bivariate Stein's identity with respect to the second coordinate of an `s`-correlated standard
Gaussian pair (`|s| ≤ 1`). -/
theorem correlatedGaussian_bivariate_stein_snd {s : ℝ} (hs : |s| ≤ 1)
    {F F₁ F₂ : ℝ × ℝ → ℝ}
    (hF : ∀ p, HasFDerivAt F
      (F₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + F₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hFi : Integrable F (correlatedGaussian s))
    (hyF : Integrable (fun p => p.2 * F p) (correlatedGaussian s))
    (hF₁i : Integrable F₁ (correlatedGaussian s))
    (hF₂i : Integrable F₂ (correlatedGaussian s)) :
    ∫ p, p.2 * F p ∂correlatedGaussian s = ∫ p, (s * F₁ p + F₂ p) ∂correlatedGaussian s := by
  let G : ℝ × ℝ → ℝ := F ∘ Prod.swap
  let G₁ : ℝ × ℝ → ℝ := F₂ ∘ Prod.swap
  let G₂ : ℝ × ℝ → ℝ := F₁ ∘ Prod.swap
  have hG : ∀ p, HasFDerivAt G
      (G₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + G₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p
    have hswap : HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hcomp := (hF p.swap).comp p hswap
    have hlin : (F₁ p.swap • ContinuousLinearMap.fst ℝ ℝ ℝ +
          F₂ p.swap • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) =
        G₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + G₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      ext <;> simp [G₁, G₂, add_comm]
    rwa [hlin] at hcomp
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodComm
  have hmp : MeasurePreserving e (correlatedGaussian s) (correlatedGaussian s) :=
    ⟨e.measurable, correlatedGaussian_map_swap hs⟩
  have hstep := correlatedGaussian_bivariate_stein_fst hG
    (hmp.integrable_comp_of_integrable hFi)
    ((hmp.integrable_comp_of_integrable hyF).congr (ae_of_all _ fun p => rfl))
    (hmp.integrable_comp_of_integrable hF₂i)
    (hmp.integrable_comp_of_integrable hF₁i)
  have he (p : ℝ × ℝ) : e p = p.swap := rfl
  have hL : ∫ p, p.1 * G p ∂correlatedGaussian s = ∫ p, p.2 * F p ∂correlatedGaussian s := by
    have := hmp.integral_comp' (g := fun p : ℝ × ℝ => p.2 * F p)
    simp only [he, Prod.snd_swap] at this
    exact this
  have hR : ∫ p, (G₁ p + s * G₂ p) ∂correlatedGaussian s =
      ∫ p, (s * F₁ p + F₂ p) ∂correlatedGaussian s := by
    have := hmp.integral_comp' (g := fun p : ℝ × ℝ => s * F₁ p + F₂ p)
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun p => by simp [G₁, G₂, he, add_comm])
  rw [← hL, ← hR, hstep]

/-! ### 1D Ornstein–Uhlenbeck kernel, heat equation, and derivative bounds -/

/-- One-dimensional Gaussian noise operator `(U_σ f)(x) = E[f(σ x + √(1 - σ²) g)]`. -/
noncomputable def noise1D (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ g, f (σ * x + √(1 - σ ^ 2) * g) ∂gaussianReal 0 1

/-- Explicit Gaussian transition kernel `φ_{σ x, 1 - σ²}(y)` for `|σ| < 1`. -/
private noncomputable def ouKernel (σ x y : ℝ) : ℝ :=
  (√(2 * π * (1 - σ ^ 2)))⁻¹ * rexp (-(y - σ * x) ^ 2 / (2 * (1 - σ ^ 2)))

private noncomputable def ouKernelX (σ x y : ℝ) : ℝ :=
  (σ * (y - σ * x) / (1 - σ ^ 2)) * ouKernel σ x y

private noncomputable def ouKernelXX (σ x y : ℝ) : ℝ :=
  (σ ^ 2 * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)) * ouKernel σ x y

private noncomputable def ouKernelSigma (σ x y : ℝ) : ℝ :=
  (σ / (1 - σ ^ 2) + x * (y - σ * x) / (1 - σ ^ 2) -
    σ * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2) * ouKernel σ x y

/-- Spatial first derivative `∂_x (U_σ f)(x)` expressed via the differentiated Gaussian kernel. -/
noncomputable def noise1DDerivX (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, ouKernelX σ x y * f y

/-- Spatial second derivative `∂_{xx} (U_σ f)(x)` expressed via the twice-differentiated kernel. -/
noncomputable def noise1DDerivXX (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, ouKernelXX σ x y * f y

/-- Noise-parameter derivative `∂_σ (U_σ f)(x)` expressed via the `σ`-differentiated kernel. -/
noncomputable def noise1DDerivSigma (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, ouKernelSigma σ x y * f y

private theorem continuous_ouKernel (σ x : ℝ) : Continuous (ouKernel σ x) := by
  unfold ouKernel; fun_prop

private theorem continuous_ouKernelX (σ x : ℝ) : Continuous (ouKernelX σ x) := by
  unfold ouKernelX ouKernel; fun_prop

private theorem continuous_ouKernelXX (σ x : ℝ) : Continuous (ouKernelXX σ x) := by
  unfold ouKernelXX ouKernel; fun_prop

private theorem continuous_ouKernelSigma (σ x : ℝ) : Continuous (ouKernelSigma σ x) := by
  unfold ouKernelSigma ouKernel; fun_prop

private theorem ouKernel_eq_gaussianPDFReal {σ : ℝ} (hσ : |σ| < 1) (x y : ℝ) :
    ouKernel σ x y = gaussianPDFReal (σ * x) (1 - σ ^ 2).toNNReal y := by
  have hv : 0 < 1 - σ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)
  simp only [ouKernel, gaussianPDFReal_def, Real.coe_toNNReal _ hv.le]

private theorem ouKernel_nonneg (σ x y : ℝ) : 0 ≤ ouKernel σ x y := by
  unfold ouKernel; positivity

private theorem ouKernel_pde {σ : ℝ} (hσ : |σ| < 1) (x y : ℝ) :
    σ * ouKernelSigma σ x y = x * ouKernelX σ x y - ouKernelXX σ x y := by
  have hv : 1 - σ ^ 2 ≠ 0 := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)).ne'
  simp only [ouKernelSigma, ouKernelX, ouKernelXX]
  field_simp [hv]
  ring

private theorem hasDerivAt_ouKernel_x {σ : ℝ} (hσ : |σ| < 1) (x y : ℝ) :
    HasDerivAt (fun t => ouKernel σ t y) (ouKernelX σ x y) x := by
  have hv : 1 - σ ^ 2 ≠ 0 := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)).ne'
  have h1 : HasDerivAt (fun t => y - σ * t) (-σ) x :=
    (((hasDerivAt_id' x).const_mul σ).const_sub y).congr_deriv (by ring)
  have hpow : HasDerivAt (fun t => (y - σ * t) ^ 2) (2 * (y - σ * x) * (-σ)) x :=
    (h1.pow 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => -(y - σ * t) ^ 2 / (2 * (1 - σ ^ 2)))
      (-(2 * (y - σ * x) * (-σ)) / (2 * (1 - σ ^ 2))) x :=
    hpow.neg.div_const (2 * (1 - σ ^ 2))
  have h3 : HasDerivAt (fun t => (√(2 * π * (1 - σ ^ 2)))⁻¹ *
      rexp (-(y - σ * t) ^ 2 / (2 * (1 - σ ^ 2))))
      ((√(2 * π * (1 - σ ^ 2)))⁻¹ *
        (rexp (-(y - σ * x) ^ 2 / (2 * (1 - σ ^ 2))) *
          (-(2 * (y - σ * x) * (-σ)) / (2 * (1 - σ ^ 2))))) x :=
    h2.exp.const_mul (√(2 * π * (1 - σ ^ 2)))⁻¹
  refine h3.congr_deriv ?_
  simp only [ouKernelX, ouKernel]
  field_simp [hv]

private theorem hasDerivAt_ouKernelX_x {σ : ℝ} (hσ : |σ| < 1) (x y : ℝ) :
    HasDerivAt (fun t => ouKernelX σ t y) (ouKernelXX σ x y) x := by
  have hv : 1 - σ ^ 2 ≠ 0 := (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)).ne'
  have hf : HasDerivAt (fun t => σ * (y - σ * t) / (1 - σ ^ 2))
      (-(σ ^ 2) / (1 - σ ^ 2)) x := by
    have h1 : HasDerivAt (fun t => y - σ * t) (-σ) x :=
      (((hasDerivAt_id' x).const_mul σ).const_sub y).congr_deriv (by ring)
    exact ((h1.const_mul σ).div_const (1 - σ ^ 2)).congr_deriv (by ring)
  refine (hf.mul (hasDerivAt_ouKernel_x hσ x y)).congr_deriv ?_
  simp only [ouKernelX, ouKernelXX]
  field_simp [hv]
  ring

private theorem hasDerivAt_ouKernel_sigma {σ : ℝ} (hσ : |σ| < 1) (x y : ℝ) :
    HasDerivAt (fun s => ouKernel s x y) (ouKernelSigma σ x y) σ := by
  have hvpos : 0 < 1 - σ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)
  have hv : 1 - σ ^ 2 ≠ 0 := hvpos.ne'
  have h2πv : 0 < 2 * π * (1 - σ ^ 2) := by positivity
  have hsq_id : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * σ) σ :=
    (((hasDerivAt_id' σ).pow 2).const_sub 1).congr_deriv (by ring)
  have hinner : HasDerivAt (fun s => 2 * π * (1 - s ^ 2)) (2 * π * (-2 * σ)) σ :=
    hsq_id.const_mul (2 * π)
  have hsqrt : HasDerivAt (fun s => √(2 * π * (1 - s ^ 2)))
      ((1 / (2 * √(2 * π * (1 - σ ^ 2)))) * (2 * π * (-2 * σ))) σ :=
    (Real.hasDerivAt_sqrt h2πv.ne').comp σ hinner
  have hpre : HasDerivAt (fun s => (√(2 * π * (1 - s ^ 2)))⁻¹)
      (-((1 / (2 * √(2 * π * (1 - σ ^ 2)))) * (2 * π * (-2 * σ))) /
        (√(2 * π * (1 - σ ^ 2))) ^ 2) σ :=
    hsqrt.inv (Real.sqrt_pos.mpr h2πv).ne'
  have hnum : HasDerivAt (fun s => -(y - s * x) ^ 2) (-(2 * (y - σ * x) * (-x))) σ := by
    have h1 : HasDerivAt (fun s => y - s * x) (-x) σ :=
      (((hasDerivAt_id' σ).mul_const x).const_sub y).congr_deriv (by ring)
    exact ((h1.pow 2).congr_deriv (by ring)).neg
  have hden : HasDerivAt (fun s => 2 * (1 - s ^ 2)) (2 * (-2 * σ)) σ :=
    hsq_id.const_mul 2
  have hexp_arg : HasDerivAt (fun s => -(y - s * x) ^ 2 / (2 * (1 - s ^ 2)))
      ((-(2 * (y - σ * x) * (-x)) * (2 * (1 - σ ^ 2)) -
        (-(y - σ * x) ^ 2) * (2 * (-2 * σ))) / (2 * (1 - σ ^ 2)) ^ 2) σ :=
    hnum.div hden (by positivity)
  refine (hpre.mul hexp_arg.exp).congr_deriv ?_
  have hsq_sqrt : (√(2 * π * (1 - σ ^ 2))) ^ 2 = 2 * π * (1 - σ ^ 2) := Real.sq_sqrt h2πv.le
  simp only [ouKernelSigma, ouKernel]
  rw [hsq_sqrt]
  have hsqrt_ne : √(2 * π * (1 - σ ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr h2πv).ne'
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hv, hsqrt_ne, hπ]
  ring

private theorem integrable_poly_exp_quarter :
    Integrable (fun y : ℝ => (1 + y ^ 2) * rexp (-y ^ 2 / 4)) := by
  have hv : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hpoly : Integrable (fun y : ℝ => (1 + y ^ 2)) (gaussianReal 0 2) := by
    have hp : Integrable (fun y : ℝ => (1 + Polynomial.X ^ 2 : Polynomial ℝ).eval y)
        (gaussianReal 0 2) := integrable_eval_gaussianReal _
    exact hp.congr (ae_of_all _ fun y => by simp)
  rw [integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal hv] at hpoly
  refine (hpoly.const_mul (√(2 * π * 2))).congr (ae_of_all _ fun y => ?_)
  have hpos : 0 < √(2 * π * (2 : ℝ)) := by positivity
  simp only [gaussianPDFReal_def, NNReal.coe_ofNat, sub_zero]
  have hdiv : -(y ^ 2) / (2 * 2) = -y ^ 2 / 4 := by ring
  rw [hdiv]
  field_simp [hpos.ne']

private theorem ouKernel_le_exp_quarter {r B : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B)
    {σ x : ℝ} (hσ : |σ| ≤ r) (hx : |x| ≤ B) (y : ℝ) :
    ouKernel σ x y ≤ (√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (B ^ 2 / (2 * (1 - r ^ 2))) *
      rexp (-y ^ 2 / 4) := by
  have hv1 : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
  have hv : 1 - r ^ 2 ≤ 1 - σ ^ 2 := by
    have : σ ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs σ]
      exact sq_le_sq' (by linarith [abs_nonneg σ]) hσ
    linarith
  have hvσ : 0 < 1 - σ ^ 2 := hv1.trans_le hv
  have hvσ1 : 1 - σ ^ 2 ≤ 1 := by nlinarith [sq_nonneg σ]
  have hσx : |σ * x| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul hσ hx (abs_nonneg x) hr0).trans (by nlinarith)
  have hquad : y ^ 2 / 2 - B ^ 2 ≤ (y - σ * x) ^ 2 := by
    have h1 : (σ * x) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (σ * x)]
      exact sq_le_sq' (by linarith [abs_nonneg (σ * x)]) hσx
    nlinarith [sq_nonneg (y - 2 * (σ * x))]
  have hexp_le : -(y - σ * x) ^ 2 / (2 * (1 - σ ^ 2)) ≤
      B ^ 2 / (2 * (1 - r ^ 2)) + -y ^ 2 / 4 := by
    have h1 : -(y - σ * x) ^ 2 / (2 * (1 - σ ^ 2)) ≤
        (-y ^ 2 / 2 + B ^ 2) / (2 * (1 - σ ^ 2)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (-y ^ 2 / 2) / (2 * (1 - σ ^ 2)) ≤ -y ^ 2 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg y]
    have h3 : B ^ 2 / (2 * (1 - σ ^ 2)) ≤ B ^ 2 / (2 * (1 - r ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg B) (by positivity) (by linarith)
    calc -(y - σ * x) ^ 2 / (2 * (1 - σ ^ 2))
        ≤ (-y ^ 2 / 2 + B ^ 2) / (2 * (1 - σ ^ 2)) := h1
      _ = (-y ^ 2 / 2) / (2 * (1 - σ ^ 2)) + B ^ 2 / (2 * (1 - σ ^ 2)) := add_div _ _ _
      _ ≤ -y ^ 2 / 4 + B ^ 2 / (2 * (1 - r ^ 2)) := add_le_add h2 h3
      _ = B ^ 2 / (2 * (1 - r ^ 2)) + -y ^ 2 / 4 := add_comm _ _
  have hpre : (√(2 * π * (1 - σ ^ 2)))⁻¹ ≤ (√(2 * π * (1 - r ^ 2)))⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.pi_pos]
  calc ouKernel σ x y
      = (√(2 * π * (1 - σ ^ 2)))⁻¹ * rexp (-(y - σ * x) ^ 2 / (2 * (1 - σ ^ 2))) := rfl
    _ ≤ (√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (B ^ 2 / (2 * (1 - r ^ 2)) + -y ^ 2 / 4) :=
        mul_le_mul hpre (Real.exp_le_exp.mpr hexp_le) (exp_nonneg _) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

private theorem gaussianReal_map_affine_noisy {σ : ℝ} (hσ : |σ| < 1) (x : ℝ) :
    (gaussianReal 0 1).map (fun g : ℝ => σ * x + √(1 - σ ^ 2) * g) =
      gaussianReal (σ * x) (1 - σ ^ 2).toNNReal := by
  have hv : 0 < 1 - σ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(1 - σ ^ 2))
  have h2 := gaussianReal_map_add_const (μ := 0) (v := (1 - σ ^ 2).toNNReal) (σ * x)
  have hvar : NNReal.mk ((√(1 - σ ^ 2)) ^ 2) (sq_nonneg _) * 1 = (1 - σ ^ 2).toNNReal := by
    ext
    simp [Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]
  rw [mul_zero, hvar] at h
  have hfun : (fun g : ℝ => σ * x + √(1 - σ ^ 2) * g) =
      (fun t => t + σ * x) ∘ (fun g => √(1 - σ ^ 2) * g) := by
    funext g; dsimp only [Function.comp]; ring
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), h, h2, zero_add]

private theorem noise1D_eq_integral_ouKernel {σ : ℝ} (hσ : |σ| < 1)
    {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    noise1D σ f x = ∫ y, ouKernel σ x y * f y := by
  have hv : (1 - σ ^ 2).toNNReal ≠ 0 := by
    simpa [sub_pos] using (sq_lt_one_iff_abs_lt_one σ).mpr hσ
  unfold noise1D
  rw [← integral_map (by fun_prop) hf.aestronglyMeasurable, gaussianReal_map_affine_noisy hσ x,
    integral_gaussianReal_eq_integral_smul hv]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [smul_eq_mul, ouKernel_eq_gaussianPDFReal hσ]

/-- The 1D Gaussian noise operator preserves value bounds `f y ∈ [a, b]`. -/
theorem noise1D_mem_Icc {σ a b : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hfab : ∀ y, f y ∈ Icc a b) (x : ℝ) : noise1D σ f x ∈ Icc a b := by
  have hint : Integrable (fun g => f (σ * x + √(1 - σ ^ 2) * g)) (gaussianReal 0 1) :=
    Integrable.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable (max |a| |b|)
      (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs, abs_le]
        have := hfab (σ * x + √(1 - σ ^ 2) * g)
        constructor
        · linarith [this.1, neg_abs_le a, le_max_left |a| |b|]
        · linarith [this.2, le_abs_self b, le_max_right |a| |b|])
  refine ⟨?_, ?_⟩
  · calc a = ∫ _ : ℝ, a ∂gaussianReal 0 1 := by simp
      _ ≤ noise1D σ f x := integral_mono (integrable_const a) hint fun g => (hfab _).1
  · calc noise1D σ f x ≤ ∫ _ : ℝ, b ∂gaussianReal 0 1 :=
        integral_mono hint (integrable_const b) fun g => (hfab _).2
      _ = b := by simp

private theorem integrable_ouKernel_mul {σ : ℝ} (hσ : |σ| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    Integrable (fun y => ouKernel σ x y * f y) := by
  refine (integrable_poly_exp_quarter.const_mul
    ((√(2 * π * (1 - |σ| ^ 2)))⁻¹ * rexp (|x| ^ 2 / (2 * (1 - |σ| ^ 2))))).mono'
    ((continuous_ouKernel σ x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  have hK := ouKernel_le_exp_quarter (abs_nonneg σ) hσ (abs_nonneg x) le_rfl le_rfl y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouKernel_nonneg σ x y),
    abs_of_nonneg (hf01 y).1]
  have h1y : rexp (-y ^ 2 / 4) ≤ (1 + y ^ 2) * rexp (-y ^ 2 / 4) :=
    le_mul_of_one_le_left (exp_nonneg _) (by nlinarith [sq_nonneg y])
  calc ouKernel σ x y * f y ≤ ouKernel σ x y :=
        mul_le_of_le_one_right (ouKernel_nonneg σ x y) (hf01 y).2
    _ ≤ _ := hK.trans (mul_le_mul_of_nonneg_left h1y (by positivity))

private theorem abs_ouKernelX_mul_le {σ B : ℝ} (hσ : |σ| < 1) (hB : 0 ≤ B)
    {t : ℝ} (htB : |t| ≤ B) {f : ℝ → ℝ} (hf01 : ∀ y, f y ∈ Icc 0 1) (y : ℝ) :
    ‖ouKernelX σ t y * f y‖ ≤
      ((|σ| / (1 - σ ^ 2)) * (1 + B) *
        ((√(2 * π * (1 - |σ| ^ 2)))⁻¹ * rexp (B ^ 2 / (2 * (1 - |σ| ^ 2))))) *
      ((1 + y ^ 2) * rexp (-y ^ 2 / 4)) := by
  have hv : 0 < 1 - σ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)
  have hK := ouKernel_le_exp_quarter (abs_nonneg σ) hσ hB le_rfl htB y
  have hy : |y - σ * t| ≤ (1 + B) * (1 + y ^ 2) := by
    have h1 : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
    have h2 : |σ * t| ≤ B := by
      rw [abs_mul]
      exact (mul_le_mul hσ.le htB (abs_nonneg t) zero_le_one).trans (by linarith)
    calc |y - σ * t| ≤ |y| + |σ * t| := abs_sub _ _
      _ ≤ (1 + y ^ 2) + B := add_le_add h1 h2
      _ ≤ (1 + B) * (1 + y ^ 2) := by nlinarith [sq_nonneg y]
  rw [Real.norm_eq_abs, ouKernelX, abs_mul, abs_mul, abs_div, abs_mul,
    abs_of_pos hv, abs_of_nonneg (ouKernel_nonneg σ t y), abs_of_nonneg (hf01 y).1]
  have hnonneg : 0 ≤ |σ| * |y - σ * t| / (1 - σ ^ 2) * ouKernel σ t y := by
    have := ouKernel_nonneg σ t y; positivity
  calc |σ| * |y - σ * t| / (1 - σ ^ 2) * ouKernel σ t y * f y
      ≤ |σ| * |y - σ * t| / (1 - σ ^ 2) * ouKernel σ t y :=
        mul_le_of_le_one_right hnonneg (hf01 y).2
    _ = (|σ| / (1 - σ ^ 2)) * |y - σ * t| * ouKernel σ t y := by ring
    _ ≤ (|σ| / (1 - σ ^ 2)) * ((1 + B) * (1 + y ^ 2)) *
          ((√(2 * π * (1 - |σ| ^ 2)))⁻¹ * rexp (B ^ 2 / (2 * (1 - |σ| ^ 2))) *
            rexp (-y ^ 2 / 4)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hy (by positivity)) hK
          (ouKernel_nonneg σ t y) (by positivity)
    _ = _ := by ring

private theorem abs_ouKernelXX_mul_le {σ B : ℝ} (hσ : |σ| < 1) (hB : 0 ≤ B)
    {t : ℝ} (htB : |t| ≤ B) {f : ℝ → ℝ} (hf01 : ∀ y, f y ∈ Icc 0 1) (y : ℝ) :
    ‖ouKernelXX σ t y * f y‖ ≤
      ((2 * (1 + B ^ 2) / (1 - σ ^ 2) ^ 2 + 1 / (1 - σ ^ 2)) *
        ((√(2 * π * (1 - |σ| ^ 2)))⁻¹ * rexp (B ^ 2 / (2 * (1 - |σ| ^ 2))))) *
      ((1 + y ^ 2) * rexp (-y ^ 2 / 4)) := by
  have hv : 0 < 1 - σ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)
  have hK := ouKernel_le_exp_quarter (abs_nonneg σ) hσ hB le_rfl htB y
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hy2 : (y - σ * t) ^ 2 ≤ 2 * (1 + B ^ 2) * (1 + y ^ 2) := by
    have h1 : (σ * t) ^ 2 ≤ B ^ 2 := by
      rw [mul_pow, ← sq_abs t]
      have : |t| ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg t]) htB
      nlinarith [sq_nonneg |t|]
    nlinarith [sq_nonneg (y + σ * t), sq_nonneg y, sq_nonneg B]
  have hcoef : |σ ^ 2 * (y - σ * t) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)| ≤
      (2 * (1 + B ^ 2) / (1 - σ ^ 2) ^ 2 + 1 / (1 - σ ^ 2)) * (1 + y ^ 2) := by
    calc |σ ^ 2 * (y - σ * t) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)|
        ≤ |σ ^ 2 * (y - σ * t) ^ 2 / (1 - σ ^ 2) ^ 2| + |σ ^ 2 / (1 - σ ^ 2)| := abs_sub _ _
      _ = σ ^ 2 * (y - σ * t) ^ 2 / (1 - σ ^ 2) ^ 2 + σ ^ 2 / (1 - σ ^ 2) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ 1 * (2 * (1 + B ^ 2) * (1 + y ^ 2)) / (1 - σ ^ 2) ^ 2 +
            1 / (1 - σ ^ 2) * (1 + y ^ 2) := by
          refine add_le_add (div_le_div_of_nonneg_right
            (mul_le_mul hσ2 hy2 (sq_nonneg _) zero_le_one) (sq_nonneg _)) ?_
          have : σ ^ 2 / (1 - σ ^ 2) ≤ 1 / (1 - σ ^ 2) := div_le_div_of_nonneg_right hσ2 hv.le
          exact this.trans (le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg y]))
      _ = _ := by ring
  rw [Real.norm_eq_abs, ouKernelXX, abs_mul, abs_mul,
    abs_of_nonneg (ouKernel_nonneg σ t y), abs_of_nonneg (hf01 y).1]
  have hnonneg : 0 ≤ |σ ^ 2 * (y - σ * t) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)| *
      ouKernel σ t y := mul_nonneg (abs_nonneg _) (ouKernel_nonneg σ t y)
  calc |σ ^ 2 * (y - σ * t) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)| *
          ouKernel σ t y * f y
      ≤ |σ ^ 2 * (y - σ * t) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)| *
          ouKernel σ t y := mul_le_of_le_one_right hnonneg (hf01 y).2
    _ ≤ _ := mul_le_mul hcoef hK (ouKernel_nonneg σ t y) (by positivity)
    _ = _ := by ring

private theorem integrable_ouKernelX_mul {σ : ℝ} (hσ : |σ| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    Integrable (fun y => ouKernelX σ x y * f y) :=
  (integrable_poly_exp_quarter.const_mul _).mono'
    ((continuous_ouKernelX σ x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun y => abs_ouKernelX_mul_le hσ (abs_nonneg x) le_rfl hf01 y)

private theorem integrable_ouKernelXX_mul {σ : ℝ} (hσ : |σ| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    Integrable (fun y => ouKernelXX σ x y * f y) :=
  (integrable_poly_exp_quarter.const_mul _).mono'
    ((continuous_ouKernelXX σ x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun y => abs_ouKernelXX_mul_le hσ (abs_nonneg x) le_rfl hf01 y)

/-- Differentiability of `x ↦ noise1D σ f x` for `|σ| < 1`. -/
theorem hasDerivAt_noise1D_x {σ : ℝ} (hσ : |σ| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (fun t => noise1D σ f t) (noise1DDerivX σ f x) x := by
  set B := |x| + 1 with hB_def
  have hB : 0 ≤ B := by positivity
  have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (x - 1) (x + 1)) (F := fun t y => ouKernel σ t y * f y)
    (F' := fun t y => ouKernelX σ t y * f y)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t =>
      (continuous_ouKernel σ t).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (integrable_ouKernel_mul hσ hf hf01 x)
    ((continuous_ouKernelX σ x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun y t ht => by
      have htB : |t| ≤ B := by
        rw [abs_le, hB_def]; constructor <;> linarith [ht.1, ht.2, le_abs_self x, neg_abs_le x]
      exact abs_ouKernelX_mul_le hσ hB htB hf01 y)
    (integrable_poly_exp_quarter.const_mul _)
    (ae_of_all _ fun y t _ => (hasDerivAt_ouKernel_x hσ t y).mul_const (f y))
  exact hstep.2.congr_of_eventuallyEq
    (Eventually.of_forall fun t => noise1D_eq_integral_ouKernel hσ hf t)

/-- Differentiability of `x ↦ noise1DDerivX σ f x` for `|σ| < 1`. -/
theorem hasDerivAt_noise1DDerivX_x {σ : ℝ} (hσ : |σ| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (fun t => noise1DDerivX σ f t) (noise1DDerivXX σ f x) x := by
  set B := |x| + 1 with hB_def
  have hB : 0 ≤ B := by positivity
  have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (x - 1) (x + 1)) (F := fun t y => ouKernelX σ t y * f y)
    (F' := fun t y => ouKernelXX σ t y * f y)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t =>
      (continuous_ouKernelX σ t).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (integrable_ouKernelX_mul hσ hf hf01 x)
    ((continuous_ouKernelXX σ x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun y t ht => by
      have htB : |t| ≤ B := by
        rw [abs_le, hB_def]; constructor <;> linarith [ht.1, ht.2, le_abs_self x, neg_abs_le x]
      exact abs_ouKernelXX_mul_le hσ hB htB hf01 y)
    (integrable_poly_exp_quarter.const_mul _)
    (ae_of_all _ fun y t _ => (hasDerivAt_ouKernelX_x hσ t y).mul_const (f y))
  exact hstep.2

/-- Differentiability of `s ↦ noise1D s f x` at `|σ| < 1`. -/
theorem hasDerivAt_noise1D_sigma {σ : ℝ} (hσ : |σ| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (fun s => noise1D s f x) (noise1DDerivSigma σ f x) σ := by
  set r := (|σ| + 1) / 2 with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hσ_gt : -r < σ := by rw [hr_def]; linarith [neg_abs_le σ]
  have hσ_lt : σ < r := by rw [hr_def]; linarith [le_abs_self σ]
  have hvr : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
  set B := |x|
  set K₀ := (√(2 * π * (1 - r ^ 2)))⁻¹ * rexp (B ^ 2 / (2 * (1 - r ^ 2)))
  set C := (1 / (1 - r ^ 2) + B * (1 + B) / (1 - r ^ 2) +
    2 * (1 + B ^ 2) / (1 - r ^ 2) ^ 2) * K₀
  have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (-r) r) (F := fun s y => ouKernel s x y * f y)
    (F' := fun s y => ouKernelSigma s x y * f y)
    (bound := fun y => C * ((1 + y ^ 2) * rexp (-y ^ 2 / 4)))
    (Ioo_mem_nhds hσ_gt hσ_lt)
    (Eventually.of_forall fun s =>
      (continuous_ouKernel s x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (integrable_ouKernel_mul hσ hf hf01 x)
    ((continuous_ouKernelSigma σ x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun y s hs => by
      have hs_abs : |s| ≤ r := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
      have hvs : 1 - r ^ 2 ≤ 1 - s ^ 2 := by
        have : s ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs s]; exact sq_le_sq' (by linarith [abs_nonneg s]) hs_abs
        linarith
      have hvs_pos : 0 < 1 - s ^ 2 := hvr.trans_le hvs
      have hs1 : |s| ≤ 1 := hs_abs.trans hr1.le
      have hK := ouKernel_le_exp_quarter hr0 hr1 (abs_nonneg x) hs_abs le_rfl y
      have hy1 : |y - s * x| ≤ (1 + B) * (1 + y ^ 2) := by
        have h1 : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
        have h2 : |s * x| ≤ B := by
          rw [abs_mul]
          exact (mul_le_mul hs1 le_rfl (abs_nonneg x) zero_le_one).trans (by linarith)
        calc |y - s * x| ≤ |y| + |s * x| := abs_sub _ _
          _ ≤ (1 + y ^ 2) + B := add_le_add h1 h2
          _ ≤ (1 + B) * (1 + y ^ 2) := by nlinarith [sq_nonneg y, abs_nonneg x]
      have hy2 : (y - s * x) ^ 2 ≤ 2 * (1 + B ^ 2) * (1 + y ^ 2) := by
        have h1 : (s * x) ^ 2 ≤ B ^ 2 := by
          rw [mul_pow, ← sq_abs s, ← sq_abs x]
          have : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
          nlinarith [sq_nonneg |x|]
        nlinarith [sq_nonneg (y + s * x), sq_nonneg y, sq_nonneg B]
      have hcoef : |s / (1 - s ^ 2) + x * (y - s * x) / (1 - s ^ 2) -
          s * (y - s * x) ^ 2 / (1 - s ^ 2) ^ 2| ≤
          (1 / (1 - r ^ 2) + B * (1 + B) / (1 - r ^ 2) +
            2 * (1 + B ^ 2) / (1 - r ^ 2) ^ 2) * (1 + y ^ 2) := by
        have htri : |s / (1 - s ^ 2) + x * (y - s * x) / (1 - s ^ 2) -
            s * (y - s * x) ^ 2 / (1 - s ^ 2) ^ 2| ≤
            |s / (1 - s ^ 2)| + |x * (y - s * x) / (1 - s ^ 2)| +
            |s * (y - s * x) ^ 2 / (1 - s ^ 2) ^ 2| := by
          linarith [abs_sub (s / (1 - s ^ 2) + x * (y - s * x) / (1 - s ^ 2))
            (s * (y - s * x) ^ 2 / (1 - s ^ 2) ^ 2),
            abs_add_le (s / (1 - s ^ 2)) (x * (y - s * x) / (1 - s ^ 2))]
        have ht1 : |s / (1 - s ^ 2)| ≤ 1 / (1 - r ^ 2) * (1 + y ^ 2) := by
          rw [abs_div, abs_of_pos hvs_pos]
          calc |s| / (1 - s ^ 2) ≤ 1 / (1 - r ^ 2) := div_le_div₀ zero_le_one hs1 hvr hvs
            _ ≤ 1 / (1 - r ^ 2) * (1 + y ^ 2) :=
                le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg y])
        have ht2 : |x * (y - s * x) / (1 - s ^ 2)| ≤
            B * (1 + B) / (1 - r ^ 2) * (1 + y ^ 2) := by
          rw [abs_div, abs_mul, abs_of_pos hvs_pos]
          calc |x| * |y - s * x| / (1 - s ^ 2)
              ≤ B * ((1 + B) * (1 + y ^ 2)) / (1 - r ^ 2) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hy1 (abs_nonneg x)) hvr hvs
            _ = B * (1 + B) / (1 - r ^ 2) * (1 + y ^ 2) := by ring
        have ht3 : |s * (y - s * x) ^ 2 / (1 - s ^ 2) ^ 2| ≤
            2 * (1 + B ^ 2) / (1 - r ^ 2) ^ 2 * (1 + y ^ 2) := by
          rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (y - s * x)),
            abs_of_pos (sq_pos_of_pos hvs_pos)]
          calc |s| * (y - s * x) ^ 2 / (1 - s ^ 2) ^ 2
              ≤ 1 * (2 * (1 + B ^ 2) * (1 + y ^ 2)) / (1 - r ^ 2) ^ 2 :=
                div_le_div₀ (by positivity)
                  (mul_le_mul hs1 hy2 (sq_nonneg _) zero_le_one) (sq_pos_of_pos hvr)
                  (sq_le_sq' (by linarith) hvs)
            _ = 2 * (1 + B ^ 2) / (1 - r ^ 2) ^ 2 * (1 + y ^ 2) := by ring
        linarith
      rw [Real.norm_eq_abs, ouKernelSigma, abs_mul, abs_mul,
        abs_of_nonneg (ouKernel_nonneg s x y), abs_of_nonneg (hf01 y).1]
      have hnonneg : 0 ≤ |s / (1 - s ^ 2) + x * (y - s * x) / (1 - s ^ 2) -
          s * (y - s * x) ^ 2 / (1 - s ^ 2) ^ 2| * ouKernel s x y :=
        mul_nonneg (abs_nonneg _) (ouKernel_nonneg s x y)
      calc |s / (1 - s ^ 2) + x * (y - s * x) / (1 - s ^ 2) -
              s * (y - s * x) ^ 2 / (1 - s ^ 2) ^ 2| * ouKernel s x y * f y
          ≤ |s / (1 - s ^ 2) + x * (y - s * x) / (1 - s ^ 2) -
              s * (y - s * x) ^ 2 / (1 - s ^ 2) ^ 2| * ouKernel s x y :=
            mul_le_of_le_one_right hnonneg (hf01 y).2
        _ ≤ _ := mul_le_mul hcoef hK (ouKernel_nonneg s x y) (by positivity)
        _ = C * ((1 + y ^ 2) * rexp (-y ^ 2 / 4)) := by simp only [C, K₀]; ring)
    (integrable_poly_exp_quarter.const_mul C)
    (ae_of_all _ fun y s hs =>
      (hasDerivAt_ouKernel_sigma (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        x y).mul_const (f y))
  refine hstep.2.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hσ_gt hσ_lt] with s hs
  exact noise1D_eq_integral_ouKernel (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) hf x

/-- The one-dimensional Ornstein–Uhlenbeck heat equation
`σ ∂_σ (U_σ f)(x) = x ∂_x (U_σ f)(x) - ∂_{xx} (U_σ f)(x)`. -/
theorem noise1D_heat_eq {σ : ℝ} (hσ : |σ| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    σ * noise1DDerivSigma σ f x = x * noise1DDerivX σ f x - noise1DDerivXX σ f x := by
  have hintX := integrable_ouKernelX_mul hσ hf hf01 x
  have hintXX := integrable_ouKernelXX_mul hσ hf hf01 x
  simp only [noise1DDerivSigma, noise1DDerivX, noise1DDerivXX]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hintX.const_mul x) hintXX]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hpde := ouKernel_pde hσ x y
  linear_combination f y * hpde

private theorem integral_ouKernel_mul_eq {σ : ℝ} (hσ : |σ| < 1) (x : ℝ)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ y, ouKernel σ x y * h y =
      ∫ g, h (σ * x + √(1 - σ ^ 2) * g) ∂gaussianReal 0 1 :=
  (noise1D_eq_integral_ouKernel hσ hh x).symm

private theorem integral_sq_gaussianReal_std :
    ∫ g : ℝ, g ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hi : Integrable (fun g : ℝ => g) (gaussianReal 0 1) := by
    simpa using integrable_eval_gaussianReal (μ := 0) (v := 1) Polynomial.X
  have hi2 : Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1) :=
    (integrable_eval_gaussianReal (μ := 0) (v := 1) (Polynomial.X ^ 2)).congr
      (ae_of_all _ fun g => by simp)
  have hstein := integral_sub_mul_gaussianReal (μ := 0) (v := 1) (f := fun g : ℝ => g)
    (f' := fun _ : ℝ => (1 : ℝ)) (fun g => hasDerivAt_id' g) hi
    (hi2.congr (ae_of_all _ fun g => by ring)) (integrable_const 1)
  have hrew : (fun g : ℝ => (g - 0) * g) = fun g => g ^ 2 := funext fun g => by ring
  rw [hrew] at hstein
  simpa using hstein

/-- Global uniform bound on `noise1DDerivX` (independent of `x`). -/
theorem abs_noise1DDerivX_le {σ : ℝ} (hσ : |σ| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    |noise1DDerivX σ f x| ≤ 1 / √(1 - σ ^ 2) := by
  have hv : 0 < 1 - σ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)
  have hsq : 0 < √(1 - σ ^ 2) := Real.sqrt_pos.mpr hv
  have hv' : (1 - σ ^ 2).toNNReal ≠ 0 := by
    simpa [sub_pos] using (sq_lt_one_iff_abs_lt_one σ).mpr hσ
  have hint1 : Integrable (fun y => ouKernel σ x y * |y - σ * x|) := by
    have hm : Integrable (fun g : ℝ => |√(1 - σ ^ 2) * g|) (gaussianReal 0 1) := by
      have h1 : Integrable (fun g : ℝ => |g|) (gaussianReal 0 1) := by
        simpa using (integrable_eval_gaussianReal (μ := 0) (v := 1) Polynomial.X).abs
      simpa [abs_mul, abs_of_pos hsq] using h1.const_mul √(1 - σ ^ 2)
    have hint_g : Integrable (fun y => |y - σ * x|)
        (gaussianReal (σ * x) (1 - σ ^ 2).toNNReal) := by
      rw [← gaussianReal_map_affine_noisy hσ x]
      exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
        (hm.congr (ae_of_all _ fun g => by simp))
    rw [integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal hv'] at hint_g
    exact hint_g.congr (ae_of_all _ fun y => by dsimp only; rw [ouKernel_eq_gaussianPDFReal hσ])
  have hpt (y : ℝ) : |ouKernelX σ x y * f y| ≤
      |σ| / (1 - σ ^ 2) * (ouKernel σ x y * |y - σ * x|) := by
    rw [ouKernelX, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hv,
      abs_of_nonneg (ouKernel_nonneg σ x y), abs_of_nonneg (hf01 y).1]
    have hnn : 0 ≤ |σ| * |y - σ * x| / (1 - σ ^ 2) * ouKernel σ x y := by
      have := ouKernel_nonneg σ x y; positivity
    calc |σ| * |y - σ * x| / (1 - σ ^ 2) * ouKernel σ x y * f y
        ≤ |σ| * |y - σ * x| / (1 - σ ^ 2) * ouKernel σ x y :=
          mul_le_of_le_one_right hnn (hf01 y).2
      _ = |σ| / (1 - σ ^ 2) * (ouKernel σ x y * |y - σ * x|) := by ring
  have hbound : ∫ y, |ouKernelX σ x y * f y| ≤
      |σ| / (1 - σ ^ 2) * ∫ y, ouKernel σ x y * |y - σ * x| := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_ouKernelX_mul hσ hf hf01 x).abs (hint1.const_mul _) hpt
  have heval : ∫ y, ouKernel σ x y * |y - σ * x| =
      √(1 - σ ^ 2) * ∫ g : ℝ, |g| ∂gaussianReal 0 1 := by
    rw [integral_ouKernel_mul_eq hσ x (by fun_prop)]
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos hsq, integral_const_mul]
  have hEg : ∫ g : ℝ, |g| ∂gaussianReal 0 1 ≤ 1 := by
    have hvar : ∫ g : ℝ, g ^ 2 ∂gaussianReal 0 1 = 1 := integral_sq_gaussianReal_std
    have h1 : Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1) :=
      (integrable_eval_gaussianReal (μ := 0) (v := 1) (Polynomial.X ^ 2)).congr
        (ae_of_all _ fun g => by simp)
    have h2 : Integrable (fun g : ℝ => |g|) (gaussianReal 0 1) := by
      simpa using (integrable_eval_gaussianReal (μ := 0) (v := 1) Polynomial.X).abs
    have hsub : 0 ≤ ∫ g : ℝ, (|g| - ∫ t : ℝ, |t| ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : ∫ g : ℝ, (|g| - ∫ t : ℝ, |t| ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 =
        (∫ g : ℝ, g ^ 2 ∂gaussianReal 0 1) - (∫ g : ℝ, |g| ∂gaussianReal 0 1) ^ 2 := by
      set μa := ∫ t : ℝ, |t| ∂gaussianReal 0 1
      have hsq' : ∀ g : ℝ, (|g| - μa) ^ 2 = g ^ 2 - (2 * μa) * |g| + μa ^ 2 := fun g => by
        rw [sub_sq, sq_abs]; ring
      have h12 : Integrable (fun g : ℝ => g ^ 2 - (2 * μa) * |g|) (gaussianReal 0 1) :=
        h1.sub (h2.const_mul (2 * μa))
      simp_rw [hsq']
      rw [integral_add h12 (integrable_const (μa ^ 2)), integral_sub h1 (h2.const_mul (2 * μa)),
        integral_const_mul, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul, μa]
      ring
    have hnn : 0 ≤ ∫ g : ℝ, |g| ∂gaussianReal 0 1 := integral_nonneg fun g => abs_nonneg g
    nlinarith
  calc |noise1DDerivX σ f x|
      ≤ ∫ y, |ouKernelX σ x y * f y| := abs_integral_le_integral_abs
    _ ≤ |σ| / (1 - σ ^ 2) * (√(1 - σ ^ 2) * ∫ g : ℝ, |g| ∂gaussianReal 0 1) := by
        rw [← heval]; exact hbound
    _ ≤ 1 / (1 - σ ^ 2) * (√(1 - σ ^ 2) * 1) := by
        gcongr
    _ = 1 / √(1 - σ ^ 2) := by
        rw [mul_one]
        field_simp [hsq.ne']
        exact Real.sq_sqrt hv.le

/-- Global uniform bound on `noise1DDerivXX` (independent of `x`). -/
theorem abs_noise1DDerivXX_le {σ : ℝ} (hσ : |σ| < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    |noise1DDerivXX σ f x| ≤ 2 / (1 - σ ^ 2) := by
  have hv : 0 < 1 - σ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one σ).mpr hσ)
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hvar : ∫ g : ℝ, g ^ 2 ∂gaussianReal 0 1 = 1 := integral_sq_gaussianReal_std
  have hv' : (1 - σ ^ 2).toNNReal ≠ 0 := by
    simpa [sub_pos] using (sq_lt_one_iff_abs_lt_one σ).mpr hσ
  have hint2 : Integrable (fun y => ouKernel σ x y * ((y - σ * x) ^ 2 / (1 - σ ^ 2) + 1)) := by
    have hp : Integrable (fun y => (y - σ * x) ^ 2 / (1 - σ ^ 2) + 1)
        (gaussianReal (σ * x) (1 - σ ^ 2).toNNReal) := by
      have := integrable_eval_gaussianReal
        (Polynomial.C (1 - σ ^ 2)⁻¹ * (Polynomial.X - Polynomial.C (σ * x)) ^ 2 + 1)
        (μ := σ * x) (v := (1 - σ ^ 2).toNNReal)
      refine this.congr (ae_of_all _ fun y => ?_)
      simp [div_eq_inv_mul]
    rw [integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal hv'] at hp
    exact hp.congr (ae_of_all _ fun y => by dsimp only; rw [ouKernel_eq_gaussianPDFReal hσ])
  have heval : ∫ y, ouKernel σ x y * ((y - σ * x) ^ 2 / (1 - σ ^ 2) + 1) = 2 := by
    rw [integral_ouKernel_mul_eq hσ x (by fun_prop)]
    have hsimp : (fun g : ℝ => (σ * x + √(1 - σ ^ 2) * g - σ * x) ^ 2 / (1 - σ ^ 2) + 1) =
        fun g => g ^ 2 + 1 := by
      funext g
      rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hv.le, mul_div_cancel_left₀ _ hv.ne']
    have hi2 : Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1) :=
      (integrable_eval_gaussianReal (μ := 0) (v := 1) (Polynomial.X ^ 2)).congr
        (ae_of_all _ fun g => by simp)
    rw [hsimp, integral_add hi2 (integrable_const 1), hvar, integral_const]
    simp; norm_num
  have hpt (y : ℝ) : |ouKernelXX σ x y * f y| ≤
      (1 / (1 - σ ^ 2)) * (ouKernel σ x y * ((y - σ * x) ^ 2 / (1 - σ ^ 2) + 1)) := by
    rw [ouKernelXX, abs_mul, abs_mul, abs_of_nonneg (ouKernel_nonneg σ x y),
      abs_of_nonneg (hf01 y).1]
    have htri : |σ ^ 2 * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)| ≤
        1 / (1 - σ ^ 2) * ((y - σ * x) ^ 2 / (1 - σ ^ 2) + 1) := by
      calc |σ ^ 2 * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)|
          ≤ |σ ^ 2 * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2| + |σ ^ 2 / (1 - σ ^ 2)| := abs_sub _ _
        _ = σ ^ 2 * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2 + σ ^ 2 / (1 - σ ^ 2) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 1 * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2 + 1 / (1 - σ ^ 2) := by gcongr
        _ = 1 / (1 - σ ^ 2) * ((y - σ * x) ^ 2 / (1 - σ ^ 2) + 1) := by field_simp [hv.ne']
    have hnn : 0 ≤ |σ ^ 2 * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)| *
        ouKernel σ x y := mul_nonneg (abs_nonneg _) (ouKernel_nonneg σ x y)
    calc |σ ^ 2 * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)| *
            ouKernel σ x y * f y
        ≤ |σ ^ 2 * (y - σ * x) ^ 2 / (1 - σ ^ 2) ^ 2 - σ ^ 2 / (1 - σ ^ 2)| *
            ouKernel σ x y := mul_le_of_le_one_right hnn (hf01 y).2
      _ ≤ (1 / (1 - σ ^ 2) * ((y - σ * x) ^ 2 / (1 - σ ^ 2) + 1)) * ouKernel σ x y :=
          mul_le_mul_of_nonneg_right htri (ouKernel_nonneg σ x y)
      _ = 1 / (1 - σ ^ 2) * (ouKernel σ x y * ((y - σ * x) ^ 2 / (1 - σ ^ 2) + 1)) := by ring
  have hle : ∫ y, |ouKernelXX σ x y * f y| ≤
      (1 / (1 - σ ^ 2)) * ∫ y, ouKernel σ x y * ((y - σ * x) ^ 2 / (1 - σ ^ 2) + 1) := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_ouKernelXX_mul hσ hf hf01 x).abs (hint2.const_mul _) hpt
  calc |noise1DDerivXX σ f x|
      ≤ ∫ y, |ouKernelXX σ x y * f y| := abs_integral_le_integral_abs
    _ ≤ 1 / (1 - σ ^ 2) * 2 := by rw [← heval]; exact hle
    _ = 2 / (1 - σ ^ 2) := by ring

/-- Linear-in-`|x|` bound on `noise1DDerivSigma` for `σ ∈ (0, 1)`. -/
theorem abs_noise1DDerivSigma_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : ℝ → ℝ}
    (hf : Measurable f) (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    |noise1DDerivSigma σ f x| ≤ (|x| / √(1 - σ ^ 2) + 2 / (1 - σ ^ 2)) / σ := by
  have hσ : |σ| < 1 := abs_lt.mpr ⟨by linarith, hσ1⟩
  have hpde := noise1D_heat_eq hσ hf hf01 x
  have h1 := abs_noise1DDerivX_le hσ hf hf01 x
  have h2 := abs_noise1DDerivXX_le hσ hf hf01 x
  rw [le_div_iff₀ hσ0, mul_comm]
  have hmul : σ * |noise1DDerivSigma σ f x| = |σ * noise1DDerivSigma σ f x| := by
    rw [abs_mul, abs_of_pos hσ0]
  rw [hmul, hpde]
  calc |x * noise1DDerivX σ f x - noise1DDerivXX σ f x|
      ≤ |x * noise1DDerivX σ f x| + |noise1DDerivXX σ f x| := abs_sub _ _
    _ = |x| * |noise1DDerivX σ f x| + |noise1DDerivXX σ f x| := by rw [abs_mul]
    _ ≤ |x| * (1 / √(1 - σ ^ 2)) + 2 / (1 - σ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg x)) h2
    _ = |x| / √(1 - σ ^ 2) + 2 / (1 - σ ^ 2) := by ring

/-- Pointwise limit as `σ → 0⁺`: `noise1D σ f x → E[f]`. -/
theorem tendsto_noise1D_zero {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) (x : ℝ) :
    Tendsto (fun σ => noise1D σ f x) (𝓝[>] 0) (𝓝 (∫ y, f y ∂gaussianReal 0 1)) := by
  have heq : ∀ᶠ σ in 𝓝[>] (0 : ℝ), noise1D σ f x = ∫ y, ouKernel σ x y * f y := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ hσ
    exact noise1D_eq_integral_ouKernel (abs_lt.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩) hf x
  have htarget : ∫ y, f y ∂gaussianReal 0 1 = ∫ y, ouKernel 0 x y * f y := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [smul_eq_mul, ouKernel_eq_gaussianPDFReal (by norm_num : |(0 : ℝ)| < 1)]
    simp
  rw [htarget]
  refine (tendsto_integral_filter_of_dominated_convergence
    (bound := fun y => ((√(2 * π * (1 - (1 / 2 : ℝ) ^ 2)))⁻¹ *
      rexp (|x| ^ 2 / (2 * (1 - (1 / 2 : ℝ) ^ 2)))) * ((1 + y ^ 2) * rexp (-y ^ 2 / 4)))
    ?_ ?_ (integrable_poly_exp_quarter.const_mul _) ?_).congr' (heq.mono fun _ h => h.symm)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ _
    exact (continuous_ouKernel σ x).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ hσ
    refine ae_of_all _ fun y => ?_
    have hK := ouKernel_le_exp_quarter (r := 1 / 2) (by norm_num) (by norm_num) (abs_nonneg x)
      (abs_le.mpr ⟨by linarith [hσ.1], hσ.2.le⟩) le_rfl y
    have h1y : rexp (-y ^ 2 / 4) ≤ (1 + y ^ 2) * rexp (-y ^ 2 / 4) :=
      le_mul_of_one_le_left (exp_nonneg _) (by nlinarith [sq_nonneg y])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouKernel_nonneg σ x y),
      abs_of_nonneg (hf01 y).1]
    calc ouKernel σ x y * f y ≤ ouKernel σ x y :=
          mul_le_of_le_one_right (ouKernel_nonneg σ x y) (hf01 y).2
      _ ≤ _ := hK.trans (mul_le_mul_of_nonneg_left h1y (by positivity))
  · refine ae_of_all _ fun y => ?_
    have hcont : ContinuousAt (fun σ => ouKernel σ x y * f y) 0 := by
      unfold ouKernel
      refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) continuousAt_const
      · refine ContinuousAt.inv₀ (ContinuousAt.sqrt ?_) (by positivity)
        fun_prop
      · refine Real.continuous_exp.continuousAt.comp (ContinuousAt.div ?_ ?_ (by norm_num)) <;>
          fun_prop
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- `L¹` continuity as `σ → 1⁻`: `E[|noise1D σ f(X) - f(X)|] → 0`. -/
theorem tendsto_integral_abs_noise1D_sub {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ y, f y ∈ Icc 0 1) :
    Tendsto (fun σ => ∫ x, |noise1D σ f x - f x| ∂gaussianReal 0 1) (𝓝[<] 1) (𝓝 0) := by
  let F : (Fin 1 → ℝ) → ℝ := fun z => f (z 0)
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)
      (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  have hFi : Integrable F (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    hmp.integrable_comp_of_integrable (Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hf01 y).1]; exact (hf01 y).2))
  have ht := tendsto_eLpNorm_gaussianNoiseOp_sub hFi
  have htoReal : Tendsto (fun σ => (eLpNorm (gaussianNoiseOp σ F - F) 1
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)).toReal) (𝓝[<] 1) (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  refine htoReal.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with σ hσ
  have hσle : |σ| ≤ 1 := abs_le.mpr ⟨hσ.1.le, hσ.2.le⟩
  have hnoise_eq (z : Fin 1 → ℝ) : gaussianNoiseOp σ F z = noise1D σ f (z 0) := by
    unfold gaussianNoiseOp noise1D F
    simpa [e] using hmp.integral_comp' (g := fun g : ℝ => f (σ * z 0 + √(1 - σ ^ 2) * g))
  have hsub_int : Integrable (gaussianNoiseOp σ F - F)
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) := by
    have h1 := (memLp_one_iff_integrable.mpr hFi).gaussianNoiseOp hσle le_rfl
    exact (memLp_one_iff_integrable.mp h1).sub hFi
  have hnorm_eq := ofReal_integral_norm_eq_lintegral_eNorm hsub_int
  have he1 : eLpNorm (gaussianNoiseOp σ F - F) 1 (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) =
      ∫⁻ z, ‖(gaussianNoiseOp σ F - F) z‖ₑ ∂Measure.pi fun _ : Fin 1 => gaussianReal 0 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm]
    exact hsub_int.1
  rw [he1, ← hnorm_eq,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  have hcomp : ∫ z, ‖(gaussianNoiseOp σ F - F) z‖ ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ z, |noise1D σ f (z 0) - f (z 0)| ∂Measure.pi (fun _ : Fin 1 => gaussianReal 0 1) :=
    integral_congr_ae (ae_of_all _ fun z => by
      simp [hnoise_eq z, Real.norm_eq_abs, F])
  rw [hcomp]
  exact hmp.integral_comp' (g := fun x => |noise1D σ f x - f x|)

end Papers.lipics_icalp_2020_62
