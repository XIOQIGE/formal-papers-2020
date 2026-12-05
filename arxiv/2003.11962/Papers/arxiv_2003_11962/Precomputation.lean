module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovannni Samaey, 'A
   micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals II: indirect reconstruction', arXiv:2003.11962 (v1),
   https://arxiv.org/abs/2003.11962v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Papers.arxiv_2003_11962.BiasedSimulation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Numerical Pre-Computations Using Indirect Reconstruction

This module formalizes the numerical pre-computation schemes for the effective Langevin drift and
diffusion coefficients, self-normalized importance-weighted Helmholtz free energy estimators,
linear grid interpolation, Euler–Maruyama macroscopic reaction-coordinate proposals, and Gaussian
Monte Carlo estimation of the indirect-reconstruction normalization constant $N_\lambda(z)$ from
`arXiv:2003.11962v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_11962.tendsto_integral_gaussianReactionKernelPDF_atTop`,
  `Papers.arxiv_2003_11962.tendsto_indirectNormConst_atTop`,
  `Papers.arxiv_2003_11962.tendsto_indirectNormConst_atTop_mul_marginalReactionPDF`,
  `Papers.arxiv_2003_11962.tendsto_integral_indirectReconstructMeasure_atTop`.
* `Papers.arxiv_2003_11962.approxEffectiveDrift`,
  `Papers.arxiv_2003_11962.approxEffectiveDiffusionSq`,
  `Papers.arxiv_2003_11962.tendsto_approxEffectiveDrift_atTop`,
  `Papers.arxiv_2003_11962.tendsto_approxEffectiveDiffusionSq_atTop`.
* `Papers.arxiv_2003_11962.empiricalEffectiveDrift`,
  `Papers.arxiv_2003_11962.empiricalEffectiveDiffusionSq`,
  `Papers.arxiv_2003_11962.isHarrisRecurrent_biasedMALAKernel`,
  `Papers.arxiv_2003_11962.ae_tendsto_empiricalEffectiveDrift_biasedMALA`,
  `Papers.arxiv_2003_11962.ae_tendsto_empiricalEffectiveDiffusionSq_biasedMALA`.
* `Papers.arxiv_2003_11962.linearGridInterp`,
  `Papers.arxiv_2003_11962.effectiveEMProposalPDF`,
  `Papers.arxiv_2003_11962.effectiveEMProposalPDF_eq_multivariateGaussianPDFReal`,
  `Papers.arxiv_2003_11962.lintegral_effectiveEMProposalPDF_eq_one`,
  `Papers.arxiv_2003_11962.freeEnergyUnnormWeight`,
  `Papers.arxiv_2003_11962.freeEnergyNormWeight`,
  `Papers.arxiv_2003_11962.empiricalFreeEnergy`,
  `Papers.arxiv_2003_11962.sum_freeEnergyNormWeight_eq_one`,
  `Papers.arxiv_2003_11962.empiricalFreeEnergy_eq_harmonicMean`.
* `Papers.arxiv_2003_11962.gaussianReactionMeasure`,
  `Papers.arxiv_2003_11962.indirectNormConst_eq_mul_integral_gaussianReactionMeasure`,
  `Papers.arxiv_2003_11962.indirectNormConst_eq_mul_integral_freeEnergy_gaussian`,
  `Papers.arxiv_2003_11962.paperGaussianNormFormula`,
  `Papers.arxiv_2003_11962.paperGaussianNormFormula_eq_mul_indirectNormConst`,
  `Papers.arxiv_2003_11962.paperGaussianNormFormula_div_eq_indirectNormConst_div`,
  `Papers.arxiv_2003_11962.paperGaussianNormFormula_ne_indirectNormConst_harmonic`,
  `Papers.arxiv_2003_11962.empiricalGaussianNormSampleMean`,
  `Papers.arxiv_2003_11962.integral_empiricalGaussianNormSampleMean`,
  `Papers.arxiv_2003_11962.harmonicGaussian_precomputation_benchmark`.

## Source correspondence

* `main2.tex`:
  *  (Remark 1, lines 336–348):
    `tendsto_indirectNormConst_atTop`, `tendsto_indirectNormConst_atTop_mul_marginalReactionPDF`,
    `tendsto_min_one_marginalReactionPDF_mul_indirectNormConst_div_atTop`.
  * , , `\eqref{eq:eff_coeff}`,
    `\eqref{eq:approx_eff_coeff}`, `\eqref{eq:freeenergyexp}` (lines 492–548):
    `tendsto_integral_gaussianReactionKernelPDF_atTop`,
    `tendsto_integral_indirectReconstructMeasure_atTop`, `approxEffectiveDrift`,
    `approxEffectiveDiffusionSq`, `tendsto_approxEffectiveDrift_atTop`,
    `tendsto_approxEffectiveDiffusionSq_atTop`, `empiricalEffectiveDrift`,
    `empiricalEffectiveDiffusionSq`, `isHarrisRecurrent_biasedMALAKernel`,
    `ae_tendsto_empiricalEffectiveDrift_biasedMALA`,
    `ae_tendsto_empiricalEffectiveDiffusionSq_biasedMALA`, `linearGridInterp`,
    `effectiveEMProposalPDF`, `freeEnergyUnnormWeight`, `freeEnergyNormWeight`,
    `empiricalFreeEnergy`, `sum_freeEnergyNormWeight_eq_one`,
    `empiricalFreeEnergy_eq_harmonicMean`.
  * , `\eqref{eq:normalizationexp}` (lines 550–563):
    `gaussianReactionMeasure`, `indirectNormConst_eq_mul_integral_gaussianReactionMeasure`,
    `indirectNormConst_eq_mul_integral_freeEnergy_gaussian`,
    `paperGaussianNormFormula`, `paperGaussianNormFormula_eq_mul_indirectNormConst`,
    `paperGaussianNormFormula_div_eq_indirectNormConst_div`,
    `paperGaussianNormFormula_ne_indirectNormConst_harmonic`,
    `empiricalGaussianNormSampleMean`, `integral_empiricalGaussianNormSampleMean`.

## Formalization Notes

* In `\eqref{eq:normalizationexp}` (`main2.tex`, lines 552–560,
  `arXiv:2003.11962v1`), the normalization constant $N_\lambda(z)$ is written as
  $\frac{Z_V}{Z_A} (\frac{\lambda \beta}{2\pi})^{n/2}
  \mathbb{E}_{\mathcal{N}(z, (\lambda \beta)^{-1})}[\exp(-\beta A(\cdot))]$. Because the isotropic
  Gaussian law $\mathcal{N}(z, (\lambda \beta)^{-1} I_n)$ already incorporates the Lebesgue
  normalization factor $(\frac{\lambda \beta}{2\pi})^{n/2}$ of `\eqref{eq:normalizationconstant}`,
  the exact Gaussian expectation identity has no additional $(\frac{\lambda \beta}{2\pi})^{n/2}$
  prefactor outside the expectation (`indirectNormConst_eq_mul_integral_gaussianReactionMeasure`
  and `indirectNormConst_eq_mul_integral_freeEnergy_gaussian`, where $Z_A = 1$
  under $A(z) = -\beta^{-1} \ln \mu_0(z)$). Retaining that extra prefactor multiplies $N_\lambda(z)$
  by $(\frac{\lambda \beta}{2\pi})^{n/2} \ne 1$ in general, as verified on the one-dimensional
  harmonic potential $V(x) = \frac{1}{2}\lVert x\rVert^2$ with $\xi = \mathrm{id}$ and
  $\beta = \lambda = 1$ in `paperGaussianNormFormula_ne_indirectNormConst_harmonic`. Since the
  extra prefactor does not depend on $z$, it cancels identically in the ratio
  $N_\lambda(z') / N_\lambda(z)$ entering `\eqref{eq:matchingacceptance}`
  (`paperGaussianNormFormula_div_eq_indirectNormConst_div`), leaving the algorithm unaffected.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace

namespace Papers.arxiv_2003_11962

/-! ### Part 1: Multivariate Gaussian Approximate Identity and $\lambda \to \infty$ Consistency -/

section GaussianApproximateIdentity

variable {d n : ℕ}

/-- Lebesgue integrability of `gaussianReactionKernelPDF` in its first argument when $\beta > 0$
and $\lambda > 0$. -/
theorem integrable_gaussianReactionKernelPDF_left {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun u ↦ gaussianReactionKernelPDF n β lam u z) volume := by
  let S : Matrix (Fin n) (Fin n) ℝ := (lam * β)⁻¹ • 1
  have hS : S.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (mul_pos hlam hβ))
  have hprob : ∫⁻ u, TauCeti.Probability.multivariateGaussianPDF z S u = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      (congrArg (fun M : Measure (EuclideanSpace ℝ (Fin n)) ↦ M univ)
        (TauCeti.Probability.multivariateGaussian_eq_withDensity hS z)).symm
  have hl : ∫⁻ u, ENNReal.ofReal (gaussianReactionKernelPDF n β lam u z) = 1 :=
    (lintegral_congr fun u ↦ by
      rw [gaussianReactionKernelPDF_eq_multivariateGaussianPDFReal hβ hlam u z,
        TauCeti.Probability.multivariateGaussianPDF_def]).trans hprob
  exact ⟨(measurable_uncurry_gaussianReactionKernelPDF n β lam).of_uncurry_right
    |>.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun u ↦ (gaussianReactionKernelPDF_pos hβ hlam u z).le)).mpr
      (hl ▸ ENNReal.one_lt_top)⟩

private lemma gaussianReactionKernelPDF_le_peak {β lam : ℝ} (hβlam : 0 ≤ lam * β)
    (u z : EuclideanSpace ℝ (Fin n)) :
    gaussianReactionKernelPDF n β lam u z ≤ (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) := by
  rw [gaussianReactionKernelPDF_apply]
  have hexp : Real.exp (-(lam * β / 2) * ‖u - z‖ ^ 2) ≤ 1 := by
    have hnn : 0 ≤ (lam * β / 2) * ‖u - z‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  simpa using mul_le_mul_of_nonneg_left hexp
    (Real.rpow_nonneg (div_nonneg hβlam (by positivity)) _)

/-- Lebesgue integrability of `u ↦ gaussianReactionKernelPDF n β lam u z * f u` whenever
$\lambda \beta \ge 0$ and $f \in L^1(\mathbb{R}^n)$. -/
theorem integrable_gaussianReactionKernelPDF_mul {β lam : ℝ} (hβlam : 0 ≤ lam * β)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f volume)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun u ↦ gaussianReactionKernelPDF n β lam u z * f u) volume := by
  let c : ℝ := (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2)
  refine (hf.norm.const_mul c).mono'
    (((measurable_uncurry_gaussianReactionKernelPDF n β lam).of_uncurry_right
      |>.aestronglyMeasurable).mul hf.aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (gaussianReactionKernelPDF _ _ _ _ _),
    abs_of_nonneg (gaussianReactionKernelPDF_nonneg hβlam u z)]
  exact mul_le_mul_of_nonneg_right (gaussianReactionKernelPDF_le_peak hβlam u z) (norm_nonneg _)

private lemma gaussianReactionKernelPDF_le_half_precision {β lam δ : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hδ : 0 ≤ δ) {u z : EuclideanSpace ℝ (Fin n)}
    (hu : δ ≤ ‖u - z‖) :
    gaussianReactionKernelPDF n β lam u z ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(lam * β * δ ^ 2) / 4) *
        gaussianReactionKernelPDF n β (lam / 2) u z := by
  have hsq : δ ^ 2 ≤ ‖u - z‖ ^ 2 := pow_le_pow_left₀ hδ hu 2
  have hpref : (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * ((lam / 2) * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring
  have hexp_le : Real.exp (-(lam * β / 2) * ‖u - z‖ ^ 2) ≤
      Real.exp (-(lam * β * δ ^ 2) / 4) *
        Real.exp (-((lam / 2) * β / 2) * ‖u - z‖ ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hlb : 0 < lam * β := mul_pos hlam hβ
    nlinarith
  rw [gaussianReactionKernelPDF_apply, gaussianReactionKernelPDF_apply, hpref]
  calc (2 : ℝ) ^ ((n : ℝ) / 2) * ((lam / 2) * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) *
          Real.exp (-(lam * β / 2) * ‖u - z‖ ^ 2)
      ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * ((lam / 2) * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) *
          (Real.exp (-(lam * β * δ ^ 2) / 4) *
            Real.exp (-((lam / 2) * β / 2) * ‖u - z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = _ := by ring

/-- Multivariate Gaussian approximate-identity theorem on $\mathbb{R}^n$: for $\beta > 0$, any
Lebesgue-integrable $f : \mathbb{R}^n \to \mathbb{R}$, and any point $z \in \mathbb{R}^n$ at which
$f$ is continuous, the Gaussian convolution against `gaussianReactionKernelPDF n β lam · z`
converges to $f(z)$ as $\lambda \to \infty$. -/
theorem tendsto_integral_gaussianReactionKernelPDF_atTop {β : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hf : Integrable f volume) (hcont : ContinuousAt f z) :
    Tendsto (fun lam : ℝ ↦ ∫ u, gaussianReactionKernelPDF n β lam u z * f u) atTop (𝓝 (f z)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 3) (by positivity)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball z δ
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let a₁ : ℝ → ℝ := fun lam ↦ (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) *
    Real.exp (-(lam * β * δ ^ 2) / 2) * ∫ u, |f u|
  let a₂ : ℝ → ℝ := fun lam ↦
    (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(lam * β * δ ^ 2) / 4) * |f z|
  have ha₁_lim : Tendsto a₁ atTop (𝓝 0) := by
    let c₀ : ℝ := (β / (2 * Real.pi)) ^ ((n : ℝ) / 2) * ∫ u, |f u|
    have hpow := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / 2)
      (β * δ ^ 2 / 2) (by positivity)).const_mul c₀
    rw [mul_zero] at hpow; refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    dsimp only [a₁, c₀]
    rw [show lam * β / (2 * Real.pi) = lam * (β / (2 * Real.pi)) by ring,
      Real.mul_rpow hlam (by positivity),
      show -(lam * β * δ ^ 2) / 2 = -(β * δ ^ 2 / 2) * lam by ring]; ring
  have ha₂_lim : Tendsto a₂ atTop (𝓝 0) := by
    have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-(lam * β * δ ^ 2) / 4)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hlin : Tendsto (fun lam : ℝ ↦ lam * (β * δ ^ 2 / 4)) atTop atTop :=
        Filter.Tendsto.atTop_mul_const (by positivity) tendsto_id
      exact (tendsto_neg_atTop_atBot.comp hlin).congr fun lam ↦ by
        dsimp only [Function.comp_apply]; ring
    simpa [a₂] using (hexp.const_mul ((2 : ℝ) ^ ((n : ℝ) / 2))).mul_const |f z|
  have htail_lim : Tendsto (fun lam ↦ a₁ lam + a₂ lam) atTop (𝓝 0) := by
    simpa using ha₁_lim.add ha₂_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_order.mp htail_lim).2 (2 * ε / 3) (by positivity)] with lam hlam htail_lt
  have hG_int : Integrable (fun u ↦ gaussianReactionKernelPDF n β lam u z) volume :=
    integrable_gaussianReactionKernelPDF_left hβ hlam z
  have hGf_int : Integrable (fun u ↦ gaussianReactionKernelPDF n β lam u z * f u) volume :=
    integrable_gaussianReactionKernelPDF_mul (mul_pos hlam hβ).le hf z
  have hGfz_int : Integrable (fun u ↦ gaussianReactionKernelPDF n β lam u z * f z) volume :=
    hG_int.mul_const (f z)
  have hdiff_eq : (∫ u, gaussianReactionKernelPDF n β lam u z * f u) - f z =
      ∫ u, gaussianReactionKernelPDF n β lam u z * (f u - f z) := by
    have h1 : f z = ∫ u, gaussianReactionKernelPDF n β lam u z * f z := by
      rw [integral_mul_const, integral_gaussianReactionKernelPDF_left hβ hlam z, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub hGf_int hGfz_int]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  have hGabs_int :
      Integrable (fun u ↦ gaussianReactionKernelPDF n β lam u z * |f u - f z|) volume := by
    have hrew : (fun u ↦ gaussianReactionKernelPDF n β lam u z * |f u - f z|) =
        fun u ↦ |gaussianReactionKernelPDF n β lam u z * (f u - f z)| := by
      ext u; rw [abs_mul, abs_of_pos (gaussianReactionKernelPDF_pos hβ hlam u z)]
    rw [hrew]
    exact ((hGf_int.sub hGfz_int).congr (ae_of_all _ fun u ↦ by
      dsimp only [Pi.sub_apply]; ring)).abs
  have hball_le : ∫ u in B, gaussianReactionKernelPDF n β lam u z * |f u - f z| ≤ ε / 3 := by
    have hpt : ∀ u ∈ B, gaussianReactionKernelPDF n β lam u z * |f u - f z| ≤
        gaussianReactionKernelPDF n β lam u z * (ε / 3) := fun u hu ↦
      mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using (hδ_ball (Metric.mem_ball.mp hu)).le)
        (gaussianReactionKernelPDF_pos hβ hlam u z).le
    calc ∫ u in B, gaussianReactionKernelPDF n β lam u z * |f u - f z|
        ≤ ∫ u in B, gaussianReactionKernelPDF n β lam u z * (ε / 3) :=
          setIntegral_mono_on hGabs_int.integrableOn (hG_int.mul_const _).integrableOn hB_meas hpt
      _ ≤ ∫ u, gaussianReactionKernelPDF n β lam u z * (ε / 3) :=
          setIntegral_le_integral (hG_int.mul_const _) (ae_of_all _ fun u ↦
            mul_nonneg (gaussianReactionKernelPDF_pos hβ hlam u z).le (by positivity))
      _ = ε / 3 := by
          rw [integral_mul_const, integral_gaussianReactionKernelPDF_left hβ hlam z, one_mul]
  have hcompl_le :
      ∫ u in Bᶜ, gaussianReactionKernelPDF n β lam u z * |f u - f z| ≤ a₁ lam + a₂ lam := by
    let p₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
      (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) * Real.exp (-(lam * β * δ ^ 2) / 2) * |f u|
    let p₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
      ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(lam * β * δ ^ 2) / 4) * |f z|) *
        gaussianReactionKernelPDF n β (lam / 2) u z
    have hp₁_int : Integrable p₁ volume := hf.abs.const_mul _
    have hp₂_int : Integrable p₂ volume :=
      (integrable_gaussianReactionKernelPDF_left hβ (half_pos hlam) z).const_mul _
    have hpt : ∀ u ∈ Bᶜ,
        gaussianReactionKernelPDF n β lam u z * |f u - f z| ≤ p₁ u + p₂ u := fun u hu ↦ by
      have hnorm : δ ≤ ‖u - z‖ := by
        simpa [dist_eq_norm] using not_lt.mp (fun h ↦ hu (Metric.mem_ball.mpr h))
      have hsq : δ ^ 2 ≤ ‖u - z‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hnorm 2
      have htri : |f u - f z| ≤ |f u| + |f z| := by
        simpa [sub_eq_add_neg] using abs_add_le (f u) (-f z)
      have h1 : gaussianReactionKernelPDF n β lam u z * |f u| ≤ p₁ u := by
        dsimp only [p₁]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [gaussianReactionKernelPDF_apply]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hlb : 0 < lam * β := mul_pos hlam hβ
        nlinarith
      have h2 : gaussianReactionKernelPDF n β lam u z * |f z| ≤ p₂ u := by
        dsimp only [p₂]
        exact (mul_le_mul_of_nonneg_right
          (gaussianReactionKernelPDF_le_half_precision hβ hlam hδ_pos.le hnorm)
          (abs_nonneg _)).trans_eq (by ring)
      calc gaussianReactionKernelPDF n β lam u z * |f u - f z|
          ≤ gaussianReactionKernelPDF n β lam u z * (|f u| + |f z|) :=
            mul_le_mul_of_nonneg_left htri (gaussianReactionKernelPDF_pos hβ hlam u z).le
        _ = gaussianReactionKernelPDF n β lam u z * |f u| +
              gaussianReactionKernelPDF n β lam u z * |f z| := mul_add _ _ _
        _ ≤ p₁ u + p₂ u := add_le_add h1 h2
    calc ∫ u in Bᶜ, gaussianReactionKernelPDF n β lam u z * |f u - f z|
        ≤ ∫ u in Bᶜ, (p₁ u + p₂ u) :=
          setIntegral_mono_on hGabs_int.integrableOn (hp₁_int.add hp₂_int).integrableOn
            hB_meas.compl hpt
      _ ≤ ∫ u, (p₁ u + p₂ u) :=
          setIntegral_le_integral (hp₁_int.add hp₂_int) (ae_of_all _ fun u ↦
            add_nonneg (by dsimp [p₁]; positivity)
              (mul_nonneg (by positivity)
                (gaussianReactionKernelPDF_pos hβ (half_pos hlam) u z).le))
      _ = a₁ lam + a₂ lam := by
          rw [integral_add hp₁_int hp₂_int]; dsimp only [p₁, p₂, a₁, a₂]
          rw [integral_const_mul, integral_const_mul,
            integral_gaussianReactionKernelPDF_left hβ (half_pos hlam) z, mul_one]
  rw [Real.dist_eq, hdiff_eq]
  have habs_le : |∫ u, gaussianReactionKernelPDF n β lam u z * (f u - f z)| ≤
      ∫ u, gaussianReactionKernelPDF n β lam u z * |f u - f z| :=
    abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [abs_mul, abs_of_pos (gaussianReactionKernelPDF_pos hβ hlam u z)]))
  rw [← integral_add_compl hB_meas hGabs_int] at habs_le
  linarith

/-- Pointwise convergence of the indirect-reconstruction normalization constant $N_\lambda(z)$ to
`fiberBoltzmannIntegral β V ξ z` as $\lambda \to \infty$ at any continuity point $z$ of the fiber
Boltzmann integral. -/
theorem tendsto_indirectNormConst_atTop {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hβ : 0 < β) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hcont : ContinuousAt (fiberBoltzmannIntegral β V ξ) z) :
    Tendsto (fun lam : ℝ ↦ indirectNormConst β V ξ lam z) atTop
      (𝓝 (fiberBoltzmannIntegral β V ξ z)) := by
  have hfib_int : Integrable (fiberBoltzmannIntegral β V ξ) volume :=
    integrable_setIntegral_reactionLevelSet hnd hξ hJ hInt
  refine (tendsto_integral_gaussianReactionKernelPDF_atTop hβ hfib_int hcont).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (indirectNormConst_eq_integral_fiberBoltzmannIntegral hβ hlam hnd hξ hJ hInt z).symm

/-- Pointwise convergence $\lim_{\lambda \to \infty} N_\lambda(z) = Z_V \mu_0(z)$ in terms of the
partition function and marginal reaction-coordinate probability density. -/
theorem tendsto_indirectNormConst_atTop_mul_marginalReactionPDF {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hβ : 0 < β) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hcont : ContinuousAt (fiberBoltzmannIntegral β V ξ) z) :
    Tendsto (fun lam : ℝ ↦ indirectNormConst β V ξ lam z) atTop
      (𝓝 (partitionFunction β V * marginalReactionPDF β V ξ z)) := by
  have hZ : (partitionFunction β V) ≠ 0 := (partitionFunction_pos hInt).ne'
  have heq : partitionFunction β V * marginalReactionPDF β V ξ z =
      fiberBoltzmannIntegral β V ξ z := by
    rw [marginalReactionPDF_apply, ← mul_assoc, mul_inv_cancel₀ hZ, one_mul]
  rw [heq]
  exact tendsto_indirectNormConst_atTop hβ hnd hξ hJ hInt hcont

/-- Pointwise convergence of the modified microscopic acceptance probability to $1$ as
$\lambda \to \infty$ when the macroscopic target equals the exact marginal density $\mu_0$. -/
theorem tendsto_min_one_marginalReactionPDF_mul_indirectNormConst_div_atTop {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z z' : EuclideanSpace ℝ (Fin n)} (hβ : 0 < β) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hcont : ContinuousAt (fiberBoltzmannIntegral β V ξ) z)
    (hcont' : ContinuousAt (fiberBoltzmannIntegral β V ξ) z')
    (hμz : 0 < marginalReactionPDF β V ξ z) (hμz' : 0 < marginalReactionPDF β V ξ z') :
    Tendsto (fun lam : ℝ ↦ min (1 : ℝ) ((marginalReactionPDF β V ξ z /
      marginalReactionPDF β V ξ z') *
      (indirectNormConst β V ξ lam z' / indirectNormConst β V ξ lam z))) atTop (𝓝 1) := by
  have hZ_pos : 0 < partitionFunction β V := partitionFunction_pos hInt
  have hlim_z := tendsto_indirectNormConst_atTop_mul_marginalReactionPDF hβ hnd hξ hJ hInt hcont
  have hlim_z' := tendsto_indirectNormConst_atTop_mul_marginalReactionPDF hβ hnd hξ hJ hInt hcont'
  have hdiv := hlim_z'.div hlim_z (mul_pos hZ_pos hμz).ne'
  have hprod := hdiv.const_mul (marginalReactionPDF β V ξ z / marginalReactionPDF β V ξ z')
  have hcancel : (marginalReactionPDF β V ξ z / marginalReactionPDF β V ξ z') *
      ((partitionFunction β V * marginalReactionPDF β V ξ z') /
        (partitionFunction β V * marginalReactionPDF β V ξ z)) = 1 := by
    field_simp [hZ_pos.ne', hμz.ne', hμz'.ne']
  rw [hcancel] at hprod
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hprod

/-- Weak-type convergence of expectations under `indirectReconstructMeasure β V ξ lam z` to
expectations under `directReconstructMeasure β V ξ z` as $\lambda \to \infty$. -/
theorem tendsto_integral_indirectReconstructMeasure_atTop {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x) (hV : Measurable V)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hcontFib : ContinuousAt (fiberBoltzmannIntegral β V ξ) z)
    (hpos : 0 < fiberBoltzmannIntegral β V ξ z)
    (hg : Integrable (fun x ↦ g x * boltzmannWeight β V x) volume)
    (hcontG : ContinuousAt (fun u ↦ ∫ x in reactionLevelSet ξ u,
      (coareaJacobian ξ x)⁻¹ * (g x * boltzmannWeight β V x) ∂μHE[d - n]) z) :
    Tendsto (fun lam : ℝ ↦ ∫ x, g x ∂(indirectReconstructMeasure β V ξ lam z)) atTop
      (𝓝 (∫ x, g x ∂(directReconstructMeasure β V ξ z))) := by
  let Fg : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ ∫ x in reactionLevelSet ξ u,
    (coareaJacobian ξ x)⁻¹ * (g x * boltzmannWeight β V x) ∂μHE[d - n]
  have hFg_int : Integrable Fg volume := integrable_setIntegral_reactionLevelSet hnd hξ hJ hg
  have hnum_lim := tendsto_integral_gaussianReactionKernelPDF_atTop hβ hFg_int hcontG
  have hden_lim := (tendsto_indirectNormConst_atTop hβ hnd hξ hJ hInt hcontFib).inv₀ hpos.ne'
  have hInt_fib_z : IntegrableOn (fun x ↦ (coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x)
      (reactionLevelSet ξ z) μHE[d - n] := by
    by_contra hnotInt
    exact hpos.ne' ((fiberBoltzmannIntegral_apply β V ξ z).trans (integral_undef hnotInt))
  have htarget : (fiberBoltzmannIntegral β V ξ z)⁻¹ * Fg z =
      ∫ x, g x ∂(directReconstructMeasure β V ξ z) := by
    rw [integral_directReconstructMeasure hV hInt_fib_z g]; congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  rw [← htarget]
  refine (hden_lim.mul hnum_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [integral_indirectReconstructMeasure hβ hlam hV hξ.continuous.measurable hInt z g]
  have hrew : (fun x ↦ g x * indirectReconstructPDF β V ξ lam z x) =
      fun x ↦ (indirectNormConst β V ξ lam z)⁻¹ *
        (gaussianReactionKernelPDF n β lam (ξ x) z * (g x * boltzmannWeight β V x)) := by
    ext x; rw [indirectReconstructPDF_apply]; ring
  rw [hrew, integral_const_mul]; congr 1
  have hG_int_x : Integrable (fun x ↦
      gaussianReactionKernelPDF n β lam (ξ x) z * (g x * boltzmannWeight β V x)) volume := by
    let c : ℝ := (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2)
    refine (hg.norm.const_mul c).mono'
      ((((measurable_uncurry_gaussianReactionKernelPDF n β lam).of_uncurry_right.comp
        hξ.continuous.measurable).aestronglyMeasurable).mul hg.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (gaussianReactionKernelPDF _ _ _ _ _),
      abs_of_pos (gaussianReactionKernelPDF_pos hβ hlam (ξ x) z)]
    exact mul_le_mul_of_nonneg_right
      (gaussianReactionKernelPDF_le_peak (mul_pos hlam hβ).le (ξ x) z) (norm_nonneg _)
  rw [integral_eq_integral_reactionLevelSet hnd hξ hJ hG_int_x]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [Fg]
  have hpull : ∫ x in reactionLevelSet ξ u, (coareaJacobian ξ x)⁻¹ *
        (gaussianReactionKernelPDF n β lam (ξ x) z * (g x * boltzmannWeight β V x)) ∂μHE[d - n] =
      ∫ x in reactionLevelSet ξ u, gaussianReactionKernelPDF n β lam u z *
        ((coareaJacobian ξ x)⁻¹ * (g x * boltzmannWeight β V x)) ∂μHE[d - n] :=
    setIntegral_congr_fun ((measurableSet_singleton u).preimage hξ.continuous.measurable)
      fun x hx ↦ by rw [mem_reactionLevelSet.mp hx]; ring
  rw [hpull, integral_const_mul]

/-- Approximate effective macroscopic drift coefficient $\hat{b}(z)$ computed as the expectation of
`effectiveDriftIntegrand β V ξ₀` under `indirectReconstructMeasure`. -/
noncomputable def approxEffectiveDrift {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam z : ℝ) : ℝ :=
  ∫ x, effectiveDriftIntegrand β V ξ₀ x
    ∂(indirectReconstructMeasure β V (scalarReactionCoord ξ₀) lam (EuclideanSpace.single 0 z))

/-- Definitional unfolding of `approxEffectiveDrift`. -/
theorem approxEffectiveDrift_def {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam z : ℝ) :
    approxEffectiveDrift β V ξ₀ lam z = ∫ x, effectiveDriftIntegrand β V ξ₀ x
      ∂(indirectReconstructMeasure β V (scalarReactionCoord ξ₀) lam
        (EuclideanSpace.single 0 z)) := rfl

/-- Pointwise evaluation of `approxEffectiveDrift`. -/
@[simp, grind =] theorem approxEffectiveDrift_apply {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (lam z : ℝ) :
    approxEffectiveDrift β V ξ₀ lam z = ∫ x, effectiveDriftIntegrand β V ξ₀ x
      ∂(indirectReconstructMeasure β V (scalarReactionCoord ξ₀) lam
        (EuclideanSpace.single 0 z)) := rfl

/-- Approximate squared effective macroscopic diffusion coefficient $\hat{\sigma}^2(z)$ computed as
the expectation of `effectiveDiffusionIntegrand ξ₀` under `indirectReconstructMeasure`. -/
noncomputable def approxEffectiveDiffusionSq {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam z : ℝ) : ℝ :=
  ∫ x, effectiveDiffusionIntegrand ξ₀ x
    ∂(indirectReconstructMeasure β V (scalarReactionCoord ξ₀) lam (EuclideanSpace.single 0 z))

/-- Definitional unfolding of `approxEffectiveDiffusionSq`. -/
theorem approxEffectiveDiffusionSq_def {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam z : ℝ) :
    approxEffectiveDiffusionSq β V ξ₀ lam z = ∫ x, effectiveDiffusionIntegrand ξ₀ x
      ∂(indirectReconstructMeasure β V (scalarReactionCoord ξ₀) lam
        (EuclideanSpace.single 0 z)) := rfl

/-- Pointwise evaluation of `approxEffectiveDiffusionSq`. -/
@[simp, grind =] theorem approxEffectiveDiffusionSq_apply {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (lam z : ℝ) :
    approxEffectiveDiffusionSq β V ξ₀ lam z = ∫ x, effectiveDiffusionIntegrand ξ₀ x
      ∂(indirectReconstructMeasure β V (scalarReactionCoord ξ₀) lam
        (EuclideanSpace.single 0 z)) := rfl

/-- Nonnegativity of `approxEffectiveDiffusionSq` at every $(z, \lambda)$. -/
theorem approxEffectiveDiffusionSq_nonneg {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam z : ℝ) : 0 ≤ approxEffectiveDiffusionSq β V ξ₀ lam z :=
  integral_nonneg fun x ↦ by rw [effectiveDiffusionIntegrand_apply]; exact sq_nonneg _

/-- Lipschitz continuity of `scalarReactionCoord ξ₀` inherited from `ξ₀`. -/
theorem lipschitzWith_scalarReactionCoord {d : ℕ} {K : ℝ≥0}
    {ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ₀ : LipschitzWith K ξ₀) :
    LipschitzWith K (scalarReactionCoord ξ₀) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, scalarReactionCoord_apply, scalarReactionCoord_apply, ← PiLp.single_sub,
      PiLp.norm_single, ← dist_eq_norm]
    exact hξ₀.dist_le_mul x y

/-- Borel measurability of `scalarReactionCoord ξ₀` whenever `ξ₀` is measurable. -/
theorem measurable_scalarReactionCoord {d : ℕ} {ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hξ₀ : Measurable ξ₀) : Measurable (scalarReactionCoord ξ₀) := by
  have heq : scalarReactionCoord ξ₀ =
      fun x ↦ ξ₀ x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; fin_cases i; simp [scalarReactionCoord_apply]
  rw [heq]; exact hξ₀.smul measurable_const

/-- Consistency of `approxEffectiveDrift`: as $\lambda \to \infty$, $\hat{b}(z)$ converges to the
exact conditional drift $b(z) = \mathrm{effectiveDrift}\;\beta\;V\;\xi_0\;z$. -/
theorem tendsto_approxEffectiveDrift_atTop {d : ℕ} {K : ℝ≥0} {β : ℝ}
    {V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {z : ℝ}
    (hβ : 0 < β) (hd : 1 ≤ d) (hξ₀ : LipschitzWith K ξ₀)
    (hJ : ∀ᵐ x ∂volume, 0 < ‖gradient ξ₀ x‖) (hV : Measurable V)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hcontFib : ContinuousAt (fiberBoltzmannIntegral β V (scalarReactionCoord ξ₀))
      (EuclideanSpace.single 0 z))
    (hpos : 0 < fiberBoltzmannIntegral β V (scalarReactionCoord ξ₀) (EuclideanSpace.single 0 z))
    (hDriftInt : Integrable (fun x ↦ effectiveDriftIntegrand β V ξ₀ x * boltzmannWeight β V x)
      volume)
    (hcontDrift : ContinuousAt (fun u ↦ ∫ x in reactionLevelSet (scalarReactionCoord ξ₀) u,
      (coareaJacobian (scalarReactionCoord ξ₀) x)⁻¹ *
        (effectiveDriftIntegrand β V ξ₀ x * boltzmannWeight β V x) ∂μHE[d - 1])
      (EuclideanSpace.single 0 z)) :
    Tendsto (fun lam : ℝ ↦ approxEffectiveDrift β V ξ₀ lam z) atTop
      (𝓝 (effectiveDrift β V ξ₀ z)) := by
  have hJ' : ∀ᵐ x ∂volume, 0 < coareaJacobian (scalarReactionCoord ξ₀) x :=
    hJ.mono fun x hx ↦ by rwa [coareaJacobian_scalarReactionCoord_eq_norm_gradient]
  exact tendsto_integral_indirectReconstructMeasure_atTop hβ hd
    (lipschitzWith_scalarReactionCoord hξ₀) hJ' hV hInt hcontFib hpos hDriftInt hcontDrift

/-- Consistency of `approxEffectiveDiffusionSq`: as $\lambda \to \infty$, $\hat{\sigma}^2(z)$
converges to the exact squared conditional diffusion
$\sigma(z)^2 = \mathrm{effectiveDiffusionSq}\;\beta\;V\;\xi_0\;z$. -/
theorem tendsto_approxEffectiveDiffusionSq_atTop {d : ℕ} {K : ℝ≥0} {β : ℝ}
    {V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {z : ℝ}
    (hβ : 0 < β) (hd : 1 ≤ d) (hξ₀ : LipschitzWith K ξ₀)
    (hJ : ∀ᵐ x ∂volume, 0 < ‖gradient ξ₀ x‖) (hV : Measurable V)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hcontFib : ContinuousAt (fiberBoltzmannIntegral β V (scalarReactionCoord ξ₀))
      (EuclideanSpace.single 0 z))
    (hpos : 0 < fiberBoltzmannIntegral β V (scalarReactionCoord ξ₀) (EuclideanSpace.single 0 z))
    (hDiffInt : Integrable (fun x ↦ effectiveDiffusionIntegrand ξ₀ x * boltzmannWeight β V x)
      volume)
    (hcontDiff : ContinuousAt (fun u ↦ ∫ x in reactionLevelSet (scalarReactionCoord ξ₀) u,
      (coareaJacobian (scalarReactionCoord ξ₀) x)⁻¹ *
        (effectiveDiffusionIntegrand ξ₀ x * boltzmannWeight β V x) ∂μHE[d - 1])
      (EuclideanSpace.single 0 z)) :
    Tendsto (fun lam : ℝ ↦ approxEffectiveDiffusionSq β V ξ₀ lam z) atTop
      (𝓝 (effectiveDiffusionSq β V ξ₀ z)) := by
  have hJ' : ∀ᵐ x ∂volume, 0 < coareaJacobian (scalarReactionCoord ξ₀) x :=
    hJ.mono fun x hx ↦ by rwa [coareaJacobian_scalarReactionCoord_eq_norm_gradient]
  exact tendsto_integral_indirectReconstructMeasure_atTop hβ hd
    (lipschitzWith_scalarReactionCoord hξ₀) hJ' hV hInt hcontFib hpos hDiffInt hcontDiff

end GaussianApproximateIdentity

/-! ### Part 2: Empirical MALA Estimators, Strong Consistency, Grid Interpolation, and Proposals -/

section EmpiricalMALAAndProposals

variable {d n : ℕ}

/-- Unconditional Borel measurability of the Euclidean gradient `gradient f` on $\mathbb{R}^d$. -/
theorem measurable_gradient (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (gradient f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp
    (measurable_fderiv ℝ f)

/-- Unconditional Borel measurability of the Euler–Maruyama drift-shifted mean `biasedEMMean` on
$\mathbb{R}^d$. -/
theorem measurable_biasedEMMean (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    Measurable (biasedEMMean V ξ lam dt z) :=
  measurable_id.sub ((measurable_gradient (biasedPotential V ξ lam z)).const_smul dt)

/-- Empirical Monte Carlo estimator $\frac{1}{N} \sum_{i=0}^{N-1}
(-\langle \nabla V(X_i), \nabla \xi_0(X_i)\rangle + \beta^{-1} \Delta \xi_0(X_i))$ for the
effective drift coefficient. -/
noncomputable def empiricalEffectiveDrift {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, effectiveDriftIntegrand β V ξ₀ (X i)

/-- Definitional unfolding of `empiricalEffectiveDrift`. -/
theorem empiricalEffectiveDrift_def {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    empiricalEffectiveDrift β V ξ₀ N X =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, effectiveDriftIntegrand β V ξ₀ (X i) := rfl

/-- Pointwise evaluation of `empiricalEffectiveDrift`. -/
@[simp, grind =] theorem empiricalEffectiveDrift_apply {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    empiricalEffectiveDrift β V ξ₀ N X =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, effectiveDriftIntegrand β V ξ₀ (X i) := rfl

/-- Empirical Monte Carlo estimator $\frac{1}{N} \sum_{i=0}^{N-1} \lVert \nabla \xi_0(X_i)\rVert^2$
for the squared effective diffusion coefficient. -/
noncomputable def empiricalEffectiveDiffusionSq {d : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, effectiveDiffusionIntegrand ξ₀ (X i)

/-- Definitional unfolding of `empiricalEffectiveDiffusionSq`. -/
theorem empiricalEffectiveDiffusionSq_def {d : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    empiricalEffectiveDiffusionSq ξ₀ N X =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, effectiveDiffusionIntegrand ξ₀ (X i) := rfl

/-- Pointwise evaluation of `empiricalEffectiveDiffusionSq`. -/
@[simp, grind =] theorem empiricalEffectiveDiffusionSq_apply {d : ℕ}
    (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    empiricalEffectiveDiffusionSq ξ₀ N X =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, effectiveDiffusionIntegrand ξ₀ (X i) := rfl

/-- Nonnegativity of `empiricalEffectiveDiffusionSq` along every sample trajectory. -/
theorem empiricalEffectiveDiffusionSq_nonneg {d : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalEffectiveDiffusionSq ξ₀ N X :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ by rw [effectiveDiffusionIntegrand_apply]; exact sq_nonneg _)

/-- Global Harris recurrence of `biasedMALAKernel β V ξ lam dt z` with respect to
`indirectReconstructMeasure β V ξ lam z` for $\beta > 0$, $\lambda > 0$, and $\delta t > 0$. -/
theorem isHarrisRecurrent_biasedMALAKernel {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hβ : 0 < β) (hlam : 0 < lam) (hdt : 0 < dt)
    (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    @Kernel.IsHarrisRecurrent _ _ (biasedMALAKernel β V ξ lam dt z)
      (isMarkovKernel_biasedMALAKernel hβ hdt hV hξ (measurable_biasedEMMean V ξ lam dt z))
      (indirectReconstructMeasure β V ξ lam z) := by
  have hm := measurable_biasedEMMean V ξ lam dt z
  let _ : IsMarkovKernel (biasedMALAKernel β V ξ lam dt z) :=
    isMarkovKernel_biasedMALAKernel hβ hdt hV hξ hm
  have : IsProbabilityMeasure (indirectReconstructMeasure β V ξ lam z) :=
    isProbabilityMeasure_indirectReconstructMeasure hξ (mul_pos hβ hlam).le hInt z
  exact Kernel.isHarrisRecurrent_of_tendsto_tvDist
    (invariant_biasedMALAKernel hβ hdt hV hξ hm)
    (tendsto_tvDist_pow_biasedMALAKernel_zero hβ hlam hdt hV hξ hm hInt)

/-- Pathwise strong consistency of `empiricalEffectiveDrift` along the biased MALA Markov chain
started from any deterministic initial state $x_0 \in \mathbb{R}^d$. -/
theorem ae_tendsto_empiricalEffectiveDrift_biasedMALA {β lam dt z : ℝ}
    {V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hdt : 0 < dt)
    (hV : Measurable V) (hξ₀ : Measurable ξ₀)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hDriftInt : Integrable (effectiveDriftIntegrand β V ξ₀)
      (indirectReconstructMeasure β V (scalarReactionCoord ξ₀) lam (EuclideanSpace.single 0 z)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac x₀)
      (biasedMALAKernel β V (scalarReactionCoord ξ₀) lam dt (EuclideanSpace.single 0 z))
      (isMarkovKernel_biasedMALAKernel hβ hdt hV (measurable_scalarReactionCoord hξ₀)
        (measurable_biasedEMMean V (scalarReactionCoord ξ₀) lam dt (EuclideanSpace.single 0 z)))),
      Tendsto (fun N : ℕ ↦ empiricalEffectiveDrift β V ξ₀ N ω) atTop
        (𝓝 (approxEffectiveDrift β V ξ₀ lam z)) := by
  let ξ := scalarReactionCoord ξ₀
  let zv : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 z
  have hξ := measurable_scalarReactionCoord hξ₀
  have hm := measurable_biasedEMMean V ξ lam dt zv
  let _ : IsMarkovKernel (biasedMALAKernel β V ξ lam dt zv) :=
    isMarkovKernel_biasedMALAKernel hβ hdt hV hξ hm
  have : IsProbabilityMeasure (indirectReconstructMeasure β V ξ lam zv) :=
    isProbabilityMeasure_indirectReconstructMeasure hξ (mul_pos hβ hlam).le hInt zv
  have hharris := isHarrisRecurrent_biasedMALAKernel (z := zv) hβ hlam hdt hV hξ hInt
  exact hharris.ae_tendsto_cesaro_dirac (invariant_biasedMALAKernel hβ hdt hV hξ hm) hDriftInt x₀

/-- Pathwise strong consistency of `empiricalEffectiveDiffusionSq` along the biased MALA Markov
chain started from any deterministic initial state $x_0 \in \mathbb{R}^d$. -/
theorem ae_tendsto_empiricalEffectiveDiffusionSq_biasedMALA {β lam dt z : ℝ}
    {V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hdt : 0 < dt)
    (hV : Measurable V) (hξ₀ : Measurable ξ₀)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hDiffInt : Integrable (effectiveDiffusionIntegrand ξ₀)
      (indirectReconstructMeasure β V (scalarReactionCoord ξ₀) lam (EuclideanSpace.single 0 z)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac x₀)
      (biasedMALAKernel β V (scalarReactionCoord ξ₀) lam dt (EuclideanSpace.single 0 z))
      (isMarkovKernel_biasedMALAKernel hβ hdt hV (measurable_scalarReactionCoord hξ₀)
        (measurable_biasedEMMean V (scalarReactionCoord ξ₀) lam dt (EuclideanSpace.single 0 z)))),
      Tendsto (fun N : ℕ ↦ empiricalEffectiveDiffusionSq ξ₀ N ω) atTop
        (𝓝 (approxEffectiveDiffusionSq β V ξ₀ lam z)) := by
  let ξ := scalarReactionCoord ξ₀
  let zv : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 z
  have hξ := measurable_scalarReactionCoord hξ₀
  have hm := measurable_biasedEMMean V ξ lam dt zv
  let _ : IsMarkovKernel (biasedMALAKernel β V ξ lam dt zv) :=
    isMarkovKernel_biasedMALAKernel hβ hdt hV hξ hm
  have : IsProbabilityMeasure (indirectReconstructMeasure β V ξ lam zv) :=
    isProbabilityMeasure_indirectReconstructMeasure hξ (mul_pos hβ hlam).le hInt zv
  have hharris := isHarrisRecurrent_biasedMALAKernel (z := zv) hβ hlam hdt hV hξ hInt
  exact hharris.ae_tendsto_cesaro_dirac (invariant_biasedMALAKernel hβ hdt hV hξ hm) hDiffInt x₀

/-- One-dimensional linear grid interpolant between adjacent reaction-coordinate grid nodes
$(z_0, y_0)$ and $(z_1, y_1)$. -/
noncomputable def linearGridInterp (z₀ z₁ y₀ y₁ z : ℝ) : ℝ :=
  ((z₁ - z) / (z₁ - z₀)) * y₀ + ((z - z₀) / (z₁ - z₀)) * y₁

/-- Definitional unfolding of `linearGridInterp`. -/
theorem linearGridInterp_def (z₀ z₁ y₀ y₁ : ℝ) :
    linearGridInterp z₀ z₁ y₀ y₁ =
      fun z ↦ ((z₁ - z) / (z₁ - z₀)) * y₀ + ((z - z₀) / (z₁ - z₀)) * y₁ := rfl

/-- Pointwise evaluation of `linearGridInterp`. -/
@[simp, grind =] theorem linearGridInterp_apply (z₀ z₁ y₀ y₁ z : ℝ) :
    linearGridInterp z₀ z₁ y₀ y₁ z =
      ((z₁ - z) / (z₁ - z₀)) * y₀ + ((z - z₀) / (z₁ - z₀)) * y₁ := rfl

/-- Left-endpoint exactness of `linearGridInterp` when $z_0 \ne z_1$. -/
theorem linearGridInterp_left {z₀ z₁ : ℝ} (hne : z₀ ≠ z₁) (y₀ y₁ : ℝ) :
    linearGridInterp z₀ z₁ y₀ y₁ z₀ = y₀ := by
  have hsub : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [linearGridInterp_apply, div_self hsub, sub_self, zero_div, one_mul, zero_mul, add_zero]

/-- Right-endpoint exactness of `linearGridInterp` when $z_0 \ne z_1$. -/
theorem linearGridInterp_right {z₀ z₁ : ℝ} (hne : z₀ ≠ z₁) (y₀ y₁ : ℝ) :
    linearGridInterp z₀ z₁ y₀ y₁ z₁ = y₁ := by
  have hsub : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [linearGridInterp_apply, sub_self, zero_div, div_self hsub, zero_mul, one_mul, zero_add]

/-- Exact reproduction of affine functions $z \mapsto a z + c$ by `linearGridInterp` when
$z_0 \ne z_1$. -/
theorem linearGridInterp_affine {z₀ z₁ : ℝ} (hne : z₀ ≠ z₁) (a c z : ℝ) :
    linearGridInterp z₀ z₁ (a * z₀ + c) (a * z₁ + c) z = a * z + c := by
  have hsub : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [linearGridInterp_apply]; field_simp [hsub]; ring

/-- Continuity of `linearGridInterp z₀ z₁ y₀ y₁` on $\mathbb{R}$. -/
theorem continuous_linearGridInterp (z₀ z₁ y₀ y₁ : ℝ) :
    Continuous (linearGridInterp z₀ z₁ y₀ y₁) := by
  rw [linearGridInterp_def]
  exact (((continuous_const.sub continuous_id).div_const (z₁ - z₀)).mul continuous_const).add
    (((continuous_id.sub continuous_const).div_const (z₁ - z₀)).mul continuous_const)

/-- Strict positivity preservation of `linearGridInterp` on $[z_0, z_1]$ when $z_0 < z_1$,
$y_0 > 0$, and $y_1 > 0$. -/
theorem linearGridInterp_pos {z₀ z₁ y₀ y₁ z : ℝ} (hz : z₀ < z₁) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁)
    (hmem : z ∈ Icc z₀ z₁) :
    0 < linearGridInterp z₀ z₁ y₀ y₁ z := by
  have hΔ : 0 < z₁ - z₀ := sub_pos.mpr hz
  have hw₀ : 0 ≤ (z₁ - z) / (z₁ - z₀) := div_nonneg (sub_nonneg.mpr hmem.2) hΔ.le
  have hw₁ : 0 ≤ (z - z₀) / (z₁ - z₀) := div_nonneg (sub_nonneg.mpr hmem.1) hΔ.le
  have hsum : (z₁ - z) / (z₁ - z₀) + (z - z₀) / (z₁ - z₀) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hΔ.ne']
  calc 0 < min y₀ y₁ := lt_min hy₀ hy₁
    _ = ((z₁ - z) / (z₁ - z₀) + (z - z₀) / (z₁ - z₀)) * min y₀ y₁ := by rw [hsum, one_mul]
    _ = ((z₁ - z) / (z₁ - z₀)) * min y₀ y₁ + ((z - z₀) / (z₁ - z₀)) * min y₀ y₁ := add_mul _ _ _
    _ ≤ linearGridInterp z₀ z₁ y₀ y₁ z := by
      rw [linearGridInterp_apply]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left y₀ y₁) hw₀)
        (mul_le_mul_of_nonneg_left (min_le_right y₀ y₁) hw₁)

/-- Macroscopic Euler–Maruyama Gaussian proposal density
$q_0(z' \mid z) = (4\pi \beta^{-1} \delta t\,\hat{\sigma}^2(z))^{-n/2}
\exp\bigl(-\beta \lVert z' - z - \delta t\,\hat{b}(z)\rVert^2 /
(4 \delta t\,\hat{\sigma}^2(z))\bigr)$ on $\mathbb{R}^n$. -/
noncomputable def effectiveEMProposalPDF {n : ℕ} (β dt : ℝ)
    (bHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σSqHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (z z' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * Real.pi * β⁻¹ * dt * σSqHat z) ^ (-(n : ℝ) / 2) *
    Real.exp (-β * ‖z' - z - dt • bHat z‖ ^ 2 / (4 * dt * σSqHat z))

/-- Definitional unfolding of `effectiveEMProposalPDF`. -/
theorem effectiveEMProposalPDF_def {n : ℕ} (β dt : ℝ)
    (bHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σSqHat : EuclideanSpace ℝ (Fin n) → ℝ) :
    effectiveEMProposalPDF β dt bHat σSqHat = fun z z' ↦
      (4 * Real.pi * β⁻¹ * dt * σSqHat z) ^ (-(n : ℝ) / 2) *
        Real.exp (-β * ‖z' - z - dt • bHat z‖ ^ 2 / (4 * dt * σSqHat z)) := rfl

/-- Pointwise evaluation of `effectiveEMProposalPDF`. -/
@[simp, grind =] theorem effectiveEMProposalPDF_apply {n : ℕ} (β dt : ℝ)
    (bHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σSqHat : EuclideanSpace ℝ (Fin n) → ℝ) (z z' : EuclideanSpace ℝ (Fin n)) :
    effectiveEMProposalPDF β dt bHat σSqHat z z' =
      (4 * Real.pi * β⁻¹ * dt * σSqHat z) ^ (-(n : ℝ) / 2) *
        Real.exp (-β * ‖z' - z - dt • bHat z‖ ^ 2 / (4 * dt * σSqHat z)) := rfl

/-- Exact identification of `effectiveEMProposalPDF` with
`TauCeti.Probability.multivariateGaussianPDFReal` of mean $z + \delta t\,\hat{b}(z)$ and isotropic
covariance $(2\beta^{-1}\delta t\,\hat{\sigma}^2(z)) I_n$ when $\beta > 0$, $\delta t > 0$, and
$\hat{\sigma}^2(z) > 0$. -/
theorem effectiveEMProposalPDF_eq_multivariateGaussianPDFReal {β dt : ℝ}
    {bHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σSqHat : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hdt : 0 < dt) (hσ : 0 < σSqHat z) (z' : EuclideanSpace ℝ (Fin n)) :
    effectiveEMProposalPDF β dt bHat σSqHat z z' =
      TauCeti.Probability.multivariateGaussianPDFReal (z + dt • bHat z)
        ((2 * β⁻¹ * dt * σSqHat z) • (1 : Matrix (Fin n) (Fin n) ℝ)) z' := by
  let s : ℝ := 2 * β⁻¹ * dt * σSqHat z
  have hs : 0 < s := by dsimp [s]; positivity
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [effectiveEMProposalPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
  have hdet : (s • (1 : Matrix (Fin n) (Fin n) ℝ)).det = s ^ n := by simp
  have hinv : ((s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin
      (z' - (z + dt • bHat z)) = s⁻¹ • (z' - z - dt • bHat z) := by
    have hmat : (s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        s⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hs.ne', one_smul,
        mul_one])
    rw [hmat, sub_add_eq_sub_sub, map_smul]; simp
  have hquad : -⟪z' - (z + dt • bHat z),
        ((s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin (z' - (z + dt • bHat z))⟫ / 2 =
      -β * ‖z' - z - dt • bHat z‖ ^ 2 / (4 * dt * σSqHat z) := by
    rw [hinv, sub_add_eq_sub_sub, inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp only [s]; field_simp [hβ.ne', hdt.ne', hσ.ne']; ring
  have hpref : (4 * Real.pi * β⁻¹ * dt * σSqHat z) ^ (-(n : ℝ) / 2) =
      (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        (s • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) := by
    rw [hcard, hdet, ← Real.rpow_natCast s n, ← Real.rpow_mul hs.le,
      show (n : ℝ) * (-(1 : ℝ) / 2) = -(n : ℝ) / 2 by ring, ← Real.mul_rpow h2pi.le hs.le]
    congr 1; dsimp only [s]; ring
  change (4 * Real.pi * β⁻¹ * dt * σSqHat z) ^ (-(n : ℝ) / 2) * _ =
    (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
      (s • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪z' - (z + dt • bHat z),
        ((s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin (z' - (z + dt • bHat z))⟫ / 2)
  rw [hpref, hquad]

/-- Strict positivity of `effectiveEMProposalPDF` everywhere when $\beta > 0$, $\delta t > 0$, and
$\hat{\sigma}^2(z) > 0$. -/
theorem effectiveEMProposalPDF_pos {β dt : ℝ}
    {bHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σSqHat : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hdt : 0 < dt) (hσ : 0 < σSqHat z) (z' : EuclideanSpace ℝ (Fin n)) :
    0 < effectiveEMProposalPDF β dt bHat σSqHat z z' := by
  rw [effectiveEMProposalPDF_apply]; positivity

/-- Joint Borel measurability of `effectiveEMProposalPDF` when `bHat` and `σSqHat` are
measurable. -/
theorem measurable_uncurry_effectiveEMProposalPDF {β dt : ℝ}
    {bHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σSqHat : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : Measurable bHat) (hσ : Measurable σSqHat) :
    Measurable (Function.uncurry (effectiveEMProposalPDF β dt bHat σSqHat)) := by
  change Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    (4 * Real.pi * β⁻¹ * dt * σSqHat p.1) ^ (-(n : ℝ) / 2) *
      Real.exp (-β * ‖p.2 - p.1 - dt • bHat p.1‖ ^ 2 / (4 * dt * σSqHat p.1)))
  let P := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  have hbase : Measurable (fun p : P ↦ 4 * Real.pi * β⁻¹ * dt * σSqHat p.1) :=
    measurable_const.mul (hσ.comp measurable_fst)
  have hdiff : Measurable (fun p : P ↦ p.2 - p.1 - dt • bHat p.1) :=
    (measurable_snd.sub measurable_fst).sub ((hb.comp measurable_fst).const_smul dt)
  have hexp_arg : Measurable (fun p : P ↦
      -β * ‖p.2 - p.1 - dt • bHat p.1‖ ^ 2 / (4 * dt * σSqHat p.1)) :=
    (measurable_const.mul ((hdiff.norm).pow_const 2)).div
      (measurable_const.mul (hσ.comp measurable_fst))
  exact (hbase.pow_const (-(n : ℝ) / 2)).mul (Real.continuous_exp.measurable.comp hexp_arg)

/-- Unit normalization $\int_{\mathbb{R}^n} q_0(z' \mid z)\,\mathrm{d}z' = 1$ of
`effectiveEMProposalPDF` when $\beta > 0$, $\delta t > 0$, and $\hat{\sigma}^2(z) > 0$. -/
theorem lintegral_effectiveEMProposalPDF_eq_one {β dt : ℝ}
    {bHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σSqHat : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hdt : 0 < dt) (hσ : 0 < σSqHat z) :
    ∫⁻ z', ENNReal.ofReal (effectiveEMProposalPDF β dt bHat σSqHat z z') = 1 := by
  have hS : ((2 * β⁻¹ * dt * σSqHat z) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hcongr : ∀ z', ENNReal.ofReal (effectiveEMProposalPDF β dt bHat σSqHat z z') =
      TauCeti.Probability.multivariateGaussianPDF (z + dt • bHat z)
        ((2 * β⁻¹ * dt * σSqHat z) • (1 : Matrix (Fin n) (Fin n) ℝ)) z' := fun z' ↦ by
    rw [effectiveEMProposalPDF_eq_multivariateGaussianPDFReal hβ hdt hσ z',
      TauCeti.Probability.multivariateGaussianPDF_def]
  simp_rw [hcongr]
  simpa [withDensity_apply _ MeasurableSet.univ] using
    (congrArg (fun M : Measure (EuclideanSpace ℝ (Fin n)) ↦ M univ)
      (TauCeti.Probability.multivariateGaussian_eq_withDensity hS (z + dt • bHat z))).symm

/-- Unnormalized importance weight $\exp(\beta V(x))\,\lVert \nabla \xi_0(x)\rVert$ converting
indirect-reconstruction samples near $\Sigma(z)$ to an approximately uniform surface ensemble. -/
noncomputable def freeEnergyUnnormWeight {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (β * V x) * ‖gradient ξ₀ x‖

/-- Definitional unfolding of `freeEnergyUnnormWeight`. -/
theorem freeEnergyUnnormWeight_def {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    freeEnergyUnnormWeight β V ξ₀ = fun x ↦ Real.exp (β * V x) * ‖gradient ξ₀ x‖ := rfl

/-- Pointwise evaluation of `freeEnergyUnnormWeight`. -/
@[simp, grind =] theorem freeEnergyUnnormWeight_apply {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    freeEnergyUnnormWeight β V ξ₀ x = Real.exp (β * V x) * ‖gradient ξ₀ x‖ := rfl

/-- Strict positivity of `freeEnergyUnnormWeight` whenever $\lVert \nabla \xi_0(x)\rVert > 0$. -/
theorem freeEnergyUnnormWeight_pos {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hgrad : 0 < ‖gradient ξ₀ x‖) :
    0 < freeEnergyUnnormWeight β V ξ₀ x :=
  mul_pos (Real.exp_pos _) hgrad

/-- Self-normalized importance weight $w_i = \tilde{w}(X_i) / \sum_{m=0}^{N-1} \tilde{w}(X_m)$
associated to the $i$-th microscopic sample. -/
noncomputable def freeEnergyNormWeight {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) : ℝ :=
  freeEnergyUnnormWeight β V ξ₀ (X i) /
    ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m)

/-- Definitional unfolding of `freeEnergyNormWeight`. -/
theorem freeEnergyNormWeight_def {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    freeEnergyNormWeight β V ξ₀ N X i = freeEnergyUnnormWeight β V ξ₀ (X i) /
      ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m) := rfl

/-- Pointwise evaluation of `freeEnergyNormWeight`. -/
@[simp, grind =] theorem freeEnergyNormWeight_apply {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    freeEnergyNormWeight β V ξ₀ N X i = freeEnergyUnnormWeight β V ξ₀ (X i) /
      ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m) := rfl

/-- Nonnegativity of `freeEnergyNormWeight` for every sample index $i$. -/
theorem freeEnergyNormWeight_nonneg {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    0 ≤ freeEnergyNormWeight β V ξ₀ N X i :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- Self-normalized importance-weighted free energy estimator
$\widehat{A} = -\beta^{-1} \ln\bigl(\sum_{i=0}^{N-1} w_i \exp(-\beta V(X_i))
\lVert \nabla \xi_0(X_i)\rVert^{-1}\bigr)$. -/
noncomputable def empiricalFreeEnergy {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -β⁻¹ * Real.log (∑ i ∈ Finset.range N,
    freeEnergyNormWeight β V ξ₀ N X i * Real.exp (-β * V (X i)) * (‖gradient ξ₀ (X i)‖)⁻¹)

/-- Definitional unfolding of `empiricalFreeEnergy`. -/
theorem empiricalFreeEnergy_def {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    empiricalFreeEnergy β V ξ₀ N X = -β⁻¹ * Real.log (∑ i ∈ Finset.range N,
      freeEnergyNormWeight β V ξ₀ N X i * Real.exp (-β * V (X i)) *
        (‖gradient ξ₀ (X i)‖)⁻¹) := rfl

/-- Pointwise evaluation of `empiricalFreeEnergy`. -/
@[simp, grind =] theorem empiricalFreeEnergy_apply {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ) (X : ℕ → EuclideanSpace ℝ (Fin d)) :
    empiricalFreeEnergy β V ξ₀ N X = -β⁻¹ * Real.log (∑ i ∈ Finset.range N,
      freeEnergyNormWeight β V ξ₀ N X i * Real.exp (-β * V (X i)) *
        (‖gradient ξ₀ (X i)‖)⁻¹) := rfl

/-- Unit-sum normalization $\sum_{i=0}^{N-1} w_i = 1$ of `freeEnergyNormWeight` when $N \ge 1$ and
each sampled state has $\lVert \nabla \xi_0(X_i)\rVert > 0$. -/
theorem sum_freeEnergyNormWeight_eq_one {d : ℕ} {β : ℝ}
    {V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hgrad : ∀ i ∈ Finset.range N, 0 < ‖gradient ξ₀ (X i)‖) :
    ∑ i ∈ Finset.range N, freeEnergyNormWeight β V ξ₀ N X i = 1 := by
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hS_pos : 0 < ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m) :=
    Finset.sum_pos (fun m hm ↦ freeEnergyUnnormWeight_pos β V (hgrad m hm)) hne
  simp_rw [freeEnergyNormWeight_apply]
  rw [← Finset.sum_div, div_self hS_pos.ne']

/-- Exact harmonic-mean reduction of `empiricalFreeEnergy`: cancelling $\exp(\beta V(X_i))
\exp(-\beta V(X_i)) = 1$ and $\lVert \nabla \xi_0(X_i)\rVert \lVert \nabla \xi_0(X_i)\rVert^{-1} =
1$ reduces `empiricalFreeEnergy` to $-\beta^{-1} \ln\bigl(N / \sum_{m=0}^{N-1}
\exp(\beta V(X_m))\,\lVert \nabla \xi_0(X_m)\rVert\bigr)$. -/
theorem empiricalFreeEnergy_eq_harmonicMean {d : ℕ} {β : ℝ}
    {V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ i ∈ Finset.range N, 0 < ‖gradient ξ₀ (X i)‖) :
    empiricalFreeEnergy β V ξ₀ N X =
      -β⁻¹ * Real.log ((N : ℝ) / ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m)) := by
  let S : ℝ := ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m)
  rw [empiricalFreeEnergy_apply]; congr 2
  have hterm : ∀ i ∈ Finset.range N,
      freeEnergyNormWeight β V ξ₀ N X i * Real.exp (-β * V (X i)) * (‖gradient ξ₀ (X i)‖)⁻¹ =
        (1 : ℝ) / S := fun i hi ↦ by
    have hg_ne : ‖gradient ξ₀ (X i)‖ ≠ 0 := (hgrad i hi).ne'
    have hexp : Real.exp (β * V (X i)) * Real.exp (-β * V (X i)) = 1 := by
      rw [← Real.exp_add, show β * V (X i) + -β * V (X i) = 0 by ring, Real.exp_zero]
    rw [freeEnergyNormWeight_apply, freeEnergyUnnormWeight_apply]
    change (Real.exp (β * V (X i)) * ‖gradient ξ₀ (X i)‖ / S) *
      Real.exp (-β * V (X i)) * (‖gradient ξ₀ (X i)‖)⁻¹ = 1 / S
    calc (Real.exp (β * V (X i)) * ‖gradient ξ₀ (X i)‖ / S) *
            Real.exp (-β * V (X i)) * (‖gradient ξ₀ (X i)‖)⁻¹
        = ((Real.exp (β * V (X i)) * Real.exp (-β * V (X i))) *
            (‖gradient ξ₀ (X i)‖ * (‖gradient ξ₀ (X i)‖)⁻¹)) / S := by ring
      _ = 1 / S := by rw [hexp, mul_inv_cancel₀ hg_ne, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one_div]

/-- Boltzmann inversion of `empiricalFreeEnergy`: when $\beta > 0$, $N \ge 1$, and
$\lVert \nabla \xi_0(X_i)\rVert > 0$ for $0 \le i < N$, $\exp(-\beta \widehat{A})$ equals the
strictly positive harmonic mean $N / \sum_{m=0}^{N-1} \tilde{w}(X_m)$. -/
theorem exp_neg_mul_empiricalFreeEnergy {d : ℕ} {β : ℝ}
    {V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ} {X : ℕ → EuclideanSpace ℝ (Fin d)}
    (hβ : 0 < β) (hN : 1 ≤ N) (hgrad : ∀ i ∈ Finset.range N, 0 < ‖gradient ξ₀ (X i)‖) :
    Real.exp (-β * empiricalFreeEnergy β V ξ₀ N X) =
      (N : ℝ) / ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m) := by
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hS_pos : 0 < ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m) :=
    Finset.sum_pos (fun m hm ↦ freeEnergyUnnormWeight_pos β V (hgrad m hm)) hne
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [empiricalFreeEnergy_eq_harmonicMean hgrad,
    show -β * (-β⁻¹ * Real.log ((N : ℝ) /
        ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m))) =
      (β * β⁻¹) * Real.log ((N : ℝ) /
        ∑ m ∈ Finset.range N, freeEnergyUnnormWeight β V ξ₀ (X m)) by ring,
    mul_inv_cancel₀ hβ.ne', one_mul, Real.exp_log (div_pos hN_pos hS_pos)]

end EmpiricalMALAAndProposals

/-! ### Part 3: Gaussian Expectation Formula for $N_\lambda(z)$, Cancellation, and Erratum -/

section GaussianNormalizationEstimation

/-- Isotropic $n$-dimensional Gaussian reaction-coordinate law
$\mathcal{N}(z, (\lambda \beta)^{-1} I_n)$ on $\mathbb{R}^n$. -/
noncomputable def gaussianReactionMeasure (n : ℕ) (β lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian z ((lam * β)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `gaussianReactionMeasure`. -/
theorem gaussianReactionMeasure_def (n : ℕ) (β lam : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    gaussianReactionMeasure n β lam z =
      ProbabilityTheory.multivariateGaussian z
        ((lam * β)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

variable {d n : ℕ}

/-- `gaussianReactionMeasure` is a probability measure on $\mathbb{R}^n$. -/
instance isProbabilityMeasure_gaussianReactionMeasure (β lam : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (gaussianReactionMeasure n β lam z) := by
  rw [gaussianReactionMeasure_def]; infer_instance

/-- When $\beta > 0$ and $\lambda > 0$, `gaussianReactionMeasure n β lam z` has Lebesgue density
`u ↦ gaussianReactionKernelPDF n β lam u z`. -/
theorem gaussianReactionMeasure_eq_withDensity_gaussianReactionKernelPDF {β lam : ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (z : EuclideanSpace ℝ (Fin n)) :
    gaussianReactionMeasure n β lam z =
      volume.withDensity (fun u ↦ ENNReal.ofReal (gaussianReactionKernelPDF n β lam u z)) := by
  have hS : ((lam * β)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr (mul_pos hlam hβ))
  rw [gaussianReactionMeasure_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hS z]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    gaussianReactionKernelPDF_eq_multivariateGaussianPDFReal hβ hlam u z]

/-- Bochner integral against `gaussianReactionMeasure n β lam z` for $\beta > 0$ and $\lambda > 0$
equals Lebesgue integration against `gaussianReactionKernelPDF n β lam · z`. -/
theorem integral_gaussianReactionMeasure {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (z : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ u, f u ∂(gaussianReactionMeasure n β lam z) =
      ∫ u, gaussianReactionKernelPDF n β lam u z * f u := by
  have hm : Measurable (fun u ↦ ENNReal.ofReal (gaussianReactionKernelPDF n β lam u z)) :=
    (measurable_uncurry_gaussianReactionKernelPDF n β lam).of_uncurry_right.ennreal_ofReal
  rw [gaussianReactionMeasure_eq_withDensity_gaussianReactionKernelPDF hβ hlam z,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianReactionKernelPDF_pos hβ hlam u z).le, smul_eq_mul]

/-- Exact Gaussian expectation identity for $N_\lambda(z)$:
$N_\lambda(z) = Z_V \int_{\mathbb{R}^n}
\mu_0(u)\,\mathrm{d}\mathcal{N}(z, (\lambda \beta)^{-1})(u)$, with no additional
$(\frac{\lambda \beta}{2\pi})^{n/2}$ prefactor outside the Gaussian expectation. -/
theorem indirectNormConst_eq_mul_integral_gaussianReactionMeasure {K : ℝ≥0} {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    indirectNormConst β V ξ lam z = partitionFunction β V *
      ∫ u, marginalReactionPDF β V ξ u ∂(gaussianReactionMeasure n β lam z) := by
  rw [indirectNormConst_eq_mul_integral_marginalReactionPDF hβ hlam hnd hξ hJ hInt z,
    integral_gaussianReactionMeasure hβ hlam z]

/-- Exact Helmholtz free-energy Gaussian expectation identity for $N_\lambda(z)$: when
$\mu_0(u) > 0$ almost everywhere on $\mathbb{R}^n$,
$N_\lambda(z) = Z_V \int_{\mathbb{R}^n} \exp(-\beta A(u))\,
\mathrm{d}\mathcal{N}(z, (\lambda \beta)^{-1})(u)$ (with $Z_A = 1$ under $A = -\beta^{-1}\ln \mu_0$
and without the duplicate $(\frac{\lambda \beta}{2\pi})^{n/2}$ prefactor). -/
theorem indirectNormConst_eq_mul_integral_freeEnergy_gaussian
    {K : ℝ≥0} {β lam : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ₀ : ∀ᵐ u ∂volume, 0 < marginalReactionPDF β V ξ u)
    (z : EuclideanSpace ℝ (Fin n)) :
    indirectNormConst β V ξ lam z = partitionFunction β V *
      ∫ u, Real.exp (-β * freeEnergy β V ξ u) ∂(gaussianReactionMeasure n β lam z) := by
  rw [indirectNormConst_eq_mul_integral_gaussianReactionMeasure hβ hlam hnd hξ hJ hInt z]; congr 1
  have hac : gaussianReactionMeasure n β lam z ≪ volume := by
    rw [gaussianReactionMeasure_eq_withDensity_gaussianReactionKernelPDF hβ hlam z]
    exact withDensity_absolutelyContinuous volume _
  have hμ₀_g : ∀ᵐ u ∂(gaussianReactionMeasure n β lam z), 0 < marginalReactionPDF β V ξ u :=
    ae_iff.mpr (hac (ae_iff.mp hμ₀))
  exact integral_congr_ae (hμ₀_g.mono fun u hu ↦ (exp_neg_mul_freeEnergy hβ hu).symm)

/-- Printed expression $Z_V (\frac{\lambda \beta}{2\pi})^{n/2}
\mathbb{E}_{\mathcal{N}(z, (\lambda \beta)^{-1})}[\mu_0(\cdot)]$ retaining the extra Gaussian
normalization factor outside the expectation. -/
noncomputable def paperGaussianNormFormula {d n : ℕ} (β : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  partitionFunction β V * (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) *
    ∫ u, marginalReactionPDF β V ξ u ∂(gaussianReactionMeasure n β lam z)

/-- Definitional unfolding of `paperGaussianNormFormula`. -/
theorem paperGaussianNormFormula_def {d n : ℕ} (β : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    paperGaussianNormFormula β V ξ lam = fun z ↦
      partitionFunction β V * (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) *
        ∫ u, marginalReactionPDF β V ξ u ∂(gaussianReactionMeasure n β lam z) := rfl

/-- Pointwise evaluation of `paperGaussianNormFormula`. -/
@[simp, grind =] theorem paperGaussianNormFormula_apply {d n : ℕ} (β : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (lam : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    paperGaussianNormFormula β V ξ lam z =
      partitionFunction β V * (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) *
        ∫ u, marginalReactionPDF β V ξ u ∂(gaussianReactionMeasure n β lam z) := rfl

/-- Exact multiplicative relationship between `paperGaussianNormFormula` and `indirectNormConst`:
`paperGaussianNormFormula` equals $(\frac{\lambda \beta}{2\pi})^{n/2}\,N_\lambda(z)$. -/
theorem paperGaussianNormFormula_eq_mul_indirectNormConst {K : ℝ≥0} {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume) (z : EuclideanSpace ℝ (Fin n)) :
    paperGaussianNormFormula β V ξ lam z =
      (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) * indirectNormConst β V ξ lam z := by
  rw [paperGaussianNormFormula_apply,
    indirectNormConst_eq_mul_integral_gaussianReactionMeasure hβ hlam hnd hξ hJ hInt z]; ring

/-- Exact cancellation of the duplicate $(\frac{\lambda \beta}{2\pi})^{n/2}$ prefactor in the
microscopic acceptance ratio $N_\lambda(z') / N_\lambda(z)$. -/
theorem paperGaussianNormFormula_div_eq_indirectNormConst_div {K : ℝ≥0} {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hnd : n ≤ d) (hξ : LipschitzWith K ξ)
    (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (z z' : EuclideanSpace ℝ (Fin n)) :
    paperGaussianNormFormula β V ξ lam z' / paperGaussianNormFormula β V ξ lam z =
      indirectNormConst β V ξ lam z' / indirectNormConst β V ξ lam z := by
  have hc : (lam * β / (2 * Real.pi)) ^ ((n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [paperGaussianNormFormula_eq_mul_indirectNormConst hβ hlam hnd hξ hJ hInt z',
    paperGaussianNormFormula_eq_mul_indirectNormConst hβ hlam hnd hξ hJ hInt z,
    mul_div_mul_left _ _ hc]

/-- Counterexample showing that `paperGaussianNormFormula` differs strictly from
`indirectNormConst` at $z = 0$ on the smooth one-dimensional harmonic potential
$V(x) = \frac{1}{2}\lVert x\rVert^2$ with $\xi = \mathrm{id}$, $\beta = 1$, and $\lambda = 1$. -/
theorem paperGaussianNormFormula_ne_indirectNormConst_harmonic :
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    paperGaussianNormFormula 1 V id 1 0 ≠ indirectNormConst 1 V id 1 0 := by
  dsimp only
  let E1 := EuclideanSpace ℝ (Fin 1)
  let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  let c1 : ℝ := (1 * 1 / (2 * Real.pi)) ^ ((1 : ℝ) / 2)
  have hc1_pos : 0 < c1 := by positivity
  have hInt : Integrable (boltzmannWeight 1 V) volume := by
    have hg_int := integrable_gaussianReactionKernelPDF_left (n := 1) zero_lt_one zero_lt_one 0
    have hrew : boltzmannWeight 1 V = fun x ↦ c1⁻¹ * gaussianReactionKernelPDF 1 1 1 x 0 := by
      ext x; rw [gaussianReactionKernelPDF_apply, Nat.cast_one, boltzmannWeight_apply]
      dsimp only [V, c1]; rw [sub_zero, ← mul_assoc, inv_mul_cancel₀ hc1_pos.ne', one_mul]
      congr 1; ring
    rw [hrew]; exact hg_int.const_mul _
  have hJ : ∀ᵐ x ∂(volume : Measure E1), 0 < coareaJacobian (id : E1 → E1) x :=
    ae_of_all _ fun x ↦ by
      change 0 < (fderiv ℝ (fun y : E1 ↦ y) x).adjoint.normDet
      rw [fderiv_fun_id]
      exact LinearMap.normDet_adjoint_pos_iff.mpr Function.surjective_id
  have hrel := paperGaussianNormFormula_eq_mul_indirectNormConst
    zero_lt_one zero_lt_one (le_refl 1) LipschitzWith.id hJ hInt (0 : E1)
  rw [Nat.cast_one] at hrel
  have hN_pos : 0 < indirectNormConst 1 V id 1 0 :=
    indirectNormConst_pos zero_lt_one zero_lt_one hV measurable_id hInt 0
  have hc1_lt : c1 < 1 := by
    dsimp only [c1]
    refine Real.rpow_lt_one (by positivity) ?_ (by norm_num)
    rw [div_lt_one (by positivity)]; linarith [Real.two_le_pi]
  intro heq; rw [hrel] at heq
  exact hc1_lt.ne (mul_right_cancel₀ hN_pos.ne' (heq.trans (one_mul _).symm))

/-- Monte Carlo sample-mean estimator $\frac{1}{N} \sum_{i=0}^{N-1} \exp(-\beta \widehat{A}(U_i))$
over $N$ Gaussian reaction-coordinate samples $U_i \sim \mathcal{N}(z, (\lambda \beta)^{-1} I_n)$.
-/
noncomputable def empiricalGaussianNormSampleMean {n : ℕ} (β : ℝ)
    (AHat : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℕ)
    (U : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-β * AHat (U i))

/-- Definitional unfolding of `empiricalGaussianNormSampleMean`. -/
theorem empiricalGaussianNormSampleMean_def {n : ℕ} (β : ℝ)
    (AHat : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℕ) :
    empiricalGaussianNormSampleMean β AHat N =
      fun U ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-β * AHat (U i)) := rfl

/-- Pointwise evaluation of `empiricalGaussianNormSampleMean`. -/
@[simp, grind =] theorem empiricalGaussianNormSampleMean_apply {n : ℕ} (β : ℝ)
    (AHat : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℕ)
    (U : Fin N → EuclideanSpace ℝ (Fin n)) :
    empiricalGaussianNormSampleMean β AHat N U =
      (N : ℝ)⁻¹ * ∑ i : Fin N, Real.exp (-β * AHat (U i)) := rfl

/-- Borel measurability of `empiricalGaussianNormSampleMean` when `AHat` is measurable. -/
theorem measurable_empiricalGaussianNormSampleMean {n : ℕ} (β : ℝ)
    {AHat : EuclideanSpace ℝ (Fin n) → ℝ} (hAHat : Measurable AHat) (N : ℕ) :
    Measurable (empiricalGaussianNormSampleMean β AHat N) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Real.continuous_exp.measurable.comp (measurable_const.mul (hAHat.comp (measurable_pi_apply i))))

/-- Unbiasedness of `empiricalGaussianNormSampleMean` under $N$ independent and identically
distributed draws from `gaussianReactionMeasure n β lam z` when $N \ge 1$. -/
theorem integral_empiricalGaussianNormSampleMean {n N : ℕ} {β lam : ℝ}
    {AHat : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hN : 1 ≤ N) (hAHat : Measurable AHat)
    (hInt : Integrable (fun u ↦ Real.exp (-β * AHat u)) (gaussianReactionMeasure n β lam z)) :
    ∫ U, empiricalGaussianNormSampleMean β AHat N U
      ∂(Measure.pi fun _ : Fin N ↦ gaussianReactionMeasure n β lam z) =
      ∫ u, Real.exp (-β * AHat u) ∂(gaussianReactionMeasure n β lam z) := by
  let μ := gaussianReactionMeasure n β lam z
  let P := Measure.pi fun _ : Fin N ↦ μ
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ Real.exp (-β * AHat u)
  have hg_meas : Measurable g :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hAHat)
  have hcomp_int (i : Fin N) : Integrable (fun U : Fin N → EuclideanSpace ℝ (Fin n) ↦ g (U i)) P :=
    (measurePreserving_eval (fun _ : Fin N ↦ μ) i).integrable_comp hg_meas.aestronglyMeasurable
      |>.mpr hInt
  have hcomp_eq (i : Fin N) : ∫ U, g (U i) ∂P = ∫ u, g u ∂μ := by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ μ) i
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      (hmp.map_eq.symm ▸ hg_meas.aestronglyMeasurable)]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empiricalGaussianNormSampleMean_def, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hcomp_int i]
  simp_rw [hcomp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  rfl

end GaussianNormalizationEstimation

/-! ### Part 4: Two-Dimensional Harmonic-Gaussian Pre-Computation Benchmark -/

section PrecomputationBenchmark

private lemma measurePreserving_vaddConst_euclideanHausdorffMeasure {d k : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (IsometryEquiv.vaddConst v) μHE[k] μHE[k] := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) := IsometryEquiv.vaddConst v
  refine ⟨e.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  have hpre : e ⁻¹' s = e.symm '' s := by
    ext x
    exact ⟨fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by
      rw [← hyx]; change e (e.symm y) ∈ s; rwa [e.apply_symm_apply]⟩
  have himg : e '' (e.symm '' s) = s := by
    ext x
    exact ⟨fun ⟨y, ⟨w, hw, hwy⟩, hyx⟩ ↦ by rwa [← hyx, ← hwy, e.apply_symm_apply],
      fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
  rw [Measure.map_apply e.continuous.measurable hs, hpre]
  have h1 : μHE[k] (e.symm '' s) ≤ μHE[k] s := by
    simpa using
      (e.symm.isometry.lipschitzWith.lipschitzOnWith (s := s)).euclideanHausdorffMeasure_image_le k
  have h2 : μHE[k] s ≤ μHE[k] (e.symm '' s) := by
    simpa [himg] using
      (e.isometry.lipschitzWith.lipschitzOnWith
        (s := e.symm '' s)).euclideanHausdorffMeasure_image_le k
  exact le_antisymm h1 h2

private lemma harmonic2D_precomp_aux :
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let ξ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let ξ := scalarReactionCoord ξ₀
    Integrable (boltzmannWeight 1 V) volume ∧
      LipschitzWith 1 ξ₀ ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖gradient ξ₀ x‖ = 1) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        fiberBoltzmannIntegral 1 V ξ z =
          Real.exp (-‖z‖ ^ 2 / 2) * fiberBoltzmannIntegral 1 V ξ 0) ∧
      0 < fiberBoltzmannIntegral 1 V ξ 0 := by
  dsimp only
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let ξ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let ξ := scalarReactionCoord ξ₀
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlint : ∫⁻ x, ENNReal.ofReal (boltzmannWeight 1 V x) = ENNReal.ofReal (2 * Real.pi) := by
    have hprob : (stdGaussian (EuclideanSpace ℝ (Fin 2))) univ = 1 := measure_univ
    rw [TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 2),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    have hexp (x : EuclideanSpace ℝ (Fin 2)) :
        (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) =
          (2 * Real.pi)⁻¹ * boltzmannWeight 1 V x := by
      have hcard : -(Fintype.card (Fin 2) : ℝ) / 2 = -1 := by norm_num
      rw [hcard, Real.rpow_neg_one, boltzmannWeight_apply]; dsimp only [V]; ring_nf
    simp_rw [hexp, ENNReal.ofReal_mul (inv_nonneg.mpr h2pi.le)] at hprob
    rw [lintegral_const_mul _ (measurable_boltzmannWeight 1 hV).ennreal_ofReal] at hprob
    calc ∫⁻ x, ENNReal.ofReal (boltzmannWeight 1 V x)
        = ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ x, ENNReal.ofReal (boltzmannWeight 1 V x)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul h2pi.le, mul_inv_cancel₀ h2pi.ne',
            ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [hprob, mul_one]
  have hInt : Integrable (boltzmannWeight 1 V) volume :=
    ⟨(measurable_boltzmannWeight 1 hV).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (boltzmannWeight_nonneg 1 V))).mpr
        (hlint ▸ ENNReal.ofReal_lt_top)⟩
  have hZ : partitionFunction 1 V = 2 * Real.pi := by
    have heq := congrArg ENNReal.toReal
      ((lintegral_ofReal_boltzmannWeight_eq hInt).symm.trans hlint)
    rwa [ENNReal.toReal_ofReal (partitionFunction_nonneg 1 V),
      ENNReal.toReal_ofReal h2pi.le] at heq
  have hξ₀_lip : LipschitzWith 1 ξ₀ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - y) 0
  have hLip : LipschitzWith 1 ξ := lipschitzWith_scalarReactionCoord hξ₀_lip
  have hgrad_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖gradient ξ₀ x‖ = 1 := by
    let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hp_eq : ξ₀ = p := rfl
    rw [← coareaJacobian_scalarReactionCoord_eq_norm_gradient, coareaJacobian_scalarReactionCoord,
      hp_eq, p.fderiv]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound p zero_le_one fun v ↦ by
        rw [one_mul, Real.norm_eq_abs]; exact PiLp.norm_apply_le v 0) ?_
    have hv : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp [PiLp.norm_single]
    calc (1 : ℝ) = ‖p (EuclideanSpace.single 0 1)‖ := by simp [p]
      _ ≤ ‖p‖ * ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ := p.le_opNorm _
      _ = ‖p‖ := by rw [hv, mul_one]
  have hJac (x : EuclideanSpace ℝ (Fin 2)) : coareaJacobian ξ x = 1 := by
    rw [coareaJacobian_scalarReactionCoord_eq_norm_gradient, hgrad_norm]
  have hform (z : EuclideanSpace ℝ (Fin 1)) :
      fiberBoltzmannIntegral 1 V ξ z =
        Real.exp (-‖z‖ ^ 2 / 2) * fiberBoltzmannIntegral 1 V ξ 0 := by
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (z 0)
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) := IsometryEquiv.vaddConst v
    have hmp := measurePreserving_vaddConst_euclideanHausdorffMeasure (k := 2 - 1) v
    have he_apply (x : EuclideanSpace ℝ (Fin 2)) : e x = v + x :=
      (IsometryEquiv.vaddConst_apply v x).trans ((vadd_eq_add x v).trans (add_comm x v))
    have hv0 : v 0 = z 0 := by simp [v]
    have hv1 : v 1 = 0 := by simp [v]
    have hpre : e ⁻¹' reactionLevelSet ξ z = reactionLevelSet ξ 0 := by
      ext x; simp only [mem_preimage, mem_reactionLevelSet, he_apply]
      constructor <;> intro h
      · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h
        simp only [ξ, ξ₀, scalarReactionCoord_apply, PiLp.add_apply, hv0] at h0
        have hx0 : x 0 = 0 := by simpa using h0
        ext i; fin_cases i; simp [ξ, ξ₀, scalarReactionCoord_apply, hx0]
      · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h
        simp only [ξ, ξ₀, scalarReactionCoord_apply] at h0
        have hx0 : x 0 = 0 := by simpa using h0
        ext i; fin_cases i; simp [ξ, ξ₀, scalarReactionCoord_apply, hv0, hx0]
    have hm_fib : MeasurableSet (reactionLevelSet ξ z) :=
      (measurableSet_singleton z).preimage hLip.continuous.measurable
    have hm_g : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (coareaJacobian ξ x)⁻¹ * boltzmannWeight 1 V x) :=
      (measurable_coareaJacobian ξ).inv.mul (measurable_boltzmannWeight 1 hV)
    conv_lhs => rw [fiberBoltzmannIntegral_apply, ← hmp.map_eq,
      setIntegral_map hm_fib hm_g.aestronglyMeasurable e.continuous.measurable.aemeasurable, hpre]
    rw [fiberBoltzmannIntegral_apply, ← integral_const_mul]
    refine setIntegral_congr_fun ((measurableSet_singleton 0).preimage hLip.continuous.measurable)
      fun x hx ↦ ?_
    have hx0 : x 0 = 0 := by
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (mem_reactionLevelSet.mp hx)
      simpa [ξ, ξ₀, scalarReactionCoord_apply] using h0
    have hz_sq : ‖z‖ ^ 2 = (z 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have hvx_sq : ‖e x‖ ^ 2 = (z 0) ^ 2 + ‖x‖ ^ 2 := by
      rw [he_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.add_apply, hv0, hv1, hx0, Real.norm_eq_abs, sq_abs]; ring
    rw [hJac (e x), hJac x, inv_one, one_mul, one_mul, boltzmannWeight_apply,
      boltzmannWeight_apply]; dsimp only [V]
    rw [hvx_sq, hz_sq, ← Real.exp_add]; congr 1; ring
  refine ⟨hInt, hξ₀_lip, hgrad_norm, hform, ?_⟩
  have hJ_ae : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x :=
    ae_of_all _ fun x ↦ by rw [hJac x]; exact zero_lt_one
  have htot := integral_fiberBoltzmannIntegral_eq_partitionFunction (by decide) hLip hJ_ae hInt
  have hfun_form : fiberBoltzmannIntegral 1 V ξ =
      fun u ↦ Real.exp (-‖u‖ ^ 2 / 2) * fiberBoltzmannIntegral 1 V ξ 0 := funext hform
  rw [hZ, hfun_form, integral_mul_const] at htot
  have hc0_nn : 0 ≤ fiberBoltzmannIntegral 1 V ξ 0 :=
    integral_nonneg fun x ↦ mul_nonneg (inv_nonneg.mpr (coareaJacobian_nonneg ξ x))
      (boltzmannWeight_nonneg 1 V x)
  rcases eq_or_lt_of_le hc0_nn with h0 | hpos
  · rw [← h0, mul_zero] at htot; linarith [Real.pi_pos]
  · exact hpos

/-- Non-degenerate continuum $(d, n) = (2, 1)$ harmonic-Gaussian sanity check instantiating
$\lambda \to \infty$ indirect normalization convergence, $\lambda \to \infty$ effective diffusion
pre-computation consistency, Harris recurrence and strong pathwise consistency of biased MALA
empirical diffusion estimators, the repaired Gaussian expectation identity for $N_\lambda(z)$, and
acceptance-ratio prefactor cancellation. -/
theorem harmonicGaussian_precomputation_benchmark (z z' : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let ξ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
    let ξ := scalarReactionCoord ξ₀
    let zv : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 z
    let zv' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 z'
    Tendsto (fun lam : ℝ ↦ indirectNormConst 1 V ξ lam zv) atTop
      (𝓝 (partitionFunction 1 V * marginalReactionPDF 1 V ξ zv)) ∧
      Tendsto (fun lam : ℝ ↦ approxEffectiveDiffusionSq 1 V ξ₀ lam z) atTop
        (𝓝 (effectiveDiffusionSq 1 V ξ₀ z)) ∧
      (∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac x₀)
        (biasedMALAKernel 1 V ξ 1 1 zv)
        (isMarkovKernel_biasedMALAKernel zero_lt_one zero_lt_one
          (((continuous_norm.pow 2).div_const 2).measurable)
          (measurable_scalarReactionCoord
            (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable)
          (measurable_biasedEMMean V ξ 1 1 zv))),
        Tendsto (fun N : ℕ ↦ empiricalEffectiveDiffusionSq ξ₀ N ω) atTop
          (𝓝 (approxEffectiveDiffusionSq 1 V ξ₀ 1 z))) ∧
      indirectNormConst 1 V ξ 1 zv = partitionFunction 1 V *
        ∫ u, Real.exp (-1 * freeEnergy 1 V ξ u) ∂(gaussianReactionMeasure 1 1 1 zv) ∧
      paperGaussianNormFormula 1 V ξ 1 zv' / paperGaussianNormFormula 1 V ξ 1 zv =
        indirectNormConst 1 V ξ 1 zv' / indirectNormConst 1 V ξ 1 zv := by
  dsimp only
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let ξ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let ξ := scalarReactionCoord ξ₀
  let zv : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 z
  let zv' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 z'
  obtain ⟨hInt, hξ₀_lip, hgrad_norm, hform, hc0_pos⟩ := harmonic2D_precomp_aux
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  have hξ₀_meas : Measurable ξ₀ := (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hLip : LipschitzWith 1 ξ := lipschitzWith_scalarReactionCoord hξ₀_lip
  have hJ : ∀ᵐ x ∂volume, 0 < ‖gradient ξ₀ x‖ :=
    ae_of_all _ fun x ↦ by rw [hgrad_norm x]; exact zero_lt_one
  have hJ_co : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x :=
    hJ.mono fun x hx ↦ by rwa [coareaJacobian_scalarReactionCoord_eq_norm_gradient]
  have hfib_cont : Continuous (fiberBoltzmannIntegral 1 V ξ) := by
    rw [funext hform]
    exact (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)).mul
      continuous_const
  have hfib_pos (u : EuclideanSpace ℝ (Fin 1)) : 0 < fiberBoltzmannIntegral 1 V ξ u := by
    rw [hform u]; exact mul_pos (Real.exp_pos _) hc0_pos
  have hdiff_eq_one (x : EuclideanSpace ℝ (Fin 2)) : effectiveDiffusionIntegrand ξ₀ x = 1 := by
    rw [effectiveDiffusionIntegrand_apply, hgrad_norm x, one_pow]
  have hDiffInt_vol : Integrable
      (fun x ↦ effectiveDiffusionIntegrand ξ₀ x * boltzmannWeight 1 V x) volume := by
    simp_rw [hdiff_eq_one, one_mul]; exact hInt
  have hDiff_fib_eq : (fun u ↦ ∫ x in reactionLevelSet ξ u,
      (coareaJacobian ξ x)⁻¹ * (effectiveDiffusionIntegrand ξ₀ x * boltzmannWeight 1 V x)
        ∂μHE[2 - 1]) = fiberBoltzmannIntegral 1 V ξ := by
    ext u; simp_rw [hdiff_eq_one, one_mul, fiberBoltzmannIntegral_apply]
  have hDiffInt_ind : Integrable (effectiveDiffusionIntegrand ξ₀)
      (indirectReconstructMeasure 1 V ξ 1 zv) := by
    have : IsProbabilityMeasure (indirectReconstructMeasure 1 V ξ 1 zv) :=
      isProbabilityMeasure_indirectReconstructMeasure
        (measurable_scalarReactionCoord hξ₀_meas) (by norm_num) hInt zv
    rw [show effectiveDiffusionIntegrand ξ₀ = fun _ ↦ (1 : ℝ) from funext hdiff_eq_one]
    exact integrable_const 1
  have hμ₀_pos : ∀ᵐ u ∂volume, 0 < marginalReactionPDF 1 V ξ u :=
    ae_of_all _ fun u ↦ mul_pos (inv_pos.mpr (partitionFunction_pos hInt)) (hfib_pos u)
  exact ⟨tendsto_indirectNormConst_atTop_mul_marginalReactionPDF zero_lt_one (by decide) hLip
      hJ_co hInt hfib_cont.continuousAt,
    tendsto_approxEffectiveDiffusionSq_atTop zero_lt_one (by decide) hξ₀_lip hJ hV hInt
      hfib_cont.continuousAt (hfib_pos zv) hDiffInt_vol
      (hDiff_fib_eq.symm ▸ hfib_cont.continuousAt),
    ae_tendsto_empiricalEffectiveDiffusionSq_biasedMALA zero_lt_one zero_lt_one zero_lt_one
      hV hξ₀_meas hInt hDiffInt_ind x₀,
    indirectNormConst_eq_mul_integral_freeEnergy_gaussian zero_lt_one
      zero_lt_one (by decide) hLip hJ_co hInt hμ₀_pos zv,
    paperGaussianNormFormula_div_eq_indirectNormConst_div zero_lt_one zero_lt_one (by decide) hLip
      hJ_co hInt zv zv'⟩

end PrecomputationBenchmark

end Papers.arxiv_2003_11962
