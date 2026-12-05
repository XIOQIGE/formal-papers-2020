module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovanni Samaey,
   "A micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals I: direct reconstruction", arXiv:2002.09324 (v1), https://arxiv.org/abs/2002.09324.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09324.EfficiencyCriterion
public import Papers.arxiv_2002_09324.MicroMacroKernel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Gaussian Non-Vacuity, Effective-Dynamics Comparison, and Finite-Sample Variance Witnesses

This companion module to `MicroMacroKernel.lean` and `EfficiencyCriterion.lean` provides
genuine-carrier non-vacuity and errata witnesses for `arXiv:2002.09324v1`:

1. **Exact-sampling Theorem 1 witness (`gaussian_exactSampling_witness`)**: instantiates
   `microMacroKernel` and all clauses of `\label{thm:convergence_mM-MCMC}` on the $d$-dimensional
   standard Gaussian target $\mu(x) = (2\pi)^{-d/2} \exp(-\frac{1}{2}\|x\|^2)$ with first-coordinate
   reaction map $\xi(x) = x_0$, exact coarse marginal $\bar{\mu}_0$, exact fiber reconstruction
   density $\bar{\nu}$, and independent coarse proposal $q_0(z, z') = \bar{\mu}_0(z')$, showing
   $\alpha_{CG} = 1$, $\alpha_F = 1$, and $\mathcal{K}_{mM}(x, \{x\}) = 0$ everywhere while the
   chain remains genuinely `IsAperiodicGeneral`.
2. **Effective-dynamics transition-density comparison (`ouEulerMaruyamaDensity`,
   `ouExactStepDensity`, `gaussianIndepProposal_ne_effectiveDynamics`)**: verifies that on the
   quadratic Gibbs potential ($\beta = 1$), the effective dynamics is the 1D Ornstein–Uhlenbeck SDE
   $dZ_t = -Z_t\,dt + \sqrt{2}\,dW_t$, and for every step size $\Delta t > 0$ the independent
   proposal $q_0(z, z') = \bar{\mu}_0(z')$ is distinct from both the exact time-discrete
   Ornstein–Uhlenbeck transition density and the Euler–Maruyama transition density, confirming that
   `gaussian_exactSampling_witness` satisfies 100% of the local hypotheses of Theorem 1.
3. **Genuine Gibbs + mM-MCMC finite-sample variance counterexample (`wideGaussianProposal`,
   `gibbs_microMacroKernel_paperCorrelationFactor_ne`)**: constructs a convergent (`IsMarkovKernel`,
   `Invariant`, `IsIrreducible`, `IsAperiodicGeneral`, `IsHarrisRecurrent`) mM-MCMC sampler on the
   1D quadratic Gibbs measure `gibbsMeasure 1 quadPotential` with variance-2 Gaussian coarse
   proposal `wideGaussianProposal` and coordinate observable $F(x) = x_0$, proving strictly positive
   lag-$n$ autocovariances for all $n \ge 1$ and hence
   `mcmcEstimatorVariance μ_G κ F N < inherentVariance μ_G F * paperCorrelationFactor μ_G κ F N / N`
   for every finite sample count $N \ge 1$.

## Main declarations

* `Papers.«arxiv-2002.09324».gaussianStdDensity`,
  `Papers.«arxiv-2002.09324».gaussianSliceDensity`,
  `Papers.«arxiv-2002.09324».gaussian_exactSampling_witness`.
* `Papers.«arxiv-2002.09324».ouEulerMaruyamaDensity`,
  `Papers.«arxiv-2002.09324».ouExactStepDensity`,
  `Papers.«arxiv-2002.09324».gaussianIndepProposal_ne_effectiveDynamics`.
* `Papers.«arxiv-2002.09324».wideGaussianProposal`,
  `Papers.«arxiv-2002.09324».gibbs_microMacroKernel_paperCorrelationFactor_ne`.

## Source correspondence

* `main.tex`:
  * `\label{thm:convergence_mM-MCMC}`, `\label{eq:effdyn}`: `gaussian_exactSampling_witness`,
    `ouEulerMaruyamaDensity`, `ouExactStepDensity`,
    `gaussianIndepProposal_ne_effectiveDynamics`.
  * `\label{subsec:effcriterion}`, `\label{eq:varF}`: `wideGaussianProposal`,
    `gibbs_microMacroKernel_paperCorrelationFactor_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2002_09324

open MeasureTheory Measure Filter ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Topology

section NonVacuityAndErrataWitnesses

/-- Normalized standard Gaussian density on $\mathbb{R}^d$. -/
noncomputable def gaussianStdDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))

/-- Exact Gaussian conditional fiber density on $\mathbb{R}^d$ given $z \in \mathbb{R}^1$. -/
noncomputable def gaussianSliceDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
    Real.exp (-(1 / 2 : ℝ) * (‖x‖ ^ 2 - (z 0) ^ 2)))

private lemma gaussian_exact_eq {d : ℕ} (hd : 0 < d) (y : EuclideanSpace ℝ (Fin d)) :
    gaussianStdDensity d y =
      gaussianStdDensity 1 (firstCoordRC hd y) * gaussianSliceDensity d y (firstCoordRC hd y) := by
  rw [gaussianStdDensity, gaussianStdDensity, gaussianSliceDensity,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpow : (Real.sqrt (2 * Real.pi))⁻¹ ^ d =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [hd1, pow_succ, mul_comm]
  have hnorm : ‖firstCoordRC hd y‖ ^ 2 = (y ⟨0, hd⟩) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, firstCoordRC_apply]
  rw [pow_one, hnorm, hpow, firstCoordRC_apply]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
        Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
          (Real.exp (-(1 / 2 : ℝ) * (y ⟨0, hd⟩) ^ 2) *
            Real.exp (-(1 / 2 : ℝ) * (‖y‖ ^ 2 - (y ⟨0, hd⟩) ^ 2))) := by
        rw [← Real.exp_add]
        congr 2
        ring
    _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (y ⟨0, hd⟩) ^ 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
            Real.exp (-(1 / 2 : ℝ) * (‖y‖ ^ 2 - (y ⟨0, hd⟩) ^ 2))) := by ring

private lemma gaussian_lintegral_eq_one {d : ℕ} :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), gaussianStdDensity d x = 1 := by
  have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hZ : gibbsPartitionFun (1 : ℝ) (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ d) := by
    simpa [div_one] using gibbsPartitionFun_quadPotential (d := d) zero_lt_one
  have hinv : ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d) =
      (gibbsPartitionFun (1 : ℝ) (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ))⁻¹ := by
    rw [hZ, inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos hpi2 d)]
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) := by fun_prop
  simp_rw [gaussianStdDensity, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hpi2.le) d)]
  rw [lintegral_const_mul _ hm, hinv]
  have hbody :
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) =
        gibbsPartitionFun (1 : ℝ) (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [gibbsPartitionFun_def]
    refine lintegral_congr fun x ↦ ?_
    rw [gibbsUnnormDensity_apply, quadPotential_apply]
    congr 2
    ring
  rw [hbody, ENNReal.inv_mul_cancel
    (by rw [hZ]; exact (ENNReal.ofReal_pos.mpr (pow_pos hpi2 d)).ne')
    (by rw [hZ]; exact ENNReal.ofReal_ne_top)]

private lemma sliceGaussian_fiber_lintegral {d : ℕ} (hd : 0 < d) (z : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), gaussianSliceDensity d x z
      ∂(rcCoareaMeasure (firstCoordRC hd) z) = 1 := by
  have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hz_eq : z = WithLp.toLp 2 fun _ : Fin 1 ↦ z 0 := by
    ext i; fin_cases i; rfl
  have hfx_ae : (fun x ↦ gaussianSliceDensity d x z) =ᵐ[rcCoareaMeasure (firstCoordRC hd) z]
      fun x ↦ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
        Real.exp ((1 / 2 : ℝ) * (z 0) ^ 2)) * gibbsUnnormDensity 1 quadPotential x := by
    filter_upwards [ae_rcCoareaMeasure_eq (isRegularReactionCoord_firstCoordRC hd).1 z] with x _
    rw [gaussianSliceDensity, gibbsUnnormDensity_apply, quadPotential_apply,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hq_m : Measurable (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [quadPotential_def]; fun_prop
  rw [lintegral_congr_ae hfx_ae, lintegral_const_mul _ (measurable_gibbsUnnormDensity 1 hq_m)]
  have hZ : gibbsPartitionFun (1 : ℝ) (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ d) := by
    simpa [div_one] using gibbsPartitionFun_quadPotential (d := d) zero_lt_one
  have hZ_ne0 : gibbsPartitionFun (1 : ℝ) (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) ≠ 0 := by
    rw [hZ]; exact (ENNReal.ofReal_pos.mpr (pow_pos hpi2 d)).ne'
  have hZ_top : gibbsPartitionFun (1 : ℝ) (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) ≠ ⊤ := by
    rw [hZ]; exact ENNReal.ofReal_ne_top
  have hfib_eq : ∫⁻ x, gibbsUnnormDensity 1 quadPotential x ∂(rcCoareaMeasure (firstCoordRC hd) z) =
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (z 0) ^ 2) *
        (Real.sqrt (2 * Real.pi)) ^ (d - 1)) := by
    have hm_real := rcMarginalDensity_quadPotential hd zero_lt_one (z 0)
    rw [rcMarginalDensity_apply, ← hz_eq] at hm_real
    have hmul_val : rcMarginalUnnormDensity 1 quadPotential (firstCoordRC hd) z =
        ENNReal.ofReal (Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * (z 0) ^ 2)) := by
      have hne_top : rcMarginalUnnormDensity 1 quadPotential (firstCoordRC hd) z ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.toReal_top] at hm_real
        have hpos : 0 < Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * (z 0) ^ 2) := by
          positivity
        exact hpos.ne (by simpa [div_one] using hm_real)
      rw [← ENNReal.ofReal_toReal hne_top, ← rcMarginalDensity_apply, hz_eq,
        rcMarginalDensity_quadPotential hd zero_lt_one (z 0)]
    have hfib := congrArg (gibbsPartitionFun 1 (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) * ·)
      hmul_val
    rw [rcMarginalUnnormDensity_apply, ← mul_assoc, ENNReal.mul_inv_cancel hZ_ne0 hZ_top, one_mul,
      hZ, ← ENNReal.ofReal_mul (pow_nonneg hpi2.le d)] at hfib
    rw [hfib]
    congr 1
    have hpow : (Real.sqrt (2 * Real.pi)) ^ d =
        Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi)) ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      conv_lhs => rw [hd1, pow_succ, mul_comm]
    have hinv : Real.sqrt (1 / (2 * Real.pi)) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    rw [hpow, hinv]
    calc Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi)) ^ (d - 1) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (z 0) ^ 2))
        = (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-(1 / 2 : ℝ) * (z 0) ^ 2) * (Real.sqrt (2 * Real.pi)) ^ (d - 1)) := by ring
      _ = Real.exp (-(1 / 2 : ℝ) * (z 0) ^ 2) * (Real.sqrt (2 * Real.pi)) ^ (d - 1) := by
          rw [mul_inv_cancel₀ hpi2.ne', one_mul]
  rw [hfib_eq, ← ENNReal.ofReal_mul (by positivity)]
  have hprod : ((Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) * Real.exp ((1 / 2 : ℝ) * (z 0) ^ 2)) *
      (Real.exp (-(1 / 2 : ℝ) * (z 0) ^ 2) * (Real.sqrt (2 * Real.pi)) ^ (d - 1)) = 1 := by
    calc ((Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) * Real.exp ((1 / 2 : ℝ) * (z 0) ^ 2)) *
          (Real.exp (-(1 / 2 : ℝ) * (z 0) ^ 2) * (Real.sqrt (2 * Real.pi)) ^ (d - 1))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) ^ (d - 1) *
            (Real.exp ((1 / 2 : ℝ) * (z 0) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (z 0) ^ 2)) := by
          rw [mul_pow]; ring
      _ = 1 := by
          rw [inv_mul_cancel₀ hpi2.ne', one_pow, one_mul, ← Real.exp_add,
            show (1 / 2 : ℝ) * (z 0) ^ 2 + -(1 / 2 : ℝ) * (z 0) ^ 2 = 0 by ring, Real.exp_zero]
  rw [hprod, ENNReal.ofReal_one]

private lemma gaussian_coarseAccept_eq_one {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin 1)) :
    coarseAcceptProb (gaussianStdDensity 1) (fun _ z' ↦ gaussianStdDensity 1 z')
      (firstCoordRC hd x) z = 1 := by
  have h0_pos : ∀ w, 0 < gaussianStdDensity 1 w := fun _ ↦
    ENNReal.ofReal_pos.mpr (mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) 1)
      (Real.exp_pos _))
  have h0_top : ∀ w, gaussianStdDensity 1 w ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  rw [coarseAcceptProb_apply,
    mhAcceptProb_of_mul_ne_zero (mul_ne_zero (h0_pos (firstCoordRC hd x)).ne' (h0_pos z).ne'),
    mul_comm (gaussianStdDensity 1 z) (gaussianStdDensity 1 (firstCoordRC hd x)),
    ENNReal.div_self (mul_ne_zero (h0_pos _).ne' (h0_pos _).ne')
      (ENNReal.mul_ne_top (h0_top _) (h0_top _)), min_self]

private lemma gaussian_proposal_lintegral_eq_one {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, microMacroProposalDensity (firstCoordRC hd) (gaussianStdDensity 1)
      (fun _ z' ↦ gaussianStdDensity 1 z') (gaussianSliceDensity d) x y = 1 := by
  have hξ_reg := isRegularReactionCoord_firstCoordRC hd
  have hμ0_m : Measurable (gaussianStdDensity 1) := by
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦
        (Real.sqrt (2 * Real.pi))⁻¹ ^ 1 * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by fun_prop
    exact hc.measurable.ennreal_ofReal
  have hq0_m : Measurable (Function.uncurry (fun _ z' : EuclideanSpace ℝ (Fin 1) ↦
      gaussianStdDensity 1 z')) := hμ0_m.comp measurable_snd
  have hν_m : Measurable (Function.uncurry (gaussianSliceDensity d)) := by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) ↦
        (Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
          Real.exp (-(1 / 2 : ℝ) * (‖p.1‖ ^ 2 - (p.2 0) ^ 2))) := by fun_prop
    exact hc.measurable.ennreal_ofReal
  have hq_m : Measurable (microMacroProposalDensity (firstCoordRC hd) (gaussianStdDensity 1)
      (fun _ z' ↦ gaussianStdDensity 1 z') (gaussianSliceDensity d) x) :=
    (measurable_uncurry_microMacroProposalDensity hξ_reg.1 hμ0_m hq0_m hν_m).of_uncurry_left
  rw [lintegral_eq_lintegral_rcCoareaMeasure hξ_reg hq_m]
  have hfib (z : EuclideanSpace ℝ (Fin 1)) :
      ∫⁻ x', microMacroProposalDensity (firstCoordRC hd) (gaussianStdDensity 1)
        (fun _ z' ↦ gaussianStdDensity 1 z') (gaussianSliceDensity d) x x'
        ∂(rcCoareaMeasure (firstCoordRC hd) z) = gaussianStdDensity 1 z := by
    have hae : ∀ᵐ x' ∂(rcCoareaMeasure (firstCoordRC hd) z),
        microMacroProposalDensity (firstCoordRC hd) (gaussianStdDensity 1)
          (fun _ z' ↦ gaussianStdDensity 1 z') (gaussianSliceDensity d) x x' =
          gaussianStdDensity 1 z * gaussianSliceDensity d x' z := by
      filter_upwards [ae_rcCoareaMeasure_eq hξ_reg.1 z] with x' hx'
      rw [microMacroProposalDensity_apply, hx', gaussian_coarseAccept_eq_one hd x z, one_mul,
        mul_comm]
    have hνz : Measurable (fun x' ↦ gaussianSliceDensity d x' z) := by
      have hc : Continuous fun x' : EuclideanSpace ℝ (Fin d) ↦
          (Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
            Real.exp (-(1 / 2 : ℝ) * (‖x'‖ ^ 2 - (z 0) ^ 2)) := by fun_prop
      exact hc.measurable.ennreal_ofReal
    have hl1 : ∫⁻ x', microMacroProposalDensity (firstCoordRC hd) (gaussianStdDensity 1)
          (fun _ z' ↦ gaussianStdDensity 1 z') (gaussianSliceDensity d) x x'
          ∂(rcCoareaMeasure (firstCoordRC hd) z) =
        ∫⁻ x', gaussianStdDensity 1 z * gaussianSliceDensity d x' z
          ∂(rcCoareaMeasure (firstCoordRC hd) z) := lintegral_congr_ae hae
    have hl2 : ∫⁻ x', gaussianStdDensity 1 z * gaussianSliceDensity d x' z
          ∂(rcCoareaMeasure (firstCoordRC hd) z) =
        gaussianStdDensity 1 z * ∫⁻ x', gaussianSliceDensity d x' z
          ∂(rcCoareaMeasure (firstCoordRC hd) z) := by
      simpa only using lintegral_const_mul (μ := rcCoareaMeasure (firstCoordRC hd) z)
        (gaussianStdDensity 1 z) hνz
    rw [hl1, hl2, sliceGaussian_fiber_lintegral hd z, mul_one]
  have hfib_fun : (fun z ↦ ∫⁻ x', microMacroProposalDensity (firstCoordRC hd) (gaussianStdDensity 1)
      (fun _ z' ↦ gaussianStdDensity 1 z') (gaussianSliceDensity d) x x'
      ∂(rcCoareaMeasure (firstCoordRC hd) z)) = gaussianStdDensity 1 := funext hfib
  rw [hfib_fun]
  exact gaussian_lintegral_eq_one

/-- **Positive witness & exact-sampling erratum witness for `\label{thm:convergence_mM-MCMC}`**:
for any $d \ge 1$, the standard $d$-dimensional Gaussian target
$\mu(x) = (2\pi)^{-d/2} \exp(-\frac{1}{2}\|x\|^2)$ with reaction coordinate $\xi(x) = x_0$,
exact coarse density $\bar{\mu}_0(z) = (2\pi)^{-1/2} \exp(-\frac{1}{2} z_0^2)$, exact fiber
reconstruction density
$\bar{\nu}(x \mid z) = (2\pi)^{-(d-1)/2} \exp(-\frac{1}{2}(\|x\|^2 - z_0^2))$,
and exact independent coarse proposal $q_0(z, z') = \bar{\mu}_0(z')$ (which is NOT the
effective overdamped Langevin transition kernel, since $q_0(z, \cdot)$ is $z$-independent with
unit variance whereas the exact Langevin step has mean $e^{-h} z$ and variance $1 - e^{-2h}$):
1. Satisfies every regularity, positivity, finiteness, and probability normalization condition of
   Theorem 1 (`IsMarkovKernel`, `Invariant`, `IsIrreducible`, `IsAperiodicGeneral`,
   `IsHarrisRecurrent`, and TV convergence).
2. Demonstrates the flaw in the source's contradiction proof of `(iv)`: $\alpha_{CG} = 1$ and
   $\alpha_F = 1$ everywhere, so the holding atom $\mathcal{K}_{mM}(x, \{x\}) = 0$ for every
   $x \in \mathbb{R}^d$, even though the chain is genuinely `IsAperiodicGeneral`. -/
theorem gaussian_exactSampling_witness (d : ℕ) (hd : 0 < d) :
    let ξ := firstCoordRC hd
    let μ := gaussianStdDensity d
    let μBar0 := gaussianStdDensity 1
    let q0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun _ z' ↦ μBar0 z'
    let νBar := gaussianSliceDensity d
    let K := microMacroKernel μ ξ μBar0 q0 νBar
    (∀ x x', coarseAcceptProb μBar0 q0 (ξ x) (ξ x') = 1) ∧
    (∀ x x', microAcceptProb μ ξ μBar0 νBar x x' = 1) ∧
    (∀ x, K x {x} = 0) ∧
    (∃ _ : IsMarkovKernel K,
      K.Invariant (normalizedDensityMeasure volume μ) ∧
      Kernel.IsIrreducible (normalizedDensityMeasure volume μ) K ∧
      K.IsAperiodicGeneral ∧
      K.IsHarrisRecurrent (normalizedDensityMeasure volume μ) ∧
      (∀ x₀, Tendsto (fun k : ℕ ↦ tvDist ((K ^ k) x₀) (normalizedDensityMeasure volume μ))
        atTop (𝓝 0))) := by
  intro ξ μ μBar0 q0 νBar K
  have hξ_reg : IsRegularReactionCoord ξ := isRegularReactionCoord_firstCoordRC hd
  have hμ_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      (Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by fun_prop
  have hμ0_cont : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦
      (Real.sqrt (2 * Real.pi))⁻¹ ^ 1 * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by fun_prop
  have hν_cont : Continuous (Function.uncurry fun x : EuclideanSpace ℝ (Fin d) ↦
      fun z : EuclideanSpace ℝ (Fin 1) ↦
        (Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
          Real.exp (-(1 / 2 : ℝ) * (‖x‖ ^ 2 - (z 0) ^ 2))) := by
    change Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) ↦
      (Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) * Real.exp (-(1 / 2 : ℝ) * (‖p.1‖ ^ 2 - (p.2 0) ^ 2))
    fun_prop
  have hμ_m : Measurable μ := hμ_cont.measurable.ennreal_ofReal
  have hμ0_m : Measurable μBar0 := hμ0_cont.measurable.ennreal_ofReal
  have hq0_m : Measurable (Function.uncurry q0) := hμ0_m.comp measurable_snd
  have hν_m : Measurable (Function.uncurry νBar) := hν_cont.measurable.ennreal_ofReal
  have hμ_pos : ∀ x, 0 < μ x := fun _ ↦ ENNReal.ofReal_pos.mpr (by positivity)
  have hμ_top : ∀ x, μ x ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have h0_pos : ∀ z, 0 < μBar0 z := fun _ ↦ ENNReal.ofReal_pos.mpr (by positivity)
  have h0_top : ∀ z, μBar0 z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hq0_pos : ∀ z z', 0 < q0 z z' := fun _ z' ↦ h0_pos z'
  have hq0_top : ∀ z z', q0 z z' ≠ ⊤ := fun _ _ ↦ ENNReal.ofReal_ne_top
  have hν_pos : ∀ y, 0 < νBar y (ξ y) := fun _ ↦ ENNReal.ofReal_pos.mpr (by positivity)
  have hν_top : ∀ y, νBar y (ξ y) ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hcg_one : ∀ x x', coarseAcceptProb μBar0 q0 (ξ x) (ξ x') = 1 :=
    fun x x' ↦ gaussian_coarseAccept_eq_one hd x (ξ x')
  have hα_one : ∀ x x', microAcceptProb μ ξ μBar0 νBar x x' = 1 :=
    fun x x' ↦ microAcceptProb_eq_one_of_exact (gaussian_exact_eq hd)
      (fun y ↦ h0_pos (ξ y)) (fun y ↦ h0_top (ξ y))
      hν_pos hν_top x x'
  have hμ_int : ∫⁻ x, μ x = 1 := gaussian_lintegral_eq_one
  have hq0_int : ∀ z, ∫⁻ z', q0 z z' = 1 := fun _ ↦ gaussian_lintegral_eq_one (d := 1)
  have hν_int : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) = 1 :=
    fun z ↦ sliceGaussian_fiber_lintegral hd z
  have hq_int : ∀ x, ∫⁻ y, microMacroProposalDensity ξ μBar0 q0 νBar x y = 1 :=
    fun x ↦ gaussian_proposal_lintegral_eq_one hd x
  have hdiag0 : ∀ x, K x {x} = 0 := by
    intro x
    dsimp only [K]
    have hsing : (volume : Measure (EuclideanSpace ℝ (Fin d))) {x} = 0 := by
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
      exact @measure_singleton _ _ (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (Measure.IsAddHaarMeasure.nullSingletonClass volume) x
    rw [microMacroKernel_apply' hμ_m hξ_reg.1 hμ0_m hq0_m hq0_top hν_m hν_top x
        (measurableSet_singleton x),
      setLIntegral_measure_zero {x} _ hsing, zero_add,
      Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply, one_mul,
      lintegral_congr (fun y ↦ by rw [hα_one x y, one_mul]), hq_int x, tsub_self]
  have hμ_cpt : ∀ ⦃L : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact L → L.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ L, ENNReal.ofReal m ≤ μ x ∧ μ x ≤ ENNReal.ofReal M := by
    intro L hL hne
    obtain ⟨m, hm, M, hM, hbd⟩ := exists_pos_bdd_on_isCompact_of_continuous_pos hμ_cont
      (fun x ↦ by positivity) hL hne
    exact ⟨m, hm, M, hM, fun x hx ↦
      ⟨ENNReal.ofReal_le_ofReal (hbd x hx).1, ENNReal.ofReal_le_ofReal (hbd x hx).2⟩⟩
  have hξ0 : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩ :=
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨0, hd⟩
  have h0_cpt : ∀ ⦃L : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact L → L.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ L,
        ENNReal.ofReal m ≤ μBar0 (ξ x) ∧ μBar0 (ξ x) ≤ ENNReal.ofReal M := by
    intro L hL hne
    have hξc : Continuous ξ :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ hξ0)
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt (2 * Real.pi))⁻¹ ^ 1 * Real.exp (-(1 / 2 : ℝ) * ‖ξ x‖ ^ 2) :=
      hμ0_cont.comp hξc
    obtain ⟨m, hm, M, hM, hbd⟩ := exists_pos_bdd_on_isCompact_of_continuous_pos hcont
      (fun x ↦ by positivity) hL hne
    exact ⟨m, hm, M, hM, fun x hx ↦
      ⟨ENNReal.ofReal_le_ofReal (hbd x hx).1, ENNReal.ofReal_le_ofReal (hbd x hx).2⟩⟩
  have hν_cpt : ∀ ⦃L : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact L → L.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ L,
        ENNReal.ofReal m ≤ νBar x (ξ x) ∧ νBar x (ξ x) ≤ ENNReal.ofReal M := by
    intro L hL hne
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
          Real.exp (-(1 / 2 : ℝ) * (‖x‖ ^ 2 - (x ⟨0, hd⟩) ^ 2)) := by fun_prop
    have hcont' : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt (2 * Real.pi))⁻¹ ^ (d - 1) *
          Real.exp (-(1 / 2 : ℝ) * (‖x‖ ^ 2 - (ξ x 0) ^ 2)) := hcont
    obtain ⟨m, hm, M, hM, hbd⟩ := exists_pos_bdd_on_isCompact_of_continuous_pos hcont'
      (fun x ↦ by positivity) hL hne
    exact ⟨m, hm, M, hM, fun x hx ↦
      ⟨ENNReal.ofReal_le_ofReal (hbd x hx).1, ENNReal.ofReal_le_ofReal (hbd x hx).2⟩⟩
  have hq0_cpt : ∀ ⦃L : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact L → L.Nonempty →
      ∃ ε > (0 : ℝ), ∀ x ∈ L, ∀ y ∈ L, ENNReal.ofReal ε ≤ q0 (ξ x) (ξ y) := by
    intro L hL hne
    obtain ⟨m, hm, _, _, hbd⟩ := h0_cpt hL hne
    exact ⟨m, hm, fun _ _ y hy ↦ (hbd y hy).1⟩
  have hμ_int_top : ∫⁻ x, μ x ≠ ⊤ := by rw [hμ_int]; exact ENNReal.one_ne_top
  have h0_pos_im : ∀ z ∈ rcImage ξ, 0 < μBar0 z := fun z _ ↦ h0_pos z
  have hq0_pos_im : ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, 0 < q0 z z' := fun z _ z' _ ↦ hq0_pos z z'
  have hmk : IsMarkovKernel K := isMarkovKernel_microMacroKernel hμ_m hξ_reg hμ0_m hq0_m hq0_top
    hν_m hν_top (fun z ↦ (hν_int z).le) (fun z ↦ (hq0_int z).le)
  have hinv := invariant_microMacroKernel hμ_m hμ_top hξ_reg hμ0_m h0_pos_im h0_top hq0_m hq0_top
    hν_m hν_pos hν_top (fun z ↦ (hν_int z).le) (fun z ↦ (hq0_int z).le)
  have hirr := isIrreducible_microMacroKernel hμ_m hμ_pos hμ_top hξ_reg.1 hμ0_m h0_pos_im h0_top
    hq0_m hq0_pos_im hq0_top hν_m hν_pos hν_top
  have hap := isAperiodicGeneral_microMacroKernel hμ_m hμ_pos hμ_top hξ_reg hμ0_m h0_pos_im h0_top
    hq0_m hq0_pos_im hq0_top hν_m hν_pos hν_top (fun z ↦ (hν_int z).le) (fun z ↦ (hq0_int z).le)
  have hhar := isHarrisRecurrent_microMacroKernel hμ_m hμ_pos hμ_top (hμ_int ▸ zero_lt_one)
    hμ_int_top hξ_reg hμ0_m h0_pos_im h0_top hq0_m hq0_pos_im hq0_top hν_m hν_pos hν_top
    (fun z ↦ (hν_int z).le) (fun z ↦ (hq0_int z).le)
  have htv : ∀ x₀,
      Tendsto (fun k : ℕ ↦ tvDist ((K ^ k) x₀) (normalizedDensityMeasure volume μ))
        atTop (𝓝 0) :=
    fun x₀ ↦ tendsto_tvDist_pow_microMacroKernel hμ_m hμ_top hμ_int_top hξ_reg
      hμ0_m h0_pos_im h0_top hq0_m hq0_pos_im hq0_top hν_m hν_pos hν_top
      (fun z ↦ (hν_int z).le) (fun z ↦ (hq0_int z).le) hμ_cpt h0_cpt hν_cpt hq0_cpt x₀
  exact ⟨hcg_one, hα_one, hdiag0, hmk, hinv, hirr, hap, hhar, htv⟩

/-! ### Effective Ornstein–Uhlenbeck Transition Density Comparison -/

/-- Euler–Maruyama step transition density for the 1D Ornstein–Uhlenbeck effective dynamics
$dZ_t = -Z_t\,dt + \sqrt{2}\,dW_t$ (`\label{eq:effdyn}` on `quadPotential` at $\beta = 1$):
Gaussian density in $z'$ with mean $(1 - \Delta t)\,z_0$ and variance $2 \Delta t$. -/
noncomputable def ouEulerMaruyamaDensity (Δt : ℝ) (z z' : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (4 * Real.pi * Δt))⁻¹ *
    Real.exp (-(z' 0 - (1 - Δt) * z 0) ^ 2 / (4 * Δt)))

/-- Exact time-discrete transition density for the 1D Ornstein–Uhlenbeck effective dynamics
$dZ_t = -Z_t\,dt + \sqrt{2}\,dW_t$ (`\label{eq:effdyn}` on `quadPotential` at $\beta = 1$):
Gaussian density in $z'$ with mean $e^{-\Delta t}\,z_0$ and variance $1 - e^{-2 \Delta t}$. -/
noncomputable def ouExactStepDensity (Δt : ℝ) (z z' : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * Δt))))⁻¹ *
    Real.exp (-(z' 0 - Real.exp (-Δt) * z 0) ^ 2 / (2 * (1 - Real.exp (-2 * Δt)))))

/-- **Verification of the local hypothesis of Theorem 1 (`\label{thm:convergence_mM-MCMC}`) on
`gaussian_exactSampling_witness`**:
for every dimension $d \ge 1$ and quadratic Gibbs potential `quadPotential` ($\beta = 1$) with
reaction coordinate $\xi = \text{firstCoordRC}$, the effective dynamics has drift
`effectiveDriftIto 1 quadPotential ξ (z) = -z` and unit diffusion `effectiveDiffusionSq = 1`
(the 1D Ornstein–Uhlenbeck SDE $dZ_t = -Z_t\,dt + \sqrt{2}\,dW_t$). Moreover, for every step size
$\Delta t > 0$, the independent Gaussian coarse proposal
$q_0(z, z') = \text{gaussianStdDensity } 1\ z'$ is distinct from **both** the exact time-discrete
Ornstein–Uhlenbeck transition density `ouExactStepDensity Δt` and the Euler–Maruyama transition
density `ouEulerMaruyamaDensity Δt`. -/
theorem gaussianIndepProposal_ne_effectiveDynamics (d : ℕ) (hd : 0 < d) {Δt : ℝ}
    (hΔt : 0 < Δt) :
    let ξ := firstCoordRC hd
    let q0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
      fun _ z' ↦ gaussianStdDensity 1 z'
    (∀ u : ℝ,
      effectiveDriftIto 1 quadPotential ξ (WithLp.toLp 2 fun _ : Fin 1 ↦ u) 0 = -u ∧
      effectiveDiffusionSq 1 quadPotential ξ (WithLp.toLp 2 fun _ : Fin 1 ↦ u) = 1) ∧
    q0 ≠ ouExactStepDensity Δt ∧
    q0 ≠ ouEulerMaruyamaDensity Δt := by
  intro ξ q0
  have hq0_tr (z : EuclideanSpace ℝ (Fin 1)) : (q0 z 0).toReal = (Real.sqrt (2 * Real.pi))⁻¹ := by
    dsimp only [q0]; rw [gaussianStdDensity]
    simp only [pow_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.exp_zero, mul_one]
    exact ENNReal.toReal_ofReal (by positivity)
  have hz0 : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := rfl
  refine ⟨fun u ↦ ⟨effectiveDriftIto_quadPotential hd zero_lt_one u,
      effectiveDiffusionSq_quadPotential hd zero_lt_one u⟩, ?_, ?_⟩
  · intro heq
    have hexp_lt : Real.exp (-2 * Δt) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hvar_pos : 0 < 1 - Real.exp (-2 * Δt) := by linarith
    have hrhs : (ouExactStepDensity Δt 0 0).toReal =
        (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * Δt))))⁻¹ := by
      rw [ouExactStepDensity, hz0, mul_zero, sub_self, zero_pow two_ne_zero, neg_zero, zero_div,
        Real.exp_zero, mul_one]
      exact ENNReal.toReal_ofReal (by positivity)
    have htr := congrArg ENNReal.toReal (congr_fun₂ heq 0 0)
    rw [hq0_tr 0, hrhs, inv_inj] at htr
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) htr
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have h1 : 1 = 1 - Real.exp (-2 * Δt) :=
      mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
    linarith [Real.exp_pos (-2 * Δt)]
  · intro heq
    have hrhs : (ouEulerMaruyamaDensity Δt 0 0).toReal = (Real.sqrt (4 * Real.pi * Δt))⁻¹ := by
      rw [ouEulerMaruyamaDensity, hz0, mul_zero, sub_self, zero_pow two_ne_zero, neg_zero,
        zero_div, Real.exp_zero, mul_one]
      exact ENNReal.toReal_ofReal (by positivity)
    have htr := congrArg ENNReal.toReal (congr_fun₂ heq 0 0)
    rw [hq0_tr 0, hrhs, inv_inj] at htr
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) htr
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hdt : Δt = 1 / 2 := by nlinarith [Real.pi_pos]
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hrhs1 : (ouEulerMaruyamaDensity Δt e₁ 0).toReal =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 8 : ℝ)) := by
      have he1 : e₁ 0 = 1 := rfl
      rw [ouEulerMaruyamaDensity, hdt, hz0, he1,
        show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring,
        show -(0 - (1 - 1 / 2 : ℝ) * 1) ^ 2 / (4 * (1 / 2 : ℝ)) = -(1 / 8 : ℝ) by ring]
      exact ENNReal.toReal_ofReal (by positivity)
    have htr1 := congrArg ENNReal.toReal (congr_fun₂ heq e₁ 0)
    rw [hq0_tr e₁, hrhs1] at htr1
    have hexp1 : 1 = Real.exp (-(1 / 8 : ℝ)) :=
      mul_left_cancel₀ (by positivity : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0) (by simpa using htr1)
    have hexp_lt : Real.exp (-(1 / 8 : ℝ)) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith

/-! ### Genuine Gibbs + mM-MCMC Finite-Sample Variance Counterexample -/

/-- Variance-2 centered Gaussian macroscopic proposal density on $\mathbb{R}^1$:
$q_0(z, z') = (4\pi)^{-1/2} \exp(-\frac{1}{4}\|z'\|^2)$. -/
noncomputable def wideGaussianProposal (_z z' : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * ‖z'‖ ^ 2))

private lemma gaussianStd1_pos (w : EuclideanSpace ℝ (Fin 1)) : 0 < gaussianStdDensity 1 w :=
  ENNReal.ofReal_pos.mpr (by positivity)

private lemma gaussianStd1_ne_top (w : EuclideanSpace ℝ (Fin 1)) : gaussianStdDensity 1 w ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private lemma wideGaussian_pos (u v : EuclideanSpace ℝ (Fin 1)) : 0 < wideGaussianProposal u v :=
  ENNReal.ofReal_pos.mpr (by positivity)

private lemma wideGaussian_ne_top (u v : EuclideanSpace ℝ (Fin 1)) :
    wideGaussianProposal u v ≠ ⊤ := ENNReal.ofReal_ne_top

private lemma gaussianSlice1_pos (u z : EuclideanSpace ℝ (Fin 1)) :
    0 < gaussianSliceDensity 1 u z := ENNReal.ofReal_pos.mpr (by positivity)

private lemma gaussianSlice1_ne_top (u z : EuclideanSpace ℝ (Fin 1)) :
    gaussianSliceDensity 1 u z ≠ ⊤ := ENNReal.ofReal_ne_top

private lemma measurable_gaussianStdDensity_one : Measurable (gaussianStdDensity 1) := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦
      (Real.sqrt (2 * Real.pi))⁻¹ ^ 1 * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := by fun_prop
  exact hc.measurable.ennreal_ofReal

private lemma measurable_uncurry_wideGaussianProposal :
    Measurable (Function.uncurry wideGaussianProposal) := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * ‖p.2‖ ^ 2) := by fun_prop
  exact hc.measurable.ennreal_ofReal

private lemma measurable_uncurry_gaussianSliceDensity_one :
    Measurable (Function.uncurry (gaussianSliceDensity 1)) := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (Real.sqrt (2 * Real.pi))⁻¹ ^ (1 - 1) *
        Real.exp (-(1 / 2 : ℝ) * (‖p.1‖ ^ 2 - (p.2 0) ^ 2)) := by fun_prop
  exact hc.measurable.ennreal_ofReal

private lemma wideGaussianProposal_lintegral_eq_one (z : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ z' : EuclideanSpace ℝ (Fin 1), wideGaussianProposal z z' = 1 := by
  have hpi4 : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hZ := gibbsPartitionFun_quadPotential (d := 1) (β := (1 / 2 : ℝ)) (by norm_num)
  rw [pow_one, show (2 * Real.pi / (1 / 2 : ℝ)) = 4 * Real.pi by ring] at hZ
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2))) := by fun_prop
  simp_rw [wideGaussianProposal, ENNReal.ofReal_mul (inv_nonneg.mpr hpi4.le)]
  rw [lintegral_const_mul _ hm]
  have hbody : ∫⁻ x : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) =
      gibbsPartitionFun (1 / 2 : ℝ) (quadPotential : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    rw [gibbsPartitionFun_def]
    refine lintegral_congr fun x ↦ ?_
    rw [gibbsUnnormDensity_apply, quadPotential_apply]; congr 2; ring
  rw [hbody, hZ, ENNReal.ofReal_inv_of_pos hpi4,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpi4).ne' ENNReal.ofReal_ne_top]

private lemma gibbsMeasure_one_quadPotential_eq :
    gibbsMeasure 1 (quadPotential : EuclideanSpace ℝ (Fin 1) → ℝ) =
      normalizedDensityMeasure volume (gaussianStdDensity 1) := by
  have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hZ : gibbsPartitionFun (1 : ℝ) (quadPotential : EuclideanSpace ℝ (Fin 1) → ℝ) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
    simpa [div_one, pow_one] using gibbsPartitionFun_quadPotential (d := 1) zero_lt_one
  have hZ_pos : 0 < gibbsPartitionFun (1 : ℝ) (quadPotential : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    rw [hZ]; exact ENNReal.ofReal_pos.mpr hpi2
  rw [gibbsMeasure_eq_withDensity hZ_pos, normalizedDensityMeasure_def,
    gaussian_lintegral_eq_one, inv_one, one_smul]
  congr 1; funext x
  rw [gibbsDensity_apply, hZ, ENNReal.toReal_ofReal hpi2.le, quadPotential_apply,
    gaussianStdDensity, pow_one]
  congr 1; congr 2; ring

private lemma microAcceptProb_one_eq_one (x y : EuclideanSpace ℝ (Fin 1)) :
    microAcceptProb (gaussianStdDensity 1) (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
      (gaussianSliceDensity 1) x y = 1 :=
  microAcceptProb_eq_one_of_exact (gaussian_exact_eq zero_lt_one)
    (fun _ ↦ gaussianStd1_pos _) (fun _ ↦ gaussianStd1_ne_top _)
    (fun u ↦ gaussianSlice1_pos u _) (fun u ↦ gaussianSlice1_ne_top u _) x y

private lemma wideGaussian_proposalDensity_eq (x y : EuclideanSpace ℝ (Fin 1)) :
    microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
      wideGaussianProposal (gaussianSliceDensity 1) x y =
    coarseAcceptProb (gaussianStdDensity 1) wideGaussianProposal x y *
      wideGaussianProposal x y := by
  have hy : ‖y‖ ^ 2 = (y 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hsl : gaussianSliceDensity 1 y (firstCoordRC zero_lt_one y) = 1 := by
    rw [gaussianSliceDensity, Nat.sub_self, pow_zero, one_mul, firstCoordRC_apply,
      show (⟨0, zero_lt_one⟩ : Fin 1) = 0 from rfl, hy, sub_self, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one]
  have hid (w : EuclideanSpace ℝ (Fin 1)) : firstCoordRC zero_lt_one w = w := by
    ext i; fin_cases i; rfl
  rw [microMacroProposalDensity_apply, hsl, one_mul, hid x, hid y]

private lemma wideGaussian_kernel_apply (u : EuclideanSpace ℝ (Fin 1)) :
    microMacroKernel (gaussianStdDensity 1) (firstCoordRC zero_lt_one)
      (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1) u =
    volume.withDensity (microMacroProposalDensity (firstCoordRC zero_lt_one)
      (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1) u) +
    (1 - ∫⁻ x', microMacroProposalDensity (firstCoordRC zero_lt_one)
      (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1) u x') •
      Measure.dirac u :=
  microMacroKernel_apply_of_exact measurable_gaussianStdDensity_one
    (isRegularReactionCoord_firstCoordRC (d := 1) zero_lt_one).1
    measurable_gaussianStdDensity_one measurable_uncurry_wideGaussianProposal wideGaussian_ne_top
    measurable_uncurry_gaussianSliceDensity_one (fun w ↦ gaussianSlice1_ne_top w _)
    (gaussian_exact_eq zero_lt_one) (fun _ ↦ gaussianStd1_pos _) (fun _ ↦ gaussianStd1_ne_top _)
    (fun w ↦ gaussianSlice1_pos w _) u

private lemma wideGaussian_proposalDensity_even_right (x y : EuclideanSpace ℝ (Fin 1)) :
    microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
      wideGaussianProposal (gaussianSliceDensity 1) x (-y) =
    microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
      wideGaussianProposal (gaussianSliceDensity 1) x y := by
  rw [wideGaussian_proposalDensity_eq, wideGaussian_proposalDensity_eq]
  have hμ : gaussianStdDensity 1 (-y) = gaussianStdDensity 1 y := by simp [gaussianStdDensity]
  have hq1 : wideGaussianProposal x (-y) = wideGaussianProposal x y := by
    simp [wideGaussianProposal]
  rw [hq1]; congr 1
  rw [coarseAcceptProb_apply, coarseAcceptProb_apply,
    mhAcceptProb_of_mul_ne_zero
      (mul_ne_zero (gaussianStd1_pos x).ne' (wideGaussian_pos x (-y)).ne'),
    mhAcceptProb_of_mul_ne_zero (mul_ne_zero (gaussianStd1_pos x).ne' (wideGaussian_pos x y).ne'),
    hμ, hq1]; rfl

private lemma wideGaussian_rejection_even (x : EuclideanSpace ℝ (Fin 1)) :
    (1 - ∫⁻ y, microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
      wideGaussianProposal (gaussianSliceDensity 1) (-x) y).toReal =
    (1 - ∫⁻ y, microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
      wideGaussianProposal (gaussianSliceDensity 1) x y).toReal := by
  congr 2; refine lintegral_congr fun y ↦ ?_
  rw [wideGaussian_proposalDensity_eq, wideGaussian_proposalDensity_eq]
  have hμ : gaussianStdDensity 1 (-x) = gaussianStdDensity 1 x := by simp [gaussianStdDensity]
  have hq2 : wideGaussianProposal y (-x) = wideGaussianProposal y x := by
    simp [wideGaussianProposal]
  congr 1
  rw [coarseAcceptProb_apply, coarseAcceptProb_apply,
    mhAcceptProb_of_mul_ne_zero (mul_ne_zero (gaussianStd1_pos (-x)).ne'
      (wideGaussian_pos (-x) y).ne'),
    mhAcceptProb_of_mul_ne_zero (mul_ne_zero (gaussianStd1_pos x).ne' (wideGaussian_pos x y).ne'),
    hμ, hq2]; rfl

private lemma wideGaussian_rejection_pos (x : EuclideanSpace ℝ (Fin 1)) :
    0 < (1 - ∫⁻ y, microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
      wideGaussianProposal (gaussianSliceDensity 1) x y).toReal := by
  let qAcc := microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
    wideGaussianProposal (gaussianSliceDensity 1) x
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {y | ‖x‖ + 2 < ‖y‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 ![‖x‖ + 3], ?_⟩
    have hsq : ‖(WithLp.toLp 2 ![‖x‖ + 3] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = (‖x‖ + 3) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; rfl
    change ‖x‖ + 2 < ‖(WithLp.toLp 2 ![‖x‖ + 3] : EuclideanSpace ℝ (Fin 1))‖
    nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 ![‖x‖ + 3] : EuclideanSpace ℝ (Fin 1))]
  have hcg_lt : ∀ y ∈ U, coarseAcceptProb (gaussianStdDensity 1) wideGaussianProposal x y < 1 := by
    intro y hy
    have hy_gt : ‖x‖ + 2 < ‖y‖ := hy
    rw [coarseAcceptProb_apply, mhAcceptProb_of_mul_ne_zero
      (mul_ne_zero (gaussianStd1_pos x).ne' (wideGaussian_pos x y).ne'), min_lt_iff]
    right; refine ENNReal.div_lt_of_lt_mul ?_
    rw [one_mul, gaussianStdDensity, gaussianStdDensity, wideGaussianProposal,
      wideGaussianProposal, pow_one,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hexp_lt : Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2 + -(1 / 4 : ℝ) * ‖x‖ ^ 2) <
        Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2 + -(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
      refine Real.exp_lt_exp.mpr ?_
      have : ‖x‖ ^ 2 < ‖y‖ ^ 2 := by nlinarith [norm_nonneg x]
      linarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2) *
            ((Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (4 * Real.pi))⁻¹) *
            Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2 + -(1 / 4 : ℝ) * ‖x‖ ^ 2) := by
          rw [Real.exp_add]; ring
      _ < ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (4 * Real.pi))⁻¹) *
            Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2 + -(1 / 4 : ℝ) * ‖y‖ ^ 2) :=
          mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) *
            ((Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) := by
          rw [Real.exp_add]; ring
  have hqAcc_m : Measurable qAcc :=
    (measurable_uncurry_microMacroProposalDensity
      (isRegularReactionCoord_firstCoordRC (d := 1) zero_lt_one).1
      measurable_gaussianStdDensity_one measurable_uncurry_wideGaussianProposal
      measurable_uncurry_gaussianSliceDensity_one).of_uncurry_left
  have hqm : Measurable (wideGaussianProposal x) :=
    measurable_uncurry_wideGaussianProposal.of_uncurry_left
  have hdiff_pos : 0 < ∫⁻ y, (wideGaussianProposal x y - qAcc y) := by
    have hm : Measurable (fun y ↦ wideGaussianProposal x y - qAcc y) := hqm.sub hqAcc_m
    rw [lintegral_pos_iff_support hm]
    refine (hU_open.measure_pos volume hU_ne).trans_le (measure_mono fun y hy ↦ ?_)
    rw [Function.mem_support, ne_eq, tsub_eq_zero_iff_le, not_le]
    dsimp only [qAcc]; rw [wideGaussian_proposalDensity_eq]
    conv_rhs => rw [← one_mul (wideGaussianProposal x y)]
    exact ENNReal.mul_lt_mul_left (wideGaussian_pos x y).ne' (wideGaussian_ne_top x y)
      (hcg_lt y hy)
  have hle : ∀ y, qAcc y ≤ wideGaussianProposal x y := fun y ↦ by
    dsimp only [qAcc]; rw [wideGaussian_proposalDensity_eq]
    conv_rhs => rw [← one_mul (wideGaussianProposal x y)]
    exact mul_le_mul_left (mhAcceptProb_le_one _ _ _ _) _
  have hadd : (∫⁻ y, qAcc y) + ∫⁻ y, (wideGaussianProposal x y - qAcc y) = 1 := by
    rw [← lintegral_add_left hqAcc_m,
      lintegral_congr fun y ↦ add_tsub_cancel_of_le (hle y),
      wideGaussianProposal_lintegral_eq_one x]
  have hlt1 : (∫⁻ y, qAcc y) < 1 := by
    by_contra hge
    have h1 : ∫⁻ y, qAcc y = 1 := le_antisymm (hadd ▸ le_self_add) (not_lt.mp hge)
    rw [h1] at hadd
    exact hdiff_pos.ne'
      ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (hadd.trans (add_zero 1).symm))
  exact ENNReal.toReal_pos (tsub_pos_of_lt hlt1).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

private lemma integrable_euclidean1_of_real {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {ψ : ℝ → ℝ} (hφ_c : Continuous φ) (hψ : Integrable ψ volume)
    (heq : ∀ t : ℝ, φ (WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)) = ψ t) :
    Integrable φ volume := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 1)).comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  rw [← hmp.map_eq, integrable_map_measure (hmp.map_eq.symm ▸ hφ_c.aestronglyMeasurable)
    hmp.measurable.aemeasurable]
  exact hψ.congr (Eventually.of_forall fun t ↦ (heq t).symm)

private lemma memLp_coord_gaussian :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) 2
      (normalizedDensityMeasure volume (gaussianStdDensity 1)) := by
  have hF_c : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  rw [memLp_two_iff_integrable_sq hF_c.measurable.aestronglyMeasurable,
    integrable_normalizedDensityMeasure_iff measurable_gaussianStdDensity_one
      (gaussian_lintegral_eq_one ▸ zero_lt_one)
      (gaussian_lintegral_eq_one ▸ ENNReal.one_ne_top)]
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (gaussianStdDensity 1 x).toReal * (x 0) ^ 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (gaussianStdDensity 1 x).toReal * (x 0) ^ 2) =
        fun x ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) * (x 0) ^ 2 := by
      funext x; rw [gaussianStdDensity, pow_one, ENNReal.toReal_ofReal (by positivity)]
    rw [hfun]; fun_prop
  refine integrable_euclidean1_of_real hc
    ((integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)).const_mul (Real.sqrt (2 * Real.pi))⁻¹) fun t ↦ ?_
  have ht : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t 0 = t := rfl
  rw [gaussianStdDensity, pow_one, ENNReal.toReal_ofReal (by positivity),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Real.rpow_two]
  change ((Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t 0) ^ 2)) *
      ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t 0) ^ 2 = _
  rw [ht]; ring

private lemma integral_coord_gaussian_eq_zero :
    ∫ x : EuclideanSpace ℝ (Fin 1), x 0
      ∂(normalizedDensityMeasure volume (gaussianStdDensity 1)) = 0 := by
  rw [integral_normalizedDensityMeasure volume measurable_gaussianStdDensity_one
    (gaussian_lintegral_eq_one ▸ ENNReal.one_ne_top)]
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (gaussianStdDensity 1 x).toReal * x 0
  have hneg : ∫ x, f (-x) = ∫ x, f x := integral_neg_eq_self f volume
  have hf_odd : ∀ x, f (-x) = -f x := fun x ↦ by
    dsimp only [f]
    have hμ : gaussianStdDensity 1 (-x) = gaussianStdDensity 1 x := by simp [gaussianStdDensity]
    have hx : (-x) 0 = -(x 0) := rfl
    rw [hμ, hx, mul_neg]
  simp_rw [hf_odd, integral_neg] at hneg
  have h0 : ∫ x, f x = 0 := by linarith
  change (∫ x, f x) / _ = 0
  rw [h0, zero_div]

private lemma gaussianStd1_measure_gt_one_pos :
    0 < normalizedDensityMeasure volume (gaussianStdDensity 1) {x | 1 < x 0} := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < x 0}
  have hS_open : IsOpen S :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hS_ne : S.Nonempty := ⟨WithLp.toLp 2 ![2], by change (1 : ℝ) < 2; norm_num⟩
  rw [normalizedDensityMeasure_apply _ _ hS_open.measurableSet, gaussian_lintegral_eq_one,
    inv_one, one_mul, setLIntegral_pos_iff measurable_gaussianStdDensity_one]
  have hsupp : Function.support (gaussianStdDensity 1) = Set.univ := by
    ext x; simp [(gaussianStd1_pos x).ne']
  rw [hsupp, Set.univ_inter]
  exact hS_open.measure_pos volume hS_ne

private lemma inherentVariance_coord_gaussian_pos :
    0 < inherentVariance (normalizedDensityMeasure volume (gaussianStdDensity 1))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  let μ := normalizedDensityMeasure volume (gaussianStdDensity 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedDensityMeasure
    (gaussian_lintegral_eq_one ▸ zero_lt_one) (gaussian_lintegral_eq_one ▸ ENNReal.one_ne_top)
  rw [inherentVariance_pos_iff memLp_coord_gaussian]
  intro hae
  rw [gibbsExpectation_apply, integral_coord_gaussian_eq_zero] at hae
  refine gaussianStd1_measure_gt_one_pos.ne' (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae))
  change ¬ (x 0 = 0)
  have hx1 : 1 < x 0 := hx
  linarith

private lemma integrable_wideGaussian_step_of_linear_bound
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg_m : Measurable g)
    (hg_bd : ∀ y, |g y| ≤ |y 0|) (u : EuclideanSpace ℝ (Fin 1)) :
    Integrable g (microMacroKernel (gaussianStdDensity 1) (firstCoordRC zero_lt_one)
      (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1) u) := by
  have hq_le_wide : ∀ y, microMacroProposalDensity (firstCoordRC zero_lt_one)
      (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1) u y ≤
      wideGaussianProposal u y := fun y ↦ by
    rw [wideGaussian_proposalDensity_eq]
    conv_rhs => rw [← one_mul (wideGaussianProposal u y)]
    exact mul_le_mul_left (mhAcceptProb_le_one _ _ _ _) _
  have hwide_coord : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|)
      (volume.withDensity (wideGaussianProposal u)) := by
    have hqm : Measurable (wideGaussianProposal u) :=
      measurable_uncurry_wideGaussianProposal.of_uncurry_left
    have hcoord : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (volume.withDensity (wideGaussianProposal u)) := by
      rw [integrable_withDensity_iff hqm (ae_of_all _ fun y ↦ (wideGaussian_ne_top u y).lt_top)]
      have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦
          y 0 * (wideGaussianProposal u y).toReal) := by
        have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * (wideGaussianProposal u y).toReal) =
            fun y ↦ y 0 * ((Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2)) := by
          funext y; rw [wideGaussianProposal, ENNReal.toReal_ofReal (by positivity)]
        rw [hfun]; fun_prop
      refine integrable_euclidean1_of_real hc
        ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
          (Real.sqrt (4 * Real.pi))⁻¹) fun t ↦ ?_
      have ht : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t 0 = t := rfl
      rw [wideGaussianProposal, ENNReal.toReal_ofReal (by positivity),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      change ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t 0) * ((Real.sqrt (4 * Real.pi))⁻¹ *
        Real.exp (-(1 / 4 : ℝ) * ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t 0) ^ 2)) = _
      rw [ht]; ring
    exact hcoord.norm
  have hwide_g : Integrable g (volume.withDensity (wideGaussianProposal u)) :=
    hwide_coord.mono' hg_m.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact hg_bd y)
  rw [wideGaussian_kernel_apply u]
  exact (hwide_g.mono_measure (withDensity_mono (Eventually.of_forall hq_le_wide))).add_measure
    ((integrable_dirac (by simp)).smul_measure (tsub_le_self.trans_lt ENNReal.one_lt_top).ne)

private lemma wideGaussian_step_integral_odd
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg_m : Measurable g)
    (hg_bd : ∀ y, |g y| ≤ |y 0|) (hg_odd : ∀ y, g (-y) = -g y)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ∫ y : EuclideanSpace ℝ (Fin 1), g y
      ∂(microMacroKernel (gaussianStdDensity 1) (firstCoordRC zero_lt_one)
        (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1) x) =
    (1 - ∫⁻ y : EuclideanSpace ℝ (Fin 1),
      microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
        wideGaussianProposal (gaussianSliceDensity 1) x y).toReal * g x := by
  have hg_int := integrable_wideGaussian_step_of_linear_bound hg_m hg_bd x
  rw [wideGaussian_kernel_apply x] at hg_int ⊢
  rw [integral_add_measure (integrable_add_measure.mp hg_int).1
    (integrable_add_measure.mp hg_int).2]
  have hq_m : Measurable (microMacroProposalDensity (firstCoordRC zero_lt_one)
      (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1) x) :=
    (measurable_uncurry_microMacroProposalDensity
      (isRegularReactionCoord_firstCoordRC (d := 1) zero_lt_one).1
      measurable_gaussianStdDensity_one measurable_uncurry_wideGaussianProposal
      measurable_uncurry_gaussianSliceDensity_one).of_uncurry_left
  have hq_top : ∀ y, microMacroProposalDensity (firstCoordRC zero_lt_one)
      (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1) x y < ⊤ :=
    fun y ↦ (microMacroProposalDensity_ne_top wideGaussian_ne_top
      (fun w ↦ gaussianSlice1_ne_top w _) x y).lt_top
  have hacc_zero : ∫ y : EuclideanSpace ℝ (Fin 1), g y
      ∂(volume.withDensity (microMacroProposalDensity (firstCoordRC zero_lt_one)
        (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1) x)) = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_m (ae_of_all _ hq_top)]
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
      (microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
        wideGaussianProposal (gaussianSliceDensity 1) x y).toReal • g y
    have hneg : ∫ y, f (-y) = ∫ y, f y := integral_neg_eq_self f volume
    have hf_odd : ∀ y, f (-y) = -f y := fun y ↦ by
      dsimp only [f]
      rw [wideGaussian_proposalDensity_even_right x y, hg_odd y, smul_eq_mul, smul_eq_mul, mul_neg]
    change ∫ y, f y = 0
    simp_rw [hf_odd, integral_neg] at hneg
    linarith
  rw [hacc_zero, zero_add, integral_smul_measure, integral_dirac, smul_eq_mul]

private lemma lagAutocovariance_wideGaussian_pos (n : ℕ) :
    let μ_G := gibbsMeasure 1 (quadPotential : EuclideanSpace ℝ (Fin 1) → ℝ)
    let κ := microMacroKernel (gaussianStdDensity 1) (firstCoordRC zero_lt_one)
      (gaussianStdDensity 1) wideGaussianProposal (gaussianSliceDensity 1)
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    have : IsMarkovKernel κ := isMarkovKernel_microMacroKernel
      measurable_gaussianStdDensity_one (isRegularReactionCoord_firstCoordRC zero_lt_one)
      measurable_gaussianStdDensity_one measurable_uncurry_wideGaussianProposal
      wideGaussian_ne_top measurable_uncurry_gaussianSliceDensity_one
      (fun y ↦ gaussianSlice1_ne_top y _)
      (fun z ↦ (sliceGaussian_fiber_lintegral zero_lt_one z).le)
      (fun z ↦ (wideGaussianProposal_lintegral_eq_one z).le)
    0 < lagAutocovariance μ_G κ F n := by
  intro μ_G κ F hmk
  have hξ_reg := isRegularReactionCoord_firstCoordRC (d := 1) zero_lt_one
  have hμ_eq : μ_G = normalizedDensityMeasure volume (gaussianStdDensity 1) :=
    gibbsMeasure_one_quadPotential_eq
  have hprob : IsProbabilityMeasure μ_G := by
    rw [hμ_eq]
    exact isProbabilityMeasure_normalizedDensityMeasure
      (gaussian_lintegral_eq_one ▸ zero_lt_one) (gaussian_lintegral_eq_one ▸ ENNReal.one_ne_top)
  have hinv : κ.Invariant μ_G := by
    rw [hμ_eq]
    exact invariant_microMacroKernel measurable_gaussianStdDensity_one gaussianStd1_ne_top hξ_reg
      measurable_gaussianStdDensity_one (fun z _ ↦ gaussianStd1_pos z) gaussianStd1_ne_top
      measurable_uncurry_wideGaussianProposal wideGaussian_ne_top
      measurable_uncurry_gaussianSliceDensity_one (fun y ↦ gaussianSlice1_pos y _)
      (fun y ↦ gaussianSlice1_ne_top y _)
      (fun z ↦ (sliceGaussian_fiber_lintegral zero_lt_one z).le)
      (fun z ↦ (wideGaussianProposal_lintegral_eq_one z).le)
  have hF_m : Measurable F := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hF_mem : MemLp F 2 μ_G := by rw [hμ_eq]; exact memLp_coord_gaussian
  have hexp0 : gibbsExpectation μ_G F = 0 := by
    rw [gibbsExpectation_apply, hμ_eq]; exact integral_coord_gaussian_eq_zero
  let r : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    (1 - ∫⁻ y, microMacroProposalDensity (firstCoordRC zero_lt_one) (gaussianStdDensity 1)
      wideGaussianProposal (gaussianSliceDensity 1) x y).toReal
  have hr_m : Measurable r :=
    (measurable_const.sub ((measurable_uncurry_microMacroProposalDensity hξ_reg.1
      measurable_gaussianStdDensity_one measurable_uncurry_wideGaussianProposal
      measurable_uncurry_gaussianSliceDensity_one).lintegral_prod_right')).ennreal_toReal
  have hr_pos : ∀ x, 0 < r x := wideGaussian_rejection_pos
  have hr_le : ∀ x, r x ≤ 1 := fun _ ↦ ENNReal.toReal_mono ENNReal.one_ne_top tsub_le_self
  let gpow : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun m x ↦ (r x) ^ m * F x
  have hgpow_m (m : ℕ) : Measurable (gpow m) := (hr_m.pow_const m).mul hF_m
  have hgpow_bd (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : |gpow m x| ≤ |x 0| := by
    dsimp only [gpow, F]; rw [abs_mul, abs_of_nonneg (pow_nonneg (hr_pos x).le m)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hr_pos x).le (hr_le x))
  have hgpow_odd (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : gpow m (-x) = -gpow m x := by
    dsimp only [gpow, F, r]
    have hx : (-x) 0 = -(x 0) := rfl
    rw [wideGaussian_rejection_even x, hx, mul_neg]
  have hgpow_mem (m : ℕ) : MemLp (gpow m) 2 μ_G := by
    have hrm_top : MemLp (fun x ↦ r x ^ m) ⊤ μ_G :=
      memLp_top_of_bound (hr_m.pow_const m).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hr_pos x).le m)]
          exact pow_le_one₀ (hr_pos x).le (hr_le x))
    simpa [gpow, mul_comm] using hF_mem.fun_mul hrm_top
  let P := markovChainLaw μ_G κ
  have hmp_eval (k : ℕ) : MeasurePreserving (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ ω k) P μ_G :=
    ⟨measurable_pi_apply k,
      (Measure.markovChainLaw_map_eval μ_G κ k).trans (Kernel.Invariant.pow_comp hinv k)⟩
  have hstep_P (k m : ℕ) :
      ∫ ω, gpow m (ω (k + 1)) * F (ω 0) ∂P = ∫ ω, gpow (m + 1) (ω k) * F (ω 0) ∂P := by
    let π_k : (ℕ → EuclideanSpace ℝ (Fin 1)) → (Fin (k + 1) → EuclideanSpace ℝ (Fin 1)) :=
      fun ω i ↦ ω i.1
    have hπ_m : Measurable π_k := by fun_prop
    have hp_m : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ (π_k ω, ω (k + 1))) :=
      hπ_m.prodMk (measurable_pi_apply (k + 1))
    have hlast : Measurable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin 1) ↦ w (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    let κ_last := κ.comap (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin 1) ↦ w (Fin.last k)) hlast
    have hpair : P.map (fun ω ↦ (π_k ω, ω (k + 1))) = (P.map π_k) ⊗ₘ κ_last :=
      markovChainLaw_map_prefix_succ_eq_compProd (ν := μ_G) (κ := κ) k
    let H : (Fin (k + 1) → EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun q ↦ gpow m q.2 * F (q.1 0)
    have hH_m : Measurable H :=
      ((hgpow_m m).comp measurable_snd).mul
        (hF_m.comp ((measurable_pi_apply 0).comp measurable_fst))
    have hH_int : Integrable H ((P.map π_k) ⊗ₘ κ_last) := by
      rw [← hpair]
      exact (integrable_map_measure (hpair.symm ▸ hH_m.aestronglyMeasurable) hp_m.aemeasurable).mpr
        (((hgpow_mem m).comp_measurePreserving (hmp_eval (k + 1))).integrable_mul
          (hF_mem.comp_measurePreserving (hmp_eval 0)))
    have h1 : ∫ ω, gpow m (ω (k + 1)) * F (ω 0) ∂P = ∫ q, H q ∂((P.map π_k) ⊗ₘ κ_last) := by
      change ∫ ω, H (π_k ω, ω (k + 1)) ∂P = _
      rw [← hpair, integral_map hp_m.aemeasurable (hpair.symm ▸ hH_m.aestronglyMeasurable)]
    rw [h1, Measure.integral_compProd hH_int]
    have hinner (w : Fin (k + 1) → EuclideanSpace ℝ (Fin 1)) :
        ∫ y, H (w, y) ∂(κ_last w) = gpow (m + 1) (w (Fin.last k)) * F (w 0) := by
      dsimp only [H, κ_last]; rw [Kernel.comap_apply, integral_mul_const]
      have hstep := wideGaussian_step_integral_odd (hgpow_m m) (hgpow_bd m) (hgpow_odd m)
        (w (Fin.last k))
      change (∫ y, gpow m y ∂(κ (w (Fin.last k)))) * F (w 0) = _
      rw [hstep]; dsimp only [gpow, r]; ring
    simp_rw [hinner]
    have hG_m : Measurable (fun w : Fin (k + 1) → EuclideanSpace ℝ (Fin 1) ↦
        gpow (m + 1) (w (Fin.last k)) * F (w 0)) :=
      ((hgpow_m (m + 1)).comp hlast).mul (hF_m.comp (measurable_pi_apply 0))
    exact integral_map hπ_m.aemeasurable hG_m.aestronglyMeasurable
  have hind : ∀ j m : ℕ,
      ∫ ω, gpow m (ω j) * F (ω 0) ∂P = ∫ ω, gpow (m + j) (ω 0) * F (ω 0) ∂P := by
    intro j; induction j with
    | zero => intro m; simp
    | succ j ih => intro m; rw [hstep_P j m, ih (m + 1), show m + 1 + j = m + (j + 1) by omega]
  have hlag_eq : lagAutocovariance μ_G κ F n = ∫ x, (r x) ^ n * (F x) ^ 2 ∂μ_G := by
    rw [lagAutocovariance_apply, hexp0]; simp only [sub_zero]
    have hg0 : (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ F (ω n) * F (ω 0)) =
        fun ω ↦ gpow 0 (ω n) * F (ω 0) := by funext ω; simp [gpow]
    rw [hg0, hind n 0, zero_add]
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (r x) ^ n * (F x) ^ 2
    have hφ_m : Measurable φ := (hr_m.pow_const n).mul (hF_m.pow_const 2)
    have hcomp : (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ gpow n (ω 0) * F (ω 0)) =
        fun ω ↦ φ (ω 0) := by funext ω; dsimp only [gpow, φ]; ring
    rw [hcomp, ← (hmp_eval 0).map_eq, integral_map (hmp_eval 0).measurable.aemeasurable
      ((hmp_eval 0).map_eq.symm ▸ hφ_m.aestronglyMeasurable)]
  rw [hlag_eq]
  have hφ_int : Integrable (fun x ↦ (r x) ^ n * (F x) ^ 2) μ_G :=
    ((hgpow_mem n).integrable_mul hF_mem).congr (Eventually.of_forall fun x ↦ by
      simp only [Pi.mul_apply, gpow]; ring)
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ mul_nonneg (pow_nonneg (hr_pos x).le n) (sq_nonneg _)) hφ_int]
  have hμS_pos : 0 < μ_G {x | 1 < x 0} := by rw [hμ_eq]; exact gaussianStd1_measure_gt_one_pos
  refine hμS_pos.trans_le (measure_mono fun x hx ↦ ?_)
  rw [Function.mem_support]
  have hx1 : 1 < x 0 := hx
  exact (mul_pos (pow_pos (hr_pos x) n) (sq_pos_of_pos (by dsimp only [F]; linarith))).ne'

/-- **Genuine Gibbs + mM-MCMC Finite-Sample Variance Counterexample (`\label{eq:varF}`, Section 5.1
of `arXiv:2002.09324v1`)**:
on the 1D quadratic Gibbs measure `μ_G = gibbsMeasure 1 quadPotential` with reaction coordinate
`ξ = firstCoordRC zero_lt_one`, exact coarse density `μBar0 = gaussianStdDensity 1`, unit fiber
density `νBar = gaussianSliceDensity 1`, variance-2 Gaussian coarse proposal
`wideGaussianProposal`, and coordinate observable $F(x) = x_0$:
1. `μ_G` is a probability measure (`IsProbabilityMeasure μ_G`) and
   `κ = microMacroKernel (gaussianStdDensity 1) ξ μBar0 wideGaussianProposal νBar` is a stationary,
   $\mu_G$-irreducible, aperiodic, Harris-recurrent Markov kernel (`IsMarkovKernel κ`,
   `κ.Invariant μ_G`, `Kernel.IsIrreducible μ_G κ`, `κ.IsAperiodicGeneral`,
   `κ.IsHarrisRecurrent μ_G`).
2. `F ∈ L²(μ_G)` (`MemLp F 2 μ_G`), `gibbsExpectation μ_G F = 0`, and
   `0 < inherentVariance μ_G F`.
3. Every lag-$n$ autocovariance (`1 ≤ n`) is strictly positive:
   `0 < lagAutocovariance μ_G κ F n`.
4. Consequently, for **every** finite sample count $N \ge 1$, the unweighted formula
   `inherentVariance μ_G F * paperCorrelationFactor μ_G κ F N / N` strictly overestimates the true
   finite-sample estimator variance `mcmcEstimatorVariance μ_G κ F N` (and in particular is unequal
   to `mcmcEstimatorVariance μ_G κ F N`). -/
theorem gibbs_microMacroKernel_paperCorrelationFactor_ne :
    let μ_G := gibbsMeasure 1 (quadPotential : EuclideanSpace ℝ (Fin 1) → ℝ)
    let ξ := firstCoordRC (d := 1) zero_lt_one
    let μBar0 := gaussianStdDensity 1
    let νBar := gaussianSliceDensity 1
    let κ := microMacroKernel (gaussianStdDensity 1) ξ μBar0 wideGaussianProposal νBar
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    IsProbabilityMeasure μ_G ∧
    ∃ inst : IsMarkovKernel κ,
      κ.Invariant μ_G ∧
      Kernel.IsIrreducible μ_G κ ∧
      κ.IsAperiodicGeneral ∧
      κ.IsHarrisRecurrent μ_G ∧
      MemLp F 2 μ_G ∧
      gibbsExpectation μ_G F = 0 ∧
      0 < inherentVariance μ_G F ∧
      (∀ n : ℕ, 1 ≤ n → 0 < @lagAutocovariance _ _ μ_G κ inst F n) ∧
      (∀ N : ℕ, 1 ≤ N →
        @mcmcEstimatorVariance _ _ μ_G κ inst F N <
          inherentVariance μ_G F * @paperCorrelationFactor _ _ μ_G κ inst F N / (N : ℝ) ∧
        inherentVariance μ_G F * @paperCorrelationFactor _ _ μ_G κ inst F N / (N : ℝ) ≠
          @mcmcEstimatorVariance _ _ μ_G κ inst F N) := by
  intro μ_G ξ μBar0 νBar κ F
  have hξ_reg := isRegularReactionCoord_firstCoordRC (d := 1) zero_lt_one
  have hμ_eq : μ_G = normalizedDensityMeasure volume μBar0 := gibbsMeasure_one_quadPotential_eq
  have hprob : IsProbabilityMeasure μ_G := by
    rw [hμ_eq]
    exact isProbabilityMeasure_normalizedDensityMeasure
      (gaussian_lintegral_eq_one ▸ zero_lt_one) (gaussian_lintegral_eq_one ▸ ENNReal.one_ne_top)
  let inst : IsMarkovKernel κ := isMarkovKernel_microMacroKernel
    measurable_gaussianStdDensity_one hξ_reg measurable_gaussianStdDensity_one
    measurable_uncurry_wideGaussianProposal wideGaussian_ne_top
    measurable_uncurry_gaussianSliceDensity_one (fun y ↦ gaussianSlice1_ne_top y _)
    (fun z ↦ (sliceGaussian_fiber_lintegral zero_lt_one z).le)
    (fun z ↦ (wideGaussianProposal_lintegral_eq_one z).le)
  have hinv : κ.Invariant μ_G := by
    rw [hμ_eq]
    exact invariant_microMacroKernel measurable_gaussianStdDensity_one gaussianStd1_ne_top hξ_reg
      measurable_gaussianStdDensity_one (fun z _ ↦ gaussianStd1_pos z) gaussianStd1_ne_top
      measurable_uncurry_wideGaussianProposal wideGaussian_ne_top
      measurable_uncurry_gaussianSliceDensity_one (fun y ↦ gaussianSlice1_pos y _)
      (fun y ↦ gaussianSlice1_ne_top y _)
      (fun z ↦ (sliceGaussian_fiber_lintegral zero_lt_one z).le)
      (fun z ↦ (wideGaussianProposal_lintegral_eq_one z).le)
  have hirr : Kernel.IsIrreducible μ_G κ := by
    rw [hμ_eq]
    exact isIrreducible_microMacroKernel measurable_gaussianStdDensity_one gaussianStd1_pos
      gaussianStd1_ne_top hξ_reg.1 measurable_gaussianStdDensity_one (fun z _ ↦ gaussianStd1_pos z)
      gaussianStd1_ne_top measurable_uncurry_wideGaussianProposal
      (fun z _ z' _ ↦ wideGaussian_pos z z') wideGaussian_ne_top
      measurable_uncurry_gaussianSliceDensity_one (fun y ↦ gaussianSlice1_pos y _)
      (fun y ↦ gaussianSlice1_ne_top y _)
  have hap : κ.IsAperiodicGeneral :=
    isAperiodicGeneral_microMacroKernel measurable_gaussianStdDensity_one gaussianStd1_pos
      gaussianStd1_ne_top hξ_reg measurable_gaussianStdDensity_one (fun z _ ↦ gaussianStd1_pos z)
      gaussianStd1_ne_top measurable_uncurry_wideGaussianProposal
      (fun z _ z' _ ↦ wideGaussian_pos z z') wideGaussian_ne_top
      measurable_uncurry_gaussianSliceDensity_one (fun y ↦ gaussianSlice1_pos y _)
      (fun y ↦ gaussianSlice1_ne_top y _)
      (fun z ↦ (sliceGaussian_fiber_lintegral zero_lt_one z).le)
      (fun z ↦ (wideGaussianProposal_lintegral_eq_one z).le)
  have hhar : κ.IsHarrisRecurrent μ_G := by
    rw [hμ_eq]
    exact isHarrisRecurrent_microMacroKernel measurable_gaussianStdDensity_one gaussianStd1_pos
      gaussianStd1_ne_top (gaussian_lintegral_eq_one ▸ zero_lt_one)
      (gaussian_lintegral_eq_one ▸ ENNReal.one_ne_top) hξ_reg measurable_gaussianStdDensity_one
      (fun z _ ↦ gaussianStd1_pos z) gaussianStd1_ne_top measurable_uncurry_wideGaussianProposal
      (fun z _ z' _ ↦ wideGaussian_pos z z') wideGaussian_ne_top
      measurable_uncurry_gaussianSliceDensity_one (fun y ↦ gaussianSlice1_pos y _)
      (fun y ↦ gaussianSlice1_ne_top y _)
      (fun z ↦ (sliceGaussian_fiber_lintegral zero_lt_one z).le)
      (fun z ↦ (wideGaussianProposal_lintegral_eq_one z).le)
  have hF_mem : MemLp F 2 μ_G := by rw [hμ_eq]; exact memLp_coord_gaussian
  have hexp0 : gibbsExpectation μ_G F = 0 := by
    rw [gibbsExpectation_apply, hμ_eq]; exact integral_coord_gaussian_eq_zero
  have hvar_pos : 0 < inherentVariance μ_G F := by
    rw [hμ_eq]; exact inherentVariance_coord_gaussian_pos
  have hlag_pos : ∀ n : ℕ, 1 ≤ n → 0 < lagAutocovariance μ_G κ F n :=
    fun n _ ↦ lagAutocovariance_wideGaussian_pos n
  refine ⟨hprob, inst, hinv, hirr, hap, hhar, hF_mem, hexp0, hvar_pos, hlag_pos, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbart := mcmcEstimatorVariance_eq_bartlett hinv hF_mem hvar_pos.ne' hN
  have hlt_corr : bartlettCorrelationFactor μ_G κ F N < paperCorrelationFactor μ_G κ F N := by
    rw [bartlettCorrelationFactor_apply, paperCorrelationFactor_apply]
    have hsplit : ∑ n ∈ Finset.Icc 1 N, lagAutocovariance μ_G κ F n =
        (∑ n ∈ Finset.Ico 1 N, lagAutocovariance μ_G κ F n) + lagAutocovariance μ_G κ F N := by
      have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_succ_top hN]
    rw [hsplit]
    have hle_sum : ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * lagAutocovariance μ_G κ F n ≤
        ∑ n ∈ Finset.Ico 1 N, lagAutocovariance μ_G κ F n :=
      Finset.sum_le_sum fun n hn ↦ mul_le_of_le_one_left
        (hlag_pos n (Finset.mem_Ico.mp hn).1).le
        (sub_le_self 1 (div_nonneg (Nat.cast_nonneg n) hN_pos.le))
    have hsum_lt : ∑ n ∈ Finset.Ico 1 N, (1 - (n : ℝ) / (N : ℝ)) * lagAutocovariance μ_G κ F n <
        (∑ n ∈ Finset.Ico 1 N, lagAutocovariance μ_G κ F n) + lagAutocovariance μ_G κ F N := by
      linarith [hlag_pos N hN]
    linarith [mul_lt_mul_of_pos_left hsum_lt (div_pos zero_lt_two hvar_pos)]
  have hlt_var : mcmcEstimatorVariance μ_G κ F N <
      inherentVariance μ_G F * paperCorrelationFactor μ_G κ F N / (N : ℝ) := by
    rw [hbart]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt_corr hvar_pos) hN_pos
  exact ⟨hlt_var, hlt_var.ne'⟩

end NonVacuityAndErrataWitnesses

end Papers.arxiv_2002_09324
