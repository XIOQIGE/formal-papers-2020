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

public import Papers.arxiv_2003_11962.ReactionCoordinates

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Two-Dimensional Harmonic-Gaussian Benchmarks and Eq. (12) Unit-Mass Counterexample

This module provides concrete non-degenerate continuum instantiations on $(d, n) = (2, 1)$ for the
co-area free-energy and direct-reconstruction micro-macro MCMC theorems of
`Papers.arxiv_2003_11962.ReactionCoordinates`, together with a compiling counterexample showing
that the literal uncomplemented transition expression in `\eqref{eq:mMtransitionkernel}`
(`main2.tex`, lines 186–190) assigns total mass $2 \ne 1$.

## Main declarations

* `Papers.arxiv_2003_11962.harmonicPotential2D`,
  `Papers.arxiv_2003_11962.firstCoord2D`,
  `Papers.arxiv_2003_11962.harmonicGaussian_directMMKernel_benchmark`,
  `Papers.arxiv_2003_11962.paperUncomplementedDirectMMMeasure`,
  `Papers.arxiv_2003_11962.paperUncomplementedDirectMMMeasure_univ_ne_one_harmonic`.

## Source correspondence

* `main2.tex`:
  * , , `\eqref{eq:mMtransitionkernel}` (lines 186–190):
    `harmonicGaussian_directMMKernel_benchmark`, `paperUncomplementedDirectMMMeasure`,
    `paperUncomplementedDirectMMMeasure_univ_ne_one_harmonic`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2003_11962

/-! ### Two-Dimensional Harmonic-Gaussian Benchmarks and Erratum Counterexample -/

section HarmonicBenchmark

/-- Benchmark quadratic potential $V(x) = \frac{1}{2}\lVert x\rVert^2$ on $\mathbb{R}^2$. -/
noncomputable def harmonicPotential2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2 / 2

/-- First-coordinate scalar reaction coordinate $\xi_0(x) = x_0$ on $\mathbb{R}^2$. -/
def firstCoord2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0

private lemma integrable_boltzmannWeight_harmonicPotential2D_and_partition :
    Integrable (boltzmannWeight 1 harmonicPotential2D) volume ∧
      partitionFunction 1 harmonicPotential2D = 2 * Real.pi := by
  have hstd := TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 2)
  have hprob : (stdGaussian (EuclideanSpace ℝ (Fin 2))) univ = 1 := measure_univ
  rw [hstd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  have hexp_eq (x : EuclideanSpace ℝ (Fin 2)) :
      (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) =
        (2 * Real.pi)⁻¹ * boltzmannWeight 1 harmonicPotential2D x := by
    have hcard : -(Fintype.card (Fin 2) : ℝ) / 2 = -1 := by norm_num
    rw [hcard, Real.rpow_neg_one, boltzmannWeight_apply, harmonicPotential2D]; ring_nf
  simp_rw [hexp_eq] at hprob
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hm_w : Measurable (fun x ↦ ENNReal.ofReal (boltzmannWeight 1 harmonicPotential2D x)) :=
    (measurable_boltzmannWeight 1 (by unfold harmonicPotential2D; fun_prop)).ennreal_ofReal
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr h2pi_pos.le)] at hprob
  rw [lintegral_const_mul _ hm_w] at hprob
  have hlint : ∫⁻ x, ENNReal.ofReal (boltzmannWeight 1 harmonicPotential2D x) =
      ENNReal.ofReal (2 * Real.pi) := by
    calc ∫⁻ x, ENNReal.ofReal (boltzmannWeight 1 harmonicPotential2D x)
        = ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi)⁻¹ *
            ∫⁻ x, ENNReal.ofReal (boltzmannWeight 1 harmonicPotential2D x)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul h2pi_pos.le,
            mul_inv_cancel₀ h2pi_pos.ne', ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (2 * Real.pi) := by rw [hprob, mul_one]
  have hInt : Integrable (boltzmannWeight 1 harmonicPotential2D) volume :=
    ⟨(measurable_boltzmannWeight 1
      (by unfold harmonicPotential2D; fun_prop)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ (boltzmannWeight_nonneg 1 harmonicPotential2D))).mpr
        (hlint ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  have hZ := lintegral_ofReal_boltzmannWeight_eq hInt
  rw [hlint] at hZ
  have hZ_real := congrArg ENNReal.toReal hZ
  rw [ENNReal.toReal_ofReal h2pi_pos.le,
    ENNReal.toReal_ofReal (partitionFunction_nonneg 1 harmonicPotential2D)] at hZ_real
  exact hZ_real.symm

private lemma lipschitz_and_jacobian_firstCoord2D :
    LipschitzWith 1 (scalarReactionCoord firstCoord2D) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        coareaJacobian (scalarReactionCoord firstCoord2D) x = 1 := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, scalarReactionCoord_apply,
      scalarReactionCoord_apply, ← PiLp.single_sub, PiLp.norm_single,
      Real.norm_eq_abs, firstCoord2D, firstCoord2D]
    exact PiLp.norm_apply_le (x - y) 0
  · rw [coareaJacobian_scalarReactionCoord]
    let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hp_eq : firstCoord2D = p := rfl
    rw [hp_eq, p.fderiv]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound p zero_le_one fun v ↦ by
        rw [one_mul, Real.norm_eq_abs]; exact PiLp.norm_apply_le v 0) ?_
    have hv : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp [PiLp.norm_single]
    have hpv : ‖p (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by simp [p]
    calc (1 : ℝ) = ‖p (EuclideanSpace.single 0 1)‖ := hpv.symm
      _ ≤ ‖p‖ * ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ := p.le_opNorm _
      _ = ‖p‖ := by rw [hv, mul_one]

private lemma gaussianProposal2D_lintegral_eq_one :
    let ξ := scalarReactionCoord firstCoord2D
    let q₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ z' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖z'‖ ^ 2 / 2)
    let νBar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x' 1) ^ 2 / 2)
    ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫⁻ x', ENNReal.ofReal (νBar (ξ x') x') * ENNReal.ofReal (q₀ (ξ x) (ξ x')) = 1 := by
  dsimp only; intro _
  have hstd := TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 2)
  have hprob : (stdGaussian (EuclideanSpace ℝ (Fin 2))) univ = 1 := measure_univ
  rw [hstd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  have hprod_eq (x' : EuclideanSpace ℝ (Fin 2)) :
      ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x' 1) ^ 2 / 2)) *
        ENNReal.ofReal ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          Real.exp (-‖scalarReactionCoord firstCoord2D x'‖ ^ 2 / 2)) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) *
          Real.exp (-‖x'‖ ^ 2 / 2)) := by
    have hc_nonneg : 0 ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    rw [← ENNReal.ofReal_mul (mul_nonneg hc_nonneg (Real.exp_nonneg _))]
    congr 1
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hrpow : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) := by
      rw [← Real.rpow_add h2pi_pos]; congr 1; norm_num
    have hnorm1 : ‖scalarReactionCoord firstCoord2D x'‖ ^ 2 = (x' 0) ^ 2 := by
      rw [scalarReactionCoord_apply, PiLp.norm_single, Real.norm_eq_abs, sq_abs]; rfl
    have hnorm2 : ‖x'‖ ^ 2 = (x' 0) ^ 2 + (x' 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm1, hnorm2]
    calc ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x' 1) ^ 2 / 2)) *
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x' 0) ^ 2 / 2))
        = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
            (Real.exp (-(x' 0) ^ 2 / 2) * Real.exp (-(x' 1) ^ 2 / 2)) := by ring
      _ = (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) *
            Real.exp (-((x' 0) ^ 2 + (x' 1) ^ 2) / 2) := by
          rw [hrpow, ← Real.exp_add]; congr 2; ring
  simp_rw [hprod_eq]; exact hprob

/-- Non-degenerate continuum benchmark on $(d, n) = (2, 1)$ with harmonic potential
$V(x) = \frac{1}{2}\lVert x\rVert^2$, inverse temperature $\beta = 1$, reaction coordinate
$\xi(x) = (x_0)$, positive coarse surrogate $\bar{\mu}_0(z) = \exp(-\lVert z\rVert^2 / 2)$,
Gaussian coarse proposal $q_0$, and orthogonal-fiber Gaussian reconstruction $\bar{\nu}$:
instantiates all hypotheses of the co-area and direct-reconstruction mM-MCMC theorems. -/
theorem harmonicGaussian_directMMKernel_benchmark :
    let ξ := scalarReactionCoord firstCoord2D
    let μ₀Bar : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / 2)
    let q₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ z' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖z'‖ ^ 2 / 2)
    let νBar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x' 1) ^ 2 / 2)
    IsProbabilityMeasure (gibbsMeasure 1 harmonicPotential2D) ∧
      partitionFunction 1 harmonicPotential2D = 2 * Real.pi ∧
      (gibbsMeasure 1 harmonicPotential2D).map ξ =
        volume.withDensity
          (fun z ↦ ENNReal.ofReal (marginalReactionPDF 1 harmonicPotential2D ξ z)) ∧
      IsMarkovKernel (directMMKernel 1 harmonicPotential2D ξ μ₀Bar q₀ νBar) ∧
      (directMMKernel 1 harmonicPotential2D ξ μ₀Bar q₀ νBar).IsReversible
        (gibbsMeasure 1 harmonicPotential2D) ∧
      (directMMKernel 1 harmonicPotential2D ξ μ₀Bar q₀ νBar).Invariant
        (gibbsMeasure 1 harmonicPotential2D) := by
  dsimp only
  let ξ := scalarReactionCoord firstCoord2D
  let μ₀Bar : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / 2)
  let q₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ z' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖z'‖ ^ 2 / 2)
  let νBar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ x' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x' 1) ^ 2 / 2)
  obtain ⟨hInt, hZ⟩ := integrable_boltzmannWeight_harmonicPotential2D_and_partition
  obtain ⟨hLip, hJac⟩ := lipschitz_and_jacobian_firstCoord2D
  have hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x :=
    ae_of_all _ fun x ↦ by rw [hJac x]; exact zero_lt_one
  have hV : Measurable harmonicPotential2D := by unfold harmonicPotential2D; fun_prop
  have hξ_meas : Measurable ξ := hLip.continuous.measurable
  have hμ : Measurable μ₀Bar := by unfold μ₀Bar; fun_prop
  have hq : Measurable (Function.uncurry q₀) := by unfold q₀; fun_prop
  have hν : Measurable (Function.uncurry νBar) := by
    have hproj1 : Measurable (fun x' : EuclideanSpace ℝ (Fin 2) ↦ x' 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    exact measurable_const.mul (Real.continuous_exp.measurable.comp
      (((hproj1.comp measurable_snd).pow_const 2).neg.div_const 2))
  have hle (x : EuclideanSpace ℝ (Fin 2)) : ∫⁻ x', directProposalPDF ξ μ₀Bar q₀ νBar x x' ≤ 1 := by
    refine (lintegral_mono fun x' ↦ ?_).trans_eq (gaussianProposal2D_lintegral_eq_one x)
    rw [directProposalPDF_apply]
    have h1 : coarseAcceptProb μ₀Bar q₀ (ξ x) (ξ x') ≤ 1 := by
      rw [coarseAcceptProb_def]; exact ProbabilityTheory.mhAcceptProb_le_one _ _ _ _
    exact mul_le_mul_left (mul_le_of_le_one_right zero_le h1) _
  exact ⟨isProbabilityMeasure_gibbsMeasure hInt, hZ,
    map_gibbsMeasure_eq_withDensity_marginalReactionPDF (by decide) hLip hJ hV hInt,
    isMarkovKernel_directMMKernel hV hξ_meas hμ hq hν hle,
    isReversible_directMMKernel hV hξ_meas hμ hq hν hInt (fun _ ↦ Real.exp_pos _),
    invariant_directMMKernel hV hξ_meas hμ hq hν hInt (fun _ ↦ Real.exp_pos _) hle⟩

/-- Literal uncomplemented transition expression of `\eqref{eq:mMtransitionkernel}`
(`main2.tex`, lines 186–190), where the diagonal $\delta_x$
coefficient is written as $\int_{\mathbb{R}^d} k_{\mathrm{acc}}(y \mid x)\,\mathrm{d}y$ rather
than $1 - \int_{\mathbb{R}^d} k_{\mathrm{acc}}(y \mid x)\,\mathrm{d}y$. -/
noncomputable def paperUncomplementedDirectMMMeasure {d n : ℕ} (β : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (directAcceptedDensity β V ξ μ₀Bar q₀ νBar x) +
    (∫⁻ y, directAcceptedDensity β V ξ μ₀Bar q₀ νBar x y) • Measure.dirac x

/-- Counterexample showing that omitting $1 - (\cdot)$ in `\eqref{eq:mMtransitionkernel}`
(`main2.tex`, lines 186–190) violates probability-measure normalization: on the 2D
harmonic-Gaussian benchmark where every proposal is accepted,
`paperUncomplementedDirectMMMeasure` assigns total mass $2 \ne 1$ to `Set.univ` at every
state $x \in \mathbb{R}^2$. -/
theorem paperUncomplementedDirectMMMeasure_univ_ne_one_harmonic (x : EuclideanSpace ℝ (Fin 2)) :
    let ξ := scalarReactionCoord firstCoord2D
    let μ₀Bar : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / 2)
    let q₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ z' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖z'‖ ^ 2 / 2)
    let νBar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x' 1) ^ 2 / 2)
    paperUncomplementedDirectMMMeasure 1 harmonicPotential2D ξ μ₀Bar q₀ νBar x univ = 2 ∧
      paperUncomplementedDirectMMMeasure 1 harmonicPotential2D ξ μ₀Bar q₀ νBar x univ ≠ 1 := by
  dsimp only
  let ξ := scalarReactionCoord firstCoord2D
  let μ₀Bar : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / 2)
  let q₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ z' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖z'‖ ^ 2 / 2)
  let νBar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ x' ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x' 1) ^ 2 / 2)
  have hacc_eq (x' : EuclideanSpace ℝ (Fin 2)) :
      directAcceptedDensity 1 harmonicPotential2D ξ μ₀Bar q₀ νBar x x' =
        ENNReal.ofReal (νBar (ξ x') x') * ENNReal.ofReal (q₀ (ξ x) (ξ x')) := by
    have hcg : coarseAcceptProb μ₀Bar q₀ (ξ x) (ξ x') = 1 := by
      rw [coarseAcceptProb_def]
      have hne : ENNReal.ofReal (μ₀Bar (ξ x)) * ENNReal.ofReal (q₀ (ξ x) (ξ x')) ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have heq : ENNReal.ofReal (μ₀Bar (ξ x')) * ENNReal.ofReal (q₀ (ξ x') (ξ x)) =
          ENNReal.ofReal (μ₀Bar (ξ x)) * ENNReal.ofReal (q₀ (ξ x) (ξ x')) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        congr 1; dsimp only [μ₀Bar, q₀]; ring
      rw [ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hne, heq,
        ENNReal.div_self hne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        min_self]
    have hda : directMicroAcceptProb 1 harmonicPotential2D ξ μ₀Bar νBar x x' = 1 := by
      rw [directMicroAcceptProb_def]
      have hne : ENNReal.ofReal (gibbsPDF 1 harmonicPotential2D x) *
          ENNReal.ofReal (μ₀Bar (ξ x') * νBar (ξ x') x') ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr (gibbsPDF_pos
          integrable_boltzmannWeight_harmonicPotential2D_and_partition.1 x)).ne'
          (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (by positivity))).ne'
      have heq : ENNReal.ofReal (gibbsPDF 1 harmonicPotential2D x') *
          ENNReal.ofReal (μ₀Bar (ξ x) * νBar (ξ x) x) =
          ENNReal.ofReal (gibbsPDF 1 harmonicPotential2D x) *
            ENNReal.ofReal (μ₀Bar (ξ x') * νBar (ξ x') x') := by
        rw [← ENNReal.ofReal_mul (gibbsPDF_nonneg _ _ _),
          ← ENNReal.ofReal_mul (gibbsPDF_nonneg _ _ _)]
        congr 1
        simp only [gibbsPDF_apply, boltzmannWeight_apply, harmonicPotential2D, μ₀Bar, νBar, ξ,
          scalarReactionCoord_apply, firstCoord2D]
        have hnorm_y (y : EuclideanSpace ℝ (Fin 2)) :
            ‖(EuclideanSpace.single 0 (y 0) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = (y 0) ^ 2 := by
          rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs]
        have hnorm2 (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        rw [hnorm_y x, hnorm_y x', hnorm2 x, hnorm2 x']
        calc ((partitionFunction 1 harmonicPotential2D)⁻¹ *
              Real.exp (-1 * (((x' 0) ^ 2 + (x' 1) ^ 2) / 2))) *
              (Real.exp (-(x 0) ^ 2 / 2) *
                ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x 1) ^ 2 / 2)))
            = (partitionFunction 1 harmonicPotential2D)⁻¹ * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
                (Real.exp (-1 * (((x' 0) ^ 2 + (x' 1) ^ 2) / 2)) *
                  (Real.exp (-(x 0) ^ 2 / 2) * Real.exp (-(x 1) ^ 2 / 2))) := by ring
          _ = (partitionFunction 1 harmonicPotential2D)⁻¹ * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
                (Real.exp (-1 * (((x 0) ^ 2 + (x 1) ^ 2) / 2)) *
                  (Real.exp (-(x' 0) ^ 2 / 2) * Real.exp (-(x' 1) ^ 2 / 2))) := by
              congr 1; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; ring
          _ = _ := by ring
      rw [ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero
          (πHat := fun y ↦ ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y))
          (πTilde := fun y ↦ ENNReal.ofReal (gibbsPDF 1 harmonicPotential2D y)) hne,
        heq, ENNReal.div_self hne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        min_self]
    rw [directAcceptedDensity_apply, directProposalPDF_apply, hcg, hda, mul_one, mul_one]
  have hint_one : (∫⁻ y, directAcceptedDensity 1 harmonicPotential2D ξ μ₀Bar q₀ νBar x y) = 1 := by
    simp_rw [hacc_eq]; exact gaussianProposal2D_lintegral_eq_one x
  have hmass :
      paperUncomplementedDirectMMMeasure 1 harmonicPotential2D ξ μ₀Bar q₀ νBar x univ = 2 := by
    rw [paperUncomplementedDirectMMMeasure, add_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, hint_one, smul_apply, Measure.dirac_apply' x MeasurableSet.univ,
      indicator_of_mem (mem_univ x), Pi.one_apply, smul_eq_mul, mul_one]
    norm_num
  exact ⟨hmass, by rw [hmass]; norm_num⟩

end HarmonicBenchmark

end Papers.arxiv_2003_11962
