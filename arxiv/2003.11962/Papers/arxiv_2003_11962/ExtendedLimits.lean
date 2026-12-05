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

public import Papers.arxiv_2003_11962.ExtendedConvergence
public import Papers.arxiv_2003_11962.Precomputation

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Sharpness Counterexamples, Finite-$K$ Algorithm 1, and Parameter Limits of Indirect mM-MCMC

This module formalizes the remaining components of Section 4 of `arXiv:2003.11962v1` under
standard Lean axioms:

1. **Sharpness counterexamples for Theorem 1**:
   * `not_isIrreducible_and_not_unique_invariant_of_zero_macroPDF`: a smooth probability density
     $\bar{\mu}_0$ with $\mathrm{supp}(\bar{\mu}_0) = H = \mathbb{R}^1$ and $\bar{\mu}_0(0) = 0$
     traps the chain at $(0, 0)$ under Stage-2 acceptance, violating both $\eta$-irreducibility and
     stationary uniqueness unless $\bar{\mu}_0 > 0$ pointwise.
   * `diagonal_zero_extendedMMKernel_witness`: a strictly positive macroscopic proposal $q_0$ not
     reversible with respect to $\mu_0$ for which $\mathcal{K}_{\mathrm{mM}}^*(\{w\} \mid w) = 0$
     everywhere while `IsAperiodicGeneral` still holds.
2. **Algorithm 1 finite-$K$ MALA kernel and $K \to \infty$ burn-in convergence**:
   * `extendedMMFiniteKMeasure` (, Section 4.1) and total-variation
     convergence `tendsto_tvDist_extendedMMFiniteKMeasure_zero` to `extendedMMKernel`.
3. **Section 4.3 $\lambda \to 0^+$ limit and 2D harmonic-Gaussian benchmark**:
   * `biasedPotential_zero`, `indirectReconstructMeasure_zero`,
     `isReversible_biasedMALAKernel_zero`, and `tendsto_indirectReconstructPDF_nhdsGT_zero`.
   * Concrete $(d, n) = (2, 1)$ intended-domain verification
     (`harmonicGaussian_extendedMMKernel_benchmark`).

## Main declarations

* `Papers.arxiv_2003_11962.not_isIrreducible_and_not_unique_invariant_of_zero_macroPDF`,
  `Papers.arxiv_2003_11962.diagonal_zero_extendedMMKernel_witness`.
* `Papers.arxiv_2003_11962.extendedTwoStageKernel`,
  `Papers.arxiv_2003_11962.extendedMMFiniteKMeasure`,
  `Papers.arxiv_2003_11962.extendedTwoStageKernel_indirectReconstructMeasure_eq_extendedMMKernel`,
  `Papers.arxiv_2003_11962.tendsto_tvDist_extendedMMFiniteKMeasure_zero`.
* `Papers.arxiv_2003_11962.biasedPotential_zero`,
  `Papers.arxiv_2003_11962.indirectReconstructMeasure_zero`,
  `Papers.arxiv_2003_11962.isReversible_biasedMALAKernel_zero`,
  `Papers.arxiv_2003_11962.tendsto_indirectReconstructPDF_nhdsGT_zero`,
  `Papers.arxiv_2003_11962.harmonicGaussian_extendedMMKernel_benchmark`.

## Source correspondence

* `main2.tex`:
  * , Algorithm 1 (, lines 350–389):
    `extendedMMFiniteKMeasure`, `tendsto_tvDist_extendedMMFiniteKMeasure_zero`.
  * , Theorem 1 (,
    lines 404–460): `not_isIrreducible_and_not_unique_invariant_of_zero_macroPDF`,
    `diagonal_zero_extendedMMKernel_witness`.
  *  (lines 462–490): `biasedPotential_zero`,
    `indirectReconstructMeasure_zero`, `isReversible_biasedMALAKernel_zero`,
    `tendsto_indirectReconstructPDF_nhdsGT_zero`, `tendsto_tvDist_extendedMMFiniteKMeasure_zero`.

## Formalization Notes

* In Theorem 1 (, `main2.tex`,
  lines 409–416 and 452, `arXiv:2003.11962v1`), the hypothesis on the approximate macroscopic
  distribution is written as $\mathrm{supp}(\bar{\mu}_0) = H$, while line 452 uses everywhere
  positivity of $\alpha_{\mathrm{CG}}(z' \mid z)$ and $\alpha_{\mathrm{F}}(x' \mid x, z', z)$.
  Because closed support allows isolated zeros, a smooth probability density $\bar{\mu}_0$ with
  $\mathrm{supp}(\bar{\mu}_0) = H$ and $\bar{\mu}_0(z_0) = 0$ has $\alpha_{\mathrm{F}}(z' \mid z_0)
  = 0$ for all $z' \ne z_0$, making $(x_0, z_0)$ absorbing and refuting both $\eta$-irreducibility
  and uniqueness of the stationary probability distribution
  (`not_isIrreducible_and_not_unique_invariant_of_zero_macroPDF`).
* In the proof of Theorem 1(iii) (`main2.tex`, lines 455–459,
  `arXiv:2003.11962v1`), aperiodicity is argued by contradiction from $\mathcal{K}_{\mathrm{mM}}^*
  (\{(x, z)\} \mid x, z) = 0$ for all $(x, z)$, asserting that unit acceptance forces $q_0$ to equal
  the exact effective-dynamics transition kernel. However, taking $\bar{\mu}_0(z) = Z_V^{-1}
  N_\lambda(z)$ and $q_0(z' \mid z) = Z_V^{-1} N_\lambda(z')$ yields zero diagonal mass everywhere
  even though $q_0$ is not reversible with respect to $\mu_0$
  (`diagonal_zero_extendedMMKernel_witness`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2003_11962

/-! ### Part 1: Sharpness Counterexamples for Theorem 1 (Source Discrepancies) -/

section TheoremOneCounterexamples

private lemma eq_zero_of_singleton_ball_norm_gt :
    Metric.ball (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 1)) 1 ⊆
      {(0 : EuclideanSpace ℝ (Fin 1))}ᶜ := by
  intro z hz hz0; rw [mem_singleton_iff] at hz0; subst hz0
  have hd : ‖(0 : EuclideanSpace ℝ (Fin 1)) - EuclideanSpace.single 0 (2 : ℝ)‖ < 1 := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  rw [zero_sub, norm_neg, PiLp.norm_single, Real.norm_ofNat] at hd; norm_num at hd

/-- Counterexample showing that $\mathrm{supp}(\bar{\mu}_0) = H$ (allowing an isolated zero) is
insufficient for Theorem 1(ii) and stationary uniqueness: on $\mathbb{R}^1$ with
$V(x) = \frac{1}{2}\lVert x\rVert^2$, $\xi = \mathrm{id}$ ($H = \mathbb{R}^1$), Gaussian random-walk
proposal $q_0 = \mathrm{gaussianRWStepPDF}\;1$, and smooth normalized probability density
$\bar{\mu}_0(z) \propto \lVert z\rVert^2 \exp(-\lVert z\rVert^2)$ satisfying
$\mathrm{supp}(\bar{\mu}_0) = \mathrm{range}\,\mathrm{id}$ and $\bar{\mu}_0(0) = 0$, the state
$(0, 0)$ is absorbing, so $\delta_{(0, 0)} \ne \eta$ is a second invariant probability measure and
$\mathcal{K}_{\mathrm{mM}}^*$ is not $\eta$-irreducible. -/
theorem not_isIrreducible_and_not_unique_invariant_of_zero_macroPDF :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let rawMacro : E1 → ℝ := fun z ↦ ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
    let μ₀Bar : E1 → ℝ := fun z ↦ (∫ u, rawMacro u)⁻¹ * rawMacro z
    let q₀ : E1 → E1 → ℝ := ProbabilityTheory.gaussianRWStepPDF 1
    let η := extendedTargetMeasure 1 V id 1
    let κ := extendedMMKernel 1 V id 1 μ₀Bar q₀
    ContDiff ℝ ⊤ μ₀Bar ∧
      (∀ z, 0 ≤ μ₀Bar z) ∧
      ∫ z, μ₀Bar z = 1 ∧
      closure (Function.support μ₀Bar) = range (id : E1 → E1) ∧
      (∀ z z', 0 < q₀ z z') ∧
      (∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') = 1) ∧
      ¬ (ProbabilityTheory.proposalDensityKernel volume
        (fun z z' ↦ ENNReal.ofReal (q₀ z z'))).Invariant (gibbsMeasure 1 V) ∧
      κ.Invariant (Measure.dirac (0, 0)) ∧
      Measure.dirac (0, 0) ≠ η ∧
      ¬ Kernel.IsIrreducible η κ := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let rawMacro : E1 → ℝ := fun z ↦ ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
  let μ₀Bar : E1 → ℝ := fun z ↦ (∫ u, rawMacro u)⁻¹ * rawMacro z
  let q₀ : E1 → E1 → ℝ := ProbabilityTheory.gaussianRWStepPDF 1
  let η := extendedTargetMeasure 1 V id 1
  let κ := extendedMMKernel 1 V id 1 μ₀Bar q₀
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  let c1 : ℝ := (1 * 1 / (2 * Real.pi)) ^ ((1 : ℝ) / 2)
  have hInt : Integrable (boltzmannWeight 1 V) volume := by
    have hrew : boltzmannWeight 1 V = fun x ↦ c1⁻¹ * gaussianReactionKernelPDF 1 1 1 x 0 := by
      ext x; rw [gaussianReactionKernelPDF_apply, Nat.cast_one, boltzmannWeight_apply, sub_zero]
      dsimp only [V, c1]; rw [← mul_assoc, inv_mul_cancel₀ (by positivity : c1 ≠ 0), one_mul]
      congr 1; ring
    rw [hrew]
    exact (integrable_gaussianReactionKernelPDF_left zero_lt_one zero_lt_one 0).const_mul _
  have hraw_smooth : ContDiff ℝ ⊤ rawMacro := by
    have hnsq : ContDiff ℝ ⊤ (fun z : E1 ↦ ‖z‖ ^ 2) := by
      have : (fun z : E1 ↦ ‖z‖ ^ 2) = fun z ↦ ⟪z, z⟫ := by
        ext z; exact (real_inner_self_eq_norm_sq z).symm
      rw [this]; exact contDiff_id.inner ℝ contDiff_id
    exact hnsq.mul (ContDiff.exp hnsq.neg)
  have hraw_nn : ∀ z, 0 ≤ rawMacro z := fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hraw_int : Integrable rawMacro volume := by
    refine (hInt.const_mul 2).mono' hraw_smooth.continuous.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hraw_nn z)]
    dsimp only [rawMacro, V]
    rw [boltzmannWeight_apply]
    have hle : ‖z‖ ^ 2 / 2 ≤ Real.exp (‖z‖ ^ 2 / 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (‖z‖ ^ 2 / 2))
    have hexp_sq : Real.exp (-‖z‖ ^ 2) =
        Real.exp (-(‖z‖ ^ 2 / 2)) * Real.exp (-(‖z‖ ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcancel : Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-(‖z‖ ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hboltz_eq : Real.exp (-1 * (‖z‖ ^ 2 / 2)) = Real.exp (-(‖z‖ ^ 2 / 2)) := by
      congr 1; ring
    calc ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
        = (2 * (‖z‖ ^ 2 / 2) * Real.exp (-(‖z‖ ^ 2 / 2))) * Real.exp (-(‖z‖ ^ 2 / 2)) := by
          rw [hexp_sq]; ring
      _ ≤ (2 * Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-(‖z‖ ^ 2 / 2))) *
            Real.exp (-(‖z‖ ^ 2 / 2)) := by
          gcongr
      _ = 2 * Real.exp (-1 * (‖z‖ ^ 2 / 2)) := by
          rw [hboltz_eq, mul_assoc (2 : ℝ), hcancel, mul_one]
  have hraw_supp : Function.support rawMacro = {(0 : E1)}ᶜ := by
    ext z
    simp only [Function.mem_support, mem_compl_iff, mem_singleton_iff, rawMacro, mul_ne_zero_iff,
      ne_eq, sq_eq_zero_iff, norm_eq_zero]
    exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, (Real.exp_pos _).ne'⟩⟩
  have hZraw_pos : 0 < ∫ u, rawMacro u := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hraw_nn) hraw_int, hraw_supp]
    exact (Metric.measure_ball_pos volume _ zero_lt_one).trans_le
      (measure_mono eq_zero_of_singleton_ball_norm_gt)
  have hμ_smooth : ContDiff ℝ ⊤ μ₀Bar := contDiff_const.mul hraw_smooth
  have hμ_meas : Measurable μ₀Bar := hμ_smooth.continuous.measurable
  have hμ_nn : ∀ z, 0 ≤ μ₀Bar z := fun z ↦ mul_nonneg (inv_nonneg.mpr hZraw_pos.le) (hraw_nn z)
  have hμ_int1 : ∫ z, μ₀Bar z = 1 := by
    dsimp only [μ₀Bar]
    rw [integral_const_mul, inv_mul_cancel₀ hZraw_pos.ne']
  have hμ_supp : Function.support μ₀Bar = {(0 : E1)}ᶜ := by
    ext z
    simp only [Function.mem_support]
    have hm_iff : μ₀Bar z ≠ 0 ↔ rawMacro z ≠ 0 := by
      dsimp only [μ₀Bar]
      exact mul_ne_zero_iff.trans (and_iff_right (inv_ne_zero hZraw_pos.ne'))
    rw [hm_iff]
    exact Set.ext_iff.mp hraw_supp z
  have hμ_clos : closure (Function.support μ₀Bar) = range (id : E1 → E1) := by
    rw [hμ_supp, range_id]
    refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
    by_cases hz : z = 0
    · subst hz
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨EuclideanSpace.single 0 (ε / 2), fun h0 ↦ ?_, ?_⟩
      · have := congrArg (fun v : E1 ↦ v 0) h0
        simp only [PiLp.zero_apply, PiLp.single_eq_same] at this
        linarith
      · rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
        linarith
    · exact subset_closure hz
  have hq_meas : Measurable (Function.uncurry q₀) :=
    ProbabilityTheory.measurable_uncurry_gaussianRWStepPDF 1
  have hq_pos : ∀ z z', 0 < q₀ z z' := ProbabilityTheory.gaussianRWStepPDF_pos zero_lt_one
  have hq_prob : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') = 1 :=
    ProbabilityTheory.lintegral_gaussianRWStepPDF_eq_one zero_lt_one
  have hq_not_inv : ¬ (ProbabilityTheory.proposalDensityKernel volume
      (fun z z' ↦ ENNReal.ofReal (q₀ z z'))).Invariant (gibbsMeasure 1 V) := by
    intro hinv
    let Qk := ProbabilityTheory.proposalDensityKernel volume
      (fun z z' : E1 ↦ ENNReal.ofReal (q₀ z z'))
    have hprob_g : IsProbabilityMeasure (gibbsMeasure 1 V) :=
      isProbabilityMeasure_gibbsMeasure hInt
    have hmark_Q : IsMarkovKernel Qk :=
      ProbabilityTheory.isMarkovKernel_proposalDensityKernel volume hq_meas.ennreal_ofReal hq_prob
    have hq_gauss (z z' : E1) : q₀ z z' = gaussianReactionKernelPDF 1 1 1 z z' := by
      dsimp only [q₀]
      rw [ProbabilityTheory.gaussianRWStepPDF_def, gaussianReactionKernelPDF_symm,
        gaussianReactionKernelPDF_eq_multivariateGaussianPDFReal zero_lt_one zero_lt_one z' z]
      simp
    have hgibbs_gauss (x : E1) : gibbsPDF 1 V x = gaussianReactionKernelPDF 1 1 1 x 0 := by
      have hg1 := integral_gaussianReactionKernelPDF_left (n := 1) zero_lt_one zero_lt_one 0
      have hrew : (fun y : E1 ↦ gaussianReactionKernelPDF 1 1 1 y 0) =
          fun y ↦ c1 * boltzmannWeight 1 V y := by
        ext y; rw [gaussianReactionKernelPDF_apply, Nat.cast_one, boltzmannWeight_apply, sub_zero]
        dsimp only [V, c1]; congr 1; congr 1; ring
      rw [hrew, integral_const_mul, ← partitionFunction_def] at hg1
      have hZ_inv : (partitionFunction 1 V)⁻¹ = c1 := (eq_inv_of_mul_eq_one_left hg1).symm
      rw [gibbsPDF_apply, hZ_inv]
      exact (congrFun hrew x).symm
    have hq_le (x z' : E1) : q₀ x z' ≤ c1 := by
      rw [hq_gauss x z', gaussianReactionKernelPDF_apply, Nat.cast_one]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x - z'‖]
    have hx_int (z' : E1) : Integrable (fun x : E1 ↦ q₀ x z' * gibbsPDF 1 V x) volume :=
      ((integrable_gibbsPDF hInt).const_mul c1).mono'
        ((hq_meas.of_uncurry_right.mul (measurable_gibbsPDF 1 hV)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq_pos x z').le (gibbsPDF_nonneg _ _ _))]
          exact mul_le_mul_of_nonneg_right (hq_le x z') (gibbsPDF_nonneg _ _ _))
    have hcomp_dens : Qk ∘ₘ gibbsMeasure 1 V =
        volume.withDensity (fun z' ↦ ENNReal.ofReal (∫ x : E1, q₀ x z' * gibbsPDF 1 V x)) := by
      have hm_in : Measurable (fun p : E1 × E1 ↦ ENNReal.ofReal (q₀ p.1 p.2 * gibbsPDF 1 V p.1)) :=
        (hq_meas.mul ((measurable_gibbsPDF 1 hV).comp measurable_fst)).ennreal_ofReal
      ext S hS
      rw [Measure.bind_apply hS Qk.aemeasurable, gibbsMeasure_eq_withDensity_gibbsPDF hV hInt,
        lintegral_withDensity_eq_lintegral_mul volume (measurable_gibbsPDF 1 hV).ennreal_ofReal
          (Qk.measurable_coe hS), withDensity_apply _ hS, ← lintegral_indicator hS]
      have hL : (∫⁻ x, ENNReal.ofReal (gibbsPDF 1 V x) * Qk x S) =
          ∫⁻ x, ∫⁻ z' in S, ENNReal.ofReal (q₀ x z' * gibbsPDF 1 V x) := by
        refine lintegral_congr fun x ↦ ?_
        rw [ProbabilityTheory.proposalDensityKernel_apply volume hq_meas.ennreal_ofReal x,
          withDensity_apply _ hS, ← lintegral_const_mul _ (hq_meas.of_uncurry_left.ennreal_ofReal)]
        refine lintegral_congr fun z' ↦ ?_
        rw [ENNReal.ofReal_mul (hq_pos x z').le, mul_comm (ENNReal.ofReal (gibbsPDF 1 V x))]
      have hR : (∫⁻ z', S.indicator (fun z' ↦
            ENNReal.ofReal (∫ x : E1, q₀ x z' * gibbsPDF 1 V x)) z') =
          ∫⁻ z' in S, ∫⁻ x : E1, ENNReal.ofReal (q₀ x z' * gibbsPDF 1 V x) := by
        rw [lintegral_indicator hS]
        refine lintegral_congr fun z' ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hx_int z')
          (ae_of_all _ fun x ↦ mul_nonneg (hq_pos x z').le (gibbsPDF_nonneg _ _ _))]
      change (∫⁻ x, ENNReal.ofReal (gibbsPDF 1 V x) * Qk x S) = _
      rw [hL, hR]
      simp_rw [← lintegral_indicator hS]
      have hR_swap : (∫⁻ z', S.indicator (fun z' ↦
            ∫⁻ x : E1, ENNReal.ofReal (q₀ x z' * gibbsPDF 1 V x)) z') =
          ∫⁻ z', ∫⁻ x : E1,
            S.indicator (fun z' ↦ ENNReal.ofReal (q₀ x z' * gibbsPDF 1 V x)) z' := by
        refine lintegral_congr fun z' ↦ ?_
        by_cases hz' : z' ∈ S <;> simp [hz']
      rw [hR_swap]
      have hm_swap : Measurable (fun p : E1 × E1 ↦
          S.indicator (fun z' ↦ ENNReal.ofReal (q₀ p.1 p.2 * gibbsPDF 1 V p.1)) p.2) := by
        rw [show (fun p : E1 × E1 ↦
            S.indicator (fun z' ↦ ENNReal.ofReal (q₀ p.1 p.2 * gibbsPDF 1 V p.1)) p.2) =
            Set.indicator (univ ×ˢ S)
              (fun p ↦ ENNReal.ofReal (q₀ p.1 p.2 * gibbsPDF 1 V p.1)) by
          ext ⟨x, z'⟩; by_cases hz' : z' ∈ S <;> simp [hz']]
        exact hm_in.indicator (MeasurableSet.univ.prod hS)
      exact lintegral_lintegral_swap
        (f := fun x z' ↦ S.indicator (fun z' ↦ ENNReal.ofReal (q₀ x z' * gibbsPDF 1 V x)) z')
        hm_swap.aemeasurable
    have hlt_all : ∀ z' : E1, ∫ x : E1, q₀ x z' * gibbsPDF 1 V x < c1 := fun z' ↦ by
      have hq_lt0 (x : E1) (hx : x ≠ z') : q₀ x z' < c1 := by
        rw [hq_gauss x z', gaussianReactionKernelPDF_apply, Nat.cast_one]
        refine mul_lt_of_lt_one_right (by positivity) ?_
        rw [Real.exp_lt_one_iff]
        have hpos : 0 < ‖x - z'‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
        nlinarith
      have hsub_int : Integrable (fun x : E1 ↦ c1 * gibbsPDF 1 V x - q₀ x z' * gibbsPDF 1 V x)
          volume := ((integrable_gibbsPDF hInt).const_mul c1).sub (hx_int z')
      have hsub_pos : 0 < ∫ x : E1, (c1 * gibbsPDF 1 V x - q₀ x z' * gibbsPDF 1 V x) := by
        rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ by
            rw [← sub_mul]
            exact mul_nonneg (sub_nonneg.mpr (hq_le x z')) (gibbsPDF_nonneg _ _ _)) hsub_int]
        have hsub : Metric.ball (z' + EuclideanSpace.single 0 (2 : ℝ)) 1 ⊆
            Function.support (fun x : E1 ↦ c1 * gibbsPDF 1 V x - q₀ x z' * gibbsPDF 1 V x) := by
          intro x hx
          have hne : x ≠ z' := by
            intro hxz'; subst hxz'
            have hd := Metric.mem_ball.mp hx
            rw [dist_eq_norm, sub_add_cancel_left, norm_neg, PiLp.norm_single,
              Real.norm_ofNat] at hd
            norm_num at hd
          rw [Function.mem_support]
          exact ne_of_gt (sub_pos.mpr (mul_lt_mul_of_pos_right (hq_lt0 x hne)
            (gibbsPDF_pos hInt x)))
        exact (Metric.measure_ball_pos volume _ zero_lt_one).trans_le (measure_mono hsub)
      rw [integral_sub ((integrable_gibbsPDF hInt).const_mul c1) (hx_int z'), integral_const_mul,
        integral_gibbsPDF_eq_one hInt, mul_one] at hsub_pos
      linarith
    let boundVal : ℝ := ∫ x : E1, q₀ x 0 * gibbsPDF 1 V x
    have hbound_lt : boundVal < c1 := hlt_all 0
    let mid : ℝ := (boundVal + c1) / 2
    have hcont_out : ContinuousAt (fun z' : E1 ↦ ∫ x : E1, q₀ x z' * gibbsPDF 1 V x) 0 := by
      refine continuousAt_of_dominated (bound := fun x ↦ c1 * gibbsPDF 1 V x) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun z' ↦
          (hq_meas.of_uncurry_right.mul (measurable_gibbsPDF 1 hV)).aestronglyMeasurable
      · refine Eventually.of_forall fun z' ↦ ae_of_all _ fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq_pos x z').le (gibbsPDF_nonneg _ _ _))]
        exact mul_le_mul_of_nonneg_right (hq_le x z') (gibbsPDF_nonneg _ _ _)
      · exact (integrable_gibbsPDF hInt).const_mul c1
      · refine ae_of_all _ fun x ↦ ?_
        have hq_cont : Continuous (fun z' : E1 ↦ q₀ x z') := by
          simp_rw [hq_gauss x, gaussianReactionKernelPDF_apply]
          exact continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)))
        exact (hq_cont.mul continuous_const).continuousAt
    have hcont_in : ContinuousAt (gibbsPDF 1 V) 0 := by
      have hfn : gibbsPDF 1 V = fun x ↦
          c1 * Real.exp (-((1 : ℝ) * 1 / 2) * ‖x - 0‖ ^ 2) := by
        ext x; rw [hgibbs_gauss x, gaussianReactionKernelPDF_apply, Nat.cast_one]
      rw [hfn]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))).continuousAt
    have h0_in : gibbsPDF 1 V 0 = c1 := by
      rw [hgibbs_gauss, gaussianReactionKernelPDF_apply, Nat.cast_one]
      simp [c1]
    have hnhds1 : ∀ᶠ z' in 𝓝 (0 : E1), (∫ x : E1, q₀ x z' * gibbsPDF 1 V x) < mid :=
      hcont_out.eventually (gt_mem_nhds (by dsimp only [mid, boundVal]; linarith))
    have hnhds2 : ∀ᶠ z' in 𝓝 (0 : E1), mid < gibbsPDF 1 V z' :=
      hcont_in.eventually (lt_mem_nhds (by dsimp only [mid]; linarith [h0_in]))
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (hnhds1.and hnhds2)
    let B := Metric.ball (0 : E1) r
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hB_pos : 0 < (volume : Measure E1) B := Metric.measure_ball_pos volume 0 hr_pos
    have hB_lt_top : (volume : Measure E1) B < ⊤ := measure_ball_lt_top
    have hB_eq : (Qk ∘ₘ gibbsMeasure 1 V) B = (gibbsMeasure 1 V) B :=
      congrArg (fun M : Measure E1 ↦ M B) hinv.def
    rw [hcomp_dens, withDensity_apply _ hB_meas, gibbsMeasure_eq_withDensity_gibbsPDF hV hInt,
      withDensity_apply _ hB_meas] at hB_eq
    have hL_le : (∫⁻ z' in B, ENNReal.ofReal (∫ x : E1, q₀ x z' * gibbsPDF 1 V x)) ≤
        ENNReal.ofReal mid * volume B := by
      calc (∫⁻ z' in B, ENNReal.ofReal (∫ x : E1, q₀ x z' * gibbsPDF 1 V x))
          ≤ ∫⁻ _ in B, ENNReal.ofReal mid := by
            refine setLIntegral_mono' hB_meas fun z' hz' ↦
              ENNReal.ofReal_le_ofReal (hr hz').1.le
        _ = ENNReal.ofReal mid * volume B := by
            rw [setLIntegral_const]
    have hR_ge : ENNReal.ofReal mid * volume B <
        ∫⁻ z' in B, ENNReal.ofReal (gibbsPDF 1 V z') := by
      have hmid_nn : 0 ≤ mid := by
        have hbn : 0 ≤ boundVal := integral_nonneg fun x ↦
          mul_nonneg (hq_pos x 0).le (gibbsPDF_nonneg _ _ _)
        dsimp only [mid]; linarith
      have hdiff_int : IntegrableOn (fun z' : E1 ↦ gibbsPDF 1 V z' - mid) B volume :=
        ((integrable_gibbsPDF hInt).integrableOn).sub
          (integrableOn_const (hs := hB_lt_top.ne))
      have hdiff_pos : 0 < ∫ z' in B, (gibbsPDF 1 V z' - mid) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hB_meas fun z' hz' ↦
            sub_nonneg.mpr (hr hz').2.le) hdiff_int]
        have hsub : B ⊆ (Function.support (fun z' : E1 ↦ gibbsPDF 1 V z' - mid)) ∩ B :=
          subset_inter (fun z' hz' ↦ ne_of_gt (sub_pos.mpr (hr hz').2)) Subset.rfl
        exact hB_pos.trans_le (measure_mono hsub)
      rw [integral_sub (integrable_gibbsPDF hInt).integrableOn
        (integrableOn_const (hs := hB_lt_top.ne)),
        setIntegral_const, smul_eq_mul] at hdiff_pos
      have hlt_real : mid * volume.real B < ∫ z' in B, gibbsPDF 1 V z' := by linarith
      rw [Measure.real_def] at hlt_real
      have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
        (mul_nonneg hmid_nn ENNReal.toReal_nonneg) hlt_real)).mpr hlt_real
      rw [ENNReal.ofReal_mul hmid_nn, ENNReal.ofReal_toReal hB_lt_top.ne,
        ofReal_integral_eq_lintegral_ofReal (integrable_gibbsPDF hInt).integrableOn
          (ae_of_all _ (gibbsPDF_nonneg _ _))] at hlt_enn
      exact hlt_enn
    exact (hL_le.trans_lt hR_ge).ne hB_eq
  have hμ0_zero : μ₀Bar 0 = 0 := by simp [μ₀Bar, rawMacro]
  have hκ_dirac : κ (0, 0) = Measure.dirac (0, 0) := by
    have hzero_ae : ∀ᵐ w' : E1 × E1 ∂(volume.prod volume),
        extendedAcceptedDensity 1 V id 1 μ₀Bar q₀ (0, 0) w' = 0 := by
      have hnull : (volume.prod volume : Measure (E1 × E1)) {w' | w'.2 = 0} = 0 := by
        let μ0 : Measure E1 := volume
        have hset : ({w' : E1 × E1 | w'.2 = 0}) = univ ×ˢ {(0 : E1)} := by
          ext ⟨u, v⟩; simp
        have hnull0 : (μ0.prod μ0) (univ ×ˢ {(0 : E1)}) = 0 := by
          rw [Measure.prod_prod, measure_singleton (μ := μ0) 0, mul_zero]
        rw [hset]; exact hnull0
      refine ae_iff.mpr (measure_mono_null (fun w' hw' ↦ ?_) hnull)
      change w'.2 = 0
      by_contra hw2
      apply hw'
      rw [extendedAcceptedDensity_apply, extendedMicroAcceptProb_apply]
      have hμ'_pos : 0 < μ₀Bar w'.2 := by
        have hz_supp : w'.2 ∈ Function.support μ₀Bar := hμ_supp.symm ▸ hw2
        exact lt_of_le_of_ne (hμ_nn w'.2) (Function.mem_support.mp hz_supp).symm
      have hNp : 0 < indirectNormConst 1 V id 1 0 :=
        indirectNormConst_pos zero_lt_one zero_lt_one hV measurable_id hInt 0
      have hne : ENNReal.ofReal (indirectNormConst 1 V id 1 0) * ENNReal.ofReal (μ₀Bar w'.2) ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr hNp).ne' (ENNReal.ofReal_pos.mpr hμ'_pos).ne'
      rw [ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero
          (πHat := fun u ↦ ENNReal.ofReal (μ₀Bar u))
          (πTilde := fun u ↦ ENNReal.ofReal (indirectNormConst 1 V id 1 u)) hne,
        hμ0_zero, ENNReal.ofReal_zero, mul_zero, ENNReal.zero_div, min_eq_right zero_le,
        zero_mul, zero_mul, zero_mul]
    have hacc_meas : Measurable (extendedAcceptedDensity 1 V id 1 μ₀Bar q₀ (0, 0)) :=
      (measurable_uncurry_extendedAcceptedDensity (by norm_num : (0 : ℝ) ≤ 1 * 1) hV measurable_id
        hInt hμ_meas hq_meas).of_uncurry_left
    have hacc_zero : (volume.prod volume).withDensity
        (extendedAcceptedDensity 1 V id 1 μ₀Bar q₀ (0, 0)) = 0 := by
      ext s hs
      rw [withDensity_apply _ hs]
      exact (setLIntegral_eq_zero_iff hs hacc_meas).mpr (hzero_ae.mono fun _ h _ ↦ h)
    have hrej_one : extendedRejectionProb 1 V id 1 μ₀Bar q₀ (0, 0) = 1 := by
      rw [extendedRejectionProb_apply]
      have hz0 : (∫⁻ w', extendedAcceptedDensity 1 V id 1 μ₀Bar q₀ (0, 0) w'
          ∂(volume.prod volume)) = 0 :=
        (lintegral_eq_zero_iff hacc_meas).mpr hzero_ae
      rw [hz0, tsub_zero]
    rw [show κ (0, 0) = extendedMMKernel 1 V id 1 μ₀Bar q₀ (0, 0) from rfl,
      extendedMMKernel_apply (by norm_num) hV measurable_id hInt hμ_meas hq_meas (0, 0),
      hacc_zero, hrej_one, zero_add, one_smul]
  have hκ_inv_dirac : κ.Invariant (Measure.dirac (0, 0)) := by
    rw [Kernel.Invariant, Measure.dirac_bind (Kernel.measurable _) (0, 0)]
    exact hκ_dirac
  have hdirac_ne_η : Measure.dirac (0, 0) ≠ η := by
    intro heq
    have hsing_η : η {(0, 0)} = 0 := by
      dsimp only [η]
      rw [extendedTargetMeasure_def, withDensity_apply _ (measurableSet_singleton _)]
      have hvol0 : (volume.prod volume : Measure (E1 × E1)) {(0, 0)} = 0 := by
        rw [show ({(0, 0)} : Set (E1 × E1)) = {0} ×ˢ {0} by ext ⟨u, v⟩; simp [Prod.ext_iff],
          Measure.prod_prod, measure_singleton (μ := (volume : Measure E1)) 0, zero_mul]
      rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]
    have h1 := congrArg (fun M : Measure (E1 × E1) ↦ M {(0, 0)}) heq
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_mem rfl, Pi.one_apply,
      hsing_η] at h1
    exact one_ne_zero h1
  have hnot_irr : ¬ Kernel.IsIrreducible η κ := by
    have : IsMarkovKernel κ :=
      isMarkovKernel_extendedMMKernel zero_lt_one zero_lt_one hV measurable_id hInt hμ_meas
        hq_meas (fun z ↦ (hq_prob z).le)
    rw [Kernel.isIrreducible_iff_lintegral_visitCount_pos]
    push Not
    let B : Set (E1 × E1) := (Metric.ball ((0 : E1), (0 : E1)) 1)ᶜ
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet.compl
    have hηB : 0 < η B := by
      rw [extendedTargetMeasure_pos_iff zero_lt_one zero_lt_one hV measurable_id hInt hB_meas]
      have hsub : Metric.ball ((EuclideanSpace.single 0 (3 : ℝ) : E1), (0 : E1)) 1 ⊆ B := by
        rintro ⟨x, z⟩ hmem hball
        rw [Metric.mem_ball] at hmem hball
        have hdist := lt_of_le_of_lt (le_max_left ‖x - (EuclideanSpace.single 0 (3 : ℝ) : E1)‖
          ‖z - 0‖) hmem
        have hdist0 : ‖x - 0‖ < 1 := lt_of_le_of_lt (le_max_left ‖x - 0‖ ‖z - 0‖) hball
        have htri : ‖(EuclideanSpace.single 0 (3 : ℝ) : E1)‖ ≤
            ‖x - (EuclideanSpace.single 0 (3 : ℝ) : E1)‖ + ‖x - 0‖ := by
          calc ‖(EuclideanSpace.single 0 (3 : ℝ) : E1)‖
              = ‖((EuclideanSpace.single 0 (3 : ℝ) : E1) - x) + x‖ := by abel_nf
            _ ≤ ‖(EuclideanSpace.single 0 (3 : ℝ) : E1) - x‖ + ‖x‖ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev, sub_zero]
        rw [PiLp.norm_single, Real.norm_ofNat] at htri
        linarith
      exact (Metric.measure_ball_pos (volume.prod volume) _ zero_lt_one).trans_le
        (measure_mono hsub)
    refine ⟨B, hB_meas, hηB, (0, 0), ?_⟩
    have hpow_dirac : ∀ m : ℕ, (κ ^ m) (0, 0) = Measure.dirac (0, 0) := by
      intro m
      induction m with
      | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      | succ k ih =>
        rw [Kernel.pow_add κ k 1, pow_one, Kernel.comp_apply, hκ_dirac,
          Measure.dirac_bind (Kernel.measurable _) (0, 0), ih]
    rw [Kernel.lintegral_visitCount_dirac κ (0, 0) hB_meas]
    have hzero : ∀ m : ℕ, (κ ^ (m + 1)) (0, 0) B = 0 := fun m ↦ by
      rw [hpow_dirac (m + 1), Measure.dirac_apply' _ hB_meas]
      have hnot : (0, 0) ∉ B := fun h ↦ h (Metric.mem_ball_self zero_lt_one)
      simp [hnot]
    simp [hzero]
  exact ⟨hμ_smooth, hμ_nn, hμ_int1, hμ_clos, hq_pos, hq_prob, hq_not_inv, hκ_inv_dirac,
    hdirac_ne_η, hnot_irr⟩

/-- Counterexample showing that the proof-by-contradiction step in Theorem 1(iii) (line 455) can
fail to detect non-degeneracy of the macroscopic proposal: choosing $\bar{\mu}_0(z) =
Z_V^{-1} N_\lambda(z)$ and $q_0(z' \mid z) = Z_V^{-1} N_\lambda(z')$ yields a strictly positive
macroscopic proposal not reversible with respect to $\mu_0$ (on $V(x) = \frac{1}{2}\lVert x
\rVert^2$, $\xi = \mathrm{id}$, $\beta = \lambda = 1$), yet $\mathcal{K}_{\mathrm{mM}}^*(\{w\}
\mid w) = 0$ at every $w \in \mathbb{R}^1 \times \mathbb{R}^1$, while `IsAperiodicGeneral`
still holds. -/
theorem diagonal_zero_extendedMMKernel_witness :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let μ₀Bar : E1 → ℝ := fun z ↦ (partitionFunction 1 V)⁻¹ * indirectNormConst 1 V id 1 z
    let q₀ : E1 → E1 → ℝ := fun _ z' ↦ μ₀Bar z'
    let κ := extendedMMKernel 1 V id 1 μ₀Bar q₀
    (∀ z z', 0 < q₀ z z') ∧
      (∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') = 1) ∧
      (∀ w, κ w {w} = 0) ∧
      κ.IsAperiodicGeneral := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let V : E1 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let μ₀Bar : E1 → ℝ := fun z ↦ (partitionFunction 1 V)⁻¹ * indirectNormConst 1 V id 1 z
  let q₀ : E1 → E1 → ℝ := fun _ z' ↦ μ₀Bar z'
  let κ := extendedMMKernel 1 V id 1 μ₀Bar q₀
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  let c1 : ℝ := (1 * 1 / (2 * Real.pi)) ^ ((1 : ℝ) / 2)
  have hInt : Integrable (boltzmannWeight 1 V) volume := by
    have hrew : boltzmannWeight 1 V = fun x ↦ c1⁻¹ * gaussianReactionKernelPDF 1 1 1 x 0 := by
      ext x; rw [gaussianReactionKernelPDF_apply, Nat.cast_one, boltzmannWeight_apply, sub_zero]
      dsimp only [V, c1]; rw [← mul_assoc, inv_mul_cancel₀ (by positivity : c1 ≠ 0), one_mul]
      congr 1; ring
    rw [hrew]
    exact (integrable_gaussianReactionKernelPDF_left zero_lt_one zero_lt_one 0).const_mul _
  have hZ : 0 < partitionFunction 1 V := partitionFunction_pos hInt
  have hμ_meas : Measurable μ₀Bar :=
    measurable_const.mul (measurable_indirectNormConst measurable_id (by norm_num) hInt)
  have hμ_pos : ∀ z, 0 < μ₀Bar z := fun z ↦
    mul_pos (inv_pos.mpr hZ) (indirectNormConst_pos zero_lt_one zero_lt_one hV measurable_id hInt z)
  have hq_meas : Measurable (Function.uncurry q₀) := hμ_meas.comp measurable_snd
  have hq_pos : ∀ z z', 0 < q₀ z z' := fun _ z' ↦ hμ_pos z'
  have hq_prob : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') = 1 := fun _ ↦ by
    have hsnd := congrArg (fun M : Measure E1 ↦ M univ)
      (snd_extendedTargetMeasure zero_lt_one zero_lt_one hV measurable_id hInt)
    have hprob : IsProbabilityMeasure (extendedTargetMeasure 1 V id 1) :=
      isProbabilityMeasure_extendedTargetMeasure zero_lt_one zero_lt_one hV measurable_id hInt
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hsnd
    exact hsnd.symm
  have hdiag : ∀ w, κ w {w} = 0 := fun w ↦ by
    rw [show κ w = extendedMMKernel 1 V id 1 μ₀Bar q₀ w from rfl,
      extendedMMKernel_apply' (by norm_num : (0 : ℝ) ≤ 1 * 1) hV measurable_id hInt hμ_meas
        hq_meas w (measurableSet_singleton w)]
    have hvol0 : (volume.prod volume : Measure (E1 × E1)) {w} = 0 := by
      rw [show ({w} : Set (E1 × E1)) = {w.1} ×ˢ {w.2} by ext ⟨u, v⟩; simp [Prod.ext_iff],
        Measure.prod_prod, measure_singleton (μ := (volume : Measure E1)) w.1, zero_mul]
    have hacc0 : (∫⁻ w' in {w}, extendedAcceptedDensity 1 V id 1 μ₀Bar q₀ w w'
        ∂(volume.prod volume)) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]
    have hrej0 : extendedRejectionProb 1 V id 1 μ₀Bar q₀ w = 0 := by
      rw [extendedRejectionProb_apply]
      have hα_one : ∀ z z', extendedMicroAcceptProb 1 V id 1 μ₀Bar z z' = 1 := fun z z' ↦ by
        rw [extendedMicroAcceptProb_apply]
        have hN_z := indirectNormConst_pos zero_lt_one zero_lt_one hV measurable_id hInt z
        have hN_z' := indirectNormConst_pos zero_lt_one zero_lt_one hV measurable_id hInt z'
        have hne : ENNReal.ofReal (indirectNormConst 1 V id 1 z) * ENNReal.ofReal (μ₀Bar z') ≠ 0 :=
          mul_ne_zero (ENNReal.ofReal_pos.mpr hN_z).ne' (ENNReal.ofReal_pos.mpr (hμ_pos z')).ne'
        have heq : ENNReal.ofReal (indirectNormConst 1 V id 1 z') * ENNReal.ofReal (μ₀Bar z) =
            ENNReal.ofReal (indirectNormConst 1 V id 1 z) * ENNReal.ofReal (μ₀Bar z') := by
          dsimp only [μ₀Bar]
          rw [← ENNReal.ofReal_mul hN_z'.le, ← ENNReal.ofReal_mul hN_z.le]
          congr 1; ring
        rw [ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero
            (πHat := fun u ↦ ENNReal.ofReal (μ₀Bar u))
            (πTilde := fun u ↦ ENNReal.ofReal (indirectNormConst 1 V id 1 u)) hne,
          heq, ENNReal.div_self hne
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
          min_self]
      have hcg_one : ∀ z z', coarseAcceptProb μ₀Bar q₀ z z' = 1 := fun z z' ↦ by
        rw [coarseAcceptProb_def]
        have hne : ENNReal.ofReal (μ₀Bar z) * ENNReal.ofReal (q₀ z z') ≠ 0 :=
          mul_ne_zero (ENNReal.ofReal_pos.mpr (hμ_pos z)).ne'
            (ENNReal.ofReal_pos.mpr (hq_pos z z')).ne'
        have heq : ENNReal.ofReal (μ₀Bar z') * ENNReal.ofReal (q₀ z' z) =
            ENNReal.ofReal (μ₀Bar z) * ENNReal.ofReal (q₀ z z') := by
          dsimp only [q₀]; rw [mul_comm]
        rw [ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hne, heq,
          ENNReal.div_self hne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
          min_self]
      have hint_one : (∫⁻ w', extendedAcceptedDensity 1 V id 1 μ₀Bar q₀ w w'
          ∂(volume.prod volume)) = 1 := by
        have hacc := measurable_uncurry_extendedAcceptedDensity (by norm_num : (0 : ℝ) ≤ 1 * 1) hV
          measurable_id hInt hμ_meas hq_meas
        rw [lintegral_prod_symm _ hacc.of_uncurry_left.aemeasurable]
        have hinner (z' : E1) : (∫⁻ x', extendedAcceptedDensity 1 V id 1 μ₀Bar q₀ w (x', z')) =
            ENNReal.ofReal (q₀ w.2 z') := by
          have hm_ν : Measurable (fun x' ↦
              ENNReal.ofReal (indirectReconstructPDF 1 V id 1 z' x')) :=
            ((measurable_uncurry_indirectReconstructPDF (by norm_num : (0 : ℝ) ≤ 1 * 1) hV
              measurable_id hInt).of_uncurry_left).ennreal_ofReal
          have hrew : (fun x' ↦ extendedAcceptedDensity 1 V id 1 μ₀Bar q₀ w (x', z')) =
              fun x' ↦ ENNReal.ofReal (indirectReconstructPDF 1 V id 1 z' x') *
                ENNReal.ofReal (q₀ w.2 z') := by
            ext x'; rw [extendedAcceptedDensity_apply, hα_one, hcg_one, one_mul, mul_one]
          rw [hrew, lintegral_mul_const _ hm_ν]
          have hν_int : Integrable (indirectReconstructPDF 1 V id 1 z') volume := by
            rw [funext (indirectReconstructPDF_eq_gibbsPDF_biasedPotential zero_lt_one zero_lt_one
              V id z')]
            exact integrable_gibbsPDF (integrable_boltzmannWeight_biasedPotential measurable_id
              (by norm_num : (0 : ℝ) ≤ 1 * 1) hInt z')
          rw [← ofReal_integral_eq_lintegral_ofReal hν_int
            (ae_of_all _ (indirectReconstructPDF_nonneg (by norm_num : (0 : ℝ) ≤ 1 * 1) V id z')),
            integral_indirectReconstructPDF_eq_one zero_lt_one zero_lt_one measurable_id hInt z',
            ENNReal.ofReal_one, one_mul]
        simp_rw [hinner]
        exact hq_prob w.2
      rw [hint_one, tsub_self]
    rw [hacc0, hrej0, mul_zero, add_zero]
  exact ⟨hq_pos, hq_prob, hdiag, isAperiodicGeneral_extendedMMKernel zero_lt_one zero_lt_one hV
    measurable_id hInt hμ_meas hq_meas hμ_pos hq_pos (fun z ↦ (hq_prob z).le)⟩

end TheoremOneCounterexamples

/-! ### Part 2: Finite-$K$ Algorithm 1 Kernel, Section 4.3 $\lambda \to 0^+$ Limit, and Benchmark -/

section AlgorithmOneAndParameterLimits

variable {d n : ℕ}

private lemma etvDist_withDensity_add_dirac_withDensity_eq
    [NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d)))]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (r : ℝ≥0∞) (x₀ : EuclideanSpace ℝ (Fin d))
    [IsFiniteMeasure (volume.withDensity f + r • Measure.dirac x₀)]
    [IsFiniteMeasure (volume.withDensity g)] :
    etvDist (volume.withDensity f + r • Measure.dirac x₀) (volume.withDensity g) =
      r + (∫⁻ y, (f y - g y)) + ∫⁻ y, (g y - f y) := by
  let E_d := EuclideanSpace ℝ (Fin d)
  let μ1 : Measure E_d := volume.withDensity f + r • Measure.dirac x₀
  let μ2 : Measure E_d := volume.withDensity g
  change etvDist μ1 μ2 = r + (∫⁻ y, (f y - g y)) + ∫⁻ y, (g y - f y)
  rw [MeasureTheory.etvDist_eq_iSup_sub_add_iSup_sub]
  have h1 : (⨆ (A : Set E_d) (_ : MeasurableSet A), μ1 A - μ2 A) = r + ∫⁻ y, (f y - g y) := by
    apply le_antisymm
    · refine iSup₂_le fun A hA ↦ tsub_le_iff_left.2 ?_
      dsimp only [μ1, μ2]
      rw [add_apply, withDensity_apply _ hA, withDensity_apply _ hA, smul_apply,
        Measure.dirac_apply' x₀ hA, smul_eq_mul]
      have h_int : (∫⁻ y in A, f y) ≤ (∫⁻ y in A, g y) + ∫⁻ y, (f y - g y) := by
        calc (∫⁻ y in A, f y) ≤ ∫⁻ y in A, (g y + (f y - g y)) :=
              setLIntegral_mono' hA fun y _ ↦ le_add_tsub
          _ = (∫⁻ y in A, g y) + ∫⁻ y in A, (f y - g y) := lintegral_add_left hg _
          _ ≤ (∫⁻ y in A, g y) + ∫⁻ y, (f y - g y) :=
              add_le_add_right (setLIntegral_le_lintegral A (fun y ↦ f y - g y)) (∫⁻ y in A, g y)
      have hr_le : r * A.indicator 1 x₀ ≤ r := by by_cases hx : x₀ ∈ A <;> simp [hx]
      calc (∫⁻ y in A, f y) + r * A.indicator 1 x₀
          ≤ ((∫⁻ y in A, g y) + ∫⁻ y, (f y - g y)) + r := add_le_add h_int hr_le
        _ = (∫⁻ y in A, g y) + (r + ∫⁻ y, (f y - g y)) := by ac_rfl
    · let S0 : Set E_d := {y | g y ≤ f y}; have hS0 : MeasurableSet S0 := measurableSet_le hg hf
      let A0 : Set E_d := insert x₀ S0; have hA0 : MeasurableSet A0 := hS0.insert x₀
      have hae0 : (A0 : Set E_d) =ᵐ[volume] S0 := by
        refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_)
          (measure_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) x₀))
        simp only [A0, Set.mem_ofPred_eq, mem_insert_iff] at hy
        by_contra hne; rw [mem_singleton_iff] at hne; exact hy (by simp [hne])
      have hdiff0 : (∫⁻ y in S0, f y) = (∫⁻ y in S0, g y) + ∫⁻ y, (f y - g y) := by
        have h_all : (∫⁻ y, (f y - g y)) = ∫⁻ y in S0, (f y - g y) := by
          rw [← lintegral_indicator hS0]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ S0
          · rw [indicator_of_mem hy]
          · rw [indicator_of_notMem hy, tsub_eq_zero_of_le (le_of_not_ge hy)]
        rw [h_all, ← lintegral_add_left hg _]
        exact setLIntegral_congr_fun hS0 fun y hy ↦ (add_tsub_cancel_of_le hy).symm
      have h_eval : μ1 A0 - μ2 A0 = r + ∫⁻ y, (f y - g y) := by
        have hμ1 : μ1 A0 = (∫⁻ y in S0, g y) + (r + ∫⁻ y, (f y - g y)) := by
          dsimp only [μ1]
          rw [add_apply, withDensity_apply _ hA0, setLIntegral_congr hae0, hdiff0, smul_apply,
            Measure.dirac_apply' x₀ hA0, indicator_of_mem (mem_insert x₀ S0), Pi.one_apply,
            smul_eq_mul, mul_one]
          ac_rfl
        have hμ2 : μ2 A0 = ∫⁻ y in S0, g y := by
          dsimp only [μ2]; rw [withDensity_apply _ hA0, setLIntegral_congr hae0]
        rw [hμ1, hμ2, ENNReal.add_sub_cancel_left (hμ2 ▸ measure_ne_top μ2 A0)]
      exact h_eval ▸ le_iSup₂ (f := fun (A : Set E_d) (_ : MeasurableSet A) ↦ μ1 A - μ2 A) A0 hA0
  have h2 : (⨆ (A : Set E_d) (_ : MeasurableSet A), μ2 A - μ1 A) = ∫⁻ y, (g y - f y) := by
    apply le_antisymm
    · refine iSup₂_le fun A hA ↦ tsub_le_iff_left.2 ?_
      dsimp only [μ1, μ2]
      rw [add_apply, withDensity_apply _ hA, withDensity_apply _ hA]
      have h_int : (∫⁻ y in A, g y) ≤ (∫⁻ y in A, f y) + ∫⁻ y, (g y - f y) := by
        calc (∫⁻ y in A, g y) ≤ ∫⁻ y in A, (f y + (g y - f y)) :=
              setLIntegral_mono' hA fun y _ ↦ le_add_tsub
          _ = (∫⁻ y in A, f y) + ∫⁻ y in A, (g y - f y) := lintegral_add_left hf _
          _ ≤ (∫⁻ y in A, f y) + ∫⁻ y, (g y - f y) :=
              add_le_add_right (setLIntegral_le_lintegral A (fun y ↦ g y - f y)) (∫⁻ y in A, f y)
      calc (∫⁻ y in A, g y) ≤ (∫⁻ y in A, f y) + ∫⁻ y, (g y - f y) := h_int
        _ ≤ ((∫⁻ y in A, f y) + (r • Measure.dirac x₀) A) + ∫⁻ y, (g y - f y) :=
            add_le_add_left (le_add_right (a := ∫⁻ y in A, f y) le_rfl) (∫⁻ y, (g y - f y))
    · let S1 : Set E_d := {y | f y ≤ g y}; have hS1 : MeasurableSet S1 := measurableSet_le hf hg
      let A1 : Set E_d := S1 \ {x₀}
      have hA1 : MeasurableSet A1 := hS1.diff (measurableSet_singleton x₀)
      have hae1 : (A1 : Set E_d) =ᵐ[volume] S1 := by
        refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_)
          (measure_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) x₀))
        simp only [A1, Set.mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff] at hy
        by_contra hne; rw [mem_singleton_iff] at hne; exact hy (by simp [hne])
      have hdiff1 : (∫⁻ y in S1, g y) = (∫⁻ y in S1, f y) + ∫⁻ y, (g y - f y) := by
        have h_all : (∫⁻ y, (g y - f y)) = ∫⁻ y in S1, (g y - f y) := by
          rw [← lintegral_indicator hS1]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ S1
          · rw [indicator_of_mem hy]
          · rw [indicator_of_notMem hy, tsub_eq_zero_of_le (le_of_not_ge hy)]
        rw [h_all, ← lintegral_add_left hf _]
        exact setLIntegral_congr_fun hS1 fun y hy ↦ (add_tsub_cancel_of_le hy).symm
      have h_eval : μ2 A1 - μ1 A1 = ∫⁻ y, (g y - f y) := by
        have hμ1 : μ1 A1 = ∫⁻ y in S1, f y := by
          dsimp only [μ1]
          rw [add_apply, withDensity_apply _ hA1, setLIntegral_congr hae1, smul_apply,
            Measure.dirac_apply' x₀ hA1,
            indicator_of_notMem (fun h : x₀ ∈ A1 ↦ h.2 (mem_singleton x₀)),
            smul_zero, add_zero]
        have hμ2 : μ2 A1 = (∫⁻ y in S1, f y) + ∫⁻ y, (g y - f y) := by
          dsimp only [μ2]; rw [withDensity_apply _ hA1, setLIntegral_congr hae1, hdiff1]
        rw [hμ1, hμ2, ENNReal.add_sub_cancel_left (hμ1 ▸ measure_ne_top μ1 A1)]
      exact h_eval ▸ le_iSup₂ (f := fun (A : Set E_d) (_ : MeasurableSet A) ↦ μ2 A - μ1 A) A1 hA1
  rw [h1, h2]

/-- Idealized single-step extended transition law with exact $\nu_\lambda(\cdot; z')$ Stage-2
sampling: from $(x, z)$, propose $z' \sim q_0(\cdot \mid z)$, accept Stage 1 with probability
$\alpha_{\mathrm{CG}}(z' \mid z)$, sample $x'$ from a Markov kernel $M(x, z')$, accept Stage 2
with probability $\alpha_{\mathrm{F}}(z' \mid z)$, and stay at $(x, z)$ on rejection. -/
def extendedTwoStageKernel (M : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n) →
      Measure (EuclideanSpace ℝ (Fin d)))
    (β : ℝ) (_V : EuclideanSpace ℝ (Fin d) → ℝ)
    (_ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :=
  ((volume.withDensity (fun z' ↦ coarseAcceptProb μ₀Bar q₀ w.2 z' * ENNReal.ofReal (q₀ w.2 z') *
        extendedMicroAcceptProb β _V _ξ lam μ₀Bar w.2 z')).bind
      fun z' ↦ (M (w.1, z')).map fun x' ↦ (x', z')) +
    (1 - ∫⁻ z', coarseAcceptProb μ₀Bar q₀ w.2 z' * ENNReal.ofReal (q₀ w.2 z') *
      extendedMicroAcceptProb β _V _ξ lam μ₀Bar w.2 z') • Measure.dirac w

/-- Finite-$K$ MALA realization of Algorithm 1 at state $w = (x, z)$:
uses $K$ steps of `biasedMALAKernel β V ξ lam dt z'` starting from $x$ instead of exact
$\nu_\lambda(\cdot; z')$. -/
def extendedMMFiniteKMeasure (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (lam dt : ℝ)
    (K : ℕ) (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :=
  extendedTwoStageKernel (fun (x, z') ↦ ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) x))
    β V ξ lam μ₀Bar q₀ w

private lemma measurable_indirectReconstructMeasure_map_pair {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    Measurable (fun z' : EuclideanSpace ℝ (Fin n) ↦
      (indirectReconstructMeasure β V ξ lam z').map fun x' ↦ (x', z')) := by
  have hm_ν : Measurable (Function.uncurry fun z' x' ↦
      ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) :=
    (measurable_uncurry_indirectReconstructPDF (mul_pos hβ hlam).le hV hξ hInt).ennreal_ofReal
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hm_mk (z' : EuclideanSpace ℝ (Fin n)) :
      Measurable (fun x' : EuclideanSpace ℝ (Fin d) ↦ (x', z')) :=
    measurable_id.prodMk measurable_const
  have hmap_S (z' : EuclideanSpace ℝ (Fin n)) :
      ((indirectReconstructMeasure β V ξ lam z').map fun x' ↦ (x', z')) S =
        ∫⁻ x', ((fun x' : EuclideanSpace ℝ (Fin d) ↦ (x', z')) ⁻¹' S).indicator
          (fun x' ↦ ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) x' := by
    rw [Measure.map_apply (hm_mk z') hS,
      indirectReconstructMeasure_eq_withDensity_indirectReconstructPDF hβ hlam hV hξ hInt z',
      withDensity_apply _ (hS.preimage (hm_mk z')), lintegral_indicator (hS.preimage (hm_mk z'))]
  simp_rw [hmap_S]
  have hm_ind : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
      Set.indicator ((fun x' : EuclideanSpace ℝ (Fin d) ↦ (x', p.1)) ⁻¹' S)
        (fun x' ↦ ENNReal.ofReal (indirectReconstructPDF β V ξ lam p.1 x')) p.2) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
        Set.indicator ((fun x' : EuclideanSpace ℝ (Fin d) ↦ (x', p.1)) ⁻¹' S)
          (fun x' ↦ ENNReal.ofReal (indirectReconstructPDF β V ξ lam p.1 x')) p.2) =
        ({p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) | (p.2, p.1) ∈ S}).indicator
          (Function.uncurry fun z' x' ↦ ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) by
      ext ⟨z', x'⟩; by_cases hmem : (x', z') ∈ S <;> simp [hmem]]
    exact hm_ν.indicator (measurable_swap hS)
  exact hm_ind.lintegral_prod_right' (ν := volume)

/-- Identification of `extendedTwoStageKernel` using exact `indirectReconstructMeasure` with the
exact limiting kernel `extendedMMKernel`. -/
theorem extendedTwoStageKernel_indirectReconstructMeasure_eq_extendedMMKernel {β lam : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    extendedTwoStageKernel (fun p ↦ indirectReconstructMeasure β V ξ lam p.2)
        β V ξ lam μ₀Bar q₀ w =
      extendedMMKernel β V ξ lam μ₀Bar q₀ w := by
  have hβlam : 0 ≤ β * lam := (mul_pos hβ hlam).le
  have hm_F := measurable_uncurry_extendedMicroAcceptProb hβlam hξ hInt hμ
  have hm_cg : Measurable (fun z' ↦ coarseAcceptProb μ₀Bar q₀ w.2 z') := by
    have hq_enn : Measurable (Function.uncurry fun u v ↦ ENNReal.ofReal (q₀ u v)) :=
      hq.ennreal_ofReal
    simpa only [Function.comp_def, coarseAcceptProb_def] using
      (ProbabilityTheory.measurable_uncurry_mhAcceptProb hμ.ennreal_ofReal
        hq_enn).of_uncurry_left (x := w.2)
  have hm_w : Measurable (fun z' ↦ coarseAcceptProb μ₀Bar q₀ w.2 z' * ENNReal.ofReal (q₀ w.2 z') *
      extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z') :=
    (hm_cg.mul (hq.of_uncurry_left.ennreal_ofReal)).mul hm_F.of_uncurry_left
  have hm_ν : Measurable (Function.uncurry fun z' x' ↦
      ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) :=
    (measurable_uncurry_indirectReconstructPDF hβlam hV hξ hInt).ennreal_ofReal
  have hm_bind := measurable_indirectReconstructMeasure_map_pair hβ hlam hV hξ hInt
  have hm_coeS (S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)))
      (hS : MeasurableSet S) :
      Measurable (fun z' ↦ ((indirectReconstructMeasure β V ξ lam z').map
        fun x' ↦ (x', z')) S) :=
    (Measure.measurable_coe hS).comp hm_bind
  ext S hS
  rw [extendedTwoStageKernel, add_apply, Measure.bind_apply hS hm_bind.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul volume hm_w (hm_coeS S hS),
    extendedMMKernel_apply' hβlam hV hξ hInt hμ hq w hS]
  have hacc_eq : (∫⁻ z', (coarseAcceptProb μ₀Bar q₀ w.2 z' * ENNReal.ofReal (q₀ w.2 z') *
        extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z') *
      ((indirectReconstructMeasure β V ξ lam z').map fun x' ↦ (x', z')) S) =
      ∫⁻ w' in S, extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w w' ∂(volume.prod volume) := by
    have h1 (z' : EuclideanSpace ℝ (Fin n)) :
        ((indirectReconstructMeasure β V ξ lam z').map fun x' ↦ (x', z')) S =
          ∫⁻ x', ((fun x' ↦ (x', z')) ⁻¹' S).indicator
            (fun x' ↦ ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) x' := by
      have hm_mk : Measurable (fun x' : EuclideanSpace ℝ (Fin d) ↦ (x', z')) :=
        measurable_id.prodMk measurable_const
      rw [Measure.map_apply hm_mk hS,
        indirectReconstructMeasure_eq_withDensity_indirectReconstructPDF hβ hlam hV hξ hInt z',
        withDensity_apply _ (hS.preimage hm_mk), lintegral_indicator (hS.preimage hm_mk)]
    simp_rw [h1]
    have hacc := measurable_uncurry_extendedAcceptedDensity hβlam hV hξ hInt hμ hq
    rw [← lintegral_indicator hS,
      lintegral_prod_symm _ (hacc.of_uncurry_left.indicator hS).aemeasurable]
    refine lintegral_congr fun z' ↦ ?_
    have hm_slice : Measurable (fun x' ↦ ((fun x' ↦ (x', z')) ⁻¹' S).indicator
        (fun x' ↦ ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x')) x') :=
      hm_ν.of_uncurry_left.indicator (hS.preimage (measurable_id.prodMk measurable_const))
    rw [← lintegral_const_mul _ hm_slice]
    refine lintegral_congr fun x' ↦ ?_
    by_cases hmem : (x', z') ∈ S
    · simp only [hmem, mem_preimage, indicator_of_mem, extendedAcceptedDensity_apply]; ring
    · simp [hmem]
  have hrej_eq : (1 - ∫⁻ z', coarseAcceptProb μ₀Bar q₀ w.2 z' * ENNReal.ofReal (q₀ w.2 z') *
        extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z') =
      extendedRejectionProb β V ξ lam μ₀Bar q₀ w := by
    rw [extendedRejectionProb_apply]
    congr 1
    have hacc := measurable_uncurry_extendedAcceptedDensity hβlam hV hξ hInt hμ hq
    rw [lintegral_prod_symm _ hacc.of_uncurry_left.aemeasurable]
    refine lintegral_congr fun z' ↦ ?_
    have hrew : (fun x' ↦ extendedAcceptedDensity β V ξ lam μ₀Bar q₀ w (x', z')) =
        fun x' ↦ (coarseAcceptProb μ₀Bar q₀ w.2 z' * ENNReal.ofReal (q₀ w.2 z') *
          extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z') *
          ENNReal.ofReal (indirectReconstructPDF β V ξ lam z' x') := by
      ext x'; rw [extendedAcceptedDensity_apply]; ring
    rw [hrew, lintegral_const_mul _ hm_ν.of_uncurry_left]
    have hν_int : Integrable (indirectReconstructPDF β V ξ lam z') volume := by
      rw [funext (indirectReconstructPDF_eq_gibbsPDF_biasedPotential hβ hlam V ξ z')]
      exact integrable_gibbsPDF (integrable_boltzmannWeight_biasedPotential hξ hβlam hInt z')
    rw [← ofReal_integral_eq_lintegral_ofReal hν_int
      (ae_of_all _ (indirectReconstructPDF_nonneg hβlam V ξ z')),
      integral_indirectReconstructPDF_eq_one hβ hlam hξ hInt z', ENNReal.ofReal_one, mul_one]
  exact congrArg₂ (· + ·) hacc_eq (by
    rw [smul_apply, Measure.dirac_apply' w hS, smul_eq_mul, mul_comm, hrej_eq])

private lemma biasedMALAKernel_eq_withDensity_add_dirac {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hdt : 0 < dt) (hV : Continuous V) (hξ : Continuous ξ) :
    ∃ (acc : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
      (rej : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞),
      Measurable (Function.uncurry acc) ∧ Measurable rej ∧
      ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d),
        biasedMALAKernel β V ξ lam dt p.1 p.2 =
          volume.withDensity (acc p) + rej p • Measure.dirac p.2 := by
  let E_n := EuclideanSpace ℝ (Fin n)
  let E_d := EuclideanSpace ℝ (Fin d)
  let P := (E_n × E_d) × E_d
  have hm_fderiv : Measurable (Function.uncurry fun z x ↦ fderiv ℝ (biasedPotential V ξ lam z) x) :=
    measurable_fderiv_with_param ℝ (f := biasedPotential V ξ lam)
      ((hV.comp continuous_snd).add
        (continuous_const.mul (((hξ.comp continuous_snd).sub continuous_fst).norm.pow 2)))
  have hm_grad : Measurable (Function.uncurry fun z x ↦ gradient (biasedPotential V ξ lam z) x) :=
    (InnerProductSpace.toDual ℝ E_d).symm.continuous.measurable.comp hm_fderiv
  have hm_mean : Measurable (Function.uncurry fun z x ↦ biasedEMMean V ξ lam dt z x) :=
    measurable_snd.sub (hm_grad.const_smul dt)
  have hm_prop : Measurable (fun p : P ↦
      ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt p.1.1 p.1.2 p.2)) := by
    let cov : Matrix (Fin d) (Fin d) ℝ := (2 * β⁻¹ * dt) • 1
    have hfn : (fun p : P ↦ biasedEMProposalPDF β V ξ lam dt p.1.1 p.1.2 p.2) = fun p ↦
        (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.2 - biasedEMMean V ξ lam dt p.1.1 p.1.2,
            cov⁻¹.toEuclideanLin (p.2 - biasedEMMean V ξ lam dt p.1.1 p.1.2)⟫ / 2) := by
      ext p; rcases p with ⟨⟨z, x⟩, x'⟩
      simp [biasedEMProposalPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def, cov]
    have hdiff : Measurable (fun p : P ↦ p.2 - biasedEMMean V ξ lam dt p.1.1 p.1.2) :=
      measurable_snd.sub (hm_mean.comp measurable_fst)
    have hlin : Measurable (fun p : P ↦
        cov⁻¹.toEuclideanLin (p.2 - biasedEMMean V ξ lam dt p.1.1 p.1.2)) :=
      (LinearMap.continuous_of_finiteDimensional cov⁻¹.toEuclideanLin).measurable.comp hdiff
    have hm_real : Measurable (fun p : P ↦ biasedEMProposalPDF β V ξ lam dt p.1.1 p.1.2 p.2) := by
      rw [hfn]
      exact measurable_const.mul (Real.continuous_exp.measurable.comp
        (((continuous_inner.measurable.comp (hdiff.prodMk hlin)).neg).div_const 2))
    exact hm_real.ennreal_ofReal
  let acc : (E_n × E_d) → E_d → ℝ≥0∞ := fun p x' ↦
    ProbabilityTheory.mhAcceptProb
        (fun y ↦ ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam p.1) y))
        (fun u v ↦ ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt p.1 u v)) p.2 x' *
      ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt p.1 p.2 x')
  have hm_acc : Measurable (Function.uncurry acc) := by
    have hm_boltz : Measurable (fun q : E_n × E_d ↦
        ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam q.1) q.2)) := by
      simp_rw [boltzmannWeight_apply, biasedPotential_apply]
      have hcont_bp : Continuous (fun q : E_n × E_d ↦ V q.2 + (lam / 2) * ‖ξ q.2 - q.1‖ ^ 2) :=
        (hV.comp continuous_snd).add
          (continuous_const.mul (((hξ.comp continuous_snd).sub continuous_fst).norm.pow 2))
      exact (Real.continuous_exp.comp (continuous_const.mul hcont_bp)).measurable.ennreal_ofReal
    have hm_π : Measurable (fun p : P ↦
        ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam p.1.1) p.1.2)) :=
      hm_boltz.comp measurable_fst
    have hm_π' : Measurable (fun p : P ↦
        ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam p.1.1) p.2)) :=
      hm_boltz.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hm_q_rev : Measurable (fun p : P ↦
        ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt p.1.1 p.2 p.1.2)) :=
      hm_prop.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    have hm_mh : Measurable (fun p : P ↦
        ProbabilityTheory.mhAcceptProb
          (fun y ↦ ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam p.1.1) y))
          (fun u v ↦ ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt p.1.1 u v)) p.1.2 p.2) :=
      Measurable.ite ((hm_π.mul hm_prop) (measurableSet_singleton 0)) measurable_const
        (measurable_const.min ((hm_π'.mul hm_q_rev).div (hm_π.mul hm_prop)))
    exact hm_mh.mul hm_prop
  let rej : E_n × E_d → ℝ≥0∞ := fun p ↦ 1 - ∫⁻ x', acc p x'
  have hm_rej : Measurable rej := measurable_const.sub (hm_acc.lintegral_prod_right' (ν := volume))
  refine ⟨acc, rej, hm_acc, hm_rej, fun p ↦ ?_⟩
  let πp : E_d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (boltzmannWeight β (biasedPotential V ξ lam p.1) y)
  let qp : E_d → E_d → ℝ≥0∞ := fun u v ↦ ENNReal.ofReal (biasedEMProposalPDF β V ξ lam dt p.1 u v)
  have hπp_meas : Measurable πp :=
    (measurable_boltzmannWeight β (measurable_biasedPotential hV.measurable hξ.measurable
      lam p.1)).ennreal_ofReal
  have hqp_meas : Measurable (Function.uncurry qp) :=
    (measurable_uncurry_biasedEMProposalPDF (measurable_biasedEMMean V ξ lam dt p.1)).ennreal_ofReal
  have hP_mark : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel volume qp) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel volume hqp_meas
      (lintegral_biasedEMProposalPDF_eq_one hβ hdt)
  have hα_meas : Measurable (Function.uncurry (ProbabilityTheory.mhAcceptProb πp qp)) :=
    ProbabilityTheory.measurable_uncurry_mhAcceptProb hπp_meas hqp_meas
  rw [biasedMALAKernel_def]
  change ProbabilityTheory.mhKernel volume πp qp p.2 =
    volume.withDensity (acc p) + rej p • Measure.dirac p.2
  rw [ProbabilityTheory.mhKernel_apply volume hπp_meas hqp_meas
      (fun _ _ ↦ ENNReal.ofReal_ne_top) p.2,
    ← withDensity_mul _ (hqp_meas.of_uncurry_left (x := p.2)) (hα_meas.of_uncurry_left (x := p.2)),
    ProbabilityTheory.acceptRejectRejectionProb_eq_one_sub
      (ProbabilityTheory.proposalDensityKernel volume qp) hα_meas p.2
      (ProbabilityTheory.mhAcceptProb_le_one πp qp p.2),
    ProbabilityTheory.proposalDensityKernel_apply volume hqp_meas p.2,
    lintegral_withDensity_eq_lintegral_mul volume (hqp_meas.of_uncurry_left (x := p.2))
      (hα_meas.of_uncurry_left (x := p.2))]
  congr 1
  · congr 1; ext x'; dsimp only [acc, πp, qp]; exact mul_comm _ _
  · congr 2; refine lintegral_congr fun x' ↦ ?_; dsimp only [acc, πp, qp]; exact mul_comm _ _

private lemma measurable_biasedMALAKernel_pow_map_pair {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hdt : 0 < dt) (hV : Continuous V) (hξ : Continuous ξ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    Measurable (fun z' : EuclideanSpace ℝ (Fin n) ↦
      ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) x₀).map fun x' ↦ (x', z')) := by
  let E_n := EuclideanSpace ℝ (Fin n)
  let E_d := EuclideanSpace ℝ (Fin d)
  obtain ⟨acc, rej, hm_acc, hm_rej, hmala_apply⟩ :=
    biasedMALAKernel_eq_withDensity_add_dirac (lam := lam) hβ hdt hV hξ
  have hm_step : Measurable (fun p : E_n × E_d ↦ biasedMALAKernel β V ξ lam dt p.1 p.2) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have hS_eval (p : E_n × E_d) : biasedMALAKernel β V ξ lam dt p.1 p.2 S =
        (∫⁻ x' in S, acc p x') + S.indicator 1 p.2 * rej p := by
      rw [hmala_apply p, add_apply, withDensity_apply _ hS, smul_apply,
        Measure.dirac_apply' p.2 hS, smul_eq_mul, mul_comm]
    simp_rw [hS_eval]
    have hm_intS : Measurable (fun p : E_n × E_d ↦ ∫⁻ x' in S, acc p x') := by
      have h_ind : Measurable (fun q : (E_n × E_d) × E_d ↦ S.indicator (acc q.1) q.2) := by
        rw [show (fun q : (E_n × E_d) × E_d ↦ S.indicator (acc q.1) q.2) =
            Set.indicator (univ ×ˢ S) (Function.uncurry acc) by
          ext ⟨p, x'⟩; by_cases hx' : x' ∈ S <;> simp [hx']]
        exact hm_acc.indicator (MeasurableSet.univ.prod hS)
      simpa only [← lintegral_indicator hS] using h_ind.lintegral_prod_right' (ν := volume)
    exact hm_intS.add (((measurable_const.indicator hS).comp measurable_snd).mul hm_rej)
  let Kstep : Kernel (E_n × E_d) E_d := ⟨fun p ↦ biasedMALAKernel β V ξ lam dt p.1 p.2, hm_step⟩
  have : IsMarkovKernel Kstep := ⟨fun p ↦
    (isMarkovKernel_biasedMALAKernel hβ hdt hV.measurable hξ.measurable
      (measurable_biasedEMMean V ξ lam dt p.1)).isProbabilityMeasure p.2⟩
  let M : Kernel (E_n × E_d) (E_n × E_d) := Kernel.deterministic Prod.fst measurable_fst ×ₖ Kstep
  have hM_eq (p : E_n × E_d) :
      M p = (biasedMALAKernel β V ξ lam dt p.1 p.2).map (Prod.mk p.1) := by
    dsimp only [M, Kstep]
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
    rfl
  have hM_pow (k : ℕ) (p : E_n × E_d) :
      (M ^ k) p = ((biasedMALAKernel β V ξ lam dt p.1 ^ k) p.2).map (Prod.mk p.1) := by
    have hm_p1 : Measurable (Prod.mk p.1 : E_d → E_n × E_d) := measurable_const.prodMk measurable_id
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Kernel.one_def, Kernel.one_def, Kernel.id_apply, Kernel.id_apply,
        Measure.map_dirac]
    | succ j ih =>
      rw [show j + 1 = 1 + j from Nat.add_comm j 1, Kernel.pow_add M 1 j, pow_one,
        Kernel.comp_apply, ih,
        Measure.bind_map (hm_p1.aemeasurable (μ := (biasedMALAKernel β V ξ lam dt p.1 ^ j) p.2))
          (Kernel.measurable M).aemeasurable]
      simp_rw [hM_eq]
      rw [← Measure.map_bind (Kernel.measurable _).aemeasurable hm_p1.aemeasurable,
        ← Kernel.comp_apply]
      nth_rw 1 [← pow_one (biasedMALAKernel β V ξ lam dt p.1)]
      rw [← Kernel.pow_add]
  have hswap (z' : E_n) : ((M ^ K) (z', x₀)).map Prod.swap =
      ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) x₀).map fun x' ↦ (x', z') := by
    rw [hM_pow K (z', x₀),
      Measure.map_map measurable_swap (measurable_const.prodMk measurable_id :
        Measurable (Prod.mk z' : E_d → E_n × E_d))]
    rfl
  have hm_base : Measurable (fun z' : E_n ↦ ((M ^ K) (z', x₀)).map Prod.swap) :=
    (Measure.measurable_map _ measurable_swap).comp
      ((M ^ K).measurable.comp (measurable_id.prodMk measurable_const))
  rw [show (fun z' : E_n ↦
      ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) x₀).map fun x' ↦ (x', z')) =
      fun z' : E_n ↦ ((M ^ K) (z', x₀)).map Prod.swap from funext fun z' ↦ (hswap z').symm]
  exact hm_base

private lemma exists_withDensity_add_dirac_pow_biasedMALAKernel {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hdt : 0 < dt) (hV : Continuous V) (hξ : Continuous ξ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    ∃ (fK : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
      (rK : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
      Measurable fK ∧ Measurable rK ∧
      ∀ z' : EuclideanSpace ℝ (Fin n),
        ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) x₀) =
          volume.withDensity (fun y ↦ fK (z', y)) + rK z' • Measure.dirac x₀ := by
  let E_n := EuclideanSpace ℝ (Fin n)
  let E_d := EuclideanSpace ℝ (Fin d)
  obtain ⟨acc, rej, hm_acc, hm_rej, hmala_apply⟩ :=
    biasedMALAKernel_eq_withDensity_add_dirac (lam := lam) hβ hdt hV hξ
  induction K with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, measurable_const, measurable_const, fun z' ↦ ?_⟩
    ext S hS
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, add_apply, withDensity_apply _ hS,
      lintegral_zero, zero_add, one_smul]
  | succ k ih =>
    obtain ⟨fk, rk, hfk, hrk, hrep⟩ := ih
    let f_next : E_n × E_d → ℝ≥0∞ := fun p ↦
      (∫⁻ x, fk (p.1, x) * acc (p.1, x) p.2) + fk p * rej p + rk p.1 * acc (p.1, x₀) p.2
    let r_next : E_n → ℝ≥0∞ := fun z' ↦ rk z' * rej (z', x₀)
    have hm_int : Measurable (fun p : E_n × E_d ↦ ∫⁻ x, fk (p.1, x) * acc (p.1, x) p.2) := by
      have hm_prod : Measurable (fun q : (E_n × E_d) × E_d ↦
          fk (q.1.1, q.2) * acc (q.1.1, q.2) q.1.2) :=
        (hfk.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hm_acc.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
            (measurable_snd.comp measurable_fst)))
      exact hm_prod.lintegral_prod_right' (ν := volume)
    have hf_next : Measurable f_next := by
      have hm_acc_x0 : Measurable (fun p : E_n × E_d ↦ acc (p.1, x₀) p.2) :=
        hm_acc.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      exact (hm_int.add (hfk.mul hm_rej)).add ((hrk.comp measurable_fst).mul hm_acc_x0)
    have hr_next : Measurable r_next :=
      hrk.mul (hm_rej.comp (measurable_id.prodMk measurable_const))
    refine ⟨f_next, r_next, hf_next, hr_next, fun z' ↦ ?_⟩
    have : IsMarkovKernel (biasedMALAKernel β V ξ lam dt z') :=
      isMarkovKernel_biasedMALAKernel hβ hdt hV.measurable hξ.measurable
        (measurable_biasedEMMean V ξ lam dt z')
    have hfk_z : Measurable (fun y : E_d ↦ fk (z', y)) :=
      hfk.comp (measurable_const.prodMk measurable_id)
    ext S hS
    rw [show k + 1 = 1 + k from Nat.add_comm k 1,
      Kernel.pow_add (biasedMALAKernel β V ξ lam dt z') 1 k, pow_one, Kernel.comp_apply,
      hrep z', Measure.bind_apply hS (Kernel.aemeasurable _), add_apply,
      lintegral_add_measure, lintegral_withDensity_eq_lintegral_mul volume
        hfk_z ((biasedMALAKernel β V ξ lam dt z').measurable_coe hS),
      lintegral_smul_measure, lintegral_dirac' _
        ((biasedMALAKernel β V ξ lam dt z').measurable_coe hS)]
    have hstep_S (x : E_d) : biasedMALAKernel β V ξ lam dt z' x S =
        (∫⁻ y in S, acc (z', x) y) + S.indicator 1 x * rej (z', x) := by
      rw [hmala_apply (z', x), add_apply, withDensity_apply _ hS, smul_apply,
        Measure.dirac_apply' x hS, smul_eq_mul, mul_comm]
    simp_rw [hstep_S]
    have h_swap : (∫⁻ x, fk (z', x) * ∫⁻ y in S, acc (z', x) y) =
        ∫⁻ y in S, ∫⁻ x, fk (z', x) * acc (z', x) y := by
      have hm_xy : Measurable (fun q : E_d × E_d ↦
          S.indicator (fun y ↦ fk (z', q.1) * acc (z', q.1) y) q.2) := by
        have hm0 : Measurable (fun q : E_d × E_d ↦ fk (z', q.1) * acc (z', q.1) q.2) :=
          (hfk_z.comp measurable_fst).mul
            (hm_acc.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
        rw [show (fun q : E_d × E_d ↦
            S.indicator (fun y ↦ fk (z', q.1) * acc (z', q.1) y) q.2) =
            Set.indicator (univ ×ˢ S)
              (fun q : E_d × E_d ↦ fk (z', q.1) * acc (z', q.1) q.2) by
          ext ⟨x, y⟩; by_cases hy : y ∈ S <;> simp [hy]]
        exact hm0.indicator (MeasurableSet.univ.prod hS)
      have hL : (∫⁻ x, fk (z', x) * ∫⁻ y in S, acc (z', x) y) =
          ∫⁻ x, ∫⁻ y, S.indicator (fun y ↦ fk (z', x) * acc (z', x) y) y := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_const_mul _ (hm_acc.of_uncurry_left (x := (z', x))),
          ← lintegral_indicator hS]
      have hR : (∫⁻ y in S, ∫⁻ x, fk (z', x) * acc (z', x) y) =
          ∫⁻ y, ∫⁻ x, S.indicator (fun y ↦ fk (z', x) * acc (z', x) y) y := by
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ S <;> simp [hy]
      rw [hL, hR, lintegral_lintegral_swap
        (f := fun x y ↦ S.indicator (fun y ↦ fk (z', x) * acc (z', x) y) y) hm_xy.aemeasurable]
    have h_ind : (∫⁻ x, fk (z', x) * (S.indicator 1 x * rej (z', x))) =
        ∫⁻ y in S, fk (z', y) * rej (z', y) := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx]
    have hm_int_S : Measurable (fun x : E_d ↦ ∫⁻ y in S, acc (z', x) y) := by
      have hm_ind_acc : Measurable (fun q : E_d × E_d ↦ S.indicator (acc (z', q.1)) q.2) := by
        have hm_acc_z : Measurable (fun q : E_d × E_d ↦ acc (z', q.1) q.2) :=
          hm_acc.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        rw [show (fun q : E_d × E_d ↦ S.indicator (acc (z', q.1)) q.2) =
            Set.indicator (univ ×ˢ S)
              (fun q : E_d × E_d ↦ acc (z', q.1) q.2) by
          ext ⟨x, y⟩; by_cases hy : y ∈ S <;> simp [hy]]
        exact hm_acc_z.indicator (MeasurableSet.univ.prod hS)
      simpa only [← lintegral_indicator hS] using hm_ind_acc.lintegral_prod_right' (ν := volume)
    have hm_term1 : Measurable (fun x : E_d ↦ fk (z', x) * ∫⁻ y in S, acc (z', x) y) :=
      hfk_z.mul hm_int_S
    dsimp only [Pi.mul_apply]
    simp_rw [mul_add]
    rw [lintegral_add_left hm_term1, h_swap, h_ind, smul_add, withDensity_apply _ hS,
      smul_apply, Measure.dirac_apply' x₀ hS, smul_eq_mul]
    dsimp only [f_next, r_next]
    rw [lintegral_add_left, lintegral_add_left, ← lintegral_const_mul]
    · ring
    · exact hm_acc.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    · exact hm_int.comp (measurable_const.prodMk measurable_id)
    · exact (hm_int.comp (measurable_const.prodMk measurable_id)).add
        (hfk_z.mul (hm_rej.comp (measurable_const.prodMk measurable_id)))

/-- **Section 4.1 Algorithm 1 ($K \to \infty$ MALA burn-in limit)**: for any fixed extended state
$w = (x, z)$ and step size $\delta t > 0$, the finite-$K$ Algorithm 1 step law
`extendedMMFiniteKMeasure` converges in total variation norm to the exact Markov transition kernel
`extendedMMKernel ... w` as the number of biased MALA steps $K \to \infty$. -/
theorem tendsto_tvDist_extendedMMFiniteKMeasure_zero {β lam dt : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hβ : 0 < β) (hlam : 0 < lam) (hdt : 0 < dt)
    (hV : Continuous V) (hξ : Continuous ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    (w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun K : ℕ ↦ tvDist
      (extendedMMFiniteKMeasure β V ξ lam dt K μ₀Bar q₀ w)
      (extendedMMKernel β V ξ lam μ₀Bar q₀ w)) atTop (𝓝 0) := by
  have hβlam : 0 ≤ β * lam := (mul_pos hβ hlam).le
  let E_n := EuclideanSpace ℝ (Fin n)
  let E_d := EuclideanSpace ℝ (Fin d)
  let ν1 := volume.withDensity fun z' ↦ coarseAcceptProb μ₀Bar q₀ w.2 z' *
    ENNReal.ofReal (q₀ w.2 z') * extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z'
  have hm_F := measurable_uncurry_extendedMicroAcceptProb hβlam hξ.measurable hInt hμ
  have hm_cg : Measurable (fun z' ↦ coarseAcceptProb μ₀Bar q₀ w.2 z') := by
    have hq_enn : Measurable (Function.uncurry fun u v ↦ ENNReal.ofReal (q₀ u v)) :=
      hq.ennreal_ofReal
    simpa only [Function.comp_def, coarseAcceptProb_def] using
      (ProbabilityTheory.measurable_uncurry_mhAcceptProb hμ.ennreal_ofReal
        hq_enn).of_uncurry_left (x := w.2)
  have hm_w : Measurable (fun z' ↦ coarseAcceptProb μ₀Bar q₀ w.2 z' * ENNReal.ofReal (q₀ w.2 z') *
      extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z') :=
    (hm_cg.mul (hq.of_uncurry_left.ennreal_ofReal)).mul hm_F.of_uncurry_left
  have hν1_le : ν1 univ ≤ 1 := by
    dsimp only [ν1]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc (∫⁻ z', coarseAcceptProb μ₀Bar q₀ w.2 z' * ENNReal.ofReal (q₀ w.2 z') *
          extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z')
        ≤ ∫⁻ z', 1 * ENNReal.ofReal (q₀ w.2 z') * 1 := by
          refine lintegral_mono fun z' ↦ ?_
          have h1 : coarseAcceptProb μ₀Bar q₀ w.2 z' ≤ 1 := by
            rw [coarseAcceptProb_def]; exact ProbabilityTheory.mhAcceptProb_le_one _ _ _ _
          have h2 : extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z' ≤ 1 := by
            rw [extendedMicroAcceptProb_apply]
            exact ProbabilityTheory.delayedAcceptanceProb_le_one _ _ _ _
          exact mul_le_mul (mul_le_mul_left h1 _) h2 bot_le bot_le
      _ = ∫⁻ z', ENNReal.ofReal (q₀ w.2 z') := by simp
      _ ≤ 1 := hq_le w.2
  have : IsFiniteMeasure ν1 := ⟨hν1_le.trans_lt ENNReal.one_lt_top⟩
  let rejMass : ℝ≥0∞ := 1 - ∫⁻ z', coarseAcceptProb μ₀Bar q₀ w.2 z' *
    ENNReal.ofReal (q₀ w.2 z') * extendedMicroAcceptProb β V ξ lam μ₀Bar w.2 z'
  let g_pdf : E_n × E_d → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (indirectReconstructPDF β V ξ lam p.1 p.2)
  have hg_pdf : Measurable g_pdf :=
    (measurable_uncurry_indirectReconstructPDF hβlam hV.measurable hξ.measurable
      hInt).ennreal_ofReal
  have hm_k2 :=
    measurable_indirectReconstructMeasure_map_pair hβ hlam hV.measurable hξ.measurable hInt
  let k₂ : E_n → Measure (E_d × E_n) :=
    fun z' ↦ (indirectReconstructMeasure β V ξ lam z').map fun x' ↦ (x', z')
  have hmala_mark (z' : E_n) : IsMarkovKernel (biasedMALAKernel β V ξ lam dt z') :=
    isMarkovKernel_biasedMALAKernel hβ hdt hV.measurable hξ.measurable
      (measurable_biasedEMMean V ξ lam dt z')
  have hν_prob (z' : E_n) : IsProbabilityMeasure (indirectReconstructMeasure β V ξ lam z') :=
    isProbabilityMeasure_indirectReconstructMeasure hξ.measurable hβlam hInt z'
  let mk_z (z' : E_n) : E_d → E_d × E_n := fun x' ↦ (x', z')
  have hmk_z (z' : E_n) : Measurable (mk_z z') := measurable_id.prodMk measurable_const
  have hk₁_prob (K : ℕ) (z' : E_n) : IsProbabilityMeasure
      (((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) w.1).map fun x' ↦ (x', z')) := by
    have := hmala_mark z'
    exact ⟨by rw [Measure.map_apply (hmk_z z') MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hk₂_prob (z' : E_n) : IsProbabilityMeasure (k₂ z') := by
    have := hν_prob z'
    exact ⟨by rw [Measure.map_apply (hmk_z z') MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let errFn (K : ℕ) (z' : E_n) : ℝ := tvDist
    (((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) w.1).map fun x' ↦ (x', z'))
    (k₂ z')
  have hpoint (z' : E_n) : Tendsto (fun K : ℕ ↦ errFn K z') atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ tvDist_nonneg)
      (fun _ ↦ MeasureTheory.tvDist_map_le (measurable_id.prodMk measurable_const) _ _)
      (tendsto_tvDist_pow_biasedMALAKernel_zero hβ hlam hdt hV.measurable hξ.measurable
        (measurable_biasedEMMean V ξ lam dt z') hInt w.1)
  have herr_meas (K : ℕ) : Measurable (errFn K) := by
    rcases eq_or_ne d 0 with rfl | hd
    · have herr0 : errFn K = fun _ ↦ 0 := by
        ext z'
        have := hmala_mark z'; have := hν_prob z'
        have hprob_eq : ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) w.1) =
            indirectReconstructMeasure β V ξ lam z' := by
          ext A _
          rcases A.subsingleton_of_subsingleton.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
          · simp
          · rw [Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty x),
              measure_univ, measure_univ]
        simp [errFn, k₂, hprob_eq]; rfl
      rw [herr0]; exact measurable_const
    · have : NeZero d := ⟨hd⟩
      obtain ⟨fK, rK, hfK, hrK, hrepK⟩ :=
        exists_withDensity_add_dirac_pow_biasedMALAKernel (lam := lam) hβ hdt hV hξ w.1 K
      let k₁ : E_n → Measure (E_d × E_n) :=
        fun z' ↦ ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) w.1).map fun x' ↦ (x', z')
      have h_eq (z' : E_n) : errFn K z' =
          (rK z' + (∫⁻ y, (fK (z', y) - g_pdf (z', y))) +
            ∫⁻ y, (g_pdf (z', y) - fK (z', y))).toReal := by
        have htv_eq : errFn K z' = tvDist
            ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) w.1)
            (indirectReconstructMeasure β V ξ lam z') := by
          apply le_antisymm
          · exact MeasureTheory.tvDist_map_le (measurable_id.prodMk measurable_const) _ _
          · let mk_z : E_d → E_d × E_n := fun x' ↦ (x', z')
            have hmk_z : Measurable mk_z := measurable_id.prodMk measurable_const
            have hfst1 : (k₁ z').map Prod.fst =
                ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) w.1) := by
              ext B hB; dsimp only [k₁]
              rw [Measure.map_apply measurable_fst hB,
                Measure.map_apply hmk_z (hB.preimage measurable_fst)]
              rfl
            have hfst2 : (k₂ z').map Prod.fst = indirectReconstructMeasure β V ξ lam z' := by
              ext B hB; dsimp only [k₂]
              rw [Measure.map_apply measurable_fst hB,
                Measure.map_apply hmk_z (hB.preimage measurable_fst)]
              rfl
            rw [← hfst1, ← hfst2]
            exact MeasureTheory.tvDist_map_le measurable_fst _ _
        let fKz : E_d → ℝ≥0∞ := fun y ↦ fK (z', y)
        let gKz : E_d → ℝ≥0∞ := fun y ↦ g_pdf (z', y)
        have hfKz : Measurable fKz := hfK.comp (measurable_const.prodMk measurable_id)
        have hgKz : Measurable gKz := hg_pdf.comp (measurable_const.prodMk measurable_id)
        have hν_eq : indirectReconstructMeasure β V ξ lam z' = volume.withDensity gKz :=
          indirectReconstructMeasure_eq_withDensity_indirectReconstructPDF hβ hlam hV.measurable
            hξ.measurable hInt z'
        have : IsFiniteMeasure (volume.withDensity fKz + rK z' • Measure.dirac w.1) := by
          rw [← hrepK z']; have := hmala_mark z'; infer_instance
        have : IsFiniteMeasure (volume.withDensity gKz) := by
          rw [← hν_eq]; have := hν_prob z'; infer_instance
        rw [htv_eq, tvDist, hrepK z', hν_eq,
          etvDist_withDensity_add_dirac_withDensity_eq hfKz hgKz (rK z') w.1]
      rw [show errFn K = fun z' : E_n ↦
          (rK z' + (∫⁻ y, (fK (z', y) - g_pdf (z', y))) +
            ∫⁻ y, (g_pdf (z', y) - fK (z', y))).toReal from funext h_eq]
      exact ((hrK.add ((hfK.sub hg_pdf).lintegral_prod_right' (ν := volume))).add
        ((hg_pdf.sub hfK).lintegral_prod_right' (ν := volume))).ennreal_toReal
  have herr_bd (K : ℕ) (z' : E_n) : ‖errFn K z'‖ ≤ 2 := by
    let k₁z := ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) w.1).map fun x' ↦ (x', z')
    have : IsProbabilityMeasure k₁z := hk₁_prob K z'
    have : IsProbabilityMeasure (k₂ z') := hk₂_prob z'
    have hetv2 : etvDist k₁z (k₂ z') ≤ 2 := by
      calc etvDist k₁z (k₂ z') ≤ 2 * 1 := by
            rw [MeasureTheory.etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)]
            intro A _; exact le_add_of_le_right prob_le_one
        _ = 2 := mul_one 2
    rw [Real.norm_eq_abs, abs_of_nonneg tvDist_nonneg]
    change tvDist k₁z (k₂ z') ≤ 2
    rw [tvDist]
    simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hetv2
  have hbound (K : ℕ) :
      tvDist (extendedMMFiniteKMeasure β V ξ lam dt K μ₀Bar q₀ w)
        (extendedMMKernel β V ξ lam μ₀Bar q₀ w) ≤ 2 * ∫ z', errFn K z' ∂ν1 := by
    have hm_k1 := measurable_biasedMALAKernel_pow_map_pair (lam := lam) hβ hdt hV hξ w.1 K
    let k₁ : E_n → Measure (E_d × E_n) :=
      fun z' ↦ ((biasedMALAKernel β V ξ lam dt z' ^ K : Kernel _ _) w.1).map fun x' ↦ (x', z')
    have (z' : E_n) : IsProbabilityMeasure (k₁ z') := hk₁_prob K z'
    have (z' : E_n) : IsProbabilityMeasure (k₂ z') := hk₂_prob z'
    have hfin_k1 : IsFiniteMeasure (ν1.bind k₁) := ⟨by
      rw [Measure.bind_apply MeasurableSet.univ hm_k1.aemeasurable]
      simp only [measure_univ, lintegral_one]; exact measure_lt_top ν1 univ⟩
    have hfin_rej : IsFiniteMeasure (rejMass • Measure.dirac w) := ⟨by
      simp only [smul_apply, Measure.dirac_apply' w MeasurableSet.univ,
        indicator_of_mem (mem_univ w), Pi.one_apply, smul_eq_mul, mul_one]
      exact tsub_le_self.trans_lt ENNReal.one_lt_top⟩
    have h_univ_eq : (ν1.bind k₁ + rejMass • Measure.dirac w) univ =
        (ν1.bind k₂ + rejMass • Measure.dirac w) univ := by
      rw [add_apply, add_apply, Measure.bind_apply MeasurableSet.univ hm_k1.aemeasurable,
        Measure.bind_apply MeasurableSet.univ hm_k2.aemeasurable]
      simp [measure_univ]
    have hetv : etvDist (ν1.bind k₁ + rejMass • Measure.dirac w)
        (ν1.bind k₂ + rejMass • Measure.dirac w) ≤
        2 * ∫⁻ z', ENNReal.ofReal (errFn K z') ∂ν1 := by
      rw [MeasureTheory.etvDist_le_two_mul_iff h_univ_eq]; intro A hA
      rw [add_apply, add_apply, Measure.bind_apply hA hm_k1.aemeasurable,
        Measure.bind_apply hA hm_k2.aemeasurable]
      have h_pt (z' : E_n) : k₁ z' A ≤ k₂ z' A + ENNReal.ofReal (errFn K z') := by
        have habs := MeasureTheory.abs_measureReal_sub_le_tvDist (μ := k₁ z') (ν := k₂ z') hA
        rw [Measure.real_def, Measure.real_def] at habs
        have hle_real : (k₁ z' A).toReal ≤ (k₂ z' A).toReal + errFn K z' := by
          linarith [(abs_le.mp habs).2]
        rw [← ENNReal.ofReal_toReal (measure_ne_top (k₁ z') A),
          ← ENNReal.ofReal_toReal (measure_ne_top (k₂ z') A),
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg tvDist_nonneg]
        exact ENNReal.ofReal_le_ofReal hle_real
      have hm_k2A : Measurable (fun z' : E_n ↦ k₂ z' A) := (Measure.measurable_coe hA).comp hm_k2
      calc (∫⁻ z', k₁ z' A ∂ν1) + (rejMass • Measure.dirac w) A
          ≤ (∫⁻ z', (k₂ z' A + ENNReal.ofReal (errFn K z')) ∂ν1) +
              (rejMass • Measure.dirac w) A :=
            add_le_add_left (lintegral_mono h_pt) _
        _ = (∫⁻ z', k₂ z' A ∂ν1) + (∫⁻ z', ENNReal.ofReal (errFn K z') ∂ν1) +
              (rejMass • Measure.dirac w) A := by
            rw [lintegral_add_left hm_k2A]
        _ = (∫⁻ z', k₂ z' A ∂ν1) + (rejMass • Measure.dirac w) A +
              ∫⁻ z', ENNReal.ofReal (errFn K z') ∂ν1 := by abel
    have herr_int : Integrable (errFn K) ν1 :=
      (integrable_const (2 : ℝ)).mono' (herr_meas K).aestronglyMeasurable
        (ae_of_all _ (herr_bd K))
    rw [← extendedTwoStageKernel_indirectReconstructMeasure_eq_extendedMMKernel hβ hlam
        hV.measurable hξ.measurable hInt hμ hq w]
    change tvDist (ν1.bind k₁ + rejMass • Measure.dirac w)
      (ν1.bind k₂ + rejMass • Measure.dirac w) ≤ 2 * ∫ z', errFn K z' ∂ν1
    have hlint_eq :=
      ofReal_integral_eq_lintegral_ofReal herr_int (ae_of_all _ fun _ ↦ tvDist_nonneg)
    rw [← hlint_eq] at hetv
    rw [tvDist]
    have hmono := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (integral_nonneg (μ := ν1) fun _ ↦ tvDist_nonneg)] at hmono
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) hbound (by
    simpa only [integral_zero, mul_zero] using (tendsto_integral_of_dominated_convergence (μ := ν1)
      (fun _ ↦ (2 : ℝ)) (fun K ↦ (herr_meas K).aestronglyMeasurable) (integrable_const (2 : ℝ))
      (fun K ↦ ae_of_all _ (herr_bd K)) (ae_of_all _ hpoint)).const_mul 2)

/-- **Section 4.3 ($\lambda \to 0^+$ limit)**: at $\lambda = 0$, the biased potential collapses
to the original potential $V$. -/
@[simp] theorem biasedPotential_zero (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    biasedPotential V ξ 0 z = V := by
  ext x; simp [biasedPotential_apply]

/-- At $\lambda = 0$, the indirect reconstruction measure $\nu_0(\cdot; z)$ coincides with the
exact microscopic Gibbs measure `gibbsMeasure β V`. -/
@[simp] theorem indirectReconstructMeasure_zero (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    indirectReconstructMeasure β V ξ 0 z = gibbsMeasure β V := by
  rw [indirectReconstructMeasure_def, biasedPotential_zero]

/-- At $\lambda = 0$, `biasedMALAKernel` is reversible with respect to `gibbsMeasure β V`. -/
theorem isReversible_biasedMALAKernel_zero {β dt : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (hV : Measurable V) (hξ : Measurable ξ) :
    (biasedMALAKernel β V ξ 0 dt z).IsReversible (gibbsMeasure β V) := by
  simpa only [indirectReconstructMeasure_zero] using
    isReversible_biasedMALAKernel (lam := 0) hV hξ (measurable_biasedEMMean V ξ 0 dt z)

/-- **Section 4.3 pointwise limit as $\lambda \to 0^+$**: for any fixed $x \in \mathbb{R}^d$ and
$z \in \mathbb{R}^n$, $\nu_\lambda(x; z) \to \mu(x)$ as $\lambda \to 0^+$. -/
theorem tendsto_indirectReconstructPDF_nhdsGT_zero {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hV : Measurable V) (hξ : Measurable ξ)
    (hInt : Integrable (boltzmannWeight β V) volume)
    (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun lam : ℝ ↦ indirectReconstructPDF β V ξ lam z x) (𝓝[>] 0)
      (𝓝 (gibbsPDF β V x)) := by
  have hcont (y : EuclideanSpace ℝ (Fin d)) :
      Continuous (fun lam : ℝ ↦ boltzmannWeight β (biasedPotential V ξ lam z) y) := by
    simp_rw [boltzmannWeight_apply, biasedPotential_apply]
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.add ((continuous_id.div_const 2).mul continuous_const)))
  have hpt_lim (y : EuclideanSpace ℝ (Fin d)) :
      Tendsto (fun lam : ℝ ↦ boltzmannWeight β (biasedPotential V ξ lam z) y)
        (𝓝[>] 0) (𝓝 (boltzmannWeight β V y)) := by
    simpa only [biasedPotential_zero] using
      (hcont y).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  have hZ_lim : Tendsto (fun lam : ℝ ↦ partitionFunction β (biasedPotential V ξ lam z))
      (𝓝[>] 0) (𝓝 (partitionFunction β V)) := by
    simp_rw [partitionFunction_def]
    refine tendsto_integral_filter_of_dominated_convergence (boltzmannWeight β V)
      (eventually_mem_nhdsWithin.mono fun lam _ ↦ (measurable_boltzmannWeight β
        (measurable_biasedPotential hV hξ lam z)).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun lam hlam ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (boltzmannWeight_pos _ _ _)]
        exact boltzmannWeight_biasedPotential_le (mul_pos hβ (mem_Ioi.mp hlam)).le V ξ z y)
      hInt (ae_of_all _ hpt_lim)
  have hmain : Tendsto (fun lam : ℝ ↦ gibbsPDF β (biasedPotential V ξ lam z) x) (𝓝[>] 0)
      (𝓝 (gibbsPDF β V x)) := by
    simp_rw [gibbsPDF_apply]; exact (hZ_lim.inv₀ (partitionFunction_pos hInt).ne').mul (hpt_lim x)
  exact hmain.congr' (eventually_mem_nhdsWithin.mono fun lam hlam ↦
    (indirectReconstructPDF_eq_gibbsPDF_biasedPotential hβ (mem_Ioi.mp hlam) V ξ z x).symm)

/-- **Intended-domain 2D harmonic-Gaussian benchmark**: on $(d, n) = (2, 1)$ with isotropic
harmonic potential $V(x) = \frac{1}{2}\lVert x\rVert^2$, linear projection reaction coordinate
$\xi(x) = x_0 \cdot e_0$, exact macroscopic proxy $\bar{\mu}_0 = q_0(z' \mid \cdot)$ given by
Gaussian random walk / Gibbs density, all hypotheses of Theorem 1 hold simultaneously — verifying
joint non-vacuity and full ergodicity to `extendedTargetMeasure` and microscopic Gibbs
marginalization to `gibbsMeasure`. -/
theorem harmonicGaussian_extendedMMKernel_benchmark :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let E1 := EuclideanSpace ℝ (Fin 1)
    let V : E2 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let ξ : E2 → E1 := scalarReactionCoord (fun x ↦ x 0)
    let μ₀Bar : E1 → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / 2)
    let q₀ : E1 → E1 → ℝ := ProbabilityTheory.gaussianRWStepPDF 1
    let η := extendedTargetMeasure 1 V ξ 1
    let κ := extendedMMKernel 1 V ξ 1 μ₀Bar q₀
    IsProbabilityMeasure η ∧
      η.map Prod.fst = gibbsMeasure 1 V ∧
      κ.IsReversible η ∧
      Kernel.IsIrreducible η κ ∧
      κ.IsAperiodicGeneral ∧
      (∀ w₀, Tendsto (fun k : ℕ ↦ tvDist ((κ ^ k : Kernel _ _) w₀) η) atTop (𝓝 0)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let E1 := EuclideanSpace ℝ (Fin 1)
  let V : E2 → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let ξ : E2 → E1 := scalarReactionCoord (fun x ↦ x 0)
  let μ₀Bar : E1 → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / 2)
  let q₀ : E1 → E1 → ℝ := ProbabilityTheory.gaussianRWStepPDF 1
  let η := extendedTargetMeasure 1 V ξ 1
  let κ := extendedMMKernel 1 V ξ 1 μ₀Bar q₀
  have hV : Measurable V := ((continuous_norm.pow 2).div_const 2).measurable
  have hξ : Measurable ξ :=
    measurable_scalarReactionCoord (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hInt : Integrable (boltzmannWeight 1 V) volume := by
    have hrew : boltzmannWeight 1 V =
        fun x ↦ (2 * Real.pi) * gaussianReactionKernelPDF 2 1 1 x 0 := by
      ext x; rw [gaussianReactionKernelPDF_apply, boltzmannWeight_apply]
      norm_num; dsimp only [V]; field_simp [Real.pi_ne_zero]
    rw [hrew]
    exact (integrable_gaussianReactionKernelPDF_left zero_lt_one zero_lt_one 0).const_mul _
  have hμ : Measurable μ₀Bar :=
    (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)).measurable
  have hq : Measurable (Function.uncurry q₀) :=
    ProbabilityTheory.measurable_uncurry_gaussianRWStepPDF 1
  obtain ⟨hrev, _, hirr, haper, htv⟩ := convergence_extendedMMKernel zero_lt_one zero_lt_one
    hV hξ hInt hμ hq (fun _ ↦ Real.exp_pos _) (ProbabilityTheory.gaussianRWStepPDF_pos zero_lt_one)
    (ProbabilityTheory.lintegral_gaussianRWStepPDF_eq_one zero_lt_one)
  exact ⟨isProbabilityMeasure_extendedTargetMeasure zero_lt_one zero_lt_one hV hξ hInt,
    fst_extendedTargetMeasure zero_lt_one zero_lt_one hV hξ hInt, hrev, hirr, haper, htv⟩

end AlgorithmOneAndParameterLimits

end Papers.arxiv_2003_11962
