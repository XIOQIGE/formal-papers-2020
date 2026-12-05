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

public import Papers.arxiv_2002_09324.MicroMacroKernel

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Quantitative Convergence Rate of mM-MCMC under Exact Reconstruction

This module formalizes Algorithm 1, Section 4.2, and Appendix A of `arXiv:2002.09324v1`:

1. **Algorithm 1 (`\label{algo:mM-MCMC}`) two-stage transition law**:
   * Fiber reconstruction measure `fiberReconMeasure` on $\Sigma(z)$ with density $\bar{\nu}(\cdot
     \mid z)$ relative to `rcCoareaMeasure ξ z`, and exact setwise equivalence
     `algorithm1_twoStage_eq_microMacroKernel` with `microMacroKernel`.
2. **Appendix A (`\label{app:relationKandD}`, `\label{eq:relationKandD}`) — exact $k$-step kernel
   decomposition**:
   * Macroscopic rejection probability `coarseRejectionProb` ($\mathcal{C}(z)$) and unified
     recursive $k$-step accepted coarse transition density `coarseIterDensity` with joint
     measurability `measurable_uncurry_coarseIterDensity`.
   * Exact $k$-step decompositions `coarseMHKernel_pow_apply` and
     `microMacroKernel_pow_apply_of_exact`, plus the measure-theoretic fiber disintegration forms
     `microMacroKernel_pow_fiberDisintegration_ennreal` and
     `microMacroKernel_pow_fiberDisintegration_real` (`\label{eq:mMkernelrewritten}`).
3. **Section 4.2 (`\label{thm:ergodicity_mM-MCMC}`, `\label{eq:ergodic_bound_TV}`,
   `\label{eq:boundedTV}`) — co-area TV contraction, Theorem 2, and uniform ergodicity**:
   * Co-area total-variation contraction `etvDist_withDensity_lift_le` and
     `tvDist_withDensity_lift_le`, $k$-step bounds `etvDist_pow_microMacroKernel_le_add` and
     `tvDist_pow_microMacroKernel_le_add`, compact-$H$ contraction
     `exists_coarseRejectionProb_le_lt_one_of_isCompact`, Theorem 2
     (`tvDist_pow_microMacroKernel_le_of_subset_compact` and `tvDist_pow_microMacroKernel_le`),
     and uniform ergodicity inheritance `uniform_ergodicity_microMacroKernel_of_coarse`.
4. **Compact-image non-vacuity witness (`compactSinReactionCoord_ergodicity_witness`)**:
   * Instantiation on $\mathbb{R}^2 \to \mathbb{R}^1$ with $\xi(x) = \sin(x_0)$ (compact image
     $[-1, 1]$) and a smooth confining potential, verifying all hypotheses of
     `tvDist_pow_microMacroKernel_le` jointly under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2002.09324».fiberReconMeasure` and
  `Papers.«arxiv-2002.09324».algorithm1_twoStage_eq_microMacroKernel`.
* `Papers.«arxiv-2002.09324».coarseRejectionProb`, `Papers.«arxiv-2002.09324».coarseIterDensity`,
  `Papers.«arxiv-2002.09324».measurable_uncurry_coarseIterDensity`,
  `Papers.«arxiv-2002.09324».coarseMHKernel_pow_apply`,
  `Papers.«arxiv-2002.09324».microMacroKernel_pow_apply_of_exact`,
  `Papers.«arxiv-2002.09324».microMacroKernel_pow_fiberDisintegration_ennreal`, and
  `Papers.«arxiv-2002.09324».microMacroKernel_pow_fiberDisintegration_real`.
* `Papers.«arxiv-2002.09324».etvDist_withDensity_lift_le`,
  `Papers.«arxiv-2002.09324».tvDist_withDensity_lift_le`,
  `Papers.«arxiv-2002.09324».etvDist_pow_microMacroKernel_le_add`,
  `Papers.«arxiv-2002.09324».tvDist_pow_microMacroKernel_le_add`,
  `Papers.«arxiv-2002.09324».exists_coarseRejectionProb_le_lt_one_of_isCompact`,
  `Papers.«arxiv-2002.09324».tvDist_pow_microMacroKernel_le_of_subset_compact`,
  `Papers.«arxiv-2002.09324».tvDist_pow_microMacroKernel_le`, and
  `Papers.«arxiv-2002.09324».uniform_ergodicity_microMacroKernel_of_coarse`.
* `Papers.«arxiv-2002.09324».sinFirstCoordRC` and
  `Papers.«arxiv-2002.09324».compactSinReactionCoord_ergodicity_witness`.

## Source correspondence

* `main.tex`:
  * `\label{algo:mM-MCMC}`: `fiberReconMeasure`, `algorithm1_twoStage_eq_microMacroKernel`.
  * `\label{app:relationKandD}`, `\label{eq:mMkernelrewritten}`, `\label{eq:relationKandD}`:
    `coarseRejectionProb`, `coarseIterDensity`, `coarseMHKernel_pow_apply`,
    `microMacroKernel_pow_apply_of_exact`, `microMacroKernel_pow_fiberDisintegration_ennreal`,
    `microMacroKernel_pow_fiberDisintegration_real`.
  * `\label{thm:ergodicity_mM-MCMC}`, `\label{eq:ergodic_bound_TV}`, `\label{eq:boundedTV}`:
    `etvDist_withDensity_lift_le`, `tvDist_withDensity_lift_le`,
    `exists_coarseRejectionProb_le_lt_one_of_isCompact`,
    `tvDist_pow_microMacroKernel_le_of_subset_compact`, `tvDist_pow_microMacroKernel_le`,
    `uniform_ergodicity_microMacroKernel_of_coarse`, `compactSinReactionCoord_ergodicity_witness`.
-/

public section

namespace Papers.arxiv_2002_09324

open MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

section AlgorithmOneAndDecomposition

variable {d n : ℕ}

/-- Fiber reconstruction measure $\bar{\nu}(\mathrm{d}x' \mid z) = \bar{\nu}(x' \mid z)\,
\mathrm{d}\sigma^{\mathrm{coarea}}_z(x')$ on $\Sigma(z) = \xi^{-1}(\{z\})$
(`\label{algo:mM-MCMC}`). -/
noncomputable def fiberReconMeasure (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (rcCoareaMeasure ξ z).withDensity (fun x' ↦ νBar x' z)

/-- Definitional unfolding of `fiberReconMeasure`. -/
theorem fiberReconMeasure_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) :
    fiberReconMeasure ξ νBar z = (rcCoareaMeasure ξ z).withDensity (fun x' ↦ νBar x' z) := by rfl

/-- Setwise evaluation of `fiberReconMeasure` on any measurable set $A \subseteq \mathbb{R}^d$. -/
@[simp, grind =]
theorem fiberReconMeasure_apply (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    fiberReconMeasure ξ νBar z A = ∫⁻ x' in A, νBar x' z ∂(rcCoareaMeasure ξ z) :=
  withDensity_apply _ hA

private lemma lintegral_fiberReconMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (z : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x', f x' ∂(fiberReconMeasure ξ νBar z) =
      ∫⁻ x', νBar x' z * f x' ∂(rcCoareaMeasure ξ z) := by
  have hνz : Measurable (fun x' ↦ νBar x' z) := hν.comp (measurable_id.prodMk measurable_const)
  rw [fiberReconMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hνz hf]; rfl

private lemma aemeasurable_lintegral_fiberReconMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun z ↦ ∫⁻ x', f x' ∂(fiberReconMeasure ξ νBar z)) volume := by
  have heq : (fun z ↦ ∫⁻ x', f x' ∂(fiberReconMeasure ξ νBar z)) =
      fun z ↦ ∫⁻ x', (νBar x' (ξ x') * f x') ∂(rcCoareaMeasure ξ z) := funext fun z ↦ by
    rw [lintegral_fiberReconMeasure hν z hf]
    exact lintegral_congr_ae ((ae_rcCoareaMeasure_eq hξ.1 z).mono fun x' hx' ↦ by
      dsimp only; rw [hx'])
  rw [heq]
  exact aemeasurable_lintegral_rcCoareaMeasure hξ ((hν.comp (measurable_id.prodMk hξ.1)).mul hf)

private lemma aemeasurable_fiberReconMeasure_apply
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    AEMeasurable (fun z ↦ fiberReconMeasure ξ νBar z A) volume := by
  have heq : (fun z ↦ fiberReconMeasure ξ νBar z A) =
      fun z ↦ ∫⁻ x', A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x' ∂(fiberReconMeasure ξ νBar z) :=
    funext fun z ↦ by rw [lintegral_indicator hA, setLIntegral_one]
  rw [heq]; exact aemeasurable_lintegral_fiberReconMeasure hξ hν (measurable_const.indicator hA)

/-- **Algorithm 1 (`\label{algo:mM-MCMC}`) two-stage transition law**: when $\bar{\nu}(\cdot \mid
z)$ integrates to $1$ on `rcCoareaMeasure ξ z` for `volume`-a.e. $z \in \mathbb{R}^n$ where
$q_0(\xi(x), z) \neq 0$ and $\int q_0(z, z')\,\mathrm{d}z' \le 1$, the two-stage algorithmic
procedure of Algorithm 1 assigns to every measurable set $A \subseteq \mathbb{R}^d$ the exact
transition probability `microMacroKernel μ ξ μBar0 q0 νBar x A`. -/
theorem algorithm1_twoStage_eq_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin d))
    (hν_ae : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      q0 (ξ x) z ≠ 0 → ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) = 1)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (∫⁻ z', coarseAcceptProb μBar0 q0 (ξ x) z' * q0 (ξ x) z' *
        ∫⁻ x' in A, microAcceptProb μ ξ μBar0 νBar x x' ∂(fiberReconMeasure ξ νBar z')) +
      A.indicator 1 x *
        ((1 - ∫⁻ z', coarseAcceptProb μBar0 q0 (ξ x) z' * q0 (ξ x) z') +
         ∫⁻ z', coarseAcceptProb μBar0 q0 (ξ x) z' * q0 (ξ x) z' *
           ∫⁻ x', (1 - microAcceptProb μ ξ μBar0 νBar x x') ∂(fiberReconMeasure ξ νBar z')) =
      microMacroKernel μ ξ μBar0 q0 νBar x A := by
  let αCG (z' : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
    coarseAcceptProb μBar0 q0 (ξ x) z' * q0 (ξ x) z'
  have hαCG_m : Measurable αCG :=
    ((measurable_uncurry_mhAcceptProb hμ0 hq0).of_uncurry_left).mul hq0.of_uncurry_left
  have hαCG_int_le : ∫⁻ z', αCG z' ≤ 1 := by
    refine (lintegral_mono fun z' ↦ ?_).trans (hq0_prob (ξ x))
    exact (mul_le_mul_left (mhAcceptProb_le_one _ _ _ _) _).trans_eq (one_mul _)
  let αF (x' : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := microAcceptProb μ ξ μBar0 νBar x x'
  have hαF_m : Measurable αF := (measurable_uncurry_microAcceptProb hμ hξ.1 hμ0 hν).of_uncurry_left
  have hq_m : Measurable (microMacroProposalDensity ξ μBar0 q0 νBar x) :=
    (measurable_uncurry_microMacroProposalDensity hξ.1 hμ0 hq0 hν).of_uncurry_left
  have hcoarea_set (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
      ∫⁻ x' in S, αF x' * microMacroProposalDensity ξ μBar0 q0 νBar x x' =
        ∫⁻ z', αCG z' * ∫⁻ x' in S, αF x' ∂(fiberReconMeasure ξ νBar z') := by
    let prodFn : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x' ↦ αF x' * microMacroProposalDensity ξ μBar0 q0 νBar x x'
    have hprod_m : Measurable prodFn := hαF_m.mul hq_m
    change ∫⁻ x' in S, prodFn x' = _
    rw [← lintegral_indicator hS, lintegral_eq_lintegral_rcCoareaMeasure hξ (hprod_m.indicator hS)]
    refine lintegral_congr fun z' ↦ ?_
    have hνz' : Measurable (fun x' ↦ νBar x' z') := hν.comp (measurable_id.prodMk measurable_const)
    let fibFn : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x' ↦ νBar x' z' * αF x'
    have hfib_m : Measurable fibFn := hνz'.mul hαF_m
    rw [fiberReconMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _ hνz' hαF_m hS]
    change _ = αCG z' * ∫⁻ x' in S, fibFn x' ∂(rcCoareaMeasure ξ z')
    rw [← lintegral_indicator hS, ← lintegral_const_mul _ (hfib_m.indicator hS)]
    refine lintegral_congr_ae ((ae_rcCoareaMeasure_eq hξ.1 z').mono fun x' hx' ↦ ?_)
    by_cases hxS : x' ∈ S
    · simp only [indicator_of_mem hxS, prodFn, fibFn, microMacroProposalDensity_apply, hx',
        αCG, αF]; ac_rfl
    · simp [indicator_of_notMem hxS]
  rw [microMacroKernel_apply' hμ hξ.1 hμ0 hq0 hq0_top hν hν_top x hA, ← hcoarea_set A hA]
  congr 2
  have huniv := hcoarea_set univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at huniv; rw [huniv]
  have hf1_ae : AEMeasurable (fun z' ↦ αCG z' * ∫⁻ x', αF x' ∂(fiberReconMeasure ξ νBar z'))
      volume := hαCG_m.aemeasurable.mul (aemeasurable_lintegral_fiberReconMeasure hξ hν hαF_m)
  have hsum_cg : (∫⁻ z', αCG z' * ∫⁻ x', αF x' ∂(fiberReconMeasure ξ νBar z')) +
      (∫⁻ z', αCG z' * ∫⁻ x', (1 - αF x') ∂(fiberReconMeasure ξ νBar z')) = ∫⁻ z', αCG z' := by
    rw [← lintegral_add_left' hf1_ae]
    refine lintegral_congr_ae (hν_ae.mono fun z' hz' ↦ ?_)
    dsimp only
    by_cases hqz' : q0 (ξ x) z' = 0
    · simp [αCG, hqz']
    · rw [← mul_add, ← lintegral_add_left hαF_m]
      have hpt : (fun x' ↦ αF x' + (1 - αF x')) = fun _ ↦ (1 : ℝ≥0∞) :=
        funext fun x' ↦ add_tsub_cancel_of_le (microAcceptProb_le_one _ _ _ _ x x')
      rw [hpt, lintegral_const, fiberReconMeasure_apply _ _ _ MeasurableSet.univ,
        Measure.restrict_univ, hz' hqz', mul_one, mul_one]
  have hacc_le_cg : (∫⁻ z', αCG z' * ∫⁻ x', αF x' ∂(fiberReconMeasure ξ νBar z')) ≤
      ∫⁻ z', αCG z' := hsum_cg ▸ le_self_add
  have hacc_fin : (∫⁻ z', αCG z' * ∫⁻ x', αF x' ∂(fiberReconMeasure ξ νBar z')) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hacc_le_cg.trans hαCG_int_le)
  have hrej_fine : ∫⁻ z', αCG z' * ∫⁻ x', (1 - αF x') ∂(fiberReconMeasure ξ νBar z') =
      (∫⁻ z', αCG z') - ∫⁻ z', αCG z' * ∫⁻ x', αF x' ∂(fiberReconMeasure ξ νBar z') := by
    rw [← hsum_cg, ENNReal.add_sub_cancel_left hacc_fin]
  change (1 - ∫⁻ z', αCG z') +
      (∫⁻ z', αCG z' * ∫⁻ x', (1 - αF x') ∂(fiberReconMeasure ξ νBar z')) =
    1 - ∫⁻ z', αCG z' * ∫⁻ x', αF x' ∂(fiberReconMeasure ξ νBar z')
  rw [hrej_fine, tsub_add_tsub_cancel hαCG_int_le hacc_le_cg]

/-- Macroscopic rejection probability $\mathcal{C}(z) = 1 - \int \alpha_{CG}(z' \mid z)\,
q_0(z' \mid z)\,\mathrm{d}z'$ (`\label{eq:mMkernelrewritten}`). -/
noncomputable def coarseRejectionProb (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  1 - ∫⁻ z', coarseAcceptProb μBar0 q0 z z' * q0 z z'

/-- Definitional unfolding of `coarseRejectionProb`. -/
theorem coarseRejectionProb_def (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    coarseRejectionProb μBar0 q0 =
      fun z ↦ 1 - ∫⁻ z', coarseAcceptProb μBar0 q0 z z' * q0 z z' := by rfl

/-- Pointwise evaluation of `coarseRejectionProb`. -/
@[simp, grind =]
theorem coarseRejectionProb_apply (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) :
    coarseRejectionProb μBar0 q0 z =
      1 - ∫⁻ z', coarseAcceptProb μBar0 q0 z z' * q0 z z' := by rfl

private lemma coarseRejectionProb_ne_top (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin n)) : coarseRejectionProb μBar0 q0 z ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

private lemma measurable_coarseRejectionProb
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) :
    Measurable (coarseRejectionProb μBar0 q0) :=
  measurable_const.sub (((measurable_uncurry_mhAcceptProb hμ0 hq0).mul hq0).lintegral_prod_right')

/-- Recursive $k$-step accepted Lebesgue transition density $p_k(z, z')$ of `coarseMHKernel`
(`\label{app:relationKandD}`). -/
noncomputable def coarseIterDensity (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞
  | 0, _, _ => 0
  | k + 1, z, z' =>
      (∫⁻ w, coarseIterDensity μBar0 q0 k z w * (coarseAcceptProb μBar0 q0 w z' * q0 w z')) +
        coarseIterDensity μBar0 q0 k z z' * coarseRejectionProb μBar0 q0 z' +
        (coarseRejectionProb μBar0 q0 z) ^ k * (coarseAcceptProb μBar0 q0 z z' * q0 z z')

/-- At $k = 0$, `coarseIterDensity` vanishes identically. -/
@[simp, grind =]
theorem coarseIterDensity_zero (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z z' : EuclideanSpace ℝ (Fin n)) : coarseIterDensity μBar0 q0 0 z z' = 0 := by rfl

/-- Unified single-step recursion for `coarseIterDensity` at $k + 1$. -/
@[simp, grind =]
theorem coarseIterDensity_succ (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (k : ℕ) (z z' : EuclideanSpace ℝ (Fin n)) :
    coarseIterDensity μBar0 q0 (k + 1) z z' =
      (∫⁻ w, coarseIterDensity μBar0 q0 k z w * (coarseAcceptProb μBar0 q0 w z' * q0 w z')) +
        coarseIterDensity μBar0 q0 k z z' * coarseRejectionProb μBar0 q0 z' +
        (coarseRejectionProb μBar0 q0 z) ^ k * (coarseAcceptProb μBar0 q0 z z' * q0 z z') := by rfl

/-- At $k = 1$, `coarseIterDensity` reduces to $\alpha_{CG}(z' \mid z)\,q_0(z' \mid z)$. -/
theorem coarseIterDensity_one (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z z' : EuclideanSpace ℝ (Fin n)) :
    coarseIterDensity μBar0 q0 1 z z' = coarseAcceptProb μBar0 q0 z z' * q0 z z' := by simp

/-- Joint Borel measurability of `(z, z') ↦ coarseIterDensity μBar0 q0 k z z'`. -/
theorem measurable_uncurry_coarseIterDensity
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (k : ℕ) :
    Measurable (Function.uncurry (coarseIterDensity μBar0 q0 k)) := by
  have hp1 := (measurable_uncurry_mhAcceptProb hμ0 hq0).mul hq0
  have hc := measurable_coarseRejectionProb hμ0 hq0
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hprod : Measurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) ↦ coarseIterDensity μBar0 q0 k q.1.1 q.2 *
          (coarseAcceptProb μBar0 q0 q.2 q.1.2 * q0 q.2 q.1.2)) :=
      (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hp1.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact ((hprod.lintegral_prod_right').add (ih.mul (hc.comp measurable_snd))).add
      (((hc.comp measurable_fst).pow_const k).mul hp1)

private lemma coarseIterDensity_eq_zero_of_q0_eq_zero
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {z' : EuclideanSpace ℝ (Fin n)} (hz' : ∀ w, q0 w z' = 0) :
    ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)), coarseIterDensity μBar0 q0 k z z' = 0
  | 0, _ => rfl
  | k + 1, z => by simp [coarseIterDensity_succ, hz', coarseIterDensity_eq_zero_of_q0_eq_zero hz' k]

private lemma coarseMHKernel_apply_eq_withDensity_add_dirac
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1) (z : EuclideanSpace ℝ (Fin n)) :
    coarseMHKernel μBar0 q0 z =
      volume.withDensity (fun z' ↦ coarseAcceptProb μBar0 q0 z z' * q0 z z') +
        coarseRejectionProb μBar0 q0 z • Measure.dirac z := by
  have : IsMarkovKernel (proposalDensityKernel volume q0) :=
    isMarkovKernel_proposalDensityKernel volume hq0 hq0_prob
  have hα_m : Measurable (Function.uncurry (coarseAcceptProb μBar0 q0)) :=
    measurable_uncurry_mhAcceptProb hμ0 hq0
  rw [coarseMHKernel_apply μBar0 q0 hμ0 hq0 hq0_top z]
  congr 1
  · rw [← withDensity_mul volume hq0.of_uncurry_left hα_m.of_uncurry_left]
    congr 1; funext z'; exact mul_comm _ _
  · congr 1
    rw [acceptRejectRejectionProb_eq_one_sub (proposalDensityKernel volume q0) hα_m z
      (mhAcceptProb_le_one μBar0 q0 z), proposalDensityKernel_apply volume hq0 z,
      lintegral_withDensity_eq_lintegral_mul volume hq0.of_uncurry_left hα_m.of_uncurry_left,
      coarseRejectionProb_apply]
    congr 1; exact lintegral_congr fun z' ↦ mul_comm _ _

/-- **Exact $k$-step decomposition of `coarseMHKernel`** (`\label{app:relationKandD}`). -/
theorem coarseMHKernel_pow_apply
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1) (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    ((coarseMHKernel μBar0 q0) ^ k) z =
      volume.withDensity (coarseIterDensity μBar0 q0 k z) +
        (coarseRejectionProb μBar0 q0 z) ^ k • Measure.dirac z := by
  have hp1 : Measurable (Function.uncurry fun w z' ↦ coarseAcceptProb μBar0 q0 w z' * q0 w z') :=
    (measurable_uncurry_mhAcceptProb hμ0 hq0).mul hq0
  have hc := measurable_coarseRejectionProb hμ0 hq0
  induction k with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]; ext B hB; rw [add_apply, withDensity_apply _ hB]
    simp
  | succ k ih =>
    ext B hB
    have hpk := (measurable_uncurry_coarseIterDensity hμ0 hq0 k).of_uncurry_left (x := z)
    have h1step (w : EuclideanSpace ℝ (Fin n)) : coarseMHKernel μBar0 q0 w B =
        (∫⁻ z' in B, coarseAcceptProb μBar0 q0 w z' * q0 w z') +
          coarseRejectionProb μBar0 q0 w * B.indicator 1 w := by
      rw [coarseMHKernel_apply_eq_withDensity_add_dirac hμ0 hq0 hq0_top hq0_prob w,
        add_apply, withDensity_apply _ hB, smul_apply, Measure.dirac_apply' w hB, smul_eq_mul]
    have hDB_m := (coarseMHKernel μBar0 q0).measurable_coe hB
    rw [Kernel.pow_succ_apply_eq_lintegral _ k z hB, ih, lintegral_add_measure,
      lintegral_withDensity_eq_lintegral_mul volume hpk hDB_m,
      lintegral_smul_measure, lintegral_dirac' z hDB_m, smul_eq_mul]
    simp only [Pi.mul_apply, h1step]
    have hm_acc : Measurable (fun w ↦ ∫⁻ z' in B, coarseAcceptProb μBar0 q0 w z' * q0 w z') := by
      have hm_ind : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          B.indicator (fun z' ↦ coarseAcceptProb μBar0 q0 p.1 z' * q0 p.1 z') p.2) :=
        hp1.indicator (measurable_snd hB)
      rw [show (fun w ↦ ∫⁻ z' in B, coarseAcceptProb μBar0 q0 w z' * q0 w z') =
        fun w ↦ ∫⁻ z', B.indicator (fun u ↦ coarseAcceptProb μBar0 q0 w u * q0 w u) z' from
        funext fun w ↦ (lintegral_indicator hB _).symm]
      exact hm_ind.lintegral_prod_right'
    let f1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun w ↦ coarseIterDensity μBar0 q0 k z w *
        ∫⁻ z' in B, coarseAcceptProb μBar0 q0 w z' * q0 w z'
    let f2 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun w ↦ coarseIterDensity μBar0 q0 k z w * (coarseRejectionProb μBar0 q0 w * B.indicator 1 w)
    have hf1_m : Measurable f1 := hpk.mul hm_acc
    have hsplit1 : (∫⁻ w, coarseIterDensity μBar0 q0 k z w *
        ((∫⁻ z' in B, coarseAcceptProb μBar0 q0 w z' * q0 w z') +
          coarseRejectionProb μBar0 q0 w * B.indicator 1 w)) =
        (∫⁻ w, f1 w) +
          ∫⁻ z' in B, coarseIterDensity μBar0 q0 k z z' * coarseRejectionProb μBar0 q0 z' := by
      rw [show (fun w ↦ coarseIterDensity μBar0 q0 k z w *
        ((∫⁻ z' in B, coarseAcceptProb μBar0 q0 w z' * q0 w z') +
          coarseRejectionProb μBar0 q0 w * B.indicator 1 w)) = fun w ↦ f1 w + f2 w from
        funext fun _ ↦ mul_add _ _ _, lintegral_add_left hf1_m]
      congr 1
      have hind : f2 = B.indicator (fun w ↦ coarseIterDensity μBar0 q0 k z w *
          coarseRejectionProb μBar0 q0 w) := by
        funext w; by_cases hw : w ∈ B <;> simp [f2, hw]
      rw [hind, lintegral_indicator hB]
    have hfub : ∫⁻ w, f1 w = ∫⁻ z' in B, ∫⁻ w, coarseIterDensity μBar0 q0 k z w *
        (coarseAcceptProb μBar0 q0 w z' * q0 w z') := by
      rw [show (∫⁻ w, f1 w) = ∫⁻ w, ∫⁻ z' in B, coarseIterDensity μBar0 q0 k z w *
        (coarseAcceptProb μBar0 q0 w z' * q0 w z') from
        lintegral_congr fun w ↦ (lintegral_const_mul _ hp1.of_uncurry_left).symm]
      exact lintegral_lintegral_swap (((hpk.comp measurable_fst).mul hp1).aemeasurable)
    rw [hsplit1, hfub, add_apply, withDensity_apply _ hB, smul_apply,
      Measure.dirac_apply' z hB, smul_eq_mul]
    let gA : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun z' ↦ ∫⁻ w, coarseIterDensity μBar0 q0 k z w * (coarseAcceptProb μBar0 q0 w z' * q0 w z')
    let gB : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun z' ↦ coarseIterDensity μBar0 q0 k z z' * coarseRejectionProb μBar0 q0 z'
    let gC : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun z' ↦ (coarseRejectionProb μBar0 q0 z) ^ k * (coarseAcceptProb μBar0 q0 z z' * q0 z z')
    have hmA : Measurable gA :=
      ((hpk.comp measurable_snd).mul (hp1.comp measurable_swap)).lintegral_prod_right'
    have hmAB : Measurable (fun z' ↦ gA z' + gB z') := hmA.add (hpk.mul hc)
    have hrhs : ∫⁻ z' in B, coarseIterDensity μBar0 q0 (k + 1) z z' =
        (∫⁻ z' in B, gA z') + (∫⁻ z' in B, gB z') +
        (coarseRejectionProb μBar0 q0 z) ^ k *
          ∫⁻ z' in B, coarseAcceptProb μBar0 q0 z z' * q0 z z' := by
      change ∫⁻ z' in B, (gA z' + gB z') + gC z' = _
      rw [lintegral_add_left hmAB, lintegral_add_left hmA]
      congr 1; exact lintegral_const_mul _ hp1.of_uncurry_left
    rw [hrhs, mul_add, pow_succ]
    dsimp only [gA, gB]; ac_rfl

private lemma lintegral_coarseIterDensity_add_pow_eq_one
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1) (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    (∫⁻ z', coarseIterDensity μBar0 q0 k z z') + (coarseRejectionProb μBar0 q0 z) ^ k = 1 := by
  have : IsMarkovKernel (coarseMHKernel μBar0 q0) := isMarkovKernel_mhKernel volume hμ0 hq0 hq0_prob
  have hprob : (((coarseMHKernel μBar0 q0) ^ k) z) univ = 1 := measure_univ
  rwa [coarseMHKernel_pow_apply hμ0 hq0 hq0_top hq0_prob k z, add_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_apply, Measure.dirac_apply' z MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one] at hprob

private lemma coarseRejectionProb_eq_one_sub_microMacroProposalDensity
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) {H : Set (EuclideanSpace ℝ (Fin n))}
    (hq0_supp : ∀ w, ∀ z' ∉ H, q0 w z' = 0)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z' ∈ H → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - ∫⁻ x', microMacroProposalDensity ξ μBar0 q0 νBar x x' =
      coarseRejectionProb μBar0 q0 (ξ x) := by
  rw [coarseRejectionProb_apply]; congr 1
  rw [lintegral_eq_lintegral_rcCoareaMeasure hξ
    (measurable_uncurry_microMacroProposalDensity hξ.1 hμ0 hq0 hν).of_uncurry_left]
  refine lintegral_congr_ae (hν_fib.mono fun z' hz' ↦ ?_); dsimp only
  have hνz' : Measurable (fun x' ↦ νBar x' z') := hν.comp (measurable_id.prodMk measurable_const)
  have hae : (fun x' ↦ microMacroProposalDensity ξ μBar0 q0 νBar x x') =ᵐ[rcCoareaMeasure ξ z']
      fun x' ↦ (coarseAcceptProb μBar0 q0 (ξ x) z' * q0 (ξ x) z') * νBar x' z' :=
    (ae_rcCoareaMeasure_eq hξ.1 z').mono fun x' hx' ↦ by
      dsimp only; rw [microMacroProposalDensity_apply, hx', mul_comm]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ hνz']
  by_cases hzH : z' ∈ H
  · rw [hz' hzH, mul_one]
  · simp [hq0_supp (ξ x) z' hzH]

/-- **Exact $k$-step density + Dirac decomposition of `microMacroKernel`**
(`\label{app:relationKandD}`, `\label{eq:relationKandD}`). -/
theorem microMacroKernel_pow_apply_of_exact
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hq0_supp : ∀ w, ∀ z' ∉ H, q0 w z' = 0)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (h0_pos : ∀ y, 0 < μBar0 (ξ y)) (h0_top : ∀ y, μBar0 (ξ y) ≠ ⊤) (hν_pos : ∀ y, 0 < νBar y (ξ y))
    (hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z' ∈ H → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x =
      volume.withDensity
          (fun x' ↦ νBar x' (ξ x') * coarseIterDensity μBar0 q0 k (ξ x) (ξ x')) +
        (coarseRejectionProb μBar0 q0 (ξ x)) ^ k • Measure.dirac x := by
  have hp1 : Measurable (Function.uncurry fun w z' ↦ coarseAcceptProb μBar0 q0 w z' * q0 w z') :=
    (measurable_uncurry_mhAcceptProb hμ0 hq0).mul hq0
  have hc := measurable_coarseRejectionProb hμ0 hq0
  have hν_diag : Measurable (fun y ↦ νBar y (ξ y)) := hν.comp (measurable_id.prodMk hξ.1)
  induction k with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]; ext A hA; rw [add_apply, withDensity_apply _ hA]
    simp
  | succ k ih =>
    ext A hA
    have hpk := (measurable_uncurry_coarseIterDensity hμ0 hq0 k).of_uncurry_left (x := ξ x)
    have hlift_k : Measurable (fun y ↦ νBar y (ξ y) * coarseIterDensity μBar0 q0 k (ξ x) (ξ y)) :=
      hν_diag.mul (hpk.comp hξ.1)
    have h1step (y : EuclideanSpace ℝ (Fin d)) : microMacroKernel μ ξ μBar0 q0 νBar y A =
        (∫⁻ x' in A, microMacroProposalDensity ξ μBar0 q0 νBar y x') +
          coarseRejectionProb μBar0 q0 (ξ y) * A.indicator 1 y := by
      rw [microMacroKernel_apply_of_exact hμ hξ.1 hμ0 hq0 hq0_top hν hν_top
          hexact h0_pos h0_top hν_pos y,
        coarseRejectionProb_eq_one_sub_microMacroProposalDensity hξ hμ0 hq0 hq0_supp hν hν_fib y,
        add_apply, withDensity_apply _ hA, smul_apply, Measure.dirac_apply' y hA, smul_eq_mul]
    have hKA_m := (microMacroKernel μ ξ μBar0 q0 νBar).measurable_coe hA
    rw [Kernel.pow_succ_apply_eq_lintegral _ k x hA, ih, lintegral_add_measure,
      lintegral_withDensity_eq_lintegral_mul volume hlift_k hKA_m,
      lintegral_smul_measure, lintegral_dirac' x hKA_m, smul_eq_mul]
    simp only [Pi.mul_apply, h1step]
    have hq_unc := measurable_uncurry_microMacroProposalDensity hξ.1 hμ0 hq0 hν
    have hm_acc : Measurable (fun y ↦ ∫⁻ x' in A,
        microMacroProposalDensity ξ μBar0 q0 νBar y x') := by
      have hm_ind := hq_unc.indicator (measurable_snd hA)
      rw [show (fun y ↦ ∫⁻ x' in A, microMacroProposalDensity ξ μBar0 q0 νBar y x') =
        fun y ↦ ∫⁻ x', A.indicator (microMacroProposalDensity ξ μBar0 q0 νBar y) x' from
        funext fun y ↦ (lintegral_indicator hA _).symm]
      exact hm_ind.lintegral_prod_right'
    let f1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun y ↦ (νBar y (ξ y) * coarseIterDensity μBar0 q0 k (ξ x) (ξ y)) *
        ∫⁻ x' in A, microMacroProposalDensity ξ μBar0 q0 νBar y x'
    let f2 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun y ↦ (νBar y (ξ y) * coarseIterDensity μBar0 q0 k (ξ x) (ξ y)) *
        (coarseRejectionProb μBar0 q0 (ξ y) * A.indicator 1 y)
    have hf1_m : Measurable f1 := hlift_k.mul hm_acc
    have hsplit1 : (∫⁻ y, (νBar y (ξ y) * coarseIterDensity μBar0 q0 k (ξ x) (ξ y)) *
        ((∫⁻ x' in A, microMacroProposalDensity ξ μBar0 q0 νBar y x') +
          coarseRejectionProb μBar0 q0 (ξ y) * A.indicator 1 y)) =
        (∫⁻ y, f1 y) + ∫⁻ x' in A, νBar x' (ξ x') *
          (coarseIterDensity μBar0 q0 k (ξ x) (ξ x') * coarseRejectionProb μBar0 q0 (ξ x')) := by
      rw [show (fun y ↦ (νBar y (ξ y) * coarseIterDensity μBar0 q0 k (ξ x) (ξ y)) *
        ((∫⁻ x' in A, microMacroProposalDensity ξ μBar0 q0 νBar y x') +
          coarseRejectionProb μBar0 q0 (ξ y) * A.indicator 1 y)) = fun y ↦ f1 y + f2 y from
        funext fun _ ↦ mul_add _ _ _, lintegral_add_left hf1_m]
      congr 1
      have hind : f2 = A.indicator (fun y ↦ νBar y (ξ y) *
          (coarseIterDensity μBar0 q0 k (ξ x) (ξ y) * coarseRejectionProb μBar0 q0 (ξ y))) := by
        funext y; by_cases hy : y ∈ A <;> simp [f2, hy, mul_assoc]
      rw [hind, lintegral_indicator hA]
    have hfub_coarea : ∫⁻ y, f1 y = ∫⁻ x' in A, νBar x' (ξ x') *
        ∫⁻ w, coarseIterDensity μBar0 q0 k (ξ x) w *
          (coarseAcceptProb μBar0 q0 w (ξ x') * q0 w (ξ x')) := by
      rw [show (∫⁻ y, f1 y) = ∫⁻ y, ∫⁻ x' in A,
        (νBar y (ξ y) * coarseIterDensity μBar0 q0 k (ξ x) (ξ y)) *
          microMacroProposalDensity ξ μBar0 q0 νBar y x' from
        lintegral_congr fun y ↦ (lintegral_const_mul _ hq_unc.of_uncurry_left).symm,
        lintegral_lintegral_swap (((hlift_k.comp measurable_fst).mul hq_unc).aemeasurable)]
      refine setLIntegral_congr_fun hA fun x' _ ↦ ?_
      let innerY : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        fun y ↦ (νBar y (ξ y) * coarseIterDensity μBar0 q0 k (ξ x) (ξ y)) *
          microMacroProposalDensity ξ μBar0 q0 νBar y x'
      let stepW : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
        fun w ↦ coarseIterDensity μBar0 q0 k (ξ x) w *
          (coarseAcceptProb μBar0 q0 w (ξ x') * q0 w (ξ x'))
      have hy_m : Measurable innerY :=
        hlift_k.mul (hq_unc.comp (measurable_id.prodMk measurable_const))
      have hstepW_m : Measurable stepW := hpk.mul (hp1.comp (measurable_id.prodMk measurable_const))
      change ∫⁻ y, innerY y = νBar x' (ξ x') * ∫⁻ w, stepW w
      rw [lintegral_eq_lintegral_rcCoareaMeasure hξ hy_m, ← lintegral_const_mul _ hstepW_m]
      refine lintegral_congr_ae (hν_fib.mono fun w hw ↦ ?_); dsimp only
      have hνw : Measurable (fun y ↦ νBar y w) := hν.comp (measurable_id.prodMk measurable_const)
      have hae_w : innerY =ᵐ[rcCoareaMeasure ξ w]
          fun y ↦ (νBar x' (ξ x') * stepW w) * νBar y w :=
        (ae_rcCoareaMeasure_eq hξ.1 w).mono fun y hy ↦ by
          dsimp only [innerY, stepW]; rw [microMacroProposalDensity_apply, hy]; ac_rfl
      rw [lintegral_congr_ae hae_w, lintegral_const_mul _ hνw]
      by_cases hwH : w ∈ H
      · rw [hw hwH, mul_one]
      · simp [stepW, coarseIterDensity_eq_zero_of_q0_eq_zero (fun u ↦ hq0_supp u w hwH) k (ξ x)]
    rw [hsplit1, hfub_coarea, add_apply, withDensity_apply _ hA, smul_apply,
      Measure.dirac_apply' x hA, smul_eq_mul]
    let gA : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x' ↦ νBar x' (ξ x') * ∫⁻ w, coarseIterDensity μBar0 q0 k (ξ x) w *
        (coarseAcceptProb μBar0 q0 w (ξ x') * q0 w (ξ x'))
    let gB : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x' ↦ νBar x' (ξ x') *
        (coarseIterDensity μBar0 q0 k (ξ x) (ξ x') * coarseRejectionProb μBar0 q0 (ξ x'))
    let gC : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun x' ↦ νBar x' (ξ x') * ((coarseRejectionProb μBar0 q0 (ξ x)) ^ k *
        (coarseAcceptProb μBar0 q0 (ξ x) (ξ x') * q0 (ξ x) (ξ x')))
    have hmA : Measurable gA := hν_diag.mul
      ((((hpk.comp measurable_snd).mul (hp1.comp measurable_swap)).lintegral_prod_right').comp hξ.1)
    have hmAB : Measurable (fun x' ↦ gA x' + gB x') :=
      hmA.add (hν_diag.mul ((hpk.comp hξ.1).mul (hc.comp hξ.1)))
    have hrhs : ∫⁻ x' in A, νBar x' (ξ x') * coarseIterDensity μBar0 q0 (k + 1) (ξ x) (ξ x') =
        (∫⁻ x' in A, gA x') + (∫⁻ x' in A, gB x') +
        (coarseRejectionProb μBar0 q0 (ξ x)) ^ k *
          ∫⁻ x' in A, microMacroProposalDensity ξ μBar0 q0 νBar x x' := by
      have hexp : (fun x' ↦ νBar x' (ξ x') * coarseIterDensity μBar0 q0 (k + 1) (ξ x) (ξ x')) =
          fun x' ↦ (gA x' + gB x') + gC x' :=
        funext fun _ ↦ by rw [coarseIterDensity_succ, mul_add, mul_add]
      rw [hexp, lintegral_add_left hmAB, lintegral_add_left hmA]
      congr 1; rw [← lintegral_const_mul _ hq_unc.of_uncurry_left]
      exact lintegral_congr fun x' ↦ by
        dsimp only [gC]; rw [microMacroProposalDensity_apply]; ac_rfl
    rw [hrhs, mul_add, pow_succ]
    dsimp only [gA, gB]; ac_rfl

private lemma lintegral_lift_mul_fiberReconMeasure
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    {r : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hr : Measurable r)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ∫⁻ x' in A, νBar x' (ξ x') * r (ξ x') = ∫⁻ z, r z * fiberReconMeasure ξ νBar z A := by
  let fn : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x' ↦ νBar x' (ξ x') * r (ξ x')
  have hfn : Measurable fn := (hν.comp (measurable_id.prodMk hξ.1)).mul (hr.comp hξ.1)
  change ∫⁻ x' in A, fn x' = _
  rw [← lintegral_indicator hA, lintegral_eq_lintegral_rcCoareaMeasure hξ (hfn.indicator hA)]
  refine lintegral_congr fun z ↦ ?_
  have hνz : Measurable (fun x' ↦ νBar x' z) := hν.comp (measurable_id.prodMk measurable_const)
  rw [fiberReconMeasure_apply _ _ _ hA, ← lintegral_indicator hA,
    ← lintegral_const_mul _ (hνz.indicator hA)]
  refine lintegral_congr_ae ((ae_rcCoareaMeasure_eq hξ.1 z).mono fun x' hx' ↦ ?_)
  by_cases hxA : x' ∈ A
  · simp only [indicator_of_mem hxA, fn, hx']; exact mul_comm _ _
  · simp [indicator_of_notMem hxA]

/-- **Appendix A fiber-disintegration formula in `ℝ≥0∞`** (`\label{eq:mMkernelrewritten}`,
`\label{eq:relationKandD}`). -/
theorem microMacroKernel_pow_fiberDisintegration_ennreal
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hq0_supp : ∀ w, ∀ z' ∉ H, q0 w z' = 0)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (h0_pos : ∀ y, 0 < μBar0 (ξ y)) (h0_top : ∀ y, μBar0 (ξ y) ≠ ⊤) (hν_pos : ∀ y, 0 < νBar y (ξ y))
    (hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z' ∈ H → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x) A +
        (coarseRejectionProb μBar0 q0 (ξ x)) ^ k * fiberReconMeasure ξ νBar (ξ x) A =
      (∫⁻ z, fiberReconMeasure ξ νBar z A ∂(((coarseMHKernel μBar0 q0) ^ k) (ξ x))) +
        (coarseRejectionProb μBar0 q0 (ξ x)) ^ k * Measure.dirac x A := by
  have hpk := (measurable_uncurry_coarseIterDensity hμ0 hq0 k).of_uncurry_left (x := ξ x)
  rw [microMacroKernel_pow_apply_of_exact hμ hξ hμ0 hq0 hq0_top hq0_supp hν hν_top
      hexact h0_pos h0_top hν_pos hν_fib k x,
    coarseMHKernel_pow_apply hμ0 hq0 hq0_top hq0_prob k (ξ x),
    add_apply, withDensity_apply _ hA, smul_apply, smul_eq_mul, lintegral_add_measure,
    lintegral_withDensity_eq_lintegral_mul₀ hpk.aemeasurable
      (aemeasurable_fiberReconMeasure_apply hξ hν hA),
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    lintegral_lift_mul_fiberReconMeasure hξ hν hpk hA]
  simp only [Pi.mul_apply]; ac_rfl

/-- **Appendix A fiber-disintegration formula in `ℝ`** (`\label{eq:mMkernelrewritten}`,
`\label{eq:relationKandD}`). -/
theorem microMacroKernel_pow_fiberDisintegration_real
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hq0_supp : ∀ w, ∀ z' ∉ H, q0 w z' = 0)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (h0_pos : ∀ y, 0 < μBar0 (ξ y)) (h0_top : ∀ y, μBar0 (ξ y) ≠ ⊤) (hν_pos : ∀ y, 0 < νBar y (ξ y))
    (hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z' ∈ H → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) (hfib_x_top : fiberReconMeasure ξ νBar (ξ x) univ ≠ ⊤)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x).real A =
      (∫ z, (fiberReconMeasure ξ νBar z).real A ∂(((coarseMHKernel μBar0 q0) ^ k) (ξ x))) +
        ((coarseRejectionProb μBar0 q0 (ξ x)).toReal) ^ k *
          ((Measure.dirac x).real A - (fiberReconMeasure ξ νBar (ξ x)).real A) := by
  let Dk := ((coarseMHKernel μBar0 q0) ^ k) (ξ x)
  let c := coarseRejectionProb μBar0 q0 (ξ x)
  let f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ fiberReconMeasure ξ νBar z A
  have hpk := (measurable_uncurry_coarseIterDensity hμ0 hq0 k).of_uncurry_left (x := ξ x)
  have hf_ae_vol : AEMeasurable f volume := aemeasurable_fiberReconMeasure_apply hξ hν hA
  have hf_x_top : f (ξ x) ≠ ⊤ := ne_top_of_le_ne_top hfib_x_top (measure_mono (subset_univ A))
  have hc_top : c ^ k ≠ ⊤ := ENNReal.pow_ne_top (coarseRejectionProb_ne_top μBar0 q0 (ξ x))
  have hDk_eq : Dk = volume.withDensity (coarseIterDensity μBar0 q0 k (ξ x)) +
      c ^ k • Measure.dirac (ξ x) := coarseMHKernel_pow_apply hμ0 hq0 hq0_top hq0_prob k (ξ x)
  have hf_le_one_wd : ∀ᵐ z ∂(volume.withDensity (coarseIterDensity μBar0 q0 k (ξ x))),
      f z ≤ 1 := by
    rw [ae_withDensity_iff hpk]
    filter_upwards [hν_fib] with z hz hpk_pos
    have hzH : z ∈ H := by
      by_contra hz_notH
      exact hpk_pos (coarseIterDensity_eq_zero_of_q0_eq_zero (fun w ↦ hq0_supp w z hz_notH) k (ξ x))
    exact (measure_mono (subset_univ A)).trans_eq
      (by rw [fiberReconMeasure_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ, hz hzH])
  have hf_lt_top_Dk : ∀ᵐ z ∂Dk, f z < ⊤ := by
    rw [hDk_eq, ae_add_measure_iff]
    exact ⟨hf_le_one_wd.mono fun _ hz ↦ hz.trans_lt ENNReal.one_lt_top,
      ae_smul_measure (by simp [ae_dirac_eq, hf_x_top.lt_top]) _⟩
  have hf_aemeas_Dk : AEMeasurable f Dk := by
    let g0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun z ↦ if z = ξ x then f (ξ x) else hf_ae_vol.mk f z
    refine ⟨g0, Measurable.ite (measurableSet_singleton (ξ x)) measurable_const
      hf_ae_vol.measurable_mk, ?_⟩
    rw [Filter.EventuallyEq, hDk_eq, ae_add_measure_iff]
    refine ⟨(withDensity_absolutelyContinuous _ _).ae_le ?_,
      ae_smul_measure (by simp [ae_dirac_eq, g0]) _⟩
    filter_upwards [hf_ae_vol.ae_eq_mk] with z hz
    by_cases hzx : z = ξ x
    · subst hzx; simp [g0]
    · simp [g0, hzx, hz]
  have hpk_int_le_one : ∫⁻ z, coarseIterDensity μBar0 q0 k (ξ x) z ≤ 1 :=
    lintegral_coarseIterDensity_add_pow_eq_one hμ0 hq0 hq0_top hq0_prob k (ξ x) ▸ le_self_add
  have hint_Dk_top : (∫⁻ z, f z ∂Dk) ≠ ⊤ := by
    rw [hDk_eq, lintegral_add_measure,
      lintegral_withDensity_eq_lintegral_mul₀ hpk.aemeasurable hf_ae_vol,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top ?_,
      ENNReal.mul_ne_top hc_top hf_x_top⟩
    refine (lintegral_mono_ae ?_).trans hpk_int_le_one
    filter_upwards [hν_fib] with z hz
    by_cases hzH : z ∈ H
    · have hf1 : f z ≤ 1 := (measure_mono (subset_univ A)).trans_eq
        (by rw [fiberReconMeasure_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ, hz hzH])
      exact (mul_le_mul_right hf1 _).trans_eq (mul_one _)
    · have h0 := coarseIterDensity_eq_zero_of_q0_eq_zero (μBar0 := μBar0)
        (fun w ↦ hq0_supp w z hzH) k (ξ x)
      simp [Pi.mul_apply, h0]
  have henn := microMacroKernel_pow_fiberDisintegration_ennreal hμ hξ hμ0 hq0 hq0_top hq0_prob
    hq0_supp hν hν_top hexact h0_pos h0_top hν_pos hν_fib k x hA
  have hrhs_top : (∫⁻ z, f z ∂Dk) + c ^ k * Measure.dirac x A ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hint_Dk_top, ENNReal.mul_ne_top hc_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one (μ := Measure.dirac x)))⟩
  have hKA_top : (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x) A ≠ ⊤ :=
    (ENNReal.add_ne_top.mp (henn ▸ hrhs_top)).1
  have htoReal := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_add hKA_top (ENNReal.mul_ne_top hc_top hf_x_top),
    ENNReal.toReal_add hint_Dk_top (ENNReal.add_ne_top.mp hrhs_top).2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow] at htoReal
  have hint_eq : ∫ z, (fiberReconMeasure ξ νBar z).real A ∂Dk = (∫⁻ z, f z ∂Dk).toReal := by
    simp_rw [measureReal_def]; exact integral_toReal hf_aemeas_Dk hf_lt_top_Dk
  rw [measureReal_def, measureReal_def, measureReal_def, hint_eq]
  dsimp only [Dk, c, f] at htoReal ⊢; linarith

end AlgorithmOneAndDecomposition

section CoareaContractionAndRate

variable {d n : ℕ}

private lemma lintegral_lift_eq_lintegral
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {H : Set (EuclideanSpace ℝ (Fin n))}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_fib : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z ∈ H → ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) = 1)
    {r : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hr : Measurable r) (hr_supp : ∀ z ∉ H, r z = 0) :
    ∫⁻ x', νBar x' (ξ x') * r (ξ x') = ∫⁻ z, r z := by
  have h := lintegral_lift_mul_fiberReconMeasure hξ hν hr MeasurableSet.univ
  simp only [Measure.restrict_univ] at h; rw [h]
  refine lintegral_congr_ae (hν_fib.mono fun z hz ↦ ?_); dsimp only
  by_cases hzH : z ∈ H
  · rw [fiberReconMeasure_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ, hz hzH, mul_one]
  · simp [hr_supp z hzH]

private lemma lintegral_mul_fiberReconMeasure_le_add
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {H : Set (EuclideanSpace ℝ (Fin n))}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_fib : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z ∈ H → ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) = 1)
    {p m : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hp : Measurable p) (hm : Measurable m)
    (hp_supp : ∀ z ∉ H, p z = 0) (hm_fin : ∫⁻ z, m z ≠ ⊤)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ∫⁻ z, p z * fiberReconMeasure ξ νBar z A ≤
      (∫⁻ z, m z * fiberReconMeasure ξ νBar z A) +
        ((volume.withDensity p) {z | m z ≤ p z} - (volume.withDensity m) {z | m z ≤ p z}) := by
  let Bpos : Set (EuclideanSpace ℝ (Fin n)) := {z | m z ≤ p z}
  have hBpos : MeasurableSet Bpos := measurableSet_le hm hp
  let gA : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ fiberReconMeasure ξ νBar z A
  have hgA_ae : AEMeasurable gA volume := aemeasurable_fiberReconMeasure_apply hξ hν hA
  have hpm_ae_p : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), p z ≠ 0 → gA z ≤ 1 := by
    filter_upwards [hν_fib] with z hz hpz
    have hzH : z ∈ H := by by_contra hzH; exact hpz (hp_supp z hzH)
    exact (measure_mono (subset_univ A)).trans_eq
      (by rw [fiberReconMeasure_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ, hz hzH])
  have hsplit_Bpos (r : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
      ∫⁻ z, r z * gA z = (∫⁻ z in Bpos, r z * gA z) + ∫⁻ z in Bposᶜ, r z * gA z :=
    (lintegral_add_compl (fun z ↦ r z * gA z) hBpos).symm
  have hp_le_m_compl : ∫⁻ z in Bposᶜ, p z * gA z ≤ ∫⁻ z in Bposᶜ, m z * gA z :=
    lintegral_mono_ae ((ae_restrict_mem hBpos.compl).mono fun _ hz ↦
      mul_le_mul_left (not_le.mp hz).le _)
  have hdiff_eq : (volume.withDensity p) Bpos - (volume.withDensity m) Bpos =
      ∫⁻ z in Bpos, (p z - m z) := by
    rw [withDensity_apply _ hBpos, withDensity_apply _ hBpos]
    exact (lintegral_sub hm (ne_top_of_le_ne_top hm_fin (setLIntegral_le_lintegral Bpos m))
      (ae_restrict_mem hBpos)).symm
  have hBpos_bound : (∫⁻ z in Bpos, p z * gA z) ≤
      (∫⁻ z in Bpos, m z * gA z) + ∫⁻ z in Bpos, (p z - m z) := by
    have hmgA_ae : AEMeasurable (fun z ↦ m z * gA z) (volume.restrict Bpos) :=
      hm.aemeasurable.restrict.mul hgA_ae.restrict
    rw [← lintegral_add_left' hmgA_ae]
    refine lintegral_mono_ae ((ae_restrict_of_ae hpm_ae_p).mp
      ((ae_restrict_mem hBpos).mono fun z hzB hz_gA ↦ ?_))
    by_cases hp0 : p z = 0
    · simp [hp0]
    · calc p z * gA z = (m z + (p z - m z)) * gA z := by rw [add_tsub_cancel_of_le hzB]
        _ = m z * gA z + (p z - m z) * gA z := add_mul _ _ _
        _ ≤ m z * gA z + (p z - m z) * 1 := add_le_add le_rfl (mul_le_mul_right (hz_gA hp0) _)
        _ = m z * gA z + (p z - m z) := by rw [mul_one]
  calc ∫⁻ z, p z * gA z
      = (∫⁻ z in Bpos, p z * gA z) + ∫⁻ z in Bposᶜ, p z * gA z := hsplit_Bpos p
    _ ≤ ((∫⁻ z in Bpos, m z * gA z) + ∫⁻ z in Bpos, (p z - m z)) +
          ∫⁻ z in Bposᶜ, m z * gA z := add_le_add hBpos_bound hp_le_m_compl
    _ = ((∫⁻ z in Bpos, m z * gA z) + ∫⁻ z in Bposᶜ, m z * gA z) +
          ∫⁻ z in Bpos, (p z - m z) := by ac_rfl
    _ = (∫⁻ z, m z * gA z) + ((volume.withDensity p) Bpos - (volume.withDensity m) Bpos) := by
        rw [← hsplit_Bpos m, hdiff_eq]

/-- **Co-area total-variation contraction in `ℝ≥0∞`** (`\label{thm:ergodicity_mM-MCMC}`). -/
theorem etvDist_withDensity_lift_le
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {H : Set (EuclideanSpace ℝ (Fin n))}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_fib : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z ∈ H → ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) = 1)
    {p m : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hp : Measurable p) (hm : Measurable m)
    (hp_supp : ∀ z ∉ H, p z = 0) (hm_supp : ∀ z ∉ H, m z = 0)
    (hp_prob : ∫⁻ z, p z = 1) (hm_prob : ∫⁻ z, m z = 1) :
    etvDist (volume.withDensity (fun x' ↦ νBar x' (ξ x') * p (ξ x')))
        (volume.withDensity (fun x' ↦ νBar x' (ξ x') * m (ξ x'))) ≤
      etvDist (volume.withDensity p) (volume.withDensity m) := by
  let P_mic := volume.withDensity (fun x' ↦ νBar x' (ξ x') * p (ξ x'))
  let M_mic := volume.withDensity (fun x' ↦ νBar x' (ξ x') * m (ξ x'))
  let P_mac := volume.withDensity p; let M_mac := volume.withDensity m
  have hP_mic_univ : P_mic univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_lift_eq_lintegral hξ hν hν_fib hp hp_supp, hp_prob]
  have hM_mic_univ : M_mic univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_lift_eq_lintegral hξ hν hν_fib hm hm_supp, hm_prob]
  have hP_mac_univ : P_mac univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hp_prob]
  have hM_mac_univ : M_mac univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hm_prob]
  have : IsProbabilityMeasure P_mic := ⟨hP_mic_univ⟩
  have : IsProbabilityMeasure M_mic := ⟨hM_mic_univ⟩
  have : IsProbabilityMeasure P_mac := ⟨hP_mac_univ⟩
  have : IsProbabilityMeasure M_mac := ⟨hM_mac_univ⟩
  let Bpos : Set (EuclideanSpace ℝ (Fin n)) := {z | m z ≤ p z}
  have hmac_ge : 2 * (P_mac Bpos - M_mac Bpos) ≤ etvDist P_mac M_mac := by
    rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub (hP_mac_univ.trans hM_mac_univ.symm)]
    exact mul_le_mul_right (le_iSup₂ (f := fun (B : Set (EuclideanSpace ℝ (Fin n)))
      (_ : MeasurableSet B) ↦ P_mac B - M_mac B) Bpos (measurableSet_le hm hp)) 2
  refine le_trans ?_ hmac_ge
  rw [MeasureTheory.etvDist_le_two_mul_iff (hP_mic_univ.trans hM_mic_univ.symm)]; intro A hA
  rw [show P_mic A = ∫⁻ z, p z * fiberReconMeasure ξ νBar z A by
      rw [withDensity_apply _ hA, lintegral_lift_mul_fiberReconMeasure hξ hν hp hA],
    show M_mic A = ∫⁻ z, m z * fiberReconMeasure ξ νBar z A by
      rw [withDensity_apply _ hA, lintegral_lift_mul_fiberReconMeasure hξ hν hm hA]]
  exact lintegral_mul_fiberReconMeasure_le_add hξ hν hν_fib hp hm hp_supp
    (by rw [hm_prob]; exact ENNReal.one_ne_top) hA

/-- **Co-area total-variation contraction in `ℝ`** (`\label{thm:ergodicity_mM-MCMC}`). -/
theorem tvDist_withDensity_lift_le
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {H : Set (EuclideanSpace ℝ (Fin n))}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_fib : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z ∈ H → ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) = 1)
    {p m : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hp : Measurable p) (hm : Measurable m)
    (hp_supp : ∀ z ∉ H, p z = 0) (hm_supp : ∀ z ∉ H, m z = 0)
    (hp_prob : ∫⁻ z, p z = 1) (hm_prob : ∫⁻ z, m z = 1) :
    tvDist (volume.withDensity (fun x' ↦ νBar x' (ξ x') * p (ξ x')))
        (volume.withDensity (fun x' ↦ νBar x' (ξ x') * m (ξ x'))) ≤
      tvDist (volume.withDensity p) (volume.withDensity m) := by
  have : IsProbabilityMeasure (volume.withDensity p) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hp_prob]⟩
  have : IsProbabilityMeasure (volume.withDensity m) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hm_prob]⟩
  exact ENNReal.toReal_mono (etvDist_ne_top _ _)
    (etvDist_withDensity_lift_le hξ hν hν_fib hp hm hp_supp hm_supp hp_prob hm_prob)

/-- **Pointwise $k$-step `etvDist` bound for `microMacroKernel`** (`\label{eq:boundedTV}`). -/
theorem etvDist_pow_microMacroKernel_le_add
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0) (h0_prob : ∫⁻ z, μBar0 z = 1)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1) {H : Set (EuclideanSpace ℝ (Fin n))}
    (h0_supp : ∀ z ∉ H, μBar0 z = 0) (hq0_supp : ∀ w, ∀ z' ∉ H, q0 w z' = 0)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (h0_pos : ∀ y, 0 < μBar0 (ξ y)) (h0_top : ∀ y, μBar0 (ξ y) ≠ ⊤) (hν_pos : ∀ y, 0 < νBar y (ξ y))
    (hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z' ∈ H → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    etvDist (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x) (volume.withDensity μ) ≤
      etvDist (((coarseMHKernel μBar0 q0) ^ k) (ξ x)) (volume.withDensity μBar0) +
        2 * (coarseRejectionProb μBar0 q0 (ξ x)) ^ k := by
  let Kk := ((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x; let M_mic := volume.withDensity μ
  let Dk := ((coarseMHKernel μBar0 q0) ^ k) (ξ x); let M_mac := volume.withDensity μBar0
  let pk := coarseIterDensity μBar0 q0 k (ξ x); let c := coarseRejectionProb μBar0 q0 (ξ x)
  have hpk : Measurable pk := (measurable_uncurry_coarseIterDensity hμ0 hq0 k).of_uncurry_left
  have hpk_supp : ∀ z ∉ H, pk z = 0 :=
    fun z hz ↦ coarseIterDensity_eq_zero_of_q0_eq_zero (fun w ↦ hq0_supp w z hz) k (ξ x)
  have hM_mac_univ : M_mac univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h0_prob]
  have : IsProbabilityMeasure M_mac := ⟨hM_mac_univ⟩
  have : IsMarkovKernel (coarseMHKernel μBar0 q0) := isMarkovKernel_mhKernel volume hμ0 hq0 hq0_prob
  have hDk_univ : Dk univ = 1 := measure_univ
  have hμ_eq_lift : μ = fun x' ↦ νBar x' (ξ x') * μBar0 (ξ x') :=
    funext fun y ↦ (hexact y).trans (mul_comm _ _)
  have hM_mic_univ : M_mic univ = 1 := by
    dsimp only [M_mic]
    rw [hμ_eq_lift, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_lift_eq_lintegral hξ hν hν_fib hμ0 h0_supp, h0_prob]
  have : IsProbabilityMeasure M_mic := ⟨hM_mic_univ⟩
  have hKk_eq : Kk = volume.withDensity (fun x' ↦ νBar x' (ξ x') * pk (ξ x')) +
      c ^ k • Measure.dirac x :=
    microMacroKernel_pow_apply_of_exact hμ hξ hμ0 hq0 hq0_top hq0_supp hν hν_top
      hexact h0_pos h0_top hν_pos hν_fib k x
  have hKk_univ : Kk univ = 1 := by
    rw [hKk_eq, add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_lift_eq_lintegral hξ hν hν_fib hpk hpk_supp,
      smul_apply, Measure.dirac_apply' x MeasurableSet.univ, indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact lintegral_coarseIterDensity_add_pow_eq_one hμ0 hq0 hq0_top hq0_prob k (ξ x)
  have : IsProbabilityMeasure Kk := ⟨hKk_univ⟩
  let Bpos : Set (EuclideanSpace ℝ (Fin n)) := {z | μBar0 z ≤ pk z}
  have hBpos : MeasurableSet Bpos := measurableSet_le hμ0 hpk
  have hDk_eq : Dk = volume.withDensity pk + c ^ k • Measure.dirac (ξ x) :=
    coarseMHKernel_pow_apply hμ0 hq0 hq0_top hq0_prob k (ξ x)
  have hmac_ge : 2 * ((volume.withDensity pk) Bpos - M_mac Bpos) ≤ etvDist Dk M_mac := by
    rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub (hDk_univ.trans hM_mac_univ.symm)]
    refine mul_le_mul_right (le_trans (tsub_le_tsub_right ?_ _)
      (le_iSup₂ (f := fun (B : Set (EuclideanSpace ℝ (Fin n))) (_ : MeasurableSet B) ↦
        Dk B - M_mac B) Bpos hBpos)) 2
    rw [hDk_eq, add_apply]; exact le_self_add
  refine le_trans ?_ (add_le_add_left hmac_ge (2 * c ^ k))
  rw [← mul_add, MeasureTheory.etvDist_le_two_mul_iff (hKk_univ.trans hM_mic_univ.symm)]
  intro A hA
  rw [show Kk A = (∫⁻ z, pk z * fiberReconMeasure ξ νBar z A) + c ^ k * Measure.dirac x A by
      rw [hKk_eq, add_apply, withDensity_apply _ hA,
        lintegral_lift_mul_fiberReconMeasure hξ hν hpk hA, smul_apply, smul_eq_mul],
    show M_mic A = ∫⁻ z, μBar0 z * fiberReconMeasure ξ νBar z A by
      dsimp only [M_mic]; rw [hμ_eq_lift, withDensity_apply _ hA,
        lintegral_lift_mul_fiberReconMeasure hξ hν hμ0 hA]]
  calc (∫⁻ z, pk z * fiberReconMeasure ξ νBar z A) + c ^ k * Measure.dirac x A
      ≤ ((∫⁻ z, μBar0 z * fiberReconMeasure ξ νBar z A) +
          ((volume.withDensity pk) Bpos - M_mac Bpos)) + c ^ k * 1 :=
        add_le_add (lintegral_mul_fiberReconMeasure_le_add hξ hν hν_fib hpk hμ0 hpk_supp
          (by rw [h0_prob]; exact ENNReal.one_ne_top) hA)
          (mul_le_mul_right (prob_le_one (μ := Measure.dirac x)) _)
    _ = (∫⁻ z, μBar0 z * fiberReconMeasure ξ νBar z A) +
          (((volume.withDensity pk) Bpos - M_mac Bpos) + c ^ k) := by rw [mul_one, add_assoc]

/-- **Pointwise $k$-step `tvDist` bound for `microMacroKernel`** (`\label{eq:boundedTV}`). -/
theorem tvDist_pow_microMacroKernel_le_add
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_prob : ∫⁻ z, μBar0 z = 1)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1) {H : Set (EuclideanSpace ℝ (Fin n))}
    (h0_supp : ∀ z ∉ H, μBar0 z = 0) (hq0_supp : ∀ w, ∀ z' ∉ H, q0 w z' = 0)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (h0_pos : ∀ y, 0 < μBar0 (ξ y)) (h0_top : ∀ y, μBar0 (ξ y) ≠ ⊤)
    (hν_pos : ∀ y, 0 < νBar y (ξ y))
    (hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z' ∈ H → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    tvDist (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x) (normalizedDensityMeasure volume μ) ≤
      tvDist (((coarseMHKernel μBar0 q0) ^ k) (ξ x)) (normalizedDensityMeasure volume μBar0) +
        2 * ((coarseRejectionProb μBar0 q0 (ξ x)).toReal) ^ k := by
  have hμ_int : ∫⁻ y, μ y = 1 := by
    rw [show μ = fun x' ↦ νBar x' (ξ x') * μBar0 (ξ x') from
      funext fun y ↦ (hexact y).trans (mul_comm _ _),
      lintegral_lift_eq_lintegral hξ hν hν_fib hμ0 h0_supp, h0_prob]
  rw [show normalizedDensityMeasure volume μ = volume.withDensity μ by
      rw [normalizedDensityMeasure_def, hμ_int, inv_one, one_smul],
    show normalizedDensityMeasure volume μBar0 = volume.withDensity μBar0 by
      rw [normalizedDensityMeasure_def, h0_prob, inv_one, one_smul]]
  have : IsMarkovKernel (coarseMHKernel μBar0 q0) := isMarkovKernel_mhKernel volume hμ0 hq0 hq0_prob
  have : IsProbabilityMeasure (volume.withDensity μBar0) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h0_prob]⟩
  have hetv := etvDist_pow_microMacroKernel_le_add hμ hξ hμ0 h0_prob hq0 hq0_top hq0_prob
    h0_supp hq0_supp hν hν_top hexact h0_pos h0_top hν_pos hν_fib k x
  have hc2_top : 2 * (coarseRejectionProb μBar0 q0 (ξ x)) ^ k ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.pow_ne_top (coarseRejectionProb_ne_top μBar0 q0 (ξ x)))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨etvDist_ne_top _ _, hc2_top⟩) hetv
  rwa [ENNReal.toReal_add (etvDist_ne_top _ _) hc2_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_pow] at hreal

/-- **Compact-$H$ macroscopic contraction bound** (`\label{thm:ergodicity_mM-MCMC}`). -/
theorem exists_coarseRejectionProb_le_lt_one_of_isCompact
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH_cpt : IsCompact H)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h0_prob : ∫⁻ z, μBar0 z = 1) (h0_supp : ∀ z ∉ H, μBar0 z = 0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (h0_bds : ∃ m0 > (0 : ℝ), ∃ M0 > (0 : ℝ),
      ∀ z ∈ H, ENNReal.ofReal m0 ≤ μBar0 z ∧ μBar0 z ≤ ENNReal.ofReal M0)
    (hq0_lb : ∃ εq > (0 : ℝ), ∀ z ∈ H, ∀ z' ∈ H, ENNReal.ofReal εq ≤ q0 z z') :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ H, (coarseRejectionProb μBar0 q0 z).toReal ≤ κ := by
  have hH_meas : MeasurableSet H := hH_cpt.isClosed.measurableSet
  have hvolH_pos : 0 < volume H := by
    by_contra hle
    have hvol0 : volume H = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    rw [← setLIntegral_eq_lintegral_of_eq_zero_notMem h0_supp,
      setLIntegral_measure_zero H μBar0 hvol0] at h0_prob
    exact zero_ne_one h0_prob
  have hvolH_lt : volume H < ⊤ := hH_cpt.measure_lt_top
  obtain ⟨m0, hm0, M0, hM0, hbd0⟩ := h0_bds
  obtain ⟨εq, hεq, hbdq⟩ := hq0_lb
  have hcg_lb : ∀ z ∈ H, ∀ z' ∈ H,
      ENNReal.ofReal ((m0 * εq) / M0) ≤ coarseAcceptProb μBar0 q0 z z' * q0 z z' := by
    intro z hz z' hz'
    have h0z_top : μBar0 z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbd0 z hz).2
    have h0z_pos : μBar0 z ≠ 0 := ((ENNReal.ofReal_pos.mpr hm0).trans_le (hbd0 z hz).1).ne'
    have hm0_le : ENNReal.ofReal (m0 * εq) ≤
        min (μBar0 z * q0 z z') (μBar0 z' * q0 z' z) := by
      rw [le_min_iff, ENNReal.ofReal_mul hm0.le]
      exact ⟨mul_le_mul' (hbd0 z hz).1 (hbdq z hz z' hz'),
        mul_le_mul' (hbd0 z' hz').1 (hbdq z' hz' z hz)⟩
    have hmin_eq : μBar0 z * (coarseAcceptProb μBar0 q0 z z' * q0 z z') =
        min (μBar0 z * q0 z z') (μBar0 z' * q0 z' z) := by
      calc μBar0 z * (coarseAcceptProb μBar0 q0 z z' * q0 z z')
          = μBar0 z * q0 z z' * mhAcceptProb μBar0 q0 z z' := by rw [coarseAcceptProb_apply]; ac_rfl
        _ = min (μBar0 z * q0 z z') (μBar0 z' * q0 z' z) :=
            mul_mhAcceptProb_eq_min (ENNReal.mul_ne_top h0z_top (hq0_top z z'))
    calc ENNReal.ofReal ((m0 * εq) / M0)
        = ENNReal.ofReal (m0 * εq) / ENNReal.ofReal M0 := ENNReal.ofReal_div_of_pos hM0
      _ ≤ min (μBar0 z * q0 z z') (μBar0 z' * q0 z' z) / μBar0 z :=
          ENNReal.div_le_div hm0_le (hbd0 z hz).2
      _ = coarseAcceptProb μBar0 q0 z z' * q0 z z' := by
          rw [← hmin_eq, mul_comm (μBar0 z) _, ENNReal.mul_div_cancel_right h0z_pos h0z_top]
  let c0 : ℝ := (m0 * εq) / M0 * volume.real H
  have hc0_pos : 0 < c0 :=
    mul_pos (div_pos (mul_pos hm0 hεq) hM0) (ENNReal.toReal_pos hvolH_pos.ne' hvolH_lt.ne)
  let δ : ℝ := min (1 / 2) c0
  have hδ_pos : 0 < δ := lt_min (by norm_num) hc0_pos
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨1 - δ, ⟨sub_pos.mpr hδ_lt_one, sub_lt_self 1 hδ_pos⟩, fun z hz ↦ ?_⟩
  have hacc_ge : ENNReal.ofReal δ ≤ ∫⁻ z', coarseAcceptProb μBar0 q0 z z' * q0 z z' := by
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
    calc ENNReal.ofReal c0
        = ENNReal.ofReal ((m0 * εq) / M0) * volume H := by
          rw [ENNReal.ofReal_mul (div_nonneg (mul_nonneg hm0.le hεq.le) hM0.le),
            measureReal_def, ENNReal.ofReal_toReal hvolH_lt.ne]
      _ = ∫⁻ _ in H, ENNReal.ofReal ((m0 * εq) / M0) := (setLIntegral_const H _).symm
      _ ≤ ∫⁻ z' in H, coarseAcceptProb μBar0 q0 z z' * q0 z z' :=
          setLIntegral_mono' hH_meas fun z' hz' ↦ hcg_lb z hz z' hz'
      _ ≤ ∫⁻ z', coarseAcceptProb μBar0 q0 z z' * q0 z z' := setLIntegral_le_lintegral _ _
  calc (coarseRejectionProb μBar0 q0 z).toReal
      ≤ (1 - ENNReal.ofReal δ).toReal := ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (tsub_le_tsub_left hacc_ge 1)
    _ = 1 - δ := by
        rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hδ_lt_one.le) ENNReal.one_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_ofReal hδ_pos.le]

/-- **Theorem 2 on a compact superset $H \supseteq \mathrm{rcImage}\,\xi$**
(`\label{thm:ergodicity_mM-MCMC}`, `\label{eq:ergodic_bound_TV}`). -/
theorem tvDist_pow_microMacroKernel_le_of_subset_compact
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {H : Set (EuclideanSpace ℝ (Fin n))} (hH_cpt : IsCompact H) (hH_sub : rcImage ξ ⊆ H)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_prob : ∫⁻ z, μBar0 z = 1) (h0_supp : ∀ z ∉ H, μBar0 z = 0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1) (hq0_supp : ∀ w, ∀ z' ∉ H, q0 w z' = 0)
    (h0_bds : ∃ m0 > (0 : ℝ), ∃ M0 > (0 : ℝ),
      ∀ z ∈ H, ENNReal.ofReal m0 ≤ μBar0 z ∧ μBar0 z ≤ ENNReal.ofReal M0)
    (hq0_lb : ∃ εq > (0 : ℝ), ∀ z ∈ H, ∀ z' ∈ H, ENNReal.ofReal εq ≤ q0 z z')
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    {Mν : ℝ} (hν_bdd : ∀ y, νBar y (ξ y) ≤ ENNReal.ofReal Mν)
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z' ∈ H → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1) :
    ∃ η > (0 : ℝ), ∃ κ > (0 : ℝ), κ < 1 ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      tvDist (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x) (normalizedDensityMeasure volume μ) ≤
        tvDist (((coarseMHKernel μBar0 q0) ^ k) (ξ x)) (normalizedDensityMeasure volume μBar0) +
          η * κ ^ k := by
  have hν_top : ∀ y, νBar y (ξ y) ≠ ⊤ :=
    fun y ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hν_bdd y)
  obtain ⟨κ, ⟨hκ_pos, hκ_lt_one⟩, hκ_bd⟩ :=
    exists_coarseRejectionProb_le_lt_one_of_isCompact hH_cpt h0_prob h0_supp hq0_top h0_bds hq0_lb
  rcases h0_bds with ⟨m0, hm0, _, _, hbd0⟩
  have h0_pos : ∀ y, 0 < μBar0 (ξ y) :=
    fun y ↦ (ENNReal.ofReal_pos.mpr hm0).trans_le (hbd0 (ξ y) (hH_sub ⟨y, rfl⟩)).1
  have h0_top : ∀ y, μBar0 (ξ y) ≠ ⊤ :=
    fun y ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbd0 (ξ y) (hH_sub ⟨y, rfl⟩)).2
  refine ⟨2, by norm_num, κ, hκ_pos, hκ_lt_one, fun k x ↦ ?_⟩
  refine (tvDist_pow_microMacroKernel_le_add hμ hξ hμ0 h0_prob hq0 hq0_top hq0_prob
    h0_supp hq0_supp hν hν_top hexact h0_pos h0_top hν_pos hν_fib k x).trans ?_
  gcongr; exact hκ_bd (ξ x) (hH_sub ⟨x, rfl⟩)

/-- **Theorem 2 (`\label{thm:ergodicity_mM-MCMC}`, `\label{eq:ergodic_bound_TV}`)**: exact
convergence-rate comparison between `microMacroKernel` and `coarseMHKernel` on compact
reaction-coordinate image `IsCompact (rcImage ξ)`. -/
theorem tvDist_pow_microMacroKernel_le
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) (hH_cpt : IsCompact (rcImage ξ))
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_prob : ∫⁻ z, μBar0 z = 1) (h0_supp : ∀ z ∉ rcImage ξ, μBar0 z = 0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1) (hq0_supp : ∀ w, ∀ z' ∉ rcImage ξ, q0 w z' = 0)
    (h0_bds : ∃ m0 > (0 : ℝ), ∃ M0 > (0 : ℝ),
      ∀ z ∈ rcImage ξ, ENNReal.ofReal m0 ≤ μBar0 z ∧ μBar0 z ≤ ENNReal.ofReal M0)
    (hq0_lb : ∃ εq > (0 : ℝ), ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, ENNReal.ofReal εq ≤ q0 z z')
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    {Mν : ℝ} (hν_bdd : ∀ y, νBar y (ξ y) ≤ ENNReal.ofReal Mν)
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z' ∈ rcImage ξ → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1) :
    ∃ η > (0 : ℝ), ∃ κ > (0 : ℝ), κ < 1 ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      tvDist (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x) (normalizedDensityMeasure volume μ) ≤
        tvDist (((coarseMHKernel μBar0 q0) ^ k) (ξ x)) (normalizedDensityMeasure volume μBar0) +
          η * κ ^ k :=
  tvDist_pow_microMacroKernel_le_of_subset_compact hμ hξ hH_cpt Subset.rfl hμ0 h0_prob h0_supp
    hq0 hq0_top hq0_prob hq0_supp h0_bds hq0_lb hν hν_bdd hν_pos hexact hν_fib

/-- **Uniform ergodicity inheritance corollary (`\label{thm:ergodicity_mM-MCMC}`, line 440)**. -/
theorem uniform_ergodicity_microMacroKernel_of_coarse
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) (hH_cpt : IsCompact (rcImage ξ))
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_prob : ∫⁻ z, μBar0 z = 1) (h0_supp : ∀ z ∉ rcImage ξ, μBar0 z = 0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1) (hq0_supp : ∀ w, ∀ z' ∉ rcImage ξ, q0 w z' = 0)
    (h0_bds : ∃ m0 > (0 : ℝ), ∃ M0 > (0 : ℝ),
      ∀ z ∈ rcImage ξ, ENNReal.ofReal m0 ≤ μBar0 z ∧ μBar0 z ≤ ENNReal.ofReal M0)
    (hq0_lb : ∃ εq > (0 : ℝ), ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, ENNReal.ofReal εq ≤ q0 z z')
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    {Mν : ℝ} (hν_bdd : ∀ y, νBar y (ξ y) ≤ ENNReal.ofReal Mν)
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      z' ∈ rcImage ξ → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1)
    {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcoarse_erg : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin n)), z ∈ rcImage ξ →
      tvDist (((coarseMHKernel μBar0 q0) ^ k) z) (normalizedDensityMeasure volume μBar0) ≤
        C * ρ ^ k) :
    ∃ η > (0 : ℝ), ∃ κ > (0 : ℝ), κ < 1 ∧ 0 < C + η ∧ max ρ κ < 1 ∧
      ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
        tvDist (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x) (normalizedDensityMeasure volume μ) ≤
          (C + η) * (max ρ κ) ^ k := by
  obtain ⟨η, hη, κ, hκ0, hκ1, hrate⟩ :=
    tvDist_pow_microMacroKernel_le hμ hξ hH_cpt hμ0 h0_prob h0_supp hq0 hq0_top hq0_prob hq0_supp
      h0_bds hq0_lb hν hν_bdd hν_pos hexact hν_fib
  refine ⟨η, hη, κ, hκ0, hκ1, add_pos hC hη, max_lt hρ1 hκ1, fun k x ↦ ?_⟩
  calc tvDist (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x) (normalizedDensityMeasure volume μ)
      ≤ tvDist (((coarseMHKernel μBar0 q0) ^ k) (ξ x)) (normalizedDensityMeasure volume μBar0) +
          η * κ ^ k := hrate k x
    _ ≤ C * ρ ^ k + η * κ ^ k := add_le_add_left (hcoarse_erg k (ξ x) ⟨x, rfl⟩) _
    _ ≤ C * (max ρ κ) ^ k + η * (max ρ κ) ^ k := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 (le_max_left ρ κ) k) hC.le)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ0.le (le_max_right ρ κ) k) hη.le)
    _ = (C + η) * (max ρ κ) ^ k := (add_mul C η _).symm

end CoareaContractionAndRate

section CompactSinWitness

/-- Compact-image reaction coordinate $\xi(x) = \sin(x_0)$ from $\mathbb{R}^2$ onto $[-1, 1]
\subseteq \mathbb{R}^1$, matching `isRegularReactionCoord_sin`. -/
noncomputable def sinFirstCoordRC (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sin (x 0)

/-- Definitional unfolding of `sinFirstCoordRC`. -/
theorem sinFirstCoordRC_def : sinFirstCoordRC =
    fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sin (x 0) := by rfl

/-- Coordinatewise evaluation of `sinFirstCoordRC`. -/
@[simp, grind =]
theorem sinFirstCoordRC_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    sinFirstCoordRC x i = Real.sin (x 0) := by rfl

private noncomputable def realToEucl1 : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 fun _ : Fin 1 ↦ u
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i; rfl
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    simp [EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma rcImage_sinFirstCoordRC_eq :
    rcImage sinFirstCoordRC = realToEucl1 '' Set.Icc (-1 : ℝ) 1 := by
  ext z; simp only [mem_rcImage_iff, mem_image]; constructor
  · rintro ⟨x, rfl⟩; refine ⟨Real.sin (x 0), Real.sin_mem_Icc (x 0), ?_⟩; ext i; fin_cases i; rfl
  · rintro ⟨u, hu, rfl⟩
    refine ⟨EuclideanSpace.single 0 (Real.arcsin u), ?_⟩
    ext i; fin_cases i; simp [sinFirstCoordRC_apply, Real.sin_arcsin hu.1 hu.2, realToEucl1]

private lemma isCompact_rcImage_sinFirstCoordRC : IsCompact (rcImage sinFirstCoordRC) := by
  rw [rcImage_sinFirstCoordRC_eq]; exact isCompact_Icc.image realToEucl1.continuous

private lemma volume_rcImage_sinFirstCoordRC :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (rcImage sinFirstCoordRC) = 2 := by
  have hmp : MeasurePreserving realToEucl1 volume volume := by
    have hvol1 : (volume : Measure ℝ) = μHE[1] := by
      have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
      rwa [Module.finrank_self, eq_comm] at h
    have hvolE : (volume : Measure (EuclideanSpace ℝ (Fin 1))) = μHE[1] := by
      have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
        (V := EuclideanSpace ℝ (Fin 1))
      rwa [finrank_euclideanSpace_fin, eq_comm] at h
    refine ⟨realToEucl1.continuous.measurable, ?_⟩
    rw [hvol1, hvolE, realToEucl1.isometry.map_euclideanHausdorffMeasure,
      realToEucl1.surjective.range_eq, Measure.restrict_univ]
  have himg : realToEucl1 '' Set.Icc (-1 : ℝ) 1 = realToEucl1.symm ⁻¹' Set.Icc (-1 : ℝ) 1 :=
    realToEucl1.toEquiv.image_eq_preimage_symm _
  rw [rcImage_sinFirstCoordRC_eq, himg, ← hmp.map_eq,
    Measure.map_apply realToEucl1.continuous.measurable
      (realToEucl1.symm.continuous.measurable measurableSet_Icc), Set.preimage_preimage]
  have hpre : (fun x : ℝ ↦ realToEucl1.symm (realToEucl1 x)) ⁻¹' Set.Icc (-1 : ℝ) 1 =
      Set.Icc (-1 : ℝ) 1 := by ext u; simp
  rw [hpre, Real.volume_Icc]; norm_num

private noncomputable def sinLineEmbed (u t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (Real.arcsin u) (fun _ : Fin 1 ↦ t))

private lemma sinLineEmbed_isometry (u : ℝ) : Isometry (sinLineEmbed u) :=
  Isometry.of_dist_eq fun t₁ t₂ ↦ by
    simp [sinLineEmbed, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma sinLineEmbed_norm_sq (u t : ℝ) :
    ‖sinLineEmbed u t‖ ^ 2 = (Real.arcsin u) ^ 2 + t ^ 2 := by
  simp [sinLineEmbed, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma sinLineEmbed_mem_rcLevelSet {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    sinLineEmbed u t ∈ rcLevelSet sinFirstCoordRC (realToEucl1 u) := by
  rw [mem_rcLevelSet_iff]; ext i; fin_cases i
  have h0 : sinLineEmbed u t 0 = Real.arcsin u := rfl
  simp [sinFirstCoordRC_apply, h0, Real.sin_arcsin hu.1 hu.2, realToEucl1]

private lemma sqrt_det_rcGramMatrix_sinLineEmbed (u t : ℝ) :
    Real.sqrt (rcGramMatrix sinFirstCoordRC (sinLineEmbed u t)).det = Real.sqrt (1 - u ^ 2) := by
  let x0 : EuclideanSpace ℝ (Fin 2) := sinLineEmbed u t
  let g0 : EuclideanSpace ℝ (Fin 2) :=
    (Real.cos (Real.arcsin u)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hx00 : x0 0 = Real.arcsin u := rfl
  have hp0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        (EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) := by
      ext v; simp [EuclideanSpace.inner_single_left]
    rw [hdual]; exact (EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt
  have hgrad_sin : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0)) g0 x0 := by
    rw [hasGradientAt_iff_hasFDerivAt] at hp0 ⊢
    have hsmul : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g0 = (Real.cos (x0 0)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      dsimp only [g0]; rw [← hx00, map_smul]
    rw [hsmul]; exact hp0.sin
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ sinFirstCoordRC y 0) =
      fun y ↦ Real.sin (y 0) := funext fun y ↦ sinFirstCoordRC_apply y 0
  have hnorm1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hcos_nn : 0 ≤ Real.cos (Real.arcsin u) := Real.cos_arcsin u ▸ Real.sqrt_nonneg _
  rw [rcGramMatrix_det_eq_norm_gradient_sq, hfn, hgrad_sin.gradient]
  dsimp only [g0]
  rw [norm_smul, hnorm1, mul_one, Real.norm_of_nonneg hcos_nn, Real.sqrt_sq hcos_nn,
    Real.cos_arcsin]

private lemma fiber_lintegral_quadPotential_ge {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z 0 ∈ Set.Ioo (-1 : ℝ) 1) :
    ENNReal.ofReal (Real.exp (-Real.pi ^ 2 / 8) * Real.sqrt (2 * Real.pi)) ≤
      ∫⁻ x, gibbsUnnormDensity 1 quadPotential x ∂(rcCoareaMeasure sinFirstCoordRC z) := by
  let u := z 0
  have hz_eq : z = realToEucl1 u := by ext i; fin_cases i; rfl
  have h1u_pos : 0 < 1 - u ^ 2 := by nlinarith [hz.1, hz.2]
  have hinv_ge_one : 1 ≤ (Real.sqrt (1 - u ^ 2))⁻¹ :=
    (one_le_inv₀ (Real.sqrt_pos.mpr h1u_pos)).mpr
      (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg u]))
  have harcsin_sq : (Real.arcsin u) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
    nlinarith [Real.neg_pi_div_two_le_arcsin u, Real.arcsin_le_pi_div_two u]
  have hsub : Set.range (sinLineEmbed u) ⊆ rcLevelSet sinFirstCoordRC z := by
    rintro _ ⟨t, rfl⟩; rw [hz_eq]; exact sinLineEmbed_mem_rcLevelSet (Ioo_subset_Icc_self hz) t
  have hmap_line : Measure.map (sinLineEmbed u) (volume : Measure ℝ) =
      (μHE[2 - 1]).restrict (Set.range (sinLineEmbed u)) := by
    have hvol_he1 : (volume : Measure ℝ) = μHE[1] := by
      have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ)
      rwa [Module.finrank_self, eq_comm] at h
    change _ = (μHE[1]).restrict _
    rw [hvol_he1, (sinLineEmbed_isometry u).map_euclideanHausdorffMeasure]
  let wFn : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((Real.sqrt (rcGramMatrix sinFirstCoordRC x).det)⁻¹) *
      gibbsUnnormDensity 1 quadPotential x
  have hwFn_m : Measurable wFn :=
    (ENNReal.measurable_ofReal.comp (measurable_sqrt_det_rcGramMatrix _).inv).mul
      (measurable_gibbsUnnormDensity 1 (by rw [quadPotential_def]; fun_prop))
  have hgauss : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_gaussian (1 / 2 : ℝ)]
    congr 2; ring
  calc ENNReal.ofReal (Real.exp (-Real.pi ^ 2 / 8) * Real.sqrt (2 * Real.pi))
      = ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-Real.pi ^ 2 / 8)) *
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
        rw [lintegral_const_mul _ (by fun_prop), hgauss, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ∫⁻ t : ℝ, wFn (sinLineEmbed u t) := lintegral_mono fun t ↦ by
        dsimp only [wFn]
        rw [sqrt_det_rcGramMatrix_sinLineEmbed u t, gibbsUnnormDensity_apply, quadPotential_apply,
          sinLineEmbed_norm_sq u t]
        have hexp_le : Real.exp (-Real.pi ^ 2 / 8) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤
            Real.exp (-1 * (1 / 2 * ((Real.arcsin u) ^ 2 + t ^ 2))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc ENNReal.ofReal (Real.exp (-Real.pi ^ 2 / 8)) *
              ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * t ^ 2))
            = 1 * ENNReal.ofReal (Real.exp (-Real.pi ^ 2 / 8) *
                Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
              rw [one_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]
          _ ≤ ENNReal.ofReal ((Real.sqrt (1 - u ^ 2))⁻¹) *
              ENNReal.ofReal (Real.exp (-1 * (1 / 2 * ((Real.arcsin u) ^ 2 + t ^ 2)))) :=
            mul_le_mul' (ENNReal.one_le_ofReal.mpr hinv_ge_one) (ENNReal.ofReal_le_ofReal hexp_le)
    _ = ∫⁻ x in Set.range (sinLineEmbed u), wFn x ∂μHE[2 - 1] := by
        rw [← lintegral_map hwFn_m (sinLineEmbed_isometry u).continuous.measurable, hmap_line]
    _ ≤ ∫⁻ x in rcLevelSet sinFirstCoordRC z, wFn x ∂μHE[2 - 1] :=
        lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ = ∫⁻ x, gibbsUnnormDensity 1 quadPotential x ∂(rcCoareaMeasure sinFirstCoordRC z) :=
        (lintegral_rcCoareaMeasure sinFirstCoordRC z
          (measurable_gibbsUnnormDensity 1 (by rw [quadPotential_def]; fun_prop))).symm

/-- **Non-vacuity witness for Theorem 2 (`\label{thm:ergodicity_mM-MCMC}`)**: on $\mathbb{R}^2 \to
\mathbb{R}^1$ with $\xi(x) = \sin(x_0)$ (`sinFirstCoordRC`, compact image $[-1, 1]$) and quadratic
confining fiber weight $V(x) = \frac{1}{2}\|x\|^2$, there exist genuine target, coarse, proposal,
and exact-reconstruction densities satisfying **all** hypotheses of `tvDist_pow_microMacroKernel_le`
jointly, with strict holding rate $\kappa \in (0, 1)$ and quantitative convergence bound. -/
theorem compactSinReactionCoord_ergodicity_witness :
    ∃ (μ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (μBar0 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (q0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞)
      (νBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) (Mν : ℝ),
      Measurable μ ∧ IsRegularReactionCoord sinFirstCoordRC ∧
      IsCompact (rcImage sinFirstCoordRC) ∧ Measurable μBar0 ∧ (∫⁻ z, μBar0 z = 1) ∧
      (∀ z ∉ rcImage sinFirstCoordRC, μBar0 z = 0) ∧ Measurable (Function.uncurry q0) ∧
      (∀ z z', q0 z z' ≠ ⊤) ∧ (∀ z, ∫⁻ z', q0 z z' = 1) ∧
      (∀ w, ∀ z' ∉ rcImage sinFirstCoordRC, q0 w z' = 0) ∧
      (∃ m0 > (0 : ℝ), ∃ M0 > (0 : ℝ), ∀ z ∈ rcImage sinFirstCoordRC,
        ENNReal.ofReal m0 ≤ μBar0 z ∧ μBar0 z ≤ ENNReal.ofReal M0) ∧
      (∃ εq > (0 : ℝ), ∀ z ∈ rcImage sinFirstCoordRC, ∀ z' ∈ rcImage sinFirstCoordRC,
        ENNReal.ofReal εq ≤ q0 z z') ∧
      Measurable (Function.uncurry νBar) ∧ (∀ y, νBar y (sinFirstCoordRC y) ≤ ENNReal.ofReal Mν) ∧
      (∀ y, 0 < νBar y (sinFirstCoordRC y)) ∧
      (∀ y, μ y = μBar0 (sinFirstCoordRC y) * νBar y (sinFirstCoordRC y)) ∧
      (∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), z' ∈ rcImage sinFirstCoordRC →
        ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure sinFirstCoordRC z') = 1) ∧
      ∃ η > (0 : ℝ), ∃ κ > (0 : ℝ), κ < 1 ∧
        ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
          tvDist (((microMacroKernel μ sinFirstCoordRC μBar0 q0 νBar) ^ k) x)
              (normalizedDensityMeasure volume μ) ≤
            tvDist (((coarseMHKernel μBar0 q0) ^ k) (sinFirstCoordRC x))
              (normalizedDensityMeasure volume μBar0) + η * κ ^ k := by
  let ξ := sinFirstCoordRC
  have hξ : IsRegularReactionCoord ξ := by
    change IsRegularReactionCoord sinFirstCoordRC
    rw [sinFirstCoordRC_def]; exact isRegularReactionCoord_sin
  have hH_cpt : IsCompact (rcImage ξ) := isCompact_rcImage_sinFirstCoordRC
  have hH_meas : MeasurableSet (rcImage ξ) := hH_cpt.isClosed.measurableSet
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    gibbsUnnormDensity 1 (quadPotential : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hg_m : Measurable g :=
    measurable_gibbsUnnormDensity 1 (by rw [quadPotential_def]; fun_prop)
  have hg_pos : ∀ x, 0 < g x := gibbsUnnormDensity_pos 1 quadPotential
  have hg_le_one : ∀ x, g x ≤ 1 := fun x ↦ by
    change gibbsUnnormDensity 1 quadPotential x ≤ 1
    rw [gibbsUnnormDensity_apply, quadPotential_apply]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖]))
  let S : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun z ↦ ∫⁻ x, g x ∂(rcCoareaMeasure ξ z)
  have hS_ae : AEMeasurable S volume := aemeasurable_lintegral_rcCoareaMeasure hξ hg_m
  have hS_fin_ae : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), S z < ⊤ := by
    refine ae_lt_top' hS_ae (ne_of_lt ?_)
    rw [← lintegral_eq_lintegral_rcCoareaMeasure hξ hg_m, ← gibbsPartitionFun_def,
      gibbsPartitionFun_quadPotential (by norm_num : (0 : ℝ) < 1) 2]
    exact ENNReal.ofReal_lt_top
  let c0 : ℝ := Real.exp (-Real.pi ^ 2 / 8) * Real.sqrt (2 * Real.pi)
  have hc0_pos : 0 < c0 := mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  let Smk : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := hS_ae.mk S
  have hSmk_m : Measurable Smk := hS_ae.measurable_mk
  let Good : Set (EuclideanSpace ℝ (Fin 1)) := {z | ENNReal.ofReal c0 ≤ Smk z ∧ Smk z < ⊤}
  have hGood_m : MeasurableSet Good :=
    (measurableSet_le measurable_const hSmk_m).inter (measurableSet_lt hSmk_m measurable_const)
  let νBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun x z ↦ @ite _ (z ∈ Good) (Classical.propDecidable _)
      (g x / Smk z) (ENNReal.ofReal c0⁻¹ * g x)
  have hν_m : Measurable (Function.uncurry νBar) :=
    Measurable.ite (measurable_snd hGood_m)
      ((hg_m.comp measurable_fst).div (hSmk_m.comp measurable_snd))
      ((hg_m.comp measurable_fst).const_mul _)
  have hν_bdd : ∀ y, νBar y (ξ y) ≤ ENNReal.ofReal c0⁻¹ := fun y ↦ by
    dsimp only [νBar]; split_ifs with hz
    · exact (ENNReal.div_le_div (hg_le_one y) hz.1).trans_eq
        (by rw [one_div, ENNReal.ofReal_inv_of_pos hc0_pos])
    · exact (mul_le_mul_right (hg_le_one y) _).trans_eq (mul_one _)
  have hν_pos : ∀ y, 0 < νBar y (ξ y) := fun y ↦ by
    dsimp only [νBar]; split_ifs with hz
    · exact ENNReal.div_pos (hg_pos y).ne' hz.2.ne
    · exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc0_pos)).ne' (hg_pos y).ne'
  have hν_fib : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      z' ∈ rcImage ξ → ∫⁻ x', νBar x' z' ∂(rcCoareaMeasure ξ z') = 1 := by
    have hnot_bd : ∀ᵐ z' ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        z' ∉ ({realToEucl1 (-1), realToEucl1 1} : Set (EuclideanSpace ℝ (Fin 1))) :=
      compl_mem_ae_iff.mpr (Set.Finite.measure_zero (Set.toFinite _) volume)
    filter_upwards [hS_ae.ae_eq_mk, hS_fin_ae, hnot_bd] with z' hS_eq hS_lt hz_not_bd hz_mem
    have hz_ioo : z' 0 ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [rcImage_sinFirstCoordRC_eq] at hz_mem; rcases hz_mem with ⟨u, hu, rfl⟩
      have hu0 : (realToEucl1 u) 0 = u := rfl; rw [hu0]
      exact ⟨lt_of_le_of_ne hu.1 (fun h ↦ hz_not_bd (by simp [← h])),
        lt_of_le_of_ne hu.2 (fun h ↦ hz_not_bd (by simp [h]))⟩
    have hz_good : z' ∈ Good := by
      change ENNReal.ofReal c0 ≤ hS_ae.mk S z' ∧ hS_ae.mk S z' < ⊤
      rw [← hS_eq]
      exact ⟨fiber_lintegral_quadPotential_ge hz_ioo, hS_lt⟩
    have hν_z' : (fun x' ↦ νBar x' z') = fun x' ↦ (Smk z')⁻¹ * g x' := by
      funext x'; simp [νBar, hz_good, div_eq_mul_inv, mul_comm]
    have hSmk_pos : Smk z' ≠ 0 := ((ENNReal.ofReal_pos.mpr hc0_pos).trans_le hz_good.1).ne'
    rw [hν_z', lintegral_const_mul _ hg_m, show (∫⁻ x', g x' ∂rcCoareaMeasure ξ z') = Smk z' from
      hS_eq, ENNReal.inv_mul_cancel hSmk_pos hz_good.2.ne]
  let μBar0 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    (rcImage ξ).indicator fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)
  have hμ0_m : Measurable μBar0 := measurable_const.indicator hH_meas
  have h0_prob : ∫⁻ z, μBar0 z = 1 := by
    rw [lintegral_indicator hH_meas, setLIntegral_const, volume_rcImage_sinFirstCoordRC,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have h0_supp : ∀ z ∉ rcImage ξ, μBar0 z = 0 := fun z hz ↦ indicator_of_notMem hz _
  let q0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun _ z' ↦ μBar0 z'
  have hq0_m : Measurable (Function.uncurry q0) := hμ0_m.comp measurable_snd
  have hq0_top : ∀ z z', q0 z z' ≠ ⊤ := fun _ z' ↦ by
    dsimp only [q0, μBar0]; by_cases hz : z' ∈ rcImage ξ <;> simp [hz]
  have hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1 := fun _ ↦ h0_prob
  have hq0_supp : ∀ w, ∀ z' ∉ rcImage ξ, q0 w z' = 0 := fun _ z' hz' ↦ h0_supp z' hz'
  have h0_bds : ∃ m0 > (0 : ℝ), ∃ M0 > (0 : ℝ),
      ∀ z ∈ rcImage ξ, ENNReal.ofReal m0 ≤ μBar0 z ∧ μBar0 z ≤ ENNReal.ofReal M0 :=
    ⟨1 / 2, by norm_num, 1 / 2, by norm_num, fun z hz ↦ by simp [μBar0, indicator_of_mem hz]⟩
  have hq0_lb : ∃ εq > (0 : ℝ), ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, ENNReal.ofReal εq ≤ q0 z z' :=
    ⟨1 / 2, by norm_num, fun _ _ z' hz' ↦ by simp [q0, μBar0, indicator_of_mem hz']⟩
  let μ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun y ↦ μBar0 (ξ y) * νBar y (ξ y)
  have hμ_m : Measurable μ := (hμ0_m.comp hξ.1).mul (hν_m.comp (measurable_id.prodMk hξ.1))
  have hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y) := fun _ ↦ rfl
  refine ⟨μ, μBar0, q0, νBar, c0⁻¹, hμ_m, hξ, hH_cpt, hμ0_m, h0_prob, h0_supp,
    hq0_m, hq0_top, hq0_prob, hq0_supp, h0_bds, hq0_lb, hν_m, hν_bdd, hν_pos, hexact, hν_fib,
    tvDist_pow_microMacroKernel_le hμ_m hξ hH_cpt hμ0_m h0_prob h0_supp hq0_m hq0_top hq0_prob
      hq0_supp h0_bds hq0_lb hν_m hν_bdd hν_pos hexact hν_fib⟩

end CompactSinWitness

end Papers.arxiv_2002_09324
