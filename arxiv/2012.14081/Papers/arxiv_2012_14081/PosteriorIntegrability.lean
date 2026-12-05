module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Ramos, Osafu A. Egbon, Pedro L.
   Ramos, Francisco A. Rodrigues, Francisco Louzada, "Objective Bayesian Analysis for the
   Differential Entropy of the Gamma Distribution", arXiv:2012.14081,
   https://arxiv.org/abs/2012.14081. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2012_14081.ObjectivePriors

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import PaperLib.Probability.Concentration.SubWeibullBernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Posterior Properness and Posterior Entropy Mean Finiteness

This module formalizes the main Bayesian posterior theorems of Section 3 and the empirical
dataset application of Section 5.2 in Eduardo Ramos, Osafu A. Egbon, Pedro L. Ramos, Francisco A.
Rodrigues, and Francisco Louzada, *Objective Bayesian analysis for the differential entropy of the
Gamma distribution* (`arXiv:2012.14081v1`).

We construct the genuine `Measure (ℝ × ℝ)` posterior probability distributions induced by the four
objective priors (`π₁`, `π₂`, `π₃`, `π₄`), establish Fubini reductions between 2D joint posterior
integrability on `ℝ × ℝ` and 1D marginal `W`-integrability on `(0, ∞)`, prove posterior properness
for all `n ≥ 2` across all four priors (Theorems 3.3, 3.5, 3.7, and Section 3.3 Theorem), prove
finiteness of the posterior mean of `H` for all `n ≥ 2` under Jeffreys' prior (Theorem 3.4), and
establish the sharp `n ≥ 3` threshold (with general `n = 2` divergence proofs and concrete `![1, 2]`
counterexamples) for finiteness of the posterior mean of `H` under the two reference priors and
Tibshirani's matching prior (Theorems 3.6, 3.8, and 3.10). Finally, we instantiate all main
theorems on the `n = 21` sugarcane harvester failure-time dataset from Section 5.2.

## Main declarations

- `unnormPosteriorMeasure`, `posteriorNormConst`, `posteriorMeasure`,
  `jeffreysPosteriorMeasure`, `refBetaPosteriorMeasure`, `refAlphaPosteriorMeasure`,
  `matchingPosteriorMeasure`: unnormalized and normalized `Measure (ℝ × ℝ)` posterior laws.
- `isProbabilityMeasure_posteriorMeasure`, `integrable_entropy_posteriorMeasure_iff`: general
  properness and posterior entropy integrability criteria.
- `integrable_jeffreysPostDensity`, `isProbabilityMeasure_jeffreysPosteriorMeasure` (Theorem 3.3),
  `integrable_snd_mul_jeffreysPostDensity`, `integrable_entropy_jeffreysPosteriorMeasure`
  (Theorem 3.4).
- `integrable_refBetaPostDensity`, `isProbabilityMeasure_refBetaPosteriorMeasure` (Theorem 3.5),
  `integrable_entropy_refBetaPosteriorMeasure`,
  `not_integrable_entropy_refBetaPosteriorMeasure_two`,
  `integrable_entropy_refBetaPosteriorMeasure_iff_three_le`,
  `not_integrable_entropy_refBetaPosteriorMeasure_sample_one_two` (Theorem 3.6 and `n = 2`
  counterexample).
- `integrable_refAlphaPostDensity`, `isProbabilityMeasure_refAlphaPosteriorMeasure` (Theorem 3.7),
  `integrable_entropy_refAlphaPosteriorMeasure`,
  `not_integrable_entropy_refAlphaPosteriorMeasure_two`,
  `integrable_entropy_refAlphaPosteriorMeasure_iff_three_le`,
  `not_integrable_entropy_refAlphaPosteriorMeasure_sample_one_two` (Theorem 3.8 and `n = 2`
  counterexample).
- `integrable_matchingPostDensity`, `isProbabilityMeasure_matchingPosteriorMeasure` (Section 3.3
  Theorem), `integrable_entropy_matchingPosteriorMeasure`,
  `not_integrable_entropy_matchingPosteriorMeasure_two`,
  `integrable_entropy_matchingPosteriorMeasure_iff_three_le`,
  `not_integrable_entropy_matchingPosteriorMeasure_sample_one_two` (Theorem 3.10 and `n = 2`
  counterexample).
- `sugarcaneFailureTimes`, `isProbabilityMeasure_sugarcaneFailureTimes`,
  `integrable_entropy_sugarcaneFailureTimes`: Section 5.2 sugarcane failure dataset instantiation.

## Source correspondence

- `main.tex` (`arXiv:2012.14081v1`, Sections 3 and 5.2):
  - `\label{theo33}`: `integrable_jeffreysPostDensity`,
    `isProbabilityMeasure_jeffreysPosteriorMeasure`.
  - `\label{theo34}`: `integrable_snd_mul_jeffreysPostDensity`,
    `integrable_entropy_jeffreysPosteriorMeasure`.
  - `\label{theo35}`: `integrable_refBetaPostDensity`,
    `isProbabilityMeasure_refBetaPosteriorMeasure`.
  - `\label{theo36}`: `integrable_entropy_refBetaPosteriorMeasure`,
    `not_integrable_entropy_refBetaPosteriorMeasure_two`,
    `integrable_entropy_refBetaPosteriorMeasure_iff_three_le`,
    `not_integrable_entropy_refBetaPosteriorMeasure_sample_one_two`.
  - `\label{theo37}`: `integrable_refAlphaPostDensity`,
    `isProbabilityMeasure_refAlphaPosteriorMeasure`.
  - `\label{theo38}`: `integrable_entropy_refAlphaPosteriorMeasure`,
    `not_integrable_entropy_refAlphaPosteriorMeasure_two`,
    `integrable_entropy_refAlphaPosteriorMeasure_iff_three_le`,
    `not_integrable_entropy_refAlphaPosteriorMeasure_sample_one_two`.
  - Section 3.3 Theorem (`main.tex` line 470): `integrable_matchingPostDensity`,
    `isProbabilityMeasure_matchingPosteriorMeasure`.
  - `\label{theo310}`: `integrable_entropy_matchingPosteriorMeasure`,
    `not_integrable_entropy_matchingPosteriorMeasure_two`,
    `integrable_entropy_matchingPosteriorMeasure_iff_three_le`,
    `not_integrable_entropy_matchingPosteriorMeasure_sample_one_two`.
  - Section 5.2 (`main.tex` line 673): `sugarcaneFailureTimes`,
    `isProbabilityMeasure_sugarcaneFailureTimes`, `integrable_entropy_sugarcaneFailureTimes`.

## Formalization Notes

- In Section 3.2.1 (`\label{theo36}`, line 377), Section 3.2.2 (`\label{theo38}`, line 435), and
  Section 3.3 (`\label{theo310}`, line 493), the paper states that the posterior mean of `H` is
  finite for all `n ≥ 2`. However, at `n = 2` the majorants `h₂(W) ∝ W^{n - 3}` (line 392) and
  `h₄(W) ∝ W^{n - 7/2}` (line 508) behave as `W⁻¹` and `W^{-3/2}` as `W → 0⁺`, and the exact
  inner `H`-integral diverges at `0⁺` for every positive two-element sample with distinct
  observations (in particular on `![1, 2]`). The sharp threshold is `n ≥ 3`, established in
  `integrable_entropy_refBetaPosteriorMeasure_iff_three_le`,
  `integrable_entropy_refAlphaPosteriorMeasure_iff_three_le`, and
  `integrable_entropy_matchingPosteriorMeasure_iff_three_le`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2012_14081

/-! ### 1. Genuine `Measure (ℝ × ℝ)` Posterior Probability Distributions -/

/-- Unnormalized posterior measure on `ℝ × ℝ` with density
`ENNReal.ofReal (jointPosteriorKernel priorWH x)`. -/
noncomputable def unnormPosteriorMeasure {n : ℕ} (priorWH : ℝ → ℝ) (x : Fin n → ℝ) :
    Measure (ℝ × ℝ) :=
  volume.withDensity fun p ↦ ENNReal.ofReal (jointPosteriorKernel priorWH x p)

/-- Posterior normalizing constant `∫ p : ℝ × ℝ, jointPosteriorKernel priorWH x p`. -/
noncomputable def posteriorNormConst {n : ℕ} (priorWH : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, jointPosteriorKernel priorWH x p

/-- Normalized posterior measure `(ENNReal.ofReal Z)⁻¹ • unnormPosteriorMeasure priorWH x` on
`ℝ × ℝ`. -/
noncomputable def posteriorMeasure {n : ℕ} (priorWH : ℝ → ℝ) (x : Fin n → ℝ) :
    Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (posteriorNormConst priorWH x))⁻¹ • unnormPosteriorMeasure priorWH x

/-- Posterior distribution on `(W, H) ∈ ℝ × ℝ` induced by Jeffreys' prior. -/
noncomputable def jeffreysPosteriorMeasure {n : ℕ} (x : Fin n → ℝ) : Measure (ℝ × ℝ) :=
  posteriorMeasure jeffreysPriorWH x

/-- Posterior distribution on `(W, H) ∈ ℝ × ℝ` induced by the `β`-reference prior. -/
noncomputable def refBetaPosteriorMeasure {n : ℕ} (x : Fin n → ℝ) : Measure (ℝ × ℝ) :=
  posteriorMeasure refBetaPriorWH x

/-- Posterior distribution on `(W, H) ∈ ℝ × ℝ` induced by the `α`-reference prior. -/
noncomputable def refAlphaPosteriorMeasure {n : ℕ} (x : Fin n → ℝ) : Measure (ℝ × ℝ) :=
  posteriorMeasure refAlphaPriorWH x

/-- Posterior distribution on `(W, H) ∈ ℝ × ℝ` induced by Tibshirani's matching prior. -/
noncomputable def matchingPosteriorMeasure {n : ℕ} (x : Fin n → ℝ) : Measure (ℝ × ℝ) :=
  posteriorMeasure matchingPriorWH x

/-- Whenever `jointPosteriorKernel priorWH x` is nonnegative, integrable on `ℝ × ℝ`, and has
strictly positive integral `posteriorNormConst priorWH x > 0`, `posteriorMeasure priorWH x` is a
probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_posteriorMeasure {n : ℕ} {priorWH : ℝ → ℝ} {x : Fin n → ℝ}
    (hnonneg : ∀ p : ℝ × ℝ, 0 ≤ jointPosteriorKernel priorWH x p)
    (hint : Integrable (jointPosteriorKernel priorWH x) volume)
    (hpos : 0 < posteriorNormConst priorWH x) :
    IsProbabilityMeasure (posteriorMeasure priorWH x) where
  measure_univ := by
    have huniv : unnormPosteriorMeasure priorWH x Set.univ =
        ENNReal.ofReal (posteriorNormConst priorWH x) := by
      rw [unnormPosteriorMeasure, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall hnonneg), posteriorNormConst]
    rw [posteriorMeasure, smul_apply, smul_eq_mul, huniv,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

/-- Under properness (`0 ≤ jointPosteriorKernel`, `Measurable`, and `0 < posteriorNormConst`),
entropy `p ↦ p.2` is integrable with respect to `posteriorMeasure priorWH x` if and only if
`p ↦ p.2 * jointPosteriorKernel priorWH x p` is Lebesgue integrable on `ℝ × ℝ`. -/
theorem integrable_entropy_posteriorMeasure_iff {n : ℕ} {priorWH : ℝ → ℝ} {x : Fin n → ℝ}
    (hnonneg : ∀ p : ℝ × ℝ, 0 ≤ jointPosteriorKernel priorWH x p)
    (hmeas : Measurable (jointPosteriorKernel priorWH x))
    (hpos : 0 < posteriorNormConst priorWH x) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (posteriorMeasure priorWH x) ↔
      Integrable (fun p : ℝ × ℝ ↦ p.2 * jointPosteriorKernel priorWH x p) volume := by
  have hinv_pos : (ENNReal.ofReal (posteriorNormConst priorWH x))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hinv_top : (ENNReal.ofReal (posteriorNormConst priorWH x))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [posteriorMeasure, integrable_smul_measure hinv_pos hinv_top, unnormPosteriorMeasure,
    integrable_withDensity_iff_integrable_smul' hmeas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hnonneg p), smul_eq_mul, mul_comm]

/-! ### 2. Measurability, Continuity, and Fubini 2D-to-1D Reductions -/

private lemma jointPosteriorKernel_nonneg_of_prior_pos {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior : ∀ w > 0, 0 < priorWH w) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (p : ℝ × ℝ) :
    0 ≤ jointPosteriorKernel priorWH x p := by
  rw [jointPosteriorKernel_def]
  split_ifs with hw
  · exact mul_nonneg (hprior p.1 hw).le (gammaEntropyLikelihood_pos hx hw p.2).le
  · exact le_rfl

private lemma jointPosteriorKernel_measurable_of_continuousOn {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior_cont : ContinuousOn priorWH (Set.Ioi 0)) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    Measurable (jointPosteriorKernel priorWH x) := by
  have hIoi : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
    (isOpen_lt continuous_const continuous_fst).measurableSet
  refine measurable_of_restrict_of_restrict_compl hIoi ?_ ?_
  · have hsub : Continuous (fun q : {p : ℝ × ℝ | 0 < p.1} ↦ priorWH q.1.1) :=
      (continuousOn_iff_continuous_domRestrict.mp hprior_cont).comp
        (continuous_fst.comp continuous_subtype_val |>.subtype_mk fun q ↦ q.2)
    have hprod : Continuous (fun q : {p : ℝ × ℝ | 0 < p.1} ↦ ∏ i, x i ^ q.1.1) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuous_const]) ?_
      intro a s ha ih
      simp only [Finset.prod_insert ha]
      exact ((Real.continuous_const_rpow (hx a).ne').comp
        (continuous_fst.comp continuous_subtype_val)).mul ih
    have hlogG : Continuous (fun q : {p : ℝ × ℝ | 0 < p.1} ↦ Real.log (Real.Gamma q.1.1)) := by
      rw [continuous_iff_continuousAt]; intro q
      have hq : 0 < q.1.1 := q.2
      exact ((Real.differentiableAt_Gamma fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.log
        (Real.Gamma_pos_of_pos hq).ne').comp_of_eq
        (continuousAt_fst.comp continuousAt_subtype_val) rfl
    have hdig : Continuous (fun q : {p : ℝ × ℝ | 0 < p.1} ↦ Real.digamma q.1.1) := by
      rw [continuous_iff_continuousAt]; intro q
      have hq : 0 < q.1.1 := q.2
      have hne : ∀ k : ℕ, q.1.1 + (k : ℝ) ≠ 0 :=
        fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpoly := (Real.contDiffAt_polygamma 0 hne).continuousAt.comp_of_eq
        (continuousAt_fst.comp continuousAt_subtype_val) rfl
      simpa only [Function.comp_def, Real.polygamma_zero] using hpoly
    have hrate : Continuous
        (fun q : {p : ℝ × ℝ | 0 < p.1} ↦ InformationTheory.gammaRateOfEntropy q.1.1 q.1.2) := by
      simp_rw [InformationTheory.gammaRateOfEntropy_def]
      exact Real.continuous_exp.comp
        ((((continuous_fst.comp continuous_subtype_val).add hlogG).add
          ((continuous_const.sub (continuous_fst.comp continuous_subtype_val)).mul hdig)).sub
          (continuous_snd.comp continuous_subtype_val))
    have hlik : Continuous
        (fun q : {p : ℝ × ℝ | 0 < p.1} ↦ gammaEntropyLikelihood x q.1.1 q.1.2) := by
      rw [funext₂ fun w h ↦ gammaEntropyLikelihood_def x w h]
      have hnum : Continuous
          (fun q : {p : ℝ × ℝ | 0 < p.1} ↦
            InformationTheory.gammaRateOfEntropy q.1.1 q.1.2 ^ ((n : ℝ) * q.1.1)) :=
        hrate.rpow (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
          fun q ↦ Or.inl (InformationTheory.gammaRateOfEntropy_pos _ _).ne'
      have hden : Continuous (fun q : {p : ℝ × ℝ | 0 < p.1} ↦ Real.Gamma q.1.1 ^ n) := by
        rw [continuous_iff_continuousAt]; intro q
        have hq : 0 < q.1.1 := q.2
        exact ((Real.differentiableAt_Gamma fun m ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.pow n).comp_of_eq
          (continuousAt_fst.comp continuousAt_subtype_val) rfl
      exact ((hnum.div hden fun q ↦ pow_ne_zero n (Real.Gamma_pos_of_pos q.2).ne').mul hprod).mul
        (Real.continuous_exp.comp (hrate.neg.mul continuous_const))
    have hres : {p : ℝ × ℝ | 0 < p.1}.domRestrict (jointPosteriorKernel priorWH x) =
        fun q ↦ priorWH q.1.1 * gammaEntropyLikelihood x q.1.1 q.1.2 := by
      ext q
      have hq : 0 < q.1.1 := q.2
      simp [Set.domRestrict_apply, jointPosteriorKernel_def, hq]
    rw [hres]
    exact (hsub.mul hlik).measurable
  · have hres : {p : ℝ × ℝ | 0 < p.1}ᶜ.domRestrict (jointPosteriorKernel priorWH x) =
        fun _ ↦ 0 := by
      ext q
      have hq : ¬ 0 < q.1.1 := q.2
      simp [Set.domRestrict_apply, jointPosteriorKernel_def, hq]
    rw [hres]
    exact measurable_const

private lemma continuousOn_polygamma_one_Ioi : ContinuousOn (Real.polygamma 1) (Set.Ioi 0) := by
  intro w (hw : 0 < w)
  have hne : ∀ k : ℕ, w + (k : ℝ) ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (Real.contDiffAt_polygamma 1 hne).continuousAt.continuousWithinAt

private lemma continuousOn_jeffreysPriorWH : ContinuousOn jeffreysPriorWH (Set.Ioi 0) := by
  rw [funext jeffreysPriorWH_def]
  exact ((continuousOn_id.mul continuousOn_polygamma_one_Ioi).sub continuousOn_const).sqrt

private lemma continuousOn_refBetaPriorWH : ContinuousOn refBetaPriorWH (Set.Ioi 0) := by
  rw [funext refBetaPriorWH_def]
  exact continuousOn_polygamma_one_Ioi.sqrt

private lemma continuousOn_refAlphaPriorWH : ContinuousOn refAlphaPriorWH (Set.Ioi 0) := by
  rw [funext refAlphaPriorWH_def]
  exact (((continuousOn_id.mul continuousOn_polygamma_one_Ioi).sub continuousOn_const).div
    continuousOn_id fun _ hw ↦ ne_of_gt hw).sqrt

private lemma continuousOn_matchingPriorWH : ContinuousOn matchingPriorWH (Set.Ioi 0) := by
  rw [funext matchingPriorWH_def]
  exact ((continuousOn_id.mul continuousOn_polygamma_one_Ioi).sub continuousOn_const).div
    Real.continuous_sqrt.continuousOn fun _ hw ↦ (Real.sqrt_pos.mpr hw).ne'

private lemma continuousOn_marginalWKernel {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior_cont : ContinuousOn priorWH (Set.Ioi 0)) (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    ContinuousOn (marginalWKernel priorWH x) (Set.Ioi 0) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) hne
  rw [funext (marginalWKernel_def priorWH x)]
  intro w (hw : 0 < w)
  have hnw_pos : 0 < (n : ℝ) * w := mul_pos (Nat.cast_pos.mpr hn) hw
  have hGamma : ContinuousAt Real.Gamma w :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hGamma_nw : ContinuousAt (fun t : ℝ ↦ Real.Gamma ((n : ℝ) * t)) w :=
    ((Real.differentiableAt_Gamma fun m ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt).comp_of_eq
      (continuousAt_const.mul continuousAt_id) rfl
  have hprod : ContinuousAt (fun t : ℝ ↦ ∏ i, x i ^ t) w := by
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuousAt_const]) ?_
    intro a s ha ih
    simp only [Finset.prod_insert ha]
    exact (Real.continuousAt_const_rpow (hx a).ne').tendsto.mul ih
  have hsum : ContinuousAt (fun t : ℝ ↦ (∑ i, x i) ^ ((n : ℝ) * t)) w :=
    (Real.continuousAt_const_rpow hsum_pos.ne').comp_of_eq
      (continuousAt_const.mul continuousAt_id) rfl
  have hden1 : (∑ i, x i) ^ ((n : ℝ) * w) ≠ 0 := (Real.rpow_pos_of_pos hsum_pos _).ne'
  have hden2 : Real.Gamma w ^ n ≠ 0 := pow_ne_zero n (Real.Gamma_pos_of_pos hw).ne'
  exact ((hprior_cont w hw).mul (hprod.continuousWithinAt.div hsum.continuousWithinAt hden1)).mul
    (hGamma_nw.continuousWithinAt.div (hGamma.pow n).continuousWithinAt hden2)

private lemma integrable_jointPosteriorKernel_right_of_nonneg {n : ℕ} {priorWH : ℝ → ℝ}
    (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (w : ℝ) :
    Integrable (fun h : ℝ ↦ jointPosteriorKernel priorWH x (w, h)) volume := by
  by_cases hw : 0 < w
  · rw [show (fun h : ℝ ↦ jointPosteriorKernel priorWH x (w, h)) = _ from
      funext (jointPosteriorKernel_eq_mul_gammaCondHDensity priorWH hn hx hw)]
    exact (integrable_gammaCondHDensity hn hx hw).const_mul _
  · simp [jointPosteriorKernel_def, hw]

private lemma norm_integral_jointPosteriorKernel_right_eq {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior : ∀ w > 0, 0 < priorWH w) (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (w : ℝ) :
    (∫ h : ℝ, ‖jointPosteriorKernel priorWH x (w, h)‖) =
      Set.indicator (Set.Ioi 0) (marginalWKernel priorWH x) w := by
  by_cases hw : 0 < w
  · simp_rw [Real.norm_of_nonneg (jointPosteriorKernel_nonneg_of_prior_pos hprior hx (w, _))]
    rw [integral_jointPosteriorKernel_right priorWH hn hx hw, Set.indicator_of_mem hw]
  · simp [jointPosteriorKernel_def, hw]

private lemma integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel {n : ℕ}
    {priorWH : ℝ → ℝ} (hprior : ∀ w > 0, 0 < priorWH w)
    (hprior_cont : ContinuousOn priorWH (Set.Ioi 0)) (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    Integrable (jointPosteriorKernel priorWH x) volume ↔
      IntegrableOn (marginalWKernel priorWH x) (Set.Ioi 0) := by
  rw [Measure.volume_eq_prod,
    integrable_prod_iff
      (jointPosteriorKernel_measurable_of_continuousOn hprior_cont hx).aestronglyMeasurable]
  simp only [norm_integral_jointPosteriorKernel_right_eq hprior hn hx,
    integrable_indicator_iff measurableSet_Ioi]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Eventually.of_forall fun _ ↦
    integrable_jointPosteriorKernel_right_of_nonneg hn hx _, h⟩⟩

private lemma posteriorNormConst_eq_setIntegral_marginalWKernel {n : ℕ} {priorWH : ℝ → ℝ}
    (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hint : Integrable (jointPosteriorKernel priorWH x) volume) :
    posteriorNormConst priorWH x = ∫ w in Set.Ioi (0 : ℝ), marginalWKernel priorWH x w := by
  unfold posteriorNormConst
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have hcongr : (fun w : ℝ ↦ ∫ h : ℝ, jointPosteriorKernel priorWH x (w, h)) =
      Set.indicator (Set.Ioi 0) (marginalWKernel priorWH x) := by
    ext w
    by_cases hw : 0 < w
    · rw [integral_jointPosteriorKernel_right priorWH hn hx hw, Set.indicator_of_mem hw]
    · simp [jointPosteriorKernel_def, hw]
  rw [hcongr, integral_indicator measurableSet_Ioi]

private lemma marginalWKernel_pos {n : ℕ} {priorWH : ℝ → ℝ} (hprior : ∀ w > 0, 0 < priorWH w)
    (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {w : ℝ} (hw : 0 < w) :
    0 < marginalWKernel priorWH x w := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) hne
  have hnw_pos : 0 < (n : ℝ) * w := mul_pos (Nat.cast_pos.mpr hn) hw
  rw [marginalWKernel_def]
  exact mul_pos
    (mul_pos (hprior w hw)
      (div_pos (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) w)
        (Real.rpow_pos_of_pos hsum_pos _)))
    (div_pos (Real.Gamma_pos_of_pos hnw_pos) (pow_pos (Real.Gamma_pos_of_pos hw) n))

private lemma posteriorNormConst_pos {n : ℕ} {priorWH : ℝ → ℝ} (hprior : ∀ w > 0, 0 < priorWH w)
    (hprior_cont : ContinuousOn priorWH (Set.Ioi 0)) (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hint : IntegrableOn (marginalWKernel priorWH x) (Set.Ioi 0)) :
    0 < posteriorNormConst priorWH x := by
  have hint2d := (integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel
    hprior hprior_cont hn hx).mpr hint
  rw [posteriorNormConst_eq_setIntegral_marginalWKernel hn hx hint2d,
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (marginalWKernel priorWH x) ∩ Set.Ioi 0 = Set.Ioi 0 :=
      inter_eq_right.mpr fun w hw ↦ (marginalWKernel_pos hprior hn hx hw).ne'
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw using
      (marginalWKernel_pos hprior hn hx hw).le
  · exact hint

/-! ### 3. Logarithmic Conditional Bound and Fubini Entropy Mean Criteria -/

private lemma abs_log_le_two_div_mul_rpow_add_self {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    |Real.log t| ≤ 2 / a * t ^ (-a / 2) + t := by
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [abs_of_nonneg (Real.log_nonneg ht1)]
    have hlog : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
    linarith [show 0 ≤ 2 / a * t ^ (-a / 2) by positivity]
  · rw [abs_of_neg (Real.log_neg ht ht1)]
    have hpow_pos : 0 < t ^ (-(a / 2)) := Real.rpow_pos_of_pos ht _
    have hlog_pow : -(a / 2) * Real.log t ≤ t ^ (-(a / 2)) := by
      have h := Real.log_le_sub_one_of_pos hpow_pos
      rw [Real.log_rpow ht] at h
      linarith
    have hdiv : -Real.log t ≤ 2 / a * t ^ (-a / 2) := by
      rw [show -a / 2 = -(a / 2) by ring,
        show -Real.log t = 2 / a * (-(a / 2) * Real.log t) by field_simp [ha.ne']]
      exact mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    linarith

private lemma exists_gamma_half_ratio_bound :
    ∃ C > (0 : ℝ), ∀ z > (0 : ℝ), (2 / z) * Real.Gamma (z / 2) / Real.Gamma z ≤ C / z := by
  have hGamma_cont : ContinuousOn Real.Gamma (Set.Icc (1 : ℝ) 3) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    exact (Real.differentiableAt_Gamma fun m ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨(1 : ℝ), left_mem_Icc.mpr (by norm_num)⟩) hGamma_cont
  have hy₀_pos : 0 < Real.Gamma y₀ :=
    Real.Gamma_pos_of_pos (lt_of_lt_of_le zero_lt_one hy₀_mem.1)
  refine ⟨max (4 / Real.Gamma y₀) 4, lt_max_of_lt_right (by norm_num), fun z (hz : 0 < z) ↦ ?_⟩
  have hG1 : Real.Gamma (z / 2) = Real.Gamma (z / 2 + 1) / (z / 2) := by
    rw [Real.Gamma_add_one (half_pos hz).ne', mul_div_cancel_left₀ _ (half_pos hz).ne']
  have hG2 : Real.Gamma z = Real.Gamma (z + 1) / z := by
    rw [Real.Gamma_add_one hz.ne', mul_div_cancel_left₀ _ hz.ne']
  have hGz1_pos : 0 < Real.Gamma (z + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hquot : (2 / z) * Real.Gamma (z / 2) / Real.Gamma z =
      (4 / z) * (Real.Gamma (z / 2 + 1) / Real.Gamma (z + 1)) := by
    rw [hG1, hG2]
    field_simp [hz.ne', hGz1_pos.ne']
    norm_num
  rw [hquot]
  rcases le_or_gt z 2 with hz2 | hz2
  · have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ 1 - z / 2 by linarith)
      (show 0 ≤ z / 2 by linarith) (by ring : (1 - z / 2) + z / 2 = 1)
    have hcomb : (1 - z / 2) * (1 : ℝ) + (z / 2) * (2 : ℝ) = z / 2 + 1 := by ring
    simp only [smul_eq_mul, hcomb, Real.Gamma_one, Real.Gamma_two] at hconv
    have hnum_le : Real.Gamma (z / 2 + 1) ≤ 1 := by linarith
    have hden_ge : Real.Gamma y₀ ≤ Real.Gamma (z + 1) :=
      hy₀_min ⟨by linarith, by linarith⟩
    have hfrac : Real.Gamma (z / 2 + 1) / Real.Gamma (z + 1) ≤ 1 / Real.Gamma y₀ :=
      div_le_div₀ zero_le_one hnum_le hy₀_pos hden_ge
    calc
      (4 / z) * (Real.Gamma (z / 2 + 1) / Real.Gamma (z + 1))
        ≤ (4 / z) * (1 / Real.Gamma y₀) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (4 / Real.Gamma y₀) / z := by ring
      _ ≤ max (4 / Real.Gamma y₀) 4 / z :=
          div_le_div_of_nonneg_right (le_max_left _ _) hz.le
  · have hmono : Real.Gamma (z / 2 + 1) ≤ Real.Gamma (z + 1) :=
      ProbabilityTheory.gamma_le_gamma_of_one_le (by linarith) (by linarith) (by linarith)
    have hfrac : Real.Gamma (z / 2 + 1) / Real.Gamma (z + 1) ≤ 1 :=
      (div_le_one hGz1_pos).mpr hmono
    calc
      (4 / z) * (Real.Gamma (z / 2 + 1) / Real.Gamma (z + 1))
        ≤ (4 / z) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 4 / z := mul_one _
      _ ≤ max (4 / Real.Gamma y₀) 4 / z :=
          div_le_div_of_nonneg_right (le_max_right _ _) hz.le

private lemma integral_abs_mul_gammaCondHDensity_le {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {w : ℝ} (hw : 0 < w) :
    (∫ h : ℝ, |h| * gammaCondHDensity x w h) ≤
      (Real.Gamma ((n : ℝ) * w) / (gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w)) *
        ((2 / ((n : ℝ) * w)) * Real.Gamma (((n : ℝ) * w) / 2) / Real.Gamma ((n : ℝ) * w) +
          (n : ℝ) * w + gammaMeanMajorant n (∑ i, x i) w) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) hne
  let z : ℝ := (n : ℝ) * w
  let a₀ : ℝ := gammaBaseRate w * ∑ i, x i
  have hz : 0 < z := mul_pos (Nat.cast_pos.mpr hn) hw
  have ha₀ : 0 < a₀ := mul_pos (gammaBaseRate_pos w) hsum_pos
  have hG_pos : 0 < Real.Gamma z := Real.Gamma_pos_of_pos hz
  have ha_pow_pos : 0 < a₀ ^ z := Real.rpow_pos_of_pos ha₀ z
  -- Rewrite LHS via u = exp (-h)
  have hlhs : (∫ h : ℝ, |h| * gammaCondHDensity x w h) =
      ∫ u in Set.Ioi (0 : ℝ), |Real.log u| * u ^ (z - 1) * Real.exp (-(a₀ * u)) := by
    rw [← setIntegral_univ]
    have himg : (fun t : ℝ ↦ -Real.log t) '' Set.Ioi (0 : ℝ) = Set.univ := by
      ext h; simp only [mem_image, mem_Ioi, mem_univ, iff_true]
      exact ⟨Real.exp (-h), Real.exp_pos _, by simp⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ -Real.log t)
      measurableSet_Ioi
      (fun u (hu : u ∈ Set.Ioi (0 : ℝ)) ↦ ((Real.hasDerivAt_log hu.ne').neg).hasDerivWithinAt)
      (fun u hu v hv huv ↦ Real.log_injOn_pos hu hv (neg_inj.mp huv))]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hexp : Real.exp (-z * (-Real.log u)) = u ^ z := by
      rw [show -z * (-Real.log u) = Real.log u * z by ring, Real.rpow_def_of_pos hu]
    have hrate : InformationTheory.gammaRateOfEntropy w (-Real.log u) = gammaBaseRate w * u := by
      rw [gammaRateOfEntropy_eq_gammaBaseRate_mul_exp_neg, neg_neg, Real.exp_log hu]
    have hpow : u⁻¹ * u ^ z = u ^ (z - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hu, show -1 + z = z - 1 by ring]
    have heq_z : -(n : ℝ) * w * (-Real.log u) = -z * (-Real.log u) := by
      change -(n : ℝ) * w * (-Real.log u) = -((n : ℝ) * w) * (-Real.log u); ring_nf
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hu), abs_neg, gammaCondHDensity_def,
      sub_eq_add_neg, Real.exp_add, heq_z, hexp, hrate]
    calc
      u⁻¹ * (|Real.log u| * (u ^ z * Real.exp (-(gammaBaseRate w * u * ∑ i, x i))))
        = |Real.log u| * (u⁻¹ * u ^ z) * Real.exp (-(a₀ * u)) := by dsimp [a₀]; ring_nf
      _ = |Real.log u| * u ^ (z - 1) * Real.exp (-(a₀ * u)) := by rw [hpow]
  -- Pointwise domination on (0, ∞)
  let f1 : ℝ → ℝ := fun u ↦ (2 / z * a₀ ^ (-z / 2)) * (u ^ (z / 2 - 1) * Real.exp (-(a₀ * u)))
  let f2 : ℝ → ℝ := fun u ↦ a₀ * (u ^ ((z + 1) - 1) * Real.exp (-(a₀ * u)))
  let f3 : ℝ → ℝ := fun u ↦ |Real.log a₀| * (u ^ (z - 1) * Real.exp (-(a₀ * u)))
  have hf1 : IntegrableOn f1 (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos hz) ha₀).const_mul _
  have hf2 : IntegrableOn f2 (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < z + 1) ha₀).const_mul _
  have hf3 : IntegrableOn f3 (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hz ha₀).const_mul _
  have hdom : ∀ u ∈ Set.Ioi (0 : ℝ),
      |Real.log u| * u ^ (z - 1) * Real.exp (-(a₀ * u)) ≤ f1 u + f2 u + f3 u := by
    intro u (hu : 0 < u)
    have hlog_split : |Real.log u| ≤ |Real.log (a₀ * u)| + |Real.log a₀| := by
      have heq : Real.log u = Real.log (a₀ * u) - Real.log a₀ := by
        rw [Real.log_mul ha₀.ne' hu.ne']; ring
      rw [heq]; exact abs_sub _ _
    have hlog_au := abs_log_le_two_div_mul_rpow_add_self hz (mul_pos ha₀ hu)
    rw [Real.mul_rpow ha₀.le hu.le] at hlog_au
    have hpow1 : (a₀ * u) ^ (-z / 2) = a₀ ^ (-z / 2) * u ^ (-z / 2) :=
      Real.mul_rpow ha₀.le hu.le
    rw [Real.mul_rpow ha₀.le hu.le] at hpow1
    have hup1 : u ^ (-z / 2) * u ^ (z - 1) = u ^ (z / 2 - 1) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    have hup2 : u * u ^ (z - 1) = u ^ ((z + 1) - 1) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu]; congr 1; ring
    have hfac : 0 ≤ u ^ (z - 1) * Real.exp (-(a₀ * u)) :=
      mul_nonneg (Real.rpow_pos_of_pos hu _).le (Real.exp_pos _).le
    calc
      |Real.log u| * u ^ (z - 1) * Real.exp (-(a₀ * u))
        = |Real.log u| * (u ^ (z - 1) * Real.exp (-(a₀ * u))) := by ring
      _ ≤ (2 / z * (a₀ ^ (-z / 2) * u ^ (-z / 2)) + a₀ * u + |Real.log a₀|) *
            (u ^ (z - 1) * Real.exp (-(a₀ * u))) := by
          gcongr; linarith
      _ = 2 / z * a₀ ^ (-z / 2) * ((u ^ (-z / 2) * u ^ (z - 1)) * Real.exp (-(a₀ * u))) +
            a₀ * ((u * u ^ (z - 1)) * Real.exp (-(a₀ * u))) +
            |Real.log a₀| * (u ^ (z - 1) * Real.exp (-(a₀ * u))) := by ring
      _ = f1 u + f2 u + f3 u := by dsimp [f1, f2, f3]; rw [hup1, hup2]
  have hint_lhs : IntegrableOn
      (fun u ↦ |Real.log u| * u ^ (z - 1) * Real.exp (-(a₀ * u))) (Set.Ioi 0) := by
    refine ((hf1.add hf2).add hf3).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
      (Real.rpow_pos_of_pos hu _).le) (Real.exp_pos _).le)]
    exact hdom u hu
  have hint_le : (∫ u in Set.Ioi (0 : ℝ), |Real.log u| * u ^ (z - 1) * Real.exp (-(a₀ * u))) ≤
      (∫ u in Set.Ioi (0 : ℝ), f1 u) + (∫ u in Set.Ioi (0 : ℝ), f2 u) +
        (∫ u in Set.Ioi (0 : ℝ), f3 u) := by
    have hm := setIntegral_mono_on hint_lhs ((hf1.add hf2).add hf3) measurableSet_Ioi hdom
    change (∫ u in Set.Ioi (0 : ℝ), |Real.log u| * u ^ (z - 1) * Real.exp (-(a₀ * u))) ≤
      ∫ u in Set.Ioi (0 : ℝ), ((f1 + f2) u + f3 u) at hm
    rw [integral_add (hf1.add hf2) hf3] at hm
    simp only [Pi.add_apply] at hm
    rwa [integral_add hf1 hf2] at hm
  have hv1 : (∫ u in Set.Ioi (0 : ℝ), f1 u) =
      (Real.Gamma z / a₀ ^ z) * ((2 / z) * Real.Gamma (z / 2) / Real.Gamma z) := by
    dsimp [f1]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hz) ha₀,
      one_div, Real.inv_rpow ha₀.le]
    have hap : a₀ ^ (-z / 2) * (a₀ ^ (z / 2))⁻¹ = (a₀ ^ z)⁻¹ := by
      rw [← Real.rpow_neg ha₀.le, ← Real.rpow_add ha₀, ← Real.rpow_neg ha₀.le]; congr 1; ring
    have hmul : 2 / z * a₀ ^ (-z / 2) * ((a₀ ^ (z / 2))⁻¹ * Real.Gamma (z / 2)) =
        2 / z * (a₀ ^ (-z / 2) * (a₀ ^ (z / 2))⁻¹) * Real.Gamma (z / 2) := by ring
    rw [hmul, hap]; field_simp [hG_pos.ne', ha_pow_pos.ne']
  have hv2 : (∫ u in Set.Ioi (0 : ℝ), f2 u) = (Real.Gamma z / a₀ ^ z) * z := by
    dsimp [f2]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < z + 1) ha₀,
      one_div, Real.inv_rpow ha₀.le, Real.Gamma_add_one hz.ne',
      Real.rpow_add_one ha₀.ne', mul_inv]
    field_simp [ha₀.ne', ha_pow_pos.ne']
  have hv3 : (∫ u in Set.Ioi (0 : ℝ), f3 u) = (Real.Gamma z / a₀ ^ z) * |Real.log a₀| := by
    dsimp [f3]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hz ha₀,
      one_div, Real.inv_rpow ha₀.le]
    ring
  have hloga : |Real.log a₀| ≤ gammaMeanMajorant n (∑ i, x i) w := by
    dsimp [a₀]
    rw [Real.log_mul (gammaBaseRate_pos w).ne' hsum_pos.ne', log_gammaBaseRate,
      gammaMeanMajorant_def]
    have h3 : |(1 - w) * Real.digamma w| ≤ (1 + w) * |Real.digamma w| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      linarith [abs_sub (1 : ℝ) w, abs_one (α := ℝ), abs_of_pos hw]
    have h4 := abs_add_le
      (w + Real.log (Real.Gamma w) + (1 - w) * Real.digamma w) (Real.log (∑ i, x i))
    have h5 := abs_add_le (w + Real.log (Real.Gamma w)) ((1 - w) * Real.digamma w)
    have h6 := abs_add_le w (Real.log (Real.Gamma w))
    rw [abs_of_pos hw] at h6
    linarith [abs_nonneg (Real.digamma ((n : ℝ) * w))]
  rw [hlhs]
  rw [hv1, hv2, hv3] at hint_le
  have hpref : 0 ≤ Real.Gamma z / a₀ ^ z := div_nonneg hG_pos.le ha_pow_pos.le
  nlinarith

private lemma integrable_snd_mul_jointPosteriorKernel_of_integrableOn {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior : ∀ w > 0, 0 < priorWH w) (hprior_cont : ContinuousOn priorWH (Set.Ioi 0))
    (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {C : ℝ}
    (hmaj : IntegrableOn
      (fun w : ℝ ↦ (C / ((n : ℝ) * w) + (n : ℝ) * w + gammaMeanMajorant n (∑ i, x i) w) *
        marginalWKernel priorWH x w) (Set.Ioi 0))
    (hC_bound : ∀ z > (0 : ℝ), (2 / z) * Real.Gamma (z / 2) / Real.Gamma z ≤ C / z) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 * jointPosteriorKernel priorWH x p) volume := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) hne
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.2 * jointPosteriorKernel priorWH x p) :=
    measurable_snd.mul (jointPosteriorKernel_measurable_of_continuousOn hprior_cont hx)
  rw [Measure.volume_eq_prod, integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun w ↦ ?_, ?_⟩
  · by_cases hw : 0 < w
    · have hcongr : (fun h : ℝ ↦ h * jointPosteriorKernel priorWH x (w, h)) =
          fun h : ℝ ↦
            (marginalWKernel priorWH x w *
                ((gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) / Real.Gamma ((n : ℝ) * w))) *
              (h * gammaCondHDensity x w h) :=
        funext fun h ↦ by
          rw [jointPosteriorKernel_eq_mul_gammaCondHDensity priorWH hn hx hw h]; ring
      rw [hcongr]
      exact (integrable_id_mul_gammaCondHDensity hn hx hw).const_mul _
    · have hzero : (fun h : ℝ ↦ h * jointPosteriorKernel priorWH x (w, h)) = fun _ ↦ 0 :=
        funext fun h ↦ by simp [jointPosteriorKernel_def, hw]
      rw [hzero]
      exact integrable_zero ℝ ℝ volume
  · let M : ℝ → ℝ := Set.indicator (Set.Ioi 0)
      fun w ↦ (C / ((n : ℝ) * w) + (n : ℝ) * w + gammaMeanMajorant n (∑ i, x i) w) *
        marginalWKernel priorWH x w
    have hM_int : Integrable M volume := (integrable_indicator_iff measurableSet_Ioi).mpr hmaj
    have hm_int : StronglyMeasurable fun w : ℝ ↦
        ∫ h : ℝ, ‖h * jointPosteriorKernel priorWH x (w, h)‖ :=
      (hmeas.norm.stronglyMeasurable.integral_prod_right)
    refine hM_int.mono' hm_int.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hw : 0 < w
    · dsimp only [M]
      rw [Set.indicator_of_mem hw]
      have hnw_pos : 0 < (n : ℝ) * w := mul_pos (Nat.cast_pos.mpr hn) hw
      have ha₀_pos : 0 < gammaBaseRate w * ∑ i, x i := mul_pos (gammaBaseRate_pos w) hsum_pos
      have hG_ne : Real.Gamma ((n : ℝ) * w) ≠ 0 := (Real.Gamma_pos_of_pos hnw_pos).ne'
      have ha_ne : (gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) ≠ 0 :=
        (Real.rpow_pos_of_pos ha₀_pos _).ne'
      have hpref_nn : 0 ≤ marginalWKernel priorWH x w *
          ((gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) / Real.Gamma ((n : ℝ) * w)) :=
        mul_nonneg (marginalWKernel_pos hprior hn hx hw).le
          (div_nonneg (Real.rpow_pos_of_pos ha₀_pos _).le (Real.Gamma_pos_of_pos hnw_pos).le)
      have hcongr : (fun h : ℝ ↦ ‖h * jointPosteriorKernel priorWH x (w, h)‖) =
          fun h : ℝ ↦
            (marginalWKernel priorWH x w *
                ((gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) / Real.Gamma ((n : ℝ) * w))) *
              (|h| * gammaCondHDensity x w h) :=
        funext fun h ↦ by
          rw [jointPosteriorKernel_eq_mul_gammaCondHDensity priorWH hn hx hw h, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_of_nonneg hpref_nn, abs_of_pos (gammaCondHDensity_pos x w h)]
          ring
      rw [hcongr, integral_const_mul]
      have hb1 := integral_abs_mul_gammaCondHDensity_le hn hx hw
      have hb2 := hC_bound ((n : ℝ) * w) hnw_pos
      have hcancel : marginalWKernel priorWH x w *
          ((gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) / Real.Gamma ((n : ℝ) * w)) *
          (Real.Gamma ((n : ℝ) * w) / (gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w)) =
          marginalWKernel priorWH x w := by
        field_simp [hG_ne, ha_ne]
      have hmul1 := mul_le_mul_of_nonneg_left hb1 hpref_nn
      rw [← mul_assoc, hcancel] at hmul1
      have hmul2 := mul_le_mul_of_nonneg_right (by linarith :
        (2 / ((n : ℝ) * w)) * Real.Gamma (((n : ℝ) * w) / 2) / Real.Gamma ((n : ℝ) * w) +
          (n : ℝ) * w + gammaMeanMajorant n (∑ i, x i) w ≤
        C / ((n : ℝ) * w) + (n : ℝ) * w + gammaMeanMajorant n (∑ i, x i) w)
        (marginalWKernel_pos hprior hn hx hw).le
      rw [mul_comm] at hmul2
      exact hmul1.trans hmul2
    · dsimp only [M]
      rw [Set.indicator_of_notMem hw]
      have hzero : (fun h : ℝ ↦ ‖h * jointPosteriorKernel priorWH x (w, h)‖) = fun _ ↦ 0 :=
        funext fun h ↦ by simp [jointPosteriorKernel_def, hw]
      rw [hzero, integral_zero]

private lemma tendsto_mul_digamma_sub_log_nhdsGT_zero {n : ℕ} (hn : 2 ≤ n) (S : ℝ) (hS : 0 < S) :
    Filter.Tendsto
      (fun w : ℝ ↦ w * (Real.digamma ((n : ℝ) * w) - Real.log (gammaBaseRate w * S)))
      (𝓝[>] 0) (𝓝 (1 - 1 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : Tendsto (fun w : ℝ ↦ (1 / (n : ℝ)) * (((n : ℝ) * w) * Real.digamma ((n : ℝ) * w)))
      (𝓝[>] 0) (𝓝 (-(1 / (n : ℝ)))) := by
    have hw_nhds : Tendsto (fun w : ℝ ↦ (n : ℝ) * w) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun w : ℝ ↦ w) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.const_mul (n : ℝ)
    have hmul : Tendsto (fun w : ℝ ↦ (n : ℝ) * w) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_nhds
        (eventually_mem_nhdsWithin.mono fun _ hw ↦ mul_pos hn_pos hw)
    have hcomp := tendsto_neg_mul_digamma_nhdsGT_zero.comp hmul
    have hneg : Tendsto (fun w : ℝ ↦ -(-((n : ℝ) * w) * Real.digamma ((n : ℝ) * w)))
        (𝓝[>] 0) (𝓝 (-1)) := hcomp.neg
    simpa [Function.comp_def, div_eq_mul_inv] using hneg.const_mul (1 / (n : ℝ))
  have h2 : Tendsto (fun w : ℝ ↦ w ^ 2 + w * Real.log (Real.Gamma w) +
      (1 - w) * (w * Real.digamma w) + w * Real.log S) (𝓝[>] 0) (𝓝 (-1)) := by
    have hw0 : Tendsto (fun w : ℝ ↦ w) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hsq : Tendsto (fun w : ℝ ↦ w ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using hw0.pow 2
    have h1w : Tendsto (fun w : ℝ ↦ 1 - w) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hw0
    have hwd : Tendsto (fun w : ℝ ↦ w * Real.digamma w) (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using tendsto_neg_mul_digamma_nhdsGT_zero.neg
    have hls : Tendsto (fun w : ℝ ↦ w * Real.log S) (𝓝[>] 0) (𝓝 0) := by
      simpa using hw0.mul_const (Real.log S)
    simpa using ((hsq.add tendsto_mul_log_Gamma_nhdsGT_zero).add (h1w.mul hwd)).add hls
  have hsub := h1.sub h2
  rw [show -(1 / (n : ℝ)) - -1 = 1 - 1 / (n : ℝ) by ring] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  rw [Real.log_mul (gammaBaseRate_pos w).ne' hS.ne', log_gammaBaseRate]
  field_simp [hn_pos.ne']

private lemma not_integrable_snd_mul_jointPosteriorKernel_of_not_integrableOn {n : ℕ}
    {priorWH : ℝ → ℝ} (hprior : ∀ w > 0, 0 < priorWH w)
    (hprior_cont : ContinuousOn priorWH (Set.Ioi 0)) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hnot_int : ¬ IntegrableOn (fun w : ℝ ↦ w⁻¹ * marginalWKernel priorWH x w) (Set.Ioo 0 1)) :
    ¬ Integrable (fun p : ℝ × ℝ ↦ p.2 * jointPosteriorKernel priorWH x p) volume := by
  intro hint2d
  have hn1 : 1 ≤ n := by omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn1)
  have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx i) hne
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlim_pos : (1 : ℝ) / 4 < 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn_ge2
    linarith
  have hev := (tendsto_mul_digamma_sub_log_nhdsGT_zero hn (∑ i, x i) hsum_pos).eventually
    (Ioi_mem_nhds hlim_pos)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨s, hs_sub, hs_open, h0_mem⟩ := eventually_nhds_iff.mp hev
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hs_open 0 h0_mem
  let δ : ℝ := min (r / 2) (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  rw [Measure.volume_eq_prod] at hint2d
  have hint_norm : Integrable (fun w : ℝ ↦ ∫ h : ℝ, ‖h * jointPosteriorKernel priorWH x (w, h)‖)
      volume :=
    hint2d.norm.integral_prod_left
  have hint_Ioo_δ : IntegrableOn (fun w : ℝ ↦ w⁻¹ * marginalWKernel priorWH x w) (Set.Ioo 0 δ) := by
    refine (hint_norm.integrableOn (s := Set.Ioo 0 δ)).const_mul (4 : ℝ) |>.mono'
      (((continuousOn_inv₀.mono fun _ (hw : _ ∈ Set.Ioo 0 δ) ↦ ne_of_gt hw.1).mul
        ((continuousOn_marginalWKernel hprior_cont hn1 hx).mono
          fun _ (hw : _ ∈ Set.Ioo 0 δ) ↦ hw.1)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w (hw : w ∈ Set.Ioo 0 δ)
    have hdist : dist w 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hw.1]
      exact lt_of_lt_of_le (lt_of_lt_of_le hw.2 (min_le_left _ _)) (half_lt_self hr_pos).le
    have hgt : 1 / 4 < w * (Real.digamma ((n : ℝ) * w) - Real.log (gammaBaseRate w * ∑ i, x i)) :=
      hs_sub w (hr_ball hdist) hw.1
    have hinner : (∫ h : ℝ, h * jointPosteriorKernel priorWH x (w, h)) =
        -(marginalWKernel priorWH x w *
          (Real.digamma ((n : ℝ) * w) - Real.log (gammaBaseRate w * ∑ i, x i))) := by
      have hcongr : (fun h : ℝ ↦ h * jointPosteriorKernel priorWH x (w, h)) =
          fun h : ℝ ↦
            (marginalWKernel priorWH x w *
                ((gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) / Real.Gamma ((n : ℝ) * w))) *
              (h * gammaCondHDensity x w h) :=
        funext fun h ↦ by
          rw [jointPosteriorKernel_eq_mul_gammaCondHDensity priorWH hn1 hx hw.1 h]; ring
      have hnw_pos : 0 < (n : ℝ) * w := mul_pos (Nat.cast_pos.mpr hn1) hw.1
      have ha₀_pos : 0 < gammaBaseRate w * ∑ i, x i := mul_pos (gammaBaseRate_pos w) hsum_pos
      have hG_ne : Real.Gamma ((n : ℝ) * w) ≠ 0 := (Real.Gamma_pos_of_pos hnw_pos).ne'
      have ha_ne : (gammaBaseRate w * ∑ i, x i) ^ ((n : ℝ) * w) ≠ 0 :=
        (Real.rpow_pos_of_pos ha₀_pos _).ne'
      rw [hcongr, integral_const_mul, integral_id_mul_gammaCondHDensity hn1 hx hw.1]
      field_simp [hG_ne, ha_ne]
    have habs_le : marginalWKernel priorWH x w *
        (Real.digamma ((n : ℝ) * w) - Real.log (gammaBaseRate w * ∑ i, x i)) ≤
        ∫ h : ℝ, ‖h * jointPosteriorKernel priorWH x (w, h)‖ := by
      have hle := norm_integral_le_integral_norm (μ := volume)
        (fun h : ℝ ↦ h * jointPosteriorKernel priorWH x (w, h))
      rwa [hinner, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (marginalWKernel_pos hprior hn1 hx hw.1).le
          (by nlinarith [hw.1]))] at hle
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hw.1.le)
      (marginalWKernel_pos hprior hn1 hx hw.1).le)]
    have hm_nn : 0 ≤ marginalWKernel priorWH x w := (marginalWKernel_pos hprior hn1 hx hw.1).le
    have hmul := mul_le_mul_of_nonneg_left hgt.le (inv_nonneg.mpr hw.1.le)
    rw [← mul_assoc, inv_mul_cancel₀ hw.1.ne', one_mul] at hmul
    nlinarith
  have hint_Icc : IntegrableOn (fun w : ℝ ↦ w⁻¹ * marginalWKernel priorWH x w) (Set.Icc δ 1) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact (continuousOn_inv₀.mono fun _ (hw : _ ∈ Set.Icc δ 1) ↦
        (lt_of_lt_of_le hδ_pos hw.1).ne').mul
      ((continuousOn_marginalWKernel hprior_cont hn1 hx).mono
        fun _ (hw : _ ∈ Set.Icc δ 1) ↦ lt_of_lt_of_le hδ_pos hw.1)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 δ ∪ Set.Icc δ 1 := by
    intro w hw
    rcases lt_or_ge w δ with hlt | hge
    · exact Or.inl ⟨hw.1, hlt⟩
    · exact Or.inr ⟨hge, hw.2.le⟩
  exact hnot_int ((hint_Ioo_δ.union hint_Icc).mono_set hsub)

/-! ### 4. General 1D Marginal Integrability and Endpoint Divergence Helpers -/

private lemma integrableOn_Ioo_rpow_of_gt {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun w : ℝ ↦ w ^ α) (Set.Ioo (0 : ℝ) 1) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hα

private lemma not_integrableOn_Ioo_rpow_of_le {α : ℝ} (hα : α ≤ -1) :
    ¬ IntegrableOn (fun w : ℝ ↦ w ^ α) (Set.Ioo (0 : ℝ) 1) := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  linarith

private lemma integrableOn_marginalWKernel_Ioi_of_asymptoticProp {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior : ∀ w > 0, 0 < priorWH w) (hprior_cont : ContinuousOn priorWH (Set.Ioi 0))
    (hn : 2 ≤ n) {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j)
    {p₀ p₁ : ℝ} (hp₀_gt : -1 < p₀ + ((n : ℝ) - 1))
    (hasymp0 : AsymptoticPropAt (Set.Ioi 0) 0 priorWH (fun w ↦ w ^ p₀))
    (hasymp_top : AsymptoticPropAt (Set.Ioi 0) ⊤ priorWH (fun w ↦ w ^ p₁)) :
    IntegrableOn (marginalWKernel priorWH x) (Set.Ioi 0) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hq_pos : 0 < gammaSampleLogGap x := gammaSampleLogGap_pos hx_pos hx_distinct
  -- Near 0⁺: marginalWKernel ∝ w^(p₀ + (n - 1))
  have hasymp_zero_ker : AsymptoticPropAt (Set.Ioi 0) 0 (marginalWKernel priorWH x)
      (fun w ↦ w ^ (p₀ + ((n : ℝ) - 1))) := by
    have hprod := (hasymp0.mul (asymptoticPropAt_prod_rpow_div_sum_rpow_zero hn1 hx_pos)).mul
      (asymptoticPropAt_gamma_mul_div_pow_zero hn1)
    obtain ⟨_, _, c, hc, hlim⟩ := (asymptoticPropAt_iff.mp hprod)
    rw [asymptoticPropAt_iff]
    refine ⟨fun _ hw ↦ marginalWKernel_pos hprior hn1 hx_pos hw,
      fun _ hw ↦ Real.rpow_pos_of_pos hw _, c, hc, hlim.congr' ?_⟩
    filter_upwards [erealPuncturedFilter_Ioi_zero ▸ self_mem_nhdsWithin] with w (hw : 0 < w)
    have hpow : w ^ p₀ * 1 * w ^ ((n : ℝ) - 1) = w ^ (p₀ + ((n : ℝ) - 1)) := by
      rw [mul_one, ← Real.rpow_add hw]
    rw [marginalWKernel_def, hpow]
  have hint_01 : IntegrableOn (marginalWKernel priorWH x) (Set.Ioo 0 1) :=
    (integrableOn_Ioo_zero_one_iff_of_asymptoticPropAt
      (continuousOn_marginalWKernel hprior_cont hn1 hx_pos)
      (ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hw ↦ Or.inl (ne_of_gt hw))
      hasymp_zero_ker).mpr (integrableOn_Ioo_rpow_of_gt hp₀_gt)
  have hint_12 : IntegrableOn (marginalWKernel priorWH x) (Set.Icc (1 : ℝ) 2) :=
    ContinuousOn.integrableOn_Icc ((continuousOn_marginalWKernel hprior_cont hn1 hx_pos).mono
      fun _ hw ↦ lt_of_lt_of_le zero_lt_one hw.1)
  -- Near +∞: marginalWKernel ∝ w^(p₁ + (n - 1)/2) * exp (-n q w)
  have hasymp_top_ker : AsymptoticPropAt (Set.Ioi 0) ⊤ (marginalWKernel priorWH x)
      (fun w ↦ w ^ (p₁ + ((n : ℝ) - 1) / 2) * Real.exp (-(n : ℝ) * gammaSampleLogGap x * w)) := by
    have hprod := hasymp_top.mul (asymptoticPropAt_gamma_mul_div_pow_top hn1)
    obtain ⟨_, _, c, hc, hlim⟩ := (asymptoticPropAt_iff.mp hprod)
    rw [asymptoticPropAt_iff]
    refine ⟨fun _ hw ↦ marginalWKernel_pos hprior hn1 hx_pos hw,
      fun _ hw ↦ mul_pos (Real.rpow_pos_of_pos hw _) (Real.exp_pos _), c, hc, hlim.congr' ?_⟩
    rw [erealPuncturedFilter_Ioi_top] at hlim ⊢
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w (hw : 0 < w)
    have hfac := prod_rpow_div_sum_rpow_eq hn1 hx_pos w
    have hcancel : (n : ℝ) ^ (-(n : ℝ) * w) * (n : ℝ) ^ ((n : ℝ) * w) = 1 := by
      rw [← Real.rpow_add hn_pos, show -(n : ℝ) * w + (n : ℝ) * w = 0 by ring, Real.rpow_zero]
    have hpow : w ^ p₁ * w ^ (((n : ℝ) - 1) / 2) = w ^ (p₁ + ((n : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hw]
    have hnum : marginalWKernel priorWH x w =
        (priorWH w * (Real.Gamma ((n : ℝ) * w) / Real.Gamma w ^ n)) *
          (Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w)) := by
      rw [marginalWKernel_def, hfac]; ring
    have hden : w ^ (p₁ + ((n : ℝ) - 1) / 2) * Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) =
        (w ^ p₁ * ((n : ℝ) ^ ((n : ℝ) * w) * w ^ (((n : ℝ) - 1) / 2))) *
          (Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w)) := by
      rw [← hpow]
      have h1 : w ^ p₁ * w ^ (((n : ℝ) - 1) / 2) * Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) =
          w ^ p₁ * w ^ (((n : ℝ) - 1) / 2) * Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * 1 :=
        (mul_one _).symm
      rw [h1, ← hcancel]; ring
    have hne_rhs : Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w) ≠ 0 :=
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn_pos _)).ne'
    rw [hnum, hden, mul_div_mul_right _ _ hne_rhs]
  have hint_top_rhs : IntegrableOn
      (fun w ↦ w ^ (p₁ + ((n : ℝ) - 1) / 2) * Real.exp (-(n : ℝ) * gammaSampleLogGap x * w))
      (Set.Ioi 1) := by
    refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := p₁ + ((n : ℝ) - 1) / 2 + 1)
      (mul_pos hn_pos hq_pos) zero_lt_one).congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
    dsimp only; congr 1
    · congr 1; ring
    · congr 1; ring
  have hint_1top : IntegrableOn (marginalWKernel priorWH x) (Set.Ioi 1) :=
    (integrableOn_Ioi_one_iff_of_asymptoticPropAt
      (continuousOn_marginalWKernel hprior_cont hn1 hx_pos)
      ((ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hw ↦ Or.inl (ne_of_gt hw)).mul
        (Real.continuous_exp.continuousOn.comp
          (continuousOn_const.mul continuousOn_id) fun _ _ ↦ mem_univ _))
      hasymp_top_ker).mpr hint_top_rhs
  have hunion : Set.Ioi (0 : ℝ) ⊆ Set.Ioo 0 1 ∪ (Set.Icc 1 2 ∪ Set.Ioi 1) := by
    intro w (hw : 0 < w)
    rcases lt_trichotomy w 1 with hlt | rfl | hgt
    · exact Or.inl ⟨hw, hlt⟩
    · exact Or.inr (Or.inl ⟨le_rfl, by norm_num⟩)
    · exact Or.inr (Or.inr hgt)
  exact (hint_01.union (hint_12.union hint_1top)).mono_set hunion

private lemma integrableOn_entropyMajorant_Ioi_of_asymptoticProp {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior : ∀ w > 0, 0 < priorWH w) (hprior_cont : ContinuousOn priorWH (Set.Ioi 0))
    (hn : 2 ≤ n) {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j)
    {C : ℝ} (hC : 0 < C) {p₀ p₁ : ℝ} (hp₀_gt : -1 < p₀ + ((n : ℝ) - 2))
    (hasymp0 : AsymptoticPropAt (Set.Ioi 0) 0 priorWH (fun w ↦ w ^ p₀))
    (hasymp_top : AsymptoticPropAt (Set.Ioi 0) ⊤ priorWH (fun w ↦ w ^ p₁)) :
    IntegrableOn
      (fun w : ℝ ↦ (C / ((n : ℝ) * w) + (n : ℝ) * w + gammaMeanMajorant n (∑ i, x i) w) *
        marginalWKernel priorWH x w) (Set.Ioi 0) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hq_pos : 0 < gammaSampleLogGap x := gammaSampleLogGap_pos hx_pos hx_distinct
  let maj : ℝ → ℝ := fun w ↦ C / ((n : ℝ) * w) + (n : ℝ) * w + gammaMeanMajorant n (∑ i, x i) w
  have hmaj_cont : ContinuousOn maj (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun w : ℝ ↦ C / ((n : ℝ) * w)) (Set.Ioi 0) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun _ (hw : 0 < _) ↦ (mul_pos hn_pos hw).ne'
    exact (h1.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_gammaMeanMajorant n (∑ i, x i))
  -- Near 0⁺: maj w * marginalWKernel ∝ w^(p₀ + (n - 2))
  have hasymp_maj0 : AsymptoticPropAt (Set.Ioi 0) 0 maj (fun w ↦ w⁻¹) := by
    have h1 : AsymptoticPropAt (Set.Ioi 0) 0 (fun w : ℝ ↦ C / ((n : ℝ) * w)) (fun w ↦ w⁻¹) :=
      asymptoticPropAt_Ioi_zero_of_tendsto
        (fun _ (hw : 0 < _) ↦ div_pos hC (mul_pos hn_pos hw))
        (fun _ hw ↦ inv_pos.mpr hw) (div_pos hC hn_pos)
        (tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
          field_simp [hn_pos.ne', hw.ne']))
    obtain ⟨_, _, c₁, hc₁, hlim1⟩ := asymptoticPropAt_iff.mp h1
    obtain ⟨_, _, c₂, hc₂, hlim2⟩ :=
      asymptoticPropAt_iff.mp (asymptoticPropAt_gammaMeanMajorant_zero hn1 (∑ i, x i))
    rw [erealPuncturedFilter_Ioi_zero] at hlim1 hlim2
    have hlin : Tendsto (fun w : ℝ ↦ ((n : ℝ) * w) / w⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have hw0 : Tendsto (fun w : ℝ ↦ w) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hsq : Tendsto (fun w : ℝ ↦ (n : ℝ) * (w * w)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((hw0.mul hw0).const_mul (n : ℝ))
      exact hsq.congr fun w ↦ by rw [div_inv_eq_mul]; ring
    refine asymptoticPropAt_Ioi_zero_of_tendsto
      (fun _ (hw : 0 < _) ↦ add_pos (add_pos (div_pos hC (mul_pos hn_pos hw))
        (mul_pos hn_pos hw)) (gammaMeanMajorant_pos hw))
      (fun _ hw ↦ inv_pos.mpr hw) (by linarith : 0 < c₁ + 0 + c₂) ?_
    refine ((hlim1.add hlin).add hlim2).congr fun w ↦ ?_
    dsimp [maj]; ring
  have hint_01 : IntegrableOn (fun w ↦ maj w * marginalWKernel priorWH x w) (Set.Ioo 0 1) := by
    have hasymp_prod : AsymptoticPropAt (Set.Ioi 0) 0
        (fun w ↦ maj w * marginalWKernel priorWH x w) (fun w ↦ w ^ (p₀ + ((n : ℝ) - 2))) := by
      have hprod := hasymp_maj0.mul ((hasymp0.mul
        (asymptoticPropAt_prod_rpow_div_sum_rpow_zero hn1 hx_pos)).mul
        (asymptoticPropAt_gamma_mul_div_pow_zero hn1))
      obtain ⟨_, _, c, hc, hlim⟩ := asymptoticPropAt_iff.mp hprod
      rw [asymptoticPropAt_iff]
      refine ⟨fun _ hw ↦ mul_pos
          (add_pos (add_pos (div_pos hC (mul_pos hn_pos hw)) (mul_pos hn_pos hw))
            (gammaMeanMajorant_pos hw))
          (marginalWKernel_pos hprior hn1 hx_pos hw),
        fun _ hw ↦ Real.rpow_pos_of_pos hw _, c, hc, hlim.congr' ?_⟩
      filter_upwards [erealPuncturedFilter_Ioi_zero ▸ self_mem_nhdsWithin] with w (hw : 0 < w)
      have hpow : w⁻¹ * (w ^ p₀ * 1 * w ^ ((n : ℝ) - 1)) = w ^ (p₀ + ((n : ℝ) - 2)) := by
        rw [mul_one, ← Real.rpow_neg_one, ← Real.rpow_add hw, ← Real.rpow_add hw]
        congr 1; ring
      rw [marginalWKernel_def, hpow]
    exact (integrableOn_Ioo_zero_one_iff_of_asymptoticPropAt
      (hmaj_cont.mul (continuousOn_marginalWKernel hprior_cont hn1 hx_pos))
      (ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hw ↦ Or.inl (ne_of_gt hw))
      hasymp_prod).mpr (integrableOn_Ioo_rpow_of_gt hp₀_gt)
  have hint_12 : IntegrableOn (fun w ↦ maj w * marginalWKernel priorWH x w) (Set.Icc (1 : ℝ) 2) :=
    ContinuousOn.integrableOn_Icc
      ((hmaj_cont.mul (continuousOn_marginalWKernel hprior_cont hn1 hx_pos)).mono
        fun _ hw ↦ lt_of_lt_of_le zero_lt_one hw.1)
  -- Near +∞: maj w * marginalWKernel ∝ w^(p₁ + (n - 1)/2 + 1) * (|log w| + 1) * exp (-n q w)
  have hasymp_maj_top : AsymptoticPropAt (Set.Ioi 0) ⊤ maj
      (fun w ↦ w * (|Real.log w| + 1)) := by
    obtain ⟨_, _, c₂, hc₂, hlim2⟩ :=
      asymptoticPropAt_iff.mp (asymptoticPropAt_gammaMeanMajorant_abs_log_top hn1 (∑ i, x i))
    rw [erealPuncturedFilter_Ioi_top] at hlim2
    have h1 : Tendsto (fun w : ℝ ↦ (C / ((n : ℝ) * w)) / (w * (|Real.log w| + 1)))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun w : ℝ ↦ C / w) atTop (𝓝 0)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with w (hw : 0 < w)
        exact (div_pos (div_pos hC (mul_pos hn_pos hw)) (mul_pos hw (by positivity))).le
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with w (hw : 1 < w)
        have hw_pos : 0 < w := zero_lt_one.trans hw
        have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hwlog_ge1 : 1 ≤ w * (|Real.log w| + 1) := by nlinarith [abs_nonneg (Real.log w)]
        have hden_ge : w ≤ (n : ℝ) * w * (w * (|Real.log w| + 1)) := by
          have h1 : w ≤ (n : ℝ) * w := by simpa using mul_le_mul_of_nonneg_right hn_ge1 hw_pos.le
          have h2 := mul_le_mul_of_nonneg_left hwlog_ge1
            (mul_nonneg (zero_le_one.trans hn_ge1) hw_pos.le)
          linarith [mul_one ((n : ℝ) * w)]
        rw [div_div]
        exact div_le_div_of_nonneg_left hC.le hw_pos hden_ge
    have h2 : Tendsto (fun w : ℝ ↦ ((n : ℝ) * w) / (w * (|Real.log w| + 1))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun w : ℝ ↦ (n : ℝ) / (Real.log w + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds)
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with w (hw : 1 < w)
      have hw_pos : 0 < w := zero_lt_one.trans hw
      have hlog_pos : 0 < Real.log w := Real.log_pos hw
      rw [abs_of_pos hlog_pos]
      field_simp [hw_pos.ne', (by linarith : Real.log w + 1 ≠ 0)]
    refine asymptoticPropAt_Ioi_top_of_tendsto
      (fun w (hw : 0 < w) ↦ add_pos (add_pos (div_pos hC (mul_pos hn_pos hw))
        (mul_pos hn_pos hw)) (gammaMeanMajorant_pos hw))
      (fun w (hw : 0 < w) ↦ mul_pos hw (by positivity))
      hc₂ ?_
    simpa using ((h1.add h2).add hlim2).congr fun w ↦ by dsimp [maj]; ring
  have hint_1top : IntegrableOn (fun w ↦ maj w * marginalWKernel priorWH x w) (Set.Ioi 1) := by
    have hasymp_prod : AsymptoticPropAt (Set.Ioi 0) ⊤
        (fun w ↦ maj w * marginalWKernel priorWH x w)
        (fun w ↦ w ^ (p₁ + ((n : ℝ) - 1) / 2 + 1) * (|Real.log w| + 1) *
          Real.exp (-(n : ℝ) * gammaSampleLogGap x * w)) := by
      have hprod := hasymp_maj_top.mul (hasymp_top.mul (asymptoticPropAt_gamma_mul_div_pow_top hn1))
      obtain ⟨_, _, c, hc, hlim⟩ := asymptoticPropAt_iff.mp hprod
      rw [asymptoticPropAt_iff]
      refine ⟨fun w (hw : 0 < w) ↦ mul_pos
          (add_pos (add_pos (div_pos hC (mul_pos hn_pos hw))
            (mul_pos hn_pos hw)) (gammaMeanMajorant_pos hw))
          (marginalWKernel_pos hprior hn1 hx_pos hw),
        fun w (hw : 0 < w) ↦ mul_pos (mul_pos (Real.rpow_pos_of_pos hw _)
          (by positivity)) (Real.exp_pos _), c, hc, hlim.congr' ?_⟩
      rw [erealPuncturedFilter_Ioi_top] at hlim ⊢
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w (hw_pos : 0 < w)
      have hfac := prod_rpow_div_sum_rpow_eq hn1 hx_pos w
      have hcancel : (n : ℝ) ^ (-(n : ℝ) * w) * (n : ℝ) ^ ((n : ℝ) * w) = 1 := by
        rw [← Real.rpow_add hn_pos, show -(n : ℝ) * w + (n : ℝ) * w = 0 by ring, Real.rpow_zero]
      have hpow : w * (w ^ p₁ * w ^ (((n : ℝ) - 1) / 2)) = w ^ (p₁ + ((n : ℝ) - 1) / 2 + 1) := by
        conv_lhs => enter [1]; rw [← Real.rpow_one w]
        rw [← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
        congr 1; ring
      have hnum : maj w * marginalWKernel priorWH x w =
          (maj w * (priorWH w * (Real.Gamma ((n : ℝ) * w) / Real.Gamma w ^ n))) *
            (Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w)) := by
        rw [marginalWKernel_def, hfac]; ring
      have hden : w ^ (p₁ + ((n : ℝ) - 1) / 2 + 1) * (|Real.log w| + 1) *
            Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) =
          ((w * (|Real.log w| + 1)) *
            (w ^ p₁ * ((n : ℝ) ^ ((n : ℝ) * w) * w ^ (((n : ℝ) - 1) / 2)))) *
            (Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w)) := by
        rw [← hpow]
        have h1 : w * (w ^ p₁ * w ^ (((n : ℝ) - 1) / 2)) * (|Real.log w| + 1) *
              Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) =
            w * (w ^ p₁ * w ^ (((n : ℝ) - 1) / 2)) * (|Real.log w| + 1) *
              Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * 1 := (mul_one _).symm
        rw [h1, ← hcancel]; ring
      have hne_rhs : Real.exp (-(n : ℝ) * gammaSampleLogGap x * w) * (n : ℝ) ^ (-(n : ℝ) * w) ≠ 0 :=
        (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn_pos _)).ne'
      rw [hnum, hden, mul_div_mul_right _ _ hne_rhs]
    have hdom_top : IntegrableOn
        (fun w ↦ w ^ (p₁ + ((n : ℝ) - 1) / 2 + 1) * (|Real.log w| + 1) *
          Real.exp (-(n : ℝ) * gammaSampleLogGap x * w)) (Set.Ioi 1) := by
      have hdom_exp : IntegrableOn
          (fun w ↦ w ^ ((p₁ + ((n : ℝ) - 1) / 2 + 3) - 1) *
            Real.exp (-((n : ℝ) * gammaSampleLogGap x * w))) (Set.Ioi 1) :=
        Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (mul_pos hn_pos hq_pos) zero_lt_one
      refine hdom_exp.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
      have hw_pos : 0 < w := zero_lt_one.trans hw
      have hlog_le : |Real.log w| + 1 ≤ w := by
        rw [abs_of_pos (Real.log_pos hw)]; linarith [Real.log_le_sub_one_of_pos hw_pos]
      have hpow_eq : w ^ (p₁ + ((n : ℝ) - 1) / 2 + 1) * w =
          w ^ ((p₁ + ((n : ℝ) - 1) / 2 + 3) - 1) := by
        rw [← Real.rpow_add_one hw_pos.ne']; congr 1; ring
      have heq_exp : -(n : ℝ) * gammaSampleLogGap x * w =
          -((n : ℝ) * gammaSampleLogGap x * w) := by ring
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hw_pos _).le
        (by positivity)) (Real.exp_pos _).le), ← hpow_eq, heq_exp]
      gcongr
    exact (integrableOn_Ioi_one_iff_of_asymptoticPropAt
      (hmaj_cont.mul (continuousOn_marginalWKernel hprior_cont hn1 hx_pos))
      (((ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hw ↦ Or.inl (ne_of_gt hw)).mul
        ((Real.continuousOn_log.mono fun _ hw ↦ ne_of_gt hw).abs.add continuousOn_const)).mul
        (Real.continuous_exp.continuousOn.comp
          (continuousOn_const.mul continuousOn_id) fun _ _ ↦ mem_univ _))
      hasymp_prod).mpr hdom_top
  have hunion : Set.Ioi (0 : ℝ) ⊆ Set.Ioo 0 1 ∪ (Set.Icc 1 2 ∪ Set.Ioi 1) := by
    intro w (hw : 0 < w)
    rcases lt_trichotomy w 1 with hlt | rfl | hgt
    · exact Or.inl ⟨hw, hlt⟩
    · exact Or.inr (Or.inl ⟨le_rfl, by norm_num⟩)
    · exact Or.inr (Or.inr hgt)
  exact (hint_01.union (hint_12.union hint_1top)).mono_set hunion

private lemma not_integrableOn_inv_mul_marginalWKernel_Ioo {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior : ∀ w > 0, 0 < priorWH w) (hprior_cont : ContinuousOn priorWH (Set.Ioi 0)) (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) {p₀ : ℝ} (hp₀_le : p₀ + ((n : ℝ) - 2) ≤ -1)
    (hasymp0 : AsymptoticPropAt (Set.Ioi 0) 0 priorWH (fun w ↦ w ^ p₀)) :
    ¬ IntegrableOn (fun w : ℝ ↦ w⁻¹ * marginalWKernel priorWH x w) (Set.Ioo 0 1) := by
  have hn1 : 1 ≤ n := by omega
  have hasymp_prod : AsymptoticPropAt (Set.Ioi 0) 0
      (fun w : ℝ ↦ w⁻¹ * marginalWKernel priorWH x w) (fun w ↦ w ^ (p₀ + ((n : ℝ) - 2))) := by
    have hprod := (AsymptoticPropAt.refl (U := Set.Ioi (0 : ℝ)) (a := (0 : EReal))
      fun _ hw ↦ inv_pos.mpr hw).mul
      ((hasymp0.mul (asymptoticPropAt_prod_rpow_div_sum_rpow_zero hn1 hx_pos)).mul
        (asymptoticPropAt_gamma_mul_div_pow_zero hn1))
    obtain ⟨_, _, c, hc, hlim⟩ := asymptoticPropAt_iff.mp hprod
    rw [asymptoticPropAt_iff]
    refine ⟨fun _ hw ↦ mul_pos (inv_pos.mpr hw) (marginalWKernel_pos hprior hn1 hx_pos hw),
      fun _ hw ↦ Real.rpow_pos_of_pos hw _, c, hc, hlim.congr' ?_⟩
    filter_upwards [erealPuncturedFilter_Ioi_zero ▸ self_mem_nhdsWithin] with w (hw : 0 < w)
    have hpow : w⁻¹ * (w ^ p₀ * 1 * w ^ ((n : ℝ) - 1)) = w ^ (p₀ + ((n : ℝ) - 2)) := by
      rw [mul_one, ← Real.rpow_neg_one, ← Real.rpow_add hw, ← Real.rpow_add hw]
      congr 1; ring
    rw [marginalWKernel_def, hpow]
  have hcont : ContinuousOn (fun w : ℝ ↦ w⁻¹ * marginalWKernel priorWH x w) (Set.Ioi 0) :=
    (continuousOn_inv₀.mono fun _ hw ↦ ne_of_gt hw).mul
      (continuousOn_marginalWKernel hprior_cont hn1 hx_pos)
  rw [integrableOn_Ioo_zero_one_iff_of_asymptoticPropAt hcont
    (ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hw ↦ Or.inl (ne_of_gt hw))
    hasymp_prod]
  exact not_integrableOn_Ioo_rpow_of_le hp₀_le

/-! ### 5. Section 3 Theorems (Jeffreys, Reference-`β`, Reference-`α`, and Matching Priors) -/

private lemma isProbabilityMeasure_posteriorMeasure_of_asymptoticProp {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior : ∀ w > 0, 0 < priorWH w) (hprior_cont : ContinuousOn priorWH (Set.Ioi 0))
    (hn : 2 ≤ n) {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hint : Integrable (jointPosteriorKernel priorWH x) volume) :
    IsProbabilityMeasure (posteriorMeasure priorWH x) :=
  isProbabilityMeasure_posteriorMeasure
    (jointPosteriorKernel_nonneg_of_prior_pos hprior hx_pos) hint
    (posteriorNormConst_pos hprior hprior_cont (by omega) hx_pos
      ((integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel
        hprior hprior_cont (by omega) hx_pos).mp hint))

private lemma integrable_entropy_posteriorMeasure_of_asymptoticProp {n : ℕ} {priorWH : ℝ → ℝ}
    (hprior : ∀ w > 0, 0 < priorWH w) (hprior_cont : ContinuousOn priorWH (Set.Ioi 0))
    (hn : 3 ≤ n) {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j)
    {p₀ p₁ : ℝ} (hp₀_gt : -1 < p₀ + ((n : ℝ) - 2))
    (hasymp0 : AsymptoticPropAt (Set.Ioi 0) 0 priorWH (fun w ↦ w ^ p₀))
    (hasymp_top : AsymptoticPropAt (Set.Ioi 0) ⊤ priorWH (fun w ↦ w ^ p₁))
    (hint : Integrable (jointPosteriorKernel priorWH x) volume) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (posteriorMeasure priorWH x) := by
  obtain ⟨C, hC, hC_bound⟩ := exists_gamma_half_ratio_bound
  have hn2 : 2 ≤ n := by omega
  refine (integrable_entropy_posteriorMeasure_iff
    (jointPosteriorKernel_nonneg_of_prior_pos hprior hx_pos)
    (jointPosteriorKernel_measurable_of_continuousOn hprior_cont hx_pos)
    (posteriorNormConst_pos hprior hprior_cont (by omega) hx_pos
      ((integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel
        hprior hprior_cont (by omega) hx_pos).mp hint))).mpr ?_
  exact integrable_snd_mul_jointPosteriorKernel_of_integrableOn
    hprior hprior_cont (by omega) hx_pos
    (integrableOn_entropyMajorant_Ioi_of_asymptoticProp
      hprior hprior_cont hn2 hx_pos hx_distinct hC hp₀_gt hasymp0 hasymp_top)
    hC_bound

private lemma not_integrable_entropy_posteriorMeasure_two_of_asymptoticProp {priorWH : ℝ → ℝ}
    (hprior : ∀ w > 0, 0 < priorWH w) (hprior_cont : ContinuousOn priorWH (Set.Ioi 0))
    {x : Fin 2 → ℝ} (hx_pos : ∀ i, 0 < x i) {p₀ : ℝ} (hp₀_le : p₀ + ((2 : ℝ) - 2) ≤ -1)
    (hasymp0 : AsymptoticPropAt (Set.Ioi 0) 0 priorWH (fun w ↦ w ^ p₀))
    (hint : Integrable (jointPosteriorKernel priorWH x) volume) :
    ¬ Integrable (fun p : ℝ × ℝ ↦ p.2) (posteriorMeasure priorWH x) := by
  rw [integrable_entropy_posteriorMeasure_iff
    (jointPosteriorKernel_nonneg_of_prior_pos hprior hx_pos)
    (jointPosteriorKernel_measurable_of_continuousOn hprior_cont hx_pos)
    (posteriorNormConst_pos hprior hprior_cont (by norm_num) hx_pos
      ((integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel
        hprior hprior_cont (by norm_num) hx_pos).mp hint))]
  exact not_integrable_snd_mul_jointPosteriorKernel_of_not_integrableOn
    hprior hprior_cont (le_refl 2) hx_pos
    (not_integrableOn_inv_mul_marginalWKernel_Ioo hprior hprior_cont (le_refl 2) hx_pos
      hp₀_le hasymp0)

private lemma sample_one_two_pos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i :=
  fun i ↦ by fin_cases i <;> norm_num

private lemma sample_one_two_distinct : ∃ i j : Fin 2, (![1, 2] : Fin 2 → ℝ) i ≠ ![1, 2] j :=
  ⟨0, 1, by norm_num⟩

/-- **Theorem 3.3**: Under Jeffreys' prior (`π₁`), the unnormalized joint
posterior density is Lebesgue integrable on `ℝ × ℝ` for every `n ≥ 2` and positive sample with at
least two distinct observations. -/
theorem integrable_jeffreysPostDensity {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (jeffreysPostDensity x) volume := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [funext (jeffreysPostDensity_def x)]
  exact (integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel
    (fun _ hw ↦ jeffreysPriorWH_pos hw) continuousOn_jeffreysPriorWH (by omega) hx_pos).mpr
    (integrableOn_marginalWKernel_Ioi_of_asymptoticProp
      (fun _ hw ↦ jeffreysPriorWH_pos hw) continuousOn_jeffreysPriorWH hn hx_pos hx_distinct
      (by linarith : -1 < -(1 / 2 : ℝ) + ((n : ℝ) - 1))
      asymptoticPropAt_jeffreysPriorWH_zero asymptoticPropAt_jeffreysPriorWH_top)

/-- **Theorem 3.3**: The Jeffreys posterior distribution
`jeffreysPosteriorMeasure x` is a genuine probability measure on `ℝ × ℝ` for all `n ≥ 2`. -/
theorem isProbabilityMeasure_jeffreysPosteriorMeasure {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    IsProbabilityMeasure (jeffreysPosteriorMeasure x) :=
  isProbabilityMeasure_posteriorMeasure_of_asymptoticProp
    (fun _ hw ↦ jeffreysPriorWH_pos hw) continuousOn_jeffreysPriorWH hn hx_pos
    (funext (jeffreysPostDensity_def x) ▸ integrable_jeffreysPostDensity hn hx_pos hx_distinct)

/-- **Theorem 3.4**: Under Jeffreys' prior, `(W, H) ↦ H * π₁(W, H | x)` is
Lebesgue integrable on `ℝ × ℝ` for all `n ≥ 2`. -/
theorem integrable_snd_mul_jeffreysPostDensity {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 * jeffreysPostDensity x p) volume := by
  obtain ⟨C, hC, hC_bound⟩ := exists_gamma_half_ratio_bound
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [jeffreysPostDensity_def]
  exact integrable_snd_mul_jointPosteriorKernel_of_integrableOn
    (fun _ hw ↦ jeffreysPriorWH_pos hw) continuousOn_jeffreysPriorWH (by omega) hx_pos
    (integrableOn_entropyMajorant_Ioi_of_asymptoticProp
      (fun _ hw ↦ jeffreysPriorWH_pos hw) continuousOn_jeffreysPriorWH hn hx_pos hx_distinct hC
      (by linarith : -1 < -(1 / 2 : ℝ) + ((n : ℝ) - 2))
      asymptoticPropAt_jeffreysPriorWH_zero asymptoticPropAt_jeffreysPriorWH_top)
    hC_bound

/-- **Theorem 3.4**: The posterior mean of `H` relative to Jeffreys' prior is
finite (`Integrable (fun p ↦ p.2) (jeffreysPosteriorMeasure x)`) for all `n ≥ 2`. -/
theorem integrable_entropy_jeffreysPosteriorMeasure {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (jeffreysPosteriorMeasure x) :=
  (integrable_entropy_posteriorMeasure_iff
    (jointPosteriorKernel_nonneg_of_prior_pos (fun _ hw ↦ jeffreysPriorWH_pos hw) hx_pos)
    (jointPosteriorKernel_measurable_of_continuousOn continuousOn_jeffreysPriorWH hx_pos)
    (posteriorNormConst_pos (fun _ hw ↦ jeffreysPriorWH_pos hw) continuousOn_jeffreysPriorWH
      (by omega) hx_pos
      ((integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel
        (fun _ hw ↦ jeffreysPriorWH_pos hw) continuousOn_jeffreysPriorWH (by omega) hx_pos).mp
        (funext (jeffreysPostDensity_def x) ▸
          integrable_jeffreysPostDensity hn hx_pos hx_distinct)))).mpr
    (by simpa only [jeffreysPostDensity_def] using
      integrable_snd_mul_jeffreysPostDensity hn hx_pos hx_distinct)

/-- **Theorem 3.5**: Under the `β`-reference prior (`π₂`), the unnormalized
joint posterior density is Lebesgue integrable on `ℝ × ℝ` for all `n ≥ 2`. -/
theorem integrable_refBetaPostDensity {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (refBetaPostDensity x) volume := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [funext (refBetaPostDensity_def x)]
  exact (integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel
    (fun _ hw ↦ refBetaPriorWH_pos hw) continuousOn_refBetaPriorWH (by omega) hx_pos).mpr
    (integrableOn_marginalWKernel_Ioi_of_asymptoticProp
      (fun _ hw ↦ refBetaPriorWH_pos hw) continuousOn_refBetaPriorWH hn hx_pos hx_distinct
      (by linarith : -1 < -(1 : ℝ) + ((n : ℝ) - 1))
      (by simpa only [Real.rpow_neg_one] using asymptoticPropAt_refBetaPriorWH_zero)
      asymptoticPropAt_refBetaPriorWH_top)

/-- **Theorem 3.5**: The `β`-reference posterior distribution
`refBetaPosteriorMeasure x` is a probability measure on `ℝ × ℝ` for all `n ≥ 2`. -/
theorem isProbabilityMeasure_refBetaPosteriorMeasure {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    IsProbabilityMeasure (refBetaPosteriorMeasure x) :=
  isProbabilityMeasure_posteriorMeasure_of_asymptoticProp
    (fun _ hw ↦ refBetaPriorWH_pos hw) continuousOn_refBetaPriorWH hn hx_pos
    (funext (refBetaPostDensity_def x) ▸ integrable_refBetaPostDensity hn hx_pos hx_distinct)

/-- **Theorem 3.6 (`\label{theo36}`, sharp threshold `n ≥ 3`)**: The posterior mean of `H`
relative to the `β`-reference prior (`π₂`) is finite for all `n ≥ 3`. -/
theorem integrable_entropy_refBetaPosteriorMeasure {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (refBetaPosteriorMeasure x) := by
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact integrable_entropy_posteriorMeasure_of_asymptoticProp
    (fun _ hw ↦ refBetaPriorWH_pos hw) continuousOn_refBetaPriorWH hn hx_pos hx_distinct
    (by linarith : -1 < -(1 : ℝ) + ((n : ℝ) - 2))
    (by simpa only [Real.rpow_neg_one] using asymptoticPropAt_refBetaPriorWH_zero)
    asymptoticPropAt_refBetaPriorWH_top
    (funext (refBetaPostDensity_def x) ▸
      integrable_refBetaPostDensity (by omega : 2 ≤ n) hx_pos hx_distinct)

/-- **Theorem 3.6 (`\label{theo36}`, `n = 2` divergence)**: For every positive sample `x` of size
`n = 2` with distinct observations, the posterior mean of `H` under `π₂` fails to be integrable. -/
theorem not_integrable_entropy_refBetaPosteriorMeasure_two {x : Fin 2 → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    ¬ Integrable (fun p : ℝ × ℝ ↦ p.2) (refBetaPosteriorMeasure x) :=
  not_integrable_entropy_posteriorMeasure_two_of_asymptoticProp
    (fun _ hw ↦ refBetaPriorWH_pos hw) continuousOn_refBetaPriorWH hx_pos
    (by norm_num : -(1 : ℝ) + ((2 : ℝ) - 2) ≤ -1)
    (by simpa only [Real.rpow_neg_one] using asymptoticPropAt_refBetaPriorWH_zero)
    (funext (refBetaPostDensity_def x) ▸
      integrable_refBetaPostDensity (le_refl 2) hx_pos hx_distinct)

/-- **Theorem 3.6 (`\label{theo36}`, necessary and sufficient sample size)**: For `2 ≤ n` and
positive distinct observations, finiteness of the `β`-reference posterior mean of `H` holds if
and only if `3 ≤ n`. -/
theorem integrable_entropy_refBetaPosteriorMeasure_iff_three_le {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (refBetaPosteriorMeasure x) ↔ 3 ≤ n :=
  ⟨fun hint ↦ by
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · exact absurd hint (not_integrable_entropy_refBetaPosteriorMeasure_two hx_pos hx_distinct)
    · exact hgt,
   fun hn3 ↦ integrable_entropy_refBetaPosteriorMeasure hn3 hx_pos hx_distinct⟩

/-- Concrete counterexample to Theorem 3.6 at `n = 2` on the sample `x = ![1, 2]`. -/
theorem not_integrable_entropy_refBetaPosteriorMeasure_sample_one_two :
    ¬ Integrable (fun p : ℝ × ℝ ↦ p.2) (refBetaPosteriorMeasure (![1, 2] : Fin 2 → ℝ)) :=
  not_integrable_entropy_refBetaPosteriorMeasure_two sample_one_two_pos sample_one_two_distinct

/-- **Theorem 3.7**: Under the `α`-reference prior (`π₃`), the unnormalized
joint posterior density is Lebesgue integrable on `ℝ × ℝ` for all `n ≥ 2`. -/
theorem integrable_refAlphaPostDensity {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (refAlphaPostDensity x) volume := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [funext (refAlphaPostDensity_def x)]
  exact (integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel
    (fun _ hw ↦ refAlphaPriorWH_pos hw) continuousOn_refAlphaPriorWH (by omega) hx_pos).mpr
    (integrableOn_marginalWKernel_Ioi_of_asymptoticProp
      (fun _ hw ↦ refAlphaPriorWH_pos hw) continuousOn_refAlphaPriorWH hn hx_pos hx_distinct
      (by linarith : -1 < -(1 : ℝ) + ((n : ℝ) - 1))
      (by convert asymptoticPropAt_refAlphaPriorWH_zero using 2 with w; exact Real.rpow_neg_one w)
      (by convert asymptoticPropAt_refAlphaPriorWH_top using 2 with w; exact Real.rpow_neg_one w))

/-- **Theorem 3.7**: The `α`-reference posterior distribution
`refAlphaPosteriorMeasure x` is a probability measure on `ℝ × ℝ` for all `n ≥ 2`. -/
theorem isProbabilityMeasure_refAlphaPosteriorMeasure {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    IsProbabilityMeasure (refAlphaPosteriorMeasure x) :=
  isProbabilityMeasure_posteriorMeasure_of_asymptoticProp
    (fun _ hw ↦ refAlphaPriorWH_pos hw) continuousOn_refAlphaPriorWH hn hx_pos
    (funext (refAlphaPostDensity_def x) ▸ integrable_refAlphaPostDensity hn hx_pos hx_distinct)

/-- **Theorem 3.8 (`\label{theo38}`, sharp threshold `n ≥ 3`)**: The posterior mean of `H`
relative to the `α`-reference prior (`π₃`) is finite for all `n ≥ 3`. -/
theorem integrable_entropy_refAlphaPosteriorMeasure {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (refAlphaPosteriorMeasure x) := by
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact integrable_entropy_posteriorMeasure_of_asymptoticProp
    (fun _ hw ↦ refAlphaPriorWH_pos hw) continuousOn_refAlphaPriorWH hn hx_pos hx_distinct
    (by linarith : -1 < -(1 : ℝ) + ((n : ℝ) - 2))
    (by convert asymptoticPropAt_refAlphaPriorWH_zero using 2 with w; exact Real.rpow_neg_one w)
    (by convert asymptoticPropAt_refAlphaPriorWH_top using 2 with w; exact Real.rpow_neg_one w)
    (funext (refAlphaPostDensity_def x) ▸
      integrable_refAlphaPostDensity (by omega : 2 ≤ n) hx_pos hx_distinct)

/-- **Theorem 3.8 (`\label{theo38}`, `n = 2` divergence)**: For every positive sample `x` of size
`n = 2` with distinct observations, the posterior mean of `H` under `π₃` fails to be integrable. -/
theorem not_integrable_entropy_refAlphaPosteriorMeasure_two {x : Fin 2 → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    ¬ Integrable (fun p : ℝ × ℝ ↦ p.2) (refAlphaPosteriorMeasure x) :=
  not_integrable_entropy_posteriorMeasure_two_of_asymptoticProp
    (fun _ hw ↦ refAlphaPriorWH_pos hw) continuousOn_refAlphaPriorWH hx_pos
    (by norm_num : -(1 : ℝ) + ((2 : ℝ) - 2) ≤ -1)
    (by simpa only [Real.rpow_neg_one] using asymptoticPropAt_refAlphaPriorWH_zero)
    (funext (refAlphaPostDensity_def x) ▸
      integrable_refAlphaPostDensity (le_refl 2) hx_pos hx_distinct)

/-- **Theorem 3.8 (`\label{theo38}`, necessary and sufficient sample size)**: For `2 ≤ n` and
positive distinct observations, finiteness of the `α`-reference posterior mean of `H` holds if
and only if `3 ≤ n`. -/
theorem integrable_entropy_refAlphaPosteriorMeasure_iff_three_le {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (refAlphaPosteriorMeasure x) ↔ 3 ≤ n :=
  ⟨fun hint ↦ by
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · exact absurd hint (not_integrable_entropy_refAlphaPosteriorMeasure_two hx_pos hx_distinct)
    · exact hgt,
   fun hn3 ↦ integrable_entropy_refAlphaPosteriorMeasure hn3 hx_pos hx_distinct⟩

/-- Concrete counterexample to Theorem 3.8 at `n = 2` on the sample `x = ![1, 2]`. -/
theorem not_integrable_entropy_refAlphaPosteriorMeasure_sample_one_two :
    ¬ Integrable (fun p : ℝ × ℝ ↦ p.2) (refAlphaPosteriorMeasure (![1, 2] : Fin 2 → ℝ)) :=
  not_integrable_entropy_refAlphaPosteriorMeasure_two sample_one_two_pos sample_one_two_distinct

/-- **Section 3.3 Theorem (`main.tex` line 470)**: Under Tibshirani's matching prior (`π₄`), the
unnormalized joint posterior density is Lebesgue integrable on `ℝ × ℝ` for all `n ≥ 2`. -/
theorem integrable_matchingPostDensity {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (matchingPostDensity x) volume := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [funext (matchingPostDensity_def x)]
  exact (integrable_jointPosteriorKernel_iff_integrableOn_marginalWKernel
    (fun _ hw ↦ matchingPriorWH_pos hw) continuousOn_matchingPriorWH (by omega) hx_pos).mpr
    (integrableOn_marginalWKernel_Ioi_of_asymptoticProp
      (fun _ hw ↦ matchingPriorWH_pos hw) continuousOn_matchingPriorWH hn hx_pos hx_distinct
      (by linarith : -1 < -(3 / 2 : ℝ) + ((n : ℝ) - 1))
      asymptoticPropAt_matchingPriorWH_zero asymptoticPropAt_matchingPriorWH_top)

/-- **Section 3.3 Theorem (`main.tex` line 470)**: The matching-prior posterior distribution
`matchingPosteriorMeasure x` is a probability measure on `ℝ × ℝ` for all `n ≥ 2`. -/
theorem isProbabilityMeasure_matchingPosteriorMeasure {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    IsProbabilityMeasure (matchingPosteriorMeasure x) :=
  isProbabilityMeasure_posteriorMeasure_of_asymptoticProp
    (fun _ hw ↦ matchingPriorWH_pos hw) continuousOn_matchingPriorWH hn hx_pos
    (funext (matchingPostDensity_def x) ▸ integrable_matchingPostDensity hn hx_pos hx_distinct)

/-- **Theorem 3.10 (`\label{theo310}`, sharp threshold `n ≥ 3`)**: The posterior mean of `H`
relative to Tibshirani's matching prior (`π₄`) is finite for all `n ≥ 3`. -/
theorem integrable_entropy_matchingPosteriorMeasure {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (matchingPosteriorMeasure x) := by
  have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact integrable_entropy_posteriorMeasure_of_asymptoticProp
    (fun _ hw ↦ matchingPriorWH_pos hw) continuousOn_matchingPriorWH hn hx_pos hx_distinct
    (by linarith : -1 < -(3 / 2 : ℝ) + ((n : ℝ) - 2))
    asymptoticPropAt_matchingPriorWH_zero asymptoticPropAt_matchingPriorWH_top
    (funext (matchingPostDensity_def x) ▸
      integrable_matchingPostDensity (by omega : 2 ≤ n) hx_pos hx_distinct)

/-- **Theorem 3.10 (`\label{theo310}`, `n = 2` divergence)**: For every positive sample `x` of size
`n = 2` with distinct observations, the posterior mean of `H` under `π₄` fails to be integrable. -/
theorem not_integrable_entropy_matchingPosteriorMeasure_two {x : Fin 2 → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    ¬ Integrable (fun p : ℝ × ℝ ↦ p.2) (matchingPosteriorMeasure x) :=
  not_integrable_entropy_posteriorMeasure_two_of_asymptoticProp
    (fun _ hw ↦ matchingPriorWH_pos hw) continuousOn_matchingPriorWH hx_pos
    (by norm_num : -(3 / 2 : ℝ) + ((2 : ℝ) - 2) ≤ -1)
    asymptoticPropAt_matchingPriorWH_zero
    (funext (matchingPostDensity_def x) ▸
      integrable_matchingPostDensity (le_refl 2) hx_pos hx_distinct)

/-- **Theorem 3.10 (`\label{theo310}`, necessary and sufficient sample size)**: For `2 ≤ n` and
positive distinct observations, finiteness of the matching-prior posterior mean of `H` holds if
and only if `3 ≤ n`. -/
theorem integrable_entropy_matchingPosteriorMeasure_iff_three_le {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_distinct : ∃ i j, x i ≠ x j) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (matchingPosteriorMeasure x) ↔ 3 ≤ n :=
  ⟨fun hint ↦ by
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · exact absurd hint (not_integrable_entropy_matchingPosteriorMeasure_two hx_pos hx_distinct)
    · exact hgt,
   fun hn3 ↦ integrable_entropy_matchingPosteriorMeasure hn3 hx_pos hx_distinct⟩

/-- Concrete counterexample to Theorem 3.10 at `n = 2` on the sample `x = ![1, 2]`. -/
theorem not_integrable_entropy_matchingPosteriorMeasure_sample_one_two :
    ¬ Integrable (fun p : ℝ × ℝ ↦ p.2) (matchingPosteriorMeasure (![1, 2] : Fin 2 → ℝ)) :=
  not_integrable_entropy_matchingPosteriorMeasure_two
    sample_one_two_pos sample_one_two_distinct

/-! ### 6. Section 5.2 Application: Sugarcane Harvester Failure-Time Dataset (`n = 21`) -/

/-- The `n = 21` sugarcane harvester failure times (in days) from Section 5.2
(`main.tex` line 673). -/
def sugarcaneFailureTimes : Fin 21 → ℝ :=
  ![11, 19, 36, 4, 8, 11, 39, 74, 168, 27, 116, 3, 34, 1, 46, 12, 2, 56, 14, 52, 14]

/-- Every observation in `sugarcaneFailureTimes` is strictly positive. -/
theorem sugarcaneFailureTimes_pos : ∀ i : Fin 21, 0 < sugarcaneFailureTimes i :=
  fun i ↦ by fin_cases i <;> norm_num [sugarcaneFailureTimes]

/-- `sugarcaneFailureTimes` contains at least two distinct observations (`11 ≠ 19`). -/
theorem sugarcaneFailureTimes_distinct :
    ∃ i j : Fin 21, sugarcaneFailureTimes i ≠ sugarcaneFailureTimes j :=
  ⟨0, 1, by norm_num [sugarcaneFailureTimes]⟩

/-- The Louzada–Ramos initial estimates `α̃` and `β̃` are positive on `sugarcaneFailureTimes`. -/
theorem louzadaRamosInit_sugarcaneFailureTimes_pos :
    0 < louzadaRamosAlpha sugarcaneFailureTimes ∧ 0 < louzadaRamosBeta sugarcaneFailureTimes :=
  ⟨louzadaRamosAlpha_pos (by norm_num) sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct,
    louzadaRamosBeta_pos sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct⟩

/-- All four objective posteriors on `sugarcaneFailureTimes` are probability measures on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_sugarcaneFailureTimes :
    IsProbabilityMeasure (jeffreysPosteriorMeasure sugarcaneFailureTimes) ∧
    IsProbabilityMeasure (refBetaPosteriorMeasure sugarcaneFailureTimes) ∧
    IsProbabilityMeasure (refAlphaPosteriorMeasure sugarcaneFailureTimes) ∧
    IsProbabilityMeasure (matchingPosteriorMeasure sugarcaneFailureTimes) :=
  ⟨isProbabilityMeasure_jeffreysPosteriorMeasure (by norm_num)
      sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct,
    isProbabilityMeasure_refBetaPosteriorMeasure (by norm_num)
      sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct,
    isProbabilityMeasure_refAlphaPosteriorMeasure (by norm_num)
      sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct,
    isProbabilityMeasure_matchingPosteriorMeasure (by norm_num)
      sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct⟩

/-- The posterior mean of `H` is finite under all four priors on `sugarcaneFailureTimes`. -/
theorem integrable_entropy_sugarcaneFailureTimes :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (jeffreysPosteriorMeasure sugarcaneFailureTimes) ∧
    Integrable (fun p : ℝ × ℝ ↦ p.2) (refBetaPosteriorMeasure sugarcaneFailureTimes) ∧
    Integrable (fun p : ℝ × ℝ ↦ p.2) (refAlphaPosteriorMeasure sugarcaneFailureTimes) ∧
    Integrable (fun p : ℝ × ℝ ↦ p.2) (matchingPosteriorMeasure sugarcaneFailureTimes) :=
  ⟨integrable_entropy_jeffreysPosteriorMeasure (by norm_num)
      sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct,
    integrable_entropy_refBetaPosteriorMeasure (by norm_num)
      sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct,
    integrable_entropy_refAlphaPosteriorMeasure (by norm_num)
      sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct,
    integrable_entropy_matchingPosteriorMeasure (by norm_num)
      sugarcaneFailureTimes_pos sugarcaneFailureTimes_distinct⟩

end Papers.arxiv_2012_14081
