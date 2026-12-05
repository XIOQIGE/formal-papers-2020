module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Müller, Tobias Glasmachers, "Non-local
   Optimization: Imposing Structure on Optimization Problems by Relaxation", arXiv:2011.06064,
   https://arxiv.org/abs/2011.06064. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06064.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Consistency in the Codomain for Stochastic Relaxations

This module formalizes the measure-theoretic concentration, approximation, codomain consistency,
minimizer uniqueness, sharpness counterexamples, and Rastrigin benchmark verification from Section 3
of Nils Müller and Tobias Glasmachers, *Non-local Optimization: Imposing Structure on Optimization
Problems by Relaxation* (`arXiv:2011.06064v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.06064».IsUniqueGlobalMin`: strict unique global minimizer predicate
  `∀ x, x ≠ xStar → f xStar < f x`, together with `IsMinOn` equivalence.
* `Papers.«arxiv-2011.06064».IsConsistentAt`: codomain consistency predicate requiring
  `∀ x, x ≠ xStar → ∃ θ, stochasticRelaxation P f θ < f x`.
* `Papers.«arxiv-2011.06064».IsEpsDeltaConcentratedAt` and
  `Papers.«arxiv-2011.06064».IsConcentratedAt`: tail-integral concentration predicates using
  `max |f y| 1` outside open metric balls, together with Bochner integrability and tail mass / `L¹`
  bounds.
* `Papers.«arxiv-2011.06064».exists_abs_stochasticRelaxation_sub_lt`: approximation of `f x` by
  `stochasticRelaxation P f θ` under `IsConcentratedAt P f x` and `ContinuousAt f x`.
* `Papers.«arxiv-2011.06064».remark_approx_counterexample_quadratic` and
  `Papers.«arxiv-2011.06064».remark_approx_counterexample_neg_exp`: concrete counterexamples on `ℝ`
  showing that neither concentration of measure alone nor arbitrarily small tail `L¹` norm alone
  implies approximation of `f 0`.
* `Papers.«arxiv-2011.06064».isConsistentAt_of_isConcentratedAt`: codomain consistency of a
  stochastic relaxation concentrated at a continuous unique global minimizer.
* `Papers.«arxiv-2011.06064».eq_dirac_of_isMinOn_stochasticRelaxation` and
  `Papers.«arxiv-2011.06064».isMinOn_stochasticRelaxation_iff_eq_dirac`: characterization of global
  minimizers of `stochasticRelaxation P f` by `P θStar = Measure.dirac xStar`.
* `Papers.«arxiv-2011.06064».isConcentratedAt_isotropicGaussian_rastrigin` and
  `Papers.«arxiv-2011.06064».isConsistentAt_isotropicGaussian_rastrigin`: verification of
  concentration and codomain consistency at the origin for the `n`-dimensional Rastrigin benchmark
  under the isotropic Gaussian family `𝒩(θ, σ² I)`.

## Source correspondence

* Section 3, Definition 3.1 (`writing/theory.tex`, lines 144–150): `IsUniqueGlobalMin`,
  `IsConsistentAt`.
* Section 3, Definition 3.2 (`\label{def:con}`, lines 155–168): `IsEpsDeltaConcentratedAt`,
  `IsConcentratedAt`, `integrable_max_abs_one`, `integrableOn_max_abs_one`,
  `setIntegral_abs_lt_of_isEpsDeltaConcentratedAt`,
  `toReal_measure_compl_ball_lt_of_isEpsDeltaConcentratedAt`.
* Section 3, Lemma 3.1 (`\label{lem:approx}`, lines 172–263):
  `exists_abs_stochasticRelaxation_sub_lt`.
* Section 3, Remark 3.1 (`writing/theory.tex`, lines 265–294):
  `remark_approx_counterexample_quadratic`, `remark_approx_counterexample_neg_exp`.
* Section 3, Theorem 3.1 (`\label{thm:consistent}`, lines 296–328):
  `isConsistentAt_of_isConcentratedAt`.
* Section 3, Corollary 3.1.1 (`writing/theory.tex`, lines 332–334):
  `stochasticRelaxation_eq_of_isMinOn`, `eq_dirac_of_isMinOn_stochasticRelaxation`,
  `isMinOn_stochasticRelaxation_iff_eq_dirac`, `unique_measure_of_isMinOn_stochasticRelaxation`,
  `eq_of_isMinOn_stochasticRelaxation_of_injective`.
* Section 2, Example 2.1 (`\label{ex:Rastrigin}`, lines 12–28) & Section 3:
  `isStochasticRelaxation_isotropicGaussian_prod_rastrigin`, `isUniqueGlobalMin_rastrigin`,
  `isConcentratedAt_isotropicGaussian_rastrigin`, `isConsistentAt_isotropicGaussian_rastrigin`,
  `rastrigin_isotropicGaussian_consistency`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2011_06064

/-! ### Unique Global Minima and Codomain Consistency -/

section UniqueGlobalMinAndConsistency

/-- Predicate stating that `xStar` is the strict unique global minimizer of `f : Ω → ℝ`, i.e.,
`f xStar < f x` for every `x ≠ xStar`. -/
def IsUniqueGlobalMin {Ω : Type*} (f : Ω → ℝ) (xStar : Ω) : Prop :=
  ∀ x, x ≠ xStar → f xStar < f x

/-- Explicit unfolding of `IsUniqueGlobalMin`. -/
theorem isUniqueGlobalMin_def {Ω : Type*} (f : Ω → ℝ) (xStar : Ω) :
    IsUniqueGlobalMin f xStar = ∀ x, x ≠ xStar → f xStar < f x := by
  rfl

/-- Pointwise strict-inequality characterization of `IsUniqueGlobalMin`. -/
@[simp, grind =]
theorem isUniqueGlobalMin_iff {Ω : Type*} {f : Ω → ℝ} {xStar : Ω} :
    IsUniqueGlobalMin f xStar ↔ ∀ x, x ≠ xStar → f xStar < f x := by
  rfl

/-- If `xStar` is the unique global minimizer of `f`, then `f xStar ≤ f x` for every `x`. -/
theorem IsUniqueGlobalMin.le {Ω : Type*} {f : Ω → ℝ} {xStar : Ω}
    (h : IsUniqueGlobalMin f xStar) (x : Ω) : f xStar ≤ f x := by
  rcases eq_or_ne x xStar with rfl | hne
  · exact le_rfl
  · exact (h x hne).le

/-- If `xStar` is the unique global minimizer of `f` and `f x ≤ f xStar`, then `x = xStar`. -/
theorem IsUniqueGlobalMin.eq_of_le {Ω : Type*} {f : Ω → ℝ} {xStar x : Ω}
    (h : IsUniqueGlobalMin f xStar) (hle : f x ≤ f xStar) : x = xStar := by
  by_contra hne
  exact (h x hne).not_ge hle

/-- If `xStar` is the unique global minimizer of `f`, then `xStar` minimizes `f` on `Set.univ`. -/
theorem IsUniqueGlobalMin.isMinOn {Ω : Type*} {f : Ω → ℝ} {xStar : Ω}
    (h : IsUniqueGlobalMin f xStar) : IsMinOn f Set.univ xStar := by
  intro x _
  exact h.le x

/-- Equivalence between `IsUniqueGlobalMin f xStar` and `xStar` being the unique global minimizer
of `f` on `Set.univ` in the sense of `IsMinOn`. -/
theorem isUniqueGlobalMin_iff_isMinOn_and_unique {Ω : Type*} {f : Ω → ℝ} {xStar : Ω} :
    IsUniqueGlobalMin f xStar ↔
      IsMinOn f Set.univ xStar ∧ ∀ x, IsMinOn f Set.univ x → x = xStar := by
  constructor
  · intro h
    refine ⟨h.isMinOn, fun x hx ↦ h.eq_of_le (hx (Set.mem_univ xStar))⟩
  · rintro ⟨hmin, huniq⟩ x hne
    have hle : f xStar ≤ f x := hmin (Set.mem_univ x)
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    refine huniq x fun y hy ↦ ?_
    exact heq ▸ hmin hy

/-- For any stochastic relaxation `(P, f)` of an objective with global minimum at `xStar`,
`f xStar ≤ stochasticRelaxation P f θ` for every parameter `θ`. -/
theorem le_stochasticRelaxation_of_isUniqueGlobalMin {Ω Θ : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {f : Ω → ℝ} {xStar : Ω} (hP : IsStochasticRelaxation P f)
    (hmin : IsUniqueGlobalMin f xStar) (θ : Θ) :
    f xStar ≤ stochasticRelaxation P f θ := by
  have := hP.isProbabilityMeasure θ
  exact le_stochasticRelaxation_of_forall_le (hP.integrable θ) hmin.le

/-- Predicate stating that the relaxation `(P, f)` is `f`-consistent at `xStar`: for every
suboptimal candidate `x ≠ xStar`, there exists `θ : Θ` with `stochasticRelaxation P f θ < f x`. -/
def IsConsistentAt {Ω Θ : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω) (f : Ω → ℝ)
    (xStar : Ω) : Prop :=
  ∀ x, x ≠ xStar → ∃ θ : Θ, stochasticRelaxation P f θ < f x

/-- Explicit unfolding of `IsConsistentAt`. -/
theorem isConsistentAt_def {Ω Θ : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω) (f : Ω → ℝ)
    (xStar : Ω) :
    IsConsistentAt P f xStar = ∀ x, x ≠ xStar → ∃ θ : Θ, stochasticRelaxation P f θ < f x := by
  rfl

/-- Characterization of `IsConsistentAt` by strict improvement over every `x ≠ xStar`. -/
@[simp, grind =]
theorem isConsistentAt_iff {Ω Θ : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω} {f : Ω → ℝ}
    {xStar : Ω} :
    IsConsistentAt P f xStar ↔ ∀ x, x ≠ xStar → ∃ θ : Θ, stochasticRelaxation P f θ < f x := by
  rfl

end UniqueGlobalMinAndConsistency

/-! ### Measure-Theoretic Concentration -/

section Concentration

/-- Predicate stating that a measure `μ` is `f`-`ε`-`δ`-concentrated at `x`: the Bochner integral
of `y ↦ max |f y| 1` over `(Metric.ball x δ)ᶜ` is strictly less than `ε`. -/
def IsEpsDeltaConcentratedAt {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (x : Ω) (ε δ : ℝ) : Prop :=
  ∫ y in (Metric.ball x δ)ᶜ, max |f y| 1 ∂μ < ε

/-- Explicit unfolding of `IsEpsDeltaConcentratedAt`. -/
theorem isEpsDeltaConcentratedAt_def {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (x : Ω) (ε δ : ℝ) :
    IsEpsDeltaConcentratedAt μ f x ε δ =
      (∫ y in (Metric.ball x δ)ᶜ, max |f y| 1 ∂μ < ε) := by
  rfl

/-- Characterization of `IsEpsDeltaConcentratedAt` via the complement-ball integral bound. -/
@[simp, grind =]
theorem isEpsDeltaConcentratedAt_iff {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {x : Ω} {ε δ : ℝ} :
    IsEpsDeltaConcentratedAt μ f x ε δ ↔
      ∫ y in (Metric.ball x δ)ᶜ, max |f y| 1 ∂μ < ε := by
  rfl

/-- Under a probability measure `μ`, Bochner integrability of `f : Ω → ℝ` implies Bochner
integrability of `y ↦ max |f y| 1`. -/
theorem integrable_max_abs_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun y ↦ max |f y| 1) μ := by
  exact hf.abs.sup (integrable_const (1 : ℝ))

/-- Under a probability measure `μ`, Bochner integrability of `f : Ω → ℝ` implies integrability of
`y ↦ max |f y| 1` on `(Metric.ball x δ)ᶜ`, certifying that `IsEpsDeltaConcentratedAt` never
evaluates a degenerate zero integral. -/
theorem integrableOn_max_abs_one {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (x : Ω) (δ : ℝ) :
    IntegrableOn (fun y ↦ max |f y| 1) (Metric.ball x δ)ᶜ μ := by
  exact (integrable_max_abs_one hf).integrableOn

/-- If `μ` is `f`-`ε`-`δ`-concentrated at `x` for a `μ`-integrable function `f` under a probability
measure `μ`, then the tail `L¹` integral `∫ y in (Metric.ball x δ)ᶜ, |f y| ∂μ` is strictly less
than `ε`. -/
theorem setIntegral_abs_lt_of_isEpsDeltaConcentratedAt {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {x : Ω} {ε δ : ℝ} (hf : Integrable f μ)
    (hcon : IsEpsDeltaConcentratedAt μ f x ε δ) :
    ∫ y in (Metric.ball x δ)ᶜ, |f y| ∂μ < ε := by
  have hmeas : MeasurableSet (Metric.ball x δ)ᶜ := Metric.isOpen_ball.measurableSet.compl
  have hle : ∫ y in (Metric.ball x δ)ᶜ, |f y| ∂μ ≤
      ∫ y in (Metric.ball x δ)ᶜ, max |f y| 1 ∂μ :=
    setIntegral_mono_on hf.abs.integrableOn (integrableOn_max_abs_one hf x δ) hmeas
      fun y _ ↦ le_max_left |f y| 1
  exact hle.trans_lt hcon

/-- If `μ` is `f`-`ε`-`δ`-concentrated at `x` for a `μ`-integrable function `f` under a probability
measure `μ`, then the tail probability `(μ (Metric.ball x δ)ᶜ).toReal` is strictly less than `ε`. -/
theorem toReal_measure_compl_ball_lt_of_isEpsDeltaConcentratedAt {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {x : Ω} {ε δ : ℝ} (hf : Integrable f μ)
    (hcon : IsEpsDeltaConcentratedAt μ f x ε δ) :
    (μ (Metric.ball x δ)ᶜ).toReal < ε := by
  have hmeas : MeasurableSet (Metric.ball x δ)ᶜ := Metric.isOpen_ball.measurableSet.compl
  have h1 : (μ (Metric.ball x δ)ᶜ).toReal = ∫ _ in (Metric.ball x δ)ᶜ, (1 : ℝ) ∂μ := by
    simp [Measure.real]
  rw [h1]
  have hle : ∫ _ in (Metric.ball x δ)ᶜ, (1 : ℝ) ∂μ ≤
      ∫ y in (Metric.ball x δ)ᶜ, max |f y| 1 ∂μ :=
    setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
      (integrableOn_max_abs_one hf x δ) hmeas fun y _ ↦ le_max_right |f y| 1
  exact hle.trans_lt hcon

/-- Predicate stating that the measure family `P` is `f`-concentrated at `x`: for every `ε > 0`
and `δ > 0`, there exists `θ : Θ` such that `P θ` is `f`-`ε`-`δ`-concentrated at `x`. -/
def IsConcentratedAt {Ω Θ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (f : Ω → ℝ) (x : Ω) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∃ θ : Θ, IsEpsDeltaConcentratedAt (P θ) f x ε δ

/-- Explicit unfolding of `IsConcentratedAt`. -/
theorem isConcentratedAt_def {Ω Θ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (f : Ω → ℝ) (x : Ω) :
    IsConcentratedAt P f x = ∀ ε > 0, ∀ δ > 0, ∃ θ : Θ, IsEpsDeltaConcentratedAt (P θ) f x ε δ := by
  rfl

/-- Quantifier characterization of `IsConcentratedAt`. -/
@[simp, grind =]
theorem isConcentratedAt_iff {Ω Θ : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {f : Ω → ℝ} {x : Ω} :
    IsConcentratedAt P f x ↔ ∀ ε > 0, ∀ δ > 0, ∃ θ : Θ, IsEpsDeltaConcentratedAt (P θ) f x ε δ := by
  rfl

end Concentration

/-! ### Pointwise Approximation and Sharpness Counterexamples -/

section Approximation

/-- Approximation property of concentrated stochastic relaxations: if `(P, f)` is a stochastic
relaxation, `P` is `f`-concentrated at `x`, and `f` is continuous at `x`, then
`stochasticRelaxation P f θ` approximates `f x` within any prescribed tolerance `γ > 0`. -/
theorem exists_abs_stochasticRelaxation_sub_lt {Ω Θ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {P : Θ → Measure Ω} {f : Ω → ℝ} {x : Ω}
    (hP : IsStochasticRelaxation P f) (hcon : IsConcentratedAt P f x)
    (hcont : ContinuousAt f x) :
    ∀ γ > 0, ∃ θ : Θ, |stochasticRelaxation P f θ - f x| < γ := by
  intro γ hγ
  have hγ3 : 0 < γ / 3 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (γ / 3) hγ3
  let ε : ℝ := min (γ / 3) (γ / (3 * (|f x| + 1)))
  have hfx_pos : 0 < |f x| + 1 := by positivity
  have hε_pos : 0 < ε := by positivity
  obtain ⟨θ, hθ⟩ := hcon ε hε_pos δ hδ_pos
  refine ⟨θ, ?_⟩
  have hprob : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure θ
  have hf : Integrable f (P θ) := hP.integrable θ
  have hB : MeasurableSet (Metric.ball x δ) := Metric.isOpen_ball.measurableSet
  have hBc : MeasurableSet (Metric.ball x δ)ᶜ := hB.compl
  have hdiff_int : Integrable (fun y ↦ f y - f x) (P θ) := hf.sub (integrable_const (f x))
  have hsplit : stochasticRelaxation P f θ - f x =
      (∫ y in Metric.ball x δ, (f y - f x) ∂(P θ)) +
        ∫ y in (Metric.ball x δ)ᶜ, (f y - f x) ∂(P θ) := by
    rw [integral_add_compl hB hdiff_int, integral_sub hf (integrable_const (f x)),
      ← stochasticRelaxation_def, integral_const, probReal_univ, one_smul]
  have hball_bound : |∫ y in Metric.ball x δ, (f y - f x) ∂(P θ)| ≤ γ / 3 := by
    have h1 : |∫ y in Metric.ball x δ, (f y - f x) ∂(P θ)| ≤
        ∫ y in Metric.ball x δ, |f y - f x| ∂(P θ) := abs_integral_le_integral_abs
    have h2 : ∫ y in Metric.ball x δ, |f y - f x| ∂(P θ) ≤
        ∫ _ in Metric.ball x δ, (γ / 3) ∂(P θ) := by
      refine setIntegral_mono_on hdiff_int.abs.integrableOn
        (integrable_const (γ / 3)).integrableOn hB fun y hy ↦ ?_
      simpa [Real.dist_eq] using (hδ hy).le
    have h3 : ∫ _ in Metric.ball x δ, (γ / 3) ∂(P θ) ≤ γ / 3 := by
      rw [setIntegral_const, smul_eq_mul]
      have hle_univ : (P θ).real (Metric.ball x δ) ≤ (P θ).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      rw [probReal_univ] at hle_univ
      nlinarith
    exact h1.trans (h2.trans h3)
  have hcompl_bound : |∫ y in (Metric.ball x δ)ᶜ, (f y - f x) ∂(P θ)| < 2 * (γ / 3) := by
    have h1 : |∫ y in (Metric.ball x δ)ᶜ, (f y - f x) ∂(P θ)| ≤
        ∫ y in (Metric.ball x δ)ᶜ, |f y - f x| ∂(P θ) := abs_integral_le_integral_abs
    have h2 : ∫ y in (Metric.ball x δ)ᶜ, |f y - f x| ∂(P θ) ≤
        (∫ y in (Metric.ball x δ)ᶜ, |f y| ∂(P θ)) +
          ∫ _ in (Metric.ball x δ)ᶜ, |f x| ∂(P θ) := by
      rw [← integral_add hf.abs.integrableOn (integrable_const |f x|).integrableOn]
      exact setIntegral_mono_on hdiff_int.abs.integrableOn
        (hf.abs.add (integrable_const |f x|)).integrableOn hBc
        fun y _ ↦ abs_sub (f y) (f x)
    have htail_f : ∫ y in (Metric.ball x δ)ᶜ, |f y| ∂(P θ) < γ / 3 :=
      (setIntegral_abs_lt_of_isEpsDeltaConcentratedAt hf hθ).trans_le (min_le_left _ _)
    have htail_m : ((P θ) (Metric.ball x δ)ᶜ).toReal < ε :=
      toReal_measure_compl_ball_lt_of_isEpsDeltaConcentratedAt hf hθ
    have htail_fx : ∫ _ in (Metric.ball x δ)ᶜ, |f x| ∂(P θ) < γ / 3 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hm_nonneg : 0 ≤ ((P θ) (Metric.ball x δ)ᶜ).toReal := ENNReal.toReal_nonneg
      have hε_le : ε ≤ γ / (3 * (|f x| + 1)) := min_le_right _ _
      have hmul1 : ((P θ) (Metric.ball x δ)ᶜ).toReal * |f x| ≤
          ((P θ) (Metric.ball x δ)ᶜ).toReal * (|f x| + 1) := by
        nlinarith
      have hmul2 : ((P θ) (Metric.ball x δ)ᶜ).toReal * (|f x| + 1) <
          ε * (|f x| + 1) := mul_lt_mul_of_pos_right htail_m hfx_pos
      have hmul3 : ε * (|f x| + 1) ≤ γ / 3 := by
        calc
          ε * (|f x| + 1) ≤ (γ / (3 * (|f x| + 1))) * (|f x| + 1) :=
            mul_le_mul_of_nonneg_right hε_le hfx_pos.le
          _ = γ / 3 := by
            field_simp [hfx_pos.ne']
      exact hmul1.trans_lt (hmul2.trans_le hmul3)
    linarith
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Sharpness counterexample showing that mere concentration of probability mass at `0` does not
imply approximation of `f 0`: for `f x = x ^ 2` and `P θ = (1 - θ) δ_0 + θ δ_{1/θ}` on
`θ ∈ (0, 1)`, `P θ ({0}ᶜ) = θ → 0`, yet `stochasticRelaxation P f θ = 1 / θ > 1 > 0 = f 0`. -/
theorem remark_approx_counterexample_quadratic :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let P : Set.Ioo (0 : ℝ) 1 → Measure ℝ := fun θ ↦
      ENNReal.ofReal (1 - θ.1) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal θ.1 • Measure.dirac (1 / θ.1)
    IsStochasticRelaxation P f ∧
      (∀ θ : Set.Ioo (0 : ℝ) 1, P θ ({0} : Set ℝ)ᶜ = ENNReal.ofReal θ.1) ∧
      (∀ ε > 0, ∀ δ > 0, ∃ θ : Set.Ioo (0 : ℝ) 1, (P θ (Metric.ball 0 δ)ᶜ).toReal < ε) ∧
      (∀ θ : Set.Ioo (0 : ℝ) 1, stochasticRelaxation P f θ = 1 / θ.1) ∧
      (∀ θ : Set.Ioo (0 : ℝ) 1, 1 < stochasticRelaxation P f θ) ∧
      ¬ ∃ θ : Set.Ioo (0 : ℝ) 1, |stochasticRelaxation P f θ - f 0| < 1 := by
  intro f P
  have hprob : ∀ θ : Set.Ioo (0 : ℝ) 1, IsProbabilityMeasure (P θ) := by
    intro θ
    refine ⟨?_⟩
    have h1 : 0 ≤ 1 - θ.1 := sub_nonneg.mpr θ.2.2.le
    have h2 : 0 ≤ θ.1 := θ.2.1.le
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add h1 h2, sub_add_cancel, ENNReal.ofReal_one]
  have hint : ∀ θ : Set.Ioo (0 : ℝ) 1, Integrable f (P θ) := by
    intro θ
    have hd0 : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp [f])
    have hd1 : Integrable f (Measure.dirac (1 / θ.1)) := integrable_dirac (by simp [f])
    exact (hd0.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hd1.smul_measure ENNReal.ofReal_ne_top)
  have hcompl : ∀ θ : Set.Ioo (0 : ℝ) 1, P θ ({0} : Set ℝ)ᶜ = ENNReal.ofReal θ.1 := by
    intro θ
    have hmem0 : (0 : ℝ) ∉ ({0} : Set ℝ)ᶜ := by simp
    have hmem1 : θ.1⁻¹ ∈ ({0} : Set ℝ)ᶜ := inv_ne_zero θ.2.1.ne'
    have hmeas : MeasurableSet ({0} : Set ℝ)ᶜ := (measurableSet_singleton (0 : ℝ)).compl
    simp [P, add_apply, smul_apply, Measure.dirac_apply' _ hmeas, hmem0, hmem1]
  have hball : ∀ ε > 0, ∀ δ > 0, ∃ θ : Set.Ioo (0 : ℝ) 1,
      (P θ (Metric.ball 0 δ)ᶜ).toReal < ε := by
    intro ε hε δ hδ
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨⟨t, ht0, ht1⟩, ?_⟩
    have hsub : (Metric.ball (0 : ℝ) δ)ᶜ ⊆ ({0} : Set ℝ)ᶜ := by
      refine Set.compl_subset_compl.mpr ?_
      rw [Set.singleton_subset_iff]
      exact Metric.mem_ball_self hδ
    have hm_le : P ⟨t, ht0, ht1⟩ (Metric.ball 0 δ)ᶜ ≤ ENNReal.ofReal t :=
      (measure_mono hsub).trans_eq (hcompl ⟨t, ht0, ht1⟩)
    have htoReal : (P ⟨t, ht0, ht1⟩ (Metric.ball 0 δ)ᶜ).toReal ≤ t := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_le
      simpa [ENNReal.toReal_ofReal ht0.le] using this
    have ht_lt : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    exact htoReal.trans_lt ht_lt
  have hexp : ∀ θ : Set.Ioo (0 : ℝ) 1, stochasticRelaxation P f θ = 1 / θ.1 := by
    intro θ
    have hd0 : Integrable f (ENNReal.ofReal (1 - θ.1) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp [f])).smul_measure ENNReal.ofReal_ne_top
    have hd1 : Integrable f (ENNReal.ofReal θ.1 • Measure.dirac (1 / θ.1)) :=
      (integrable_dirac (by simp [f])).smul_measure ENNReal.ofReal_ne_top
    rw [stochasticRelaxation_def]
    change ∫ x, f x ∂(ENNReal.ofReal (1 - θ.1) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal θ.1 • Measure.dirac (1 / θ.1)) = 1 / θ.1
    rw [integral_add_measure hd0 hd1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [f, smul_eq_mul, ENNReal.toReal_ofReal θ.2.1.le, sq, mul_zero, zero_add]
    have hθ_ne : θ.1 ≠ 0 := θ.2.1.ne'
    field_simp [hθ_ne]
  have hgt1 : ∀ θ : Set.Ioo (0 : ℝ) 1, 1 < stochasticRelaxation P f θ := by
    intro θ
    rw [hexp θ]
    exact (one_lt_div θ.2.1).mpr θ.2.2
  refine ⟨?_, hcompl, hball, hexp, hgt1, ?_⟩
  · rw [isStochasticRelaxation_iff]
    exact ⟨hprob, hint⟩
  · rintro ⟨θ, hθ⟩
    have hf0 : f 0 = 0 := by simp [f]
    have hgt := hgt1 θ
    rw [hf0, sub_zero] at hθ
    have := (le_abs_self _).trans_lt hθ
    linarith

/-- Sharpness counterexample showing that arbitrarily small tail `L¹` norm outside `0` does not
imply approximation of `f 0` without controlling tail probability mass: for
`f x = -Real.exp (-(x ^ 2))` and `P θ = Measure.dirac θ` on `θ ∈ (1, ∞)`,
`∫ y in {0}ᶜ, |f y| ∂(P θ) = Real.exp (-(θ ^ 2))` can be made arbitrarily small, yet
`stochasticRelaxation P f θ = -Real.exp (-(θ ^ 2)) > -Real.exp (-1) > -1 = f 0`. -/
theorem remark_approx_counterexample_neg_exp :
    let f : ℝ → ℝ := fun x ↦ -Real.exp (-(x ^ 2))
    let P : Set.Ioi (1 : ℝ) → Measure ℝ := fun θ ↦ Measure.dirac θ.1
    IsStochasticRelaxation P f ∧
      (∀ ε > 0, ∃ θ : Set.Ioi (1 : ℝ), ∫ y in ({0} : Set ℝ)ᶜ, |f y| ∂(P θ) < ε) ∧
      (∀ θ : Set.Ioi (1 : ℝ), stochasticRelaxation P f θ = -Real.exp (-(θ.1 ^ 2))) ∧
      (∀ θ : Set.Ioi (1 : ℝ), -Real.exp (-1) < stochasticRelaxation P f θ) ∧
      f 0 = -1 ∧
      ¬ ∃ θ : Set.Ioi (1 : ℝ), |stochasticRelaxation P f θ - f 0| < 1 - Real.exp (-1) := by
  intro f P
  have hSR : IsStochasticRelaxation P f := by
    rw [isStochasticRelaxation_iff]
    refine ⟨fun _ ↦ inferInstance, fun θ ↦ integrable_dirac ?_⟩
    simp [f]
  have htail : ∀ ε > 0, ∃ θ : Set.Ioi (1 : ℝ), ∫ y in ({0} : Set ℝ)ᶜ, |f y| ∂(P θ) < ε := by
    intro ε hε
    let t : ℝ := max 2 (1 - Real.log ε)
    have ht_gt1 : (1 : ℝ) < t := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
    refine ⟨⟨t, ht_gt1⟩, ?_⟩
    have ht_ne : t ≠ 0 := by linarith
    have ht_mem : t ∈ ({0} : Set ℝ)ᶜ := ht_ne
    have hmeas : MeasurableSet ({0} : Set ℝ)ᶜ := (measurableSet_singleton (0 : ℝ)).compl
    change ∫ y in ({0} : Set ℝ)ᶜ, |f y| ∂(Measure.dirac t) < ε
    rw [← integral_indicator hmeas, integral_dirac, Set.indicator_of_mem ht_mem]
    simp only [f, abs_neg, abs_of_pos (Real.exp_pos _)]
    have ht_sq : t ≤ t ^ 2 := by nlinarith [ht_gt1]
    have hlog : -(t ^ 2) < Real.log ε := by
      have hle : 1 - Real.log ε ≤ t := le_max_right 2 _
      linarith
    simpa [Real.exp_log hε] using Real.exp_lt_exp.mpr hlog
  have hexp : ∀ θ : Set.Ioi (1 : ℝ), stochasticRelaxation P f θ = -Real.exp (-(θ.1 ^ 2)) := by
    intro θ
    rw [stochasticRelaxation_def]
    exact integral_dirac f θ.1
  have hgt : ∀ θ : Set.Ioi (1 : ℝ), -Real.exp (-1) < stochasticRelaxation P f θ := by
    intro θ
    rw [hexp θ]
    have h1 : (1 : ℝ) < θ.1 := θ.2
    have hsq : -(θ.1 ^ 2) < -1 := by nlinarith
    exact neg_lt_neg (Real.exp_lt_exp.mpr hsq)
  have hf0 : f 0 = -1 := by simp [f]
  refine ⟨hSR, htail, hexp, hgt, hf0, ?_⟩
  rintro ⟨θ, hθ⟩
  have hgtθ := hgt θ
  rw [hf0] at hθ
  have hsub : 1 - Real.exp (-1) < stochasticRelaxation P f θ - -1 := by linarith
  have habs : stochasticRelaxation P f θ - -1 ≤ |stochasticRelaxation P f θ - -1| :=
    le_abs_self _
  linarith

end Approximation

/-! ### Codomain Consistency and Uniqueness of the Minimizing Measure -/

section ConsistencyAndMinimizerUniqueness

/-- Consistency theorem: if `(P, f)` is a stochastic relaxation, `xStar` is the unique global
minimizer of `f`, `f` is continuous at `xStar`, and `P` is `f`-concentrated at `xStar`, then
`(P, f)` is `f`-consistent at `xStar`. -/
theorem isConsistentAt_of_isConcentratedAt {Ω Θ : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {P : Θ → Measure Ω} {f : Ω → ℝ} {xStar : Ω}
    (hP : IsStochasticRelaxation P f) (hmin : IsUniqueGlobalMin f xStar)
    (hcont : ContinuousAt f xStar) (hcon : IsConcentratedAt P f xStar) :
    IsConsistentAt P f xStar := by
  rw [isConsistentAt_iff]
  intro x hx
  have hγ : 0 < f x - f xStar := sub_pos.mpr (hmin x hx)
  obtain ⟨θ, hθ⟩ := exists_abs_stochasticRelaxation_sub_lt hP hcon hcont (f x - f xStar) hγ
  refine ⟨θ, ?_⟩
  have hle : stochasticRelaxation P f θ - f xStar ≤ |stochasticRelaxation P f θ - f xStar| :=
    le_abs_self _
  linarith

/-- Under the hypotheses of the consistency theorem, any global minimizer `θStar` of
`stochasticRelaxation P f` achieves the exact optimal value `f xStar`. -/
theorem stochasticRelaxation_eq_of_isMinOn {Ω Θ : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : Θ → Measure Ω} {f : Ω → ℝ} {xStar : Ω} {θStar : Θ}
    (hP : IsStochasticRelaxation P f) (hmin : IsUniqueGlobalMin f xStar)
    (hcont : ContinuousAt f xStar) (hcon : IsConcentratedAt P f xStar)
    (hθStar : IsMinOn (stochasticRelaxation P f) Set.univ θStar) :
    stochasticRelaxation P f θStar = f xStar := by
  have hlow : f xStar ≤ stochasticRelaxation P f θStar :=
    le_stochasticRelaxation_of_isUniqueGlobalMin hP hmin θStar
  refine le_antisymm ?_ hlow
  by_contra hnotle
  push Not at hnotle
  have hγ : 0 < stochasticRelaxation P f θStar - f xStar := sub_pos.mpr hnotle
  obtain ⟨θ, hθ⟩ := exists_abs_stochasticRelaxation_sub_lt hP hcon hcont
    (stochasticRelaxation P f θStar - f xStar) hγ
  have hle : stochasticRelaxation P f θStar ≤ stochasticRelaxation P f θ :=
    hθStar (Set.mem_univ θ)
  have habs : stochasticRelaxation P f θ - f xStar ≤ |stochasticRelaxation P f θ - f xStar| :=
    le_abs_self _
  linarith

/-- Under the hypotheses of the consistency theorem, if `θStar` minimizes
`stochasticRelaxation P f` globally, then `P θStar` is the Dirac measure `Measure.dirac xStar`. -/
theorem eq_dirac_of_isMinOn_stochasticRelaxation {Ω Θ : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : Θ → Measure Ω} {f : Ω → ℝ} {xStar : Ω} {θStar : Θ}
    (hP : IsStochasticRelaxation P f) (hmin : IsUniqueGlobalMin f xStar)
    (hcont : ContinuousAt f xStar) (hcon : IsConcentratedAt P f xStar)
    (hθStar : IsMinOn (stochasticRelaxation P f) Set.univ θStar) :
    P θStar = Measure.dirac xStar := by
  have hval : stochasticRelaxation P f θStar = f xStar :=
    stochasticRelaxation_eq_of_isMinOn hP hmin hcont hcon hθStar
  have hprob : IsProbabilityMeasure (P θStar) := hP.isProbabilityMeasure θStar
  have hf : Integrable f (P θStar) := hP.integrable θStar
  have hg_int : Integrable (fun y ↦ f y - f xStar) (P θStar) :=
    hf.sub (integrable_const (f xStar))
  have hg_nonneg : 0 ≤ fun y ↦ f y - f xStar := fun y ↦ sub_nonneg.mpr (hmin.le y)
  have hg_zero : ∫ y, (f y - f xStar) ∂(P θStar) = 0 := by
    rw [integral_sub hf (integrable_const (f xStar)), ← stochasticRelaxation_def, hval]
    simp
  have hae_zero : (fun y ↦ f y - f xStar) =ᵐ[P θStar] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_zero
  have hae_eq : ∀ᵐ y ∂(P θStar), y = xStar := by
    filter_upwards [hae_zero] with y hy
    exact hmin.eq_of_le (sub_eq_zero.mp hy).le
  have hcompl_zero : P θStar ({xStar} : Set Ω)ᶜ = 0 := by
    rw [ae_iff] at hae_eq
    exact hae_eq
  ext A hA
  rw [Measure.dirac_apply' xStar hA]
  by_cases hxA : xStar ∈ A
  · have hAc_sub : Aᶜ ⊆ ({xStar} : Set Ω)ᶜ := by
      intro y hy hxy
      exact hy (hxy ▸ hxA)
    have hAc_zero : P θStar Aᶜ = 0 := measure_mono_null hAc_sub hcompl_zero
    have hsum : P θStar A + P θStar Aᶜ = 1 := by
      simpa using measure_add_measure_compl hA (μ := P θStar)
    rw [hAc_zero, add_zero] at hsum
    simp [hxA, hsum]
  · have hA_sub : A ⊆ ({xStar} : Set Ω)ᶜ := by
      intro y hy hxy
      exact hxA (hxy ▸ hy)
    have hA_zero : P θStar A = 0 := measure_mono_null hA_sub hcompl_zero
    simp [hxA, hA_zero]

/-- Under the hypotheses of the consistency theorem, a parameter `θStar` globally minimizes
`stochasticRelaxation P f` if and only if `P θStar = Measure.dirac xStar`. -/
theorem isMinOn_stochasticRelaxation_iff_eq_dirac {Ω Θ : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {P : Θ → Measure Ω} {f : Ω → ℝ} {xStar : Ω} {θStar : Θ}
    (hP : IsStochasticRelaxation P f) (hmin : IsUniqueGlobalMin f xStar)
    (hcont : ContinuousAt f xStar) (hcon : IsConcentratedAt P f xStar) :
    IsMinOn (stochasticRelaxation P f) Set.univ θStar ↔ P θStar = Measure.dirac xStar := by
  constructor
  · exact eq_dirac_of_isMinOn_stochasticRelaxation hP hmin hcont hcon
  · intro hdirac θ _
    rw [hP.stochasticRelaxation_eq_of_dirac hdirac]
    exact le_stochasticRelaxation_of_isUniqueGlobalMin hP hmin θ

/-- Any two global minimizers of `stochasticRelaxation P f` induce the same Dirac measure
`Measure.dirac xStar`. -/
theorem unique_measure_of_isMinOn_stochasticRelaxation {Ω Θ : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {P : Θ → Measure Ω} {f : Ω → ℝ} {xStar : Ω} {θ₁ θ₂ : Θ}
    (hP : IsStochasticRelaxation P f) (hmin : IsUniqueGlobalMin f xStar)
    (hcont : ContinuousAt f xStar) (hcon : IsConcentratedAt P f xStar)
    (hθ₁ : IsMinOn (stochasticRelaxation P f) Set.univ θ₁)
    (hθ₂ : IsMinOn (stochasticRelaxation P f) Set.univ θ₂) :
    P θ₁ = Measure.dirac xStar ∧ P θ₂ = Measure.dirac xStar := by
  exact ⟨eq_dirac_of_isMinOn_stochasticRelaxation hP hmin hcont hcon hθ₁,
    eq_dirac_of_isMinOn_stochasticRelaxation hP hmin hcont hcon hθ₂⟩

/-- When the measure parameterization `P : Θ → Measure Ω` is injective, the global minimizer of
`stochasticRelaxation P f` (if it exists) is unique in `Θ`. -/
theorem eq_of_isMinOn_stochasticRelaxation_of_injective {Ω Θ : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {P : Θ → Measure Ω} {f : Ω → ℝ} {xStar : Ω} {θ₁ θ₂ : Θ}
    (hP : IsStochasticRelaxation P f) (hmin : IsUniqueGlobalMin f xStar)
    (hcont : ContinuousAt f xStar) (hcon : IsConcentratedAt P f xStar)
    (hinj : Function.Injective P)
    (hθ₁ : IsMinOn (stochasticRelaxation P f) Set.univ θ₁)
    (hθ₂ : IsMinOn (stochasticRelaxation P f) Set.univ θ₂) :
    θ₁ = θ₂ := by
  obtain ⟨h₁, h₂⟩ := unique_measure_of_isMinOn_stochasticRelaxation hP hmin hcont hcon hθ₁ hθ₂
  exact hinj (h₁.trans h₂.symm)

end ConsistencyAndMinimizerUniqueness

/-! ### Rastrigin and Isotropic Gaussian Consistency Benchmark -/

section RastriginConsistency

/-- Quadratic growth upper bound on `max |rastrigin a ξ (σ • z)| 1` for `0 ≤ σ ≤ 1`. -/
private theorem max_abs_rastrigin_smul_le {n : ℕ} (a ξ : Fin n → ℝ)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (z : EuclideanSpace ℝ (Fin n)) :
    max |rastrigin a ξ (σ • z)| 1 ≤ ‖z‖ ^ 2 + (∑ j : Fin n, |a j|) + 1 := by
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnorm_nonneg : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  refine max_le ?_ (by linarith)
  rw [rastrigin_def]
  have h1 : |‖σ • z‖ ^ 2 - ∑ j : Fin n, a j * Real.cos (ξ j * (σ • z) j)| ≤
      ‖σ • z‖ ^ 2 + |∑ j : Fin n, a j * Real.cos (ξ j * (σ • z) j)| := by
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)])
  have h2 : ‖σ • z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ0, mul_pow]
    have hsq : σ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h3 : |∑ j : Fin n, a j * Real.cos (ξ j * (σ • z) j)| ≤ ∑ j : Fin n, |a j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith

/-- The joint mean-and-scale isotropic Gaussian family
`(θ, σ) ↦ isotropicGaussian θ σ` on `EuclideanSpace ℝ (Fin n) × Set.Ioi (0 : ℝ)` forms a valid
stochastic relaxation of `rastrigin a ξ`. -/
theorem isStochasticRelaxation_isotropicGaussian_prod_rastrigin {n : ℕ} (a ξ : Fin n → ℝ) :
    IsStochasticRelaxation
      (fun p : EuclideanSpace ℝ (Fin n) × Set.Ioi (0 : ℝ) ↦ isotropicGaussian p.1 p.2.1)
      (rastrigin a ξ) := by
  rw [isStochasticRelaxation_iff]
  exact ⟨fun _ ↦ inferInstance, fun p ↦ integrable_rastrigin_isotropicGaussian a ξ p.1 p.2.1⟩

/-- When all amplitudes `a j` are nonnegative, the origin `0` is the strict unique global
minimizer of `rastrigin a ξ`. -/
theorem isUniqueGlobalMin_rastrigin {n : ℕ} {a ξ : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    IsUniqueGlobalMin (rastrigin a ξ) 0 := by
  rw [isUniqueGlobalMin_iff]
  intro x hx
  exact rastrigin_zero_lt_of_ne_zero ha hx

/-- The isotropic Gaussian family `(θ, σ) ↦ isotropicGaussian θ σ` (`σ > 0`) is
`rastrigin a ξ`-concentrated at the origin `0` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isConcentratedAt_isotropicGaussian_rastrigin {n : ℕ} (a ξ : Fin n → ℝ) :
    IsConcentratedAt
      (fun p : EuclideanSpace ℝ (Fin n) × Set.Ioi (0 : ℝ) ↦ isotropicGaussian p.1 p.2.1)
      (rastrigin a ξ) 0 := by
  rw [isConcentratedAt_iff]
  intro ε hε δ hδ
  let μ₀ : Measure (EuclideanSpace ℝ (Fin n)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 δ
  have hBc : MeasurableSet Bᶜ := Metric.isOpen_ball.measurableSet.compl
  let σ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hσ_pos : ∀ k : ℕ, 0 < σ k := fun k ↦ by positivity
  have hσ_le_one : ∀ k : ℕ, σ k ≤ 1 := by
    intro k
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max |rastrigin a ξ y| 1
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k z ↦ Bᶜ.indicator g (σ k • z)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ 2 + (∑ j : Fin n, |a j|) + 1
  have hg_meas : Measurable g :=
    ((continuous_rastrigin a ξ).abs.max continuous_const).measurable
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ₀ := by
    intro k
    have hsmul : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ σ k • z) := by fun_prop
    exact ((hg_meas.indicator hBc).comp hsmul).aestronglyMeasurable
  have hbound_int : Integrable bound μ₀ := by
    have hgauss : IsGaussian μ₀ := by
      change IsGaussian (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      rw [← isotropicGaussian_zero_one]
      exact isGaussian_isotropicGaussian 0 1
    have hprob : IsProbabilityMeasure μ₀ := by
      change IsProbabilityMeasure (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))
      rw [← isotropicGaussian_zero_one]
      infer_instance
    have hnorm2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) μ₀ :=
      (IsGaussian.memLp_two_id (μ := μ₀)).integrable_norm_pow (by norm_num)
    exact (hnorm2.add (integrable_const _)).add (integrable_const _)
  have hF_bound : ∀ k : ℕ, ∀ᵐ z ∂μ₀, ‖F k z‖ ≤ bound z := by
    intro k
    refine Eventually.of_forall fun z ↦ ?_
    by_cases hz : σ k • z ∈ Bᶜ
    · simp only [F, Set.indicator_of_mem hz, Real.norm_eq_abs]
      have hg_pos : 0 ≤ g (σ k • z) := le_trans zero_le_one (le_max_right _ _)
      rw [abs_of_nonneg hg_pos]
      exact max_abs_rastrigin_smul_le a ξ (hσ_pos k).le (hσ_le_one k) z
    · simp only [F, Set.indicator_of_notMem hz, norm_zero]
      have hsum_nonneg : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hnorm_nonneg : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
      linarith
  have hF_tendsto : ∀ᵐ z ∂μ₀, Tendsto (fun k ↦ F k z) atTop (𝓝 0) := by
    refine Eventually.of_forall fun z ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (‖z‖ / δ)
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    have hnotmem : σ k • z ∉ Bᶜ := by
      rw [Set.mem_compl_iff, not_not]
      change dist (σ k • z) 0 < δ
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hσ_pos k)]
      have hk_gt : ‖z‖ / δ < (k : ℝ) + 1 := by
        have hKk : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have hdenom_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hmul : ‖z‖ < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hk_gt
      change (1 / ((k : ℝ) + 1)) * ‖z‖ < δ
      rw [one_div_mul_eq_div]
      exact (div_lt_iff₀ hdenom_pos).mpr (by linarith)
    simp [F, Set.indicator_of_notMem hnotmem]
  have htendsto : Tendsto (fun k ↦ ∫ z, F k z ∂μ₀) atTop (𝓝 (∫ _ : EuclideanSpace ℝ (Fin n),
      (0 : ℝ) ∂μ₀)) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_tendsto
  rw [integral_zero] at htendsto
  have hev : ∀ᶠ k in atTop, ∫ z, F k z ∂μ₀ < ε := (tendsto_order.mp htendsto).2 ε hε
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨(0, ⟨σ k, hσ_pos k⟩), ?_⟩
  rw [isEpsDeltaConcentratedAt_iff, isotropicGaussian_eq_scaledTranslatedMeasure 0 (hσ_pos k).le,
    ← integral_indicator hBc, integral_scaledTranslatedMeasure]
  simpa [F, g, B, add_zero] using hk

/-- When all amplitudes `a j` are nonnegative, the isotropic Gaussian relaxation
`(θ, σ) ↦ isotropicGaussian θ σ` (`σ > 0`) of `rastrigin a ξ` is codomain-consistent at `0`. -/
theorem isConsistentAt_isotropicGaussian_rastrigin {n : ℕ} {a ξ : Fin n → ℝ}
    (ha : ∀ j, 0 ≤ a j) :
    IsConsistentAt
      (fun p : EuclideanSpace ℝ (Fin n) × Set.Ioi (0 : ℝ) ↦ isotropicGaussian p.1 p.2.1)
      (rastrigin a ξ) 0 := by
  exact isConsistentAt_of_isConcentratedAt
    (isStochasticRelaxation_isotropicGaussian_prod_rastrigin a ξ)
    (isUniqueGlobalMin_rastrigin ha)
    (continuous_rastrigin a ξ).continuousAt
    (isConcentratedAt_isotropicGaussian_rastrigin a ξ)

/-- Joint verification on `EuclideanSpace ℝ (Fin n)` that for positive amplitudes
`ha : ∀ j, 0 < a j`, the Rastrigin objective `rastrigin a ξ` and isotropic Gaussian family
`p ↦ isotropicGaussian p.1 p.2.1` satisfy all hypotheses and the conclusion of the codomain
consistency theorem at `0`. -/
theorem rastrigin_isotropicGaussian_consistency {n : ℕ} {a ξ : Fin n → ℝ}
    (ha : ∀ j, 0 < a j) :
    let P : EuclideanSpace ℝ (Fin n) × Set.Ioi (0 : ℝ) → Measure (EuclideanSpace ℝ (Fin n)) :=
      fun p ↦ isotropicGaussian p.1 p.2.1
    IsStochasticRelaxation P (rastrigin a ξ) ∧
      IsUniqueGlobalMin (rastrigin a ξ) 0 ∧
      ContinuousAt (rastrigin a ξ) 0 ∧
      IsConcentratedAt P (rastrigin a ξ) 0 ∧
      IsConsistentAt P (rastrigin a ξ) 0 := by
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ (ha j).le
  exact ⟨isStochasticRelaxation_isotropicGaussian_prod_rastrigin a ξ,
    isUniqueGlobalMin_rastrigin ha_nonneg,
    (continuous_rastrigin a ξ).continuousAt,
    isConcentratedAt_isotropicGaussian_rastrigin a ξ,
    isConsistentAt_isotropicGaussian_rastrigin ha_nonneg⟩

end RastriginConsistency

end Papers.arxiv_2011_06064
