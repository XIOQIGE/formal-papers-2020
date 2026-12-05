module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven A. Frank, Frank J. Bruggeman, "The
   fundamental equations of change in statistical ensembles and biological populations",
   arXiv:2010.14544 (v1), https://arxiv.org/abs/2010.14544v1, DOI:
   https://doi.org/10.3390/e22121395. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.WeightedPerplexity
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Discrete Price Equation, Covariance Equivalence, and Canonical Conservation

This module formalizes the discrete ensemble framework from Steven A. Frank and Frank J. Bruggeman,
*The fundamental equations of change in statistical ensembles and biological populations*
(`arXiv:2010.14544v1`), connecting finite population averages and surprisal to canonical Shannon
entropy (`InformationTheory.pmfShannonEntropyReal`, `InformationTheory.shannonEntropyReal`) and
measure-theoretic covariance (`ProbabilityTheory.covariance`, `ProbabilityTheory.variance`),
establishing the abstract Price equation, the covariance equivalence for Fisher's average excess in
fitness, and the canonical probability-conservation Price equation.

## Main declarations

- `Papers.arxiv_2010_14544.discreteMean`: finite population average $\bar{z} = \sum_i p_i z_i$.
- `Papers.arxiv_2010_14544.discreteMean_eq_integral_toMeasure`,
  `Papers.arxiv_2010_14544.discreteMean_surprisal_eq_pmfShannonEntropyReal`,
  `Papers.arxiv_2010_14544.integral_surprisal_eq_shannonEntropyReal`: bridges between finite sums,
  `PMF.toMeasure` integrals, surprisal, and Shannon entropy.
- `Papers.arxiv_2010_14544.fitnessExcess`: Fisher's average excess in fitness
  $\phi_i = \Delta p_i / p_i$.
- `Papers.arxiv_2010_14544.price_equation`, `Papers.arxiv_2010_14544.price_equation_integral`,
  `Papers.arxiv_2010_14544.dot_eq_covariance_fitnessExcess`,
  `Papers.arxiv_2010_14544.price_equation_covariance`: abstract discrete Price equation and its
  covariance formulation.
- `Papers.arxiv_2010_14544.canonical_price_equation_discrete`,
  `Papers.arxiv_2010_14544.canonical_price_equation_variance`: canonical conservation-law form of
  the discrete Price equation when $\mathbf{z} \equiv \boldsymbol{\phi}$ along a three-step
  probability trajectory.
- `Papers.arxiv_2010_14544.exists_price_equation_nontrivial`,
  `Papers.arxiv_2010_14544.exists_dot_ne_covariance_without_support`: non-vacuity and sharpness
  witnesses.

## Source correspondence

In `natPhys.tex`:
- Line 80 (surprisal mean equals Shannon entropy):
  `discreteMean_surprisal_eq_pmfShannonEntropyReal`, `integral_surprisal_eq_shannonEntropyReal`.
- Lines 104--111 (, abstract Price equation):
  `discreteMean`, `price_equation`, `price_equation_integral`.
- Line 114 (Fisher's average excess $\phi_i = \Delta p_i / p_i$ and $\Delta \mathbf{p} \cdot
  \mathbf{z} = \mathrm{Cov}(\boldsymbol{\phi}, \mathbf{z})$):
  `fitnessExcess`, `dot_eq_covariance_fitnessExcess`, `price_equation_covariance`.
- Lines 118--122 (, canonical conservation Price equation):
  `mean_fitnessExcess_eq_zero`, `canonical_price_equation_discrete`,
  `canonical_price_equation_variance`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2010_14544

section DiscreteMeanAndEntropy

variable {X : Type*}

/-- The population average $\bar{z} = \mathbf{p} \cdot \mathbf{z} = \sum_i p_i z_i$ of an
observable $z$ with respect to weights $p$ on a finite index type $X$. -/
@[expose] def discreteMean [Fintype X] (p z : X → ℝ) : ℝ :=
  ∑ i : X, p i * z i

/-- Definitional unfolding of `discreteMean`. -/
lemma discreteMean_def [Fintype X] (p z : X → ℝ) :
    discreteMean p z = ∑ i : X, p i * z i :=
  rfl

/-- Evaluation of `discreteMean` for a constant observable on a probability distribution. -/
lemma discreteMean_const [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (c : ℝ) :
    discreteMean p (fun _ ↦ c) = c := by
  rw [discreteMean_def, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- The finite population average `discreteMean p z` equals the Lebesgue integral of `z` against
the probability measure `hp.toPMF.toMeasure`. -/
lemma discreteMean_eq_integral_toMeasure [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) (z : X → ℝ) :
    discreteMean p z = ∫ i, z i ∂(hp.toPMF.toMeasure) := by
  rw [PMF.integral_eq_sum, discreteMean_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, hp.toReal_toPMF_apply]

/-- The population average of the surprisal $I_i = -\ln p_i$ under a finite probability
distribution `p` equals the canonical real Shannon entropy `pmfShannonEntropyReal hp.toPMF`. -/
theorem discreteMean_surprisal_eq_pmfShannonEntropyReal [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) :
    discreteMean p (fun i ↦ surprisal (p i)) = pmfShannonEntropyReal hp.toPMF := by
  rw [discreteMean_def, pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [surprisal_def, hp.toReal_toPMF_apply, Real.negMulLog]
  ring

/-- On a finite measurable space with measurable singletons, the expectation of the surprisal
$-\ln p_i$ under `hp.toPMF.toMeasure` equals `shannonEntropyReal hp.toPMF.toMeasure`. -/
theorem integral_surprisal_eq_shannonEntropyReal [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) :
    ∫ i, surprisal (p i) ∂(hp.toPMF.toMeasure) = shannonEntropyReal hp.toPMF.toMeasure := by
  rw [← discreteMean_eq_integral_toMeasure hp, discreteMean_surprisal_eq_pmfShannonEntropyReal hp,
    shannonEntropyReal_toMeasure]

end DiscreteMeanAndEntropy

section FiniteCovarianceHelpers

variable {X : Type*}

private lemma measurable_of_finite [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ℝ) : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma memLp_two_toPMF_toMeasure [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) (f : X → ℝ) :
    MemLp f 2 hp.toPMF.toMeasure := by
  have hm : AEStronglyMeasurable f hp.toPMF.toMeasure :=
    (measurable_of_finite f).aestronglyMeasurable
  let C : ℝ := ∑ i : X, |f i|
  refine MemLp.of_bound hm C (ae_of_all _ fun i ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ i)

private lemma covariance_toPMF_toMeasure_eq_sub [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) (f g : X → ℝ) :
    cov[f, g; hp.toPMF.toMeasure] =
      discreteMean p (fun i ↦ f i * g i) - discreteMean p f * discreteMean p g := by
  have hf : MemLp f 2 hp.toPMF.toMeasure := memLp_two_toPMF_toMeasure hp f
  have hg : MemLp g 2 hp.toPMF.toMeasure := memLp_two_toPMF_toMeasure hp g
  rw [covariance_eq_sub hf hg, discreteMean_eq_integral_toMeasure hp,
    discreteMean_eq_integral_toMeasure hp, discreteMean_eq_integral_toMeasure hp]
  rfl

end FiniteCovarianceHelpers

section PriceEquationAndCovariance

variable {X : Type*}

/-- Fisher's average excess in fitness $\phi_i = \Delta p_i / p_i = (p'_i - p_i) / p_i$ for a
transition from distribution $p$ to distribution $p'$. -/
@[expose] noncomputable def fitnessExcess (p p' : X → ℝ) (i : X) : ℝ :=
  (p' i - p i) / p i

/-- Definitional unfolding of `fitnessExcess`. -/
lemma fitnessExcess_def (p p' : X → ℝ) :
    fitnessExcess p p' = fun i ↦ (p' i - p i) / p i :=
  rfl

/-- Pointwise evaluation of `fitnessExcess`. -/
@[simp]
lemma fitnessExcess_apply (p p' : X → ℝ) (i : X) :
    fitnessExcess p p' i = (p' i - p i) / p i :=
  rfl

/-- Under absolute continuity $p_i = 0 \implies p'_i = 0$, multiplying Fisher's average excess by
$p_i$ recovers $\Delta p_i = p'_i - p_i$. -/
lemma mul_fitnessExcess_eq_sub {p p' : X → ℝ} (hsupp : ∀ i, p i = 0 → p' i = 0) (i : X) :
    p i * fitnessExcess p p' i = p' i - p i := by
  by_cases hpi : p i = 0
  · rw [hpi, zero_mul, hsupp i hpi, sub_self]
  · rw [fitnessExcess_apply, mul_div_cancel₀ _ hpi]

/-- Abstract discrete Price equation:
$\Delta \bar{z} = \Delta \mathbf{p} \cdot \mathbf{z} + \mathbf{p}' \cdot \Delta \mathbf{z}$. -/
theorem price_equation [Fintype X] (p p' z z' : X → ℝ) :
    discreteMean p' z' - discreteMean p z =
      (∑ i : X, (p' i - p i) * z i) + discreteMean p' (fun i ↦ z' i - z i) := by
  simp only [discreteMean_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Measure-integral form of the abstract discrete Price equation for finite probability
distributions `p` and `p'`. -/
theorem price_equation_integral [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {p p' : X → ℝ} (hp : IsProbDist p) (hp' : IsProbDist p') (z z' : X → ℝ) :
    (∫ i, z' i ∂(hp'.toPMF.toMeasure)) - (∫ i, z i ∂(hp.toPMF.toMeasure)) =
      (∑ i : X, (p' i - p i) * z i) + ∫ i, (z' i - z i) ∂(hp'.toPMF.toMeasure) := by
  rw [← discreteMean_eq_integral_toMeasure hp', ← discreteMean_eq_integral_toMeasure hp,
    ← discreteMean_eq_integral_toMeasure hp', price_equation]

/-- Total probability conservation implies that the population mean $\bar{\phi}$ of Fisher's
average excess vanishes whenever every state present under $p'$ has positive initial probability
under $p$. -/
theorem mean_fitnessExcess_eq_zero [Fintype X] {p p' : X → ℝ} (hp : IsProbDist p)
    (hp' : IsProbDist p') (hsupp : ∀ i, p i = 0 → p' i = 0) :
    discreteMean p (fitnessExcess p p') = 0 := by
  rw [discreteMean_def]
  calc ∑ i : X, p i * fitnessExcess p p' i
      = ∑ i : X, (p' i - p i) :=
          Finset.sum_congr rfl fun i _ ↦ mul_fitnessExcess_eq_sub hsupp i
    _ = (∑ i : X, p' i) - ∑ i : X, p i := by rw [Finset.sum_sub_distrib]
    _ = 1 - 1 := by rw [hp'.sum_eq_one, hp.sum_eq_one]
    _ = 0 := sub_self 1

/-- Measure-integral form of `mean_fitnessExcess_eq_zero`. -/
theorem integral_fitnessExcess_eq_zero [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p p' : X → ℝ} (hp : IsProbDist p) (hp' : IsProbDist p')
    (hsupp : ∀ i, p i = 0 → p' i = 0) :
    ∫ i, fitnessExcess p p' i ∂(hp.toPMF.toMeasure) = 0 := by
  rw [← discreteMean_eq_integral_toMeasure hp, mean_fitnessExcess_eq_zero hp hp' hsupp]

/-- Equivalence between the selection inner product $\Delta \mathbf{p} \cdot \mathbf{z}$ and
the statistical covariance $\mathrm{Cov}_p(\boldsymbol{\phi}, \mathbf{z})$ of Fisher's average
excess with the trait vector $\mathbf{z}$. -/
theorem dot_eq_covariance_fitnessExcess [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p p' : X → ℝ} (hp : IsProbDist p) (hp' : IsProbDist p')
    (hsupp : ∀ i, p i = 0 → p' i = 0) (z : X → ℝ) :
    (∑ i : X, (p' i - p i) * z i) = cov[fitnessExcess p p', z; hp.toPMF.toMeasure] := by
  rw [covariance_toPMF_toMeasure_eq_sub hp, mean_fitnessExcess_eq_zero hp hp' hsupp, zero_mul,
    sub_zero, discreteMean_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_fitnessExcess_eq_sub hsupp i]

/-- Covariance form of the discrete Price equation:
$\Delta \bar{z} = \mathrm{Cov}_p(\boldsymbol{\phi}, \mathbf{z}) +
\mathbb{E}_{p'}[\Delta \mathbf{z}]$. -/
theorem price_equation_covariance [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {p p' : X → ℝ} (hp : IsProbDist p) (hp' : IsProbDist p')
    (hsupp : ∀ i, p i = 0 → p' i = 0) (z z' : X → ℝ) :
    (∫ i, z' i ∂(hp'.toPMF.toMeasure)) - (∫ i, z i ∂(hp.toPMF.toMeasure)) =
      cov[fitnessExcess p p', z; hp.toPMF.toMeasure] +
        ∫ i, (z' i - z i) ∂(hp'.toPMF.toMeasure) := by
  rw [price_equation_integral hp hp' z z', dot_eq_covariance_fitnessExcess hp hp' hsupp z]

end PriceEquationAndCovariance

section CanonicalConservationPriceEquation

variable {X : Type*}

/-- Along a three-step probability trajectory $p \to p' \to p''$ satisfying absolute continuity
at each step, the change $\Delta \bar{\phi}$ in the mean average excess vanishes identically. -/
theorem delta_mean_fitnessExcess_eq_zero [Fintype X] {p p' p'' : X → ℝ} (hp : IsProbDist p)
    (hp' : IsProbDist p') (hp'' : IsProbDist p'') (hsupp : ∀ i, p i = 0 → p' i = 0)
    (hsupp' : ∀ i, p' i = 0 → p'' i = 0) :
    discreteMean p' (fitnessExcess p' p'') - discreteMean p (fitnessExcess p p') = 0 := by
  rw [mean_fitnessExcess_eq_zero hp' hp'' hsupp', mean_fitnessExcess_eq_zero hp hp' hsupp,
    sub_self]

/-- Canonical conservation-law form of the discrete Price equation obtained by setting
$\mathbf{z} \equiv \boldsymbol{\phi}$ along a three-step trajectory $p \to p' \to p''$:
$\Delta \mathbf{p} \cdot \boldsymbol{\phi} + \mathbf{p}' \cdot \Delta \boldsymbol{\phi} = 0$. -/
theorem canonical_price_equation_discrete [Fintype X] {p p' p'' : X → ℝ} (hp : IsProbDist p)
    (hp' : IsProbDist p') (hp'' : IsProbDist p'') (hsupp : ∀ i, p i = 0 → p' i = 0)
    (hsupp' : ∀ i, p' i = 0 → p'' i = 0) :
    (∑ i : X, (p' i - p i) * fitnessExcess p p' i) +
      discreteMean p' (fun i ↦ fitnessExcess p' p'' i - fitnessExcess p p' i) = 0 := by
  rw [← price_equation p p' (fitnessExcess p p') (fitnessExcess p' p''),
    delta_mean_fitnessExcess_eq_zero hp hp' hp'' hsupp hsupp']

/-- Variance-expectation formulation of the discrete canonical conservation-law Price equation:
$\mathrm{Var}_p(\boldsymbol{\phi}) + \mathbb{E}_{p'}[\Delta \boldsymbol{\phi}] = 0$. -/
theorem canonical_price_equation_variance [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p p' p'' : X → ℝ} (hp : IsProbDist p) (hp' : IsProbDist p')
    (hp'' : IsProbDist p'') (hsupp : ∀ i, p i = 0 → p' i = 0)
    (hsupp' : ∀ i, p' i = 0 → p'' i = 0) :
    Var[fitnessExcess p p'; hp.toPMF.toMeasure] +
      ∫ i, (fitnessExcess p' p'' i - fitnessExcess p p' i) ∂(hp'.toPMF.toMeasure) = 0 := by
  have hmem : AEMeasurable (fitnessExcess p p') hp.toPMF.toMeasure :=
    (measurable_of_finite (fitnessExcess p p')).aemeasurable
  rw [← covariance_self hmem, ← dot_eq_covariance_fitnessExcess hp hp' hsupp (fitnessExcess p p'),
    ← discreteMean_eq_integral_toMeasure hp',
    canonical_price_equation_discrete hp hp' hp'' hsupp hsupp']

end CanonicalConservationPriceEquation

section NonVacuityAndSharpness

private noncomputable def exP0 : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
private noncomputable def exP1 : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
private noncomputable def exP2 : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
private def exZ0 : Fin 3 → ℝ := ![1, 2, 3]
private def exZ1 : Fin 3 → ℝ := ![2, 5, 4]

private lemma isProbDist_exP0 : IsProbDist exP0 := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, by simp [exP0, Fin.sum_univ_three]; norm_num⟩
  fin_cases i <;> norm_num [exP0]

private lemma isProbDist_exP1 : IsProbDist exP1 := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, by simp [exP1, Fin.sum_univ_three]; norm_num⟩
  fin_cases i <;> norm_num [exP1]

private lemma isProbDist_exP2 : IsProbDist exP2 := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, by simp [exP2, Fin.sum_univ_three]; norm_num⟩
  fin_cases i <;> norm_num [exP2]

/-- Joint non-vacuity witness on a non-degenerate three-state trajectory: there exist strictly
positive probability distributions `p, p', p''` and distinct trait vectors `z, z'` on `Fin 3`
satisfying all discrete Price equation and canonical conservation hypotheses with both covariance
and intrinsic-change terms strictly nonzero and positive fitness variance. -/
theorem exists_price_equation_nontrivial :
    ∃ (p p' p'' z z' : Fin 3 → ℝ) (hp : IsProbDist p) (hp' : IsProbDist p')
      (_ : IsProbDist p''),
      (∀ i, 0 < p i) ∧ (∀ i, 0 < p' i) ∧
        cov[fitnessExcess p p', z; hp.toPMF.toMeasure] ≠ 0 ∧
        (∫ i, (z' i - z i) ∂(hp'.toPMF.toMeasure)) ≠ 0 ∧
        0 < Var[fitnessExcess p p'; hp.toPMF.toMeasure] := by
  refine ⟨exP0, exP1, exP2, exZ0, exZ1, isProbDist_exP0, isProbDist_exP1, isProbDist_exP2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [exP0]
  · intro i; fin_cases i <;> norm_num [exP1]
  · rw [← dot_eq_covariance_fitnessExcess isProbDist_exP0 isProbDist_exP1
      (fun i h ↦ by fin_cases i <;> norm_num [exP0] at h)]
    simp [exP0, exP1, exZ0, Fin.sum_univ_three]; norm_num
  · rw [← discreteMean_eq_integral_toMeasure isProbDist_exP1, discreteMean_def]
    simp [exP1, exZ0, exZ1, Fin.sum_univ_three]; norm_num
  · have hmem : AEMeasurable (fitnessExcess exP0 exP1) isProbDist_exP0.toPMF.toMeasure :=
      (measurable_of_finite _).aemeasurable
    rw [← covariance_self hmem, ← dot_eq_covariance_fitnessExcess isProbDist_exP0 isProbDist_exP1
      (fun i h ↦ by fin_cases i <;> norm_num [exP0] at h)]
    simp [exP0, exP1, fitnessExcess_apply, Fin.sum_univ_three]; norm_num

/-- Sharpness witness for the absolute-continuity condition `∀ i, p i = 0 → p' i = 0`: when a
state with initial probability `0` acquires positive probability under `p'`, the selection dot
product $\Delta \mathbf{p} \cdot \mathbf{z}$ differs from $\mathrm{Cov}_p(\boldsymbol{\phi},
\mathbf{z})$. -/
theorem exists_dot_ne_covariance_without_support :
    ∃ (p p' z : Fin 2 → ℝ) (hp : IsProbDist p) (_ : IsProbDist p'),
      (∑ i : Fin 2, (p' i - p i) * z i) ≠ cov[fitnessExcess p p', z; hp.toPMF.toMeasure] := by
  let p : Fin 2 → ℝ := ![1, 0]
  let p' : Fin 2 → ℝ := ![0, 1]
  let z : Fin 2 → ℝ := ![0, 1]
  have hp : IsProbDist p := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, by simp [p, Fin.sum_univ_two]⟩
    fin_cases i <;> norm_num [p]
  have hp' : IsProbDist p' := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ ?_, by simp [p', Fin.sum_univ_two]⟩
    fin_cases i <;> norm_num [p']
  refine ⟨p, p', z, hp, hp', ?_⟩
  rw [covariance_toPMF_toMeasure_eq_sub hp]
  simp only [discreteMean_def, fitnessExcess_apply, Fin.sum_univ_two, p, p', z]
  norm_num

end NonVacuityAndSharpness

end Papers.arxiv_2010_14544
