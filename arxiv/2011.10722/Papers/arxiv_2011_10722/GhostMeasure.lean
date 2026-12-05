module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coons and James Evans, "A sequential
   view of self--similar measures, or, What the ghosts of Mahler and Cantor can teach us about
   dimension", arXiv:2011.10722 (v1), https://arxiv.org/abs/2011.10722v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2011_10722.LevelMeasures

import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# Fourier--Stieltjes Analysis and Ghost Measures (`arXiv:2011.10722v1`)

This module formalizes the support characterization of pure-point ghost approximations, the
Fourier--Stieltjes infinite-product analysis of Section 3, and the paper's
proof of Theorem 1.2 for Michael Coons and James Evans, *"A sequential view of
self--similar measures, or, What the ghosts of Mahler and Cantor can teach us about dimension"*
(`arXiv:2011.10722v1`, `CoonsEvansIFSghostarXiv.tex`), building on
the measures `levelMeasure`, `ghostApproxMeasure`, `fractalMassDist`, and `ghostMeasure` defined
in `Papers.arxiv_2011_10722.LevelMeasures`.

All declarations live in `namespace Papers.arxiv_2011_10722` and are proved under standard Lean
axioms:

1. **Support of $\mu_{f,k}$ and torus pushforwards (`AddCircle (1 : ℝ)`)**: exact
   characterization `(ghostApproxMeasure q A k).support = {j / q^k : j < q^k, f(j) = 1}`,
   quotient map `toUnitCircle : ℝ → AddCircle (1 : ℝ)`, torus probability measures
   `levelCircleProbMeasure`, `ghostCircleProbMeasure`, `fractalCircleMassDist`, and
   `ghostCircleMeasure`, and weak convergence on the torus.
2. **Fourier--Stieltjes coefficients and infinite-product limits**: finite-level product formulas
   for `ghostApproxMeasure` and `levelMeasure`, absolute convergence of
   $\prod_{\ell \ge 1} |A|^{-1} p_f(\mathrm{e}^{\pm 2\pi\mathrm{i} n / q^\ell})$, convergence
   $\int_0^1 \mathrm{e}^{\pm 2\pi\mathrm{i} (n / q^k) x}\,\mathrm{d}x \to 1$, and exact
   infinite-product identities for `fractalMassDist` and `ghostMeasure`.
3. **Fourier--Stieltjes uniqueness on $\mathbb{T}$ and Theorem 1.2**:
   uniqueness of Borel probability measures on `AddCircle (1 : ℝ)` via
   `span_fourier_closure_eq_top` (Rudin, Thm. 1.3.6; Baake--Grimm, Ch. 8), deduction of
   `fractalCircleMassDist = ghostCircleMeasure`, nullity of `{1}` and `[0, 1)^c` for both
   `fractalMassDist` and `ghostMeasure`, the `[0, 1)` lift via `AddCircle.measurableEquivIco`,
   and corollaries for `ghostMeasure`.
4. **Middle-thirds Cantor specialization and Fourier--Stieltjes sign-convention check**:
   `cantorMassDist = cantorGhostMeasure` ($\nu_C = \mu_c$), support and singularity properties, and
   an explicit counterexample at $q = 3$, $A = \{0, 1\}$, $n = 1$ showing that the opposite
   exponential signs in `\eqref{hatnu}` ($+2\pi\mathrm{i}$) and the ghost-measure calculation
   ($-2\pi\mathrm{i}$) yield strictly non-real complex-conjugate values.

## Main declarations

- `ghostApproxMeasure_singleton_ne_zero_iff`, `support_ghostApproxMeasure`, `toUnitCircle`,
  `levelCircleProbMeasure`, `ghostCircleProbMeasure`, `fractalCircleMassDist`,
  `ghostCircleMeasure`, `tendsto_levelCircleProbMeasure`, `tendsto_ghostCircleProbMeasure`.
- `fourierStieltjesReal`, `fourierStieltjesPosReal`, `fourierStieltjesCircle`,
  `fourierStieltjesReal_ghostApproxMeasure`, `fourierStieltjesPosReal_ghostApproxMeasure`,
  `fourierStieltjesReal_levelMeasure`, `fourierStieltjesPosReal_levelMeasure`,
  `multipliable_digitPoly_fourierFactor`, `tendsto_integral_exp_div_pow_one`,
  `fourierStieltjesReal_fractalMassDist_eq_tprod`,
  `fourierStieltjesPosReal_fractalMassDist_eq_tprod`,
  `fourierStieltjesReal_ghostMeasure_eq_tprod`, `fourierStieltjesPosReal_ghostMeasure_eq_tprod`,
  `fourierStieltjesReal_fractalMassDist_eq_ghostMeasure`,
  `fourierStieltjesCircle_fractalCircleMassDist_eq_ghostCircleMeasure`.
- `eq_of_fourierStieltjesCircle_eq`, `fractalCircleMassDist_eq_ghostCircleMeasure`,
  `ghostMeasure_singleton_one_eq_zero`, `fractalMassDist_singleton_one_eq_zero`,
  `ghostMeasure_compl_Ico`, `fractalMassDist_compl_Ico`,
  `eq_of_map_toUnitCircle_eq_of_compl_Ico`, `fractalProbMeasure_eq_ghostProbMeasureLimit`,
  `fractalMassDist_eq_ghostMeasure`, `ghostMeasure_compl_missingDigitSet`,
  `ghostMeasure_missingDigitSet`, `ghostMeasure_eq_naturalSelfSimilarMeasure`,
  `nullSingletonClass_ghostMeasure`, `mutuallySingular_ghostMeasure_volume`.
- `cantorMassDist`, `cantorGhostMeasure`, `cantorMassDist_eq_cantorGhostMeasure`,
  `cantorMassDist_cantorSet`, `nullSingletonClass_cantorMassDist`,
  `mutuallySingular_cantorMassDist_volume`, `support_ghostApproxMeasure_cantor`,
  `fourierStieltjesPosReal_fractalMassDist_ne_fourierStieltjesReal_ghostMeasure_counterexample`.

## Formalization Notes

- In `CoonsEvansIFSghostarXiv.tex` (`arXiv:2011.10722v1`), Section 3
  defines $\widehat{\nu_{F,k}}(n)$ with $+2\pi\mathrm{i} n x$ in Eq. `\eqref{hatnu}`
  (`fourierStieltjesPosReal`) but defines $\widehat{\mu_{f,k}}(n)$ with $-2\pi\mathrm{i} n j / q^k$
  (`fourierStieltjesReal`). For asymmetric digit sets such as $q = 3$, $A = \{0, 1\}$ at $n = 1$,
  these two conventions yield strictly non-real complex-conjugate values
  ($\mathrm{Im}\,\widehat{\nu_F}^+(1) > 0 > \mathrm{Im}\,\widehat{\mu_f}^-(1)$); see
  `fourierStieltjesPosReal_fractalMassDist_ne_fourierStieltjesReal_ghostMeasure_counterexample`.
  Under a uniform sign convention, all Fourier--Stieltjes coefficients agree and Theorem 1.2 holds.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2011_10722

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

private lemma support_finset_sum_measure {ι α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) :
    (∑ i ∈ s, μ i).support = ⋃ i ∈ s, (μ i).support := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Measure.support_add, ih]
    ext x; simp

/-! ### 1. Support of `ghostApproxMeasure` and Torus Projections (`AddCircle (1 : ℝ)`) -/

section SupportAndCircle

/-- A singleton `{x}` has nonzero mass under `ghostApproxMeasure q A k` if and only if
$x = j / q^k$ for some $j < q^k$ with `digitSeq q A j = 1`. -/
theorem ghostApproxMeasure_singleton_ne_zero_iff (q : ℕ) {A : Finset ℕ} (hAne : A.Nonempty)
    (k : ℕ) (x : ℝ) :
    ghostApproxMeasure q A k {x} ≠ 0 ↔
      ∃ j < q ^ k, digitSeq q A j = 1 ∧ x = (j : ℝ) / (q : ℝ) ^ k := by
  have hm_pos : (0 : ℝ) < (A.card : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hAne.card_pos) k
  have hc_ne : ENNReal.ofReal (((A.card : ℝ) ^ k)⁻¹) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm_pos))
  rw [ghostApproxMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply, mul_ne_zero_iff,
    and_iff_right hc_ne, ne_eq, Finset.sum_eq_zero_iff]
  push Not
  simp only [Finset.mem_range]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [smul_apply, smul_eq_mul, mul_ne_zero_iff, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_singleton_iff, ne_eq]
  rcases eq_or_ne ((j : ℝ) / (q : ℝ) ^ k) x with hx | hx <;>
    rcases digitSeq_eq_zero_or_one q A j with h | h
  · simp [hx, h]
  · simp [hx, h]
  · simp [h]
  · exact iff_of_false (by simp [hx]) (by simp [hx.symm])

/-- **Topological support of $\mu_{f,k}$**: for a nonempty finite digit set $A$,
$$\mathrm{supp}(\mu_{f,k}) = \{j / q^k : 0 \le j < q^k,\ f(j) = 1\}.$$ -/
theorem support_ghostApproxMeasure (q : ℕ) {A : Finset ℕ} (hAne : A.Nonempty) (k : ℕ) :
    (ghostApproxMeasure q A k).support =
      {x : ℝ | ∃ j < q ^ k, digitSeq q A j = 1 ∧ x = (j : ℝ) / (q : ℝ) ^ k} := by
  have hm_pos : (0 : ℝ) < (A.card : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hAne.card_pos) k
  have hc_ne : ENNReal.ofReal (((A.card : ℝ) ^ k)⁻¹) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm_pos))
  rw [ghostApproxMeasure_def, Measure.support_smul_measure _ _ hc_ne, support_finset_sum_measure]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, exists_prop]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rcases digitSeq_eq_zero_or_one q A j with h | h
  · simp [h]
  · have h1 : (ENNReal.ofReal (digitSeq q A j : ℝ) •
        Measure.dirac ((j : ℝ) / (q : ℝ) ^ k)).support = {(j : ℝ) / (q : ℝ) ^ k} := by
      rw [h, Nat.cast_one, ENNReal.ofReal_one, one_smul, Measure.support_dirac,
        isClosed_singleton.closure_eq]
    rw [h1, h, Set.mem_singleton_iff]; simp

/-- Canonical quotient projection $\mathbb{R} \to \mathbb{T} = \mathrm{AddCircle}(1)$. -/
noncomputable def toUnitCircle (x : ℝ) : AddCircle (1 : ℝ) :=
  (x : AddCircle (1 : ℝ))

/-- Definitional unfolding of `toUnitCircle`. -/
theorem toUnitCircle_def : toUnitCircle = fun x : ℝ ↦ (x : AddCircle (1 : ℝ)) := by rfl

/-- Application identity for `toUnitCircle`. -/
@[simp, grind =]
theorem toUnitCircle_apply (x : ℝ) : toUnitCircle x = (x : AddCircle (1 : ℝ)) := by rfl

/-- `toUnitCircle` is continuous. -/
theorem continuous_toUnitCircle : Continuous toUnitCircle := by
  rw [toUnitCircle_def]
  exact continuous_quotient_mk'

/-- `toUnitCircle` is Borel measurable. -/
theorem measurable_toUnitCircle : Measurable toUnitCircle :=
  continuous_toUnitCircle.measurable

/-- Pushforward of `levelProbMeasure hq hA h0 k` onto the torus
$\mathbb{T} = \mathrm{AddCircle}(1)$. -/
noncomputable def levelCircleProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  (levelProbMeasure hq hA h0 k).map toUnitCircle

/-- Definitional unfolding of `levelCircleProbMeasure`. -/
theorem levelCircleProbMeasure_def {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    levelCircleProbMeasure hq hA h0 k = (levelProbMeasure hq hA h0 k).map toUnitCircle := by rfl

/-- Underlying Borel measure of `levelCircleProbMeasure hq hA h0 k`. -/
@[simp, grind =]
theorem coe_levelCircleProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    (levelCircleProbMeasure hq hA h0 k : Measure (AddCircle (1 : ℝ))) =
      (levelMeasure q A k).map toUnitCircle := by
  rw [levelCircleProbMeasure_def, ProbabilityMeasure.toMeasure_map, coe_levelProbMeasure]

/-- Pushforward of `ghostProbMeasure hq hA h0 k` onto the torus
$\mathbb{T} = \mathrm{AddCircle}(1)$. -/
noncomputable def ghostCircleProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  (ghostProbMeasure hq hA h0 k).map toUnitCircle

/-- Definitional unfolding of `ghostCircleProbMeasure`. -/
theorem ghostCircleProbMeasure_def {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    ghostCircleProbMeasure hq hA h0 k = (ghostProbMeasure hq hA h0 k).map toUnitCircle := by rfl

/-- Underlying Borel measure of `ghostCircleProbMeasure hq hA h0 k`. -/
@[simp, grind =]
theorem coe_ghostCircleProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    (ghostCircleProbMeasure hq hA h0 k : Measure (AddCircle (1 : ℝ))) =
      (ghostApproxMeasure q A k).map toUnitCircle := by
  rw [ghostCircleProbMeasure_def, ProbabilityMeasure.toMeasure_map, coe_ghostProbMeasure]

/-- Torus pushforward $\nu_{F,\mathbb{T}}$ of `fractalProbMeasure hq hA h0`. -/
noncomputable def fractalCircleMassDist {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  (fractalProbMeasure hq hA h0).map toUnitCircle

/-- Definitional unfolding of `fractalCircleMassDist`. -/
theorem fractalCircleMassDist_def {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    fractalCircleMassDist hq hA h0 = (fractalProbMeasure hq hA h0).map toUnitCircle := by rfl

/-- Underlying Borel measure of `fractalCircleMassDist hq hA h0`. -/
@[simp, grind =]
theorem coe_fractalCircleMassDist {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    (fractalCircleMassDist hq hA h0 : Measure (AddCircle (1 : ℝ))) =
      (fractalMassDist q A).map toUnitCircle := by
  rw [fractalCircleMassDist_def, ProbabilityMeasure.toMeasure_map, coe_fractalProbMeasure]

/-- Torus pushforward $\mu_{f,\mathbb{T}}$ of `ghostProbMeasureLimit hq hA h0`. -/
noncomputable def ghostCircleMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  (ghostProbMeasureLimit hq hA h0).map toUnitCircle

/-- Definitional unfolding of `ghostCircleMeasure`. -/
theorem ghostCircleMeasure_def {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ghostCircleMeasure hq hA h0 = (ghostProbMeasureLimit hq hA h0).map toUnitCircle := by rfl

/-- Underlying Borel measure of `ghostCircleMeasure hq hA h0`. -/
@[simp, grind =]
theorem coe_ghostCircleMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    (ghostCircleMeasure hq hA h0 : Measure (AddCircle (1 : ℝ))) =
      (ghostMeasure q A).map toUnitCircle := by
  rw [ghostCircleMeasure_def, ProbabilityMeasure.toMeasure_map, coe_ghostProbMeasureLimit]

/-- Weak convergence `levelCircleProbMeasure → fractalCircleMassDist` on $\mathbb{T}$. -/
theorem tendsto_levelCircleProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    Tendsto (levelCircleProbMeasure hq hA h0) atTop (𝓝 (fractalCircleMassDist hq hA h0)) :=
  (ProbabilityMeasure.continuous_map continuous_toUnitCircle).continuousAt.tendsto.comp
    (tendsto_levelProbMeasure hq hA h0)

/-- Weak convergence `ghostCircleProbMeasure → ghostCircleMeasure` on $\mathbb{T}$. -/
theorem tendsto_ghostCircleProbMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    Tendsto (ghostCircleProbMeasure hq hA h0) atTop (𝓝 (ghostCircleMeasure hq hA h0)) :=
  (ProbabilityMeasure.continuous_map continuous_toUnitCircle).continuousAt.tendsto.comp
    (tendsto_ghostProbMeasure hq hA h0)

end SupportAndCircle

/-! ### 2. Fourier--Stieltjes Coefficients and Infinite-Product Limits -/

section FourierStieltjes

/-- Negative-frequency Fourier--Stieltjes coefficient
$\widehat{\mu}(n) = \int_{\mathbb{R}} \mathrm{e}^{-2\pi\mathrm{i} n x}\,\mathrm{d}\mu(x)$ of a
Borel measure $\mu$ on $\mathbb{R}$. -/
noncomputable def fourierStieltjesReal (μ : Measure ℝ) (n : ℤ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) ∂μ

/-- Definitional unfolding of `fourierStieltjesReal`. -/
theorem fourierStieltjesReal_def (μ : Measure ℝ) (n : ℤ) :
    fourierStieltjesReal μ n =
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) ∂μ := by rfl

/-- Positive-frequency Fourier--Stieltjes coefficient
$\widehat{\mu}^+(n) = \int_{\mathbb{R}} \mathrm{e}^{2\pi\mathrm{i} n x}\,\mathrm{d}\mu(x)$ (matching
$\widehat{\nu_{F,k}}(n)$ in Eq. `\eqref{hatnu}`). -/
noncomputable def fourierStieltjesPosReal (μ : Measure ℝ) (n : ℤ) : ℂ :=
  ∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) ∂μ

/-- Definitional unfolding of `fourierStieltjesPosReal`. -/
theorem fourierStieltjesPosReal_def (μ : Measure ℝ) (n : ℤ) :
    fourierStieltjesPosReal μ n =
      ∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) ∂μ := by rfl

/-- Fourier--Stieltjes coefficient
$\widehat{\mu}(n) = \int_{\mathbb{T}} e_n(t)\,\mathrm{d}\mu(t)$ on the torus
$\mathbb{T} = \mathrm{AddCircle}(1)$. -/
noncomputable def fourierStieltjesCircle (μ : Measure (AddCircle (1 : ℝ))) (n : ℤ) : ℂ :=
  ∫ t : AddCircle (1 : ℝ), fourier n t ∂μ

/-- Definitional unfolding of `fourierStieltjesCircle`. -/
theorem fourierStieltjesCircle_def (μ : Measure (AddCircle (1 : ℝ))) (n : ℤ) :
    fourierStieltjesCircle μ n = ∫ t : AddCircle (1 : ℝ), fourier n t ∂μ := by rfl

/-- Pushing a Borel measure forward along `toUnitCircle` identifies `fourierStieltjesCircle` with
`fourierStieltjesPosReal`. -/
theorem fourierStieltjesCircle_map_toUnitCircle (μ : Measure ℝ) (n : ℤ) :
    fourierStieltjesCircle (μ.map toUnitCircle) n = fourierStieltjesPosReal μ n := by
  rw [fourierStieltjesCircle_def,
    integral_map measurable_toUnitCircle.aemeasurable
      (fourier n).continuous.aestronglyMeasurable,
    fourierStieltjesPosReal_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [toUnitCircle_apply, fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]

/-- Pushing a probability measure forward along `toUnitCircle` identifies `fourierStieltjesCircle`
with `fourierStieltjesPosReal`. -/
theorem fourierStieltjesCircle_map_eq_fourierStieltjesPosReal (μ : ProbabilityMeasure ℝ) (n : ℤ) :
    fourierStieltjesCircle (μ.map toUnitCircle : Measure (AddCircle (1 : ℝ))) n =
      fourierStieltjesPosReal (μ : Measure ℝ) n := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact fourierStieltjesCircle_map_toUnitCircle (μ : Measure ℝ) n

/-- Complex conjugation sends `fourierStieltjesPosReal μ n` to `fourierStieltjesReal μ n`. -/
theorem star_fourierStieltjesPosReal (μ : Measure ℝ) (n : ℤ) :
    star (fourierStieltjesPosReal μ n) = fourierStieltjesReal μ n := by
  rw [fourierStieltjesPosReal_def, fourierStieltjesReal_def, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hm1 : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) =
      -(((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, hm1, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- Complex conjugation sends `fourierStieltjesReal μ n` to `fourierStieltjesPosReal μ n`. -/
theorem star_fourierStieltjesReal (μ : Measure ℝ) (n : ℤ) :
    star (fourierStieltjesReal μ n) = fourierStieltjesPosReal μ n := by
  rw [← star_fourierStieltjesPosReal, star_star]

private noncomputable def fourierExpBCF (c : ℝ) : ℝ →ᵇ ℂ where
  toFun x := Complex.exp (Complex.I * ((c * x : ℝ) : ℂ))
  continuous_toFun := by fun_prop
  map_bounded' := ⟨2, fun x y ↦ by
    rw [dist_eq_norm]
    have hnorm (z : ℝ) : ‖Complex.exp (Complex.I * ((c * z : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    exact (norm_sub_le _ _).trans (by rw [hnorm x, hnorm y]; norm_num)⟩

/-- Weak convergence in `ProbabilityMeasure ℝ` implies convergence of negative-frequency
Fourier--Stieltjes coefficients. -/
theorem tendsto_fourierStieltjesReal_of_tendsto {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs atTop (𝓝 μ)) (n : ℤ) :
    Tendsto (fun k ↦ fourierStieltjesReal (μs k : Measure ℝ) n) atTop
      (𝓝 (fourierStieltjesReal (μ : Measure ℝ) n)) := by
  have htend := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (fourierExpBCF (-2 * Real.pi * (n : ℝ)))
  have heq (ν : Measure ℝ) :
      ∫ x : ℝ, fourierExpBCF (-2 * Real.pi * (n : ℝ)) x ∂ν = fourierStieltjesReal ν n := by
    rw [fourierStieltjesReal_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change Complex.exp (Complex.I * (((-2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))) = _
    congr 1; push_cast; ring
  simpa only [heq] using htend

/-- Weak convergence in `ProbabilityMeasure ℝ` implies convergence of positive-frequency
Fourier--Stieltjes coefficients. -/
theorem tendsto_fourierStieltjesPosReal_of_tendsto {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs atTop (𝓝 μ)) (n : ℤ) :
    Tendsto (fun k ↦ fourierStieltjesPosReal (μs k : Measure ℝ) n) atTop
      (𝓝 (fourierStieltjesPosReal (μ : Measure ℝ) n)) := by
  have htend := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (fourierExpBCF (2 * Real.pi * (n : ℝ)))
  have heq (ν : Measure ℝ) :
      ∫ x : ℝ, fourierExpBCF (2 * Real.pi * (n : ℝ)) x ∂ν = fourierStieltjesPosReal ν n := by
    rw [fourierStieltjesPosReal_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change Complex.exp (Complex.I * (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))) = _
    congr 1; push_cast; ring
  simpa only [heq] using htend

/-- **Finite-level Fourier--Stieltjes product formula for $\mu_{f,k}$** (Section 3):
$$\widehat{\mu_{f,k}}(n) = \prod_{\ell=1}^{k} \frac{1}{|A|}
  p_f\bigl(\mathrm{e}^{-2\pi\mathrm{i} n / q^\ell}\bigr).$$ -/
theorem fourierStieltjesReal_ghostApproxMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) (n : ℤ) :
    fourierStieltjesReal (ghostApproxMeasure q A k) n =
      ∏ ℓ ∈ Finset.Icc 1 k,
        (1 / (A.card : ℂ)) *
          ((digitPoly A).map (Int.castRingHom ℂ)).eval
            (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ ℓ)) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fourierStieltjesReal_def, integral_ghostApproxMeasure q A k (by fun_prop), Complex.real_smul]
  have hsum := sum_range_pow_digitSeq_mul_pow (R := ℂ) hq hA h0 k
    (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ k))
  have hexp_eq :
      (∑ j ∈ Finset.range (q ^ k),
          (digitSeq q A j : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ k) ^ j) =
        ∑ j ∈ Finset.range (q ^ k),
          (digitSeq q A j : ℝ) •
            Complex.exp
              (-2 * Real.pi * Complex.I * (n : ℂ) * (((j : ℝ) / (q : ℝ) ^ k : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.real_smul, ← Complex.exp_nat_mul]
    push_cast; congr 2; field_simp [pow_ne_zero k hq_ne]
  rw [← hexp_eq, hsum,
    show (((((A.card : ℝ) ^ k)⁻¹ : ℝ) : ℂ)) = ∏ _ℓ ∈ Finset.range k, (1 / (A.card : ℂ)) by
      push_cast; simp [one_div],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_bij (fun ℓ _ ↦ k - ℓ) ?_ ?_ ?_ ?_
  · intro ℓ hℓ; rw [Finset.mem_Icc]; have := Finset.mem_range.mp hℓ; omega
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    have := Finset.mem_range.mp hℓ₁; have := Finset.mem_range.mp hℓ₂; omega
  · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro ℓ hℓ
    have hlt := Finset.mem_range.mp hℓ
    congr 2
    rw [← Complex.exp_nat_mul]
    congr 1
    have hpow : (q : ℂ) ^ k = (q : ℂ) ^ ℓ * (q : ℂ) ^ (k - ℓ) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; push_cast
    field_simp [pow_ne_zero ℓ hq_ne, pow_ne_zero (k - ℓ) hq_ne]

private lemma star_digitPoly_eval_exp (A : Finset ℕ) (z : ℂ) :
    star ((1 / (A.card : ℂ)) * ((digitPoly A).map (Int.castRingHom ℂ)).eval z) =
      (1 / (A.card : ℂ)) * ((digitPoly A).map (Int.castRingHom ℂ)).eval (star z) := by
  simp only [eval_map_digitPoly, star_mul, RCLike.star_def, map_div₀, map_one, map_natCast,
    map_sum, map_pow, mul_comm]

private lemma star_exp_neg_fourierArg (n : ℤ) (q ℓ : ℕ) :
    star (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ ℓ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ ℓ) := by
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (q : ℂ) ^ ℓ =
      ((2 * Real.pi * (n : ℝ) / (q : ℝ) ^ ℓ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hm1 : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (q : ℂ) ^ ℓ =
      -(((2 * Real.pi * (n : ℝ) / (q : ℝ) ^ ℓ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hm1, h1, RCLike.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_neg]

/-- Positive-frequency finite-level Fourier--Stieltjes product formula for $\mu_{f,k}$:
$$\widehat{\mu_{f,k}}^+(n) = \prod_{\ell=1}^{k} \frac{1}{|A|}
  p_f\bigl(\mathrm{e}^{2\pi\mathrm{i} n / q^\ell}\bigr).$$ -/
theorem fourierStieltjesPosReal_ghostApproxMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) (n : ℤ) :
    fourierStieltjesPosReal (ghostApproxMeasure q A k) n =
      ∏ ℓ ∈ Finset.Icc 1 k,
        (1 / (A.card : ℂ)) *
          ((digitPoly A).map (Int.castRingHom ℂ)).eval
            (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ ℓ)) := by
  have hconj := congrArg star (fourierStieltjesReal_ghostApproxMeasure hq hA h0 k n)
  rw [star_fourierStieltjesReal, star_prod] at hconj
  rw [hconj]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [star_digitPoly_eval_exp, star_exp_neg_fourierArg]

/-- **Finite-level Fourier--Stieltjes product formula for $\nu_{F,k}$** (negative frequency):
$$\widehat{\nu_{F,k}}(n) = \left(\prod_{\ell=1}^{k} \frac{1}{|A|}
  p_f\bigl(\mathrm{e}^{-2\pi\mathrm{i} n / q^\ell}\bigr)\right)
  \int_0^1 \mathrm{e}^{-2\pi\mathrm{i} (n / q^k) x}\,\mathrm{d}x.$$ -/
theorem fourierStieltjesReal_levelMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) (n : ℤ) :
    fourierStieltjesReal (levelMeasure q A k) n =
      (∏ ℓ ∈ Finset.Icc 1 k,
        (1 / (A.card : ℂ)) *
          ((digitPoly A).map (Int.castRingHom ℂ)).eval
            (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ ℓ))) *
        ∫ x in (0 : ℝ)..1,
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) / (q : ℂ) ^ k) * (x : ℂ)) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fourierStieltjesReal_def, integral_levelMeasure hq hA h0 k (by fun_prop), Complex.real_smul,
    ← fourierStieltjesReal_ghostApproxMeasure hq hA h0 k n, fourierStieltjesReal_def,
    integral_ghostApproxMeasure q A k (by fun_prop), Complex.real_smul,
    mul_assoc (((((A.card : ℝ) ^ k)⁻¹ : ℝ) : ℂ))]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.real_smul, Complex.real_smul, mul_assoc ((digitSeq q A j : ℝ) : ℂ)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [← Complex.exp_add]
  congr 1; push_cast; field_simp [pow_ne_zero k hq_ne]; ring

/-- **Positive-frequency finite-level Fourier--Stieltjes product formula for $\nu_{F,k}$**
(Section 3, Eq. `\eqref{hatnu}`):
$$\widehat{\nu_{F,k}}^+(n) = \left(\prod_{\ell=1}^{k} \frac{1}{|A|}
  p_f\bigl(\mathrm{e}^{2\pi\mathrm{i} n / q^\ell}\bigr)\right)
  \int_0^1 \mathrm{e}^{2\pi\mathrm{i} (n / q^k) x}\,\mathrm{d}x.$$ -/
theorem fourierStieltjesPosReal_levelMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) (n : ℤ) :
    fourierStieltjesPosReal (levelMeasure q A k) n =
      (∏ ℓ ∈ Finset.Icc 1 k,
        (1 / (A.card : ℂ)) *
          ((digitPoly A).map (Int.castRingHom ℂ)).eval
            (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ ℓ))) *
        ∫ x in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) / (q : ℂ) ^ k) * (x : ℂ)) := by
  have hconj := congrArg star (fourierStieltjesReal_levelMeasure hq hA h0 k n)
  rw [star_fourierStieltjesReal, star_mul, mul_comm (star (∫ _ in _.._, _)), star_prod,
    RCLike.star_def, ← intervalIntegral.intervalIntegral_conj] at hconj
  rw [hconj]
  congr 1
  · refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [← RCLike.star_def, star_digitPoly_eval_exp, star_exp_neg_fourierArg]
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) / (q : ℂ) ^ k) * (x : ℂ) =
        ((2 * Real.pi * ((n : ℝ) / (q : ℝ) ^ k) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hm1 : -2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) / (q : ℂ) ^ k) * (x : ℂ) =
        -(((2 * Real.pi * ((n : ℝ) / (q : ℝ) ^ k) * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hm1, h1, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, neg_neg]

private lemma multipliable_digitPoly_fourierFactor_general {q : ℕ} (hq : 2 ≤ q)
    {A : Finset ℕ} (hAne : A.Nonempty) (c : ℝ) :
    Multipliable fun ℓ : ℕ ↦
      (1 / (A.card : ℂ)) *
        ((digitPoly A).map (Int.castRingHom ℂ)).eval
          (Complex.exp (Complex.I * ((c / (q : ℝ) ^ (ℓ + 1) : ℝ) : ℂ))) := by
  have hm_ne : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAne.card_pos.ne'
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_gt1
  let f : ℕ → ℂ := fun ℓ ↦
    (1 / (A.card : ℂ)) *
      ((digitPoly A).map (Int.castRingHom ℂ)).eval
        (Complex.exp (Complex.I * ((c / (q : ℝ) ^ (ℓ + 1) : ℝ) : ℂ))) - 1
  rw [show (fun ℓ : ℕ ↦ (1 / (A.card : ℂ)) * ((digitPoly A).map (Int.castRingHom ℂ)).eval
      (Complex.exp (Complex.I * ((c / (q : ℝ) ^ (ℓ + 1) : ℝ) : ℂ)))) = fun ℓ ↦ 1 + f ℓ from
    funext fun ℓ ↦ (add_sub_cancel 1 _).symm]
  refine multipliable_one_add_of_summable ?_
  let C : ℝ := (A.card : ℝ)⁻¹ * ∑ a ∈ A, |c * (a : ℝ)|
  have hgeom : Summable fun ℓ : ℕ ↦ C * ((q : ℝ)⁻¹) ^ (ℓ + 1) :=
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hq_pos.le)
      (inv_lt_one_of_one_lt₀ hq_gt1)).comp_injective (add_left_injective 1)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_) hgeom
  have hf_eq :
      f ℓ = (1 / (A.card : ℂ)) *
        ∑ a ∈ A, (Complex.exp (Complex.I * ((c * (a : ℝ) / (q : ℝ) ^ (ℓ + 1) : ℝ) : ℂ)) - 1) := by
    dsimp [f]
    rw [eval_map_digitPoly]
    have hpow (a : ℕ) (_ : a ∈ A) :
        Complex.exp (Complex.I * ((c / (q : ℝ) ^ (ℓ + 1) : ℝ) : ℂ)) ^ a =
          Complex.exp (Complex.I * ((c * (a : ℝ) / (q : ℝ) ^ (ℓ + 1) : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hpow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, mul_sub, one_div, inv_mul_cancel₀ hm_ne]
  rw [hf_eq, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hterm :
      ∑ a ∈ A, ‖Complex.exp (Complex.I * ((c * (a : ℝ) / (q : ℝ) ^ (ℓ + 1) : ℝ) : ℂ)) - 1‖ ≤
        ∑ a ∈ A, |c * (a : ℝ)| * ((q : ℝ)⁻¹) ^ (ℓ + 1) := by
    refine Finset.sum_le_sum fun a _ ↦ (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, ← inv_pow,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hq_pos.le) (ℓ + 1))]
  refine (mul_le_mul_of_nonneg_left hterm (by positivity)).trans_eq ?_
  rw [← Finset.sum_mul]; dsimp [C]; ring

/-- Multipliability of the positive-frequency Euler-type Fourier--Stieltjes product
$\prod_{\ell=0}^\infty |A|^{-1} p_f(\mathrm{e}^{2\pi\mathrm{i} n / q^{\ell+1}})$. -/
theorem multipliable_digitPoly_fourierFactor {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hAne : A.Nonempty) (n : ℤ) :
    Multipliable fun ℓ : ℕ ↦
      (1 / (A.card : ℂ)) *
        ((digitPoly A).map (Int.castRingHom ℂ)).eval
          (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ (ℓ + 1))) := by
  refine (multipliable_digitPoly_fourierFactor_general hq hAne (2 * Real.pi * (n : ℝ))).congr
    fun ℓ ↦ ?_
  congr 3; push_cast; ring

/-- Multipliability of the negative-frequency Euler-type Fourier--Stieltjes product
$\prod_{\ell=0}^\infty |A|^{-1} p_f(\mathrm{e}^{-2\pi\mathrm{i} n / q^{\ell+1}})$. -/
theorem multipliable_digitPoly_fourierFactor_neg {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hAne : A.Nonempty) (n : ℤ) :
    Multipliable fun ℓ : ℕ ↦
      (1 / (A.card : ℂ)) *
        ((digitPoly A).map (Int.castRingHom ℂ)).eval
          (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ (ℓ + 1))) := by
  refine (multipliable_digitPoly_fourierFactor_general hq hAne (-2 * Real.pi * (n : ℝ))).congr
    fun ℓ ↦ ?_
  congr 3; push_cast; ring

private lemma tendsto_integral_exp_div_pow_one_general {q : ℕ} (hq : 2 ≤ q) (c : ℝ) :
    Tendsto
      (fun k : ℕ ↦
        ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((c / (q : ℝ) ^ k : ℝ) : ℂ) * (x : ℂ)))
      atTop (𝓝 1) := by
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_gt1
  have hlim : Tendsto (fun k : ℕ ↦ |c| * ((q : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le)
        (inv_lt_one_of_one_lt₀ hq_gt1)).const_mul |c|
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim)
  have h1 : (1 : ℂ) = ∫ _ in (0 : ℝ)..1, (1 : ℂ) := by simp
  have hcont :
      Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * ((c / (q : ℝ) ^ k : ℝ) : ℂ) * (x : ℂ)) := by
    fun_prop
  rw [h1, ← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hpt :
      ∀ x ∈ Icc (0 : ℝ) 1,
        ‖Complex.exp (Complex.I * ((c / (q : ℝ) ^ k : ℝ) : ℂ) * (x : ℂ)) - 1‖ ≤
          |c| * ((q : ℝ)⁻¹) ^ k := by
    intro x hx
    rw [show Complex.I * ((c / (q : ℝ) ^ k : ℝ) : ℂ) * (x : ℂ) =
      Complex.I * ((c * x / (q : ℝ) ^ k : ℝ) : ℂ) by push_cast; ring]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_mul, ← inv_pow,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hq_pos.le) k), abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg c) hx.2) (by positivity)
  simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((hcont.sub continuous_const).norm.intervalIntegrable 0 1) intervalIntegrable_const hpt

/-- Convergence $\int_0^1 \mathrm{e}^{2\pi\mathrm{i}(n/q^k)x}\,\mathrm{d}x \to 1$ as
$k \to \infty$ (Section 3, after Eq. `\eqref{hatnu}`). -/
theorem tendsto_integral_exp_div_pow_one {q : ℕ} (hq : 2 ≤ q) (n : ℤ) :
    Tendsto
      (fun k : ℕ ↦
        ∫ x in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) / (q : ℂ) ^ k) * (x : ℂ)))
      atTop (𝓝 1) := by
  refine (tendsto_integral_exp_div_pow_one_general hq (2 * Real.pi * (n : ℝ))).congr fun k ↦
    intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 2; push_cast; ring

/-- Convergence $\int_0^1 \mathrm{e}^{-2\pi\mathrm{i}(n/q^k)x}\,\mathrm{d}x \to 1$ as
$k \to \infty$. -/
theorem tendsto_integral_exp_neg_div_pow_one {q : ℕ} (hq : 2 ≤ q) (n : ℤ) :
    Tendsto
      (fun k : ℕ ↦
        ∫ x in (0 : ℝ)..1,
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) / (q : ℂ) ^ k) * (x : ℂ)))
      atTop (𝓝 1) := by
  refine (tendsto_integral_exp_div_pow_one_general hq (-2 * Real.pi * (n : ℝ))).congr fun k ↦
    intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 2; push_cast; ring

private lemma prod_Icc_one_eq_range {M : Type*} [CommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∏ ℓ ∈ Finset.Icc 1 k, g ℓ = ∏ ℓ ∈ Finset.range k, g (ℓ + 1) := by
  refine Finset.prod_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
  · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; exact Finset.mem_range.mpr (by omega)
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq; rw [Finset.mem_Icc] at hℓ₁ hℓ₂; omega
  · intro m hm; rw [Finset.mem_range] at hm
    exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; congr 1; omega

/-- **Infinite-product formula for $\widehat{\mu_f}(n)$** (Section 3):
$$\widehat{\mu_f}(n) = \prod_{\ell=0}^{\infty} \frac{1}{|A|}
  p_f\bigl(\mathrm{e}^{-2\pi\mathrm{i} n / q^{\ell+1}}\bigr).$$ -/
theorem fourierStieltjesReal_ghostMeasure_eq_tprod {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (n : ℤ) :
    fourierStieltjesReal (ghostMeasure q A) n =
      ∏' ℓ : ℕ,
        (1 / (A.card : ℂ)) *
          ((digitPoly A).map (Int.castRingHom ℂ)).eval
            (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ (ℓ + 1))) := by
  have hlim := tendsto_fourierStieltjesReal_of_tendsto (tendsto_ghostProbMeasure hq hA h0) n
  simp only [coe_ghostProbMeasure, coe_ghostProbMeasureLimit] at hlim
  simp_rw [fourierStieltjesReal_ghostApproxMeasure hq hA h0 _ n, prod_Icc_one_eq_range] at hlim
  exact tendsto_nhds_unique hlim
    (multipliable_digitPoly_fourierFactor_neg hq ⟨0, h0⟩ n).hasProd.tendsto_prod_nat

/-- Positive-frequency infinite-product formula for $\widehat{\mu_f}^+(n)$:
$$\widehat{\mu_f}^+(n) = \prod_{\ell=0}^{\infty} \frac{1}{|A|}
  p_f\bigl(\mathrm{e}^{2\pi\mathrm{i} n / q^{\ell+1}}\bigr).$$ -/
theorem fourierStieltjesPosReal_ghostMeasure_eq_tprod {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (n : ℤ) :
    fourierStieltjesPosReal (ghostMeasure q A) n =
      ∏' ℓ : ℕ,
        (1 / (A.card : ℂ)) *
          ((digitPoly A).map (Int.castRingHom ℂ)).eval
            (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ (ℓ + 1))) := by
  have hlim := tendsto_fourierStieltjesPosReal_of_tendsto (tendsto_ghostProbMeasure hq hA h0) n
  simp only [coe_ghostProbMeasure, coe_ghostProbMeasureLimit] at hlim
  simp_rw [fourierStieltjesPosReal_ghostApproxMeasure hq hA h0 _ n, prod_Icc_one_eq_range] at hlim
  exact tendsto_nhds_unique hlim
    (multipliable_digitPoly_fourierFactor hq ⟨0, h0⟩ n).hasProd.tendsto_prod_nat

/-- Negative-frequency infinite-product formula for $\widehat{\nu_F}(n)$:
$$\widehat{\nu_F}(n) = \prod_{\ell=0}^{\infty} \frac{1}{|A|}
  p_f\bigl(\mathrm{e}^{-2\pi\mathrm{i} n / q^{\ell+1}}\bigr).$$ -/
theorem fourierStieltjesReal_fractalMassDist_eq_tprod {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (n : ℤ) :
    fourierStieltjesReal (fractalMassDist q A) n =
      ∏' ℓ : ℕ,
        (1 / (A.card : ℂ)) *
          ((digitPoly A).map (Int.castRingHom ℂ)).eval
            (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ (ℓ + 1))) := by
  have hlim := tendsto_fourierStieltjesReal_of_tendsto (tendsto_levelProbMeasure hq hA h0) n
  simp only [coe_levelProbMeasure, coe_fractalProbMeasure] at hlim
  simp_rw [fourierStieltjesReal_levelMeasure hq hA h0 _ n, prod_Icc_one_eq_range] at hlim
  have hmul :=
    (multipliable_digitPoly_fourierFactor_neg hq ⟨0, h0⟩ n).hasProd.tendsto_prod_nat.mul
      (tendsto_integral_exp_neg_div_pow_one hq n)
  rw [mul_one] at hmul
  exact tendsto_nhds_unique hlim hmul

/-- **Infinite-product formula for $\widehat{\nu_F}^+(n)$** (Section 3, Eq. `\eqref{hatnu}`):
$$\widehat{\nu_F}^+(n) = \prod_{\ell=0}^{\infty} \frac{1}{|A|}
  p_f\bigl(\mathrm{e}^{2\pi\mathrm{i} n / q^{\ell+1}}\bigr).$$ -/
theorem fourierStieltjesPosReal_fractalMassDist_eq_tprod {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (n : ℤ) :
    fourierStieltjesPosReal (fractalMassDist q A) n =
      ∏' ℓ : ℕ,
        (1 / (A.card : ℂ)) *
          ((digitPoly A).map (Int.castRingHom ℂ)).eval
            (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) ^ (ℓ + 1))) := by
  have hlim := tendsto_fourierStieltjesPosReal_of_tendsto (tendsto_levelProbMeasure hq hA h0) n
  simp only [coe_levelProbMeasure, coe_fractalProbMeasure] at hlim
  simp_rw [fourierStieltjesPosReal_levelMeasure hq hA h0 _ n, prod_Icc_one_eq_range] at hlim
  have hmul :=
    (multipliable_digitPoly_fourierFactor hq ⟨0, h0⟩ n).hasProd.tendsto_prod_nat.mul
      (tendsto_integral_exp_div_pow_one hq n)
  rw [mul_one] at hmul
  exact tendsto_nhds_unique hlim hmul

/-- Equality of negative-frequency Fourier--Stieltjes coefficients
$\widehat{\nu_F}(n) = \widehat{\mu_f}(n)$ for all $n \in \mathbb{Z}$. -/
theorem fourierStieltjesReal_fractalMassDist_eq_ghostMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (n : ℤ) :
    fourierStieltjesReal (fractalMassDist q A) n =
      fourierStieltjesReal (ghostMeasure q A) n := by
  rw [fourierStieltjesReal_fractalMassDist_eq_tprod hq hA h0 n,
    fourierStieltjesReal_ghostMeasure_eq_tprod hq hA h0 n]

/-- Equality of positive-frequency Fourier--Stieltjes coefficients
$\widehat{\nu_F}^+(n) = \widehat{\mu_f}^+(n)$ for all $n \in \mathbb{Z}$. -/
theorem fourierStieltjesPosReal_fractalMassDist_eq_ghostMeasure {q : ℕ} (hq : 2 ≤ q)
    {A : Finset ℕ} (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (n : ℤ) :
    fourierStieltjesPosReal (fractalMassDist q A) n =
      fourierStieltjesPosReal (ghostMeasure q A) n := by
  rw [fourierStieltjesPosReal_fractalMassDist_eq_tprod hq hA h0 n,
    fourierStieltjesPosReal_ghostMeasure_eq_tprod hq hA h0 n]

/-- Equality of torus Fourier--Stieltjes coefficients
$\widehat{\nu_{F,\mathbb{T}}}(n) = \widehat{\mu_{f,\mathbb{T}}}(n)$ for all $n \in \mathbb{Z}$. -/
theorem fourierStieltjesCircle_fractalCircleMassDist_eq_ghostCircleMeasure {q : ℕ} (hq : 2 ≤ q)
    {A : Finset ℕ} (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (n : ℤ) :
    fourierStieltjesCircle (fractalCircleMassDist hq hA h0 : Measure (AddCircle (1 : ℝ))) n =
      fourierStieltjesCircle (ghostCircleMeasure hq hA h0 : Measure (AddCircle (1 : ℝ))) n := by
  rw [fractalCircleMassDist_def, ghostCircleMeasure_def,
    fourierStieltjesCircle_map_eq_fourierStieltjesPosReal,
    fourierStieltjesCircle_map_eq_fourierStieltjesPosReal,
    coe_fractalProbMeasure, coe_ghostProbMeasureLimit,
    fourierStieltjesPosReal_fractalMassDist_eq_ghostMeasure hq hA h0 n]

end FourierStieltjes

/-! ### 3. Fourier--Stieltjes Uniqueness on $\mathbb{T}$ and Theorem 1.2 -/

section UniquenessAndMainTheorem2

private lemma continuous_integral_circleMeasure (μ : ProbabilityMeasure (AddCircle (1 : ℝ))) :
    Continuous (fun g : C(AddCircle (1 : ℝ), ℂ) ↦
      ∫ t, g t ∂(μ : Measure (AddCircle (1 : ℝ)))) := by
  have hlin :
      IsBoundedLinearMap ℂ (fun g : C(AddCircle (1 : ℝ), ℂ) ↦
        ∫ t, g t ∂(μ : Measure (AddCircle (1 : ℝ)))) :=
    { map_add := fun g₁ g₂ ↦ integral_add
        ((map_continuous g₁).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace g₁))
        ((map_continuous g₂).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace g₂))
      map_smul := fun c g ↦ by simp [integral_const_mul]
      bound := ⟨1, zero_lt_one, fun g ↦ by
        rw [one_mul]
        refine (norm_integral_le_of_norm_le_const (C := ‖g‖)
          (Eventually.of_forall fun t ↦ g.norm_coe_le_norm t)).trans_eq (by simp)⟩ }
  exact hlin.continuous

/-- **Fourier--Stieltjes uniqueness on $\mathbb{T} = \mathrm{AddCircle}(1)$** (Rudin, Thm. 1.3.6;
Baake--Grimm, Ch. 8): two Borel probability measures on `AddCircle (1 : ℝ)` with equal
Fourier--Stieltjes coefficients for all $n \in \mathbb{Z}$ are equal. -/
theorem eq_of_fourierStieltjesCircle_eq (μ ν : ProbabilityMeasure (AddCircle (1 : ℝ)))
    (h : ∀ n : ℤ, fourierStieltjesCircle (μ : Measure (AddCircle (1 : ℝ))) n =
      fourierStieltjesCircle (ν : Measure (AddCircle (1 : ℝ))) n) :
    μ = ν := by
  suffices htend : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) from tendsto_const_nhds_iff.mp htend
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  rw [tendsto_const_nhds_iff]
  let E : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
    { carrier := {g | ∫ t, g t ∂(μ : Measure (AddCircle (1 : ℝ))) =
        ∫ t, g t ∂(ν : Measure (AddCircle (1 : ℝ)))}
      zero_mem' := by simp
      add_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply]
        rw [integral_add
            ((map_continuous g₁).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace g₁))
            ((map_continuous g₂).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace g₂)),
          integral_add
            ((map_continuous g₁).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace g₁))
            ((map_continuous g₂).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace g₂)),
          hg₁, hg₂]
      smul_mem' := fun c {g} hg ↦ by
        change ∫ t, g t ∂(μ : Measure (AddCircle (1 : ℝ))) =
          ∫ t, g t ∂(ν : Measure (AddCircle (1 : ℝ))) at hg
        simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul,
          integral_const_mul, hg] }
  have hE_closed : IsClosed (E : Set C(AddCircle (1 : ℝ), ℂ)) :=
    isClosed_eq (continuous_integral_circleMeasure μ) (continuous_integral_circleMeasure ν)
  have htop : E = ⊤ := by
    rw [eq_top_iff, ← span_fourier_closure_eq_top (T := (1 : ℝ))]
    refine Submodule.topologicalClosure_minimal _ ?_ hE_closed
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact h n
  have hmem : f.toContinuousMap ∈ E := by rw [htop]; trivial
  exact hmem

/-- **Theorem 1.2 on the torus $\mathbb{T} = \mathrm{AddCircle}(1)$**:
$\nu_{F,\mathbb{T}} = \mu_{f,\mathbb{T}}$, proved via Fourier--Stieltjes uniqueness on
$\mathbb{T}$. -/
theorem fractalCircleMassDist_eq_ghostCircleMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    fractalCircleMassDist hq hA h0 = ghostCircleMeasure hq hA h0 :=
  eq_of_fourierStieltjesCircle_eq _ _
    (fourierStieltjesCircle_fractalCircleMassDist_eq_ghostCircleMeasure hq hA h0)

/-- The ghost measure $\mu_f$ assigns zero measure to $[0, 1]^c$. -/
theorem ghostMeasure_compl_Icc {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (h0 : 0 ∈ A) :
    ghostMeasure q A (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (tendsto_ghostProbMeasure hq hA h0) (G := (Icc (0 : ℝ) 1)ᶜ) isClosed_Icc.isOpen_compl
  have hzero :
      (fun k : ℕ ↦ (ghostProbMeasure hq hA h0 k : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ) = 0 := by
    ext k; simp [ghostApproxMeasure_compl_Icc (by omega : 0 < q) A k]
  rw [hzero, Pi.zero_def, liminf_const, coe_ghostProbMeasureLimit] at hlim
  exact nonpos_iff_eq_zero.mp hlim

/-- The fractal mass distribution $\nu_F$ assigns zero measure to $[0, 1]^c$. -/
theorem fractalMassDist_compl_Icc {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (h0 : 0 ∈ A) :
    fractalMassDist q A (Icc (0 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (missingDigitSet_subset_Icc q A))
    (fractalMassDist_compl_missingDigitSet hq hA h0)

/-- The fractal mass distribution $\nu_F$ assigns zero measure to the singleton `{1}`. -/
theorem fractalMassDist_singleton_one_eq_zero {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    fractalMassDist q A {(1 : ℝ)} = 0 := by
  by_cases hcard : 2 ≤ A.card
  · exact (nullSingletonClass_fractalMassDist hq hA h0 hcard).measure_singleton 1
  · have hm_pos : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
    have ha0 : a = 0 := (Finset.mem_singleton.mp (ha_eq ▸ h0)).symm
    have hA_eq : A = {0} := by rw [ha_eq, ha0]
    have h1_notMem : (1 : ℝ) ∉ missingDigitSet q A := by
      intro h1
      have hmem := missingDigitSet_subset_digitLevelSet q A 1 h1
      rw [hA_eq, digitLevelSet_succ, digitLevelSet_zero, mem_digitStepSet_iff] at hmem
      obtain ⟨b, hb, y, hy, hby⟩ := hmem
      rw [Finset.mem_singleton] at hb
      subst hb
      rw [digitContraction_apply, Nat.cast_zero, add_zero,
        div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (by omega))] at hby
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith [hy.2]
    exact measure_mono_null (Set.singleton_subset_iff.mpr h1_notMem)
      (fractalMassDist_compl_missingDigitSet hq hA h0)

private lemma ghostApproxMeasure_tail_Ioi_le {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) {m d : ℕ} :
    ghostApproxMeasure q A (m + d) (Ioi (1 - (q : ℝ)⁻¹ ^ m)) ≤
      ENNReal.ofReal (((A.card : ℝ)⁻¹) ^ m) := by
  have hm_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqmd_pos : (0 : ℝ) < (q : ℝ) ^ (m + d) := pow_pos hq_pos (m + d)
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hpow : q ^ (m + d) = q ^ d * q ^ m := by rw [pow_add, mul_comm]
  have hsub_mul : q ^ d * q ^ m - q ^ d * (q ^ m - 1) = q ^ d := by
    rw [← Nat.mul_sub, Nat.sub_sub_self h1, mul_one]
  rw [ghostApproxMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  have hterm_le (j : ℕ) (hj : j ∈ Finset.range (q ^ (m + d))) :
      (ENNReal.ofReal (digitSeq q A j : ℝ) •
        Measure.dirac ((j : ℝ) / (q : ℝ) ^ (m + d))) (Ioi (1 - (q : ℝ)⁻¹ ^ m)) ≤
        if q ^ d * (q ^ m - 1) ≤ j then
          ENNReal.ofReal (digitSeq q A (j - q ^ d * (q ^ m - 1)) : ℝ)
        else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_apply]
    by_cases hj_mem : (j : ℝ) / (q : ℝ) ^ (m + d) ∈ Ioi (1 - (q : ℝ)⁻¹ ^ m)
    · have hj_gt : (1 - (q : ℝ)⁻¹ ^ m) * (q : ℝ) ^ (m + d) < (j : ℝ) :=
        (lt_div_iff₀ hqmd_pos).mp (Set.mem_Ioi.mp hj_mem)
      have hmul_eq : (1 - (q : ℝ)⁻¹ ^ m) * (q : ℝ) ^ (m + d) =
          ((q ^ d * (q ^ m - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_pow, Nat.cast_one,
          pow_add, inv_pow]
        field_simp [(pow_pos hq_pos m).ne']
      rw [hmul_eq] at hj_gt
      have hj_ge : q ^ d * (q ^ m - 1) ≤ j := Nat.le_of_lt (by exact_mod_cast hj_gt)
      have hj_lt : j < q ^ (m + d) := Finset.mem_range.mp hj
      have hlt_qd : j - q ^ d * (q ^ m - 1) < q ^ d := by omega
      have hseq := congrArg (digitSeq q A)
        (show j = q ^ d * (q ^ m - 1) + (j - q ^ d * (q ^ m - 1)) by omega)
      rw [digitSeq_pow_mul_add hq h0 d (q ^ m - 1) hlt_qd] at hseq
      have hle_seq : digitSeq q A j ≤ digitSeq q A (j - q ^ d * (q ^ m - 1)) := by
        rw [hseq]
        rcases digitSeq_eq_zero_or_one q A (q ^ m - 1) with hq0 | hq1
        · simp [hq0]
        · simp [hq1]
      simp only [hj_mem, ↓reduceIte, hj_ge, Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hle_seq)
    · simp only [hj_mem, ↓reduceIte, mul_zero]; exact bot_le
  have hsum_shift :
      (∑ j ∈ Finset.range (q ^ (m + d)),
        if q ^ d * (q ^ m - 1) ≤ j then
          ENNReal.ofReal (digitSeq q A (j - q ^ d * (q ^ m - 1)) : ℝ)
        else 0) =
        ∑ r ∈ Finset.range (q ^ d), ENNReal.ofReal (digitSeq q A r : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ j - q ^ d * (q ^ m - 1)) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_filter] at hj₁ hj₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      have hadd : q ^ d * (q ^ m - 1) + q ^ d = q ^ d * q ^ m := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      exact ⟨q ^ d * (q ^ m - 1) + r,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.le_add_right _ _⟩, by omega⟩
    · intro _ _; rfl
  have hsum_card :
      (∑ r ∈ Finset.range (q ^ d), ENNReal.ofReal (digitSeq q A r : ℝ)) =
        ENNReal.ofReal ((A.card : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
    congr 1; exact_mod_cast sum_range_pow_digitSeq hq hA h0 d
  refine (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum hterm_le).trans_eq (hsum_shift.trans hsum_card)) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), pow_add, mul_inv, inv_pow,
    mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hm_pos.ne'), mul_one]

/-- The ghost measure $\mu_f$ assigns zero measure to the singleton `{1}`. -/
theorem ghostMeasure_singleton_one_eq_zero {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ghostMeasure q A {(1 : ℝ)} = 0 := by
  by_cases hcard : 2 ≤ A.card
  · have hm_gt1 : (1 : ℝ) < A.card := by exact_mod_cast (by omega : 1 < A.card)
    have hm_pos : (0 : ℝ) < A.card := zero_lt_one.trans hm_gt1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hpow_lim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((A.card : ℝ)⁻¹) ^ m)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hm_pos.le)
          (inv_lt_one_of_one_lt₀ hm_gt1))
    have hle (m : ℕ) : ghostMeasure q A {(1 : ℝ)} ≤ ENNReal.ofReal (((A.card : ℝ)⁻¹) ^ m) := by
      let U : Set ℝ := Ioi (1 - (q : ℝ)⁻¹ ^ m)
      have h1U : (1 : ℝ) ∈ U := by
        change 1 - (q : ℝ)⁻¹ ^ m < 1
        linarith [pow_pos (inv_pos.mpr hq_pos) m]
      have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (tendsto_ghostProbMeasure hq hA h0) isOpen_Ioi (G := U)
      rw [coe_ghostProbMeasureLimit] at hlim
      have hev : ∀ᶠ k in atTop,
          (ghostProbMeasure hq hA h0 k : Measure ℝ) U ≤
            ENNReal.ofReal (((A.card : ℝ)⁻¹) ^ m) := by
        filter_upwards [eventually_ge_atTop m] with k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [coe_ghostProbMeasure]
        exact ghostApproxMeasure_tail_Ioi_le hq hA h0
      exact (measure_mono (Set.singleton_subset_iff.mpr h1U)).trans
        (hlim.trans (Filter.liminf_le_of_frequently_le hev.frequently
          ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩))
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hpow_lim hle)
  · have hm_pos : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
    have ha0 : a = 0 := (Finset.mem_singleton.mp (ha_eq ▸ h0)).symm
    have hA_eq : A = {0} := by rw [ha_eq, ha0]
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (tendsto_ghostProbMeasure hq hA h0) isOpen_Ioi (G := Ioi (1 / 2 : ℝ))
    have hk_zero (k : ℕ) : ghostApproxMeasure q A k (Ioi (1 / 2 : ℝ)) = 0 := by
      rw [ghostApproxMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]
      suffices hsum : (∑ j ∈ Finset.range (q ^ k),
          (ENNReal.ofReal (digitSeq q A j : ℝ) •
            Measure.dirac ((j : ℝ) / (q : ℝ) ^ k)) (Ioi (1 / 2 : ℝ))) = 0 by
        rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [Measure.dirac_apply' _ measurableSet_Ioi]
      · have hseq0 : digitSeq q A j = 0 := by
          rw [digitSeq_eq_zero_iff_digits hq h0]
          by_contra! hall
          have hof_zero (L : List ℕ) (hL : ∀ d ∈ L, d = 0) : Nat.ofDigits q L = 0 := by
            induction L with
            | nil => rfl
            | cons d l ih =>
              simp [Nat.ofDigits_cons, hL d List.mem_cons_self,
                ih (fun x hx ↦ hL x (List.mem_cons_of_mem d hx))]
          exact hj0 ((Nat.ofDigits_digits q j).symm.trans (hof_zero _ fun d hd ↦ by
            simpa [hA_eq] using hall d hd))
        simp [hseq0]
    have hzero :
        (fun k : ℕ ↦ (ghostProbMeasure hq hA h0 k : Measure ℝ) (Ioi (1 / 2 : ℝ))) = 0 := by
      ext k; rw [coe_ghostProbMeasure]; exact hk_zero k
    rw [hzero, Pi.zero_def, liminf_const, coe_ghostProbMeasureLimit] at hlim
    exact measure_mono_null (Set.singleton_subset_iff.mpr (by norm_num))
      (nonpos_iff_eq_zero.mp hlim)

private lemma compl_Ico_eq_compl_Icc_union_singleton :
    (Ico (0 : ℝ) 1)ᶜ = (Icc (0 : ℝ) 1)ᶜ ∪ {(1 : ℝ)} := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_Ico, Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases h1 : x = 1
    · exact Or.inr h1
    · exact Or.inl fun hcc ↦ h ⟨hcc.1, lt_of_le_of_ne hcc.2 h1⟩
  · rintro (h | rfl)
    · exact fun hco ↦ h ⟨hco.1, hco.2.le⟩
    · simp

/-- The ghost measure $\mu_f$ assigns zero measure to $[0, 1)^c$. -/
theorem ghostMeasure_compl_Ico {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (h0 : 0 ∈ A) :
    ghostMeasure q A (Ico (0 : ℝ) 1)ᶜ = 0 := by
  rw [compl_Ico_eq_compl_Icc_union_singleton]
  exact measure_union_null (ghostMeasure_compl_Icc hq hA h0)
    (ghostMeasure_singleton_one_eq_zero hq hA h0)

/-- The fractal mass distribution $\nu_F$ assigns zero measure to $[0, 1)^c$. -/
theorem fractalMassDist_compl_Ico {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (h0 : 0 ∈ A) :
    fractalMassDist q A (Ico (0 : ℝ) 1)ᶜ = 0 := by
  rw [compl_Ico_eq_compl_Icc_union_singleton]
  exact measure_union_null (fractalMassDist_compl_Icc hq hA h0)
    (fractalMassDist_singleton_one_eq_zero hq hA h0)

/-- **Lifting circle equality to $[0, 1)$**: two Borel measures on $\mathbb{R}$ assigning zero
measure to $[0, 1)^c$ whose pushforwards along `toUnitCircle : ℝ → AddCircle (1 : ℝ)` agree are
equal on $\mathbb{R}$. -/
theorem eq_of_map_toUnitCircle_eq_of_compl_Ico {μ ν : Measure ℝ}
    (hμ : μ (Ico (0 : ℝ) 1)ᶜ = 0) (hν : ν (Ico (0 : ℝ) 1)ᶜ = 0)
    (hmap : μ.map toUnitCircle = ν.map toUnitCircle) :
    μ = ν := by
  let f : AddCircle (1 : ℝ) → ℝ :=
    fun θ ↦ (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0 θ : ℝ)
  have hf : Measurable f :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable
  have hid (κ : Measure ℝ) (hκ : κ (Ico (0 : ℝ) 1)ᶜ = 0) :
      (κ.map toUnitCircle).map f = κ := by
    rw [Measure.map_map hf measurable_toUnitCircle]
    have hae : (f ∘ toUnitCircle) =ᵐ[κ] id := by
      filter_upwards [ae_iff.mpr hκ] with x hx
      have hx' : x ∈ Ico (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hx
      change (AddCircle.equivIco (1 : ℝ) 0 (x : AddCircle (1 : ℝ)) : ℝ) = x
      rw [AddCircle.equivIco_coe_eq hx']
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hid μ hμ, hmap, hid ν hν]

/-- `ProbabilityMeasure ℝ` form of `eq_of_map_toUnitCircle_eq_of_compl_Ico`. -/
theorem probabilityMeasure_eq_of_map_toUnitCircle_eq_of_compl_Ico {μ ν : ProbabilityMeasure ℝ}
    (hμ : (μ : Measure ℝ) (Ico (0 : ℝ) 1)ᶜ = 0)
    (hν : (ν : Measure ℝ) (Ico (0 : ℝ) 1)ᶜ = 0)
    (hmap : μ.map toUnitCircle = ν.map toUnitCircle) :
    μ = ν := by
  refine ProbabilityMeasure.toMeasure_injective (eq_of_map_toUnitCircle_eq_of_compl_Ico hμ hν ?_)
  simpa only [ProbabilityMeasure.toMeasure_map] using congrArg (fun ρ : ProbabilityMeasure _ ↦
    (ρ : Measure (AddCircle (1 : ℝ)))) hmap

/-- **Theorem 1.2 in `ProbabilityMeasure ℝ`**: for every integer $q \ge 2$ and
subset $A \subseteq \{0, \ldots, q - 1\}$ containing $0$, `fractalProbMeasure hq hA h0` equals
`ghostProbMeasureLimit hq hA h0`, proved via Fourier--Stieltjes uniqueness on $\mathbb{T}$ and the
$[0, 1)$ lift. -/
theorem fractalProbMeasure_eq_ghostProbMeasureLimit {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    fractalProbMeasure hq hA h0 = ghostProbMeasureLimit hq hA h0 :=
  probabilityMeasure_eq_of_map_toUnitCircle_eq_of_compl_Ico
    (by rw [coe_fractalProbMeasure]; exact fractalMassDist_compl_Ico hq hA h0)
    (by rw [coe_ghostProbMeasureLimit]; exact ghostMeasure_compl_Ico hq hA h0)
    (fractalCircleMassDist_eq_ghostCircleMeasure hq hA h0)

/-- **Theorem 1.2**: For every integer $q \ge 2$ and subset
$A \subseteq \{0, \ldots, q - 1\}$ containing $0$, the standard mass distribution $\nu_F$ supported
on the missing-$q$-ary-digit set $F$ is equal to the ghost measure $\mu_f$ of the associated
$q$-automatic binary sequence $f$:
$$\nu_F = \mu_f.$$ -/
theorem fractalMassDist_eq_ghostMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    fractalMassDist q A = ghostMeasure q A := by
  rw [← coe_fractalProbMeasure hq hA h0, ← coe_ghostProbMeasureLimit hq hA h0,
    fractalProbMeasure_eq_ghostProbMeasureLimit hq hA h0]

/-- Self-similarity equation $\mu_f = \sum_{a \in A} |A|^{-1} (S_a)_* \mu_f$ for the ghost
measure `ghostMeasure`. -/
theorem ghostMeasure_eq_sum_map {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ} (hA : A ⊆ Finset.range q)
    (h0 : 0 ∈ A) :
    ghostMeasure q A =
      ∑ a : A, ENNReal.ofReal ((A.card : ℝ)⁻¹) • (ghostMeasure q A).map (digitIFS q A a) := by
  rw [← fractalMassDist_eq_ghostMeasure hq hA h0]
  exact fractalMassDist_eq_sum_map hq hA h0

/-- Identification of the ghost measure $\mu_f$ with the canonical Hutchinson self-similar
measure. -/
theorem ghostMeasure_eq_naturalSelfSimilarMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ghostMeasure q A =
      Dynamics.naturalSelfSimilarMeasure (digitIFS q A)
        (fun _ ↦ (q : ℝ)⁻¹) (Real.logb q A.card) := by
  rw [← fractalMassDist_eq_ghostMeasure hq hA h0]
  exact fractalMassDist_eq_naturalSelfSimilarMeasure hq hA h0

/-- The ghost measure $\mu_f$ assigns zero measure to the complement of $F$. -/
theorem ghostMeasure_compl_missingDigitSet {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ghostMeasure q A (missingDigitSet q A)ᶜ = 0 := by
  rw [← fractalMassDist_eq_ghostMeasure hq hA h0]
  exact fractalMassDist_compl_missingDigitSet hq hA h0

/-- The ghost measure $\mu_f$ is supported on $F$: $\mu_f(F) = 1$. -/
theorem ghostMeasure_missingDigitSet {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    ghostMeasure q A (missingDigitSet q A) = 1 := by
  rw [← fractalMassDist_eq_ghostMeasure hq hA h0]
  exact fractalMassDist_missingDigitSet hq hA h0

/-- When $q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, $0 \in A$, and $2 \le |A|$, the ghost
measure $\mu_f$ is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_ghostMeasure {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (hcard : 2 ≤ A.card) :
    NullSingletonClass (ghostMeasure q A) := by
  rw [← fractalMassDist_eq_ghostMeasure hq hA h0]
  exact nullSingletonClass_fractalMassDist hq hA h0 hcard

/-- When $q \ge 2$, $A \subseteq \{0, \ldots, q - 1\}$, $0 \in A$, and $|A| < q$, the ghost
measure $\mu_f$ and Lebesgue measure `volume` are mutually singular. -/
theorem mutuallySingular_ghostMeasure_volume {q : ℕ} (hq : 2 ≤ q) {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (hcard : A.card < q) :
    Measure.MutuallySingular (ghostMeasure q A) volume := by
  rw [← fractalMassDist_eq_ghostMeasure hq hA h0]
  exact mutuallySingular_fractalMassDist_volume hq hA h0 hcard

end UniquenessAndMainTheorem2

/-! ### 4. Middle-Thirds Cantor Specialization and Fourier--Stieltjes Sign Counterexample -/

section CantorAndSignCounterexample

/-- The standard Cantor measure $\nu_C$ supported on the middle-thirds Cantor set $C$. -/
noncomputable def cantorMassDist : Measure ℝ :=
  fractalMassDist 3 {0, 2}

/-- Definitional unfolding of `cantorMassDist`. -/
theorem cantorMassDist_def : cantorMassDist = fractalMassDist 3 {0, 2} := by rfl

/-- The ghost measure $\mu_c$ of the Cantor sequence $c$. -/
noncomputable def cantorGhostMeasure : Measure ℝ :=
  ghostMeasure 3 {0, 2}

/-- Definitional unfolding of `cantorGhostMeasure`. -/
theorem cantorGhostMeasure_def : cantorGhostMeasure = ghostMeasure 3 {0, 2} := by rfl

/-- `cantorMassDist` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_cantorMassDist : IsProbabilityMeasure cantorMassDist := by
  rw [cantorMassDist_def]
  exact isProbabilityMeasure_fractalMassDist (by decide) (by decide) (by simp)

/-- `cantorGhostMeasure` is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_cantorGhostMeasure : IsProbabilityMeasure cantorGhostMeasure := by
  rw [cantorGhostMeasure_def]
  exact isProbabilityMeasure_ghostMeasure (by decide) (by decide) (by simp)

/-- **Cantor corollary of Theorem 1.2** (Introduction): the Cantor measure $\nu_C$ is equal to the
ghost measure $\mu_c$ of the Cantor sequence. -/
theorem cantorMassDist_eq_cantorGhostMeasure : cantorMassDist = cantorGhostMeasure := by
  rw [cantorMassDist_def, cantorGhostMeasure_def]
  exact fractalMassDist_eq_ghostMeasure (by decide) (by decide) (by simp)

/-- The Cantor measure $\nu_C$ gives full mass to the middle-thirds Cantor set $C$. -/
theorem cantorMassDist_cantorSet : cantorMassDist cantorSet = 1 := by
  rw [cantorMassDist_def, ← missingDigitSet_cantor]
  exact fractalMassDist_missingDigitSet (by decide) (by decide) (by simp)

/-- The Cantor ghost measure $\mu_c$ gives full mass to the middle-thirds Cantor set $C$. -/
theorem cantorGhostMeasure_cantorSet : cantorGhostMeasure cantorSet = 1 := by
  rw [← cantorMassDist_eq_cantorGhostMeasure]
  exact cantorMassDist_cantorSet

/-- The Cantor measure $\nu_C$ is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_cantorMassDist : NullSingletonClass cantorMassDist := by
  rw [cantorMassDist_def]
  exact nullSingletonClass_fractalMassDist (by decide) (by decide) (by simp) (by decide)

/-- The Cantor measure $\nu_C$ and Lebesgue measure `volume` are mutually singular. -/
theorem mutuallySingular_cantorMassDist_volume :
    Measure.MutuallySingular cantorMassDist volume := by
  rw [cantorMassDist_def]
  exact mutuallySingular_fractalMassDist_volume (by decide) (by decide) (by simp) (by decide)

/-- Topological support of the $k$-th pure-point Cantor ghost approximation $\mu_{c,k}$:
$$\mathrm{supp}(\mu_{c,k}) = \{j / 3^k : 0 \le j < 3^k,\ c(j) = 1\}.$$ -/
theorem support_ghostApproxMeasure_cantor (k : ℕ) :
    (ghostApproxMeasure 3 {0, 2} k).support =
      {x : ℝ | ∃ j < 3 ^ k, cantorSeq j = 1 ∧ x = (j : ℝ) / (3 : ℝ) ^ k} := by
  simpa only [cantorSeq_def, Nat.cast_ofNat] using support_ghostApproxMeasure 3 ⟨0, by simp⟩ k

private lemma two_mul_add_one_le_pow_of_digitSeq_01 (k j : ℕ) (hj : j < 3 ^ k)
    (hseq : digitSeq 3 {0, 1} j = 1) : 2 * j + 1 ≤ 3 ^ k := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0; norm_num
  | succ k ih =>
    have hdiv_lt : j / 3 < 3 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hj)
    have hrec : digitSeq 3 {0, 1} j =
        if j % 3 ∈ ({0, 1} : Finset ℕ) then digitSeq 3 {0, 1} (j / 3) else 0 := by
      conv_lhs => rw [← Nat.div_add_mod j 3]
      exact digitSeq_mul_add (by decide) (by simp) (j / 3) (Nat.mod_lt j (by decide))
    rw [hrec] at hseq
    have hmem : j % 3 ∈ ({0, 1} : Finset ℕ) := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hseq
      exact zero_ne_one hseq
    simp only [hmem, ↓reduceIte] at hseq
    have hmod_le : j % 3 ≤ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
    have hih := ih (j / 3) hdiv_lt hseq
    have hj_eq : j = 3 * (j / 3) + j % 3 := (Nat.div_add_mod j 3).symm
    rw [pow_succ']; omega

private lemma sin_two_pi_ge_half_on_Icc {x : ℝ} (hx1 : (1 / 12 : ℝ) ≤ x)
    (hx2 : x ≤ (5 / 12 : ℝ)) : (1 / 2 : ℝ) ≤ Real.sin (2 * Real.pi * x) := by
  by_cases hmid : x ≤ 1 / 4
  · have hsin : Real.sin (Real.pi / 6) ≤ Real.sin (2 * Real.pi * x) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos, hx1], by nlinarith [Real.pi_pos, hmid]⟩
        (by nlinarith [Real.pi_pos, hx1])
    simpa [Real.sin_pi_div_six] using hsin
  · have hgt : 1 / 4 ≤ x := le_of_not_ge hmid
    have hsin : Real.sin (Real.pi / 6) ≤ Real.sin (Real.pi - 2 * Real.pi * x) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos, hx2], by nlinarith [Real.pi_pos, hgt]⟩
        (by nlinarith [Real.pi_pos, hx2])
    rw [Real.sin_pi_sub, Real.sin_pi_div_six] at hsin
    exact hsin

/-- **Fourier--Stieltjes sign-convention discrepancy counterexample** (Section 3,
Eq. `\eqref{hatnu}` vs. the negative-exponent formula for $\widehat{\mu_{f,k}}(n)$): for $q = 3$,
$A = \{0, 1\}$, and $n = 1$, using $+2\pi\mathrm{i}$ for $\nu_F$ (`fourierStieltjesPosReal`) and
$-2\pi\mathrm{i}$ for $\mu_f$ (`fourierStieltjesReal`) yields strictly non-real complex-conjugate
values, so $\widehat{\nu_F}^+(1) \ne \widehat{\mu_f}^-(1)$. -/
theorem
    fourierStieltjesPosReal_fractalMassDist_ne_fourierStieltjesReal_ghostMeasure_counterexample :
    fourierStieltjesPosReal (fractalMassDist 3 {0, 1}) 1 ≠
      fourierStieltjesReal (ghostMeasure 3 {0, 1}) 1 := by
  have hq : 2 ≤ 3 := by decide
  have hA : ({0, 1} : Finset ℕ) ⊆ Finset.range 3 := by decide
  have h0 : 0 ∈ ({0, 1} : Finset ℕ) := by simp
  intro heq
  have him_eq := congrArg Complex.im heq
  rw [fractalMassDist_eq_ghostMeasure hq hA h0, ← star_fourierStieltjesPosReal,
    RCLike.star_def, Complex.conj_im] at him_eq
  have him_zero : (fourierStieltjesPosReal (ghostMeasure 3 {0, 1}) 1).im = 0 := by linarith
  let gIm : ℝ →ᵇ ℝ :=
    { toFun := fun x : ℝ ↦ Real.sin (2 * Real.pi * x)
      continuous_toFun := by fun_prop
      map_bounded' := ⟨2, fun x y ↦ by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by
          linarith [Real.abs_sin_le_one (2 * Real.pi * x),
            Real.abs_sin_le_one (2 * Real.pi * y)])⟩ }
  have hlim :
      Tendsto (fun k : ℕ ↦ ∫ x : ℝ, gIm x ∂(ghostApproxMeasure 3 {0, 1} k)) atTop
        (𝓝 (∫ x : ℝ, gIm x ∂(ghostMeasure 3 {0, 1}))) := by
    simpa only [coe_ghostProbMeasure, coe_ghostProbMeasureLimit] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        (tendsto_ghostProbMeasure hq hA h0)) gIm
  have him_int :
      (fourierStieltjesPosReal (ghostMeasure 3 {0, 1}) 1).im =
        ∫ x : ℝ, gIm x ∂(ghostMeasure 3 {0, 1}) := by
    rw [fourierStieltjesPosReal_def]
    have hint :
        Integrable (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ)))
          (ghostMeasure 3 {0, 1}) := by
      have : IsProbabilityMeasure (ghostMeasure 3 {0, 1}) :=
        isProbabilityMeasure_ghostMeasure hq hA h0
      refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ ?_)
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    change Complex.imCLM (∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ))
      ∂(ghostMeasure 3 {0, 1})) = _
    rw [← Complex.imCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    change (Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ))).im =
      Real.sin (2 * Real.pi * x)
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have hge_eighth :
      ∀ k : ℕ, 2 ≤ k → (1 / 8 : ℝ) ≤ ∫ x : ℝ, gIm x ∂(ghostApproxMeasure 3 {0, 1} k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 + m = m + 2 by omega,
      integral_ghostApproxMeasure 3 {0, 1} (m + 2) gIm.continuous, smul_eq_mul,
      show ({0, 1} : Finset ℕ).card = 2 by decide]
    have hterm_nonneg (j : ℕ) (hj : j ∈ Finset.range (3 ^ (m + 2))) :
        0 ≤ (digitSeq 3 {0, 1} j : ℝ) * gIm ((j : ℝ) / (3 : ℝ) ^ (m + 2)) := by
      rcases digitSeq_eq_zero_or_one 3 {0, 1} j with h0j | h1j
      · simp [h0j]
      · refine mul_nonneg (Nat.cast_nonneg _) ?_
        have hj_bound := two_mul_add_one_le_pow_of_digitSeq_01 (m + 2) j
          (Finset.mem_range.mp hj) h1j
        have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (m + 2) := by positivity
        have hj_div : (j : ℝ) / (3 : ℝ) ^ (m + 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ h3_pos (by norm_num)]
          have hleR : 2 * (j : ℝ) + 1 ≤ (3 : ℝ) ^ (m + 2) := by exact_mod_cast hj_bound
          linarith
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    let S := (Finset.range (3 ^ m)).filter (fun r ↦ digitSeq 3 {0, 1} r = 1)
    let T := S.image (fun r ↦ 3 ^ (m + 1) + r)
    have hT_sub : T ⊆ Finset.range (3 ^ (m + 2)) := by
      intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      have hr_lt : r < 3 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      rw [Finset.mem_range, show 3 ^ (m + 2) = 3 ^ (m + 1) + 2 * 3 ^ (m + 1) by ring_nf]
      have hpow : 3 ^ m ≤ 2 * 3 ^ (m + 1) := by rw [pow_succ]; omega
      omega
    have hsum_T :
        ((S.card : ℝ) * (1 / 2 : ℝ)) ≤
          ∑ j ∈ T, (digitSeq 3 {0, 1} j : ℝ) * gIm ((j : ℝ) / (3 : ℝ) ^ (m + 2)) := by
      have hcard_T : T.card = S.card :=
        Finset.card_image_of_injective S fun _ _ h ↦ add_left_cancel h
      have hterm_T :
          ∀ j ∈ T, (1 / 2 : ℝ) ≤
            (digitSeq 3 {0, 1} j : ℝ) * gIm ((j : ℝ) / (3 : ℝ) ^ (m + 2)) := by
        intro j hj
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨hr_range, hr_seq⟩ := Finset.mem_filter.mp hr
        have hr_lt : r < 3 ^ m := Finset.mem_range.mp hr_range
        have hr_lt' : r < 3 ^ (m + 1) := lt_of_lt_of_le hr_lt (by rw [pow_succ]; omega)
        have hseq_1 : digitSeq 3 {0, 1} 1 = 1 := by
          simpa [digitSeq_zero_of_ne_zero (show (3 : ℕ) ≠ 0 by decide)] using
            digitSeq_mul_add hq h0 0 (show 1 < 3 by decide)
        have hj_seq : digitSeq 3 {0, 1} (3 ^ (m + 1) + r) = 1 := by
          rw [show 3 ^ (m + 1) + r = 3 ^ (m + 1) * 1 + r by ring,
            digitSeq_pow_mul_add hq h0 (m + 1) 1 hr_lt', hseq_1, hr_seq, mul_one]
        have hr_bound := two_mul_add_one_le_pow_of_digitSeq_01 m r hr_lt hr_seq
        have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
        have h3m2_pos : (0 : ℝ) < (3 : ℝ) ^ (m + 2) := by positivity
        have hx1 : (1 / 12 : ℝ) ≤ ((3 ^ (m + 1) + r : ℕ) : ℝ) / (3 : ℝ) ^ (m + 2) := by
          rw [div_le_div_iff₀ (by norm_num) h3m2_pos]; push_cast
          rw [show (3 : ℝ) ^ (m + 2) = 9 * (3 : ℝ) ^ m by ring,
            show (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m by ring]
          nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r), h3m_pos]
        have hx2 : ((3 ^ (m + 1) + r : ℕ) : ℝ) / (3 : ℝ) ^ (m + 2) ≤ (5 / 12 : ℝ) := by
          rw [div_le_div_iff₀ h3m2_pos (by norm_num)]; push_cast
          have hrR : 2 * (r : ℝ) + 1 ≤ (3 : ℝ) ^ m := by exact_mod_cast hr_bound
          rw [show (3 : ℝ) ^ (m + 2) = 9 * (3 : ℝ) ^ m by ring,
            show (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m by ring]
          linarith
        rw [hj_seq, Nat.cast_one, one_mul]
        exact sin_two_pi_ge_half_on_Icc hx1 hx2
      calc (S.card : ℝ) * (1 / 2 : ℝ)
          = (T.card : ℝ) * (1 / 2 : ℝ) := by rw [hcard_T]
        _ = ∑ j ∈ T, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ T, (digitSeq 3 {0, 1} j : ℝ) * gIm ((j : ℝ) / (3 : ℝ) ^ (m + 2)) :=
            Finset.sum_le_sum hterm_T
    have hS_card : (S.card : ℝ) = (2 : ℝ) ^ m := by
      have hsum_nat : ∑ r ∈ Finset.range (3 ^ m), digitSeq 3 {0, 1} r = S.card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rcases digitSeq_eq_zero_or_one 3 {0, 1} r with h | h <;> simp [h]
      have hsum_pow := sum_range_pow_digitSeq hq hA h0 m
      rw [show ({0, 1} : Finset ℕ).card = 2 by decide] at hsum_pow
      exact_mod_cast hsum_nat.symm.trans hsum_pow
    have hmul_le := mul_le_mul_of_nonneg_left
      (hsum_T.trans (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun j hj _ ↦
        hterm_nonneg j hj)) (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 2))⁻¹)
    rw [hS_card] at hmul_le
    refine le_trans ?_ hmul_le
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m by ring]
    field_simp [h2m]; norm_num
  have hlim_ge : (1 / 8 : ℝ) ≤ ∫ x : ℝ, gIm x ∂(ghostMeasure 3 {0, 1}) :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨2, hge_eighth⟩)
  linarith

end CantorAndSignCounterexample

end Papers.arxiv_2011_10722
