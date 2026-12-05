module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudheesh Kattumannil, "A new goodness of
   fit test for normal distribution based on Stein's characterization", arXiv:2001.07932 (v4),
   https://arxiv.org/abs/2001.07932 (source Skk_22_November_2023.tex). Original paper copyright
   (c) 2020-2023 Sudheesh Kattumannil, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.SteinMethod.NormalEquation.Characterization
public import PaperLib.Probability.SteinMethod.ZeroBias.Cdf
public import PaperLib.Statistics.Asymptotic.UStatistic
public import PaperLib.Statistics.Clustering.Standardization

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Core Definitions for Kattumannil (2023), `arXiv:2001.07932v4`

Core mathematical definitions and kernel regularity bounds for Sudheesh K. Kattumannil,
*A new goodness of fit test for normal distribution based on Stein's characterization*
(`arXiv:2001.07932v4`, `Skk_22_November_2023.tex`), inside `namespace Papers.arxiv_2001_07932`
and reusing canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2001_07932.steinEvalFn`: variance-normalized zero-bias functional
  $e_X(x) = \frac{1}{\sigma^2} \mathbb{E}[X(X - x)\mathbf{1}(X \le x)]$ (Section 2, line 73).
* `Papers.arxiv_2001_07932.steinDepartureStar`, `Papers.arxiv_2001_07932.steinDeparture`:
  departure measures $\Delta^*(F) = \int (e_X(x) - F(x))\,\mathrm{d}F(x)$ and
  $\Delta(F) = \frac{\Delta_1(F)}{2\sigma^2} - \frac{1}{2}$ (Section 2, Equation (4)).
* `Papers.arxiv_2001_07932.steinKernel`, `Papers.arxiv_2001_07932.steinDeltaOne`,
  `Papers.arxiv_2001_07932.steinUStatOne`, `Papers.arxiv_2001_07932.steinDeltaHat`:
  symmetric degree-$2$ kernel $h(x_1, x_2) = \min(x_1, x_2)^2 - x_1 x_2$,
  population expectation $\Delta_1(F)$, U-statistic $\widehat{\Delta}_1$, and scale-invariant
  test statistic $\widehat{\Delta} = \frac{\widehat{\Delta}_1}{2 S^2} - \frac{1}{2}$.
* `Papers.arxiv_2001_07932.varianceKernel`, `Papers.arxiv_2001_07932.steinEffectiveKernel`,
  `Papers.arxiv_2001_07932.absDiffKernel`: degree-$2$ sample-variance kernel
  $(x_1 - x_2)^2 / 2$, combined delta-method kernel
  $h(x_1, x_2) - (\Delta_1(F)/\sigma^2)\cdot(x_1 - x_2)^2/2$, and absolute-difference kernel.
* `Papers.arxiv_2001_07932.steinSigmaOneSq`, `Papers.arxiv_2001_07932.steinVarFormula`,
  `Papers.arxiv_2001_07932.steinDeltaOneVar`, `Papers.arxiv_2001_07932.steinClaimedAsympVar`,
  `Papers.arxiv_2001_07932.steinClaimedNullVar`, `Papers.arxiv_2001_07932.steinTrueAsympVar`:
  asymptotic variance quantities for Theorem 2 and Corollaries 1–2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2001_07932

/-! ### 1. Zero-Bias Functional, Departure Measures, and U-Statistic Kernels -/

section CoreDefinitions

/-- Variance-normalized zero-bias functional
$e_X(x) = \frac{1}{\sigma^2} \int_{(-\infty, x]} t(t - x)\,\mathrm{d}\mu(t)$,
where $\sigma^2 = \mathrm{Var}(\mathrm{id}; \mu)$ (Section 2, line 73). -/
def steinEvalFn (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (∫ t in Set.Iic x, t * (t - x) ∂μ) / Var[id; μ]

/-- Definitional unfolding of `steinEvalFn`. -/
lemma steinEvalFn_def (μ : Measure ℝ) :
    steinEvalFn μ = fun x ↦ (∫ t in Set.Iic x, t * (t - x) ∂μ) / Var[id; μ] := by
  rfl

/-- Pointwise evaluation of `steinEvalFn`. -/
@[simp]
lemma steinEvalFn_apply (μ : Measure ℝ) (x : ℝ) :
    steinEvalFn μ x = (∫ t in Set.Iic x, t * (t - x) ∂μ) / Var[id; μ] := by
  rfl

/-- Random-variable pullback identity for `steinEvalFn`:
`steinEvalFn (P.map X) x = (∫ ω in X ⁻¹' Set.Iic x, X ω * (X ω - x) ∂P) / Var[X; P]`. -/
theorem steinEvalFn_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    steinEvalFn (P.map X) x =
      (∫ ω in X ⁻¹' Set.Iic x, X ω * (X ω - x) ∂P) / Var[X; P] := by
  rw [steinEvalFn_apply, ← integral_indicator measurableSet_Iic]
  have hind : AEStronglyMeasurable ((Set.Iic x).indicator (fun t : ℝ ↦ t * (t - x))) (P.map X) :=
    ((continuous_id.mul (continuous_id.sub continuous_const)).measurable.indicator
      measurableSet_Iic).aestronglyMeasurable
  rw [integral_map hX hind]
  have hnull : NullMeasurableSet (X ⁻¹' Set.Iic x) P :=
    hX.nullMeasurableSet_preimage measurableSet_Iic
  rw [← integral_indicator₀ hnull, variance_map aemeasurable_id hX]
  rfl

/-- Departure measure $\Delta^*(F) = \int_{-\infty}^{\infty} (e_X(x) - F(x))\,\mathrm{d}F(x)$
(Section 2, unnumbered display on lines 88–90). -/
def steinDepartureStar (μ : Measure ℝ) : ℝ :=
  ∫ x, (steinEvalFn μ x - ProbabilityTheory.cdf μ x) ∂μ

/-- Definitional unfolding of `steinDepartureStar`. -/
lemma steinDepartureStar_def (μ : Measure ℝ) :
    steinDepartureStar μ = ∫ x, (steinEvalFn μ x - ProbabilityTheory.cdf μ x) ∂μ := by
  rfl

/-- Symmetric degree-$2$ U-statistic kernel
$h(x_1, x_2) = \min(x_1, x_2)^2 - x_1 x_2$ (Section 2, line 115). -/
def steinKernel (y : Fin 2 → ℝ) : ℝ :=
  (min (y 0) (y 1)) ^ 2 - y 0 * y 1

/-- Definitional unfolding of `steinKernel`. -/
lemma steinKernel_def :
    steinKernel = fun y : Fin 2 → ℝ ↦ (min (y 0) (y 1)) ^ 2 - y 0 * y 1 := by
  rfl

/-- Pointwise evaluation of `steinKernel`. -/
@[simp]
lemma steinKernel_apply (y : Fin 2 → ℝ) :
    steinKernel y = (min (y 0) (y 1)) ^ 2 - y 0 * y 1 := by
  rfl

/-- Population expectation $\Delta_1(F) = \mathbb{E}[\min(X_1, X_2)^2 - X_1 X_2]$
(Section 2, line 119). -/
def steinDeltaOne (μ : Measure ℝ) : ℝ :=
  ProbabilityTheory.uStatMean μ steinKernel

/-- Definitional unfolding of `steinDeltaOne`. -/
lemma steinDeltaOne_def (μ : Measure ℝ) :
    steinDeltaOne μ = ProbabilityTheory.uStatMean μ steinKernel := by
  rfl

/-- Symmetrized departure measure $\Delta(F) = \frac{\Delta_1(F)}{2\sigma^2} - \frac{1}{2}$
(Section 2, Equation (4)). -/
def steinDeparture (μ : Measure ℝ) : ℝ :=
  steinDeltaOne μ / (2 * Var[id; μ]) - 1 / 2

/-- Definitional unfolding of `steinDeparture`. -/
lemma steinDeparture_def (μ : Measure ℝ) :
    steinDeparture μ = steinDeltaOne μ / (2 * Var[id; μ]) - 1 / 2 := by
  rfl

/-- Complete ordered U-statistic $\widehat{\Delta}_1$ for `steinKernel` (Section 2, line 117). -/
def steinUStatOne {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ProbabilityTheory.orderedUStatistic steinKernel x

/-- Definitional unfolding of `steinUStatOne`. -/
lemma steinUStatOne_def {ι : Type*} [Fintype ι] :
    (steinUStatOne : (ι → ℝ) → ℝ) = ProbabilityTheory.orderedUStatistic steinKernel := by
  rfl

/-- Pointwise evaluation of `steinUStatOne`. -/
@[simp]
lemma steinUStatOne_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    steinUStatOne x = ProbabilityTheory.orderedUStatistic steinKernel x := by
  rfl

/-- Scale-invariant Stein goodness-of-fit test statistic
$\widehat{\Delta} = \frac{\widehat{\Delta}_1}{2 S^2} - \frac{1}{2}$ (Section 2, line 121). -/
def steinDeltaHat {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  steinUStatOne x / (2 * ProbabilityTheory.unbiasedSampleVariance x) - 1 / 2

/-- Definitional unfolding of `steinDeltaHat`. -/
lemma steinDeltaHat_def {ι : Type*} [Fintype ι] :
    (steinDeltaHat : (ι → ℝ) → ℝ) =
      fun x ↦ steinUStatOne x / (2 * ProbabilityTheory.unbiasedSampleVariance x) - 1 / 2 := by
  rfl

/-- Pointwise evaluation of `steinDeltaHat`. -/
lemma steinDeltaHat_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    steinDeltaHat x =
      steinUStatOne x / (2 * ProbabilityTheory.unbiasedSampleVariance x) - 1 / 2 := by
  rfl

/-- Symmetric degree-$2$ sample-variance kernel $k_{\mathrm{var}}(x_1, x_2) = (x_1 - x_2)^2 / 2$. -/
def varianceKernel (y : Fin 2 → ℝ) : ℝ :=
  (y 0 - y 1) ^ 2 / 2

/-- Definitional unfolding of `varianceKernel`. -/
lemma varianceKernel_def :
    varianceKernel = fun y : Fin 2 → ℝ ↦ (y 0 - y 1) ^ 2 / 2 := by
  rfl

/-- Pointwise evaluation of `varianceKernel`. -/
@[simp]
lemma varianceKernel_apply (y : Fin 2 → ℝ) :
    varianceKernel y = (y 0 - y 1) ^ 2 / 2 := by
  rfl

/-- Combined degree-$2$ kernel governing the exact asymptotic expansion of
$\widehat{\Delta} - \Delta(F)$:
$h_{\mathrm{eff}}(x_1, x_2) = h(x_1, x_2) - \frac{\Delta_1(F)}{\sigma^2} \frac{(x_1 - x_2)^2}{2}$.
-/
def steinEffectiveKernel (μ : Measure ℝ) (y : Fin 2 → ℝ) : ℝ :=
  steinKernel y - (steinDeltaOne μ / Var[id; μ]) * varianceKernel y

/-- Definitional unfolding of `steinEffectiveKernel`. -/
lemma steinEffectiveKernel_def (μ : Measure ℝ) :
    steinEffectiveKernel μ =
      fun y : Fin 2 → ℝ ↦ steinKernel y - (steinDeltaOne μ / Var[id; μ]) * varianceKernel y := by
  rfl

/-- Pointwise evaluation of `steinEffectiveKernel`. -/
@[simp]
lemma steinEffectiveKernel_apply (μ : Measure ℝ) (y : Fin 2 → ℝ) :
    steinEffectiveKernel μ y =
      steinKernel y - (steinDeltaOne μ / Var[id; μ]) * varianceKernel y := by
  rfl

/-- Symmetric absolute-difference kernel $|x_1 - x_2|$ appearing in the location-shift identity
for `steinUStatOne`. -/
def absDiffKernel (y : Fin 2 → ℝ) : ℝ :=
  |y 0 - y 1|

/-- Definitional unfolding of `absDiffKernel`. -/
lemma absDiffKernel_def :
    absDiffKernel = fun y : Fin 2 → ℝ ↦ |y 0 - y 1| := by
  rfl

/-- Pointwise evaluation of `absDiffKernel`. -/
@[simp]
lemma absDiffKernel_apply (y : Fin 2 → ℝ) :
    absDiffKernel y = |y 0 - y 1| := by
  rfl

/-- First-order Hoeffding projection variance $\sigma_1^2 = \mathrm{Var}(E[h(X_1, X_2) \mid X_1])$
(Equation (7)). -/
def steinSigmaOneSq (μ : Measure ℝ) : ℝ :=
  Var[ProbabilityTheory.uStatProj1 μ steinKernel; μ]

/-- Definitional unfolding of `steinSigmaOneSq`. -/
lemma steinSigmaOneSq_def (μ : Measure ℝ) :
    steinSigmaOneSq μ = Var[ProbabilityTheory.uStatProj1 μ steinKernel; μ] := by
  rfl

/-- Nonnegativity of `steinSigmaOneSq μ`. -/
theorem steinSigmaOneSq_nonneg (μ : Measure ℝ) : 0 ≤ steinSigmaOneSq μ :=
  variance_nonneg _ _

/-- Paper Equation (6) variance expression
$\mathrm{Var}(X^2 \bar{F}(X) + \int_{-\infty}^X y^2\,\mathrm{d}F(y))$. -/
def steinVarFormula (μ : Measure ℝ) : ℝ :=
  Var[fun x ↦ x ^ 2 * (1 - ProbabilityTheory.cdf μ x) + ∫ y in Set.Iic x, y ^ 2 ∂μ; μ]

/-- Definitional unfolding of `steinVarFormula`. -/
lemma steinVarFormula_def (μ : Measure ℝ) :
    steinVarFormula μ =
      Var[fun x ↦ x ^ 2 * (1 - ProbabilityTheory.cdf μ x) + ∫ y in Set.Iic x, y ^ 2 ∂μ; μ] := by
  rfl

/-- Nonnegativity of `steinVarFormula μ`. -/
theorem steinVarFormula_nonneg (μ : Measure ℝ) : 0 ≤ steinVarFormula μ :=
  variance_nonneg _ _

/-- Asymptotic variance $4 \sigma_1^2$ of $\sqrt{n}(\widehat{\Delta}_1 - \Delta_1(F))$
(Theorem 2). -/
def steinDeltaOneVar (μ : Measure ℝ) : ℝ :=
  4 * steinSigmaOneSq μ

/-- Definitional unfolding of `steinDeltaOneVar`. -/
lemma steinDeltaOneVar_def (μ : Measure ℝ) :
    steinDeltaOneVar μ = 4 * steinSigmaOneSq μ := by
  rfl

/-- Nonnegativity of `steinDeltaOneVar μ`. -/
theorem steinDeltaOneVar_nonneg (μ : Measure ℝ) : 0 ≤ steinDeltaOneVar μ :=
  mul_nonneg (by norm_num) (steinSigmaOneSq_nonneg μ)

/-- Asymptotic variance $\sigma_1^2 / \sigma^4$ claimed in Corollary 1. -/
def steinClaimedAsympVar (μ : Measure ℝ) : ℝ :=
  steinSigmaOneSq μ / (Var[id; μ]) ^ 2

/-- Definitional unfolding of `steinClaimedAsympVar`. -/
lemma steinClaimedAsympVar_def (μ : Measure ℝ) :
    steinClaimedAsympVar μ = steinSigmaOneSq μ / (Var[id; μ]) ^ 2 := by
  rfl

/-- Nonnegativity of `steinClaimedAsympVar μ`. -/
theorem steinClaimedAsympVar_nonneg (μ : Measure ℝ) : 0 ≤ steinClaimedAsympVar μ :=
  div_nonneg (steinSigmaOneSq_nonneg μ) (sq_nonneg _)

/-- Null asymptotic variance $\sigma_0^2 = \frac{1}{\sigma^4} \mathrm{Var}(X^2 \bar{F}(X) +
\int_{-\infty}^X y^2\,\mathrm{d}F(y))$ claimed in Corollary 2 (Equation (10)). -/
def steinClaimedNullVar (μ : Measure ℝ) : ℝ :=
  steinVarFormula μ / (Var[id; μ]) ^ 2

/-- Definitional unfolding of `steinClaimedNullVar`. -/
lemma steinClaimedNullVar_def (μ : Measure ℝ) :
    steinClaimedNullVar μ = steinVarFormula μ / (Var[id; μ]) ^ 2 := by
  rfl

/-- Nonnegativity of `steinClaimedNullVar μ`. -/
theorem steinClaimedNullVar_nonneg (μ : Measure ℝ) : 0 ≤ steinClaimedNullVar μ :=
  div_nonneg (steinVarFormula_nonneg μ) (sq_nonneg _)

/-- Exact asymptotic variance of $\sqrt{n}(\widehat{\Delta} - \Delta(F))$ accounting for the
sample-variance denominator $S^2$:
$\mathrm{Var}(\mathrm{uStatProj1}\,\mu\,h_{\mathrm{eff}}) / \sigma^4$. -/
def steinTrueAsympVar (μ : Measure ℝ) : ℝ :=
  Var[ProbabilityTheory.uStatProj1 μ (steinEffectiveKernel μ); μ] / (Var[id; μ]) ^ 2

/-- Definitional unfolding of `steinTrueAsympVar`. -/
lemma steinTrueAsympVar_def (μ : Measure ℝ) :
    steinTrueAsympVar μ =
      Var[ProbabilityTheory.uStatProj1 μ (steinEffectiveKernel μ); μ] / (Var[id; μ]) ^ 2 := by
  rfl

/-- Nonnegativity of `steinTrueAsympVar μ`. -/
theorem steinTrueAsympVar_nonneg (μ : Measure ℝ) : 0 ≤ steinTrueAsympVar μ :=
  div_nonneg (variance_nonneg _ _) (sq_nonneg _)

end CoreDefinitions

/-! ### 2. Kernel Symmetry, Measurability, and Moment Regularity -/

section KernelRegularity

private lemma perm_fin_two_cases (e : Equiv.Perm (Fin 2)) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;> simp_all

/-- Continuity of `steinKernel`. -/
theorem continuous_steinKernel : Continuous steinKernel := by
  have hfun : steinKernel = fun y : Fin 2 → ℝ ↦ (min (y 0) (y 1)) ^ 2 - y 0 * y 1 :=
    steinKernel_def
  rw [hfun]
  fun_prop

/-- Borel measurability of `steinKernel`. -/
theorem measurable_steinKernel : Measurable steinKernel :=
  continuous_steinKernel.measurable

/-- `steinKernel` is permutation-invariant. -/
theorem isSymmetricKernel_steinKernel : ProbabilityTheory.IsSymmetricKernel steinKernel := by
  intro e y
  rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [steinKernel_apply, h0, h1]
  · simp [steinKernel_apply, h0, h1, min_comm, mul_comm]

/-- Pointwise quadratic domination `|steinKernel y| ≤ 2 * (y 0 ^ 2 + y 1 ^ 2)`. -/
theorem abs_steinKernel_le (y : Fin 2 → ℝ) : |steinKernel y| ≤ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
  rw [steinKernel_apply]
  rcases le_total (y 0) (y 1) with h | h
  · rw [min_eq_left h, abs_le]
    constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 0 + y 1)]
  · rw [min_eq_right h, abs_le]
    constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 0 + y 1)]

/-- Pointwise quartic domination `steinKernel y ^ 2 ≤ 4 * (y 0 ^ 4 + y 1 ^ 4)`. -/
theorem steinKernel_sq_le (y : Fin 2 → ℝ) : steinKernel y ^ 2 ≤ 4 * (y 0 ^ 4 + y 1 ^ 4) := by
  rw [steinKernel_apply]
  have hsq : ∀ u v : ℝ, (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v ↦ by
    nlinarith [sq_nonneg (u + v)]
  have h1 := hsq (min (y 0) (y 1) ^ 2) (y 0 * y 1)
  have hmin4 : (min (y 0) (y 1) ^ 2) ^ 2 ≤ y 0 ^ 4 + y 1 ^ 4 := by
    rcases le_total (y 0) (y 1) with h | h
    · rw [min_eq_left h]; nlinarith [sq_nonneg (y 1 ^ 2)]
    · rw [min_eq_right h]; nlinarith [sq_nonneg (y 0 ^ 2)]
  have hprod4 : (y 0 * y 1) ^ 2 ≤ (y 0 ^ 4 + y 1 ^ 4) / 2 := by
    nlinarith [sq_nonneg (y 0 ^ 2 - y 1 ^ 2)]
  have hnn : 0 ≤ y 0 ^ 4 + y 1 ^ 4 := by positivity
  linarith

/-- Whenever `id ∈ L^2(μ)`, `steinKernel` is integrable under `μ^{\otimes 2}`. -/
theorem integrable_steinKernel_of_memLp_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    Integrable steinKernel (Measure.pi fun _ : Fin 2 ↦ μ) := by
  let π2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa [sq_abs] using h2.integrable_sq
  have h0 : Integrable (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) π2 :=
    integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 0) hsq
  have h1 : Integrable (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) π2 :=
    integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 1) hsq
  refine ((h0.add h1).const_mul 2).mono' measurable_steinKernel.aestronglyMeasurable ?_
  refine ae_of_all _ fun y ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_steinKernel_le y

/-- Whenever `id ∈ L^4(μ)`, `steinKernel` belongs to `L^2(μ^{\otimes 2})`. -/
theorem memLp_steinKernel_of_memLp_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : MemLp (id : ℝ → ℝ) 4 μ) :
    MemLp steinKernel 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  let π2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  have h4_norm : Integrable (fun x : ℝ ↦ x ^ 4) μ := by
    have hi := h4.integrable_norm_rpow (by norm_num) (by norm_num)
    refine hi.congr (ae_of_all _ fun x ↦ ?_)
    have he : |(x : ℝ)| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]
      ring
    simpa [Real.norm_eq_abs, id_eq] using he
  have h0 : Integrable (fun y : Fin 2 → ℝ ↦ y 0 ^ 4) π2 :=
    integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 0) h4_norm
  have h1 : Integrable (fun y : Fin 2 → ℝ ↦ y 1 ^ 4) π2 :=
    integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 1) h4_norm
  refine (memLp_two_iff_integrable_sq measurable_steinKernel.aestronglyMeasurable).mpr ?_
  refine ((h0.add h1).const_mul 4).mono'
    (measurable_steinKernel.pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun y ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact steinKernel_sq_le y

/-- Continuity of `varianceKernel`. -/
theorem continuous_varianceKernel : Continuous varianceKernel := by
  have hfun : varianceKernel = fun y : Fin 2 → ℝ ↦ (y 0 - y 1) ^ 2 / 2 := varianceKernel_def
  rw [hfun]
  fun_prop

/-- Borel measurability of `varianceKernel`. -/
theorem measurable_varianceKernel : Measurable varianceKernel :=
  continuous_varianceKernel.measurable

/-- `varianceKernel` is permutation-invariant. -/
theorem isSymmetricKernel_varianceKernel : ProbabilityTheory.IsSymmetricKernel varianceKernel := by
  intro e y
  rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [varianceKernel_apply, h0, h1]
  · simp only [varianceKernel_apply, Function.comp_apply, h0, h1]
    ring

/-- Whenever `id ∈ L^2(μ)`, `varianceKernel` is integrable under `μ^{\otimes 2}`. -/
theorem integrable_varianceKernel_of_memLp_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    Integrable varianceKernel (Measure.pi fun _ : Fin 2 ↦ μ) := by
  let π2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by simpa [sq_abs] using h2.integrable_sq
  have h0 : Integrable (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) π2 :=
    integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 0) hsq
  have h1 : Integrable (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) π2 :=
    integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 1) hsq
  refine (h0.add h1).mono' measurable_varianceKernel.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [varianceKernel_apply, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
  nlinarith [sq_nonneg (y 0 + y 1)]

/-- Whenever `id ∈ L^4(μ)`, `varianceKernel` belongs to `L^2(μ^{\otimes 2})`. -/
theorem memLp_varianceKernel_of_memLp_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : MemLp (id : ℝ → ℝ) 4 μ) :
    MemLp varianceKernel 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  let π2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  have h4_norm : Integrable (fun x : ℝ ↦ x ^ 4) μ := by
    have hi := h4.integrable_norm_rpow (by norm_num) (by norm_num)
    refine hi.congr (ae_of_all _ fun x ↦ ?_)
    have he : |(x : ℝ)| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    simpa [Real.norm_eq_abs, id_eq] using he
  have h0 : Integrable (fun y : Fin 2 → ℝ ↦ y 0 ^ 4) π2 :=
    integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 0) h4_norm
  have h1 : Integrable (fun y : Fin 2 → ℝ ↦ y 1 ^ 4) π2 :=
    integrable_comp_eval (μ := fun _ : Fin 2 ↦ μ) (i := 1) h4_norm
  refine (memLp_two_iff_integrable_sq measurable_varianceKernel.aestronglyMeasurable).mpr ?_
  refine ((h0.add h1).const_mul 2).mono'
    (measurable_varianceKernel.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), varianceKernel_apply]
  have h1' : (y 0 - y 1) ^ 2 ≤ 2 * (y 0 ^ 2 + y 1 ^ 2) := by nlinarith [sq_nonneg (y 0 + y 1)]
  have h2' : ((y 0 - y 1) ^ 2) ^ 2 ≤ (2 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1' 2
  nlinarith [sq_nonneg (y 0 ^ 2 - y 1 ^ 2)]

/-- Continuity of `steinEffectiveKernel μ`. -/
theorem continuous_steinEffectiveKernel (μ : Measure ℝ) : Continuous (steinEffectiveKernel μ) := by
  rw [steinEffectiveKernel_def]
  exact continuous_steinKernel.sub (continuous_const.mul continuous_varianceKernel)

/-- Borel measurability of `steinEffectiveKernel μ`. -/
theorem measurable_steinEffectiveKernel (μ : Measure ℝ) : Measurable (steinEffectiveKernel μ) :=
  (continuous_steinEffectiveKernel μ).measurable

/-- `steinEffectiveKernel μ` is permutation-invariant. -/
theorem isSymmetricKernel_steinEffectiveKernel (μ : Measure ℝ) :
    ProbabilityTheory.IsSymmetricKernel (steinEffectiveKernel μ) := by
  intro e y
  simp only [steinEffectiveKernel_apply]
  rw [isSymmetricKernel_steinKernel e y, isSymmetricKernel_varianceKernel e y]

/-- Whenever `id ∈ L^2(μ)`, `steinEffectiveKernel μ` is integrable under `μ^{\otimes 2}`. -/
theorem integrable_steinEffectiveKernel_of_memLp_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    Integrable (steinEffectiveKernel μ) (Measure.pi fun _ : Fin 2 ↦ μ) := by
  rw [steinEffectiveKernel_def]
  exact (integrable_steinKernel_of_memLp_two h2).sub
    ((integrable_varianceKernel_of_memLp_two h2).const_mul _)

/-- Whenever `id ∈ L^4(μ)`, `steinEffectiveKernel μ` belongs to `L^2(μ^{\otimes 2})`. -/
theorem memLp_steinEffectiveKernel_of_memLp_four {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h4 : MemLp (id : ℝ → ℝ) 4 μ) :
    MemLp (steinEffectiveKernel μ) 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  rw [steinEffectiveKernel_def]
  exact (memLp_steinKernel_of_memLp_four h4).sub
    ((memLp_varianceKernel_of_memLp_four h4).const_mul _)

/-- Continuity of `absDiffKernel`. -/
theorem continuous_absDiffKernel : Continuous absDiffKernel := by
  have hfun : absDiffKernel = fun y : Fin 2 → ℝ ↦ |y 0 - y 1| := absDiffKernel_def
  rw [hfun]
  fun_prop

/-- Borel measurability of `absDiffKernel`. -/
theorem measurable_absDiffKernel : Measurable absDiffKernel :=
  continuous_absDiffKernel.measurable

/-- `absDiffKernel` is permutation-invariant. -/
theorem isSymmetricKernel_absDiffKernel : ProbabilityTheory.IsSymmetricKernel absDiffKernel := by
  intro e y
  rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [absDiffKernel_apply, h0, h1]
  · simp [absDiffKernel_apply, h0, h1, abs_sub_comm]

end KernelRegularity

end Papers.arxiv_2001_07932

end
