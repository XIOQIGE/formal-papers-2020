module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Papers.arxiv_2012_00444.Defs

import PaperLib.Analysis.Fourier.BandLimited
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Losses, Minimax Risks, Sinc Kernel Density Estimator, and Multivariate Hermite Polynomials

Loss functionals (`l2SqLoss`, `hellingerSqLoss`), expected and minimax risks (`l2EstimatorRisk`,
`l2MinimaxRisk`, `hellingerEstimatorRisk`, `hellingerMinimaxRisk`), sample-size monotonicity,
the multivariate sinc kernel density estimator (`sincKernel`, `mvSincKernel`, `sincKDE`), and
multivariate probabilists' Hermite polynomials (`mvHermite`), following Kim and Guntuboyina
(*Minimax bounds for estimating multivariate Gaussian location mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- **Losses and minimax risks in `ℝ≥0∞`**:
  `Papers.«arxiv-2012.00444».l2SqLoss`,
  `Papers.«arxiv-2012.00444».hellingerSqLoss`,
  `Papers.«arxiv-2012.00444».l2EstimatorRisk`,
  `Papers.«arxiv-2012.00444».l2MinimaxRisk`,
  `Papers.«arxiv-2012.00444».hellingerEstimatorRisk`,
  `Papers.«arxiv-2012.00444».hellingerMinimaxRisk`, with integrability bridges, monotonicity in the
  density class, antitonicity in sample size `n`, and estimator upper/lower-bound interfaces.
- **Sinc kernel density estimator and multivariate Hermite polynomials**:
  `Papers.«arxiv-2012.00444».sincKernel`,
  `Papers.«arxiv-2012.00444».mvSincKernel`,
  `Papers.«arxiv-2012.00444».sincKDE`, and
  `Papers.«arxiv-2012.00444».mvHermite`, with `L²` norm evaluations (`integral_sincKernel_sq`,
  `integral_mvSincKernel_sq`), joint measurability `measurable_uncurry_sincKDE`, and parity
  `mvHermite_neg`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 1 (`\eqref{l2dist}`, `\eqref{h2dist}`, lines 257–319):
  `l2SqLoss`, `l2EstimatorRisk`, `l2MinimaxRisk`, `hellingerSqLoss`, `hellingerEstimatorRisk`,
  `hellingerMinimaxRisk`.
- Section 2 (`\eqref{sinc.est}`, lines 399–405) & Section 3.1 (`\eqref{sinc.fourier}`,
  `\eqref{hermite}`, lines 515–563): `sincKernel`, `mvSincKernel`, `sincKDE`, `mvHermite`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2012_00444

/-! ### 1. Squared L² and Hellinger Losses and Minimax Risks -/

section LossesAndRisks

/-- Squared $L^2$ distance `L²(f, g) = ∫⁻ x, ofReal ((f x - g x)^2)` in `ℝ≥0∞` (`\eqref{l2dist}`),
automatically assigning `⊤` to non-square-integrable differences. -/
noncomputable def l2SqLoss (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((f x - g x) ^ 2)

/-- Definitional unfolding of `l2SqLoss`. -/
lemma l2SqLoss_def (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2SqLoss d f g = ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((f x - g x) ^ 2) := by rfl

/-- `l2SqLoss` vanishes on identical functions. -/
@[simp, grind =]
lemma l2SqLoss_self (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : l2SqLoss d f f = 0 := by
  simp [l2SqLoss_def]

/-- Symmetry of `l2SqLoss` in its density arguments. -/
lemma l2SqLoss_comm (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2SqLoss d f g = l2SqLoss d g f := by
  simp only [l2SqLoss_def]
  congr 1
  ext x
  rw [sub_sq_comm]

/-- When `(f - g) ^ 2` is Lebesgue integrable, `l2SqLoss d f g` equals
`ENNReal.ofReal (∫ x, (f x - g x) ^ 2)`. -/
theorem l2SqLoss_eq_ofReal_integral {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable (fun x ↦ (f x - g x) ^ 2) volume) :
    l2SqLoss d f g = ENNReal.ofReal (∫ x, (f x - g x) ^ 2) :=
  (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)).symm

/-- When `f - g ∈ L²(volume)`, `l2SqLoss d f g` equals
`ENNReal.ofReal (∫ x, (f x - g x) ^ 2)`. -/
theorem l2SqLoss_eq_ofReal_integral_of_memLp {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmem : MemLp (fun x ↦ f x - g x) 2 volume) :
    l2SqLoss d f g = ENNReal.ofReal (∫ x, (f x - g x) ^ 2) :=
  l2SqLoss_eq_ofReal_integral ((memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem)

/-- Squared Hellinger distance
`h²(f, g) = ∫⁻ x, ofReal ((√(max (f x) 0) - √(max (g x) 0))^2)` in `ℝ≥0∞` (`\eqref{h2dist}`),
guarding `Real.sqrt` against negative estimator values and non-integrability. -/
noncomputable def hellingerSqLoss (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal ((Real.sqrt (max (f x) 0) - Real.sqrt (max (g x) 0)) ^ 2)

/-- Definitional unfolding of `hellingerSqLoss`. -/
lemma hellingerSqLoss_def (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    hellingerSqLoss d f g = ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((Real.sqrt (max (f x) 0) - Real.sqrt (max (g x) 0)) ^ 2) := by rfl

/-- `hellingerSqLoss` vanishes on identical functions. -/
@[simp, grind =]
lemma hellingerSqLoss_self (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    hellingerSqLoss d f f = 0 := by
  simp [hellingerSqLoss_def]

/-- Symmetry of `hellingerSqLoss` in its density arguments. -/
lemma hellingerSqLoss_comm (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    hellingerSqLoss d f g = hellingerSqLoss d g f := by
  simp only [hellingerSqLoss_def]
  congr 1
  ext x
  rw [sub_sq_comm]

/-- If `f` and `g` are nonnegative and Lebesgue integrable, then `(√(f x) - √(g x)) ^ 2` is
Lebesgue integrable. -/
theorem integrable_sqrt_sub_sqrt_sq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    Integrable (fun x ↦ (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2) volume := by
  have hae : AEStronglyMeasurable (fun x ↦ (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2) volume :=
    ((continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).sub
      (continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)).pow 2
  refine ((hf_int.add hg_int).const_mul 2).mono' hae (.of_forall fun x ↦ ?_)
  have hsq : (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2 ≤ 2 * (f x + g x) := by
    have h1 : (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2 ≤
        2 * (Real.sqrt (f x) ^ 2 + Real.sqrt (g x) ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt (f x) + Real.sqrt (g x))]
    rwa [Real.sq_sqrt (hf x), Real.sq_sqrt (hg x)] at h1
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- When `f` and `g` are everywhere nonnegative and `(√(f x) - √(g x)) ^ 2` is integrable,
`hellingerSqLoss d f g` equals `ENNReal.ofReal (∫ x, (√(f x) - √(g x)) ^ 2)`. -/
theorem hellingerSqLoss_eq_ofReal_integral {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hint : Integrable (fun x ↦ (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2) volume) :
    hellingerSqLoss d f g = ENNReal.ofReal (∫ x, (Real.sqrt (f x) - Real.sqrt (g x)) ^ 2) := by
  have heq : (fun x ↦ ENNReal.ofReal ((Real.sqrt (max (f x) 0) - Real.sqrt (max (g x) 0)) ^ 2)) =
      fun x ↦ ENNReal.ofReal ((Real.sqrt (f x) - Real.sqrt (g x)) ^ 2) := by
    ext x
    rw [max_eq_left (hf x), max_eq_left (hg x)]
  rw [hellingerSqLoss_def, heq,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]

/-- For a jointly measurable estimator `est` and measurable target `f`, the squared $L^2$ loss
`X ↦ l2SqLoss d (est X) f` is measurable on sample space. -/
lemma measurable_l2SqLoss_left {d n : ℕ}
    {est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hest : Measurable (Function.uncurry est)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ l2SqLoss d (est X) f := by
  refine Measurable.lintegral_prod_right ?_
  have h1 : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      est p.1 p.2 := hest
  exact ((h1.sub (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal

/-- For a jointly measurable estimator `est` and measurable target `f`, the squared Hellinger
loss `X ↦ hellingerSqLoss d (est X) f` is measurable on sample space. -/
lemma measurable_hellingerSqLoss_left {d n : ℕ}
    {est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hest : Measurable (Function.uncurry est)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ hellingerSqLoss d (est X) f := by
  refine Measurable.lintegral_prod_right ?_
  have h1 : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      est p.1 p.2 := hest
  have hsqrt1 : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (max (est p.1 p.2) 0) :=
    continuous_sqrt.measurable.comp (h1.max measurable_const)
  have hsqrt2 : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (max (f p.2) 0) :=
    continuous_sqrt.measurable.comp ((hf.comp measurable_snd).max measurable_const)
  exact ((hsqrt1.sub hsqrt2).pow_const 2).ennreal_ofReal

/-- Expected squared $L^2$ risk `𝔼_f [L²(est(X), f)]` of a density estimator `est` at `f`. -/
noncomputable def l2EstimatorRisk (d n : ℕ)
    (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ X : Fin n → EuclideanSpace ℝ (Fin d), l2SqLoss d (est X) f ∂(densitySampleMeasure d n f)

/-- Definitional unfolding of `l2EstimatorRisk`. -/
lemma l2EstimatorRisk_def (d n : ℕ)
    (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2EstimatorRisk d n est f =
      ∫⁻ X : Fin n → EuclideanSpace ℝ (Fin d),
        l2SqLoss d (est X) f ∂(densitySampleMeasure d n f) := by rfl

/-- Expected squared Hellinger risk `𝔼_f [h²(est(X), f)]` of a density estimator `est` at `f`. -/
noncomputable def hellingerEstimatorRisk (d n : ℕ)
    (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ X : Fin n → EuclideanSpace ℝ (Fin d),
    hellingerSqLoss d (est X) f ∂(densitySampleMeasure d n f)

/-- Definitional unfolding of `hellingerEstimatorRisk`. -/
lemma hellingerEstimatorRisk_def (d n : ℕ)
    (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    hellingerEstimatorRisk d n est f =
      ∫⁻ X : Fin n → EuclideanSpace ℝ (Fin d),
        hellingerSqLoss d (est X) f ∂(densitySampleMeasure d n f) := by rfl

/-- Minimax squared $L^2$ risk `R_n(F, L²) = inf_{est} sup_{f ∈ F} 𝔼_f [L²(est(X), f)]`
over jointly measurable density estimators `est`. -/
noncomputable def l2MinimaxRisk (d n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin d) → ℝ)) : ℝ≥0∞ :=
  ⨅ (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (_ : Measurable (Function.uncurry est)), ⨆ f ∈ F, l2EstimatorRisk d n est f

/-- Definitional unfolding of `l2MinimaxRisk`. -/
lemma l2MinimaxRisk_def (d n : ℕ) (F : Set (EuclideanSpace ℝ (Fin d) → ℝ)) :
    l2MinimaxRisk d n F =
      ⨅ (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
        (_ : Measurable (Function.uncurry est)), ⨆ f ∈ F, l2EstimatorRisk d n est f := by rfl

/-- Minimax squared Hellinger risk `R_n(F, h²) = inf_{est} sup_{f ∈ F} 𝔼_f [h²(est(X), f)]`
over jointly measurable density estimators `est`. -/
noncomputable def hellingerMinimaxRisk (d n : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin d) → ℝ)) : ℝ≥0∞ :=
  ⨅ (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (_ : Measurable (Function.uncurry est)), ⨆ f ∈ F, hellingerEstimatorRisk d n est f

/-- Definitional unfolding of `hellingerMinimaxRisk`. -/
lemma hellingerMinimaxRisk_def (d n : ℕ) (F : Set (EuclideanSpace ℝ (Fin d) → ℝ)) :
    hellingerMinimaxRisk d n F =
      ⨅ (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
        (_ : Measurable (Function.uncurry est)),
        ⨆ f ∈ F, hellingerEstimatorRisk d n est f := by rfl

/-- Monotonicity of `l2MinimaxRisk` with respect to inclusion of density classes. -/
@[gcongr]
theorem l2MinimaxRisk_mono {d n : ℕ} {F₁ F₂ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hF : F₁ ⊆ F₂) : l2MinimaxRisk d n F₁ ≤ l2MinimaxRisk d n F₂ :=
  iInf₂_mono fun est _ ↦ iSup₂_le fun f hf ↦
    le_iSup_of_le f (le_iSup (fun _ : f ∈ F₂ ↦ l2EstimatorRisk d n est f) (hF hf))

/-- Monotonicity of `hellingerMinimaxRisk` with respect to inclusion of density classes. -/
@[gcongr]
theorem hellingerMinimaxRisk_mono {d n : ℕ} {F₁ F₂ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hF : F₁ ⊆ F₂) : hellingerMinimaxRisk d n F₁ ≤ hellingerMinimaxRisk d n F₂ :=
  iInf₂_mono fun est _ ↦ iSup₂_le fun f hf ↦
    le_iSup_of_le f (le_iSup (fun _ : f ∈ F₂ ↦ hellingerEstimatorRisk d n est f) (hF hf))

/-- Monotonicity of `hellingerMinimaxRisk` over `gaussianLocationMixturesOf` in the mixing
measure class. -/
theorem hellingerMinimaxRisk_gaussianLocationMixturesOf_mono {d n : ℕ}
    {G₁ G₂ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (hG : G₁ ⊆ G₂) :
    hellingerMinimaxRisk d n (gaussianLocationMixturesOf d G₁) ≤
      hellingerMinimaxRisk d n (gaussianLocationMixturesOf d G₂) :=
  hellingerMinimaxRisk_mono (gaussianLocationMixturesOf_mono d hG)

/-- Upper bound on `l2MinimaxRisk d n F` by the worst-case risk of any jointly measurable
estimator `est`. -/
theorem l2MinimaxRisk_le_of_estimator {d n : ℕ} {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hest : Measurable (Function.uncurry est)) :
    l2MinimaxRisk d n F ≤ ⨆ f ∈ F, l2EstimatorRisk d n est f :=
  iInf₂_le est hest

/-- Uniform upper bound on `l2MinimaxRisk d n F` whenever a jointly measurable estimator `est`
satisfies `l2EstimatorRisk d n est f ≤ B` for every `f ∈ F`. -/
theorem l2MinimaxRisk_le_of_estimator_le {d n : ℕ} {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hest : Measurable (Function.uncurry est)) {B : ℝ≥0∞}
    (hB : ∀ f ∈ F, l2EstimatorRisk d n est f ≤ B) :
    l2MinimaxRisk d n F ≤ B :=
  (l2MinimaxRisk_le_of_estimator hest).trans (iSup₂_le hB)

/-- Upper bound on `hellingerMinimaxRisk d n F` by the worst-case risk of any jointly measurable
estimator `est`. -/
theorem hellingerMinimaxRisk_le_of_estimator {d n : ℕ} {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hest : Measurable (Function.uncurry est)) :
    hellingerMinimaxRisk d n F ≤ ⨆ f ∈ F, hellingerEstimatorRisk d n est f :=
  iInf₂_le est hest

/-- Uniform upper bound on `hellingerMinimaxRisk d n F` whenever a jointly measurable estimator
`est` satisfies `hellingerEstimatorRisk d n est f ≤ B` for every `f ∈ F`. -/
theorem hellingerMinimaxRisk_le_of_estimator_le {d n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hest : Measurable (Function.uncurry est)) {B : ℝ≥0∞}
    (hB : ∀ f ∈ F, hellingerEstimatorRisk d n est f ≤ B) :
    hellingerMinimaxRisk d n F ≤ B :=
  (hellingerMinimaxRisk_le_of_estimator hest).trans (iSup₂_le hB)

/-- Characterization of lower bounds on `l2MinimaxRisk` over all jointly measurable estimators. -/
lemma le_l2MinimaxRisk_iff {d n : ℕ} {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {B : ℝ≥0∞} :
    B ≤ l2MinimaxRisk d n F ↔
      ∀ est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable (Function.uncurry est) → B ≤ ⨆ f ∈ F, l2EstimatorRisk d n est f :=
  le_iInf₂_iff

/-- Characterization of lower bounds on `hellingerMinimaxRisk` over all jointly measurable
estimators. -/
lemma le_hellingerMinimaxRisk_iff {d n : ℕ} {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {B : ℝ≥0∞} :
    B ≤ hellingerMinimaxRisk d n F ↔
      ∀ est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable (Function.uncurry est) → B ≤ ⨆ f ∈ F, hellingerEstimatorRisk d n est f :=
  le_iInf₂_iff

private def restrictSample {d n N : ℕ} (hn : n ≤ N)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ X ⟨i.1, i.2.trans_le hn⟩

private lemma measurable_restrictSample {d n N : ℕ} (hn : n ≤ N) :
    Measurable (restrictSample (d := d) hn) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, i.2.trans_le hn⟩ : Fin N)

private lemma measurePreserving_restrictSample {d n N : ℕ} (hn : n ≤ N)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    MeasurePreserving (restrictSample (d := d) hn)
      (Measure.pi fun _ : Fin N ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  let p : Fin N → Prop := fun i ↦ (i : ℕ) < n
  let eSub : Fin n ≃ {i : Fin N // p i} :=
    { toFun := fun i ↦ ⟨⟨i.1, i.2.trans_le hn⟩, i.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun i ↦ by ext; rfl }
  have hp1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) p)
      (Measure.pi fun _ : Fin N ↦ μ)
      ((Measure.pi fun _ : {i : Fin N // p i} ↦ μ).prod
        (Measure.pi fun _ : {i : Fin N // ¬ p i} ↦ μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ μ) p
  have hp2 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {i : Fin N // p i} ↦ μ).prod
        (Measure.pi fun _ : {i : Fin N // ¬ p i} ↦ μ))
      (Measure.pi fun _ : {i : Fin N // p i} ↦ μ) :=
    measurePreserving_fst
  have hp3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft
        (fun _ : {i : Fin N // p i} ↦ EuclideanSpace ℝ (Fin d)) eSub).symm
      (Measure.pi fun _ : {i : Fin N // p i} ↦ μ)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    (measurePreserving_piCongrLeft (fun _ : {i : Fin N // p i} ↦ μ) eSub).symm
  have hcomp := (hp3.comp hp2).comp hp1
  have hfun : (((MeasurableEquiv.piCongrLeft
      (fun _ : {i : Fin N // p i} ↦ EuclideanSpace ℝ (Fin d)) eSub).symm ∘
      Prod.fst) ∘
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) p) =
      restrictSample (d := d) hn := by
    ext X i
    rfl
  rwa [hfun] at hcomp

/-- Sample-size monotonicity (antitonicity) of `l2MinimaxRisk` whenever every `f ∈ F` is a
measurable probability density: dropping observations `i ≥ n` turns any `n`-sample estimator into
an `N`-sample estimator with identical risk. -/
theorem l2MinimaxRisk_antitone {d n N : ℕ} (hn : n ≤ N)
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hF : ∀ f ∈ F, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1) :
    l2MinimaxRisk d N F ≤ l2MinimaxRisk d n F := by
  refine le_iInf₂ fun est hest ↦ ?_
  let est' : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun X x ↦ est (restrictSample hn X) x
  have hest' : Measurable (Function.uncurry est') :=
    hest.comp ((measurable_restrictSample hn).prodMap measurable_id)
  refine (l2MinimaxRisk_le_of_estimator hest').trans (iSup₂_mono fun f hf ↦ ?_)
  obtain ⟨hf_meas, hf_nn, hf_int, hf_one⟩ := hF f hf
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    withDensity_isProbabilityMeasure_of_density hf_nn hf_int hf_one
  have hmp := measurePreserving_restrictSample hn
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
  rw [l2EstimatorRisk_def, l2EstimatorRisk_def, densitySampleMeasure_def,
    densitySampleMeasure_def]
  have heq : ∫⁻ X, l2SqLoss d (est (restrictSample hn X)) f ∂(Measure.pi fun _ : Fin N ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫⁻ Y, l2SqLoss d (est Y) f ∂(Measure.pi fun _ : Fin n ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hmp.lintegral_comp (measurable_l2SqLoss_left hest hf_meas)
  exact le_of_eq heq

/-- Sample-size monotonicity (antitonicity) of `hellingerMinimaxRisk` whenever every `f ∈ F` is
a measurable probability density. -/
theorem hellingerMinimaxRisk_antitone {d n N : ℕ} (hn : n ≤ N)
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hF : ∀ f ∈ F, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1) :
    hellingerMinimaxRisk d N F ≤ hellingerMinimaxRisk d n F := by
  refine le_iInf₂ fun est hest ↦ ?_
  let est' : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun X x ↦ est (restrictSample hn X) x
  have hest' : Measurable (Function.uncurry est') :=
    hest.comp ((measurable_restrictSample hn).prodMap measurable_id)
  refine (hellingerMinimaxRisk_le_of_estimator hest').trans (iSup₂_mono fun f hf ↦ ?_)
  obtain ⟨hf_meas, hf_nn, hf_int, hf_one⟩ := hF f hf
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    withDensity_isProbabilityMeasure_of_density hf_nn hf_int hf_one
  have hmp := measurePreserving_restrictSample hn
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
  rw [hellingerEstimatorRisk_def, hellingerEstimatorRisk_def, densitySampleMeasure_def,
    densitySampleMeasure_def]
  have heq : ∫⁻ X, hellingerSqLoss d (est (restrictSample hn X)) f ∂(Measure.pi fun _ : Fin N ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫⁻ Y, hellingerSqLoss d (est Y) f ∂(Measure.pi fun _ : Fin n ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hmp.lintegral_comp (measurable_hellingerSqLoss_left hest hf_meas)
  exact le_of_eq heq

end LossesAndRisks

/-! ### 2. Sinc Kernel, Sinc KDE, and Multivariate Hermite Polynomials -/

section SincAndHermite

/-- Univariate sinc kernel `K(y) = sin(y) / (π y)` extended continuously by `K(0) = π⁻¹`. -/
noncomputable def sincKernel (y : ℝ) : ℝ := Real.pi⁻¹ * Real.sinc y

/-- Definitional unfolding of `sincKernel`. -/
lemma sincKernel_def (y : ℝ) : sincKernel y = Real.pi⁻¹ * Real.sinc y := by rfl

/-- Evaluation of `sincKernel` at `0`: `sincKernel 0 = π⁻¹`. -/
@[simp, grind =]
lemma sincKernel_zero : sincKernel 0 = Real.pi⁻¹ := by simp [sincKernel_def]

/-- Away-from-zero formula for `sincKernel`: `sincKernel y = sin y / (π * y)` for `y ≠ 0`. -/
lemma sincKernel_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    sincKernel y = Real.sin y / (Real.pi * y) := by
  rw [sincKernel_def, Real.sinc_of_ne_zero hy]
  ring

/-- Symmetry (evenness) of `sincKernel`. -/
@[simp, grind =]
lemma sincKernel_neg (y : ℝ) : sincKernel (-y) = sincKernel y := by
  simp [sincKernel_def]

/-- Pointwise bound `|sincKernel y| ≤ π⁻¹`. -/
lemma abs_sincKernel_le (y : ℝ) : |sincKernel y| ≤ Real.pi⁻¹ := by
  rw [sincKernel_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr Real.pi_pos.le) (Real.abs_sinc_le_one y)

/-- Continuity of `sincKernel` on `ℝ`. -/
@[fun_prop]
lemma continuous_sincKernel : Continuous sincKernel := by
  rw [funext sincKernel_def]
  exact continuous_const.mul Real.continuous_sinc

/-- Borel measurability of `sincKernel` on `ℝ`. -/
@[fun_prop]
lemma measurable_sincKernel : Measurable sincKernel := continuous_sincKernel.measurable

/-- `sincKernel` belongs to `L²(volume)` on `ℝ`. -/
theorem memLp_two_sincKernel : MemLp sincKernel 2 volume :=
  memLp_two_sinc.const_mul Real.pi⁻¹

/-- Exact squared `L²` norm of `sincKernel`: `∫ y, sincKernel y ^ 2 = π⁻¹`. -/
theorem integral_sincKernel_sq : ∫ y : ℝ, sincKernel y ^ 2 = Real.pi⁻¹ := by
  have hpow : (fun y : ℝ ↦ sincKernel y ^ 2) = fun y ↦ Real.pi⁻¹ ^ 2 * Real.sinc y ^ 2 := by
    ext y
    rw [sincKernel_def, mul_pow]
  rw [hpow, integral_const_mul, integral_sinc_sq]
  field_simp

/-- Multivariate tensor-product sinc kernel `𝕂(y) = ∏ i : Fin d, sincKernel (y i)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mvSincKernel (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, sincKernel (y i)

/-- Definitional unfolding of `mvSincKernel`. -/
lemma mvSincKernel_def (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    mvSincKernel d y = ∏ i : Fin d, sincKernel (y i) := by rfl

/-- Evaluation of `mvSincKernel d` at `0`: `mvSincKernel d 0 = π⁻¹ ^ d`. -/
@[simp, grind =]
lemma mvSincKernel_zero (d : ℕ) : mvSincKernel d 0 = Real.pi⁻¹ ^ d := by
  simp [mvSincKernel_def]

/-- Evenness of `mvSincKernel d`: `mvSincKernel d (-y) = mvSincKernel d y`. -/
@[simp, grind =]
lemma mvSincKernel_neg (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    mvSincKernel d (-y) = mvSincKernel d y := by
  simp [mvSincKernel_def]

/-- Pointwise bound `|mvSincKernel d y| ≤ π⁻¹ ^ d`. -/
lemma abs_mvSincKernel_le (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    |mvSincKernel d y| ≤ Real.pi⁻¹ ^ d := by
  rw [mvSincKernel_def, Finset.abs_prod]
  calc ∏ i : Fin d, |sincKernel (y i)|
      ≤ ∏ _ : Fin d, Real.pi⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_sincKernel_le (y i)
    _ = Real.pi⁻¹ ^ d := by simp

/-- Continuity of `mvSincKernel d` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
lemma continuous_mvSincKernel (d : ℕ) : Continuous (mvSincKernel d) := by
  rw [funext (mvSincKernel_def d)]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  exact continuous_sincKernel.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- Borel measurability of `mvSincKernel d` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
lemma measurable_mvSincKernel (d : ℕ) : Measurable (mvSincKernel d) :=
  (continuous_mvSincKernel d).measurable

/-- `mvSincKernel d` belongs to `L²(volume)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem memLp_two_mvSincKernel (d : ℕ) : MemLp (mvSincKernel d) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (continuous_mvSincKernel d).aestronglyMeasurable).2 ?_
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin d) ↦ mvSincKernel d x ^ 2) ∘ WithLp.toLp 2) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, sincKernel (y i) ^ 2 := by
    ext y
    simp [mvSincKernel_def, Finset.prod_pow]
  rw [hcomp, volume_pi]
  have h1 : Integrable (fun t : ℝ ↦ sincKernel t ^ 2) volume :=
    (memLp_two_iff_integrable_sq continuous_sincKernel.aestronglyMeasurable).mp
      memLp_two_sincKernel
  exact Integrable.fintype_prod fun _ ↦ h1

/-- Exact squared `L²` norm of `mvSincKernel d`: `∫ y, mvSincKernel d y ^ 2 = π⁻¹ ^ d`. -/
theorem integral_mvSincKernel_sq (d : ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin d), mvSincKernel d y ^ 2 = Real.pi⁻¹ ^ d := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : (fun y : Fin d → ℝ ↦ mvSincKernel d (WithLp.toLp 2 y) ^ 2) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, sincKernel (y i) ^ 2 := by
    ext y
    simp [mvSincKernel_def, Finset.prod_pow]
  rw [hcomp, integral_fintype_prod_volume_eq_pow fun t : ℝ ↦ sincKernel t ^ 2,
    Fintype.card_fin, integral_sincKernel_sq]

/-- Multivariate sinc kernel density estimator (`\eqref{sinc.est}`):
`(n : ℝ)⁻¹ * h⁻¹ ^ d * ∑ i : Fin n, mvSincKernel d (h⁻¹ • (X i - x))`. -/
noncomputable def sincKDE (d n : ℕ) (h : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * h⁻¹ ^ d * ∑ i : Fin n, mvSincKernel d (h⁻¹ • (X i - x))

/-- Definitional unfolding of `sincKDE`. -/
lemma sincKDE_def (d n : ℕ) (h : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    sincKDE d n h X x =
      (n : ℝ)⁻¹ * h⁻¹ ^ d * ∑ i : Fin n, mvSincKernel d (h⁻¹ • (X i - x)) := by rfl

/-- Joint continuity of `Function.uncurry (sincKDE d n h)` on sample-and-evaluation pairs. -/
@[fun_prop]
lemma continuous_uncurry_sincKDE (d n : ℕ) (h : ℝ) :
    Continuous (Function.uncurry (sincKDE d n h)) := by
  have heq : Function.uncurry (sincKDE d n h) =
      fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        (n : ℝ)⁻¹ * h⁻¹ ^ d * ∑ i : Fin n, mvSincKernel d (h⁻¹ • (p.1 i - p.2)) := by rfl
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (continuous_mvSincKernel d).comp
    ((((continuous_apply i).comp continuous_fst).sub continuous_snd).const_smul h⁻¹)

/-- Joint Borel measurability of `Function.uncurry (sincKDE d n h)`, qualifying `sincKDE d n h`
as an admissible estimator in `l2MinimaxRisk` and `hellingerMinimaxRisk`. -/
theorem measurable_uncurry_sincKDE (d n : ℕ) (h : ℝ) :
    Measurable (Function.uncurry (sincKDE d n h)) :=
  (continuous_uncurry_sincKDE d n h).measurable

/-- Continuity of `sincKDE d n h X` in the evaluation point `x`. -/
@[fun_prop]
lemma continuous_sincKDE (d n : ℕ) (h : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous (sincKDE d n h X) := by
  rw [funext (sincKDE_def d n h X)]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  exact (continuous_mvSincKernel d).comp ((continuous_const.sub continuous_id).const_smul h⁻¹)

/-- Borel measurability of `sincKDE d n h X` in the evaluation point `x`. -/
@[fun_prop]
lemma measurable_sincKDE (d n : ℕ) (h : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Measurable (sincKDE d n h X) :=
  (continuous_sincKDE d n h X).measurable

/-- Multivariate probabilists' Hermite polynomial
`H_j(x) = ∏ i : Fin d, Polynomial.aeval (x i) (Polynomial.hermite (j i))` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def mvHermite (d : ℕ) (j : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, Polynomial.aeval (x i) (Polynomial.hermite (j i))

/-- Definitional unfolding of `mvHermite`. -/
lemma mvHermite_def (d : ℕ) (j : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mvHermite d j x = ∏ i : Fin d, Polynomial.aeval (x i) (Polynomial.hermite (j i)) := by rfl

/-- At the zero multi-index `0 : Fin d → ℕ`, `mvHermite d 0 x = 1`. -/
@[simp, grind =]
lemma mvHermite_zero_index (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mvHermite d 0 x = 1 := by
  simp [mvHermite_def]

/-- Continuity of `mvHermite d j` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
lemma continuous_mvHermite (d : ℕ) (j : Fin d → ℕ) : Continuous (mvHermite d j) := by
  rw [funext (mvHermite_def d j)]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  exact (Polynomial.continuous_aeval (Polynomial.hermite (j i))).comp
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- Borel measurability of `mvHermite d j` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
lemma measurable_mvHermite (d : ℕ) (j : Fin d → ℕ) : Measurable (mvHermite d j) :=
  (continuous_mvHermite d j).measurable

private lemma aeval_neg_hermite (n : ℕ) (t : ℝ) :
    Polynomial.aeval (-t) (Polynomial.hermite n) =
      (-1 : ℝ) ^ n * Polynomial.aeval t (Polynomial.hermite n) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hodd : Odd (n + k)
  · simp [Polynomial.coeff_hermite_of_odd_add hodd]
  · have heven : Even (n + k) := Nat.not_odd_iff_even.mp hodd
    have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
      have h1 : (-1 : ℝ) ^ (n + k) = 1 := heven.neg_one_pow
      rw [pow_add] at h1
      have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      calc (-1 : ℝ) ^ k = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (-1 : ℝ) ^ k := by
            rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) := mul_assoc _ _ _
        _ = (-1 : ℝ) ^ n := by rw [h1, mul_one]
    rw [neg_pow, hpow]
    ring

/-- Parity formula for multivariate Hermite polynomials:
`mvHermite d j (-x) = (-1 : ℝ) ^ (∑ i : Fin d, j i) * mvHermite d j x`. -/
theorem mvHermite_neg (d : ℕ) (j : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mvHermite d j (-x) = (-1 : ℝ) ^ (∑ i : Fin d, j i) * mvHermite d j x := by
  rw [mvHermite_def, mvHermite_def]
  have hterm : ∀ i : Fin d,
      Polynomial.aeval ((-x) i) (Polynomial.hermite (j i)) =
        (-1 : ℝ) ^ j i * Polynomial.aeval (x i) (Polynomial.hermite (j i)) := fun i ↦ by
    simpa only [PiLp.neg_apply] using aeval_neg_hermite (j i) (x i)
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end SincAndHermite

end Papers.arxiv_2012_00444
