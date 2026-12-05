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

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Foundational Carriers and APIs for Stochastic Relaxations

This module develops the shared measure-theoretic, affine-translation, density, and Gaussian
benchmark carriers for the formalization of Nils Müller and Tobias Glasmachers, *Non-local
Optimization: Imposing Structure on Optimization Problems by Relaxation* (`arXiv:2011.06064v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.06064».IsStochasticRelaxation`: predicate certifying that `P : Θ → Measure Ω`
  is a family of probability measures under each of which `f : Ω → ℝ` is Bochner integrable.
* `Papers.«arxiv-2011.06064».stochasticRelaxation`: the relaxed objective
  `θ ↦ ∫ x, f x ∂(P θ)` together with linearity, monotonicity, lower/upper bound, and Dirac-mass
  specialization lemmas.
* `Papers.«arxiv-2011.06064».IsTranslationFamily`, `Papers.«arxiv-2011.06064».translatedMeasure`,
  and `Papers.«arxiv-2011.06064».scaledTranslatedMeasure`: translation and scaled-translation
  families `P_θ(A) = P_0(A - {θ})` and `P_θ^σ(A) = P_0(σ⁻¹ • (A - {θ}))`, together with pushforward
  characterizations and change-of-variables formulas.
* `Papers.«arxiv-2011.06064».HasMeasureDensity`: real-valued `μ`-a.e. nonnegative density predicate
  `ν = μ.withDensity (ENNReal.ofReal ∘ k)` and Bochner `L¹` measurability, integrability, and
  integral transfer bridges requiring only `ν`-a.e. strong measurability of the integrand.
* `Papers.«arxiv-2011.06064».rastrigin` and `Papers.«arxiv-2011.06064».isotropicGaussian`: the
  `n`-dimensional Rastrigin benchmark objective and isotropic Gaussian law `𝒩(θ, σ² I)` on
  `EuclideanSpace ℝ (Fin n)`, linked to `ProbabilityTheory.stdGaussian` via
  `scaledTranslatedMeasure`.

## Source correspondence

* Section 2, Example 2.1 (`\label{ex:Rastrigin}`): `rastrigin`, `rastrigin_zero`,
  `rastrigin_zero_le`, `rastrigin_zero_lt_of_ne_zero`, `contDiff_rastrigin`, `isotropicGaussian`,
  `isotropicGaussian_eq_scaledTranslatedMeasure`,
  `isStochasticRelaxation_isotropicGaussian_rastrigin`.
* Section 2, Definition 2.1 (`\label{def:relProb}`): `IsStochasticRelaxation`,
  `stochasticRelaxation`, and algebraic/order API lemmas.
* Section 4 (`writing/theory.tex`, lines 343–346, 428) and Section 5 (`writing/theory.tex`,
  lines 575–584): `IsTranslationFamily`, `translatedMeasure`, `scaledTranslatedMeasure`, and
  `HasMeasureDensity`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise MatrixOrder

namespace Papers.arxiv_2011_06064

/-! ### Stochastic Relaxations -/

section StochasticRelaxation

variable {Ω Θ : Type*} [MeasurableSpace Ω]

/-- Predicate stating that `(P, f)` forms a stochastic relaxation: `P θ` is a probability measure
and `f` is `P θ`-integrable for every parameter `θ`. -/
def IsStochasticRelaxation (P : Θ → Measure Ω) (f : Ω → ℝ) : Prop :=
  (∀ θ, IsProbabilityMeasure (P θ)) ∧ ∀ θ, Integrable f (P θ)

/-- Explicit unfolding of `IsStochasticRelaxation`. -/
theorem isStochasticRelaxation_def (P : Θ → Measure Ω) (f : Ω → ℝ) :
    IsStochasticRelaxation P f =
      ((∀ θ, IsProbabilityMeasure (P θ)) ∧ ∀ θ, Integrable f (P θ)) := by
  rfl

/-- Characterization of `IsStochasticRelaxation` as probability-measure and integrability
conditions at every parameter. -/
@[simp, grind =]
theorem isStochasticRelaxation_iff {P : Θ → Measure Ω} {f : Ω → ℝ} :
    IsStochasticRelaxation P f ↔
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ ∀ θ, Integrable f (P θ) := by
  rfl

/-- Every member `P θ` of a stochastic relaxation is a probability measure. -/
theorem IsStochasticRelaxation.isProbabilityMeasure {P : Θ → Measure Ω} {f : Ω → ℝ}
    (h : IsStochasticRelaxation P f) (θ : Θ) : IsProbabilityMeasure (P θ) := by
  exact h.1 θ

/-- The objective `f` is Bochner integrable with respect to `P θ` for every parameter `θ`. -/
theorem IsStochasticRelaxation.integrable {P : Θ → Measure Ω} {f : Ω → ℝ}
    (h : IsStochasticRelaxation P f) (θ : Θ) : Integrable f (P θ) := by
  exact h.2 θ

/-- Reparameterizing the measure family along any map `γ : Ξ → Θ` preserves
`IsStochasticRelaxation`. -/
theorem IsStochasticRelaxation.comp {Ξ : Type*} {P : Θ → Measure Ω} {f : Ω → ℝ}
    (h : IsStochasticRelaxation P f) (γ : Ξ → Θ) :
    IsStochasticRelaxation (fun ξ ↦ P (γ ξ)) f := by
  exact ⟨fun ξ ↦ h.isProbabilityMeasure (γ ξ), fun ξ ↦ h.integrable (γ ξ)⟩

/-- Any constant real function forms a stochastic relaxation with any family of probability
measures. -/
theorem IsStochasticRelaxation.const {P : Θ → Measure Ω} (hP : ∀ θ, IsProbabilityMeasure (P θ))
    (c : ℝ) : IsStochasticRelaxation P (fun _ ↦ c) := by
  refine ⟨hP, fun θ ↦ ?_⟩
  have := hP θ
  exact integrable_const c

/-- Pointwise sums of objectives preserve `IsStochasticRelaxation` under a shared measure family. -/
theorem IsStochasticRelaxation.add {P : Θ → Measure Ω} {f g : Ω → ℝ}
    (hf : IsStochasticRelaxation P f) (hg : IsStochasticRelaxation P g) :
    IsStochasticRelaxation P (fun x ↦ f x + g x) := by
  exact ⟨hf.1, fun θ ↦ (hf.integrable θ).add (hg.integrable θ)⟩

/-- Pointwise differences of objectives preserve `IsStochasticRelaxation` under a shared measure
family. -/
theorem IsStochasticRelaxation.sub {P : Θ → Measure Ω} {f g : Ω → ℝ}
    (hf : IsStochasticRelaxation P f) (hg : IsStochasticRelaxation P g) :
    IsStochasticRelaxation P (fun x ↦ f x - g x) := by
  exact ⟨hf.1, fun θ ↦ (hf.integrable θ).sub (hg.integrable θ)⟩

/-- Negating the objective preserves `IsStochasticRelaxation`. -/
theorem IsStochasticRelaxation.neg {P : Θ → Measure Ω} {f : Ω → ℝ}
    (hf : IsStochasticRelaxation P f) : IsStochasticRelaxation P (fun x ↦ -f x) := by
  exact ⟨hf.1, fun θ ↦ (hf.integrable θ).neg⟩

/-- Scaling the objective by a real constant preserves `IsStochasticRelaxation`. -/
theorem IsStochasticRelaxation.const_mul {P : Θ → Measure Ω} {f : Ω → ℝ}
    (hf : IsStochasticRelaxation P f) (c : ℝ) :
    IsStochasticRelaxation P (fun x ↦ c * f x) := by
  exact ⟨hf.1, fun θ ↦ (hf.integrable θ).const_mul c⟩

/-- The stochastic relaxation objective `θ ↦ ∫ x, f x ∂(P θ)` associated with a family of measures
`P` and an objective function `f`. -/
noncomputable def stochasticRelaxation (P : Θ → Measure Ω) (f : Ω → ℝ) (θ : Θ) : ℝ :=
  ∫ x, f x ∂(P θ)

/-- Explicit integral representation of `stochasticRelaxation`. -/
theorem stochasticRelaxation_def (P : Θ → Measure Ω) (f : Ω → ℝ) (θ : Θ) :
    stochasticRelaxation P f θ = ∫ x, f x ∂(P θ) := by
  rfl

/-- The stochastic relaxation of a constant function under a probability measure equals that
constant. -/
@[simp]
theorem stochasticRelaxation_const (P : Θ → Measure Ω) (c : ℝ) (θ : Θ)
    [IsProbabilityMeasure (P θ)] :
    stochasticRelaxation P (fun _ ↦ c) θ = c := by
  simp [stochasticRelaxation]

/-- Linearity of `stochasticRelaxation` over pointwise addition of integrable functions. -/
theorem stochasticRelaxation_add {P : Θ → Measure Ω} {f g : Ω → ℝ} {θ : Θ}
    (hf : Integrable f (P θ)) (hg : Integrable g (P θ)) :
    stochasticRelaxation P (fun x ↦ f x + g x) θ =
      stochasticRelaxation P f θ + stochasticRelaxation P g θ := by
  exact integral_add hf hg

/-- Linearity of `stochasticRelaxation` over pointwise subtraction of integrable functions. -/
theorem stochasticRelaxation_sub {P : Θ → Measure Ω} {f g : Ω → ℝ} {θ : Θ}
    (hf : Integrable f (P θ)) (hg : Integrable g (P θ)) :
    stochasticRelaxation P (fun x ↦ f x - g x) θ =
      stochasticRelaxation P f θ - stochasticRelaxation P g θ := by
  exact integral_sub hf hg

/-- `stochasticRelaxation` commutes with pointwise negation. -/
@[simp]
theorem stochasticRelaxation_neg (P : Θ → Measure Ω) (f : Ω → ℝ) (θ : Θ) :
    stochasticRelaxation P (fun x ↦ -f x) θ = -stochasticRelaxation P f θ := by
  exact integral_neg f

/-- `stochasticRelaxation` commutes with left multiplication by a constant. -/
theorem stochasticRelaxation_const_mul (P : Θ → Measure Ω) (c : ℝ) (f : Ω → ℝ) (θ : Θ) :
    stochasticRelaxation P (fun x ↦ c * f x) θ = c * stochasticRelaxation P f θ := by
  exact integral_const_mul c f

/-- `stochasticRelaxation` commutes with right multiplication by a constant. -/
theorem stochasticRelaxation_mul_const (P : Θ → Measure Ω) (f : Ω → ℝ) (c : ℝ) (θ : Θ) :
    stochasticRelaxation P (fun x ↦ f x * c) θ = stochasticRelaxation P f θ * c := by
  exact integral_mul_const c f

/-- Linearity of `stochasticRelaxation` over finite sums of integrable functions. -/
theorem stochasticRelaxation_sum {ι : Type*} (s : Finset ι) {P : Θ → Measure Ω}
    {g : ι → Ω → ℝ} {θ : Θ} (hg : ∀ i ∈ s, Integrable (g i) (P θ)) :
    stochasticRelaxation P (fun x ↦ ∑ i ∈ s, g i x) θ =
      ∑ i ∈ s, stochasticRelaxation P (g i) θ := by
  exact integral_finsetSum s hg

/-- `stochasticRelaxation` respects almost-everywhere equality under `P θ`. -/
theorem stochasticRelaxation_congr_ae {P : Θ → Measure Ω} {f g : Ω → ℝ} {θ : Θ}
    (hfg : f =ᵐ[P θ] g) :
    stochasticRelaxation P f θ = stochasticRelaxation P g θ := by
  exact integral_congr_ae hfg

/-- Monotonicity of `stochasticRelaxation` under pointwise inequality. -/
theorem stochasticRelaxation_mono {P : Θ → Measure Ω} {f g : Ω → ℝ} {θ : Θ}
    (hf : Integrable f (P θ)) (hg : Integrable g (P θ)) (hfg : ∀ x, f x ≤ g x) :
    stochasticRelaxation P f θ ≤ stochasticRelaxation P g θ := by
  exact integral_mono hf hg hfg

/-- Monotonicity of `stochasticRelaxation` under `P θ`-almost-everywhere inequality. -/
theorem stochasticRelaxation_mono_ae {P : Θ → Measure Ω} {f g : Ω → ℝ} {θ : Θ}
    (hf : Integrable f (P θ)) (hg : Integrable g (P θ)) (hfg : f ≤ᵐ[P θ] g) :
    stochasticRelaxation P f θ ≤ stochasticRelaxation P g θ := by
  exact integral_mono_ae hf hg hfg

/-- Evaluating `stochasticRelaxation` at a parameter whose measure is `Measure.dirac x` recovers
`f x` whenever singletons in `Ω` are measurable. -/
theorem stochasticRelaxation_eq_of_dirac [MeasurableSingletonClass Ω] {P : Θ → Measure Ω}
    {f : Ω → ℝ} {θ : Θ} {x : Ω} (hP : P θ = Measure.dirac x) :
    stochasticRelaxation P f θ = f x := by
  rw [stochasticRelaxation_def, hP, integral_dirac]

/-- Evaluating `stochasticRelaxation` on the single-point Dirac family recovers `f x`. -/
@[simp]
theorem stochasticRelaxation_dirac [MeasurableSingletonClass Ω] (f : Ω → ℝ) (x : Ω) :
    stochasticRelaxation (fun _ : Unit ↦ Measure.dirac x) f () = f x := by
  exact stochasticRelaxation_eq_of_dirac rfl

/-- Evaluating `stochasticRelaxation` at a parameter whose measure is `Measure.dirac x` recovers
`f x` without `MeasurableSingletonClass Ω` whenever `f` is `P θ`-a.e. strongly measurable. -/
theorem stochasticRelaxation_eq_of_dirac_of_aestronglyMeasurable {P : Θ → Measure Ω}
    {f : Ω → ℝ} {θ : Θ} {x : Ω} (hf : AEStronglyMeasurable f (P θ))
    (hP : P θ = Measure.dirac x) :
    stochasticRelaxation P f θ = f x := by
  rw [stochasticRelaxation_def, hP]
  rw [hP] at hf
  rcases hf with ⟨g, hg_meas, hfg⟩
  have hxg : f x = g x := by
    by_contra hne
    have hmem : x ∈ {y : Ω | f y ≠ g y} := hne
    have h1 : Measure.dirac x {y : Ω | f y ≠ g y} = 1 := Measure.dirac_apply_of_mem hmem
    have h0 : Measure.dirac x {y : Ω | f y ≠ g y} = 0 := hfg
    exact one_ne_zero (h1.symm.trans h0)
  rw [integral_congr_ae hfg, integral_dirac' g x hg_meas, hxg]

/-- Evaluating a stochastic relaxation at a parameter whose measure is `Measure.dirac x` recovers
`f x` on any measurable space. -/
theorem IsStochasticRelaxation.stochasticRelaxation_eq_of_dirac {P : Θ → Measure Ω} {f : Ω → ℝ}
    (h : IsStochasticRelaxation P f) {θ : Θ} {x : Ω} (hP : P θ = Measure.dirac x) :
    stochasticRelaxation P f θ = f x := by
  exact stochasticRelaxation_eq_of_dirac_of_aestronglyMeasurable
    (h.integrable θ).aestronglyMeasurable hP

/-- A uniform lower bound `c ≤ f x` transfers to `c ≤ stochasticRelaxation P f θ` when `P θ` is a
probability measure and `f` is `P θ`-integrable. -/
theorem le_stochasticRelaxation_of_forall_le {P : Θ → Measure Ω} {f : Ω → ℝ} {θ : Θ} {c : ℝ}
    [IsProbabilityMeasure (P θ)] (hf : Integrable f (P θ)) (hc : ∀ x, c ≤ f x) :
    c ≤ stochasticRelaxation P f θ := by
  simpa only [stochasticRelaxation_const] using
    stochasticRelaxation_mono (integrable_const c) hf hc

/-- A uniform upper bound `f x ≤ c` transfers to `stochasticRelaxation P f θ ≤ c` when `P θ` is a
probability measure and `f` is `P θ`-integrable. -/
theorem stochasticRelaxation_le_of_forall_le {P : Θ → Measure Ω} {f : Ω → ℝ} {θ : Θ} {c : ℝ}
    [IsProbabilityMeasure (P θ)] (hf : Integrable f (P θ)) (hc : ∀ x, f x ≤ c) :
    stochasticRelaxation P f θ ≤ c := by
  simpa only [stochasticRelaxation_const] using
    stochasticRelaxation_mono hf (integrable_const c) hc

end StochasticRelaxation

/-! ### Translation and Scaled-Translation Measure Families -/

section TranslationFamily

/-- In any additive group, the preimage `(· + θ) ⁻¹' A` coincides with the pointwise translate
`A - {θ}`. -/
theorem preimage_add_const_eq_sub_singleton {E : Type*} [AddGroup E] (A : Set E) (θ : E) :
    (fun x ↦ x + θ) ⁻¹' A = A - {θ} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_sub, Set.mem_singleton_iff]
  exact ⟨fun hx ↦ ⟨x + θ, hx, θ, rfl, add_sub_cancel_right x θ⟩,
    fun ⟨a, ha, _, hb, hsub⟩ ↦ by simpa [hb, ← hsub] using ha⟩

/-- Predicate stating that a family of measures `P` on an additive group `E` is generated by
translating `P 0`, i.e., `P θ A = P 0 ((· + θ) ⁻¹' A)` for every `θ : E` and measurable `A`. -/
def IsTranslationFamily {E : Type*} [AddGroup E] [MeasurableSpace E] (P : E → Measure E) : Prop :=
  ∀ θ : E, ∀ A : Set E, MeasurableSet A → P θ A = P 0 ((fun x ↦ x + θ) ⁻¹' A)

/-- Explicit unfolding of `IsTranslationFamily`. -/
theorem isTranslationFamily_def {E : Type*} [AddGroup E] [MeasurableSpace E]
    (P : E → Measure E) :
    IsTranslationFamily P =
      ∀ θ : E, ∀ A : Set E, MeasurableSet A → P θ A = P 0 ((fun x ↦ x + θ) ⁻¹' A) := by
  rfl

/-- Equivalence of `IsTranslationFamily` with the pointwise set-subtraction formulation
`P θ A = P 0 (A - {θ})`. -/
theorem isTranslationFamily_iff_sub_singleton {E : Type*} [AddGroup E] [MeasurableSpace E]
    {P : E → Measure E} :
    IsTranslationFamily P ↔ ∀ θ : E, ∀ A : Set E, MeasurableSet A → P θ A = P 0 (A - {θ}) := by
  simp_rw [IsTranslationFamily, preimage_add_const_eq_sub_singleton]

/-- Characterization of `IsTranslationFamily` via measure pushforwards `(P 0).map (· + θ)`. -/
theorem isTranslationFamily_iff_map {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {P : E → Measure E} :
    IsTranslationFamily P ↔ ∀ θ, P θ = (P 0).map (fun x ↦ x + θ) := by
  constructor
  · intro h θ
    ext A hA
    rw [h θ A hA, Measure.map_apply (measurable_add_const θ) hA]
  · intro h θ A hA
    rw [h θ, Measure.map_apply (measurable_add_const θ) hA]

/-- The measure obtained by translating a base measure `P₀` by `θ` along `x ↦ x + θ`. -/
noncomputable def translatedMeasure {E : Type*} [AddGroup E] [MeasurableSpace E]
    (P₀ : Measure E) (θ : E) : Measure E :=
  P₀.map (fun x ↦ x + θ)

/-- Explicit pushforward unfolding of `translatedMeasure`. -/
theorem translatedMeasure_def {E : Type*} [AddGroup E] [MeasurableSpace E]
    (P₀ : Measure E) (θ : E) :
    translatedMeasure P₀ θ = P₀.map (fun x ↦ x + θ) := by
  rfl

/-- Evaluation of `translatedMeasure` on a measurable set. -/
theorem translatedMeasure_apply {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (P₀ : Measure E) (θ : E) {A : Set E} (hA : MeasurableSet A) :
    translatedMeasure P₀ θ A = P₀ ((fun x ↦ x + θ) ⁻¹' A) := by
  exact Measure.map_apply (measurable_add_const θ) hA

/-- Translating a measure by `0` leaves it unchanged. -/
@[simp]
theorem translatedMeasure_zero {E : Type*} [AddGroup E] [MeasurableSpace E] (P₀ : Measure E) :
    translatedMeasure P₀ 0 = P₀ := by
  simp [translatedMeasure]

/-- For any base measure `P₀`, `translatedMeasure P₀` is a translation family. -/
theorem isTranslationFamily_translatedMeasure {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (P₀ : Measure E) :
    IsTranslationFamily (translatedMeasure P₀) := by
  rw [isTranslationFamily_iff_map, translatedMeasure_zero]
  exact fun _ ↦ rfl

/-- Translating a probability measure yields a probability measure. -/
instance isProbabilityMeasure_translatedMeasure {E : Type*} [AddGroup E] [MeasurableSpace E]
    (P₀ : Measure E) (θ : E) [IsProbabilityMeasure P₀] :
    IsProbabilityMeasure (translatedMeasure P₀ θ) := by
  rw [translatedMeasure_def]
  infer_instance

/-- Bochner integrability under `translatedMeasure P₀ θ` is equivalent to integrability of the
shifted integrand `x ↦ f (x + θ)` under `P₀`. -/
theorem integrable_translatedMeasure_iff {E F : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [NormedAddCommGroup F] {P₀ : Measure E} {θ : E} {f : E → F} :
    Integrable f (translatedMeasure P₀ θ) ↔ Integrable (fun x ↦ f (x + θ)) P₀ := by
  exact (MeasurableEquiv.addRight θ).measurableEmbedding.integrable_map_iff

/-- Change-of-variables formula for the Bochner integral against `translatedMeasure P₀ θ`. -/
theorem integral_translatedMeasure {E F : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [NormedAddCommGroup F] [NormedSpace ℝ F] (P₀ : Measure E) (θ : E)
    (f : E → F) :
    ∫ x, f x ∂(translatedMeasure P₀ θ) = ∫ x, f (x + θ) ∂P₀ := by
  exact (MeasurableEquiv.addRight θ).measurableEmbedding.integral_map f

/-- For any translation family `P`, integrability under `P θ` is equivalent to integrability of
`x ↦ f (x + θ)` under `P 0`. -/
theorem integrable_of_isTranslationFamily_iff {E F : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [NormedAddCommGroup F] {P : E → Measure E} (hP : IsTranslationFamily P)
    {θ : E} {f : E → F} :
    Integrable f (P θ) ↔ Integrable (fun x ↦ f (x + θ)) (P 0) := by
  rw [isTranslationFamily_iff_map.mp hP θ, ← translatedMeasure_def,
    integrable_translatedMeasure_iff]

/-- Change-of-variables formula for Bochner integrals under any translation family `P`. -/
theorem integral_of_isTranslationFamily {E F : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [NormedAddCommGroup F] [NormedSpace ℝ F] {P : E → Measure E}
    (hP : IsTranslationFamily P) (f : E → F) (θ : E) :
    ∫ x, f x ∂(P θ) = ∫ x, f (x + θ) ∂(P 0) := by
  rw [isTranslationFamily_iff_map.mp hP θ, ← translatedMeasure_def, integral_translatedMeasure]

/-- Representation of `stochasticRelaxation` for a translation family as an integral against the
centered measure `P 0`. -/
theorem stochasticRelaxation_of_isTranslationFamily {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] {P : E → Measure E} (hP : IsTranslationFamily P) (f : E → ℝ) (θ : E) :
    stochasticRelaxation P f θ = ∫ x, f (x + θ) ∂(P 0) := by
  exact integral_of_isTranslationFamily hP f θ

end TranslationFamily

section ScaledTranslatedMeasure

/-- For nonzero scale `σ`, the affine preimage `(fun x ↦ σ • x + θ) ⁻¹' A` equals
`σ⁻¹ • (A - {θ})`. -/
theorem preimage_smul_add_eq_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} (hσ : σ ≠ 0) (θ : E) (A : Set E) :
    (fun x ↦ σ • x + θ) ⁻¹' A = σ⁻¹ • (A - {θ}) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_smul_set, Set.mem_sub, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact ⟨σ • x, ⟨σ • x + θ, hx, θ, rfl, add_sub_cancel_right _ _⟩, inv_smul_smul₀ hσ x⟩
  · rintro ⟨y, ⟨a, ha, _, rfl, rfl⟩, rfl⟩
    simpa [smul_inv_smul₀ hσ] using ha

/-- The scaled and translated measure `P₀.map (fun x ↦ σ • x + θ)` on a real normed space `E`. -/
noncomputable def scaledTranslatedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (P₀ : Measure E) (θ : E) (σ : ℝ) : Measure E :=
  P₀.map (fun x ↦ σ • x + θ)

/-- Explicit pushforward unfolding of `scaledTranslatedMeasure`. -/
theorem scaledTranslatedMeasure_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (P₀ : Measure E) (θ : E) (σ : ℝ) :
    scaledTranslatedMeasure P₀ θ σ = P₀.map (fun x ↦ σ • x + θ) := by
  rfl

/-- At unit scale `σ = 1`, `scaledTranslatedMeasure` reduces to `translatedMeasure`. -/
@[simp]
theorem scaledTranslatedMeasure_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (P₀ : Measure E) (θ : E) :
    scaledTranslatedMeasure P₀ θ 1 = translatedMeasure P₀ θ := by
  simp [scaledTranslatedMeasure, translatedMeasure]

/-- Affine scaling and translation of a probability measure produces a probability measure. -/
instance isProbabilityMeasure_scaledTranslatedMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (P₀ : Measure E) (θ : E) (σ : ℝ)
    [IsProbabilityMeasure P₀] :
    IsProbabilityMeasure (scaledTranslatedMeasure P₀ θ σ) := by
  rw [scaledTranslatedMeasure_def]
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Evaluation of `scaledTranslatedMeasure` on a measurable set. -/
theorem scaledTranslatedMeasure_apply (P₀ : Measure E) (θ : E) (σ : ℝ) {A : Set E}
    (hA : MeasurableSet A) :
    scaledTranslatedMeasure P₀ θ σ A = P₀ ((fun x ↦ σ • x + θ) ⁻¹' A) := by
  exact Measure.map_apply (by fun_prop) hA

/-- For `σ ≠ 0` and measurable `A`, `scaledTranslatedMeasure P₀ θ σ A = P₀ (σ⁻¹ • (A - {θ}))`. -/
theorem scaledTranslatedMeasure_apply_of_ne_zero (P₀ : Measure E) (θ : E) {σ : ℝ} (hσ : σ ≠ 0)
    {A : Set E} (hA : MeasurableSet A) :
    scaledTranslatedMeasure P₀ θ σ A = P₀ (σ⁻¹ • (A - {θ})) := by
  rw [scaledTranslatedMeasure_apply P₀ θ σ hA, preimage_smul_add_eq_of_ne_zero hσ θ A]

/-- For fixed scale `σ`, `θ ↦ scaledTranslatedMeasure P₀ θ σ` forms a translation family with
centered law `P₀.map (σ • ·)`. -/
theorem isTranslationFamily_scaledTranslatedMeasure (P₀ : Measure E) (σ : ℝ) :
    IsTranslationFamily (fun θ ↦ scaledTranslatedMeasure P₀ θ σ) := by
  intro θ A hA
  rw [scaledTranslatedMeasure_apply _ _ _ hA,
    scaledTranslatedMeasure_apply _ _ _ ((measurable_add_const θ) hA)]
  simp [Set.preimage]

/-- Bochner integrability under `scaledTranslatedMeasure P₀ θ σ` is equivalent to integrability of
`x ↦ f (σ • x + θ)` under `P₀` for every real scale `σ`. -/
theorem integrable_scaledTranslatedMeasure_iff {F : Type*} [NormedAddCommGroup F]
    {P₀ : Measure E} {θ : E} {σ : ℝ} {f : E → F} :
    Integrable f (scaledTranslatedMeasure P₀ θ σ) ↔
      Integrable (fun x ↦ f (σ • x + θ)) P₀ := by
  rcases ne_or_eq σ 0 with hσ | rfl
  · let e : E ≃ₜ E := (Homeomorph.smulOfNeZero σ hσ).trans (Homeomorph.addRight θ)
    exact e.measurableEmbedding.integrable_map_iff
  · simp only [scaledTranslatedMeasure_def, zero_smul, zero_add, Measure.map_const]
    rcases eq_or_ne (f θ) 0 with hf0 | hf0
    · constructor
      · intro _
        simp [hf0]
      · intro _
        refine (integrable_zero E F ((P₀ Set.univ) • Measure.dirac θ)).congr ?_
        have h_ae : (0 : E → F) =ᵐ[Measure.dirac θ] f := by
          rw [Filter.EventuallyEq, ae_dirac_eq]
          exact hf0.symm
        exact Measure.ae_smul_measure h_ae (P₀ Set.univ)
    · rw [integrable_const_iff]
      simp only [hf0, false_or]
      rcases eq_or_ne (P₀ Set.univ) 0 with h0 | h0
      · have hfin : IsFiniteMeasure P₀ := ⟨by simp [h0]⟩
        simp [h0, hfin]
      · rcases eq_or_ne (P₀ Set.univ) ⊤ with htop | htop
        · constructor
          · intro hint
            have hfin := hint.hasFiniteIntegral
            rw [HasFiniteIntegral, lintegral_smul_measure, lintegral_dirac] at hfin
            have hpos : (0 : ℝ≥0∞) < ‖f θ‖ₑ := by simpa using hf0
            simp [htop, ENNReal.top_mul hpos.ne'] at hfin
          · intro hfin
            exact absurd htop (measure_ne_top P₀ Set.univ)
        · have hfin : IsFiniteMeasure P₀ := ⟨htop.lt_top⟩
          rw [integrable_smul_measure h0 htop]
          simp [integrable_dirac, hfin]

/-- Change-of-variables formula for the Bochner integral against `scaledTranslatedMeasure P₀ θ σ`,
valid for all `σ : ℝ`. -/
theorem integral_scaledTranslatedMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P₀ : Measure E) (θ : E) (σ : ℝ) (f : E → F) :
    ∫ x, f x ∂(scaledTranslatedMeasure P₀ θ σ) = ∫ x, f (σ • x + θ) ∂P₀ := by
  by_cases hF : CompleteSpace F; swap
  · simp [integral_of_not_completeSpace hF]
  rcases ne_or_eq σ 0 with hσ | rfl
  · let e : E ≃ₜ E := (Homeomorph.smulOfNeZero σ hσ).trans (Homeomorph.addRight θ)
    exact e.measurableEmbedding.integral_map f
  · rw [scaledTranslatedMeasure_def]
    simp only [zero_smul, zero_add, Measure.map_const, integral_smul_measure, integral_dirac,
      integral_const, Measure.real]

/-- Representation of the scaled-translation stochastic relaxation as an expectation under `P₀`. -/
theorem stochasticRelaxation_scaledTranslatedMeasure (P₀ : Measure E) (f : E → ℝ) (θ : E)
    (σ : ℝ) :
    stochasticRelaxation (fun θ' ↦ scaledTranslatedMeasure P₀ θ' σ) f θ =
      ∫ x, f (σ • x + θ) ∂P₀ := by
  exact integral_scaledTranslatedMeasure P₀ θ σ f

end ScaledTranslatedMeasure

/-! ### Real-Valued Measure Densities -/

section HasMeasureDensity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Predicate stating that `k : Ω → ℝ` is a `μ`-almost-everywhere nonnegative real-valued density
of `ν` with respect to `μ`, i.e., `ν = μ.withDensity (fun x ↦ ENNReal.ofReal (k x))`. -/
def HasMeasureDensity (ν μ : Measure Ω) (k : Ω → ℝ) : Prop :=
  AEMeasurable k μ ∧ (0 ≤ᵐ[μ] k) ∧ ν = μ.withDensity (fun x ↦ ENNReal.ofReal (k x))

/-- Explicit unfolding of `HasMeasureDensity`. -/
theorem hasMeasureDensity_def (ν μ : Measure Ω) (k : Ω → ℝ) :
    HasMeasureDensity ν μ k =
      (AEMeasurable k μ ∧ (0 ≤ᵐ[μ] k) ∧ ν = μ.withDensity (fun x ↦ ENNReal.ofReal (k x))) := by
  rfl

/-- Characterization of `HasMeasureDensity` by `μ`-a.e. measurability, `μ`-a.e. nonnegativity, and
`withDensity` representation. -/
@[simp, grind =]
theorem hasMeasureDensity_iff {ν μ : Measure Ω} {k : Ω → ℝ} :
    HasMeasureDensity ν μ k ↔
      AEMeasurable k μ ∧ (0 ≤ᵐ[μ] k) ∧ ν = μ.withDensity (fun x ↦ ENNReal.ofReal (k x)) := by
  rfl

/-- The density `k` is `μ`-almost-everywhere measurable. -/
theorem HasMeasureDensity.aemeasurable {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) : AEMeasurable k μ := by
  exact h.1

/-- The density `k` is `μ`-almost-everywhere nonnegative. -/
theorem HasMeasureDensity.ae_nonneg {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) : 0 ≤ᵐ[μ] k := by
  exact h.2.1

/-- Representation of `ν` as `μ.withDensity (fun x ↦ ENNReal.ofReal (k x))`. -/
theorem HasMeasureDensity.eq_withDensity {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) :
    ν = μ.withDensity (fun x ↦ ENNReal.ofReal (k x)) := by
  exact h.2.2

/-- `HasMeasureDensity` is invariant under `μ`-almost-everywhere modification of `k`. -/
theorem HasMeasureDensity.congr_ae {ν μ : Measure Ω} {k k' : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) (hk : k =ᵐ[μ] k') :
    HasMeasureDensity ν μ k' := by
  refine ⟨h.aemeasurable.congr hk, h.ae_nonneg.trans_eq hk, ?_⟩
  rw [h.eq_withDensity]
  exact withDensity_congr_ae (hk.mono fun x hx ↦ congrArg ENNReal.ofReal hx)

/-- Any measure `ν` admitting a density with respect to `μ` is absolutely continuous with respect
to `μ`. -/
theorem HasMeasureDensity.absolutelyContinuous {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) : ν ≪ μ := by
  exact h.eq_withDensity ▸ withDensity_absolutelyContinuous μ _

/-- Under `HasMeasureDensity ν μ k`, the density `k` is strictly positive `ν`-almost everywhere. -/
theorem HasMeasureDensity.ae_pos {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) : ∀ᵐ x ∂ν, 0 < k x := by
  let k₀ : Ω → ℝ≥0 := fun x ↦ (k x).toNNReal
  have hk₀ : AEMeasurable k₀ μ := h.aemeasurable.real_toNNReal
  have hm_meas : Measurable (AEMeasurable.mk k₀ hk₀) := hk₀.measurable_mk
  have hν_eq : ν = μ.withDensity (fun x ↦ ENNReal.ofNNReal (AEMeasurable.mk k₀ hk₀ x)) := by
    rw [h.eq_withDensity]
    apply withDensity_congr_ae
    filter_upwards [hk₀.ae_eq_mk] with x hx
    exact congrArg ENNReal.ofNNReal hx
  have hm_pos : ∀ᵐ x ∂ν, 0 < NNReal.toReal (AEMeasurable.mk k₀ hk₀ x) := by
    rw [ae_iff]
    have hset : {x : Ω | ¬0 < NNReal.toReal (AEMeasurable.mk k₀ hk₀ x)} =
        AEMeasurable.mk k₀ hk₀ ⁻¹' {0} := by
      ext x
      simp [NNReal.coe_pos, pos_iff_ne_zero]
    have hmeas0 : MeasurableSet (AEMeasurable.mk k₀ hk₀ ⁻¹' {0}) :=
      hm_meas (measurableSet_singleton 0)
    rw [hset, hν_eq, withDensity_apply _ hmeas0]
    refine (setLIntegral_eq_zero_iff hmeas0 hm_meas.coe_nnreal_ennreal).mpr ?_
    filter_upwards with x hx
    simpa using hx
  have hmk_ν : (fun x ↦ NNReal.toReal (AEMeasurable.mk k₀ hk₀ x)) =ᵐ[ν] k := by
    refine h.absolutelyContinuous.ae_eq ?_
    filter_upwards [hk₀.ae_eq_mk, h.ae_nonneg] with x hx hnonneg
    rw [← hx]
    exact Real.coe_toNNReal (k x) hnonneg
  filter_upwards [hm_pos, hmk_ν] with x hx hxeq
  rwa [← hxeq]

/-- Evaluation of `ν` on a measurable set `A` as the Lebesgue integral of `ENNReal.ofReal ∘ k`. -/
theorem HasMeasureDensity.measure_apply {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) {A : Set Ω} (hA : MeasurableSet A) :
    ν A = ∫⁻ x in A, ENNReal.ofReal (k x) ∂μ := by
  rw [h.eq_withDensity, withDensity_apply _ hA]

/-- If `ν` is a finite measure with density `k` with respect to `μ`, then `k` is Bochner integrable
with respect to `μ`. -/
theorem HasMeasureDensity.integrable_of_isFiniteMeasure {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) [IsFiniteMeasure ν] : Integrable k μ := by
  refine ⟨h.aemeasurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun x ↦ ‖k x‖ₑ) =ᵐ[μ] fun x ↦ ENNReal.ofReal (k x) := by
    filter_upwards [h.ae_nonneg] with x hx
    rw [Real.eNorm_eq_ofReal hx]
  rw [lintegral_congr_ae hnorm]
  have huniv := h.measure_apply MeasurableSet.univ
  rw [Measure.restrict_univ] at huniv
  rw [← huniv]
  exact measure_lt_top ν Set.univ

/-- If `ν` is a probability measure with density `k` with respect to `μ`, then `∫ x, k x ∂μ = 1`. -/
theorem HasMeasureDensity.integral_eq_one {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) [IsProbabilityMeasure ν] :
    ∫ x, k x ∂μ = 1 := by
  have hk : Integrable k μ := h.integrable_of_isFiniteMeasure
  have hofReal : ENNReal.ofReal (∫ x, k x ∂μ) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hk h.ae_nonneg]
    have huniv := h.measure_apply MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ] at huniv
    exact huniv.symm
  have hnonneg : 0 ≤ ∫ x, k x ∂μ := integral_nonneg_of_ae h.ae_nonneg
  simpa [ENNReal.toReal_ofReal hnonneg] using congrArg ENNReal.toReal hofReal

/-- For a finite measure `ν` with density `k`, `ν A` equals `ENNReal.ofReal (∫ x in A, k x ∂μ)` on
every measurable set `A`. -/
theorem HasMeasureDensity.measure_apply_eq_ofReal_integral {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) [IsFiniteMeasure ν] {A : Set Ω} (hA : MeasurableSet A) :
    ν A = ENNReal.ofReal (∫ x in A, k x ∂μ) := by
  rw [h.measure_apply hA,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable_of_isFiniteMeasure.integrableOn
      (ae_restrict_of_ae h.ae_nonneg)]

/-- Equivalence between `ν`-a.e. strong measurability of `f` and `μ`-a.e. strong measurability of
`x ↦ k x • f x`, without requiring global measurability of `f`. -/
theorem HasMeasureDensity.aestronglyMeasurable_iff_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν μ : Measure Ω} {k : Ω → ℝ} (h : HasMeasureDensity ν μ k) {f : Ω → F} :
    AEStronglyMeasurable f ν ↔ AEStronglyMeasurable (fun x ↦ k x • f x) μ := by
  let k₀ : Ω → ℝ≥0 := fun x ↦ (k x).toNNReal
  have hk₀ : AEMeasurable k₀ μ := h.aemeasurable.real_toNNReal
  have hν_eq : ν = μ.withDensity (fun x ↦ ENNReal.ofNNReal (AEMeasurable.mk k₀ hk₀ x)) := by
    rw [h.eq_withDensity]
    apply withDensity_congr_ae
    filter_upwards [hk₀.ae_eq_mk] with x hx
    exact congrArg ENNReal.ofNNReal hx
  have hsmul_eq : (fun x ↦ NNReal.toReal (AEMeasurable.mk k₀ hk₀ x) • f x) =ᵐ[μ]
      fun x ↦ k x • f x := by
    filter_upwards [hk₀.ae_eq_mk, h.ae_nonneg] with x hx hnonneg
    rw [← hx]
    simp [k₀, Real.coe_toNNReal (k x) hnonneg]
  rw [hν_eq, aestronglyMeasurable_withDensity_iff hk₀.measurable_mk]
  exact aestronglyMeasurable_congr hsmul_eq

/-- If `f` is `ν`-a.e. strongly measurable, then `x ↦ k x • f x` is `μ`-a.e. strongly measurable. -/
theorem HasMeasureDensity.aestronglyMeasurable_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν μ : Measure Ω} {k : Ω → ℝ} (h : HasMeasureDensity ν μ k) {f : Ω → F}
    (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun x ↦ k x • f x) μ := by
  exact h.aestronglyMeasurable_iff_smul.mp hf

/-- Equivalence between Bochner integrability of `f` under `ν` and integrability of
`x ↦ k x • f x` under `μ`. -/
theorem HasMeasureDensity.integrable_iff_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν μ : Measure Ω} {k : Ω → ℝ} (h : HasMeasureDensity ν μ k) {f : Ω → F} :
    Integrable f ν ↔ Integrable (fun x ↦ k x • f x) μ := by
  let k₀ : Ω → ℝ≥0 := fun x ↦ (k x).toNNReal
  have hk₀ : AEMeasurable k₀ μ := h.aemeasurable.real_toNNReal
  have hν_eq : ν = μ.withDensity (fun x ↦ (k₀ x : ℝ≥0∞)) := h.eq_withDensity
  rw [hν_eq, integrable_withDensity_iff_integrable_smul₀ hk₀]
  refine integrable_congr ?_
  filter_upwards [h.ae_nonneg] with x hx
  simp [k₀, NNReal.smul_def, Real.coe_toNNReal (k x) hx]

/-- Bochner integrability of `f` under `ν` transfers to integrability of `x ↦ k x • f x` under
`μ`. -/
theorem HasMeasureDensity.integrable_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν μ : Measure Ω} {k : Ω → ℝ} (h : HasMeasureDensity ν μ k) {f : Ω → F}
    (hf : Integrable f ν) :
    Integrable (fun x ↦ k x • f x) μ := by
  exact h.integrable_iff_smul.mp hf

/-- Equivalence between integrability of `f : Ω → ℝ` under `ν` and integrability of
`x ↦ f x * k x` under `μ`. -/
theorem HasMeasureDensity.integrable_iff_mul {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) {f : Ω → ℝ} :
    Integrable f ν ↔ Integrable (fun x ↦ f x * k x) μ := by
  simpa only [smul_eq_mul, mul_comm] using h.integrable_iff_smul (f := f)

/-- Integrability of `f : Ω → ℝ` under `ν` transfers to integrability of `x ↦ f x * k x` under
`μ`. -/
theorem HasMeasureDensity.integrable_mul {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) {f : Ω → ℝ} (hf : Integrable f ν) :
    Integrable (fun x ↦ f x * k x) μ := by
  exact h.integrable_iff_mul.mp hf

/-- Bochner integral identity `∫ x, f x ∂ν = ∫ x, k x • f x ∂μ` under `HasMeasureDensity ν μ k`. -/
theorem HasMeasureDensity.integral_eq_integral_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν μ : Measure Ω} {k : Ω → ℝ} (h : HasMeasureDensity ν μ k) (f : Ω → F) :
    ∫ x, f x ∂ν = ∫ x, k x • f x ∂μ := by
  let k₀ : Ω → ℝ≥0 := fun x ↦ (k x).toNNReal
  have hk₀ : AEMeasurable k₀ μ := h.aemeasurable.real_toNNReal
  rw [h.eq_withDensity]
  change ∫ x, f x ∂μ.withDensity (fun x ↦ (k₀ x : ℝ≥0∞)) = ∫ x, k x • f x ∂μ
  rw [integral_withDensity_eq_integral_smul₀ hk₀ f]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_nonneg] with x hx
  simp [k₀, NNReal.smul_def, Real.coe_toNNReal (k x) hx]

/-- Real Bochner integral identity `∫ x, f x ∂ν = ∫ x, f x * k x ∂μ` under
`HasMeasureDensity ν μ k`. -/
theorem HasMeasureDensity.integral_eq_integral_mul {ν μ : Measure Ω} {k : Ω → ℝ}
    (h : HasMeasureDensity ν μ k) (f : Ω → ℝ) :
    ∫ x, f x ∂ν = ∫ x, f x * k x ∂μ := by
  simpa only [smul_eq_mul, mul_comm] using h.integral_eq_integral_smul f

/-- Density representation of `stochasticRelaxation P f θ` when `P θ` admits density `k` with
respect to `μ`. -/
theorem HasMeasureDensity.stochasticRelaxation_eq_integral_mul {Θ : Type*} {P : Θ → Measure Ω}
    {μ : Measure Ω} {k : Ω → ℝ} {θ : Θ} (h : HasMeasureDensity (P θ) μ k) (f : Ω → ℝ) :
    stochasticRelaxation P f θ = ∫ x, f x * k x ∂μ := by
  rw [stochasticRelaxation_def, h.integral_eq_integral_mul]

end HasMeasureDensity

/-! ### Rastrigin Benchmark and Isotropic Gaussian Carrier -/

section RastriginAndGaussian

/-- The `n`-dimensional Rastrigin benchmark objective
`x ↦ ‖x‖ ^ 2 - ∑ j : Fin n, a j * Real.cos (ξ j * x j)`. -/
noncomputable def rastrigin {n : ℕ} (a ξ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 2 - ∑ j : Fin n, a j * Real.cos (ξ j * x j)

/-- Explicit formula for `rastrigin`. -/
theorem rastrigin_def {n : ℕ} (a ξ : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rastrigin a ξ x = ‖x‖ ^ 2 - ∑ j : Fin n, a j * Real.cos (ξ j * x j) := by
  rfl

/-- Value of `rastrigin` at the origin. -/
@[simp]
theorem rastrigin_zero {n : ℕ} (a ξ : Fin n → ℝ) :
    rastrigin a ξ 0 = -∑ j : Fin n, a j := by
  simp [rastrigin]

/-- When all amplitudes `a j` are nonnegative, `0` is a global minimizer of `rastrigin a ξ`. -/
theorem rastrigin_zero_le {n : ℕ} {a ξ : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    (x : EuclideanSpace ℝ (Fin n)) :
    rastrigin a ξ 0 ≤ rastrigin a ξ x := by
  rw [rastrigin_zero, rastrigin_def]
  have hsum : ∑ j : Fin n, a j * Real.cos (ξ j * x j) ≤ ∑ j : Fin n, a j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one _) (ha j)
  have hnorm : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  linarith

/-- When all amplitudes `a j` are nonnegative, `0` is the strict unique global minimizer of
`rastrigin a ξ`. -/
theorem rastrigin_zero_lt_of_ne_zero {n : ℕ} {a ξ : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    rastrigin a ξ 0 < rastrigin a ξ x := by
  rw [rastrigin_zero, rastrigin_def]
  have hsum : ∑ j : Fin n, a j * Real.cos (ξ j * x j) ≤ ∑ j : Fin n, a j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one _) (ha j)
  have hnorm : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  linarith

/-- The Rastrigin function is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_rastrigin {n : ℕ} (a ξ : Fin n → ℝ) :
    ContDiff ℝ ⊤ (rastrigin a ξ) := by
  refine (contDiff_norm_sq ℝ).sub (ContDiff.sum fun j _ ↦ ?_)
  have hproj : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hproj))

/-- The Rastrigin function is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_rastrigin {n : ℕ} (a ξ : Fin n → ℝ) :
    Continuous (rastrigin a ξ) := by
  exact (contDiff_rastrigin a ξ).continuous

/-- Isotropic multivariate normal distribution `𝒩(θ, σ² I)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def isotropicGaussian {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Explicit unfolding of `isotropicGaussian`. -/
theorem isotropicGaussian_def {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    isotropicGaussian θ σ =
      ProbabilityTheory.multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rfl

/-- Every `isotropicGaussian θ σ` is a Gaussian measure. -/
theorem isGaussian_isotropicGaussian {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    IsGaussian (isotropicGaussian θ σ) := by
  rw [isotropicGaussian_def]
  infer_instance

/-- Every `isotropicGaussian θ σ` is a probability measure. -/
instance instIsProbabilityMeasureIsotropicGaussian {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) : IsProbabilityMeasure (isotropicGaussian θ σ) := by
  rw [isotropicGaussian_def]
  infer_instance

/-- At zero standard deviation `σ = 0`, `isotropicGaussian θ 0` degenerates to `Measure.dirac θ`. -/
@[simp]
theorem isotropicGaussian_zero_right {n : ℕ} (θ : EuclideanSpace ℝ (Fin n)) :
    isotropicGaussian θ 0 = Measure.dirac θ := by
  simp [isotropicGaussian, ProbabilityTheory.multivariateGaussian]

/-- At mean `0` and unit standard deviation `1`, `isotropicGaussian 0 1` equals `stdGaussian`. -/
@[simp]
theorem isotropicGaussian_zero_one {n : ℕ} :
    isotropicGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  simp [isotropicGaussian]

/-- For `0 ≤ σ`, `isotropicGaussian θ σ` coincides with the scaled-translation pushforward of
`ProbabilityTheory.stdGaussian` along `x ↦ σ • x + θ`. -/
theorem isotropicGaussian_eq_scaledTranslatedMeasure {n : ℕ} (θ : EuclideanSpace ℝ (Fin n))
    {σ : ℝ} (hσ : 0 ≤ σ) :
    isotropicGaussian θ σ =
      scaledTranslatedMeasure (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) θ σ := by
  rw [isotropicGaussian_def, ProbabilityTheory.multivariateGaussian, scaledTranslatedMeasure_def]
  have hsqrt :
      CFC.sqrt ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        σ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have ha : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ (σ ^ 2) • 1 :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (sq_nonneg σ))
    have hb : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ σ • 1 :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hσ)
    rw [CFC.sqrt_eq_iff _ _ ha hb, smul_mul_smul_comm, one_mul, sq]
  rw [hsqrt]
  congr 1
  ext x j
  simp [add_comm]

/-- For any fixed `σ : ℝ`, `θ ↦ isotropicGaussian θ σ` is a translation family. -/
theorem isTranslationFamily_isotropicGaussian {n : ℕ} (σ : ℝ) :
    IsTranslationFamily (fun θ : EuclideanSpace ℝ (Fin n) ↦ isotropicGaussian θ σ) := by
  have hsq : (0 : ℝ) ≤ |σ| := abs_nonneg σ
  have heq : ∀ θ : EuclideanSpace ℝ (Fin n), isotropicGaussian θ σ = isotropicGaussian θ |σ| := by
    intro θ
    simp [isotropicGaussian_def, sq_abs]
  simp_rw [heq, isotropicGaussian_eq_scaledTranslatedMeasure _ hsq]
  exact isTranslationFamily_scaledTranslatedMeasure _ |σ|

/-- The Rastrigin objective is Bochner integrable with respect to `isotropicGaussian θ σ` for all
parameters `θ` and `σ`. -/
theorem integrable_rastrigin_isotropicGaussian {n : ℕ} (a ξ : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Integrable (rastrigin a ξ) (isotropicGaussian θ σ) := by
  have := isGaussian_isotropicGaussian θ σ
  have hnorm : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) (isotropicGaussian θ σ) :=
    (IsGaussian.memLp_two_id (μ := isotropicGaussian θ σ)).integrable_norm_pow (by norm_num)
  have hcos : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin n, a j * Real.cos (ξ j * x j)) (isotropicGaussian θ σ) := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    refine Integrable.of_bound ?_ |a j| ?_
    · exact (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul hproj))).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  exact hnorm.sub hcos

/-- The isotropic Gaussian family `θ ↦ isotropicGaussian θ σ` and `rastrigin a ξ` form a valid
stochastic relaxation. -/
theorem isStochasticRelaxation_isotropicGaussian_rastrigin {n : ℕ} (a ξ : Fin n → ℝ) (σ : ℝ) :
    IsStochasticRelaxation (fun θ ↦ isotropicGaussian θ σ) (rastrigin a ξ) := by
  exact ⟨fun _ ↦ inferInstance, fun θ ↦ integrable_rastrigin_isotropicGaussian a ξ θ σ⟩

end RastriginAndGaussian

end Papers.arxiv_2011_06064
