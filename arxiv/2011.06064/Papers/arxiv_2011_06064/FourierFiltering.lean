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

public import PaperLib.Analysis.Distribution.TemperedSupport
public import Papers.arxiv_2011_06064.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Distributional Fourier Filtering and Scaled-Translated Schwartz Decay

This module formalizes the distributional Fourier apparatus and scaled-translated Schwartz decay
estimates from Section 5b of Nils Müller and Tobias Glasmachers, *Non-local Optimization:
Imposing Structure on Optimization Problems by Relaxation* (`arXiv:2011.06064v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2011.06064».HasSchwartzIntegrableMul` and
  `Papers.«arxiv-2011.06064».DefinesTemperedDistribution`: integrability against Schwartz functions
  and integral representation `T φ = ∫ x, (g x : ℂ) * φ x` of tempered distributions on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2011.06064».HasTemperedL1Growth`,
  `Papers.«arxiv-2011.06064».temperedDistributionOfTemperedL1`,
  `Papers.«arxiv-2011.06064».HasPolyBound`, and
  `Papers.«arxiv-2011.06064».HasUniformTemperedL1Growth`: weighted `L¹` and translation-uniform
  weighted `L¹` growth conditions, canonical tempered distribution construction via Jordan
  decomposition into temperate-growth measures, polynomial-bound sufficiency, and bounded/`Lᵖ`
  sufficiency.
* `Papers.«arxiv-2011.06064».ofRealSchwartz`,
  `Papers.«arxiv-2011.06064».scaledTranslatedSchwartz`, and
  `Papers.«arxiv-2011.06064».fourierInv_scaledTranslatedSchwartz_apply`: real-to-complex Schwartz
  coercion, scaled-translated Schwartz test functions `x ↦ (σ ^ n)⁻¹ • h (σ⁻¹ • (x - y))`, and
  their inverse Fourier transform `ξ ↦ exp(2πi ⟪y, ξ⟫) (𝓕⁻ h)(σ • ξ)`.
* `Papers.«arxiv-2011.06064».isVanishingOn_fourier_ball_iff_testFunction`: equivalence between
  distributional vanishing of `𝓕 T` on `Metric.ball 0 ε` and vanishing on smooth compactly
  supported test functions supported in `Metric.ball 0 ε`.
* `Papers.«arxiv-2011.06064».tendstoUniformlyOn_integral_scaledTranslatedSchwartz_of_bounded`:
  uniform decay as `σ → ∞` over any bounded set `K` of translation centers `y` for arbitrary
  integral-defined tempered distributions `T_g ∈ 𝓢'` whose Fourier transform vanishes near `0`.
* `Papers.«arxiv-2011.06064».exists_norm_integral_scaledTranslatedSchwartz_le_div_pow` and
  `Papers.«arxiv-2011.06064».forall_y_norm_integral_scaledTranslatedSchwartz_lt`: global-in-`y`
  quantitative `O(σ⁻ᵈ)` decay and global uniform convergence to `0` under
  `HasUniformTemperedL1Growth`.
* `Papers.«arxiv-2011.06064».mulCosDisturbance`,
  `Papers.«arxiv-2011.06064».isVanishingOn_fourier_mulCosDisturbance`, and
  `not_exists_uniform_integral_scaledTranslatedSchwartz_mulCosDisturbance`:
  the smooth polynomially bounded function `x ↦ (x 0) * Real.cos (x 0)` on
  `EuclideanSpace ℝ (Fin 1)` whose distributional Fourier transform vanishes on
  `Metric.ball 0 (1 / (4 * Real.pi))` while its scaled-translated Gaussian pairings grow linearly
  along lattice shifts `y_k = (2πk) e₀` for every fixed `σ > 0`.

## Source correspondence

* Section 5b, Footnote 3 (`writing/theory.tex`, line 686): `HasSchwartzIntegrableMul`,
  `DefinesTemperedDistribution`, `HasTemperedL1Growth`, `temperedDistributionOfTemperedL1`.
* Section 5b, Lemma 5.2 (`\label{lem:fourier1}`, `writing/theory.tex`, lines 682–740):
  `isVanishingOn_fourier_ball_iff_testFunction`,
  `fourierInv_scaledTranslatedSchwartz_apply`,
  `tendstoUniformlyOn_integral_scaledTranslatedSchwartz_of_bounded`,
  `tendsto_integral_scaledTranslatedSchwartz_atTop`,
  `exists_norm_integral_scaledTranslatedSchwartz_le_div_pow`,
  `forall_y_norm_integral_scaledTranslatedSchwartz_lt`,
  `exists_abs_integral_scaledTranslatedSchwartz_real_le_div_pow`,
  `forall_y_abs_integral_scaledTranslatedSchwartz_real_lt`.
-/

public section

open Complex Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal RealInnerProductSpace
  SchwartzMap Topology

namespace Papers.arxiv_2011_06064

/-! ### Real-to-Complex Schwartz Coercion and Tempered Integral Functionals -/

section TemperedIntegralFunctionals

/-- Canonical embedding of a real-valued Schwartz function into complex-valued Schwartz space via
`Complex.ofRealCLM`. -/
noncomputable def ofRealSchwartz {n : ℕ} (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  k.postcompCLM Complex.ofRealCLM

/-- Explicit unfolding of `ofRealSchwartz`. -/
theorem ofRealSchwartz_def {n : ℕ} (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ofRealSchwartz k = k.postcompCLM Complex.ofRealCLM := by rfl

/-- Pointwise evaluation of `ofRealSchwartz`. -/
@[simp, grind =]
theorem ofRealSchwartz_apply {n : ℕ} (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : ofRealSchwartz k x = (k x : ℂ) := by rfl

/-- Predicate stating that `g : EuclideanSpace ℝ (Fin n) → ℝ` has Lebesgue-integrable product with
every real-valued Schwartz function. -/
def HasSchwartzIntegrableMul {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ s : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), Integrable (fun x ↦ g x * s x) volume

/-- Explicit unfolding of `HasSchwartzIntegrableMul`. -/
theorem hasSchwartzIntegrableMul_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasSchwartzIntegrableMul g =
      ∀ s : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), Integrable (fun x ↦ g x * s x) volume := by rfl

/-- Characterization of `HasSchwartzIntegrableMul`. -/
@[simp, grind =]
theorem hasSchwartzIntegrableMul_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasSchwartzIntegrableMul g ↔
      ∀ s : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), Integrable (fun x ↦ g x * s x) volume := by rfl

/-- The zero function satisfies `HasSchwartzIntegrableMul`. -/
theorem HasSchwartzIntegrableMul.zero {n : ℕ} :
    HasSchwartzIntegrableMul (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) := fun _ ↦ by simp

/-- Pointwise sums preserve `HasSchwartzIntegrableMul`. -/
theorem HasSchwartzIntegrableMul.add {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : HasSchwartzIntegrableMul g₁) (hg₂ : HasSchwartzIntegrableMul g₂) :
    HasSchwartzIntegrableMul (fun x ↦ g₁ x + g₂ x) := by
  intro s; simp_rw [add_mul]; exact (hg₁ s).add (hg₂ s)

/-- Pointwise negation preserves `HasSchwartzIntegrableMul`. -/
theorem HasSchwartzIntegrableMul.neg {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasSchwartzIntegrableMul g) : HasSchwartzIntegrableMul (fun x ↦ -g x) := by
  intro s; simp_rw [neg_mul]; exact (hg s).neg

/-- Pointwise differences preserve `HasSchwartzIntegrableMul`. -/
theorem HasSchwartzIntegrableMul.sub {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : HasSchwartzIntegrableMul g₁) (hg₂ : HasSchwartzIntegrableMul g₂) :
    HasSchwartzIntegrableMul (fun x ↦ g₁ x - g₂ x) := by
  intro s; simp_rw [sub_mul]; exact (hg₁ s).sub (hg₂ s)

/-- Scalar multiplication by a real constant preserves `HasSchwartzIntegrableMul`. -/
theorem HasSchwartzIntegrableMul.const_mul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasSchwartzIntegrableMul g) (c : ℝ) :
    HasSchwartzIntegrableMul (fun x ↦ c * g x) := by
  intro s; simp_rw [mul_assoc]; exact (hg s).const_mul c

/-- Under `HasSchwartzIntegrableMul g`, the product `x ↦ (g x : ℂ) * φ x` is Bochner integrable for
every complex-valued Schwartz function `φ`. -/
theorem HasSchwartzIntegrableMul.integrable_complex {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasSchwartzIntegrableMul g) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun x ↦ (g x : ℂ) * φ x) volume := by
  set φRe : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := φ.postcompCLM Complex.reCLM
  set φIm : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := φ.postcompCLM Complex.imCLM
  have hRe := Complex.ofRealCLM.integrable_comp (hg φRe)
  have hIm := (Complex.ofRealCLM.integrable_comp (hg φIm)).const_mul Complex.I
  refine (hRe.add hIm).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [φRe, φIm, Pi.add_apply, SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_mul]
  calc (g x : ℂ) * ((φ x).re : ℂ) + Complex.I * ((g x : ℂ) * ((φ x).im : ℂ))
      = (g x : ℂ) * (((φ x).re : ℂ) + ((φ x).im : ℂ) * Complex.I) := by ring
    _ = (g x : ℂ) * φ x := by rw [Complex.re_add_im]

/-- Any function `g` whose product with every real Schwartz function is Lebesgue integrable is
almost-everywhere strongly measurable with respect to Lebesgue measure. -/
theorem HasSchwartzIntegrableMul.aestronglyMeasurable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasSchwartzIntegrableMul g) : AEStronglyMeasurable g volume := by
  set s : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := 1) (by simp)).postcompCLM
      Complex.reCLM
  have hs_eq : ∀ x : EuclideanSpace ℝ (Fin n), s x = Real.exp (-‖x‖ ^ 2) := fun x ↦ by
    simp only [s, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, Complex.reCLM_apply]
    have harg : (-1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hcont_inv : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (‖x‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_norm.pow 2)
  refine ((hg s).aestronglyMeasurable.mul hcont_inv.aestronglyMeasurable).congr
    (Eventually.of_forall fun x ↦ ?_)
  change (g x * s x) * Real.exp (‖x‖ ^ 2) = g x
  rw [hs_eq x, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Predicate stating that `g : EuclideanSpace ℝ (Fin n) → ℝ` has integrable product with every
complex Schwartz function and represents the tempered distribution `T` via Bochner integration. -/
def DefinesTemperedDistribution {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : Prop :=
  (∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Integrable (fun x ↦ (g x : ℂ) * φ x) volume) ∧
    ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), T φ = ∫ x, (g x : ℂ) * φ x

/-- Explicit unfolding of `DefinesTemperedDistribution`. -/
theorem definesTemperedDistribution_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    DefinesTemperedDistribution g T =
      ((∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Integrable (fun x ↦ (g x : ℂ) * φ x) volume) ∧
        ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), T φ = ∫ x, (g x : ℂ) * φ x) := by rfl

/-- Characterization of `DefinesTemperedDistribution`. -/
@[simp, grind =]
theorem definesTemperedDistribution_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} :
    DefinesTemperedDistribution g T ↔
      (∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Integrable (fun x ↦ (g x : ℂ) * φ x) volume) ∧
        ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), T φ = ∫ x, (g x : ℂ) * φ x := by rfl

/-- Product integrability extracted from `DefinesTemperedDistribution`. -/
theorem DefinesTemperedDistribution.integrable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (h : DefinesTemperedDistribution g T)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun x ↦ (g x : ℂ) * φ x) volume := h.1 φ

/-- Integral pairing formula extracted from `DefinesTemperedDistribution`. -/
theorem DefinesTemperedDistribution.apply_eq {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (h : DefinesTemperedDistribution g T)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : T φ = ∫ x, (g x : ℂ) * φ x := h.2 φ

/-- At most one tempered distribution is represented by integration against `g`. -/
theorem DefinesTemperedDistribution.unique {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {T₁ T₂ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h₁ : DefinesTemperedDistribution g T₁) (h₂ : DefinesTemperedDistribution g T₂) :
    T₁ = T₂ := by ext φ; rw [h₁.apply_eq φ, h₂.apply_eq φ]

/-- `DefinesTemperedDistribution g T` implies `HasSchwartzIntegrableMul g`. -/
theorem DefinesTemperedDistribution.hasSchwartzIntegrableMul {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : DefinesTemperedDistribution g T) : HasSchwartzIntegrableMul g := by
  intro s
  refine (Complex.reCLM.integrable_comp (h.integrable (ofRealSchwartz s))).congr
    (Eventually.of_forall fun x ↦ ?_)
  change ((g x : ℂ) * (s x : ℂ)).re = g x * s x
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- `DefinesTemperedDistribution g T` implies that `g` is Lebesgue-a.e. strongly measurable. -/
theorem DefinesTemperedDistribution.aestronglyMeasurable {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : DefinesTemperedDistribution g T) : AEStronglyMeasurable g volume :=
  h.hasSchwartzIntegrableMul.aestronglyMeasurable

/-- Pairing `T` with `ofRealSchwartz s` yields the coerced real integral `∫ x, g x * s x`. -/
theorem DefinesTemperedDistribution.apply_ofRealSchwartz {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : DefinesTemperedDistribution g T) (s : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    T (ofRealSchwartz s) = ((∫ x, g x * s x : ℝ) : ℂ) := by
  rw [h.apply_eq (ofRealSchwartz s), ← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.ofReal_mul])

/-- The zero function represents the zero tempered distribution. -/
theorem DefinesTemperedDistribution.zero {n : ℕ} :
    DefinesTemperedDistribution (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) 0 :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Linearity of `DefinesTemperedDistribution` under pointwise addition. -/
theorem DefinesTemperedDistribution.add {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {T₁ T₂ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h₁ : DefinesTemperedDistribution g₁ T₁) (h₂ : DefinesTemperedDistribution g₂ T₂) :
    DefinesTemperedDistribution (fun x ↦ g₁ x + g₂ x) (T₁ + T₂) := by
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · simp_rw [Complex.ofReal_add, add_mul]; exact (h₁.integrable φ).add (h₂.integrable φ)
  · change T₁ φ + T₂ φ = ∫ x, ((g₁ x + g₂ x : ℝ) : ℂ) * φ x
    rw [h₁.apply_eq φ, h₂.apply_eq φ, ← integral_add (h₁.integrable φ) (h₂.integrable φ)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by push_cast; ring)

/-- Linearity of `DefinesTemperedDistribution` under negation. -/
theorem DefinesTemperedDistribution.neg {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (h : DefinesTemperedDistribution g T) :
    DefinesTemperedDistribution (fun x ↦ -g x) (-T) := by
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · simp_rw [Complex.ofReal_neg, neg_mul]; exact (h.integrable φ).neg
  · change -T φ = ∫ x, ((-g x : ℝ) : ℂ) * φ x
    rw [h.apply_eq φ, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by push_cast; ring)

/-- Linearity of `DefinesTemperedDistribution` under pointwise subtraction. -/
theorem DefinesTemperedDistribution.sub {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {T₁ T₂ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h₁ : DefinesTemperedDistribution g₁ T₁) (h₂ : DefinesTemperedDistribution g₂ T₂) :
    DefinesTemperedDistribution (fun x ↦ g₁ x - g₂ x) (T₁ - T₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Linearity of `DefinesTemperedDistribution` under real scalar multiplication. -/
theorem DefinesTemperedDistribution.const_mul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (h : DefinesTemperedDistribution g T) (c : ℝ) :
    DefinesTemperedDistribution (fun x ↦ c * g x) ((c : ℂ) • T) := by
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · simp_rw [Complex.ofReal_mul, mul_assoc]; exact (h.integrable φ).const_mul (c : ℂ)
  · change (c : ℂ) * T φ = ∫ x, ((c * g x : ℝ) : ℂ) * φ x
    rw [h.apply_eq φ, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by push_cast; ring)

end TemperedIntegralFunctionals

/-! ### Weighted `L¹`, Polynomial, and Translation-Uniform Tempered `L¹` Growth -/

section TemperedGrowthConditions

/-- Weighted `L¹` growth condition ensuring that `g` is measurable and `(1 + ‖x‖) ^ (-N) |g(x)|`
is Lebesgue integrable for some `N : ℕ`. -/
def HasTemperedL1Growth {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable g volume ∧
    ∃ N : ℕ, Integrable (fun x ↦ |g x| * (1 + ‖x‖) ^ (-(N : ℝ))) volume

/-- Explicit unfolding of `HasTemperedL1Growth`. -/
theorem hasTemperedL1Growth_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasTemperedL1Growth g =
      (AEStronglyMeasurable g volume ∧
        ∃ N : ℕ, Integrable (fun x ↦ |g x| * (1 + ‖x‖) ^ (-(N : ℝ))) volume) := by rfl

/-- Characterization of `HasTemperedL1Growth`. -/
@[simp, grind =]
theorem hasTemperedL1Growth_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasTemperedL1Growth g ↔
      AEStronglyMeasurable g volume ∧
        ∃ N : ℕ, Integrable (fun x ↦ |g x| * (1 + ‖x‖) ^ (-(N : ℝ))) volume := by rfl

private theorem hasTemperateGrowth_withDensity_of_le_abs {n : ℕ}
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g)
    (hh_meas : AEStronglyMeasurable h volume) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_le : ∀ x, h x ≤ |g x|) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (h x))).HasTemperateGrowth := by
  obtain ⟨N, hN⟩ := hg.2
  have hdens : HasMeasureDensity
      (volume.withDensity (fun x ↦ ENNReal.ofReal (h x))) volume h :=
    hasMeasureDensity_iff.mpr ⟨hh_meas.aemeasurable, Eventually.of_forall hh_nonneg, rfl⟩
  refine ⟨⟨N, hdens.integrable_iff_mul.mpr ?_⟩⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (-(N : ℝ))) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  refine hN.mono' (hcont.aestronglyMeasurable.mul hh_meas) (Eventually.of_forall fun x ↦ ?_)
  have hw_nonneg : 0 ≤ (1 + ‖x‖) ^ (-(N : ℝ)) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hw_nonneg (hh_nonneg x)), mul_comm]
  exact mul_le_mul_of_nonneg_right (hh_le x) hw_nonneg

/-- Canonical tempered distribution `T_g ∈ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)` associated with a
function `g` satisfying `HasTemperedL1Growth g`, constructed via Jordan decomposition into
temperate-growth positive and negative measures. -/
noncomputable def temperedDistributionOfTemperedL1 {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasTemperedL1Growth g) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  let μPos := volume.withDensity (fun x ↦ ENNReal.ofReal (max (g x) 0))
  let μNeg := volume.withDensity (fun x ↦ ENNReal.ofReal (max (-g x) 0))
  have _ : μPos.HasTemperateGrowth :=
    hasTemperateGrowth_withDensity_of_le_abs hg (hg.1.sup aestronglyMeasurable_const)
      (fun x ↦ le_max_right (g x) 0) (fun x ↦ max_le (le_abs_self (g x)) (abs_nonneg (g x)))
  have _ : μNeg.HasTemperateGrowth :=
    hasTemperateGrowth_withDensity_of_le_abs hg (hg.1.neg.sup aestronglyMeasurable_const)
      (fun x ↦ le_max_right (-g x) 0) (fun x ↦ max_le (neg_le_abs (g x)) (abs_nonneg (g x)))
  μPos.toTemperedDistribution - μNeg.toTemperedDistribution

/-- `temperedDistributionOfTemperedL1 hg` represents `g` as a tempered distribution via Bochner
integration against every complex Schwartz function. -/
theorem definesTemperedDistribution_temperedDistributionOfTemperedL1 {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasTemperedL1Growth g) :
    DefinesTemperedDistribution g (temperedDistributionOfTemperedL1 hg) := by
  set gPos : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (g x) 0
  set gNeg : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (-g x) 0
  set μPos := volume.withDensity (fun x ↦ ENNReal.ofReal (gPos x))
  set μNeg := volume.withDensity (fun x ↦ ENNReal.ofReal (gNeg x))
  have _ : μPos.HasTemperateGrowth :=
    hasTemperateGrowth_withDensity_of_le_abs hg (hg.1.sup aestronglyMeasurable_const)
      (fun x ↦ le_max_right (g x) 0) (fun x ↦ max_le (le_abs_self (g x)) (abs_nonneg (g x)))
  have _ : μNeg.HasTemperateGrowth :=
    hasTemperateGrowth_withDensity_of_le_abs hg (hg.1.neg.sup aestronglyMeasurable_const)
      (fun x ↦ le_max_right (-g x) 0) (fun x ↦ max_le (neg_le_abs (g x)) (abs_nonneg (g x)))
  have hDensPos : HasMeasureDensity μPos volume gPos :=
    hasMeasureDensity_iff.mpr ⟨(hg.1.sup aestronglyMeasurable_const).aemeasurable,
      Eventually.of_forall fun x ↦ le_max_right (g x) 0, rfl⟩
  have hDensNeg : HasMeasureDensity μNeg volume gNeg :=
    hasMeasureDensity_iff.mpr ⟨(hg.1.neg.sup aestronglyMeasurable_const).aemeasurable,
      Eventually.of_forall fun x ↦ le_max_right (-g x) 0, rfl⟩
  have hsplit : ∀ x, gPos x - gNeg x = g x := fun x ↦ by
    rcases le_total 0 (g x) with h0 | h0
    · simp [gPos, gNeg, max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
    · simp [gPos, gNeg, max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
  have hint := fun φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦
    (⟨hDensPos.integrable_smul (φ.integrable (μ := μPos)),
      hDensNeg.integrable_smul (φ.integrable (μ := μNeg))⟩ :
      Integrable (fun x ↦ gPos x • φ x) volume ∧ Integrable (fun x ↦ gNeg x • φ x) volume)
  refine ⟨fun φ ↦ ((hint φ).1.sub (hint φ).2).congr (Eventually.of_forall fun x ↦ ?_), fun φ ↦ ?_⟩
  · change (gPos x : ℂ) * φ x - (gNeg x : ℂ) * φ x = (g x : ℂ) * φ x
    rw [← sub_mul, ← Complex.ofReal_sub, hsplit x]
  · change μPos.toTemperedDistribution φ - μNeg.toTemperedDistribution φ = ∫ x, (g x : ℂ) * φ x
    rw [Measure.toTemperedDistribution_apply μPos φ, Measure.toTemperedDistribution_apply μNeg φ,
      hDensPos.integral_eq_integral_smul, hDensNeg.integral_eq_integral_smul,
      ← integral_sub (hint φ).1 (hint φ).2]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (gPos x : ℂ) * φ x - (gNeg x : ℂ) * φ x = (g x : ℂ) * φ x
    rw [← sub_mul, ← Complex.ofReal_sub, hsplit x]

/-- Pointwise evaluation of `temperedDistributionOfTemperedL1 hg` on a complex Schwartz test
function. -/
@[simp]
theorem temperedDistributionOfTemperedL1_apply {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasTemperedL1Growth g) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedDistributionOfTemperedL1 hg φ = ∫ x, (g x : ℂ) * φ x :=
  (definesTemperedDistribution_temperedDistributionOfTemperedL1 hg).apply_eq φ

/-- `HasTemperedL1Growth g` implies `HasSchwartzIntegrableMul g`. -/
theorem HasTemperedL1Growth.hasSchwartzIntegrableMul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasTemperedL1Growth g) : HasSchwartzIntegrableMul g :=
  (definesTemperedDistribution_temperedDistributionOfTemperedL1 hg).hasSchwartzIntegrableMul

/-- Polynomial growth bound `|g x| ≤ C * (1 + ‖x‖) ^ d` on `EuclideanSpace ℝ (Fin n)`. -/
def HasPolyBound {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ d

/-- Explicit unfolding of `HasPolyBound`. -/
theorem hasPolyBound_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasPolyBound g = ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ d := by rfl

/-- Characterization of `HasPolyBound`. -/
@[simp, grind =]
theorem hasPolyBound_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasPolyBound g ↔ ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ d := by rfl

/-- Every a.e. strongly measurable polynomially bounded function satisfies `HasTemperedL1Growth`. -/
theorem HasPolyBound.hasTemperedL1Growth {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg : HasPolyBound g) : HasTemperedL1Growth g := by
  obtain ⟨C, d, _, hbound⟩ := hg
  refine ⟨hg_meas, ⟨d + n + 1, ?_⟩⟩
  have hint_base :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ C * (1 + ‖x‖) ^ (-(n + 1 : ℝ))) volume :=
    (integrable_one_add_norm (by simp)).const_mul C
  have hcont :
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ (-((d + n + 1 : ℕ) : ℝ))) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  refine hint_base.mono' (hg_meas.norm.mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  have h1 : 0 < 1 + ‖x‖ := by positivity
  have hw_nonneg : 0 ≤ (1 + ‖x‖) ^ (-((d + n + 1 : ℕ) : ℝ)) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hw_nonneg)]
  calc |g x| * (1 + ‖x‖) ^ (-((d + n + 1 : ℕ) : ℝ))
      ≤ C * (1 + ‖x‖) ^ d * (1 + ‖x‖) ^ (-((d + n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hbound x) hw_nonneg
    _ = C * ((1 + ‖x‖) ^ (d : ℝ) * (1 + ‖x‖) ^ (-((d + n + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_natCast, mul_assoc]
    _ = C * (1 + ‖x‖) ^ (-(n + 1 : ℝ)) := by rw [← Real.rpow_add h1]; congr 2; push_cast; ring

/-- Translation-uniform weighted `L¹` growth condition: `g` is measurable and there exist `N : ℕ`
and `C ≥ 0` such that `∫ x, |g x| * (1 + ‖x - y‖) ^ (-N) ≤ C` uniformly for all `y`. -/
def HasUniformTemperedL1Growth {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable g volume ∧
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        Integrable (fun x ↦ |g x| * (1 + ‖x - y‖) ^ (-(N : ℝ))) volume ∧
          ∫ x, |g x| * (1 + ‖x - y‖) ^ (-(N : ℝ)) ≤ C

/-- Explicit unfolding of `HasUniformTemperedL1Growth`. -/
theorem hasUniformTemperedL1Growth_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasUniformTemperedL1Growth g =
      (AEStronglyMeasurable g volume ∧ ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          Integrable (fun x ↦ |g x| * (1 + ‖x - y‖) ^ (-(N : ℝ))) volume ∧
            ∫ x, |g x| * (1 + ‖x - y‖) ^ (-(N : ℝ)) ≤ C) := by rfl

/-- Characterization of `HasUniformTemperedL1Growth`. -/
@[simp, grind =]
theorem hasUniformTemperedL1Growth_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasUniformTemperedL1Growth g ↔
      AEStronglyMeasurable g volume ∧ ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          Integrable (fun x ↦ |g x| * (1 + ‖x - y‖) ^ (-(N : ℝ))) volume ∧
            ∫ x, |g x| * (1 + ‖x - y‖) ^ (-(N : ℝ)) ≤ C := by rfl

/-- Evaluating `HasUniformTemperedL1Growth` at `y = 0` yields `HasTemperedL1Growth`. -/
theorem HasUniformTemperedL1Growth.hasTemperedL1Growth {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasUniformTemperedL1Growth g) :
    HasTemperedL1Growth g := by
  obtain ⟨hmeas, N, _, _, hy⟩ := hg
  exact ⟨hmeas, N, by simpa only [sub_zero] using (hy 0).1⟩

/-- Every globally bounded Lebesgue-a.e. strongly measurable function satisfies
`HasUniformTemperedL1Growth`. -/
theorem hasUniformTemperedL1Growth_of_bdd {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hbdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    HasUniformTemperedL1Growth g := by
  obtain ⟨B, hB⟩ := hbdd
  have hB0 : 0 ≤ B := (abs_nonneg (g 0)).trans (hB 0)
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 + ‖z‖) ^ (-((n + 1 : ℕ) : ℝ))
  have hw_int : Integrable w volume := integrable_one_add_norm (by simp)
  refine ⟨hg_meas, n + 1, B * ∫ z, w z, mul_nonneg hB0 (integral_nonneg fun _ ↦ by positivity),
    fun y ↦ ?_⟩
  have hw_sub : Integrable (fun x ↦ B * w (x - y)) volume :=
    (hw_int.comp_sub_right y).const_mul B
  have hw_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ w (x - y)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hint : Integrable (fun x ↦ |g x| * w (x - y)) volume := by
    refine hw_sub.mono' (hg_meas.norm.mul hw_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hwy : 0 ≤ w (x - y) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hwy)]
    exact mul_le_mul_of_nonneg_right (hB x) hwy
  refine ⟨hint, ?_⟩
  calc
    ∫ x, |g x| * w (x - y) ≤ ∫ x, B * w (x - y) :=
      integral_mono hint hw_sub fun x ↦ mul_le_mul_of_nonneg_right (hB x) (by positivity)
    _ = B * ∫ x, w (x - y) := integral_const_mul B _
    _ = B * ∫ z, w z := by rw [integral_sub_right_eq_self w y]

/-- Every function `g ∈ Lᵖ(EuclideanSpace ℝ (Fin n))` with `1 ≤ p ≤ ∞` satisfies
`HasUniformTemperedL1Growth`. -/
theorem hasUniformTemperedL1Growth_of_memLp {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hg : MemLp g p volume) :
    HasUniformTemperedL1Growth g := by
  set q : ℝ≥0∞ := p.conjExponent
  have _ : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp
  obtain ⟨N, hN⟩ :=
    (inferInstance : (volume : Measure (EuclideanSpace ℝ (Fin n))).HasTemperateGrowth)
      |>.exists_eLpNorm_lt_top q
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 + ‖z‖) ^ (-(N : ℝ))
  have hw_cont : Continuous w :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  set B := ContinuousLinearMap.mul ℝ ℝ
  set C_enn : ℝ≥0∞ := ‖B‖ₑ * eLpNorm g p volume * eLpNorm w q volume
  have hC_lt : C_enn < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top) hN
  refine ⟨hg.aestronglyMeasurable, N, C_enn.toReal, ENNReal.toReal_nonneg, fun y ↦ ?_⟩
  have hw_sub_eq : eLpNorm (fun x ↦ w (x - y)) q volume = eLpNorm w q volume := by
    have hemb : eLpNorm w q (Measure.map (fun x ↦ x - y) volume) =
        eLpNorm (fun x ↦ w (x - y)) q volume :=
      (measurableEmbedding_subRight y).eLpNorm_map_measure
    rwa [(measurePreserving_sub_right volume y).map_eq, eq_comm] at hemb
  have hw_sub_memLp : MemLp (fun x ↦ w (x - y)) q volume := by rw [MemLp, hw_sub_eq]; exact hN
  have hint : Integrable (fun x ↦ |g x| * w (x - y)) volume :=
    memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 hg.norm hw_sub_memLp)
  refine ⟨hint, ?_⟩
  have hnonneg : ∀ x, 0 ≤ |g x| * w (x - y) := fun _ ↦ mul_nonneg (abs_nonneg _) (by positivity)
  have hint_eq : ∫ x, |g x| * w (x - y) =
      (eLpNorm (fun x ↦ |g x| * w (x - y)) 1 volume).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
      hint.aestronglyMeasurable, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    exact congrArg ENNReal.toReal
      (lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal (hnonneg x)).symm)
  have hnorm_abs : eLpNorm (fun x ↦ |g x|) p volume = eLpNorm g p volume := by
    simp_rw [← Real.norm_eq_abs]; exact eLpNorm_norm g hg.aestronglyMeasurable
  rw [hint_eq]
  refine ENNReal.toReal_mono hC_lt.ne ?_
  calc
    eLpNorm (fun x ↦ B (|g x|) (w (x - y))) 1 volume
        ≤ ‖B‖ₑ * eLpNorm (fun x ↦ |g x|) p volume * eLpNorm (fun x ↦ w (x - y)) q volume :=
          eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm B hg.norm.aestronglyMeasurable
            hw_sub_memLp.aestronglyMeasurable
    _ = C_enn := by rw [hnorm_abs, hw_sub_eq]

end TemperedGrowthConditions

/-! ### Scaled-Translated Schwartz Functions and Inverse Fourier Transform -/

section ScaledTranslatedSchwartz

/-- The scaled and translated Schwartz function `x ↦ (σ ^ n)⁻¹ • h (σ⁻¹ • (x - y))` on
`EuclideanSpace ℝ (Fin n)` for `0 < σ`. -/
noncomputable def scaledTranslatedSchwartz {n : ℕ} (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((σ ^ n)⁻¹ : ℝ) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 σ⁻¹ (inv_ne_zero hσ.ne')) :
        EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) h).compSubConstCLM ℂ y)

/-- Pointwise evaluation of `scaledTranslatedSchwartz`. -/
@[simp, grind =]
theorem scaledTranslatedSchwartz_apply {n : ℕ} (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    scaledTranslatedSchwartz h y hσ x = ((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y)) := by
  simp [scaledTranslatedSchwartz]

/-- Helper giving the modulation formula for `𝓕⁻` under right translation `x ↦ f (x - y)`. -/
private theorem fourierInv_sub_right {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : E → F) (y ξ : E) :
    𝓕⁻ (fun x ↦ f (x - y)) ξ = Real.fourierChar ⟪y, ξ⟫ • 𝓕⁻ f ξ := by
  simp only [Real.fourierInv_eq]
  rw [← integral_add_right_eq_self (fun x ↦ Real.fourierChar ⟪x, ξ⟫ • f (x - y)) y]
  simp only [add_sub_cancel_right]
  have hpt : ∀ x, Real.fourierChar ⟪x + y, ξ⟫ • f x =
      (Real.fourierChar ⟪y, ξ⟫ : ℂ) • (Real.fourierChar ⟪x, ξ⟫ • f x) := fun x ↦ by
    rw [inner_add_left, AddChar.map_add_eq_mul, mul_comm, mul_smul]; rfl
  simp_rw [hpt, integral_smul]
  rfl

/-- Pointwise formula for the inverse Fourier transform of `scaledTranslatedSchwartz h y hσ`:
`(𝓕⁻ (scaledTranslatedSchwartz h y hσ)) ξ = exp(2πi ⟪y, ξ⟫) * (𝓕⁻ h) (σ • ξ)`. -/
theorem fourierInv_scaledTranslatedSchwartz_apply {n : ℕ} (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin n)) :
    (𝓕⁻ (scaledTranslatedSchwartz h y hσ)) ξ =
      Complex.exp (2 * Real.pi * ⟪y, ξ⟫ * Complex.I) * (𝓕⁻ h) (σ • ξ) := by
  rw [SchwartzMap.fourierInv_coe]
  have hcoe : (scaledTranslatedSchwartz h y hσ : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ ((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y)) :=
    funext (scaledTranslatedSchwartz_apply h y hσ)
  rw [hcoe]
  set F : EuclideanSpace ℝ (Fin n) → ℂ := fun z ↦ ((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • z)
  change 𝓕⁻ (fun x ↦ F (x - y)) ξ = _
  rw [fourierInv_sub_right F y ξ]
  have hF : 𝓕⁻ F ξ = (𝓕⁻ h) (σ • ξ) := by
    simp only [F, Real.fourierInv_eq]
    simp_rw [smul_comm (Real.fourierChar _) ((σ ^ n)⁻¹ : ℝ)]
    rw [integral_smul, ← Real.fourierInv_eq,
      TauCeti.fourierInv_comp_smul (h : EuclideanSpace ℝ (Fin n) → ℂ) σ⁻¹ ξ,
      finrank_euclideanSpace_fin, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hσ n)), inv_inv,
      inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hσ.ne'), one_smul,
      ← SchwartzMap.fourierInv_coe]
  rw [hF, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 2; push_cast; ring

/-- Distributional Fourier duality identity pairing any `T ∈ 𝓢'` against
`scaledTranslatedSchwartz h y hσ`. -/
theorem apply_scaledTranslatedSchwartz_eq_fourier_apply {n : ℕ}
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    T (scaledTranslatedSchwartz h y hσ) =
      (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (𝓕⁻ (scaledTranslatedSchwartz h y hσ)) := by
  have hinv : 𝓕⁻ (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = T :=
    FourierTransform.fourierInv_fourier_eq T
  conv_lhs => rw [← hinv]
  rfl

end ScaledTranslatedSchwartz

/-! ### Equivalence of Distributional Fourier Vanishing on `U_ε(0)` with `C_c^∞` Test Functions -/

section TestFunctionEquivalence

/-- Distributional vanishing of `𝓕 T` on `Metric.ball 0 ε` is equivalent to vanishing on all
smooth compactly supported real-valued test functions supported in `Metric.ball 0 ε`. -/
theorem isVanishingOn_fourier_ball_iff_testFunction {n : ℕ}
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (ε : ℝ) :
    Distribution.IsVanishingOn (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) ↔
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
        tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε →
          (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (TestFunction.toSchwartzCLM φ) = 0 := by
  rw [TemperedDistribution.isVanishingOn_iff_toDistributionLM]
  exact ⟨fun h φ hφ ↦ by simpa only [TemperedDistribution.toDistributionLM_apply] using h φ hφ,
    fun h φ hφ ↦ by simpa only [TemperedDistribution.toDistributionLM_apply] using h φ hφ⟩

/-- Distributional vanishing of `𝓕 T` on `Metric.ball 0 ε` is also equivalent to vanishing on all
smooth compactly supported complex-valued test functions supported in `Metric.ball 0 ε`. -/
theorem isVanishingOn_fourier_ball_iff_complexTestFunction {n : ℕ}
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (ε : ℝ) :
    Distribution.IsVanishingOn (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) ↔
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ),
        tsupport (φ : EuclideanSpace ℝ (Fin n) → ℂ) ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε →
          (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
            (φ.hasCompactSupport.toSchwartzMap φ.contDiff) = 0 := by
  rw [isVanishingOn_fourier_ball_iff_testFunction]
  constructor
  · intro h φ hφ
    let φRe : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
      ⟨fun x ↦ (φ x).re, Complex.reCLM.contDiff.comp φ.contDiff,
        φ.hasCompactSupport.comp_left Complex.zero_re, fun _ _ ↦ trivial⟩
    let φIm : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
      ⟨fun x ↦ (φ x).im, Complex.imCLM.contDiff.comp φ.contDiff,
        φ.hasCompactSupport.comp_left Complex.zero_im, fun _ _ ↦ trivial⟩
    have hsplit : φ.hasCompactSupport.toSchwartzMap φ.contDiff =
        TestFunction.toSchwartzCLM φRe + Complex.I • TestFunction.toSchwartzCLM φIm := by
      ext x
      change φ x = ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ)
      simpa [mul_comm] using (Complex.re_add_im (φ x)).symm
    rw [hsplit, map_add, map_smul,
      h φRe ((tsupport_comp_subset Complex.zero_re (φ : _ → ℂ)).trans hφ),
      h φIm ((tsupport_comp_subset Complex.zero_im (φ : _ → ℂ)).trans hφ), smul_zero, add_zero]
  · intro h φ hφ
    let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ) :=
      ⟨fun x ↦ (φ x : ℂ), Complex.ofRealCLM.contDiff.comp φ.contDiff,
        φ.hasCompactSupport.comp_left Complex.ofReal_zero, fun _ _ ↦ trivial⟩
    have heq : TestFunction.toSchwartzCLM φ = ψ.hasCompactSupport.toSchwartzMap ψ.contDiff := by
      ext x; simp only [TestFunction.toSchwartzCLM_apply]; rfl
    rw [heq]
    exact h ψ ((tsupport_comp_subset Complex.ofReal_zero (φ : _ → ℝ)).trans hφ)

end TestFunctionEquivalence

/-! ### High-Pass Modulated Schwartz Seminorm Decay and Main Decay Theorems -/

section FourierFilteringDecay

private noncomputable def dilatedSchwartz {n : ℕ} (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {σ : ℝ} (hσ : 0 < σ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 σ hσ.ne') :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) s

@[simp]
private theorem dilatedSchwartz_apply {n : ℕ} (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dilatedSchwartz s hσ ξ = s (σ • ξ) := rfl

private theorem hasTemperateGrowth_phase {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (2 * Real.pi * ⟪y, ξ⟫ * Complex.I)).HasTemperateGrowth := by
  have hlin : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 2 * Real.pi * ⟪y, ξ⟫).HasTemperateGrowth := by
    fun_prop
  simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.hasTemperateGrowth_exp_mul_I.comp hlin

private theorem hasTemperateGrowth_bump_ofReal {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (χ ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff)

private theorem hasTemperateGrowth_one_sub_bump_ofReal {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 - χ ξ : ℂ)).HasTemperateGrowth := by
  have hsub : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 1 - χ ξ).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const 1).sub (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff)
  simpa only [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_one] using
    Complex.hasTemperateGrowth_ofReal.comp hsub

private noncomputable def modulatedDilatedSchwartz {n : ℕ} (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (2 * Real.pi * ⟪y, ξ⟫ * Complex.I))
    (dilatedSchwartz s hσ)

@[simp]
private theorem modulatedDilatedSchwartz_apply {n : ℕ} (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (y : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin n)) :
    modulatedDilatedSchwartz s y hσ ξ =
      Complex.exp (2 * Real.pi * ⟪y, ξ⟫ * Complex.I) * s (σ • ξ) := by
  simp [modulatedDilatedSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_phase y)]

private theorem modulatedDilatedSchwartz_zero {n : ℕ} (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {σ : ℝ} (hσ : 0 < σ) : modulatedDilatedSchwartz s 0 hσ = dilatedSchwartz s hσ := by
  ext ξ; simp

private theorem modulatedDilatedSchwartz_fourierInv_eq {n : ℕ}
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (y : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    modulatedDilatedSchwartz (𝓕⁻ h) y hσ = 𝓕⁻ (scaledTranslatedSchwartz h y hσ) := by
  ext ξ; rw [modulatedDilatedSchwartz_apply, fourierInv_scaledTranslatedSchwartz_apply]

private theorem norm_iteratedFDeriv_one_sub_bump_le {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (j : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 - χ z : ℝ)) ξ‖ ≤
      1 + SchwartzMap.seminorm ℝ 0 j (χ.hasCompactSupport.toSchwartzMap χ.contDiff) := by
  let χS : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  have hS : 0 ≤ SchwartzMap.seminorm ℝ 0 j χS := apply_nonneg _ _
  rcases eq_or_ne j 0 with rfl | hj
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr χ.le_one)]
    linarith [sub_le_self 1 (χ.nonneg' ξ)]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 - χ z : ℝ)) =
        -(fun z ↦ χ z - 1) := funext fun z ↦ (neg_sub _ _).symm
    rw [heq, iteratedFDeriv_neg_apply, norm_neg, iteratedFDeriv_succ_eq_comp_right]
    simp only [fderiv_sub_const]
    rw [← iteratedFDeriv_succ_eq_comp_right]
    have hbound := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χS (i + 1) ξ
    have hfn : (χS : EuclideanSpace ℝ (Fin n) → ℝ) = ⇑χ := by ext z; simp [χS]
    rw [hfn] at hbound
    linarith

private theorem norm_iteratedFDeriv_phase_le {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 ≤ R) (hy : ‖y‖ ≤ R) (j : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j
      (fun z : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (2 * Real.pi * ⟪y, z⟫ * Complex.I)) ξ‖ ≤
      (2 * Real.pi * R) ^ j := by
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
    ((2 * Real.pi * Complex.I) • ContinuousLinearMap.id ℝ ℂ).comp
      (Complex.ofRealCLM.comp (innerSL ℝ y))
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (2 * Real.pi * ⟪y, z⟫ * Complex.I)) = fun z ↦ Complex.exp (ℓ z) := by
    ext z
    simp only [ℓ, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1; ring
  have hnorm_exp : ‖Complex.exp (ℓ ξ)‖ = 1 := by
    have harg : ℓ ξ = ((2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I := by
      simp only [ℓ, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_ℓ : ‖ℓ‖ ≤ 2 * Real.pi * R := by
    refine ContinuousLinearMap.opNorm_le_bound ℓ (by positivity) fun z ↦ ?_
    simp only [ℓ, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs]
    calc
      2 * Real.pi * |⟪y, z⟫| ≤ 2 * Real.pi * (‖y‖ * ‖z‖) := by
        gcongr; exact abs_real_inner_le_norm y z
      _ ≤ 2 * Real.pi * (R * ‖z‖) := by gcongr
      _ = 2 * Real.pi * R * ‖z‖ := by ring
  rw [hfun]
  calc
    ‖iteratedFDeriv ℝ j (fun z ↦ Complex.exp (ℓ z)) ξ‖
        ≤ ‖Complex.exp (ℓ ξ)‖ * ‖ℓ‖ ^ j := ℓ.norm_iteratedFDeriv_cexp_comp_le j ξ
    _ = ‖ℓ‖ ^ j := by rw [hnorm_exp, one_mul]
    _ ≤ (2 * Real.pi * R) ^ j := pow_le_pow_left₀ (norm_nonneg ℓ) hnorm_ℓ j

private theorem pow_mul_norm_iteratedFDeriv_dilatedSchwartz_le {n : ℕ}
    (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ1 : 1 ≤ σ)
    (k q d : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : r ≤ ‖ξ‖) :
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ q (fun z : EuclideanSpace ℝ (Fin n) ↦ s (σ • z)) ξ‖ ≤
      (SchwartzMap.seminorm ℂ (k + q + d) q s / r ^ (q + d)) / σ ^ d := by
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 σ hσ.ne')
  have he_norm : ‖(e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ σ :=
    ContinuousLinearMap.opNorm_le_bound _ hσ.le fun z ↦ by simp [e, norm_smul, abs_of_pos hσ]
  have hcomp : ‖iteratedFDeriv ℝ q (fun z ↦ s (σ • z)) ξ‖ ≤
      σ ^ q * ‖iteratedFDeriv ℝ q s (σ • ξ)‖ :=
    (e.norm_iteratedFDeriv_comp_right_le s ξ q).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he_norm q) (norm_nonneg _))
  rw [div_div, le_div_iff₀ (mul_pos (pow_pos hr (q + d)) (pow_pos hσ d))]
  have hσk : 1 ≤ σ ^ k := one_le_pow₀ hσ1
  have hrξ : r ^ (q + d) ≤ ‖ξ‖ ^ (q + d) := pow_le_pow_left₀ hr.le hξ (q + d)
  calc
    ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ q (fun z ↦ s (σ • z)) ξ‖ * (r ^ (q + d) * σ ^ d)
        ≤ 1 * (‖ξ‖ ^ k * (σ ^ q * ‖iteratedFDeriv ℝ q s (σ • ξ)‖)) *
            (r ^ (q + d) * σ ^ d) := by rw [one_mul]; gcongr
    _ ≤ σ ^ k * (‖ξ‖ ^ k * (σ ^ q * ‖iteratedFDeriv ℝ q s (σ • ξ)‖)) *
          (‖ξ‖ ^ (q + d) * σ ^ d) := by gcongr
    _ = (σ * ‖ξ‖) ^ (k + q + d) * ‖iteratedFDeriv ℝ q s (σ • ξ)‖ := by
          simp only [mul_pow, pow_add]; ring
    _ = ‖σ • ξ‖ ^ (k + q + d) * ‖iteratedFDeriv ℝ q s (σ • ξ)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    _ ≤ SchwartzMap.seminorm ℂ (k + q + d) q s :=
          SchwartzMap.le_seminorm ℂ (k + q + d) q s (σ • ξ)

private theorem exists_seminorm_highPass_modulatedDilatedSchwartz_le {n : ℕ}
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {R : ℝ} (hR : 0 ≤ R) (k m d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {y : EuclideanSpace ℝ (Fin n)}, ‖y‖ ≤ R →
      ∀ {σ : ℝ} (hσ : 0 < σ), 1 ≤ σ →
        SchwartzMap.seminorm ℂ k m
          (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (1 - χ ξ : ℂ))
            (modulatedDilatedSchwartz s y hσ)) ≤ M / σ ^ d := by
  let χS : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := χ.hasCompactSupport.toSchwartzMap χ.contDiff
  let A : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
      (1 + SchwartzMap.seminorm ℝ 0 j χS) * (2 * Real.pi * R) ^ (i - j)
  let M : ℝ :=
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i *
      (SchwartzMap.seminorm ℂ (k + (m - i) + d) (m - i) s / χ.rIn ^ ((m - i) + d))
  have hA_nonneg : ∀ i, 0 ≤ A i := fun i ↦
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg zero_le_one (apply_nonneg _ _))) (by positivity)
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA_nonneg i))
        (div_nonneg (apply_nonneg _ _) (pow_nonneg χ.rIn_pos.le _))
  refine ⟨M, hM_nonneg, fun {y} hy {σ} hσ hσ1 ↦ ?_⟩
  set α : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ ↦ (1 - χ ξ : ℝ) • Complex.exp (2 * Real.pi * ⟪y, ξ⟫ * Complex.I)
  have hcoe : (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (1 - χ ξ : ℂ))
      (modulatedDilatedSchwartz s y hσ) : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun ξ ↦ α ξ • s (σ • ξ) := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_one_sub_bump_ofReal χ),
      modulatedDilatedSchwartz_apply]
    simp [α, Complex.real_smul, mul_assoc]
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (div_nonneg hM_nonneg (pow_nonneg hσ.le d))
    fun ξ ↦ ?_
  rw [hcoe]
  rcases lt_or_ge ‖ξ‖ χ.rIn with hξ | hξ
  · have hzero : (fun z : EuclideanSpace ℝ (Fin n) ↦ α z • s (σ • z)) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.mpr hξ)] with z hz
      simp [α, hz]
    rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply,
      norm_zero, mul_zero]
    exact div_nonneg hM_nonneg (pow_nonneg hσ.le d)
  · have hα_smooth : ContDiff ℝ ∞ α :=
      (contDiff_const.sub χ.contDiff).smul (hasTemperateGrowth_phase y).1
    have hs_smooth : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ s (σ • z)) :=
      (s.smooth ⊤).comp (contDiff_const_smul σ)
    have hα_bound : ∀ i, ‖iteratedFDeriv ℝ i α ξ‖ ≤ A i := fun i ↦
      (norm_iteratedFDeriv_smul_le (contDiff_const.sub χ.contDiff)
        (hasTemperateGrowth_phase y).1 ξ (mod_cast le_top)).trans <|
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_one_sub_bump_le χ j ξ)
            (Nat.cast_nonneg _)) (norm_iteratedFDeriv_phase_le hR hy (i - j) ξ)
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (add_nonneg zero_le_one (apply_nonneg _ _)))
    have hleib := norm_iteratedFDeriv_smul_le hα_smooth hs_smooth ξ (n := m) (mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg ξ) k)).trans ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdil := pow_mul_norm_iteratedFDeriv_dilatedSchwartz_le s χ.rIn_pos hσ1 k (m - i) d hξ
    calc
      ‖ξ‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i α ξ‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun z ↦ s (σ • z)) ξ‖)
          = (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i α ξ‖ *
              (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (m - i) (fun z ↦ s (σ • z)) ξ‖) := by ring
      _ ≤ (m.choose i : ℝ) * A i *
            ((SchwartzMap.seminorm ℂ (k + (m - i) + d) (m - i) s /
              χ.rIn ^ ((m - i) + d)) / σ ^ d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hα_bound i) (Nat.cast_nonneg _)) hdil
            (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hA_nonneg i))
      _ = (m.choose i : ℝ) * A i *
            (SchwartzMap.seminorm ℂ (k + (m - i) + d) (m - i) s /
              χ.rIn ^ ((m - i) + d)) / σ ^ d := by ring

private theorem exists_norm_temperedDistribution_apply_le_sum {n : ℕ}
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ (S : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c ∧
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖u φ‖ ≤ c * ∑ p ∈ S, SchwartzMap.seminorm ℂ p.1 p.2 φ := by
  let q : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (normSeminorm ℂ ℂ).comp (PointwiseConvergenceCLM.coeLM ℂ _ ℂ u)
  obtain ⟨S, c, -, hc⟩ :=
    Seminorm.bound_sum_of_continuous
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin n)) ℂ) q
      (continuous_norm.comp u.continuous)
  refine ⟨S, c, c.2, fun φ ↦ (hc φ).trans_eq ?_⟩
  simp [schwartzSeminormFamily, NNReal.smul_def]

/-- Quantitative `O(σ⁻ᵈ)` decay uniformly on any bounded set `K ⊆ EuclideanSpace ℝ (Fin n)` for
an arbitrary integral-defined tempered distribution `T_g ∈ 𝓢'` whose Fourier transform vanishes
on `Metric.ball 0 ε`. -/
theorem exists_norm_integral_scaledTranslatedSchwartz_le_div_pow_of_bounded {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hgT : DefinesTemperedDistribution g T) {ε : ℝ} (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Bornology.IsBounded K) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {σ : ℝ}, 1 ≤ σ → ∀ y ∈ K,
      ‖∫ x, (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y)))‖ ≤ B / σ ^ d := by
  obtain ⟨R₀, hR₀⟩ := hK.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max 0 R₀
  have hR_nonneg : 0 ≤ R := le_max_left _ _
  have hyR : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy ↦
    (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_right _ _)
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
  obtain ⟨S, c, hc, hTbound⟩ :=
    exists_norm_temperedDistribution_apply_le_sum (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
  set s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ h
  choose M hM_nonneg hM_bound using fun p : ℕ × ℕ ↦
    exists_seminorm_highPass_modulatedDilatedSchwartz_le χ s hR_nonneg p.1 p.2 d
  refine ⟨c * ∑ p ∈ S, M p, mul_nonneg hc (Finset.sum_nonneg fun p _ ↦ hM_nonneg p),
    fun {σ} hσ1 y hyK ↦ ?_⟩
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  set ψ := modulatedDilatedSchwartz s y hσ
  set ψ₁ := SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (χ ξ : ℂ)) ψ
  set ψ₂ := SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (1 - χ ξ : ℂ)) ψ
  have hdecomp : 𝓕⁻ (scaledTranslatedSchwartz h y hσ) = ψ₁ + ψ₂ := by
    rw [← modulatedDilatedSchwartz_fourierInv_eq]; ext ξ
    simp only [ψ₁, ψ₂, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bump_ofReal χ),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_one_sub_bump_ofReal χ), smul_eq_mul]
    ring
  have hψ₁_supp : tsupport (ψ₁ : EuclideanSpace ℝ (Fin n) → ℂ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
    refine ((SchwartzMap.tsupport_smulLeftCLM_subset _ ψ).trans inter_subset_right).trans ?_
    refine (tsupport_comp_subset Complex.ofReal_zero (⇑χ)).trans ?_
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change 2 * ε / 3 < ε; linarith)
  have hint : ∫ x, (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y))) =
      (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ψ₂ := by
    have heq : (fun x ↦ (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y)))) =
        fun x ↦ (g x : ℂ) * scaledTranslatedSchwartz h y hσ x :=
      funext fun x ↦ by rw [scaledTranslatedSchwartz_apply]
    rw [heq, ← hgT.apply_eq (scaledTranslatedSchwartz h y hσ),
      apply_scaledTranslatedSchwartz_eq_fourier_apply, hdecomp, map_add, hvan ψ₁ hψ₁_supp,
      zero_add]
  rw [hint]
  calc
    ‖(𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ψ₂‖
        ≤ c * ∑ p ∈ S, SchwartzMap.seminorm ℂ p.1 p.2 ψ₂ := hTbound ψ₂
    _ ≤ c * ∑ p ∈ S, M p / σ ^ d := by
          gcongr with p; exact hM_bound p (hyR y hyK) hσ hσ1
    _ = (c * ∑ p ∈ S, M p) / σ ^ d := by rw [← Finset.sum_div, mul_div_assoc]

private theorem lt_of_le_div_sigma {B δ σ x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hσ₀ : max 1 (B / δ) < σ) (hx : x ≤ B / σ ^ 1) : x < δ := by
  have hBδ : B / δ < σ := (le_max_right 1 (B / δ)).trans_lt hσ₀
  refine hx.trans_lt ?_
  rw [pow_one, div_lt_iff₀ hσ]
  rwa [div_lt_iff₀ hδ, mul_comm] at hBδ

/-- **Bounded-`y` uniform convergence of scaled-translated Schwartz pairings.** For any integral
tempered distribution `T_g ∈ 𝓢'` whose distributional Fourier transform vanishes on
`Metric.ball 0 ε` (`ε > 0`), any Schwartz function `h`, and any bounded set `K`, the integral
`∫ x, g(x) σ⁻ⁿ h(σ⁻¹ (x - y))` converges to `0` as `σ → ∞` uniformly for `y ∈ K`. -/
theorem tendstoUniformlyOn_integral_scaledTranslatedSchwartz_of_bounded {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hgT : DefinesTemperedDistribution g T) {ε : ℝ} (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Bornology.IsBounded K) :
    ∀ δ > 0, ∃ σ₀ > 0, ∀ σ : ℝ, 0 < σ → σ₀ < σ → ∀ y ∈ K,
      ‖∫ x, (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y)))‖ < δ := by
  obtain ⟨B, _, hbound⟩ :=
    exists_norm_integral_scaledTranslatedSchwartz_le_div_pow_of_bounded hgT hε hvan h hK 1
  exact fun δ hδ ↦ ⟨max 1 (B / δ), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun σ hσ hσ₀ y hK' ↦
      lt_of_le_div_sigma hδ hσ hσ₀ (hbound ((le_max_left _ _).trans hσ₀.le) y hK')⟩

/-- Pointwise specialization at any center `y`: for `T_g ∈ 𝓢'` with `𝓕 T_g` vanishing on
`Metric.ball 0 ε`, `∫ x, g(x) σ⁻ⁿ h(σ⁻¹ (x - y)) → 0` as `σ → ∞`. -/
theorem tendsto_integral_scaledTranslatedSchwartz_atTop {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (hgT : DefinesTemperedDistribution g T) {ε : ℝ} (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun σ : ℝ ↦ ∫ x, (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y))))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨σ₀, hσ₀, hbound⟩ :=
    tendstoUniformlyOn_integral_scaledTranslatedSchwartz_of_bounded hgT hε hvan h
      (Bornology.isBounded_singleton (x := y)) δ hδ
  refine ⟨σ₀ + 1, fun σ hσ ↦ ?_⟩
  have hσ_gt : σ₀ < σ := by linarith
  simpa only [dist_zero_right] using hbound σ (hσ₀.trans hσ_gt) hσ_gt y (mem_singleton y)

private theorem apply_compSubConstCLM_fourier_eq_zero_of_vanishingOn {n : ℕ}
    (T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) {ε : ℝ}
    (hvan : Distribution.IsVanishingOn (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (u₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hu₁ : tsupport (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε) (y : EuclideanSpace ℝ (Fin n)) :
    T ((𝓕 u₁).compSubConstCLM ℂ y) = 0 := by
  have hinvT : 𝓕⁻ (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = T :=
    FourierTransform.fourierInv_fourier_eq T
  conv_lhs => rw [← hinvT]
  change (𝓕 T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (𝓕⁻ ((𝓕 u₁).compSubConstCLM ℂ y)) = 0
  set w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ ((𝓕 u₁).compSubConstCLM ℂ y)
  refine hvan w ?_
  have hcoe_inv : (w : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun ξ ↦ (Real.fourierChar ⟪y, ξ⟫ : ℂ) * u₁ ξ := by
    ext ξ; simp only [w, SchwartzMap.fourierInv_coe]
    change 𝓕⁻ (fun x ↦ ((𝓕 u₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ) (x - y)) ξ = _
    rw [fourierInv_sub_right, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq, Circle.smul_def, smul_eq_mul]
  have hsupp : Function.support (w : EuclideanSpace ℝ (Fin n) → ℂ) =
      Function.support (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) := by
    rw [hcoe_inv]; ext ξ; simp [Circle.coe_ne_zero]
  simpa only [tsupport, hsupp] using hu₁

/-- **Global-in-`y` quantitative `O(σ⁻ᵈ)` decay under `HasUniformTemperedL1Growth`.** If `g`
satisfies `HasUniformTemperedL1Growth` and the distributional Fourier transform of `T_g` vanishes
on `Metric.ball 0 ε` (`ε > 0`), then for every `h ∈ 𝓢` and every `d : ℕ`, there exists `B ≥ 0`
such that `‖∫ x, g(x) σ⁻ⁿ h(σ⁻¹ (x - y))‖ ≤ B / σ ^ d` for all `σ ≥ 1` and ALL `y ∈ ℝⁿ`. -/
theorem exists_norm_integral_scaledTranslatedSchwartz_le_div_pow {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasUniformTemperedL1Growth g) {ε : ℝ} (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hg.hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {σ : ℝ}, 1 ≤ σ → ∀ y : EuclideanSpace ℝ (Fin n),
      ‖∫ x, (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y)))‖ ≤ B / σ ^ d := by
  rcases hg.2 with ⟨N, C, hC, huni⟩
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
  set s : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ h
  choose S_F c_F hc_F hF_bound using fun j : ℕ ↦
    SchwartzMap.exists_seminorm_fourier_le_sum_seminorm (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) j
  choose M hM_nonneg hM_bound using fun p : ℕ × ℕ ↦
    exists_seminorm_highPass_modulatedDilatedSchwartz_le χ s le_rfl p.1 p.2 d
  let B : ℝ := C * ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (c_F j * ∑ p ∈ S_F j, M p)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg hC (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hc_F j) (Finset.sum_nonneg fun p _ ↦ hM_nonneg p)))
  refine ⟨B, hB_nonneg, fun {σ} hσ1 y ↦ ?_⟩
  have hσ : 0 < σ := zero_lt_one.trans_le hσ1
  set u₁ := SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (χ ξ : ℂ)) (modulatedDilatedSchwartz s 0 hσ)
  set u₂ := SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (1 - χ ξ : ℂ)) (modulatedDilatedSchwartz s 0 hσ)
  have hu_sum : u₁ + u₂ = dilatedSchwartz s hσ := by
    ext ξ; simp only [u₁, u₂, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_bump_ofReal χ),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_one_sub_bump_ofReal χ),
      modulatedDilatedSchwartz_zero, smul_eq_mul]; ring
  have hF_dil : 𝓕 (dilatedSchwartz s hσ) =
      ((σ ^ n)⁻¹ : ℝ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 σ⁻¹ (inv_ne_zero hσ.ne')) :
          EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) h := by
    ext z; rw [SchwartzMap.fourier_coe]
    change 𝓕 (fun ξ : EuclideanSpace ℝ (Fin n) ↦ s (σ • ξ)) z = ((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • z)
    rw [TauCeti.fourier_comp_smul (s : EuclideanSpace ℝ (Fin n) → ℂ) σ z,
      finrank_euclideanSpace_fin, abs_of_pos (pow_pos hσ n), ← SchwartzMap.fourier_coe]
    have hFs : 𝓕 s = h := FourierTransform.fourier_fourierInv_eq h; rw [hFs]
  have hphys_decomp : scaledTranslatedSchwartz h y hσ =
      (𝓕 u₁).compSubConstCLM ℂ y + (𝓕 u₂).compSubConstCLM ℂ y := by
    ext x; rw [scaledTranslatedSchwartz_apply, add_apply, SchwartzMap.compSubConstCLM_apply,
      SchwartzMap.compSubConstCLM_apply, ← add_apply, ← FourierTransform.fourier_add, hu_sum,
      hF_dil]; simp
  have hu₁_supp : tsupport (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
    refine ((SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans inter_subset_right).trans
      ((tsupport_comp_subset Complex.ofReal_zero (⇑χ)).trans ?_)
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by change 2 * ε / 3 < ε; linarith)
  have hu₁_van := apply_compSubConstCLM_fourier_eq_zero_of_vanishingOn _ hvan u₁ hu₁_supp y
  have hint : ∫ x, (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y))) =
      ∫ x, (g x : ℂ) * (𝓕 u₂) (x - y) := by
    have heq : (fun x ↦ (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y)))) =
        fun x ↦ (g x : ℂ) * scaledTranslatedSchwartz h y hσ x :=
      funext fun x ↦ by rw [scaledTranslatedSchwartz_apply]
    rw [heq, ← temperedDistributionOfTemperedL1_apply hg.hasTemperedL1Growth, hphys_decomp,
      map_add, hu₁_van, zero_add, temperedDistributionOfTemperedL1_apply]; rfl
  rw [hint]
  let K₂ : ℝ := ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (𝓕 u₂)
  have hK₂_nonneg : 0 ≤ K₂ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  have hpt_u₂ : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖(𝓕 u₂) z‖ ≤ K₂ * (1 + ‖z‖) ^ (-(N : ℝ)) := fun z ↦ by
    have h1z : 0 < 1 + ‖z‖ := by positivity
    rw [Real.rpow_neg h1z.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos h1z N), mul_comm]
    calc (1 + ‖z‖) ^ N * ‖(𝓕 u₂) z‖
        = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (‖z‖ ^ j * ‖(𝓕 u₂) z‖) := by
            rw [add_comm 1 ‖z‖, add_pow, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ K₂ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (SchwartzMap.norm_pow_mul_le_seminorm ℂ (𝓕 u₂) j z) (Nat.cast_nonneg _)
  have hint_norm : Integrable (fun x ↦ ‖(g x : ℂ) * (𝓕 u₂) (x - y)‖) volume :=
    ((definesTemperedDistribution_temperedDistributionOfTemperedL1
      hg.hasTemperedL1Growth).integrable ((𝓕 u₂).compSubConstCLM ℂ y)).norm
  have hK₂_le : K₂ ≤ (∑ j ∈ Finset.range (N + 1),
      (N.choose j : ℝ) * (c_F j * ∑ p ∈ S_F j, M p)) / σ ^ d := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have h2 : c_F j * ∑ p ∈ S_F j, SchwartzMap.seminorm ℂ p.1 p.2 u₂ ≤
        (c_F j * ∑ p ∈ S_F j, M p) / σ ^ d := by
      rw [mul_div_assoc, Finset.sum_div]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ ↦ hM_bound p (by simp) hσ hσ1) (hc_F j)
    calc (N.choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (𝓕 u₂)
        ≤ (N.choose j : ℝ) * ((c_F j * ∑ p ∈ S_F j, M p) / σ ^ d) :=
          mul_le_mul_of_nonneg_left ((hF_bound j u₂).trans h2) (Nat.cast_nonneg _)
      _ = (N.choose j : ℝ) * (c_F j * ∑ p ∈ S_F j, M p) / σ ^ d := by ring
  calc ‖∫ x, (g x : ℂ) * (𝓕 u₂) (x - y)‖
      ≤ ∫ x, ‖(g x : ℂ) * (𝓕 u₂) (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, K₂ * (|g x| * (1 + ‖x - y‖) ^ (-(N : ℝ))) := by
        refine integral_mono hint_norm ((huni y).1.const_mul K₂) fun x ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hpt_u₂ (x - y)) (abs_nonneg _)).trans_eq (by ring)
    _ = K₂ * ∫ x, |g x| * (1 + ‖x - y‖) ^ (-(N : ℝ)) := integral_const_mul K₂ _
    _ ≤ C * K₂ := (mul_le_mul_of_nonneg_left (huni y).2 hK₂_nonneg).trans_eq (mul_comm _ _)
    _ ≤ B / σ ^ d := (mul_le_mul_of_nonneg_left hK₂_le hC).trans_eq (mul_div_assoc _ _ _).symm

/-- **Global-in-`y` uniform convergence to `0` under `HasUniformTemperedL1Growth`.** -/
theorem forall_y_norm_integral_scaledTranslatedSchwartz_lt {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasUniformTemperedL1Growth g) {ε : ℝ} (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hg.hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∀ δ > 0, ∃ σ₀ > 0, ∀ σ : ℝ, 0 < σ → σ₀ < σ → ∀ y : EuclideanSpace ℝ (Fin n),
      ‖∫ x, (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • h (σ⁻¹ • (x - y)))‖ < δ := by
  obtain ⟨B, _, hbound⟩ := exists_norm_integral_scaledTranslatedSchwartz_le_div_pow hg hε hvan h 1
  exact fun δ hδ ↦ ⟨max 1 (B / δ), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun σ hσ hσ₀ y ↦ lt_of_le_div_sigma hδ hσ hσ₀ (hbound ((le_max_left _ _).trans hσ₀.le) y)⟩

/-- Real-valued quantitative `O(σ⁻ᵈ)` corollary for `k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)`. -/
theorem exists_abs_integral_scaledTranslatedSchwartz_real_le_div_pow {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasUniformTemperedL1Growth g) {ε : ℝ} (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hg.hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {σ : ℝ}, 1 ≤ σ → ∀ y : EuclideanSpace ℝ (Fin n),
      |∫ x, g x * ((σ ^ n)⁻¹ * k (σ⁻¹ • (x - y)))| ≤ B / σ ^ d := by
  obtain ⟨B, hB, hbound⟩ :=
    exists_norm_integral_scaledTranslatedSchwartz_le_div_pow hg hε hvan (ofRealSchwartz k) d
  refine ⟨B, hB, fun {σ} hσ1 y ↦ ?_⟩
  have heq : (fun x ↦ (g x : ℂ) * (((σ ^ n)⁻¹ : ℝ) • ofRealSchwartz k (σ⁻¹ • (x - y)))) =
      fun x ↦ ((g x * ((σ ^ n)⁻¹ * k (σ⁻¹ • (x - y))) : ℝ) : ℂ) := by
    ext x; simp [Complex.real_smul]
  simpa only [heq, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs] using hbound hσ1 y

/-- Real-valued global-in-`y` uniform convergence corollary for
`k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)`. -/
theorem forall_y_abs_integral_scaledTranslatedSchwartz_real_lt {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasUniformTemperedL1Growth g) {ε : ℝ} (hε : 0 < ε)
    (hvan : Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hg.hasTemperedL1Growth) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε))
    (k : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    ∀ δ > 0, ∃ σ₀ > 0, ∀ σ : ℝ, 0 < σ → σ₀ < σ → ∀ y : EuclideanSpace ℝ (Fin n),
      |∫ x, g x * ((σ ^ n)⁻¹ * k (σ⁻¹ • (x - y)))| < δ := by
  obtain ⟨B, _, hbound⟩ :=
    exists_abs_integral_scaledTranslatedSchwartz_real_le_div_pow hg hε hvan k 1
  exact fun δ hδ ↦ ⟨max 1 (B / δ), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun σ hσ hσ₀ y ↦ lt_of_le_div_sigma hδ hσ hσ₀ (hbound ((le_max_left _ _).trans hσ₀.le) y)⟩

end FourierFilteringDecay

/-! ### Unbounded-Amplitude Cosine Disturbance `x ↦ (x 0) * Real.cos (x 0)` on `ℝ¹` -/

section MulCosDisturbance

/-- Smooth polynomially bounded disturbance `x ↦ (x 0) * Real.cos (x 0)` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def mulCosDisturbance (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 * Real.cos (x 0)

/-- Explicit unfolding of `mulCosDisturbance`. -/
theorem mulCosDisturbance_def (x : EuclideanSpace ℝ (Fin 1)) :
    mulCosDisturbance x = x 0 * Real.cos (x 0) := by rfl

/-- Pointwise evaluation of `mulCosDisturbance`. -/
@[simp, grind =]
theorem mulCosDisturbance_apply (x : EuclideanSpace ℝ (Fin 1)) :
    mulCosDisturbance x = x 0 * Real.cos (x 0) := by rfl

/-- `mulCosDisturbance` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_mulCosDisturbance : ContDiff ℝ ⊤ mulCosDisturbance := by
  have hproj : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact hproj.mul (Real.contDiff_cos.comp hproj)

/-- `mulCosDisturbance` is Lebesgue-a.e. strongly measurable. -/
theorem aestronglyMeasurable_mulCosDisturbance :
    AEStronglyMeasurable mulCosDisturbance volume :=
  contDiff_mulCosDisturbance.continuous.aestronglyMeasurable

/-- `mulCosDisturbance` satisfies the linear polynomial bound `|g x| ≤ 1 * (1 + ‖x‖) ^ 1`. -/
theorem hasPolyBound_mulCosDisturbance : HasPolyBound mulCosDisturbance := by
  refine ⟨1, 1, zero_le_one, fun x ↦ ?_⟩
  rw [mulCosDisturbance_apply, abs_mul, one_mul, pow_one]
  have hcoord : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 1)
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x 0)) (abs_nonneg _)).trans
    ((mul_one _).le.trans (hcoord.trans (le_add_of_nonneg_left zero_le_one)))

/-- `mulCosDisturbance` satisfies `HasTemperedL1Growth`. -/
theorem hasTemperedL1Growth_mulCosDisturbance : HasTemperedL1Growth mulCosDisturbance :=
  hasPolyBound_mulCosDisturbance.hasTemperedL1Growth aestronglyMeasurable_mulCosDisturbance

/-- `mulCosDisturbance` has integrable product with every Schwartz function. -/
theorem hasSchwartzIntegrableMul_mulCosDisturbance :
    HasSchwartzIntegrableMul mulCosDisturbance :=
  hasTemperedL1Growth_mulCosDisturbance.hasSchwartzIntegrableMul

/-- Explicit distributional Fourier transform of `mulCosDisturbance`:
`(𝓕 T_g) φ = (4πi)⁻¹ * ((∂_{e₀} φ)((2π)⁻¹ e₀) + (∂_{e₀} φ)(-(2π)⁻¹ e₀))`. -/
theorem fourier_mulCosDisturbance_apply (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    (𝓕 (temperedDistributionOfTemperedL1 hasTemperedL1Growth_mulCosDisturbance) :
        𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) φ =
      (4 * Real.pi * Complex.I)⁻¹ *
        ((∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} φ)
            ((2 * Real.pi)⁻¹ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
          (∂_{EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} φ)
            (-((2 * Real.pi)⁻¹ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))) := by
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set ξ₀ : EuclideanSpace ℝ (Fin 1) := (2 * Real.pi)⁻¹ • e₀
  set ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := ∂_{e₀} φ
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪x, e₀⟫ = x 0 := fun x ↦ by
    rw [PiLp.inner_apply]; simp [e₀]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
      (mulCosDisturbance x : ℂ) * 𝓕 φ x =
        (4 * Real.pi * Complex.I)⁻¹ *
          ((Real.fourierChar ⟪x, ξ₀⟫ • 𝓕 ψ x) + (Real.fourierChar ⟪x, -ξ₀⟫ • 𝓕 ψ x)) := by
    intro x
    have hderiv := SchwartzMap.fourier_lineDerivOp_apply φ e₀ x
    rw [hinner x, smul_eq_mul] at hderiv
    have hxF : (x 0 : ℂ) * 𝓕 φ x = (2 * Real.pi * Complex.I)⁻¹ * 𝓕 ψ x := by
      apply mul_left_cancel₀ h2piI
      calc
        (2 * Real.pi * Complex.I) * ((x 0 : ℂ) * 𝓕 φ x)
            = ((2 * Real.pi * Complex.I) * (x 0 : ℂ)) * 𝓕 φ x := by ring
        _ = 𝓕 ψ x := hderiv.symm
        _ = (2 * Real.pi * Complex.I) * ((2 * Real.pi * Complex.I)⁻¹ * 𝓕 ψ x) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2piI, one_mul]
    have hcos : (Real.cos (x 0) : ℂ) =
        ((Real.fourierChar ⟪x, ξ₀⟫ : ℂ) + (Real.fourierChar ⟪x, -ξ₀⟫ : ℂ)) / 2 := by
      have hexp1 : Complex.exp ((x 0 : ℂ) * Complex.I) = (Real.fourierChar ⟪x, ξ₀⟫ : ℂ) := by
        simpa only [hinner x] using TauCeti.exp_inner_mul_I_eq_fourierChar x e₀
      have hexp2 : Complex.exp (-(x 0 : ℂ) * Complex.I) = (Real.fourierChar ⟪x, -ξ₀⟫ : ℂ) := by
        have hneg : ⟪x, -e₀⟫ = -x 0 := by rw [inner_neg_right, hinner x]
        simpa only [hneg, Complex.ofReal_neg, smul_neg] using
          TauCeti.exp_inner_mul_I_eq_fourierChar x (-e₀)
      rw [Complex.ofReal_cos, Complex.cos, hexp1, hexp2]
    rw [mulCosDisturbance_apply, Complex.ofReal_mul, mul_comm (x 0 : ℂ), mul_assoc, hxF, hcos,
      Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  have hint_char : ∀ w : EuclideanSpace ℝ (Fin 1),
      Integrable (fun x ↦ Real.fourierChar ⟪x, w⟫ • 𝓕 ψ x) volume := fun w ↦
    (𝓕 ψ).integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (𝓕 ψ).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp [Circle.norm_smul])
  have hinv_char : ∀ w : EuclideanSpace ℝ (Fin 1),
      (∫ x, Real.fourierChar ⟪x, w⟫ • 𝓕 ψ x) = ψ w := fun w ↦ by
    rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [TemperedDistribution.fourier_apply, temperedDistributionOfTemperedL1_apply,
    integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    integral_add (hint_char ξ₀) (hint_char (-ξ₀)), hinv_char ξ₀, hinv_char (-ξ₀)]

/-- The distributional Fourier transform of `mulCosDisturbance` vanishes on
`Metric.ball 0 ((2 * Real.pi)⁻¹)`. -/
theorem isVanishingOn_fourier_mulCosDisturbance_ball_two_pi_inv :
    Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hasTemperedL1Growth_mulCosDisturbance) :
        𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (2 * Real.pi)⁻¹) := by
  intro φ hφ
  rw [fourier_mulCosDisturbance_apply]
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set ξ₀ : EuclideanSpace ℝ (Fin 1) := (2 * Real.pi)⁻¹ • e₀
  set dφ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := ∂_{e₀} φ
  have hnorm_ξ₀ : ‖ξ₀‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos))]
  have hsupp_deriv : tsupport (dφ : EuclideanSpace ℝ (Fin 1) → ℂ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (2 * Real.pi)⁻¹ :=
    (SchwartzMap.tsupport_lineDerivOp_subset e₀ φ).trans hφ
  have hnot_pos : ξ₀ ∉ tsupport (dφ : EuclideanSpace ℝ (Fin 1) → ℂ) := fun hmem ↦
    lt_irrefl _ (hnorm_ξ₀ ▸ mem_ball_zero_iff.mp (hsupp_deriv hmem))
  have hnot_neg : -ξ₀ ∉ tsupport (dφ : EuclideanSpace ℝ (Fin 1) → ℂ) := fun hmem ↦ by
    have hlt := mem_ball_zero_iff.mp (hsupp_deriv hmem)
    rw [norm_neg, hnorm_ξ₀] at hlt
    exact lt_irrefl _ hlt
  change (4 * Real.pi * Complex.I)⁻¹ * (dφ ξ₀ + dφ (-ξ₀)) = 0
  rw [image_eq_zero_of_notMem_tsupport hnot_pos, image_eq_zero_of_notMem_tsupport hnot_neg,
    add_zero, mul_zero]

/-- The distributional Fourier transform of `mulCosDisturbance` vanishes on
`Metric.ball 0 (1 / (4 * Real.pi))`. -/
theorem isVanishingOn_fourier_mulCosDisturbance :
    Distribution.IsVanishingOn
      (𝓕 (temperedDistributionOfTemperedL1 hasTemperedL1Growth_mulCosDisturbance) :
        𝓢'(EuclideanSpace ℝ (Fin 1), ℂ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / (4 * Real.pi))) := by
  refine Distribution.IsVanishingOn.mono (Metric.ball_subset_ball ?_)
    isVanishingOn_fourier_mulCosDisturbance_ball_two_pi_inv
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [one_div]
  exact inv_anti₀ (by positivity) (by linarith)

/-- On `EuclideanSpace ℝ (Fin 1)`, although `mulCosDisturbance` defines a tempered distribution
whose Fourier transform vanishes on `Metric.ball 0 (1 / (4 * Real.pi))`, for every fixed `σ > 0`
the integral against the scaled-translated Gaussian `z ↦ exp(-‖z‖²)` is unbounded in `y`; hence
the convergence as `σ → ∞` is not uniform over all `y ∈ EuclideanSpace ℝ (Fin 1)`. -/
theorem not_exists_uniform_integral_scaledTranslatedSchwartz_mulCosDisturbance :
    let g := mulCosDisturbance
    let h : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
      SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := 1) (by simp)
    ∀ {σ : ℝ}, 0 < σ → ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin 1),
      M < ‖∫ x, (g x : ℂ) * (((σ ^ 1)⁻¹ : ℝ) • h (σ⁻¹ • (x - y)))‖ := by
  intro g h σ hσ M
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set ξ₀ : EuclideanSpace ℝ (Fin 1) := (2 * Real.pi)⁻¹ • e₀
  set s : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := 𝓕⁻ h
  set φ₀ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := scaledTranslatedSchwartz h 0 hσ
  have hinner : ∀ z : EuclideanSpace ℝ (Fin 1), ⟪z, e₀⟫ = z 0 := fun z ↦ by
    rw [PiLp.inner_apply]; simp [e₀]
  have hs_ξ₀_pos : 0 < ‖s (σ • ξ₀)‖ := by
    have hval := SchwartzMap.fourierInv_gaussian
      (V := EuclideanSpace ℝ (Fin 1)) (b := 1) (by simp) (σ • ξ₀)
    simp only [s, h]
    rw [hval, finrank_euclideanSpace_fin, Nat.cast_one, div_one, norm_mul]
    have hpow_pos : 0 < ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]; positivity
    have hexp_pos : 0 < ‖Complex.exp (-Real.pi ^ 2 * (‖σ • ξ₀‖ : ℂ) ^ 2 / 1)‖ := by
      rw [Complex.norm_exp]; exact Real.exp_pos _
    exact mul_pos hpow_pos hexp_pos
  have hint_g : Integrable (fun z ↦ (g z : ℂ) * φ₀ z) volume :=
    hasSchwartzIntegrableMul_mulCosDisturbance.integrable_complex φ₀
  have hint_cos : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (Real.cos (z 0) : ℂ) * φ₀ z)
      volume := by
    have hproj : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ (Real.cos (z 0) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
    refine φ₀.integrable.norm.mono' (hproj.mul φ₀.continuous).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one (z 0))
  have hcos_int_eq : (∫ z : EuclideanSpace ℝ (Fin 1), (Real.cos (z 0) : ℂ) * φ₀ z) =
      s (σ • ξ₀) := by
    have hcos_pt : ∀ z : EuclideanSpace ℝ (Fin 1),
        (Real.cos (z 0) : ℂ) * φ₀ z =
          (2 : ℂ)⁻¹ * (Real.fourierChar ⟪z, ξ₀⟫ • φ₀ z + Real.fourierChar ⟪z, -ξ₀⟫ • φ₀ z) := by
      intro z
      have hexp1 : Complex.exp ((z 0 : ℂ) * Complex.I) = (Real.fourierChar ⟪z, ξ₀⟫ : ℂ) := by
        simpa only [hinner z] using TauCeti.exp_inner_mul_I_eq_fourierChar z e₀
      have hexp2 : Complex.exp (-(z 0 : ℂ) * Complex.I) = (Real.fourierChar ⟪z, -ξ₀⟫ : ℂ) := by
        have hneg : ⟪z, -e₀⟫ = -z 0 := by rw [inner_neg_right, hinner z]
        simpa only [hneg, Complex.ofReal_neg, smul_neg] using
          TauCeti.exp_inner_mul_I_eq_fourierChar z (-e₀)
      rw [Complex.ofReal_cos, Complex.cos, hexp1, hexp2, Circle.smul_def, Circle.smul_def,
        smul_eq_mul, smul_eq_mul]
      ring
    have hint_ch : ∀ w : EuclideanSpace ℝ (Fin 1),
        Integrable (fun z ↦ Real.fourierChar ⟪z, w⟫ • φ₀ z) volume := fun w ↦
      φ₀.integrable.norm.mono'
        (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
          φ₀.continuous).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ by simp [Circle.norm_smul])
    have hinv_φ₀ : ∀ w : EuclideanSpace ℝ (Fin 1),
        (∫ z, Real.fourierChar ⟪z, w⟫ • φ₀ z) = s (σ • w) := fun w ↦ by
      rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe]
      simpa [φ₀, s] using fourierInv_scaledTranslatedSchwartz_apply h 0 hσ w
    have hs_even : s (σ • (-ξ₀)) = s (σ • ξ₀) := by
      have hval1 := SchwartzMap.fourierInv_gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := 1)
        (by simp) (σ • (-ξ₀))
      have hval2 := SchwartzMap.fourierInv_gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := 1)
        (by simp) (σ • ξ₀)
      simp only [s, h]; rw [hval1, hval2, smul_neg, norm_neg]
    rw [integral_congr_ae (Eventually.of_forall hcos_pt), integral_const_mul,
      integral_add (hint_ch ξ₀) (hint_ch (-ξ₀)), hinv_φ₀ ξ₀, hinv_φ₀ (-ξ₀), hs_even]
    ring
  let C₀ : ℂ := ∫ z, (g z : ℂ) * φ₀ z
  have hval_k : ∀ k : ℕ,
      (∫ x, (g x : ℂ) * (((σ ^ 1)⁻¹ : ℝ) • h (σ⁻¹ • (x - (2 * Real.pi * (k : ℝ)) • e₀)))) =
        (2 * Real.pi * (k : ℝ) : ℂ) * s (σ • ξ₀) + C₀ := by
    intro k
    set yk : EuclideanSpace ℝ (Fin 1) := (2 * Real.pi * (k : ℝ)) • e₀
    rw [← integral_add_right_eq_self
      (fun x ↦ (g x : ℂ) * (((σ ^ 1)⁻¹ : ℝ) • h (σ⁻¹ • (x - yk)))) yk]
    have hpt : ∀ z : EuclideanSpace ℝ (Fin 1),
        (g (z + yk) : ℂ) * (((σ ^ 1)⁻¹ : ℝ) • h (σ⁻¹ • (z + yk - yk))) =
          (2 * Real.pi * (k : ℝ) : ℂ) * ((Real.cos (z 0) : ℂ) * φ₀ z) + (g z : ℂ) * φ₀ z := by
      intro z
      have hyk0 : (z + yk) 0 = z 0 + (k : ℝ) * (2 * Real.pi) := by
        simp [yk, e₀]; ring
      have hcos_per : Real.cos ((z + yk) 0) = Real.cos (z 0) := by
        rw [hyk0, Real.cos_add_nat_mul_two_pi]
      have hφ₀_z : (((σ ^ 1)⁻¹ : ℝ) • h (σ⁻¹ • z)) = φ₀ z := by
        simp [φ₀]
      rw [add_sub_cancel_right, hφ₀_z]
      simp only [g, mulCosDisturbance_apply]
      rw [hcos_per, hyk0]
      push_cast; ring
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_add (hint_cos.const_mul _) hint_g, integral_const_mul, hcos_int_eq]
  have hden : 0 < 2 * Real.pi * ‖s (σ • ξ₀)‖ := mul_pos (mul_pos two_pos Real.pi_pos) hs_ξ₀_pos
  let k : ℕ := ⌈(max 0 M + ‖C₀‖ + 1) / (2 * Real.pi * ‖s (σ • ξ₀)‖)⌉₊
  refine ⟨(2 * Real.pi * (k : ℝ)) • e₀, ?_⟩
  rw [hval_k k]
  have hk_ge : max 0 M + ‖C₀‖ + 1 ≤ (k : ℝ) * (2 * Real.pi * ‖s (σ • ξ₀)‖) :=
    (div_le_iff₀ hden).mp (Nat.le_ceil _)
  have hnorm_main : ‖(2 * Real.pi * (k : ℝ) : ℂ) * s (σ • ξ₀)‖ =
      (k : ℝ) * (2 * Real.pi * ‖s (σ • ξ₀)‖) := by
    calc ‖(2 * Real.pi * (k : ℝ) : ℂ) * s (σ • ξ₀)‖
        = ‖((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)‖ * ‖s (σ • ξ₀)‖ := by
            rw [← norm_mul]; push_cast; rfl
      _ = (k : ℝ) * (2 * Real.pi * ‖s (σ • ξ₀)‖) := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
  have hrev := norm_sub_norm_le ((2 * Real.pi * (k : ℝ) : ℂ) * s (σ • ξ₀)) (-C₀)
  rw [sub_neg_eq_add, norm_neg, hnorm_main] at hrev
  linarith [le_max_right 0 M]

end MulCosDisturbance

end Papers.arxiv_2011_06064
