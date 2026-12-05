module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Gilad Reti, "Poisson summation
   formulas involving the sum-of-squares function", arXiv:2002.02324 (v2),
   https://arxiv.org/abs/2002.02324. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.Homogeneous.Dilation
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Hadamard Division, Radial Schwartz Lift, and Parity Calculus

This module formalizes the Schwartz and tempered-distribution preliminaries together with the
one-dimensional Hadamard division operator, the radial Schwartz lift to $\mathbb{R}^k$, and the
odd-part Fourier derivative identity used in Nir Lev and Gilad Reti, *Poisson summation formulas
involving the sum-of-squares function* (`arXiv:2002.02324v2`, `main.tex`).

## Main declarations

* **Reflection and parity on Schwartz spaces and tempered distributions**:
  `Papers.arxiv_2002_02324.reflectSchwartzCLE`,
  `Papers.arxiv_2002_02324.fourier_fourier_schwartz_apply`,
  `Papers.arxiv_2002_02324.IsEvenTempered`, `Papers.arxiv_2002_02324.IsOddTempered`,
  `Papers.arxiv_2002_02324.IsOddTempered.fourier_fourier_eq_neg`,
  `Papers.arxiv_2002_02324.IsOddTempered.fourier`,
  `Papers.arxiv_2002_02324.isEven_toDistributionLM_iff`,
  `Papers.arxiv_2002_02324.isOdd_toDistributionLM_iff`.
* **One-dimensional Hadamard division on `𝓢(ℝ, ℂ)`**:
  `Papers.arxiv_2002_02324.vanishingZeroSubmodule`, `Papers.arxiv_2002_02324.hadamardCLM`,
  `Papers.arxiv_2002_02324.hadamardCLM_eq_integral`,
  `Papers.arxiv_2002_02324.mul_hadamardCLM_apply`,
  `Papers.arxiv_2002_02324.hadamardCLM_apply_of_ne_zero`,
  `Papers.arxiv_2002_02324.hadamardCLM_zero_apply`,
  `Papers.arxiv_2002_02324.eq_hadamardCLM_of_mul_eq`,
  `Papers.arxiv_2002_02324.hadamardCLM_neg_of_odd`.
* **Radial Schwartz lift on `EuclideanSpace ℝ (Fin k)`**:
  `Papers.arxiv_2002_02324.evenSchwartzSubmodule`, `Papers.arxiv_2002_02324.evenDerivDivCLM`,
  `Papers.arxiv_2002_02324.radialSchwartzCLM`,
  `Papers.arxiv_2002_02324.lineDerivOp_radialSchwartzCLM_apply`,
  `Papers.arxiv_2002_02324.lineDerivOp_single_radialSchwartzCLM_apply`,
  `Papers.arxiv_2002_02324.fourier_fourier_radialSchwartzCLM`.
* **Odd-part Hadamard-radial operator and Fourier derivative identity**:
  `Papers.arxiv_2002_02324.oddDiffVanishingCLM`, `Papers.arxiv_2002_02324.oddPartEvenFactorCLM`,
  `Papers.arxiv_2002_02324.oddPartRadialCLM`,
  `Papers.arxiv_2002_02324.iteratedDeriv_fourier_oddPartEvenFactorCLM`.

## Source correspondence

* `main.tex` (`arXiv:2002.02324v2`):
  * Section 3.1: `Papers.arxiv_2002_02324.reflectSchwartzCLE`,
    `Papers.arxiv_2002_02324.fourier_fourier_schwartz_apply`,
    `Papers.arxiv_2002_02324.IsEvenTempered`, `Papers.arxiv_2002_02324.IsOddTempered`,
    `Papers.arxiv_2002_02324.IsOddTempered.fourier_fourier_eq_neg`,
    `Papers.arxiv_2002_02324.IsOddTempered.fourier`,
    `Papers.arxiv_2002_02324.isEven_toDistributionLM_iff`,
    `Papers.arxiv_2002_02324.isOdd_toDistributionLM_iff`.
  * Lemma 3.1, Eq. (3.1): `Papers.arxiv_2002_02324.vanishingZeroSubmodule`,
    `Papers.arxiv_2002_02324.hadamardCLM`, `Papers.arxiv_2002_02324.hadamardCLM_eq_integral`,
    `Papers.arxiv_2002_02324.mul_hadamardCLM_apply`,
    `Papers.arxiv_2002_02324.hadamardCLM_apply_of_ne_zero`,
    `Papers.arxiv_2002_02324.hadamardCLM_zero_apply`,
    `Papers.arxiv_2002_02324.eq_hadamardCLM_of_mul_eq`,
    `Papers.arxiv_2002_02324.hadamardCLM_neg_of_odd`.
  * Lemma 3.2, Eq. (3.2): `Papers.arxiv_2002_02324.evenSchwartzSubmodule`,
    `Papers.arxiv_2002_02324.evenDerivDivCLM`, `Papers.arxiv_2002_02324.radialSchwartzCLM`,
    `Papers.arxiv_2002_02324.lineDerivOp_radialSchwartzCLM_apply`,
    `Papers.arxiv_2002_02324.lineDerivOp_single_radialSchwartzCLM_apply`,
    `Papers.arxiv_2002_02324.fourier_fourier_radialSchwartzCLM`.
  * Eq. (5.4) and odd-part radial factorization: `Papers.arxiv_2002_02324.oddDiffVanishingCLM`,
    `Papers.arxiv_2002_02324.oddPartEvenFactorCLM`, `Papers.arxiv_2002_02324.oddPartRadialCLM`,
    `Papers.arxiv_2002_02324.oddPartRadialCLM_zero`,
    `Papers.arxiv_2002_02324.norm_mul_oddPartRadialCLM_apply`,
    `Papers.arxiv_2002_02324.fourier_fourier_oddPartRadialCLM`,
    `Papers.arxiv_2002_02324.iteratedDeriv_fourier_oddPartEvenFactorCLM`.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions FourierTransform InnerProductSpace Interval NNReal SchwartzMap
  Topology

namespace Papers.arxiv_2002_02324

/-! ### 1. Reflection and Parity on Schwartz Spaces and Tempered Distributions -/

section ReflectionParity

/-- Reflection `f ↦ (x ↦ f (-x))` as a continuous `ℂ`-linear equivalence on `𝓢(E, ℂ)`. -/
def reflectSchwartzCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E))
    (fun f ↦ by ext x; simp)
    (fun f ↦ by ext x; simp)

/-- Definitional unfolding of `reflectSchwartzCLE`. -/
theorem reflectSchwartzCLE_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    reflectSchwartzCLE E =
      ContinuousLinearEquiv.equivOfInverse
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E))
        (fun f ↦ by ext x; simp)
        (fun f ↦ by ext x; simp) := by
  rfl

@[simp, grind =]
theorem reflectSchwartzCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E, ℂ)) (x : E) :
    reflectSchwartzCLE E f x = f (-x) := by
  rfl

@[simp]
theorem reflectSchwartzCLE_symm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (reflectSchwartzCLE E).symm = reflectSchwartzCLE E := by
  rfl

@[simp]
theorem reflectSchwartzCLE_reflectSchwartzCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E, ℂ)) :
    reflectSchwartzCLE E (reflectSchwartzCLE E f) = f := by
  ext x; simp

/-- Embedding a reflected real test function into Schwartz space agrees with applying
`reflectSchwartzCLE` after `TestFunction.toSchwartzCLM`. -/
theorem toSchwartzCLM_reflectCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {hΩ : Set.MapsTo Neg.neg ((⊤ : Opens E) : Set E) (⊤ : Opens E)}
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    TestFunction.toSchwartzCLM (TestFunction.reflectCLM hΩ φ) =
      reflectSchwartzCLE E (TestFunction.toSchwartzCLM φ) := by
  ext x; simp

section SchwartzFourierParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Applying the Fourier transform twice on `𝓢(E, ℂ)` acts by reflection `f ↦ (x ↦ f (-x))`. -/
theorem fourier_fourier_schwartz_eq_reflectSchwartzCLE (f : 𝓢(E, ℂ)) :
    𝓕 (𝓕 f) = reflectSchwartzCLE E f := by
  ext x
  have h := SchwartzMap.fourierInv_apply_eq_fourier_neg (𝓕 f) (-x)
  rw [FourierTransform.fourierInv_fourier_eq, neg_neg] at h
  exact h.symm

/-- Pointwise double Fourier identity `(𝓕 (𝓕 f)) x = f (-x)` for Schwartz functions. -/
theorem fourier_fourier_schwartz_apply (f : 𝓢(E, ℂ)) (x : E) :
    (𝓕 (𝓕 f)) x = f (-x) := by
  rw [fourier_fourier_schwartz_eq_reflectSchwartzCLE, reflectSchwartzCLE_apply]

/-- The Fourier transform on `𝓢(E, ℂ)` commutes with `reflectSchwartzCLE`. -/
theorem fourier_reflectSchwartzCLE (f : 𝓢(E, ℂ)) :
    𝓕 (reflectSchwartzCLE E f) = reflectSchwartzCLE E (𝓕 f) := by
  rw [← fourier_fourier_schwartz_eq_reflectSchwartzCLE f,
    fourier_fourier_schwartz_eq_reflectSchwartzCLE (𝓕 f)]

/-- If a Schwartz function `f` is even, then `𝓕 (𝓕 f) = f`. -/
theorem fourier_fourier_of_even {f : 𝓢(E, ℂ)} (hf : ∀ x : E, f (-x) = f x) :
    𝓕 (𝓕 f) = f := by
  ext x
  rw [fourier_fourier_schwartz_apply, hf]

/-- The Fourier transform of an even Schwartz function is even. -/
theorem fourier_even_of_even {f : 𝓢(E, ℂ)} (hf : ∀ x : E, f (-x) = f x) (ξ : E) :
    (𝓕 f) (-ξ) = (𝓕 f) ξ := by
  have hrefl : reflectSchwartzCLE E f = f := by ext x; exact hf x
  have h := congrArg (fun g : 𝓢(E, ℂ) ↦ g ξ) (fourier_reflectSchwartzCLE f)
  simpa [hrefl] using h.symm

/-- If a Schwartz function `f` is odd, then `𝓕 (𝓕 f) = -f`. -/
theorem fourier_fourier_of_odd {f : 𝓢(E, ℂ)} (hf : ∀ x : E, f (-x) = -f x) :
    𝓕 (𝓕 f) = -f := by
  ext x
  rw [fourier_fourier_schwartz_apply, hf, neg_apply]

/-- The Fourier transform of an odd Schwartz function is odd. -/
theorem fourier_odd_of_odd {f : 𝓢(E, ℂ)} (hf : ∀ x : E, f (-x) = -f x) (ξ : E) :
    (𝓕 f) (-ξ) = -(𝓕 f) ξ := by
  have hrefl : reflectSchwartzCLE E f = -f := by ext x; exact hf x
  have h := congrArg (fun g : 𝓢(E, ℂ) ↦ g ξ) (fourier_reflectSchwartzCLE f)
  rw [hrefl, FourierTransform.fourier_neg, neg_apply, reflectSchwartzCLE_apply] at h
  exact h.symm

end SchwartzFourierParity

/-- A tempered distribution `σ ∈ 𝓢'(E, ℂ)` is even if it is invariant under Schwartz reflection. -/
def IsEvenTempered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : 𝓢'(E, ℂ)) : Prop :=
  ∀ φ : 𝓢(E, ℂ), σ (reflectSchwartzCLE E φ) = σ φ

/-- Definitional unfolding of `IsEvenTempered`. -/
theorem isEvenTempered_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : 𝓢'(E, ℂ)) :
    IsEvenTempered σ = ∀ φ : 𝓢(E, ℂ), σ (reflectSchwartzCLE E φ) = σ φ := by
  rfl

@[simp, grind =]
theorem isEvenTempered_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : 𝓢'(E, ℂ)} :
    IsEvenTempered σ ↔ ∀ φ : 𝓢(E, ℂ), σ (reflectSchwartzCLE E φ) = σ φ := by
  rfl

/-- A tempered distribution `σ ∈ 𝓢'(E, ℂ)` is odd if Schwartz reflection negates its pairings. -/
def IsOddTempered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : 𝓢'(E, ℂ)) : Prop :=
  ∀ φ : 𝓢(E, ℂ), σ (reflectSchwartzCLE E φ) = -σ φ

/-- Definitional unfolding of `IsOddTempered`. -/
theorem isOddTempered_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : 𝓢'(E, ℂ)) :
    IsOddTempered σ = ∀ φ : 𝓢(E, ℂ), σ (reflectSchwartzCLE E φ) = -σ φ := by
  rfl

@[simp, grind =]
theorem isOddTempered_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : 𝓢'(E, ℂ)} :
    IsOddTempered σ ↔ ∀ φ : 𝓢(E, ℂ), σ (reflectSchwartzCLE E φ) = -σ φ := by
  rfl

section TemperedParityAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zero tempered distribution is even. -/
theorem isEvenTempered_zero : IsEvenTempered (0 : 𝓢'(E, ℂ)) := fun _ ↦ rfl

/-- The zero tempered distribution is odd. -/
theorem isOddTempered_zero : IsOddTempered (0 : 𝓢'(E, ℂ)) := fun _ ↦ by simp

/-- Even tempered distributions are closed under addition. -/
theorem IsEvenTempered.add {σ₁ σ₂ : 𝓢'(E, ℂ)}
    (h₁ : IsEvenTempered σ₁) (h₂ : IsEvenTempered σ₂) :
    IsEvenTempered (σ₁ + σ₂) := fun φ ↦ by
  simp [h₁ φ, h₂ φ]

/-- Odd tempered distributions are closed under addition. -/
theorem IsOddTempered.add {σ₁ σ₂ : 𝓢'(E, ℂ)}
    (h₁ : IsOddTempered σ₁) (h₂ : IsOddTempered σ₂) :
    IsOddTempered (σ₁ + σ₂) := fun φ ↦ by
  rw [add_apply, h₁ φ, h₂ φ, add_apply]
  ring

/-- Even tempered distributions are closed under negation. -/
theorem IsEvenTempered.neg {σ : 𝓢'(E, ℂ)} (hσ : IsEvenTempered σ) :
    IsEvenTempered (-σ) := fun φ ↦ by
  simp [hσ φ]

/-- Odd tempered distributions are closed under negation. -/
theorem IsOddTempered.neg {σ : 𝓢'(E, ℂ)} (hσ : IsOddTempered σ) :
    IsOddTempered (-σ) := fun φ ↦ by
  simp [hσ φ]

/-- Even tempered distributions are closed under complex scalar multiplication. -/
theorem IsEvenTempered.smul {σ : 𝓢'(E, ℂ)} (hσ : IsEvenTempered σ) (c : ℂ) :
    IsEvenTempered (c • σ) := fun φ ↦ by
  simp [hσ φ]

/-- Odd tempered distributions are closed under complex scalar multiplication. -/
theorem IsOddTempered.smul {σ : 𝓢'(E, ℂ)} (hσ : IsOddTempered σ) (c : ℂ) :
    IsOddTempered (c • σ) := fun φ ↦ by
  simp [hσ φ]

/-- A tempered distribution is even if and only if it annihilates every odd Schwartz function. -/
theorem isEvenTempered_iff_forall_odd_eq_zero {σ : 𝓢'(E, ℂ)} :
    IsEvenTempered σ ↔ ∀ φ : 𝓢(E, ℂ), (∀ x : E, φ (-x) = -φ x) → σ φ = 0 := by
  refine ⟨fun hσ φ hodd ↦ ?_, fun h φ ↦ ?_⟩
  · have hrefl : reflectSchwartzCLE E φ = -φ := by ext x; exact hodd x
    have h1 : -σ φ = σ φ := by
      have heq := hσ φ
      rwa [hrefl, map_neg] at heq
    have h2 : (2 : ℂ) * σ φ = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · have hodd : ∀ x : E, (reflectSchwartzCLE E φ - φ) (-x) = -(reflectSchwartzCLE E φ - φ) x :=
      fun x ↦ by simp
    have h0 := h (reflectSchwartzCLE E φ - φ) hodd
    rw [map_sub, sub_eq_zero] at h0
    exact h0

/-- A tempered distribution is odd if and only if it annihilates every even Schwartz function. -/
theorem isOddTempered_iff_forall_even_eq_zero {σ : 𝓢'(E, ℂ)} :
    IsOddTempered σ ↔ ∀ φ : 𝓢(E, ℂ), (∀ x : E, φ (-x) = φ x) → σ φ = 0 := by
  refine ⟨fun hσ φ heven ↦ ?_, fun h φ ↦ ?_⟩
  · have hrefl : reflectSchwartzCLE E φ = φ := by ext x; exact heven x
    have h1 : σ φ = -σ φ := by
      have heq := hσ φ
      rwa [hrefl] at heq
    have h2 : (2 : ℂ) * σ φ = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · have heven : ∀ x : E, (reflectSchwartzCLE E φ + φ) (-x) = (reflectSchwartzCLE E φ + φ) x :=
      fun x ↦ by simp [add_comm]
    have h0 := h (reflectSchwartzCLE E φ + φ) heven
    rw [map_add, add_eq_zero_iff_eq_neg] at h0
    exact h0

/-- An even tempered distribution restricts via `TemperedDistribution.toDistributionLM` to an even
classical distribution on `(⊤ : Opens E)`. -/
theorem IsEvenTempered.isEven_toDistributionLM {σ : 𝓢'(E, ℂ)} (hσ : IsEvenTempered σ)
    (hΩ : Set.MapsTo Neg.neg ((⊤ : Opens E) : Set E) (⊤ : Opens E) := Set.mapsTo_univ _ _) :
    Distribution.IsEven hΩ (TemperedDistribution.toDistributionLM σ) := by
  rw [Distribution.isEven_iff]
  ext φ
  rw [Distribution.reflectCLM_apply, TemperedDistribution.toDistributionLM_apply,
    TemperedDistribution.toDistributionLM_apply, toSchwartzCLM_reflectCLM, hσ]

/-- An odd tempered distribution restricts via `TemperedDistribution.toDistributionLM` to an odd
classical distribution on `(⊤ : Opens E)`. -/
theorem IsOddTempered.isOdd_toDistributionLM {σ : 𝓢'(E, ℂ)} (hσ : IsOddTempered σ)
    (hΩ : Set.MapsTo Neg.neg ((⊤ : Opens E) : Set E) (⊤ : Opens E) := Set.mapsTo_univ _ _) :
    Distribution.IsOdd hΩ (TemperedDistribution.toDistributionLM σ) := by
  rw [Distribution.isOdd_iff]
  ext φ
  rw [Distribution.reflectCLM_apply, TemperedDistribution.toDistributionLM_apply,
    toSchwartzCLM_reflectCLM, hσ, neg_apply, TemperedDistribution.toDistributionLM_apply]

/-- On a finite-dimensional real normed space, `TemperedDistribution.toDistributionLM σ` is even if
and only if `σ` satisfies `IsEvenTempered`. -/
theorem isEven_toDistributionLM_iff [FiniteDimensional ℝ E] {σ : 𝓢'(E, ℂ)}
    (hΩ : Set.MapsTo Neg.neg ((⊤ : Opens E) : Set E) (⊤ : Opens E) := Set.mapsTo_univ _ _) :
    Distribution.IsEven hΩ (TemperedDistribution.toDistributionLM σ) ↔ IsEvenTempered σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isEven_toDistributionLM hΩ⟩
  let σ' : 𝓢'(E, ℂ) :=
    PointwiseConvergenceCLM.precomp ℂ (reflectSchwartzCLE E).toContinuousLinearMap σ
  have hbridge : TemperedDistribution.toDistributionLM σ' =
      Distribution.reflectCLM hΩ (TemperedDistribution.toDistributionLM σ) := by
    ext φ
    rw [TemperedDistribution.toDistributionLM_apply, Distribution.reflectCLM_apply,
      TemperedDistribution.toDistributionLM_apply, toSchwartzCLM_reflectCLM]
    rfl
  have heq : σ' = σ := TemperedDistribution.toDistributionLM_injective (hbridge.trans h)
  exact fun φ ↦ congrArg (fun τ : 𝓢'(E, ℂ) ↦ τ φ) heq

/-- On a finite-dimensional real normed space, `TemperedDistribution.toDistributionLM σ` is odd if
and only if `σ` satisfies `IsOddTempered`. -/
theorem isOdd_toDistributionLM_iff [FiniteDimensional ℝ E] {σ : 𝓢'(E, ℂ)}
    (hΩ : Set.MapsTo Neg.neg ((⊤ : Opens E) : Set E) (⊤ : Opens E) := Set.mapsTo_univ _ _) :
    Distribution.IsOdd hΩ (TemperedDistribution.toDistributionLM σ) ↔ IsOddTempered σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isOdd_toDistributionLM hΩ⟩
  let σ' : 𝓢'(E, ℂ) :=
    PointwiseConvergenceCLM.precomp ℂ (reflectSchwartzCLE E).toContinuousLinearMap σ
  have hbridge : TemperedDistribution.toDistributionLM σ' =
      Distribution.reflectCLM hΩ (TemperedDistribution.toDistributionLM σ) := by
    ext φ
    rw [TemperedDistribution.toDistributionLM_apply, Distribution.reflectCLM_apply,
      TemperedDistribution.toDistributionLM_apply, toSchwartzCLM_reflectCLM]
    rfl
  have heq : σ' = -σ := TemperedDistribution.toDistributionLM_injective
    (hbridge.trans (h.trans (map_neg TemperedDistribution.toDistributionLM σ).symm))
  exact fun φ ↦ congrArg (fun τ : 𝓢'(E, ℂ) ↦ τ φ) heq

/-- On a finite-dimensional real normed space, `σ` is an even tempered distribution if and only if
its classical restriction vanishes on all odd compactly supported smooth real test functions. -/
theorem isEvenTempered_iff_toDistributionLM_eq_zero_of_odd [FiniteDimensional ℝ E]
    {σ : 𝓢'(E, ℂ)} :
    IsEvenTempered σ ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x : E, φ (-x) = -φ x) →
        TemperedDistribution.toDistributionLM σ φ = 0 := by
  rw [← isEven_toDistributionLM_iff (Set.mapsTo_univ _ _), Distribution.isEven_iff]
  refine ⟨fun h φ hodd ↦ ?_, fun h ↦ ?_⟩
  · have hrefl : TestFunction.reflectCLM (Set.mapsTo_univ _ _) φ = -φ := by
      ext x; simp [hodd x]
    have h1 : -TemperedDistribution.toDistributionLM σ φ =
        TemperedDistribution.toDistributionLM σ φ := by
      have h0 := congrArg (fun T : 𝓓'((⊤ : Opens E), ℂ) ↦ T φ) h
      rwa [Distribution.reflectCLM_apply, hrefl, map_neg] at h0
    have h2 : (2 : ℂ) * TemperedDistribution.toDistributionLM σ φ = 0 := by
      linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · ext φ
    have hodd : ∀ x : E,
        (TestFunction.reflectCLM (Set.mapsTo_univ _ _) φ - φ) (-x) =
          -(TestFunction.reflectCLM (Set.mapsTo_univ _ _) φ - φ) x := fun x ↦ by simp
    have h0 := h (TestFunction.reflectCLM (Set.mapsTo_univ _ _) φ - φ) hodd
    rwa [map_sub, sub_eq_zero, ← Distribution.reflectCLM_apply] at h0

/-- On a finite-dimensional real normed space, `σ` is an odd tempered distribution if and only if
its classical restriction vanishes on all even compactly supported smooth real test functions. -/
theorem isOddTempered_iff_toDistributionLM_eq_zero_of_even [FiniteDimensional ℝ E]
    {σ : 𝓢'(E, ℂ)} :
    IsOddTempered σ ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ), (∀ x : E, φ (-x) = φ x) →
        TemperedDistribution.toDistributionLM σ φ = 0 := by
  rw [← isOdd_toDistributionLM_iff (Set.mapsTo_univ _ _), Distribution.isOdd_iff]
  refine ⟨fun h φ heven ↦ ?_, fun h ↦ ?_⟩
  · have hrefl : TestFunction.reflectCLM (Set.mapsTo_univ _ _) φ = φ := by
      ext x; simp [heven x]
    have h1 : TemperedDistribution.toDistributionLM σ φ =
        -TemperedDistribution.toDistributionLM σ φ := by
      have h0 := congrArg (fun T : 𝓓'((⊤ : Opens E), ℂ) ↦ T φ) h
      rwa [Distribution.reflectCLM_apply, hrefl, neg_apply] at h0
    have h2 : (2 : ℂ) * TemperedDistribution.toDistributionLM σ φ = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · ext φ
    have heven : ∀ x : E,
        (TestFunction.reflectCLM (Set.mapsTo_univ _ _) φ + φ) (-x) =
          (TestFunction.reflectCLM (Set.mapsTo_univ _ _) φ + φ) x := fun x ↦ by simp [add_comm]
    have h0 := h (TestFunction.reflectCLM (Set.mapsTo_univ _ _) φ + φ) heven
    rw [map_add, add_eq_zero_iff_eq_neg, ← Distribution.reflectCLM_apply] at h0
    simpa using h0

end TemperedParityAlgebra

section TemperedFourierParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Applying the Fourier transform twice to a tempered distribution pairs `φ` with its
reflection. -/
theorem fourier_fourier_tempered_apply (σ : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    (𝓕 (𝓕 σ)) φ = σ (reflectSchwartzCLE E φ) := by
  rw [TemperedDistribution.fourier_apply, TemperedDistribution.fourier_apply,
    fourier_fourier_schwartz_eq_reflectSchwartzCLE]

/-- If `σ` is an even tempered distribution, then `𝓕 (𝓕 σ) = σ`. -/
theorem IsEvenTempered.fourier_fourier_eq {σ : 𝓢'(E, ℂ)} (hσ : IsEvenTempered σ) :
    𝓕 (𝓕 σ) = σ := by
  ext φ
  rw [fourier_fourier_tempered_apply, hσ φ]

/-- The Fourier transform of an even tempered distribution is even. -/
theorem IsEvenTempered.fourier {σ : 𝓢'(E, ℂ)} (hσ : IsEvenTempered σ) :
    IsEvenTempered (𝓕 σ) := fun φ ↦ by
  rw [TemperedDistribution.fourier_apply, fourier_reflectSchwartzCLE, hσ (𝓕 φ),
    TemperedDistribution.fourier_apply]

/-- If `σ` is an odd tempered distribution, then `𝓕 (𝓕 σ) = -σ`. -/
theorem IsOddTempered.fourier_fourier_eq_neg {σ : 𝓢'(E, ℂ)} (hσ : IsOddTempered σ) :
    𝓕 (𝓕 σ) = -σ := by
  ext φ
  rw [fourier_fourier_tempered_apply, hσ φ, neg_apply]

/-- The Fourier transform of an odd tempered distribution is odd. -/
theorem IsOddTempered.fourier {σ : 𝓢'(E, ℂ)} (hσ : IsOddTempered σ) :
    IsOddTempered (𝓕 σ) := fun φ ↦ by
  rw [TemperedDistribution.fourier_apply, fourier_reflectSchwartzCLE, hσ (𝓕 φ),
    TemperedDistribution.fourier_apply]

end TemperedFourierParity

end ReflectionParity

/-! ### 2. Hadamard Division Lemma on `𝓢(ℝ, ℂ)` -/

section HadamardDivision

/-- Closed submodule of one-dimensional Schwartz functions `f ∈ 𝓢(ℝ, ℂ)` satisfying `f 0 = 0`. -/
def vanishingZeroSubmodule : Submodule ℂ 𝓢(ℝ, ℂ) :=
  LinearMap.ker (TemperedDistribution.delta (0 : ℝ)).toLinearMap

/-- Definitional unfolding of `vanishingZeroSubmodule`. -/
theorem vanishingZeroSubmodule_def :
    vanishingZeroSubmodule = LinearMap.ker (TemperedDistribution.delta (0 : ℝ)).toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_vanishingZeroSubmodule_iff {f : 𝓢(ℝ, ℂ)} :
    f ∈ vanishingZeroSubmodule ↔ f 0 = 0 := by
  rfl

/-- `vanishingZeroSubmodule` is a closed subspace of `𝓢(ℝ, ℂ)`. -/
theorem isClosed_vanishingZeroSubmodule :
    IsClosed (vanishingZeroSubmodule : Set 𝓢(ℝ, ℂ)) := by
  have hset : (vanishingZeroSubmodule : Set 𝓢(ℝ, ℂ)) =
      {f : 𝓢(ℝ, ℂ) | TemperedDistribution.delta (0 : ℝ) f = 0} := by
    ext f; simp
  rw [hset]
  exact isClosed_eq (TemperedDistribution.delta (0 : ℝ)).continuous continuous_const

/-- Every element of `vanishingZeroSubmodule` vanishes at `0`. -/
theorem vanishingZeroSubmodule_apply_zero (f : vanishingZeroSubmodule) :
    (f : 𝓢(ℝ, ℂ)) 0 = 0 :=
  mem_vanishingZeroSubmodule_iff.mp f.2

private def hadamardBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def hadamardOuterQuot (t : ℝ) : ℝ := (1 - hadamardBump t) / t

private lemma contDiff_hadamardOuterQuot : ContDiff ℝ ∞ hadamardOuterQuot := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : |t| < 1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (by
      simpa [Metric.mem_ball, dist_zero_right] using ht : t ∈ Metric.ball (0 : ℝ) 1)] with s hs
    simp [hadamardOuterQuot, hadamardBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)]
  · exact (contDiffAt_const.sub hadamardBump.contDiff.contDiffAt).div contDiffAt_id
      (fun h0 ↦ by subst h0; simp at ht)

private lemma hasTemperateGrowth_hadamardOuterQuot : hadamardOuterQuot.HasTemperateGrowth := by
  refine ⟨contDiff_hadamardOuterQuot, fun n ↦ ?_⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ ‖iteratedFDeriv ℝ n hadamardOuterQuot s‖)
      (Set.Icc (-3 : ℝ) 3) :=
    (contDiff_hadamardOuterQuot.continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).norm.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨0, max M (Nat.factorial n : ℝ), fun t ↦ ?_⟩
  simp only [pow_zero, mul_one]
  by_cases ht : |t| ≤ 3
  · exact (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm |>.trans
      (hM t (abs_le.mp ht))).trans (le_max_left _ _)
  · push Not at ht
    have hs_open : IsOpen {s : ℝ | 2 < |s|} := isOpen_lt continuous_const continuous_abs
    have ht_mem : t ∈ {s : ℝ | 2 < |s|} := by change 2 < |t|; linarith
    have hev : hadamardOuterQuot =ᶠ[𝓝 t] fun s : ℝ ↦ 1 / s := by
      filter_upwards [hs_open.mem_nhds ht_mem] with s hs
      simp [hadamardOuterQuot,
        hadamardBump.zero_of_le_dist (by simpa [dist_zero_right, hadamardBump] using hs.le)]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq n,
      ← iteratedDerivWithin_of_isOpen hs_open ht_mem, iteratedDerivWithin_one_div n hs_open ht_mem]
    refine le_trans ?_ (le_max_right M _)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg _), norm_zpow, Real.norm_eq_abs]
    have hz : |t| ^ (-1 - (n : ℤ)) ≤ 1 := by
      rw [show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.factorial n)]

private def scaleRealCLM (u : ℝ) : ℝ →L[ℝ] ℝ := u • ContinuousLinearMap.id ℝ ℝ

private lemma norm_scaleRealCLM_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖scaleRealCLM u‖ ≤ 1 := by
  rw [scaleRealCLM]
  exact (norm_smul_le u (ContinuousLinearMap.id ℝ ℝ)).trans (by
    rw [Real.norm_of_nonneg hu0]
    nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)])

private lemma continuous_iteratedFDeriv_scaleReal (φ : 𝓢(ℝ, ℂ)) (m : ℕ) (t : ℝ) :
    Continuous fun u : ℝ ↦ iteratedFDeriv ℝ m (fun s : ℝ ↦ φ (s * u)) t := by
  have heq : (fun u : ℝ ↦ iteratedFDeriv ℝ m (fun s : ℝ ↦ φ (s * u)) t) =
      fun u : ℝ ↦ (iteratedFDeriv ℝ m φ (scaleRealCLM u t)).compContinuousLinearMap
        (fun _ ↦ scaleRealCLM u) := funext fun u ↦ by
    have hfun : (fun s : ℝ ↦ φ (s * u)) = fun s : ℝ ↦ φ (scaleRealCLM u s) :=
      funext fun s ↦ by simp [scaleRealCLM, mul_comm]
    rw [hfun]
    exact (scaleRealCLM u).iteratedFDeriv_comp_right (φ.smooth ⊤) t (by exact_mod_cast le_top)
  rw [heq]
  have hL : Continuous fun u : ℝ ↦ scaleRealCLM u := continuous_id.smul continuous_const
  have hM : Continuous fun u : ℝ ↦ iteratedFDeriv ℝ m φ (scaleRealCLM u t) :=
    ((φ.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (hL.clm_apply continuous_const)
  exact ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin m ↦ ℝ) (fun _ : Fin m ↦ ℝ) ℂ).cont.comp (continuous_pi fun _ ↦ hL)).clm_apply hM

private lemma contDiff_hadamardAvg1D (φ : 𝓢(ℝ, ℂ)) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, φ (t * u)) :=
  ((φ.smooth ⊤).comp (contDiff_fst.mul contDiff_snd)).parametric_intervalIntegral

private lemma norm_iteratedFDeriv_hadamardAvg1D_le (φ : 𝓢(ℝ, ℂ)) (m : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ m (fun s : ℝ ↦ ∫ u in (0 : ℝ)..1, φ (s * u)) t‖ ≤
      SchwartzMap.seminorm ℂ 0 m φ := by
  have hscale : ∀ (k : ℕ) {u : ℝ}, 0 ≤ u → u ≤ 1 → ∀ x : ℝ,
      ‖iteratedFDeriv ℝ k (fun y : ℝ ↦ φ (scaleRealCLM u y)) x‖ ≤
        SchwartzMap.seminorm ℂ 0 k φ := fun k {u} hu0 hu1 x ↦ by
    calc ‖iteratedFDeriv ℝ k (fun y : ℝ ↦ φ (scaleRealCLM u y)) x‖
        ≤ ‖iteratedFDeriv ℝ k φ (scaleRealCLM u x)‖ * ‖scaleRealCLM u‖ ^ k :=
          (scaleRealCLM u).norm_iteratedFDeriv_comp_right_le (φ.smooth ⊤) x
            (by exact_mod_cast le_top)
      _ ≤ ‖iteratedFDeriv ℝ k φ (scaleRealCLM u x)‖ * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) (norm_scaleRealCLM_le_one hu0 hu1)
      _ ≤ SchwartzMap.seminorm ℂ 0 k φ := by simpa using φ.le_seminorm ℂ 0 k (scaleRealCLM u x)
  have hiter : iteratedFDeriv ℝ m (fun s : ℝ ↦ ∫ u in (0 : ℝ)..1, φ (s * u)) =
      fun s ↦ ∫ u in (0 : ℝ)..1, iteratedFDeriv ℝ m (fun y : ℝ ↦ φ (y * u)) s := by
    refine TauCeti.iteratedFDeriv_intervalIntegral (N := m)
      (.of_forall fun u ↦ (φ.smooth ⊤).comp (contDiff_id.mul contDiff_const) |>.of_le (by simp))
      (fun k _ x ↦ (continuous_iteratedFDeriv_scaleReal φ k x).aestronglyMeasurable)
      (bound := fun k _ ↦ SchwartzMap.seminorm ℂ 0 k φ)
      (fun _ _ ↦ intervalIntegrable_const) (fun k _ ↦ ?_) le_rfl
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu x
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hfun : ((φ : ℝ → ℂ) ∘ fun y : ℝ ↦ y * u) = fun y : ℝ ↦ φ (scaleRealCLM u y) :=
      funext fun y ↦ by simp [scaleRealCLM, mul_comm]
    rw [show ((φ : ℝ → ℂ) ∘ fun y : ℝ ↦ id y * u) = ((φ : ℝ → ℂ) ∘ fun y : ℝ ↦ y * u) from rfl,
      hfun]
    exact hscale k hu.1.le hu.2 x
  rw [hiter]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := SchwartzMap.seminorm ℂ 0 m φ) fun u hu ↦ ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hu
  have hfun : (fun y : ℝ ↦ φ (y * u)) = fun y : ℝ ↦ φ (scaleRealCLM u y) :=
    funext fun y ↦ by simp [scaleRealCLM, mul_comm]
  simpa [hfun] using hscale m hu.1.le hu.2 t

private lemma exists_bound_iteratedFDeriv_hadamardBump (i : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ i (hadamardBump : ℝ → ℝ) t‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-2 : ℝ) 2)
    (hadamardBump.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : |t| ≤ 2
  · exact (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm |>.trans
      (hB t (abs_le.mp ht))).trans (le_max_left _ _)
  · push Not at ht
    have hev : (hadamardBump : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
      exact hadamardBump.zero_of_le_dist (by simpa [dist_zero_right, hadamardBump] using hs.le)
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

private def cutoffAvg1DCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.mkCLM (fun φ t ↦ hadamardBump t • ∫ u in (0 : ℝ)..1, φ (t * u))
    (fun φ₁ φ₂ t ↦ by
      have hint : ∀ ψ : 𝓢(ℝ, ℂ), IntervalIntegrable (fun u : ℝ ↦ ψ (t * u)) volume 0 1 :=
        fun ψ ↦ (ψ.continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
      simp only [add_apply, intervalIntegral.integral_add (hint φ₁) (hint φ₂), smul_add])
    (fun c φ t ↦ by
      simp only [smul_apply, intervalIntegral.integral_smul]
      rw [smul_comm]
      rfl)
    (fun φ ↦ hadamardBump.contDiff.smul (contDiff_hadamardAvg1D φ))
    (fun ⟨k, n⟩ ↦ by
      choose B hB0 hB using exists_bound_iteratedFDeriv_hadamardBump
      let S : Finset (ℕ × ℕ) := (Finset.range (n + 1)).image fun i ↦ (0, n - i)
      let C : ℝ := 2 ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i
      refine ⟨S, C, mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i)), fun φ t ↦ ?_⟩
      by_cases ht : |t| ≤ 2
      · have htk : ‖t‖ ^ k ≤ 2 ^ k := by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg t) ht k
        refine (mul_le_mul htk (norm_iteratedFDeriv_smul_le hadamardBump.contDiff
          (contDiff_hadamardAvg1D φ) t (by exact_mod_cast le_top)) (norm_nonneg _)
          (by positivity)).trans ?_
        dsimp only [C]
        rw [mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
        have hmem : (0, n - i) ∈ S := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        have hsup : SchwartzMap.seminorm ℂ 0 (n - i) φ ≤
            S.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ := by
          simpa [SchwartzMap.schwartzSeminormFamily_apply] using
            Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) hmem) φ
        have havg := (norm_iteratedFDeriv_hadamardAvg1D_le φ (n - i) t).trans hsup
        have hBi := hB i t
        have hB0i := hB0 i
        gcongr
      · push Not at ht
        have hev : (fun s : ℝ ↦ hadamardBump s • ∫ u in (0 : ℝ)..1, φ (s * u)) =ᶠ[𝓝 t] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
          simp [hadamardBump.zero_of_le_dist (by simpa [dist_zero_right, hadamardBump] using hs.le)]
        rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
          mul_zero]
        exact mul_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 i))) (apply_nonneg _ _))

private def hadamardExtCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  cutoffAvg1DCLM.comp (SchwartzMap.derivCLM ℂ ℂ) +
    SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (hadamardOuterQuot t : ℂ))

private lemma mul_integral_deriv_mul_eq (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (t : ℂ) * (∫ u in (0 : ℝ)..1, deriv (f : ℝ → ℂ) (t * u)) = f t - f 0 := by
  have hchain : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ f (t * s))
      ((t : ℂ) * deriv (f : ℝ → ℂ) (t * u)) u := fun u ↦ by
    have hin : HasDerivAt (fun s : ℝ ↦ t * s) t u := by
      simpa [mul_one] using (hasDerivAt_id u).const_mul t
    have hcomp := (f.hasDerivAt (t * u)).scomp u hin
    rwa [Complex.real_smul] at hcomp
  have hcont : Continuous fun u : ℝ ↦ (t : ℂ) * deriv (f : ℝ → ℂ) (t * u) :=
    continuous_const.mul
      ((SchwartzMap.derivCLM ℂ ℂ f).continuous.comp (continuous_const.mul continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hchain u)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, mul_one, mul_zero] at hftc
  exact hftc

private lemma hadamardBump_add_outerQuot_mul (t : ℝ) :
    hadamardBump t + hadamardOuterQuot t * t = 1 := by
  by_cases ht : t = 0
  · subst ht
    have hmem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) hadamardBump.rIn := by
      simp [Metric.mem_closedBall, hadamardBump]
    simp [hadamardBump.one_of_mem_closedBall hmem]
  · simp [hadamardOuterQuot, div_mul_cancel₀ _ ht]

/-- Continuous `ℂ`-linear Hadamard division operator sending `f ∈ vanishingZeroSubmodule` to the
unique Schwartz function `g ∈ 𝓢(ℝ, ℂ)` satisfying `(t : ℂ) * g t = f t` for all `t : ℝ`. -/
def hadamardCLM : vanishingZeroSubmodule →L[ℂ] 𝓢(ℝ, ℂ) :=
  hadamardExtCLM.comp vanishingZeroSubmodule.subtypeL

/-- Integral representation `hadamardCLM f t = ∫ u in (0 : ℝ)..1, deriv f (t * u)` for every
Schwartz function `f` vanishing at the origin and every `t : ℝ`. -/
theorem hadamardCLM_eq_integral (f : vanishingZeroSubmodule) (t : ℝ) :
    hadamardCLM f t = ∫ u in (0 : ℝ)..1, deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (t * u) := by
  have hm : (fun s : ℝ ↦ (hadamardOuterQuot s : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hasTemperateGrowth_hadamardOuterQuot
  have happ : hadamardCLM f t =
      (hadamardBump t : ℂ) * (∫ u in (0 : ℝ)..1, deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (t * u)) +
        (hadamardOuterQuot t : ℂ) * (f : 𝓢(ℝ, ℂ)) t := by
    change (cutoffAvg1DCLM (SchwartzMap.derivCLM ℂ ℂ f.1) +
      SchwartzMap.smulLeftCLM ℂ (fun s : ℝ ↦ (hadamardOuterQuot s : ℂ)) f.1) t = _
    rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul]
    have havg : cutoffAvg1DCLM (SchwartzMap.derivCLM ℂ ℂ f.1) t =
        (hadamardBump t : ℂ) * ∫ u in (0 : ℝ)..1, deriv (f.1 : ℝ → ℂ) (t * u) := by
      change hadamardBump t • ∫ u in (0 : ℝ)..1, (SchwartzMap.derivCLM ℂ ℂ f.1) (t * u) = _
      simp [SchwartzMap.derivCLM_apply, Complex.real_smul]
    rw [havg]
  have hft : (f : 𝓢(ℝ, ℂ)) t =
      (t : ℂ) * ∫ u in (0 : ℝ)..1, deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (t * u) := by
    rw [mul_integral_deriv_mul_eq, vanishingZeroSubmodule_apply_zero f, sub_zero]
  have hpart : (hadamardBump t : ℂ) + (hadamardOuterQuot t : ℂ) * (t : ℂ) = 1 := by
    exact_mod_cast hadamardBump_add_outerQuot_mul t
  rw [happ, hft]
  linear_combination
    (∫ u in (0 : ℝ)..1, deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (t * u)) * hpart

/-- Pointwise Hadamard factorization `(t : ℂ) * hadamardCLM f t = f t` on all of `ℝ`. -/
theorem mul_hadamardCLM_apply (f : vanishingZeroSubmodule) (t : ℝ) :
    (t : ℂ) * hadamardCLM f t = (f : 𝓢(ℝ, ℂ)) t := by
  rw [hadamardCLM_eq_integral, mul_integral_deriv_mul_eq, vanishingZeroSubmodule_apply_zero f,
    sub_zero]

/-- Away from the origin, `hadamardCLM f t = f t / t`. -/
theorem hadamardCLM_apply_of_ne_zero (f : vanishingZeroSubmodule) {t : ℝ} (ht : t ≠ 0) :
    hadamardCLM f t = (f : 𝓢(ℝ, ℂ)) t / (t : ℂ) :=
  eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr ht)
    (by rw [mul_comm, mul_hadamardCLM_apply])

@[simp]
theorem hadamardCLM_zero_apply (f : vanishingZeroSubmodule) :
    hadamardCLM f 0 = deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
  rw [hadamardCLM_eq_integral]
  simp

/-- Uniqueness of the Schwartz Hadamard quotient: if `(t : ℂ) * g t = f t` for all `t : ℝ`, then
`g = hadamardCLM f`. -/
theorem eq_hadamardCLM_of_mul_eq {f : vanishingZeroSubmodule} {g : 𝓢(ℝ, ℂ)}
    (hg : ∀ t : ℝ, (t : ℂ) * g t = (f : 𝓢(ℝ, ℂ)) t) :
    g = hadamardCLM f := by
  have heq_compl : Set.EqOn (g : ℝ → ℂ) (hadamardCLM f : ℝ → ℂ) ({0} : Set ℝ)ᶜ := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    exact mul_left_cancel₀ ht0 ((hg t).trans (mul_hadamardCLM_apply f t).symm)
  have heq_univ : Set.EqOn (g : ℝ → ℂ) (hadamardCLM f : ℝ → ℂ) Set.univ :=
    heq_compl.of_subset_closure g.continuous.continuousOn (hadamardCLM f).continuous.continuousOn
      (subset_univ _) (by rw [(dense_compl_singleton (0 : ℝ)).closure_eq])
  ext t
  exact heq_univ trivial

/-- If `f ∈ vanishingZeroSubmodule` is odd, then `hadamardCLM f` is even. -/
theorem hadamardCLM_neg_of_odd {f : vanishingZeroSubmodule}
    (hf : ∀ t : ℝ, (f : 𝓢(ℝ, ℂ)) (-t) = -(f : 𝓢(ℝ, ℂ)) t) (t : ℝ) :
    hadamardCLM f (-t) = hadamardCLM f t := by
  have hrefl : reflectSchwartzCLE ℝ (hadamardCLM f) = hadamardCLM f := by
    refine eq_hadamardCLM_of_mul_eq fun s ↦ ?_
    have hmul := mul_hadamardCLM_apply f (-s)
    rw [hf s, Complex.ofReal_neg, neg_mul] at hmul
    rw [reflectSchwartzCLE_apply]
    linear_combination -hmul
  exact congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g t) hrefl

/-- If `f ∈ vanishingZeroSubmodule` is even, then `hadamardCLM f` is odd. -/
theorem hadamardCLM_neg_of_even {f : vanishingZeroSubmodule}
    (hf : ∀ t : ℝ, (f : 𝓢(ℝ, ℂ)) (-t) = (f : 𝓢(ℝ, ℂ)) t) (t : ℝ) :
    hadamardCLM f (-t) = -hadamardCLM f t := by
  have hrefl : -reflectSchwartzCLE ℝ (hadamardCLM f) = hadamardCLM f := by
    refine eq_hadamardCLM_of_mul_eq fun s ↦ ?_
    have hmul := mul_hadamardCLM_apply f (-s)
    rw [hf s, Complex.ofReal_neg, neg_mul] at hmul
    rw [neg_apply, reflectSchwartzCLE_apply]
    linear_combination hmul
  have h := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g t) hrefl
  rw [neg_apply, reflectSchwartzCLE_apply] at h
  linear_combination -h

end HadamardDivision

/-! ### 3. Radial Schwartz Lift (`ℝ` → `EuclideanSpace ℝ (Fin k)`) -/

section RadialSchwartzLift

/-- Submodule of even Schwartz functions `f ∈ 𝓢(ℝ, ℂ)` satisfying `∀ t : ℝ, f (-t) = f t`. -/
def evenSchwartzSubmodule : Submodule ℂ 𝓢(ℝ, ℂ) where
  carrier := {f : 𝓢(ℝ, ℂ) | ∀ t : ℝ, f (-t) = f t}
  add_mem' hf hg t := by simp [hf t, hg t]
  zero_mem' _ := by simp
  smul_mem' _ _ hf t := by simp [hf t]

/-- Definitional unfolding of `evenSchwartzSubmodule` on elements. -/
theorem evenSchwartzSubmodule_def :
    (evenSchwartzSubmodule : Set 𝓢(ℝ, ℂ)) = {f : 𝓢(ℝ, ℂ) | ∀ t : ℝ, f (-t) = f t} := by
  rfl

@[simp, grind =]
theorem mem_evenSchwartzSubmodule_iff {f : 𝓢(ℝ, ℂ)} :
    f ∈ evenSchwartzSubmodule ↔ ∀ t : ℝ, f (-t) = f t := by
  rfl

/-- `evenSchwartzSubmodule` is a closed subspace of `𝓢(ℝ, ℂ)`. -/
theorem isClosed_evenSchwartzSubmodule :
    IsClosed (evenSchwartzSubmodule : Set 𝓢(ℝ, ℂ)) := by
  have hset : (evenSchwartzSubmodule : Set 𝓢(ℝ, ℂ)) =
      ⋂ t : ℝ, {f : 𝓢(ℝ, ℂ) |
        TemperedDistribution.delta (-t) f = TemperedDistribution.delta t f} := by
    ext f; simp
  rw [hset]
  exact isClosed_iInter fun t ↦
    isClosed_eq (TemperedDistribution.delta (-t)).continuous
      (TemperedDistribution.delta t).continuous

/-- Evenness of an element of `evenSchwartzSubmodule`. -/
theorem evenSchwartzSubmodule_apply_neg (f : evenSchwartzSubmodule) (t : ℝ) :
    (f : 𝓢(ℝ, ℂ)) (-t) = (f : 𝓢(ℝ, ℂ)) t := f.2 t

/-- An even Schwartz function is invariant under `abs`. -/
theorem evenSchwartzSubmodule_apply_abs (f : evenSchwartzSubmodule) (t : ℝ) :
    (f : 𝓢(ℝ, ℂ)) |t| = (f : 𝓢(ℝ, ℂ)) t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, f.2 t]

private lemma deriv_neg_of_even (f : evenSchwartzSubmodule) (t : ℝ) :
    deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-t) = -deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t := by
  have hfun : (fun s : ℝ ↦ (f : 𝓢(ℝ, ℂ)) (-s)) = ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) :=
    funext fun s ↦ f.2 s
  have h := congrArg (fun g : ℝ → ℂ ↦ deriv g t) hfun
  rw [deriv_comp_neg] at h
  linear_combination -h

private lemma derivCLM_mem_vanishingZeroSubmodule_of_even (f : evenSchwartzSubmodule) :
    SchwartzMap.derivCLM ℂ ℂ (f : 𝓢(ℝ, ℂ)) ∈ vanishingZeroSubmodule := by
  rw [mem_vanishingZeroSubmodule_iff, SchwartzMap.derivCLM_apply]
  have h0 := deriv_neg_of_even f 0
  rw [neg_zero] at h0
  have h2 : (2 : ℂ) * deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 = 0 := by linear_combination h0
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private def evenDerivVanishingCLM : evenSchwartzSubmodule →L[ℂ] vanishingZeroSubmodule :=
  ((SchwartzMap.derivCLM ℂ ℂ).comp evenSchwartzSubmodule.subtypeL).codRestrict
    vanishingZeroSubmodule derivCLM_mem_vanishingZeroSubmodule_of_even

/-- Continuous `ℂ`-linear operator `f ↦ (t ↦ f'(t) / t)` on `evenSchwartzSubmodule`, obtained by
applying `hadamardCLM` to the odd derivative `f'` of an even Schwartz function `f`. -/
def evenDerivDivCLM : evenSchwartzSubmodule →L[ℂ] evenSchwartzSubmodule :=
  (hadamardCLM.comp evenDerivVanishingCLM).codRestrict evenSchwartzSubmodule fun f ↦
    mem_evenSchwartzSubmodule_iff.mpr fun t ↦
      hadamardCLM_neg_of_odd (fun s ↦ by
        change deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-s) = -deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) s
        exact deriv_neg_of_even f s) t

private lemma coe_evenDerivDivCLM_eq_ext (f : evenSchwartzSubmodule) :
    ((evenDerivDivCLM f : evenSchwartzSubmodule) : 𝓢(ℝ, ℂ)) =
      (hadamardExtCLM.comp (SchwartzMap.derivCLM ℂ ℂ)) (f : 𝓢(ℝ, ℂ)) := rfl

/-- Pointwise factorization `(t : ℂ) * (evenDerivDivCLM f) t = deriv f t` for all `t : ℝ`. -/
theorem mul_evenDerivDivCLM_apply (f : evenSchwartzSubmodule) (t : ℝ) :
    (t : ℂ) * (evenDerivDivCLM f : 𝓢(ℝ, ℂ)) t = deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t := by
  change (t : ℂ) * hadamardCLM (evenDerivVanishingCLM f) t = deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t
  rw [mul_hadamardCLM_apply]
  exact SchwartzMap.derivCLM_apply ℂ (f : 𝓢(ℝ, ℂ)) t

/-- Away from `0`, `evenDerivDivCLM f t = deriv f t / t`. -/
theorem evenDerivDivCLM_apply_of_ne_zero (f : evenSchwartzSubmodule) {t : ℝ} (ht : t ≠ 0) :
    (evenDerivDivCLM f : 𝓢(ℝ, ℂ)) t = deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t / (t : ℂ) :=
  eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr ht)
    (by rw [mul_comm, mul_evenDerivDivCLM_apply])

@[simp]
theorem evenDerivDivCLM_zero_apply (f : evenSchwartzSubmodule) :
    (evenDerivDivCLM f : 𝓢(ℝ, ℂ)) 0 = iteratedDeriv 2 ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
  change hadamardCLM (evenDerivVanishingCLM f) 0 = _
  rw [hadamardCLM_zero_apply]
  have hcoe : ((evenDerivVanishingCLM f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) :=
    funext (SchwartzMap.derivCLM_apply ℂ (f : 𝓢(ℝ, ℂ)))
  rw [hcoe, iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hxpos.ne')
  rw [Real.sqrt_sq hxpos.le] at hsqrt
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have hfun : (Real.sqrt ∘ fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  have hlin : (1 / (2 * ‖x‖)) • (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext v
    simp only [smul_apply, smul_eq_mul, two_nsmul, add_apply]
    field_simp [hxpos.ne']
    ring
  rwa [hfun, hlin] at hcomp

private lemma hasFDerivAt_radial (k : ℕ) (f : evenSchwartzSubmodule)
    (x : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) ↦ (f : 𝓢(ℝ, ℂ)) ‖y‖)
      ((innerSL ℝ x).smulRight ((evenDerivDivCLM f : 𝓢(ℝ, ℂ)) ‖x‖)) x := by
  by_cases hx : x = 0
  · subst hx
    have hzero : ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin k))).smulRight
        ((evenDerivDivCLM f : 𝓢(ℝ, ℂ)) ‖(0 : EuclideanSpace ℝ (Fin k))‖)) = 0 := by
      ext v; simp
    rw [hzero, hasFDerivAt_iff_isLittleO_nhds_zero]
    let g : 𝓢(ℝ, ℂ) := evenDerivDivCLM f
    let M : ℝ := SchwartzMap.seminorm ℂ 0 0 g
    have hM0 : 0 ≤ M := apply_nonneg _ _
    have hquad : ∀ h : EuclideanSpace ℝ (Fin k),
        ‖(f : 𝓢(ℝ, ℂ)) ‖h‖ - (f : 𝓢(ℝ, ℂ)) 0‖ ≤ M * ‖h‖ ^ 2 := fun h ↦ by
      have hid : (f : 𝓢(ℝ, ℂ)) ‖h‖ - (f : 𝓢(ℝ, ℂ)) 0 =
          ((‖h‖ : ℂ) ^ 2) * ∫ u in (0 : ℝ)..1, (u : ℂ) * g (‖h‖ * u) := by
        rw [← mul_integral_deriv_mul_eq (f : 𝓢(ℝ, ℂ)) ‖h‖]
        have hint_eq : (fun u : ℝ ↦ deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (‖h‖ * u)) =
            fun u : ℝ ↦ (‖h‖ : ℂ) * ((u : ℂ) * g (‖h‖ * u)) := funext fun u ↦ by
          rw [← mul_evenDerivDivCLM_apply f (‖h‖ * u)]
          push_cast; ring
        rw [hint_eq, intervalIntegral.integral_const_mul]
        ring
      rw [hid, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h),
        mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖h‖)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun u hu ↦ ?_).trans_eq
        (by simp)
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      calc u * ‖g (‖h‖ * u)‖ ≤ 1 * ‖g (‖h‖ * u)‖ := by gcongr; exact hu.2
        _ = ‖g (‖h‖ * u)‖ := one_mul _
        _ ≤ M := by simpa [M] using g.le_seminorm ℂ 0 0 (‖h‖ * u)
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin k))
      (div_pos hε (by positivity : (0 : ℝ) < M + 1))] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    simp only [zero_add, zero_apply, sub_zero, norm_zero]
    have hMh : M * ‖h‖ ≤ (M + 1) * (ε / (M + 1)) :=
      mul_le_mul (by linarith) hh.le (norm_nonneg h) (by positivity)
    calc ‖(f : 𝓢(ℝ, ℂ)) ‖h‖ - (f : 𝓢(ℝ, ℂ)) 0‖
        ≤ M * ‖h‖ ^ 2 := hquad h
      _ = (M * ‖h‖) * ‖h‖ := by ring
      _ ≤ ((M + 1) * (ε / (M + 1))) * ‖h‖ := mul_le_mul_of_nonneg_right hMh (norm_nonneg h)
      _ = ε * ‖h‖ := by rw [mul_div_cancel₀ _ (by positivity)]
  · have hcomp := (((f : 𝓢(ℝ, ℂ)).hasDerivAt ‖x‖).hasFDerivAt).comp x
      (hasFDerivAt_norm_of_ne_zero hx)
    have hlin : (ContinuousLinearMap.toSpanSingleton ℝ
          (deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ‖x‖)).comp (‖x‖⁻¹ • innerSL ℝ x) =
        (innerSL ℝ x).smulRight ((evenDerivDivCLM f : 𝓢(ℝ, ℂ)) ‖x‖) := by
      have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply ℝ,
        ← mul_evenDerivDivCLM_apply f ‖x‖, Complex.real_smul, smul_eq_mul]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hx0]
    rwa [hlin] at hcomp

private def radialGradBilin (k : ℕ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] ℂ →L[ℝ] (EuclideanSpace ℝ (Fin k) →L[ℝ] ℂ) :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin k)) ℂ).comp (innerSL ℝ)

private lemma contDiff_radial : ∀ (r k : ℕ) (f : evenSchwartzSubmodule),
    ContDiff ℝ (r : ℕ) (fun x : EuclideanSpace ℝ (Fin k) ↦ (f : 𝓢(ℝ, ℂ)) ‖x‖)
  | 0, _, f => contDiff_zero.mpr ((f : 𝓢(ℝ, ℂ)).continuous.comp continuous_norm)
  | r + 1, k, f => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_radial k f x).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
    have hfderiv : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin k) ↦ (f : 𝓢(ℝ, ℂ)) ‖x‖) =
        fun x ↦ radialGradBilin k x ((evenDerivDivCLM f : 𝓢(ℝ, ℂ)) ‖x‖) :=
      funext fun x ↦ (hasFDerivAt_radial k f x).fderiv
    rw [hfderiv]
    exact ((radialGradBilin k).contDiff.comp contDiff_id).clm_apply
      (contDiff_radial r k (evenDerivDivCLM f))

private lemma norm_iteratedFDeriv_id_le (k i : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    ‖iteratedFDeriv ℝ i (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) x‖ ≤
      if i = 0 then ‖x‖ else if i = 1 then 1 else 0 := by
  rcases i with _ | _ | j
  · simp
  · simp only [zero_add, one_ne_zero, ↓reduceIte]
    rw [norm_iteratedFDeriv_one, fderiv_id]
    exact ContinuousLinearMap.norm_id_le
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h : ‖iteratedFDeriv ℝ (j + 1)
        (fderiv ℝ (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))) x‖ =
        ‖iteratedFDeriv ℝ (j + 2)
          (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) x‖ :=
      norm_iteratedFDeriv_fderiv
    rw [← h, show fderiv ℝ (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) =
        fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) from funext fun _ ↦ fderiv_id]
    simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]

private lemma seminorm_finset_sup_comp_clm_bound (L : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))
    (s' : Finset (ℕ × ℕ)) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ g : 𝓢(ℝ, ℂ),
      (s'.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (L g) ≤
        C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g := by
  classical
  induction s' using Finset.induction_on with
  | empty =>
    refine ⟨∅, 0, le_rfl, fun g ↦ ?_⟩
    simp
  | insert a t _ ih =>
    obtain ⟨st, Ct, hCt, ht⟩ := ih
    let qa : Seminorm ℂ 𝓢(ℝ, ℂ) := (schwartzSeminormFamily ℂ ℝ ℂ a).comp L.toLinearMap
    have hqa : Continuous qa :=
      ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm a).comp L.continuous
    obtain ⟨sa, Ca, -, hCa⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) qa hqa
    let s : Finset (ℕ × ℕ) := sa ∪ st
    refine ⟨s, (Ca : ℝ) + Ct, add_nonneg Ca.2 hCt, fun g ↦ ?_⟩
    have hsa : (sa.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g ≤
        (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g :=
      Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) g
    have hst : (st.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g ≤
        (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g :=
      Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) g
    have hga : schwartzSeminormFamily ℂ ℝ ℂ a (L g) ≤
        (Ca : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g := by
      have h1 : schwartzSeminormFamily ℂ ℝ ℂ a (L g) ≤
          (Ca : ℝ) * (sa.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g := by
        simpa [qa, NNReal.smul_def] using hCa g
      exact h1.trans (mul_le_mul_of_nonneg_left hsa Ca.2)
    have hgt : (t.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (L g) ≤
        Ct * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g :=
      (ht g).trans (mul_le_mul_of_nonneg_left hst hCt)
    have h0a : 0 ≤ (Ca : ℝ) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g :=
      mul_nonneg Ca.2 (apply_nonneg _ _)
    have h0t : 0 ≤ Ct * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) g :=
      mul_nonneg hCt (apply_nonneg _ _)
    rw [Finset.sup_insert, Seminorm.sup_apply, add_mul]
    exact max_le (hga.trans (by linarith)) (hgt.trans (by linarith))

private lemma seminorm_radial_bound : ∀ (r k n : ℕ),
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (f : evenSchwartzSubmodule) (x : EuclideanSpace ℝ (Fin k)),
        ‖x‖ ^ n * ‖iteratedFDeriv ℝ r
          (fun y : EuclideanSpace ℝ (Fin k) ↦ (f : 𝓢(ℝ, ℂ)) ‖y‖) x‖ ≤
          C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ))
  | 0, k, n => by
    refine ⟨{(n, 0)}, 1, zero_le_one, fun f x ↦ ?_⟩
    rw [Finset.sup_singleton, one_mul, SchwartzMap.schwartzSeminormFamily_apply,
      norm_iteratedFDeriv_zero]
    have hnorm : ‖x‖ ^ n * ‖(f : 𝓢(ℝ, ℂ)) ‖x‖‖ =
        ‖‖x‖‖ ^ n * ‖iteratedFDeriv ℝ 0 ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ‖x‖‖ := by
      rw [Real.norm_of_nonneg (norm_nonneg x), norm_iteratedFDeriv_zero]
    rw [hnorm]
    exact (f : 𝓢(ℝ, ℂ)).le_seminorm ℂ n 0 ‖x‖
  | r + 1, k, n => by
    let L : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := hadamardExtCLM.comp (SchwartzMap.derivCLM ℂ ℂ)
    obtain ⟨s₀, C₀, hC₀, h₀⟩ := seminorm_radial_bound r k (n + 1)
    obtain ⟨s₁, C₁, hC₁, h₁⟩ := seminorm_radial_bound (r - 1) k n
    obtain ⟨t₀, D₀, hD₀, hd₀⟩ := seminorm_finset_sup_comp_clm_bound L s₀
    obtain ⟨t₁, D₁, hD₁, hd₁⟩ := seminorm_finset_sup_comp_clm_bound L s₁
    let s : Finset (ℕ × ℕ) := t₀ ∪ t₁
    let C : ℝ := ‖radialGradBilin k‖ * (C₀ * D₀ + (r : ℝ) * (C₁ * D₁))
    refine ⟨s, C, by positivity, fun f x ↦ ?_⟩
    let F : EuclideanSpace ℝ (Fin k) → ℂ := fun y ↦ (f : 𝓢(ℝ, ℂ)) ‖y‖
    let G : EuclideanSpace ℝ (Fin k) → ℂ := fun y ↦ (evenDerivDivCLM f : 𝓢(ℝ, ℂ)) ‖y‖
    let idE : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := id
    have hfderiv : fderiv ℝ F = fun y ↦ radialGradBilin k y (G y) :=
      funext fun y ↦ (hasFDerivAt_radial k f y).fderiv
    have hle1 : ‖iteratedFDeriv ℝ (r + 1) F x‖ ≤
        ‖radialGradBilin k‖ * ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i idE x‖ * ‖iteratedFDeriv ℝ (r - i) G x‖ := by
      rw [← norm_iteratedFDeriv_fderiv, hfderiv]
      exact (radialGradBilin k).norm_iteratedFDeriv_le_of_bilinear contDiff_id
        (contDiff_radial r k (evenDerivDivCLM f)) x le_rfl
    have hsup₀ : (t₀.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)) ≤
        (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)) :=
      Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) (f : 𝓢(ℝ, ℂ))
    have hsup₁ : (t₁.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)) ≤
        (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)) :=
      Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) (f : 𝓢(ℝ, ℂ))
    have hsum_bound : ‖x‖ ^ n * (∑ i ∈ Finset.range (r + 1),
        (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i idE x‖ * ‖iteratedFDeriv ℝ (r - i) G x‖) ≤
        (C₀ * D₀ + (r : ℝ) * (C₁ * D₁)) *
          (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)) := by
      rw [Finset.mul_sum]
      rcases r with _ | r'
      · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
          Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
        have hid0 : ‖iteratedFDeriv ℝ 0 idE x‖ = ‖x‖ := by simp [idE]
        rw [hid0, ← mul_assoc, ← pow_succ]
        exact (h₀ (evenDerivDivCLM f) x).trans
          ((mul_le_mul_of_nonneg_left (by simpa [coe_evenDerivDivCLM_eq_ext, L] using hd₀ f.1)
            hC₀).trans (by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hsup₀ (mul_nonneg hC₀ hD₀)))
      · rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : ∑ m ∈ Finset.range r',
            ‖x‖ ^ n * (((r' + 1).choose (m + 2) : ℝ) * ‖iteratedFDeriv ℝ (m + 2) idE x‖ *
              ‖iteratedFDeriv ℝ (r' + 1 - (m + 2)) G x‖) ≤ 0 := by
          refine Finset.sum_nonpos fun m _ ↦ ?_
          have hidm := norm_iteratedFDeriv_id_le k (m + 2) x
          simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
            Nat.reduceEqDiff] at hidm
          have h0 : ‖iteratedFDeriv ℝ (m + 2) idE x‖ = 0 :=
            le_antisymm hidm (norm_nonneg _)
          simp [h0]
        have hterm0 : ‖x‖ ^ n * (((r' + 1).choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 idE x‖ *
            ‖iteratedFDeriv ℝ (r' + 1 - 0) G x‖) ≤
            (C₀ * D₀) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)) := by
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero, idE,
            id_eq, Nat.sub_zero, ← mul_assoc, ← pow_succ]
          exact (h₀ (evenDerivDivCLM f) x).trans
            ((mul_le_mul_of_nonneg_left (by simpa [coe_evenDerivDivCLM_eq_ext, L] using hd₀ f.1)
              hC₀).trans (by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hsup₀ (mul_nonneg hC₀ hD₀)))
        have hterm1 : ‖x‖ ^ n * (((r' + 1).choose 1 : ℝ) * ‖iteratedFDeriv ℝ 1 idE x‖ *
            ‖iteratedFDeriv ℝ (r' + 1 - 1) G x‖) ≤
            ((r' + 1 : ℕ) : ℝ) * (C₁ * D₁) *
              (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)) := by
          simp only [Nat.choose_one_right]
          have hid1 : ‖iteratedFDeriv ℝ 1 idE x‖ ≤ 1 := by
            simpa [idE] using norm_iteratedFDeriv_id_le k 1 x
          have hle_id : ‖x‖ ^ n * (((r' + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 1 idE x‖ *
              ‖iteratedFDeriv ℝ r' G x‖) ≤
              ((r' + 1 : ℕ) : ℝ) * (‖x‖ ^ n * ‖iteratedFDeriv ℝ r' G x‖) := by
            calc ‖x‖ ^ n * (((r' + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 1 idE x‖ *
                  ‖iteratedFDeriv ℝ r' G x‖)
                ≤ ‖x‖ ^ n * (((r' + 1 : ℕ) : ℝ) * 1 * ‖iteratedFDeriv ℝ r' G x‖) := by gcongr
              _ = ((r' + 1 : ℕ) : ℝ) * (‖x‖ ^ n * ‖iteratedFDeriv ℝ r' G x‖) := by ring
          refine hle_id.trans ?_
          have hG1 : ‖x‖ ^ n * ‖iteratedFDeriv ℝ r' G x‖ ≤
              (C₁ * D₁) * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)) :=
            (h₁ (evenDerivDivCLM f) x).trans
              ((mul_le_mul_of_nonneg_left (by simpa [coe_evenDerivDivCLM_eq_ext, L] using hd₁ f.1)
                hC₁).trans (by
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hsup₁ (mul_nonneg hC₁ hD₁)))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hG1 (Nat.cast_nonneg _)
        linarith
    calc ‖x‖ ^ n * ‖iteratedFDeriv ℝ (r + 1) F x‖
        ≤ ‖x‖ ^ n * (‖radialGradBilin k‖ * ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i idE x‖ *
              ‖iteratedFDeriv ℝ (r - i) G x‖) := by gcongr
      _ = ‖radialGradBilin k‖ * (‖x‖ ^ n * ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i idE x‖ *
              ‖iteratedFDeriv ℝ (r - i) G x‖) := by ring
      _ ≤ ‖radialGradBilin k‖ * ((C₀ * D₀ + (r : ℝ) * (C₁ * D₁)) *
            (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ))) := by gcongr
      _ = C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)) := by rw [← mul_assoc]

private def evenPartSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] evenSchwartzSubmodule :=
  ((2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) +
      (reflectSchwartzCLE ℝ).toContinuousLinearMap)).codRestrict
    evenSchwartzSubmodule fun g ↦ mem_evenSchwartzSubmodule_iff.mpr fun t ↦ by simp [add_comm]

private lemma evenPartSchwartzCLM_eq_self (f : evenSchwartzSubmodule) :
    evenPartSchwartzCLM (f : 𝓢(ℝ, ℂ)) = f := by
  ext t
  change (2⁻¹ : ℂ) * ((f : 𝓢(ℝ, ℂ)) t + (f : 𝓢(ℝ, ℂ)) (-t)) = (f : 𝓢(ℝ, ℂ)) t
  rw [f.2 t, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]

private def radialExtCLM (k : ℕ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  SchwartzMap.mkCLM
    (fun g x ↦ ((evenPartSchwartzCLM g : evenSchwartzSubmodule) : 𝓢(ℝ, ℂ)) ‖x‖)
    (fun g₁ g₂ x ↦ by simp [map_add])
    (fun c g x ↦ by simp [map_smul])
    (fun g ↦ contDiff_infty.mpr fun r ↦ contDiff_radial r k (evenPartSchwartzCLM g))
    (fun ⟨n, r⟩ ↦ by
      obtain ⟨s₀, C₀, hC₀, h₀⟩ := seminorm_radial_bound r k n
      let L : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := evenSchwartzSubmodule.subtypeL.comp evenPartSchwartzCLM
      obtain ⟨s, D, hD, hd⟩ := seminorm_finset_sup_comp_clm_bound L s₀
      refine ⟨s, C₀ * D, mul_nonneg hC₀ hD, fun g x ↦ ?_⟩
      exact (h₀ (evenPartSchwartzCLM g) x).trans
        ((mul_le_mul_of_nonneg_left (hd g) hC₀).trans_eq (mul_assoc _ _ _).symm))

/-- Continuous `ℂ`-linear radial lift `f ↦ (x ↦ f ‖x‖)` from even Schwartz functions on `ℝ` into
`𝓢(EuclideanSpace ℝ (Fin k), ℂ)`. -/
def radialSchwartzCLM (k : ℕ) :
    evenSchwartzSubmodule →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin k), ℂ) where
  toFun f :=
    { toFun := fun x ↦ (f : 𝓢(ℝ, ℂ)) ‖x‖
      smooth' := contDiff_infty.mpr fun r ↦ contDiff_radial r k f
      decay' := fun n r ↦ by
        obtain ⟨s, C, _, h⟩ := seminorm_radial_bound r k n
        exact ⟨C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (f : 𝓢(ℝ, ℂ)), h f⟩ }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  cont := by
    refine (((radialExtCLM k).comp evenSchwartzSubmodule.subtypeL).continuous).congr fun f ↦ ?_
    ext x
    change ((evenPartSchwartzCLM (f : 𝓢(ℝ, ℂ)) : evenSchwartzSubmodule) : 𝓢(ℝ, ℂ)) ‖x‖ =
      (f : 𝓢(ℝ, ℂ)) ‖x‖
    rw [evenPartSchwartzCLM_eq_self]

@[simp, grind =]
theorem radialSchwartzCLM_apply (k : ℕ) (f : evenSchwartzSubmodule)
    (x : EuclideanSpace ℝ (Fin k)) :
    radialSchwartzCLM k f x = (f : 𝓢(ℝ, ℂ)) ‖x‖ := by
  rfl

/-- Fréchet derivative of `radialSchwartzCLM k f` at every point `x` (including the origin). -/
theorem hasFDerivAt_radialSchwartzCLM (k : ℕ) (f : evenSchwartzSubmodule)
    (x : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (radialSchwartzCLM k f : EuclideanSpace ℝ (Fin k) → ℂ)
      ((innerSL ℝ x).smulRight (radialSchwartzCLM k (evenDerivDivCLM f) x)) x :=
  hasFDerivAt_radial k f x

/-- Directional derivative formula for a radial Schwartz function along `v`:
`∂_{v} (radialSchwartzCLM k f) x = ⟪x, v⟫_ℝ * radialSchwartzCLM k (evenDerivDivCLM f) x`. -/
theorem lineDerivOp_radialSchwartzCLM_apply (k : ℕ) (f : evenSchwartzSubmodule)
    (v x : EuclideanSpace ℝ (Fin k)) :
    LineDeriv.lineDerivOp v (radialSchwartzCLM k f) x =
      (⟪x, v⟫_ℝ : ℂ) * radialSchwartzCLM k (evenDerivDivCLM f) x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, (hasFDerivAt_radialSchwartzCLM k f x).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]

/-- Coordinate partial derivative formula for a radial Schwartz function:
`∂_{single i 1} (radialSchwartzCLM k f) x = x_i * radialSchwartzCLM k (evenDerivDivCLM f) x`. -/
theorem lineDerivOp_single_radialSchwartzCLM_apply (k : ℕ) (f : evenSchwartzSubmodule)
    (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) (radialSchwartzCLM k f) x =
      (x i : ℂ) * radialSchwartzCLM k (evenDerivDivCLM f) x := by
  rw [lineDerivOp_radialSchwartzCLM_apply, EuclideanSpace.inner_single_right]
  simp

/-- Every radial Schwartz function `radialSchwartzCLM k f` is even under negation on
`EuclideanSpace ℝ (Fin k)`. -/
theorem radialSchwartzCLM_neg_apply (k : ℕ) (f : evenSchwartzSubmodule)
    (x : EuclideanSpace ℝ (Fin k)) :
    radialSchwartzCLM k f (-x) = radialSchwartzCLM k f x := by
  simp

/-- `reflectSchwartzCLE` fixes every radial Schwartz function `radialSchwartzCLM k f`. -/
@[simp]
theorem reflectSchwartzCLE_radialSchwartzCLM (k : ℕ) (f : evenSchwartzSubmodule) :
    reflectSchwartzCLE (EuclideanSpace ℝ (Fin k)) (radialSchwartzCLM k f) =
      radialSchwartzCLM k f := by
  ext x; simp

/-- Applying the Fourier transform twice recovers any radial Schwartz function:
`𝓕 (𝓕 (radialSchwartzCLM k f)) = radialSchwartzCLM k f`. -/
theorem fourier_fourier_radialSchwartzCLM (k : ℕ) (f : evenSchwartzSubmodule) :
    𝓕 (𝓕 (radialSchwartzCLM k f)) = radialSchwartzCLM k f :=
  fourier_fourier_of_even (radialSchwartzCLM_neg_apply k f)

/-- In dimension `k = 1`, `radialSchwartzCLM 1 f` coincides with `SchwartzMap.realToFin1CLE f`. -/
theorem radialSchwartzCLM_one_eq_realToFin1CLE (f : evenSchwartzSubmodule) :
    radialSchwartzCLM 1 f = SchwartzMap.realToFin1CLE (f : 𝓢(ℝ, ℂ)) := by
  ext x
  rw [radialSchwartzCLM_apply, SchwartzMap.realToFin1CLE_apply]
  have hnorm : ‖x‖ = |x 0| := by
    simpa [Real.norm_eq_abs] using (EuclideanSpace.finOneEquivReal.norm_map x).symm
  rw [hnorm, evenSchwartzSubmodule_apply_abs]

end RadialSchwartzLift

/-! ### 4. Odd-Part Hadamard-Radial Operator and Fourier Derivative Identity -/

section OddPartHadamardRadial

/-- Continuous `ℂ`-linear operator sending `f ∈ 𝓢(ℝ, ℂ)` to `t ↦ f t - f (-t)` in
`vanishingZeroSubmodule`. -/
def oddDiffVanishingCLM : 𝓢(ℝ, ℂ) →L[ℂ] vanishingZeroSubmodule :=
  (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) -
    (reflectSchwartzCLE ℝ).toContinuousLinearMap).codRestrict
      vanishingZeroSubmodule fun f ↦ by simp

/-- Definitional unfolding of `oddDiffVanishingCLM`. -/
theorem oddDiffVanishingCLM_def :
    oddDiffVanishingCLM =
      (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) -
        (reflectSchwartzCLE ℝ).toContinuousLinearMap).codRestrict
          vanishingZeroSubmodule (fun f ↦ by simp) := by
  rfl

/-- Underlying Schwartz function of `oddDiffVanishingCLM f`. -/
theorem coe_oddDiffVanishingCLM (f : 𝓢(ℝ, ℂ)) :
    (oddDiffVanishingCLM f : 𝓢(ℝ, ℂ)) = f - reflectSchwartzCLE ℝ f := by
  rfl

@[simp, grind =]
theorem oddDiffVanishingCLM_apply (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (oddDiffVanishingCLM f : 𝓢(ℝ, ℂ)) t = f t - f (-t) := by
  rfl

/-- `oddDiffVanishingCLM f` is an odd Schwartz function on `ℝ`. -/
theorem oddDiffVanishingCLM_neg_apply (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (oddDiffVanishingCLM f : 𝓢(ℝ, ℂ)) (-t) = -(oddDiffVanishingCLM f : 𝓢(ℝ, ℂ)) t := by
  simp

/-- Continuous `ℂ`-linear operator sending `f ∈ 𝓢(ℝ, ℂ)` to the even Schwartz function `g`
satisfying `(t : ℂ) * g t = f t - f (-t)` for all `t : ℝ`. -/
def oddPartEvenFactorCLM : 𝓢(ℝ, ℂ) →L[ℂ] evenSchwartzSubmodule :=
  (hadamardCLM.comp oddDiffVanishingCLM).codRestrict evenSchwartzSubmodule fun f ↦
    mem_evenSchwartzSubmodule_iff.mpr fun t ↦
      hadamardCLM_neg_of_odd (oddDiffVanishingCLM_neg_apply f) t

/-- Definitional unfolding of `oddPartEvenFactorCLM`. -/
theorem oddPartEvenFactorCLM_def :
    oddPartEvenFactorCLM =
      (hadamardCLM.comp oddDiffVanishingCLM).codRestrict evenSchwartzSubmodule (fun f ↦
        mem_evenSchwartzSubmodule_iff.mpr fun t ↦
          hadamardCLM_neg_of_odd (oddDiffVanishingCLM_neg_apply f) t) := by
  rfl

/-- Underlying Schwartz function of `oddPartEvenFactorCLM f`. -/
theorem coe_oddPartEvenFactorCLM (f : 𝓢(ℝ, ℂ)) :
    (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) = hadamardCLM (oddDiffVanishingCLM f) := by
  rfl

/-- Pointwise factorization `(t : ℂ) * (oddPartEvenFactorCLM f) t = f t - f (-t)` on `ℝ`. -/
theorem mul_oddPartEvenFactorCLM_apply (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (t : ℂ) * (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) t = f t - f (-t) := by
  rw [coe_oddPartEvenFactorCLM, mul_hadamardCLM_apply, oddDiffVanishingCLM_apply]

/-- Away from `0`, `(oddPartEvenFactorCLM f) t = (f t - f (-t)) / t`. -/
theorem oddPartEvenFactorCLM_apply_of_ne_zero (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : t ≠ 0) :
    (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) t = (f t - f (-t)) / (t : ℂ) := by
  rw [coe_oddPartEvenFactorCLM, hadamardCLM_apply_of_ne_zero _ ht, oddDiffVanishingCLM_apply]

@[simp]
theorem oddPartEvenFactorCLM_zero_apply (f : 𝓢(ℝ, ℂ)) :
    (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) 0 = 2 * deriv (f : ℝ → ℂ) 0 := by
  rw [coe_oddPartEvenFactorCLM, hadamardCLM_zero_apply]
  have hcoe : ((oddDiffVanishingCLM f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      (f : ℝ → ℂ) - fun s : ℝ ↦ f (-s) := by
    ext s; simp
  have hd_neg : DifferentiableAt ℝ (fun s : ℝ ↦ f (-s)) 0 :=
    (f.differentiableAt (x := -0)).comp 0 differentiableAt_id.neg
  rw [hcoe, deriv_sub (f.differentiableAt (x := 0)) hd_neg, deriv_comp_neg, neg_zero]
  ring

/-- `oddPartEvenFactorCLM f` is an even Schwartz function on `ℝ`. -/
theorem oddPartEvenFactorCLM_neg_apply (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) (-t) = (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) t :=
  (oddPartEvenFactorCLM f).2 t

/-- Continuous `ℂ`-linear operator sending `f ∈ 𝓢(ℝ, ℂ)` to the radial Schwartz function
`G(x) = g(‖x‖)` on `EuclideanSpace ℝ (Fin k)` where `t * g(t) = f(t) - f(-t)`. -/
def oddPartRadialCLM (k : ℕ) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  (radialSchwartzCLM k).comp oddPartEvenFactorCLM

/-- Definitional unfolding of `oddPartRadialCLM`. -/
theorem oddPartRadialCLM_def (k : ℕ) :
    oddPartRadialCLM k = (radialSchwartzCLM k).comp oddPartEvenFactorCLM := by
  rfl

@[simp, grind =]
theorem oddPartRadialCLM_apply (k : ℕ) (f : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin k)) :
    oddPartRadialCLM k f x = (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) ‖x‖ := by
  rfl

/-- Evaluation of `oddPartRadialCLM k f` at the origin equals `2 * deriv f 0`. -/
theorem oddPartRadialCLM_zero (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    oddPartRadialCLM k f 0 = 2 * deriv (f : ℝ → ℂ) 0 := by
  simp

/-- Radial factorization `(‖x‖ : ℂ) * oddPartRadialCLM k f x = f ‖x‖ - f (-‖x‖)`. -/
theorem norm_mul_oddPartRadialCLM_apply (k : ℕ) (f : 𝓢(ℝ, ℂ))
    (x : EuclideanSpace ℝ (Fin k)) :
    (‖x‖ : ℂ) * oddPartRadialCLM k f x = f ‖x‖ - f (-‖x‖) := by
  rw [oddPartRadialCLM_apply, mul_oddPartEvenFactorCLM_apply]

/-- Away from the origin, `oddPartRadialCLM k f x = (f ‖x‖ - f (-‖x‖)) / ‖x‖`. -/
theorem oddPartRadialCLM_apply_of_ne_zero (k : ℕ) (f : 𝓢(ℝ, ℂ))
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ≠ 0) :
    oddPartRadialCLM k f x = (f ‖x‖ - f (-‖x‖)) / (‖x‖ : ℂ) := by
  rw [oddPartRadialCLM_apply, oddPartEvenFactorCLM_apply_of_ne_zero f (norm_ne_zero_iff.mpr hx)]

/-- Every `oddPartRadialCLM k f` is even under negation on `EuclideanSpace ℝ (Fin k)`. -/
theorem oddPartRadialCLM_neg_apply (k : ℕ) (f : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin k)) :
    oddPartRadialCLM k f (-x) = oddPartRadialCLM k f x := by
  simp

/-- Applying the Fourier transform twice recovers `oddPartRadialCLM k f`. -/
theorem fourier_fourier_oddPartRadialCLM (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    𝓕 (𝓕 (oddPartRadialCLM k f)) = oddPartRadialCLM k f :=
  fourier_fourier_radialSchwartzCLM k (oddPartEvenFactorCLM f)

/-- First derivative of `𝓕 (oddPartEvenFactorCLM f)` in `𝓢(ℝ, ℂ)` equals
`-2πi • (𝓕 f - reflectSchwartzCLE ℝ (𝓕 f))`. -/
theorem deriv_fourier_oddPartEvenFactorCLM_eq (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.derivCLM ℂ ℂ (𝓕 (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ))) =
      (-2 * (Real.pi : ℂ) * Complex.I) • (𝓕 f - reflectSchwartzCLE ℝ (𝓕 f)) := by
  let g : 𝓢(ℝ, ℂ) := oddPartEvenFactorCLM f
  have hline : SchwartzMap.derivCLM ℂ ℂ (𝓕 g) = ∂_{(1 : ℝ)} (𝓕 g) := by
    ext t
    rw [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      fderiv_apply_one_eq_deriv]
  have hsmul : SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) g = f - reflectSchwartzCLE ℝ f := by
    have htg : (inner ℝ · (1 : ℝ) : ℝ → ℝ).HasTemperateGrowth := by fun_prop
    ext t
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, real_inner_comm, Real.inner_apply, one_mul,
      Complex.real_smul, mul_oddPartEvenFactorCLM_apply, sub_apply, reflectSchwartzCLE_apply]
  rw [hline, SchwartzMap.lineDerivOp_fourier_eq, hsmul, FourierTransform.fourier_smul,
    sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
    fourier_reflectSchwartzCLE, ← sub_eq_add_neg]
  ext t
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Higher derivatives of the Fourier transform of `oddPartEvenFactorCLM f` expressed in terms of
`𝓕 f` and its reflected derivatives:
`(𝓕 g)^{(j + 1)}(t) = -2πi ((𝓕 f)^{(j)}(t) - (-1)^j (𝓕 f)^{(j)}(-t))`. -/
theorem iteratedDeriv_fourier_oddPartEvenFactorCLM (f : 𝓢(ℝ, ℂ)) (j : ℕ) (t : ℝ) :
    iteratedDeriv (j + 1) ((𝓕 (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t =
      -2 * (Real.pi : ℂ) * Complex.I *
        (iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t -
          (-1 : ℂ) ^ j * iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-t)) := by
  let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I
  let hf : 𝓢(ℝ, ℂ) := 𝓕 f
  let hg : 𝓢(ℝ, ℂ) := 𝓕 (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ))
  have hd : deriv (hg : ℝ → ℂ) = fun s : ℝ ↦ c * (((hf : ℝ → ℂ) - fun u : ℝ ↦ hf (-u)) s) := by
    ext s
    rw [← SchwartzMap.derivCLM_apply ℂ hg]
    change (SchwartzMap.derivCLM ℂ ℂ (𝓕 (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)))) s = _
    rw [deriv_fourier_oddPartEvenFactorCLM_eq]
    simp [c, hf]
  have hdiff : ContDiff ℝ (j : ℕ) (fun s : ℝ ↦ hf (-s)) :=
    (hf.smooth ⊤).comp contDiff_neg |>.of_le (by exact_mod_cast le_top)
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field,
    iteratedDeriv_sub ((hf.smooth ⊤).of_le (by exact_mod_cast le_top) |>.contDiffAt)
      hdiff.contDiffAt,
    iteratedDeriv_comp_neg j (hf : ℝ → ℂ) t, Complex.real_smul]
  push_cast
  rfl

/-- At `t = 0` for odd `j`, `(𝓕 (oddPartEvenFactorCLM f))^{(j + 1)}(0) = -4πi (𝓕 f)^{(j)}(0)`. -/
theorem iteratedDeriv_fourier_oddPartEvenFactorCLM_zero_of_odd (f : 𝓢(ℝ, ℂ)) {j : ℕ}
    (hj : Odd j) :
    iteratedDeriv (j + 1) ((𝓕 (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 =
      -4 * (Real.pi : ℂ) * Complex.I * iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
  rw [iteratedDeriv_fourier_oddPartEvenFactorCLM, hj.neg_one_pow, neg_zero]
  ring

end OddPartHadamardRadial

/-! ### 5. Canonical Non-Vacuity and Benchmark Witnesses -/

section Witnesses

/-- The standard Gaussian `t ↦ exp(-t^2)` belongs to `evenSchwartzSubmodule`. -/
theorem gaussian_mem_evenSchwartzSubmodule :
    SchwartzMap.gaussian (V := ℝ) (b := 1) (by simp) ∈ evenSchwartzSubmodule :=
  mem_evenSchwartzSubmodule_iff.mpr fun t ↦ by simp

/-- Applying `radialSchwartzCLM k` to the one-dimensional Gaussian `t ↦ exp(-t^2)` recovers the
`k`-dimensional Schwartz Gaussian `x ↦ exp(-‖x‖^2)`, which is nonzero (`= 1` at `0`). -/
theorem radialSchwartzCLM_gaussian (k : ℕ) :
    radialSchwartzCLM k ⟨SchwartzMap.gaussian (V := ℝ) (b := 1) (by simp),
        gaussian_mem_evenSchwartzSubmodule⟩ =
      SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin k)) (b := 1) (by simp) := by
  ext x
  simp

/-- The Dirac mass `δ_0` on `ℝ` is a nonzero even tempered distribution. -/
theorem isEvenTempered_delta_zero :
    IsEvenTempered (TemperedDistribution.delta (0 : ℝ) : 𝓢'(ℝ, ℂ)) := fun φ ↦ by
  simp

/-- The derivative `δ'_0` of the Dirac mass at the origin on `ℝ` is an odd tempered distribution. -/
theorem isOddTempered_derivCLM_delta_zero :
    IsOddTempered (TemperedDistribution.derivCLM ℂ (TemperedDistribution.delta (0 : ℝ))) := by
  intro φ
  simp only [TemperedDistribution.derivCLM_apply_apply, map_neg,
    TemperedDistribution.delta_apply, SchwartzMap.derivCLM_apply]
  have hcoe : (reflectSchwartzCLE ℝ φ : ℝ → ℂ) = fun s : ℝ ↦ φ (-s) := by ext s; rfl
  rw [hcoe, deriv_comp_neg, neg_zero, neg_neg]

/-- The derivative `δ'_0` of the Dirac mass at the origin on `ℝ` is nonzero. -/
theorem derivCLM_delta_zero_ne_zero :
    (TemperedDistribution.derivCLM ℂ (TemperedDistribution.delta (0 : ℝ)) : 𝓢'(ℝ, ℂ)) ≠ 0 := by
  intro h0
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := 1) (by simp)
  have htg : (fun t : ℝ ↦ (t : ℂ)).HasTemperateGrowth := Complex.hasTemperateGrowth_ofReal
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ)) g
  have hval := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T φ) h0
  simp only [zero_apply, TemperedDistribution.derivCLM_apply_apply,
    map_neg, TemperedDistribution.delta_apply, SchwartzMap.derivCLM_apply] at hval
  have hcoe : (φ : ℝ → ℂ) = fun t : ℝ ↦ (t : ℂ) * g t :=
    funext fun t ↦ SchwartzMap.smulLeftCLM_apply_apply htg g t
  have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * g t) (1 * g 0 + (0 : ℂ) * deriv (g : ℝ → ℂ) 0) 0 :=
    (Complex.ofRealCLM.hasDerivAt).mul (g.hasDerivAt 0)
  have hg0 : g 0 = 1 := by simp [g]
  rw [hcoe, hd.deriv, hg0] at hval
  norm_num at hval

/-- Any antisymmetric pair of Dirac masses `δ_a - δ_{-a}` on `ℝ` is an odd tempered distribution. -/
theorem isOddTempered_delta_sub_delta_neg (a : ℝ) :
    IsOddTempered
      ((TemperedDistribution.delta a : 𝓢'(ℝ, ℂ)) - TemperedDistribution.delta (-a)) := fun φ ↦ by
  simp

end Witnesses

end Papers.arxiv_2002_02324

end
