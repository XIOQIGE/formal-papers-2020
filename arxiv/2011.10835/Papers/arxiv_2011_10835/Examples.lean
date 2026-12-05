module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Ferrari, Isabella Furci, Stefano
   Serra-Capizzano, "Multilevel symmetrized Toeplitz structures and spectral distribution
   results for the related matrix-sequences", arXiv:2011.10835,
   https://arxiv.org/abs/2011.10835v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10835.Further

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Analytical Examples and Sampling Grids

This module formalizes the mathematical definitions, exact Fourier coefficients, stencil identities,
piecewise periodic extensions, and asymptotic spectral distribution statements of Section 5
(, lines 538–715) of Paola Ferrari, Isabella Furci, and Stefano
Serra-Capizzano, *Multilevel symmetrized Toeplitz structures and spectral distribution results for
the related matrix-sequences* (`arXiv:2011.10835v1`).

## Main declarations

* **Bivariate sampling grids (`Papers.arxiv_2011_10835`)**:
  - `gammaGrid2D` (`_def`, `_apply_zero`, `_apply_one`, `gammaGrid2D_mem_posPiBox`,
    `gammaGrid2D_mem_symmSplitBox`, `gammaGrid2D_sub_twoPi_mem_symmSplitBox`) and `thetaGrid2D`
    (`_def`, `_apply_zero`, `_apply_one`, `thetaGrid2D_mem_fullTwoPiBox`).
* **Degree-`(2, 2)` bivariate trigonometric polynomial (`Papers.arxiv_2011_10835`)**:
  - `ex1Symbol` (`_def`, `_apply`), `stencilEx1` (`_def`),
    `isTrigPolyDeg_ex1Symbol`, `integrableOn_ex1Symbol`,
    `torusFourierCoeff_ex1Symbol_eq_stencil`, `hasRealFourierCoeffs_ex1Symbol`,
    `isSymm_antiIdentity_mul_multilevelToeplitz_ex1Symbol`, and
    `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex1Symbol`.
* **Separable bivariate trigonometric polynomial (`Papers.arxiv_2011_10835`)**:
  - `ex2Factor1`, `ex2Factor2`, `ex2Factors`, `ex2Symbol`, `ex2Symbol_eq_tensorProdFun`,
    `stencilColEx2`, `stencilRowEx2`, `correctedStencilEx2`, `correctedStencilEx2_eq_mul`,
    `isTrigPolyDeg_ex2Symbol`, `integrableOn_ex2Symbol`, `hasRealFourierCoeffs_ex2Symbol`,
    `torusFourierCoeff_ex2Symbol_1_1`, `torusFourierCoeff_ex2Symbol_neg_1_1`,
    `torusFourierCoeff_ex2Symbol_eq_stencil`, and
    `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex2Symbol`.
* **Non-polynomial separable symbol $\theta_1^2 \theta_2^2$
  (`Papers.arxiv_2011_10835`)**:
  - `thetaSq1D` (`_def`, `_apply`), `ex3Symbol` (`_def`, `_apply`),
    `ex3Symbol_eq_tensorProdFun`, `integrableOn_ex3Symbol`,
    `integrableOn_ex3Symbol_fullTwoPiBox`,
    `integrableOn_periodicExtendBox_ex3Symbol_fullTwoPiBox`,
    `fourierCoeff1D_thetaSq1D_zero`, `fourierCoeff1D_thetaSq1D_of_ne_zero`,
    `hasRealFourierCoeffs_thetaSq1D`, `hasRealFourierCoeffs_ex3Symbol`,
    `not_isTrigPolyDeg_ex3Symbol`, `multilevelToeplitz_ex3Symbol_ne_zero`,
    `periodicExtendBox_ex3Symbol_region1`, `periodicExtendBox_ex3Symbol_region2`,
    `periodicExtendBox_ex3Symbol_region3`, `periodicExtendBox_ex3Symbol_region4`, and
    `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex3Symbol`.

## Source correspondence

Corresponds to Section 5 (, lines 538–715) of
`multi_symm.tex` (`arXiv:2011.10835v1`):

* Grid definitions (, line 589, and , line 645):
  `gammaGrid2D` and `thetaGrid2D`.
* Example 5.1 (, Eqs.  and ,
  lines 557–605): `ex1Symbol`, `stencilEx1`, `torusFourierCoeff_ex1Symbol_eq_stencil`, and
  `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex1Symbol`.
* Example 5.2 (, Eqs.  and ,
  lines 607–658): `ex2Factor1`, `ex2Factor2`, `ex2Factors`, `ex2Symbol`, `stencilColEx2`,
  `stencilRowEx2`, `correctedStencilEx2`, `correctedStencilEx2_eq_mul`,
  `torusFourierCoeff_ex2Symbol_eq_stencil`, and
  `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex2Symbol`.
* Example 5.3 (, Eq. , lines 660–715): `thetaSq1D`,
  `ex3Symbol`, `fourierCoeff1D_thetaSq1D_zero`, `fourierCoeff1D_thetaSq1D_of_ne_zero`,
  `not_isTrigPolyDeg_ex3Symbol`, `multilevelToeplitz_ex3Symbol_ne_zero`, the four piecewise
  periodic formulas on `[0, 2\pi]^2`, and
  `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex3Symbol`.

## Formalization Notes

* By Discrepancy 1 in `Papers/arxiv_2011_10835/Errata.lean`, the stencil coefficients in Examples 1
  and 2 and the Fourier coefficients in Example 3 use the standard $-\iota$ Fourier integral
  `MeasureTheory.torusFourierCoeff` / `MeasureTheory.fourierCoeff1D`.
* By Discrepancy 3 in `Papers/arxiv_2011_10835/Errata.lean`, the Example 2 stencil uses
  `correctedStencilEx2` (with $(0, 2)$ entry $9$ and $(2, 2)$ entry $-3$).
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2011_10835

/-! ### 1. Bivariate Sampling Grids on `[-2π, 0]^2 ∪ [0, 2π]^2` and `[-2π, 2π]^2` -/

section SamplingGrids

/-- Positive-orthant grid point `γ_{j₁, j₂}^{(n₁, n₂)} = 2π (j₁ / (n₁/2 - 1), j₂ / (n₂ - 1))`
used to form the two-orthant grid `ξ_{j₁, j₂}^{(n₁, n₂)} = γ ∪ (γ - 2π)`. -/
def gammaGrid2D (n₁ n₂ j₁ j₂ : ℕ) : Fin 2 → ℝ :=
  ![2 * Real.pi * (j₁ : ℝ) / ((n₁ : ℝ) / 2 - 1),
    2 * Real.pi * (j₂ : ℝ) / ((n₂ : ℝ) - 1)]

/-- Definitional characterization of `gammaGrid2D`. -/
theorem gammaGrid2D_def (n₁ n₂ j₁ j₂ : ℕ) :
    gammaGrid2D n₁ n₂ j₁ j₂ =
      ![2 * Real.pi * (j₁ : ℝ) / ((n₁ : ℝ) / 2 - 1),
        2 * Real.pi * (j₂ : ℝ) / ((n₂ : ℝ) - 1)] := rfl

@[simp, grind =]
theorem gammaGrid2D_apply_zero (n₁ n₂ j₁ j₂ : ℕ) :
    gammaGrid2D n₁ n₂ j₁ j₂ 0 = 2 * Real.pi * (j₁ : ℝ) / ((n₁ : ℝ) / 2 - 1) := rfl

@[simp, grind =]
theorem gammaGrid2D_apply_one (n₁ n₂ j₁ j₂ : ℕ) :
    gammaGrid2D n₁ n₂ j₁ j₂ 1 = 2 * Real.pi * (j₂ : ℝ) / ((n₂ : ℝ) - 1) := rfl

/-- When `2 < n₁` is even, `1 < n₂`, `j₁ ≤ n₁ / 2 - 1`, and `j₂ ≤ n₂ - 1`, the grid point
`gammaGrid2D n₁ n₂ j₁ j₂` lies in `[0, 2π]^2`. -/
theorem gammaGrid2D_mem_posPiBox {n₁ n₂ j₁ j₂ : ℕ} (hn₁ : 2 < n₁) (heven : Even n₁)
    (hn₂ : 1 < n₂) (hj₁ : j₁ ≤ n₁ / 2 - 1) (hj₂ : j₂ ≤ n₂ - 1) :
    gammaGrid2D n₁ n₂ j₁ j₂ ∈ posPiBox 2 := by
  rw [mem_posPiBox_iff]
  obtain ⟨m, hm⟩ := heven
  have hm_ge : 2 ≤ m := by omega
  have hden₁_eq : (n₁ : ℝ) / 2 - 1 = (m : ℝ) - 1 := by
    have : (n₁ : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (show n₁ = 2 * m by omega)
    linarith
  have hden₁_pos : 0 < (n₁ : ℝ) / 2 - 1 := by
    rw [hden₁_eq]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hnum₁_le : (j₁ : ℝ) ≤ (n₁ : ℝ) / 2 - 1 := by
    rw [hden₁_eq]
    have : (j₁ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show j₁ + 1 ≤ m by omega)
    linarith
  have hden₂_pos : 0 < (n₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
    linarith
  have hnum₂_le : (j₂ : ℝ) ≤ (n₂ : ℝ) - 1 := by
    have : (j₂ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (show j₂ + 1 ≤ n₂ by omega)
    linarith
  intro i
  fin_cases i
  · change 0 ≤ gammaGrid2D n₁ n₂ j₁ j₂ 0 ∧ gammaGrid2D n₁ n₂ j₁ j₂ 0 ≤ 2 * Real.pi
    rw [gammaGrid2D_apply_zero]
    refine ⟨div_nonneg (by positivity [Real.pi_pos]) hden₁_pos.le, ?_⟩
    rw [div_le_iff₀ hden₁_pos]
    nlinarith [Real.pi_pos]
  · change 0 ≤ gammaGrid2D n₁ n₂ j₁ j₂ 1 ∧ gammaGrid2D n₁ n₂ j₁ j₂ 1 ≤ 2 * Real.pi
    rw [gammaGrid2D_apply_one]
    refine ⟨div_nonneg (by positivity [Real.pi_pos]) hden₂_pos.le, ?_⟩
    rw [div_le_iff₀ hden₂_pos]
    nlinarith [Real.pi_pos]

/-- Every positive-orthant grid point `gammaGrid2D n₁ n₂ j₁ j₂` lies in `symmSplitBox 2`. -/
theorem gammaGrid2D_mem_symmSplitBox {n₁ n₂ j₁ j₂ : ℕ} (hn₁ : 2 < n₁) (heven : Even n₁)
    (hn₂ : 1 < n₂) (hj₁ : j₁ ≤ n₁ / 2 - 1) (hj₂ : j₂ ≤ n₂ - 1) :
    gammaGrid2D n₁ n₂ j₁ j₂ ∈ symmSplitBox 2 := by
  have hpos := gammaGrid2D_mem_posPiBox hn₁ heven hn₂ hj₁ hj₂
  rw [mem_posPiBox_iff] at hpos
  rw [mem_symmSplitBox_iff]
  exact Or.inr hpos

/-- The shifted grid point `γ_{j₁, j₂}^{(n₁, n₂)} - 2π` lies in `[-2π, 0]^2 ⊆ symmSplitBox 2`. -/
theorem gammaGrid2D_sub_twoPi_mem_symmSplitBox {n₁ n₂ j₁ j₂ : ℕ} (hn₁ : 2 < n₁) (heven : Even n₁)
    (hn₂ : 1 < n₂) (hj₁ : j₁ ≤ n₁ / 2 - 1) (hj₂ : j₂ ≤ n₂ - 1) :
    (fun i : Fin 2 ↦ gammaGrid2D n₁ n₂ j₁ j₂ i - 2 * Real.pi) ∈ symmSplitBox 2 := by
  have hpos := gammaGrid2D_mem_posPiBox hn₁ heven hn₂ hj₁ hj₂
  rw [mem_posPiBox_iff] at hpos
  rw [mem_symmSplitBox_iff]
  refine Or.inl fun i ↦ ?_
  have hi := hpos i
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- Uniform grid point `θ_{(j₁, j₂)}^{(n₁, n₂)} = 4π (j₁ / (n₁ - 1), j₂ / (n₂ - 1)) - 2π`
over `[-2π, 2π]^2`. -/
def thetaGrid2D (n₁ n₂ j₁ j₂ : ℕ) : Fin 2 → ℝ :=
  ![4 * Real.pi * (j₁ : ℝ) / ((n₁ : ℝ) - 1) - 2 * Real.pi,
    4 * Real.pi * (j₂ : ℝ) / ((n₂ : ℝ) - 1) - 2 * Real.pi]

/-- Definitional characterization of `thetaGrid2D`. -/
theorem thetaGrid2D_def (n₁ n₂ j₁ j₂ : ℕ) :
    thetaGrid2D n₁ n₂ j₁ j₂ =
      ![4 * Real.pi * (j₁ : ℝ) / ((n₁ : ℝ) - 1) - 2 * Real.pi,
        4 * Real.pi * (j₂ : ℝ) / ((n₂ : ℝ) - 1) - 2 * Real.pi] := rfl

@[simp, grind =]
theorem thetaGrid2D_apply_zero (n₁ n₂ j₁ j₂ : ℕ) :
    thetaGrid2D n₁ n₂ j₁ j₂ 0 = 4 * Real.pi * (j₁ : ℝ) / ((n₁ : ℝ) - 1) - 2 * Real.pi := rfl

@[simp, grind =]
theorem thetaGrid2D_apply_one (n₁ n₂ j₁ j₂ : ℕ) :
    thetaGrid2D n₁ n₂ j₁ j₂ 1 = 4 * Real.pi * (j₂ : ℝ) / ((n₂ : ℝ) - 1) - 2 * Real.pi := rfl

/-- When `1 < n₁`, `1 < n₂`, `j₁ ≤ n₁ - 1`, and `j₂ ≤ n₂ - 1`, `thetaGrid2D n₁ n₂ j₁ j₂` lies
in `[-2π, 2π]^2` (`fullTwoPiBox 2`). -/
theorem thetaGrid2D_mem_fullTwoPiBox {n₁ n₂ j₁ j₂ : ℕ} (hn₁ : 1 < n₁) (hn₂ : 1 < n₂)
    (hj₁ : j₁ ≤ n₁ - 1) (hj₂ : j₂ ≤ n₂ - 1) :
    thetaGrid2D n₁ n₂ j₁ j₂ ∈ fullTwoPiBox 2 := by
  have hden₁_pos : 0 < (n₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
    linarith
  have hnum₁_le : (j₁ : ℝ) ≤ (n₁ : ℝ) - 1 := by
    have : (j₁ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast (show j₁ + 1 ≤ n₁ by omega)
    linarith
  have hden₂_pos : 0 < (n₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
    linarith
  have hnum₂_le : (j₂ : ℝ) ≤ (n₂ : ℝ) - 1 := by
    have : (j₂ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast (show j₂ + 1 ≤ n₂ by omega)
    linarith
  rw [mem_fullTwoPiBox_iff]
  intro i
  fin_cases i
  · change -2 * Real.pi ≤ thetaGrid2D n₁ n₂ j₁ j₂ 0 ∧ thetaGrid2D n₁ n₂ j₁ j₂ 0 ≤ 2 * Real.pi
    rw [thetaGrid2D_apply_zero]
    have hlo : 0 ≤ 4 * Real.pi * (j₁ : ℝ) / ((n₁ : ℝ) - 1) :=
      div_nonneg (by positivity [Real.pi_pos]) hden₁_pos.le
    have hhi : 4 * Real.pi * (j₁ : ℝ) / ((n₁ : ℝ) - 1) ≤ 4 * Real.pi := by
      rw [div_le_iff₀ hden₁_pos]
      nlinarith [Real.pi_pos]
    exact ⟨by linarith, by linarith⟩
  · change -2 * Real.pi ≤ thetaGrid2D n₁ n₂ j₁ j₂ 1 ∧ thetaGrid2D n₁ n₂ j₁ j₂ 1 ≤ 2 * Real.pi
    rw [thetaGrid2D_apply_one]
    have hlo : 0 ≤ 4 * Real.pi * (j₂ : ℝ) / ((n₂ : ℝ) - 1) :=
      div_nonneg (by positivity [Real.pi_pos]) hden₂_pos.le
    have hhi : 4 * Real.pi * (j₂ : ℝ) / ((n₂ : ℝ) - 1) ≤ 4 * Real.pi := by
      rw [div_le_iff₀ hden₂_pos]
      nlinarith [Real.pi_pos]
    exact ⟨by linarith, by linarith⟩

end SamplingGrids

/-! ### 2. Example 1: High-Degree Bivariate Trigonometric Polynomial -/

section Example1

/-- The degree-`(2, 2)` bivariate trigonometric polynomial `ex1Symbol` with `23` Fourier modes. -/
def ex1Symbol (θ : Fin 2 → ℝ) : ℂ :=
  5 + Complex.exp (Complex.I * θ 0) + Complex.exp (Complex.I * (2 * θ 0))
    - 3 * Complex.exp (Complex.I * (-θ 0)) + 2 * Complex.exp (Complex.I * (-2 * θ 0))
    + 2 * Complex.exp (Complex.I * θ 1) + Complex.exp (Complex.I * (2 * θ 1))
    - 2 * Complex.exp (Complex.I * (-θ 1)) + Complex.exp (Complex.I * (-2 * θ 1))
    + Complex.exp (Complex.I * (θ 0 + θ 1)) + 3 * Complex.exp (Complex.I * (θ 0 - θ 1))
    + 3 * Complex.exp (Complex.I * (-θ 0 + θ 1)) + 2 * Complex.exp (Complex.I * (-θ 0 - θ 1))
    + Complex.exp (Complex.I * (-2 * θ 0 + 2 * θ 1)) + Complex.exp (Complex.I * (θ 0 + 2 * θ 1))
    + 2 * Complex.exp (Complex.I * (-2 * θ 0 + θ 1))
    + 3 * Complex.exp (Complex.I * (2 * θ 0 + θ 1))
    + Complex.exp (Complex.I * (-2 * θ 0 - θ 1)) + Complex.exp (Complex.I * (2 * θ 0 - θ 1))
    + Complex.exp (Complex.I * (-2 * θ 0 - 2 * θ 1)) + Complex.exp (Complex.I * (-θ 0 - 2 * θ 1))
    + Complex.exp (Complex.I * (θ 0 - 2 * θ 1)) + Complex.exp (Complex.I * (2 * θ 0 - 2 * θ 1))

/-- Definitional characterization of `ex1Symbol`. -/
theorem ex1Symbol_def :
    ex1Symbol = fun θ : Fin 2 → ℝ ↦
      5 + Complex.exp (Complex.I * θ 0) + Complex.exp (Complex.I * (2 * θ 0))
        - 3 * Complex.exp (Complex.I * (-θ 0)) + 2 * Complex.exp (Complex.I * (-2 * θ 0))
        + 2 * Complex.exp (Complex.I * θ 1) + Complex.exp (Complex.I * (2 * θ 1))
        - 2 * Complex.exp (Complex.I * (-θ 1)) + Complex.exp (Complex.I * (-2 * θ 1))
        + Complex.exp (Complex.I * (θ 0 + θ 1)) + 3 * Complex.exp (Complex.I * (θ 0 - θ 1))
        + 3 * Complex.exp (Complex.I * (-θ 0 + θ 1)) + 2 * Complex.exp (Complex.I * (-θ 0 - θ 1))
        + Complex.exp (Complex.I * (-2 * θ 0 + 2 * θ 1)) + Complex.exp (Complex.I * (θ 0 + 2 * θ 1))
        + 2 * Complex.exp (Complex.I * (-2 * θ 0 + θ 1))
        + 3 * Complex.exp (Complex.I * (2 * θ 0 + θ 1))
        + Complex.exp (Complex.I * (-2 * θ 0 - θ 1)) + Complex.exp (Complex.I * (2 * θ 0 - θ 1))
        + Complex.exp (Complex.I * (-2 * θ 0 - 2 * θ 1))
        + Complex.exp (Complex.I * (-θ 0 - 2 * θ 1))
        + Complex.exp (Complex.I * (θ 0 - 2 * θ 1))
        + Complex.exp (Complex.I * (2 * θ 0 - 2 * θ 1)) := rfl

@[simp, grind =]
theorem ex1Symbol_apply (θ : Fin 2 → ℝ) :
    ex1Symbol θ =
      5 + Complex.exp (Complex.I * θ 0) + Complex.exp (Complex.I * (2 * θ 0))
        - 3 * Complex.exp (Complex.I * (-θ 0)) + 2 * Complex.exp (Complex.I * (-2 * θ 0))
        + 2 * Complex.exp (Complex.I * θ 1) + Complex.exp (Complex.I * (2 * θ 1))
        - 2 * Complex.exp (Complex.I * (-θ 1)) + Complex.exp (Complex.I * (-2 * θ 1))
        + Complex.exp (Complex.I * (θ 0 + θ 1)) + 3 * Complex.exp (Complex.I * (θ 0 - θ 1))
        + 3 * Complex.exp (Complex.I * (-θ 0 + θ 1)) + 2 * Complex.exp (Complex.I * (-θ 0 - θ 1))
        + Complex.exp (Complex.I * (-2 * θ 0 + 2 * θ 1)) + Complex.exp (Complex.I * (θ 0 + 2 * θ 1))
        + 2 * Complex.exp (Complex.I * (-2 * θ 0 + θ 1))
        + 3 * Complex.exp (Complex.I * (2 * θ 0 + θ 1))
        + Complex.exp (Complex.I * (-2 * θ 0 - θ 1)) + Complex.exp (Complex.I * (2 * θ 0 - θ 1))
        + Complex.exp (Complex.I * (-2 * θ 0 - 2 * θ 1))
        + Complex.exp (Complex.I * (-θ 0 - 2 * θ 1))
        + Complex.exp (Complex.I * (θ 0 - 2 * θ 1))
        + Complex.exp (Complex.I * (2 * θ 0 - 2 * θ 1)) := rfl

/-- The `5 × 5` Fourier coefficient stencil of `ex1Symbol`, indexed by row
`j₁ ∈ [2, 1, 0, -1, -2]` and column `j₂ ∈ [-2, -1, 0, 1, 2]`. -/
def stencilEx1 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![![1, 1, 1, 3, 0],
             ![1, 3, 1, 1, 1],
             ![1, -2, 5, 2, 1],
             ![1, 2, -3, 3, 0],
             ![1, 1, 2, 2, 1]]

/-- Definitional characterization of `stencilEx1`. -/
theorem stencilEx1_def :
    stencilEx1 =
      Matrix.of ![![1, 1, 1, 3, 0],
                 ![1, 3, 1, 1, 1],
                 ![1, -2, 5, 2, 1],
                 ![1, 2, -3, 3, 0],
                 ![1, 1, 2, 2, 1]] := rfl

private def axisRowIdx (m : ℤ) : Option (Fin 5) :=
  match m with
  | 2 => some 0
  | 1 => some 1
  | 0 => some 2
  | -1 => some 3
  | -2 => some 4
  | _ => none

private def axisColIdx (m : ℤ) : Option (Fin 5) :=
  match m with
  | -2 => some 0
  | -1 => some 1
  | 0 => some 2
  | 1 => some 3
  | 2 => some 4
  | _ => none

private def ex1StencilCoeff (j : Fin 2 → ℤ) : ℂ :=
  match axisRowIdx (j 0), axisColIdx (j 1) with
  | some r, some c => ((stencilEx1 r c : ℤ) : ℂ)
  | _, _ => 0

private lemma ex1Symbol_eq_sum_boxFreqSet (θ : Fin 2 → ℝ) :
    ex1Symbol θ = ∑ j ∈ boxFreqSet (fun _ : Fin 2 ↦ 2),
      ex1StencilCoeff j * Complex.exp (Complex.I * ∑ i : Fin 2, (j i : ℂ) * θ i) := by
  let s : Finset ℤ := {-2, -1, 0, 1, 2}
  have hs_box : boxFreqSet (fun _ : Fin 2 ↦ 2) = Fintype.piFinset fun _ : Fin 2 ↦ s := by
    ext j
    simp only [mem_boxFreqSet_iff, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton, s]
    exact forall_congr' fun _ ↦ by omega
  rw [hs_box]
  have hsum : ∑ p ∈ s ×ˢ s, ex1StencilCoeff ![p.1, p.2] *
      Complex.exp (Complex.I * ∑ i : Fin 2, ((![p.1, p.2] : Fin 2 → ℤ) i : ℂ) * θ i) =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 ↦ s),
        ex1StencilCoeff j * Complex.exp (Complex.I * ∑ i : Fin 2, (j i : ℂ) * θ i) := by
    refine Finset.sum_nbij' (fun p ↦ ![p.1, p.2]) (fun j ↦ (j 0, j 1)) ?_ ?_
      (fun _ _ ↦ rfl) (fun j _ ↦ by ext i; fin_cases i <;> rfl) ?_
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Fintype.mem_piFinset]
      intro i; fin_cases i <;> [exact hp.1; exact hp.2]
    · intro j hj; rw [Fintype.mem_piFinset] at hj; exact Finset.mem_product.mpr ⟨hj 0, hj 1⟩
    · intro p _; rfl
  rw [← hsum, Finset.sum_product]
  dsimp [s]
  have hnm2 : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ) := by decide
  have hnm1 : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ) := by decide
  have hn0 : (0 : ℤ) ∉ ({1, 2} : Finset ℤ) := by decide
  have hn1 : (1 : ℤ) ∉ ({2} : Finset ℤ) := by decide
  simp only [Finset.sum_insert, Finset.sum_singleton, hnm2, hnm1, hn0, hn1, not_false_eq_true]
  simp only [ex1StencilCoeff, axisRowIdx, axisColIdx, stencilEx1, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two]
  norm_num
  simp only [mul_add, mul_sub]
  ring_nf

/-- `ex1Symbol` is a bivariate trigonometric polynomial of degree at most `(2, 2)`. -/
theorem isTrigPolyDeg_ex1Symbol :
    IsTrigPolyDeg (fun _ : Fin 2 ↦ 2) ex1Symbol := by
  rw [isTrigPolyDeg_def]
  exact ⟨ex1StencilCoeff, ex1Symbol_eq_sum_boxFreqSet⟩

/-- `ex1Symbol` is integrable on `[-π, π]^2`. -/
theorem integrableOn_ex1Symbol :
    IntegrableOn ex1Symbol (symmPiBox 2) volume :=
  isTrigPolyDeg_ex1Symbol.integrableOn_symmPiBox

private lemma fourierCoeff1D_exp_int_1d (m n : ℤ) :
    fourierCoeff1D (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * t)) n =
      if m = n then 1 else 0 := by
  rw [fourierCoeff1D_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hprod : (fun t : ℝ ↦
      Complex.exp (Complex.I * (m : ℂ) * t) * Complex.exp (-Complex.I * (n : ℂ) * t)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * t) := by
    ext t; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hprod]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, ↓reduceIte]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast
    field_simp [h2pi]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
    let d : ℂ := Complex.I * ((m - n : ℤ) : ℂ)
    have hd : d ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn))
    have hprim : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (d * (s : ℂ)) / d)
          (Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ))) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ d * (s : ℂ)) d t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul d
      have hd2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (d * (s : ℂ)) / d)
          (Complex.exp (d * (t : ℂ)) * d / d) t :=
        ((Complex.hasDerivAt_exp (d * (t : ℂ))).comp t hd1).div_const d
      refine hd2.congr_deriv ?_
      dsimp only [d]
      field_simp [hd]
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * (t : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
    have hper : Complex.exp (d * (Real.pi : ℂ)) = Complex.exp (d * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : d * (Real.pi : ℂ) =
          d * ((-Real.pi : ℝ) : ℂ) + (m - n : ℤ) * (2 * Real.pi * Complex.I) := by
        simp only [d, Complex.ofReal_neg]; push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, mul_zero]

private lemma torusFourierCoeff_trigMonomial2D (m j : Fin 2 → ℤ) :
    torusFourierCoeff
        (fun θ : Fin 2 → ℝ ↦ Complex.exp (Complex.I * ∑ i : Fin 2, (m i : ℂ) * θ i)) j =
      if m = j then 1 else 0 := by
  have heq : (fun θ : Fin 2 → ℝ ↦ Complex.exp (Complex.I * ∑ i : Fin 2, (m i : ℂ) * θ i)) =
      tensorProdFun ![fun t : ℝ ↦ Complex.exp (Complex.I * (m 0 : ℂ) * t),
        fun t : ℝ ↦ Complex.exp (Complex.I * (m 1 : ℂ) * t)] := by
    ext θ
    simp only [tensorProdFun_apply, Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Complex.exp_add]
    congr 1; ring
  rw [heq, torusFourierCoeff_tensorProdFun, Fin.prod_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [fourierCoeff1D_exp_int_1d, fourierCoeff1D_exp_int_1d]
  by_cases hmj : m = j
  · subst hmj; simp
  · have hne : m 0 ≠ j 0 ∨ m 1 ≠ j 1 := by
      by_contra hall
      push Not at hall
      apply hmj
      ext i; fin_cases i <;> [exact hall.1; exact hall.2]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmj]
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma torusFourierCoeff_ex1Symbol_eq (j : Fin 2 → ℤ) :
    torusFourierCoeff ex1Symbol j = ex1StencilCoeff j := by
  rw [funext ex1Symbol_eq_sum_boxFreqSet, torusFourierCoeff_def]
  simp_rw [Finset.sum_mul]
  have hint (m : Fin 2 → ℤ) : IntegrableOn
      (fun θ : Fin 2 → ℝ ↦
        (ex1StencilCoeff m * Complex.exp (Complex.I * ∑ i : Fin 2, (m i : ℂ) * θ i)) *
          Complex.exp (-Complex.I * ∑ i : Fin 2, (j i : ℂ) * θ i))
      (symmPiBox 2) volume := by
    refine Continuous.continuousOn ?_ |>.integrableOn_compact (isCompact_symmPiBox 2)
    fun_prop
  rw [integral_finsetSum _ fun m _ ↦ hint m, Finset.mul_sum]
  have hterm (m : Fin 2 → ℤ) : ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
      ∫ θ in symmPiBox 2,
        (ex1StencilCoeff m * Complex.exp (Complex.I * ∑ i : Fin 2, (m i : ℂ) * θ i)) *
          Complex.exp (-Complex.I * ∑ i : Fin 2, (j i : ℂ) * θ i) =
      if m = j then ex1StencilCoeff m else 0 := by
    have hsmul : ((2 * Real.pi) ^ 2 : ℂ)⁻¹ *
        ∫ θ in symmPiBox 2,
          (ex1StencilCoeff m * Complex.exp (Complex.I * ∑ i : Fin 2, (m i : ℂ) * θ i)) *
            Complex.exp (-Complex.I * ∑ i : Fin 2, (j i : ℂ) * θ i) =
        torusFourierCoeff
          (ex1StencilCoeff m • fun θ : Fin 2 → ℝ ↦
            Complex.exp (Complex.I * ∑ i : Fin 2, (m i : ℂ) * θ i)) j := by
      simp [torusFourierCoeff_def, smul_eq_mul]
    rw [hsmul, torusFourierCoeff_smul, torusFourierCoeff_trigMonomial2D]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hj : j ∈ boxFreqSet (fun _ : Fin 2 ↦ 2)
  · rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm; simp [hm]
    · intro hmem; exact absurd hj hmem
  · have hzero_sum : ∑ x ∈ boxFreqSet (fun _ : Fin 2 ↦ 2),
        (if x = j then ex1StencilCoeff x else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ j from fun h ↦ hj (h ▸ hm)]
    rw [hzero_sum]
    rw [mem_boxFreqSet_iff] at hj
    push Not at hj
    obtain ⟨i, hi⟩ := hj
    fin_cases i
    · have hi' : -(2 : ℤ) ≤ j 0 → (2 : ℤ) < j 0 := hi
      have h0 : j 0 ≠ 2 ∧ j 0 ≠ 1 ∧ j 0 ≠ 0 ∧ j 0 ≠ -1 ∧ j 0 ≠ -2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      simp [ex1StencilCoeff, axisRowIdx, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2]
    · have hi' : -(2 : ℤ) ≤ j 1 → (2 : ℤ) < j 1 := hi
      have h1 : j 1 ≠ -2 ∧ j 1 ≠ -1 ∧ j 1 ≠ 0 ∧ j 1 ≠ 1 ∧ j 1 ≠ 2 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      simp [ex1StencilCoeff, axisColIdx, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]

/-- Every entry `(i, j)` of the `5 × 5` stencil `stencilEx1` equals the Fourier coefficient of
`ex1Symbol` at lag `(![2, 1, 0, -1, -2] i, ![-2, -1, 0, 1, 2] j)`. -/
theorem torusFourierCoeff_ex1Symbol_eq_stencil (i j : Fin 5) :
    torusFourierCoeff ex1Symbol
        ![((![2, 1, 0, -1, -2] : Fin 5 → ℤ) i), ((![-2, -1, 0, 1, 2] : Fin 5 → ℤ) j)] =
      ((stencilEx1 i j : ℤ) : ℂ) := by
  rw [torusFourierCoeff_ex1Symbol_eq]
  fin_cases i <;> fin_cases j <;> rfl

/-- `ex1Symbol` has real Fourier coefficients. -/
theorem hasRealFourierCoeffs_ex1Symbol :
    HasRealFourierCoeffs ex1Symbol := by
  rw [hasRealFourierCoeffs_iff]
  intro j
  rw [torusFourierCoeff_ex1Symbol_eq]
  dsimp only [ex1StencilCoeff]
  cases axisRowIdx (j 0) with
  | none => simp
  | some r =>
    cases axisColIdx (j 1) with
    | none => simp
    | some c => simp

/-- For every `n : Fin 2 → ℕ`, the symmetrized Toeplitz matrix `Y_n T_n[ex1Symbol]` is real
symmetric. -/
theorem isSymm_antiIdentity_mul_multilevelToeplitz_ex1Symbol (n : Fin 2 → ℕ) :
    ((antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n ex1Symbol).IsSymm :=
  isSymm_antiIdentity_mul_multilevelToeplitz n hasRealFourierCoeffs_ex1Symbol

/-- Asymptotic eigenvalue distribution `{Y_n T_n[ex1Symbol]}_n ~_λ ψ_{|ex1Symbol|}` over
`[-2π, 0]^2 ∪ [0, 2π]^2`. -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex1Symbol :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop 2) (fun n ↦ ∏ i, n i)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n ex1Symbol)
      (symmSplitBox 2) (psiAbsSymbol ex1Symbol) :=
  (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz (k := 2) (by decide)
    integrableOn_ex1Symbol hasRealFourierCoeffs_ex1Symbol).1

end Example1

/-! ### 3. Separable Bivariate Trigonometric Polynomial -/

section Example2

/-- First univariate trigonometric polynomial factor `f₁(θ₁) = 10 - 3 e^{i θ₁} + e^{-i θ₁}`. -/
def ex2Factor1 (t : ℝ) : ℂ :=
  10 - 3 * Complex.exp (Complex.I * t) + Complex.exp (-Complex.I * t)

/-- Definitional characterization of `ex2Factor1`. -/
theorem ex2Factor1_def :
    ex2Factor1 = fun t : ℝ ↦
      10 - 3 * Complex.exp (Complex.I * t) + Complex.exp (-Complex.I * t) := rfl

@[simp, grind =]
theorem ex2Factor1_apply (t : ℝ) :
    ex2Factor1 t = 10 - 3 * Complex.exp (Complex.I * t) + Complex.exp (-Complex.I * t) := rfl

/-- Second univariate trigonometric polynomial factor `f₂(θ₂) = 4 - 3 e^{i θ₂}`. -/
def ex2Factor2 (t : ℝ) : ℂ :=
  4 - 3 * Complex.exp (Complex.I * t)

/-- Definitional characterization of `ex2Factor2`. -/
theorem ex2Factor2_def :
    ex2Factor2 = fun t : ℝ ↦ 4 - 3 * Complex.exp (Complex.I * t) := rfl

@[simp, grind =]
theorem ex2Factor2_apply (t : ℝ) :
    ex2Factor2 t = 4 - 3 * Complex.exp (Complex.I * t) := rfl

/-- Pair of univariate factors `(ex2Factor1, ex2Factor2)` of `ex2Symbol`. -/
def ex2Factors : ∀ _ : Fin 2, ℝ → ℂ :=
  ![ex2Factor1, ex2Factor2]

/-- The bivariate separable trigonometric polynomial
`(10 - 3 * exp(i * θ₁) + exp(-i * θ₁)) * (4 - 3 * exp(i * θ₂))`. -/
def ex2Symbol (θ : Fin 2 → ℝ) : ℂ :=
  (10 - 3 * Complex.exp (Complex.I * θ 0) + Complex.exp (-Complex.I * θ 0)) *
    (4 - 3 * Complex.exp (Complex.I * θ 1))

/-- Definitional characterization of `ex2Symbol`. -/
theorem ex2Symbol_def :
    ex2Symbol = fun θ : Fin 2 → ℝ ↦
      (10 - 3 * Complex.exp (Complex.I * θ 0) + Complex.exp (-Complex.I * θ 0)) *
        (4 - 3 * Complex.exp (Complex.I * θ 1)) := rfl

@[simp, grind =]
theorem ex2Symbol_apply (θ : Fin 2 → ℝ) :
    ex2Symbol θ =
      (10 - 3 * Complex.exp (Complex.I * θ 0) + Complex.exp (-Complex.I * θ 0)) *
        (4 - 3 * Complex.exp (Complex.I * θ 1)) := rfl

/-- `ex2Symbol` is the tensor product `ex2Factor1 ⊗ ex2Factor2`. -/
theorem ex2Symbol_eq_tensorProdFun :
    ex2Symbol = tensorProdFun ex2Factors := by
  ext θ
  simp [ex2Symbol_apply, tensorProdFun_apply, Fin.prod_univ_two, ex2Factors,
    ex2Factor1_apply, ex2Factor2_apply]

/-- Column vector factor `[-3, 10, 1]^T` in the outer-product stencil of `ex2Symbol`. -/
def stencilColEx2 : Matrix (Fin 3) (Fin 1) ℤ :=
  Matrix.of fun i (_ : Fin 1) ↦ ![-3, 10, 1] i

/-- Definitional characterization of `stencilColEx2`. -/
theorem stencilColEx2_def :
    stencilColEx2 = Matrix.of fun i (_ : Fin 1) ↦ ![-3, 10, 1] i := rfl

@[simp, grind =]
theorem stencilColEx2_apply (i : Fin 3) (j : Fin 1) :
    stencilColEx2 i j = ![-3, 10, 1] i := rfl

/-- Row vector factor `[0, 4, -3]` in the outer-product stencil of `ex2Symbol`. -/
def stencilRowEx2 : Matrix (Fin 1) (Fin 3) ℤ :=
  Matrix.of fun (_ : Fin 1) j ↦ ![0, 4, -3] j

/-- Definitional characterization of `stencilRowEx2`. -/
theorem stencilRowEx2_def :
    stencilRowEx2 = Matrix.of fun (_ : Fin 1) j ↦ ![0, 4, -3] j := rfl

@[simp, grind =]
theorem stencilRowEx2_apply (i : Fin 1) (j : Fin 3) :
    stencilRowEx2 i j = ![0, 4, -3] j := rfl

/-- The `3 × 3` Fourier stencil matrix of `ex2Symbol`, equal to `stencilColEx2 * stencilRowEx2`. -/
def correctedStencilEx2 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, -12, 9], ![0, 40, -30], ![0, 4, -3]]

/-- Definitional characterization of `correctedStencilEx2`. -/
theorem correctedStencilEx2_def :
    correctedStencilEx2 = Matrix.of ![![0, -12, 9], ![0, 40, -30], ![0, 4, -3]] := rfl

/-- `correctedStencilEx2` equals the outer product `stencilColEx2 * stencilRowEx2`. -/
theorem correctedStencilEx2_eq_mul :
    correctedStencilEx2 = stencilColEx2 * stencilRowEx2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [correctedStencilEx2_def, stencilColEx2_apply, stencilRowEx2_apply, Matrix.mul_apply]

private lemma integrableOn_exp_int_1d (m : ℤ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * t))
      (Set.Icc (-Real.pi) Real.pi) volume := by
  refine Continuous.continuousOn ?_ |>.integrableOn_compact isCompact_Icc
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma fourierCoeff1D_add_1d {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntegrableOn g₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hg₂ : IntegrableOn g₂ (Set.Icc (-Real.pi) Real.pi) volume) (n : ℤ) :
    fourierCoeff1D (fun t ↦ g₁ t + g₂ t) n = fourierCoeff1D g₁ n + fourierCoeff1D g₂ n := by
  have hint (g : ℝ → ℂ) (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume) :
      IntegrableOn (fun t ↦ g t * Complex.exp (-Complex.I * (n : ℂ) * t))
        (Set.Icc (-Real.pi) Real.pi) volume := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul ?_) (Eventually.of_forall fun t ↦ ?_)
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · have harg : -Complex.I * (n : ℂ) * t = ((-(n * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [fourierCoeff1D_def, add_mul]
  rw [integral_add (hint g₁ hg₁) (hint g₂ hg₂), mul_add]

private lemma fourierCoeff1D_sub_1d {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntegrableOn g₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hg₂ : IntegrableOn g₂ (Set.Icc (-Real.pi) Real.pi) volume) (n : ℤ) :
    fourierCoeff1D (fun t ↦ g₁ t - g₂ t) n = fourierCoeff1D g₁ n - fourierCoeff1D g₂ n := by
  have hneg : IntegrableOn (fun t ↦ -g₂ t) (Set.Icc (-Real.pi) Real.pi) volume := hg₂.neg
  simpa [sub_eq_add_neg, fourierCoeff1D_def, integral_neg] using fourierCoeff1D_add_1d hg₁ hneg n

private lemma fourierCoeff1D_const_mul_1d (c : ℂ) (g : ℝ → ℂ) (n : ℤ) :
    fourierCoeff1D (fun t ↦ c * g t) n = c * fourierCoeff1D g n := by
  simp only [fourierCoeff1D_def, mul_assoc, integral_const_mul]; ring

private lemma fourierCoeff1D_ex2Factor1_eq (m : ℤ) :
    fourierCoeff1D ex2Factor1 m =
      (if m = 0 then 10 else 0) - (if m = 1 then 3 else 0) + (if m = -1 then 1 else 0) := by
  let g0 : ℝ → ℂ := fun t ↦ 10 * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * t)
  let g1 : ℝ → ℂ := fun t ↦ 3 * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * t)
  let gm1 : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * t)
  have hg : ex2Factor1 = fun t ↦ (g0 t - g1 t) + gm1 t := by
    ext t
    simp only [ex2Factor1_apply, g0, g1, gm1, Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, Int.cast_one, Int.cast_neg, mul_neg, neg_mul]
  have hint0 : IntegrableOn g0 (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_exp_int_1d 0).const_mul 10
  have hint1 : IntegrableOn g1 (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_exp_int_1d 1).const_mul 3
  have hintm1 : IntegrableOn gm1 (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_exp_int_1d (-1)
  have hsub : IntegrableOn (fun t ↦ g0 t - g1 t) (Set.Icc (-Real.pi) Real.pi) volume :=
    hint0.sub hint1
  rw [hg, fourierCoeff1D_add_1d hsub hintm1, fourierCoeff1D_sub_1d hint0 hint1]
  simp only [g0, g1, gm1, fourierCoeff1D_const_mul_1d, fourierCoeff1D_exp_int_1d]
  rcases eq_or_ne m 0 with rfl | h0
  · norm_num
  · rcases eq_or_ne m 1 with rfl | h1
    · norm_num
    · rcases eq_or_ne m (-1) with rfl | hm1
      · norm_num
      · simp [h0, h1, hm1, h0.symm, h1.symm, hm1.symm]

private lemma fourierCoeff1D_ex2Factor2_eq (m : ℤ) :
    fourierCoeff1D ex2Factor2 m =
      (if m = 0 then 4 else 0) - (if m = 1 then 3 else 0) := by
  let g0 : ℝ → ℂ := fun t ↦ 4 * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * t)
  let g1 : ℝ → ℂ := fun t ↦ 3 * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * t)
  have hg : ex2Factor2 = fun t ↦ g0 t - g1 t := by
    ext t
    simp only [ex2Factor2_apply, g0, g1, Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, Int.cast_one]
  have hint0 : IntegrableOn g0 (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_exp_int_1d 0).const_mul 4
  have hint1 : IntegrableOn g1 (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_exp_int_1d 1).const_mul 3
  rw [hg, fourierCoeff1D_sub_1d hint0 hint1]
  simp only [g0, g1, fourierCoeff1D_const_mul_1d, fourierCoeff1D_exp_int_1d]
  rcases eq_or_ne m 0 with rfl | h0
  · norm_num
  · rcases eq_or_ne m 1 with rfl | h1
    · norm_num
    · simp [h0, h1, h0.symm, h1.symm]

private lemma torusFourierCoeff_ex2Symbol_eq (j : Fin 2 → ℤ) :
    torusFourierCoeff ex2Symbol j =
      ((if j 0 = 0 then (10 : ℂ) else 0) - (if j 0 = 1 then 3 else 0) +
          (if j 0 = -1 then 1 else 0)) *
        ((if j 1 = 0 then (4 : ℂ) else 0) - (if j 1 = 1 then 3 else 0)) := by
  rw [ex2Symbol_eq_tensorProdFun, torusFourierCoeff_tensorProdFun, Fin.prod_univ_two]
  dsimp only [ex2Factors, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [fourierCoeff1D_ex2Factor1_eq, fourierCoeff1D_ex2Factor2_eq]

/-- `ex2Symbol` is a bivariate trigonometric polynomial of degree at most `(1, 1)`. -/
theorem isTrigPolyDeg_ex2Symbol :
    IsTrigPolyDeg (fun _ : Fin 2 ↦ 1) ex2Symbol := by
  rw [isTrigPolyDeg_def]
  let c : (Fin 2 → ℤ) → ℂ := fun j ↦
    ((if j 0 = 0 then (10 : ℂ) else 0) - (if j 0 = 1 then 3 else 0) +
        (if j 0 = -1 then 1 else 0)) *
      ((if j 1 = 0 then (4 : ℂ) else 0) - (if j 1 = 1 then 3 else 0))
  refine ⟨c, fun θ ↦ ?_⟩
  let s : Finset ℤ := {-1, 0, 1}
  have hs_box : boxFreqSet (fun _ : Fin 2 ↦ 1) = Fintype.piFinset fun _ : Fin 2 ↦ s := by
    ext j
    simp only [mem_boxFreqSet_iff, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton, s]
    exact forall_congr' fun _ ↦ by omega
  rw [hs_box]
  have hsum_pi : ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 ↦ s),
      c j * Complex.exp (Complex.I * ∑ i : Fin 2, (j i : ℂ) * θ i) =
      ∑ j₀ ∈ s, ∑ j₁ ∈ s,
        c ![j₀, j₁] * Complex.exp (Complex.I * ((j₀ : ℂ) * θ 0 + (j₁ : ℂ) * θ 1)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun j ↦ (j 0, j 1)) (fun p ↦ ![p.1, p.2]) ?_ ?_
      (fun j _ ↦ by ext i; fin_cases i <;> rfl) (fun _ _ ↦ rfl) ?_
    · intro j hj; rw [Fintype.mem_piFinset] at hj; exact Finset.mem_product.mpr ⟨hj 0, hj 1⟩
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Fintype.mem_piFinset]
      intro i; fin_cases i <;> [exact hp.1; exact hp.2]
    · intro j _
      have hj : ![j 0, j 1] = j := by ext i; fin_cases i <;> rfl
      simp [hj, Fin.sum_univ_two]
  rw [hsum_pi, ex2Symbol_apply]
  simp only [s, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  rw [show Complex.I * ((θ 0 : ℂ) + θ 1) = Complex.I * θ 0 + Complex.I * θ 1 by ring,
    show Complex.I * (-(θ 0 : ℂ) + θ 1) = -(Complex.I * θ 0) + Complex.I * θ 1 by ring,
    Complex.exp_add, Complex.exp_add]
  ring

/-- `ex2Symbol` is integrable on `[-π, π]^2`. -/
theorem integrableOn_ex2Symbol :
    IntegrableOn ex2Symbol (symmPiBox 2) volume :=
  isTrigPolyDeg_ex2Symbol.integrableOn_symmPiBox

/-- `ex2Symbol` has real Fourier coefficients. -/
theorem hasRealFourierCoeffs_ex2Symbol :
    HasRealFourierCoeffs ex2Symbol := by
  rw [hasRealFourierCoeffs_iff]
  intro j
  rw [torusFourierCoeff_ex2Symbol_eq]
  split_ifs <;> norm_num

/-- The `(1, 1)` Fourier coefficient of `ex2Symbol` is `9`. -/
theorem torusFourierCoeff_ex2Symbol_1_1 :
    torusFourierCoeff ex2Symbol ![1, 1] = 9 := by
  rw [torusFourierCoeff_ex2Symbol_eq]
  norm_num

/-- The `(-1, 1)` Fourier coefficient of `ex2Symbol` is `-3`. -/
theorem torusFourierCoeff_ex2Symbol_neg_1_1 :
    torusFourierCoeff ex2Symbol ![-1, 1] = -3 := by
  rw [torusFourierCoeff_ex2Symbol_eq]
  norm_num

/-- Every entry `(i, j)` of `correctedStencilEx2` (equivalently
`stencilColEx2 * stencilRowEx2`) equals the Fourier coefficient of `ex2Symbol` at lag
`(![1, 0, -1] i, ![-1, 0, 1] j)`. -/
theorem torusFourierCoeff_ex2Symbol_eq_stencil (i j : Fin 3) :
    torusFourierCoeff ex2Symbol
        ![((![1, 0, -1] : Fin 3 → ℤ) i), ((![-1, 0, 1] : Fin 3 → ℤ) j)] =
      ((correctedStencilEx2 i j : ℤ) : ℂ) := by
  rw [torusFourierCoeff_ex2Symbol_eq]
  fin_cases i <;> fin_cases j <;> simp [correctedStencilEx2_def] <;> norm_num

private lemma integrableOn_ex2Factors (i : Fin 2) :
    IntegrableOn (ex2Factors i) (Set.Icc (-Real.pi) Real.pi) volume := by
  fin_cases i
  · refine Continuous.continuousOn ?_ |>.integrableOn_compact isCompact_Icc
    exact ((continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).add
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  · refine Continuous.continuousOn ?_ |>.integrableOn_compact isCompact_Icc
    exact continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))

private lemma fourierCoeff1D_ex2Factors_im_eq_zero (i : Fin 2) (m : ℤ) :
    (fourierCoeff1D (ex2Factors i) m).im = 0 := by
  fin_cases i
  · change (fourierCoeff1D ex2Factor1 m).im = 0
    rw [fourierCoeff1D_ex2Factor1_eq]
    split_ifs <;> norm_num
  · change (fourierCoeff1D ex2Factor2 m).im = 0
    rw [fourierCoeff1D_ex2Factor2_eq]
    split_ifs <;> norm_num

/-- Dual asymptotic eigenvalue distributions for `ex2Symbol`: `{Y_n T_n[ex2Symbol]}_n` is
distributed both as `ψ_{|ex2Symbol|}` on `[-2π, 0]^2 ∪ [0, 2π]^2` and as the tensor symbol
`h_f = ψ_{|f₁|} ⊗ ψ_{|f₂|}` on `[-2π, 2π]^2`, with `ψ_{|ex2Symbol|}` and `h_f` equidistributed. -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex2Symbol :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop 2) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n ex2Symbol)
        (symmSplitBox 2) (psiAbsSymbol ex2Symbol) ∧
      HasSymbolEigenvalueDist (Filter.multiIndexAtTop 2) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n ex2Symbol)
        (fullTwoPiBox 2) (separableSymmSymbol ex2Factors) ∧
      AreEquidistributed (symmSplitBox 2) (psiAbsSymbol ex2Symbol)
        (fullTwoPiBox 2) (separableSymmSymbol ex2Factors) := by
  have hpsi := (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz (k := 2) (by decide)
    integrableOn_ex2Symbol hasRealFourierCoeffs_ex2Symbol).1
  have hsep := (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable (k := 2)
    (by decide) integrableOn_ex2Factors fourierCoeff1D_ex2Factors_im_eq_zero).1
  rw [← ex2Symbol_eq_tensorProdFun] at hsep
  have heq := areEquidistributed_psiAbsSymbol_separableSymmSymbol (k := 2) (by decide)
    integrableOn_ex2Factors
  rw [← ex2Symbol_eq_tensorProdFun] at heq
  exact ⟨hpsi, hsep, heq⟩

end Example2

/-! ### 4. Non-Polynomial Separable Symbol `θ₁² θ₂²` -/

section Example3

/-- Univariate quadratic symbol `θ ↦ θ²` on `[-π, π]`. -/
def thetaSq1D (t : ℝ) : ℂ :=
  ((t ^ 2 : ℝ) : ℂ)

/-- Definitional characterization of `thetaSq1D`. -/
theorem thetaSq1D_def :
    thetaSq1D = fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem thetaSq1D_apply (t : ℝ) :
    thetaSq1D t = ((t ^ 2 : ℝ) : ℂ) := rfl

/-- Bivariate separable quadratic symbol `f(θ₁, θ₂) = θ₁² θ₂²`. -/
def ex3Symbol (θ : Fin 2 → ℝ) : ℂ :=
  (((θ 0) ^ 2 * (θ 1) ^ 2 : ℝ) : ℂ)

/-- Definitional characterization of `ex3Symbol`. -/
theorem ex3Symbol_def :
    ex3Symbol = fun θ : Fin 2 → ℝ ↦ (((θ 0) ^ 2 * (θ 1) ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem ex3Symbol_apply (θ : Fin 2 → ℝ) :
    ex3Symbol θ = (((θ 0) ^ 2 * (θ 1) ^ 2 : ℝ) : ℂ) := rfl

/-- `ex3Symbol` is the tensor product `thetaSq1D ⊗ thetaSq1D`. -/
theorem ex3Symbol_eq_tensorProdFun :
    ex3Symbol = tensorProdFun ![thetaSq1D, thetaSq1D] := by
  ext θ
  simp [ex3Symbol_apply, tensorProdFun_apply, Fin.prod_univ_two, thetaSq1D_apply]

/-- `thetaSq1D` is integrable on `[-π, π]`. -/
theorem integrableOn_thetaSq1D :
    IntegrableOn thetaSq1D (Set.Icc (-Real.pi) Real.pi) volume := by
  refine Continuous.continuousOn ?_ |>.integrableOn_compact isCompact_Icc
  exact Complex.continuous_ofReal.comp (continuous_pow 2)

/-- `ex3Symbol` is integrable on `[-π, π]^2`. -/
theorem integrableOn_ex3Symbol :
    IntegrableOn ex3Symbol (symmPiBox 2) volume := by
  rw [ex3Symbol_eq_tensorProdFun]
  exact integrableOn_tensorProdFun_symmPiBox _ fun i ↦ by
    fin_cases i <;> exact integrableOn_thetaSq1D

/-- `ex3Symbol` is integrable on `[-2π, 2π]^2` (`fullTwoPiBox 2`). -/
theorem integrableOn_ex3Symbol_fullTwoPiBox :
    IntegrableOn ex3Symbol (fullTwoPiBox 2) volume := by
  have hcomp : IsCompact (fullTwoPiBox 2) := by
    rw [fullTwoPiBox_def]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine Continuous.continuousOn ?_ |>.integrableOn_compact hcomp
  rw [ex3Symbol_def]
  exact Complex.continuous_ofReal.comp
    (((continuous_apply 0).pow 2).mul ((continuous_apply 1).pow 2))

/-- The `(2π)`-periodic extension `periodicExtendBox ex3Symbol` is integrable on `[-2π, 2π]^2`
(`fullTwoPiBox 2`). -/
theorem integrableOn_periodicExtendBox_ex3Symbol_fullTwoPiBox :
    IntegrableOn (periodicExtendBox ex3Symbol) (fullTwoPiBox 2) volume := by
  have hper1 : IntegrableOn (periodicExtend1D thetaSq1D)
      (Set.Icc (-2 * Real.pi) (2 * Real.pi)) volume :=
    integrableOn_periodicExtend1D_Icc integrableOn_thetaSq1D (-2 * Real.pi) (2 * Real.pi)
  have heq : periodicExtendBox ex3Symbol =
      tensorProdFun ![periodicExtend1D thetaSq1D, periodicExtend1D thetaSq1D] := by
    ext θ
    rw [ex3Symbol_eq_tensorProdFun, periodicExtendBox_tensorProdFun,
      tensorProdFun_apply, tensorProdFun_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    rfl
  rw [heq, IntegrableOn, fullTwoPiBox_def, volume_pi, Measure.restrict_pi_pi]
  refine Integrable.fin_nat_prod
    (f := fun i t ↦ (![periodicExtend1D thetaSq1D, periodicExtend1D thetaSq1D] i) t) fun i ↦ ?_
  fin_cases i <;> exact hper1.integrable

/-- The `0`-th Fourier coefficient of `θ ↦ θ²` on `[-π, π]` is `π² / 3`. -/
theorem fourierCoeff1D_thetaSq1D_zero :
    fourierCoeff1D thetaSq1D 0 = ((Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
  simp only [fourierCoeff1D_def, thetaSq1D_apply, Int.cast_zero]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hcont : IntervalIntegrable (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ)) volume (-Real.pi) Real.pi :=
    (Complex.continuous_ofReal.comp (continuous_pow 2)).intervalIntegrable _ _
  have hprim : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s : ℝ ↦ (((s ^ 3 / 3 : ℝ) : ℂ))) ((t ^ 2 : ℝ) : ℂ) t := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).div_const (3 : ℝ)) using 1
      ring
    exact hd.ofReal_comp
  have hint_eq : ∫ x in (-Real.pi)..Real.pi,
      ((x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (0 : ℂ) * (x : ℂ)) =
      ∫ x in (-Real.pi)..Real.pi, ((x ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [h2pi]
  ring

private lemma neg_one_zpow_neg (m : ℤ) : ((-1 : ℝ) ^ (-m)) = (-1 : ℝ) ^ m := by
  rw [← _root_.inv_zpow']
  norm_num

private lemma exp_neg_I_mul_int_mul_pi (m : ℤ) :
    Complex.exp (-Complex.I * (m : ℂ) * Real.pi) = ((-1 : ℝ) ^ m : ℂ) := by
  have h1 : Complex.exp (Complex.I * Real.pi) = ((-1 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.exp_pi_mul_I]; norm_num
  have h2 : -Complex.I * (m : ℂ) * Real.pi = (-m : ℤ) * (Complex.I * Real.pi) := by
    push_cast; ring
  rw [h2, Complex.exp_int_mul, h1, ← Complex.ofReal_zpow, neg_one_zpow_neg, Complex.ofReal_zpow]

private lemma exp_I_mul_int_mul_pi (m : ℤ) :
    Complex.exp (Complex.I * (m : ℂ) * Real.pi) = ((-1 : ℝ) ^ m : ℂ) := by
  have h1 : Complex.exp (Complex.I * Real.pi) = ((-1 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.exp_pi_mul_I]; norm_num
  have h2 : Complex.I * (m : ℂ) * Real.pi = (m : ℤ) * (Complex.I * Real.pi) := by ring
  rw [h2, Complex.exp_int_mul, h1, ← Complex.ofReal_zpow]

/-- For `m ≠ 0`, the `m`-th Fourier coefficient of `θ ↦ θ²` on `[-π, π]` is `(-1)^m * 2 / m²`. -/
theorem fourierCoeff1D_thetaSq1D_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    fourierCoeff1D thetaSq1D m = (((-1 : ℝ) ^ m * (2 / (m : ℝ) ^ 2) : ℝ) : ℂ) := by
  simp only [fourierCoeff1D_def, thetaSq1D_apply]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  let c : ℂ := -Complex.I * (m : ℂ)
  have hc : c ≠ 0 := by
    have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hm'
  have hcont : IntervalIntegrable
      (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * t))
      volume (-Real.pi) Real.pi := by
    refine ((Complex.continuous_ofReal.comp (continuous_pow 2)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  let F : ℝ → ℂ := fun t ↦
    (((t ^ 2 : ℝ) : ℂ) / c - 2 * (t : ℂ) / c ^ 2 + 2 / c ^ 3) * Complex.exp (c * t)
  have hprim : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt F (((t ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * t)) t := fun t _ ↦ by
    have hd_t : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hd_t2 : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 : ℝ) : ℂ)) (2 * (t : ℂ)) t := by
      simpa [mul_comm] using (hasDerivAt_pow 2 t).ofReal_comp
    have hd_poly : HasDerivAt
        (fun s : ℝ ↦ ((s ^ 2 : ℝ) : ℂ) / c - 2 * (s : ℂ) / c ^ 2 + 2 / c ^ 3)
        (2 * (t : ℂ) / c - 2 / c ^ 2) t := by
      simpa using ((hd_t2.div_const c).sub ((hd_t.const_mul 2).div_const (c ^ 2))).add_const
        (2 / c ^ 3)
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
        (c * Complex.exp (c * (t : ℂ))) t := by
      have hd_lin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by simpa using hd_t.const_mul c
      exact ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hd_lin).congr_deriv (by ring)
    have hmul := hd_poly.mul hd_exp
    convert hmul using 1
    have halg : ((t ^ 2 : ℝ) : ℂ) * Complex.exp (c * (t : ℂ)) =
        (2 * (t : ℂ) / c - 2 / c ^ 2) * Complex.exp (c * (t : ℂ)) +
          (((t ^ 2 : ℝ) : ℂ) / c - 2 * (t : ℂ) / c ^ 2 + 2 / c ^ 3) *
            (c * Complex.exp (c * (t : ℂ))) := by
      field_simp [hc]
      ring
    simpa [c, mul_assoc] using halg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont]
  have hexp_pos : Complex.exp (c * (Real.pi : ℂ)) = ((-1 : ℝ) ^ m : ℂ) := by
    simpa [c] using exp_neg_I_mul_int_mul_pi m
  have hexp_neg : Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) = ((-1 : ℝ) ^ m : ℂ) := by
    have harg : c * ((-Real.pi : ℝ) : ℂ) = Complex.I * (m : ℂ) * Real.pi := by
      simp only [c, Complex.ofReal_neg]; ring
    rw [harg]
    exact exp_I_mul_int_mul_pi m
  have hc2 : c ^ 2 = -((m : ℂ) ^ 2) := by
    simp only [c]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (m : ℂ) ^ 2 * hI2
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hm_c : ((m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm
  dsimp only [F]
  rw [hexp_pos, hexp_neg]
  simp only [Complex.ofReal_neg, neg_sq]
  rw [hc2]
  push_cast
  field_simp [h2pi, hm_c]
  ring

/-- `thetaSq1D` has real Fourier coefficients. -/
theorem hasRealFourierCoeffs_thetaSq1D (m : ℤ) :
    (fourierCoeff1D thetaSq1D m).im = 0 := by
  by_cases hm : m = 0
  · subst hm
    rw [fourierCoeff1D_thetaSq1D_zero, Complex.ofReal_im]
  · rw [fourierCoeff1D_thetaSq1D_of_ne_zero hm, Complex.ofReal_im]

/-- `ex3Symbol` has real Fourier coefficients on `[-π, π]^2`. -/
theorem hasRealFourierCoeffs_ex3Symbol :
    HasRealFourierCoeffs ex3Symbol := by
  rw [ex3Symbol_eq_tensorProdFun]
  exact hasRealFourierCoeffs_tensorProdFun_of_forall _ fun i ↦ by
    fin_cases i <;> exact hasRealFourierCoeffs_thetaSq1D

/-- `ex3Symbol` is not a trigonometric polynomial of any degree `r : Fin 2 → ℕ`. -/
theorem not_isTrigPolyDeg_ex3Symbol (r : Fin 2 → ℕ) :
    ¬ IsTrigPolyDeg r ex3Symbol := by
  intro hr
  let j : Fin 2 → ℤ := ![(r 0 : ℤ) + 1, 0]
  have hj_out : ∃ i : Fin 2, (r i : ℤ) < |j i| := by
    refine ⟨0, ?_⟩
    dsimp only [j, Matrix.cons_val_zero]
    have hpos : 0 ≤ (r 0 : ℤ) + 1 := by omega
    rw [abs_of_nonneg hpos]
    omega
  have hzero := hr.torusFourierCoeff_eq_zero hj_out
  have hm_ne : (r 0 : ℤ) + 1 ≠ 0 := by omega
  have hval : torusFourierCoeff ex3Symbol j =
      ((((-1 : ℝ) ^ ((r 0 : ℤ) + 1) * (2 / (((r 0 : ℤ) + 1 : ℝ)) ^ 2)) *
        (Real.pi ^ 2 / 3) : ℝ) : ℂ) := by
    rw [ex3Symbol_eq_tensorProdFun, torusFourierCoeff_tensorProdFun, Fin.prod_univ_two]
    dsimp only [j, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [fourierCoeff1D_thetaSq1D_of_ne_zero hm_ne, fourierCoeff1D_thetaSq1D_zero,
      ← Complex.ofReal_mul]
    push_cast
    rfl
  rw [hval] at hzero
  have hreal := congrArg Complex.re hzero
  simp only [Complex.ofReal_re, Complex.zero_re, mul_eq_zero] at hreal
  have hne1 : (-1 : ℝ) ^ ((r 0 : ℤ) + 1) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hne2 : (2 : ℝ) / (((r 0 : ℤ) + 1 : ℝ)) ^ 2 ≠ 0 := by
    have : (((r 0 : ℤ) + 1 : ℝ)) ≠ 0 := by exact_mod_cast hm_ne
    positivity
  have hne3 : Real.pi ^ 2 / 3 ≠ 0 := by positivity [Real.pi_pos]
  rcases hreal with (h1 | h2) | h3
  · exact hne1 h1
  · exact hne2 h2
  · exact hne3 h3

private lemma fourierCoeff1D_thetaSq1D_ne_zero (m : ℤ) :
    fourierCoeff1D thetaSq1D m ≠ 0 := by
  by_cases hm : m = 0
  · rw [hm, fourierCoeff1D_thetaSq1D_zero]
    exact Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])
  · rw [fourierCoeff1D_thetaSq1D_of_ne_zero hm]
    refine Complex.ofReal_ne_zero.mpr (mul_ne_zero (zpow_ne_zero _ (by norm_num)) ?_)
    have : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    positivity

/-- Every entry of the 2-level Toeplitz matrix `T_n[ex3Symbol]` is nonzero (`T_n[ex3Symbol]` is
dense for all positive multi-indices `n`). -/
theorem multilevelToeplitz_ex3Symbol_ne_zero (n : Fin 2 → ℕ)
    (x y : Fin (∏ i, n i)) :
    multilevelToeplitz n ex3Symbol x y ≠ 0 := by
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [multilevelToeplitz_apply_multiIdxEquivFin, ex3Symbol_eq_tensorProdFun,
    torusFourierCoeff_tensorProdFun, Fin.prod_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact mul_ne_zero (fourierCoeff1D_thetaSq1D_ne_zero _) (fourierCoeff1D_thetaSq1D_ne_zero _)

private lemma toIocMod_pi_twoPi {θ : ℝ} (hθ : θ ∈ Set.Ioc Real.pi (2 * Real.pi)) :
    toIocMod Real.two_pi_pos (-Real.pi) θ = θ - 2 * Real.pi := by
  have heq := toIocMod_add_zsmul Real.two_pi_pos (-Real.pi) (θ - 2 * Real.pi) 1
  simp only [one_zsmul, sub_add_cancel] at heq
  rw [heq]
  have hpi2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  refine (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hθ.1], ?_⟩
  linarith [hθ.2, hpi2, Real.pi_pos]

/-- Explicit formula for the periodic extension of `ex3Symbol` on `[0, π] × [0, π]`. -/
theorem periodicExtendBox_ex3Symbol_region1 {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Icc 0 Real.pi) (h₂ : θ₂ ∈ Set.Icc 0 Real.pi) :
    periodicExtendBox ex3Symbol ![θ₁, θ₂] = ((θ₁ ^ 2 * θ₂ ^ 2 : ℝ) : ℂ) := by
  rw [periodicExtendBox_def, ex3Symbol_apply]
  have hm₁ : toIocMod Real.two_pi_pos (-Real.pi) θ₁ = θ₁ := by
    refine (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [h₁.1, Real.pi_pos], ?_⟩
    linarith [h₁.2]
  have hm₂ : toIocMod Real.two_pi_pos (-Real.pi) θ₂ = θ₂ := by
    refine (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [h₂.1, Real.pi_pos], ?_⟩
    linarith [h₂.2]
  simp [hm₁, hm₂]

/-- Explicit formula for the periodic extension of `ex3Symbol` on `[0, π] × (π, 2π]`. -/
theorem periodicExtendBox_ex3Symbol_region2 {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Icc 0 Real.pi) (h₂ : θ₂ ∈ Set.Ioc Real.pi (2 * Real.pi)) :
    periodicExtendBox ex3Symbol ![θ₁, θ₂] = ((θ₁ ^ 2 * (θ₂ - 2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  rw [periodicExtendBox_def, ex3Symbol_apply]
  have hm₁ : toIocMod Real.two_pi_pos (-Real.pi) θ₁ = θ₁ := by
    refine (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [h₁.1, Real.pi_pos], ?_⟩
    linarith [h₁.2]
  simp [hm₁, toIocMod_pi_twoPi h₂]

/-- Explicit formula for the periodic extension of `ex3Symbol` on `(π, 2π] × [0, π]`. -/
theorem periodicExtendBox_ex3Symbol_region3 {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioc Real.pi (2 * Real.pi)) (h₂ : θ₂ ∈ Set.Icc 0 Real.pi) :
    periodicExtendBox ex3Symbol ![θ₁, θ₂] = (((θ₁ - 2 * Real.pi) ^ 2 * θ₂ ^ 2 : ℝ) : ℂ) := by
  rw [periodicExtendBox_def, ex3Symbol_apply]
  have hm₂ : toIocMod Real.two_pi_pos (-Real.pi) θ₂ = θ₂ := by
    refine (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [h₂.1, Real.pi_pos], ?_⟩
    linarith [h₂.2]
  simp [toIocMod_pi_twoPi h₁, hm₂]

/-- Explicit formula for the periodic extension of `ex3Symbol` on `(π, 2π] × (π, 2π]`. -/
theorem periodicExtendBox_ex3Symbol_region4 {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ioc Real.pi (2 * Real.pi)) (h₂ : θ₂ ∈ Set.Ioc Real.pi (2 * Real.pi)) :
    periodicExtendBox ex3Symbol ![θ₁, θ₂] =
      (((θ₁ - 2 * Real.pi) ^ 2 * (θ₂ - 2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  rw [periodicExtendBox_def, ex3Symbol_apply]
  simp [toIocMod_pi_twoPi h₁, toIocMod_pi_twoPi h₂]

/-- Dual asymptotic eigenvalue distributions for `ex3Symbol` (`f(θ₁, θ₂) = θ₁² θ₂²`):
`{Y_n T_n[ex3Symbol]}_n` is distributed both as `ψ_{|ex3Symbol|}` on `[-2π, 0]^2 ∪ [0, 2π]^2` and
as `h_f = ψ_{|θ₁²|} ⊗ ψ_{|θ₂²|}` on `[-2π, 2π]^2`, with `ψ_{|ex3Symbol|}` and `h_f`
equidistributed. -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_ex3Symbol :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop 2) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n ex3Symbol)
        (symmSplitBox 2) (psiAbsSymbol ex3Symbol) ∧
      HasSymbolEigenvalueDist (Filter.multiIndexAtTop 2) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n ex3Symbol)
        (fullTwoPiBox 2) (separableSymmSymbol ![thetaSq1D, thetaSq1D]) ∧
      AreEquidistributed (symmSplitBox 2) (psiAbsSymbol ex3Symbol)
        (fullTwoPiBox 2) (separableSymmSymbol ![thetaSq1D, thetaSq1D]) := by
  have hfs_int : ∀ i : Fin 2, IntegrableOn ((![thetaSq1D, thetaSq1D] : Fin 2 → ℝ → ℂ) i)
      (Set.Icc (-Real.pi) Real.pi) volume := fun i ↦ by fin_cases i <;> exact integrableOn_thetaSq1D
  have hfs_real : ∀ (i : Fin 2) (m : ℤ),
      (fourierCoeff1D ((![thetaSq1D, thetaSq1D] : Fin 2 → ℝ → ℂ) i) m).im = 0 :=
    fun i m ↦ by fin_cases i <;> exact hasRealFourierCoeffs_thetaSq1D m
  have hpsi := (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz (k := 2) (by decide)
    integrableOn_ex3Symbol hasRealFourierCoeffs_ex3Symbol).1
  have hsep := (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable (k := 2)
    (by decide) hfs_int hfs_real).1
  rw [← ex3Symbol_eq_tensorProdFun] at hsep
  have heq := areEquidistributed_psiAbsSymbol_separableSymmSymbol (k := 2) (by decide) hfs_int
  rw [← ex3Symbol_eq_tensorProdFun] at heq
  exact ⟨hpsi, hsep, heq⟩

end Example3

end Papers.arxiv_2011_10835
