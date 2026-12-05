module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuxin Lin, Ning Hong, Baochang Shi, and Zhenhua Chai, "A multiple-relaxation-time lattice
Boltzmann model based four-level finite-difference scheme for one-dimensional diffusion equation",
arXiv:2012.10678 (v1), https://arxiv.org/abs/2012.10678v1, DOI: 10.1103/PhysRevE.104.015312.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2012_10678.Model

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Von Neumann Stability Analysis of the MRT-LB Four-Level Finite-Difference Scheme

This module formalizes the von Neumann stability analysis of the D1Q3 multiple-relaxation-time
lattice Boltzmann (MRT-LB) model and its equivalent four-level macroscopic finite-difference (FD)
scheme for the one-dimensional diffusion equation:

1. **Amplification matrices and shared characteristic polynomial**:
   constructs the complex `3 × 3` MRT-LB amplification matrix `mrtAmpMatrix` (`G`) and the real
   `3 × 3` macroscopic four-level FD companion amplification matrix `fdAmpMatrix` (`H`), connects
   their discrete Fourier-mode evolution directly to homogeneous `IsMRTLBSolution` and
   `IsFourLevelFDSolution`, expresses `fdAmpMatrix` in terms of `fdAlpha1`–`fdGamma`, and proves
   that `G` and `H` share the exact cubic characteristic polynomial `ampCharPoly`.
2. **Möbius transformation and cubic Routh–Hurwitz / Schur–Cohn criteria**:
   proves the Cayley–Möbius mapping properties of `z ↦ (1 + z) / (1 - z)`, the transformed cubic
   identity, the algebraic equivalence between the five-inequality Routh–Hurwitz system and its
   simplified form, and the full equivalence with `Polynomial.HasRootsInUnitDisk` via
   `Polynomial.forall_norm_lt_one_of_cubic_iff`.
3. **Quadrant-by-quadrant strict Schur stability for `Real.cos θ ≠ 1`**:
   for `0 < ω₀ < 1`, `0 < s₁ < 2`, `0 < s₂ < 2`, and `Real.cos θ ≠ 1`, proves all five simplified
   Routh–Hurwitz inequalities across all four parameter quadrants of `(s₁, s₂) ∈ (0, 2)²`,
   establishing `Polynomial.HasRootsInUnitDisk` for `ampCharPoly`, `Matrix.IsSchurStable` for
   `fdAmpMatrix`, and exponential Frobenius-norm power decay via
   `Matrix.IsSchurStable.exists_frobenius_pow_bound`.
4. **Boundary mode `Real.cos θ = 1` and unconditional stability**:
   proves the exact factorization `ampCharPoly ω₀ s₁ s₂ θ = (X - 1) * (X - C (1 - s₁)) *
   (X - C (1 - s₂))` when `Real.cos θ = 1`, showing that `1` is a simple root and the other two
   roots lie strictly inside the open unit disk, and combines both regimes into unconditional
   closed-unit-disk stability (`‖μ‖ ≤ 1` for all `θ : ℝ`) for `ampCharPoly`, `fdAmpMatrix`, and
   `mrtAmpMatrix`.
5. **Verified strict-inequality discrepancy witness**:
   proves a concrete counterexample at `ω₀ = 1 / 2`, `s₁ = 3 / 2`, `s₂ = 3 / 2`, `θ = Real.pi`
   where `1 - p₀ ^ 2 - p₁ + p₀ * p₂ = 2 * routhA + routhB` attains equality, confirming that the
   repaired non-strict step `≥ 2 * routhA + routhB > 2 * routhC + routhB > 0` is sharp.

## Main declarations

* `Papers.arxiv_2012_10678.mrtAmpMatrix`, `Papers.arxiv_2012_10678.fdAmpMatrix`,
  `Papers.arxiv_2012_10678.fdAmpMatrix_zero_zero_eq`,
  `Papers.arxiv_2012_10678.fdAmpMatrix_zero_one_eq`,
  `Papers.arxiv_2012_10678.fdAmpMatrix_zero_two_eq`,
  `Papers.arxiv_2012_10678.mrtAmpMatrix_mulVec_of_fourierMode`,
  `Papers.arxiv_2012_10678.mrtAmpMatrix_mulVec_of_isMRTLBSolution`,
  `Papers.arxiv_2012_10678.fdAmpMatrix_mulVec_of_fourierMode`,
  `Papers.arxiv_2012_10678.fdAmpMatrix_mulVec_of_isFourLevelFDSolution`.
* `Papers.arxiv_2012_10678.charPolyP0`, `Papers.arxiv_2012_10678.charPolyP1`,
  `Papers.arxiv_2012_10678.charPolyP2`, `Papers.arxiv_2012_10678.ampCharPoly`,
  `Papers.arxiv_2012_10678.fdAmpMatrix_charpoly`,
  `Papers.arxiv_2012_10678.mrtAmpMatrix_charpoly`,
  `Papers.arxiv_2012_10678.mrtAmpMatrix_charpoly_eq_fdAmpMatrix_charpoly`.
* `Papers.arxiv_2012_10678.mobius_norm_lt_one_iff`,
  `Papers.arxiv_2012_10678.mobius_norm_eq_one_iff`,
  `Papers.arxiv_2012_10678.mobius_cubic_identity`,
  `Papers.arxiv_2012_10678.routhHurwitz_eq4_7_iff_eq4_8`,
  `Papers.arxiv_2012_10678.hasRootsInUnitDisk_cubic_iff_eq4_8`,
  `Papers.arxiv_2012_10678.hasRootsInUnitDisk_cubic_iff_eq4_7`.
* `Papers.arxiv_2012_10678.routhA`, `Papers.arxiv_2012_10678.routhB`,
  `Papers.arxiv_2012_10678.routhC`, `Papers.arxiv_2012_10678.eq4_9a_pos`,
  `Papers.arxiv_2012_10678.eq4_9b_pos`, `Papers.arxiv_2012_10678.eq4_9c_pos`,
  `Papers.arxiv_2012_10678.eq4_9d_pos`, `Papers.arxiv_2012_10678.eq4_9e_eq`,
  `Papers.arxiv_2012_10678.eq4_8e_pos`,
  `Papers.arxiv_2012_10678.ampCharPoly_hasRootsInUnitDisk_of_cos_ne_one`,
  `Papers.arxiv_2012_10678.fdAmpMatrix_isSchurStable_of_cos_ne_one`,
  `Papers.arxiv_2012_10678.fdAmpMatrix_exists_frobenius_pow_bound_of_cos_ne_one`.
* `Papers.arxiv_2012_10678.ampCharPoly_of_cos_eq_one`,
  `Papers.arxiv_2012_10678.ampCharPoly_one_simple_root_of_cos_eq_one`,
  `Papers.arxiv_2012_10678.ampCharPoly_root_norm_le_one`,
  `Papers.arxiv_2012_10678.fdAmpMatrix_eigenvalue_norm_le_one`,
  `Papers.arxiv_2012_10678.mrtAmpMatrix_eigenvalue_norm_le_one`,
  `Papers.arxiv_2012_10678.erratum_eq4_13a_counterexample`.

## Source correspondence

- Source preprint: `arXiv:2012.10678v1` (`manuscript.tex`),
  Section :
  - : `mrtAmpMatrix_mulVec_of_fourierMode`,
    `mrtAmpMatrix_mulVec_of_isMRTLBSolution`, `fdAmpMatrix_mulVec_of_fourierMode`,
    `fdAmpMatrix_mulVec_of_isFourLevelFDSolution`.
  - : `mrtAmpMatrix`, `mrtAmpMatrix_def`, `mrtAmpMatrix_trace`, `mrtAmpMatrix_det`.
  - : `fdAmpMatrix`, `fdAmpMatrix_def`, `fdAmpMatrix_zero_zero_eq`,
    `fdAmpMatrix_zero_one_eq`, `fdAmpMatrix_zero_two_eq`, `fdAmpMatrix_trace`, `fdAmpMatrix_det`.
  - , : `charPolyP0`, `charPolyP1`, `charPolyP2`, `ampCharPoly`,
    `fdAmpMatrix_charpoly`, `mrtAmpMatrix_charpoly`,
    `mrtAmpMatrix_charpoly_eq_fdAmpMatrix_charpoly`,
    `mrtAmpMatrix_charpoly_eq_map_fdAmpMatrix_charpoly`.
  - : `mobius_norm_lt_one_iff`, `mobius_norm_eq_one_iff`.
  - : `mobius_cubic_identity`.
  - , : `routhHurwitz_eq4_7_iff_eq4_8`,
    `hasRootsInUnitDisk_cubic_iff_eq4_8`, `hasRootsInUnitDisk_cubic_iff_eq4_7`.
  - –: `eq4_9a_eq`, `eq4_9a_pos`, `eq4_9b_pos`, `eq4_9c_pos`,
    `eq4_9d_eq`, `eq4_9d_pos`.
  - , : `routhA`, `routhB`, `routhB_eq`, `routhB_pos`, `eq4_9e_eq`.
  -  (case (i)): `routhA_nonneg_case_i`, `eq4_10e_pos`.
  - ,  (case (ii)): `eq4_11_ge`, `eq4_11a_eq`, `eq4_11a_ge`,
    `eq4_11a_pos`.
  - ,  (case (iii)): `eq4_12_gt`, `eq4_12a_eq`, `eq4_12a_gt`,
    `eq4_12a_pos`.
  - ,  (case (iv)): `routhC`, `eq4_13_gt`, `eq4_13a_eq`,
    `eq4_13a_repaired`, `eq4_13a_pos`, `erratum_eq4_13a_counterexample`.
  - Combined strict stability (`cos θ ≠ 1`): `eq4_8e_pos`,
    `ampCharPoly_hasRootsInUnitDisk_of_cos_ne_one`, `fdAmpMatrix_isSchurStable_of_cos_ne_one`,
    `fdAmpMatrix_exists_frobenius_pow_bound_of_cos_ne_one`.
  - Boundary case (`cos θ = 1`) and unconditional stability: `ampCharPoly_of_cos_eq_one`,
    `ampCharPoly_root_iff_of_cos_eq_one`, `ampCharPoly_one_simple_root_of_cos_eq_one`,
    `ampCharPoly_root_norm_le_one_of_cos_eq_one`, `ampCharPoly_root_norm_le_one`,
    `fdAmpMatrix_eigenvalue_norm_le_one`, `mrtAmpMatrix_eigenvalue_norm_le_one`,
    `fdAmpMatrix_mem_spectrum_norm_le_one`, `mrtAmpMatrix_mem_spectrum_norm_le_one`.

## Formalization Notes

In `arXiv:2012.10678v1`, the first inequality in  is written strictly as
`1 - p₀² - p₁ + p₀ p₂ > 2 A + B`, which becomes an equality when `cos θ = -1` (i.e. `θ = ±π`,
where `1 - cos θ = 2`). Replacing the first step with the non-strict bound `≥ 2 A + B` preserves
the strict chain `≥ 2 A + B > 2 C + B > 0` and the unconditional stability conclusion; see
`erratum_eq4_13a_counterexample` and `eq4_13a_repaired`.
-/

@[expose] public section

open Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2012_10678

/-! ### 1. Amplification Matrices, Fourier Mode Action, and Characteristic Polynomial -/

section AmplificationMatrices

/-- The `3 × 3` complex amplification matrix `G(θ, ω₀, s₁, s₂)` of the homogeneous D1Q3 MRT-LB
evolution in discrete spatial Fourier space, indexed by `0, 1, 2 : Fin 3` corresponding to the
discrete velocities `-c, 0, c`. -/
noncomputable def mrtAmpMatrix (ω₀ s₁ s₂ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    | 0, 1 => ((s₂ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    | 0, 2 => ((s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    | 1, 0 => ((ω₀ * s₂ : ℝ) : ℂ)
    | 1, 1 => ((ω₀ * s₂ - s₂ + 1 : ℝ) : ℂ)
    | 1, 2 => ((ω₀ * s₂ : ℝ) : ℂ)
    | 2, 0 => ((s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))
    | 2, 1 => ((s₂ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))
    | 2, 2 => ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))

/-- Definitional equality for `mrtAmpMatrix`. -/
theorem mrtAmpMatrix_def (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        | 0, 1 => ((s₂ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        | 0, 2 => ((s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        | 1, 0 => ((ω₀ * s₂ : ℝ) : ℂ)
        | 1, 1 => ((ω₀ * s₂ - s₂ + 1 : ℝ) : ℂ)
        | 1, 2 => ((ω₀ * s₂ : ℝ) : ℂ)
        | 2, 0 => ((s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))
        | 2, 1 => ((s₂ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))
        | 2, 2 => ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) :=
  rfl

@[simp, grind =]
theorem mrtAmpMatrix_zero_zero (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ 0 0 =
      ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := rfl

@[simp, grind =]
theorem mrtAmpMatrix_zero_one (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ 0 1 =
      ((s₂ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := rfl

@[simp, grind =]
theorem mrtAmpMatrix_zero_two (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ 0 2 =
      ((s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := rfl

@[simp, grind =]
theorem mrtAmpMatrix_one_zero (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ 1 0 = ((ω₀ * s₂ : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem mrtAmpMatrix_one_one (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ 1 1 = ((ω₀ * s₂ - s₂ + 1 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem mrtAmpMatrix_one_two (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ 1 2 = ((ω₀ * s₂ : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem mrtAmpMatrix_two_zero (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ 2 0 =
      ((s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := rfl

@[simp, grind =]
theorem mrtAmpMatrix_two_one (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ 2 1 =
      ((s₂ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := rfl

@[simp, grind =]
theorem mrtAmpMatrix_two_two (ω₀ s₁ s₂ θ : ℝ) :
    mrtAmpMatrix ω₀ s₁ s₂ θ 2 2 =
      ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := rfl

/-- The `3 × 3` real companion amplification matrix `H(θ, ω₀, s₁, s₂)` of the homogeneous
four-level macroscopic finite-difference scheme in discrete spatial Fourier space. -/
noncomputable def fdAmpMatrix (ω₀ s₁ s₂ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 * fdAlpha1 ω₀ s₁ s₂ * Real.cos θ + fdAlpha2 ω₀ s₂
    | 0, 1 => 2 * fdBeta1 ω₀ s₁ s₂ * Real.cos θ + fdBeta2 ω₀ s₁ s₂
    | 0, 2 => fdGamma s₁ s₂
    | 1, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Definitional equality for `fdAmpMatrix`. -/
theorem fdAmpMatrix_def (ω₀ s₁ s₂ θ : ℝ) :
    fdAmpMatrix ω₀ s₁ s₂ θ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 2 * fdAlpha1 ω₀ s₁ s₂ * Real.cos θ + fdAlpha2 ω₀ s₂
        | 0, 1 => 2 * fdBeta1 ω₀ s₁ s₂ * Real.cos θ + fdBeta2 ω₀ s₁ s₂
        | 0, 2 => fdGamma s₁ s₂
        | 1, 0 => 1
        | 2, 1 => 1
        | _, _ => 0 :=
  rfl

/-- Expresses entry `(0, 0)` of `fdAmpMatrix` in terms of `fdAlpha1` and `fdAlpha2`. -/
theorem fdAmpMatrix_zero_zero_eq (ω₀ s₁ s₂ θ : ℝ) :
    fdAmpMatrix ω₀ s₁ s₂ θ 0 0 = 2 * fdAlpha1 ω₀ s₁ s₂ * Real.cos θ + fdAlpha2 ω₀ s₂ := rfl

/-- Expresses entry `(0, 1)` of `fdAmpMatrix` in terms of `fdBeta1` and `fdBeta2`. -/
theorem fdAmpMatrix_zero_one_eq (ω₀ s₁ s₂ θ : ℝ) :
    fdAmpMatrix ω₀ s₁ s₂ θ 0 1 = 2 * fdBeta1 ω₀ s₁ s₂ * Real.cos θ + fdBeta2 ω₀ s₁ s₂ := rfl

/-- Expresses entry `(0, 2)` of `fdAmpMatrix` in terms of `fdGamma`. -/
theorem fdAmpMatrix_zero_two_eq (ω₀ s₁ s₂ θ : ℝ) :
    fdAmpMatrix ω₀ s₁ s₂ θ 0 2 = fdGamma s₁ s₂ := rfl

@[simp, grind =]
theorem fdAmpMatrix_zero_zero (ω₀ s₁ s₂ θ : ℝ) :
    fdAmpMatrix ω₀ s₁ s₂ θ 0 0 =
      2 * (1 - s₁ / 2 - ω₀ * s₂ / 2) * Real.cos θ + ((ω₀ - 1) * s₂ + 1) := by
  rw [fdAmpMatrix_zero_zero_eq, fdAlpha1_def, fdAlpha2_def]

@[simp, grind =]
theorem fdAmpMatrix_zero_one (ω₀ s₁ s₂ θ : ℝ) :
    fdAmpMatrix ω₀ s₁ s₂ θ 0 1 =
      2 * (ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1) * Real.cos θ +
        (-ω₀ * s₁ * s₂ + ω₀ * s₂ + s₁ - 1) := by
  rw [fdAmpMatrix_zero_one_eq, fdBeta1_def, fdBeta2_def]

@[simp, grind =]
theorem fdAmpMatrix_zero_two (ω₀ s₁ s₂ θ : ℝ) :
    fdAmpMatrix ω₀ s₁ s₂ θ 0 2 = (s₁ - 1) * (s₂ - 1) := by
  rw [fdAmpMatrix_zero_two_eq, fdGamma_def]

@[simp, grind =]
theorem fdAmpMatrix_one_zero (ω₀ s₁ s₂ θ : ℝ) : fdAmpMatrix ω₀ s₁ s₂ θ 1 0 = 1 := rfl

@[simp, grind =]
theorem fdAmpMatrix_one_one (ω₀ s₁ s₂ θ : ℝ) : fdAmpMatrix ω₀ s₁ s₂ θ 1 1 = 0 := rfl

@[simp, grind =]
theorem fdAmpMatrix_one_two (ω₀ s₁ s₂ θ : ℝ) : fdAmpMatrix ω₀ s₁ s₂ θ 1 2 = 0 := rfl

@[simp, grind =]
theorem fdAmpMatrix_two_zero (ω₀ s₁ s₂ θ : ℝ) : fdAmpMatrix ω₀ s₁ s₂ θ 2 0 = 0 := rfl

@[simp, grind =]
theorem fdAmpMatrix_two_one (ω₀ s₁ s₂ θ : ℝ) : fdAmpMatrix ω₀ s₁ s₂ θ 2 1 = 1 := rfl

@[simp, grind =]
theorem fdAmpMatrix_two_two (ω₀ s₁ s₂ θ : ℝ) : fdAmpMatrix ω₀ s₁ s₂ θ 2 2 = 0 := rfl

/-- Constant coefficient `p₀` of the amplification characteristic polynomial. -/
def charPolyP0 (s₁ s₂ : ℝ) : ℝ :=
  (s₁ - 1) * (1 - s₂)

/-- Definitional equality for `charPolyP0`. -/
theorem charPolyP0_def (s₁ s₂ : ℝ) : charPolyP0 s₁ s₂ = (s₁ - 1) * (1 - s₂) := rfl

/-- Linear coefficient `p₁` of the amplification characteristic polynomial. -/
noncomputable def charPolyP1 (ω₀ s₁ s₂ θ : ℝ) : ℝ :=
  (s₁ - 1) * (s₂ * ω₀ - 1) + ((s₁ - 2) * (s₂ - 1) + s₂ * ω₀ * (1 - s₁)) * Real.cos θ

/-- Definitional equality for `charPolyP1`. -/
theorem charPolyP1_def (ω₀ s₁ s₂ θ : ℝ) :
    charPolyP1 ω₀ s₁ s₂ θ =
      (s₁ - 1) * (s₂ * ω₀ - 1) + ((s₁ - 2) * (s₂ - 1) + s₂ * ω₀ * (1 - s₁)) * Real.cos θ :=
  rfl

/-- Quadratic coefficient `p₂` of the amplification characteristic polynomial. -/
noncomputable def charPolyP2 (ω₀ s₁ s₂ θ : ℝ) : ℝ :=
  s₂ - s₂ * ω₀ - 1 + (s₂ * ω₀ + s₁ - 2) * Real.cos θ

/-- Definitional equality for `charPolyP2`. -/
theorem charPolyP2_def (ω₀ s₁ s₂ θ : ℝ) :
    charPolyP2 ω₀ s₁ s₂ θ = s₂ - s₂ * ω₀ - 1 + (s₂ * ω₀ + s₁ - 2) * Real.cos θ :=
  rfl

/-- The monic cubic characteristic polynomial `p(λ) = λ³ + p₂ λ² + p₁ λ + p₀` shared by the
MRT-LB amplification matrix `mrtAmpMatrix` and the four-level FD amplification matrix
`fdAmpMatrix`. -/
noncomputable def ampCharPoly (ω₀ s₁ s₂ θ : ℝ) : ℝ[X] :=
  X ^ 3 + C (charPolyP2 ω₀ s₁ s₂ θ) * X ^ 2 + C (charPolyP1 ω₀ s₁ s₂ θ) * X +
    C (charPolyP0 s₁ s₂)

/-- Definitional equality for `ampCharPoly`. -/
theorem ampCharPoly_def (ω₀ s₁ s₂ θ : ℝ) :
    ampCharPoly ω₀ s₁ s₂ θ =
      X ^ 3 + C (charPolyP2 ω₀ s₁ s₂ θ) * X ^ 2 + C (charPolyP1 ω₀ s₁ s₂ θ) * X +
        C (charPolyP0 s₁ s₂) :=
  rfl

/-- Real evaluation of `ampCharPoly`. -/
@[simp, grind =]
theorem ampCharPoly_eval (ω₀ s₁ s₂ θ x : ℝ) :
    (ampCharPoly ω₀ s₁ s₂ θ).eval x =
      x ^ 3 + charPolyP2 ω₀ s₁ s₂ θ * x ^ 2 + charPolyP1 ω₀ s₁ s₂ θ * x + charPolyP0 s₁ s₂ := by
  simp only [ampCharPoly_def, eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Complex algebra evaluation of `ampCharPoly`. -/
@[simp, grind =]
theorem ampCharPoly_aeval (ω₀ s₁ s₂ θ : ℝ) (z : ℂ) :
    Polynomial.aeval z (ampCharPoly ω₀ s₁ s₂ θ) =
      z ^ 3 + (charPolyP2 ω₀ s₁ s₂ θ : ℂ) * z ^ 2 + (charPolyP1 ω₀ s₁ s₂ θ : ℂ) * z +
        (charPolyP0 s₁ s₂ : ℂ) := by
  simp only [ampCharPoly_def, map_add, map_mul, map_pow, aeval_X, aeval_C]
  rfl

private lemma cexp_add_one (j : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * (((j + 1 : ℤ) : ℂ)) * (θ : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma cexp_sub_one (j : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * (((j - 1 : ℤ) : ℂ)) * (θ : ℂ)) =
      Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma cexp_mul_cexp_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma cexp_add_cexp_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.cos (θ : ℂ) := by
  rw [Complex.cos]
  have h1 : (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) := mul_comm _ _
  have h2 : -(θ : ℂ) * Complex.I = -(Complex.I * (θ : ℂ)) := by ring
  rw [h1, h2]
  ring

/-- **Discrete Fourier-mode action for the homogeneous MRT-LB scheme**: if a lattice distribution
`f n j i = u n i * exp (i j θ)` evolves according to the homogeneous D1Q3 MRT-LB update at time
`n` and spatial site `j`, then its Fourier amplitude vector satisfies
`u (n + 1) = (mrtAmpMatrix ω₀ s₁ s₂ θ) *ᵥ u n`. -/
theorem mrtAmpMatrix_mulVec_of_fourierMode {ω₀ s₁ s₂ θ : ℝ}
    {f : ℤ → ℤ → Fin 3 → ℂ} {u : ℤ → Fin 3 → ℂ} {n j : ℤ}
    (hf : ∀ m k i, f m k i = u m i * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
    (h0 : f (n + 1) j 0 =
      f n (j + 1) 0 - ((s₁ / 2 : ℝ) : ℂ) * (f n (j + 1) 0 - f n (j + 1) 2) +
        ((s₂ / 2 : ℝ) : ℂ) * f n (j + 1) 1 -
        ((ω₀ * s₂ / 2 : ℝ) : ℂ) * (f n (j + 1) 0 + f n (j + 1) 1 + f n (j + 1) 2))
    (h1 : f (n + 1) j 1 =
      f n j 1 - (s₂ : ℂ) * f n j 1 +
        ((ω₀ * s₂ : ℝ) : ℂ) * (f n j 0 + f n j 1 + f n j 2))
    (h2 : f (n + 1) j 2 =
      f n (j - 1) 2 + ((s₁ / 2 : ℝ) : ℂ) * (f n (j - 1) 0 - f n (j - 1) 2) +
        ((s₂ / 2 : ℝ) : ℂ) * f n (j - 1) 1 -
        ((ω₀ * s₂ / 2 : ℝ) : ℂ) * (f n (j - 1) 0 + f n (j - 1) 1 + f n (j - 1) 2)) :
    u (n + 1) = (mrtAmpMatrix ω₀ s₁ s₂ θ).mulVec (u n) := by
  have hexp : Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  ext i
  fin_cases i
  · apply mul_right_cancel₀ hexp
    have h0' :
        u (n + 1) 0 * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) =
          ((mrtAmpMatrix ω₀ s₁ s₂ θ).mulVec (u n) 0) *
            Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        mrtAmpMatrix_zero_zero, mrtAmpMatrix_zero_one, mrtAmpMatrix_zero_two]
      rw [← hf (n + 1) j 0, h0, hf n (j + 1) 0, hf n (j + 1) 1, hf n (j + 1) 2, cexp_add_one]
      push_cast
      ring
    exact h0'
  · apply mul_right_cancel₀ hexp
    have h1' :
        u (n + 1) 1 * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) =
          ((mrtAmpMatrix ω₀ s₁ s₂ θ).mulVec (u n) 1) *
            Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        mrtAmpMatrix_one_zero, mrtAmpMatrix_one_one, mrtAmpMatrix_one_two]
      rw [← hf (n + 1) j 1, h1, hf n j 0, hf n j 1, hf n j 2]
      push_cast
      ring
    exact h1'
  · apply mul_right_cancel₀ hexp
    have h2' :
        u (n + 1) 2 * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) =
          ((mrtAmpMatrix ω₀ s₁ s₂ θ).mulVec (u n) 2) *
            Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        mrtAmpMatrix_two_zero, mrtAmpMatrix_two_one, mrtAmpMatrix_two_two]
      rw [← hf (n + 1) j 2, h2, hf n (j - 1) 0, hf n (j - 1) 1, hf n (j - 1) 2, cexp_sub_one]
      push_cast
      ring
    exact h2'

/-- **Bridge from `IsMRTLBSolution` to `mrtAmpMatrix`**: if a complex Fourier mode
`fC n j i = u n i * exp (i j θ)` has real and imaginary parts solving the homogeneous MRT-LB
system `IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt 0` (with `dx ≠ 0` and `dt ≠ 0`), then its Fourier
amplitude vector advances by `u (n + 1) = (mrtAmpMatrix ω₀ s₁ s₂ θ) *ᵥ u n`. -/
theorem mrtAmpMatrix_mulVec_of_isMRTLBSolution {s₀ s₁ s₂ ω₀ dx dt θ : ℝ}
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) {u : ℕ → Fin 3 → ℂ} {φRe φIm : ℕ → ℤ → ℝ}
    (hRe : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt 0
      (fun n j i ↦ (u n i * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))).re) φRe)
    (hIm : IsMRTLBSolution s₀ s₁ s₂ ω₀ dx dt 0
      (fun n j i ↦ (u n i * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))).im) φIm)
    (n : ℕ) :
    u (n + 1) = (mrtAmpMatrix ω₀ s₁ s₂ θ).mulVec (u n) := by
  let f : ℤ → ℤ → Fin 3 → ℂ := fun m k i ↦
    u m.toNat i * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  have hf : ∀ m k i, f m k i = u m.toNat i * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) :=
    fun _ _ _ ↦ rfl
  have hRe0 := hRe.update_neg hdx hdt n 0
  have hIm0 := hIm.update_neg hdx hdt n 0
  have hRe1 := hRe.update_zero hdx hdt n 0
  have hIm1 := hIm.update_zero hdx hdt n 0
  have hRe2 := hRe.update_pos hdx hdt n 0
  have hIm2 := hIm.update_pos hdx hdt n 0
  have hφRe : ∀ k : ℤ, φRe n k =
      (∑ i : Fin 3, (u n i * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).re) := fun k ↦ by
    simpa [mul_zero, add_zero] using hRe.macroscopic_eq n k
  have hφIm : ∀ k : ℤ, φIm n k =
      (∑ i : Fin 3, (u n i * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))).im) := fun k ↦ by
    simpa [mul_zero, add_zero] using hIm.macroscopic_eq n k
  simp only [hφRe, hφIm, Fin.sum_univ_three, mul_zero, add_zero] at hRe0 hIm0 hRe1 hIm1 hRe2 hIm2
  have h0 : f ((n : ℤ) + 1) 0 0 =
      f (n : ℤ) (0 + 1) 0 - ((s₁ / 2 : ℝ) : ℂ) * (f (n : ℤ) (0 + 1) 0 - f (n : ℤ) (0 + 1) 2) +
        ((s₂ / 2 : ℝ) : ℂ) * f (n : ℤ) (0 + 1) 1 -
        ((ω₀ * s₂ / 2 : ℝ) : ℂ) * (f (n : ℤ) (0 + 1) 0 + f (n : ℤ) (0 + 1) 1 +
          f (n : ℤ) (0 + 1) 2) := by
    apply Complex.ext
    · simpa [f, Int.toNat_natCast, zero_add] using hRe0
    · simpa [f, Int.toNat_natCast, zero_add] using hIm0
  have h1 : f ((n : ℤ) + 1) 0 1 =
      f (n : ℤ) 0 1 - (s₂ : ℂ) * f (n : ℤ) 0 1 +
        ((ω₀ * s₂ : ℝ) : ℂ) * (f (n : ℤ) 0 0 + f (n : ℤ) 0 1 + f (n : ℤ) 0 2) := by
    apply Complex.ext
    · simpa [f, Int.toNat_natCast] using hRe1
    · simpa [f, Int.toNat_natCast] using hIm1
  have h2 : f ((n : ℤ) + 1) 0 2 =
      f (n : ℤ) (0 - 1) 2 + ((s₁ / 2 : ℝ) : ℂ) * (f (n : ℤ) (0 - 1) 0 - f (n : ℤ) (0 - 1) 2) +
        ((s₂ / 2 : ℝ) : ℂ) * f (n : ℤ) (0 - 1) 1 -
        ((ω₀ * s₂ / 2 : ℝ) : ℂ) * (f (n : ℤ) (0 - 1) 0 + f (n : ℤ) (0 - 1) 1 +
          f (n : ℤ) (0 - 1) 2) := by
    apply Complex.ext
    · simpa [f, Int.toNat_natCast, zero_sub] using hRe2
    · simpa [f, Int.toNat_natCast, zero_sub] using hIm2
  simpa [Int.toNat_natCast] using
    mrtAmpMatrix_mulVec_of_fourierMode (u := fun m ↦ u m.toNat) (n := (n : ℤ)) (j := 0)
      hf h0 h1 h2

/-- **Discrete Fourier-mode action for the homogeneous four-level FD scheme**: if a spatial
Fourier mode `φ n j = v n * exp (i j θ)` satisfies the homogeneous four-level macroscopic
finite-difference recurrence at `(n, j)`, then the three-level state vector evolves by
`![v (n + 1), v n, v (n - 1)] = ((fdAmpMatrix ω₀ s₁ s₂ θ).map (algebraMap ℝ ℂ)) *ᵥ
![v n, v (n - 1), v (n - 2)]`. -/
theorem fdAmpMatrix_mulVec_of_fourierMode {ω₀ s₁ s₂ θ : ℝ}
    {φ : ℤ → ℤ → ℂ} {v : ℤ → ℂ} {n j : ℤ}
    (hφ : ∀ m k, φ m k = v m * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
    (hevol : φ (n + 1) j =
      ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * φ n (j - 1) +
        (((ω₀ - 1) * s₂ + 1 : ℝ) : ℂ) * φ n j +
        ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * φ n (j + 1) +
        ((ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1 : ℝ) : ℂ) *
          φ (n - 1) (j - 1) +
        ((-ω₀ * s₁ * s₂ + ω₀ * s₂ + s₁ - 1 : ℝ) : ℂ) * φ (n - 1) j +
        ((ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1 : ℝ) : ℂ) *
          φ (n - 1) (j + 1) +
        (((s₁ - 1) * (s₂ - 1) : ℝ) : ℂ) * φ (n - 2) j) :
    ![v (n + 1), v n, v (n - 1)] =
      ((fdAmpMatrix ω₀ s₁ s₂ θ).map (algebraMap ℝ ℂ)).mulVec ![v n, v (n - 1), v (n - 2)] := by
  have hexp : Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  ext i
  fin_cases i
  · apply mul_right_cancel₀ hexp
    change v (n + 1) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) =
      (((fdAmpMatrix ω₀ s₁ s₂ θ).map (algebraMap ℝ ℂ)).mulVec
          ![v n, v (n - 1), v (n - 2)] 0) *
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
      fdAmpMatrix_zero_zero, fdAmpMatrix_zero_one, fdAmpMatrix_zero_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [← hφ (n + 1) j, hevol, hφ n (j - 1), hφ n j, hφ n (j + 1),
      hφ (n - 1) (j - 1), hφ (n - 1) j, hφ (n - 1) (j + 1), hφ (n - 2) j,
      cexp_add_one, cexp_sub_one]
    have hcos := cexp_add_cexp_neg θ
    change _ =
      (((2 * (1 - s₁ / 2 - ω₀ * s₂ / 2) * Real.cos θ + ((ω₀ - 1) * s₂ + 1) : ℝ) : ℂ) * v n +
        ((2 * (ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1) * Real.cos θ +
          (-ω₀ * s₁ * s₂ + ω₀ * s₂ + s₁ - 1) : ℝ) : ℂ) * v (n - 1) +
        (((s₁ - 1) * (s₂ - 1) : ℝ) : ℂ) * v (n - 2)) *
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
    push_cast
    linear_combination
      ((1 - (s₁ : ℂ) / 2 - (ω₀ : ℂ) * (s₂ : ℂ) / 2) * v n +
        ((ω₀ : ℂ) * (s₁ : ℂ) * (s₂ : ℂ) / 2 - (s₁ : ℂ) * (s₂ : ℂ) / 2 -
          (ω₀ : ℂ) * (s₂ : ℂ) / 2 + (s₁ : ℂ) / 2 + (s₂ : ℂ) - 1) * v (n - 1)) *
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) * hcos
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Bridge from `IsFourLevelFDSolution` to `fdAmpMatrix`**: if the real and imaginary parts of a
complex spatial Fourier mode `v n * exp (i j θ)` solve the homogeneous four-level finite-difference
scheme `IsFourLevelFDSolution ω₀ s₁ s₂ dt 0`, then for every `n ≥ 2` the three-level amplitude
vector advances by `![v (n + 1), v n, v (n - 1)] = ((fdAmpMatrix ω₀ s₁ s₂ θ).map
(algebraMap ℝ ℂ)) *ᵥ ![v n, v (n - 1), v (n - 2)]`. -/
theorem fdAmpMatrix_mulVec_of_isFourLevelFDSolution {ω₀ s₁ s₂ dt θ : ℝ} {v : ℕ → ℂ}
    (hRe : IsFourLevelFDSolution ω₀ s₁ s₂ dt 0
      (fun n j ↦ (v n * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))).re))
    (hIm : IsFourLevelFDSolution ω₀ s₁ s₂ dt 0
      (fun n j ↦ (v n * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))).im))
    {n : ℕ} (hn : 2 ≤ n) :
    ![v (n + 1), v n, v (n - 1)] =
      ((fdAmpMatrix ω₀ s₁ s₂ θ).map (algebraMap ℝ ℂ)).mulVec ![v n, v (n - 1), v (n - 2)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let vZ : ℤ → ℂ := fun k ↦ v k.toNat
  let φ : ℤ → ℤ → ℂ := fun k j ↦ vZ k * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
  have hφ : ∀ k j, φ k j = vZ k * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := fun _ _ ↦ rfl
  have hv0 : vZ ((m : ℤ) + 2 + 1) = v (m + 3) := by
    have heq : ((m : ℤ) + 2 + 1).toNat = m + 3 := by omega
    exact congrArg v heq
  have hv1 : vZ ((m : ℤ) + 2) = v (m + 2) := by
    have heq : ((m : ℤ) + 2).toNat = m + 2 := by omega
    exact congrArg v heq
  have hv2 : vZ ((m : ℤ) + 2 - 1) = v (m + 1) := by
    have heq : ((m : ℤ) + 2 - 1).toNat = m + 1 := by omega
    exact congrArg v heq
  have hv3 : vZ ((m : ℤ) + 2 - 2) = v m := by
    have heq : ((m : ℤ) + 2 - 2).toNat = m := by omega
    exact congrArg v heq
  have hv3' : vZ (m : ℤ) = v m := Int.toNat_natCast m ▸ rfl
  have ha1 : m + 2 + 1 = m + 3 := by omega
  have ha2 : m + 2 - 1 = m + 1 := by omega
  have ha3 : m + 2 - 2 = m := by omega
  have hReStep := hRe.step_eq (by omega : 2 ≤ m + 2) 0
  have hImStep := hIm.step_eq (by omega : 2 ≤ m + 2) 0
  rw [fdAlpha1_def, fdAlpha2_def, fdBeta1_def, fdBeta2_def, fdGamma_def, fdDelta_def,
    ha1, ha2, ha3] at hReStep hImStep
  simp only [mul_zero, add_zero] at hReStep hImStep
  have hevol : φ ((m : ℤ) + 2 + 1) 0 =
      ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * φ ((m : ℤ) + 2) (0 - 1) +
        (((ω₀ - 1) * s₂ + 1 : ℝ) : ℂ) * φ ((m : ℤ) + 2) 0 +
        ((1 - s₁ / 2 - ω₀ * s₂ / 2 : ℝ) : ℂ) * φ ((m : ℤ) + 2) (0 + 1) +
        ((ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1 : ℝ) : ℂ) *
          φ ((m : ℤ) + 2 - 1) (0 - 1) +
        ((-ω₀ * s₁ * s₂ + ω₀ * s₂ + s₁ - 1 : ℝ) : ℂ) * φ ((m : ℤ) + 2 - 1) 0 +
        ((ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1 : ℝ) : ℂ) *
          φ ((m : ℤ) + 2 - 1) (0 + 1) +
        (((s₁ - 1) * (s₂ - 1) : ℝ) : ℂ) * φ ((m : ℤ) + 2 - 2) 0 := by
    apply Complex.ext
    · simpa [φ, hv0, hv1, hv2, hv3, hv3'] using hReStep
    · simpa [φ, hv0, hv1, hv2, hv3, hv3'] using hImStep
  have hmul := fdAmpMatrix_mulVec_of_fourierMode (v := vZ) (n := (m : ℤ) + 2) (j := 0) hφ hevol
  simpa only [hv0, hv1, hv2, hv3, hv3', ha1, ha2, ha3] using hmul

/-- Trace of the macroscopic four-level FD amplification matrix `fdAmpMatrix`. -/
@[simp, grind =]
theorem fdAmpMatrix_trace (ω₀ s₁ s₂ θ : ℝ) :
    (fdAmpMatrix ω₀ s₁ s₂ θ).trace = -charPolyP2 ω₀ s₁ s₂ θ := by
  rw [Matrix.trace_fin_three, fdAmpMatrix_zero_zero, fdAmpMatrix_one_one, fdAmpMatrix_two_two,
    charPolyP2_def]
  ring

/-- Determinant of the macroscopic four-level FD amplification matrix `fdAmpMatrix`. -/
@[simp, grind =]
theorem fdAmpMatrix_det (ω₀ s₁ s₂ θ : ℝ) :
    (fdAmpMatrix ω₀ s₁ s₂ θ).det = -charPolyP0 s₁ s₂ := by
  rw [Matrix.det_fin_three, charPolyP0_def]
  simp only [fdAmpMatrix_zero_zero, fdAmpMatrix_zero_one, fdAmpMatrix_zero_two,
    fdAmpMatrix_one_zero, fdAmpMatrix_one_one, fdAmpMatrix_one_two,
    fdAmpMatrix_two_zero, fdAmpMatrix_two_one, fdAmpMatrix_two_two]
  ring

/-- Trace of the complex MRT-LB amplification matrix `mrtAmpMatrix`. -/
@[simp, grind =]
theorem mrtAmpMatrix_trace (ω₀ s₁ s₂ θ : ℝ) :
    (mrtAmpMatrix ω₀ s₁ s₂ θ).trace = -(charPolyP2 ω₀ s₁ s₂ θ : ℂ) := by
  rw [Matrix.trace_fin_three, mrtAmpMatrix_zero_zero, mrtAmpMatrix_one_one,
    mrtAmpMatrix_two_two, charPolyP2_def]
  have hcos := cexp_add_cexp_neg θ
  push_cast
  linear_combination (1 - (s₁ : ℂ) / 2 - (ω₀ : ℂ) * (s₂ : ℂ) / 2) * hcos

/-- Determinant of the complex MRT-LB amplification matrix `mrtAmpMatrix`. -/
@[simp, grind =]
theorem mrtAmpMatrix_det (ω₀ s₁ s₂ θ : ℝ) :
    (mrtAmpMatrix ω₀ s₁ s₂ θ).det = -(charPolyP0 s₁ s₂ : ℂ) := by
  rw [Matrix.det_fin_three, charPolyP0_def]
  simp only [mrtAmpMatrix_zero_zero, mrtAmpMatrix_zero_one, mrtAmpMatrix_zero_two,
    mrtAmpMatrix_one_zero, mrtAmpMatrix_one_one, mrtAmpMatrix_one_two,
    mrtAmpMatrix_two_zero, mrtAmpMatrix_two_one, mrtAmpMatrix_two_two]
  have hmul := cexp_mul_cexp_neg θ
  push_cast
  linear_combination ((1 - (s₁ : ℂ)) * (1 - (s₂ : ℂ))) * hmul

/-- The characteristic polynomial of the four-level FD amplification matrix `fdAmpMatrix` equals
`ampCharPoly`. -/
theorem fdAmpMatrix_charpoly (ω₀ s₁ s₂ θ : ℝ) :
    (fdAmpMatrix ω₀ s₁ s₂ θ).charpoly = ampCharPoly ω₀ s₁ s₂ θ := by
  rw [Matrix.charpoly_fin_three_eq, fdAmpMatrix_trace, fdAmpMatrix_det, ampCharPoly_def]
  have hm2 :
      (fdAmpMatrix ω₀ s₁ s₂ θ 0 0 * fdAmpMatrix ω₀ s₁ s₂ θ 1 1 -
          fdAmpMatrix ω₀ s₁ s₂ θ 0 1 * fdAmpMatrix ω₀ s₁ s₂ θ 1 0) +
        (fdAmpMatrix ω₀ s₁ s₂ θ 0 0 * fdAmpMatrix ω₀ s₁ s₂ θ 2 2 -
          fdAmpMatrix ω₀ s₁ s₂ θ 0 2 * fdAmpMatrix ω₀ s₁ s₂ θ 2 0) +
        (fdAmpMatrix ω₀ s₁ s₂ θ 1 1 * fdAmpMatrix ω₀ s₁ s₂ θ 2 2 -
          fdAmpMatrix ω₀ s₁ s₂ θ 1 2 * fdAmpMatrix ω₀ s₁ s₂ θ 2 1) =
        charPolyP1 ω₀ s₁ s₂ θ := by
    simp only [fdAmpMatrix_zero_zero, fdAmpMatrix_zero_one, fdAmpMatrix_zero_two,
      fdAmpMatrix_one_zero, fdAmpMatrix_one_one, fdAmpMatrix_one_two,
      fdAmpMatrix_two_zero, fdAmpMatrix_two_one, fdAmpMatrix_two_two, charPolyP1_def]
    ring
  rw [hm2, map_neg, map_neg]
  ring

/-- The characteristic polynomial of the complex MRT-LB amplification matrix `mrtAmpMatrix` equals
the complexification of `ampCharPoly`. -/
theorem mrtAmpMatrix_charpoly (ω₀ s₁ s₂ θ : ℝ) :
    (mrtAmpMatrix ω₀ s₁ s₂ θ).charpoly = (ampCharPoly ω₀ s₁ s₂ θ).map (algebraMap ℝ ℂ) := by
  rw [Matrix.charpoly_fin_three_eq, mrtAmpMatrix_trace, mrtAmpMatrix_det, ampCharPoly_def]
  have hm2 :
      (mrtAmpMatrix ω₀ s₁ s₂ θ 0 0 * mrtAmpMatrix ω₀ s₁ s₂ θ 1 1 -
          mrtAmpMatrix ω₀ s₁ s₂ θ 0 1 * mrtAmpMatrix ω₀ s₁ s₂ θ 1 0) +
        (mrtAmpMatrix ω₀ s₁ s₂ θ 0 0 * mrtAmpMatrix ω₀ s₁ s₂ θ 2 2 -
          mrtAmpMatrix ω₀ s₁ s₂ θ 0 2 * mrtAmpMatrix ω₀ s₁ s₂ θ 2 0) +
        (mrtAmpMatrix ω₀ s₁ s₂ θ 1 1 * mrtAmpMatrix ω₀ s₁ s₂ θ 2 2 -
          mrtAmpMatrix ω₀ s₁ s₂ θ 1 2 * mrtAmpMatrix ω₀ s₁ s₂ θ 2 1) =
        (charPolyP1 ω₀ s₁ s₂ θ : ℂ) := by
    simp only [mrtAmpMatrix_zero_zero, mrtAmpMatrix_zero_one, mrtAmpMatrix_zero_two,
      mrtAmpMatrix_one_zero, mrtAmpMatrix_one_one, mrtAmpMatrix_one_two,
      mrtAmpMatrix_two_zero, mrtAmpMatrix_two_one, mrtAmpMatrix_two_two, charPolyP1_def]
    have hcos := cexp_add_cexp_neg θ
    have hmul := cexp_mul_cexp_neg θ
    push_cast
    linear_combination
      ((1 - (s₁ : ℂ)) * (1 - (ω₀ : ℂ) * (s₂ : ℂ))) * hmul +
        (((s₁ : ℂ) - 2) * ((s₂ : ℂ) - 1) + (s₂ : ℂ) * (ω₀ : ℂ) * (1 - (s₁ : ℂ))) / 2 * hcos
  rw [hm2]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, map_neg]
  change _ = X ^ 3 + C (charPolyP2 ω₀ s₁ s₂ θ : ℂ) * X ^ 2 +
    C (charPolyP1 ω₀ s₁ s₂ θ : ℂ) * X + C (charPolyP0 s₁ s₂ : ℂ)
  ring

/-- The complex MRT-LB amplification matrix `mrtAmpMatrix` and the real four-level FD
amplification matrix `fdAmpMatrix` have identical characteristic polynomials (over `ℂ`). -/
theorem mrtAmpMatrix_charpoly_eq_fdAmpMatrix_charpoly (ω₀ s₁ s₂ θ : ℝ) :
    (mrtAmpMatrix ω₀ s₁ s₂ θ).charpoly =
      (fdAmpMatrix ω₀ s₁ s₂ θ).charpoly.map (algebraMap ℝ ℂ) := by
  rw [mrtAmpMatrix_charpoly, fdAmpMatrix_charpoly]

/-- Equivalent form stating that `mrtAmpMatrix` and the complexified matrix
`(fdAmpMatrix ω₀ s₁ s₂ θ).map (algebraMap ℝ ℂ)` have the exact same characteristic polynomial. -/
theorem mrtAmpMatrix_charpoly_eq_map_fdAmpMatrix_charpoly (ω₀ s₁ s₂ θ : ℝ) :
    (mrtAmpMatrix ω₀ s₁ s₂ θ).charpoly =
      ((fdAmpMatrix ω₀ s₁ s₂ θ).map (algebraMap ℝ ℂ)).charpoly := by
  rw [mrtAmpMatrix_charpoly_eq_fdAmpMatrix_charpoly, Matrix.charpoly_map]

end AmplificationMatrices

/-! ### 2. Möbius Transformation and Cubic Routh–Hurwitz / Unit-Disk Equivalence -/

section MobiusRouthHurwitz

/-- **Open-disk Cayley–Möbius mapping**: for every `z : ℂ` with `z ≠ 1`,
`‖(1 + z) / (1 - z)‖ < 1` if and only if `z.re < 0`. -/
theorem mobius_norm_lt_one_iff {z : ℂ} (hz : z ≠ 1) :
    ‖(1 + z) / (1 - z)‖ < 1 ↔ z.re < 0 := by
  have hneg : (1 + z) / (1 - z) = -((z + 1) / (z - 1)) := by
    have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have h2 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp [h1, h2]
    ring
  rw [hneg, norm_neg, Polynomial.norm_cayley_lt_one_iff hz]

/-- **Unit-circle Cayley–Möbius mapping**: for every `z : ℂ` with `z ≠ 1`,
`‖(1 + z) / (1 - z)‖ = 1` if and only if `z.re = 0`. -/
theorem mobius_norm_eq_one_iff {z : ℂ} (hz : z ≠ 1) :
    ‖(1 + z) / (1 - z)‖ = 1 ↔ z.re = 0 := by
  have hsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hden_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr hsub
  rw [norm_div, div_eq_one_iff_eq hden_pos.ne',
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, zero_add, zero_sub]
  constructor <;> intro h <;> nlinarith

/-- **Möbius-transformed cubic polynomial identity**: substituting `λ = (1 + z) / (1 - z)`
(`z ≠ 1`) into `λ³ + p₂ λ² + p₁ λ + p₀` and clearing `(1 - z)³` yields the cubic polynomial with
coefficients `1 - p₀ + p₁ - p₂`, `3 + 3 p₀ - p₁ - p₂`, `3 - 3 p₀ - p₁ + p₂`, and
`1 + p₀ + p₁ + p₂`. -/
theorem mobius_cubic_identity (p₀ p₁ p₂ : ℝ) {z : ℂ} (hz : z ≠ 1) :
    (1 - z) ^ 3 *
        (((1 + z) / (1 - z)) ^ 3 + (p₂ : ℂ) * ((1 + z) / (1 - z)) ^ 2 +
          (p₁ : ℂ) * ((1 + z) / (1 - z)) + (p₀ : ℂ)) =
      ((1 - p₀ + p₁ - p₂ : ℝ) : ℂ) * z ^ 3 +
        ((3 + 3 * p₀ - p₁ - p₂ : ℝ) : ℂ) * z ^ 2 +
        ((3 - 3 * p₀ - p₁ + p₂ : ℝ) : ℂ) * z +
        ((1 + p₀ + p₁ + p₂ : ℝ) : ℂ) := by
  have hsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  push_cast
  field_simp [hsub]
  ring

/-- **Equivalence between the raw and simplified cubic Routh–Hurwitz systems**: for all real
coefficients `p₀, p₁, p₂`, the five strict positivity conditions on the Möbius-transformed cubic
are equivalent to the simplified five-inequality system replacing the middle two linear forms by
`1 - p₀ > 0` and `1 + p₀ > 0`. -/
theorem routhHurwitz_eq4_7_iff_eq4_8 (p₀ p₁ p₂ : ℝ) :
    (0 < 1 - p₀ + p₁ - p₂ ∧ 0 < 3 + 3 * p₀ - p₁ - p₂ ∧
      0 < 3 - 3 * p₀ - p₁ + p₂ ∧ 0 < 1 + p₀ + p₁ + p₂ ∧
      0 < 1 - p₁ + p₀ * p₂ - p₀ ^ 2) ↔
    (0 < 1 - p₀ + p₁ - p₂ ∧ 0 < 1 - p₀ ∧ 0 < 1 + p₀ ∧
      0 < 1 + p₀ + p₁ + p₂ ∧ 0 < 1 - p₁ + p₀ * p₂ - p₀ ^ 2) := by
  set c₃ : ℝ := 1 - p₀ + p₁ - p₂
  set c₂ : ℝ := 3 + 3 * p₀ - p₁ - p₂
  set c₁ : ℝ := 3 - 3 * p₀ - p₁ + p₂
  set c₀ : ℝ := 1 + p₀ + p₁ + p₂
  set d : ℝ := 1 - p₁ + p₀ * p₂ - p₀ ^ 2
  constructor
  · rintro ⟨hc₃, hc₂, hc₁, hc₀, hd⟩
    exact ⟨hc₃, by dsimp [c₃, c₁] at *; linarith, by dsimp [c₂, c₀] at *; linarith, hc₀, hd⟩
  · rintro ⟨hc₃, hm, hp, hc₀, hd⟩
    have hprod_id : c₂ * c₁ - c₃ * c₀ = 8 * d := by dsimp [c₃, c₂, c₁, c₀, d]; ring
    have hprod_pos : 0 < c₂ * c₁ := by nlinarith
    have hcomb_id : (1 - p₀) * c₂ + (1 + p₀) * c₁ = 4 * (1 - p₀) * (1 + p₀) + 2 * d := by
      dsimp [c₂, c₁, d]; ring
    have hcomb_pos : 0 < (1 - p₀) * c₂ + (1 + p₀) * c₁ := by nlinarith
    have hc₂ : 0 < c₂ := by
      by_contra hle
      push Not at hle
      have hc₁_le : c₁ ≤ 0 := by nlinarith
      nlinarith
    have hc₁ : 0 < c₁ := by nlinarith
    exact ⟨hc₃, hc₂, hc₁, hc₀, hd⟩

/-- **Unit-disk stability characterization in simplified Routh–Hurwitz form**: a real monic cubic
`X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀` has all complex roots strictly inside the open unit disk
if and only if `0 < 1 - p₀ + p₁ - p₂`, `0 < 1 - p₀`, `0 < 1 + p₀`, `0 < 1 + p₀ + p₁ + p₂`, and
`0 < 1 - p₁ + p₀ * p₂ - p₀ ^ 2`. -/
theorem hasRootsInUnitDisk_cubic_iff_eq4_8 (p₀ p₁ p₂ : ℝ) :
    (X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀).HasRootsInUnitDisk ↔
      0 < 1 - p₀ + p₁ - p₂ ∧ 0 < 1 - p₀ ∧ 0 < 1 + p₀ ∧
        0 < 1 + p₀ + p₁ + p₂ ∧ 0 < 1 - p₁ + p₀ * p₂ - p₀ ^ 2 := by
  have heq :
      (X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀).HasRootsInUnitDisk ↔
        ∀ z : ℂ, z ^ 3 + (p₂ : ℂ) * z ^ 2 + (p₁ : ℂ) * z + (p₀ : ℂ) = 0 → ‖z‖ < 1 := by
    simp only [Polynomial.hasRootsInUnitDisk_iff, map_add, map_mul, map_pow, aeval_X, aeval_C]
    rfl
  rw [heq, Polynomial.forall_norm_lt_one_of_cubic_iff]
  constructor
  · rintro ⟨hp1, hpm1, hp0_abs, hdet_abs⟩
    obtain ⟨hp0_l, hp0_u⟩ := abs_lt.mp hp0_abs
    obtain ⟨hdet_l, _⟩ := abs_lt.mp hdet_abs
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hc₃, hm, hp, hc₀, hd⟩
    have hupper : p₀ * p₂ - p₁ < 1 - p₀ ^ 2 := by
      have hid :
          (1 - p₀) * (1 + p₀ + p₁ + p₂) + (1 + p₀) * (1 - p₀ + p₁ - p₂) =
            2 * (1 - p₀ ^ 2 - (p₀ * p₂ - p₁)) := by
        ring
      have hpos : 0 < (1 - p₀) * (1 + p₀ + p₁ + p₂) + (1 + p₀) * (1 - p₀ + p₁ - p₂) := by
        nlinarith
      linarith
    exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩,
      abs_lt.mpr ⟨by linarith, hupper⟩⟩

/-- **Unit-disk stability characterization in raw Routh–Hurwitz form**: combines
`hasRootsInUnitDisk_cubic_iff_eq4_8` with `routhHurwitz_eq4_7_iff_eq4_8`. -/
theorem hasRootsInUnitDisk_cubic_iff_eq4_7 (p₀ p₁ p₂ : ℝ) :
    (X ^ 3 + C p₂ * X ^ 2 + C p₁ * X + C p₀).HasRootsInUnitDisk ↔
      0 < 1 - p₀ + p₁ - p₂ ∧ 0 < 3 + 3 * p₀ - p₁ - p₂ ∧
        0 < 3 - 3 * p₀ - p₁ + p₂ ∧ 0 < 1 + p₀ + p₁ + p₂ ∧
        0 < 1 - p₁ + p₀ * p₂ - p₀ ^ 2 := by
  rw [hasRootsInUnitDisk_cubic_iff_eq4_8, ← routhHurwitz_eq4_7_iff_eq4_8]

end MobiusRouthHurwitz

/-! ### 3. Verification of the Stability Inequalities for `Real.cos θ ≠ 1` -/

section StrictStability

private lemma one_sub_cos_pos {θ : ℝ} (hcos : Real.cos θ ≠ 1) : 0 < 1 - Real.cos θ := by
  have hle : Real.cos θ ≤ 1 := Real.cos_le_one θ
  exact sub_pos.mpr (lt_of_le_of_ne hle hcos)

private lemma one_sub_cos_le_two (θ : ℝ) : 1 - Real.cos θ ≤ 2 := by
  linarith [Real.neg_one_le_cos θ]

private lemma one_add_cos_nonneg (θ : ℝ) : 0 ≤ 1 + Real.cos θ := by
  linarith [Real.neg_one_le_cos θ]

/-- Algebraic factorization of the first simplified Routh–Hurwitz expression
`1 - p₀ + p₁ - p₂`. -/
theorem eq4_9a_eq (ω₀ s₁ s₂ θ : ℝ) :
    1 - charPolyP0 s₁ s₂ + charPolyP1 ω₀ s₁ s₂ θ - charPolyP2 ω₀ s₁ s₂ θ =
      (2 - s₁) * (2 - s₂) * (1 + Real.cos θ) + s₁ * s₂ * ω₀ * (1 - Real.cos θ) := by
  rw [charPolyP0_def, charPolyP1_def, charPolyP2_def]
  ring

/-- Strict positivity of `1 - p₀ + p₁ - p₂` when `0 < ω₀`, `s₁, s₂ ∈ (0, 2)`, and
`Real.cos θ ≠ 1`. -/
theorem eq4_9a_pos {ω₀ s₁ s₂ θ : ℝ} (hω₀ : 0 < ω₀) (hs₁ : 0 < s₁) (hs₁' : s₁ < 2)
    (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) (hcos : Real.cos θ ≠ 1) :
    0 < 1 - charPolyP0 s₁ s₂ + charPolyP1 ω₀ s₁ s₂ θ - charPolyP2 ω₀ s₁ s₂ θ := by
  rw [eq4_9a_eq]
  have h1 : 0 ≤ (2 - s₁) * (2 - s₂) * (1 + Real.cos θ) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (one_add_cos_nonneg θ)
  have h2 : 0 < s₁ * s₂ * ω₀ * (1 - Real.cos θ) :=
    mul_pos (mul_pos (mul_pos hs₁ hs₂) hω₀) (one_sub_cos_pos hcos)
  linarith

/-- Strict positivity of `1 + p₀ = 1 + (s₁ - 1) * (1 - s₂)` for `s₁, s₂ ∈ (0, 2)`. -/
theorem eq4_9b_pos {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) :
    0 < 1 + charPolyP0 s₁ s₂ := by
  rw [charPolyP0_def]
  have hid : 1 + (s₁ - 1) * (1 - s₂) = (s₁ * (2 - s₂) + s₂ * (2 - s₁)) / 2 := by ring
  rw [hid]
  have h1 : 0 < s₁ * (2 - s₂) := mul_pos hs₁ (by linarith)
  have h2 : 0 < s₂ * (2 - s₁) := mul_pos hs₂ (by linarith)
  linarith

/-- Strict positivity of `1 - p₀ = 1 - (s₁ - 1) * (1 - s₂)` for `s₁, s₂ ∈ (0, 2)`. -/
theorem eq4_9c_pos {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) :
    0 < 1 - charPolyP0 s₁ s₂ := by
  rw [charPolyP0_def]
  have hid : 1 - (s₁ - 1) * (1 - s₂) = ((2 - s₁) * (2 - s₂) + s₁ * s₂) / 2 := by ring
  rw [hid]
  have h1 : 0 < (2 - s₁) * (2 - s₂) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < s₁ * s₂ := mul_pos hs₁ hs₂
  linarith

/-- Algebraic factorization of the fourth simplified Routh–Hurwitz expression
`1 + p₀ + p₁ + p₂`. -/
theorem eq4_9d_eq (ω₀ s₁ s₂ θ : ℝ) :
    1 + charPolyP0 s₁ s₂ + charPolyP1 ω₀ s₁ s₂ θ + charPolyP2 ω₀ s₁ s₂ θ =
      s₂ * (1 - Real.cos θ) * (2 - s₁) * (1 - ω₀) := by
  rw [charPolyP0_def, charPolyP1_def, charPolyP2_def]
  ring

/-- Strict positivity of `1 + p₀ + p₁ + p₂` when `ω₀ < 1`, `s₁ < 2`, `0 < s₂`, and
`Real.cos θ ≠ 1`. -/
theorem eq4_9d_pos {ω₀ s₁ s₂ θ : ℝ} (hω₀' : ω₀ < 1) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂)
    (hcos : Real.cos θ ≠ 1) :
    0 < 1 + charPolyP0 s₁ s₂ + charPolyP1 ω₀ s₁ s₂ θ + charPolyP2 ω₀ s₁ s₂ θ := by
  rw [eq4_9d_eq]
  exact mul_pos (mul_pos (mul_pos hs₂ (one_sub_cos_pos hcos)) (by linarith)) (by linarith)

/-- Coefficient `A(ω₀, s₁, s₂)` multiplying `1 - cos θ` in the fifth Routh–Hurwitz quantity
`1 - p₀² - p₁ + p₀ p₂`. -/
def routhA (ω₀ s₁ s₂ : ℝ) : ℝ :=
  s₁ * (1 - s₂) * (2 - s₁) + ω₀ * s₂ * (1 - s₁) * (2 - s₂)

/-- Definitional equality for `routhA`. -/
theorem routhA_def (ω₀ s₁ s₂ : ℝ) :
    routhA ω₀ s₁ s₂ = s₁ * (1 - s₂) * (2 - s₁) + ω₀ * s₂ * (1 - s₁) * (2 - s₂) :=
  rfl

/-- Constant term `B(s₁, s₂)` in the fifth Routh–Hurwitz quantity `1 - p₀² - p₁ + p₀ p₂`. -/
def routhB (s₁ s₂ : ℝ) : ℝ :=
  s₁ * s₂ * (s₁ + s₂ - s₁ * s₂)

/-- Definitional equality for `routhB`. -/
theorem routhB_def (s₁ s₂ : ℝ) : routhB s₁ s₂ = s₁ * s₂ * (s₁ + s₂ - s₁ * s₂) := rfl

/-- Auxiliary comparison quantity `C(s₁, s₂)` used in the fourth parameter quadrant
`1 < s₁ < 2` and `1 < s₂ < 2`. -/
def routhC (s₁ s₂ : ℝ) : ℝ :=
  s₁ * (1 - s₂) * (2 - s₁) + s₂ * (1 - s₁) * (2 - s₂)

/-- Definitional equality for `routhC`. -/
theorem routhC_def (s₁ s₂ : ℝ) :
    routhC s₁ s₂ = s₁ * (1 - s₂) * (2 - s₁) + s₂ * (1 - s₁) * (2 - s₂) :=
  rfl

/-- Equivalent factored form `B = s₁ s₂ [1 - (1 - s₁)(1 - s₂)]` of `routhB`. -/
theorem routhB_eq (s₁ s₂ : ℝ) :
    routhB s₁ s₂ = s₁ * s₂ * (1 - (1 - s₁) * (1 - s₂)) := by
  rw [routhB_def]
  ring

/-- Strict positivity of `routhB s₁ s₂` for all `s₁, s₂ ∈ (0, 2)`. -/
theorem routhB_pos {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) :
    0 < routhB s₁ s₂ := by
  rw [routhB_def]
  have hmid : 0 < s₁ + s₂ - s₁ * s₂ := by
    have hid : s₁ + s₂ - s₁ * s₂ = (s₁ * (2 - s₂) + s₂ * (2 - s₁)) / 2 := by ring
    rw [hid]
    have h1 : 0 < s₁ * (2 - s₂) := mul_pos hs₁ (by linarith)
    have h2 : 0 < s₂ * (2 - s₁) := mul_pos hs₂ (by linarith)
    linarith
  exact mul_pos (mul_pos hs₁ hs₂) hmid

/-- Exact decomposition `1 - p₀² - p₁ + p₀ p₂ = A (1 - cos θ) + B`. -/
theorem eq4_9e_eq (ω₀ s₁ s₂ θ : ℝ) :
    1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
        charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ =
      routhA ω₀ s₁ s₂ * (1 - Real.cos θ) + routhB s₁ s₂ := by
  rw [charPolyP0_def, charPolyP1_def, charPolyP2_def, routhA_def, routhB_def]
  ring

/-- Quadrant (i) nonnegativity: when `0 ≤ ω₀`, `0 < s₁ ≤ 1`, and `0 < s₂ ≤ 1`, we have
`0 ≤ routhA ω₀ s₁ s₂`. -/
theorem routhA_nonneg_case_i {ω₀ s₁ s₂ : ℝ} (hω₀ : 0 ≤ ω₀) (hs₁ : 0 < s₁) (hs₁1 : s₁ ≤ 1)
    (hs₂ : 0 < s₂) (hs₂1 : s₂ ≤ 1) : 0 ≤ routhA ω₀ s₁ s₂ := by
  rw [routhA_def]
  have h1 : 0 ≤ s₁ * (1 - s₂) * (2 - s₁) :=
    mul_nonneg (mul_nonneg hs₁.le (by linarith)) (by linarith)
  have h2 : 0 ≤ ω₀ * s₂ * (1 - s₁) * (2 - s₂) :=
    mul_nonneg (mul_nonneg (mul_nonneg hω₀ hs₂.le) (by linarith)) (by linarith)
  linarith

/-- Quadrant (i) positivity: when `0 ≤ ω₀`, `0 < s₁ ≤ 1`, `0 < s₂ ≤ 1`, and `Real.cos θ ≠ 1`,
the fifth Routh–Hurwitz quantity `1 - p₀² - p₁ + p₀ p₂` is strictly positive. -/
theorem eq4_10e_pos {ω₀ s₁ s₂ θ : ℝ} (hω₀ : 0 ≤ ω₀) (hs₁ : 0 < s₁) (hs₁1 : s₁ ≤ 1)
    (hs₂ : 0 < s₂) (hs₂1 : s₂ ≤ 1) (hcos : Real.cos θ ≠ 1) :
    0 < 1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
      charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ := by
  rw [eq4_9e_eq]
  have hA : 0 ≤ routhA ω₀ s₁ s₂ := routhA_nonneg_case_i hω₀ hs₁ hs₁1 hs₂ hs₂1
  have hB : 0 < routhB s₁ s₂ := routhB_pos hs₁ (by linarith) hs₂ (by linarith)
  have hterm : 0 ≤ routhA ω₀ s₁ s₂ * (1 - Real.cos θ) :=
    mul_nonneg hA (one_sub_cos_pos hcos).le
  linarith

/-- Quadrant (ii) lower bound on `routhA`: when `0 ≤ ω₀`, `s₁ ≤ 1`, `0 < s₂ < 2`,
`s₁ * (1 - s₂) * (2 - s₁) ≤ routhA ω₀ s₁ s₂`. -/
theorem eq4_11_ge {ω₀ s₁ s₂ : ℝ} (hω₀ : 0 ≤ ω₀) (hs₁1 : s₁ ≤ 1) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) :
    s₁ * (1 - s₂) * (2 - s₁) ≤ routhA ω₀ s₁ s₂ := by
  rw [routhA_def]
  have h2 : 0 ≤ ω₀ * s₂ * (1 - s₁) * (2 - s₂) :=
    mul_nonneg (mul_nonneg (mul_nonneg hω₀ hs₂.le) (by linarith)) (by linarith)
  linarith

/-- Quadrant (ii) algebraic identity
`2 s₁ (1 - s₂) (2 - s₁) + B = s₁ (2 - s₂) [1 + (1 - s₁)(1 - s₂)]`. -/
theorem eq4_11a_eq (s₁ s₂ : ℝ) :
    2 * s₁ * (1 - s₂) * (2 - s₁) + routhB s₁ s₂ =
      s₁ * (2 - s₂) * (1 + (1 - s₁) * (1 - s₂)) := by
  rw [routhB_def]
  ring

/-- Quadrant (ii) lower bound on `1 - p₀² - p₁ + p₀ p₂` when `0 ≤ ω₀`, `0 < s₁ ≤ 1`, and
`1 < s₂ < 2`. -/
theorem eq4_11a_ge {ω₀ s₁ s₂ : ℝ} (θ : ℝ) (hω₀ : 0 ≤ ω₀) (hs₁ : 0 < s₁) (hs₁1 : s₁ ≤ 1)
    (hs₂1 : 1 < s₂) (hs₂' : s₂ < 2) :
    s₁ * (2 - s₂) * (1 + (1 - s₁) * (1 - s₂)) ≤
      1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
        charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ := by
  rw [eq4_9e_eq, ← eq4_11a_eq]
  have hA : s₁ * (1 - s₂) * (2 - s₁) ≤ routhA ω₀ s₁ s₂ :=
    eq4_11_ge hω₀ hs₁1 (by linarith) hs₂'
  have h1c_nn : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have h1c_le : 1 - Real.cos θ ≤ 2 := one_sub_cos_le_two θ
  have hneg : s₁ * (1 - s₂) * (2 - s₁) < 0 := by
    have hpos : 0 < s₁ * (s₂ - 1) * (2 - s₁) :=
      mul_pos (mul_pos hs₁ (by linarith)) (by linarith)
    linarith
  have hstep1 : s₁ * (1 - s₂) * (2 - s₁) * (1 - Real.cos θ) ≤ routhA ω₀ s₁ s₂ * (1 - Real.cos θ) :=
    mul_le_mul_of_nonneg_right hA h1c_nn
  have hstep2 : 2 * s₁ * (1 - s₂) * (2 - s₁) ≤ s₁ * (1 - s₂) * (2 - s₁) * (1 - Real.cos θ) := by
    nlinarith
  linarith

/-- Quadrant (ii) positivity: when `0 ≤ ω₀`, `0 < s₁ ≤ 1`, and `1 < s₂ < 2`,
`1 - p₀² - p₁ + p₀ p₂ > 0`. -/
theorem eq4_11a_pos {ω₀ s₁ s₂ : ℝ} (θ : ℝ) (hω₀ : 0 ≤ ω₀) (hs₁ : 0 < s₁) (hs₁1 : s₁ ≤ 1)
    (hs₂1 : 1 < s₂) (hs₂' : s₂ < 2) :
    0 < 1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
      charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ := by
  have hge := eq4_11a_ge θ hω₀ hs₁ hs₁1 hs₂1 hs₂'
  have hfactor : 0 < 1 + (1 - s₁) * (1 - s₂) := by
    have hid : 1 + (1 - s₁) * (1 - s₂) = ((2 - s₁) * (2 - s₂) + s₁ * s₂) / 2 := by ring
    rw [hid]
    have h1 : 0 < (2 - s₁) * (2 - s₂) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < s₁ * s₂ := mul_pos hs₁ (by linarith)
    linarith
  have hpos : 0 < s₁ * (2 - s₂) * (1 + (1 - s₁) * (1 - s₂)) :=
    mul_pos (mul_pos hs₁ (by linarith)) hfactor
  linarith

/-- Quadrant (iii) strict lower bound on `routhA`: when `ω₀ < 1`, `1 < s₁ < 2`, and
`0 < s₂ ≤ 1`, `s₂ * (1 - s₁) * (2 - s₂) < routhA ω₀ s₁ s₂`. -/
theorem eq4_12_gt {ω₀ s₁ s₂ : ℝ} (hω₀' : ω₀ < 1) (hs₁1 : 1 < s₁) (hs₁' : s₁ < 2)
    (hs₂ : 0 < s₂) (hs₂1 : s₂ ≤ 1) :
    s₂ * (1 - s₁) * (2 - s₂) < routhA ω₀ s₁ s₂ := by
  rw [routhA_def]
  have h1 : 0 ≤ s₁ * (1 - s₂) * (2 - s₁) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hdiff : 0 < (1 - ω₀) * s₂ * (s₁ - 1) * (2 - s₂) :=
    mul_pos (mul_pos (mul_pos (by linarith) hs₂) (by linarith)) (by linarith)
  have h2 : s₂ * (1 - s₁) * (2 - s₂) < ω₀ * s₂ * (1 - s₁) * (2 - s₂) := by linarith
  linarith

/-- Quadrant (iii) algebraic identity
`2 s₂ (1 - s₁) (2 - s₂) + B = s₂ (2 - s₁) [1 + (1 - s₁)(1 - s₂)]`. -/
theorem eq4_12a_eq (s₁ s₂ : ℝ) :
    2 * s₂ * (1 - s₁) * (2 - s₂) + routhB s₁ s₂ =
      s₂ * (2 - s₁) * (1 + (1 - s₁) * (1 - s₂)) := by
  rw [routhB_def]
  ring

/-- Quadrant (iii) strict lower bound on `1 - p₀² - p₁ + p₀ p₂` when `ω₀ < 1`, `1 < s₁ < 2`,
`0 < s₂ ≤ 1`, and `Real.cos θ ≠ 1`. -/
theorem eq4_12a_gt {ω₀ s₁ s₂ θ : ℝ} (hω₀' : ω₀ < 1) (hs₁1 : 1 < s₁) (hs₁' : s₁ < 2)
    (hs₂ : 0 < s₂) (hs₂1 : s₂ ≤ 1) (hcos : Real.cos θ ≠ 1) :
    s₂ * (2 - s₁) * (1 + (1 - s₁) * (1 - s₂)) <
      1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
        charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ := by
  rw [eq4_9e_eq, ← eq4_12a_eq]
  have hA : s₂ * (1 - s₁) * (2 - s₂) < routhA ω₀ s₁ s₂ := eq4_12_gt hω₀' hs₁1 hs₁' hs₂ hs₂1
  have h1c_pos : 0 < 1 - Real.cos θ := one_sub_cos_pos hcos
  have h1c_le : 1 - Real.cos θ ≤ 2 := one_sub_cos_le_two θ
  have hneg : s₂ * (1 - s₁) * (2 - s₂) < 0 := by
    have hpos : 0 < s₂ * (s₁ - 1) * (2 - s₂) :=
      mul_pos (mul_pos hs₂ (by linarith)) (by linarith)
    linarith
  have hstep1 :
      s₂ * (1 - s₁) * (2 - s₂) * (1 - Real.cos θ) < routhA ω₀ s₁ s₂ * (1 - Real.cos θ) :=
    mul_lt_mul_of_pos_right hA h1c_pos
  have hstep2 : 2 * s₂ * (1 - s₁) * (2 - s₂) ≤ s₂ * (1 - s₁) * (2 - s₂) * (1 - Real.cos θ) := by
    nlinarith
  linarith

/-- Quadrant (iii) positivity: when `ω₀ < 1`, `1 < s₁ < 2`, `0 < s₂ ≤ 1`, and `Real.cos θ ≠ 1`,
`1 - p₀² - p₁ + p₀ p₂ > 0`. -/
theorem eq4_12a_pos {ω₀ s₁ s₂ θ : ℝ} (hω₀' : ω₀ < 1) (hs₁1 : 1 < s₁) (hs₁' : s₁ < 2)
    (hs₂ : 0 < s₂) (hs₂1 : s₂ ≤ 1) (hcos : Real.cos θ ≠ 1) :
    0 < 1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
      charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ := by
  have hgt := eq4_12a_gt hω₀' hs₁1 hs₁' hs₂ hs₂1 hcos
  have hfactor : 0 < 1 + (1 - s₁) * (1 - s₂) := by
    have hid : 1 + (1 - s₁) * (1 - s₂) = ((2 - s₁) * (2 - s₂) + s₁ * s₂) / 2 := by ring
    rw [hid]
    have h1 : 0 < (2 - s₁) * (2 - s₂) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < s₁ * s₂ := mul_pos (by linarith) hs₂
    linarith
  have hpos : 0 < s₂ * (2 - s₁) * (1 + (1 - s₁) * (1 - s₂)) :=
    mul_pos (mul_pos hs₂ (by linarith)) hfactor
  linarith

/-- Quadrant (iv) strict comparison `routhC s₁ s₂ < routhA ω₀ s₁ s₂` when `ω₀ < 1`,
`1 < s₁ < 2`, and `1 < s₂ < 2`. -/
theorem eq4_13_gt {ω₀ s₁ s₂ : ℝ} (hω₀' : ω₀ < 1) (hs₁1 : 1 < s₁) (hs₂1 : 1 < s₂) (hs₂' : s₂ < 2) :
    routhC s₁ s₂ < routhA ω₀ s₁ s₂ := by
  rw [routhC_def, routhA_def]
  have hdiff : 0 < (1 - ω₀) * s₂ * (s₁ - 1) * (2 - s₂) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  linarith

/-- Quadrant (iv) algebraic identity
`2 C + B = (2 - s₁) (2 - s₂) [1 + (s₁ - 1) (1 - s₂)]`. -/
theorem eq4_13a_eq (s₁ s₂ : ℝ) :
    2 * routhC s₁ s₂ + routhB s₁ s₂ =
      (2 - s₁) * (2 - s₂) * (1 + (s₁ - 1) * (1 - s₂)) := by
  rw [routhC_def, routhB_def]
  ring

/-- **Repaired Quadrant (iv) inequality chain**: when `0 < ω₀ < 1`, `1 < s₁ < 2`, and
`1 < s₂ < 2`, the fifth Routh–Hurwitz quantity satisfies the sharp chain
`1 - p₀² - p₁ + p₀ p₂ ≥ 2 A + B > 2 C + B = (2 - s₁)(2 - s₂)[1 + (s₁ - 1)(1 - s₂)] > 0`
for every `θ : ℝ` (with equality in the first step attained at `cos θ = -1`). -/
theorem eq4_13a_repaired {ω₀ s₁ s₂ : ℝ} (θ : ℝ) (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1)
    (hs₁1 : 1 < s₁) (hs₁' : s₁ < 2) (hs₂1 : 1 < s₂) (hs₂' : s₂ < 2) :
    2 * routhA ω₀ s₁ s₂ + routhB s₁ s₂ ≤
        1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
          charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ ∧
      2 * routhC s₁ s₂ + routhB s₁ s₂ < 2 * routhA ω₀ s₁ s₂ + routhB s₁ s₂ ∧
      0 < 2 * routhC s₁ s₂ + routhB s₁ s₂ := by
  have hA_neg : routhA ω₀ s₁ s₂ < 0 := by
    rw [routhA_def]
    have h1 : 0 < s₁ * (s₂ - 1) * (2 - s₁) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have h2 : 0 < ω₀ * s₂ * (s₁ - 1) * (2 - s₂) :=
      mul_pos (mul_pos (mul_pos hω₀ (by linarith)) (by linarith)) (by linarith)
    linarith
  have h1c_le : 1 - Real.cos θ ≤ 2 := one_sub_cos_le_two θ
  have hAC : routhC s₁ s₂ < routhA ω₀ s₁ s₂ := eq4_13_gt hω₀' hs₁1 hs₂1 hs₂'
  have hCB_pos : 0 < 2 * routhC s₁ s₂ + routhB s₁ s₂ := by
    rw [eq4_13a_eq]
    have hmid : 0 < 1 + (s₁ - 1) * (1 - s₂) := by
      have hid : 1 + (s₁ - 1) * (1 - s₂) = (s₁ * (2 - s₂) + s₂ * (2 - s₁)) / 2 := by ring
      rw [hid]
      have h1 : 0 < s₁ * (2 - s₂) := mul_pos (by linarith) (by linarith)
      have h2 : 0 < s₂ * (2 - s₁) := mul_pos (by linarith) (by linarith)
      linarith
    exact mul_pos (mul_pos (by linarith) (by linarith)) hmid
  refine ⟨?_, by linarith, hCB_pos⟩
  rw [eq4_9e_eq]
  nlinarith

/-- Quadrant (iv) positivity: when `0 < ω₀ < 1`, `1 < s₁ < 2`, and `1 < s₂ < 2`,
`1 - p₀² - p₁ + p₀ p₂ > 0`. -/
theorem eq4_13a_pos {ω₀ s₁ s₂ : ℝ} (θ : ℝ) (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1)
    (hs₁1 : 1 < s₁) (hs₁' : s₁ < 2) (hs₂1 : 1 < s₂) (hs₂' : s₂ < 2) :
    0 < 1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
      charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ := by
  obtain ⟨h1, h2, h3⟩ := eq4_13a_repaired θ hω₀ hω₀' hs₁1 hs₁' hs₂1 hs₂'
  linarith

/-- **Fifth simplified Routh–Hurwitz inequality across all four parameter quadrants**: for all
`0 < ω₀ < 1`, `0 < s₁ < 2`, `0 < s₂ < 2`, and `Real.cos θ ≠ 1`, we have
`0 < 1 - p₁ + p₀ p₂ - p₀²`. -/
theorem eq4_8e_pos {ω₀ s₁ s₂ θ : ℝ} (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1)
    (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) (hcos : Real.cos θ ≠ 1) :
    0 < 1 - charPolyP1 ω₀ s₁ s₂ θ + charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ -
      charPolyP0 s₁ s₂ ^ 2 := by
  have hrew :
      1 - charPolyP1 ω₀ s₁ s₂ θ + charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ -
          charPolyP0 s₁ s₂ ^ 2 =
        1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
          charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ := by
    ring
  rw [hrew]
  rcases le_or_gt s₁ 1 with hs₁1 | hs₁1
  · rcases le_or_gt s₂ 1 with hs₂1 | hs₂1
    · exact eq4_10e_pos hω₀.le hs₁ hs₁1 hs₂ hs₂1 hcos
    · exact eq4_11a_pos θ hω₀.le hs₁ hs₁1 hs₂1 hs₂'
  · rcases le_or_gt s₂ 1 with hs₂1 | hs₂1
    · exact eq4_12a_pos hω₀' hs₁1 hs₁' hs₂ hs₂1 hcos
    · exact eq4_13a_pos θ hω₀ hω₀' hs₁1 hs₁' hs₂1 hs₂'

/-- **Strict open-unit-disk root stability for non-zero wavenumbers (`Real.cos θ ≠ 1`)**: when
`0 < ω₀ < 1`, `0 < s₁ < 2`, `0 < s₂ < 2`, and `Real.cos θ ≠ 1`, every complex root of
`ampCharPoly ω₀ s₁ s₂ θ` satisfies `‖μ‖ < 1`. -/
theorem ampCharPoly_hasRootsInUnitDisk_of_cos_ne_one {ω₀ s₁ s₂ θ : ℝ}
    (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1) (hs₁ : 0 < s₁) (hs₁' : s₁ < 2)
    (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) (hcos : Real.cos θ ≠ 1) :
    (ampCharPoly ω₀ s₁ s₂ θ).HasRootsInUnitDisk := by
  rw [ampCharPoly_def, hasRootsInUnitDisk_cubic_iff_eq4_8]
  exact ⟨eq4_9a_pos hω₀ hs₁ hs₁' hs₂ hs₂' hcos,
    eq4_9c_pos hs₁ hs₁' hs₂ hs₂',
    eq4_9b_pos hs₁ hs₁' hs₂ hs₂',
    eq4_9d_pos hω₀' hs₁' hs₂ hcos,
    eq4_8e_pos hω₀ hω₀' hs₁ hs₁' hs₂ hs₂' hcos⟩

/-- **Strict matrix Schur stability of `fdAmpMatrix` for `Real.cos θ ≠ 1`**: when `0 < ω₀ < 1`,
`0 < s₁ < 2`, `0 < s₂ < 2`, and `Real.cos θ ≠ 1`, the `3 × 3` real amplification matrix
`fdAmpMatrix ω₀ s₁ s₂ θ` is Schur stable (`Matrix.IsSchurStable`). -/
theorem fdAmpMatrix_isSchurStable_of_cos_ne_one {ω₀ s₁ s₂ θ : ℝ}
    (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1) (hs₁ : 0 < s₁) (hs₁' : s₁ < 2)
    (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) (hcos : Real.cos θ ≠ 1) :
    (fdAmpMatrix ω₀ s₁ s₂ θ).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, fdAmpMatrix_charpoly]
  exact ampCharPoly_hasRootsInUnitDisk_of_cos_ne_one hω₀ hω₀' hs₁ hs₁' hs₂ hs₂' hcos

open scoped Matrix.Norms.Frobenius in
/-- **Exponential Frobenius-norm decay of non-constant Fourier modes**: whenever `0 < ω₀ < 1`,
`0 < s₁ < 2`, `0 < s₂ < 2`, and `Real.cos θ ≠ 1`, there exist `C > 0` and `η ∈ (0, 1)` such that
`‖(fdAmpMatrix ω₀ s₁ s₂ θ) ^ k‖ ≤ C * η ^ k` for all `k : ℕ` in the Frobenius norm. -/
theorem fdAmpMatrix_exists_frobenius_pow_bound_of_cos_ne_one {ω₀ s₁ s₂ θ : ℝ}
    (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1) (hs₁ : 0 < s₁) (hs₁' : s₁ < 2)
    (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) (hcos : Real.cos θ ≠ 1) :
    ∃ C > 0, ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : ℕ, ‖(fdAmpMatrix ω₀ s₁ s₂ θ) ^ k‖ ≤ C * η ^ k :=
  (fdAmpMatrix_isSchurStable_of_cos_ne_one
    hω₀ hω₀' hs₁ hs₁' hs₂ hs₂' hcos).exists_frobenius_pow_bound

end StrictStability

/-! ### 4. Boundary Case `Real.cos θ = 1` and Unconditional Stability Theorem -/

section UnconditionalStability

/-- **Exact factorization at the zero-wavenumber boundary (`Real.cos θ = 1`)**:
`ampCharPoly ω₀ s₁ s₂ θ = (X - 1) * (X - C (1 - s₁)) * (X - C (1 - s₂))`. -/
theorem ampCharPoly_of_cos_eq_one {ω₀ s₁ s₂ θ : ℝ} (hcos : Real.cos θ = 1) :
    ampCharPoly ω₀ s₁ s₂ θ = (X - 1) * (X - C (1 - s₁)) * (X - C (1 - s₂)) := by
  rw [ampCharPoly_def, charPolyP0_def, charPolyP1_def, charPolyP2_def, hcos]
  have hp2 :
      C (s₂ - s₂ * ω₀ - 1 + (s₂ * ω₀ + s₁ - 2) * 1) = C (s₁ + s₂ - 3) := by
    congr 1; ring
  have hp1 :
      C ((s₁ - 1) * (s₂ * ω₀ - 1) + ((s₁ - 2) * (s₂ - 1) + s₂ * ω₀ * (1 - s₁)) * 1) =
        C (3 - 2 * s₁ - 2 * s₂ + s₁ * s₂) := by
    congr 1; ring
  rw [hp2, hp1]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

/-- Complete root characterization of `ampCharPoly` at `Real.cos θ = 1`: its complex roots are
precisely `1`, `1 - s₁`, and `1 - s₂`. -/
theorem ampCharPoly_root_iff_of_cos_eq_one {ω₀ s₁ s₂ θ : ℝ} (hcos : Real.cos θ = 1) (μ : ℂ) :
    Polynomial.aeval μ (ampCharPoly ω₀ s₁ s₂ θ) = 0 ↔
      μ = 1 ∨ μ = ((1 - s₁ : ℝ) : ℂ) ∨ μ = ((1 - s₂ : ℝ) : ℂ) := by
  rw [ampCharPoly_of_cos_eq_one hcos]
  simp only [map_mul, map_sub, map_one, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero]
  have h1 : (algebraMap ℝ ℂ) s₁ = (s₁ : ℂ) := rfl
  have h2 : (algebraMap ℝ ℂ) s₂ = (s₂ : ℂ) := rfl
  rw [h1, h2]
  push_cast
  tauto

/-- **Simple unit-circle root and interior secondary roots at `Real.cos θ = 1`**: when
`0 < s₁ < 2`, `0 < s₂ < 2`, and `Real.cos θ = 1`, `1` is a simple root of `ampCharPoly` with
derivative value `s₁ * s₂ ≠ 0`, while the remaining two roots `1 - s₁` and `1 - s₂` lie strictly
inside the open unit disk. -/
theorem ampCharPoly_one_simple_root_of_cos_eq_one {ω₀ s₁ s₂ θ : ℝ} (hcos : Real.cos θ = 1)
    (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2) :
    (ampCharPoly ω₀ s₁ s₂ θ).eval 1 = 0 ∧
      (ampCharPoly ω₀ s₁ s₂ θ).derivative.eval 1 = s₁ * s₂ ∧
      (ampCharPoly ω₀ s₁ s₂ θ).derivative.eval 1 ≠ 0 ∧
      ‖((1 - s₁ : ℝ) : ℂ)‖ < 1 ∧ ‖((1 - s₂ : ℝ) : ℂ)‖ < 1 := by
  have hfac := ampCharPoly_of_cos_eq_one (ω₀ := ω₀) (s₁ := s₁) (s₂ := s₂) hcos
  have hev : (ampCharPoly ω₀ s₁ s₂ θ).eval 1 = 0 := by
    rw [hfac]
    simp
  have hder : (ampCharPoly ω₀ s₁ s₂ θ).derivative.eval 1 = s₁ * s₂ := by
    rw [hfac, derivative_mul, derivative_mul, derivative_sub, derivative_sub, derivative_sub,
      derivative_X, derivative_one, derivative_C, derivative_C]
    simp only [sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C]
    ring
  have hder_ne : (ampCharPoly ω₀ s₁ s₂ θ).derivative.eval 1 ≠ 0 := by
    rw [hder]
    exact (mul_pos hs₁ hs₂).ne'
  have hnorm1 : ‖((1 - s₁ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hnorm2 : ‖((1 - s₂ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  exact ⟨hev, hder, hder_ne, hnorm1, hnorm2⟩

/-- Closed-unit-disk root bound at the boundary `Real.cos θ = 1` for all `s₁, s₂ ∈ (0, 2)`. -/
theorem ampCharPoly_root_norm_le_one_of_cos_eq_one {ω₀ s₁ s₂ θ : ℝ}
    (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2)
    (hcos : Real.cos θ = 1) {μ : ℂ} (hμ : Polynomial.aeval μ (ampCharPoly ω₀ s₁ s₂ θ) = 0) :
    ‖μ‖ ≤ 1 := by
  rw [ampCharPoly_root_iff_of_cos_eq_one hcos] at hμ
  rcases hμ with rfl | rfl | rfl
  · simp
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).le
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).le

/-- **Unconditional von Neumann stability (characteristic polynomial form)**: for every weight
`ω₀ ∈ (0, 1)`, relaxation parameters `s₁, s₂ ∈ (0, 2)`, and wavenumber `θ : ℝ`, every complex root
`μ` of `ampCharPoly ω₀ s₁ s₂ θ` satisfies `‖μ‖ ≤ 1`. -/
theorem ampCharPoly_root_norm_le_one {ω₀ s₁ s₂ : ℝ} (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1)
    (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2)
    (θ : ℝ) {μ : ℂ} (hμ : Polynomial.aeval μ (ampCharPoly ω₀ s₁ s₂ θ) = 0) :
    ‖μ‖ ≤ 1 := by
  by_cases hcos : Real.cos θ = 1
  · exact ampCharPoly_root_norm_le_one_of_cos_eq_one hs₁ hs₁' hs₂ hs₂' hcos hμ
  · exact (ampCharPoly_hasRootsInUnitDisk_of_cos_ne_one hω₀ hω₀' hs₁ hs₁' hs₂ hs₂' hcos μ hμ).le

/-- **Unconditional von Neumann stability of the four-level FD amplification matrix**: for every
`ω₀ ∈ (0, 1)`, `s₁, s₂ ∈ (0, 2)`, and `θ : ℝ`, every complex root `μ` of
`(fdAmpMatrix ω₀ s₁ s₂ θ).charpoly` satisfies `‖μ‖ ≤ 1`. -/
theorem fdAmpMatrix_eigenvalue_norm_le_one {ω₀ s₁ s₂ : ℝ} (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1)
    (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2)
    (θ : ℝ) {μ : ℂ} (hμ : Polynomial.aeval μ (fdAmpMatrix ω₀ s₁ s₂ θ).charpoly = 0) :
    ‖μ‖ ≤ 1 := by
  rw [fdAmpMatrix_charpoly] at hμ
  exact ampCharPoly_root_norm_le_one hω₀ hω₀' hs₁ hs₁' hs₂ hs₂' θ hμ

/-- **Unconditional von Neumann stability of the MRT-LB amplification matrix**: for every
`ω₀ ∈ (0, 1)`, `s₁, s₂ ∈ (0, 2)`, and `θ : ℝ`, every complex root `μ` of
`(mrtAmpMatrix ω₀ s₁ s₂ θ).charpoly` satisfies `‖μ‖ ≤ 1`. -/
theorem mrtAmpMatrix_eigenvalue_norm_le_one {ω₀ s₁ s₂ : ℝ} (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1)
    (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2)
    (θ : ℝ) {μ : ℂ} (hμ : (mrtAmpMatrix ω₀ s₁ s₂ θ).charpoly.eval μ = 0) :
    ‖μ‖ ≤ 1 := by
  rw [mrtAmpMatrix_charpoly, Polynomial.eval_map_algebraMap] at hμ
  exact ampCharPoly_root_norm_le_one hω₀ hω₀' hs₁ hs₁' hs₂ hs₂' θ hμ

/-- Spectrum-membership form of unconditional stability for `fdAmpMatrix`. -/
theorem fdAmpMatrix_mem_spectrum_norm_le_one {ω₀ s₁ s₂ : ℝ} (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1)
    (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2)
    (θ : ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((fdAmpMatrix ω₀ s₁ s₂ θ).map (algebraMap ℝ ℂ))) :
    ‖μ‖ ≤ 1 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_map,
    Polynomial.eval_map_algebraMap] at hμ
  exact fdAmpMatrix_eigenvalue_norm_le_one hω₀ hω₀' hs₁ hs₁' hs₂ hs₂' θ hμ

/-- Spectrum-membership form of unconditional stability for `mrtAmpMatrix`. -/
theorem mrtAmpMatrix_mem_spectrum_norm_le_one {ω₀ s₁ s₂ : ℝ} (hω₀ : 0 < ω₀) (hω₀' : ω₀ < 1)
    (hs₁ : 0 < s₁) (hs₁' : s₁ < 2) (hs₂ : 0 < s₂) (hs₂' : s₂ < 2)
    (θ : ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (mrtAmpMatrix ω₀ s₁ s₂ θ)) :
    ‖μ‖ ≤ 1 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at hμ
  exact mrtAmpMatrix_eigenvalue_norm_le_one hω₀ hω₀' hs₁ hs₁' hs₂ hs₂' θ hμ

end UnconditionalStability

/-! ### 5. Discrepancy Counterexample and Intended-Domain Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- **Counterexample to the strict first inequality in Quadrant (iv)**: at
`ω₀ = 1 / 2`, `s₁ = 3 / 2`, `s₂ = 3 / 2`, and `θ = Real.pi` (which satisfy every standing and
quadrant assumption `0 < ω₀ < 1`, `1 < s₁ < 2`, `1 < s₂ < 2`, `-π ≤ θ ≤ π`, and `Real.cos θ ≠ 1`),
we have `1 - p₀² - p₁ + p₀ p₂ = 2 * routhA + routhB = 9 / 16`, so the strict inequality
`2 * routhA + routhB < 1 - p₀² - p₁ + p₀ p₂` fails, while the repaired inequality chain
`0 < 2 * routhC + routhB < 2 * routhA + routhB = 1 - p₀² - p₁ + p₀ p₂` holds. -/
theorem erratum_eq4_13a_counterexample :
    let ω₀ : ℝ := 1 / 2
    let s₁ : ℝ := 3 / 2
    let s₂ : ℝ := 3 / 2
    let θ : ℝ := Real.pi
    0 < ω₀ ∧ ω₀ < 1 ∧ 1 < s₁ ∧ s₁ < 2 ∧ 1 < s₂ ∧ s₂ < 2 ∧
      -Real.pi ≤ θ ∧ θ ≤ Real.pi ∧ Real.cos θ ≠ 1 ∧
      1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
          charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ =
        2 * routhA ω₀ s₁ s₂ + routhB s₁ s₂ ∧
      ¬ (2 * routhA ω₀ s₁ s₂ + routhB s₁ s₂ <
          1 - charPolyP0 s₁ s₂ ^ 2 - charPolyP1 ω₀ s₁ s₂ θ +
            charPolyP0 s₁ s₂ * charPolyP2 ω₀ s₁ s₂ θ) ∧
      0 < 2 * routhC s₁ s₂ + routhB s₁ s₂ ∧
      2 * routhC s₁ s₂ + routhB s₁ s₂ < 2 * routhA ω₀ s₁ s₂ + routhB s₁ s₂ := by
  dsimp only
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hcos : Real.cos Real.pi = -1 := Real.cos_pi
  have heq :
      1 - charPolyP0 (3 / 2) (3 / 2) ^ 2 - charPolyP1 (1 / 2) (3 / 2) (3 / 2) Real.pi +
          charPolyP0 (3 / 2) (3 / 2) * charPolyP2 (1 / 2) (3 / 2) (3 / 2) Real.pi =
        2 * routhA (1 / 2) (3 / 2) (3 / 2) + routhB (3 / 2) (3 / 2) := by
    rw [eq4_9e_eq, hcos]
    ring
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, le_rfl, by rw [hcos]; norm_num, heq, by rw [heq]; exact lt_irrefl _, ?_, ?_⟩
  · rw [routhC_def, routhB_def]; norm_num
  · rw [routhC_def, routhA_def, routhB_def]; norm_num

/-- **Intended-domain non-vacuity witness**: at the interior parameter point `ω₀ = 1 / 2`,
`s₁ = 1 / 2`, `s₂ = 3 / 2`, and `θ = Real.pi / 2`, the amplification matrix `fdAmpMatrix` is
strictly Schur stable and `mrtAmpMatrix` shares the exact same characteristic polynomial with all
complex eigenvalues strictly inside the open unit disk. -/
theorem exists_fdAmpMatrix_isSchurStable_witness :
    ∃ ω₀ s₁ s₂ θ : ℝ,
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < s₁ ∧ s₁ < 2 ∧ 0 < s₂ ∧ s₂ < 2 ∧ Real.cos θ ≠ 1 ∧
      (fdAmpMatrix ω₀ s₁ s₂ θ).IsSchurStable ∧
      (mrtAmpMatrix ω₀ s₁ s₂ θ).charpoly =
        (fdAmpMatrix ω₀ s₁ s₂ θ).charpoly.map (algebraMap ℝ ℂ) := by
  refine ⟨1 / 2, 1 / 2, 3 / 2, Real.pi / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [Real.cos_pi_div_two]; norm_num, ?_,
    mrtAmpMatrix_charpoly_eq_fdAmpMatrix_charpoly _ _ _ _⟩
  exact fdAmpMatrix_isSchurStable_of_cos_ne_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [Real.cos_pi_div_two]; norm_num)

end CounterexampleAndWitness

end Papers.arxiv_2012_10678

end
