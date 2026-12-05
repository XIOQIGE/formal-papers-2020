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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2012_10678.Model

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accuracy Analysis of the MRT-LB Four-Level Finite-Difference Scheme (`arXiv:2012.10678v1`)

Formalization of the modified-equation and local truncation error analysis in Section 3 of Yuxin
Lin, Ning Hong, Baochang Shi, and Zhenhua Chai, *A multiple-relaxation-time lattice Boltzmann model
based four-level finite-difference scheme for one-dimensional diffusion equation*
(`arXiv:2012.10678v1`):

1. Mesh Fourier number `meshFourier` (linked to `diffusionCoeff`), fourth-order and sixth-order
   accuracy residuals `fourthOrderResidual` and `sixthOrderResidual`, and exact algebraic
   identities linking `fdAlpha1`–`fdDelta` to the modified-equation coefficients.
2. Partial derivative operators `spaceDeriv`, `timeDeriv`, `mixedDeriv` on smooth bivariate
   functions `φ : ℝ → ℝ → ℝ`, the diffusion PDE predicate `IsDiffusionPDESolution`, higher-order
   PDE derivative identities, and genuine analytic `IsBigO` local truncation error expansions
   under diffusive scaling $\Delta t = \epsilon \Delta x^2 / \kappa$ up to $O(\Delta x^6)$,
   yielding second-order, fourth-order, and sixth-order consistency theorems together with a
   concrete Section 5 trigonometric-exponential solution witness and the exact bridge to
   `IsFourLevelFDSolution`.

## Main declarations

* `Papers.arxiv_2012_10678.meshFourier`,
  `Papers.arxiv_2012_10678.meshFourier_eq_diffusionCoeff`,
  `Papers.arxiv_2012_10678.fourthOrderResidual`,
  `Papers.arxiv_2012_10678.sixthOrderResidual`,
  `Papers.arxiv_2012_10678.scheme_zerothOrder_sum`,
  `Papers.arxiv_2012_10678.scheme_timeDeriv_sum`,
  `Papers.arxiv_2012_10678.scheme_diffusion_ratio`,
  `Papers.arxiv_2012_10678.scheme_mixed_x2t_coeff`,
  `Papers.arxiv_2012_10678.scheme_timeDeriv2_coeff`,
  `Papers.arxiv_2012_10678.scheme_timeDeriv3_coeff`,
  `Papers.arxiv_2012_10678.fourthOrderCoeff_eq_fourthOrderResidual_div`,
  `Papers.arxiv_2012_10678.sixthOrderCoeff_eq_sixthOrderResidual_div`.
* `Papers.arxiv_2012_10678.spaceDeriv`, `Papers.arxiv_2012_10678.timeDeriv`,
  `Papers.arxiv_2012_10678.mixedDeriv`, `Papers.arxiv_2012_10678.IsDiffusionPDESolution`,
  `Papers.arxiv_2012_10678.IsDiffusionPDESolution.mixedDeriv_two_one`,
  `Papers.arxiv_2012_10678.IsDiffusionPDESolution.mixedDeriv_four_one`,
  `Papers.arxiv_2012_10678.IsDiffusionPDESolution.timeDeriv_two`,
  `Papers.arxiv_2012_10678.IsDiffusionPDESolution.mixedDeriv_two_two`,
  `Papers.arxiv_2012_10678.IsDiffusionPDESolution.timeDeriv_three`.
* `Papers.arxiv_2012_10678.truncationError`,
  `Papers.arxiv_2012_10678.truncationError_eq_zero_of_isFourLevelFDSolution`,
  `Papers.arxiv_2012_10678.truncationError_expansion`,
  `Papers.arxiv_2012_10678.truncationError_expansion_of_ne_zero`,
  `Papers.arxiv_2012_10678.truncationError_isBigO_sq`,
  `Papers.arxiv_2012_10678.truncationError_isBigO_pow_four`,
  `Papers.arxiv_2012_10678.truncationError_isBigO_pow_six`,
  `Papers.arxiv_2012_10678.isDiffusionPDESolution_sin_exp`.

## Source correspondence

`manuscript.tex` (, lines 274–335):
* Equations,: `scheme_zerothOrder_sum`,
  `scheme_timeDeriv_sum`, `scheme_diffusion_ratio`, `scheme_mixed_x2t_coeff`,
  `scheme_timeDeriv2_coeff`, `scheme_timeDeriv3_coeff`.
* Equation: `IsDiffusionPDESolution.mixedDeriv_two_one`,
  `IsDiffusionPDESolution.mixedDeriv_four_one`, `IsDiffusionPDESolution.timeDeriv_two`,
  `IsDiffusionPDESolution.mixedDeriv_two_two`, `IsDiffusionPDESolution.timeDeriv_three`.
* Equation: `fourthOrderCoeff_eq_fourthOrderResidual_div`,
  `sixthOrderCoeff_eq_sixthOrderResidual_div`, `truncationError`,
  `truncationError_eq_zero_of_isFourLevelFDSolution`, `truncationError_expansion`.
* Equation: `meshFourier`, `meshFourier_eq_diffusionCoeff`.
* Equations & Remarks I–II:
  `fourthOrderResidual`, `sixthOrderResidual`, `truncationError_isBigO_sq`,
  `truncationError_isBigO_pow_four`, `truncationError_isBigO_pow_six`.

## Formalization Notes

None (see `Papers/arxiv_2012_10678/SixthOrderParams.lean` for the Section 3 line 336 threshold
analysis).
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2012_10678

/-! ### 1. Mesh Fourier Number, Residuals, and Algebraic Taylor Identities -/

section AlgebraicIdentities


/-- The dimensionless mesh Fourier number associated with weight parameter `ω₀` and first-moment
relaxation rate `s₁`. -/
noncomputable def meshFourier (ω₀ s₁ : ℝ) : ℝ := (1 - ω₀) * (1 / s₁ - 1 / 2)

theorem meshFourier_def (ω₀ s₁ : ℝ) :
    meshFourier ω₀ s₁ = (1 - ω₀) * (1 / s₁ - 1 / 2) := rfl

@[simp, grind =]
theorem meshFourier_one_left (s₁ : ℝ) : meshFourier 1 s₁ = 0 := by simp [meshFourier]

@[simp, grind =]
theorem meshFourier_two_right (ω₀ : ℝ) : meshFourier ω₀ 2 = 0 := by norm_num [meshFourier]

/-- Positivity of the mesh Fourier number for `ω₀ < 1` and `0 < s₁ < 2`. -/
theorem meshFourier_pos {ω₀ s₁ : ℝ} (hω₀ : ω₀ < 1) (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < 2) :
    0 < meshFourier ω₀ s₁ := by
  rw [meshFourier_def]
  have h1 : 0 < 1 - ω₀ := sub_pos.mpr hω₀
  have h2 : 0 < 1 / s₁ - 1 / 2 := by
    rw [one_div, sub_pos, div_eq_mul_inv, one_mul]
    exact (inv_lt_inv₀ (by norm_num) hs₁_pos).mpr hs₁_lt
  exact mul_pos h1 h2

/-- Cleared-denominator identity `(1 - ω₀) * (2 - s₁) = 2 * s₁ * ε` from `meshFourier ω₀ s₁ = ε`. -/
theorem one_sub_mul_eq_of_meshFourier_eq {ω₀ s₁ ε : ℝ} (hs₁ : s₁ ≠ 0)
    (hε : meshFourier ω₀ s₁ = ε) : (1 - ω₀) * (2 - s₁) = 2 * s₁ * ε := by
  rw [← hε, meshFourier_def]; field_simp [hs₁]

/-- Expression for `ω₀` in terms of `s₁` and `ε` when `meshFourier ω₀ s₁ = ε`. -/
theorem eq_of_meshFourier_eq {ω₀ s₁ ε : ℝ} (hs₁ : s₁ ≠ 0) (hs₁₂ : s₁ ≠ 2)
    (hε : meshFourier ω₀ s₁ = ε) : ω₀ = 1 - 2 * s₁ * ε / (2 - s₁) := by
  have hmul := one_sub_mul_eq_of_meshFourier_eq hs₁ hε
  have h2s₁ : 2 - s₁ ≠ 0 := sub_ne_zero.mpr hs₁₂.symm
  field_simp [h2s₁]; linarith

/-- Equivalence between `meshFourier ω₀ s₁` and `diffusionCoeff ω₀ s₁ dx dt * dt / dx ^ 2`
for nonzero `dx` and `dt`. -/
theorem meshFourier_eq_diffusionCoeff (ω₀ s₁ : ℝ) {dx dt : ℝ} (hdx : dx ≠ 0) (hdt : dt ≠ 0) :
    meshFourier ω₀ s₁ = diffusionCoeff ω₀ s₁ dx dt * dt / dx ^ 2 := by
  rw [meshFourier_def, diffusionCoeff_def]
  field_simp [hdx, hdt]

/-- Fourth-order truncation residual in `(ω₀, s₁, s₂, ε)`; vanishing gives fourth-order
spatial accuracy. -/
noncomputable def fourthOrderResidual (ω₀ s₁ s₂ ε : ℝ) : ℝ :=
  s₁ * s₂ / 12 - (ω₀ * s₂ / 2 + s₁ / 2 - 1) + (s₁ * s₂ / 2 - s₂ - s₁) * ε

theorem fourthOrderResidual_def (ω₀ s₁ s₂ ε : ℝ) :
    fourthOrderResidual ω₀ s₁ s₂ ε =
      s₁ * s₂ / 12 - (ω₀ * s₂ / 2 + s₁ / 2 - 1) + (s₁ * s₂ / 2 - s₂ - s₁) * ε := rfl

/-- Sixth-order truncation residual in `(ω₀, s₁, s₂, ε)`; simultaneous vanishing with
`fourthOrderResidual` gives sixth-order spatial accuracy. -/
noncomputable def sixthOrderResidual (ω₀ s₁ s₂ ε : ℝ) : ℝ :=
  s₁ * s₂ / 360 - (1 / 12) * (ω₀ * s₂ / 2 + s₁ / 2 - 1) -
    (1 / 2) * (s₁ * s₂ / 6 - ω₀ * s₂ / 2 - s₁ / 2 + 1) * ε +
    (-(2 / 3) * s₁ * s₂ + s₂ + s₁ - 1) * ε ^ 2

theorem sixthOrderResidual_def (ω₀ s₁ s₂ ε : ℝ) :
    sixthOrderResidual ω₀ s₁ s₂ ε =
      s₁ * s₂ / 360 - (1 / 12) * (ω₀ * s₂ / 2 + s₁ / 2 - 1) -
        (1 / 2) * (s₁ * s₂ / 6 - ω₀ * s₂ / 2 - s₁ / 2 + 1) * ε +
        (-(2 / 3) * s₁ * s₂ + s₂ + s₁ - 1) * ε ^ 2 := rfl

/-- Zeroth-order weight partition identity `2 * α₁ + α₂ + 2 * β₁ + β₂ + γ = 1`. -/
theorem scheme_zerothOrder_sum (ω₀ s₁ s₂ : ℝ) :
    2 * fdAlpha1 ω₀ s₁ s₂ + fdAlpha2 ω₀ s₂ + 2 * fdBeta1 ω₀ s₁ s₂ +
      fdBeta2 ω₀ s₁ s₂ + fdGamma s₁ s₂ = 1 := by
  rw [fdAlpha1_def, fdAlpha2_def, fdBeta1_def, fdBeta2_def, fdGamma_def]; ring

/-- Time-derivative stencil coefficient sum `1 + 2 * β₁ + β₂ + 2 * γ = s₁ * s₂`. -/
theorem scheme_timeDeriv_sum (ω₀ s₁ s₂ : ℝ) :
    1 + 2 * fdBeta1 ω₀ s₁ s₂ + fdBeta2 ω₀ s₁ s₂ + 2 * fdGamma s₁ s₂ = s₁ * s₂ := by
  rw [fdBeta1_def, fdBeta2_def, fdGamma_def]; ring

/-- Diffusion coefficient relation `(α₁ + β₁) / (s₁ * s₂) = meshFourier ω₀ s₁` for nonzero
relaxation parameters. -/
theorem scheme_diffusion_ratio {ω₀ s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    (fdAlpha1 ω₀ s₁ s₂ + fdBeta1 ω₀ s₁ s₂) / (s₁ * s₂) = meshFourier ω₀ s₁ := by
  rw [fdAlpha1_def, fdBeta1_def, meshFourier_def]; field_simp [hs₁, hs₂]; ring

/-- Normalized mixed derivative `Δx² ∂_x² ∂_t φ` coefficient in the scheme expansion. -/
theorem scheme_mixed_x2t_coeff {ω₀ s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    -fdBeta1 ω₀ s₁ s₂ / (s₁ * s₂) =
      -(ω₀ / 2 - 1 / 2 - ω₀ / (2 * s₁) + 1 / (2 * s₂) + 1 / s₁ - 1 / (s₁ * s₂)) := by
  rw [fdBeta1_def]; field_simp [hs₁, hs₂]

/-- Normalized second time-derivative `Δt ∂_t² φ` coefficient in the scheme expansion. -/
theorem scheme_timeDeriv2_coeff {ω₀ s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    (2 * fdBeta1 ω₀ s₁ s₂ + fdBeta2 ω₀ s₁ s₂ + 4 * fdGamma s₁ s₂ - 1) / (2 * (s₁ * s₂)) =
      3 / 2 - 1 / s₁ - 1 / s₂ := by
  rw [fdBeta1_def, fdBeta2_def, fdGamma_def]; field_simp [hs₁, hs₂]; ring

/-- Normalized third time-derivative `Δt² ∂_t³ φ` coefficient in the scheme expansion. -/
theorem scheme_timeDeriv3_coeff {ω₀ s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    -(2 * fdBeta1 ω₀ s₁ s₂ + fdBeta2 ω₀ s₁ s₂ + 8 * fdGamma s₁ s₂ + 1) / (6 * (s₁ * s₂)) =
      1 / s₂ + 1 / s₁ - 7 / 6 - 1 / (s₁ * s₂) := by
  rw [fdBeta1_def, fdBeta2_def, fdGamma_def]; field_simp [hs₁, hs₂]; ring

/-- Exact reduction of the `O(Δx^2)` modified-equation coefficient to
`fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)` under `ε = meshFourier ω₀ s₁`. -/
theorem fourthOrderCoeff_eq_fourthOrderResidual_div {ω₀ s₁ s₂ ε : ℝ}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hε : ε = meshFourier ω₀ s₁) :
    1 / (s₁ * s₂) * (s₁ * s₂ / 12 -
        (ω₀ * s₁ * s₂ / 2 - s₁ * s₂ / 2 - ω₀ * s₂ / 2 + s₁ / 2 + s₂ - 1) +
        (3 * s₁ * s₂ / 2 - s₂ - s₁) * ε) =
      fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂) := by
  subst hε; rw [meshFourier_def, fourthOrderResidual_def]; field_simp [hs₁, hs₂]; ring

/-- Exact reduction of the `O(Δx^4)` modified-equation coefficient to
`sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)` under `ε = meshFourier ω₀ s₁`. -/
theorem sixthOrderCoeff_eq_sixthOrderResidual_div {ω₀ s₁ s₂ ε : ℝ}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hε : ε = meshFourier ω₀ s₁) :
    1 / (s₁ * s₂) * (s₁ * s₂ / 360 -
        (ω₀ * s₁ * s₂ / 24 - s₁ * s₂ / 24 - ω₀ * s₂ / 24 + s₁ / 24 + s₂ / 12 - 1 / 12) +
        (ω₀ * s₁ * s₂ / 4 - s₁ * s₂ / 4 - ω₀ * s₂ / 4 + s₁ / 4 + s₂ / 2 - 1 / 2) * ε +
        (-(7 * s₁ * s₂ / 6) + s₂ + s₁ - 1) * ε ^ 2) =
      sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂) := by
  subst hε; rw [meshFourier_def, sixthOrderResidual_def]; field_simp [hs₁, hs₂]; ring

end AlgebraicIdentities

/-! ### 2. Partial Derivatives, Diffusion PDE Solutions, and Local Truncation Error -/

section AnalyticTruncationError

/-- The `k`-th spatial partial derivative `∂_x^k φ(x, t)`. -/
noncomputable def spaceDeriv (k : ℕ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv k (fun u ↦ φ u t) x

theorem spaceDeriv_def (k : ℕ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv k φ x t = iteratedDeriv k (fun u ↦ φ u t) x := rfl

@[simp, grind =]
theorem spaceDeriv_zero (φ : ℝ → ℝ → ℝ) (x t : ℝ) : spaceDeriv 0 φ x t = φ x t := by
  simp [spaceDeriv]

/-- The `m`-th temporal partial derivative `∂_t^m φ(x, t)`. -/
noncomputable def timeDeriv (m : ℕ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv m (fun τ ↦ φ x τ) t

theorem timeDeriv_def (m : ℕ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv m φ x t = iteratedDeriv m (fun τ ↦ φ x τ) t := rfl

@[simp, grind =]
theorem timeDeriv_zero (φ : ℝ → ℝ → ℝ) (x t : ℝ) : timeDeriv 0 φ x t = φ x t := by
  simp [timeDeriv]

/-- The mixed partial derivative `∂_t^m ∂_x^k φ(x, t)`. -/
noncomputable def mixedDeriv (k m : ℕ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv m (fun τ ↦ iteratedDeriv k (fun u ↦ φ u τ) x) t

theorem mixedDeriv_def (k m : ℕ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    mixedDeriv k m φ x t = iteratedDeriv m (fun τ ↦ iteratedDeriv k (fun u ↦ φ u τ) x) t := rfl

@[simp, grind =]
theorem mixedDeriv_zero_left (m : ℕ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    mixedDeriv 0 m φ x t = timeDeriv m φ x t := by simp [mixedDeriv, timeDeriv]

@[simp, grind =]
theorem mixedDeriv_zero_right (k : ℕ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    mixedDeriv k 0 φ x t = spaceDeriv k φ x t := by simp [mixedDeriv, spaceDeriv]

/-- Smooth (`C^8`) classical solution predicate for the 1D diffusion equation
`∂_t φ = κ ∂_x^2 φ + R` with constant diffusivity `κ` and source `R`. -/
def IsDiffusionPDESolution (κ R : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 8 (Function.uncurry φ) ∧ ∀ x t : ℝ, timeDeriv 1 φ x t = κ * spaceDeriv 2 φ x t + R

theorem isDiffusionPDESolution_def (κ R : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsDiffusionPDESolution κ R φ ↔
      ContDiff ℝ 8 (Function.uncurry φ) ∧
      ∀ x t : ℝ, timeDeriv 1 φ x t = κ * spaceDeriv 2 φ x t + R := Iff.rfl

@[simp, grind =]
theorem isDiffusionPDESolution_iff (κ R : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsDiffusionPDESolution κ R φ ↔
      ContDiff ℝ 8 (Function.uncurry φ) ∧
      ∀ x t : ℝ, timeDeriv 1 φ x t = κ * spaceDeriv 2 φ x t + R := Iff.rfl

/-- Smoothness extraction from `IsDiffusionPDESolution`. -/
theorem IsDiffusionPDESolution.contDiff {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) : ContDiff ℝ 8 (Function.uncurry φ) := hφ.1

/-- PDE identity extraction from `IsDiffusionPDESolution`. -/
theorem IsDiffusionPDESolution.pde {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    timeDeriv 1 φ x t = κ * spaceDeriv 2 φ x t + R := hφ.2 x t

private noncomputable def pDx (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ g z (1, 0)
private noncomputable def pDt (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ g z (0, 1)

private lemma contDiff_pDx {n : ℕ} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    ContDiff ℝ n (pDx g) :=
  (hg.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_pDt {n : ℕ} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    ContDiff ℝ n (pDt g) :=
  (hg.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_pDx_iterate {n : ℕ} :
    ∀ (k : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ (k + n : ℕ) g → ContDiff ℝ n (pDx^[k] g)
  | 0, _, hg => by simpa using hg
  | k + 1, g, hg => by
    rw [Function.iterate_succ_apply']
    exact contDiff_pDx (contDiff_pDx_iterate k
      (hg.of_le (by exact_mod_cast (by omega : k + (n + 1) ≤ (k + 1) + n))))

private lemma contDiff_pDt_iterate {n : ℕ} :
    ∀ (m : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ (m + n : ℕ) g → ContDiff ℝ n (pDt^[m] g)
  | 0, _, hg => by simpa using hg
  | m + 1, g, hg => by
    rw [Function.iterate_succ_apply']
    exact contDiff_pDt (contDiff_pDt_iterate m
      (hg.of_le (by exact_mod_cast (by omega : m + (n + 1) ≤ (m + 1) + n))))

private lemma deriv_slice_x {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (x t : ℝ) :
    deriv (fun u ↦ g (u, t)) x = pDx g (x, t) :=
  ((hg (x, t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv

private lemma deriv_slice_t {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (x t : ℝ) :
    deriv (fun τ ↦ g (x, τ)) t = pDt g (x, t) :=
  ((hg (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv

private lemma iteratedDeriv_slice_x :
    ∀ (k : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ k g → ∀ x t : ℝ,
      iteratedDeriv k (fun u ↦ g (u, t)) x = pDx^[k] g (x, t)
  | 0, _, _, _, _ => rfl
  | k + 1, g, hg, x, t => by
    have hk_cd : ContDiff ℝ k g := hg.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
    have hfun : iteratedDeriv k (fun u ↦ g (u, t)) = fun u ↦ pDx^[k] g (u, t) :=
      funext fun u ↦ iteratedDeriv_slice_x k hk_cd u t
    have hdx_cd : ContDiff ℝ 1 (pDx^[k] g) :=
      contDiff_pDx_iterate k (hg.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1)))
    rw [iteratedDeriv_succ, hfun, deriv_slice_x (hdx_cd.differentiable one_ne_zero),
      Function.iterate_succ_apply']

private lemma iteratedDeriv_slice_t :
    ∀ (m : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ m g → ∀ x t : ℝ,
      iteratedDeriv m (fun τ ↦ g (x, τ)) t = pDt^[m] g (x, t)
  | 0, _, _, _, _ => rfl
  | m + 1, g, hg, x, t => by
    have hm_cd : ContDiff ℝ m g := hg.of_le (by exact_mod_cast (by omega : m ≤ m + 1))
    have hfun : iteratedDeriv m (fun τ ↦ g (x, τ)) = fun τ ↦ pDt^[m] g (x, τ) :=
      funext fun τ ↦ iteratedDeriv_slice_t m hm_cd x τ
    have hdt_cd : ContDiff ℝ 1 (pDt^[m] g) :=
      contDiff_pDt_iterate m (hg.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 1)))
    rw [iteratedDeriv_succ, hfun, deriv_slice_t (hdt_cd.differentiable one_ne_zero),
      Function.iterate_succ_apply']

private lemma fderiv_apply_const_eq' {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {L : E → E →L[ℝ] G} {z : E}
    (hL : DifferentiableAt ℝ L z) (a b : E) :
    fderiv ℝ (fun y ↦ L y a) z b = fderiv ℝ L z b a := by
  have hcomp := (ContinuousLinearMap.apply ℝ G a).hasFDerivAt.comp z hL.hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ G a) ∘ L) z b = _
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
    congrArg (fun T ↦ T b) hcomp.fderiv

private lemma pDt_pDx_comm {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (z : ℝ × ℝ) :
    pDt (pDx g) z = pDx (pDt g) z := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) z
  change fderiv ℝ (fun y ↦ fderiv ℝ g y (1, 0)) z (0, 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ g y (0, 1)) z (1, 0)
  rw [fderiv_apply_const_eq' hfd_diff (1, 0) (0, 1), fderiv_apply_const_eq' hfd_diff (0, 1) (1, 0)]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

private lemma pDt_pDx_iterate_comm :
    ∀ (k : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ (k + 1 : ℕ) g → ∀ z : ℝ × ℝ,
      pDt (pDx^[k] g) z = pDx^[k] (pDt g) z
  | 0, _, _, _ => rfl
  | k + 1, g, hg, z => by
    have hg_k2 : ContDiff ℝ 2 (pDx^[k] g) :=
      contDiff_pDx_iterate k (hg.of_le (by exact_mod_cast (by omega : k + 2 ≤ (k + 1) + 1)))
    have ih_fun : pDt (pDx^[k] g) = pDx^[k] (pDt g) :=
      funext fun y ↦ pDt_pDx_iterate_comm k
        (hg.of_le (by exact_mod_cast (by omega : k + 1 ≤ (k + 1) + 1))) y
    rw [Function.iterate_succ_apply' pDx k g, Function.iterate_succ_apply' pDx k (pDt g),
      pDt_pDx_comm hg_k2 z, ih_fun]

private lemma pDx_pDt_iterate_comm :
    ∀ (m : ℕ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ (m + 1 : ℕ) g → ∀ z : ℝ × ℝ,
      pDx (pDt^[m] g) z = pDt^[m] (pDx g) z
  | 0, _, _, _ => rfl
  | m + 1, g, hg, z => by
    have hg_m2 : ContDiff ℝ 2 (pDt^[m] g) :=
      contDiff_pDt_iterate m (hg.of_le (by exact_mod_cast (by omega : m + 2 ≤ (m + 1) + 1)))
    have ih_fun : pDx (pDt^[m] g) = pDt^[m] (pDx g) :=
      funext fun y ↦ pDx_pDt_iterate_comm m
        (hg.of_le (by exact_mod_cast (by omega : m + 1 ≤ (m + 1) + 1))) y
    rw [Function.iterate_succ_apply' pDt m g, Function.iterate_succ_apply' pDt m (pDx g),
      ← pDt_pDx_comm hg_m2 z, ih_fun]

private lemma pDx_iterate_pDt_iterate_comm (k m : ℕ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (k + m : ℕ) g) (z : ℝ × ℝ) :
    pDx^[k] (pDt^[m] g) z = pDt^[m] (pDx^[k] g) z := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    have hg_km : ContDiff ℝ (k + m : ℕ) (pDx g) :=
      contDiff_pDx (hg.of_le (by exact_mod_cast (by omega : k + m + 1 ≤ (k + 1) + m)))
    have hm1 : pDx (pDt^[m] g) = pDt^[m] (pDx g) :=
      funext fun y ↦ pDx_pDt_iterate_comm m
        (hg.of_le (by exact_mod_cast (by omega : m + 1 ≤ (k + 1) + m))) y
    rw [Function.iterate_succ_apply, hm1, ih hg_km, ← Function.iterate_succ_apply pDx k g]

private lemma pDx_const_mul_add {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (c r : ℝ) :
    pDx (fun z ↦ c * g z + r) = fun z ↦ c * pDx g z := by
  ext z
  simp [pDx, (((hg z).hasFDerivAt.const_mul c).add_const r).fderiv]

private lemma pDt_const_mul_add {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (c r : ℝ) :
    pDt (fun z ↦ c * g z + r) = fun z ↦ c * pDt g z := by
  ext z
  simp [pDt, (((hg z).hasFDerivAt.const_mul c).add_const r).fderiv]

private lemma pDx_const_mul {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) :
    pDx (fun z ↦ c * g z) = fun z ↦ c * pDx g z := by simpa using pDx_const_mul_add hg c 0

private lemma pDt_const_mul {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) :
    pDt (fun z ↦ c * g z) = fun z ↦ c * pDt g z := by simpa using pDt_const_mul_add hg c 0

private lemma spaceDeriv_eq_pDx {k : ℕ} (hk : k ≤ 8) {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    spaceDeriv k φ x t = pDx^[k] (Function.uncurry φ) (x, t) :=
  iteratedDeriv_slice_x k (hφ.1.of_le (by exact_mod_cast hk)) x t

private lemma timeDeriv_eq_pDt {m : ℕ} (hm : m ≤ 8) {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    timeDeriv m φ x t = pDt^[m] (Function.uncurry φ) (x, t) :=
  iteratedDeriv_slice_t m (hφ.1.of_le (by exact_mod_cast hm)) x t

private lemma mixedDeriv_eq_pDt_pDx {k m : ℕ} (hkm : k + m ≤ 8) {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    mixedDeriv k m φ x t = pDt^[m] (pDx^[k] (Function.uncurry φ)) (x, t) := by
  rw [mixedDeriv_def]
  have hk8 : k ≤ 8 := by omega
  have hslice : (fun τ ↦ iteratedDeriv k (fun u ↦ φ u τ) x) =
      fun τ ↦ pDx^[k] (Function.uncurry φ) (x, τ) :=
    funext fun τ ↦ iteratedDeriv_slice_x k (hφ.1.of_le (by exact_mod_cast hk8)) x τ
  have hdx_cd : ContDiff ℝ m (pDx^[k] (Function.uncurry φ)) :=
    contDiff_pDx_iterate k (hφ.1.of_le (by exact_mod_cast hkm))
  rw [hslice, iteratedDeriv_slice_t m hdx_cd x t]

private lemma pDt_uncurry_eq {κ R : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : IsDiffusionPDESolution κ R φ) :
    pDt (Function.uncurry φ) = fun z ↦ κ * pDx^[2] (Function.uncurry φ) z + R := by
  ext ⟨x, t⟩
  have h1 := timeDeriv_eq_pDt (m := 1) (by decide) hφ x t
  have h2 := spaceDeriv_eq_pDx (k := 2) (by decide) hφ x t
  simp only [Function.iterate_one] at h1
  rw [← h1, ← h2, hφ.pde x t]

private lemma pDx_iterate_const_mul {k : ℕ} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ k g) (c : ℝ) :
    pDx^[k] (fun z ↦ c * g z) = fun z ↦ c * pDx^[k] g z := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, pDx_const_mul (hg.differentiable (by simp)) c,
      ih (contDiff_pDx hg), ← Function.iterate_succ_apply pDx k g]

private lemma pDx_succ_const_mul_add {k : ℕ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (k + 1 : ℕ) g) (c r : ℝ) :
    pDx^[k + 1] (fun z ↦ c * g z + r) = fun z ↦ c * pDx^[k + 1] g z := by
  rw [Function.iterate_succ_apply, pDx_const_mul_add (hg.differentiable (by simp)) c r,
    pDx_iterate_const_mul (contDiff_pDx hg) c, ← Function.iterate_succ_apply pDx k g]

/-- Higher-order PDE identity `∂_t ∂_x^2 φ = κ ∂_x^4 φ`. -/
theorem IsDiffusionPDESolution.mixedDeriv_two_one {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    mixedDeriv 2 1 φ x t = κ * spaceDeriv 4 φ x t := by
  rw [mixedDeriv_eq_pDt_pDx (k := 2) (m := 1) (by decide) hφ x t,
    spaceDeriv_eq_pDx (k := 4) (by decide) hφ x t]
  simp only [Function.iterate_one]
  rw [pDt_pDx_iterate_comm 2 (hφ.1.of_le (by norm_num)), pDt_uncurry_eq hφ]
  have hdx2 : ContDiff ℝ 2 (pDx^[2] (Function.uncurry φ)) :=
    contDiff_pDx_iterate 2 (hφ.1.of_le (by norm_num))
  rw [show (2 : ℕ) = 1 + 1 by rfl, pDx_succ_const_mul_add hdx2 κ R]; rfl

/-- Higher-order PDE identity `∂_t ∂_x^4 φ = κ ∂_x^6 φ`. -/
theorem IsDiffusionPDESolution.mixedDeriv_four_one {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    mixedDeriv 4 1 φ x t = κ * spaceDeriv 6 φ x t := by
  rw [mixedDeriv_eq_pDt_pDx (k := 4) (m := 1) (by decide) hφ x t,
    spaceDeriv_eq_pDx (k := 6) (by decide) hφ x t]
  simp only [Function.iterate_one]
  rw [pDt_pDx_iterate_comm 4 (hφ.1.of_le (by norm_num)), pDt_uncurry_eq hφ]
  have hdx2 : ContDiff ℝ 4 (pDx^[2] (Function.uncurry φ)) :=
    contDiff_pDx_iterate 2 (hφ.1.of_le (by norm_num))
  rw [show (4 : ℕ) = 3 + 1 by rfl, pDx_succ_const_mul_add hdx2 κ R]; rfl

/-- Higher-order PDE identity `∂_t^2 φ = κ^2 ∂_x^4 φ`. -/
theorem IsDiffusionPDESolution.timeDeriv_two {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    timeDeriv 2 φ x t = κ ^ 2 * spaceDeriv 4 φ x t := by
  have h21 := hφ.mixedDeriv_two_one x t
  rw [mixedDeriv_eq_pDt_pDx (k := 2) (m := 1) (by decide) hφ x t,
    spaceDeriv_eq_pDx (k := 4) (by decide) hφ x t] at h21
  rw [timeDeriv_eq_pDt (m := 2) (by decide) hφ x t]
  have hdx2 : ContDiff ℝ 6 (pDx^[2] (Function.uncurry φ)) :=
    contDiff_pDx_iterate 2 (hφ.1.of_le (by norm_num))
  rw [Function.iterate_succ_apply', Function.iterate_one, pDt_uncurry_eq hφ,
    pDt_const_mul_add (hdx2.differentiable (by norm_num)) κ R]
  dsimp only; simp only [Function.iterate_one] at h21
  rw [h21, ← spaceDeriv_eq_pDx (k := 4) (by decide) hφ x t]; ring

/-- Higher-order PDE identity `∂_t^2 ∂_x^2 φ = κ^2 ∂_x^6 φ`. -/
theorem IsDiffusionPDESolution.mixedDeriv_two_two {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    mixedDeriv 2 2 φ x t = κ ^ 2 * spaceDeriv 6 φ x t := by
  have hfun : pDt (pDx^[2] (Function.uncurry φ)) = fun z ↦ κ * pDx^[4] (Function.uncurry φ) z := by
    ext ⟨u, τ⟩
    have h21 := hφ.mixedDeriv_two_one u τ
    rw [mixedDeriv_eq_pDt_pDx (k := 2) (m := 1) (by decide) hφ u τ,
      spaceDeriv_eq_pDx (k := 4) (by decide) hφ u τ] at h21
    simpa only [Function.iterate_one] using h21
  have hdx4 : ContDiff ℝ 4 (pDx^[4] (Function.uncurry φ)) :=
    contDiff_pDx_iterate 4 (hφ.1.of_le (by norm_num))
  have h41 := hφ.mixedDeriv_four_one x t
  rw [mixedDeriv_eq_pDt_pDx (k := 4) (m := 1) (by decide) hφ x t,
    spaceDeriv_eq_pDx (k := 6) (by decide) hφ x t] at h41
  rw [mixedDeriv_eq_pDt_pDx (k := 2) (m := 2) (by decide) hφ x t,
    Function.iterate_succ_apply', Function.iterate_one, hfun,
    pDt_const_mul (hdx4.differentiable (by norm_num)) κ]
  dsimp only; simp only [Function.iterate_one] at h41
  rw [h41, ← spaceDeriv_eq_pDx (k := 6) (by decide) hφ x t]; ring

/-- Higher-order PDE identity `∂_t^3 φ = κ^3 ∂_x^6 φ`. -/
theorem IsDiffusionPDESolution.timeDeriv_three {κ R : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    timeDeriv 3 φ x t = κ ^ 3 * spaceDeriv 6 φ x t := by
  have hfun : pDt^[2] (Function.uncurry φ) = fun z ↦ κ ^ 2 * pDx^[4] (Function.uncurry φ) z := by
    ext ⟨u, τ⟩
    have ht2 := hφ.timeDeriv_two u τ
    rw [timeDeriv_eq_pDt (m := 2) (by decide) hφ u τ,
      spaceDeriv_eq_pDx (k := 4) (by decide) hφ u τ] at ht2
    exact ht2
  have hdx4 : ContDiff ℝ 4 (pDx^[4] (Function.uncurry φ)) :=
    contDiff_pDx_iterate 4 (hφ.1.of_le (by norm_num))
  have h41 := hφ.mixedDeriv_four_one x t
  rw [mixedDeriv_eq_pDt_pDx (k := 4) (m := 1) (by decide) hφ x t,
    spaceDeriv_eq_pDx (k := 6) (by decide) hφ x t] at h41
  rw [timeDeriv_eq_pDt (m := 3) (by decide) hφ x t, show (3 : ℕ) = 2 + 1 by rfl,
    Function.iterate_succ_apply', hfun,
    pDt_const_mul (hdx4.differentiable (by norm_num)) (κ ^ 2)]
  dsimp only; simp only [Function.iterate_one] at h41
  rw [h41, ← spaceDeriv_eq_pDx (k := 6) (by decide) hφ x t]; ring

private lemma deriv_comp_parabola {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (x t a c : ℝ) (h : ℝ) :
    deriv (fun s ↦ g (x + a * s, t + c * s ^ 2)) h =
      a * pDx g (x + a * h, t + c * h ^ 2) +
        (2 * c * h) * pDt g (x + a * h, t + c * h ^ 2) := by
  have hx : HasDerivAt (fun s ↦ x + a * s) a h := by
    simpa using ((hasDerivAt_id h).const_mul a).const_add x
  have ht : HasDerivAt (fun s ↦ t + c * s ^ 2) (2 * c * h) h := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using ((hasDerivAt_pow 2 h).const_mul c).const_add t
  have hcomp : HasDerivAt (fun s ↦ g (x + a * s, t + c * s ^ 2))
      (fderiv ℝ g (x + a * h, t + c * h ^ 2) (a, 2 * c * h)) h :=
    ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt h (hx.prodMk ht)
  have hsplit : (a, 2 * c * h) = a • ((1 : ℝ), (0 : ℝ)) + (2 * c * h) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hcomp.deriv, hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl

private lemma contDiff_comp_parabola {n : ℕ} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ n g)
    (x t a c : ℝ) : ContDiff ℝ n (fun s ↦ g (x + a * s, t + c * s ^ 2)) :=
  hg.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))))

private lemma iteratedDeriv_linear_mul_zero (m : ℕ) (f : ℝ → ℝ) (hm : ContDiff ℝ m f) (d : ℝ) :
    iteratedDeriv m (fun s ↦ (d * s) * f s) 0 =
      if m = 0 then 0 else (m : ℝ) * d * iteratedDeriv (m - 1) f 0 := by
  cases m with
  | zero => simp
  | succ k =>
    have hlin : ContDiffAt ℝ (k + 1 : ℕ) (fun s : ℝ ↦ d * s) 0 :=
      (contDiff_const.mul contDiff_id).contDiffAt
    have hmul := iteratedDeriv_mul hlin (hm.contDiffAt) (x := 0)
    change iteratedDeriv (k + 1) (fun s ↦ (d * s) * f s) 0 = _ at hmul
    rw [hmul, Finset.sum_range_succ']
    have h0 : (k + 1).choose 0 * iteratedDeriv 0 (fun s : ℝ ↦ d * s) 0 *
        iteratedDeriv (k + 1 - 0) f 0 = 0 := by simp
    rw [h0, add_zero, Finset.sum_eq_single 0]
    · have hdrv : deriv (fun s : ℝ ↦ d * s) 0 = d := by simp
      simp only [zero_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
        iteratedDeriv_one, hdrv, Nat.succ_ne_zero, ↓reduceIte]
    · intro i _ hi
      have hid : iteratedDeriv (i + 1) (fun s : ℝ ↦ d * s) 0 = 0 := by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]
        split_ifs with h0 h1 <;> first | omega | simp
      rw [hid, mul_zero, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hmem

private lemma iteratedDeriv_comp_parabola_one {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (x t a c : ℝ) :
    iteratedDeriv 1 (fun s ↦ g (x + a * s, t + c * s ^ 2)) 0 = a * pDx g (x, t) := by
  rw [iteratedDeriv_one, deriv_comp_parabola hg x t a c 0]; simp

private lemma iteratedDeriv_comp_parabola_succ_succ {n : ℕ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (n + 2 : ℕ) g) (x t a c : ℝ) :
    iteratedDeriv (n + 2) (fun s ↦ g (x + a * s, t + c * s ^ 2)) 0 =
      a * iteratedDeriv (n + 1) (fun s ↦ pDx g (x + a * s, t + c * s ^ 2)) 0 +
        2 * ((n : ℝ) + 1) * c *
          iteratedDeriv n (fun s ↦ pDt g (x + a * s, t + c * s ^ 2)) 0 := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_cast; omega)
  have hdx_cd := contDiff_comp_parabola (n := n + 1) (contDiff_pDx hg) x t a c
  have hdt_cd := contDiff_comp_parabola (n := n + 1) (contDiff_pDt hg) x t a c
  have hderiv_fun : deriv (fun s ↦ g (x + a * s, t + c * s ^ 2)) =
      fun s ↦ a * pDx g (x + a * s, t + c * s ^ 2) +
        (2 * c * s) * pDt g (x + a * s, t + c * s ^ 2) :=
    funext fun s ↦ deriv_comp_parabola hg1 x t a c s
  have hlin_mul_cd : ContDiffAt ℝ (n + 1)
      (fun s ↦ (2 * c * s) * pDt g (x + a * s, t + c * s ^ 2)) 0 :=
    ((contDiff_const.mul contDiff_id).mul hdt_cd).contDiffAt
  have ha_cd : ContDiffAt ℝ (n + 1) (fun s ↦ a * pDx g (x + a * s, t + c * s ^ 2)) 0 :=
    (contDiff_const.mul hdx_cd).contDiffAt
  have hadd := iteratedDeriv_add ha_cd hlin_mul_cd (x := 0)
  change iteratedDeriv (n + 1) (fun s ↦ a * pDx g (x + a * s, t + c * s ^ 2) +
    (2 * c * s) * pDt g (x + a * s, t + c * s ^ 2)) 0 = _ at hadd
  rw [iteratedDeriv_succ', hderiv_fun, hadd, iteratedDeriv_const_mul_field,
    iteratedDeriv_linear_mul_zero (n + 1) _ hdt_cd (2 * c)]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one]
  ring

private lemma iteratedDeriv_comp_parabola_two {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x t a c : ℝ) :
    iteratedDeriv 2 (fun s ↦ g (x + a * s, t + c * s ^ 2)) 0 =
      a ^ 2 * pDx^[2] g (x, t) + 2 * c * pDt g (x, t) := by
  rw [iteratedDeriv_comp_parabola_succ_succ (n := 0) hg,
    iteratedDeriv_comp_parabola_one (contDiff_pDx hg)]
  simp only [iteratedDeriv_zero, Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero,
    zero_pow (by norm_num : 2 ≠ 0), Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  ring

private lemma iteratedDeriv_comp_parabola_three {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (x t a c : ℝ) :
    iteratedDeriv 3 (fun s ↦ g (x + a * s, t + c * s ^ 2)) 0 =
      a ^ 3 * pDx^[3] g (x, t) + 6 * a * c * pDt (pDx g) (x, t) := by
  rw [iteratedDeriv_comp_parabola_succ_succ (n := 1) hg,
    iteratedDeriv_comp_parabola_two (contDiff_pDx hg),
    iteratedDeriv_comp_parabola_one ((contDiff_pDt hg).of_le (by norm_num)),
    pDt_pDx_comm (hg.of_le (by norm_num)) (x, t)]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]; ring

private lemma iteratedDeriv_comp_parabola_four {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    (x t a c : ℝ) :
    iteratedDeriv 4 (fun s ↦ g (x + a * s, t + c * s ^ 2)) 0 =
      a ^ 4 * pDx^[4] g (x, t) + 12 * a ^ 2 * c * pDt (pDx^[2] g) (x, t) +
        12 * c ^ 2 * pDt^[2] g (x, t) := by
  rw [iteratedDeriv_comp_parabola_succ_succ (n := 2) hg,
    iteratedDeriv_comp_parabola_three (contDiff_pDx hg),
    iteratedDeriv_comp_parabola_two ((contDiff_pDt hg).of_le (by norm_num))]
  have h21 : pDx^[2] (pDt g) (x, t) = pDt (pDx^[2] g) (x, t) :=
    pDx_iterate_pDt_iterate_comm 2 1 (hg.of_le (by norm_num)) (x, t)
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h21 ⊢
  rw [← h21]; ring

private lemma iteratedDeriv_comp_parabola_five {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 5 g)
    (x t a c : ℝ) :
    iteratedDeriv 5 (fun s ↦ g (x + a * s, t + c * s ^ 2)) 0 =
      a ^ 5 * pDx^[5] g (x, t) + 20 * a ^ 3 * c * pDt (pDx^[3] g) (x, t) +
        60 * a * c ^ 2 * pDt^[2] (pDx g) (x, t) := by
  rw [iteratedDeriv_comp_parabola_succ_succ (n := 3) hg,
    iteratedDeriv_comp_parabola_four (contDiff_pDx hg),
    iteratedDeriv_comp_parabola_three ((contDiff_pDt hg).of_le (by norm_num))]
  have h31 : pDx^[3] (pDt g) (x, t) = pDt (pDx^[3] g) (x, t) :=
    pDx_iterate_pDt_iterate_comm 3 1 (hg.of_le (by norm_num)) (x, t)
  have h_dt_dx : pDt (pDx (pDt g)) (x, t) = pDt^[2] (pDx g) (x, t) := by
    have hfn : pDx (pDt g) = pDt (pDx g) :=
      funext fun y ↦ (pDt_pDx_comm (hg.of_le (by norm_num)) y).symm
    rw [hfn]; rfl
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h31 h_dt_dx ⊢
  rw [h_dt_dx, ← h31]; ring

private lemma iteratedDeriv_comp_parabola_six {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 6 g)
    (x t a c : ℝ) :
    iteratedDeriv 6 (fun s ↦ g (x + a * s, t + c * s ^ 2)) 0 =
      a ^ 6 * pDx^[6] g (x, t) + 30 * a ^ 4 * c * pDt (pDx^[4] g) (x, t) +
        180 * a ^ 2 * c ^ 2 * pDt^[2] (pDx^[2] g) (x, t) +
        120 * c ^ 3 * pDt^[3] g (x, t) := by
  rw [iteratedDeriv_comp_parabola_succ_succ (n := 4) hg,
    iteratedDeriv_comp_parabola_five (contDiff_pDx hg),
    iteratedDeriv_comp_parabola_four ((contDiff_pDt hg).of_le (by norm_num))]
  have h41 : pDx^[4] (pDt g) (x, t) = pDt (pDx^[4] g) (x, t) :=
    pDx_iterate_pDt_iterate_comm 4 1 (hg.of_le (by norm_num)) (x, t)
  have h22 : pDx^[2] (pDt^[2] g) (x, t) = pDt^[2] (pDx^[2] g) (x, t) :=
    pDx_iterate_pDt_iterate_comm 2 2 (hg.of_le (by norm_num)) (x, t)
  have h_mid : pDt (pDx^[2] (pDt g)) (x, t) = pDt^[2] (pDx^[2] g) (x, t) := by
    have h21 : pDx^[2] (pDt g) = pDt (pDx^[2] g) :=
      funext fun y ↦ pDx_iterate_pDt_iterate_comm 2 1 (hg.of_le (by norm_num)) y
    rw [h21]; rfl
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h41 h22 h_mid ⊢
  rw [h_mid, ← h41, ← h22]; ring

/-- The discrete four-level finite-difference truncation error operator evaluated at `(x, t)`
with spatial step `dx` and time step `dt`. -/
noncomputable def truncationError (ω₀ s₁ s₂ R : ℝ) (φ : ℝ → ℝ → ℝ)
    (x t dx dt : ℝ) : ℝ :=
  (φ x (t + dt) - (fdAlpha1 ω₀ s₁ s₂ * φ (x - dx) t + fdAlpha2 ω₀ s₂ * φ x t +
    fdAlpha1 ω₀ s₁ s₂ * φ (x + dx) t + fdBeta1 ω₀ s₁ s₂ * φ (x - dx) (t - dt) +
    fdBeta2 ω₀ s₁ s₂ * φ x (t - dt) + fdBeta1 ω₀ s₁ s₂ * φ (x + dx) (t - dt) +
    fdGamma s₁ s₂ * φ x (t - 2 * dt) + fdDelta s₁ s₂ * dt * R)) / (fdDelta s₁ s₂ * dt)

theorem truncationError_def (ω₀ s₁ s₂ R : ℝ) (φ : ℝ → ℝ → ℝ) (x t dx dt : ℝ) :
    truncationError ω₀ s₁ s₂ R φ x t dx dt =
      (φ x (t + dt) - (fdAlpha1 ω₀ s₁ s₂ * φ (x - dx) t + fdAlpha2 ω₀ s₂ * φ x t +
        fdAlpha1 ω₀ s₁ s₂ * φ (x + dx) t + fdBeta1 ω₀ s₁ s₂ * φ (x - dx) (t - dt) +
        fdBeta2 ω₀ s₁ s₂ * φ x (t - dt) + fdBeta1 ω₀ s₁ s₂ * φ (x + dx) (t - dt) +
        fdGamma s₁ s₂ * φ x (t - 2 * dt) + fdDelta s₁ s₂ * dt * R)) / (fdDelta s₁ s₂ * dt) := rfl

/-- If the sampled grid values `(n, j) ↦ φ (j * dx) (n * dt)` satisfy the discrete four-level
finite-difference scheme `IsFourLevelFDSolution`, then `truncationError` vanishes identically at
every grid point `(j * dx, n * dt)` with `n ≥ 2`. -/
theorem truncationError_eq_zero_of_isFourLevelFDSolution {ω₀ s₁ s₂ dx dt R : ℝ}
    {φ : ℝ → ℝ → ℝ} (h : IsFourLevelFDSolution ω₀ s₁ s₂ dt R (fun n j ↦ φ (j * dx) (n * dt)))
    {n : ℕ} (hn : 2 ≤ n) (j : ℤ) :
    truncationError ω₀ s₁ s₂ R φ (j * dx) (n * dt) dx dt = 0 := by
  have hstep := h.step_eq hn j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnp1 : (((m + 2 : ℕ) + 1 : ℕ) : ℝ) * dt = ((m + 2 : ℕ) : ℝ) * dt + dt := by
    push_cast; ring
  have hnm1 : (((m + 2 - 1 : ℕ) : ℝ)) * dt = ((m + 2 : ℕ) : ℝ) * dt - dt := by
    rw [show m + 2 - 1 = m + 1 by omega]; push_cast; ring
  have hnm2 : (((m + 2 - 2 : ℕ) : ℝ)) * dt = ((m + 2 : ℕ) : ℝ) * dt - 2 * dt := by
    rw [show m + 2 - 2 = m by omega]; push_cast; ring
  have hjm1 : ((j - 1 : ℤ) : ℝ) * dx = (j : ℝ) * dx - dx := by push_cast; ring
  have hjp1 : ((j + 1 : ℤ) : ℝ) * dx = (j : ℝ) * dx + dx := by push_cast; ring
  change φ _ _ = _ at hstep
  rw [hnp1, hnm1, hnm2, hjm1, hjp1] at hstep
  rw [truncationError_def, hstep, sub_self, zero_div]

private lemma taylor_isBigO_pow_eight {g : ℝ → ℝ} (hg : ContDiff ℝ 8 g) :
    (fun h : ℝ ↦ g h - taylorWithinEval g 7 univ 0 h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 8) := by
  have htay8 := (taylor_isLittleO_univ (x₀ := 0) (n := 8) hg).isBigO
  simp only [sub_zero] at htay8
  have h8_term : (fun h : ℝ ↦ ((8 : ℕ).factorial : ℝ)⁻¹ * iteratedDeriv 8 g 0 * h ^ 8) =O[𝓝 0]
      (fun h : ℝ ↦ h ^ 8) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine (htay8.add h8_term).congr_left fun h ↦ ?_
  rw [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial_succ]
  push_cast; ring

private lemma stencil_iteratedDeriv_zero (ψ : ℝ → ℝ → ℝ → ℝ)
    (hψ_cd : ∀ a b : ℝ, ContDiff ℝ 8 (ψ a b)) (α₁ α₂ β₁ β₂ γ dR : ℝ) {n : ℕ} (hn : n ≤ 8) :
    iteratedDeriv n (fun h ↦ ψ 0 1 h - (α₁ * ψ (-1) 0 h + α₂ * ψ 0 0 h + α₁ * ψ 1 0 h +
      β₁ * ψ (-1) (-1) h + β₂ * ψ 0 (-1) h + β₁ * ψ 1 (-1) h + γ * ψ 0 (-2) h +
      dR * h ^ 2)) 0 =
      iteratedDeriv n (ψ 0 1) 0 -
        (α₁ * iteratedDeriv n (ψ (-1) 0) 0 + α₂ * iteratedDeriv n (ψ 0 0) 0 +
          α₁ * iteratedDeriv n (ψ 1 0) 0 + β₁ * iteratedDeriv n (ψ (-1) (-1)) 0 +
          β₂ * iteratedDeriv n (ψ 0 (-1)) 0 + β₁ * iteratedDeriv n (ψ 1 (-1)) 0 +
          γ * iteratedDeriv n (ψ 0 (-2)) 0 + (if n = 2 then 2 * dR else 0)) := by
  have hca : ∀ a b : ℝ, ContDiffAt ℝ n (ψ a b) 0 := fun a b ↦
    ((hψ_cd a b).of_le (by exact_mod_cast hn)).contDiffAt
  have hcmul : ∀ (k : ℝ) (f : ℝ → ℝ),
      iteratedDeriv n (fun h ↦ k * f h) 0 = k * iteratedDeriv n f 0 :=
    fun k f ↦ iteratedDeriv_const_mul_field k f
  have hlin : ContDiffAt ℝ n (fun h : ℝ ↦ dR * h ^ 2) 0 :=
    (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
  let s1 : ℝ → ℝ := fun h ↦ α₁ * ψ (-1) 0 h; let s2 : ℝ → ℝ := fun h ↦ α₂ * ψ 0 0 h
  let s3 : ℝ → ℝ := fun h ↦ α₁ * ψ 1 0 h; let s4 : ℝ → ℝ := fun h ↦ β₁ * ψ (-1) (-1) h
  let s5 : ℝ → ℝ := fun h ↦ β₂ * ψ 0 (-1) h; let s6 : ℝ → ℝ := fun h ↦ β₁ * ψ 1 (-1) h
  let s7 : ℝ → ℝ := fun h ↦ γ * ψ 0 (-2) h
  have hc1 : ContDiffAt ℝ n s1 0 := contDiffAt_const.mul (hca (-1) 0)
  have hc2 : ContDiffAt ℝ n s2 0 := contDiffAt_const.mul (hca 0 0)
  have hc3 : ContDiffAt ℝ n s3 0 := contDiffAt_const.mul (hca 1 0)
  have hc4 : ContDiffAt ℝ n s4 0 := contDiffAt_const.mul (hca (-1) (-1))
  have hc5 : ContDiffAt ℝ n s5 0 := contDiffAt_const.mul (hca 0 (-1))
  have hc6 : ContDiffAt ℝ n s6 0 := contDiffAt_const.mul (hca 1 (-1))
  have hc7 : ContDiffAt ℝ n s7 0 := contDiffAt_const.mul (hca 0 (-2))
  have hcd13 := (hc1.add hc2).add hc3; have hcd15 := (hcd13.add hc4).add hc5
  have hcd17 := (hcd15.add hc6).add hc7
  change iteratedDeriv n (fun h ↦ ψ 0 1 h -
    (s1 h + s2 h + s3 h + s4 h + s5 h + s6 h + s7 h + dR * h ^ 2)) 0 = _
  rw [iteratedDeriv_fun_sub (hca 0 1) (hcd17.add hlin)]
  congr 1
  rw [iteratedDeriv_fun_add hcd17 hlin, iteratedDeriv_fun_add (hcd15.add hc6) hc7,
    iteratedDeriv_fun_add hcd15 hc6, iteratedDeriv_fun_add (hcd13.add hc4) hc5,
    iteratedDeriv_fun_add hcd13 hc4, iteratedDeriv_fun_add (hc1.add hc2) hc3,
    iteratedDeriv_fun_add hc1 hc2]
  simp only [s1, s2, s3, s4, s5, s6, s7, hcmul, iteratedDeriv_fun_pow_zero]
  split_ifs with hn2
  · simp [Nat.factorial]; ring
  · simp

private lemma stencil_residual_taylor_isBigO {ω₀ s₁ s₂ κ R ε : ℝ} {φ : ℝ → ℝ → ℝ}
    (hκ : κ ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hε : ε = meshFourier ω₀ s₁)
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    let c := ε / κ
    let α₁ := fdAlpha1 ω₀ s₁ s₂
    let α₂ := fdAlpha2 ω₀ s₂
    let β₁ := fdBeta1 ω₀ s₁ s₂
    let β₂ := fdBeta2 ω₀ s₁ s₂
    let γ := fdGamma s₁ s₂
    let δ := fdDelta s₁ s₂
    let g : ℝ → ℝ := fun h ↦
      φ x (t + c * h ^ 2) -
        (α₁ * φ (x - h) t + α₂ * φ x t + α₁ * φ (x + h) t +
          β₁ * φ (x - h) (t - c * h ^ 2) + β₂ * φ x (t - c * h ^ 2) +
          β₁ * φ (x + h) (t - c * h ^ 2) + γ * φ x (t - 2 * c * h ^ 2) + δ * (c * h ^ 2) * R)
    (fun h ↦ g h +
      (δ * (ε / κ)) * ((fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * spaceDeriv 4 φ x t) *
        h ^ 4 +
      (δ * (ε / κ)) * ((sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * spaceDeriv 6 φ x t) *
        h ^ 6) =O[𝓝 0] (fun h : ℝ ↦ h ^ 8) := by
  dsimp only
  set c : ℝ := ε / κ
  set α₁ := fdAlpha1 ω₀ s₁ s₂
  set α₂ := fdAlpha2 ω₀ s₂
  set β₁ := fdBeta1 ω₀ s₁ s₂
  set β₂ := fdBeta2 ω₀ s₁ s₂
  set γ := fdGamma s₁ s₂
  set δ := fdDelta s₁ s₂
  set F : ℝ × ℝ → ℝ := Function.uncurry φ
  have hF8 : ContDiff ℝ 8 F := hφ.1
  have hF6 : ContDiff ℝ 6 F := hF8.of_le (by norm_num)
  have hF4 : ContDiff ℝ 4 F := hF8.of_le (by norm_num)
  have hF2 : ContDiff ℝ 2 F := hF8.of_le (by norm_num)
  let ψ : ℝ → ℝ → ℝ → ℝ := fun a b h ↦ F (x + a * h, t + (b * c) * h ^ 2)
  have hψ_cd : ∀ a b : ℝ, ContDiff ℝ 8 (ψ a b) := fun a b ↦
    contDiff_comp_parabola hF8 x t a (b * c)
  let g : ℝ → ℝ := fun h ↦
    ψ 0 1 h - (α₁ * ψ (-1) 0 h + α₂ * ψ 0 0 h + α₁ * ψ 1 0 h +
      β₁ * ψ (-1) (-1) h + β₂ * ψ 0 (-1) h + β₁ * ψ 1 (-1) h +
      γ * ψ 0 (-2) h + (δ * c * R) * h ^ 2)
  have hg_eq : ∀ h : ℝ, g h =
      φ x (t + c * h ^ 2) -
        (α₁ * φ (x - h) t + α₂ * φ x t + α₁ * φ (x + h) t +
          β₁ * φ (x - h) (t - c * h ^ 2) + β₂ * φ x (t - c * h ^ 2) +
          β₁ * φ (x + h) (t - c * h ^ 2) + γ * φ x (t - 2 * c * h ^ 2) + δ * (c * h ^ 2) * R) :=
    fun h ↦ by simp only [g, ψ, F, Function.uncurry_apply_pair, zero_mul, add_zero, one_mul,
      ← sub_eq_add_neg, neg_mul]; ring
  have hg_cd : ContDiff ℝ 8 g :=
    (hψ_cd 0 1).sub <| (((((((((contDiff_const.mul (hψ_cd (-1) 0)).add
      (contDiff_const.mul (hψ_cd 0 0))).add (contDiff_const.mul (hψ_cd 1 0))).add
      (contDiff_const.mul (hψ_cd (-1) (-1)))).add (contDiff_const.mul (hψ_cd 0 (-1)))).add
      (contDiff_const.mul (hψ_cd 1 (-1)))).add (contDiff_const.mul (hψ_cd 0 (-2)))).add
      (contDiff_const.mul (contDiff_id.pow 2))))
  have hg_odd_deriv : ∀ r : ℕ, iteratedDeriv (2 * r + 1) g 0 = 0 := fun r ↦ by
    have hcomp := iteratedDeriv_comp_neg (2 * r + 1) g 0
    have hfun : (fun h ↦ g (-h)) = g := funext fun h ↦ by rw [hg_eq (-h), hg_eq h]; ring_nf
    rw [hfun, neg_zero, Odd.neg_one_pow ⟨r, rfl⟩, neg_one_smul] at hcomp; linarith
  have hg0 : g 0 = 0 := by
    rw [hg_eq 0]; simp only [sq, mul_zero, zero_mul, add_zero, sub_zero]
    have h0 := scheme_zerothOrder_sum ω₀ s₁ s₂
    linear_combination -φ x t * h0
  have hsum_deriv : ∀ {n : ℕ}, n ≤ 8 → _ := fun {n} hn ↦
    stencil_iteratedDeriv_zero ψ hψ_cd α₁ α₂ β₁ β₂ γ (δ * c * R) hn
  have hpde1 : pDt F (x, t) = κ * pDx^[2] F (x, t) + R := congrFun (pDt_uncurry_eq hφ) (x, t)
  have hdt2 : pDt^[2] F (x, t) = κ ^ 2 * pDx^[4] F (x, t) := by
    rw [← timeDeriv_eq_pDt (m := 2) (by decide) hφ x t,
      ← spaceDeriv_eq_pDx (k := 4) (by decide) hφ x t]; exact hφ.timeDeriv_two x t
  have hdt3 : pDt^[3] F (x, t) = κ ^ 3 * pDx^[6] F (x, t) := by
    rw [← timeDeriv_eq_pDt (m := 3) (by decide) hφ x t,
      ← spaceDeriv_eq_pDx (k := 6) (by decide) hφ x t]; exact hφ.timeDeriv_three x t
  have hdx2t1 : pDt (pDx^[2] F) (x, t) = κ * pDx^[4] F (x, t) := by
    simpa only [Function.iterate_one, mixedDeriv_eq_pDt_pDx (k := 2) (m := 1) (by decide) hφ x t,
      spaceDeriv_eq_pDx (k := 4) (by decide) hφ x t] using hφ.mixedDeriv_two_one x t
  have hdx4t1 : pDt (pDx^[4] F) (x, t) = κ * pDx^[6] F (x, t) := by
    simpa only [Function.iterate_one, mixedDeriv_eq_pDt_pDx (k := 4) (m := 1) (by decide) hφ x t,
      spaceDeriv_eq_pDx (k := 6) (by decide) hφ x t] using hφ.mixedDeriv_four_one x t
  have hdx2t2 : pDt^[2] (pDx^[2] F) (x, t) = κ ^ 2 * pDx^[6] F (x, t) := by
    rw [← mixedDeriv_eq_pDt_pDx (k := 2) (m := 2) (by decide) hφ x t,
      ← spaceDeriv_eq_pDx (k := 6) (by decide) hφ x t]; exact hφ.mixedDeriv_two_two x t
  have hdiff_rel : α₁ + β₁ = δ * ε := by
    have hrat := scheme_diffusion_ratio (ω₀ := ω₀) hs₁ hs₂
    have hmul : α₁ + β₁ = meshFourier ω₀ s₁ * (s₁ * s₂) :=
      (div_eq_iff (mul_ne_zero hs₁ hs₂)).mp hrat
    rw [← hε] at hmul
    simpa only [δ, fdDelta_def, mul_comm] using hmul
  have htime_rel : 1 + 2 * β₁ + β₂ + 2 * γ = δ := scheme_timeDeriv_sum ω₀ s₁ s₂
  have hc_mul : κ * c = ε := by simp only [c]; field_simp [hκ]
  have hg2 : iteratedDeriv 2 g 0 = 0 := by
    rw [hsum_deriv (by decide), ite_eq_left (by decide : (2 : ℕ) = 2)]
    simp only [ψ]
    simp_rw [iteratedDeriv_comp_parabola_two hF2]
    rw [hpde1]
    calc
      _ = 2 * ((1 + 2 * β₁ + β₂ + 2 * γ) - δ) * c * R +
            2 * ((1 + 2 * β₁ + β₂ + 2 * γ) * (κ * c) - (α₁ + β₁)) * pDx^[2] F (x, t) := by ring
      _ = 0 := by rw [htime_rel, hc_mul, hdiff_rel]; ring
  have hg4 : iteratedDeriv 4 g 0 =
      -24 * (δ * (ε / κ)) * ((fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ *
        spaceDeriv 4 φ x t) := by
    rw [hsum_deriv (by decide), ite_eq_right (by decide : (4 : ℕ) ≠ 2)]
    simp only [ψ]
    simp_rw [iteratedDeriv_comp_parabola_four hF4]
    rw [hdx2t1, hdt2, ← spaceDeriv_eq_pDx (k := 4) (by decide) hφ x t]
    have hfour_rel :
        -(2 * (α₁ + β₁)) + 24 * β₁ * ε + 12 * (1 - 2 * β₁ - β₂ - 4 * γ) * ε ^ 2 =
          -24 * δ * ε * (fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) := by
      rw [fourthOrderResidual_def, hε, meshFourier_def]
      dsimp only [α₁, β₁, β₂, γ, δ]
      rw [fdAlpha1_def, fdBeta1_def, fdBeta2_def, fdGamma_def, fdDelta_def]
      field_simp [hs₁, hs₂]; ring
    calc
      _ = (-(2 * (α₁ + β₁)) + 24 * β₁ * (κ * c) +
            12 * (1 - 2 * β₁ - β₂ - 4 * γ) * (κ * c) ^ 2) * spaceDeriv 4 φ x t := by ring
      _ = (-24 * δ * ε * (fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂))) * spaceDeriv 4 φ x t := by
          rw [hc_mul, hfour_rel]
      _ = -24 * (δ * (ε / κ)) * ((fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ *
            spaceDeriv 4 φ x t) := by field_simp [hκ]
  have hg6 : iteratedDeriv 6 g 0 =
      -720 * (δ * (ε / κ)) * ((sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ *
        spaceDeriv 6 φ x t) := by
    rw [hsum_deriv (by decide), ite_eq_right (by decide : (6 : ℕ) ≠ 2)]
    simp only [ψ]
    simp_rw [iteratedDeriv_comp_parabola_six hF6]
    rw [hdx4t1, hdx2t2, hdt3, ← spaceDeriv_eq_pDx (k := 6) (by decide) hφ x t]
    have hsix_rel :
        -(2 * (α₁ + β₁)) + 60 * β₁ * ε - 360 * β₁ * ε ^ 2 +
            120 * (1 + 2 * β₁ + β₂ + 8 * γ) * ε ^ 3 =
          -720 * δ * ε * (sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) := by
      rw [sixthOrderResidual_def, hε, meshFourier_def]
      dsimp only [α₁, β₁, β₂, γ, δ]
      rw [fdAlpha1_def, fdBeta1_def, fdBeta2_def, fdGamma_def, fdDelta_def]
      field_simp [hs₁, hs₂]; ring
    calc
      _ = (-(2 * (α₁ + β₁)) + 60 * β₁ * (κ * c) - 360 * β₁ * (κ * c) ^ 2 +
            120 * (1 + 2 * β₁ + β₂ + 8 * γ) * (κ * c) ^ 3) * spaceDeriv 6 φ x t := by ring
      _ = (-720 * δ * ε * (sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂))) * spaceDeriv 6 φ x t := by
          rw [hc_mul, hsix_rel]
      _ = -720 * (δ * (ε / κ)) * ((sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ *
            spaceDeriv 6 φ x t) := by field_simp [hκ]
  have htay_eval : ∀ h : ℝ, taylorWithinEval g 7 univ 0 h =
      -(δ * (ε / κ)) * ((fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ *
          spaceDeriv 4 φ x t) * h ^ 4 -
        (δ * (ε / κ)) * ((sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ *
          spaceDeriv 6 φ x t) * h ^ 6 := fun h ↦ by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      sub_zero, iteratedDerivWithin_univ, smul_eq_mul]
    rw [iteratedDeriv_zero, hg0, hg_odd_deriv 0, hg2, hg_odd_deriv 1, hg4, hg_odd_deriv 2, hg6,
      hg_odd_deriv 3]
    norm_num [Nat.factorial]; ring
  refine (taylor_isBigO_pow_eight hg_cd).congr_left fun h ↦ ?_
  rw [htay_eval h, hg_eq h]; ring

/-- Local truncation error expansion under diffusive scaling `dt = ε * dx ^ 2 / κ` for nonzero
parameters `κ, s₁, s₂, ε` with `ε = meshFourier ω₀ s₁`. -/
theorem truncationError_expansion_of_ne_zero {ω₀ s₁ s₂ κ R ε : ℝ} {φ : ℝ → ℝ → ℝ}
    (hκ : κ ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hε_ne : ε ≠ 0) (hε : ε = meshFourier ω₀ s₁)
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    (fun dx : ℝ ↦ truncationError ω₀ s₁ s₂ R φ x t dx (ε * dx ^ 2 / κ) +
      (fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * dx ^ 2 * spaceDeriv 4 φ x t +
      (sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * dx ^ 4 * spaceDeriv 6 φ x t)
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 6) := by
  have hrem := stencil_residual_taylor_isBigO hκ hs₁ hs₂ hε hφ x t
  dsimp only at hrem
  set a : ℝ := fdDelta s₁ s₂ * (ε / κ)
  have ha_ne : a ≠ 0 := by
    dsimp only [a]; rw [fdDelta_def]
    exact mul_ne_zero (mul_ne_zero hs₁ hs₂) (div_ne_zero hε_ne hκ)
  obtain ⟨C, hC⟩ := hrem.bound
  refine Asymptotics.IsBigO.of_bound (|a⁻¹| * C) ?_
  filter_upwards [hC] with dx hdx
  by_cases hdx0 : dx = 0
  · subst hdx0; simp [truncationError_def]
  · have hlhs : truncationError ω₀ s₁ s₂ R φ x t dx (ε * dx ^ 2 / κ) +
          (fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * dx ^ 2 * spaceDeriv 4 φ x t +
          (sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * dx ^ 4 * spaceDeriv 6 φ x t =
        a⁻¹ * ((φ x (t + ε / κ * dx ^ 2) -
          (fdAlpha1 ω₀ s₁ s₂ * φ (x - dx) t + fdAlpha2 ω₀ s₂ * φ x t +
            fdAlpha1 ω₀ s₁ s₂ * φ (x + dx) t +
            fdBeta1 ω₀ s₁ s₂ * φ (x - dx) (t - ε / κ * dx ^ 2) +
            fdBeta2 ω₀ s₁ s₂ * φ x (t - ε / κ * dx ^ 2) +
            fdBeta1 ω₀ s₁ s₂ * φ (x + dx) (t - ε / κ * dx ^ 2) +
            fdGamma s₁ s₂ * φ x (t - 2 * (ε / κ) * dx ^ 2) +
            fdDelta s₁ s₂ * (ε / κ * dx ^ 2) * R)) +
          a * ((fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * spaceDeriv 4 φ x t) * dx ^ 4 +
          a * ((sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * spaceDeriv 6 φ x t) * dx ^ 6) /
          dx ^ 2 := by
      rw [truncationError_def]
      dsimp only [a]
      rw [fdAlpha1_def, fdAlpha2_def, fdBeta1_def, fdBeta2_def, fdGamma_def, fdDelta_def]
      field_simp [hdx0, hκ, hs₁, hs₂, hε_ne]
    rw [hlhs, Real.norm_eq_abs, abs_div, abs_mul, Real.norm_eq_abs,
      show |dx ^ 2| = dx ^ 2 by exact abs_of_nonneg (sq_nonneg dx)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdx
    have hmul := mul_le_mul_of_nonneg_left hdx (abs_nonneg a⁻¹)
    have hdiv := div_le_div_of_nonneg_right hmul (sq_nonneg dx)
    refine hdiv.trans_eq ?_
    rw [show |dx ^ 8| = dx ^ 2 * |dx ^ 6| by
        rw [show dx ^ 8 = dx ^ 2 * dx ^ 6 by ring, abs_mul, abs_of_nonneg (sq_nonneg dx)],
      mul_assoc, mul_comm C (dx ^ 2 * |dx ^ 6|), ← mul_assoc (|a⁻¹|)]
    field_simp [pow_ne_zero 2 hdx0]

/-- Local truncation error expansion under diffusive scaling `dt = ε * dx ^ 2 / κ` for positive
diffusivity `κ > 0`, `ω₀ < 1`, `0 < s₁ < 2`, and `s₂ > 0` with `ε = meshFourier ω₀ s₁`. -/
theorem truncationError_expansion {ω₀ s₁ s₂ κ R ε : ℝ} {φ : ℝ → ℝ → ℝ}
    (hκ : 0 < κ) (hω₀ : ω₀ < 1) (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < 2) (hs₂ : 0 < s₂)
    (hε : ε = meshFourier ω₀ s₁) (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    (fun dx : ℝ ↦ truncationError ω₀ s₁ s₂ R φ x t dx (ε * dx ^ 2 / κ) +
      (fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * dx ^ 2 * spaceDeriv 4 φ x t +
      (sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * dx ^ 4 * spaceDeriv 6 φ x t)
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 6) :=
  truncationError_expansion_of_ne_zero hκ.ne' hs₁_pos.ne' hs₂.ne'
    (hε ▸ meshFourier_pos hω₀ hs₁_pos hs₁_lt).ne' hε hφ x t

/-- General second-order spatial accuracy `O(Δx^2)` under diffusive scaling. -/
theorem truncationError_isBigO_sq {ω₀ s₁ s₂ κ R ε : ℝ} {φ : ℝ → ℝ → ℝ}
    (hκ : 0 < κ) (hω₀ : ω₀ < 1) (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < 2) (hs₂ : 0 < s₂)
    (hε : ε = meshFourier ω₀ s₁) (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    (fun dx : ℝ ↦ truncationError ω₀ s₁ s₂ R φ x t dx (ε * dx ^ 2 / κ))
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hexp := truncationError_expansion hκ hω₀ hs₁_pos hs₁_lt hs₂ hε hφ x t
  have h62 : (fun dx : ℝ ↦ dx ^ 6) =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 2) :=
    (Asymptotics.isLittleO_pow_pow (by omega : 2 < 6)).isBigO
  have h42 : (fun dx : ℝ ↦ dx ^ 4) =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 2) :=
    (Asymptotics.isLittleO_pow_pow (by omega : 2 < 4)).isBigO
  have hA : (fun dx : ℝ ↦ ((fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ *
      spaceDeriv 4 φ x t) * dx ^ 2) =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 2) :=
    (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 2) (𝓝 0)).const_mul_left _
  have hB : (fun dx : ℝ ↦ ((sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ *
      spaceDeriv 6 φ x t) * dx ^ 4) =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 2) :=
    h42.const_mul_left _
  have hrem2 : (fun dx : ℝ ↦
      (fourthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * dx ^ 2 * spaceDeriv 4 φ x t +
      (sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ * dx ^ 4 * spaceDeriv 6 φ x t)
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 2) :=
    (hA.add hB).congr_left fun dx ↦ by ring
  refine ((hexp.trans h62).sub hrem2).congr_left fun dx ↦ by ring

/-- Fourth-order spatial accuracy `O(Δx^4)` when `fourthOrderResidual ω₀ s₁ s₂ ε = 0`. -/
theorem truncationError_isBigO_pow_four {ω₀ s₁ s₂ κ R ε : ℝ} {φ : ℝ → ℝ → ℝ}
    (hκ : 0 < κ) (hω₀ : ω₀ < 1) (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < 2) (hs₂ : 0 < s₂)
    (hε : ε = meshFourier ω₀ s₁) (h4 : fourthOrderResidual ω₀ s₁ s₂ ε = 0)
    (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    (fun dx : ℝ ↦ truncationError ω₀ s₁ s₂ R φ x t dx (ε * dx ^ 2 / κ))
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 4) := by
  have hexp := truncationError_expansion hκ hω₀ hs₁_pos hs₁_lt hs₂ hε hφ x t
  have h64 : (fun dx : ℝ ↦ dx ^ 6) =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 4) :=
    (Asymptotics.isLittleO_pow_pow (by omega : 4 < 6)).isBigO
  have hB : (fun dx : ℝ ↦ ((sixthOrderResidual ω₀ s₁ s₂ ε / (s₁ * s₂)) * κ *
      spaceDeriv 6 φ x t) * dx ^ 4) =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 4) :=
    (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 4) (𝓝 0)).const_mul_left _
  refine ((hexp.trans h64).sub hB).congr_left fun dx ↦ ?_
  rw [h4]; ring

/-- Sixth-order spatial accuracy `O(Δx^6)` when both `fourthOrderResidual ω₀ s₁ s₂ ε = 0` and
`sixthOrderResidual ω₀ s₁ s₂ ε = 0`. -/
theorem truncationError_isBigO_pow_six {ω₀ s₁ s₂ κ R ε : ℝ} {φ : ℝ → ℝ → ℝ}
    (hκ : 0 < κ) (hω₀ : ω₀ < 1) (hs₁_pos : 0 < s₁) (hs₁_lt : s₁ < 2) (hs₂ : 0 < s₂)
    (hε : ε = meshFourier ω₀ s₁) (h4 : fourthOrderResidual ω₀ s₁ s₂ ε = 0)
    (h6 : sixthOrderResidual ω₀ s₁ s₂ ε = 0) (hφ : IsDiffusionPDESolution κ R φ) (x t : ℝ) :
    (fun dx : ℝ ↦ truncationError ω₀ s₁ s₂ R φ x t dx (ε * dx ^ 2 / κ))
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ 6) := by
  refine (truncationError_expansion hκ hω₀ hs₁_pos hs₁_lt hs₂ hε hφ x t).congr_left fun dx ↦ ?_
  rw [h4, h6]; ring

/-- Nontrivial intended-domain witness: the trigonometric-exponential mode
`φ(x, t) = sin(π x) exp(-κ π² t)` is a smooth diffusion PDE solution with `R = 0`. -/
theorem isDiffusionPDESolution_sin_exp (κ : ℝ) :
    IsDiffusionPDESolution κ 0
      (fun x t ↦ Real.sin (Real.pi * x) * Real.exp (-κ * Real.pi ^ 2 * t)) := by
  refine ⟨?_, ?_⟩
  · have hu : Function.uncurry
        (fun x t ↦ Real.sin (Real.pi * x) * Real.exp (-κ * Real.pi ^ 2 * t)) =
        fun p : ℝ × ℝ ↦ Real.sin (Real.pi * p.1) * Real.exp (-κ * Real.pi ^ 2 * p.2) := rfl
    rw [hu]
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))
  · intro x t
    have hdt : HasDerivAt (fun τ ↦ Real.sin (Real.pi * x) * Real.exp (-κ * Real.pi ^ 2 * τ))
        (Real.sin (Real.pi * x) * ((-κ * Real.pi ^ 2) * Real.exp (-κ * Real.pi ^ 2 * t))) t := by
      have h1 : HasDerivAt (fun τ ↦ -κ * Real.pi ^ 2 * τ) (-κ * Real.pi ^ 2) t := by
        convert (hasDerivAt_id t).const_mul (-κ * Real.pi ^ 2) using 1
        · ext τ; simp only [id_eq]
        · ring
      convert (h1.exp).const_mul (Real.sin (Real.pi * x)) using 1; ring
    have hdx1 : ∀ u : ℝ, HasDerivAt
        (fun y ↦ Real.sin (Real.pi * y) * Real.exp (-κ * Real.pi ^ 2 * t))
        ((Real.pi * Real.cos (Real.pi * u)) * Real.exp (-κ * Real.pi ^ 2 * t)) u := fun u ↦ by
      have h1 : HasDerivAt (fun y ↦ Real.pi * y) Real.pi u := by
        simpa using (hasDerivAt_id u).const_mul Real.pi
      convert (h1.sin).mul_const (Real.exp (-κ * Real.pi ^ 2 * t)) using 1; ring
    have hdx1_eq : deriv (fun y ↦ Real.sin (Real.pi * y) * Real.exp (-κ * Real.pi ^ 2 * t)) =
        fun u ↦ (Real.pi * Real.cos (Real.pi * u)) * Real.exp (-κ * Real.pi ^ 2 * t) :=
      funext fun u ↦ (hdx1 u).deriv
    have hdx2 : HasDerivAt
        (fun u ↦ (Real.pi * Real.cos (Real.pi * u)) * Real.exp (-κ * Real.pi ^ 2 * t))
        ((Real.pi * (-Real.sin (Real.pi * x) * Real.pi)) * Real.exp (-κ * Real.pi ^ 2 * t)) x := by
      have h1 : HasDerivAt (fun y ↦ Real.pi * y) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      convert ((h1.cos).const_mul Real.pi).mul_const (Real.exp (-κ * Real.pi ^ 2 * t)) using 1
    rw [timeDeriv_def, iteratedDeriv_one, hdt.deriv, spaceDeriv_def, iteratedDeriv_succ,
      iteratedDeriv_one, hdx1_eq, hdx2.deriv]
    ring

end AnalyticTruncationError

end Papers.arxiv_2012_10678
