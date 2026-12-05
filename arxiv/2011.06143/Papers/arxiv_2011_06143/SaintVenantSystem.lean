module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekaterina Epshteyn, Thuong Nguyen,
   "Adaptive Central-Upwind Scheme on Triangular Grids for the Saint-Venant System",
   arXiv:2011.06143 (v1), https://arxiv.org/abs/2011.06143v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Two-Dimensional Saint-Venant Shallow-Water System

Continuous PDE foundations for the two-dimensional Saint-Venant system of shallow-water balance
laws over variable bottom topography, formalized from Sections 1 and 2 of Epshteyn and Nguyen
(`arXiv:2011.06143v1`) under standard Lean axioms. We establish the conservative and equilibrium
`(w, hu, hv)` formulations with their exact equivalence on strictly wet states, lake-at-rest
hydrostatic preservation, and the Fréchet directional flux Jacobian with its hyperbolic real
eigenstructure.

## Main declarations
* `StateVec`, `partialT`, `HasSpaceTimePartialsAt`, `SatisfiesSaintVenantConservative`,
  `satisfiesSaintVenantConservative_lakeAtRest`,
  `not_satisfiesSaintVenantConservative_tiltedSurface`,
  `not_satisfiesSaintVenantConservative_expSurface`.
* `sweEquilibriumState`, `waterDepth`, `sweFluxF`, `sweFluxG`, `sweSource`, `sweNormalFlux`,
  `sweFluxF_lakeAtRest`, `sweFluxG_lakeAtRest`, `sweNormalFlux_neg`,
  `SatisfiesSaintVenantEquilibrium`, `satisfiesSaintVenantConservative_iff_equilibrium`.
* `sweDirectionalJacobian`, `hasFDerivAt_sweNormalFlux`, `sweNormalSpeedMinus`,
  `sweNormalSpeedPlus`, `sweRightEigenvectorMinus`, `sweRightEigenvectorShear`,
  `sweRightEigenvectorPlus`, `charpoly_sweDirectionalJacobian`,
  `linearIndependent_sweRightEigenvectors`, `hasEigenvalue_sweDirectionalJacobian_iff`,
  `sweNormalSpeedMinus_lt_and_lt_sweNormalSpeedPlus`.

## Source correspondence
* Section 1, conservative 2-D Saint-Venant system `(1.1a)`–`(1.1c)`
  (–) and lake-at-rest steady state (`arXiv:2011.06143v1`):
  `SatisfiesSaintVenantConservative`, `satisfiesSaintVenantConservative_lakeAtRest`.
* Section 2, equilibrium state variables $\bm{U} = (w, hu, hv)^\top$ and system
   `(2.1)`: `sweEquilibriumState`, `waterDepth`, `sweFluxF`, `sweFluxG`, `sweSource`,
  `sweNormalFlux`, `SatisfiesSaintVenantEquilibrium`,
  `satisfiesSaintVenantConservative_iff_equilibrium`.
* Section 2, directional flux Jacobian $J_{jk}$ and local wave speeds in
   `(2.7)`: `sweDirectionalJacobian`, `hasFDerivAt_sweNormalFlux`,
  `sweNormalSpeedMinus`, `sweNormalSpeedPlus`, `charpoly_sweDirectionalJacobian`,
  `linearIndependent_sweRightEigenvectors`, `hasEigenvalue_sweDirectionalJacobian_iff`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2011_06143

open FiniteElement.TaylorHood
open scoped Polynomial Topology

/-! ### 1. Conservative 2-D Saint-Venant System and Lake-at-Rest Steady States -/

/-- Three-component state, flux, or source vector `(w, hu, hv)` for the 2-D Saint-Venant system. -/
abbrev StateVec := Fin 3 → ℝ

/-- Temporal partial derivative `∂_t φ(t, x)` of a space-time scalar field `φ : ℝ → Vec2 → ℝ`. -/
noncomputable def partialT (φ : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) : ℝ :=
  deriv (fun s ↦ φ s x) t

theorem partialT_def (φ : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) :
    partialT φ t x = deriv (fun s ↦ φ s x) t := by rfl

@[simp] theorem partialT_const (c : ℝ) (t : ℝ) (x : Vec2) :
    partialT (fun _ _ ↦ c) t x = 0 := by exact deriv_const t c

/-- Time-independent spatial fields have vanishing temporal partial derivative. -/
theorem partialT_timeIndep (f : Vec2 → ℝ) (t : ℝ) (x : Vec2) :
    partialT (fun _ y ↦ f y) t x = 0 := by exact deriv_const t (f x)

/-- Temporal partial derivative of a sum of temporally differentiable fields. -/
theorem partialT_add {φ ψ : ℝ → Vec2 → ℝ} {t : ℝ} {x : Vec2}
    (hφ : DifferentiableAt ℝ (fun s ↦ φ s x) t) (hψ : DifferentiableAt ℝ (fun s ↦ ψ s x) t) :
    partialT (fun s y ↦ φ s y + ψ s y) t x = partialT φ t x + partialT ψ t x := by
  exact deriv_add hφ hψ

/-- Product rule for the temporal partial derivative. -/
theorem partialT_mul {φ ψ : ℝ → Vec2 → ℝ} {t : ℝ} {x : Vec2}
    (hφ : DifferentiableAt ℝ (fun s ↦ φ s x) t) (hψ : DifferentiableAt ℝ (fun s ↦ ψ s x) t) :
    partialT (fun s y ↦ φ s y * ψ s y) t x = partialT φ t x * ψ t x + φ t x * partialT ψ t x := by
  exact deriv_fun_mul hφ hψ

/-- Scalar multiplication rule for the temporal partial derivative. -/
theorem partialT_smul (c : ℝ) {φ : ℝ → Vec2 → ℝ} {t : ℝ} {x : Vec2}
    (hφ : DifferentiableAt ℝ (fun s ↦ φ s x) t) :
    partialT (fun s y ↦ c * φ s y) t x = c * partialT φ t x := by
  exact deriv_const_mul c hφ

/-- Square rule for the temporal partial derivative. -/
theorem partialT_sq {φ : ℝ → Vec2 → ℝ} {t : ℝ} {x : Vec2}
    (hφ : DifferentiableAt ℝ (fun s ↦ φ s x) t) :
    partialT (fun s y ↦ (φ s y) ^ 2) t x = 2 * φ t x * partialT φ t x := by
  simpa only [sq] using (partialT_mul hφ hφ).trans (by ring)

/-- Regularity guard ensuring temporal differentiability at `t` and spatial coordinate partial
derivatives at `x` for a space-time scalar field `φ : ℝ → Vec2 → ℝ`. -/
def HasSpaceTimePartialsAt (φ : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) : Prop :=
  DifferentiableAt ℝ (fun s ↦ φ s x) t ∧ HasScalarPartialsAt2D (φ t) x

theorem hasSpaceTimePartialsAt_def (φ : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) :
    HasSpaceTimePartialsAt φ t x =
      (DifferentiableAt ℝ (fun s ↦ φ s x) t ∧ HasScalarPartialsAt2D (φ t) x) := by rfl

@[simp, grind =] theorem hasSpaceTimePartialsAt_iff (φ : ℝ → Vec2 → ℝ) (t : ℝ) (x : Vec2) :
    HasSpaceTimePartialsAt φ t x ↔
      DifferentiableAt ℝ (fun s ↦ φ s x) t ∧ HasScalarPartialsAt2D (φ t) x := by exact Iff.rfl

private lemma hasScalarPartialsAt2D_const (c : ℝ) (x : Vec2) :
    HasScalarPartialsAt2D (fun _ ↦ c) x := ⟨differentiableAt_const c, differentiableAt_const c⟩

private lemma hasScalarPartialsAt2D_sub {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    HasScalarPartialsAt2D (fun y ↦ φ y - ψ y) x := ⟨hφ.1.sub hψ.1, hφ.2.sub hψ.2⟩

private lemma hasScalarPartialsAt2D_add {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    HasScalarPartialsAt2D (fun y ↦ φ y + ψ y) x := ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩

private lemma hasScalarPartialsAt2D_mul {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    HasScalarPartialsAt2D (fun y ↦ φ y * ψ y) x := ⟨hφ.1.mul hψ.1, hφ.2.mul hψ.2⟩

private lemma hasScalarPartialsAt2D_sq {φ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) :
    HasScalarPartialsAt2D (fun y ↦ (φ y) ^ 2) x := ⟨hφ.1.pow 2, hφ.2.pow 2⟩

private lemma partialX_mul {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    partialX (fun y ↦ φ y * ψ y) x = partialX φ x * ψ x + φ x * partialX ψ x := by
  have hm := deriv_fun_mul hφ.1 hψ.1
  rwa [show x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = x by simp] at hm

private lemma partialY_mul {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    partialY (fun y ↦ φ y * ψ y) x = partialY φ x * ψ x + φ x * partialY ψ x := by
  have hm := deriv_fun_mul hφ.2 hψ.2
  rwa [show x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = x by simp] at hm

private lemma partialX_sq {φ : Vec2 → ℝ} {x : Vec2} (hφ : HasScalarPartialsAt2D φ x) :
    partialX (fun y ↦ (φ y) ^ 2) x = 2 * φ x * partialX φ x := by
  simpa only [sq] using (partialX_mul hφ hφ).trans (by ring)

private lemma partialY_sq {φ : Vec2 → ℝ} {x : Vec2} (hφ : HasScalarPartialsAt2D φ x) :
    partialY (fun y ↦ (φ y) ^ 2) x = 2 * φ x * partialY φ x := by
  simpa only [sq] using (partialY_mul hφ hφ).trans (by ring)

/-- Classical conservative 2-D Saint-Venant shallow-water equations on `I × Ω` with gravitational
acceleration `g` and time-independent bottom topography `B`, bundling pointwise differentiability
guards for `B`, `h`, `u`, `v` with mass and horizontal momentum balance. -/
def SatisfiesSaintVenantConservative (g : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (h u v : ℝ → Vec2 → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    HasScalarPartialsAt2D B x ∧ HasSpaceTimePartialsAt h t x ∧
    HasSpaceTimePartialsAt u t x ∧ HasSpaceTimePartialsAt v t x ∧
    partialT h t x + partialX (fun y ↦ h t y * u t y) x +
      partialY (fun y ↦ h t y * v t y) x = 0 ∧
    partialT (fun s y ↦ h s y * u s y) t x +
      partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
      partialY (fun y ↦ h t y * u t y * v t y) x = -g * h t x * partialX B x ∧
    partialT (fun s y ↦ h s y * v s y) t x +
      partialX (fun y ↦ h t y * u t y * v t y) x +
      partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x = -g * h t x * partialY B x

theorem satisfiesSaintVenantConservative_def (g : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (h u v : ℝ → Vec2 → ℝ) :
    SatisfiesSaintVenantConservative g I Ω B h u v =
      (∀ t ∈ I, ∀ x ∈ Ω, HasScalarPartialsAt2D B x ∧ HasSpaceTimePartialsAt h t x ∧
        HasSpaceTimePartialsAt u t x ∧ HasSpaceTimePartialsAt v t x ∧
        partialT h t x + partialX (fun y ↦ h t y * u t y) x +
          partialY (fun y ↦ h t y * v t y) x = 0 ∧
        partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
          partialY (fun y ↦ h t y * u t y * v t y) x = -g * h t x * partialX B x ∧
        partialT (fun s y ↦ h s y * v s y) t x + partialX (fun y ↦ h t y * u t y * v t y) x +
          partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x =
          -g * h t x * partialY B x) := by rfl

theorem satisfiesSaintVenantConservative_iff (g : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (h u v : ℝ → Vec2 → ℝ) :
    SatisfiesSaintVenantConservative g I Ω B h u v ↔
      ∀ t ∈ I, ∀ x ∈ Ω, HasScalarPartialsAt2D B x ∧ HasSpaceTimePartialsAt h t x ∧
        HasSpaceTimePartialsAt u t x ∧ HasSpaceTimePartialsAt v t x ∧
        partialT h t x + partialX (fun y ↦ h t y * u t y) x +
          partialY (fun y ↦ h t y * v t y) x = 0 ∧
        partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
          partialY (fun y ↦ h t y * u t y * v t y) x = -g * h t x * partialX B x ∧
        partialT (fun s y ↦ h s y * v s y) t x + partialX (fun y ↦ h t y * u t y * v t y) x +
          partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x =
          -g * h t x * partialY B x := by exact Iff.rfl

/-- Lake-at-rest steady-state property: for any differentiable bottom topography `B` on `Ω` and any
constant free-surface elevation `w₀`, the hydrostatic state `h(t, x) = w₀ - B(x)` with zero
velocity `u = 0`, `v = 0` is an exact solution of the conservative Saint-Venant system. -/
theorem satisfiesSaintVenantConservative_lakeAtRest (g w₀ : ℝ) (I : Set ℝ) (Ω : Set Vec2)
    {B : Vec2 → ℝ} (hB : ∀ x ∈ Ω, HasScalarPartialsAt2D B x) :
    SatisfiesSaintVenantConservative g I Ω B (fun _ x ↦ w₀ - B x) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro t _ x hx
  have hBx := hB x hx
  have hhx := hasScalarPartialsAt2D_sub (hasScalarPartialsAt2D_const w₀ x) hBx
  refine ⟨hBx, ⟨differentiableAt_const _, hhx⟩,
    ⟨differentiableAt_const 0, hasScalarPartialsAt2D_const 0 x⟩,
    ⟨differentiableAt_const 0, hasScalarPartialsAt2D_const 0 x⟩, ?_, ?_, ?_⟩
  · simp only [partialT_timeIndep, mul_zero, partialX_const, partialY_const, add_zero]
  · simp only [mul_zero, zero_pow two_ne_zero, add_zero, zero_add, partialT_const, partialY_const]
    rw [partialX_smul (g / 2) (hasScalarPartialsAt2D_sq hhx), partialX_sq hhx,
      partialX_sub (hasScalarPartialsAt2D_const w₀ x) hBx, partialX_const]; ring
  · simp only [mul_zero, zero_pow two_ne_zero, add_zero, zero_add, partialT_const, partialX_const]
    rw [partialY_smul (g / 2) (hasScalarPartialsAt2D_sq hhx), partialY_sq hhx,
      partialY_sub (hasScalarPartialsAt2D_const w₀ x) hBx, partialY_const]; ring

private lemma partialX_coord_zero (x : Vec2) : partialX (fun y : Vec2 ↦ y 0) x = 1 := by
  change deriv (fun s : ℝ ↦ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) 0 = 1
  rw [show (fun s : ℝ ↦ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
    fun s ↦ x 0 + s from funext fun s ↦ by simp]
  exact ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).deriv

private lemma hasScalarPartialsAt2D_coord_zero (x : Vec2) :
    HasScalarPartialsAt2D (fun y : Vec2 ↦ y 0) x := by
  refine ⟨?_, ?_⟩
  · rw [show (fun s : ℝ ↦ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
      fun s ↦ x 0 + s from funext fun s ↦ by simp]
    exact ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).differentiableAt
  · rw [show (fun s : ℝ ↦ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) =
      fun _ ↦ x 0 from funext fun s ↦ by simp]
    exact differentiableAt_const (x 0)

/-- Non-solution witness: a tilted stationary water surface `h(t, x) = 1 + x_0` over a flat bed
`B = 0` with `u = v = 0` fails horizontal momentum balance whenever `g > 0`, `I` is nonempty, and
`Ω` contains a point with `1 + x_0 ≠ 0`. -/
theorem not_satisfiesSaintVenantConservative_tiltedSurface {g : ℝ} {I : Set ℝ} {Ω : Set Vec2}
    (hg : 0 < g) (hI : I.Nonempty) (hΩ : ∃ x ∈ Ω, 1 + x 0 ≠ 0) :
    ¬ SatisfiesSaintVenantConservative g I Ω (fun _ ↦ 0) (fun _ x ↦ 1 + x 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro hsol
  obtain ⟨t₀, ht₀⟩ := hI; obtain ⟨x₀, hx₀, hne⟩ := hΩ
  have hmom := (hsol t₀ ht₀ x₀ hx₀).2.2.2.2.2.1
  have hhx := hasScalarPartialsAt2D_add (hasScalarPartialsAt2D_const 1 x₀)
    (hasScalarPartialsAt2D_coord_zero x₀)
  simp only [mul_zero, zero_pow two_ne_zero, zero_add, add_zero, partialT_const,
    partialX_const, partialY_const] at hmom
  rw [partialX_smul (g / 2) (hasScalarPartialsAt2D_sq hhx), partialX_sq hhx,
    partialX_add (hasScalarPartialsAt2D_const 1 x₀) (hasScalarPartialsAt2D_coord_zero x₀),
    partialX_const, partialX_coord_zero] at hmom
  exact (mul_ne_zero hg.ne' hne) (by linarith)

/-- Non-solution witness on arbitrary nonempty `I` and `Ω`: a strictly positive exponentially
tilted stationary water surface `h(t, x) = exp(x_0)` over a flat bed `B = 0` with `u = v = 0`
never satisfies the conservative Saint-Venant system when `g > 0`. -/
theorem not_satisfiesSaintVenantConservative_expSurface {g : ℝ} {I : Set ℝ} {Ω : Set Vec2}
    (hg : 0 < g) (hI : I.Nonempty) (hΩ : Ω.Nonempty) :
    ¬ SatisfiesSaintVenantConservative g I Ω (fun _ ↦ 0) (fun _ x ↦ Real.exp (x 0))
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro hsol
  obtain ⟨t₀, ht₀⟩ := hI; obtain ⟨x₀, hx₀⟩ := hΩ
  have hmom := (hsol t₀ ht₀ x₀ hx₀).2.2.2.2.2.1
  have hexp_diff : HasScalarPartialsAt2D (fun y : Vec2 ↦ Real.exp (y 0)) x₀ :=
    ⟨Real.differentiableAt_exp.comp 0 (hasScalarPartialsAt2D_coord_zero x₀).1,
      Real.differentiableAt_exp.comp 0 (hasScalarPartialsAt2D_coord_zero x₀).2⟩
  have hexp_px : partialX (fun y : Vec2 ↦ Real.exp (y 0)) x₀ = Real.exp (x₀ 0) := by
    change deriv (fun s : ℝ ↦ Real.exp ((x₀ + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0))
      0 = Real.exp (x₀ 0)
    rw [show (fun s : ℝ ↦ Real.exp ((x₀ + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) =
      fun s ↦ Real.exp (x₀ 0 + s) from funext fun s ↦ by simp]
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x₀ 0)).exp).deriv
  simp only [mul_zero, zero_pow two_ne_zero, zero_add, add_zero, partialT_const,
    partialX_const, partialY_const] at hmom
  rw [partialX_smul (g / 2) (hasScalarPartialsAt2D_sq hexp_diff), partialX_sq hexp_diff,
    hexp_px] at hmom
  have hpos : 0 < g / 2 * (2 * Real.exp (x₀ 0) * Real.exp (x₀ 0)) := by positivity
  linarith

/-! ### 2. Equilibrium State Variables and Equivalent Balance System -/

/-- Equilibrium state vector `U = (w, hu, hv)^T` formed from free-surface elevation `w = h + B` and
horizontal discharges `hu`, `hv`. -/
def sweEquilibriumState (w hu hv : ℝ) : StateVec := ![w, hu, hv]

theorem sweEquilibriumState_def (w hu hv : ℝ) : sweEquilibriumState w hu hv = ![w, hu, hv] := by rfl
@[simp, grind =] theorem sweEquilibriumState_zero (w hu hv : ℝ) :
    sweEquilibriumState w hu hv 0 = w := by rfl
@[simp, grind =] theorem sweEquilibriumState_one (w hu hv : ℝ) :
    sweEquilibriumState w hu hv 1 = hu := by rfl
@[simp, grind =] theorem sweEquilibriumState_two (w hu hv : ℝ) :
    sweEquilibriumState w hu hv 2 = hv := by rfl

/-- Water depth `h = w - B = U_0 - B` recovered from an equilibrium state `U` and bed `B`. -/
def waterDepth (U : StateVec) (B : ℝ) : ℝ := U 0 - B

theorem waterDepth_def (U : StateVec) : waterDepth U = fun B ↦ U 0 - B := by rfl
@[simp, grind =] theorem waterDepth_apply (U : StateVec) (B : ℝ) :
    waterDepth U B = U 0 - B := by rfl

/-- Horizontal `x`-flux `F(U, B)` of the 2-D Saint-Venant system in equilibrium state variables. -/
noncomputable def sweFluxF (g B : ℝ) (U : StateVec) : StateVec :=
  ![U 1, (U 1) ^ 2 / (U 0 - B) + g / 2 * (U 0 - B) ^ 2, U 1 * U 2 / (U 0 - B)]

theorem sweFluxF_def (g B : ℝ) (U : StateVec) :
    sweFluxF g B U =
      ![U 1, (U 1) ^ 2 / (U 0 - B) + g / 2 * (U 0 - B) ^ 2, U 1 * U 2 / (U 0 - B)] := by rfl
@[simp, grind =] theorem sweFluxF_zero (g B : ℝ) (U : StateVec) : sweFluxF g B U 0 = U 1 := by rfl
@[simp, grind =] theorem sweFluxF_one (g B : ℝ) (U : StateVec) :
    sweFluxF g B U 1 = (U 1) ^ 2 / (U 0 - B) + g / 2 * (U 0 - B) ^ 2 := by rfl
@[simp, grind =] theorem sweFluxF_two (g B : ℝ) (U : StateVec) :
    sweFluxF g B U 2 = U 1 * U 2 / (U 0 - B) := by rfl

/-- Horizontal `y`-flux `G(U, B)` of the 2-D Saint-Venant system in equilibrium state variables. -/
noncomputable def sweFluxG (g B : ℝ) (U : StateVec) : StateVec :=
  ![U 2, U 1 * U 2 / (U 0 - B), (U 2) ^ 2 / (U 0 - B) + g / 2 * (U 0 - B) ^ 2]

theorem sweFluxG_def (g B : ℝ) (U : StateVec) :
    sweFluxG g B U =
      ![U 2, U 1 * U 2 / (U 0 - B), (U 2) ^ 2 / (U 0 - B) + g / 2 * (U 0 - B) ^ 2] := by rfl
@[simp, grind =] theorem sweFluxG_zero (g B : ℝ) (U : StateVec) : sweFluxG g B U 0 = U 2 := by rfl
@[simp, grind =] theorem sweFluxG_one (g B : ℝ) (U : StateVec) :
    sweFluxG g B U 1 = U 1 * U 2 / (U 0 - B) := by rfl
@[simp, grind =] theorem sweFluxG_two (g B : ℝ) (U : StateVec) :
    sweFluxG g B U 2 = (U 2) ^ 2 / (U 0 - B) + g / 2 * (U 0 - B) ^ 2 := by rfl

/-- Geometric bed-slope source vector `S(U, B) = (0, -g (w - B) B_x, -g (w - B) B_y)^T`. -/
noncomputable def sweSource (g : ℝ) (B B_x B_y : ℝ) (U : StateVec) : StateVec :=
  ![0, -g * (U 0 - B) * B_x, -g * (U 0 - B) * B_y]

theorem sweSource_def (g : ℝ) (B B_x B_y : ℝ) (U : StateVec) :
    sweSource g B B_x B_y U = ![0, -g * (U 0 - B) * B_x, -g * (U 0 - B) * B_y] := by rfl
@[simp, grind =] theorem sweSource_zero (g : ℝ) (B B_x B_y : ℝ) (U : StateVec) :
    sweSource g B B_x B_y U 0 = 0 := by rfl
@[simp, grind =] theorem sweSource_one (g : ℝ) (B B_x B_y : ℝ) (U : StateVec) :
    sweSource g B B_x B_y U 1 = -g * (U 0 - B) * B_x := by rfl
@[simp, grind =] theorem sweSource_two (g : ℝ) (B B_x B_y : ℝ) (U : StateVec) :
    sweSource g B B_x B_y U 2 = -g * (U 0 - B) * B_y := by rfl

/-- Directional normal flux `n_0 F(U, B) + n_1 G(U, B)` across an edge with normal `n : Vec2`. -/
noncomputable def sweNormalFlux (g B : ℝ) (n : Vec2) (U : StateVec) : StateVec :=
  n 0 • sweFluxF g B U + n 1 • sweFluxG g B U

theorem sweNormalFlux_def (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweNormalFlux g B n U = n 0 • sweFluxF g B U + n 1 • sweFluxG g B U := by rfl
@[simp, grind =] theorem sweNormalFlux_zero (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweNormalFlux g B n U 0 = n 0 * U 1 + n 1 * U 2 := by rfl
@[simp, grind =] theorem sweNormalFlux_one (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweNormalFlux g B n U 1 =
      n 0 * ((U 1) ^ 2 / (U 0 - B) + g / 2 * (U 0 - B) ^ 2) +
        n 1 * (U 1 * U 2 / (U 0 - B)) := by rfl
@[simp, grind =] theorem sweNormalFlux_two (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweNormalFlux g B n U 2 =
      n 0 * (U 1 * U 2 / (U 0 - B)) +
        n 1 * ((U 2) ^ 2 / (U 0 - B) + g / 2 * (U 0 - B) ^ 2) := by rfl

/-- Hydrostatic evaluation of the horizontal `x`-flux on a lake-at-rest state `(w, 0, 0)^T`. -/
theorem sweFluxF_lakeAtRest (g B w : ℝ) :
    sweFluxF g B ![w, 0, 0] = ![0, g / 2 * (w - B) ^ 2, 0] := by ext i; fin_cases i <;> simp

/-- Hydrostatic evaluation of the horizontal `y`-flux on a lake-at-rest state `(w, 0, 0)^T`. -/
theorem sweFluxG_lakeAtRest (g B w : ℝ) :
    sweFluxG g B ![w, 0, 0] = ![0, 0, g / 2 * (w - B) ^ 2] := by ext i; fin_cases i <;> simp

/-- Reversing the normal direction negates the directional normal flux. -/
@[simp, grind =] theorem sweNormalFlux_neg (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweNormalFlux g B (-n) U = -sweNormalFlux g B n U := by
  ext i; fin_cases i <;> simp [PiLp.neg_apply] <;> ring

/-- Classical 2-D Saint-Venant balance system `U_t + F(U, B)_x + G(U, B)_y = S(U, B)` in
equilibrium variables `U = (w, hu, hv)^T` on strictly wet states (`B < U_0`). -/
def SatisfiesSaintVenantEquilibrium (g : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (U : ℝ → Vec2 → StateVec) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    B x < U t x 0 ∧ HasScalarPartialsAt2D B x ∧
    (∀ i : Fin 3, HasSpaceTimePartialsAt (fun s y ↦ U s y i) t x) ∧
    ∀ i : Fin 3,
      partialT (fun s y ↦ U s y i) t x + partialX (fun y ↦ sweFluxF g (B y) (U t y) i) x +
        partialY (fun y ↦ sweFluxG g (B y) (U t y) i) x =
        sweSource g (B x) (partialX B x) (partialY B x) (U t x) i

theorem satisfiesSaintVenantEquilibrium_def (g : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (U : ℝ → Vec2 → StateVec) :
    SatisfiesSaintVenantEquilibrium g I Ω B U =
      (∀ t ∈ I, ∀ x ∈ Ω, B x < U t x 0 ∧ HasScalarPartialsAt2D B x ∧
        (∀ i : Fin 3, HasSpaceTimePartialsAt (fun s y ↦ U s y i) t x) ∧
        ∀ i : Fin 3,
          partialT (fun s y ↦ U s y i) t x + partialX (fun y ↦ sweFluxF g (B y) (U t y) i) x +
            partialY (fun y ↦ sweFluxG g (B y) (U t y) i) x =
            sweSource g (B x) (partialX B x) (partialY B x) (U t x) i) := by rfl

theorem satisfiesSaintVenantEquilibrium_iff (g : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (U : ℝ → Vec2 → StateVec) :
    SatisfiesSaintVenantEquilibrium g I Ω B U ↔
      ∀ t ∈ I, ∀ x ∈ Ω, B x < U t x 0 ∧ HasScalarPartialsAt2D B x ∧
        (∀ i : Fin 3, HasSpaceTimePartialsAt (fun s y ↦ U s y i) t x) ∧
        ∀ i : Fin 3,
          partialT (fun s y ↦ U s y i) t x + partialX (fun y ↦ sweFluxF g (B y) (U t y) i) x +
            partialY (fun y ↦ sweFluxG g (B y) (U t y) i) x =
            sweSource g (B x) (partialX B x) (partialY B x) (U t x) i := by exact Iff.rfl

private lemma eventually_ne_zero_of_diffAt {f : ℝ → ℝ} {s₀ : ℝ}
    (hf : DifferentiableAt ℝ f s₀) (h0 : 0 < f s₀) : ∀ᶠ s in 𝓝 s₀, f s ≠ 0 := by
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h0)] with s hs using hs.ne'

private lemma diffAt_of_mul_pos {f q : ℝ → ℝ} {s₀ : ℝ}
    (hprod : DifferentiableAt ℝ (fun s ↦ f s * q s) s₀)
    (hf : DifferentiableAt ℝ f s₀) (h0 : 0 < f s₀) : DifferentiableAt ℝ q s₀ :=
  (hprod.fun_div hf h0.ne').congr_of_eventuallyEq
    ((eventually_ne_zero_of_diffAt hf h0).mono fun s hs ↦ (mul_div_cancel_left₀ (q s) hs).symm)

private lemma partialX_sq_div {f q : Vec2 → ℝ} {x : Vec2} (g : ℝ)
    (hne : ∀ᶠ s in 𝓝 (0 : ℝ), f (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0) :
    partialX (fun y ↦ (f y * q y) ^ 2 / f y + g / 2 * (f y) ^ 2) x =
      partialX (fun y ↦ f y * (q y) ^ 2 + g / 2 * (f y) ^ 2) x :=
  Filter.EventuallyEq.deriv_eq (hne.mono fun _ hs ↦ by field_simp [hs])

private lemma partialY_sq_div {f q : Vec2 → ℝ} {x : Vec2} (g : ℝ)
    (hne : ∀ᶠ s in 𝓝 (0 : ℝ), f (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0) :
    partialY (fun y ↦ (f y * q y) ^ 2 / f y + g / 2 * (f y) ^ 2) x =
      partialY (fun y ↦ f y * (q y) ^ 2 + g / 2 * (f y) ^ 2) x :=
  Filter.EventuallyEq.deriv_eq (hne.mono fun _ hs ↦ by field_simp [hs])

private lemma partialX_mul_div {f q₁ q₂ : Vec2 → ℝ} {x : Vec2}
    (hne : ∀ᶠ s in 𝓝 (0 : ℝ), f (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0) :
    partialX (fun y ↦ f y * q₁ y * (f y * q₂ y) / f y) x =
      partialX (fun y ↦ f y * q₁ y * q₂ y) x :=
  Filter.EventuallyEq.deriv_eq (hne.mono fun _ hs ↦ by field_simp [hs])

private lemma partialY_mul_div {f q₁ q₂ : Vec2 → ℝ} {x : Vec2}
    (hne : ∀ᶠ s in 𝓝 (0 : ℝ), f (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0) :
    partialY (fun y ↦ f y * q₁ y * (f y * q₂ y) / f y) x =
      partialY (fun y ↦ f y * q₁ y * q₂ y) x :=
  Filter.EventuallyEq.deriv_eq (hne.mono fun _ hs ↦ by field_simp [hs])

/-- Exact equivalence between the conservative Saint-Venant system in `(h, u, v)` and the
equilibrium balance system in `U = (h + B, h u, h v)^T` on strictly wet states (`0 < h`). -/
theorem satisfiesSaintVenantConservative_iff_equilibrium (g : ℝ) (I : Set ℝ) (Ω : Set Vec2)
    (B : Vec2 → ℝ) (h u v : ℝ → Vec2 → ℝ) (hh : ∀ t ∈ I, ∀ x ∈ Ω, 0 < h t x) :
    SatisfiesSaintVenantConservative g I Ω B h u v ↔
      SatisfiesSaintVenantEquilibrium g I Ω B
        (fun t x ↦ ![h t x + B x, h t x * u t x, h t x * v t x]) := by
  have hsub : ∀ t y, h t y + B y - B y = h t y := fun t y ↦ add_sub_cancel_right (h t y) (B y)
  constructor
  · intro hcons t ht x hx
    obtain ⟨hBx, hh_reg, hu_reg, hv_reg, hmass, hmomX, hmomY⟩ := hcons t ht x hx
    have hpos : 0 < h t x := hh t ht x hx
    have hne_x := eventually_ne_zero_of_diffAt hh_reg.2.1 (by simpa using hpos)
    have hne_y := eventually_ne_zero_of_diffAt hh_reg.2.2 (by simpa using hpos)
    refine ⟨by simp [hpos], hBx, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact ⟨hh_reg.1.add_const (B x), hasScalarPartialsAt2D_add hh_reg.2 hBx⟩
      · exact ⟨hh_reg.1.mul hu_reg.1, hasScalarPartialsAt2D_mul hh_reg.2 hu_reg.2⟩
      · exact ⟨hh_reg.1.mul hv_reg.1, hasScalarPartialsAt2D_mul hh_reg.2 hv_reg.2⟩
    · fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
          Matrix.tail_cons, Matrix.head_cons, sweFluxF_zero, sweFluxF_one, sweFluxF_two,
          sweFluxG_zero, sweFluxG_one, sweFluxG_two, sweSource_zero, sweSource_one,
          sweSource_two, hsub]
      · rwa [partialT_add hh_reg.1 (differentiableAt_const (B x)), partialT_timeIndep, add_zero]
      · rwa [partialX_sq_div g hne_x, partialY_mul_div hne_y]
      · rwa [partialX_mul_div hne_x, partialY_sq_div g hne_y]
  · intro heq t ht x hx
    obtain ⟨_, hBx, hU_reg, hU_pde⟩ := heq t ht x hx
    have hpos : 0 < h t x := hh t ht x hx
    have hU0 := hU_reg 0; have hU1 := hU_reg 1; have hU2 := hU_reg 2
    simp only [Matrix.cons_val_zero] at hU0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hU1
    simp only [Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
      Matrix.head_cons] at hU2
    have hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t := by simpa using hU0.1.sub_const (B x)
    have hh_sp : HasScalarPartialsAt2D (h t) x := by simpa using hasScalarPartialsAt2D_sub hU0.2 hBx
    have hne_x := eventually_ne_zero_of_diffAt hh_sp.1 (by simpa using hpos)
    have hne_y := eventually_ne_zero_of_diffAt hh_sp.2 (by simpa using hpos)
    have hu_reg : HasSpaceTimePartialsAt u t x :=
      ⟨diffAt_of_mul_pos hU1.1 hh_t hpos,
        diffAt_of_mul_pos hU1.2.1 hh_sp.1 (by simpa using hpos),
        diffAt_of_mul_pos hU1.2.2 hh_sp.2 (by simpa using hpos)⟩
    have hv_reg : HasSpaceTimePartialsAt v t x :=
      ⟨diffAt_of_mul_pos hU2.1 hh_t hpos,
        diffAt_of_mul_pos hU2.2.1 hh_sp.1 (by simpa using hpos),
        diffAt_of_mul_pos hU2.2.2 hh_sp.2 (by simpa using hpos)⟩
    have hp0 := hU_pde 0; have hp1 := hU_pde 1; have hp2 := hU_pde 2
    simp only [Matrix.cons_val_zero, sweFluxF_zero, sweFluxG_zero, sweSource_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.tail_cons, Matrix.head_cons] at hp0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sweFluxF_one, sweFluxG_one,
      sweSource_one, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
      Matrix.head_cons, hsub] at hp1
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, sweFluxF_two,
      sweFluxG_two, sweSource_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
      Matrix.head_cons, hsub] at hp2
    refine ⟨hBx, ⟨hh_t, hh_sp⟩, hu_reg, hv_reg, ?_, ?_, ?_⟩
    · rwa [partialT_add hh_t (differentiableAt_const (B x)), partialT_timeIndep, add_zero] at hp0
    · rwa [partialX_sq_div g hne_x, partialY_mul_div hne_y] at hp1
    · rwa [partialX_mul_div hne_x, partialY_sq_div g hne_y] at hp2

/-! ### 3. Directional Flux Jacobian and Hyperbolic Eigenstructure -/

/-- Directional flux Jacobian matrix `J = n_0 (∂F / ∂U) + n_1 (∂G / ∂U)` of `sweNormalFlux g B n`
evaluated on a wet equilibrium state `U = (w, hu, hv)^T`. -/
noncomputable def sweDirectionalJacobian (g B : ℝ) (n : Vec2) (U : StateVec) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let h := U 0 - B
  let u := U 1 / h
  let v := U 2 / h
  Matrix.of ![![0, n 0, n 1],
    ![n 0 * (g * h - u ^ 2) - n 1 * u * v, 2 * n 0 * u + n 1 * v, n 1 * u],
    ![-n 0 * u * v + n 1 * (g * h - v ^ 2), n 0 * v, n 0 * u + 2 * n 1 * v]]

theorem sweDirectionalJacobian_def (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweDirectionalJacobian g B n U =
      let h := U 0 - B; let u := U 1 / h; let v := U 2 / h
      Matrix.of ![![0, n 0, n 1],
        ![n 0 * (g * h - u ^ 2) - n 1 * u * v, 2 * n 0 * u + n 1 * v, n 1 * u],
        ![-n 0 * u * v + n 1 * (g * h - v ^ 2), n 0 * v, n 0 * u + 2 * n 1 * v]] := by rfl

/-- Exact Fréchet derivative identification: on the wet domain `B < U_0`, the Fréchet derivative
of `U' ↦ sweNormalFlux g B n U'` at `U` is the linear map represented by
`sweDirectionalJacobian g B n U`. -/
theorem hasFDerivAt_sweNormalFlux {g B : ℝ} (n : Vec2) {U : StateVec} (hU : B < U 0) :
    HasFDerivAt (sweNormalFlux g B n)
      (Matrix.toLin' (sweDirectionalJacobian g B n U)).toContinuousLinearMap U := by
  have hh_ne : U 0 - B ≠ 0 := sub_ne_zero_of_ne hU.ne'
  let p0 : StateVec →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : StateVec →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p2 : StateVec →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hd0 : HasFDerivAt (fun U' : StateVec ↦ U' 0) p0 U := p0.hasFDerivAt
  have hd1 : HasFDerivAt (fun U' : StateVec ↦ U' 1) p1 U := p1.hasFDerivAt
  have hd2 : HasFDerivAt (fun U' : StateVec ↦ U' 2) p2 U := p2.hasFDerivAt
  have hdh : HasFDerivAt (fun U' : StateVec ↦ U' 0 - B) p0 U := by simpa using hd0.sub_const B
  have hdinv : HasFDerivAt (fun U' : StateVec ↦ (U' 0 - B)⁻¹)
      ((-((U 0 - B) ^ 2)⁻¹) • p0) U := (hasDerivAt_inv hh_ne).comp_hasFDerivAt U hdh
  have hq0 : HasFDerivAt (fun U' : StateVec ↦ (U' 0 - B) ^ 2)
      ((U 0 - B) • p0 + (U 0 - B) • p0) U := by simpa only [sq] using hdh.fun_mul hdh
  have hq1 : HasFDerivAt (fun U' : StateVec ↦ (U' 1) ^ 2) (U 1 • p1 + U 1 • p1) U := by
    simpa only [sq] using hd1.fun_mul hd1
  have hq2 : HasFDerivAt (fun U' : StateVec ↦ (U' 2) ^ 2) (U 2 • p2 + U 2 • p2) U := by
    simpa only [sq] using hd2.fun_mul hd2
  have hq12 : HasFDerivAt (fun U' : StateVec ↦ U' 1 * U' 2) (U 1 • p2 + U 2 • p1) U :=
    hd1.fun_mul hd2
  have hdiv11 : HasFDerivAt (fun U' : StateVec ↦ (U' 1) ^ 2 / (U' 0 - B))
      ((U 1) ^ 2 • ((-((U 0 - B) ^ 2)⁻¹) • p0) + (U 0 - B)⁻¹ • (U 1 • p1 + U 1 • p1)) U := by
    simpa only [div_eq_mul_inv] using hq1.fun_mul hdinv
  have hdiv12 : HasFDerivAt (fun U' : StateVec ↦ U' 1 * U' 2 / (U' 0 - B))
      ((U 1 * U 2) • ((-((U 0 - B) ^ 2)⁻¹) • p0) + (U 0 - B)⁻¹ • (U 1 • p2 + U 2 • p1)) U := by
    simpa only [div_eq_mul_inv] using hq12.fun_mul hdinv
  have hdiv22 : HasFDerivAt (fun U' : StateVec ↦ (U' 2) ^ 2 / (U' 0 - B))
      ((U 2) ^ 2 • ((-((U 0 - B) ^ 2)⁻¹) • p0) + (U 0 - B)⁻¹ • (U 2 • p2 + U 2 • p2)) U := by
    simpa only [div_eq_mul_inv] using hq2.fun_mul hdinv
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · refine ((hd1.const_mul (n 0)).add (hd2.const_mul (n 1))).congr_fderiv ?_
    ext w; simp [p1, p2, sweDirectionalJacobian, dotProduct, Fin.sum_univ_three]
  · refine ((((hdiv11.add (hq0.const_mul (g / 2))).const_mul (n 0)).add
      (hdiv12.const_mul (n 1)))).congr_fderiv ?_
    ext w; simp [p0, p1, p2, sweDirectionalJacobian, dotProduct, Fin.sum_univ_three]
    field_simp [hh_ne]; ring
  · refine (((hdiv12.const_mul (n 0)).add
      ((hdiv22.add (hq0.const_mul (g / 2))).const_mul (n 1)))).congr_fderiv ?_
    ext w; simp [p0, p1, p2, sweDirectionalJacobian, dotProduct, Fin.sum_univ_three]
    field_simp [hh_ne]; ring

/-- Slowest directional acoustic gravity-wave speed `(n_0 u + n_1 v) - √(g h)`. -/
noncomputable def sweNormalSpeedMinus (g : ℝ) (n : Vec2) (h u v : ℝ) : ℝ :=
  (n 0 * u + n 1 * v) - Real.sqrt (g * h)

theorem sweNormalSpeedMinus_def (g : ℝ) (n : Vec2) (h u v : ℝ) :
    sweNormalSpeedMinus g n h u v = (n 0 * u + n 1 * v) - Real.sqrt (g * h) := by rfl

/-- Fastest directional acoustic gravity-wave speed `(n_0 u + n_1 v) + √(g h)`. -/
noncomputable def sweNormalSpeedPlus (g : ℝ) (n : Vec2) (h u v : ℝ) : ℝ :=
  (n 0 * u + n 1 * v) + Real.sqrt (g * h)

theorem sweNormalSpeedPlus_def (g : ℝ) (n : Vec2) (h u v : ℝ) :
    sweNormalSpeedPlus g n h u v = (n 0 * u + n 1 * v) + Real.sqrt (g * h) := by rfl

/-- Normal-reversal symmetry mapping `sweNormalSpeedMinus` at `-n` to `-sweNormalSpeedPlus`. -/
@[simp, grind =] theorem sweNormalSpeedMinus_neg (g : ℝ) (n : Vec2) (h u v : ℝ) :
    sweNormalSpeedMinus g (-n) h u v = -sweNormalSpeedPlus g n h u v := by
  simp only [sweNormalSpeedMinus, sweNormalSpeedPlus, PiLp.neg_apply]; ring

/-- Normal-reversal symmetry mapping `sweNormalSpeedPlus` at `-n` to `-sweNormalSpeedMinus`. -/
@[simp, grind =] theorem sweNormalSpeedPlus_neg (g : ℝ) (n : Vec2) (h u v : ℝ) :
    sweNormalSpeedPlus g (-n) h u v = -sweNormalSpeedMinus g n h u v := by
  simp only [sweNormalSpeedMinus, sweNormalSpeedPlus, PiLp.neg_apply]; ring

/-- Strict separation of the three directional wave speeds `λ_- < u_n < λ_+` on strictly wet states
with positive gravity (`0 < g`, `0 < h`). -/
theorem sweNormalSpeedMinus_lt_and_lt_sweNormalSpeedPlus {g : ℝ} (n : Vec2) {h u v : ℝ}
    (hg : 0 < g) (hh : 0 < h) :
    sweNormalSpeedMinus g n h u v < n 0 * u + n 1 * v ∧
      n 0 * u + n 1 * v < sweNormalSpeedPlus g n h u v := by
  have hc : 0 < Real.sqrt (g * h) := Real.sqrt_pos.mpr (mul_pos hg hh)
  exact ⟨sub_lt_self _ hc, lt_add_of_pos_right _ hc⟩

/-- Right eigenvector `(1, u - c n_0, v - c n_1)^T` of `sweDirectionalJacobian` associated with
the acoustic speed `λ_- = u_n - √(g h)`. -/
noncomputable def sweRightEigenvectorMinus (g B : ℝ) (n : Vec2) (U : StateVec) : StateVec :=
  ![1, U 1 / (U 0 - B) - Real.sqrt (g * (U 0 - B)) * n 0,
    U 2 / (U 0 - B) - Real.sqrt (g * (U 0 - B)) * n 1]

theorem sweRightEigenvectorMinus_def (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweRightEigenvectorMinus g B n U =
      ![1, U 1 / (U 0 - B) - Real.sqrt (g * (U 0 - B)) * n 0,
        U 2 / (U 0 - B) - Real.sqrt (g * (U 0 - B)) * n 1] := by rfl
@[simp, grind =] theorem sweRightEigenvectorMinus_zero (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweRightEigenvectorMinus g B n U 0 = 1 := by rfl
@[simp, grind =] theorem sweRightEigenvectorMinus_one (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweRightEigenvectorMinus g B n U 1 =
      U 1 / (U 0 - B) - Real.sqrt (g * (U 0 - B)) * n 0 := by rfl
@[simp, grind =] theorem sweRightEigenvectorMinus_two (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweRightEigenvectorMinus g B n U 2 =
      U 2 / (U 0 - B) - Real.sqrt (g * (U 0 - B)) * n 1 := by rfl

/-- Right shear eigenvector `(0, -n_1, n_0)^T` of `sweDirectionalJacobian` associated with the
advective normal velocity `u_n = n_0 u + n_1 v`. -/
def sweRightEigenvectorShear (n : Vec2) : StateVec := ![0, -n 1, n 0]

theorem sweRightEigenvectorShear_def (n : Vec2) :
    sweRightEigenvectorShear n = ![0, -n 1, n 0] := by rfl
@[simp, grind =] theorem sweRightEigenvectorShear_zero (n : Vec2) :
    sweRightEigenvectorShear n 0 = 0 := by rfl
@[simp, grind =] theorem sweRightEigenvectorShear_one (n : Vec2) :
    sweRightEigenvectorShear n 1 = -n 1 := by rfl
@[simp, grind =] theorem sweRightEigenvectorShear_two (n : Vec2) :
    sweRightEigenvectorShear n 2 = n 0 := by rfl

/-- Right eigenvector `(1, u + c n_0, v + c n_1)^T` of `sweDirectionalJacobian` associated with
the acoustic speed `λ_+ = u_n + √(g h)`. -/
noncomputable def sweRightEigenvectorPlus (g B : ℝ) (n : Vec2) (U : StateVec) : StateVec :=
  ![1, U 1 / (U 0 - B) + Real.sqrt (g * (U 0 - B)) * n 0,
    U 2 / (U 0 - B) + Real.sqrt (g * (U 0 - B)) * n 1]

theorem sweRightEigenvectorPlus_def (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweRightEigenvectorPlus g B n U =
      ![1, U 1 / (U 0 - B) + Real.sqrt (g * (U 0 - B)) * n 0,
        U 2 / (U 0 - B) + Real.sqrt (g * (U 0 - B)) * n 1] := by rfl
@[simp, grind =] theorem sweRightEigenvectorPlus_zero (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweRightEigenvectorPlus g B n U 0 = 1 := by rfl
@[simp, grind =] theorem sweRightEigenvectorPlus_one (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweRightEigenvectorPlus g B n U 1 =
      U 1 / (U 0 - B) + Real.sqrt (g * (U 0 - B)) * n 0 := by rfl
@[simp, grind =] theorem sweRightEigenvectorPlus_two (g B : ℝ) (n : Vec2) (U : StateVec) :
    sweRightEigenvectorPlus g B n U 2 =
      U 2 / (U 0 - B) + Real.sqrt (g * (U 0 - B)) * n 1 := by rfl

private lemma unit_normal_coord_sq {n : Vec2} (hn : ‖n‖ = 1) : (n 0) ^ 2 + (n 1) ^ 2 = 1 := by
  have h := norm_sq_eq_coord_sum n; rw [hn, one_pow] at h; exact h.symm

/-- Exact right-eigenvector equation for the slowest acoustic wave speed `sweNormalSpeedMinus`. -/
theorem mulVec_sweRightEigenvectorMinus {g B : ℝ} {n : Vec2} {U : StateVec}
    (hg : 0 < g) (hU : B < U 0) (hn : ‖n‖ = 1) :
    (sweDirectionalJacobian g B n U).mulVec (sweRightEigenvectorMinus g B n U) =
      sweNormalSpeedMinus g n (U 0 - B) (U 1 / (U 0 - B)) (U 2 / (U 0 - B)) •
        sweRightEigenvectorMinus g B n U := by
  have hc2 : Real.sqrt (g * (U 0 - B)) ^ 2 = g * (U 0 - B) :=
    Real.sq_sqrt (mul_nonneg hg.le (sub_pos.mpr hU).le)
  have hn2 : (n 0) ^ 2 + (n 1) ^ 2 = 1 := unit_normal_coord_sq hn
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sweDirectionalJacobian,
      sweRightEigenvectorMinus, sweNormalSpeedMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply,
      smul_eq_mul]
  · linear_combination -Real.sqrt (g * (U 0 - B)) * hn2
  · linear_combination -n 0 * hc2 - (U 1 / (U 0 - B)) * Real.sqrt (g * (U 0 - B)) * hn2
  · linear_combination -n 1 * hc2 - (U 2 / (U 0 - B)) * Real.sqrt (g * (U 0 - B)) * hn2

/-- Exact right-eigenvector equation for the shear wave speed `n_0 u + n_1 v`. -/
theorem mulVec_sweRightEigenvectorShear (g B : ℝ) (n : Vec2) (U : StateVec) :
    (sweDirectionalJacobian g B n U).mulVec (sweRightEigenvectorShear n) =
      (n 0 * (U 1 / (U 0 - B)) + n 1 * (U 2 / (U 0 - B))) • sweRightEigenvectorShear n := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sweDirectionalJacobian,
      sweRightEigenvectorShear, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Exact right-eigenvector equation for the fastest acoustic wave speed `sweNormalSpeedPlus`. -/
theorem mulVec_sweRightEigenvectorPlus {g B : ℝ} {n : Vec2} {U : StateVec}
    (hg : 0 < g) (hU : B < U 0) (hn : ‖n‖ = 1) :
    (sweDirectionalJacobian g B n U).mulVec (sweRightEigenvectorPlus g B n U) =
      sweNormalSpeedPlus g n (U 0 - B) (U 1 / (U 0 - B)) (U 2 / (U 0 - B)) •
        sweRightEigenvectorPlus g B n U := by
  have hc2 : Real.sqrt (g * (U 0 - B)) ^ 2 = g * (U 0 - B) :=
    Real.sq_sqrt (mul_nonneg hg.le (sub_pos.mpr hU).le)
  have hn2 : (n 0) ^ 2 + (n 1) ^ 2 = 1 := unit_normal_coord_sq hn
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sweDirectionalJacobian,
      sweRightEigenvectorPlus, sweNormalSpeedPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply,
      smul_eq_mul]
  · linear_combination Real.sqrt (g * (U 0 - B)) * hn2
  · linear_combination -n 0 * hc2 + (U 1 / (U 0 - B)) * Real.sqrt (g * (U 0 - B)) * hn2
  · linear_combination -n 1 * hc2 + (U 2 / (U 0 - B)) * Real.sqrt (g * (U 0 - B)) * hn2

/-- Linear independence of the three right eigenvectors `[v_-, v_0, v_+]` on strictly wet states
with `0 < g` and unit normal `‖n‖ = 1`, witnessing real diagonalizability (hyperbolicity) of the
2-D Saint-Venant system. -/
theorem linearIndependent_sweRightEigenvectors {g B : ℝ} {n : Vec2} {U : StateVec}
    (hg : 0 < g) (hU : B < U 0) (hn : ‖n‖ = 1) :
    LinearIndependent ℝ ![sweRightEigenvectorMinus g B n U, sweRightEigenvectorShear n,
      sweRightEigenvectorPlus g B n U] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hc : 0 < Real.sqrt (g * (U 0 - B)) := Real.sqrt_pos.mpr (mul_pos hg (sub_pos.mpr hU))
  have hn2 : (n 0) ^ 2 + (n 1) ^ 2 = 1 := unit_normal_coord_sq hn
  have h0 : (∑ i : Fin 3, a i • ![sweRightEigenvectorMinus g B n U, sweRightEigenvectorShear n,
      sweRightEigenvectorPlus g B n U] i) 0 = 0 := by rw [ha]; rfl
  have h1 : (∑ i : Fin 3, a i • ![sweRightEigenvectorMinus g B n U, sweRightEigenvectorShear n,
      sweRightEigenvectorPlus g B n U] i) 1 = 0 := by rw [ha]; rfl
  have h2 : (∑ i : Fin 3, a i • ![sweRightEigenvectorMinus g B n U, sweRightEigenvectorShear n,
      sweRightEigenvectorPlus g B n U] i) 2 = 0 := by rw [ha]; rfl
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, sweRightEigenvectorMinus_zero, sweRightEigenvectorMinus_one,
    sweRightEigenvectorMinus_two, sweRightEigenvectorShear_zero, sweRightEigenvectorShear_one,
    sweRightEigenvectorShear_two, sweRightEigenvectorPlus_zero, sweRightEigenvectorPlus_one,
    sweRightEigenvectorPlus_two] at h0 h1 h2
  have ha1 : a 1 = 0 := by
    have hcomb : a 1 * ((n 0) ^ 2 + (n 1) ^ 2) = 0 := by
      linear_combination (n 1 * (U 1 / (U 0 - B)) - n 0 * (U 2 / (U 0 - B))) * h0 -
        n 1 * h1 + n 0 * h2
    rwa [hn2, mul_one] at hcomb
  have ha2_sub : Real.sqrt (g * (U 0 - B)) * (a 2 - a 0) = 0 := by
    rw [ha1] at h1 h2
    have hcomb : Real.sqrt (g * (U 0 - B)) * ((n 0) ^ 2 + (n 1) ^ 2) * (a 2 - a 0) = 0 := by
      linear_combination -(n 0 * (U 1 / (U 0 - B)) + n 1 * (U 2 / (U 0 - B))) * h0 +
        n 0 * h1 + n 1 * h2
    rwa [hn2, mul_one] at hcomb
  have hdiff : a 2 - a 0 = 0 := (mul_eq_zero.mp ha2_sub).resolve_left hc.ne'
  intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- Characteristic polynomial factorization of `sweDirectionalJacobian g B n U` into three linear
factors `(X - C λ_-) (X - C u_n) (X - C λ_+)` for `0 < g`, `B < U_0`, and unit normal `‖n‖ = 1`. -/
theorem charpoly_sweDirectionalJacobian {g B : ℝ} {n : Vec2} {U : StateVec}
    (hg : 0 < g) (hU : B < U 0) (hn : ‖n‖ = 1) :
    (sweDirectionalJacobian g B n U).charpoly =
      (Polynomial.X - Polynomial.C
        (sweNormalSpeedMinus g n (U 0 - B) (U 1 / (U 0 - B)) (U 2 / (U 0 - B)))) *
      (Polynomial.X - Polynomial.C (n 0 * (U 1 / (U 0 - B)) + n 1 * (U 2 / (U 0 - B)))) *
      (Polynomial.X - Polynomial.C
        (sweNormalSpeedPlus g n (U 0 - B) (U 1 / (U 0 - B)) (U 2 / (U 0 - B)))) := by
  have hc2 : Real.sqrt (g * (U 0 - B)) ^ 2 = g * (U 0 - B) :=
    Real.sq_sqrt (mul_nonneg hg.le (sub_pos.mpr hU).le)
  have hn2 : (n 0) ^ 2 + (n 1) ^ 2 = 1 := unit_normal_coord_sq hn
  have hC_rel : (Polynomial.C (n 0) ^ 2 + Polynomial.C (n 1) ^ 2) *
      Polynomial.C g * (Polynomial.C (U 0) - Polynomial.C B) =
      Polynomial.C (Real.sqrt (g * (U 0 - B))) ^ 2 := by
    rw [← map_sub, ← map_pow, ← map_pow, ← map_add, hn2, map_one, one_mul, ← map_mul,
      ← map_pow, hc2]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, sweDirectionalJacobian, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, ↓reduceIte, Fin.isValue, one_ne_zero,
    zero_ne_one, Fin.reduceEq, sweNormalSpeedMinus, sweNormalSpeedPlus, map_zero, sub_zero,
    zero_sub, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  linear_combination -(Polynomial.X -
      (Polynomial.C (n 0) * Polynomial.C (U 1 / (U 0 - B)) +
        Polynomial.C (n 1) * Polynomial.C (U 2 / (U 0 - B)))) * hC_rel

/-- Exact eigenvalue characterization of `sweDirectionalJacobian g B n U`: for `0 < g`, `B < U_0`,
and unit normal `‖n‖ = 1`, the eigenvalues of `Matrix.toLin' (sweDirectionalJacobian g B n U)` are
precisely `λ_-`, `u_n = n_0 u + n_1 v`, and `λ_+`. -/
theorem hasEigenvalue_sweDirectionalJacobian_iff {g B : ℝ} {n : Vec2} {U : StateVec}
    (hg : 0 < g) (hU : B < U 0) (hn : ‖n‖ = 1) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (sweDirectionalJacobian g B n U)) μ ↔
      μ = sweNormalSpeedMinus g n (U 0 - B) (U 1 / (U 0 - B)) (U 2 / (U 0 - B)) ∨
      μ = n 0 * (U 1 / (U 0 - B)) + n 1 * (U 2 / (U 0 - B)) ∨
      μ = sweNormalSpeedPlus g n (U 0 - B) (U 1 / (U 0 - B)) (U 2 / (U 0 - B)) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_sweDirectionalJacobian hg hU hn, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero]
  tauto

end Papers.arxiv_2011_06143
