module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Corless, "Inverse Cubic
   Iteration", arXiv:2007.06571v1, https://arxiv.org/abs/2007.06571v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NonlinearEquations.CubicHermite
public import PaperLib.NumericalAnalysis.NonlinearEquations.TwoStepRecurrence
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse Cubic Iteration: Derivation and Algebraic Structure

Formalization of Sections 1--3 of Robert M. Corless, *"Inverse Cubic Iteration"*
(`arXiv:2007.06571v1`), covering two-point direct and inverse cubic Hermite interpolation,
Rolle's theorem obstruction at equal values, the numerically stable Newton--secant averaging
formulation of Inverse Cubic Iteration (ICI), Footnote 1's incremental update form, single-guess
cached evaluation iteration, and Newton's classical cubic rootfinding benchmark.

## Main declarations

- **Rolle obstruction and inverse cubic Hermite interpolant (Section 2)**:
  `rolle_horizontal_tangent_of_eq`, `ne_of_deriv_ne_zero_on_Ioo`,
  `invCubicHermitePoly`, `invCubicHermitePoly_def`, `invCubicHermitePoly_formula`,
  `eval_invCubicHermitePoly_left`, `eval_invCubicHermitePoly_right`,
  `eval_derivative_invCubicHermitePoly_left`, `eval_derivative_invCubicHermitePoly_right`,
  `mul_eval_derivative_invCubicHermitePoly_left`, `mul_eval_derivative_invCubicHermitePoly_right`,
  `invCubicHermitePoly_eq_hermiteInterpolant`, `invCubicHermiteZero`, `invCubicHermiteZero_def`,
  `eval_zero_invCubicHermitePoly_eq` (in `Papers.arxiv_2007_06571`).
- **Inverse Cubic Iteration and Newton--secant averaging (Section 3 & Footnote 1)**:
  `iciWeightLeft`, `iciWeightRight`, `iciWeightSecant`, `iciWeightLeft_add_right_add_secant`,
  `iciWeightLeft_nonneg`, `iciWeightRight_nonneg`, `iciWeightSecant_pos_of_mul_neg`,
  `iciWeights_pos_of_bracket`, `iciStep`, `iciStep_def`, `iciStep_eq_explicit`,
  `iciStep_eq_eval_zero_invCubicHermitePoly`, `iciStep_eq_invCubicHermiteZero`,
  `iciStep_eq_footnote_incremental`, `iciStep_fixes_root_left`, `iciStep_fixes_root_right`,
  `iciStep_const_mul`, `iciStep_exact_on_affine`.
- **Single-guess ICI orbit, cached evaluation loop, and cubic benchmark (Section 3)**:
  `iciPairOrbit`, `iciOrbit`, `iciOrbit_def`, `iciCachedStep`, `iciCachedStep_def`,
  `iciStep_eq_iciCachedStep`, `iciCachedAdvance`, `iciCachedAdvance_def`,
  `iciCachedIter`, `iciCachedIter_eq_iciOrbit`, `newtonCubicPoly`, `newtonCubicDeriv`,
  `existsUnique_newtonCubic_real_root`, `iciOrbit_newtonCubic_one`, `iciOrbit_newtonCubic_two`,
  `iciOrbit_newtonCubic_three`, `iciOrbit_newtonCubic_seven_accuracy`,
  `iciOrbit_newtonCubic_seven_residual`, `iciOrbit_newtonCubic_eight_accuracy`,
  `iciOrbit_newtonCubic_eight_residual`.

## Source correspondence

- `InverseCubicIteration.tex`, Section 1 (Introduction),
  Section 2 (Derivation of the Formula), and Section 3 (A numerically more stable expression).

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial
open NumericalAnalysis.NonlinearEquations

namespace Papers.arxiv_2007_06571

/-! ### 1. Rolle Obstruction and Inverse Two-Point Cubic Hermite Interpolant (Section 2) -/

/-- Rolle's theorem horizontal-tangent obstruction: if `f : ℝ → ℝ` is continuous on `[a, b]`
(`a < b`), differentiable on `(a, b)`, and `f a = f b`, then `deriv f c = 0` at some interior
point `c ∈ Set.Ioo a b`, precluding local invertibility across the interval. -/
theorem rolle_horizontal_tangent_of_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b)) (hfd : DifferentiableOn ℝ f (Set.Ioo a b))
    (hfab : f a = f b) : ∃ c ∈ Set.Ioo a b, deriv f c = 0 :=
  exists_hasDerivAt_eq_zero hab hfc hfab
    (fun x hx ↦ ((hfd x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasFDerivAt.hasDerivAt)

/-- Contrapositive of Rolle's theorem: if `deriv f c ≠ 0` throughout `(a, b)`, then `f a ≠ f b`
so the inverse interpolation denominator `f b - f a` is nonzero. -/
theorem ne_of_deriv_ne_zero_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b)) (hfd : DifferentiableOn ℝ f (Set.Ioo a b))
    (hderiv : ∀ c ∈ Set.Ioo a b, deriv f c ≠ 0) : f a ≠ f b := by
  intro hfab
  obtain ⟨c, hc, hderiv_c⟩ := rolle_horizontal_tangent_of_eq hab hfc hfd hfab
  exact hderiv c hc hderiv_c

section InverseHermite

variable {K : Type*} [Field K]

/-- Two-point inverse cubic Hermite polynomial interpolating `(fa, a)` with slope `f'a⁻¹`
and `(fb, b)` with slope `f'b⁻¹`, constructed on `cubicHermitePoly`. -/
noncomputable def invCubicHermitePoly (a b fa fb f'a f'b : K) : K[X] :=
  cubicHermitePoly fa fb a b f'a⁻¹ f'b⁻¹

/-- Definitional unfolding of `invCubicHermitePoly`. -/
theorem invCubicHermitePoly_def (a b fa fb f'a f'b : K) :
    invCubicHermitePoly a b fa fb f'a f'b =
      cubicHermitePoly fa fb a b f'a⁻¹ f'b⁻¹ :=
  rfl

/-- Explicit dimensionless-coordinate representation `s = (X - fa) / (fb - fa)` of
`invCubicHermitePoly`. -/
theorem invCubicHermitePoly_formula (a b fa fb f'a f'b : K) :
    invCubicHermitePoly a b fa fb f'a f'b =
      let Δ := fb - fa
      let s := C Δ⁻¹ * (X - C fa)
      ((1 + 2 * s) * C a + s * C (Δ / f'a)) * (1 - s) ^ 2 +
        ((3 - 2 * s) * C b - (1 - s) * C (Δ / f'b)) * s ^ 2 := by
  rw [invCubicHermitePoly_def, cubicHermitePoly_def]
  dsimp only
  simp only [div_eq_mul_inv, map_mul]
  ring

/-- Evaluation of `invCubicHermitePoly` at `fa`. -/
@[simp]
theorem eval_invCubicHermitePoly_left (a b fa fb f'a f'b : K) :
    (invCubicHermitePoly a b fa fb f'a f'b).eval fa = a :=
  eval_cubicHermitePoly_left fa fb a b f'a⁻¹ f'b⁻¹

/-- Evaluation of `invCubicHermitePoly` at `fb` when `fa ≠ fb`. -/
@[simp]
theorem eval_invCubicHermitePoly_right (a b : K) {fa fb : K} (hfa : fa ≠ fb) (f'a f'b : K) :
    (invCubicHermitePoly a b fa fb f'a f'b).eval fb = b :=
  eval_cubicHermitePoly_right hfa a b f'a⁻¹ f'b⁻¹

/-- Derivative evaluation of `invCubicHermitePoly` at `fa` when `fa ≠ fb`. -/
@[simp]
theorem eval_derivative_invCubicHermitePoly_left (a b : K) {fa fb : K} (hfa : fa ≠ fb)
    (f'a f'b : K) :
    (invCubicHermitePoly a b fa fb f'a f'b).derivative.eval fa = f'a⁻¹ :=
  eval_derivative_cubicHermitePoly_left hfa a b f'a⁻¹ f'b⁻¹

/-- Derivative evaluation of `invCubicHermitePoly` at `fb` when `fa ≠ fb`. -/
@[simp]
theorem eval_derivative_invCubicHermitePoly_right (a b : K) {fa fb : K} (hfa : fa ≠ fb)
    (f'a f'b : K) :
    (invCubicHermitePoly a b fa fb f'a f'b).derivative.eval fb = f'b⁻¹ :=
  eval_derivative_cubicHermitePoly_right hfa a b f'a⁻¹ f'b⁻¹

/-- Reciprocal-slope relation `f'a * H̆'(fa) = 1` when `fa ≠ fb` and `f'a ≠ 0`. -/
theorem mul_eval_derivative_invCubicHermitePoly_left (a b : K) {fa fb : K} (hfa : fa ≠ fb)
    {f'a : K} (hf'a : f'a ≠ 0) (f'b : K) :
    f'a * (invCubicHermitePoly a b fa fb f'a f'b).derivative.eval fa = 1 := by
  rw [eval_derivative_invCubicHermitePoly_left a b hfa f'a f'b]
  exact mul_inv_cancel₀ hf'a

/-- Reciprocal-slope relation `f'b * H̆'(fb) = 1` when `fa ≠ fb` and `f'b ≠ 0`. -/
theorem mul_eval_derivative_invCubicHermitePoly_right (a b : K) {fa fb : K} (hfa : fa ≠ fb)
    (f'a : K) {f'b : K} (hf'b : f'b ≠ 0) :
    f'b * (invCubicHermitePoly a b fa fb f'a f'b).derivative.eval fb = 1 := by
  rw [eval_derivative_invCubicHermitePoly_right a b hfa f'a f'b]
  exact mul_inv_cancel₀ hf'b

/-- Identification of `invCubicHermitePoly` with `Lagrange.hermiteInterpolant` at distinct value
nodes `![fa, fb]`. -/
theorem invCubicHermitePoly_eq_hermiteInterpolant (a b : K) {fa fb : K} (hfa : fa ≠ fb)
    (f'a f'b : K) :
    invCubicHermitePoly a b fa fb f'a f'b =
      Lagrange.hermiteInterpolant ![fa, fb] ![a, b] ![f'a⁻¹, f'b⁻¹] :=
  cubicHermitePoly_eq_hermiteInterpolant hfa a b f'a⁻¹ f'b⁻¹

/-- Direct substitution formula obtained by setting `y = 0` in the inverse cubic Hermite
interpolant (`s = -fa / Δ` with `Δ = fb - fa`). -/
def invCubicHermiteZero (a b fa fb f'a f'b : K) : K :=
  let Δ := fb - fa
  ((1 - 2 * (fa / Δ)) * a - fa / f'a) * (1 + fa / Δ) ^ 2 +
    (fa ^ 2 / Δ ^ 2) * ((3 + 2 * (fa / Δ)) * b - (Δ / f'b) * (1 + fa / Δ))

/-- Definitional unfolding of `invCubicHermiteZero`. -/
theorem invCubicHermiteZero_def (a b fa fb f'a f'b : K) :
    invCubicHermiteZero a b fa fb f'a f'b =
      let Δ := fb - fa
      ((1 - 2 * (fa / Δ)) * a - fa / f'a) * (1 + fa / Δ) ^ 2 +
        (fa ^ 2 / Δ ^ 2) * ((3 + 2 * (fa / Δ)) * b - (Δ / f'b) * (1 + fa / Δ)) :=
  rfl

/-- Evaluating `invCubicHermitePoly` at `y = 0` yields `invCubicHermiteZero` whenever `fa ≠ fb`.
-/
theorem eval_zero_invCubicHermitePoly_eq (a b : K) {fa fb : K} (hfa : fa ≠ fb) (f'a f'b : K) :
    (invCubicHermitePoly a b fa fb f'a f'b).eval 0 = invCubicHermiteZero a b fa fb f'a f'b := by
  have hd : fb - fa ≠ 0 := sub_ne_zero.mpr hfa.symm
  simp only [invCubicHermitePoly_def, cubicHermitePoly_def, invCubicHermiteZero_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  field_simp [hd]
  simp only [div_eq_mul_inv]
  ring

end InverseHermite

/-! ### 2. Numerically Stable ICI Iteration and Newton--Secant Averaging (Section 3) -/

section ICIStep

section FieldCase

variable {K : Type*} [Field K]

/-- Left Newton weight `y₁ ^ 2 / (y₀ - y₁) ^ 2` in the inverse cubic step. -/
def iciWeightLeft (y₀ y₁ : K) : K :=
  y₁ ^ 2 / (y₀ - y₁) ^ 2

/-- Definitional unfolding of `iciWeightLeft`. -/
theorem iciWeightLeft_def (y₀ y₁ : K) :
    iciWeightLeft y₀ y₁ = y₁ ^ 2 / (y₀ - y₁) ^ 2 :=
  rfl

/-- Right Newton weight `y₀ ^ 2 / (y₀ - y₁) ^ 2` in the inverse cubic step. -/
def iciWeightRight (y₀ y₁ : K) : K :=
  y₀ ^ 2 / (y₀ - y₁) ^ 2

/-- Definitional unfolding of `iciWeightRight`. -/
theorem iciWeightRight_def (y₀ y₁ : K) :
    iciWeightRight y₀ y₁ = y₀ ^ 2 / (y₀ - y₁) ^ 2 :=
  rfl

/-- Secant weight `-(2 * y₀ * y₁ / (y₀ - y₁) ^ 2)` in the inverse cubic step. -/
def iciWeightSecant (y₀ y₁ : K) : K :=
  -(2 * y₀ * y₁ / (y₀ - y₁) ^ 2)

/-- Definitional unfolding of `iciWeightSecant`. -/
theorem iciWeightSecant_def (y₀ y₁ : K) :
    iciWeightSecant y₀ y₁ = -(2 * y₀ * y₁ / (y₀ - y₁) ^ 2) :=
  rfl

/-- Vanishing of `iciWeightLeft y₀ 0`. -/
@[simp]
theorem iciWeightLeft_zero_right (y₀ : K) : iciWeightLeft y₀ 0 = 0 := by
  simp [iciWeightLeft_def]

/-- Vanishing of `iciWeightRight 0 y₁`. -/
@[simp]
theorem iciWeightRight_zero_left (y₁ : K) : iciWeightRight 0 y₁ = 0 := by
  simp [iciWeightRight_def]

/-- Vanishing of `iciWeightSecant 0 y₁`. -/
@[simp]
theorem iciWeightSecant_zero_left (y₁ : K) : iciWeightSecant 0 y₁ = 0 := by
  simp [iciWeightSecant_def]

/-- Vanishing of `iciWeightSecant y₀ 0`. -/
@[simp]
theorem iciWeightSecant_zero_right (y₀ : K) : iciWeightSecant y₀ 0 = 0 := by
  simp [iciWeightSecant_def]

/-- Unit value `iciWeightLeft 0 y₁ = 1` when `y₁ ≠ 0`. -/
@[simp]
theorem iciWeightLeft_zero_left {y₁ : K} (hy₁ : y₁ ≠ 0) : iciWeightLeft 0 y₁ = 1 := by
  simp [iciWeightLeft_def, hy₁]

/-- Unit value `iciWeightRight y₀ 0 = 1` when `y₀ ≠ 0`. -/
@[simp]
theorem iciWeightRight_zero_right {y₀ : K} (hy₀ : y₀ ≠ 0) : iciWeightRight y₀ 0 = 1 := by
  simp [iciWeightRight_def, hy₀]

/-- Partition-of-unity identity
`iciWeightLeft y₀ y₁ + iciWeightRight y₀ y₁ + iciWeightSecant y₀ y₁ = 1` whenever `y₀ ≠ y₁`. -/
theorem iciWeightLeft_add_right_add_secant {y₀ y₁ : K} (hy : y₀ ≠ y₁) :
    iciWeightLeft y₀ y₁ + iciWeightRight y₀ y₁ + iciWeightSecant y₀ y₁ = 1 := by
  have hne : y₀ - y₁ ≠ 0 := sub_ne_zero.mpr hy
  simp only [iciWeightLeft_def, iciWeightRight_def, iciWeightSecant_def]
  field_simp [hne]
  ring

/-- Two-point Inverse Cubic Iteration (ICI) update step as a weighted average of two scalar Newton
steps and one scalar secant step. -/
def iciStep (f f' : K → K) (x₀ x₁ : K) : K :=
  iciWeightLeft (f x₀) (f x₁) * newtonScalarStep f f' x₀ +
    iciWeightRight (f x₀) (f x₁) * newtonScalarStep f f' x₁ +
    iciWeightSecant (f x₀) (f x₁) * secantScalarStep f x₀ x₁

/-- Definitional unfolding of `iciStep`. -/
theorem iciStep_def (f f' : K → K) (x₀ x₁ : K) :
    iciStep f f' x₀ x₁ =
      iciWeightLeft (f x₀) (f x₁) * newtonScalarStep f f' x₀ +
        iciWeightRight (f x₀) (f x₁) * newtonScalarStep f f' x₁ +
        iciWeightSecant (f x₀) (f x₁) * secantScalarStep f x₀ x₁ :=
  rfl

/-- Explicit rational formula for `iciStep` matching Equation `(4)` of the source paper. -/
theorem iciStep_eq_explicit (f f' : K → K) (x₀ x₁ : K) :
    iciStep f f' x₀ x₁ =
      let y₀ := f x₀
      let y₁ := f x₁
      (y₁ ^ 2 / (y₀ - y₁) ^ 2) * (x₀ - y₀ / f' x₀) +
        (y₀ ^ 2 / (y₀ - y₁) ^ 2) * (x₁ - y₁ / f' x₁) -
        2 * (y₀ * y₁ / (y₀ - y₁) ^ 2) * (x₁ - y₁ * (x₁ - x₀) / (y₁ - y₀)) := by
  simp only [iciStep_def, iciWeightLeft_def, iciWeightRight_def, iciWeightSecant_def,
    newtonScalarStep_apply, secantScalarStep_apply]
  ring

/-- Algebraic equivalence between `iciStep` and `(invCubicHermitePoly ...).eval 0` whenever
`f x₀ ≠ f x₁`, `f' x₀ ≠ 0`, and `f' x₁ ≠ 0`. -/
theorem iciStep_eq_eval_zero_invCubicHermitePoly (f f' : K → K) {x₀ x₁ : K}
    (hy : f x₀ ≠ f x₁) (hd₀ : f' x₀ ≠ 0) (hd₁ : f' x₁ ≠ 0) :
    iciStep f f' x₀ x₁ =
      (invCubicHermitePoly x₀ x₁ (f x₀) (f x₁) (f' x₀) (f' x₁)).eval 0 := by
  rw [eval_zero_invCubicHermitePoly_eq x₀ x₁ hy (f' x₀) (f' x₁)]
  have h01 : f x₀ - f x₁ ≠ 0 := sub_ne_zero.mpr hy
  have h10 : f x₁ - f x₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  simp only [iciStep_def, iciWeightLeft_def, iciWeightRight_def, iciWeightSecant_def,
    newtonScalarStep_apply, secantScalarStep_apply, invCubicHermiteZero_def]
  field_simp [h01, h10, hd₀, hd₁]
  ring

/-- Algebraic equivalence between `iciStep` and `invCubicHermiteZero` whenever
`f x₀ ≠ f x₁`, `f' x₀ ≠ 0`, and `f' x₁ ≠ 0`. -/
theorem iciStep_eq_invCubicHermiteZero (f f' : K → K) {x₀ x₁ : K}
    (hy : f x₀ ≠ f x₁) (hd₀ : f' x₀ ≠ 0) (hd₁ : f' x₁ ≠ 0) :
    iciStep f f' x₀ x₁ =
      invCubicHermiteZero x₀ x₁ (f x₀) (f x₁) (f' x₀) (f' x₁) := by
  rw [iciStep_eq_eval_zero_invCubicHermitePoly f f' hy hd₀ hd₁,
    eval_zero_invCubicHermitePoly_eq x₀ x₁ hy (f' x₀) (f' x₁)]

/-- Incremental update form of `iciStep` (Footnote 1): averaging the base points `x₁, x₀, x₁`
with weights `a₀ = iciWeightRight (f x₀) (f x₁)`, `a₁ = iciWeightLeft (f x₀) (f x₁)`, and
`aₛ = iciWeightSecant (f x₀) (f x₁)`, and subtracting the weighted average of the small
Newton and secant updates. -/
theorem iciStep_eq_footnote_incremental (f f' : K → K) (x₀ x₁ : K) :
    iciStep f f' x₀ x₁ =
      let y₀ := f x₀
      let y₁ := f x₁
      let a₀ := iciWeightRight y₀ y₁
      let a₁ := iciWeightLeft y₀ y₁
      let aₛ := iciWeightSecant y₀ y₁
      (a₀ * x₁ + a₁ * x₀ + aₛ * x₁) -
        (a₀ * (y₁ / f' x₁) + a₁ * (y₀ / f' x₀) + aₛ * (y₁ * (x₁ - x₀) / (y₁ - y₀))) := by
  simp only [iciStep_def, newtonScalarStep_apply, secantScalarStep_apply]
  ring

/-- Root preservation at the left node: if `f x₀ = 0` and `f x₁ ≠ 0`, then
`iciStep f f' x₀ x₁ = x₀`. -/
theorem iciStep_fixes_root_left (f f' : K → K) {x₀ x₁ : K} (h₀ : f x₀ = 0) (h₁ : f x₁ ≠ 0) :
    iciStep f f' x₀ x₁ = x₀ := by
  simp [iciStep_def, h₀, h₁]

/-- Root preservation at the right node: if `f x₀ ≠ 0` and `f x₁ = 0`, then
`iciStep f f' x₀ x₁ = x₁`. -/
theorem iciStep_fixes_root_right (f f' : K → K) {x₀ x₁ : K} (h₀ : f x₀ ≠ 0) (h₁ : f x₁ = 0) :
    iciStep f f' x₀ x₁ = x₁ := by
  simp [iciStep_def, h₀, h₁]

/-- Scale invariance of `iciStep` under multiplying `(f, f')` by any nonzero scalar `c`. -/
theorem iciStep_const_mul (f f' : K → K) {c : K} (hc : c ≠ 0) (x₀ x₁ : K) :
    iciStep (fun x ↦ c * f x) (fun x ↦ c * f' x) x₀ x₁ = iciStep f f' x₀ x₁ := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hwL : iciWeightLeft (c * f x₀) (c * f x₁) = iciWeightLeft (f x₀) (f x₁) := by
    simp only [iciWeightLeft_def]
    have hnum : (c * f x₁) ^ 2 = c ^ 2 * f x₁ ^ 2 := by ring
    have hden : (c * f x₀ - c * f x₁) ^ 2 = c ^ 2 * (f x₀ - f x₁) ^ 2 := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hc2]
  have hwR : iciWeightRight (c * f x₀) (c * f x₁) = iciWeightRight (f x₀) (f x₁) := by
    simp only [iciWeightRight_def]
    have hnum : (c * f x₀) ^ 2 = c ^ 2 * f x₀ ^ 2 := by ring
    have hden : (c * f x₀ - c * f x₁) ^ 2 = c ^ 2 * (f x₀ - f x₁) ^ 2 := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hc2]
  have hwS : iciWeightSecant (c * f x₀) (c * f x₁) = iciWeightSecant (f x₀) (f x₁) := by
    simp only [iciWeightSecant_def]
    have hnum : 2 * (c * f x₀) * (c * f x₁) = c ^ 2 * (2 * f x₀ * f x₁) := by ring
    have hden : (c * f x₀ - c * f x₁) ^ 2 = c ^ 2 * (f x₀ - f x₁) ^ 2 := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hc2]
  have hn₀ : newtonScalarStep (fun x ↦ c * f x) (fun x ↦ c * f' x) x₀ =
      newtonScalarStep f f' x₀ := by
    simp only [newtonScalarStep_apply, mul_div_mul_left _ _ hc]
  have hn₁ : newtonScalarStep (fun x ↦ c * f x) (fun x ↦ c * f' x) x₁ =
      newtonScalarStep f f' x₁ := by
    simp only [newtonScalarStep_apply, mul_div_mul_left _ _ hc]
  have hs : secantScalarStep (fun x ↦ c * f x) x₀ x₁ = secantScalarStep f x₀ x₁ := by
    simp only [secantScalarStep_apply]
    have hnum : c * f x₁ * (x₁ - x₀) = c * (f x₁ * (x₁ - x₀)) := by ring
    have hden : c * f x₁ - c * f x₀ = c * (f x₁ - f x₀) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hc]
  rw [iciStep_def, iciStep_def, hwL, hwR, hwS, hn₀, hn₁, hs]

/-- Exact one-step root recovery of `iciStep` on any nonconstant affine function
`x ↦ m * (x - r)` (`m ≠ 0`) from distinct iterates `x₀ ≠ x₁`. -/
theorem iciStep_exact_on_affine {m : K} (hm : m ≠ 0) (r : K) {x₀ x₁ : K} (hx : x₀ ≠ x₁) :
    iciStep (fun x ↦ m * (x - r)) (fun _ ↦ m) x₀ x₁ = r := by
  have hx10 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hy : m * (x₀ - r) ≠ m * (x₁ - r) := by
    intro h
    exact hx (sub_left_inj.mp (mul_left_cancel₀ hm h))
  have hn₀ : newtonScalarStep (fun x ↦ m * (x - r)) (fun _ ↦ m) x₀ = r := by
    simp only [newtonScalarStep_apply, mul_div_cancel_left₀ _ hm]
    ring
  have hn₁ : newtonScalarStep (fun x ↦ m * (x - r)) (fun _ ↦ m) x₁ = r := by
    simp only [newtonScalarStep_apply, mul_div_cancel_left₀ _ hm]
    ring
  have hs : secantScalarStep (fun x ↦ m * (x - r)) x₀ x₁ = r := by
    simp only [secantScalarStep_apply]
    have hden : m * (x₁ - r) - m * (x₀ - r) = m * (x₁ - x₀) := by ring
    rw [hden]
    field_simp [hm, hx10]
    ring
  rw [iciStep_def, hn₀, hn₁, hs]
  calc
    iciWeightLeft (m * (x₀ - r)) (m * (x₁ - r)) * r +
        iciWeightRight (m * (x₀ - r)) (m * (x₁ - r)) * r +
        iciWeightSecant (m * (x₀ - r)) (m * (x₁ - r)) * r
        = (iciWeightLeft (m * (x₀ - r)) (m * (x₁ - r)) +
            iciWeightRight (m * (x₀ - r)) (m * (x₁ - r)) +
            iciWeightSecant (m * (x₀ - r)) (m * (x₁ - r))) * r := by ring
    _ = 1 * r := by rw [iciWeightLeft_add_right_add_secant hy]
    _ = r := one_mul r

end FieldCase

section OrderedBracket

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Nonnegativity of `iciWeightLeft` in any linearly ordered field. -/
theorem iciWeightLeft_nonneg (y₀ y₁ : K) : 0 ≤ iciWeightLeft y₀ y₁ :=
  div_nonneg (sq_nonneg y₁) (sq_nonneg (y₀ - y₁))

/-- Nonnegativity of `iciWeightRight` in any linearly ordered field. -/
theorem iciWeightRight_nonneg (y₀ y₁ : K) : 0 ≤ iciWeightRight y₀ y₁ :=
  div_nonneg (sq_nonneg y₀) (sq_nonneg (y₀ - y₁))

/-- Strict positivity of `iciWeightSecant` on an opposite-sign bracket `y₀ * y₁ < 0`. -/
theorem iciWeightSecant_pos_of_mul_neg {y₀ y₁ : K} (hmul : y₀ * y₁ < 0) :
    0 < iciWeightSecant y₀ y₁ := by
  have hne : y₀ - y₁ ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hmul
    exact (not_lt_of_ge (mul_self_nonneg y₁)) hmul
  rw [iciWeightSecant_def, ← neg_div]
  refine div_pos ?_ (sq_pos_of_ne_zero hne)
  have h2 : (0 : K) < 2 := zero_lt_two
  nlinarith

/-- Strict positivity of all three ICI weights on any opposite-sign bracket `y₀ * y₁ < 0`,
making `iciStep` a strict convex combination of the two Newton steps and the secant step. -/
theorem iciWeights_pos_of_bracket {y₀ y₁ : K} (hbracket : y₀ * y₁ < 0) :
    0 < iciWeightLeft y₀ y₁ ∧ 0 < iciWeightRight y₀ y₁ ∧ 0 < iciWeightSecant y₀ y₁ := by
  have hy₀ : y₀ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hbracket; exact lt_irrefl 0 hbracket
  have hy₁ : y₁ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hbracket; exact lt_irrefl 0 hbracket
  have hne : y₀ - y₁ ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h] at hbracket; exact (not_lt_of_ge (mul_self_nonneg y₁)) hbracket
  refine ⟨?_, ?_, iciWeightSecant_pos_of_mul_neg hbracket⟩
  · rw [iciWeightLeft_def]; exact div_pos (sq_pos_of_ne_zero hy₁) (sq_pos_of_ne_zero hne)
  · rw [iciWeightRight_def]; exact div_pos (sq_pos_of_ne_zero hy₀) (sq_pos_of_ne_zero hne)

end OrderedBracket

end ICIStep

/-! ### 3. One-Initial-Guess ICI Orbit, Cached Evaluation Loop, and Cubic Benchmark -/

section OrbitAndCachedLoop

variable {K : Type*} [Field K]

/-- Two-point Inverse Cubic Iteration orbit starting from `(x₀, x₁)`. -/
def iciPairOrbit (f f' : K → K) (x₀ x₁ : K) : ℕ → K
  | 0 => x₀
  | 1 => x₁
  | n + 2 => iciStep f f' (iciPairOrbit f f' x₀ x₁ n) (iciPairOrbit f f' x₀ x₁ (n + 1))

/-- Initial term `iciPairOrbit f f' x₀ x₁ 0 = x₀`. -/
@[simp]
theorem iciPairOrbit_zero (f f' : K → K) (x₀ x₁ : K) :
    iciPairOrbit f f' x₀ x₁ 0 = x₀ :=
  rfl

/-- Second term `iciPairOrbit f f' x₀ x₁ 1 = x₁`. -/
@[simp]
theorem iciPairOrbit_one (f f' : K → K) (x₀ x₁ : K) :
    iciPairOrbit f f' x₀ x₁ 1 = x₁ :=
  rfl

/-- Two-step recurrence relation for `iciPairOrbit`. -/
@[simp]
theorem iciPairOrbit_succ_succ (f f' : K → K) (x₀ x₁ : K) (n : ℕ) :
    iciPairOrbit f f' x₀ x₁ (n + 2) =
      iciStep f f' (iciPairOrbit f f' x₀ x₁ n) (iciPairOrbit f f' x₀ x₁ (n + 1)) :=
  rfl

/-- Single-initial-guess ICI orbit starting from `x₀`, generating `x₁ = newtonScalarStep f f' x₀`
and `x_{n+2} = iciStep f f' x_n x_{n+1}`. -/
def iciOrbit (f f' : K → K) (x₀ : K) : ℕ → K :=
  iciPairOrbit f f' x₀ (newtonScalarStep f f' x₀)

/-- Definitional unfolding of `iciOrbit`. -/
theorem iciOrbit_def (f f' : K → K) (x₀ : K) :
    iciOrbit f f' x₀ = iciPairOrbit f f' x₀ (newtonScalarStep f f' x₀) :=
  rfl

/-- Initial guess `iciOrbit f f' x₀ 0 = x₀`. -/
@[simp]
theorem iciOrbit_zero (f f' : K → K) (x₀ : K) : iciOrbit f f' x₀ 0 = x₀ :=
  rfl

/-- First iterate `iciOrbit f f' x₀ 1 = newtonScalarStep f f' x₀`. -/
@[simp]
theorem iciOrbit_one (f f' : K → K) (x₀ : K) :
    iciOrbit f f' x₀ 1 = newtonScalarStep f f' x₀ :=
  rfl

/-- Two-step recurrence `iciOrbit f f' x₀ (n + 2) = iciStep f f' (x_n) (x_{n+1})`. -/
@[simp]
theorem iciOrbit_succ_succ (f f' : K → K) (x₀ : K) (n : ℕ) :
    iciOrbit f f' x₀ (n + 2) =
      iciStep f f' (iciOrbit f f' x₀ n) (iciOrbit f f' x₀ (n + 1)) :=
  rfl

/-- Purely algebraic ICI step consuming cached values `(x₀, x₁, y₀, y₁, y'₀, y'₁)` without
performing any new evaluations of `f` or `f'`. -/
def iciCachedStep (x₀ x₁ y₀ y₁ y'₀ y'₁ : K) : K :=
  iciWeightLeft y₀ y₁ * (x₀ - y₀ / y'₀) +
    iciWeightRight y₀ y₁ * (x₁ - y₁ / y'₁) +
    iciWeightSecant y₀ y₁ * (x₁ - y₁ * (x₁ - x₀) / (y₁ - y₀))

/-- Definitional unfolding of `iciCachedStep`. -/
theorem iciCachedStep_def (x₀ x₁ y₀ y₁ y'₀ y'₁ : K) :
    iciCachedStep x₀ x₁ y₀ y₁ y'₀ y'₁ =
      iciWeightLeft y₀ y₁ * (x₀ - y₀ / y'₀) +
        iciWeightRight y₀ y₁ * (x₁ - y₁ / y'₁) +
        iciWeightSecant y₀ y₁ * (x₁ - y₁ * (x₁ - x₀) / (y₁ - y₀)) :=
  rfl

/-- Factorization of `iciStep` through `iciCachedStep`. -/
theorem iciStep_eq_iciCachedStep (f f' : K → K) (x₀ x₁ : K) :
    iciStep f f' x₀ x₁ = iciCachedStep x₀ x₁ (f x₀) (f x₁) (f' x₀) (f' x₁) :=
  rfl

/-- Purely algebraic single-evaluation state transition: given the cached tuple
`s = (xPrev, yPrev, y'Prev, xCurr)` and the single new pair `(yCurr, y'Curr)` evaluated at
`xCurr`, advances to `(xCurr, yCurr, y'Curr, xNext)` with zero evaluations of `f` or `f'`. -/
def iciCachedAdvance (s : K × K × K × K) (yCurr y'Curr : K) : K × K × K × K :=
  (s.2.2.2, yCurr, y'Curr, iciCachedStep s.1 s.2.2.2 s.2.1 yCurr s.2.2.1 y'Curr)

/-- Definitional unfolding of `iciCachedAdvance`. -/
theorem iciCachedAdvance_def (s : K × K × K × K) (yCurr y'Curr : K) :
    iciCachedAdvance s yCurr y'Curr =
      (s.2.2.2, yCurr, y'Curr, iciCachedStep s.1 s.2.2.2 s.2.1 yCurr s.2.2.1 y'Curr) :=
  rfl

/-- Cached single-guess ICI loop starting from `x₀`: initializes `(x₀, f x₀, f' x₀, x₁)` with
`x₁ = x₀ - f x₀ / f' x₀` and at each subsequent step evaluates `(f, f')` at only the single
new iterate `s.2.2.2`. -/
def iciCachedIter (f f' : K → K) (x₀ : K) : ℕ → K × K × K × K
  | 0 =>
      let y₀ := f x₀
      let y'₀ := f' x₀
      (x₀, y₀, y'₀, x₀ - y₀ / y'₀)
  | n + 1 =>
      let s := iciCachedIter f f' x₀ n
      iciCachedAdvance s (f s.2.2.2) (f' s.2.2.2)

/-- Exact agreement of the cached single-evaluation loop `iciCachedIter` with `iciOrbit`:
at every step `n`, `iciCachedIter f f' x₀ n = (x_n, f x_n, f' x_n, x_{n+1})`. -/
theorem iciCachedIter_eq_iciOrbit (f f' : K → K) (x₀ : K) (n : ℕ) :
    iciCachedIter f f' x₀ n =
      (iciOrbit f f' x₀ n, f (iciOrbit f f' x₀ n), f' (iciOrbit f f' x₀ n),
        iciOrbit f f' x₀ (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iciCachedIter, ih, iciCachedAdvance_def]
    rfl

end OrbitAndCachedLoop

/-! ### 4. Newton's Classical Cubic Benchmark (`x^3 - 2*x - 5`) -/

section NewtonCubicBenchmark

/-- Newton's classical benchmark cubic `f(x) = x ^ 3 - 2 * x - 5`. -/
def newtonCubicPoly {K : Type*} [Ring K] (x : K) : K := x ^ 3 - 2 * x - 5

/-- Definitional unfolding of `newtonCubicPoly`. -/
theorem newtonCubicPoly_def {K : Type*} [Ring K] (x : K) :
    newtonCubicPoly x = x ^ 3 - 2 * x - 5 := rfl

/-- Derivative `f'(x) = 3 * x ^ 2 - 2` of Newton's classical benchmark cubic. -/
def newtonCubicDeriv {K : Type*} [Ring K] (x : K) : K := 3 * x ^ 2 - 2

/-- Definitional unfolding of `newtonCubicDeriv`. -/
theorem newtonCubicDeriv_def {K : Type*} [Ring K] (x : K) :
    newtonCubicDeriv x = 3 * x ^ 2 - 2 := rfl

/-- Analytic derivative relation `HasDerivAt newtonCubicPoly (newtonCubicDeriv x) x` on `ℝ`. -/
theorem hasDerivAt_newtonCubicPoly (x : ℝ) :
    HasDerivAt newtonCubicPoly (newtonCubicDeriv x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h3 : HasDerivAt (fun _ : ℝ ↦ (5 : ℝ)) 0 x := hasDerivAt_const x 5
  convert (h1.sub h2).sub h3 using 1
  · rfl
  · rw [newtonCubicDeriv_def]; ring

/-- Pointwise `deriv` identity `deriv newtonCubicPoly x = newtonCubicDeriv x` on `ℝ`. -/
theorem deriv_newtonCubicPoly (x : ℝ) : deriv newtonCubicPoly x = newtonCubicDeriv x :=
  (hasDerivAt_newtonCubicPoly x).deriv

private lemma continuous_newtonCubicPoly : Continuous (newtonCubicPoly : ℝ → ℝ) := by
  have h : (newtonCubicPoly : ℝ → ℝ) = fun x ↦ x ^ 3 - 2 * x - 5 := rfl
  rw [h]; fun_prop

private lemma strictMonoOn_newtonCubicPoly :
    StrictMonoOn (newtonCubicPoly : ℝ → ℝ) (Set.Icc 2 3) := by
  intro x hx y hy hxy
  have hdiff : newtonCubicPoly y - newtonCubicPoly x =
      (y - x) * (y ^ 2 + y * x + x ^ 2 - 2) := by simp only [newtonCubicPoly_def]; ring
  have h1 : 0 < y - x := sub_pos.mpr hxy
  have h2 : 0 < y ^ 2 + y * x + x ^ 2 - 2 := by nlinarith [hx.1, hy.1]
  linarith [mul_pos h1 h2]

/-- Existence and uniqueness of a simple real root `r ∈ Set.Ioo (2 : ℝ) 3` of
`newtonCubicPoly` with strictly positive derivative `0 < newtonCubicDeriv r`. -/
theorem existsUnique_newtonCubic_real_root :
    ∃! r : ℝ, r ∈ Set.Ioo (2 : ℝ) 3 ∧ newtonCubicPoly r = 0 ∧ 0 < newtonCubicDeriv r := by
  have hivt : (0 : ℝ) ∈ Set.Icc (newtonCubicPoly (2 : ℝ)) (newtonCubicPoly 3) :=
    ⟨by norm_num [newtonCubicPoly_def], by norm_num [newtonCubicPoly_def]⟩
  obtain ⟨r, hr_icc, hr_eq⟩ :=
    intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
      continuous_newtonCubicPoly.continuousOn hivt
  have hr2 : r ≠ 2 := fun h ↦ by rw [h] at hr_eq; norm_num [newtonCubicPoly_def] at hr_eq
  have hr3 : r ≠ 3 := fun h ↦ by rw [h] at hr_eq; norm_num [newtonCubicPoly_def] at hr_eq
  have hr_ioo : r ∈ Set.Ioo (2 : ℝ) 3 :=
    ⟨lt_of_le_of_ne hr_icc.1 hr2.symm, lt_of_le_of_ne hr_icc.2 hr3⟩
  have hr_deriv : 0 < newtonCubicDeriv r := by rw [newtonCubicDeriv_def]; nlinarith [hr_ioo.1]
  refine ⟨r, ⟨hr_ioo, hr_eq, hr_deriv⟩, fun y ⟨hy_ioo, hy_eq, _⟩ ↦ ?_⟩
  exact strictMonoOn_newtonCubicPoly.injOn (Set.Ioo_subset_Icc_self hy_ioo) hr_icc
    (hy_eq.trans hr_eq.symm)

private lemma newtonCubic_root_tight_bounds {r : ℝ} (hr_mem : r ∈ Set.Ioo (2 : ℝ) 3)
    (hr_zero : newtonCubicPoly r = 0) :
    (20945514 : ℝ) / 10 ^ 7 < r ∧ r < (20945515 : ℝ) / 10 ^ 7 := by
  have hr_icc : r ∈ Set.Icc (2 : ℝ) 3 := Set.Ioo_subset_Icc_self hr_mem
  have hlo_icc : ((20945514 : ℝ) / 10 ^ 7) ∈ Set.Icc (2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hhi_icc : ((20945515 : ℝ) / 10 ^ 7) ∈ Set.Icc (2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hlo_val : newtonCubicPoly ((20945514 : ℝ) / 10 ^ 7) < 0 := by
    norm_num [newtonCubicPoly_def]
  have hhi_val : (0 : ℝ) < newtonCubicPoly ((20945515 : ℝ) / 10 ^ 7) := by
    norm_num [newtonCubicPoly_def]
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hr_zero] at hlo_val; exact lt_irrefl 0 hlo_val
    · have := strictMonoOn_newtonCubicPoly hr_icc hlo_icc hlt; rw [hr_zero] at this; linarith
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hr_zero] at hhi_val; exact lt_irrefl 0 hhi_val
    · have := strictMonoOn_newtonCubicPoly hhi_icc hr_icc hlt; rw [hr_zero] at this; linarith

/-- First rational iterate `x₁ = 7` of `iciOrbit` on `newtonCubicPoly` from `x₀ = 1`. -/
theorem iciOrbit_newtonCubic_one :
    iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 1 = 7 := by
  norm_num [newtonCubicPoly_def, newtonCubicDeriv_def]

/-- Second rational iterate `x₂ = 32755793 / 4824875` of `iciOrbit` on `newtonCubicPoly`
from `x₀ = 1`. -/
theorem iciOrbit_newtonCubic_two :
    iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 2 = 32755793 / 4824875 := by
  rw [iciOrbit_succ_succ, iciOrbit_zero, iciOrbit_newtonCubic_one]
  norm_num [iciStep_def, iciWeightLeft_def, iciWeightRight_def,
    iciWeightSecant_def, newtonCubicPoly_def, newtonCubicDeriv_def]

/-- Third rational iterate `x₃` of `iciOrbit` on `newtonCubicPoly` from `x₀ = 1`. -/
theorem iciOrbit_newtonCubic_three :
    iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 3 =
      58115036733899564352884409109675856904408813000723686509741109623 /
        16133336686009355828390323913872289142962666645908154535549192685 := by
  rw [iciOrbit_succ_succ, iciOrbit_newtonCubic_one, iciOrbit_newtonCubic_two]
  norm_num [iciStep_def, iciWeightLeft_def, iciWeightRight_def,
    iciWeightSecant_def, newtonCubicPoly_def, newtonCubicDeriv_def]

private lemma newtonCubicPoly_mono_of_one_le {x y : ℚ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    newtonCubicPoly x ≤ newtonCubicPoly y := by
  have hdiff : newtonCubicPoly y - newtonCubicPoly x =
      (y - x) * ((y - 1) ^ 2 + (y - 1) * (x - 1) + (x - 1) ^ 2 + 3 * (y + x - 2) + 1) := by
    simp only [newtonCubicPoly_def]; ring
  have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hx1 : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have hy1 : 0 ≤ y - 1 := sub_nonneg.mpr (hx.trans hxy)
  have h2 : 0 ≤ (y - 1) ^ 2 + (y - 1) * (x - 1) + (x - 1) ^ 2 + 3 * (y + x - 2) + 1 := by
    nlinarith
  linarith [mul_nonneg h1 h2]

private lemma rat_div_le {a b c d : ℚ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hb : 0 < b) (hdb : b ≤ d) : a / d ≤ c / b :=
  div_le_div₀ (ha.trans hac) hac hb hdb

private lemma rat_div_sq_le {a b c d : ℚ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hb : 0 < b) (hdb : b ≤ d) : a / d ^ 2 ≤ c / b ^ 2 :=
  div_le_div₀ (ha.trans hac) hac (sq_pos_of_pos hb) (sq_le_sq' (by linarith) hdb)

private lemma iciStep_newtonCubic_interval {x₀ x₁ a₀ b₀ a₁ b₁ lo hi : ℚ}
    (hx₁ : a₁ ≤ x₁ ∧ x₁ ≤ b₁) (hx₀ : a₀ ≤ x₀ ∧ x₀ ≤ b₀)
    (hcond : 1 ≤ a₁ ∧ b₁ < a₀ ∧ 0 ≤ newtonCubicPoly a₁ ∧
      0 ≤ a₀ - newtonCubicPoly b₀ / newtonCubicDeriv a₀ ∧
      0 ≤ a₁ - newtonCubicPoly b₁ / newtonCubicDeriv a₁ ∧
      0 ≤ a₁ - newtonCubicPoly b₁ * (b₀ - a₁) / (newtonCubicPoly a₀ - newtonCubicPoly b₁) ∧
      lo ≤ (newtonCubicPoly a₁ ^ 2 / (newtonCubicPoly b₀ - newtonCubicPoly a₁) ^ 2) *
          (a₀ - newtonCubicPoly b₀ / newtonCubicDeriv a₀) +
        (newtonCubicPoly a₀ ^ 2 / (newtonCubicPoly b₀ - newtonCubicPoly a₁) ^ 2) *
          (a₁ - newtonCubicPoly b₁ / newtonCubicDeriv a₁) -
        (2 * newtonCubicPoly b₀ * newtonCubicPoly b₁ /
          (newtonCubicPoly a₀ - newtonCubicPoly b₁) ^ 2) *
          (b₁ - newtonCubicPoly a₁ * (a₀ - b₁) / (newtonCubicPoly b₀ - newtonCubicPoly a₁)) ∧
      (newtonCubicPoly b₁ ^ 2 / (newtonCubicPoly a₀ - newtonCubicPoly b₁) ^ 2) *
          (b₀ - newtonCubicPoly a₀ / newtonCubicDeriv b₀) +
        (newtonCubicPoly b₀ ^ 2 / (newtonCubicPoly a₀ - newtonCubicPoly b₁) ^ 2) *
          (b₁ - newtonCubicPoly a₁ / newtonCubicDeriv b₁) -
        (2 * newtonCubicPoly a₀ * newtonCubicPoly a₁ /
          (newtonCubicPoly b₀ - newtonCubicPoly a₁) ^ 2) *
          (a₁ - newtonCubicPoly b₁ * (b₀ - a₁) / (newtonCubicPoly a₀ - newtonCubicPoly b₁)) ≤
        hi) :
    lo ≤ iciStep newtonCubicPoly newtonCubicDeriv x₀ x₁ ∧
      iciStep newtonCubicPoly newtonCubicDeriv x₀ x₁ ≤ hi := by
  obtain ⟨ha₁, hb₁a₀, hfa₁, hn₀_nn, hn₁_nn, hs_nn, hlo, hhi⟩ := hcond
  have ha₀1 : 1 ≤ a₀ := ha₁.trans (hx₁.1.trans (hx₁.2.trans hb₁a₀.le))
  have hy₁_lo := newtonCubicPoly_mono_of_one_le ha₁ hx₁.1
  have hy₁_hi := newtonCubicPoly_mono_of_one_le (ha₁.trans hx₁.1) hx₁.2
  have hy₀_lo := newtonCubicPoly_mono_of_one_le ha₀1 hx₀.1
  have hy₀_hi := newtonCubicPoly_mono_of_one_le (ha₀1.trans hx₀.1) hx₀.2
  have hy₁_nn : 0 ≤ newtonCubicPoly x₁ := hfa₁.trans hy₁_lo
  have hfb₁a₀ : newtonCubicPoly b₁ < newtonCubicPoly a₀ := by
    have hdiff : newtonCubicPoly a₀ - newtonCubicPoly b₁ =
        (a₀ - b₁) * ((a₀ - 1) ^ 2 + (a₀ - 1) * (b₁ - 1) + (b₁ - 1) ^ 2 +
          3 * (a₀ + b₁ - 2) + 1) := by simp only [newtonCubicPoly_def]; ring
    have h1 : 0 < a₀ - b₁ := sub_pos.mpr hb₁a₀
    have hb₁1 : 0 ≤ b₁ - 1 := sub_nonneg.mpr (ha₁.trans (hx₁.1.trans hx₁.2))
    have ha₀1' : 0 ≤ a₀ - 1 := sub_nonneg.mpr ha₀1
    have h2 : 0 < (a₀ - 1) ^ 2 + (a₀ - 1) * (b₁ - 1) + (b₁ - 1) ^ 2 +
        3 * (a₀ + b₁ - 2) + 1 := by nlinarith
    linarith only [hdiff, mul_pos h1 h2]
  have hy₀_pos : 0 < newtonCubicPoly a₀ :=
    lt_of_le_of_lt (hfa₁.trans (hy₁_lo.trans hy₁_hi)) hfb₁a₀
  have hd_lo_pos : 0 < newtonCubicPoly a₀ - newtonCubicPoly b₁ := sub_pos.mpr hfb₁a₀
  have hd_mid_pos : 0 < newtonCubicPoly x₀ - newtonCubicPoly x₁ := by
    linarith only [hy₀_lo, hy₁_hi, hfb₁a₀]
  have hd_hi_pos : 0 < newtonCubicPoly b₀ - newtonCubicPoly a₁ := by
    linarith only [hy₀_lo, hy₀_hi, hy₁_lo, hy₁_hi, hfb₁a₀]
  have hfp₁_pos : 0 < newtonCubicDeriv a₁ := by rw [newtonCubicDeriv_def]; nlinarith only [ha₁]
  have hfp₀_pos : 0 < newtonCubicDeriv a₀ := by rw [newtonCubicDeriv_def]; nlinarith only [ha₀1]
  have hfp₁_le : newtonCubicDeriv a₁ ≤ newtonCubicDeriv x₁ ∧
      newtonCubicDeriv x₁ ≤ newtonCubicDeriv b₁ := by
    simp only [newtonCubicDeriv_def]; constructor <;> nlinarith only [ha₁, hx₁.1, hx₁.2]
  have hfp₀_le : newtonCubicDeriv a₀ ≤ newtonCubicDeriv x₀ ∧
      newtonCubicDeriv x₀ ≤ newtonCubicDeriv b₀ := by
    simp only [newtonCubicDeriv_def]; constructor <;> nlinarith only [ha₀1, hx₀.1, hx₀.2]
  have hwL : newtonCubicPoly a₁ ^ 2 / (newtonCubicPoly b₀ - newtonCubicPoly a₁) ^ 2 ≤
      iciWeightLeft (newtonCubicPoly x₀) (newtonCubicPoly x₁) ∧
      iciWeightLeft (newtonCubicPoly x₀) (newtonCubicPoly x₁) ≤
        newtonCubicPoly b₁ ^ 2 / (newtonCubicPoly a₀ - newtonCubicPoly b₁) ^ 2 := by
    rw [iciWeightLeft_def]
    exact ⟨rat_div_sq_le (sq_nonneg _) (sq_le_sq' (by linarith only [hfa₁, hy₁_lo]) hy₁_lo)
        hd_mid_pos (by linarith only [hy₀_hi, hy₁_lo]),
      rat_div_sq_le (sq_nonneg _) (sq_le_sq' (by linarith only [hy₁_nn, hy₁_hi]) hy₁_hi)
        hd_lo_pos (by linarith only [hy₀_lo, hy₁_hi])⟩
  have hwR : newtonCubicPoly a₀ ^ 2 / (newtonCubicPoly b₀ - newtonCubicPoly a₁) ^ 2 ≤
      iciWeightRight (newtonCubicPoly x₀) (newtonCubicPoly x₁) ∧
      iciWeightRight (newtonCubicPoly x₀) (newtonCubicPoly x₁) ≤
        newtonCubicPoly b₀ ^ 2 / (newtonCubicPoly a₀ - newtonCubicPoly b₁) ^ 2 := by
    rw [iciWeightRight_def]
    exact ⟨rat_div_sq_le (sq_nonneg _) (sq_le_sq' (by linarith only [hy₀_pos, hy₀_lo]) hy₀_lo)
        hd_mid_pos (by linarith only [hy₀_hi, hy₁_lo]),
      rat_div_sq_le (sq_nonneg _) (sq_le_sq' (by linarith only [hy₀_pos, hy₀_lo, hy₀_hi]) hy₀_hi)
        hd_lo_pos (by linarith only [hy₀_lo, hy₁_hi])⟩
  have hwS : 2 * newtonCubicPoly a₀ * newtonCubicPoly a₁ /
      (newtonCubicPoly b₀ - newtonCubicPoly a₁) ^ 2 ≤
      -iciWeightSecant (newtonCubicPoly x₀) (newtonCubicPoly x₁) ∧
      -iciWeightSecant (newtonCubicPoly x₀) (newtonCubicPoly x₁) ≤
        2 * newtonCubicPoly b₀ * newtonCubicPoly b₁ /
          (newtonCubicPoly a₀ - newtonCubicPoly b₁) ^ 2 := by
    rw [iciWeightSecant_def, neg_neg]
    exact ⟨rat_div_sq_le (mul_nonneg (mul_nonneg (by norm_num) hy₀_pos.le) hfa₁)
        (mul_le_mul (mul_le_mul_of_nonneg_left hy₀_lo (by norm_num)) hy₁_lo hfa₁
          (mul_nonneg (by norm_num) (hy₀_pos.le.trans hy₀_lo)))
        hd_mid_pos (by linarith only [hy₀_hi, hy₁_lo]),
      rat_div_sq_le (mul_nonneg (mul_nonneg (by norm_num) (hy₀_pos.le.trans hy₀_lo)) hy₁_nn)
        (mul_le_mul (mul_le_mul_of_nonneg_left hy₀_hi (by norm_num)) hy₁_hi hy₁_nn
          (mul_nonneg (by norm_num) (hy₀_pos.le.trans (hy₀_lo.trans hy₀_hi))))
        hd_lo_pos (by linarith only [hy₀_lo, hy₁_hi])⟩
  have hn0 : a₀ - newtonCubicPoly b₀ / newtonCubicDeriv a₀ ≤
      newtonScalarStep newtonCubicPoly newtonCubicDeriv x₀ ∧
      newtonScalarStep newtonCubicPoly newtonCubicDeriv x₀ ≤
        b₀ - newtonCubicPoly a₀ / newtonCubicDeriv b₀ := by
    rw [newtonScalarStep_apply]
    have d1 := rat_div_le (hy₀_pos.le.trans hy₀_lo) hy₀_hi hfp₀_pos hfp₀_le.1
    have d2 := rat_div_le hy₀_pos.le hy₀_lo (hfp₀_pos.trans_le hfp₀_le.1) hfp₀_le.2
    exact ⟨by linarith only [hx₀.1, d1], by linarith only [hx₀.2, d2]⟩
  have hn1 : a₁ - newtonCubicPoly b₁ / newtonCubicDeriv a₁ ≤
      newtonScalarStep newtonCubicPoly newtonCubicDeriv x₁ ∧
      newtonScalarStep newtonCubicPoly newtonCubicDeriv x₁ ≤
        b₁ - newtonCubicPoly a₁ / newtonCubicDeriv b₁ := by
    rw [newtonScalarStep_apply]
    have d1 := rat_div_le hy₁_nn hy₁_hi hfp₁_pos hfp₁_le.1
    have d2 := rat_div_le hfa₁ hy₁_lo (hfp₁_pos.trans_le hfp₁_le.1) hfp₁_le.2
    exact ⟨by linarith only [hx₁.1, d1], by linarith only [hx₁.2, d2]⟩
  have hs_eq : secantScalarStep newtonCubicPoly x₀ x₁ =
      x₁ - newtonCubicPoly x₁ * (x₀ - x₁) / (newtonCubicPoly x₀ - newtonCubicPoly x₁) := by
    rw [secantScalarStep_apply]
    have hneg : newtonCubicPoly x₁ - newtonCubicPoly x₀ =
        -(newtonCubicPoly x₀ - newtonCubicPoly x₁) := by ring
    rw [hneg, div_neg, sub_neg_eq_add, ← neg_sub x₀ x₁, mul_neg, neg_div, ← sub_eq_add_neg]
  have hs : a₁ - newtonCubicPoly b₁ * (b₀ - a₁) / (newtonCubicPoly a₀ - newtonCubicPoly b₁) ≤
      secantScalarStep newtonCubicPoly x₀ x₁ ∧
      secantScalarStep newtonCubicPoly x₀ x₁ ≤
        b₁ - newtonCubicPoly a₁ * (a₀ - b₁) / (newtonCubicPoly b₀ - newtonCubicPoly a₁) := by
    rw [hs_eq]
    have ha0b1 : 0 ≤ a₀ - b₁ := sub_nonneg.mpr hb₁a₀.le
    have hx0x1 : a₀ - b₁ ≤ x₀ - x₁ := by linarith only [hx₀.1, hx₁.2]
    have hxb : x₀ - x₁ ≤ b₀ - a₁ := by linarith only [hx₀.2, hx₁.1]
    have hd_xu : newtonCubicPoly x₀ - newtonCubicPoly x₁ ≤
        newtonCubicPoly b₀ - newtonCubicPoly a₁ := by linarith only [hy₀_hi, hy₁_lo]
    have hd_lx : newtonCubicPoly a₀ - newtonCubicPoly b₁ ≤
        newtonCubicPoly x₀ - newtonCubicPoly x₁ := by linarith only [hy₀_lo, hy₁_hi]
    have d1 := rat_div_le (mul_nonneg hfa₁ ha0b1) (mul_le_mul hy₁_lo hx0x1 ha0b1 hy₁_nn)
      hd_mid_pos hd_xu
    have d2 := rat_div_le (mul_nonneg hy₁_nn (ha0b1.trans hx0x1))
      (mul_le_mul hy₁_hi hxb (ha0b1.trans hx0x1) (hy₁_nn.trans hy₁_hi)) hd_lo_pos hd_lx
    exact ⟨by linarith only [hx₁.1, d2], by linarith only [hx₁.2, d1]⟩
  have hrew : iciStep newtonCubicPoly newtonCubicDeriv x₀ x₁ =
      iciWeightLeft (newtonCubicPoly x₀) (newtonCubicPoly x₁) *
        newtonScalarStep newtonCubicPoly newtonCubicDeriv x₀ +
      iciWeightRight (newtonCubicPoly x₀) (newtonCubicPoly x₁) *
        newtonScalarStep newtonCubicPoly newtonCubicDeriv x₁ -
      (-iciWeightSecant (newtonCubicPoly x₀) (newtonCubicPoly x₁)) *
        secantScalarStep newtonCubicPoly x₀ x₁ := by
    rw [iciStep_def]; ring
  rw [hrew]
  have hwL_nn : 0 ≤ newtonCubicPoly a₁ ^ 2 / (newtonCubicPoly b₀ - newtonCubicPoly a₁) ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hwR_nn : 0 ≤ newtonCubicPoly a₀ ^ 2 / (newtonCubicPoly b₀ - newtonCubicPoly a₁) ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hwS_nn : 0 ≤ 2 * newtonCubicPoly a₀ * newtonCubicPoly a₁ /
      (newtonCubicPoly b₀ - newtonCubicPoly a₁) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hy₀_pos.le) hfa₁) (sq_nonneg _)
  have hwS_hi_nn : 0 ≤ 2 * newtonCubicPoly b₀ * newtonCubicPoly b₁ /
      (newtonCubicPoly a₀ - newtonCubicPoly b₁) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hy₀_pos.le.trans (hy₀_lo.trans hy₀_hi)))
      (hy₁_nn.trans hy₁_hi)) (sq_nonneg _)
  have t1l := mul_le_mul hwL.1 hn0.1 hn₀_nn (hwL_nn.trans hwL.1)
  have t2l := mul_le_mul hwR.1 hn1.1 hn₁_nn (hwR_nn.trans hwR.1)
  have t3h := mul_le_mul hwS.2 hs.2 (hs_nn.trans hs.1) hwS_hi_nn
  have t1h := mul_le_mul hwL.2 hn0.2 (hn₀_nn.trans hn0.1) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have t2h := mul_le_mul hwR.2 hn1.2 (hn₁_nn.trans hn1.1) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have t3l := mul_le_mul hwS.1 hs.1 hs_nn (hwS_nn.trans hwS.1)
  exact ⟨by linarith only [hlo, t1l, t2l, t3h], by linarith only [hhi, t1h, t2h, t3l]⟩

private lemma iciOrbit_newtonCubic_three_bounds :
    (3602170949813 : ℚ) / 10 ^ 12 ≤ iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 3 ∧
      iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 3 ≤
        (3602170949814 : ℚ) / 10 ^ 12 := by
  rw [iciOrbit_newtonCubic_three]; constructor <;> norm_num

private lemma iciOrbit_newtonCubic_four_bounds :
    (2547482992330 : ℚ) / 10 ^ 12 ≤ iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 4 ∧
      iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 4 ≤
        (2547482992337 : ℚ) / 10 ^ 12 := by
  rw [iciOrbit_succ_succ, iciOrbit_newtonCubic_two]
  exact iciStep_newtonCubic_interval iciOrbit_newtonCubic_three_bounds ⟨le_rfl, le_rfl⟩
    (by norm_num [newtonCubicPoly_def, newtonCubicDeriv_def])

private lemma iciOrbit_newtonCubic_five_bounds :
    (213313913804 : ℚ) / 10 ^ 11 ≤ iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 5 ∧
      iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 5 ≤
        (213313913817 : ℚ) / 10 ^ 11 := by
  rw [iciOrbit_succ_succ]
  exact iciStep_newtonCubic_interval iciOrbit_newtonCubic_four_bounds
    iciOrbit_newtonCubic_three_bounds (by norm_num [newtonCubicPoly_def, newtonCubicDeriv_def])

private lemma iciOrbit_newtonCubic_six_bounds :
    (20946539355 : ℚ) / 10 ^ 10 ≤ iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 6 ∧
      iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 6 ≤ (20946539388 : ℚ) / 10 ^ 10 := by
  rw [iciOrbit_succ_succ]
  exact iciStep_newtonCubic_interval iciOrbit_newtonCubic_five_bounds
    iciOrbit_newtonCubic_four_bounds (by norm_num [newtonCubicPoly_def, newtonCubicDeriv_def])

private def newtonCubicErrQuot (r e₀ e₁ : ℝ) : ℝ :=
  (120 * r - 810 * r ^ 5 + 810 * r ^ 7) +
    (48 + 36 * r ^ 2 - 1566 * r ^ 4 + 2106 * r ^ 6) * (e₀ + e₁) +
    (-48 * r - 1152 * r ^ 3 + 2322 * r ^ 5) * (e₀ ^ 2 + e₁ ^ 2) +
    (156 * r - 2466 * r ^ 3 + 4806 * r ^ 5) * (e₀ * e₁) +
    (-24 - 414 * r ^ 2 + 1404 * r ^ 4) * (e₀ ^ 3 + e₁ ^ 3) +
    (24 - 1386 * r ^ 2 + 4536 * r ^ 4) * (e₀ ^ 2 * e₁ + e₀ * e₁ ^ 2) +
    (-60 * r + 495 * r ^ 3) * (e₀ ^ 4 + e₁ ^ 4) +
    (-378 * r + 2268 * r ^ 3) * (e₀ ^ 3 * e₁ + e₀ * e₁ ^ 3) +
    (-474 * r + 3519 * r ^ 3) * (e₀ ^ 2 * e₁ ^ 2) + 99 * r ^ 2 * (e₀ ^ 5 + e₁ ^ 5) +
    (-40 + 627 * r ^ 2) * (e₀ ^ 4 * e₁ + e₀ * e₁ ^ 4) +
    (-60 + 1359 * r ^ 2) * (e₀ ^ 3 * e₁ ^ 2 + e₀ ^ 2 * e₁ ^ 3) +
    9 * r * (e₀ ^ 6 + e₁ ^ 6) + 93 * r * (e₀ ^ 5 * e₁ + e₀ * e₁ ^ 5) +
    252 * r * (e₀ ^ 4 * e₁ ^ 2 + e₀ ^ 2 * e₁ ^ 4) + 369 * r * (e₀ ^ 3 * e₁ ^ 3) +
    6 * (e₀ ^ 6 * e₁ + e₀ * e₁ ^ 6) + 18 * (e₀ ^ 5 * e₁ ^ 2 + e₀ ^ 2 * e₁ ^ 5) +
    36 * (e₀ ^ 4 * e₁ ^ 3 + e₀ ^ 3 * e₁ ^ 4)

private lemma iciStep_newtonCubic_sub_root_eq {r x₀ x₁ : ℝ}
    (hr : newtonCubicPoly r = 0) (hx : x₀ ≠ x₁)
    (hfp₀ : newtonCubicDeriv x₀ ≠ 0) (hfp₁ : newtonCubicDeriv x₁ ≠ 0)
    (hs₁ : (x₁ - r) ^ 2 + (x₁ - r) * (x₀ - r) + (x₀ - r) ^ 2 +
      3 * r * ((x₁ - r) + (x₀ - r)) + 3 * r ^ 2 - 2 ≠ 0) :
    iciStep newtonCubicPoly newtonCubicDeriv x₀ x₁ - r =
      (x₀ - r) ^ 2 * (x₁ - r) ^ 2 * newtonCubicErrQuot r (x₀ - r) (x₁ - r) /
        (((x₁ - r) ^ 2 + (x₁ - r) * (x₀ - r) + (x₀ - r) ^ 2 +
          3 * r * ((x₁ - r) + (x₀ - r)) + 3 * r ^ 2 - 2) ^ 3 *
          newtonCubicDeriv x₀ * newtonCubicDeriv x₁) := by
  set e₀ : ℝ := x₀ - r; set e₁ : ℝ := x₁ - r
  have hx₀ : x₀ = r + e₀ := by ring
  have hx₁ : x₁ = r + e₁ := by ring
  have hr3 : r ^ 3 = 2 * r + 5 := by have h := hr; rw [newtonCubicPoly_def] at h; linarith only [h]
  have he : e₁ - e₀ ≠ 0 := fun h ↦ hx (by linarith only [h])
  set d₀ : ℝ := e₀ ^ 2 + 3 * r * e₀ + 3 * r ^ 2 - 2
  set d₁ : ℝ := e₁ ^ 2 + 3 * r * e₁ + 3 * r ^ 2 - 2
  set s₁ : ℝ := e₁ ^ 2 + e₁ * e₀ + e₀ ^ 2 + 3 * r * (e₁ + e₀) + 3 * r ^ 2 - 2
  have hfp₀' : newtonCubicDeriv (r + e₀) ≠ 0 := hx₀ ▸ hfp₀
  have hfp₁' : newtonCubicDeriv (r + e₁) ≠ 0 := hx₁ ▸ hfp₁
  have hy₀ : newtonCubicPoly x₀ = e₀ * d₀ := by
    rw [hx₀, newtonCubicPoly_def]; dsimp only [d₀]; linear_combination hr3
  have hy₁ : newtonCubicPoly x₁ = e₁ * d₁ := by
    rw [hx₁, newtonCubicPoly_def]; dsimp only [d₁]; linear_combination hr3
  have hy_diff1 : newtonCubicPoly x₁ - newtonCubicPoly x₀ = (e₁ - e₀) * s₁ := by
    rw [hy₀, hy₁]; dsimp only [d₀, d₁, s₁]; ring
  have hy_diff0 : newtonCubicPoly x₀ - newtonCubicPoly x₁ = -((e₁ - e₀) * s₁) := by
    rw [← hy_diff1]; ring
  rw [iciStep_eq_explicit]; dsimp only; rw [hy_diff0, hy_diff1, hy₀, hy₁, hx₀, hx₁]
  field_simp [he, hs₁, hfp₀', hfp₁']
  dsimp only [d₀, d₁, s₁]
  rw [newtonCubicDeriv_def, newtonCubicDeriv_def, newtonCubicErrQuot]; ring

private lemma abs_pow_mul_pow_le {e₀ e₁ M : ℝ} (hM : 0 ≤ M)
    (he₀ : |e₀| ≤ M) (he₁ : |e₁| ≤ M) (p q : ℕ) : |e₀ ^ p * e₁ ^ q| ≤ M ^ (p + q) := by
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he₀ p)
    (pow_le_pow_left₀ (abs_nonneg _) he₁ q) (by positivity) (by positivity)

private lemma abs_symm_bound (c C : ℝ) {e₀ e₁ M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : -C ≤ c ∧ c ≤ C) (he₀ : |e₀| ≤ M) (he₁ : |e₁| ≤ M) (p q : ℕ) :
    |c * (e₀ ^ p * e₁ ^ q + e₀ ^ q * e₁ ^ p)| ≤ C * (2 * M ^ (p + q)) := by
  rw [abs_mul]
  refine mul_le_mul (abs_le.mpr hc) ((abs_add_le _ _).trans ?_) (by positivity) hC
  have h1 := abs_pow_mul_pow_le hM he₀ he₁ p q
  have h2 := abs_pow_mul_pow_le hM he₀ he₁ q p
  rw [add_comm q p] at h2; linarith only [h1, h2]

private lemma abs_pow_add_bound (c C : ℝ) {e₀ e₁ M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : -C ≤ c ∧ c ≤ C) (he₀ : |e₀| ≤ M) (he₁ : |e₁| ≤ M) (p : ℕ) :
    |c * (e₀ ^ p + e₁ ^ p)| ≤ C * (2 * M ^ p) := by
  simpa using abs_symm_bound c C hC hM hc he₀ he₁ p 0

private lemma abs_symm_one_bound (c C : ℝ) {e₀ e₁ M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : -C ≤ c ∧ c ≤ C) (he₀ : |e₀| ≤ M) (he₁ : |e₁| ≤ M) (p : ℕ) :
    |c * (e₀ ^ p * e₁ + e₀ * e₁ ^ p)| ≤ C * (2 * M ^ (p + 1)) := by
  simpa using abs_symm_bound c C hC hM hc he₀ he₁ p 1

private lemma abs_newtonCubicErrQuot_le {r e₀ e₁ : ℝ}
    (hr_lo : (20945514 : ℝ) / 10 ^ 7 ≤ r) (hr_hi : r ≤ (20945515 : ℝ) / 10 ^ 7)
    (he₀ : |e₀| ≤ (39 : ℝ) / 1000) (he₁ : |e₁| ≤ (39 : ℝ) / 1000)
    (hesum : |e₀ + e₁| ≤ (39 : ℝ) / 1000) :
    |newtonCubicErrQuot r e₀ e₁| ≤ 117500 := by
  have hr_nn : 0 ≤ r := by linarith only [hr_lo]
  have hM : (0 : ℝ) ≤ 39 / 1000 := by norm_num
  have hrpow : ∀ k : ℕ,
      (20945514 / 10 ^ 7 : ℝ) ^ k ≤ r ^ k ∧ r ^ k ≤ (20945515 / 10 ^ 7 : ℝ) ^ k :=
    fun k ↦ ⟨by gcongr, by gcongr⟩
  have h2 := hrpow 2; have h3 := hrpow 3; have h4 := hrpow 4
  have h5 := hrpow 5; have h6 := hrpow 6; have h7 := hrpow 7
  have c0 : |120 * r - 810 * r ^ 5 + 810 * r ^ 7| ≤ 110900 := abs_le.mpr
    ⟨by linarith only [hr_lo, h5.2, h7.1], by linarith only [hr_hi, h5.1, h7.2]⟩
  have t1 : |(48 + 36 * r ^ 2 - 1566 * r ^ 4 + 2106 * r ^ 6) * (e₀ + e₁)| ≤
      148000 * (39 / 1000) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith only [h2.1, h4.2, h6.1],
      by linarith only [h2.2, h4.1, h6.2]⟩) hesum (by positivity) (by positivity)
  have t20 := abs_pow_add_bound (-48 * r - 1152 * r ^ 3 + 2322 * r ^ 5) 83000 (by norm_num) hM
    ⟨by linarith only [hr_hi, h3.2, h5.1], by linarith only [hr_lo, h3.1, h5.2]⟩ he₀ he₁ 2
  have t11 : |(156 * r - 2466 * r ^ 3 + 4806 * r ^ 5) * (e₀ * e₁)| ≤
      172000 * (39 / 1000) ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith only [hr_lo, h3.2, h5.1],
      by linarith only [hr_hi, h3.1, h5.2]⟩)
      (by simpa using abs_pow_mul_pow_le hM he₀ he₁ 1 1) (by positivity) (by positivity)
  have t30 := abs_pow_add_bound (-24 - 414 * r ^ 2 + 1404 * r ^ 4) 25200 (by norm_num) hM
    ⟨by linarith only [h2.2, h4.1], by linarith only [h2.1, h4.2]⟩ he₀ he₁ 3
  have t21 := abs_symm_one_bound (24 - 1386 * r ^ 2 + 4536 * r ^ 4) 81300 (by norm_num) hM
    ⟨by linarith only [h2.2, h4.1], by linarith only [h2.1, h4.2]⟩ he₀ he₁ 2
  have t40 := abs_pow_add_bound (-60 * r + 495 * r ^ 3) 4500 (by norm_num) hM
    ⟨by linarith only [hr_hi, h3.1], by linarith only [hr_lo, h3.2]⟩ he₀ he₁ 4
  have t31 := abs_symm_one_bound (-378 * r + 2268 * r ^ 3) 20100 (by norm_num) hM
    ⟨by linarith only [hr_hi, h3.1], by linarith only [hr_lo, h3.2]⟩ he₀ he₁ 3
  have t22 : |(-474 * r + 3519 * r ^ 3) * (e₀ ^ 2 * e₁ ^ 2)| ≤ 31400 * (39 / 1000) ^ 4 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith only [hr_hi, h3.1], by linarith only [hr_lo, h3.2]⟩)
      (abs_pow_mul_pow_le hM he₀ he₁ 2 2) (by positivity) (by positivity)
  have t50 := abs_pow_add_bound (99 * r ^ 2) 440 (by norm_num) hM
    ⟨by linarith only [h2.1], by linarith only [h2.2]⟩ he₀ he₁ 5
  have t41 := abs_symm_one_bound (-40 + 627 * r ^ 2) 2730 (by norm_num) hM
    ⟨by linarith only [h2.1], by linarith only [h2.2]⟩ he₀ he₁ 4
  have t32 := abs_symm_bound (-60 + 1359 * r ^ 2) 5940 (by norm_num) hM
    ⟨by linarith only [h2.1], by linarith only [h2.2]⟩ he₀ he₁ 3 2
  have t60 := abs_pow_add_bound (9 * r) 19 (by norm_num) hM
    ⟨by linarith only [hr_lo], by linarith only [hr_hi]⟩ he₀ he₁ 6
  have t51 := abs_symm_one_bound (93 * r) 196 (by norm_num) hM
    ⟨by linarith only [hr_lo], by linarith only [hr_hi]⟩ he₀ he₁ 5
  have t42 := abs_symm_bound (252 * r) 530 (by norm_num) hM
    ⟨by linarith only [hr_lo], by linarith only [hr_hi]⟩ he₀ he₁ 4 2
  have t33 : |369 * r * (e₀ ^ 3 * e₁ ^ 3)| ≤ 775 * (39 / 1000) ^ 6 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith only [hr_lo], by linarith only [hr_hi]⟩)
      (abs_pow_mul_pow_le hM he₀ he₁ 3 3) (by positivity) (by positivity)
  have t61 := abs_symm_one_bound 6 6 (by norm_num) hM ⟨by norm_num, by norm_num⟩ he₀ he₁ 6
  have t52 := abs_symm_bound 18 18 (by norm_num) hM ⟨by norm_num, by norm_num⟩ he₀ he₁ 5 2
  have t43 := abs_symm_bound 36 36 (by norm_num) hM ⟨by norm_num, by norm_num⟩ he₀ he₁ 4 3
  rw [newtonCubicErrQuot]
  have htri : ∀ a b A B : ℝ, |a| ≤ A → |b| ≤ B → |a + b| ≤ A + B :=
    fun a b A B ha hb ↦ (abs_add_le a b).trans (add_le_add ha hb)
  refine (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _
    (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _
    (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _
    (htri _ _ _ _ (htri _ _ _ _ (htri _ _ _ _ c0 t1) t20) t11) t30) t21)
    t40) t31) t22) t50) t41) t32) t60) t51) t42) t33) t61) t52) t43).trans ?_
  norm_num

private lemma abs_iciStep_newtonCubic_sub_root_le {r x₀ x₁ : ℝ}
    (hr_mem : r ∈ Set.Ioo (2 : ℝ) 3) (hr_zero : newtonCubicPoly r = 0) (hx : x₀ ≠ x₁)
    (hx₀ : |x₀ - r| ≤ (39 : ℝ) / 1000) (hx₁ : |x₁ - r| ≤ (39 : ℝ) / 1000)
    (hx₀1 : |x₀ - r + (x₁ - r)| ≤ (39 : ℝ) / 1000)
    (hx₀_ge : (2094 : ℝ) / 1000 ≤ x₀) (hx₁_ge : (2094 : ℝ) / 1000 ≤ x₁)
    (hs₁_ge : (1116 : ℝ) / 100 ≤ (x₁ - r) ^ 2 + (x₁ - r) * (x₀ - r) + (x₀ - r) ^ 2 +
      3 * r * ((x₁ - r) + (x₀ - r)) + 3 * r ^ 2 - 2) :
    |iciStep newtonCubicPoly newtonCubicDeriv x₀ x₁ - r| ≤
      (68 : ℝ) / 100 * (x₀ - r) ^ 2 * (x₁ - r) ^ 2 := by
  obtain ⟨hr_lo, hr_hi⟩ := newtonCubic_root_tight_bounds hr_mem hr_zero
  have hfp₀ : newtonCubicDeriv x₀ ≠ 0 := by rw [newtonCubicDeriv_def]; nlinarith only [hx₀_ge]
  have hfp₁ : newtonCubicDeriv x₁ ≠ 0 := by rw [newtonCubicDeriv_def]; nlinarith only [hx₁_ge]
  set s₁ : ℝ := (x₁ - r) ^ 2 + (x₁ - r) * (x₀ - r) + (x₀ - r) ^ 2 +
    3 * r * ((x₁ - r) + (x₀ - r)) + 3 * r ^ 2 - 2
  rw [iciStep_newtonCubic_sub_root_eq hr_zero hx hfp₀ hfp₁ (by linarith only [hs₁_ge])]
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow]
  have hq := abs_newtonCubicErrQuot_le hr_lo.le hr_hi.le hx₀ hx₁ hx₀1
  have hfp₀_ge : (1115 : ℝ) / 100 ≤ newtonCubicDeriv x₀ := by
    rw [newtonCubicDeriv_def]; nlinarith only [hx₀_ge]
  have hfp₁_ge : (1115 : ℝ) / 100 ≤ newtonCubicDeriv x₁ := by
    rw [newtonCubicDeriv_def]; nlinarith only [hx₁_ge]
  have hs₁_3 : (1116 / 100 : ℝ) ^ 3 ≤ s₁ ^ 3 := by gcongr
  have hden_ge : (1116 / 100 : ℝ) ^ 3 * (1115 / 100) * (1115 / 100) ≤
      |s₁ ^ 3 * newtonCubicDeriv x₀ * newtonCubicDeriv x₁| := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul hs₁_3 hfp₀_ge (by positivity) (by positivity))
      hfp₁_ge (by positivity) (by positivity)
  have hdiv : |x₀ - r| ^ 2 * |x₁ - r| ^ 2 * |newtonCubicErrQuot r (x₀ - r) (x₁ - r)| /
      |s₁ ^ 3 * newtonCubicDeriv x₀ * newtonCubicDeriv x₁| ≤
      |x₀ - r| ^ 2 * |x₁ - r| ^ 2 * 117500 /
        ((1116 / 100 : ℝ) ^ 3 * (1115 / 100) * (1115 / 100)) := by gcongr
  have hrew : |x₀ - r| ^ 2 * |x₁ - r| ^ 2 * 117500 /
      ((1116 / 100 : ℝ) ^ 3 * (1115 / 100) * (1115 / 100)) =
      ((117500 : ℝ) / ((1116 / 100 : ℝ) ^ 3 * (1115 / 100) * (1115 / 100))) *
        ((x₀ - r) ^ 2 * (x₁ - r) ^ 2) := by rw [sq_abs, sq_abs]; ring
  refine hdiv.trans ?_
  rw [hrew]
  have hconst : (117500 : ℝ) / ((1116 / 100 : ℝ) ^ 3 * (1115 / 100) * (1115 / 100)) ≤
      68 / 100 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hconst
    (mul_nonneg (sq_nonneg (x₀ - r)) (sq_nonneg (x₁ - r)))
  linarith only [hmul]

private lemma iciOrbit_cast_rat_eq (n : ℕ) :
    ((iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) n : ℚ) : ℝ) =
      iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℝ) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [iciOrbit_one, newtonScalarStep_apply, newtonCubicPoly_def, newtonCubicDeriv_def]
    push_cast; ring
  | more n ih0 ih1 =>
    simp only [iciOrbit_succ_succ, iciStep_def, iciWeightLeft_def,
      iciWeightRight_def, iciWeightSecant_def, newtonScalarStep_apply, secantScalarStep_apply,
      newtonCubicPoly_def, newtonCubicDeriv_def]
    push_cast; rw [ih0, ih1]

private lemma iciOrbit_rat_bounds_of_rat {n : ℕ} {lo hi : ℚ}
    (h : lo ≤ iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) n ∧
      iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) n ≤ hi) :
    (lo : ℝ) ≤ iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℝ) n ∧
      iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℝ) n ≤ (hi : ℝ) := by
  rw [← iciOrbit_cast_rat_eq n]; exact ⟨Rat.cast_le.mpr h.1, Rat.cast_le.mpr h.2⟩

private lemma abs_iciStep_newtonCubic_err_of_bounds {r x₀ x₁ : ℝ} (E₀ E₁ B : ℝ)
    (hr_mem : r ∈ Set.Ioo (2 : ℝ) 3) (hr_zero : newtonCubicPoly r = 0) (hx : x₀ ≠ x₁)
    (hx₀_ge : (2094 : ℝ) / 1000 ≤ x₀) (hx₁_ge : (2094 : ℝ) / 1000 ≤ x₁)
    (he₀ : |x₀ - r| ≤ E₀) (he₁ : |x₁ - r| ≤ E₁)
    (hE₀ : E₀ ≤ (39 : ℝ) / 1000) (hE₁ : E₁ ≤ (39 : ℝ) / 1000) (hsum : E₀ + E₁ ≤ (39 : ℝ) / 1000)
    (hs₁ : (1116 : ℝ) / 100 ≤ (x₁ - r) ^ 2 + (x₁ - r) * (x₀ - r) + (x₀ - r) ^ 2 +
      3 * r * ((x₁ - r) + (x₀ - r)) + 3 * r ^ 2 - 2)
    (hB : (68 : ℝ) / 100 * E₀ ^ 2 * E₁ ^ 2 ≤ B) :
    |iciStep newtonCubicPoly newtonCubicDeriv x₀ x₁ - r| ≤ B := by
  have h01 : |x₀ - r + (x₁ - r)| ≤ (39 : ℝ) / 1000 :=
    (abs_add_le _ _).trans ((add_le_add he₀ he₁).trans hsum)
  have hbound := abs_iciStep_newtonCubic_sub_root_le hr_mem hr_zero hx
    (he₀.trans hE₀) (he₁.trans hE₁) h01 hx₀_ge hx₁_ge hs₁
  have hsq₀ : (x₀ - r) ^ 2 ≤ E₀ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he₀ 2
  have hsq₁ : (x₁ - r) ^ 2 ≤ E₁ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he₁ 2
  have hmul : (68 : ℝ) / 100 * (x₀ - r) ^ 2 * (x₁ - r) ^ 2 ≤
      (68 : ℝ) / 100 * E₀ ^ 2 * E₁ ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsq₀ (by norm_num)) hsq₁ (by positivity) (by positivity)
  exact (hbound.trans hmul).trans hB

private lemma iciOrbit_newtonCubic_seven_root_err {r : ℝ}
    (hr_mem : r ∈ Set.Ioo (2 : ℝ) 3) (hr_zero : newtonCubicPoly r = 0) :
    |((iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 7 : ℚ) : ℝ) - r| ≤
      (1074 : ℝ) / 10 ^ 14 := by
  rw [iciOrbit_cast_rat_eq 7, iciOrbit_succ_succ]
  obtain ⟨hr_lo, hr_hi⟩ := newtonCubic_root_tight_bounds hr_mem hr_zero
  obtain ⟨hx5_lo, hx5_hi⟩ := iciOrbit_rat_bounds_of_rat iciOrbit_newtonCubic_five_bounds
  obtain ⟨hx6_lo, hx6_hi⟩ := iciOrbit_rat_bounds_of_rat iciOrbit_newtonCubic_six_bounds
  push_cast at hx5_lo hx5_hi hx6_lo hx6_hi
  set x₅ : ℝ := iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℝ) 5
  set x₆ : ℝ := iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℝ) 6
  have hx56_ne : x₅ ≠ x₆ := by intro h; rw [h] at hx5_lo; linarith only [hx5_lo, hx6_hi]
  have he5_pos : 0 ≤ x₅ - r := by linarith only [hx5_lo, hr_hi]
  have he5_le : x₅ - r ≤ (38588 : ℝ) / 10 ^ 6 := by linarith only [hx5_hi, hr_lo]
  have he6_pos : 0 ≤ x₆ - r := by linarith only [hx6_lo, hr_hi]
  have he6_le : x₆ - r ≤ (10296 : ℝ) / 10 ^ 8 := by linarith only [hx6_hi, hr_lo]
  have hs₁_ge : (1116 : ℝ) / 100 ≤ (x₆ - r) ^ 2 + (x₆ - r) * (x₅ - r) + (x₅ - r) ^ 2 +
      3 * r * ((x₆ - r) + (x₅ - r)) + 3 * r ^ 2 - 2 := by
    have hmul := mul_nonneg he6_pos he5_pos
    have h3r := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (by linarith only [hr_lo]))
      (add_nonneg he6_pos he5_pos)
    have hr2 : (20945514 / 10 ^ 7 : ℝ) ^ 2 ≤ r ^ 2 := by gcongr
    linarith only [sq_nonneg (x₆ - r), sq_nonneg (x₅ - r), hmul, h3r, hr2]
  exact abs_iciStep_newtonCubic_err_of_bounds ((38588 : ℝ) / 10 ^ 6)
    ((10296 : ℝ) / 10 ^ 8) ((1074 : ℝ) / 10 ^ 14) hr_mem hr_zero hx56_ne
    (by linarith only [hx5_lo]) (by linarith only [hx6_lo])
    (by rw [abs_of_nonneg he5_pos]; exact he5_le) (by rw [abs_of_nonneg he6_pos]; exact he6_le)
    (by norm_num) (by norm_num) (by norm_num) hs₁_ge (by norm_num)

/-- Root approximation accuracy at iterate `x₇` (`6` ICI steps after the initial Newton step):
`|x₇ - r| < 1 / 10 ^ 10` (over `10` decimal digits of accuracy). -/
theorem iciOrbit_newtonCubic_seven_accuracy {r : ℝ}
    (hr_mem : r ∈ Set.Ioo (2 : ℝ) 3) (hr_zero : newtonCubicPoly r = 0) :
    |((iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 7 : ℚ) : ℝ) - r| < (1 : ℝ) / 10 ^ 10 :=
  (iciOrbit_newtonCubic_seven_root_err hr_mem hr_zero).trans_lt (by norm_num)

private lemma abs_newtonCubicPoly_le_of_root {r x : ℝ}
    (hr_mem : r ∈ Set.Ioo (2 : ℝ) 3) (hr_zero : newtonCubicPoly r = 0)
    (hx : |x - r| ≤ (1 : ℝ) / 100) :
    |newtonCubicPoly x| ≤ 12 * |x - r| := by
  obtain ⟨-, hr_hi⟩ := newtonCubic_root_tight_bounds hr_mem hr_zero
  have hfac : newtonCubicPoly x =
      (x - r) * ((x - r) ^ 2 + 3 * r * (x - r) + 3 * r ^ 2 - 2) := by
    have h := hr_zero; simp only [newtonCubicPoly_def] at h ⊢; linear_combination h
  rw [hfac, abs_mul]
  have hq : |(x - r) ^ 2 + 3 * r * (x - r) + 3 * r ^ 2 - 2| ≤ 12 := by
    have h1 : |(x - r) ^ 2| ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h2 : |3 * r * (x - r)| ≤ 3 * (21 / 10) * (1 / 100) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (by linarith only [hr_mem.1])]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hr_hi]) (by norm_num)) hx
        (abs_nonneg _) (by norm_num)
    have h3 : |3 * r ^ 2 - 2| ≤ 3 * (21 / 10) ^ 2 - 2 := by
      rw [abs_of_nonneg (by nlinarith only [hr_mem.1])]
      have hr21 : r ≤ 21 / 10 := by linarith only [hr_hi]
      nlinarith only [hr_mem.1, hr21]
    have hadd := abs_add_three ((x - r) ^ 2) (3 * r * (x - r)) (3 * r ^ 2 - 2)
    have heq : (x - r) ^ 2 + 3 * r * (x - r) + (3 * r ^ 2 - 2) =
        (x - r) ^ 2 + 3 * r * (x - r) + 3 * r ^ 2 - 2 := by ring
    rw [heq] at hadd; linarith only [hadd, h1, h2, h3]
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

private lemma iciOrbit_newtonCubic_residual_lt {n : ℕ} {B : ℝ} {R : ℚ}
    (hB : B ≤ (1 : ℝ) / 100) (hBR : 12 * B < (R : ℝ))
    (herr : ∀ r : ℝ, r ∈ Set.Ioo (2 : ℝ) 3 → newtonCubicPoly r = 0 →
      |((iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) n : ℚ) : ℝ) - r| ≤ B) :
    |newtonCubicPoly (iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) n)| < R := by
  obtain ⟨r, ⟨hr_mem, hr_zero, _⟩, _⟩ := existsUnique_newtonCubic_real_root
  have hacc := herr r hr_mem hr_zero
  have hres := abs_newtonCubicPoly_le_of_root hr_mem hr_zero (hacc.trans hB)
  have hreal :
      |newtonCubicPoly ((iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) n : ℚ) : ℝ)| <
        (R : ℝ) :=
    (hres.trans (mul_le_mul_of_nonneg_left hacc (by norm_num))).trans_lt hBR
  have hcast :
      ((|newtonCubicPoly (iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) n)| : ℚ) : ℝ) =
        |newtonCubicPoly ((iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) n : ℚ) : ℝ)| := by
    simp only [newtonCubicPoly_def]; push_cast; rfl
  exact Rat.cast_lt.mp (hcast ▸ hreal)

/-- Rational residual bound `|newtonCubicPoly x₇| < 1 / 10 ^ 9` after `6` ICI steps. -/
theorem iciOrbit_newtonCubic_seven_residual :
    |newtonCubicPoly (iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 7)| < (1 : ℚ) / 10 ^ 9 :=
  iciOrbit_newtonCubic_residual_lt (by norm_num) (by norm_num)
    (fun _ hm hz ↦ iciOrbit_newtonCubic_seven_root_err hm hz)

private lemma iciOrbit_newtonCubic_eight_root_err {r : ℝ}
    (hr_mem : r ∈ Set.Ioo (2 : ℝ) 3) (hr_zero : newtonCubicPoly r = 0) :
    |((iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 8 : ℚ) : ℝ) - r| ≤
      (832 : ℝ) / 10 ^ 33 := by
  rw [iciOrbit_cast_rat_eq 8, iciOrbit_succ_succ]
  obtain ⟨hr_lo, hr_hi⟩ := newtonCubic_root_tight_bounds hr_mem hr_zero
  obtain ⟨hx6_lo, hx6_hi⟩ := iciOrbit_rat_bounds_of_rat iciOrbit_newtonCubic_six_bounds
  push_cast at hx6_lo hx6_hi
  have hx7_err := iciOrbit_newtonCubic_seven_root_err hr_mem hr_zero
  rw [iciOrbit_cast_rat_eq 7] at hx7_err
  set x₆ : ℝ := iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℝ) 6
  set x₇ : ℝ := iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℝ) 7
  have hx7_sub := abs_sub_le_iff.mp hx7_err
  have hx67_ne : x₆ ≠ x₇ := by intro h; rw [h] at hx6_lo; linarith only [hx6_lo, hr_hi, hx7_sub.1]
  have he6_pos : 0 ≤ x₆ - r := by linarith only [hx6_lo, hr_hi]
  have he6_le : x₆ - r ≤ (10296 : ℝ) / 10 ^ 8 := by linarith only [hx6_hi, hr_lo]
  have hs₁_ge : (1116 : ℝ) / 100 ≤ (x₇ - r) ^ 2 + (x₇ - r) * (x₆ - r) + (x₆ - r) ^ 2 +
      3 * r * ((x₇ - r) + (x₆ - r)) + 3 * r ^ 2 - 2 := by
    have h7l : -((1074 : ℝ) / 10 ^ 14) ≤ x₇ - r := (abs_le.mp hx7_err).1
    have hprod : -((10296 : ℝ) / 10 ^ 8 * ((1074 : ℝ) / 10 ^ 14)) ≤ (x₇ - r) * (x₆ - r) := by
      nlinarith only [h7l, he6_pos, he6_le]
    have h3r : -((3 : ℝ) * (21 / 10) * ((1074 : ℝ) / 10 ^ 14)) ≤
        3 * r * ((x₇ - r) + (x₆ - r)) := by
      nlinarith only [hr_lo, hr_hi, h7l, he6_pos]
    have hr2 : (20945514 / 10 ^ 7 : ℝ) ^ 2 ≤ r ^ 2 := by gcongr
    linarith only [sq_nonneg (x₇ - r), sq_nonneg (x₆ - r), hprod, h3r, hr2]
  exact abs_iciStep_newtonCubic_err_of_bounds ((10296 : ℝ) / 10 ^ 8)
    ((1074 : ℝ) / 10 ^ 14) ((832 : ℝ) / 10 ^ 33) hr_mem hr_zero hx67_ne
    (by linarith only [hx6_lo]) (by linarith only [hr_lo, hx7_sub.2])
    (by rw [abs_of_nonneg he6_pos]; exact he6_le) hx7_err
    (by norm_num) (by norm_num) (by norm_num) hs₁_ge (by norm_num)

/-- Root approximation accuracy at iterate `x₈` (`7` ICI steps after the initial Newton step):
`|x₈ - r| < 1 / 10 ^ 29` (achieving over `29` decimal digits of accuracy after `7` ICI steps). -/
theorem iciOrbit_newtonCubic_eight_accuracy {r : ℝ}
    (hr_mem : r ∈ Set.Ioo (2 : ℝ) 3) (hr_zero : newtonCubicPoly r = 0) :
    |((iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 8 : ℚ) : ℝ) - r| < (1 : ℝ) / 10 ^ 29 :=
  (iciOrbit_newtonCubic_eight_root_err hr_mem hr_zero).trans_lt (by norm_num)

/-- Rational residual bound `|newtonCubicPoly x₈| < 1 / 10 ^ 29` after `7` ICI steps. -/
theorem iciOrbit_newtonCubic_eight_residual :
    |newtonCubicPoly (iciOrbit newtonCubicPoly newtonCubicDeriv (1 : ℚ) 8)| <
      (1 : ℚ) / 10 ^ 29 :=
  iciOrbit_newtonCubic_residual_lt (by norm_num) (by norm_num)
    (fun _ hm hz ↦ iciOrbit_newtonCubic_eight_root_err hm hz)

end NewtonCubicBenchmark

end Papers.arxiv_2007_06571
