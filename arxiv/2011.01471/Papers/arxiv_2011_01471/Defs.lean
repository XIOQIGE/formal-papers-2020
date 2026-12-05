module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Kumar Das, "New multi-hump exact
   solitons of a coupled Korteweg-de-Vries system with conformable derivative describing shallow
   water waves via RCAM", arXiv:2011.01471, https://arxiv.org/abs/2011.01471v1, DOI:
   https://doi.org/10.1088/1402-4896/abb738. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import PaperLib.Analysis.FractionalCalculus.WeightedConformable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Conformable Coupled KdV Multi-Hump Solitons (`arXiv:2011.01471`)

Defines the conformable coupled Korteweg-de Vries (KdV) PDE system (Eq. `(3)` / ),
its classical Hirota-Satsuma specialization at `α = β = 1`, the conformable traveling-wave
coordinate `\xi(x, t)`, the reduced third-order coupled ODE system with wave parameters
`\lambda_1, \lambda_2`, the modified
rapidly convergent approximation method (RCAM) exponential differential and integral operators
(-), Adomian polynomials, the explicit
generating functions (-), the closed-form multi-hump exact
soliton solutions (-), and the twelve boundedness parameter
regimes of Theorems 5.1 and 5.2.

Canonical Khalil conformable derivatives (`conformableDeriv`, `HasConformableDerivAt`,
`ConformableDifferentiableAt`, `iteratedConformableDeriv`) and right-hand boundary limits at
`t = 0` (`FractionalCalculus.HasWeightedConformableDerivAtZero`,
`FractionalCalculus.weightedConformableDerivAtZero`) are reused directly from `PaperLib`.
-/

namespace Papers.arxiv_2011_01471

public section

open Filter Set

/-! ### 1. Conformable Derivative at Zero (Definition 2.1, Eq. `(4)`) -/

/-- The conformable derivative predicate at `t = 0` (Definition 2.1, ):
`f` is `α`-conformably differentiable on some `(0, a)` with `a > 0` and
`conformableDeriv α f t → f'` as `t → 0⁺`. Reuses `FractionalCalculus` from `PaperLib`. -/
def HasConformableDerivAtZero (α : ℝ) (f : ℝ → ℝ) (f' : ℝ) : Prop :=
  FractionalCalculus.HasWeightedConformableDerivAtZero (fun s ↦ s ^ (1 - α)) f f'

/-- Definitional unfolding of `HasConformableDerivAtZero`. -/
theorem hasConformableDerivAtZero_def (α : ℝ) (f : ℝ → ℝ) (f' : ℝ) :
    HasConformableDerivAtZero α f f' =
      FractionalCalculus.HasWeightedConformableDerivAtZero (fun s ↦ s ^ (1 - α)) f f' := by rfl

/-- Simp characterization of `HasConformableDerivAtZero`. -/
@[simp]
theorem hasConformableDerivAtZero_iff (α : ℝ) (f : ℝ → ℝ) (f' : ℝ) :
    HasConformableDerivAtZero α f f' ↔
      FractionalCalculus.HasWeightedConformableDerivAtZero (fun s ↦ s ^ (1 - α)) f f' := Iff.rfl

/-- The conformable derivative of `f : ℝ → ℝ` at `t = 0` defined via the right-hand limit
`lim_{t → 0⁺} f^{(α)}(t)` (Definition 2.1, ). -/
noncomputable def conformableDerivAtZero (α : ℝ) (f : ℝ → ℝ) : ℝ :=
  FractionalCalculus.weightedConformableDerivAtZero (fun s ↦ s ^ (1 - α)) f

/-- Definitional unfolding of `conformableDerivAtZero`. -/
theorem conformableDerivAtZero_def (α : ℝ) (f : ℝ → ℝ) :
    conformableDerivAtZero α f =
      FractionalCalculus.weightedConformableDerivAtZero (fun s ↦ s ^ (1 - α)) f := by rfl

/-- Evaluation formula for `conformableDerivAtZero`. -/
@[simp]
theorem conformableDerivAtZero_apply (α : ℝ) (f : ℝ → ℝ) :
    conformableDerivAtZero α f =
      FractionalCalculus.weightedConformableDerivAtZero (fun s ↦ s ^ (1 - α)) f := by rfl

/-! ### 2. Coupled Conformable KdV PDE, Classical Limit, and Reduced ODE -/

/-- Pointwise predicate asserting that `(u, v)` satisfies the coupled Korteweg-de Vries system
with space-time conformable derivatives of orders `α, β` (, lines 128-131):
* `u_t^{(β)} + 6 a u u_x^{(α)} - 2 b v v_x^{(α)} + a u_{xxx}^{(α)} = 0`
* `v_t^{(β)} + 3 u v_x^{(α)} + v_{xxx}^{(α)} = 0`
at a point `(x, t)`. -/
def SolvesCoupledConformableKdVAt (a b α β : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  conformableDeriv β (fun s ↦ u x s) t
      + 6 * a * u x t * conformableDeriv α (fun y ↦ u y t) x
      - 2 * b * v x t * conformableDeriv α (fun y ↦ v y t) x
      + a * iteratedConformableDeriv 3 α (fun y ↦ u y t) x = 0 ∧
    conformableDeriv β (fun s ↦ v x s) t
      + 3 * u x t * conformableDeriv α (fun y ↦ v y t) x
      + iteratedConformableDeriv 3 α (fun y ↦ v y t) x = 0

/-- Definitional unfolding of `SolvesCoupledConformableKdVAt`. -/
theorem solvesCoupledConformableKdVAt_def (a b α β : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    SolvesCoupledConformableKdVAt a b α β u v x t =
      (conformableDeriv β (fun s ↦ u x s) t
          + 6 * a * u x t * conformableDeriv α (fun y ↦ u y t) x
          - 2 * b * v x t * conformableDeriv α (fun y ↦ v y t) x
          + a * iteratedConformableDeriv 3 α (fun y ↦ u y t) x = 0 ∧
        conformableDeriv β (fun s ↦ v x s) t
          + 3 * u x t * conformableDeriv α (fun y ↦ v y t) x
          + iteratedConformableDeriv 3 α (fun y ↦ v y t) x = 0) := by rfl

/-- Simp characterization of `SolvesCoupledConformableKdVAt`. -/
@[simp]
theorem solvesCoupledConformableKdVAt_iff (a b α β : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    SolvesCoupledConformableKdVAt a b α β u v x t ↔
      conformableDeriv β (fun s ↦ u x s) t
          + 6 * a * u x t * conformableDeriv α (fun y ↦ u y t) x
          - 2 * b * v x t * conformableDeriv α (fun y ↦ v y t) x
          + a * iteratedConformableDeriv 3 α (fun y ↦ u y t) x = 0 ∧
        conformableDeriv β (fun s ↦ v x s) t
          + 3 * u x t * conformableDeriv α (fun y ↦ v y t) x
          + iteratedConformableDeriv 3 α (fun y ↦ v y t) x = 0 := Iff.rfl

/-- Pointwise predicate asserting that `(u, v)` satisfies the classical Hirota-Satsuma coupled
KdV system (the `α = β = 1` specialization of , line 132) at `(x, t)`. -/
def SolvesClassicalHirotaSatsumaAt (a b : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  deriv (fun s ↦ u x s) t
      + 6 * a * u x t * deriv (fun y ↦ u y t) x
      - 2 * b * v x t * deriv (fun y ↦ v y t) x
      + a * iteratedDeriv 3 (fun y ↦ u y t) x = 0 ∧
    deriv (fun s ↦ v x s) t
      + 3 * u x t * deriv (fun y ↦ v y t) x
      + iteratedDeriv 3 (fun y ↦ v y t) x = 0

/-- Definitional unfolding of `SolvesClassicalHirotaSatsumaAt`. -/
theorem solvesClassicalHirotaSatsumaAt_def (a b : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    SolvesClassicalHirotaSatsumaAt a b u v x t =
      (deriv (fun s ↦ u x s) t
          + 6 * a * u x t * deriv (fun y ↦ u y t) x
          - 2 * b * v x t * deriv (fun y ↦ v y t) x
          + a * iteratedDeriv 3 (fun y ↦ u y t) x = 0 ∧
        deriv (fun s ↦ v x s) t
          + 3 * u x t * deriv (fun y ↦ v y t) x
          + iteratedDeriv 3 (fun y ↦ v y t) x = 0) := by rfl

/-- Simp characterization of `SolvesClassicalHirotaSatsumaAt`. -/
@[simp]
theorem solvesClassicalHirotaSatsumaAt_iff (a b : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    SolvesClassicalHirotaSatsumaAt a b u v x t ↔
      deriv (fun s ↦ u x s) t
          + 6 * a * u x t * deriv (fun y ↦ u y t) x
          - 2 * b * v x t * deriv (fun y ↦ v y t) x
          + a * iteratedDeriv 3 (fun y ↦ u y t) x = 0 ∧
        deriv (fun s ↦ v x s) t
          + 3 * u x t * deriv (fun y ↦ v y t) x
          + iteratedDeriv 3 (fun y ↦ v y t) x = 0 := Iff.rfl

/-- The conformable traveling-wave coordinate (, line 239):
`\xi(x, t) = (k / \alpha) x^\alpha + (c / \beta) t^\beta + \xi_0`. -/
noncomputable def travelingWaveCoord (k c α β ξ₀ x t : ℝ) : ℝ :=
  (k / α) * x ^ α + (c / β) * t ^ β + ξ₀

/-- Definitional unfolding of `travelingWaveCoord`. -/
theorem travelingWaveCoord_def (k c α β ξ₀ x t : ℝ) :
    travelingWaveCoord k c α β ξ₀ x t = (k / α) * x ^ α + (c / β) * t ^ β + ξ₀ := by rfl

/-- Pointwise evaluation formula for `travelingWaveCoord`. -/
@[simp]
theorem travelingWaveCoord_apply (k c α β ξ₀ x t : ℝ) :
    travelingWaveCoord k c α β ξ₀ x t = (k / α) * x ^ α + (c / β) * t ^ β + ξ₀ := by rfl

/-- First characteristic wave parameter `\lambda_1 = \sqrt{-c / (a k^3)}`. -/
noncomputable def lambda1 (a c k : ℝ) : ℝ :=
  Real.sqrt (-(c / (a * k ^ 3)))

/-- Definitional unfolding of `lambda1`. -/
theorem lambda1_def (a c k : ℝ) :
    lambda1 a c k = Real.sqrt (-(c / (a * k ^ 3))) := by rfl

/-- Pointwise evaluation formula for `lambda1`. -/
@[simp]
theorem lambda1_apply (a c k : ℝ) :
    lambda1 a c k = Real.sqrt (-(c / (a * k ^ 3))) := by rfl

/-- Second characteristic wave parameter `\lambda_2 = \sqrt{-c / k^3}`. -/
noncomputable def lambda2 (c k : ℝ) : ℝ :=
  Real.sqrt (-(c / k ^ 3))

/-- Definitional unfolding of `lambda2`. -/
theorem lambda2_def (c k : ℝ) :
    lambda2 c k = Real.sqrt (-(c / k ^ 3)) := by rfl

/-- Pointwise evaluation formula for `lambda2`. -/
@[simp]
theorem lambda2_apply (c k : ℝ) :
    lambda2 c k = Real.sqrt (-(c / k ^ 3)) := by rfl

/-- Pointwise predicate asserting that `(U, V)` satisfies the reduced third-order coupled ODE
system (, lines 245-250) at `\xi`:
* `U'''(\xi) - \lambda_1^2 U'(\xi) + (6 / k^2) U(\xi) U'(\xi) - (2 b / (a k^2)) V(\xi) V'(\xi) = 0`
* `V'''(\xi) - \lambda_2^2 V'(\xi) + (3 / k^2) U(\xi) V'(\xi) = 0`. -/
def SolvesReducedKdVODEAt (a b k l1 l2 : ℝ) (U V : ℝ → ℝ) (ξ : ℝ) : Prop :=
  iteratedDeriv 3 U ξ - l1 ^ 2 * deriv U ξ
      + (6 / k ^ 2) * U ξ * deriv U ξ
      - (2 * b / (a * k ^ 2)) * V ξ * deriv V ξ = 0 ∧
    iteratedDeriv 3 V ξ - l2 ^ 2 * deriv V ξ
      + (3 / k ^ 2) * U ξ * deriv V ξ = 0

/-- Definitional unfolding of `SolvesReducedKdVODEAt`. -/
theorem solvesReducedKdVODEAt_def (a b k l1 l2 : ℝ) (U V : ℝ → ℝ) (ξ : ℝ) :
    SolvesReducedKdVODEAt a b k l1 l2 U V ξ =
      (iteratedDeriv 3 U ξ - l1 ^ 2 * deriv U ξ
          + (6 / k ^ 2) * U ξ * deriv U ξ
          - (2 * b / (a * k ^ 2)) * V ξ * deriv V ξ = 0 ∧
        iteratedDeriv 3 V ξ - l2 ^ 2 * deriv V ξ
          + (3 / k ^ 2) * U ξ * deriv V ξ = 0) := by rfl

/-- Simp characterization of `SolvesReducedKdVODEAt`. -/
@[simp]
theorem solvesReducedKdVODEAt_iff (a b k l1 l2 : ℝ) (U V : ℝ → ℝ) (ξ : ℝ) :
    SolvesReducedKdVODEAt a b k l1 l2 U V ξ ↔
      iteratedDeriv 3 U ξ - l1 ^ 2 * deriv U ξ
          + (6 / k ^ 2) * U ξ * deriv U ξ
          - (2 * b / (a * k ^ 2)) * V ξ * deriv V ξ = 0 ∧
        iteratedDeriv 3 V ξ - l2 ^ 2 * deriv V ξ
          + (3 / k ^ 2) * U ξ * deriv V ξ = 0 := Iff.rfl

/-! ### 3. Modified RCAM Operators and Adomian Polynomials (Section 3) -/

/-- Scalar exponential differential operator from Eq.:
`\hat{O}_\lambda[f](x) = e^{\lambda x} (e^{-2\lambda x} (e^{\lambda x} f'(x))')'`. -/
noncomputable def rcamScalarOp (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (lam * x) *
    deriv (fun s ↦ Real.exp (-2 * lam * s) *
      deriv (fun r ↦ Real.exp (lam * r) * deriv f r) s) x

/-- Definitional unfolding of `rcamScalarOp`. -/
theorem rcamScalarOp_def (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rcamScalarOp lam f x =
      Real.exp (lam * x) *
        deriv (fun s ↦ Real.exp (-2 * lam * s) *
          deriv (fun r ↦ Real.exp (lam * r) * deriv f r) s) x := by rfl

/-- Evaluation formula for `rcamScalarOp`. -/
theorem rcamScalarOp_apply (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rcamScalarOp lam f x =
      Real.exp (lam * x) *
        deriv (fun s ↦ Real.exp (-2 * lam * s) *
          deriv (fun r ↦ Real.exp (lam * r) * deriv f r) s) x := by rfl

/-- Vector exponential matrix operator `\hat{\mathcal{O}}[\mathcal{X}]` for a diagonal matrix
`\mathcal{A} = \mathrm{diag}(\lambda_1, \dots, \lambda_m)`. -/
noncomputable def rcamOp {m : ℕ} (lam : Fin m → ℝ) (X : Fin m → ℝ → ℝ) (i : Fin m) (x : ℝ) : ℝ :=
  rcamScalarOp (lam i) (X i) x

/-- Definitional unfolding of `rcamOp`. -/
theorem rcamOp_def {m : ℕ} (lam : Fin m → ℝ) (X : Fin m → ℝ → ℝ) (i : Fin m) (x : ℝ) :
    rcamOp lam X i x = rcamScalarOp (lam i) (X i) x := by rfl

/-- Evaluation formula for `rcamOp`. -/
@[simp]
theorem rcamOp_apply {m : ℕ} (lam : Fin m → ℝ) (X : Fin m → ℝ → ℝ) (i : Fin m) (x : ℝ) :
    rcamOp lam X i x = rcamScalarOp (lam i) (X i) x := by rfl

/-- Scalar triple-integral inverse operator `\hat{O}_\lambda^{-1}` with basepoint `x₀`: iterated
integral with weights `e^{-\lambda x_1}`, `e^{2\lambda x_2}`,
and `e^{-\lambda x_3}` from `x₀` to `x`. -/
noncomputable def rcamScalarInv (lam x₀ : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x₁ in x₀..x, Real.exp (-lam * x₁) *
    (∫ x₂ in x₀..x₁, Real.exp (2 * lam * x₂) *
      (∫ x₃ in x₀..x₂, Real.exp (-lam * x₃) * F x₃))

/-- Definitional unfolding of `rcamScalarInv`. -/
theorem rcamScalarInv_def (lam x₀ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    rcamScalarInv lam x₀ F x =
      ∫ x₁ in x₀..x, Real.exp (-lam * x₁) *
        (∫ x₂ in x₀..x₁, Real.exp (2 * lam * x₂) *
          (∫ x₃ in x₀..x₂, Real.exp (-lam * x₃) * F x₃)) := by rfl

/-- Evaluation formula for `rcamScalarInv`. -/
theorem rcamScalarInv_apply (lam x₀ : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    rcamScalarInv lam x₀ F x =
      ∫ x₁ in x₀..x, Real.exp (-lam * x₁) *
        (∫ x₂ in x₀..x₁, Real.exp (2 * lam * x₂) *
          (∫ x₃ in x₀..x₂, Real.exp (-lam * x₃) * F x₃)) := by rfl

/-- Vector inverse operator `\hat{\mathcal{O}}^{-1}` with basepoint `x₀`. -/
noncomputable def rcamInv {m : ℕ} (lam : Fin m → ℝ) (x₀ : ℝ) (F : Fin m → ℝ → ℝ)
    (i : Fin m) (x : ℝ) : ℝ :=
  rcamScalarInv (lam i) x₀ (F i) x

/-- Definitional unfolding of `rcamInv`. -/
theorem rcamInv_def {m : ℕ} (lam : Fin m → ℝ) (x₀ : ℝ) (F : Fin m → ℝ → ℝ)
    (i : Fin m) (x : ℝ) :
    rcamInv lam x₀ F i x = rcamScalarInv (lam i) x₀ (F i) x := by rfl

/-- Evaluation formula for `rcamInv`. -/
@[simp]
theorem rcamInv_apply {m : ℕ} (lam : Fin m → ℝ) (x₀ : ℝ) (F : Fin m → ℝ → ℝ)
    (i : Fin m) (x : ℝ) :
    rcamInv lam x₀ F i x = rcamScalarInv (lam i) x₀ (F i) x := by rfl

/-- The `n`-th Adomian polynomial coefficient of a smooth `\epsilon`-parametrized nonlinearity
`\Phi : \mathbb{R} \to \mathbb{R}`:
`\Delta_n = \frac{1}{n!} \left.\frac{d^n}{d\epsilon^n} \Phi(\epsilon)\right|_{\epsilon = 0}`. -/
noncomputable def adomianPoly (n : ℕ) (Φ : ℝ → ℝ) : ℝ :=
  (Nat.factorial n : ℝ)⁻¹ * iteratedDeriv n Φ 0

/-- Definitional unfolding of `adomianPoly`. -/
theorem adomianPoly_def (n : ℕ) (Φ : ℝ → ℝ) :
    adomianPoly n Φ = (Nat.factorial n : ℝ)⁻¹ * iteratedDeriv n Φ 0 := by rfl

/-- Evaluation formula for `adomianPoly`. -/
@[simp]
theorem adomianPoly_apply (n : ℕ) (Φ : ℝ → ℝ) :
    adomianPoly n Φ = (Nat.factorial n : ℝ)⁻¹ * iteratedDeriv n Φ 0 := by rfl

/-! ### 4. Generating Functions and Exact Multi-Hump Solutions (Section 4) -/

/-- Common denominator `Q(\xi, \epsilon)` of the generating functions (,
lines 306-309). -/
noncomputable def genQ (a b k c1 c2 l1 l2 ξ ε : ℝ) : ℝ :=
  8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
      (ε * c1 * Real.exp (l1 * ξ) + 2 * k ^ 2 * l1 ^ 2) -
    b * ε ^ 2 * c2 ^ 2 * Real.exp (2 * l2 * ξ) *
      (ε * c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 * Real.exp (l1 * ξ) +
        2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2)

/-- Definitional unfolding of `genQ`. -/
theorem genQ_def (a b k c1 c2 l1 l2 ξ ε : ℝ) :
    genQ a b k c1 c2 l1 l2 ξ ε =
      8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
          (ε * c1 * Real.exp (l1 * ξ) + 2 * k ^ 2 * l1 ^ 2) -
        b * ε ^ 2 * c2 ^ 2 * Real.exp (2 * l2 * ξ) *
          (ε * c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 * Real.exp (l1 * ξ) +
            2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2) := by rfl

/-- Evaluation formula for `genQ`. -/
theorem genQ_apply (a b k c1 c2 l1 l2 ξ ε : ℝ) :
    genQ a b k c1 c2 l1 l2 ξ ε =
      8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
          (ε * c1 * Real.exp (l1 * ξ) + 2 * k ^ 2 * l1 ^ 2) -
        b * ε ^ 2 * c2 ^ 2 * Real.exp (2 * l2 * ξ) *
          (ε * c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 * Real.exp (l1 * ξ) +
            2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2) := by rfl

/-- Numerator of the `U`-component generating function (, lines 294-300). -/
noncomputable def genUNum (a b k c1 c2 l1 l2 ξ ε : ℝ) : ℝ :=
  4 * k ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2 *
    (64 * c1 * a ^ 2 * k ^ 8 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
        (l1 + 2 * l2) ^ 4 * Real.exp (l1 * ξ) -
      16 * ε * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
        (ε * c1 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) ^ 2 * (l1 ^ 2 + l2 ^ 2) *
            Real.exp ((l1 + 2 * l2) * ξ) +
          ε ^ 2 * c1 ^ 2 * l2 ^ 2 * (l1 ^ 2 - 3 * l1 * l2 + 2 * l2 ^ 2) ^ 2 *
            Real.exp (2 * (l1 + l2) * ξ) +
          4 * k ^ 4 * l1 ^ 4 * l2 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
            Real.exp (2 * l2 * ξ)) +
      ε ^ 4 * b ^ 2 * c1 * c2 ^ 4 * l1 ^ 4 * (l1 - 2 * l2) * (l1 - l2) ^ 2 *
        Real.exp ((l1 + 4 * l2) * ξ))

/-- Definitional unfolding of `genUNum`. -/
theorem genUNum_def (a b k c1 c2 l1 l2 ξ ε : ℝ) :
    genUNum a b k c1 c2 l1 l2 ξ ε =
      4 * k ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2 *
        (64 * c1 * a ^ 2 * k ^ 8 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
            (l1 + 2 * l2) ^ 4 * Real.exp (l1 * ξ) -
          16 * ε * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
            (ε * c1 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) ^ 2 * (l1 ^ 2 + l2 ^ 2) *
                Real.exp ((l1 + 2 * l2) * ξ) +
              ε ^ 2 * c1 ^ 2 * l2 ^ 2 * (l1 ^ 2 - 3 * l1 * l2 + 2 * l2 ^ 2) ^ 2 *
                Real.exp (2 * (l1 + l2) * ξ) +
              4 * k ^ 4 * l1 ^ 4 * l2 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
                Real.exp (2 * l2 * ξ)) +
          ε ^ 4 * b ^ 2 * c1 * c2 ^ 4 * l1 ^ 4 * (l1 - 2 * l2) * (l1 - l2) ^ 2 *
            Real.exp ((l1 + 4 * l2) * ξ)) := by rfl

/-- Evaluation formula for `genUNum`. -/
theorem genUNum_apply (a b k c1 c2 l1 l2 ξ ε : ℝ) :
    genUNum a b k c1 c2 l1 l2 ξ ε =
      4 * k ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2 *
        (64 * c1 * a ^ 2 * k ^ 8 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
            (l1 + 2 * l2) ^ 4 * Real.exp (l1 * ξ) -
          16 * ε * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
            (ε * c1 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) ^ 2 * (l1 ^ 2 + l2 ^ 2) *
                Real.exp ((l1 + 2 * l2) * ξ) +
              ε ^ 2 * c1 ^ 2 * l2 ^ 2 * (l1 ^ 2 - 3 * l1 * l2 + 2 * l2 ^ 2) ^ 2 *
                Real.exp (2 * (l1 + l2) * ξ) +
              4 * k ^ 4 * l1 ^ 4 * l2 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
                Real.exp (2 * l2 * ξ)) +
          ε ^ 4 * b ^ 2 * c1 * c2 ^ 4 * l1 ^ 4 * (l1 - 2 * l2) * (l1 - l2) ^ 2 *
            Real.exp ((l1 + 4 * l2) * ξ)) := by rfl

/-- Generating function `U(\xi, \epsilon)` (, lines 294-300). -/
noncomputable def genU (a b k c1 c2 l1 l2 ξ ε : ℝ) : ℝ :=
  genUNum a b k c1 c2 l1 l2 ξ ε / (genQ a b k c1 c2 l1 l2 ξ ε) ^ 2

/-- Definitional unfolding of `genU`. -/
theorem genU_def (a b k c1 c2 l1 l2 ξ ε : ℝ) :
    genU a b k c1 c2 l1 l2 ξ ε =
      genUNum a b k c1 c2 l1 l2 ξ ε / (genQ a b k c1 c2 l1 l2 ξ ε) ^ 2 := by rfl

/-- Evaluation formula for `genU`. -/
@[simp]
theorem genU_apply (a b k c1 c2 l1 l2 ξ ε : ℝ) :
    genU a b k c1 c2 l1 l2 ξ ε =
      genUNum a b k c1 c2 l1 l2 ξ ε / (genQ a b k c1 c2 l1 l2 ξ ε) ^ 2 := by rfl

/-- Numerator of the `V`-component generating function (, lines 301-304). -/
noncomputable def genVNum (a k c1 c2 l1 l2 ξ ε : ℝ) : ℝ :=
  8 * a * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
    Real.exp (l2 * ξ) *
    (ε * c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) * Real.exp (l1 * ξ) +
      2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2))

/-- Definitional unfolding of `genVNum`. -/
theorem genVNum_def (a k c1 c2 l1 l2 ξ ε : ℝ) :
    genVNum a k c1 c2 l1 l2 ξ ε =
      8 * a * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
        Real.exp (l2 * ξ) *
        (ε * c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) * Real.exp (l1 * ξ) +
          2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2)) := by rfl

/-- Evaluation formula for `genVNum`. -/
theorem genVNum_apply (a k c1 c2 l1 l2 ξ ε : ℝ) :
    genVNum a k c1 c2 l1 l2 ξ ε =
      8 * a * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
        Real.exp (l2 * ξ) *
        (ε * c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) * Real.exp (l1 * ξ) +
          2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2)) := by rfl

/-- Generating function `V(\xi, \epsilon)` (, lines 301-304). -/
noncomputable def genV (a b k c1 c2 l1 l2 ξ ε : ℝ) : ℝ :=
  genVNum a k c1 c2 l1 l2 ξ ε / genQ a b k c1 c2 l1 l2 ξ ε

/-- Definitional unfolding of `genV`. -/
theorem genV_def (a b k c1 c2 l1 l2 ξ ε : ℝ) :
    genV a b k c1 c2 l1 l2 ξ ε =
      genVNum a k c1 c2 l1 l2 ξ ε / genQ a b k c1 c2 l1 l2 ξ ε := by rfl

/-- Evaluation formula for `genV`. -/
@[simp]
theorem genV_apply (a b k c1 c2 l1 l2 ξ ε : ℝ) :
    genV a b k c1 c2 l1 l2 ξ ε =
      genVNum a k c1 c2 l1 l2 ξ ε / genQ a b k c1 c2 l1 l2 ξ ε := by rfl

/-- Exact denominator `Q(\xi)` (, lines 323-326). -/
noncomputable def solQ (a b k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
      (c1 * Real.exp (l1 * ξ) + 2 * k ^ 2 * l1 ^ 2) -
    b * c2 ^ 2 * Real.exp (2 * l2 * ξ) *
      (c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 * Real.exp (l1 * ξ) +
        2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2)

/-- Definitional unfolding of `solQ`. -/
theorem solQ_def (a b k c1 c2 l1 l2 ξ : ℝ) :
    solQ a b k c1 c2 l1 l2 ξ =
      8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
          (c1 * Real.exp (l1 * ξ) + 2 * k ^ 2 * l1 ^ 2) -
        b * c2 ^ 2 * Real.exp (2 * l2 * ξ) *
          (c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 * Real.exp (l1 * ξ) +
            2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2) := by rfl

/-- Evaluation formula for `solQ`. -/
theorem solQ_apply (a b k c1 c2 l1 l2 ξ : ℝ) :
    solQ a b k c1 c2 l1 l2 ξ =
      8 * a * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 3 *
          (c1 * Real.exp (l1 * ξ) + 2 * k ^ 2 * l1 ^ 2) -
        b * c2 ^ 2 * Real.exp (2 * l2 * ξ) *
          (c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 * Real.exp (l1 * ξ) +
            2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2) := by rfl

/-- Numerator of the exact solution `U(\xi)` (, lines 311-317). -/
noncomputable def solUNum (a b k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  4 * k ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2 *
    (64 * c1 * a ^ 2 * k ^ 8 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
        (l1 + 2 * l2) ^ 4 * Real.exp (l1 * ξ) -
      16 * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
        (c1 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) ^ 2 * (l1 ^ 2 + l2 ^ 2) *
            Real.exp ((l1 + 2 * l2) * ξ) +
          c1 ^ 2 * l2 ^ 2 * (l1 ^ 2 - 3 * l1 * l2 + 2 * l2 ^ 2) ^ 2 *
            Real.exp (2 * (l1 + l2) * ξ) +
          4 * k ^ 4 * l1 ^ 4 * l2 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
            Real.exp (2 * l2 * ξ)) +
      b ^ 2 * c1 * c2 ^ 4 * l1 ^ 4 * (l1 - 2 * l2) * (l1 - l2) ^ 2 *
        Real.exp ((l1 + 4 * l2) * ξ))

/-- Definitional unfolding of `solUNum`. -/
theorem solUNum_def (a b k c1 c2 l1 l2 ξ : ℝ) :
    solUNum a b k c1 c2 l1 l2 ξ =
      4 * k ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2 *
        (64 * c1 * a ^ 2 * k ^ 8 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
            (l1 + 2 * l2) ^ 4 * Real.exp (l1 * ξ) -
          16 * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
            (c1 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) ^ 2 * (l1 ^ 2 + l2 ^ 2) *
                Real.exp ((l1 + 2 * l2) * ξ) +
              c1 ^ 2 * l2 ^ 2 * (l1 ^ 2 - 3 * l1 * l2 + 2 * l2 ^ 2) ^ 2 *
                Real.exp (2 * (l1 + l2) * ξ) +
              4 * k ^ 4 * l1 ^ 4 * l2 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
                Real.exp (2 * l2 * ξ)) +
          b ^ 2 * c1 * c2 ^ 4 * l1 ^ 4 * (l1 - 2 * l2) * (l1 - l2) ^ 2 *
            Real.exp ((l1 + 4 * l2) * ξ)) := by rfl

/-- Evaluation formula for `solUNum`. -/
theorem solUNum_apply (a b k c1 c2 l1 l2 ξ : ℝ) :
    solUNum a b k c1 c2 l1 l2 ξ =
      4 * k ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2 *
        (64 * c1 * a ^ 2 * k ^ 8 * l1 ^ 4 * l2 ^ 4 * (l1 - 2 * l2) * (l1 + l2) ^ 2 *
            (l1 + 2 * l2) ^ 4 * Real.exp (l1 * ξ) -
          16 * a * b * k ^ 2 * c2 ^ 2 * l2 ^ 2 * (l1 + 2 * l2) *
            (c1 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 - 4 * l2 ^ 2) ^ 2 * (l1 ^ 2 + l2 ^ 2) *
                Real.exp ((l1 + 2 * l2) * ξ) +
              c1 ^ 2 * l2 ^ 2 * (l1 ^ 2 - 3 * l1 * l2 + 2 * l2 ^ 2) ^ 2 *
                Real.exp (2 * (l1 + l2) * ξ) +
              4 * k ^ 4 * l1 ^ 4 * l2 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2) ^ 2 *
                Real.exp (2 * l2 * ξ)) +
          b ^ 2 * c1 * c2 ^ 4 * l1 ^ 4 * (l1 - 2 * l2) * (l1 - l2) ^ 2 *
            Real.exp ((l1 + 4 * l2) * ξ)) := by rfl

/-- Exact multi-hump ODE solution `U(\xi)` (, lines 311-317). -/
noncomputable def solU (a b k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  solUNum a b k c1 c2 l1 l2 ξ / (solQ a b k c1 c2 l1 l2 ξ) ^ 2

/-- Definitional unfolding of `solU`. -/
theorem solU_def (a b k c1 c2 l1 l2 ξ : ℝ) :
    solU a b k c1 c2 l1 l2 ξ =
      solUNum a b k c1 c2 l1 l2 ξ / (solQ a b k c1 c2 l1 l2 ξ) ^ 2 := by rfl

/-- Evaluation formula for `solU`. -/
@[simp]
theorem solU_apply (a b k c1 c2 l1 l2 ξ : ℝ) :
    solU a b k c1 c2 l1 l2 ξ =
      solUNum a b k c1 c2 l1 l2 ξ / (solQ a b k c1 c2 l1 l2 ξ) ^ 2 := by rfl

/-- Numerator of the exact solution `V(\xi)` (, lines 318-321). -/
noncomputable def solVNum (a k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  8 * a * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
    Real.exp (l2 * ξ) *
    (c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) * Real.exp (l1 * ξ) +
      2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2))

/-- Definitional unfolding of `solVNum`. -/
theorem solVNum_def (a k c1 c2 l1 l2 ξ : ℝ) :
    solVNum a k c1 c2 l1 l2 ξ =
      8 * a * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
        Real.exp (l2 * ξ) *
        (c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) * Real.exp (l1 * ξ) +
          2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2)) := by rfl

/-- Evaluation formula for `solVNum`. -/
theorem solVNum_apply (a k c1 c2 l1 l2 ξ : ℝ) :
    solVNum a k c1 c2 l1 l2 ξ =
      8 * a * c2 * k ^ 4 * l2 ^ 2 * (l1 - 2 * l2) * (l1 + l2) * (l1 + 2 * l2) ^ 2 *
        Real.exp (l2 * ξ) *
        (c1 * (l1 ^ 2 - 3 * l2 * l1 + 2 * l2 ^ 2) * Real.exp (l1 * ξ) +
          2 * k ^ 2 * l1 ^ 2 * (l1 ^ 2 + 3 * l2 * l1 + 2 * l2 ^ 2)) := by rfl

/-- Exact multi-hump ODE solution `V(\xi)` (, lines 318-321). -/
noncomputable def solV (a b k c1 c2 l1 l2 ξ : ℝ) : ℝ :=
  solVNum a k c1 c2 l1 l2 ξ / solQ a b k c1 c2 l1 l2 ξ

/-- Definitional unfolding of `solV`. -/
theorem solV_def (a b k c1 c2 l1 l2 ξ : ℝ) :
    solV a b k c1 c2 l1 l2 ξ =
      solVNum a k c1 c2 l1 l2 ξ / solQ a b k c1 c2 l1 l2 ξ := by rfl

/-- Evaluation formula for `solV`. -/
@[simp]
theorem solV_apply (a b k c1 c2 l1 l2 ξ : ℝ) :
    solV a b k c1 c2 l1 l2 ξ =
      solVNum a k c1 c2 l1 l2 ξ / solQ a b k c1 c2 l1 l2 ξ := by rfl

/-- Exact traveling-wave PDE solution `u(x, t) = U(\xi(x, t))` with `\lambda_1, \lambda_2`
given by. -/
noncomputable def solUWave (a b c k c1 c2 α β ξ₀ x t : ℝ) : ℝ :=
  solU a b k c1 c2 (lambda1 a c k) (lambda2 c k) (travelingWaveCoord k c α β ξ₀ x t)

/-- Definitional unfolding of `solUWave`. -/
theorem solUWave_def (a b c k c1 c2 α β ξ₀ x t : ℝ) :
    solUWave a b c k c1 c2 α β ξ₀ x t =
      solU a b k c1 c2 (lambda1 a c k) (lambda2 c k) (travelingWaveCoord k c α β ξ₀ x t) := by rfl

/-- Evaluation formula for `solUWave`. -/
@[simp]
theorem solUWave_apply (a b c k c1 c2 α β ξ₀ x t : ℝ) :
    solUWave a b c k c1 c2 α β ξ₀ x t =
      solU a b k c1 c2 (lambda1 a c k) (lambda2 c k) (travelingWaveCoord k c α β ξ₀ x t) := by rfl

/-- Exact traveling-wave PDE solution `v(x, t) = V(\xi(x, t))` with `\lambda_1, \lambda_2`
given by. -/
noncomputable def solVWave (a b c k c1 c2 α β ξ₀ x t : ℝ) : ℝ :=
  solV a b k c1 c2 (lambda1 a c k) (lambda2 c k) (travelingWaveCoord k c α β ξ₀ x t)

/-- Definitional unfolding of `solVWave`. -/
theorem solVWave_def (a b c k c1 c2 α β ξ₀ x t : ℝ) :
    solVWave a b c k c1 c2 α β ξ₀ x t =
      solV a b k c1 c2 (lambda1 a c k) (lambda2 c k) (travelingWaveCoord k c α β ξ₀ x t) := by rfl

/-- Evaluation formula for `solVWave`. -/
@[simp]
theorem solVWave_apply (a b c k c1 c2 α β ξ₀ x t : ℝ) :
    solVWave a b c k c1 c2 α β ξ₀ x t =
      solV a b k c1 c2 (lambda1 a c k) (lambda2 c k) (travelingWaveCoord k c α β ξ₀ x t) := by rfl

/-! ### 5. Boundedness Parameter Regimes of Theorems 5.1 and 5.2 (Section 5) -/

/-- The twelve parameter regimes of Theorem 5.1 (, lines 332-354):
* Cases `I.(a)`-`I.(d)`: `0 < (1/2) \lambda_1 < \lambda_2 < \lambda_1`, `c_1 > 0`, `c_2 ≠ 0`,
  `a > 0`, `b > 0`, `k ≠ 0` (split by signs of `c_2, k`);
* Cases `II.(a)`-`II.(d)`: `0 < \lambda_1 < \lambda_2`, `c_1 > 0`, `c_2 ≠ 0`, `a > 0`, `b > 0`,
  `k ≠ 0` (split by signs of `c_2, k`);
* Cases `III.(a)`-`III.(d)`: `0 < \lambda_2 < (1/2) \lambda_1`, `c_1 > 0`, `c_2 ≠ 0`, `a > 0`,
  `b < 0`, `k ≠ 0` (split by signs of `c_2, k`). -/
def ODEBoundedCondition (a b k c1 c2 l1 l2 : ℝ) : Prop :=
  (0 < (1 / 2 : ℝ) * l1 ∧ (1 / 2 : ℝ) * l1 < l2 ∧ l2 < l1 ∧
    ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
     (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k))) ∨
  (0 < l1 ∧ l1 < l2 ∧
    ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
     (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k))) ∨
  (0 < l2 ∧ l2 < (1 / 2 : ℝ) * l1 ∧
    ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ k < 0) ∨
     (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ 0 < k) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ k < 0) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ 0 < k)))

/-- Definitional unfolding of `ODEBoundedCondition`. -/
theorem odeBoundedCondition_def (a b k c1 c2 l1 l2 : ℝ) :
    ODEBoundedCondition a b k c1 c2 l1 l2 =
      ((0 < (1 / 2 : ℝ) * l1 ∧ (1 / 2 : ℝ) * l1 < l2 ∧ l2 < l1 ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k))) ∨
      (0 < l1 ∧ l1 < l2 ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k))) ∨
      (0 < l2 ∧ l2 < (1 / 2 : ℝ) * l1 ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ k < 0) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ 0 < k) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ k < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ 0 < k)))) := by rfl

/-- Characterization of `ODEBoundedCondition`. -/
theorem odeBoundedCondition_iff (a b k c1 c2 l1 l2 : ℝ) :
    ODEBoundedCondition a b k c1 c2 l1 l2 ↔
      (0 < (1 / 2 : ℝ) * l1 ∧ (1 / 2 : ℝ) * l1 < l2 ∧ l2 < l1 ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k))) ∨
      (0 < l1 ∧ l1 < l2 ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k))) ∨
      (0 < l2 ∧ l2 < (1 / 2 : ℝ) * l1 ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ k < 0) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ 0 < k) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ k < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ 0 < k))) := Iff.rfl

/-- The twelve parameter regimes of Theorem 5.2 (, lines 420-442) expressed in
terms of `\lambda_1 = \sqrt{-c / (a k^3)}` and `\lambda_2 = \sqrt{-c / k^3}`. -/
def PDEBoundedCondition (a b c k c1 c2 : ℝ) : Prop :=
  ((1 / 2 : ℝ) * lambda1 a c k < lambda2 c k ∧ lambda2 c k < lambda1 a c k ∧
    ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
     (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0))) ∨
  (0 < lambda1 a c k ∧ lambda1 a c k < lambda2 c k ∧
    ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
     (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0))) ∨
  (0 < lambda2 c k ∧ lambda2 c k < (1 / 2 : ℝ) * lambda1 a c k ∧
    ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ k < 0 ∧ 0 < c) ∨
     (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ 0 < k ∧ c < 0) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ k < 0 ∧ 0 < c) ∨
     (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ 0 < k ∧ c < 0)))

/-- Definitional unfolding of `PDEBoundedCondition`. -/
theorem pdeBoundedCondition_def (a b c k c1 c2 : ℝ) :
    PDEBoundedCondition a b c k c1 c2 =
      (((1 / 2 : ℝ) * lambda1 a c k < lambda2 c k ∧ lambda2 c k < lambda1 a c k ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0))) ∨
      (0 < lambda1 a c k ∧ lambda1 a c k < lambda2 c k ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0))) ∨
      (0 < lambda2 c k ∧ lambda2 c k < (1 / 2 : ℝ) * lambda1 a c k ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ 0 < k ∧ c < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ 0 < k ∧ c < 0)))) := by rfl

/-- Characterization of `PDEBoundedCondition`. -/
theorem pdeBoundedCondition_iff (a b c k c1 c2 : ℝ) :
    PDEBoundedCondition a b c k c1 c2 ↔
      ((1 / 2 : ℝ) * lambda1 a c k < lambda2 c k ∧ lambda2 c k < lambda1 a c k ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0))) ∨
      (0 < lambda1 a c k ∧ lambda1 a c k < lambda2 c k ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ 0 < b ∧ 0 < k ∧ c < 0))) ∨
      (0 < lambda2 c k ∧ lambda2 c k < (1 / 2 : ℝ) * lambda1 a c k ∧
        ((0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ 0 < c2 ∧ 0 < a ∧ b < 0 ∧ 0 < k ∧ c < 0) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ k < 0 ∧ 0 < c) ∨
         (0 < c1 ∧ c2 < 0 ∧ 0 < a ∧ b < 0 ∧ 0 < k ∧ c < 0))) := Iff.rfl

end

end Papers.arxiv_2011_01471
