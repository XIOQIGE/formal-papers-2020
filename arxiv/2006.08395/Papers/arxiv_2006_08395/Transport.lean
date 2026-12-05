module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Weber, "An *R-based perspective on
   solving ordinary differential equations" (arXiv:2006.08395v2; originally submitted as v1 titled
   "A novel *R-based perspective on solving ordinary differential equations"), arXiv:2006.08395,
   https://arxiv.org/abs/2006.08395. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Variables
public import Papers.arxiv_2006_08395.HyperSolutions

import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Topology.Algebra.Polynomial

/-!
# Transporting Polynomial ODE Recipes and Initial Value Problems

This module formalizes Sections 3 and 4 of Marcus Weber's `arXiv:2006.08395v2` in Lean with
standard axioms, studying center-point shifts of polynomial ordinary differential equations over
`ℂ*`, exponential-like, polynomial-like, and logarithm-like solvability, and transported initial
value problems with uniform residual bounds and multi-step continuation.

## Main declarations

* **Section 3 — Center-point shift & logarithmic singularity**: `shiftOde`, `odeEval_shiftOde`,
  `odeStdPartPoly_shiftOde`, `odeLog`, `shiftOde_odeLog_one`,
  `not_exists_isHyperTaylorApprox_odeLog`, `not_exists_isHyperTaylorApprox_shiftOde_odeLog_zero`.
* **Section 3 — Solvability transport classes**: `IsExponentialLikeSolvable`,
  `shiftOde_eq_self_of_notMem_vars`, `isExponentialLikeSolvable_of_notMem_vars`,
  `isExponentialLikeSolvable_odeExp`, `isExponentialLikeSolvable_odeCircle`,
  `not_isExponentialLikeSolvable_odeLog`, `IsPolynomialLikeSolvable`, `hyperDeriv_comp_add`,
  `odeEval_shiftOde_comp_add`, `odeStdPartPoly_shiftOde_comp_add`,
  `isHyperSolution_shiftOde_comp_add_iff`, `odeLinearDeriv`,
  `not_isHyperTaylorApprox_and_not_local_shiftOde_comp_add`, `isPolynomialLikeSolvable_iff`,
  `not_isPolynomialLikeSolvable_odeLog`, `IsLogarithmLikeSolvable`, `hyperDeriv_comp_C_inv_mul`,
  `isLogarithmLikeSolvable_odeLog`, `odeRecip`, `isLogarithmLikeSolvable_odeRecip`,
  `isHyperTaylorApprox_shiftOde_odeRecip_one`, `isHyperTaylorApprox_shiftOde_odeRecip_linear`,
  `odeFlat`, `isHyperTaylorApprox_odeFlat_iff`, `isPolynomialLikeSolvable_odeFlat`.
* **Section 4 — Transported IVPs, residual control & step continuation**: `ivpFeasibleSet`,
  `IsHyperTaylorApprox.smul_odeExp`, `shiftFeasibleSet`, `goodExampleFamily`, `badExample0`,
  `badExample1`, `badExample2`, `IsUniformGoodApprox`, `isUniformGoodApprox_odeLog1_neg_two_empty`,
  `exists_step_bound_of_isHyperSolution_infinitesimals`, `IsStepContinuation`, `numExamplePoly1`,
  `numExamplePoly2`, `isStepContinuation_numExample`.

## Source correspondence

Corresponds to `arXiv:2006.08395v2` (`mycitations.tex`), Sections 3 and 4: Equations (3)–(6),
Definitions 4–8, Examples 4–6, the logarithm-like solvability proof, the Good and Bad Examples,
uniform residual control, and step-size continuation with the two-step numerical example.

## Implementation notes

Two minor source discrepancies (the center-shift remark before Definition 6 when `r ≠ 0` and
`x₀ ≠ 0`, and the transported initial condition typo `f₂(-2) = 1` vs `f₂(-2) = 0` in the Section 4
Good Example) are documented with formal witnesses
(`not_isHyperTaylorApprox_and_not_local_shiftOde_comp_add` and
`goodExampleFamily_zero_one_two_props`) in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2006_08395

open Filter Polynomial
open scoped Hypercomplex Topology

noncomputable section

@[norm_cast]
private theorem ofComplex_ofNat_transport (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : ℂ) : ℂ*) = OfNat.ofNat n :=
  Hypercomplex.ofComplex_natCast n

/-! ### Section 3: Center-Point Shift and Logarithmic Singularity -/

/-- Shifted polynomial differential equation `F(Z, Y, X + x₀) ∈ ℂ[Z, Y, X]` centered at
`x₀ ∈ ℂ`. -/
def shiftOde (F : MvPolynomial (Fin 3) ℂ) (x₀ : ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval ![varZ, varY, varX + MvPolynomial.C x₀] F

theorem shiftOde_def (F : MvPolynomial (Fin 3) ℂ) (x₀ : ℂ) :
    shiftOde F x₀ = MvPolynomial.aeval ![varZ, varY, varX + MvPolynomial.C x₀] F := by rfl

section ShiftOdeSimp

variable (F F₁ F₂ : MvPolynomial (Fin 3) ℂ) (x₀ x₁ : ℂ)

@[simp]
theorem shiftOde_zero : shiftOde F 0 = F := by
  rw [shiftOde_def]
  suffices h : MvPolynomial.aeval ![varZ, varY, varX + MvPolynomial.C (0 : ℂ)] =
      AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) from AlgHom.congr_fun h F
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [varZ_def, varY_def, varX_def]

@[simp]
theorem shiftOde_add : shiftOde (shiftOde F x₀) x₁ = shiftOde F (x₀ + x₁) := by
  rw [shiftOde_def, shiftOde_def, shiftOde_def]
  let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    (MvPolynomial.aeval ![varZ, varY, varX + MvPolynomial.C x₁]).comp
      (MvPolynomial.aeval ![varZ, varY, varX + MvPolynomial.C x₀])
  change φ F = _
  suffices h : φ = MvPolynomial.aeval ![varZ, varY, varX + MvPolynomial.C (x₀ + x₁)] from
    AlgHom.congr_fun h F
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [φ, varZ_def]
  · simp [φ, varY_def]
  · simp [φ, varX_def]
    ring

@[simp, grind =]
theorem shiftOde_varZ : shiftOde varZ x₀ = varZ := by simp [shiftOde_def, varZ_def]

@[simp, grind =]
theorem shiftOde_varY : shiftOde varY x₀ = varY := by simp [shiftOde_def, varY_def]

@[simp, grind =]
theorem shiftOde_varX : shiftOde varX x₀ = varX + MvPolynomial.C x₀ := by
  simp [shiftOde_def, varX_def]

@[simp]
theorem shiftOde_C (c : ℂ) : shiftOde (MvPolynomial.C c) x₀ = MvPolynomial.C c := by
  simp [shiftOde_def]

@[simp]
theorem shiftOde_zero_poly : shiftOde 0 x₀ = 0 := by simp [shiftOde_def]

@[simp]
theorem shiftOde_one : shiftOde 1 x₀ = 1 := by simp [shiftOde_def]

@[simp]
theorem shiftOde_natCast (n : ℕ) :
    shiftOde (n : MvPolynomial (Fin 3) ℂ) x₀ = n := by simp [shiftOde_def]

@[simp]
theorem shiftOde_ofNat (n : ℕ) [n.AtLeastTwo] :
    shiftOde (ofNat(n) : MvPolynomial (Fin 3) ℂ) x₀ = OfNat.ofNat n :=
  shiftOde_natCast x₀ n

@[simp]
theorem shiftOde_add_poly : shiftOde (F₁ + F₂) x₀ = shiftOde F₁ x₀ + shiftOde F₂ x₀ := by
  simp [shiftOde_def]

@[simp]
theorem shiftOde_neg : shiftOde (-F) x₀ = -shiftOde F x₀ := by simp [shiftOde_def]

@[simp]
theorem shiftOde_sub : shiftOde (F₁ - F₂) x₀ = shiftOde F₁ x₀ - shiftOde F₂ x₀ := by
  simp [shiftOde_def]

@[simp]
theorem shiftOde_mul : shiftOde (F₁ * F₂) x₀ = shiftOde F₁ x₀ * shiftOde F₂ x₀ := by
  simp [shiftOde_def]

@[simp]
theorem shiftOde_pow (n : ℕ) : shiftOde (F ^ n) x₀ = shiftOde F x₀ ^ n := by
  simp [shiftOde_def]

end ShiftOdeSimp

/-- Evaluating `shiftOde F x₀` on `f` at `x` substitutes `(hyperDeriv α f x, f(x), x + x₀)` into
`F`. -/
@[simp]
theorem odeEval_shiftOde (F : MvPolynomial (Fin 3) ℂ) (x₀ : ℂ) (α : ℂ*) (f : ℂ[X]) (x : ℂ*) :
    odeEval (shiftOde F x₀) α f x =
      MvPolynomial.eval₂ Hypercomplex.ofComplexHom
        ![hyperDeriv α f x, f.eval₂ Hypercomplex.ofComplexHom x, x + (x₀ : ℂ*)] F := by
  rw [odeEval_def, shiftOde_def]
  let ψ₁ : MvPolynomial (Fin 3) ℂ →+* ℂ* :=
    (MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom
      ![hyperDeriv α f x, f.eval₂ Hypercomplex.ofComplexHom x, x]).comp
      (MvPolynomial.aeval ![varZ, varY, varX + MvPolynomial.C x₀]).toRingHom
  let ψ₂ : MvPolynomial (Fin 3) ℂ →+* ℂ* :=
    MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom
      ![hyperDeriv α f x, f.eval₂ Hypercomplex.ofComplexHom x, x + (x₀ : ℂ*)]
  change ψ₁ F = ψ₂ F
  suffices h : ψ₁ = ψ₂ from RingHom.congr_fun h F
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [ψ₁, ψ₂]
  · intro i; fin_cases i <;> simp [ψ₁, ψ₂, varZ_def, varY_def, varX_def]

/-- Standard-part residual polynomial of `shiftOde F x₀` on `f`: `F(f.derivative, f, X + x₀)`. -/
theorem odeStdPartPoly_shiftOde (F : MvPolynomial (Fin 3) ℂ) (x₀ : ℂ) (f : ℂ[X]) :
    odeStdPartPoly (shiftOde F x₀) f =
      MvPolynomial.aeval ![f.derivative, f, Polynomial.X + Polynomial.C x₀] F := by
  rw [odeStdPartPoly_def, shiftOde_def]
  let φ₁ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ[X] :=
    (MvPolynomial.aeval ![f.derivative, f, Polynomial.X]).comp
      (MvPolynomial.aeval ![varZ, varY, varX + MvPolynomial.C x₀])
  change φ₁ F = _
  suffices h : φ₁ = MvPolynomial.aeval ![f.derivative, f, Polynomial.X + Polynomial.C x₀] from
    AlgHom.congr_fun h F
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [φ₁, varZ_def, varY_def, varX_def, Polynomial.algebraMap_eq]

/-- Unshifted logarithmic polynomial ODE `F(Z, Y, X) = X Z - 1` corresponding to `x f'(x) - 1 = 0`.
-/
def odeLog : MvPolynomial (Fin 3) ℂ := varX * varZ - 1

theorem odeLog_def : odeLog = varX * varZ - 1 := by rfl

/-- Shifting `odeLog = X Z - 1` to center `x₀ = 1` produces `odeLog1 = X Z + Z - 1`. -/
theorem shiftOde_odeLog_one : shiftOde odeLog 1 = odeLog1 := by
  rw [odeLog_def, odeLog1_def]
  simp only [shiftOde_sub, shiftOde_mul, shiftOde_varX, shiftOde_varZ, shiftOde_one, map_one]
  ring

/-- Exact residual of `X - (1 / 2) X ^ 2` in `shiftOde odeLog 1`:
`-x ^ 2 - (1 / 2) * α * (x + 1)`. -/
theorem odeEval_shiftOde_odeLog_one_taylor2 {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval (shiftOde odeLog 1) α (Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2) x =
      -x ^ 2 - (1 / 2 : ℂ*) * α * (x + 1) := by
  rw [shiftOde_odeLog_one, odeEval_odeLog1_taylor2 hα0]

/-- `X - (1 / 2) X ^ 2` is a hyper Taylor approximation of `shiftOde odeLog 1` for every `α ≠ 0`. -/
theorem isHyperTaylorApprox_shiftOde_odeLog_one {α : ℂ*} (hα0 : α ≠ 0) :
    IsHyperTaylorApprox (shiftOde odeLog 1) α
      (Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2) := by
  rw [shiftOde_odeLog_one]
  exact (isHyperTaylorApprox_odeLog1_taylor2 hα0).1

@[simp]
theorem odeStdPartPoly_odeLog (f : ℂ[X]) :
    odeStdPartPoly odeLog f = Polynomial.X * f.derivative - 1 := by
  simp [odeLog_def]

/-- For every `f ∈ ℂ[X]`, the constant coefficient of `odeStdPartPoly odeLog f` equals `-1`. -/
theorem coeff_zero_odeStdPartPoly_odeLog (f : ℂ[X]) :
    (odeStdPartPoly odeLog f).coeff 0 = -1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, odeStdPartPoly_odeLog]
  simp

/-- At `x₀ = 0`, `odeLog` admits no hyper Taylor approximation for any nonzero infinitesimal `α`. -/
theorem not_exists_isHyperTaylorApprox_odeLog {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    ¬∃ f₀ : ℂ[X], IsHyperTaylorApprox odeLog α f₀ := by
  rintro ⟨f₀, hf₀⟩
  obtain ⟨n, r, hn, -, hP⟩ := (isHyperTaylorApprox_iff_canonical hα hα0).mp hf₀
  have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hP
  rw [coeff_zero_odeStdPartPoly_odeLog, Polynomial.coeff_monomial, Finsupp.single_apply,
    ite_eq_right hn.ne'] at hc
  norm_num at hc

/-- Equivalently, `shiftOde odeLog 0` admits no hyper Taylor approximation for any nonzero
infinitesimal `α`. -/
theorem not_exists_isHyperTaylorApprox_shiftOde_odeLog_zero {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    ¬∃ f₀ : ℂ[X], IsHyperTaylorApprox (shiftOde odeLog 0) α f₀ := by
  simpa only [shiftOde_zero] using not_exists_isHyperTaylorApprox_odeLog hα hα0

/-- Neither does `odeLog` admit any hyper local approximation at `x₀ = 0` for nonzero infinitesimal
`α`. -/
theorem not_exists_isHyperLocalApprox_odeLog {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    ¬∃ f₀ : ℂ[X], IsHyperLocalApprox odeLog α f₀ := by
  rintro ⟨f₀, hf₀⟩
  have hc := ((isHyperLocalApprox_iff_canonical hα hα0).mp hf₀).1
  rw [coeff_zero_odeStdPartPoly_odeLog] at hc
  norm_num at hc

/-! ### Section 3: Exponential-Like Solvability -/

/-- A polynomial differential equation `F ∈ ℂ[Z, Y, X]` is *exponential-like solvable* with step
`α` if `shiftOde F 0` admits a hyper Taylor approximation and every hyper Taylor approximation `f₀`
of `shiftOde F 0` remains a hyper Taylor approximation of `shiftOde F x₀` for all `x₀ ∈ ℂ`. -/
def IsExponentialLikeSolvable (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) : Prop :=
  (∃ f₀ : ℂ[X], IsHyperTaylorApprox (shiftOde F 0) α f₀) ∧
    ∀ f₀ : ℂ[X], IsHyperTaylorApprox (shiftOde F 0) α f₀ →
      ∀ x₀ : ℂ, IsHyperTaylorApprox (shiftOde F x₀) α f₀

theorem isExponentialLikeSolvable_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) :
    IsExponentialLikeSolvable F α ↔
      (∃ f₀ : ℂ[X], IsHyperTaylorApprox (shiftOde F 0) α f₀) ∧
        ∀ f₀ : ℂ[X], IsHyperTaylorApprox (shiftOde F 0) α f₀ →
          ∀ x₀ : ℂ, IsHyperTaylorApprox (shiftOde F x₀) α f₀ := Iff.rfl

@[simp]
theorem isExponentialLikeSolvable_iff (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) :
    IsExponentialLikeSolvable F α ↔
      (∃ f₀ : ℂ[X], IsHyperTaylorApprox F α f₀) ∧
        ∀ f₀ : ℂ[X], IsHyperTaylorApprox F α f₀ →
          ∀ x₀ : ℂ, IsHyperTaylorApprox (shiftOde F x₀) α f₀ := by
  simp [isExponentialLikeSolvable_def]

/-- Autonomous ODE invariance: if the independent variable `X` (`2 : Fin 3`) does not occur in
`F.vars`, then shifting the center point leaves `F` unchanged (`shiftOde F x₀ = F`). -/
theorem shiftOde_eq_self_of_notMem_vars {F : MvPolynomial (Fin 3) ℂ}
    (hX : (2 : Fin 3) ∉ F.vars) (x₀ : ℂ) :
    shiftOde F x₀ = F := by
  have hid_hom : MvPolynomial.aeval (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℂ) =
      AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  have hid_F : MvPolynomial.aeval (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℂ) F = F :=
    AlgHom.congr_fun hid_hom F
  rw [shiftOde_def]
  conv_lhs => rw [MvPolynomial.as_sum F]
  conv_rhs => rw [← hid_F, MvPolynomial.as_sum F]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd2 : d 2 = 0 := MvPolynomial.mem_support_notMem_vars_zero hd hX
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod_pow, Finsupp.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  fin_cases i
  · simp [varZ_def]
  · simp [varY_def]
  · simp [hd2]

/-- Every autonomous polynomial ODE (`(2 : Fin 3) ∉ F.vars`) that admits at least one hyper Taylor
approximation is exponential-like solvable. -/
theorem isExponentialLikeSolvable_of_notMem_vars {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hX : (2 : Fin 3) ∉ F.vars) (hex : ∃ f₀ : ℂ[X], IsHyperTaylorApprox F α f₀) :
    IsExponentialLikeSolvable F α := by
  rw [isExponentialLikeSolvable_iff]
  refine ⟨hex, fun f₀ hf₀ x₀ ↦ ?_⟩
  rwa [shiftOde_eq_self_of_notMem_vars hX x₀]

private theorem two_notMem_vars_odeExp : (2 : Fin 3) ∉ odeExp.vars := by
  rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not, odeExp_def, varZ_def, varY_def]
  apply Nat.eq_zero_of_le_zero
  refine (MvPolynomial.degreeOf_sub_le 2 _ _).trans ?_
  simp [MvPolynomial.degreeOf_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
    MvPolynomial.degreeOf_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]

private theorem two_notMem_vars_odeCircle : (2 : Fin 3) ∉ odeCircle.vars := by
  rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not, odeCircle_def, varZ_def, varY_def]
  have hX0 : ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ 2).degreeOf 2 ≤ 0 := by
    rw [sq]
    refine (MvPolynomial.degreeOf_mul_le 2 _ _).trans ?_
    simp [MvPolynomial.degreeOf_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have hX1 : ((MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ 2).degreeOf 2 ≤ 0 := by
    rw [sq]
    refine (MvPolynomial.degreeOf_mul_le 2 _ _).trans ?_
    simp [MvPolynomial.degreeOf_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  apply Nat.eq_zero_of_le_zero
  refine (MvPolynomial.degreeOf_sub_le 2 _ _).trans (max_le ?_ (by simp))
  exact (MvPolynomial.degreeOf_add_le 2 _ _).trans (max_le hX0 hX1)

/-- The exponential ODE `odeExp = Z - Y` is exponential-like solvable for every `α ≠ 0`. -/
theorem isExponentialLikeSolvable_odeExp {α : ℂ*} (hα0 : α ≠ 0) :
    IsExponentialLikeSolvable odeExp α :=
  isExponentialLikeSolvable_of_notMem_vars two_notMem_vars_odeExp
    ⟨expTaylor3, isHyperTaylorApprox_odeExp_expTaylor3 hα0⟩

/-- The nonlinear circle ODE `odeCircle = Z ^ 2 + Y ^ 2 - 1` is exponential-like solvable for every
`α ≠ 0`. -/
theorem isExponentialLikeSolvable_odeCircle {α : ℂ*} (hα0 : α ≠ 0) :
    IsExponentialLikeSolvable odeCircle α :=
  isExponentialLikeSolvable_of_notMem_vars two_notMem_vars_odeCircle
    ⟨Polynomial.X, (isHyperTaylor_and_local_odeCircle_X hα0).1⟩

/-- `odeLog = X Z - 1` is not exponential-like solvable for any nonzero infinitesimal `α`. -/
theorem not_isExponentialLikeSolvable_odeLog {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    ¬IsExponentialLikeSolvable odeLog α :=
  fun h ↦ not_exists_isHyperTaylorApprox_shiftOde_odeLog_zero hα hα0 h.1

/-! ### Section 3: Polynomial-Like Solvability and Exact Solution Transport -/

/-- A polynomial differential equation `F ∈ ℂ[Z, Y, X]` is *polynomial-like solvable* with step `α`
if `shiftOde F 0` admits a hyper Taylor approximation and for every hyper Taylor approximation `f₀`
of `shiftOde F 0` and every `x₀ ∈ ℂ`, `f₀(X + x₀)` is a hyper Taylor approximation of
`shiftOde F x₀`. -/
def IsPolynomialLikeSolvable (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) : Prop :=
  (∃ f₀ : ℂ[X], IsHyperTaylorApprox (shiftOde F 0) α f₀) ∧
    ∀ f₀ : ℂ[X], IsHyperTaylorApprox (shiftOde F 0) α f₀ →
      ∀ x₀ : ℂ,
        IsHyperTaylorApprox (shiftOde F x₀) α (f₀.comp (Polynomial.X + Polynomial.C x₀))

theorem isPolynomialLikeSolvable_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) :
    IsPolynomialLikeSolvable F α ↔
      (∃ f₀ : ℂ[X], IsHyperTaylorApprox (shiftOde F 0) α f₀) ∧
        ∀ f₀ : ℂ[X], IsHyperTaylorApprox (shiftOde F 0) α f₀ →
          ∀ x₀ : ℂ,
            IsHyperTaylorApprox (shiftOde F x₀) α (f₀.comp (Polynomial.X + Polynomial.C x₀)) :=
  Iff.rfl

/-- Translation covariance of the hyper-derivative:
`hyperDeriv α (f₀(X + x₀)) x = hyperDeriv α f₀ (x + x₀)`. -/
theorem hyperDeriv_comp_add (α : ℂ*) (f₀ : ℂ[X]) (x₀ : ℂ) (x : ℂ*) :
    hyperDeriv α (f₀.comp (Polynomial.X + Polynomial.C x₀)) x =
      hyperDeriv α f₀ (x + (x₀ : ℂ*)) := by
  simp only [hyperDeriv_def, Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Hypercomplex.coe_ofComplexHom, add_right_comm x α (x₀ : ℂ*)]

/-- Exact translation identity for shifted ODE residuals:
`odeEval (shiftOde F x₀) α (f₀(X + x₀)) x = odeEval F α f₀ (x + x₀)`. -/
theorem odeEval_shiftOde_comp_add (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f₀ : ℂ[X]) (x₀ : ℂ)
    (x : ℂ*) :
    odeEval (shiftOde F x₀) α (f₀.comp (Polynomial.X + Polynomial.C x₀)) x =
      odeEval F α f₀ (x + (x₀ : ℂ*)) := by
  rw [odeEval_shiftOde, odeEval_def, hyperDeriv_comp_add]
  simp only [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Hypercomplex.coe_ofComplexHom]

/-- Standard-part residual polynomial covariance under shift:
`odeStdPartPoly (shiftOde F x₀) (f₀(X + x₀)) = (odeStdPartPoly F f₀)(X + x₀)`. -/
theorem odeStdPartPoly_shiftOde_comp_add (F : MvPolynomial (Fin 3) ℂ) (f₀ : ℂ[X]) (x₀ : ℂ) :
    odeStdPartPoly (shiftOde F x₀) (f₀.comp (Polynomial.X + Polynomial.C x₀)) =
      (odeStdPartPoly F f₀).comp (Polynomial.X + Polynomial.C x₀) := by
  have hderiv : (f₀.comp (Polynomial.X + Polynomial.C x₀)).derivative =
      f₀.derivative.comp (Polynomial.X + Polynomial.C x₀) := by
    rw [Polynomial.derivative_comp]
    simp
  rw [odeStdPartPoly_shiftOde, odeStdPartPoly_def, hderiv]
  let φ₁ : MvPolynomial (Fin 3) ℂ →+* ℂ[X] :=
    (MvPolynomial.aeval
      ![f₀.derivative.comp (Polynomial.X + Polynomial.C x₀),
        f₀.comp (Polynomial.X + Polynomial.C x₀),
        Polynomial.X + Polynomial.C x₀]).toRingHom
  let φ₂ : MvPolynomial (Fin 3) ℂ →+* ℂ[X] :=
    (Polynomial.compRingHom (Polynomial.X + Polynomial.C x₀)).comp
      (MvPolynomial.aeval ![f₀.derivative, f₀, Polynomial.X]).toRingHom
  change φ₁ F = φ₂ F
  suffices h : φ₁ = φ₂ from RingHom.congr_fun h F
  apply MvPolynomial.ringHom_ext'
  · ext1 c; simp [φ₁, φ₂, Polynomial.algebraMap_eq]
  · intro i; fin_cases i <;> simp [φ₁, φ₂]

/-- Exact hyper-solution transport: `f₀` is a hyper-solution of `F` in `ℂ` if and only if
`f₀(X + x₀)` is a hyper-solution of `shiftOde F x₀` in `ℂ`. -/
theorem isHyperSolution_shiftOde_comp_add_iff (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (f₀ : ℂ[X])
    (x₀ : ℂ) :
    IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f₀ ↔
      IsHyperSolution (shiftOde F x₀) α (Set.range Hypercomplex.ofComplex)
        (f₀.comp (Polynomial.X + Polynomial.C x₀)) := by
  simp only [isHyperSolution_range_ofComplex_iff, odeEval_shiftOde_comp_add,
    ← Hypercomplex.ofComplex_add]
  refine ⟨fun h z ↦ h (z + x₀), fun h w ↦ ?_⟩
  simpa only [sub_add_cancel] using h (w - x₀)

/-- Every hyper-solution `f₀` of `F` in `ℂ` transports to a hyper Taylor approximation
`f₀(X + x₀)` of `shiftOde F x₀` for any nonzero infinitesimal `α`. -/
theorem IsHyperSolution.isHyperTaylorApprox_shiftOde_comp_add {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f₀ : ℂ[X]}
    (hsol : IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f₀) (x₀ : ℂ) :
    IsHyperTaylorApprox (shiftOde F x₀) α (f₀.comp (Polynomial.X + Polynomial.C x₀)) :=
  ((isHyperSolution_shiftOde_comp_add_iff F α f₀ x₀).mp hsol).isHyperTaylorApprox hα hα0

/-- Linear-derivative ODE `F(Z, Y, X) = Z - 2 X` corresponding to `f'(x) - 2 x = 0`. -/
def odeLinearDeriv : MvPolynomial (Fin 3) ℂ := varZ - 2 * varX

theorem odeLinearDeriv_def : odeLinearDeriv = varZ - 2 * varX := by rfl

private theorem X_sq_comp_X_add_C (x₀ : ℂ) :
    (Polynomial.X ^ 2 : ℂ[X]).comp (Polynomial.X + Polynomial.C x₀) =
      Polynomial.X ^ 2 + Polynomial.C (2 * x₀) * Polynomial.X + Polynomial.C (x₀ ^ 2) := by
  apply Polynomial.funext; intro z; simp; ring

/-- `X ^ 2` is a hyper-solution of `odeLinearDeriv` in `ℂ` and transports at every center `x₀ ∈ ℂ`
to the hyper-solution (and hyper Taylor approximation) `X ^ 2 + 2 x₀ X + x₀ ^ 2` of
`shiftOde odeLinearDeriv x₀`. -/
theorem isHyperSolution_and_taylor_odeLinearDeriv_transport {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) (x₀ : ℂ) :
    IsHyperSolution odeLinearDeriv α (Set.range Hypercomplex.ofComplex) (Polynomial.X ^ 2) ∧
      IsHyperSolution (shiftOde odeLinearDeriv x₀) α (Set.range Hypercomplex.ofComplex)
        (Polynomial.X ^ 2 + Polynomial.C (2 * x₀) * Polynomial.X + Polynomial.C (x₀ ^ 2)) ∧
      IsHyperTaylorApprox (shiftOde odeLinearDeriv x₀) α
        (Polynomial.X ^ 2 + Polynomial.C (2 * x₀) * Polynomial.X + Polynomial.C (x₀ ^ 2)) := by
  have hsol : IsHyperSolution odeLinearDeriv α (Set.range Hypercomplex.ofComplex)
      (Polynomial.X ^ 2) := by
    rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0]
    apply Polynomial.funext; intro z; simp [odeLinearDeriv_def]; ring
  have htrans : IsHyperSolution (shiftOde odeLinearDeriv x₀) α (Set.range Hypercomplex.ofComplex)
      (Polynomial.X ^ 2 + Polynomial.C (2 * x₀) * Polynomial.X + Polynomial.C (x₀ ^ 2)) := by
    rw [← X_sq_comp_X_add_C x₀]
    exact (isHyperSolution_shiftOde_comp_add_iff odeLinearDeriv α (Polynomial.X ^ 2) x₀).mp hsol
  exact ⟨hsol, htrans, htrans.isHyperTaylorApprox hα hα0⟩

/-- Failure of naive translation `f₀(X + x₀)` when `r ≠ 0` and `x₀ ≠ 0`: if `f₀` is a hyper Taylor
approximation of `F` that is not a hyper-solution of `F` in `ℂ`, then for every nonzero shift
`x₀ ≠ 0`, `f₀(X + x₀)` has nonzero constant residual `r * x₀ ^ n ≠ 0` at `0` and is neither a hyper
Taylor approximation nor a hyper local approximation of `shiftOde F x₀`. -/
theorem not_isHyperTaylorApprox_and_not_local_shiftOde_comp_add {F : MvPolynomial (Fin 3) ℂ}
    {α : ℂ*} (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f₀ : ℂ[X]}
    (hf₀ : IsHyperTaylorApprox F α f₀)
    (hnsol : ¬IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f₀)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) :
    (odeStdPartPoly (shiftOde F x₀) (f₀.comp (Polynomial.X + Polynomial.C x₀))).coeff 0 ≠ 0 ∧
      ¬IsHyperTaylorApprox (shiftOde F x₀) α (f₀.comp (Polynomial.X + Polynomial.C x₀)) ∧
      ¬IsHyperLocalApprox (shiftOde F x₀) α (f₀.comp (Polynomial.X + Polynomial.C x₀)) := by
  obtain ⟨n, r, hn, -, hP⟩ := (isHyperTaylorApprox_iff_canonical hα hα0).mp hf₀
  have hr : r ≠ 0 := by
    rintro rfl
    apply hnsol
    rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0, hP]
    simp
  have hc0 :
      (odeStdPartPoly (shiftOde F x₀) (f₀.comp (Polynomial.X + Polynomial.C x₀))).coeff 0 =
        r * x₀ ^ n := by
    rw [Polynomial.coeff_zero_eq_eval_zero, odeStdPartPoly_shiftOde_comp_add, hP,
      Polynomial.eval_comp]
    simp [Polynomial.eval_monomial]
  have hc_ne :
      (odeStdPartPoly (shiftOde F x₀) (f₀.comp (Polynomial.X + Polynomial.C x₀))).coeff 0 ≠ 0 := by
    rw [hc0]
    exact mul_ne_zero hr (pow_ne_zero n hx₀)
  refine ⟨hc_ne, fun hT ↦ ?_, fun hL ↦ hc_ne ((isHyperLocalApprox_iff_canonical hα hα0).mp hL).1⟩
  obtain ⟨m, s, hm, -, hPm⟩ := (isHyperTaylorApprox_iff_canonical hα hα0).mp hT
  apply hc_ne
  rw [hPm, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hm.ne']

/-- Sharp characterization of polynomial-like solvability for nonzero infinitesimal `α`:
`IsPolynomialLikeSolvable F α` holds if and only if `F` admits a hyper-solution in `ℂ` and every
hyper Taylor approximation of `F` is a hyper-solution of `F` in `ℂ` (`r = 0`). -/
theorem isPolynomialLikeSolvable_iff {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsPolynomialLikeSolvable F α ↔
      (∃ f₀ : ℂ[X], IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f₀) ∧
        ∀ f₀ : ℂ[X], IsHyperTaylorApprox F α f₀ →
          IsHyperSolution F α (Set.range Hypercomplex.ofComplex) f₀ := by
  rw [isPolynomialLikeSolvable_def, shiftOde_zero]
  refine ⟨fun ⟨⟨f₀, hf₀⟩, htrans⟩ ↦ ?_, fun ⟨⟨f₀, hsol₀⟩, hall⟩ ↦ ?_⟩
  · have hall : ∀ g : ℂ[X], IsHyperTaylorApprox F α g →
        IsHyperSolution F α (Set.range Hypercomplex.ofComplex) g := fun g hg ↦ by
      by_contra hnsol
      exact (not_isHyperTaylorApprox_and_not_local_shiftOde_comp_add hα hα0 hg hnsol
        one_ne_zero).2.1 (htrans g hg 1)
    exact ⟨⟨f₀, hall f₀ hf₀⟩, hall⟩
  · exact ⟨⟨f₀, hsol₀.isHyperTaylorApprox hα hα0⟩, fun g hg x₀ ↦
      (hall g hg).isHyperTaylorApprox_shiftOde_comp_add hα hα0 x₀⟩

/-- `odeLog = X Z - 1` is not polynomial-like solvable for any nonzero infinitesimal `α`. -/
theorem not_isPolynomialLikeSolvable_odeLog {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    ¬IsPolynomialLikeSolvable odeLog α :=
  fun h ↦ not_exists_isHyperTaylorApprox_shiftOde_odeLog_zero hα hα0 h.1

/-! ### Section 3: Logarithm-Like Solvability and Scaling Proofs -/

/-- A polynomial differential equation `F ∈ ℂ[Z, Y, X]` is *logarithm-like solvable* with step `α`
if `shiftOde F 1` admits a hyper Taylor approximation and for every hyper Taylor approximation `f₁`
of `shiftOde F 1` and every nonzero `x₀ ∈ ℂ`, `f₁(x₀⁻¹ * X)` is a hyper Taylor approximation of
`shiftOde F x₀`. -/
def IsLogarithmLikeSolvable (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) : Prop :=
  (∃ f₁ : ℂ[X], IsHyperTaylorApprox (shiftOde F 1) α f₁) ∧
    ∀ f₁ : ℂ[X], IsHyperTaylorApprox (shiftOde F 1) α f₁ →
      ∀ x₀ : ℂ, x₀ ≠ 0 →
        IsHyperTaylorApprox (shiftOde F x₀) α (f₁.comp (Polynomial.C x₀⁻¹ * Polynomial.X))

theorem isLogarithmLikeSolvable_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) :
    IsLogarithmLikeSolvable F α ↔
      (∃ f₁ : ℂ[X], IsHyperTaylorApprox (shiftOde F 1) α f₁) ∧
        ∀ f₁ : ℂ[X], IsHyperTaylorApprox (shiftOde F 1) α f₁ →
          ∀ x₀ : ℂ, x₀ ≠ 0 →
            IsHyperTaylorApprox (shiftOde F x₀) α (f₁.comp (Polynomial.C x₀⁻¹ * Polynomial.X)) :=
  Iff.rfl

/-- Scaling identity for the hyper-derivative of `f₁(x₀⁻¹ * X)` (`x₀ ≠ 0`):
`hyperDeriv α (f₁(x₀⁻¹ * X)) x = x₀⁻¹ * hyperDeriv (α / x₀) f₁ (x / x₀)`. -/
theorem hyperDeriv_comp_C_inv_mul {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (α : ℂ*) (f₁ : ℂ[X]) (x : ℂ*) :
    hyperDeriv α (f₁.comp (Polynomial.C x₀⁻¹ * Polynomial.X)) x =
      (x₀ : ℂ*)⁻¹ * hyperDeriv (α / (x₀ : ℂ*)) f₁ (x / (x₀ : ℂ*)) := by
  have hx₀' : (x₀ : ℂ*) ≠ 0 := Hypercomplex.ofComplex_eq_zero.not.mpr hx₀
  have hmul : ∀ w : ℂ*, ((x₀⁻¹ : ℂ) : ℂ*) * w = w / (x₀ : ℂ*) := fun w ↦ by
    rw [Hypercomplex.ofComplex_inv, inv_mul_eq_div]
  simp only [hyperDeriv_def, Polynomial.eval₂_comp, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Hypercomplex.coe_ofComplexHom, hmul, add_div]
  set Δ : ℂ* :=
    f₁.eval₂ Hypercomplex.ofComplexHom (x / (x₀ : ℂ*) + α / (x₀ : ℂ*)) -
      f₁.eval₂ Hypercomplex.ofComplexHom (x / (x₀ : ℂ*))
  by_cases hα0 : α = 0
  · simp [hα0]
  · field_simp [hx₀', hα0]

private theorem add_mul_hyperDeriv_comp_C_inv_mul {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (α : ℂ*) (f₁ : ℂ[X])
    (x : ℂ*) :
    (x + (x₀ : ℂ*)) * hyperDeriv α (f₁.comp (Polynomial.C x₀⁻¹ * Polynomial.X)) x =
      (x / (x₀ : ℂ*) + 1) * hyperDeriv (α / (x₀ : ℂ*)) f₁ (x / (x₀ : ℂ*)) := by
  have hx₀' : (x₀ : ℂ*) ≠ 0 := Hypercomplex.ofComplex_eq_zero.not.mpr hx₀
  rw [hyperDeriv_comp_C_inv_mul hx₀, ← mul_assoc]
  congr 1
  rw [add_mul, div_eq_mul_inv, mul_inv_cancel₀ hx₀']

private def scaleBivar (c : ℂ) (G : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C c *
    MvPolynomial.aeval ![MvPolynomial.C c * bivarX, MvPolynomial.C c * bivarY] G

private theorem evalBivar_scaleBivar (c : ℂ) (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ*) :
    evalBivar (scaleBivar c G) x y =
      (c : ℂ*) * evalBivar G ((c : ℂ*) * x) ((c : ℂ*) * y) := by
  rw [scaleBivar, evalBivar_mul, evalBivar_C]
  congr 1
  rw [evalBivar_def, evalBivar_def]
  let ψ₁ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    (MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![x, y]).comp
      (MvPolynomial.aeval ![MvPolynomial.C c * bivarX, MvPolynomial.C c * bivarY]).toRingHom
  let ψ₂ : MvPolynomial (Fin 2) ℂ →+* ℂ* :=
    MvPolynomial.eval₂Hom Hypercomplex.ofComplexHom ![(c : ℂ*) * x, (c : ℂ*) * y]
  change ψ₁ G = ψ₂ G
  suffices h : ψ₁ = ψ₂ from RingHom.congr_fun h G
  apply MvPolynomial.ringHom_ext'
  · ext1 a; simp [ψ₁, ψ₂]
  · intro i; fin_cases i <;> simp [ψ₁, ψ₂, bivarX_def, bivarY_def]

private theorem degreeOf_zero_sum_le {ι : Type*} (s : Finset ι)
    (t : ι → MvPolynomial (Fin 2) ℂ) (B : ℕ)
    (ht : ∀ m ∈ s, (t m).degreeOf 0 ≤ B) :
    (∑ m ∈ s, t m).degreeOf 0 ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_add_le 0 _ _).trans
      (max_le (ht a (Finset.mem_insert_self a s))
        (ih fun m hm ↦ ht m (Finset.mem_insert_of_mem hm)))

private theorem degreeOf_zero_bivarX_pow_le (k : ℕ) : (bivarX ^ k).degreeOf 0 ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans (by simpa using Nat.add_le_add_right ih 1)

private theorem degreeOf_zero_bivarY_pow (k : ℕ) : (bivarY ^ k).degreeOf 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.eq_zero_of_le_zero
    rw [pow_succ]
    exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans (by simp [ih])

private theorem degreeOf_zero_scaleBivar_le (c : ℂ) (G : MvPolynomial (Fin 2) ℂ) :
    (scaleBivar c G).degreeOf 0 ≤ G.degreeOf 0 := by
  rw [scaleBivar]
  refine (MvPolynomial.degreeOf_C_mul_le _ 0 c).trans ?_
  conv_lhs => rw [MvPolynomial.as_sum G]
  rw [map_sum]
  refine degreeOf_zero_sum_le G.support _ (G.degreeOf 0) fun m hm ↦ ?_
  have hm0 : m 0 ≤ G.degreeOf 0 := MvPolynomial.le_degreeOf_of_mem_support 0 hm
  have hterm : MvPolynomial.aeval ![MvPolynomial.C c * bivarX, MvPolynomial.C c * bivarY]
      (MvPolynomial.monomial m (G.coeff m)) =
      MvPolynomial.C (G.coeff m * c ^ (m 0) * c ^ (m 1)) * (bivarX ^ (m 0) * bivarY ^ (m 1)) := by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_pow,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_pow, mul_pow, map_mul, map_mul, map_pow, map_pow]
    ring
  rw [hterm]
  refine (MvPolynomial.degreeOf_C_mul_le _ 0 _).trans ?_
  refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
  rw [degreeOf_zero_bivarY_pow, add_zero]
  exact (degreeOf_zero_bivarX_pow_le (m 0)).trans hm0

/-- General homogeneous scaling transfer from center `1` to any nonzero center `x₀ ∈ ℂ`. -/
private theorem isHyperTaylorApprox_of_scale_eval {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f₁ : ℂ[X]}
    (hf₁ : IsHyperTaylorApprox (shiftOde F 1) α f₁) {x₀ : ℂ} (hx₀ : x₀ ≠ 0)
    (hscale : ∀ x : ℂ*,
      odeEval (shiftOde F x₀) α (f₁.comp (Polynomial.C x₀⁻¹ * Polynomial.X)) x =
        odeEval (shiftOde F 1) (α / (x₀ : ℂ*)) f₁ (x / (x₀ : ℂ*))) :
    IsHyperTaylorApprox (shiftOde F x₀) α (f₁.comp (Polynomial.C x₀⁻¹ * Polynomial.X)) := by
  obtain ⟨n, r, hn, hdeg, hP⟩ := (isHyperTaylorApprox_iff_canonical hα hα0).mp hf₁
  have hx₀' : (x₀ : ℂ*) ≠ 0 := Hypercomplex.ofComplex_eq_zero.not.mpr hx₀
  have hαx₀ : α / (x₀ : ℂ*) ≠ 0 := div_ne_zero hα0 hx₀'
  let Gs : MvPolynomial (Fin 2) ℂ := scaleBivar x₀⁻¹ (odeInfinitesimalPoly (shiftOde F 1) f₁)
  have hdeg' : (MvPolynomial.finSuccEquiv ℂ 1 Gs).degree < (n : WithBot ℕ) :=
    (degree_finSuccEquiv_lt_coe_iff hn).mpr
      ((degreeOf_zero_scaleBivar_le x₀⁻¹ _).trans_lt hdeg)
  rw [isHyperTaylorApprox_def]
  refine ⟨Gs, n, r * (x₀⁻¹) ^ n, hn, hdeg', fun x ↦ ?_⟩
  rw [hscale x, odeEval_decomp (shiftOde F 1) hαx₀ f₁ (x / (x₀ : ℂ*)), hP,
    Polynomial.eval₂_monomial, Hypercomplex.coe_ofComplexHom]
  have hmul : ∀ w : ℂ*, w / (x₀ : ℂ*) = ((x₀⁻¹ : ℂ) : ℂ*) * w := fun w ↦ by
    rw [Hypercomplex.ofComplex_inv, inv_mul_eq_div]
  dsimp only [Gs]
  rw [evalBivar_scaleBivar, ← hmul x, ← hmul α]
  push_cast
  rw [div_pow, div_eq_mul_inv (x ^ n), inv_pow, div_eq_mul_inv α]
  ring

/-- `odeLog = X Z - 1` is logarithm-like solvable for every nonzero infinitesimal `α : ℂ*`. -/
theorem isLogarithmLikeSolvable_odeLog {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsLogarithmLikeSolvable odeLog α := by
  refine ⟨⟨Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2,
      isHyperTaylorApprox_shiftOde_odeLog_one hα0⟩, fun f₁ hf₁ x₀ hx₀ ↦ ?_⟩
  refine isHyperTaylorApprox_of_scale_eval hα hα0 hf₁ hx₀ fun x ↦ ?_
  rw [odeLog_def]
  simp only [shiftOde_sub, shiftOde_mul, shiftOde_varX, shiftOde_varZ, shiftOde_one,
    odeEval_sub, odeEval_add, odeEval_mul, odeEval_varX, odeEval_varZ, odeEval_C, odeEval_one,
    Hypercomplex.ofComplex_one, add_mul_hyperDeriv_comp_C_inv_mul hx₀]

/-- Reciprocal-power polynomial ODE `F(Z, Y, X) = X Z + n Y` corresponding to
`x f'(x) + n f(x) = 0`. -/
def odeRecip (n : ℕ) : MvPolynomial (Fin 3) ℂ :=
  varX * varZ + (n : MvPolynomial (Fin 3) ℂ) * varY

theorem odeRecip_def (n : ℕ) :
    odeRecip n = varX * varZ + (n : MvPolynomial (Fin 3) ℂ) * varY := by rfl

/-- Exact residual of `1 - X + X ^ 2` in `shiftOde (odeRecip 1) 1`: `3 * x ^ 2 + α * (x + 1)`. -/
theorem odeEval_shiftOde_odeRecip_one_quad {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval (shiftOde (odeRecip 1) 1) α (1 - Polynomial.X + Polynomial.X ^ 2) x =
      3 * x ^ 2 + α * (x + 1) := by
  rw [odeRecip_def]
  simp only [Nat.cast_one, one_mul, shiftOde_add_poly, shiftOde_mul, shiftOde_varX,
    shiftOde_varZ, shiftOde_varY, odeEval_add, odeEval_mul, odeEval_varX, odeEval_C,
    odeEval_varZ, odeEval_varY, Hypercomplex.ofComplex_one, hyperDeriv_def,
    Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X,
    Polynomial.eval₂_X_pow]
  have hq : ((1 - (x + α) + (x + α) ^ 2 - (1 - x + x ^ 2)) / α) = -1 + 2 * x + α := by
    rw [div_eq_iff hα0]; ring
  rw [hq]; ring

/-- At `n = 1`, `1 - X + X ^ 2` is a hyper Taylor approximation of `shiftOde (odeRecip 1) 1` with
nonvanishing leading coefficient (`r = 3 ≠ 0`). -/
theorem isHyperTaylorApprox_shiftOde_odeRecip_one {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsHyperTaylorApprox (shiftOde (odeRecip 1) 1) α (1 - Polynomial.X + Polynomial.X ^ 2) ∧
      ¬IsHyperSolution (shiftOde (odeRecip 1) 1) α (Set.range Hypercomplex.ofComplex)
        (1 - Polynomial.X + Polynomial.X ^ 2) := by
  let G : MvPolynomial (Fin 2) ℂ := bivarX + 1
  have hle : G.degreeOf 0 ≤ 1 := (MvPolynomial.degreeOf_add_le 0 bivarX 1).trans (by simp)
  have hdeg : (MvPolynomial.finSuccEquiv ℂ 1 G).degree < ((2 : ℕ) : WithBot ℕ) :=
    (degree_finSuccEquiv_lt_coe_iff (n := 2) (by decide)).mpr (hle.trans_lt Nat.one_lt_two)
  have hT : IsHyperTaylorApprox (shiftOde (odeRecip 1) 1) α
      (1 - Polynomial.X + Polynomial.X ^ 2) := by
    rw [isHyperTaylorApprox_def]
    refine ⟨G, 2, 3, by decide, hdeg, fun x ↦ ?_⟩
    rw [odeEval_shiftOde_odeRecip_one_quad hα0]
    simp [G, ofComplex_ofNat_transport]
  refine ⟨hT, ?_⟩
  rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0]
  intro h0
  have h1 := congrArg (fun p : ℂ[X] ↦ p.eval 1) h0
  rw [odeStdPartPoly_shiftOde, odeRecip_def, varX_def, varZ_def, varY_def] at h1
  simp at h1
  norm_num at h1

/-- For every `n ≥ 1` and nonzero infinitesimal `α`, the linear Taylor polynomial
`1 - C n * X` satisfies `(1 - C n * X).eval 0 = 1` and is a hyper Taylor approximation of
`shiftOde (odeRecip n) 1` with nonvanishing leading residual (`r = -(n + n ^ 2) ≠ 0`). -/
theorem isHyperTaylorApprox_shiftOde_odeRecip_linear {n : ℕ} (hn : 0 < n) {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    (1 - Polynomial.C (n : ℂ) * Polynomial.X).eval 0 = 1 ∧
      IsHyperTaylorApprox (shiftOde (odeRecip n) 1) α
        (1 - Polynomial.C (n : ℂ) * Polynomial.X) ∧
      ¬IsHyperSolution (shiftOde (odeRecip n) 1) α (Set.range Hypercomplex.ofComplex)
        (1 - Polynomial.C (n : ℂ) * Polynomial.X) := by
  set f₁ : ℂ[X] := 1 - Polynomial.C (n : ℂ) * Polynomial.X
  have heq : ∀ x : ℂ*, odeEval (shiftOde (odeRecip n) 1) α f₁ x =
      -(((n : ℂ) + (n : ℂ) ^ 2) : ℂ*) * x ^ 1 + α * evalBivar 0 x α := fun x ↦ by
    rw [odeRecip_def]
    simp only [f₁, shiftOde_add_poly, shiftOde_mul, shiftOde_varX, shiftOde_varZ,
      shiftOde_natCast, shiftOde_varY, odeEval_add, odeEval_mul, odeEval_varX, odeEval_C,
      odeEval_varZ, odeEval_natCast, odeEval_varY, Hypercomplex.ofComplex_one, hyperDeriv_def,
      Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Hypercomplex.coe_ofComplexHom, Hypercomplex.ofComplex_natCast,
      evalBivar_zero, mul_zero, add_zero, pow_one]
    have hq : ((1 - (n : ℂ*) * (x + α) - (1 - (n : ℂ*) * x)) / α) = -(n : ℂ*) := by
      rw [div_eq_iff hα0]; ring
    rw [hq]; ring
  have hdeg : (MvPolynomial.finSuccEquiv ℂ 1 (0 : MvPolynomial (Fin 2) ℂ)).degree <
      ((1 : ℕ) : WithBot ℕ) :=
    (degree_finSuccEquiv_lt_coe_iff zero_lt_one).mpr (by simp)
  have hT : IsHyperTaylorApprox (shiftOde (odeRecip n) 1) α f₁ := by
    rw [isHyperTaylorApprox_def]
    exact ⟨0, 1, -((n : ℂ) + (n : ℂ) ^ 2), zero_lt_one, hdeg, fun x ↦ by simpa using heq x⟩
  refine ⟨by simp [f₁], hT, ?_⟩
  rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0]
  have hP : odeStdPartPoly (shiftOde (odeRecip n) 1) f₁ =
      Polynomial.monomial 1 (-((n : ℂ) + (n : ℂ) ^ 2)) :=
    (eq_odeStdPartPoly_and_odeInfinitesimalPoly (G := 0) hα hα0 fun x ↦ by
      rw [heq x, Polynomial.eval₂_monomial, Hypercomplex.coe_ofComplexHom]; push_cast; ring).1.symm
  rw [hP, Polynomial.monomial_eq_zero_iff, neg_eq_zero]
  intro hsum
  have hsum' : ((n + n ^ 2 : ℕ) : ℂ) = 0 := by push_cast; exact hsum
  exact Nat.cast_ne_zero.mpr (by positivity) hsum'

/-- For every `n : ℕ` and nonzero infinitesimal `α : ℂ*`, `odeRecip n = X Z + n Y` is
logarithm-like solvable. -/
theorem isLogarithmLikeSolvable_odeRecip (n : ℕ) {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsLogarithmLikeSolvable (odeRecip n) α := by
  have hzero :
      IsHyperSolution (shiftOde (odeRecip n) 1) α (Set.range Hypercomplex.ofComplex) 0 := by
    rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0,
      odeStdPartPoly_shiftOde, odeRecip_def, varX_def, varZ_def, varY_def]
    apply Polynomial.funext; intro z; simp
  refine ⟨⟨0, hzero.isHyperTaylorApprox hα hα0⟩, fun f₁ hf₁ x₀ hx₀ ↦ ?_⟩
  refine isHyperTaylorApprox_of_scale_eval hα hα0 hf₁ hx₀ fun x ↦ ?_
  have hmul : ((x₀⁻¹ : ℂ) : ℂ*) * x = x / (x₀ : ℂ*) := by
    rw [Hypercomplex.ofComplex_inv, inv_mul_eq_div]
  rw [odeRecip_def]
  simp only [shiftOde_add_poly, shiftOde_mul, shiftOde_varX, shiftOde_varZ, shiftOde_natCast,
    shiftOde_varY, odeEval_add, odeEval_mul, odeEval_varX, odeEval_C, odeEval_varZ,
    odeEval_natCast, odeEval_varY, Hypercomplex.ofComplex_one,
    add_mul_hyperDeriv_comp_C_inv_mul hx₀, Polynomial.eval₂_comp, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Hypercomplex.coe_ofComplexHom, hmul]

/-! ### Section 3: Flat-Solution ODE (`2 f - x ^ 3 f'`) and Uniqueness of `f = 0` -/

/-- Singular flat-solution ODE `F(Z, Y, X) = 2 Y - X ^ 3 Z` corresponding to
`2 f(x) - x ^ 3 f'(x) = 0`. -/
def odeFlat : MvPolynomial (Fin 3) ℂ := 2 * varY - varX ^ 3 * varZ

theorem odeFlat_def : odeFlat = 2 * varY - varX ^ 3 * varZ := by rfl

@[simp]
theorem odeStdPartPoly_odeFlat (f : ℂ[X]) :
    odeStdPartPoly odeFlat f = 2 * f - Polynomial.X ^ 3 * f.derivative := by
  simp [odeFlat_def]

private theorem coeff_X_cube_mul_derivative_natTrailingDegree {f : ℂ[X]} :
    (Polynomial.X ^ 3 * f.derivative).coeff f.natTrailingDegree = 0 := by
  rcases lt_or_ge f.natTrailingDegree 3 with hlt | hge
  · exact Polynomial.coeff_X_pow_mul' f.derivative 3 f.natTrailingDegree |>.trans
      (ite_eq_right (not_le_of_gt hlt))
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hge
    rw [hj, Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative]
    have hj_lt : j + 1 < f.natTrailingDegree := by omega
    rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj_lt, zero_mul]

/-- For `f ≠ 0`, `odeStdPartPoly odeFlat f = 2 f - X ^ 3 f'` is never of the form `monomial n r`
with `0 < n`. -/
theorem odeStdPartPoly_odeFlat_ne_monomial_of_ne_zero {f : ℂ[X]} (hf : f ≠ 0) {n : ℕ}
    (hn : 0 < n) (r : ℂ) :
    odeStdPartPoly odeFlat f ≠ Polynomial.monomial n r := by
  set m : ℕ := f.natTrailingDegree
  have hfm : f.coeff m ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hf
  have hPm : (odeStdPartPoly odeFlat f).coeff m ≠ 0 := by
    rw [odeStdPartPoly_odeFlat, Polynomial.coeff_sub,
      coeff_X_cube_mul_derivative_natTrailingDegree, sub_zero, two_mul, Polynomial.coeff_add,
      ← two_mul]
    exact mul_ne_zero two_ne_zero hfm
  by_cases hd : f.natDegree = 0
  · have hm0 : m = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natTrailingDegree_le_natDegree f).trans hd.le)
    intro hmon
    apply hPm
    rw [hm0, hmon, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hn.ne']
  · have hd_pos : 0 < f.natDegree := Nat.pos_of_ne_zero hd
    set d : ℕ := f.natDegree
    have hPd2 : (odeStdPartPoly odeFlat f).coeff (d + 2) ≠ 0 := by
      have hfd2 : (2 * f).coeff (d + 2) = 0 := by
        rw [two_mul, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          add_zero]
      have hhi : (Polynomial.X ^ 3 * f.derivative).coeff (d + 2) =
          f.coeff d * (d : ℂ) := by
        have hd_eq : d + 2 = (d - 1) + 3 := by omega
        rw [hd_eq, Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative,
          Nat.sub_add_cancel hd_pos]
        simp [Nat.cast_sub hd_pos]
      rw [odeStdPartPoly_odeFlat, Polynomial.coeff_sub, hfd2, hhi, zero_sub, neg_ne_zero]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf) (Nat.cast_ne_zero.mpr hd)
    have hne_idx : m ≠ d + 2 :=
      ne_of_lt ((Polynomial.natTrailingDegree_le_natDegree f).trans_lt (by omega))
    intro hmon
    by_cases hnm : n = m
    · subst hnm
      apply hPd2
      rw [hmon, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hne_idx]
    · apply hPm
      rw [hmon, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hnm]

/-- For every nonzero infinitesimal `α : ℂ*`, `f = 0` is the unique hyper Taylor approximation of
`odeFlat = 2 Y - X ^ 3 Z`. -/
theorem isHyperTaylorApprox_odeFlat_iff {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) (f : ℂ[X]) :
    IsHyperTaylorApprox odeFlat α f ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · by_contra hne
    obtain ⟨n, r, hn, -, hP⟩ := (isHyperTaylorApprox_iff_canonical hα hα0).mp hf
    exact odeStdPartPoly_odeFlat_ne_monomial_of_ne_zero hne hn r hP
  · subst hf
    have hsol : IsHyperSolution odeFlat α (Set.range Hypercomplex.ofComplex) 0 := by
      rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0]
      simp
    exact hsol.isHyperTaylorApprox hα hα0

/-- Because `f = 0` is its unique hyper Taylor approximation (and is a hyper-solution in `ℂ`),
`odeFlat = 2 Y - X ^ 3 Z` is unconditionally polynomial-like solvable for every nonzero
infinitesimal `α : ℂ*`. -/
theorem isPolynomialLikeSolvable_odeFlat {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsPolynomialLikeSolvable odeFlat α := by
  have hsol0 : IsHyperSolution odeFlat α (Set.range Hypercomplex.ofComplex) 0 := by
    rw [isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0]
    simp
  rw [isPolynomialLikeSolvable_iff hα hα0]
  refine ⟨⟨0, hsol0⟩, fun f₀ hf₀ ↦ ?_⟩
  rwa [(isHyperTaylorApprox_odeFlat_iff hα hα0 f₀).mp hf₀]

/-! ### Section 4: Initial Value Feasible Sets and Shifted IVPs -/

/-- Feasible set `{f ∈ ℂ[X] | f.eval x₀ = y₀}` of complex polynomials satisfying the initial value
condition `f(x₀) = y₀`. -/
def ivpFeasibleSet (x₀ y₀ : ℂ) : Set ℂ[X] :=
  {f : ℂ[X] | f.eval x₀ = y₀}

theorem ivpFeasibleSet_def (x₀ y₀ : ℂ) :
    ivpFeasibleSet x₀ y₀ = {f : ℂ[X] | f.eval x₀ = y₀} := by rfl

@[simp, grind =]
theorem mem_ivpFeasibleSet_iff {x₀ y₀ : ℂ} {f : ℂ[X]} :
    f ∈ ivpFeasibleSet x₀ y₀ ↔ f.eval x₀ = y₀ := Iff.rfl

/-- Membership in `ivpFeasibleSet 0 y₀` is equivalent to `f.coeff 0 = y₀`. -/
theorem mem_ivpFeasibleSet_zero_iff_coeff_zero {y₀ : ℂ} {f : ℂ[X]} :
    f ∈ ivpFeasibleSet 0 y₀ ↔ f.coeff 0 = y₀ := by
  rw [mem_ivpFeasibleSet_iff, Polynomial.coeff_zero_eq_eval_zero]

/-- In particular, `f ∈ ivpFeasibleSet 0 1 ↔ f.coeff 0 = 1`. -/
theorem mem_ivpFeasibleSet_zero_one_iff {f : ℂ[X]} :
    f ∈ ivpFeasibleSet 0 1 ↔ f.coeff 0 = 1 :=
  mem_ivpFeasibleSet_zero_iff_coeff_zero

/-- Linearity of `hyperDeriv` with respect to complex scalar multiplication `c • f`. -/
theorem hyperDeriv_smul (α : ℂ*) (c : ℂ) (f : ℂ[X]) (x : ℂ*) :
    hyperDeriv α (c • f) x = (c : ℂ*) * hyperDeriv α f x := by
  rw [Polynomial.smul_eq_C_mul]
  simp only [hyperDeriv_def, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Hypercomplex.coe_ofComplexHom, ← mul_sub, mul_div_assoc]

/-- Homogeneity of `odeEval odeExp`: `odeEval odeExp α (c • f) x = c * odeEval odeExp α f x`. -/
theorem odeEval_odeExp_smul (α : ℂ*) (c : ℂ) (f : ℂ[X]) (x : ℂ*) :
    odeEval odeExp α (c • f) x = (c : ℂ*) * odeEval odeExp α f x := by
  rw [odeExp_def, odeEval_sub, odeEval_sub, odeEval_varZ, odeEval_varZ, odeEval_varY,
    odeEval_varY, hyperDeriv_smul, Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Hypercomplex.coe_ofComplexHom, mul_sub]

/-- Scalar-multiple invariance of `IsHyperTaylorApprox odeExp α`: if `f` is a hyper Taylor
approximation of `odeExp`, then so is `c • f` for every `c ∈ ℂ`. -/
theorem IsHyperTaylorApprox.smul_odeExp {α : ℂ*} {f : ℂ[X]}
    (hf : IsHyperTaylorApprox odeExp α f) (c : ℂ) :
    IsHyperTaylorApprox odeExp α (c • f) := by
  rw [isHyperTaylorApprox_def] at hf ⊢
  obtain ⟨G, n, r, hn, hdeg, hEq⟩ := hf
  have hdeg' : (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.C c * G)).degree < (n : WithBot ℕ) :=
    (degree_finSuccEquiv_lt_coe_iff hn).mpr
      ((MvPolynomial.degreeOf_C_mul_le G 0 c).trans_lt
        ((degree_finSuccEquiv_lt_coe_iff hn).mp hdeg))
  refine ⟨MvPolynomial.C c * G, n, c * r, hn, hdeg', fun x ↦ ?_⟩
  rw [odeEval_odeExp_smul, hEq x, evalBivar_mul, evalBivar_C]
  push_cast
  ring

/-- Shifted feasible set `{f ∈ ℂ[X] | f.comp (X - C t) ∈ P}` of an initial value problem at center
point `t ∈ ℂ`. -/
def shiftFeasibleSet (P : Set ℂ[X]) (t : ℂ) : Set ℂ[X] :=
  {f : ℂ[X] | f.comp (Polynomial.X - Polynomial.C t) ∈ P}

theorem shiftFeasibleSet_def (P : Set ℂ[X]) (t : ℂ) :
    shiftFeasibleSet P t = {f : ℂ[X] | f.comp (Polynomial.X - Polynomial.C t) ∈ P} := by rfl

theorem mem_shiftFeasibleSet_iff {P : Set ℂ[X]} {t : ℂ} {f : ℂ[X]} :
    f ∈ shiftFeasibleSet P t ↔ f.comp (Polynomial.X - Polynomial.C t) ∈ P := Iff.rfl

@[simp]
theorem shiftFeasibleSet_zero (P : Set ℂ[X]) : shiftFeasibleSet P 0 = P := by
  ext f
  simp [shiftFeasibleSet_def]

@[simp]
theorem shiftFeasibleSet_add (P : Set ℂ[X]) (s t : ℂ) :
    shiftFeasibleSet (shiftFeasibleSet P s) t = shiftFeasibleSet P (s + t) := by
  ext f
  simp only [mem_shiftFeasibleSet_iff, Polynomial.comp_assoc]
  have hcomp : (Polynomial.X - Polynomial.C t).comp (Polynomial.X - Polynomial.C s) =
      Polynomial.X - Polynomial.C (s + t) := by
    apply Polynomial.funext; intro z; simp; ring
  rw [hcomp]

@[simp]
theorem mem_shiftFeasibleSet_ivpFeasibleSet (x₀ y₀ t : ℂ) (f : ℂ[X]) :
    f ∈ shiftFeasibleSet (ivpFeasibleSet x₀ y₀) t ↔ f.eval (x₀ - t) = y₀ := by
  simp [mem_shiftFeasibleSet_iff]

@[simp]
theorem comp_add_mem_shiftFeasibleSet_iff (P : Set ℂ[X]) (t : ℂ) (f₀ : ℂ[X]) :
    f₀.comp (Polynomial.X + Polynomial.C t) ∈ shiftFeasibleSet P t ↔ f₀ ∈ P := by
  rw [mem_shiftFeasibleSet_iff, Polynomial.comp_assoc]
  have hid : (Polynomial.X + Polynomial.C t).comp (Polynomial.X - Polynomial.C t) =
      Polynomial.X := by
    apply Polynomial.funext; intro z; simp
  rw [hid, Polynomial.comp_X]

/-! ### Section 4: Good and Bad Examples of Transported IVPs -/

/-- Exact transported family `f_t(X) = (X + t) ^ 2` solving `(odeLinearDeriv, ivpFeasibleSet 0 0)`
at every center `t ∈ ℂ`. -/
def goodExampleFamily (t : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C t) ^ 2

theorem goodExampleFamily_def (t : ℂ) :
    goodExampleFamily t = (Polynomial.X + Polynomial.C t) ^ 2 := by rfl

@[simp]
theorem eval_zero_goodExampleFamily (t : ℂ) : (goodExampleFamily t).eval 0 = t ^ 2 := by
  simp [goodExampleFamily_def]

/-- `goodExampleFamily t` belongs to `shiftFeasibleSet (ivpFeasibleSet 0 0) t` for every `t ∈ ℂ`.
-/
theorem goodExampleFamily_mem_shiftFeasibleSet (t : ℂ) :
    goodExampleFamily t ∈ shiftFeasibleSet (ivpFeasibleSet 0 0) t := by
  simp [goodExampleFamily_def]

/-- For every `t ∈ ℂ` and nonzero infinitesimal `α : ℂ*`, `goodExampleFamily t` is a hyper-solution
(and hyper Taylor approximation) of `shiftOde odeLinearDeriv t` in `ℂ`. -/
theorem isHyperSolution_goodExampleFamily (t : ℂ) {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsHyperSolution (shiftOde odeLinearDeriv t) α (Set.range Hypercomplex.ofComplex)
        (goodExampleFamily t) ∧
      IsHyperTaylorApprox (shiftOde odeLinearDeriv t) α (goodExampleFamily t) := by
  have heq : goodExampleFamily t =
      (Polynomial.X ^ 2 : ℂ[X]).comp (Polynomial.X + Polynomial.C t) := by
    simp [goodExampleFamily_def]
  rw [heq, X_sq_comp_X_add_C]
  exact (isHyperSolution_and_taylor_odeLinearDeriv_transport hα hα0 t).2

/-- Explicit polynomials and evaluations of `goodExampleFamily` at `t = 0, 1, 2`. -/
theorem goodExampleFamily_zero_one_two_props :
    goodExampleFamily 0 = Polynomial.X ^ 2 ∧
      (goodExampleFamily 0).eval 0 = 0 ∧
      goodExampleFamily 1 = Polynomial.X ^ 2 + 2 * Polynomial.X + 1 ∧
      (goodExampleFamily 1).eval (-1) = 0 ∧
      (goodExampleFamily 1).eval 0 = 1 ∧
      goodExampleFamily 2 = Polynomial.X ^ 2 + 4 * Polynomial.X + 4 ∧
      (goodExampleFamily 2).eval (-2) = 0 ∧
      (goodExampleFamily 2).eval 0 = 4 := by
  refine ⟨?_, by simp, ?_, by simp [goodExampleFamily_def],
    by norm_num [eval_zero_goodExampleFamily], ?_, by simp [goodExampleFamily_def],
    by norm_num [eval_zero_goodExampleFamily]⟩
  · apply Polynomial.funext; intro z; simp [goodExampleFamily_def]
  · apply Polynomial.funext; intro z; simp [goodExampleFamily_def]; ring
  · apply Polynomial.funext; intro z; simp [goodExampleFamily_def]; ring

/-- Quadratic Taylor polynomial `1 + X + (1 / 2) X ^ 2` for `(odeExp, f(0) = 1)` at `t = 0`. -/
def badExample0 : ℂ[X] :=
  1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2

/-- Rescaled quadratic polynomial `2 + 2 X + X ^ 2` satisfying `f₁(-1) = 1` for `odeExp` at
`t = 1`. -/
def badExample1 : ℂ[X] :=
  2 + 2 * Polynomial.X + Polynomial.X ^ 2

/-- Quadratic polynomial `1 + X + (1 / 2) X ^ 2` satisfying `f₂(-2) = 1` for `odeExp` at `t = 2`.
-/
def badExample2 : ℂ[X] :=
  1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2

theorem badExample0_def :
    badExample0 = 1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2 := by rfl
theorem badExample1_def : badExample1 = 2 + 2 * Polynomial.X + Polynomial.X ^ 2 := by rfl
theorem badExample2_def :
    badExample2 = 1 + Polynomial.X + Polynomial.C (1 / 2) * Polynomial.X ^ 2 := by rfl

/-- Exact residual of `badExample0` in `odeExp`: `-(1 / 2) * x ^ 2 + (1 / 2) * α`. -/
theorem odeEval_odeExp_badExample0 {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval odeExp α badExample0 x = -(1 / 2 : ℂ*) * x ^ 2 + (1 / 2 : ℂ*) * α := by
  simp only [odeExp_def, odeEval_sub, odeEval_varZ, odeEval_varY, badExample0_def, hyperDeriv_def,
    Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Hypercomplex.coe_ofComplexHom,
    Hypercomplex.ofComplex_div, Hypercomplex.ofComplex_one, ofComplex_ofNat_transport]
  rw [sub_eq_iff_eq_add, div_eq_iff hα0]
  ring

/-- `badExample0` belongs to `ivpFeasibleSet 0 1` and is a hyper Taylor approximation of `odeExp`
for every `α ≠ 0`. -/
theorem isHyperTaylorApprox_odeExp_badExample0 {α : ℂ*} (hα0 : α ≠ 0) :
    badExample0 ∈ ivpFeasibleSet 0 1 ∧ IsHyperTaylorApprox odeExp α badExample0 := by
  refine ⟨by simp [badExample0_def], ?_⟩
  have hdeg : (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.C (1 / 2 : ℂ))).degree <
      ((2 : ℕ) : WithBot ℕ) :=
    (degree_finSuccEquiv_lt_coe_iff (n := 2) (by decide)).mpr (by simp [MvPolynomial.degreeOf_C])
  rw [isHyperTaylorApprox_def]
  refine ⟨MvPolynomial.C (1 / 2 : ℂ), 2, -(1 / 2), by decide, hdeg, fun x ↦ ?_⟩
  rw [odeEval_odeExp_badExample0 hα0, evalBivar_C]
  push_cast
  ring

/-- Complete verification of the exponential counterexample family at `t = 0, 1, 2`: `badExample0`,
`badExample1`, and `badExample2` satisfy `shiftFeasibleSet (ivpFeasibleSet 0 1) t` and
`IsHyperTaylorApprox (shiftOde odeExp t) α _` for every `α ≠ 0`, yet evaluate at `0` to `1, 2, 1`,
disagreeing with `exp(2)` (`1 ≠ exp 2` in both `ℝ` and `ℂ`). -/
theorem badExample_zero_one_two_props {α : ℂ*} (hα0 : α ≠ 0) :
    badExample0 ∈ shiftFeasibleSet (ivpFeasibleSet 0 1) 0 ∧
      IsHyperTaylorApprox (shiftOde odeExp 0) α badExample0 ∧
      badExample0.eval 0 = 1 ∧
      badExample1 ∈ shiftFeasibleSet (ivpFeasibleSet 0 1) 1 ∧
      IsHyperTaylorApprox (shiftOde odeExp 1) α badExample1 ∧
      badExample1.eval 0 = 2 ∧
      badExample2 ∈ shiftFeasibleSet (ivpFeasibleSet 0 1) 2 ∧
      IsHyperTaylorApprox (shiftOde odeExp 2) α badExample2 ∧
      badExample2.eval 0 = 1 ∧
      (1 : ℝ) ≠ Real.exp 2 ∧
      badExample2.eval 0 ≠ Complex.exp 2 := by
  have hb0 := isHyperTaylorApprox_odeExp_badExample0 hα0
  have hb1_smul : badExample1 = (2 : ℂ) • badExample0 := by
    apply Polynomial.funext; intro z; simp [badExample1_def, badExample0_def]
  have hexp_real : (1 : ℝ) ≠ Real.exp 2 :=
    ne_of_lt (Real.one_lt_exp_iff.mpr (by norm_num))
  have hexp_complex : (1 : ℂ) ≠ Complex.exp 2 := by
    intro h
    apply hexp_real
    have h' : ((1 : ℝ) : ℂ) = ((Real.exp 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_exp] using h
    exact Complex.ofReal_inj.mp h'
  have heval2 : badExample2.eval 0 = 1 := by simp [badExample2_def]
  have hT1 : IsHyperTaylorApprox (shiftOde odeExp 1) α badExample1 := by
    rw [shiftOde_eq_self_of_notMem_vars two_notMem_vars_odeExp, hb1_smul]
    exact hb0.2.smul_odeExp 2
  have hT2 : IsHyperTaylorApprox (shiftOde odeExp 2) α badExample2 := by
    rw [shiftOde_eq_self_of_notMem_vars two_notMem_vars_odeExp, badExample2_def, ← badExample0_def]
    exact hb0.2
  exact ⟨by simp [badExample0_def], by simpa using hb0.2, by simp [badExample0_def],
    by norm_num [mem_shiftFeasibleSet_ivpFeasibleSet, badExample1_def], hT1,
    by simp [badExample1_def],
    by norm_num [mem_shiftFeasibleSet_ivpFeasibleSet, badExample2_def], hT2,
    heval2, hexp_real, heval2.symm ▸ hexp_complex⟩

/-! ### Section 4: Uniform Residual Control and Step-Size Existence -/

/-- A polynomial `f ∈ ℂ[X]` is a *uniformly ε-good approximation* of `(F, P)` at center `t ∈ ℂ`
with step `α` if `f ∈ shiftFeasibleSet P t`, `f` is a hyper Taylor approximation of `shiftOde F t`,
and `‖stdPart (odeEval (shiftOde F t) α f x)‖ < ε` on `{x ∈ ℂ | ‖x + (1 / 2) * t‖ ≤ (1 / 2) * ‖t‖}`.
-/
def IsUniformGoodApprox (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (P : Set ℂ[X]) (t : ℂ) (ε : ℝ)
    (f : ℂ[X]) : Prop :=
  f ∈ shiftFeasibleSet P t ∧
    IsHyperTaylorApprox (shiftOde F t) α f ∧
    ∀ x : ℂ, ‖x + (1 / 2 : ℂ) * t‖ ≤ (1 / 2 : ℝ) * ‖t‖ →
      ‖Hypercomplex.stdPart (odeEval (shiftOde F t) α f (x : ℂ*))‖ < ε

theorem isUniformGoodApprox_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (P : Set ℂ[X]) (t : ℂ)
    (ε : ℝ) (f : ℂ[X]) :
    IsUniformGoodApprox F α P t ε f ↔
      f ∈ shiftFeasibleSet P t ∧
        IsHyperTaylorApprox (shiftOde F t) α f ∧
        ∀ x : ℂ, ‖x + (1 / 2 : ℂ) * t‖ ≤ (1 / 2 : ℝ) * ‖t‖ →
          ‖Hypercomplex.stdPart (odeEval (shiftOde F t) α f (x : ℂ*))‖ < ε := Iff.rfl

/-- For nonzero infinitesimal `α`, the uniform residual bound in `IsUniformGoodApprox` reduces to
`‖(odeStdPartPoly (shiftOde F t) f).eval x‖ < ε`. -/
theorem isUniformGoodApprox_iff_odeStdPartPoly {F : MvPolynomial (Fin 3) ℂ} {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) (P : Set ℂ[X]) (t : ℂ) (ε : ℝ)
    (f : ℂ[X]) :
    IsUniformGoodApprox F α P t ε f ↔
      f ∈ shiftFeasibleSet P t ∧
        IsHyperTaylorApprox (shiftOde F t) α f ∧
        ∀ x : ℂ, ‖x + (1 / 2 : ℂ) * t‖ ≤ (1 / 2 : ℝ) * ‖t‖ →
          ‖(odeStdPartPoly (shiftOde F t) f).eval x‖ < ε := by
  rw [isUniformGoodApprox_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦
    imp_congr_right fun _ ↦ ?_
  rw [(stdPart_odeEval (shiftOde F t) hα hα0 f (Hypercomplex.isFinite_ofComplex x)).2,
    Hypercomplex.stdPart_ofComplex]

/-- `goodExampleFamily t` satisfies `IsUniformGoodApprox` for `(odeLinearDeriv, ivpFeasibleSet 0 0)`
for every `t ∈ ℂ`, `ε > 0`, and nonzero infinitesimal `α : ℂ*`. -/
theorem isUniformGoodApprox_goodExampleFamily (t : ℂ) {ε : ℝ} (hε : 0 < ε) {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) :
    IsUniformGoodApprox odeLinearDeriv α (ivpFeasibleSet 0 0) t ε (goodExampleFamily t) := by
  obtain ⟨hsol, hT⟩ := isHyperSolution_goodExampleFamily t hα hα0
  rw [isUniformGoodApprox_iff_odeStdPartPoly hα hα0]
  refine ⟨goodExampleFamily_mem_shiftFeasibleSet t, hT, fun x _ ↦ ?_⟩
  rw [(isHyperSolution_range_ofComplex_iff_odeStdPartPoly_eq_zero hα hα0).mp hsol]
  simpa using hε

/-- Uniform residual restriction can yield the empty set even when shifted feasible hyper Taylor
approximations exist: at `t = -2`, `4 - X - (1 / 2) X ^ 2` belongs to
`shiftFeasibleSet (ivpFeasibleSet 0 0) (-2)` and is a hyper Taylor approximation of
`shiftOde odeLog1 (-2)`, yet `{f | IsUniformGoodApprox odeLog1 α (ivpFeasibleSet 0 0) (-2) ε f} = ∅`
for every `ε ≤ 1`. -/
theorem isUniformGoodApprox_odeLog1_neg_two_empty {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {ε : ℝ} (hε : ε ≤ 1) :
    (Polynomial.C 4 - Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2 ∈
        shiftFeasibleSet (ivpFeasibleSet 0 0) (-2) ∧
      IsHyperTaylorApprox (shiftOde odeLog1 (-2)) α
        (Polynomial.C 4 - Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2)) ∧
      {f : ℂ[X] | IsUniformGoodApprox odeLog1 α (ivpFeasibleSet 0 0) (-2) ε f} = ∅ := by
  set g : ℂ[X] := Polynomial.C 4 - Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2
  have hg_mem : g ∈ shiftFeasibleSet (ivpFeasibleSet 0 0) (-2) := by
    norm_num [g, mem_shiftFeasibleSet_ivpFeasibleSet]
  have hg_T : IsHyperTaylorApprox (shiftOde odeLog1 (-2)) α g := by
    let G : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C (-(1 / 2 : ℂ)) * bivarX + MvPolynomial.C (1 / 2 : ℂ)
    have h1 : (MvPolynomial.C (-(1 / 2 : ℂ)) * bivarX).degreeOf 0 ≤ 1 :=
      (MvPolynomial.degreeOf_C_mul_le bivarX 0 _).trans (by simp)
    have hle : G.degreeOf 0 ≤ 1 :=
      (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le h1 (by simp [MvPolynomial.degreeOf_C]))
    have hdeg : (MvPolynomial.finSuccEquiv ℂ 1 G).degree < ((2 : ℕ) : WithBot ℕ) :=
      (degree_finSuccEquiv_lt_coe_iff (n := 2) (by decide)).mpr (hle.trans_lt Nat.one_lt_two)
    rw [isHyperTaylorApprox_def]
    refine ⟨G, 2, -1, by decide, hdeg, fun x ↦ ?_⟩
    rw [odeLog1_def]
    simp only [g, G, shiftOde_sub, shiftOde_add_poly, shiftOde_mul, shiftOde_varX,
      shiftOde_varZ, shiftOde_one, odeEval_sub, odeEval_add, odeEval_mul, odeEval_varX,
      odeEval_C, odeEval_varZ, odeEval_one, Hypercomplex.ofComplex_neg,
      Hypercomplex.ofComplex_div, Hypercomplex.ofComplex_one, ofComplex_ofNat_transport,
      hyperDeriv_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, Polynomial.eval₂_X_pow, Hypercomplex.coe_ofComplexHom,
      evalBivar_add, evalBivar_mul, evalBivar_C, evalBivar_bivarX]
    have hq : ((4 - (x + α) - 1 / 2 * (x + α) ^ 2 - (4 - x - 1 / 2 * x ^ 2)) / α) =
        -1 - x - (1 / 2 : ℂ*) * α := by rw [div_eq_iff hα0]; ring
    rw [hq]; ring
  refine ⟨⟨hg_mem, hg_T⟩, Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_⟩
  have hdisk : ‖(1 : ℂ) + (1 / 2 : ℂ) * (-2 : ℂ)‖ ≤ (1 / 2 : ℝ) * ‖(-2 : ℂ)‖ := by norm_num
  have hlt := ((isUniformGoodApprox_iff_odeStdPartPoly hα hα0 _ _ _ _).mp hf).2.2 1 hdisk
  have hev : (odeStdPartPoly (shiftOde odeLog1 (-2)) f).eval 1 = -1 := by
    rw [odeStdPartPoly_shiftOde, odeLog1_def, varX_def, varZ_def]
    simp; ring
  rw [hev] at hlt
  norm_num at hlt
  linarith

/-- Local step-size existence: for any polynomial ODE `F`, nonzero infinitesimal `α`, polynomial `f`
that hyper-solves `F` on the set of infinitesimals, and tolerance `ε > 0`, there exists a step bound
`Δ > 0` such that `‖stdPart (odeEval F α f x)‖ ≤ ε` for all `x ∈ ℂ` with `‖x‖ ≤ Δ`. -/
theorem exists_step_bound_of_isHyperSolution_infinitesimals (F : MvPolynomial (Fin 3) ℂ) {α : ℂ*}
    (hα : Hypercomplex.IsInfinitesimal α) (hα0 : α ≠ 0) {f : ℂ[X]}
    (hf : IsHyperSolution F α {x : ℂ* | Hypercomplex.IsInfinitesimal x} f) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : ℝ, 0 < Δ ∧
      ∀ x : ℂ, ‖x‖ ≤ Δ → ‖Hypercomplex.stdPart (odeEval F α f (x : ℂ*))‖ ≤ ε := by
  have hc0 : (odeStdPartPoly F f).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← constantCoeff_odeResidualPoly]
    exact (isHyperSolution_infinitesimals_iff_constantCoeff_eq_zero hα hα0).mp hf
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (odeStdPartPoly F f).continuous.continuousAt ε hε
  refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
  rw [(stdPart_odeEval F hα hα0 f (Hypercomplex.isFinite_ofComplex x)).2,
    Hypercomplex.stdPart_ofComplex]
  have hlt_δ : dist x 0 < δ := by
    simpa [dist_zero_right] using hx.trans_lt (half_lt_self hδ)
  have hlt_ε := hcont hlt_δ
  rw [hc0, dist_zero_right] at hlt_ε
  exact hlt_ε.le

/-! ### Section 4: Multi-Step Continuation and Two-Step Numerical Example -/

/-- Multi-step numerical continuation of `(F, f(0) = y₀)` along `n` step sizes `steps` and local
polynomial recipes `polys`: each `polys k` is a hyper Taylor approximation of `F` shifted to the
cumulative center `∑ j < k, steps j`, initialized at `(polys 0).eval 0 = y₀` and chained via
`(polys (k + 1)).eval 0 = (polys k).eval (steps k)`. -/
def IsStepContinuation (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (y₀ : ℂ) (n : ℕ)
    (steps : Fin n → ℂ) (polys : Fin n → ℂ[X]) : Prop :=
  (∀ h0 : 0 < n, (polys ⟨0, h0⟩).eval 0 = y₀) ∧
    (∀ (k : ℕ) (hk : k + 1 < n),
      (polys ⟨k + 1, hk⟩).eval 0 =
        (polys ⟨k, Nat.lt_of_succ_lt hk⟩).eval (steps ⟨k, Nat.lt_of_succ_lt hk⟩)) ∧
    ∀ k : Fin n,
      IsHyperTaylorApprox
        (shiftOde F (∑ j : Fin k.1, steps ⟨j.1, j.2.trans k.2⟩)) α (polys k)

theorem isStepContinuation_def (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (y₀ : ℂ) (n : ℕ)
    (steps : Fin n → ℂ) (polys : Fin n → ℂ[X]) :
    IsStepContinuation F α y₀ n steps polys ↔
      (∀ h0 : 0 < n, (polys ⟨0, h0⟩).eval 0 = y₀) ∧
        (∀ (k : ℕ) (hk : k + 1 < n),
          (polys ⟨k + 1, hk⟩).eval 0 =
            (polys ⟨k, Nat.lt_of_succ_lt hk⟩).eval (steps ⟨k, Nat.lt_of_succ_lt hk⟩)) ∧
        ∀ k : Fin n,
          IsHyperTaylorApprox
            (shiftOde F (∑ j : Fin k.1, steps ⟨j.1, j.2.trans k.2⟩)) α (polys k) := Iff.rfl

/-- Explicit two-step characterization of `IsStepContinuation F α y₀ 2 ![t₁, t₂] ![f₁, f₂]`. -/
theorem isStepContinuation_two_iff (F : MvPolynomial (Fin 3) ℂ) (α : ℂ*) (y₀ t₁ t₂ : ℂ)
    (f₁ f₂ : ℂ[X]) :
    IsStepContinuation F α y₀ 2 ![t₁, t₂] ![f₁, f₂] ↔
      f₁.eval 0 = y₀ ∧
        f₂.eval 0 = f₁.eval t₁ ∧
        IsHyperTaylorApprox F α f₁ ∧
        IsHyperTaylorApprox (shiftOde F t₁) α f₂ := by
  have ht : (∑ j : Fin (1 : Fin 2).1, ![t₁, t₂] ⟨j.1, j.2.trans (1 : Fin 2).2⟩) = t₁ := by simp
  rw [isStepContinuation_def]
  refine ⟨fun ⟨h0, hstep, hT⟩ ↦ ?_, fun ⟨h0, hstep, hT1, hT2⟩ ↦ ?_⟩
  · have he0 : f₁.eval 0 = y₀ := by simpa using h0 (by decide)
    have hs0 : f₂.eval 0 = f₁.eval t₁ := by simpa using hstep 0 (by decide)
    have hT0 : IsHyperTaylorApprox F α f₁ := by
      simpa only [Fin.val_zero, Fin.sum_univ_zero, shiftOde_zero, Matrix.cons_val_zero] using hT 0
    have hT1 : IsHyperTaylorApprox (shiftOde F t₁) α f₂ := by
      have h1 := hT 1
      rwa [ht, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact ⟨he0, hs0, hT0, hT1⟩
  · refine ⟨fun _ ↦ by simpa using h0, fun k hk ↦ ?_, ?_⟩
    · have hk0 : k = 0 := by omega
      subst hk0
      simpa using hstep
    · rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simpa only [Fin.val_zero, Fin.sum_univ_zero, shiftOde_zero, Matrix.cons_val_zero] using hT1
      · rw [ht, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact hT2

/-- First-step quadratic recipe `X - (1 / 2) X ^ 2` for `(odeLog1, f(0) = 0)`. -/
def numExamplePoly1 : ℂ[X] :=
  Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2

/-- Second-step quadratic recipe `(3 / 8) + (2 / 3) X - (2 / 9) X ^ 2` for
`shiftOde odeLog1 (1 / 2)`, obtained via logarithm-like scaling from `3 / 2` and offset `3 / 8`. -/
def numExamplePoly2 : ℂ[X] :=
  Polynomial.C (3 / 8) + Polynomial.C (2 / 3) * Polynomial.X -
    Polynomial.C (2 / 9) * Polynomial.X ^ 2

theorem numExamplePoly1_def :
    numExamplePoly1 = Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2 := by rfl

theorem numExamplePoly2_def :
    numExamplePoly2 =
      Polynomial.C (3 / 8) + Polynomial.C (2 / 3) * Polynomial.X -
        Polynomial.C (2 / 9) * Polynomial.X ^ 2 := by rfl

/-- `numExamplePoly2` arises from `numExamplePoly1` via the logarithm-like scaling
`X ↦ (3 / 2)⁻¹ * X` plus the initial-value offset `3 / 8`. -/
theorem numExamplePoly2_eq_const_add_scale :
    numExamplePoly2 =
      Polynomial.C (3 / 8) +
        numExamplePoly1.comp (Polynomial.C ((3 / 2 : ℂ)⁻¹) * Polynomial.X) := by
  apply Polynomial.funext; intro z
  simp [numExamplePoly1_def, numExamplePoly2_def]
  ring

/-- Exact residual of `numExamplePoly2` in `shiftOde odeLog1 (1 / 2)`:
`-(4 / 9) * x ^ 2 - (2 / 9) * α * (x + 3 / 2)`. -/
theorem odeEval_shiftOde_odeLog1_half_numExamplePoly2 {α : ℂ*} (hα0 : α ≠ 0) (x : ℂ*) :
    odeEval (shiftOde odeLog1 (1 / 2)) α numExamplePoly2 x =
      -(4 / 9 : ℂ*) * x ^ 2 - (2 / 9 : ℂ*) * α * (x + (3 / 2 : ℂ*)) := by
  rw [odeLog1_def, numExamplePoly2_def]
  simp only [shiftOde_sub, shiftOde_add_poly, shiftOde_mul, shiftOde_varX, shiftOde_varZ,
    shiftOde_one, odeEval_sub, odeEval_add, odeEval_mul, odeEval_varX, odeEval_C, odeEval_varZ,
    odeEval_one, Hypercomplex.ofComplex_div, Hypercomplex.ofComplex_one,
    ofComplex_ofNat_transport, hyperDeriv_def, Polynomial.eval₂_sub, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_X_pow,
    Hypercomplex.coe_ofComplexHom]
  have hq :
      ((3 / 8 + 2 / 3 * (x + α) - 2 / 9 * (x + α) ^ 2 -
        (3 / 8 + 2 / 3 * x - 2 / 9 * x ^ 2)) / α) =
        2 / 3 - (4 / 9 : ℂ*) * x - (2 / 9 : ℂ*) * α := by
    rw [div_eq_iff hα0]; ring
  rw [hq]; ring

/-- `numExamplePoly2` is a hyper Taylor approximation of `shiftOde odeLog1 (1 / 2)` for every
`α ≠ 0`. -/
theorem isHyperTaylorApprox_shiftOde_odeLog1_half_numExamplePoly2 {α : ℂ*} (hα0 : α ≠ 0) :
    IsHyperTaylorApprox (shiftOde odeLog1 (1 / 2)) α numExamplePoly2 := by
  let G : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (-(2 / 9 : ℂ)) * bivarX + MvPolynomial.C (-(1 / 3 : ℂ))
  have h1 : (MvPolynomial.C (-(2 / 9 : ℂ)) * bivarX).degreeOf 0 ≤ 1 :=
    (MvPolynomial.degreeOf_C_mul_le bivarX 0 _).trans (by simp)
  have hle : G.degreeOf 0 ≤ 1 :=
    (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le h1 (by simp [MvPolynomial.degreeOf_C]))
  have hdeg : (MvPolynomial.finSuccEquiv ℂ 1 G).degree < ((2 : ℕ) : WithBot ℕ) :=
    (degree_finSuccEquiv_lt_coe_iff (n := 2) (by decide)).mpr (hle.trans_lt Nat.one_lt_two)
  rw [isHyperTaylorApprox_def]
  refine ⟨G, 2, -(4 / 9), by decide, hdeg, fun x ↦ ?_⟩
  rw [odeEval_shiftOde_odeLog1_half_numExamplePoly2 hα0]
  simp only [G, evalBivar_add, evalBivar_mul, evalBivar_C, evalBivar_bivarX]
  push_cast
  ring

/-- Complete verification of the two-step logarithmic continuation for `(odeLog1, y₀ = 0)` with
step sizes `t₁ = 1 / 2`, `t₂ = 1 / 2`: `numExamplePoly1` and `numExamplePoly2` form a valid
`IsStepContinuation` with `f⁽¹⁾(0) = 0`, `f⁽¹⁾(1 / 2) = 3 / 8`, `f⁽²⁾(0) = 3 / 8`, and
`f⁽²⁾(1 / 2) = 47 / 72`. -/
theorem isStepContinuation_numExample {α : ℂ*} (hα0 : α ≠ 0) :
    IsStepContinuation odeLog1 α 0 2 ![1 / 2, 1 / 2] ![numExamplePoly1, numExamplePoly2] ∧
      numExamplePoly1.eval 0 = 0 ∧
      numExamplePoly1.eval (1 / 2) = 3 / 8 ∧
      IsHyperTaylorApprox (shiftOde odeLog1 (1 / 2)) α numExamplePoly2 ∧
      numExamplePoly2.eval 0 = 3 / 8 ∧
      numExamplePoly2.eval (1 / 2) = 47 / 72 := by
  have he1_0 : numExamplePoly1.eval 0 = 0 := by simp [numExamplePoly1_def]
  have he1_half : numExamplePoly1.eval (1 / 2) = 3 / 8 := by
    simp [numExamplePoly1_def]; norm_num
  have he2_0 : numExamplePoly2.eval 0 = 3 / 8 := by
    simp [numExamplePoly2_def]
  have he2_half : numExamplePoly2.eval (1 / 2) = 47 / 72 := by
    simp [numExamplePoly2_def]; norm_num
  have hT1 : IsHyperTaylorApprox odeLog1 α numExamplePoly1 := by
    rw [numExamplePoly1_def]
    exact (isHyperTaylorApprox_odeLog1_taylor2 hα0).1
  have hT2 : IsHyperTaylorApprox (shiftOde odeLog1 (1 / 2)) α numExamplePoly2 :=
    isHyperTaylorApprox_shiftOde_odeLog1_half_numExamplePoly2 hα0
  refine ⟨(isStepContinuation_two_iff odeLog1 α 0 (1 / 2) (1 / 2)
    numExamplePoly1 numExamplePoly2).mpr ⟨he1_0, he2_0.trans he1_half.symm, hT1, hT2⟩,
    he1_0, he1_half, hT2, he2_0, he2_half⟩

end

end Papers.arxiv_2006_08395
