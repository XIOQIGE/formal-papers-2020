module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Crespo, Salomón Rebollo-perdomo,
   Jorge L. Zapata, "Addition theorems for Ck real functions and applications in ordinary
   differential equations", arXiv:2012.04168, https://arxiv.org/abs/2012.04168. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2012_04168.AdditionDomain
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Explicit Addition and Double-Angle Formulas for Benchmark ODEs

This module formalizes the explicit addition formulas and double-angle formulas for the
benchmark autonomous initial value problems studied in Sections 3 and 4 of Crespo,
Rebollo-Perdomo, and Zapata:

1. **Equilibrium and power-law ODEs (Section 3)**: constant solutions at an equilibrium
   `f x₀ = 0`, superlinear power-law equations `x' = x ^ (n + 1)`, and sublinear power-law
   equations `x' = x ^ (1 / (n + 1))` for `n ≥ 1`.
2. **Quadratic Riccati ODE (Section 4.1)**: `x' = x ^ 2` with `x(0) = x₀`, its exact solution
   `x(t) = x₀ / (1 - x₀ * t)`, addition formula, and double-angle formula.
3. **Shifted Weierstrass / Jacobi `dn` ODE (Section 4.2)**:
   `x' = √(4 * x ^ 3 - 13 / 12 * x - 35 / 216)` with `x(0) = -5 / 12 + ε`, its explicit
   solution `x(t) = 7 / 12 - dn(t + δ | 1 / 4) ^ 2` (with modulus `k = 1 / 2`), its exact
   double-angle formula, the `ε = 0` specialization, and a concrete verification showing where
   the printed equation in Section 4.2 departs from `x(2 * t)`.

All proofs rely only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_04168

/-! ### Equilibrium and Power-Law ODEs (Section 3) -/

/-- Constant equilibrium trajectory `x(t) = x₀`. -/
@[expose] def equilibriumSol (x₀ _ : ℝ) : ℝ := x₀

theorem equilibriumSol_def (x₀ : ℝ) : equilibriumSol x₀ = fun _ ↦ x₀ := rfl

@[simp]
theorem equilibriumSol_apply (x₀ t : ℝ) : equilibriumSol x₀ t = x₀ := rfl

/-- Trivial constant addition formula `R(u, v) = x₀` at an equilibrium point. -/
@[expose] def equilibriumAddFormula (x₀ _ _ : ℝ) : ℝ := x₀

theorem equilibriumAddFormula_def (x₀ : ℝ) : equilibriumAddFormula x₀ = fun _ _ ↦ x₀ := rfl

@[simp]
theorem equilibriumAddFormula_apply (x₀ u v : ℝ) : equilibriumAddFormula x₀ u v = x₀ := rfl

/-- If `f x₀ = 0`, then `x(t) ≡ x₀` solves `x' = f(x)`, `x(0) = x₀` with addition formula
`R(u, v) = x₀`. -/
theorem equilibrium_addFormula {f : ℝ → ℝ} {x₀ : ℝ} (hf : f x₀ = 0) (t τ : ℝ) :
    HasDerivAt (equilibriumSol x₀) (f (equilibriumSol x₀ t)) t ∧
      equilibriumSol x₀ 0 = x₀ ∧
      equilibriumAddFormula x₀ (equilibriumSol x₀ t) (equilibriumSol x₀ τ) =
        equilibriumSol x₀ (t + τ) := by
  refine ⟨?_, rfl, rfl⟩
  simpa [equilibriumSol_def, hf] using hasDerivAt_const t x₀

/-- If `f x₀ = 0`, then `equilibriumSol x₀` solves `x' = f(x)`, `x(0) = x₀`, and satisfies
`IsAdditionFormulaOn` globally on `Set.univ` with domain `Set.univ`. -/
theorem equilibrium_isAdditionFormulaOn {f : ℝ → ℝ} {x₀ : ℝ} (hf : f x₀ = 0) :
    (∀ t : ℝ, HasDerivAt (equilibriumSol x₀) (f (equilibriumSol x₀ t)) t) ∧
      equilibriumSol x₀ 0 = x₀ ∧
      IsAdditionFormulaOn (equilibriumSol x₀) Set.univ Set.univ
        (fun p : ℝ × ℝ ↦ equilibriumAddFormula x₀ p.1 p.2) := by
  refine ⟨fun t ↦ (equilibrium_addFormula hf t 0).1, rfl, ?_⟩
  rw [isAdditionFormulaOn_iff]
  exact fun _ _ _ _ _ ↦ ⟨Set.mem_univ _, rfl⟩

/-- Exact solution `x(t) = x₀ * (1 - n * x₀ ^ n * t) ^ (-1 / n)` of `x' = x ^ (n + 1)`,
`x(0) = x₀`. -/
@[expose] def powerLawSuperlinearSol (n : ℕ) (x₀ t : ℝ) : ℝ :=
  x₀ * (1 - (n : ℝ) * x₀ ^ n * t) ^ (-((n : ℝ)⁻¹))

theorem powerLawSuperlinearSol_def (n : ℕ) (x₀ : ℝ) :
    powerLawSuperlinearSol n x₀ = fun t ↦ x₀ * (1 - (n : ℝ) * x₀ ^ n * t) ^ (-((n : ℝ)⁻¹)) :=
  rfl

@[simp]
theorem powerLawSuperlinearSol_apply (n : ℕ) (x₀ t : ℝ) :
    powerLawSuperlinearSol n x₀ t = x₀ * (1 - (n : ℝ) * x₀ ^ n * t) ^ (-((n : ℝ)⁻¹)) :=
  rfl

/-- Explicit addition formula for `x' = x ^ (n + 1)` with initial condition `x(0) = x₀`. -/
@[expose] def powerLawSuperlinearAdd (n : ℕ) (x₀ u v : ℝ) : ℝ :=
  x₀ * u * v / (x₀ ^ n * (u ^ n + v ^ n) - u ^ n * v ^ n) ^ ((n : ℝ)⁻¹)

theorem powerLawSuperlinearAdd_def (n : ℕ) (x₀ : ℝ) :
    powerLawSuperlinearAdd n x₀ =
      fun u v ↦ x₀ * u * v / (x₀ ^ n * (u ^ n + v ^ n) - u ^ n * v ^ n) ^ ((n : ℝ)⁻¹) :=
  rfl

@[simp]
theorem powerLawSuperlinearAdd_apply (n : ℕ) (x₀ u v : ℝ) :
    powerLawSuperlinearAdd n x₀ u v =
      x₀ * u * v / (x₀ ^ n * (u ^ n + v ^ n) - u ^ n * v ^ n) ^ ((n : ℝ)⁻¹) :=
  rfl

private lemma superlinear_base_pos {n : ℕ} (hn : 1 ≤ n) {x₀ t : ℝ} (hx₀ : 0 < x₀)
    (ht : t < 1 / ((n : ℝ) * x₀ ^ n)) :
    0 < 1 - (n : ℝ) * x₀ ^ n * t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < (n : ℝ) * x₀ ^ n := mul_pos hn_pos (pow_pos hx₀ n)
  have hmul : (n : ℝ) * x₀ ^ n * t < 1 := by
    have := (mul_lt_mul_iff_of_pos_left hc_pos).mpr ht
    rwa [mul_one_div_cancel hc_pos.ne'] at this
  linarith

/-- Derivative of `powerLawSuperlinearSol n x₀` for `n ≥ 1`, `x₀ > 0`, and
`t < 1 / (n * x₀ ^ n)`. -/
theorem hasDerivAt_powerLawSuperlinearSol {n : ℕ} (hn : 1 ≤ n) {x₀ t : ℝ} (hx₀ : 0 < x₀)
    (ht : t < 1 / ((n : ℝ) * x₀ ^ n)) :
    HasDerivAt (powerLawSuperlinearSol n x₀) (powerLawSuperlinearSol n x₀ t ^ (n + 1)) t := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_pos : 0 < 1 - (n : ℝ) * x₀ ^ n * t := superlinear_base_pos hn hx₀ ht
  have ha_deriv : HasDerivAt (fun s : ℝ ↦ 1 - (n : ℝ) * x₀ ^ n * s) (-((n : ℝ) * x₀ ^ n)) t := by
    simpa using ((hasDerivAt_id t).const_mul ((n : ℝ) * x₀ ^ n)).const_sub 1
  have hrpow := ha_deriv.rpow_const (p := -((n : ℝ)⁻¹)) (Or.inl ha_pos.ne')
  have hpow_eq :
      ((1 - (n : ℝ) * x₀ ^ n * t) ^ (-((n : ℝ)⁻¹))) ^ (n + 1) =
        (1 - (n : ℝ) * x₀ ^ n * t) ^ (-((n : ℝ)⁻¹) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]
    congr 1
    push_cast
    field_simp
    ring
  convert hrpow.const_mul x₀ using 1
  · rfl
  · simp only [powerLawSuperlinearSol_apply, mul_pow, hpow_eq]
    field_simp
    ring

/-- Initial value `powerLawSuperlinearSol n x₀ 0 = x₀`. -/
theorem powerLawSuperlinearSol_zero (n : ℕ) (x₀ : ℝ) :
    powerLawSuperlinearSol n x₀ 0 = x₀ := by
  simp [powerLawSuperlinearSol_apply]

/-- Explicit addition formula identity for `x' = x ^ (n + 1)` on the forward existence domain. -/
theorem powerLawSuperlinearAdd_eq {n : ℕ} (hn : 1 ≤ n) {x₀ t τ : ℝ} (hx₀ : 0 < x₀)
    (ht : t < 1 / ((n : ℝ) * x₀ ^ n)) (hτ : τ < 1 / ((n : ℝ) * x₀ ^ n))
    (htτ : t + τ < 1 / ((n : ℝ) * x₀ ^ n)) :
    powerLawSuperlinearAdd n x₀ (powerLawSuperlinearSol n x₀ t)
        (powerLawSuperlinearSol n x₀ τ) =
      powerLawSuperlinearSol n x₀ (t + τ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set a := 1 - (n : ℝ) * x₀ ^ n * t
  set b := 1 - (n : ℝ) * x₀ ^ n * τ
  set c := 1 - (n : ℝ) * x₀ ^ n * (t + τ)
  have ha : 0 < a := superlinear_base_pos hn hx₀ ht
  have hb : 0 < b := superlinear_base_pos hn hx₀ hτ
  have hc : 0 < c := superlinear_base_pos hn hx₀ htτ
  have habc : a + b - 1 = c := by dsimp [a, b, c]; ring
  have ha_pow : (a ^ (-((n : ℝ)⁻¹))) ^ n = a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, neg_mul, inv_mul_cancel₀ hn_ne,
      Real.rpow_neg_one]
  have hb_pow : (b ^ (-((n : ℝ)⁻¹))) ^ n = b⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, neg_mul, inv_mul_cancel₀ hn_ne,
      Real.rpow_neg_one]
  have hinner :
      x₀ ^ n * ((x₀ * a ^ (-((n : ℝ)⁻¹))) ^ n + (x₀ * b ^ (-((n : ℝ)⁻¹))) ^ n) -
        (x₀ * a ^ (-((n : ℝ)⁻¹))) ^ n * (x₀ * b ^ (-((n : ℝ)⁻¹))) ^ n =
      (x₀ ^ 2) ^ n * (c * a⁻¹ * b⁻¹) := by
    rw [mul_pow, mul_pow, ha_pow, hb_pow]
    have h1 : a⁻¹ + b⁻¹ - a⁻¹ * b⁻¹ = c * a⁻¹ * b⁻¹ := by
      rw [← habc]
      field_simp [ha.ne', hb.ne']
      ring
    calc
      x₀ ^ n * (x₀ ^ n * a⁻¹ + x₀ ^ n * b⁻¹) - x₀ ^ n * a⁻¹ * (x₀ ^ n * b⁻¹)
          = x₀ ^ n * x₀ ^ n * (a⁻¹ + b⁻¹ - a⁻¹ * b⁻¹) := by ring
      _ = (x₀ ^ 2) ^ n * (c * a⁻¹ * b⁻¹) := by
          rw [h1, ← pow_add, ← pow_mul, two_mul]
  have hden :
      ((x₀ ^ 2) ^ n * (c * a⁻¹ * b⁻¹)) ^ ((n : ℝ)⁻¹) =
        x₀ ^ 2 * c ^ ((n : ℝ)⁻¹) * a ^ (-((n : ℝ)⁻¹)) * b ^ (-((n : ℝ)⁻¹)) := by
    have hnonneg1 : 0 ≤ (x₀ ^ 2) ^ n := pow_nonneg (sq_nonneg x₀) n
    have hnonneg2 : 0 ≤ c * a⁻¹ := mul_nonneg hc.le (inv_nonneg.mpr ha.le)
    rw [Real.mul_rpow hnonneg1 (mul_nonneg hnonneg2 (inv_nonneg.mpr hb.le)),
      Real.mul_rpow hnonneg2 (inv_nonneg.mpr hb.le),
      Real.mul_rpow hc.le (inv_nonneg.mpr ha.le),
      ← Real.rpow_natCast (x₀ ^ 2), ← Real.rpow_mul (sq_nonneg x₀),
      mul_inv_cancel₀ hn_ne, Real.rpow_one,
      Real.inv_rpow ha.le, Real.inv_rpow hb.le,
      ← Real.rpow_neg ha.le, ← Real.rpow_neg hb.le]
    ring
  simp only [powerLawSuperlinearAdd_apply, powerLawSuperlinearSol_apply]
  change x₀ * (x₀ * a ^ (-((n : ℝ)⁻¹))) * (x₀ * b ^ (-((n : ℝ)⁻¹))) /
      (x₀ ^ n * ((x₀ * a ^ (-((n : ℝ)⁻¹))) ^ n + (x₀ * b ^ (-((n : ℝ)⁻¹))) ^ n) -
        (x₀ * a ^ (-((n : ℝ)⁻¹))) ^ n * (x₀ * b ^ (-((n : ℝ)⁻¹))) ^ n) ^ ((n : ℝ)⁻¹) =
    x₀ * c ^ (-((n : ℝ)⁻¹))
  rw [hinner, hden, Real.rpow_neg hc.le]
  have ha_rpow_ne : a ^ (-((n : ℝ)⁻¹)) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hb_rpow_ne : b ^ (-((n : ℝ)⁻¹)) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hc_rpow_ne : c ^ ((n : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  field_simp [hx₀.ne', ha_rpow_ne, hb_rpow_ne, hc_rpow_ne]

/-- `powerLawSuperlinearAdd n x₀` is an explicit addition formula for
`powerLawSuperlinearSol n x₀` on the open interval `Set.Iio (1 / (n * x₀ ^ n))` containing `0`. -/
theorem isAdditionFormulaOn_powerLawSuperlinearAdd {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    (hx₀ : 0 < x₀) :
    IsAdditionFormulaOn (powerLawSuperlinearSol n x₀)
      (Set.Iio (1 / ((n : ℝ) * x₀ ^ n)))
      (additionDomain (powerLawSuperlinearSol n x₀) (Set.Iio (1 / ((n : ℝ) * x₀ ^ n))))
      (fun p : ℝ × ℝ ↦ powerLawSuperlinearAdd n x₀ p.1 p.2) := by
  rw [isAdditionFormulaOn_iff]
  intro t ht τ hτ htτ
  exact ⟨mem_additionDomain_of_mem ht hτ htτ,
    powerLawSuperlinearAdd_eq hn hx₀ ht hτ htτ⟩

/-- Exact solution `x(t) = (x₀ ^ (n / (n + 1)) + (n / (n + 1)) * t) ^ ((n + 1) / n)` of
`x' = x ^ (1 / (n + 1))`, `x(0) = x₀`. -/
@[expose] def powerLawSublinearSol (n : ℕ) (x₀ t : ℝ) : ℝ :=
  (x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * t) ^
    (((n : ℝ) + 1) / (n : ℝ))

theorem powerLawSublinearSol_def (n : ℕ) (x₀ : ℝ) :
    powerLawSublinearSol n x₀ = fun t ↦
      (x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * t) ^
        (((n : ℝ) + 1) / (n : ℝ)) :=
  rfl

@[simp]
theorem powerLawSublinearSol_apply (n : ℕ) (x₀ t : ℝ) :
    powerLawSublinearSol n x₀ t =
      (x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * t) ^
        (((n : ℝ) + 1) / (n : ℝ)) :=
  rfl

/-- Explicit addition formula for `x' = x ^ (1 / (n + 1))` with initial condition `x(0) = x₀`. -/
@[expose] def powerLawSublinearAdd (n : ℕ) (x₀ u v : ℝ) : ℝ :=
  (u ^ ((n : ℝ) / ((n : ℝ) + 1)) - x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) +
    v ^ ((n : ℝ) / ((n : ℝ) + 1))) ^ (((n : ℝ) + 1) / (n : ℝ))

theorem powerLawSublinearAdd_def (n : ℕ) (x₀ : ℝ) :
    powerLawSublinearAdd n x₀ = fun u v ↦
      (u ^ ((n : ℝ) / ((n : ℝ) + 1)) - x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) +
        v ^ ((n : ℝ) / ((n : ℝ) + 1))) ^ (((n : ℝ) + 1) / (n : ℝ)) :=
  rfl

@[simp]
theorem powerLawSublinearAdd_apply (n : ℕ) (x₀ u v : ℝ) :
    powerLawSublinearAdd n x₀ u v =
      (u ^ ((n : ℝ) / ((n : ℝ) + 1)) - x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) +
        v ^ ((n : ℝ) / ((n : ℝ) + 1))) ^ (((n : ℝ) + 1) / (n : ℝ)) :=
  rfl

private lemma sublinear_base_pos {n : ℕ} (hn : 1 ≤ n) {x₀ t : ℝ} (hx₀ : 0 < x₀) (ht : 0 ≤ t) :
    0 < x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : 0 < x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos hx₀ _
  have h2 : 0 ≤ ((n : ℝ) / ((n : ℝ) + 1)) * t := by positivity
  linarith

private lemma sublinear_base_pos_of_mem_Ioi {n : ℕ} (hn : 1 ≤ n) {x₀ t : ℝ}
    (ht : t ∈ Set.Ioi (-(((n : ℝ) + 1) / (n : ℝ)) * x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)))) :
    0 < x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc_pos : 0 < (n : ℝ) / ((n : ℝ) + 1) := div_pos hn_pos hn1_pos
  have hmul :
      ((n : ℝ) / ((n : ℝ) + 1)) *
          (-(((n : ℝ) + 1) / (n : ℝ)) * x₀ ^ ((n : ℝ) / ((n : ℝ) + 1))) <
        ((n : ℝ) / ((n : ℝ) + 1)) * t :=
    (mul_lt_mul_iff_of_pos_left hc_pos).mpr ht
  have hcancel :
      ((n : ℝ) / ((n : ℝ) + 1)) *
          (-(((n : ℝ) + 1) / (n : ℝ)) * x₀ ^ ((n : ℝ) / ((n : ℝ) + 1))) =
        -x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  linarith

/-- Derivative of `powerLawSublinearSol n x₀` on the full open positivity interval
`0 < x₀ ^ (n / (n + 1)) + (n / (n + 1)) * t` for `x₀ > 0`. -/
theorem hasDerivAt_powerLawSublinearSol_of_pos {n : ℕ} (hn : 1 ≤ n) {x₀ t : ℝ}
    (_hx₀ : 0 < x₀)
    (ht : 0 < x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * t) :
    HasDerivAt (powerLawSublinearSol n x₀)
      (powerLawSublinearSol n x₀ t ^ (((n : ℝ) + 1)⁻¹)) t := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hb_deriv :
      HasDerivAt (fun s : ℝ ↦ x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * s)
        ((n : ℝ) / ((n : ℝ) + 1)) t := by
    simpa using ((hasDerivAt_id t).const_mul ((n : ℝ) / ((n : ℝ) + 1))).const_add
      (x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)))
  have hrpow := hb_deriv.rpow_const (p := ((n : ℝ) + 1) / (n : ℝ)) (Or.inl ht.ne')
  convert hrpow using 1
  · rfl
  · simp only [powerLawSublinearSol_apply]
    rw [← Real.rpow_mul ht.le]
    have hcoeff : ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) = 1 := by
      field_simp [hn_ne, hn1_ne]
    have hexp : (((n : ℝ) + 1) / (n : ℝ)) * ((n : ℝ) + 1)⁻¹ = (((n : ℝ) + 1) / (n : ℝ)) - 1 := by
      field_simp [hn_ne, hn1_ne]
      ring
    rw [hexp, hcoeff, one_mul]

/-- Derivative of `powerLawSublinearSol n x₀` for `n ≥ 1`, `x₀ > 0`, and `t ≥ 0`. -/
theorem hasDerivAt_powerLawSublinearSol {n : ℕ} (hn : 1 ≤ n) {x₀ t : ℝ} (hx₀ : 0 < x₀)
    (ht : 0 ≤ t) :
    HasDerivAt (powerLawSublinearSol n x₀)
      (powerLawSublinearSol n x₀ t ^ (((n : ℝ) + 1)⁻¹)) t :=
  hasDerivAt_powerLawSublinearSol_of_pos hn hx₀ (sublinear_base_pos hn hx₀ ht)

/-- Initial value `powerLawSublinearSol n x₀ 0 = x₀` for `n ≥ 1` and `x₀ > 0`. -/
theorem powerLawSublinearSol_zero {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    powerLawSublinearSol n x₀ 0 = x₀ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [powerLawSublinearSol_apply, mul_zero, add_zero]
  rw [← Real.rpow_mul hx₀.le]
  have hexp : ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) = 1 := by
    field_simp [hn_ne, hn1_ne]
  rw [hexp, Real.rpow_one]

/-- Explicit addition formula identity for `x' = x ^ (1 / (n + 1))` on the full open
positivity interval `0 < x₀ ^ (n / (n + 1)) + (n / (n + 1)) * s` for `x₀ > 0`. -/
theorem powerLawSublinearAdd_eq_of_pos {n : ℕ} (hn : 1 ≤ n) {x₀ t τ : ℝ} (_hx₀ : 0 < x₀)
    (ht : 0 < x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * t)
    (hτ : 0 < x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * τ)
    (_htτ : 0 < x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) + ((n : ℝ) / ((n : ℝ) + 1)) * (t + τ)) :
    powerLawSublinearAdd n x₀ (powerLawSublinearSol n x₀ t)
        (powerLawSublinearSol n x₀ τ) =
      powerLawSublinearSol n x₀ (t + τ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : (((n : ℝ) + 1) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 := by
    field_simp [hn_ne, hn1_ne]
  simp only [powerLawSublinearAdd_apply, powerLawSublinearSol_apply]
  rw [← Real.rpow_mul ht.le, ← Real.rpow_mul hτ.le, hexp, Real.rpow_one, Real.rpow_one]
  congr 1
  ring

/-- Explicit addition formula identity for `x' = x ^ (1 / (n + 1))` on `t, τ ≥ 0`. -/
theorem powerLawSublinearAdd_eq {n : ℕ} (hn : 1 ≤ n) {x₀ t τ : ℝ} (hx₀ : 0 < x₀)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    powerLawSublinearAdd n x₀ (powerLawSublinearSol n x₀ t)
        (powerLawSublinearSol n x₀ τ) =
      powerLawSublinearSol n x₀ (t + τ) :=
  powerLawSublinearAdd_eq_of_pos hn hx₀ (sublinear_base_pos hn hx₀ ht)
    (sublinear_base_pos hn hx₀ hτ) (sublinear_base_pos hn hx₀ (add_nonneg ht hτ))

/-- `powerLawSublinearAdd n x₀` is an explicit addition formula for
`powerLawSublinearSol n x₀` on the full open positivity interval
`Set.Ioi (-((n + 1) / n) * x₀ ^ (n / (n + 1)))` containing `0`. -/
theorem isAdditionFormulaOn_powerLawSublinearAdd {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    (hx₀ : 0 < x₀) :
    IsAdditionFormulaOn (powerLawSublinearSol n x₀)
      (Set.Ioi (-(((n : ℝ) + 1) / (n : ℝ)) * x₀ ^ ((n : ℝ) / ((n : ℝ) + 1))))
      (additionDomain (powerLawSublinearSol n x₀)
        (Set.Ioi (-(((n : ℝ) + 1) / (n : ℝ)) * x₀ ^ ((n : ℝ) / ((n : ℝ) + 1)))))
      (fun p : ℝ × ℝ ↦ powerLawSublinearAdd n x₀ p.1 p.2) := by
  rw [isAdditionFormulaOn_iff]
  intro t ht τ hτ htτ
  exact ⟨mem_additionDomain_of_mem ht hτ htτ,
    powerLawSublinearAdd_eq_of_pos hn hx₀ (sublinear_base_pos_of_mem_Ioi hn ht)
      (sublinear_base_pos_of_mem_Ioi hn hτ) (sublinear_base_pos_of_mem_Ioi hn htτ)⟩

/-! ### First Example: Quadratic Riccati ODE (Section 4.1) -/

/-- Exact solution `x(t) = x₀ / (1 - x₀ * t)` of `x' = x ^ 2`, `x(0) = x₀`. -/
@[expose] def toySol (x₀ t : ℝ) : ℝ := x₀ / (1 - x₀ * t)

theorem toySol_def (x₀ : ℝ) : toySol x₀ = fun t ↦ x₀ / (1 - x₀ * t) := rfl

@[simp]
theorem toySol_apply (x₀ t : ℝ) : toySol x₀ t = x₀ / (1 - x₀ * t) := rfl

/-- Explicit addition formula `R(u, v) = x₀ * u * v / (x₀ * (u + v) - u * v)` for `x' = x ^ 2`. -/
@[expose] def toyAddFormula (x₀ u v : ℝ) : ℝ := x₀ * u * v / (x₀ * (u + v) - u * v)

theorem toyAddFormula_def (x₀ : ℝ) :
    toyAddFormula x₀ = fun u v ↦ x₀ * u * v / (x₀ * (u + v) - u * v) :=
  rfl

@[simp]
theorem toyAddFormula_apply (x₀ u v : ℝ) :
    toyAddFormula x₀ u v = x₀ * u * v / (x₀ * (u + v) - u * v) :=
  rfl

/-- Explicit double-angle formula `R(u) = x₀ * u / (2 * x₀ - u)` for `x' = x ^ 2`. -/
@[expose] def toyDoubleAngle (x₀ u : ℝ) : ℝ := x₀ * u / (2 * x₀ - u)

theorem toyDoubleAngle_def (x₀ : ℝ) :
    toyDoubleAngle x₀ = fun u ↦ x₀ * u / (2 * x₀ - u) :=
  rfl

@[simp]
theorem toyDoubleAngle_apply (x₀ u : ℝ) :
    toyDoubleAngle x₀ u = x₀ * u / (2 * x₀ - u) :=
  rfl

/-- Initial value `toySol x₀ 0 = x₀`. -/
theorem toySol_zero (x₀ : ℝ) : toySol x₀ 0 = x₀ := by
  simp [toySol_apply]

/-- Derivative `d/dt (toySol x₀ t) = toySol x₀ t ^ 2` away from the blow-up `1 - x₀ * t = 0`. -/
theorem hasDerivAt_toySol {x₀ t : ℝ} (ht : 1 - x₀ * t ≠ 0) :
    HasDerivAt (toySol x₀) (toySol x₀ t ^ 2) t := by
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - x₀ * s) (-x₀) t := by
    simpa using ((hasDerivAt_id t).const_mul x₀).const_sub 1
  have hinv := (hden.inv ht).const_mul x₀
  rw [toySol_def]
  convert hinv using 1
  · rfl
  · dsimp
    field_simp [ht]

/-- Addition formula identity `toyAddFormula x₀ (toySol x₀ t) (toySol x₀ τ) = toySol x₀ (t + τ)`. -/
theorem toyAddFormula_eq {x₀ t τ : ℝ} (hx₀ : x₀ ≠ 0) (ht : 1 - x₀ * t ≠ 0)
    (hτ : 1 - x₀ * τ ≠ 0) (htτ : 1 - x₀ * (t + τ) ≠ 0) :
    toyAddFormula x₀ (toySol x₀ t) (toySol x₀ τ) = toySol x₀ (t + τ) := by
  simp only [toyAddFormula_apply, toySol_apply]
  field_simp [hx₀, ht, hτ]
  have hden_eq : 1 - x₀ * τ + (1 - x₀ * t) - 1 = 1 - x₀ * (t + τ) := by ring
  rw [hden_eq, div_self htτ]

/-- Double-angle formula identity `toyDoubleAngle x₀ (toySol x₀ t) = toySol x₀ (2 * t)`. -/
theorem toyDoubleAngle_eq {x₀ t : ℝ} (hx₀ : x₀ ≠ 0) (ht : 1 - x₀ * t ≠ 0)
    (h2t : 1 - x₀ * (2 * t) ≠ 0) :
    toyDoubleAngle x₀ (toySol x₀ t) = toySol x₀ (2 * t) := by
  have hden : 2 * x₀ - x₀ / (1 - x₀ * t) = x₀ * (1 - x₀ * (2 * t)) / (1 - x₀ * t) := by
    field_simp [ht]; ring
  simp only [toyDoubleAngle_apply, toySol_apply]
  rw [hden, div_eq_div_iff (div_ne_zero (mul_ne_zero hx₀ h2t) ht) h2t]
  field_simp [ht]

private lemma toySol_den_ne_zero {x₀ t : ℝ} (hx₀ : 0 < x₀) (ht : t < 1 / x₀) :
    1 - x₀ * t ≠ 0 := by
  have hmul : x₀ * t < 1 := by
    have := (mul_lt_mul_iff_of_pos_left hx₀).mpr ht
    rwa [mul_one_div_cancel hx₀.ne'] at this
  linarith

/-- `toyAddFormula x₀` is an explicit addition formula for `toySol x₀` on the open interval
`Set.Iio (1 / x₀)` containing `0`. -/
theorem isAdditionFormulaOn_toyAddFormula {x₀ : ℝ} (hx₀ : 0 < x₀) :
    IsAdditionFormulaOn (toySol x₀) (Set.Iio (1 / x₀))
      (additionDomain (toySol x₀) (Set.Iio (1 / x₀)))
      (fun p : ℝ × ℝ ↦ toyAddFormula x₀ p.1 p.2) := by
  rw [isAdditionFormulaOn_iff]
  intro t ht τ hτ htτ
  exact ⟨mem_additionDomain_of_mem ht hτ htτ,
    toyAddFormula_eq hx₀.ne' (toySol_den_ne_zero hx₀ ht)
      (toySol_den_ne_zero hx₀ hτ) (toySol_den_ne_zero hx₀ htτ)⟩

/-- `toyDoubleAngle x₀` is a double-angle formula for `toySol x₀` on the open interval
`Set.Iio (1 / x₀)` containing `0`. -/
theorem isDoubleAngleFormulaOn_toyDoubleAngle {x₀ : ℝ} (hx₀ : 0 < x₀) :
    IsDoubleAngleFormulaOn (toySol x₀) (Set.Iio (1 / x₀))
      (doubleAngleDomain (toySol x₀) (Set.Iio (1 / x₀))) (toyDoubleAngle x₀) := by
  rw [isDoubleAngleFormulaOn_iff]
  intro t ht h2t
  exact ⟨mem_doubleAngleDomain_of_mem ht h2t,
    toyDoubleAngle_eq hx₀.ne' (toySol_den_ne_zero hx₀ ht) (toySol_den_ne_zero hx₀ h2t)⟩

/-! ### Second Example: Shifted Weierstrass / Jacobi `dn` ODE (Section 4.2) -/

/-- Exact solution `x(t) = 7 / 12 - dn(t + δ | 1 / 4) ^ 2` (with elliptic modulus `k = 1 / 2`)
of `x' = √(4 * x ^ 3 - 13 / 12 * x - 35 / 216)`. -/
@[expose] def weierstrassExampleSol (δ t : ℝ) : ℝ :=
  7 / 12 - TauCeti.Real.jacobiDn (1 / 2) (t + δ) ^ 2

theorem weierstrassExampleSol_def (δ : ℝ) :
    weierstrassExampleSol δ = fun t ↦ 7 / 12 - TauCeti.Real.jacobiDn (1 / 2) (t + δ) ^ 2 :=
  rfl

@[simp]
theorem weierstrassExampleSol_apply (δ t : ℝ) :
    weierstrassExampleSol δ t = 7 / 12 - TauCeti.Real.jacobiDn (1 / 2) (t + δ) ^ 2 :=
  rfl

/-- Initial value `weierstrassExampleSol δ 0 = -5 / 12 + ε` when `dn(δ | 1 / 4) ^ 2 = 1 - ε`. -/
theorem weierstrassExampleSol_zero {δ ε : ℝ}
    (hδ : TauCeti.Real.jacobiDn (1 / 2) δ ^ 2 = 1 - ε) :
    weierstrassExampleSol δ 0 = -5 / 12 + ε := by
  simp only [weierstrassExampleSol_apply, zero_add, hδ]
  ring

private lemma weierstrass_k_sq_lt_one : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num

private lemma weierstrass_sn_sq (u : ℝ) :
    TauCeti.Real.jacobiSn (1 / 2) u ^ 2 =
      5 / 3 + 4 * (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) := by
  have hdn := TauCeti.Real.jacobiDn_sq weierstrass_k_sq_lt_one.le u
  linarith

private lemma weierstrass_cn_sq (u : ℝ) :
    TauCeti.Real.jacobiCn (1 / 2) u ^ 2 =
      -2 / 3 - 4 * (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) := by
  have hsc := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq (1 / 2) u
  have hsn := weierstrass_sn_sq u
  linarith

private lemma weierstrass_cubic_eq (u : ℝ) :
    4 * (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) ^ 3 -
        13 / 12 * (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) - 35 / 216 =
      ((1 / 2) * TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
        TauCeti.Real.jacobiDn (1 / 2) u) ^ 2 := by
  set x := 7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2
  have hd : TauCeti.Real.jacobiDn (1 / 2) u ^ 2 = 7 / 12 - x := by dsimp [x]; ring
  have hs : TauCeti.Real.jacobiSn (1 / 2) u ^ 2 = 5 / 3 + 4 * x := weierstrass_sn_sq u
  have hc : TauCeti.Real.jacobiCn (1 / 2) u ^ 2 = -2 / 3 - 4 * x := weierstrass_cn_sq u
  calc
    4 * x ^ 3 - 13 / 12 * x - 35 / 216
        = (1 / 4) * (5 / 3 + 4 * x) * (-2 / 3 - 4 * x) * (7 / 12 - x) := by ring
    _ = (1 / 4) * TauCeti.Real.jacobiSn (1 / 2) u ^ 2 *
          TauCeti.Real.jacobiCn (1 / 2) u ^ 2 * TauCeti.Real.jacobiDn (1 / 2) u ^ 2 := by
        rw [hs, hc, hd]
    _ = ((1 / 2) * TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
          TauCeti.Real.jacobiDn (1 / 2) u) ^ 2 := by ring

/-- `weierstrassExampleSol δ` solves `x' = √(4 * x ^ 3 - 13 / 12 * x - 35 / 216)` wherever
`sn(t + δ) ≥ 0` and `cn(t + δ) ≥ 0`. -/
theorem hasDerivAt_weierstrassExampleSol {δ t : ℝ}
    (hsn : 0 ≤ TauCeti.Real.jacobiSn (1 / 2) (t + δ))
    (hcn : 0 ≤ TauCeti.Real.jacobiCn (1 / 2) (t + δ)) :
    HasDerivAt (weierstrassExampleSol δ)
      (Real.sqrt (4 * weierstrassExampleSol δ t ^ 3 -
        13 / 12 * weierstrassExampleSol δ t - 35 / 216)) t := by
  have hdn_shift :
      HasDerivAt (fun s : ℝ ↦ TauCeti.Real.jacobiDn (1 / 2) (s + δ))
        (-((1 / 2 : ℝ) ^ 2) * TauCeti.Real.jacobiSn (1 / 2) (t + δ) *
          TauCeti.Real.jacobiCn (1 / 2) (t + δ)) t := by
    simpa using
      (TauCeti.Real.hasDerivAt_jacobiDn weierstrass_k_sq_lt_one (t + δ)).comp_add_const t δ
  have hsol :
      HasDerivAt (weierstrassExampleSol δ)
        (-(2 * TauCeti.Real.jacobiDn (1 / 2) (t + δ) *
          (-((1 / 2 : ℝ) ^ 2) * TauCeti.Real.jacobiSn (1 / 2) (t + δ) *
            TauCeti.Real.jacobiCn (1 / 2) (t + δ)))) t := by
    simpa [weierstrassExampleSol_def] using (hdn_shift.pow 2).const_sub (7 / 12)
  convert hsol using 1
  simp only [weierstrassExampleSol_apply]
  rw [weierstrass_cubic_eq (t + δ),
    Real.sqrt_sq (by
      have hdn_nonneg := TauCeti.Real.jacobiDn_nonneg (1 / 2) (t + δ)
      positivity)]
  ring

/-- Auxiliary radical
`P₁(x) = √((864 * x ^ 3 - 234 * x - 35) * (144 * x ^ 2 - 168 * x - 59) ^ 2)`. -/
@[expose] def weierstrassP1 (x : ℝ) : ℝ :=
  Real.sqrt ((864 * x ^ 3 - 234 * x - 35) * (144 * x ^ 2 - 168 * x - 59) ^ 2)

theorem weierstrassP1_def :
    weierstrassP1 = fun x ↦
      Real.sqrt ((864 * x ^ 3 - 234 * x - 35) * (144 * x ^ 2 - 168 * x - 59) ^ 2) :=
  rfl

@[simp]
theorem weierstrassP1_apply (x : ℝ) :
    weierstrassP1 x =
      Real.sqrt ((864 * x ^ 3 - 234 * x - 35) * (144 * x ^ 2 - 168 * x - 59) ^ 2) :=
  rfl

/-- Auxiliary quadratic `P₂(x) = 144 * x ^ 2 + 120 * x - 11`. -/
@[expose] def weierstrassP2 (x : ℝ) : ℝ := 144 * x ^ 2 + 120 * x - 11

theorem weierstrassP2_def : weierstrassP2 = fun x ↦ 144 * x ^ 2 + 120 * x - 11 := rfl

@[simp]
theorem weierstrassP2_apply (x : ℝ) : weierstrassP2 x = 144 * x ^ 2 + 120 * x - 11 := rfl

/-- Auxiliary linear polynomial `P₃(x) = 12 * x - 7`. -/
@[expose] def weierstrassP3 (x : ℝ) : ℝ := 12 * x - 7

theorem weierstrassP3_def : weierstrassP3 = fun x ↦ 12 * x - 7 := rfl

@[simp]
theorem weierstrassP3_apply (x : ℝ) : weierstrassP3 x = 12 * x - 7 := rfl

/-- Exact double-angle formula `R(x)` satisfying `R(x(t)) = x(2 * t)` for
`x(t) = 7 / 12 - dn(t + δ | 1 / 4) ^ 2` with `dn(δ | 1 / 4) ^ 2 = 1 - ε`. -/
@[expose] def weierstrassDoubleAngleExact (ε x : ℝ) : ℝ :=
  7 / 12 -
    ((-Real.sqrt (1 - ε) * weierstrassP2 x * (weierstrassP2 x - 6 * weierstrassP3 x) +
        2 * Real.sqrt (6 * ε - 24 * ε ^ 2) * weierstrassP1 x) /
      (weierstrassP2 x ^ 2 - 96 * ε * (864 * x ^ 3 - 234 * x - 35))) ^ 2

theorem weierstrassDoubleAngleExact_def (ε : ℝ) :
    weierstrassDoubleAngleExact ε = fun x ↦
      7 / 12 -
        ((-Real.sqrt (1 - ε) * weierstrassP2 x * (weierstrassP2 x - 6 * weierstrassP3 x) +
            2 * Real.sqrt (6 * ε - 24 * ε ^ 2) * weierstrassP1 x) /
          (weierstrassP2 x ^ 2 - 96 * ε * (864 * x ^ 3 - 234 * x - 35))) ^ 2 :=
  rfl

@[simp]
theorem weierstrassDoubleAngleExact_apply (ε x : ℝ) :
    weierstrassDoubleAngleExact ε x =
      7 / 12 -
        ((-Real.sqrt (1 - ε) * weierstrassP2 x * (weierstrassP2 x - 6 * weierstrassP3 x) +
            2 * Real.sqrt (6 * ε - 24 * ε ^ 2) * weierstrassP1 x) /
          (weierstrassP2 x ^ 2 - 96 * ε * (864 * x ^ 3 - 234 * x - 35))) ^ 2 :=
  rfl

/-- Specialization of the double-angle formula at `ε = 0` (`δ = 0`). -/
@[expose] def weierstrassDoubleAngleZero (x : ℝ) : ℝ :=
  7 / 12 - ((144 * x ^ 2 + 48 * x + 31) / (144 * x ^ 2 + 120 * x - 11)) ^ 2

theorem weierstrassDoubleAngleZero_def :
    weierstrassDoubleAngleZero = fun x ↦
      7 / 12 - ((144 * x ^ 2 + 48 * x + 31) / (144 * x ^ 2 + 120 * x - 11)) ^ 2 :=
  rfl

@[simp]
theorem weierstrassDoubleAngleZero_apply (x : ℝ) :
    weierstrassDoubleAngleZero x =
      7 / 12 - ((144 * x ^ 2 + 48 * x + 31) / (144 * x ^ 2 + 120 * x - 11)) ^ 2 :=
  rfl

/-- Printed double-angle expression in Section 4.2 of the paper, which has
`+α * P₂ * (P₂ - 6 * P₃)` in the numerator and `P₂ ^ 2 - 96 * ε * P₁ ^ 2` in the denominator. -/
@[expose] def printedWeierstrassDoubleAngle (ε x : ℝ) : ℝ :=
  7 / 12 -
    ((Real.sqrt (1 - ε) * weierstrassP2 x * (weierstrassP2 x - 6 * weierstrassP3 x) +
        2 * Real.sqrt (6 * ε - 24 * ε ^ 2) * weierstrassP1 x) /
      (weierstrassP2 x ^ 2 - 96 * ε * weierstrassP1 x ^ 2)) ^ 2

theorem printedWeierstrassDoubleAngle_def (ε : ℝ) :
    printedWeierstrassDoubleAngle ε = fun x ↦
      7 / 12 -
        ((Real.sqrt (1 - ε) * weierstrassP2 x * (weierstrassP2 x - 6 * weierstrassP3 x) +
            2 * Real.sqrt (6 * ε - 24 * ε ^ 2) * weierstrassP1 x) /
          (weierstrassP2 x ^ 2 - 96 * ε * weierstrassP1 x ^ 2)) ^ 2 :=
  rfl

@[simp]
theorem printedWeierstrassDoubleAngle_apply (ε x : ℝ) :
    printedWeierstrassDoubleAngle ε x =
      7 / 12 -
        ((Real.sqrt (1 - ε) * weierstrassP2 x * (weierstrassP2 x - 6 * weierstrassP3 x) +
            2 * Real.sqrt (6 * ε - 24 * ε ^ 2) * weierstrassP1 x) /
          (weierstrassP2 x ^ 2 - 96 * ε * weierstrassP1 x ^ 2)) ^ 2 :=
  rfl

private lemma weierstrass_double_den (u : ℝ) :
    1 - (1 / 2 : ℝ) ^ 2 * TauCeti.Real.jacobiSn (1 / 2) u ^ 2 *
        TauCeti.Real.jacobiSn (1 / 2) u ^ 2 =
      -(weierstrassP2 (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) / 36) := by
  have hs := weierstrass_sn_sq u
  simp only [weierstrassP2_apply]
  linear_combination -(1 / 4 : ℝ) * (TauCeti.Real.jacobiSn (1 / 2) u ^ 2 +
    (5 / 3 + 4 * (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2))) * hs

private lemma weierstrassP2_ne_zero (u : ℝ) :
    weierstrassP2 (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) ≠ 0 := by
  have hpos :=
    TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos weierstrass_k_sq_lt_one u u
  rw [weierstrass_double_den u] at hpos
  linarith

private lemma jacobiDn_two_mul (u : ℝ) :
    TauCeti.Real.jacobiDn (1 / 2) (2 * u) =
      -((weierstrassP2 (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) -
          6 * weierstrassP3 (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2)) /
        weierstrassP2 (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2)) := by
  set x := 7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2
  have hx : 7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2 = x := rfl
  have hd : TauCeti.Real.jacobiDn (1 / 2) u ^ 2 = 7 / 12 - x := by dsimp [x]; ring
  have hs := weierstrass_sn_sq u
  have hc := weierstrass_cn_sq u
  have hP2 : weierstrassP2 x ≠ 0 := weierstrassP2_ne_zero u
  have h2u : 2 * u = u + u := two_mul u
  rw [h2u, TauCeti.Real.jacobiDn_add weierstrass_k_sq_lt_one u u, weierstrass_double_den u, hx]
  have hnum :
      TauCeti.Real.jacobiDn (1 / 2) u * TauCeti.Real.jacobiDn (1 / 2) u -
          (1 / 2 : ℝ) ^ 2 * TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
            TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u =
        (weierstrassP2 x - 6 * weierstrassP3 x) / 36 := by
    have h1 :
        TauCeti.Real.jacobiDn (1 / 2) u * TauCeti.Real.jacobiDn (1 / 2) u -
            (1 / 2 : ℝ) ^ 2 * TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
              TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u =
          TauCeti.Real.jacobiDn (1 / 2) u ^ 2 -
            (1 / 4) * TauCeti.Real.jacobiSn (1 / 2) u ^ 2 *
              TauCeti.Real.jacobiCn (1 / 2) u ^ 2 := by
      ring
    rw [h1, hd, hs, hc]
    simp only [weierstrassP2_apply, weierstrassP3_apply]
    ring
  rw [hnum]
  field_simp [hP2]

private lemma jacobiSn_two_mul (u : ℝ) :
    TauCeti.Real.jacobiSn (1 / 2) (2 * u) =
      -(72 * TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
          TauCeti.Real.jacobiDn (1 / 2) u /
        weierstrassP2 (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2)) := by
  have hP2 := weierstrassP2_ne_zero u
  rw [two_mul, TauCeti.Real.jacobiSn_add weierstrass_k_sq_lt_one u u, weierstrass_double_den u]
  field_simp [hP2]
  ring

private lemma jacobiCn_two_mul (u : ℝ) :
    TauCeti.Real.jacobiCn (1 / 2) (2 * u) =
      -((144 * (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) ^ 2 -
          168 * (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) - 59) /
        weierstrassP2 (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2)) := by
  set x := 7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2
  have hx : 7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2 = x := rfl
  have hd : TauCeti.Real.jacobiDn (1 / 2) u ^ 2 = 7 / 12 - x := by dsimp [x]; ring
  have hs := weierstrass_sn_sq u
  have hc := weierstrass_cn_sq u
  have hP2 : weierstrassP2 x ≠ 0 := weierstrassP2_ne_zero u
  rw [two_mul, TauCeti.Real.jacobiCn_add weierstrass_k_sq_lt_one u u,
    weierstrass_double_den u, hx]
  have hnum :
      TauCeti.Real.jacobiCn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u -
          TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiDn (1 / 2) u *
            TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiDn (1 / 2) u =
        (144 * x ^ 2 - 168 * x - 59) / 36 := by
    have h1 :
        TauCeti.Real.jacobiCn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u -
            TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiDn (1 / 2) u *
              TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiDn (1 / 2) u =
          TauCeti.Real.jacobiCn (1 / 2) u ^ 2 -
            TauCeti.Real.jacobiSn (1 / 2) u ^ 2 * TauCeti.Real.jacobiDn (1 / 2) u ^ 2 := by
      ring
    rw [h1, hd, hs, hc]
    ring
  rw [hnum]
  field_simp [hP2]

/-- Double-angle identity at `δ = 0` (`ε = 0`): `weierstrassDoubleAngleZero (x(t)) = x(2 * t)`. -/
theorem weierstrassDoubleAngleZero_eq (t : ℝ) :
    weierstrassDoubleAngleZero (weierstrassExampleSol 0 t) = weierstrassExampleSol 0 (2 * t) := by
  simp only [weierstrassDoubleAngleZero_apply, weierstrassExampleSol_apply, add_zero]
  rw [jacobiDn_two_mul t]
  simp only [weierstrassP2_apply, weierstrassP3_apply]
  congr 1
  rw [neg_sq]
  congr 1
  ring

/-- Exact double-angle identity `weierstrassDoubleAngleExact ε (x(t)) = x(2 * t)` for
`x(t) = 7 / 12 - dn(t + δ | 1 / 4) ^ 2` with `dn(δ | 1 / 4) ^ 2 = 1 - ε`. -/
theorem weierstrassDoubleAngleExact_eq {δ ε t : ℝ}
    (hδ : TauCeti.Real.jacobiDn (1 / 2) δ ^ 2 = 1 - ε)
    (hsnδ : 0 ≤ TauCeti.Real.jacobiSn (1 / 2) δ)
    (hcnδ : 0 ≤ TauCeti.Real.jacobiCn (1 / 2) δ)
    (hsnu : 0 ≤ TauCeti.Real.jacobiSn (1 / 2) (t + δ))
    (hcnu : 0 ≤ TauCeti.Real.jacobiCn (1 / 2) (t + δ))
    (hQ : 0 ≤ 144 * weierstrassExampleSol δ t ^ 2 - 168 * weierstrassExampleSol δ t - 59) :
    weierstrassDoubleAngleExact ε (weierstrassExampleSol δ t) =
      weierstrassExampleSol δ (2 * t) := by
  set u := t + δ
  set x := weierstrassExampleSol δ t
  have hx : 7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2 = x := rfl
  have hP2 : weierstrassP2 x ≠ 0 := weierstrassP2_ne_zero u
  have hα : Real.sqrt (1 - ε) = TauCeti.Real.jacobiDn (1 / 2) δ := by
    rw [← hδ, Real.sqrt_sq (TauCeti.Real.jacobiDn_nonneg (1 / 2) δ)]
  have hsnδ_sq : TauCeti.Real.jacobiSn (1 / 2) δ ^ 2 = 4 * ε := by
    have hdn := TauCeti.Real.jacobiDn_sq weierstrass_k_sq_lt_one.le δ
    linarith
  have hcnδ_sq : TauCeti.Real.jacobiCn (1 / 2) δ ^ 2 = 1 - 4 * ε := by
    have hsc := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq (1 / 2) δ
    linarith
  have hβ :
      2 * Real.sqrt (6 * ε - 24 * ε ^ 2) =
        Real.sqrt 6 * TauCeti.Real.jacobiSn (1 / 2) δ * TauCeti.Real.jacobiCn (1 / 2) δ := by
    have hprod :
        6 * ε - 24 * ε ^ 2 =
          (3 / 2) * (TauCeti.Real.jacobiSn (1 / 2) δ * TauCeti.Real.jacobiCn (1 / 2) δ) ^ 2 := by
      calc
        6 * ε - 24 * ε ^ 2 = (3 / 2) * (4 * ε) * (1 - 4 * ε) := by ring
        _ = (3 / 2) * TauCeti.Real.jacobiSn (1 / 2) δ ^ 2 *
              TauCeti.Real.jacobiCn (1 / 2) δ ^ 2 := by rw [hsnδ_sq, hcnδ_sq]
        _ = (3 / 2) * (TauCeti.Real.jacobiSn (1 / 2) δ *
              TauCeti.Real.jacobiCn (1 / 2) δ) ^ 2 := by ring
    have hsqrt_six : 2 * Real.sqrt (3 / 2) = Real.sqrt 6 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (3 / 2)), mul_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hprod, Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg hsnδ hcnδ), ← mul_assoc,
      hsqrt_six]
    ring
  have hscd_sq :
      (TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
        TauCeti.Real.jacobiDn (1 / 2) u) ^ 2 =
      (864 * x ^ 3 - 234 * x - 35) / 54 := by
    have hcub := weierstrass_cubic_eq u
    change 4 * x ^ 3 - 13 / 12 * x - 35 / 216 = _ at hcub
    linarith
  have hP1 :
      weierstrassP1 x =
        3 * Real.sqrt 6 * TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
          TauCeti.Real.jacobiDn (1 / 2) u * (144 * x ^ 2 - 168 * x - 59) := by
    simp only [weierstrassP1_apply]
    have hprod :
        (864 * x ^ 3 - 234 * x - 35) * (144 * x ^ 2 - 168 * x - 59) ^ 2 =
          54 * (TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
            TauCeti.Real.jacobiDn (1 / 2) u * (144 * x ^ 2 - 168 * x - 59)) ^ 2 := by
      calc
        (864 * x ^ 3 - 234 * x - 35) * (144 * x ^ 2 - 168 * x - 59) ^ 2
            = 54 * ((864 * x ^ 3 - 234 * x - 35) / 54) *
                (144 * x ^ 2 - 168 * x - 59) ^ 2 := by ring
        _ = 54 * (TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
              TauCeti.Real.jacobiDn (1 / 2) u) ^ 2 * (144 * x ^ 2 - 168 * x - 59) ^ 2 := by
            rw [hscd_sq]
        _ = 54 * (TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
              TauCeti.Real.jacobiDn (1 / 2) u * (144 * x ^ 2 - 168 * x - 59)) ^ 2 := by ring
    have hnonneg :
        0 ≤ TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
          TauCeti.Real.jacobiDn (1 / 2) u * (144 * x ^ 2 - 168 * x - 59) := by
      have hdn_nonneg := TauCeti.Real.jacobiDn_nonneg (1 / 2) u
      positivity
    have h54 : Real.sqrt 54 = 3 * Real.sqrt 6 := by
      have : (54 : ℝ) = 3 ^ 2 * 6 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hprod, Real.sqrt_mul (by norm_num), h54, Real.sqrt_sq hnonneg]
    ring
  have h2t_split : 2 * t + δ = 2 * u + -δ := by dsimp [u]; ring
  have hden_pos :=
    TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos weierstrass_k_sq_lt_one (2 * u) (-δ)
  rw [TauCeti.Real.jacobiSn_neg] at hden_pos
  have hden_id :
      1 - (1 / 2 : ℝ) ^ 2 * TauCeti.Real.jacobiSn (1 / 2) (2 * u) ^ 2 *
          (-TauCeti.Real.jacobiSn (1 / 2) δ) ^ 2 =
        (weierstrassP2 x ^ 2 - 96 * ε * (864 * x ^ 3 - 234 * x - 35)) / weierstrassP2 x ^ 2 := by
    rw [jacobiSn_two_mul u, hx, neg_sq, neg_sq]
    have h1 :
        1 - (1 / 2 : ℝ) ^ 2 *
            (72 * TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
              TauCeti.Real.jacobiDn (1 / 2) u / weierstrassP2 x) ^ 2 *
            TauCeti.Real.jacobiSn (1 / 2) δ ^ 2 =
          1 - 1296 *
            (TauCeti.Real.jacobiSn (1 / 2) u * TauCeti.Real.jacobiCn (1 / 2) u *
              TauCeti.Real.jacobiDn (1 / 2) u) ^ 2 *
            TauCeti.Real.jacobiSn (1 / 2) δ ^ 2 / weierstrassP2 x ^ 2 := by
      ring
    rw [h1, hscd_sq, hsnδ_sq]
    field_simp [hP2]
    ring
  have hden_ne : weierstrassP2 x ^ 2 - 96 * ε * (864 * x ^ 3 - 234 * x - 35) ≠ 0 := by
    rw [hden_id] at hden_pos
    have hP2_sq : 0 < weierstrassP2 x ^ 2 := sq_pos_of_ne_zero hP2
    exact (div_pos_iff_of_pos_right hP2_sq).mp hden_pos |>.ne'
  simp only [weierstrassDoubleAngleExact_apply, weierstrassExampleSol_apply]
  change 7 / 12 -
      ((-Real.sqrt (1 - ε) * weierstrassP2 x * (weierstrassP2 x - 6 * weierstrassP3 x) +
          2 * Real.sqrt (6 * ε - 24 * ε ^ 2) * weierstrassP1 x) /
        (weierstrassP2 x ^ 2 - 96 * ε * (864 * x ^ 3 - 234 * x - 35))) ^ 2 =
    7 / 12 - TauCeti.Real.jacobiDn (1 / 2) (2 * t + δ) ^ 2
  congr 2
  rw [h2t_split, TauCeti.Real.jacobiDn_add weierstrass_k_sq_lt_one (2 * u) (-δ),
    TauCeti.Real.jacobiDn_neg, TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiCn_neg,
    hden_id, jacobiDn_two_mul u, jacobiSn_two_mul u, jacobiCn_two_mul u, hx, hα, hβ, hP1]
  have hsqrt6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  set D_den := weierstrassP2 x ^ 2 - 96 * ε * (864 * x ^ 3 - 234 * x - 35)
  field_simp [hP2, hden_ne]
  dsimp [D_den]
  ring_nf
  rw [hsqrt6]
  ring

private lemma jacobiDn_half_legendreK_sq :
    (TauCeti.Real.jacobiDn (1 / 2) (TauCeti.Real.legendreK (1 / 2) / 2) ^ 2) ^ 2 = 3 / 4 := by
  set K := TauCeti.Real.legendreK (1 / 2)
  have hcnK : TauCeti.Real.jacobiCn (1 / 2) K = 0 :=
    TauCeti.Real.jacobiCn_legendreK weierstrass_k_sq_lt_one
  have hK : K = K / 2 + K / 2 := by ring
  rw [hK, TauCeti.Real.jacobiCn_add weierstrass_k_sq_lt_one (K / 2) (K / 2)] at hcnK
  have hden :=
    TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos
      weierstrass_k_sq_lt_one (K / 2) (K / 2)
  have hnum :
      TauCeti.Real.jacobiCn (1 / 2) (K / 2) * TauCeti.Real.jacobiCn (1 / 2) (K / 2) -
        TauCeti.Real.jacobiSn (1 / 2) (K / 2) * TauCeti.Real.jacobiDn (1 / 2) (K / 2) *
          TauCeti.Real.jacobiSn (1 / 2) (K / 2) * TauCeti.Real.jacobiDn (1 / 2) (K / 2) = 0 :=
    (div_eq_zero_iff.mp hcnK).resolve_right hden.ne'
  have hsc := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq (1 / 2) (K / 2)
  have hdn := TauCeti.Real.jacobiDn_sq weierstrass_k_sq_lt_one.le (K / 2)
  set D := TauCeti.Real.jacobiDn (1 / 2) (K / 2) ^ 2
  set S := TauCeti.Real.jacobiSn (1 / 2) (K / 2) ^ 2
  set C := TauCeti.Real.jacobiCn (1 / 2) (K / 2) ^ 2
  have hnum' : C - S * D = 0 := by
    dsimp [S, C, D]
    linarith [hnum]
  linear_combination (D + 1) * hdn + (1 / 4 : ℝ) * hnum' - (1 / 4 : ℝ) * hsc

/-- Concrete discrepancy witness for the printed double-angle expression in Section 4.2: at
`t = 0` and `δ = legendreK (1 / 2) / 2`, where `dn(δ | 1 / 4) ^ 2 = 1 - ε`, the printed
formula differs from `weierstrassExampleSol δ (2 * 0)`. -/
theorem printed_weierstrassDoubleAngle_ne :
    let δ := TauCeti.Real.legendreK (1 / 2) / 2
    let ε := 1 - TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
    printedWeierstrassDoubleAngle ε (weierstrassExampleSol δ 0) ≠
      weierstrassExampleSol δ (2 * 0) := by
  intro δ ε
  set D := TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
  have hD_sq : D ^ 2 = 3 / 4 := jacobiDn_half_legendreK_sq
  have hD_pos : 0 < D := by
    have hD_nonneg : 0 ≤ D := sq_nonneg _
    nlinarith
  have hQ :
      144 * weierstrassExampleSol δ 0 ^ 2 - 168 * weierstrassExampleSol δ 0 - 59 = 0 := by
    simp only [weierstrassExampleSol_apply, zero_add]
    change 144 * (7 / 12 - D) ^ 2 - 168 * (7 / 12 - D) - 59 = 0
    linear_combination 144 * hD_sq
  have hP1 : weierstrassP1 (weierstrassExampleSol δ 0) = 0 := by
    rw [weierstrassP1_apply, hQ]
    norm_num
  have hP2_eq : weierstrassP2 (weierstrassExampleSol δ 0) = 216 - 288 * D := by
    simp only [weierstrassP2_apply, weierstrassExampleSol_apply, zero_add]
    change 144 * (7 / 12 - D) ^ 2 + 120 * (7 / 12 - D) - 11 = 216 - 288 * D
    linear_combination 144 * hD_sq
  have hP2_ne : weierstrassP2 (weierstrassExampleSol δ 0) ≠ 0 := by
    rw [hP2_eq]
    intro h0
    have : D = 3 / 4 := by linarith
    rw [this] at hD_sq
    norm_num at hD_sq
  have hP23_eq :
      weierstrassP2 (weierstrassExampleSol δ 0) - 6 * weierstrassP3 (weierstrassExampleSol δ 0) =
        216 * (1 - D) := by
    rw [hP2_eq]
    simp only [weierstrassP3_apply, weierstrassExampleSol_apply, zero_add]
    change 216 - 288 * D - 6 * (12 * (7 / 12 - D) - 7) = 216 * (1 - D)
    ring
  have hα : Real.sqrt (1 - ε) ^ 2 = D := by
    have h1ε : 1 - ε = D := by dsimp [ε, D]; ring
    rw [h1ε, Real.sq_sqrt hD_pos.le]
  have hratio_sq :
      ((weierstrassP2 (weierstrassExampleSol δ 0) -
          6 * weierstrassP3 (weierstrassExampleSol δ 0)) /
        weierstrassP2 (weierstrassExampleSol δ 0)) ^ 2 = D ^ 2 := by
    rw [hP23_eq, hP2_eq]
    have hden_ne : 216 - 288 * D ≠ 0 := by rwa [← hP2_eq]
    set den := 216 - 288 * D
    field_simp [hden_ne]
    dsimp [den]
    linear_combination (-82944 * D ^ 2 + 124416 * D - 62208) * hD_sq
  have hsimp :
      (Real.sqrt (1 - ε) * weierstrassP2 (weierstrassExampleSol δ 0) *
          (weierstrassP2 (weierstrassExampleSol δ 0) -
            6 * weierstrassP3 (weierstrassExampleSol δ 0)) /
        weierstrassP2 (weierstrassExampleSol δ 0) ^ 2) ^ 2 =
      Real.sqrt (1 - ε) ^ 2 *
        ((weierstrassP2 (weierstrassExampleSol δ 0) -
            6 * weierstrassP3 (weierstrassExampleSol δ 0)) /
          weierstrassP2 (weierstrassExampleSol δ 0)) ^ 2 := by
    field_simp [hP2_ne]
  rw [printedWeierstrassDoubleAngle_apply, hP1, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, sub_zero, hsimp, hα, hratio_sq]
  simp only [weierstrassExampleSol_apply, mul_zero, zero_add]
  intro heq
  have hD3 : D * D ^ 2 = D := by
    change 7 / 12 - D * D ^ 2 = 7 / 12 - D at heq
    linarith
  rw [hD_sq] at hD3
  linarith

/-- At `ε = 0` (`δ = 0`, `x₀ = -5 / 12`), the ODE vector field vanishes at `x₀` so
`deriv (weierstrassExampleSol 0) 0 = 0` (violating Corollary 3.1's `φ'(0) ≠ 0` hypothesis), and
both `weierstrassExampleSol 0` and the constant equilibrium `fun _ ↦ -5 / 12` solve the IVP
`x' = √(4 * x ^ 3 - 13 / 12 * x - 35 / 216)`, `x(0) = -5 / 12` while disagreeing at
`t = legendreK (1 / 2) / 2`. -/
theorem weierstrass_eps_zero_critical_and_nonunique :
    Real.sqrt (4 * (-5 / 12 : ℝ) ^ 3 - 13 / 12 * (-5 / 12) - 35 / 216) = 0 ∧
      deriv (weierstrassExampleSol 0) 0 = 0 ∧
      weierstrassExampleSol 0 0 = -5 / 12 ∧
      (∀ t : ℝ, 0 ≤ TauCeti.Real.jacobiSn (1 / 2) t →
        0 ≤ TauCeti.Real.jacobiCn (1 / 2) t →
        HasDerivAt (weierstrassExampleSol 0)
          (Real.sqrt (4 * weierstrassExampleSol 0 t ^ 3 -
            13 / 12 * weierstrassExampleSol 0 t - 35 / 216)) t) ∧
      (∀ t : ℝ,
        HasDerivAt (fun _ : ℝ ↦ (-5 / 12 : ℝ))
          (Real.sqrt (4 * (-5 / 12 : ℝ) ^ 3 - 13 / 12 * (-5 / 12) - 35 / 216)) t) ∧
      weierstrassExampleSol 0 (TauCeti.Real.legendreK (1 / 2) / 2) ≠ -5 / 12 := by
  have hrhs_zero :
      Real.sqrt (4 * (-5 / 12 : ℝ) ^ 3 - 13 / 12 * (-5 / 12) - 35 / 216) = 0 := by
    have hpoly : 4 * (-5 / 12 : ℝ) ^ 3 - 13 / 12 * (-5 / 12) - 35 / 216 = 0 := by norm_num
    rw [hpoly, Real.sqrt_zero]
  have hinit : weierstrassExampleSol 0 0 = -5 / 12 := by
    simp only [weierstrassExampleSol_apply, zero_add, TauCeti.Real.jacobiDn_zero]
    norm_num
  have hderiv0 : deriv (weierstrassExampleSol 0) 0 = 0 := by
    have h0 :=
      hasDerivAt_weierstrassExampleSol (δ := 0) (t := 0)
        (by simp [TauCeti.Real.jacobiSn_zero]) (by simp [TauCeti.Real.jacobiCn_zero])
    rw [h0.deriv, hinit, hrhs_zero]
  refine ⟨hrhs_zero, hderiv0, hinit, ?_, ?_, ?_⟩
  · intro t hsn hcn
    exact hasDerivAt_weierstrassExampleSol (by simpa using hsn) (by simpa using hcn)
  · intro t
    rw [hrhs_zero]
    exact hasDerivAt_const t (-5 / 12 : ℝ)
  · intro heq
    set D := TauCeti.Real.jacobiDn (1 / 2) (TauCeti.Real.legendreK (1 / 2) / 2) ^ 2
    have hD1 : D = 1 := by
      simp only [weierstrassExampleSol_apply, add_zero] at heq
      change 7 / 12 - D = -5 / 12 at heq
      linarith
    have hD_sq : D ^ 2 = 3 / 4 := jacobiDn_half_legendreK_sq
    rw [hD1] at hD_sq
    norm_num at hD_sq

/-- Joint non-vacuity witness for `weierstrassDoubleAngleExact_eq` at `t = 0`, exhibiting both the
`δ = 0, ε = 0` boundary case and the interior positive-`ε` witness
`δ = legendreK (1 / 2) / 4` (`0 < ε`). -/
theorem weierstrassDoubleAngleExact_nonvacuous :
    (TauCeti.Real.jacobiDn (1 / 2) 0 ^ 2 = 1 - (0 : ℝ) ∧
      0 ≤ TauCeti.Real.jacobiSn (1 / 2) 0 ∧
      0 ≤ TauCeti.Real.jacobiCn (1 / 2) 0 ∧
      0 ≤ TauCeti.Real.jacobiSn (1 / 2) (0 + 0) ∧
      0 ≤ TauCeti.Real.jacobiCn (1 / 2) (0 + 0) ∧
      0 ≤ 144 * weierstrassExampleSol 0 0 ^ 2 - 168 * weierstrassExampleSol 0 0 - 59) ∧
    (let δ := TauCeti.Real.legendreK (1 / 2) / 4
     let ε := 1 - TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
     0 < ε ∧
       TauCeti.Real.jacobiDn (1 / 2) δ ^ 2 = 1 - ε ∧
       0 ≤ TauCeti.Real.jacobiSn (1 / 2) δ ∧
       0 ≤ TauCeti.Real.jacobiCn (1 / 2) δ ∧
       0 ≤ TauCeti.Real.jacobiSn (1 / 2) (0 + δ) ∧
       0 ≤ TauCeti.Real.jacobiCn (1 / 2) (0 + δ) ∧
       0 ≤ 144 * weierstrassExampleSol δ 0 ^ 2 - 168 * weierstrassExampleSol δ 0 - 59) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [TauCeti.Real.jacobiDn_zero]
    · simp [TauCeti.Real.jacobiSn_zero]
    · simp [TauCeti.Real.jacobiCn_zero]
    · simp [TauCeti.Real.jacobiSn_zero]
    · simp [TauCeti.Real.jacobiCn_zero]
    · simp only [weierstrassExampleSol_apply, zero_add, TauCeti.Real.jacobiDn_zero]
      norm_num
  · intro δ ε
    set K := TauCeti.Real.legendreK (1 / 2)
    have hK_pos : 0 < K := TauCeti.Real.legendreK_pos weierstrass_k_sq_lt_one
    have hδ_pos : 0 < δ := by dsimp [δ, K]; linarith
    have hδ_lt_half : δ < K / 2 := by dsimp [δ, K]; linarith
    have hhalf_le_K : K / 2 ≤ K := by linarith
    have ham_pos : 0 < TauCeti.Real.jacobiAm (1 / 2) δ := by
      rw [← TauCeti.Real.jacobiAm_zero (1 / 2)]
      exact TauCeti.Real.strictMono_jacobiAm (1 / 2) hδ_pos
    have ham_lt_half : TauCeti.Real.jacobiAm (1 / 2) δ < TauCeti.Real.jacobiAm (1 / 2) (K / 2) :=
      TauCeti.Real.strictMono_jacobiAm (1 / 2) hδ_lt_half
    have ham_half_le : TauCeti.Real.jacobiAm (1 / 2) (K / 2) ≤ Real.pi / 2 := by
      rw [← TauCeti.Real.jacobiAm_legendreK weierstrass_k_sq_lt_one]
      exact (TauCeti.Real.strictMono_jacobiAm (1 / 2)).monotone hhalf_le_K
    have ham_lt_pi2 : TauCeti.Real.jacobiAm (1 / 2) δ < Real.pi / 2 :=
      lt_of_lt_of_le ham_lt_half ham_half_le
    have hsn_pos : 0 < TauCeti.Real.jacobiSn (1 / 2) δ := by
      rw [TauCeti.Real.jacobiSn_def]
      exact Real.sin_pos_of_pos_of_lt_pi ham_pos (lt_trans ham_lt_pi2 (half_lt_self Real.pi_pos))
    have hcn_nonneg : 0 ≤ TauCeti.Real.jacobiCn (1 / 2) δ := by
      rw [TauCeti.Real.jacobiCn_def]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ham_pos, Real.pi_pos], ham_lt_pi2.le⟩
    have hdn_δ := TauCeti.Real.jacobiDn_sq weierstrass_k_sq_lt_one.le δ
    have hε_pos : 0 < ε := by
      have : ε = (1 / 2 : ℝ) ^ 2 * TauCeti.Real.jacobiSn (1 / 2) δ ^ 2 := by
        dsimp [ε]
        linarith
      rw [this]
      positivity
    have hsn_lt : TauCeti.Real.jacobiSn (1 / 2) δ < TauCeti.Real.jacobiSn (1 / 2) (K / 2) := by
      rw [TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiSn_def]
      refine Real.strictMonoOn_sin ?_ ?_ ham_lt_half
      · exact ⟨by linarith, ham_lt_pi2.le⟩
      · exact ⟨by linarith, ham_half_le⟩
    have hsn_sq_lt :
        TauCeti.Real.jacobiSn (1 / 2) δ ^ 2 < TauCeti.Real.jacobiSn (1 / 2) (K / 2) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hsn_pos, abs_of_pos (lt_trans hsn_pos hsn_lt)]; exact hsn_lt)
    have hdn_half := TauCeti.Real.jacobiDn_sq weierstrass_k_sq_lt_one.le (K / 2)
    have hD_gt :
        TauCeti.Real.jacobiDn (1 / 2) (K / 2) ^ 2 < TauCeti.Real.jacobiDn (1 / 2) δ ^ 2 := by
      linarith
    have hD_half_pos : 0 < TauCeti.Real.jacobiDn (1 / 2) (K / 2) ^ 2 :=
      sq_pos_of_pos (TauCeti.Real.jacobiDn_pos weierstrass_k_sq_lt_one (K / 2))
    have hD_sq_gt :
        (3 / 4 : ℝ) < (TauCeti.Real.jacobiDn (1 / 2) δ ^ 2) ^ 2 := by
      rw [← jacobiDn_half_legendreK_sq]
      exact sq_lt_sq.mpr
        (by rw [abs_of_pos hD_half_pos, abs_of_pos (lt_trans hD_half_pos hD_gt)]; exact hD_gt)
    have hQ :
        0 ≤ 144 * weierstrassExampleSol δ 0 ^ 2 - 168 * weierstrassExampleSol δ 0 - 59 := by
      simp only [weierstrassExampleSol_apply, zero_add]
      set D := TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
      have hpoly :
          144 * (7 / 12 - D) ^ 2 - 168 * (7 / 12 - D) - 59 = 144 * (D ^ 2 - 3 / 4) := by
        ring
      rw [hpoly]
      linarith
    refine ⟨hε_pos, by dsimp [ε]; ring, hsn_pos.le, hcn_nonneg, ?_, ?_, hQ⟩
    · simpa using hsn_pos.le
    · simpa using hcn_nonneg

private lemma jacobiAm_mem_Icc_zero_pi_div_two {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (TauCeti.Real.legendreK (1 / 2))) :
    TauCeti.Real.jacobiAm (1 / 2) u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · rw [← TauCeti.Real.jacobiAm_zero (1 / 2)]
    exact (TauCeti.Real.strictMono_jacobiAm (1 / 2)).monotone hu.1
  · rw [← TauCeti.Real.jacobiAm_legendreK weierstrass_k_sq_lt_one]
    exact (TauCeti.Real.strictMono_jacobiAm (1 / 2)).monotone hu.2

private lemma jacobiSn_nonneg_of_mem_Icc {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (TauCeti.Real.legendreK (1 / 2))) :
    0 ≤ TauCeti.Real.jacobiSn (1 / 2) u := by
  have ham := jacobiAm_mem_Icc_zero_pi_div_two hu
  rw [TauCeti.Real.jacobiSn_def]
  exact Real.sin_nonneg_of_mem_Icc ⟨ham.1, le_trans ham.2 (half_le_self Real.pi_pos.le)⟩

private lemma jacobiCn_nonneg_of_mem_Icc {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (TauCeti.Real.legendreK (1 / 2))) :
    0 ≤ TauCeti.Real.jacobiCn (1 / 2) u := by
  have ham := jacobiAm_mem_Icc_zero_pi_div_two hu
  rw [TauCeti.Real.jacobiCn_def]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ham.1, Real.pi_pos], ham.2⟩

private lemma weierstrass_poly_Q_nonneg_of_mem_Icc {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (TauCeti.Real.legendreK (1 / 2) / 2)) :
    0 ≤ 144 * (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) ^ 2 -
      168 * (7 / 12 - TauCeti.Real.jacobiDn (1 / 2) u ^ 2) - 59 := by
  set K := TauCeti.Real.legendreK (1 / 2)
  have hK_pos : 0 < K := TauCeti.Real.legendreK_pos weierstrass_k_sq_lt_one
  have huK : u ∈ Set.Icc (0 : ℝ) K := ⟨hu.1, by linarith [hu.2]⟩
  have hhalfK : K / 2 ∈ Set.Icc (0 : ℝ) K := ⟨by linarith, by linarith⟩
  have ham_u := jacobiAm_mem_Icc_zero_pi_div_two huK
  have ham_half := jacobiAm_mem_Icc_zero_pi_div_two hhalfK
  have ham_le : TauCeti.Real.jacobiAm (1 / 2) u ≤ TauCeti.Real.jacobiAm (1 / 2) (K / 2) :=
    (TauCeti.Real.strictMono_jacobiAm (1 / 2)).monotone hu.2
  have hsn_nonneg : 0 ≤ TauCeti.Real.jacobiSn (1 / 2) u := jacobiSn_nonneg_of_mem_Icc huK
  have hsn_le : TauCeti.Real.jacobiSn (1 / 2) u ≤ TauCeti.Real.jacobiSn (1 / 2) (K / 2) := by
    rw [TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiSn_def]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (le_trans (neg_nonpos.mpr (div_nonneg Real.pi_pos.le (by norm_num))) ham_u.1)
      ham_half.2 ham_le
  have hsn_sq_le :
      TauCeti.Real.jacobiSn (1 / 2) u ^ 2 ≤ TauCeti.Real.jacobiSn (1 / 2) (K / 2) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg hsn_nonneg, abs_of_nonneg (le_trans hsn_nonneg hsn_le)]
      exact hsn_le)
  have hdn_u := TauCeti.Real.jacobiDn_sq weierstrass_k_sq_lt_one.le u
  have hdn_half := TauCeti.Real.jacobiDn_sq weierstrass_k_sq_lt_one.le (K / 2)
  have hD_ge :
      TauCeti.Real.jacobiDn (1 / 2) (K / 2) ^ 2 ≤ TauCeti.Real.jacobiDn (1 / 2) u ^ 2 := by
    linarith
  have hD_half_nonneg : 0 ≤ TauCeti.Real.jacobiDn (1 / 2) (K / 2) ^ 2 := sq_nonneg _
  have hD_sq_ge :
      (3 / 4 : ℝ) ≤ (TauCeti.Real.jacobiDn (1 / 2) u ^ 2) ^ 2 := by
    rw [← jacobiDn_half_legendreK_sq]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg hD_half_nonneg, abs_of_nonneg (le_trans hD_half_nonneg hD_ge)]
      exact hD_ge)
  set D := TauCeti.Real.jacobiDn (1 / 2) u ^ 2
  have hpoly :
      144 * (7 / 12 - D) ^ 2 - 168 * (7 / 12 - D) - 59 = 144 * (D ^ 2 - 3 / 4) := by
    ring
  rw [hpoly]
  linarith

private lemma weierstrassDoubleAngleExact_zero_eq (t : ℝ) :
    weierstrassDoubleAngleExact 0 (weierstrassExampleSol 0 t) =
      weierstrassExampleSol 0 (2 * t) := by
  have hP2 : weierstrassP2 (weierstrassExampleSol 0 t) ≠ 0 := by
    simpa [weierstrassExampleSol_apply] using weierstrassP2_ne_zero t
  rw [← weierstrassDoubleAngleZero_eq t, weierstrassDoubleAngleZero_apply,
    weierstrassDoubleAngleExact_apply]
  set x := weierstrassExampleSol 0 t
  simp only [weierstrassP2_apply, weierstrassP3_apply] at hP2 ⊢
  have h1 : Real.sqrt (1 - (0 : ℝ)) = 1 := by norm_num
  have h0 : Real.sqrt (6 * (0 : ℝ) - 24 * 0 ^ 2) = 0 := by norm_num
  rw [h1, h0]
  simp only [mul_zero, zero_mul, add_zero, sub_zero, neg_mul, one_mul]
  rw [← neg_sq ((144 * x ^ 2 + 48 * x + 31) / (144 * x ^ 2 + 120 * x - 11))]
  congr 2
  rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 hP2) hP2]
  ring

/-- At the exact discrepancy point `t = 0` and `δ = legendreK (1 / 2) / 2` where the printed
expression fails, the corrected double-angle formula `weierstrassDoubleAngleExact` satisfies
`weierstrassDoubleAngleExact ε (x(0)) = x(2 * 0)`. -/
theorem weierstrassDoubleAngleExact_eq_at_half_legendreK :
    let δ := TauCeti.Real.legendreK (1 / 2) / 2
    let ε := 1 - TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
    weierstrassDoubleAngleExact ε (weierstrassExampleSol δ 0) =
      weierstrassExampleSol δ (2 * 0) := by
  intro δ ε
  set K := TauCeti.Real.legendreK (1 / 2)
  have hK_pos : 0 < K := TauCeti.Real.legendreK_pos weierstrass_k_sq_lt_one
  have hδ_half : δ ∈ Set.Icc (0 : ℝ) (K / 2) := ⟨by dsimp [δ]; linarith, le_rfl⟩
  have hδ_K : δ ∈ Set.Icc (0 : ℝ) K := ⟨hδ_half.1, by dsimp [δ]; linarith⟩
  have hsnδ : 0 ≤ TauCeti.Real.jacobiSn (1 / 2) δ := jacobiSn_nonneg_of_mem_Icc hδ_K
  have hcnδ : 0 ≤ TauCeti.Real.jacobiCn (1 / 2) δ := jacobiCn_nonneg_of_mem_Icc hδ_K
  have hQ :
      0 ≤ 144 * weierstrassExampleSol δ 0 ^ 2 - 168 * weierstrassExampleSol δ 0 - 59 := by
    simpa [weierstrassExampleSol_apply] using weierstrass_poly_Q_nonneg_of_mem_Icc hδ_half
  exact weierstrassDoubleAngleExact_eq (by dsimp [ε]; ring) hsnδ hcnδ
    (by simpa using hsnδ) (by simpa using hcnδ) hQ

/-- For any interior phase shift `δ ∈ (0, K(1 / 2) / 2)` and corresponding parameter
`ε = 1 - dn(δ | 1 / 4) ^ 2` (covering the entire positive small-`ε` regime
`0 < ε < 1 - √3 / 2`), there exists `r > 0` such that on the open interval `(-r, r)`,
`weierstrassExampleSol δ` solves `x' = √(4 * x ^ 3 - 13 / 12 * x - 35 / 216)` and
`weierstrassDoubleAngleExact ε` is a double-angle formula for `weierstrassExampleSol δ`. -/
theorem weierstrassDoubleAngleExact_local_of_mem_Ioo {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (TauCeti.Real.legendreK (1 / 2) / 2)) :
    let ε := 1 - TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
    ∃ r > 0,
      (∀ t ∈ Set.Ioo (-r) r,
        HasDerivAt (weierstrassExampleSol δ)
          (Real.sqrt (4 * weierstrassExampleSol δ t ^ 3 -
            13 / 12 * weierstrassExampleSol δ t - 35 / 216)) t ∧
        weierstrassDoubleAngleExact ε (weierstrassExampleSol δ t) =
          weierstrassExampleSol δ (2 * t)) ∧
      IsDoubleAngleFormulaOn (weierstrassExampleSol δ) (Set.Ioo (-r) r) Set.univ
        (weierstrassDoubleAngleExact ε) := by
  intro ε
  set K := TauCeti.Real.legendreK (1 / 2)
  have hK_pos : 0 < K := TauCeti.Real.legendreK_pos weierstrass_k_sq_lt_one
  set r := min δ (K / 2 - δ)
  have hr : 0 < r := lt_min hδ.1 (sub_pos.mpr hδ.2)
  have hmain :
      ∀ t ∈ Set.Ioo (-r) r,
        HasDerivAt (weierstrassExampleSol δ)
          (Real.sqrt (4 * weierstrassExampleSol δ t ^ 3 -
            13 / 12 * weierstrassExampleSol δ t - 35 / 216)) t ∧
        weierstrassDoubleAngleExact ε (weierstrassExampleSol δ t) =
          weierstrassExampleSol δ (2 * t) := by
    intro t ht
    have ht_low : -δ < t := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1
    have ht_high : t < K / 2 - δ := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have htd_half : t + δ ∈ Set.Icc (0 : ℝ) (K / 2) := ⟨by linarith, by linarith⟩
    have htd_K : t + δ ∈ Set.Icc (0 : ℝ) K := ⟨htd_half.1, by linarith [htd_half.2]⟩
    have hδ_K : δ ∈ Set.Icc (0 : ℝ) K := ⟨hδ.1.le, by linarith [hδ.2]⟩
    have hsnu : 0 ≤ TauCeti.Real.jacobiSn (1 / 2) (t + δ) := jacobiSn_nonneg_of_mem_Icc htd_K
    have hcnu : 0 ≤ TauCeti.Real.jacobiCn (1 / 2) (t + δ) := jacobiCn_nonneg_of_mem_Icc htd_K
    have hQ :
        0 ≤ 144 * weierstrassExampleSol δ t ^ 2 - 168 * weierstrassExampleSol δ t - 59 := by
      simpa [weierstrassExampleSol_apply] using weierstrass_poly_Q_nonneg_of_mem_Icc htd_half
    exact ⟨hasDerivAt_weierstrassExampleSol hsnu hcnu,
      weierstrassDoubleAngleExact_eq (by dsimp [ε]; ring)
        (jacobiSn_nonneg_of_mem_Icc hδ_K) (jacobiCn_nonneg_of_mem_Icc hδ_K) hsnu hcnu hQ⟩
  refine ⟨r, hr, hmain, ?_⟩
  rw [isDoubleAngleFormulaOn_iff]
  exact fun t ht _ ↦ ⟨Set.mem_univ _, (hmain t ht).2⟩

/-- For any phase shift `δ ∈ [0, K(1 / 2) / 2)` and corresponding parameter
`ε = 1 - dn(δ | 1 / 4) ^ 2` (covering the entire small-`ε` regime `0 ≤ ε < 1 - √3 / 2`,
including the boundary `δ = 0, ε = 0`), there exists `r > 0` such that on the open interval
`(-r, r)`, `weierstrassDoubleAngleExact ε` is a double-angle formula for
`weierstrassExampleSol δ` and `weierstrassExampleSol δ` solves
`x' = √(4 * x ^ 3 - 13 / 12 * x - 35 / 216)` wherever `0 ≤ t + δ`. -/
theorem weierstrassDoubleAngleExact_local_of_mem_Ico {δ : ℝ}
    (hδ : δ ∈ Set.Ico (0 : ℝ) (TauCeti.Real.legendreK (1 / 2) / 2)) :
    let ε := 1 - TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
    ∃ r > 0,
      (∀ t ∈ Set.Ioo (-r) r,
        (0 ≤ t + δ →
          HasDerivAt (weierstrassExampleSol δ)
            (Real.sqrt (4 * weierstrassExampleSol δ t ^ 3 -
              13 / 12 * weierstrassExampleSol δ t - 35 / 216)) t) ∧
        weierstrassDoubleAngleExact ε (weierstrassExampleSol δ t) =
          weierstrassExampleSol δ (2 * t)) ∧
      IsDoubleAngleFormulaOn (weierstrassExampleSol δ) (Set.Ioo (-r) r) Set.univ
        (weierstrassDoubleAngleExact ε) := by
  intro ε
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
  · set K := TauCeti.Real.legendreK (1 / 2)
    have hK_pos : 0 < K := TauCeti.Real.legendreK_pos weierstrass_k_sq_lt_one
    have hε0 : ε = 0 := by simp [ε, TauCeti.Real.jacobiDn_zero]
    refine ⟨K / 2, by positivity, ?_, ?_⟩
    · intro t ht
      refine ⟨fun htd ↦ ?_, ?_⟩
      · have ht_K : t + 0 ∈ Set.Icc (0 : ℝ) K := ⟨htd, by linarith [ht.2]⟩
        exact hasDerivAt_weierstrassExampleSol
          (jacobiSn_nonneg_of_mem_Icc ht_K) (jacobiCn_nonneg_of_mem_Icc ht_K)
      · rw [hε0]
        exact weierstrassDoubleAngleExact_zero_eq t
    · rw [isDoubleAngleFormulaOn_iff]
      intro t _ _
      refine ⟨Set.mem_univ _, ?_⟩
      rw [hε0]
      exact weierstrassDoubleAngleExact_zero_eq t
  · obtain ⟨r, hr, hmain, hdom⟩ := weierstrassDoubleAngleExact_local_of_mem_Ioo ⟨hδ_pos, hδ.2⟩
    exact ⟨r, hr, fun t ht ↦ ⟨fun _ ↦ (hmain t ht).1, (hmain t ht).2⟩, hdom⟩

/-- For any `ε ∈ (0, 1 - √3 / 2)`, there exist an interior phase shift
`δ ∈ (0, K(1 / 2) / 2)` and radius `r > 0` such that `dn(δ | 1 / 4) ^ 2 = 1 - ε`,
`weierstrassExampleSol δ 0 = -5 / 12 + ε`, and `weierstrassDoubleAngleExact ε` is a local
double-angle formula for `weierstrassExampleSol δ` solving the ODE on `(-r, r)`. -/
theorem weierstrassDoubleAngleExact_local_of_eps {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - Real.sqrt 3 / 2)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (TauCeti.Real.legendreK (1 / 2) / 2), ∃ r > 0,
      TauCeti.Real.jacobiDn (1 / 2) δ ^ 2 = 1 - ε ∧
      weierstrassExampleSol δ 0 = -5 / 12 + ε ∧
      (∀ t ∈ Set.Ioo (-r) r,
        HasDerivAt (weierstrassExampleSol δ)
          (Real.sqrt (4 * weierstrassExampleSol δ t ^ 3 -
            13 / 12 * weierstrassExampleSol δ t - 35 / 216)) t ∧
        weierstrassDoubleAngleExact ε (weierstrassExampleSol δ t) =
          weierstrassExampleSol δ (2 * t)) ∧
      IsDoubleAngleFormulaOn (weierstrassExampleSol δ) (Set.Ioo (-r) r) Set.univ
        (weierstrassDoubleAngleExact ε) := by
  set K := TauCeti.Real.legendreK (1 / 2)
  have hK_pos : 0 < K := TauCeti.Real.legendreK_pos weierstrass_k_sq_lt_one
  let g : ℝ → ℝ := fun u ↦ TauCeti.Real.jacobiDn (1 / 2) u ^ 2
  have hg0 : g 0 = 1 := by simp [g, TauCeti.Real.jacobiDn_zero]
  have hg_half : g (K / 2) = Real.sqrt 3 / 2 := by
    refine (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp ?_
    dsimp [g]
    rw [jacobiDn_half_legendreK_sq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hg_cont : ContinuousOn g (Set.Icc 0 (K / 2)) :=
    ((TauCeti.Real.continuous_jacobiDn (1 / 2)).pow 2).continuousOn
  have hmem : 1 - ε ∈ Set.Icc (g (K / 2)) (g 0) :=
    ⟨by rw [hg_half]; linarith [hε.2], by rw [hg0]; linarith [hε.1]⟩
  obtain ⟨δ, hδ_Icc, hδ_eq⟩ :=
    intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ K / 2) hg_cont hmem
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) (K / 2) :=
    ⟨lt_of_le_of_ne hδ_Icc.1 (fun h ↦ by rw [← h, hg0] at hδ_eq; linarith [hε.1]),
     lt_of_le_of_ne hδ_Icc.2 (fun h ↦ by rw [h, hg_half] at hδ_eq; linarith [hε.2])⟩
  obtain ⟨r, hr, hmain, hdom⟩ := weierstrassDoubleAngleExact_local_of_mem_Ioo hδ_Ioo
  have hε' : 1 - TauCeti.Real.jacobiDn (1 / 2) δ ^ 2 = ε := by dsimp [g] at hδ_eq; linarith
  rw [hε'] at hmain hdom
  exact ⟨δ, hδ_Ioo, r, hr, hδ_eq, weierstrassExampleSol_zero hδ_eq, hmain, hdom⟩

/-- At the discrepancy point `δ = K(1 / 2) / 2` with `ε = 1 - dn(δ | 1 / 4) ^ 2`, all standing
hypotheses of Section 4.2 hold: `0 < ε < 1 / 4`, `weierstrassExampleSol δ 0 = -5 / 12 + ε`,
`weierstrassExampleSol δ` solves the ODE on a neighborhood of `0`, and its derivative at `0`
is nonzero. -/
theorem printed_weierstrassDoubleAngle_standing_hyps :
    let δ := TauCeti.Real.legendreK (1 / 2) / 2
    let ε := 1 - TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
    0 < ε ∧ ε < 1 / 4 ∧
      weierstrassExampleSol δ 0 = -5 / 12 + ε ∧
      (∀ᶠ t in nhds (0 : ℝ),
        HasDerivAt (weierstrassExampleSol δ)
          (Real.sqrt (4 * weierstrassExampleSol δ t ^ 3 -
            13 / 12 * weierstrassExampleSol δ t - 35 / 216)) t) ∧
      deriv (weierstrassExampleSol δ) 0 ≠ 0 := by
  intro δ ε
  set K := TauCeti.Real.legendreK (1 / 2)
  have hK_pos : 0 < K := TauCeti.Real.legendreK_pos weierstrass_k_sq_lt_one
  set D := TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
  have hD_sq : D ^ 2 = 3 / 4 := jacobiDn_half_legendreK_sq
  have hD_nonneg : 0 ≤ D := sq_nonneg _
  have hε_pos : 0 < ε := by dsimp [ε]; nlinarith
  have hε_lt : ε < 1 / 4 := by dsimp [ε]; nlinarith
  have hinit : weierstrassExampleSol δ 0 = -5 / 12 + ε :=
    weierstrassExampleSol_zero (by dsimp [ε]; ring)
  have hδ_K : 0 + δ ∈ Set.Icc (0 : ℝ) K := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have h0 := hasDerivAt_weierstrassExampleSol
    (jacobiSn_nonneg_of_mem_Icc hδ_K) (jacobiCn_nonneg_of_mem_Icc hδ_K)
  refine ⟨hε_pos, hε_lt, hinit, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds (by linarith : -(K / 2) < 0) (by linarith : (0 : ℝ) < K / 2)]
      with t ht
    have htd : t + δ ∈ Set.Icc (0 : ℝ) K :=
      ⟨by dsimp [δ]; linarith [ht.1], by dsimp [δ]; linarith [ht.2]⟩
    exact hasDerivAt_weierstrassExampleSol
      (jacobiSn_nonneg_of_mem_Icc htd) (jacobiCn_nonneg_of_mem_Icc htd)
  · rw [h0.deriv, hinit, show 4 * (-5 / 12 + ε) ^ 3 - 13 / 12 * (-5 / 12 + ε) - 35 / 216 =
      ε * (1 - 4 * ε) * (1 - ε) by ring]
    exact (Real.sqrt_pos.mpr (by nlinarith)).ne'

private lemma printed_weierstrassDoubleAngle_ne_of_small {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 100000) :
    printedWeierstrassDoubleAngle ε (-5 / 12 + ε) ≠ 7 / 12 - (1 - ε) := by
  set x := (-5 / 12 : ℝ) + ε
  set Q := 36 - 288 * ε + 144 * ε ^ 2
  have h4 : 0 < 1 - 4 * ε := by linarith
  have h1 : 0 < 1 - ε := by linarith
  have hQ_pos : 0 < Q := by dsimp [Q]; linarith [sq_nonneg ε]
  have hε2_le : ε ^ 2 ≤ ε := by
    rw [sq]
    exact mul_le_of_le_one_right hε0.le (by linarith)
  have hQ_le : Q ≤ 36 := by dsimp [Q]; linarith
  have hP2_eq : weierstrassP2 x = -36 + 144 * ε ^ 2 := by
    simp only [weierstrassP2_apply, x]; ring
  have hP23_eq : weierstrassP2 x - 6 * weierstrassP3 x = 36 - 72 * ε + 144 * ε ^ 2 := by
    simp only [weierstrassP2_apply, weierstrassP3_apply, x]; ring
  have hcub : 864 * x ^ 3 - 234 * x - 35 = 216 * ε * (1 - 4 * ε) * (1 - ε) := by
    dsimp [x]; ring
  have hpolyQ : 144 * x ^ 2 - 168 * x - 59 = Q := by dsimp [x, Q]; ring
  have h6ε_nn : 0 ≤ 6 * ε - 24 * ε ^ 2 := by nlinarith only [hε0, h4]
  have hP1_eq :
      weierstrassP1 x = 6 * Q * Real.sqrt (6 * ε - 24 * ε ^ 2) * Real.sqrt (1 - ε) := by
    rw [weierstrassP1_apply, hcub, hpolyQ,
      show 216 * ε * (1 - 4 * ε) * (1 - ε) * Q ^ 2 =
        (6 * Q) ^ 2 * (6 * ε - 24 * ε ^ 2) * (1 - ε) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hP1_sq : weierstrassP1 x ^ 2 = 216 * ε * (1 - 4 * ε) * (1 - ε) * Q ^ 2 := by
    rw [weierstrassP1_apply, hcub, hpolyQ, Real.sq_sqrt (by positivity)]
  set A := (-36 + 144 * ε ^ 2) * (36 - 72 * ε + 144 * ε ^ 2) + 72 * ε * (1 - 4 * ε) * Q
  have hnum :
      Real.sqrt (1 - ε) * weierstrassP2 x * (weierstrassP2 x - 6 * weierstrassP3 x) +
          2 * Real.sqrt (6 * ε - 24 * ε ^ 2) * weierstrassP1 x =
        Real.sqrt (1 - ε) * A := by
    rw [hP23_eq, hP2_eq, hP1_eq]
    have hsq := Real.sq_sqrt h6ε_nn
    linear_combination 12 * Q * Real.sqrt (1 - ε) * hsq
  set den := weierstrassP2 x ^ 2 - 96 * ε * weierstrassP1 x ^ 2
  have hP1_sq_le : weierstrassP1 x ^ 2 ≤ 279936 * ε := by
    rw [hP1_sq, mul_assoc (216 * ε)]
    have h14 : (1 - 4 * ε) * (1 - ε) ≤ 1 := by nlinarith only [hε0, h4, h1]
    have hQ2 : Q ^ 2 ≤ 1296 := by nlinarith only [hQ_pos, hQ_le]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left h14 (by positivity : 0 ≤ 216 * ε))
      hQ2 (sq_nonneg Q) (by positivity)
    linarith
  have h96_le : 96 * ε * weierstrassP1 x ^ 2 ≤ 270 * ε := by
    nlinarith only [hε0, hε1, hP1_sq_le]
  have hP2_sq_ge : 1225 ≤ weierstrassP2 x ^ 2 := by
    rw [hP2_eq]; nlinarith only [show -36 + 144 * ε ^ 2 ≤ -35 by linarith]
  have hden_eq : den = weierstrassP2 x ^ 2 - 96 * ε * weierstrassP1 x ^ 2 := rfl
  have hden_pos : 0 < den := by rw [hden_eq]; linarith
  have hP2A : weierstrassP2 x ^ 2 + A = ε * (5184 - 41472 * ε + 82944 * ε ^ 2) := by
    rw [hP2_eq]; dsimp [A, Q]; ring
  have hden_add_A : 0 < den + A := by
    have : 5183 * ε ≤ weierstrassP2 x ^ 2 + A := by
      rw [hP2A]; nlinarith only [hε0, hε1, sq_nonneg ε]
    rw [hden_eq]; linarith
  have hA_neg : A < 0 := by
    have : weierstrassP2 x ^ 2 + A ≤ 1 := by rw [hP2A]; nlinarith only [hε0, hε1, hε2_le]
    linarith
  have hA_sq_lt : A ^ 2 < den ^ 2 := by
    have hprod : 0 < (den - A) * (den + A) := mul_pos (by linarith) hden_add_A
    linarith [show den ^ 2 - A ^ 2 = (den - A) * (den + A) by ring]
  have hfrac_sq_lt : (Real.sqrt (1 - ε) * A / den) ^ 2 < 1 - ε := by
    have hdiv_lt : A ^ 2 / den ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hden_pos)).mpr hA_sq_lt
    rw [div_pow, mul_pow, Real.sq_sqrt h1.le, mul_div_assoc]
    exact mul_lt_of_lt_one_right h1 hdiv_lt
  rw [printedWeierstrassDoubleAngle_apply]
  change 7 / 12 -
      ((Real.sqrt (1 - ε) * weierstrassP2 x * (weierstrassP2 x - 6 * weierstrassP3 x) +
          2 * Real.sqrt (6 * ε - 24 * ε ^ 2) * weierstrassP1 x) / den) ^ 2 ≠
    7 / 12 - (1 - ε)
  rw [hnum]
  linarith

/-- Even for arbitrarily small positive `ε`, the printed expression `printedWeierstrassDoubleAngle`
in Section 4.2 fails at `t = 0` while all standing ODE hypotheses and
`weierstrassDoubleAngleExact` hold. -/
theorem exists_small_printed_weierstrassDoubleAngle_ne :
    ∀ η > 0, ∃ δ ∈ Set.Ioo (0 : ℝ) (TauCeti.Real.legendreK (1 / 2) / 2),
      let ε := 1 - TauCeti.Real.jacobiDn (1 / 2) δ ^ 2
      0 < ε ∧ ε < η ∧
      weierstrassExampleSol δ 0 = -5 / 12 + ε ∧
      (∀ᶠ t in nhds (0 : ℝ),
        HasDerivAt (weierstrassExampleSol δ)
          (Real.sqrt (4 * weierstrassExampleSol δ t ^ 3 -
            13 / 12 * weierstrassExampleSol δ t - 35 / 216)) t) ∧
      weierstrassDoubleAngleExact ε (weierstrassExampleSol δ 0) =
        weierstrassExampleSol δ (2 * 0) ∧
      printedWeierstrassDoubleAngle ε (weierstrassExampleSol δ 0) ≠
        weierstrassExampleSol δ (2 * 0) := by
  intro η hη
  set ε₀ := min (η / 2) (1 / 100000 : ℝ)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hη) (by norm_num)
  have hε₀_le : ε₀ ≤ 1 / 100000 := min_le_right _ _
  have hsqrt3 : Real.sqrt 3 < 19 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨δ, hδ_Ioo, r, hr, hδ_eq, hinit, hmain, _⟩ :=
    weierstrassDoubleAngleExact_local_of_eps ⟨hε₀_pos, by linarith⟩
  refine ⟨δ, hδ_Ioo, ?_⟩
  intro ε
  have hε_eq : ε = ε₀ := by dsimp [ε]; linarith [hδ_eq]
  rw [hε_eq]
  refine ⟨hε₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη), hinit, ?_,
    (hmain 0 ⟨neg_lt_zero.mpr hr, hr⟩).2, ?_⟩
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with t ht
    exact (hmain t ht).1
  · rw [hinit, show weierstrassExampleSol δ (2 * 0) = 7 / 12 - (1 - ε₀) by
      rw [mul_zero, hinit]; ring]
    exact printed_weierstrassDoubleAngle_ne_of_small hε₀_pos hε₀_le

end Papers.arxiv_2012_04168
