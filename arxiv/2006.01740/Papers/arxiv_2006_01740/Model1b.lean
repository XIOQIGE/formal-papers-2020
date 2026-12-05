module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. N. Roul, K. Maity, S. Kar, M. Maiti,
   "Optimum Production for a heaped stock dependent breakable item through variational
   principle", arXiv:2006.01740v1, https://arxiv.org/abs/2006.01740v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_01740.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Model-1b Optimal Control Solution Without Breakability (`arXiv:2006.01740v1`)

Closed-form optimal inventory trajectory, optimal production rate, Euler–Lagrange boundary-value
uniqueness, global variational optimality, closed-form total profit (with repaired boundary
constant and quadratic term), and breakability-cost comparison for Model-1b (`n = 1`, `b_1 = 0`).

## Main declarations

- `f1b`, `B1b`, `x1b`, `u1b`: right-hand side forcing, integration constant, optimal stock
  trajectory, and optimal production rate (Equations (26)–(28) and prose after Equation (27)).
- `model1b_euler_lagrange_iff`: equivalence between the Euler–Lagrange equation (25) and
  `x'' = f1b P t`.
- `hasDerivAt_x1b`, `hasDerivAt_deriv_x1b`, `contDiff_x1b`, `model1b_x1b_satisfies_ode`,
  `model1b_x1b_zero`, `model1b_x1b_T`, `model1b_ode_unique`: smoothness, boundary conditions,
  and uniqueness of the two-point boundary value problem.
- `model1b_u1b_eq_deriv`: verification of the state-control balance equation (Equation (28)).
- `model1b_global_optimality`: strict global optimality of `(x1b P, u1b P)` among all `C^1`
  trajectories satisfying `x(0) = x(T) = 0`.
- `closedFormProfit1b`, `model1b_profit_closed_form`: repaired closed-form total profit
  (Equation (29)).
- `model1b_profit_ge_breakability_profit`: comparison showing that removing breakability (`b_1 = 0`)
  increases maximum attainable profit (Sections 4–5).

## Source correspondence

- Section 2.4.2 (`Model-1b`, Equations (25)–(29)), Section 4 (`Sensitivity Analysis`), and
  Section 5 (`Discussion`) in `PAPER_05_300617.tex` (`arXiv:2006.01740v1`).
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2006_01740

/-- Right-hand side forcing function `f(t)` of the Model-1b Euler–Lagrange ODE (Equation (26)). -/
def f1b (P : ProductionInventoryProblem) (t : ℝ) : ℝ :=
  -2 * P.d3 * t + P.b * t / (2 * P.beta10) + P.a / (2 * P.beta10) - P.d2

theorem f1b_def (P : ProductionInventoryProblem) (t : ℝ) :
    f1b P t = -2 * P.d3 * t + P.b * t / (2 * P.beta10) + P.a / (2 * P.beta10) - P.d2 :=
  rfl

/-- Boundary-value integration constant `B` enforcing `x(T) = 0` in Model-1b
(repaired sign in the prose after Equation (27), line 302). -/
def B1b (P : ProductionInventoryProblem) : ℝ :=
  (2 * P.d3 - P.b / (2 * P.beta10)) * (P.T ^ 2 / 6) -
    (P.a / (2 * P.beta10) - P.d2) * (P.T / 2)

theorem B1b_def (P : ProductionInventoryProblem) :
    B1b P = (2 * P.d3 - P.b / (2 * P.beta10)) * (P.T ^ 2 / 6) -
      (P.a / (2 * P.beta10) - P.d2) * (P.T / 2) :=
  rfl

/-- Closed-form optimal stock trajectory `x(t)` for Model-1b with `A = 0` (Equation (27)). -/
def x1b (P : ProductionInventoryProblem) (t : ℝ) : ℝ :=
  B1b P * t - (2 * P.d3 - P.b / (2 * P.beta10)) * (t ^ 3 / 6) +
    (P.a / (2 * P.beta10) - P.d2) * (t ^ 2 / 2)

theorem x1b_def (P : ProductionInventoryProblem) (t : ℝ) :
    x1b P t = B1b P * t - (2 * P.d3 - P.b / (2 * P.beta10)) * (t ^ 3 / 6) +
      (P.a / (2 * P.beta10) - P.d2) * (t ^ 2 / 2) :=
  rfl

/-- Closed-form optimal production rate `u(t)` for Model-1b (Equation (28)). -/
def u1b (P : ProductionInventoryProblem) (t : ℝ) : ℝ :=
  B1b P + P.d1 + P.a / (2 * P.beta10) * t + P.b / (2 * P.beta10) * (t ^ 2 / 2)

theorem u1b_def (P : ProductionInventoryProblem) (t : ℝ) :
    u1b P t = B1b P + P.d1 + P.a / (2 * P.beta10) * t + P.b / (2 * P.beta10) * (t ^ 2 / 2) :=
  rfl

/-- Equivalence between the Model-1b Euler–Lagrange equation (Equation (25)) and
`x'' = f1b P t` (Equation (26)) for `\beta_{10} \ne 0` and `b_1 = 0`. -/
theorem model1b_euler_lagrange_iff (P : ProductionInventoryProblem) (t x'' : ℝ)
    (hbeta : P.beta10 ≠ 0) (_hb1 : P.b1 = 0) :
    holdingCost P t - 2 * P.beta10 * (x'' + (P.d2 + 2 * P.d3 * t)) = 0 ↔
      x'' = f1b P t := by
  rw [holdingCost_def, f1b_def]
  have h2beta : 2 * P.beta10 ≠ 0 := mul_ne_zero two_ne_zero hbeta
  constructor
  · intro h
    apply mul_left_cancel₀ h2beta
    calc
      2 * P.beta10 * x'' = (P.a + P.b * t) - 2 * P.beta10 * (P.d2 + 2 * P.d3 * t) := by
        linarith
      _ = 2 * P.beta10 *
          (-2 * P.d3 * t + P.b * t / (2 * P.beta10) + P.a / (2 * P.beta10) - P.d2) := by
        field_simp [h2beta]
        ring
  · intro h
    rw [h]
    field_simp [h2beta]
    ring

/-- First derivative of `x1b P` at `t`. -/
theorem hasDerivAt_x1b (P : ProductionInventoryProblem) (t : ℝ) :
    HasDerivAt (x1b P)
      (B1b P - (2 * P.d3 - P.b / (2 * P.beta10)) * (t ^ 2 / 2) +
        (P.a / (2 * P.beta10) - P.d2) * t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ B1b P * s) (B1b P * 1) t :=
    (hasDerivAt_id t).const_mul (B1b P)
  have h2 : HasDerivAt (fun s : ℝ ↦ (2 * P.d3 - P.b / (2 * P.beta10)) * (s ^ 3 / 6))
      ((2 * P.d3 - P.b / (2 * P.beta10)) * ((3 * t ^ 2) / 6)) t :=
    ((hasDerivAt_pow 3 t).div_const 6).const_mul (2 * P.d3 - P.b / (2 * P.beta10))
  have h3 : HasDerivAt (fun s : ℝ ↦ (P.a / (2 * P.beta10) - P.d2) * (s ^ 2 / 2))
      ((P.a / (2 * P.beta10) - P.d2) * ((2 * t ^ 1) / 2)) t :=
    ((hasDerivAt_pow 2 t).div_const 2).const_mul (P.a / (2 * P.beta10) - P.d2)
  have hfun : x1b P = fun s : ℝ ↦
      B1b P * s - (2 * P.d3 - P.b / (2 * P.beta10)) * (s ^ 3 / 6) +
        (P.a / (2 * P.beta10) - P.d2) * (s ^ 2 / 2) := funext (x1b_def P)
  rw [hfun]
  refine ((h1.sub h2).add h3).congr_deriv ?_
  ring

/-- Explicit formula for `deriv (x1b P) t`. -/
theorem deriv_x1b_eq (P : ProductionInventoryProblem) (t : ℝ) :
    deriv (x1b P) t =
      B1b P - (2 * P.d3 - P.b / (2 * P.beta10)) * (t ^ 2 / 2) +
        (P.a / (2 * P.beta10) - P.d2) * t :=
  (hasDerivAt_x1b P t).deriv

/-- Second derivative of `x1b P` at `t` equals `f1b P t`. -/
theorem hasDerivAt_deriv_x1b (P : ProductionInventoryProblem) (t : ℝ) :
    HasDerivAt (deriv (x1b P)) (f1b P t) t := by
  have hfun : deriv (x1b P) = fun s : ℝ ↦
      B1b P - (2 * P.d3 - P.b / (2 * P.beta10)) * (s ^ 2 / 2) +
        (P.a / (2 * P.beta10) - P.d2) * s := funext (deriv_x1b_eq P)
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ B1b P) 0 t := hasDerivAt_const t (B1b P)
  have h2 : HasDerivAt (fun s : ℝ ↦ (2 * P.d3 - P.b / (2 * P.beta10)) * (s ^ 2 / 2))
      ((2 * P.d3 - P.b / (2 * P.beta10)) * ((2 * t ^ 1) / 2)) t :=
    ((hasDerivAt_pow 2 t).div_const 2).const_mul (2 * P.d3 - P.b / (2 * P.beta10))
  have h3 : HasDerivAt (fun s : ℝ ↦ (P.a / (2 * P.beta10) - P.d2) * s)
      ((P.a / (2 * P.beta10) - P.d2) * 1) t :=
    (hasDerivAt_id t).const_mul (P.a / (2 * P.beta10) - P.d2)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  rw [f1b_def]
  ring

/-- `x1b P` is `C^2` on `ℝ`. -/
theorem contDiff_two_x1b (P : ProductionInventoryProblem) : ContDiff ℝ 2 (x1b P) := by
  have hfun : x1b P = fun s : ℝ ↦
      B1b P * s - (2 * P.d3 - P.b / (2 * P.beta10)) * (s ^ 3 / 6) +
        (P.a / (2 * P.beta10) - P.d2) * (s ^ 2 / 2) := funext (x1b_def P)
  rw [hfun]
  fun_prop

/-- `x1b P` is `C^1` on `ℝ`. -/
theorem contDiff_x1b (P : ProductionInventoryProblem) : ContDiff ℝ 1 (x1b P) :=
  (contDiff_two_x1b P).of_le one_le_two

/-- `x1b P` satisfies the second-order ODE `x''(t) = f1b P t` everywhere. -/
theorem model1b_x1b_satisfies_ode (P : ProductionInventoryProblem) (t : ℝ) :
    deriv (deriv (x1b P)) t = f1b P t :=
  (hasDerivAt_deriv_x1b P t).deriv

/-- Initial boundary condition `x1b P 0 = 0`. -/
theorem model1b_x1b_zero (P : ProductionInventoryProblem) : x1b P 0 = 0 := by
  rw [x1b_def]
  ring

/-- Terminal boundary condition `x1b P P.T = 0`. -/
theorem model1b_x1b_T (P : ProductionInventoryProblem) : x1b P P.T = 0 := by
  rw [x1b_def, B1b_def]
  ring

private theorem eq_zero_of_integral_sq_eq_zero {f : ℝ → ℝ} {T : ℝ}
    (hf : Continuous f) (hT : 0 < T) (hint : ∫ t in (0 : ℝ)..T, (f t) ^ 2 = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, f t = 0 := by
  intro t ht
  by_contra hne
  have hpos := intervalIntegral.integral_pos hT
    ((hf.pow 2).continuousOn) (fun _ _ ↦ sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero hne⟩
  simp only [Pi.pow_apply] at hpos
  linarith

private theorem eq_zero_of_deriv_eq_zero_on_Icc {w : ℝ → ℝ} {T : ℝ}
    (hw_diff : Differentiable ℝ w) (hw'_cont : Continuous (deriv w))
    (hw0 : w 0 = 0) (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) T, deriv w s = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, w t = 0 := by
  intro t ht
  have hint_eq : ∫ s in (0 : ℝ)..t, deriv w s = 0 := by
    calc
      ∫ s in (0 : ℝ)..t, deriv w s = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hs
        exact hderiv s ⟨hs.1, hs.2.trans ht.2⟩
      _ = 0 := intervalIntegral.integral_zero
  have hftc : ∫ s in (0 : ℝ)..t, deriv w s = w t - w 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hw_diff s).hasDerivAt) (hw'_cont.intervalIntegrable 0 t)
  linarith

private theorem continuous_profitIntegrand (P : ProductionInventoryProblem) {y v : ℝ → ℝ}
    (hy : Continuous y) (hv : Continuous v) :
    Continuous (fun t : ℝ ↦ profitIntegrand P t (y t) (v t)) := by
  have hfun : (fun t : ℝ ↦ profitIntegrand P t (y t) (v t)) = fun t : ℝ ↦
      P.p * (P.d1 + P.d2 * t + P.d3 * t ^ 2) - (P.a + P.b * t) * y t -
        (P.c10 * v t + devCost P + P.beta10 * (v t) ^ 2) -
        (P.s1 + P.s2 * v t) / P.T := by
    ext t
    rw [profitIntegrand_def, demand_def, holdingCost_def, totalProdCostRate_def,
      setupCostRate_def]
  rw [hfun]
  fun_prop

/-- Uniqueness of the `C^2` two-point boundary-value solution `x1b P` for Model-1b
(Equations (26)–(27) and prose after Equation (27)). -/
theorem model1b_ode_unique (P : ProductionInventoryProblem) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (hy0 : y 0 = 0) (hyT : y P.T = 0) (hT : 0 ≤ P.T)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) P.T, deriv (deriv y) t = f1b P t) :
    ∀ t ∈ Set.Icc (0 : ℝ) P.T, y t = x1b P t := by
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · intro t ht
    rw [← hT0, Set.Icc_self, Set.mem_singleton_iff] at ht
    rw [ht, hy0, model1b_x1b_zero]
  let w : ℝ → ℝ := fun t ↦ y t - x1b P t
  have hy_diff : Differentiable ℝ y := (hy.of_le one_le_two).differentiable one_ne_zero
  have hx_diff : Differentiable ℝ (x1b P) := (contDiff_x1b P).differentiable one_ne_zero
  have hw_diff : Differentiable ℝ w := hy_diff.sub hx_diff
  have hw_cont : Continuous w := hw_diff.continuous
  have hy'_diff : Differentiable ℝ (deriv y) := hy.differentiable_deriv_two
  have hx'_diff : Differentiable ℝ (deriv (x1b P)) := (contDiff_two_x1b P).differentiable_deriv_two
  have hw'_eq : deriv w = fun t ↦ deriv y t - deriv (x1b P) t := funext fun t ↦
    deriv_sub (hy_diff t) (hx_diff t)
  have hw'_diff : Differentiable ℝ (deriv w) := by
    rw [hw'_eq]
    exact hy'_diff.sub hx'_diff
  have hw'_cont : Continuous (deriv w) := hw'_diff.continuous
  have hw''_eq : deriv (deriv w) = fun t ↦ deriv (deriv y) t - deriv (deriv (x1b P)) t := by
    ext t
    rw [hw'_eq]
    exact deriv_sub (hy'_diff t) (hx'_diff t)
  have hw''_cont : Continuous (deriv (deriv w)) := by
    rw [hw''_eq]
    exact (hy.deriv' (n := 1)).continuous_deriv_one.sub
      ((contDiff_two_x1b P).deriv' (n := 1)).continuous_deriv_one
  have hw0 : w 0 = 0 := by simp [w, hy0, model1b_x1b_zero]
  have hwT : w P.T = 0 := by simp [w, hyT, model1b_x1b_T]
  have hftc : ∫ t in (0 : ℝ)..P.T, ((deriv w t) ^ 2 + w t * deriv (deriv w) t) =
      w P.T * deriv w P.T - w 0 * deriv w 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ w t * deriv w t) (fun t _ ↦ ?_)
      (((hw'_cont.pow 2).add (hw_cont.mul hw''_cont)).intervalIntegrable 0 P.T)
    refine ((hw_diff t).hasDerivAt.mul (hw'_diff t).hasDerivAt).congr_deriv ?_
    ring
  rw [hwT, hw0, zero_mul, zero_mul, sub_zero] at hftc
  have hint_sq : ∫ t in (0 : ℝ)..P.T, (deriv w t) ^ 2 = 0 := by
    have hcongr : ∫ t in (0 : ℝ)..P.T, ((deriv w t) ^ 2 + w t * deriv (deriv w) t) =
        ∫ t in (0 : ℝ)..P.T, (deriv w t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht
      have h0 : deriv (deriv w) t = 0 := by
        rw [hw''_eq]
        dsimp only
        rw [hode t ht, model1b_x1b_satisfies_ode]
        ring
      rw [h0]
      ring
    linarith [hftc, hcongr]
  have hw'_zero := eq_zero_of_integral_sq_eq_zero hw'_cont hTpos hint_sq
  have hw_zero := eq_zero_of_deriv_eq_zero_on_Icc hw_diff hw'_cont hw0 hw'_zero
  intro t ht
  linarith [hw_zero t ht]

/-- Verification that `(x1b P, u1b P)` satisfies the state-control balance equation
`\dot{x}(t) + d(t) + B(x(t)) = u(t)` when `b_1 = 0` (Equation (28)). -/
theorem model1b_u1b_eq_deriv (P : ProductionInventoryProblem) (hb1 : P.b1 = 0) (t : ℝ) :
    deriv (x1b P) t + demand P t + breakability P (x1b P t) = u1b P t := by
  rw [deriv_x1b_eq, demand_def, breakability_def, u1b_def, hb1]
  ring

private theorem hasDerivAt_u1b (P : ProductionInventoryProblem) (t : ℝ) :
    HasDerivAt (u1b P) (f1b P t + P.d2 + 2 * P.d3 * t) t := by
  have hfun : u1b P = fun s : ℝ ↦
      B1b P + P.d1 + P.a / (2 * P.beta10) * s + P.b / (2 * P.beta10) * (s ^ 2 / 2) :=
    funext (u1b_def P)
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ B1b P + P.d1) 0 t := hasDerivAt_const t (B1b P + P.d1)
  have h2 : HasDerivAt (fun s : ℝ ↦ P.a / (2 * P.beta10) * s)
      (P.a / (2 * P.beta10) * 1) t :=
    (hasDerivAt_id t).const_mul (P.a / (2 * P.beta10))
  have h3 : HasDerivAt (fun s : ℝ ↦ P.b / (2 * P.beta10) * (s ^ 2 / 2))
      (P.b / (2 * P.beta10) * ((2 * t ^ 1) / 2)) t :=
    ((hasDerivAt_pow 2 t).div_const 2).const_mul (P.b / (2 * P.beta10))
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [f1b_def]
  ring

/-- Global variational optimality of `(x1b P, u1b P)` for Model-1b (`0 < \beta_{10}`, `b_1 = 0`)
over all `C^1` trajectories `y` with `y(0) = y(T) = 0` and associated controls `v`. -/
theorem model1b_global_optimality (P : ProductionInventoryProblem)
    (hbeta : 0 < P.beta10) (hT : 0 ≤ P.T) (hb1 : P.b1 = 0)
    {y v : ℝ → ℝ} (hy : ContDiff ℝ 1 y) (hy0 : y 0 = 0) (hyT : y P.T = 0)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) P.T, deriv y t = v t - demand P t - breakability P (y t)) :
    profitFunctional P y v ≤ profitFunctional P (x1b P) (u1b P) ∧
      (profitFunctional P y v = profitFunctional P (x1b P) (u1b P) ↔
        ∀ t ∈ Set.Icc (0 : ℝ) P.T, y t = x1b P t) := by
  let w : ℝ → ℝ := fun t ↦ y t - x1b P t
  let v0 : ℝ → ℝ := fun t ↦ deriv y t + demand P t
  let phi' : ℝ → ℝ := fun t ↦
    holdingCost P t * w t + (P.c10 + P.s2 / P.T + 2 * P.beta10 * u1b P t) * deriv w t
  have hy_diff : Differentiable ℝ y := hy.differentiable one_ne_zero
  have hx_diff : Differentiable ℝ (x1b P) := (contDiff_x1b P).differentiable one_ne_zero
  have hw_diff : Differentiable ℝ w := hy_diff.sub hx_diff
  have hw_cont : Continuous w := hw_diff.continuous
  have hy'_cont : Continuous (deriv y) := hy.continuous_deriv_one
  have hx'_cont : Continuous (deriv (x1b P)) := (contDiff_x1b P).continuous_deriv_one
  have hw'_eq : deriv w = fun t ↦ deriv y t - deriv (x1b P) t := funext fun t ↦
    deriv_sub (hy_diff t) (hx_diff t)
  have hw'_cont : Continuous (deriv w) := by
    rw [hw'_eq]
    exact hy'_cont.sub hx'_cont
  have hd_cont : Continuous (demand P) := by
    have hfun : demand P = fun t : ℝ ↦ P.d1 + P.d2 * t + P.d3 * t ^ 2 := funext (demand_def P)
    rw [hfun]
    fun_prop
  have hh_cont : Continuous (holdingCost P) := by
    have hfun : holdingCost P = fun t : ℝ ↦ P.a + P.b * t := funext (holdingCost_def P)
    rw [hfun]
    fun_prop
  have hu_cont : Continuous (u1b P) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_u1b P t).continuousAt
  have hw0 : w 0 = 0 := by simp [w, hy0, model1b_x1b_zero]
  have hwT : w P.T = 0 := by simp [w, hyT, model1b_x1b_T]
  have hphi'_cont : Continuous phi' :=
    (hh_cont.mul hw_cont).add
      ((continuous_const.add (continuous_const.mul hu_cont)).mul hw'_cont)
  have hphi_int : ∫ t in (0 : ℝ)..P.T, phi' t = 0 := by
    have hftc : ∫ t in (0 : ℝ)..P.T, phi' t =
        (P.c10 + P.s2 / P.T + 2 * P.beta10 * u1b P P.T) * w P.T -
          (P.c10 + P.s2 / P.T + 2 * P.beta10 * u1b P 0) * w 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (P.c10 + P.s2 / P.T + 2 * P.beta10 * u1b P t) * w t)
        (fun t _ ↦ ?_) (hphi'_cont.intervalIntegrable 0 P.T)
      have hc_deriv : HasDerivAt (fun s : ℝ ↦ P.c10 + P.s2 / P.T + 2 * P.beta10 * u1b P s)
          (holdingCost P t) t := by
        refine ((hasDerivAt_const t (P.c10 + P.s2 / P.T)).add
          ((hasDerivAt_u1b P t).const_mul (2 * P.beta10))).congr_deriv ?_
        have hode_eq := (model1b_euler_lagrange_iff P t (f1b P t) hbeta.ne' hb1).mpr rfl
        linarith
      exact hc_deriv.mul (hw_diff t).hasDerivAt
    rw [hwT, hw0] at hftc
    linarith
  have hv_eq : profitFunctional P y v =
      ∫ t in (0 : ℝ)..P.T, profitIntegrand P t (y t) (v0 t) := by
    rw [profitFunctional_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    have hbal := hv t ht
    rw [breakability_def, hb1] at hbal
    have hvt : v t = v0 t := by
      dsimp [v0]
      linarith
    rw [hvt]
  have hpt_id : ∀ t : ℝ,
      profitIntegrand P t (x1b P t) (u1b P t) - profitIntegrand P t (y t) (v0 t) =
        P.beta10 * (deriv w t) ^ 2 + phi' t := by
    intro t
    have hu_t : u1b P t = deriv (x1b P) t + demand P t := by
      have h := model1b_u1b_eq_deriv P hb1 t
      rw [breakability_def, hb1] at h
      linarith
    have hy_t : y t = x1b P t + w t := by
      dsimp [w]
      ring
    have hv0_t : v0 t = u1b P t + deriv w t := by
      dsimp [v0]
      rw [hw'_eq, hu_t]
      dsimp only
      ring
    rw [hy_t, hv0_t]
    dsimp [phi']
    rw [profitIntegrand_def, profitIntegrand_def, holdingCost_def,
      totalProdCostRate_def, totalProdCostRate_def, setupCostRate_def, setupCostRate_def]
    ring
  have hv0_cont : Continuous v0 := by
    dsimp [v0]
    exact hy'_cont.add hd_cont
  have hcont_opt := continuous_profitIntegrand P hx_diff.continuous hu_cont
  have hcont_y := continuous_profitIntegrand P hy_diff.continuous hv0_cont
  have hdiff_int :
      profitFunctional P (x1b P) (u1b P) - profitFunctional P y v =
        P.beta10 * ∫ t in (0 : ℝ)..P.T, (deriv w t) ^ 2 := by
    rw [profitFunctional_def, hv_eq,
      ← intervalIntegral.integral_sub (hcont_opt.intervalIntegrable 0 P.T)
        (hcont_y.intervalIntegrable 0 P.T)]
    have hcongr :
        (∫ t in (0 : ℝ)..P.T,
          (profitIntegrand P t (x1b P t) (u1b P t) - profitIntegrand P t (y t) (v0 t))) =
        ∫ t in (0 : ℝ)..P.T, (P.beta10 * (deriv w t) ^ 2 + phi' t) :=
      intervalIntegral.integral_congr fun t _ ↦ hpt_id t
    rw [hcongr,
      intervalIntegral.integral_add (f := fun t : ℝ ↦ P.beta10 * (deriv w t) ^ 2) (g := phi')
        ((continuous_const.mul (hw'_cont.pow 2)).intervalIntegrable 0 P.T)
        (hphi'_cont.intervalIntegrable 0 P.T),
      intervalIntegral.integral_const_mul, hphi_int, add_zero]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..P.T, (deriv w t) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hT fun _ ↦ sq_nonneg _
  refine ⟨by linarith [mul_nonneg hbeta.le hnonneg], ?_⟩
  constructor
  · intro heq
    have hint_zero : ∫ t in (0 : ℝ)..P.T, (deriv w t) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hbeta.ne'
    rcases eq_or_lt_of_le hT with hT0 | hTpos
    · intro t ht
      rw [← hT0, Set.Icc_self, Set.mem_singleton_iff] at ht
      rw [ht, hy0, model1b_x1b_zero]
    · have hw'_zero := eq_zero_of_integral_sq_eq_zero hw'_cont hTpos hint_zero
      have hw_zero := eq_zero_of_deriv_eq_zero_on_Icc hw_diff hw'_cont hw0 hw'_zero
      intro t ht
      linarith [hw_zero t ht]
  · intro hy_eq
    rcases eq_or_lt_of_le hT with hT0 | hTpos
    · rw [profitFunctional_def, profitFunctional_def, ← hT0,
        intervalIntegral.integral_same, intervalIntegral.integral_same]
    · have hderiv_Ioo : Set.EqOn (deriv y) (deriv (x1b P)) (Set.Ioo (0 : ℝ) P.T) := by
        intro t ht
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hy_eq s (Set.Ioo_subset_Icc_self hs)
      have hderiv_Icc : Set.EqOn (deriv y) (deriv (x1b P)) (Set.Icc (0 : ℝ) P.T) := by
        have hcl : Set.Icc (0 : ℝ) P.T ⊆ closure (Set.Ioo (0 : ℝ) P.T) := by
          rw [closure_Ioo hTpos.ne]
        exact (hderiv_Ioo.closure hy'_cont hx'_cont).mono hcl
      rw [profitFunctional_def, profitFunctional_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht
      have hvt : v t = u1b P t := by
        have h1 := hv t ht
        have h2 := model1b_u1b_eq_deriv P hb1 t
        rw [breakability_def, hb1] at h1 h2
        rw [hy_eq t ht, hderiv_Icc ht] at h1
        linarith
      rw [hy_eq t ht, hvt]

/-- Repaired closed-form total profit `J_{\max}` for Model-1b (Equation (29)). -/
def closedFormProfit1b (P : ProductionInventoryProblem) : ℝ :=
  P.p * (P.d1 * P.T + P.d2 * P.T ^ 2 / 2 + P.d3 * P.T ^ 3 / 3) -
    (devCost P + P.s1 / P.T) * P.T -
    P.a * (B1b P * P.T ^ 2 / 2 - (2 * P.d3 - P.b / (2 * P.beta10)) * P.T ^ 4 / 24 +
      (P.a / (2 * P.beta10) - P.d2) * P.T ^ 3 / 6) -
    P.b * (B1b P * P.T ^ 3 / 3 - (2 * P.d3 - P.b / (2 * P.beta10)) * P.T ^ 5 / 30 +
      (P.a / (2 * P.beta10) - P.d2) * P.T ^ 4 / 8) -
    (P.c10 + P.s2 / P.T) * (B1b P * P.T + P.d1 * P.T + P.b / (2 * P.beta10) * (P.T ^ 3 / 6) +
      P.a / (2 * P.beta10) * (P.T ^ 2 / 2)) -
    P.beta10 * ((B1b P + P.d1) ^ 2 * P.T + (P.b / (2 * P.beta10)) ^ 2 * P.T ^ 5 / 20 +
      (P.a / (2 * P.beta10)) ^ 2 * P.T ^ 3 / 3 +
      P.b * (B1b P + P.d1) / P.beta10 * (P.T ^ 3 / 6) +
      P.a * (B1b P + P.d1) / (2 * P.beta10) * P.T ^ 2 +
      P.a * P.b / (16 * P.beta10 ^ 2) * P.T ^ 4)

theorem closedFormProfit1b_def (P : ProductionInventoryProblem) :
    closedFormProfit1b P =
      P.p * (P.d1 * P.T + P.d2 * P.T ^ 2 / 2 + P.d3 * P.T ^ 3 / 3) -
        (devCost P + P.s1 / P.T) * P.T -
        P.a * (B1b P * P.T ^ 2 / 2 - (2 * P.d3 - P.b / (2 * P.beta10)) * P.T ^ 4 / 24 +
          (P.a / (2 * P.beta10) - P.d2) * P.T ^ 3 / 6) -
        P.b * (B1b P * P.T ^ 3 / 3 - (2 * P.d3 - P.b / (2 * P.beta10)) * P.T ^ 5 / 30 +
          (P.a / (2 * P.beta10) - P.d2) * P.T ^ 4 / 8) -
        (P.c10 + P.s2 / P.T) * (B1b P * P.T + P.d1 * P.T + P.b / (2 * P.beta10) * (P.T ^ 3 / 6) +
          P.a / (2 * P.beta10) * (P.T ^ 2 / 2)) -
        P.beta10 * ((B1b P + P.d1) ^ 2 * P.T + (P.b / (2 * P.beta10)) ^ 2 * P.T ^ 5 / 20 +
          (P.a / (2 * P.beta10)) ^ 2 * P.T ^ 3 / 3 +
          P.b * (B1b P + P.d1) / P.beta10 * (P.T ^ 3 / 6) +
          P.a * (B1b P + P.d1) / (2 * P.beta10) * P.T ^ 2 +
          P.a * P.b / (16 * P.beta10 ^ 2) * P.T ^ 4) :=
  rfl

/-- Closed-form evaluation of `profitFunctional P (x1b P) (u1b P)` for Model-1b
(repaired Equation (29)). -/
theorem model1b_profit_closed_form (P : ProductionInventoryProblem)
    (hbeta : P.beta10 ≠ 0) (_hT : P.T ≠ 0) (_hb1 : P.b1 = 0) :
    profitFunctional P (x1b P) (u1b P) = closedFormProfit1b P := by
  let F : ℝ → ℝ := fun t ↦
    P.p * (P.d1 * t + P.d2 * t ^ 2 / 2 + P.d3 * t ^ 3 / 3) -
      (devCost P + P.s1 / P.T) * t -
      P.a * (B1b P * t ^ 2 / 2 - (2 * P.d3 - P.b / (2 * P.beta10)) * t ^ 4 / 24 +
        (P.a / (2 * P.beta10) - P.d2) * t ^ 3 / 6) -
      P.b * (B1b P * t ^ 3 / 3 - (2 * P.d3 - P.b / (2 * P.beta10)) * t ^ 5 / 30 +
        (P.a / (2 * P.beta10) - P.d2) * t ^ 4 / 8) -
      (P.c10 + P.s2 / P.T) * (B1b P * t + P.d1 * t + P.b / (2 * P.beta10) * (t ^ 3 / 6) +
        P.a / (2 * P.beta10) * (t ^ 2 / 2)) -
      P.beta10 * ((B1b P + P.d1) ^ 2 * t + (P.b / (2 * P.beta10)) ^ 2 * t ^ 5 / 20 +
        (P.a / (2 * P.beta10)) ^ 2 * t ^ 3 / 3 +
        P.b * (B1b P + P.d1) / P.beta10 * (t ^ 3 / 6) +
        P.a * (B1b P + P.d1) / (2 * P.beta10) * t ^ 2 +
        P.a * P.b / (16 * P.beta10 ^ 2) * t ^ 4)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (profitIntegrand P t (x1b P t) (u1b P t)) t := by
    intro t
    have hi : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hd1 := (((hi.const_mul P.d1).add
      (((hasDerivAt_pow 2 t).div_const 2).const_mul P.d2)).add
      (((hasDerivAt_pow 3 t).div_const 3).const_mul P.d3)).const_mul P.p
    have hd2 := hi.const_mul (devCost P + P.s1 / P.T)
    have hd3 := (((((hasDerivAt_pow 2 t).const_mul (B1b P)).div_const 2).sub
      (((hasDerivAt_pow 4 t).const_mul (2 * P.d3 - P.b / (2 * P.beta10))).div_const 24)).add
      (((hasDerivAt_pow 3 t).const_mul (P.a / (2 * P.beta10) - P.d2)).div_const 6)).const_mul P.a
    have hd4 := (((((hasDerivAt_pow 3 t).const_mul (B1b P)).div_const 3).sub
      (((hasDerivAt_pow 5 t).const_mul (2 * P.d3 - P.b / (2 * P.beta10))).div_const 30)).add
      (((hasDerivAt_pow 4 t).const_mul (P.a / (2 * P.beta10) - P.d2)).div_const 8)).const_mul P.b
    have hd5 := (((((hi.const_mul (B1b P)).add (hi.const_mul P.d1)).add
      (((hasDerivAt_pow 3 t).div_const 6).const_mul (P.b / (2 * P.beta10)))).add
      (((hasDerivAt_pow 2 t).div_const 2).const_mul (P.a / (2 * P.beta10)))).const_mul
      (P.c10 + P.s2 / P.T))
    have hd6 := (((((((hi.const_mul ((B1b P + P.d1) ^ 2)).add
      (((hasDerivAt_pow 5 t).const_mul ((P.b / (2 * P.beta10)) ^ 2)).div_const 20)).add
      (((hasDerivAt_pow 3 t).const_mul ((P.a / (2 * P.beta10)) ^ 2)).div_const 3)).add
      (((hasDerivAt_pow 3 t).div_const 6).const_mul (P.b * (B1b P + P.d1) / P.beta10))).add
      ((hasDerivAt_pow 2 t).const_mul (P.a * (B1b P + P.d1) / (2 * P.beta10)))).add
      ((hasDerivAt_pow 4 t).const_mul (P.a * P.b / (16 * P.beta10 ^ 2)))).const_mul P.beta10)
    convert ((((hd1.sub hd2).sub hd3).sub hd4).sub hd5).sub hd6 using 1
    · ext s
      simp only [Pi.sub_apply, Pi.add_apply]
      dsimp [F]
      ring
    · rw [profitIntegrand_def, demand_def, holdingCost_def, totalProdCostRate_def,
        setupCostRate_def, x1b_def, u1b_def]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [hbeta]
      ring
  have hcont : Continuous (fun t : ℝ ↦ profitIntegrand P t (x1b P t) (u1b P t)) :=
    continuous_profitIntegrand P (contDiff_x1b P).continuous
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_u1b P t).continuousAt)
  rw [profitFunctional_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ ↦ hF_deriv t)
      (hcont.intervalIntegrable 0 P.T)]
  have hF0 : F 0 = 0 := by
    dsimp [F]
    ring
  have hFT : F P.T = closedFormProfit1b P := (closedFormProfit1b_def P).symm
  rw [hFT, hF0, sub_zero]

/-- Breakability-cost comparison (Section 4): for any admissible trajectory `(x, u)` under
positive breakability `0 < b_1` with non-negative demand and linear unit production-setup cost,
the Model-1b optimum (`b_1 = 0`) achieves at least as much total profit, and strictly more
whenever total cumulative inventory `∫_0^T x(t) dt > 0` and `c_{10} + s_2 / T > 0`. -/
theorem model1b_profit_ge_breakability_profit (P : ProductionInventoryProblem)
    (hbeta : 0 < P.beta10) (hT : 0 ≤ P.T) (hb1 : 0 < P.b1)
    (hc : 0 ≤ P.c10 + P.s2 / P.T)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) P.T, 0 ≤ demand P t)
    {x u : ℝ → ℝ} (hadm : IsAdmissibleTrajectory P x u) :
    let P0 : ProductionInventoryProblem := { P with b1 := 0 }
    profitFunctional P x u ≤ profitFunctional P0 (x1b P0) (u1b P0) ∧
      ((0 < ∫ t in (0 : ℝ)..P.T, x t ∧ 0 < P.c10 + P.s2 / P.T) →
        profitFunctional P x u < profitFunctional P0 (x1b P0) (u1b P0)) := by
  intro P0
  obtain ⟨hx_cont, hx0, hxT, hbal_all⟩ := (isAdmissibleTrajectory_iff P x u).mp hadm
  let u0 : ℝ → ℝ := fun t ↦ deriv x t + demand P0 t
  have hd_eq : ∀ t : ℝ, demand P0 t = demand P t := fun t ↦ by rw [demand_def, demand_def]
  have hv0 : ∀ t ∈ Set.Icc (0 : ℝ) P0.T,
      deriv x t = u0 t - demand P0 t - breakability P0 (x t) := by
    intro t _
    rw [breakability_def]
    dsimp [u0, P0]
    ring
  have hopt := (model1b_global_optimality P0 hbeta hT rfl hx_cont hx0 hxT hv0).1
  have hx_cont0 : Continuous x := hx_cont.continuous
  have hx'_cont : Continuous (deriv x) := hx_cont.continuous_deriv_one
  have hd_cont : Continuous (demand P) := by
    have hfun : demand P = fun t : ℝ ↦ P.d1 + P.d2 * t + P.d3 * t ^ 2 := funext (demand_def P)
    rw [hfun]
    fun_prop
  have hu0_cont : Continuous u0 := by
    have hfun : u0 = fun t : ℝ ↦ deriv x t + demand P t := funext fun t ↦ by
      dsimp [u0]
      rw [hd_eq t]
    rw [hfun]
    exact hx'_cont.add hd_cont
  have hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) P.T, u t = u0 t + P.b1 * x t := by
    intro t ht
    obtain ⟨hbal, _, _⟩ := hbal_all t ht
    rw [breakability_def] at hbal
    dsimp [u0]
    rw [hd_eq t]
    linarith
  have hxd_ftc : ∫ t in (0 : ℝ)..P.T, 2 * P.b1 * x t * deriv x t = 0 := by
    have hftc : ∫ t in (0 : ℝ)..P.T, 2 * P.b1 * x t * deriv x t =
        P.b1 * (x P.T) ^ 2 - P.b1 * (x 0) ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ P.b1 * (x t) ^ 2) (fun t _ ↦ ?_)
        (((continuous_const.mul hx_cont0).mul hx'_cont).intervalIntegrable 0 P.T)
      refine (((hx_cont.differentiable one_ne_zero t).hasDerivAt.pow 2).const_mul
        P.b1).congr_deriv ?_
      ring
    rw [hxT, hx0] at hftc
    linarith
  have hdiff_eq :
      profitFunctional P0 x u0 - profitFunctional P x u =
        (P.c10 + P.s2 / P.T) * P.b1 * (∫ t in (0 : ℝ)..P.T, x t) +
          2 * P.beta10 * P.b1 * (∫ t in (0 : ℝ)..P.T, x t * demand P t) +
          P.beta10 * P.b1 ^ 2 * (∫ t in (0 : ℝ)..P.T, (x t) ^ 2) := by
    let u1 : ℝ → ℝ := fun t ↦ u0 t + P.b1 * x t
    have hcongr_u : profitFunctional P x u =
        ∫ t in (0 : ℝ)..P.T, profitIntegrand P t (x t) (u1 t) := by
      rw [profitFunctional_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht
      dsimp [u1]
      rw [hu_eq t ht]
    have hu1_cont : Continuous u1 := hu0_cont.add (continuous_const.mul hx_cont0)
    have hcont0 := continuous_profitIntegrand P0 hx_cont0 hu0_cont
    have hcont1 := continuous_profitIntegrand P hx_cont0 hu1_cont
    rw [profitFunctional_def, hcongr_u,
      ← intervalIntegral.integral_sub (hcont0.intervalIntegrable 0 P0.T)
        (hcont1.intervalIntegrable 0 P.T)]
    have hpt : ∀ t : ℝ,
        profitIntegrand P0 t (x t) (u0 t) - profitIntegrand P t (x t) (u1 t) =
          ((P.c10 + P.s2 / P.T) * P.b1 * x t +
            2 * P.beta10 * P.b1 * (x t * demand P t) +
            P.beta10 * P.b1 ^ 2 * (x t) ^ 2) +
            P.beta10 * (2 * P.b1 * x t * deriv x t) := by
      intro t
      dsimp [u1, u0]
      rw [profitIntegrand_def, profitIntegrand_def, totalProdCostRate_def,
        totalProdCostRate_def, setupCostRate_def, setupCostRate_def,
        holdingCost_def, holdingCost_def, devCost_def, devCost_def, hd_eq t]
      ring
    have hcongr2 :
        (∫ t in (0 : ℝ)..P.T,
          (profitIntegrand P0 t (x t) (u0 t) - profitIntegrand P t (x t) (u1 t))) =
        ∫ t in (0 : ℝ)..P.T,
          (((P.c10 + P.s2 / P.T) * P.b1 * x t +
            2 * P.beta10 * P.b1 * (x t * demand P t) +
            P.beta10 * P.b1 ^ 2 * (x t) ^ 2) +
            P.beta10 * (2 * P.b1 * x t * deriv x t)) :=
      intervalIntegral.integral_congr fun t _ ↦ hpt t
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (P.c10 + P.s2 / P.T) * P.b1 * x t)
        MeasureTheory.volume 0 P.T :=
      (continuous_const.mul hx_cont0).intervalIntegrable 0 P.T
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ 2 * P.beta10 * P.b1 * (x t * demand P t))
        MeasureTheory.volume 0 P.T :=
      (continuous_const.mul (hx_cont0.mul hd_cont)).intervalIntegrable 0 P.T
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ P.beta10 * P.b1 ^ 2 * (x t) ^ 2)
        MeasureTheory.volume 0 P.T :=
      (continuous_const.mul (hx_cont0.pow 2)).intervalIntegrable 0 P.T
    have hi4 : IntervalIntegrable (fun t : ℝ ↦ P.beta10 * (2 * P.b1 * x t * deriv x t))
        MeasureTheory.volume 0 P.T :=
      (continuous_const.mul ((continuous_const.mul hx_cont0).mul hx'_cont)).intervalIntegrable 0 P.T
    change (∫ t in (0 : ℝ)..P.T,
      (profitIntegrand P0 t (x t) (u0 t) - profitIntegrand P t (x t) (u1 t))) = _
    rw [hcongr2,
      intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      hxd_ftc, mul_zero, add_zero]
  have hint_x : 0 ≤ ∫ t in (0 : ℝ)..P.T, x t :=
    intervalIntegral.integral_nonneg hT fun t ht ↦ (hbal_all t ht).2.1
  have hint_xd : 0 ≤ ∫ t in (0 : ℝ)..P.T, x t * demand P t :=
    intervalIntegral.integral_nonneg hT fun t ht ↦ mul_nonneg (hbal_all t ht).2.1 (hd t ht)
  have hint_x2 : 0 ≤ ∫ t in (0 : ℝ)..P.T, (x t) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hT fun _ ↦ sq_nonneg _
  have ht1 : 0 ≤ (P.c10 + P.s2 / P.T) * P.b1 * (∫ t in (0 : ℝ)..P.T, x t) :=
    mul_nonneg (mul_nonneg hc hb1.le) hint_x
  have ht2 : 0 ≤ 2 * P.beta10 * P.b1 * (∫ t in (0 : ℝ)..P.T, x t * demand P t) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hbeta.le) hb1.le) hint_xd
  have ht3 : 0 ≤ P.beta10 * P.b1 ^ 2 * (∫ t in (0 : ℝ)..P.T, (x t) ^ 2) :=
    mul_nonneg (mul_nonneg hbeta.le (sq_nonneg P.b1)) hint_x2
  refine ⟨by linarith, ?_⟩
  rintro ⟨hx_pos, hc_pos⟩
  have ht1_pos : 0 < (P.c10 + P.s2 / P.T) * P.b1 * (∫ t in (0 : ℝ)..P.T, x t) :=
    mul_pos (mul_pos hc_pos hb1) hx_pos
  linarith

end Papers.arxiv_2006_01740
