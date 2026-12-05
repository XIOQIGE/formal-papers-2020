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
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Model-1a Closed-Form Solution and Global Optimality (`arXiv:2006.01740v1`, Section 2.4.1)

Formalization of Section 2.4.1 (`Model-1a`: linear time-varying holding cost `n = 1` and linear
stock-dependent breakability `\gamma = 1` with `b_1 \ne 0`, `\beta_{10} \ne 0`, `T \ne 0`) from
Roul, Maity, Kar, and Maiti (`arXiv:2006.01740v1`).

## Main declarations

- `a11`, `a22`, `a33`, `f1a`: reduced Euler–Lagrange forcing polynomial (Equations (18)–(19) and
  prose after Equation (18)).
- `r0_1a`, `rT_1a`, `A1_1a`, `B1_1a`, `x1a`: boundary constants and closed-form optimal stock
  trajectory `x^*(t)` (Equation (20) and following prose).
- `C11`, `M1_1a`, `M2_1a`, `M3_1a`, `u1a`: closed-form optimal production rate `u^*(t)`
  (Equations (22) and (24)).
- `model1a_euler_lagrange_iff`, `model1a_x1a_satisfies_ode`, `model1a_x1a_zero`,
  `model1a_x1a_T`, `model1a_ode_unique`: Euler–Lagrange equivalence, satisfaction of the
  second-order linear ODE with zero endpoint conditions, and uniqueness on `[0, T]`.
- `model1a_u1a_eq_deriv`, `model1a_global_optimality`: state-control consistency and global
  variational optimality of `(x1a P, u1a P)` for `\beta_{10} > 0`.
- `closedFormProfit1a`, `model1a_profit_closed_form`: exact closed-form optimal profit integral
  (repaired Equations (23)–(24)).

## Source correspondence

- Section 2.4.1 (`Model-1a`, Equations (14)–(24)) in `PAPER_05_300617.tex` (`arXiv:2006.01740v1`).

## Formalization notes

- Equation (24) in the source paper has an extraneous `\exp(b_1 T)` factor in `M_3` (written
  `M_3 = -2 A_1 b_1 e^{b_1 T}` instead of `M_3 = -2 A_1 b_1`), and Equation (23) writes
  `M_2^2 T^2 / 2` and `-2 M_2 M_3 (...) - 2 M_1 M_3 (...)` instead of `+ M_2^2 T^3 / 3 +
  2 M_2 M_3 (...) + 2 M_1 M_3 (...)`. `M3_1a` and `closedFormProfit1a` record the exact algebraic
  evaluation of the profit integral; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2006_01740

/-! ### 1. Coefficients and Closed-Form Optimal Trajectory & Control (Equations (18)–(24)) -/

/-- Constant coefficient `a_{11}` in the Model-1a Euler–Lagrange forcing polynomial
(prose after Equation (18)). -/
def a11 (P : ProductionInventoryProblem) : ℝ :=
  P.a + P.b1 * P.c10 + P.b1 * (P.s2 / P.T) + 2 * P.beta10 * P.b1 * P.d1 - 2 * P.beta10 * P.d2

theorem a11_def (P : ProductionInventoryProblem) :
    a11 P =
      P.a + P.b1 * P.c10 + P.b1 * (P.s2 / P.T) + 2 * P.beta10 * P.b1 * P.d1 -
        2 * P.beta10 * P.d2 :=
  rfl

/-- Linear coefficient `a_{22}` in the Model-1a Euler–Lagrange forcing polynomial
(prose after Equation (18)). -/
def a22 (P : ProductionInventoryProblem) : ℝ :=
  P.b - 4 * P.beta10 * P.d3 + 2 * P.beta10 * P.b1 * P.d2

theorem a22_def (P : ProductionInventoryProblem) :
    a22 P = P.b - 4 * P.beta10 * P.d3 + 2 * P.beta10 * P.b1 * P.d2 :=
  rfl

/-- Quadratic coefficient `a_{33}` in the Model-1a Euler–Lagrange forcing polynomial
(prose after Equation (18)). -/
def a33 (P : ProductionInventoryProblem) : ℝ :=
  2 * P.beta10 * P.b1 * P.d3

theorem a33_def (P : ProductionInventoryProblem) :
    a33 P = 2 * P.beta10 * P.b1 * P.d3 :=
  rfl

/-- Quadratic right-hand side `f(t) = (a_{11} + a_{22} t + a_{33} t^2) / (2 \beta_{10})` of the
Model-1a Euler–Lagrange ODE (Equations (18)–(19)). -/
def f1a (P : ProductionInventoryProblem) (t : ℝ) : ℝ :=
  (a11 P + a22 P * t + a33 P * t ^ 2) / (2 * P.beta10)

theorem f1a_def (P : ProductionInventoryProblem) (t : ℝ) :
    f1a P t = (a11 P + a22 P * t + a33 P * t ^ 2) / (2 * P.beta10) :=
  rfl

/-- Initial particular-integral offset `r_0 = f(0) / b_1^2 + a_{33} / (b_1^4 \beta_{10})`
(prose after Equation (20)). -/
def r0_1a (P : ProductionInventoryProblem) : ℝ :=
  f1a P 0 / P.b1 ^ 2 + a33 P / (P.b1 ^ 4 * P.beta10)

theorem r0_1a_def (P : ProductionInventoryProblem) :
    r0_1a P = f1a P 0 / P.b1 ^ 2 + a33 P / (P.b1 ^ 4 * P.beta10) :=
  rfl

/-- Terminal particular-integral offset `r_T = f(T) / b_1^2 + a_{33} / (b_1^4 \beta_{10})`
(prose after Equation (20)). -/
def rT_1a (P : ProductionInventoryProblem) : ℝ :=
  f1a P P.T / P.b1 ^ 2 + a33 P / (P.b1 ^ 4 * P.beta10)

theorem rT_1a_def (P : ProductionInventoryProblem) :
    rT_1a P = f1a P P.T / P.b1 ^ 2 + a33 P / (P.b1 ^ 4 * P.beta10) :=
  rfl

/-- Integration constant `A_1` determined by `x(0) = 0` and `x(T) = 0`
(prose after Equation (20)). -/
def A1_1a (P : ProductionInventoryProblem) : ℝ :=
  (rT_1a P - r0_1a P * Real.exp (-P.b1 * P.T)) /
    (Real.exp (P.b1 * P.T) - Real.exp (-P.b1 * P.T))

theorem A1_1a_def (P : ProductionInventoryProblem) :
    A1_1a P =
      (rT_1a P - r0_1a P * Real.exp (-P.b1 * P.T)) /
        (Real.exp (P.b1 * P.T) - Real.exp (-P.b1 * P.T)) :=
  rfl

/-- Integration constant `B_1 = r_0 - A_1` determined by `x(0) = 0`
(prose after Equation (20)). -/
def B1_1a (P : ProductionInventoryProblem) : ℝ :=
  r0_1a P - A1_1a P

theorem B1_1a_def (P : ProductionInventoryProblem) :
    B1_1a P = r0_1a P - A1_1a P :=
  rfl

/-- Closed-form extremal inventory trajectory `x(t)` for Model-1a (Equation (20)). -/
def x1a (P : ProductionInventoryProblem) (t : ℝ) : ℝ :=
  A1_1a P * Real.exp (P.b1 * t) + B1_1a P * Real.exp (-P.b1 * t) -
    f1a P t / P.b1 ^ 2 - a33 P / (P.b1 ^ 4 * P.beta10)

theorem x1a_def (P : ProductionInventoryProblem) (t : ℝ) :
    x1a P t =
      A1_1a P * Real.exp (P.b1 * t) + B1_1a P * Real.exp (-P.b1 * t) -
        f1a P t / P.b1 ^ 2 - a33 P / (P.b1 ^ 4 * P.beta10) :=
  rfl

/-- Effective marginal raw-material and set-up cost `C_{11} = c_{10} + s_2 / T` (Equation (24)). -/
def C11 (P : ProductionInventoryProblem) : ℝ :=
  P.c10 + P.s2 / P.T

theorem C11_def (P : ProductionInventoryProblem) :
    C11 P = P.c10 + P.s2 / P.T :=
  rfl

/-- Constant control-rate coefficient `M_1` in Equation (24). -/
def M1_1a (P : ProductionInventoryProblem) : ℝ :=
  a22 P / (2 * P.b1 ^ 2 * P.beta10) + a11 P / (2 * P.b1 * P.beta10) +
    a33 P / (P.b1 ^ 3 * P.beta10) - P.d1

theorem M1_1a_def (P : ProductionInventoryProblem) :
    M1_1a P =
      a22 P / (2 * P.b1 ^ 2 * P.beta10) + a11 P / (2 * P.b1 * P.beta10) +
        a33 P / (P.b1 ^ 3 * P.beta10) - P.d1 :=
  rfl

/-- Linear control-rate coefficient `M_2` in Equation (24). -/
def M2_1a (P : ProductionInventoryProblem) : ℝ :=
  a33 P / (P.b1 ^ 2 * P.beta10) + a22 P / (2 * P.b1 * P.beta10) - P.d2

theorem M2_1a_def (P : ProductionInventoryProblem) :
    M2_1a P = a33 P / (P.b1 ^ 2 * P.beta10) + a22 P / (2 * P.b1 * P.beta10) - P.d2 :=
  rfl

/-- Exponential control-rate coefficient `M_3 = -2 A_1 b_1` (repaired from Equation (24)). -/
def M3_1a (P : ProductionInventoryProblem) : ℝ :=
  -2 * A1_1a P * P.b1

theorem M3_1a_def (P : ProductionInventoryProblem) :
    M3_1a P = -2 * A1_1a P * P.b1 :=
  rfl

/-- Closed-form extremal production rate `u(t)` for Model-1a (Equation (22)). -/
def u1a (P : ProductionInventoryProblem) (t : ℝ) : ℝ :=
  2 * A1_1a P * P.b1 * Real.exp (P.b1 * t) - M1_1a P - M2_1a P * t

theorem u1a_def (P : ProductionInventoryProblem) (t : ℝ) :
    u1a P t = 2 * A1_1a P * P.b1 * Real.exp (P.b1 * t) - M1_1a P - M2_1a P * t :=
  rfl

/-! ### 2. Euler–Lagrange ODE and Boundary-Value Solution (Equations (16)–(20)) -/

/-- Partial derivative `\partial L / \partial x` of `reducedLagrangian P` (Equation (16)). -/
def reducedLagrangianPartialX (P : ProductionInventoryProblem) (t x v : ℝ) : ℝ :=
  -holdingCost P t - (P.c10 + P.s2 / P.T) * P.b1 -
    2 * P.beta10 * (v + demand P t + breakability P x) * P.b1

theorem reducedLagrangianPartialX_def (P : ProductionInventoryProblem) (t x v : ℝ) :
    reducedLagrangianPartialX P t x v =
      -holdingCost P t - (P.c10 + P.s2 / P.T) * P.b1 -
        2 * P.beta10 * (v + demand P t + breakability P x) * P.b1 :=
  rfl

/-- Partial derivative `\partial L / \partial \dot{x}` of `reducedLagrangian P` (Equation (16)). -/
def reducedLagrangianPartialV (P : ProductionInventoryProblem) (t x v : ℝ) : ℝ :=
  -(P.c10 + P.s2 / P.T) - 2 * P.beta10 * (v + demand P t + breakability P x)

theorem reducedLagrangianPartialV_def (P : ProductionInventoryProblem) (t x v : ℝ) :
    reducedLagrangianPartialV P t x v =
      -(P.c10 + P.s2 / P.T) - 2 * P.beta10 * (v + demand P t + breakability P x) :=
  rfl

private lemma hasDerivAt_quad (c0 c1 c2 t : ℝ) :
    HasDerivAt (fun s ↦ c0 + c1 * s + c2 * s ^ 2) (c1 + 2 * c2 * t) t := by
  have h1 : HasDerivAt (fun s ↦ c0 + c1 * s) (0 + c1 * 1) t :=
    (hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)
  have h2 : HasDerivAt (fun s ↦ c2 * s ^ 2) (c2 * (↑2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul c2
  exact (h1.add h2).congr_deriv (by norm_num; ring)

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h := (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)
  exact h.congr_deriv (by ring)

/-- Derivative of `reducedLagrangian P t · v` with respect to the state variable `x`. -/
theorem hasDerivAt_reducedLagrangian_x (P : ProductionInventoryProblem) (t x v : ℝ) :
    HasDerivAt (fun s ↦ reducedLagrangian P t s v) (reducedLagrangianPartialX P t x v) x := by
  have hL : (fun s ↦ reducedLagrangian P t s v) = fun s ↦
      P.p * demand P t - holdingCost P t * s -
        (P.c10 + P.s2 / P.T) * (v + demand P t + P.b1 * s) -
        P.beta10 * (v + demand P t + P.b1 * s) ^ 2 - (devCost P + P.s1 / P.T) := by
    ext s
    rw [reducedLagrangian_def, breakability_def]
  rw [hL, reducedLagrangianPartialX_def, breakability_def]
  have hlin : HasDerivAt (fun s ↦ v + demand P t + P.b1 * s) (0 + P.b1 * 1) x :=
    (hasDerivAt_const x (v + demand P t)).add ((hasDerivAt_id x).const_mul P.b1)
  have hsq : HasDerivAt (fun s ↦ P.beta10 * (v + demand P t + P.b1 * s) ^ 2)
      (P.beta10 * (↑2 * (v + demand P t + P.b1 * x) ^ (2 - 1) * (0 + P.b1 * 1))) x :=
    (hlin.pow 2).const_mul P.beta10
  have hall := ((((hasDerivAt_const x (P.p * demand P t)).sub
    ((hasDerivAt_id x).const_mul (holdingCost P t))).sub
    (hlin.const_mul (P.c10 + P.s2 / P.T))).sub hsq).sub
    (hasDerivAt_const x (devCost P + P.s1 / P.T))
  exact hall.congr_deriv (by norm_num; ring)

/-- Derivative of `reducedLagrangian P t x ·` with respect to the velocity variable `\dot{x}`. -/
theorem hasDerivAt_reducedLagrangian_v (P : ProductionInventoryProblem) (t x v : ℝ) :
    HasDerivAt (fun w ↦ reducedLagrangian P t x w) (reducedLagrangianPartialV P t x v) v := by
  have hL : (fun w ↦ reducedLagrangian P t x w) = fun w ↦
      P.p * demand P t - holdingCost P t * x -
        (P.c10 + P.s2 / P.T) * (w + demand P t + breakability P x) -
        P.beta10 * (w + demand P t + breakability P x) ^ 2 - (devCost P + P.s1 / P.T) := by
    ext w
    rw [reducedLagrangian_def]
  rw [hL, reducedLagrangianPartialV_def]
  have hlin : HasDerivAt (fun w ↦ w + demand P t + breakability P x) (1 + 0 + 0) v :=
    ((hasDerivAt_id' v).add (hasDerivAt_const v (demand P t))).add
      (hasDerivAt_const v (breakability P x))
  have hsq : HasDerivAt (fun w ↦ P.beta10 * (w + demand P t + breakability P x) ^ 2)
      (P.beta10 * (↑2 * (v + demand P t + breakability P x) ^ (2 - 1) * (1 + 0 + 0))) v :=
    (hlin.pow 2).const_mul P.beta10
  have hall := ((((hasDerivAt_const v (P.p * demand P t)).sub
    (hasDerivAt_const v (holdingCost P t * x))).sub
    (hlin.const_mul (P.c10 + P.s2 / P.T))).sub hsq).sub
    (hasDerivAt_const v (devCost P + P.s1 / P.T))
  exact hall.congr_deriv (by norm_num; ring)

/-- For `\beta_{10} \ne 0` and `x \in C^2`, the Euler–Lagrange equation for `reducedLagrangian P`
is equivalent to `x''(t) - b_1^2 x(t) = f_{1a}(t)` (Equations (16)–(19)). -/
theorem model1a_euler_lagrange_iff (P : ProductionInventoryProblem) (hbeta : P.beta10 ≠ 0)
    {x : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (t : ℝ) :
    reducedLagrangianPartialX P t (x t) (deriv x t) -
      deriv (fun s ↦ reducedLagrangianPartialV P s (x s) (deriv x s)) t = 0 ↔
      deriv (deriv x) t - P.b1 ^ 2 * x t = f1a P t := by
  have hx1 : HasDerivAt x (deriv x t) t :=
    (hx.differentiable (by norm_num) t).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    (hx.differentiable_deriv_two t).hasDerivAt
  have hd : HasDerivAt (demand P) (P.d2 + 2 * P.d3 * t) t := by
    have heq : demand P = fun s ↦ P.d1 + P.d2 * s + P.d3 * s ^ 2 := funext (demand_def P)
    rw [heq]
    exact hasDerivAt_quad P.d1 P.d2 P.d3 t
  have hpv : (fun s ↦ reducedLagrangianPartialV P s (x s) (deriv x s)) = fun s ↦
      -(P.c10 + P.s2 / P.T) - 2 * P.beta10 * (deriv x s + demand P s + P.b1 * x s) := by
    ext s
    rw [reducedLagrangianPartialV_def, breakability_def]
  have hdv : HasDerivAt (fun s ↦ reducedLagrangianPartialV P s (x s) (deriv x s))
      (-2 * P.beta10 * (deriv (deriv x) t + (P.d2 + 2 * P.d3 * t) + P.b1 * deriv x t)) t := by
    rw [hpv]
    have hsum := (hx2.add hd).add (hx1.const_mul P.b1)
    have hall := (hasDerivAt_const t (-(P.c10 + P.s2 / P.T))).sub (hsum.const_mul (2 * P.beta10))
    exact hall.congr_deriv (by ring)
  rw [hdv.deriv, reducedLagrangianPartialX_def, holdingCost_def, demand_def, breakability_def,
    f1a_def]
  constructor
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hbeta)
    have h1 : 2 * P.beta10 * ((a11 P + a22 P * t + a33 P * t ^ 2) / (2 * P.beta10)) =
        a11 P + a22 P * t + a33 P * t ^ 2 := by
      field_simp [hbeta]
    rw [mul_sub, h1, a11_def, a22_def, a33_def]
    linarith
  · intro h
    have h2 : 2 * P.beta10 * (deriv (deriv x) t - P.b1 ^ 2 * x t) =
        a11 P + a22 P * t + a33 P * t ^ 2 := by
      rw [h]
      field_simp [hbeta]
    rw [a11_def, a22_def, a33_def] at h2
    linarith

/-- First derivative of the closed-form trajectory `x1a P` on `ℝ`. -/
theorem hasDerivAt_x1a (P : ProductionInventoryProblem) (t : ℝ) :
    HasDerivAt (x1a P)
      (A1_1a P * P.b1 * Real.exp (P.b1 * t) - B1_1a P * P.b1 * Real.exp (-P.b1 * t) -
        (a22 P + 2 * a33 P * t) / (2 * P.b1 ^ 2 * P.beta10)) t := by
  have hx : x1a P = fun s ↦
      A1_1a P * Real.exp (P.b1 * s) + B1_1a P * Real.exp (-P.b1 * s) -
        (a11 P + a22 P * s + a33 P * s ^ 2) / (2 * P.b1 ^ 2 * P.beta10) -
        a33 P / (P.b1 ^ 4 * P.beta10) := by
    ext s
    rw [x1a_def, f1a_def]
    ring
  rw [hx]
  have he1 := (hasDerivAt_exp_mul P.b1 t).const_mul (A1_1a P)
  have he2 := (hasDerivAt_exp_mul (-P.b1) t).const_mul (B1_1a P)
  have hq := (hasDerivAt_quad (a11 P) (a22 P) (a33 P) t).div_const (2 * P.b1 ^ 2 * P.beta10)
  have hall := ((he1.add he2).sub hq).sub (hasDerivAt_const t (a33 P / (P.b1 ^ 4 * P.beta10)))
  exact hall.congr_deriv (by ring)

private lemma deriv_x1a_eq (P : ProductionInventoryProblem) :
    deriv (x1a P) = fun t ↦
      A1_1a P * P.b1 * Real.exp (P.b1 * t) - B1_1a P * P.b1 * Real.exp (-P.b1 * t) -
        (a22 P + 2 * a33 P * t) / (2 * P.b1 ^ 2 * P.beta10) :=
  funext fun t ↦ (hasDerivAt_x1a P t).deriv

/-- Second derivative of the closed-form trajectory `x1a P` on `ℝ`. -/
theorem hasDerivAt_deriv_x1a (P : ProductionInventoryProblem) (t : ℝ) :
    HasDerivAt (deriv (x1a P))
      (A1_1a P * P.b1 ^ 2 * Real.exp (P.b1 * t) + B1_1a P * P.b1 ^ 2 * Real.exp (-P.b1 * t) -
        a33 P / (P.b1 ^ 2 * P.beta10)) t := by
  rw [deriv_x1a_eq]
  have he1 := (hasDerivAt_exp_mul P.b1 t).const_mul (A1_1a P * P.b1)
  have he2 := (hasDerivAt_exp_mul (-P.b1) t).const_mul (B1_1a P * P.b1)
  have hlin : HasDerivAt (fun s ↦ (a22 P + 2 * a33 P * s) / (2 * P.b1 ^ 2 * P.beta10))
      ((0 + 2 * a33 P * 1) / (2 * P.b1 ^ 2 * P.beta10)) t :=
    ((hasDerivAt_const t (a22 P)).add ((hasDerivAt_id t).const_mul (2 * a33 P))).div_const _
  refine ((he1.sub he2).sub hlin).congr_deriv ?_
  have h3 : (0 + 2 * a33 P * 1) / (2 * P.b1 ^ 2 * P.beta10) =
      a33 P / (P.b1 ^ 2 * P.beta10) := by
    have : 2 * P.b1 ^ 2 * P.beta10 = 2 * (P.b1 ^ 2 * P.beta10) := by ring
    rw [zero_add, mul_one, this, mul_div_mul_left _ _ two_ne_zero]
  rw [h3]
  ring

/-- The closed-form trajectory `x1a P` is `C^1` on `ℝ`. -/
theorem contDiff_x1a (P : ProductionInventoryProblem) : ContDiff ℝ 1 (x1a P) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_x1a P t).differentiableAt, ?_⟩
  exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_deriv_x1a P t).continuousAt

/-- `x1a P` solves the Model-1a second-order ODE `x''(t) - b_1^2 x(t) = f_{1a}(t)` for
`b_1 \ne 0` and `\beta_{10} \ne 0` (Equations (19)–(20)). -/
theorem model1a_x1a_satisfies_ode (P : ProductionInventoryProblem) (hb1 : P.b1 ≠ 0)
    (hbeta : P.beta10 ≠ 0) (t : ℝ) :
    deriv (deriv (x1a P)) t - P.b1 ^ 2 * x1a P t = f1a P t := by
  rw [(hasDerivAt_deriv_x1a P t).deriv, x1a_def]
  field_simp [hb1, hbeta]
  ring

/-- Initial boundary condition `x_{1a}(0) = 0` (Equation (20)). -/
theorem model1a_x1a_zero (P : ProductionInventoryProblem) : x1a P 0 = 0 := by
  rw [x1a_def, B1_1a_def, r0_1a_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- Terminal boundary condition `x_{1a}(T) = 0` for `b_1 \ne 0` and `T \ne 0` (Equation (20)). -/
theorem model1a_x1a_T (P : ProductionInventoryProblem) (hb1 : P.b1 ≠ 0) (hT : P.T ≠ 0) :
    x1a P P.T = 0 := by
  have hne : Real.exp (P.b1 * P.T) - Real.exp (-P.b1 * P.T) ≠ 0 := by
    intro h
    have heq : P.b1 * P.T = -P.b1 * P.T := Real.exp_injective (sub_eq_zero.mp h)
    have h2 : 2 * P.b1 * P.T = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero two_ne_zero hb1) hT h2
  have hA : A1_1a P * (Real.exp (P.b1 * P.T) - Real.exp (-P.b1 * P.T)) =
      rT_1a P - r0_1a P * Real.exp (-P.b1 * P.T) :=
    div_mul_cancel₀ _ hne
  rw [x1a_def, B1_1a_def]
  rw [rT_1a_def] at hA
  linear_combination hA

/-- Uniqueness of the `C^2` boundary-value solution to `y'' - b_1^2 y = f_{1a}` with
`y(0) = y(T) = 0` on `[0, T]` for `0 \le T`, `b_1 \ne 0`, and `\beta_{10} \ne 0`. -/
theorem model1a_ode_unique (P : ProductionInventoryProblem) (hT0 : 0 ≤ P.T) (hb1 : P.b1 ≠ 0)
    (hbeta : P.beta10 ≠ 0) {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hy0 : y 0 = 0) (hyT : y P.T = 0)
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) P.T, deriv (deriv y) t - P.b1 ^ 2 * y t = f1a P t) :
    ∀ t ∈ Set.Icc (0 : ℝ) P.T, y t = x1a P t := by
  rcases eq_or_lt_of_le hT0 with hT0' | hTpos
  · intro t ht
    rw [← hT0', Set.Icc_self, Set.mem_singleton_iff] at ht
    subst ht
    rw [hy0, model1a_x1a_zero]
  · set w : ℝ → ℝ := fun t ↦ y t - x1a P t
    have hw_cont : Continuous w := (hy.continuous).sub (contDiff_x1a P).continuous
    have hdw_cont : Continuous (deriv w) := by
      have h1 : deriv w = fun t ↦ deriv y t - deriv (x1a P) t :=
        funext fun t ↦ deriv_sub ((hy.differentiable (by norm_num)).differentiableAt)
          ((contDiff_x1a P).differentiable one_ne_zero |>.differentiableAt)
      rw [h1]
      exact (hy.continuous_deriv (by norm_num)).sub (contDiff_x1a P).continuous_deriv_one
    have hw_deriv : ∀ t, HasDerivAt w (deriv w t) t := fun t ↦
      (((hy.differentiable (by norm_num)).differentiableAt).sub
        ((contDiff_x1a P).differentiable one_ne_zero |>.differentiableAt)).hasDerivAt
    have hdw_deriv : ∀ t, HasDerivAt (deriv w) (deriv (deriv y) t - deriv (deriv (x1a P)) t) t := by
      intro t
      have h1 : deriv w = fun s ↦ deriv y s - deriv (x1a P) s :=
        funext fun s ↦ deriv_sub ((hy.differentiable (by norm_num)).differentiableAt)
          ((contDiff_x1a P).differentiable one_ne_zero |>.differentiableAt)
      have hx2 : HasDerivAt (deriv (x1a P)) (deriv (deriv (x1a P)) t) t := by
        rw [(hasDerivAt_deriv_x1a P t).deriv]
        exact hasDerivAt_deriv_x1a P t
      rw [h1]
      exact ((hy.differentiable_deriv_two t).hasDerivAt).sub hx2
    have hftc : ∫ t in (0 : ℝ)..P.T, (deriv w t ^ 2 + P.b1 ^ 2 * w t ^ 2) =
        w P.T * deriv w P.T - w 0 * deriv w 0 := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := P.T)
        (f := fun t ↦ w t * deriv w t)
        (f' := fun t ↦ deriv w t ^ 2 + P.b1 ^ 2 * w t ^ 2)
        (fun t ht ↦ ?_)
        (((hdw_cont.pow 2).add ((hw_cont.pow 2).const_mul (P.b1 ^ 2))).intervalIntegrable _ _)
      · exact hsub
      · rw [Set.uIcc_of_le hT0] at ht
        have hprod := (hw_deriv t).mul (hdw_deriv t)
        have hode_t : deriv (deriv y) t - deriv (deriv (x1a P)) t = P.b1 ^ 2 * w t := by
          have := hode t ht
          have := model1a_x1a_satisfies_ode P hb1 hbeta t
          dsimp [w]
          linarith
        refine hprod.congr_deriv ?_
        rw [hode_t]
        ring
    have hw0 : w 0 = 0 := by simp [w, hy0, model1a_x1a_zero]
    have hwT : w P.T = 0 := by simp [w, hyT, model1a_x1a_T P hb1 hTpos.ne']
    rw [hwT, hw0, zero_mul, zero_mul, sub_zero] at hftc
    have hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc 0 P.T),
        deriv w t ^ 2 + P.b1 ^ 2 * w t ^ 2 = 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT0
        (Filter.Eventually.of_forall fun t ↦
          add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (((hdw_cont.pow 2).add ((hw_cont.pow 2).const_mul (P.b1 ^ 2))).intervalIntegrable _ _)).mp
        hftc
    have hae_icc : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 P.T),
        deriv w t ^ 2 + P.b1 ^ 2 * w t ^ 2 = 0 :=
      MeasureTheory.ae_restrict_of_ae_eq_of_ae_restrict MeasureTheory.Ioc_ae_eq_Icc hae
    have heq_on := MeasureTheory.Measure.eqOn_of_ae_eq hae_icc
      (((hdw_cont.pow 2).add ((hw_cont.pow 2).const_mul (P.b1 ^ 2))).continuousOn)
      continuousOn_const (by rw [interior_Icc, closure_Ioo hTpos.ne])
    intro t ht
    have h0 : deriv w t ^ 2 + P.b1 ^ 2 * w t ^ 2 = 0 := heq_on ht
    have hb2_pos : 0 < P.b1 ^ 2 := sq_pos_of_ne_zero hb1
    have hw_sq : w t ^ 2 = 0 := by nlinarith [sq_nonneg (deriv w t), sq_nonneg (w t)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)

/-! ### 3. Closed-Form Optimal Control & Global Variational Optimality (Equation (22)) -/

/-- State-control consistency `\dot{x}_{1a}(t) + d(t) + b_1 x_{1a}(t) = u_{1a}(t)` for
`b_1 \ne 0` and `\beta_{10} \ne 0` (Equation (22)). -/
theorem model1a_u1a_eq_deriv (P : ProductionInventoryProblem) (hb1 : P.b1 ≠ 0)
    (hbeta : P.beta10 ≠ 0) (t : ℝ) :
    deriv (x1a P) t + demand P t + breakability P (x1a P t) = u1a P t := by
  rw [(hasDerivAt_x1a P t).deriv, demand_def, breakability_def, x1a_def, f1a_def, u1a_def,
    M1_1a_def, M2_1a_def, a33_def]
  field_simp [hb1, hbeta]
  ring

private lemma hasDerivAt_u1a (P : ProductionInventoryProblem) (t : ℝ) :
    HasDerivAt (u1a P) (2 * A1_1a P * P.b1 ^ 2 * Real.exp (P.b1 * t) - M2_1a P) t := by
  have hu : u1a P = fun s ↦ 2 * A1_1a P * P.b1 * Real.exp (P.b1 * s) - M1_1a P - M2_1a P * s :=
    funext (u1a_def P)
  rw [hu]
  have he := (hasDerivAt_exp_mul P.b1 t).const_mul (2 * A1_1a P * P.b1)
  have hall := (he.sub (hasDerivAt_const t (M1_1a P))).sub ((hasDerivAt_id t).const_mul (M2_1a P))
  exact hall.congr_deriv (by ring)

private lemma model1a_u1a_euler_identity (P : ProductionInventoryProblem) (hb1 : P.b1 ≠ 0)
    (hbeta : P.beta10 ≠ 0) (t : ℝ) :
    (P.a + P.b * t) + C11 P * P.b1 + 2 * P.beta10 * P.b1 * u1a P t -
      2 * P.beta10 * deriv (u1a P) t = 0 := by
  rw [(hasDerivAt_u1a P t).deriv, u1a_def, M1_1a_def, M2_1a_def, C11_def, a11_def, a22_def, a33_def]
  field_simp [hb1, hbeta]
  ring

/-- Global variational optimality of `(x1a P, u1a P)` among all `C^1` state-control pairs `(y, v)`
satisfying the state equation and fixed boundary conditions `y(0) = y(T) = 0` when
`\beta_{10} > 0`, `0 \le T`, and `b_1 \ne 0`. Equality holds iff `y = x_{1a}` on `[0, T]`. -/
theorem model1a_global_optimality (P : ProductionInventoryProblem) (hbeta : 0 < P.beta10)
    (hT0 : 0 ≤ P.T) (hb1 : P.b1 ≠ 0) {y v : ℝ → ℝ} (hy : ContDiff ℝ 1 y)
    (hy0 : y 0 = 0) (hyT : y P.T = 0)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) P.T, deriv y t = v t - demand P t - breakability P (y t)) :
    profitFunctional P y v ≤ profitFunctional P (x1a P) (u1a P) ∧
      (profitFunctional P y v = profitFunctional P (x1a P) (u1a P) ↔
        ∀ t ∈ Set.Icc (0 : ℝ) P.T, y t = x1a P t) := by
  set η : ℝ → ℝ := fun t ↦ y t - x1a P t
  set v0 : ℝ → ℝ := fun t ↦ deriv y t + demand P t + breakability P (y t)
  have hη_cont : Continuous η := hy.continuous.sub (contDiff_x1a P).continuous
  have hdη_cont : Continuous (deriv η) := by
    have h1 : deriv η = fun t ↦ deriv y t - deriv (x1a P) t :=
      funext fun t ↦ deriv_sub (hy.differentiable one_ne_zero |>.differentiableAt)
        ((contDiff_x1a P).differentiable one_ne_zero |>.differentiableAt)
    rw [h1]
    exact hy.continuous_deriv_one.sub (contDiff_x1a P).continuous_deriv_one
  have hd_cont : Continuous (demand P) := by
    have heq : demand P = fun t ↦ P.d1 + P.d2 * t + P.d3 * t ^ 2 := funext (demand_def P)
    rw [heq]
    fun_prop
  have hv0_cont : Continuous v0 :=
    (hy.continuous_deriv_one.add hd_cont).add (hy.continuous.const_mul P.b1)
  have hu1a_cont : Continuous (u1a P) := by
    have heq : u1a P = fun t ↦ 2 * A1_1a P * P.b1 * Real.exp (P.b1 * t) - M1_1a P - M2_1a P * t :=
      funext (u1a_def P)
    rw [heq]
    fun_prop
  have hint_cont : ∀ (z w : ℝ → ℝ), Continuous z → Continuous w →
      Continuous (fun t ↦ profitIntegrand P t (z t) (w t)) := by
    intro z w hz hw
    have heq : (fun t ↦ profitIntegrand P t (z t) (w t)) = fun t ↦
        P.p * demand P t - (P.a + P.b * t) * z t -
          (P.c10 * w t + devCost P + P.beta10 * w t ^ 2) - (P.s1 + P.s2 * w t) / P.T := by
      ext t
      rw [profitIntegrand_def, holdingCost_def, totalProdCostRate_def, setupCostRate_def]
    rw [heq]
    fun_prop
  have hcongr_v : profitFunctional P y v = profitFunctional P y v0 := by
    rw [profitFunctional_def, profitFunctional_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT0] at ht
    have hvt : v t = v0 t := by
      have := hv t ht
      dsimp [v0]
      linarith
    rw [hvt]
  have hη_deriv : ∀ t, HasDerivAt η (deriv η t) t := fun t ↦
    ((hy.differentiable one_ne_zero |>.differentiableAt).sub
      ((contDiff_x1a P).differentiable one_ne_zero |>.differentiableAt)).hasDerivAt
  have hF_deriv : ∀ t, HasDerivAt (fun s ↦ C11 P * η s + 2 * P.beta10 * η s * u1a P s)
      (C11 P * deriv η t + 2 * P.beta10 * deriv η t * u1a P t +
        2 * P.beta10 * η t * deriv (u1a P) t) t := by
    intro t
    have hu_at : HasDerivAt (u1a P) (deriv (u1a P) t) t := by
      rw [(hasDerivAt_u1a P t).deriv]
      exact hasDerivAt_u1a P t
    have h1 := (hη_deriv t).const_mul (C11 P)
    have h2 := ((hη_deriv t).const_mul (2 * P.beta10)).mul hu_at
    exact (h1.add h2).congr_deriv (by ring)
  have hF_int : IntervalIntegrable
      (fun t ↦ deriv (fun s ↦ C11 P * η s + 2 * P.beta10 * η s * u1a P s) t)
      MeasureTheory.volume 0 P.T := by
    have hcongr : (fun t ↦ deriv (fun s ↦ C11 P * η s + 2 * P.beta10 * η s * u1a P s) t) =
        fun t ↦ C11 P * deriv η t + 2 * P.beta10 * deriv η t * u1a P t +
          2 * P.beta10 * η t * deriv (u1a P) t := funext fun t ↦ (hF_deriv t).deriv
    rw [hcongr]
    have hdu1a : Continuous (deriv (u1a P)) := by
      have heq : deriv (u1a P) = fun t ↦ 2 * A1_1a P * P.b1 ^ 2 * Real.exp (P.b1 * t) - M2_1a P :=
        funext fun t ↦ (hasDerivAt_u1a P t).deriv
      rw [heq]
      fun_prop
    exact ((((hdη_cont.const_mul (C11 P)).add
      ((hdη_cont.const_mul (2 * P.beta10)).mul hu1a_cont)).add
      ((hη_cont.const_mul (2 * P.beta10)).mul hdu1a))).intervalIntegrable _ _
  have hftc : ∫ t in (0 : ℝ)..P.T,
      deriv (fun s ↦ C11 P * η s + 2 * P.beta10 * η s * u1a P s) t = 0 := by
    have hcongr : (fun t ↦ deriv (fun s ↦ C11 P * η s + 2 * P.beta10 * η s * u1a P s) t) =
        fun t ↦ C11 P * deriv η t + 2 * P.beta10 * deriv η t * u1a P t +
          2 * P.beta10 * η t * deriv (u1a P) t := funext fun t ↦ (hF_deriv t).deriv
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (by rw [← hcongr]; exact hF_int)]
    have hη0 : η 0 = 0 := by simp [η, hy0, model1a_x1a_zero]
    have hηT : η P.T = 0 := by
      rcases eq_or_lt_of_le hT0 with h0 | hpos
      · rw [← h0, hη0]
      · simp [η, hyT, model1a_x1a_T P hb1 hpos.ne']
    simp [hη0, hηT]
  have hdiff : profitFunctional P (x1a P) (u1a P) - profitFunctional P y v0 =
      P.beta10 * ∫ t in (0 : ℝ)..P.T, (deriv η t + P.b1 * η t) ^ 2 := by
    rw [profitFunctional_def, profitFunctional_def,
      ← intervalIntegral.integral_sub
        ((hint_cont _ _ (contDiff_x1a P).continuous hu1a_cont).intervalIntegrable _ _)
        ((hint_cont _ _ hy.continuous hv0_cont).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    have hpt : ∀ t, profitIntegrand P t (x1a P t) (u1a P t) - profitIntegrand P t (y t) (v0 t) =
        deriv (fun s ↦ C11 P * η s + 2 * P.beta10 * η s * u1a P s) t +
          P.beta10 * (deriv η t + P.b1 * η t) ^ 2 := by
      intro t
      have hv0_eq : v0 t = u1a P t + deriv η t + P.b1 * η t := by
        have hu := model1a_u1a_eq_deriv P hb1 hbeta.ne' t
        have hdη : deriv η t = deriv y t - deriv (x1a P) t :=
          deriv_sub (hy.differentiable one_ne_zero |>.differentiableAt)
            ((contDiff_x1a P).differentiable one_ne_zero |>.differentiableAt)
        dsimp [v0, η]
        rw [breakability_def] at hu ⊢
        linarith
      have hy_eq : y t = x1a P t + η t := by dsimp [η]; ring
      have hel := model1a_u1a_euler_identity P hb1 hbeta.ne' t
      have hsetup : ∀ u, (P.s1 + P.s2 * u) / P.T = P.s1 / P.T + (P.s2 / P.T) * u := fun u ↦ by ring
      rw [(hF_deriv t).deriv]
      rw [C11_def] at hel
      simp only [profitIntegrand_def, holdingCost_def, totalProdCostRate_def, setupCostRate_def,
        C11_def, hv0_eq, hy_eq, hsetup]
      dsimp [η]
      linear_combination (y t - x1a P t) * hel
    simp_rw [hpt]
    have hsq_int : IntervalIntegrable (fun t ↦ P.beta10 * (deriv η t + P.b1 * η t) ^ 2)
        MeasureTheory.volume 0 P.T :=
      (((hdη_cont.add (hη_cont.const_mul P.b1)).pow 2).const_mul P.beta10).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hF_int hsq_int, hftc, zero_add]
  have hnonneg : 0 ≤ P.beta10 * ∫ t in (0 : ℝ)..P.T, (deriv η t + P.b1 * η t) ^ 2 :=
    mul_nonneg hbeta.le
      (intervalIntegral.integral_nonneg hT0 fun t _ ↦ sq_nonneg _)
  refine ⟨by rw [hcongr_v]; linarith, ?_⟩
  rw [hcongr_v]
  constructor
  · intro heq
    have hint0 : ∫ t in (0 : ℝ)..P.T, (deriv η t + P.b1 * η t) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hbeta.ne'
    rcases eq_or_lt_of_le hT0 with h0 | hTpos
    · intro t ht
      rw [← h0, Set.Icc_self, Set.mem_singleton_iff] at ht
      subst ht
      rw [hy0, model1a_x1a_zero]
    · have hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc 0 P.T),
          (deriv η t + P.b1 * η t) ^ 2 = 0 :=
        (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT0
          (Filter.Eventually.of_forall fun t ↦ sq_nonneg _)
          (((hdη_cont.add (hη_cont.const_mul P.b1)).pow 2).intervalIntegrable _ _)).mp hint0
      have hae_icc : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 P.T),
          (deriv η t + P.b1 * η t) ^ 2 = 0 :=
        MeasureTheory.ae_restrict_of_ae_eq_of_ae_restrict MeasureTheory.Ioc_ae_eq_Icc hae
      have heq_on := MeasureTheory.Measure.eqOn_of_ae_eq hae_icc
        ((hdη_cont.add (hη_cont.const_mul P.b1)).pow 2).continuousOn
        continuousOn_const (by rw [interior_Icc]; exact closure_Ioo hTpos.ne ▸ fun _ h ↦ h)
      have hlin : ∀ t ∈ Set.Icc (0 : ℝ) P.T, deriv η t + P.b1 * η t = 0 := fun t ht ↦
        sq_eq_zero_iff.mp (heq_on ht)
      intro t ht
      have hif : ∫ s in (0 : ℝ)..t, (0 : ℝ) =
          Real.exp (P.b1 * t) * η t - Real.exp (P.b1 * 0) * η 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ Real.exp (P.b1 * s) * η s) (fun s hs ↦ ?_)
          (continuous_const.intervalIntegrable 0 t)
        rw [Set.uIcc_of_le ht.1] at hs
        have hs' : s ∈ Set.Icc (0 : ℝ) P.T := ⟨hs.1, hs.2.trans ht.2⟩
        have hprod := (hasDerivAt_exp_mul P.b1 s).mul (hη_deriv s)
        refine hprod.congr_deriv ?_
        have hls := hlin s hs'
        calc P.b1 * Real.exp (P.b1 * s) * η s + Real.exp (P.b1 * s) * deriv η s
            = Real.exp (P.b1 * s) * (deriv η s + P.b1 * η s) := by ring
          _ = 0 := by rw [hls, mul_zero]
      rw [intervalIntegral.integral_zero] at hif
      have hη0 : η 0 = 0 := by simp [η, hy0, model1a_x1a_zero]
      rw [hη0, mul_zero, sub_zero] at hif
      exact sub_eq_zero.mp ((mul_eq_zero.mp hif.symm).resolve_left (Real.exp_ne_zero _))
  · intro hsame
    rcases eq_or_lt_of_le hT0 with h0 | hTpos
    · rw [profitFunctional_def, profitFunctional_def, ← h0,
        intervalIntegral.integral_same, intervalIntegral.integral_same]
    · rw [profitFunctional_def, profitFunctional_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT0] at ht
      have hyt : y t = x1a P t := hsame t ht
      have hdyt : deriv y t = deriv (x1a P) t := by
        have hev : y =ᶠ[nhdsWithin t (Set.Icc 0 P.T)] x1a P :=
          Filter.eventuallyEq_of_mem self_mem_nhdsWithin hsame
        have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 P.T) t :=
          uniqueDiffOn_Icc hTpos t ht
        rw [← (hy.differentiable one_ne_zero
            |>.differentiableAt.hasDerivAt.hasDerivWithinAt).derivWithin huniq,
          ← ((contDiff_x1a P).differentiable one_ne_zero
            |>.differentiableAt.hasDerivAt.hasDerivWithinAt).derivWithin huniq]
        exact hev.derivWithin_eq hyt
      have hv0t : v0 t = u1a P t := by
        dsimp [v0]
        rw [hyt, hdyt, model1a_u1a_eq_deriv P hb1 hbeta.ne' t]
      rw [hyt, hv0t]

/-! ### 4. Closed-Form Optimal Profit Functional (Repaired Equations (23)–(24)) -/

/-- Closed-form total profit `J_{\max}` for Model-1a (repaired Equations (23)–(24)). -/
def closedFormProfit1a (P : ProductionInventoryProblem) : ℝ :=
  P.p * (P.d1 * P.T + P.d2 * P.T ^ 2 / 2 + P.d3 * P.T ^ 3 / 3) -
    (devCost P + P.s1 / P.T) * P.T -
    P.a * (A1_1a P / P.b1 * (Real.exp (P.b1 * P.T) - 1) +
      B1_1a P / P.b1 * (1 - Real.exp (-P.b1 * P.T)) -
      1 / (2 * P.b1 ^ 2 * P.beta10) *
        (a11 P * P.T + a22 P * P.T ^ 2 / 2 + a33 P * P.T ^ 3 / 3) -
      a33 P / (P.b1 ^ 4 * P.beta10) * P.T) +
    a33 P * P.b * P.T ^ 2 / (P.b1 ^ 4 * 2 * P.beta10) -
    P.b * (A1_1a P * (P.T / P.b1 * Real.exp (P.b1 * P.T) +
        1 / P.b1 ^ 2 * (1 - Real.exp (P.b1 * P.T))) +
      B1_1a P * (-P.T / P.b1 * Real.exp (-P.b1 * P.T) +
        1 / P.b1 ^ 2 * (1 - Real.exp (-P.b1 * P.T))) -
      1 / (2 * P.b1 ^ 2 * P.beta10) *
        (a11 P * P.T ^ 2 / 2 + a22 P * P.T ^ 3 / 3 + a33 P * P.T ^ 4 / 4)) -
    C11 P * (2 * A1_1a P * (Real.exp (P.b1 * P.T) - 1) -
      M1_1a P * P.T - M2_1a P * P.T ^ 2 / 2) -
    P.beta10 * (M1_1a P ^ 2 * P.T + M2_1a P ^ 2 * P.T ^ 3 / 3 +
      M3_1a P ^ 2 * (Real.exp (2 * P.b1 * P.T) - 1) / (2 * P.b1) +
      M1_1a P * M2_1a P * P.T ^ 2 +
      2 * M2_1a P * M3_1a P * (P.T / P.b1 * Real.exp (P.b1 * P.T) +
        1 / P.b1 ^ 2 * (1 - Real.exp (P.b1 * P.T))) +
      2 * M1_1a P * M3_1a P * (Real.exp (P.b1 * P.T) - 1) / P.b1)

theorem closedFormProfit1a_def (P : ProductionInventoryProblem) :
    closedFormProfit1a P =
      P.p * (P.d1 * P.T + P.d2 * P.T ^ 2 / 2 + P.d3 * P.T ^ 3 / 3) -
        (devCost P + P.s1 / P.T) * P.T -
        P.a * (A1_1a P / P.b1 * (Real.exp (P.b1 * P.T) - 1) +
          B1_1a P / P.b1 * (1 - Real.exp (-P.b1 * P.T)) -
          1 / (2 * P.b1 ^ 2 * P.beta10) *
            (a11 P * P.T + a22 P * P.T ^ 2 / 2 + a33 P * P.T ^ 3 / 3) -
          a33 P / (P.b1 ^ 4 * P.beta10) * P.T) +
        a33 P * P.b * P.T ^ 2 / (P.b1 ^ 4 * 2 * P.beta10) -
        P.b * (A1_1a P * (P.T / P.b1 * Real.exp (P.b1 * P.T) +
            1 / P.b1 ^ 2 * (1 - Real.exp (P.b1 * P.T))) +
          B1_1a P * (-P.T / P.b1 * Real.exp (-P.b1 * P.T) +
            1 / P.b1 ^ 2 * (1 - Real.exp (-P.b1 * P.T))) -
          1 / (2 * P.b1 ^ 2 * P.beta10) *
            (a11 P * P.T ^ 2 / 2 + a22 P * P.T ^ 3 / 3 + a33 P * P.T ^ 4 / 4)) -
        C11 P * (2 * A1_1a P * (Real.exp (P.b1 * P.T) - 1) -
          M1_1a P * P.T - M2_1a P * P.T ^ 2 / 2) -
        P.beta10 * (M1_1a P ^ 2 * P.T + M2_1a P ^ 2 * P.T ^ 3 / 3 +
          M3_1a P ^ 2 * (Real.exp (2 * P.b1 * P.T) - 1) / (2 * P.b1) +
          M1_1a P * M2_1a P * P.T ^ 2 +
          2 * M2_1a P * M3_1a P * (P.T / P.b1 * Real.exp (P.b1 * P.T) +
            1 / P.b1 ^ 2 * (1 - Real.exp (P.b1 * P.T))) +
          2 * M1_1a P * M3_1a P * (Real.exp (P.b1 * P.T) - 1) / P.b1) :=
  rfl

/-- Exact closed-form evaluation of `profitFunctional P (x1a P) (u1a P)` for
`b_1 \ne 0`, `\beta_{10} \ne 0`, and `T \ne 0` (repaired Equations (23)–(24)). -/
theorem model1a_profit_closed_form (P : ProductionInventoryProblem) (hb1 : P.b1 ≠ 0)
    (hbeta : P.beta10 ≠ 0) (hT : P.T ≠ 0) :
    profitFunctional P (x1a P) (u1a P) = closedFormProfit1a P := by
  let F : ℝ → ℝ := fun t ↦
    P.p * (P.d1 * t + P.d2 * t ^ 2 / 2 + P.d3 * t ^ 3 / 3) -
      (devCost P + P.s1 / P.T) * t -
      P.a * (A1_1a P / P.b1 * (Real.exp (P.b1 * t) - 1) +
        B1_1a P / P.b1 * (1 - Real.exp (-P.b1 * t)) -
        1 / (2 * P.b1 ^ 2 * P.beta10) *
          (a11 P * t + a22 P * t ^ 2 / 2 + a33 P * t ^ 3 / 3) -
        a33 P / (P.b1 ^ 4 * P.beta10) * t) +
      a33 P * P.b * t ^ 2 / (P.b1 ^ 4 * 2 * P.beta10) -
      P.b * (A1_1a P * (t / P.b1 * Real.exp (P.b1 * t) +
          1 / P.b1 ^ 2 * (1 - Real.exp (P.b1 * t))) +
        B1_1a P * (-t / P.b1 * Real.exp (-P.b1 * t) +
          1 / P.b1 ^ 2 * (1 - Real.exp (-P.b1 * t))) -
        1 / (2 * P.b1 ^ 2 * P.beta10) *
          (a11 P * t ^ 2 / 2 + a22 P * t ^ 3 / 3 + a33 P * t ^ 4 / 4)) -
      C11 P * (2 * A1_1a P * (Real.exp (P.b1 * t) - 1) -
        M1_1a P * t - M2_1a P * t ^ 2 / 2) -
      P.beta10 * (M1_1a P ^ 2 * t + M2_1a P ^ 2 * t ^ 3 / 3 +
        M3_1a P ^ 2 * (Real.exp (2 * P.b1 * t) - 1) / (2 * P.b1) +
        M1_1a P * M2_1a P * t ^ 2 +
        2 * M2_1a P * M3_1a P * (t / P.b1 * Real.exp (P.b1 * t) +
          1 / P.b1 ^ 2 * (1 - Real.exp (P.b1 * t))) +
        2 * M1_1a P * M3_1a P * (Real.exp (P.b1 * t) - 1) / P.b1)
  have hF0 : F 0 = 0 := by
    dsimp [F]
    simp
  have hFT : F P.T = closedFormProfit1a P := by
    dsimp [F]
    rw [closedFormProfit1a_def]
  have hder : ∀ t, HasDerivAt F (profitIntegrand P t (x1a P t) (u1a P t)) t := by
    intro t
    have he1 := hasDerivAt_exp_mul P.b1 t
    have he2 := hasDerivAt_exp_mul (-P.b1) t
    have he3 := hasDerivAt_exp_mul (2 * P.b1) t
    have hte1 : HasDerivAt (fun s ↦ s / P.b1 * Real.exp (P.b1 * s) +
        1 / P.b1 ^ 2 * (1 - Real.exp (P.b1 * s))) (t * Real.exp (P.b1 * t)) t := by
      have h1 := ((hasDerivAt_id' t).div_const P.b1).mul he1
      have h2 := ((hasDerivAt_const t (1 : ℝ)).sub he1).const_mul (1 / P.b1 ^ 2)
      refine (h1.add h2).congr_deriv ?_
      field_simp [hb1]
      ring
    have hte2 : HasDerivAt (fun s ↦ -s / P.b1 * Real.exp (-P.b1 * s) +
        1 / P.b1 ^ 2 * (1 - Real.exp (-P.b1 * s))) (t * Real.exp (-P.b1 * t)) t := by
      have h1 := ((hasDerivAt_neg t).div_const P.b1).mul he2
      have h2 := ((hasDerivAt_const t (1 : ℝ)).sub he2).const_mul (1 / P.b1 ^ 2)
      refine (h1.add h2).congr_deriv ?_
      field_simp [hb1]
      ring
    have hp1 : HasDerivAt (fun s ↦ P.d1 * s + P.d2 * s ^ 2 / 2 + P.d3 * s ^ 3 / 3)
        (P.d1 + P.d2 * t + P.d3 * t ^ 2) t := by
      have h := (((hasDerivAt_id t).const_mul P.d1).add
        (((hasDerivAt_pow 2 t).const_mul P.d2).div_const 2)).add
        (((hasDerivAt_pow 3 t).const_mul P.d3).div_const 3)
      exact h.congr_deriv (by norm_num; ring)
    have hp2 : HasDerivAt (fun s ↦ a11 P * s + a22 P * s ^ 2 / 2 + a33 P * s ^ 3 / 3)
        (a11 P + a22 P * t + a33 P * t ^ 2) t := by
      have h := (((hasDerivAt_id t).const_mul (a11 P)).add
        (((hasDerivAt_pow 2 t).const_mul (a22 P)).div_const 2)).add
        (((hasDerivAt_pow 3 t).const_mul (a33 P)).div_const 3)
      exact h.congr_deriv (by norm_num; ring)
    have hp3 : HasDerivAt (fun s ↦ a11 P * s ^ 2 / 2 + a22 P * s ^ 3 / 3 + a33 P * s ^ 4 / 4)
        (a11 P * t + a22 P * t ^ 2 + a33 P * t ^ 3) t := by
      have h := ((((hasDerivAt_pow 2 t).const_mul (a11 P)).div_const 2).add
        (((hasDerivAt_pow 3 t).const_mul (a22 P)).div_const 3)).add
        (((hasDerivAt_pow 4 t).const_mul (a33 P)).div_const 4)
      exact h.congr_deriv (by norm_num; ring)
    have ht1 := hp1.const_mul P.p
    have ht2 := (hasDerivAt_id t).const_mul (devCost P + P.s1 / P.T)
    have ht3 := ((((he1.sub (hasDerivAt_const t 1)).const_mul (A1_1a P / P.b1)).add
      (((hasDerivAt_const t 1).sub he2).const_mul (B1_1a P / P.b1))).sub
      (hp2.const_mul (1 / (2 * P.b1 ^ 2 * P.beta10)))).sub
      ((hasDerivAt_id t).const_mul (a33 P / (P.b1 ^ 4 * P.beta10))) |>.const_mul P.a
    have ht4 := ((hasDerivAt_pow 2 t).const_mul (a33 P * P.b)).div_const (P.b1 ^ 4 * 2 * P.beta10)
    have ht5 := (((hte1.const_mul (A1_1a P)).add (hte2.const_mul (B1_1a P))).sub
      (hp3.const_mul (1 / (2 * P.b1 ^ 2 * P.beta10)))).const_mul P.b
    have ht6 := ((((he1.sub (hasDerivAt_const t 1)).const_mul (2 * A1_1a P)).sub
      ((hasDerivAt_id t).const_mul (M1_1a P))).sub
      (((hasDerivAt_pow 2 t).const_mul (M2_1a P)).div_const 2)).const_mul (C11 P)
    have ht7 := (((((((hasDerivAt_id t).const_mul (M1_1a P ^ 2)).add
      (((hasDerivAt_pow 3 t).const_mul (M2_1a P ^ 2)).div_const 3)).add
      (((he3.sub (hasDerivAt_const t 1)).const_mul (M3_1a P ^ 2)).div_const (2 * P.b1))).add
      ((hasDerivAt_pow 2 t).const_mul (M1_1a P * M2_1a P))).add
      (hte1.const_mul (2 * M2_1a P * M3_1a P))).add
      (((he1.sub (hasDerivAt_const t 1)).const_mul
        (2 * M1_1a P * M3_1a P)).div_const P.b1)).const_mul P.beta10
    have hall := (((((ht1.sub ht2).sub ht3).add ht4).sub ht5).sub ht6).sub ht7
    refine hall.congr_deriv ?_
    rw [profitIntegrand_def, holdingCost_def, demand_def, totalProdCostRate_def, setupCostRate_def,
      x1a_def, f1a_def, u1a_def, C11_def, M3_1a_def]
    have hexp2 : Real.exp (2 * P.b1 * t) = Real.exp (P.b1 * t) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp2]
    norm_num
    field_simp [hb1, hbeta, hT]
    ring
  have hint : IntervalIntegrable (fun t ↦ profitIntegrand P t (x1a P t) (u1a P t))
      MeasureTheory.volume 0 P.T :=
    Continuous.intervalIntegrable (by
      have heq : (fun t ↦ profitIntegrand P t (x1a P t) (u1a P t)) = fun t ↦ deriv F t :=
        funext fun t ↦ (hder t).deriv.symm
      rw [heq]
      dsimp [F]
      fun_prop) 0 P.T
  rw [profitFunctional_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t) hint,
    hFT, hF0, sub_zero]

end Papers.arxiv_2006_01740
