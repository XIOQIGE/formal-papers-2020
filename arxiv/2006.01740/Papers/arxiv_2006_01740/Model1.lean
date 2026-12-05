module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. N. Roul, K. Maity, S. Kar, M. Maiti,
   "Optimum Production for a heaped stock dependent breakable item through variational
   principle", arXiv:2006.01740v1, https://arxiv.org/abs/2006.01740v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2006_01740.Defs

/-!
# Model-1 Variational Formulation and Euler-Lagrange ODE (`arXiv:2006.01740v1`, Section 2.3)

Formalization under standard Lean axioms of Section 2.3 (Equations (1)–(13)) of Roul, Maity,
Kar, and Maiti (`arXiv:2006.01740v1`):
- Control elimination `u(t) = \dot{x}(t) + d(t) + B(x(t))` reducing the constrained profit
  functional `J(x, u)` to the unconstrained reduced functional `J_{\max}(x)` (Equations (5)–(7)
  and (12)–(13)).
- Partial derivatives `\partial L / \partial x` and `\partial L / \partial \dot{x}` of the
  reduced Lagrangian `L(t, x, \dot{x})` for general `(n, \gamma)` (Equations (8)–(9)).
- Total time derivative `(d/dt)(\partial L / \partial \dot{x})` along a twice-differentiable
  trajectory `x(t) > 0` and cancellation of the cross-derivative term `\dot{x} x^{\gamma - 1}`
  in the Euler-Lagrange equation (Equation (9)).
- Repaired second-order Euler-Lagrange ordinary differential equation (Equation (10)), correcting
  the missing divisor `2 \beta_{10}` on `(c_{10} + s_2 / T + 2 \beta_{10} d(t))` in the published
  text; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2006_01740

/-! ### Control Elimination (Equations (1), (5)–(7), (12)–(13)) -/

/-- Solving the inventory state equation `\dot{x}(t) = u(t) - d(t) - B(x(t))` for the
production rate `u(t)` (Equations (1) and (12)). -/
theorem control_eq_of_state_eq_general
    (P : ProductionInventoryProblem) {x u : ℝ → ℝ} {t : ℝ}
    (hx : deriv x t = u t - demand P t - breakabilityGeneral P (x t)) :
    u t = deriv x t + demand P t + breakabilityGeneral P (x t) := by
  linarith

/-- Linear-breakability (`\gamma = 1`) form `u(t) = \dot{x}(t) + d(t) + b_1 x(t)`
of the production rate (Equation (12)). -/
theorem control_eq_of_state_eq
    (P : ProductionInventoryProblem) {x u : ℝ → ℝ} {t : ℝ}
    (hx : deriv x t = u t - demand P t - breakability P (x t)) :
    u t = deriv x t + demand P t + breakability P (x t) := by
  linarith

/-- Regrouped form of the instantaneous profit integrand separating linear and quadratic terms in
`u(t)` from the fixed overhead `c_d(l) + s_1 / T` (Equation (13)). -/
theorem profitIntegrandGeneral_grouped
    (P : ProductionInventoryProblem) (t x u : ℝ) (hT : P.T ≠ 0) :
    profitIntegrandGeneral P t x u =
      P.p * demand P t - holdingCostGeneral P t * x -
        (P.c10 + P.s2 / P.T) * u - P.beta10 * u ^ 2 - (devCost P + P.s1 / P.T) := by
  rw [profitIntegrandGeneral_def, totalProdCostRate_def, setupCostRate_def]
  field_simp [hT]
  ring

/-- Pointwise control-elimination identity: along any trajectory satisfying
`\dot{x}(t) = u(t) - d(t) - B(x(t))`, the profit integrand equals the reduced Lagrangian
`L(t, x(t), \dot{x}(t))` (Equations (5) and (7)). -/
theorem profitIntegrandGeneral_eq_reduced
    (P : ProductionInventoryProblem) {x u : ℝ → ℝ} {t : ℝ} (hT : P.T ≠ 0)
    (hx : deriv x t = u t - demand P t - breakabilityGeneral P (x t)) :
    profitIntegrandGeneral P t (x t) (u t) =
      reducedLagrangianGeneral P t (x t) (deriv x t) := by
  have hu : u t = deriv x t + demand P t + breakabilityGeneral P (x t) :=
    control_eq_of_state_eq_general P hx
  rw [profitIntegrandGeneral_grouped P t (x t) (u t) hT, reducedLagrangianGeneral_def, hu]

/-- Integral control-elimination identity on `[0, T]` for general `(n, \gamma)`:
`J(x, u) = J_{\max}(x)` whenever `\dot{x}(t) = u(t) - d(t) - B(x(t))` on `[[0, T]]`
(Equations (5) and (7)). -/
theorem profitFunctionalGeneral_eq_reduced
    (P : ProductionInventoryProblem) {x u : ℝ → ℝ} (hT : P.T ≠ 0)
    (hx : ∀ t ∈ Set.uIcc (0 : ℝ) P.T,
      deriv x t = u t - demand P t - breakabilityGeneral P (x t)) :
    profitFunctionalGeneral P x u = reducedProfitFunctionalGeneral P x := by
  rw [profitFunctionalGeneral_def, reducedProfitFunctionalGeneral_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  exact profitIntegrandGeneral_eq_reduced P hT (hx t ht)

/-- Pointwise control-elimination identity for linear holding cost `n = 1` and linear
breakability `\gamma = 1` (Section 2.4, Equation (15)). -/
theorem profitIntegrand_eq_reduced
    (P : ProductionInventoryProblem) {x u : ℝ → ℝ} {t : ℝ} (hT : P.T ≠ 0)
    (hx : deriv x t = u t - demand P t - breakability P (x t)) :
    profitIntegrand P t (x t) (u t) = reducedLagrangian P t (x t) (deriv x t) := by
  have hu : u t = deriv x t + demand P t + breakability P (x t) :=
    control_eq_of_state_eq P hx
  rw [profitIntegrand_def, totalProdCostRate_def, setupCostRate_def,
    reducedLagrangian_def, hu]
  field_simp [hT]
  ring

/-- Integral control-elimination identity on `[0, T]` for `n = 1` and `\gamma = 1`:
`J(x, u) = J_{\max}(x)` whenever `\dot{x}(t) = u(t) - d(t) - b_1 x(t)` on `[[0, T]]`
(Equation (15)). -/
theorem profitFunctional_eq_reduced
    (P : ProductionInventoryProblem) {x u : ℝ → ℝ} (hT : P.T ≠ 0)
    (hx : ∀ t ∈ Set.uIcc (0 : ℝ) P.T,
      deriv x t = u t - demand P t - breakability P (x t)) :
    profitFunctional P x u = reducedProfitFunctional P x := by
  rw [profitFunctional_def, reducedProfitFunctional_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  exact profitIntegrand_eq_reduced P hT (hx t ht)

/-- Integral control-elimination identity specialized to admissible trajectories on `[0, T]`
for `T > 0` (Equations (5)–(6) and (15)). -/
theorem profitFunctional_eq_reduced_of_admissible
    (P : ProductionInventoryProblem) {x u : ℝ → ℝ} (hT : 0 < P.T)
    (hadm : IsAdmissibleTrajectory P x u) :
    profitFunctional P x u = reducedProfitFunctional P x := by
  refine profitFunctional_eq_reduced P hT.ne' fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT.le] at ht
  exact ((isAdmissibleTrajectory_iff P x u).mp hadm).2.2.2 t ht |>.1

/-! ### Partial Derivatives of the Reduced Lagrangian (Equations (8)–(9)) -/

/-- Partial derivative `\partial L / \partial x` of `reducedLagrangianGeneral P t x v`
for `x > 0` (Equations (8)–(9)). -/
def dLdxGeneral (P : ProductionInventoryProblem) (t x v : ℝ) : ℝ :=
  -holdingCostGeneral P t -
    (P.c10 + P.s2 / P.T) * (P.b1 * P.gamma * x ^ (P.gamma - 1)) -
    2 * P.beta10 * (v + demand P t + breakabilityGeneral P x) *
      (P.b1 * P.gamma * x ^ (P.gamma - 1))

theorem dLdxGeneral_def (P : ProductionInventoryProblem) (t x v : ℝ) :
    dLdxGeneral P t x v =
      -holdingCostGeneral P t -
        (P.c10 + P.s2 / P.T) * (P.b1 * P.gamma * x ^ (P.gamma - 1)) -
        2 * P.beta10 * (v + demand P t + breakabilityGeneral P x) *
          (P.b1 * P.gamma * x ^ (P.gamma - 1)) :=
  rfl

/-- Partial derivative `\partial L / \partial \dot{x}` of `reducedLagrangianGeneral P t x v`
(Equations (8)–(9)). -/
def dLdvGeneral (P : ProductionInventoryProblem) (t x v : ℝ) : ℝ :=
  -(P.c10 + P.s2 / P.T) - 2 * P.beta10 * (v + demand P t + breakabilityGeneral P x)

theorem dLdvGeneral_def (P : ProductionInventoryProblem) (t x v : ℝ) :
    dLdvGeneral P t x v =
      -(P.c10 + P.s2 / P.T) - 2 * P.beta10 * (v + demand P t + breakabilityGeneral P x) :=
  rfl

/-- Differentiability of `x' \mapsto L(t, x', v)` at `x > 0` with derivative `dLdxGeneral P t x v`
(Equations (8)–(9)). -/
theorem hasDerivAt_reducedLagrangianGeneral_x
    (P : ProductionInventoryProblem) (t : ℝ) {x : ℝ} (hx : 0 < x) (v : ℝ) :
    HasDerivAt (fun x' ↦ reducedLagrangianGeneral P t x' v) (dLdxGeneral P t x v) x := by
  have hrpow : HasDerivAt (fun x' : ℝ ↦ x' ^ P.gamma) (P.gamma * x ^ (P.gamma - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hbrk : HasDerivAt (fun x' ↦ breakabilityGeneral P x')
      (P.b1 * (P.gamma * x ^ (P.gamma - 1))) x := by
    simpa [breakabilityGeneral_def] using hrpow.const_mul P.b1
  have hu : HasDerivAt (fun x' ↦ v + demand P t + breakabilityGeneral P x')
      (0 + P.b1 * (P.gamma * x ^ (P.gamma - 1))) x :=
    (hasDerivAt_const x (v + demand P t)).add hbrk
  have hu2 := hu.pow 2
  have h1 : HasDerivAt (fun x' ↦ P.p * demand P t - holdingCostGeneral P t * x')
      (0 - holdingCostGeneral P t * 1) x :=
    (hasDerivAt_const x (P.p * demand P t)).sub ((hasDerivAt_id x).const_mul _)
  have h2 := h1.sub (hu.const_mul (P.c10 + P.s2 / P.T))
  have h3 := (h2.sub (hu2.const_mul P.beta10)).sub
    (hasDerivAt_const x (devCost P + P.s1 / P.T))
  refine h3.congr_deriv ?_
  rw [dLdxGeneral_def]
  ring

/-- Differentiability of `v' \mapsto L(t, x, v')` at `v` with derivative `dLdvGeneral P t x v`
(Equations (8)–(9)). -/
theorem hasDerivAt_reducedLagrangianGeneral_v
    (P : ProductionInventoryProblem) (t x v : ℝ) :
    HasDerivAt (fun v' ↦ reducedLagrangianGeneral P t x v') (dLdvGeneral P t x v) v := by
  have hu : HasDerivAt (fun v' ↦ v' + demand P t + breakabilityGeneral P x) 1 v :=
    ((hasDerivAt_id v).add_const (demand P t)).add_const (breakabilityGeneral P x)
  have hu2 := hu.pow 2
  have h1 : HasDerivAt
      (fun _ : ℝ ↦ P.p * demand P t - holdingCostGeneral P t * x) 0 v :=
    hasDerivAt_const v _
  have h2 := h1.sub (hu.const_mul (P.c10 + P.s2 / P.T))
  have h3 := (h2.sub (hu2.const_mul P.beta10)).sub
    (hasDerivAt_const v (devCost P + P.s1 / P.T))
  refine h3.congr_deriv ?_
  rw [dLdvGeneral_def]
  ring

/-! ### Euler-Lagrange Equation and Repaired Model-1 ODE (Equations (8)–(10)) -/

/-- Total time derivative `(d/dt)(\partial L / \partial \dot{x})(t, x(t), \dot{x}(t))` along a
twice-differentiable trajectory `x` with `x(t) > 0` (Equation (9)). -/
theorem hasDerivAt_dLdvGeneral_along
    (P : ProductionInventoryProblem) {x : ℝ → ℝ} {t x' x'' : ℝ}
    (hxt : 0 < x t) (hx' : HasDerivAt x x' t) (hx'' : HasDerivAt (deriv x) x'' t) :
    HasDerivAt (fun s ↦ dLdvGeneral P s (x s) (deriv x s))
      (-2 * P.beta10 * (x'' + (P.d2 + 2 * P.d3 * t) +
        P.b1 * P.gamma * (x t) ^ (P.gamma - 1) * x')) t := by
  have hdem : HasDerivAt (fun s ↦ demand P s)
      (0 + P.d2 * 1 + P.d3 * (2 * t ^ (2 - 1) * 1)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ P.d1 + P.d2 * s) (0 + P.d2 * 1) t :=
      (hasDerivAt_const t P.d1).add ((hasDerivAt_id t).const_mul P.d2)
    have hquad : HasDerivAt (fun s : ℝ ↦ P.d3 * s ^ 2)
        (P.d3 * (2 * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id t).pow 2).const_mul P.d3
    exact hlin.add hquad
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ P.gamma)
      (P.gamma * (x t) ^ (P.gamma - 1)) (x t) :=
    Real.hasDerivAt_rpow_const (Or.inl hxt.ne')
  have hbrk : HasDerivAt (fun s ↦ breakabilityGeneral P (x s))
      (P.b1 * (P.gamma * (x t) ^ (P.gamma - 1) * x')) t := by
    simpa [breakabilityGeneral_def] using (hrpow.comp t hx').const_mul P.b1
  have hu : HasDerivAt (fun s ↦ deriv x s + demand P s + breakabilityGeneral P (x s))
      (x'' + (0 + P.d2 * 1 + P.d3 * (2 * t ^ (2 - 1) * 1)) +
        P.b1 * (P.gamma * (x t) ^ (P.gamma - 1) * x')) t :=
    (hx''.add hdem).add hbrk
  have htot : HasDerivAt (fun s ↦ dLdvGeneral P s (x s) (deriv x s))
      (0 - 2 * P.beta10 *
        (x'' + (0 + P.d2 * 1 + P.d3 * (2 * t ^ (2 - 1) * 1)) +
          P.b1 * (P.gamma * (x t) ^ (P.gamma - 1) * x'))) t :=
    (hasDerivAt_const t (-(P.c10 + P.s2 / P.T))).sub (hu.const_mul (2 * P.beta10))
  refine htot.congr_deriv ?_
  ring

/-- Expanded Euler-Lagrange expression
`\partial L / \partial x - (d/dt)(\partial L / \partial \dot{x})` for Model-1, showing
cancellation of the `\pm 2 \beta_{10} b_1 \gamma x^{\gamma - 1} \dot{x}` terms (Equation (9)). -/
theorem model1_euler_lagrange_eq9
    (P : ProductionInventoryProblem) {x : ℝ → ℝ} {t x'' : ℝ}
    (hxt : 0 < x t) (hx' : HasDerivAt x (deriv x t) t)
    (hx'' : HasDerivAt (deriv x) x'' t) :
    dLdxGeneral P t (x t) (deriv x t) -
        deriv (fun s ↦ dLdvGeneral P s (x s) (deriv x s)) t =
      -holdingCostGeneral P t -
        (P.c10 + P.s2 / P.T) * (P.b1 * P.gamma * (x t) ^ (P.gamma - 1)) -
        2 * P.beta10 * (demand P t + P.b1 * (x t) ^ P.gamma) *
          (P.b1 * P.gamma * (x t) ^ (P.gamma - 1)) +
        2 * P.beta10 * (x'' + (P.d2 + 2 * P.d3 * t)) := by
  rw [(hasDerivAt_dLdvGeneral_along P hxt hx' hx'').deriv,
    dLdxGeneral_def, breakabilityGeneral_def]
  ring

/-- Repaired second-order Euler-Lagrange ordinary differential equation for Model-1 when
`\beta_{10} \ne 0` and `x(t) > 0` (Equation (10), dividing `(c_{10} + s_2 / T + 2 \beta_{10} d(t))`
by `2 \beta_{10}`). -/
theorem model1_euler_lagrange_ode_repaired
    (P : ProductionInventoryProblem) {x : ℝ → ℝ} {t x'' : ℝ}
    (hbeta : P.beta10 ≠ 0) (hxt : 0 < x t)
    (hx' : HasDerivAt x (deriv x t) t) (hx'' : HasDerivAt (deriv x) x'' t) :
    (dLdxGeneral P t (x t) (deriv x t) -
        deriv (fun s ↦ dLdvGeneral P s (x s) (deriv x s)) t = 0) ↔
      x'' - P.b1 ^ 2 * P.gamma * (x t) ^ (2 * P.gamma - 1) -
          ((P.c10 + P.s2 / P.T) / (2 * P.beta10) + demand P t) *
            P.b1 * P.gamma * (x t) ^ (P.gamma - 1) =
        (holdingCostGeneral P t - 2 * P.beta10 * (P.d2 + 2 * P.d3 * t)) / (2 * P.beta10) := by
  rw [model1_euler_lagrange_eq9 P hxt hx' hx'']
  have hmul : P.b1 * (x t) ^ P.gamma * (P.b1 * P.gamma * (x t) ^ (P.gamma - 1)) =
      P.b1 ^ 2 * P.gamma * (x t) ^ (2 * P.gamma - 1) := by
    calc
      P.b1 * (x t) ^ P.gamma * (P.b1 * P.gamma * (x t) ^ (P.gamma - 1))
          = P.b1 ^ 2 * P.gamma * ((x t) ^ P.gamma * (x t) ^ (P.gamma - 1)) := by ring
      _ = P.b1 ^ 2 * P.gamma * (x t) ^ (P.gamma + (P.gamma - 1)) := by
        rw [← Real.rpow_add hxt]
      _ = P.b1 ^ 2 * P.gamma * (x t) ^ (2 * P.gamma - 1) := by ring_nf
  have h2beta : (2 : ℝ) * P.beta10 ≠ 0 := mul_ne_zero two_ne_zero hbeta
  have hfac :
      -holdingCostGeneral P t -
        (P.c10 + P.s2 / P.T) * (P.b1 * P.gamma * (x t) ^ (P.gamma - 1)) -
        2 * P.beta10 * (demand P t + P.b1 * (x t) ^ P.gamma) *
          (P.b1 * P.gamma * (x t) ^ (P.gamma - 1)) +
        2 * P.beta10 * (x'' + (P.d2 + 2 * P.d3 * t)) =
      2 * P.beta10 *
        (x'' - P.b1 ^ 2 * P.gamma * (x t) ^ (2 * P.gamma - 1) -
          ((P.c10 + P.s2 / P.T) / (2 * P.beta10) + demand P t) *
            P.b1 * P.gamma * (x t) ^ (P.gamma - 1) -
          (holdingCostGeneral P t - 2 * P.beta10 * (P.d2 + 2 * P.d3 * t)) /
            (2 * P.beta10)) := by
    have h1 : 2 * P.beta10 * ((P.c10 + P.s2 / P.T) / (2 * P.beta10)) = P.c10 + P.s2 / P.T :=
      mul_div_cancel₀ _ h2beta
    have h2 : 2 * P.beta10 *
        ((holdingCostGeneral P t - 2 * P.beta10 * (P.d2 + 2 * P.d3 * t)) / (2 * P.beta10)) =
        holdingCostGeneral P t - 2 * P.beta10 * (P.d2 + 2 * P.d3 * t) :=
      mul_div_cancel₀ _ h2beta
    have hdist :
        2 * P.beta10 *
          (x'' - P.b1 ^ 2 * P.gamma * (x t) ^ (2 * P.gamma - 1) -
            ((P.c10 + P.s2 / P.T) / (2 * P.beta10) + demand P t) *
              P.b1 * P.gamma * (x t) ^ (P.gamma - 1) -
            (holdingCostGeneral P t - 2 * P.beta10 * (P.d2 + 2 * P.d3 * t)) /
              (2 * P.beta10)) =
        2 * P.beta10 * x'' - 2 * P.beta10 * (P.b1 ^ 2 * P.gamma * (x t) ^ (2 * P.gamma - 1)) -
          (2 * P.beta10 * ((P.c10 + P.s2 / P.T) / (2 * P.beta10)) + 2 * P.beta10 * demand P t) *
            P.b1 * P.gamma * (x t) ^ (P.gamma - 1) -
          2 * P.beta10 *
            ((holdingCostGeneral P t - 2 * P.beta10 * (P.d2 + 2 * P.d3 * t)) /
              (2 * P.beta10)) := by
      ring
    rw [hdist, h1, h2]
    linear_combination -2 * P.beta10 * hmul
  rw [hfac, mul_eq_zero, or_iff_right h2beta, sub_eq_zero]

end Papers.arxiv_2006_01740
