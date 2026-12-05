module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. N. Roul, K. Maity, S. Kar, M. Maiti,
   "Optimum Production for a heaped stock dependent breakable item through variational
   principle", arXiv:2006.01740v1, https://arxiv.org/abs/2006.01740v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Production-Inventory Optimal Control Definitions (`arXiv:2006.01740v1`)

Core parameter structure, cost and demand rates, profit functionals, reduced Lagrangians,
admissibility predicates, and Table 1 numerical benchmark parameters for the finite-horizon
breakable-item production-inventory optimal control models of Roul, Maity, Kar, and Maiti.

## Main declarations

- `ProductionInventoryProblem`: cost, demand, horizon, and breakability parameters (Section 2.2).
- `devCost`, `holdingCostGeneral`, `holdingCost`, `demand`, `breakabilityGeneral`, `breakability`,
  `unitProdCost`, `totalProdCostRate`, `setupCostRate`: elementary model rates (Equations (2)–(4)).
- `profitIntegrandGeneral`, `profitIntegrand`, `reducedLagrangianGeneral`, `reducedLagrangian`:
  profit integrands before and after control elimination (Equations (5), (7), (15)).
- `profitFunctionalGeneral`, `profitFunctional`, `reducedProfitFunctionalGeneral`,
  `reducedProfitFunctional`: finite-horizon objective integrals over `[0, T]`.
- `IsAdmissibleTrajectory`: fixed-endpoint non-negative state-control admissibility predicate
  (Equations (5)–(6) and fixed boundary conditions `x(0) = 0`, `x(T) = 0`).
- `benchmarkProblem`: parameter instance from Table 1 (Section 3.1).

## Source correspondence

- Section 2.2 (`Notations`), Section 2.3 (`Model-1`, Equations (1)–(7)), Section 2.4 (`Model-1a`,
  `Model-1b`), and Section 3.1 (`Table 1`) in `PAPER_05_300617.tex` (`arXiv:2006.01740v1`).

## Formalization notes

No discrepancies in the underlying definitions; algebraic and sign discrepancies in derived
equations are documented in `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2006_01740

/-- Parameters of the single-period finite-horizon production-inventory optimal control problem
for a heaped stock-dependent breakable item (Section 2.2, Notations). -/
@[ext]
structure ProductionInventoryProblem where
  /-- Total length `T` of the finite planning horizon `[0, T]`. -/
  T : ℝ
  /-- Constant coefficient `a` of the unit holding cost `h(t) = a + b t^n`. -/
  a : ℝ
  /-- Time-varying coefficient `b` of the unit holding cost `h(t) = a + b t^n`. -/
  b : ℝ
  /-- Time exponent `n` of the unit holding cost `h(t) = a + b t^n`. -/
  n : ℝ
  /-- Fixed labour and energy cost `L`. -/
  L : ℝ
  /-- Fixed technology, design, and resource cost `N`. -/
  N : ℝ
  /-- Constant unit raw material cost `c_{10}`. -/
  c10 : ℝ
  /-- Initial constant demand rate `d_1`. -/
  d1 : ℝ
  /-- Linear demand coefficient `d_2`. -/
  d2 : ℝ
  /-- Quadratic demand coefficient `d_3`. -/
  d3 : ℝ
  /-- Quadratic wear-and-tear production cost coefficient `\beta_{10}`. -/
  beta10 : ℝ
  /-- Unit selling price `p`. -/
  p : ℝ
  /-- Fixed set-up cost numerator `s_1`. -/
  s1 : ℝ
  /-- Production-rate-proportional set-up cost numerator `s_2`. -/
  s2 : ℝ
  /-- Stock-dependent breakability coefficient `b_1`. -/
  b1 : ℝ
  /-- Stock-dependent breakability exponent `\gamma`. -/
  gamma : ℝ

/-- Quality-improvement development cost `c_d(l) = N + L` (Section 2.2). -/
def devCost (P : ProductionInventoryProblem) : ℝ :=
  P.N + P.L

theorem devCost_def (P : ProductionInventoryProblem) :
    devCost P = P.N + P.L :=
  rfl

/-- General time-dependent unit holding cost `h(t) = a + b t^n` (Section 2.2). -/
def holdingCostGeneral (P : ProductionInventoryProblem) (t : ℝ) : ℝ :=
  P.a + P.b * t ^ P.n

theorem holdingCostGeneral_def (P : ProductionInventoryProblem) (t : ℝ) :
    holdingCostGeneral P t = P.a + P.b * t ^ P.n :=
  rfl

/-- Linearly time-dependent unit holding cost `h(t) = a + b t` for `n = 1` (Section 2.4). -/
def holdingCost (P : ProductionInventoryProblem) (t : ℝ) : ℝ :=
  P.a + P.b * t

theorem holdingCost_def (P : ProductionInventoryProblem) (t : ℝ) :
    holdingCost P t = P.a + P.b * t :=
  rfl

/-- Quadratic time-dependent market demand rate `d(t) = d_1 + d_2 t + d_3 t^2` (Section 2.2). -/
def demand (P : ProductionInventoryProblem) (t : ℝ) : ℝ :=
  P.d1 + P.d2 * t + P.d3 * t ^ 2

theorem demand_def (P : ProductionInventoryProblem) (t : ℝ) :
    demand P t = P.d1 + P.d2 * t + P.d3 * t ^ 2 :=
  rfl

/-- Power-law stock-dependent breakability rate `B(x) = b_1 x^\gamma` (Equation (2)). -/
def breakabilityGeneral (P : ProductionInventoryProblem) (x : ℝ) : ℝ :=
  P.b1 * x ^ P.gamma

theorem breakabilityGeneral_def (P : ProductionInventoryProblem) (x : ℝ) :
    breakabilityGeneral P x = P.b1 * x ^ P.gamma :=
  rfl

/-- Linear stock-dependent breakability rate `B(x) = b_1 x` for `\gamma = 1` (Section 2.4.1). -/
def breakability (P : ProductionInventoryProblem) (x : ℝ) : ℝ :=
  P.b1 * x

theorem breakability_def (P : ProductionInventoryProblem) (x : ℝ) :
    breakability P x = P.b1 * x :=
  rfl

/-- Unit production cost `c_u(t) = c_{10} + c_d(l) / u(t) + \beta_{10} u(t)` (Section 2.2). -/
def unitProdCost (P : ProductionInventoryProblem) (u : ℝ) : ℝ :=
  P.c10 + devCost P / u + P.beta10 * u

theorem unitProdCost_def (P : ProductionInventoryProblem) (u : ℝ) :
    unitProdCost P u = P.c10 + devCost P / u + P.beta10 * u :=
  rfl

/-- Total production cost rate `c_{10} u + c_d(l) + \beta_{10} u^2` (Equation (3)). -/
def totalProdCostRate (P : ProductionInventoryProblem) (u : ℝ) : ℝ :=
  P.c10 * u + devCost P + P.beta10 * u ^ 2

theorem totalProdCostRate_def (P : ProductionInventoryProblem) (u : ℝ) :
    totalProdCostRate P u = P.c10 * u + devCost P + P.beta10 * u ^ 2 :=
  rfl

/-- Identity `c_u(u) * u = c_{10} u + c_d(l) + \beta_{10} u^2` for `u \ne 0` (Equation (3)). -/
theorem unitProdCost_mul_self (P : ProductionInventoryProblem) {u : ℝ} (hu : u ≠ 0) :
    unitProdCost P u * u = totalProdCostRate P u := by
  rw [unitProdCost_def, totalProdCostRate_def]
  field_simp [hu]

/-- Production-rate-dependent set-up cost rate `s(t) = (s_1 + s_2 u) / T` (Equation (4)). -/
def setupCostRate (P : ProductionInventoryProblem) (u : ℝ) : ℝ :=
  (P.s1 + P.s2 * u) / P.T

theorem setupCostRate_def (P : ProductionInventoryProblem) (u : ℝ) :
    setupCostRate P u = (P.s1 + P.s2 * u) / P.T :=
  rfl

/-- Instantaneous profit integrand for general `(n, \gamma)` (Equation (5)). -/
def profitIntegrandGeneral (P : ProductionInventoryProblem) (t x u : ℝ) : ℝ :=
  P.p * demand P t - holdingCostGeneral P t * x - totalProdCostRate P u - setupCostRate P u

theorem profitIntegrandGeneral_def (P : ProductionInventoryProblem) (t x u : ℝ) :
    profitIntegrandGeneral P t x u =
      P.p * demand P t - holdingCostGeneral P t * x - totalProdCostRate P u - setupCostRate P u :=
  rfl

/-- Instantaneous profit integrand for linear holding cost `n = 1` (Section 2.4). -/
def profitIntegrand (P : ProductionInventoryProblem) (t x u : ℝ) : ℝ :=
  P.p * demand P t - holdingCost P t * x - totalProdCostRate P u - setupCostRate P u

theorem profitIntegrand_def (P : ProductionInventoryProblem) (t x u : ℝ) :
    profitIntegrand P t x u =
      P.p * demand P t - holdingCost P t * x - totalProdCostRate P u - setupCostRate P u :=
  rfl

/-- Control-eliminated Lagrangian `L(t, x, \dot{x})` for general `(n, \gamma)` (Equation (7)). -/
def reducedLagrangianGeneral (P : ProductionInventoryProblem) (t x v : ℝ) : ℝ :=
  P.p * demand P t - holdingCostGeneral P t * x -
    (P.c10 + P.s2 / P.T) * (v + demand P t + breakabilityGeneral P x) -
    P.beta10 * (v + demand P t + breakabilityGeneral P x) ^ 2 -
    (devCost P + P.s1 / P.T)

theorem reducedLagrangianGeneral_def (P : ProductionInventoryProblem) (t x v : ℝ) :
    reducedLagrangianGeneral P t x v =
      P.p * demand P t - holdingCostGeneral P t * x -
        (P.c10 + P.s2 / P.T) * (v + demand P t + breakabilityGeneral P x) -
        P.beta10 * (v + demand P t + breakabilityGeneral P x) ^ 2 -
        (devCost P + P.s1 / P.T) :=
  rfl

/-- Control-eliminated Lagrangian `L(t, x, \dot{x})` for `n = 1` and `\gamma = 1`
(Equation (15)). -/
def reducedLagrangian (P : ProductionInventoryProblem) (t x v : ℝ) : ℝ :=
  P.p * demand P t - holdingCost P t * x -
    (P.c10 + P.s2 / P.T) * (v + demand P t + breakability P x) -
    P.beta10 * (v + demand P t + breakability P x) ^ 2 -
    (devCost P + P.s1 / P.T)

theorem reducedLagrangian_def (P : ProductionInventoryProblem) (t x v : ℝ) :
    reducedLagrangian P t x v =
      P.p * demand P t - holdingCost P t * x -
        (P.c10 + P.s2 / P.T) * (v + demand P t + breakability P x) -
        P.beta10 * (v + demand P t + breakability P x) ^ 2 -
        (devCost P + P.s1 / P.T) :=
  rfl

/-- Total profit functional `J(x, u)` over `[0, T]` for general `(n, \gamma)` (Equation (5)). -/
def profitFunctionalGeneral (P : ProductionInventoryProblem) (x u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..P.T, profitIntegrandGeneral P t (x t) (u t)

theorem profitFunctionalGeneral_def (P : ProductionInventoryProblem) (x u : ℝ → ℝ) :
    profitFunctionalGeneral P x u =
      ∫ t in (0 : ℝ)..P.T, profitIntegrandGeneral P t (x t) (u t) :=
  rfl

/-- Total profit functional `J(x, u)` over `[0, T]` for `n = 1` (Section 2.4). -/
def profitFunctional (P : ProductionInventoryProblem) (x u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..P.T, profitIntegrand P t (x t) (u t)

theorem profitFunctional_def (P : ProductionInventoryProblem) (x u : ℝ → ℝ) :
    profitFunctional P x u = ∫ t in (0 : ℝ)..P.T, profitIntegrand P t (x t) (u t) :=
  rfl

/-- Reduced profit functional `J_{\max}(x)` after substituting `u = \dot{x} + d + B(x)`
for general `(n, \gamma)` (Equation (7)). -/
def reducedProfitFunctionalGeneral (P : ProductionInventoryProblem) (x : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..P.T, reducedLagrangianGeneral P t (x t) (deriv x t)

theorem reducedProfitFunctionalGeneral_def (P : ProductionInventoryProblem) (x : ℝ → ℝ) :
    reducedProfitFunctionalGeneral P x =
      ∫ t in (0 : ℝ)..P.T, reducedLagrangianGeneral P t (x t) (deriv x t) :=
  rfl

/-- Reduced profit functional `J_{\max}(x)` after substituting `u = \dot{x} + d + b_1 x`
for `n = 1` and `\gamma = 1` (Equation (15)). -/
def reducedProfitFunctional (P : ProductionInventoryProblem) (x : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..P.T, reducedLagrangian P t (x t) (deriv x t)

theorem reducedProfitFunctional_def (P : ProductionInventoryProblem) (x : ℝ → ℝ) :
    reducedProfitFunctional P x =
      ∫ t in (0 : ℝ)..P.T, reducedLagrangian P t (x t) (deriv x t) :=
  rfl

/-- Admissibility of a state-control pair `(x, u)` for linear breakability `\gamma = 1`:
`x` is `C^1`, satisfies `x(0) = 0` and `x(T) = 0`, obeys `\dot{x}(t) = u(t) - d(t) - b_1 x(t)` on
`[0, T]`, and maintains `x(t) \ge 0` and `u(t) \ge 0` on `[0, T]` (Equations (5)–(6)). -/
def IsAdmissibleTrajectory (P : ProductionInventoryProblem) (x u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 x ∧
  x 0 = 0 ∧
  x P.T = 0 ∧
  ∀ t ∈ Set.Icc (0 : ℝ) P.T,
    deriv x t = u t - demand P t - breakability P (x t) ∧ 0 ≤ x t ∧ 0 ≤ u t

theorem isAdmissibleTrajectory_iff
    (P : ProductionInventoryProblem) (x u : ℝ → ℝ) :
    IsAdmissibleTrajectory P x u ↔
      ContDiff ℝ 1 x ∧ x 0 = 0 ∧ x P.T = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) P.T,
        deriv x t = u t - demand P t - breakability P (x t) ∧ 0 ≤ x t ∧ 0 ≤ u t :=
  Iff.rfl

/-- Numerical input parameter set from Table 1 (Section 3.1), parameterized by the breakability
coefficient `b_1` (`b_1 = 0.02` in Section 3.1, `b_1 = 0.11` in Section 4, `b_1 = 0` in Model-1b).
-/
def benchmarkProblem (b1 : ℝ) : ProductionInventoryProblem where
  T := 12
  a := 3
  b := 0.2
  n := 1
  L := 40
  N := 60
  c10 := 0.7
  d1 := 7
  d2 := 4
  d3 := 2
  beta10 := 0.5
  p := 200
  s1 := 10
  s2 := 3
  b1 := b1
  gamma := 1

theorem benchmarkProblem_def (b1 : ℝ) :
    benchmarkProblem b1 = {
      T := 12, a := 3, b := 0.2, n := 1, L := 40, N := 60,
      c10 := 0.7, d1 := 7, d2 := 4, d3 := 2, beta10 := 0.5,
      p := 200, s1 := 10, s2 := 3, b1 := b1, gamma := 1
    } :=
  rfl

end Papers.arxiv_2006_01740
