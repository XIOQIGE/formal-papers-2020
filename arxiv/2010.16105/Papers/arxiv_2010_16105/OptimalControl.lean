module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Jiawei Wang, Qing Xu,
   Jianqiang Wang, Keqiang Li, "Mixed platoon control of automated and human-driven vehicles at
   a signalized intersection: dynamical analysis and optimal control", arXiv:2010.16105,
   https://arxiv.org/abs/2010.16105. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2010_16105.PlatoonModel
public import Papers.arxiv_2010_16105.PlatoonStateSpace
public import Papers.arxiv_2010_16105.TerminalVelocity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Mixed Platoon Optimal Control Formulation, Safety Constraints, and Feasibility

This module formalizes under standard Lean axioms the Bolza fuel-optimal control framework,
longitudinal safety and kinematic constraints, feasibility and terminal-relaxation dominance,
and calibrated OVM non-vacuity for a $1 + n$ mixed vehicle platoon at a signalized intersection:

1. **Terminal penalty, Akcelik fuel consumption, and Bolza cost**:
   - quadratic terminal penalty `platoonTerminalCost` and exact state-vector correspondence
     `stateVecTerminalCost_platoonStateVec`;
   - Akcelik drive power `akcelikDrivePower` and transient fuel consumption rate `akcelikFuelRate`
     together with exact idle-rate evaluation, global continuity via
     `akcelikFuelRate_eq_max_sq`, and calibrated empirical fuel parameters (`table1Alpha` through
     `table1D3`);
   - platoon fuel rate `platoonFuelRate`, closed-loop vehicle acceleration vector
     `platoonFullAccel`, and Bolza objective `platoonBolzaCost` matching `Dynamics.bolzaCost`.
2. **Upstream stop-line coordinates, safety/kinematic constraints, and feasibility**:
   - empirical simulation parameters (`table4SimStep` through `table4LObs`), upstream distance
     `stopLineDist`, safety headway constraint `IsSafePlatoonHeadwayOn`, velocity/acceleration
     bounds, relaxed and hard terminal stop-line constraints, and admissible/optimal trajectory
     predicates `IsFeasiblePlatoonTrajectory`, `IsHardFeasiblePlatoonTrajectory`, and
     `IsOptimalPlatoonTrajectory`;
   - terminal-relaxation monotonicity (`bolzaCost_optimal_relaxed_le_hard`), short-horizon
     hard-infeasibility vs. relaxed-feasibility separation
     (`hard_infeasible_and_relaxed_feasible_of_short_horizon`), and joint intended-domain
     non-vacuity for every platoon size $n \in \mathbb{N}$
     (`isFeasiblePlatoonTrajectory_table2_optimalEquilibrium`);
   - disproof of the reversed-sign headway constraint
     (`not_exists_nonneg_ovmEquilibrium_reversedHeadway`).

The ODE disproof of the `\arg\max` objective direction, benchmark PCC / PCC+ green-window
calculations, slacked mixed-platoon velocity window, 4-state event-triggered CAV switching law,
and ATTD nonnegativity are formalized in `Papers.arxiv_2010_16105.OptimalControlAlgorithm`.

## Main declarations

- `Papers.arxiv_2010_16105.platoonTerminalCost`,
  `Papers.arxiv_2010_16105.stateVecTerminalCost`,
  `Papers.arxiv_2010_16105.stateVecTerminalCost_platoonStateVec`,
  `Papers.arxiv_2010_16105.akcelikDrivePower`,
  `Papers.arxiv_2010_16105.akcelikFuelRate`,
  `Papers.arxiv_2010_16105.akcelikFuelRate_eq_max_sq`,
  `Papers.arxiv_2010_16105.akcelikFuelRate_continuous`,
  `Papers.arxiv_2010_16105.platoonFuelRate`,
  `Papers.arxiv_2010_16105.platoonFullAccel`,
  `Papers.arxiv_2010_16105.platoonBolzaCost`.
- `Papers.arxiv_2010_16105.stopLineDist`,
  `Papers.arxiv_2010_16105.IsSafePlatoonHeadwayOn`,
  `Papers.arxiv_2010_16105.IsReversedHeadwayConstraintOn`,
  `Papers.arxiv_2010_16105.not_exists_nonneg_ovmEquilibrium_reversedHeadway`,
  `Papers.arxiv_2010_16105.IsVelocityBoundedOn`,
  `Papers.arxiv_2010_16105.IsAccelerationBoundedOn`,
  `Papers.arxiv_2010_16105.IsRelaxedStopLineTerminal`,
  `Papers.arxiv_2010_16105.IsHardStopLineTerminal`,
  `Papers.arxiv_2010_16105.IsFeasiblePlatoonTrajectory`,
  `Papers.arxiv_2010_16105.IsHardFeasiblePlatoonTrajectory`,
  `Papers.arxiv_2010_16105.IsOptimalPlatoonTrajectory`,
  `Papers.arxiv_2010_16105.bolzaCost_optimal_relaxed_le_hard`,
  `Papers.arxiv_2010_16105.isFeasiblePlatoonTrajectory_table2_optimalEquilibrium`.

## Source correspondence

- `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`):
  - Section 3.3.1:
    - : `platoonBolzaCost`, `platoonBolzaCost_eq_bolzaCost`
    - : `platoonTerminalCost`, `stateVecTerminalCost`,
      `stateVecTerminalCost_platoonStateVec`
    - : `platoonFuelRate`, `platoonFuelRate_eq_cav_add_hdv`
    - , : `akcelikFuelRate`, `akcelikDrivePower`
    - : `table1Alpha`, `table1Beta1`, `table1Beta2`, `table1Mass`, `table1D1`,
      `table1D2`, `table1D3`
  - Section 3.3.3 & 3.3.4:
    - : `IsSafePlatoonHeadwayOn`,
      `IsReversedHeadwayConstraintOn`, `not_exists_nonneg_ovmEquilibrium_reversedHeadway`
    - : `IsVelocityBoundedOn`
    - : `IsAccelerationBoundedOn`
    - : `IsRelaxedStopLineTerminal`,
      `IsHardStopLineTerminal`
    - : `IsFeasiblePlatoonTrajectory`, `IsOptimalPlatoonTrajectory`
  - Table 4: `table4SimStep` through `table4LObs`.

## Formalization Notes

1. Equation (30) writes $x_i(t) - x_{i-1}(t) - L_{\mathrm{veh}}
   \ge d_{\mathrm{safe}}$, reversing the headway sign relative to Section 2.2 ($d_i(t) = x_{i-1}(t)
   - x_i(t)$): for $L_{\mathrm{veh}} > 0$ and $d_{\mathrm{safe}} \ge 0$, it forces negative
   inter-vehicle headway $d_i(t) \le -(L_{\mathrm{veh}} + d_{\mathrm{safe}}) < 0$, which excludes
   all nonnegative-speed OVM equilibria (`not_exists_nonneg_ovmEquilibrium_reversedHeadway`).
   `IsSafePlatoonHeadwayOn` repairs this to `headwayDist x i t - L_veh ≥ d_safe`.
2. Equation (33) writes $0 \le x_0(t_f) \le
   x_0^{\max}(t_f)$ while Figure 2 and Figure 4 place the stopping line at $x = 0$ with vehicles
   approaching from
   $x \le 0$ (`table2_shortHorizon_hard_and_literalTerminal_infeasible_and_relaxed_feasible`);
   `IsRelaxedStopLineTerminal` expresses this in upstream distance
   `stopLineDist pos = -pos ∈ [0, d0_max]`.
-/

public section

namespace Papers.arxiv_2010_16105

/-! ### 1. Terminal Penalty, Akcelik Fuel Consumption, Table 1 Parameters & Bolza Cost -/

/-- Quadratic terminal penalty
$\varphi(x_f, v_f) = \omega_1 (x_{f,0} - x_{\mathrm{tar}})^2 + \omega_2 \sum_{i=0}^{n}
(v_{f,i} - v^{\ast})^2$ penalizing leading-CAV stop-line position deviation and platoon-wide
velocity tracking error. -/
def platoonTerminalCost {n : ℕ} (ω₁ ω₂ x_tar v_star : ℝ)
    (x_f v_f : Fin (n + 1) → ℝ) : ℝ :=
  ω₁ * (x_f 0 - x_tar) ^ 2 + ω₂ * ∑ i : Fin (n + 1), (v_f i - v_star) ^ 2

/-- Definitional unfolding of `platoonTerminalCost`. -/
theorem platoonTerminalCost_def {n : ℕ} (ω₁ ω₂ x_tar v_star : ℝ) :
    platoonTerminalCost (n := n) ω₁ ω₂ x_tar v_star =
      fun x_f v_f ↦ ω₁ * (x_f 0 - x_tar) ^ 2 + ω₂ * ∑ i : Fin (n + 1), (v_f i - v_star) ^ 2 := by
  rfl

@[simp, grind =]
theorem platoonTerminalCost_apply {n : ℕ} (ω₁ ω₂ x_tar v_star : ℝ)
    (x_f v_f : Fin (n + 1) → ℝ) :
    platoonTerminalCost ω₁ ω₂ x_tar v_star x_f v_f =
      ω₁ * (x_f 0 - x_tar) ^ 2 + ω₂ * ∑ i : Fin (n + 1), (v_f i - v_star) ^ 2 := by rfl

/-- Terminal penalty evaluated directly on a lumped $(2n + 2)$-dimensional state vector
$X = [x_0, v_0, \tilde{d}_1, \tilde{v}_1, \ldots, \tilde{d}_n, \tilde{v}_n]^{\top}$. -/
def stateVecTerminalCost (n : ℕ) (ω₁ ω₂ x_tar v_star : ℝ) (X : Fin (2 * n + 2) → ℝ) : ℝ :=
  ω₁ * (X 0 - x_tar) ^ 2 +
    ω₂ * ((X 1 - v_star) ^ 2 + ∑ i : Fin n, X ⟨2 * i.val + 3, by omega⟩ ^ 2)

/-- Definitional unfolding of `stateVecTerminalCost`. -/
theorem stateVecTerminalCost_def (n : ℕ) (ω₁ ω₂ x_tar v_star : ℝ) :
    stateVecTerminalCost n ω₁ ω₂ x_tar v_star =
      fun X ↦ ω₁ * (X 0 - x_tar) ^ 2 +
        ω₂ * ((X 1 - v_star) ^ 2 + ∑ i : Fin n, X ⟨2 * i.val + 3, by omega⟩ ^ 2) := by rfl

@[simp, grind =]
theorem stateVecTerminalCost_apply (n : ℕ) (ω₁ ω₂ x_tar v_star : ℝ)
    (X : Fin (2 * n + 2) → ℝ) :
    stateVecTerminalCost n ω₁ ω₂ x_tar v_star X =
      ω₁ * (X 0 - x_tar) ^ 2 +
        ω₂ * ((X 1 - v_star) ^ 2 + ∑ i : Fin n, X ⟨2 * i.val + 3, by omega⟩ ^ 2) := by rfl

/-- Exact correspondence between `stateVecTerminalCost` evaluated on `platoonStateVec` and
`platoonTerminalCost` at terminal time $t_f$. -/
theorem stateVecTerminalCost_platoonStateVec {n : ℕ} (ω₁ ω₂ x_tar d_star v_star t_f : ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) :
    stateVecTerminalCost n ω₁ ω₂ x_tar v_star
      (platoonStateVec (x 0 t_f) (v 0 t_f)
        (fun i ↦ headwayError d_star (headwayDist x i t_f))
        (fun i ↦ velocityError v_star (v i.succ t_f))) =
      platoonTerminalCost ω₁ ω₂ x_tar v_star (fun i ↦ x i t_f) (fun i ↦ v i t_f) := by
  rw [stateVecTerminalCost_apply, platoonTerminalCost_apply, Fin.sum_univ_succ]
  simp only [platoonStateVec_zero, platoonStateVec_one, platoonStateVec_odd, velocityError_apply]

/-- Nonnegativity of `platoonTerminalCost` for nonnegative penalty weights $\omega_1, \omega_2 \ge
0$. -/
theorem platoonTerminalCost_nonneg {n : ℕ} {ω₁ ω₂ : ℝ} (h₁ : 0 ≤ ω₁) (h₂ : 0 ≤ ω₂)
    (x_tar v_star : ℝ) (x_f v_f : Fin (n + 1) → ℝ) :
    0 ≤ platoonTerminalCost ω₁ ω₂ x_tar v_star x_f v_f := by
  rw [platoonTerminalCost_apply]
  have hsum : 0 ≤ ∑ i : Fin (n + 1), (v_f i - v_star) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Vanishing characterization of `platoonTerminalCost` for strictly positive weights $\omega_1,
\omega_2 > 0$: the terminal penalty equals zero if and only if $x_{f,0} = x_{\mathrm{tar}}$ and
$v_{f,i} = v^{\ast}$ for all $i$. -/
theorem platoonTerminalCost_eq_zero_iff {n : ℕ} {ω₁ ω₂ : ℝ} (h₁ : 0 < ω₁) (h₂ : 0 < ω₂)
    (x_tar v_star : ℝ) (x_f v_f : Fin (n + 1) → ℝ) :
    platoonTerminalCost ω₁ ω₂ x_tar v_star x_f v_f = 0 ↔
      x_f 0 = x_tar ∧ ∀ i : Fin (n + 1), v_f i = v_star := by
  rw [platoonTerminalCost_apply]
  have hterm₁ : 0 ≤ ω₁ * (x_f 0 - x_tar) ^ 2 := mul_nonneg h₁.le (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), (v_f i - v_star) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm₂ : 0 ≤ ω₂ * ∑ i : Fin (n + 1), (v_f i - v_star) ^ 2 := mul_nonneg h₂.le hsum_nn
  constructor
  · intro hz
    have hz₁ : ω₁ * (x_f 0 - x_tar) ^ 2 = 0 := by linarith
    have hz₂ : ω₂ * ∑ i : Fin (n + 1), (v_f i - v_star) ^ 2 = 0 := by linarith
    have hx : x_f 0 = x_tar := by
      rcases mul_eq_zero.mp hz₁ with hω | hsq
      · exact absurd hω h₁.ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hsum_z : ∑ i : Fin (n + 1), (v_f i - v_star) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hz₂ with hω | hsum
      · exact absurd hω h₂.ne'
      · exact hsum
    have hv : ∀ i : Fin (n + 1), v_f i = v_star := by
      intro i
      have hi : (v_f i - v_star) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum_z i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    exact ⟨hx, hv⟩
  · rintro ⟨hx, hv⟩
    simp [hx, hv]

/-- Akcelik tractive drive power $P_T(v, a) = \max\{0, d_1 v + d_2 v^2 + d_3 v^3 + m a v\}$. -/
def akcelikDrivePower (m d₁ d₂ d₃ v a : ℝ) : ℝ :=
  max 0 (d₁ * v + d₂ * v ^ 2 + d₃ * v ^ 3 + m * a * v)

/-- Function-level unfolding of `akcelikDrivePower`. -/
theorem akcelikDrivePower_def (m d₁ d₂ d₃ : ℝ) :
    akcelikDrivePower m d₁ d₂ d₃ =
      fun v a ↦ max 0 (d₁ * v + d₂ * v ^ 2 + d₃ * v ^ 3 + m * a * v) := by rfl

@[simp, grind =]
theorem akcelikDrivePower_apply (m d₁ d₂ d₃ v a : ℝ) :
    akcelikDrivePower m d₁ d₂ d₃ v a =
      max 0 (d₁ * v + d₂ * v ^ 2 + d₃ * v ^ 3 + m * a * v) := by rfl

/-- Nonnegativity of `akcelikDrivePower`. -/
theorem akcelikDrivePower_nonneg (m d₁ d₂ d₃ v a : ℝ) :
    0 ≤ akcelikDrivePower m d₁ d₂ d₃ v a :=
  le_max_left 0 _

/-- At zero speed $v = 0$, the Akcelik tractive drive power vanishes identically. -/
@[grind =]
theorem akcelikDrivePower_zero_velocity (m d₁ d₂ d₃ a : ℝ) :
    akcelikDrivePower m d₁ d₂ d₃ 0 a = 0 := by
  simp [akcelikDrivePower_apply]

/-- Joint continuity of `(v, a) ↦ akcelikDrivePower m d₁ d₂ d₃ v a` on $\mathbb{R} \times
\mathbb{R}$. -/
theorem akcelikDrivePower_continuous (m d₁ d₂ d₃ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ akcelikDrivePower m d₁ d₂ d₃ p.1 p.2) := by
  have hpoly : Continuous (fun p : ℝ × ℝ ↦
      d₁ * p.1 + d₂ * p.1 ^ 2 + d₃ * p.1 ^ 3 + m * p.2 * p.1) := by fun_prop
  simpa [akcelikDrivePower_apply] using continuous_const.max hpoly

/-- Akcelik transient fuel consumption rate
$G(v, a) = \alpha + \beta_1 P_T(v, a) + (\beta_2 m a^2 v)_{a > 0}$. -/
noncomputable def akcelikFuelRate (α β₁ β₂ m d₁ d₂ d₃ v a : ℝ) : ℝ :=
  α + β₁ * akcelikDrivePower m d₁ d₂ d₃ v a + if 0 < a then β₂ * m * a ^ 2 * v else 0

/-- Function-level unfolding of `akcelikFuelRate`. -/
theorem akcelikFuelRate_def (α β₁ β₂ m d₁ d₂ d₃ : ℝ) :
    akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ =
      fun v a ↦ α + β₁ * akcelikDrivePower m d₁ d₂ d₃ v a +
        if 0 < a then β₂ * m * a ^ 2 * v else 0 := by rfl

@[simp, grind =]
theorem akcelikFuelRate_apply (α β₁ β₂ m d₁ d₂ d₃ v a : ℝ) :
    akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ v a =
      α + β₁ * akcelikDrivePower m d₁ d₂ d₃ v a +
        if 0 < a then β₂ * m * a ^ 2 * v else 0 := by rfl

/-- Exact positive-part square reformulation of `akcelikFuelRate`:
`(if 0 < a then β₂ * m * a ^ 2 * v else 0) = β₂ * m * (max 0 a) ^ 2 * v`, valid globally on all
of $\mathbb{R} \times \mathbb{R}$. -/
theorem akcelikFuelRate_eq_max_sq (α β₁ β₂ m d₁ d₂ d₃ v a : ℝ) :
    akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ v a =
      α + β₁ * akcelikDrivePower m d₁ d₂ d₃ v a + β₂ * m * (max 0 a) ^ 2 * v := by
  rw [akcelikFuelRate_apply]
  split_ifs with ha
  · rw [max_eq_right ha.le]
  · rw [max_eq_left (not_lt.mp ha)]
    ring

/-- At zero speed $v = 0$, the Akcelik fuel consumption rate reduces exactly to the idle rate
$\alpha$. -/
@[grind =]
theorem akcelikFuelRate_zero_velocity (α β₁ β₂ m d₁ d₂ d₃ a : ℝ) :
    akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ 0 a = α := by
  rw [akcelikFuelRate_eq_max_sq, akcelikDrivePower_zero_velocity]
  ring

/-- Along any idling interval where $v(t) = 0$ on `Set.uIcc t₁ t₂`, the integrated Akcelik fuel
consumption equals $(t_2 - t_1) \alpha$. -/
theorem integral_akcelikFuelRate_idling (α β₁ β₂ m d₁ d₂ d₃ t₁ t₂ : ℝ)
    {v a : ℝ → ℝ} (hv : ∀ t ∈ Set.uIcc t₁ t₂, v t = 0) :
    ∫ t in t₁..t₂, akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (v t) (a t) = (t₂ - t₁) * α := by
  have hcongr : Set.EqOn
      (fun t ↦ akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (v t) (a t)) (fun _ ↦ α) (Set.uIcc t₁ t₂) :=
    fun t ht ↦ by simp [hv t ht]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]

/-- The Akcelik fuel rate is bounded below by the idle rate $\alpha$ whenever $\beta_1, \beta_2, m,
v \ge 0$. -/
theorem akcelikFuelRate_ge_idle {β₁ β₂ m v : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hm : 0 ≤ m) (hv : 0 ≤ v) (α d₁ d₂ d₃ a : ℝ) :
    α ≤ akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ v a := by
  rw [akcelikFuelRate_eq_max_sq]
  have hp : 0 ≤ akcelikDrivePower m d₁ d₂ d₃ v a := akcelikDrivePower_nonneg m d₁ d₂ d₃ v a
  have h1 : 0 ≤ β₁ * akcelikDrivePower m d₁ d₂ d₃ v a := mul_nonneg hβ₁ hp
  have h2 : 0 ≤ β₂ * m * (max 0 a) ^ 2 * v := by positivity
  linarith

/-- Strict positivity of `akcelikFuelRate` when $\alpha > 0$ and $\beta_1, \beta_2, m, v \ge 0$. -/
theorem akcelikFuelRate_pos {α β₁ β₂ m v : ℝ}
    (hα : 0 < α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hm : 0 ≤ m) (hv : 0 ≤ v) (d₁ d₂ d₃ a : ℝ) :
    0 < akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ v a :=
  lt_of_lt_of_le hα (akcelikFuelRate_ge_idle hβ₁ hβ₂ hm hv α d₁ d₂ d₃ a)

/-- Unconditional joint continuity of `(v, a) ↦ akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ v a` on all
of $\mathbb{R} \times \mathbb{R}$, proved via `akcelikFuelRate_eq_max_sq`. -/
theorem akcelikFuelRate_continuous (α β₁ β₂ m d₁ d₂ d₃ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ p.1 p.2) =
      fun p : ℝ × ℝ ↦ α + β₁ * akcelikDrivePower m d₁ d₂ d₃ p.1 p.2 +
        β₂ * m * (max 0 p.2) ^ 2 * p.1 := by
    ext ⟨v, a⟩
    exact akcelikFuelRate_eq_max_sq α β₁ β₂ m d₁ d₂ d₃ v a
  rw [hfun]
  have hp : Continuous (fun p : ℝ × ℝ ↦ akcelikDrivePower m d₁ d₂ d₃ p.1 p.2) :=
    akcelikDrivePower_continuous m d₁ d₂ d₃
  have hmax : Continuous (fun p : ℝ × ℝ ↦ max (0 : ℝ) p.2) :=
    continuous_const.max continuous_snd
  fun_prop

/-- Total instantaneous fuel consumption rate of a $1 + n$ mixed platoon,
$L(v, a) = \sum_{i=0}^{n} G_i(v_i, a_i)$. -/
noncomputable def platoonFuelRate {n : ℕ} (α β₁ β₂ m d₁ d₂ d₃ : ℝ)
    (v a : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (v i) (a i)

/-- Function-level unfolding of `platoonFuelRate`. -/
theorem platoonFuelRate_def {n : ℕ} (α β₁ β₂ m d₁ d₂ d₃ : ℝ) :
    platoonFuelRate (n := n) α β₁ β₂ m d₁ d₂ d₃ =
      fun v a ↦ ∑ i : Fin (n + 1), akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (v i) (a i) := by rfl

@[simp, grind =]
theorem platoonFuelRate_apply {n : ℕ} (α β₁ β₂ m d₁ d₂ d₃ : ℝ) (v a : Fin (n + 1) → ℝ) :
    platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ v a =
      ∑ i : Fin (n + 1), akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (v i) (a i) := by rfl

/-- Decomposition of `platoonFuelRate` into leading CAV fuel consumption $G_0$ and following HDV
fuel consumption $\sum_{i=1}^{n} G_i$. -/
theorem platoonFuelRate_eq_cav_add_hdv {n : ℕ} (α β₁ β₂ m d₁ d₂ d₃ : ℝ)
    (v a : Fin (n + 1) → ℝ) :
    platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ v a =
      akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (v 0) (a 0) +
        ∑ i : Fin n, akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (v i.succ) (a i.succ) := by
  rw [platoonFuelRate_apply, Fin.sum_univ_succ]

/-- Lower bound $(n + 1)\alpha \le L(v, a)$ for `platoonFuelRate` when $\beta_1, \beta_2, m \ge 0$
and $v_i \ge 0$ for all $i$. -/
theorem platoonFuelRate_ge_idle {n : ℕ} {β₁ β₂ m : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hm : 0 ≤ m) {v : Fin (n + 1) → ℝ}
    (hv : ∀ i : Fin (n + 1), 0 ≤ v i) (α d₁ d₂ d₃ : ℝ) (a : Fin (n + 1) → ℝ) :
    (n + 1 : ℝ) * α ≤ platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ v a := by
  rw [platoonFuelRate_apply]
  have hsum : ∑ _i : Fin (n + 1), α ≤
      ∑ i : Fin (n + 1), akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (v i) (a i) :=
    Finset.sum_le_sum fun i _ ↦ akcelikFuelRate_ge_idle hβ₁ hβ₂ hm (hv i) α d₁ d₂ d₃ (a i)
  simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
    hsum

/-- Joint continuity of `(v, a) ↦ platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ v a`. -/
theorem platoonFuelRate_continuous (n : ℕ) (α β₁ β₂ m d₁ d₂ d₃ : ℝ) :
    Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
      platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ p.1 p.2) := by
  have hfun : (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
      platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ p.1 p.2) =
      fun p ↦ ∑ i : Fin (n + 1), akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (p.1 i) (p.2 i) := rfl
  rw [hfun]
  have hpair : ∀ i : Fin (n + 1),
      Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ (p.1 i, p.2 i)) := fun i ↦
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (akcelikFuelRate_continuous α β₁ β₂ m d₁ d₂ d₃).comp (hpair i)

/-- Calibrated empirical Akcelik idle fuel rate $\alpha = 0.666\,\mathrm{ml/s}$. -/
noncomputable def table1Alpha : ℝ := 666 / 1000
theorem table1Alpha_def : table1Alpha = 666 / 1000 := by rfl

/-- Calibrated empirical Akcelik tractive power coefficient $\beta_1 = 0.072$. -/
noncomputable def table1Beta1 : ℝ := 72 / 1000
theorem table1Beta1_def : table1Beta1 = 72 / 1000 := by rfl

/-- Calibrated empirical Akcelik acceleration power coefficient $\beta_2 = 0.0344$. -/
noncomputable def table1Beta2 : ℝ := 344 / 10000
theorem table1Beta2_def : table1Beta2 = 344 / 10000 := by rfl

/-- Calibrated empirical Akcelik vehicle mass $m = 1680\,\mathrm{kg}$. -/
def table1Mass : ℝ := 1680
theorem table1Mass_def : table1Mass = 1680 := by rfl

/-- Calibrated empirical Akcelik rolling resistance parameter $d_1 = 0.269$. -/
noncomputable def table1D1 : ℝ := 269 / 1000
theorem table1D1_def : table1D1 = 269 / 1000 := by rfl

/-- Calibrated empirical Akcelik quadratic drag parameter $d_2 = 0.0171$. -/
noncomputable def table1D2 : ℝ := 171 / 10000
theorem table1D2_def : table1D2 = 171 / 10000 := by rfl

/-- Calibrated empirical Akcelik aerodynamic cubic drag parameter $d_3 = 0.000672$. -/
noncomputable def table1D3 : ℝ := 672 / 1000000
theorem table1D3_def : table1D3 = 672 / 1000000 := by rfl

@[simp] theorem table1Alpha_pos : 0 < table1Alpha := by norm_num [table1Alpha]
@[simp] theorem table1Beta1_pos : 0 < table1Beta1 := by norm_num [table1Beta1]
@[simp] theorem table1Beta2_pos : 0 < table1Beta2 := by norm_num [table1Beta2]
@[simp] theorem table1Mass_pos : 0 < table1Mass := by norm_num [table1Mass]
@[simp] theorem table1D1_pos : 0 < table1D1 := by norm_num [table1D1]
@[simp] theorem table1D2_pos : 0 < table1D2 := by norm_num [table1D2]
@[simp] theorem table1D3_pos : 0 < table1D3 := by norm_num [table1D3]

/-- Closed-loop acceleration vector of all $1 + n$ vehicles under leading CAV control $u$ and
car-following law $F$: $a_0(t) = u(t)$ and
$a_{j+1}(t) = F(d_{j+1}(t), \dot{d}_{j+1}(t), v_{j+1}(t))$. -/
def platoonFullAccel {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ) (x v : Fin (n + 1) → ℝ → ℝ)
    (u : ℝ → ℝ) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  Fin.cases (u t) (fun j ↦ F (headwayDist x j t) (relVelocity v j t) (v j.succ t)) i

/-- Definitional unfolding of `platoonFullAccel`. -/
theorem platoonFullAccel_def {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ) (x v : Fin (n + 1) → ℝ → ℝ)
    (u : ℝ → ℝ) :
    platoonFullAccel F x v u =
      fun i t ↦ Fin.cases (u t)
        (fun j ↦ F (headwayDist x j t) (relVelocity v j t) (v j.succ t)) i := by rfl

@[simp, grind =]
theorem platoonFullAccel_zero {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ) (x v : Fin (n + 1) → ℝ → ℝ)
    (u : ℝ → ℝ) (t : ℝ) :
    platoonFullAccel F x v u 0 t = u t := by rfl

@[simp, grind =]
theorem platoonFullAccel_succ {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ) (x v : Fin (n + 1) → ℝ → ℝ)
    (u : ℝ → ℝ) (j : Fin n) (t : ℝ) :
    platoonFullAccel F x v u j.succ t =
      F (headwayDist x j t) (relVelocity v j t) (v j.succ t) := by rfl

/-- Bolza objective functional
$J = \varphi(x(t_f), v(t_f)) + \int_{t_0}^{t_f} L(v(t), a(t))\,\mathrm{d}t$ expressed directly
via `Dynamics.bolzaCost`. -/
noncomputable def platoonBolzaCost {n : ℕ} (ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f : ℝ)
    (x v a : Fin (n + 1) → ℝ → ℝ) : ℝ :=
  Dynamics.bolzaCost
    (fun _ s _ ↦ platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ s.2.1 s.2.2)
    (fun s ↦ platoonTerminalCost ω₁ ω₂ x_tar v_star s.1 s.2.1)
    t₀ t_f (fun t ↦ (fun i ↦ x i t, fun i ↦ v i t, fun i ↦ a i t)) (fun _ ↦ (0 : ℝ))

/-- Definitional unfolding of `platoonBolzaCost` as terminal cost plus interval integral of
`platoonFuelRate`. -/
theorem platoonBolzaCost_def {n : ℕ} (ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f : ℝ)
    (x v a : Fin (n + 1) → ℝ → ℝ) :
    platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x v a =
      platoonTerminalCost ω₁ ω₂ x_tar v_star (fun i ↦ x i t_f) (fun i ↦ v i t_f) +
        ∫ t in t₀..t_f, platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ (fun i ↦ v i t) (fun i ↦ a i t) := by
  simp only [platoonBolzaCost, Dynamics.bolzaCost_apply]
  ring

@[simp, grind =]
theorem platoonBolzaCost_apply {n : ℕ} (ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f : ℝ)
    (x v a : Fin (n + 1) → ℝ → ℝ) :
    platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x v a =
      platoonTerminalCost ω₁ ω₂ x_tar v_star (fun i ↦ x i t_f) (fun i ↦ v i t_f) +
        ∫ t in t₀..t_f, platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ (fun i ↦ v i t) (fun i ↦ a i t) :=
  platoonBolzaCost_def ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x v a

/-- Exact `Dynamics.bolzaCost` representation lemma for `platoonBolzaCost`. -/
theorem platoonBolzaCost_eq_bolzaCost {n : ℕ}
    (ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f : ℝ) (x v a : Fin (n + 1) → ℝ → ℝ) :
    platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x v a =
      Dynamics.bolzaCost
        (fun _ s _ ↦ platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ s.2.1 s.2.2)
        (fun s ↦ platoonTerminalCost ω₁ ω₂ x_tar v_star s.1 s.2.1)
        t₀ t_f (fun t ↦ (fun i ↦ x i t, fun i ↦ v i t, fun i ↦ a i t)) (fun _ ↦ (0 : ℝ)) := by
  rfl

/-- Lower bound on `platoonBolzaCost` combining terminal penalty and integrated idle fuel cost
$(t_f - t_0)(n + 1)\alpha$ over $[t_0, t_f]$. -/
theorem platoonBolzaCost_ge_terminal_add_idle {n : ℕ}
    {ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f : ℝ}
    {x v a : Fin (n + 1) → ℝ → ℝ}
    (ht : t₀ ≤ t_f) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hm : 0 ≤ m)
    (hv : ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin (n + 1), 0 ≤ v i t)
    (hint : IntervalIntegrable
      (fun t ↦ platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ (fun i ↦ v i t) (fun i ↦ a i t))
      MeasureTheory.volume t₀ t_f) :
    platoonTerminalCost ω₁ ω₂ x_tar v_star (fun i ↦ x i t_f) (fun i ↦ v i t_f) +
        (t_f - t₀) * ((n + 1 : ℝ) * α) ≤
      platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x v a := by
  rw [platoonBolzaCost_apply]
  have hidle : ∫ _t in t₀..t_f, ((n + 1 : ℝ) * α) = (t_f - t₀) * ((n + 1 : ℝ) * α) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hmono : ∫ _t in t₀..t_f, ((n + 1 : ℝ) * α) ≤
      ∫ t in t₀..t_f, platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ (fun i ↦ v i t) (fun i ↦ a i t) :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const hint fun t htm ↦
      platoonFuelRate_ge_idle hβ₁ hβ₂ hm (hv t htm) α d₁ d₂ d₃ (fun i ↦ a i t)
  linarith

/-- Nonnegativity of `platoonBolzaCost` under nonnegative penalty weights, fuel parameters,
nonnegative speeds on $[t_0, t_f]$, and $t_0 \le t_f$. -/
theorem platoonBolzaCost_nonneg {n : ℕ}
    {ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f : ℝ}
    {x v a : Fin (n + 1) → ℝ → ℝ}
    (ht : t₀ ≤ t_f) (h₁ : 0 ≤ ω₁) (h₂ : 0 ≤ ω₂)
    (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hm : 0 ≤ m)
    (hv : ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin (n + 1), 0 ≤ v i t) :
    0 ≤ platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x v a := by
  rw [platoonBolzaCost_apply]
  have hterm : 0 ≤ platoonTerminalCost ω₁ ω₂ x_tar v_star (fun i ↦ x i t_f) (fun i ↦ v i t_f) :=
    platoonTerminalCost_nonneg h₁ h₂ x_tar v_star _ _
  have hint_nn : 0 ≤ ∫ t in t₀..t_f,
      platoonFuelRate α β₁ β₂ m d₁ d₂ d₃ (fun i ↦ v i t) (fun i ↦ a i t) := by
    refine intervalIntegral.integral_nonneg ht fun t htm ↦ ?_
    have hidle : 0 ≤ (n + 1 : ℝ) * α := by positivity
    exact hidle.trans (platoonFuelRate_ge_idle hβ₁ hβ₂ hm (hv t htm) α d₁ d₂ d₃ _)
  linarith

/-! ### 2. Upstream Stop-Line Distance, Constraints, Optimal Control & Disproofs/Repairs -/

/-- Simulation step $T_s = 0.1\,\mathrm{s}$. -/
noncomputable def table4SimStep : ℝ := 1 / 10
theorem table4SimStep_def : table4SimStep = 1 / 10 := by rfl

/-- Maximum vehicle acceleration $a_{\max} = 3\,\mathrm{m/s}^2$. -/
def table4AMax : ℝ := 3
theorem table4AMax_def : table4AMax = 3 := by rfl

/-- Minimum vehicle acceleration $a_{\min} = -6\,\mathrm{m/s}^2$. -/
def table4AMin : ℝ := -6
theorem table4AMin_def : table4AMin = -6 := by rfl

/-- Terminal position penalty weight $\omega_1 = 10^5$. -/
def table4Omega1 : ℝ := 100000
theorem table4Omega1_def : table4Omega1 = 100000 := by rfl

/-- Terminal velocity penalty weight $\omega_2 = 10^4$. -/
def table4Omega2 : ℝ := 10000
theorem table4Omega2_def : table4Omega2 = 10000 := by rfl

/-- Maximum allowed velocity $v_{\max} = 15\,\mathrm{m/s}$. -/
def table4VMax : ℝ := 15
theorem table4VMax_def : table4VMax = 15 := by rfl

/-- Minimum allowed velocity $v_{\min} = 0\,\mathrm{m/s}$. -/
def table4VMin : ℝ := 0
theorem table4VMin_def : table4VMin = 0 := by rfl

/-- Control zone length $L_{\mathrm{ctrl}} = 300\,\mathrm{m}$. -/
def table4LCtrl : ℝ := 300
theorem table4LCtrl_def : table4LCtrl = 300 := by rfl

/-- Observation zone length $L_{\mathrm{obs}} = 500\,\mathrm{m}$. -/
def table4LObs : ℝ := 500
theorem table4LObs_def : table4LObs = 500 := by rfl

@[simp] theorem table4SimStep_pos : 0 < table4SimStep := by norm_num [table4SimStep]
@[simp] theorem table4AMax_pos : 0 < table4AMax := by norm_num [table4AMax]
@[simp] theorem table4AMin_neg : table4AMin < 0 := by norm_num [table4AMin]
@[simp] theorem table4Omega1_pos : 0 < table4Omega1 := by norm_num [table4Omega1]
@[simp] theorem table4Omega2_pos : 0 < table4Omega2 := by norm_num [table4Omega2]
@[simp] theorem table4VMax_pos : 0 < table4VMax := by norm_num [table4VMax]
@[simp] theorem table4VMin_eq_zero : table4VMin = 0 := by rw [table4VMin_def]
@[simp] theorem table4LCtrl_pos : 0 < table4LCtrl := by norm_num [table4LCtrl]
@[simp] theorem table4LObs_pos : 0 < table4LObs := by norm_num [table4LObs]

/-- The calibrated empirical OVM optimal equilibrium velocity $v^{\ast} \in (12, 13)$ is strictly
below the maximum speed limit $v_{\max} = 15\,\mathrm{m/s}$. -/
theorem table2OptimalVelocity_lt_table4VMax : table2OptimalVelocity < table4VMax := by
  have hv := table2OptimalVelocity_mem_Ioo_twelve_thirteen
  rw [table4VMax_def]
  linarith [hv.2]

/-- Upstream distance from longitudinal coordinate `pos` to the stopping line at $x = 0$:
`stopLineDist pos = -pos`. -/
def stopLineDist (pos : ℝ) : ℝ := -pos

/-- Function-level unfolding of `stopLineDist`. -/
theorem stopLineDist_def : stopLineDist = fun pos ↦ -pos := by rfl

@[simp, grind =]
theorem stopLineDist_apply (pos : ℝ) : stopLineDist pos = -pos := by rfl

/-- In upstream stop-line coordinates, the difference `stopLineDist (x i.succ t) -
stopLineDist (x i.castSucc t)` equals the inter-vehicle headway `headwayDist x i t`. -/
theorem stopLineDist_sub_stopLineDist_eq_headwayDist {n : ℕ} (x : Fin (n + 1) → ℝ → ℝ)
    (i : Fin n) (t : ℝ) :
    stopLineDist (x i.succ t) - stopLineDist (x i.castSucc t) = headwayDist x i t := by
  simp only [stopLineDist_apply, headwayDist_apply]
  ring

/-- Repaired inter-vehicle safety spacing constraint on $[t_0, t_f]$: for every $t \in [t_0, t_f]$
and every follower $i$, `d_safe ≤ headwayDist x i t - L_veh`. -/
def IsSafePlatoonHeadwayOn {n : ℕ} (L_veh d_safe t₀ t_f : ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin n, d_safe ≤ headwayDist x i t - L_veh

/-- Definitional unfolding of `IsSafePlatoonHeadwayOn`. -/
theorem isSafePlatoonHeadwayOn_def {n : ℕ} (L_veh d_safe t₀ t_f : ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    IsSafePlatoonHeadwayOn L_veh d_safe t₀ t_f x =
      (∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin n, d_safe ≤ headwayDist x i t - L_veh) := by rfl

@[simp, grind =]
theorem isSafePlatoonHeadwayOn_iff {n : ℕ} (L_veh d_safe t₀ t_f : ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    IsSafePlatoonHeadwayOn L_veh d_safe t₀ t_f x ↔
      ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin n, d_safe ≤ headwayDist x i t - L_veh := by rfl

/-- Upstream-distance formulation of `IsSafePlatoonHeadwayOn`. -/
theorem isSafePlatoonHeadwayOn_iff_stopLineDist {n : ℕ} (L_veh d_safe t₀ t_f : ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    IsSafePlatoonHeadwayOn L_veh d_safe t₀ t_f x ↔
      ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin n,
        d_safe ≤ stopLineDist (x i.succ t) - stopLineDist (x i.castSucc t) - L_veh := by
  simp only [isSafePlatoonHeadwayOn_iff, stopLineDist_sub_stopLineDist_eq_headwayDist]

/-- Literal reversed-sign spacing expression $x_i(t) - x_{i-1}(t) - L_{\mathrm{veh}} \ge
d_{\mathrm{safe}}$. -/
def IsReversedHeadwayConstraintOn {n : ℕ} (L_veh d_safe t₀ t_f : ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin n, d_safe ≤ x i.succ t - x i.castSucc t - L_veh

/-- Definitional unfolding of `IsReversedHeadwayConstraintOn`. -/
theorem isReversedHeadwayConstraintOn_def {n : ℕ} (L_veh d_safe t₀ t_f : ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    IsReversedHeadwayConstraintOn L_veh d_safe t₀ t_f x =
      (∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin n, d_safe ≤ x i.succ t - x i.castSucc t - L_veh) := by
  rfl

@[simp, grind =]
theorem isReversedHeadwayConstraintOn_iff {n : ℕ} (L_veh d_safe t₀ t_f : ℝ)
    (x : Fin (n + 1) → ℝ → ℝ) :
    IsReversedHeadwayConstraintOn L_veh d_safe t₀ t_f x ↔
      ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin n, d_safe ≤ x i.succ t - x i.castSucc t - L_veh := by rfl

/-- On any nonempty time horizon $t_0 \le t_f$ and platoon with $n \ge 1$, the literal
reversed-sign constraint with $L_{\mathrm{veh}} > 0$ and $d_{\mathrm{safe}} \ge 0$ forces the
first follower's headway at $t_0$ to satisfy `headwayDist x ⟨0, hn⟩ t₀ ≤ -(L_veh + d_safe) < 0`. -/
theorem headwayDist_neg_of_isReversedHeadwayConstraintOn {n : ℕ} (hn : 1 ≤ n)
    {L_veh d_safe t₀ t_f : ℝ} (ht : t₀ ≤ t_f) (hL : 0 < L_veh) (hd : 0 ≤ d_safe)
    {x : Fin (n + 1) → ℝ → ℝ} (hrev : IsReversedHeadwayConstraintOn L_veh d_safe t₀ t_f x) :
    headwayDist x ⟨0, hn⟩ t₀ ≤ -(L_veh + d_safe) ∧ headwayDist x ⟨0, hn⟩ t₀ < 0 := by
  have h := hrev t₀ ⟨le_rfl, ht⟩ ⟨0, hn⟩
  rw [headwayDist_apply]
  constructor <;> linarith

/-- Under the calibrated empirical OVM parameters, any trajectory satisfying
`IsReversedHeadwayConstraintOn table2Lveh d_safe t₀ t_f x` with $n \ge 1$, $t_0 \le t_f$, and
$d_{\mathrm{safe}} \ge 0$ has strictly negative OVM desired velocity at $t_0$. -/
theorem ovmDesiredVelocity_table2_neg_of_isReversedHeadwayConstraintOn {n : ℕ} (hn : 1 ≤ n)
    {d_safe t₀ t_f : ℝ} (ht : t₀ ≤ t_f) (hd : 0 ≤ d_safe) {x : Fin (n + 1) → ℝ → ℝ}
    (hrev : IsReversedHeadwayConstraintOn table2Lveh d_safe t₀ t_f x) :
    ovmDesiredVelocity table2V1 table2V2 table2C1 table2C2 table2Lveh
      (headwayDist x ⟨0, hn⟩ t₀) < 0 := by
  have hhd := (headwayDist_neg_of_isReversedHeadwayConstraintOn hn ht table2Lveh_pos hd hrev).2
  have harg : table2C1 * (headwayDist x ⟨0, hn⟩ t₀ - table2Lveh) - table2C2 <
      -(table2C1 * table2Lveh + table2C2) := by
    have := table2C1_pos
    nlinarith
  have htanh_lt : Real.tanh (table2C1 * (headwayDist x ⟨0, hn⟩ t₀ - table2Lveh) - table2C2) <
      Real.tanh (-(table2C1 * table2Lveh + table2C2)) :=
    Real.tanh_strictMono harg
  have hbound_arg : (3 / 2 : ℝ) < table2C1 * table2Lveh + table2C2 := by
    rw [table2C1_def, table2Lveh_def, table2C2_def]
    norm_num
  have h13_mem : (1 / 3 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have h35_mem : (3 / 5 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have h13_le : Real.artanh (1 / 3 : ℝ) ≤ 3 / 8 := by
    have h := Real.artanh_le_self_div_one_sub_sq (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    linarith [show (1 / 3 : ℝ) / (1 - (1 / 3 : ℝ) ^ 2) = 3 / 8 by norm_num]
  have h_double1 : Real.artanh (1 / 3 : ℝ) + Real.artanh (1 / 3 : ℝ) = Real.artanh (3 / 5) := by
    rw [Real.artanh_add h13_mem h13_mem]
    congr 1
    norm_num
  have h_double2 : Real.artanh (3 / 5 : ℝ) + Real.artanh (3 / 5 : ℝ) = Real.artanh (15 / 17) := by
    rw [Real.artanh_add h35_mem h35_mem]
    congr 1
    norm_num
  have h_art_1517 : Real.artanh (15 / 17 : ℝ) ≤ 3 / 2 := by linarith
  have h_art_675 : Real.artanh (675 / 791 : ℝ) < Real.artanh (15 / 17 : ℝ) :=
    Real.artanh_lt_artanh (by norm_num) (by norm_num) (by norm_num)
  have h_lt_tanh : (675 / 791 : ℝ) < Real.tanh (table2C1 * table2Lveh + table2C2) := by
    have hlt_art : Real.artanh (675 / 791 : ℝ) < table2C1 * table2Lveh + table2C2 := by linarith
    have htanh_art := Real.tanh_strictMono hlt_art
    rwa [Real.tanh_artanh (by constructor <;> norm_num)] at htanh_art
  rw [Real.tanh_neg] at htanh_lt
  have h_tanh_neg : Real.tanh (table2C1 * (headwayDist x ⟨0, hn⟩ t₀ - table2Lveh) - table2C2) <
      -(675 / 791 : ℝ) := by linarith
  rw [ovmDesiredVelocity_apply]
  have h_prod : table2V1 + table2V2 * (-(675 / 791 : ℝ)) = 0 := by
    rw [table2V1_def, table2V2_def]
    norm_num
  nlinarith [table2V2_pos]

/-- Disproof of the literal reversed-sign spacing constraint: for every $n \ge 1$, every horizon
$t_0 \le t_f$, and every $d_{\mathrm{safe}} \ge 0$, no uniform-flow OVM equilibrium at a
nonnegative speed $v^{\ast} \ge 0$ can satisfy `IsReversedHeadwayConstraintOn table2Lveh d_safe
t₀ t_f` with `headwayDist x ⟨0, hn⟩ t₀ = d_star`. -/
theorem not_exists_nonneg_ovmEquilibrium_reversedHeadway {n : ℕ} (hn : 1 ≤ n)
    {d_safe t₀ t_f : ℝ} (ht : t₀ ≤ t_f) (hd : 0 ≤ d_safe) :
    ¬ ∃ (d_star v_star : ℝ) (x : Fin (n + 1) → ℝ → ℝ),
        0 ≤ v_star ∧
        IsCarFollowingEquilibrium
          (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh)
          d_star v_star ∧
        headwayDist x ⟨0, hn⟩ t₀ = d_star ∧
        IsReversedHeadwayConstraintOn table2Lveh d_safe t₀ t_f x := by
  rintro ⟨d_star, v_star, x, hv_nn, heq, hhd, hrev⟩
  rw [isCarFollowingEquilibrium_ovmCarFollowing_iff table2Kappa_pos.ne'] at heq
  have hneg := ovmDesiredVelocity_table2_neg_of_isReversedHeadwayConstraintOn hn ht hd hrev
  rw [hhd, heq] at hneg
  linarith

/-- Longitudinal velocity bounds $v_{\min} \le v_i(t) \le v_{\max}$ for all $t \in [t_0, t_f]$
and all vehicles $i \in \{0, \ldots, n\}$. -/
def IsVelocityBoundedOn {n : ℕ} (v_min v_max t₀ t_f : ℝ)
    (v : Fin (n + 1) → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin (n + 1), v i t ∈ Set.Icc v_min v_max

/-- Definitional unfolding of `IsVelocityBoundedOn`. -/
theorem isVelocityBoundedOn_def {n : ℕ} (v_min v_max t₀ t_f : ℝ)
    (v : Fin (n + 1) → ℝ → ℝ) :
    IsVelocityBoundedOn v_min v_max t₀ t_f v =
      (∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin (n + 1), v i t ∈ Set.Icc v_min v_max) := by rfl

@[simp, grind =]
theorem isVelocityBoundedOn_iff {n : ℕ} (v_min v_max t₀ t_f : ℝ)
    (v : Fin (n + 1) → ℝ → ℝ) :
    IsVelocityBoundedOn v_min v_max t₀ t_f v ↔
      ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin (n + 1), v i t ∈ Set.Icc v_min v_max := by rfl

/-- Longitudinal acceleration bounds $a_{\min} \le a_i(t) \le a_{\max}$ for all $t \in [t_0, t_f]$
and all vehicles $i \in \{0, \ldots, n\}$. -/
def IsAccelerationBoundedOn {n : ℕ} (a_min a_max t₀ t_f : ℝ)
    (a : Fin (n + 1) → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin (n + 1), a i t ∈ Set.Icc a_min a_max

/-- Definitional unfolding of `IsAccelerationBoundedOn`. -/
theorem isAccelerationBoundedOn_def {n : ℕ} (a_min a_max t₀ t_f : ℝ)
    (a : Fin (n + 1) → ℝ → ℝ) :
    IsAccelerationBoundedOn a_min a_max t₀ t_f a =
      (∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin (n + 1), a i t ∈ Set.Icc a_min a_max) := by rfl

@[simp, grind =]
theorem isAccelerationBoundedOn_iff {n : ℕ} (a_min a_max t₀ t_f : ℝ)
    (a : Fin (n + 1) → ℝ → ℝ) :
    IsAccelerationBoundedOn a_min a_max t₀ t_f a ↔
      ∀ t ∈ Set.Icc t₀ t_f, ∀ i : Fin (n + 1), a i t ∈ Set.Icc a_min a_max := by rfl

/-- Relaxed stop-line terminal constraint: the upstream distance `stopLineDist x₀_tf = -x₀_tf` lies
in $[0, d_{0,\max}]$, i.e., $-d_{0,\max} \le x_{0}(t_f) \le 0$. -/
def IsRelaxedStopLineTerminal (d0_max x₀_tf : ℝ) : Prop :=
  stopLineDist x₀_tf ∈ Set.Icc 0 d0_max

/-- Definitional unfolding of `IsRelaxedStopLineTerminal`. -/
theorem isRelaxedStopLineTerminal_def (d0_max x₀_tf : ℝ) :
    IsRelaxedStopLineTerminal d0_max x₀_tf = (stopLineDist x₀_tf ∈ Set.Icc 0 d0_max) := by rfl

@[simp, grind =]
theorem isRelaxedStopLineTerminal_iff (d0_max x₀_tf : ℝ) :
    IsRelaxedStopLineTerminal d0_max x₀_tf ↔ -d0_max ≤ x₀_tf ∧ x₀_tf ≤ 0 := by
  simp only [IsRelaxedStopLineTerminal, stopLineDist_apply, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Monotonicity of `IsRelaxedStopLineTerminal` in the tolerance spacing $d_{0,\max}$. -/
theorem IsRelaxedStopLineTerminal.mono {d₁ d₂ x₀_tf : ℝ} (h : d₁ ≤ d₂)
    (hx : IsRelaxedStopLineTerminal d₁ x₀_tf) : IsRelaxedStopLineTerminal d₂ x₀_tf :=
  ⟨hx.1, hx.2.trans h⟩

/-- Hard stop-line terminal constraint: the leading CAV arrives exactly at the stopping line,
`stopLineDist x₀_tf = 0` ($x_0(t_f) = 0$). -/
def IsHardStopLineTerminal (x₀_tf : ℝ) : Prop :=
  stopLineDist x₀_tf = 0

/-- Definitional unfolding of `IsHardStopLineTerminal`. -/
theorem isHardStopLineTerminal_def (x₀_tf : ℝ) :
    IsHardStopLineTerminal x₀_tf = (stopLineDist x₀_tf = 0) := by rfl

@[simp, grind =]
theorem isHardStopLineTerminal_iff (x₀_tf : ℝ) :
    IsHardStopLineTerminal x₀_tf ↔ x₀_tf = 0 := by
  simp only [IsHardStopLineTerminal, stopLineDist_apply, neg_eq_zero]

/-- Any state satisfying `IsHardStopLineTerminal` also satisfies `IsRelaxedStopLineTerminal d0_max`
whenever $0 \le d_{0,\max}$. -/
theorem IsHardStopLineTerminal.isRelaxedStopLineTerminal {d0_max x₀_tf : ℝ}
    (hd : 0 ≤ d0_max) (hx : IsHardStopLineTerminal x₀_tf) :
    IsRelaxedStopLineTerminal d0_max x₀_tf := by
  rw [isHardStopLineTerminal_iff] at hx
  rw [isRelaxedStopLineTerminal_iff, hx]
  exact ⟨neg_nonpos.mpr hd, le_rfl⟩

/-- Feasibility of a $1 + n$ mixed-platoon trajectory `(x, v, u)` on $[t_0, t_f]$ with initial state
`(x_init, v_init)`, car-following law `F`, safety spacing `d_safe`, velocity limit `v_max`,
acceleration limits `[a_min, a_max]`, and relaxed stop-line tolerance `d0_max`. -/
def IsFeasiblePlatoonTrajectory {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (L_veh d_safe v_max a_min a_max d0_max t₀ t_f : ℝ)
    (x_init v_init : Fin (n + 1) → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ i, x i t₀ = x_init i) ∧
    (∀ i, v i t₀ = v_init i) ∧
    ContinuousOn u (Set.Icc t₀ t_f) ∧
    IsNonlinearPlatoonTrajectory F x v u (Set.Icc t₀ t_f) ∧
    IsSafePlatoonHeadwayOn L_veh d_safe t₀ t_f x ∧
    IsVelocityBoundedOn 0 v_max t₀ t_f v ∧
    IsAccelerationBoundedOn a_min a_max t₀ t_f (platoonFullAccel F x v u) ∧
    IsRelaxedStopLineTerminal d0_max (x 0 t_f)

/-- Definitional unfolding of `IsFeasiblePlatoonTrajectory`. -/
theorem isFeasiblePlatoonTrajectory_def {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (L_veh d_safe v_max a_min a_max d0_max t₀ t_f : ℝ)
    (x_init v_init : Fin (n + 1) → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) :
    IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
        x_init v_init x v u =
      ((∀ i, x i t₀ = x_init i) ∧
        (∀ i, v i t₀ = v_init i) ∧
        ContinuousOn u (Set.Icc t₀ t_f) ∧
        IsNonlinearPlatoonTrajectory F x v u (Set.Icc t₀ t_f) ∧
        IsSafePlatoonHeadwayOn L_veh d_safe t₀ t_f x ∧
        IsVelocityBoundedOn 0 v_max t₀ t_f v ∧
        IsAccelerationBoundedOn a_min a_max t₀ t_f (platoonFullAccel F x v u) ∧
        IsRelaxedStopLineTerminal d0_max (x 0 t_f)) := by rfl

@[simp, grind =]
theorem isFeasiblePlatoonTrajectory_iff {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (L_veh d_safe v_max a_min a_max d0_max t₀ t_f : ℝ)
    (x_init v_init : Fin (n + 1) → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) :
    IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
        x_init v_init x v u ↔
      (∀ i, x i t₀ = x_init i) ∧
        (∀ i, v i t₀ = v_init i) ∧
        ContinuousOn u (Set.Icc t₀ t_f) ∧
        IsNonlinearPlatoonTrajectory F x v u (Set.Icc t₀ t_f) ∧
        IsSafePlatoonHeadwayOn L_veh d_safe t₀ t_f x ∧
        IsVelocityBoundedOn 0 v_max t₀ t_f v ∧
        IsAccelerationBoundedOn a_min a_max t₀ t_f (platoonFullAccel F x v u) ∧
        IsRelaxedStopLineTerminal d0_max (x 0 t_f) := by rfl

/-- Hard-endpoint variant of `IsFeasiblePlatoonTrajectory` requiring exact stop-line arrival
$x_0(t_f) = 0$. -/
def IsHardFeasiblePlatoonTrajectory {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (L_veh d_safe v_max a_min a_max t₀ t_f : ℝ)
    (x_init v_init : Fin (n + 1) → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ i, x i t₀ = x_init i) ∧
    (∀ i, v i t₀ = v_init i) ∧
    ContinuousOn u (Set.Icc t₀ t_f) ∧
    IsNonlinearPlatoonTrajectory F x v u (Set.Icc t₀ t_f) ∧
    IsSafePlatoonHeadwayOn L_veh d_safe t₀ t_f x ∧
    IsVelocityBoundedOn 0 v_max t₀ t_f v ∧
    IsAccelerationBoundedOn a_min a_max t₀ t_f (platoonFullAccel F x v u) ∧
    IsHardStopLineTerminal (x 0 t_f)

/-- Definitional unfolding of `IsHardFeasiblePlatoonTrajectory`. -/
theorem isHardFeasiblePlatoonTrajectory_def {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (L_veh d_safe v_max a_min a_max t₀ t_f : ℝ)
    (x_init v_init : Fin (n + 1) → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) :
    IsHardFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max t₀ t_f
        x_init v_init x v u =
      ((∀ i, x i t₀ = x_init i) ∧
        (∀ i, v i t₀ = v_init i) ∧
        ContinuousOn u (Set.Icc t₀ t_f) ∧
        IsNonlinearPlatoonTrajectory F x v u (Set.Icc t₀ t_f) ∧
        IsSafePlatoonHeadwayOn L_veh d_safe t₀ t_f x ∧
        IsVelocityBoundedOn 0 v_max t₀ t_f v ∧
        IsAccelerationBoundedOn a_min a_max t₀ t_f (platoonFullAccel F x v u) ∧
        IsHardStopLineTerminal (x 0 t_f)) := by rfl

@[simp, grind =]
theorem isHardFeasiblePlatoonTrajectory_iff {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (L_veh d_safe v_max a_min a_max t₀ t_f : ℝ)
    (x_init v_init : Fin (n + 1) → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) :
    IsHardFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max t₀ t_f
        x_init v_init x v u ↔
      (∀ i, x i t₀ = x_init i) ∧
        (∀ i, v i t₀ = v_init i) ∧
        ContinuousOn u (Set.Icc t₀ t_f) ∧
        IsNonlinearPlatoonTrajectory F x v u (Set.Icc t₀ t_f) ∧
        IsSafePlatoonHeadwayOn L_veh d_safe t₀ t_f x ∧
        IsVelocityBoundedOn 0 v_max t₀ t_f v ∧
        IsAccelerationBoundedOn a_min a_max t₀ t_f (platoonFullAccel F x v u) ∧
        IsHardStopLineTerminal (x 0 t_f) := by rfl

/-- Any hard-feasible trajectory is feasible under the relaxed terminal constraint for every
$d_{0,\max} \ge 0$. -/
theorem IsHardFeasiblePlatoonTrajectory.isFeasiblePlatoonTrajectory {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ}
    {L_veh d_safe v_max a_min a_max d0_max t₀ t_f : ℝ}
    {x_init v_init : Fin (n + 1) → ℝ} {x v : Fin (n + 1) → ℝ → ℝ} {u : ℝ → ℝ}
    (hd : 0 ≤ d0_max)
    (h : IsHardFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max t₀ t_f
      x_init v_init x v u) :
    IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
      x_init v_init x v u :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.isRelaxedStopLineTerminal hd⟩

/-- Monotonicity of `IsFeasiblePlatoonTrajectory` with respect to the terminal spacing tolerance
$d_{0,\max}$. -/
theorem IsFeasiblePlatoonTrajectory.mono_d0_max {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ}
    {L_veh d_safe v_max a_min a_max d₁ d₂ t₀ t_f : ℝ}
    {x_init v_init : Fin (n + 1) → ℝ} {x v : Fin (n + 1) → ℝ → ℝ} {u : ℝ → ℝ}
    (hd : d₁ ≤ d₂)
    (h : IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d₁ t₀ t_f
      x_init v_init x v u) :
    IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d₂ t₀ t_f
      x_init v_init x v u :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.mono hd⟩

/-- For any feasible trajectory on $[t_0, t_f]$ ($t_0 \le t_f$) with continuous car-following law
$F$, the platoon fuel rate $t \mapsto L(v(t), a(t))$ is continuous on $[t_0, t_f]$ and hence
`IntervalIntegrable` on `t₀..t_f`. -/
theorem intervalIntegrable_platoonFuelRate_of_isFeasible {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    {L_veh d_safe v_max a_min a_max d0_max t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    {x_init v_init : Fin (n + 1) → ℝ} {x v : Fin (n + 1) → ℝ → ℝ} {u : ℝ → ℝ}
    (hfeas : IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
      x_init v_init x v u)
    (α β₁ β₂ m d₁ d₂ d₃ : ℝ) :
    IntervalIntegrable
      (fun t ↦ platoonFuelRate α β₁ β₂ m d₁ d₂ d₃
        (fun i ↦ v i t) (fun i ↦ platoonFullAccel F x v u i t))
      MeasureTheory.volume t₀ t_f := by
  have hu_cont : ContinuousOn u (Set.Icc t₀ t_f) := hfeas.2.2.1
  have htraj := hfeas.2.2.2.1
  rw [isNonlinearPlatoonTrajectory_iff] at htraj
  have hx_cont : ∀ j : Fin (n + 1), ContinuousOn (x j) (Set.Icc t₀ t_f) := fun j t htm ↦
    (htraj.1 t htm j).continuousWithinAt
  have hv_cont : ∀ j : Fin (n + 1), ContinuousOn (v j) (Set.Icc t₀ t_f) := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact fun t htm ↦ (htraj.2.1 t htm).continuousWithinAt
    · exact fun t htm ↦ (htraj.2.2 t htm k).continuousWithinAt
  have ha_cont : ∀ i : Fin (n + 1),
      ContinuousOn (fun t ↦ platoonFullAccel F x v u i t) (Set.Icc t₀ t_f) := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simpa only [platoonFullAccel_zero] using hu_cont
    · have hfun : (fun t ↦ platoonFullAccel F x v u k.succ t) =
          fun t ↦ F (x k.castSucc t - x k.succ t) (v k.castSucc t - v k.succ t) (v k.succ t) := by
        ext t
        simp [platoonFullAccel_succ, headwayDist_apply, relVelocity_apply]
      rw [hfun]
      exact hF.comp_continuousOn (((hx_cont k.castSucc).sub (hx_cont k.succ)).prodMk
        (((hv_cont k.castSucc).sub (hv_cont k.succ)).prodMk (hv_cont k.succ)))
  have hL_cont : ContinuousOn
      (fun t ↦ platoonFuelRate α β₁ β₂ m d₁ d₂ d₃
        (fun i ↦ v i t) (fun i ↦ platoonFullAccel F x v u i t))
      (Set.Icc t₀ t_f) := by
    have hfun : (fun t ↦ platoonFuelRate α β₁ β₂ m d₁ d₂ d₃
        (fun i ↦ v i t) (fun i ↦ platoonFullAccel F x v u i t)) =
        fun t ↦ ∑ i ∈ Finset.univ,
          akcelikFuelRate α β₁ β₂ m d₁ d₂ d₃ (v i t) (platoonFullAccel F x v u i t) := rfl
    rw [hfun]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    exact (akcelikFuelRate_continuous α β₁ β₂ m d₁ d₂ d₃).comp_continuousOn
      ((hv_cont i).prodMk (ha_cont i))
  exact hL_cont.intervalIntegrable_of_Icc ht

/-- Optimality predicate (Bolza cost minimization) for a feasible $1 + n$ mixed-platoon trajectory
`(x, v, u)`: `(x, v, u)` is feasible and achieves `platoonBolzaCost` no larger than every feasible
competitor `(x', v', u')`. -/
def IsOptimalPlatoonTrajectory {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃
      L_veh d_safe v_max a_min a_max d0_max t₀ t_f : ℝ)
    (x_init v_init : Fin (n + 1) → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
      x_init v_init x v u ∧
    ∀ (x' v' : Fin (n + 1) → ℝ → ℝ) (u' : ℝ → ℝ),
      IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
          x_init v_init x' v' u' →
        platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x v
            (platoonFullAccel F x v u) ≤
          platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x' v'
            (platoonFullAccel F x' v' u')

/-- Definitional unfolding of `IsOptimalPlatoonTrajectory`. -/
theorem isOptimalPlatoonTrajectory_def {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃
      L_veh d_safe v_max a_min a_max d0_max t₀ t_f : ℝ)
    (x_init v_init : Fin (n + 1) → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) :
    IsOptimalPlatoonTrajectory F ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃
        L_veh d_safe v_max a_min a_max d0_max t₀ t_f x_init v_init x v u =
      (IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
          x_init v_init x v u ∧
        ∀ (x' v' : Fin (n + 1) → ℝ → ℝ) (u' : ℝ → ℝ),
          IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
              x_init v_init x' v' u' →
            platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x v
                (platoonFullAccel F x v u) ≤
              platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x' v'
                (platoonFullAccel F x' v' u')) := by rfl

@[simp, grind =]
theorem isOptimalPlatoonTrajectory_iff {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃
      L_veh d_safe v_max a_min a_max d0_max t₀ t_f : ℝ)
    (x_init v_init : Fin (n + 1) → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) :
    IsOptimalPlatoonTrajectory F ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃
        L_veh d_safe v_max a_min a_max d0_max t₀ t_f x_init v_init x v u ↔
      IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
          x_init v_init x v u ∧
        ∀ (x' v' : Fin (n + 1) → ℝ → ℝ) (u' : ℝ → ℝ),
          IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
              x_init v_init x' v' u' →
            platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x v
                (platoonFullAccel F x v u) ≤
              platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x' v'
                (platoonFullAccel F x' v' u') := by rfl

/-- Terminal relaxation dominance: for every $d_{0,\max} \ge 0$, any optimal relaxed trajectory
achieves `platoonBolzaCost` no greater than every hard-endpoint feasible trajectory. -/
theorem bolzaCost_optimal_relaxed_le_hard {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ}
    {ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃
      L_veh d_safe v_max a_min a_max d0_max t₀ t_f : ℝ}
    {x_init v_init : Fin (n + 1) → ℝ}
    {x_opt v_opt : Fin (n + 1) → ℝ → ℝ} {u_opt : ℝ → ℝ}
    (hd : 0 ≤ d0_max)
    (hopt : IsOptimalPlatoonTrajectory F ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃
      L_veh d_safe v_max a_min a_max d0_max t₀ t_f x_init v_init x_opt v_opt u_opt)
    {x_hard v_hard : Fin (n + 1) → ℝ → ℝ} {u_hard : ℝ → ℝ}
    (hhard : IsHardFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max t₀ t_f
      x_init v_init x_hard v_hard u_hard) :
    platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x_opt v_opt
        (platoonFullAccel F x_opt v_opt u_opt) ≤
      platoonBolzaCost ω₁ ω₂ x_tar v_star α β₁ β₂ m d₁ d₂ d₃ t₀ t_f x_hard v_hard
        (platoonFullAccel F x_hard v_hard u_hard) :=
  hopt.2 x_hard v_hard u_hard (hhard.isFeasiblePlatoonTrajectory hd)

/-- Strict feasibility enlargement under terminal relaxation (and upstream sign necessity): if
$t_0 \le t_f$ and the leading CAV cannot reach $x = 0$ even at full speed
($x_{\mathrm{init}}(0) + v_{\max}(t_f - t_0) < 0$), then **every** velocity-bounded platoon
trajectory satisfies $x_0(t_f) < 0$ (so neither $x_0(t_f) = 0$ nor the literal nonnegative
interval $0 \le x_0(t_f) \le d_{0,\max}$ of Equation (33) is attainable), whereas for any
equilibrium $(d_{\mathrm{eq}}, v_{\mathrm{eq}})$ with $d_{\mathrm{safe}} \le d_{\mathrm{eq}} -
L_{\mathrm{veh}}$, $v_{\mathrm{eq}} \in [0, v_{\max}]$, and $-x_{\mathrm{init}}(0) -
v_{\mathrm{eq}}(t_f - t_0) \le d_{0,\max}$, the uniform-flow cruise trajectory is relaxed-feasible.
-/
theorem hard_infeasible_and_relaxed_feasible_of_short_horizon {n : ℕ}
    {F : ℝ → ℝ → ℝ → ℝ} {L_veh d_safe v_max a_min a_max d0_max t₀ t_f d_eq v_eq : ℝ}
    {x_init : Fin (n + 1) → ℝ} (ht : t₀ ≤ t_f)
    (ha : 0 ∈ Set.Icc a_min a_max) (heq : IsCarFollowingEquilibrium F d_eq v_eq)
    (hd_eq : d_safe ≤ d_eq - L_veh) (hv_eq : v_eq ∈ Set.Icc 0 v_max)
    (hinit_spacing : ∀ i : Fin (n + 1), x_init i = x_init 0 - (i.val : ℝ) * d_eq)
    (hshort : x_init 0 + v_max * (t_f - t₀) < 0)
    (hd0 : -x_init 0 - v_eq * (t_f - t₀) ≤ d0_max) :
    (∀ x v u,
      (∀ i, x i t₀ = x_init i) →
      IsNonlinearPlatoonTrajectory F x v u (Set.Icc t₀ t_f) →
      IsVelocityBoundedOn 0 v_max t₀ t_f v →
      x 0 t_f < 0) ∧
    (¬ ∃ x v u, IsHardFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max t₀ t_f
      x_init (fun _ ↦ v_eq) x v u) ∧
    ∃ x v u, IsFeasiblePlatoonTrajectory F L_veh d_safe v_max a_min a_max d0_max t₀ t_f
      x_init (fun _ ↦ v_eq) x v u := by
  have hneg : ∀ x v u,
      (∀ i, x i t₀ = x_init i) →
      IsNonlinearPlatoonTrajectory F x v u (Set.Icc t₀ t_f) →
      IsVelocityBoundedOn 0 v_max t₀ t_f v →
      x 0 t_f < 0 := by
    intro x v u h0 htraj hv_bd
    rw [isNonlinearPlatoonTrajectory_iff] at htraj
    have hcont : ContinuousOn (x 0) (Set.Icc t₀ t_f) := fun t htm ↦
      (htraj.1 t htm 0).continuousWithinAt
    have hdiff : DifferentiableOn ℝ (x 0) (interior (Set.Icc t₀ t_f)) := by
      rw [interior_Icc]
      intro t htm
      exact ((htraj.1 t (Set.Ioo_subset_Icc_self htm) 0).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds htm)
          Set.Ioo_subset_Icc_self)).differentiableAt.differentiableWithinAt
    have hder : ∀ t ∈ interior (Set.Icc t₀ t_f), deriv (x 0) t ≤ v_max := by
      intro t htm
      rw [interior_Icc] at htm
      have hd0_at : HasDerivAt (x 0) (v 0 t) t :=
        (htraj.1 t (Set.Ioo_subset_Icc_self htm) 0).hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds htm) Set.Ioo_subset_Icc_self)
      rw [hd0_at.deriv]
      exact (hv_bd t (Set.Ioo_subset_Icc_self htm) 0).2
    have hbound : x 0 t_f - x 0 t₀ ≤ v_max * (t_f - t₀) :=
      (convex_Icc t₀ t_f).image_sub_le_mul_sub_of_deriv_le hcont hdiff
        hder t₀ (Set.left_mem_Icc.mpr ht) t_f (Set.right_mem_Icc.mpr ht) ht
    rw [h0 0] at hbound
    linarith
  refine ⟨hneg, ?_, ?_⟩
  · rintro ⟨x, v, u, h0, -, -, htraj, -, hv_bd, -, hhard⟩
    rw [isHardStopLineTerminal_iff] at hhard
    linarith [hneg x v u h0 htraj hv_bd]
  · let x_tr : Fin (n + 1) → ℝ → ℝ :=
      fun i t ↦ (x_init 0 - v_eq * t₀) + v_eq * t - (i.val : ℝ) * d_eq
    let v_tr : Fin (n + 1) → ℝ → ℝ := fun _ _ ↦ v_eq
    obtain ⟨hhd, hrel, htraj⟩ :=
      isNonlinearPlatoonTrajectory_equilibrium (n := n) heq (x_init 0 - v_eq * t₀)
    refine ⟨x_tr, v_tr, 0, ?_⟩
    refine ⟨fun i ↦ by dsimp [x_tr]; rw [hinit_spacing i]; ring, fun _ ↦ rfl,
      continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩
    · have h_sub := (isNonlinearPlatoonTrajectory_univ_iff F x_tr v_tr 0).mp htraj
      rw [isNonlinearPlatoonTrajectory_iff]
      exact ⟨fun t _ j ↦ (h_sub.1 t j).hasDerivWithinAt,
        fun t _ ↦ (h_sub.2.1 t).hasDerivWithinAt,
        fun t _ i ↦ (h_sub.2.2 t i).hasDerivWithinAt⟩
    · intro t _ i
      rw [hhd i t]
      exact hd_eq
    · intro t _ _
      exact hv_eq
    · intro t _ i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simpa only [platoonFullAccel_zero, Pi.zero_apply] using ha
      · have hzero : F (x_tr k.castSucc t - x_tr k.succ t)
            (v_tr k.castSucc t - v_tr k.succ t) (v_tr k.succ t) = 0 := by
          have hhd_k := hhd k t
          have hrel_k := hrel k t
          simp only [headwayDist_apply] at hhd_k
          simp only [relVelocity_apply] at hrel_k
          rw [hhd_k, hrel_k]
          exact (isCarFollowingEquilibrium_iff F d_eq v_eq).mp heq
        simpa only [platoonFullAccel_succ, headwayDist_apply, relVelocity_apply, hzero] using ha
    · rw [isRelaxedStopLineTerminal_iff]
      have hx_tf : x_tr 0 t_f = x_init 0 + v_eq * (t_f - t₀) := by
        simp only [x_tr, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]
        ring
      rw [hx_tf]
      have hmul : v_eq * (t_f - t₀) ≤ v_max * (t_f - t₀) :=
        mul_le_mul_of_nonneg_right hv_eq.2 (sub_nonneg.mpr ht)
      exact ⟨by linarith, by linarith⟩

/-- Numerical bound on the equilibrium headway of the calibrated OVM at `table2OptimalVelocity`:
`ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh table2OptimalVelocity > 17`.
-/
theorem table2_ovmEquilibriumHeadway_table2OptimalVelocity_gt_seventeen :
    (17 : ℝ) <
      ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh
        table2OptimalVelocity := by
  have hv := table2OptimalVelocity_mem_Ioo_twelve_thirteen
  have h12_mem : (12 : ℝ) ∈ Set.Ioo (table2V1 - table2V2) (table2V1 + table2V2) := by
    rw [table2V1_def, table2V2_def]
    constructor <;> norm_num
  have hv_mem : table2OptimalVelocity ∈ Set.Ioo (table2V1 - table2V2) (table2V1 + table2V2) :=
    ⟨by linarith [table2OptimalVelocity_mem_Ioo.1, table2V2_pos],
      table2OptimalVelocity_mem_Ioo.2⟩
  have hmono := (strictMonoOn_ovmEquilibriumHeadway table2V2_pos table2C1_pos table2C2 table2Lveh)
    h12_mem hv_mem hv.1
  have hu : (12 - table2V1) / table2V2 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [table2V1_def, table2V2_def]
    constructor <;> norm_num
  have hlow : (12 - table2V1) / table2V2 ≤ Real.artanh ((12 - table2V1) / table2V2) :=
    Real.self_le_artanh hu.1.le hu.2
  have h12_gt :
      (17 : ℝ) < ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh 12 := by
    rw [ovmEquilibriumHeadway_apply]
    have hrat : (17 : ℝ) < ((12 - table2V1) / table2V2 + table2C2) / table2C1 + table2Lveh := by
      rw [table2V1_def, table2V2_def, table2C1_def, table2C2_def, table2Lveh_def]
      norm_num
    have hdiv : ((12 - table2V1) / table2V2 + table2C2) / table2C1 ≤
        (Real.artanh ((12 - table2V1) / table2V2) + table2C2) / table2C1 :=
      div_le_div_of_nonneg_right (by linarith) table2C1_pos.le
    linarith
  linarith

/-- Joint intended-domain non-vacuity for **all** platoon sizes $n \in \mathbb{N}$: under the
calibrated empirical OVM (`table2Kappa..table2Lveh`) and simulation parameters (`table4VMax`,
`table4AMin`, `table4AMax`), for every $t_0, t_f \in \mathbb{R}$, every $d_{0,\max} \ge 0$, and
every safety gap $d_{\mathrm{safe}} \le 12$, the uniform-flow equilibrium trajectory at velocity
$v^{\ast} = \mathrm{table2OptimalVelocity}$ arriving at $x_0(t_f) = 0$ satisfies both
`IsHardFeasiblePlatoonTrajectory` and `IsFeasiblePlatoonTrajectory` with zero terminal cost. -/
theorem isFeasiblePlatoonTrajectory_table2_optimalEquilibrium (n : ℕ)
    {d_safe d0_max : ℝ} (t₀ t_f : ℝ) (hd_safe : d_safe ≤ 12) (hd0 : 0 ≤ d0_max) :
    let v_star := table2OptimalVelocity
    let d_star := ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh v_star
    let F := ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
    let x_eq : Fin (n + 1) → ℝ → ℝ :=
      fun i t ↦ -v_star * t_f + v_star * t - (i.val : ℝ) * d_star
    let v_eq : Fin (n + 1) → ℝ → ℝ := fun _ _ ↦ v_star
    let x_init : Fin (n + 1) → ℝ := fun i ↦ x_eq i t₀
    let v_init : Fin (n + 1) → ℝ := fun _ ↦ v_star
    IsHardFeasiblePlatoonTrajectory F table2Lveh d_safe table4VMax table4AMin table4AMax
        t₀ t_f x_init v_init x_eq v_eq 0 ∧
      IsFeasiblePlatoonTrajectory F table2Lveh d_safe table4VMax table4AMin table4AMax
        d0_max t₀ t_f x_init v_init x_eq v_eq 0 ∧
      platoonTerminalCost table4Omega1 table4Omega2 0 v_star
        (fun i ↦ x_eq i t_f) (fun i ↦ v_eq i t_f) = 0 := by
  intro v_star d_star F x_eq v_eq x_init v_init
  have hv_pos : 0 < v_star := table2OptimalVelocity_pos
  have hv_lt : v_star < table4VMax := table2OptimalVelocity_lt_table4VMax
  have hd_gt : (17 : ℝ) < d_star :=
    table2_ovmEquilibriumHeadway_table2OptimalVelocity_gt_seventeen
  have heq : IsCarFollowingEquilibrium F d_star v_star := by
    rw [isCarFollowingEquilibrium_ovm_iff table2Kappa_pos.ne' table2V2_pos table2C1_pos.ne']
    exact ⟨⟨by linarith [table2OptimalVelocity_mem_Ioo.1, table2V2_pos],
      table2OptimalVelocity_mem_Ioo.2⟩, rfl⟩
  obtain ⟨hhd, hrel, htraj⟩ :=
    isNonlinearPlatoonTrajectory_equilibrium (n := n) heq (-v_star * t_f)
  have hhard : IsHardFeasiblePlatoonTrajectory F table2Lveh d_safe table4VMax table4AMin
      table4AMax t₀ t_f x_init v_init x_eq v_eq 0 := by
    refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩
    · have h_sub := (isNonlinearPlatoonTrajectory_univ_iff F x_eq v_eq 0).mp htraj
      rw [isNonlinearPlatoonTrajectory_iff]
      refine ⟨fun t _ j ↦ (h_sub.1 t j).hasDerivWithinAt,
        fun t _ ↦ (h_sub.2.1 t).hasDerivWithinAt,
        fun t _ i ↦ (h_sub.2.2 t i).hasDerivWithinAt⟩
    · intro t _ i
      rw [hhd i t, table2Lveh_def]
      linarith
    · intro t _ i
      exact ⟨hv_pos.le, hv_lt.le⟩
    · intro t _ i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · simp only [platoonFullAccel_zero, Pi.zero_apply, Set.mem_Icc, table4AMin_def,
          table4AMax_def]
        constructor <;> norm_num
      · have hzero : F (x_eq k.castSucc t - x_eq k.succ t)
            (v_eq k.castSucc t - v_eq k.succ t) (v_eq k.succ t) = 0 := by
          have hhd_k := hhd k t
          have hrel_k := hrel k t
          simp only [headwayDist_apply] at hhd_k
          simp only [relVelocity_apply] at hrel_k
          rw [hhd_k, hrel_k]
          exact (isCarFollowingEquilibrium_iff F d_star v_star).mp heq
        simp only [platoonFullAccel_succ, headwayDist_apply, relVelocity_apply, hzero,
          Set.mem_Icc, table4AMin_def, table4AMax_def]
        constructor <;> norm_num
    · rw [isHardStopLineTerminal_iff]
      simp only [x_eq, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]
      ring
  refine ⟨hhard, hhard.isFeasiblePlatoonTrajectory hd0, ?_⟩
  rw [platoonTerminalCost_eq_zero_iff table4Omega1_pos table4Omega2_pos]
  refine ⟨?_, fun _ ↦ rfl⟩
  simp only [x_eq, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]
  ring

/-- Calibrated Table 2 OVM + Table 4 witness at the control-zone entrance
($x_0(0) = -L_{\mathrm{ctrl}} = -300$, $t_0 = 0$, $t_f = 10$, $d_{\mathrm{safe}} = 6$,
$d_{0,\max} = 200$) for **every** platoon size $n \in \mathbb{N}$:
1. every velocity-bounded nonlinear OVM trajectory satisfies $x_0(10) < 0$, refuting the literal
   nonnegative Equation (33) constraint $0 \le x_0(10) \le d_{0,\max}$;
2. no hard-endpoint feasible trajectory ($x_0(10) = 0$) exists; and
3. the repaired upstream-distance `IsFeasiblePlatoonTrajectory` is inhabited. -/
theorem table2_shortHorizon_hard_and_literalTerminal_infeasible_and_relaxed_feasible (n : ℕ) :
    let v_star := table2OptimalVelocity
    let d_star := ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh v_star
    let F := ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
    let x_init : Fin (n + 1) → ℝ := fun i ↦ -table4LCtrl - (i.val : ℝ) * d_star
    let v_init : Fin (n + 1) → ℝ := fun _ ↦ v_star
    (∀ x v u,
      (∀ i, x i 0 = x_init i) →
      IsNonlinearPlatoonTrajectory F x v u (Set.Icc 0 10) →
      IsVelocityBoundedOn 0 table4VMax 0 10 v →
      x 0 10 ∉ Set.Icc (0 : ℝ) 200) ∧
    (¬ ∃ x v u, IsHardFeasiblePlatoonTrajectory F table2Lveh 6 table4VMax table4AMin table4AMax
      0 10 x_init v_init x v u) ∧
    ∃ x v u, IsFeasiblePlatoonTrajectory F table2Lveh 6 table4VMax table4AMin table4AMax 200
      0 10 x_init v_init x v u := by
  intro v_star d_star F x_init v_init
  have hv12 := table2OptimalVelocity_mem_Ioo_twelve_thirteen
  have hd_gt : (17 : ℝ) < d_star :=
    table2_ovmEquilibriumHeadway_table2OptimalVelocity_gt_seventeen
  have heq : IsCarFollowingEquilibrium F d_star v_star := by
    rw [isCarFollowingEquilibrium_ovm_iff table2Kappa_pos.ne' table2V2_pos table2C1_pos.ne']
    exact ⟨⟨by linarith [table2OptimalVelocity_mem_Ioo.1, table2V2_pos],
      table2OptimalVelocity_mem_Ioo.2⟩, rfl⟩
  have hha : (0 : ℝ) ∈ Set.Icc table4AMin table4AMax := by
    rw [Set.mem_Icc, table4AMin_def, table4AMax_def]
    constructor <;> norm_num
  have hhd_eq : (6 : ℝ) ≤ d_star - table2Lveh := by
    rw [table2Lveh_def]
    linarith
  have hhv_eq : v_star ∈ Set.Icc 0 table4VMax :=
    ⟨table2OptimalVelocity_pos.le, table2OptimalVelocity_lt_table4VMax.le⟩
  have hx0 : x_init 0 = -300 := by
    simp [x_init, table4LCtrl_def]
  have hshort : x_init 0 + table4VMax * (10 - 0) < 0 := by
    rw [hx0, table4VMax_def]
    norm_num
  have hd0 : -x_init 0 - v_star * (10 - 0) ≤ 200 := by
    rw [hx0]
    linarith [hv12.1]
  obtain ⟨hneg, hno_hard, hfeas⟩ :=
    hard_infeasible_and_relaxed_feasible_of_short_horizon (n := n)
      (F := F) (L_veh := table2Lveh) (d_safe := 6) (v_max := table4VMax)
      (a_min := table4AMin) (a_max := table4AMax) (d0_max := 200) (t₀ := 0) (t_f := 10)
      (d_eq := d_star) (v_eq := v_star) (x_init := x_init)
      (by norm_num) hha heq hhd_eq hhv_eq
      (fun i ↦ by simp [x_init]) hshort hd0
  refine ⟨fun x v u h0 htr hvb hmem ↦ ?_, hno_hard, hfeas⟩
  linarith [hneg x v u h0 htr hvb, hmem.1]

end Papers.arxiv_2010_16105
