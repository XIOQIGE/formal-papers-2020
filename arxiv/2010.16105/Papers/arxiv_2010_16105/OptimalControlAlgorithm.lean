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

public import Papers.arxiv_2010_16105.OptimalControl
public import Papers.arxiv_2010_16105.PlatoonModel
public import Papers.arxiv_2010_16105.TerminalVelocity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Optimal Control Disproof, PCC / PCC+ Windows, Event-Triggered Switching, and ATTD

This module formalizes under standard Lean axioms the `\arg\max` Bolza counterexample on a
calibrated $1 + 1$ OVM platoon together with the hierarchical mixed-platoon control algorithm
and traffic-efficiency evaluation index:

1. **Disproof of the `\arg\max` objective direction**:
   - explicit global Lipschitz vector field `twoVehOVMField` and ODE construction showing that on
     $[0, 0.1]$, the equilibrium trajectory `(x_eq, v_eq, 0)` is hard-feasible while a braking
     trajectory `(x_pert, v_pert, fun _ ↦ -1)` is relaxed-feasible with strictly greater Bolza
     cost (`exists_feasible_strictly_larger_bolzaCost_table2_ovm`).
2. **Benchmark PCC and PCC+ green-phase velocity windows**:
   - green-phase duration `greenPhaseDuration`, PCC velocity bounds `pccVelocityLow`,
     `pccVelocityHigh`, and `pccVelocityWindow`, with exact arrival-time equivalence
     `mem_pccVelocityWindow_iff_arrival_in_green` and nonemptiness criterion;
   - PCC+ shockwave-adjusted distance `pccPlusAdjustedDistance` and its characterization
     `pccPlusAdjustedDistance_le_iff`.
3. **Mixed-platoon slacked velocity window and optimal equilibrium velocity bridge**:
   - slacked velocity cap `mixedPlatoonVelocityCap` and `mixedPlatoonVelocityWindow`, subset
     inclusion `mixedPlatoonVelocityWindow_subset_pccVelocityWindow`, strict bounds with
     `table2OptimalVelocity` and `table4VMax`, and global throughput optimality via
     `isMaxOn_throughputOfHeadway_table2OptimalVelocity`.
4. **Four-state event-triggered CAV switching law and ATTD**:
   - four-state automaton `CAVControlMode` (`uncontrolled`, `computed`, `controlled`, `recomputed`),
     transition function `nextCAVControlMode`, and acceleration selector `cavEventTriggeredAccel`;
   - free-flow control-zone travel time `freeFlowControlZoneTime`, vehicle delay
     `vehicleTravelTimeDelay`, and Average Travel Time Delay `averageTravelTimeDelay`, with
     Mean-Value-Theorem nonnegativity `averageTravelTimeDelay_nonneg_of_trajectories`.

## Main declarations

- `Papers.arxiv_2010_16105.exists_feasible_strictly_larger_bolzaCost_table2_ovm`.
- `Papers.arxiv_2010_16105.greenPhaseDuration`,
  `Papers.arxiv_2010_16105.pccVelocityLow`,
  `Papers.arxiv_2010_16105.pccVelocityHigh`,
  `Papers.arxiv_2010_16105.pccVelocityWindow`,
  `Papers.arxiv_2010_16105.targetTravelDuration`,
  `Papers.arxiv_2010_16105.targetArrivalTime`,
  `Papers.arxiv_2010_16105.mem_pccVelocityWindow_iff_arrival_in_green`,
  `Papers.arxiv_2010_16105.pccPlusAdjustedDistance`,
  `Papers.arxiv_2010_16105.pccPlusAdjustedDistance_le_iff`.
- `Papers.arxiv_2010_16105.mixedPlatoonVelocityCap`,
  `Papers.arxiv_2010_16105.mixedPlatoonVelocityWindow`,
  `Papers.arxiv_2010_16105.mixedPlatoonVelocityCap_strict_between`,
  `Papers.arxiv_2010_16105.mixedPlatoonVelocityWindow_subset_pccVelocityWindow`,
  `Papers.arxiv_2010_16105.mixedPlatoonVelocityWindow_contains_table2OptimalVelocity`.
- `Papers.arxiv_2010_16105.CAVControlMode`,
  `Papers.arxiv_2010_16105.nextCAVControlMode`,
  `Papers.arxiv_2010_16105.cavEventTriggeredAccel`,
  `Papers.arxiv_2010_16105.freeFlowControlZoneTime`,
  `Papers.arxiv_2010_16105.vehicleTravelTimeDelay`,
  `Papers.arxiv_2010_16105.averageTravelTimeDelay`,
  `Papers.arxiv_2010_16105.averageTravelTimeDelay_nonneg_of_trajectories`.

## Source correspondence

- `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`):
  - Section 3.3.4:
    `exists_feasible_strictly_larger_bolzaCost_table2_ovm`
  - Section 3.4.1:
    - : `greenPhaseDuration`, `pccVelocityLow`, `pccVelocityHigh`,
      `pccVelocityWindow`, `targetTravelDuration`, `targetArrivalTime`
    - : `pccPlusAdjustedDistance`
  - Section 3.4.2:
    - : `mixedPlatoonVelocityCap`, `mixedPlatoonVelocityWindow`
    - : `CAVControlMode`, `nextCAVControlMode`, `cavEventTriggeredAccel`
  - Section 4.1:
    `freeFlowControlZoneTime`, `vehicleTravelTimeDelay`, `averageTravelTimeDelay`,
    `averageTravelTimeDelay_nonneg_of_trajectories`.

## Formalization Notes

Equation (34) writes $\arg\max_{u(t)} J$, whereas Sections 3.3.1
and 4 minimize fuel consumption and terminal state error (`IsOptimalPlatoonTrajectory`);
`exists_feasible_strictly_larger_bolzaCost_table2_ovm` constructs a feasible braking trajectory
for a $1 + 1$ calibrated OVM platoon whose cost `platoonBolzaCost` strictly exceeds that of the
zero-tracking-error equilibrium trajectory from the same initial state. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2010_16105

/-! ### 2a. Explicit ODE construction for the `\arg\max` disproof on a 1 + 1 OVM platoon -/

private noncomputable def twoVehOVMField (κ V₁ V₂ C₁ C₂ L_veh u_const : ℝ) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  fun s ↦ (s.2, ![u_const, ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh (s.1 0 - s.1 1) 0 (s.2 1)])

private lemma twoVehOVMField_lipschitz
    {κ V₁ V₂ C₁ C₂ L_veh : ℝ} (hκ : 0 ≤ κ) (hV₂ : 0 ≤ V₂) (hC₁ : 0 ≤ C₁) (u_const : ℝ) :
    LipschitzWith ⟨max 1 (κ * V₂ * C₁ * 2 + κ),
      le_max_of_le_right (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hκ hV₂) hC₁)
        zero_le_two) hκ)⟩
      (twoVehOVMField κ V₁ V₂ C₁ C₂ L_veh u_const) := by
  have htanh_lip : LipschitzWith 1 Real.tanh := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_tanh x).differentiableAt) ?_
    intro x
    rw [(Real.hasDerivAt_tanh x).deriv, Real.nnNorm_of_nonneg (by positivity)]
    have hcosh : (1 : ℝ) ≤ Real.cosh x := Real.one_le_cosh x
    have hle : (Real.cosh x ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      nlinarith
    exact NNReal.coe_le_coe.mp (by simpa using hle)
  let cF : ℝ := κ * V₂ * C₁ * 2 + κ
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  have h10 : dist (s₁.1 0) (s₂.1 0) ≤ dist s₁ s₂ :=
    (dist_le_pi_dist s₁.1 s₂.1 0).trans (le_max_left _ _)
  have h11 : dist (s₁.1 1) (s₂.1 1) ≤ dist s₁ s₂ :=
    (dist_le_pi_dist s₁.1 s₂.1 1).trans (le_max_left _ _)
  have h20 : dist (s₁.2 0) (s₂.2 0) ≤ dist s₁ s₂ :=
    (dist_le_pi_dist s₁.2 s₂.2 0).trans (le_max_right _ _)
  have h21 : dist (s₁.2 1) (s₂.2 1) ≤ dist s₁ s₂ :=
    (dist_le_pi_dist s₁.2 s₂.2 1).trans (le_max_right _ _)
  have hV_lip :
      |ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₁.1 0 - s₁.1 1) -
          ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₂.1 0 - s₂.1 1)| ≤
        V₂ * C₁ * (2 * dist s₁ s₂) := by
    simp only [ovmDesiredVelocity_apply]
    have hdiff :
        V₁ + V₂ * Real.tanh (C₁ * (s₁.1 0 - s₁.1 1 - L_veh) - C₂) -
            (V₁ + V₂ * Real.tanh (C₁ * (s₂.1 0 - s₂.1 1 - L_veh) - C₂)) =
          V₂ * (Real.tanh (C₁ * (s₁.1 0 - s₁.1 1 - L_veh) - C₂) -
            Real.tanh (C₁ * (s₂.1 0 - s₂.1 1 - L_veh) - C₂)) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg hV₂]
    have ht := htanh_lip.dist_le_mul
      (C₁ * (s₁.1 0 - s₁.1 1 - L_veh) - C₂) (C₁ * (s₂.1 0 - s₂.1 1 - L_veh) - C₂)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at ht
    have harg :
        |(C₁ * (s₁.1 0 - s₁.1 1 - L_veh) - C₂) - (C₁ * (s₂.1 0 - s₂.1 1 - L_veh) - C₂)| =
          C₁ * |(s₁.1 0 - s₂.1 0) - (s₁.1 1 - s₂.1 1)| := by
      have hr : (C₁ * (s₁.1 0 - s₁.1 1 - L_veh) - C₂) -
          (C₁ * (s₂.1 0 - s₂.1 1 - L_veh) - C₂) =
          C₁ * ((s₁.1 0 - s₂.1 0) - (s₁.1 1 - s₂.1 1)) := by ring
      rw [hr, abs_mul, abs_of_nonneg hC₁]
    have htri : |(s₁.1 0 - s₂.1 0) - (s₁.1 1 - s₂.1 1)| ≤ 2 * dist s₁ s₂ := by
      calc |(s₁.1 0 - s₂.1 0) - (s₁.1 1 - s₂.1 1)|
          ≤ |s₁.1 0 - s₂.1 0| + |s₁.1 1 - s₂.1 1| := abs_sub _ _
        _ = dist (s₁.1 0) (s₂.1 0) + dist (s₁.1 1) (s₂.1 1) := by simp [Real.dist_eq]
        _ ≤ dist s₁ s₂ + dist s₁ s₂ := add_le_add h10 h11
        _ = 2 * dist s₁ s₂ := by ring
    calc V₂ * |Real.tanh (C₁ * (s₁.1 0 - s₁.1 1 - L_veh) - C₂) -
          Real.tanh (C₁ * (s₂.1 0 - s₂.1 1 - L_veh) - C₂)|
        ≤ V₂ * (C₁ * |(s₁.1 0 - s₂.1 0) - (s₁.1 1 - s₂.1 1)|) :=
          mul_le_mul_of_nonneg_left (ht.trans_eq harg) hV₂
      _ ≤ V₂ * (C₁ * (2 * dist s₁ s₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hC₁) hV₂
      _ = V₂ * C₁ * (2 * dist s₁ s₂) := by ring
  have hF_lip :
      |ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh (s₁.1 0 - s₁.1 1) 0 (s₁.2 1) -
          ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh (s₂.1 0 - s₂.1 1) 0 (s₂.2 1)| ≤
        cF * dist s₁ s₂ := by
    simp only [ovmCarFollowing_apply]
    have hdiff :
        κ * (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₁.1 0 - s₁.1 1) - s₁.2 1) -
            κ * (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₂.1 0 - s₂.1 1) - s₂.2 1) =
          κ * ((ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₁.1 0 - s₁.1 1) -
              ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₂.1 0 - s₂.1 1)) - (s₁.2 1 - s₂.2 1)) := by
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hκ]
    have htri := abs_sub
      (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₁.1 0 - s₁.1 1) -
        ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₂.1 0 - s₂.1 1))
      (s₁.2 1 - s₂.2 1)
    have h21' : |s₁.2 1 - s₂.2 1| ≤ dist s₁ s₂ := by simpa [Real.dist_eq] using h21
    calc κ * |(ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₁.1 0 - s₁.1 1) -
            ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₂.1 0 - s₂.1 1)) - (s₁.2 1 - s₂.2 1)|
        ≤ κ * (|ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₁.1 0 - s₁.1 1) -
            ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh (s₂.1 0 - s₂.1 1)| + |s₁.2 1 - s₂.2 1|) :=
          mul_le_mul_of_nonneg_left htri hκ
      _ ≤ κ * (V₂ * C₁ * (2 * dist s₁ s₂) + dist s₁ s₂) :=
          mul_le_mul_of_nonneg_left (add_le_add hV_lip h21') hκ
      _ = cF * dist s₁ s₂ := by simp only [cF]; ring
  have hKnn : (0 : ℝ) ≤ max 1 cF := le_trans zero_le_one (le_max_left 1 cF)
  change dist (twoVehOVMField κ V₁ V₂ C₁ C₂ L_veh u_const s₁)
      (twoVehOVMField κ V₁ V₂ C₁ C₂ L_veh u_const s₂) ≤
      max 1 cF * dist s₁ s₂
  rw [Prod.dist_eq, twoVehOVMField, twoVehOVMField]
  refine max_le ?_ ?_
  · rw [dist_pi_le_iff (mul_nonneg hKnn dist_nonneg)]
    intro i
    fin_cases i
    · calc dist (s₁.2 0) (s₂.2 0) ≤ 1 * dist s₁ s₂ := by simpa using h20
        _ ≤ max 1 cF * dist s₁ s₂ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · calc dist (s₁.2 1) (s₂.2 1) ≤ 1 * dist s₁ s₂ := by simpa using h21
        _ ≤ max 1 cF * dist s₁ s₂ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · rw [dist_pi_le_iff (mul_nonneg hKnn dist_nonneg)]
    intro i
    fin_cases i
    · change dist u_const u_const ≤ max 1 cF * dist s₁ s₂
      rw [dist_self]
      exact mul_nonneg hKnn dist_nonneg
    · calc dist (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh (s₁.1 0 - s₁.1 1) 0 (s₁.2 1))
            (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh (s₂.1 0 - s₂.1 1) 0 (s₂.2 1))
          = |ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh (s₁.1 0 - s₁.1 1) 0 (s₁.2 1) -
              ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh (s₂.1 0 - s₂.1 1) 0 (s₂.2 1)| := Real.dist_eq _ _
        _ ≤ cF * dist s₁ s₂ := hF_lip
        _ ≤ max 1 cF * dist s₁ s₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

private noncomputable def table2DStar : ℝ :=
  ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh table2OptimalVelocity

private noncomputable def table2OVM : ℝ → ℝ → ℝ → ℝ :=
  ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh

private noncomputable def table2EqPos (i : Fin 2) (t : ℝ) : ℝ :=
  -table2OptimalVelocity * (1 / 10) + table2OptimalVelocity * t - (i.val : ℝ) * table2DStar

private noncomputable def table2EqVel (_ : Fin 2) (_ : ℝ) : ℝ :=
  table2OptimalVelocity

private noncomputable def table2BrakingLipConst : NNReal :=
  ⟨max 1 (table2Kappa * table2V2 * table2C1 * 2 + table2Kappa),
    le_trans zero_le_one (le_max_left _ _)⟩

private noncomputable def table2BrakingSol : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  ODE.globalSolution
    (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh (-1))
    (twoVehOVMField_lipschitz table2Kappa_pos.le table2V2_pos.le table2C1_pos.le (-1 : ℝ))
    (fun i ↦ table2EqPos i 0, fun i ↦ table2EqVel i 0)

private noncomputable def table2BrakingPos (i : Fin 2) (t : ℝ) : ℝ :=
  (table2BrakingSol t).1 i

private noncomputable def table2BrakingVel (i : Fin 2) (t : ℝ) : ℝ :=
  (table2BrakingSol t).2 i

private lemma isCarFollowingEquilibrium_table2OVM :
    IsCarFollowingEquilibrium table2OVM table2DStar table2OptimalVelocity := by
  rw [table2OVM,
    isCarFollowingEquilibrium_ovm_iff table2Kappa_pos.ne' table2V2_pos table2C1_pos.ne']
  exact ⟨⟨by linarith [table2OptimalVelocity_mem_Ioo.1, table2V2_pos],
    table2OptimalVelocity_mem_Ioo.2⟩, rfl⟩

private lemma table2BrakingSol_kinematics :
    table2BrakingSol 0 = (fun i ↦ table2EqPos i 0, fun i ↦ table2EqVel i 0) ∧
    (∀ t : ℝ, ∀ j : Fin 2, HasDerivAt (table2BrakingPos j) (table2BrakingVel j t) t) ∧
    (∀ t : ℝ, HasDerivAt (table2BrakingVel 0) (-1) t) ∧
    (∀ t : ℝ, HasDerivAt (table2BrakingVel 1)
      (table2OVM (headwayDist table2BrakingPos 0 t)
        (relVelocity table2BrakingVel 0 t) (table2BrakingVel 1 t)) t) ∧
    (∀ t : ℝ, table2BrakingVel 0 t = table2OptimalVelocity - t) ∧
    (∀ t : ℝ, table2BrakingPos 0 t =
      table2EqPos 0 0 + table2OptimalVelocity * t - t ^ 2 / 2) := by
  let field := twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh (-1)
  have hK_lip := twoVehOVMField_lipschitz (V₁ := table2V1) (C₂ := table2C2) (L_veh := table2Lveh)
    table2Kappa_pos.le table2V2_pos.le table2C1_pos.le (-1 : ℝ)
  let s₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun i ↦ table2EqPos i 0, fun i ↦ table2EqVel i 0)
  have hγ₀ : table2BrakingSol 0 = s₀ := ODE.globalSolution_zero field hK_lip s₀
  have hγ_deriv : ∀ t : ℝ, HasDerivAt table2BrakingSol (field (table2BrakingSol t)) t :=
    ODE.hasDerivAt_globalSolution field hK_lip s₀
  have hx_deriv : ∀ t : ℝ, ∀ j : Fin 2,
      HasDerivAt (table2BrakingPos j) (table2BrakingVel j t) t :=
    fun t j ↦ (hasDerivAt_pi.mp (hγ_deriv t).fst) j
  have hv_deriv_0 : ∀ t : ℝ, HasDerivAt (table2BrakingVel 0) (-1) t := fun t ↦ by
    have hpi := (hasDerivAt_pi.mp (hγ_deriv t).snd) 0
    have hval : (field (table2BrakingSol t)).2 0 = -1 := by simp [field, twoVehOVMField]
    rwa [hval] at hpi
  have hv_deriv_1 : ∀ t : ℝ, HasDerivAt (table2BrakingVel 1)
      (table2OVM (headwayDist table2BrakingPos 0 t)
        (relVelocity table2BrakingVel 0 t) (table2BrakingVel 1 t)) t := fun t ↦ by
    have hpi := (hasDerivAt_pi.mp (hγ_deriv t).snd) 1
    have h0c : Fin.castSucc (0 : Fin 1) = 0 := rfl
    have h0s : Fin.succ (0 : Fin 1) = 1 := rfl
    have hval : (field (table2BrakingSol t)).2 1 =
        table2OVM (headwayDist table2BrakingPos 0 t)
          (relVelocity table2BrakingVel 0 t) (table2BrakingVel 1 t) := by
      simp only [field, twoVehOVMField, Matrix.cons_val_one, Matrix.cons_val_zero, table2OVM,
        headwayDist_apply, relVelocity_apply, h0c, h0s, table2BrakingPos, table2BrakingVel,
        ovmCarFollowing_apply]
    rwa [hval] at hpi
  have hv0_eq : ∀ t : ℝ, table2BrakingVel 0 t = table2OptimalVelocity - t := fun t ↦ by
    have hdiff : ∀ s : ℝ,
        HasDerivAt (fun r ↦ table2BrakingVel 0 r - (table2OptimalVelocity - r)) 0 s := fun s ↦ by
      have hlin : HasDerivAt (fun r ↦ table2OptimalVelocity - r) (-1) s :=
        ((hasDerivAt_const s table2OptimalVelocity).sub
          (hasDerivAt_id s)).congr_deriv (by norm_num)
      exact ((hv_deriv_0 s).sub hlin).congr_deriv (by norm_num)
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hdiff s).differentiableAt) (fun s ↦ (hdiff s).deriv) t 0
    have hinit : table2BrakingVel 0 0 = table2OptimalVelocity := by
      simp [table2BrakingVel, hγ₀, s₀, table2EqVel]
    linarith [hinit, hconst]
  have hx0_eq : ∀ t : ℝ,
      table2BrakingPos 0 t = table2EqPos 0 0 + table2OptimalVelocity * t - t ^ 2 / 2 := fun t ↦ by
    have hdiff : ∀ s : ℝ, HasDerivAt
        (fun r ↦ table2BrakingPos 0 r -
          (table2EqPos 0 0 + table2OptimalVelocity * r - r ^ 2 / 2)) 0 s := fun s ↦ by
      have hquad : HasDerivAt
          (fun r ↦ table2EqPos 0 0 + table2OptimalVelocity * r - r ^ 2 / 2)
          (table2OptimalVelocity - s) s := by
        have h1 : HasDerivAt (fun r ↦ table2EqPos 0 0 + table2OptimalVelocity * r)
            (0 + table2OptimalVelocity * 1) s :=
          (hasDerivAt_const s (table2EqPos 0 0)).add
            ((hasDerivAt_id s).const_mul table2OptimalVelocity)
        have h2 : HasDerivAt (fun r ↦ r ^ 2 / 2) (((2 : ℝ) * s ^ 1) / 2) s :=
          (hasDerivAt_pow 2 s).div_const (2 : ℝ)
        exact (h1.sub h2).congr_deriv (by ring)
      have hpx := hx_deriv s 0
      rw [hv0_eq s] at hpx
      exact (hpx.sub hquad).congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hdiff s).differentiableAt) (fun s ↦ (hdiff s).deriv) t 0
    have hinit : table2BrakingPos 0 0 = table2EqPos 0 0 := by simp [table2BrakingPos, hγ₀, s₀]
    have h0_eval : table2EqPos 0 0 + table2OptimalVelocity * 0 - 0 ^ 2 / 2 = table2EqPos 0 0 := by
      ring
    linarith [hinit, h0_eval, hconst]
  exact ⟨hγ₀, hx_deriv, hv_deriv_0, hv_deriv_1, hv0_eq, hx0_eq⟩

private lemma table2BrakingSol_dist_le :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10),
      dist (table2BrakingSol t) (fun i ↦ table2EqPos i t, fun i ↦ table2EqVel i t) ≤ 1 / 5 := by
  intro t htm
  let field := twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh (-1)
  let K := table2BrakingLipConst
  have hK_lip : LipschitzWith K field :=
    twoVehOVMField_lipschitz table2Kappa_pos.le table2V2_pos.le table2C1_pos.le (-1 : ℝ)
  let s₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun i ↦ table2EqPos i 0, fun i ↦ table2EqVel i 0)
  have hγ₀ : table2BrakingSol 0 = s₀ := ODE.globalSolution_zero field hK_lip s₀
  have hγ_deriv : ∀ s : ℝ, HasDerivAt table2BrakingSol (field (table2BrakingSol s)) s :=
    ODE.hasDerivAt_globalSolution field hK_lip s₀
  let γ_eq : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    fun s ↦ (fun i ↦ table2EqPos i s, fun i ↦ table2EqVel i s)
  obtain ⟨_, _, htraj_eq⟩ := isNonlinearPlatoonTrajectory_equilibrium (n := 1)
    isCarFollowingEquilibrium_table2OVM (-table2OptimalVelocity * (1 / 10))
  have hsub_eq := (isNonlinearPlatoonTrajectory_univ_iff table2OVM
    table2EqPos table2EqVel 0).mp htraj_eq
  have hγeq_deriv : ∀ s : ℝ, HasDerivAt γ_eq
      (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
        (γ_eq s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ fun i : Fin 2 ↦ table2EqPos i r)
        (fun i ↦ table2EqVel i s) s := hasDerivAt_pi.mpr fun j ↦ hsub_eq.1 s j
    have h2 : HasDerivAt (fun r ↦ fun i : Fin 2 ↦ table2EqVel i r)
        (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
          (γ_eq s)).2 s := by
      rw [hasDerivAt_pi, Fin.forall_fin_two]
      refine ⟨hsub_eq.2.1 s, ?_⟩
      have h0c : Fin.castSucc (0 : Fin 1) = 0 := rfl
      have h0s : Fin.succ (0 : Fin 1) = 1 := rfl
      have hr0 : relVelocity table2EqVel 0 s = 0 := by simp [table2EqVel]
      have heq_val :
          (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
            (γ_eq s)).2 1 =
            table2OVM (headwayDist table2EqPos 0 s) (relVelocity table2EqVel 0 s)
              (table2EqVel 1 s) := by
        simp only [twoVehOVMField, Matrix.cons_val_one, Matrix.cons_val_zero, γ_eq, table2OVM,
          headwayDist_apply, h0c, h0s, hr0]
      change HasDerivAt (table2EqVel (Fin.succ 0)) _ s
      rw [heq_val]
      exact hsub_eq.2.2 s 0
    exact h1.prodMk h2
  have hbound := dist_le_of_approx_trajectories_ODE
    (v := fun _ s ↦ field s) (hv := fun _ ↦ hK_lip)
    (f := table2BrakingSol) (g := γ_eq) (a := 0) (b := t) (δ := 0) (εf := 0) (εg := 1)
    (hf := fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt)
    (hf' := fun s _ ↦ (hγ_deriv s).hasDerivWithinAt)
    (f_bound := fun _ _ ↦ by simp)
    (hg := fun s _ ↦ (hγeq_deriv s).continuousAt.continuousWithinAt)
    (hg' := fun s _ ↦ (hγeq_deriv s).hasDerivWithinAt)
    (g_bound := fun s _ ↦ by
      rw [Prod.dist_eq]
      refine max_le (by simp [field, twoVehOVMField]) ?_
      rw [dist_pi_le_iff zero_le_one, Fin.forall_fin_two]
      refine ⟨by change dist (0 : ℝ) (-1 : ℝ) ≤ 1; rw [Real.dist_eq]; norm_num, ?_⟩
      change dist (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
          (table2EqPos 0 s - table2EqPos 1 s) 0 (table2EqVel 1 s))
        (ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
          (table2EqPos 0 s - table2EqPos 1 s) 0 (table2EqVel 1 s)) ≤ 1
      rw [dist_self]; exact zero_le_one)
    (ha := by change dist (table2BrakingSol 0) (γ_eq 0) ≤ 0; rw [hγ₀, dist_le_zero])
    t ⟨htm.1, le_rfl⟩
  rw [zero_add, sub_zero] at hbound
  have hK_coe : (K : ℝ) = max 1 (table2Kappa * table2V2 * table2C1 * 2 + table2Kappa) := rfl
  have hK_lt3 : (K : ℝ) < 3 := by
    rw [hK_coe, max_lt_iff, table2Kappa_def, table2V2_def, table2C1_def]; constructor <;> norm_num
  have hK_pos : (0 : ℝ) < K := by
    rw [hK_coe]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_gr : gronwallBound 0 K 1 t ≤ 1 / 5 := by
    rw [gronwallBound_of_K_ne_0 hK_pos.ne']
    have hKt : 0 ≤ (K : ℝ) * t ∧ (K : ℝ) * t ≤ 3 / 10 :=
      ⟨mul_nonneg hK_pos.le htm.1, by nlinarith [htm.2]⟩
    have hexp : Real.exp ((K : ℝ) * t) ≤ 1 / (1 - (K : ℝ) * t) :=
      Real.exp_bound_div_one_sub_of_interval hKt.1 (by linarith)
    have hstep : Real.exp ((K : ℝ) * t) - 1 ≤ (K : ℝ) * t / (1 - (K : ℝ) * t) := by
      have h1 : 1 / (1 - (K : ℝ) * t) - 1 = (K : ℝ) * t / (1 - (K : ℝ) * t) := by
        field_simp [show 1 - (K : ℝ) * t ≠ 0 by linarith]; ring
      linarith
    have hdiv :
        (1 : ℝ) * (Real.exp ((K : ℝ) * t) - 1) / (K : ℝ) ≤ t / (1 - (K : ℝ) * t) := by
      rw [one_mul, div_le_iff₀ hK_pos]
      have hr : t / (1 - (K : ℝ) * t) * (K : ℝ) = (K : ℝ) * t / (1 - (K : ℝ) * t) := by ring
      linarith
    have hden : t / (1 - (K : ℝ) * t) ≤ (1 / 10) / (7 / 10) :=
      div_le_div₀ (by norm_num) htm.2 (by norm_num) (by linarith)
    have h0eq : (0 : ℝ) * Real.exp ((K : ℝ) * t) +
        1 / (K : ℝ) * (Real.exp ((K : ℝ) * t) - 1) =
        1 * (Real.exp ((K : ℝ) * t) - 1) / (K : ℝ) := by ring
    change (0 : ℝ) * Real.exp ((K : ℝ) * t) +
      1 / (K : ℝ) * (Real.exp ((K : ℝ) * t) - 1) ≤ 1 / 5
    rw [h0eq]
    linarith [show (1 / 10 : ℝ) / (7 / 10) = 1 / 7 by norm_num]
  exact hbound.trans h_gr

private lemma table2BrakingSol_isFeasible :
    IsFeasiblePlatoonTrajectory table2OVM table2Lveh 6 table4VMax table4AMin table4AMax 1
      0 (1 / 10) (fun i ↦ table2EqPos i 0) (fun i ↦ table2EqVel i 0)
      table2BrakingPos table2BrakingVel (fun _ ↦ -1) := by
  obtain ⟨hγ₀, hx_deriv, hv_deriv_0, hv_deriv_1, _, hx0_eq⟩ := table2BrakingSol_kinematics
  have h1213 := table2OptimalVelocity_mem_Ioo_twelve_thirteen
  have hd_gt : (17 : ℝ) < table2DStar :=
    table2_ovmEquilibriumHeadway_table2OptimalVelocity_gt_seventeen
  let γ_eq : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    fun t ↦ (fun i ↦ table2EqPos i t, fun i ↦ table2EqVel i t)
  rw [isFeasiblePlatoonTrajectory_iff, isSafePlatoonHeadwayOn_iff, isVelocityBoundedOn_iff,
    isAccelerationBoundedOn_iff]
  refine ⟨fun i ↦ by change (table2BrakingSol 0).1 i = _; rw [hγ₀],
    fun i ↦ by change (table2BrakingSol 0).2 i = _; rw [hγ₀],
    continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isNonlinearPlatoonTrajectory_iff]
    refine ⟨fun t _ j ↦ (hx_deriv t j).hasDerivWithinAt,
      fun t _ ↦ (hv_deriv_0 t).hasDerivWithinAt, fun t _ i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact (hv_deriv_1 t).hasDerivWithinAt
  · intro t htm i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hd := table2BrakingSol_dist_le t htm
    have hx0 : |table2BrakingPos 0 t - table2EqPos 0 t| ≤ 1 / 5 := by
      simpa [Real.dist_eq, table2BrakingPos, γ_eq] using
        ((dist_le_pi_dist (table2BrakingSol t).1 (γ_eq t).1 0).trans (le_max_left _ _)).trans
          (by simpa [Prod.dist_eq] using hd)
    have hx1 : |table2BrakingPos 1 t - table2EqPos 1 t| ≤ 1 / 5 := by
      simpa [Real.dist_eq, table2BrakingPos, γ_eq] using
        ((dist_le_pi_dist (table2BrakingSol t).1 (γ_eq t).1 1).trans (le_max_left _ _)).trans
          (by simpa [Prod.dist_eq] using hd)
    have h0c : Fin.castSucc (0 : Fin 1) = 0 := rfl
    have h0s : Fin.succ (0 : Fin 1) = 1 := rfl
    have heq0 : table2EqPos 0 t - table2EqPos 1 t = table2DStar := by simp [table2EqPos]
    rw [headwayDist_apply, h0c, h0s, table2Lveh_def]
    linarith [abs_sub_le_iff.mp hx0, abs_sub_le_iff.mp hx1]
  · intro t htm i
    have hd := table2BrakingSol_dist_le t htm
    have hvi : |table2BrakingVel i t - table2OptimalVelocity| ≤ 1 / 5 := by
      simpa [Real.dist_eq, table2BrakingVel, γ_eq, table2EqVel] using
        ((dist_le_pi_dist (table2BrakingSol t).2 (γ_eq t).2 i).trans (le_max_right _ _)).trans
          (by simpa [Prod.dist_eq] using hd)
    rw [Set.mem_Icc, table4VMax_def]
    constructor <;> linarith [abs_sub_le_iff.mp hvi, h1213.1, h1213.2]
  · intro t htm i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp only [platoonFullAccel_zero, Set.mem_Icc, table4AMin_def, table4AMax_def]
      constructor <;> norm_num
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      have hd := table2BrakingSol_dist_le t htm
      let K := table2BrakingLipConst
      have hK_lt3 : (K : ℝ) < 3 := by
        change max 1 (table2Kappa * table2V2 * table2C1 * 2 + table2Kappa) < 3
        rw [max_lt_iff, table2Kappa_def, table2V2_def, table2C1_def]; constructor <;> norm_num
      have hF_bd :
          |table2OVM (headwayDist table2BrakingPos 0 t)
            (relVelocity table2BrakingVel 0 t) (table2BrakingVel 1 t)| ≤ 3 / 5 := by
        have h0c : Fin.castSucc (0 : Fin 1) = 0 := rfl
        have h0s : Fin.succ (0 : Fin 1) = 1 := rfl
        have heq_f : table2OVM table2DStar 0 table2OptimalVelocity = 0 :=
          (isCarFollowingEquilibrium_iff _ _ _).mp isCarFollowingEquilibrium_table2OVM
        have h0eq : table2EqPos 0 t - table2EqPos 1 t = table2DStar := by simp [table2EqPos]
        have hsame :
            (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
                (table2BrakingSol t)).2 1 -
              (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
                (γ_eq t)).2 1 =
              table2OVM (headwayDist table2BrakingPos 0 t)
                (relVelocity table2BrakingVel 0 t) (table2BrakingVel 1 t) := by
          have h2 : ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
              (table2EqPos 0 t - table2EqPos 1 t) 0 (table2EqVel 1 t) = 0 := by
            rw [h0eq]; exact heq_f
          simp only [twoVehOVMField, Matrix.cons_val_one, Matrix.cons_val_zero, table2BrakingPos,
            table2BrakingVel, γ_eq, h2, sub_zero, table2OVM, ovmCarFollowing_apply,
            headwayDist_apply, h0c, h0s]
        have hlip_F :
            |(twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
                (table2BrakingSol t)).2 1 -
              (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
                (γ_eq t)).2 1| ≤
              (K : ℝ) * dist (table2BrakingSol t) (γ_eq t) := by
          have hL : dist (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
              0 (table2BrakingSol t))
            (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
              0 (γ_eq t)) ≤ (K : ℝ) * dist (table2BrakingSol t) (γ_eq t) :=
            (twoVehOVMField_lipschitz (V₁ := table2V1) (C₂ := table2C2)
              (L_veh := table2Lveh) table2Kappa_pos.le table2V2_pos.le
              table2C1_pos.le (0 : ℝ)).dist_le_mul (table2BrakingSol t) (γ_eq t)
          have hpi :
              dist ((twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
                  (table2BrakingSol t)).2 1)
                ((twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
                  (γ_eq t)).2 1) ≤
                dist (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
                    (table2BrakingSol t))
                  (twoVehOVMField table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh 0
                    (γ_eq t)) := by
            rw [Prod.dist_eq]
            exact (dist_le_pi_dist _ _ (1 : Fin 2)).trans (le_max_right _ _)
          rw [← Real.dist_eq]
          exact hpi.trans hL
        rw [← hsame]
        nlinarith [hlip_F, hK_lt3, hd, (dist_nonneg : 0 ≤ dist (table2BrakingSol t) (γ_eq t))]
      rw [platoonFullAccel_succ, Set.mem_Icc, table4AMin_def, table4AMax_def]
      have h1eq : (Fin.succ 0 : Fin 2) = 1 := rfl
      rw [h1eq]
      have habs := abs_le.mp hF_bd
      constructor <;> linarith [habs.1, habs.2]
  · rw [isRelaxedStopLineTerminal_iff]
    have hx_tf : table2BrakingPos 0 (1 / 10) = -1 / 200 := by
      rw [hx0_eq (1 / 10)]
      simp only [table2EqPos, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]
      ring
    rw [hx_tf]; norm_num

private lemma table2Eq_bolzaCost_lt_two
    (hterm_eq : platoonTerminalCost table4Omega1 table4Omega2 0 table2OptimalVelocity
      (fun i ↦ table2EqPos i (1 / 10)) (fun i ↦ table2EqVel i (1 / 10)) = 0) :
    platoonBolzaCost table4Omega1 table4Omega2 0 table2OptimalVelocity
        table1Alpha table1Beta1 table1Beta2 table1Mass table1D1 table1D2 table1D3
        0 (1 / 10) table2EqPos table2EqVel
        (platoonFullAccel table2OVM table2EqPos table2EqVel 0) < 2 := by
  have h1213 := table2OptimalVelocity_mem_Ioo_twelve_thirteen
  rw [platoonBolzaCost_apply, hterm_eq, zero_add]
  have ha_eq : ∀ (t : ℝ) (i : Fin 2),
      platoonFullAccel table2OVM table2EqPos table2EqVel 0 i t = 0 := fun t i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact platoonFullAccel_zero table2OVM table2EqPos table2EqVel 0 t
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      have h0c : Fin.castSucc (0 : Fin 1) = 0 := rfl
      have h0s : Fin.succ (0 : Fin 1) = 1 := rfl
      have h0eq : table2EqPos 0 t - table2EqPos 1 t = table2DStar := by simp [table2EqPos]
      have hreq : table2EqVel 0 t - table2EqVel 1 t = 0 := by simp [table2EqVel]
      rw [platoonFullAccel_succ, headwayDist_apply, relVelocity_apply, h0c, h0s, h0eq, hreq]
      exact (isCarFollowingEquilibrium_iff _ _ _).mp isCarFollowingEquilibrium_table2OVM
  have hfuel_le : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10),
      platoonFuelRate table1Alpha table1Beta1 table1Beta2 table1Mass table1D1 table1D2 table1D3
        (fun i ↦ table2EqVel i t)
        (fun i ↦ platoonFullAccel table2OVM table2EqPos table2EqVel 0 i t) ≤ 4 := fun t _ ↦ by
    have hrate_each :
        akcelikFuelRate table1Alpha table1Beta1 table1Beta2 table1Mass table1D1 table1D2 table1D3
          table2OptimalVelocity 0 ≤ 2 := by
      rw [akcelikFuelRate_eq_max_sq, akcelikDrivePower_apply]
      have hpow1 : table2OptimalVelocity ≤ 13 := h1213.2.le
      have hpow2 : table2OptimalVelocity ^ 2 ≤ 169 := by nlinarith [h1213.1]
      have hpow3 : table2OptimalVelocity ^ 3 ≤ 2197 := by nlinarith [h1213.1]
      have hpoly : table1D1 * table2OptimalVelocity + table1D2 * table2OptimalVelocity ^ 2 +
          table1D3 * table2OptimalVelocity ^ 3 + table1Mass * 0 * table2OptimalVelocity ≤ 10 := by
        rw [table1D1_def, table1D2_def, table1D3_def]; nlinarith
      have hmax : max 0 (table1D1 * table2OptimalVelocity + table1D2 * table2OptimalVelocity ^ 2 +
          table1D3 * table2OptimalVelocity ^ 3 + table1Mass * 0 * table2OptimalVelocity) ≤ 10 :=
        max_le (by norm_num) hpoly
      rw [table1Alpha_def, table1Beta1_def, max_self 0]; linarith
    rw [platoonFuelRate_apply, Fin.sum_univ_two]
    simp only [ha_eq, table2EqVel]; linarith
  have hint_eq : IntervalIntegrable
      (fun t ↦ platoonFuelRate table1Alpha table1Beta1 table1Beta2 table1Mass table1D1 table1D2
        table1D3 (fun i ↦ table2EqVel i t)
        (fun i ↦ platoonFullAccel table2OVM table2EqPos table2EqVel 0 i t))
      MeasureTheory.volume 0 (1 / 10) := by
    have hfun : (fun t ↦ platoonFuelRate table1Alpha table1Beta1 table1Beta2 table1Mass table1D1
        table1D2 table1D3 (fun i ↦ table2EqVel i t)
        (fun i ↦ platoonFullAccel table2OVM table2EqPos table2EqVel 0 i t)) =
        fun _ ↦ platoonFuelRate (n := 1) table1Alpha table1Beta1 table1Beta2 table1Mass table1D1
          table1D2 table1D3 (fun (_ : Fin 2) ↦ table2OptimalVelocity)
          (fun (_ : Fin 2) ↦ (0 : ℝ)) := by
      ext t; congr 1; ext i; exact ha_eq t i
    rw [hfun]; exact intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_eq
    intervalIntegrable_const hfuel_le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

private lemma table2BrakingSol_bolzaCost_ge_hundred :
    100 ≤ platoonBolzaCost table4Omega1 table4Omega2 0 table2OptimalVelocity
      table1Alpha table1Beta1 table1Beta2 table1Mass table1D1 table1D2 table1D3
      0 (1 / 10) table2BrakingPos table2BrakingVel
      (platoonFullAccel table2OVM table2BrakingPos table2BrakingVel (fun _ ↦ -1)) := by
  obtain ⟨_, hx_deriv, hv_deriv_0, hv_deriv_1, hv0_eq, _⟩ := table2BrakingSol_kinematics
  have h1213 := table2OptimalVelocity_mem_Ioo_twelve_thirteen
  let γ_eq : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    fun t ↦ (fun i ↦ table2EqPos i t, fun i ↦ table2EqVel i t)
  have hv_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10), ∀ i : Fin 2, 0 ≤ table2BrakingVel i t :=
    fun t htm i ↦ by
      have hd := table2BrakingSol_dist_le t htm
      have hvi : |table2BrakingVel i t - table2OptimalVelocity| ≤ 1 / 5 := by
        simpa [Real.dist_eq, table2BrakingVel, γ_eq, table2EqVel] using
          ((dist_le_pi_dist (table2BrakingSol t).2 (γ_eq t).2 i).trans (le_max_right _ _)).trans
            (by simpa [Prod.dist_eq] using hd)
      linarith [abs_sub_le_iff.mp hvi, h1213.1]
  have hint_pert : IntervalIntegrable
      (fun t ↦ platoonFuelRate table1Alpha table1Beta1 table1Beta2 table1Mass table1D1 table1D2
        table1D3 (fun i ↦ table2BrakingVel i t)
        (fun i ↦ platoonFullAccel table2OVM table2BrakingPos table2BrakingVel (fun _ ↦ -1) i t))
      MeasureTheory.volume 0 (1 / 10) := by
    have hc_v : ∀ i : Fin 2, Continuous (table2BrakingVel i) := fun i ↦
      continuous_iff_continuousAt.mpr fun t ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
        · exact (hv_deriv_0 t).continuousAt
        · obtain rfl : k = 0 := Subsingleton.elim k 0
          exact (hv_deriv_1 t).continuousAt
    have hc_x : ∀ i : Fin 2, Continuous (table2BrakingPos i) := fun i ↦
      continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t i).continuousAt
    have hc_a : ∀ i : Fin 2,
        Continuous (fun t ↦
          platoonFullAccel table2OVM table2BrakingPos table2BrakingVel (fun _ ↦ -1) i t) :=
      fun i ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
        · simp only [platoonFullAccel_zero]; exact continuous_const
        · obtain rfl : k = 0 := Subsingleton.elim k 0
          have h0c : Fin.castSucc (0 : Fin 1) = 0 := rfl
          have h0s : Fin.succ (0 : Fin 1) = 1 := rfl
          have hfun : (fun t ↦ platoonFullAccel table2OVM table2BrakingPos table2BrakingVel
              (fun _ ↦ -1) (Fin.succ 0) t) =
              fun t ↦ ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
                (table2BrakingPos 0 t - table2BrakingPos 1 t)
                (table2BrakingVel 0 t - table2BrakingVel 1 t) (table2BrakingVel 1 t) := by
            ext t; rw [platoonFullAccel_succ, headwayDist_apply, relVelocity_apply, h0c, h0s]
            rfl
          rw [hfun]
          simp only [ovmCarFollowing_apply, ovmDesiredVelocity_apply]
          exact continuous_const.mul ((continuous_const.add (continuous_const.mul
            (Real.continuous_tanh.comp (((continuous_const.mul
              (((hc_x 0).sub (hc_x 1)).sub continuous_const)).sub continuous_const))))).sub
              (hc_v 1))
    have hcont : Continuous (fun t ↦ platoonFuelRate table1Alpha table1Beta1 table1Beta2
        table1Mass table1D1 table1D2 table1D3 (fun i ↦ table2BrakingVel i t)
        (fun i ↦ platoonFullAccel table2OVM table2BrakingPos table2BrakingVel
          (fun _ ↦ -1) i t)) := by
      simp only [platoonFuelRate_apply]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        (akcelikFuelRate_continuous table1Alpha table1Beta1 table1Beta2 table1Mass table1D1
          table1D2 table1D3).comp ((hc_v i).prodMk (hc_a i))
    exact hcont.intervalIntegrable 0 (1 / 10)
  have hlb := platoonBolzaCost_ge_terminal_add_idle (n := 1)
    (ω₁ := table4Omega1) (ω₂ := table4Omega2) (x_tar := 0) (v_star := table2OptimalVelocity)
    (α := table1Alpha) (β₁ := table1Beta1) (β₂ := table1Beta2) (m := table1Mass)
    (d₁ := table1D1) (d₂ := table1D2) (d₃ := table1D3) (t₀ := 0) (t_f := 1 / 10)
    (x := table2BrakingPos) (v := table2BrakingVel)
    (a := platoonFullAccel table2OVM table2BrakingPos table2BrakingVel (fun _ ↦ -1))
    (by norm_num) table1Beta1_pos.le table1Beta2_pos.le table1Mass_pos.le hv_nn hint_pert
  have hterm_ge : 100 ≤ platoonTerminalCost table4Omega1 table4Omega2 0 table2OptimalVelocity
      (fun i ↦ table2BrakingPos i (1 / 10)) (fun i ↦ table2BrakingVel i (1 / 10)) := by
    rw [platoonTerminalCost_apply, Fin.sum_univ_two, table4Omega1_def, table4Omega2_def,
      hv0_eq (1 / 10)]
    have hx0_nn : 0 ≤ (100000 : ℝ) * (table2BrakingPos 0 (1 / 10) - 0) ^ 2 := by positivity
    have hv1_nn : 0 ≤ (table2BrakingVel 1 (1 / 10) - table2OptimalVelocity) ^ 2 := sq_nonneg _
    have h100 : (100 : ℝ) ≤ 10000 * (table2OptimalVelocity - 1 / 10 -
        table2OptimalVelocity) ^ 2 := by norm_num
    linarith
  have hidle_nn : 0 ≤ ((1 / 10 : ℝ) - 0) * ((((1 : ℕ) : ℝ) + 1) * table1Alpha) := by
    have hα := table1Alpha_pos; positivity
  linarith

/-- Disproof of the `\arg\max` direction on a genuine $1 + 1$ ($n = 1$) calibrated OVM platoon:
on `[0, 1/10]` with `x_tar = 0`, `v_star = table2OptimalVelocity`, `d_safe = 6`, `d0_max = 1`, and
initial state `(x_init, v_init)` of the zero-terminal-error equilibrium trajectory
`(x_eq, v_eq, 0)`, there exists a second genuinely feasible nonlinear OVM trajectory
`(x_pert, v_pert, fun _ ↦ -1)` whose `platoonBolzaCost` is strictly larger than that of
`(x_eq, v_eq, 0)`. Thus maximizing `J` (`argmax`) rejects the zero-tracking-error eco-approaching
equilibrium in favor of wasteful deceleration. -/
theorem exists_feasible_strictly_larger_bolzaCost_table2_ovm :
    let n : ℕ := 1
    let v_star := table2OptimalVelocity
    let d_star := ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh v_star
    let F := ovmCarFollowing table2Kappa table2V1 table2V2 table2C1 table2C2 table2Lveh
    let t₀ : ℝ := 0
    let t_f : ℝ := 1 / 10
    let x_eq : Fin (n + 1) → ℝ → ℝ :=
      fun i t ↦ -v_star * t_f + v_star * t - (i.val : ℝ) * d_star
    let v_eq : Fin (n + 1) → ℝ → ℝ := fun _ _ ↦ v_star
    let x_init : Fin (n + 1) → ℝ := fun i ↦ x_eq i t₀
    let v_init : Fin (n + 1) → ℝ := fun _ ↦ v_star
    IsHardFeasiblePlatoonTrajectory F table2Lveh 6 table4VMax table4AMin table4AMax
        t₀ t_f x_init v_init x_eq v_eq 0 ∧
      ∃ (x_pert v_pert : Fin (n + 1) → ℝ → ℝ) (u_pert : ℝ → ℝ),
        IsFeasiblePlatoonTrajectory F table2Lveh 6 table4VMax table4AMin table4AMax 1
            t₀ t_f x_init v_init x_pert v_pert u_pert ∧
          platoonBolzaCost table4Omega1 table4Omega2 0 v_star
              table1Alpha table1Beta1 table1Beta2 table1Mass table1D1 table1D2 table1D3
              t₀ t_f x_eq v_eq (platoonFullAccel F x_eq v_eq 0) <
            platoonBolzaCost table4Omega1 table4Omega2 0 v_star
              table1Alpha table1Beta1 table1Beta2 table1Mass table1D1 table1D2 table1D3
              t₀ t_f x_pert v_pert (platoonFullAccel F x_pert v_pert u_pert) := by
  intro n v_star d_star F t₀ t_f x_eq v_eq x_init v_init
  obtain ⟨hhard_eq, -, hterm_eq⟩ :=
    isFeasiblePlatoonTrajectory_table2_optimalEquilibrium 1
      (d_safe := 6) (d0_max := 1) t₀ t_f (by norm_num) (by norm_num)
  refine ⟨hhard_eq, table2BrakingPos, table2BrakingVel, fun _ ↦ -1, table2BrakingSol_isFeasible, ?_⟩
  exact (table2Eq_bolzaCost_lt_two hterm_eq).trans_le
    ((by norm_num : (2 : ℝ) ≤ 100).trans table2BrakingSol_bolzaCost_ge_hundred)

/-! ### 2. Benchmark PCC & PCC+ Green-Phase Velocity Windows and Queue Adjustment -/

/-- Duration $T_{\mathrm{Green}} = r_j - g_j$ of the $j$-th green phase starting at $g_j$ and
ending at red start $r_j$. -/
def greenPhaseDuration (g_j r_j : ℝ) : ℝ := r_j - g_j

/-- Definitional unfolding of `greenPhaseDuration`. -/
theorem greenPhaseDuration_def (g_j r_j : ℝ) : greenPhaseDuration g_j r_j = r_j - g_j := by rfl

@[simp, grind =]
theorem greenPhaseDuration_apply (g_j r_j : ℝ) : greenPhaseDuration g_j r_j = r_j - g_j := by rfl

/-- Positivity characterization of `greenPhaseDuration`. -/
theorem greenPhaseDuration_pos_iff {g_j r_j : ℝ} :
    0 < greenPhaseDuration g_j r_j ↔ g_j < r_j := sub_pos

/-- Lower endpoint of the PCC feasible velocity window:
$v_{\mathrm{low}} = \max(v_{\min}, D_k / (r_j - t))$. -/
noncomputable def pccVelocityLow (D_k t r_j v_min : ℝ) : ℝ :=
  max v_min (D_k / (r_j - t))

/-- Definitional unfolding of `pccVelocityLow`. -/
theorem pccVelocityLow_def (D_k t r_j v_min : ℝ) :
    pccVelocityLow D_k t r_j v_min = max v_min (D_k / (r_j - t)) := by rfl

@[simp, grind =]
theorem pccVelocityLow_apply (D_k t r_j v_min : ℝ) :
    pccVelocityLow D_k t r_j v_min = max v_min (D_k / (r_j - t)) := by rfl

/-- Upper endpoint of the PCC feasible velocity window:
$v_{\mathrm{high}} = \min(v_{\max}, D_k / (g_j - t))$. -/
noncomputable def pccVelocityHigh (D_k t g_j v_max : ℝ) : ℝ :=
  min v_max (D_k / (g_j - t))

/-- Definitional unfolding of `pccVelocityHigh`. -/
theorem pccVelocityHigh_def (D_k t g_j v_max : ℝ) :
    pccVelocityHigh D_k t g_j v_max = min v_max (D_k / (g_j - t)) := by rfl

@[simp, grind =]
theorem pccVelocityHigh_apply (D_k t g_j v_max : ℝ) :
    pccVelocityHigh D_k t g_j v_max = min v_max (D_k / (g_j - t)) := by rfl

/-- PCC feasible velocity window
$[D_k / (r_j - t), D_k / (g_j - t)] \cap [v_{\min}, v_{\max}]$. -/
noncomputable def pccVelocityWindow (D_k t g_j r_j v_min v_max : ℝ) : Set ℝ :=
  Set.Icc (D_k / (r_j - t)) (D_k / (g_j - t)) ∩ Set.Icc v_min v_max

/-- Definitional unfolding of `pccVelocityWindow`. -/
theorem pccVelocityWindow_def (D_k t g_j r_j v_min v_max : ℝ) :
    pccVelocityWindow D_k t g_j r_j v_min v_max =
      Set.Icc (D_k / (r_j - t)) (D_k / (g_j - t)) ∩ Set.Icc v_min v_max := by rfl

@[simp, grind =]
theorem pccVelocityWindow_eq_Icc (D_k t g_j r_j v_min v_max : ℝ) :
    pccVelocityWindow D_k t g_j r_j v_min v_max =
      Set.Icc (pccVelocityLow D_k t r_j v_min) (pccVelocityHigh D_k t g_j v_max) := by
  ext v
  simp only [pccVelocityWindow, pccVelocityLow_apply, pccVelocityHigh_apply, Set.mem_inter_iff,
    Set.mem_Icc, max_le_iff, le_min_iff]
  tauto

/-- Remaining travel duration $D_k / v_{\mathrm{target}}$ at constant target speed
$v_{\mathrm{target}}$. -/
noncomputable def targetTravelDuration (D_k v_target : ℝ) : ℝ := D_k / v_target

/-- Definitional unfolding of `targetTravelDuration`. -/
theorem targetTravelDuration_def (D_k v_target : ℝ) :
    targetTravelDuration D_k v_target = D_k / v_target := by rfl

@[simp, grind =]
theorem targetTravelDuration_apply (D_k v_target : ℝ) :
    targetTravelDuration D_k v_target = D_k / v_target := by rfl

/-- Stop-line arrival time $t_f = t + D_k / v_{\mathrm{target}}$ from current time $t$. -/
noncomputable def targetArrivalTime (t D_k v_target : ℝ) : ℝ := t + D_k / v_target

/-- Definitional unfolding of `targetArrivalTime`. -/
theorem targetArrivalTime_def (t D_k v_target : ℝ) :
    targetArrivalTime t D_k v_target = t + D_k / v_target := by rfl

@[simp, grind =]
theorem targetArrivalTime_apply (t D_k v_target : ℝ) :
    targetArrivalTime t D_k v_target = t + D_k / v_target := by rfl

/-- When the planning clock starts at $t = 0$, `targetArrivalTime 0 D_k v_target` coincides with
`targetTravelDuration D_k v_target = D_k / v_target`. -/
theorem targetArrivalTime_zero (D_k v_target : ℝ) :
    targetArrivalTime 0 D_k v_target = targetTravelDuration D_k v_target := by
  simp [targetArrivalTime_apply, targetTravelDuration_apply]

/-- Green-phase arrival equivalence for PCC: for $t < g_j < r_j$ and $0 < D_k \vee 0 < v_{\min}$
(in particular for $D_k > 0$ and calibrated $v_{\min} = 0$), a speed $v$ lies in
`pccVelocityWindow D_k t g_j r_j v_min v_max` if and only if $v \in [v_{\min}, v_{\max}]$ and the
stop-line arrival time `targetArrivalTime t D_k v` falls inside the green phase $[g_j, r_j]$. -/
theorem mem_pccVelocityWindow_iff_arrival_in_green {D_k t g_j r_j v_min v_max v : ℝ}
    (htg : t < g_j) (hgr : g_j < r_j) (hpos : 0 < D_k ∨ 0 < v_min) :
    v ∈ pccVelocityWindow D_k t g_j r_j v_min v_max ↔
      v ∈ Set.Icc v_min v_max ∧ targetArrivalTime t D_k v ∈ Set.Icc g_j r_j := by
  have hgt : 0 < g_j - t := sub_pos.mpr htg
  have hrt : 0 < r_j - t := sub_pos.mpr (htg.trans hgr)
  simp only [pccVelocityWindow, Set.mem_inter_iff, Set.mem_Icc, targetArrivalTime_apply]
  constructor
  · rintro ⟨⟨hl, hu⟩, hvm, hvM⟩
    have hv_pos : 0 < v := by
      rcases hpos with hD | hv_min
      · exact (div_pos hD hrt).trans_le hl
      · exact hv_min.trans_le hvm
    refine ⟨⟨hvm, hvM⟩, ?_, ?_⟩
    · have hmul : v * (g_j - t) ≤ D_k := (le_div_iff₀ hgt).mp hu
      have hdiv : D_k / v ≥ g_j - t := (le_div_iff₀ hv_pos).mpr (by linarith)
      linarith
    · have hmul : D_k ≤ v * (r_j - t) := (div_le_iff₀ hrt).mp hl
      have hdiv : D_k / v ≤ r_j - t := (div_le_iff₀ hv_pos).mpr (by linarith)
      linarith
  · rintro ⟨⟨hvm, hvM⟩, hga, har⟩
    have hv_pos : 0 < v := by
      rcases hpos with hD | hv_min
      · have hquot_pos : 0 < D_k / v := by linarith
        by_contra hv_le
        push Not at hv_le
        linarith [div_nonpos_of_nonneg_of_nonpos hD.le hv_le]
      · exact hv_min.trans_le hvm
    refine ⟨⟨?_, ?_⟩, hvm, hvM⟩
    · rw [div_le_iff₀ hrt]
      have h1 : D_k / v ≤ r_j - t := by linarith
      have h2 := (div_le_iff₀ hv_pos).mp h1
      linarith
    · rw [le_div_iff₀ hgt]
      have h1 : g_j - t ≤ D_k / v := by linarith
      have h2 := (le_div_iff₀ hv_pos).mp h1
      linarith

/-- Nonemptiness criterion for `pccVelocityWindow`: whenever $t < g_j < r_j$, $0 \le D_k$, and
$v_{\min} \le v_{\max}$, the PCC window is nonempty if and only if $D_k / (r_j - t) \le v_{\max}$
and $v_{\min} \le D_k / (g_j - t)$. -/
theorem pccVelocityWindow_nonempty_iff {D_k t g_j r_j v_min v_max : ℝ}
    (hD : 0 ≤ D_k) (htg : t < g_j) (hgr : g_j < r_j) (hv : v_min ≤ v_max) :
    (pccVelocityWindow D_k t g_j r_j v_min v_max).Nonempty ↔
      D_k / (r_j - t) ≤ v_max ∧ v_min ≤ D_k / (g_j - t) := by
  have hgt : 0 < g_j - t := sub_pos.mpr htg
  have hrt : 0 < r_j - t := sub_pos.mpr (htg.trans hgr)
  have hdg : D_k / (r_j - t) ≤ D_k / (g_j - t) :=
    div_le_div_of_nonneg_left hD hgt (by linarith)
  rw [pccVelocityWindow_eq_Icc, Set.nonempty_Icc, pccVelocityLow_apply, pccVelocityHigh_apply]
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
    exact ⟨h2, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hv, h1⟩, ⟨h2, hdg⟩⟩

/-- PCC+ queue-adjusted distance to the stopping line:
$D_k^* = \frac{v_k}{v_k + v_{\mathrm{AC}}} [D_k + v_{\mathrm{AC}}(r_j - t)]$. -/
noncomputable def pccPlusAdjustedDistance (v_k v_AC D_k t r_j : ℝ) : ℝ :=
  (v_k / (v_k + v_AC)) * (D_k + v_AC * (r_j - t))

/-- Definitional unfolding of `pccPlusAdjustedDistance`. -/
theorem pccPlusAdjustedDistance_def (v_k v_AC D_k t r_j : ℝ) :
    pccPlusAdjustedDistance v_k v_AC D_k t r_j =
      (v_k / (v_k + v_AC)) * (D_k + v_AC * (r_j - t)) := by rfl

@[simp, grind =]
theorem pccPlusAdjustedDistance_apply (v_k v_AC D_k t r_j : ℝ) :
    pccPlusAdjustedDistance v_k v_AC D_k t r_j =
      (v_k / (v_k + v_AC)) * (D_k + v_AC * (r_j - t)) := by rfl

/-- Guarded nonnegativity of `pccPlusAdjustedDistance` for $v_k \ge 0$, $v_{\mathrm{AC}} \ge 0$,
$v_k + v_{\mathrm{AC}} > 0$, $D_k \ge 0$, and $t \le r_j$. -/
theorem pccPlusAdjustedDistance_nonneg {v_k v_AC D_k t r_j : ℝ}
    (hvk : 0 ≤ v_k) (hvAC : 0 ≤ v_AC) (hv_sum : 0 < v_k + v_AC) (hD : 0 ≤ D_k) (htr : t ≤ r_j) :
    0 ≤ pccPlusAdjustedDistance v_k v_AC D_k t r_j := by
  rw [pccPlusAdjustedDistance_apply]
  have hrt : 0 ≤ r_j - t := sub_nonneg.mpr htr
  exact mul_nonneg (div_nonneg hvk hv_sum.le) (add_nonneg hD (mul_nonneg hvAC hrt))

/-- When the upstream shockwave speed is zero ($v_{\mathrm{AC}} = 0$) and $v_k \neq 0$,
`pccPlusAdjustedDistance` reduces to the unadjusted distance $D_k$. -/
theorem pccPlusAdjustedDistance_zero_shockwave {v_k : ℝ} (hvk : v_k ≠ 0) (D_k t r_j : ℝ) :
    pccPlusAdjustedDistance v_k 0 D_k t r_j = D_k := by
  rw [pccPlusAdjustedDistance_apply, add_zero, div_self hvk, one_mul, zero_mul, add_zero]

/-- Characterization of queue compression in PCC+: for $v_k > 0$ and $v_{\mathrm{AC}} > 0$,
$D_k^* \le D_k$ if and only if $v_k (r_j - t) \le D_k$, i.e. when maintaining constant speed
$v_k$ would not clear the stop line strictly before red start $r_j$. -/
theorem pccPlusAdjustedDistance_le_iff {v_k v_AC D_k t r_j : ℝ}
    (hvk : 0 < v_k) (hvAC : 0 < v_AC) :
    pccPlusAdjustedDistance v_k v_AC D_k t r_j ≤ D_k ↔ v_k * (r_j - t) ≤ D_k := by
  have hsum : 0 < v_k + v_AC := by linarith
  rw [pccPlusAdjustedDistance_apply, div_mul_eq_mul_div, div_le_iff₀ hsum]
  have hid :
      v_k * (D_k + v_AC * (r_j - t)) - D_k * (v_k + v_AC) =
        v_AC * (v_k * (r_j - t) - D_k) := by ring
  constructor
  · intro h
    have hnonpos : v_AC * (v_k * (r_j - t) - D_k) ≤ 0 := by linarith
    have hsub : v_k * (r_j - t) - D_k ≤ 0 := nonpos_of_mul_nonpos_right hnonpos hvAC
    linarith
  · intro h
    have hnonpos : v_AC * (v_k * (r_j - t) - D_k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hvAC.le (sub_nonpos.mpr h)
    linarith

/-! ### 3. Mixed-Platoon Slacked Velocity Window and Bridge to Optimal Velocity -/

/-- Mixed-platoon slacked upper velocity cap $(v_{\max} + v^*) / 2$. -/
noncomputable def mixedPlatoonVelocityCap (v_max v_star : ℝ) : ℝ := (v_max + v_star) / 2

/-- Definitional unfolding of `mixedPlatoonVelocityCap`. -/
theorem mixedPlatoonVelocityCap_def (v_max v_star : ℝ) :
    mixedPlatoonVelocityCap v_max v_star = (v_max + v_star) / 2 := by rfl

@[simp, grind =]
theorem mixedPlatoonVelocityCap_apply (v_max v_star : ℝ) :
    mixedPlatoonVelocityCap v_max v_star = (v_max + v_star) / 2 := by rfl

/-- Mixed-platoon slacked green-phase velocity window
$[D_k / (r_j - t), D_k / (g_j - t)] \cap [v_{\min}, (v_{\max} + v^*) / 2]$. -/
noncomputable def mixedPlatoonVelocityWindow (D_k t g_j r_j v_min v_max v_star : ℝ) : Set ℝ :=
  Set.Icc (D_k / (r_j - t)) (D_k / (g_j - t)) ∩
    Set.Icc v_min (mixedPlatoonVelocityCap v_max v_star)

/-- Definitional unfolding of `mixedPlatoonVelocityWindow`. -/
theorem mixedPlatoonVelocityWindow_def (D_k t g_j r_j v_min v_max v_star : ℝ) :
    mixedPlatoonVelocityWindow D_k t g_j r_j v_min v_max v_star =
      Set.Icc (D_k / (r_j - t)) (D_k / (g_j - t)) ∩
        Set.Icc v_min (mixedPlatoonVelocityCap v_max v_star) := by rfl

@[simp, grind =]
theorem mixedPlatoonVelocityWindow_eq_Icc (D_k t g_j r_j v_min v_max v_star : ℝ) :
    mixedPlatoonVelocityWindow D_k t g_j r_j v_min v_max v_star =
      Set.Icc (pccVelocityLow D_k t r_j v_min)
        (pccVelocityHigh D_k t g_j (mixedPlatoonVelocityCap v_max v_star)) := by
  ext v
  simp only [mixedPlatoonVelocityWindow, pccVelocityLow_apply, pccVelocityHigh_apply,
    Set.mem_inter_iff, Set.mem_Icc, max_le_iff, le_min_iff]
  tauto

/-- Whenever $v^* < v_{\max}$, the slacked cap $(v_{\max} + v^*) / 2$ lies strictly between
$v^*$ and $v_{\max}$. -/
theorem mixedPlatoonVelocityCap_strict_between {v_max v_star : ℝ} (h : v_star < v_max) :
    v_star < mixedPlatoonVelocityCap v_max v_star ∧
      mixedPlatoonVelocityCap v_max v_star < v_max := by
  rw [mixedPlatoonVelocityCap_apply]
  constructor <;> linarith

/-- Whenever $v^* \le v_{\max}$, every speed in `mixedPlatoonVelocityWindow` also lies in the
unslacked `pccVelocityWindow`. -/
theorem mixedPlatoonVelocityWindow_subset_pccVelocityWindow
    (D_k t g_j r_j v_min : ℝ) {v_max v_star : ℝ} (h : v_star ≤ v_max) :
    mixedPlatoonVelocityWindow D_k t g_j r_j v_min v_max v_star ⊆
      pccVelocityWindow D_k t g_j r_j v_min v_max := by
  intro v hv
  simp only [mixedPlatoonVelocityWindow, pccVelocityWindow, mixedPlatoonVelocityCap_apply,
    Set.mem_inter_iff, Set.mem_Icc] at hv ⊢
  exact ⟨hv.1, hv.2.1, hv.2.2.trans (by linarith)⟩

/-- Green-phase arrival equivalence for the slacked mixed-platoon velocity window (valid for
$0 < D_k \vee 0 < v_{\min}$, including calibrated $v_{\min} = 0$ when $D_k > 0$). -/
theorem mem_mixedPlatoonVelocityWindow_iff_arrival_in_green
    {D_k t g_j r_j v_min v_max v_star v : ℝ}
    (htg : t < g_j) (hgr : g_j < r_j) (hpos : 0 < D_k ∨ 0 < v_min) :
    v ∈ mixedPlatoonVelocityWindow D_k t g_j r_j v_min v_max v_star ↔
      v ∈ Set.Icc v_min (mixedPlatoonVelocityCap v_max v_star) ∧
        targetArrivalTime t D_k v ∈ Set.Icc g_j r_j := by
  simpa [mixedPlatoonVelocityWindow, pccVelocityWindow] using
    mem_pccVelocityWindow_iff_arrival_in_green (D_k := D_k) (t := t) (g_j := g_j) (r_j := r_j)
      (v_min := v_min) (v_max := mixedPlatoonVelocityCap v_max v_star) (v := v) htg hgr hpos

/-- Numerical bounds on the calibrated mixed-platoon slacked cap:
`mixedPlatoonVelocityCap table4VMax table2OptimalVelocity ∈ Set.Ioo (27 / 2 : ℝ) 14`. -/
theorem mixedPlatoonVelocityCap_table2_table4_mem_Ioo :
    mixedPlatoonVelocityCap table4VMax table2OptimalVelocity ∈ Set.Ioo (27 / 2 : ℝ) 14 := by
  have h1213 := table2OptimalVelocity_mem_Ioo_twelve_thirteen
  rw [Set.mem_Ioo, mixedPlatoonVelocityCap_apply, table4VMax_def]
  constructor <;> linarith [h1213.1, h1213.2]

/-- The optimal OVM equilibrium velocity `table2OptimalVelocity` lies strictly inside the slacked
admissible interval `(table4VMin, mixedPlatoonVelocityCap table4VMax table2OptimalVelocity)`. -/
theorem table2OptimalVelocity_mem_slackedRange :
    table2OptimalVelocity ∈
      Set.Ioo table4VMin (mixedPlatoonVelocityCap table4VMax table2OptimalVelocity) := by
  rw [Set.mem_Ioo, table4VMin_eq_zero]
  exact ⟨table2OptimalVelocity_pos,
    (mixedPlatoonVelocityCap_strict_between table2OptimalVelocity_lt_table4VMax).1⟩

/-- Bridge from the mixed-platoon slacked velocity window to the throughput optimality theorem:
whenever the remaining distance $D_k$ permits passing at `table2OptimalVelocity` within green phase
$[g_j, r_j]$, `table2OptimalVelocity` belongs to `mixedPlatoonVelocityWindow`, the slacked range
`[table4VMin, mixedPlatoonVelocityCap table4VMax table2OptimalVelocity]` lies strictly inside the
calibrated OVM velocity domain `[0, table2V1 + table2V2)`, and `table2OptimalVelocity` globally
maximizes `throughputOfHeadway (greenPhaseDuration g_j r_j)` over the entire slacked range. -/
theorem mixedPlatoonVelocityWindow_contains_table2OptimalVelocity
    {D_k t g_j r_j : ℝ} (htg : t < g_j) (hgr : g_j < r_j)
    (hgreen : D_k / table2OptimalVelocity ∈ Set.Icc (g_j - t) (r_j - t)) :
    table2OptimalVelocity ∈
        mixedPlatoonVelocityWindow D_k t g_j r_j table4VMin table4VMax table2OptimalVelocity ∧
      IsMaxOn
        (throughputOfHeadway (greenPhaseDuration g_j r_j)
          (ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh))
        (Set.Icc table4VMin (mixedPlatoonVelocityCap table4VMax table2OptimalVelocity))
        table2OptimalVelocity := by
  have hT : 0 < greenPhaseDuration g_j r_j := greenPhaseDuration_pos_iff.mpr hgr
  have hgt : 0 < g_j - t := sub_pos.mpr htg
  have hrt : 0 < r_j - t := sub_pos.mpr (htg.trans hgr)
  have hv_pos : 0 < table2OptimalVelocity := table2OptimalVelocity_pos
  have hwin : table2OptimalVelocity ∈
      mixedPlatoonVelocityWindow D_k t g_j r_j table4VMin table4VMax table2OptimalVelocity := by
    simp only [mixedPlatoonVelocityWindow, Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, table2OptimalVelocity_mem_slackedRange.1.le,
      table2OptimalVelocity_mem_slackedRange.2.le⟩
    · rw [div_le_iff₀ hrt]
      have hmul := (div_le_iff₀ hv_pos).mp hgreen.2
      linarith
    · rw [le_div_iff₀ hgt]
      have hmul := (le_div_iff₀ hv_pos).mp hgreen.1
      linarith
  have hv_mem_ovm :
      table2OptimalVelocity ∈ Set.Ico 0 (table2V1 + table2V2) :=
    ⟨hv_pos.le, table2OptimalVelocity_mem_Ioo.2⟩
  have hmax_all := (isMaxOn_throughputOfHeadway_table2_iff hT hv_mem_ovm).mpr rfl
  have hcap_lt :
      mixedPlatoonVelocityCap table4VMax table2OptimalVelocity < table2V1 + table2V2 := by
    have h14 := mixedPlatoonVelocityCap_table2_table4_mem_Ioo.2
    have hsum : (14 : ℝ) < table2V1 + table2V2 := by
      rw [table2V1_def, table2V2_def]
      norm_num
    linarith
  have hmax : IsMaxOn
      (throughputOfHeadway (greenPhaseDuration g_j r_j)
        (ovmEquilibriumHeadway table2V1 table2V2 table2C1 table2C2 table2Lveh))
      (Set.Icc table4VMin (mixedPlatoonVelocityCap table4VMax table2OptimalVelocity))
      table2OptimalVelocity := by
    intro v hv
    rw [Set.mem_Icc, table4VMin_eq_zero] at hv
    exact hmax_all ⟨hv.1, hv.2.trans_lt hcap_lt⟩
  exact ⟨hwin, hmax⟩

/-! ### 4. Event-Triggered 4-State CAV Switching Law and Average Travel Time Delay (ATTD) -/

/-- The four control modes of the event-triggered mixed-platoon CAV controller:
`uncontrolled` (in the observation zone), `computed` (entering control zone or recomputing a
trajectory), `controlled` (tracking the planned optimal trajectory), and `recomputed` (triggered
when inter-platoon safety distance is violated). -/
inductive CAVControlMode : Type
  | uncontrolled
  | computed
  | controlled
  | recomputed
  deriving DecidableEq, Repr

/-- Sufficient remaining control-zone distance predicate $D_i > k_{\mathrm{c}} L_{\mathrm{ctrl}}$
for performing a second trajectory optimization in `recomputed` mode. -/
def IsSufficientRecomputeSpace (k_c L_ctrl D_i : ℝ) : Prop :=
  k_c * L_ctrl < D_i

/-- Definitional unfolding of `IsSufficientRecomputeSpace`. -/
theorem isSufficientRecomputeSpace_def (k_c L_ctrl D_i : ℝ) :
    IsSufficientRecomputeSpace k_c L_ctrl D_i = (k_c * L_ctrl < D_i) := by rfl

@[simp, grind =]
theorem isSufficientRecomputeSpace_iff (k_c L_ctrl D_i : ℝ) :
    IsSufficientRecomputeSpace k_c L_ctrl D_i ↔ k_c * L_ctrl < D_i := by rfl

noncomputable instance instDecidableIsSufficientRecomputeSpace (k_c L_ctrl D_i : ℝ) :
    Decidable (IsSufficientRecomputeSpace k_c L_ctrl D_i) :=
  inferInstanceAs (Decidable (k_c * L_ctrl < D_i))

/-- Event-triggered 4-state mode transition rule parameterized directly by the control-zone length
$L_{\mathrm{ctrl}}$, re-optimization fraction $k_{\mathrm{c}}$, collision-avoidance spacing
threshold $d_{\mathrm{thresh}}$, CAV upstream stop-line distance $D_{\mathrm{cav}}$, and spacing
$\mathrm{gap}_{\mathrm{prev}}$ to any preceding vehicle:
- `uncontrolled` stays `uncontrolled` in the observation zone ($D_{\mathrm{cav}} >
  L_{\mathrm{ctrl}}$) and enters `computed` at the control-zone boundary ($D_{\mathrm{cav}} \le
  L_{\mathrm{ctrl}}$);
- `computed` transitions to `controlled`;
- `controlled` remains `controlled` while $d_{\mathrm{thresh}} \le \mathrm{gap}_{\mathrm{prev}}$
  and triggers `recomputed` when $\mathrm{gap}_{\mathrm{prev}} < d_{\mathrm{thresh}}$;
- `recomputed` re-optimizes via `computed` when `IsSufficientRecomputeSpace k_c L_ctrl D_cav`
  ($k_{\mathrm{c}} L_{\mathrm{ctrl}} < D_{\mathrm{cav}}$) and remains in `recomputed`
  (car-following fallback) when $D_{\mathrm{cav}} \le k_{\mathrm{c}} L_{\mathrm{ctrl}}$. -/
noncomputable def nextCAVControlMode
    (L_ctrl k_c d_thresh D_cav gap_prev : ℝ) (mode : CAVControlMode) : CAVControlMode :=
  match mode with
  | .uncontrolled => if D_cav ≤ L_ctrl then .computed else .uncontrolled
  | .computed => .controlled
  | .controlled => if d_thresh ≤ gap_prev then .controlled else .recomputed
  | .recomputed => if IsSufficientRecomputeSpace k_c L_ctrl D_cav then .computed else .recomputed

/-- Definitional unfolding of `nextCAVControlMode`. -/
theorem nextCAVControlMode_def (L_ctrl k_c d_thresh D_cav gap_prev : ℝ)
    (mode : CAVControlMode) :
    nextCAVControlMode L_ctrl k_c d_thresh D_cav gap_prev mode =
      match mode with
      | .uncontrolled => if D_cav ≤ L_ctrl then .computed else .uncontrolled
      | .computed => .controlled
      | .controlled => if d_thresh ≤ gap_prev then .controlled else .recomputed
      | .recomputed =>
          if IsSufficientRecomputeSpace k_c L_ctrl D_cav then .computed else .recomputed := by
  rfl

@[simp, grind =]
theorem nextCAVControlMode_uncontrolled (L_ctrl k_c d_thresh D_cav gap_prev : ℝ) :
    nextCAVControlMode L_ctrl k_c d_thresh D_cav gap_prev .uncontrolled =
      if D_cav ≤ L_ctrl then .computed else .uncontrolled := by rfl

@[simp, grind =]
theorem nextCAVControlMode_computed (L_ctrl k_c d_thresh D_cav gap_prev : ℝ) :
    nextCAVControlMode L_ctrl k_c d_thresh D_cav gap_prev .computed = .controlled := by rfl

@[simp, grind =]
theorem nextCAVControlMode_controlled (L_ctrl k_c d_thresh D_cav gap_prev : ℝ) :
    nextCAVControlMode L_ctrl k_c d_thresh D_cav gap_prev .controlled =
      if d_thresh ≤ gap_prev then .controlled else .recomputed := by rfl

@[simp, grind =]
theorem nextCAVControlMode_recomputed (L_ctrl k_c d_thresh D_cav gap_prev : ℝ) :
    nextCAVControlMode L_ctrl k_c d_thresh D_cav gap_prev .recomputed =
      if k_c * L_ctrl < D_cav then .computed else .recomputed := by rfl

/-- Real-valued acceleration law for the 4-state event-triggered CAV controller: in `uncontrolled`
mode (observation zone) and in near-stopline `recomputed` mode ($D_{\mathrm{cav}} \le k_{\mathrm{c}}
L_{\mathrm{ctrl}}$), the CAV directly executes the car-following law
$F(d_{\mathrm{prev}}, \dot{d}_{\mathrm{prev}}, v_{\mathrm{cav}})$; in `computed`, `controlled`, and
re-optimizing `recomputed` mode ($k_{\mathrm{c}} L_{\mathrm{ctrl}} < D_{\mathrm{cav}}$), it
executes the planned optimal control input $u_{\mathrm{opt}}$. -/
noncomputable def cavEventTriggeredAccel (F : ℝ → ℝ → ℝ → ℝ)
    (k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt : ℝ) (mode : CAVControlMode) : ℝ :=
  match mode with
  | .uncontrolled => F d_prev rel_v_prev v_cav
  | .computed => u_opt
  | .controlled => u_opt
  | .recomputed =>
      if IsSufficientRecomputeSpace k_c L_ctrl D_cav then u_opt else F d_prev rel_v_prev v_cav

/-- Definitional unfolding of `cavEventTriggeredAccel`. -/
theorem cavEventTriggeredAccel_def (F : ℝ → ℝ → ℝ → ℝ)
    (k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt : ℝ) (mode : CAVControlMode) :
    cavEventTriggeredAccel F k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt mode =
      match mode with
      | .uncontrolled => F d_prev rel_v_prev v_cav
      | .computed => u_opt
      | .controlled => u_opt
      | .recomputed =>
          if IsSufficientRecomputeSpace k_c L_ctrl D_cav then u_opt
          else F d_prev rel_v_prev v_cav := by
  rfl

@[simp, grind =]
theorem cavEventTriggeredAccel_uncontrolled (F : ℝ → ℝ → ℝ → ℝ)
    (k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt : ℝ) :
    cavEventTriggeredAccel F k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt .uncontrolled =
      F d_prev rel_v_prev v_cav := by rfl

@[simp, grind =]
theorem cavEventTriggeredAccel_computed (F : ℝ → ℝ → ℝ → ℝ)
    (k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt : ℝ) :
    cavEventTriggeredAccel F k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt .computed =
      u_opt := by rfl

@[simp, grind =]
theorem cavEventTriggeredAccel_controlled (F : ℝ → ℝ → ℝ → ℝ)
    (k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt : ℝ) :
    cavEventTriggeredAccel F k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt .controlled =
      u_opt := by rfl

@[simp, grind =]
theorem cavEventTriggeredAccel_recomputed (F : ℝ → ℝ → ℝ → ℝ)
    (k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt : ℝ) :
    cavEventTriggeredAccel F k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt .recomputed =
      if k_c * L_ctrl < D_cav then u_opt else F d_prev rel_v_prev v_cav := by rfl

/-- Near-intersection fallback theorem: when $D_{\mathrm{cav}} \le k_{\mathrm{c}} L_{\mathrm{ctrl}}$
in `recomputed` mode, `cavEventTriggeredAccel` falls back directly to the car-following law
$F(d_{\mathrm{prev}}, \dot{d}_{\mathrm{prev}}, v_{\mathrm{cav}})$. -/
theorem cavEventTriggeredAccel_recomputed_fallback (F : ℝ → ℝ → ℝ → ℝ)
    {k_c L_ctrl D_cav : ℝ} (hclose : D_cav ≤ k_c * L_ctrl)
    (d_prev rel_v_prev v_cav u_opt : ℝ) :
    cavEventTriggeredAccel F k_c L_ctrl D_cav d_prev rel_v_prev v_cav u_opt .recomputed =
      F d_prev rel_v_prev v_cav := by
  rw [cavEventTriggeredAccel_recomputed, ite_eq_right_iff]
  intro hlt
  linarith

/-- Three-step event-triggered recovery theorem: if a `controlled` CAV encounters an unsafe spacing
$\mathrm{gap}_{\mathrm{unsafe}} < d_{\mathrm{thresh}}$ while sufficient remaining control-zone
distance $k_{\mathrm{c}} L_{\mathrm{ctrl}} < D_{\mathrm{cav}}$ holds, it transitions to
`recomputed`, re-plans via `computed`, and returns to `controlled`. -/
theorem nextCAVControlMode_recovery_three_steps
    {L_ctrl k_c d_thresh D_cav gap_unsafe gap_safe : ℝ}
    (hunsafe : gap_unsafe < d_thresh) (hsafe : k_c * L_ctrl < D_cav) :
    nextCAVControlMode L_ctrl k_c d_thresh D_cav gap_safe
      (nextCAVControlMode L_ctrl k_c d_thresh D_cav gap_safe
        (nextCAVControlMode L_ctrl k_c d_thresh D_cav gap_unsafe .controlled)) =
      .controlled := by
  have hnot_le : ¬ d_thresh ≤ gap_unsafe := not_le.mpr hunsafe
  simp [hnot_le, hsafe]

/-- Free-flow traversal time $L_{\mathrm{ctrl}} / v_{\max}$ through a control zone of length
$L_{\mathrm{ctrl}}$ at maximum speed $v_{\max}$. -/
noncomputable def freeFlowControlZoneTime (L_ctrl v_max : ℝ) : ℝ := L_ctrl / v_max

/-- Definitional unfolding of `freeFlowControlZoneTime`. -/
theorem freeFlowControlZoneTime_def (L_ctrl v_max : ℝ) :
    freeFlowControlZoneTime L_ctrl v_max = L_ctrl / v_max := by rfl

@[simp, grind =]
theorem freeFlowControlZoneTime_apply (L_ctrl v_max : ℝ) :
    freeFlowControlZoneTime L_ctrl v_max = L_ctrl / v_max := by rfl

/-- Single-vehicle travel time delay in the control zone:
$(t_i^{\mathrm{out}} - t_i^{\mathrm{in}}) - L_{\mathrm{ctrl}} / v_{\max}$. -/
noncomputable def vehicleTravelTimeDelay (L_ctrl v_max t_in t_out : ℝ) : ℝ :=
  (t_out - t_in) - freeFlowControlZoneTime L_ctrl v_max

/-- Definitional unfolding of `vehicleTravelTimeDelay`. -/
theorem vehicleTravelTimeDelay_def (L_ctrl v_max t_in t_out : ℝ) :
    vehicleTravelTimeDelay L_ctrl v_max t_in t_out =
      (t_out - t_in) - freeFlowControlZoneTime L_ctrl v_max := by rfl

@[simp, grind =]
theorem vehicleTravelTimeDelay_apply (L_ctrl v_max t_in t_out : ℝ) :
    vehicleTravelTimeDelay L_ctrl v_max t_in t_out =
      (t_out - t_in) - L_ctrl / v_max := by rfl

/-- Mean-Value-Theorem lower bound: if a vehicle enters CZ at $t_{\mathrm{in}} \le t_{\mathrm{out}}$
and traverses length $L_{\mathrm{ctrl}} = x(t_{\mathrm{out}}) - x(t_{\mathrm{in}})$ while
respecting $v(t) \le v_{\max}$ ($v_{\max} > 0$), then `vehicleTravelTimeDelay` is nonnegative. -/
theorem vehicleTravelTimeDelay_nonneg_of_hasDerivWithinAt
    {L_ctrl v_max t_in t_out : ℝ} {x v : ℝ → ℝ}
    (ht : t_in ≤ t_out) (hv_pos : 0 < v_max)
    (hderiv : ∀ t ∈ Set.Icc t_in t_out, HasDerivWithinAt x (v t) (Set.Icc t_in t_out) t)
    (hv_le : ∀ t ∈ Set.Icc t_in t_out, v t ≤ v_max)
    (hdist : x t_out - x t_in = L_ctrl) :
    0 ≤ vehicleTravelTimeDelay L_ctrl v_max t_in t_out := by
  have hcont : ContinuousOn x (Set.Icc t_in t_out) := fun t htm ↦
    (hderiv t htm).continuousWithinAt
  have hdiff : DifferentiableOn ℝ x (interior (Set.Icc t_in t_out)) := by
    rw [interior_Icc]
    intro t htm
    have hda : HasDerivAt x (v t) t :=
      (hderiv t (Set.Ioo_subset_Icc_self htm)).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds htm) Set.Ioo_subset_Icc_self)
    exact hda.differentiableAt.differentiableWithinAt
  have hder : ∀ t ∈ interior (Set.Icc t_in t_out), deriv x t ≤ v_max := by
    intro t htm
    rw [interior_Icc] at htm
    have hda : HasDerivAt x (v t) t :=
      (hderiv t (Set.Ioo_subset_Icc_self htm)).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds htm) Set.Ioo_subset_Icc_self)
    rw [hda.deriv]
    exact hv_le t (Set.Ioo_subset_Icc_self htm)
  have hbound : x t_out - x t_in ≤ v_max * (t_out - t_in) :=
    (convex_Icc t_in t_out).image_sub_le_mul_sub_of_deriv_le hcont hdiff
      hder t_in (Set.left_mem_Icc.mpr ht) t_out (Set.right_mem_Icc.mpr ht) ht
  rw [hdist] at hbound
  have hdiv : L_ctrl / v_max ≤ t_out - t_in := (div_le_iff₀ hv_pos).mpr (by linarith)
  rw [vehicleTravelTimeDelay_apply]
  linarith

/-- Average Travel Time Delay (ATTD):
$\mathrm{ATTD} = \frac{1}{n} \sum_{i=0}^{n} (t_i^{\mathrm{out}} - t_i^{\mathrm{in}} -
L_{\mathrm{ctrl}} / v_{\max})$. -/
noncomputable def averageTravelTimeDelay (n : ℕ) (L_ctrl v_max : ℝ)
    (t_in t_out : Fin (n + 1) → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin (n + 1), vehicleTravelTimeDelay L_ctrl v_max (t_in i) (t_out i)

/-- Definitional unfolding of `averageTravelTimeDelay`. -/
theorem averageTravelTimeDelay_def (n : ℕ) (L_ctrl v_max : ℝ)
    (t_in t_out : Fin (n + 1) → ℝ) :
    averageTravelTimeDelay n L_ctrl v_max t_in t_out =
      (1 / (n : ℝ)) * ∑ i : Fin (n + 1), vehicleTravelTimeDelay L_ctrl v_max (t_in i) (t_out i) :=
  by rfl

@[simp, grind =]
theorem averageTravelTimeDelay_apply (n : ℕ) (L_ctrl v_max : ℝ)
    (t_in t_out : Fin (n + 1) → ℝ) :
    averageTravelTimeDelay n L_ctrl v_max t_in t_out =
      (1 / (n : ℝ)) *
        ∑ i : Fin (n + 1), ((t_out i - t_in i) - L_ctrl / v_max) := by
  rfl

/-- Guarded nonnegativity of `averageTravelTimeDelay` for every $n \ge 1$ whenever every vehicle
traverses the control zone of length $L_{\mathrm{ctrl}}$ over $[t_i^{\mathrm{in}},
t_i^{\mathrm{out}}]$ at speed $\le v_{\max}$ ($v_{\max} > 0$). -/
theorem averageTravelTimeDelay_nonneg_of_trajectories {n : ℕ} (hn : 1 ≤ n) {L_ctrl v_max : ℝ}
    {t_in t_out : Fin (n + 1) → ℝ} {x v : Fin (n + 1) → ℝ → ℝ}
    (hv_pos : 0 < v_max)
    (ht : ∀ i : Fin (n + 1), t_in i ≤ t_out i)
    (hderiv : ∀ i : Fin (n + 1), ∀ t ∈ Set.Icc (t_in i) (t_out i),
      HasDerivWithinAt (x i) (v i t) (Set.Icc (t_in i) (t_out i)) t)
    (hv_le : ∀ i : Fin (n + 1), ∀ t ∈ Set.Icc (t_in i) (t_out i), v i t ≤ v_max)
    (hdist : ∀ i : Fin (n + 1), x i (t_out i) - x i (t_in i) = L_ctrl) :
    0 ≤ averageTravelTimeDelay n L_ctrl v_max t_in t_out := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [averageTravelTimeDelay_def]
  refine mul_nonneg (one_div_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact vehicleTravelTimeDelay_nonneg_of_hasDerivWithinAt
    (ht i) hv_pos (hderiv i) (hv_le i) (hdist i)

end Papers.arxiv_2010_16105
