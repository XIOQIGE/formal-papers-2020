module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Yugeng Xi, Yunwen
   Xu, "Data-driven approximation for feasible regions in nonlinear model predictive control",
   arXiv:2012.03428, https://arxiv.org/abs/2012.03428. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03428.SVMConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Robust NMPC FHOCP Integration and Five-Assumption Theorem 2 Refutation

This module formalizes Section 4.2 (Eq. (30) and Theorem 2) of Yuanqiang Zhou, Dewei Li, Yugeng
Xi, and Yunwen Xu, *"Data-driven approximation for feasible regions in nonlinear model predictive
control"*, `arXiv:2012.03428` (2020-12-06), covering the robust NMPC FHOCP feasible region,
monotonicity properties, a full five-assumption refutation of uncontracted Theorem 2, and a
repaired end-to-end Lyapunov-collar robust NMPC containment theorem with a concrete non-vacuity
witness, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03428.robustNMPCFeasibleRegion`,
  `Papers.arxiv_2012_03428.robustNMPCFeasibleRegion_subset_state`,
  `Papers.arxiv_2012_03428.robustNMPCFeasibleRegion_mono_terminal`,
  `Papers.arxiv_2012_03428.robustNMPCFeasibleRegion_mono_horizon`: Section 4.2 robust NMPC
  FHOCP feasible region and monotonicity properties.
* `Papers.arxiv_2012_03428.not_theorem2_under_all_five_assumptions`: full five-assumption
  refutation of uncontracted Theorem 2 under all standing assumptions plus
  `closedBall 0 w_bar ⊂ Ω`.
* `Papers.arxiv_2012_03428.robust_nmpc_end_to_end_containment`,
  `Papers.arxiv_2012_03428.exists_robust_nmpc_end_to_end_witness`: repaired end-to-end
  Lyapunov-collar RCI and Grönwall-tightened robust NMPC containment theorem together with an
  unconditional concrete non-vacuity witness.

## Source correspondence

* Section 4.2, Eq. (30) (`root.tex`, lines 589–600) and Theorem 2 (`\label{theprem:main:two}`,
  lines 605–612):
  `robustNMPCFeasibleRegion`, `robustNMPCFeasibleRegion_mono_terminal`,
  `robustNMPCFeasibleRegion_mono_horizon`, `not_theorem2_under_all_five_assumptions`,
  `robust_nmpc_end_to_end_containment`, and `exists_robust_nmpc_end_to_end_witness`.
-/

public section

namespace Papers.arxiv_2012_03428

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators InnerProductSpace Topology

section RobustNMPCIntegration

/-- Feasible region of the Section 4.2 robust NMPC finite-horizon optimal control problem
(`\label{eq:robust:NMPC}`, Eq. (30)): nominal trajectories driven from `x₀ ∈ X` into the robust
control invariant terminal set `Ω₀` on `[0, T]`. -/
@[expose] def robustNMPCFeasibleRegion {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  feasibleRegion (nominalField F) X U Ω₀ T

/-- Definitional equality for `robustNMPCFeasibleRegion`. -/
theorem robustNMPCFeasibleRegion_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    robustNMPCFeasibleRegion F X U Ω₀ T = feasibleRegion (nominalField F) X U Ω₀ T := rfl

@[simp, grind =] theorem mem_robustNMPCFeasibleRegion_iff {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ robustNMPCFeasibleRegion F X U Ω₀ T ↔
      IsFeasibleState (nominalField F) X U Ω₀ T x₀ := Iff.rfl

/-- Every state in `robustNMPCFeasibleRegion F X U Ω₀ T` belongs to `X`. -/
theorem robustNMPCFeasibleRegion_subset_state {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    robustNMPCFeasibleRegion F X U Ω₀ T ⊆ X :=
  feasibleRegion_subset_state (nominalField F) X U Ω₀ T

/-- Monotonicity of `robustNMPCFeasibleRegion` with respect to the terminal set `Ω₀`. -/
theorem robustNMPCFeasibleRegion_mono_terminal {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω₁ ⊆ Ω₂) (T : ℝ) :
    robustNMPCFeasibleRegion F X U Ω₁ T ⊆ robustNMPCFeasibleRegion F X U Ω₂ T :=
  feasibleRegion_mono_terminal (nominalField F) X U hΩ T

/-- Monotonicity of `robustNMPCFeasibleRegion` with respect to the prediction horizon `T` when
`Ω₀` admits a length-`Δ` nominal continuation. -/
theorem robustNMPCFeasibleRegion_mono_horizon {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) {Δ : ℝ}
    (hΩ₀ : Ω₀ ⊆ robustNMPCFeasibleRegion F X U Ω₀ Δ) :
    robustNMPCFeasibleRegion F X U Ω₀ T ⊆ robustNMPCFeasibleRegion F X U Ω₀ (T + Δ) :=
  feasibleRegion_mono_horizon (nominalField F) X U Ω₀ T hΩ₀

/-- **Full five-assumption refutation of uncontracted Theorem 2**: extending the standing-hypothesis
counterexample of `not_lemma1_and_theorem2_rci_under_all_standing_hypotheses` to strictly positive
horizon `T = 4` with `F_nom = feasibleRegion (nominalField F) X U Ω 4 = X`,
`φ x = (3 / 2) ^ 2 - (x 0) ^ 2` (Assumption 4), and `pts = affineHaltonSeq aX bX` (Assumption 5),
all five standing assumptions plus `closedBall 0 w_bar ⊂ Ω` hold, yet
`boundaryTightened Ω w_bar ⊈ maximalRCIUnion F X U W` and
`boundaryTightened F_nom w_bar ⊈ robustFeasibleRegion F X U W (maximalRCIUnion F X U W) 4`. -/
theorem not_theorem2_under_all_five_assumptions :
    let aX : Fin 1 → ℝ := fun _ ↦ -(3 / 2)
    let bX : Fin 1 → ℝ := fun _ ↦ 3 / 2
    let aU : Fin 1 → ℝ := fun _ ↦ -(1 / 8)
    let bU : Fin 1 → ℝ := fun _ ↦ 1 / 8
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aX bX
    let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aU bU
    let w_bar : ℝ := 1 / 2
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) := fun x u w ↦ -(1 / 8 : ℝ) • x + u + w
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
    let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 4 * ‖x‖ ^ 2
    let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let F_nom : Set (EuclideanSpace ℝ (Fin 1)) := feasibleRegion (nominalField F) X U Ω 4
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (3 / 2 : ℝ) ^ 2 - (x 0) ^ 2
    let pts : ℕ → EuclideanSpace ℝ (Fin 1) := affineHaltonSeq aX bX
    IsHypercubeStateSet aX bX X ∧ IsInputConstraintSet U ∧ W = disturbanceBox w_bar ∧
      IsPerturbedLipschitzOn F X U W (1 / 8) id ∧
      IsStageCostOn Ψ X U (fun r ↦ r ^ 2) 0 3 ∧
      IsContinuousTerminalCostOn (nominalField F) Ψ Φ Ω
        (fun r ↦ 4 * r ^ 2) (fun r ↦ 4 * r ^ 2) κ 8 ∧
      IsSmoothLevelSetRep X F_nom φ ∧
      IsLowDiscrepancySeq X pts ∧
      Metric.closedBall 0 w_bar ⊂ Ω ∧
      ¬ boundaryTightened Ω w_bar ⊆ maximalRCIUnion F X U W ∧
      ¬ boundaryTightened F_nom w_bar ⊆
        robustFeasibleRegion F X U W (maximalRCIUnion F X U W) 4 := by
  dsimp only
  obtain ⟨hX, hU, hW, hLip, hStage, hTerm, -, hssub, -, -, hmax_empty, hnot_sub⟩ :=
    not_lemma1_and_theorem2_rci_under_all_standing_hypotheses
  let aX : Fin 1 → ℝ := fun _ ↦ -(3 / 2)
  let bX : Fin 1 → ℝ := fun _ ↦ 3 / 2
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aX bX
  let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(1 / 8)) (fun _ ↦ 1 / 8)
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1) := fun x u w ↦ -(1 / 8 : ℝ) • x + u + w
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hX_ball : X = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (3 / 2) :=
    stateHypercube_symm_eq_closedBall_fin_one (3 / 2)
  have hFnom_eq : feasibleRegion (nominalField F) X U Ω 4 = X := by
    refine Set.Subset.antisymm (feasibleRegion_subset_state (nominalField F) X U Ω 4) ?_
    intro x₀ hx₀
    have hx₀_norm : ‖x₀‖ ≤ 3 / 2 := by
      rwa [hX_ball, mem_closedBall_zero_iff] at hx₀
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-(1 / 8 : ℝ) * t) • x₀
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    refine ⟨hx₀, ⟨x, u⟩, ?_, ?_, ?_⟩
    · refine isNominalTrajectoryOn_of_hasDerivWithinAt (by norm_num) (by simp [x])
        (by simp_rw [nominalField_apply]; dsimp only [F, x, u]; fun_prop) fun t _ ↦ ?_
      have hd1 : HasDerivAt (fun s : ℝ ↦ -(1 / 8 : ℝ) * s) (-(1 / 8 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(1 / 8 : ℝ))
      have hd : HasDerivAt x ((Real.exp (-(1 / 8 : ℝ) * t) * (-(1 / 8 : ℝ))) • x₀) t :=
        hd1.exp.smul_const x₀
      have hvel : (Real.exp (-(1 / 8 : ℝ) * t) * (-(1 / 8 : ℝ))) • x₀ =
          nominalField F (x t) (u t) := by
        simp only [nominalField_apply, F, x, u, add_zero, smul_smul]
        congr 1; ring
      exact (hvel ▸ hd).hasDerivWithinAt
    · intro t ht
      refine ⟨?_, fun _ ↦ ⟨by norm_num [u], by norm_num [u]⟩⟩
      rw [hX_ball, mem_closedBall_zero_iff]
      have hexp_le : Real.exp (-(1 / 8 : ℝ) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [ht.1])
      calc ‖x t‖ = Real.exp (-(1 / 8 : ℝ) * t) * ‖x₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ 1 * (3 / 2) := mul_le_mul hexp_le hx₀_norm (norm_nonneg x₀) zero_le_one
        _ = 3 / 2 := one_mul _
    · rw [mem_closedBall_zero_iff]
      have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        have h := Real.add_one_le_exp (1 / 2 : ℝ); linarith
      have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have hexp4 : Real.exp (-(1 / 8 : ℝ) * 4) ≤ 2 / 3 := by
        have hrew : (-(1 / 8 : ℝ) * 4) = -(1 / 2 : ℝ) := by norm_num
        rw [hrew, Real.exp_neg, inv_le_comm₀ hexp_pos (by norm_num : (0 : ℝ) < 2 / 3)]
        linarith
      calc ‖x 4‖ = Real.exp (-(1 / 8 : ℝ) * 4) * ‖x₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ (2 / 3) * (3 / 2) := mul_le_mul hexp4 hx₀_norm (norm_nonneg x₀) (by norm_num)
        _ = 1 := by norm_num
  have hrep : IsSmoothLevelSetRep X (feasibleRegion (nominalField F) X U Ω 4)
      (fun x ↦ (3 / 2 : ℝ) ^ 2 - (x 0) ^ 2) := by
    rw [hFnom_eq]
    have h := isSmoothLevelSetRep_closedBall_finOne_quadratic (R := 3 / 2) (M := 3 / 2)
      (by norm_num) le_rfl
    rwa [← hX_ball] at h
  have hpts : IsLowDiscrepancySeq X (affineHaltonSeq aX bX) :=
    isLowDiscrepancySeq_affineHaltonSeq fun _ ↦ by norm_num [aX, bX]
  have h0_btX : (0 : EuclideanSpace ℝ (Fin 1)) ∈ boundaryTightened X (1 / 2) := by
    rw [mem_boundaryTightened_iff_closedBall_subset (isClosed_stateHypercube _ _)
      (frontier_nonempty_of_nonempty_isBounded le_rfl ⟨0, fun _ ↦ by norm_num⟩
        (isBounded_stateHypercube _ _)) (by positivity : (0 : ℝ) < 1 / 2)]
    intro y hy
    change y ∈ X
    rw [hX_ball, mem_closedBall_zero_iff]
    rw [mem_closedBall_zero_iff] at hy; linarith
  have hnot_rob : ¬ boundaryTightened (feasibleRegion (nominalField F) X U Ω 4) (1 / 2) ⊆
      robustFeasibleRegion F X U (Metric.closedBall 0 (1 / 2))
        (maximalRCIUnion F X U (Metric.closedBall 0 (1 / 2))) 4 := by
    intro hsub
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        robustFeasibleRegion F X U (Metric.closedBall 0 (1 / 2))
          (maximalRCIUnion F X U (Metric.closedBall 0 (1 / 2))) 4 :=
      hsub (hFnom_eq.symm ▸ h0_btX)
    rcases mem_robustFeasibleRegion_iff.mp h0_mem with ⟨_, _, _, ⟨x_nom, _, _, hx_term⟩, _⟩
    rw [hmax_empty] at hx_term
    exact hx_term
  exact ⟨hX, hU, hW, hLip, hStage, hTerm, hrep, hpts, hssub, hnot_sub, hnot_rob⟩

/-- **End-to-end Section 4.1–4.2 robust NMPC containment theorem**: when `Ω₀ = {z | V z ≤ μ}` is a
`C¹` Lyapunov sublevel terminal set with continuous feedback `κ`, constant-disturbance trajectory
existence on `Ω₀`, nominal Lie decay `-c` dominating `L_V * δ_w` on a collar around `μ`, and
`Ω₀ ⊆ boundaryTightened Ω R_Ω`, `Ω₀` is continuous-time RCI inside `maximalRCIUnion F X U W` and
the tightened robust NMPC feasible region
`robustNMPCFeasibleRegion F (boundaryTightened X R_X) U Ω₀ T` is contained in
`robustFeasibleRegion F X U W Ω T`. -/
theorem robust_nmpc_end_to_end_containment {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {W : Set (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L_F T w_bar R_X R_Ω μ η c L_V δ_w : ℝ} {β : ℝ → ℝ}
    (hX_closed : IsClosed X) (hX_fr : (frontier X).Nonempty)
    (hΩ_closed : IsClosed Ω) (hΩ_fr : (frontier Ω).Nonempty)
    (hw_bar : 0 ≤ w_bar) (hW : W ⊆ disturbanceBox w_bar)
    (hLip : IsPerturbedLipschitzOn F X U W L_F β)
    (hR_X : gronwallTubeRadius L_F T (β w_bar) < R_X)
    (hR_Ω : gronwallTubeRadius L_F T (β w_bar) ≤ R_Ω)
    (hη : 0 < η) (hL_V : 0 ≤ L_V) (hmargin : L_V * δ_w ≤ c)
    (hV : ContDiff ℝ 1 V)
    (hsub_X : {z | V z ≤ μ} ⊆ X)
    (hsub_Ω : {z | V z ≤ μ} ⊆ boundaryTightened Ω R_Ω)
    (hκ_cont : Continuous κ)
    (hκ : ∀ z, V z ≤ μ → κ z ∈ U)
    (hexists : ∀ x₀, V x₀ ≤ μ → ∀ T' : ℝ, 0 ≤ T' → ∀ w₀ ∈ W,
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsPerturbedTrajectoryOn F T' x₀ x (fun t ↦ κ (x t)) (fun _ ↦ w₀))
    (hnom : ∀ z, μ - η ≤ V z → V z ≤ μ + η →
      fderiv ℝ V z (nominalField F z (κ z)) ≤ -c)
    (hgrad : ∀ z, μ - η ≤ V z → V z ≤ μ + η → ‖fderiv ℝ V z‖ ≤ L_V)
    (hdist : ∀ z, μ - η ≤ V z → V z ≤ μ + η → ∀ w ∈ W,
      ‖F z (κ z) w - nominalField F z (κ z)‖ ≤ δ_w) :
    let Ω₀ : Set (EuclideanSpace ℝ (Fin n)) := {z | V z ≤ μ}
    IsRobustControlInvariant F X U W Ω₀ ∧
      Ω₀ ⊆ maximalRCIUnion F X U W ∧
      robustNMPCFeasibleRegion F (boundaryTightened X R_X) U Ω₀ T ⊆
        robustFeasibleRegion F X U W Ω T := by
  dsimp only
  have hrci : IsRobustControlInvariant F X U W {z | V z ≤ μ} :=
    isRobustControlInvariant_sublevel_of_nominal_decay hη hL_V hmargin hV hsub_X hκ_cont hκ
      hexists hnom hgrad hdist
  refine ⟨hrci, subset_maximalRCIUnion hrci, ?_⟩
  exact (robustNMPCFeasibleRegion_mono_terminal F (boundaryTightened X R_X) U hsub_Ω T).trans
    (tightened_feasibleRegion_subset_robust_of_isPerturbedLipschitzOn hX_closed hX_fr
      hΩ_closed hΩ_fr hw_bar hW hLip hR_X hR_Ω)

/-- **Non-vacuity witness for `robust_nmpc_end_to_end_containment`**: on `EuclideanSpace ℝ (Fin 1)`
with `F x u w = -(2 : ℝ) • x + u + w`, `X = [-2, 2]`, `U = [-1, 1]`, `w_bar = 1 / 10`,
`W = closedBall 0 (1 / 10)`, `Ω = [-1, 1]`, `V x = ‖x‖ ^ 2`, `κ = 0`, `μ = 1 / 4`, `η = 1 / 8`,
`T = 1 / 10`, and `R_X = R_Ω = 1 / 2`, every hypothesis of `robust_nmpc_end_to_end_containment`
holds and `0` lies in both the tightened robust NMPC feasible region and `robustFeasibleRegion`. -/
theorem exists_robust_nmpc_end_to_end_witness :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)
    let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
    let w_bar : ℝ := 1 / 10
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) := fun x u w ↦ -(2 : ℝ) • x + u + w
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let μ : ℝ := 1 / 4
    let η : ℝ := 1 / 8
    let T : ℝ := 1 / 10
    let R_X : ℝ := 1 / 2
    let R_Ω : ℝ := 1 / 2
    let Ω₀ : Set (EuclideanSpace ℝ (Fin 1)) := {z | V z ≤ μ}
    IsClosed X ∧ (frontier X).Nonempty ∧ IsClosed Ω ∧ (frontier Ω).Nonempty ∧
      0 ≤ w_bar ∧ W ⊆ disturbanceBox w_bar ∧ IsPerturbedLipschitzOn F X U W 2 id ∧
      gronwallTubeRadius 2 T (id w_bar) < R_X ∧ gronwallTubeRadius 2 T (id w_bar) ≤ R_Ω ∧
      0 < η ∧ (0 : ℝ) ≤ 2 ∧ (2 : ℝ) * (1 / 10) ≤ 1 / 2 ∧
      ContDiff ℝ 1 V ∧ Ω₀ ⊆ X ∧ Ω₀ ⊆ boundaryTightened Ω R_Ω ∧
      Continuous κ ∧ (∀ z, V z ≤ μ → κ z ∈ U) ∧
      (∀ x₀, V x₀ ≤ μ → ∀ T' : ℝ, 0 ≤ T' → ∀ w₀ ∈ W,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
          IsPerturbedTrajectoryOn F T' x₀ x (fun t ↦ κ (x t)) (fun _ ↦ w₀)) ∧
      (∀ z, μ - η ≤ V z → V z ≤ μ + η → fderiv ℝ V z (nominalField F z (κ z)) ≤ -(1 / 2)) ∧
      (∀ z, μ - η ≤ V z → V z ≤ μ + η → ‖fderiv ℝ V z‖ ≤ 2) ∧
      (∀ z, μ - η ≤ V z → V z ≤ μ + η → ∀ w ∈ W,
        ‖F z (κ z) w - nominalField F z (κ z)‖ ≤ 1 / 10) ∧
      IsRobustControlInvariant F X U W Ω₀ ∧
      Ω₀ ⊆ maximalRCIUnion F X U W ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈
        robustNMPCFeasibleRegion F (boundaryTightened X R_X) U Ω₀ T ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ robustFeasibleRegion F X U W Ω T := by
  dsimp only
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)
  let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
  let w_bar : ℝ := 1 / 10
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1) := fun x u w ↦ -(2 : ℝ) • x + u + w
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let μ : ℝ := 1 / 4
  let η : ℝ := 1 / 8
  let T : ℝ := 1 / 10
  let R_X : ℝ := 1 / 2
  let R_Ω : ℝ := 1 / 2
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 1)) := {z | V z ≤ μ}
  have hX_ball : X = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
    stateHypercube_symm_eq_closedBall_fin_one 2
  have hΩ_ball : Ω = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    stateHypercube_symm_eq_closedBall_fin_one 1
  have hX_closed : IsClosed X := isClosed_stateHypercube _ _
  have hΩ_closed : IsClosed Ω := isClosed_stateHypercube _ _
  have hX_fr : (frontier X).Nonempty :=
    frontier_nonempty_of_nonempty_isBounded le_rfl ⟨0, fun _ ↦ by norm_num⟩
      (isBounded_stateHypercube _ _)
  have hΩ_fr : (frontier Ω).Nonempty :=
    frontier_nonempty_of_nonempty_isBounded le_rfl ⟨0, fun _ ↦ by norm_num⟩
      (isBounded_stateHypercube _ _)
  have hW : W ⊆ disturbanceBox w_bar := closedBall_zero_subset_disturbanceBox w_bar
  have hLip : IsPerturbedLipschitzOn F X U W 2 id := by
    refine isPerturbedLipschitzOn_iff.mpr ⟨by positivity, ODE.isClassK_id,
      fun x₁ _ x₂ _ u _ w _ ↦ ?_⟩
    have hdiff : F x₁ u w - F x₂ u 0 = -(2 : ℝ) • (x₁ - x₂) + w := by
      simp only [F, add_zero]; module
    have hw_norm : ‖w‖ ≤ ‖WithLp.ofLp w‖ := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp w) 0
    rw [hdiff, id_eq]
    calc ‖-(2 : ℝ) • (x₁ - x₂) + w‖
      _ ≤ ‖-(2 : ℝ) • (x₁ - x₂)‖ + ‖w‖ := norm_add_le _ _
      _ = 2 * ‖x₁ - x₂‖ + ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
      _ ≤ 2 * ‖x₁ - x₂‖ + ‖WithLp.ofLp w‖ := by linarith
  have hexp_le : Real.exp (2 * T) ≤ 5 / 4 := by
    have hneg : (4 / 5 : ℝ) ≤ Real.exp (-(2 * T)) := by
      have h := Real.add_one_le_exp (-(2 * T)); dsimp only [T] at h ⊢; linarith
    rw [Real.exp_neg] at hneg
    have hexp_pos : 0 < Real.exp (2 * T) := Real.exp_pos _
    have hmul : (4 / 5 : ℝ) * Real.exp (2 * T) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hneg hexp_pos.le
      rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
    linarith
  have hR_X : gronwallTubeRadius 2 T (id w_bar) < R_X := by
    rw [gronwallTubeRadius_apply, id_eq]; dsimp only [T, w_bar, R_X]; linarith
  have hR_Ω : gronwallTubeRadius 2 T (id w_bar) ≤ R_Ω := hR_X.le
  have hV_cd : ContDiff ℝ 1 V := contDiff_norm_sq ℝ
  have hΩ₀_norm : ∀ z ∈ Ω₀, ‖z‖ ≤ 1 / 2 := fun z hz ↦ by
    have hsq : ‖z‖ ^ 2 ≤ 1 / 4 := hz; nlinarith [norm_nonneg z]
  have hsub_X : Ω₀ ⊆ X := fun z hz ↦ by
    rw [hX_ball, mem_closedBall_zero_iff]; linarith [hΩ₀_norm z hz]
  have hsub_Ω : Ω₀ ⊆ boundaryTightened Ω R_Ω := fun z hz ↦ by
    rw [mem_boundaryTightened_iff_closedBall_subset hΩ_closed hΩ_fr (by positivity : (0 : ℝ) < R_Ω)]
    intro y hy
    rw [hΩ_ball, mem_closedBall_zero_iff]
    have hyz : ‖y - z‖ ≤ 1 / 2 := by simpa [dist_eq_norm, R_Ω] using mem_closedBall.mp hy
    calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 := by linarith [hΩ₀_norm z hz]
  have hκU : ∀ z, V z ≤ μ → κ z ∈ U := fun _ _ _ ↦ ⟨by norm_num [κ], by norm_num [κ]⟩
  have hexists : ∀ x₀, V x₀ ≤ μ → ∀ T' : ℝ, 0 ≤ T' → ∀ w₀ ∈ W,
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
        IsPerturbedTrajectoryOn F T' x₀ x (fun t ↦ κ (x t)) (fun _ ↦ w₀) := by
    intro x₀ _ T' hT' w₀ _
    let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ Real.exp (-2 * t) • x₀ + ((1 - Real.exp (-2 * t)) / 2) • w₀
    refine ⟨x, isPerturbedTrajectoryOn_of_hasDerivWithinAt hT' (by simp [x])
      (by dsimp only [F, κ, x]; fun_prop) fun t _ ↦ ?_⟩
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      exact hd1.exp
    have hd_a : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s) • x₀)
        ((Real.exp (-2 * t) * (-2)) • x₀) t := hd_exp.smul_const x₀
    have hd_b : HasDerivAt (fun s : ℝ ↦ ((1 - Real.exp (-2 * s)) / 2) • w₀)
        (Real.exp (-2 * t) • w₀) t := by
      have hsc : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2) (Real.exp (-2 * t)) t := by
        refine (((hasDerivAt_const t (1 : ℝ)).sub hd_exp).div_const 2).congr_deriv ?_; ring
      exact hsc.smul_const w₀
    have hvel : (Real.exp (-2 * t) * (-2)) • x₀ + Real.exp (-2 * t) • w₀ =
        F (x t) (κ (x t)) w₀ := by
      dsimp only [F, κ, x]
      rw [add_zero, smul_add, smul_smul, smul_smul, add_assoc]
      congr 1
      · congr 1; ring
      · module
    exact (hvel ▸ (hd_a.add hd_b)).hasDerivWithinAt
  have hfderiv (z : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt V (2 • innerSL ℝ z) z := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hnom : ∀ z, μ - η ≤ V z → V z ≤ μ + η →
      fderiv ℝ V z (nominalField F z (κ z)) ≤ -(1 / 2) := by
    intro z hz1 _
    rw [(hfderiv z).fderiv]
    have hnf : nominalField F z (κ z) = -(2 : ℝ) • z := by simp [nominalField_apply, F, κ]
    rw [hnf]
    have hval : (2 • innerSL ℝ z) (-(2 : ℝ) • z) = -(4 * ‖z‖ ^ 2) := by
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hval]; dsimp only [V, μ, η] at hz1; linarith
  have hgrad : ∀ z, μ - η ≤ V z → V z ≤ μ + η → ‖fderiv ℝ V z‖ ≤ 2 := by
    intro z _ hz2
    rw [(hfderiv z).fderiv]
    have hzn : ‖z‖ ≤ 1 := by dsimp only [V, μ, η] at hz2; nlinarith [norm_nonneg z]
    have h2 : (2 • innerSL ℝ z : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ z := by
      ext y; simp [nsmul_eq_mul]
    rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), innerSL_apply_norm]
    linarith
  have hdist : ∀ z, μ - η ≤ V z → V z ≤ μ + η → ∀ w ∈ W,
      ‖F z (κ z) w - nominalField F z (κ z)‖ ≤ 1 / 10 := by
    intro z _ _ w hw
    have hwn : ‖w‖ ≤ 1 / 10 := by simpa only [w_bar] using mem_closedBall_zero_iff.mp hw
    simpa only [nominalField_apply, F, add_zero, add_sub_cancel_left] using hwn
  have hcont := robust_nmpc_end_to_end_containment hX_closed hX_fr hΩ_closed hΩ_fr
    (by positivity : (0 : ℝ) ≤ w_bar) hW hLip hR_X hR_Ω (by positivity : (0 : ℝ) < η)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) * (1 / 10) ≤ 1 / 2)
    hV_cd hsub_X hsub_Ω continuous_const hκU hexists hnom hgrad hdist
  have h0_btX : (0 : EuclideanSpace ℝ (Fin 1)) ∈ boundaryTightened X R_X := by
    rw [mem_boundaryTightened_iff_closedBall_subset hX_closed hX_fr (by positivity : (0 : ℝ) < R_X)]
    intro y hy
    rw [hX_ball, mem_closedBall_zero_iff]
    rw [mem_closedBall_zero_iff] at hy; dsimp only [R_X] at hy; linarith
  have h0_nmpc : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      robustNMPCFeasibleRegion F (boundaryTightened X R_X) U Ω₀ T := by
    refine mem_robustNMPCFeasibleRegion_iff.mpr
      ⟨h0_btX, ⟨fun _ ↦ 0, fun _ ↦ 0⟩,
        isNominalTrajectoryOn_of_hasDerivWithinAt (by positivity) rfl
          (by dsimp only; exact continuousOn_const)
          (fun t _ ↦ by
            have h0 : nominalField F 0 0 = 0 := by simp [nominalField_apply, F]
            rw [h0]; exact hasDerivWithinAt_const t _ 0),
        fun _ _ ↦ ⟨h0_btX, hκU 0 (by simp [V, μ])⟩, by simp [Ω₀, V, μ]⟩
  exact ⟨hX_closed, hX_fr, hΩ_closed, hΩ_fr, by positivity, hW, hLip, hR_X, hR_Ω,
    by positivity, by norm_num, by norm_num, hV_cd, hsub_X, hsub_Ω, continuous_const, hκU,
    hexists, hnom, hgrad, hdist, hcont.1, hcont.2.1, h0_nmpc, hcont.2.2 h0_nmpc⟩

end RobustNMPCIntegration

end Papers.arxiv_2012_03428
