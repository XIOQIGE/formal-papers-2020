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

public import Papers.arxiv_2012_03428.BoundaryTightening
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Robust Tube-Feasible Regions, Grönwall Tube Bounds, and Tightened NMPC

This module formalizes the robust tube-feasible region, the $L^1$–Grönwall perturbed-vs-nominal
tube bound, horizon-$2$ unscaled-margin counterexamples (including a standing-hypothesis-complete
counterexample satisfying Assumptions 1–3, nominal RCI of `Ω`, and `closedBall 0 w_bar ⊂ Ω`), and
the repaired robust NMPC feasible region containment theorems with a concrete non-vacuity witness
from Section 4.2 of Yuanqiang Zhou, Dewei Li, Yugeng Xi, and Yunwen Xu, *"Data-driven
approximation for feasible regions in nonlinear model predictive control"*, `arXiv:2012.03428`.

## Main declarations

* `Papers.arxiv_2012_03428.robustFeasibleRegion`,
  `Papers.arxiv_2012_03428.robustFeasibleRegion_subset_feasibleRegion`: continuous-time robust
  tube-feasible region for the perturbed nonlinear system.
* `Papers.arxiv_2012_03428.gronwallTubeRadius`,
  `Papers.arxiv_2012_03428.norm_perturbed_sub_nominal_le`: Grönwall tube radius and trajectory
  tracking deviation bound.
* `Papers.arxiv_2012_03428.not_boundaryTightened_subset_robustFeasibleRegion_horizon_two`,
  `Papers.arxiv_2012_03428.not_theorem2_boundaryTightened_under_assumptions_1_2_3`:
  explicit $T = 2$ counterexamples showing $\bar{\mathbb{F}}_0 = \{x \in \mathbb{F} :
  |x|_{\partial \mathbb{F}} \ge \bar{w}\} \not\subseteq \bar{\mathbb{F}}$ without horizon/Lipschitz
  scaling, including a counterexample satisfying all standing Assumptions 1–3, nominal RCI of `Ω`,
  and `Metric.closedBall 0 w_bar ⊂ Ω`.
* `Papers.arxiv_2012_03428.robust_tube_containment_of_initial_error`,
  `Papers.arxiv_2012_03428.tightened_feasibleRegion_subset_robust_of_isPerturbedLipschitzOn`,
  `Papers.arxiv_2012_03428.tightened_feasibleRegion_subset_robust_global`,
  `Papers.arxiv_2012_03428.exists_tightened_feasibleRegion_subset_robust_witness`:
  tube containment, repaired Theorem 2 via Grönwall-scaled boundary tightening of `X` and `Ω`, and
  a concrete non-degenerate non-vacuity witness.

## Source correspondence

* Section 4.2 Eqs. (30)–(31) and Theorem 2
  (`\label{theprem:main:two}`, lines 586–614): `robustFeasibleRegion`, `gronwallTubeRadius`,
  `norm_perturbed_sub_nominal_le`,
  `not_theorem2_boundaryTightened_under_assumptions_1_2_3`,
  `tightened_feasibleRegion_subset_robust_of_isPerturbedLipschitzOn`,
  `robust_tube_containment_of_initial_error`,
  `exists_tightened_feasibleRegion_subset_robust_witness`.

## Formalization notes

* Section 4.2, Theorem 2 (`root.tex`, lines 605–612):
  the unscaled boundary margin $|x|_{\partial \mathbb{F}} \ge \bar{w}$ does not account for
  horizon and Lipschitz growth $\bar{w} T e^{L_F T}$
  (`not_boundaryTightened_subset_robustFeasibleRegion_horizon_two`,
  `not_theorem2_boundaryTightened_under_assumptions_1_2_3`); the positive robust containment
  result is formalized via Grönwall tube tightening of `X` and `Ω`
  (`tightened_feasibleRegion_subset_robust_of_isPerturbedLipschitzOn`,
  `exists_tightened_feasibleRegion_subset_robust_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2012_03428

open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace Topology


section RobustTubeFeasibility
variable {n m : ℕ}

private lemma norm_single_euclid_rt {k : ℕ} (i : Fin k) (r : ℝ) :
    ‖EuclideanSpace.single i r‖ = |r| := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_single 2 (β := fun _ : Fin k ↦ ℝ) i r

private lemma isPerturbedLipschitzOn_finOne_add_rt
    (X U W : Set (EuclideanSpace ℝ (Fin 1))) :
    IsPerturbedLipschitzOn
      (fun (_ u w : EuclideanSpace ℝ (Fin 1)) ↦ u + w) X U W 0 id := by
  refine isPerturbedLipschitzOn_iff.mpr ⟨le_rfl, ODE.isClassK_id, fun _ _ _ _ u _ w _ ↦ ?_⟩
  rw [zero_mul, zero_add, id_eq, add_sub_add_left_eq_sub, sub_zero, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp w) 0

/-- True continuous-time robust tube-feasible region on `[0, T]`: states `x₀ ∈ X` admitting an
admissible open-loop input `u(t) ∈ U` generating a nominal trajectory into `Ω` and keeping
every perturbed trajectory in `X` on `[0, T]` and in `Ω` at `t = T` across `W`. -/
def robustFeasibleRegion
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n))) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) : Set
        (EuclideanSpace ℝ (Fin n)) :=
  {x₀ | x₀ ∈ X ∧ ∃ u : ℝ → EuclideanSpace ℝ (Fin m), (∀ t ∈ Icc 0 T, u t ∈ U) ∧
    (∃ x_nom : ℝ → EuclideanSpace ℝ (Fin n), IsNominalTrajectoryOn (nominalField F) T x₀ x_nom u ∧
      (∀ t ∈ Icc 0 T, x_nom t ∈ X) ∧ x_nom T ∈ Ω) ∧
    ∀ (x w : ℝ → EuclideanSpace ℝ (Fin n)), (∀ t ∈ Icc 0 T, w t ∈ W)
        → IsPerturbedTrajectoryOn F T x₀ x u w →
      (∀ t ∈ Icc 0 T, x t ∈ X) ∧ x T ∈ Ω}

/-- Definitional equality for `robustFeasibleRegion`. -/
theorem robustFeasibleRegion_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (W : Set (EuclideanSpace ℝ (Fin n))) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    robustFeasibleRegion F X U W Ω T =
      {x₀ | x₀ ∈ X ∧ ∃ u : ℝ → EuclideanSpace ℝ (Fin m), (∀ t ∈ Icc 0 T, u t ∈ U) ∧
        (∃ x_nom : ℝ → EuclideanSpace ℝ (Fin n), IsNominalTrajectoryOn
            (nominalField F) T x₀ x_nom u ∧
          (∀ t ∈ Icc 0 T, x_nom t ∈ X) ∧ x_nom T ∈ Ω) ∧
        ∀ (x w : ℝ → EuclideanSpace ℝ (Fin n)), (∀ t ∈ Icc 0 T, w t ∈ W)
            → IsPerturbedTrajectoryOn F T x₀ x u w →
          (∀ t ∈ Icc 0 T, x t ∈ X) ∧ x T ∈ Ω} := rfl

@[simp, grind =] theorem mem_robustFeasibleRegion_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin m))} {W : Set (EuclideanSpace ℝ (Fin n))}
        {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ robustFeasibleRegion F X U W Ω T ↔
      x₀ ∈ X ∧ ∃ u : ℝ → EuclideanSpace ℝ (Fin m), (∀ t ∈ Icc 0 T, u t ∈ U) ∧
        (∃ x_nom : ℝ → EuclideanSpace ℝ (Fin n), IsNominalTrajectoryOn
            (nominalField F) T x₀ x_nom u ∧
          (∀ t ∈ Icc 0 T, x_nom t ∈ X) ∧ x_nom T ∈ Ω) ∧
        ∀ (x w : ℝ → EuclideanSpace ℝ (Fin n)), (∀ t ∈ Icc 0 T, w t ∈ W)
            → IsPerturbedTrajectoryOn F T x₀ x u w →
          (∀ t ∈ Icc 0 T, x t ∈ X) ∧ x T ∈ Ω := Iff.rfl

/-- Every state in `robustFeasibleRegion` is nominally feasible (`feasibleRegion`). -/
theorem robustFeasibleRegion_subset_feasibleRegion
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
        (W : Set (EuclideanSpace ℝ (Fin n))) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    robustFeasibleRegion F X U W Ω T ⊆ feasibleRegion (nominalField F) X U Ω T := by
  intro x₀ hx
  rcases mem_robustFeasibleRegion_iff.mp hx with ⟨hx₀, u, hu, ⟨x_nom, hx_nom, hxX, hxΩ⟩, _⟩
  exact mem_feasibleRegion_iff.mpr
    ⟨hx₀, ⟨x_nom, u⟩, hx_nom, fun t ht ↦ ⟨hxX t ht, hu t ht⟩, hxΩ⟩

/-- Grönwall disturbance tube radius `T * δ_w * exp (L_F * T)` over horizon `T`. -/
noncomputable def gronwallTubeRadius (L_F T δ_w : ℝ) : ℝ := T * δ_w * Real.exp (L_F * T)

/-- Definitional equality for `gronwallTubeRadius`. -/
theorem gronwallTubeRadius_def (L_F T δ_w : ℝ) :
    gronwallTubeRadius L_F T δ_w = T * δ_w * Real.exp (L_F * T) := rfl

@[simp, grind =] theorem gronwallTubeRadius_apply (L_F T δ_w : ℝ) :
    gronwallTubeRadius L_F T δ_w = T * δ_w * Real.exp (L_F * T) := rfl

/-- Nonnegativity of `gronwallTubeRadius` when `0 ≤ T` and `0 ≤ δ_w`. -/
theorem gronwallTubeRadius_nonneg {L_F T δ_w : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ_w) :
    0 ≤ gronwallTubeRadius L_F T δ_w := by rw [gronwallTubeRadius_apply]; positivity

/-- Strict positivity of `gronwallTubeRadius` when `0 < T` and `0 < δ_w`. -/
theorem gronwallTubeRadius_pos {L_F T δ_w : ℝ} (hT : 0 < T) (hδ : 0 < δ_w) :
    0 < gronwallTubeRadius L_F T δ_w := by rw [gronwallTubeRadius_apply]; positivity

/-- **Counterexample to unscaled `w_bar` boundary tightening of `feasibleRegion` at `T = 2`**:
on `EuclideanSpace ℝ (Fin 1)` with `F x u w = u + w`, `X = [-2, 2]`, `U = [-1/2, 1/2]`,
`W = closedBall 0 (1/2)`, `Ω = closedBall 0 (1/4)`, and `T = 2`, the state `x₀ = 3/4` belongs to
`boundaryTightened (feasibleRegion (nominalField F) X U Ω 2) (1/2)` yet is not in
`robustFeasibleRegion F X U W Ω 2`. -/
theorem not_boundaryTightened_subset_robustFeasibleRegion_horizon_two :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)
    let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(1 / 2)) (fun _ ↦ 1 / 2)
    let w_bar : ℝ := 1 / 2
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
        → EuclideanSpace ℝ (Fin 1) := fun _ u w ↦ u + w
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 4)
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 4)
    IsHypercubeStateSet (fun _ ↦ -2) (fun _ ↦ 2) X ∧ IsInputConstraintSet U ∧
      IsPerturbedLipschitzOn F X U W 0 id ∧
      feasibleRegion (nominalField F) X U Ω 2 = Metric.closedBall 0 (5 / 4) ∧
      x₀ ∈ boundaryTightened (feasibleRegion (nominalField F) X U Ω 2) w_bar ∧
      x₀ ∉ robustFeasibleRegion F X U W Ω 2 := by
  dsimp only
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)
  let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(1 / 2)) (fun _ ↦ 1 / 2)
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
      → EuclideanSpace ℝ (Fin 1) := fun _ u w ↦ u + w
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 4)
  have hX : IsHypercubeStateSet (fun _ : Fin 1 ↦ -2) (fun _ ↦ 2) X :=
    isHypercubeStateSet_iff.mpr ⟨rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hU : IsInputConstraintSet U :=
    isInputConstraintSet_stateHypercube fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hLip : IsPerturbedLipschitzOn F X U W 0 id :=
    isPerturbedLipschitzOn_finOne_add_rt X U W
  have hU_eq : U = Metric.closedBall 0 (1 / 2) := stateHypercube_symm_eq_closedBall_fin_one (1 / 2)
  have hX_eq : X = Metric.closedBall 0 2 := stateHypercube_symm_eq_closedBall_fin_one 2
  have hfeas_eq : feasibleRegion (nominalField F) X U Ω 2 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4) := by
    ext z; constructor
    · intro hz
      rcases mem_feasibleRegion_iff.mp hz with ⟨_, ⟨x, u⟩, hx, hXU, hx2⟩
      rw [mem_closedBall_zero_iff]
      have hx2_eq : x 2 = z + ∫ τ in (0 : ℝ)..2, u τ := by
        have h := hx.2.2.2 2 ⟨by norm_num, le_rfl⟩
        simpa only [nominalField_apply, F, add_zero] using h
      have hu_norm : ‖∫ τ in (0 : ℝ)..2, u τ‖ ≤ 1 := by
        have hpt : ∀ τ ∈ uIoc (0 : ℝ) 2, ‖u τ‖ ≤ (1 / 2 : ℝ) := fun τ hτ ↦ by
          rw [uIoc_of_le (by norm_num)] at hτ
          have huτ := (hXU τ (Ioc_subset_Icc_self hτ)).2
          rwa [hU_eq, mem_closedBall_zero_iff] at huτ
        calc ‖∫ τ in (0 : ℝ)..2, u τ‖
          _ ≤ (1 / 2 : ℝ) * |2 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          _ = 1 := by norm_num
      have hx2_norm : ‖x 2‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hx2
      calc ‖z‖ = ‖x 2 - ∫ τ in (0 : ℝ)..2, u τ‖ := by rw [hx2_eq, add_sub_cancel_right]
        _ ≤ ‖x 2‖ + ‖∫ τ in (0 : ℝ)..2, u τ‖ := norm_sub_le _ _
        _ ≤ 5 / 4 := by linarith
    · intro hz; rw [mem_closedBall_zero_iff] at hz
      have hzX : z ∈ X := by rw [hX_eq, mem_closedBall_zero_iff]; linarith
      let u₀ : EuclideanSpace ℝ (Fin 1) := (-2 / 5 : ℝ) • z
      have hu₀_U : u₀ ∈ U := by
        rw [hU_eq, mem_closedBall_zero_iff]; dsimp only [u₀]
        rw [norm_smul, Real.norm_eq_abs]; norm_num; linarith
      let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 - (2 / 5 : ℝ) * t) • z
      have hx_traj : IsNominalTrajectoryOn (nominalField F) 2 z x (fun _ ↦ u₀) := by
        refine isNominalTrajectoryOn_of_hasDerivWithinAt (by positivity) (by simp [x])
          continuousOn_const fun t _ ↦ ?_
        have hd_sc : HasDerivAt (fun s : ℝ ↦ 1 - (2 / 5 : ℝ) * s) (-2 / 5 : ℝ) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (2 / 5 : ℝ))).congr_deriv
            (by ring)
        simpa only [nominalField_apply, F, add_zero, u₀, neg_div] using
          (hd_sc.smul_const z).hasDerivWithinAt
      refine mem_feasibleRegion_iff.mpr
        ⟨hzX, ⟨x, fun _ ↦ u₀⟩, hx_traj, fun t ht ↦ ⟨?_, hu₀_U⟩, ?_⟩
      · dsimp only
        rw [hX_eq, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
        have hcoef : |1 - (2 / 5 : ℝ) * t| ≤ 1 :=
          abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        nlinarith [norm_nonneg z]
      · dsimp only
        rw [mem_closedBall_zero_iff, show x 2 = (1 / 5 : ℝ) • z by simp [x]; module,
          norm_smul, Real.norm_eq_abs]; norm_num; linarith
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by rw [norm_single_euclid_rt]; norm_num
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 4)
  have hx₀_eq : x₀ = (3 / 4 : ℝ) • e := by ext i; fin_cases i; simp [x₀, e]
  have hx₀_bt : x₀ ∈ boundaryTightened (feasibleRegion (nominalField F) X U Ω 2) (1 / 2) := by
    rw [hfeas_eq]
    have hfr_ne : (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4))).Nonempty :=
      frontier_nonempty_of_nonempty_isBounded le_rfl ⟨0, mem_closedBall_self (by positivity)⟩
        isBounded_closedBall
    rw [mem_boundaryTightened_iff_closedBall_subset isClosed_closedBall hfr_ne (by positivity)]
    intro y hy; rw [mem_closedBall_zero_iff]
    have hyx : ‖y - x₀‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using mem_closedBall.mp hy
    have hx₀n : ‖x₀‖ = 3 / 4 := by rw [norm_single_euclid_rt]; norm_num
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 5 / 4 := by linarith
  have hx₀_not_rob : x₀ ∉ robustFeasibleRegion F X U W Ω 2 := by
    intro hmem
    rcases mem_robustFeasibleRegion_iff.mp hmem with ⟨_, u, huU, ⟨x_nom, hx_nom, _, _⟩, hrob⟩
    let w : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 2 : ℝ) • e
    have hw_W : ∀ t ∈ Icc (0 : ℝ) 2, w t ∈ W := fun _ _ ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he_norm]; norm_num
    let x_pert : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ x_nom t + (t / 2 : ℝ) • e
    have hu_int : IntegrableOn u (Icc 0 2) := by
      simpa only [nominalField_apply, F, add_zero] using hx_nom.2.2.1
    have hx_pert_traj : IsPerturbedTrajectoryOn F 2 x₀ x_pert u w := by
      refine isPerturbedTrajectoryOn_iff.mpr ⟨by positivity,
        hx_nom.2.1.add ((continuous_id.div_const 2).smul continuous_const).continuousOn,
        hu_int.add continuousOn_const.integrableOn_Icc, fun t ht ↦ ?_⟩
      have hi_u := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hu_int.mono_set (Icc_subset_Icc_right ht.2))
      have hint_w : (∫ τ in (0 : ℝ)..t, w τ) = (t / 2 : ℝ) • e := by simp [w]; module
      dsimp only [x_pert, F]
      rw [intervalIntegral.integral_add hi_u intervalIntegrable_const, hint_w, ← add_assoc]
      congr 1
      simpa only [nominalField_apply, F, add_zero] using hx_nom.2.2.2 t ht
    have hx2_Ω : x_pert 2 ∈ Ω := (hrob x_pert w hw_W hx_pert_traj).2
    let hproj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hcomm : (∫ τ in (0 : ℝ)..2, u τ) 0 = ∫ τ in (0 : ℝ)..2, u τ 0 := by
      simpa only [hproj, EuclideanSpace.proj, PiLp.proj_apply] using
        (hproj.intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mpr hu_int)).symm
    have hxnom2 : x_nom 2 = x₀ + ∫ τ in (0 : ℝ)..2, u τ := by
      simpa only [nominalField_apply, F, add_zero] using hx_nom.2.2.2 2 ⟨by positivity, le_rfl⟩
    have hx2_coord : x_pert 2 0 = 7 / 4 + ∫ τ in (0 : ℝ)..2, u τ 0 := by
      have he0 : e 0 = 1 := by simp [e]
      simp only [x_pert, hxnom2, hx₀_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcomm, he0]
      ring
    have hu0_int : IntervalIntegrable (fun τ ↦ u τ 0) volume 0 2 := by
      have hu0_on : IntegrableOn (fun τ ↦ hproj (u τ)) (Icc 0 2) := hproj.integrable_comp hu_int
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mpr hu0_on
    have hint_ge : (-1 : ℝ) ≤ ∫ τ in (0 : ℝ)..2, u τ 0 := by
      rw [show (-1 : ℝ) = ∫ _ in (0 : ℝ)..2, (-1 / 2 : ℝ) by norm_num]
      exact intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const hu0_int
        fun τ hτ ↦ by linarith [(huU τ hτ 0).1]
    have hx2_ge : (3 / 4 : ℝ) ≤ x_pert 2 0 := by linarith
    linarith [(abs_le.mp (closedBall_zero_subset_disturbanceBox (1 / 4) hx2_Ω 0)).2]
  exact ⟨hX, hU, hLip, hfeas_eq, hx₀_bt, hx₀_not_rob⟩

/-- **Quantitative Grönwall perturbed-vs-nominal trajectory tube bound**: if `x_pert` and `x_nom`
satisfy
`‖F(x_pert τ, u τ, w τ) - nominalField F (x_nom τ) (u τ)‖ ≤ L_F * ‖x_pert τ - x_nom τ‖ + δ_w`
on `[0, T]`, then
`‖x_pert t - x_nom t‖ ≤ (‖x_init_pert - x_init_nom‖ + t * δ_w) * exp (L_F * t)`. -/
theorem norm_perturbed_sub_nominal_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {T L_F δ_w : ℝ}
    {x_init_pert x_init_nom : EuclideanSpace ℝ (Fin n)}
        {x_pert x_nom : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
        {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hL_F : 0 ≤ L_F) (hδ_w : 0 ≤ δ_w) (hx_pert : IsPerturbedTrajectoryOn F T x_init_pert x_pert u w)
    (hx_nom : IsNominalTrajectoryOn (nominalField F) T x_init_nom x_nom u)
    (hlip : ∀ τ ∈ Icc 0 T,
      ‖F (x_pert τ) (u τ) (w τ) - nominalField F (x_nom τ) (u τ)‖ ≤
        L_F * ‖x_pert τ - x_nom τ‖ + δ_w) :
    ∀ t ∈ Icc 0 T,
      ‖x_pert t - x_nom t‖ ≤ (‖x_init_pert - x_init_nom‖ + t * δ_w) * Real.exp (L_F * t) := by
  intro t ht
  let φ : ℝ → ℝ := fun s ↦ ‖x_pert s - x_nom s‖
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    ((hx_pert.2.1.sub hx_nom.2.1).norm).mono (Icc_subset_Icc_right ht.2)
  have hle : ∀ r ∈ Icc 0 t,
      φ r ≤ (‖x_init_pert - x_init_nom‖ + t * δ_w) + ∫ s in (0 : ℝ)..r, L_F * φ s := by
    intro r hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hi_p : IntervalIntegrable (fun τ ↦ F (x_pert τ) (u τ) (w τ)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hx_pert.2.2.1.mono_set (Icc_subset_Icc_right hrT.2))
    have hi_n : IntervalIntegrable (fun τ ↦ nominalField F (x_nom τ) (u τ)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hx_nom.2.2.1.mono_set (Icc_subset_Icc_right hrT.2))
    have hi_φ : IntervalIntegrable (fun s ↦ L_F * φ s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((continuousOn_const.mul hφ_cont).integrableOn_Icc.mono_set (Icc_subset_Icc_right hr.2))
    have hdiff_eq : x_pert r - x_nom r = (x_init_pert - x_init_nom) +
        ∫ s in (0 : ℝ)..r, (F (x_pert s) (u s) (w s) - nominalField F (x_nom s) (u s)) := by
      rw [hx_pert.2.2.2 r hrT, hx_nom.2.2.2 r hrT, intervalIntegral.integral_sub hi_p hi_n]; abel
    have hpt : ∀ᵐ s, s ∈ Ioc 0 r →
        ‖F (x_pert s) (u s) (w s) - nominalField F (x_nom s) (u s)‖ ≤ L_F * φ s + δ_w :=
      Eventually.of_forall fun s hs ↦ hlip s ⟨hs.1.le, hs.2.trans hrT.2⟩
    calc φ r
      _ ≤ ‖x_init_pert - x_init_nom‖ +
            ‖∫ s in (0 : ℝ)..r, (F (x_pert s) (u s) (w s) - nominalField F (x_nom s) (u s))‖ := by
          change ‖x_pert r - x_nom r‖ ≤ _; rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ ‖x_init_pert - x_init_nom‖ + ∫ s in (0 : ℝ)..r, (L_F * φ s + δ_w) := by
          gcongr; exact intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt
            (hi_φ.add intervalIntegrable_const)
      _ = ‖x_init_pert - x_init_nom‖ + r * δ_w + ∫ s in (0 : ℝ)..r, L_F * φ s := by
          rw [intervalIntegral.integral_add hi_φ intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ (‖x_init_pert - x_init_nom‖ + t * δ_w) + ∫ s in (0 : ℝ)..r, L_F * φ s := by
          nlinarith [hr.2]
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hφ_cont
    (continuousOn_const.integrableOn_Icc) (Eventually.of_forall fun _ ↦ hL_F) hle t ⟨ht.1, le_rfl⟩
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t L_F] using hgr

/-- **Bootstrap tube containment under local Lipschitz on `X` with initial error `e_max`**:
if `X` and `Ω` are closed with nonempty frontiers, `x_nom` stays in `boundaryTightened X R_X` with
strict margin `(e_max + T * δ_w) * exp (L_F * T) < R_X`, and `x_nom T ∈ boundaryTightened Ω R_Ω`
with `(e_max + T * δ_w) * exp (L_F * T) ≤ R_Ω`, every perturbed trajectory from
`closedBall x₀ e_max` stays in `X` on `[0, T]` inside the tube and reaches `Ω` at `T`. -/
theorem robust_tube_containment_of_initial_error
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
        {W : Set (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T L_F δ_w e_max R_X R_Ω : ℝ} {x₀ x_init : EuclideanSpace ℝ (Fin n)}
        {x_nom x_pert : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hX_closed : IsClosed X) (hX_fr : (frontier X).Nonempty)
    (hΩ_closed : IsClosed Ω) (hΩ_fr : (frontier Ω).Nonempty)
    (hL_F : 0 ≤ L_F) (hδ_w : 0 ≤ δ_w) (he_max : 0 ≤ e_max)
    (hlip : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u' ∈ U, ∀ w' ∈ W,
      ‖F x₁ u' w' - nominalField F x₂ u'‖ ≤ L_F * ‖x₁ - x₂‖ + δ_w)
    (hR_X : (e_max + T * δ_w) * Real.exp (L_F * T) < R_X)
    (hR_Ω : (e_max + T * δ_w) * Real.exp (L_F * T) ≤ R_Ω)
    (hinit : ‖x_init - x₀‖ ≤ e_max) (hx_nom : IsNominalTrajectoryOn (nominalField F) T x₀ x_nom u)
    (hnom_X : ∀ t ∈ Icc 0 T, x_nom t ∈ boundaryTightened X R_X) (hu_U : ∀ t ∈ Icc 0 T, u t ∈ U)
    (hnom_Ω : x_nom T ∈ boundaryTightened Ω R_Ω) (hw_W : ∀ t ∈ Icc 0 T, w t ∈ W)
    (hx_pert : IsPerturbedTrajectoryOn F T x_init x_pert u w) :
    (∀ t ∈ Icc 0 T,
      x_pert t ∈ X ∧ ‖x_pert t - x_nom t‖ ≤ (e_max + T * δ_w) * Real.exp (L_F * T)) ∧
      x_pert T ∈ Ω := by
  have hT : 0 ≤ T := hx_nom.1
  have htube_nonneg : 0 ≤ (e_max + T * δ_w) * Real.exp (L_F * T) := by positivity
  have hR_X_pos : 0 < R_X := htube_nonneg.trans_lt hR_X
  have hx_init_X : x_init ∈ X := by
    have hx₀_bt : x₀ ∈ boundaryTightened X R_X := by
      have h0 := hnom_X 0 ⟨le_rfl, hT⟩
      rwa [hx_nom.apply_zero] at h0
    have hexp1 : 1 ≤ Real.exp (L_F * T) := Real.one_le_exp (by positivity)
    have he_le_RX : e_max ≤ R_X := by
      have h1 : e_max ≤ e_max + T * δ_w := by nlinarith
      have h2 : e_max + T * δ_w ≤ (e_max + T * δ_w) * Real.exp (L_F * T) :=
        le_mul_of_one_le_right (by positivity) hexp1
      linarith
    exact (mem_boundaryTightened_iff_closedBall_subset hX_closed hX_fr hR_X_pos).mp hx₀_bt
      (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hinit.trans he_le_RX))
  have hstay_X : ∀ t ∈ Icc 0 T, x_pert t ∈ X := by
    intro t₁ ht₁; by_contra hnot_X
    let E : Set ℝ := {s ∈ Icc 0 T | x_pert s ∉ interior X}
    let tstar := sInf E
    have hE_ne : E.Nonempty := ⟨t₁, ht₁, fun hint ↦ hnot_X (interior_subset hint)⟩
    have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hE_closed : IsClosed E :=
      hx_pert.2.1.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl
    have htstar_mem : tstar ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have hbefore_X : ∀ s ∈ Icc 0 tstar, x_pert s ∈ X := by
      intro s hs; rcases hs.2.eq_or_lt with rfl | hslt
      · rcases htstar_mem.1.1.eq_or_lt with h0 | htstar_pos
        · rw [← h0, hx_pert.apply_zero]; exact hx_init_X
        · have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
            rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
          have hmem_before : ∀ u ∈ Ico 0 tstar, x_pert u ∈ X := fun u hu ↦ by_contra fun hu_not ↦
            not_le_of_gt hu.2 (csInf_le hE_bdd ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩,
              fun hint ↦ hu_not (interior_subset hint)⟩)
          exact hX_closed.mem_of_tendsto
            ((hx_pert.2.1 tstar htstar_mem.1).mono fun u (hu : u ∈ Ico 0 tstar) ↦
              ⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩)
            (eventually_nhdsWithin_of_forall hmem_before)
      · by_contra hs_not
        exact not_le_of_gt hslt (csInf_le hE_bdd
          ⟨⟨hs.1, hslt.le.trans htstar_mem.1.2⟩, fun hint ↦ hs_not (interior_subset hint)⟩)
    have hgr := norm_perturbed_sub_nominal_le hL_F hδ_w
      (hx_pert.restrict htstar_mem.1.1 htstar_mem.1.2)
      (hx_nom.restrict htstar_mem.1.1 htstar_mem.1.2)
      (fun τ hτ ↦ hlip (x_pert τ) (hbefore_X τ hτ) (x_nom τ)
        (hnom_X τ ⟨hτ.1, hτ.2.trans htstar_mem.1.2⟩).1
        (u τ) (hu_U τ ⟨hτ.1, hτ.2.trans htstar_mem.1.2⟩)
        (w τ) (hw_W τ ⟨hτ.1, hτ.2.trans htstar_mem.1.2⟩))
      tstar ⟨htstar_mem.1.1, le_rfl⟩
    have hlt_RX : ‖x_pert tstar - x_nom tstar‖ < R_X := by
      have hexp_mono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htstar_mem.1.2 hL_F)
      calc ‖x_pert tstar - x_nom tstar‖
        _ ≤ (‖x_init - x₀‖ + tstar * δ_w) * Real.exp (L_F * tstar) := hgr
        _ ≤ (e_max + T * δ_w) * Real.exp (L_F * T) :=
            mul_le_mul (by nlinarith [htstar_mem.1.2]) hexp_mono (Real.exp_nonneg _) (by positivity)
        _ < R_X := hR_X
    exact htstar_mem.2 (ball_subset_interior_of_mem_boundaryTightened hX_closed hX_fr hR_X_pos
      (hnom_X tstar htstar_mem.1) (mem_ball.mpr (by rwa [dist_eq_norm])))
  have htube : ∀ t ∈ Icc 0 T,
      ‖x_pert t - x_nom t‖ ≤ (e_max + T * δ_w) * Real.exp (L_F * T) := by
    intro t ht
    have hgr := norm_perturbed_sub_nominal_le hL_F hδ_w hx_pert hx_nom
      (fun τ hτ ↦ hlip (x_pert τ) (hstay_X τ hτ) (x_nom τ) (hnom_X τ hτ).1
        (u τ) (hu_U τ hτ) (w τ) (hw_W τ hτ)) t ht
    calc ‖x_pert t - x_nom t‖
      _ ≤ (‖x_init - x₀‖ + t * δ_w) * Real.exp (L_F * t) := hgr
      _ ≤ (e_max + T * δ_w) * Real.exp (L_F * T) :=
          mul_le_mul (by nlinarith [ht.2])
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL_F))
            (Real.exp_nonneg _) (by positivity)
  have hterm_Ω : x_pert T ∈ Ω := by
    have hdiff : x_pert T = x_nom T + (x_pert T - x_nom T) := by abel
    rw [hdiff]
    exact add_mem_of_mem_boundaryTightened hΩ_closed hΩ_fr (htube_nonneg.trans hR_Ω) hnom_Ω
      ((htube T ⟨hT, le_rfl⟩).trans hR_Ω)
  exact ⟨fun t ht ↦ ⟨hstay_X t ht, htube t ht⟩, hterm_Ω⟩

/-- **Repaired Theorem 2 under local `IsPerturbedLipschitzOn` on `X`**: for strict state margin
`gronwallTubeRadius L_F T (β w_bar) < R_X` and `gronwallTubeRadius L_F T (β w_bar) ≤ R_Ω`,
`feasibleRegion (nominalField F) (boundaryTightened X R_X) U (boundaryTightened Ω R_Ω) T` is
contained in `robustFeasibleRegion F X U W Ω T`. -/
theorem tightened_feasibleRegion_subset_robust_of_isPerturbedLipschitzOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
        → EuclideanSpace ℝ (Fin n)} {X : Set (EuclideanSpace ℝ (Fin n))}
        {U : Set (EuclideanSpace ℝ (Fin m))} {W : Set (EuclideanSpace ℝ (Fin n))}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {L_F T w_bar R_X R_Ω : ℝ} {β : ℝ → ℝ}
    (hX_closed : IsClosed X) (hX_fr : (frontier X).Nonempty)
    (hΩ_closed : IsClosed Ω) (hΩ_fr : (frontier Ω).Nonempty)
    (hw_bar : 0 ≤ w_bar) (hW : W ⊆ disturbanceBox w_bar)
    (hLip : IsPerturbedLipschitzOn F X U W L_F β)
    (hR_X : gronwallTubeRadius L_F T (β w_bar) < R_X)
    (hR_Ω : gronwallTubeRadius L_F T (β w_bar) ≤ R_Ω) :
    feasibleRegion (nominalField F) (boundaryTightened X R_X) U (boundaryTightened Ω R_Ω) T ⊆
      robustFeasibleRegion F X U W Ω T := by
  intro x₀ hx
  rcases mem_feasibleRegion_iff.mp hx with ⟨hx₀_bt, ⟨x_nom, u⟩, hx_nom, hXU, hxT_bt⟩
  have hβ_nonneg : 0 ≤ β w_bar := hLip.2.1.nonneg hw_bar
  have hlip_δ : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u' ∈ U, ∀ w' ∈ W,
      ‖F x₁ u' w' - nominalField F x₂ u'‖ ≤ L_F * ‖x₁ - x₂‖ + β w_bar := by
    intro x₁ hx₁ x₂ hx₂ u' hu' w' hw'
    have h1 : ‖F x₁ u' w' - nominalField F x₂ u'‖ ≤ L_F * ‖x₁ - x₂‖ + β ‖WithLp.ofLp w'‖ := by
      simpa only [nominalField_apply] using hLip.2.2 x₁ hx₁ x₂ hx₂ u' hu' w' hw'
    have h2 : β ‖WithLp.ofLp w'‖ ≤ β w_bar := hLip.2.1.monotoneOn (norm_nonneg _) hw_bar
      (norm_ofLp_le_of_mem_disturbanceBox hw_bar (hW hw'))
    linarith
  refine mem_robustFeasibleRegion_iff.mpr
    ⟨hx₀_bt.1, u, fun t ht ↦ (hXU t ht).2,
      ⟨x_nom, hx_nom, fun t ht ↦ (hXU t ht).1.1, hxT_bt.1⟩, fun x_pert w hw_W hx_pert ↦ ?_⟩
  have hcont := robust_tube_containment_of_initial_error hX_closed hX_fr hΩ_closed hΩ_fr
    hLip.1 hβ_nonneg le_rfl hlip_δ (by simpa only [gronwallTubeRadius_apply, zero_add] using hR_X)
    (by simpa only [gronwallTubeRadius_apply, zero_add] using hR_Ω) (by simp) hx_nom
    (fun t ht ↦ (hXU t ht).1) (fun t ht ↦ (hXU t ht).2) hxT_bt hw_W hx_pert
  exact ⟨fun t ht ↦ (hcont.1 t ht).1, hcont.2⟩

/-- **Repaired Theorem 2 under global Lipschitz-disturbance bound**: when the bound holds on all
of `EuclideanSpace ℝ (Fin n)`, tightening `X` and `Ω` by `gronwallTubeRadius L_F T δ_w` suffices. -/
theorem tightened_feasibleRegion_subset_robust_global
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
        {W : Set (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))} {L_F T δ_w : ℝ}
    (hX_closed : IsClosed X) (hX_fr : (frontier X).Nonempty)
    (hΩ_closed : IsClosed Ω) (hΩ_fr : (frontier Ω).Nonempty) (hL_F : 0 ≤ L_F) (hδ_w : 0 ≤ δ_w)
    (hlip : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin n)), ∀ u' ∈ U, ∀ w' ∈ W,
      ‖F x₁ u' w' - nominalField F x₂ u'‖ ≤ L_F * ‖x₁ - x₂‖ + δ_w) :
    let R := gronwallTubeRadius L_F T δ_w
    feasibleRegion (nominalField F) (boundaryTightened X R) U (boundaryTightened Ω R) T ⊆
      robustFeasibleRegion F X U W Ω T := by
  dsimp only
  intro x₀ hx
  rcases mem_feasibleRegion_iff.mp hx with ⟨hx₀_bt, ⟨x_nom, u⟩, hx_nom, hXU, hxT_bt⟩
  have hT : 0 ≤ T := hx_nom.1
  have hR_nonneg : 0 ≤ gronwallTubeRadius L_F T δ_w := gronwallTubeRadius_nonneg hT hδ_w
  refine mem_robustFeasibleRegion_iff.mpr
    ⟨hx₀_bt.1, u, fun t ht ↦ (hXU t ht).2,
      ⟨x_nom, hx_nom, fun t ht ↦ (hXU t ht).1.1, hxT_bt.1⟩, fun x_pert w hw_W hx_pert ↦ ?_⟩
  have htube : ∀ t ∈ Icc 0 T, ‖x_pert t - x_nom t‖ ≤ gronwallTubeRadius L_F T δ_w := by
    intro t ht
    have hgr := norm_perturbed_sub_nominal_le hL_F hδ_w hx_pert hx_nom
      (fun τ hτ ↦ hlip (x_pert τ) (x_nom τ) (u τ) (hXU τ hτ).2 (w τ) (hw_W τ hτ)) t ht
    rw [sub_self, norm_zero, zero_add] at hgr
    calc ‖x_pert t - x_nom t‖
      _ ≤ (t * δ_w) * Real.exp (L_F * t) := hgr
      _ ≤ gronwallTubeRadius L_F T δ_w := by
          rw [gronwallTubeRadius_apply]
          exact mul_le_mul (by nlinarith [ht.2])
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL_F))
            (Real.exp_nonneg _) (by positivity)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hsplit : x_pert t = x_nom t + (x_pert t - x_nom t) := by abel
    rw [hsplit]
    exact add_mem_of_mem_boundaryTightened hX_closed hX_fr hR_nonneg (hXU t ht).1 (htube t ht)
  · have hsplit : x_pert T = x_nom T + (x_pert T - x_nom T) := by abel
    rw [hsplit]
    exact add_mem_of_mem_boundaryTightened hΩ_closed hΩ_fr hR_nonneg hxT_bt (htube T ⟨hT, le_rfl⟩)

/-- **Standing-hypothesis-complete counterexample to unscaled `w_bar` boundary tightening of
`feasibleRegion` at `T = 2`**: on `EuclideanSpace ℝ (Fin 1)` with `F x u w = u + w`,
`X = [-2, 2]`, `U = [-1/4, 1/4]`, `w_bar = 1/2`, `W = closedBall 0 (1/2)`,
`Ψ x u = ‖x‖ ^ 2 + ‖u‖ ^ 2`, `Φ x = 3 * ‖x‖ ^ 2`, `κ x = -(1/3) • x`, and
`Ω = closedBall 0 (3/4)`, the state-input-disturbance regularity, quadratic stage and continuous
terminal cost bounds, nominal RCI of `Ω`, and `closedBall 0 (1/2) ⊂ Ω` all hold, and
`feasibleRegion (nominalField F) X U Ω 2 = closedBall 0 (5/4)`, yet
`x₀ = EuclideanSpace.single 0 (3/4)` belongs to
`boundaryTightened (feasibleRegion (nominalField F) X U Ω 2) (1/2)` and not to
`robustFeasibleRegion F X U W Ω 2`. -/
theorem not_theorem2_boundaryTightened_under_assumptions_1_2_3 :
    let aX : Fin 1 → ℝ := fun _ ↦ -2
    let bX : Fin 1 → ℝ := fun _ ↦ 2
    let aU : Fin 1 → ℝ := fun _ ↦ -(1 / 4)
    let bU : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aX bX
    let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aU bU
    let w_bar : ℝ := 1 / 2
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
        → EuclideanSpace ℝ (Fin 1) := fun _ u w ↦ u + w
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
    let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 * ‖x‖ ^ 2
    let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -(1 / 3 : ℝ) • x
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (3 / 4)
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 4)
    IsHypercubeStateSet aX bX X ∧ IsInputConstraintSet U ∧ W = disturbanceBox w_bar ∧
      IsPerturbedLipschitzOn F X U W 0 id ∧
      IsStageCostOn Ψ X U (fun r ↦ r ^ 2) 0 4 ∧
      IsContinuousTerminalCostOn (nominalField F) Ψ Φ Ω
        (fun r ↦ 3 * r ^ 2) (fun r ↦ 3 * r ^ 2) κ (9 / 2) ∧
      IsRobustControlInvariant F X U {0} Ω ∧
      Metric.closedBall 0 w_bar ⊂ Ω ∧
      feasibleRegion (nominalField F) X U Ω 2 = Metric.closedBall 0 (5 / 4) ∧
      x₀ ∈ boundaryTightened (feasibleRegion (nominalField F) X U Ω 2) w_bar ∧
      x₀ ∉ robustFeasibleRegion F X U W Ω 2 := by
  dsimp only
  let aX : Fin 1 → ℝ := fun _ ↦ -2
  let bX : Fin 1 → ℝ := fun _ ↦ 2
  let aU : Fin 1 → ℝ := fun _ ↦ -(1 / 4)
  let bU : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aX bX
  let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube aU bU
  let w_bar : ℝ := 1 / 2
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
      → EuclideanSpace ℝ (Fin 1) := fun _ u w ↦ u + w
  let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
  let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 3 * ‖x‖ ^ 2
  let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -(1 / 3 : ℝ) • x
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (3 / 4)
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 4)
  have hX : IsHypercubeStateSet aX bX X :=
    isHypercubeStateSet_iff.mpr ⟨rfl, fun _ ↦ ⟨by norm_num [aX], by norm_num [bX]⟩⟩
  have hU : IsInputConstraintSet U :=
    isInputConstraintSet_stateHypercube fun _ ↦ ⟨by norm_num [aU], by norm_num [bU]⟩
  have hW : W = disturbanceBox w_bar := closedBall_zero_eq_disturbanceBox_fin_one w_bar
  have hLip : IsPerturbedLipschitzOn F X U W 0 id :=
    isPerturbedLipschitzOn_finOne_add_rt X U W
  have hX_eq : X = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
    stateHypercube_symm_eq_closedBall_fin_one 2
  have hU_eq : U = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4) :=
    stateHypercube_symm_eq_closedBall_fin_one (1 / 4)
  have hsq : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) := ODE.isClassKInf_pow two_ne_zero
  have hStage : IsStageCostOn Ψ X U (fun r ↦ r ^ 2) 0 4 := by
    refine isStageCostOn_iff.mpr ⟨by simp [Ψ], hsq, by positivity,
      fun x _ u _ ↦ by dsimp only [Ψ]; nlinarith [sq_nonneg ‖u‖],
      fun x₁ hx₁ x₂ hx₂ u _ ↦ ?_⟩
    rw [hX_eq, mem_closedBall_zero_iff] at hx₁ hx₂
    have hsum : ‖x₁‖ + ‖x₂‖ ≤ 4 := by linarith
    have hdiff : |‖x₁‖ - ‖x₂‖| ≤ ‖x₁ - x₂‖ := abs_norm_sub_norm_le x₁ x₂
    calc |Ψ x₁ u - Ψ x₂ u|
      _ = |‖x₁‖ ^ 2 - ‖x₂‖ ^ 2| := by dsimp only [Ψ]; ring_nf
      _ = |(‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖)| := by ring_nf
      _ = (‖x₁‖ + ‖x₂‖) * |‖x₁‖ - ‖x₂‖| := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 4 * ‖x₁ - x₂‖ := mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
  have h3sq : ODE.IsClassKInf (fun r : ℝ ↦ 3 * r ^ 2) := by
    refine ODE.isClassKInf_iff.mpr ⟨⟨by fun_prop, by norm_num, fun a ha b hb hab ↦ ?_⟩, ?_⟩
    · have hlt : a ^ 2 < b ^ 2 := hsq.1.2.2 ha hb hab
      linarith
    · exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) hsq.2
  have hnorm_fderiv (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hΦ_fderiv (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt Φ ((3 : ℝ) • (2 • innerSL ℝ x)) x :=
    (hnorm_fderiv x).const_mul (3 : ℝ)
  have hκ_cont : Continuous κ := by dsimp only [κ]; fun_prop
  have hκ_zero : κ 0 = 0 := by simp [κ]
  have hTerm : IsContinuousTerminalCostOn (nominalField F) Ψ Φ Ω
      (fun r ↦ 3 * r ^ 2) (fun r ↦ 3 * r ^ 2) κ (9 / 2) := by
    refine ⟨h3sq, h3sq, hκ_cont, hκ_zero, by positivity,
      fun x _ ↦ (hΦ_fderiv x).differentiableAt, fun x _ ↦ ⟨le_rfl, le_rfl⟩,
      fun x₁ hx₁ x₂ hx₂ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [mem_closedBall_zero_iff] at hx₁ hx₂
      have hsum : ‖x₁‖ + ‖x₂‖ ≤ 3 / 2 := by linarith
      have hdiff : |‖x₁‖ - ‖x₂‖| ≤ ‖x₁ - x₂‖ := abs_norm_sub_norm_le x₁ x₂
      calc |Φ x₁ - Φ x₂|
        _ = |3 * (‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖)| := by dsimp only [Φ]; ring_nf
        _ = 3 * (‖x₁‖ + ‖x₂‖) * |‖x₁‖ - ‖x₂‖| := by rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (9 / 2) * ‖x₁ - x₂‖ := mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)
    · rw [(hΦ_fderiv x).fderiv]
      have hnom : nominalField F x (κ x) = -(1 / 3 : ℝ) • x := by
        simp [nominalField_apply, F, κ]
      rw [hnom]
      have hval : ((3 : ℝ) • (2 • innerSL ℝ x)) (-(1 / 3 : ℝ) • x) = -2 * ‖x‖ ^ 2 := by
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right,
          real_inner_self_eq_norm_sq, smul_eq_mul]
        rw [nsmul_eq_mul, Nat.cast_ofNat]
        ring
      have hΨval : Ψ x (κ x) = (10 / 9 : ℝ) * ‖x‖ ^ 2 := by
        simp only [Ψ, κ, norm_smul, Real.norm_eq_abs]
        norm_num
        ring
      rw [hval, hΨval]
      nlinarith [sq_nonneg ‖x‖]
  have hΩ_sub_X : Ω ⊆ X := by
    intro x hx
    rw [hX_eq, mem_closedBall_zero_iff]
    rw [mem_closedBall_zero_iff] at hx
    linarith
  have hΩ_nom : IsRobustControlInvariant F X U {0} Ω := by
    refine ⟨hΩ_sub_X, κ, hκ_cont, fun x hx ↦ ?_,
      fun xinit _ T hT w₀ hw₀ ↦ ⟨fun t ↦ Real.exp (-t / 3) • xinit, ?_⟩,
      fun xinit hxinit T x w hw hx t₁ ht₁ ↦ ?_⟩
    · rw [hU_eq, mem_closedBall_zero_iff]
      rw [mem_closedBall_zero_iff] at hx
      simp only [κ, norm_smul, Real.norm_eq_abs]
      norm_num
      linarith
    · have hw₀_eq : w₀ = 0 := mem_singleton_iff.mp hw₀
      refine isPerturbedTrajectoryOn_of_hasDerivWithinAt hT (by simp)
        (by dsimp only [F, κ]; fun_prop) fun t _ ↦ ?_
      have hd1 : HasDerivAt (fun s : ℝ ↦ -s / 3) (-(1 / 3 : ℝ)) t := by
        simpa [neg_div] using ((hasDerivAt_id t).neg).div_const (3 : ℝ)
      have hd2 := hd1.exp.smul_const xinit
      have hvel : (Real.exp (-t / 3) * (-(1 / 3 : ℝ))) • xinit =
          F (Real.exp (-t / 3) • xinit) (κ (Real.exp (-t / 3) • xinit)) w₀ := by
        simp only [F, κ, hw₀_eq, add_zero, smul_smul, mul_comm]
      exact (hvel ▸ hd2).hasDerivWithinAt
    · have hxinit_sq : ‖xinit‖ ^ 2 ≤ 9 / 16 := by
        rw [mem_closedBall_zero_iff] at hxinit; nlinarith [norm_nonneg xinit]
      have hsq_le : ‖x t₁‖ ^ 2 ≤ 9 / 16 :=
        sublevel_invariance_of_collar_fderiv (V := fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2)
          hx.1 (by positivity : (0 : ℝ) < 9 / 16) (contDiff_norm_sq ℝ) hx.2.1 hx.2.2.1 hx.2.2.2
          hxinit_sq (fun t ht _ _ ↦ by
            have hwt : w t = 0 := mem_singleton_iff.mp (hw t ht)
            rw [(hnorm_fderiv (x t)).fderiv]
            have hft : F (x t) (κ (x t)) (w t) = -(1 / 3 : ℝ) • x t := by
              simp [F, κ, hwt]
            rw [hft]
            simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right,
              real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
            nlinarith [sq_nonneg ‖x t‖]) t₁ ht₁
      rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg (x t₁)]
  have hssub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) w_bar ⊂ Ω := by
    refine ⟨closedBall_subset_closedBall (by norm_num [w_bar]), fun hsub ↦ ?_⟩
    have hp := hsub (show EuclideanSpace.single 0 (3 / 4) ∈ Ω by
      rw [mem_closedBall_zero_iff, norm_single_euclid_rt]; norm_num)
    rw [mem_closedBall_zero_iff, norm_single_euclid_rt] at hp; norm_num [w_bar] at hp
  have hfeas_eq : feasibleRegion (nominalField F) X U Ω 2 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4) := by
    ext z; constructor
    · intro hz
      rcases mem_feasibleRegion_iff.mp hz with ⟨_, ⟨x, u⟩, hx, hXU, hx2⟩
      rw [mem_closedBall_zero_iff]
      have hx2_eq : x 2 = z + ∫ τ in (0 : ℝ)..2, u τ := by
        have h := hx.2.2.2 2 ⟨by norm_num, le_rfl⟩
        simpa only [nominalField_apply, F, add_zero] using h
      have hu_norm : ‖∫ τ in (0 : ℝ)..2, u τ‖ ≤ 1 / 2 := by
        have hpt : ∀ τ ∈ uIoc (0 : ℝ) 2, ‖u τ‖ ≤ (1 / 4 : ℝ) := fun τ hτ ↦ by
          rw [uIoc_of_le (by norm_num)] at hτ
          have huτ := (hXU τ (Ioc_subset_Icc_self hτ)).2
          rwa [hU_eq, mem_closedBall_zero_iff] at huτ
        calc ‖∫ τ in (0 : ℝ)..2, u τ‖
          _ ≤ (1 / 4 : ℝ) * |2 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          _ = 1 / 2 := by norm_num
      have hx2_norm : ‖x 2‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp hx2
      calc ‖z‖ = ‖x 2 - ∫ τ in (0 : ℝ)..2, u τ‖ := by rw [hx2_eq, add_sub_cancel_right]
        _ ≤ ‖x 2‖ + ‖∫ τ in (0 : ℝ)..2, u τ‖ := norm_sub_le _ _
        _ ≤ 5 / 4 := by linarith
    · intro hz; rw [mem_closedBall_zero_iff] at hz
      have hzX : z ∈ X := by rw [hX_eq, mem_closedBall_zero_iff]; linarith
      let u₀ : EuclideanSpace ℝ (Fin 1) := (-1 / 5 : ℝ) • z
      have hu₀_U : u₀ ∈ U := by
        rw [hU_eq, mem_closedBall_zero_iff]; dsimp only [u₀]
        rw [norm_smul, Real.norm_eq_abs]; norm_num; linarith
      let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 - (1 / 5 : ℝ) * t) • z
      have hx_traj : IsNominalTrajectoryOn (nominalField F) 2 z x (fun _ ↦ u₀) := by
        refine isNominalTrajectoryOn_of_hasDerivWithinAt (by positivity) (by simp [x])
          continuousOn_const fun t _ ↦ ?_
        have hd_sc : HasDerivAt (fun s : ℝ ↦ 1 - (1 / 5 : ℝ) * s) (-1 / 5 : ℝ) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (1 / 5 : ℝ))).congr_deriv
            (by ring)
        simpa only [nominalField_apply, F, add_zero, u₀, neg_div] using
          (hd_sc.smul_const z).hasDerivWithinAt
      refine mem_feasibleRegion_iff.mpr
        ⟨hzX, ⟨x, fun _ ↦ u₀⟩, hx_traj, fun t ht ↦ ⟨?_, hu₀_U⟩, ?_⟩
      · dsimp only
        rw [hX_eq, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
        have hcoef : |1 - (1 / 5 : ℝ) * t| ≤ 1 :=
          abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        nlinarith [norm_nonneg z]
      · dsimp only
        rw [mem_closedBall_zero_iff, show x 2 = (3 / 5 : ℝ) • z by simp [x]; module,
          norm_smul, Real.norm_eq_abs]; norm_num; linarith
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by rw [norm_single_euclid_rt]; norm_num
  have hx₀_eq : x₀ = (3 / 4 : ℝ) • e := by ext i; fin_cases i; simp [x₀, e]
  have hx₀_bt : x₀ ∈ boundaryTightened (feasibleRegion (nominalField F) X U Ω 2) w_bar := by
    rw [hfeas_eq]
    have hfr_ne : (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (5 / 4))).Nonempty :=
      frontier_nonempty_of_nonempty_isBounded le_rfl ⟨0, mem_closedBall_self (by positivity)⟩
        isBounded_closedBall
    rw [mem_boundaryTightened_iff_closedBall_subset isClosed_closedBall hfr_ne (by positivity)]
    intro y hy; rw [mem_closedBall_zero_iff]
    have hyx : ‖y - x₀‖ ≤ 1 / 2 := by simpa [dist_eq_norm, w_bar] using mem_closedBall.mp hy
    have hx₀n : ‖x₀‖ = 3 / 4 := by rw [norm_single_euclid_rt]; norm_num
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 5 / 4 := by linarith
  have hx₀_not_rob : x₀ ∉ robustFeasibleRegion F X U W Ω 2 := by
    intro hmem
    rcases mem_robustFeasibleRegion_iff.mp hmem with ⟨_, u, huU, ⟨x_nom, hx_nom, _, _⟩, hrob⟩
    let w : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 2 : ℝ) • e
    have hw_W : ∀ t ∈ Icc (0 : ℝ) 2, w t ∈ W := fun _ _ ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, he_norm]; norm_num [w_bar]
    let x_pert : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ x_nom t + (t / 2 : ℝ) • e
    have hu_int : IntegrableOn u (Icc 0 2) := by
      simpa only [nominalField_apply, F, add_zero] using hx_nom.2.2.1
    have hx_pert_traj : IsPerturbedTrajectoryOn F 2 x₀ x_pert u w := by
      refine isPerturbedTrajectoryOn_iff.mpr ⟨by positivity,
        hx_nom.2.1.add ((continuous_id.div_const 2).smul continuous_const).continuousOn,
        hu_int.add continuousOn_const.integrableOn_Icc, fun t ht ↦ ?_⟩
      have hi_u := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hu_int.mono_set (Icc_subset_Icc_right ht.2))
      have hint_w : (∫ τ in (0 : ℝ)..t, w τ) = (t / 2 : ℝ) • e := by simp [w]; module
      dsimp only [x_pert, F]
      rw [intervalIntegral.integral_add hi_u intervalIntegrable_const, hint_w, ← add_assoc]
      congr 1
      simpa only [nominalField_apply, F, add_zero] using hx_nom.2.2.2 t ht
    have hx2_Ω : x_pert 2 ∈ Ω := (hrob x_pert w hw_W hx_pert_traj).2
    let hproj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hcomm : (∫ τ in (0 : ℝ)..2, u τ) 0 = ∫ τ in (0 : ℝ)..2, u τ 0 := by
      simpa only [hproj, EuclideanSpace.proj, PiLp.proj_apply] using
        (hproj.intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mpr hu_int)).symm
    have hxnom2 : x_nom 2 = x₀ + ∫ τ in (0 : ℝ)..2, u τ := by
      simpa only [nominalField_apply, F, add_zero] using hx_nom.2.2.2 2 ⟨by positivity, le_rfl⟩
    have hx2_coord : x_pert 2 0 = 7 / 4 + ∫ τ in (0 : ℝ)..2, u τ 0 := by
      have he0 : e 0 = 1 := by simp [e]
      simp only [x_pert, hxnom2, hx₀_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcomm, he0]
      ring
    have hu0_int : IntervalIntegrable (fun τ ↦ u τ 0) volume 0 2 := by
      have hu0_on : IntegrableOn (fun τ ↦ hproj (u τ)) (Icc 0 2) := hproj.integrable_comp hu_int
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mpr hu0_on
    have hint_ge : (-(1 / 2) : ℝ) ≤ ∫ τ in (0 : ℝ)..2, u τ 0 := by
      rw [show (-(1 / 2) : ℝ) = ∫ _ in (0 : ℝ)..2, (-(1 / 4) : ℝ) by norm_num]
      exact intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const hu0_int
        fun τ hτ ↦ (huU τ hτ 0).1
    have hx2_ge : (5 / 4 : ℝ) ≤ x_pert 2 0 := by linarith
    linarith [(abs_le.mp (closedBall_zero_subset_disturbanceBox (3 / 4) hx2_Ω 0)).2]
  exact ⟨hX, hU, hW, hLip, hStage, hTerm, hΩ_nom, hssub, hfeas_eq, hx₀_bt, hx₀_not_rob⟩

/-- Concrete non-vacuity witness showing that all hypotheses of
`tightened_feasibleRegion_subset_robust_of_isPerturbedLipschitzOn` are jointly satisfiable on a
non-degenerate 1D system (`X = [-2, 2]`, `U = [-1, 1]`, `w_bar = 1/10`, `W = closedBall 0 (1/10)`,
`F x u w = u + w`, `L_F = 0`, `β = id`, `Ω = [-1, 1]`, `T = 1`, `R_X = 1/2`, `R_Ω = 1/2`) and
that `0` lies in the tightened feasible region (hence in `robustFeasibleRegion`). -/
theorem exists_tightened_feasibleRegion_subset_robust_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
        → EuclideanSpace ℝ (Fin 1))
      (X U W Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (L_F T w_bar R_X R_Ω : ℝ) (β : ℝ → ℝ),
      IsClosed X ∧ (frontier X).Nonempty ∧
      IsClosed Ω ∧ (frontier Ω).Nonempty ∧
      0 < T ∧ 0 < w_bar ∧ IsInputConstraintSet U ∧ W = disturbanceBox w_bar ∧
      IsPerturbedLipschitzOn F X U W L_F β ∧
      gronwallTubeRadius L_F T (β w_bar) < R_X ∧
      gronwallTubeRadius L_F T (β w_bar) ≤ R_Ω ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈
        feasibleRegion (nominalField F) (boundaryTightened X R_X) U (boundaryTightened Ω R_Ω) T ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ robustFeasibleRegion F X U W Ω T := by
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
      → EuclideanSpace ℝ (Fin 1) := fun _ u w ↦ u + w
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)
  let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
  let w_bar : ℝ := 1 / 10
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
  have hX_eq : X = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 :=
    stateHypercube_symm_eq_closedBall_fin_one 2
  have hΩ_eq : Ω = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    stateHypercube_symm_eq_closedBall_fin_one 1
  have hX_closed : IsClosed X := hX_eq ▸ isClosed_closedBall
  have hX_fr : (frontier X).Nonempty := by
    rw [hX_eq]
    exact frontier_nonempty_of_nonempty_isBounded le_rfl ⟨0, mem_closedBall_self (by positivity)⟩
      isBounded_closedBall
  have hΩ_closed : IsClosed Ω := hΩ_eq ▸ isClosed_closedBall
  have hΩ_fr : (frontier Ω).Nonempty := by
    rw [hΩ_eq]
    exact frontier_nonempty_of_nonempty_isBounded le_rfl ⟨0, mem_closedBall_self zero_le_one⟩
      isBounded_closedBall
  have hU : IsInputConstraintSet U :=
    isInputConstraintSet_stateHypercube fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hW : W = disturbanceBox w_bar := closedBall_zero_eq_disturbanceBox_fin_one w_bar
  have hLip : IsPerturbedLipschitzOn F X U W 0 id :=
    isPerturbedLipschitzOn_finOne_add_rt X U W
  have hR_X : gronwallTubeRadius 0 1 (id w_bar) < (1 / 2 : ℝ) := by
    rw [gronwallTubeRadius_apply, id_eq]; norm_num [w_bar]
  have hR_Ω : gronwallTubeRadius 0 1 (id w_bar) ≤ (1 / 2 : ℝ) := hR_X.le
  have h0_btX : (0 : EuclideanSpace ℝ (Fin 1)) ∈ boundaryTightened X (1 / 2) := by
    rw [mem_boundaryTightened_iff_closedBall_subset hX_closed hX_fr (by positivity), hX_eq]
    exact closedBall_subset_closedBall (by norm_num)
  have h0_btΩ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ boundaryTightened Ω (1 / 2) := by
    rw [mem_boundaryTightened_iff_closedBall_subset hΩ_closed hΩ_fr (by positivity), hΩ_eq]
    exact closedBall_subset_closedBall (by norm_num)
  have h0_U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have h0_traj : IsNominalTrajectoryOn (nominalField F) 1 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine isNominalTrajectoryOn_of_hasDerivWithinAt zero_le_one rfl continuousOn_const
      fun t _ ↦ ?_
    simpa only [nominalField_apply, F, add_zero] using
      hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : EuclideanSpace ℝ (Fin 1))
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      feasibleRegion (nominalField F) (boundaryTightened X (1 / 2)) U
        (boundaryTightened Ω (1 / 2)) 1 :=
    mem_feasibleRegion_iff.mpr
      ⟨h0_btX, ⟨fun _ ↦ 0, fun _ ↦ 0⟩, h0_traj, fun _ _ ↦ ⟨h0_btX, h0_U⟩, h0_btΩ⟩
  have h0_rob : (0 : EuclideanSpace ℝ (Fin 1)) ∈ robustFeasibleRegion F X U W Ω 1 :=
    tightened_feasibleRegion_subset_robust_of_isPerturbedLipschitzOn hX_closed hX_fr hΩ_closed
      hΩ_fr (by positivity) hW.subset hLip hR_X hR_Ω h0_feas
  exact ⟨F, X, U, W, Ω, 0, 1, w_bar, 1 / 2, 1 / 2, id,
    hX_closed, hX_fr, hΩ_closed, hΩ_fr, zero_lt_one, by positivity, hU, hW, hLip,
    hR_X, hR_Ω, h0_feas, h0_rob⟩

end RobustTubeFeasibility

end Papers.arxiv_2012_03428
