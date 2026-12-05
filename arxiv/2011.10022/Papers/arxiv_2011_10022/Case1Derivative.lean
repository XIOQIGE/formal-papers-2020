module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (2021 revision), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10022.PerturbedFlow

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Switch Point Algorithm Case 1: Objective Derivative, Initial Sensitivity, and Costate Comparison

Two-sided switch-point objective derivative (`\label{spa1}`, `\label{case1d}`), first-order
interior switch optimality, Banach-space initial-state Fréchet sensitivity (`∇_{x₀} C = p(0)`), and
control-affine Pontryagin vs. Case 1 costate comparison (`\label{notequal}`) for
`arXiv:2011.10022` (Section 2) under standard Lean axioms.

## Main declarations

* `hasDerivAt_cost_of_perturbSwitch_family`, `hasDerivAt_cost_perturbSwitch`,
  `switchedHamiltonian_eq_of_isLocalMin_perturbSwitch`.
* `eventually_isSwitchedIVPSol_switchedTrajectory_initialState`,
  `hasFDerivAt_cost_initialState_of_family`, `hasFDerivAt_cost_initialState`,
  `fderiv_cost_initialState`.
* `fderiv_feedbackField_controlAffine`, `comp_fderiv_feedbackField_controlAffine`,
  `case1Linearization_feedbackField_const_state`,
  `isCase1CostateSol_feedbackField_iff_isMayerCostateSol`,
  `switchingFunction_comp_fderiv_eq_zero_of_coord`,
  `isCase1CostateSol_feedbackField_iff_isMayerCostateSol_coord`,
  `switchedHamiltonian_feedbackField_sub_controlAffine`,
  `hasDerivAt_cost_perturbSwitch_controlAffine`.
* `witness_hasDerivAt_cost_perturbSwitch`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`), Section 2 (`\label{spa1}`,
  `\label{case1d}`, `\label{p-case1}`, `\label{notequal}`, `\label{z-def}`, `\label{z-bound}`,
  `\label{deltadot}`, `\label{gronwalldelta}`, `\label{deltabound}`, `\label{BC}`, `\label{deltaC}`,
  `\label{final}`, lines 702–959).
-/

public section

namespace Papers.arxiv_2011_10022

open Asymptotics Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Two-sided switch-point objective derivative and first-order optimality -/

section ObjectiveDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_sub_fderiv_le_sq {g : E → E} {x₀ y₀ : E} {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hd : ∀ χ ∈ Metric.closedBall x₀ ρ, DifferentiableAt ℝ g χ)
    (hlip : LipschitzOnWith (Real.toNNReal L) (fderiv ℝ g) (Metric.closedBall x₀ ρ))
    (hy : y₀ ∈ Metric.closedBall x₀ ρ) :
    ‖g y₀ - g x₀ - fderiv ℝ g x₀ (y₀ - x₀)‖ ≤ L * ‖y₀ - x₀‖ ^ 2 := by
  have hseg_ρ : segment ℝ x₀ y₀ ⊆ Metric.closedBall x₀ ρ :=
    (convex_closedBall x₀ ρ).segment_subset (Metric.mem_closedBall_self hρ.le) hy
  have hseg_d : segment ℝ x₀ y₀ ⊆ Metric.closedBall x₀ ‖y₀ - x₀‖ :=
    (convex_closedBall x₀ ‖y₀ - x₀‖).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm])
  refine ((convex_segment x₀ y₀).norm_image_sub_le_of_norm_fderiv_le'
    (C := L * ‖y₀ - x₀‖) (φ := fderiv ℝ g x₀) (fun χ hχ ↦ hd χ (hseg_ρ hχ)) (fun χ hχ ↦ ?_)
    (left_mem_segment ℝ x₀ y₀) (right_mem_segment ℝ x₀ y₀)).trans_eq (by ring)
  have h1 := hlip.dist_le_mul χ (hseg_ρ hχ) x₀ (Metric.mem_closedBall_self hρ.le)
  rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at h1
  have h2 := hseg_d hχ; rw [Metric.mem_closedBall, dist_eq_norm] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hL)

private lemma terminal_linear_approx [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    {p : ℝ → (E →L[ℝ] ℝ)} {y : ℝ → ℝ → E} (hs : IsSwitchSchedule T s)
    (hx : IsSwitchedIVPSol s f x₀ x) (hreg : HasStateRegularity s f x)
    (hp : IsCase1CostateSol s C f x p) (i : Fin k)
    (hy : ∀ᶠ Δ in 𝓝 0, IsSwitchedIVPSol (perturbSwitch s i Δ) f x₀ (y Δ)) :
    y 0 T = x T ∧ ∃ K_y C_δ : ℝ, 0 ≤ K_y ∧ 0 ≤ C_δ ∧ ∀ᶠ Δ in 𝓝 0,
      ‖y Δ T - x T‖ ≤ K_y * |Δ| ∧
      |fderiv ℝ C (x T) (y Δ T - x T) -
        Δ * p (max (s i.castSucc.succ) (s i.castSucc.succ + Δ))
          (f i.castSucc (x (s i.castSucc.succ)) (s i.castSucc.succ) -
            f i.succ (x (s i.castSucc.succ)) (s i.castSucc.succ))| ≤ C_δ * Δ ^ 2 := by
  have hreg_copy := hreg
  obtain ⟨ρ, L, s_minus, s_plus, hρ, hL, hb, hcd, hlip⟩ := hasStateRegularity_iff.mp hreg
  obtain ⟨K_lip, M_tube, hK_lip, hM_tube, hf_cont, hf_diff, hfd_le, hf_lip, hf_bdd⟩ :=
    exists_uniform_tube_bounds hs hx hρ hL hb hcd hlip
  obtain ⟨K_y, C_jump, hK_y, hC_jump, hev_pj⟩ :=
    exists_perturbedSwitchedIVPSol_and_jump hs hx hρ hK_lip hM_tube hb hcd hf_cont hf_lip hf_bdd i
  have hy0_eq : y 0 T = x T := by
    obtain ⟨y₀_p, _, _, huniq₀, _, _, _, _⟩ := hev_pj.self_of_nhds
    have hy0_sol : IsSwitchedIVPSol s f x₀ (y 0) := by
      simpa only [perturbSwitch_zero] using hy.self_of_nhds
    rw [perturbSwitch_zero] at huniq₀
    exact (huniq₀ (y 0) hy0_sol ⟨hs.nonneg_horizon, le_rfl⟩).trans
      (huniq₀ x hx ⟨hs.nonneg_horizon, le_rfl⟩).symm
  let s_pt := s i.castSucc.succ; let v₀ : E := f i.castSucc (x s_pt) s_pt - f i.succ (x s_pt) s_pt
  let K_δ : ℝ := Real.exp (K_lip * T) * (C_jump + L * K_y ^ 2 * T)
  let C_δ : ℝ := ‖fderiv ℝ C (x T)‖ * K_δ
  have hC_δ : 0 ≤ C_δ := mul_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _)
    (add_nonneg hC_jump (mul_nonneg (mul_nonneg hL (sq_nonneg _)) hs.nonneg_horizon)))
  refine ⟨hy0_eq, K_y, C_δ, hK_y, hC_δ, ?_⟩
  filter_upwards [hy, hev_pj] with Δ hy_sol
    ⟨y_p, hs', _, huniq_p, _, hy_p_bnd, hy_p_tube, hy_p_jump⟩
  have hy_eq : EqOn (y Δ) y_p (Icc 0 T) := huniq_p (y Δ) hy_sol
  have hy_bnd : ∀ t ∈ Icc 0 T, ‖y Δ t - x t‖ ≤ K_y * |Δ| := fun t ht ↦ hy_eq ht ▸ hy_p_bnd t ht
  have hy_tube : ∀ t ∈ Icc 0 T, y Δ t ∈ Metric.closedBall (x t) ρ := fun t ht ↦
    hy_eq ht ▸ hy_p_tube t ht
  let t_hi := max s_pt (s_pt + Δ)
  have ht_hi_0T : t_hi ∈ Icc 0 T := ⟨(hs.mem_Icc _).1.trans (le_max_left _ _),
    max_le (hs.mem_Icc _).2
      (by simpa only [s_pt, ← perturbSwitch_self s i Δ] using (hs'.mem_Icc _).2)⟩
  have hjump : ‖(y Δ t_hi - x t_hi) - Δ • v₀‖ ≤ C_jump * Δ ^ 2 := by
    simpa only [hy_eq ht_hi_0T] using hy_p_jump
  let s_tail := clampSchedule t_hi s; have hs_tail := hs.isOrderedPartition.clampSchedule ht_hi_0T
  let A := case1Linearization f x
  have hA_cont : ∀ j : Fin (k + 1), ContinuousOn (A j) (Icc (s_tail j.castSucc) (s_tail j.succ)) :=
    fun j ↦ by
      dsimp only [s_tail]; simp only [clampSchedule_apply]
      by_cases hdeg : s j.succ ≤ t_hi
      · rw [max_eq_left ((hs.castSucc_le_succ j).trans hdeg), max_eq_left hdeg, Icc_self]
        exact continuousOn_singleton _ _
      · rw [max_eq_right (le_of_not_ge hdeg)]
        exact (continuousOn_case1Linearization hs hx hreg_copy j).mono
          (Icc_subset_Icc_left (le_max_right _ _))
  obtain ⟨z, hz, _⟩ := exists_switchedLinearIVPSol_of_continuousOn hs_tail hA_cont
    (fun _ ↦ continuousOn_const) (Δ • v₀)
  obtain ⟨hz_ac0, hz_init0, hz_ae⟩ := isSwitchedLinearIVPSol_iff.mp hz
  have hz_ac : AbsolutelyContinuousOnInterval z t_hi T := by
    simpa only [s_tail, hs_tail.zero_eq, hs_tail.last_eq] using hz_ac0
  have hz_init : z t_hi = Δ • v₀ := by simpa only [s_tail, hs_tail.zero_eq] using hz_init0
  have hp_tail : IsSwitchedDualCostateSol s_tail A (fderiv ℝ C (x T)) p :=
    (by simpa only [isCase1CostateSol_iff, hs.last_eq] using hp :
      IsSwitchedDualCostateSol s A (fderiv ℝ C (x T)) p).clampSchedule
      hs.isOrderedPartition ht_hi_0T
  have hpair := switched_dual_pairing_sub_eq_zero hs_tail hz hp_tail
  have hp_term : p T = fderiv ℝ C (x T) := by
    simpa only [s_tail, hs_tail.last_eq] using (isSwitchedDualCostateSol_iff.mp hp_tail).2.1
  have hC_zT : fderiv ℝ C (x T) (z T) = Δ * p t_hi v₀ := by
    rw [← hp_term, sub_eq_zero.mp hpair, hz_init, map_smul, smul_eq_mul]
  let δ : ℝ → E := fun t ↦ y Δ t - x t - z t; let w_δ : ℝ → ℝ := fun t ↦ ‖δ t‖
  have hx_tail := hx.clampSchedule hs.isOrderedPartition ht_hi_0T
  have hy_tail : IsSwitchedIVPSol s_tail f (y Δ t_hi) (y Δ) := by
    have h0 := hy_sol.clampSchedule hs'.isOrderedPartition ht_hi_0T
    rwa [clampSchedule_max_perturbSwitch] at h0
  have hwδ_ac : AbsolutelyContinuousOnInterval w_δ t_hi T :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
      (((hy_tail.absolutelyContinuousOnInterval_of_partition hs_tail).sub
        (hx_tail.absolutelyContinuousOnInterval_of_partition hs_tail)).sub hz_ac)
  have hwδ_ae : ∀ᵐ t ∂volume.restrict (Icc t_hi T),
      deriv w_δ t ≤ K_lip * w_δ t + L * K_y ^ 2 * Δ ^ 2 := by
    rw [hs_tail.ae_restrict_Icc_iff]; intro j; simp only [clampSchedule_apply]
    by_cases hdeg : s j.succ ≤ t_hi
    · rw [max_eq_left ((hs.castSucc_le_succ j).trans hdeg), max_eq_left hdeg, Icc_self,
        Measure.restrict_eq_zero.mpr (measure_singleton t_hi)]; simp
    · have hsub_j : Icc (max t_hi (s j.castSucc)) (s j.succ) ⊆ Icc (s j.castSucc) (s j.succ) :=
        Icc_subset_Icc_left (le_max_right _ _)
      have heq_r : max t_hi (s j.succ) = s j.succ := max_eq_right (le_of_not_ge hdeg)
      rw [heq_r, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hwδ_ac.ae_differentiableAt,
        (ae_restrict_iff' measurableSet_Icc).mp (by
          simpa only [s_tail, clampSchedule_apply, heq_r] using
            hy_tail.ae_hasDerivAt_subinterval j),
        (ae_restrict_iff' measurableSet_Icc).mp (by
          simpa only [s_tail, clampSchedule_apply, heq_r] using
            hx_tail.ae_hasDerivAt_subinterval j),
        (ae_restrict_iff' measurableSet_Icc).mp (by
          simpa only [s_tail, clampSchedule_apply, heq_r] using hz_ae j)]
        with t hwd hdy hdx hdz hmem
      have ht_tail : t ∈ Icc t_hi T :=
        ⟨(le_max_left _ _).trans hmem.1, hmem.2.trans (hs.mem_Icc _).2⟩
      have ht_0T : t ∈ Icc 0 T := ⟨ht_hi_0T.1.trans ht_tail.1, ht_tail.2⟩
      have ht_ext : t ∈ Icc (s_minus j) (s_plus j) := hb.subinterval_subset j (hsub_j hmem)
      have hd_δ : HasDerivAt δ (f j (y Δ t) t - f j (x t) t - A j t (z t)) t := by
        change HasDerivAt (y Δ - x - z) (f j (y Δ t) t - f j (x t) t - A j t (z t)) t
        simpa only [add_zero] using ((hdy hmem).sub (hdx hmem)).sub (hdz hmem)
      have hle₁ := (le_abs_self _).trans (abs_deriv_norm_le_of_hasDerivAt hd_δ
        (hwd (uIcc_of_le ht_hi_0T.2 ▸ ht_tail)).hasDerivAt)
      have hdecomp : f j (y Δ t) t - f j (x t) t - A j t (z t) =
          (f j (y Δ t) t - f j (x t) t - A j t (y Δ t - x t)) + A j t (δ t) := by
        dsimp only [δ]; simp only [map_sub]; abel
      have hquad : ‖f j (y Δ t) t - f j (x t) t - A j t (y Δ t - x t)‖ ≤ L * K_y ^ 2 * Δ ^ 2 := by
        dsimp only [A]; rw [case1Linearization_apply]
        have hq1 := norm_sub_fderiv_le_sq (g := fun w ↦ f j w t) hρ hL
          (hf_diff j t ht_ext) (hlip j t ht_ext) (hy_tube t ht_0T)
        exact (hq1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hy_bnd t ht_0T) 2) hL)).trans_eq
          (by rw [mul_pow, sq_abs]; ring)
      have hlin : ‖A j t (δ t)‖ ≤ K_lip * w_δ t := by
        dsimp only [A]; rw [case1Linearization_apply]
        exact ((fderiv ℝ (fun z ↦ f j z t) (x t)).le_opNorm (δ t)).trans
          (mul_le_mul_of_nonneg_right
            (hfd_le j t ht_ext (x t) (Metric.mem_closedBall_self hρ.le)) (norm_nonneg _))
      exact hle₁.trans ((hdecomp ▸ norm_add_le _ _).trans (by linarith))
  have hwδ_T : w_δ T ≤ K_δ * Δ ^ 2 := by
    have hc_nn : 0 ≤ L * K_y ^ 2 * Δ ^ 2 := mul_nonneg (mul_nonneg hL (sq_nonneg _)) (sq_nonneg _)
    have hgr := le_exp_mul_add_of_ae_deriv_le_Icc hK_lip hc_nn hwδ_ac hwδ_ae T ⟨ht_hi_0T.2, le_rfl⟩
    have hwδ_0 : w_δ t_hi ≤ C_jump * Δ ^ 2 := by simpa only [w_δ, δ, hz_init] using hjump
    have hexp_le : Real.exp (K_lip * (T - t_hi)) ≤ Real.exp (K_lip * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht_hi_0T.1]) hK_lip)
    have hmul_T : L * K_y ^ 2 * Δ ^ 2 * (T - t_hi) ≤ L * K_y ^ 2 * T * Δ ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [ht_hi_0T.1] : T - t_hi ≤ T) hc_nn).trans_eq (by ring)
    have hsum_nn : 0 ≤ w_δ t_hi + L * K_y ^ 2 * Δ ^ 2 * (T - t_hi) :=
      add_nonneg (norm_nonneg _) (mul_nonneg hc_nn (sub_nonneg.mpr ht_hi_0T.2))
    exact (hgr.trans (mul_le_mul hexp_le (by linarith : w_δ t_hi + L * K_y ^ 2 * Δ ^ 2 * (T - t_hi)
      ≤ (C_jump + L * K_y ^ 2 * T) * Δ ^ 2) hsum_nn (Real.exp_nonneg _))).trans_eq
      (mul_assoc _ _ _).symm
  refine ⟨hy_bnd T ⟨hs.nonneg_horizon, le_rfl⟩, ?_⟩
  rw [show fderiv ℝ C (x T) (y Δ T - x T) - Δ * p t_hi v₀ = fderiv ℝ C (x T) (δ T) by
    rw [← hC_zT, ← map_sub], ← Real.norm_eq_abs]
  exact ((fderiv ℝ C (x T)).le_opNorm (δ T)).trans
    ((mul_le_mul_of_nonneg_left hwδ_T (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

/-- **Two-sided switch-point objective derivative along any perturbed trajectory family.**
Corresponds to Theorem 2.4 (`\label{spa1}`, `\label{case1d}`) in `paper.tex` lines 702–726. -/
theorem hasDerivAt_cost_of_perturbSwitch_family [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    {p : ℝ → (E →L[ℝ] ℝ)} {y : ℝ → ℝ → E} (hs : IsSwitchSchedule T s)
    (hx : IsSwitchedIVPSol s f x₀ x) (hreg : HasStateRegularity s f x)
    (hC : DifferentiableAt ℝ C (x T)) (hp : IsCase1CostateSol s C f x p) (i : Fin k)
    (hy : ∀ᶠ Δ in 𝓝 0, IsSwitchedIVPSol (perturbSwitch s i Δ) f x₀ (y Δ)) :
    HasDerivAt (fun Δ ↦ C (y Δ T))
      (switchedHamiltonian f i.castSucc (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
          (s i.castSucc.succ) -
        switchedHamiltonian f i.succ (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
          (s i.castSucc.succ)) 0 := by
  let s_pt := s i.castSucc.succ; let v₀ : E := f i.castSucc (x s_pt) s_pt - f i.succ (x s_pt) s_pt
  rw [show switchedHamiltonian f i.castSucc (x s_pt) (p s_pt) s_pt -
    switchedHamiltonian f i.succ (x s_pt) (p s_pt) s_pt = p s_pt v₀ by simp [v₀, map_sub],
    hasDerivAt_iff_isLittleO]
  obtain ⟨hy0_eq, K_y, C_δ, hK_y, hC_δ, hev_lin⟩ := terminal_linear_approx hs hx hreg hp i hy
  have hp_cont : ContinuousAt p s_pt := by
    have hp_ac : AbsolutelyContinuousOnInterval p 0 T := by
      simpa only [hs.zero_eq, hs.last_eq]
        using (isSwitchedDualCostateSol_iff.mp (isCase1CostateSol_iff.mp hp)).1
    exact (uIcc_of_le hs.nonneg_horizon ▸ hp_ac.continuousOn : ContinuousOn p (Icc 0 T)
      ).continuousAt (Icc_mem_nhds (hs.interior_mem_Ioo i).1 (hs.interior_mem_Ioo i).2)
  have hp_max_cont : ContinuousAt (fun Δ : ℝ ↦ p (max s_pt (s_pt + Δ)) v₀ - p s_pt v₀) 0 := by
    have hcomp_p : ContinuousAt (p ∘ fun Δ : ℝ ↦ max s_pt (s_pt + Δ)) 0 :=
      ContinuousAt.comp (by simpa [s_pt] using hp_cont)
        (continuous_const.max (continuous_const.add continuous_id)).continuousAt
    exact ((ContinuousLinearMap.apply ℝ ℝ v₀).continuous.continuousAt.comp hcomp_p).sub
      continuousAt_const
  rw [isLittleO_iff]; intro c hc
  have hc1 : 0 < c / (3 * (K_y + 1)) := div_pos hc (by positivity)
  obtain ⟨r_C, hr_C, hC_o⟩ := Metric.mem_nhds_iff.mp (isLittleO_iff.mp hC.hasFDerivAt.isLittleO hc1)
  filter_upwards [hev_lin,
    (continuous_const.mul continuous_abs).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simp [hr_C] : K_y * |(0 : ℝ)| < r_C)),
    (continuous_const.mul continuous_abs).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simp [div_pos hc zero_lt_three] : (C_δ + 1) * |(0 : ℝ)| < c / 3)),
    hp_max_cont.norm.preimage_mem_nhds (Iio_mem_nhds
      (by simp [div_pos hc zero_lt_three] : ‖p (max s_pt (s_pt + 0)) v₀ - p s_pt v₀‖ < c / 3))]
    with Δ ⟨hy_T, hlin_T⟩ hΔ1 hΔ2 hΔ3
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, hy0_eq]
  have hb1 : |C (y Δ T) - C (x T) - fderiv ℝ C (x T) (y Δ T - x T)| ≤ (c / 3) * |Δ| := by
    have h0 : ‖C (y Δ T) - C (x T) - fderiv ℝ C (x T) (y Δ T - x T)‖ ≤
        c / (3 * (K_y + 1)) * ‖y Δ T - x T‖ :=
      hC_o (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hy_T.trans_lt hΔ1))
    rw [Real.norm_eq_abs] at h0
    have hfrac : c / (3 * (K_y + 1)) * K_y ≤ c / 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    exact (h0.trans (mul_le_mul_of_nonneg_left hy_T hc1.le)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hfrac (abs_nonneg Δ)))
  have hb2 : |fderiv ℝ C (x T) (y Δ T - x T) - Δ * p (max s_pt (s_pt + Δ)) v₀| ≤ (c / 3) * |Δ| := by
    have hsq : C_δ * Δ ^ 2 ≤ (C_δ + 1) * |Δ| * |Δ| := by
      rw [← sq_abs, show C_δ * |Δ| ^ 2 = C_δ * |Δ| * |Δ| by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg Δ))
        (abs_nonneg Δ)
    exact (hlin_T.trans hsq).trans (mul_le_mul_of_nonneg_right hΔ2.le (abs_nonneg Δ))
  have hb3 : |Δ * (p (max s_pt (s_pt + Δ)) v₀ - p s_pt v₀)| ≤ (c / 3) * |Δ| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (by simpa using hΔ3.le) (abs_nonneg Δ)
  let e1 := C (y Δ T) - C (x T) - fderiv ℝ C (x T) (y Δ T - x T)
  let e2 := fderiv ℝ C (x T) (y Δ T - x T) - Δ * p (max s_pt (s_pt + Δ)) v₀
  let e3 := Δ * (p (max s_pt (s_pt + Δ)) v₀ - p s_pt v₀)
  rw [show C (y Δ T) - C (x T) - Δ * p s_pt v₀ = e1 + e2 + e3 by dsimp [e1, e2, e3]; ring]
  linarith [(abs_add_le (e1 + e2) e3).trans (add_le_add (abs_add_le e1 e2) le_rfl)]

/-- **Canonical Switch Point Algorithm Case 1 objective derivative (`\label{spa1}`,
`\label{case1d}`).**
Under `IsSwitchSchedule T s`, `IsSwitchedIVPSol s f x₀ x`, `HasStateRegularity s f x`,
`DifferentiableAt ℝ C (x T)`, and `IsCase1CostateSol s C f x p`, the objective map
`Δ ↦ C (switchedTrajectory f x₀ (perturbSwitch s i Δ) T)` is differentiable at `0` with derivative
`H_{i}(x(s_{i+1}), p(s_{i+1}), s_{i+1}) - H_{i+1}(x(s_{i+1}), p(s_{i+1}), s_{i+1})`. -/
theorem hasDerivAt_cost_perturbSwitch [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    {p : ℝ → (E →L[ℝ] ℝ)} (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x)
    (hreg : HasStateRegularity s f x) (hC : DifferentiableAt ℝ C (x T))
    (hp : IsCase1CostateSol s C f x p) (i : Fin k) :
    HasDerivAt (fun Δ ↦ C (switchedTrajectory f x₀ (perturbSwitch s i Δ) T))
      (switchedHamiltonian f i.castSucc (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
          (s i.castSucc.succ) -
        switchedHamiltonian f i.succ (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
          (s i.castSucc.succ)) 0 :=
  hasDerivAt_cost_of_perturbSwitch_family hs hx hreg hC hp i
    (eventually_isSwitchedIVPSol_switchedTrajectory_perturbSwitch hs hx hreg i)

/-- **First-order necessary condition at an optimal interior switch point.** -/
theorem switchedHamiltonian_eq_of_isLocalMin_perturbSwitch [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    {p : ℝ → (E →L[ℝ] ℝ)} (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x)
    (hreg : HasStateRegularity s f x) (hC : DifferentiableAt ℝ C (x T))
    (hp : IsCase1CostateSol s C f x p) (i : Fin k)
    (hmin : IsLocalMin (fun Δ ↦ C (switchedTrajectory f x₀ (perturbSwitch s i Δ) T)) 0) :
    switchedHamiltonian f i.castSucc (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
        (s i.castSucc.succ) =
      switchedHamiltonian f i.succ (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
        (s i.castSucc.succ) :=
  sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hasDerivAt_cost_perturbSwitch hs hx hreg hC hp i))

end ObjectiveDerivative

/-! ### Banach-space initial-state Fréchet sensitivity for switched IVPs -/

section InitialStateSensitivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Eventually `switchedTrajectory f y₀ s` solves `IsSwitchedIVPSol s f y₀` for `y₀` near `x₀`. -/
theorem eventually_isSwitchedIVPSol_switchedTrajectory_initialState [CompleteSpace E] {k : ℕ}
    {T : ℝ} {s : Fin (k + 2) → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x)
    (hreg : HasStateRegularity s f x) :
    ∀ᶠ y₀ in 𝓝 x₀, IsSwitchedIVPSol s f y₀ (switchedTrajectory f y₀ s) := by
  obtain ⟨ρ, L, s_minus, s_plus, hρ, hL, hb, hcd, hlip⟩ := hasStateRegularity_iff.mp hreg
  obtain ⟨K_lip, _, hK_lip, _, hf_cont, _, _, hf_lip, _⟩ :=
    exists_uniform_tube_bounds hs hx hρ hL hb hcd hlip
  have hrad : 0 < ρ / Real.exp (K_lip * T) := div_pos hρ (Real.exp_pos _)
  filter_upwards [Metric.ball_mem_nhds x₀ hrad] with y₀ hy₀
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, lt_div_iff₀' (Real.exp_pos _)] at hy₀
  obtain ⟨y, hy, _, _, _⟩ := exists_switchedIVPSol_of_tubeLipschitz hs hx hρ hK_lip
    (fun j ↦ (hf_cont j).mono fun _ hq ↦
      mem_stateTube_iff.mpr ⟨hb.subinterval_subset j hq.1, hq.2⟩)
    (fun j t ht ↦ hf_lip j t (hb.subinterval_subset j ht)) hy₀.le
  exact isSwitchedIVPSol_switchedTrajectory ⟨y, hy⟩

/-- **Initial-state Fréchet derivative of the terminal cost along a switched IVP family.**
Under `HasStateRegularity s f x` and `IsCase1CostateSol s C f x p`, the Fréchet derivative of
`y₀ ↦ C (y y₀ T)` at `x₀` equals the initial dual costate `p 0 : E →L[ℝ] ℝ`. -/
theorem hasFDerivAt_cost_initialState_of_family [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    {p : ℝ → (E →L[ℝ] ℝ)} {y : E → ℝ → E} (hs : IsSwitchSchedule T s)
    (hx : IsSwitchedIVPSol s f x₀ x) (hreg : HasStateRegularity s f x)
    (hC : DifferentiableAt ℝ C (x T)) (hp : IsCase1CostateSol s C f x p)
    (hy : ∀ᶠ y₀ in 𝓝 x₀, IsSwitchedIVPSol s f y₀ (y y₀)) :
    HasFDerivAt (fun y₀ ↦ C (y y₀ T)) (p 0) x₀ := by
  obtain ⟨ρ, L, s_minus, s_plus, hρ, hL, hb, hcd, hlip⟩ := hasStateRegularity_iff.mp hreg
  obtain ⟨K_lip, _, hK_lip, _, hf_cont, hf_diff, _, hf_lip, _⟩ :=
    exists_uniform_tube_bounds hs hx hρ hL hb hcd hlip
  let K_y : ℝ := Real.exp (K_lip * T)
  have hK_y : 0 < K_y := Real.exp_pos _
  have hp_dual : IsSwitchedDualCostateSol s (case1Linearization f x) (fderiv ℝ C (x T)) p := by
    simpa only [isCase1CostateSol_iff, hs.last_eq] using hp
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    have hp_ac : AbsolutelyContinuousOnInterval p 0 T := by
      simpa only [hs.zero_eq, hs.last_eq] using (isSwitchedDualCostateSol_iff.mp hp_dual).1
    exact uIcc_of_le hs.nonneg_horizon ▸ hp_ac.continuousOn
  obtain ⟨M_p0, hMp0⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let M_p : ℝ := max M_p0 0
  have hMp_nn : 0 ≤ M_p := le_max_right _ _
  have hMp : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ M_p := fun t ht ↦ (hMp0 t ht).trans (le_max_left _ _)
  have hrad : 0 < ρ / K_y := div_pos hρ hK_y
  have hyx₀ : y x₀ T = x T := by
    obtain ⟨y_p, _, _, _, huniq⟩ := exists_switchedIVPSol_of_tubeLipschitz (y₀ := x₀) hs hx hρ
      hK_lip (fun j ↦ (hf_cont j).mono fun _ hq ↦
        mem_stateTube_iff.mpr ⟨hb.subinterval_subset j hq.1, hq.2⟩)
      (fun j t ht ↦ hf_lip j t (hb.subinterval_subset j ht)) (by simp [hρ.le])
    exact (huniq (by simp [hρ]) (y x₀) hy.self_of_nhds ⟨hs.nonneg_horizon, le_rfl⟩).trans
      (huniq (by simp [hρ]) x hx ⟨hs.nonneg_horizon, le_rfl⟩).symm
  let C_quad : ℝ := ((k : ℝ) + 1) * (M_p * L * K_y ^ 2 * T)
  have hC_quad : 0 ≤ C_quad := by
    have hT_nn := hs.nonneg_horizon
    positivity
  have hev_est : ∀ᶠ y₀ in 𝓝 x₀, ‖y y₀ T - x T‖ ≤ K_y * ‖y₀ - x₀‖ ∧
      |fderiv ℝ C (x T) (y y₀ T - x T) - p 0 (y₀ - x₀)| ≤ C_quad * ‖y₀ - x₀‖ ^ 2 := by
    filter_upwards [hy, Metric.ball_mem_nhds x₀ hrad] with y₀ hy_sol hy₀_ball
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, lt_div_iff₀' hK_y] at hy₀_ball
    obtain ⟨y_p, hy_p, hy_p_tube, h_uniq_t, h_uniq_all⟩ :=
      exists_switchedIVPSol_of_tubeLipschitz hs hx hρ hK_lip
        (fun j ↦ (hf_cont j).mono fun _ hq ↦
          mem_stateTube_iff.mpr ⟨hb.subinterval_subset j hq.1, hq.2⟩)
        (fun j t ht ↦ hf_lip j t (hb.subinterval_subset j ht)) hy₀_ball.le
    have hy_eq : EqOn (y y₀) y_p (Icc 0 T) := h_uniq_all hy₀_ball (y y₀) hy_sol
    have hy_tube : ∀ t ∈ Icc 0 T, y y₀ t ∈ Metric.closedBall (x t) ρ :=
      fun t ht ↦ hy_eq ht ▸ hy_p_tube t ht
    have hy_bnd : ∀ t ∈ Icc 0 T, ‖y y₀ t - x t‖ ≤ K_y * ‖y₀ - x₀‖ := fun t ht ↦ by
      rw [hy_eq ht]
      have hexp_le : Real.exp (K_lip * t) ≤ K_y :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_lip)
      exact ((h_uniq_t y_p hy_p hy_p_tube).1 t ht).trans
        (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
    let A := case1Linearization f x
    let z : ℝ → E := fun t ↦ y y₀ t - x t
    let g : Fin (k + 1) → ℝ → E := fun j t ↦ f j (y y₀ t) t - f j (x t) t - A j t (z t)
    have hz : IsSwitchedLinearIVPSol s A g (y₀ - x₀) z := by
      rw [isSwitchedLinearIVPSol_iff]
      refine ⟨hy_sol.absolutelyContinuousOnInterval.sub hx.absolutelyContinuousOnInterval,
        by simp [z, hy_sol.initial_eq, hx.initial_eq], fun j ↦ ?_⟩
      filter_upwards [hy_sol.ae_hasDerivAt_subinterval j, hx.ae_hasDerivAt_subinterval j]
        with t hdy hdx
      have hsum : f j (y y₀ t) t - f j (x t) t = A j t (z t) + g j t := by dsimp [g]; abel
      exact hsum ▸ hdy.sub hdx
    have hpair := switched_dual_pairing_sub_eq_sum_integral hs.isOrderedPartition hz hp_dual
    have hpT : p T = fderiv ℝ C (x T) := by
      simpa only [hs.last_eq] using (isSwitchedDualCostateSol_iff.mp hp_dual).2.1
    have hz0 : z 0 = y₀ - x₀ := by
      simpa only [hs.zero_eq] using (isSwitchedLinearIVPSol_iff.mp hz).2.1
    refine ⟨hy_bnd T ⟨hs.nonneg_horizon, le_rfl⟩, ?_⟩
    rw [show fderiv ℝ C (x T) (y y₀ T - x T) - p 0 (y₀ - x₀) = p T (z T) - p 0 (z 0) by
      rw [hpT, hz0], hpair]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcell : ∀ j : Fin (k + 1),
        |∫ t in (s j.castSucc)..(s j.succ), p t (g j t)| ≤
          M_p * L * K_y ^ 2 * T * ‖y₀ - x₀‖ ^ 2 := fun j ↦ by
      rw [← Real.norm_eq_abs]
      have hle_j := hs.castSucc_le_succ j
      have hb_int := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M_p * L * K_y ^ 2 * ‖y₀ - x₀‖ ^ 2) fun t ht ↦ by
          rw [uIoc_of_le hle_j] at ht
          have ht_j : t ∈ Icc (s j.castSucc) (s j.succ) := ⟨ht.1.le, ht.2⟩
          have ht_0T : t ∈ Icc 0 T :=
            ⟨(hs.mem_Icc _).1.trans ht_j.1, ht_j.2.trans (hs.mem_Icc _).2⟩
          have ht_ext : t ∈ Icc (s_minus j) (s_plus j) := hb.subinterval_subset j ht_j
          have hq : ‖g j t‖ ≤ L * K_y ^ 2 * ‖y₀ - x₀‖ ^ 2 := by
            dsimp only [g, z, A]; rw [case1Linearization_apply]
            exact ((norm_sub_fderiv_le_sq (g := fun w ↦ f j w t) hρ hL (hf_diff j t ht_ext)
              (hlip j t ht_ext) (hy_tube t ht_0T)).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hy_bnd t ht_0T) 2) hL)).trans_eq (by ring)
          exact ((p t).le_opNorm (g j t)).trans
            ((mul_le_mul (hMp t ht_0T) hq (norm_nonneg _) hMp_nn).trans_eq (by ring))
      have hlen_le : |s j.succ - s j.castSucc| ≤ T := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle_j)]
        linarith [(hs.mem_Icc j.castSucc).1, (hs.mem_Icc j.succ).2]
      exact (hb_int.trans (mul_le_mul_of_nonneg_left hlen_le
        (mul_nonneg (mul_nonneg (mul_nonneg hMp_nn hL) (sq_nonneg _)) (sq_nonneg _)))).trans_eq
        (by ring)
    exact ((Finset.sum_le_sum fun j _ ↦ hcell j).trans_eq
      (by simp [C_quad, mul_assoc]))
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have hc1 : 0 < c / (2 * (K_y + 1)) := div_pos hc (by positivity)
  obtain ⟨r_C, hr_C, hC_o⟩ := Metric.mem_nhds_iff.mp (isLittleO_iff.mp hC.hasFDerivAt.isLittleO hc1)
  have hr2 : 0 < (c / 2) / (C_quad + 1) := div_pos (half_pos hc) (by positivity)
  filter_upwards [hev_est, Metric.ball_mem_nhds x₀ (lt_min (div_pos hr_C hK_y) hr2)]
    with y₀ ⟨hy_T, hlin_T⟩ hy₀_b
  rw [Metric.mem_ball, dist_eq_norm] at hy₀_b
  have hb_rC : K_y * ‖y₀ - x₀‖ < r_C :=
    (lt_div_iff₀' hK_y).mp (hy₀_b.trans_le (min_le_left _ _))
  have hb_quad : (C_quad + 1) * ‖y₀ - x₀‖ < c / 2 :=
    (lt_div_iff₀' (by positivity)).mp (hy₀_b.trans_le (min_le_right _ _))
  rw [hyx₀, Real.norm_eq_abs]
  have h1 : |C (y y₀ T) - C (x T) - fderiv ℝ C (x T) (y y₀ T - x T)| ≤ (c / 2) * ‖y₀ - x₀‖ := by
    have h0 : ‖C (y y₀ T) - C (x T) - fderiv ℝ C (x T) (y y₀ T - x T)‖ ≤
        c / (2 * (K_y + 1)) * ‖y y₀ T - x T‖ :=
      hC_o (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hy_T.trans_lt hb_rC))
    rw [Real.norm_eq_abs] at h0
    have hfrac : c / (2 * (K_y + 1)) * K_y ≤ c / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    exact (h0.trans (mul_le_mul_of_nonneg_left hy_T hc1.le)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)))
  have h2 : |fderiv ℝ C (x T) (y y₀ T - x T) - p 0 (y₀ - x₀)| ≤ (c / 2) * ‖y₀ - x₀‖ := by
    have hsq : C_quad * ‖y₀ - x₀‖ ^ 2 ≤ (C_quad + 1) * ‖y₀ - x₀‖ * ‖y₀ - x₀‖ := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (norm_nonneg _)
    exact (hlin_T.trans hsq).trans (mul_le_mul_of_nonneg_right hb_quad.le (norm_nonneg _))
  let e1 := C (y y₀ T) - C (x T) - fderiv ℝ C (x T) (y y₀ T - x T)
  let e2 := fderiv ℝ C (x T) (y y₀ T - x T) - p 0 (y₀ - x₀)
  rw [show C (y y₀ T) - C (x T) - (p 0) (y₀ - x₀) = e1 + e2 by dsimp [e1, e2]; ring]
  linarith [abs_add_le e1 e2]

/-- **Canonical initial-state Fréchet derivative of the switched terminal cost:**
`HasFDerivAt (fun y₀ ↦ C (switchedTrajectory f y₀ s T)) (p 0) x₀`. -/
theorem hasFDerivAt_cost_initialState [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    {p : ℝ → (E →L[ℝ] ℝ)} (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x)
    (hreg : HasStateRegularity s f x) (hC : DifferentiableAt ℝ C (x T))
    (hp : IsCase1CostateSol s C f x p) :
    HasFDerivAt (fun y₀ ↦ C (switchedTrajectory f y₀ s T)) (p 0) x₀ :=
  hasFDerivAt_cost_initialState_of_family hs hx hreg hC hp
    (eventually_isSwitchedIVPSol_switchedTrajectory_initialState hs hx hreg)

/-- Explicit `fderiv ℝ` formula for the switched terminal cost with respect to `x₀`. -/
theorem fderiv_cost_initialState [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {C : E → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    {p : ℝ → (E →L[ℝ] ℝ)} (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x)
    (hreg : HasStateRegularity s f x) (hC : DifferentiableAt ℝ C (x T))
    (hp : IsCase1CostateSol s C f x p) :
    fderiv ℝ (fun y₀ ↦ C (switchedTrajectory f y₀ s T)) x₀ = p 0 :=
  (hasFDerivAt_cost_initialState hs hx hreg hC hp).fderiv

end InitialStateSensitivity

/-! ### Control-affine costate chain-rule comparison and Hamiltonian jump -/

section CostateComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet derivative chain-rule decomposition for `z ↦ g z + B z (φ j z t)`. -/
theorem fderiv_feedbackField_controlAffine {k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → E} {B : E → V →L[ℝ] E}
    {φ : Fin (k + 1) → E → ℝ → V} {j : Fin (k + 1)} {x : E} {t : ℝ}
    (hg : DifferentiableAt ℝ g x) (hB : DifferentiableAt ℝ B x)
    (hφ : DifferentiableAt ℝ (fun z ↦ φ j z t) x) :
    fderiv ℝ (fun z ↦ feedbackField (fun z u ↦ g z + B z u) φ j z t) x =
      fderiv ℝ (fun z ↦ g z + B z (φ j x t)) x + (B x).comp (fderiv ℝ (fun z ↦ φ j z t) x) := by
  have h1 := (hg.hasFDerivAt.add (hB.hasFDerivAt.clm_apply hφ.hasFDerivAt)).fderiv
  have h2 := (hg.hasFDerivAt.add
    (hB.hasFDerivAt.clm_apply (hasFDerivAt_const (φ j x t) x))).fderiv
  simp only [feedbackField_apply]
  change fderiv ℝ (g + fun z ↦ B z (φ j z t)) x =
    fderiv ℝ (g + fun z ↦ B z (φ j x t)) x + (B x).comp (fderiv ℝ (fun z ↦ φ j z t) x)
  rw [h1, h2]; ext w; simp [add_left_comm, add_comm]

/-- **Control-affine costate Jacobian discrepancy identity (`\label{notequal}`).** -/
theorem comp_fderiv_feedbackField_controlAffine {k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → E} {B : E → V →L[ℝ] E}
    {φ : Fin (k + 1) → E → ℝ → V} {j : Fin (k + 1)} {x : E} (p : E →L[ℝ] ℝ) {t : ℝ}
    (hg : DifferentiableAt ℝ g x) (hB : DifferentiableAt ℝ B x)
    (hφ : DifferentiableAt ℝ (fun z ↦ φ j z t) x) :
    p.comp (fderiv ℝ (fun z ↦ feedbackField (fun z u ↦ g z + B z u) φ j z t) x) =
      p.comp (fderiv ℝ (fun z ↦ g z + B z (φ j x t)) x) +
        (switchingFunction B x p).comp (fderiv ℝ (fun z ↦ φ j z t) x) := by
  rw [fderiv_feedbackField_controlAffine hg hB hφ]; ext w; simp [switchingFunction_apply]

/-- State-independent open-loop controls give `case1Linearization` equal to frozen `D_x f`. -/
theorem case1Linearization_feedbackField_const_state {k : ℕ} {U : Type*}
    (f : E → U → E) (u_piece : Fin (k + 1) → ℝ → U) (x : ℝ → E) (j : Fin (k + 1)) (t : ℝ) :
    case1Linearization (feedbackField f (fun j _ t ↦ u_piece j t)) x j t =
      fderiv ℝ (fun z ↦ f z (u_piece j t)) (x t) := by
  simp [case1Linearization_apply]

/-- **Equivalence of Case 1 and Pontryagin Mayer costates on bang-singular control-affine arcs.** -/
theorem isCase1CostateSol_feedbackField_iff_isMayerCostateSol {k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ} {s : Fin (k + 2) → ℝ}
    {C : E → ℝ} {g : E → E} {B : E → V →L[ℝ] E} {φ : Fin (k + 1) → E → ℝ → V}
    {x : ℝ → E} {u : ℝ → V} {p : ℝ → (E →L[ℝ] ℝ)} (hs : IsSwitchSchedule T s)
    (hu : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      u t = φ j (x t) t)
    (hbs : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      DifferentiableAt ℝ g (x t) ∧ DifferentiableAt ℝ B (x t) ∧
        DifferentiableAt ℝ (fun z ↦ φ j z t) (x t) ∧
        (fderiv ℝ (fun z ↦ φ j z t) (x t) = 0 ∨ switchingFunction B (x t) (p t) = 0)) :
    IsCase1CostateSol s C (feedbackField (fun z v ↦ g z + B z v) φ) x p ↔
      IsMayerCostateSol T C (fun z v ↦ g z + B z v) x u p := by
  rw [isCase1CostateSol_iff, isSwitchedDualCostateSol_iff, isMayerCostateSol_iff,
    hs.zero_eq, hs.last_eq, hs.isOrderedPartition.ae_restrict_Icc_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ eventually_congr ?_
  filter_upwards [hu j, hbs j] with t hut ⟨hg_t, hB_t, hφ_t, hor⟩
  have hzero : (switchingFunction B (x t) (p t)).comp (fderiv ℝ (fun z ↦ φ j z t) (x t)) = 0 := by
    rcases hor with h0 | h0 <;> simp [h0]
  rw [case1Linearization_apply, comp_fderiv_feedbackField_controlAffine (p t) hg_t hB_t hφ_t,
    hzero, add_zero, hut]

/-- Coordinatewise vanishing of `(switchingFunction B x p).comp (fderiv ℝ (fun z ↦ φ j z t) x)`. -/
theorem switchingFunction_comp_fderiv_eq_zero_of_coord {k m : ℕ}
    {B : E → (Fin m → ℝ) →L[ℝ] E} {φ : Fin (k + 1) → E → ℝ → Fin m → ℝ}
    {j : Fin (k + 1)} {x : E} {p : E →L[ℝ] ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ (fun z ↦ φ j z t) x)
    (hcoord : ∀ r : Fin m, fderiv ℝ (fun z ↦ φ j z t r) x = 0 ∨ switchingCoord B x p r = 0) :
    (switchingFunction B x p).comp (fderiv ℝ (fun z ↦ φ j z t) x) = 0 := by
  ext w; simp only [ContinuousLinearMap.comp_apply, zero_apply]
  have hproj (r : Fin m) : (fderiv ℝ (fun z ↦ φ j z t) x w) r =
      fderiv ℝ (fun z ↦ φ j z t r) x w :=
    (DFunLike.congr_fun ((((ContinuousLinearMap.proj r : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt).comp x
      hφ.hasFDerivAt).fderiv) w).symm
  let v : Fin m → ℝ := fderiv ℝ (fun z ↦ φ j z t) x w
  have hv_sum : v = ∑ r : Fin m, v r • Pi.single r (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  rw [show fderiv ℝ (fun z ↦ φ j z t) x w = v from rfl, hv_sum, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul, switchingFunction_apply,
    show p (B x (Pi.single r 1)) = switchingCoord B x p r by rw [switchingCoord_apply],
    show v r = fderiv ℝ (fun z ↦ φ j z t r) x w from hproj r]
  rcases hcoord r with hr | hr
  · rw [hr]; simp
  · rw [hr, mul_zero]

/-- **Coordinatewise `Fin m → ℝ` bang-singular equivalence between `IsCase1CostateSol` and
`IsMayerCostateSol`.** -/
theorem isCase1CostateSol_feedbackField_iff_isMayerCostateSol_coord {k m : ℕ}
    {T : ℝ} {s : Fin (k + 2) → ℝ} {C : E → ℝ} {g : E → E}
    {B : E → (Fin m → ℝ) →L[ℝ] E} {φ : Fin (k + 1) → E → ℝ → Fin m → ℝ}
    {x : ℝ → E} {u : ℝ → Fin m → ℝ} {p : ℝ → (E →L[ℝ] ℝ)} (hs : IsSwitchSchedule T s)
    (hu : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      u t = φ j (x t) t)
    (hbs : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      DifferentiableAt ℝ g (x t) ∧ DifferentiableAt ℝ B (x t) ∧
        DifferentiableAt ℝ (fun z ↦ φ j z t) (x t) ∧ ∀ r : Fin m,
          fderiv ℝ (fun z ↦ φ j z t r) (x t) = 0 ∨ switchingCoord B (x t) (p t) r = 0) :
    IsCase1CostateSol s C (feedbackField (fun z v ↦ g z + B z v) φ) x p ↔
      IsMayerCostateSol T C (fun z v ↦ g z + B z v) x u p := by
  rw [isCase1CostateSol_iff, isSwitchedDualCostateSol_iff, isMayerCostateSol_iff,
    hs.zero_eq, hs.last_eq, hs.isOrderedPartition.ae_restrict_Icc_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ eventually_congr ?_
  filter_upwards [hu j, hbs j] with t hut ⟨hg_t, hB_t, hφ_t, hcoord_t⟩
  rw [case1Linearization_apply, comp_fderiv_feedbackField_controlAffine (p t) hg_t hB_t hφ_t,
    switchingFunction_comp_fderiv_eq_zero_of_coord hφ_t hcoord_t, add_zero, hut]

/-- **Control-affine switched Hamiltonian jump formula.** -/
theorem switchedHamiltonian_feedbackField_sub_controlAffine {k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : E → E) (B : E → V →L[ℝ] E)
    (φ : Fin (k + 1) → E → ℝ → V) (j₁ j₂ : Fin (k + 1)) (x : E) (p : E →L[ℝ] ℝ) (t : ℝ) :
    switchedHamiltonian (feedbackField (fun z u ↦ g z + B z u) φ) j₁ x p t -
      switchedHamiltonian (feedbackField (fun z u ↦ g z + B z u) φ) j₂ x p t =
      switchingFunction B x p (φ j₁ x t - φ j₂ x t) := by
  simp only [switchedHamiltonian_apply, feedbackField_apply, switchingFunction_apply, map_add,
    map_sub]; ring

/-- **Control-affine Switch Point Algorithm Case 1 objective derivative.** -/
theorem hasDerivAt_cost_perturbSwitch_controlAffine [CompleteSpace E] {k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ} {s : Fin (k + 2) → ℝ} {C : E → ℝ}
    {g : E → E} {B : E → V →L[ℝ] E} {φ : Fin (k + 1) → E → ℝ → V} {x₀ : E} {x : ℝ → E}
    {p : ℝ → (E →L[ℝ] ℝ)} (hs : IsSwitchSchedule T s)
    (hx : IsSwitchedIVPSol s (feedbackField (fun z u ↦ g z + B z u) φ) x₀ x)
    (hreg : HasStateRegularity s (feedbackField (fun z u ↦ g z + B z u) φ) x)
    (hC : DifferentiableAt ℝ C (x T))
    (hp : IsCase1CostateSol s C (feedbackField (fun z u ↦ g z + B z u) φ) x p) (i : Fin k) :
    HasDerivAt
      (fun Δ ↦ C (switchedTrajectory (feedbackField (fun z u ↦ g z + B z u) φ) x₀
        (perturbSwitch s i Δ) T))
      (switchingFunction B (x (s i.castSucc.succ)) (p (s i.castSucc.succ))
        (φ i.castSucc (x (s i.castSucc.succ)) (s i.castSucc.succ) -
          φ i.succ (x (s i.castSucc.succ)) (s i.castSucc.succ))) 0 := by
  rw [← switchedHamiltonian_feedbackField_sub_controlAffine g B φ]
  exact hasDerivAt_cost_perturbSwitch hs hx hreg hC hp i

end CostateComparison

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete 1D verification of `hasDerivAt_cost_perturbSwitch` yielding nonzero derivative `2`. -/
theorem witness_hasDerivAt_cost_perturbSwitch :
    HasDerivAt (fun Δ ↦ switchedTrajectory
      (fun (j : Fin 2) (_ _ : ℝ) ↦ if j = 0 then (1 : ℝ) else -1) (0 : ℝ)
      (perturbSwitch (uniformSwitchSchedule 1 1) 0 Δ) 1) 2 0 := by
  let s := uniformSwitchSchedule 1 1
  let f : Fin 2 → ℝ → ℝ → ℝ := fun j _ _ ↦ if j = 0 then 1 else -1
  let x : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then t else 1 - t
  have hs : IsSwitchSchedule 1 s := isSwitchSchedule_uniformSwitchSchedule zero_lt_one
  have hs0 : s 0 = 0 := hs.zero_eq
  have hs1 : s ((0 : Fin 1).castSucc.succ) = 1 / 2 := by simp [s]; norm_num
  have hs2 : s (Fin.last 2) = 1 := hs.last_eq
  have hx : IsSwitchedIVPSol s f 0 x := by
    rw [isSwitchedIVPSol_iff]
    have hac1 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) 0 (1 / 2) :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    have hac2 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t) (1 / 2) 1 :=
      ((LipschitzWith.const (1 : ℝ)).sub
        LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval
    have heq1 : EqOn x (fun t : ℝ ↦ t) (uIcc 0 (1 / 2)) := by
      rw [uIcc_of_le (by norm_num)]; intro t ht; dsimp only [x]; split_ifs <;> linarith [ht.2]
    have heq2 : EqOn x (fun t : ℝ ↦ 1 - t) (uIcc (1 / 2) 1) := by
      rw [uIcc_of_le (by norm_num)]; intro t ht; dsimp only [x]; split_ifs <;> linarith [ht.1]
    have hac := (hac1.congr heq1.symm).trans (hac2.congr heq2.symm)
    refine ⟨by simpa only [hs0, hs2] using hac, by simp [hs0, x], Fin.cases ?_ (fun i ↦ ?_)⟩
    · have hne : ∀ᵐ t : ℝ, t ≠ (1 / 2 : ℝ) := by simp [ae_iff, measure_singleton]
      rw [Fin.castSucc_zero, show (0 : Fin 2).succ = (0 : Fin 1).castSucc.succ from rfl,
        hs0, hs1, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne] with t ht hmem
      have hev : x =ᶠ[𝓝 t] fun r : ℝ ↦ r := by
        filter_upwards [Iio_mem_nhds (hmem.2.lt_of_ne ht)] with r (hr : r < 1 / 2)
        dsimp only [x]; split_ifs <;> linarith
      simpa [f] using (hasDerivAt_id t).congr_of_eventuallyEq hev
    · rw [Fin.eq_zero i]
      have hne : ∀ᵐ t : ℝ, t ≠ (1 / 2 : ℝ) := by simp [ae_iff, measure_singleton]
      rw [show ((0 : Fin 1).succ : Fin 2).castSucc = (0 : Fin 1).castSucc.succ from rfl,
        show ((0 : Fin 1).succ : Fin 2).succ = Fin.last 2 from rfl,
        hs1, hs2, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne] with t ht hmem
      have hev : x =ᶠ[𝓝 t] fun r : ℝ ↦ 1 - r := by
        filter_upwards [Ioi_mem_nhds (hmem.1.lt_of_ne' ht)] with r (hr : 1 / 2 < r)
        dsimp only [x]; split_ifs <;> linarith
      simpa [f] using ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_of_eventuallyEq hev
  have hd := hasDerivAt_cost_perturbSwitch (C := fun z : ℝ ↦ z) hs hx witness_hasStateRegularity
    (hasDerivAt_id (x 1)).differentiableAt witness_isCase1CostateSol 0
  have hval : switchedHamiltonian f (0 : Fin 1).castSucc (x (s (0 : Fin 1).castSucc.succ))
      ((fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (s (0 : Fin 1).castSucc.succ))
      (s (0 : Fin 1).castSucc.succ) -
      switchedHamiltonian f (0 : Fin 1).succ (x (s (0 : Fin 1).castSucc.succ))
      ((fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (s (0 : Fin 1).castSucc.succ))
      (s (0 : Fin 1).castSucc.succ) = 2 := by simp [f]; norm_num
  exact hval ▸ hd

end Witnesses

end Papers.arxiv_2011_10022
