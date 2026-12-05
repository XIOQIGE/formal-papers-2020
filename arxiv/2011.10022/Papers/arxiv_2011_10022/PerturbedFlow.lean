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

public import Papers.arxiv_2011_10022.StateRegularity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Perturbed Switched IVP Stability and Canonical Switched Flow

Perturbed switched initial value problem existence, global `[0, T]` uniqueness, prefix agreement,
uniform `O(|Δ|)` tube stability, first-order Taylor jump asymptotics at perturbed switch points, and
the canonical `switchedTrajectory` flow map (`arXiv:2011.10022`, Section 2) under standard Lean
axioms.

## Main declarations

* `exists_perturbedSwitchedIVPSol_and_jump`, `eventually_exists_perturbedSwitchedIVPSol`.
* `switchedTrajectory`, `switchedTrajectory_def`, `isSwitchedIVPSol_switchedTrajectory`,
  `switchedTrajectory_of_not_exists`, `switchedTrajectory_eqOn_of_unique`,
  `switchedTrajectory_eval_eq_of_unique`,
  `eventually_isSwitchedIVPSol_switchedTrajectory_perturbSwitch`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022`), Section 2 (`\label{sdynamic}`,
  `\label{x-Taylor}`, `\label{y-Taylor}`, `\label{ychange}`, lines 745–798).
-/

public section

namespace Papers.arxiv_2011_10022

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Perturbed switched IVP existence, uniqueness, jump asymptotics, and canonical flow -/

section PerturbedStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def spliceAt {F : Type*} (c : ℝ) (y₁ y₂ : ℝ → F) (t : ℝ) : F :=
  if t ≤ c then y₁ t else y₂ t

private lemma clampRight_sol {k : ℕ} {a b t₁ : ℝ} {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    (hx : IsSwitchedIVPSol s f x₀ x) (hs : IsOrderedPartition a b s) (ht₁ : t₁ ∈ Icc a b) :
    IsOrderedPartition a t₁ (fun r ↦ min t₁ (s r)) ∧
      IsSwitchedIVPSol (fun r ↦ min t₁ (s r)) f x₀ x := by
  refine ⟨isOrderedPartition_iff.mpr ⟨by simp [hs.zero_eq, min_eq_right ht₁.1],
      by simp [hs.last_eq, min_eq_left ht₁.2], fun _ _ hle ↦ min_le_min_left t₁ (hs.monotone hle)⟩,
    isSwitchedIVPSol_iff.mpr ⟨?_, ?_, fun j ↦ ?_⟩⟩
  · rw [hs.zero_eq, min_eq_right ht₁.1, hs.last_eq, min_eq_left ht₁.2]
    exact (hx.absolutelyContinuousOnInterval_of_partition hs).mono
      (by rw [uIcc_of_le ht₁.1, uIcc_of_le hs.le_horizon]; exact Icc_subset_Icc_right ht₁.2)
  · rw [hs.zero_eq, min_eq_right ht₁.1, ← hs.zero_eq, hx.initial_eq]
  · by_cases hdeg : t₁ ≤ s j.castSucc
    · rw [min_eq_left hdeg, min_eq_left (hdeg.trans (hs.castSucc_le_succ j)), Icc_self,
        Measure.restrict_eq_zero.mpr (measure_singleton t₁)]; simp
    · rw [min_eq_right (le_of_not_ge hdeg)]
      exact ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_right (min_le_right t₁ _)) (hx.ae_hasDerivAt_subinterval j)

private lemma active_mode_eq_of_mem_mismatch {k : ℕ} {T : ℝ} {s : Fin (k + 2) → ℝ}
    (hs : IsSwitchSchedule T s) (i : Fin k) {Δ : ℝ}
    (hs' : IsSwitchSchedule T (perturbSwitch s i Δ)) {j : Fin (k + 1)} {t : ℝ}
    (ht_s' : t ∈ Icc (perturbSwitch s i Δ j.castSucc) (perturbSwitch s i Δ j.succ))
    (ht_in : t ∈ Ioo (min (s i.castSucc.succ) (s i.castSucc.succ + Δ))
      (max (s i.castSucc.succ) (s i.castSucc.succ + Δ))) :
    j = if 0 ≤ Δ then i.castSucc else i.succ := by
  split_ifs with hΔ
  · have ht_lo : s i.castSucc.succ < t := by
      simpa only [min_eq_left (by linarith : s i.castSucc.succ ≤ s i.castSucc.succ + Δ)]
        using ht_in.1
    have ht_hi : t < s i.castSucc.succ + Δ := by
      simpa only [max_eq_right (by linarith : s i.castSucc.succ ≤ s i.castSucc.succ + Δ)]
        using ht_in.2
    refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · linarith [hs'.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt),
        perturbSwitch_self s i Δ, ht_s'.1]
    · have hle : j.succ ≤ i.castSucc.castSucc := by
        simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hlt ⊢; omega
      have hne : j.succ ≠ i.castSucc.succ := by
        rw [Fin.lt_def, Fin.val_castSucc] at hlt
        simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
      linarith [hs.strictMono.monotone hle, perturbSwitch_of_ne s i Δ hne, ht_s'.2,
        hs.strictMono (a := i.castSucc.castSucc) (b := i.castSucc.succ)
          (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
  · push Not at hΔ
    have ht_lo : s i.castSucc.succ + Δ < t := by
      simpa only [min_eq_right (by linarith : s i.castSucc.succ + Δ ≤ s i.castSucc.succ)]
        using ht_in.1
    have ht_hi : t < s i.castSucc.succ := by
      simpa only [max_eq_left (by linarith : s i.castSucc.succ + Δ ≤ s i.castSucc.succ)]
        using ht_in.2
    refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · have hne : j.castSucc ≠ i.castSucc.succ := by
        rw [Fin.lt_def, Fin.val_succ] at hgt
        simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      linarith [hs.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt),
        perturbSwitch_of_ne s i Δ hne, ht_s'.1,
        hs.strictMono (a := i.castSucc.succ) (b := i.succ.succ)
          (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega)]
    · linarith [hs'.strictMono.monotone (Fin.succ_le_succ_iff.mpr (Fin.le_castSucc_iff.mpr hlt)),
        perturbSwitch_self s i Δ, ht_s'.2]

/-- **Perturbed switched IVP existence, uniqueness, tube retention, and quadratic jump estimate.**
Corresponds to Equations `(2.7)`–`(2.10)` (`\label{sdynamic}`, `\label{x-Taylor}`,
`\label{y-Taylor}`, `\label{ychange}`) in `paper.tex` lines 756–797. -/
theorem exists_perturbedSwitchedIVPSol_and_jump [CompleteSpace E] {k : ℕ} {T ρ K_lip M_tube : ℝ}
    {s : Fin (k + 2) → ℝ} {s_minus s_plus : Fin (k + 1) → ℝ} {f : Fin (k + 1) → E → ℝ → E}
    {x₀ : E} {x : ℝ → E} (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x)
    (hρ : 0 < ρ) (hK_lip : 0 ≤ K_lip) (hM_tube : 0 ≤ M_tube)
    (hb : IsExtendedTubeBounds s s_minus s_plus)
    (hcd : ∀ j : Fin (k + 1), ∀ q ∈ stateTube x ρ (s_minus j) (s_plus j),
      ContDiffAt ℝ 1 (fun p : E × ℝ ↦ f j p.1 p.2) q)
    (hf_cont : ∀ j : Fin (k + 1), ContinuousOn (fun q : E × ℝ ↦ f j q.1 q.2)
      (stateTube x ρ (s_minus j) (s_plus j)))
    (hf_lip : ∀ j : Fin (k + 1), ∀ t ∈ Icc (s_minus j) (s_plus j),
      LipschitzOnWith (Real.toNNReal K_lip) (fun χ ↦ f j χ t) (Metric.closedBall (x t) ρ))
    (hf_bdd : ∀ j : Fin (k + 1), ∀ q ∈ stateTube x ρ (s_minus j) (s_plus j),
      ‖f j q.1 q.2‖ ≤ M_tube) (i : Fin k) :
    ∃ K C_jump : ℝ, 0 ≤ K ∧ 0 ≤ C_jump ∧ ∀ᶠ Δ in 𝓝 0, ∃ y : ℝ → E,
      IsSwitchSchedule T (perturbSwitch s i Δ) ∧ IsSwitchedIVPSol (perturbSwitch s i Δ) f x₀ y ∧
      (∀ z : ℝ → E, IsSwitchedIVPSol (perturbSwitch s i Δ) f x₀ z → EqOn z y (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 (min (s i.castSucc.succ) (s i.castSucc.succ + Δ)), y t = x t) ∧
      (∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ K * |Δ|) ∧ (∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall (x t) ρ) ∧
      ‖(y (max (s i.castSucc.succ) (s i.castSucc.succ + Δ)) -
          x (max (s i.castSucc.succ) (s i.castSucc.succ + Δ))) -
        Δ • (f i.castSucc (x (s i.castSucc.succ)) (s i.castSucc.succ) -
          f i.succ (x (s i.castSucc.succ)) (s i.castSucc.succ))‖ ≤ C_jump * Δ ^ 2 := by
  let s_pt := s i.castSucc.succ; let v₀ : E := f i.castSucc (x s_pt) s_pt - f i.succ (x s_pt) s_pt
  let K : ℝ := Real.exp (K_lip * T) * (2 * M_tube)
  obtain ⟨K₀, U₀, hU₀, hlip₀⟩ := (hcd i.castSucc (x s_pt, s_pt) (mem_stateTube_iff.mpr
    ⟨Ioo_subset_Icc_self (hb.interior_mem_Ioo_castSucc hs i),
      Metric.mem_closedBall_self hρ.le⟩)).exists_lipschitzOnWith
  obtain ⟨K₁, U₁, hU₁, hlip₁⟩ := (hcd i.succ (x s_pt, s_pt) (mem_stateTube_iff.mpr
    ⟨Ioo_subset_Icc_self (hb.interior_mem_Ioo_succ hs i),
      Metric.mem_closedBall_self hρ.le⟩)).exists_lipschitzOnWith
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hU₀
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
  let r_loc := min r₀ r₁; have hr_loc : 0 < r_loc := lt_min hr₀ hr₁
  let K_loc : ℝ := max (K₀ : ℝ) (K₁ : ℝ); let R_step : ℝ := max (3 * M_tube) 1
  let M_loc : ℝ := K_loc * R_step
  have hM_loc : 0 ≤ M_loc := mul_nonneg (le_trans (NNReal.coe_nonneg _) (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le
  refine ⟨K, 2 * M_loc, by positivity, by positivity, ?_⟩
  have h0_ext : s_pt + (0 : ℝ) ∈ Ioo (s_minus i.succ) (s_plus i.castSucc) := by
    rw [add_zero]; exact ⟨(hb.interior_mem_Ioo_succ hs i).1, (hb.interior_mem_Ioo_castSucc hs i).2⟩
  filter_upwards [eventually_isSwitchSchedule_perturbSwitch hs i,
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds h0_ext.1 h0_ext.2),
    (continuous_const.mul continuous_abs).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simp [hρ] : K * |(0 : ℝ)| < ρ)),
    (continuous_const.mul continuous_abs).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simp [hr_loc] : R_step * |(0 : ℝ)| < r_loc))]
    with Δ hs' hΔ_ext hΔ_rho hΔ_ball
  let s' := perturbSwitch s i Δ; let t_lo := min s_pt (s_pt + Δ); let t_hi := max s_pt (s_pt + Δ)
  have ht_lo_0T : t_lo ∈ Icc 0 T := ⟨le_min (hs.mem_Icc _).1
    (by simpa only [s_pt, ← perturbSwitch_self s i Δ] using (hs'.mem_Icc _).1),
    (min_le_left _ _).trans (hs.mem_Icc _).2⟩
  have ht_hi_0T : t_hi ∈ Icc 0 T := ⟨(hs.mem_Icc _).1.trans (le_max_left _ _),
    max_le (hs.mem_Icc _).2
      (by simpa only [s_pt, ← perturbSwitch_self s i Δ] using (hs'.mem_Icc _).2)⟩
  have hlo_hi : t_lo ≤ t_hi := min_le_max
  have hlen : t_hi - t_lo = |Δ| := by
    dsimp only [t_hi, t_lo]; rcases le_total 0 Δ with hΔ | hΔ
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), add_sub_cancel_left,
        abs_of_nonneg hΔ]
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), sub_add_cancel_left,
        abs_of_nonpos hΔ]
  have hexp_ge_one : 1 ≤ Real.exp (K_lip * T) :=
    Real.one_le_exp (mul_nonneg hK_lip hs.nonneg_horizon)
  have hmin_eq : (fun r ↦ min t_lo (s' r)) = fun r ↦ min t_lo (s r) := by
    ext r; by_cases hr : r = i.castSucc.succ
    · subst hr; simp [s', t_lo, s_pt]
    · simp [s', perturbSwitch_of_ne s i Δ hr]
  obtain ⟨hs_pre, hx_pre⟩ := clampRight_sol hx hs.isOrderedPartition ht_lo_0T
  classical
  let f_pre : Fin (k + 1) → E → ℝ → E := fun j χ t ↦ if t_lo ≤ s j.castSucc then 0 else f j χ t
  have hpre_eq (w : ℝ → E) : IsSwitchedIVPSol (fun r ↦ min t_lo (s r)) f_pre x₀ w ↔
      IsSwitchedIVPSol (fun r ↦ min t_lo (s r)) f x₀ w := by
    simp only [isSwitchedIVPSol_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    by_cases hdeg : t_lo ≤ s j.castSucc
    · rw [min_eq_left hdeg, min_eq_left (hdeg.trans (hs.castSucc_le_succ j)), Icc_self,
        Measure.restrict_eq_zero.mpr (measure_singleton t_lo)]; simp
    · simp only [f_pre, hdeg, ↓reduceIte]
  obtain ⟨_, _, _, _, huniq_pre⟩ := exists_switchedIVPSol_of_tubeLipschitz_ordered (y₀ := x₀)
    hs_pre ((hpre_eq x).mpr hx_pre) hρ hK_lip
    (fun j ↦ by
      by_cases hdeg : t_lo ≤ s j.castSucc
      · simp only [f_pre, hdeg, ↓reduceIte]; exact continuousOn_const
      · simp only [f_pre, hdeg, ↓reduceIte]
        have h1 : min t_lo (s j.castSucc) = s j.castSucc := min_eq_right (le_of_not_ge hdeg)
        exact (hf_cont j).mono fun q hq ↦ mem_stateTube_iff.mpr
          ⟨hb.subinterval_subset j ⟨h1 ▸ hq.1.1, hq.1.2.trans (min_le_right _ _)⟩, hq.2⟩)
    (fun j t ht ↦ by
      by_cases hdeg : t_lo ≤ s j.castSucc
      · simp only [f_pre, hdeg, ↓reduceIte]
        exact ((LipschitzWith.const 0).weaken zero_le).lipschitzOnWith
      · simp only [f_pre, hdeg, ↓reduceIte]
        have h1 : min t_lo (s j.castSucc) = s j.castSucc := min_eq_right (le_of_not_ge hdeg)
        exact hf_lip j t (hb.subinterval_subset j ⟨h1 ▸ ht.1, ht.2.trans (min_le_right _ _)⟩))
    (by simp [hρ.le])
  let j_act : Fin (k + 1) := if 0 ≤ Δ then i.castSucc else i.succ
  let j_orig : Fin (k + 1) := if 0 ≤ Δ then i.succ else i.castSucc
  have hmid_ext : Icc t_lo t_hi ⊆ Icc (s_minus j_act) (s_plus j_act) := by
    dsimp only [j_act, t_lo, t_hi]; split_ifs with hΔ
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact Icc_subset_Icc (hb.interior_mem_Ioo_castSucc hs i).1.le hΔ_ext.2.le
    · push Not at hΔ; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact Icc_subset_Icc hΔ_ext.1.le (hb.interior_mem_Ioo_succ hs i).2.le
  have hmid_s' : Icc t_lo t_hi ⊆ Icc (s' j_act.castSucc) (s' j_act.succ) := by
    have hne₁ : i.castSucc.castSucc ≠ i.castSucc.succ := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
    have hne₂ : i.succ.succ ≠ i.castSucc.succ := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
    dsimp only [j_act, t_lo, t_hi, s']; split_ifs with hΔ
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), perturbSwitch_self,
        perturbSwitch_of_ne s i Δ hne₁]
      exact Icc_subset_Icc (hs.strictMono (a := i.castSucc.castSucc) (b := i.castSucc.succ)
        (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).le le_rfl
    · push Not at hΔ
      have hcs : i.succ.castSucc = i.castSucc.succ := by ext; simp
      rw [min_eq_right (by linarith), max_eq_left (by linarith), hcs, perturbSwitch_self,
        perturbSwitch_of_ne s i Δ hne₂]
      exact Icc_subset_Icc le_rfl (hs.strictMono (a := i.castSucc.succ) (b := i.succ.succ)
        (by simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega)).le
  have hmid_orig : Icc t_lo t_hi ⊆ Icc (s j_orig.castSucc) (s j_orig.succ) := by
    have hprev := (isSwitchSchedule_perturbSwitch_iff hs i Δ).mp hs'
    dsimp only [j_orig, t_lo, t_hi]; split_ifs with hΔ
    · have hcs : i.succ.castSucc = i.castSucc.succ := by ext; simp
      rw [min_eq_left (by linarith), max_eq_right (by linarith), hcs]
      exact Icc_subset_Icc le_rfl hprev.2.le
    · push Not at hΔ; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact Icc_subset_Icc hprev.1.le le_rfl
  let f_mid : ℝ → E → E := fun t z ↦ f j_act (ballRetract (x t) ρ z) t
  have hcont_ret : Continuous (fun q : E × E ↦ ballRetract q.1 ρ q.2) := by
    simp only [ballRetract_apply]
    exact continuous_fst.add ((continuous_const.div
      (continuous_const.max (continuous_snd.sub continuous_fst).norm)
      fun _ ↦ (hρ.trans_le (le_max_left _ _)).ne').smul (continuous_snd.sub continuous_fst))
  have hf_mid : ODE.IsCaratheodoryLipschitzOn f_mid t_lo t_hi (fun _ ↦ 2 * K_lip) := by
    have hcz (z : E) : ContinuousOn (fun t ↦ f_mid t z) (Icc t_lo t_hi) :=
      (hf_cont j_act).comp ((hcont_ret.comp_continuousOn
        (((hx.continuousOn hs.isOrderedPartition).mono
          (Icc_subset_Icc ht_lo_0T.1 ht_hi_0T.2)).prodMk continuousOn_const)).prodMk
          continuousOn_id) fun t ht ↦ mem_stateTube_iff.mpr
            ⟨hmid_ext ht, ballRetract_mem_closedBall (x t) hρ z⟩
    refine ⟨hlo_hi, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity,
      fun z ↦ (hcz z).aestronglyMeasurable measurableSet_Icc, (hcz 0).integrableOn_Icc, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z₁ z₂
    have hlt := (hf_lip j_act t (hmid_ext ht)).dist_le_mul (ballRetract (x t) ρ z₁)
      (ballRetract_mem_closedBall (x t) hρ z₁) (ballRetract (x t) ρ z₂)
      (ballRetract_mem_closedBall (x t) hρ z₂)
    have hrl := (lipschitzWith_two_ballRetract (x t) hρ).dist_le_mul z₁ z₂
    rw [Real.coe_toNNReal K_lip hK_lip, dist_eq_norm, dist_eq_norm] at hlt
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm] at hrl
    exact (hlt.trans (mul_le_mul_of_nonneg_left hrl hK_lip)).trans_eq (by ring)
  let y_mid := hf_mid.forwardSol (x t_lo)
  have hxf_orig_int :
      IntegrableOn (fun τ ↦ f j_orig (x τ) τ) (Icc (s j_orig.castSucc) (s j_orig.succ)) :=
    ((hf_cont j_orig).comp (((hx.continuousOn hs.isOrderedPartition).mono
      (Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2)).prodMk continuousOn_id) fun τ hτ ↦
        mem_stateTube_iff.mpr
          ⟨hb.subinterval_subset j_orig hτ, Metric.mem_closedBall_self hρ.le⟩).integrableOn_Icc
  have hx_diff_any : ∀ a₁ b₁, a₁ ∈ Icc t_lo t_hi → b₁ ∈ Icc t_lo t_hi →
      ‖x b₁ - x a₁‖ ≤ M_tube * |Δ| := fun a₁ b₁ ha₁ hb₁ ↦ by
    have hab_abs : |b₁ - a₁| ≤ |Δ| := by
      rw [← hlen, abs_le]; constructor <;> linarith [ha₁.1, ha₁.2, hb₁.1, hb₁.2]
    rw [hx.sub_eq_intervalIntegral_of_integrableOn hs.isOrderedPartition hxf_orig_int
      (hmid_orig ha₁) (hmid_orig hb₁)]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
      hf_bdd j_orig (x τ, τ) (mem_stateTube_iff.mpr ⟨hb.subinterval_subset j_orig (hmid_orig
        ((uIcc_subset_Icc ha₁ hb₁) (Ioc_subset_Icc_self hτ))),
        Metric.mem_closedBall_self hρ.le⟩)).trans (mul_le_mul_of_nonneg_left hab_abs hM_tube)
  have hymid_diff : ∀ t ∈ Icc t_lo t_hi, ‖y_mid t - x t‖ ≤ 2 * M_tube * |Δ| := fun t ht ↦ by
    have hy_int := hf_mid.forwardSol_eq_add_intervalIntegral (x t_lo) t ht
    have h1 : ‖y_mid t - x t_lo‖ ≤ M_tube * |Δ| := by
      dsimp only [y_mid]; rw [hy_int, add_sub_cancel_left]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [uIoc_of_le ht.1] at hτ
        exact hf_bdd j_act (ballRetract (x τ) ρ (y_mid τ), τ) (mem_stateTube_iff.mpr
          ⟨hmid_ext ⟨hτ.1.le, hτ.2.trans ht.2⟩, ballRetract_mem_closedBall (x τ) hρ _⟩)).trans
        (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1), ← hlen]
            exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t_lo) hM_tube)
    have htri : ‖y_mid t - x t‖ ≤ ‖y_mid t - x t_lo‖ + ‖x t - x t_lo‖ := by
      simpa only [sub_sub_sub_cancel_right, norm_sub_rev (x t_lo) (x t)] using
        norm_sub_le (y_mid t - x t_lo) (x t - x t_lo)
    linarith [hx_diff_any t_lo t ⟨le_rfl, hlo_hi⟩ ht]
  have hymid_tube : ∀ t ∈ Icc t_lo t_hi, y_mid t ∈ Metric.closedBall (x t) ρ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((hymid_diff t ht).trans
      ((le_mul_of_one_le_left (by positivity) hexp_ge_one).trans_eq (mul_assoc _ _ _).symm)).trans
      hΔ_rho.le
  have htail_strict : Real.exp (K_lip * (T - t_hi)) * ‖x t_hi - y_mid t_hi‖ < ρ := by
    have hexp_le : Real.exp (K_lip * (T - t_hi)) ≤ Real.exp (K_lip * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht_hi_0T.1]) hK_lip)
    rw [norm_sub_rev]
    exact ((mul_le_mul hexp_le (hymid_diff t_hi ⟨hlo_hi, le_rfl⟩) (norm_nonneg _)
      (Real.exp_nonneg _)).trans_eq (mul_assoc _ _ _).symm).trans_lt hΔ_rho
  obtain ⟨y_tail, hytail_sol, hytail_tube, hytail_bnd, hytail_uniq⟩ :=
    exists_switchedIVPSol_of_tubeLipschitz_tail hs.isOrderedPartition hx ht_hi_0T hρ hK_lip
      (fun j ↦ (hf_cont j).mono fun _ hq ↦
        mem_stateTube_iff.mpr ⟨hb.subinterval_subset j hq.1, hq.2⟩)
      (fun j t ht ↦ hf_lip j t (hb.subinterval_subset j ht)) htail_strict.le
  let y₁ := spliceAt t_lo x y_mid; let y := spliceAt t_hi y₁ y_tail
  have hmatch₁ : x t_lo = y_mid t_lo := (hf_mid.forwardSol_initial (x t_lo)).symm
  have hmatch₂ : y₁ t_hi = y_tail t_hi := by
    have h1 : y₁ t_hi = y_mid t_hi := by
      dsimp only [y₁, spliceAt]; split_ifs with hle
      · rw [le_antisymm hle hlo_hi, hmatch₁]
      · rfl
    rw [h1, ← hytail_sol.initial_eq, (hs.isOrderedPartition.clampSchedule ht_hi_0T).zero_eq]
  have hy_pre : EqOn y x (Icc 0 t_lo) := fun t ht ↦ by
    simp [y, y₁, spliceAt, ht.2, ht.2.trans hlo_hi]
  have hy_mid : EqOn y y_mid (Icc t_lo t_hi) := fun t ht ↦ by
    dsimp only [y, y₁, spliceAt]; simp only [ht.2, ↓reduceIte]; split_ifs with hle
    · rw [le_antisymm hle ht.1, hmatch₁]
    · rfl
  have hy_tl : EqOn y y_tail (Icc t_hi T) := fun t ht ↦ by
    dsimp only [y, spliceAt]; split_ifs with hle
    · rw [le_antisymm hle ht.1, hmatch₂]
    · rfl
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T := by
    have hac₁ : AbsolutelyContinuousOnInterval y₁ 0 t_hi :=
      (((hx.absolutelyContinuousOnInterval_of_partition hs.isOrderedPartition).mono
        (by rw [uIcc_of_le ht_lo_0T.1, uIcc_of_le hs.nonneg_horizon]
            exact Icc_subset_Icc_right ht_lo_0T.2)).congr
        (uIcc_of_le ht_lo_0T.1 ▸ fun t ht ↦ by simp [y₁, spliceAt, ht.2])).trans
      ((hf_mid.absolutelyContinuousOnInterval_forwardSol (x t_lo)).congr
        (uIcc_of_le hlo_hi ▸ fun t ht ↦ by
          change y_mid t = spliceAt t_lo x y_mid t; dsimp only [spliceAt]; split_ifs with hle
          · exact (le_antisymm ht.1 hle ▸ hmatch₁).symm
          · rfl))
    exact (hac₁.congr (uIcc_of_le ht_hi_0T.1 ▸ fun t ht ↦ by simp [y, spliceAt, ht.2])).trans
      ((hytail_sol.absolutelyContinuousOnInterval_of_partition
        (hs.isOrderedPartition.clampSchedule ht_hi_0T)).congr (uIcc_of_le ht_hi_0T.2 ▸ hy_tl.symm))
  have hy_sol : IsSwitchedIVPSol s' f x₀ y := by
    rw [isSwitchedIVPSol_iff]
    refine ⟨by dsimp only [s']; simpa only [hs'.zero_eq, hs'.last_eq] using hy_ac,
      by dsimp only [s']
         rw [hs'.zero_eq, hy_pre ⟨le_rfl, ht_lo_0T.1⟩, ← hs.zero_eq, hx.initial_eq], fun j ↦ ?_⟩
    have hne_lo : ∀ᵐ t : ℝ, t ≠ t_lo := by simp [ae_iff, measure_singleton]
    have hne_hi : ∀ᵐ t : ℝ, t ≠ t_hi := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hx.ae_hasDerivAt_subinterval j),
      (ae_restrict_iff' measurableSet_Icc).mp (hf_mid.ae_hasDerivAt_forwardSol (x t_lo)),
      (ae_restrict_iff' measurableSet_Icc).mp (hytail_sol.ae_hasDerivAt_subinterval j),
      hne_lo, hne_hi] with t hdx hdmid hdtail htlo hthi hmem
    rcases lt_or_gt_of_ne htlo with hlt_lo | hgt_lo
    · have ht_s : t ∈ Icc (s j.castSucc) (s j.succ) := ⟨by
        by_cases hj : j.castSucc = i.castSucc.succ
        · exfalso; have h1 : s' i.castSucc.succ ≤ t := hj ▸ hmem.1
          dsimp only [s'] at h1; rw [perturbSwitch_self] at h1
          linarith [min_le_right s_pt (s_pt + Δ)]
        · simpa only [s', perturbSwitch_of_ne s i Δ hj] using hmem.1, by
        by_cases hj : j.succ = i.castSucc.succ
        · rw [hj]; exact hlt_lo.le.trans (min_le_left _ _)
        · simpa only [s', perturbSwitch_of_ne s i Δ hj] using hmem.2⟩
      have hev : y =ᶠ[𝓝 t] x := by
        filter_upwards [Iio_mem_nhds hlt_lo] with r (hr : r < t_lo)
        simp [y, y₁, spliceAt, hr.le, hr.le.trans hlo_hi]
      rw [hy_pre ⟨(hs'.mem_Icc _).1.trans hmem.1, hlt_lo.le⟩]
      exact (hdx ht_s).congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne hthi with hlt_hi | hgt_hi
      · rw [show j = j_act from active_mode_eq_of_mem_mismatch hs i hs' hmem ⟨hgt_lo, hlt_hi⟩,
          hy_mid ⟨hgt_lo.le, hlt_hi.le⟩]
        have hev : y =ᶠ[𝓝 t] y_mid := by
          filter_upwards [Ioo_mem_nhds hgt_lo hlt_hi] with r hr
          simp [y, y₁, spliceAt, not_le.mpr hr.1, hr.2.le]
        exact (by simpa only [f_mid, y_mid, ballRetract_eq_self hρ (hymid_tube t
          ⟨hgt_lo.le, hlt_hi.le⟩)] using hdmid ⟨hgt_lo.le, hlt_hi.le⟩ :
          HasDerivAt y_mid (f j_act (y_mid t) t) t).congr_of_eventuallyEq hev
      · have ht_cl : t ∈ Icc (clampSchedule t_hi s j.castSucc) (clampSchedule t_hi s j.succ) := by
          rw [← clampSchedule_max_perturbSwitch s i Δ]
          exact ⟨max_le hgt_hi.le hmem.1, hmem.2.trans (le_max_right _ _)⟩
        have hev : y =ᶠ[𝓝 t] y_tail := by
          filter_upwards [Ioi_mem_nhds hgt_hi] with r (hr : t_hi < r)
          simp [y, spliceAt, not_le.mpr hr]
        rw [hy_tl ⟨hgt_hi.le, hmem.2.trans (hs'.mem_Icc _).2⟩]
        exact (hdtail ht_cl).congr_of_eventuallyEq hev
  have hy_bound : ∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ K * |Δ| := fun t ht ↦ by
    rcases le_total t t_lo with h1 | h1
    · rw [hy_pre ⟨ht.1, h1⟩, sub_self, norm_zero]; positivity
    · rcases le_total t t_hi with h2 | h2
      · rw [hy_mid ⟨h1, h2⟩]; exact (hymid_diff t ⟨h1, h2⟩).trans
          ((le_mul_of_one_le_left (by positivity) hexp_ge_one).trans_eq (mul_assoc _ _ _).symm)
      · rw [hy_tl ⟨h2, ht.2⟩]
        have htb := (hytail_bnd y_tail hytail_sol hytail_tube).1 t ⟨h2, ht.2⟩
        have hexp_le : Real.exp (K_lip * (t - t_hi)) ≤ Real.exp (K_lip * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2, ht_hi_0T.1]) hK_lip)
        exact (htb.trans (mul_le_mul hexp_le (hymid_diff t_hi ⟨hlo_hi, le_rfl⟩) (norm_nonneg _)
          (Real.exp_nonneg _))).trans_eq (mul_assoc _ _ _).symm
  have hy_tube : ∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall (x t) ρ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (hy_bound t ht).trans hΔ_rho.le
  have hjump : ‖(y t_hi - x t_hi) - Δ • v₀‖ ≤ 2 * M_loc * Δ ^ 2 := by
    have hspt_mid : s_pt ∈ Icc t_lo t_hi := ⟨min_le_left _ _, le_max_left _ _⟩
    have hlip_both {j : Fin (k + 1)} (hj : j = i.castSucc ∨ j = i.succ) {q : E × ℝ}
        (hq : dist q (x s_pt, s_pt) ≤ R_step * |Δ|) :
        ‖f j q.1 q.2 - f j (x s_pt) s_pt‖ ≤ M_loc * |Δ| := by
      rcases hj with rfl | rfl
      · have hd := hlip₀.dist_le_mul q
          (hball₀ (Metric.mem_ball.mpr (hq.trans_lt (hΔ_ball.trans_le (min_le_left _ _)))))
          (x s_pt, s_pt) (hball₀ (Metric.mem_ball_self hr₀))
        rw [dist_eq_norm] at hd
        exact (hd.trans (mul_le_mul (le_max_left (K₀ : ℝ) (K₁ : ℝ)) hq dist_nonneg
          (le_trans (NNReal.coe_nonneg _) (le_max_left _ _)))).trans_eq (mul_assoc _ _ _).symm
      · have hd := hlip₁.dist_le_mul q
          (hball₁ (Metric.mem_ball.mpr (hq.trans_lt (hΔ_ball.trans_le (min_le_right _ _)))))
          (x s_pt, s_pt) (hball₁ (Metric.mem_ball_self hr₁))
        rw [dist_eq_norm] at hd
        exact (hd.trans (mul_le_mul (le_max_right (K₀ : ℝ) (K₁ : ℝ)) hq dist_nonneg
          (le_trans (NNReal.coe_nonneg _) (le_max_right _ _)))).trans_eq (mul_assoc _ _ _).symm
    have hdist_xy : ∀ τ ∈ Icc t_lo t_hi, dist (x τ, τ) (x s_pt, s_pt) ≤ R_step * |Δ| ∧
        dist (y_mid τ, τ) (x s_pt, s_pt) ≤ R_step * |Δ| := fun τ hτ ↦ by
      have hτ_d : |τ - s_pt| ≤ |Δ| := by
        rw [← hlen, abs_le]; constructor <;> linarith [hτ.1, hτ.2, hspt_mid.1, hspt_mid.2]
      have hx_s := hx_diff_any s_pt τ hspt_mid hτ
      have hy_s : ‖y_mid τ - x s_pt‖ ≤ 3 * M_tube * |Δ| := by
        have htri : ‖y_mid τ - x s_pt‖ ≤ ‖y_mid τ - x τ‖ + ‖x τ - x s_pt‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (y_mid τ - x τ) (x τ - x s_pt)
        linarith [hymid_diff τ hτ]
      have hR1 : M_tube ≤ R_step := (by linarith : M_tube ≤ 3 * M_tube).trans (le_max_left _ _)
      have hR3 : (1 : ℝ) ≤ R_step := le_max_right _ _
      have ht_step : |τ - s_pt| ≤ R_step * |Δ| :=
        hτ_d.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR3 (abs_nonneg Δ))
      rw [Prod.dist_eq, Prod.dist_eq]; simp only [dist_eq_norm, Real.norm_eq_abs]
      exact ⟨max_le (hx_s.trans (mul_le_mul_of_nonneg_right hR1 (abs_nonneg _))) ht_step,
        max_le (hy_s.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) ht_step⟩
    have hj_act_or : j_act = i.castSucc ∨ j_act = i.succ := by
      dsimp only [j_act]; split_ifs <;> simp
    have hj_orig_or : j_orig = i.castSucc ∨ j_orig = i.succ := by
      dsimp only [j_orig]; split_ifs <;> simp
    have hy_thi_int : y t_hi - x t_lo = ∫ τ in t_lo..t_hi, f_mid τ (y_mid τ) := by
      rw [hy_mid ⟨hlo_hi, le_rfl⟩]; exact sub_eq_iff_eq_add'.mpr
        (hf_mid.forwardSol_eq_add_intervalIntegral (x t_lo) t_hi ⟨hlo_hi, le_rfl⟩)
    have hx_thi_int := hx.sub_eq_intervalIntegral_of_integrableOn hs.isOrderedPartition
      hxf_orig_int (hmid_orig ⟨le_rfl, hlo_hi⟩) (hmid_orig ⟨hlo_hi, le_rfl⟩)
    have hym_c : ContinuousOn y_mid (Icc t_lo t_hi) := by
      simpa only [y_mid, uIcc_of_le hlo_hi] using
        (hf_mid.absolutelyContinuousOnInterval_forwardSol (x t_lo)).continuousOn
    have hfmid_int : IntervalIntegrable (fun τ ↦ f_mid τ (y_mid τ)) volume t_lo t_hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_hi).mpr (hf_mid.integrableOn_comp hym_c)
    have hfx_ii : IntervalIntegrable (fun τ ↦ f j_orig (x τ) τ) volume t_lo t_hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_hi).mpr (hxf_orig_int.mono_set hmid_orig)
    have hby : ‖(y t_hi - x t_lo) - (t_hi - t_lo) • f j_act (x s_pt) s_pt‖ ≤ M_loc * Δ ^ 2 := by
      rw [hy_thi_int, ← intervalIntegral.integral_const,
        ← intervalIntegral.integral_sub hfmid_int intervalIntegrable_const]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [uIoc_of_le hlo_hi] at hτ
        simpa only [f_mid, ballRetract_eq_self hρ (hymid_tube τ ⟨hτ.1.le, hτ.2⟩)] using
          hlip_both hj_act_or (hdist_xy τ ⟨hτ.1.le, hτ.2⟩).2).trans
        (by rw [abs_of_nonneg (sub_nonneg.mpr hlo_hi), hlen, mul_assoc, ← sq, sq_abs])
    have hbx : ‖(x t_hi - x t_lo) - (t_hi - t_lo) • f j_orig (x s_pt) s_pt‖ ≤ M_loc * Δ ^ 2 := by
      rw [hx_thi_int, ← intervalIntegral.integral_const,
        ← intervalIntegral.integral_sub hfx_ii intervalIntegrable_const]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [uIoc_of_le hlo_hi] at hτ
        exact hlip_both hj_orig_or (hdist_xy τ ⟨hτ.1.le, hτ.2⟩).1).trans
        (by rw [abs_of_nonneg (sub_nonneg.mpr hlo_hi), hlen, mul_assoc, ← sq, sq_abs])
    have hv_smul : (t_hi - t_lo) • (f j_act (x s_pt) s_pt - f j_orig (x s_pt) s_pt) = Δ • v₀ := by
      dsimp only [t_hi, t_lo, j_act, j_orig, v₀]; split_ifs with hΔ
      · rw [max_eq_right (by linarith), min_eq_left (by linarith), add_sub_cancel_left]
      · rw [max_eq_left (by linarith), min_eq_right (by linarith), sub_add_cancel_left]; module
    have halg : (y t_hi - x t_hi) - Δ • v₀ =
        ((y t_hi - x t_lo) - (t_hi - t_lo) • f j_act (x s_pt) s_pt) -
          ((x t_hi - x t_lo) - (t_hi - t_lo) • f j_orig (x s_pt) s_pt) := by
      rw [← hv_smul]; module
    rw [halg]; exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨y, hs', hy_sol, fun z hz ↦ ?_, hy_pre, hy_bound, hy_tube, hjump⟩
  have hz_pre : EqOn z x (Icc 0 t_lo) :=
    (huniq_pre (by simp [hρ]) z
      ((hpre_eq z).mpr (hmin_eq ▸ (clampRight_sol hz hs'.isOrderedPartition ht_lo_0T).2))).trans
      (huniq_pre (by simp [hρ]) x ((hpre_eq x).mpr hx_pre)).symm
  have hz_mid_tube : ∀ t ∈ Icc t_lo t_hi, z t ∈ Metric.closedBall (x t) ρ := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨t₁, ht₁, ht₁_out⟩
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at ht₁_out
    let d : ℝ → ℝ := fun t ↦ ‖z t - x t‖
    have hd_c : ContinuousOn d (Icc t_lo t₁) :=
      (((hz.continuousOn hs'.isOrderedPartition).sub
        (hx.continuousOn hs.isOrderedPartition)).norm).mono
        (Icc_subset_Icc ht_lo_0T.1 (ht₁.2.trans ht_hi_0T.2))
    let S : Set ℝ := Icc t_lo t₁ ∩ d ⁻¹' Ici ρ
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hd_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    let tstar := sInf S
    have hts : tstar ∈ S := hS_comp.sInf_mem ⟨t₁, ⟨ht₁.1, le_rfl⟩, ht₁_out.le⟩
    have hlo_ts : t_lo < tstar := hts.1.1.lt_of_ne' fun heq ↦ by
      have h0 : d t_lo = 0 := by simp [d, hz_pre ⟨ht_lo_0T.1, le_rfl⟩]
      have hge : ρ ≤ d t_lo := heq ▸ hts.2; linarith
    have hz_ts_tube : ∀ t ∈ Icc t_lo tstar, z t ∈ Metric.closedBall (x t) ρ := by
      have hcl : IsClosed (Icc t_lo t₁ ∩ d ⁻¹' Iic ρ) :=
        hd_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub : Icc t_lo tstar ⊆ Icc t_lo t₁ ∩ d ⁻¹' Iic ρ := by
        rw [← closure_Ico hlo_ts.ne]
        refine closure_minimal (fun t ht ↦ ⟨⟨ht.1, ht.2.le.trans hts.1.2⟩, ?_⟩) hcl
        simp only [mem_preimage, mem_Iic]; by_contra hgt; push Not at hgt
        exact ht.2.not_ge (csInf_le hS_comp.bddBelow ⟨⟨ht.1, ht.2.le.trans hts.1.2⟩, hgt.le⟩)
      intro t ht; rw [Metric.mem_closedBall, dist_eq_norm]; exact (hsub ht).2
    have hsub_ts : Icc t_lo tstar ⊆ Icc (s' j_act.castSucc) (s' j_act.succ) :=
      (Icc_subset_Icc_right (hts.1.2.trans ht₁.2)).trans hmid_s'
    have hzf_int : IntegrableOn (fun τ ↦ f j_act (z τ) τ) (Icc t_lo tstar) :=
      ((hf_cont j_act).comp (((hz.continuousOn hs'.isOrderedPartition).mono
        (Icc_subset_Icc ht_lo_0T.1 ((hts.1.2.trans ht₁.2).trans ht_hi_0T.2))).prodMk
        continuousOn_id) fun τ hτ ↦ mem_stateTube_iff.mpr
          ⟨hmid_ext ⟨hτ.1, hτ.2.trans (hts.1.2.trans ht₁.2)⟩, hz_ts_tube τ hτ⟩).integrableOn_Icc
    have hz_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hlo_ts.le hzf_int).mp
      ⟨(hz.absolutelyContinuousOnInterval_subinterval hs'.isOrderedPartition j_act).mono
        (by rw [uIcc_of_le hlo_ts.le, uIcc_of_le (hs'.castSucc_le_succ j_act)]; exact hsub_ts),
        ae_restrict_of_ae_restrict_of_subset hsub_ts (hz.ae_hasDerivAt_subinterval j_act)⟩
      tstar ⟨hlo_ts.le, le_rfl⟩
    have hz_diff : ‖z tstar - x t_lo‖ ≤ M_tube * |Δ| := by
      rw [← hz_pre ⟨ht_lo_0T.1, le_rfl⟩, hz_int, add_sub_cancel_left]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [uIoc_of_le hlo_ts.le] at hτ
        exact hf_bdd j_act (z τ, τ) (mem_stateTube_iff.mpr
          ⟨hmid_ext ⟨hτ.1.le, hτ.2.trans (hts.1.2.trans ht₁.2)⟩,
            hz_ts_tube τ ⟨hτ.1.le, hτ.2⟩⟩)).trans
        (by rw [abs_of_nonneg (sub_nonneg.mpr hlo_ts.le), ← hlen]
            exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hts.1.2.trans ht₁.2) t_lo) hM_tube)
    have htri : ‖z tstar - x tstar‖ ≤ ‖z tstar - x t_lo‖ + ‖x tstar - x t_lo‖ := by
      simpa only [sub_sub_sub_cancel_right, norm_sub_rev (x t_lo) (x tstar)] using
        norm_sub_le (z tstar - x t_lo) (x tstar - x t_lo)
    have hx_ts_le := hx_diff_any t_lo tstar ⟨le_rfl, hlo_hi⟩ ⟨hlo_ts.le, hts.1.2.trans ht₁.2⟩
    have hsum_ts : ‖z tstar - x t_lo‖ + ‖x tstar - x t_lo‖ ≤ 2 * M_tube * |Δ| := by linarith
    have hlt_rho : ‖z tstar - x tstar‖ < ρ :=
      ((htri.trans hsum_ts).trans ((le_mul_of_one_le_left (by positivity) hexp_ge_one).trans_eq
        (mul_assoc _ _ _).symm)).trans_lt hΔ_rho
    have hge_rho : ρ ≤ ‖z tstar - x tstar‖ := hts.2; linarith
  have hz_mid : EqOn z y_mid (Icc t_lo t_hi) := by
    have hz_c := (hz.continuousOn hs'.isOrderedPartition).mono
      (Icc_subset_Icc ht_lo_0T.1 ht_hi_0T.2)
    have hz_ae : ∀ᵐ τ ∂volume.restrict (Icc t_lo t_hi), HasDerivAt z (f_mid τ (z τ)) τ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_restrict_of_ae_restrict_of_subset hmid_s' (hz.ae_hasDerivAt_subinterval j_act))]
        with τ hτ hmem
      simpa only [f_mid, ballRetract_eq_self hρ (hz_mid_tube τ hmem)] using hτ hmem
    have hz_sol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hlo_hi (hf_mid.integrableOn_comp hz_c)).mp
      ⟨(hz.absolutelyContinuousOnInterval_subinterval hs'.isOrderedPartition j_act).mono
        (by rw [uIcc_of_le hlo_hi, uIcc_of_le (hs'.castSucc_le_succ j_act)]; exact hmid_s'), hz_ae⟩
    exact hf_mid.eqOn_forwardSol_of_eq_add_intervalIntegral hz_c fun t ht ↦
      hz_pre ⟨ht_lo_0T.1, le_rfl⟩ ▸ hz_sol t ht
  have hz_tail : EqOn z y_tail (Icc t_hi T) := by
    have hz_cl := hz.clampSchedule hs'.isOrderedPartition ht_hi_0T
    rw [clampSchedule_max_perturbSwitch s i Δ, hz_mid ⟨hlo_hi, le_rfl⟩] at hz_cl
    exact hytail_uniq htail_strict z hz_cl
  intro t ht; rcases le_total t t_lo with h1 | h1
  · rw [hy_pre ⟨ht.1, h1⟩]; exact hz_pre ⟨ht.1, h1⟩
  · rcases le_total t t_hi with h2 | h2
    · rw [hy_mid ⟨h1, h2⟩]; exact hz_mid ⟨h1, h2⟩
    · rw [hy_tl ⟨h2, ht.2⟩]; exact hz_tail ⟨h2, ht.2⟩

/-- **Perturbed switched IVP existence, `[0, T]` uniqueness, prefix agreement, and stability.** -/
theorem eventually_exists_perturbedSwitchedIVPSol [CompleteSpace E] {k : ℕ} {T : ℝ}
    {s : Fin (k + 2) → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x)
    (hreg : HasStateRegularity s f x) (i : Fin k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Δ in 𝓝 0, ∃ y : ℝ → E, IsSwitchedIVPSol (perturbSwitch s i Δ) f x₀ y ∧
      (∀ z : ℝ → E, IsSwitchedIVPSol (perturbSwitch s i Δ) f x₀ z → EqOn z y (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 (min (s i.castSucc.succ) (s i.castSucc.succ + Δ)), y t = x t) ∧
      (∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ K * |Δ|) := by
  obtain ⟨ρ, L, s_minus, s_plus, hρ, hL, hb, hcd, hlip⟩ := hasStateRegularity_iff.mp hreg
  obtain ⟨K_lip, M_tube, hK_lip, hM_tube, hf_cont, _, _, hf_lip, hf_bdd⟩ :=
    exists_uniform_tube_bounds hs hx hρ hL hb hcd hlip
  obtain ⟨K, _, hK, _, hev⟩ :=
    exists_perturbedSwitchedIVPSol_and_jump hs hx hρ hK_lip hM_tube hb hcd hf_cont hf_lip hf_bdd i
  exact ⟨K, hK, hev.mono fun _ ⟨y, _, hy, huniq, hpre, hbnd, _, _⟩ ↦ ⟨y, hy, huniq, hpre, hbnd⟩⟩

/-- Canonical trajectory map selecting a solution of `IsSwitchedIVPSol s' f x₀` when one exists. -/
noncomputable def switchedTrajectory {k : ℕ} (f : Fin (k + 1) → E → ℝ → E) (x₀ : E)
    (s' : Fin (k + 2) → ℝ) : ℝ → E :=
  @dite _ (∃ y, IsSwitchedIVPSol s' f x₀ y) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ x₀)

/-- Definitional unfolding of `switchedTrajectory`. -/
theorem switchedTrajectory_def {k : ℕ} (f : Fin (k + 1) → E → ℝ → E) (x₀ : E)
    (s' : Fin (k + 2) → ℝ) : switchedTrajectory f x₀ s' = @dite _ (∃ y, IsSwitchedIVPSol s' f x₀ y)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ x₀) := by rfl

/-- Whenever `IsSwitchedIVPSol s' f x₀` admits a solution, `switchedTrajectory f x₀ s'` is one. -/
theorem isSwitchedIVPSol_switchedTrajectory {k : ℕ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E}
    {s' : Fin (k + 2) → ℝ} (h : ∃ y, IsSwitchedIVPSol s' f x₀ y) :
    IsSwitchedIVPSol s' f x₀ (switchedTrajectory f x₀ s') := by
  rw [switchedTrajectory_def]; split_ifs; exact Classical.choose_spec h

/-- Fallback value of `switchedTrajectory f x₀ s'` when no solution exists. -/
theorem switchedTrajectory_of_not_exists {k : ℕ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E}
    {s' : Fin (k + 2) → ℝ} (h : ¬ ∃ y, IsSwitchedIVPSol s' f x₀ y) :
    switchedTrajectory f x₀ s' = fun _ ↦ x₀ := by rw [switchedTrajectory_def]; split_ifs; rfl

/-- Uniqueness transfer for `switchedTrajectory f x₀ s'` on `S`. -/
theorem switchedTrajectory_eqOn_of_unique {k : ℕ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E}
    {s' : Fin (k + 2) → ℝ} {x : ℝ → E} {S : Set ℝ} (hx : IsSwitchedIVPSol s' f x₀ x)
    (huniq : ∀ z, IsSwitchedIVPSol s' f x₀ z → EqOn z x S) :
    EqOn (switchedTrajectory f x₀ s') x S := huniq _ (isSwitchedIVPSol_switchedTrajectory ⟨x, hx⟩)

/-- Pointwise evaluation of `switchedTrajectory f x₀ s'` at `t ∈ S` under uniqueness on `S`. -/
theorem switchedTrajectory_eval_eq_of_unique {k : ℕ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E}
    {s' : Fin (k + 2) → ℝ} {x : ℝ → E} {S : Set ℝ} {t : ℝ} (hx : IsSwitchedIVPSol s' f x₀ x)
    (huniq : ∀ z, IsSwitchedIVPSol s' f x₀ z → EqOn z x S) (ht : t ∈ S) :
    switchedTrajectory f x₀ s' t = x t := switchedTrajectory_eqOn_of_unique hx huniq ht

/-- Eventually `switchedTrajectory f x₀ (perturbSwitch s i Δ)` solves the perturbed IVP. -/
theorem eventually_isSwitchedIVPSol_switchedTrajectory_perturbSwitch [CompleteSpace E] {k : ℕ}
    {T : ℝ} {s : Fin (k + 2) → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}
    (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x)
    (hreg : HasStateRegularity s f x) (i : Fin k) :
    ∀ᶠ Δ in 𝓝 0, IsSwitchedIVPSol (perturbSwitch s i Δ) f x₀
      (switchedTrajectory f x₀ (perturbSwitch s i Δ)) := by
  obtain ⟨_, _, hev⟩ := eventually_exists_perturbedSwitchedIVPSol hs hx hreg i
  filter_upwards [hev] with Δ ⟨y, hy, _, _, _⟩; exact isSwitchedIVPSol_switchedTrajectory ⟨y, hy⟩

end PerturbedStability

end Papers.arxiv_2011_10022
