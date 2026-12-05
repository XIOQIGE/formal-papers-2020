module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Zhang, Yong Zeng, Rui Zhang,
   "Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization",
   arXiv:2002.09849 (v1), https://arxiv.org/abs/2002.09849. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09849.TimeSharingDuality

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Antenna UAV Data Harvesting: Omitted Power Constraint in (P2.1) and Sharp Repair

Formalization of Section III-C (eqs. (32a)–(32c)) of *Multi-Antenna UAV Data Harvesting: Joint
Trajectory and Communication Optimization* by Jingwei Zhang, Yong Zeng, and Rui Zhang
(`arXiv:2002.09849v1`).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `repaired_p21_optimal_gives_timeSharing_optimal`: dual-optimal modes + `IsFeasibleRepairedP21`
  + complementary slackness certify global optimality for time-sharing `(P2)`.
- `p21_omitted_power_counterexample`: genuine `K = 2, Ω = 3, T = 1, P̄ = 1` instance with
  non-colocated sensors where three modes tie globally at `(λ*, μ*) = ((1/2, 1/2), (1/2, 1/2))`,
  literal `(P2.1)` selects an optimal schedule violating average power, and repaired `(P2.1)`
  attains the strictly lower true time-sharing optimum.

## Formalization notes

- `paper.tex:535–539`, eqs. `(32a)–(32c)` (`(P2.1)`): omits the per-sensor average transmit power
  constraint `(1 / T) ∑_ω τ_ω p*_{k,ω} ≤ P̄`; disproved on a genuine 3-mode KKT tie in
  `p21_omitted_power_counterexample` and repaired in
  `repaired_p21_optimal_gives_timeSharing_optimal`.
-/

public section

namespace Papers.arxiv_2002_09849

open scoped BigOperators

/-- Repaired `(P2.1)` optimality theorem: when every candidate hovering mode `ω` maximizes the
single-slot Lagrangian at `(λ*, μ*)`, any feasible solution `(τ, r)` of `IsFeasibleRepairedP21`
satisfying complementary slackness attains `slotDualBound` and induces a globally optimal
time-sharing `(P2)` solution. -/
theorem repaired_p21_optimal_gives_timeSharing_optimal {K Ω : ℕ} {M : ℕ}
    {γ₀ α z Pbar T : ℝ} (hT : 0 < T) (d : Fin K → PlanePos)
    (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ)
    (hmodes : ∀ ω : Fin Ω, IsValidHoverMode M (a ω) (p ω))
    {lamStar muStar : Fin K → ℝ} (hsum : ∑ k : Fin K, lamStar k = 1)
    (hlam : ∀ k : Fin K, 0 ≤ lamStar k) (hmu : ∀ k : Fin K, 0 ≤ muStar k)
    (hdual : ∀ ω : Fin Ω, ∀ (q₀ : PlanePos) (a₀ p₀ : Fin K → ℝ), IsValidHoverMode M a₀ p₀ →
      slotLagrangian M γ₀ α z Pbar d q₀ a₀ p₀ lamStar muStar ≤
        slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lamStar muStar)
    {τ : Fin Ω → ℝ} {r : ℝ}
    (hrep : IsFeasibleRepairedP21 T Pbar
      (fun k ω ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k)
      (fun k ω ↦ p ω k) τ r)
    (hcs_rate : ∀ k : Fin K,
      lamStar k * ((1 / T) * ∑ ω : Fin Ω, τ ω *
        stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k - r) = 0)
    (hcs_pow : ∀ k : Fin K,
      muStar k * (Pbar - (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k) = 0) :
    r = slotDualBound M γ₀ α z Pbar d lamStar muStar ∧
      IsOptimalTimeSharingP2 M γ₀ α z Pbar T d q a p τ r := by
  rw [isFeasibleRepairedP21_def, isFeasibleP21_def] at hrep
  have hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r := by
    rw [isFeasibleTimeSharingP2_def]
    refine ⟨hmodes, hrep.1.2.2, hrep.1.2.1, fun k ↦ ?_, fun k ↦ ?_⟩
    · simpa only [mul_comm] using hrep.1.1 k
    · simpa only [mul_comm] using hrep.2 k
  exact timeSharing_optimal_of_saddle hT hts hsum hlam hmu (fun ω _ ↦ hdual ω) hcs_rate hcs_pow

private noncomputable def wfGain1 (C : ℝ) : ℝ :=
  max 0 (Real.logb 2 (C / Real.log 2)) - max 0 (1 / Real.log 2 - 1 / C)

private noncomputable def wfOptGain1 (C : ℝ) : ℝ :=
  Real.logb 2 (C / Real.log 2) - (1 / Real.log 2 - 1 / C)

private theorem wfGain1_eq_wfOptGain1 {C : ℝ} (hC : Real.log 2 ≤ C) :
    wfGain1 C = wfOptGain1 C := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [wfGain1, wfOptGain1, max_eq_right (Real.logb_nonneg one_lt_two ((one_le_div hlog2).mpr hC)),
    max_eq_right (sub_nonneg.mpr (one_div_le_one_div_of_le hlog2 hC))]

private theorem wfGain1_upper {C p : ℝ} (hC : 0 < C) (hp : 0 ≤ p) :
    Real.logb 2 (1 + C * p) - p ≤ wfGain1 C := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hC_le : C ≤ Real.log 2
  · have hp0 : max 0 (1 / Real.log 2 - 1 / C) = 0 :=
      max_eq_left (sub_nonpos.mpr (one_div_le_one_div_of_le hC hC_le))
    have hlogb0 : Real.logb 2 (C / Real.log 2) ≤ 0 :=
      Real.logb_nonpos one_lt_two (div_pos hC hlog2).le ((div_le_one hlog2).mpr hC_le)
    rw [wfGain1, max_eq_left hlogb0, hp0, sub_zero]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + C * p)
    have hdiv := div_le_div_of_nonneg_right hlog hlog2.le
    have hCp_le : (C / Real.log 2) * p ≤ p :=
      (mul_le_mul_of_nonneg_right ((div_le_one hlog2).mpr hC_le) hp).trans (one_mul p).le
    rw [Real.logb]
    linarith [show (1 + C * p - 1) / Real.log 2 = (C / Real.log 2) * p by ring]
  · push Not at hC_le
    rw [wfGain1_eq_wfOptGain1 hC_le.le, wfOptGain1]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + C * p) / (C / Real.log 2))
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    have hmul := div_le_div_of_nonneg_right hlog hlog2.le
    have hrhs : ((1 + C * p) / (C / Real.log 2) - 1) / Real.log 2 =
        p - (1 / Real.log 2 - 1 / C) := by
      field_simp [hlog2.ne', hC.ne']; ring
    rw [hrhs, sub_div] at hmul
    rw [Real.logb, Real.logb]; linarith

private theorem wfGain1_eq_at_opt {C : ℝ} (hC : Real.log 2 ≤ C) :
    Real.logb 2 (1 + C * (1 / Real.log 2 - 1 / C)) - (1 / Real.log 2 - 1 / C) = wfGain1 C := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCpos : 0 < C := lt_of_lt_of_le hlog2 hC
  have hsnr : 1 + C * (1 / Real.log 2 - 1 / C) = C / Real.log 2 := by
    field_simp [hlog2.ne', hCpos.ne']; ring
  rw [wfGain1_eq_wfOptGain1 hC, wfOptGain1, hsnr]

private theorem wfGain1_mono {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hle : C₁ ≤ C₂) :
    wfGain1 C₁ ≤ wfGain1 C₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hle
  let p₁ : ℝ := max 0 (1 / Real.log 2 - 1 / C₁)
  have hp₁_nn : 0 ≤ p₁ := le_max_left _ _
  have hat₁ : Real.logb 2 (1 + C₁ * p₁) - p₁ = wfGain1 C₁ := by
    by_cases hC_le : C₁ ≤ Real.log 2
    · have hp0 : p₁ = 0 :=
        max_eq_left (sub_nonpos.mpr ((one_div_le_one_div hlog2 hC₁).mpr hC_le))
      have hlogb0 : Real.logb 2 (C₁ / Real.log 2) ≤ 0 :=
        Real.logb_nonpos one_lt_two (div_pos hC₁ hlog2).le ((div_le_one hlog2).mpr hC_le)
      change Real.logb 2 (1 + C₁ * p₁) - p₁ = max 0 (Real.logb 2 (C₁ / Real.log 2)) - p₁
      rw [hp0, max_eq_left hlogb0]; simp
    · push Not at hC_le
      have hp1 : p₁ = 1 / Real.log 2 - 1 / C₁ :=
        max_eq_right (sub_nonneg.mpr ((one_div_le_one_div hC₁ hlog2).mpr hC_le.le))
      rw [hp1, wfGain1_eq_at_opt hC_le.le]
  have hmono_pt : Real.logb 2 (1 + C₁ * p₁) - p₁ ≤ Real.logb 2 (1 + C₂ * p₁) - p₁ := by
    have h1 : 1 + C₁ * p₁ ≤ 1 + C₂ * p₁ := by nlinarith
    linarith [Real.logb_le_logb_of_le one_lt_two (by positivity : 0 < 1 + C₁ * p₁) h1]
  exact le_trans (le_trans hat₁.ge hmono_pt) (wfGain1_upper hC₂ hp₁_nn)

private theorem exists_three_mode_tie_param :
    ∃ uStar : ℝ, 4 < uStar ∧ uStar < 16 ∧
      2 * wfGain1 (uStar * Real.log 2) = wfGain1 ((303 / 100) * uStar * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (70 / 100 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  let g : ℝ → ℝ := fun u ↦ 2 * wfGain1 (u * Real.log 2) - wfGain1 ((303 / 100) * u * Real.log 2)
  have hwf_cont : ∀ c : ℝ, 0 < c →
      ContinuousOn (fun u : ℝ ↦ wfGain1 (c * u * Real.log 2)) (Set.Icc 4 16) := by
    intro c hc
    have hmul_ne : ∀ u ∈ Set.Icc (4 : ℝ) 16, c * u * Real.log 2 ≠ 0 := fun u hu ↦
      mul_ne_zero (mul_ne_zero hc.ne' (by linarith [hu.1])) hlog2_pos.ne'
    refine ContinuousOn.sub ?_ ?_
    · change ContinuousOn (fun u ↦ (0 : ℝ) ⊔ Real.logb 2 (c * u * Real.log 2 / Real.log 2)) _
      refine continuousOn_const.sup (Real.continuousOn_logb.comp ?_ ?_)
      · exact ((continuousOn_const.mul continuousOn_id).mul continuousOn_const).div_const _
      · intro u hu; exact div_ne_zero (hmul_ne u hu) hlog2_pos.ne'
    · change ContinuousOn (fun u ↦ (0 : ℝ) ⊔ (1 / Real.log 2 - 1 / (c * u * Real.log 2))) _
      refine continuousOn_const.sup (continuousOn_const.sub ?_)
      exact continuousOn_const.div ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
        hmul_ne
  have hg_cont : ContinuousOn g (Set.Icc 4 16) := by
    have h1 : ContinuousOn (fun u ↦ 2 * wfGain1 (u * Real.log 2)) (Set.Icc 4 16) := by
      simpa only [one_mul] using (hwf_cont 1 zero_lt_one).const_mul 2
    exact h1.sub (hwf_cont (303 / 100) (by norm_num))
  have hg4 : g 4 < 0 := by
    have heq : g 4 = Real.logb 2 (400 / 303) - (353 / 606 : ℝ) / Real.log 2 := by
      dsimp [g]
      rw [wfGain1_eq_wfOptGain1 (by linarith), wfGain1_eq_wfOptGain1 (by linarith),
        wfOptGain1, wfOptGain1]
      rw [show 4 * Real.log 2 / Real.log 2 = 4 by field_simp [hlog2_pos.ne'],
        show (303 / 100 : ℝ) * 4 * Real.log 2 / Real.log 2 = 303 / 25 by
          field_simp [hlog2_pos.ne']; ring]
      have hsq : ((2 : ℕ) : ℝ) * Real.logb 2 4 = Real.logb 2 (4 ^ (2 : ℕ)) :=
        (Real.logb_pow 2 4 2).symm
      norm_num at hsq
      have hlogb_sub : 2 * Real.logb 2 4 - Real.logb 2 (303 / 25) = Real.logb 2 (400 / 303) := by
        rw [hsq, ← Real.logb_div (by norm_num) (by norm_num)]; norm_num
      have hp_sub : 2 * (1 / Real.log 2 - 1 / (4 * Real.log 2)) -
          (1 / Real.log 2 - 1 / ((303 / 100) * 4 * Real.log 2)) =
          (353 / 606 : ℝ) / Real.log 2 := by field_simp [hlog2_pos.ne']; ring
      linarith
    have hlogb_lt : Real.logb 2 (400 / 303) < 1 / 2 := by
      have h2 := Real.logb_lt_logb one_lt_two (by positivity : (0 : ℝ) < (400 / 303) ^ (2 : ℕ))
        (by norm_num : ((400 / 303 : ℝ) ^ (2 : ℕ)) < 2)
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h2; norm_num at h2; linarith
    have hfrac_gt : (1 / 2 : ℝ) < (353 / 606 : ℝ) / Real.log 2 := by
      rw [lt_div_iff₀ hlog2_pos]; linarith
    linarith
  have hg16 : 0 < g 16 := by
    have heq : g 16 = Real.logb 2 (1600 / 303) - (2171 / 2424 : ℝ) / Real.log 2 := by
      dsimp [g]
      rw [wfGain1_eq_wfOptGain1 (by linarith), wfGain1_eq_wfOptGain1 (by linarith),
        wfOptGain1, wfOptGain1]
      rw [show 16 * Real.log 2 / Real.log 2 = 16 by field_simp [hlog2_pos.ne'],
        show (303 / 100 : ℝ) * 16 * Real.log 2 / Real.log 2 = 1212 / 25 by
          field_simp [hlog2_pos.ne']; ring]
      have hsq : ((2 : ℕ) : ℝ) * Real.logb 2 16 = Real.logb 2 (16 ^ (2 : ℕ)) :=
        (Real.logb_pow 2 16 2).symm
      norm_num at hsq
      have hlogb_sub : 2 * Real.logb 2 16 - Real.logb 2 (1212 / 25) =
          Real.logb 2 (1600 / 303) := by
        rw [hsq, ← Real.logb_div (by norm_num) (by norm_num)]; norm_num
      have hp_sub : 2 * (1 / Real.log 2 - 1 / (16 * Real.log 2)) -
          (1 / Real.log 2 - 1 / ((303 / 100) * 16 * Real.log 2)) =
          (2171 / 2424 : ℝ) / Real.log 2 := by field_simp [hlog2_pos.ne']; ring
      linarith
    have hlogb_gt : (2 : ℝ) < Real.logb 2 (1600 / 303) := by
      have h2 := Real.logb_lt_logb one_lt_two (by norm_num)
        (by norm_num : (2 ^ (2 : ℕ) : ℝ) < 1600 / 303)
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h2; norm_num at h2; linarith
    have hfrac_lt : (2171 / 2424 : ℝ) / Real.log 2 < 2 := by
      rw [div_lt_iff₀ hlog2_pos]; linarith
    linarith
  obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 16) hg_cont
    ⟨hg4.le, hg16.le⟩
  exact ⟨u, lt_of_le_of_ne huIcc.1 fun h ↦ by linarith [h ▸ hu_eq],
    lt_of_le_of_ne huIcc.2 fun h ↦ by linarith [h ▸ hu_eq], sub_eq_zero.mp hu_eq⟩

private theorem symmetric_two_sensor_lagrangian_le {γ₀ x : ℝ}
    (hγ_lb : (101 / 100 : ℝ) * 4 * Real.log 2 < γ₀) :
    wfGain1 (γ₀ / (1 + (x + 1 / 10) ^ 2)) + wfGain1 (γ₀ / (1 + (x - 1 / 10) ^ 2)) ≤
      2 * wfGain1 (γ₀ / (1 + (1 / 10 : ℝ) ^ 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_pos : 0 < γ₀ := lt_trans (by positivity) hγ_lb
  let L : ℝ := 1 / 10
  by_cases hx : (2 / 10 : ℝ) ≤ |x|
  · have hsq : L ^ 2 ≤ (x + L) ^ 2 ∧ L ^ 2 ≤ (x - L) ^ 2 := by
      rcases le_abs.mp hx with hx1 | hx2
      · constructor <;> (dsimp [L]; nlinarith)
      · constructor <;> (dsimp [L]; nlinarith)
    have ha := wfGain1_mono (div_pos hγ_pos (by positivity : 0 < 1 + (x + L) ^ 2))
      (div_le_div_of_nonneg_left hγ_pos.le (by positivity : 0 < 1 + L ^ 2) (by linarith [hsq.1]))
    have hb := wfGain1_mono (div_pos hγ_pos (by positivity : 0 < 1 + (x - L) ^ 2))
      (div_le_div_of_nonneg_left hγ_pos.le (by positivity : 0 < 1 + L ^ 2) (by linarith [hsq.2]))
    dsimp [L] at ha hb; linarith
  · push Not at hx
    have hx_bd : -(2 / 10 : ℝ) < x ∧ x < 2 / 10 := abs_lt.mp hx
    have hxa_sq : (x + L) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> dsimp [L] <;> linarith
    have hxb_sq : (x - L) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> dsimp [L] <;> linarith
    have hCa : Real.log 2 ≤ γ₀ / (1 + (x + L) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; dsimp [L] at *; nlinarith
    have hCb : Real.log 2 ≤ γ₀ / (1 + (x - L) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; dsimp [L] at *; nlinarith
    have hC0 : Real.log 2 ≤ γ₀ / (1 + L ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; dsimp [L] at *; nlinarith
    rw [wfGain1_eq_wfOptGain1 hCa, wfGain1_eq_wfOptGain1 hCb, wfGain1_eq_wfOptGain1 hC0,
      wfOptGain1, wfOptGain1, wfOptGain1]
    let A : ℝ := (1 + L ^ 2) ^ 2
    let B : ℝ := (1 + (x + L) ^ 2) * (1 + (x - L) ^ 2)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hB_le : B ≤ (109 / 100 : ℝ) ^ 2 := by
      dsimp [B]
      have h1 : 1 + (x + L) ^ 2 ≤ 109 / 100 := by linarith
      have h2 : 1 + (x - L) ^ 2 ≤ 109 / 100 := by linarith
      nlinarith [show 0 ≤ 1 + (x + L) ^ 2 by positivity, show 0 ≤ 1 + (x - L) ^ 2 by positivity]
    have hB_sub_A : B - A = x ^ 2 * (2 - 2 * L ^ 2 + x ^ 2) := by dsimp [A, B, L]; ring
    have hlog_ineq : Real.log (A / B) ≤ -((198 / 100 : ℝ) * x ^ 2 / (109 / 100 : ℝ) ^ 2) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hA_pos hB_pos)
      have h2 : A / B - 1 = -(B - A) / B := by field_simp [hB_pos.ne']; ring
      rw [h2, hB_sub_A, neg_div] at h1
      have hnum_ge : (198 / 100 : ℝ) * x ^ 2 ≤ x ^ 2 * (2 - 2 * L ^ 2 + x ^ 2) := by
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have hf : (198 / 100 : ℝ) ≤ 2 - 2 * L ^ 2 + x ^ 2 := by dsimp [L]; nlinarith
        nlinarith
      have hdiv_le : (198 / 100 : ℝ) * x ^ 2 / (109 / 100 : ℝ) ^ 2 ≤
          x ^ 2 * (2 - 2 * L ^ 2 + x ^ 2) / B :=
        le_trans (div_le_div_of_nonneg_right hnum_ge (by positivity))
          (div_le_div_of_nonneg_left (by positivity) hB_pos hB_le)
      linarith
    have hAB_log : Real.log (A / B) =
        2 * Real.log (1 + L ^ 2) - Real.log (1 + (x + L) ^ 2) - Real.log (1 + (x - L) ^ 2) := by
      rw [Real.log_div hA_pos.ne' hB_pos.ne']
      dsimp [A, B]
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)]
      norm_num; ring
    have hlogb_diff :
        Real.logb 2 (γ₀ / (1 + (x + L) ^ 2) / Real.log 2) +
          Real.logb 2 (γ₀ / (1 + (x - L) ^ 2) / Real.log 2) -
          2 * Real.logb 2 (γ₀ / (1 + L ^ 2) / Real.log 2) =
          Real.log (A / B) / Real.log 2 := by
      rw [Real.logb, Real.logb, Real.logb]
      have hd : ∀ t : ℝ, 0 < 1 + t → Real.log (γ₀ / (1 + t) / Real.log 2) =
          Real.log (γ₀ / Real.log 2) - Real.log (1 + t) := fun t ht ↦ by
        rw [show γ₀ / (1 + t) / Real.log 2 = (γ₀ / Real.log 2) / (1 + t) by ring,
          Real.log_div (by positivity) ht.ne']
      rw [hd _ (by positivity), hd _ (by positivity), hd _ (by positivity), hAB_log]
      ring
    have hpow_diff :
        -(1 / Real.log 2 - 1 / (γ₀ / (1 + (x + L) ^ 2))) -
          (1 / Real.log 2 - 1 / (γ₀ / (1 + (x - L) ^ 2))) +
          2 * (1 / Real.log 2 - 1 / (γ₀ / (1 + L ^ 2))) = 2 * x ^ 2 / γ₀ := by
      field_simp [hγ_pos.ne', hlog2_pos.ne']; ring
    have hquad_bd : 2 * x ^ 2 / γ₀ ≤ 2 * x ^ 2 / ((101 / 100 : ℝ) * 4 * Real.log 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hγ_lb.le
    have hcomb : Real.log (A / B) / Real.log 2 + 2 * x ^ 2 / γ₀ ≤ 0 := by
      have h1 := div_le_div_of_nonneg_right hlog_ineq hlog2_pos.le
      have h2 : (-(198 / 100 : ℝ) / (109 / 100 : ℝ) ^ 2 + 2 / ((101 / 100 : ℝ) * 4)) *
          (x ^ 2 / Real.log 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by norm_num) (div_nonneg (sq_nonneg x) hlog2_pos.le)
      linarith [show -((198 / 100 : ℝ) * x ^ 2 / (109 / 100 : ℝ) ^ 2) / Real.log 2 +
          2 * x ^ 2 / ((101 / 100 : ℝ) * 4 * Real.log 2) =
        (-(198 / 100 : ℝ) / (109 / 100 : ℝ) ^ 2 + 2 / ((101 / 100 : ℝ) * 4)) *
          (x ^ 2 / Real.log 2) by ring]
    linarith

private theorem slotLagrangian_two_le (γ₀ Pbar : ℝ) (d : Fin 2 → PlanePos)
    (q₀ : PlanePos) {a₀ p₀ : Fin 2 → ℝ} (hv : IsValidHoverMode 3 a₀ p₀)
    (C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (h0 : stationarySlotRate 3 γ₀ 2 1 d q₀ a₀ p₀ 0 ≤ Real.logb 2 (1 + C₀ * p₀ 0))
    (h1 : stationarySlotRate 3 γ₀ 2 1 d q₀ a₀ p₀ 1 ≤ Real.logb 2 (1 + C₁ * p₀ 1)) :
    slotLagrangian 3 γ₀ 2 1 Pbar d q₀ a₀ p₀ ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] ≤
      Pbar + (1 / 2) * (wfGain1 C₀ + wfGain1 C₁) := by
  rw [isValidHoverMode_def] at hv
  rw [slotLagrangian_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hw0 := wfGain1_upper hC₀ (hv.2.2 0)
  have hw1 := wfGain1_upper hC₁ (hv.2.2 1)
  linarith

private theorem p21_ex_slotLagrangian_le {γ₀ C₁ C₂ : ℝ} {d : Fin 2 → PlanePos}
    (hd0_coord : (d 0) 0 = -(1 / 10 : ℝ) ∧ (d 0) 1 = 0)
    (hd1_coord : (d 1) 0 = (1 / 10 : ℝ) ∧ (d 1) 1 = 0)
    (hγ_lb : (101 / 100 : ℝ) * 4 * Real.log 2 < γ₀)
    (hC₁_def : C₁ = 3 * γ₀) (hC₂_def : C₂ = γ₀ / (1 + (1 / 10 : ℝ) ^ 2))
    (hC₁_pos : 0 < C₁) (hwfC₂_pos : 0 < wfGain1 C₂)
    (htie' : 2 * wfGain1 C₂ = wfGain1 C₁)
    (q₀ : PlanePos) (a₀ p₀ : Fin 2 → ℝ) (hv₀ : IsValidHoverMode 3 a₀ p₀) :
    slotLagrangian 3 γ₀ 2 1 1 d q₀ a₀ p₀ ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] ≤ 1 + wfGain1 C₂ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_pos : 0 < γ₀ := lt_trans (by positivity) hγ_lb
  have hv₀' := hv₀
  rw [isValidHoverMode_def] at hv₀'
  rcases hv₀' with ⟨_, ha01, hp0⟩
  have hact_cases : (a₀ 0 = 0 ∧ a₀ 1 = 0) ∨ (a₀ 0 = 1 ∧ a₀ 1 = 0) ∨
      (a₀ 0 = 0 ∧ a₀ 1 = 1) ∨ (a₀ 0 = 1 ∧ a₀ 1 = 1) := by
    rcases ha01 0 with h0 | h0 <;> rcases ha01 1 with h1 | h1 <;> tauto
  rcases hact_cases with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
  · rw [slotLagrangian_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      stationarySlotRate_apply, ha0, ha1, zero_mul]
    linarith [hp0 0, hp0 1]
  · have hact : activeUsers a₀ = {0} := by ext j; fin_cases j <;> simp [ha0, ha1]
    have hmux : muxGain 3 (numActiveUsers a₀) = 3 := by
      rw [numActiveUsers_apply, hact, Finset.card_singleton, muxGain_one]; norm_num
    rw [slotLagrangian_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      stationarySlotRate_apply, ha0, one_mul, ha1, zero_mul, hmux]
    have hp00 := hp0 0
    have hden : 1 ≤ 1 + ‖q₀ - d 0‖ ^ 2 := by linarith [sq_nonneg ‖q₀ - d 0‖]
    have hr0 : Real.logb 2 (1 + 3 * p₀ 0 * γ₀ / ((1 : ℝ) ^ 2 + ‖q₀ - d 0‖ ^ 2) ^ ((2 : ℝ) / 2)) ≤
        Real.logb 2 (1 + C₁ * p₀ 0) := by
      rw [show ((1 : ℝ) ^ 2 + ‖q₀ - d 0‖ ^ 2) ^ ((2 : ℝ) / 2) = 1 + ‖q₀ - d 0‖ ^ 2 by norm_num]
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * p₀ 0 * γ₀) zero_lt_one hden
      rw [hC₁_def]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity)
        (by linarith [show 3 * p₀ 0 * γ₀ / 1 = 3 * γ₀ * p₀ 0 by ring])
    have hwf0 := wfGain1_upper hC₁_pos hp00
    linarith [hp0 1]
  · have hact : activeUsers a₀ = {1} := by ext j; fin_cases j <;> simp [ha0, ha1]
    have hmux : muxGain 3 (numActiveUsers a₀) = 3 := by
      rw [numActiveUsers_apply, hact, Finset.card_singleton, muxGain_one]; norm_num
    rw [slotLagrangian_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      stationarySlotRate_apply, ha0, zero_mul, ha1, one_mul, hmux]
    have hp01 := hp0 1
    have hden : 1 ≤ 1 + ‖q₀ - d 1‖ ^ 2 := by linarith [sq_nonneg ‖q₀ - d 1‖]
    have hr1 : Real.logb 2 (1 + 3 * p₀ 1 * γ₀ / ((1 : ℝ) ^ 2 + ‖q₀ - d 1‖ ^ 2) ^ ((2 : ℝ) / 2)) ≤
        Real.logb 2 (1 + C₁ * p₀ 1) := by
      rw [show ((1 : ℝ) ^ 2 + ‖q₀ - d 1‖ ^ 2) ^ ((2 : ℝ) / 2) = 1 + ‖q₀ - d 1‖ ^ 2 by norm_num]
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * p₀ 1 * γ₀) zero_lt_one hden
      rw [hC₁_def]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity)
        (by linarith [show 3 * p₀ 1 * γ₀ / 1 = 3 * γ₀ * p₀ 1 by ring])
    have hwf1 := wfGain1_upper hC₁_pos hp01
    linarith [hp0 0]
  · have hact : activeUsers a₀ = Finset.univ := by ext j; fin_cases j <;> simp [ha0, ha1]
    have hmux : muxGain 3 (numActiveUsers a₀) = 1 := by
      rw [numActiveUsers_apply, hact, Finset.card_univ, Fintype.card_fin,
        muxGain_of_two_le 3 le_rfl]
      norm_num
    have hdist0 : 1 + (q₀ 0 + 1 / 10) ^ 2 ≤ (1 : ℝ) ^ 2 + ‖q₀ - d 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hd0_coord.1, hd0_coord.2, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (q₀ 1),
        show (q₀ 0 - -(1 / 10 : ℝ)) ^ 2 + (q₀ 1 - 0) ^ 2 =
          (q₀ 0 + 1 / 10) ^ 2 + (q₀ 1) ^ 2 by ring]
    have hdist1 : 1 + (q₀ 0 - 1 / 10) ^ 2 ≤ (1 : ℝ) ^ 2 + ‖q₀ - d 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hd1_coord.1, hd1_coord.2, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (q₀ 1),
        show (q₀ 0 - (1 / 10 : ℝ)) ^ 2 + (q₀ 1 - 0) ^ 2 =
          (q₀ 0 - 1 / 10) ^ 2 + (q₀ 1) ^ 2 by ring]
    let C₀' : ℝ := γ₀ / (1 + (q₀ 0 + 1 / 10) ^ 2)
    let C₁' : ℝ := γ₀ / (1 + (q₀ 0 - 1 / 10) ^ 2)
    have h0' : stationarySlotRate 3 γ₀ 2 1 d q₀ a₀ p₀ 0 ≤ Real.logb 2 (1 + C₀' * p₀ 0) := by
      have hp00 := hp0 0
      rw [stationarySlotRate_apply, ha0, hmux, one_mul,
        show ((1 : ℝ) ^ 2 + ‖q₀ - d 0‖ ^ 2) ^ ((2 : ℝ) / 2) = 1 + ‖q₀ - d 0‖ ^ 2 by norm_num]
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1 * p₀ 0 * γ₀)
        (by positivity : 0 < 1 + (q₀ 0 + 1 / 10) ^ 2) hdist0
      exact Real.logb_le_logb_of_le one_lt_two (by positivity)
        (by dsimp [C₀']; linarith [show 1 * p₀ 0 * γ₀ / (1 + (q₀ 0 + 1 / 10) ^ 2) =
          γ₀ / (1 + (q₀ 0 + 1 / 10) ^ 2) * p₀ 0 by ring])
    have h1' : stationarySlotRate 3 γ₀ 2 1 d q₀ a₀ p₀ 1 ≤ Real.logb 2 (1 + C₁' * p₀ 1) := by
      have hp01 := hp0 1
      rw [stationarySlotRate_apply, ha1, hmux, one_mul,
        show ((1 : ℝ) ^ 2 + ‖q₀ - d 1‖ ^ 2) ^ ((2 : ℝ) / 2) = 1 + ‖q₀ - d 1‖ ^ 2 by norm_num]
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1 * p₀ 1 * γ₀)
        (by positivity : 0 < 1 + (q₀ 0 - 1 / 10) ^ 2) hdist1
      exact Real.logb_le_logb_of_le one_lt_two (by positivity)
        (by dsimp [C₁']; linarith [show 1 * p₀ 1 * γ₀ / (1 + (q₀ 0 - 1 / 10) ^ 2) =
          γ₀ / (1 + (q₀ 0 - 1 / 10) ^ 2) * p₀ 1 by ring])
    have hle := slotLagrangian_two_le γ₀ 1 d q₀ hv₀ C₀' C₁'
      (div_pos hγ_pos (by positivity)) (div_pos hγ_pos (by positivity)) h0' h1'
    have hsym : wfGain1 C₀' + wfGain1 C₁' ≤ 2 * wfGain1 C₂ := by
      rw [hC₂_def]; exact symmetric_two_sensor_lagrangian_le hγ_lb (x := q₀ 0)
    linarith

private theorem p21_lp_witnesses {R P : Fin 2 → Fin 3 → ℝ} {r₁ r₂ p₁ p₂ : ℝ}
    (hR00 : R 0 0 = r₁) (hR01 : R 0 1 = 0) (hR02 : R 0 2 = r₂)
    (hR10 : R 1 0 = 0) (hR11 : R 1 1 = r₁) (hR12 : R 1 2 = r₂)
    (hP00 : P 0 0 = p₁) (hP01 : P 0 1 = 0) (hP02 : P 0 2 = p₂)
    (hP10 : P 1 0 = 0) (hP11 : P 1 1 = p₁) (hP12 : P 1 2 = p₂)
    (hp₁_half : p₁ / 2 < 1) (hp₂_gt1 : 1 < p₂) (hgap : 0 < r₂ - r₁ / 2) :
    ∃ (τViol τRep : Fin 3 → ℝ) (rViol rRep : ℝ),
      (∀ τ' r', IsFeasibleP21 1 R τ' r' → r' ≤ rViol) ∧
      IsFeasibleP21 1 R τViol rViol ∧
      (∃ k : Fin 2, (1 : ℝ) < (1 / 1) * ∑ ω : Fin 3, τViol ω * P k ω) ∧
      ¬ IsFeasibleRepairedP21 1 1 R P τViol rViol ∧
      rRep < rViol ∧
      IsFeasibleRepairedP21 1 1 R P τRep rRep ∧
      (∀ k : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k *
        ((1 / 1) * ∑ ω : Fin 3, τRep ω * R k ω - rRep) = 0) ∧
      (∀ k : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) k *
        (1 - (1 / 1) * ∑ ω : Fin 3, τRep ω * P k ω) = 0) := by
  let θ : ℝ := (1 - p₁ / 2) / (p₂ - p₁ / 2)
  have hden_pos : 0 < p₂ - p₁ / 2 := by linarith
  have hθ_pos : 0 < θ := div_pos (by linarith) hden_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hpow_eq : (1 - θ) / 2 * p₁ + θ * p₂ = 1 := by
    have hne : 2 * p₂ - p₁ ≠ 0 := by linarith
    dsimp [θ]
    calc
      (1 - (1 - p₁ / 2) / (p₂ - p₁ / 2)) / 2 * p₁ + (1 - p₁ / 2) / (p₂ - p₁ / 2) * p₂
          = (2 * p₂ - p₁) / (2 * p₂ - p₁) := by field_simp [hden_pos.ne', hne]; ring
      _ = 1 := div_self hne
  let τViol : Fin 3 → ℝ := ![0, 0, 1]
  let τRep : Fin 3 → ℝ := ![(1 - θ) / 2, (1 - θ) / 2, θ]
  let rRep : ℝ := (1 - θ) / 2 * r₁ + θ * r₂
  have hV0 : τViol 0 = 0 := rfl
  have hV1 : τViol 1 = 0 := rfl
  have hV2 : τViol 2 = 1 := rfl
  have hT0 : τRep 0 = (1 - θ) / 2 := rfl
  have hT1 : τRep 1 = (1 - θ) / 2 := rfl
  have hT2 : τRep 2 = θ := rfl
  have hsum_R0 : ∀ τ : Fin 3 → ℝ, ∑ ω : Fin 3, τ ω * R 0 ω = τ 0 * r₁ + τ 2 * r₂ := fun τ ↦ by
    rw [Fin.sum_univ_three, hR00, hR01, hR02]; ring
  have hsum_R1 : ∀ τ : Fin 3 → ℝ, ∑ ω : Fin 3, τ ω * R 1 ω = τ 1 * r₁ + τ 2 * r₂ := fun τ ↦ by
    rw [Fin.sum_univ_three, hR10, hR11, hR12]; ring
  have hsum_P0 : ∀ τ : Fin 3 → ℝ, ∑ ω : Fin 3, τ ω * P 0 ω = τ 0 * p₁ + τ 2 * p₂ := fun τ ↦ by
    rw [Fin.sum_univ_three, hP00, hP01, hP02]; ring
  have hsum_P1 : ∀ τ : Fin 3 → ℝ, ∑ ω : Fin 3, τ ω * P 1 ω = τ 1 * p₁ + τ 2 * p₂ := fun τ ↦ by
    rw [Fin.sum_univ_three, hP10, hP11, hP12]; ring
  have hrep : IsFeasibleRepairedP21 1 1 R P τRep rRep := by
    rw [isFeasibleRepairedP21_def, isFeasibleP21_def]
    refine ⟨⟨fun k ↦ ?_, ?_, fun ω ↦ ?_⟩, fun k ↦ ?_⟩
    · fin_cases k
      · change rRep ≤ (1 / 1) * ∑ ω : Fin 3, τRep ω * R 0 ω
        rw [hsum_R0, hT0, hT2]; dsimp [rRep]; linarith
      · change rRep ≤ (1 / 1) * ∑ ω : Fin 3, τRep ω * R 1 ω
        rw [hsum_R1, hT1, hT2]; dsimp [rRep]; linarith
    · rw [Fin.sum_univ_three, hT0, hT1, hT2]; ring
    · fin_cases ω
      · change 0 ≤ τRep 0; rw [hT0]; linarith
      · change 0 ≤ τRep 1; rw [hT1]; linarith
      · change 0 ≤ τRep 2; rw [hT2]; linarith
    · fin_cases k
      · change (1 / 1) * ∑ ω : Fin 3, τRep ω * P 0 ω ≤ 1
        rw [hsum_P0, hT0, hT2]; linarith
      · change (1 / 1) * ∑ ω : Fin 3, τRep ω * P 1 ω ≤ 1
        rw [hsum_P1, hT1, hT2]; linarith
  refine ⟨τViol, τRep, r₂, rRep, ?_, ?_, ?_, ?_, ?_, hrep, ?_, ?_⟩
  · intro τ' r' hfeas
    rw [isFeasibleP21_def] at hfeas
    rcases hfeas with ⟨hr', hτ_sum', hτ_nn'⟩
    have h0 : r' ≤ τ' 0 * r₁ + τ' 2 * r₂ := by
      have := hr' 0; rw [hsum_R0] at this; linarith
    have h1 : r' ≤ τ' 1 * r₁ + τ' 2 * r₂ := by
      have := hr' 1; rw [hsum_R1] at this; linarith
    have hsum1 : τ' 0 + τ' 1 + τ' 2 = 1 := by simpa only [Fin.sum_univ_three] using hτ_sum'
    have hprod : 0 ≤ (τ' 0 + τ' 1) * (2 * r₂ - r₁) :=
      mul_nonneg (add_nonneg (hτ_nn' 0) (hτ_nn' 1)) (by linarith)
    have hcomb : (τ' 0 * r₁ + τ' 2 * r₂) + (τ' 1 * r₁ + τ' 2 * r₂) =
        2 * r₂ - (τ' 0 + τ' 1) * (2 * r₂ - r₁) := by
      have hτ2 : τ' 2 = 1 - τ' 0 - τ' 1 := by linarith
      rw [hτ2]; ring
    linarith
  · rw [isFeasibleP21_def]
    refine ⟨fun k ↦ ?_, by rw [Fin.sum_univ_three, hV0, hV1, hV2]; norm_num, fun ω ↦ ?_⟩
    · fin_cases k
      · change r₂ ≤ (1 / 1) * ∑ ω : Fin 3, τViol ω * R 0 ω; rw [hsum_R0, hV0, hV2]; linarith
      · change r₂ ≤ (1 / 1) * ∑ ω : Fin 3, τViol ω * R 1 ω; rw [hsum_R1, hV1, hV2]; linarith
    · fin_cases ω <;> simp [τViol]
  · refine ⟨0, ?_⟩
    rw [hsum_P0, hV0, hV2]; linarith
  · intro hfeas
    rw [isFeasibleRepairedP21_def] at hfeas
    have hp0 := hfeas.2 0; rw [hsum_P0, hV0, hV2] at hp0; linarith
  · dsimp [rRep]; nlinarith
  · intro k; fin_cases k
    · change (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 * ((1 / 1) * ∑ ω : Fin 3, τRep ω * R 0 ω - rRep) = 0
      rw [hsum_R0, hT0, hT2]; dsimp [rRep]; ring
    · change (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 * ((1 / 1) * ∑ ω : Fin 3, τRep ω * R 1 ω - rRep) = 0
      rw [hsum_R1, hT1, hT2]; dsimp [rRep]; ring
  · intro k; fin_cases k
    · change (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 * (1 - (1 / 1) * ∑ ω : Fin 3, τRep ω * P 0 ω) = 0
      rw [hsum_P0, hT0, hT2]; norm_num [hpow_eq]
    · change (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 * (1 - (1 / 1) * ∑ ω : Fin 3, τRep ω * P 1 ω) = 0
      rw [hsum_P1, hT1, hT2]; norm_num [hpow_eq]

/-- Explicit `K = 2, Ω = 3, T = 1, P̄ = 1` counterexample with distinct ground sensors showing that
omitting the average power constraint in literal `(P2.1)` (eqs. (32a)–(32c)) allows an optimal
`(P2.1)` allocation to select a high-power dual-tying mode that violates `P̄` and achieves strictly
higher rate than the true optimal value of repaired `(P2.1)` / time-sharing `(P2)`. -/
theorem p21_omitted_power_counterexample :
    ∃ (M : ℕ) (γ₀ α z Pbar T : ℝ) (d : Fin 2 → PlanePos)
      (q : Fin 3 → PlanePos) (a p : Fin 3 → Fin 2 → ℝ)
      (lamStar muStar : Fin 2 → ℝ) (τViol τRep : Fin 3 → ℝ) (rViol rRep : ℝ),
      M = 3 ∧ T = 1 ∧ Pbar = 1 ∧ 0 < γ₀ ∧ α = 2 ∧ z = 1 ∧ d 0 ≠ d 1 ∧
      lamStar = ![1 / 2, 1 / 2] ∧ muStar = ![1 / 2, 1 / 2] ∧
      (∀ ω : Fin 3, IsValidHoverMode M (a ω) (p ω)) ∧
      (∀ ω : Fin 3, ∀ (q₀ : PlanePos) (a₀ p₀ : Fin 2 → ℝ), IsValidHoverMode M a₀ p₀ →
        slotLagrangian M γ₀ α z Pbar d q₀ a₀ p₀ lamStar muStar ≤
          slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lamStar muStar) ∧
      (∀ τ' r', IsFeasibleP21 T
        (fun k ω ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k) τ' r' →
        r' ≤ rViol) ∧
      IsFeasibleP21 T
        (fun k ω ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k) τViol rViol ∧
      (∃ k : Fin 2, Pbar < (1 / T) * ∑ ω : Fin 3, τViol ω * p ω k) ∧
      ¬ IsFeasibleRepairedP21 T Pbar
        (fun k ω ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k)
        (fun k ω ↦ p ω k) τViol rViol ∧
      rRep < rViol ∧
      IsOptimalTimeSharingP2 M γ₀ α z Pbar T d q a p τRep rRep ∧
      IsFeasibleRepairedP21 T Pbar
        (fun k ω ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k)
        (fun k ω ↦ p ω k) τRep rRep := by
  obtain ⟨uStar, hu4, _, htie⟩ := exists_three_mode_tie_param
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (70 / 100 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  let L : ℝ := 1 / 10
  let d0 : PlanePos := WithLp.toLp 2 ![-L, 0]
  let d1 : PlanePos := WithLp.toLp 2 ![L, 0]
  let d : Fin 2 → PlanePos := ![d0, d1]
  have hd_ne : d 0 ≠ d 1 := by
    intro h
    have h0 := congrArg (fun v : PlanePos ↦ v 0) h
    simp [d, d0, d1, L] at h0; norm_num at h0
  have hd0_coord : (d 0) 0 = -(1 / 10 : ℝ) ∧ (d 0) 1 = 0 := by simp [d, d0, L]
  have hd1_coord : (d 1) 0 = (1 / 10 : ℝ) ∧ (d 1) 1 = 0 := by simp [d, d1, L]
  let γ₀ : ℝ := (101 / 100 : ℝ) * uStar * Real.log 2
  have hγ_lb : (101 / 100 : ℝ) * 4 * Real.log 2 < γ₀ := by dsimp [γ₀]; nlinarith
  have hγ_pos : 0 < γ₀ := lt_trans (by positivity) hγ_lb
  let C₂ : ℝ := γ₀ / (1 + L ^ 2)
  let C₁ : ℝ := 3 * γ₀
  have hC₁_def : C₁ = 3 * γ₀ := rfl
  have hC₂_def : C₂ = γ₀ / (1 + (1 / 10 : ℝ) ^ 2) := rfl
  have hC₂_eq : C₂ = uStar * Real.log 2 := by dsimp [C₂, γ₀, L]; ring
  have hC₁_eq : C₁ = (303 / 100 : ℝ) * uStar * Real.log 2 := by dsimp [C₁, γ₀]; ring
  have hC₂_ge : Real.log 2 ≤ C₂ := by rw [hC₂_eq]; nlinarith
  have hC₁_ge : Real.log 2 ≤ C₁ := by rw [hC₁_eq]; nlinarith
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hlog2_pos hC₁_ge
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hlog2_pos hC₂_ge
  have htie' : 2 * wfGain1 C₂ = wfGain1 C₁ := by rwa [hC₂_eq, hC₁_eq]
  have hwfC₂_pos : 0 < wfGain1 C₂ := by
    rw [wfGain1_eq_wfOptGain1 hC₂_ge, wfOptGain1, hC₂_eq,
      show uStar * Real.log 2 / Real.log 2 = uStar by field_simp [hlog2_pos.ne']]
    have h2lt : (2 : ℝ) < Real.logb 2 uStar := by
      have h4u : ((2 : ℝ) ^ (2 : ℕ)) < uStar := by norm_num; exact hu4
      have h1 := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (2 : ℕ)) h4u
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h1; norm_num at h1; exact h1
    have hlt : 1 / Real.log 2 - 1 / (uStar * Real.log 2) < 2 := by
      have h1 := sub_lt_self (1 / Real.log 2)
        (one_div_pos.mpr (by positivity : 0 < uStar * Real.log 2))
      have h2 : 1 / Real.log 2 < 2 := by rw [div_lt_iff₀ hlog2_pos]; linarith
      linarith
    linarith
  let p₁ : ℝ := 1 / Real.log 2 - 1 / C₁
  let p₂ : ℝ := 1 / Real.log 2 - 1 / C₂
  have hp₁_pos : 0 < p₁ := sub_pos.mpr
    ((one_div_lt_one_div hC₁_pos hlog2_pos).mpr (by rw [hC₁_eq]; nlinarith))
  have hp₂_pos : 0 < p₂ := sub_pos.mpr
    ((one_div_lt_one_div hC₂_pos hlog2_pos).mpr (by rw [hC₂_eq]; nlinarith))
  have hp₁_half_lt1 : p₁ / 2 < 1 := by
    have : 1 / Real.log 2 < 2 := by rw [div_lt_iff₀ hlog2_pos]; linarith
    have : p₁ < 1 / Real.log 2 := sub_lt_self _ (one_div_pos.mpr hC₁_pos)
    linarith
  have hp₂_gt1 : 1 < p₂ := by
    have h1 : 1 / C₂ < 1 / (4 * Real.log 2) := by
      rw [one_div_lt_one_div hC₂_pos (by positivity), hC₂_eq]; nlinarith
    have h2 : (3 : ℝ) / (4 * Real.log 2) ≤ 1 / Real.log 2 - 1 / (4 * Real.log 2) := by
      field_simp [hlog2_pos.ne']; ring_nf; linarith
    have h3 : (1 : ℝ) < 3 / (4 * Real.log 2) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  let q : Fin 3 → PlanePos := ![d0, d1, 0]
  let a : Fin 3 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1], ![1, 1] ]
  let p : Fin 3 → Fin 2 → ℝ := ![ ![p₁, 0], ![0, p₁], ![p₂, p₂] ]
  let lamStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let muStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hmodes : ∀ ω : Fin 3, IsValidHoverMode 3 (a ω) (p ω) := fun ω ↦ by
    rw [isValidHoverMode_def]
    fin_cases ω <;> refine ⟨?_, ?_, ?_⟩
    · simp [a]
    · intro k; fin_cases k <;> simp [a]
    · intro k; fin_cases k <;> simp [p, hp₁_pos.le]
    · simp [a]
    · intro k; fin_cases k <;> simp [a]
    · intro k; fin_cases k <;> simp [p, hp₁_pos.le]
    · simp [a]; norm_num
    · intro k; fin_cases k <;> simp [a]
    · intro k; fin_cases k <;> simp [p, hp₂_pos.le]
  have hact0 : activeUsers (![1, 0] : Fin 2 → ℝ) = {0} := by ext j; fin_cases j <;> simp
  have hact1 : activeUsers (![0, 1] : Fin 2 → ℝ) = {1} := by ext j; fin_cases j <;> simp
  have hact2 : activeUsers (![1, 1] : Fin 2 → ℝ) = Finset.univ := by ext j; fin_cases j <;> simp
  have hnorm_d0 : ‖(0 : PlanePos) - d0‖ ^ 2 = L ^ 2 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [d0, Real.norm_eq_abs, sq_abs]
  have hnorm_d1 : ‖(0 : PlanePos) - d1‖ ^ 2 = L ^ 2 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [d1, Real.norm_eq_abs, sq_abs]
  have hrate_00 : stationarySlotRate 3 γ₀ 2 1 d (q 0) (a 0) (p 0) 0 =
      Real.logb 2 (1 + C₁ * p₁) := by
    simp [stationarySlotRate_apply, q, a, p, d, hact0, muxGain_one, C₁]; ring_nf
  have hrate_01 : stationarySlotRate 3 γ₀ 2 1 d (q 0) (a 0) (p 0) 1 = 0 := by
    simp [stationarySlotRate_apply, a]
  have hrate_10 : stationarySlotRate 3 γ₀ 2 1 d (q 1) (a 1) (p 1) 0 = 0 := by
    simp [stationarySlotRate_apply, a]
  have hrate_11 : stationarySlotRate 3 γ₀ 2 1 d (q 1) (a 1) (p 1) 1 =
      Real.logb 2 (1 + C₁ * p₁) := by
    simp [stationarySlotRate_apply, q, a, p, d, hact1, muxGain_one, C₁]; ring_nf
  have hm11 : muxGain 3 (numActiveUsers (![1, 1] : Fin 2 → ℝ)) = 1 := by
    rw [numActiveUsers_apply, hact2, Finset.card_univ, Fintype.card_fin,
      muxGain_of_two_le 3 le_rfl]
    norm_num
  have hrate_20 : stationarySlotRate 3 γ₀ 2 1 d (q 2) (a 2) (p 2) 0 =
      Real.logb 2 (1 + C₂ * p₂) := by
    have hq2 : q 2 = 0 := rfl
    have ha2 : a 2 = ![1, 1] := rfl
    have hp2 : p 2 0 = p₂ := rfl
    have hd0 : d 0 = d0 := rfl
    rw [stationarySlotRate_apply, hq2, ha2, hp2, hd0, hm11, hnorm_d0]
    simp only [Matrix.cons_val_zero, one_mul, C₂]; norm_num; ring_nf
  have hrate_21 : stationarySlotRate 3 γ₀ 2 1 d (q 2) (a 2) (p 2) 1 =
      Real.logb 2 (1 + C₂ * p₂) := by
    have hq2 : q 2 = 0 := rfl
    have ha2 : a 2 = ![1, 1] := rfl
    have hp2 : p 2 1 = p₂ := rfl
    have hd1 : d 1 = d1 := rfl
    rw [stationarySlotRate_apply, hq2, ha2, hp2, hd1, hm11, hnorm_d1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, C₂]; norm_num; ring_nf
  let optVal : ℝ := 1 + wfGain1 C₂
  have hopt_def : optVal = 1 + wfGain1 C₂ := rfl
  have hslot_0 : slotLagrangian 3 γ₀ 2 1 1 d (q 0) (a 0) (p 0) lamStar muStar = optVal := by
    rw [slotLagrangian_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [lamStar, muStar, Matrix.cons_val_zero, Matrix.cons_val_one, hrate_00, hrate_01]
    have hp00 : p 0 0 = p₁ := by simp [p]
    have hp01 : p 0 1 = 0 := by simp [p]
    rw [hp00, hp01]; linarith [wfGain1_eq_at_opt hC₁_ge, htie']
  have hslot_1 : slotLagrangian 3 γ₀ 2 1 1 d (q 1) (a 1) (p 1) lamStar muStar = optVal := by
    rw [slotLagrangian_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [lamStar, muStar, Matrix.cons_val_zero, Matrix.cons_val_one, hrate_10, hrate_11]
    have hp10 : p 1 0 = 0 := by simp [p]
    have hp11 : p 1 1 = p₁ := by simp [p]
    rw [hp10, hp11]; linarith [wfGain1_eq_at_opt hC₁_ge, htie']
  have hslot_2 : slotLagrangian 3 γ₀ 2 1 1 d (q 2) (a 2) (p 2) lamStar muStar = optVal := by
    rw [slotLagrangian_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [lamStar, muStar, Matrix.cons_val_zero, Matrix.cons_val_one, hrate_20, hrate_21]
    have hp20 : p 2 0 = p₂ := by simp [p]
    have hp21 : p 2 1 = p₂ := by simp [p]
    rw [hp20, hp21]; linarith [wfGain1_eq_at_opt hC₂_ge]
  have hdual : ∀ ω : Fin 3, ∀ (q₀ : PlanePos) (a₀ p₀ : Fin 2 → ℝ), IsValidHoverMode 3 a₀ p₀ →
      slotLagrangian 3 γ₀ 2 1 1 d q₀ a₀ p₀ lamStar muStar ≤
        slotLagrangian 3 γ₀ 2 1 1 d (q ω) (a ω) (p ω) lamStar muStar := by
    intro ω q₀ a₀ p₀ hv₀
    have hω_eq : slotLagrangian 3 γ₀ 2 1 1 d (q ω) (a ω) (p ω) lamStar muStar = optVal := by
      fin_cases ω <;> first | exact hslot_0 | exact hslot_1 | exact hslot_2
    rw [hω_eq, hopt_def]
    exact p21_ex_slotLagrangian_le hd0_coord hd1_coord hγ_lb hC₁_def hC₂_def hC₁_pos hwfC₂_pos
      htie' q₀ a₀ p₀ hv₀
  let r₁ : ℝ := Real.logb 2 (1 + C₁ * p₁)
  let r₂ : ℝ := Real.logb 2 (1 + C₂ * p₂)
  have hr₁_eq : r₁ = Real.logb 2 (C₁ / Real.log 2) := by
    dsimp [r₁, p₁]; rw [show 1 + C₁ * (1 / Real.log 2 - 1 / C₁) = C₁ / Real.log 2 by
      field_simp [hlog2_pos.ne', hC₁_pos.ne']; ring]
  have hr₂_eq : r₂ = Real.logb 2 (C₂ / Real.log 2) := by
    dsimp [r₂, p₂]; rw [show 1 + C₂ * (1 / Real.log 2 - 1 / C₂) = C₂ / Real.log 2 by
      field_simp [hlog2_pos.ne', hC₂_pos.ne']; ring]
  have hgap_pos : 0 < r₂ - r₁ / 2 := by
    have h1 : wfGain1 C₁ = r₁ - p₁ := by rw [wfGain1_eq_wfOptGain1 hC₁_ge, wfOptGain1, hr₁_eq]
    have h2 : wfGain1 C₂ = r₂ - p₂ := by rw [wfGain1_eq_wfOptGain1 hC₂_ge, wfOptGain1, hr₂_eq]
    linarith [htie']
  obtain ⟨τViol, τRep, rViol, rRep, hviol_opt, hviol_feas, hviol_pow, hnot_rep, hgap_lt,
      hrep_feas, hcs_r, hcs_p⟩ :=
    p21_lp_witnesses
      (R := fun k ω ↦ stationarySlotRate 3 γ₀ 2 1 d (q ω) (a ω) (p ω) k)
      (P := fun k ω ↦ p ω k)
      hrate_00 hrate_10 hrate_20 hrate_01 hrate_11 hrate_21
      rfl rfl rfl rfl rfl rfl hp₁_half_lt1 hp₂_gt1 hgap_pos
  have hrep_opt : IsOptimalTimeSharingP2 3 γ₀ 2 1 1 1 d q a p τRep rRep :=
    (repaired_p21_optimal_gives_timeSharing_optimal one_pos d q a p hmodes
      (by rw [Fin.sum_univ_two]; dsimp [lamStar]; norm_num)
      (fun k ↦ by fin_cases k <;> dsimp [lamStar] <;> norm_num)
      (fun k ↦ by fin_cases k <;> dsimp [muStar] <;> norm_num) hdual hrep_feas hcs_r hcs_p).2
  exact ⟨3, γ₀, 2, 1, 1, 1, d, q, a, p, lamStar, muStar, τViol, τRep, rViol, rRep,
    rfl, rfl, rfl, hγ_pos, rfl, rfl, hd_ne, rfl, rfl, hmodes, hdual,
    hviol_opt, hviol_feas, hviol_pow, hnot_rep, hgap_lt, hrep_opt, hrep_feas⟩

end Papers.arxiv_2002_09849
