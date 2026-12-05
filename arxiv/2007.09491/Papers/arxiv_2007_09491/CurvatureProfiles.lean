module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gehlawat, Kaushal Verma, "On
   Grauert’s examples of complete Kähler metrics", arXiv:2007.09491,
   https://arxiv.org/abs/2007.09491, DOI: https://doi.org/10.1090/proc/15795. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2007_09491.GrauertFunctions

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curvature Profiles for the Grauert and Grauert–Bergman Metrics

This module defines and analyzes the one-variable real analytic curvature profiles arising in the
proofs of the two main theorems of Gehlawat–Verma (arXiv:2007.09491v2):

- `grauertCurvProfile t`: the curvature profile along the orthogonality locus for the Grauert
  metric on `ℂⁿ \ {0}` (with `t = |z|²`), shown to be real analytic on `(0, ∞)`, negative at
  `t = 1`, tending to `+∞` as `t → 0+`, and possessing finitely many zeros in `(0, 1)` with a
  smallest positive zero `a ∈ (0, 1)` below which it is strictly positive.
- `bergmanCurvProfile N r t`: the curvature profile along a slice `D_w` for the Grauert–Bergman
  metric on `𝔹^N \ A` (with `r² = 1 - |w|²` and `t = |π(z)|²`), shown to be real analytic on
  `(0, r²)`, negative at `t = r² / 2` for `0 < r ≤ 1`, tending to `+∞` as `t → 0+`, tending to
  `-6 / (N + 1)` as `t → (r²)-`, and vanishing at some `c ∈ (0, r² / 2)`.

All results are proved under standard Lean axioms.
-/

open Filter Topology Set

namespace Papers.arxiv_2007_09491

@[expose] public section

/-! ### Shared Asymptotic Helpers Near `0+` -/

private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ |Real.log t|) (𝓝[>] 0) atTop :=
  tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma tendsto_mul_abs_log_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t * |Real.log t|) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ Real.log t * t ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h1 : Tendsto (fun t : ℝ ↦ -(Real.log t * t ^ (1 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.neg
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [Real.rpow_one, abs_of_neg (Real.log_neg ht.1 ht.2)]
  ring

private lemma tendsto_mul_log_sq_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t * (Real.log t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).pow 2
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)), ← Real.rpow_mul (le_of_lt ht)]
  norm_num [mul_comm]

private lemma tendsto_sub_one_sq_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ (1 - t) ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - t) (𝓝[>] 0) (𝓝 1) := by
    simpa using
      (tendsto_const_nhds.sub (continuousWithinAt_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
  simpa using h1.pow 2

private lemma sq_mul_grauertU_sq_mul_log_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t ^ 2 * (grauertU t) ^ 2 * (Real.log t) ^ 2 = (1 - t) ^ 2 := by
  have hne1 : t ≠ 1 := ne_of_lt ht1
  have hlog : Real.log t ≠ 0 := ne_of_lt (Real.log_neg ht0 ht1)
  rw [grauertU_of_ne_one hne1]
  field_simp [ne_of_gt ht0, hlog]
  ring

private lemma grauertV_mul_log_sq_ge {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) ^ 2 * |Real.log t| ≤ grauertV t * (Real.log t) ^ 2 := by
  have hlog_pos : 0 < |Real.log t| := abs_pos.mpr (ne_of_lt (Real.log_neg ht0 ht1))
  have hge := grauertV_ge_sq_sub_div_abs_log ht0 ht1
  have hmul := mul_le_mul_of_nonneg_right hge (sq_nonneg |Real.log t|)
  rw [sq_abs] at hmul
  calc (1 - t) ^ 2 * |Real.log t|
      = (1 - t) ^ 2 / |Real.log t| * (Real.log t) ^ 2 := by
        rw [← sq_abs (Real.log t)]
        field_simp [ne_of_gt hlog_pos]
    _ ≤ grauertV t * (Real.log t) ^ 2 := hmul

private lemma grauertV_mul_abs_log_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    grauertV t * |Real.log t| ≤ 1 := by
  have hlog_pos : 0 < |Real.log t| := abs_pos.mpr (ne_of_lt (Real.log_neg ht0 ht1))
  have hle := grauertV_le_inv_abs_log ht0 ht1
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hlog_pos)
  simpa [one_div, inv_mul_cancel₀ (ne_of_gt hlog_pos)] using hmul

/-! ### Grauert Metric Curvature Profile -/

/-- The one-variable curvature profile for the Grauert metric on `ℂⁿ \ {0}`:
`f(t) = -2 (3 t² u(t)² - 2 v(t) + t) / (t + v(t))²`. -/
noncomputable def grauertCurvProfile (t : ℝ) : ℝ :=
  -(2 * (3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t)) / (t + grauertV t) ^ 2

/-- Unfolding identity for `grauertCurvProfile`. -/
theorem grauertCurvProfile_def :
    grauertCurvProfile = fun t : ℝ ↦
      -(2 * (3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t)) / (t + grauertV t) ^ 2 := by
  rfl

/-- `grauertCurvProfile` is real analytic on `(0, ∞)`. -/
theorem analyticOnNhd_grauertCurvProfile : AnalyticOnNhd ℝ grauertCurvProfile (Ioi 0) := by
  intro t ht
  rw [grauertCurvProfile_def]
  have hu : AnalyticAt ℝ grauertU t := analyticOnNhd_grauertU t ht
  have hv : AnalyticAt ℝ grauertV t := analyticOnNhd_grauertV t ht
  have hnum : AnalyticAt ℝ
      (fun s : ℝ ↦ -(2 * (3 * s ^ 2 * (grauertU s) ^ 2 - 2 * grauertV s + s))) t := by
    have h1 : AnalyticAt ℝ (fun s : ℝ ↦ 3 * s ^ 2 * (grauertU s) ^ 2) t :=
      (analyticAt_const.mul (analyticAt_id.pow 2)).mul (hu.pow 2)
    have h2 : AnalyticAt ℝ (fun s : ℝ ↦ 2 * grauertV s) t := analyticAt_const.mul hv
    exact (analyticAt_const.mul ((h1.sub h2).add analyticAt_id)).neg
  have hden : AnalyticAt ℝ (fun s : ℝ ↦ (s + grauertV s) ^ 2) t :=
    (analyticAt_id.add hv).pow 2
  have hden_ne : (t + grauertV t) ^ 2 ≠ 0 := by
    have ht0 : 0 < t := ht
    have hv_pos : 0 < grauertV t := grauertV_pos ht0
    positivity
  exact hnum.div hden hden_ne

/-- `grauertCurvProfile` is continuous on `(0, ∞)`. -/
theorem continuousOn_grauertCurvProfile : ContinuousOn grauertCurvProfile (Ioi 0) :=
  analyticOnNhd_grauertCurvProfile.continuousOn

/-- At `t = 1`, `grauertCurvProfile 1 < 0`. -/
theorem grauertCurvProfile_one_neg : grauertCurvProfile 1 < 0 := by
  rw [grauertCurvProfile_def]
  dsimp only
  rw [grauertU_one]
  have hv_lt : grauertV 1 < 2 := grauertV_one_lt_two
  have hv_pos : 0 < grauertV 1 := grauertV_pos zero_lt_one
  have hnum : -(2 * (3 * (1 : ℝ) ^ 2 * 1 ^ 2 - 2 * grauertV 1 + 1)) < 0 := by linarith
  have hden : 0 < (1 + grauertV 1) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- `grauertCurvProfile t → +∞` as `t → 0+`. -/
theorem tendsto_grauertCurvProfile_zero : Tendsto grauertCurvProfile (𝓝[>] 0) atTop := by
  let numLB : ℝ → ℝ := fun t ↦
    2 * (2 * ((1 - t) ^ 2 * |Real.log t|) - 3 * (1 - t) ^ 2 - t * (Real.log t) ^ 2)
  let denUB : ℝ → ℝ := fun t ↦ (t * |Real.log t| + 1) ^ 2
  have hnumLB : Tendsto numLB (𝓝[>] 0) atTop := by
    have hmain : Tendsto (fun t : ℝ ↦ 2 * ((1 - t) ^ 2 * |Real.log t|)) (𝓝[>] 0) atTop :=
      tendsto_const_nhds.pos_mul_atTop (by norm_num)
        (tendsto_sub_one_sq_nhdsGT_zero.pos_mul_atTop zero_lt_one tendsto_abs_log_nhdsGT_zero)
    have hsub : Tendsto (fun t : ℝ ↦ -(3 * (1 - t) ^ 2) - t * (Real.log t) ^ 2)
        (𝓝[>] 0) (𝓝 (-3)) := by
      have h1 : Tendsto (fun t : ℝ ↦ -(3 * (1 - t) ^ 2)) (𝓝[>] 0) (𝓝 (-3)) := by
        simpa using (tendsto_const_nhds.mul tendsto_sub_one_sq_nhdsGT_zero).neg
      simpa using h1.sub tendsto_mul_log_sq_nhdsGT_zero
    have hinner : Tendsto (fun t : ℝ ↦
        2 * ((1 - t) ^ 2 * |Real.log t|) + (-(3 * (1 - t) ^ 2) - t * (Real.log t) ^ 2))
        (𝓝[>] 0) atTop :=
      hmain.atTop_add hsub
    refine ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num) hinner).congr
      fun t ↦ ?_
    dsimp only [numLB]
    ring
  have hdenUB : Tendsto denUB (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ t * |Real.log t| + 1) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_mul_abs_log_nhdsGT_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [denUB] using h1.pow 2
  have hquot : Tendsto (fun t : ℝ ↦ numLB t / denUB t) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun t : ℝ ↦ (denUB t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using hdenUB.inv₀ one_ne_zero
    simpa [div_eq_mul_inv] using hnumLB.atTop_mul_pos zero_lt_one hinv
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hquot
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hnumLB.eventually_ge_atTop 0] with t ht hnum_nonneg
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hlog_pos : 0 < |Real.log t| := abs_pos.mpr (ne_of_lt (Real.log_neg ht0 ht1))
  have hlog_sq_pos : 0 < (Real.log t) ^ 2 := sq_pos_of_ne_zero (ne_of_lt (Real.log_neg ht0 ht1))
  have hv_pos : 0 < grauertV t := grauertV_pos ht0
  have hscale : grauertCurvProfile t =
      (2 * (2 * (grauertV t * (Real.log t) ^ 2) - 3 * (1 - t) ^ 2 - t * (Real.log t) ^ 2)) /
        (t * |Real.log t| + grauertV t * |Real.log t|) ^ 2 := by
    rw [grauertCurvProfile_def]
    dsimp only
    have hu_id := sq_mul_grauertU_sq_mul_log_sq ht0 ht1
    have hden_eq : (t * |Real.log t| + grauertV t * |Real.log t|) ^ 2 =
        (t + grauertV t) ^ 2 * (Real.log t) ^ 2 := by
      rw [← add_mul, mul_pow, sq_abs]
    rw [hden_eq]
    have hnum_eq : -(2 * (3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t)) *
        (Real.log t) ^ 2 =
        2 * (2 * (grauertV t * (Real.log t) ^ 2) - 3 * (1 - t) ^ 2 - t * (Real.log t) ^ 2) := by
      linear_combination -6 * hu_id
    rw [← hnum_eq, mul_div_mul_right _ _ (ne_of_gt hlog_sq_pos)]
  rw [hscale]
  have hnum_le : numLB t ≤
      2 * (2 * (grauertV t * (Real.log t) ^ 2) - 3 * (1 - t) ^ 2 - t * (Real.log t) ^ 2) := by
    dsimp only [numLB]
    linarith [grauertV_mul_log_sq_ge ht0 ht1]
  have hden_pos : 0 < (t * |Real.log t| + grauertV t * |Real.log t|) ^ 2 := by positivity
  have hden_le : (t * |Real.log t| + grauertV t * |Real.log t|) ^ 2 ≤ denUB t := by
    dsimp only [denUB]
    have hbase : t * |Real.log t| + grauertV t * |Real.log t| ≤ t * |Real.log t| + 1 := by
      linarith [grauertV_mul_abs_log_le_one ht0 ht1]
    have hbase_nonneg : 0 ≤ t * |Real.log t| + grauertV t * |Real.log t| := by positivity
    nlinarith
  have hdenUB_pos : 0 < denUB t := lt_of_lt_of_le hden_pos hden_le
  calc numLB t / denUB t
      ≤ numLB t / (t * |Real.log t| + grauertV t * |Real.log t|) ^ 2 :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    _ ≤ (2 * (2 * (grauertV t * (Real.log t) ^ 2) - 3 * (1 - t) ^ 2 - t * (Real.log t) ^ 2)) /
        (t * |Real.log t| + grauertV t * |Real.log t|) ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)

/-- There exists `c ∈ (0, 1)` where `grauertCurvProfile c = 0`. -/
theorem exists_zero_grauertCurvProfile :
    ∃ c ∈ Ioo (0 : ℝ) 1, grauertCurvProfile c = 0 := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < grauertCurvProfile t :=
    tendsto_grauertCurvProfile_zero.eventually_gt_atTop 0
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hcont : ContinuousOn grauertCurvProfile (Icc δ 1) :=
    continuousOn_grauertCurvProfile.mono fun x hx ↦ lt_of_lt_of_le hδ_mem.1 hx.1
  have hzero_mem : (0 : ℝ) ∈ Icc (grauertCurvProfile 1) (grauertCurvProfile δ) :=
    ⟨le_of_lt grauertCurvProfile_one_neg, le_of_lt hδ_pos⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hδ_mem.2) hcont hzero_mem
  have hc_ne_δ : c ≠ δ := fun h ↦ by linarith [h ▸ hc_eq, hδ_pos]
  have hc_ne_1 : c ≠ 1 := fun h ↦ by linarith [h ▸ hc_eq, grauertCurvProfile_one_neg]
  exact ⟨c, ⟨lt_trans hδ_mem.1 (lt_of_le_of_ne hc_mem.1 hc_ne_δ.symm),
    lt_of_le_of_ne hc_mem.2 hc_ne_1⟩, hc_eq⟩

/-- The set of zeros of `grauertCurvProfile` in `(0, 1)` is finite. -/
theorem finite_zeros_grauertCurvProfile :
    ({c ∈ Ioo (0 : ℝ) 1 | grauertCurvProfile c = 0}).Finite := by
  let Z : Set ℝ := {c ∈ Ioo (0 : ℝ) 1 | grauertCurvProfile c = 0}
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < grauertCurvProfile t :=
    tendsto_grauertCurvProfile_zero.eventually_gt_atTop 0
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hZ_sub : Z ⊆ Icc δ' 1 := by
    intro c hc
    refine ⟨?_, le_of_lt hc.1.2⟩
    by_contra hlt
    push Not at hlt
    have hc_in : c ∈ Ioo 0 δ := ⟨hc.1.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩
    have hpos : 0 < grauertCurvProfile c := hδ_sub hc_in
    linarith [hc.2]
  by_contra hinf
  have hZ_inf : Z.Infinite := hinf
  obtain ⟨c, hc_mem, hc_acc⟩ := hZ_inf.exists_accPt_of_subset_isCompact isCompact_Icc hZ_sub
  have hc_pos : c ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hδ'_pos hc_mem.1
  have hfreq : ∃ᶠ x in 𝓝[≠] c, grauertCurvProfile x = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hc_acc
    exact hc_acc.mono fun x hx ↦ hx.2
  have hzero : EqOn grauertCurvProfile 0 (Ioi 0) :=
    analyticOnNhd_grauertCurvProfile.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_Ioi hc_pos hfreq
  have h1 : grauertCurvProfile 1 = 0 := hzero zero_lt_one
  linarith [grauertCurvProfile_one_neg]

/-- There exists a smallest zero `a ∈ (0, 1)` of `grauertCurvProfile`, and
`grauertCurvProfile t > 0` for all `t ∈ (0, a)`. -/
theorem exists_min_zero_grauertCurvProfile :
    ∃ a ∈ Ioo (0 : ℝ) 1, grauertCurvProfile a = 0 ∧
      (∀ c ∈ Ioo (0 : ℝ) 1, grauertCurvProfile c = 0 → a ≤ c) ∧
      ∀ t ∈ Ioo (0 : ℝ) a, 0 < grauertCurvProfile t := by
  classical
  let Z : Set ℝ := {c ∈ Ioo (0 : ℝ) 1 | grauertCurvProfile c = 0}
  have hfin : Z.Finite := finite_zeros_grauertCurvProfile
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_zero_grauertCurvProfile
    exact ⟨c, hfin.mem_toFinset.mpr ⟨hc_mem, hc_eq⟩⟩
  let a : ℝ := hfin.toFinset.min' hne
  have ha_mem : a ∈ Z := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
  have ha_min : ∀ c ∈ Ioo (0 : ℝ) 1, grauertCurvProfile c = 0 → a ≤ c := by
    intro c hc_mem hc_eq
    exact Finset.min'_le _ c (hfin.mem_toFinset.mpr ⟨hc_mem, hc_eq⟩)
  refine ⟨a, ha_mem.1, ha_mem.2, ha_min, ?_⟩
  intro t ht
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hzero | hneg
  · have ht_lt1 : t < 1 := lt_trans ht.2 ha_mem.1.2
    have hale : a ≤ t := ha_min t ⟨ht.1, ht_lt1⟩ hzero
    linarith [ht.2]
  · have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < grauertCurvProfile s :=
      tendsto_grauertCurvProfile_zero.eventually_gt_atTop 0
    obtain ⟨δ, hδ_pos, hδ_mem⟩ := (hev.and (Ioo_mem_nhdsGT ht.1)).exists
    have hcont : ContinuousOn grauertCurvProfile (Icc δ t) :=
      continuousOn_grauertCurvProfile.mono fun x hx ↦ lt_of_lt_of_le hδ_mem.1 hx.1
    have hzero_mem : (0 : ℝ) ∈ Icc (grauertCurvProfile t) (grauertCurvProfile δ) :=
      ⟨le_of_lt hneg, le_of_lt hδ_pos⟩
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_Icc' (le_of_lt hδ_mem.2) hcont hzero_mem
    have hc_pos : 0 < c := lt_of_lt_of_le hδ_mem.1 hc_mem.1
    have hc_lt_a : c < a := lt_of_le_of_lt hc_mem.2 ht.2
    have hc_lt_1 : c < 1 := lt_trans hc_lt_a ha_mem.1.2
    have hale : a ≤ c := ha_min c ⟨hc_pos, hc_lt_1⟩ hc_eq
    linarith

/-! ### Grauert–Bergman Metric Curvature Profile -/

/-- The one-variable curvature profile for the Grauert–Bergman metric on `𝔹^N \ A` along a slice
of radius `r` (`r² = 1 - |w|²`):
`f(t) = -2 (3 t² u(t)² - 2 v(t) + t + (N + 1) t (r² + 2 t) / (r² - t)²) /
        (t + v(t) + (N + 1) t / (r² - t))²`. -/
noncomputable def bergmanCurvProfile (N : ℕ) (r t : ℝ) : ℝ :=
  -(2 * (3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t +
    ((N : ℝ) + 1) * t * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2)) /
  (t + grauertV t + ((N : ℝ) + 1) * t / (r ^ 2 - t)) ^ 2

/-- Unfolding identity for `bergmanCurvProfile`. -/
theorem bergmanCurvProfile_def (N : ℕ) (r : ℝ) :
    bergmanCurvProfile N r = fun t : ℝ ↦
      -(2 * (3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t +
        ((N : ℝ) + 1) * t * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2)) /
      (t + grauertV t + ((N : ℝ) + 1) * t / (r ^ 2 - t)) ^ 2 := by
  rfl

/-- `bergmanCurvProfile N r` is real analytic on `(0, r²)`. -/
theorem analyticOnNhd_bergmanCurvProfile (N : ℕ) (r : ℝ) :
    AnalyticOnNhd ℝ (bergmanCurvProfile N r) (Ioo 0 (r ^ 2)) := by
  intro t ht
  rw [bergmanCurvProfile_def]
  have ht0 : 0 < t := ht.1
  have hrt : 0 < r ^ 2 - t := sub_pos.mpr ht.2
  have hrt_ne : r ^ 2 - t ≠ 0 := ne_of_gt hrt
  have hu : AnalyticAt ℝ grauertU t := analyticOnNhd_grauertU t ht0
  have hv : AnalyticAt ℝ grauertV t := analyticOnNhd_grauertV t ht0
  have hsub : AnalyticAt ℝ (fun s : ℝ ↦ r ^ 2 - s) t := analyticAt_const.sub analyticAt_id
  have hnum : AnalyticAt ℝ
      (fun s : ℝ ↦ -(2 * (3 * s ^ 2 * (grauertU s) ^ 2 - 2 * grauertV s + s +
        ((N : ℝ) + 1) * s * (r ^ 2 + 2 * s) / (r ^ 2 - s) ^ 2))) t := by
    have h1 : AnalyticAt ℝ (fun s : ℝ ↦ 3 * s ^ 2 * (grauertU s) ^ 2) t :=
      (analyticAt_const.mul (analyticAt_id.pow 2)).mul (hu.pow 2)
    have h2 : AnalyticAt ℝ (fun s : ℝ ↦ 2 * grauertV s) t := analyticAt_const.mul hv
    have h3 : AnalyticAt ℝ
        (fun s : ℝ ↦ ((N : ℝ) + 1) * s * (r ^ 2 + 2 * s) / (r ^ 2 - s) ^ 2) t :=
      ((analyticAt_const.mul analyticAt_id).mul
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).div
        (hsub.pow 2) (pow_ne_zero 2 hrt_ne)
    exact (analyticAt_const.mul (((h1.sub h2).add analyticAt_id).add h3)).neg
  have hden : AnalyticAt ℝ
      (fun s : ℝ ↦ (s + grauertV s + ((N : ℝ) + 1) * s / (r ^ 2 - s)) ^ 2) t := by
    have h3 : AnalyticAt ℝ (fun s : ℝ ↦ ((N : ℝ) + 1) * s / (r ^ 2 - s)) t :=
      (analyticAt_const.mul analyticAt_id).div hsub hrt_ne
    exact ((analyticAt_id.add hv).add h3).pow 2
  have hden_ne : (t + grauertV t + ((N : ℝ) + 1) * t / (r ^ 2 - t)) ^ 2 ≠ 0 := by
    have hv_pos : 0 < grauertV t := grauertV_pos ht0
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hfrac : 0 < ((N : ℝ) + 1) * t / (r ^ 2 - t) := by positivity
    positivity
  exact hnum.div hden hden_ne

/-- `bergmanCurvProfile N r` is continuous on `(0, r²)`. -/
theorem continuousOn_bergmanCurvProfile (N : ℕ) (r : ℝ) :
    ContinuousOn (bergmanCurvProfile N r) (Ioo 0 (r ^ 2)) :=
  (analyticOnNhd_bergmanCurvProfile N r).continuousOn

/-- At the midpoint `t = r² / 2` (for `0 < r ≤ 1`), `bergmanCurvProfile N r (r² / 2) < 0`. -/
theorem bergmanCurvProfile_half_neg (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    bergmanCurvProfile N r (r ^ 2 / 2) < 0 := by
  rw [bergmanCurvProfile_def]
  dsimp only
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have ht_pos : 0 < r ^ 2 / 2 := half_pos hr2_pos
  have ht_lt1 : r ^ 2 / 2 < 1 := by nlinarith
  have hv_lt2 : grauertV (r ^ 2 / 2) < 2 :=
    lt_trans (strictMonoOn_grauertV ht_pos zero_lt_one ht_lt1) grauertV_one_lt_two
  have hv_pos : 0 < grauertV (r ^ 2 / 2) := grauertV_pos ht_pos
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) + 1 := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hmid : ((N : ℝ) + 1) * (r ^ 2 / 2) * (r ^ 2 + 2 * (r ^ 2 / 2)) /
      (r ^ 2 - r ^ 2 / 2) ^ 2 = 4 * ((N : ℝ) + 1) := by
    have hne : r ^ 2 ≠ 0 := ne_of_gt hr2_pos
    field_simp [hne]
    ring
  rw [hmid]
  have hu_nonneg : 0 ≤ 3 * (r ^ 2 / 2) ^ 2 * (grauertU (r ^ 2 / 2)) ^ 2 := by positivity
  have hnum : -(2 * (3 * (r ^ 2 / 2) ^ 2 * (grauertU (r ^ 2 / 2)) ^ 2 -
      2 * grauertV (r ^ 2 / 2) + r ^ 2 / 2 + 4 * ((N : ℝ) + 1))) < 0 := by
    linarith
  have hden : 0 < (r ^ 2 / 2 + grauertV (r ^ 2 / 2) +
      ((N : ℝ) + 1) * (r ^ 2 / 2) / (r ^ 2 - r ^ 2 / 2)) ^ 2 := by
    have hsub : 0 < r ^ 2 - r ^ 2 / 2 := by linarith
    have hfrac : 0 < ((N : ℝ) + 1) * (r ^ 2 / 2) / (r ^ 2 - r ^ 2 / 2) := by positivity
    positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- `bergmanCurvProfile N r t → +∞` as `t → 0+`. -/
theorem tendsto_bergmanCurvProfile_zero (N : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (bergmanCurvProfile N r) (𝓝[>] 0) atTop := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  let numLB : ℝ → ℝ := fun t ↦
    2 * (2 * ((1 - t) ^ 2 * |Real.log t|) - 3 * (1 - t) ^ 2 - t * (Real.log t) ^ 2 -
      ((N : ℝ) + 1) * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2 * (t * (Real.log t) ^ 2))
  let denUB : ℝ → ℝ := fun t ↦
    (t * |Real.log t| + 1 + ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|)) ^ 2
  have hrt_tend : Tendsto (fun t : ℝ ↦ r ^ 2 - t) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
    simpa using (tendsto_const_nhds (x := r ^ 2)).sub
      (continuousWithinAt_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
  have hextra_num : Tendsto (fun t : ℝ ↦
      ((N : ℝ) + 1) * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2 * (t * (Real.log t) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have htop : Tendsto (fun t : ℝ ↦ ((N : ℝ) + 1) * (r ^ 2 + 2 * t))
        (𝓝[>] 0) (𝓝 (((N : ℝ) + 1) * r ^ 2)) := by
      have h1 : Tendsto (fun t : ℝ ↦ r ^ 2 + 2 * t) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
        simpa using (tendsto_const_nhds (x := r ^ 2)).add
          (tendsto_const_nhds.mul (continuousWithinAt_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
      exact tendsto_const_nhds.mul h1
    have hbot : Tendsto (fun t : ℝ ↦ (r ^ 2 - t) ^ 2) (𝓝[>] 0) (𝓝 ((r ^ 2) ^ 2)) :=
      hrt_tend.pow 2
    have hfrac := htop.div hbot (pow_ne_zero 2 (ne_of_gt hr2_pos))
    simpa using hfrac.mul tendsto_mul_log_sq_nhdsGT_zero
  have hnumLB : Tendsto numLB (𝓝[>] 0) atTop := by
    have hmain : Tendsto (fun t : ℝ ↦ 2 * ((1 - t) ^ 2 * |Real.log t|)) (𝓝[>] 0) atTop :=
      tendsto_const_nhds.pos_mul_atTop (by norm_num)
        (tendsto_sub_one_sq_nhdsGT_zero.pos_mul_atTop zero_lt_one tendsto_abs_log_nhdsGT_zero)
    have hsub : Tendsto (fun t : ℝ ↦ -(3 * (1 - t) ^ 2) - t * (Real.log t) ^ 2 -
        ((N : ℝ) + 1) * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2 * (t * (Real.log t) ^ 2))
        (𝓝[>] 0) (𝓝 (-3)) := by
      have h1 : Tendsto (fun t : ℝ ↦ -(3 * (1 - t) ^ 2)) (𝓝[>] 0) (𝓝 (-3)) := by
        simpa using (tendsto_const_nhds.mul tendsto_sub_one_sq_nhdsGT_zero).neg
      simpa using (h1.sub tendsto_mul_log_sq_nhdsGT_zero).sub hextra_num
    have hinner : Tendsto (fun t : ℝ ↦
        2 * ((1 - t) ^ 2 * |Real.log t|) + (-(3 * (1 - t) ^ 2) - t * (Real.log t) ^ 2 -
          ((N : ℝ) + 1) * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2 * (t * (Real.log t) ^ 2)))
        (𝓝[>] 0) atTop :=
      hmain.atTop_add hsub
    refine ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num) hinner).congr
      fun t ↦ ?_
    dsimp only [numLB]
    ring
  have hdenUB : Tendsto denUB (𝓝[>] 0) (𝓝 1) := by
    have hextra_den : Tendsto (fun t : ℝ ↦
        ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|)) (𝓝[>] 0) (𝓝 0) := by
      have hfrac : Tendsto (fun t : ℝ ↦ ((N : ℝ) + 1) / (r ^ 2 - t))
          (𝓝[>] 0) (𝓝 (((N : ℝ) + 1) / r ^ 2)) :=
        tendsto_const_nhds.div hrt_tend (ne_of_gt hr2_pos)
      simpa using hfrac.mul tendsto_mul_abs_log_nhdsGT_zero
    have hbase : Tendsto (fun t : ℝ ↦
        t * |Real.log t| + 1 + ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_mul_abs_log_nhdsGT_zero.add
        (tendsto_const_nhds (x := (1 : ℝ)))).add hextra_den
    simpa [denUB] using hbase.pow 2
  have hquot : Tendsto (fun t : ℝ ↦ numLB t / denUB t) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun t : ℝ ↦ (denUB t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using hdenUB.inv₀ one_ne_zero
    simpa [div_eq_mul_inv] using hnumLB.atTop_mul_pos zero_lt_one hinv
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hquot
  have hmin_pos : 0 < min (1 : ℝ) (r ^ 2) := lt_min zero_lt_one hr2_pos
  filter_upwards [Ioo_mem_nhdsGT hmin_pos, hnumLB.eventually_ge_atTop 0] with t ht hnum_nonneg
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have htr2 : t < r ^ 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hrt : 0 < r ^ 2 - t := sub_pos.mpr htr2
  have hlog_pos : 0 < |Real.log t| := abs_pos.mpr (ne_of_lt (Real.log_neg ht0 ht1))
  have hlog_sq_pos : 0 < (Real.log t) ^ 2 := sq_pos_of_ne_zero (ne_of_lt (Real.log_neg ht0 ht1))
  have hv_pos : 0 < grauertV t := grauertV_pos ht0
  let num : ℝ := 2 * (2 * (grauertV t * (Real.log t) ^ 2) - 3 * (1 - t) ^ 2 -
    t * (Real.log t) ^ 2 -
    ((N : ℝ) + 1) * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2 * (t * (Real.log t) ^ 2))
  let den : ℝ :=
    (t * |Real.log t| + grauertV t * |Real.log t| +
      ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|)) ^ 2
  have hscale : bergmanCurvProfile N r t = num / den := by
    rw [bergmanCurvProfile_def]
    dsimp only [num, den]
    have hu_id := sq_mul_grauertU_sq_mul_log_sq ht0 ht1
    have hden_eq : (t * |Real.log t| + grauertV t * |Real.log t| +
        ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|)) ^ 2 =
        (t + grauertV t + ((N : ℝ) + 1) * t / (r ^ 2 - t)) ^ 2 * (Real.log t) ^ 2 := by
      have hlin : t * |Real.log t| + grauertV t * |Real.log t| +
          ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|) =
          (t + grauertV t + ((N : ℝ) + 1) * t / (r ^ 2 - t)) * |Real.log t| := by
        field_simp [ne_of_gt hrt]
      rw [hlin, mul_pow, sq_abs]
    rw [hden_eq]
    have hnum_eq : -(2 * (3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t +
        ((N : ℝ) + 1) * t * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2)) * (Real.log t) ^ 2 =
        2 * (2 * (grauertV t * (Real.log t) ^ 2) - 3 * (1 - t) ^ 2 - t * (Real.log t) ^ 2 -
          ((N : ℝ) + 1) * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2 * (t * (Real.log t) ^ 2)) := by
      have hextra_eq : ((N : ℝ) + 1) * t * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2 * (Real.log t) ^ 2 =
          ((N : ℝ) + 1) * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2 * (t * (Real.log t) ^ 2) := by
        ring
      linear_combination -6 * hu_id - 2 * hextra_eq
    rw [← hnum_eq, mul_div_mul_right _ _ (ne_of_gt hlog_sq_pos)]
  rw [hscale]
  have hnum_le : numLB t ≤ num := by
    dsimp only [numLB, num]
    linarith [grauertV_mul_log_sq_ge ht0 ht1]
  have hden_pos : 0 < den := by
    dsimp only [den]
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hfrac : 0 < ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|) := by positivity
    positivity
  have hden_le : den ≤ denUB t := by
    dsimp only [den, denUB]
    have hbase : t * |Real.log t| + grauertV t * |Real.log t| +
        ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|) ≤
        t * |Real.log t| + 1 + ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|) := by
      linarith [grauertV_mul_abs_log_le_one ht0 ht1]
    have hbase_nonneg : 0 ≤ t * |Real.log t| + grauertV t * |Real.log t| +
        ((N : ℝ) + 1) / (r ^ 2 - t) * (t * |Real.log t|) := by
      have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      positivity
    nlinarith
  calc numLB t / denUB t
      ≤ numLB t / den := div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    _ ≤ num / den := div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)

/-- `bergmanCurvProfile N r t → -6 / (N + 1)` as `t → (r²)-`. -/
theorem tendsto_bergmanCurvProfile_r_sq (N : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (bergmanCurvProfile N r) (𝓝[<] (r ^ 2)) (𝓝 (-6 / ((N : ℝ) + 1))) := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] (r ^ 2)) (𝓝 (r ^ 2)) :=
    continuousWithinAt_id
  have hu_tend : Tendsto grauertU (𝓝[<] (r ^ 2)) (𝓝 (grauertU (r ^ 2))) :=
    (continuousOn_grauertU.continuousAt (isOpen_Ioi.mem_nhds hr2_pos)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hv_tend : Tendsto grauertV (𝓝[<] (r ^ 2)) (𝓝 (grauertV (r ^ 2))) :=
    (analyticOnNhd_grauertV.continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hr2_pos)).tendsto.mono_left nhdsWithin_le_nhds
  have hsub_tend : Tendsto (fun t : ℝ ↦ r ^ 2 - t) (𝓝[<] (r ^ 2)) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := r ^ 2)).sub hid
    rwa [sub_self] at h
  have hnum_tend : Tendsto (fun t : ℝ ↦
      -(2 * ((3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t) * (r ^ 2 - t) ^ 2 +
        ((N : ℝ) + 1) * t * (r ^ 2 + 2 * t))))
      (𝓝[<] (r ^ 2)) (𝓝 (-(2 * (((N : ℝ) + 1) * r ^ 2 * (r ^ 2 + 2 * r ^ 2))))) := by
    have hpoly : Tendsto (fun t : ℝ ↦ 3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t)
        (𝓝[<] (r ^ 2))
        (𝓝 (3 * (r ^ 2) ^ 2 * (grauertU (r ^ 2)) ^ 2 - 2 * grauertV (r ^ 2) + r ^ 2)) :=
      (((tendsto_const_nhds.mul (hid.pow 2)).mul (hu_tend.pow 2)).sub
        (tendsto_const_nhds.mul hv_tend)).add hid
    have hvan : Tendsto (fun t : ℝ ↦
        (3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t) * (r ^ 2 - t) ^ 2)
        (𝓝[<] (r ^ 2)) (𝓝 0) := by
      simpa using hpoly.mul (hsub_tend.pow 2)
    have hlead : Tendsto (fun t : ℝ ↦ ((N : ℝ) + 1) * t * (r ^ 2 + 2 * t))
        (𝓝[<] (r ^ 2)) (𝓝 (((N : ℝ) + 1) * r ^ 2 * (r ^ 2 + 2 * r ^ 2))) :=
      (tendsto_const_nhds.mul hid).mul
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hid))
    have hsum := hvan.add hlead
    rw [zero_add] at hsum
    exact (tendsto_const_nhds.mul hsum).neg
  have hden_tend : Tendsto (fun t : ℝ ↦
      ((t + grauertV t) * (r ^ 2 - t) + ((N : ℝ) + 1) * t) ^ 2)
      (𝓝[<] (r ^ 2)) (𝓝 ((((N : ℝ) + 1) * r ^ 2) ^ 2)) := by
    have hvan : Tendsto (fun t : ℝ ↦ (t + grauertV t) * (r ^ 2 - t)) (𝓝[<] (r ^ 2)) (𝓝 0) := by
      simpa using (hid.add hv_tend).mul hsub_tend
    have hlead : Tendsto (fun t : ℝ ↦ ((N : ℝ) + 1) * t)
        (𝓝[<] (r ^ 2)) (𝓝 (((N : ℝ) + 1) * r ^ 2)) :=
      tendsto_const_nhds.mul hid
    have hsum := hvan.add hlead
    rw [zero_add] at hsum
    exact hsum.pow 2
  have hden_ne : (((N : ℝ) + 1) * r ^ 2) ^ 2 ≠ 0 := by positivity
  have hlim_eq : -(2 * (((N : ℝ) + 1) * r ^ 2 * (r ^ 2 + 2 * r ^ 2))) /
      (((N : ℝ) + 1) * r ^ 2) ^ 2 = -6 / ((N : ℝ) + 1) := by
    have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    have hr2_ne : r ^ 2 ≠ 0 := ne_of_gt hr2_pos
    field_simp [hN_ne, hr2_ne]
    ring
  have hquot := hnum_tend.div hden_tend hden_ne
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hr2_pos] with t ht
  rw [bergmanCurvProfile_def]
  dsimp only [Pi.div_apply]
  have hrt_ne : r ^ 2 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht.2)
  have hden_eq : ((t + grauertV t) * (r ^ 2 - t) + ((N : ℝ) + 1) * t) ^ 2 =
      (t + grauertV t + ((N : ℝ) + 1) * t / (r ^ 2 - t)) ^ 2 * (r ^ 2 - t) ^ 2 := by
    have hlin : (t + grauertV t) * (r ^ 2 - t) + ((N : ℝ) + 1) * t =
        (t + grauertV t + ((N : ℝ) + 1) * t / (r ^ 2 - t)) * (r ^ 2 - t) := by
      field_simp [hrt_ne]
    rw [hlin, mul_pow]
  have hnum_eq : -(2 * ((3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t) * (r ^ 2 - t) ^ 2 +
      ((N : ℝ) + 1) * t * (r ^ 2 + 2 * t))) =
      -(2 * (3 * t ^ 2 * (grauertU t) ^ 2 - 2 * grauertV t + t +
        ((N : ℝ) + 1) * t * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2)) * (r ^ 2 - t) ^ 2 := by
    field_simp [hrt_ne]
  rw [hnum_eq, hden_eq, mul_div_mul_right _ _ (pow_ne_zero 2 hrt_ne)]

/-- For `0 < r ≤ 1`, there exists `c ∈ (0, r² / 2)` where `bergmanCurvProfile N r c = 0`. -/
theorem exists_zero_bergmanCurvProfile (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ c ∈ Ioo (0 : ℝ) (r ^ 2 / 2), bergmanCurvProfile N r c = 0 := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hhalf_pos : 0 < r ^ 2 / 2 := half_pos hr2_pos
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < bergmanCurvProfile N r t :=
    (tendsto_bergmanCurvProfile_zero N hr0).eventually_gt_atTop 0
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := (hev.and (Ioo_mem_nhdsGT hhalf_pos)).exists
  have hcont : ContinuousOn (bergmanCurvProfile N r) (Icc δ (r ^ 2 / 2)) :=
    (continuousOn_bergmanCurvProfile N r).mono fun x hx ↦
      ⟨lt_of_lt_of_le hδ_mem.1 hx.1, lt_of_le_of_lt hx.2 (half_lt_self hr2_pos)⟩
  have hhalf_neg : bergmanCurvProfile N r (r ^ 2 / 2) < 0 :=
    bergmanCurvProfile_half_neg N hr0 hr1
  have hzero_mem : (0 : ℝ) ∈ Icc (bergmanCurvProfile N r (r ^ 2 / 2))
      (bergmanCurvProfile N r δ) :=
    ⟨le_of_lt hhalf_neg, le_of_lt hδ_pos⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc' (le_of_lt hδ_mem.2) hcont hzero_mem
  have hc_ne_δ : c ≠ δ := fun h ↦ by linarith [h ▸ hc_eq, hδ_pos]
  have hc_ne_half : c ≠ r ^ 2 / 2 := fun h ↦ by linarith [h ▸ hc_eq, hhalf_neg]
  exact ⟨c, ⟨lt_trans hδ_mem.1 (lt_of_le_of_ne hc_mem.1 hc_ne_δ.symm),
    lt_of_le_of_ne hc_mem.2 hc_ne_half⟩, hc_eq⟩

end

end Papers.arxiv_2007_09491
