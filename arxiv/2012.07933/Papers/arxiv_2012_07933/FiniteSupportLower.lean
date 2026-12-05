module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933v2,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2012_07933.FiniteSupportATP1
public import Papers.arxiv_2012_07933.FiniteSupportBellman
public import Papers.arxiv_2012_07933.Problem
public import Papers.arxiv_2012_07933.ProphetBound
public import Papers.arxiv_2012_07933.Regularity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2012_07933.FiniteSupportRegret
import Papers.arxiv_2012_07933.Thresholds
import TauCeti.Probability.Cdf

/-!
# Prophet Lower Bound and Asymptotic Optimality in the Finite-Support Reward Case

This module proves the `\Omega(T^{1 / (1 + \alpha)})` asymptotic lower bound on the expected
offline optimal value `\mathbb{E}[V^{\mathrm{off}}(\mathbf{I})]` in the finite-support reward
setting (Theorem 2, equation (21)), together with the resulting asymptotic
optimality ratio limit `\mathbb{E}[V^{\mathrm{ATP}_1}] / \mathbb{E}[V^{\mathrm{off}}] \to 1`
for `ATP₁`, from Section 3.4 and Appendix G of Jiang and Zhang (`arXiv:2012.07933v2`).

## Main declarations

* `finiteSupport_subLPVal_single_lower`: explicit `T^{1 / (1 + \alpha)}` lower bound on a
  `T`-independent single-resource, single-type sub-LP.
* `finiteSupport_expectedOfflineVal_lower`: Theorem 2 (equation (21)) under
  typical-class regularity, `0 < F_i(\bar{\omega})`, and nontriviality.
* `atp1_expectedPolicyReward_ratio_tendsto_one`: asymptotic optimality of `ATP₁` as `T \to \infty`.

## Source correspondence

* Section 3.4 and Appendix G, Theorem 2 (equation (21)):
  `finiteSupport_expectedOfflineVal_lower`, `atp1_expectedPolicyReward_ratio_tendsto_one`.

## Formalization Notes

See `Papers/arxiv-2012.07933/Errata.lean` regarding the required boundary condition
`0 < F_i(\bar{\omega})` (counterexample `shiftedBumpCounterexample`). The proof here uses a
fixed `T`-independent single-entry capacity split to avoid `T`-dependence in the capacity
allocation choice.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2012_07933

/-! ### Dyadic tail estimate and single-entry sub-LP lower bound -/

private theorem typical_alpha_pos {lam gam2 : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam2 : 1 < gam2) : 0 < -Real.log gam2 / Real.log lam :=
  div_pos_of_neg_of_neg (neg_neg_of_pos (Real.log_pos hgam2)) (Real.log_neg hlam0 hlam1)

private theorem lam_rpow_alpha_eq {lam gam2 : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hgam2 : 1 < gam2) : lam ^ (-Real.log gam2 / Real.log lam) = gam2⁻¹ := by
  have hlog : Real.log lam ≠ 0 := (Real.log_neg hlam0 hlam1).ne
  rw [Real.rpow_def_of_pos hlam0, mul_div_cancel₀ _ hlog, Real.exp_neg,
    Real.exp_log (zero_lt_one.trans hgam2)]

private theorem intSize_dyadic_tail_lower {μ : Measure ℝ} {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (h : IsTypicalClass μ f ωbar lam gam1 gam2) {w : ℝ} (hw : w ∈ Set.Ioc 0 ωbar) (l : ℕ) :
    w * (gam1 - 1) * (lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam)) *
        ProbabilityTheory.cdf μ w ≤
      intSize μ (w * lam ^ l) := by
  have := h.prob
  have hgam2_gt : 1 < gam2 := h.one_lt_gam1.trans h.gam1_lt_gam2
  have hgam2_pos : 0 < gam2 := zero_lt_one.trans hgam2_gt
  have hlam_nn : 0 ≤ lam := h.lam_pos.le
  have hcdf_iter : ∀ u ∈ Set.Ioc 0 ωbar, ∀ k : ℕ,
      ProbabilityTheory.cdf μ u ≤ gam2 ^ k * ProbabilityTheory.cdf μ (u * lam ^ k) := by
    intro u hu k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_mem : u * lam ^ k ∈ Set.Ioc 0 ωbar := ⟨mul_pos hu.1 (pow_pos h.lam_pos k),
        (mul_le_of_le_one_right hu.1.le (pow_le_one₀ hlam_nn h.lam_lt_one.le)).trans hu.2⟩
      have hbz := (h.behavior_at_zero_Ioc (u * lam ^ k) hk_mem).2
      rw [show lam * (u * lam ^ k) = u * lam ^ (k + 1) by rw [pow_succ]; ring] at hbz
      calc ProbabilityTheory.cdf μ u
          ≤ gam2 ^ k * ProbabilityTheory.cdf μ (u * lam ^ k) := ih
        _ ≤ gam2 ^ k * (gam2 * ProbabilityTheory.cdf μ (u * lam ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left hbz (pow_nonneg hgam2_pos.le k)
        _ = gam2 ^ (k + 1) * ProbabilityTheory.cdf μ (u * lam ^ (k + 1)) := by
            rw [pow_succ]; ring
  let a : ℕ → ℝ := fun k ↦ w * lam ^ (l + k)
  have ha_mem : ∀ k, a k ∈ Set.Ioc 0 ωbar := fun k ↦ ⟨mul_pos hw.1 (pow_pos h.lam_pos _),
    (mul_le_of_le_one_right hw.1.le (pow_le_one₀ hlam_nn h.lam_lt_one.le)).trans hw.2⟩
  have ha_succ_le : ∀ k, a (k + 1) ≤ a k := fun k ↦ by
    dsimp only [a]; rw [← add_assoc, pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hlam_nn _) h.lam_lt_one.le)
      hw.1.le
  let C : ℝ := w * (gam1 - 1) * (lam / gam2) ^ (l + 1) * ProbabilityTheory.cdf μ w
  have hstep : ∀ k : ℕ, C * (lam / gam2) ^ k ≤ intSize μ (a k) - intSize μ (a (k + 1)) := by
    intro k
    rw [← setIntegral_Ioc_id_eq_intSize_sub μ (ha_mem (k + 1)).1.le (ha_succ_le k)]
    have hid : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioc (a (k + 1)) (a k)) μ :=
      continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hlow_int : a (k + 1) *
          (ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1))) ≤
        ∫ u in Set.Ioc (a (k + 1)) (a k), u ∂μ := by
      calc a (k + 1) * (ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1)))
          = ∫ _u in Set.Ioc (a (k + 1)) (a k), a (k + 1) ∂μ := by
            rw [setIntegral_const, smul_eq_mul,
              Measure.measureReal_Ioc_eq_cdf_sub _ (ha_succ_le k), mul_comm]
        _ ≤ ∫ u in Set.Ioc (a (k + 1)) (a k), u ∂μ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hid measurableSet_Ioc
              fun _ hu ↦ hu.1.le
    have hbz1 := (h.behavior_at_zero_Ioc (a k) (ha_mem k)).1
    rw [show lam * a k = a (k + 1) by dsimp only [a]; rw [← add_assoc, pow_succ]; ring] at hbz1
    have hcdf_k := hcdf_iter w hw (l + k + 1)
    have hpow_g2 : 0 < gam2 ^ (l + k + 1) := pow_pos hgam2_pos _
    have hcdf_div : ProbabilityTheory.cdf μ w / gam2 ^ (l + k + 1) ≤
        ProbabilityTheory.cdf μ (a (k + 1)) := by
      dsimp only [a]; rw [div_le_iff₀' hpow_g2, ← add_assoc]; linarith
    have hdiff_ge : (gam1 - 1) * (ProbabilityTheory.cdf μ w / gam2 ^ (l + k + 1)) ≤
        ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1)) := by
      have h1 : (gam1 - 1) * ProbabilityTheory.cdf μ (a (k + 1)) ≤
          ProbabilityTheory.cdf μ (a k) - ProbabilityTheory.cdf μ (a (k + 1)) := by linarith
      exact (mul_le_mul_of_nonneg_left hcdf_div (sub_nonneg.mpr h.one_lt_gam1.le)).trans h1
    have hpow_mul := mul_le_mul_of_nonneg_left hdiff_ge (ha_mem (k + 1)).1.le
    refine le_trans ?_ (hpow_mul.trans hlow_int)
    dsimp only [C, a]
    rw [div_pow, div_pow, show l + k + 1 = (l + 1) + k by ring, pow_add, pow_add (gam2 : ℝ)]
    ring_nf; exact le_rfl
  have hfin : ∀ N : ℕ, C * ((1 - (lam / gam2) ^ N) / (1 - lam / gam2)) ≤ intSize μ (w * lam ^ l) :=
    fun N ↦ by
      have hsum_le : ∑ k ∈ Finset.range N, C * (lam / gam2) ^ k ≤
          ∑ k ∈ Finset.range N, (intSize μ (a k) - intSize μ (a (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
      rw [← Finset.mul_sum,
        geom_sum_eq (div_lt_one hgam2_pos |>.mpr (h.lam_lt_one.trans hgam2_gt)).ne,
        Finset.sum_range_sub' (fun k ↦ intSize μ (a k)) N,
        show ((lam / gam2) ^ N - 1) / (lam / gam2 - 1) =
          (1 - (lam / gam2) ^ N) / (1 - lam / gam2) by rw [← neg_div_neg_eq]; ring] at hsum_le
      have ha0 : a 0 = w * lam ^ l := by simp [a]
      rw [ha0] at hsum_le
      linarith [intSize_nonneg μ (a N)]
  have hratio_lt : lam / gam2 < 1 := (div_lt_one hgam2_pos).mpr (h.lam_lt_one.trans hgam2_gt)
  have htend : Tendsto (fun N : ℕ ↦ C * ((1 - (lam / gam2) ^ N) / (1 - lam / gam2)))
      atTop (𝓝 (C * ((1 - 0) / (1 - lam / gam2)))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hlam_nn hgam2_pos.le) hratio_lt)).div_const _)
  have hlim := le_of_tendsto htend (Eventually.of_forall hfin)
  refine le_trans ?_ hlim
  have hden : gam2 - lam ≠ 0 := sub_ne_zero.mpr (h.lam_lt_one.trans hgam2_gt).ne'
  have h1 : 1 - lam / gam2 ≠ 0 := sub_ne_zero.mpr hratio_lt.ne'
  dsimp only [C]; rw [sub_zero, one_div]; field_simp [hgam2_pos.ne', hden, h1]
  ring_nf; exact le_rfl

private theorem subLPVal_singleEntry_eq {m n : ℕ} (M : FiniteRewardModel m n)
    (i₀ : Fin n) (j₀ : Fin m) {c0 : ℝ} (hc0 : 0 ≤ c0) {T : ℕ} (hT : 0 < T)
    (hp0 : 0 < M.p i₀) :
    let cRow : Fin m → ℝ := fun j ↦ if j = j₀ then c0 else 0
    let μT : ℝ≥0∞ := thresholdFun (M.sizeLaw i₀) ((c0 / M.b i₀ j₀) / ((T : ℝ) * M.p i₀))
    subLPVal M i₀ cRow T = (T : ℝ) * M.p i₀ * M.r i₀ j₀ * cdfExt (M.sizeLaw i₀) μT := by
  intro cRow μT
  let k₀ : Fin m := (subLPOrder M i₀).symm j₀
  have hcRow : ∀ j, 0 ≤ cRow j := fun j ↦ by
    dsimp [cRow]; split_ifs
    · exact hc0
    · exact le_rfl
  have hk₀_eq : subLPOrder M i₀ k₀ = j₀ := (subLPOrder M i₀).apply_symm_apply j₀
  have hcap_eq : ∀ s : Fin m, subLPCapTarget M i₀ T cRow (s.1 + 1) =
      if k₀ ≤ s then (c0 / M.b i₀ j₀) / ((T : ℝ) * M.p i₀) else 0 := fun s ↦ by
    rw [subLPCapTarget_def]
    have hsum : ∑ t : Fin m, (if t.1 < s.1 + 1 then
          cRow (subLPOrder M i₀ t) / M.b i₀ (subLPOrder M i₀ t) else 0) =
        if k₀ ≤ s then c0 / M.b i₀ j₀ else 0 := by
      rw [Finset.sum_eq_single k₀]
      · simp only [hk₀_eq, cRow, ↓reduceIte, Fin.le_def, Nat.lt_succ_iff]
      · intro t _ htk
        have hne : subLPOrder M i₀ t ≠ j₀ := fun h ↦
          htk ((subLPOrder M i₀).injective (h.trans hk₀_eq.symm))
        simp [cRow, hne]
      · intro hk_mem; exact (hk_mem (Finset.mem_univ k₀)).elim
    rw [hsum]
    split_ifs with hks
    · rfl
    · simp
  have hcdf_s : ∀ s : Fin m, cdfExt (M.sizeLaw i₀) (subLPThreshold M i₀ T cRow (s.1 + 1)) =
      if k₀ ≤ s then cdfExt (M.sizeLaw i₀) μT else 0 := fun s ↦ by
    rw [subLPThreshold_eq_thresholdFun M hp0.ne' hT.ne' cRow (Nat.succ_ne_zero s.1), hcap_eq s]
    split_ifs with hks
    · rfl
    · rw [thresholdFun_of_nonpos _ le_rfl, cdfExt_zero (M.sizeLaw i₀) (M.sizeLaw_pos i₀)]
  rw [subLPVal_eq_closedForm M i₀ T hcRow]
  have hsum_Ici : ∑ s : Fin m, (sortedReward M i₀ s.1 - sortedReward M i₀ (s.1 + 1)) *
        cdfExt (M.sizeLaw i₀) (subLPThreshold M i₀ T cRow (s.1 + 1)) =
      (∑ s ∈ Finset.Ici k₀, (sortedReward M i₀ s.1 - sortedReward M i₀ (s.1 + 1))) *
        cdfExt (M.sizeLaw i₀) μT := by
    simp_rw [hcdf_s, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s; simp [Finset.mem_Ici]
  rw [hsum_Ici, sum_Ici_sub_succ, sortedReward_m, sub_zero,
    sortedReward_lt M i₀ k₀.isLt, Fin.eta, hk₀_eq]
  ring

/-- Explicit `T^{1 / (1 + \alpha)}` lower bound on a single-entry sub-LP `subLPVal M i₀ cRow T`
with `cRow j = c0` at `j = j₀` and `0` elsewhere, for all `T ≥ atp1SubCutIndex M i₀ cRow ωbar`. -/
theorem finiteSupport_subLPVal_single_lower {m n : ℕ} (M : FiniteRewardModel m n)
    (i₀ : Fin n) (j₀ : Fin m) (hp0 : 0 < M.p i₀) (hr0 : 0 < M.r i₀ j₀)
    {c0 : ℝ} (hc0 : 0 < c0) {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : IsTypicalClass (M.sizeLaw i₀) f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf (M.sizeLaw i₀) ωbar) :
    let cRow : Fin m → ℝ := fun j ↦ if j = j₀ then c0 else 0
    let cSc0 : ℝ := c0 / M.b i₀ j₀
    let α : ℝ := -Real.log gam2 / Real.log lam
    let Q : ℝ := (cSc0 * (gam2 - lam)) /
      (ωbar * (gam1 - 1) * lam * M.p i₀ * ProbabilityTheory.cdf (M.sizeLaw i₀) ωbar)
    let C₀ : ℝ := (typicalM1 lam gam1 gam2 * cSc0 * M.r i₀ j₀ * lam / ωbar) *
      Q ^ (-(1 / (1 + α)))
    0 < α ∧ 1 / gam2 = lam ^ α ∧ 0 < C₀ ∧
      ∀ T : ℕ, atp1SubCutIndex M i₀ cRow ωbar ≤ T →
        C₀ * (T : ℝ) ^ (1 / (1 + α)) ≤ subLPVal M i₀ cRow T := by
  intro cRow cSc0 α Q C₀
  have hlam0 := hTyp.lam_pos
  have hlam1 := hTyp.lam_lt_one
  have hgam1 := hTyp.one_lt_gam1
  have hgam2 := hgam1.trans hTyp.gam1_lt_gam2
  have hωbar := hTyp.ωbar_pos
  have hα_pos : 0 < α := typical_alpha_pos hlam0 hlam1 hgam2
  have h1α_pos : 0 < 1 + α := by linarith
  have hlamα : 1 / gam2 = lam ^ α := by
    rw [one_div]; exact (lam_rpow_alpha_eq hlam0 hlam1 hgam2).symm
  have hcSc0_pos : 0 < cSc0 := div_pos hc0 (M.b_pos i₀ j₀)
  have hM1_pos : 0 < typicalM1 lam gam1 gam2 := typicalM1_pos hlam1 hgam1 hTyp.gam1_lt_gam2
  have hQ_pos : 0 < Q := by
    have : 0 < gam2 - lam := sub_pos.mpr (hlam1.trans hgam2)
    have : 0 < gam1 - 1 := sub_pos.mpr hgam1
    dsimp only [Q]; positivity
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    exact mul_pos (div_pos (mul_pos (mul_pos (mul_pos hM1_pos hcSc0_pos) hr0) hlam0) hωbar)
      (Real.rpow_pos_of_pos hQ_pos _)
  refine ⟨hα_pos, hlamα, hC₀_pos, fun T hKT ↦ ?_⟩
  have hint_pos : 0 < intSize (M.sizeLaw i₀) ωbar :=
    hTyp.integral_Ioc_id_pos_of_cdf_ωbar_pos hω ⟨hωbar, le_rfl⟩
  have hcRow : ∀ j, 0 ≤ cRow j := fun j ↦ by
    dsimp [cRow]; split_ifs
    · exact hc0.le
    · exact le_rfl
  have hsum_cRow : ∑ j : Fin m, cRow j / M.b i₀ j = cSc0 := by
    rw [Finset.sum_eq_single j₀]
    · simp [cRow, cSc0]
    · intro j _ hj; simp [cRow, hj]
    · intro hj; exact (hj (Finset.mem_univ j₀)).elim
  have hK_ge1 : 1 ≤ atp1SubCutIndex M i₀ cRow ωbar := by
    rw [atp1SubCutIndex_def, hsum_cRow]
    exact Nat.ceil_pos.mpr (div_pos hcSc0_pos (mul_pos hp0 hint_pos))
  have hT_pos : 0 < T := hK_ge1.trans hKT
  have hT_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hsub_eq := subLPVal_singleEntry_eq M i₀ j₀ hc0.le hT_pos hp0
  change subLPVal M i₀ cRow T = _ at hsub_eq
  rw [hsub_eq]
  let target : ℝ := cSc0 / ((T : ℝ) * M.p i₀)
  have htarget_pos : 0 < target := div_pos hcSc0_pos (mul_pos hT_r hp0)
  have htarget_le : target ≤ intSize (M.sizeLaw i₀) ωbar := by
    have hceil : cSc0 / (M.p i₀ * intSize (M.sizeLaw i₀) ωbar) ≤ (T : ℝ) := by
      have h1 : cSc0 / (M.p i₀ * intSize (M.sizeLaw i₀) ωbar) ≤
          (atp1SubCutIndex M i₀ cRow ωbar : ℝ) := by
        rw [atp1SubCutIndex_def, hsum_cRow]
        exact Nat.le_ceil _
      exact h1.trans (Nat.cast_le.mpr hKT)
    rw [div_le_iff₀ (mul_pos hT_r hp0)]
    rw [div_le_iff₀ (mul_pos hp0 hint_pos)] at hceil
    linarith
  let μT := thresholdFun (M.sizeLaw i₀) target
  let uT : ℝ := μT.toReal
  have hμT_le : μT ≤ ENNReal.ofReal ωbar :=
    thresholdFun_le_of_le_intSize (M.sizeLaw i₀) hωbar.le htarget_le
  have hμT_lt_top : μT < ⊤ := hμT_le.trans_lt ENNReal.ofReal_lt_top
  have huT_le : uT ≤ ωbar := ENNReal.toReal_le_of_le_ofReal hωbar.le hμT_le
  have hint_uT : intSize (M.sizeLaw i₀) uT = target :=
    intSize_thresholdFun_eq (M.sizeLaw i₀) (M.cdf_continuous i₀) htarget_pos.le hμT_lt_top
  have huT_pos : 0 < uT := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
    rw [show uT = 0 from h0.symm, intSize_of_nonpos _ le_rfl] at hint_uT
    exact htarget_pos.ne' hint_uT.symm
  have hcdf_eq : cdfExt (M.sizeLaw i₀) μT = ProbabilityTheory.cdf (M.sizeLaw i₀) uT := by
    rw [cdfExt_def, ite_eq_right hμT_lt_top.ne]
  rw [hcdf_eq]
  have hlog_lam_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
  let l : ℕ := Nat.floor (Real.log (uT / ωbar) / Real.log lam) + 1
  have hlog_ratio_nn : 0 ≤ Real.log (uT / ωbar) / Real.log lam :=
    div_nonneg_of_nonpos
      (Real.log_nonpos (div_pos huT_pos hωbar).le ((div_le_one hωbar).mpr huT_le))
      hlog_lam_neg.le
  have hl_ge : (l : ℝ) - 1 ≤ Real.log (uT / ωbar) / Real.log lam := by
    dsimp only [l]; push_cast; linarith [Nat.floor_le hlog_ratio_nn]
  have hl_lt : Real.log (uT / ωbar) / Real.log lam < (l : ℝ) := by
    dsimp only [l]; push_cast; exact Nat.lt_floor_add_one _
  have hlam_l_le : lam ^ l * ωbar ≤ uT := by
    have h1 : (l : ℝ) * Real.log lam < Real.log (uT / ωbar) := by
      have := mul_lt_mul_of_neg_right hl_lt hlog_lam_neg
      rwa [div_mul_cancel₀ _ hlog_lam_neg.ne] at this
    have h2 : lam ^ l ≤ uT / ωbar := by
      rw [← Real.exp_log hlam0, ← Real.exp_nat_mul, ← Real.exp_log (div_pos huT_pos hωbar)]
      exact (Real.exp_lt_exp.mpr h1).le
    exact (le_div_iff₀ hωbar).mp h2
  have huT_le_lam_l1 : uT ≤ lam ^ l * ωbar / lam := by
    have h1 : Real.log (uT / ωbar) ≤ ((l : ℝ) - 1) * Real.log lam := by
      have := mul_le_mul_of_nonpos_right hl_ge hlog_lam_neg.le
      rwa [div_mul_cancel₀ _ hlog_lam_neg.ne] at this
    have hl1 : 1 ≤ l := Nat.succ_le_succ (Nat.zero_le _)
    have h2 : uT / ωbar ≤ lam ^ (l - 1) := by
      rw [← Real.exp_log (div_pos huT_pos hωbar), ← Real.exp_log hlam0, ← Real.exp_nat_mul]
      have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl1, Nat.cast_one]
      rw [hcast]; exact Real.exp_le_exp.mpr h1
    have hpow_eq : lam ^ (l - 1) = lam ^ l / lam := by
      conv_rhs => rw [← Nat.sub_add_cancel hl1, pow_succ, mul_div_cancel_right₀ _ hlam0.ne']
    rw [hpow_eq] at h2
    calc uT ≤ (lam ^ l / lam) * ωbar := (div_le_iff₀ hωbar).mp h2
      _ = lam ^ l * ωbar / lam := by ring
  have htail : ωbar * (gam1 - 1) * (lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam)) *
        ProbabilityTheory.cdf (M.sizeLaw i₀) ωbar ≤
      target := by
    have hdy := intSize_dyadic_tail_lower hTyp ⟨hωbar, le_rfl⟩ l
    have hmono := intSize_mono (M.sizeLaw i₀) (show ωbar * lam ^ l ≤ uT by linarith)
    exact hdy.trans (hmono.trans_eq hint_uT)
  have hlam_gam2_pow : (lam / gam2) ^ l ≤ Q / (T : ℝ) := by
    have hden_pos1 : 0 < ωbar * (gam1 - 1) * lam * M.p i₀ *
        ProbabilityTheory.cdf (M.sizeLaw i₀) ωbar := by
      have : 0 < gam1 - 1 := sub_pos.mpr hgam1
      positivity
    have hden_pos2 : 0 < gam2 - lam := sub_pos.mpr (hlam1.trans hgam2)
    have hpow1 : (lam / gam2) ^ (l + 1) * (gam2 / (gam2 - lam)) =
        (lam / gam2) ^ l * (lam / (gam2 - lam)) := by
      rw [pow_succ]; field_simp [hden_pos2.ne', (zero_lt_one.trans hgam2).ne']
    rw [mul_assoc (ωbar * (gam1 - 1)), hpow1] at htail
    rw [le_div_iff₀ hT_r, le_div_iff₀' hden_pos1]
    calc ωbar * (gam1 - 1) * lam * M.p i₀ * ProbabilityTheory.cdf (M.sizeLaw i₀) ωbar *
          ((lam / gam2) ^ l * (T : ℝ))
        = (T : ℝ) * M.p i₀ * (gam2 - lam) *
            (ωbar * (gam1 - 1) * ((lam / gam2) ^ l * (lam / (gam2 - lam))) *
              ProbabilityTheory.cdf (M.sizeLaw i₀) ωbar) := by
          field_simp [hden_pos2.ne']
      _ ≤ (T : ℝ) * M.p i₀ * (gam2 - lam) * target := by
          refine mul_le_mul_of_nonneg_left htail (by positivity)
      _ = cSc0 * (gam2 - lam) := by
          dsimp only [target]; field_simp [hT_r.ne', hp0.ne']
  have hlam_rpow : lam / gam2 = lam ^ (1 + α) := by
    rw [Real.rpow_add hlam0, Real.rpow_one, lam_rpow_alpha_eq hlam0 hlam1 hgam2, div_eq_mul_inv]
  have hpow_rpow : (lam ^ l) ^ (1 + α) ≤ Q / (T : ℝ) := by
    calc (lam ^ l) ^ (1 + α) = (lam ^ (l : ℝ)) ^ (1 + α) := by rw [Real.rpow_natCast]
      _ = lam ^ ((l : ℝ) * (1 + α)) := (Real.rpow_mul hlam0.le _ _).symm
      _ = (lam ^ (1 + α)) ^ (l : ℝ) := by rw [mul_comm, Real.rpow_mul hlam0.le]
      _ = (lam / gam2) ^ l := by rw [← hlam_rpow, Real.rpow_natCast]
      _ ≤ Q / (T : ℝ) := hlam_gam2_pow
  have hlam_l_rpow : lam ^ l ≤ (Q / (T : ℝ)) ^ (1 / (1 + α)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (pow_pos hlam0 l).le _) hpow_rpow
      (one_div_pos.mpr h1α_pos).le
    rwa [← Real.rpow_mul (pow_pos hlam0 l).le, mul_one_div_cancel h1α_pos.ne',
      Real.rpow_one] at h
  have hinv_lam_l : (Q / (T : ℝ)) ^ (-(1 / (1 + α))) ≤ (lam ^ l)⁻¹ := by
    rw [Real.rpow_neg (div_pos hQ_pos hT_r).le]
    exact inv_anti₀ (pow_pos hlam0 l) hlam_l_rpow
  have hQ_rpow_eq : (Q / (T : ℝ)) ^ (-(1 / (1 + α))) =
      Q ^ (-(1 / (1 + α))) * (T : ℝ) ^ (1 / (1 + α)) := by
    rw [Real.rpow_neg (div_pos hQ_pos hT_r).le, Real.div_rpow hQ_pos.le hT_r.le,
      Real.rpow_neg hQ_pos.le]
    field_simp [(Real.rpow_pos_of_pos hQ_pos _).ne', (Real.rpow_pos_of_pos hT_r _).ne']
  have hM1_le := hTyp.typicalM1_mul_integral_le ⟨huT_pos, huT_le⟩
  change typicalM1 lam gam1 gam2 * intSize (M.sizeLaw i₀) uT ≤
    uT * ProbabilityTheory.cdf (M.sizeLaw i₀) uT at hM1_le
  rw [hint_uT] at hM1_le
  have hcdf_ge : typicalM1 lam gam1 gam2 * cSc0 / ((T : ℝ) * M.p i₀ * uT) ≤
      ProbabilityTheory.cdf (M.sizeLaw i₀) uT := by
    rw [div_le_iff₀ (mul_pos (mul_pos hT_r hp0) huT_pos)]
    dsimp only [target] at hM1_le
    calc typicalM1 lam gam1 gam2 * cSc0
        = (T : ℝ) * M.p i₀ * (typicalM1 lam gam1 gam2 * (cSc0 / ((T : ℝ) * M.p i₀))) := by
          field_simp [hT_r.ne', hp0.ne']
      _ ≤ (T : ℝ) * M.p i₀ * (uT * ProbabilityTheory.cdf (M.sizeLaw i₀) uT) :=
          mul_le_mul_of_nonneg_left hM1_le (by positivity)
      _ = _ := by ring
  have hinv_uT : lam / (lam ^ l * ωbar) ≤ uT⁻¹ := by
    rw [show lam / (lam ^ l * ωbar) = (lam ^ l * ωbar / lam)⁻¹ by
      field_simp [hlam0.ne', hωbar.ne', (pow_pos hlam0 l).ne']]
    exact inv_anti₀ huT_pos huT_le_lam_l1
  have hpref_nn : 0 ≤ typicalM1 lam gam1 gam2 * cSc0 * M.r i₀ j₀ * lam / ωbar := by positivity
  calc C₀ * (T : ℝ) ^ (1 / (1 + α))
      = (typicalM1 lam gam1 gam2 * cSc0 * M.r i₀ j₀ * lam / ωbar) *
          (Q / (T : ℝ)) ^ (-(1 / (1 + α))) := by
        dsimp only [C₀]; rw [hQ_rpow_eq]; ring
    _ ≤ (typicalM1 lam gam1 gam2 * cSc0 * M.r i₀ j₀ * lam / ωbar) * (lam ^ l)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_lam_l hpref_nn
    _ = (typicalM1 lam gam1 gam2 * cSc0 * M.r i₀ j₀) * (lam / (lam ^ l * ωbar)) := by
        field_simp [hωbar.ne', (pow_pos hlam0 l).ne']
    _ ≤ (typicalM1 lam gam1 gam2 * cSc0 * M.r i₀ j₀) * uT⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_uT (by positivity)
    _ = (T : ℝ) * M.p i₀ * M.r i₀ j₀ *
          (typicalM1 lam gam1 gam2 * cSc0 / ((T : ℝ) * M.p i₀ * uT)) := by
        field_simp [hT_r.ne', hp0.ne', huT_pos.ne']
    _ ≤ (T : ℝ) * M.p i₀ * M.r i₀ j₀ * ProbabilityTheory.cdf (M.sizeLaw i₀) uT :=
        mul_le_mul_of_nonneg_left hcdf_ge (by positivity)

/-! ### Main prophet lower bound and asymptotic optimality (Theorem 2) -/

/-- Asymptotic prophet lower bound: under typical-class regularity,
`0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar`, nonnegative capacities `c`, and an active `(i, j)`
pair with `0 < M.p i`, `0 < M.r i j`, and `0 < c j`, there exist `α > 0` satisfying
`1 / gam2 = lam ^ α`, `C > 0`, and `T₀ : ℕ` such that
`C * (T : ℝ) ^ (1 / (1 + α)) ≤ expectedOfflineVal M.arrivalMeasure c T` for all `T ≥ T₀`. -/
theorem finiteSupport_expectedOfflineVal_lower {m n : ℕ} (M : FiniteRewardModel m n)
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    (hpos : ∃ i j, 0 < M.p i ∧ 0 < M.r i j ∧ 0 < c j) :
    ∃ α C : ℝ, ∃ T₀ : ℕ, 0 < α ∧ 1 / gam2 = lam ^ α ∧ 0 < C ∧
      ∀ T : ℕ, T₀ ≤ T → C * (T : ℝ) ^ (1 / (1 + α)) ≤ expectedOfflineVal M.arrivalMeasure c T := by
  obtain ⟨i₀, j₀, hp0, hr0, hc0⟩ := hpos
  let cSplit : Fin n → Fin m → ℝ := fun i j ↦ if i = i₀ ∧ j = j₀ then c j₀ else 0
  have hcRow_eq : cSplit i₀ = fun j ↦ if j = j₀ then c j₀ else 0 := by
    ext j; simp [cSplit]
  have hcSplit : IsCapSplit c cSplit := (isCapSplit_iff c cSplit).mpr ⟨fun i j ↦ by
    dsimp [cSplit]; split_ifs
    · exact hc0.le
    · exact le_rfl, fun j ↦ by
    rw [Finset.sum_eq_single i₀]
    · dsimp [cSplit]; split_ifs with hij
      · rw [hij.2]
      · exact hc j
    · intro i _ hi; simp [cSplit, hi]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim⟩
  have hsub := finiteSupport_subLPVal_single_lower M i₀ j₀ hp0 hr0 hc0 (hTyp i₀) (hω i₀)
  rcases hsub with ⟨hα_pos, hlamα, hC₀_pos, hLP_lb⟩
  set α : ℝ := -Real.log gam2 / Real.log lam
  set cSc0 : ℝ := c j₀ / M.b i₀ j₀
  set Q : ℝ := (cSc0 * (gam2 - lam)) /
    (ωbar * (gam1 - 1) * lam * M.p i₀ * ProbabilityTheory.cdf (M.sizeLaw i₀) ωbar)
  set C₀ : ℝ := (typicalM1 lam gam1 gam2 * cSc0 * M.r i₀ j₀ * lam / ωbar) * Q ^ (-(1 / (1 + α)))
  have hcRow_nn : ∀ j, 0 ≤ cSplit i₀ j := fun j ↦ (isCapSplit_iff c cSplit).mp hcSplit |>.1 i₀ j
  let A : ℝ := ∑ k : Fin m, sortedReward M i₀ k.1 *
    (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))
  let K : ℕ := atp1SubCutIndex M i₀ (cSplit i₀) ωbar
  have htypM_gt : 1 < typicalM lam gam1 gam2 :=
    one_lt_typicalM (hTyp i₀).lam_pos (hTyp i₀).lam_lt_one (hTyp i₀).one_lt_gam1
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ by
    refine mul_nonneg (sortedReward_nonneg M i₀ k.1) ?_
    nlinarith [htypM_gt, (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
  let E : ℝ := A + subMaxReward M i₀ * (K : ℝ) + 1
  have hE_pos : 0 < E := by
    have : 0 ≤ subMaxReward M i₀ * (K : ℝ) :=
      mul_nonneg (subMaxReward_nonneg M i₀) (Nat.cast_nonneg K)
    linarith
  have hr_pos : 0 < 1 / (1 + α) := one_div_pos.mpr (by linarith)
  let ε : ℝ := (C₀ / 2) / (2 * E)
  have hε_pos : 0 < ε := by positivity
  have hlo : ∀ᶠ T : ℕ in atTop, ‖Real.log (T : ℝ)‖ ≤ ε * ‖(T : ℝ) ^ (1 / (1 + α))‖ :=
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hr_pos).bound hε_pos)
  rcases Filter.eventually_atTop.mp hlo with ⟨T₁, hT₁⟩
  have htend_pow : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (1 / (1 + α))) atTop atTop :=
    (tendsto_rpow_atTop hr_pos).comp tendsto_natCast_atTop_atTop
  rcases Filter.eventually_atTop.mp (htend_pow.eventually_ge_atTop (4 * E / C₀)) with ⟨T₂, hT₂⟩
  refine ⟨α, C₀ / 2, max K (max (max T₁ T₂) 1), hα_pos, hlamα, by linarith, fun T hT ↦ ?_⟩
  have hTK : K ≤ T := (le_max_left K _).trans hT
  have hT1 : T₁ ≤ T := (le_max_left T₁ T₂ |>.trans (le_max_left _ 1) |>.trans
    (le_max_right K _) |>.trans hT)
  have hT2 : T₂ ≤ T := (le_max_right T₁ T₂ |>.trans (le_max_left _ 1) |>.trans
    (le_max_right K _) |>.trans hT)
  have hT_ge1 : 1 ≤ T := (le_max_right (max T₁ T₂) 1 |>.trans (le_max_right K _) |>.trans hT)
  have hT_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_ge1
  have hLP_T : C₀ * (T : ℝ) ^ (1 / (1 + α)) ≤ subLPVal M i₀ (cSplit i₀) T := by
    have hTK' : atp1SubCutIndex M i₀ (fun j ↦ if j = j₀ then c j₀ else 0) ωbar ≤ T := by
      dsimp only [K] at hTK
      rwa [hcRow_eq] at hTK
    rw [hcRow_eq]
    exact hLP_lb T hTK'
  have hreg_sub := atp1_sub_regret_le M i₀ (cSplit i₀) hcRow_nn (hTyp i₀) (hω i₀) T
  have hsub_le_pol : atp1SubVal M T i₀ (cSplit i₀) ≤
      expectedPolicyReward M.arrivalMeasure (atp1Policy M cSplit T) := by
    rw [expectedPolicyReward_atp1Policy_eq_sum]
    exact Finset.single_le_sum (fun i _ ↦ (atp1SubVal_bounds M T i (cSplit i)).1)
      (Finset.mem_univ i₀)
  have hpol_le_off : expectedPolicyReward M.arrivalMeasure (atp1Policy M cSplit T) ≤
      expectedOfflineVal M.arrivalMeasure c T := by
    rw [← sub_nonneg, ← regret_def]
    exact M.regret_nonneg (atp1Policy_isFeasible M hcSplit T)
  have hlog_bd : Real.log T ≤ ε * (T : ℝ) ^ (1 / (1 + α)) := by
    have h := hT₁ T hT1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hT_ge1)),
      abs_of_nonneg (Real.rpow_nonneg hT_r.le _)] at h
    exact h
  have hpow_ge : 4 * E / C₀ ≤ (T : ℝ) ^ (1 / (1 + α)) := hT₂ T hT2
  have herr_bd : A * (Real.log T + 1) + subMaxReward M i₀ * (K : ℝ) ≤
      (C₀ / 2) * (T : ℝ) ^ (1 / (1 + α)) := by
    have hlog_ge0 : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr hT_ge1)
    have h1 : A * (Real.log T + 1) + subMaxReward M i₀ * (K : ℝ) ≤ (Real.log T + 1) * E := by
      have hA_le : A ≤ E := by
        have : 0 ≤ subMaxReward M i₀ * (K : ℝ) :=
          mul_nonneg (subMaxReward_nonneg M i₀) (Nat.cast_nonneg K)
        dsimp only [E]; linarith
      nlinarith [show subMaxReward M i₀ * (K : ℝ) ≤ E - A from by dsimp only [E]; linarith]
    have h2 : Real.log T * E ≤ (C₀ / 4) * (T : ℝ) ^ (1 / (1 + α)) := by
      calc Real.log T * E ≤ (ε * (T : ℝ) ^ (1 / (1 + α))) * E :=
            mul_le_mul_of_nonneg_right hlog_bd hE_pos.le
        _ = (C₀ / 4) * (T : ℝ) ^ (1 / (1 + α)) := by
            dsimp only [ε]; field_simp [hE_pos.ne']; ring
    have h3 : E ≤ (C₀ / 4) * (T : ℝ) ^ (1 / (1 + α)) := by
      calc E = (C₀ / 4) * (4 * E / C₀) := by field_simp [hC₀_pos.ne']
        _ ≤ (C₀ / 4) * (T : ℝ) ^ (1 / (1 + α)) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    linarith
  linarith

/-- Asymptotic optimality of `ATP₁`: choosing an optimal capacity split `cStar T` at each
horizon `T`, the competitive ratio
`\mathbb{E}[V^{\mathrm{ATP}_1}(\mathbf{I})] / \mathbb{E}[V^{\mathrm{off}}(\mathbf{I})]`
converges to `1` as `T \to \infty`. -/
theorem atp1_expectedPolicyReward_ratio_tendsto_one {m n : ℕ} (M : FiniteRewardModel m n)
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    (hpos : ∃ i j, 0 < M.p i ∧ 0 < M.r i j ∧ 0 < c j) :
    ∃ cStar : ℕ → Fin n → Fin m → ℝ,
      (∀ T, IsCapSplit c (cStar T)) ∧
      Tendsto (fun T : ℕ ↦
        expectedPolicyReward M.arrivalMeasure (atp1Policy M (cStar T) T) /
          expectedOfflineVal M.arrivalMeasure c T) atTop (𝓝 1) := by
  classical
  let pickSplit : ∀ T : ℕ, {cS : Fin n → Fin m → ℝ // IsCapSplit c cS ∧
      regret M.arrivalMeasure c (atp1Policy M cS T) ≤
        (∑ i : Fin n, ∑ k : Fin m, sortedReward M i k.1 *
          (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))) *
            (Real.log (T : ℝ) + 1) +
          ∑ i : Fin n, subMaxReward M i * (atp1SubCutIndex M i c ωbar : ℝ)} := fun T ↦
    let h := regret_atp1Policy_le M hc hTyp hω T
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.2⟩
  refine ⟨fun T ↦ (pickSplit T).1, fun T ↦ (pickSplit T).2.1, ?_⟩
  obtain ⟨α, C, T₀, hα, _, hC, hlow⟩ :=
    finiteSupport_expectedOfflineVal_lower M hc hTyp hω hpos
  let A : ℝ := ∑ i : Fin n, ∑ k : Fin m, sortedReward M i k.1 *
    (((k.1 : ℝ) + 2) * typicalM lam gam1 gam2 - ((k.1 : ℝ) + 1))
  let B : ℝ := ∑ i : Fin n, subMaxReward M i * (atp1SubCutIndex M i c ωbar : ℝ)
  have hA_nn : 0 ≤ A := by
    rcases hpos with ⟨i₀, _, _, _, _⟩
    have htypM_gt : 1 < typicalM lam gam1 gam2 :=
      one_lt_typicalM (hTyp i₀).lam_pos (hTyp i₀).lam_lt_one (hTyp i₀).one_lt_gam1
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sortedReward_nonneg M i k.1)
        (by nlinarith [htypM_gt, (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)])
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (subMaxReward_nonneg M i) (Nat.cast_nonneg _)
  have hr_pos : 0 < 1 / (1 + α) := one_div_pos.mpr (by linarith)
  let g : ℕ → ℝ := fun T ↦ (A * (Real.log (T : ℝ) + 1) + B) / (C * (T : ℝ) ^ (1 / (1 + α)))
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have hlog_o : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ) ^ (1 / (1 + α)))
        atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop hr_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have hpow_tend : Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ (1 / (1 + α)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop hr_pos).comp tendsto_natCast_atTop_atTop)
    have hg_eq : g = fun T : ℕ ↦ (A / C) * (Real.log (T : ℝ) / (T : ℝ) ^ (1 / (1 + α))) +
        ((A + B) / C) * ((T : ℝ) ^ (1 / (1 + α)))⁻¹ := by
      ext T; dsimp only [g]; ring
    rw [hg_eq]
    simpa using ((tendsto_const_nhds.mul hlog_o).add (tendsto_const_nhds.mul hpow_tend))
  have hbound : ∀ᶠ T : ℕ in atTop,
      1 - g T ≤ expectedPolicyReward M.arrivalMeasure (atp1Policy M (pickSplit T).1 T) /
          expectedOfflineVal M.arrivalMeasure c T ∧
        expectedPolicyReward M.arrivalMeasure (atp1Policy M (pickSplit T).1 T) /
          expectedOfflineVal M.arrivalMeasure c T ≤ 1 := by
    refine Filter.eventually_atTop.mpr ⟨max T₀ 1, fun T hT ↦ ?_⟩
    have hT0 : T₀ ≤ T := (le_max_left T₀ 1).trans hT
    have hT1 : 1 ≤ T := (le_max_right T₀ 1).trans hT
    have hT_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
    have hden_pos : 0 < C * (T : ℝ) ^ (1 / (1 + α)) := mul_pos hC (Real.rpow_pos_of_pos hT_r _)
    have hoff_ge : C * (T : ℝ) ^ (1 / (1 + α)) ≤ expectedOfflineVal M.arrivalMeasure c T :=
      hlow T hT0
    have hoff_pos : 0 < expectedOfflineVal M.arrivalMeasure c T := hden_pos.trans_le hoff_ge
    have hreg := (pickSplit T).2.2
    have hreg_nn : 0 ≤ regret M.arrivalMeasure c (atp1Policy M (pickSplit T).1 T) :=
      M.regret_nonneg (atp1Policy_isFeasible M (pickSplit T).2.1 T)
    rw [regret_def] at hreg hreg_nn
    have hnum_nn : 0 ≤ A * (Real.log (T : ℝ) + 1) + B :=
      add_nonneg (mul_nonneg hA_nn (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hT1)])) hB_nn
    have hdiv_le : regret M.arrivalMeasure c (atp1Policy M (pickSplit T).1 T) /
          expectedOfflineVal M.arrivalMeasure c T ≤ g T := by
      rw [regret_def]
      exact (div_le_div_of_nonneg_right hreg hoff_pos.le).trans
        (div_le_div_of_nonneg_left hnum_nn hden_pos hoff_ge)
    have hrat_eq : 1 - expectedPolicyReward M.arrivalMeasure (atp1Policy M (pickSplit T).1 T) /
          expectedOfflineVal M.arrivalMeasure c T =
        regret M.arrivalMeasure c (atp1Policy M (pickSplit T).1 T) /
          expectedOfflineVal M.arrivalMeasure c T := by
      rw [regret_def, one_sub_div hoff_pos.ne']
    constructor
    · linarith
    · exact (div_le_one hoff_pos).mpr (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hg_tend)
    tendsto_const_nhds (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

end Papers.arxiv_2012_07933

end
