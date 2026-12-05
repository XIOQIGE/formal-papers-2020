module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yida Wang, Shihao Yan, Weiwei Yang, Yueming
   Cai, "Covert Communications with Constrained Age of Information", arXiv:2006.12159 (v1),
   https://arxiv.org/abs/2006.12159. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12159.CovertDesign

import Mathlib.Topology.Order.Compact

/-!
# Counterexample to Theorem 4 Eq. (25)

This module formalizes the concrete rational-parameter counterexample showing that Eq. `(25)`
(`creation1.tex:375-377`) maximizes the literal Eq. `(21)` expression `paperFormulaEq12` rather
than the true expected detection error probability `expectedMinDetectionError`.

## Main declarations

- `Papers.arxiv_2006_12159.counterexample_theorem4_eq376`: counterexample at
  $P_A = P_B = \lambda_{AW} = \lambda_{BW} = \lambda_{AB} = \lambda_{BB} = R = \phi = 1$,
  $\sigma_B^2 = 0$, and $\delta = 6$ showing that maximizing `paperFormulaEq12` on $[1/3, 1/2)$
  yields $p_{\mathrm{paper}} < 2/5$, whereas the true optimal transmit probability $p^* = p''$
  satisfies $5/12 < p'' < 1/2$ and achieves strictly higher expected detection error probability.

## Source correspondence

- Eq. `(25)` (`creation1.tex:375-377`): `counterexample_theorem4_eq376`.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2006_12159

/-! ### Theorem 4 Eq. (25) Discrepancy Counterexample -/

section Eq376Erratum

/-- Closed-form polynomial ratio for `expTailFactor 1 1 1 1 p` when $p \in (0, 1)$. -/
private lemma expTailFactor_unit_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    expTailFactor 1 1 1 1 p = (p / (1 - p)) ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hθ1 : expDetectionRatio 1 1 1 1 = 1 / 2 := by
    rw [expDetectionRatio_def]
    norm_num
  rw [expTailFactor_def, hθ1]
  have hlog_inv : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by
    rw [← Real.log_inv, inv_div]
  have harg : -(1 / (1 - (1 / 2 : ℝ))) * Real.log ((1 - p) / p) =
      Real.log (((p / (1 - p)) : ℝ) ^ (2 : ℕ)) := by
    rw [hlog_inv, Real.log_pow]
    norm_num
  rw [harg, Real.exp_log (sq_pos_of_pos (div_pos hp0 h1p))]

/-- Closed-form polynomial ratio for `expectedMinDetectionError 1 1 1 1 p` when
$p \in (0, 1/2)$. -/
private lemma expectedMinDetectionError_unit_eq {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    expectedMinDetectionError 1 1 1 1 p =
      p - (1 - p) * (1 / 2) * (p / (1 - p)) ^ 2 := by
  have hθ1 : expDetectionRatio 1 1 1 1 = 1 / 2 := by
    rw [expDetectionRatio_def]
    norm_num
  rw [expectedMinDetectionError_def, ite_eq_left hp_half, hθ1,
    expTailFactor_unit_eq hp0 (hp_half.trans (by norm_num))]
  ring

/-- Closed-form polynomial ratio for `paperFormulaEq12 1 1 1 1 p` when $p \in (0, 1/2)$. -/
private lemma paperFormulaEq12_unit_eq {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    paperFormulaEq12 1 1 1 1 p =
      (1 - p) * (1 / 2) * (p / (1 - p)) ^ 2 + p * (1 - (p / (1 - p)) ^ 2) := by
  have hdiff := (expectedMinDetectionError_lt_paperFormulaEq12 (P_A := 1) (P_B := 1)
    (lam_AW := 1) (lam_BW := 1) hp_half).1
  rw [expectedMinDetectionError_unit_eq hp0 hp_half,
    expTailFactor_unit_eq hp0 (hp_half.trans (by norm_num))] at hdiff
  linarith

/-- Derivative of `covertObjectiveLeft (1 / 2) p` for $p \in (0, 1)$. -/
private lemma covertObjectiveLeftDeriv_half_unit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    covertObjectiveLeftDeriv (1 / 2) p =
      (2 - 6 * p + 3 * p ^ 2) / (2 * (1 - p) ^ 2) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hlog_inv : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by
    rw [← Real.log_inv, inv_div]
  have hφ : Real.exp (-(1 / (1 - (1 / 2 : ℝ))) * Real.log ((1 - p) / p)) =
      (p / (1 - p)) ^ 2 := by
    have harg : -(1 / (1 - (1 / 2 : ℝ))) * Real.log ((1 - p) / p) =
        Real.log (((p / (1 - p)) : ℝ) ^ (2 : ℕ)) := by
      rw [hlog_inv, Real.log_pow]
      norm_num
    rw [harg, Real.exp_log (sq_pos_of_pos (div_pos hp0 h1p))]
  rw [covertObjectiveLeftDeriv_def, hφ]
  field_simp [hp0.ne', h1p.ne']
  ring

/-- **Theorem 4 Eq. `(25)` Discrepancy Counterexample** (`creation1.tex:375-377`): at
$P_A = P_B = \lambda_{AW} = \lambda_{BW} = \lambda_{AB} = \lambda_{BB} = R = \phi = 1$,
$\sigma_B^2 = 0$, and $\delta = 6$ (so $q = 1/2$, $p^\dagger = 1/(q\delta) = 1/3 < 1/2$,
$\delta > 2$, and $P_A > \rho_2$), maximizing the literal Eq. `(21)` expression
`paperFormulaEq12` on $[1/3, 1/2)$ attains a maximum $p_{\mathrm{paper}} < 2/5$, whereas the true
optimal transmit probability $p^* = p''$ satisfies $5/12 < p'' < 1/2$, $p_{\mathrm{paper}} \ne p''$,
and $\overline{\xi^*}(p_{\mathrm{paper}}) < \overline{\xi^*}(p'')$. -/
theorem counterexample_theorem4_eq376 :
    let q := decodingSuccessProb 1 1 1 0 1 1 1
    let pOpt := optimalTransmitProb 1 1 1 0 1 1 1 1 1 6
    q = 1 / 2 ∧
      pDagger q 6 = 1 / 3 ∧
      (1 / 3 : ℝ) < 1 / 2 ∧
      (2 : ℝ) < 6 ∧
      powerThresholdOfTarget 1 1 0 1 1 1 (2 / 6) < 1 ∧
      (∃ p_paper ∈ Set.Ico (1 / 3 : ℝ) (1 / 2),
        IsMaxOn (paperFormulaEq12 1 1 1 1) (Set.Ico (1 / 3 : ℝ) (1 / 2)) p_paper) ∧
      (∀ p_paper ∈ Set.Ico (1 / 3 : ℝ) (1 / 2),
        IsMaxOn (paperFormulaEq12 1 1 1 1) (Set.Ico (1 / 3 : ℝ) (1 / 2)) p_paper →
        p_paper < 2 / 5 ∧
          (5 / 12 < pOpt ∧ pOpt < 1 / 2) ∧
          p_paper ≠ pOpt ∧
          expectedMinDetectionError 1 1 1 1 p_paper < expectedMinDetectionError 1 1 1 1 pOpt) := by
  dsimp only
  have hβ : sinrThreshold 1 = 1 := by
    rw [sinrThreshold_def]
    norm_num
  have hq_val : decodingSuccessProb 1 1 1 0 1 1 1 = 1 / 2 := by
    rw [decodingSuccessProb_def, hβ]
    norm_num
  have hpd_val : pDagger (decodingSuccessProb 1 1 1 0 1 1 1) 6 = 1 / 3 := by
    rw [hq_val, pDagger_def]
    norm_num
  have hρ₂_lt : powerThresholdOfTarget 1 1 0 1 1 1 (2 / 6) < 1 := by
    have hα2 : 2 / 6 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [powerThresholdOfTarget_lt_iff one_pos zero_le_one zero_le_one le_rfl one_pos one_pos
      one_pos (Or.inl (by norm_num)) hα2, hq_val]
    norm_num
  have hθ1 : expDetectionRatio 1 1 1 1 = 1 / 2 := by
    rw [expDetectionRatio_def]
    norm_num
  have hpStar_bounds : 5 / 12 < interiorOptTransmitProb (1 / 2) ∧
      interiorOptTransmitProb (1 / 2) < 1 / 2 := by
    have hθ_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hspec := interiorOptTransmitProb_spec hθ_mem
    have hpos_512 : 0 < covertObjectiveLeftDeriv (1 / 2) (5 / 12) := by
      rw [covertObjectiveLeftDeriv_half_unit (by norm_num) (by norm_num)]
      norm_num
    have hanti := strictAntiOn_covertObjectiveLeftDeriv hθ_mem
    have hlt_512 : 5 / 12 < interiorOptTransmitProb (1 / 2) := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq, hspec.2] at hpos_512
        linarith
      · linarith [hanti ⟨hspec.1.1, hspec.1.2.trans (by norm_num)⟩
          ⟨by norm_num, by norm_num⟩ hlt, hspec.2]
    exact ⟨hlt_512, hspec.1.2⟩
  have hpOpt_eq : optimalTransmitProb 1 1 1 0 1 1 1 1 1 6 =
      interiorOptTransmitProb (1 / 2) := by
    have hthm4 := theorem4_regime3_pDoubleDagger one_pos one_pos zero_le_one le_rfl
      one_pos one_pos one_pos one_pos one_pos (Or.inl (by norm_num))
      (by norm_num : (2 : ℝ) < 6) hρ₂_lt
    dsimp only at hthm4
    rw [hthm4.1, hthm4.2.1, pDoublePrime_def, hpd_val, hθ1]
    exact max_eq_right (by linarith [hpStar_bounds.1])
  let gPoly : ℝ → ℝ := fun p ↦
    (1 - p) * (1 / 2) * (p / (1 - p)) ^ 2 + p * (1 - (p / (1 - p)) ^ 2)
  have hg_cont : ContinuousOn gPoly (Set.Icc (1 / 3 : ℝ) (1 / 2)) := by
    intro p hp
    have h1p : 1 - p ≠ 0 := by linarith [hp.2]
    refine ContinuousAt.continuousWithinAt ?_
    dsimp only [gPoly]
    fun_prop (disch := assumption)
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by norm_num)) hg_cont
  have hg_one_third : gPoly (1 / 3) = 1 / 3 := by
    dsimp only [gPoly]
    norm_num
  have hg_half : gPoly (1 / 2) = 1 / 4 := by
    dsimp only [gPoly]
    norm_num
  have hp₀_lt_half : p₀ < 1 / 2 := by
    refine lt_of_le_of_ne hp₀_mem.2 ?_
    intro heq
    have hle := isMaxOn_iff.1 hp₀_max (1 / 3) ⟨le_rfl, by norm_num⟩
    rw [heq, hg_one_third, hg_half] at hle
    norm_num at hle
  have hex_paper : ∃ p_paper ∈ Set.Ico (1 / 3 : ℝ) (1 / 2),
      IsMaxOn (paperFormulaEq12 1 1 1 1) (Set.Ico (1 / 3 : ℝ) (1 / 2)) p_paper := by
    refine ⟨p₀, ⟨hp₀_mem.1, hp₀_lt_half⟩, ?_⟩
    rw [isMaxOn_iff]
    intro p hp
    have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
    have hp₀0 : 0 < p₀ := lt_of_lt_of_le (by norm_num) hp₀_mem.1
    rw [paperFormulaEq12_unit_eq hp0 hp.2, paperFormulaEq12_unit_eq hp₀0 hp₀_lt_half]
    exact isMaxOn_iff.1 hp₀_max p ⟨hp.1, hp.2.le⟩
  refine ⟨hq_val, hpd_val, by norm_num, by norm_num, hρ₂_lt, hex_paper, ?_⟩
  intro p_paper hp_mem hp_max
  have hp_paper_lt : p_paper < 2 / 5 := by
    by_contra! hge
    have h199_mem : (199 / 500 : ℝ) ∈ Set.Ico (1 / 3 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hle_199 := isMaxOn_iff.1 hp_max (199 / 500) h199_mem
    have hp0 : 0 < p_paper := lt_of_lt_of_le (by norm_num) hp_mem.1
    rw [paperFormulaEq12_unit_eq (by norm_num) (by norm_num),
      paperFormulaEq12_unit_eq hp0 hp_mem.2] at hle_199
    have h1p : 0 < 1 - p_paper := by linarith [hp_mem.2]
    have hpoly_ge : 0 ≤ 45 * p_paper ^ 3 + 167 * p_paper ^ 2 - 154 * p_paper + 32 := by
      have hfac : 45 * p_paper ^ 3 + 167 * p_paper ^ 2 - 154 * p_paper + 32 =
          (5 * p_paper - 2) * (9 * p_paper ^ 2 + 37 * p_paper - 16) := by ring
      rw [hfac]
      have h1 : 0 ≤ 5 * p_paper - 2 := by linarith
      have h2 : 0 ≤ 9 * p_paper ^ 2 + 37 * p_paper - 16 := by nlinarith
      exact mul_nonneg h1 h2
    have hle_1645 : (1 - p_paper) * (1 / 2) * (p_paper / (1 - p_paper)) ^ 2 +
        p_paper * (1 - (p_paper / (1 - p_paper)) ^ 2) ≤ 16 / 45 := by
      have hdiff : 16 / 45 - ((1 - p_paper) * (1 / 2) * (p_paper / (1 - p_paper)) ^ 2 +
          p_paper * (1 - (p_paper / (1 - p_paper)) ^ 2)) =
          (45 * p_paper ^ 3 + 167 * p_paper ^ 2 - 154 * p_paper + 32) /
            (90 * (1 - p_paper) ^ 2) := by
        field_simp [h1p.ne']
        ring
      have hden : 0 < 90 * (1 - p_paper) ^ 2 := by positivity
      linarith [div_nonneg hpoly_ge hden.le]
    have h199_gt : (16 / 45 : ℝ) <
        (1 - (199 / 500 : ℝ)) * (1 / 2) * ((199 / 500 : ℝ) / (1 - (199 / 500 : ℝ))) ^ 2 +
          (199 / 500 : ℝ) * (1 - ((199 / 500 : ℝ) / (1 - (199 / 500 : ℝ))) ^ 2) := by
      norm_num
    linarith
  have hpOpt_bounds : 5 / 12 < optimalTransmitProb 1 1 1 0 1 1 1 1 1 6 ∧
      optimalTransmitProb 1 1 1 0 1 1 1 1 1 6 < 1 / 2 := by
    rw [hpOpt_eq]
    exact hpStar_bounds
  have hne : p_paper ≠ optimalTransmitProb 1 1 1 0 1 1 1 1 1 6 := by
    linarith
  have hthm4 := theorem4_regime3_pDoubleDagger one_pos one_pos zero_le_one le_rfl
    one_pos one_pos one_pos one_pos one_pos (Or.inl (by norm_num))
    (by norm_num : (2 : ℝ) < 6) hρ₂_lt
  dsimp only at hthm4
  have hp_feas : isFeasibleTransmitProb (decodingSuccessProb 1 1 1 0 1 1 1) 6 p_paper := by
    rw [isFeasibleTransmitProb_iff (by rw [hq_val]; norm_num) (by norm_num), hq_val]
    exact ⟨by linarith [hp_mem.1], hp_mem.2.le.trans (by norm_num)⟩
  exact ⟨hp_paper_lt, hpOpt_bounds, hne,
    ((isUniqueOptimalTransmitProb_def _ _ _ _ _ _ _).1 hthm4.2.2).2.2 p_paper hp_feas hne⟩

end Eq376Erratum

end Papers.arxiv_2006_12159
