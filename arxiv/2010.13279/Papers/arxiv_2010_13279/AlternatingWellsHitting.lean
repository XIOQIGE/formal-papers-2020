module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Gallo, G. Iacobelli, G. Ost, D.Y.
   Takahashi, "Self-Switching Markov Chains: Emerging dominance phenomena", arXiv:2010.13279,
   https://arxiv.org/abs/2010.13279, DOI: https://doi.org/10.1016/j.spa.2021.10.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_13279.SingleWellHitting

/-!
# Closed-Form Switching Times for Alternating-Wells SSERWs

This module formalizes the mean switching time definition `awMean` and the exact closed-form
expected switching time formula (`Proposition 4`, `\label{Prop:esp__of_tau_alternating_wells}`)
for the alternating-wells self-switching environment random walk (SSERW) of Gallo, Iacobelli, Ost,
and Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279`,
SPA 2022) under standard Lean axioms:

1. **Mean Switching Time (`awMean`, Section 3.5, `\label{sec:aw}`)**:
   - `awMean N θ`: expected hitting time of `{-2N, 2N}` from `0` for `N ≥ 1` (`0` at `N = 0`).
2. **Closed-Form Expected Switching Time and Symmetry (`\label{Prop:esp__of_tau_alternating_wells}`,
   Section 3.5 & Appendix A `\label{sec:proofs_expectations}`)**:
   - `aw_meanSetHittingTime_ne_top`: finiteness of expected hitting times of `{-2N, 2N}` on
     `[-2N, 2N]` for every `N ≥ 1` and `θ ∈ (0, 1)`.
   - `aw_meanSwitchingTime_eq`: exact closed-form expression for `awMean N θ`, equaling `4 * N ^ 2`
     at `θ = 1 / 2` and `(2θ(1 - θ)/(1 - 2θ)^2)/(θ(θ/(1 - θ))^N + (1 - θ)) * (1 - (θ/(1 - θ))^N)
     * (((1 - θ)/θ)^N - (θ/(1 - θ))^N)` for `θ ≠ 1 / 2`.
   - `awMean_symm`: reflection symmetry `awMean N (unitInterval.symm θ) = awMean N θ` on `(0, 1)`.

## Main declarations

* `Papers.arxiv_2010_13279.awMean`
* `Papers.arxiv_2010_13279.aw_meanSetHittingTime_ne_top`
* `Papers.arxiv_2010_13279.aw_meanSwitchingTime_eq`
* `Papers.arxiv_2010_13279.awMean_symm`

## Source correspondence

* Section 3.5 (`\label{sec:aw}`, `\label{Prop:esp__of_tau_alternating_wells}`) and Appendix A
  (`\label{sec:proofs_expectations}`) in `SSCM_Revised_version.tex` (`arXiv:2010.13279v2`).
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 3.5: Alternating-Wells Mean Switching Time (`awMean`) -/

section AlternatingWellsDefs

/-- Mean switching time `m_N(θ)` of the alternating-wells SSERW at scale `N` (`0` at `N = 0`). -/
noncomputable def awMean (N : ℕ) (θ : unitInterval) : ℝ :=
  if hN : 1 ≤ N then
    meanSwitchingTime (alternatingWellsKernel hN) (sserwOrigin (2 * N)) (sserwBoundary (2 * N)) θ
  else 0

theorem awMean_def (N : ℕ) (θ : unitInterval) :
    awMean N θ = if hN : 1 ≤ N then
      meanSwitchingTime (alternatingWellsKernel hN) (sserwOrigin (2 * N))
        (sserwBoundary (2 * N)) θ
    else 0 := by rfl

@[simp, grind =]
theorem awMean_zero (θ : unitInterval) : awMean 0 θ = 0 := by simp [awMean_def]

@[simp, grind =]
theorem awMean_of_one_le {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval) :
    awMean N θ =
      meanSwitchingTime (alternatingWellsKernel hN) (sserwOrigin (2 * N))
        (sserwBoundary (2 * N)) θ := by
  simp [awMean_def, hN]

end AlternatingWellsDefs

/-! ### Section 3.5 & Appendix A: Proposition 4 (`\label{Prop:esp__of_tau_alternating_wells}`) -/

section AlternatingWellsHitting

private noncomputable def swV (N : ℕ) (θ : unitInterval) (k : ℕ) : ℝ :=
  ((N - k : ℕ) : ℝ) + 2 * ∑ i ∈ Finset.Ico (max 1 k) N,
    ∑ j ∈ Finset.Icc 1 i, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j

private lemma swV_top (N : ℕ) (θ : unitInterval) : swV N θ N = 0 := by simp [swV]

private lemma swV_nonneg (N : ℕ) (θ : unitInterval) (k : ℕ) : 0 ≤ swV N θ k := by
  dsimp only [swV]
  have h1 : (0 : ℝ) ≤ ((N - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ i ∈ Finset.Ico (max 1 k) N,
      ∑ j ∈ Finset.Icc 1 i, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
      pow_nonneg (div_nonneg (sub_nonneg.mpr θ.2.2) θ.2.1) j
  linarith

private lemma swV_sub_succ {N : ℕ} (θ : unitInterval) {k : ℕ} (hk : k < N) :
    swV N θ k - swV N θ (k + 1) =
      if k = 0 then 1
      else 1 + 2 * ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j := by
  dsimp only [swV]
  have hsub : ((N - k : ℕ) : ℝ) - ((N - (k + 1) : ℕ) : ℝ) = 1 := by
    rw [show N - k = (N - (k + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
  split_ifs with hk0
  · subst hk0; simp at hsub ⊢; linarith
  · rw [Nat.max_eq_right (by omega : 1 ≤ k), Nat.max_eq_right (by omega : 1 ≤ k + 1),
      Finset.sum_eq_sum_Ico_succ_bot hk]
    linarith

private lemma swV_pred_top {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval) :
    swV N θ (N - 1) = 1 + 2 * ∑ j ∈ Finset.Ico 1 N, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j := by
  have hd := swV_sub_succ θ (by omega : N - 1 < N)
  rw [show N - 1 + 1 = N by omega, swV_top, sub_zero] at hd
  rw [hd]
  split_ifs with h0
  · have hN1 : N = 1 := by omega
    subst hN1; simp
  · have hIcc : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]

private lemma swV_step {N : ℕ} {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    swV N θ k =
      1 + (θ : ℝ) * swV N θ (k + 1) + (1 - (θ : ℝ)) * swV N θ (k - 1) := by
  have h1 := swV_sub_succ θ hkN
  have h2 := swV_sub_succ θ (by omega : k - 1 < N)
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at h1
  rw [show k - 1 + 1 = k by omega] at h2
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  have hr : (θ : ℝ) * r = 1 - (θ : ℝ) := by dsimp only [r]; field_simp [hθ0.ne']
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    simp only [Nat.sub_self, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton, pow_one] at h1 h2 ⊢
    have h1' : (θ : ℝ) * (swV N θ 1 - swV N θ (1 + 1)) = (θ : ℝ) + 2 * ((θ : ℝ) * r) := by
      rw [h1]; ring
    have h2' : (1 - (θ : ℝ)) * (swV N θ 0 - swV N θ 1) = 1 - (θ : ℝ) := by rw [h2, mul_one]
    linarith [hr]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at h2
    have hsum_diff : (∑ j ∈ Finset.Icc 1 k, r ^ j) - (∑ j ∈ Finset.Icc 1 (k - 1), r ^ j) =
        r ^ k := by
      have hunion : Finset.Icc 1 k = Finset.Icc 1 (k - 1) ∪ {k} := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hunion, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp; omega)),
        Finset.sum_singleton]
      ring
    have hpowk : (θ : ℝ) * r ^ k = (1 - (θ : ℝ)) * r ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [← mul_assoc, hr]
    have hgeom : (1 - r) * ∑ j ∈ Finset.Icc 1 (k - 1), r ^ j = r - r ^ k := by
      have hIcc : Finset.Icc 1 (k - 1) = Finset.Ico 1 k := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sub _ hk1, Finset.sum_range_one, pow_zero]
      by_cases hr1 : r = 1
      · rw [hr1]; simp
      · rw [geom_sum_eq hr1]; field_simp [sub_ne_zero.mpr (Ne.symm hr1)]; ring
    have hgeom' : (2 * (θ : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 (k - 1), r ^ j =
        (1 - (θ : ℝ)) * (1 - r ^ (k - 1)) := by
      have h1r : 2 * (θ : ℝ) - 1 = (θ : ℝ) * (1 - r) := by
        dsimp only [r]; field_simp [hθ0.ne']; ring
      rw [h1r, mul_assoc, hgeom]
      calc (θ : ℝ) * (r - r ^ k) = (θ : ℝ) * r - (θ : ℝ) * r ^ k := by ring
        _ = (1 - (θ : ℝ)) - (1 - (θ : ℝ)) * r ^ (k - 1) := by rw [hr, hpowk]
        _ = (1 - (θ : ℝ)) * (1 - r ^ (k - 1)) := by ring
    have hlin : (θ : ℝ) * (swV N θ k - swV N θ (k + 1)) -
        (1 - (θ : ℝ)) * (swV N θ (k - 1) - swV N θ k) = 1 := by
      rw [h1, h2]
      have := congrArg ((θ : ℝ) * ·) hsum_diff
      linarith [hpowk, hgeom']
    linarith

private noncomputable def swH (N : ℕ) (θ : unitInterval) (k : ℕ) : ℝ :=
  if (θ : ℝ) = 1 / 2 then (k : ℝ) / (N : ℝ)
  else (((1 - (θ : ℝ)) / (θ : ℝ)) ^ k - 1) / (((1 - (θ : ℝ)) / (θ : ℝ)) ^ N - 1)

private lemma swH_zero (N : ℕ) (θ : unitInterval) : swH N θ 0 = 0 := by simp [swH]

private lemma swH_top {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) :
    swH N θ N = 1 := by
  dsimp only [swH]
  split_ifs with hθ
  · exact div_self (by positivity)
  · set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
    have hr1 : r ≠ 1 := fun h1 ↦ hθ (by
      have := (div_eq_one_iff_eq hθ0.ne').mp h1; linarith)
    have hrN : r ^ N - 1 ≠ 0 := fun h0 ↦ hr1
      ((pow_left_inj₀ (div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le) zero_le_one
        (by omega : N ≠ 0)).mp (by simpa only [one_pow] using sub_eq_zero.mp h0))
    exact div_self hrN

private lemma swH_nonneg {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (k : ℕ) :
    0 ≤ swH N θ k := by
  dsimp only [swH]
  split_ifs with hθ
  · positivity
  · set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le
    rcases lt_or_gt_of_ne hθ with hlt | hgt
    · have hr1 : 1 ≤ r := (one_le_div hθ0).mpr (by linarith)
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ hr1)) (sub_nonneg.mpr (one_le_pow₀ hr1))
    · have hr1 : r ≤ 1 := (div_le_one hθ0).mpr (by linarith)
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hr0 hr1))
        (sub_nonpos.mpr (pow_le_one₀ hr0 hr1))

private lemma swH_le_one {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    {k : ℕ} (hk : k ≤ N) : swH N θ k ≤ 1 := by
  dsimp only [swH]
  split_ifs with hθ
  · exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hk)
  · set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le
    rcases lt_or_gt_of_ne hθ with hlt | hgt
    · have hr1 : 1 < r := (one_lt_div hθ0).mpr (by linarith)
      have hden : 0 < r ^ N - 1 := sub_pos.mpr (one_lt_pow₀ hr1 (by omega))
      exact (div_le_one hden).mpr (sub_le_sub_right (pow_le_pow_right₀ hr1.le hk) 1)
    · have hr1 : r < 1 := (div_lt_one hθ0).mpr (by linarith)
      have hden : r ^ N - 1 < 0 := sub_neg.mpr (pow_lt_one₀ hr0 hr1 (by omega))
      rw [div_le_iff_of_neg hden, one_mul, sub_le_sub_iff_right]
      exact pow_le_pow_of_le_one hr0 hr1.le hk

private lemma swH_step {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (_hkN : k < N) :
    (θ : ℝ) * swH N θ (k + 1) + (1 - (θ : ℝ)) * swH N θ (k - 1) = swH N θ k := by
  dsimp only [swH]
  split_ifs with hθ
  · rw [Nat.cast_add_one k, Nat.cast_sub hk1, Nat.cast_one, hθ]
    field_simp [(show (N : ℝ) ≠ 0 by positivity)]; ring
  · set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
    have hr1 : r ≠ 1 := fun h1 ↦ hθ (by
      have := (div_eq_one_iff_eq hθ0.ne').mp h1; linarith)
    have hrN : r ^ N - 1 ≠ 0 := fun h0 ↦ hr1
      ((pow_left_inj₀ (div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le) zero_le_one
        (by omega : N ≠ 0)).mp (by simpa only [one_pow] using sub_eq_zero.mp h0))
    have hr_mul : (θ : ℝ) * r = 1 - (θ : ℝ) := by dsimp only [r]; field_simp [hθ0.ne']
    have hpowk : (θ : ℝ) * r ^ k = (1 - (θ : ℝ)) * r ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [← mul_assoc, hr_mul]
    have hstep : (θ : ℝ) * r ^ (k + 1) + (1 - (θ : ℝ)) * r ^ (k - 1) = r ^ k := by
      calc (θ : ℝ) * r ^ (k + 1) + (1 - (θ : ℝ)) * r ^ (k - 1)
          = ((θ : ℝ) * r) * r ^ k + (θ : ℝ) * r ^ k := by rw [pow_succ, hpowk]; ring
        _ = r ^ k := by rw [hr_mul]; ring
    field_simp [hrN]
    linear_combination hstep

private noncomputable def swLeftProb (N : ℕ) (θ : unitInterval) (y : ℤ) : ℝ :=
  if 0 ≤ y then (θ : ℝ) * (1 - swH N θ y.natAbs)
  else (θ : ℝ) + (1 - (θ : ℝ)) * swH N θ y.natAbs

private lemma swLeftProb_bot {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) :
    swLeftProb N θ (-(N : ℤ)) = 1 := by
  dsimp only [swLeftProb]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Int.natAbs_neg, Int.natAbs_natCast, swH_top hN hθ0]
  ring

private lemma swLeftProb_top {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) :
    swLeftProb N θ (N : ℤ) = 0 := by
  simp [swLeftProb, swH_top hN hθ0]

private lemma swLeftProb_nonneg {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    {y : ℤ} (hy_lo : -(N : ℤ) ≤ y) (hy_hi : y ≤ (N : ℤ)) : 0 ≤ swLeftProb N θ y := by
  dsimp only [swLeftProb]
  have hyN : y.natAbs ≤ N := by omega
  split_ifs
  · exact mul_nonneg θ.2.1 (sub_nonneg.mpr (swH_le_one hN hθ0 hyN))
  · exact add_nonneg θ.2.1 (mul_nonneg (sub_nonneg.mpr θ.2.2) (swH_nonneg hN hθ0 _))

private lemma swLeftProb_step {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    {y : ℤ} (hy_lo : -(N : ℤ) < y) (hy_hi : y < (N : ℤ)) :
    (singleWellRightProb y θ : ℝ) * swLeftProb N θ (y + 1) +
      (1 - (singleWellRightProb y θ : ℝ)) * swLeftProb N θ (y - 1) = swLeftProb N θ y := by
  dsimp only [swLeftProb]
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · rw [singleWellRightProb_of_le_zero hy_neg.le, unitInterval.coe_symm_eq]
    have hy_not : ¬ (0 ≤ y) := by omega
    have hl_not : ¬ (0 ≤ y - 1) := by omega
    have hkl : (y - 1).natAbs = y.natAbs + 1 := by omega
    have hkr : (y + 1).natAbs = y.natAbs - 1 := by omega
    have hr_branch : (if 0 ≤ y + 1 then (θ : ℝ) * (1 - swH N θ (y + 1).natAbs)
        else (θ : ℝ) + (1 - (θ : ℝ)) * swH N θ (y + 1).natAbs) =
        (θ : ℝ) + (1 - (θ : ℝ)) * swH N θ (y.natAbs - 1) := by
      split_ifs with h0
      · have hy1 : y + 1 = 0 := by omega
        have hy_abs : y.natAbs - 1 = 0 := by omega
        simp [hy1, hy_abs, swH_zero]
      · rw [hkr]
    simp only [hy_not, hl_not, ↓reduceIte, hkl, sub_sub_cancel]
    rw [hr_branch]
    linear_combination (1 - (θ : ℝ)) *
      swH_step hN hθ0 (by omega : 1 ≤ y.natAbs) (by omega : y.natAbs < N)
  · rw [singleWellRightProb_of_le_zero le_rfl, unitInterval.coe_symm_eq]
    simp only [zero_add, zero_sub, le_refl, ↓reduceIte, Int.natAbs_zero, swH_zero, sub_zero,
      mul_one, zero_le_one, Int.natAbs_one, not_le.mpr (by omega : (-1 : ℤ) < 0), Int.natAbs_neg]
    ring
  · rw [singleWellRightProb_of_one_le (by omega : 1 ≤ y)]
    simp only [show 0 ≤ y by omega, show 0 ≤ y + 1 by omega, show 0 ≤ y - 1 by omega, ↓reduceIte,
      show (y + 1).natAbs = y.natAbs + 1 by omega, show (y - 1).natAbs = y.natAbs - 1 by omega]
    linear_combination -(θ : ℝ) *
      swH_step hN hθ0 (by omega : 1 ≤ y.natAbs) (by omega : y.natAbs < N)

private noncomputable def awClosedForm (N : ℕ) (θ : unitInterval) : ℝ :=
  if (θ : ℝ) = 1 / 2 then 4 * (N : ℝ) ^ 2
  else (2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2) /
      ((θ : ℝ) * ((θ : ℝ) / (1 - (θ : ℝ))) ^ N + (1 - (θ : ℝ))) *
      (1 - ((θ : ℝ) / (1 - (θ : ℝ))) ^ N) *
      (((1 - (θ : ℝ)) / (θ : ℝ)) ^ N - ((θ : ℝ) / (1 - (θ : ℝ))) ^ N)

private lemma awClosedForm_poly_ratio {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) :
    awClosedForm N θ =
      2 * (∑ j ∈ Finset.range N, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j) ^ 2 *
        (((1 - (θ : ℝ)) / (θ : ℝ)) ^ (N + 1) + ((1 - (θ : ℝ)) / (θ : ℝ)) ^ N +
          ((1 - (θ : ℝ)) / (θ : ℝ)) + 1) /
        (((1 - (θ : ℝ)) / (θ : ℝ)) ^ (2 * N) + ((1 - (θ : ℝ)) / (θ : ℝ)) ^ (N - 1)) := by
  dsimp only [awClosedForm]
  set p : ℝ := (θ : ℝ)
  set q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hθ1
  obtain ⟨r, hr_def⟩ : ∃ r, r = q / p := ⟨q / p, rfl⟩
  have hr0 : 0 < r := hr_def ▸ div_pos hq0 hθ0
  have hr_ne : r ≠ 0 := hr0.ne'
  rw [← hr_def]
  change (if p = 1 / 2 then 4 * (N : ℝ) ^ 2
    else (2 * p * q / (1 - 2 * p) ^ 2) / (p * (p / q) ^ N + q) *
      (1 - (p / q) ^ N) * (r ^ N - (p / q) ^ N)) =
    2 * (∑ j ∈ Finset.range N, r ^ j) ^ 2 *
      (r ^ (N + 1) + r ^ N + r + 1) / (r ^ (2 * N) + r ^ (N - 1))
  split_ifs with hθ
  · have hr1 : r = 1 := by rw [hr_def]; dsimp only [q]; rw [hθ]; norm_num
    simp only [hr1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  · have h12p : 1 - 2 * p ≠ 0 := by intro h; apply hθ; linarith
    have hr1 : r ≠ 1 := fun h1 ↦ hθ (by
      have := (div_eq_one_iff_eq hθ0.ne').mp (hr_def.symm.trans h1)
      dsimp only [q] at this; linarith)
    have hr_sub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    rw [geom_sum_eq hr1]
    have hinv : p / q = r⁻¹ := by rw [hr_def, inv_div]
    have hden_pos : 0 < r ^ (2 * N) + r ^ (N - 1) := by positivity
    have hrNm1 : r ^ (N - 1) = r ^ N * r⁻¹ := by
      have hN_split : r ^ N = r * r ^ (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
      rw [hN_split, mul_comm r, mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
    have h2N : r ^ (2 * N) = r ^ N * r ^ N := by rw [two_mul, pow_add]
    have hr1_pos : 0 < r + 1 := by linarith
    have hp_r : p = (r + 1)⁻¹ := by
      rw [hr_def]; dsimp only [q]; field_simp [hθ0.ne', hr1_pos.ne']; ring
    have hq_r : q = r * (r + 1)⁻¹ := by
      rw [hr_def]; dsimp only [q]; field_simp [hθ0.ne', hr1_pos.ne']; ring
    have h12_r : 1 - 2 * p = (r - 1) * (r + 1)⁻¹ := by
      rw [hp_r]; field_simp [hr1_pos.ne']; ring
    rw [hinv, inv_pow, pow_succ', h2N, hrNm1, h12_r, hp_r, hq_r, mul_pow, div_pow]
    obtain ⟨R, hR⟩ : ∃ R, R = r ^ N := ⟨r ^ N, rfl⟩
    have hR_ne : R ≠ 0 := hR ▸ pow_ne_zero N hr_ne
    have h1rR : 1 + r * R ≠ 0 := by rw [hR]; positivity
    have hrR1 : r * R + 1 ≠ 0 := by rw [add_comm]; exact h1rR
    simp only [← hR]
    have hden1 : (r + 1)⁻¹ * R⁻¹ + r * (r + 1)⁻¹ = (1 + r * R) * (r + 1)⁻¹ * R⁻¹ := by
      field_simp [hr1_pos.ne', hR_ne]
    rw [hden1]
    field_simp [hr_sub, hr_ne, hr1_pos.ne', hR_ne, hden_pos.ne', h1rR, hrR1]
    rw [pow_succ' r N, ← hR]
    ring

private lemma awClosedForm_nonneg {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) : 0 ≤ awClosedForm N θ := by
  rw [awClosedForm_poly_ratio hN hθ0 hθ1]
  have hr0 : 0 ≤ (1 - (θ : ℝ)) / (θ : ℝ) := div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le
  positivity

private lemma swLeftProb_of_nonpos {N : ℕ} {θ : unitInterval} {x : ℤ} (hx : x ≤ 0) :
    swLeftProb N θ x = (θ : ℝ) + (1 - (θ : ℝ)) * swH N θ x.natAbs := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp only [swLeftProb, le_refl, ↓reduceIte, Int.natAbs_zero, swH_zero]; ring
  · simp [swLeftProb, not_le.mpr hlt]

private lemma awClosedForm_origin_eq {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) :
    awClosedForm N θ =
      1 + (1 - (θ : ℝ)) * (swV N θ (N - 1) + awClosedForm N θ * swLeftProb N θ (1 - (N : ℤ))) +
        (θ : ℝ) * (swV N (unitInterval.symm θ) (N - 1) +
          awClosedForm N θ * swLeftProb N (unitInterval.symm θ) (1 - (N : ℤ))) := by
  have hN1 : (1 : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hN
  have habs : ((1 : ℤ) - (N : ℤ)).natAbs = N - 1 := by
    rw [show (1 : ℤ) - (N : ℤ) = -((N - 1 : ℕ) : ℤ) by push_cast [hN]; ring,
      Int.natAbs_neg, Int.natAbs_natCast]
  rw [swLeftProb_of_nonpos (by omega), swLeftProb_of_nonpos (by omega), habs]
  set p : ℝ := (θ : ℝ)
  set q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hθ1
  have hsymm_val : ((unitInterval.symm θ : unitInterval) : ℝ) = q := unitInterval.coe_symm_eq θ
  have h1_symm : 1 - ((unitInterval.symm θ : unitInterval) : ℝ) = p := by
    rw [hsymm_val]; dsimp [q]; ring
  rw [hsymm_val, show 1 - q = p by dsimp [q]; ring]
  by_cases hθ : p = 1 / 2
  · have hθ' : (θ : ℝ) = 1 / 2 := hθ
    have hsymm_half : ((unitInterval.symm θ : unitInterval) : ℝ) = 1 / 2 := by
      rw [hsymm_val]; dsimp [q]; linarith
    have hV : swV N θ (N - 1) = 2 * (N : ℝ) - 1 := by
      rw [swV_pred_top hN θ]
      have hr : (1 - p) / p = 1 := by rw [hθ]; norm_num
      change 1 + 2 * ∑ j ∈ Finset.Ico 1 N, ((1 - p) / p) ^ j = _
      simp only [hr, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub hN, Nat.cast_one]
      ring
    have hV' : swV N (unitInterval.symm θ) (N - 1) = 2 * (N : ℝ) - 1 := by
      rw [swV_pred_top hN (unitInterval.symm θ)]
      have hr : (1 - ((unitInterval.symm θ : unitInterval) : ℝ)) /
          ((unitInterval.symm θ : unitInterval) : ℝ) = 1 := by
        rw [h1_symm, hsymm_half, hθ]; norm_num
      simp only [hr, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub hN, Nat.cast_one]
      ring
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hH : swH N θ (N - 1) = ((N : ℝ) - 1) / (N : ℝ) := by
      simp only [swH, hθ', Nat.cast_sub hN, Nat.cast_one, ↓reduceIte]
    have hH' : swH N (unitInterval.symm θ) (N - 1) = ((N : ℝ) - 1) / (N : ℝ) := by
      simp only [swH, hsymm_half, Nat.cast_sub hN, Nat.cast_one, ↓reduceIte]
    have hM : awClosedForm N θ = 4 * (N : ℝ) ^ 2 := by simp only [awClosedForm, hθ', ↓reduceIte]
    have hq_half : q = 1 / 2 := by dsimp [q]; linarith
    rw [hV, hV', hH, hH', hM, hq_half, hθ]
    field_simp [hN0]
    ring
  · have hθ_ne' : (θ : ℝ) ≠ 1 / 2 := hθ
    have hq_ne' : q ≠ 1 / 2 := by intro h; apply hθ; dsimp [q] at h; linarith
    set r : ℝ := q / p
    have hr0 : 0 < r := div_pos hq0 hθ0
    have hr_ne : r ≠ 0 := hr0.ne'
    have hr1 : r ≠ 1 := fun h1 ↦ hθ (by
      have := (div_eq_one_iff_eq hθ0.ne').mp h1; dsimp [q] at this; linarith)
    have hr_sub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    have hrN1 : r ^ N - 1 ≠ 0 := fun h0 ↦ hr1
      ((pow_left_inj₀ hr0.le zero_le_one (by omega : N ≠ 0)).mp
        (by simpa only [one_pow] using sub_eq_zero.mp h0))
    have hsum_V : ∀ (x : ℝ), x ≠ 1 →
        1 + 2 * ∑ j ∈ Finset.Ico 1 N, x ^ j = 1 + 2 * (x ^ N - x) / (x - 1) := by
      intro x hx1
      rw [Finset.sum_Ico_eq_sub _ hN, Finset.sum_range_one, pow_zero, geom_sum_eq hx1]
      field_simp [sub_ne_zero.mpr hx1]; ring
    have hV : swV N θ (N - 1) = 1 + 2 * (r ^ N - r) / (r - 1) := by
      rw [swV_pred_top hN θ]; exact hsum_V r hr1
    have hV' : swV N (unitInterval.symm θ) (N - 1) =
        1 + 2 * ((r⁻¹) ^ N - r⁻¹) / (r⁻¹ - 1) := by
      rw [swV_pred_top hN (unitInterval.symm θ), h1_symm, hsymm_val]
      have hpq : p / q = r⁻¹ := by dsimp [r]; rw [inv_div]
      rw [hpq]
      exact hsum_V r⁻¹ (inv_ne_one.mpr hr1)
    have hH : swH N θ (N - 1) = (r ^ (N - 1) - 1) / (r ^ N - 1) := by
      simp only [swH, hθ_ne', ↓reduceIte]; rfl
    have hH' : swH N (unitInterval.symm θ) (N - 1) =
        ((r⁻¹) ^ (N - 1) - 1) / ((r⁻¹) ^ N - 1) := by
      have hpq : p / q = r⁻¹ := by dsimp [r]; rw [inv_div]
      simp only [swH, hq_ne', hsymm_val, show 1 - q = p by dsimp [q]; ring, hpq, ↓reduceIte]
    have hM : awClosedForm N θ =
        (2 * p * q / (1 - 2 * p) ^ 2) / (p * (r⁻¹) ^ N + q) *
          (1 - (r⁻¹) ^ N) * (r ^ N - (r⁻¹) ^ N) := by
      have hpq : p / q = r⁻¹ := by dsimp [r]; rw [inv_div]
      dsimp only [awClosedForm]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hθ_ne')]
      change (2 * p * q / (1 - 2 * p) ^ 2) / (p * (p / q) ^ N + q) *
        (1 - (p / q) ^ N) * (r ^ N - (p / q) ^ N) = _
      rw [hpq]
    rw [hV, hV', hH, hH', hM]
    have hN_split : r ^ N = r * r ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    have hrNm1 : r ^ (N - 1) = r ^ N * r⁻¹ := by
      rw [hN_split, mul_comm r, mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
    have hinv_N_split : (r⁻¹) ^ N = r⁻¹ * (r⁻¹) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    have hinvNm1 : (r⁻¹) ^ (N - 1) = (r⁻¹) ^ N * r := by
      rw [hinv_N_split, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]
    have hr1_pos : 0 < r + 1 := by linarith
    have hp_r : p = (r + 1)⁻¹ := by
      dsimp only [r, q]; field_simp [hθ0.ne', hr1_pos.ne']; ring
    have hq_r : q = r * (r + 1)⁻¹ := by
      dsimp only [r, q]; field_simp [hθ0.ne', hr1_pos.ne']; ring
    have h12_r : 1 - 2 * p = (r - 1) * (r + 1)⁻¹ := by
      rw [hp_r]; field_simp [hr1_pos.ne']; ring
    rw [hrNm1, hinvNm1]
    simp only [inv_pow]
    rw [h12_r, hp_r, hq_r]
    have hR_ne : r ^ N ≠ 0 := pow_ne_zero N hr_ne
    have h1rR : 1 + r * r ^ N ≠ 0 := by positivity
    generalize r ^ N = R at hrN1 hR_ne h1rR ⊢
    have h1R_ne : 1 - R ≠ 0 := fun h ↦ hrN1 (by linarith)
    field_simp [hr_sub, hr_ne, hr1_pos.ne', hrN1, h1R_ne, h1rR, hR_ne]
    field_simp [hr_sub, hr_ne, hr1_pos.ne', hrN1, h1R_ne, h1rR, hR_ne]
    ring

private noncomputable def awBoxTable (N : ℕ) (θ : unitInterval) (x : ℤ) : ℝ :=
  if 0 ≤ x then
    swV N θ (x - (N : ℤ)).natAbs + awClosedForm N θ * swLeftProb N θ (x - (N : ℤ))
  else
    swV N (unitInterval.symm θ) (-x - (N : ℤ)).natAbs +
      awClosedForm N θ * swLeftProb N (unitInterval.symm θ) (-x - (N : ℤ))

private lemma awBoxTable_nonneg {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) {x : ℤ}
    (hx_lo : -(2 * (N : ℤ)) ≤ x) (hx_hi : x ≤ 2 * (N : ℤ)) :
    0 ≤ awBoxTable N θ x := by
  have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  dsimp only [awBoxTable]
  split_ifs with hx0
  · exact add_nonneg (swV_nonneg N θ _)
      (mul_nonneg (awClosedForm_nonneg hN hθ0 hθ1)
        (swLeftProb_nonneg hN hθ0 (by omega) (by omega)))
  · exact add_nonneg (swV_nonneg N (unitInterval.symm θ) _)
      (mul_nonneg (awClosedForm_nonneg hN hθ0 hθ1)
        (swLeftProb_nonneg hN hq0 (by omega) (by omega)))

private lemma awBoxTable_zero {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) :
    awBoxTable N θ 0 = awClosedForm N θ := by
  simp [awBoxTable, swV_top, swLeftProb_bot hN hθ0]

private lemma awBoxTable_of_nonpos {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    (hθ1 : (θ : ℝ) < 1) {x : ℤ} (hx : x ≤ 0) :
    awBoxTable N θ x =
      swV N (unitInterval.symm θ) (-x - (N : ℤ)).natAbs +
        awClosedForm N θ * swLeftProb N (unitInterval.symm θ) (-x - (N : ℤ)) := by
  have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [awBoxTable_zero hN hθ0]
    simp only [neg_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, swV_top,
      swLeftProb_bot hN hq0, mul_one, zero_add]
  · simp [awBoxTable, not_le.mpr hlt]

private lemma awBoxTable_top {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) :
    awBoxTable N θ (2 * (N : ℤ)) = 0 := by
  dsimp only [awBoxTable]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
    show 2 * (N : ℤ) - (N : ℤ) = (N : ℤ) by ring, Int.natAbs_natCast, swV_top,
    swLeftProb_top hN hθ0, mul_zero, add_zero]

private lemma awBoxTable_bot {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ1 : (θ : ℝ) < 1) :
    awBoxTable N θ (-(2 * (N : ℤ))) = 0 := by
  have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  dsimp only [awBoxTable]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
    show -(-(2 * (N : ℤ))) - (N : ℤ) = (N : ℤ) by ring, Int.natAbs_natCast, swV_top,
    swLeftProb_top hN hq0, mul_zero, add_zero]

private lemma integral_env_alternatingWells {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    (f : sserwBox (2 * N) → ℝ) (x : sserwBox (2 * N)) :
    ∫ y, f y ∂(envKernel (alternatingWellsKernel hN) θ x) =
      (alternatingWellsRightProb N (x : ℤ) θ : ℝ) * f (sserwStepRight (by omega) x) +
        (1 - (alternatingWellsRightProb N (x : ℤ) θ : ℝ)) * f (sserwStepLeft (by omega) x) := by
  rw [envKernel_apply, alternatingWellsKernel_apply, integral_bernoulliMeasure]
  simp [smul_eq_mul]

private lemma sw_poisson_int {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    {y : ℤ} (hy_lo : -(N : ℤ) < y) (hy_hi : y < (N : ℤ)) :
    swV N θ y.natAbs =
      1 + (singleWellRightProb y θ : ℝ) * swV N θ (y + 1).natAbs +
        (1 - (singleWellRightProb y θ : ℝ)) * swV N θ (y - 1).natAbs := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · rw [singleWellRightProb_of_le_zero hy_neg.le, unitInterval.coe_symm_eq,
      show (y + 1).natAbs = y.natAbs - 1 by omega, show (y - 1).natAbs = y.natAbs + 1 by omega]
    have hst := swV_step hθ0 (by omega : 1 ≤ y.natAbs) (by omega : y.natAbs < N)
    linarith
  · rw [singleWellRightProb_of_le_zero le_rfl, unitInterval.coe_symm_eq]
    have hd := swV_sub_succ θ hN
    simp only [Int.natAbs_zero, zero_add, zero_sub, Int.natAbs_neg, Int.natAbs_one,
      ↓reduceIte] at hd ⊢
    linarith
  · rw [singleWellRightProb_of_one_le (by omega : 1 ≤ y),
      show (y + 1).natAbs = y.natAbs + 1 by omega, show (y - 1).natAbs = y.natAbs - 1 by omega]
    have hst := swV_step hθ0 (by omega : 1 ≤ y.natAbs) (by omega : y.natAbs < N)
    linarith

private lemma aw_poisson_step {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    {x : sserwBox (2 * N)} (hx : x ∉ sserwBoundary (2 * N)) :
    awBoxTable N θ (x : ℤ) =
      1 + ∫ z, awBoxTable N θ (z : ℤ) ∂(envKernel (alternatingWellsKernel hN) θ x) := by
  obtain ⟨hlo, hhi⟩ := box_interior_bounds hx
  have hx_lo : -(2 * (N : ℤ)) < (x : ℤ) := by push_cast at hlo; omega
  have hx_hi : (x : ℤ) < 2 * (N : ℤ) := by push_cast at hhi; omega
  rw [integral_env_alternatingWells, coe_sserwStepRight_of_lt (by omega : 1 ≤ 2 * N) hhi,
    coe_sserwStepLeft_of_gt (by omega : 1 ≤ 2 * N) hlo]
  have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  rcases lt_trichotomy (x : ℤ) 0 with hx_neg | hx_zero | hx_pos
  · have hy_lo : -(N : ℤ) < -(x : ℤ) - (N : ℤ) := by omega
    have hy_hi : -(x : ℤ) - (N : ℤ) < (N : ℤ) := by omega
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
    have hp_rel : (alternatingWellsRightProb N (x : ℤ) θ : ℝ) =
        1 - (singleWellRightProb (-(x : ℤ) - (N : ℤ)) (unitInterval.symm θ) : ℝ) := by
      by_cases hxN : -(N : ℤ) ≤ (x : ℤ)
      · rw [alternatingWellsRightProb_of_mem N ⟨hxN, by linarith⟩,
          singleWellRightProb_of_le_zero (by linarith), unitInterval.symm_symm,
          unitInterval.coe_symm_eq]
      · rw [alternatingWellsRightProb_of_notMem N (fun h ↦ hxN h.1),
          singleWellRightProb_of_one_le (by linarith), unitInterval.coe_symm_eq]
        ring
    rw [awBoxTable_of_nonpos hN hθ0 hθ1 hx_neg.le,
      awBoxTable_of_nonpos hN hθ0 hθ1 (by omega : (x : ℤ) + 1 ≤ 0),
      awBoxTable_of_nonpos hN hθ0 hθ1 (by omega : (x : ℤ) - 1 ≤ 0),
      show -((x : ℤ) + 1) - (N : ℤ) = -(x : ℤ) - (N : ℤ) - 1 by ring,
      show -((x : ℤ) - 1) - (N : ℤ) = -(x : ℤ) - (N : ℤ) + 1 by ring, hp_rel]
    have hv := sw_poisson_int hN hq0 hy_lo hy_hi
    have hp := swLeftProb_step hN hq0 hy_lo hy_hi
    have hp' := congrArg (awClosedForm N θ * ·) hp
    linarith
  · rw [hx_zero, alternatingWellsRightProb_of_mem N ⟨by omega, by omega⟩,
      unitInterval.coe_symm_eq, awBoxTable_zero hN hθ0]
    have h1 : awBoxTable N θ (0 + 1) =
        swV N θ (N - 1) + awClosedForm N θ * swLeftProb N θ (1 - (N : ℤ)) := by
      dsimp only [awBoxTable]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        show (0 : ℤ) + 1 - (N : ℤ) = 1 - (N : ℤ) by ring,
        show (1 - (N : ℤ)).natAbs = N - 1 by omega]
    have hm1 : awBoxTable N θ (0 - 1) =
        swV N (unitInterval.symm θ) (N - 1) +
          awClosedForm N θ * swLeftProb N (unitInterval.symm θ) (1 - (N : ℤ)) := by
      dsimp only [awBoxTable]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        show -((0 : ℤ) - 1) - (N : ℤ) = 1 - (N : ℤ) by ring,
        show (1 - (N : ℤ)).natAbs = N - 1 by omega]
    rw [h1, hm1]
    have horig := awClosedForm_origin_eq hN hθ0 hθ1
    linarith
  · have hy_lo : -(N : ℤ) < (x : ℤ) - (N : ℤ) := by omega
    have hy_hi : (x : ℤ) - (N : ℤ) < (N : ℤ) := by omega
    have hp_rel : alternatingWellsRightProb N (x : ℤ) θ =
        singleWellRightProb ((x : ℤ) - (N : ℤ)) θ := by
      by_cases hxN : (x : ℤ) ≤ (N : ℤ)
      · rw [alternatingWellsRightProb_of_mem N ⟨by omega, hxN⟩,
          singleWellRightProb_of_le_zero (by omega)]
      · rw [alternatingWellsRightProb_of_notMem N (by omega),
          singleWellRightProb_of_one_le (by omega)]
    dsimp only [awBoxTable]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      show (x : ℤ) + 1 - (N : ℤ) = (x : ℤ) - (N : ℤ) + 1 by ring,
      show (x : ℤ) - 1 - (N : ℤ) = (x : ℤ) - (N : ℤ) - 1 by ring, hp_rel]
    have hv := sw_poisson_int hN hθ0 hy_lo hy_hi
    have hp := swLeftProb_step hN hθ0 hy_lo hy_hi
    have hp' := congrArg (awClosedForm N θ * ·) hp
    linarith

/-- For every `1 ≤ N`, `θ ∈ (0, 1)`, and `x : sserwBox (2 * N)`, the expected hitting time of
`sserwBoundary (2 * N) = {-2N, 2N}` under the alternating-wells walk is finite (`≠ ⊤`). -/
theorem aw_meanSetHittingTime_ne_top {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) (x : sserwBox (2 * N)) :
    (envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime (sserwBoundary (2 * N)) x ≠ ⊤ :=
  meanSetHittingTime_ne_top_of_superharmonic _
    (u := fun y ↦ awBoxTable N θ (y : ℤ))
    (fun y ↦ awBoxTable_nonneg hN hθ0 hθ1 (by have := y.2.1; push_cast at this; linarith)
      (by have := y.2.2; push_cast at this; linarith))
    (fun _ hy ↦ (aw_poisson_step hN hθ0 hθ1 hy).ge) x

private lemma aw_toReal_meanSetHittingTime_eq_table {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) (x : sserwBox (2 * N)) :
    ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N)) x).toReal = awBoxTable N θ (x : ℤ) := by
  symm
  refine eq_toReal_meanSetHittingTime_box _ (aw_meanSetHittingTime_ne_top hN hθ0 hθ1) ?_
    (fun y hy ↦ aw_poisson_step hN hθ0 hθ1 hy) x
  intro y hy
  rcases mem_sserwBoundary_iff.mp hy with hbot | htop
  · rw [hbot, Nat.cast_mul, Nat.cast_two, awBoxTable_bot hN hθ1]
  · rw [htop, Nat.cast_mul, Nat.cast_two, awBoxTable_top hN hθ0]

/-- **Proposition 4 (`\label{Prop:esp__of_tau_alternating_wells}`, Section 3.5)**: closed-form
expected hitting time of `{-2N, 2N}` from `0` for the alternating-wells SSERW for every `N ≥ 1`
and `θ ∈ (0, 1)`. -/
theorem aw_meanSwitchingTime_eq {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) :
    awMean N θ =
      if (θ : ℝ) = 1 / 2 then 4 * (N : ℝ) ^ 2
      else (2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2) /
          ((θ : ℝ) * ((θ : ℝ) / (1 - (θ : ℝ))) ^ N + (1 - (θ : ℝ))) *
          (1 - ((θ : ℝ) / (1 - (θ : ℝ))) ^ N) *
          (((1 - (θ : ℝ)) / (θ : ℝ)) ^ N - ((θ : ℝ) / (1 - (θ : ℝ))) ^ N) := by
  rw [awMean_of_one_le hN, meanSwitchingTime_apply,
    aw_toReal_meanSetHittingTime_eq_table hN hθ0 hθ1, coe_sserwOrigin, awBoxTable_zero hN hθ0]
  rfl

/-- Polynomial-ratio representation of `awMean N θ` for all `N ≥ 1` and `θ ∈ (0, 1)`. -/
theorem aw_meanSwitchingTime_poly_ratio {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) :
    let r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
    awMean N θ =
      2 * (∑ j ∈ Finset.range N, r ^ j) ^ 2 *
        (r ^ (N + 1) + r ^ N + r + 1) / (r ^ (2 * N) + r ^ (N - 1)) := by
  rw [aw_meanSwitchingTime_eq hN hθ0 hθ1]
  exact awClosedForm_poly_ratio hN hθ0 hθ1

/-- Reflection symmetry of `awMean N` around `θ = 1 / 2` for every `N` and `θ ∈ (0, 1)`. -/
theorem awMean_symm (N : ℕ) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) :
    awMean N (unitInterval.symm θ) = awMean N θ := by
  by_cases hN : 1 ≤ N
  · have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
      rw [unitInterval.coe_symm_eq]; linarith
    have hq1 : ((unitInterval.symm θ : unitInterval) : ℝ) < 1 := by
      rw [unitInterval.coe_symm_eq]; linarith
    rw [aw_meanSwitchingTime_eq hN hq0 hq1, aw_meanSwitchingTime_eq hN hθ0 hθ1,
      unitInterval.coe_symm_eq]
    set p : ℝ := (θ : ℝ)
    set q : ℝ := 1 - p
    have h1q : 1 - q = p := by dsimp [q]; ring
    rw [h1q]
    by_cases hp : p = 1 / 2
    · have hq : q = 1 / 2 := by dsimp [q]; linarith
      simp [hq, hp]
    · have hq : q ≠ 1 / 2 := fun h ↦ hp (by dsimp [q] at h; linarith)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      have h12p : 1 - 2 * p ≠ 0 := fun h ↦ hp (by linarith)
      have h12q : 1 - 2 * q ≠ 0 := fun h ↦ hq (by linarith)
      set r : ℝ := q / p
      have hr_ne : r ≠ 0 := (div_pos hq0 hθ0).ne'
      have hpq : p / q = r⁻¹ := by dsimp [r]; rw [inv_div]
      rw [hpq, inv_pow]
      have hden1 : q * r ^ N + p ≠ 0 := by positivity
      have hden_eq : p * (r ^ N)⁻¹ + q = (q * r ^ N + p) * (r ^ N)⁻¹ := by
        field_simp [pow_ne_zero N hr_ne]; ring
      have h12_rel : 1 - 2 * q = -(1 - 2 * p) := by dsimp [q]; ring
      rw [h12_rel, hden_eq]
      field_simp [h12p, hden1, pow_ne_zero N hr_ne]
      dsimp only [q]
      ring
  · have hN0 : N = 0 := by omega
    subst hN0; simp

end AlternatingWellsHitting

end Papers.arxiv_2010_13279
