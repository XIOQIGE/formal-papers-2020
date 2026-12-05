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

public import Papers.arxiv_2010_13279.AlternatingWellsHitting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Return-or-Hit Comparisons and Uniform Exponential Scaling for Alternating-Wells SSERWs

This module formalizes the interior return-or-hit comparisons (`Claim`, Appendix
`\label{sec:proofs_unpredict}`) and the limiting logarithmic growth rate with uniform convergence
(`\label{def:limit_potential_AW}`, `Lemma 3`, `\label{Lemma:AW_converges_uniformly}`) for the
alternating-wells self-switching environment random walk (SSERW) of Gallo, Iacobelli, Ost, and
Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279`, SPA
2022) under standard Lean axioms:

1. **Interior Return-or-Hit Comparisons (`Claim`, Appendix `\label{sec:proofs_unpredict}`)**:
   - `aw_meanSetHittingTime_union_origin_ne_top` and half-box identifications
     `aw_toReal_meanSetHittingTime_union_origin_of_pos`,
     `aw_toReal_meanSetHittingTime_union_origin_of_neg` (`\label{eq:totti}`).
   - Maximum comparison `aw_toReal_meanSetHittingTime_union_origin_le_max` and one-sided maxima
     `aw_toReal_meanSetHittingTime_union_origin_le_of_gt_half`,
     `aw_toReal_meanSetHittingTime_union_origin_le_of_lt_half` (`Claim`), peak-half linear bound
     `aw_toReal_meanSetHittingTime_union_origin_le_of_mul_pos`, and full-box linear bound
     `aw_toReal_meanSetHittingTime_union_wells_le` upon hitting `{-2N, -N, 0, N, 2N}`.
2. **Limiting Growth Rate and Uniform Convergence (`\label{def:limit_potential_AW}`,
   `\label{Lemma:AW_converges_uniformly}`)**:
   - `awLimitPotential`, `awLimitPotential_symm`, `continuousOn_awLimitPotential`,
     `antitoneOn_awLimitPotential`, `monotoneOn_awLimitPotential`, pointwise convergence
     `tendsto_aw_scaledLogMean`, and uniform convergence `tendstoUniformlyOn_aw_scaledLogMean` on
     `[a, b]` for every `0 < a < 1 / 2 < b < 1`.

## Main declarations

* `Papers.arxiv_2010_13279.aw_meanSetHittingTime_union_origin_ne_top`
* `Papers.arxiv_2010_13279.aw_toReal_meanSetHittingTime_union_origin_of_pos`
* `Papers.arxiv_2010_13279.aw_toReal_meanSetHittingTime_union_origin_of_neg`
* `Papers.arxiv_2010_13279.aw_toReal_meanSetHittingTime_union_origin_le_max`
* `Papers.arxiv_2010_13279.aw_toReal_meanSetHittingTime_union_origin_le_of_gt_half`
* `Papers.arxiv_2010_13279.aw_toReal_meanSetHittingTime_union_origin_le_of_lt_half`
* `Papers.arxiv_2010_13279.aw_toReal_meanSetHittingTime_union_origin_le_of_mul_pos`
* `Papers.arxiv_2010_13279.aw_meanSetHittingTime_union_wells_ne_top`
* `Papers.arxiv_2010_13279.aw_toReal_meanSetHittingTime_union_wells_le`
* `Papers.arxiv_2010_13279.awLimitPotential`
* `Papers.arxiv_2010_13279.awLimitPotential_symm`
* `Papers.arxiv_2010_13279.continuousOn_awLimitPotential`
* `Papers.arxiv_2010_13279.antitoneOn_awLimitPotential`
* `Papers.arxiv_2010_13279.monotoneOn_awLimitPotential`
* `Papers.arxiv_2010_13279.tendsto_aw_scaledLogMean`
* `Papers.arxiv_2010_13279.tendstoUniformlyOn_aw_scaledLogMean`

## Source correspondence

* Section 3.5 (`\label{def:limit_potential_AW}`), Appendix `\label{sec:proofs_unpredict}`
  (`Claim`, `\label{eq:totti}`), and Appendix `\label{app:lemmas}`
  (`\label{Lemma:AW_converges_uniformly}`) in `SSCM_Revised_version.tex` (`arXiv:2010.13279`).

## Implementation notes

1. In Appendix `\label{sec:proofs_unpredict}` (lines 2236–2244), after proving that
   `max_{x ∈ [-2N, 2N]} 𝔼^{aw}_{x, δ_θ}[τ_{-2N, 0, 2N}]` equals `m_N^{sw}(1 - θ)` for `θ > 1/2`
   and `m_N^{sw}(θ)` for `θ < 1/2` (which is true), the paper bounds `m_N^{sw}(θ)` instead of
   `m_N^{sw}(1 - θ)` when `θ > 1/2` (and vice versa), claiming `≤ N / |2θ - 1|` across all
   `x ∈ [-2N, 2N]`. At `N = 2, θ = 3/4, x = -2`, `𝔼^{aw}_{-2, 3/4}[τ_{-4, 0, 4}] = 8 > 4 =
   2 / |2(3/4) - 1|`. The `N / |2θ - 1|` bound holds on the peak half-box `(2θ - 1) x > 0`
   (`aw_toReal_meanSetHittingTime_union_origin_le_of_mul_pos`) and across the entire box
   `[-2N, 2N]` when hitting `{-2N, -N, 0, N, 2N}` (`aw_toReal_meanSetHittingTime_union_wells_le`).
2. In Section 3.5 (line 1097) and Appendix `\label{app:lemmas}` (line 2322), the paper states
   that `h_N(θ) = N⁻¹ log m_N(θ)` is monotonically decreasing on `(0, 1/2]` for every `N ≥ 1`. At
   `N = 1`, `m_1(θ) = 2 / (1 - 2θ(1 - θ))` increases strictly from `2` to `4` on `(0, 1/2]`.
   Uniform convergence on `[a, b]` (`tendstoUniformlyOn_aw_scaledLogMean`) holds unconditionally
   via direct two-sided polynomial bounds from Proposition 4.
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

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

private lemma swV_step {N : ℕ} {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    (θ : ℝ) * (swV N θ (k + 1) - swV N θ k) +
      (1 - (θ : ℝ)) * (swV N θ (k - 1) - swV N θ k) + 1 = 0 := by
  have hd_hi := swV_sub_succ θ hkN
  have hd_lo := swV_sub_succ θ (by omega : k - 1 < N)
  rw [show k - 1 + 1 = k by omega] at hd_lo
  rw [ite_eq_right_iff.mpr (by omega)] at hd_hi
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    simp only [Nat.sub_self, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton, pow_one]
      at hd_lo hd_hi ⊢
    have h12 : (θ : ℝ) ≠ 0 := hθ0.ne'
    have hmul : (θ : ℝ) * ((1 - (θ : ℝ)) / (θ : ℝ)) = 1 - (θ : ℝ) := by field_simp
    have h1 : swV N θ (1 + 1) - swV N θ 1 = -(1 + 2 * ((1 - (θ : ℝ)) / (θ : ℝ))) := by linarith
    rw [h1, hd_lo]
    linear_combination (-2 : ℝ) * hmul
  · rw [ite_eq_right_iff.mpr (by omega)] at hd_lo
    have hsplit : ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j =
        (∑ j ∈ Finset.Icc 1 (k - 1), ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j) +
          ((1 - (θ : ℝ)) / (θ : ℝ)) ^ k := by
      have hsub : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hsub, Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1)]
      rw [← hsub]
    have hk_pow : ((1 - (θ : ℝ)) / (θ : ℝ)) ^ k =
        ((1 - (θ : ℝ)) / (θ : ℝ)) * ((1 - (θ : ℝ)) / (θ : ℝ)) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h12 : (θ : ℝ) ≠ 0 := hθ0.ne'
    have hmul : (θ : ℝ) * ((1 - (θ : ℝ)) / (θ : ℝ)) = 1 - (θ : ℝ) := by field_simp
    obtain ⟨r, hr_def⟩ : ∃ r, r = (1 - (θ : ℝ)) / (θ : ℝ) := ⟨_, rfl⟩
    rw [← hr_def] at hd_lo hd_hi hmul hsplit hk_pow
    set A : ℝ := ∑ j ∈ Finset.Icc 1 (k - 1), r ^ j
    obtain ⟨B, hB⟩ : ∃ B, B = r ^ (k - 1) := ⟨_, rfl⟩
    rw [← hB] at hk_pow
    have hrA : r * A = A + r * B - r := by
      have hI1 : Finset.Icc 1 (k - 1) = Finset.Ico 1 k := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hI2 : Finset.Icc 2 k = Finset.Ico 2 (k + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hshift : ∑ j ∈ Finset.Icc 1 (k - 1), r ^ (j + 1) =
          ∑ j ∈ Finset.Icc 2 k, r ^ j := by
        rw [hI1, hI2]
        simpa [add_comm] using Finset.sum_Ico_add (fun j ↦ r ^ j) 1 k 1
      have h1k : ∑ j ∈ Finset.Icc 1 k, r ^ j = r + ∑ j ∈ Finset.Icc 2 k, r ^ j := by
        have hI3 : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hI3, hI2, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1), pow_one]
      calc r * A = ∑ j ∈ Finset.Icc 1 (k - 1), r ^ (j + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j ∈ Finset.Icc 2 k, r ^ j := hshift
        _ = (A + r * B) - r := by linarith [h1k, hsplit, hk_pow]
    have hθrA : (θ : ℝ) * (r * A) = (1 - (θ : ℝ)) * A := by
      calc (θ : ℝ) * (r * A) = ((θ : ℝ) * r) * A := by ring
        _ = (1 - (θ : ℝ)) * A := by rw [hmul]
    have h1 : swV N θ (k + 1) - swV N θ k = -(1 + 2 * (A + r * B)) := by linarith
    rw [h1, hd_lo]
    linear_combination (-2 : ℝ) * hmul - 2 * hθrA + (2 * (θ : ℝ)) * hrA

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


/-! ### Appendix `\label{sec:proofs_unpredict}`: Interior Return-or-Hit Comparisons -/

section AlternatingWellsUnionBounds

private noncomputable def awSplitTable (N : ℕ) (θ : unitInterval) (x : ℤ) : ℝ :=
  if x = 0 then 0
  else if 0 < x then swV N θ (x - (N : ℤ)).natAbs
  else swV N (unitInterval.symm θ) (x + (N : ℤ)).natAbs

private lemma awSplitTable_nonneg (N : ℕ) (θ : unitInterval) (x : ℤ) :
    0 ≤ awSplitTable N θ x := by
  dsimp only [awSplitTable]
  split_ifs
  · exact le_rfl
  · exact swV_nonneg N θ _
  · exact swV_nonneg N (unitInterval.symm θ) _

private lemma awSplitTable_step {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    {x : sserwBox (2 * N)} (hx : x ∉ sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)}) :
    awSplitTable N θ (x : ℤ) =
      1 + ∫ z, awSplitTable N θ (z : ℤ) ∂(envKernel (alternatingWellsKernel hN) θ x) := by
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_sserwBoundary_iff, Subtype.ext_iff,
    coe_sserwOrigin, not_or] at hx
  obtain ⟨⟨hbot, htop⟩, hzero⟩ := hx
  have hx_lo : -(2 * (N : ℤ)) < (x : ℤ) := by have := x.2.1; push_cast at this; omega
  have hx_hi : (x : ℤ) < 2 * (N : ℤ) := by have := x.2.2; push_cast at this; omega
  rw [integral_env_alternatingWells, coe_sserwStepRight_of_lt (by omega) (by omega),
    coe_sserwStepLeft_of_gt (by omega) (by omega)]
  have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  rcases lt_trichotomy (x : ℤ) 0 with hx_neg | hx_eq0 | hx_pos
  · have hy_lo : -(N : ℤ) < (x : ℤ) + (N : ℤ) := by omega
    have hy_hi : (x : ℤ) + (N : ℤ) < (N : ℤ) := by omega
    have hx_val : awSplitTable N θ (x : ℤ) =
        swV N (unitInterval.symm θ) ((x : ℤ) + (N : ℤ)).natAbs := by
      simp [awSplitTable, hzero, not_lt.mpr hx_neg.le]
    have hl_val : awSplitTable N θ ((x : ℤ) - 1) =
        swV N (unitInterval.symm θ) ((x : ℤ) + (N : ℤ) - 1).natAbs := by
      dsimp only [awSplitTable]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        show (x : ℤ) - 1 + (N : ℤ) = (x : ℤ) + (N : ℤ) - 1 by ring]
    have hr_val : awSplitTable N θ ((x : ℤ) + 1) =
        swV N (unitInterval.symm θ) ((x : ℤ) + (N : ℤ) + 1).natAbs := by
      dsimp only [awSplitTable]
      split_ifs with h1 h2
      · rw [show (x : ℤ) + (N : ℤ) + 1 = ((x : ℤ) + 1) + (N : ℤ) by ring, h1, zero_add,
          Int.natAbs_natCast, swV_top]
      · omega
      · rw [show (x : ℤ) + 1 + (N : ℤ) = (x : ℤ) + (N : ℤ) + 1 by ring]
    rw [hx_val, hl_val, hr_val]
    by_cases hxN : (x : ℤ) = -(N : ℤ)
    · have hy0 : (x : ℤ) + (N : ℤ) = 0 := by omega
      rw [hy0, alternatingWellsRightProb_of_mem N ⟨by omega, by omega⟩, unitInterval.coe_symm_eq]
      have hd := swV_sub_succ (unitInterval.symm θ) hN
      simp only [Int.natAbs_zero, zero_add, zero_sub, Int.natAbs_neg, Int.natAbs_one,
        ↓reduceIte] at hd ⊢
      linarith
    · have hp_rel : alternatingWellsRightProb N (x : ℤ) θ =
          singleWellRightProb ((x : ℤ) + (N : ℤ)) (unitInterval.symm θ) := by
        by_cases hx_le : -(N : ℤ) ≤ (x : ℤ)
        · rw [alternatingWellsRightProb_of_mem N ⟨hx_le, by omega⟩,
            singleWellRightProb_of_one_le (by omega)]
        · rw [alternatingWellsRightProb_of_notMem N (by omega),
            singleWellRightProb_of_le_zero (by omega), unitInterval.symm_symm]
      rw [hp_rel]
      have hsw := sw_poisson_int hN hq0 hy_lo hy_hi
      linarith
  · exact absurd hx_eq0 hzero
  · have hy_lo : -(N : ℤ) < (x : ℤ) - (N : ℤ) := by omega
    have hy_hi : (x : ℤ) - (N : ℤ) < (N : ℤ) := by omega
    have hx_val : awSplitTable N θ (x : ℤ) = swV N θ ((x : ℤ) - (N : ℤ)).natAbs := by
      simp [awSplitTable, hzero, hx_pos]
    have hr_val : awSplitTable N θ ((x : ℤ) + 1) =
        swV N θ ((x : ℤ) - (N : ℤ) + 1).natAbs := by
      dsimp only [awSplitTable]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
        show (x : ℤ) + 1 - (N : ℤ) = (x : ℤ) - (N : ℤ) + 1 by ring]
    have hl_val : awSplitTable N θ ((x : ℤ) - 1) =
        swV N θ ((x : ℤ) - (N : ℤ) - 1).natAbs := by
      dsimp only [awSplitTable]
      split_ifs with h1 h2
      · rw [show (x : ℤ) - (N : ℤ) - 1 = ((x : ℤ) - 1) - (N : ℤ) by ring, h1, zero_sub,
          Int.natAbs_neg, Int.natAbs_natCast, swV_top]
      · rw [show (x : ℤ) - 1 - (N : ℤ) = (x : ℤ) - (N : ℤ) - 1 by ring]
      · omega
    have hp_rel : alternatingWellsRightProb N (x : ℤ) θ =
        singleWellRightProb ((x : ℤ) - (N : ℤ)) θ := by
      by_cases hxN : (x : ℤ) ≤ (N : ℤ)
      · rw [alternatingWellsRightProb_of_mem N ⟨by omega, hxN⟩,
          singleWellRightProb_of_le_zero (by omega)]
      · rw [alternatingWellsRightProb_of_notMem N (by omega),
          singleWellRightProb_of_one_le (by omega)]
    rw [hx_val, hr_val, hl_val, hp_rel]
    have hsw := sw_poisson_int hN hθ0 hy_lo hy_hi
    linarith

/-- For every `1 ≤ N`, `θ ∈ (0, 1)`, and `x : sserwBox (2 * N)`, the expected hitting time of
`{-2N, 0, 2N}` under the alternating-wells walk is finite (`≠ ⊤`). -/
theorem aw_meanSetHittingTime_union_origin_ne_top {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) (x : sserwBox (2 * N)) :
    (envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)}) x ≠ ⊤ :=
  meanSetHittingTime_ne_top_of_superharmonic _
    (u := fun y ↦ awSplitTable N θ (y : ℤ))
    (fun y ↦ awSplitTable_nonneg N θ (y : ℤ))
    (fun _ hy ↦ (awSplitTable_step hN hθ0 hθ1 hy).ge) x

private lemma aw_toReal_meanSetHittingTime_union_origin_eq_table {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) (x : sserwBox (2 * N)) :
    ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)}) x).toReal =
      awSplitTable N θ (x : ℤ) := by
  symm
  refine eq_toReal_meanSetHittingTime_box _
    (aw_meanSetHittingTime_union_origin_ne_top hN hθ0 hθ1) ?_
    (fun y hy ↦ awSplitTable_step hN hθ0 hθ1 hy) x
  intro y hy
  simp only [Set.mem_union, Set.mem_singleton_iff, mem_sserwBoundary_iff, Subtype.ext_iff,
    coe_sserwOrigin] at hy
  rcases hy with (hbot | htop) | hzero
  · dsimp only [awSplitTable]
    rw [hbot, ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      show -((2 * N : ℕ) : ℤ) + (N : ℤ) = -(N : ℤ) by push_cast; ring,
      Int.natAbs_neg, Int.natAbs_natCast, swV_top]
  · dsimp only [awSplitTable]
    rw [htop, ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
      show ((2 * N : ℕ) : ℤ) - (N : ℤ) = (N : ℤ) by push_cast; ring,
      Int.natAbs_natCast, swV_top]
  · simp [awSplitTable, hzero]

private lemma singleWell_toReal_meanSetHittingTime_eq_swV {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (y : sserwBox N) :
    ((envKernel (singleWellKernel hN) θ).meanSetHittingTime (sserwBoundary N) y).toReal =
      swV N θ (y : ℤ).natAbs := by
  symm
  refine eq_toReal_meanSetHittingTime_box _ (singleWell_meanSetHittingTime_ne_top hN hθ0)
    (v := fun z ↦ swV N θ (z : ℤ).natAbs) ?_ ?_ y
  · intro z hz
    rcases mem_sserwBoundary_iff.mp hz with hbot | htop
    · rw [hbot, Int.natAbs_neg, Int.natAbs_natCast, swV_top]
    · rw [htop, Int.natAbs_natCast, swV_top]
  · intro z hz
    obtain ⟨hlo, hhi⟩ := box_interior_bounds hz
    rw [envKernel_apply, singleWellKernel_apply, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    rw [coe_sserwStepRight_of_lt hN hhi, coe_sserwStepLeft_of_gt hN hlo]
    have hst := sw_poisson_int hN hθ0 hlo hhi
    linarith

/-- On the right half-box `0 < x`, the expected hitting time of `{-2N, 0, 2N}` under the
alternating-wells walk at `θ` equals the single-well expected hitting time of `{-N, N}` from
`x - N` at `θ` (`\label{eq:totti}`, Appendix `\label{sec:proofs_unpredict}`). -/
theorem aw_toReal_meanSetHittingTime_union_origin_of_pos {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    {x : sserwBox (2 * N)} (hx : 0 < (x : ℤ)) :
    ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)}) x).toReal =
      ((envKernel (singleWellKernel hN) θ).meanSetHittingTime (sserwBoundary N)
        ⟨(x : ℤ) - (N : ℤ), ⟨by have := x.2.1; omega, by have := x.2.2; omega⟩⟩).toReal := by
  have hx0 : (x : ℤ) ≠ 0 := by omega
  rw [aw_toReal_meanSetHittingTime_union_origin_eq_table hN hθ0 hθ1,
    singleWell_toReal_meanSetHittingTime_eq_swV hN hθ0]
  simp [awSplitTable, hx0, hx]

/-- On the left half-box `x < 0`, the expected hitting time of `{-2N, 0, 2N}` under the
alternating-wells walk at `θ` equals the single-well expected hitting time of `{-N, N}` from
`x + N` at `unitInterval.symm θ` (`\label{eq:totti}`, Appendix `\label{sec:proofs_unpredict}`). -/
theorem aw_toReal_meanSetHittingTime_union_origin_of_neg {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    {x : sserwBox (2 * N)} (hx : (x : ℤ) < 0) :
    ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)}) x).toReal =
      ((envKernel (singleWellKernel hN) (unitInterval.symm θ)).meanSetHittingTime (sserwBoundary N)
        ⟨(x : ℤ) + (N : ℤ), ⟨by have := x.2.1; omega, by have := x.2.2; omega⟩⟩).toReal := by
  have hx0 : (x : ℤ) ≠ 0 := by omega
  have hnot : ¬ (0 < (x : ℤ)) := by omega
  have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  rw [aw_toReal_meanSetHittingTime_union_origin_eq_table hN hθ0 hθ1,
    singleWell_toReal_meanSetHittingTime_eq_swV hN hq0]
  simp [awSplitTable, hx0, hnot]

/-- Across all `x : sserwBox (2 * N)`, the expected hitting time of `{-2N, 0, 2N}` under the
alternating-wells walk at `θ` is at most `max (m_N^{sw}(θ)) (m_N^{sw}(1 - θ))`. -/
theorem aw_toReal_meanSetHittingTime_union_origin_le_max {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) (x : sserwBox (2 * N)) :
    ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)}) x).toReal ≤
      max (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ)
        (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N)
          (unitInterval.symm θ)) := by
  have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  rcases lt_trichotomy (x : ℤ) 0 with hx_neg | hx_zero | hx_pos
  · rw [aw_toReal_meanSetHittingTime_union_origin_of_neg hN hθ0 hθ1 hx_neg]
    exact (singleWell_toReal_meanSetHittingTime_le_origin hN hq0 _).trans (le_max_right _ _)
  · have hx_eq : x = sserwOrigin (2 * N) := Subtype.ext (by simpa using hx_zero)
    rw [hx_eq, (envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime_eq_zero_of_mem
      MeasurableSet.of_discrete (Or.inr rfl), ENNReal.toReal_zero]
    have h0_le : 0 ≤ meanSwitchingTime (singleWellKernel hN)
        (sserwOrigin N) (sserwBoundary N) θ := by
      rw [meanSwitchingTime_apply]
      exact ENNReal.toReal_nonneg
    exact h0_le.trans (le_max_left _ _)
  · rw [aw_toReal_meanSetHittingTime_union_origin_of_pos hN hθ0 hθ1 hx_pos]
    exact (singleWell_toReal_meanSetHittingTime_le_origin hN hθ0 _).trans (le_max_left _ _)

/-- **Claim (first branch, Appendix `\label{sec:proofs_unpredict}`, line 2217)**: for
`1 / 2 < θ < 1`, the maximum over `x ∈ [-2N, 2N]` of the expected hitting time of `{-2N, 0, 2N}`
is attained at `x = -N` (where it equals `m_N^{sw}(1 - θ)`). -/
theorem aw_toReal_meanSetHittingTime_union_origin_le_of_gt_half {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ : 1 / 2 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) (x : sserwBox (2 * N)) :
    ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)}) x).toReal ≤
      ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
        (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)})
        ⟨-(N : ℤ), ⟨by omega, by omega⟩⟩).toReal := by
  have hθ0 : 0 < (θ : ℝ) := by linarith
  have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hq_le : ((unitInterval.symm θ : unitInterval) : ℝ) ≤ (θ : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have h_at_negN : ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)})
      ⟨-(N : ℤ), ⟨by omega, by omega⟩⟩).toReal =
      meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N)
        (unitInterval.symm θ) := by
    rw [aw_toReal_meanSetHittingTime_union_origin_of_neg hN hθ0 hθ1 (by simp; omega),
      meanSwitchingTime_apply]
    congr 1; congr 1; ext; simp
  rw [h_at_negN]
  exact (aw_toReal_meanSetHittingTime_union_origin_le_max hN hθ0 hθ1 x).trans
    (max_le (antitoneOn_singleWell_meanSwitchingTime hN hq0 hθ0 hq_le) le_rfl)

/-- **Claim (second branch, Appendix `\label{sec:proofs_unpredict}`, line 2219)**: for
`0 < θ < 1 / 2`, the maximum over `x ∈ [-2N, 2N]` of the expected hitting time of `{-2N, 0, 2N}`
is attained at `x = N` (where it equals `m_N^{sw}(θ)`). -/
theorem aw_toReal_meanSetHittingTime_union_origin_le_of_lt_half {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ : (θ : ℝ) < 1 / 2) (x : sserwBox (2 * N)) :
    ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)}) x).toReal ≤
      ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
        (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)})
        ⟨(N : ℤ), ⟨by omega, by omega⟩⟩).toReal := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  have hq0 : 0 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have h_le_q : (θ : ℝ) ≤ ((unitInterval.symm θ : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]; linarith
  have h_at_posN : ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)})
      ⟨(N : ℤ), ⟨by omega, by omega⟩⟩).toReal =
      meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ := by
    rw [aw_toReal_meanSetHittingTime_union_origin_of_pos hN hθ0 hθ1 (by simp; omega),
      meanSwitchingTime_apply]
    congr 1; congr 1; ext; simp
  rw [h_at_posN]
  exact (aw_toReal_meanSetHittingTime_union_origin_le_max hN hθ0 hθ1 x).trans
    (max_le le_rfl (antitoneOn_singleWell_meanSwitchingTime hN hθ0 hq0 h_le_q))

/-- Linear drift upper bound `N / |2θ - 1|` on the peak half-box `(2θ - 1) x > 0` (`x > 0` when
`θ > 1 / 2` and `x < 0` when `θ < 1 / 2`) for hitting `{-2N, 0, 2N}`. -/
theorem aw_toReal_meanSetHittingTime_union_origin_le_of_mul_pos {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    {x : sserwBox (2 * N)} (hx : 0 < (2 * (θ : ℝ) - 1) * ((x : ℤ) : ℝ)) :
    ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪ {sserwOrigin (2 * N)}) x).toReal ≤
      (N : ℝ) / |2 * (θ : ℝ) - 1| := by
  rcases lt_trichotomy (θ : ℝ) (1 / 2 : ℝ) with hlt | heq | hgt
  · have hx_neg : (x : ℤ) < 0 := by
      have : ((x : ℤ) : ℝ) < 0 := by nlinarith
      exact_mod_cast this
    have hq_gt : 1 / 2 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
      rw [unitInterval.coe_symm_eq]; linarith
    have habs : |2 * (θ : ℝ) - 1| = 2 * ((unitInterval.symm θ : unitInterval) : ℝ) - 1 := by
      rw [unitInterval.coe_symm_eq, abs_of_neg (by linarith)]; ring
    rw [aw_toReal_meanSetHittingTime_union_origin_of_neg hN hθ0 hθ1 hx_neg, habs]
    exact (singleWell_toReal_meanSetHittingTime_le_origin hN (by linarith) _).trans
      (singleWell_meanSwitchingTime_le_of_gt_half hN hq_gt)
  · exfalso; rw [heq] at hx; linarith
  · have hx_pos : 0 < (x : ℤ) := by
      have : (0 : ℝ) < ((x : ℤ) : ℝ) := by nlinarith
      exact_mod_cast this
    rw [aw_toReal_meanSetHittingTime_union_origin_of_pos hN hθ0 hθ1 hx_pos,
      abs_of_pos (by linarith)]
    exact (singleWell_toReal_meanSetHittingTime_le_origin hN hθ0 _).trans
      (singleWell_meanSwitchingTime_le_of_gt_half hN hgt)

private noncomputable def awWellsLyapunovGt (N : ℕ) (θ : unitInterval) (x : ℤ) : ℝ :=
  if x = -(2 * (N : ℤ)) ∨ x = -(N : ℤ) ∨ x = 0 ∨ x = (N : ℤ) ∨ x = 2 * (N : ℤ) then 0
  else
    (if x < -(N : ℤ) then ((-(N : ℤ) - x : ℤ) : ℝ)
     else if x < 0 then ((x + (N : ℤ) : ℤ) : ℝ)
     else if x < (N : ℤ) then (x : ℝ)
     else ((2 * (N : ℤ) - x : ℤ) : ℝ)) / (2 * (θ : ℝ) - 1)

private noncomputable def awWellsLyapunov (N : ℕ) (θ : unitInterval) (x : ℤ) : ℝ :=
  if 1 / 2 < (θ : ℝ) then awWellsLyapunovGt N θ x
  else awWellsLyapunovGt N (unitInterval.symm θ) (-x)

private lemma awWellsLyapunovGt_nonneg {N : ℕ} {θ : unitInterval} (hgt : 1 / 2 < (θ : ℝ))
    {x : ℤ} (hx_hi : x ≤ 2 * (N : ℤ)) : 0 ≤ awWellsLyapunovGt N θ x := by
  dsimp only [awWellsLyapunovGt]
  split_ifs with hbar h1 h2 h3
  · exact le_rfl
  all_goals exact div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ _)) (by linarith)

private lemma awWellsLyapunovGt_le {N : ℕ} {θ : unitInterval} (hgt : 1 / 2 < (θ : ℝ))
    {x : ℤ} (hx_lo : -(2 * (N : ℤ)) ≤ x) :
    awWellsLyapunovGt N θ x ≤ (N : ℝ) / (2 * (θ : ℝ) - 1) := by
  dsimp only [awWellsLyapunovGt]
  split_ifs with hbar h1 h2 h3
  · exact div_nonneg (Nat.cast_nonneg N) (by linarith)
  · exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show -(N : ℤ) - x ≤ (N : ℤ) by omega)) (by linarith)
  · exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show x + (N : ℤ) ≤ (N : ℤ) by omega)) (by linarith)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (show x ≤ (N : ℤ) by omega)) (by linarith)
  · exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show 2 * (N : ℤ) - x ≤ (N : ℤ) by omega)) (by linarith)

private lemma awWellsLyapunov_nonneg {N : ℕ} {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2)
    {x : ℤ} (hx_lo : -(2 * (N : ℤ)) ≤ x) (hx_hi : x ≤ 2 * (N : ℤ)) :
    0 ≤ awWellsLyapunov N θ x := by
  dsimp only [awWellsLyapunov]
  split_ifs with hgt
  · exact awWellsLyapunovGt_nonneg hgt hx_hi
  · have hq : 1 / 2 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
      rw [unitInterval.coe_symm_eq]; linarith [lt_of_le_of_ne (not_lt.mp hgt) hθ]
    exact awWellsLyapunovGt_nonneg hq (by omega)

private lemma awWellsLyapunov_le {N : ℕ} {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2)
    {x : ℤ} (hx_lo : -(2 * (N : ℤ)) ≤ x) (hx_hi : x ≤ 2 * (N : ℤ)) :
    awWellsLyapunov N θ x ≤ (N : ℝ) / |2 * (θ : ℝ) - 1| := by
  dsimp only [awWellsLyapunov]
  split_ifs with hgt
  · rw [abs_of_pos (by linarith)]
    exact awWellsLyapunovGt_le hgt hx_lo
  · have hlt : (θ : ℝ) < 1 / 2 := lt_of_le_of_ne (not_lt.mp hgt) hθ
    have hq : 1 / 2 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
      rw [unitInterval.coe_symm_eq]; linarith
    have habs : |2 * (θ : ℝ) - 1| = 2 * ((unitInterval.symm θ : unitInterval) : ℝ) - 1 := by
      rw [unitInterval.coe_symm_eq, abs_of_neg (by linarith)]; ring
    rw [habs]
    exact awWellsLyapunovGt_le hq (by omega)

private lemma awWellsLyapunovGt_le_I1 {N : ℕ} {θ : unitInterval} (hgt : 1 / 2 < (θ : ℝ))
    {z : ℤ} (hz_hi : z ≤ -(N : ℤ)) :
    awWellsLyapunovGt N θ z ≤ ((-(N : ℤ) - z : ℤ) : ℝ) / (2 * (θ : ℝ) - 1) := by
  dsimp only [awWellsLyapunovGt]
  split_ifs with hb h1 h2 h3
  · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ -(N : ℤ) - z by omega)) (by linarith)
  · exact le_rfl
  all_goals omega

private lemma awWellsLyapunovGt_le_I2 {N : ℕ} {θ : unitInterval} (hgt : 1 / 2 < (θ : ℝ))
    {z : ℤ} (hz_lo : -(N : ℤ) ≤ z) (hz_hi : z ≤ 0) :
    awWellsLyapunovGt N θ z ≤ ((z + (N : ℤ) : ℤ) : ℝ) / (2 * (θ : ℝ) - 1) := by
  dsimp only [awWellsLyapunovGt]
  split_ifs with hb h1 h2 h3
  · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ z + (N : ℤ) by omega)) (by linarith)
  · omega
  · exact le_rfl
  all_goals omega

private lemma awWellsLyapunovGt_le_I3 (N : ℕ) {θ : unitInterval} (hgt : 1 / 2 < (θ : ℝ))
    {z : ℤ} (hz_lo : 0 ≤ z) (hz_hi : z ≤ (N : ℤ)) :
    awWellsLyapunovGt N θ z ≤ (z : ℝ) / (2 * (θ : ℝ) - 1) := by
  dsimp only [awWellsLyapunovGt]
  split_ifs with hb h1 h2 h3
  · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ z by omega)) (by linarith)
  · omega
  · omega
  · exact le_rfl
  · omega

private lemma awWellsLyapunovGt_le_I4 {N : ℕ} {θ : unitInterval} (hgt : 1 / 2 < (θ : ℝ))
    {z : ℤ} (hz_lo : (N : ℤ) ≤ z) (hz_hi : z ≤ 2 * (N : ℤ)) :
    awWellsLyapunovGt N θ z ≤ ((2 * (N : ℤ) - z : ℤ) : ℝ) / (2 * (θ : ℝ) - 1) := by
  dsimp only [awWellsLyapunovGt]
  split_ifs with hb h1 h2 h3
  · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ 2 * (N : ℤ) - z by omega)) (by linarith)
  · omega
  · omega
  · omega
  · exact le_rfl

private lemma awWellsLyapunovGt_step_calc {θ d c : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hd : d = 2 * θ - 1) (hd_pos : 0 < d) {u_dec u_inc : ℝ}
    (h_dec : u_dec ≤ (c - 1) / d) (h_inc : u_inc ≤ (c + 1) / d) :
    1 + (θ * u_dec + (1 - θ) * u_inc) ≤ c / d := by
  have hcomb : 1 + (θ * ((c - 1) / d) + (1 - θ) * ((c + 1) / d)) = c / d := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div, one_add_div hd_pos.ne', hd]
    congr 1; ring
  nlinarith

private lemma awWellsLyapunovGt_int_step {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hgt : 1 / 2 < (θ : ℝ)) {x : ℤ} (hx_lo : -(2 * (N : ℤ)) < x) (hx_hi : x < 2 * (N : ℤ))
    (hnegN : x ≠ -(N : ℤ)) (h0 : x ≠ 0) (hposN : x ≠ (N : ℤ)) :
    1 + ((alternatingWellsRightProb N x θ : ℝ) * awWellsLyapunovGt N θ (x + 1) +
        (1 - (alternatingWellsRightProb N x θ : ℝ)) * awWellsLyapunovGt N θ (x - 1)) ≤
      awWellsLyapunovGt N θ x := by
  have hd : 0 < 2 * (θ : ℝ) - 1 := by linarith
  have hnot_bar : ¬ (x = -(2 * (N : ℤ)) ∨ x = -(N : ℤ) ∨ x = 0 ∨
      x = (N : ℤ) ∨ x = 2 * (N : ℤ)) := by omega
  rcases lt_or_gt_of_ne hnegN with h1 | h1
  · rw [alternatingWellsRightProb_of_notMem N (by omega)]
    have hux : awWellsLyapunovGt N θ x = (-(N : ℝ) - (x : ℝ)) / (2 * (θ : ℝ) - 1) := by
      simp [awWellsLyapunovGt, hnot_bar, h1]
    have hur : awWellsLyapunovGt N θ (x + 1) ≤ (-(N : ℝ) - (x : ℝ) - 1) / (2 * (θ : ℝ) - 1) := by
      have h := awWellsLyapunovGt_le_I1 hgt (by omega : x + 1 ≤ -(N : ℤ)); push_cast at h
      convert h using 2; ring
    have hul : awWellsLyapunovGt N θ (x - 1) ≤ (-(N : ℝ) - (x : ℝ) + 1) / (2 * (θ : ℝ) - 1) := by
      have h := awWellsLyapunovGt_le_I1 hgt (by omega : x - 1 ≤ -(N : ℤ)); push_cast at h
      convert h using 2; ring
    rw [hux]; exact awWellsLyapunovGt_step_calc θ.2.1 θ.2.2 rfl hd hur hul
  · rcases lt_or_gt_of_ne h0 with h2 | h2
    · rw [alternatingWellsRightProb_of_mem N ⟨by omega, by omega⟩, unitInterval.coe_symm_eq]
      have hux : awWellsLyapunovGt N θ x = ((x : ℝ) + (N : ℝ)) / (2 * (θ : ℝ) - 1) := by
        simp [awWellsLyapunovGt, hnot_bar, not_lt.mpr h1.le, h2]
      have hur : awWellsLyapunovGt N θ (x + 1) ≤ ((x : ℝ) + (N : ℝ) + 1) / (2 * (θ : ℝ) - 1) := by
        have h := awWellsLyapunovGt_le_I2 hgt (by omega : -(N : ℤ) ≤ x + 1) (by omega)
        push_cast at h; convert h using 2; ring
      have hul : awWellsLyapunovGt N θ (x - 1) ≤ ((x : ℝ) + (N : ℝ) - 1) / (2 * (θ : ℝ) - 1) := by
        have h := awWellsLyapunovGt_le_I2 hgt (by omega : -(N : ℤ) ≤ x - 1) (by omega)
        push_cast at h; convert h using 2; ring
      rw [hux, show 1 - (1 - (θ : ℝ)) = (θ : ℝ) by ring]
      conv_lhs => arg 2; rw [add_comm]
      exact awWellsLyapunovGt_step_calc θ.2.1 θ.2.2 rfl hd hul hur
    · rcases lt_or_gt_of_ne hposN with h3 | h3
      · rw [alternatingWellsRightProb_of_mem N ⟨by omega, by omega⟩, unitInterval.coe_symm_eq]
        have hux : awWellsLyapunovGt N θ x = (x : ℝ) / (2 * (θ : ℝ) - 1) := by
          simp [awWellsLyapunovGt, hnot_bar, not_lt.mpr h1.le, not_lt.mpr h2.le, h3]
        have hur : awWellsLyapunovGt N θ (x + 1) ≤ ((x : ℝ) + 1) / (2 * (θ : ℝ) - 1) := by
          have h := awWellsLyapunovGt_le_I3 N hgt (by omega : 0 ≤ x + 1) (by omega)
          push_cast at h; exact h
        have hul : awWellsLyapunovGt N θ (x - 1) ≤ ((x : ℝ) - 1) / (2 * (θ : ℝ) - 1) := by
          have h := awWellsLyapunovGt_le_I3 N hgt (by omega : 0 ≤ x - 1) (by omega)
          push_cast at h; exact h
        rw [hux, show 1 - (1 - (θ : ℝ)) = (θ : ℝ) by ring]
        conv_lhs => arg 2; rw [add_comm]
        exact awWellsLyapunovGt_step_calc θ.2.1 θ.2.2 rfl hd hul hur
      · rw [alternatingWellsRightProb_of_notMem N (by omega)]
        have hux : awWellsLyapunovGt N θ x = (2 * (N : ℝ) - (x : ℝ)) / (2 * (θ : ℝ) - 1) := by
          simp [awWellsLyapunovGt, hnot_bar, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
        have hur : awWellsLyapunovGt N θ (x + 1) ≤
            (2 * (N : ℝ) - (x : ℝ) - 1) / (2 * (θ : ℝ) - 1) := by
          have h := awWellsLyapunovGt_le_I4 hgt (by omega : (N : ℤ) ≤ x + 1) (by omega)
          push_cast at h; convert h using 2; ring
        have hul : awWellsLyapunovGt N θ (x - 1) ≤
            (2 * (N : ℝ) - (x : ℝ) + 1) / (2 * (θ : ℝ) - 1) := by
          have h := awWellsLyapunovGt_le_I4 hgt (by omega : (N : ℤ) ≤ x - 1) (by omega)
          push_cast at h; convert h using 2; ring
        rw [hux]; exact awWellsLyapunovGt_step_calc θ.2.1 θ.2.2 rfl hd hur hul

private lemma awWellsLyapunov_step {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ : (θ : ℝ) ≠ 1 / 2) {x : sserwBox (2 * N)}
    (hx : x ∉ sserwBoundary (2 * N) ∪
      {⟨-(N : ℤ), ⟨by omega, by omega⟩⟩, sserwOrigin (2 * N), ⟨(N : ℤ), ⟨by omega, by omega⟩⟩}) :
    1 + ∫ z, awWellsLyapunov N θ (z : ℤ) ∂(envKernel (alternatingWellsKernel hN) θ x) ≤
      awWellsLyapunov N θ (x : ℤ) := by
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, mem_sserwBoundary_iff,
    Subtype.ext_iff, coe_sserwOrigin, not_or] at hx
  obtain ⟨⟨hbot, htop⟩, hnegN, h0, hposN⟩ := hx
  have hx_lo : -(2 * (N : ℤ)) < (x : ℤ) := by have := x.2.1; push_cast at this; omega
  have hx_hi : (x : ℤ) < 2 * (N : ℤ) := by have := x.2.2; push_cast at this; omega
  rw [integral_env_alternatingWells, coe_sserwStepRight_of_lt (by omega : 1 ≤ 2 * N) (by omega),
    coe_sserwStepLeft_of_gt (by omega : 1 ≤ 2 * N) (by omega)]
  dsimp only [awWellsLyapunov]
  split_ifs with hgt
  · exact awWellsLyapunovGt_int_step hN hgt hx_lo hx_hi hnegN h0 hposN
  · have hq : 1 / 2 < ((unitInterval.symm θ : unitInterval) : ℝ) := by
      rw [unitInterval.coe_symm_eq]; linarith [lt_of_le_of_ne (not_lt.mp hgt) hθ]
    have hp_rel : (alternatingWellsRightProb N (x : ℤ) θ : ℝ) =
        1 - (alternatingWellsRightProb N (-(x : ℤ)) (unitInterval.symm θ) : ℝ) := by
      by_cases hmem : -(N : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) ≤ (N : ℤ)
      · rw [alternatingWellsRightProb_of_mem N hmem,
          alternatingWellsRightProb_of_mem N ⟨by omega, by omega⟩, unitInterval.symm_symm,
          unitInterval.coe_symm_eq]
      · rw [alternatingWellsRightProb_of_notMem N hmem,
          alternatingWellsRightProb_of_notMem N (by omega), unitInterval.coe_symm_eq]
        ring
    rw [hp_rel, show -((x : ℤ) + 1) = -(x : ℤ) - 1 by ring,
      show -((x : ℤ) - 1) = -(x : ℤ) + 1 by ring]
    have hst := awWellsLyapunovGt_int_step hN hq (by omega : -(2 * (N : ℤ)) < -(x : ℤ))
      (by omega : -(x : ℤ) < 2 * (N : ℤ)) (by omega) (by omega) (by omega)
    linarith

private lemma awWellsLyapunov_box_nonneg {N : ℕ} {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2)
    (y : sserwBox (2 * N)) : 0 ≤ awWellsLyapunov N θ (y : ℤ) :=
  awWellsLyapunov_nonneg hθ (by have := y.2.1; push_cast at this; linarith)
    (by have := y.2.2; push_cast at this; linarith)

/-- For every `1 ≤ N`, `θ ≠ 1 / 2`, and `x : sserwBox (2 * N)`, the expected hitting time of
`{-2N, -N, 0, N, 2N}` under the alternating-wells walk is finite (`≠ ⊤`). -/
theorem aw_meanSetHittingTime_union_wells_ne_top {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ : (θ : ℝ) ≠ 1 / 2) (x : sserwBox (2 * N)) :
    (envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪
        {⟨-(N : ℤ), ⟨by omega, by omega⟩⟩, sserwOrigin (2 * N), ⟨(N : ℤ), ⟨by omega, by omega⟩⟩})
      x ≠ ⊤ :=
  meanSetHittingTime_ne_top_of_superharmonic _ (awWellsLyapunov_box_nonneg hθ)
    (fun _ hy ↦ awWellsLyapunov_step hN hθ hy) x

/-- Uniform linear upper bound `N / |2θ - 1|` across all `x : sserwBox (2 * N)` and all
`θ ≠ 1 / 2` for hitting `{-2N, -N, 0, N, 2N}` under the alternating-wells walk. -/
theorem aw_toReal_meanSetHittingTime_union_wells_le {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ : (θ : ℝ) ≠ 1 / 2) (x : sserwBox (2 * N)) :
    ((envKernel (alternatingWellsKernel hN) θ).meanSetHittingTime
      (sserwBoundary (2 * N) ∪
        {⟨-(N : ℤ), ⟨by omega, by omega⟩⟩, sserwOrigin (2 * N), ⟨(N : ℤ), ⟨by omega, by omega⟩⟩})
      x).toReal ≤ (N : ℝ) / |2 * (θ : ℝ) - 1| :=
  (toReal_meanSetHittingTime_le_of_superharmonic _ (awWellsLyapunov_box_nonneg hθ)
    (fun _ hy ↦ awWellsLyapunov_step hN hθ hy) x).trans
    (awWellsLyapunov_le hθ (by have := x.2.1; push_cast at this; linarith)
      (by have := x.2.2; push_cast at this; linarith))

end AlternatingWellsUnionBounds

/-! ### Section 3.5 & Appendix `\label{app:lemmas}`: Limiting Growth Rate and Uniform Convergence -/

section AlternatingWellsLimit

/-- Limiting exponential growth rate `h(θ) = |log ((1 - θ) / θ)|` (`\label{def:limit_potential_AW}`,
Section 3.5) of the alternating-wells SSERW expected switching time on `(0, 1)`. -/
noncomputable def awLimitPotential (θ : unitInterval) : ℝ :=
  |Real.log ((1 - (θ : ℝ)) / (θ : ℝ))|

theorem awLimitPotential_def (θ : unitInterval) :
    awLimitPotential θ = |Real.log ((1 - (θ : ℝ)) / (θ : ℝ))| := by rfl

/-- Reflection symmetry `h(1 - θ) = h(θ)` of `awLimitPotential` on `(0, 1)`. -/
theorem awLimitPotential_symm {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) :
    awLimitPotential (unitInterval.symm θ) = awLimitPotential θ := by
  have hq0 : 0 < 1 - (θ : ℝ) := sub_pos.mpr hθ1
  rw [awLimitPotential_def, awLimitPotential_def, unitInterval.coe_symm_eq,
    show 1 - (1 - (θ : ℝ)) = (θ : ℝ) by ring,
    show (θ : ℝ) / (1 - (θ : ℝ)) = ((1 - (θ : ℝ)) / (θ : ℝ))⁻¹ by field_simp [hθ0.ne', hq0.ne'],
    Real.log_inv, abs_neg]

/-- `awLimitPotential` is continuous on `Set.Ioo (0 : unitInterval) 1`. -/
theorem continuousOn_awLimitPotential :
    ContinuousOn awLimitPotential (Set.Ioo (0 : unitInterval) 1) := by
  have hratio : ContinuousOn (fun θ : unitInterval ↦ (1 - (θ : ℝ)) / (θ : ℝ))
      (Set.Ioo (0 : unitInterval) 1) :=
    (continuous_const.sub continuous_subtype_val).continuousOn.div
      continuous_subtype_val.continuousOn fun _ hθ ↦ ne_of_gt hθ.1
  have hlog : ContinuousOn (fun θ : unitInterval ↦ Real.log ((1 - (θ : ℝ)) / (θ : ℝ)))
      (Set.Ioo (0 : unitInterval) 1) :=
    Real.continuousOn_log.comp hratio fun θ hθ ↦
      Set.mem_compl_singleton_iff.mpr
        (div_pos (sub_pos.mpr (show (θ : ℝ) < 1 from hθ.2))
          (show (0 : ℝ) < (θ : ℝ) from hθ.1)).ne'
  exact hlog.abs

/-- `awLimitPotential` is antitone on `{θ : unitInterval | 0 < (θ : ℝ) ∧ (θ : ℝ) ≤ 1 / 2}`. -/
theorem antitoneOn_awLimitPotential :
    AntitoneOn awLimitPotential {θ : unitInterval | 0 < (θ : ℝ) ∧ (θ : ℝ) ≤ 1 / 2} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  have hr2_ge1 : 1 ≤ (1 - (θ₂ : ℝ)) / (θ₂ : ℝ) := (one_le_div hθ₂.1).mpr (by linarith [hθ₂.2])
  have hr_div : (1 - (θ₂ : ℝ)) / (θ₂ : ℝ) ≤ (1 - (θ₁ : ℝ)) / (θ₁ : ℝ) := by
    rw [div_le_div_iff₀ hθ₂.1 hθ₁.1]; nlinarith [show (θ₁ : ℝ) ≤ (θ₂ : ℝ) from hle]
  have hr1_ge1 : 1 ≤ (1 - (θ₁ : ℝ)) / (θ₁ : ℝ) := hr2_ge1.trans hr_div
  rw [awLimitPotential_def, awLimitPotential_def,
    abs_of_nonneg (Real.log_nonneg hr2_ge1), abs_of_nonneg (Real.log_nonneg hr1_ge1)]
  exact Real.log_le_log (zero_lt_one.trans_le hr2_ge1) hr_div

/-- `awLimitPotential` is monotone on `{θ : unitInterval | 1 / 2 ≤ (θ : ℝ) ∧ (θ : ℝ) < 1}`. -/
theorem monotoneOn_awLimitPotential :
    MonotoneOn awLimitPotential {θ : unitInterval | 1 / 2 ≤ (θ : ℝ) ∧ (θ : ℝ) < 1} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  have h1 : 0 < (θ₁ : ℝ) := by linarith [hθ₁.1]
  have h2 : 0 < (θ₂ : ℝ) := by linarith [hθ₂.1]
  rw [← awLimitPotential_symm h1 hθ₁.2, ← awLimitPotential_symm h2 hθ₂.2]
  refine antitoneOn_awLimitPotential ?_ ?_ ?_
  · rw [Set.mem_ofPred_eq, unitInterval.coe_symm_eq]
    exact ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩
  · rw [Set.mem_ofPred_eq, unitInterval.coe_symm_eq]
    exact ⟨by linarith [hθ₁.2], by linarith [hθ₁.1]⟩
  · change ((unitInterval.symm θ₂ : unitInterval) : ℝ) ≤
      ((unitInterval.symm θ₁ : unitInterval) : ℝ)
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    linarith [show (θ₁ : ℝ) ≤ (θ₂ : ℝ) from hle]

private lemma awMean_two_sided_bound {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ_half : (θ : ℝ) ≤ 1 / 2) :
    ((1 - (θ : ℝ)) / (θ : ℝ))⁻¹ * ((1 - (θ : ℝ)) / (θ : ℝ)) ^ N ≤ awMean N θ ∧
      awMean N θ ≤ 8 * (N : ℝ) ^ 2 * ((1 - (θ : ℝ)) / (θ : ℝ)) ^ N := by
  have hθ1 : (θ : ℝ) < 1 := by linarith
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  have hr1 : 1 ≤ r := (one_le_div hθ0).mpr (by linarith)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr_ne : r ≠ 0 := hr0.ne'
  rw [aw_meanSwitchingTime_poly_ratio hN hθ0 hθ1]
  have hsum_lo : r ^ (N - 1) ≤ ∑ j ∈ Finset.range N, r ^ j :=
    Finset.single_le_sum (f := fun j ↦ r ^ j) (fun _ _ ↦ pow_nonneg hr0.le _)
      (Finset.mem_range.mpr (by omega))
  have hsum_hi : ∑ j ∈ Finset.range N, r ^ j ≤ (N : ℝ) * r ^ (N - 1) := by
    calc ∑ j ∈ Finset.range N, r ^ j
        ≤ ∑ _j ∈ Finset.range N, r ^ (N - 1) :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_right₀ hr1
            (by have := Finset.mem_range.mp hj; omega)
      _ = (N : ℝ) * r ^ (N - 1) := by simp
  have hsq_lo : (r ^ (N - 1)) ^ 2 ≤ (∑ j ∈ Finset.range N, r ^ j) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hr0.le _) hsum_lo 2
  have hsq_hi : (∑ j ∈ Finset.range N, r ^ j) ^ 2 ≤ ((N : ℝ) * r ^ (N - 1)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0.le _) hsum_hi 2
  have hnum_lo : r ^ (N + 1) ≤ r ^ (N + 1) + r ^ N + r + 1 := by
    linarith [pow_nonneg hr0.le N, hr0.le]
  have hnum_hi : r ^ (N + 1) + r ^ N + r + 1 ≤ 4 * r ^ (N + 1) := by
    have h1 : 1 ≤ r ^ (N + 1) := one_le_pow₀ hr1
    have h2 : r ≤ r ^ (N + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hr1 (by omega : 1 ≤ N + 1)
    have h3 : r ^ N ≤ r ^ (N + 1) := pow_le_pow_right₀ hr1 (by omega)
    linarith
  have hden_pos : 0 < r ^ (2 * N) + r ^ (N - 1) := by positivity
  have hden_lo : r ^ (2 * N) ≤ r ^ (2 * N) + r ^ (N - 1) :=
    le_add_of_nonneg_right (pow_nonneg hr0.le _)
  have hden_hi : r ^ (2 * N) + r ^ (N - 1) ≤ 2 * r ^ (2 * N) := by
    linarith [pow_le_pow_right₀ hr1 (by omega : N - 1 ≤ 2 * N)]
  have hexp_id : (r ^ (N - 1)) ^ 2 * r ^ (N + 1) = r ^ (2 * N) * (r⁻¹ * r ^ N) := by
    rw [← pow_mul, ← pow_add, show (N - 1) * 2 + (N + 1) = 2 * N + (N - 1) by omega, pow_add]
    have hN_split : r ^ N = r * r ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    rw [hN_split]; field_simp [hr_ne]
  constructor
  · rw [le_div_iff₀ hden_pos]
    calc r⁻¹ * r ^ N * (r ^ (2 * N) + r ^ (N - 1))
        ≤ r⁻¹ * r ^ N * (2 * r ^ (2 * N)) :=
          mul_le_mul_of_nonneg_left hden_hi
            (mul_nonneg (inv_nonneg.mpr hr0.le) (pow_nonneg hr0.le N))
      _ = 2 * ((r ^ (N - 1)) ^ 2 * r ^ (N + 1)) := by linarith [hexp_id]
      _ ≤ 2 * ((∑ j ∈ Finset.range N, r ^ j) ^ 2 * (r ^ (N + 1) + r ^ N + r + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsq_lo hnum_lo (pow_nonneg hr0.le _) (sq_nonneg _)) zero_le_two
      _ = 2 * (∑ j ∈ Finset.range N, r ^ j) ^ 2 * (r ^ (N + 1) + r ^ N + r + 1) := by ring
  · rw [div_le_iff₀ hden_pos]
    calc 2 * (∑ j ∈ Finset.range N, r ^ j) ^ 2 * (r ^ (N + 1) + r ^ N + r + 1)
        = 2 * ((∑ j ∈ Finset.range N, r ^ j) ^ 2 * (r ^ (N + 1) + r ^ N + r + 1)) := by ring
      _ ≤ 2 * (((N : ℝ) * r ^ (N - 1)) ^ 2 * (4 * r ^ (N + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsq_hi hnum_hi (by positivity) (sq_nonneg _)) zero_le_two
      _ = 8 * (N : ℝ) ^ 2 * ((r ^ (N - 1)) ^ 2 * r ^ (N + 1)) := by ring
      _ = 8 * (N : ℝ) ^ 2 * (r ^ (2 * N) * (r⁻¹ * r ^ N)) := by rw [hexp_id]
      _ ≤ 8 * (N : ℝ) ^ 2 * (r ^ (2 * N) * (1 * r ^ N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr1) (pow_nonneg hr0.le N))
            (pow_nonneg hr0.le _)) (by positivity)
      _ = 8 * (N : ℝ) ^ 2 * r ^ N * r ^ (2 * N) := by ring
      _ ≤ 8 * (N : ℝ) ^ 2 * r ^ N * (r ^ (2 * N) + r ^ (N - 1)) :=
          mul_le_mul_of_nonneg_left hden_lo (by positivity)

private lemma aw_scaledLogMean_dist_le_of_le_half {N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc0 : 0 < c) {θ : unitInterval} (hc_le : c ≤ (θ : ℝ)) (hθ_half : (θ : ℝ) ≤ 1 / 2) :
    |scaledLogMean N (awMean N) θ - awLimitPotential θ| ≤
      max ((N : ℝ)⁻¹ * Real.log ((1 - c) / c)) ((N : ℝ)⁻¹ * Real.log (8 * (N : ℝ) ^ 2)) := by
  have hθ0 : 0 < (θ : ℝ) := lt_of_lt_of_le hc0 hc_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  set R : ℝ := (1 - c) / c
  have hr1 : 1 ≤ r := (one_le_div hθ0).mpr (by linarith)
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr_le_R : r ≤ R := by dsimp only [r, R]; rw [div_le_div_iff₀ hθ0 hc0]; nlinarith
  have hR_pos : 0 < R := lt_of_lt_of_le hr0 hr_le_R
  obtain ⟨hlo, hhi⟩ := awMean_two_sided_bound hN hθ0 hθ_half
  have hlo' : R⁻¹ * r ^ N ≤ awMean N θ :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hr0 hr_le_R) (pow_nonneg hr0.le N)).trans hlo
  have hm_pos : 0 < awMean N θ := lt_of_lt_of_le (mul_pos (inv_pos.mpr hR_pos) (pow_pos hr0 N)) hlo'
  rw [scaledLogMean_apply, awLimitPotential_def, abs_of_nonneg (Real.log_nonneg hr1), abs_le]
  constructor
  · have hlog := Real.log_le_log (mul_pos (inv_pos.mpr hR_pos) (pow_pos hr0 N)) hlo'
    rw [Real.log_mul (inv_ne_zero hR_pos.ne') (pow_pos hr0 N).ne', Real.log_inv,
      Real.log_pow] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hN_pos.le)
    rw [show (N : ℝ)⁻¹ * (-Real.log R + (N : ℝ) * Real.log r) =
      Real.log r - (N : ℝ)⁻¹ * Real.log R by field_simp [hN_pos.ne']; ring] at hmul
    linarith [le_max_left ((N : ℝ)⁻¹ * Real.log R) ((N : ℝ)⁻¹ * Real.log (8 * (N : ℝ) ^ 2))]
  · have hlog := Real.log_le_log hm_pos hhi
    rw [Real.log_mul (by positivity) (pow_pos hr0 N).ne', Real.log_pow] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hN_pos.le)
    rw [show (N : ℝ)⁻¹ * (Real.log (8 * (N : ℝ) ^ 2) + (N : ℝ) * Real.log r) =
      Real.log r + (N : ℝ)⁻¹ * Real.log (8 * (N : ℝ) ^ 2) by field_simp [hN_pos.ne']; ring] at hmul
    linarith [le_max_right ((N : ℝ)⁻¹ * Real.log R) ((N : ℝ)⁻¹ * Real.log (8 * (N : ℝ) ^ 2))]

private lemma tendsto_inv_mul_log_eight_sq :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (8 * (N : ℝ) ^ 2)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1
  have hlogN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (N : ℝ)) atTop (𝓝 0) :=
    (h1.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ (inv_mul_eq_div _ _).symm
  have hlog8 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log 8) atTop (𝓝 0) := by
    simpa using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).mul_const (Real.log 8)
  have hlim := hlog8.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hlogN)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.log_mul (by positivity) (pow_ne_zero 2 hN_pos.ne'), Real.log_pow]; ring

/-- **Appendix Lemma 3 (`\label{Lemma:AW_converges_uniformly}`)**: for every `0 < a` and `b < 1`,
the rescaled logarithmic mean switching time `N⁻¹ log m_N(θ)` of the alternating-wells SSERW
converges uniformly on `Set.Icc a b` to `awLimitPotential` (generalizing Lemma 3 from
`0 < a < 1 / 2 < b < 1`). -/
theorem tendstoUniformlyOn_aw_scaledLogMean {a b : unitInterval}
    (ha0 : 0 < (a : ℝ)) (hb1 : (b : ℝ) < 1) :
    TendstoUniformlyOn (fun N ↦ scaledLogMean N (awMean N)) awLimitPotential atTop
      (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let c : ℝ := min (a : ℝ) (1 - (b : ℝ))
  have hc0 : 0 < c := lt_min ha0 (sub_pos.mpr hb1)
  have hlim_const : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log ((1 - c) / c)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).mul_const
      (Real.log ((1 - c) / c))
  have hev := (tendsto_order.mp (by
    simpa using hlim_const.max tendsto_inv_mul_log_eight_sq :
      Tendsto (fun N : ℕ ↦
        max ((N : ℝ)⁻¹ * Real.log ((1 - c) / c)) ((N : ℝ)⁻¹ * Real.log (8 * (N : ℝ) ^ 2)))
        atTop (𝓝 0))).2 ε hε
  filter_upwards [eventually_ge_atTop 1, hev] with N hN hlt θ hθ
  have hθ0 : 0 < (θ : ℝ) := lt_of_lt_of_le ha0 hθ.1
  have hθ1 : (θ : ℝ) < 1 := lt_of_le_of_lt hθ.2 hb1
  rw [Real.dist_eq, abs_sub_comm]
  rcases le_total (θ : ℝ) (1 / 2) with hle | hge
  · exact (aw_scaledLogMean_dist_le_of_le_half
      hN hc0 ((min_le_left _ _).trans hθ.1) hle).trans_lt hlt
  · have hq_half : ((unitInterval.symm θ : unitInterval) : ℝ) ≤ 1 / 2 := by
      rw [unitInterval.coe_symm_eq]; linarith
    have hc_le_q : c ≤ ((unitInterval.symm θ : unitInterval) : ℝ) := by
      rw [unitInterval.coe_symm_eq]
      exact (min_le_right _ _).trans (sub_le_sub_left (show (θ : ℝ) ≤ (b : ℝ) from hθ.2) 1)
    have hsymm_eq : scaledLogMean N (awMean N) θ - awLimitPotential θ =
        scaledLogMean N (awMean N) (unitInterval.symm θ) -
          awLimitPotential (unitInterval.symm θ) := by
      rw [scaledLogMean_apply, scaledLogMean_apply, awMean_symm N hθ0 hθ1,
        awLimitPotential_symm hθ0 hθ1]
    rw [hsymm_eq]
    exact (aw_scaledLogMean_dist_le_of_le_half hN hc0 hc_le_q hq_half).trans_lt hlt

/-- Pointwise convergence of `N⁻¹ log m_N(θ)` to `awLimitPotential θ` for every `θ ∈ (0, 1)`. -/
theorem tendsto_aw_scaledLogMean {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) :
    Tendsto (fun N : ℕ ↦ scaledLogMean N (awMean N) θ) atTop (𝓝 (awLimitPotential θ)) := by
  exact (tendstoUniformlyOn_aw_scaledLogMean hθ0 hθ1).tendsto_at ⟨le_rfl, le_rfl⟩

end AlternatingWellsLimit

end Papers.arxiv_2010_13279

end
