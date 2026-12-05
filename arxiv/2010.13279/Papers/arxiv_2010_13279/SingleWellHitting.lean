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

public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import Papers.arxiv_2010_13279.Defs
public import Papers.arxiv_2010_13279.FlatPotentialHitting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Hitting-Time Analysis and Uniform Exponential Scaling for Single-Well SSERWs

This module formalizes the exact hitting-time / exit-place formulas and the uniform exponential
growth-rate convergence for the single-well self-switching environment random walk (SSERW) of
Gallo, Iacobelli, Ost, and Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena*
(`arXiv:2010.13279`, SPA 2022) under standard Lean axioms:

1. **Single-Well Hitting Times and Exit Probabilities (Section 3.4, `\label{Prop:exp_of_tau_SW}`)**:
   - Finiteness `singleWell_meanSetHittingTime_ne_top` for all `θ ∈ (0, 1]`.
   - Polynomial sum, exponential (`singleWell_meanSwitchingTime_eq`), and power forms of the
     expected switching time from `0`.
   - Reflection symmetry, radial monotonicity, origin maximality
     (`singleWell_toReal_meanSetHittingTime_le_origin`, `\label{eq:maxsw}`), the linear drift bound
     for `θ > 1 / 2`, and the exact exit probabilities `singleWell_hitBeforeProb_right` and
     `singleWell_hitBeforeProb_left`.
2. **Limiting Growth Rate and Uniform Convergence (Section 3.4 & Appendix B,
   `\label{def:limit_potential_SW}`, `\label{Lemma:SW_converges_uniformly}`)**:
   - Definition, continuity, and antitonicity of `singleWellLimitPotential` and `scaledLogMean`,
     and uniform convergence on `[a, 1]` for every `a ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2010_13279.singleWell_meanSetHittingTime_ne_top`
* `Papers.arxiv_2010_13279.singleWell_meanSwitchingTime_eq_sum`
* `Papers.arxiv_2010_13279.singleWell_meanSwitchingTime_eq_pow`
* `Papers.arxiv_2010_13279.singleWell_meanSwitchingTime_eq`
* `Papers.arxiv_2010_13279.singleWell_toReal_meanSetHittingTime_neg`
* `Papers.arxiv_2010_13279.singleWell_toReal_meanSetHittingTime_anti_nonneg`
* `Papers.arxiv_2010_13279.singleWell_toReal_meanSetHittingTime_le_origin`
* `Papers.arxiv_2010_13279.singleWell_meanSwitchingTime_le_of_gt_half`
* `Papers.arxiv_2010_13279.singleWell_hitBeforeProb_right`
* `Papers.arxiv_2010_13279.singleWell_hitBeforeProb_left`
* `Papers.arxiv_2010_13279.singleWellLimitPotential`
* `Papers.arxiv_2010_13279.continuousOn_singleWellLimitPotential`
* `Papers.arxiv_2010_13279.antitoneOn_singleWellLimitPotential`
* `Papers.arxiv_2010_13279.continuousOn_singleWell_meanSwitchingTime`
* `Papers.arxiv_2010_13279.antitoneOn_singleWell_meanSwitchingTime`
* `Papers.arxiv_2010_13279.continuousOn_singleWell_scaledLogMean`
* `Papers.arxiv_2010_13279.antitoneOn_singleWell_scaledLogMean`
* `Papers.arxiv_2010_13279.tendsto_singleWell_scaledLogMean`
* `Papers.arxiv_2010_13279.tendstoUniformlyOn_singleWell_scaledLogMean`

## Source correspondence

* Section 3.4 (`\label{Prop:exp_of_tau_SW}`, `\label{eq:maxsw}`,
  `\label{def:limit_potential_SW}`) and Appendix B (`\label{Lemma:SW_converges_uniformly}`)
  in `SSCM_Revised_version.tex` (`arXiv:2010.13279`):
  `singleWell_meanSetHittingTime_ne_top`, `singleWell_meanSwitchingTime_eq`,
  `singleWell_toReal_meanSetHittingTime_le_origin`, `singleWell_hitBeforeProb_right`,
  `singleWellLimitPotential`, and `tendstoUniformlyOn_singleWell_scaledLogMean`.
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 3.4: Single-Well Hitting Time and Exit Probabilities -/

section SingleWellHitting

private noncomputable def singleWellRadialTable (N : ℕ) (θ : unitInterval) (k : ℕ) : ℝ :=
  ((N - k : ℕ) : ℝ) + 2 * ∑ i ∈ Finset.Ico (max 1 k) N,
    ∑ j ∈ Finset.Icc 1 i, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j

private lemma singleWellRadialTable_top {N : ℕ} (θ : unitInterval) :
    singleWellRadialTable N θ N = 0 := by
  simp [singleWellRadialTable]

private lemma singleWellRadialTable_nonneg {N : ℕ} (θ : unitInterval) (k : ℕ) :
    0 ≤ singleWellRadialTable N θ k := by
  dsimp only [singleWellRadialTable]
  have h1 : (0 : ℝ) ≤ ((N - k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ i ∈ Finset.Ico (max 1 k) N,
      ∑ j ∈ Finset.Icc 1 i, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
      pow_nonneg (div_nonneg (sub_nonneg.mpr θ.2.2) θ.2.1) j
  linarith

private lemma singleWellRadialTable_sub_succ {N : ℕ} (θ : unitInterval) {k : ℕ} (hk : k < N) :
    singleWellRadialTable N θ k - singleWellRadialTable N θ (k + 1) =
      if k = 0 then 1
      else 1 + 2 * ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j := by
  dsimp only [singleWellRadialTable]
  have hsub : ((N - k : ℕ) : ℝ) - ((N - (k + 1) : ℕ) : ℝ) = 1 := by
    rw [show N - k = (N - (k + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
  split_ifs with hk0
  · subst hk0; simp at hsub ⊢; linarith
  · have hm1 : max 1 k = k := Nat.max_eq_right (by omega)
    have hm2 : max 1 (k + 1) = k + 1 := Nat.max_eq_right (by omega)
    rw [hm1, hm2, Finset.sum_eq_sum_Ico_succ_bot hk]
    linarith

private lemma singleWellRadialTable_step {N : ℕ} {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    singleWellRadialTable N θ k =
      1 + (θ : ℝ) * singleWellRadialTable N θ (k + 1) +
        (1 - (θ : ℝ)) * singleWellRadialTable N θ (k - 1) := by
  have h1 := singleWellRadialTable_sub_succ θ hkN
  have h2 := singleWellRadialTable_sub_succ θ (by omega : k - 1 < N)
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at h1
  rw [show k - 1 + 1 = k by omega] at h2
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  have hr : (θ : ℝ) * r = 1 - (θ : ℝ) := by dsimp only [r]; field_simp [hθ0.ne']
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    simp only [Nat.sub_self, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton, pow_one] at h1 h2 ⊢
    have h1' : (θ : ℝ) * (singleWellRadialTable N θ 1 - singleWellRadialTable N θ (1 + 1)) =
        (θ : ℝ) + 2 * ((θ : ℝ) * r) := by rw [h1]; ring
    have h2' : (1 - (θ : ℝ)) * (singleWellRadialTable N θ 0 - singleWellRadialTable N θ 1) =
        1 - (θ : ℝ) := by rw [h2, mul_one]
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
    have hlin : (θ : ℝ) * (singleWellRadialTable N θ k - singleWellRadialTable N θ (k + 1)) -
        (1 - (θ : ℝ)) * (singleWellRadialTable N θ (k - 1) - singleWellRadialTable N θ k) = 1 := by
      rw [h1, h2]
      have := congrArg ((θ : ℝ) * ·) hsum_diff
      linarith [hpowk, hgeom']
    linarith

private lemma integral_env_singleWell {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    (f : sserwBox N → ℝ) (x : sserwBox N) :
    ∫ y, f y ∂(envKernel (singleWellKernel hN) θ x) =
      (singleWellRightProb (x : ℤ) θ : ℝ) * f (sserwStepRight hN x) +
        (1 - (singleWellRightProb (x : ℤ) θ : ℝ)) * f (sserwStepLeft hN x) := by
  rw [envKernel_apply, singleWellKernel_apply, integral_bernoulliMeasure]
  simp [smul_eq_mul]

private lemma singleWell_poisson_step {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval} (hθ0 : 0 < (θ : ℝ))
    {y : sserwBox N} (hy : y ∉ sserwBoundary N) :
    singleWellRadialTable N θ (y : ℤ).natAbs =
      1 + ∫ z, singleWellRadialTable N θ (z : ℤ).natAbs
        ∂(envKernel (singleWellKernel hN) θ y) := by
  obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
  rw [integral_env_singleWell, coe_sserwStepRight_of_lt hN hhi, coe_sserwStepLeft_of_gt hN hlo]
  rcases lt_trichotomy (y : ℤ) 0 with hy_neg | hy_zero | hy_pos
  · rw [singleWellRightProb_of_le_zero hy_neg.le, unitInterval.coe_symm_eq,
      show ((y : ℤ) + 1).natAbs = (y : ℤ).natAbs - 1 by omega,
      show ((y : ℤ) - 1).natAbs = (y : ℤ).natAbs + 1 by omega]
    have hst := singleWellRadialTable_step hθ0 (by omega : 1 ≤ (y : ℤ).natAbs)
      (by omega : (y : ℤ).natAbs < N)
    linarith
  · rw [hy_zero, singleWellRightProb_of_le_zero le_rfl, unitInterval.coe_symm_eq]
    have hdiff := singleWellRadialTable_sub_succ θ hN
    simp only [Int.natAbs_zero, zero_add, zero_sub, Int.natAbs_neg, Int.natAbs_one,
      ↓reduceIte] at hdiff ⊢
    linarith
  · rw [singleWellRightProb_of_one_le (by omega : 1 ≤ (y : ℤ)),
      show ((y : ℤ) + 1).natAbs = (y : ℤ).natAbs + 1 by omega,
      show ((y : ℤ) - 1).natAbs = (y : ℤ).natAbs - 1 by omega]
    have hst := singleWellRadialTable_step hθ0 (by omega : 1 ≤ (y : ℤ).natAbs)
      (by omega : (y : ℤ).natAbs < N)
    linarith

/-- For every `1 ≤ N`, `θ : unitInterval` with `0 < (θ : ℝ)`, and `x : sserwBox N`, the expected
hitting time of `sserwBoundary N = {-N, N}` under the single-well walk is finite (`≠ ⊤`). -/
theorem singleWell_meanSetHittingTime_ne_top {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (x : sserwBox N) :
    (envKernel (singleWellKernel hN) θ).meanSetHittingTime (sserwBoundary N) x ≠ ⊤ :=
  meanSetHittingTime_ne_top_of_superharmonic _
    (u := fun y ↦ singleWellRadialTable N θ (y : ℤ).natAbs)
    (fun _ ↦ singleWellRadialTable_nonneg θ _)
    (fun _ hy ↦ (singleWell_poisson_step hN hθ0 hy).ge) x

private lemma singleWell_toReal_meanSetHittingTime_eq_table {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (x : sserwBox N) :
    ((envKernel (singleWellKernel hN) θ).meanSetHittingTime (sserwBoundary N) x).toReal =
      singleWellRadialTable N θ (x : ℤ).natAbs := by
  symm
  refine eq_toReal_meanSetHittingTime_box _ (singleWell_meanSetHittingTime_ne_top hN hθ0) ?_
    (fun y hy ↦ singleWell_poisson_step hN hθ0 hy) x
  intro y hy
  rcases mem_sserwBoundary_iff.mp hy with hbot | htop
  · rw [hbot, Int.natAbs_neg, Int.natAbs_natCast, singleWellRadialTable_top]
  · rw [htop, Int.natAbs_natCast, singleWellRadialTable_top]

/-- Polynomial sum representation of the single-well mean switching time for all `θ ∈ (0, 1]`:
`m_N(θ) = N + 2 * ∑_{k=1}^{N-1} ∑_{j=1}^k ((1 - θ) / θ) ^ j`. -/
theorem singleWell_meanSwitchingTime_eq_sum {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) :
    meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ =
      (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N,
        ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j := by
  rw [meanSwitchingTime_apply, singleWell_toReal_meanSetHittingTime_eq_table hN hθ0]
  dsimp only [singleWellRadialTable]
  rw [coe_sserwOrigin, Int.natAbs_zero, Nat.sub_zero, max_eq_left zero_le_one]

private lemma two_mul_sum_Ico_one (N : ℕ) (hN : 1 ≤ N) :
    2 * ∑ k ∈ Finset.Ico 1 N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Power form of the single-well mean switching time for all `N ≥ 1` and `θ ∈ (0, 1]`. -/
theorem singleWell_meanSwitchingTime_eq_pow {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) :
    meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ =
      if (θ : ℝ) = 1 / 2 then (N : ℝ) ^ 2
      else 2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2 *
          ((1 - (θ : ℝ)) / (θ : ℝ)) ^ N -
        (1 / (1 - 2 * (θ : ℝ))) *
          ((N : ℝ) + 2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ))) := by
  rw [singleWell_meanSwitchingTime_eq_sum hN hθ0]
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  split_ifs with hθ
  · have hr : r = 1 := by dsimp only [r]; rw [hθ]; norm_num
    simp only [hr, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
    linarith [two_mul_sum_Ico_one N hN,
      show (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) = (N : ℝ) ^ 2 by ring]
  · have hr1 : r ≠ 1 := fun h1 ↦ hθ (by
      have := (div_eq_one_iff_eq hθ0.ne').mp h1; linarith)
    have hden : 1 - 2 * (θ : ℝ) ≠ 0 := by intro h; apply hθ; linarith
    have hinner : ∀ k ∈ Finset.Ico 1 N,
        ∑ j ∈ Finset.Icc 1 k, r ^ j = (r ^ (k + 1) - r) / (r - 1) := by
      intro k hk
      have hIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ k + 1), Finset.sum_range_one,
        pow_zero, geom_sum_eq hr1]
      field_simp [sub_ne_zero.mpr hr1]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_div]
    have houter : ∑ k ∈ Finset.Ico 1 N, (r ^ (k + 1) - r) =
        (r ^ (N + 1) - r ^ 2) / (r - 1) - ((N - 1 : ℕ) : ℝ) * r := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hshift : ∑ k ∈ Finset.Ico 1 N, r ^ (k + 1) = ∑ j ∈ Finset.Ico 2 (N + 1), r ^ j := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro _ _ _ _ h; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 1,
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift, Finset.sum_Ico_eq_sub _ (by omega : 2 ≤ N + 1), geom_sum_eq hr1,
        Finset.sum_range_succ, Finset.sum_range_one]
      field_simp [sub_ne_zero.mpr hr1]; ring
    rw [houter, Nat.cast_sub hN, Nat.cast_one]
    have hr_sub : r - 1 = (1 - 2 * (θ : ℝ)) / (θ : ℝ) := by
      dsimp only [r]; field_simp [hθ0.ne']; ring
    have hrN1 : r ^ (N + 1) - r ^ 2 =
        ((1 - (θ : ℝ)) / (θ : ℝ)) * (r ^ N - (1 - (θ : ℝ)) / (θ : ℝ)) := by
      dsimp only [r]; rw [pow_succ', pow_two]; ring
    rw [hrN1, hr_sub]
    dsimp only [r]
    field_simp [hθ0.ne', hden]
    ring

/-- **Proposition 3 (`\label{Prop:exp_of_tau_SW}`, Section 3.4)**: closed-form expected hitting
time of `{-N, N}` from `0` for the single-well SSERW for every `N ≥ 1` and `θ ∈ (0, 1]`. -/
theorem singleWell_meanSwitchingTime_eq {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) :
    meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ =
      if (θ : ℝ) = 1 / 2 then (N : ℝ) ^ 2
      else 2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2 *
          Real.exp ((N : ℝ) * Real.log ((1 - (θ : ℝ)) / (θ : ℝ))) -
        (1 / (1 - 2 * (θ : ℝ))) *
          ((N : ℝ) + 2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ))) := by
  rw [singleWell_meanSwitchingTime_eq_pow hN hθ0]
  split_ifs with hθ
  · rfl
  · by_cases hθ1 : (θ : ℝ) = 1
    · simp [hθ1]
    · have hpos : 0 < (1 - (θ : ℝ)) / (θ : ℝ) :=
        div_pos (sub_pos.mpr (lt_of_le_of_ne θ.2.2 hθ1)) hθ0
      have hexp : Real.exp ((N : ℝ) * Real.log ((1 - (θ : ℝ)) / (θ : ℝ))) =
          ((1 - (θ : ℝ)) / (θ : ℝ)) ^ N := by
        rw [mul_comm, ← Real.rpow_def_of_pos hpos, Real.rpow_natCast]
      rw [hexp]

/-- Reflection symmetry of the expected hitting time of `sserwBoundary N` for the single-well
walk: starting from `-x` gives the same expected hitting time as starting from `x`. -/
theorem singleWell_toReal_meanSetHittingTime_neg {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (x : sserwBox N) :
    ((envKernel (singleWellKernel hN) θ).meanSetHittingTime (sserwBoundary N)
        ⟨-(x : ℤ), ⟨by have := x.2.2; omega, by have := x.2.1; omega⟩⟩).toReal =
      ((envKernel (singleWellKernel hN) θ).meanSetHittingTime (sserwBoundary N) x).toReal := by
  rw [singleWell_toReal_meanSetHittingTime_eq_table hN hθ0,
    singleWell_toReal_meanSetHittingTime_eq_table hN hθ0, Int.natAbs_neg]

/-- Radial antitonicity of the single-well expected hitting time: moving farther from `0` toward
`sserwBoundary N` cannot increase the expected hitting time. -/
theorem singleWell_toReal_meanSetHittingTime_anti_nonneg {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) {x y : sserwBox N} (hx : 0 ≤ (x : ℤ)) (hxy : (x : ℤ) ≤ (y : ℤ)) :
    ((envKernel (singleWellKernel hN) θ).meanSetHittingTime (sserwBoundary N) y).toReal ≤
      ((envKernel (singleWellKernel hN) θ).meanSetHittingTime (sserwBoundary N) x).toReal := by
  rw [singleWell_toReal_meanSetHittingTime_eq_table hN hθ0,
    singleWell_toReal_meanSetHittingTime_eq_table hN hθ0]
  have hle : (x : ℤ).natAbs ≤ (y : ℤ).natAbs := by omega
  have hyN : (y : ℤ).natAbs ≤ N := by have := y.2.2; omega
  suffices h : ∀ d : ℕ, (x : ℤ).natAbs + d ≤ N →
      singleWellRadialTable N θ ((x : ℤ).natAbs + d) ≤
        singleWellRadialTable N θ (x : ℤ).natAbs by
    simpa [Nat.add_sub_of_le hle] using h ((y : ℤ).natAbs - (x : ℤ).natAbs) (by omega)
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := singleWellRadialTable_sub_succ θ (by omega : (x : ℤ).natAbs + d < N)
    have hpos : 0 ≤ singleWellRadialTable N θ ((x : ℤ).natAbs + d) -
        singleWellRadialTable N θ ((x : ℤ).natAbs + d + 1) := by
      rw [hstep]
      split_ifs
      · exact zero_le_one
      · exact add_nonneg zero_le_one (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦
          pow_nonneg (div_nonneg (sub_nonneg.mpr θ.2.2) θ.2.1) j))
    rw [← Nat.add_assoc]
    linarith [ih (by omega)]

/-- **Origin maximality (`\label{eq:maxsw}`, Section 3.4 / Appendix A)**: for every `1 ≤ N`,
`θ ∈ (0, 1]`, and `x : sserwBox N`, the expected hitting time of `sserwBoundary N` from `x` is at
most the expected switching time from the origin `0`. -/
theorem singleWell_toReal_meanSetHittingTime_le_origin {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (x : sserwBox N) :
    ((envKernel (singleWellKernel hN) θ).meanSetHittingTime (sserwBoundary N) x).toReal ≤
      meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ := by
  rw [meanSwitchingTime_apply]
  by_cases hx : 0 ≤ (x : ℤ)
  · exact singleWell_toReal_meanSetHittingTime_anti_nonneg hN hθ0 (by simp) (by simpa using hx)
  · let y : sserwBox N := ⟨-(x : ℤ), ⟨by have := x.2.2; omega, by have := x.2.1; omega⟩⟩
    have hy0 : 0 ≤ (y : ℤ) := by dsimp only [y]; omega
    rw [← singleWell_toReal_meanSetHittingTime_neg hN hθ0 x]
    exact singleWell_toReal_meanSetHittingTime_anti_nonneg hN hθ0 (by simp)
      (by rw [coe_sserwOrigin]; exact hy0)

/-- Linear drift upper bound for `θ > 1 / 2`: `m_N(θ) ≤ N / (2 * θ - 1)`. -/
theorem singleWell_meanSwitchingTime_le_of_gt_half {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ : 1 / 2 < (θ : ℝ)) :
    meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ ≤
      (N : ℝ) / (2 * (θ : ℝ) - 1) := by
  have hθ0 : 0 < (θ : ℝ) := by linarith
  have hne : (θ : ℝ) ≠ 1 / 2 := ne_of_gt hθ
  rw [singleWell_meanSwitchingTime_eq_pow hN hθ0, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  have hr_le : ((1 - (θ : ℝ)) / (θ : ℝ)) ^ N ≤ 1 :=
    pow_le_one₀ (div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le) ((div_le_one hθ0).mpr (by linarith))
  have hcoef : 0 ≤ 2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2 :=
    div_nonneg (by nlinarith [sub_nonneg.mpr θ.2.2]) (sq_nonneg _)
  have hrew : 2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2 *
        ((1 - (θ : ℝ)) / (θ : ℝ)) ^ N -
      (1 / (1 - 2 * (θ : ℝ))) *
        ((N : ℝ) + 2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ))) =
      (N : ℝ) / (2 * (θ : ℝ) - 1) +
        (2 * (θ : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2) *
          (((1 - (θ : ℝ)) / (θ : ℝ)) ^ N - 1) := by
    field_simp [(show 1 - 2 * (θ : ℝ) ≠ 0 by linarith), (show 2 * (θ : ℝ) - 1 ≠ 0 by linarith)]
    ring
  rw [hrew]
  nlinarith

/-- **Remark 5 (after Proposition 3, Section 3.4, line 856)**: for every `1 ≤ N` and `θ ∈ (0, 1]`,
the single-well walk started at `0` hits `N` before `-N` with probability `1 - θ`. -/
theorem singleWell_hitBeforeProb_right {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) :
    (envKernel (singleWellKernel hN) θ).hitBeforeProb
        {⟨(N : ℤ), ⟨by omega, by omega⟩⟩} {⟨-(N : ℤ), ⟨by omega, by omega⟩⟩}
        (sserwOrigin N) =
      1 - (θ : ℝ) := by
  let B : Set (sserwBox N) := {⟨(N : ℤ), ⟨by omega, by omega⟩⟩}
  let C : Set (sserwBox N) := {⟨-(N : ℤ), ⟨by omega, by omega⟩⟩}
  have hBC : Disjoint B C := Set.disjoint_singleton.mpr fun h ↦ by
    have := congrArg Subtype.val h; dsimp at this; omega
  have hBC_eq : B ∪ C = sserwBoundary N := by
    ext y; simp only [B, C, Set.mem_union, Set.mem_singleton_iff, mem_sserwBoundary_iff,
      Subtype.ext_iff]; tauto
  have hmean : ∀ y : sserwBox N,
      (envKernel (singleWellKernel hN) θ).meanSetHittingTime (B ∪ C) y ≠ ⊤ := by
    rw [hBC_eq]; exact singleWell_meanSetHittingTime_ne_top hN hθ0
  set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
  let h : ℕ → ℝ := fun k ↦ if (θ : ℝ) = 1 / 2 then (k : ℝ) / (N : ℝ)
    else (r ^ k - 1) / (r ^ N - 1)
  have hh0 : h 0 = 0 := by simp [h]
  have hhN : h N = 1 := by
    dsimp only [h]
    split_ifs with hθ
    · exact div_self (by positivity)
    · have hr1 : r ≠ 1 := fun h1 ↦ hθ (by
        have := (div_eq_one_iff_eq hθ0.ne').mp h1; linarith)
      have hrN : r ^ N - 1 ≠ 0 := fun h0 ↦ hr1
        ((pow_left_inj₀ (div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le) zero_le_one
          (by omega : N ≠ 0)).mp (by simpa only [one_pow] using sub_eq_zero.mp h0))
      exact div_self hrN
  have hharm_h : ∀ k : ℕ, 1 ≤ k → k < N →
      (θ : ℝ) * h (k + 1) + (1 - (θ : ℝ)) * h (k - 1) = h k := by
    intro k hk1 hkN
    dsimp only [h]
    split_ifs with hθ
    · rw [Nat.cast_add_one k, Nat.cast_sub hk1, Nat.cast_one, hθ]
      field_simp [(show (N : ℝ) ≠ 0 by positivity)]; ring
    · have hr1 : r ≠ 1 := fun h1 ↦ hθ (by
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
  let u : sserwBox N → ℝ := fun y ↦
    if 0 ≤ (y : ℤ) then (1 - (θ : ℝ)) + (θ : ℝ) * h (y : ℤ).natAbs
    else (1 - (θ : ℝ)) * (1 - h (y : ℤ).natAbs)
  have hu : u (sserwOrigin N) =
      (envKernel (singleWellKernel hN) θ).hitBeforeProb B C (sserwOrigin N) := by
    refine eq_hitBeforeProb_box _ hBC hmean ?_ ?_ ?_ (sserwOrigin N)
    · intro y hy; rw [Set.mem_singleton_iff.mp hy]
      simp only [u, Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, hhN]; ring
    · intro y hy; rw [Set.mem_singleton_iff.mp hy]
      simp only [u, Int.natAbs_neg, Int.natAbs_natCast, hhN]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      ring
    · intro y hy
      rw [hBC_eq] at hy
      obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
      rw [integral_env_singleWell]
      dsimp only [u]
      rw [coe_sserwStepRight_of_lt hN hhi, coe_sserwStepLeft_of_gt hN hlo]
      rcases lt_trichotomy (y : ℤ) 0 with hy_neg | hy_zero | hy_pos
      · rw [singleWellRightProb_of_le_zero hy_neg.le, unitInterval.coe_symm_eq]
        have hy_not : ¬ (0 ≤ (y : ℤ)) := by omega
        have hl_not : ¬ (0 ≤ (y : ℤ) - 1) := by omega
        have hkl : ((y : ℤ) - 1).natAbs = (y : ℤ).natAbs + 1 := by omega
        have hkr : ((y : ℤ) + 1).natAbs = (y : ℤ).natAbs - 1 := by omega
        have hr_branch : (if 0 ≤ (y : ℤ) + 1 then (1 - (θ : ℝ)) + (θ : ℝ) * h ((y : ℤ) + 1).natAbs
            else (1 - (θ : ℝ)) * (1 - h ((y : ℤ) + 1).natAbs)) =
            (1 - (θ : ℝ)) * (1 - h ((y : ℤ).natAbs - 1)) := by
          split_ifs with h0
          · have hy1 : (y : ℤ) + 1 = 0 := by omega
            have hy_abs : (y : ℤ).natAbs - 1 = 0 := by omega
            simp [hy1, hy_abs, hh0]
          · rw [hkr]
        simp only [hy_not, hl_not, ↓reduceIte, hkl, sub_sub_cancel]
        rw [hr_branch]
        linear_combination (1 - (θ : ℝ)) * hharm_h (y : ℤ).natAbs (by omega) (by omega)
      · rw [hy_zero, singleWellRightProb_of_le_zero le_rfl, unitInterval.coe_symm_eq]
        simp only [zero_add, zero_sub, le_refl, ↓reduceIte, Int.natAbs_zero, hh0, mul_zero,
          add_zero, zero_le_one, Int.natAbs_one, not_le.mpr (by omega : (-1 : ℤ) < 0),
          Int.natAbs_neg]
        ring
      · rw [singleWellRightProb_of_one_le (by omega : 1 ≤ (y : ℤ))]
        simp only [show 0 ≤ (y : ℤ) by omega, show 0 ≤ (y : ℤ) + 1 by omega,
          show 0 ≤ (y : ℤ) - 1 by omega, ↓reduceIte,
          show ((y : ℤ) + 1).natAbs = (y : ℤ).natAbs + 1 by omega,
          show ((y : ℤ) - 1).natAbs = (y : ℤ).natAbs - 1 by omega]
        linear_combination -(θ : ℝ) * hharm_h (y : ℤ).natAbs (by omega) (by omega)
  rw [← hu]
  simp [u, hh0]

/-- Complementary exit probability from `0` for the single-well walk (`0 < θ`): hitting `-N`
before `N` has probability `θ`. -/
theorem singleWell_hitBeforeProb_left {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) :
    (envKernel (singleWellKernel hN) θ).hitBeforeProb
        {⟨-(N : ℤ), ⟨by omega, by omega⟩⟩} {⟨(N : ℤ), ⟨by omega, by omega⟩⟩}
        (sserwOrigin N) =
      (θ : ℝ) := by
  let B : Set (sserwBox N) := {⟨(N : ℤ), ⟨by omega, by omega⟩⟩}
  let C : Set (sserwBox N) := {⟨-(N : ℤ), ⟨by omega, by omega⟩⟩}
  have hBC : Disjoint B C := Set.disjoint_singleton.mpr fun h ↦ by
    have := congrArg Subtype.val h; dsimp at this; omega
  have hBC_eq : B ∪ C = sserwBoundary N := by
    ext y; simp only [B, C, Set.mem_union, Set.mem_singleton_iff, mem_sserwBoundary_iff,
      Subtype.ext_iff]; tauto
  have hsum := (envKernel (singleWellKernel hN) θ).hitBeforeProb_add_symm_eq_one
    MeasurableSet.of_discrete MeasurableSet.of_discrete hBC
    ((envKernel (singleWellKernel hN) θ).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
      MeasurableSet.of_discrete
      (by rw [hBC_eq]; exact singleWell_meanSetHittingTime_ne_top hN hθ0 (sserwOrigin N)))
  have hright := singleWell_hitBeforeProb_right hN hθ0
  linarith

end SingleWellHitting

/-! ### Section 3.4 & Appendix B: Limiting Growth Rate and Uniform Convergence -/

section SingleWellLimit

/-- Limiting exponential growth rate `h(θ)` (`\label{def:limit_potential_SW}`, Section 3.4) of the
single-well SSERW expected switching time: `log ((1 - θ) / θ)` for `θ < 1 / 2` and `0` for
`θ ≥ 1 / 2`. -/
noncomputable def singleWellLimitPotential (θ : unitInterval) : ℝ :=
  if (θ : ℝ) < 1 / 2 then Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) else 0

theorem singleWellLimitPotential_def (θ : unitInterval) :
    singleWellLimitPotential θ =
      if (θ : ℝ) < 1 / 2 then Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) else 0 := by rfl

@[grind =]
theorem singleWellLimitPotential_of_lt {θ : unitInterval} (hθ : (θ : ℝ) < 1 / 2) :
    singleWellLimitPotential θ = Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le hθ (not_lt.mp h)) (lt_irrefl _)

@[grind =]
theorem singleWellLimitPotential_of_ge {θ : unitInterval} (hθ : 1 / 2 ≤ (θ : ℝ)) :
    singleWellLimitPotential θ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_lt_of_le h hθ) (lt_irrefl _)

private lemma singleWellLimitPotential_eq_max {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) :
    singleWellLimitPotential θ = max (Real.log ((1 - (θ : ℝ)) / (θ : ℝ))) 0 := by
  rw [singleWellLimitPotential_def]
  split_ifs with hlt
  · exact (max_eq_left (Real.log_nonneg ((one_lt_div hθ0).mpr (by linarith)).le)).symm
  · exact (max_eq_right (Real.log_nonpos (div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le)
      ((div_le_one hθ0).mpr (by linarith)))).symm

private lemma continuousOn_max_log_zero :
    ContinuousOn (fun x : ℝ ↦ max (Real.log x) 0) (Ici 0) := by
  intro x hx0
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ max (Real.log y) 0) =ᶠ[𝓝[Ici 0] x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hx),
        self_mem_nhdsWithin] with y hy1 hy0
      exact max_eq_right (Real.log_nonpos hy0 hy1.le)
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (max_eq_right (Real.log_nonpos hx0 hx.le))
  · exact (Real.continuousAt_log one_ne_zero).continuousWithinAt.max continuousWithinAt_const
  · exact (Real.continuousAt_log (zero_lt_one.trans hx).ne').continuousWithinAt.max
      continuousWithinAt_const

/-- `singleWellLimitPotential` is continuous on `{θ : unitInterval | 0 < (θ : ℝ)}`. -/
theorem continuousOn_singleWellLimitPotential :
    ContinuousOn singleWellLimitPotential {θ : unitInterval | 0 < (θ : ℝ)} := by
  have hratio : ContinuousOn (fun θ : unitInterval ↦ (1 - (θ : ℝ)) / (θ : ℝ))
      {θ : unitInterval | 0 < (θ : ℝ)} :=
    (continuous_const.sub continuous_subtype_val).continuousOn.div
      continuous_subtype_val.continuousOn fun _ hθ ↦ ne_of_gt hθ
  have hmaps : MapsTo (fun θ : unitInterval ↦ (1 - (θ : ℝ)) / (θ : ℝ))
      {θ : unitInterval | 0 < (θ : ℝ)} (Ici 0) := fun θ hθ ↦
    div_nonneg (sub_nonneg.mpr θ.2.2) (le_of_lt hθ)
  exact (continuousOn_max_log_zero.comp hratio hmaps).congr fun _ hθ ↦
    singleWellLimitPotential_eq_max hθ

/-- `singleWellLimitPotential` is antitone on `{θ : unitInterval | 0 < (θ : ℝ)}`. -/
theorem antitoneOn_singleWellLimitPotential :
    AntitoneOn singleWellLimitPotential {θ : unitInterval | 0 < (θ : ℝ)} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [singleWellLimitPotential_eq_max hθ₁, singleWellLimitPotential_eq_max hθ₂]
  have hdiv : (1 - (θ₂ : ℝ)) / (θ₂ : ℝ) ≤ (1 - (θ₁ : ℝ)) / (θ₁ : ℝ) := by
    rw [div_le_div_iff₀ hθ₂ hθ₁]
    nlinarith [show (θ₁ : ℝ) ≤ (θ₂ : ℝ) from hle]
  have hnn : 0 ≤ (1 - (θ₂ : ℝ)) / (θ₂ : ℝ) := div_nonneg (sub_nonneg.mpr θ₂.2.2) hθ₂.le
  by_cases h2 : (1 - (θ₂ : ℝ)) / (θ₂ : ℝ) = 0
  · rw [h2, Real.log_zero, max_self]
    exact le_max_right _ _
  · exact max_le_max_right 0 (Real.log_le_log (lt_of_le_of_ne hnn (Ne.symm h2)) hdiv)

/-- For every `1 ≤ N`, `meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N)`
is continuous on `{θ : unitInterval | 0 < (θ : ℝ)}`. -/
theorem continuousOn_singleWell_meanSwitchingTime {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N))
      {θ : unitInterval | 0 < (θ : ℝ)} := by
  let S : Set unitInterval := {θ : unitInterval | 0 < (θ : ℝ)}
  have hratio : ContinuousOn (fun θ : unitInterval ↦ (1 - (θ : ℝ)) / (θ : ℝ)) S :=
    (continuous_const.sub continuous_subtype_val).continuousOn.div
      continuous_subtype_val.continuousOn fun _ hθ ↦ ne_of_gt hθ
  have hinner : ∀ k : ℕ, ContinuousOn (fun θ : unitInterval ↦
      ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j) S := by
    intro k
    induction Finset.Icc 1 k using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hratio.pow a).add ih
  have houter : ContinuousOn (fun θ : unitInterval ↦
      ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j) S := by
    induction Finset.Ico 1 N using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hinner a).add ih
  have hsum : ContinuousOn (fun θ : unitInterval ↦
      (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N,
        ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j) S :=
    continuousOn_const.add (continuousOn_const.mul houter)
  exact hsum.congr fun _ hθ ↦ singleWell_meanSwitchingTime_eq_sum hN hθ

/-- For every `1 ≤ N`, `meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N)`
is antitone on `{θ : unitInterval | 0 < (θ : ℝ)}`. -/
theorem antitoneOn_singleWell_meanSwitchingTime {N : ℕ} (hN : 1 ≤ N) :
    AntitoneOn (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N))
      {θ : unitInterval | 0 < (θ : ℝ)} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [singleWell_meanSwitchingTime_eq_sum hN hθ₁, singleWell_meanSwitchingTime_eq_sum hN hθ₂]
  have hdiv : (1 - (θ₂ : ℝ)) / (θ₂ : ℝ) ≤ (1 - (θ₁ : ℝ)) / (θ₁ : ℝ) := by
    rw [div_le_div_iff₀ hθ₂ hθ₁]
    nlinarith [show (θ₁ : ℝ) ≤ (θ₂ : ℝ) from hle]
  have hnn : 0 ≤ (1 - (θ₂ : ℝ)) / (θ₂ : ℝ) := div_nonneg (sub_nonneg.mpr θ₂.2.2) hθ₂.le
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hnn hdiv j) zero_le_two) _

private lemma singleWell_meanSwitchingTime_ge_nat {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) :
    (N : ℝ) ≤ meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ := by
  rw [singleWell_meanSwitchingTime_eq_sum hN hθ0]
  have hnn : 0 ≤ ∑ k ∈ Finset.Ico 1 N,
      ∑ j ∈ Finset.Icc 1 k, ((1 - (θ : ℝ)) / (θ : ℝ)) ^ j :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
      pow_nonneg (div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le) j
  linarith

/-- For every `1 ≤ N`, `scaledLogMean N (meanSwitchingTime (singleWellKernel hN) ...)` is
continuous on `{θ : unitInterval | 0 < (θ : ℝ)}`. -/
theorem continuousOn_singleWell_scaledLogMean {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn
      (scaledLogMean N (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N)))
      {θ : unitInterval | 0 < (θ : ℝ)} := by
  rw [scaledLogMean_def]
  have hm := continuousOn_singleWell_meanSwitchingTime hN
  have hpos : ∀ θ ∈ {θ : unitInterval | 0 < (θ : ℝ)},
      meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ ≠ 0 := by
    intro θ hθ
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith [singleWell_meanSwitchingTime_ge_nat hN hθ]
  exact continuousOn_const.mul (hm.log hpos)

/-- For every `1 ≤ N`, `scaledLogMean N (meanSwitchingTime (singleWellKernel hN) ...)` is
antitone on `{θ : unitInterval | 0 < (θ : ℝ)}`. -/
theorem antitoneOn_singleWell_scaledLogMean {N : ℕ} (hN : 1 ≤ N) :
    AntitoneOn
      (scaledLogMean N (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N)))
      {θ : unitInterval | 0 < (θ : ℝ)} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  simp only [scaledLogMean_apply]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hm2 : 0 < meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N) θ₂ := by
    linarith [singleWell_meanSwitchingTime_ge_nat hN hθ₂]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log hm2 (antitoneOn_singleWell_meanSwitchingTime hN hθ₁ hθ₂ hle))
    (inv_nonneg.mpr (Nat.cast_nonneg N))

private lemma tendsto_inv_mul_log_nat :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (N : ℝ)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h1
  exact (h1.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ (inv_mul_eq_div _ _).symm

/-- Pointwise convergence of `N⁻¹ log m_N(θ)` to `singleWellLimitPotential θ` for every
`θ ∈ (0, 1]`. -/
theorem tendsto_singleWell_scaledLogMean {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) :
    Tendsto
      (fun N : ℕ ↦ if hN : 1 ≤ N then
        scaledLogMean N
          (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N)) θ
        else 0)
      atTop (𝓝 (singleWellLimitPotential θ)) := by
  by_cases hθ : (θ : ℝ) < 1 / 2
  · rw [singleWellLimitPotential_of_lt hθ]
    set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
    have hr1 : 1 < r := (one_lt_div hθ0).mpr (by linarith)
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hc1 : Tendsto (fun _ : ℕ ↦ Real.log r) atTop (𝓝 (Real.log r)) := tendsto_const_nhds
    have hc3 : Tendsto (fun _ : ℕ ↦ (3 : ℝ)) atTop (𝓝 3) := tendsto_const_nhds
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (2 / r)) atTop (𝓝 0) := by
      simpa using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).mul_const
          (Real.log (2 / r))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ ↦ Real.log r + (N : ℝ)⁻¹ * Real.log (2 / r))
      (h := fun N : ℕ ↦ Real.log r + 3 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)))
      (by simpa using hc1.add hinv)
      (by simpa using hc1.add (hc3.mul tendsto_inv_mul_log_nat)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN2
      have hN1 : 1 ≤ N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      split_ifs
      rw [scaledLogMean_apply, singleWell_meanSwitchingTime_eq_sum hN1 hθ0]
      have hterm1 : r ^ (N - 1) ≤ ∑ j ∈ Finset.Icc 1 (N - 1), r ^ j :=
        Finset.single_le_sum (f := fun j ↦ r ^ j)
          (fun _ _ ↦ pow_nonneg hr0.le _)
          (Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ N - 1), le_rfl⟩)
      have hterm2 : ∑ j ∈ Finset.Icc 1 (N - 1), r ^ j ≤
          ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j :=
        Finset.single_le_sum (f := fun k ↦ ∑ j ∈ Finset.Icc 1 k, r ^ j)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0.le _)
          (Finset.mem_Ico.mpr ⟨(by omega : 1 ≤ N - 1), (by omega : N - 1 < N)⟩)
      have hterm : r ^ (N - 1) ≤ ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j :=
        hterm1.trans hterm2
      have hlo : (2 / r) * r ^ N ≤ (N : ℝ) +
          2 * ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j := by
        have hrN : (2 / r) * r ^ N = 2 * r ^ (N - 1) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
          field_simp [hr0.ne']
        linarith
      have hlog_le := Real.log_le_log (mul_pos (div_pos zero_lt_two hr0) (pow_pos hr0 N)) hlo
      rw [Real.log_mul (div_pos zero_lt_two hr0).ne' (pow_pos hr0 N).ne', Real.log_pow] at hlog_le
      calc Real.log r + (N : ℝ)⁻¹ * Real.log (2 / r)
          = (N : ℝ)⁻¹ * (Real.log (2 / r) + (N : ℝ) * Real.log r) := by
            field_simp [hN_pos.ne']; ring
        _ ≤ (N : ℝ)⁻¹ * Real.log ((N : ℝ) +
              2 * ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j) :=
            mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hN_pos.le)
    · filter_upwards [eventually_ge_atTop 3] with N hN3
      have hN1 : 1 ≤ N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      split_ifs
      rw [scaledLogMean_apply, singleWell_meanSwitchingTime_eq_sum hN1 hθ0]
      have hsum_le : ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j ≤
          (N : ℝ) * ((N : ℝ) * r ^ N) := by
        calc ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j
            ≤ ∑ k ∈ Finset.Ico 1 N, ∑ _j ∈ Finset.Icc 1 k, r ^ N :=
              Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun j hj ↦
                pow_le_pow_right₀ hr1.le (le_trans (Finset.mem_Icc.mp hj).2
                  (le_of_lt (Finset.mem_Ico.mp hk).2))
          _ ≤ ∑ _k ∈ Finset.Ico 1 N, (N : ℝ) * r ^ N := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 - 1 ≤ N by
                have := (Finset.mem_Ico.mp hk).2; omega)) (pow_nonneg hr0.le N)
          _ ≤ (N : ℝ) * ((N : ℝ) * r ^ N) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N - 1 ≤ N by omega))
                (mul_nonneg hN_pos.le (pow_nonneg hr0.le N))
      have hN_sq : (N : ℝ) ^ 2 * r ^ N = (N : ℝ) * ((N : ℝ) * r ^ N) := by ring
      have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 * r ^ N := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        nlinarith [(one_le_pow₀ hr1.le : (1 : ℝ) ≤ r ^ N)]
      have h3_le : 3 * ((N : ℝ) ^ 2 * r ^ N) ≤ (N : ℝ) ^ 3 * r ^ N := by
        have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        have : (3 : ℝ) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith [sq_nonneg (N : ℝ)]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hr0.le N)
      have hhi : (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j ≤
          (N : ℝ) ^ 3 * r ^ N := by linarith
      have hm_pos : 0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j := by
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0.le _
        linarith
      have hlog_le := Real.log_le_log hm_pos hhi
      rw [Real.log_mul (pow_ne_zero 3 hN_pos.ne') (pow_pos hr0 N).ne', Real.log_pow,
        Real.log_pow] at hlog_le
      calc (N : ℝ)⁻¹ * Real.log ((N : ℝ) +
            2 * ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j)
          ≤ (N : ℝ)⁻¹ * (3 * Real.log (N : ℝ) + (N : ℝ) * Real.log r) :=
            mul_le_mul_of_nonneg_left (by simpa using hlog_le) (inv_nonneg.mpr hN_pos.le)
        _ = Real.log r + 3 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) := by
            field_simp [hN_pos.ne']; ring
  · have hge : 1 / 2 ≤ (θ : ℝ) := not_lt.mp hθ
    rw [singleWellLimitPotential_of_ge hge]
    set r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr θ.2.2) hθ0.le
    have hr1 : r ≤ 1 := (div_le_one hθ0).mpr (by linarith)
    have hc2 : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (N : ℝ))
      (h := fun N : ℕ ↦ 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)))
      tendsto_inv_mul_log_nat (by simpa using hc2.mul tendsto_inv_mul_log_nat) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      split_ifs with hN'
      · rw [scaledLogMean_apply]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log hN_pos (singleWell_meanSwitchingTime_ge_nat hN1 hθ0))
          (inv_nonneg.mpr hN_pos.le)
      · exact absurd hN1 hN'
    · filter_upwards [eventually_ge_atTop 1] with N hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      split_ifs with hN'
      · rw [scaledLogMean_apply, singleWell_meanSwitchingTime_eq_sum hN1 hθ0]
        have hsum_le : ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j ≤
            ∑ k ∈ Finset.Ico 1 N, (k : ℝ) :=
          Finset.sum_le_sum fun k _ ↦
            (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hr0 hr1).trans
              (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one])
        have hhi : (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j ≤
            (N : ℝ) ^ 2 := by
          linarith [two_mul_sum_Ico_one N hN1,
            show (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) = (N : ℝ) ^ 2 by ring]
        have hm_pos : 0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j := by
          have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _
          linarith
        have hlog_le := Real.log_le_log hm_pos hhi
        rw [Real.log_pow] at hlog_le
        calc (N : ℝ)⁻¹ * Real.log ((N : ℝ) +
              2 * ∑ k ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Icc 1 k, r ^ j)
            ≤ (N : ℝ)⁻¹ * (2 * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (by simpa using hlog_le) (inv_nonneg.mpr hN_pos.le)
          _ = 2 * ((N : ℝ)⁻¹ * Real.log (N : ℝ)) := by ring
      · exact absurd hN1 hN'

/-- **Appendix B Lemma 2 (`\label{Lemma:SW_converges_uniformly}`)**: for every `a ∈ (0, 1)`, the
rescaled logarithmic mean switching time `N⁻¹ log m_N(θ)` of the single-well SSERW converges
uniformly on `[a, 1]` to `singleWellLimitPotential`. -/
theorem tendstoUniformlyOn_singleWell_scaledLogMean {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ if hN : 1 ≤ N then
        scaledLogMean N (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N))
        else 0)
      singleWellLimitPotential atTop {θ : unitInterval | a ≤ (θ : ℝ)} := by
  let K : Set unitInterval := {θ : unitInterval | a ≤ (θ : ℝ)}
  have hK_sub : K ⊆ {θ : unitInterval | 0 < (θ : ℝ)} := fun _ hθ ↦ lt_of_lt_of_le ha0 hθ
  have hK_compact : IsCompact K := (isClosed_le continuous_const continuous_subtype_val).isCompact
  have h_unif : UniformContinuousOn singleWellLimitPotential K :=
    hK_compact.uniformContinuousOn_of_continuous (continuousOn_singleWellLimitPotential.mono hK_sub)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_unif (ε / 2) (half_pos hε)
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  have hη_lt : η < δ := half_lt_self hδ_pos
  let M : ℕ := Nat.floor ((1 - a) / η) + 1
  have hM_pos : 1 ≤ M := Nat.le_add_left 1 _
  have hM_gt : 1 - a < (M : ℝ) * η := by
    have := Nat.lt_floor_add_one ((1 - a) / η)
    rw [div_lt_iff₀ hη_pos] at this
    exact_mod_cast this
  let g : ℕ → unitInterval := fun i ↦
    ⟨min 1 (a + (i : ℝ) * η), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have hg_mem : ∀ i : ℕ, g i ∈ K := fun i ↦
    le_min ha1.le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hη_pos.le))
  have hg_last : g M = 1 := by
    ext
    change min 1 (a + (M : ℝ) * η) = 1
    rw [min_eq_left]
    linarith
  have hev_grid : ∀ᶠ N in atTop, ∀ i ∈ Finset.range (M + 1),
      dist (if hN : 1 ≤ N then
        scaledLogMean N (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N))
          (g i)
        else 0) (singleWellLimitPotential (g i)) < ε / 2 := by
    rw [eventually_all_finset]
    intro i _
    exact Metric.tendsto_nhds.mp
      (tendsto_singleWell_scaledLogMean (hK_sub (hg_mem i))) (ε / 2) (half_pos hε)
  filter_upwards [hev_grid, eventually_ge_atTop 1] with N hgrid hN1 θ hθK
  let i : ℕ := min (M - 1) (Nat.floor (((θ : ℝ) - a) / η))
  have hi_lt : i < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)
  have hi_lo : (g i : ℝ) ≤ (θ : ℝ) := by
    refine (min_le_right _ _).trans ?_
    have hfl : (i : ℝ) ≤ ((θ : ℝ) - a) / η :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hθK) hη_pos.le))
    have := (le_div_iff₀ hη_pos).mp hfl
    linarith
  have hi_hi : (θ : ℝ) ≤ (g (i + 1) : ℝ) := by
    dsimp only [g]
    refine le_min θ.2.2 ?_
    rcases le_total (M - 1) (Nat.floor (((θ : ℝ) - a) / η)) with hmin | hmin
    · have hi_eq : i = M - 1 := min_eq_left hmin
      rw [hi_eq, show M - 1 + 1 = M by omega]
      linarith [θ.2.2]
    · have hi_eq : i = Nat.floor (((θ : ℝ) - a) / η) := min_eq_right hmin
      rw [hi_eq, Nat.cast_add, Nat.cast_one]
      have hfl := (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one (((θ : ℝ) - a) / η))
      linarith
  have hdist_lo : dist (g i) θ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi_lo), neg_sub]
    change (θ : ℝ) - (g i : ℝ) < δ
    rcases le_total 1 (a + (i : ℝ) * η) with h1 | h1
    · have hgi_eq : (g i : ℝ) = 1 := min_eq_left h1
      rw [hgi_eq]
      linarith [θ.2.2]
    · have hgi_eq : (g i : ℝ) = a + (i : ℝ) * η := min_eq_right h1
      rcases le_total (M - 1) (Nat.floor (((θ : ℝ) - a) / η)) with hmin | hmin
      · have hi_eq : i = M - 1 := min_eq_left hmin
        have hM1 : ((M - 1 : ℕ) : ℝ) * η = (M : ℝ) * η - η := by
          rw [Nat.cast_sub hM_pos, Nat.cast_one]; ring
        have hgi_val : (g i : ℝ) = a + ((M : ℝ) * η - η) := by
          rw [hgi_eq, hi_eq, hM1]
        have htheta_le : (θ : ℝ) ≤ 1 := θ.2.2
        linarith [hM_gt]
      · have hi_eq : i = Nat.floor (((θ : ℝ) - a) / η) := min_eq_right hmin
        have hfl : (θ : ℝ) - a < (Nat.floor (((θ : ℝ) - a) / η) : ℝ) * η + η := by
          have hfl0 := (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one (((θ : ℝ) - a) / η))
          linarith
        have hgi_val : (g i : ℝ) = a + (Nat.floor (((θ : ℝ) - a) / η) : ℝ) * η := by
          rw [hgi_eq, hi_eq]
        linarith [hη_lt]
  have hdist_hi : dist (g (i + 1)) θ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi_hi)]
    change (g (i + 1) : ℝ) - (θ : ℝ) < δ
    rcases le_total (M - 1) (Nat.floor (((θ : ℝ) - a) / η)) with hmin | hmin
    · have hi_eq : i = M - 1 := min_eq_left hmin
      have hgi1 : (g (i + 1) : ℝ) = 1 := by
        rw [hi_eq, show M - 1 + 1 = M by omega, hg_last]; rfl
      rw [hgi1]
      have hfl : (Nat.floor (((θ : ℝ) - a) / η) : ℝ) ≤ ((θ : ℝ) - a) / η :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hθK) hη_pos.le)
      have hM1 : ((M - 1 : ℕ) : ℝ) * η ≤ (θ : ℝ) - a :=
        (le_div_iff₀ hη_pos).mp ((Nat.cast_le.mpr hmin).trans hfl)
      rw [Nat.cast_sub hM_pos, Nat.cast_one] at hM1
      linarith
    · have hi_eq : i = Nat.floor (((θ : ℝ) - a) / η) := min_eq_right hmin
      have hgi_le : (g (Nat.floor (((θ : ℝ) - a) / η) + 1) : ℝ) ≤
          a + ((Nat.floor (((θ : ℝ) - a) / η) : ℝ) * η + η) := by
        have h0 : (g (i + 1) : ℝ) ≤ a + ((i + 1 : ℕ) : ℝ) * η := min_le_right _ _
        rw [hi_eq, Nat.cast_add, Nat.cast_one] at h0
        linarith
      have hfl : (Nat.floor (((θ : ℝ) - a) / η) : ℝ) * η ≤ (θ : ℝ) - a :=
        (le_div_iff₀ hη_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hθK) hη_pos.le))
      calc (g (i + 1) : ℝ) - (θ : ℝ)
          = (g (Nat.floor (((θ : ℝ) - a) / η) + 1) : ℝ) - (θ : ℝ) := by rw [hi_eq]
        _ ≤ (a + ((Nat.floor (((θ : ℝ) - a) / η) : ℝ) * η + η)) - (θ : ℝ) := by linarith [hgi_le]
        _ = η - (((θ : ℝ) - a) - (Nat.floor (((θ : ℝ) - a) / η) : ℝ) * η) := by ring
        _ ≤ η := by linarith [hfl]
        _ < δ := hη_lt
  have hh_lo : |singleWellLimitPotential (g i) - singleWellLimitPotential θ| < ε / 2 := by
    simpa [Real.dist_eq] using hδ (g i) (hg_mem i) θ hθK hdist_lo
  have hh_hi : |singleWellLimitPotential (g (i + 1)) - singleWellLimitPotential θ| < ε / 2 := by
    simpa [Real.dist_eq] using hδ (g (i + 1)) (hg_mem (i + 1)) θ hθK hdist_hi
  have hg_lo : |scaledLogMean N
      (meanSwitchingTime (singleWellKernel hN1) (sserwOrigin N) (sserwBoundary N)) (g i) -
      singleWellLimitPotential (g i)| < ε / 2 := by
    simpa [Real.dist_eq, hN1] using hgrid i (Finset.mem_range.mpr (by omega))
  have hg_hi : |scaledLogMean N
      (meanSwitchingTime (singleWellKernel hN1) (sserwOrigin N) (sserwBoundary N)) (g (i + 1)) -
      singleWellLimitPotential (g (i + 1))| < ε / 2 := by
    simpa [Real.dist_eq, hN1] using hgrid (i + 1) (Finset.mem_range.mpr (by omega))
  have hN_term :
      (if hN : 1 ≤ N then
        scaledLogMean N (meanSwitchingTime (singleWellKernel hN) (sserwOrigin N) (sserwBoundary N))
        else 0) θ =
      scaledLogMean N
        (meanSwitchingTime (singleWellKernel hN1) (sserwOrigin N) (sserwBoundary N)) θ := by
    split_ifs with h
    · rfl
    · exact absurd hN1 h
  rw [hN_term]
  have hanti_N := antitoneOn_singleWell_scaledLogMean hN1
  have hupper : scaledLogMean N
      (meanSwitchingTime (singleWellKernel hN1) (sserwOrigin N) (sserwBoundary N)) θ ≤
      scaledLogMean N
        (meanSwitchingTime (singleWellKernel hN1) (sserwOrigin N) (sserwBoundary N)) (g i) :=
    hanti_N (hK_sub (hg_mem i)) (hK_sub hθK) hi_lo
  have hlower : scaledLogMean N
      (meanSwitchingTime (singleWellKernel hN1) (sserwOrigin N) (sserwBoundary N)) (g (i + 1)) ≤
      scaledLogMean N
        (meanSwitchingTime (singleWellKernel hN1) (sserwOrigin N) (sserwBoundary N)) θ :=
    hanti_N (hK_sub hθK) (hK_sub (hg_mem (i + 1))) hi_hi
  obtain ⟨hh_lo1, hh_lo2⟩ := abs_sub_lt_iff.mp hh_lo
  obtain ⟨hh_hi1, hh_hi2⟩ := abs_sub_lt_iff.mp hh_hi
  obtain ⟨hg_lo1, hg_lo2⟩ := abs_sub_lt_iff.mp hg_lo
  obtain ⟨hg_hi1, hg_hi2⟩ := abs_sub_lt_iff.mp hg_hi
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end SingleWellLimit

end Papers.arxiv_2010_13279

end
