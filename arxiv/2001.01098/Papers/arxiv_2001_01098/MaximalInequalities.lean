module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.MatrixProcesses

import PaperLib.Probability.Martingale.Trajectorial.DiscreteDoob
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Continuous-Time `L^{2m}` Itô Moment and Martingale Maximal Inequalities

This module establishes the continuous-time `L^{2m}` (`m ≥ 1`) increment, Doob maximal, and
matrix-valued Lebesgue / Itô integral inequalities used to build and bound the bivariate Picard
series and complex-parameter linear SDE flows in Kamm, Pagliarani, and Pascucci
(`arXiv:2001.01098v5`):

1. **Even-moment Itô increment inequality** (`integral_pow_two_mul_itoIntegral_sub_le`):
   `E[(∫_s^t H_u dW_u)^{2m}] ≤ (m (2m - 1))^m (t - s)^{m - 1} ∫_s^t E[H_u^{2m}] du`.
2. **Continuous-time `L^{2m}` Doob maximal inequality** (`integral_pow_two_mul_sSup_abs_Icc_le`,
   `integral_pow_two_mul_sSup_abs_itoIntegral_le`) via dyadic grid discretization and monotone
   convergence from `MeasureTheory.Submartingale.integral_rpow_partialSups_le_of_nonneg`.
3. **Matrix-valued running-maximum `L^{2m}` inequalities**
   (`integral_pow_two_mul_sSup_frobNorm_matTimeIntegral_le`,
   `integral_pow_two_mul_sSup_frobNorm_matItoIntegral_le`) for `matTimeIntegral` and
   `matItoIntegral`.

## Main declarations

- `Papers.arxiv_2001_01098.integral_pow_two_mul_itoIntegral_sub_le`
- `Papers.arxiv_2001_01098.integral_pow_two_mul_sSup_abs_Icc_le`
- `Papers.arxiv_2001_01098.integral_pow_two_mul_sSup_abs_itoIntegral_le`
- `Papers.arxiv_2001_01098.integral_pow_two_mul_sSup_frobNorm_matTimeIntegral_le`
- `Papers.arxiv_2001_01098.integral_pow_two_mul_sSup_frobNorm_matItoIntegral_le`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  analytical `L^{2p}` martingale maximal and Itô moment inequalities underlying
  `\label{lem:preliminary}`, lines 1733–1806.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Smoothly Truncated Even-Power Test Functions and `L^{2m}` Itô Increment Bound -/

private lemma nnvolume_restrict_Iic_eq_Ioc' (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma nnvolume_Ioc_toReal {s t : ℝ≥0} (hst : s ≤ t) :
    (nnvolume (Ioc s t)).toReal = (t : ℝ) - (s : ℝ) := by
  rw [nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hst]

private lemma nnvolume_restrict_Ioc_eq_comap (r : ℝ≥0) :
    nnvolume.restrict (Ioc 0 r) =
      Measure.comap NNReal.toReal (volume.restrict (Ioc 0 (r : ℝ))) := by
  ext s hs
  have himg : ∀ t : Set ℝ≥0, MeasurableSet t → MeasurableSet (NNReal.toReal '' t) := fun t ht ↦
    NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr ht
  rw [Measure.restrict_apply hs, nnvolume_apply,
    Measure.comap_apply NNReal.toReal NNReal.coe_injective himg _ hs,
    Measure.restrict_apply (himg s hs)]
  congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_Ioc]
  exact ⟨by rintro ⟨u, ⟨hus, hu0, hur⟩, rfl⟩; exact ⟨⟨u, hus, rfl⟩, hu0, hur⟩,
    by rintro ⟨⟨u, hus, rfl⟩, hu0, hur⟩; exact ⟨u, ⟨hus, hu0, hur⟩, rfl⟩⟩

private def truncPow2mD2 (m N : ℕ) (u : ℝ) : ℝ :=
  (2 * m * (2 * m - 1) : ℝ) * (min |u| ((N : ℝ) + 1)) ^ (2 * m - 2) *
    min 1 (max 0 ((N : ℝ) + 2 - |u|))

private def truncPow2mD1 (m N : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, truncPow2mD2 m N u

private def truncPow2m (m N : ℕ) (x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..x, truncPow2mD1 m N v

private lemma continuous_truncPow2mD2 (m N : ℕ) : Continuous (truncPow2mD2 m N) := by
  unfold truncPow2mD2
  exact (continuous_const.mul ((continuous_abs.min continuous_const).pow _)).mul
    (continuous_const.min (continuous_const.max (continuous_const.sub continuous_abs)))

private lemma two_mul_pred_nonneg (m : ℕ) : (0 : ℝ) ≤ 2 * (m : ℝ) * (2 * (m : ℝ) - 1) := by
  rcases m with _ | m'
  · simp
  · have : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m'
    nlinarith

private lemma truncPow2mD2_nonneg (m N : ℕ) (u : ℝ) : 0 ≤ truncPow2mD2 m N u :=
  mul_nonneg (mul_nonneg (two_mul_pred_nonneg m)
    (pow_nonneg (le_min (abs_nonneg u) (by positivity)) _)) (le_min zero_le_one (le_max_left 0 _))

private lemma truncPow2mD2_even (m N : ℕ) (u : ℝ) : truncPow2mD2 m N (-u) = truncPow2mD2 m N u := by
  simp [truncPow2mD2, abs_neg]

private lemma truncPow2mD2_le_cap (m N : ℕ) (u : ℝ) :
    truncPow2mD2 m N u ≤ (2 * m * (2 * m - 1) : ℝ) * ((N : ℝ) + 1) ^ (2 * m - 2) := by
  have h1 : (min |u| ((N : ℝ) + 1)) ^ (2 * m - 2) ≤ ((N : ℝ) + 1) ^ (2 * m - 2) :=
    pow_le_pow_left₀ (le_min (abs_nonneg u) (by positivity)) (min_le_right _ _) _
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (mul_nonneg (two_mul_pred_nonneg m)
      (pow_nonneg (le_min (abs_nonneg u) (by positivity)) _))).trans ?_
  rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 (two_mul_pred_nonneg m)

private lemma truncPow2mD2_eq_zero_of_ge (m N : ℕ) {u : ℝ} (hu : (N : ℝ) + 2 ≤ |u|) :
    truncPow2mD2 m N u = 0 := by
  unfold truncPow2mD2; rw [max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero]

private lemma truncPow2mD2_eq_exact {m N : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : |u| ≤ (N : ℝ) + 1) :
    truncPow2mD2 m N u = (2 * m * (2 * m - 1) : ℝ) * u ^ (2 * m - 2) := by
  unfold truncPow2mD2
  have heven : Even (2 * m - 2) := ⟨m - 1, by omega⟩
  rw [min_eq_left hu, heven.pow_abs,
    min_eq_left (le_trans (by linarith) (le_max_right 0 _)), mul_one]

private lemma hasDerivAt_truncPow2mD1 (m N : ℕ) (x : ℝ) :
    HasDerivAt (truncPow2mD1 m N) (truncPow2mD2 m N x) x :=
  ((continuous_truncPow2mD2 m N).integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma continuous_truncPow2mD1 (m N : ℕ) : Continuous (truncPow2mD1 m N) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_truncPow2mD1 m N x).continuousAt

private lemma hasDerivAt_truncPow2m (m N : ℕ) (x : ℝ) :
    HasDerivAt (truncPow2m m N) (truncPow2mD1 m N x) x :=
  ((continuous_truncPow2mD1 m N).integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma contDiff_truncPow2m (m N : ℕ) :
    ContDiff ℝ 2 (truncPow2m m N) ∧ deriv (truncPow2m m N) = truncPow2mD1 m N ∧
      deriv (deriv (truncPow2m m N)) = truncPow2mD2 m N := by
  have hd1 : deriv (truncPow2m m N) = truncPow2mD1 m N :=
    funext fun x ↦ (hasDerivAt_truncPow2m m N x).deriv
  have hd2 : deriv (truncPow2mD1 m N) = truncPow2mD2 m N :=
    funext fun x ↦ (hasDerivAt_truncPow2mD1 m N x).deriv
  have hc1 : ContDiff ℝ 1 (truncPow2mD1 m N) :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_truncPow2mD1 m N x).differentiableAt,
      hd2.symm ▸ continuous_truncPow2mD2 m N⟩
  exact ⟨contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_truncPow2m m N x).differentiableAt,
    by simp, hd1.symm ▸ hc1⟩, hd1, by rw [hd1, hd2]⟩

private lemma truncPow2mD1_neg (m N : ℕ) (v : ℝ) :
    truncPow2mD1 m N (-v) = -truncPow2mD1 m N v := by
  have h := intervalIntegral.integral_comp_neg (f := truncPow2mD2 m N) (a := 0) (b := v)
  simp only [neg_zero, truncPow2mD2_even] at h
  rw [truncPow2mD1, intervalIntegral.integral_symm (-v) 0, ← h]; rfl

private lemma truncPow2m_even (m N : ℕ) (x : ℝ) : truncPow2m m N (-x) = truncPow2m m N x := by
  have h := intervalIntegral.integral_comp_neg (f := truncPow2mD1 m N) (a := 0) (b := x)
  simp only [neg_zero, truncPow2mD1_neg, intervalIntegral.integral_neg] at h
  rw [truncPow2m, intervalIntegral.integral_symm (-x) 0, ← h, neg_neg]; rfl

private lemma truncPow2m_exact_of_le {m N : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : |x| ≤ (N : ℝ) + 1) :
    truncPow2m m N x = x ^ (2 * m) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ (N : ℝ) + 1 → truncPow2m m N y = y ^ (2 * m) := by
    intro y hy0 hyN
    have hd1_eq : ∀ v ∈ Icc 0 y, truncPow2mD1 m N v = (2 * m : ℝ) * v ^ (2 * m - 1) := by
      intro v hv
      have hcongr : truncPow2mD1 m N v =
          ∫ u in (0 : ℝ)..v, (2 * m * (2 * m - 1) : ℝ) * u ^ (2 * m - 2) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hv.1] at hu
          exact truncPow2mD2_eq_exact hm (by rw [abs_of_nonneg hu.1]; linarith [hu.2, hv.2])
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow,
        show 2 * m - 2 + 1 = 2 * m - 1 by omega, zero_pow (by omega), sub_zero,
        show ((2 * m - 2 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) - 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; ring]
      have hpos : (2 * (m : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      field_simp [hpos]
    have hcongr2 : truncPow2m m N y = ∫ v in (0 : ℝ)..y, (2 * m : ℝ) * v ^ (2 * m - 1) :=
      intervalIntegral.integral_congr fun v hv ↦ by rw [uIcc_of_le hy0] at hv; exact hd1_eq v hv
    rw [hcongr2, intervalIntegral.integral_const_mul, integral_pow,
      show 2 * m - 1 + 1 = 2 * m by omega, zero_pow (by omega), sub_zero,
      show ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring]
    have hpos : (2 * (m : ℝ)) ≠ 0 := by positivity
    field_simp [hpos]
  rcases le_total 0 x with hx0 | hx0
  · exact hnonneg x hx0 (by rwa [abs_of_nonneg hx0] at hx)
  · rw [← truncPow2m_even m N x, hnonneg (-x) (neg_nonneg.mpr hx0)
      (by rwa [abs_of_nonpos hx0] at hx), (even_two_mul m).neg_pow]

private lemma truncPow2m_props {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    truncPow2m m N 0 = 0 ∧
      (∀ x, 0 ≤ truncPow2m m N x) ∧
      (∀ x, |truncPow2mD1 m N x| ≤
        ((N : ℝ) + 2) * ((2 * m * (2 * m - 1) : ℝ) * ((N : ℝ) + 1) ^ (2 * m - 2))) ∧
      (∀ x, truncPow2m m N x ≤
        ((N : ℝ) + 2) * ((2 * m * (2 * m - 1) : ℝ) * ((N : ℝ) + 1) ^ (2 * m - 2)) * |x|) ∧
      (∀ x, |x| ≤ (N : ℝ) + 1 → truncPow2m m N x = x ^ (2 * m)) ∧
      (∀ x, truncPow2m m N x ≤ x ^ (2 * m)) ∧
      (∀ x, truncPow2mD2 m N x ≤
        (2 * m * (2 * m - 1) : ℝ) * (truncPow2m m N x) ^ ((m - 1 : ℝ) / m)) := by
  let M : ℝ := (2 * m * (2 * m - 1) : ℝ) * ((N : ℝ) + 1) ^ (2 * m - 2)
  have hM0 : 0 ≤ M := mul_nonneg (two_mul_pred_nonneg m) (by positivity)
  let L : ℝ := ((N : ℝ) + 2) * M
  have hd1_nonneg : ∀ v ≥ 0, 0 ≤ truncPow2mD1 m N v := fun v hv ↦
    intervalIntegral.integral_nonneg hv fun u _ ↦ truncPow2mD2_nonneg m N u
  have hg_nonneg : ∀ x, 0 ≤ truncPow2m m N x := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · exact intervalIntegral.integral_nonneg hx fun v hv ↦ hd1_nonneg v hv.1
    · rw [← truncPow2m_even m N x]
      exact intervalIntegral.integral_nonneg (neg_nonneg.mpr hx) fun v hv ↦ hd1_nonneg v hv.1
  have hd1_bdd_nonneg : ∀ x ≥ 0, |truncPow2mD1 m N x| ≤ L := fun x hx ↦ by
    rw [abs_of_nonneg (hd1_nonneg x hx)]
    by_cases hxN : x ≤ (N : ℝ) + 2
    · calc truncPow2mD1 m N x
          ≤ ∫ _ in (0 : ℝ)..x, M := intervalIntegral.integral_mono_on hx
              ((continuous_truncPow2mD2 m N).intervalIntegrable 0 x) intervalIntegrable_const
              fun u _ ↦ truncPow2mD2_le_cap m N u
        _ = x * M := by simp
        _ ≤ L := mul_le_mul_of_nonneg_right hxN hM0
    · push Not at hxN
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_truncPow2mD2 m N).intervalIntegrable (μ := volume) 0 ((N : ℝ) + 2))
        ((continuous_truncPow2mD2 m N).intervalIntegrable (μ := volume) ((N : ℝ) + 2) x)
      have htail : ∫ u in ((N : ℝ) + 2)..x, truncPow2mD2 m N u = 0 := by
        rw [intervalIntegral.integral_of_le hxN.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
          truncPow2mD2_eq_zero_of_ge m N (hu.1.le.trans (le_abs_self u))
      unfold truncPow2mD1; rw [← hsplit, htail, add_zero]
      calc ∫ u in (0 : ℝ)..((N : ℝ) + 2), truncPow2mD2 m N u
          ≤ ∫ _ in (0 : ℝ)..((N : ℝ) + 2), M := intervalIntegral.integral_mono_on (by positivity)
              ((continuous_truncPow2mD2 m N).intervalIntegrable _ _) intervalIntegrable_const
              fun u _ ↦ truncPow2mD2_le_cap m N u
        _ = L := by simp [L]
  have hd1_bdd : ∀ x, |truncPow2mD1 m N x| ≤ L := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · exact hd1_bdd_nonneg x hx
    · rw [show truncPow2mD1 m N x = -truncPow2mD1 m N (-x) by
        rw [truncPow2mD1_neg, neg_neg], abs_neg]
      exact hd1_bdd_nonneg (-x) (neg_nonneg.mpr hx)
  have hg_lin : ∀ x, truncPow2m m N x ≤ L * |x| := fun x ↦ by
    have hnonneg : ∀ y ≥ 0, truncPow2m m N y ≤ L * y := fun y hy ↦ by
      calc truncPow2m m N y
          ≤ ∫ _ in (0 : ℝ)..y, L := intervalIntegral.integral_mono_on hy
              ((continuous_truncPow2mD1 m N).intervalIntegrable 0 y) intervalIntegrable_const
              fun v _ ↦ (le_abs_self _).trans (hd1_bdd v)
        _ = L * y := by simp [mul_comm]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact hnonneg x hx
    · rw [← truncPow2m_even m N x, abs_of_nonpos hx]
      exact hnonneg (-x) (neg_nonneg.mpr hx)
  have hg_le_pow : ∀ x, truncPow2m m N x ≤ x ^ (2 * m) := fun x ↦ by
    have hnonneg : ∀ y ≥ 0, truncPow2m m N y ≤ y ^ (2 * m) := fun y hy ↦ by
      have hd2_le : ∀ u ≥ 0, truncPow2mD2 m N u ≤ (2 * m * (2 * m - 1) : ℝ) * u ^ (2 * m - 2) := by
        intro u hu; unfold truncPow2mD2
        have h1 : (min |u| ((N : ℝ) + 1)) ^ (2 * m - 2) ≤ u ^ (2 * m - 2) := by
          rw [abs_of_nonneg hu]
          exact pow_le_pow_left₀ (le_min hu (by positivity)) (min_le_left _ _) _
        calc (2 * m * (2 * m - 1) : ℝ) * (min |u| ((N : ℝ) + 1)) ^ (2 * m - 2) *
                min 1 (max 0 ((N : ℝ) + 2 - |u|))
            ≤ (2 * m * (2 * m - 1) : ℝ) * (min |u| ((N : ℝ) + 1)) ^ (2 * m - 2) * 1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _)
                (mul_nonneg (two_mul_pred_nonneg m)
                  (pow_nonneg (le_min (abs_nonneg _) (by positivity)) _))
          _ ≤ (2 * m * (2 * m - 1) : ℝ) * u ^ (2 * m - 2) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 (two_mul_pred_nonneg m)
      obtain ⟨K, hK⟩ := exists_nat_ge y
      rw [← truncPow2m_exact_of_le (N := K) hm (by rw [abs_of_nonneg hy]; linarith)]
      refine intervalIntegral.integral_mono_on hy
        ((continuous_truncPow2mD1 m N).intervalIntegrable 0 y)
        ((continuous_truncPow2mD1 m K).intervalIntegrable 0 y) fun v hv ↦ ?_
      refine intervalIntegral.integral_mono_on hv.1
        ((continuous_truncPow2mD2 m N).intervalIntegrable 0 v)
        ((continuous_truncPow2mD2 m K).intervalIntegrable 0 v) fun u hu ↦ ?_
      rw [truncPow2mD2_eq_exact (N := K) hm (by rw [abs_of_nonneg hu.1]; linarith [hu.2, hv.2, hK])]
      exact hd2_le u hu.1
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · rw [← truncPow2m_even m N x, ← (even_two_mul m).neg_pow]
      exact hnonneg (-x) (neg_nonneg.mpr hx)
  have hg_mono_pos : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → truncPow2m m N a ≤ truncPow2m m N b := by
    intro a b ha hab; unfold truncPow2m
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_truncPow2mD1 m N).intervalIntegrable 0 a)
      ((continuous_truncPow2mD1 m N).intervalIntegrable a b)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hab
      fun v hv ↦ hd1_nonneg v (ha.trans hv.1)]
  refine ⟨intervalIntegral.integral_same, hg_nonneg, hd1_bdd, hg_lin,
    fun x hx ↦ truncPow2m_exact_of_le hm hx, hg_le_pow, fun x ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp_nn : 0 ≤ ((m : ℝ) - 1) / m :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) hm_pos.le
  have hrpow_id : ∀ r ≥ (0 : ℝ), (r ^ (2 * m)) ^ (((m : ℝ) - 1) / m) = r ^ (2 * m - 2) := by
    intro r hr
    rw [← Real.rpow_natCast r (2 * m), ← Real.rpow_mul hr,
      show ((2 * m : ℕ) : ℝ) * (((m : ℝ) - 1) / m) = ((2 * m - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; field_simp [hm_pos.ne'],
      Real.rpow_natCast]
  by_cases hx : |x| ≤ (N : ℝ) + 1
  · rw [truncPow2mD2_eq_exact hm hx, truncPow2m_exact_of_le hm hx]
    have hev2m2 : Even (2 * m - 2) := ⟨m - 1, by omega⟩
    rw [← (even_two_mul m).pow_abs x, ← hev2m2.pow_abs x, hrpow_id |x| (abs_nonneg x)]
  · push Not at hx
    have hg_ge : ((N : ℝ) + 1) ^ (2 * m) ≤ truncPow2m m N x := by
      rw [← truncPow2m_exact_of_le (N := N) hm (x := (N : ℝ) + 1)
        (by rw [abs_of_nonneg (by positivity)])]
      rcases le_total 0 x with hx0 | hx0
      · exact hg_mono_pos (by positivity) (by rw [abs_of_nonneg hx0] at hx; exact hx.le)
      · rw [← truncPow2m_even m N x]
        exact hg_mono_pos (by positivity) (by rw [abs_of_nonpos hx0] at hx; exact hx.le)
    have hrpow_le : ((N : ℝ) + 1) ^ (2 * m - 2) ≤ (truncPow2m m N x) ^ (((m : ℝ) - 1) / m) := by
      rw [← hrpow_id ((N : ℝ) + 1) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hg_ge hexp_nn
    exact (truncPow2mD2_le_cap m N x).trans
      (mul_le_mul_of_nonneg_left hrpow_le (two_mul_pred_nonneg m))

private lemma truncPow2m_mono_nat (m : ℕ) (x : ℝ) :
    Monotone (fun N : ℕ ↦ truncPow2m m N x) := by
  intro N₁ N₂ h12; dsimp only
  have hle : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr h12
  have hd2_mono : ∀ u : ℝ, truncPow2mD2 m N₁ u ≤ truncPow2mD2 m N₂ u := fun u ↦ by
    unfold truncPow2mD2
    have h1 : (min |u| ((N₁ : ℝ) + 1)) ^ (2 * m - 2) ≤ (min |u| ((N₂ : ℝ) + 1)) ^ (2 * m - 2) :=
      pow_le_pow_left₀ (le_min (abs_nonneg u) (by positivity))
        (min_le_min le_rfl (by linarith)) _
    have h2 : min 1 (max 0 ((N₁ : ℝ) + 2 - |u|)) ≤ min 1 (max 0 ((N₂ : ℝ) + 2 - |u|)) :=
      min_le_min le_rfl (max_le_max le_rfl (by linarith))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (two_mul_pred_nonneg m)) h2
      (le_min zero_le_one (le_max_left 0 _))
      (mul_nonneg (two_mul_pred_nonneg m) (pow_nonneg (le_min (abs_nonneg u) (by positivity)) _))
  have hnonneg : ∀ y ≥ 0, truncPow2m m N₁ y ≤ truncPow2m m N₂ y := fun y hy ↦
    intervalIntegral.integral_mono_on hy
      ((continuous_truncPow2mD1 m N₁).intervalIntegrable 0 y)
      ((continuous_truncPow2mD1 m N₂).intervalIntegrable 0 y) fun v hv ↦
      intervalIntegral.integral_mono_on hv.1
        ((continuous_truncPow2mD2 m N₁).intervalIntegrable 0 v)
        ((continuous_truncPow2mD2 m N₂).intervalIntegrable 0 v) fun u _ ↦ hd2_mono u
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · rw [← truncPow2m_even m N₁ x, ← truncPow2m_even m N₂ x]
    exact hnonneg (-x) (neg_nonneg.mpr hx)

private lemma iSup_ofReal_truncPow2m {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (⨆ N : ℕ, ENNReal.ofReal (truncPow2m m N x)) = ENNReal.ofReal (x ^ (2 * m)) := by
  refine le_antisymm
    (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ((truncPow2m_props hm N).2.2.2.2.2.1 x)) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  refine le_iSup_of_le N ?_
  rw [truncPow2m_exact_of_le hm (by linarith)]

private lemma measurableSet_predictable_Iic_univ' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic s : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have hsplit : (Iic s : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 s ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨u, _⟩
    simp only [mem_prod, mem_Iic, mem_univ, and_true, mem_union, mem_singleton_iff, mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ u)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [hsplit]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 s MeasurableSet.univ)

private lemma measurableSet_predictable_Ioi_univ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Ioi s : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : ((Ioi s : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) =
      ((Iic s : Set ℝ≥0) ×ˢ (Set.univ : Set Ω))ᶜ := by ext ⟨u, ω⟩; simp
  rw [heq]; exact (measurableSet_predictable_Iic_univ' ℱ s).compl

private lemma ae_mem_Ioc_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [SFinite P]
    (s t : ℝ≥0) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc s t)).prod P), p.1 ∈ Ioc s t := by
  have hnull : ((nnvolume.restrict (Ioc s t)).prod P)
      ((Ioc s t)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, ω⟩ hmem
  by_contra hnot; exact hmem ⟨hnot, trivial⟩

private lemma nnvolume_Ioc_lt_top (s t : ℝ≥0) : nnvolume (Ioc s t) < ∞ := by
  rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top

/-- Even-moment `L^{2m}` (`1 ≤ m`) increment inequality for a 1D Brownian Itô integral:
`E[(∫_s^t H_u dW_u)^{2m}] ≤ (m(2m - 1))^m (t - s)^{m - 1} ∫_s^t E[H_u^{2m}] du`. -/
theorem integral_pow_two_mul_itoIntegral_sub_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {m : ℕ} (hm : 1 ≤ m) {s t : ℝ≥0} (hst : s ≤ t)
    (hInt : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ (2 * m))
      ((nnvolume.restrict (Ioc s t)).prod P)) :
    Integrable (fun ω ↦ (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ (2 * m)) P ∧
      ∫ ω, (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ (2 * m) ∂P ≤
        (m * (2 * m - 1) : ℝ) ^ m * ((t : ℝ) - (s : ℝ)) ^ (m - 1) *
          ∫ u in Ioc s t, (∫ ω, (H u ω) ^ (2 * m) ∂P) ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Hs : ℝ≥0 → Ω → ℝ := fun u ω ↦ if s < u then H u ω else 0
  have hHs_pred : IsStronglyPredictable ℱ Hs := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have heq : Function.uncurry Hs =
        ((Ioi s : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H) := by
      ext ⟨u, ω⟩; by_cases hu : s < u <;> simp [Hs, hu, Function.uncurry]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry Hs)
    rw [heq]; exact hH.isStronglyPredictable.indicator (measurableSet_predictable_Ioi_univ ℱ s)
  have hHs_bi : BrownianIntegrable ℱ P Hs := ⟨hHs_pred, fun S ↦
    (hH.memLp S).mono (hHs_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        change ‖Hs p.1 p.2‖ ≤ ‖H p.1 p.2‖; by_cases hu : s < p.1 <;> simp [Hs, hu])⟩
  have hH_le_pred : IsStronglyPredictable ℱ (fun u ω ↦ if u ≤ s then H u ω else 0) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have heq : Function.uncurry (fun u ω ↦ if u ≤ s then H u ω else 0) =
        ((Iic s : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H) := by
      ext ⟨u, ω⟩; by_cases hu : u ≤ s <;> simp [hu, Function.uncurry]
    change StronglyMeasurable[ℱ.predictable]
      (Function.uncurry (fun u ω ↦ if u ≤ s then H u ω else 0))
    rw [heq]; exact hH.isStronglyPredictable.indicator (measurableSet_predictable_Iic_univ' ℱ s)
  have hH_le_bi : BrownianIntegrable ℱ P (fun u ω ↦ if u ≤ s then H u ω else 0) :=
    ⟨hH_le_pred, fun S ↦ (hH.memLp S).mono
      (hH_le_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        change ‖if p.1 ≤ s then H p.1 p.2 else 0‖ ≤ ‖H p.1 p.2‖
        by_cases hu : p.1 ≤ s <;> simp [hu])⟩
  have hsub_ae : (fun ω ↦ hW.itoIntegral H t ω - hW.itoIntegral H s ω) =ᵐ[P]
      hW.itoIntegral Hs t := by
    have hsplit : H = (fun u ω ↦ if u ≤ s then H u ω else 0) + Hs := by
      ext u ω; by_cases hu : u ≤ s <;> simp [Hs, hu, not_lt.mpr, not_le.mp]
    filter_upwards [(hW.itoIntegral_add_indist hc hH_le_bi hHs_bi).ae_eq_eval t,
      (hW.itoIntegral_indicator_Iic_indist hc hH s).ae_eq_eval t] with ω hω1 hω2
    have hH_eq : hW.itoIntegral H t ω =
        hW.itoIntegral ((fun u ω ↦ if u ≤ s then H u ω else 0) + Hs) t ω := by rw [← hsplit]
    rw [hH_eq, hω1]
    change hW.itoIntegral (fun u ω ↦ if u ≤ s then H u ω else 0) t ω +
        hW.itoIntegral Hs t ω - hW.itoIntegral H s ω = hW.itoIntegral Hs t ω
    rw [hω2, min_eq_right hst]; ring
  let M' := hW.itoIntegral Hs
  have hM'_pred := hW.isStronglyPredictable_itoIntegral hc hHs_bi
  have hM'_cont := hW.ae_continuous_itoIntegral hc hHs_bi
  have hM'_zero := hW.itoIntegral_zero_ae_eq hc hHs_bi
  have hM'_loc := hW.localItoIntegral_eq_itoIntegral_indist hc hHs_bi
  let Bnd : ℝ := (m * (2 * m - 1) : ℝ) ^ m * ((t : ℝ) - (s : ℝ)) ^ (m - 1) *
    ∫ u in Ioc s t, (∫ ω, (H u ω) ^ (2 * m) ∂P) ∂nnvolume
  have hBnd_nn : 0 ≤ Bnd := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hts : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    exact mul_nonneg (mul_nonneg (pow_nonneg (by nlinarith) _) (pow_nonneg hts _))
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _)
  have hGN_bound : ∀ N : ℕ, Integrable (fun ω ↦ truncPow2m m N (M' t ω)) P ∧
      ∫ ω, truncPow2m m N (M' t ω) ∂P ≤ Bnd := by
    intro N
    obtain ⟨hc2, hd1, hd2⟩ := contDiff_truncPow2m m N
    obtain ⟨hg0, hgnn, hd1_bdd, hg_lin, -, -, hd2_le⟩ := truncPow2m_props hm N
    let L : ℝ := ((N : ℝ) + 2) * ((2 * m * (2 * m - 1) : ℝ) * ((N : ℝ) + 1) ^ (2 * m - 2))
    have hL_nn : 0 ≤ L := mul_nonneg (by positivity)
      (mul_nonneg (two_mul_pred_nonneg m) (by positivity))
    have hito := hW.ito_formula_contDiff_predictable hc hc2 (T := t) hM'_pred hM'_cont
      hHs_bi.locallyBrownianIntegrable (.of_forall fun _ ↦ integrableOn_zero)
      (by
        filter_upwards [hM'_zero, hM'_loc] with ω hz hloc r _
        rw [show hW.itoIntegral Hs 0 ω = 0 from hz, hloc r, integral_zero, zero_add, add_zero])
    let G_int : ℝ≥0 → Ω → ℝ := fun u ω ↦ truncPow2mD1 m N (M' u ω) * Hs u ω
    have hG_pred : IsStronglyPredictable ℱ G_int := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (((continuous_truncPow2mD1 m N).stronglyMeasurable.comp_measurable
        hM'_pred.measurable)).mul hHs_bi.isStronglyPredictable
    have hG_bi : BrownianIntegrable ℱ P G_int := ⟨hG_pred, fun S ↦
      ((hHs_bi.memLp S).const_mul L).mono
        (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
        (.of_forall fun p ↦ by
          change |truncPow2mD1 m N (M' p.1 p.2) * Hs p.1 p.2| ≤ |L * Hs p.1 p.2|
          rw [abs_mul, abs_mul, abs_of_nonneg hL_nn]
          exact mul_le_mul_of_nonneg_right (hd1_bdd _) (abs_nonneg _))⟩
    have hG_loc := hW.localItoIntegral_eq_itoIntegral_indist hc hG_bi
    have hint_GN : ∀ r : ℝ≥0, Integrable (fun ω ↦ truncPow2m m N (M' r ω)) P := fun r ↦
      ((hW.martingale_itoIntegral hc hHs_bi).integrable r).norm.const_mul L |>.mono'
        ((hc2.continuous.measurable.comp
          ((hM'_pred.stronglyAdapted r).mono (ℱ.le r)).measurable).aestronglyMeasurable)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hgnn _), Real.norm_eq_abs]; exact hg_lin _)
    have hdrift_prod : ∀ r ≤ t, Integrable
        (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * truncPow2mD2 m N (M' p.1 p.2) * (Hs p.1 p.2) ^ 2)
        ((nnvolume.restrict (Iic r)).prod P) := fun r _ ↦ by
      let C2 : ℝ := (2 * m * (2 * m - 1) : ℝ) * ((N : ℝ) + 1) ^ (2 * m - 2)
      have hsq : Integrable (fun p : ℝ≥0 × Ω ↦ (Hs p.1 p.2) ^ 2)
          ((nnvolume.restrict (Iic r)).prod P) := by
        rw [nnvolume_restrict_Iic_eq_Ioc', nnvolume_restrict_Ioc_eq_comap]
        exact (hHs_bi.memLp r).integrable_sq
      have haesm : AEStronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * truncPow2mD2 m N (M' p.1 p.2) * (Hs p.1 p.2) ^ 2)
          ((nnvolume.restrict (Iic r)).prod P) :=
        (aestronglyMeasurable_const.mul ((continuous_truncPow2mD2 m N).comp_aestronglyMeasurable
          ((hM'_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable))).mul
          (((hHs_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable).pow 2)
      exact (hsq.const_mul ((1 / 2 : ℝ) * C2)).mono' haesm (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (truncPow2mD2_nonneg m N _)) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (truncPow2mD2_le_cap m N _) (by positivity)) (sq_nonneg _))
    have hEN_eq : ∀ r ≤ t, ∫ ω, truncPow2m m N (M' r ω) ∂P =
        ∫ u in Iic r, (∫ ω, (1 / 2 : ℝ) * truncPow2mD2 m N (M' u ω) * (Hs u ω) ^ 2 ∂P)
          ∂nnvolume := by
      intro r hr
      have hae_r : (fun ω ↦ truncPow2m m N (M' r ω)) =ᵐ[P] fun ω ↦
          hW.itoIntegral G_int r ω +
            ∫ u in Iic r, (1 / 2 : ℝ) * truncPow2mD2 m N (M' u ω) * (Hs u ω) ^ 2 ∂nnvolume := by
        filter_upwards [hito, hM'_zero, hG_loc] with ω hω hz hgloc
        have h1 := hω r hr
        rw [show hW.itoIntegral Hs 0 ω = 0 from hz, hg0, sub_zero, hd2, hd1] at h1
        simp only [mul_zero, zero_add] at h1
        rwa [hgloc r] at h1
      rw [integral_congr_ae hae_r, integral_add
        ((hW.martingale_itoIntegral hc hG_bi).integrable r) (hdrift_prod r hr).integral_prod_right,
        hW.integral_itoIntegral_eq_zero hc hG_bi r, zero_add,
        ← integral_prod_symm _ (hdrift_prod r hr), integral_prod _ (hdrift_prod r hr)]
    have hEN_le_t : ∀ u ≤ t,
        ∫ ω, truncPow2m m N (M' u ω) ∂P ≤ ∫ ω, truncPow2m m N (M' t ω) ∂P := fun u hu ↦ by
      rw [hEN_eq u hu, hEN_eq t le_rfl]
      exact setIntegral_mono_set (hdrift_prod t le_rfl).integral_prod_left
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦
          mul_nonneg (mul_nonneg (by positivity) (truncPow2mD2_nonneg m N _)) (sq_nonneg _))
        (Eventually.of_forall (Iic_subset_Iic.mpr hu))
    have hdrift_Ioc : Integrable
        (fun p : ℝ≥0 × Ω ↦ (1 / 2 : ℝ) * truncPow2mD2 m N (M' p.1 p.2) * (H p.1 p.2) ^ 2)
        ((nnvolume.restrict (Ioc s t)).prod P) := by
      refine ((hdrift_prod t le_rfl).mono_measure
        (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Iic_self le_rfl) le_rfl)).congr ?_
      filter_upwards [ae_mem_Ioc_prod P s t] with ⟨u, ω⟩ hu; simp [Hs, hu.1]
    have hEN_t_prod : ∫ ω, truncPow2m m N (M' t ω) ∂P =
        ∫ p : ℝ≥0 × Ω, (1 / 2 : ℝ) * truncPow2mD2 m N (M' p.1 p.2) * (H p.1 p.2) ^ 2
          ∂((nnvolume.restrict (Ioc s t)).prod P) := by
      rw [hEN_eq t le_rfl]
      have hIic_t_int : IntegrableOn
          (fun u ↦ ∫ ω, (1 / 2 : ℝ) * truncPow2mD2 m N (M' u ω) * (Hs u ω) ^ 2 ∂P)
          (Iic t) nnvolume := (hdrift_prod t le_rfl).integral_prod_left
      rw [(Iic_union_Ioc_eq_Iic hst).symm, setIntegral_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc (hIic_t_int.mono_set (Iic_subset_Iic.mpr hst))
        (hIic_t_int.mono_set Ioc_subset_Iic_self)]
      have hzero_left : ∫ u in Iic s,
          (∫ ω, (1 / 2 : ℝ) * truncPow2mD2 m N (M' u ω) * (Hs u ω) ^ 2 ∂P) ∂nnvolume = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          have hns : ¬ s < u := not_lt.mpr hu
          simp [Hs, hns]
      have hcongr_ioc : ∫ u in Ioc s t,
          (∫ ω, (1 / 2 : ℝ) * truncPow2mD2 m N (M' u ω) * (Hs u ω) ^ 2 ∂P) ∂nnvolume =
          ∫ u in Ioc s t,
          (∫ ω, (1 / 2 : ℝ) * truncPow2mD2 m N (M' u ω) * (H u ω) ^ 2 ∂P) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [Hs, hu.1]
      rw [hzero_left, zero_add, hcongr_ioc, ← integral_prod _ hdrift_Ioc]
    refine ⟨hint_GN t, ?_⟩
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rw [hEN_t_prod, Ioc_self, Measure.restrict_empty, Measure.zero_prod, integral_zero_measure]
      exact hBnd_nn
    · rcases eq_or_lt_of_le hm with rfl | hm_gt1
      · have hBnd1 : Bnd = ∫ p : ℝ≥0 × Ω, (H p.1 p.2) ^ (2 * 1)
            ∂((nnvolume.restrict (Ioc s t)).prod P) := by
          rw [integral_prod _ hInt]; dsimp only [Bnd]; norm_num
        rw [hEN_t_prod, hBnd1]
        refine integral_mono hdrift_Ioc hInt fun p ↦ ?_
        have h2 : truncPow2mD2 1 N (M' p.1 p.2) ≤ 2 := by
          have := hd2_le (M' p.1 p.2); norm_num at this; exact this
        have hsq_nn : 0 ≤ (H p.1 p.2) ^ 2 := sq_nonneg _
        simpa only [mul_one] using show (1 / 2 : ℝ) * truncPow2mD2 1 N (M' p.1 p.2) *
          (H p.1 p.2) ^ 2 ≤ (H p.1 p.2) ^ 2 by nlinarith
      · set EN : ℝ := ∫ ω, truncPow2m m N (M' t ω) ∂P
        set μ : Measure (ℝ≥0 × Ω) := (nnvolume.restrict (Ioc s t)).prod P
        set Δ : ℝ := (t : ℝ) - (s : ℝ)
        set c : ℝ := (m * (2 * m - 1) : ℝ)
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_trans Nat.zero_lt_one hm_gt1)
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (1 : ℝ) < m := by exact_mod_cast hm_gt1
          linarith
        have hc_pos : 0 < c := by
          have : (1 : ℝ) < m := by exact_mod_cast hm_gt1
          nlinarith
        have hΔ_pos : 0 < Δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
        have hGN_prod_int : Integrable (fun p : ℝ≥0 × Ω ↦ truncPow2m m N (M' p.1 p.2)) μ := by
          have haesm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ truncPow2m m N (M' p.1 p.2)) μ :=
            hc2.continuous.comp_aestronglyMeasurable
              ((hM'_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (μ := μ))
          refine (integrable_prod_iff haesm).mpr ⟨.of_forall fun u ↦ hint_GN u, ?_⟩
          have : IsFiniteMeasure (nnvolume.restrict (Ioc s t)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact nnvolume_Ioc_lt_top s t⟩
          refine (integrable_const EN).mono' haesm.norm.integral_prod_right' ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hnorm_eq : ∫ ω, ‖truncPow2m m N (M' u ω)‖ ∂P =
              ∫ ω, truncPow2m m N (M' u ω) ∂P :=
            integral_congr_ae (.of_forall fun ω ↦ Real.norm_of_nonneg (hgnn _))
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq]
          exact hEN_le_t u hu.2
        have hA_le : ∫ p, truncPow2m m N (M' p.1 p.2) ∂μ ≤ Δ * EN := by
          rw [integral_prod _ hGN_prod_int]
          have hconst : ∫ _ in Ioc s t, EN ∂nnvolume = Δ * EN := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc_toReal hst]
          rw [← hconst]
          exact setIntegral_mono_on hGN_prod_int.integral_prod_left
            (integrableOn_const (nnvolume_Ioc_lt_top s t).ne) measurableSet_Ioc
            fun u hu ↦ hEN_le_t u hu.2
        have hpw : ∀ p : ℝ≥0 × Ω,
            (1 / 2 : ℝ) * truncPow2mD2 m N (M' p.1 p.2) * (H p.1 p.2) ^ 2 ≤
              (((m : ℝ) - 1) / ((m : ℝ) * Δ)) * truncPow2m m N (M' p.1 p.2) +
                (c ^ m * Δ ^ (m - 1) / (m : ℝ)) * (H p.1 p.2) ^ (2 * m) := fun p ↦ by
          set gval : ℝ := truncPow2m m N (M' p.1 p.2)
          have hgval_nn : 0 ≤ gval := hgnn _
          have h1 : (1 / 2 : ℝ) * truncPow2mD2 m N (M' p.1 p.2) * (H p.1 p.2) ^ 2 ≤
              c * (gval ^ (((m : ℝ) - 1) / m) * (H p.1 p.2) ^ 2) := by
            have hhalf : (1 / 2 : ℝ) * (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) = c := by
              dsimp only [c]; ring
            calc (1 / 2 : ℝ) * truncPow2mD2 m N (M' p.1 p.2) * (H p.1 p.2) ^ 2
                ≤ (1 / 2 : ℝ) * ((2 * m * (2 * m - 1) : ℝ) * gval ^ (((m : ℝ) - 1) / m)) *
                    (H p.1 p.2) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hd2_le (M' p.1 p.2)) (by positivity)) (sq_nonneg _)
              _ = c * (gval ^ (((m : ℝ) - 1) / m) * (H p.1 p.2) ^ 2) := by
                  rw [← mul_assoc, hhalf, mul_assoc]
          set w1 : ℝ := ((m : ℝ) - 1) / m
          set w2 : ℝ := 1 / (m : ℝ)
          set X : ℝ := gval / (c * Δ)
          set Y : ℝ := (c * Δ) ^ (m - 1) * (H p.1 p.2) ^ (2 * m)
          have hamgm := Real.geom_mean_le_arith_mean2_weighted
            (w₁ := w1) (w₂ := w2) (p₁ := X) (p₂ := Y)
            (div_nonneg hm1_pos.le hm_pos.le) (div_nonneg zero_le_one hm_pos.le)
            (div_nonneg hgval_nn (mul_pos hc_pos hΔ_pos).le)
            (mul_nonneg (pow_nonneg (mul_pos hc_pos hΔ_pos).le _) ((even_two_mul m).pow_nonneg _))
            (by dsimp only [w1, w2]; field_simp [hm_pos.ne']; ring)
          have hprod_eq : X ^ w1 * Y ^ w2 = gval ^ w1 * (H p.1 p.2) ^ 2 := by
            have hcΔ_pos : 0 < c * Δ := mul_pos hc_pos hΔ_pos
            rw [Real.div_rpow hgval_nn hcΔ_pos.le,
              Real.mul_rpow (pow_nonneg hcΔ_pos.le _) ((even_two_mul m).pow_nonneg _),
              ← Real.rpow_natCast (c * Δ) (m - 1), ← Real.rpow_mul hcΔ_pos.le,
              show ((m - 1 : ℕ) : ℝ) * w2 = w1 by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; dsimp only [w1, w2]; ring]
            have hH_rpow : ((H p.1 p.2) ^ (2 * m)) ^ w2 = (H p.1 p.2) ^ 2 := by
              rw [show (H p.1 p.2) ^ (2 * m) = ((H p.1 p.2) ^ 2) ^ m by rw [← pow_mul],
                ← Real.rpow_natCast ((H p.1 p.2) ^ 2) m, ← Real.rpow_mul (sq_nonneg _),
                show (m : ℝ) * w2 = 1 by dsimp only [w2]; field_simp [hm_pos.ne'],
                Real.rpow_one]
            rw [hH_rpow]
            have hne : (c * Δ) ^ w1 ≠ 0 := (Real.rpow_pos_of_pos hcΔ_pos w1).ne'
            field_simp [hne]
          rw [hprod_eq] at hamgm
          calc (1 / 2 : ℝ) * truncPow2mD2 m N (M' p.1 p.2) * (H p.1 p.2) ^ 2
              ≤ c * (gval ^ w1 * (H p.1 p.2) ^ 2) := h1
            _ ≤ c * (w1 * X + w2 * Y) := mul_le_mul_of_nonneg_left hamgm hc_pos.le
            _ = (((m : ℝ) - 1) / ((m : ℝ) * Δ)) * gval +
                  (c ^ m * Δ ^ (m - 1) / (m : ℝ)) * (H p.1 p.2) ^ (2 * m) := by
                have hc_pow : c * c ^ (m - 1) = c ^ m := by
                  conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
                dsimp only [w1, w2, X, Y]; rw [mul_pow]
                have hne : c ≠ 0 := hc_pos.ne'
                have hΔne : Δ ≠ 0 := hΔ_pos.ne'
                have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'
                field_simp [hne, hΔne, hmne]
                rw [show c * Δ * c ^ (m - 1) * Δ ^ (m - 1) * H p.1 p.2 ^ (2 * m) =
                    (c * c ^ (m - 1)) * (Δ * Δ ^ (m - 1) * H p.1 p.2 ^ (2 * m)) by ring, hc_pow]
                ring
        have hstep := integral_mono hdrift_Ioc
          ((hGN_prod_int.const_mul _).add (hInt.const_mul _)) hpw
        rw [← hEN_t_prod, integral_add' (hGN_prod_int.const_mul _) (hInt.const_mul _),
          integral_const_mul, integral_const_mul, integral_prod _ hInt] at hstep
        have h1 : (((m : ℝ) - 1) / ((m : ℝ) * Δ)) * ∫ p, truncPow2m m N (M' p.1 p.2) ∂μ ≤
            (((m : ℝ) - 1) / (m : ℝ)) * EN :=
          (mul_le_mul_of_nonneg_left hA_le
            (div_nonneg hm1_pos.le (mul_pos hm_pos hΔ_pos).le)).trans_eq
            (by field_simp [hm_pos.ne', hΔ_pos.ne'])
        have h2 : EN / (m : ℝ) ≤ Bnd / (m : ℝ) := by
          have hBnd_eq : (c ^ m * Δ ^ (m - 1) / (m : ℝ)) *
              ∫ u in Ioc s t, (∫ ω, (H u ω) ^ (2 * m) ∂P) ∂nnvolume = Bnd / (m : ℝ) := by
            dsimp only [Bnd, c, Δ]; ring
          have hEN_eq' : EN - (((m : ℝ) - 1) / (m : ℝ)) * EN = EN / (m : ℝ) := by
            field_simp [hm_pos.ne']; ring
          linarith
        exact (div_le_div_iff_of_pos_right hm_pos).mp h2
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((M' t ω) ^ (2 * m)) ∂P ≤ ENNReal.ofReal Bnd := by
    have hsup_eq : (fun ω ↦ ENNReal.ofReal ((M' t ω) ^ (2 * m))) =
        fun ω ↦ ⨆ N : ℕ, ENNReal.ofReal (truncPow2m m N (M' t ω)) :=
      funext fun ω ↦ (iSup_ofReal_truncPow2m hm (M' t ω)).symm
    have hmeas_N (N : ℕ) : Measurable (fun ω ↦ ENNReal.ofReal (truncPow2m m N (M' t ω))) :=
      ((contDiff_truncPow2m m N).1.continuous.measurable.comp
        ((hM'_pred.stronglyAdapted t).mono (ℱ.le t)).measurable).ennreal_ofReal
    rw [hsup_eq, lintegral_iSup hmeas_N
      (fun N₁ N₂ h12 ω ↦ ENNReal.ofReal_le_ofReal (truncPow2m_mono_nat m (M' t ω) h12))]
    refine iSup_le fun N ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hGN_bound N).1
      (.of_forall fun ω ↦ (truncPow2m_props hm N).2.1 _)]
    exact ENNReal.ofReal_le_ofReal (hGN_bound N).2
  have hM'_int : Integrable (fun ω ↦ (M' t ω) ^ (2 * m)) P :=
    ⟨(((hM'_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable).pow (2 * m),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ (even_two_mul m).pow_nonneg _)).mpr
        (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hM'_bound : ∫ ω, (M' t ω) ^ (2 * m) ∂P ≤ Bnd := by
    rwa [← ENNReal.ofReal_le_ofReal_iff hBnd_nn,
      ofReal_integral_eq_lintegral_ofReal hM'_int (.of_forall fun ω ↦
        (even_two_mul m).pow_nonneg _)]
  have hpow_ae : (fun ω ↦ (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ (2 * m)) =ᵐ[P]
      fun ω ↦ (M' t ω) ^ (2 * m) :=
    hsub_ae.mono fun ω hω ↦ congrArg (· ^ (2 * m)) hω
  exact ⟨hM'_int.congr hpow_ae.symm, (integral_congr_ae hpow_ae).trans_le hM'_bound⟩

/-! ### 2. Continuous-Time `L^{2m}` Doob Maximal Inequality -/

private def dyadicTime' (T : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k

private lemma dyadicTime'_mono (T : ℝ≥0) (k : ℕ) : Monotone (dyadicTime' T k) :=
  fun _ _ hij ↦ by dsimp [dyadicTime']; gcongr

private lemma dyadicTime'_le (T : ℝ≥0) (k j : ℕ) : dyadicTime' T k j ≤ T := by
  dsimp [dyadicTime']; rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) T

private lemma dyadicTime'_last (T : ℝ≥0) (k : ℕ) : dyadicTime' T k (2 ^ k) = T := by
  dsimp [dyadicTime']
  rw [min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

private lemma dyadicTime'_step (T : ℝ≥0) (k j : ℕ) :
    dyadicTime' T k j = dyadicTime' T (k + 1) (2 * j) := by
  dsimp [dyadicTime']
  rw [pow_succ', Nat.mul_min_mul_left, Nat.cast_mul, Nat.cast_ofNat, pow_succ']; field_simp

private lemma sSup_image_Icc_eq_iSup_partialSups' {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    sSup (f '' Set.Icc 0 T) = ⨆ k : ℕ, partialSups (fun j ↦ f (dyadicTime' T k j)) (2 ^ k) := by
  have hbdd : BddAbove (f '' Icc 0 T) := (isCompact_Icc.image hf).bddAbove
  have hle (k j : ℕ) : f (dyadicTime' T k j) ≤ sSup (f '' Icc 0 T) :=
    le_csSup hbdd ⟨dyadicTime' T k j, ⟨zero_le, dyadicTime'_le T k j⟩, rfl⟩
  have hbdd_k : BddAbove
      (range fun k : ℕ ↦ partialSups (fun j ↦ f (dyadicTime' T k j)) (2 ^ k)) := by
    refine ⟨sSup (f '' Icc 0 T), ?_⟩
    rintro _ ⟨k, rfl⟩; dsimp only; rw [partialSups_apply]
    exact Finset.sup'_le _ _ fun j _ ↦ hle k j
  apply le_antisymm
  · refine csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let t_real : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩⟩
    have hcont : Continuous (fun x : Set.Icc (0 : ℝ) T ↦ f ⟨x.1, x.2.1⟩) :=
      hf.comp (Continuous.subtype_mk continuous_subtype_val _)
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
    obtain ⟨x, hdist, hx_mem⟩ :=
      Metric.dense_iff.mp (dense_iUnion_range_dyadicPoint T.coe_nonneg) t_real δ hδ
    obtain ⟨k, j, rfl⟩ := Set.mem_iUnion.mp hx_mem
    have hx_eq : (⟨(dyadicPoint T.coe_nonneg k j).1, (dyadicPoint T.coe_nonneg k j).2.1⟩ : ℝ≥0) =
        dyadicTime' T k j := by
      ext; dsimp [dyadicTime']; rw [min_eq_left (Nat.le_of_lt_succ j.isLt)]; push_cast
      simp [coe_dyadicPoint, mul_div_assoc]
    have hlt : |f (dyadicTime' T k j) - f t| < ε := by
      simpa only [Real.dist_eq, hx_eq, show (⟨t_real.1, t_real.2.1⟩ : ℝ≥0) = t by ext; rfl]
        using hclose (Metric.mem_ball.mp hdist)
    have hfj : f (dyadicTime' T k j) ≤
        ⨆ m : ℕ, partialSups (fun i ↦ f (dyadicTime' T m i)) (2 ^ m) := by
      refine le_trans ?_ (le_ciSup hbdd_k k)
      rw [partialSups_apply]
      exact Finset.le_sup' (f := fun i ↦ f (dyadicTime' T k i))
        (Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt))
    linarith [(abs_lt.mp hlt).1]
  · refine ciSup_le fun k ↦ ?_
    rw [partialSups_apply]; exact Finset.sup'_le _ _ fun j _ ↦ hle k j

private lemma partialSups_meas_and_memLp' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → Ω → ℝ} {p : ℝ≥0∞} (hg_meas : ∀ j, StronglyMeasurable (g j))
    (n : ℕ) (hg_lp : ∀ j ≤ n, MemLp (g j) p P) :
    StronglyMeasurable (partialSups g n) ∧ MemLp (partialSups g n) p P := by
  rw [partialSups_apply]
  exact ⟨Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ hg_meas j,
    Finset.sup'_induction _ _ (p := fun h ↦ MemLp h p P) (fun _ hf _ hg ↦ hf.sup hg)
      fun j hj ↦ hg_lp j (Finset.mem_Iic.mp hj)⟩

private lemma aestronglyMeasurable_sSup_Icc_of_ae_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hf_aem : ∀ r ≤ T, AEStronglyMeasurable (f r) P)
    (hf_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ f (min r T) ω)) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun r ↦ f r ω) '' Set.Icc 0 T)) P := by
  let Sk (k : ℕ) : Ω → ℝ := partialSups (fun j ↦ f (dyadicTime' T k j)) (2 ^ k)
  have hSk_aem (k : ℕ) : AEStronglyMeasurable (Sk k) P := by
    dsimp only [Sk]; rw [partialSups_apply]
    exact Finset.sup'_induction (p := fun h ↦ AEStronglyMeasurable h P) _ _
      (fun _ h1 _ h2 ↦ h1.sup h2) fun j _ ↦ hf_aem _ (dyadicTime'_le T k j)
  refine aestronglyMeasurable_of_tendsto_ae atTop hSk_aem ?_
  filter_upwards [hf_cont] with ω hω
  have hSk_eval (k : ℕ) : Sk k ω = partialSups (fun j ↦ f (dyadicTime' T k j) ω) (2 ^ k) :=
    Pi.partialSups_apply (fun j ↦ f (dyadicTime' T k j)) (2 ^ k) ω
  have hmono : Monotone (fun k ↦ Sk k ω) := monotone_nat_of_le_succ fun k ↦ by
    rw [hSk_eval k, hSk_eval (k + 1), partialSups_apply, partialSups_apply]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rw [dyadicTime'_step T k j]
    exact Finset.le_sup' (f := fun i ↦ f (dyadicTime' T (k + 1) i) ω)
      (by simp only [Finset.mem_Iic, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)
  have hS_eq : sSup ((fun r ↦ f r ω) '' Icc 0 T) =
      sSup ((fun r ↦ f (min r T) ω) '' Icc 0 T) := by
    congr 1; ext y; simp only [mem_image]
    exact exists_congr fun r ↦ and_congr_right fun hr ↦ by rw [min_eq_left hr.2]
  have hSk_min (k : ℕ) :
      Sk k ω = partialSups (fun j ↦ f (min (dyadicTime' T k j) T) ω) (2 ^ k) := by
    have heq : (fun j ↦ f (dyadicTime' T k j) ω) =
        fun j ↦ f (min (dyadicTime' T k j) T) ω :=
      funext fun j ↦ by rw [min_eq_left (dyadicTime'_le T k j)]
    rw [hSk_eval k, heq]
  have hsup_eq : sSup ((fun r ↦ f r ω) '' Icc 0 T) = ⨆ k : ℕ, Sk k ω := by
    rw [hS_eq, sSup_image_Icc_eq_iSup_partialSups' hω T]
    exact iSup_congr fun k ↦ (hSk_min k).symm
  have hbdd : BddAbove (range fun k ↦ Sk k ω) := by
    refine ⟨sSup ((fun r ↦ f r ω) '' Icc 0 T), ?_⟩
    rintro _ ⟨k, rfl⟩; dsimp only; rw [hSk_min k, partialSups_apply]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [hS_eq]
    exact le_csSup (isCompact_Icc.image hω).bddAbove
      ⟨dyadicTime' T k j, ⟨zero_le, dyadicTime'_le T k j⟩, rfl⟩
  rw [hsup_eq]; exact tendsto_atTop_ciSup hmono hbdd

/-- **Continuous-time `L^{2m}` Doob maximal inequality** (`1 ≤ m`) for an a.s. continuous real
martingale on `[0, T]`:
`E[(sup_{t ∈ [0, T]} |M_t|)^{2m}] ≤ (2m / (2m - 1))^{2m} E[M_T^{2m}]`. -/
theorem integral_pow_two_mul_sSup_abs_Icc_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    {m : ℕ} (hm : 1 ≤ m) (T : ℝ≥0)
    (hMT : Integrable (fun ω ↦ (M T ω) ^ (2 * m)) P) :
    Integrable (fun ω ↦ (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ (2 * m)) P ∧
      ∫ ω, (sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)) ^ (2 * m) ∂P ≤
        ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * ∫ ω, (M T ω) ^ (2 * m) ∂P := by
  set p : ℝ := (2 * m : ℝ)
  have hpeq : p = ((2 * m : ℕ) : ℝ) := by dsimp only [p]; push_cast; rfl
  have hp_gt1 : 1 < p := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [p]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt1
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have h1_le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_gt1.le
  have hMT_memLp : MemLp (fun ω ↦ |M T ω|) (ENNReal.ofReal p) P := by
    have haesm : AEStronglyMeasurable (fun ω ↦ |M T ω|) P :=
      ((hM.stronglyAdapted T).mono (ℱ.le T)).norm.aestronglyMeasurable
    refine (integrable_norm_rpow_iff haesm hp_ne_zero hp_ne_top).mp ?_
    refine hMT.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs, abs_abs, hpeq, Real.rpow_natCast,
      (even_two_mul m).pow_abs]
  let mGrid (k : ℕ) : ℕ := 2 ^ k
  let g (k j : ℕ) (ω : Ω) : ℝ := |M (dyadicTime' T k j) ω|
  let S (k : ℕ) : Ω → ℝ := partialSups (g k) (mGrid k)
  let 𝒢 (k : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j ↦ ℱ (dyadicTime' T k j), fun _ _ hij ↦ ℱ.mono (dyadicTime'_mono T k hij),
      fun _ ↦ ℱ.le _⟩
  have hMk (k : ℕ) : Martingale (fun j ↦ M (dyadicTime' T k j)) (𝒢 k) P :=
    ⟨fun _ ↦ hM.stronglyAdapted _, fun _ _ hij ↦ hM.condExp_ae_eq (dyadicTime'_mono T k hij)⟩
  have hSubk (k : ℕ) : Submartingale (g k) (𝒢 k) P := by
    simpa only [g, Real.norm_eq_abs] using (hMk k).norm
  have hSk_eval (k : ℕ) (ω : Ω) : S k ω = partialSups (fun j ↦ g k j ω) (mGrid k) :=
    Pi.partialSups_apply (g k) (mGrid k) ω
  have hSk_nn (k : ℕ) (ω : Ω) : 0 ≤ S k ω := by
    rw [hSk_eval]; exact (abs_nonneg _).trans (le_partialSups (fun j ↦ g k j ω) (mGrid k))
  have hSk_props (k : ℕ) : StronglyMeasurable (S k) ∧ MemLp (S k) (ENNReal.ofReal p) P :=
    partialSups_meas_and_memLp'
      (fun j ↦ ((hM.stronglyAdapted (dyadicTime' T k j)).mono (ℱ.le _)).norm) (mGrid k)
      (fun _ hj ↦ (hSubk k).memLp_of_le hj (.of_forall fun _ ↦ abs_nonneg _) h1_le_p
        (by simpa only [g, mGrid, dyadicTime'_last] using hMT_memLp))
  have hSk_int (k : ℕ) : Integrable (fun ω ↦ S k ω ^ (2 * m)) P := by
    have h1 := (hSk_props k).2.integrable_norm_rpow hp_ne_zero hp_ne_top
    refine h1.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp_pos.le, Real.norm_of_nonneg (hSk_nn k ω), hpeq, Real.rpow_natCast]
  have hSk_bound (k : ℕ) :
      ∫ ω, S k ω ^ (2 * m) ∂P ≤ ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) *
        ∫ ω, (M T ω) ^ (2 * m) ∂P := by
    have hdoob := (hSubk k).integral_rpow_partialSups_le_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) (mGrid k) (.of_forall fun _ ↦ abs_nonneg _) hp_gt1
      (by simpa only [g, mGrid, dyadicTime'_last] using hMT_memLp)
    have hL : ∫ ω, partialSups (g k) (mGrid k) ω ^ p ∂P = ∫ ω, S k ω ^ (2 * m) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by
        change S k ω ^ p = S k ω ^ (2 * m); rw [hpeq, Real.rpow_natCast])
    have hR : ∫ ω, g k (mGrid k) ω ^ p ∂P = ∫ ω, (M T ω) ^ (2 * m) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by
        change |M (dyadicTime' T k (2 ^ k)) ω| ^ p = (M T ω) ^ (2 * m)
        rw [dyadicTime'_last, hpeq, Real.rpow_natCast, (even_two_mul m).pow_abs])
    have hC : (p / (p - 1)) ^ p = ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) := by
      rw [hpeq, Real.rpow_natCast]; push_cast; rfl
    rwa [hL, hR, hC] at hdoob
  have hSk_mono (ω : Ω) : Monotone (fun k ↦ S k ω) := monotone_nat_of_le_succ fun k ↦ by
    rw [hSk_eval k ω, hSk_eval (k + 1) ω, partialSups_apply, partialSups_apply]
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    dsimp only [g]; rw [dyadicTime'_step T k j]
    exact Finset.le_sup' (f := fun i ↦ |M (dyadicTime' T (k + 1) i) ω|)
      (by simp only [Finset.mem_Iic, mGrid, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)
  let S_lim (ω : Ω) : ℝ := sSup ((fun t ↦ |M t ω|) '' Icc 0 T)
  have hae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ S k ω) atTop (𝓝 (S_lim ω)) := by
    filter_upwards [hc] with ω hω
    have heq (k : ℕ) : S k ω = partialSups (fun j ↦ |M (dyadicTime' T k j) ω|) (2 ^ k) :=
      hSk_eval k ω
    have hbdd_k : BddAbove (range fun k ↦ S k ω) := by
      refine ⟨S_lim ω, ?_⟩
      rintro _ ⟨k, rfl⟩; dsimp only; rw [heq k, partialSups_apply]
      exact Finset.sup'_le _ _ fun j _ ↦ le_csSup (isCompact_Icc.image hω.abs).bddAbove
        ⟨dyadicTime' T k j, ⟨zero_le, dyadicTime'_le T k j⟩, rfl⟩
    rw [show S_lim ω = ⨆ k : ℕ, S k ω by
      simp_rw [heq]; exact sSup_image_Icc_eq_iSup_partialSups' hω.abs T]
    exact tendsto_atTop_ciSup (hSk_mono ω) hbdd_k
  have hS_aem : AEStronglyMeasurable S_lim P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hSk_props k).1.aestronglyMeasurable)
      hae_tendsto
  have hBnd_nn : 0 ≤ ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * ∫ ω, (M T ω) ^ (2 * m) ∂P := by
    refine mul_nonneg (pow_nonneg (div_nonneg (by positivity) ?_) _)
      (integral_nonneg fun ω ↦ (even_two_mul m).pow_nonneg _)
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (S_lim ω ^ (2 * m)) ∂P ≤
      ENNReal.ofReal (((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * ∫ ω, (M T ω) ^ (2 * m) ∂P) := by
    have hae_pow : (fun ω ↦ ENNReal.ofReal (S_lim ω ^ (2 * m))) =ᵐ[P]
        fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (S k ω ^ (2 * m)) :=
      hae_tendsto.mono fun ω hω ↦ tendsto_nhds_unique
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.pow (2 * m)))
        (tendsto_atTop_iSup fun i j hij ↦ ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (hSk_nn i ω) (hSk_mono ω hij) (2 * m)))
    rw [lintegral_congr_ae hae_pow, lintegral_iSup
      (fun k ↦ ((hSk_props k).1.measurable.pow_const (2 * m)).ennreal_ofReal)
      (fun i j hij ω ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (hSk_nn i ω) (hSk_mono ω hij) (2 * m)))]
    exact iSup_le fun k ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hSk_int k)
        (.of_forall fun _ ↦ (even_two_mul m).pow_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hSk_bound k)
  have hint_pow : Integrable (fun ω ↦ S_lim ω ^ (2 * m)) P :=
    ⟨hS_aem.pow (2 * m), (hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ (even_two_mul m).pow_nonneg _)).mpr
      (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint_pow, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff hBnd_nn,
    ofReal_integral_eq_lintegral_ofReal hint_pow (.of_forall fun _ ↦ (even_two_mul m).pow_nonneg _)]

/-- **Continuous-time `L^{2m}` maximal inequality for a 1D Brownian Itô integral**:
`E[(sup_{t ∈ [0, T]} |∫_0^t H_u dW_u|)^{2m}] ≤ (2m / (2m - 1))^{2m} (m (2m - 1))^m T^{m - 1}
∫_0^T E[H_u^{2m}] du`. -/
theorem integral_pow_two_mul_sSup_abs_itoIntegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {m : ℕ} (hm : 1 ≤ m) (T : ℝ≥0)
    (hInt : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ (2 * m))
      ((nnvolume.restrict (Ioc 0 T)).prod P)) :
    Integrable (fun ω ↦
        (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ (2 * m)) P ∧
      ∫ ω, (sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 T)) ^ (2 * m) ∂P ≤
        ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) *
          (m * (2 * m - 1) : ℝ) ^ m * (T : ℝ) ^ (m - 1) *
            ∫ u in Ioc 0 T, (∫ ω, (H u ω) ^ (2 * m) ∂P) ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hsub_int, hsub_le⟩ := integral_pow_two_mul_itoIntegral_sub_le hW hc hH hm zero_le hInt
  have hae_eq : (fun ω ↦ (hW.itoIntegral H T ω - hW.itoIntegral H 0 ω) ^ (2 * m)) =ᵐ[P]
      fun ω ↦ (hW.itoIntegral H T ω) ^ (2 * m) :=
    (hW.itoIntegral_zero_ae_eq hc hH).mono fun ω hω ↦ by
      dsimp only; rw [show hW.itoIntegral H 0 ω = 0 from hω, sub_zero]
  have hMT_int : Integrable (fun ω ↦ (hW.itoIntegral H T ω) ^ (2 * m)) P :=
    hsub_int.congr hae_eq
  have hMT_le : ∫ ω, (hW.itoIntegral H T ω) ^ (2 * m) ∂P ≤
      (m * (2 * m - 1) : ℝ) ^ m * (T : ℝ) ^ (m - 1) *
        ∫ u in Ioc 0 T, (∫ ω, (H u ω) ^ (2 * m) ∂P) ∂nnvolume := by
    rw [← integral_congr_ae hae_eq]
    simpa only [NNReal.coe_zero, sub_zero] using hsub_le
  obtain ⟨hsup_int, hsup_le⟩ := integral_pow_two_mul_sSup_abs_Icc_le
    (hW.martingale_itoIntegral hc hH) (hW.ae_continuous_itoIntegral hc hH) hm T hMT_int
  refine ⟨hsup_int, hsup_le.trans ?_⟩
  have hC_nn : 0 ≤ ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) := by
    refine pow_nonneg (div_nonneg (by positivity) ?_) _
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  calc ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * ∫ ω, (hW.itoIntegral H T ω) ^ (2 * m) ∂P
      ≤ ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) *
          ((m * (2 * m - 1) : ℝ) ^ m * (T : ℝ) ^ (m - 1) *
            ∫ u in Ioc 0 T, (∫ ω, (H u ω) ^ (2 * m) ∂P) ∂nnvolume) :=
        mul_le_mul_of_nonneg_left hMT_le hC_nn
    _ = ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) *
          (m * (2 * m - 1) : ℝ) ^ m * (T : ℝ) ^ (m - 1) *
            ∫ u in Ioc 0 T, (∫ ω, (H u ω) ^ (2 * m) ∂P) ∂nnvolume := by ring

/-! ### 3. Matrix-Valued Running-Maximum `L^{2m}` Integral Inequalities -/

private lemma finset_sum_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ s, f i) ^ n ≤ (s.card : ℝ) ^ (n - 1) * ∑ i ∈ s, (f i) ^ n := by
  by_cases hs : s.Nonempty
  · have hc_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
    have hconv := (convexOn_pow n).map_sum_le
      (t := s) (w := fun _ ↦ (1 : ℝ) / (s.card : ℝ)) (p := f)
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hc_pos.ne'])
      (fun i hi ↦ hf i hi)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    rw [mul_pow, one_div, inv_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hc_pos.le n)
    have hL : (s.card : ℝ) ^ n * (((s.card : ℝ) ^ n)⁻¹ * (∑ i ∈ s, f i) ^ n) =
        (∑ i ∈ s, f i) ^ n := by field_simp [hc_pos.ne']
    have hR : (s.card : ℝ) ^ n * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ^ n) =
        (s.card : ℝ) ^ (n - 1) * ∑ i ∈ s, f i ^ n := by
      have h1 : (s.card : ℝ) ^ n * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        field_simp [hc_pos.ne']
      rw [← mul_assoc, h1]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp [zero_pow (by omega : n ≠ 0)]

private lemma sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ s, (f i) ^ n ≤ (∑ i ∈ s, f i) ^ n := by
  by_cases hS : ∑ i ∈ s, f i = 0
  · have hzero : ∀ i ∈ s, f i = 0 := fun i hi ↦
      le_antisymm ((Finset.single_le_sum hf hi).trans_eq hS) (hf i hi)
    rw [hS, zero_pow (by omega : n ≠ 0), Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, zero_pow (by omega : n ≠ 0)]]
  · calc ∑ i ∈ s, (f i) ^ n
        ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ (n - 1) := Finset.sum_le_sum fun i hi ↦ by
            calc (f i) ^ n = f i * (f i) ^ (n - 1) := by
                  conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
              _ ≤ f i * (∑ j ∈ s, f j) ^ (n - 1) :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (hf i hi) (Finset.single_le_sum hf hi) (n - 1)) (hf i hi)
      _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ = (∑ i ∈ s, f i) ^ n := by
          conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]

private lemma entry_norm_le_matrixFrobNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    ‖A a b‖ ≤ Matrix.matrixFrobNorm A := by
  refine (sq_le_sq₀ (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [Matrix.matrixFrobNorm_sq]
  exact (Finset.single_le_sum (f := fun j ↦ ‖A a j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j : Fin d, ‖A i j‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))

private lemma aestronglyMeasurable_matrixFrobNorm_of_entries
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {F : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ a b : Fin d, AEStronglyMeasurable (fun ω ↦ F ω a b) P) :
    AEStronglyMeasurable (fun ω ↦ Matrix.matrixFrobNorm (F ω)) P := by
  have heq : (fun ω ↦ Matrix.matrixFrobNorm (F ω)) =
      fun ω ↦ Real.sqrt (∑ a : Fin d, ∑ b : Fin d, ‖F ω a b‖ ^ 2) := by
    ext ω; rw [Matrix.matrixFrobNorm_def]
  rw [heq]; refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → Ω → ℝ),
      (∀ i ∈ s, AEStronglyMeasurable (g i) P) →
      AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, g i ω) P := fun s g hg ↦
    (Finset.sum_induction g (fun h ↦ AEStronglyMeasurable h P)
      (fun _ _ h1 h2 ↦ h1.add h2) aestronglyMeasurable_const hg).congr
      (.of_forall fun ω ↦ Finset.sum_apply ω s g)
  exact hsum Finset.univ (fun a ω ↦ ∑ b : Fin d, ‖F ω a b‖ ^ 2) fun a _ ↦
    hsum Finset.univ (fun b ω ↦ ‖F ω a b‖ ^ 2) fun b _ ↦ ((hF a b).norm).pow 2

private lemma matrixFrobNorm_matTimeIntegral_le {d : ℕ}
    {M : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} {r : ℝ≥0}
    (hM_int : IntegrableOn (fun u ↦ Matrix.matrixFrobNorm (M u)) (Iic r) nnvolume)
    (hM_entry : ∀ a b : Fin d, IntegrableOn (fun u ↦ M u a b) (Iic r) nnvolume) :
    Matrix.matrixFrobNorm (matTimeIntegral M r) ≤
      ∫ u in Iic r, Matrix.matrixFrobNorm (M u) ∂nnvolume := by
  set Δ := matTimeIntegral M r
  rcases (Matrix.matrixFrobNorm_nonneg Δ).eq_or_lt with h0 | hpos
  · rw [← h0]; exact integral_nonneg fun _ ↦ Matrix.matrixFrobNorm_nonneg _
  · have hsq : Matrix.matrixFrobNorm Δ ^ 2 =
        ∫ u in Iic r, (∑ a : Fin d, ∑ b : Fin d, Δ a b * M u a b) ∂nnvolume := by
      rw [Matrix.matrixFrobNorm_sq]
      have h1 (a b : Fin d) : ‖Δ a b‖ ^ 2 = ∫ u in Iic r, Δ a b * M u a b ∂nnvolume := by
        rw [Real.norm_eq_abs, sq_abs, sq, integral_const_mul, ← matTimeIntegral_apply]
      simp_rw [h1]
      rw [integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hM_entry a b).const_mul (Δ a b)]
      exact Finset.sum_congr rfl fun a _ ↦
        (integral_finsetSum Finset.univ fun b _ ↦ (hM_entry a b).const_mul (Δ a b)).symm
    have hcs (u : ℝ≥0) : ∑ a : Fin d, ∑ b : Fin d, Δ a b * M u a b ≤
        Matrix.matrixFrobNorm Δ * Matrix.matrixFrobNorm (M u) := by
      have h1 : ∑ a : Fin d, ∑ b : Fin d, Δ a b * M u a b ≤
          ∑ p : Fin d × Fin d, |Δ p.1 p.2| * |M u p.1 p.2| := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          (le_abs_self _).trans_eq (abs_mul _ _)
      refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun p : Fin d × Fin d ↦ |Δ p.1 p.2|) (fun p : Fin d × Fin d ↦ |M u p.1 p.2|)).trans_eq ?_)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [← Real.norm_eq_abs]; rw [← Matrix.matrixFrobNorm_def, ← Matrix.matrixFrobNorm_def]
    have hle := integral_mono
      (integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hM_entry a b).const_mul (Δ a b))
      (hM_int.const_mul (Matrix.matrixFrobNorm Δ)) hcs
    rw [← hsq, integral_const_mul, sq] at hle; exact le_of_mul_le_mul_left hle hpos

private lemma pow_setIntegral_Ioc_le {f : ℝ≥0 → ℝ} {T : ℝ≥0} {n : ℕ} (hn : 1 ≤ n)
    (hf_nn : ∀ u, 0 ≤ f u) (hf_int : IntegrableOn f (Ioc 0 T) nnvolume)
    (hf_pow : IntegrableOn (fun u ↦ (f u) ^ n) (Ioc 0 T) nnvolume) :
    (∫ u in Ioc 0 T, f u ∂nnvolume) ^ n ≤
      (T : ℝ) ^ (n - 1) * ∫ u in Ioc 0 T, (f u) ^ n ∂nnvolume := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with rfl | hT_pos
  · simp [zero_pow (by omega : n ≠ 0)]
  · rcases eq_or_lt_of_le hn with rfl | hn_gt1
    · simp
    · set I : ℝ := ∫ u in Ioc 0 T, f u ∂nnvolume
      rcases (integral_nonneg fun u ↦ hf_nn u : 0 ≤ I).eq_or_lt with hI0 | hI_pos
      · have hI0' : I = 0 := hI0.symm
        rw [hI0', zero_pow (by omega : n ≠ 0)]
        exact mul_nonneg (pow_nonneg T.coe_nonneg _)
          (integral_nonneg fun u ↦ pow_nonneg (hf_nn u) n)
      · set c : ℝ := I / (T : ℝ)
        have hT_rpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT_pos
        have hc_pos : 0 < c := div_pos hI_pos hT_rpos
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn_gt1)
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (1 : ℝ) < n := by exact_mod_cast hn_gt1
          linarith
        have hpw (u : ℝ≥0) : f u ≤
            (1 / (n : ℝ)) * ((f u) ^ n / c ^ (n - 1)) + (((n : ℝ) - 1) / (n : ℝ)) * c := by
          have hamgm := Real.geom_mean_le_arith_mean2_weighted
            (w₁ := 1 / (n : ℝ)) (w₂ := ((n : ℝ) - 1) / (n : ℝ))
            (p₁ := (f u) ^ n / c ^ (n - 1)) (p₂ := c)
            (div_nonneg zero_le_one hn_pos.le) (div_nonneg hn1_pos.le hn_pos.le)
            (div_nonneg (pow_nonneg (hf_nn u) n) (pow_nonneg hc_pos.le _)) hc_pos.le
            (by field_simp [hn_pos.ne']; ring)
          have hL : ((f u) ^ n / c ^ (n - 1)) ^ (1 / (n : ℝ)) *
              c ^ (((n : ℝ) - 1) / (n : ℝ)) = f u := by
            rw [Real.div_rpow (pow_nonneg (hf_nn u) n) (pow_nonneg hc_pos.le _),
              ← Real.rpow_natCast (f u) n, ← Real.rpow_mul (hf_nn u),
              show (n : ℝ) * (1 / (n : ℝ)) = 1 by field_simp [hn_pos.ne'], Real.rpow_one,
              ← Real.rpow_natCast c (n - 1), ← Real.rpow_mul hc_pos.le,
              show ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) = ((n : ℝ) - 1) / (n : ℝ) by
                rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
            have hne : c ^ (((n : ℝ) - 1) / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
            field_simp [hne]
          rwa [hL] at hamgm
        have hint_le := integral_mono hf_int
          (((hf_pow.div_const _).const_mul _).add (integrableOn_const (nnvolume_Ioc_lt_top 0 T).ne))
          hpw
        rw [integral_add' ((hf_pow.div_const _).const_mul _)
          (integrableOn_const (nnvolume_Ioc_lt_top 0 T).ne),
          integral_const_mul, integral_div, setIntegral_const, smul_eq_mul, Measure.real,
          nnvolume_Ioc_toReal zero_le, NNReal.coe_zero, sub_zero] at hint_le
        rw [show (T : ℝ) * ((((n : ℝ) - 1) / (n : ℝ)) * c) = (((n : ℝ) - 1) / (n : ℝ)) * I by
          dsimp only [c]; field_simp [hT_rpos.ne', hn_pos.ne']] at hint_le
        have h1 : (1 / (n : ℝ)) * I ≤
            (1 / (n : ℝ)) * ((∫ u in Ioc 0 T, f u ^ n ∂nnvolume) / c ^ (n - 1)) := by
          have : I - (((n : ℝ) - 1) / (n : ℝ)) * I = (1 / (n : ℝ)) * I := by
            field_simp [hn_pos.ne']; ring
          linarith
        have h2 : I ≤ (∫ u in Ioc 0 T, f u ^ n ∂nnvolume) / c ^ (n - 1) :=
          le_of_mul_le_mul_left h1 (by positivity)
        have h3 := (le_div_iff₀ (pow_pos hc_pos (n - 1))).mp h2
        rw [show I * c ^ (n - 1) = I ^ n / (T : ℝ) ^ (n - 1) by
          dsimp only [c]; rw [div_pow, ← mul_div_assoc]
          congr 1; conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm],
          div_le_iff₀ (pow_pos hT_rpos (n - 1)), mul_comm] at h3; exact h3

/-- Running-maximum `L^{2m}` (`1 ≤ m`) inequality for matrix-valued Lebesgue time integrals:
`E[(sup_{r ∈ [0, T]} ‖∫_0^r M_u du‖_F)^{2m}] ≤ T^{2m - 1} ∫_0^T E[‖M_u‖_F^{2m}] du`. -/
theorem integral_pow_two_mul_sSup_frobNorm_matTimeIntegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {T : ℝ≥0}
    (hM_meas : AEStronglyMeasurable (Function.uncurry M) ((nnvolume.restrict (Ioc 0 T)).prod P))
    {m : ℕ} (hm : 1 ≤ m)
    (hInt : Integrable (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2) ^ (2 * m))
      ((nnvolume.restrict (Ioc 0 T)).prod P)) :
    Integrable (fun ω ↦
        (sSup ((fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral (fun u ↦ M u ω) r)) ''
          Set.Icc 0 T)) ^ (2 * m)) P ∧
      ∫ ω, (sSup ((fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral (fun u ↦ M u ω) r)) ''
          Set.Icc 0 T)) ^ (2 * m) ∂P ≤
        (T : ℝ) ^ (2 * m - 1) *
          ∫ u in Ioc 0 T, (∫ ω, Matrix.matrixFrobNorm (M u ω) ^ (2 * m) ∂P) ∂nnvolume := by
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact nnvolume_Ioc_lt_top 0 T⟩
  have hnorm_aem : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
      ((nnvolume.restrict (Ioc 0 T)).prod P) :=
    Matrix.continuous_matrixFrobNorm.comp_aestronglyMeasurable hM_meas
  have hnorm_int_prod : Integrable
      (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
      ((nnvolume.restrict (Ioc 0 T)).prod P) := by
    refine ((integrable_const (1 : ℝ)).add hInt).mono' hnorm_aem (.of_forall fun p ↦ ?_)
    have hx := Matrix.matrixFrobNorm_nonneg (M p.1 p.2)
    rw [Real.norm_of_nonneg hx]; dsimp only [Pi.add_apply]
    by_cases h1 : Matrix.matrixFrobNorm (M p.1 p.2) ≤ 1
    · linarith [pow_nonneg hx (2 * m)]
    · push Not at h1
      have hpow : Matrix.matrixFrobNorm (M p.1 p.2) ≤
          Matrix.matrixFrobNorm (M p.1 p.2) ^ (2 * m) := by
        simpa only [pow_one] using pow_le_pow_right₀ h1.le (by omega : 1 ≤ 2 * m)
      linarith
  have hae_path_pow := hInt.prod_left_ae
  have hae_path_norm := hnorm_int_prod.prod_left_ae
  have haesm_entry (a b : Fin d) : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ M p.1 p.2 a b)
      ((nnvolume.restrict (Ioc 0 T)).prod P) :=
    ((continuous_apply b).comp (continuous_apply a :
      Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X a))).comp_aestronglyMeasurable hM_meas
  have hae_path_entry : ∀ᵐ ω ∂P, ∀ a b : Fin d,
      IntegrableOn (fun u ↦ M u ω a b) (Ioc 0 T) nnvolume :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      (hnorm_int_prod.mono' (haesm_entry a b)
        (.of_forall fun p ↦ entry_norm_le_matrixFrobNorm (M p.1 p.2) a b)).prod_left_ae
  let S (ω : Ω) : ℝ :=
    sSup ((fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral (fun u ↦ M u ω) r)) '' Set.Icc 0 T)
  have hae_S_le : ∀ᵐ ω ∂P, 0 ≤ S ω ∧
      S ω ≤ ∫ u in Ioc 0 T, Matrix.matrixFrobNorm (M u ω) ∂nnvolume := by
    filter_upwards [hae_path_norm, hae_path_entry] with ω hnorm hent
    have hpt (r : ℝ≥0) (hr : r ∈ Icc (0 : ℝ≥0) T) :
        Matrix.matrixFrobNorm (matTimeIntegral (fun u ↦ M u ω) r) ≤
          ∫ u in Ioc 0 T, Matrix.matrixFrobNorm (M u ω) ∂nnvolume := by
      have h1 : Matrix.matrixFrobNorm (matTimeIntegral (fun u ↦ M u ω) r) ≤
          ∫ u in Iic r, Matrix.matrixFrobNorm (M u ω) ∂nnvolume := by
        refine matrixFrobNorm_matTimeIntegral_le ?_ fun a b ↦ ?_
        · rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc']
          exact IntegrableOn.mono_set hnorm (Ioc_subset_Ioc_right hr.2)
        · rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc']
          exact (hent a b).mono_set (Ioc_subset_Ioc_right hr.2)
      refine h1.trans ?_
      rw [nnvolume_restrict_Iic_eq_Ioc']
      exact setIntegral_mono_set hnorm (.of_forall fun _ ↦ Matrix.matrixFrobNorm_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right hr.2))
    have hbdd : BddAbove
        ((fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral (fun u ↦ M u ω) r)) '' Icc 0 T) :=
      ⟨∫ u in Ioc 0 T, Matrix.matrixFrobNorm (M u ω) ∂nnvolume, by
        rintro _ ⟨r, hr, rfl⟩; exact hpt r hr⟩
    refine ⟨(Matrix.matrixFrobNorm_nonneg _).trans
      (le_csSup hbdd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩),
      csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ ?_⟩
    rintro _ ⟨r, hr, rfl⟩; exact hpt r hr
  have hae_cont : ∀ᵐ ω ∂P,
      Continuous (fun r ↦ Matrix.matrixFrobNorm (matTimeIntegral (fun u ↦ M u ω) (min r T))) := by
    filter_upwards [hae_path_entry] with ω hent
    refine Matrix.continuous_matrixFrobNorm.comp (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
    have hcont_ab := (continuousOn_and_boundedVariationOn_integral_Ioc (hent a b)).1
    exact (hcont_ab.comp_continuous (continuous_id.min continuous_const) fun r ↦
      ⟨zero_le, min_le_right r T⟩).congr fun r ↦ by
        simp only [Function.comp_apply, id_eq, matTimeIntegral_apply,
          nnvolume_restrict_Iic_eq_Ioc', min_eq_left (min_le_right r T)]
  have hS_aem : AEStronglyMeasurable S P :=
    aestronglyMeasurable_sSup_Icc_of_ae_continuous (fun r hr ↦
      aestronglyMeasurable_matrixFrobNorm_of_entries fun a b ↦ by
        have hint_ab : Integrable (fun p : ℝ≥0 × Ω ↦ M p.1 p.2 a b)
            ((nnvolume.restrict (Ioc 0 r)).prod P) :=
          (hnorm_int_prod.mono' (haesm_entry a b)
            (.of_forall fun p ↦ entry_norm_le_matrixFrobNorm (M p.1 p.2) a b)).mono_measure
            (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hr) le_rfl) le_rfl)
        simpa only [matTimeIntegral_apply, nnvolume_restrict_Iic_eq_Ioc'] using
          hint_ab.integral_prod_right.aestronglyMeasurable) hae_cont
  have hdom_int : Integrable (fun ω ↦ (T : ℝ) ^ (2 * m - 1) *
      ∫ u in Ioc 0 T, Matrix.matrixFrobNorm (M u ω) ^ (2 * m) ∂nnvolume) P :=
    hInt.integral_prod_right.const_mul _
  have hae_dom : ∀ᵐ ω ∂P, ‖S ω ^ (2 * m)‖ ≤ (T : ℝ) ^ (2 * m - 1) *
      ∫ u in Ioc 0 T, Matrix.matrixFrobNorm (M u ω) ^ (2 * m) ∂nnvolume := by
    filter_upwards [hae_S_le, hae_path_norm, hae_path_pow] with ω ⟨hS0, hSle⟩ hnorm hpow
    rw [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _)]
    calc S ω ^ (2 * m)
        ≤ (∫ u in Ioc 0 T, Matrix.matrixFrobNorm (M u ω) ∂nnvolume) ^ (2 * m) :=
          pow_le_pow_left₀ hS0 hSle (2 * m)
      _ ≤ (T : ℝ) ^ (2 * m - 1) *
            ∫ u in Ioc 0 T, Matrix.matrixFrobNorm (M u ω) ^ (2 * m) ∂nnvolume :=
          pow_setIntegral_Ioc_le (by omega) (fun u ↦ Matrix.matrixFrobNorm_nonneg _) hnorm hpow
  have hS_pow_int : Integrable (fun ω ↦ S ω ^ (2 * m)) P :=
    hdom_int.mono' (hS_aem.pow (2 * m)) hae_dom
  refine ⟨hS_pow_int, ?_⟩
  have hle := integral_mono_ae hS_pow_int hdom_int (hae_dom.mono fun ω hω ↦ by
    rwa [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _)] at hω)
  rw [integral_const_mul, ← integral_prod_symm _ hInt, integral_prod _ hInt] at hle; exact hle

/-- Running-maximum `L^{2m}` (`1 ≤ m`) inequality for multidimensional matrix-valued Itô
integrals `matItoIntegral`:
`E[(sup_{r ∈ [0, T]} ‖∑_j ∫_0^r σ_j(u) dW^j_u‖_F)^{2m}] ≤ (d^2)^{m - 1} q^{2m - 1}
(2m / (2m - 1))^{2m} (m (2m - 1))^m T^{m - 1} ∑_j ∫_0^T E[‖σ_j(u)‖_F^{2m}] du`. -/
theorem integral_pow_two_mul_sSup_frobNorm_matItoIntegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hσ : ∀ j a b, BrownianIntegrable ℱ P (fun s ω ↦ σ j s ω a b))
    {m : ℕ} (hm : 1 ≤ m) (T : ℝ≥0)
    (hInt : ∀ j : Fin q,
      Integrable (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (σ j p.1 p.2) ^ (2 * m))
        ((nnvolume.restrict (Ioc 0 T)).prod P)) :
    Integrable (fun ω ↦
        (sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW σ r ω)) '' Set.Icc 0 T)) ^
          (2 * m)) P ∧
      ∫ ω, (sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW σ r ω)) '' Set.Icc 0 T)) ^
          (2 * m) ∂P ≤
        (((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
          ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m) *
          (T : ℝ) ^ (m - 1) *
            ∑ j : Fin q,
              ∫ u in Ioc 0 T, (∫ ω, Matrix.matrixFrobNorm (σ j u ω) ^ (2 * m) ∂P) ∂nnvolume := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let I_jab (j : Fin q) (a b : Fin d) (r : ℝ≥0) (ω : Ω) : ℝ :=
    (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun u ω' ↦ σ j u ω' a b) r ω
  let S_jab (j : Fin q) (a b : Fin d) (ω : Ω) : ℝ :=
    sSup ((fun r ↦ |I_jab j a b r ω|) '' Set.Icc 0 T)
  have hInt_jab (j : Fin q) (a b : Fin d) :
      Integrable (fun p : ℝ≥0 × Ω ↦ (σ j p.1 p.2 a b) ^ (2 * m))
        ((nnvolume.restrict (Ioc 0 T)).prod P) := by
    have haesm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (σ j p.1 p.2 a b) ^ (2 * m))
        ((nnvolume.restrict (Ioc 0 T)).prod P) :=
      (((hσ j a b).isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable).pow _
    refine (hInt j).mono' haesm (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _)]
    have hle := entry_norm_le_matrixFrobNorm (σ j p.1 p.2) a b
    rw [Real.norm_eq_abs] at hle
    exact ((even_two_mul m).pow_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hle (2 * m))
  have hmax_jab (j : Fin q) (a b : Fin d) :=
    integral_pow_two_mul_sSup_abs_itoIntegral_le (hW.coord_isFilteredPreBrownianReal j)
      (hc j) (hσ j a b) hm T (hInt_jab j a b)
  let S (ω : Ω) : ℝ :=
    sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW σ r ω)) '' Set.Icc 0 T)
  have hae_cont_jab : ∀ᵐ ω ∂P, ∀ (j : Fin q) (a b : Fin d),
      Continuous (fun r ↦ I_jab j a b r ω) :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      (hW.coord_isFilteredPreBrownianReal j).ae_continuous_itoIntegral (hc j) (hσ j a b)
  have hae_cont_mat : ∀ᵐ ω ∂P,
      Continuous (fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW σ r ω)) := by
    filter_upwards [hae_cont_jab] with ω hω
    have hsum_cont (a b : Fin d) : Continuous (fun r ↦ matItoIntegral hW σ r ω a b) := by
      have heq : (fun r ↦ matItoIntegral hW σ r ω a b) =
          ∑ j : Fin q, fun r ↦ I_jab j a b r ω := by
        ext r; simp only [matItoIntegral_apply, indepMultiIto_apply, Finset.sum_apply]; rfl
      rw [heq]
      exact Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ h1 h2 ↦ h1.add h2)
        continuous_const fun j _ ↦ hω j a b
    exact Matrix.continuous_matrixFrobNorm.comp (continuous_pi fun a ↦ continuous_pi fun b ↦
      hsum_cont a b)
  have hS_aem : AEStronglyMeasurable S P :=
    aestronglyMeasurable_sSup_Icc_of_ae_continuous (fun r _ ↦
      aestronglyMeasurable_matrixFrobNorm_of_entries fun a b ↦ by
        simpa only [matItoIntegral_apply] using
          ((hW.isStronglyPredictable_indepMultiIto hc (fun j ↦ hσ j a b)).stronglyAdapted r
            |>.mono (ℱ.le r)).aestronglyMeasurable)
      (hae_cont_mat.mono fun ω hω ↦ hω.comp (continuous_id.min continuous_const))
  let dom (ω : Ω) : ℝ :=
    ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
      ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin q, S_jab j a b ω ^ (2 * m)
  have hdom_int : Integrable dom P :=
    (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hmax_jab j a b).1).const_mul _
  have hae_S_pow_le : ∀ᵐ ω ∂P, ‖S ω ^ (2 * m)‖ ≤ dom ω := by
    filter_upwards [hae_cont_jab, hae_cont_mat] with ω hω hcont_mat
    have hS_jab_nn (j : Fin q) (a b : Fin d) : 0 ≤ S_jab j a b ω :=
      (abs_nonneg _).trans (le_csSup (isCompact_Icc.image (hω j a b).abs).bddAbove
        ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
    have hpt (r : ℝ≥0) (hr : r ∈ Set.Icc (0 : ℝ≥0) T) :
        Matrix.matrixFrobNorm (matItoIntegral hW σ r ω) ^ (2 * m) ≤ dom ω := by
      have hsq : Matrix.matrixFrobNorm (matItoIntegral hW σ r ω) ^ 2 ≤
          ∑ p : Fin d × Fin d, (∑ j : Fin q, S_jab j p.1 p.2 ω) ^ 2 := by
        rw [Matrix.matrixFrobNorm_sq, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [matItoIntegral_apply, indepMultiIto_apply, Real.norm_eq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        exact le_csSup (isCompact_Icc.image (hω j a b).abs).bddAbove ⟨r, hr, rfl⟩
      calc Matrix.matrixFrobNorm (matItoIntegral hW σ r ω) ^ (2 * m)
          = (Matrix.matrixFrobNorm (matItoIntegral hW σ r ω) ^ 2) ^ m := by rw [← pow_mul]
        _ ≤ (∑ p : Fin d × Fin d, (∑ j : Fin q, S_jab j p.1 p.2 ω) ^ 2) ^ m :=
            pow_le_pow_left₀ (sq_nonneg _) hsq m
        _ ≤ ((Finset.univ : Finset (Fin d × Fin d)).card : ℝ) ^ (m - 1) *
              ∑ p : Fin d × Fin d, ((∑ j : Fin q, S_jab j p.1 p.2 ω) ^ 2) ^ m :=
            finset_sum_pow_le Finset.univ _ (fun _ _ ↦ sq_nonneg _) hm
        _ = ((d * d : ℕ) : ℝ) ^ (m - 1) *
              ∑ a : Fin d, ∑ b : Fin d, (∑ j : Fin q, S_jab j a b ω) ^ (2 * m) := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type]
            congr 1; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
              rw [← pow_mul]
        _ ≤ ((d * d : ℕ) : ℝ) ^ (m - 1) *
              ∑ a : Fin d, ∑ b : Fin d,
                ((Finset.univ : Finset (Fin q)).card : ℝ) ^ (2 * m - 1) *
                  ∑ j : Fin q, S_jab j a b ω ^ (2 * m) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
              Finset.sum_le_sum fun b _ ↦
                finset_sum_pow_le Finset.univ _ (fun j _ ↦ hS_jab_nn j a b) (by omega))
              (by positivity)
        _ = dom ω := by
            dsimp only [dom]
            simp only [Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]; ring
    have hS0 : 0 ≤ S ω := (Matrix.matrixFrobNorm_nonneg _).trans
      (le_csSup (isCompact_Icc.image hcont_mat).bddAbove ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
    have hdom_nn : 0 ≤ dom ω := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        (even_two_mul m).pow_nonneg _)
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    have hS_le : S ω ≤ (dom ω) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
      refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ ?_
      rintro _ ⟨r, hr, rfl⟩
      exact (by
        rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul (Matrix.matrixFrobNorm_nonneg _),
          show ((2 * m : ℕ) : ℝ) * (1 / ((2 * m : ℕ) : ℝ)) = 1 by field_simp [h2m_pos.ne'],
          Real.rpow_one] :
        Matrix.matrixFrobNorm (matItoIntegral hW σ r ω) =
          (Matrix.matrixFrobNorm (matItoIntegral hW σ r ω) ^ (2 * m)) ^
            (1 / ((2 * m : ℕ) : ℝ))).trans_le
        (Real.rpow_le_rpow ((even_two_mul m).pow_nonneg _) (hpt r hr) (by positivity))
    rw [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _)]
    exact (pow_le_pow_left₀ hS0 hS_le (2 * m)).trans_eq (by
      rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul hdom_nn,
        show (1 / ((2 * m : ℕ) : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 by field_simp [h2m_pos.ne'],
        Real.rpow_one])
  have hS_pow_int : Integrable (fun ω ↦ S ω ^ (2 * m)) P :=
    hdom_int.mono' (hS_aem.pow (2 * m)) hae_S_pow_le
  refine ⟨hS_pow_int, ?_⟩
  have hstep1 := integral_mono_ae hS_pow_int hdom_int (hae_S_pow_le.mono fun ω hω ↦ by
    rwa [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _)] at hω)
  have hdom_eval : ∫ ω, dom ω ∂P =
      ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
        ∑ j : Fin q, ∑ a : Fin d, ∑ b : Fin d, ∫ ω, S_jab j a b ω ^ (2 * m) ∂P := by
    dsimp only [dom]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hmax_jab j a b).1]
    congr 1
    calc ∑ a : Fin d, ∫ ω, (∑ b : Fin d, ∑ j : Fin q, S_jab j a b ω ^ (2 * m)) ∂P
        = ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin q, ∫ ω, S_jab j a b ω ^ (2 * m) ∂P :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [integral_finsetSum Finset.univ fun b _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ (hmax_jab j a b).1]
            exact Finset.sum_congr rfl fun b _ ↦
              integral_finsetSum Finset.univ fun j _ ↦ (hmax_jab j a b).1
      _ = ∑ a : Fin d, ∑ j : Fin q, ∑ b : Fin d, ∫ ω, S_jab j a b ω ^ (2 * m) ∂P :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin q, ∑ a : Fin d, ∑ b : Fin d, ∫ ω, S_jab j a b ω ^ (2 * m) ∂P :=
          Finset.sum_comm
  rw [hdom_eval] at hstep1
  set C_doob : ℝ := ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m *
    (T : ℝ) ^ (m - 1)
  have hC_doob_nn : 0 ≤ C_doob := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (by positivity) (by linarith)) _)
      (pow_nonneg (by nlinarith) _)) (pow_nonneg T.coe_nonneg _)
  have hsum_j (j : Fin q) :
      ∑ a : Fin d, ∑ b : Fin d, ∫ ω, S_jab j a b ω ^ (2 * m) ∂P ≤
        C_doob * ∫ u in Ioc 0 T, (∫ ω, Matrix.matrixFrobNorm (σ j u ω) ^ (2 * m) ∂P) ∂nnvolume := by
    calc ∑ a : Fin d, ∑ b : Fin d, ∫ ω, S_jab j a b ω ^ (2 * m) ∂P
        ≤ ∑ a : Fin d, ∑ b : Fin d,
            C_doob * ∫ u in Ioc 0 T, (∫ ω, (σ j u ω a b) ^ (2 * m) ∂P) ∂nnvolume :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ (hmax_jab j a b).2
      _ = C_doob * ∫ p : ℝ≥0 × Ω, (∑ a : Fin d, ∑ b : Fin d, (σ j p.1 p.2 a b) ^ (2 * m))
            ∂((nnvolume.restrict (Ioc 0 T)).prod P) := by
          simp_rw [← Finset.mul_sum]; congr 1
          rw [integral_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun b _ ↦ hInt_jab j a b]
          exact Finset.sum_congr rfl fun a _ ↦ by
            rw [integral_finsetSum Finset.univ fun b _ ↦ hInt_jab j a b]
            exact Finset.sum_congr rfl fun b _ ↦ (integral_prod _ (hInt_jab j a b)).symm
      _ ≤ C_doob * ∫ p : ℝ≥0 × Ω, Matrix.matrixFrobNorm (σ j p.1 p.2) ^ (2 * m)
            ∂((nnvolume.restrict (Ioc 0 T)).prod P) := by
          refine mul_le_mul_of_nonneg_left (integral_mono
            (integrable_finsetSum Finset.univ fun a _ ↦
              integrable_finsetSum Finset.univ fun b _ ↦ hInt_jab j a b)
            (hInt j) fun p ↦ ?_) hC_doob_nn
          have h1 : ∑ a : Fin d, ∑ b : Fin d, (σ j p.1 p.2 a b) ^ (2 * m) =
              ∑ idx : Fin d × Fin d, ((σ j p.1 p.2 idx.1 idx.2) ^ 2) ^ m := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [← pow_mul]
          rw [h1]
          exact (sum_pow_le_pow_sum Finset.univ _ (fun _ _ ↦ sq_nonneg _) hm).trans_eq (by
            rw [Fintype.sum_prod_type, show (∑ a : Fin d, ∑ b : Fin d, (σ j p.1 p.2 a b) ^ 2) =
                Matrix.matrixFrobNorm (σ j p.1 p.2) ^ 2 by
              rw [Matrix.matrixFrobNorm_sq]; simp [Real.norm_eq_abs, sq_abs], ← pow_mul])
      _ = C_doob * ∫ u in Ioc 0 T,
            (∫ ω, Matrix.matrixFrobNorm (σ j u ω) ^ (2 * m) ∂P) ∂nnvolume := by
          rw [integral_prod _ (hInt j)]
  refine hstep1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hsum_j j)
    (by positivity)).trans_eq ?_)
  rw [← Finset.mul_sum]; dsimp only [C_doob]; ring

end Papers.arxiv_2001_01098

end
end
