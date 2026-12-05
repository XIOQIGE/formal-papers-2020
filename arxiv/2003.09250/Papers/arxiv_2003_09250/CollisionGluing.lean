/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Non-uniqueness for the ab
   family of equations in periodic case", arXiv:2003.09250v1, https://arxiv.org/abs/2003.09250v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_09250.PeakonODE

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Distributional Gluing of Periodic `ab`-Family Weak Solutions Across Collision Time

Establishes uniform $H^{-1}(\mathbb{T})$ operator norm bounds for `abSpatialOp` in terms of
$L^3(\mathbb{T})$ bounds on `u` and `ux`, proves smooth cutoff gluing of two weak solutions across
an interior time `T` under modewise Fourier-coefficient continuity and uniform $L^3(\mathbb{T})$
bounds (`isABWeakSolution_glue_Ioo`), and lifts glued weak solutions to `IsABCauchySolution`
(`isABCauchySolution_of_glue_Ioo`) for Rajan Puri, *Non-uniqueness for the ab-family of equations
in Periodic case* (`arXiv:2003.09250v1`).

## Main declarations

* `Papers.arxiv_2003_09250.isABWeakSolution_glue_Ioo`: glues weak solutions on `(t₀, T)` and
  `(T, t₁)` across `t = T` under uniform `L³(𝕋)` bounds and continuity of Fourier modes at `T`.
* `Papers.arxiv_2003_09250.isABCauchySolution_of_glue_Ioo`: upgrades glued weak solutions on
  `(0, T)` and `(T, 2 * T)` together with `H^s(𝕋)` continuity on `[0, 2 * T]` to
  `IsABCauchySolution a b s (U 0) (2 * T) U`.

## Source correspondence

* `periodic_case.tex` (`arXiv:2003.09250v1`):
  * Theorem 1.1 (lines 139–144) and Section 2.1 (lines 427–453):
    distributional concatenation of two weak solutions across collision time `t = T`.

## Formalization notes

None in this module; see `## Formalization Notes` in `README.md`.
-/

public noncomputable section

namespace Papers.arxiv_2003_09250

open Filter intervalIntegral MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Real Topology

local instance instFactTwoPiPosGluing : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

private lemma deriv_eq_zero_of_notMem_tsupport_glue {η : ℝ → ℝ} {t : ℝ} (h : t ∉ tsupport η) :
    deriv η t = 0 := by simpa using (notMem_tsupport_iff_eventuallyEq.mp h).deriv_eq

private lemma integral_eq_zero_of_hasDerivAt_compactSupport {F f : ℝ → ℂ}
    (hf_cont : Continuous f) (hF_cpt : HasCompactSupport F)
    (hd : ∀ t : ℝ, HasDerivAt F (f t) t) : (∫ t : ℝ, f t) = 0 := by
  obtain ⟨R, hR⟩ := hF_cpt.isBounded.subset_closedBall (0 : ℝ); let M : ℝ := max R 0 + 1
  have hsub : tsupport F ⊆ Set.Ioo (-M) M := fun t ht ↦
    have hb := abs_le.mp (by simpa [Real.dist_eq] using hR ht)
    ⟨by dsimp [M]; linarith [le_max_left R 0], by dsimp [M]; linarith [le_max_left R 0]⟩
  have hf_zero : ∀ t, t ∉ Set.Ioo (-M) M → f t = 0 := fun t ht ↦
    (hd t).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isClosed_tsupport F).isOpen_compl.mem_nhds fun hm ↦ ht (hsub hm))
      fun _ hs ↦ image_eq_zero_of_notMem_tsupport hs))
  rw [show (∫ t : ℝ, f t) = ∫ t in (-M)..M, f t by
      rw [intervalIntegral.integral_of_le (by dsimp [M]; linarith [le_max_right R 0]),
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases hm : t ∈ Set.Ioc (-M) M
      · simp [hm]
      · simp [hm, hf_zero t fun h ↦ hm ⟨h.1, h.2.le⟩],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (hf_cont.intervalIntegrable (-M) M),
    image_eq_zero_of_notMem_tsupport fun hm ↦ (hsub hm).2.false,
    image_eq_zero_of_notMem_tsupport fun hm ↦ (hsub hm).1.false, sub_self]

private lemma integral_norm_le_of_eLpNorm_three_le {v : AddCircle (2 * Real.pi) → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hv : MemLp v 3 AddCircle.haarAddCircle)
    (hle : eLpNorm v 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B) :
    (∫ x : AddCircle (2 * Real.pi), ‖v x‖ ∂AddCircle.haarAddCircle) ≤ B ∧
      (∫ x : AddCircle (2 * Real.pi), ‖v x ^ 3‖ ∂AddCircle.haarAddCircle) ≤ B ^ 3 := by
  have hi1 := hv.integrable (by norm_num); refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff hB, ofReal_integral_norm_eq_lintegral_eNorm hi1,
      ← eLpNorm_one_eq_lintegral_eNorm hi1.aestronglyMeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans hle
  · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_eNorm (integrable_cube hv)]
    have hc : (∫⁻ x : AddCircle (2 * Real.pi), ‖v x ^ 3‖ₑ ∂AddCircle.haarAddCircle) =
        (eLpNorm v 3 AddCircle.haarAddCircle) ^ (3 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (3 : ℝ≥0∞) ≠ 0)
        (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hv.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
        ENNReal.rpow_inv_rpow (by norm_num : (3 : ℝ) ≠ 0)]
      exact lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_pow,
          ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_natCast]; norm_num
    rw [hc, ENNReal.ofReal_pow hB, ← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow hle (by positivity)

private lemma norm_circleL1ToSobolev_le {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Integrable f AddCircle.haarAddCircle) :
    ‖circleL1ToSobolev hf‖ ≤ Real.sqrt (∑' n : ℤ, TauCeti.CircleSobolev.weight (-2) n) *
      ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ∂AddCircle.haarAddCircle := by
  let M : ℝ := ∫ x : AddCircle (2 * Real.pi), ‖f x‖ ∂AddCircle.haarAddCircle
  have hsum_w := TauCeti.CircleSobolev.summable_weight (by norm_num : (-2 : ℝ) < -1)
  have hsq : ‖circleL1ToSobolev hf‖ ^ 2 ≤
      (Real.sqrt (∑' n : ℤ, TauCeti.CircleSobolev.weight (-2) n) * M) ^ 2 := by
    rw [TauCeti.CircleSobolev.norm_sq_eq_tsum, show (2 : ℝ) * (-1) = -2 by norm_num, mul_pow,
      Real.sq_sqrt (tsum_nonneg fun n ↦ TauCeti.CircleSobolev.weight_nonneg (-2) n),
      ← hsum_w.tsum_mul_right]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (by simpa only [show (2 : ℝ) * (-1) = -2 by norm_num] using
        (TauCeti.CircleSobolev.hasSum_norm_sq (circleL1ToSobolev hf)).summable)
      (hsum_w.mul_right (M ^ 2))
    rw [coeff_circleL1ToSobolev]
    have hfn : ‖fourierCoeff (fun x ↦ (f x : ℂ)) n‖ ≤ M := by
      rw [fourierCoeff]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
        (MeasureTheory.integral_congr_ae (.of_forall fun _ ↦ by simp [fourier_apply]))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfn 2)
      (TauCeti.CircleSobolev.weight_nonneg (-2) n)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))

private lemma exists_abSpatialOp_norm_bound (a b B : ℝ) :
    ∃ C_op : ℝ, 0 ≤ C_op ∧ ∀ {v vx : AddCircle (2 * Real.pi) → ℝ}
      (hv : MemLp v 3 AddCircle.haarAddCircle) (hvx : MemLp vx 3 AddCircle.haarAddCircle),
      eLpNorm v 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal (max B 0) →
      eLpNorm vx 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal (max B 0) →
      ‖circleL1ToSobolev (hv.integrable (by norm_num))‖ ≤ C_op ∧
        ‖abSpatialOp a b hv hvx‖ ≤ C_op := by
  let B₀ : ℝ := max B 0; have hB₀ : 0 ≤ B₀ := le_max_right B 0
  let K : ℝ := Real.sqrt (∑' n : ℤ, TauCeti.CircleSobolev.weight (-2) n)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  let L₁ : TauCeti.CircleSobolev (-1) ℂ →L[ℂ] TauCeti.CircleSobolev (-1) ℂ :=
    (TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 0)).comp
      ((circleHelmholtzInv (-2) 0 (by norm_num)).toContinuousLinearMap.comp
        (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (-2 : ℝ) + 1 ≤ -1)))
  let L₂ : TauCeti.CircleSobolev (-1) ℂ →L[ℂ] TauCeti.CircleSobolev (-1) ℂ :=
    (TauCeti.CircleSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1)).comp
      (circleHelmholtzInv (-1) 1 (by norm_num)).toContinuousLinearMap
  let C_ab : ℝ := (2 + |a| + ‖L₁‖ * (|b / 3| + 2 * |(6 - 6 * a - b) / 2|) +
      ‖L₂‖ * |(2 * a + b - 2) / 2|) * (K * B₀ ^ 3)
  refine ⟨max (K * B₀) C_ab, by positivity, fun {v vx} hv hvx hle_v hle_vx ↦ ?_⟩
  obtain ⟨hv1, hv3⟩ := integral_norm_le_of_eLpNorm_three_le hB₀ hv hle_v
  obtain ⟨_, hvx3⟩ := integral_norm_le_of_eLpNorm_three_le hB₀ hvx hle_vx
  have hL : ∀ {f : AddCircle (2 * Real.pi) → ℝ} (hf : Integrable f AddCircle.haarAddCircle)
      {C : ℝ}, (∫ x, ‖f x‖ ∂AddCircle.haarAddCircle) ≤ C → ‖circleL1ToSobolev hf‖ ≤ K * C :=
    fun {f} hf {C} h ↦ (norm_circleL1ToSobolev_le hf).trans (mul_le_mul_of_nonneg_left h hK)
  have hsq_mul : ∀ {f g : AddCircle (2 * Real.pi) → ℝ}, MemLp f 3 AddCircle.haarAddCircle →
      MemLp g 3 AddCircle.haarAddCircle →
      (∫ x, ‖f x ^ 3‖ ∂AddCircle.haarAddCircle) ≤ B₀ ^ 3 →
      (∫ x, ‖g x ^ 3‖ ∂AddCircle.haarAddCircle) ≤ B₀ ^ 3 →
      (∫ x, ‖f x ^ 2 * g x‖ ∂AddCircle.haarAddCircle) ≤ 2 * B₀ ^ 3 := fun {f g} hf hg hf3 hg3 ↦ by
    have hpt : ∀ x, ‖f x ^ 2 * g x‖ ≤ ‖f x ^ 3‖ + ‖g x ^ 3‖ := fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow]
      rcases le_total |f x| |g x| with hfg | hgf
      · nlinarith [pow_le_pow_left₀ (abs_nonneg _) hfg 2, abs_nonneg (g x),
          pow_nonneg (abs_nonneg (f x)) 3]
      · nlinarith [sq_nonneg (f x), pow_nonneg (abs_nonneg (g x)) 3]
    exact ((integral_mono (integrable_sq_mul hf hg).norm
        ((integrable_cube hf).norm.add (integrable_cube hg).norm) hpt).trans_eq
      (integral_add (integrable_cube hf).norm (integrable_cube hg).norm)).trans (by linarith)
  have hn1 : ‖circleL1ToSobolev (integrable_sq_mul hv hvx)‖ ≤ 2 * (K * B₀ ^ 3) :=
    (hL _ (hsq_mul hv hvx hv3 hvx3)).trans_eq (by ring)
  have hn2 := hL (integrable_cube hvx) hvx3; have hn3 := hL (integrable_cube hv) hv3
  have hn4 : ‖circleL1ToSobolev (integrable_mul_sq hv hvx)‖ ≤ 2 * (K * B₀ ^ 3) :=
    (hL _ ((MeasureTheory.integral_congr_ae (.of_forall fun _ ↦
      congrArg norm (mul_comm _ _))).le.trans (hsq_mul hvx hv hvx3 hv3))).trans_eq (by ring)
  refine ⟨(hL _ hv1).trans (le_max_left _ _),
    (?_ : ‖abSpatialOp a b hv hvx‖ ≤ C_ab).trans (le_max_right _ _)⟩
  rw [abSpatialOp_def]
  have htA : ‖circleL1ToSobolev (integrable_sq_mul hv hvx) -
      (a : ℂ) • circleL1ToSobolev (integrable_cube hvx)‖ ≤ (2 + |a|) * (K * B₀ ^ 3) := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add hn1 (mul_le_mul_of_nonneg_left hn2 (abs_nonneg a))).trans_eq (by ring)
  have htB : ‖L₁ (((b / 3 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hv) +
      (((6 - 6 * a - b) / 2 : ℝ) : ℂ) • circleL1ToSobolev (integrable_mul_sq hv hvx))‖ ≤
      ‖L₁‖ * (|b / 3| + 2 * |(6 - 6 * a - b) / 2|) * (K * B₀ ^ 3) := by
    have hi : ‖((b / 3 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hv) +
        (((6 - 6 * a - b) / 2 : ℝ) : ℂ) • circleL1ToSobolev (integrable_mul_sq hv hvx)‖ ≤
        (|b / 3| + 2 * |(6 - 6 * a - b) / 2|) * (K * B₀ ^ 3) := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (add_le_add (mul_le_mul_of_nonneg_left hn3 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hn4 (abs_nonneg _))).trans_eq (by ring)
    exact ((L₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg L₁))).trans_eq
      (by ring)
  have htC : ‖L₂ ((((2 * a + b - 2) / 2 : ℝ) : ℂ) • circleL1ToSobolev (integrable_cube hvx))‖ ≤
      ‖L₂‖ * |(2 * a + b - 2) / 2| * (K * B₀ ^ 3) := by
    refine (L₂.le_opNorm _).trans ?_; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn2 (abs_nonneg _))
      (norm_nonneg L₂)).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add htA htB)) htC)).trans_eq (by dsimp only [C_ab]; ring)

private lemma aestronglyMeasurable_of_weak_exhaustion {α β : ℝ} (hαβ : α < β) {P Q : ℝ → ℂ}
    (h_int : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo α β →
      Integrable (fun t : ℝ ↦ -P t * ((deriv η t : ℝ) : ℂ)) volume ∧
        Integrable (fun t : ℝ ↦ Q t * (η t : ℂ)) volume) :
    AEStronglyMeasurable P (volume.restrict (Set.Ioo α β)) ∧
      AEStronglyMeasurable Q (volume.restrict (Set.Ioo α β)) := by
  let S : ℕ → Set ℝ := fun k ↦
    Set.Ioo (α + (β - α) / ((k : ℝ) + 3)) (β - (β - α) / ((k : ℝ) + 3))
  have hunion : (⋃ k : ℕ, S k) = Set.Ioo α β := by
    ext t; simp only [Set.mem_iUnion, S, Set.mem_Ioo]
    refine ⟨fun ⟨k, h1, h2⟩ ↦ by
        have : 0 < (β - α) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hαβ) (by positivity)
        exact ⟨by linarith, by linarith⟩,
      fun ⟨htα, htβ⟩ ↦ by
        have hδ : 0 < min (t - α) (β - t) := lt_min (sub_pos.mpr htα) (sub_pos.mpr htβ)
        obtain ⟨k, hk⟩ := exists_nat_gt ((β - α) / min (t - α) (β - t))
        have hlt : (β - α) / ((k : ℝ) + 3) < min (t - α) (β - t) := by
          rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ).mp hk]
        exact ⟨k, by linarith [min_le_left (t - α) (β - t)],
          by linarith [min_le_right (t - α) (β - t)]⟩⟩
  have hpiece : ∀ k : ℕ, AEStronglyMeasurable P (volume.restrict (S k)) ∧
      AEStronglyMeasurable Q (volume.restrict (S k)) := fun k ↦ by
    let δ : ℝ := (β - α) / ((k : ℝ) + 3)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hαβ) (by positivity)
    have hδ_le : δ ≤ (β - α) / 3 := div_le_div_of_nonneg_left (sub_pos.mpr hαβ).le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    let c := (α + β) / 2; let rIn := (β - α) / 2 - δ; let rOut := (β - α) / 2 - δ / 2
    let χ : ContDiffBump c := ⟨rIn, rOut, by dsimp [rIn]; linarith, by dsimp [rIn, rOut]; linarith⟩
    have hχ_supp : tsupport χ ⊆ Set.Ioo α β := fun t ht ↦ by
      rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      change -rOut ≤ t - c ∧ t - c ≤ rOut at ht
      exact ⟨by dsimp [c, rOut] at ht; linarith, by dsimp [c, rOut] at ht; linarith⟩
    have hχ_one : ∀ t ∈ S k, χ t = 1 := fun t ht ↦ χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; change -rIn ≤ t - c ∧ t - c ≤ rIn
      exact ⟨by dsimp [c, rIn]; linarith [ht.1], by dsimp [c, rIn]; linarith [ht.2]⟩)
    obtain ⟨hiP, _⟩ := h_int _ (contDiff_id.mul χ.contDiff)
      (HasCompactSupport.mul_left χ.hasCompactSupport)
      ((tsupport_mul_subset_right (f := id) (g := χ)).trans hχ_supp)
    obtain ⟨_, hiQ⟩ := h_int χ χ.contDiff χ.hasCompactSupport hχ_supp
    have hdζ_one : ∀ t ∈ S k, deriv (fun t ↦ t * χ t) t = 1 := fun t ht ↦
      ((hasDerivAt_id' t).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by rw [hχ_one s hs, mul_one])).deriv
    exact ⟨hiP.aestronglyMeasurable.neg.restrict.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; simp [hdζ_one t ht]),
      hiQ.aestronglyMeasurable.restrict.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; simp [hχ_one t ht])⟩
  rw [← hunion, aestronglyMeasurable_iUnion_iff, aestronglyMeasurable_iUnion_iff]
  exact ⟨fun k ↦ (hpiece k).1, fun k ↦ (hpiece k).2⟩

private lemma norm_le_of_continuous_hasCompactSupport {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖f t‖ ≤ K := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨t₀, _, ht₀⟩ := hc.exists_isMaxOn hne hf.norm.continuousOn
    refine ⟨max ‖f t₀‖ 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : t ∈ tsupport f
    · exact (ht₀ ht).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]; exact le_max_right _ _
  · exact ⟨0, le_rfl, fun t ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun ht ↦ hne ⟨t, ht⟩, norm_zero]⟩

private lemma cutoff_lr_props {T r t₀ t₁ : ℝ} {χ η : ℝ → ℝ}
    (hr : 0 < r) (hχ_s : ContDiff ℝ ∞ χ) (hη_s : ContDiff ℝ ∞ η)
    (hη_c : HasCompactSupport η) (hη_I : tsupport η ⊆ Set.Ioo t₀ t₁)
    (hχ_1 : ∀ s, |s - T| ≤ r / 2 → χ s = 1) :
    let ηL : ℝ → ℝ := fun t ↦ if t < T then (1 - χ t) * η t else 0
    let ηR : ℝ → ℝ := fun t ↦ if T < t then (1 - χ t) * η t else 0
    (∀ t, η t = ηL t + ηR t + χ t * η t) ∧ ContDiff ℝ ∞ ηL ∧ ContDiff ℝ ∞ ηR ∧
      HasCompactSupport ηL ∧ HasCompactSupport ηR ∧
      tsupport ηL ⊆ Set.Ioo t₀ T ∧ tsupport ηR ⊆ Set.Ioo T t₁ := by
  intro ηL ηR
  have hf_c : HasCompactSupport (fun t ↦ (1 - χ t) * η t) := HasCompactSupport.mul_left hη_c
  have hfI := (tsupport_mul_subset_right (f := fun t ↦ 1 - χ t)).trans hη_I
  have hf0 : ∀ s, |s - T| ≤ r / 2 → (1 - χ s) * η s = 0 := fun s hs ↦ by
    rw [hχ_1 s hs, sub_self, zero_mul]
  have hsm : ∀ {g : ℝ → ℝ} {U V : Set ℝ}, IsOpen U → IsOpen V → U ∪ V = Set.univ →
      (∀ s ∈ U, g s = (1 - χ s) * η s) → (∀ s ∈ V, g s = 0) → ContDiff ℝ ∞ g :=
    fun hU hV hUV h1 h2 ↦ contDiff_iff_contDiffAt.mpr fun t ↦ by
      rcases (Set.ext_iff.mp hUV t).mpr (Set.mem_univ t) with ht | ht
      · exact ((contDiff_const (c := (1 : ℝ)).sub hχ_s).mul hη_s).contDiffAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU.mem_nhds ht) h1)
      · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem (hV.mem_nhds ht) h2)
  refine ⟨fun t ↦ by
      rcases lt_trichotomy t T with h | rfl | h
      · simp [ηL, ηR, h, lt_asymm h]; ring
      · simp [ηL, ηR, hχ_1 t (by rw [sub_self, abs_zero]; linarith)]
      · simp [ηL, ηR, h, lt_asymm h]; ring,
    hsm isOpen_Iio (isOpen_Ioi (a := T - r / 2)) (Set.ext fun x ↦ by
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_univ, iff_true]
        rcases lt_or_ge x T with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)])
      (fun _ hs ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim) (fun s hs ↦ by
        dsimp only [ηL]; split_ifs; exacts [hf0 s (abs_le.mpr
          ⟨by linarith [Set.mem_Ioi.mp hs], by linarith⟩), rfl]),
    hsm isOpen_Ioi (isOpen_Iio (a := T + r / 2)) (Set.ext fun x ↦ by
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_univ, iff_true]
        rcases lt_or_ge T x with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)])
      (fun _ hs ↦ ite_eq_left_iff.mpr fun hn ↦ (hn hs).elim) (fun s hs ↦ by
        dsimp only [ηR]; split_ifs; exacts [hf0 s (abs_le.mpr
          ⟨by linarith, by linarith [Set.mem_Iio.mp hs]⟩), rfl]),
    hf_c.mono fun s hs h0 ↦ hs (by dsimp only [ηL]; split_ifs <;> [exact h0; rfl]),
    hf_c.mono fun s hs h0 ↦ hs (by dsimp only [ηR]; split_ifs <;> [exact h0; rfl]),
    (closure_minimal (fun s hs ↦ by
        rw [Function.mem_support] at hs; dsimp only [ηL] at hs; split_ifs at hs with hlt
        · exact ⟨subset_tsupport _ hs, Set.mem_Iic.mpr (le_of_not_gt fun hgt ↦
            hs (hf0 s (abs_le.mpr ⟨by linarith, by linarith⟩)))⟩
        · exact (hs rfl).elim)
      ((isClosed_tsupport _).inter (isClosed_Iic (a := T - r / 2)))).trans
      fun _ ⟨h1, h2⟩ ↦ ⟨(hfI h1).1, lt_of_le_of_lt h2 (by linarith)⟩,
    (closure_minimal (fun s hs ↦ by
        rw [Function.mem_support] at hs; dsimp only [ηR] at hs; split_ifs at hs with hlt
        · exact ⟨subset_tsupport _ hs, Set.mem_Ici.mpr (le_of_not_gt fun hlt' ↦
            hs (hf0 s (abs_le.mpr ⟨by linarith, by linarith⟩)))⟩
        · exact (hs rfl).elim)
      ((isClosed_tsupport _).inter (isClosed_Ici (a := T + r / 2)))).trans
      fun _ ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le (by linarith) h2, (hfI h1).2⟩⟩

private lemma weak_integral_glue_point {t₀ T t₁ M : ℝ} (ht₀T : t₀ < T) (hTt₁ : T < t₁)
    (hM : 0 ≤ M) {A G : ℝ → ℂ} {η : ℝ → ℝ}
    (hηs : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηI : tsupport η ⊆ Set.Ioo t₀ t₁)
    (hAG : ∀ t : ℝ, ‖A t‖ ≤ M ∧ ‖G t‖ ≤ M) (hA_cont : ContinuousAt A T)
    (hi_A : Integrable (fun t : ℝ ↦ -A t * ((deriv η t : ℝ) : ℂ)) volume)
    (hi_G : Integrable (fun t : ℝ ↦ G t * (η t : ℂ)) volume)
    (hleft : ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Set.Ioo t₀ T →
      Integrable (fun t : ℝ ↦ -A t * ((deriv ζ t : ℝ) : ℂ)) volume ∧
        Integrable (fun t : ℝ ↦ G t * (ζ t : ℂ)) volume ∧
        (∫ t : ℝ, (-A t * ((deriv ζ t : ℝ) : ℂ) + G t * (ζ t : ℂ))) = 0)
    (hright : ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Set.Ioo T t₁ →
      Integrable (fun t : ℝ ↦ -A t * ((deriv ζ t : ℝ) : ℂ)) volume ∧
        Integrable (fun t : ℝ ↦ G t * (ζ t : ℂ)) volume ∧
        (∫ t : ℝ, (-A t * ((deriv ζ t : ℝ) : ℂ) + G t * (ζ t : ℂ))) = 0) :
    (∫ t : ℝ, (-A t * ((deriv η t : ℝ) : ℂ) + G t * (η t : ℂ))) = 0 := by
  let β₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hβ₀s : ContDiff ℝ ∞ β₀ := β₀.contDiff
  obtain ⟨D₀, _, hD₀⟩ := norm_le_of_continuous_hasCompactSupport
    (hβ₀s.continuous_deriv (by simp)) β₀.hasCompactSupport.deriv
  obtain ⟨K_η, _, hη_le⟩ := norm_le_of_continuous_hasCompactSupport hηs.continuous hηc
  obtain ⟨K_dη, hK_dη, hdη_le⟩ :=
    norm_le_of_continuous_hasCompactSupport (hηs.continuous_deriv (by simp)) hηc.deriv
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  let denom := 2 * (1 + D₀) * (1 + K_η) + 1; have hdp : 0 < denom := by positivity
  obtain ⟨r₁, hr₁, hA_cl⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hA_cont.tendsto (ε / (3 * denom)) (by positivity))
  let B_rem := 2 * (M * (K_dη + K_η) + ‖A T‖ * (D₀ * K_dη)) + 1
  have hBp : 0 < B_rem := by positivity
  let r := min (min (min (T - t₀) (t₁ - T) / 2) (r₁ / 2)) (min (ε / (3 * B_rem)) 1)
  have hδ₀ : 0 < min (T - t₀) (t₁ - T) := lt_min (sub_pos.mpr ht₀T) (sub_pos.mpr hTt₁)
  have hr_pos : 0 < r :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) one_pos)
  let χ : ℝ → ℝ := fun t ↦ β₀ ((t - T) / r)
  have hχ_s : ContDiff ℝ ∞ χ := hβ₀s.comp ((contDiff_id.sub contDiff_const).div_const r)
  have hχ_out : ∀ t, r ≤ |t - T| → χ t = 0 := fun t ht ↦ β₀.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; change 1 ≤ |(t - T) / r|
    rwa [abs_div, abs_of_pos hr_pos, one_le_div hr_pos])
  have hχ_cpt : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := T - r) (b := T + r)) fun t ht ↦ by
    by_contra h0; rw [Set.mem_Icc, not_and_or, not_le, not_le] at h0
    exact ht (hχ_out t (by rcases h0 with h1 | h2 <;>
      [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith))
  have hdχ : ∀ t, ‖deriv χ t‖ ≤ D₀ / r := fun t ↦ by
    have hcomp : HasDerivAt χ (r⁻¹ * deriv (β₀ : ℝ → ℝ) ((t - T) / r)) t :=
      (HasDerivAt.comp (h₂ := fun s : ℝ ↦ β₀ s) t
        ((hβ₀s.differentiable (by simp)).differentiableAt (x := (t - T) / r)).hasDerivAt
        (((hasDerivAt_id' t).sub_const T).div_const r)).congr_deriv (by ring)
    rw [hcomp.deriv, norm_mul, norm_inv, Real.norm_of_nonneg hr_pos.le, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hD₀ _) hr_pos.le
  obtain ⟨hsplit, hLs, hRs, hLc, hRc, hLI, hRI⟩ := cutoff_lr_props hr_pos hχ_s hηs hηc hηI
    (fun t (ht : |t - T| ≤ r / 2) ↦ β₀.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; change |(t - T) / r| ≤ 1 / 2
      rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]; linarith))
  obtain ⟨hiL1, hiL2, hintL⟩ := hleft _ hLs hLc hLI
  obtain ⟨hiR1, hiR2, hintR⟩ := hright _ hRs hRc hRI
  let ψ : ℝ → ℝ := fun t ↦ χ t * η t
  have hψ : ∀ t, η t - (if t < T then (1 - χ t) * η t else 0) -
      (if T < t then (1 - χ t) * η t else 0) = ψ t := fun t ↦ by dsimp [ψ]; linarith [hsplit t]
  have hdψ : ∀ t, deriv η t - deriv (fun s ↦ if s < T then (1 - χ s) * η s else 0) t -
      deriv (fun s ↦ if T < s then (1 - χ s) * η s else 0) t = deriv ψ t := fun t ↦
    (((((hηs.differentiable (by simp)).differentiableAt.hasDerivAt.sub
      (hLs.differentiable (by simp)).differentiableAt.hasDerivAt).sub
      (hRs.differentiable (by simp)).differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (.of_forall fun s ↦ (hψ s).symm)).deriv).symm
  have hdψ_p : ∀ t, deriv ψ t = deriv χ t * η t + χ t * deriv η t := fun t ↦
    ((hχ_s.differentiable (by simp)).differentiableAt.hasDerivAt.fun_mul
      (hηs.differentiable (by simp)).differentiableAt.hasDerivAt).deriv
  have hcomb : ∀ t, -A t * ((deriv η t : ℝ) : ℂ) + G t * (η t : ℂ) -
      ((-A t * ((deriv (fun s ↦ if s < T then (1 - χ s) * η s else 0) t : ℝ) : ℂ) +
        G t * (if t < T then (1 - χ t) * η t else 0)) +
       (-A t * ((deriv (fun s ↦ if T < s then (1 - χ s) * η s else 0) t : ℝ) : ℂ) +
        G t * (if T < t then (1 - χ t) * η t else 0))) =
      -A t * ((deriv ψ t : ℝ) : ℂ) + G t * (ψ t : ℂ) := fun t ↦ by
    rw [← hψ t, ← hdψ t]; push_cast; ring
  have hs := integral_sub (hi_A.add hi_G) ((hiL1.add hiL2).add (hiR1.add hiR2))
  have ha := integral_add (hiL1.add hiL2) (hiR1.add hiR2)
  simp only [Pi.add_apply] at hs ha; rw [ha, hintL, hintR, add_zero, sub_zero] at hs
  have hi_c0 : Integrable (fun t : ℝ ↦ (-A T * (η T : ℂ)) * ((deriv χ t : ℝ) : ℂ)) volume :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (hχ_s.continuous_deriv (by simp)))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hχ_cpt.deriv.comp_left Complex.ofReal_zero))
  have hc0 : (∫ t : ℝ, (-A T * (η T : ℂ)) * ((deriv χ t : ℝ) : ℂ)) = 0 :=
    integral_eq_zero_of_hasDerivAt_compactSupport
      (continuous_const.mul (Complex.continuous_ofReal.comp (hχ_s.continuous_deriv (by simp))))
      (HasCompactSupport.mul_left (hχ_cpt.comp_left Complex.ofReal_zero)) fun t ↦
        ((hχ_s.differentiable (by simp)).differentiableAt.hasDerivAt.ofReal_comp).const_mul _
  have hind : (∫ t : ℝ, (-A t * ((deriv ψ t : ℝ) : ℂ) + G t * (ψ t : ℂ)) -
        (-A T * (η T : ℂ)) * ((deriv χ t : ℝ) : ℂ)) =
      ∫ t in Set.Icc (T - r) (T + r), (-A t * ((deriv ψ t : ℝ) : ℂ) + G t * (ψ t : ℂ)) -
        (-A T * (η T : ℂ)) * ((deriv χ t : ℝ) : ℂ) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc (T - r) (T + r)
    · dsimp only
      exact (Set.indicator_of_mem ht (fun s ↦ (-A s * ((deriv ψ s : ℝ) : ℂ) + G s * (ψ s : ℂ)) -
        (-A T * (η T : ℂ)) * ((deriv χ s : ℝ) : ℂ))).symm
    · have hgt : r < |t - T| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2 <;>
          [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
      rw [Set.indicator_of_notMem ht]
      dsimp only [ψ]
      rw [hdψ_p t]
      have hdχ0 : deriv χ t = 0 :=
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
          ((isOpen_lt continuous_const
            (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds hgt)
          fun s hs ↦ hχ_out s hs.le)).deriv
      simp [hχ_out t hgt.le, hdχ0]
  rw [hs.symm.trans (MeasureTheory.integral_congr_ae (.of_forall hcomb)), ← sub_zero (∫ t : ℝ, _),
    ← hc0, ← integral_sub
      (((hi_A.add hi_G).sub ((hiL1.add hiL2).add (hiR1.add hiR2))).congr (.of_forall hcomb))
      hi_c0, hind]
  refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := (ε / (3 * denom)) * (D₀ / r) *
      K_η + (‖A T‖ * (D₀ * K_dη) + M * (K_dη + K_η)))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) fun t ht ↦ ?_).trans ?_
  · have hr_r₁ : r < r₁ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have hAd : ‖A t - A T‖ ≤ ε / (3 * denom) := by
      simpa only [dist_eq_norm] using (hA_cl (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hr_r₁])).le
    have hηd : ‖η t - η T‖ ≤ K_dη * r :=
      (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (T - r) (T + r))
        (f := η) (f' := deriv η) (C := K_dη) (x := T) (y := t)
        (fun _ _ ↦ (hηs.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun s _ ↦ hdη_le s) (convex_Icc _ _) ⟨by linarith, by linarith⟩ ht).trans
        (mul_le_mul_of_nonneg_left (by
          simpa [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          hK_dη)
    rw [show (-A t * ((deriv ψ t : ℝ) : ℂ) + G t * (ψ t : ℂ)) -
        (-A T * (η T : ℂ)) * ((deriv χ t : ℝ) : ℂ) =
        (-(A t - A T) * ((deriv χ t : ℝ) : ℂ) * (η t : ℂ) +
          -A T * ((deriv χ t : ℝ) : ℂ) * ((η t - η T : ℝ) : ℂ)) +
        (-A t * (χ t : ℂ) * ((deriv η t : ℝ) : ℂ) + G t * (χ t : ℂ) * (η t : ℂ)) by
      dsimp only [ψ]; rw [hdψ_p t]; push_cast; ring]
    have hχ1 : ‖χ t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg β₀.nonneg]; exact β₀.le_one
    have h1 : ‖-(A t - A T) * ((deriv χ t : ℝ) : ℂ) * (η t : ℂ)‖ ≤
        (ε / (3 * denom)) * (D₀ / r) * K_η := by
      simp only [norm_mul, norm_neg, Complex.norm_real]
      exact mul_le_mul (mul_le_mul hAd (hdχ t) (norm_nonneg _) (by positivity))
        (hη_le t) (norm_nonneg _) (by positivity)
    have h2 : ‖-A T * ((deriv χ t : ℝ) : ℂ) * ((η t - η T : ℝ) : ℂ)‖ ≤
        ‖A T‖ * (D₀ * K_dη) := by
      simp only [norm_mul, norm_neg, Complex.norm_real]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hdχ t) (norm_nonneg _)) hηd
        (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hr_pos.ne'])
    have h3 : ‖-A t * (χ t : ℂ) * ((deriv η t : ℝ) : ℂ) + G t * (χ t : ℂ) * (η t : ℂ)‖ ≤
        M * (K_dη + K_η) := by
      have h3a : ‖-A t * (χ t : ℂ) * ((deriv η t : ℝ) : ℂ)‖ ≤ M * K_dη := by
        simp only [norm_mul, norm_neg, Complex.norm_real]
        exact (mul_le_mul (mul_le_mul (hAG t).1 hχ1 (norm_nonneg _) hM) (hdη_le t)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have h3b : ‖G t * (χ t : ℂ) * (η t : ℂ)‖ ≤ M * K_η := by
        simp only [norm_mul, Complex.norm_real]
        exact (mul_le_mul (mul_le_mul (hAG t).2 hχ1 (norm_nonneg _) hM) (hη_le t)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by linarith)
    have h12 := norm_add_le (-(A t - A T) * ((deriv χ t : ℝ) : ℂ) * (η t : ℂ))
      (-A T * ((deriv χ t : ℝ) : ℂ) * ((η t - η T : ℝ) : ℂ))
    exact (norm_add_le _ _).trans (by linarith)
  · rw [Real.volume_real_Icc_of_le (by linarith), show T + r - (T - r) = 2 * r by ring]
    have ht1 : ((ε / (3 * denom)) * (D₀ / r) * K_η) * (2 * r) ≤ ε / 3 :=
      (by field_simp [hr_pos.ne', hdp.ne'] : _ = (ε / 3) * ((2 * D₀ * K_η) / denom)).trans_le
        (mul_le_of_le_one_right (by positivity)
          ((div_le_one hdp).mpr (by dsimp [denom]; nlinarith)))
    have ht2 : (‖A T‖ * (D₀ * K_dη) + M * (K_dη + K_η)) * (2 * r) ≤ ε / 3 :=
      (by ring : _ = 2 * (‖A T‖ * (D₀ * K_dη) + M * (K_dη + K_η)) * r).trans_le
        ((mul_le_mul (by dsimp [B_rem]; linarith) ((min_le_right _ _).trans (min_le_left _ _))
          hr_pos.le hBp.le).trans_eq (by field_simp [hBp.ne']))
    linarith

private lemma aesm_on_union_split {t₀ T t₁ : ℝ} (f : ℝ → ℂ) (hf0 : ∀ t ∉ Set.Ioo t₀ t₁, f t = 0)
    (hL : AEStronglyMeasurable f (volume.restrict (Set.Ioo t₀ T)))
    (hR : AEStronglyMeasurable f (volume.restrict (Set.Ioo T t₁))) :
    AEStronglyMeasurable f volume := by
  have hcov : Set.Ioo t₀ T ∪ Set.Ioo T t₁ ∪ ({T} ∪ (Set.Ioo t₀ t₁)ᶜ) = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_compl_iff,
      Set.mem_univ, iff_true]
    by_cases h1 : t₀ < t ∧ t < t₁
    · rcases lt_trichotomy t T with h | rfl | h
      · exact Or.inl (Or.inl ⟨h1.1, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨h, h1.2⟩)
    · exact Or.inr (Or.inr h1)
  rw [← Measure.restrict_univ (μ := volume), ← hcov, aestronglyMeasurable_union_iff,
    aestronglyMeasurable_union_iff, aestronglyMeasurable_union_iff]
  exact ⟨⟨hL, hR⟩, ⟨by
      rw [show volume.restrict ({T} : Set ℝ) = 0 by simp [measure_singleton]]
      exact aestronglyMeasurable_zero_measure _,
    aestronglyMeasurable_zero.congr (Filter.eventually_of_mem
      (ae_restrict_mem measurableSet_Ioo.compl) fun t ht ↦ (hf0 t ht).symm)⟩⟩

/-- Distributional gluing of two `IsABWeakSolution`s on `(t₀, T)` and `(T, t₁)` across `t = T`
under modewise Fourier-coefficient continuity at `T` and uniform $L^3(\mathbb{T})$ bounds on `u`
and `ux`. -/
theorem isABWeakSolution_glue_Ioo {a b t₀ T t₁ : ℝ} (ht₀T : t₀ < T) (hTt₁ : T < t₁)
    {u ux : ℝ → AddCircle (2 * Real.pi) → ℝ}
    (hu₁ : IsABWeakSolution a b (Set.Ioo t₀ T) u) (hu₂ : IsABWeakSolution a b (Set.Ioo T t₁) u)
    (hw : ∀ t ∈ Set.Ioo t₀ t₁, HasPeriodicWeakDeriv (u t) (ux t))
    (hu_L3 : ∀ t ∈ Set.Ioo t₀ t₁, MemLp (u t) 3 AddCircle.haarAddCircle)
    (hux_L3 : ∀ t ∈ Set.Ioo t₀ t₁, MemLp (ux t) 3 AddCircle.haarAddCircle)
    (hB : ∃ B : ℝ, ∀ t ∈ Set.Ioo t₀ t₁,
      eLpNorm (u t) 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B ∧
        eLpNorm (ux t) 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B)
    (hcoeff_cont : ∀ n : ℤ,
      ContinuousAt (fun t : ℝ ↦ fourierCoeff (fun x ↦ (u t x : ℂ)) n) T) :
    IsABWeakSolution a b (Set.Ioo t₀ t₁) u := by
  classical
  obtain ⟨B, hB_le⟩ := hB; obtain ⟨C_op, _, hC_op⟩ := exists_abSpatialOp_norm_bound a b B
  rw [isABWeakSolution_iff]; refine ⟨ux, hw, hu_L3, hux_L3, fun φ η hηs hηc hηI ↦ ?_⟩
  let A : ℝ → ℂ := fun t ↦ @dite ℂ (t ∈ Set.Ioo t₀ t₁) (Classical.propDecidable _)
    (fun ht ↦ circlePairing (circleL1ToSobolev ((hu_L3 t ht).integrable (by norm_num))) φ)
    (fun _ ↦ 0)
  let G : ℝ → ℂ := fun t ↦ @dite ℂ (t ∈ Set.Ioo t₀ t₁) (Classical.propDecidable _)
    (fun ht ↦ circlePairing (abSpatialOp a b (hu_L3 t ht) (hux_L3 t ht)) φ) (fun _ ↦ 0)
  let M := ‖circlePairing‖ * C_op * ‖φ‖; have hMn : 0 ≤ M := by positivity
  have hAG : ∀ t : ℝ, ‖A t‖ ≤ M ∧ ‖G t‖ ≤ M := fun t ↦ by
    dsimp only [A, G]; by_cases ht : t ∈ Set.Ioo t₀ t₁
    · obtain ⟨hn1, hn2⟩ := hC_op (hu_L3 t ht) (hux_L3 t ht)
        ((hB_le t ht).1.trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)))
        ((hB_le t ht).2.trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)))
      simp only [ht, ↓reduceDIte]
      exact ⟨(circlePairing.le_opNorm₂ _ _).trans (by dsimp [M]; gcongr),
        (circlePairing.le_opNorm₂ _ _).trans (by dsimp [M]; gcongr)⟩
    · simp only [ht, ↓reduceDIte, norm_zero, hMn, and_self]
  have hsub : ∀ {S : Set ℝ}, S ⊆ Set.Ioo t₀ t₁ → IsABWeakSolution a b S u →
      ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ S →
      Integrable (fun t : ℝ ↦ -A t * ((deriv ζ t : ℝ) : ℂ)) volume ∧
        Integrable (fun t : ℝ ↦ G t * (ζ t : ℂ)) volume ∧
        (∫ t : ℝ, (-A t * ((deriv ζ t : ℝ) : ℂ) + G t * (ζ t : ℂ))) = 0 :=
    fun {S} hsub hsol ζ hζs hζc hζI ↦ by
      obtain ⟨ux', hw', hu', hux', hp'⟩ := isABWeakSolution_iff.mp hsol
      obtain ⟨hi1, hi2, hint⟩ := hp' φ ζ hζs hζc hζI
      have hf1 : ∀ t : ℝ, -A t * ((deriv ζ t : ℝ) : ℂ) =
          -(@dite ℂ (t ∈ S) (Classical.propDecidable _)
            (fun ht ↦ circlePairing (circleL1ToSobolev ((hu' t ht).integrable (by norm_num))) φ)
            (fun _ ↦ 0)) * ((deriv ζ t : ℝ) : ℂ) := fun t ↦ by
        by_cases ht : t ∈ S
        · simp only [A, hsub ht, ht, ↓reduceDIte]
        · simp [deriv_eq_zero_of_notMem_tsupport_glue fun hm ↦ ht (hζI hm)]
      have hf2 : ∀ t : ℝ, G t * (ζ t : ℂ) = (@dite ℂ (t ∈ S) (Classical.propDecidable _)
          (fun ht ↦ circlePairing (abSpatialOp a b (hu' t ht) (hux' t ht)) φ)
          (fun _ ↦ 0)) * (ζ t : ℂ) := fun t ↦ by
        by_cases ht : t ∈ S
        · have ht0 := hsub ht; simp only [G, ht0, ht, ↓reduceDIte]
          rw [abSpatialOp_congr_ae a b (hu_L3 t ht0) (hu' t ht) (hux_L3 t ht0) (hux' t ht)
            .rfl ((hw t ht0).ae_eq (hw' t ht))]
        · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hζI hm)]
      exact ⟨hi1.congr (.of_forall fun t ↦ (hf1 t).symm),
        hi2.congr (.of_forall fun t ↦ (hf2 t).symm),
        (MeasureTheory.integral_congr_ae (.of_forall fun t ↦
          congrArg₂ (· + ·) (hf1 t) (hf2 t))).trans hint⟩
  have hL := hsub (S := Set.Ioo t₀ T) (fun _ ht ↦ ⟨ht.1, ht.2.trans hTt₁⟩) hu₁
  have hR := hsub (S := Set.Ioo T t₁) (fun _ ht ↦ ⟨ht₀T.trans ht.1, ht.2⟩) hu₂
  obtain ⟨hAm_L, hGm_L⟩ := aestronglyMeasurable_of_weak_exhaustion ht₀T fun ζ h1 h2 h3 ↦
    ⟨(hL ζ h1 h2 h3).1, (hL ζ h1 h2 h3).2.1⟩
  obtain ⟨hAm_R, hGm_R⟩ := aestronglyMeasurable_of_weak_exhaustion hTt₁ fun ζ h1 h2 h3 ↦
    ⟨(hR ζ h1 h2 h3).1, (hR ζ h1 h2 h3).2.1⟩
  have hA_cont : ContinuousAt A T := by
    have hT_mem : T ∈ Set.Ioo t₀ t₁ := ⟨ht₀T, hTt₁⟩
    let B₀ := max B 0; have hB₀ : 0 ≤ B₀ := le_max_right B 0
    have hA_tsum : ∀ t ∈ Set.Ioo t₀ t₁,
        A t = ∑' n : ℤ, fourierCoeff (fun x ↦ (u t x : ℂ)) n * φ.coeff (-n) := fun t ht ↦ by
      simp only [A, ht, ↓reduceDIte, circlePairing_apply]
      exact tsum_congr fun n ↦ by rw [coeff_circleL1ToSobolev]
    rw [ContinuousAt, hA_tsum T hT_mem]
    refine (tendsto_tsum_of_dominated_convergence
        ((TauCeti.CircleSobolev.summable_norm_coeff (by norm_num) φ).comp_injective
          neg_injective |>.mul_left B₀)
        (fun n ↦ (hcoeff_cont n).mul_const (φ.coeff (-n))) ?_).congr'
      (by filter_upwards [isOpen_Ioo.mem_nhds hT_mem] with t ht; exact (hA_tsum t ht).symm)
    filter_upwards [isOpen_Ioo.mem_nhds hT_mem] with t ht n; rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_congr_ae (.of_forall fun _ ↦ by simp [fourier_apply])).le.trans
        (integral_norm_le_of_eLpNorm_three_le hB₀ (hu_L3 t ht)
          ((hB_le t ht).1.trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)))).1))
      (norm_nonneg _)
  have hdη_cont : Continuous (deriv η) := hηs.continuous_deriv (by simp)
  have hi_A : Integrable (fun t : ℝ ↦ -A t * ((deriv η t : ℝ) : ℂ)) volume :=
    ((hdη_cont.norm.integrable_of_hasCompactSupport hηc.deriv.norm).const_mul M).mono'
      ((aesm_on_union_split A (fun t ht ↦ by simp only [A, ht, ↓reduceDIte]) hAm_L hAm_R).neg.mul
        (Complex.continuous_ofReal.comp hdη_cont).aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [norm_mul, norm_neg, Complex.norm_real]; gcongr; exact (hAG t).1)
  have hi_G : Integrable (fun t : ℝ ↦ G t * (η t : ℂ)) volume :=
    ((hηs.continuous.norm.integrable_of_hasCompactSupport hηc.norm).const_mul M).mono'
      ((aesm_on_union_split G (fun t ht ↦ by simp only [G, ht, ↓reduceDIte]) hGm_L hGm_R).mul
        (Complex.continuous_ofReal.comp hηs.continuous).aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [norm_mul, Complex.norm_real]; gcongr; exact (hAG t).2)
  exact ⟨hi_A, hi_G, weak_integral_glue_point ht₀T hTt₁ hMn hηs hηc hηI hAG hA_cont hi_A hi_G hL hR⟩

/-- Gluing two weak solutions on `(0, T)` and `(T, 2 * T)` into an `H^s(𝕋)` Cauchy solution
`IsABCauchySolution a b s (U 0) (2 * T) U` when `U` is continuous on `[0, 2 * T]`, matches the
Fourier coefficients of `u`, and `u, ux` are uniformly bounded in `L³(AddCircle (2 * π))`. -/
theorem isABCauchySolution_of_glue_Ioo {a b s T : ℝ} (hT : 0 < T)
    {u ux : ℝ → AddCircle (2 * Real.pi) → ℝ} {U : ℝ → TauCeti.CircleSobolev s ℂ}
    (hU_cont : ContinuousOn U (Set.Icc 0 (2 * T)))
    (hu₁ : IsABWeakSolution a b (Set.Ioo 0 T) u) (hu₂ : IsABWeakSolution a b (Set.Ioo T (2 * T)) u)
    (hw : ∀ t ∈ Set.Ioo 0 (2 * T), HasPeriodicWeakDeriv (u t) (ux t))
    (hu_L3 : ∀ t ∈ Set.Icc 0 (2 * T), MemLp (u t) 3 AddCircle.haarAddCircle)
    (hux_L3 : ∀ t ∈ Set.Ioo 0 (2 * T), MemLp (ux t) 3 AddCircle.haarAddCircle)
    (hB : ∃ B : ℝ, ∀ t ∈ Set.Ioo 0 (2 * T),
      eLpNorm (u t) 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B ∧
        eLpNorm (ux t) 3 AddCircle.haarAddCircle ≤ ENNReal.ofReal B)
    (hU_coeff : ∀ t ∈ Set.Icc 0 (2 * T), ∀ n : ℤ,
      (U t).coeff n = fourierCoeff (fun x ↦ (u t x : ℂ)) n) :
    IsABCauchySolution a b s (U 0) (2 * T) U := by
  have hT_nhds : Set.Icc 0 (2 * T) ∈ 𝓝 T :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hT, by linarith⟩) Set.Ioo_subset_Icc_self
  rw [isABCauchySolution_iff]
  refine ⟨by linarith, hU_cont, rfl, u, isABWeakSolution_glue_Ioo hT (by linarith) hu₁ hu₂ hw
    (fun t ht ↦ hu_L3 t (Set.Ioo_subset_Icc_self ht)) hux_L3 hB fun n ↦
      ((TauCeti.CircleSobolev.coeffCLM n).continuous.continuousAt.comp
        (hU_cont.continuousAt hT_nhds)).congr (Filter.eventually_of_mem hT_nhds fun t ht ↦
          (TauCeti.CircleSobolev.coeffCLM_apply n (U t)).trans (hU_coeff t ht n)),
    fun t ht ↦ ⟨hu_L3 t ht, hU_coeff t ht⟩⟩

end Papers.arxiv_2003_09250

end
