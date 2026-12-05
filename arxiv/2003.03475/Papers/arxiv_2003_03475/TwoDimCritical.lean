module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Beta Critical for the
   Schrodinger Operator with Delta Potential", arXiv:2003.03475 (v1),
   https://arxiv.org/abs/2003.03475. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_03475.TwoDimVariational
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.YangChuRatio

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.IntermediateValue

/-!
# 2D Critical Coupling Constant for the Exterior Circle Delta-Potential Problem

Exact dispersion analysis and sharp critical coupling characterization for the two-dimensional
exterior Dirichlet Schrödinger operator `-Δ u - β δ_{1 + a} u = λ u` on
`{x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖}` (`a > 0`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_03475.lt_trueCircleCoupling`,
  `Papers.arxiv_2003_03475.tendsto_trueCircleCoupling_atTop`,
  `Papers.arxiv_2003_03475.continuousOn_trueCircleCoupling`,
  `Papers.arxiv_2003_03475.tendsto_trueCircleCoupling_nhdsGT_zero`:
  strict lower bound `k < trueCircleCoupling a k`, divergence as `k → +∞`, continuity on
  `(0, ∞)`, and small-argument limit `1 / ((1 + a) * log (1 + a))` as `k → 0⁺`.
* `Papers.arxiv_2003_03475.hasTwoDimCircleNegEigen_iff_gt`,
  `Papers.arxiv_2003_03475.isCriticalCoupling_twoDimCircle`,
  `Papers.arxiv_2003_03475.betaCritical_twoDimCircle`,
  `Papers.arxiv_2003_03475.betaCritical_twoDimCircle_pos`:
  exact threshold equivalence `hasTwoDimCircleNegEigen a β ↔ 1 / ((1 + a) * log (1 + a)) < β`,
  identification of `betaCritical (hasTwoDimCircleNegEigen a) = 1 / ((1 + a) * log (1 + a))`,
  and positivity `0 < β_{cr}`.
* `Papers.arxiv_2003_03475.paperReducedCoupling_bounds`:
  the two-sided Yang–Chu bounds on `paperReducedCoupling a k` from `\label{eq130}` of the paper.

## Source correspondence

Corresponds to `beta_critical.tex` (`arXiv:2003.03475v1`),
Section 3.
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real

namespace Papers.arxiv_2003_03475

private lemma hasDerivAt_besselI_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 x) x := by
  simpa using Real.hasDerivAt_besselI 0 hx.ne'

private lemma tendsto_self_mul_besselK_zero_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * Real.besselK 0 x) (𝓝[>] 0) (𝓝 0) := by
  have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  have hmul_log : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun x : ℝ ↦ x * (Real.log 2 + Real.exp (-1))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const
      (Real.log 2 + Real.exp (-1))
  have hub :
      Tendsto (fun x : ℝ ↦ x * (Real.log 2 + Real.exp (-1)) - x * Real.log x) (𝓝[>] 0)
        (𝓝 0) := by
    simpa using h1.sub hmul_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hub ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_nonneg hx.le (Real.besselK_pos 0 hx).le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_two] with x hx
    have hle := Real.besselK_zero_le_log_two_div_add_exp_neg_one hx.1 hx.2.le
    rw [Real.log_div two_ne_zero hx.1.ne'] at hle
    nlinarith [hx.1]

private lemma tendsto_besselK_zero_mul_besselI_sub_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℝ ↦ Real.besselK 0 k * (Real.besselI 0 (k * (1 + a)) - Real.besselI 0 k))
      (𝓝[>] 0) (𝓝 0) := by
  have hI1_cont : Continuous (Real.besselI 1) := by
    simpa using Real.continuous_besselI_natCast 1
  have hI0_cont : Continuous (Real.besselI 0) := by
    simpa using Real.continuous_besselI_natCast 0
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
    (hI1_cont.continuousOn : ContinuousOn (Real.besselI 1) (Set.Icc 0 (1 + a)))
  let M : ℝ := max M₀ 0
  have hM : ∀ y ∈ Set.Icc (0 : ℝ) (1 + a), Real.besselI 1 y ≤ M := fun y hy ↦
    (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left M₀ 0)
  have hub : Tendsto (fun k : ℝ ↦ (M * a) * (k * Real.besselK 0 k)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_self_mul_besselK_zero_nhdsGT_zero.const_mul (M * a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk
    have hk_lt : k < k * (1 + a) := by nlinarith [hk.1]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (Real.besselI 0) (Real.besselI 1)
      hk_lt hI0_cont.continuousOn fun t ht ↦ hasDerivAt_besselI_zero (hk.1.trans ht.1)
    have hc_pos : 0 < c := hk.1.trans hc_mem.1
    have hI1c_pos : 0 < Real.besselI 1 c := Real.besselI_pos (by norm_num) hc_pos
    have hka_pos : 0 < k * (1 + a) - k := by linarith
    have hdiff : Real.besselI 0 (k * (1 + a)) - Real.besselI 0 k =
        Real.besselI 1 c * (k * (1 + a) - k) :=
      ((eq_div_iff hka_pos.ne').mp hc_eq).symm
    have hK_pos : 0 < Real.besselK 0 k := Real.besselK_pos 0 hk.1
    nlinarith [mul_pos hI1c_pos hka_pos]
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk
    have hk_lt : k < k * (1 + a) := by nlinarith [hk.1]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (Real.besselI 0) (Real.besselI 1)
      hk_lt hI0_cont.continuousOn fun t ht ↦ hasDerivAt_besselI_zero (hk.1.trans ht.1)
    have hc_mem' : c ∈ Set.Icc (0 : ℝ) (1 + a) :=
      ⟨(hk.1.trans hc_mem.1).le, by nlinarith [hc_mem.2, hk.2]⟩
    have hka_pos : 0 < k * (1 + a) - k := by linarith
    have hdiff : Real.besselI 0 (k * (1 + a)) - Real.besselI 0 k =
        Real.besselI 1 c * (k * a) := by
      have h1 := ((eq_div_iff hka_pos.ne').mp hc_eq).symm
      linarith [show k * (1 + a) - k = k * a by ring]
    have hK_pos : 0 < Real.besselK 0 k := Real.besselK_pos 0 hk.1
    rw [hdiff]
    have hle : Real.besselI 1 c * (k * a) ≤ M * (k * a) :=
      mul_le_mul_of_nonneg_right (hM c hc_mem') (mul_pos hk.1 ha).le
    calc Real.besselK 0 k * (Real.besselI 1 c * (k * a))
        ≤ Real.besselK 0 k * (M * (k * a)) := mul_le_mul_of_nonneg_left hle hK_pos.le
      _ = (M * a) * (k * Real.besselK 0 k) := by ring

private lemma tendsto_circleRadialDet_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (circleRadialDet a) (𝓝[>] 0) (𝓝 (Real.log (1 + a))) := by
  have hI0 : Tendsto (Real.besselI 0) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
    simpa [Real.besselI_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hKsub : Tendsto (fun k : ℝ ↦ Real.besselK 0 k - Real.besselK 0 (k * (1 + a)))
      (𝓝[>] 0) (𝓝 (Real.log (1 + a))) :=
    (Real.tendsto_besselK_zero_sub_mul_nhdsGT_zero (by linarith : 0 < 1 + a)).congr fun k ↦ by
      rw [mul_comm (1 + a) k]
  have hsum : Tendsto (fun k : ℝ ↦
      Real.besselI 0 k * (Real.besselK 0 k - Real.besselK 0 (k * (1 + a))) +
        Real.besselK 0 k * (Real.besselI 0 (k * (1 + a)) - Real.besselI 0 k))
      (𝓝[>] 0) (𝓝 (1 * Real.log (1 + a) + 0)) :=
    (hI0.mul hKsub).add (tendsto_besselK_zero_mul_besselI_sub_nhdsGT_zero ha)
  rw [one_mul, add_zero] at hsum
  exact hsum.congr fun k ↦ by rw [circleRadialDet_def]; ring

/-- Strict lower bound `k < trueCircleCoupling a k` for all `a > 0` and `k > 0`. -/
theorem lt_trueCircleCoupling {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    k < trueCircleCoupling a k := by
  have hr : 0 < 1 + a := by linarith
  have hka : 0 < k * (1 + a) := mul_pos hk hr
  have hI1 : 0 < Real.besselI 1 (k * (1 + a)) := Real.besselI_pos (by norm_num) hka
  have hK0k : 0 < Real.besselK 0 k := Real.besselK_pos 0 hk
  have hI0k : 0 < Real.besselI 0 k := Real.besselI_zero_left_pos k
  have hK1ka : 0 < Real.besselK 1 (k * (1 + a)) := Real.besselK_pos 1 hka
  have hdet : 0 < circleRadialDet a k := circleRadialDet_pos ha hk
  have hin_pos : 0 < deriv (radialCircleInner a k) (1 + a) := by
    rw [(hasDerivAt_radialCircleInner hk hr).deriv]
    positivity
  have hrat : 1 + 1 / (2 * (k * (1 + a) + 1 / 4)) <
      Real.besselK 1 (k * (1 + a)) / Real.besselK 0 (k * (1 + a)) :=
    Real.one_add_inv_two_mul_add_one_fourth_lt_besselK_one_div_zero hka
  have hgt1 : 1 < Real.besselK 1 (k * (1 + a)) / Real.besselK 0 (k * (1 + a)) := by
    have hpos : 0 < 1 / (2 * (k * (1 + a) + 1 / 4)) := by positivity
    linarith
  have hout : deriv (radialCircleOuter a k) (1 + a) < -k := by
    rw [(hasDerivAt_radialCircleOuter hk hr).deriv]
    have hmul : k * 1 < k * (Real.besselK 1 (k * (1 + a)) / Real.besselK 0 (k * (1 + a))) :=
      mul_lt_mul_of_pos_left hgt1 hk
    linarith [show -k * Real.besselK 1 (k * (1 + a)) / Real.besselK 0 (k * (1 + a)) =
      -(k * (Real.besselK 1 (k * (1 + a)) / Real.besselK 0 (k * (1 + a)))) by ring]
  rw [← deriv_radialCircleProfile_inner_sub_outer ha hk]
  linarith

/-- Divergence `trueCircleCoupling a k → +∞` as `k → +∞` for `a > 0`. -/
theorem tendsto_trueCircleCoupling_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (trueCircleCoupling a) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  exact (lt_trueCircleCoupling ha hk).le

/-- Continuity of `k ↦ trueCircleCoupling a k` on `(0, ∞)` for `a > 0`. -/
theorem continuousOn_trueCircleCoupling {a : ℝ} (ha : 0 < a) :
    ContinuousOn (trueCircleCoupling a) (Set.Ioi 0) := by
  have hK : ContinuousOn (Real.besselK 0) (Set.Ioi 0) :=
    (Real.contDiffOn_besselK_Ioi 0).continuousOn
  have hKa : ContinuousOn (fun k : ℝ ↦ Real.besselK 0 (k * (1 + a))) (Set.Ioi 0) :=
    hK.comp (continuous_id.mul continuous_const).continuousOn fun k hk ↦
      mul_pos hk (by linarith)
  have hI : Continuous (Real.besselI 0) := by
    simpa using Real.continuous_besselI_natCast 0
  have hIa : Continuous (fun k : ℝ ↦ Real.besselI 0 (k * (1 + a))) :=
    hI.comp (continuous_id.mul continuous_const)
  have hdet_cont : ContinuousOn (circleRadialDet a) (Set.Ioi 0) := by
    have heq : circleRadialDet a = fun k ↦
        Real.besselK 0 k * Real.besselI 0 (k * (1 + a)) -
          Real.besselI 0 k * Real.besselK 0 (k * (1 + a)) :=
      funext fun k ↦ circleRadialDet_def a k
    rw [heq]
    exact (hK.mul hIa.continuousOn).sub (hI.continuousOn.mul hKa)
  have h_eq : trueCircleCoupling a = fun k ↦
      Real.besselK 0 k / ((1 + a) * Real.besselK 0 (k * (1 + a)) * circleRadialDet a k) := by
    ext k
    rw [trueCircleCoupling_def, circleRadialDet_def]
  rw [h_eq]
  refine hK.div ((continuousOn_const.mul hKa).mul hdet_cont) fun k hk ↦ ?_
  have hKa_pos : 0 < Real.besselK 0 (k * (1 + a)) :=
    Real.besselK_pos 0 (mul_pos hk (by linarith))
  have hdet_pos : 0 < circleRadialDet a k := circleRadialDet_pos ha hk
  positivity

/-- Small-argument limit `trueCircleCoupling a k → 1 / ((1 + a) * log (1 + a))` as `k → 0⁺`
for `a > 0`. -/
theorem tendsto_trueCircleCoupling_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (trueCircleCoupling a) (𝓝[>] 0) (𝓝 (1 / ((1 + a) * Real.log (1 + a)))) := by
  have hnum : Tendsto (fun k : ℝ ↦ Real.besselK 0 k / Real.besselK 0 (k * (1 + a)))
      (𝓝[>] 0) (𝓝 1) :=
    (Real.tendsto_besselK_zero_div_mul_nhdsGT_zero (by linarith : 0 < 1 + a)).congr fun k ↦ by
      rw [mul_comm (1 + a) k]
  have hden : Tendsto (fun k : ℝ ↦ (1 + a) * circleRadialDet a k)
      (𝓝[>] 0) (𝓝 ((1 + a) * Real.log (1 + a))) :=
    (tendsto_circleRadialDet_nhdsGT_zero ha).const_mul (1 + a)
  have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  have hden_ne : (1 + a) * Real.log (1 + a) ≠ 0 := by positivity
  refine (hnum.div hden hden_ne).congr fun k ↦ ?_
  dsimp only [Pi.div_apply]
  rw [trueCircleCoupling_def, circleRadialDet_def, div_div, mul_left_comm, ← mul_assoc]

/-- Sharp threshold equivalence for negative eigenvalues of the 2D exterior Dirichlet circle
delta-potential Schrödinger operator (`a > 0`):
`hasTwoDimCircleNegEigen a β ↔ 1 / ((1 + a) * log (1 + a)) < β`. -/
theorem hasTwoDimCircleNegEigen_iff_gt {a β : ℝ} (ha : 0 < a) :
    hasTwoDimCircleNegEigen a β ↔ 1 / ((1 + a) * Real.log (1 + a)) < β := by
  rw [hasTwoDimCircleNegEigen_iff]
  constructor
  · rintro ⟨lam, hlam, u, hu⟩
    let k : ℝ := Real.sqrt (-lam)
    have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
    have hlam_eq : lam = -(k ^ 2) := by
      dsimp [k]
      rw [Real.sq_sqrt (neg_pos.mpr hlam).le, neg_neg]
    rw [hlam_eq] at hu
    exact one_div_add_mul_log_lt_of_isCircleDeltaDirichletEigen ha hk hu
  · intro hgt
    obtain ⟨k₁, hk₁_pos, hk₁_lt⟩ :=
      ((eventually_mem_nhdsWithin).and
        ((tendsto_trueCircleCoupling_nhdsGT_zero ha).eventually (Iio_mem_nhds hgt))).exists
    change 0 < k₁ at hk₁_pos
    let k₂ : ℝ := max k₁ β + 1
    have hk₁₂ : k₁ ≤ k₂ := by dsimp [k₂]; linarith [le_max_left k₁ β]
    have hk₂_pos : 0 < k₂ := lt_of_lt_of_le hk₁_pos hk₁₂
    have hk₂_lt : β < trueCircleCoupling a k₂ :=
      lt_trans (by dsimp [k₂]; linarith [le_max_right k₁ β]) (lt_trueCircleCoupling ha hk₂_pos)
    have hcont : ContinuousOn (trueCircleCoupling a) (Set.Icc k₁ k₂) :=
      (continuousOn_trueCircleCoupling ha).mono fun k hk ↦ hk₁_pos.trans_le hk.1
    obtain ⟨k, hk_mem, hk_eq⟩ := intermediate_value_Ioo hk₁₂ hcont ⟨hk₁_lt, hk₂_lt⟩
    have hk_pos : 0 < k := hk₁_pos.trans hk_mem.1
    refine ⟨-(k ^ 2), neg_lt_zero.mpr (sq_pos_of_pos hk_pos), twoDimCircleEigen a k, ?_⟩
    rw [← hk_eq]
    exact isCircleDeltaDirichletEigen_twoDimCircleEigen ha hk_pos

/-- `1 / ((1 + a) * log (1 + a))` satisfies `IsCriticalCoupling` for the 2D exterior Dirichlet
circle delta-potential problem (`a > 0`). -/
theorem isCriticalCoupling_twoDimCircle {a : ℝ} (ha : 0 < a) :
    IsCriticalCoupling (hasTwoDimCircleNegEigen a) (1 / ((1 + a) * Real.log (1 + a))) := by
  rw [isCriticalCoupling_def]
  have hlog : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  refine ⟨by positivity, fun β _ hlt hneg ↦ ?_, fun β hgt ↦ ?_⟩
  · exact not_lt_of_gt ((hasTwoDimCircleNegEigen_iff_gt ha).mp hneg) hlt
  · exact (hasTwoDimCircleNegEigen_iff_gt ha).mpr hgt

/-- Exact critical coupling `betaCritical (hasTwoDimCircleNegEigen a) = 1 / ((1 + a) * log (1 + a))`
for `a > 0`. -/
theorem betaCritical_twoDimCircle {a : ℝ} (ha : 0 < a) :
    betaCritical (hasTwoDimCircleNegEigen a) = 1 / ((1 + a) * Real.log (1 + a)) :=
  (isCriticalCoupling_twoDimCircle ha).betaCritical_eq

/-- Strict positivity `0 < betaCritical (hasTwoDimCircleNegEigen a)` for `a > 0`. -/
theorem betaCritical_twoDimCircle_pos {a : ℝ} (ha : 0 < a) :
    0 < betaCritical (hasTwoDimCircleNegEigen a) := by
  rw [betaCritical_twoDimCircle ha]
  have hlog : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  positivity

/-- Two-sided Yang–Chu bounds on the reduced coupling curve `paperReducedCoupling a k` for
`a > 0`, `k > 0`, `1 / 4 ≤ p`, and `q = 0` (`\label{eq130}` of `arXiv:2003.03475v1`). -/
theorem paperReducedCoupling_bounds {a k p q : ℝ} (ha : 0 < a) (hk : 0 < k) (hp : 1 / 4 ≤ p)
    (hq : q = 0) :
    1 / (2 * ((1 + a) + p / k)) < paperReducedCoupling a k ∧
      paperReducedCoupling a k < 1 / (2 * ((1 + a) + q / k)) := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hka : 0 < k * (1 + a) := mul_pos hk (by linarith)
  obtain ⟨hlb, hub⟩ :=
    (Real.besselK_one_div_zero_double_ineq_iff hp0 hq0).mpr ⟨hp, hq⟩ (k * (1 + a)) hka
  have hlb' : 1 / (2 * (k * (1 + a) + p)) <
      -1 + Real.besselK 1 (k * (1 + a)) / Real.besselK 0 (k * (1 + a)) := by
    linarith
  have hub' : -1 + Real.besselK 1 (k * (1 + a)) / Real.besselK 0 (k * (1 + a)) <
      1 / (2 * (k * (1 + a) + q)) := by
    linarith
  have hden_p : (1 + a) + p / k ≠ 0 := by positivity
  have hden_q : (1 + a) + q / k ≠ 0 := by positivity
  have hden_kp : k * (1 + a) + p ≠ 0 := by positivity
  have hden_kq : k * (1 + a) + q ≠ 0 := by positivity
  rw [paperReducedCoupling_apply]
  refine ⟨?_, ?_⟩
  · have heq : 1 / (2 * ((1 + a) + p / k)) = k * (1 / (2 * (k * (1 + a) + p))) := by
      field_simp [hk.ne', hden_p, hden_kp]
    rw [heq]
    exact mul_lt_mul_of_pos_left hlb' hk
  · have heq : 1 / (2 * ((1 + a) + q / k)) = k * (1 / (2 * (k * (1 + a) + q))) := by
      field_simp [hk.ne', hden_q, hden_kq]
    rw [heq]
    exact mul_lt_mul_of_pos_left hub' hk

end Papers.arxiv_2003_03475
