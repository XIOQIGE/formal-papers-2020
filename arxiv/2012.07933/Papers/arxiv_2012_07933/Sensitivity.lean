module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_07933.Regularity
public import Papers.arxiv_2012_07933.Thresholds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Threshold Convexity and Second-Order Sensitivity Bounds

This module develops differentiability, inverse-threshold convexity, and second-order CDF
sensitivity estimates for both single-dimensional thresholds `thresholdFun` and weighted-sum
thresholds `weightedThreshold` in `arXiv:2012.07933`.

## Main declarations

* `hasDerivAt_intSize`, `strictMonoOn_intSize`, `hasDerivAt_thresholdFun_toReal`,
  `hasDerivAt_inv_thresholdFun_toReal`, `hasDerivAt_cdf_thresholdFun`: regularity and derivatives
  of the single-dimensional threshold inversion map under `IsTypicalClass`.
* `convexOn_inv_thresholdFun`, `convexOn_inv_thresholdFun_shift`: convexity of the reciprocal
  1D threshold and its linear shift.
* `cdfExt_thresholdFun_sub_le`, `cdfExt_thresholdFun_sub_le_div`: second-order CDF sensitivity
  estimate for single-dimensional thresholds.
* `weightedIntSize`, `weightedThreshold`, `weightedIntSize_weightedThreshold_eq`: weighted
  first-moment functional and its generalized inverse.
* `hasDerivAt_weightedIntSize`, `strictMonoOn_weightedIntSize`,
  `hasDerivAt_weightedThreshold_toReal`, `hasDerivAt_inv_weightedThreshold_toReal`,
  `convexOn_inv_weightedThreshold`: derivatives and reciprocal-threshold convexity for weighted-sum
  thresholds.
* `weighted_secondOrder_sensitivity_bound`: second-order weighted CDF sensitivity estimate for the
  resource-independent adaptive threshold policy.
* `uniformUnit_twoType_witness`: concrete two-type witness confirming joint satisfiability of the
  weighted-sum hypotheses on `TauCeti.Probability.uniformMeasure 0 1`.

## Source correspondence

* Lemma `\ref{newlemma1}` (`arXiv:2012.07933`): `convexOn_inv_thresholdFun` and
  `convexOn_inv_thresholdFun_shift`.
* Lemma `\ref{newlemma2}` (`arXiv:2012.07933`): `cdfExt_thresholdFun_sub_le` and
  `cdfExt_thresholdFun_sub_le_div`.
* Lemma `\ref{aplemma2}` (`arXiv:2012.07933`): `convexOn_inv_weightedThreshold`.
* Appendix F equation `\eqref{20202}` and following bound (`arXiv:2012.07933`):
  `weighted_secondOrder_sensitivity_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_07933

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Generic threshold inversion and second-order sensitivity helpers -/

section GenericThresholdHelpers

private lemma setIntegral_Ioc_id_eq_intSize_sub (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, u ∂μ = intSize μ b - intSize μ a := by
  have h1 := setIntegral_thresholdFun_diff μ (ENNReal.ofReal_le_ofReal hab) ENNReal.ofReal_lt_top
  rw [ENNReal.toReal_ofReal (ha.trans hab), ENNReal.toReal_ofReal ha] at h1
  refine Eq.trans ?_ h1
  congr 2
  ext u
  simp only [Set.mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mpr h1, ENNReal.ofReal_le_ofReal h2⟩
  · intro ⟨h1, h2⟩
    have hu_pos : 0 < u := ENNReal.ofReal_pos.mp (bot_le.trans_lt h1)
    exact ⟨(ENNReal.ofReal_lt_ofReal_iff hu_pos).mp h1,
      (ENNReal.ofReal_le_ofReal_iff (ha.trans hab)).mp h2⟩

private lemma genThreshold_mono (Φ : ℝ → ℝ) :
    Monotone (fun y ↦ ⨅ (t : ℝ≥0) (_ : y ≤ Φ (t : ℝ)), (t : ℝ≥0∞)) :=
  fun _ _ hy ↦ le_iInf₂ fun t ht ↦ iInf₂_le t (hy.trans ht)

private lemma genThreshold_of_nonpos {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0) {y : ℝ} (hy : y ≤ 0) :
    (⨅ (t : ℝ≥0) (_ : y ≤ Φ (t : ℝ)), (t : ℝ≥0∞)) = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 : y ≤ Φ ((0 : ℝ≥0) : ℝ) := by simpa [hΦ0] using hy
  simpa using (iInf₂_le (0 : ℝ≥0) h0 :
    (⨅ (t : ℝ≥0) (_ : y ≤ Φ (t : ℝ)), (t : ℝ≥0∞)) ≤ ((0 : ℝ≥0) : ℝ≥0∞))

private lemma genThreshold_eq_top_iff (Φ : ℝ → ℝ) (y : ℝ) :
    (⨅ (t : ℝ≥0) (_ : y ≤ Φ (t : ℝ)), (t : ℝ≥0∞)) = ⊤ ↔ ∀ t : ℝ≥0, Φ (t : ℝ) < y := by
  constructor
  · intro htop t
    by_contra hle
    push Not at hle
    exact ((iInf₂_le t hle).trans_lt ENNReal.coe_lt_top).ne htop
  · exact fun hlt ↦ iInf_eq_top.mpr fun t ↦ iInf_eq_top.mpr fun ht ↦ absurd ht (hlt t).not_ge

private lemma genThreshold_le_of_le (Φ : ℝ → ℝ) {t y : ℝ} (ht : 0 ≤ t) (hty : y ≤ Φ t) :
    (⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)) ≤ ENNReal.ofReal t := by
  rw [ENNReal.ofReal_eq_coe_nnreal ht]
  exact iInf₂_le (⟨t, ht⟩ : ℝ≥0) hty

private lemma le_genThreshold_of_lt {Φ : ℝ → ℝ} (hΦ_mono : Monotone Φ) {t y : ℝ}
    (h : Φ t < y) :
    ENNReal.ofReal t ≤ ⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞) := by
  refine le_iInf₂ fun r hr ↦ ?_
  have hr_gt : t < (r : ℝ) := by
    by_contra hle
    push Not at hle
    have := hΦ_mono hle
    linarith
  exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr hr_gt.le

private lemma apply_genThreshold_toReal_eq {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΦ_mono : Monotone Φ) (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) {y : ℝ} (hy : 0 ≤ y)
    (htop : (⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)) < ⊤) :
    Φ (⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)).toReal = y := by
  set z := ⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)
  set t := z.toReal
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hzt : ENNReal.ofReal t = z := ENNReal.ofReal_toReal htop.ne
  have hle_y : y ≤ Φ t := by
    have hseq : ∀ n : ℕ, y ≤ Φ (t + 1 / (n + 1 : ℝ)) := by
      intro n
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hlt_z : z < ENNReal.ofReal (t + 1 / (n + 1 : ℝ)) := by
        rw [← hzt]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hex : ∃ x : ℝ≥0, y ≤ Φ (x : ℝ) ∧ (x : ℝ) < t + 1 / (n + 1 : ℝ) := by
        by_contra hno
        push Not at hno
        have hbound : ENNReal.ofReal (t + 1 / (n + 1 : ℝ)) ≤ z := by
          refine le_iInf₂ fun x hx ↦ ?_
          rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
          exact hno x hx
        exact hlt_z.not_ge hbound
      obtain ⟨x, hx_int, hx_lt⟩ := hex
      exact hx_int.trans (hΦ_mono hx_lt.le)
    have htend : Tendsto (fun n : ℕ ↦ t + 1 / (n + 1 : ℝ)) atTop (𝓝[Set.Ici 0] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (by positivity)⟩
      simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto ((hΦ_cont t ht0).tendsto.comp htend) (Eventually.of_forall hseq)
  have hy_le : Φ t ≤ y := by
    by_contra hlt
    push Not at hlt
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · rw [← ht_zero, hΦ0] at hlt; linarith
      · exact ht_pos
    have hcont_t := (hΦ_cont t ht0).tendsto
    rw [Metric.tendsto_nhdsWithin_nhds] at hcont_t
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_t (Φ t - y) (sub_pos.mpr hlt)
    set s := max 0 (t - min (δ / 2) (t / 2))
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs_lt : s < t := max_lt ht_pos (by
      have : 0 < min (δ / 2) (t / 2) := lt_min (half_pos hδ_pos) (half_pos ht_pos)
      linarith)
    have hdist_st : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
      linarith [le_max_right (0 : ℝ) (t - min (δ / 2) (t / 2)), min_le_left (δ / 2) (t / 2)]
    have hdist_int := hδ hs0 hdist_st
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hΦ_mono hs_lt.le))]
      at hdist_int
    have hle_z : z ≤ ENNReal.ofReal s := genThreshold_le_of_le Φ hs0 (by linarith)
    have hlt_z : ENNReal.ofReal s < z := by
      rw [← hzt]; exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hs_lt
    exact hlt_z.not_ge hle_z
  exact le_antisymm hy_le hle_y

private lemma genThreshold_toReal_mem_Icc {Φ : ℝ → ℝ}
    {B y : ℝ} (hB : 0 ≤ B) (hy : y ≤ Φ B) :
    (⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)).toReal ∈ Set.Icc 0 B :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hB (genThreshold_le_of_le Φ hB hy)⟩

private lemma genThreshold_toReal_mem_Ioo {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΦ_mono : Monotone Φ) (hΦ_cont : ContinuousOn Φ (Set.Ici 0))
    {B y : ℝ} (hB : 0 ≤ B) (hy : y ∈ Set.Ioo 0 (Φ B)) :
    (⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)).toReal ∈ Set.Ioo 0 B := by
  have hmem := genThreshold_toReal_mem_Icc hB hy.2.le
  have htop : (⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)) < ⊤ :=
    (genThreshold_le_of_le Φ hB hy.2.le).trans_lt ENNReal.ofReal_lt_top
  have heq := apply_genThreshold_toReal_eq hΦ0 hΦ_mono hΦ_cont hy.1.le htop
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ ?_, lt_of_le_of_ne hmem.2 fun hB_eq ↦ ?_⟩
  · rw [← h0, hΦ0] at heq; exact hy.1.ne heq
  · rw [hB_eq] at heq; exact hy.2.ne' heq

private lemma genThreshold_toReal_apply_eq {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΦ_mono : Monotone Φ) (hΦ_cont : ContinuousOn Φ (Set.Ici 0))
    {B : ℝ} (hΦ_strict : StrictMonoOn Φ (Set.Icc 0 B)) {x : ℝ} (hx : x ∈ Set.Icc 0 B) :
    (⨅ (t : ℝ≥0) (_ : Φ x ≤ Φ (t : ℝ)), (t : ℝ≥0∞)).toReal = x := by
  have hB : 0 ≤ B := hx.1.trans hx.2
  have hy_mem : Φ x ∈ Set.Icc 0 (Φ B) := ⟨hΦ0 ▸ hΦ_mono hx.1, hΦ_mono hx.2⟩
  have hmem := genThreshold_toReal_mem_Icc hB hy_mem.2
  have htop : (⨅ (t : ℝ≥0) (_ : Φ x ≤ Φ (t : ℝ)), (t : ℝ≥0∞)) < ⊤ :=
    (genThreshold_le_of_le Φ hx.1 le_rfl).trans_lt ENNReal.ofReal_lt_top
  exact hΦ_strict.injOn hmem hx
    (apply_genThreshold_toReal_eq hΦ0 hΦ_mono hΦ_cont hy_mem.1 htop)

private lemma strictMonoOn_genThreshold_toReal {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΦ_mono : Monotone Φ) (hΦ_cont : ContinuousOn Φ (Set.Ici 0))
    {B : ℝ} (hB : 0 ≤ B) :
    StrictMonoOn (fun y ↦ (⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)).toReal)
      (Set.Icc 0 (Φ B)) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  have htop₁ : (⨅ (x : ℝ≥0) (_ : y₁ ≤ Φ (x : ℝ)), (x : ℝ≥0∞)) < ⊤ :=
    (genThreshold_le_of_le Φ hB hy₁.2).trans_lt ENNReal.ofReal_lt_top
  have htop₂ : (⨅ (x : ℝ≥0) (_ : y₂ ≤ Φ (x : ℝ)), (x : ℝ≥0∞)) < ⊤ :=
    (genThreshold_le_of_le Φ hB hy₂.2).trans_lt ENNReal.ofReal_lt_top
  have hle : (⨅ (x : ℝ≥0) (_ : y₁ ≤ Φ (x : ℝ)), (x : ℝ≥0∞)).toReal ≤
      (⨅ (x : ℝ≥0) (_ : y₂ ≤ Φ (x : ℝ)), (x : ℝ≥0∞)).toReal :=
    ENNReal.toReal_mono htop₂.ne (genThreshold_mono Φ hy₁₂.le)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 := apply_genThreshold_toReal_eq hΦ0 hΦ_mono hΦ_cont hy₁.1 htop₁
  have h2 := apply_genThreshold_toReal_eq hΦ0 hΦ_mono hΦ_cont hy₂.1 htop₂
  dsimp only at heq
  rw [heq] at h1
  exact hy₁₂.ne (h1.symm.trans h2)

private lemma continuousOn_genThreshold_toReal {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΦ_mono : Monotone Φ) (hΦ_cont : ContinuousOn Φ (Set.Ici 0))
    {B : ℝ} (hΦ_strict : StrictMonoOn Φ (Set.Icc 0 B)) (hB : 0 < B) :
    ContinuousOn (fun y ↦ (⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)).toReal)
      (Set.Icc 0 (Φ B)) := by
  let g : ℝ → ℝ := fun y ↦ (⨅ (x : ℝ≥0) (_ : y ≤ Φ (x : ℝ)), (x : ℝ≥0∞)).toReal
  have hg_mono : StrictMonoOn g (Set.Icc 0 (Φ B)) :=
    strictMonoOn_genThreshold_toReal hΦ0 hΦ_mono hΦ_cont hB.le
  have himage : g '' Set.Icc 0 (Φ B) = Set.Icc 0 B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact genThreshold_toReal_mem_Icc hB.le hy.2
    · intro hx
      exact ⟨Φ x, ⟨hΦ0 ▸ hΦ_mono hx.1, hΦ_mono hx.2⟩,
        genThreshold_toReal_apply_eq hΦ0 hΦ_mono hΦ_cont hΦ_strict hx⟩
  have hg0 : g 0 = 0 := by
    simpa [g] using congrArg ENNReal.toReal (genThreshold_of_nonpos hΦ0 le_rfl)
  have hgB : g (Φ B) = B :=
    genThreshold_toReal_apply_eq hΦ0 hΦ_mono hΦ_cont hΦ_strict ⟨hB.le, le_rfl⟩
  have hΦB_pos : 0 < Φ B := by
    simpa [hΦ0] using hΦ_strict ⟨le_rfl, hB.le⟩ ⟨hB.le, le_rfl⟩ hB
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · exact (hg_mono.continuousWithinAt_right_of_image_mem_nhdsWithin (Icc_mem_nhdsGE hΦB_pos)
      (by rw [himage, hg0]; exact Icc_mem_nhdsGE hB)).mono Set.Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hy.2 with rfl | hyB
    · exact (hg_mono.continuousWithinAt_left_of_image_mem_nhdsWithin (Icc_mem_nhdsLE hΦB_pos)
        (by rw [himage, hgB]; exact Icc_mem_nhdsLE hB)).mono Set.Icc_subset_Iic_self
    · have hgy_mem : g y ∈ Set.Ioo 0 B :=
        genThreshold_toReal_mem_Ioo hΦ0 hΦ_mono hΦ_cont hB.le ⟨hy0, hyB⟩
      exact (hg_mono.continuousAt_of_image_mem_nhds (Icc_mem_nhds hy0 hyB)
        (by rw [himage]; exact Icc_mem_nhds hgy_mem.1 hgy_mem.2)).continuousWithinAt

private lemma convexOn_comp_linear {S : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ S φ)
    (s scale : ℝ) :
    ConvexOn ℝ {c : ℝ | s + scale * c ∈ S} (fun c ↦ φ (s + scale * c)) := by
  have hlin : ∀ c₁ c₂ a b : ℝ, a + b = 1 →
      s + scale * (a • c₁ + b • c₂) = a • (s + scale * c₁) + b • (s + scale * c₂) := by
    intro c₁ c₂ a b hab
    simp only [smul_eq_mul]
    calc
      s + scale * (a * c₁ + b * c₂) = (a + b) * s + scale * (a * c₁ + b * c₂) := by
        rw [hab, one_mul]
      _ = a * (s + scale * c₁) + b * (s + scale * c₂) := by ring
  refine ⟨fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  · change s + scale * (a • c₁ + b • c₂) ∈ S
    rw [hlin c₁ c₂ a b hab]
    exact hφ.1 hc₁ hc₂ ha hb hab
  · change φ (s + scale * (a • c₁ + b • c₂)) ≤ a • φ (s + scale * c₁) + b • φ (s + scale * c₂)
    rw [hlin c₁ c₂ a b hab]
    exact hφ.2 hc₁ hc₂ ha hb hab

private lemma convexOn_integral_trapezoid_le {a b : ℝ} {ψ : ℝ → ℝ} (hab : a < b)
    (hconv : ConvexOn ℝ (Set.Icc a b) ψ) (hcont : ContinuousOn ψ (Set.Icc a b)) :
    ∫ v in a..b, ψ v ≤ ((b - a) / 2) * (ψ a + ψ b) := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  let L : ℝ → ℝ := fun v ↦ ((b - v) / (b - a)) * ψ a + ((v - a) / (b - a)) * ψ b
  have hle : ∀ v ∈ Set.Icc a b, ψ v ≤ L v := by
    intro v hv
    have htsum : (b - v) / (b - a) + (v - a) / (b - a) = 1 := by field_simp; ring
    have hv_eq : ((b - v) / (b - a)) • a + ((v - a) / (b - a)) • b = v := by
      simp only [smul_eq_mul]; field_simp; ring
    have hcv := hconv.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
      (div_nonneg (sub_nonneg.mpr hv.2) hlen.le) (div_nonneg (sub_nonneg.mpr hv.1) hlen.le) htsum
    rw [hv_eq] at hcv
    simpa [L, smul_eq_mul] using hcv
  have hi_ψ : IntervalIntegrable ψ MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab.le
  have hL_cont : Continuous L :=
    (((continuous_const.sub continuous_id).div_const _).mul continuous_const).add
      (((continuous_id.sub continuous_const).div_const _).mul continuous_const)
  have hi_L : IntervalIntegrable L MeasureTheory.volume a b := hL_cont.intervalIntegrable a b
  have hint_le : ∫ v in a..b, ψ v ≤ ∫ v in a..b, L v :=
    intervalIntegral.integral_mono_on hab.le hi_ψ hi_L hle
  have hL_deriv : ∀ v ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ -((b - x) ^ 2 / (2 * (b - a))) * ψ a +
          ((x - a) ^ 2 / (2 * (b - a))) * ψ b) (L v) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ ↦ b - x) (-1) v := (hasDerivAt_id v).const_sub b
    have h2 : HasDerivAt (fun x : ℝ ↦ (b - x) ^ 2) ((2 : ℝ) * (b - v) ^ (2 - 1) * (-1)) v :=
      h1.fun_pow 2
    have h3 : HasDerivAt (fun x : ℝ ↦ -((b - x) ^ 2 / (2 * (b - a))) * ψ a)
        (-((2 : ℝ) * (b - v) ^ (2 - 1) * (-1) / (2 * (b - a))) * ψ a) v :=
      ((h2.div_const (2 * (b - a))).neg).mul_const (ψ a)
    have h4 : HasDerivAt (fun x : ℝ ↦ x - a) 1 v := (hasDerivAt_id v).sub_const a
    have h5 : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2) ((2 : ℝ) * (v - a) ^ (2 - 1) * 1) v :=
      h4.fun_pow 2
    have h6 : HasDerivAt (fun x : ℝ ↦ ((x - a) ^ 2 / (2 * (b - a))) * ψ b)
        (((2 : ℝ) * (v - a) ^ (2 - 1) * 1 / (2 * (b - a))) * ψ b) v :=
      (h5.div_const (2 * (b - a))).mul_const (ψ b)
    convert h3.add h6 using 1
    dsimp [L]
    field_simp
  have hL_int : ∫ v in a..b, L v = ((b - a) / 2) * (ψ a + ψ b) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv hi_L]
    field_simp
    ring
  exact hint_le.trans_eq hL_int

private lemma secondOrder_sensitivity_of_inv_convex {a t₀ M : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀)
    {φ H : ℝ → ℝ} (hφ_pos : ∀ v ∈ Set.Ioc 0 a, 0 < φ v)
    (hφ_cont : ContinuousOn φ (Set.Ioc 0 a)) (hφ_a : φ a = t₀)
    (hφ_conv : ConvexOn ℝ (Set.Ioc 0 a) (fun v ↦ (φ v)⁻¹))
    (hH_cont : ContinuousOn H (Set.Icc 0 a))
    (hH_deriv : ∀ v ∈ Set.Ioo 0 a, HasDerivAt H (φ v)⁻¹ v)
    (hH_ratio : t₀ * (H a - H 0) ≤ M * a) :
    ∀ w ∈ Set.Icc 0 a, H a - H (a - w) ≤ ((M - 1) * w ^ 2) / (a * t₀) + w / t₀ := by
  intro w hw
  rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
  · simp
  · have hinv_cont : ContinuousOn (fun v ↦ (φ v)⁻¹) (Set.Ioc 0 a) :=
      hφ_cont.inv₀ fun v hv ↦ (hφ_pos v hv).ne'
    have htrap : ∀ u ∈ Set.Ioo 0 a,
        H a - H (a - u) ≤ (u / 2) * ((φ a)⁻¹ + (φ (a - u))⁻¹) := by
      intro u hu
      have hau_pos : 0 < a - u := sub_pos.mpr hu.2
      have hsub_Ioc : Set.Icc (a - u) a ⊆ Set.Ioc 0 a := fun v hv ↦
        ⟨hau_pos.trans_le hv.1, hv.2⟩
      have hsub_Icc : Set.Icc (a - u) a ⊆ Set.Icc 0 a := fun v hv ↦
        ⟨hau_pos.le.trans hv.1, hv.2⟩
      have hcont_inv : ContinuousOn (fun v ↦ (φ v)⁻¹) (Set.Icc (a - u) a) :=
        hinv_cont.mono hsub_Ioc
      have hi_inv : IntervalIntegrable (fun v ↦ (φ v)⁻¹) MeasureTheory.volume (a - u) a :=
        hcont_inv.intervalIntegrable_of_Icc (by linarith [hu.1])
      have hint_eq : ∫ v in (a - u)..a, (φ v)⁻¹ = H a - H (a - u) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hu.1])
          (hH_cont.mono hsub_Icc)
          (fun v hv ↦ hH_deriv v ⟨hau_pos.trans hv.1, hv.2⟩) hi_inv
      have hle := convexOn_integral_trapezoid_le (by linarith [hu.1] : a - u < a)
        (hφ_conv.subset hsub_Ioc (convex_Icc (a - u) a)) hcont_inv
      rw [hint_eq, show a - (a - u) = u by ring, add_comm ((φ (a - u))⁻¹)] at hle
      exact hle
    let g : ℝ → ℝ := fun u ↦ (H a - H (a - u)) / u ^ 2 - 1 / (u * t₀)
    have hg_cont : ContinuousOn g (Set.Ioc 0 a) := by
      have hH_comp : ContinuousOn (fun u ↦ H a - H (a - u)) (Set.Ioc 0 a) :=
        continuousOn_const.sub (hH_cont.comp (continuousOn_const.sub continuousOn_id)
          fun u hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self a hu.1.le⟩)
      exact (hH_comp.div ((continuous_pow 2).continuousOn)
        fun u hu ↦ pow_ne_zero 2 hu.1.ne').sub
        (continuousOn_const.div (continuousOn_id.mul continuousOn_const)
          fun u hu ↦ mul_ne_zero hu.1.ne' ht₀.ne')
    have hg_deriv : ∀ u ∈ Set.Ioo 0 a,
        HasDerivAt g ((2 / u ^ 3) *
          ((u / 2) * ((φ a)⁻¹ + (φ (a - u))⁻¹) - (H a - H (a - u)))) u := by
      intro u hu
      have hH_at := hH_deriv (a - u) ⟨sub_pos.mpr hu.2, sub_lt_self a hu.1⟩
      have hcomp : HasDerivAt (fun x ↦ H (a - x)) ((φ (a - u))⁻¹ * (-1)) u :=
        hH_at.comp u ((hasDerivAt_id u).const_sub a)
      have hnum : HasDerivAt (fun x ↦ H a - H (a - x)) (φ (a - u))⁻¹ u := by
        convert (hasDerivAt_const u (H a)).fun_sub hcomp using 1
        ring
      have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * u ^ (2 - 1)) u := hasDerivAt_pow 2 u
      have hq₁ : HasDerivAt (fun x ↦ (H a - H (a - x)) / x ^ 2)
          (((φ (a - u))⁻¹ * u ^ 2 - (H a - H (a - u)) * ((2 : ℝ) * u ^ (2 - 1))) /
            (u ^ 2) ^ 2) u :=
        hnum.fun_div hden (pow_ne_zero 2 hu.1.ne')
      have hq₂ : HasDerivAt (fun x ↦ 1 / (x * t₀))
          ((0 * (u * t₀) - 1 * (1 * t₀)) / (u * t₀) ^ 2) u :=
        (hasDerivAt_const u (1 : ℝ)).fun_div ((hasDerivAt_id u).mul_const t₀)
          (mul_ne_zero hu.1.ne' ht₀.ne')
      convert hq₁.fun_sub hq₂ using 1
      rw [hφ_a]
      field_simp [hu.1.ne', ht₀.ne']
      ring
    have hg_mono : MonotoneOn g (Set.Ioc 0 a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 a) hg_cont ?_ ?_
      · rw [interior_Ioc]
        exact fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro u hu
        rw [(hg_deriv u hu).deriv]
        exact mul_nonneg (div_nonneg two_pos.le (pow_nonneg hu.1.le 3))
          (sub_nonneg.mpr (htrap u hu))
    have hg_le : g w ≤ g a := hg_mono ⟨hw_pos, hw.2⟩ ⟨ha, le_rfl⟩ hw.2
    have hmul : w ^ 2 * g w ≤ w ^ 2 * g a := mul_le_mul_of_nonneg_left hg_le (sq_nonneg w)
    have hratio : H a - H 0 ≤ (M * a) / t₀ := (le_div_iff₀' ht₀).mpr hH_ratio
    have hga_le : g a ≤ ((M * a) / t₀) / a ^ 2 - 1 / (a * t₀) := by
      dsimp [g]; rw [sub_self]; gcongr
    have hstep : H a - H (a - w) - w / t₀ ≤ w ^ 2 * (((M * a) / t₀) / a ^ 2 - 1 / (a * t₀)) := by
      have hw2_gw : w ^ 2 * g w = H a - H (a - w) - w / t₀ := by
        dsimp [g]; field_simp [hw_pos.ne', ht₀.ne']
      exact (hw2_gw.symm ▸ hmul).trans (mul_le_mul_of_nonneg_left hga_le (sq_nonneg w))
    have hrhs_eq : w ^ 2 * (((M * a) / t₀) / a ^ 2 - 1 / (a * t₀)) =
        ((M - 1) * w ^ 2) / (a * t₀) := by
      field_simp [ha.ne', ht₀.ne']
    linarith [hstep.trans_eq hrhs_eq]

end GenericThresholdHelpers

/-! ### Single-dimensional threshold differentiability, convexity, and second-order sensitivity -/

section SingleThresholdSensitivity

variable {μ : Measure ℝ} {f : ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}

/-- On `(0, ωbar)`, the truncated first moment `intSize μ` has derivative `w * f w` at every
point `w` under `IsTypicalClass`. -/
theorem hasDerivAt_intSize (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 ωbar) :
    HasDerivAt (intSize μ) (w * f w) w := by
  have := hTyp.prob
  have hint : IntervalIntegrable (fun u ↦ u * f u) MeasureTheory.volume 0 w :=
    hTyp.intervalIntegrable_mul_density le_rfl hw.1.le hw.2.le continuousOn_id
  have hcont_on : ContinuousOn (fun u ↦ u * f u) (Set.Ioo 0 ωbar) :=
    (continuousOn_id.mul hTyp.density_continuousOn).mono Set.Ioo_subset_Ioc_self
  have hderiv : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, u * f u) (w * f w) w :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hcont_on.stronglyMeasurableAtFilter isOpen_Ioo w hw)
      (hcont_on.continuousAt (Ioo_mem_nhds hw.1 hw.2))
  refine hderiv.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hw.1 hw.2) fun x hx ↦ ?_)
  rw [intSize_def]
  exact hTyp.setIntegral_Ioc_eq_intervalIntegral_mul_density 0 x le_rfl hx.1.le hx.2.le id
    continuousOn_id

/-- Under `IsTypicalClass` with `0 < ProbabilityTheory.cdf μ ωbar`, `intSize μ` is strictly
monotone on `[0, ωbar]`. -/
theorem strictMonoOn_intSize (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) :
    StrictMonoOn (intSize μ) (Set.Icc 0 ωbar) := by
  have := hTyp.prob
  have hcont : ContinuousOn (intSize μ) (Set.Icc 0 ωbar) :=
    (continuousOn_intSize μ hTyp.cdf_continuous).mono Set.Icc_subset_Ici_self
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 ωbar) hcont
      (f' := fun w ↦ w * f w) ?_ ?_
  · rw [interior_Icc]
    exact fun w hw ↦ (hasDerivAt_intSize hTyp hw).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun w hw ↦ mul_pos hw.1 (hTyp.density_pos_of_cdf_ωbar_pos hω w ⟨hw.1, hw.2.le⟩)

/-- Under `IsTypicalClass` with `0 < ProbabilityTheory.cdf μ ωbar`, `0 < intSize μ ωbar`. -/
theorem intSize_ωbar_pos (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) :
    0 < intSize μ ωbar := by
  simpa [intSize_of_nonpos μ le_rfl] using
    strictMonoOn_intSize hTyp hω ⟨le_rfl, hTyp.ωbar_pos.le⟩ ⟨hTyp.ωbar_pos.le, le_rfl⟩ hTyp.ωbar_pos

/-- For `y ∈ Set.Icc 0 (intSize μ ωbar)`, `(thresholdFun μ y).toReal` lies in `Set.Icc 0 ωbar`. -/
theorem thresholdFun_toReal_mem_Icc (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (intSize μ ωbar)) :
    (thresholdFun μ y).toReal ∈ Set.Icc 0 ωbar :=
  genThreshold_toReal_mem_Icc hTyp.ωbar_pos.le hy.2

/-- For `y ∈ Set.Ioo 0 (intSize μ ωbar)`, `(thresholdFun μ y).toReal` lies in `Set.Ioo 0 ωbar`. -/
theorem thresholdFun_toReal_mem_Ioo (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (intSize μ ωbar)) :
    (thresholdFun μ y).toReal ∈ Set.Ioo 0 ωbar := by
  have := hTyp.prob
  exact genThreshold_toReal_mem_Ioo (intSize_of_nonpos μ le_rfl) (intSize_mono μ)
    (continuousOn_intSize μ hTyp.cdf_continuous) hTyp.ωbar_pos.le hy

/-- Under `IsTypicalClass`, `y ↦ (thresholdFun μ y).toReal` is strictly monotone on
`Set.Icc 0 (intSize μ ωbar)`. -/
theorem strictMonoOn_thresholdFun_toReal (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2) :
    StrictMonoOn (fun y ↦ (thresholdFun μ y).toReal) (Set.Icc 0 (intSize μ ωbar)) := by
  have := hTyp.prob
  exact strictMonoOn_genThreshold_toReal (intSize_of_nonpos μ le_rfl) (intSize_mono μ)
    (continuousOn_intSize μ hTyp.cdf_continuous) hTyp.ωbar_pos.le

/-- Under `IsTypicalClass` with `0 < ProbabilityTheory.cdf μ ωbar`,
`y ↦ (thresholdFun μ y).toReal` is continuous on `Set.Icc 0 (intSize μ ωbar)`. -/
theorem continuousOn_thresholdFun_toReal (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) :
    ContinuousOn (fun y ↦ (thresholdFun μ y).toReal) (Set.Icc 0 (intSize μ ωbar)) := by
  have := hTyp.prob
  exact continuousOn_genThreshold_toReal (intSize_of_nonpos μ le_rfl) (intSize_mono μ)
    (continuousOn_intSize μ hTyp.cdf_continuous) (strictMonoOn_intSize hTyp hω) hTyp.ωbar_pos

/-- Derivative of the single-dimensional inverse threshold `y ↦ (thresholdFun μ y).toReal` on
`Set.Ioo 0 (intSize μ ωbar)`. -/
theorem hasDerivAt_thresholdFun_toReal (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) {y : ℝ} (hy : y ∈ Set.Ioo 0 (intSize μ ωbar)) :
    HasDerivAt (fun t ↦ (thresholdFun μ t).toReal)
      (1 / ((thresholdFun μ y).toReal * f (thresholdFun μ y).toReal)) y := by
  have := hTyp.prob
  let g : ℝ → ℝ := fun t ↦ (thresholdFun μ t).toReal
  have hg_cont : ContinuousAt g y :=
    (continuousOn_thresholdFun_toReal hTyp hω).continuousAt (Icc_mem_nhds hy.1 hy.2)
  have hw : g y ∈ Set.Ioo 0 ωbar := thresholdFun_toReal_mem_Ioo hTyp hy
  have hf : HasDerivAt (intSize μ) (g y * f (g y)) (g y) := hasDerivAt_intSize hTyp hw
  have hf_pos : 0 < g y * f (g y) :=
    mul_pos hw.1 (hTyp.density_pos_of_cdf_ωbar_pos hω (g y) ⟨hw.1, hw.2.le⟩)
  have hfg : ∀ᶠ t in 𝓝 y, intSize μ (g t) = t := by
    refine eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ ?_
    have htop : thresholdFun μ t < ⊤ :=
      (thresholdFun_le_of_le_intSize μ hTyp.ωbar_pos.le ht.2.le).trans_lt ENNReal.ofReal_lt_top
    exact intSize_thresholdFun_eq μ hTyp.cdf_continuous ht.1.le htop
  simpa only [one_div] using hf.of_local_left_inverse hg_cont hf_pos.ne' hfg

/-- Derivative of the reciprocal threshold `y ↦ ((thresholdFun μ y).toReal)⁻¹` on
`Set.Ioo 0 (intSize μ ωbar)`. -/
theorem hasDerivAt_inv_thresholdFun_toReal (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) {y : ℝ} (hy : y ∈ Set.Ioo 0 (intSize μ ωbar)) :
    HasDerivAt (fun t ↦ ((thresholdFun μ t).toReal)⁻¹)
      (-1 / ((thresholdFun μ y).toReal ^ 3 * f (thresholdFun μ y).toReal)) y := by
  have hw : (thresholdFun μ y).toReal ∈ Set.Ioo 0 ωbar := thresholdFun_toReal_mem_Ioo hTyp hy
  have hf_pos : 0 < f (thresholdFun μ y).toReal :=
    hTyp.density_pos_of_cdf_ωbar_pos hω _ ⟨hw.1, hw.2.le⟩
  convert (hasDerivAt_thresholdFun_toReal hTyp hω hy).inv hw.1.ne' using 1
  field_simp [hw.1.ne', hf_pos.ne']

/-- Derivative of `y ↦ ProbabilityTheory.cdf μ (thresholdFun μ y).toReal` on
`Set.Ioo 0 (intSize μ ωbar)`. -/
theorem hasDerivAt_cdf_thresholdFun (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) {y : ℝ} (hy : y ∈ Set.Ioo 0 (intSize μ ωbar)) :
    HasDerivAt (fun t ↦ ProbabilityTheory.cdf μ (thresholdFun μ t).toReal)
      (1 / (thresholdFun μ y).toReal) y := by
  have hw : (thresholdFun μ y).toReal ∈ Set.Ioo 0 ωbar := thresholdFun_toReal_mem_Ioo hTyp hy
  have hf_pos : 0 < f (thresholdFun μ y).toReal :=
    hTyp.density_pos_of_cdf_ωbar_pos hω _ ⟨hw.1, hw.2.le⟩
  have hcomp : HasDerivAt (fun t ↦ ProbabilityTheory.cdf μ (thresholdFun μ t).toReal)
      (f (thresholdFun μ y).toReal *
        (1 / ((thresholdFun μ y).toReal * f (thresholdFun μ y).toReal))) y :=
    (hTyp.hasDerivAt_cdf hw).comp y (hasDerivAt_thresholdFun_toReal hTyp hω hy)
  convert hcomp using 1
  field_simp [hw.1.ne', hf_pos.ne']

/-- Convexity of the reciprocal single-dimensional threshold `y ↦ ((thresholdFun μ y).toReal)⁻¹`
on `Set.Ioc 0 (intSize μ ωbar)`. -/
theorem convexOn_inv_thresholdFun (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) :
    ConvexOn ℝ (Set.Ioc 0 (intSize μ ωbar)) (fun y ↦ ((thresholdFun μ y).toReal)⁻¹) := by
  have := hTyp.prob
  let g : ℝ → ℝ := fun y ↦ (thresholdFun μ y).toReal
  have hg_pos : ∀ y ∈ Set.Ioc 0 (intSize μ ωbar), g y ≠ 0 := by
    intro y hy h0
    have htop : thresholdFun μ y < ⊤ :=
      (thresholdFun_le_of_le_intSize μ hTyp.ωbar_pos.le hy.2).trans_lt ENNReal.ofReal_lt_top
    have heq := intSize_thresholdFun_eq μ hTyp.cdf_continuous hy.1.le htop
    change intSize μ (g y) = y at heq
    rw [h0, intSize_of_nonpos μ le_rfl] at heq
    exact hy.1.ne heq
  have hinv_cont : ContinuousOn (fun y ↦ (g y)⁻¹) (Set.Ioc 0 (intSize μ ωbar)) :=
    ((continuousOn_thresholdFun_toReal hTyp hω).mono Set.Ioc_subset_Icc_self).inv₀ hg_pos
  have hinv_diff : DifferentiableOn ℝ (fun y ↦ (g y)⁻¹)
      (interior (Set.Ioc 0 (intSize μ ωbar))) := by
    rw [interior_Ioc]
    intro y hy
    exact (hasDerivAt_inv_thresholdFun_toReal hTyp hω hy).differentiableAt.differentiableWithinAt
  have hderiv_mono : MonotoneOn (deriv (fun y ↦ (g y)⁻¹))
      (interior (Set.Ioc 0 (intSize μ ωbar))) := by
    rw [interior_Ioc]
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    rw [(hasDerivAt_inv_thresholdFun_toReal hTyp hω hy₁).deriv,
      (hasDerivAt_inv_thresholdFun_toReal hTyp hω hy₂).deriv]
    have hw₁ : g y₁ ∈ Set.Ioo 0 ωbar := thresholdFun_toReal_mem_Ioo hTyp hy₁
    have hw₂ : g y₂ ∈ Set.Ioo 0 ωbar := thresholdFun_toReal_mem_Ioo hTyp hy₂
    have hg_le : g y₁ ≤ g y₂ :=
      (strictMonoOn_thresholdFun_toReal hTyp).monotoneOn
        ⟨hy₁.1.le, hy₁.2.le⟩ ⟨hy₂.1.le, hy₂.2.le⟩ hy₁₂
    have hcube_le : g y₁ ^ 3 * f (g y₁) ≤ g y₂ ^ 3 * f (g y₂) :=
      hTyp.cube_mul_density_mono_Ioc ⟨hw₁.1, hw₁.2.le⟩ ⟨hw₂.1, hw₂.2.le⟩ hg_le
    have hcube₁_pos : 0 < g y₁ ^ 3 * f (g y₁) :=
      mul_pos (pow_pos hw₁.1 3) (hTyp.density_pos_of_cdf_ωbar_pos hω _ ⟨hw₁.1, hw₁.2.le⟩)
    simpa only [neg_div] using neg_le_neg (one_div_le_one_div_of_le hcube₁_pos hcube_le)
  exact hderiv_mono.convexOn_of_deriv (convex_Ioc _ _) hinv_cont hinv_diff

/-- Linear-shift corollary: `c ↦ ((thresholdFun μ (s + scale * c)).toReal)⁻¹` is convex on
`{c : ℝ | 0 < s + scale * c ∧ s + scale * c ≤ intSize μ ωbar}`. -/
theorem convexOn_inv_thresholdFun_shift (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    (hω : 0 < ProbabilityTheory.cdf μ ωbar) (s scale : ℝ) :
    ConvexOn ℝ {c : ℝ | 0 < s + scale * c ∧ s + scale * c ≤ intSize μ ωbar}
      (fun c ↦ ((thresholdFun μ (s + scale * c)).toReal)⁻¹) :=
  convexOn_comp_linear (convexOn_inv_thresholdFun hTyp hω) s scale

/-- Second-order CDF sensitivity bound for single-dimensional thresholds (`scale`-numerator
form). -/
theorem cdfExt_thresholdFun_sub_le (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    {s a scale u : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hscale : 0 < scale)
    (hbound : thresholdFun μ (scale * (s + a)) ≤ ENNReal.ofReal ωbar)
    (hu : u ∈ Set.Icc 0 a) :
    cdfExt μ (thresholdFun μ (scale * (s + a))) -
        cdfExt μ (thresholdFun μ (scale * (s + a - u))) ≤
      ((typicalM lam gam1 gam2 - 1) * scale * u ^ 2) /
          (a * (thresholdFun μ (scale * (s + a))).toReal) +
        scale * u / (thresholdFun μ (scale * (s + a))).toReal := by
  have := hTyp.prob
  let y₀ : ℝ := scale * (s + a)
  have hy₀_pos : 0 < y₀ := mul_pos hscale (add_pos_of_nonneg_of_pos hs ha)
  have htop₀ : thresholdFun μ y₀ < ⊤ := hbound.trans_lt ENNReal.ofReal_lt_top
  let t₀ : ℝ := (thresholdFun μ y₀).toReal
  have ht₀_le : t₀ ≤ ωbar := ENNReal.toReal_le_of_le_ofReal hTyp.ωbar_pos.le hbound
  have hint_t₀ : intSize μ t₀ = y₀ :=
    intSize_thresholdFun_eq μ hTyp.cdf_continuous hy₀_pos.le htop₀
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ ?_
    rw [← h0, intSize_of_nonpos μ le_rfl] at hint_t₀
    exact hy₀_pos.ne hint_t₀
  have hω : 0 < ProbabilityTheory.cdf μ ωbar := by
    have h1 : 0 < t₀ * ProbabilityTheory.cdf μ t₀ :=
      hy₀_pos.trans_le (hint_t₀.symm.le.trans (intSize_le_mul_cdf μ ENNReal.toReal_nonneg))
    exact (pos_of_mul_pos_right h1 ENNReal.toReal_nonneg).trans_le
      (ProbabilityTheory.monotone_cdf μ ht₀_le)
  have hy₀_le : y₀ ≤ intSize μ ωbar := hint_t₀ ▸ intSize_mono μ ht₀_le
  let φ : ℝ → ℝ := fun v ↦ (thresholdFun μ (scale * (s + v))).toReal
  let φS : ℝ → ℝ := fun v ↦ φ v / scale
  let H : ℝ → ℝ := fun v ↦ ProbabilityTheory.cdf μ (φ v)
  have hmap_Icc : ∀ v ∈ Set.Icc 0 a, scale * (s + v) ∈ Set.Icc 0 (intSize μ ωbar) :=
    fun v hv ↦ ⟨mul_nonneg hscale.le (add_nonneg hs hv.1),
      (mul_le_mul_of_nonneg_left (by linarith [hv.2]) hscale.le).trans hy₀_le⟩
  have hmap_Ioc : ∀ v ∈ Set.Ioc 0 a, scale * (s + v) ∈ Set.Ioc 0 (intSize μ ωbar) :=
    fun v hv ↦ ⟨mul_pos hscale (add_pos_of_nonneg_of_pos hs hv.1),
      (hmap_Icc v ⟨hv.1.le, hv.2⟩).2⟩
  have hmap_Ioo : ∀ v ∈ Set.Ioo 0 a, scale * (s + v) ∈ Set.Ioo 0 (intSize μ ωbar) :=
    fun v hv ↦ ⟨mul_pos hscale (add_pos_of_nonneg_of_pos hs hv.1),
      (mul_lt_mul_of_pos_left (by linarith [hv.2]) hscale).trans_le hy₀_le⟩
  have hφ_cont_Icc : ContinuousOn φ (Set.Icc 0 a) :=
    (continuousOn_thresholdFun_toReal hTyp hω).comp
      (continuous_const.mul (continuous_const.add continuous_id)).continuousOn hmap_Icc
  have hφS_pos : ∀ v ∈ Set.Ioc 0 a, 0 < φS v := by
    intro v hv
    have hv_oo := hmap_Ioc v hv
    have htop_v : thresholdFun μ (scale * (s + v)) < ⊤ :=
      (thresholdFun_le_of_le_intSize μ hTyp.ωbar_pos.le hv_oo.2).trans_lt ENNReal.ofReal_lt_top
    have hint_v := intSize_thresholdFun_eq μ hTyp.cdf_continuous hv_oo.1.le htop_v
    have hφ_pos : 0 < φ v := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
      change intSize μ (φ v) = _ at hint_v
      rw [← h0, intSize_of_nonpos μ le_rfl] at hint_v
      exact hv_oo.1.ne hint_v
    exact div_pos hφ_pos hscale
  have hφS_cont : ContinuousOn φS (Set.Ioc 0 a) :=
    (hφ_cont_Icc.mono Set.Ioc_subset_Icc_self).div_const scale
  have hφS_conv : ConvexOn ℝ (Set.Ioc 0 a) (fun v ↦ (φS v)⁻¹) := by
    have hconv1 := convexOn_inv_thresholdFun_shift hTyp hω (scale * s) scale
    have hsub : Set.Ioc 0 a ⊆ {v : ℝ | 0 < scale * s + scale * v ∧
        scale * s + scale * v ≤ intSize μ ωbar} := fun v hv ↦ by
      simpa [mul_add] using hmap_Ioc v hv
    have hsmul := (hconv1.subset hsub (convex_Ioc 0 a)).smul hscale.le
    refine hsmul.congr fun v _ ↦ ?_
    simp [φS, φ, mul_add, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hH_cont : ContinuousOn H (Set.Icc 0 a) :=
    hTyp.cdf_continuous.continuousOn.comp hφ_cont_Icc (fun _ _ ↦ Set.mem_univ _)
  have hH_deriv : ∀ v ∈ Set.Ioo 0 a, HasDerivAt H (φS v)⁻¹ v := by
    intro v hv
    have hd_lin : HasDerivAt (fun x : ℝ ↦ scale * (s + x)) scale v := by
      simpa only [mul_one] using ((hasDerivAt_id' v).const_add s).const_mul scale
    have hcomp := (hasDerivAt_cdf_thresholdFun hTyp hω (hmap_Ioo v hv)).comp v hd_lin
    rw [show (φS v)⁻¹ = 1 / φ v * scale by dsimp [φS]; rw [inv_div]; ring]
    exact hcomp
  have hH_ratio : (t₀ / scale) * (H a - H 0) ≤ typicalM lam gam1 gam2 * a := by
    have hφ0_nonneg : 0 ≤ φ 0 := ENNReal.toReal_nonneg
    have hφa_eq : φ a = t₀ := rfl
    have hφ0_le : φ 0 ≤ φ a :=
      ENNReal.toReal_mono htop₀.ne
        (thresholdFun_mono μ (mul_le_mul_of_nonneg_left (by linarith) hscale.le))
    have hrb := hTyp.typical_ratio_bound hφ0_nonneg hφ0_le (hφa_eq ▸ ht₀_le)
    have htop_s : thresholdFun μ (scale * s) < ⊤ :=
      (thresholdFun_le_of_le_intSize μ hTyp.ωbar_pos.le
        (by simpa using (hmap_Icc 0 ⟨le_rfl, ha.le⟩).2)).trans_lt ENNReal.ofReal_lt_top
    have hint_φ0 : intSize μ (φ 0) = scale * s := by
      simpa [φ] using intSize_thresholdFun_eq μ hTyp.cdf_continuous
        (mul_nonneg hscale.le hs) htop_s
    have hint_sub : ∫ w in Set.Ioc (φ 0) (φ a), w ∂μ = scale * a := by
      rw [setIntegral_Ioc_id_eq_intSize_sub μ hφ0_nonneg hφ0_le, hφa_eq, hint_t₀, hint_φ0]
      ring
    rw [hφa_eq, hint_sub] at hrb
    have hrb' : t₀ * (H a - H 0) ≤ typicalM lam gam1 gam2 * (scale * a) := hrb
    calc
      (t₀ / scale) * (H a - H 0) = (t₀ * (H a - H 0)) / scale := by ring
      _ ≤ (typicalM lam gam1 gam2 * (scale * a)) / scale :=
        div_le_div_of_nonneg_right hrb' hscale.le
      _ = typicalM lam gam1 gam2 * a := by field_simp [hscale.ne']
  have hmain := secondOrder_sensitivity_of_inv_convex ha (div_pos ht₀_pos hscale)
    hφS_pos hφS_cont (by simp [φS, φ, t₀, y₀]) hφS_conv hH_cont hH_deriv hH_ratio u hu
  have htop_au : thresholdFun μ (scale * (s + a - u)) < ⊤ :=
    (thresholdFun_mono μ (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hscale.le)).trans_lt htop₀
  have hcdf_a : cdfExt μ (thresholdFun μ (scale * (s + a))) = H a := by
    rw [← ENNReal.ofReal_toReal htop₀.ne, cdfExt_ofReal _ ENNReal.toReal_nonneg]
  have hcdf_au : cdfExt μ (thresholdFun μ (scale * (s + a - u))) = H (a - u) := by
    rw [← ENNReal.ofReal_toReal htop_au.ne, cdfExt_ofReal _ ENNReal.toReal_nonneg]
    dsimp [H, φ]
    rw [add_sub_assoc]
  rw [hcdf_a, hcdf_au]
  refine hmain.trans_eq ?_
  change _ = ((typicalM lam gam1 gam2 - 1) * scale * u ^ 2) / (a * t₀) + scale * u / t₀
  field_simp [ha.ne', ht₀_pos.ne', hscale.ne']

/-- Second-order CDF sensitivity bound for single-dimensional thresholds (`1 / scale`-denominator
form). -/
theorem cdfExt_thresholdFun_sub_le_div (hTyp : IsTypicalClass μ f ωbar lam gam1 gam2)
    {s a scale u : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hscale : 0 < scale)
    (hbound : thresholdFun μ (scale * (s + a)) ≤ ENNReal.ofReal ωbar)
    (hu : u ∈ Set.Icc 0 a) :
    cdfExt μ (thresholdFun μ (scale * (s + a))) -
        cdfExt μ (thresholdFun μ (scale * (s + a - u))) ≤
      ((typicalM lam gam1 gam2 - 1) * u ^ 2) /
          (a * (1 / scale) * (thresholdFun μ (scale * (s + a))).toReal) +
        u / ((1 / scale) * (thresholdFun μ (scale * (s + a))).toReal) := by
  refine (cdfExt_thresholdFun_sub_le hTyp hs ha hscale hbound hu).trans_eq ?_
  field_simp [hscale.ne']

end SingleThresholdSensitivity

/-! ### Weighted-sum threshold inversion, convexity, and second-order sensitivity -/

section WeightedThreshold

/-- Weighted truncated first-moment functional `∑ i, p i * intSize (μLaw i) (rVal i * t)`. -/
@[expose] noncomputable def weightedIntSize {n : ℕ} (p rVal : Fin n → ℝ)
    (μLaw : Fin n → Measure ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, p i * intSize (μLaw i) (rVal i * t)

/-- Unfolding formula for `weightedIntSize`. -/
theorem weightedIntSize_def {n : ℕ} (p rVal : Fin n → ℝ) (μLaw : Fin n → Measure ℝ) (t : ℝ) :
    weightedIntSize p rVal μLaw t = ∑ i : Fin n, p i * intSize (μLaw i) (rVal i * t) :=
  rfl

/-- For `t ≤ 0` and nonnegative `rVal`, `weightedIntSize` vanishes. -/
@[simp]
theorem weightedIntSize_of_nonpos {n : ℕ} (p : Fin n → ℝ) {rVal : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ rVal i) (μLaw : Fin n → Measure ℝ) {t : ℝ} (ht : t ≤ 0) :
    weightedIntSize p rVal μLaw t = 0 := by
  rw [weightedIntSize_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [intSize_of_nonpos (μLaw i) (mul_nonpos_of_nonneg_of_nonpos (hr i) ht), mul_zero]

/-- At `t = 0`, `weightedIntSize` always equals `0`. -/
@[simp]
theorem weightedIntSize_zero {n : ℕ} (p rVal : Fin n → ℝ) (μLaw : Fin n → Measure ℝ) :
    weightedIntSize p rVal μLaw 0 = 0 := by
  simp [weightedIntSize_def]

/-- `weightedIntSize` is nonnegative whenever `p` is nonnegative. -/
theorem weightedIntSize_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (rVal : Fin n → ℝ) (μLaw : Fin n → Measure ℝ) (t : ℝ) :
    0 ≤ weightedIntSize p rVal μLaw t :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (intSize_nonneg (μLaw i) (rVal i * t))

/-- Under nonnegative `p`, nonnegative `rVal`, and finite measures `μLaw`, `weightedIntSize`
is monotone on `ℝ`. -/
theorem weightedIntSize_mono {n : ℕ} {p rVal : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 ≤ rVal i) (μLaw : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μLaw i)] :
    Monotone (weightedIntSize p rVal μLaw) := fun _ _ ht ↦
  Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (intSize_mono (μLaw i) (mul_le_mul_of_nonneg_left ht (hr i))) (hp i)

/-- Under nonnegative `rVal` and probability laws with continuous CDFs, `weightedIntSize` is
continuous on `Set.Ici 0`. -/
theorem continuousOn_weightedIntSize {n : ℕ} (p : Fin n → ℝ) {rVal : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ rVal i) (μLaw : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μLaw i)]
    (hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i))) :
    ContinuousOn (weightedIntSize p rVal μLaw) (Set.Ici 0) := by
  change ContinuousOn (fun t ↦ ∑ i : Fin n, p i * intSize (μLaw i) (rVal i * t)) (Set.Ici 0)
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul ?_
  exact (continuousOn_intSize (μLaw i) (hc i)).comp (continuousOn_const.mul continuousOn_id)
    fun t ht ↦ mul_nonneg (hr i) ht

/-- Generalized inverse of `weightedIntSize`: infimum in `ℝ≥0∞` of all `t : ℝ≥0` satisfying
`y ≤ weightedIntSize p rVal μLaw t`. -/
@[expose] noncomputable def weightedThreshold {n : ℕ} (p rVal : Fin n → ℝ)
    (μLaw : Fin n → Measure ℝ) (y : ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : y ≤ weightedIntSize p rVal μLaw (t : ℝ)), (t : ℝ≥0∞)

/-- Unfolding formula for `weightedThreshold`. -/
theorem weightedThreshold_def {n : ℕ} (p rVal : Fin n → ℝ) (μLaw : Fin n → Measure ℝ)
    (y : ℝ) :
    weightedThreshold p rVal μLaw y =
      ⨅ (t : ℝ≥0) (_ : y ≤ weightedIntSize p rVal μLaw (t : ℝ)), (t : ℝ≥0∞) :=
  rfl

/-- `weightedThreshold p rVal μLaw` is monotone on `ℝ`. -/
theorem weightedThreshold_mono {n : ℕ} (p rVal : Fin n → ℝ) (μLaw : Fin n → Measure ℝ) :
    Monotone (weightedThreshold p rVal μLaw) :=
  genThreshold_mono (weightedIntSize p rVal μLaw)

/-- For `y ≤ 0`, `weightedThreshold p rVal μLaw y = 0`. -/
@[simp]
theorem weightedThreshold_of_nonpos {n : ℕ} (p rVal : Fin n → ℝ) (μLaw : Fin n → Measure ℝ)
    {y : ℝ} (hy : y ≤ 0) :
    weightedThreshold p rVal μLaw y = 0 :=
  genThreshold_of_nonpos (weightedIntSize_zero p rVal μLaw) hy

/-- `weightedThreshold p rVal μLaw y = ⊤` if and only if `weightedIntSize p rVal μLaw t < y`
for all `t : ℝ≥0`. -/
theorem weightedThreshold_eq_top_iff {n : ℕ} (p rVal : Fin n → ℝ) (μLaw : Fin n → Measure ℝ)
    (y : ℝ) :
    weightedThreshold p rVal μLaw y = ⊤ ↔
      ∀ t : ℝ≥0, weightedIntSize p rVal μLaw (t : ℝ) < y :=
  genThreshold_eq_top_iff (weightedIntSize p rVal μLaw) y

/-- If `0 ≤ t` and `y ≤ weightedIntSize p rVal μLaw t`, then
`weightedThreshold p rVal μLaw y ≤ ENNReal.ofReal t`. -/
theorem weightedThreshold_le_of_le_weightedIntSize {n : ℕ} (p rVal : Fin n → ℝ)
    (μLaw : Fin n → Measure ℝ) {t y : ℝ} (ht : 0 ≤ t)
    (hty : y ≤ weightedIntSize p rVal μLaw t) :
    weightedThreshold p rVal μLaw y ≤ ENNReal.ofReal t :=
  genThreshold_le_of_le (weightedIntSize p rVal μLaw) ht hty

/-- If `0 ≤ t` and `y < weightedIntSize p rVal μLaw t`, then
`weightedThreshold p rVal μLaw y < ⊤`. -/
theorem weightedThreshold_lt_top_of_lt_weightedIntSize {n : ℕ} (p rVal : Fin n → ℝ)
    (μLaw : Fin n → Measure ℝ) {t y : ℝ} (ht : 0 ≤ t)
    (hty : y < weightedIntSize p rVal μLaw t) :
    weightedThreshold p rVal μLaw y < ⊤ :=
  (weightedThreshold_le_of_le_weightedIntSize p rVal μLaw ht hty.le).trans_lt ENNReal.ofReal_lt_top

/-- Exact inversion: when `0 ≤ y` and `weightedThreshold p rVal μLaw y < ⊤`,
`weightedIntSize p rVal μLaw (weightedThreshold p rVal μLaw y).toReal = y`. -/
theorem weightedIntSize_weightedThreshold_eq {n : ℕ} {p rVal : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (μLaw : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μLaw i)] (hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)))
    {y : ℝ} (hy : 0 ≤ y) (htop : weightedThreshold p rVal μLaw y < ⊤) :
    weightedIntSize p rVal μLaw (weightedThreshold p rVal μLaw y).toReal = y :=
  apply_genThreshold_toReal_eq (weightedIntSize_zero p rVal μLaw)
    (weightedIntSize_mono hp hr μLaw) (continuousOn_weightedIntSize p hr μLaw hc) hy htop

/-- If `0 ≤ t`, `0 ≤ y`, and `ENNReal.ofReal t ≤ weightedThreshold p rVal μLaw y`, then
`weightedIntSize p rVal μLaw t ≤ y`. -/
theorem weightedIntSize_le_of_le_weightedThreshold {n : ℕ} {p rVal : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (μLaw : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μLaw i)] (hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)))
    {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y)
    (h : ENNReal.ofReal t ≤ weightedThreshold p rVal μLaw y) :
    weightedIntSize p rVal μLaw t ≤ y := by
  by_cases htop : weightedThreshold p rVal μLaw y = ⊤
  · exact ((weightedThreshold_eq_top_iff p rVal μLaw y).mp htop ⟨t, ht⟩).le
  · have hle : t ≤ (weightedThreshold p rVal μLaw y).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal htop).mp h
    exact (weightedIntSize_mono hp hr μLaw hle).trans
      (weightedIntSize_weightedThreshold_eq hp hr μLaw hc hy (lt_top_iff_ne_top.mpr htop)).le

/-- If `weightedIntSize p rVal μLaw t < y`, then
`ENNReal.ofReal t ≤ weightedThreshold p rVal μLaw y`. -/
theorem le_weightedThreshold_of_weightedIntSize_lt {n : ℕ} {p rVal : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (μLaw : Fin n → Measure ℝ)
    [∀ i, IsFiniteMeasure (μLaw i)] {t y : ℝ} (h : weightedIntSize p rVal μLaw t < y) :
    ENNReal.ofReal t ≤ weightedThreshold p rVal μLaw y :=
  le_genThreshold_of_lt (weightedIntSize_mono hp hr μLaw) h

/-- If `0 ≤ t` and `weightedIntSize p rVal μLaw t < y`, then
`ENNReal.ofReal t < weightedThreshold p rVal μLaw y`. -/
theorem lt_weightedThreshold_of_weightedIntSize_lt {n : ℕ} {p rVal : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (μLaw : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μLaw i)] (hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)))
    {t y : ℝ} (ht : 0 ≤ t) (h : weightedIntSize p rVal μLaw t < y) :
    ENNReal.ofReal t < weightedThreshold p rVal μLaw y := by
  by_contra hle
  push Not at hle
  have htop : weightedThreshold p rVal μLaw y < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  have hy0 : 0 ≤ y := (weightedIntSize_nonneg hp rVal μLaw t).trans h.le
  have htoReal : (weightedThreshold p rVal μLaw y).toReal ≤ t :=
    ENNReal.toReal_le_of_le_ofReal ht hle
  have heq := weightedIntSize_weightedThreshold_eq hp hr μLaw hc hy0 htop
  have hmono := weightedIntSize_mono hp hr μLaw htoReal
  linarith

end WeightedThreshold

section WeightedSensitivity

variable {n : ℕ} {p rVal : Fin n → ℝ} {μLaw : Fin n → Measure ℝ} {f : Fin n → ℝ → ℝ}
variable {ωbar lam gam1 gam2 rBound : ℝ}

/-- Derivative of `weightedIntSize p rVal μLaw` on `Set.Ioo 0 (ωbar / rBound)`. -/
theorem hasDerivAt_weightedIntSize
    (hr : ∀ i, 0 ≤ rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (ωbar / rBound)) :
    HasDerivAt (weightedIntSize p rVal μLaw)
      (∑ i : Fin n, p i * rVal i ^ 2 * t * f i (rVal i * t)) t := by
  change HasDerivAt (fun x ↦ ∑ i : Fin n, p i * intSize (μLaw i) (rVal i * x)) _ t
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun x ↦ p i * intSize (μLaw i) (rVal i * x))
        (p i * rVal i ^ 2 * t * f i (rVal i * t)) t := by
    intro i _
    rcases eq_or_lt_of_le (hr i) with hr0 | hr_pos
    · simp only [← hr0, zero_mul, intSize_of_nonpos (μLaw i) le_rfl, mul_zero, zero_pow two_ne_zero]
      exact hasDerivAt_const t 0
    · have hrt_lt : rVal i * t < ωbar := by
        calc
          rVal i * t < rVal i * (ωbar / rBound) := mul_lt_mul_of_pos_left ht.2 hr_pos
          _ ≤ rBound * (ωbar / rBound) :=
            mul_le_mul_of_nonneg_right (hrBound i) (div_nonneg (hTyp i).ωbar_pos.le hrBound_pos.le)
          _ = ωbar := mul_div_cancel₀ ωbar hrBound_pos.ne'
      have hd_int := hasDerivAt_intSize (hTyp i) ⟨mul_pos hr_pos ht.1, hrt_lt⟩
      have hd_lin : HasDerivAt (fun x : ℝ ↦ rVal i * x) (rVal i) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (rVal i)
      have hcomp := (hd_int.comp t hd_lin).const_mul (p i)
      rw [show p i * rVal i ^ 2 * t * f i (rVal i * t) =
        p i * (rVal i * t * f i (rVal i * t) * rVal i) by ring]
      exact hcomp
  simpa using HasDerivAt.fun_sum hterm

/-- Strict positivity of the derivative of `weightedIntSize` on `Set.Ioo 0 (ωbar / rBound)`. -/
theorem weightedIntSize_deriv_pos
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (ωbar / rBound)) :
    0 < ∑ i : Fin n, p i * rVal i ^ 2 * t * f i (rVal i * t) := by
  have ⟨i₀, hp₀, hr₀⟩ := hpos
  have hrt_le : ∀ i, rVal i * t ≤ ωbar := fun i ↦
    (mul_le_mul (hrBound i) ht.2.le ht.1.le hrBound_pos.le).trans_eq
      (mul_div_cancel₀ ωbar hrBound_pos.ne')
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ p i * rVal i ^ 2 * t * f i (rVal i * t) := by
    intro i _
    rcases eq_or_lt_of_le (hr i) with hr0 | hr_pos
    · simp [← hr0]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hp i) (sq_nonneg _)) ht.1.le)
        ((hTyp i).density_nonneg _ ⟨mul_pos hr_pos ht.1, hrt_le i⟩)
  have hi₀_pos : 0 < p i₀ * rVal i₀ ^ 2 * t * f i₀ (rVal i₀ * t) :=
    mul_pos (mul_pos (mul_pos hp₀ (sq_pos_of_pos hr₀)) ht.1)
      ((hTyp i₀).density_pos_of_cdf_ωbar_pos (hω i₀) _ ⟨mul_pos hr₀ ht.1, hrt_le i₀⟩)
  exact hi₀_pos.trans_le (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))

/-- Strict monotonicity of `weightedIntSize p rVal μLaw` on `Set.Icc 0 (ωbar / rBound)`. -/
theorem strictMonoOn_weightedIntSize
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound) :
    StrictMonoOn (weightedIntSize p rVal μLaw) (Set.Icc 0 (ωbar / rBound)) := by
  have : ∀ i, IsProbabilityMeasure (μLaw i) := fun i ↦ (hTyp i).prob
  have hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)) := fun i ↦ (hTyp i).cdf_continuous
  have hcont : ContinuousOn (weightedIntSize p rVal μLaw) (Set.Icc 0 (ωbar / rBound)) :=
    (continuousOn_weightedIntSize p hr μLaw hc).mono Set.Icc_subset_Ici_self
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont
      (f' := fun t ↦ ∑ i : Fin n, p i * rVal i ^ 2 * t * f i (rVal i * t)) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht ↦ (hasDerivAt_weightedIntSize hr hTyp hrBound_pos hrBound ht).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun t ht ↦ weightedIntSize_deriv_pos hp hr hpos hTyp hω hrBound_pos hrBound ht

/-- Positivity of `weightedIntSize p rVal μLaw (ωbar / rBound)`. -/
theorem weightedIntSize_div_pos
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound) :
    0 < weightedIntSize p rVal μLaw (ωbar / rBound) := by
  have ⟨i₀, _, _⟩ := hpos
  have hB : 0 < ωbar / rBound := div_pos (hTyp i₀).ωbar_pos hrBound_pos
  simpa [weightedIntSize_zero] using
    strictMonoOn_weightedIntSize hp hr hpos hTyp hω hrBound_pos hrBound
      ⟨le_rfl, hB.le⟩ ⟨hB.le, le_rfl⟩ hB

/-- Characterization of `weightedThreshold p rVal μLaw y ≤ ENNReal.ofReal (ωbar / rBound)` for
`y ≥ 0`. -/
theorem weightedThreshold_le_iff_le_weightedIntSize
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hrBound_pos : 0 < rBound) (hωbar_pos : 0 < ωbar) {y : ℝ} (hy : 0 ≤ y) :
    weightedThreshold p rVal μLaw y ≤ ENNReal.ofReal (ωbar / rBound) ↔
      y ≤ weightedIntSize p rVal μLaw (ωbar / rBound) := by
  have : ∀ i, IsProbabilityMeasure (μLaw i) := fun i ↦ (hTyp i).prob
  have hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)) := fun i ↦ (hTyp i).cdf_continuous
  have hB : 0 ≤ ωbar / rBound := div_nonneg hωbar_pos.le hrBound_pos.le
  constructor
  · intro hle
    have htop : weightedThreshold p rVal μLaw y < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
    have htoReal : (weightedThreshold p rVal μLaw y).toReal ≤ ωbar / rBound :=
      ENNReal.toReal_le_of_le_ofReal hB hle
    exact (weightedIntSize_weightedThreshold_eq hp hr μLaw hc hy htop) ▸
      weightedIntSize_mono hp hr μLaw htoReal
  · exact fun hy_le ↦ weightedThreshold_le_of_le_weightedIntSize p rVal μLaw hB hy_le

/-- For `y ∈ Set.Icc 0 (weightedIntSize p rVal μLaw (ωbar / rBound))`,
`(weightedThreshold p rVal μLaw y).toReal` lies in `Set.Icc 0 (ωbar / rBound)`. -/
theorem weightedThreshold_toReal_mem_Icc
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hrBound_pos : 0 < rBound) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (weightedIntSize p rVal μLaw (ωbar / rBound))) :
    (weightedThreshold p rVal μLaw y).toReal ∈ Set.Icc 0 (ωbar / rBound) := by
  have ⟨i₀, _, _⟩ := hpos
  exact genThreshold_toReal_mem_Icc (div_nonneg (hTyp i₀).ωbar_pos.le hrBound_pos.le) hy.2

/-- For `y ∈ Set.Ioo 0 (weightedIntSize p rVal μLaw (ωbar / rBound))`,
`(weightedThreshold p rVal μLaw y).toReal` lies in `Set.Ioo 0 (ωbar / rBound)`. -/
theorem weightedThreshold_toReal_mem_Ioo
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hrBound_pos : 0 < rBound)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (weightedIntSize p rVal μLaw (ωbar / rBound))) :
    (weightedThreshold p rVal μLaw y).toReal ∈ Set.Ioo 0 (ωbar / rBound) := by
  have ⟨i₀, _, _⟩ := hpos
  have : ∀ i, IsProbabilityMeasure (μLaw i) := fun i ↦ (hTyp i).prob
  have hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)) := fun i ↦ (hTyp i).cdf_continuous
  exact genThreshold_toReal_mem_Ioo (weightedIntSize_zero p rVal μLaw)
    (weightedIntSize_mono hp hr μLaw) (continuousOn_weightedIntSize p hr μLaw hc)
    (div_nonneg (hTyp i₀).ωbar_pos.le hrBound_pos.le) hy

/-- Strict monotonicity of `y ↦ (weightedThreshold p rVal μLaw y).toReal` on
`Set.Icc 0 (weightedIntSize p rVal μLaw (ωbar / rBound))`. -/
theorem strictMonoOn_weightedThreshold_toReal
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hrBound_pos : 0 < rBound) :
    StrictMonoOn (fun y ↦ (weightedThreshold p rVal μLaw y).toReal)
      (Set.Icc 0 (weightedIntSize p rVal μLaw (ωbar / rBound))) := by
  have ⟨i₀, _, _⟩ := hpos
  have : ∀ i, IsProbabilityMeasure (μLaw i) := fun i ↦ (hTyp i).prob
  have hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)) := fun i ↦ (hTyp i).cdf_continuous
  exact strictMonoOn_genThreshold_toReal (weightedIntSize_zero p rVal μLaw)
    (weightedIntSize_mono hp hr μLaw) (continuousOn_weightedIntSize p hr μLaw hc)
    (div_nonneg (hTyp i₀).ωbar_pos.le hrBound_pos.le)

/-- Continuity of `y ↦ (weightedThreshold p rVal μLaw y).toReal` on
`Set.Icc 0 (weightedIntSize p rVal μLaw (ωbar / rBound))`. -/
theorem continuousOn_weightedThreshold_toReal
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound) :
    ContinuousOn (fun y ↦ (weightedThreshold p rVal μLaw y).toReal)
      (Set.Icc 0 (weightedIntSize p rVal μLaw (ωbar / rBound))) := by
  have ⟨i₀, _, _⟩ := hpos
  have : ∀ i, IsProbabilityMeasure (μLaw i) := fun i ↦ (hTyp i).prob
  have hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)) := fun i ↦ (hTyp i).cdf_continuous
  exact continuousOn_genThreshold_toReal (weightedIntSize_zero p rVal μLaw)
    (weightedIntSize_mono hp hr μLaw) (continuousOn_weightedIntSize p hr μLaw hc)
    (strictMonoOn_weightedIntSize hp hr hpos hTyp hω hrBound_pos hrBound)
    (div_pos (hTyp i₀).ωbar_pos hrBound_pos)

/-- Derivative of `y ↦ (weightedThreshold p rVal μLaw y).toReal` on
`Set.Ioo 0 (weightedIntSize p rVal μLaw (ωbar / rBound))`. -/
theorem hasDerivAt_weightedThreshold_toReal
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (weightedIntSize p rVal μLaw (ωbar / rBound))) :
    HasDerivAt (fun z ↦ (weightedThreshold p rVal μLaw z).toReal)
      (1 / ∑ i : Fin n, p i * rVal i ^ 2 * (weightedThreshold p rVal μLaw y).toReal *
        f i (rVal i * (weightedThreshold p rVal μLaw y).toReal)) y := by
  have : ∀ i, IsProbabilityMeasure (μLaw i) := fun i ↦ (hTyp i).prob
  have hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)) := fun i ↦ (hTyp i).cdf_continuous
  have ⟨i₀, _, _⟩ := hpos
  have hB : 0 ≤ ωbar / rBound := div_nonneg (hTyp i₀).ωbar_pos.le hrBound_pos.le
  let g : ℝ → ℝ := fun z ↦ (weightedThreshold p rVal μLaw z).toReal
  have hg_cont : ContinuousAt g y :=
    (continuousOn_weightedThreshold_toReal hp hr hpos hTyp hω hrBound_pos hrBound).continuousAt
      (Icc_mem_nhds hy.1 hy.2)
  have ht : g y ∈ Set.Ioo 0 (ωbar / rBound) :=
    weightedThreshold_toReal_mem_Ioo hp hr hpos hTyp hrBound_pos hy
  have hf := hasDerivAt_weightedIntSize (p := p) hr hTyp hrBound_pos hrBound ht
  have hf_pos := weightedIntSize_deriv_pos hp hr hpos hTyp hω hrBound_pos hrBound ht
  have hfg : ∀ᶠ z in 𝓝 y, weightedIntSize p rVal μLaw (g z) = z := by
    refine eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ ?_
    have htop : weightedThreshold p rVal μLaw z < ⊤ :=
      (weightedThreshold_le_of_le_weightedIntSize p rVal μLaw hB hz.2.le).trans_lt
        ENNReal.ofReal_lt_top
    exact weightedIntSize_weightedThreshold_eq hp hr μLaw hc hz.1.le htop
  simpa only [one_div] using hf.of_local_left_inverse hg_cont hf_pos.ne' hfg

/-- Derivative of `y ↦ (weightedThreshold p rVal μLaw y).toReal` expressed directly in terms of
`0 < y`, `weightedThreshold p rVal μLaw y < ⊤`, and `(weightedThreshold p rVal μLaw y).toReal *
rBound < ωbar`. -/
theorem hasDerivAt_weightedThreshold_toReal_of_lt
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound)
    {y : ℝ} (hy : 0 < y) (htop : weightedThreshold p rVal μLaw y < ⊤)
    (hlt : (weightedThreshold p rVal μLaw y).toReal * rBound < ωbar) :
    HasDerivAt (fun z ↦ (weightedThreshold p rVal μLaw z).toReal)
      (1 / ∑ i : Fin n, p i * rVal i ^ 2 * (weightedThreshold p rVal μLaw y).toReal *
        f i (rVal i * (weightedThreshold p rVal μLaw y).toReal)) y := by
  have : ∀ i, IsProbabilityMeasure (μLaw i) := fun i ↦ (hTyp i).prob
  have hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)) := fun i ↦ (hTyp i).cdf_continuous
  have hdiv : (weightedThreshold p rVal μLaw y).toReal < ωbar / rBound :=
    (lt_div_iff₀ hrBound_pos).mpr hlt
  have hinv := weightedIntSize_weightedThreshold_eq hp hr μLaw hc hy.le htop
  have hmono := strictMonoOn_weightedIntSize hp hr hpos hTyp hω hrBound_pos hrBound
  have hy_lt : y < weightedIntSize p rVal μLaw (ωbar / rBound) := by
    rw [← hinv]
    exact hmono ⟨ENNReal.toReal_nonneg, hdiv.le⟩
      ⟨(ENNReal.toReal_nonneg.trans_lt hdiv).le, le_rfl⟩ hdiv
  exact hasDerivAt_weightedThreshold_toReal hp hr hpos hTyp hω hrBound_pos hrBound ⟨hy, hy_lt⟩

/-- Derivative of the reciprocal weighted threshold
`y ↦ ((weightedThreshold p rVal μLaw y).toReal)⁻¹` on
`Set.Ioo 0 (weightedIntSize p rVal μLaw (ωbar / rBound))`, summing over types with `0 < rVal i`.
-/
theorem hasDerivAt_inv_weightedThreshold_toReal
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (weightedIntSize p rVal μLaw (ωbar / rBound))) :
    HasDerivAt (fun z ↦ ((weightedThreshold p rVal μLaw z).toReal)⁻¹)
      (-1 / ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < rVal i),
        (p i / rVal i) * (rVal i * (weightedThreshold p rVal μLaw y).toReal) ^ 3 *
          f i (rVal i * (weightedThreshold p rVal μLaw y).toReal)) y := by
  let t : ℝ := (weightedThreshold p rVal μLaw y).toReal
  have ht : t ∈ Set.Ioo 0 (ωbar / rBound) :=
    weightedThreshold_toReal_mem_Ioo hp hr hpos hTyp hrBound_pos hy
  have hderiv := (hasDerivAt_weightedThreshold_toReal hp hr hpos hTyp hω hrBound_pos hrBound hy).inv
    ht.1.ne'
  have hden_pos := weightedIntSize_deriv_pos hp hr hpos hTyp hω hrBound_pos hrBound ht
  have hsum_eq :
      t ^ 2 * ∑ i : Fin n, p i * rVal i ^ 2 * t * f i (rVal i * t) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < rVal i),
          (p i / rVal i) * (rVal i * t) ^ 3 * f i (rVal i * t) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hr i) with hr0 | hr_pos
    · simp [← hr0]
    · simp only [hr_pos, ↓reduceIte]; field_simp [hr_pos.ne']
  convert hderiv using 1
  change -1 / (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < rVal i),
      (p i / rVal i) * (rVal i * t) ^ 3 * f i (rVal i * t)) =
    -(1 / ∑ i : Fin n, p i * rVal i ^ 2 * t * f i (rVal i * t)) / t ^ 2
  rw [← hsum_eq]
  field_simp [ht.1.ne', hden_pos.ne']

/-- Convexity of the reciprocal weighted-sum threshold
`y ↦ ((weightedThreshold p rVal μLaw y).toReal)⁻¹` on
`Set.Ioc 0 (weightedIntSize p rVal μLaw (ωbar / rBound))`. -/
theorem convexOn_inv_weightedThreshold
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound) :
    ConvexOn ℝ (Set.Ioc 0 (weightedIntSize p rVal μLaw (ωbar / rBound)))
      (fun y ↦ ((weightedThreshold p rVal μLaw y).toReal)⁻¹) := by
  have : ∀ i, IsProbabilityMeasure (μLaw i) := fun i ↦ (hTyp i).prob
  have hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)) := fun i ↦ (hTyp i).cdf_continuous
  have ⟨i₀, _, _⟩ := hpos
  have hB : 0 ≤ ωbar / rBound := div_nonneg (hTyp i₀).ωbar_pos.le hrBound_pos.le
  let g : ℝ → ℝ := fun y ↦ (weightedThreshold p rVal μLaw y).toReal
  have hg_pos : ∀ y ∈ Set.Ioc 0 (weightedIntSize p rVal μLaw (ωbar / rBound)), g y ≠ 0 := by
    intro y hy h0
    have htop : weightedThreshold p rVal μLaw y < ⊤ :=
      (weightedThreshold_le_of_le_weightedIntSize p rVal μLaw hB hy.2).trans_lt
        ENNReal.ofReal_lt_top
    have heq := weightedIntSize_weightedThreshold_eq hp hr μLaw hc hy.1.le htop
    change weightedIntSize p rVal μLaw (g y) = y at heq
    rw [h0, weightedIntSize_zero] at heq
    exact hy.1.ne heq
  have hinv_cont := ((continuousOn_weightedThreshold_toReal hp hr hpos hTyp hω hrBound_pos
    hrBound).mono Set.Ioc_subset_Icc_self).inv₀ hg_pos
  have hinv_diff : DifferentiableOn ℝ (fun y ↦ (g y)⁻¹)
      (interior (Set.Ioc 0 (weightedIntSize p rVal μLaw (ωbar / rBound)))) := by
    rw [interior_Ioc]
    exact fun y hy ↦ (hasDerivAt_inv_weightedThreshold_toReal hp hr hpos hTyp hω hrBound_pos
      hrBound hy).differentiableAt.differentiableWithinAt
  have hderiv_mono : MonotoneOn (deriv (fun y ↦ (g y)⁻¹))
      (interior (Set.Ioc 0 (weightedIntSize p rVal μLaw (ωbar / rBound)))) := by
    rw [interior_Ioc]
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    rw [(hasDerivAt_inv_weightedThreshold_toReal hp hr hpos hTyp hω hrBound_pos hrBound hy₁).deriv,
      (hasDerivAt_inv_weightedThreshold_toReal hp hr hpos hTyp hω hrBound_pos hrBound hy₂).deriv]
    have ht₁ := weightedThreshold_toReal_mem_Ioo hp hr hpos hTyp hrBound_pos hy₁
    have ht₂ := weightedThreshold_toReal_mem_Ioo hp hr hpos hTyp hrBound_pos hy₂
    have hg_le : g y₁ ≤ g y₂ :=
      (strictMonoOn_weightedThreshold_toReal hp hr hpos hTyp hrBound_pos).monotoneOn
        ⟨hy₁.1.le, hy₁.2.le⟩ ⟨hy₂.1.le, hy₂.2.le⟩ hy₁₂
    have hsum_le :
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < rVal i),
            (p i / rVal i) * (rVal i * g y₁) ^ 3 * f i (rVal i * g y₁) ≤
          ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < rVal i),
            (p i / rVal i) * (rVal i * g y₂) ^ 3 * f i (rVal i * g y₂) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hri : 0 < rVal i := (Finset.mem_filter.mp hi).2
      have hrt₂_le : rVal i * g y₂ ≤ ωbar :=
        (mul_le_mul (hrBound i) ht₂.2.le ht₂.1.le hrBound_pos.le).trans_eq
          (mul_div_cancel₀ ωbar hrBound_pos.ne')
      have hrt₁_le : rVal i * g y₁ ≤ rVal i * g y₂ := mul_le_mul_of_nonneg_left hg_le hri.le
      have hcube_le := (hTyp i).cube_mul_density_mono_Ioc
        ⟨mul_pos hri ht₁.1, hrt₁_le.trans hrt₂_le⟩ ⟨mul_pos hri ht₂.1, hrt₂_le⟩ hrt₁_le
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcube_le (div_nonneg (hp i) hri.le)
    have hsum₁_pos :
        0 < ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < rVal i),
          (p i / rVal i) * (rVal i * g y₁) ^ 3 * f i (rVal i * g y₁) := by
      have ⟨j₀, hpj, hrj⟩ := hpos
      have hj_nn : ∀ i ∈ Finset.univ.filter (fun i ↦ 0 < rVal i),
          0 ≤ (p i / rVal i) * (rVal i * g y₁) ^ 3 * f i (rVal i * g y₁) := by
        intro i hi
        have hri : 0 < rVal i := (Finset.mem_filter.mp hi).2
        have hrti_le : rVal i * g y₁ ≤ ωbar :=
          (mul_le_mul (hrBound i) ht₁.2.le ht₁.1.le hrBound_pos.le).trans_eq
            (mul_div_cancel₀ ωbar hrBound_pos.ne')
        exact mul_nonneg (mul_nonneg (div_nonneg (hp i) hri.le)
          (pow_nonneg (mul_pos hri ht₁.1).le 3))
          ((hTyp i).density_nonneg _ ⟨mul_pos hri ht₁.1, hrti_le⟩)
      have hrtj_le : rVal j₀ * g y₁ ≤ ωbar :=
        (mul_le_mul (hrBound j₀) ht₁.2.le ht₁.1.le hrBound_pos.le).trans_eq
          (mul_div_cancel₀ ωbar hrBound_pos.ne')
      have hj_pos : 0 < (p j₀ / rVal j₀) * (rVal j₀ * g y₁) ^ 3 * f j₀ (rVal j₀ * g y₁) :=
        mul_pos (mul_pos (div_pos hpj hrj) (pow_pos (mul_pos hrj ht₁.1) 3))
          ((hTyp j₀).density_pos_of_cdf_ωbar_pos (hω j₀) _ ⟨mul_pos hrj ht₁.1, hrtj_le⟩)
      exact hj_pos.trans_le (Finset.single_le_sum hj_nn
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hrj⟩))
    simpa only [neg_div] using neg_le_neg (one_div_le_one_div_of_le hsum₁_pos hsum_le)
  exact hderiv_mono.convexOn_of_deriv (convex_Ioc _ _) hinv_cont hinv_diff

/-- Linear-shift corollary: `c ↦ ((weightedThreshold p rVal μLaw (s + scale * c)).toReal)⁻¹`
is convex on `{c : ℝ | 0 < s + scale * c ∧ s + scale * c ≤
weightedIntSize p rVal μLaw (ωbar / rBound)}`. -/
theorem convexOn_inv_weightedThreshold_shift
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound) (s scale : ℝ) :
    ConvexOn ℝ
      {c : ℝ | 0 < s + scale * c ∧
        s + scale * c ≤ weightedIntSize p rVal μLaw (ωbar / rBound)}
      (fun c ↦ ((weightedThreshold p rVal μLaw (s + scale * c)).toReal)⁻¹) :=
  convexOn_comp_linear
    (convexOn_inv_weightedThreshold hp hr hpos hTyp hω hrBound_pos hrBound) s scale

/-- Second-order weighted CDF sensitivity bound for the resource-independent adaptive threshold
policy. -/
theorem weighted_secondOrder_sensitivity_bound
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (μLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) ωbar)
    (hrBound_pos : 0 < rBound) (hrBound : ∀ i, rVal i ≤ rBound)
    {s a rem w : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hrem : 0 < rem)
    (htop : weightedThreshold p rVal μLaw ((s + a) / rem) < ⊤)
    (hbound : rBound * (weightedThreshold p rVal μLaw ((s + a) / rem)).toReal ≤ ωbar)
    (hw : w ∈ Set.Icc 0 a) :
    rem * ∑ k : Fin n, p k * rVal k *
        (cdfExt (μLaw k) (ENNReal.ofReal (rVal k) *
            weightedThreshold p rVal μLaw ((s + a) / rem)) -
          cdfExt (μLaw k) (ENNReal.ofReal (rVal k) *
            weightedThreshold p rVal μLaw ((s + a - w) / rem))) ≤
      ((typicalM lam gam1 gam2 - 1) * w ^ 2) /
          (a * (weightedThreshold p rVal μLaw ((s + a) / rem)).toReal) +
        w / (weightedThreshold p rVal μLaw ((s + a) / rem)).toReal := by
  have : ∀ i, IsProbabilityMeasure (μLaw i) := fun i ↦ (hTyp i).prob
  have hc : ∀ i, Continuous (ProbabilityTheory.cdf (μLaw i)) := fun i ↦ (hTyp i).cdf_continuous
  let y₀ : ℝ := (s + a) / rem
  have hy₀_pos : 0 < y₀ := div_pos (add_pos_of_nonneg_of_pos hs ha) hrem
  let t₀ : ℝ := (weightedThreshold p rVal μLaw y₀).toReal
  have ht₀_le : t₀ ≤ ωbar / rBound := (le_div_iff₀' hrBound_pos).mpr hbound
  have hint_t₀ : weightedIntSize p rVal μLaw t₀ = y₀ :=
    weightedIntSize_weightedThreshold_eq hp hr μLaw hc hy₀_pos.le htop
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ by
    rw [← h0, weightedIntSize_zero] at hint_t₀; exact hy₀_pos.ne hint_t₀
  have hy₀_le : y₀ ≤ weightedIntSize p rVal μLaw (ωbar / rBound) :=
    hint_t₀ ▸ weightedIntSize_mono hp hr μLaw ht₀_le
  let φ : ℝ → ℝ := fun v ↦ (weightedThreshold p rVal μLaw ((s + v) / rem)).toReal
  let H : ℝ → ℝ :=
    fun v ↦ rem * ∑ k : Fin n, p k * rVal k * ProbabilityTheory.cdf (μLaw k) (rVal k * φ v)
  have hmap_Icc : ∀ v ∈ Set.Icc 0 a,
      (s + v) / rem ∈ Set.Icc 0 (weightedIntSize p rVal μLaw (ωbar / rBound)) := fun v hv ↦
    ⟨div_nonneg (add_nonneg hs hv.1) hrem.le,
      (div_le_div_of_nonneg_right (by linarith [hv.2]) hrem.le).trans hy₀_le⟩
  have hmap_Ioc : ∀ v ∈ Set.Ioc 0 a,
      (s + v) / rem ∈ Set.Ioc 0 (weightedIntSize p rVal μLaw (ωbar / rBound)) := fun v hv ↦
    ⟨div_pos (add_pos_of_nonneg_of_pos hs hv.1) hrem, (hmap_Icc v ⟨hv.1.le, hv.2⟩).2⟩
  have hmap_Ioo : ∀ v ∈ Set.Ioo 0 a,
      (s + v) / rem ∈ Set.Ioo 0 (weightedIntSize p rVal μLaw (ωbar / rBound)) := fun v hv ↦
    ⟨div_pos (add_pos_of_nonneg_of_pos hs hv.1) hrem,
      (div_lt_div_of_pos_right (by linarith [hv.2]) hrem).trans_le hy₀_le⟩
  have hφ_cont_Icc : ContinuousOn φ (Set.Icc 0 a) := by
    have hcont := continuousOn_weightedThreshold_toReal hp hr hpos hTyp hω hrBound_pos hrBound
    have hlin : Continuous (fun v : ℝ ↦ (s + v) / rem) :=
      (continuous_const.add continuous_id).div_const rem
    exact hcont.comp hlin.continuousOn hmap_Icc
  have hφ_pos : ∀ v ∈ Set.Ioc 0 a, 0 < φ v := by
    intro v hv
    rcases hv.2.lt_or_eq with hv_lt | rfl
    · exact (weightedThreshold_toReal_mem_Ioo hp hr hpos hTyp hrBound_pos
        ⟨(hmap_Ioc v hv).1, (div_lt_div_of_pos_right (by linarith) hrem).trans_le hy₀_le⟩).1
    · exact ht₀_pos
  have hφ_conv : ConvexOn ℝ (Set.Ioc 0 a) (fun v ↦ (φ v)⁻¹) := by
    have hconv := convexOn_inv_weightedThreshold_shift hp hr hpos hTyp hω hrBound_pos hrBound
      (s / rem) (1 / rem)
    have hsub : Set.Ioc 0 a ⊆ {v : ℝ | 0 < s / rem + (1 / rem) * v ∧
        s / rem + (1 / rem) * v ≤ weightedIntSize p rVal μLaw (ωbar / rBound)} := by
      intro v hv
      have hmv := hmap_Ioc v hv
      have heq : s / rem + (1 / rem) * v = (s + v) / rem := by ring
      rw [Set.mem_ofPred_eq, heq]
      exact hmv
    refine (hconv.subset hsub (convex_Ioc 0 a)).congr fun v _ ↦ ?_
    have heq : s / rem + (1 / rem) * v = (s + v) / rem := by ring
    dsimp [φ]; rw [heq]
  have hH_cont : ContinuousOn H (Set.Icc 0 a) :=
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul ((hc k).continuousOn.comp (continuousOn_const.mul hφ_cont_Icc)
        fun _ _ ↦ Set.mem_univ _))
  have hH_deriv : ∀ v ∈ Set.Ioo 0 a, HasDerivAt H (φ v)⁻¹ v := by
    intro v hv
    have hv_oo := hmap_Ioo v hv
    have hφ_oo := weightedThreshold_toReal_mem_Ioo hp hr hpos hTyp hrBound_pos hv_oo
    let D : ℝ := ∑ j : Fin n, p j * rVal j ^ 2 * φ v * f j (rVal j * φ v)
    let S : ℝ := ∑ k : Fin n, p k * rVal k ^ 2 * f k (rVal k * φ v)
    have hd_φ_raw := hasDerivAt_weightedThreshold_toReal hp hr hpos hTyp hω hrBound_pos hrBound
      hv_oo
    have hd_lin : HasDerivAt (fun x : ℝ ↦ (s + x) / rem) (1 / rem) v := by
      simpa only [one_div] using ((hasDerivAt_id' v).const_add s).div_const rem
    have hd_φ : HasDerivAt φ ((1 / rem) / D) v := by
      have hcomp := hd_φ_raw.comp v hd_lin
      rw [show (1 / rem) / D =
          (1 / ∑ i : Fin n, p i * rVal i ^ 2 *
            (weightedThreshold p rVal μLaw ((s + v) / rem)).toReal *
            f i (rVal i * (weightedThreshold p rVal μLaw ((s + v) / rem)).toReal)) *
            (1 / rem) by
        dsimp [D, φ]; ring]
      exact hcomp
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun x ↦ p k * rVal k * ProbabilityTheory.cdf (μLaw k) (rVal k * φ x))
          (p k * rVal k ^ 2 * f k (rVal k * φ v) * ((1 / rem) / D)) v := by
      intro k _
      rcases eq_or_lt_of_le (hr k) with hr0 | hr_pos
      · simp only [← hr0, mul_zero, zero_mul, zero_pow two_ne_zero]
        exact hasDerivAt_const v 0
      · have hrφ_lt : rVal k * φ v < ωbar := by
          calc
            rVal k * φ v < rVal k * (ωbar / rBound) := mul_lt_mul_of_pos_left hφ_oo.2 hr_pos
            _ ≤ rBound * (ωbar / rBound) :=
              mul_le_mul_of_nonneg_right (hrBound k)
                (div_nonneg (hTyp k).ωbar_pos.le hrBound_pos.le)
            _ = ωbar := mul_div_cancel₀ ωbar hrBound_pos.ne'
        have hd_cdf := (hTyp k).hasDerivAt_cdf ⟨mul_pos hr_pos hφ_oo.1, hrφ_lt⟩
        have hcomp := (hd_cdf.comp v (hd_φ.const_mul (rVal k))).const_mul (p k * rVal k)
        rw [show p k * rVal k ^ 2 * f k (rVal k * φ v) * ((1 / rem) / D) =
          p k * rVal k * (f k (rVal k * φ v) * (rVal k * ((1 / rem) / D))) by ring]
        exact hcomp
    have hsum : HasDerivAt H (rem * (S * ((1 / rem) / D))) v := by
      have hs' := (HasDerivAt.fun_sum hterm).const_mul rem
      simpa only [S, ← Finset.sum_mul] using hs'
    have hden_pos : 0 < D :=
      weightedIntSize_deriv_pos hp hr hpos hTyp hω hrBound_pos hrBound hφ_oo
    have hD_eq : S * φ v = D := by
      dsimp [S, D]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hS_ne : S ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hD_eq; exact hden_pos.ne' hD_eq.symm
    rw [show (φ v)⁻¹ = rem * (S * ((1 / rem) / D)) by
      rw [← hD_eq]; field_simp [hrem.ne', hS_ne, hφ_oo.1.ne']]
    exact hsum
  have hH_ratio : t₀ * (H a - H 0) ≤ typicalM lam gam1 gam2 * a := by
    have hφ0_le : φ 0 ≤ φ a :=
      ENNReal.toReal_mono htop.ne
        (weightedThreshold_mono p rVal μLaw (div_le_div_of_nonneg_right (by linarith) hrem.le))
    have hφa_eq : φ a = t₀ := rfl
    have htop_0 : weightedThreshold p rVal μLaw (s / rem) < ⊤ :=
      (weightedThreshold_mono p rVal μLaw
        (div_le_div_of_nonneg_right (by linarith) hrem.le)).trans_lt htop
    have hint_φ0 : weightedIntSize p rVal μLaw (φ 0) = s / rem := by
      simpa [φ] using weightedIntSize_weightedThreshold_eq hp hr μLaw hc
        (div_nonneg hs hrem.le) htop_0
    have hterm_le : ∀ k : Fin n,
        p k * ((rVal k * φ a) * (ProbabilityTheory.cdf (μLaw k) (rVal k * φ a) -
            ProbabilityTheory.cdf (μLaw k) (rVal k * φ 0))) ≤
          p k * (typicalM lam gam1 gam2 *
            (intSize (μLaw k) (rVal k * φ a) - intSize (μLaw k) (rVal k * φ 0))) := by
      intro k
      refine mul_le_mul_of_nonneg_left ?_ (hp k)
      have hw1 : 0 ≤ rVal k * φ 0 := mul_nonneg (hr k) ENNReal.toReal_nonneg
      have hw12 : rVal k * φ 0 ≤ rVal k * φ a := mul_le_mul_of_nonneg_left hφ0_le (hr k)
      have hw2 : rVal k * φ a ≤ ωbar :=
        (mul_le_mul_of_nonneg_right (hrBound k) ht₀_pos.le).trans hbound
      exact (hTyp k).typical_ratio_bound hw1 hw12 hw2 |>.trans_eq
        (by rw [setIntegral_Ioc_id_eq_intSize_sub (μLaw k) hw1 hw12])
    have hsum_bound := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_le k
    have h_lhs : t₀ * (H a - H 0) = rem * ∑ k : Fin n, p k * ((rVal k * φ a) *
        (ProbabilityTheory.cdf (μLaw k) (rVal k * φ a) -
          ProbabilityTheory.cdf (μLaw k) (rVal k * φ 0))) := by
      dsimp [H]
      rw [hφa_eq, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm t₀ rem, mul_assoc,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h_rhs : rem * ∑ k : Fin n, p k * (typicalM lam gam1 gam2 *
          (intSize (μLaw k) (rVal k * φ a) - intSize (μLaw k) (rVal k * φ 0))) =
        typicalM lam gam1 gam2 * rem *
          (weightedIntSize p rVal μLaw (φ a) - weightedIntSize p rVal μLaw (φ 0)) := by
      simp only [weightedIntSize_def]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc
      t₀ * (H a - H 0) ≤ rem * ∑ k : Fin n, p k * (typicalM lam gam1 gam2 *
            (intSize (μLaw k) (rVal k * φ a) - intSize (μLaw k) (rVal k * φ 0))) :=
          h_lhs ▸ mul_le_mul_of_nonneg_left hsum_bound hrem.le
      _ = typicalM lam gam1 gam2 * rem *
            (weightedIntSize p rVal μLaw (φ a) - weightedIntSize p rVal μLaw (φ 0)) := h_rhs
      _ = typicalM lam gam1 gam2 * rem * ((s + a) / rem - s / rem) := by
          rw [hφa_eq, hint_t₀, hint_φ0]
      _ = typicalM lam gam1 gam2 * a := by field_simp [hrem.ne']; ring
  have hmain := secondOrder_sensitivity_of_inv_convex ha ht₀_pos
    hφ_pos (hφ_cont_Icc.mono Set.Ioc_subset_Icc_self) rfl hφ_conv hH_cont hH_deriv hH_ratio w hw
  have htop_w : weightedThreshold p rVal μLaw ((s + a - w) / rem) < ⊤ :=
    (weightedThreshold_mono p rVal μLaw
      (div_le_div_of_nonneg_right (by linarith [hw.1]) hrem.le)).trans_lt htop
  have hcdf_a : ∀ k : Fin n,
      cdfExt (μLaw k) (ENNReal.ofReal (rVal k) * weightedThreshold p rVal μLaw ((s + a) / rem)) =
        ProbabilityTheory.cdf (μLaw k) (rVal k * φ a) := fun k ↦ by
    rw [← ENNReal.ofReal_toReal htop.ne, ← ENNReal.ofReal_mul (hr k),
      cdfExt_ofReal _ (mul_nonneg (hr k) ENNReal.toReal_nonneg)]
  have hcdf_aw : ∀ k : Fin n,
      cdfExt (μLaw k)
          (ENNReal.ofReal (rVal k) * weightedThreshold p rVal μLaw ((s + a - w) / rem)) =
        ProbabilityTheory.cdf (μLaw k) (rVal k * φ (a - w)) := fun k ↦ by
    have hzt : weightedThreshold p rVal μLaw ((s + a - w) / rem) = ENNReal.ofReal (φ (a - w)) := by
      dsimp [φ]; rw [← add_sub_assoc]; exact (ENNReal.ofReal_toReal htop_w.ne).symm
    rw [hzt, ← ENNReal.ofReal_mul (hr k), cdfExt_ofReal _ (mul_nonneg (hr k) ENNReal.toReal_nonneg)]
  have hlhs_eq :
      rem * ∑ k : Fin n, p k * rVal k *
          (cdfExt (μLaw k) (ENNReal.ofReal (rVal k) *
              weightedThreshold p rVal μLaw ((s + a) / rem)) -
            cdfExt (μLaw k) (ENNReal.ofReal (rVal k) *
              weightedThreshold p rVal μLaw ((s + a - w) / rem))) =
        H a - H (a - w) := by
    simp_rw [hcdf_a, hcdf_aw]; dsimp [H]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simpa [hlhs_eq] using hmain

end WeightedSensitivity

/-! ### Benchmark non-vacuity witness -/

section BenchmarkWitness

/-- Concrete two-type benchmark instance on `TauCeti.Probability.uniformMeasure 0 1` verifying
joint satisfiability of the weighted-sum threshold convexity and second-order sensitivity
hypotheses. -/
theorem uniformUnit_twoType_witness :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let rVal : Fin 2 → ℝ := ![1, 2]
    let μLaw : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
    ConvexOn ℝ (Set.Ioc 0 (weightedIntSize p rVal μLaw (1 / 2)))
      (fun y ↦ ((weightedThreshold p rVal μLaw y).toReal)⁻¹) := by
  intro p rVal μLaw
  have hp : ∀ i, 0 ≤ p i := fun _ ↦ by norm_num
  have hr : ∀ i, 0 ≤ rVal i := fun i ↦ by fin_cases i <;> norm_num [rVal]
  have hpos : ∃ i, 0 < p i ∧ 0 < rVal i := ⟨0, by norm_num, by norm_num [rVal]⟩
  have hTyp : ∀ i, IsTypicalClass (μLaw i) (TauCeti.Probability.uniformPDFReal 0 1)
      1 (1 / 2) (3 / 2) 3 := fun _ ↦ isTypicalClass_uniformUnit
  have hω : ∀ i, 0 < ProbabilityTheory.cdf (μLaw i) 1 := fun _ ↦ cdf_uniformUnit_one_pos
  have hrBound : ∀ i, rVal i ≤ (2 : ℝ) := fun i ↦ by fin_cases i <;> norm_num [rVal]
  simpa using convexOn_inv_weightedThreshold hp hr hpos hTyp hω (by norm_num : (0 : ℝ) < 2) hrBound

end BenchmarkWitness

end Papers.arxiv_2012_07933

end
