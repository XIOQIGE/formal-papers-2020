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

public import Papers.arxiv_2012_07933.Problem
public import Papers.arxiv_2012_07933.Thresholds

import Papers.arxiv_2012_07933.ProphetBound

/-!
# Resource-Independent Prophet Threshold Upper Bound

This module formalizes the single-parameter prophet threshold bound for the resource-independent
setting from Section 4 of Jiang and Zhang (`arXiv:2012.07933`).

## Main declarations

* `sharedIntSize`: weighted truncated first moment
  `∑ i, M.p i * intSize (M.sizeLaw i) (rVal i * μ)`.
* `sharedThreshold`: single-parameter threshold multiplier `μ(c)` solving
  `sharedIntSize M rVal μ = (∑ j, c j) / rem`.
* `sharedIntSize_sharedThreshold_eq`: exact inversion of `sharedIntSize` at `sharedThreshold`.
* `expectedOfflineVal_le_resourceIndep_bound`: prophet upper bound under `IsResourceIndep`.

## Source correspondence

* Section 4, Theorem `\ref{TRmain1}` (`\eqref{TR1}`, `\eqref{TR2}`): `sharedIntSize`,
  `sharedThreshold`, `sharedIntSize_sharedThreshold_eq`,
  `expectedOfflineVal_le_resourceIndep_bound`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2012_07933

/-! ### Resource-independent prophet threshold bound -/

/-- Expected truncated size `∑ i, p_i * ∫_{(0, r_i * μ]} u dF_i(u)` evaluated at multiplier `μVal`
in the resource-independent setting. -/
@[expose] noncomputable def sharedIntSize {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (μVal : ℝ) : ℝ :=
  ∑ i : Fin n, M.p i * intSize (M.sizeLaw i) (rVal i * μVal)

/-- Unfolding lemma for `sharedIntSize`. -/
theorem sharedIntSize_def {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ) (μVal : ℝ) :
    sharedIntSize M rVal μVal =
      ∑ i : Fin n, M.p i * intSize (M.sizeLaw i) (rVal i * μVal) := (rfl)

/-- At `μVal = 0`, `sharedIntSize` vanishes. -/
@[simp]
theorem sharedIntSize_zero {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ) :
    sharedIntSize M rVal 0 = 0 := by simp [sharedIntSize_def]

/-- `sharedIntSize` is always nonnegative. -/
theorem sharedIntSize_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (μVal : ℝ) : 0 ≤ sharedIntSize M rVal μVal :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (M.p_nonneg i) (intSize_nonneg (M.sizeLaw i) _)

/-- Monotonicity of `sharedIntSize M rVal` on `Set.Ici 0`. -/
theorem sharedIntSize_mono {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ) :
    MonotoneOn (sharedIntSize M rVal) (Set.Ici 0) := fun x hx y hy hxy ↦ by
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (M.p_nonneg i)
  rcases le_total (rVal i) 0 with hr | hr
  · rw [intSize_of_nonpos _ (mul_nonpos_of_nonpos_of_nonneg hr hx),
      intSize_of_nonpos _ (mul_nonpos_of_nonpos_of_nonneg hr hy)]
  · exact intSize_mono (M.sizeLaw i) (mul_le_mul_of_nonneg_left hxy hr)

/-- Continuity of `sharedIntSize M rVal` on `Set.Ici 0`. -/
theorem continuousOn_sharedIntSize {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ) :
    ContinuousOn (sharedIntSize M rVal) (Set.Ici 0) := by
  refine continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.mul continuousOn_const ?_
  rcases le_total (rVal i) 0 with hr | hr
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦
      intSize_of_nonpos (M.sizeLaw i) (mul_nonpos_of_nonpos_of_nonneg hr hx)
  · exact (continuousOn_intSize (M.sizeLaw i) (M.cdf_continuous i)).comp
      (continuous_const.mul continuous_id).continuousOn fun x hx ↦ mul_nonneg hr hx

/-- Shared threshold multiplier `μ(c)` in `ℝ≥0∞` solving
`sharedIntSize M rVal μ = (∑ j, c j) / rem`, returning `⊤` when `rem = 0` or no finite `μ`
achieves the target. -/
@[expose] noncomputable def sharedThreshold {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (rem : ℕ) (c : Fin m → ℝ) : ℝ≥0∞ :=
  if rem = 0 then ⊤
  else ⨅ (x : ℝ≥0) (_ : (∑ j, c j) / (rem : ℝ) ≤ sharedIntSize M rVal (x : ℝ)),
    (x : ℝ≥0∞)

/-- Unfolding lemma for `sharedThreshold`. -/
theorem sharedThreshold_def {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (c : Fin m → ℝ) :
    sharedThreshold M rVal rem c =
      if rem = 0 then ⊤
      else ⨅ (x : ℝ≥0) (_ : (∑ j, c j) / (rem : ℝ) ≤ sharedIntSize M rVal (x : ℝ)),
        (x : ℝ≥0∞) := (rfl)

/-- At `rem = 0`, `sharedThreshold` equals `⊤`. -/
@[simp]
theorem sharedThreshold_rem_zero {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (c : Fin m → ℝ) : sharedThreshold M rVal 0 c = ⊤ := by simp [sharedThreshold_def]

/-- Characterization of `sharedThreshold M rVal rem c = ⊤` for `rem ≠ 0`. -/
theorem sharedThreshold_eq_top_iff {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    {rem : ℕ} (hrem : rem ≠ 0) (c : Fin m → ℝ) :
    sharedThreshold M rVal rem c = ⊤ ↔
      ∀ x : ℝ≥0, sharedIntSize M rVal (x : ℝ) < (∑ j, c j) / (rem : ℝ) := by
  simp only [sharedThreshold_def, hrem, ↓reduceIte]
  constructor
  · intro htop x; by_contra hle; push Not at hle
    exact ((iInf₂_le x hle).trans_lt ENNReal.coe_lt_top).ne htop
  · intro hlt; exact iInf_eq_top.mpr fun x ↦ iInf_eq_top.mpr fun hx ↦ absurd hx (hlt x).not_ge

/-- If `0 ≤ x` and `(∑ j, c j) / rem ≤ sharedIntSize M rVal x` (with `rem ≠ 0`), then
`sharedThreshold M rVal rem c ≤ ENNReal.ofReal x`. -/
theorem sharedThreshold_le_of_le_sharedIntSize {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) {rem : ℕ} (hrem : rem ≠ 0) (c : Fin m → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hle : (∑ j, c j) / (rem : ℝ) ≤ sharedIntSize M rVal x) :
    sharedThreshold M rVal rem c ≤ ENNReal.ofReal x := by
  simp only [sharedThreshold_def, hrem, ↓reduceIte, ENNReal.ofReal_eq_coe_nnreal hx]
  exact iInf₂_le (⟨x, hx⟩ : ℝ≥0) hle

/-- Monotonicity of `sharedThreshold` in the capacity vector `c`. -/
theorem sharedThreshold_mono_c {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) {c₁ c₂ : Fin m → ℝ} (hcc : ∀ j, c₁ j ≤ c₂ j) :
    sharedThreshold M rVal rem c₁ ≤ sharedThreshold M rVal rem c₂ := by
  rw [sharedThreshold_def, sharedThreshold_def]; split_ifs
  · exact le_rfl
  · refine le_iInf₂ fun x hx ↦ iInf₂_le x ?_
    exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hcc j)
      (Nat.cast_nonneg rem)).trans hx

/-- Antitonicity of `sharedThreshold` in `rem` when `∀ j, 0 ≤ c j`. -/
theorem sharedThreshold_anti_rem {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j) {rem₁ rem₂ : ℕ} (hrem : rem₁ ≤ rem₂) :
    sharedThreshold M rVal rem₂ c ≤ sharedThreshold M rVal rem₁ c := by
  by_cases h1 : rem₁ = 0
  · subst h1; simp
  · have h2 : rem₂ ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero h1) hrem)
    simp only [sharedThreshold_def, h1, h2, ↓reduceIte]
    refine le_iInf₂ fun x hx ↦ iInf₂_le x ?_
    exact (div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hc j)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)) (Nat.cast_le.mpr hrem)).trans hx

/-- Exact inversion of `sharedIntSize` at `sharedThreshold` whenever `rem ≠ 0`, `∀ j, 0 ≤ c j`,
and `sharedThreshold M rVal rem c < ⊤`. -/
theorem sharedIntSize_sharedThreshold_eq {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) {rem : ℕ} (hrem : rem ≠ 0) {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j)
    (htop : sharedThreshold M rVal rem c < ⊤) :
    sharedIntSize M rVal (sharedThreshold M rVal rem c).toReal = (∑ j, c j) / (rem : ℝ) := by
  set y := (∑ j, c j) / (rem : ℝ); set z := sharedThreshold M rVal rem c; set t := z.toReal
  have hy0 : 0 ≤ y := div_nonneg (Finset.sum_nonneg fun j _ ↦ hc j) (Nat.cast_nonneg rem)
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hzt : ENNReal.ofReal t = z := ENNReal.ofReal_toReal htop.ne
  have hcont := continuousOn_sharedIntSize M rVal; have hmono := sharedIntSize_mono M rVal
  have hle_y : y ≤ sharedIntSize M rVal t := by
    have hseq : ∀ k : ℕ, y ≤ sharedIntSize M rVal (t + 1 / (k + 1 : ℝ)) := fun k ↦ by
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hlt_z : z < ENNReal.ofReal (t + 1 / (k + 1 : ℝ)) := by
        rw [← hzt]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hex : ∃ x : ℝ≥0, y ≤ sharedIntSize M rVal (x : ℝ) ∧
          (x : ℝ) < t + 1 / (k + 1 : ℝ) := by
        by_contra hno; push Not at hno
        have hbound : ENNReal.ofReal (t + 1 / (k + 1 : ℝ)) ≤ z := by
          change ENNReal.ofReal (t + 1 / (k + 1 : ℝ)) ≤ sharedThreshold M rVal rem c
          simp only [sharedThreshold_def, hrem, ↓reduceIte]
          refine le_iInf₂ fun x hx ↦ ?_
          rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]; exact hno x hx
        exact hlt_z.not_ge hbound
      obtain ⟨x, hx_int, hx_lt⟩ := hex
      exact hx_int.trans (hmono (Set.mem_Ici.mpr x.2) (Set.mem_Ici.mpr (by positivity)) hx_lt.le)
    have htend0 : Tendsto (fun k : ℕ ↦ t + 1 / (k + 1 : ℝ)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
    exact ge_of_tendsto ((hcont t ht0).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨htend0, Eventually.of_forall fun _ ↦ Set.mem_Ici.mpr (by positivity)⟩))
      (Eventually.of_forall hseq)
  have hy_le : sharedIntSize M rVal t ≤ y := by
    by_contra hlt; push Not at hlt
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
      · have h0 : sharedIntSize M rVal t = 0 := by rw [← ht_zero, sharedIntSize_zero]
        linarith
      · exact ht_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hcont t ht0).tendsto
      (sharedIntSize M rVal t - y) (sub_pos.mpr hlt)
    set s := max 0 (t - min (δ / 2) (t / 2))
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs_lt : s < t := max_lt ht_pos (by
      have : 0 < min (δ / 2) (t / 2) := lt_min (half_pos hδ_pos) (half_pos ht_pos); linarith)
    have hdist_st : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
      linarith [le_max_right (0 : ℝ) (t - min (δ / 2) (t / 2)), min_le_left (δ / 2) (t / 2)]
    have hdist_int := hδ hs0 hdist_st
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono hs0 ht0 hs_lt.le))]
      at hdist_int
    have hle_z : z ≤ ENNReal.ofReal s :=
      sharedThreshold_le_of_le_sharedIntSize M rVal hrem c hs0 (by linarith)
    have hlt_z : ENNReal.ofReal s < z := by
      rw [← hzt]; exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr hs_lt
    exact hlt_z.not_ge hle_z
  exact le_antisymm hy_le hle_y

private theorem resourceIndep_lagrangian_term {m n : ℕ} (M : FiniteRewardModel m n)
    (i : Fin n) {rVal_i : ℝ} (hri : 0 ≤ rVal_i) {θ : ℝ≥0∞} (htop : θ ≠ ⊤)
    (hθ_pos : 0 < θ.toReal) {y : ℝ → ℝ} (hy_meas : Measurable y) (hy_bd : ∀ u, 0 ≤ y u ∧ y u ≤ 1)
    (huy_int : Integrable (fun u ↦ u * y u) (M.sizeLaw i)) :
    rVal_i * ∫ u, y u ∂(M.sizeLaw i) - θ.toReal⁻¹ * ∫ u, u * y u ∂(M.sizeLaw i) ≤
      rVal_i * cdfExt (M.sizeLaw i) (ENNReal.ofReal rVal_i * θ) -
        θ.toReal⁻¹ * intSize (M.sizeLaw i) (rVal_i * θ.toReal) := by
  let μStar := θ.toReal⁻¹; let b_i := rVal_i * θ.toReal
  have hμStar_pos : 0 < μStar := inv_pos.mpr hθ_pos
  have hθ_eq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal htop
  let ind : ℝ → ℝ := Set.indicator (Set.Iic b_i) 1
  have hind_int : Integrable ind (M.sizeLaw i) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hind_val : ∫ u, ind u ∂(M.sizeLaw i) = cdfExt (M.sizeLaw i) (ENNReal.ofReal rVal_i * θ) := by
    dsimp only [ind]
    rw [integral_indicator_one measurableSet_Iic, ← cdf_eq_real, ← hθ_eq,
      ← ENNReal.ofReal_mul hri, cdfExt_ofReal _ (mul_nonneg hri hθ_pos.le)]
  have huind_ae : (fun u ↦ u * ind u) =ᵐ[M.sizeLaw i] Set.indicator (Set.Ioc 0 b_i) id := by
    filter_upwards [M.ae_size_pos i] with u hu
    by_cases hle : u ≤ b_i <;> simp [ind, Set.mem_Iic, Set.mem_Ioc, hu, hle]
  have huind_int : Integrable (fun u ↦ u * ind u) (M.sizeLaw i) :=
    (integrableOn_id_Ioc (M.sizeLaw i) b_i).integrable_indicator
      measurableSet_Ioc |>.congr huind_ae.symm
  have huind_val : ∫ u, u * ind u ∂(M.sizeLaw i) = intSize (M.sizeLaw i) b_i := by
    rw [integral_congr_ae huind_ae, integral_indicator measurableSet_Ioc]; rfl
  have hy_int : Integrable y (M.sizeLaw i) :=
    Integrable.of_bound hy_meas.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hy_bd u).1]; exact (hy_bd u).2)
  have hmb : μStar * b_i = rVal_i := by
    simp only [μStar, b_i]
    rw [← mul_assoc, mul_comm θ.toReal⁻¹ rVal_i, mul_assoc, inv_mul_cancel₀ hθ_pos.ne', mul_one]
  have hineq : ∀ u, (rVal_i - μStar * u) * y u ≤ (rVal_i - μStar * u) * ind u := fun u ↦ by
    by_cases hle : u ≤ b_i
    · have h1 : ind u = 1 := Set.indicator_of_mem (Set.mem_Iic.mpr hle) _
      have hdiff : 0 ≤ rVal_i - μStar * u := by
        linarith [mul_le_mul_of_nonneg_left hle hμStar_pos.le, hmb]
      rw [h1, mul_one]; exact mul_le_of_le_one_right hdiff (hy_bd u).2
    · have h0 : ind u = 0 := Set.indicator_of_notMem (mt Set.mem_Iic.mp hle) _
      have hdiff : rVal_i - μStar * u < 0 := by
        linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hle) hμStar_pos, hmb]
      rw [h0, mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg hdiff.le (hy_bd u).1
  have hintL : Integrable (fun u ↦ (rVal_i - μStar * u) * y u) (M.sizeLaw i) :=
    ((hy_int.const_mul rVal_i).sub (huy_int.const_mul μStar)).congr (ae_of_all _ fun u ↦ by
      simp only [Pi.sub_apply]; ring)
  have hintR : Integrable (fun u ↦ (rVal_i - μStar * u) * ind u) (M.sizeLaw i) :=
    ((hind_int.const_mul rVal_i).sub (huind_int.const_mul μStar)).congr (ae_of_all _ fun u ↦ by
      simp only [Pi.sub_apply]; ring)
  have hmono := integral_mono hintL hintR hineq
  have heqL : ∫ u, (rVal_i - μStar * u) * y u ∂(M.sizeLaw i) =
      rVal_i * ∫ u, y u ∂(M.sizeLaw i) - μStar * ∫ u, u * y u ∂(M.sizeLaw i) := by
    rw [show (fun u ↦ (rVal_i - μStar * u) * y u) =
      fun u ↦ rVal_i * y u - μStar * (u * y u) from by ext u; ring,
      integral_sub (hy_int.const_mul rVal_i) (huy_int.const_mul μStar),
      integral_const_mul, integral_const_mul]
  have heqR : ∫ u, (rVal_i - μStar * u) * ind u ∂(M.sizeLaw i) =
      rVal_i * cdfExt (M.sizeLaw i) (ENNReal.ofReal rVal_i * θ) -
        μStar * intSize (M.sizeLaw i) b_i := by
    rw [← hind_val, ← huind_val, show (fun u ↦ (rVal_i - μStar * u) * ind u) =
      fun u ↦ rVal_i * ind u - μStar * (u * ind u) from by ext u; ring,
      integral_sub (hind_int.const_mul rVal_i) (huind_int.const_mul μStar),
      integral_const_mul, integral_const_mul]
  rwa [heqL, heqR] at hmono

/-- Resource-independent prophet upper bound: under `IsResourceIndep M rVal` and nonnegative
capacities `c`, the expected offline reward is bounded by
`T * ∑ i, M.p i * rVal i *
  cdfExt (M.sizeLaw i) (ENNReal.ofReal (rVal i) * sharedThreshold M rVal T c)`. -/
theorem expectedOfflineVal_le_resourceIndep_bound {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (hr : IsResourceIndep M rVal) (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
    (T : ℕ) :
    expectedOfflineVal M.arrivalMeasure c T ≤
      (T : ℝ) * ∑ i : Fin n, M.p i * rVal i *
        cdfExt (M.sizeLaw i) (ENNReal.ofReal (rVal i) * sharedThreshold M rVal T c) := by
  by_cases hT : T = 0
  · subst hT; rw [expectedOfflineVal_eq_zero_of_isEmpty M hc (Or.inr rfl)]; simp
  · by_cases hm : m = 0
    · subst hm
      have hθ : sharedThreshold M rVal T c = 0 := by
        simpa using sharedThreshold_le_of_le_sharedIntSize M rVal hT c le_rfl (by simp)
      rw [expectedOfflineVal_eq_zero_of_isEmpty M hc (Or.inl rfl), hθ]
      simp [cdfExt_zero _ (M.sizeLaw_pos _)]
    · have hr' := (isResourceIndep_iff M rVal).mp hr
      have hr_nonneg : ∀ i : Fin n, 0 ≤ rVal i := fun i ↦ by
        let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
        rw [← hr'.1 i j₀]; exact M.r_nonneg i j₀
      refine (expectedOfflineVal_le_lpUBVal M c hc T).trans ?_
      rw [lpUBVal_def]; refine csSup_le ⟨_, ⟨_, isLPUBFeasible_zero M hc T, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩; rw [Set.mem_ofPred_eq, isLPUBFeasible_iff] at hx
      let y : Fin n → ℝ → ℝ := fun i u ↦ ∑ j : Fin m, x i j u
      have hy_meas : ∀ i : Fin n, Measurable (y i) := fun i ↦
        Finset.measurable_sum _ fun j _ ↦ hx.1 i j
      have hy_bd : ∀ i : Fin n, ∀ u, 0 ≤ y i u ∧ y i u ≤ 1 := fun i u ↦
        ⟨Finset.sum_nonneg fun j _ ↦ (hx.2.2.1 i u j).1, hx.2.2.2.1 i u⟩
      have hy_int : ∀ i : Fin n, Integrable (y i) (M.sizeLaw i) := fun i ↦
        Integrable.of_bound (hy_meas i).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hy_bd i u).1]; exact (hy_bd i u).2)
      have hobj_eq : lpUBObj M T x =
          (T : ℝ) * ∑ i : Fin n, M.p i * rVal i * ∫ u, y i u ∂(M.sizeLaw i) := by
        rw [lpUBObj_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsum_r : (fun u ↦ ∑ j : Fin m, M.r i j * x i j u) = fun u ↦ rVal i * y i u := by
          ext u; simp_rw [hr'.1 i, ← Finset.mul_sum, y]
        rw [hsum_r, integral_const_mul, mul_assoc]
      let θ := sharedThreshold M rVal T c
      by_cases htop : θ = ⊤
      · rw [hobj_eq]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg T)
        by_cases hri : rVal i = 0
        · simp [hri]
        · have hri_pos : 0 < rVal i := lt_of_le_of_ne (hr_nonneg i) (Ne.symm hri)
          rw [show ENNReal.ofReal (rVal i) * θ = ⊤ by
            rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hri_pos).ne'], cdfExt_top, mul_one]
          exact mul_le_of_le_one_right (mul_nonneg (M.p_nonneg i) (hr_nonneg i))
            ((integral_mono (hy_int i) (integrable_const _) fun u ↦
              (hy_bd i u).2).trans_eq (by simp))
      · have hθ_lt : θ < ⊤ := lt_top_iff_ne_top.mpr htop
        have hinv := sharedIntSize_sharedThreshold_eq M rVal hT hc hθ_lt
        have huy_int : ∀ i, M.p i ≠ 0 →
            Integrable (fun u ↦ u * y i u) (M.sizeLaw i) := fun i hpi ↦ by
          have heq : (fun u ↦ u * y i u) = fun u ↦ ∑ j : Fin m, u * x i j u := by
            ext u; simp [y, Finset.mul_sum]
          rw [heq]; exact integrable_finsetSum _ fun j _ ↦ hx.2.1 i j hpi hT
        have hy_cap : (T : ℝ) * ∑ i : Fin n,
            (if M.p i = 0 then 0 else M.p i * ∫ u, u * y i u ∂(M.sizeLaw i)) ≤ ∑ j, c j := by
          have hswap : ∀ i : Fin n,
              (if M.p i = 0 then 0 else M.p i * ∫ u, u * y i u ∂(M.sizeLaw i)) =
                ∑ j : Fin m, M.p i * M.b i j * ∫ u, u * x i j u ∂(M.sizeLaw i) := fun i ↦ by
            by_cases hpi : M.p i = 0
            · simp [hpi]
            · simp only [hpi, ↓reduceIte]
              have heq : (fun u ↦ u * y i u) = fun u ↦ ∑ j : Fin m, u * x i j u := by
                ext u; simp [y, Finset.mul_sum]
              rw [heq, integral_finsetSum _ fun j _ ↦ hx.2.1 i j hpi hT, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hr'.2 i j, mul_one]
          have hlhs : (T : ℝ) * ∑ i : Fin n,
              (if M.p i = 0 then 0 else M.p i * ∫ u, u * y i u ∂(M.sizeLaw i)) =
              ∑ j : Fin m, (T : ℝ) * ∑ i : Fin n,
                M.p i * M.b i j * ∫ u, u * x i j u ∂(M.sizeLaw i) := by
            simp_rw [hswap, Finset.mul_sum]; rw [Finset.sum_comm]
          rw [hlhs]; exact Finset.sum_le_sum fun j _ ↦ hx.2.2.2.2 j
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ θ.toReal) with hθ0 | hθ_pos
        · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
          have hc_sum0 : ∑ j, c j = 0 :=
            (div_eq_zero_iff.mp (by rw [← hinv, ← hθ0, sharedIntSize_zero])).resolve_right
              hT_pos.ne'
          rw [hobj_eq]
          have hle0 : (T : ℝ) * ∑ i : Fin n, M.p i * rVal i * ∫ u, y i u ∂(M.sizeLaw i) ≤ 0 := by
            refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg T)
              (Finset.sum_nonpos fun i _ ↦ ?_)
            by_cases hpi : M.p i = 0
            · simp [hpi]
            · have hpi_pos : 0 < M.p i := lt_of_le_of_ne (M.p_nonneg i) (Ne.symm hpi)
              have hterm_nn : ∀ i' : Fin n, 0 ≤
                  (if M.p i' = 0 then 0 else M.p i' * ∫ u, u * y i' u ∂(M.sizeLaw i')) :=
                fun i' ↦ by
                  split_ifs
                  · exact le_rfl
                  · exact mul_nonneg (M.p_nonneg i') (integral_nonneg_of_ae (by
                      filter_upwards [M.ae_size_pos i'] with u hu
                      exact mul_nonneg hu.le (hy_bd i' u).1))
              have hsingle := Finset.single_le_sum (fun i' _ ↦ hterm_nn i') (Finset.mem_univ i)
              simp only [hpi, ↓reduceIte] at hsingle
              have hint_le0 : ∫ u, u * y i u ∂(M.sizeLaw i) ≤ 0 :=
                nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right
                  (by linarith [(mul_le_mul_of_nonneg_left hsingle hT_pos.le).trans hy_cap])
                  hT_pos) hpi_pos
              have hae_nn : 0 ≤ᵐ[M.sizeLaw i] fun u ↦ u * y i u := by
                filter_upwards [M.ae_size_pos i] with u hu; exact mul_nonneg hu.le (hy_bd i u).1
              have hae0 : (fun u ↦ u * y i u) =ᵐ[M.sizeLaw i] 0 :=
                (integral_eq_zero_iff_of_nonneg_ae hae_nn (huy_int i hpi)).mp
                  (le_antisymm hint_le0 (integral_nonneg_of_ae hae_nn))
              have hy0 : y i =ᵐ[M.sizeLaw i] 0 := by
                filter_upwards [M.ae_size_pos i, hae0] with u hu hmul
                exact (mul_eq_zero.mp hmul).resolve_left hu.ne'
              rw [integral_congr_ae hy0]; simp
          exact hle0.trans (mul_nonneg (Nat.cast_nonneg T) (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (mul_nonneg (M.p_nonneg i) (hr_nonneg i)) (cdfExt_nonneg _ _)))
        · let μStar : ℝ := θ.toReal⁻¹
          have hμStar_pos : 0 < μStar := inv_pos.mpr hθ_pos
          have hleft : (T : ℝ) * ∑ i : Fin n, M.p i * rVal i * ∫ u, y i u ∂(M.sizeLaw i) -
              μStar * ((T : ℝ) * ∑ i : Fin n,
                (if M.p i = 0 then 0 else M.p i * ∫ u, u * y i u ∂(M.sizeLaw i))) =
              (T : ℝ) * ∑ i : Fin n, M.p i * (if M.p i = 0 then 0 else
                rVal i * ∫ u, y i u ∂(M.sizeLaw i) - μStar * ∫ u, u * y i u ∂(M.sizeLaw i)) := by
            rw [mul_left_comm μStar (T : ℝ), ← mul_sub,
              Finset.mul_sum (s := Finset.univ) (a := μStar), ← Finset.sum_sub_distrib]
            refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
            by_cases hpi : M.p i = 0 <;> [simp [hpi]; (simp only [hpi, ↓reduceIte]; ring)]
          have hright : (T : ℝ) * ∑ i : Fin n, M.p i * rVal i *
                cdfExt (M.sizeLaw i) (ENNReal.ofReal (rVal i) * θ) -
              μStar * ((T : ℝ) * sharedIntSize M rVal θ.toReal) =
              (T : ℝ) * ∑ i : Fin n, M.p i * (if M.p i = 0 then 0 else
                rVal i * cdfExt (M.sizeLaw i) (ENNReal.ofReal (rVal i) * θ) -
                  μStar * intSize (M.sizeLaw i) (rVal i * θ.toReal)) := by
            rw [sharedIntSize_def, mul_left_comm μStar (T : ℝ), ← mul_sub,
              Finset.mul_sum (s := Finset.univ) (a := μStar), ← Finset.sum_sub_distrib]
            refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
            by_cases hpi : M.p i = 0 <;> [simp [hpi]; (simp only [hpi, ↓reduceIte]; ring)]
          have hsum_ineq :
              (T : ℝ) * ∑ i : Fin n, M.p i * rVal i * ∫ u, y i u ∂(M.sizeLaw i) -
                μStar * ((T : ℝ) * ∑ i : Fin n,
                  (if M.p i = 0 then 0 else M.p i * ∫ u, u * y i u ∂(M.sizeLaw i))) ≤
                (T : ℝ) * ∑ i : Fin n, M.p i * rVal i *
                  cdfExt (M.sizeLaw i) (ENNReal.ofReal (rVal i) * θ) -
                μStar * ((T : ℝ) * sharedIntSize M rVal θ.toReal) := by
            rw [hleft, hright]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left ?_ (M.p_nonneg i)) (Nat.cast_nonneg T)
            by_cases hpi : M.p i = 0
            · simp [hpi]
            · simp only [hpi, ↓reduceIte]
              exact resourceIndep_lagrangian_term M i (hr_nonneg i) htop hθ_pos (hy_meas i)
                (hy_bd i) (huy_int i hpi)
          have hT_inv : (T : ℝ) * sharedIntSize M rVal θ.toReal = ∑ j, c j := by
            have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
            rw [hinv, mul_div_cancel₀ _ hT_pos.ne']
          rw [hT_inv] at hsum_ineq; rw [hobj_eq]; nlinarith [hy_cap, hμStar_pos]

end Papers.arxiv_2012_07933

end
