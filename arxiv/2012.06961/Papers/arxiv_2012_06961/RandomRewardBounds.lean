module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang,
   "Online Stochastic Optimization with Wasserstein Based Non-stationarity", arXiv:2012.06961,
   https://arxiv.org/abs/2012.06961. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06961.RandomRewardBase

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Reward and Consumption Price and Sample-Path Bounds (Section 6.4)

Proves the deterministic step-sum dual price bound, the almost-sure dual price bound
`randIgd_price_bound_ae`, and the sample-path virtual-vs-actual reward, telescoping, and
cumulative consumption bounds for random-outcome `IGD(γ)`.

## Main declarations

* `randIgdPrice_le_step_sum`
* `randIgd_price_bound_ae`
* `randIgd_virtual_sub_actual_reward_le`
* `randIgd_telescoping_sum_le`
* `randIgd_cum_consumption_sub_cap_le`

## Source correspondence

Supports Section 6.4 and Appendix  of
`arXiv:2012.06961`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2012_06961

section RandIGDBounds

variable {k m T : ℕ} {Θ Ξ : Type*}
  [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Ξ]
  {ν : Measure Ξ} {X : Set (Fin k → ℝ)}
  {fRand : (Fin k → ℝ) → Θ → Ξ → ℝ}
  {gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ} {q : ℝ}

omit [BorelSpace Θ] in
/-- Deterministic step-sum upper bound on `randIgdPrice` used for Bochner integrability. -/
theorem randIgdPrice_le_step_sum (h : RandomRewardAssumption ν X fRand gRand q)
    (c : Fin m → ℝ) (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (n : ℕ) (H : Fin T → Θ × Ξ) (i : Fin m) :
    randIgdPrice gRand c γ xSel n H i ≤
      ∑ t : Fin T, (1 / Real.sqrt (T : ℝ)) * (1 + |γ t i|) := by
  have hle : ∀ n ≤ T, randIgdPrice gRand c γ xSel n H i ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < n),
        (1 / Real.sqrt (T : ℝ)) * (1 + |γ t i|) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_lt : n < T := Nat.lt_of_succ_le hn
      rw [randIgdPrice_succ_lt hn_lt]
      have hfilt : Finset.univ.filter (fun t : Fin T ↦ t.1 < n + 1) =
          insert ⟨n, hn_lt⟩ (Finset.univ.filter (fun t : Fin T ↦ t.1 < n)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨n, hn_lt⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T ↦ t.1 < n) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem]
      have hterm_nn : ∀ t : Fin T, 0 ≤ (1 / Real.sqrt (T : ℝ)) * (1 + |γ t i|) := fun t ↦ by
        positivity
      refine max_le ?_ (add_nonneg (hterm_nn _) (Finset.sum_nonneg fun t _ ↦ hterm_nn t))
      have hdiff : gRand (randIgdVirtualAction gRand c γ xSel H ⟨n, hn_lt⟩)
          (H ⟨n, hn_lt⟩).1 (H ⟨n, hn_lt⟩).2 i - γ ⟨n, hn_lt⟩ i ≤ 1 + |γ ⟨n, hn_lt⟩ i| := by
        have hg1 := h.gRand_le_one _
          (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H ⟨n, hn_lt⟩)
          (H ⟨n, hn_lt⟩).1 (H ⟨n, hn_lt⟩).2 i
        linarith [neg_le_abs (γ ⟨n, hn_lt⟩ i)]
      have hstep := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt T)
      linarith [ih hn_lt.le]
  have hclamp : ∀ r : ℕ,
      randIgdPrice gRand c γ xSel (T + r) H i = randIgdPrice gRand c γ xSel T H i := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [← Nat.add_assoc, randIgdPrice_succ_ge (by omega), ih]
  by_cases hn : n ≤ T
  · exact (hle n hn).trans (Finset.sum_le_univ_sum_of_nonneg fun t ↦ by positivity)
  · have hEq : n = T + (n - T) := by omega
    rw [hEq, hclamp]
    have hT_le := hle T le_rfl
    have hall : Finset.univ.filter (fun t : Fin T ↦ t.1 < T) = Finset.univ := by ext t; simp
    rwa [hall] at hT_le

omit [BorelSpace Θ] in
private lemma randIgd_expectedG_eq_zero_of_gt
    (h : RandomRewardAssumption ν X fRand gRand q)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ,
      expectedF ν fRand (xSel p θ) θ -
        ∑ j : Fin m, p j * expectedG ν gRand (xSel p θ) θ j =
        dualH X (expectedF ν fRand) (expectedG ν gRand) p θ)
    {p : Fin m → ℝ} (hp_nn : ∀ j, 0 ≤ p j) {i : Fin m} (hpi : q < p i) (θ : Θ) :
    expectedG ν gRand (xSel p θ) θ i = 0 := by
  by_contra hne
  have hx_mem : xSel p θ ∈ X := hxSel_mem p θ
  have hpos : 0 < expectedG ν gRand (xSel p θ) θ i :=
    lt_of_le_of_ne (h.assumptionOne_hat.g_nonneg _ hx_mem θ i) (Ne.symm hne)
  have hf_le : expectedF ν fRand (xSel p θ) θ ≤ q * expectedG ν gRand (xSel p θ) θ i :=
    h.assumptionOne_hat.f_le_q_mul_g _ hx_mem θ i hpos
  have hsingle : p i * expectedG ν gRand (xSel p θ) θ i ≤
      ∑ j : Fin m, p j * expectedG ν gRand (xSel p θ) θ j :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hp_nn j) (h.assumptionOne_hat.g_nonneg _ hx_mem θ j))
      (Finset.mem_univ i)
  have hopt := hxSel_opt p θ
  have hnn : 0 ≤ dualH X (expectedF ν fRand) (expectedG ν gRand) p θ :=
    dualH_nonneg h.assumptionOne_hat h.zeroActionNonneg_hat p θ
  nlinarith

omit [BorelSpace Θ] in
private lemma randIgd_bad_step_ae [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (γ : Fin T → Fin m → ℝ)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ,
      expectedF ν fRand (xSel p θ) θ -
        ∑ j : Fin m, p j * expectedG ν gRand (xSel p θ) θ j =
        dualH X (expectedF ν fRand) (expectedG ν gRand) p θ)
    (t : Fin T) (i : Fin m) :
    ∀ᵐ H ∂(Measure.pi fun s ↦ (P s).prod ν),
      q < randIgdPrice gRand c γ xSel t.1 H i →
        gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i = 0 := by
  classical
  let μ : Measure (Fin T → Θ × Ξ) := Measure.pi fun s ↦ (P s).prod ν
  let p_t : (Fin T → Θ × Ξ) → Fin m → ℝ := randIgdPrice gRand c γ xSel t.1
  let φ : (Fin T → Θ × Ξ) → ℝ := fun H ↦
    if q < p_t H i then
      gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i
    else 0
  have hp_meas : Measurable p_t := measurable_randIgdPrice h c γ hxSel_meas t.1
  have hxT_meas : Measurable (fun H ↦ randIgdVirtualAction gRand c γ xSel H t) :=
    measurable_randIgdVirtualAction h c γ hxSel_meas t
  have hθ_meas : Measurable (fun H : Fin T → Θ × Ξ ↦ (H t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  have hξ_meas : Measurable (fun H : Fin T → Θ × Ξ ↦ (H t).2) :=
    measurable_snd.comp (measurable_pi_apply t)
  have hg_meas : Measurable (fun H ↦
      gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) :=
    (h.meas_gRand i).comp ((hxT_meas.prodMk hθ_meas).prodMk hξ_meas)
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_lt measurable_const ((measurable_pi_apply i).comp hp_meas))
      hg_meas measurable_const
  have hφ_nn : ∀ H, 0 ≤ φ H := fun H ↦ by
    dsimp only [φ]
    split_ifs
    · exact h.gRand_nonneg _
        (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H t) _ _ i
    · exact le_rfl
  have hφ_le1 : ∀ H, |φ H| ≤ 1 := fun H ↦ by
    rw [abs_of_nonneg (hφ_nn H)]
    dsimp only [φ]
    split_ifs
    · exact h.gRand_le_one _
        (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H t) _ _ i
    · norm_num
  have hφ_int : Integrable φ μ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun H ↦ by simpa [Real.norm_eq_abs] using hφ_le1 H)
  let u : (Fin T → Θ × Ξ) × (Θ × Ξ) → Fin T → Θ × Ξ := fun z ↦ Function.update z.1 t z.2
  have hu_meas : Measurable u :=
    Measurable.of_eval fun s ↦ by
      by_cases hst : s = t
      · subst hst; simpa [u] using measurable_snd
      · simp only [u, Function.update_of_ne hst]
        exact (measurable_pi_apply s).comp measurable_fst
  let ψ : (Fin T → Θ × Ξ) × (Θ × Ξ) → ℝ := fun z ↦
    if q < p_t z.1 i then gRand (xSel (p_t z.1) z.2.1) z.2.1 z.2.2 i else 0
  have hψ_meas : Measurable ψ := by
    have hp1 : Measurable (fun z : (Fin T → Θ × Ξ) × (Θ × Ξ) ↦ p_t z.1) :=
      hp_meas.comp measurable_fst
    have hθ2 : Measurable (fun z : (Fin T → Θ × Ξ) × (Θ × Ξ) ↦ z.2.1) :=
      measurable_fst.comp measurable_snd
    have hξ2 : Measurable (fun z : (Fin T → Θ × Ξ) × (Θ × Ξ) ↦ z.2.2) :=
      measurable_snd.comp measurable_snd
    have hx2 : Measurable (fun z : (Fin T → Θ × Ξ) × (Θ × Ξ) ↦ xSel (p_t z.1) z.2.1) :=
      hxSel_meas.comp (hp1.prodMk hθ2)
    exact Measurable.ite
      (measurableSet_lt measurable_const ((measurable_pi_apply i).comp hp1))
      ((h.meas_gRand i).comp ((hx2.prodMk hθ2).prodMk hξ2))
      measurable_const
  have hψ_int : Integrable ψ (μ.prod ((P t).prod ν)) :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [ψ]
      split_ifs
      · rw [abs_of_nonneg (h.gRand_nonneg _ (hxSel_mem _ _) _ _ i)]
        exact h.gRand_le_one _ (hxSel_mem _ _) _ _ i
      · simp)
  have hint_zero : ∫ H, φ H ∂μ = 0 := by
    calc ∫ H, φ H ∂μ
        = ∫ H, φ H ∂((μ.prod ((P t).prod ν)).map u) := by
          rw [measure_pi_map_update (fun s ↦ (P s).prod ν) t]
      _ = ∫ z, φ (u z) ∂(μ.prod ((P t).prod ν)) :=
          integral_map hu_meas.aemeasurable hφ_meas.aestronglyMeasurable
      _ = ∫ z, ψ z ∂(μ.prod ((P t).prod ν)) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          simp only [φ, ψ, u, p_t, randIgdVirtualAction_def, randIgdPrice_update_self,
            Function.update_self]
      _ = ∫ H', (∫ w, ψ (H', w) ∂((P t).prod ν)) ∂μ := integral_prod _ hψ_int
      _ = ∫ H', (0 : ℝ) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun H' ↦ ?_)
          have hinner_int : Integrable (fun w : Θ × Ξ ↦ ψ (H', w)) ((P t).prod ν) := by
            have hm : Measurable (fun w : Θ × Ξ ↦ ψ (H', w)) :=
              hψ_meas.comp (measurable_const.prodMk measurable_id)
            exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun w ↦ by
              rw [Real.norm_eq_abs]
              dsimp only [ψ]
              split_ifs
              · rw [abs_of_nonneg (h.gRand_nonneg _ (hxSel_mem _ _) _ _ i)]
                exact h.gRand_le_one _ (hxSel_mem _ _) _ _ i
              · simp)
          dsimp only
          rw [integral_prod _ hinner_int]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun θ ↦ ?_)
          dsimp only [ψ]
          split_ifs with hgt
          · rw [← expectedG_apply]
            exact randIgd_expectedG_eq_zero_of_gt h hxSel_mem hxSel_opt
              (randIgdPrice_nonneg t.1 H') hgt θ
          · simp
      _ = 0 := by simp
  have hae0 : φ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hφ_nn hφ_int).mp hint_zero
  filter_upwards [hae0] with H hH hgt
  simpa [φ, p_t, hgt] using hH

omit [BorelSpace Θ] in
private lemma randIgd_price_bound_of_good
    (h : RandomRewardAssumption ν X fRand gRand q) {c : Fin m → ℝ}
    {γ : Fin T → Fin m → ℝ} (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hT : 1 ≤ T)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    {H : Fin T → Θ × Ξ}
    (hgood : ∀ (t : Fin T) (i : Fin m),
      q < randIgdPrice gRand c γ xSel t.1 H i →
        gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i = 0)
    (n : ℕ) (i : Fin m) :
    randIgdPrice gRand c γ xSel n H i ≤ q + 1 := by
  have hstep_le_one : 1 / Real.sqrt (T : ℝ) ≤ 1 := by
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
    exact (div_le_one (lt_of_lt_of_le zero_lt_one hsqrt_ge)).mpr hsqrt_ge
  induction n generalizing i with
  | zero => simp; linarith [h.assumptionOne_hat.q_pos]
  | succ n ih =>
    by_cases hn : n < T
    · rw [randIgdPrice_succ_lt hn]
      refine max_le ?_ (by linarith [h.assumptionOne_hat.q_pos])
      let t : Fin T := ⟨n, hn⟩
      by_cases hpq : randIgdPrice gRand c γ xSel n H i ≤ q
      · have hdiff : gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i -
            γ t i ≤ 1 := by
          linarith [h.gRand_le_one _
            (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H t)
            (H t).1 (H t).2 i, hγ_nonneg t i]
        have hmul : (1 / Real.sqrt (T : ℝ)) *
            (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ≤ 1 := by
          calc (1 / Real.sqrt (T : ℝ)) *
                (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i)
              ≤ (1 / Real.sqrt (T : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left hdiff (by positivity)
            _ = 1 / Real.sqrt (T : ℝ) := mul_one _
            _ ≤ 1 := hstep_le_one
        linarith
      · push Not at hpq
        have hg0 := hgood t i hpq
        have hstep_np : (1 / Real.sqrt (T : ℝ)) *
            (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ≤ 0 := by
          rw [hg0, zero_sub]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (hγ_nonneg t i))
        linarith [ih i]
    · rw [randIgdPrice_succ_ge hn]
      exact ih i

omit [BorelSpace Θ] in
/-- **Almost-sure dual price bound for random-outcome `IGD(γ)`**: for every `n : ℕ`,
`∀ᵐ H ∂(Measure.pi fun t ↦ (P t).prod ν), ∀ i, randIgdPrice gRand c γ xSel n H i ≤ q + 1`. -/
theorem randIgd_price_bound_ae [IsProbabilityMeasure ν]
    (h : RandomRewardAssumption ν X fRand gRand q) (c : Fin m → ℝ)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    {γ : Fin T → Fin m → ℝ} (hγ_nonneg : ∀ t i, 0 ≤ γ t i) (hT : 1 ≤ T)
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_meas : Measurable (Function.uncurry xSel))
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (hxSel_opt : ∀ p θ,
      expectedF ν fRand (xSel p θ) θ -
        ∑ j : Fin m, p j * expectedG ν gRand (xSel p θ) θ j =
        dualH X (expectedF ν fRand) (expectedG ν gRand) p θ)
    (n : ℕ) :
    ∀ᵐ H ∂(Measure.pi fun t ↦ (P t).prod ν),
      ∀ i : Fin m, randIgdPrice gRand c γ xSel n H i ≤ q + 1 := by
  have hgood_ae : ∀ᵐ H ∂(Measure.pi fun t ↦ (P t).prod ν),
      ∀ (t : Fin T) (i : Fin m),
        q < randIgdPrice gRand c γ xSel t.1 H i →
          gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i = 0 :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun i ↦
      randIgd_bad_step_ae h c P γ hxSel_meas hxSel_mem hxSel_opt t i
  filter_upwards [hgood_ae] with H hgood i
  exact randIgd_price_bound_of_good h hγ_nonneg hT hxSel_mem hgood n i

private lemma sum_indicator_prefix_gt_le_rand {T : ℕ} (a : Fin T → ℝ)
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1) (C : ℝ) :
    ∑ t : Fin T, (if C < ∑ s ∈ Finset.univ.filter (· ≤ t), a s then a t else 0) ≤
      max ((∑ t : Fin T, a t) - (C - 1)) 0 := by
  classical
  let A : Finset (Fin T) :=
    Finset.univ.filter (fun t : Fin T ↦ C < ∑ s ∈ Finset.univ.filter (· ≤ t), a s)
  rw [show (∑ t : Fin T, if C < ∑ s ∈ Finset.univ.filter (· ≤ t), a s then a t else 0) =
      ∑ t ∈ A, a t from (Finset.sum_filter _ _).symm]
  by_cases hA : A.Nonempty
  · let t₀ : Fin T := A.min' hA
    have hA_sub : A ⊆ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ t) := fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, Finset.min'_le A t ht⟩
    have hsum_le : ∑ t ∈ A, a t ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ t), a t :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun t _ _ ↦ ha0 t
    have hpart : (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t₀ ≤ t), a t) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t < t₀), a t) = ∑ t : Fin T, a t := by
      have hnot : Finset.univ.filter (fun t : Fin T ↦ ¬ t₀ ≤ t) =
          Finset.univ.filter (fun t : Fin T ↦ t < t₀) := by ext t; simp [not_le]
      rw [← hnot]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t₀ ≤ t) a
    have hpref : ∑ s ∈ Finset.univ.filter (· ≤ t₀), a s =
        a t₀ + ∑ s ∈ Finset.univ.filter (· < t₀), a s := by
      have hset : Finset.univ.filter (fun s : Fin T ↦ s ≤ t₀) =
          insert t₀ (Finset.univ.filter (fun s : Fin T ↦ s < t₀)) := by
        ext s; simp [le_iff_eq_or_lt]
      have hnotmem : t₀ ∉ Finset.univ.filter (fun s : Fin T ↦ s < t₀) := by simp
      rw [hset, Finset.sum_insert hnotmem]
    have hgt : C < ∑ s ∈ Finset.univ.filter (· ≤ t₀), a s :=
      (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
    exact (show ∑ t ∈ A, a t ≤ (∑ t : Fin T, a t) - (C - 1) by linarith [ha1 t₀]).trans
      (le_max_left _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
    exact le_max_right _ _

omit [BorelSpace Θ] in
/-- Pointwise virtual-vs-actual reward bound under random outcomes. -/
theorem randIgd_virtual_sub_actual_reward_le (h : RandomRewardAssumption ν X fRand gRand q)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) {γ : Fin T → Fin m → ℝ}
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) (H : Fin T → Θ × Ξ) :
    ∑ t : Fin T,
        (fRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 -
          fRand (randIgdAction gRand c γ xSel H t) (H t).1 (H t).2) ≤
      q * ∑ i : Fin m,
        max ((∑ t : Fin T,
          gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) - (c i - 1)) 0 := by
  classical
  let xV : Fin T → Fin k → ℝ := randIgdVirtualAction gRand c γ xSel H
  let xA : Fin T → Fin k → ℝ := randIgdAction gRand c γ xSel H
  have hxV_mem : ∀ t : Fin T, xV t ∈ X := fun t ↦
    randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H t
  have hg_le_virt : ∀ (s : Fin T) (i : Fin m),
      gRand (xA s) (H s).1 (H s).2 i ≤ gRand (xV s) (H s).1 (H s).2 i := fun s i ↦ by
    dsimp only [xA]
    rw [randIgdAction_def]
    split_ifs
    · exact le_rfl
    · rw [h.gRand_zero]; exact h.gRand_nonneg _ (hxV_mem s) _ _ i
  have hper_t : ∀ t : Fin T,
      fRand (xV t) (H t).1 (H t).2 - fRand (xA t) (H t).1 (H t).2 ≤
        q * ∑ i : Fin m,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), gRand (xV s) (H s).1 (H s).2 i
          then gRand (xV t) (H t).1 (H t).2 i else 0 := fun t ↦ by
    dsimp only [xA]
    rw [randIgdAction_def]
    split_ifs with hcap
    · rw [sub_self]
      refine mul_nonneg h.assumptionOne_hat.q_pos.le (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs
      · exact h.gRand_nonneg _ (hxV_mem t) _ _ i
      · exact le_rfl
    · push Not at hcap
      obtain ⟨i₀, hi₀⟩ := hcap
      have hrem_nn : 0 ≤ randIgdRemCap gRand c γ xSel t.1 H i₀ :=
        randIgdRemCap_nonneg hc h.gRand_zero t.1 H i₀
      have hg_pos : 0 < gRand (xV t) (H t).1 (H t).2 i₀ := lt_of_le_of_lt hrem_nn hi₀
      have hf_le := h.fRand_le_q_mul_gRand _ (hxV_mem t) (H t).1 (H t).2 i₀ hg_pos
      have hf0_nn := h.fRand_zero_nonneg (H t).1 (H t).2
      have hrem_eq := randIgdRemCap_eq_sub_sum (gRand := gRand) (c := c) (γ := γ) (xSel := xSel)
        t.2.le H i₀
      have hsum_le : ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1),
            gRand (xA s) (H s).1 (H s).2 i₀ ≤
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s < t),
            gRand (xV s) (H s).1 (H s).2 i₀ := by
        have hfeq : Finset.univ.filter (fun s : Fin T ↦ s.1 < t.1) =
            Finset.univ.filter (fun s : Fin T ↦ s < t) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        rw [hfeq]
        exact Finset.sum_le_sum fun s _ ↦ hg_le_virt s i₀
      have hpref : ∑ s ∈ Finset.univ.filter (· ≤ t), gRand (xV s) (H s).1 (H s).2 i₀ =
          gRand (xV t) (H t).1 (H t).2 i₀ +
            ∑ s ∈ Finset.univ.filter (· < t), gRand (xV s) (H s).1 (H s).2 i₀ := by
        have hset : Finset.univ.filter (fun s : Fin T ↦ s ≤ t) =
            insert t (Finset.univ.filter (fun s : Fin T ↦ s < t)) := by
          ext s; simp [le_iff_eq_or_lt]
        have hnotmem : t ∉ Finset.univ.filter (fun s : Fin T ↦ s < t) := by simp
        rw [hset, Finset.sum_insert hnotmem]
      have hci₀ : c i₀ < ∑ s ∈ Finset.univ.filter (· ≤ t), gRand (xV s) (H s).1 (H s).2 i₀ := by
        linarith
      have hsingle : gRand (xV t) (H t).1 (H t).2 i₀ ≤ ∑ i : Fin m,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), gRand (xV s) (H s).1 (H s).2 i
          then gRand (xV t) (H t).1 (H t).2 i else 0 := by
        have h1 := Finset.single_le_sum (f := fun i : Fin m ↦
            if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), gRand (xV s) (H s).1 (H s).2 i
            then gRand (xV t) (H t).1 (H t).2 i else 0)
          (fun i _ ↦ by
            split_ifs
            · exact h.gRand_nonneg _ (hxV_mem t) _ _ i
            · exact le_rfl)
          (Finset.mem_univ i₀)
        simpa [hci₀] using h1
      have hqmul := mul_le_mul_of_nonneg_left hsingle h.assumptionOne_hat.q_pos.le
      linarith
  calc ∑ t : Fin T, (fRand (xV t) (H t).1 (H t).2 - fRand (xA t) (H t).1 (H t).2)
      ≤ ∑ t : Fin T, q * ∑ i : Fin m,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), gRand (xV s) (H s).1 (H s).2 i
          then gRand (xV t) (H t).1 (H t).2 i else 0 := Finset.sum_le_sum fun t _ ↦ hper_t t
    _ = q * ∑ i : Fin m, ∑ t : Fin T,
          if c i < ∑ s ∈ Finset.univ.filter (· ≤ t), gRand (xV s) (H s).1 (H s).2 i
          then gRand (xV t) (H t).1 (H t).2 i else 0 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ q * ∑ i : Fin m,
          max ((∑ t : Fin T, gRand (xV t) (H t).1 (H t).2 i) - (c i - 1)) 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          sum_indicator_prefix_gt_le_rand (fun t ↦ gRand (xV t) (H t).1 (H t).2 i)
            (fun t ↦ h.gRand_nonneg _ (hxV_mem t) _ _ i)
            (fun t ↦ h.gRand_le_one _ (hxV_mem t) _ _ i) (c i)) h.assumptionOne_hat.q_pos.le

omit [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Ξ] in
private lemma randIgd_telescoping_coord_le (hT : 1 ≤ T) (c : Fin m → ℝ)
    (γ : Fin T → Fin m → ℝ) (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ)
    (H : Fin T → Θ × Ξ) (i : Fin m) :
    ∑ t : Fin T,
        randIgdPrice gRand c γ xSel t.1 H i *
          (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) ≤
      (1 / (2 * Real.sqrt (T : ℝ))) *
        ∑ t : Fin T,
          (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ^ 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsq_sqrt : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
  have hper_t : ∀ t : Fin T,
      randIgdPrice gRand c γ xSel t.1 H i *
          (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) ≤
        (Real.sqrt (T : ℝ) / 2) *
          (randIgdPrice gRand c γ xSel t.1 H i ^ 2 -
            randIgdPrice gRand c γ xSel (t.1 + 1) H i ^ 2) +
        (1 / (2 * Real.sqrt (T : ℝ))) *
          (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ^ 2 :=
    fun t ↦ by
      set p := randIgdPrice gRand c γ xSel t.1 H i
      set d := gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i
      set a := p + (1 / Real.sqrt (T : ℝ)) * d
      have hnext : randIgdPrice gRand c γ xSel (t.1 + 1) H i = max a 0 :=
        randIgdPrice_succ_fin t H i
      have hmax_sq : (max a 0) ^ 2 ≤ a ^ 2 := by
        rcases le_total 0 a with ha | ha
        · rw [max_eq_left ha]
        · rw [max_eq_right ha]; simpa using sq_nonneg a
      rw [hnext]
      have hkey : p * (-d) = (Real.sqrt (T : ℝ) / 2) * (p ^ 2 - a ^ 2) +
          (1 / (2 * Real.sqrt (T : ℝ))) * d ^ 2 := by
        dsimp only [a]; field_simp [hsqrt_pos.ne']; nlinarith [hsq_sqrt]
      have hmul := mul_le_mul_of_nonneg_left
        (show p ^ 2 - a ^ 2 ≤ p ^ 2 - (max a 0) ^ 2 by linarith)
        (by positivity : (0 : ℝ) ≤ Real.sqrt (T : ℝ) / 2)
      have hneg : γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i =
          -d := by ring
      rw [hneg]; linarith
  have htel : ∑ t : Fin T,
      (randIgdPrice gRand c γ xSel t.1 H i ^ 2 -
        randIgdPrice gRand c γ xSel (t.1 + 1) H i ^ 2) =
      -(randIgdPrice gRand c γ xSel T H i ^ 2) := by
    rw [Fin.sum_univ_eq_sum_range (n := T)
        (fun n ↦ randIgdPrice gRand c γ xSel n H i ^ 2 -
          randIgdPrice gRand c γ xSel (n + 1) H i ^ 2),
      Finset.sum_range_sub' (fun n ↦ randIgdPrice gRand c γ xSel n H i ^ 2) T]
    simp
  calc ∑ t : Fin T,
        randIgdPrice gRand c γ xSel t.1 H i *
          (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i)
      ≤ ∑ t : Fin T,
          ((Real.sqrt (T : ℝ) / 2) *
              (randIgdPrice gRand c γ xSel t.1 H i ^ 2 -
                randIgdPrice gRand c γ xSel (t.1 + 1) H i ^ 2) +
            (1 / (2 * Real.sqrt (T : ℝ))) *
              (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ hper_t t
    _ = (Real.sqrt (T : ℝ) / 2) * (-(randIgdPrice gRand c γ xSel T H i ^ 2)) +
          (1 / (2 * Real.sqrt (T : ℝ))) *
            ∑ t : Fin T,
              (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel]
    _ ≤ (1 / (2 * Real.sqrt (T : ℝ))) *
          ∑ t : Fin T,
            (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ^ 2 := by
        have hnp : (Real.sqrt (T : ℝ) / 2) * (-(randIgdPrice gRand c γ xSel T H i ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (sq_nonneg _))
        linarith

omit [BorelSpace Θ] in
private lemma randIgdPrice_eq_zero_of_one_le_gamma
    (h : RandomRewardAssumption ν X fRand gRand q) (c : Fin m → ℝ)
    {γ : Fin T → Fin m → ℝ} {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ}
    (hxSel_mem : ∀ p θ, xSel p θ ∈ X) {i : Fin m} (hγ1 : ∀ t : Fin T, 1 ≤ γ t i)
    (n : ℕ) (H : Fin T → Θ × Ξ) :
    randIgdPrice gRand c γ xSel n H i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < T
    · rw [randIgdPrice_succ_lt hn, ih, zero_add]
      have hg1 := h.gRand_le_one _
        (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H ⟨n, hn⟩)
        (H ⟨n, hn⟩).1 (H ⟨n, hn⟩).2 i
      exact max_eq_right
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hγ1 ⟨n, hn⟩]))
    · rw [randIgdPrice_succ_ge hn, ih]

omit [BorelSpace Θ] in
/-- Pointwise telescoping dual-norm bound for random-outcome `IGD(γ)`. -/
theorem randIgd_telescoping_sum_le (h : RandomRewardAssumption ν X fRand gRand q)
    (c : Fin m → ℝ) (hT : 1 ≤ T) {γ : Fin T → Fin m → ℝ}
    (hγ_bound : ∀ i : Fin m, (∀ t : Fin T, 0 ≤ γ t i ∧ γ t i ≤ 1) ∨ (∀ t : Fin T, 1 ≤ γ t i))
    {xSel : (Fin m → ℝ) → Θ → Fin k → ℝ} (hxSel_mem : ∀ p θ, xSel p θ ∈ X)
    (H : Fin T → Θ × Ξ) :
    ∑ t : Fin T, ∑ i : Fin m,
        randIgdPrice gRand c γ xSel t.1 H i *
          (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) ≤
      (m : ℝ) * Real.sqrt (T : ℝ) / 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  rw [Finset.sum_comm]
  calc ∑ i : Fin m, ∑ t : Fin T,
          randIgdPrice gRand c γ xSel t.1 H i *
            (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i)
      ≤ ∑ _i : Fin m, (Real.sqrt (T : ℝ) / 2) := Finset.sum_le_sum fun i _ ↦ by
        rcases hγ_bound i with h01 | hge1
        · refine (randIgd_telescoping_coord_le hT c γ xSel H i).trans ?_
          have hsq : ∑ t : Fin T,
              (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ^ 2 ≤
                (T : ℝ) := by
            calc ∑ t : Fin T,
                  (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ^ 2
                ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
                  have hg0 := h.gRand_nonneg _
                    (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H t)
                    (H t).1 (H t).2 i
                  have hg1 := h.gRand_le_one _
                    (randIgdVirtualAction_mem_X (gRand := gRand) (c := c) (γ := γ) hxSel_mem H t)
                    (H t).1 (H t).2 i
                  have hγ0 := (h01 t).1; have hγ1 := (h01 t).2; nlinarith
              _ = (T : ℝ) := by simp
          calc (1 / (2 * Real.sqrt (T : ℝ))) *
                ∑ t : Fin T,
                  (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ^ 2
              ≤ (1 / (2 * Real.sqrt (T : ℝ))) * (T : ℝ) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = Real.sqrt (T : ℝ) / 2 := by
                have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
                field_simp [hsqrt_pos.ne']; linarith
        · have hzero : ∑ t : Fin T,
              randIgdPrice gRand c γ xSel t.1 H i *
                (γ t i - gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by
              rw [randIgdPrice_eq_zero_of_one_le_gamma h c hxSel_mem hge1 t.1 H, zero_mul]
          rw [hzero]; positivity
    _ = (m : ℝ) * Real.sqrt (T : ℝ) / 2 := by simp [mul_div_assoc]

omit [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Ξ] in
/-- Pointwise cumulative realized consumption excess bound for random-outcome `IGD(γ)`. -/
theorem randIgd_cum_consumption_sub_cap_le (hT : 1 ≤ T)
    (gRand : (Fin k → ℝ) → Θ → Ξ → Fin m → ℝ) {c : Fin m → ℝ}
    {γ : Fin T → Fin m → ℝ} (hγ_cap : ∀ i, ∑ t : Fin T, γ t i ≤ c i)
    (xSel : (Fin m → ℝ) → Θ → Fin k → ℝ) (H : Fin T → Θ × Ξ) (i : Fin m) :
    (∑ t : Fin T, gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) - c i ≤
      Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel T H i := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hstep : ∀ t : Fin T,
      gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i ≤
        Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel (t.1 + 1) H i -
          Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel t.1 H i := fun t ↦ by
    have hge : randIgdPrice gRand c γ xSel t.1 H i + (1 / Real.sqrt (T : ℝ)) *
        (gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i - γ t i) ≤
        randIgdPrice gRand c γ xSel (t.1 + 1) H i := by
      rw [randIgdPrice_succ_fin]; exact le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hge hsqrt_pos.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hsqrt_pos.ne', one_mul] at hmul
    linarith
  have htel : ∑ t : Fin T,
      (Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel (t.1 + 1) H i -
        Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel t.1 H i) =
      Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel T H i := by
    rw [Fin.sum_univ_eq_sum_range (n := T)
        (fun n ↦ Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel (n + 1) H i -
          Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel n H i),
      Finset.sum_range_sub (fun n ↦ Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel n H i) T]
    simp
  have hsum : (∑ t : Fin T, gRand (randIgdVirtualAction gRand c γ xSel H t) (H t).1 (H t).2 i) -
      ∑ t : Fin T, γ t i ≤ Real.sqrt (T : ℝ) * randIgdPrice gRand c γ xSel T H i := by
    rw [← Finset.sum_sub_distrib, ← htel]
    exact Finset.sum_le_sum fun t _ ↦ hstep t
  exact (sub_le_sub_left (hγ_cap i) _).trans hsum

end RandIGDBounds

end Papers.arxiv_2012_06961
