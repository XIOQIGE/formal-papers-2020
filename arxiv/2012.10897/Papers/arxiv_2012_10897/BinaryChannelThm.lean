module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Achieving positive
   rates with predetermined dictionaries", arXiv:2012.10897 (v1),
   https://arxiv.org/abs/2012.10897v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10897.BinaryChannelDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Positive Rate Achievability on Non-Stationary Binary Channels

This module proves the two-sided multiplicative Chernoff concentration bound for sums of
independent `[0, 1]`-valued random variables, applies it to substitution and erasure counts,
establishes positive-rate achievability on arbitrary predetermined dictionaries for non-stationary
binary channels with substitutions and erasures, and constructs a concrete infinite-product
non-vacuity witness.

All results are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2012_10897.chernoff_abs_sub_ge_le`: two-sided multiplicative Chernoff bound for
  mutually independent `[0, 1]`-valued random variables.
* `Papers.arxiv_2012_10897.integral_substIndicator_eq`,
  `Papers.arxiv_2012_10897.integral_erasureIndicator_eq`: coordinatewise indicator expectations.
* `Papers.arxiv_2012_10897.measureReal_abs_sub_substCount_ge_le`,
  `Papers.arxiv_2012_10897.measureReal_abs_sub_erasureCount_ge_le`: two-sided Chernoff bounds for
  substitution and erasure counts.
* `Papers.arxiv_2012_10897.measureReal_substCount_ge_eventually_lt`,
  `Papers.arxiv_2012_10897.measureReal_erasureCount_ge_eventually_lt`: asymptotic upper-tail
  vanishing for substitution and erasure counts.
* `Papers.arxiv_2012_10897.binary_channel_positive_rate_achievable`: every rate
  `0 < R < α - qaryEntropyBase 2 p` is dictionary-achievable when `D n` has size at least
  `2 ^ (α * n)` and `min (μ_f n) (μ_e n) → ∞`, `p = limsup (2 μ_f + μ_e) / n < 1 / 2`.
* `Papers.arxiv_2012_10897.binary_symmetric_channel_positive_rate_achievable`: Section 2 BSC
  special case (`p_e = 0`, `p_f < 1 / 4`), establishing dictionary-achievability for
  `0 < R < α - H(2 p_f)` without requiring `μ_e → ∞`.
* `Papers.arxiv_2012_10897.exists_nontrivial_binary_channel_witness`: infinite-product channel
  witness jointly satisfying all hypotheses of `binary_channel_positive_rate_achievable`.
-/

public section

namespace Papers.arxiv_2012_10897

open MeasureTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Multiplicative Chernoff concentration for substitution and erasure counts -/

section ChernoffBounds

/-- **Two-sided multiplicative Chernoff bound**: for mutually independent random variables
`X i : Ω → ℝ` taking values in `[0, 1]` and any `δ ∈ [0, 1]`,
`P.real {ω | δ * ∑ i, P[X i] ≤ |∑ i, X i ω - ∑ i, P[X i]|} ≤
  2 * Real.exp (-(δ ^ 2 / 4) * ∑ i, P[X i])`. -/
theorem chernoff_abs_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ * (∑ i, P[X i]) ≤ |∑ i, X i ω - ∑ i, P[X i]|} ≤
      2 * Real.exp (-(δ ^ 2 / 4) * ∑ i, P[X i]) := by
  set m : ℝ := ∑ i : Fin n, P[X i]
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ (h01 i ω).1
  have hX_ae : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) P :=
    fun i _ ↦ (hX i).aemeasurable
  have h01_ae : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ Filter.Eventually.of_forall (h01 i)
  have hup := h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three (s := Finset.univ)
    hX_ae h01_ae hδ0 hδ1
  have hlo := h_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    hX_ae h01_ae hδ0
  have hsub : {ω | δ * m ≤ |∑ i, X i ω - m|} ⊆
      {ω | (1 + δ) * m ≤ ∑ i, X i ω} ∪ {ω | ∑ i, X i ω ≤ (1 - δ) * m} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_or_gt 0 (∑ i, X i ω - m) with hpos | hneg
    · left
      rw [abs_of_nonneg hpos] at hω
      linarith
    · right
      rw [abs_of_neg hneg] at hω
      linarith
  have hmeas : P.real {ω | δ * m ≤ |∑ i, X i ω - m|} ≤
      P.real {ω | (1 + δ) * m ≤ ∑ i, X i ω} +
        P.real {ω | ∑ i, X i ω ≤ (1 - δ) * m} :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hexp_up : Real.exp (-m * δ ^ 2 / 3) ≤ Real.exp (-(δ ^ 2 / 4) * m) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
  have hexp_lo : Real.exp (-m * δ ^ 2 / 2) ≤ Real.exp (-(δ ^ 2 / 4) * m) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
  linarith

private lemma measurable_optionEqIndicator (a : Option (Fin 2)) :
    Measurable (fun z : Option (Fin 2) ↦ if z = a then (1 : ℝ) else 0) :=
  Option.measurable_iff.mpr measurable_from_top

private lemma measurableSet_singleton_option (a : Option (Fin 2)) :
    MeasurableSet ({a} : Set (Option (Fin 2))) := by
  have hpre : ({a} : Set (Option (Fin 2))) =
      (fun z : Option (Fin 2) ↦ if z = a then (1 : ℝ) else 0) ⁻¹' {1} := by
    ext z
    simp
  rw [hpre]
  exact (measurable_optionEqIndicator a) (measurableSet_singleton 1)

private lemma integral_optionEqIndicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → Option (Fin 2)} (hW_meas : ∀ i, Measurable (W i))
    {p : ℕ → ℝ} (a : Option (Fin 2)) (hW : ∀ i, P.real {ω | W i ω = a} = p i) (i : ℕ) :
    P[fun ω ↦ if W i ω = a then (1 : ℝ) else 0] = p i := by
  have hset : MeasurableSet {ω | W i ω = a} :=
    (hW_meas i) (measurableSet_singleton_option a)
  have hfun : (fun ω ↦ if W i ω = a then (1 : ℝ) else 0) =
      {ω | W i ω = a}.indicator (1 : Ω → ℝ) := by
    ext ω
    simp [Set.indicator]
  rw [hfun, integral_indicator_one hset, hW i]

private lemma measureReal_abs_sub_indicator_sum_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → Option (Fin 2)}
    (hW_meas : ∀ i, Measurable (W i)) (hW_indep : ProbabilityTheory.iIndepFun W P)
    {p : ℕ → ℝ} (a : Option (Fin 2)) (hW : ∀ i, P.real {ω | W i ω = a} = p i)
    (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ * (∑ i ∈ Finset.range n, p i) ≤
        |(∑ i : Fin n, if W i.1 ω = a then (1 : ℝ) else 0) - ∑ i ∈ Finset.range n, p i|} ≤
      2 * Real.exp (-(δ ^ 2 / 4) * ∑ i ∈ Finset.range n, p i) := by
  let X : Fin n → Ω → ℝ := fun i ω ↦ if W i.1 ω = a then (1 : ℝ) else 0
  have hX_meas : ∀ i, Measurable (X i) :=
    fun i ↦ (measurable_optionEqIndicator a).comp (hW_meas i.1)
  have hX_indep : ProbabilityTheory.iIndepFun X P :=
    (hW_indep.precomp Fin.val_injective).comp
      (fun _ z ↦ if z = a then (1 : ℝ) else 0) (fun _ ↦ measurable_optionEqIndicator a)
  have h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ω ↦ by
    dsimp [X]
    split_ifs <;> norm_num
  have hsum : (∑ i : Fin n, P[X i]) = ∑ i ∈ Finset.range n, p i := by
    have hint : ∀ i : Fin n, P[X i] = p i.1 :=
      fun i ↦ integral_optionEqIndicator hW_meas a hW i.1
    simp_rw [hint, Fin.sum_univ_eq_sum_range]
  have hcb := chernoff_abs_sub_ge_le hX_indep hX_meas h01 hδ0 hδ1
  rwa [hsum] at hcb

private lemma measureReal_indicator_sum_ge_eventually_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → Option (Fin 2)}
    (hW_meas : ∀ i, Measurable (W i)) (hW_indep : ProbabilityTheory.iIndepFun W P)
    {p : ℕ → ℝ} (a : Option (Fin 2)) (hW : ∀ i, P.real {ω | W i ω = a} = p i)
    (h_tendsto : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, p i) Filter.atTop Filter.atTop)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      P.real {ω | (1 + δ) * (∑ i ∈ Finset.range n, p i) ≤
        ∑ i : Fin n, if W i.1 ω = a then (1 : ℝ) else 0} < η := by
  have hrate : 0 < δ ^ 2 / 4 := by positivity
  have hexp_tend : Filter.Tendsto
      (fun n ↦ 2 * Real.exp (-(δ ^ 2 / 4) * ∑ i ∈ Finset.range n, p i))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun n ↦ -(δ ^ 2 / 4) * ∑ i ∈ Finset.range n, p i)
        Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) h_tendsto
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hmul).const_mul 2
  have hev : ∀ᶠ n in Filter.atTop,
      2 * Real.exp (-(δ ^ 2 / 4) * ∑ i ∈ Finset.range n, p i) < η :=
    hexp_tend.eventually (Iio_mem_nhds hη)
  refine hev.mono fun n hn ↦ ?_
  have hsub : {ω | (1 + δ) * (∑ i ∈ Finset.range n, p i) ≤
        ∑ i : Fin n, if W i.1 ω = a then (1 : ℝ) else 0} ⊆
      {ω | δ * (∑ i ∈ Finset.range n, p i) ≤
        |(∑ i : Fin n, if W i.1 ω = a then (1 : ℝ) else 0) -
          ∑ i ∈ Finset.range n, p i|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (by linarith : δ * (∑ i ∈ Finset.range n, p i) ≤
        (∑ i : Fin n, if W i.1 ω = a then (1 : ℝ) else 0) - ∑ i ∈ Finset.range n, p i).trans
      (le_abs_self _)
  exact (measureReal_mono hsub).trans_lt
    ((measureReal_abs_sub_indicator_sum_ge_le hW_meas hW_indep a hW n hδ0.le hδ1).trans_lt hn)

/-- Expectation of the substitution indicator `1_{W i = some 1}` equals `p_f i`. -/
theorem integral_substIndicator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → Option (Fin 2)} (hW_meas : ∀ i, Measurable (W i))
    {p_f : ℕ → ℝ} (hW_f : ∀ i, P.real {ω | W i ω = some 1} = p_f i) (i : ℕ) :
    P[fun ω ↦ if W i ω = some 1 then (1 : ℝ) else 0] = p_f i :=
  integral_optionEqIndicator hW_meas (some 1) hW_f i

/-- Expectation of the erasure indicator `1_{W i = none}` equals `p_e i`. -/
theorem integral_erasureIndicator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → Option (Fin 2)} (hW_meas : ∀ i, Measurable (W i))
    {p_e : ℕ → ℝ} (hW_e : ∀ i, P.real {ω | W i ω = none} = p_e i) (i : ℕ) :
    P[fun ω ↦ if W i ω = none then (1 : ℝ) else 0] = p_e i :=
  integral_optionEqIndicator hW_meas none hW_e i

/-- Two-sided Chernoff deviation bound for the substitution count `substCount`. -/
theorem measureReal_abs_sub_substCount_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Option (Fin 2)}
    (hW_meas : ∀ i, Measurable (W i)) (hW_indep : ProbabilityTheory.iIndepFun W P)
    {p_f : ℕ → ℝ} (hW_f : ∀ i, P.real {ω | W i ω = some 1} = p_f i)
    (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ * expectedSubst p_f n ≤
        |(substCount (fun i : Fin n ↦ W i.1 ω) : ℝ) - expectedSubst p_f n|} ≤
      2 * Real.exp (-(δ ^ 2 / 4) * expectedSubst p_f n) := by
  have h := measureReal_abs_sub_indicator_sum_ge_le hW_meas hW_indep (some 1) hW_f n hδ0 hδ1
  simpa only [← substCount_cast_eq_sum, ← expectedSubst_def] using h

/-- Two-sided Chernoff deviation bound for the erasure count `erasureCount`. -/
theorem measureReal_abs_sub_erasureCount_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Option (Fin 2)}
    (hW_meas : ∀ i, Measurable (W i)) (hW_indep : ProbabilityTheory.iIndepFun W P)
    {p_e : ℕ → ℝ} (hW_e : ∀ i, P.real {ω | W i ω = none} = p_e i)
    (n : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | δ * expectedErasures p_e n ≤
        |(erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ) - expectedErasures p_e n|} ≤
      2 * Real.exp (-(δ ^ 2 / 4) * expectedErasures p_e n) := by
  have h := measureReal_abs_sub_indicator_sum_ge_le hW_meas hW_indep none hW_e n hδ0 hδ1
  simpa only [← erasureCount_cast_eq_sum, ← expectedErasures_def] using h

/-- Asymptotic upper-tail vanishing for `substCount` when `expectedSubst p_f n → ∞`. -/
theorem measureReal_substCount_ge_eventually_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Option (Fin 2)}
    (hW_meas : ∀ i, Measurable (W i)) (hW_indep : ProbabilityTheory.iIndepFun W P)
    {p_f : ℕ → ℝ} (hW_f : ∀ i, P.real {ω | W i ω = some 1} = p_f i)
    (h_tendsto : Filter.Tendsto (expectedSubst p_f) Filter.atTop Filter.atTop)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      P.real {ω | (1 + δ) * expectedSubst p_f n ≤
        (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} < η := by
  have h_tend' : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, p_f i)
      Filter.atTop Filter.atTop := by
    simpa only [← expectedSubst_def] using h_tendsto
  have h := measureReal_indicator_sum_ge_eventually_lt hW_meas hW_indep (some 1) hW_f
    h_tend' hδ0 hδ1 hη
  simpa only [← substCount_cast_eq_sum, ← expectedSubst_def] using h

/-- Asymptotic upper-tail vanishing for `erasureCount` when `expectedErasures p_e n → ∞`. -/
theorem measureReal_erasureCount_ge_eventually_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → Option (Fin 2)}
    (hW_meas : ∀ i, Measurable (W i)) (hW_indep : ProbabilityTheory.iIndepFun W P)
    {p_e : ℕ → ℝ} (hW_e : ∀ i, P.real {ω | W i ω = none} = p_e i)
    (h_tendsto : Filter.Tendsto (expectedErasures p_e) Filter.atTop Filter.atTop)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      P.real {ω | (1 + δ) * expectedErasures p_e n ≤
        (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} < η := by
  have h_tend' : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, p_e i)
      Filter.atTop Filter.atTop := by
    simpa only [← expectedErasures_def] using h_tendsto
  have h := measureReal_indicator_sum_ge_eventually_lt hW_meas hW_indep none hW_e
    h_tend' hδ0 hδ1 hη
  simpa only [← erasureCount_cast_eq_sum, ← expectedErasures_def] using h

end ChernoffBounds

/-! ### Positive rate achievability with predetermined dictionaries -/

section MainTheorem

private lemma isBoundedUnder_weighted_avg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p_f p_e : ℕ → ℝ} {W : ℕ → Ω → Option (Fin 2)}
    (hW_f : ∀ i, P.real {ω | W i ω = some 1} = p_f i)
    (hW_e : ∀ i, P.real {ω | W i ω = none} = p_e i) :
    (∀ n, 0 ≤ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ)) ∧
      Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop : Filter ℕ)
        (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ)) := by
  have hp_f_nn : ∀ i, 0 ≤ p_f i := fun i ↦ by rw [← hW_f i]; exact measureReal_nonneg
  have hp_f_le : ∀ i, p_f i ≤ 1 := fun i ↦ by rw [← hW_f i]; exact measureReal_le_one
  have hp_e_nn : ∀ i, 0 ≤ p_e i := fun i ↦ by rw [← hW_e i]; exact measureReal_nonneg
  have hp_e_le : ∀ i, p_e i ≤ 1 := fun i ↦ by rw [← hW_e i]; exact measureReal_le_one
  have hsubst_le : ∀ n, expectedSubst p_f n ≤ (n : ℝ) := fun n ↦ by
    rw [expectedSubst_def]
    calc ∑ i ∈ Finset.range n, p_f i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hp_f_le i
      _ = (n : ℝ) := by simp
  have heras_le : ∀ n, expectedErasures p_e n ≤ (n : ℝ) := fun n ↦ by
    rw [expectedErasures_def]
    calc ∑ i ∈ Finset.range n, p_e i ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hp_e_le i
      _ = (n : ℝ) := by simp
  have hu_nn : ∀ n, 0 ≤ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ) :=
    fun n ↦ div_nonneg (add_nonneg (mul_nonneg (by norm_num) (expectedSubst_nonneg hp_f_nn n))
      (expectedErasures_nonneg hp_e_nn n)) (Nat.cast_nonneg n)
  have hu_le : ∀ n, (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ) ≤ 3 :=
    fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [div_le_iff₀ hn_pos]
        linarith [hsubst_le n, heras_le n]
  exact ⟨hu_nn, ⟨3, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_le)⟩⟩

private lemma binary_channel_achievable_of_tail_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p_f p_e : ℕ → ℝ) (W : ℕ → Ω → Option (Fin 2))
    (hW_f : ∀ i, P.real {ω | W i ω = some 1} = p_f i)
    (hW_e : ∀ i, P.real {ω | W i ω = none} = p_e i)
    (h_limsup : Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop < 1 / 2)
    {α : ℝ}
    (hα_lo : Real.qaryEntropyBase 2 (Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop) < α)
    (D : ∀ n, Finset (Fin n → Fin 2))
    (hD : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (α * (n : ℝ)) ≤ ((D n).card : ℝ))
    {R : ℝ} (hR_pos : 0 < R)
    (hR_hi : R < α - Real.qaryEntropyBase 2 (Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop))
    (h_tail : ∀ {q₀ η : ℝ},
      Filter.limsup
        (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
        Filter.atTop < q₀ →
      0 < η →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        P.real {ω | q₀ * (n : ℝ) ≤
          2 * (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ) +
            (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} < η) :
    IsDictionaryAchievableRate P W D R := by
  set u : ℕ → ℝ := fun n ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ)
  set p : ℝ := Filter.limsup u Filter.atTop
  obtain ⟨hu_nn, hbdd_above⟩ := isBoundedUnder_weighted_avg hW_f hW_e
  have hp0 : 0 ≤ p :=
    Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall hu_nn).frequently hbdd_above
  have hHp_nn : 0 ≤ Real.qaryEntropyBase 2 p :=
    Real.qaryEntropyBase_nonneg 2 hp0 (by linarith : p ≤ 1)
  have hα_pos : 0 < α := hHp_nn.trans_lt hα_lo
  have hR_lt_α : R < α := by linarith
  rw [isDictionaryAchievableRate_iff]
  refine ⟨hR_pos, ?_, ?_⟩
  · intro n hn1
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hexp : (n : ℝ) * R ≤ α * (n : ℝ) := by
      rw [mul_comm (n : ℝ) R]
      exact mul_le_mul_of_nonneg_right hR_lt_α.le hn_nn
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans (hD n hn1)
  · intro ε hε
    have hball_mem : {q : ℝ | Real.qaryEntropyBase 2 q < α - R} ∈ nhds p :=
      (Real.qaryEntropyBase_continuous 2).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by linarith : Real.qaryEntropyBase 2 p < α - R))
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hball_mem
    let inc : ℝ := min ((1 / 2 - p) / 2) (δ₀ / 2)
    have hinc_pos : 0 < inc := lt_min (by linarith) (by linarith)
    let q₀ : ℝ := p + inc
    have hp_lt_q₀ : p < q₀ := by dsimp [q₀]; linarith
    have hq₀_pos : 0 < q₀ := hp0.trans_lt hp_lt_q₀
    have hq₀_lt_half : q₀ < 1 / 2 := by
      have hinc_le : inc ≤ (1 / 2 - p) / 2 := min_le_left _ _
      dsimp [q₀]
      linarith
    have hq₀_dist : q₀ ∈ Metric.ball p δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, show q₀ - p = inc by dsimp [q₀]; ring,
        abs_of_pos hinc_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hHq₀_lt : Real.qaryEntropyBase 2 q₀ < α - R := hδ₀ hq₀_dist
    let gap : ℝ := α - Real.qaryEntropyBase 2 q₀ - R
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    have hev_n1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    have hev_gap : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ (n : ℝ) * gap := by
      have hnat := tendsto_natCast_atTop_atTop.eventually
        (Filter.eventually_ge_atTop (1 / gap))
      exact hnat.mono fun n hn ↦ (div_le_iff₀ hgap_pos).mp hn
    have hev_tail := h_tail hp_lt_q₀ hε
    filter_upwards [hev_n1, hev_gap, hev_tail] with n hn1 hgap_n htail
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let t : ℕ := ⌊q₀ * (n : ℝ)⌋₊
    let d : ℕ := t + 1
    have hd1 : 1 ≤ d := Nat.succ_pos t
    have ht_le_q₀ : (t : ℝ) / (n : ℝ) ≤ q₀ := by
      rw [div_le_iff₀ hn_pos]
      exact Nat.floor_le (mul_nonneg hq₀_pos.le hn_pos.le)
    have hdr : ((d - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      change (t : ℝ) / (n : ℝ) ≤ 1 / 2
      exact ht_le_q₀.trans hq₀_lt_half.le
    have hD_pos : (0 : ℝ) < (D n).card :=
      (Real.rpow_pos_of_pos (by norm_num) (α * (n : ℝ))).trans_le (hD n hn1)
    have hD_ne : (D n).Nonempty := Finset.card_pos.mp (by exact_mod_cast hD_pos)
    obtain ⟨C₀, hC₀_sub, _hC₀_ne, hC₀_dist, hC₀_card⟩ :=
      exists_code_gilbert_binary_entropy_bound hn1 (D n) hD_ne hd1 hdr
    have hH_le : Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        Real.qaryEntropyBase 2 q₀ := by
      have hmono := (Real.qaryEntropyBase_strictMonoOn (by decide : 2 ≤ 2)).monotoneOn
      refine hmono ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
        ⟨hq₀_pos.le, ?_⟩ ht_le_q₀
      · norm_num; exact hdr
      · norm_num; exact hq₀_lt_half.le
    have hpow_le : (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / (n : ℝ))) ≤
        (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 q₀) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hH_le hn_pos.le)
    have hD_le_C₀ : (2 : ℝ) ^ (α * (n : ℝ)) ≤
        (C₀.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 q₀) := by
      calc (2 : ℝ) ^ (α * (n : ℝ))
          ≤ ((D n).card : ℝ) := hD n hn1
        _ ≤ (C₀.card : ℝ) *
              (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / (n : ℝ))) :=
            hC₀_card
        _ ≤ (C₀.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 q₀) :=
            mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    have hC₀_lb : (2 : ℝ) ^ ((n : ℝ) * (α - Real.qaryEntropyBase 2 q₀)) ≤ (C₀.card : ℝ) := by
      have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 q₀) :=
        Real.rpow_pos_of_pos (by norm_num) _
      rw [← div_le_iff₀ hpos_pow] at hD_le_C₀
      have hsub_pow : (2 : ℝ) ^ (α * (n : ℝ)) / (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 q₀) =
          (2 : ℝ) ^ ((n : ℝ) * (α - Real.qaryEntropyBase 2 q₀)) := by
        rw [← Real.rpow_sub (by norm_num)]
        congr 1
        ring
      rwa [hsub_pow] at hD_le_C₀
    have hceil_lt : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) <
        2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) * R))
      have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le hR_pos.le)
      linarith
    have h2_le_gap : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * gap) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hgap_n
    have hceil_le_C₀ : Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ C₀.card := by
      have hreal : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (C₀.card : ℝ) := by
        calc (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ)
            ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := hceil_lt.le
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * gap) * (2 : ℝ) ^ ((n : ℝ) * R) :=
              mul_le_mul_of_nonneg_right h2_le_gap (by positivity)
          _ = (2 : ℝ) ^ ((n : ℝ) * (α - Real.qaryEntropyBase 2 q₀)) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              dsimp [gap]
              ring
          _ ≤ (C₀.card : ℝ) := hC₀_lb
      exact_mod_cast hreal
    obtain ⟨C, hCC₀, hCcard⟩ := Finset.exists_subset_card_eq hceil_le_C₀
    have hC_ne : C.Nonempty := by
      rw [← Finset.card_pos, hCcard]
      exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
    refine ⟨C, hC_ne, twoStageDecoder C hC_ne, hCC₀.trans hC₀_sub, hCcard, ?_⟩
    rw [binaryChannelError_lt_iff]
    intro x hxC
    have hC_dist : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d ≤ hammingDist a b :=
      fun a ha b hb hab ↦ hC₀_dist a (hCC₀ ha) b (hCC₀ hb) hab
    have hsub_err :
        {ω | (twoStageDecoder C hC_ne
            (binaryChannelCorrupt x (fun i : Fin n ↦ W i.1 ω)) : Fin n → Fin 2) ≠ x} ⊆
          {ω | q₀ * (n : ℝ) ≤
            2 * (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ) +
              (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hlt
      push Not at hlt
      have hnat_lt : 2 * substCount (fun i : Fin n ↦ W i.1 ω) +
          erasureCount (fun i : Fin n ↦ W i.1 ω) < d := by
        have hle_floor : 2 * substCount (fun i : Fin n ↦ W i.1 ω) +
            erasureCount (fun i : Fin n ↦ W i.1 ω) ≤ t := by
          refine Nat.le_floor ?_
          push_cast
          exact hlt.le
        omega
      exact hω (twoStageDecoder_correct hC_ne hC_dist hxC hnat_lt)
    exact (measureReal_mono hsub_err).trans_lt htail

/-- **Positive rate achievability on non-stationary binary channels with substitutions and
erasures**: if `min (μ_f n) (μ_e n) → ∞`,
`p := limsup_n (2 μ_f n + μ_e n) / n < 1 / 2`, `H(p) < α` (note `α ≤ 1` follows automatically
from `hD 1` since `D 1 ⊆ Fin 1 → Fin 2`), and each dictionary
`D n ⊆ Fin n → Fin 2` (`n ≥ 1`) has cardinality at least `2 ^ (α * n)`, then every rate
`0 < R < α - H(p)` is `D`-achievable. -/
theorem binary_channel_positive_rate_achievable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p_f p_e : ℕ → ℝ) (W : ℕ → Ω → Option (Fin 2))
    (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_f : ∀ i, P.real {ω | W i ω = some 1} = p_f i)
    (hW_e : ∀ i, P.real {ω | W i ω = none} = p_e i)
    (h_div : Filter.Tendsto (fun n ↦ min (expectedSubst p_f n) (expectedErasures p_e n))
      Filter.atTop Filter.atTop)
    (h_limsup : Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop < 1 / 2)
    {α : ℝ}
    (hα_lo : Real.qaryEntropyBase 2 (Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop) < α)
    (D : ∀ n, Finset (Fin n → Fin 2))
    (hD : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (α * (n : ℝ)) ≤ ((D n).card : ℝ))
    {R : ℝ} (hR_pos : 0 < R)
    (hR_hi : R < α - Real.qaryEntropyBase 2 (Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop)) :
    IsDictionaryAchievableRate P W D R := by
  refine binary_channel_achievable_of_tail_lt P p_f p_e W hW_f hW_e h_limsup hα_lo D hD hR_pos
    hR_hi ?_
  intro q₀ η hp_lt_q₀ hη
  set u : ℕ → ℝ := fun n ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ)
  set p : ℝ := Filter.limsup u Filter.atTop
  obtain ⟨hu_nn, hbdd_above⟩ := isBoundedUnder_weighted_avg hW_f hW_e
  have hp0 : 0 ≤ p :=
    Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall hu_nn).frequently hbdd_above
  let p₁ : ℝ := (p + q₀) / 2
  have hp_lt_p₁ : p < p₁ := by dsimp [p₁]; linarith
  have hp₁_lt_q₀ : p₁ < q₀ := by dsimp [p₁]; linarith
  have hp₁_pos : 0 < p₁ := hp0.trans_lt hp_lt_p₁
  let ε₁ : ℝ := min (1 / 2) ((q₀ - p₁) / p₁)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (div_pos (by linarith) hp₁_pos)
  have hε₁_le_one : ε₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hp₁_mul : p₁ * (1 + ε₁) ≤ q₀ := by
    have hε₁_le : ε₁ ≤ (q₀ - p₁) / p₁ := min_le_right _ _
    have hmul : p₁ * ε₁ ≤ q₀ - p₁ := (le_div_iff₀' hp₁_pos).mp hε₁_le
    linarith
  have h_tend_f : Filter.Tendsto (expectedSubst p_f) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ min_le_left _ _) h_div
  have h_tend_e : Filter.Tendsto (expectedErasures p_e) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ min_le_right _ _) h_div
  have hev_n1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hev_u : ∀ᶠ n : ℕ in Filter.atTop, u n < p₁ :=
    Filter.eventually_lt_of_limsup_lt hp_lt_p₁ hbdd_above
  have hev_f := measureReal_substCount_ge_eventually_lt hW_meas hW_indep hW_f h_tend_f
    hε₁_pos hε₁_le_one (half_pos hη)
  have hev_e := measureReal_erasureCount_ge_eventually_lt hW_meas hW_indep hW_e h_tend_e
    hε₁_pos hε₁_le_one (half_pos hη)
  filter_upwards [hev_n1, hev_u, hev_f, hev_e] with n hn1 hu_n hf_tail he_tail
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsub :
      {ω | q₀ * (n : ℝ) ≤
        2 * (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ) +
          (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} ⊆
        {ω | (1 + ε₁) * expectedSubst p_f n ≤ (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} ∪
          {ω | (1 + ε₁) * expectedErasures p_e n ≤
            (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    obtain ⟨hf_lt, he_lt⟩ := hnot
    have hcomb : (2 : ℝ) * (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ) +
        (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ) <
        (1 + ε₁) * (2 * expectedSubst p_f n + expectedErasures p_e n) := by
      linarith
    have hsum_eq : 2 * expectedSubst p_f n + expectedErasures p_e n = u n * (n : ℝ) := by
      dsimp only [u]
      exact (div_mul_cancel₀ _ hn_pos.ne').symm
    have hu_mul : (1 + ε₁) * (u n * (n : ℝ)) < (1 + ε₁) * (p₁ * (n : ℝ)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hu_n hn_pos) (by linarith)
    have hq₀_mul : (1 + ε₁) * (p₁ * (n : ℝ)) ≤ q₀ * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hp₁_mul hn_pos.le
      linarith
    rw [hsum_eq] at hcomb
    linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- **Unrestricted binary positive-rate achievability** (Section 2, `D n = Finset.univ`):
when `min (μ_f n) (μ_e n) → ∞` and `p := limsup_n (2 μ_f n + μ_e n) / n < 1 / 2`, every rate
`0 < R < 1 - H(p)` is achievable without dictionary restrictions (`IsBinaryAchievableRate`). -/
theorem binary_channel_unrestricted_positive_rate_achievable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p_f p_e : ℕ → ℝ) (W : ℕ → Ω → Option (Fin 2))
    (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_f : ∀ i, P.real {ω | W i ω = some 1} = p_f i)
    (hW_e : ∀ i, P.real {ω | W i ω = none} = p_e i)
    (h_div : Filter.Tendsto (fun n ↦ min (expectedSubst p_f n) (expectedErasures p_e n))
      Filter.atTop Filter.atTop)
    (h_limsup : Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop < 1 / 2)
    {R : ℝ} (hR_pos : 0 < R)
    (hR_hi : R < 1 - Real.qaryEntropyBase 2 (Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop)) :
    IsBinaryAchievableRate P W R := by
  have hα_lo : Real.qaryEntropyBase 2 (Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop) < 1 := by linarith
  have hD : ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ ((1 : ℝ) * (n : ℝ)) ≤ (((Finset.univ : Finset (Fin n → Fin 2)).card : ℝ)) :=
    fun n _ ↦ by
      rw [one_mul, Real.rpow_natCast, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      norm_num
  rw [isBinaryAchievableRate_def]
  exact binary_channel_positive_rate_achievable P p_f p_e W hW_meas hW_indep hW_f hW_e
    h_div h_limsup hα_lo (fun _ ↦ Finset.univ) hD hR_pos hR_hi

/-- **Binary symmetric channel special case** (Section 2): when each bit is independently
substituted with crossover probability `p_f < 1 / 4` and no erasures occur (`p_e = 0`), every rate
`0 < R < α - H(2 p_f)` is `D`-achievable whenever `H(2 p_f) < α` and `2 ^ (α * n) ≤ #D_n`.
Even though `μ_e = 0` does not diverge to `∞`, the erasure count vanishes almost surely and the
two-stage proof succeeds directly. -/
theorem binary_symmetric_channel_positive_rate_achievable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {p_f : ℝ} (hp_f0 : 0 ≤ p_f) (hp_flt : p_f < 1 / 4)
    (W : ℕ → Ω → Option (Fin 2))
    (hW_meas : ∀ i, Measurable (W i))
    (hW_indep : ProbabilityTheory.iIndepFun W P)
    (hW_f : ∀ i, P.real {ω | W i ω = some 1} = p_f)
    (hW_e : ∀ i, P.real {ω | W i ω = none} = 0)
    {α : ℝ} (hα_lo : Real.qaryEntropyBase 2 (2 * p_f) < α)
    (D : ∀ n, Finset (Fin n → Fin 2))
    (hD : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (α * (n : ℝ)) ≤ ((D n).card : ℝ))
    {R : ℝ} (hR_pos : 0 < R)
    (hR_hi : R < α - Real.qaryEntropyBase 2 (2 * p_f)) :
    IsDictionaryAchievableRate P W D R := by
  let pfSeq : ℕ → ℝ := fun _ ↦ p_f
  let peSeq : ℕ → ℝ := fun _ ↦ 0
  have hsub_eq : ∀ n, expectedSubst pfSeq n = (n : ℝ) * p_f := fun n ↦ by
    simp [expectedSubst_def, pfSeq]
  have heras_eq : ∀ n, expectedErasures peSeq n = 0 := fun n ↦ by
    simp [expectedErasures_def, peSeq]
  have hlim_eq : Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst pfSeq n + expectedErasures peSeq n) / (n : ℝ))
      Filter.atTop = 2 * p_f := by
    have hcongr :
        (fun n : ℕ ↦ (2 * expectedSubst pfSeq n + expectedErasures peSeq n) / (n : ℝ)) =ᶠ[atTop]
          fun _ : ℕ ↦ 2 * p_f := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsub_eq n, heras_eq n]
      field_simp [hn0]
      ring
    rw [Filter.limsup_congr hcongr, Filter.limsup_const]
  rw [← hlim_eq] at hα_lo hR_hi
  have h_limsup : Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst pfSeq n + expectedErasures peSeq n) / (n : ℝ))
      Filter.atTop < 1 / 2 := by
    rw [hlim_eq]
    linarith
  refine binary_channel_achievable_of_tail_lt P pfSeq peSeq W hW_f hW_e h_limsup hα_lo D hD hR_pos
    hR_hi ?_
  intro q₀ η hlim_lt_q₀ hη
  rw [hlim_eq] at hlim_lt_q₀
  have h_eras_zero : ∀ n, P.real {ω | erasureCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} = 0 := fun n ↦ by
    have hsub : {ω | erasureCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} ⊆
        ⋃ i : Fin n, {ω | W i.1 ω = none} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, erasureCount_def] at hω
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hω)
      rw [Finset.mem_filter] at hi
      exact Set.mem_iUnion.mpr ⟨i, hi.2⟩
    have hle : P.real {ω | erasureCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} ≤
        ∑ i : Fin n, P.real {ω | W i.1 ω = none} := by
      refine (measureReal_mono hsub).trans ?_
      exact measureReal_iUnion_fintype_le (fun i : Fin n ↦ {ω | W i.1 ω = none})
    have hsum0 : (∑ i : Fin n, P.real {ω | W i.1 ω = none}) = 0 := by
      simp [hW_e]
    have hnn : 0 ≤ P.real {ω | erasureCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} :=
      measureReal_nonneg
    linarith
  rcases eq_or_lt_of_le hp_f0 with rfl | hp_f_pos
  · have h_sub_zero : ∀ n, P.real {ω | substCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} = 0 :=
      fun n ↦ by
        have hsub : {ω | substCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} ⊆
            ⋃ i : Fin n, {ω | W i.1 ω = some 1} := by
          intro ω hω
          rw [Set.mem_ofPred_eq, substCount_def] at hω
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hω)
          rw [Finset.mem_filter] at hi
          exact Set.mem_iUnion.mpr ⟨i, hi.2⟩
        have hle : P.real {ω | substCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} ≤
            ∑ i : Fin n, P.real {ω | W i.1 ω = some 1} := by
          refine (measureReal_mono hsub).trans ?_
          exact measureReal_iUnion_fintype_le (fun i : Fin n ↦ {ω | W i.1 ω = some 1})
        have hsum0 : (∑ i : Fin n, P.real {ω | W i.1 ω = some 1}) = 0 := by
          simp [hW_f]
        have hnn : 0 ≤ P.real {ω | substCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} :=
          measureReal_nonneg
        linarith
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hq₀_pos : 0 < q₀ := by linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsub :
        {ω | q₀ * (n : ℝ) ≤
          2 * (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ) +
            (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} ⊆
          {ω | substCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} ∪
            {ω | erasureCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra hnot
      push Not at hnot
      rw [hnot.1, hnot.2] at hω
      norm_num at hω
      have hpos : 0 < q₀ * (n : ℝ) := mul_pos hq₀_pos hn_pos
      linarith
    have hle : P.real {ω | q₀ * (n : ℝ) ≤
        2 * (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ) +
          (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} ≤
        P.real {ω | substCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} +
          P.real {ω | erasureCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    rw [h_sub_zero n, h_eras_zero n, add_zero] at hle
    exact hle.trans_lt hη
  · let ε₁ : ℝ := min (1 / 2) ((q₀ - 2 * p_f) / (2 * p_f))
    have hε₁_pos : 0 < ε₁ :=
      lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε₁_le_one : ε₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hmul_le : 2 * p_f * (1 + ε₁) ≤ q₀ := by
      have hε₁_le : ε₁ ≤ (q₀ - 2 * p_f) / (2 * p_f) := min_le_right _ _
      have hmul : 2 * p_f * ε₁ ≤ q₀ - 2 * p_f := (le_div_iff₀' (by positivity)).mp hε₁_le
      linarith
    have h_tend_f : Filter.Tendsto (expectedSubst pfSeq) Filter.atTop Filter.atTop := by
      have heq : expectedSubst pfSeq = fun n : ℕ ↦ (n : ℝ) * p_f := funext hsub_eq
      rw [heq]
      exact Filter.Tendsto.atTop_mul_const hp_f_pos tendsto_natCast_atTop_atTop
    have hev_f := measureReal_substCount_ge_eventually_lt hW_meas hW_indep hW_f h_tend_f
      hε₁_pos hε₁_le_one hη
    filter_upwards [Filter.eventually_ge_atTop 1, hev_f] with n hn1 hf_tail
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsub :
        {ω | q₀ * (n : ℝ) ≤
          2 * (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ) +
            (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} ⊆
          {ω | (1 + ε₁) * expectedSubst pfSeq n ≤
              (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} ∪
            {ω | erasureCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases he : erasureCount (fun i : Fin n ↦ W i.1 ω) = 0
      · left
        rw [he, Nat.cast_zero, add_zero] at hω
        rw [hsub_eq n]
        have hq₀_mul : 2 * ((1 + ε₁) * ((n : ℝ) * p_f)) ≤ q₀ * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hmul_le hn_pos.le
          linarith
        linarith
      · right; exact he
    have hle : P.real {ω | q₀ * (n : ℝ) ≤
        2 * (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ) +
          (erasureCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} ≤
        P.real {ω | (1 + ε₁) * expectedSubst pfSeq n ≤
            (substCount (fun i : Fin n ↦ W i.1 ω) : ℝ)} +
          P.real {ω | erasureCount (fun i : Fin n ↦ W i.1 ω) ≠ 0} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    rw [h_eras_zero n, add_zero] at hle
    exact hle.trans_lt hf_tail

end MainTheorem

/-! ### Non-vacuity witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness for `binary_channel_positive_rate_achievable` via an infinite
product channel on `ℕ → Option (Fin 2)` with constant substitution probability `1 / 10`, erasure
probability `1 / 10`, full dictionary `D n = Finset.univ` (`α = 1`), and positive achievable rate
`R = (1 - Real.qaryEntropyBase 2 (3 / 10)) / 2`. -/
theorem exists_nontrivial_binary_channel_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (p_f p_e : ℕ → ℝ) (W : ℕ → Ω → Option (Fin 2)) (α : ℝ)
      (D : ∀ n, Finset (Fin n → Fin 2)) (R : ℝ),
      Nontrivial Ω ∧
      (∀ i, p_f i = 1 / 10) ∧
      (∀ i, p_e i = 1 / 10) ∧
      (∀ i, Measurable (W i)) ∧
      ProbabilityTheory.iIndepFun W P ∧
      (∀ i, P.real {ω | W i ω = some 1} = p_f i) ∧
      (∀ i, P.real {ω | W i ω = none} = p_e i) ∧
      Filter.Tendsto (fun n ↦ min (expectedSubst p_f n) (expectedErasures p_e n))
        Filter.atTop Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
        Filter.atTop < 1 / 2 ∧
      Real.qaryEntropyBase 2
        (Filter.limsup (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
          Filter.atTop) < α ∧
      α ≤ 1 ∧
      (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (α * (n : ℝ)) ≤ ((D n).card : ℝ)) ∧
      0 < R ∧
      R < α - Real.qaryEntropyBase 2
        (Filter.limsup (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
          Filter.atTop) ∧
      IsDictionaryAchievableRate P W D R := by
  let fNN : Option (Fin 2) → ℝ≥0
    | none => 1 / 10
    | some 0 => 4 / 5
    | some 1 => 1 / 10
  have hsumNN : ∑ x : Option (Fin 2), fNN x = 1 := by
    rw [Fintype.sum_option, Fin.sum_univ_two]
    norm_num [fNN]
  have hsum : ∑ x : Option (Fin 2), (fNN x : ℝ≥0∞) = 1 := by
    rw [Fintype.sum_option, Fin.sum_univ_two]
    norm_cast
    norm_num [fNN]
  let μ₀ : PMF (Option (Fin 2)) := PMF.ofFintype (fun x ↦ (fNN x : ℝ≥0∞)) hsum
  let Ω : Type := ℕ → Option (Fin 2)
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μ₀.toMeasure)
  let p_f : ℕ → ℝ := fun _ ↦ 1 / 10
  let p_e : ℕ → ℝ := fun _ ↦ 1 / 10
  let W : ℕ → Ω → Option (Fin 2) := fun i ω ↦ ω i
  let α : ℝ := 1
  let D : ∀ n, Finset (Fin n → Fin 2) := fun _ ↦ Finset.univ
  let R : ℝ := (1 - Real.qaryEntropyBase 2 (3 / 10)) / 2
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦ measurable_pi_apply i
  have hW_indep : ProbabilityTheory.iIndepFun W P :=
    ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hW_f : ∀ i, P.real {ω | W i ω = some 1} = p_f i := fun i ↦ by
    have hpre : {ω : Ω | W i ω = some 1} = Function.eval i ⁻¹' ({some 1} : Set (Option (Fin 2))) :=
      rfl
    have hm := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀.toMeasure) i).measure_preimage
      (measurableSet_singleton_option (some 1)).nullMeasurableSet
    rw [measureReal_def, hpre, hm, μ₀.toMeasure_apply_singleton (some 1)
      (measurableSet_singleton_option (some 1))]
    change (((fNN (some 1) : ℝ≥0∞)).toReal) = 1 / 10
    simp [fNN]
  have hW_e : ∀ i, P.real {ω | W i ω = none} = p_e i := fun i ↦ by
    have hpre : {ω : Ω | W i ω = none} = Function.eval i ⁻¹' ({none} : Set (Option (Fin 2))) :=
      rfl
    have hm := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀.toMeasure) i).measure_preimage
      (measurableSet_singleton_option none).nullMeasurableSet
    rw [measureReal_def, hpre, hm, μ₀.toMeasure_apply_singleton none
      (measurableSet_singleton_option none)]
    change (((fNN none : ℝ≥0∞)).toReal) = 1 / 10
    simp [fNN]
  have h_sub : ∀ n, expectedSubst p_f n = (n : ℝ) / 10 := fun n ↦ by
    simp [expectedSubst_def, p_f, div_eq_mul_inv]
  have h_eras : ∀ n, expectedErasures p_e n = (n : ℝ) / 10 := fun n ↦ by
    simp [expectedErasures_def, p_e, div_eq_mul_inv]
  have h_div : Filter.Tendsto (fun n ↦ min (expectedSubst p_f n) (expectedErasures p_e n))
      Filter.atTop Filter.atTop := by
    have hmin_eq : (fun n ↦ min (expectedSubst p_f n) (expectedErasures p_e n)) =
        fun n : ℕ ↦ (n : ℝ) * (1 / 10) := by
      ext n
      rw [h_sub n, h_eras n, min_self, div_eq_mul_inv, one_div]
    rw [hmin_eq]
    exact Filter.Tendsto.atTop_mul_const (by norm_num) tendsto_natCast_atTop_atTop
  have h_limsup_eq : Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop = 3 / 10 := by
    have hcongr :
        (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ)) =ᶠ[atTop]
          fun _ : ℕ ↦ (3 / 10 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h_sub n, h_eras n]
      field_simp [hn0]
      norm_num
    rw [Filter.limsup_congr hcongr, Filter.limsup_const]
  have h_limsup : Filter.limsup
      (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
      Filter.atTop < 1 / 2 := by
    rw [h_limsup_eq]
    norm_num
  have hH_lt : Real.qaryEntropyBase 2 (3 / 10) < 1 :=
    Real.qaryEntropyBase_lt_one (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hα_lo : Real.qaryEntropyBase 2
      (Filter.limsup (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
        Filter.atTop) < α := by
    rw [h_limsup_eq]
    exact hH_lt
  have hα_hi : α ≤ 1 := le_rfl
  have hD : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (α * (n : ℝ)) ≤ ((D n).card : ℝ) := fun n _ ↦ by
    dsimp [α, D]
    rw [one_mul, Real.rpow_natCast, Fintype.card_fun, Fintype.card_fin]
    norm_num
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_hi : R < α - Real.qaryEntropyBase 2
      (Filter.limsup (fun n : ℕ ↦ (2 * expectedSubst p_f n + expectedErasures p_e n) / (n : ℝ))
        Filter.atTop) := by
    rw [h_limsup_eq]
    dsimp [α, R]
    linarith
  have h_nontriv : Nontrivial Ω := by
    refine ⟨⟨fun _ ↦ none, fun _ ↦ some 0, fun h ↦ ?_⟩⟩
    have h0 := congrFun h 0
    simp at h0
  exact ⟨Ω, inferInstance, P, inferInstance, p_f, p_e, W, α, D, R, h_nontriv,
    fun _ ↦ rfl, fun _ ↦ rfl, hW_meas, hW_indep, hW_f, hW_e, h_div, h_limsup,
    hα_lo, hα_hi, hD, hR_pos, hR_hi,
    binary_channel_positive_rate_achievable P p_f p_e W hW_meas hW_indep hW_f hW_e
      h_div h_limsup hα_lo D hD hR_pos hR_hi⟩

end NonVacuityWitness

end Papers.arxiv_2012_10897
