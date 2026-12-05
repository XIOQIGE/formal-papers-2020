module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06202.Defs

import PaperLib.Probability.Concentration.Hoeffding
import PaperLib.Statistics.Dependence.UniformSpacings
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Empirical Median and Typical-Set Concentration (`arXiv:2011.06202v1`)

Concentration of the empirical left median and high-probability typical-set guarantees for
i.i.d. samples from `(L, R, r)`-admissible distributions:

1. **Median Concentration**:
   - `leftMedian_concentration`: Hoeffding-based two-sided tail bound on
     `|leftMedian X - popMedian μ|` for `0 ≤ t ≤ r`.
   - `leftMedian_concentration_half`, `leftMedian_mem_Icc_concentration`: specialization at
     `t = r / 2` showing `leftMedian X ∈ Set.Icc (-R - r / 2) (R + r / 2)` with high probability.
2. **Good-Spacing Events via Uniform Quantile Coupling**:
   - `goodSpacingEvent`, `measurableSet_goodSpacingEvent`, `goodSpacingEvent_zero`: rank-spacing
     event starting at scale `κ ≥ max 1 T₀`, coinciding with `repTypicalSet` when `T₀ = 0`.
   - `measureReal_compl_goodSpacingEvent_le`: quantile-coupling tail bound reducing spacing
     deviations to `PaperLib.ProbabilityTheory.uniform_orderStat_diff_ge_le_exp` and a geometric
     sum for `4 ≤ C`.
3. **Nearby Typical Sample Construction & Effective Sample Complexity**:
   - `exists_repTypicalSet_of_goodSpacingEvent`: sorted rank-projection modifying at most
     `2 * (T₀ - 1)` coordinates to the median while preserving `leftMedian`.
   - `typical_set_median_prob`, `prob_repTypicalSet_ge`, `typical_set_median_effective`:
     probabilistic guarantees for `repTypicalSet` and Hamming proximity to `repTypicalSet`.

## Main declarations

- `Papers.arxiv_2011_06202.leftMedian_concentration`
- `Papers.arxiv_2011_06202.leftMedian_concentration_half`
- `Papers.arxiv_2011_06202.leftMedian_mem_Icc_concentration`
- `Papers.arxiv_2011_06202.goodSpacingEvent`
- `Papers.arxiv_2011_06202.mem_goodSpacingEvent_iff`
- `Papers.arxiv_2011_06202.measurableSet_goodSpacingEvent`
- `Papers.arxiv_2011_06202.goodSpacingEvent_zero`
- `Papers.arxiv_2011_06202.measureReal_compl_goodSpacingEvent_le`
- `Papers.arxiv_2011_06202.exists_repTypicalSet_of_goodSpacingEvent`
- `Papers.arxiv_2011_06202.typical_set_median_prob`
- `Papers.arxiv_2011_06202.prob_repTypicalSet_ge`
- `Papers.arxiv_2011_06202.typical_set_median_effective`

## Source correspondence

Formalized from `arXiv:2011.06202v1`:
- `AppendixMedian.tex:185, 308-310` (`Eq. (B.3)`, `Eq. (B.13)`) and
  `MainAlgorithm.tex:764` (`Eq. (4.5)` context):
  `leftMedian_concentration`, `leftMedian_concentration_half`, `leftMedian_mem_Icc_concentration`.
- `AppendixMedian.tex:144-156` (`Lemma B.3`): `goodSpacingEvent`,
  `measureReal_compl_goodSpacingEvent_le`.
- `AppendixMedian.tex:159-178` (`Lemma B.4`) and
  `MainStatistical.tex:85-87` (`Lemma 3.5`):
  `exists_repTypicalSet_of_goodSpacingEvent`, `typical_set_median_prob`,
  `prob_repTypicalSet_ge`, `typical_set_median_effective`.

## Formalization notes

Uses the repaired rank-based `repTypicalSet` and 0-based `(n - 1) / 2` `leftMedian`
from `Defs.lean`.
-/

public section

namespace Papers.arxiv_2011_06202

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Empirical Left Median Concentration -/

section MedianConcentration

private lemma indicator_le_integral_eq_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] (c : ℝ)
    (n : ℕ) (i : Fin n) :
    ∫ X : Fin n → ℝ, (if X i ≤ c then (1 : ℝ) else 0) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ProbabilityTheory.cdf μ c := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  let f : ℝ → ℝ := fun x ↦ if x ≤ c then 1 else 0
  have hf_meas : Measurable f := measurable_const.ite measurableSet_Iic measurable_const
  change ∫ X : Fin n → ℝ, f (X i) ∂(Measure.pi fun _ : Fin n ↦ μ) = ProbabilityTheory.cdf μ c
  rw [← integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable, hmp.map_eq]
  have hfn : f = (Set.Iic c).indicator 1 := by
    ext x
    simp [f, Set.indicator_apply]
  rw [hfn, integral_indicator_one measurableSet_Iic, ProbabilityTheory.cdf_eq_real]

private lemma indicator_lt_integral_eq_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] (c : ℝ)
    (hc : μ {c} = 0) (n : ℕ) (i : Fin n) :
    ∫ X : Fin n → ℝ, (if X i < c then (1 : ℝ) else 0) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ProbabilityTheory.cdf μ c := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
  let f : ℝ → ℝ := fun x ↦ if x < c then 1 else 0
  have hf_meas : Measurable f := measurable_const.ite measurableSet_Iio measurable_const
  change ∫ X : Fin n → ℝ, f (X i) ∂(Measure.pi fun _ : Fin n ↦ μ) = ProbabilityTheory.cdf μ c
  rw [← integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable, hmp.map_eq]
  have hfn : f = (Set.Iio c).indicator 1 := by
    ext x
    simp [f, Set.indicator_apply]
  rw [hfn, integral_indicator_one measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic' hc), ProbabilityTheory.cdf_eq_real]

/-- Two-sided concentration bound for the empirical left median around the population median of an
`(L, R, r)`-admissible distribution for any deviation `0 ≤ t ≤ r`. -/
theorem leftMedian_concentration {L R r t : ℝ} {μ : Measure ℝ} {n : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) (ht0 : 0 ≤ t) (htr : t ≤ r) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → ℝ | t ≤ |leftMedian X - popMedian μ|} ≤
      2 * Real.exp (-2 * (n : ℝ) * L ^ 2 * t ^ 2) := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have _ : IsProbabilityMeasure P := inferInstance
  let m : ℝ := popMedian μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let S₁ : Set (Fin n → ℝ) := {X | leftMedian X ≤ m - t}
  let S₂ : Set (Fin n → ℝ) := {X | m + t ≤ leftMedian X}
  have hsub_union : {X : Fin n → ℝ | t ≤ |leftMedian X - m|} ⊆ S₁ ∪ S₂ := by
    intro X hX
    rcases le_abs.mp (Set.mem_ofPred_eq.mp hX) with h | h
    · exact Or.inr (by change m + t ≤ leftMedian X; linarith)
    · exact Or.inl (by change leftMedian X ≤ m - t; linarith)
  have hP_S₁ : P.real S₁ ≤ Real.exp (-2 * (n : ℝ) * L ^ 2 * t ^ 2) := by
    let f₁ : ℝ → ℝ := fun x ↦ if x ≤ m - t then 1 else 0
    let Z₁ : Fin n → (Fin n → ℝ) → ℝ := fun i X ↦ f₁ (X i)
    have hf₁_meas : Measurable f₁ := measurable_const.ite measurableSet_Iic measurable_const
    have hZ₁_indep : iIndepFun Z₁ P := iIndepFun_pi fun _ ↦ hf₁_meas.aemeasurable
    have hZ₁_meas : ∀ i, AEMeasurable (Z₁ i) P :=
      fun i ↦ (hf₁_meas.comp (measurable_pi_apply i)).aemeasurable
    have hZ₁_mem : ∀ i, ∀ᵐ X ∂P, Z₁ i X ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      refine ae_of_all P fun X ↦ ?_
      dsimp [Z₁, f₁]
      split_ifs <;> norm_num
    have hZ₁_int : ∀ i, ∫ X, Z₁ i X ∂P = ProbabilityTheory.cdf μ (m - t) :=
      fun i ↦ indicator_le_integral_eq_cdf (m - t) n i
    have hcdf_lo : ProbabilityTheory.cdf μ (m - t) ≤ 1 / 2 - L * t := by
      have hinc := hμ.cdf_sub_cdf_ge (sub_le_sub_left htr m)
        (le_add_of_nonneg_right hμ.r_pos.le) (sub_le_self m ht0)
      change L * (m - (m - t)) ≤ ProbabilityTheory.cdf μ m - ProbabilityTheory.cdf μ (m - t)
        at hinc
      have hmed : ProbabilityTheory.cdf μ m = 1 / 2 := hμ.cdf_med
      linarith
    have hS₁_sub :
        S₁ ⊆ {X | L * t ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (Z₁ i X - ∫ X', Z₁ i X' ∂P)} := by
      intro X hX
      simp only [Set.mem_ofPred_eq]
      have hcard : (n - 1) / 2 < (Finset.univ.filter fun i : Fin n ↦ X i ≤ m - t).card :=
        (leftMedian_le_iff X (m - t)).mp hX
      have h2card : n ≤ 2 * (Finset.univ.filter fun i : Fin n ↦ X i ≤ m - t).card := by
        have := NeZero.pos n
        omega
      have hsum_eq : ∑ i : Fin n, Z₁ i X =
          ((Finset.univ.filter fun i : Fin n ↦ X i ≤ m - t).card : ℝ) := by
        simp [Z₁, f₁, Finset.sum_boole]
      have hsum_ge : (n : ℝ) / 2 ≤ ∑ i : Fin n, Z₁ i X := by
        rw [hsum_eq]
        have h2R : (n : ℝ) ≤
            2 * ((Finset.univ.filter fun i : Fin n ↦ X i ≤ m - t).card : ℝ) := by
          exact_mod_cast h2card
        linarith
      have hmean_ge : 1 / 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Z₁ i X := by
        rw [le_inv_mul_iff₀ hn_pos]
        linarith
      have hdiff_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, (Z₁ i X - ∫ X', Z₁ i X' ∂P) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, Z₁ i X - ProbabilityTheory.cdf μ (m - t) := by
        simp_rw [hZ₁_int]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
      rw [hdiff_eq]
      linarith
    have hhoeff := hoeffding_empiricalMean_ge_le hZ₁_indep hZ₁_meas hZ₁_mem
      (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg hμ.L_pos.le ht0)
    refine (measureReal_mono hS₁_sub).trans (hhoeff.trans_eq ?_)
    ring_nf
  have hP_S₂ : P.real S₂ ≤ Real.exp (-2 * (n : ℝ) * L ^ 2 * t ^ 2) := by
    let f₂ : ℝ → ℝ := fun x ↦ if x < m + t then 1 else 0
    let Z₂ : Fin n → (Fin n → ℝ) → ℝ := fun i X ↦ f₂ (X i)
    have hf₂_meas : Measurable f₂ := measurable_const.ite measurableSet_Iio measurable_const
    have hZ₂_indep : iIndepFun Z₂ P := iIndepFun_pi fun _ ↦ hf₂_meas.aemeasurable
    have hZ₂_meas : ∀ i, AEMeasurable (Z₂ i) P :=
      fun i ↦ (hf₂_meas.comp (measurable_pi_apply i)).aemeasurable
    have hZ₂_mem : ∀ i, ∀ᵐ X ∂P, Z₂ i X ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      refine ae_of_all P fun X ↦ ?_
      dsimp [Z₂, f₂]
      split_ifs <;> norm_num
    have hsing : μ {m + t} = 0 :=
      hμ.measure_singleton_eq_zero_of_mem
        ⟨by linarith [hμ.r_pos], by linarith⟩
    have hZ₂_int : ∀ i, ∫ X, Z₂ i X ∂P = ProbabilityTheory.cdf μ (m + t) :=
      fun i ↦ indicator_lt_integral_eq_cdf (m + t) hsing n i
    have hcdf_hi : 1 / 2 + L * t ≤ ProbabilityTheory.cdf μ (m + t) := by
      have hinc := hμ.cdf_sub_cdf_ge (sub_le_self m hμ.r_pos.le)
        (by dsimp [m]; linarith) (le_add_of_nonneg_right ht0)
      change L * (m + t - m) ≤ ProbabilityTheory.cdf μ (m + t) - ProbabilityTheory.cdf μ m at hinc
      have hmed : ProbabilityTheory.cdf μ m = 1 / 2 := hμ.cdf_med
      linarith
    have hS₂_sub :
        S₂ ⊆ {X | (n : ℝ)⁻¹ * ∑ i : Fin n, (Z₂ i X - ∫ X', Z₂ i X' ∂P) ≤ -(L * t)} := by
      intro X hX
      simp only [Set.mem_ofPred_eq]
      have hnot_lt : ¬ leftMedian X < m + t := not_lt.mpr hX
      rw [leftMedian_lt_iff, not_lt] at hnot_lt
      have h2card : 2 * (Finset.univ.filter fun i : Fin n ↦ X i < m + t).card ≤ n := by
        have := NeZero.pos n
        omega
      have hsum_eq : ∑ i : Fin n, Z₂ i X =
          ((Finset.univ.filter fun i : Fin n ↦ X i < m + t).card : ℝ) := by
        simp [Z₂, f₂, Finset.sum_boole]
      have hsum_le : ∑ i : Fin n, Z₂ i X ≤ (n : ℝ) / 2 := by
        rw [hsum_eq]
        have h2R : 2 * ((Finset.univ.filter fun i : Fin n ↦ X i < m + t).card : ℝ) ≤
            (n : ℝ) := by
          exact_mod_cast h2card
        linarith
      have hmean_le : (n : ℝ)⁻¹ * ∑ i : Fin n, Z₂ i X ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ hn_pos]
        linarith
      have hdiff_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, (Z₂ i X - ∫ X', Z₂ i X' ∂P) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, Z₂ i X - ProbabilityTheory.cdf μ (m + t) := by
        simp_rw [hZ₂_int]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
      rw [hdiff_eq]
      linarith
    have hhoeff := hoeffding_empiricalMean_le_neg_le hZ₂_indep hZ₂_meas hZ₂_mem
      (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg hμ.L_pos.le ht0)
    refine (measureReal_mono hS₂_sub).trans (hhoeff.trans_eq ?_)
    ring_nf
  have hbound : P.real {X : Fin n → ℝ | t ≤ |leftMedian X - m|} ≤ P.real S₁ + P.real S₂ :=
    (measureReal_mono hsub_union).trans (measureReal_union_le S₁ S₂)
  linarith

/-- Concentration of the empirical left median within radius `r / 2` of the population median. -/
theorem leftMedian_concentration_half {L R r : ℝ} {μ : Measure ℝ} {n : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → ℝ | r / 2 ≤ |leftMedian X - popMedian μ|} ≤
      2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) := by
  have h := leftMedian_concentration (n := n) (t := r / 2) hμ
    (by linarith [hμ.r_pos]) (by linarith [hμ.r_pos])
  refine h.trans_eq ?_
  ring_nf

/-- High-probability confinement of the empirical left median to `[-R - r / 2, R + r / 2]`. -/
theorem leftMedian_mem_Icc_concentration {L R r : ℝ} {μ : Measure ℝ} {n : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → ℝ | leftMedian X ∉ Set.Icc (-R - r / 2) (R + r / 2)} ≤
      2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  have hsub : {X : Fin n → ℝ | leftMedian X ∉ Set.Icc (-R - r / 2) (R + r / 2)} ⊆
      {X : Fin n → ℝ | r / 2 ≤ |leftMedian X - popMedian μ|} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and, not_le] at hX ⊢
    have hm := hμ.med_mem
    by_cases hlo : leftMedian X < -R - r / 2
    · exact le_trans (by linarith [hm.1]) (neg_le_abs _)
    · have hhi : R + r / 2 < leftMedian X := hX (not_lt.mp hlo)
      exact le_trans (by linarith [hm.2]) (le_abs_self _)
  exact (measureReal_mono hsub).trans (leftMedian_concentration_half hμ)

end MedianConcentration

/-! ### Good-Spacing Event and Quantile-Coupling Tail Bound -/

section GoodSpacing

/-- Rank-based good-spacing event starting at scale `max 1 T₀`: requires `leftMedian X` to lie in
`[-R - r / 2, R + r / 2]` and all order-statistic spacings at rank offset `κ ∈ [max 1 T₀, Lnr/(2C)]`
to satisfy `X_{(ℓ + κ)} - leftMedian X ≤ κ C / (L n)` and
`leftMedian X - X_{(ℓ - κ)} ≤ κ C / (L n)`. -/
noncomputable def goodSpacingEvent (L R r C : ℝ) (n T₀ : ℕ) [NeZero n] :
    Set (Fin n → ℝ) :=
  let ℓ := (n - 1) / 2
  {X | leftMedian X ∈ Set.Icc (-R - r / 2) (R + r / 2) ∧
    ∀ κ : ℕ, max 1 T₀ ≤ κ → (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C) →
      (∀ hR : ℓ + κ < n,
        TauCeti.orderStatistic ⟨ℓ + κ, hR⟩ X - leftMedian X ≤
          (κ : ℝ) * C / (L * (n : ℝ))) ∧
      (∀ _hL : κ ≤ ℓ,
        leftMedian X -
            TauCeti.orderStatistic ⟨ℓ - κ, by have := NeZero.pos n; omega⟩ X ≤
          (κ : ℝ) * C / (L * (n : ℝ)))}

/-- Membership characterization of `goodSpacingEvent`. -/
lemma mem_goodSpacingEvent_iff {L R r C : ℝ} {n T₀ : ℕ} [NeZero n] {X : Fin n → ℝ} :
    X ∈ goodSpacingEvent L R r C n T₀ ↔
      leftMedian X ∈ Set.Icc (-R - r / 2) (R + r / 2) ∧
        ∀ κ : ℕ, max 1 T₀ ≤ κ → (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C) →
          (∀ hR : (n - 1) / 2 + κ < n,
            TauCeti.orderStatistic ⟨(n - 1) / 2 + κ, hR⟩ X - leftMedian X ≤
              (κ : ℝ) * C / (L * (n : ℝ))) ∧
          (∀ _hL : κ ≤ (n - 1) / 2,
            leftMedian X -
                TauCeti.orderStatistic ⟨(n - 1) / 2 - κ, by have := NeZero.pos n; omega⟩ X ≤
              (κ : ℝ) * C / (L * (n : ℝ))) := by
  rw [goodSpacingEvent]
  rfl

/-- `goodSpacingEvent` is a measurable subset of `Fin n → ℝ`. -/
theorem measurableSet_goodSpacingEvent (L R r C : ℝ) (n T₀ : ℕ) [NeZero n] :
    MeasurableSet (goodSpacingEvent L R r C n T₀) := by
  let ℓ := (n - 1) / 2
  let K := Nat.floor (L * (n : ℝ) * r / (2 * C))
  let E_med : Set (Fin n → ℝ) := {X | leftMedian X ∈ Set.Icc (-R - r / 2) (R + r / 2)}
  let E_R (κ : ℕ) : Set (Fin n → ℝ) :=
    if hR : ℓ + κ < n then
      {X | TauCeti.orderStatistic ⟨ℓ + κ, hR⟩ X - leftMedian X ≤ (κ : ℝ) * C / (L * (n : ℝ))}
    else Set.univ
  let E_L (κ : ℕ) : Set (Fin n → ℝ) :=
    if _hL : κ ≤ ℓ then
      {X | leftMedian X -
          TauCeti.orderStatistic ⟨ℓ - κ, by have := NeZero.pos n; omega⟩ X ≤
        (κ : ℝ) * C / (L * (n : ℝ))}
    else Set.univ
  have heq : goodSpacingEvent L R r C n T₀ =
      E_med ∩ ⋂ κ ∈ Finset.Icc (max 1 T₀) K, (E_R κ ∩ E_L κ) := by
    ext X
    rw [mem_goodSpacingEvent_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Icc, E_med, E_R, E_L]
    constructor
    · rintro ⟨hm, hsp⟩
      refine ⟨hm, fun κ ⟨hM, hK⟩ ↦ ?_⟩
      have hκ_le : (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C) := by
        by_cases hx : 0 ≤ L * (n : ℝ) * r / (2 * C)
        · exact (Nat.le_floor_iff hx).mp hK
        · have hK0 : K = 0 := Nat.floor_of_nonpos (not_le.mp hx).le
          omega
      obtain ⟨hR_bd, hL_bd⟩ := hsp κ hM hκ_le
      refine ⟨?_, ?_⟩
      · split_ifs with hR
        · exact hR_bd hR
        · exact Set.mem_univ _
      · split_ifs with hL
        · exact hL_bd hL
        · exact Set.mem_univ _
    · rintro ⟨hm, hsp⟩
      refine ⟨hm, fun κ hM hκ_le ↦ ?_⟩
      have hx : 0 ≤ L * (n : ℝ) * r / (2 * C) :=
        le_trans (Nat.cast_nonneg κ) hκ_le
      have hK : κ ≤ K := (Nat.le_floor_iff hx).mpr hκ_le
      obtain ⟨hR_mem, hL_mem⟩ := hsp κ ⟨hM, hK⟩
      refine ⟨fun hR ↦ ?_, fun hL ↦ ?_⟩
      · dsimp only [E_R, ℓ] at hR_mem
        split_ifs at hR_mem
        exact hR_mem
      · dsimp only [E_L, ℓ] at hL_mem
        split_ifs at hL_mem
        exact hL_mem
  rw [heq]
  refine (measurableSet_Icc.preimage measurable_leftMedian).inter ?_
  refine Finset.measurableSet_biInter (Finset.Icc (max 1 T₀) K) fun κ _ ↦ ?_
  refine MeasurableSet.inter ?_ ?_
  · dsimp [E_R]
    split_ifs with hR
    · exact measurableSet_le
        ((TauCeti.measurable_orderStatistic ⟨ℓ + κ, hR⟩).sub measurable_leftMedian) measurable_const
    · exact MeasurableSet.univ
  · dsimp [E_L]
    split_ifs with hL
    · exact measurableSet_le
        (measurable_leftMedian.sub (TauCeti.measurable_orderStatistic _)) measurable_const
    · exact MeasurableSet.univ

/-- At `T₀ = 0`, `goodSpacingEvent` equals `repTypicalSet`. -/
theorem goodSpacingEvent_zero (L R r C : ℝ) (n : ℕ) [NeZero n] :
    goodSpacingEvent L R r C n 0 = repTypicalSet L R r C n := by
  ext X
  simp [mem_goodSpacingEvent_iff, mem_repTypicalSet_iff]

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

private lemma map_pi_quantile_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (n : ℕ) :
    Measure.map (fun U : Fin n → ℝ ↦ fun i ↦ μ.quantile (U i))
        (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) =
      Measure.pi fun _ : Fin n ↦ μ := by
  have hmap1 : (TauCeti.Probability.uniformMeasure 0 1).map μ.quantile = μ := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioo, Measure.map_quantile_volume_Ioo μ]
  have hmeas : ∀ _ : Fin n, AEMeasurable μ.quantile (TauCeti.Probability.uniformMeasure 0 1) :=
    fun _ ↦ (Measure.measurable_quantile μ).aemeasurable
  have _ : ∀ _ : Fin n,
      SigmaFinite ((TauCeti.Probability.uniformMeasure 0 1).map μ.quantile) := by
    intro _
    rw [hmap1]
    infer_instance
  rw [Measure.pi_map_pi hmeas]
  simp only [hmap1]

private lemma ae_mem_Ioo_pi_uniform (n : ℕ) :
    ∀ᵐ U ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1),
      ∀ i : Fin n, U i ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) i
  have hae : ∀ᵐ x ∂(TauCeti.Probability.uniformMeasure 0 1), x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  exact hmp.quasiMeasurePreserving.ae hae

private lemma cdf_leftMedian_quantile {L R r : ℝ} {μ : Measure ℝ} {n : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) {U : Fin n → ℝ} (hU : ∀ i, U i ∈ Set.Ioo (0 : ℝ) 1)
    (hm : |leftMedian (fun i ↦ μ.quantile (U i)) - popMedian μ| ≤ r / 2) :
    ProbabilityTheory.cdf μ (leftMedian (fun i ↦ μ.quantile (U i))) = leftMedian U := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  let X : Fin n → ℝ := fun i ↦ μ.quantile (U i)
  have hmed_eq : leftMedian X = μ.quantile (leftMedian U) :=
    leftMedian_comp_of_monotoneOn (Measure.monotoneOn_quantile μ) hU
  have huℓ : leftMedian U ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [leftMedian_def, TauCeti.orderStatistic_def]
    exact hU _
  have hm_abs := abs_le.mp hm
  have hm_mem : leftMedian X ∈ Set.Icc (popMedian μ - r) (popMedian μ + r) :=
    ⟨by linarith [hμ.r_pos], by linarith [hμ.r_pos]⟩
  have hsing : μ {leftMedian X} = 0 := hμ.measure_singleton_eq_zero_of_mem hm_mem
  rw [hmed_eq] at hsing ⊢
  exact Measure.cdf_quantile' μ huℓ.1 huℓ.2 hsing

private lemma spacing_delta_le_half {L r C : ℝ} {n κ : ℕ} [NeZero n]
    (hL : 0 < L) (hC : 0 < C) (hκK : (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C)) :
    (κ : ℝ) * C / (L * (n : ℝ)) ≤ r / 2 := by
  have hLn_pos : 0 < L * (n : ℝ) := mul_pos hL (Nat.cast_pos.mpr (NeZero.pos n))
  have h2C_pos : 0 < 2 * C := by linarith
  have hκ2C : (κ : ℝ) * (2 * C) ≤ L * (n : ℝ) * r := (le_div_iff₀ h2C_pos).mp hκK
  rw [div_le_div_iff₀ hLn_pos zero_lt_two]
  linarith

private lemma quantile_right_spacing_ge {L R r C : ℝ} {μ : Measure ℝ} {n : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) (hC : 0 < C) {U : Fin n → ℝ}
    (hU : ∀ i, U i ∈ Set.Ioo (0 : ℝ) 1)
    (hm : |leftMedian (fun i ↦ μ.quantile (U i)) - popMedian μ| ≤ r / 2)
    {κ : ℕ} (hκK : (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C))
    (hR : (n - 1) / 2 + κ < n)
    (hgap : (κ : ℝ) * C / (L * (n : ℝ)) <
      TauCeti.orderStatistic ⟨(n - 1) / 2 + κ, hR⟩ (fun i ↦ μ.quantile (U i)) -
        leftMedian (fun i ↦ μ.quantile (U i))) :
    C * ((((n - 1) / 2 + κ) - (n - 1) / 2 : ℕ) : ℝ) / (n : ℝ) ≤
      TauCeti.orderStatistic ⟨(n - 1) / 2 + κ, hR⟩ U -
        TauCeti.orderStatistic
          ⟨(n - 1) / 2, Nat.div_lt_of_lt_mul (by have := NeZero.pos n; omega)⟩ U := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  let X : Fin n → ℝ := fun i ↦ μ.quantile (U i)
  have hord_eq : TauCeti.orderStatistic ⟨(n - 1) / 2 + κ, hR⟩ X =
      μ.quantile (TauCeti.orderStatistic ⟨(n - 1) / 2 + κ, hR⟩ U) :=
    TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile (Measure.monotoneOn_quantile μ) hU
      ⟨(n - 1) / 2 + κ, hR⟩
  have huR : TauCeti.orderStatistic ⟨(n - 1) / 2 + κ, hR⟩ U ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [TauCeti.orderStatistic_def]
    exact hU _
  have hm_abs := abs_le.mp hm
  have hm_mem : leftMedian X ∈ Set.Icc (popMedian μ - r) (popMedian μ + r) :=
    ⟨by linarith [hμ.r_pos], by linarith [hμ.r_pos]⟩
  have hcdf_med := cdf_leftMedian_quantile hμ hU hm
  let δ : ℝ := (κ : ℝ) * C / (L * (n : ℝ))
  have hδ0 : 0 ≤ δ := div_nonneg (mul_nonneg (Nat.cast_nonneg κ) hC.le)
    (mul_nonneg hμ.L_pos.le (Nat.cast_nonneg n))
  have hδ_le : δ ≤ r / 2 := spacing_delta_le_half hμ.L_pos hC hκK
  let b : ℝ := leftMedian X + δ
  have hb_mem : b ∈ Set.Icc (popMedian μ - r) (popMedian μ + r) :=
    ⟨by linarith, by linarith⟩
  have hlt_b : b < μ.quantile (TauCeti.orderStatistic ⟨(n - 1) / 2 + κ, hR⟩ U) := by
    dsimp [b, δ]
    rw [← hord_eq]
    linarith
  have hcdf_b : ProbabilityTheory.cdf μ b < TauCeti.orderStatistic ⟨(n - 1) / 2 + κ, hR⟩ U :=
    (Measure.lt_quantile_iff μ huR.1 huR.2).mp hlt_b
  have hinc := hμ.cdf_sub_cdf_ge hm_mem.1 hb_mem.2 (le_add_of_nonneg_right hδ0)
  have hLδ : L * (b - leftMedian X) =
      C * ((((n - 1) / 2 + κ) - (n - 1) / 2 : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.add_sub_cancel_left]
    dsimp [b, δ]
    have hLne : L ≠ 0 := hμ.L_pos.ne'
    field_simp [hLne]
    ring
  rw [← leftMedian_def U]
  linarith

private lemma quantile_left_spacing_ge {L R r C : ℝ} {μ : Measure ℝ} {n : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) (hC : 0 < C) {U : Fin n → ℝ}
    (hU : ∀ i, U i ∈ Set.Ioo (0 : ℝ) 1)
    (hm : |leftMedian (fun i ↦ μ.quantile (U i)) - popMedian μ| ≤ r / 2)
    {κ : ℕ} (hκK : (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C))
    (hL : κ ≤ (n - 1) / 2)
    (hgap : (κ : ℝ) * C / (L * (n : ℝ)) <
      leftMedian (fun i ↦ μ.quantile (U i)) -
        TauCeti.orderStatistic
          ⟨(n - 1) / 2 - κ, by have := NeZero.pos n; omega⟩
          (fun i ↦ μ.quantile (U i))) :
    C * (((n - 1) / 2 - ((n - 1) / 2 - κ) : ℕ) : ℝ) / (n : ℝ) ≤
      TauCeti.orderStatistic
          ⟨(n - 1) / 2, Nat.div_lt_of_lt_mul (by have := NeZero.pos n; omega)⟩ U -
        TauCeti.orderStatistic
          ⟨(n - 1) / 2 - κ, by have := NeZero.pos n; omega⟩ U := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  let X : Fin n → ℝ := fun i ↦ μ.quantile (U i)
  have hℓκ : (n - 1) / 2 - κ < n := by have := NeZero.pos n; omega
  have hord_eq : TauCeti.orderStatistic ⟨(n - 1) / 2 - κ, hℓκ⟩ X =
      μ.quantile (TauCeti.orderStatistic ⟨(n - 1) / 2 - κ, hℓκ⟩ U) :=
    TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile (Measure.monotoneOn_quantile μ) hU
      ⟨(n - 1) / 2 - κ, hℓκ⟩
  have huL : TauCeti.orderStatistic ⟨(n - 1) / 2 - κ, hℓκ⟩ U ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [TauCeti.orderStatistic_def]
    exact hU _
  have hm_abs := abs_le.mp hm
  have hm_mem : leftMedian X ∈ Set.Icc (popMedian μ - r) (popMedian μ + r) :=
    ⟨by linarith [hμ.r_pos], by linarith [hμ.r_pos]⟩
  have hcdf_med := cdf_leftMedian_quantile hμ hU hm
  let δ : ℝ := (κ : ℝ) * C / (L * (n : ℝ))
  have hδ0 : 0 ≤ δ := div_nonneg (mul_nonneg (Nat.cast_nonneg κ) hC.le)
    (mul_nonneg hμ.L_pos.le (Nat.cast_nonneg n))
  have hδ_le : δ ≤ r / 2 := spacing_delta_le_half hμ.L_pos hC hκK
  let a : ℝ := leftMedian X - δ
  have ha_mem : a ∈ Set.Icc (popMedian μ - r) (popMedian μ + r) :=
    ⟨by linarith, by linarith⟩
  have hle_a : μ.quantile (TauCeti.orderStatistic ⟨(n - 1) / 2 - κ, hℓκ⟩ U) ≤ a := by
    dsimp [a, δ]
    rw [← hord_eq]
    linarith
  have hcdf_a : TauCeti.orderStatistic ⟨(n - 1) / 2 - κ, hℓκ⟩ U ≤ ProbabilityTheory.cdf μ a :=
    (Measure.quantile_le_iff μ huL.1 huL.2).mp hle_a
  have hinc := hμ.cdf_sub_cdf_ge ha_mem.1 hm_mem.2 (sub_le_self _ hδ0)
  have hLδ : L * (leftMedian X - a) =
      C * (((n - 1) / 2 - ((n - 1) / 2 - κ) : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.sub_sub_self hL]
    dsimp [a, δ]
    have hLne : L ≠ 0 := hμ.L_pos.ne'
    field_simp [hLne]
    ring
  rw [← leftMedian_def U]
  linarith

private lemma sum_exp_Icc_le {C : ℝ} (hC : 4 ≤ C) (M K : ℕ) :
    ∑ κ ∈ Finset.Icc M K, Real.exp (-((C - 1) ^ 2 / (2 * C)) * (κ : ℝ)) ≤
      2 * Real.exp (-((C - 1) ^ 2 / (2 * C)) * (M : ℝ)) := by
  let lam : ℝ := (C - 1) ^ 2 / (2 * C)
  let rho : ℝ := Real.exp (-lam)
  have hC0 : 0 < 2 * C := by linarith
  have hlam_ge : 1 ≤ lam := by
    dsimp [lam]
    rw [le_div_iff₀ hC0]
    nlinarith
  have hrho_le : rho ≤ 1 / 2 := by
    have h2_lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp_inv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) h2_lt.le)
    have hle1 : rho ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at hle1
    exact le_trans hle1 hexp_inv
  have hrho0 : 0 ≤ rho := (Real.exp_pos _).le
  have hrho_ne1 : rho ≠ 1 := ne_of_lt (lt_of_le_of_lt hrho_le (by norm_num))
  have hpow : ∀ κ : ℕ, Real.exp (-lam * (κ : ℝ)) = rho ^ κ := fun κ ↦ by
    dsimp [rho]
    rw [mul_comm, Real.exp_nat_mul]
  change ∑ κ ∈ Finset.Icc M K, Real.exp (-lam * (κ : ℝ)) ≤ 2 * Real.exp (-lam * (M : ℝ))
  simp_rw [hpow]
  by_cases hMK : M ≤ K
  · rw [← Finset.Ico_succ_right_eq_Icc]
    change ∑ x ∈ Finset.Ico M (K + 1), rho ^ x ≤ 2 * rho ^ M
    rw [Finset.sum_Ico_eq_sum_range]
    have hshift : ∑ j ∈ Finset.range (K + 1 - M), rho ^ (M + j) =
        rho ^ M * ∑ j ∈ Finset.range (K + 1 - M), rho ^ j := by
      simp_rw [pow_add, ← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.range (K + 1 - M), rho ^ j ≤ 2 := by
      rw [geom_sum_eq hrho_ne1]
      have hsub_pos : 0 < 1 - rho := by linarith
      have hnum : 1 - rho ^ (K + 1 - M) ≤ 1 := by
        linarith [pow_nonneg hrho0 (K + 1 - M)]
      have heq : (rho ^ (K + 1 - M) - 1) / (rho - 1) =
          (1 - rho ^ (K + 1 - M)) / (1 - rho) := by
        field_simp [hsub_pos.ne', sub_ne_zero.mpr hrho_ne1]
        ring
      rw [heq, div_le_iff₀ hsub_pos]
      linarith
    rw [hshift]
    nlinarith [pow_nonneg hrho0 M]
  · have hemp : Finset.Icc M K = ∅ := Finset.Icc_eq_empty hMK
    rw [hemp, Finset.sum_empty]
    positivity

/-- High-probability concentration bound for `goodSpacingEvent` under an `(L, R, r)`-admissible
distribution when `4 ≤ C`. -/
theorem measureReal_compl_goodSpacingEvent_le {L R r C : ℝ} {μ : Measure ℝ} {n T₀ : ℕ}
    [NeZero n] (hμ : IsAdmissibleDist L R r μ) (hC : 4 ≤ C) :
    (Measure.pi fun _ : Fin n ↦ μ).real (goodSpacingEvent L R r C n T₀)ᶜ ≤
      2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) +
        4 * Real.exp (-((C - 1) ^ 2 / (2 * C)) * ((max 1 T₀ : ℕ) : ℝ)) := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let P₀ : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  have _ : IsProbabilityMeasure P := inferInstance
  have _ : IsProbabilityMeasure P₀ := inferInstance
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun U i ↦ μ.quantile (U i)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦ (Measure.measurable_quantile μ).comp (measurable_pi_apply i)
  have hP_map : P₀.map φ = P := map_pi_quantile_eq n
  have hcompl_meas : MeasurableSet (goodSpacingEvent L R r C n T₀)ᶜ :=
    (measurableSet_goodSpacingEvent L R r C n T₀).compl
  have hP_pre : P.real (goodSpacingEvent L R r C n T₀)ᶜ =
      P₀.real (φ ⁻¹' (goodSpacingEvent L R r C n T₀)ᶜ) := by
    rw [← hP_map, map_measureReal_apply hφ_meas hcompl_meas]
  let E₀ : Set (Fin n → ℝ) := {X | r / 2 ≤ |leftMedian X - popMedian μ|}
  let M : ℕ := max 1 T₀
  let K : ℕ := Nat.floor (L * (n : ℝ) * r / (2 * C))
  let ℓ : ℕ := (n - 1) / 2
  have hℓ : ℓ < n := Nat.div_lt_of_lt_mul (by have := NeZero.pos n; omega)
  let R₀ (κ : ℕ) : Set (Fin n → ℝ) :=
    {U | ∃ hR : ℓ + κ < n, C * (((ℓ + κ) - ℓ : ℕ) : ℝ) / (n : ℝ) ≤
      TauCeti.orderStatistic ⟨ℓ + κ, hR⟩ U - TauCeti.orderStatistic ⟨ℓ, hℓ⟩ U}
  let L₀ (κ : ℕ) : Set (Fin n → ℝ) :=
    {U | ∃ _hL : κ ≤ ℓ, C * ((ℓ - (ℓ - κ) : ℕ) : ℝ) / (n : ℝ) ≤
      TauCeti.orderStatistic ⟨ℓ, hℓ⟩ U -
        TauCeti.orderStatistic ⟨ℓ - κ, by have := NeZero.pos n; omega⟩ U}
  have hae : φ ⁻¹' (goodSpacingEvent L R r C n T₀)ᶜ ≤ᵐ[P₀]
      (φ ⁻¹' E₀) ∪ (⋃ κ ∈ Finset.Icc M K, (R₀ κ ∪ L₀ κ)) := by
    filter_upwards [ae_mem_Ioo_pi_uniform n] with U hU hmem
    by_cases hE₀ : φ U ∈ E₀
    · exact Or.inl hE₀
    · refine Or.inr ?_
      have hmed_lt : |leftMedian (φ U) - popMedian μ| < r / 2 := not_le.mp hE₀
      have hmed_Icc : leftMedian (φ U) ∈ Set.Icc (-R - r / 2) (R + r / 2) := by
        have hm := hμ.med_mem
        have habs := abs_lt.mp hmed_lt
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [Set.mem_preimage, Set.mem_compl_iff, mem_goodSpacingEvent_iff] at hmem
      push Not at hmem
      obtain ⟨κ, hM, hκ_le, hfail⟩ := hmem hmed_Icc
      have hx : 0 ≤ L * (n : ℝ) * r / (2 * C) :=
        le_trans (Nat.cast_nonneg κ) hκ_le
      have hK : κ ≤ K := (Nat.le_floor_iff hx).mpr hκ_le
      refine Set.mem_iUnion₂.mpr ⟨κ, Finset.mem_Icc.mpr ⟨hM, hK⟩, ?_⟩
      by_cases hR_fail : ∃ hR : ℓ + κ < n,
          (κ : ℝ) * C / (L * (n : ℝ)) <
            TauCeti.orderStatistic ⟨ℓ + κ, hR⟩ (φ U) - leftMedian (φ U)
      · obtain ⟨hR, hgap⟩ := hR_fail
        exact Or.inl ⟨hR, quantile_right_spacing_ge hμ (by linarith) hU hmed_lt.le hκ_le hR hgap⟩
      · push Not at hR_fail
        obtain ⟨hL, hgap⟩ := hfail hR_fail
        exact Or.inr ⟨hL, quantile_left_spacing_ge hμ (by linarith) hU hmed_lt.le hκ_le hL hgap⟩
  have hP₀_le : P₀.real (φ ⁻¹' (goodSpacingEvent L R r C n T₀)ᶜ) ≤
      P₀.real (φ ⁻¹' E₀) + P₀.real (⋃ κ ∈ Finset.Icc M K, (R₀ κ ∪ L₀ κ)) := by
    have hmono : P₀.real (φ ⁻¹' (goodSpacingEvent L R r C n T₀)ᶜ) ≤
        P₀.real ((φ ⁻¹' E₀) ∪ (⋃ κ ∈ Finset.Icc M K, (R₀ κ ∪ L₀ κ))) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
    exact hmono.trans (measureReal_union_le _ _)
  have hP₀_E₀ : P₀.real (φ ⁻¹' E₀) ≤ 2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) := by
    have hE₀_meas : MeasurableSet E₀ :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (measurable_leftMedian.sub measurable_const))
    have hpre_eq : P₀.real (φ ⁻¹' E₀) = P.real E₀ := by
      rw [← hP_map, map_measureReal_apply hφ_meas hE₀_meas]
    rw [hpre_eq]
    exact leftMedian_concentration_half hμ
  let Ucoord : Fin n → (Fin n → ℝ) → ℝ := fun k U ↦ U k
  have hindep : iIndepFun Ucoord P₀ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ k : Fin n, HasLaw (Ucoord k) (TauCeti.Probability.uniformMeasure 0 1) P₀ :=
    fun k ↦
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) k).hasLaw
  have hR₀_le : ∀ κ ∈ Finset.Icc M K,
      P₀.real (R₀ κ) ≤ Real.exp (-((C - 1) ^ 2 / (2 * C)) * (κ : ℝ)) := by
    intro κ hκ
    have hκ1 : 1 ≤ κ := le_trans (le_max_left 1 T₀) (Finset.mem_Icc.mp hκ).1
    by_cases hR : ℓ + κ < n
    · have hset : R₀ κ = {U | C * (κ : ℝ) / (n : ℝ) ≤
          TauCeti.orderStatistic ⟨ℓ + κ, hR⟩ (fun k ↦ Ucoord k U) -
            TauCeti.orderStatistic ⟨ℓ, hℓ⟩ (fun k ↦ Ucoord k U)} := by
        ext U
        simp only [R₀, Set.mem_ofPred_eq, Ucoord, Nat.add_sub_cancel_left]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hR, h⟩⟩
      rw [hset]
      have hch := PaperLib.ProbabilityTheory.uniform_orderStat_diff_ge_le_exp (i := ℓ) (j := ℓ + κ)
        (by omega) hR hindep hlaw (by linarith : 1 ≤ C)
      rwa [Nat.add_sub_cancel_left] at hch
    · have hemp : R₀ κ = ∅ := by
        ext U
        simp [R₀, hR]
      rw [hemp, measureReal_empty]
      exact (Real.exp_pos _).le
  have hL₀_le : ∀ κ ∈ Finset.Icc M K,
      P₀.real (L₀ κ) ≤ Real.exp (-((C - 1) ^ 2 / (2 * C)) * (κ : ℝ)) := by
    intro κ hκ
    have hκ1 : 1 ≤ κ := le_trans (le_max_left 1 T₀) (Finset.mem_Icc.mp hκ).1
    by_cases hL : κ ≤ ℓ
    · have hset : L₀ κ = {U | C * (κ : ℝ) / (n : ℝ) ≤
          TauCeti.orderStatistic ⟨ℓ, hℓ⟩ (fun k ↦ Ucoord k U) -
            TauCeti.orderStatistic ⟨ℓ - κ, by have := NeZero.pos n; omega⟩
              (fun k ↦ Ucoord k U)} := by
        ext U
        simp only [L₀, Set.mem_ofPred_eq, Ucoord, Nat.sub_sub_self hL]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hL, h⟩⟩
      rw [hset]
      have hch := PaperLib.ProbabilityTheory.uniform_orderStat_diff_ge_le_exp (i := ℓ - κ) (j := ℓ)
        (by omega) hℓ hindep hlaw (by linarith : 1 ≤ C)
      rwa [Nat.sub_sub_self hL] at hch
    · have hemp : L₀ κ = ∅ := by
        ext U
        simp [L₀, hL]
      rw [hemp, measureReal_empty]
      exact (Real.exp_pos _).le
  have hU_le : P₀.real (⋃ κ ∈ Finset.Icc M K, (R₀ κ ∪ L₀ κ)) ≤
      4 * Real.exp (-((C - 1) ^ 2 / (2 * C)) * (M : ℝ)) := by
    refine (measureReal_biUnion_finset_le (Finset.Icc M K) fun κ ↦ R₀ κ ∪ L₀ κ).trans ?_
    have hterm : ∑ κ ∈ Finset.Icc M K, P₀.real (R₀ κ ∪ L₀ κ) ≤
        ∑ κ ∈ Finset.Icc M K, 2 * Real.exp (-((C - 1) ^ 2 / (2 * C)) * (κ : ℝ)) := by
      refine Finset.sum_le_sum fun κ hκ ↦ ?_
      exact (measureReal_union_le _ _).trans (by linarith [hR₀_le κ hκ, hL₀_le κ hκ])
    refine hterm.trans ?_
    rw [← Finset.mul_sum]
    linarith [sum_exp_Icc_le hC M K]
  rw [hP_pre]
  linarith

end GoodSpacing

/-! ### Nearby Typical-Set Projection and Effective Sample Complexity -/

section TypicalSetConstruction

/-- Every sample vector in `goodSpacingEvent L R r C n T₀` lies within Hamming distance
`2 * (T₀ - 1)` of a vector `X' ∈ repTypicalSet L R r C n` having the same `leftMedian`, whenever
`0 < L` and `0 < C`. -/
theorem exists_repTypicalSet_of_goodSpacingEvent {L R r C : ℝ} {n T₀ : ℕ} [NeZero n]
    (hL : 0 < L) (hC : 0 < C) {X : Fin n → ℝ} (hX : X ∈ goodSpacingEvent L R r C n T₀) :
    ∃ X' ∈ repTypicalSet L R r C n,
      hammingDist X X' ≤ 2 * (T₀ - 1) ∧ leftMedian X' = leftMedian X := by
  let ℓ : ℕ := (n - 1) / 2
  have hℓ : ℓ < n := Nat.div_lt_of_lt_mul (by have := NeZero.pos n; omega)
  let K : ℕ := Nat.floor (L * (n : ℝ) * r / (2 * C))
  let t : ℕ := min (T₀ - 1) K
  let π : Equiv.Perm (Fin n) := Tuple.sort X
  let Y : Fin n → ℝ := fun j ↦
    if ℓ - t ≤ j.1 ∧ j.1 ≤ ℓ + t then leftMedian X else X (π j)
  let X' : Fin n → ℝ := Y ∘ π.symm
  have hX'π : X' ∘ π = Y := by
    ext j
    simp [X']
  have hX_med_val : X (π ⟨ℓ, hℓ⟩) = leftMedian X := by
    rw [leftMedian_def, TauCeti.orderStatistic_def]
  have hY_mono : Monotone Y := by
    intro j₁ j₂ hj
    have hj_val : j₁.1 ≤ j₂.1 := hj
    have hsort : Monotone (X ∘ π) := Tuple.monotone_sort X
    dsimp [Y]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have hj2_gt : ℓ < j₂.1 := by omega
      rw [← hX_med_val]
      exact hsort (Fin.mk_le_mk.mpr hj2_gt.le)
    · have hj1_lt : j₁.1 < ℓ := by omega
      rw [← hX_med_val]
      exact hsort (Fin.mk_le_mk.mpr hj1_lt.le)
    · exact hsort hj
  have hX'π_mono : Monotone (X' ∘ π) := by
    rw [hX'π]
    exact hY_mono
  have hsort_eq : X' ∘ Tuple.sort X' = Y := by
    have h1 := Tuple.unique_monotone (Tuple.monotone_sort X') hX'π_mono
    rwa [hX'π] at h1
  have hord_X' : ∀ j : Fin n, TauCeti.orderStatistic j X' = Y j := fun j ↦ by
    rw [TauCeti.orderStatistic_def]
    exact congrFun hsort_eq j
  have hmed_X' : leftMedian X' = leftMedian X := by
    rw [leftMedian_def, hord_X']
    dsimp [Y]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩ h]
  have hdist : hammingDist X X' ≤ 2 * (T₀ - 1) := by
    have hcard_eq : hammingDist X X' = #{j : Fin n | X (π j) ≠ Y j} := by
      rw [hammingDist]
      refine Finset.card_equiv π.symm fun i ↦ ?_
      simp [X']
    have hsub_fin : Finset.univ.filter (fun j : Fin n ↦ X (π j) ≠ Y j) ⊆
        Finset.univ.filter (fun j : Fin n ↦ j.1 ∈ Finset.Ico (ℓ - t) ℓ ∪ Finset.Ioc ℓ (ℓ + t)) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      have hne : X (π j) ≠ Y j := hj.2
      have hmem : ℓ - t ≤ j.1 ∧ j.1 ≤ ℓ + t := by
        by_contra hnot
        exact hne (by dsimp [Y]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot])
      have hne_ℓ : j.1 ≠ ℓ := by
        intro hval
        apply hne
        have hj_eq : j = ⟨ℓ, hℓ⟩ := Fin.ext hval
        dsimp [Y]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hj_eq, hX_med_val]
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
      omega
    have hcard_map :
        (Finset.univ.filter fun j : Fin n ↦
          j.1 ∈ Finset.Ico (ℓ - t) ℓ ∪ Finset.Ioc ℓ (ℓ + t)).card ≤
          (Finset.Ico (ℓ - t) ℓ ∪ Finset.Ioc ℓ (ℓ + t)).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        fun j₁ _ j₂ _ h ↦ Fin.ext h
    have hcard_union : (Finset.Ico (ℓ - t) ℓ ∪ Finset.Ioc ℓ (ℓ + t)).card ≤ 2 * t := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Nat.card_Ico, Nat.card_Ioc]
      omega
    rw [hcard_eq]
    exact (Finset.card_le_card hsub_fin).trans
      (hcard_map.trans (hcard_union.trans (Nat.mul_le_mul_left 2 (min_le_left _ _))))
  rw [mem_goodSpacingEvent_iff] at hX
  refine ⟨X', mem_repTypicalSet_iff.mpr ⟨?_, ?_⟩, hdist, hmed_X'⟩
  · rw [hmed_X']
    exact hX.1
  · intro κ hκ1 hκ_le
    have hx : 0 ≤ L * (n : ℝ) * r / (2 * C) := le_trans (Nat.cast_nonneg κ) hκ_le
    have hκK : κ ≤ K := (Nat.le_floor_iff hx).mpr hκ_le
    by_cases hκt : κ ≤ t
    · have hnn : 0 ≤ (κ : ℝ) * C / (L * (n : ℝ)) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg κ) hC.le)
          (mul_nonneg hL.le (Nat.cast_nonneg n))
      refine ⟨fun hR ↦ ?_, fun hL_idx ↦ ?_⟩
      · rw [hord_X', hmed_X']
        dsimp [Y]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h, sub_self]
        exact hnn
      · rw [hord_X', hmed_X']
        dsimp [Y]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h, sub_self]
        exact hnn
    · have ht_lt : t < κ := not_le.mp hκt
      have ht_eq : t = T₀ - 1 := by
        by_contra hne
        have htK : t = K := (min_choice (T₀ - 1) K).resolve_left hne
        omega
      have hM : max 1 T₀ ≤ κ := by omega
      obtain ⟨hR_bd, hL_bd⟩ := hX.2 κ hM hκ_le
      refine ⟨fun hR ↦ ?_, fun hL_idx ↦ ?_⟩
      · rw [hord_X', hmed_X']
        dsimp [Y]
        rw [ite_eq_right_iff.mpr fun h ↦ by dsimp [ℓ] at h; omega]
        have hbd := hR_bd hR
        rw [TauCeti.orderStatistic_def] at hbd
        exact hbd
      · rw [hord_X', hmed_X']
        dsimp [Y]
        rw [ite_eq_right_iff.mpr fun h ↦ by dsimp [ℓ] at h; omega]
        have hbd := hL_bd hL_idx
        rw [TauCeti.orderStatistic_def] at hbd
        exact hbd

/-- Probability lower bound for the existence of a point `X' ∈ repTypicalSet` within Hamming
distance `2 * (T₀ - 1)` of an i.i.d. sample `X` and sharing `leftMedian X' = leftMedian X`. -/
theorem typical_set_median_prob {L R r C : ℝ} {μ : Measure ℝ} {n T₀ : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) (hC : 4 ≤ C) :
    1 - (2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) +
        4 * Real.exp (-((C - 1) ^ 2 / (2 * C)) * ((max 1 T₀ : ℕ) : ℝ))) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → ℝ | ∃ X' ∈ repTypicalSet L R r C n,
          hammingDist X X' ≤ 2 * (T₀ - 1) ∧ leftMedian X' = leftMedian X} := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have _ : IsProbabilityMeasure P := inferInstance
  have htail := measureReal_compl_goodSpacingEvent_le (n := n) (T₀ := T₀) hμ hC
  rw [probReal_compl_eq_one_sub (measurableSet_goodSpacingEvent L R r C n T₀)] at htail
  have hsub : goodSpacingEvent L R r C n T₀ ⊆
      {X : Fin n → ℝ | ∃ X' ∈ repTypicalSet L R r C n,
        hammingDist X X' ≤ 2 * (T₀ - 1) ∧ leftMedian X' = leftMedian X} :=
    fun _ hX ↦ exists_repTypicalSet_of_goodSpacingEvent hμ.L_pos (by linarith) hX
  have hmono : P.real (goodSpacingEvent L R r C n T₀) ≤
      P.real {X : Fin n → ℝ | ∃ X' ∈ repTypicalSet L R r C n,
        hammingDist X X' ≤ 2 * (T₀ - 1) ∧ leftMedian X' = leftMedian X} :=
    measureReal_mono hsub
  linarith

/-- Direct probability lower bound for `repTypicalSet` (`T₀ = 0`). -/
theorem prob_repTypicalSet_ge {L R r C : ℝ} {μ : Measure ℝ} {n : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) (hC : 4 ≤ C) :
    1 - (2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) +
        4 * Real.exp (-((C - 1) ^ 2 / (2 * C)))) ≤
      (Measure.pi fun _ : Fin n ↦ μ).real (repTypicalSet L R r C n) := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have _ : IsProbabilityMeasure P := inferInstance
  have htail := measureReal_compl_goodSpacingEvent_le (n := n) (T₀ := 0) hμ hC
  rw [goodSpacingEvent_zero] at htail
  have hmeas : MeasurableSet (repTypicalSet L R r C n) := by
    rw [← goodSpacingEvent_zero]
    exact measurableSet_goodSpacingEvent L R r C n 0
  rw [probReal_compl_eq_one_sub hmeas] at htail
  simp only [max_eq_left (Nat.zero_le 1), Nat.cast_one, mul_one] at htail
  linarith

/-- Effective high-probability proximity to `repTypicalSet`: for any `C ≥ 4` and `β ∈ (0, 1)`,
when `n ≥ 2 * log (4 / β) / (L^2 * r^2)` (`n ≥ 1`), with probability at least `1 - β` an i.i.d.
sample `X` lies within Hamming distance `(4 * C / (C - 1)^2) * log (8 / β)` of some
`X' ∈ repTypicalSet` with `leftMedian X' = leftMedian X`. -/
theorem typical_set_median_effective {L R r C β : ℝ} {μ : Measure ℝ} {n : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) (hC : 4 ≤ C) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hn : 2 * Real.log (4 / β) / (L ^ 2 * r ^ 2) ≤ (n : ℝ)) :
    1 - β ≤
      (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → ℝ | ∃ X' ∈ repTypicalSet L R r C n,
          (hammingDist X X' : ℝ) ≤ (4 * C / (C - 1) ^ 2) * Real.log (8 / β) ∧
          leftMedian X' = leftMedian X} := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have _ : IsProbabilityMeasure P := inferInstance
  let lam : ℝ := (C - 1) ^ 2 / (2 * C)
  have hC1 : 0 < C - 1 := by linarith
  have hC0 : 0 < C := by linarith
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have h8β : 1 < 8 / β := by
    rw [one_lt_div hβ0]
    linarith
  have hlog8 : 0 < Real.log (8 / β) := Real.log_pos h8β
  let x : ℝ := Real.log (8 / β) / lam
  have hx_pos : 0 < x := div_pos hlog8 hlam_pos
  let T₀ : ℕ := Nat.ceil x
  have hT₀_pos : 1 ≤ T₀ := Nat.ceil_pos.mpr hx_pos
  have hmax : max 1 T₀ = T₀ := max_eq_right hT₀_pos
  have hT₀_ge : x ≤ (T₀ : ℝ) := Nat.le_ceil x
  have hT₀_lt : (T₀ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hT₀_sub : ((T₀ - 1 : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_sub hT₀_pos, Nat.cast_one]
    linarith
  have hprob := typical_set_median_prob (n := n) (T₀ := T₀) hμ hC
  have hsub :
      {X : Fin n → ℝ | ∃ X' ∈ repTypicalSet L R r C n,
        hammingDist X X' ≤ 2 * (T₀ - 1) ∧ leftMedian X' = leftMedian X} ⊆
      {X : Fin n → ℝ | ∃ X' ∈ repTypicalSet L R r C n,
        (hammingDist X X' : ℝ) ≤ (4 * C / (C - 1) ^ 2) * Real.log (8 / β) ∧
        leftMedian X' = leftMedian X} := by
    rintro X ⟨X', hX'mem, hdist, hmed⟩
    refine ⟨X', hX'mem, ?_, hmed⟩
    have hdistR : (hammingDist X X' : ℝ) ≤ 2 * ((T₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hdist
    have h2x : 2 * x = (4 * C / (C - 1) ^ 2) * Real.log (8 / β) := by
      dsimp [x, lam]
      field_simp [hC1.ne', hC0.ne']
      ring
    linarith
  have hmono :
      P.real {X : Fin n → ℝ | ∃ X' ∈ repTypicalSet L R r C n,
        hammingDist X X' ≤ 2 * (T₀ - 1) ∧ leftMedian X' = leftMedian X} ≤
      P.real {X : Fin n → ℝ | ∃ X' ∈ repTypicalSet L R r C n,
        (hammingDist X X' : ℝ) ≤ (4 * C / (C - 1) ^ 2) * Real.log (8 / β) ∧
        leftMedian X' = leftMedian X} :=
    measureReal_mono hsub
  have hterm1 : 2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) ≤ β / 2 := by
    have hLr_pos : 0 < L ^ 2 * r ^ 2 := mul_pos (sq_pos_of_pos hμ.L_pos) (sq_pos_of_pos hμ.r_pos)
    have hmul : 2 * Real.log (4 / β) ≤ (n : ℝ) * (L ^ 2 * r ^ 2) := (div_le_iff₀ hLr_pos).mp hn
    have harg : -((n : ℝ) * L ^ 2 * r ^ 2 / 2) ≤ Real.log (β / 4) := by
      rw [Real.log_div hβ0.ne' (by norm_num : (4 : ℝ) ≠ 0),
        ← neg_sub (Real.log 4) (Real.log β), ← Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hβ0.ne']
      linarith
    have hexp : Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) ≤ β / 4 := by
      calc Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2))
          ≤ Real.exp (Real.log (β / 4)) := Real.exp_le_exp.mpr harg
        _ = β / 4 := Real.exp_log (by positivity)
    linarith
  have hterm2 : 4 * Real.exp (-((C - 1) ^ 2 / (2 * C)) * ((max 1 T₀ : ℕ) : ℝ)) ≤ β / 2 := by
    rw [hmax]
    have hmul : Real.log (8 / β) ≤ lam * (T₀ : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hT₀_ge hlam_pos.le
      rwa [show lam * x = Real.log (8 / β) from mul_div_cancel₀ _ hlam_pos.ne'] at h
    have harg : -((C - 1) ^ 2 / (2 * C)) * (T₀ : ℝ) ≤ Real.log (β / 8) := by
      rw [Real.log_div hβ0.ne' (by norm_num : (8 : ℝ) ≠ 0),
        ← neg_sub (Real.log 8) (Real.log β), ← Real.log_div (by norm_num : (8 : ℝ) ≠ 0) hβ0.ne']
      change -lam * (T₀ : ℝ) ≤ -Real.log (8 / β)
      linarith
    have hexp : Real.exp (-((C - 1) ^ 2 / (2 * C)) * (T₀ : ℝ)) ≤ β / 8 := by
      calc Real.exp (-((C - 1) ^ 2 / (2 * C)) * (T₀ : ℝ))
          ≤ Real.exp (Real.log (β / 8)) := Real.exp_le_exp.mpr harg
        _ = β / 8 := Real.exp_log (by positivity)
    linarith
  linarith

end TypicalSetConstruction

end Papers.arxiv_2011_06202
