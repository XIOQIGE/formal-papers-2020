module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova, Milan Stehlík,
   "Distribution sensitive estimators of the index of regular variation based on ratios of order
   statistics", arXiv:2007.14842v1, https://arxiv.org/abs/2007.14842, DOI:
   https://doi.org/10.1063/5.0033940. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_14842.OrderStatLaws

import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Bivariate Uniform Order-Statistic Density and Law Transfer

This module proves the exact bivariate Lebesgue density of `(U_{(i, n)}, U_{(is, n)})` for
`n = i * (s + 1) - 1` i.i.d. `Uniform(0, 1)` random variables
(`lintegral_bivariate_uniform_orderStat`) and transfers i.i.d. order-statistic laws from
`Uniform(0, 1)` to any continuous strictly increasing quantile transform
(`lintegral_bivariate_quantile_orderStat`).

## Main declarations

* `Papers.arxiv_2007_14842.bivariateOrderStatPDF`,
  `Papers.arxiv_2007_14842.bivariateOrderStatPDF_nonneg`
* `Papers.arxiv_2007_14842.lintegral_bivariate_uniform_orderStat`
* `Papers.arxiv_2007_14842.lintegral_bivariate_quantile_orderStat`

## Source correspondence

Supports the exact finite-sample density derivations in Theorems 1 and 4(i) of `arXiv:2007.14842v1`
(`arXiv_AMITANS_2020_April.tex`, lines 79–87 and 161–165).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal Function NNReal

namespace Papers.arxiv_2007_14842

private lemma measurableSet_strictMono_Ioo (m : ℕ) (c d : ℝ) :
    MeasurableSet {y : Fin m → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d} := by
  have hpair : {y : Fin m → ℝ | StrictMono y} =
      ⋂ (a : Fin m), ⋂ (b : Fin m), ⋂ (_ : a < b), {y | y a < y b} := by
    ext y; simp [StrictMono]
  have hmeas_sm : MeasurableSet {y : Fin m → ℝ | StrictMono y} := by
    rw [hpair]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  have heq : {y : Fin m → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d} =
      {y : Fin m → ℝ | StrictMono y} ∩ Set.univ.pi fun _ ↦ Ioo c d := by
    ext y; simp
  rw [heq]
  exact hmeas_sm.inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

/-- Joint Lebesgue density on `0 < u < v < 1` of `(U_{(i, n)}, U_{(is, n)})` for `n = i*(s+1)-1`
i.i.d. `Uniform(0, 1)` random variables:
`n! / (((i - 1)!)^2 * (i * (s - 1) - 1)!) * u^{i - 1} * (v - u)^{i * (s - 1) - 1} *`
`(1 - v)^{i - 1}`. -/
def bivariateOrderStatPDF (i s : ℕ) (u v : ℝ) : ℝ :=
  ((sampleSize i s).factorial : ℝ) /
    ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ)) *
      u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1)

theorem bivariateOrderStatPDF_def (i s : ℕ) (u v : ℝ) :
    bivariateOrderStatPDF i s u v =
      ((sampleSize i s).factorial : ℝ) /
        ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ)) *
          u ^ (i - 1) * (v - u) ^ (i * (s - 1) - 1) * (1 - v) ^ (i - 1) := by
  unfold bivariateOrderStatPDF; rfl

theorem bivariateOrderStatPDF_nonneg (i s : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    0 ≤ bivariateOrderStatPDF i s u v := by
  rw [bivariateOrderStatPDF_def]
  have h1 : 0 ≤ u ^ (i - 1) := pow_nonneg hu _
  have h2 : 0 ≤ (v - u) ^ (i * (s - 1) - 1) := pow_nonneg (sub_nonneg.mpr huv) _
  have h3 : 0 ≤ (1 - v) ^ (i - 1) := pow_nonneg (sub_nonneg.mpr hv) _
  positivity

/-- Volume of the `m`-dimensional open simplex `{y : Fin m → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d}`
for `c ≤ d`: equals `ENNReal.ofReal ((d - c) ^ m / m!)`. -/
private lemma lintegral_strictMono_Ioo (m : ℕ) {c d : ℝ} (hcd : c ≤ d) :
    ∫⁻ y : Fin m → ℝ,
      ({y : Fin m → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d}.indicator 1 y) ∂volume =
      ENNReal.ofReal ((d - c) ^ m / (m.factorial : ℝ)) := by
  induction m generalizing c d with
  | zero =>
    have hset : {y : Fin 0 → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d} = univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨fun a _ _ ↦ absurd a.isLt (by omega), fun j ↦ absurd j.isLt (by omega)⟩
    rw [hset, indicator_univ]
    have huniv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1
      rw [Measure.pi_univ]
      simp
    change ∫⁻ _ : Fin 0 → ℝ, (1 : ℝ≥0∞) ∂volume = _
    rw [lintegral_one, huniv]
    simp
  | succ m ih =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmeas_set := measurableSet_strictMono_Ioo (m + 1) c d
    let e_succ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have heq_int :
        ∫⁻ b : ℝ × (Fin m → ℝ),
          {y : Fin (m + 1) → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d}.indicator
            (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) (e_succ b) ∂volume =
        ∫⁻ y : Fin (m + 1) → ℝ,
          {y : Fin (m + 1) → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d}.indicator
            (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) y ∂volume := by
      dsimp only [e_succ]
      exact hmp.symm.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.measurableEmbedding _
    rw [← heq_int, Measure.volume_eq_prod, lintegral_prod]
    swap
    · exact ((measurable_const.indicator hmeas_set).comp e_succ.measurable).aemeasurable
    have hinner : ∀ t : ℝ,
        ∫⁻ z : Fin m → ℝ,
          ({y : Fin (m + 1) → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d}.indicator
            (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) (e_succ (t, z))) ∂volume =
          (Ioo c d).indicator
            (fun t : ℝ ↦ ENNReal.ofReal ((d - t) ^ m / (m.factorial : ℝ))) t := by
      intro t
      by_cases ht : t ∈ Ioo c d
      · rw [indicator_of_mem ht, ← ih ht.2.le]
        congr 1 with z
        by_cases hz : StrictMono z ∧ ∀ j : Fin m, z j ∈ Ioo t d
        · have hy : e_succ (t, z) ∈
              {y : Fin (m + 1) → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d} := by
            refine ⟨?_, ?_⟩
            · intro a b hab
              cases a using Fin.cases with
              | zero =>
                cases b using Fin.cases with
                | zero => exact absurd hab (lt_irrefl _)
                | succ b' => simpa [e_succ] using (hz.2 b').1
              | succ a' =>
                cases b using Fin.cases with
                | zero => exact absurd hab (Fin.succ_pos a').asymm
                | succ b' =>
                  simpa [e_succ] using hz.1 (Fin.succ_lt_succ_iff.mp hab)
            · intro j
              cases j using Fin.cases with
              | zero => simpa [e_succ] using ht
              | succ j' =>
                have hm := hz.2 j'
                simpa [e_succ] using ⟨ht.1.trans hm.1, hm.2⟩
          rw [indicator_of_mem (show z ∈ _ from hz), indicator_of_mem hy]
          simp only [Pi.one_apply]
        · have hny : e_succ (t, z) ∉
              {y : Fin (m + 1) → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d} := by
            intro hy
            apply hz
            refine ⟨fun a b hab ↦ ?_, fun j ↦ ?_⟩
            · have := hy.1 (Fin.succ_lt_succ_iff.mpr hab)
              simpa [e_succ] using this
            · have h1 := hy.1 (Fin.succ_pos j)
              have h2 := hy.2 j.succ
              simpa [e_succ] using ⟨h1, h2.2⟩
          rw [indicator_of_notMem (show z ∉ _ from hz), indicator_of_notMem hny]
      · rw [indicator_of_notMem ht]
        have hzero : ∀ z : Fin m → ℝ,
            ({y : Fin (m + 1) → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d}.indicator
              (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) (e_succ (t, z))) = 0 := by
          intro z
          apply indicator_of_notMem
          intro hy
          apply ht
          simpa [e_succ] using hy.2 0
        simp_rw [hzero]
        simp
    have hinner' : (fun t : ℝ ↦
        ∫⁻ z : Fin m → ℝ,
          ({y : Fin (m + 1) → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo c d}.indicator
            (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) (e_succ (t, z))) ∂volume) =
        (Ioo c d).indicator (fun t : ℝ ↦ ENNReal.ofReal ((d - t) ^ m / (m.factorial : ℝ))) :=
      funext hinner
    rw [hinner', lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le hcd,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ -((d - t) ^ (m + 1) / ((m + 1).factorial : ℝ)))
          (fun t _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) c d)]
      · simp
      · have hderiv_sub : HasDerivAt (fun x : ℝ ↦ d - x) (-1) t :=
          (hasDerivAt_id t).const_sub d
        have hderiv_pow := (hasDerivAt_pow (m + 1) (d - t)).comp t hderiv_sub
        have hderiv_div := hderiv_pow.div_const (((m + 1).factorial : ℝ))
        convert hderiv_div.neg using 1
        · funext x
          dsimp only [Function.comp_apply, Pi.neg_apply]
        · rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hm1, hmf]
    · exact (Continuous.integrableOn_Ioc (by fun_prop)).mono_set Ioo_subset_Ioc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2.le) _) (Nat.cast_nonneg _)

/-- Index equivalence splitting `Fin (sampleSize i s)` into two selected positions `i - 1` and
`i * s - 1` and three complementary blocks of sizes `i - 1`, `i * (s - 1) - 1`, and `i - 1`. -/
private def splitOrderStatEquiv {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    (Unit ⊕ Unit) ⊕ (Fin (i - 1) ⊕ Fin (i * (s - 1) - 1) ⊕ Fin (i - 1)) ≃
      Fin (sampleSize i s) where
  toFun
    | Sum.inl (Sum.inl ()) => ⟨i - 1, sub_one_lt_sampleSize hi hs⟩
    | Sum.inl (Sum.inr ()) => ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩
    | Sum.inr (Sum.inl j) => ⟨j.val, lt_trans j.isLt (sub_one_lt_sampleSize hi hs)⟩
    | Sum.inr (Sum.inr (Sum.inl j)) => ⟨i + j.val, by
        rw [sampleSize_def]; have : i * (s - 1) + i = i * s := by
          calc i * (s - 1) + i = i * (s - 1 + 1) := by ring
          _ = i * s := by rw [Nat.sub_add_cancel (by omega)]
        have : i * s + i = i * (s + 1) := by ring
        have := j.isLt; omega⟩
    | Sum.inr (Sum.inr (Sum.inr j)) => ⟨i * s + j.val, by
        rw [sampleSize_def]; have : i * s + i = i * (s + 1) := by ring
        have := j.isLt; omega⟩
  invFun k :=
    if h1 : k.val < i - 1 then
      Sum.inr (Sum.inl ⟨k.val, h1⟩)
    else if h2 : k.val = i - 1 then
      Sum.inl (Sum.inl ())
    else if h3 : k.val < i * s - 1 then
      Sum.inr (Sum.inr (Sum.inl ⟨k.val - i, by
        have : i * (s - 1) + i = i * s := by
          calc i * (s - 1) + i = i * (s - 1 + 1) := by ring
          _ = i * s := by rw [Nat.sub_add_cancel (by omega)]
        have his : 1 ≤ i * s := Nat.mul_pos hi (by omega)
        omega⟩))
    else if h4 : k.val = i * s - 1 then
      Sum.inl (Sum.inr ())
    else
      Sum.inr (Sum.inr (Sum.inr ⟨k.val - i * s, by
        have hk : k.val < i * (s + 1) - 1 := by simpa [sampleSize_def] using k.isLt
        have : i * s + i = i * (s + 1) := by ring
        have his : 1 ≤ i * s := Nat.mul_pos hi (by omega)
        omega⟩))
  left_inv x := by
    have his_gt : i - 1 < i * s - 1 := by
      have : 2 * i ≤ i * s := by nlinarith
      omega
    rcases x with (⟨⟩ | ⟨⟩) | (j | (j | j))
    · simp
    · simp [not_lt_of_gt his_gt, ne_of_gt his_gt]
    · simp [j.isLt]
    · have hj := j.isLt
      have h1 : ¬ (i + j.val < i - 1) := by omega
      have h2 : ¬ (i + j.val = i - 1) := by omega
      have h3 : i + j.val < i * s - 1 := by
        have : i * (s - 1) + i = i * s := by
          calc i * (s - 1) + i = i * (s - 1 + 1) := by ring
          _ = i * s := by rw [Nat.sub_add_cancel (by omega)]
        have his : 1 ≤ i * s := Nat.mul_pos hi (by omega)
        omega
      simp [h1, h2, h3]
    · have hj := j.isLt
      have h1 : ¬ (i * s + j.val < i - 1) := by omega
      have h2 : ¬ (i * s + j.val = i - 1) := by omega
      have h3 : ¬ (i * s + j.val < i * s - 1) := by omega
      have h4 : ¬ (i * s + j.val = i * s - 1) := by omega
      simp [h1, h2, h3, h4]
  right_inv k := by
    dsimp only
    split_ifs with h1 h2 h3 h4
    · ext; rfl
    · ext; exact h2.symm
    · ext; dsimp; omega
    · ext; exact h4.symm
    · ext; dsimp; omega

/-- Bivariate uniform order-statistic density identity: for `1 ≤ i`, `2 ≤ s`, `n = sampleSize i s`,
and any measurable `g : ℝ × ℝ → ℝ≥0∞`, the Lebesgue integral of `g (U_{(i-1)}, U_{(is-1)})` under
`Measure.pi (fun _ : Fin n ↦ uniformMeasure 0 1)` equals
`∫⁻ u in Ioo 0 1, ∫⁻ v in Ioo u 1, ENNReal.ofReal (bivariateOrderStatPDF i s u v) * g (u, v)`. -/
theorem lintegral_bivariate_uniform_orderStat {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Fin (sampleSize i s) → ℝ,
      g (TauCeti.orderStatistic ⟨i - 1, sub_one_lt_sampleSize hi hs⟩ x,
         TauCeti.orderStatistic ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ x)
        ∂(Measure.pi fun _ : Fin (sampleSize i s) ↦ uniformMeasure 0 1) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo u 1,
        ENNReal.ofReal (bivariateOrderStatPDF i s u v) * g (u, v) ∂volume ∂volume := by
  let n := sampleSize i s
  have hlt1 : i - 1 < n := sub_one_lt_sampleSize hi hs
  have hlt2 : i * s - 1 < n := mul_sub_one_lt_sampleSize hi hs
  let idx₁ : Fin n := ⟨i - 1, hlt1⟩
  let idx₂ : Fin n := ⟨i * s - 1, hlt2⟩
  have hmeas_sort : Measurable (fun x : Fin n → ℝ ↦ fun k : Fin n ↦ TauCeti.orderStatistic k x) :=
    measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k
  have hg_proj : Measurable (fun y : Fin n → ℝ ↦ g (y idx₁, y idx₂)) :=
    hg.comp ((measurable_pi_apply idx₁).prodMk (measurable_pi_apply idx₂))
  rw [← lintegral_map hg_proj hmeas_sort,
    TauCeti.Probability.map_orderStatistics_pi_uniformMeasure n]
  let S : Set (Fin n → ℝ) := {y : Fin n → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo (0 : ℝ) 1}
  have hS : MeasurableSet S := measurableSet_strictMono_Ioo n 0 1
  rw [lintegral_withDensity_eq_lintegral_mul₀
    (Measurable.indicator measurable_const hS).aemeasurable hg_proj.aemeasurable]
  have hmul_ind :
      ((S.indicator fun _ : Fin n → ℝ ↦ (n.factorial : ℝ≥0∞)) *
        fun y : Fin n → ℝ ↦ g (y idx₁, y idx₂)) =
      fun y ↦ (n.factorial : ℝ≥0∞) * S.indicator (fun y ↦ g (y idx₁, y idx₂)) y := by
    ext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [hmul_ind, lintegral_const_mul _ (hg_proj.indicator hS)]
  let e := splitOrderStatEquiv hi hs
  let φ := MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)
  have hmp_pi : MeasurePreserving φ volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)
  rw [← hmp_pi.lintegral_comp_emb
    (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)).measurableEmbedding]
  have hmp_sum := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
    (fun _ : (Unit ⊕ Unit) ⊕ (Fin (i - 1) ⊕ Fin (i * (s - 1) - 1) ⊕ Fin (i - 1)) ↦ ℝ)
  rw [← hmp_sum.symm.lintegral_comp_emb
    (MeasurableEquiv.sumPiEquivProdPi _).symm.measurableEmbedding,
    Measure.volume_eq_prod, lintegral_prod]
  swap
  · exact ((hg_proj.indicator hS).comp
      ((MeasurableEquiv.sumPiEquivProdPi _).symm.trans φ).measurable).aemeasurable
  let e_uv : (Unit ⊕ Unit → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit ↦ ℝ)).trans
      ((MeasurableEquiv.funUnique Unit ℝ).prodCongr (MeasurableEquiv.funUnique Unit ℝ))
  have hmp_uv : MeasurePreserving e_uv volume (volume.prod volume) :=
    (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ Unit ↦ ℝ)).trans
      ((MeasureTheory.volume_preserving_funUnique Unit ℝ).prod
        (MeasureTheory.volume_preserving_funUnique Unit ℝ))
  rw [← hmp_uv.symm.lintegral_comp_emb e_uv.symm.measurableEmbedding]
  rw [lintegral_prod]
  swap
  · have hm_tot : Measurable (fun p : (ℝ × ℝ) ×
        ((Fin (i - 1) ⊕ Fin (i * (s - 1) - 1) ⊕ Fin (i - 1)) → ℝ) ↦
        S.indicator (fun y ↦ g (y idx₁, y idx₂))
          (φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_uv.symm p.1, p.2)))) :=
      (hg_proj.indicator hS).comp (φ.measurable.comp
        ((MeasurableEquiv.sumPiEquivProdPi _).symm.measurable.comp
          (e_uv.symm.measurable.prodMap measurable_id)))
    exact hm_tot.aemeasurable.lintegral_prod_right'
  have hblocks : ∀ u v : ℝ,
      ∫⁻ w : (Fin (i - 1) ⊕ Fin (i * (s - 1) - 1) ⊕ Fin (i - 1)) → ℝ,
        S.indicator (fun y ↦ g (y idx₁, y idx₂))
          (φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_uv.symm (u, v), w))) ∂volume =
        (Ioo (0 : ℝ) 1).indicator (fun u ↦ (Ioo u 1).indicator (fun v ↦
          ENNReal.ofReal (u ^ (i - 1) / ((i - 1).factorial : ℝ)) *
            ENNReal.ofReal ((v - u) ^ (i * (s - 1) - 1) / ((i * (s - 1) - 1).factorial : ℝ)) *
            ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g (u, v)) v) u := by
    intro u v
    let Ψ : (Fin (i - 1) → ℝ) × (Fin (i * (s - 1) - 1) → ℝ) × (Fin (i - 1) → ℝ) ≃ᵐ
        ((Fin (i - 1) ⊕ Fin (i * (s - 1) - 1) ⊕ Fin (i - 1)) → ℝ) :=
      ((MeasurableEquiv.sumPiEquivProdPi _).trans
        ((MeasurableEquiv.refl (Fin (i - 1) → ℝ)).prodCongr
          (MeasurableEquiv.sumPiEquivProdPi _))).symm
    have hmp_blocks : MeasurePreserving Ψ
        (volume.prod (volume.prod volume)) volume :=
      ((MeasureTheory.volume_measurePreserving_sumPiEquivProdPi _).trans
        ((MeasurePreserving.id volume).prod
          (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi _))).symm
    rw [← hmp_blocks.lintegral_comp_emb Ψ.measurableEmbedding]
    have h_mid_bound : i * (s - 1) + i = i * s := by
      calc i * (s - 1) + i = i * (s - 1 + 1) := by ring
      _ = i * s := by rw [Nat.sub_add_cancel (by omega)]
    have h_tot_bound : i * s + i = i * (s + 1) := by ring
    have his_pos : 1 ≤ i * s := Nat.mul_pos hi (by omega)
    have h_eval_inl : ∀ (f₁ : Unit ⊕ Unit → ℝ)
        (f₂ : Fin (i - 1) ⊕ Fin (i * (s - 1) - 1) ⊕ Fin (i - 1) → ℝ) (z : Unit ⊕ Unit),
        φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (f₁, f₂)) (e (Sum.inl z)) = f₁ z := by
      intro f₁ f₂ z
      dsimp only [φ, MeasurableEquiv.arrowCongr', MeasurableEquiv.refl]
      simp [Equiv.arrowCongr', MeasurableEquiv.sumPiEquivProdPi]
    have h_eval_inr : ∀ (f₁ : Unit ⊕ Unit → ℝ)
        (f₂ : Fin (i - 1) ⊕ Fin (i * (s - 1) - 1) ⊕ Fin (i - 1) → ℝ)
        (z : Fin (i - 1) ⊕ Fin (i * (s - 1) - 1) ⊕ Fin (i - 1)),
        φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (f₁, f₂)) (e (Sum.inr z)) = f₂ z := by
      intro f₁ f₂ z
      dsimp only [φ, MeasurableEquiv.arrowCongr', MeasurableEquiv.refl]
      simp [Equiv.arrowCongr', MeasurableEquiv.sumPiEquivProdPi]
    have h_euv_l : e_uv.symm (u, v) (Sum.inl ()) = u := rfl
    have h_euv_r : e_uv.symm (u, v) (Sum.inr ()) = v := rfl
    have hcoord : ∀ b : (Fin (i - 1) → ℝ) × (Fin (i * (s - 1) - 1) → ℝ) × (Fin (i - 1) → ℝ),
        let y := φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_uv.symm (u, v), Ψ b))
        (y idx₁, y idx₂) = (u, v) := by
      intro b
      have h1 : idx₁ = e (Sum.inl (Sum.inl ())) := rfl
      have h2 : idx₂ = e (Sum.inl (Sum.inr ())) := rfl
      rw [h1, h2]
      exact Prod.ext
        ((h_eval_inl _ _ (Sum.inl ())).trans h_euv_l)
        ((h_eval_inl _ _ (Sum.inr ())).trans h_euv_r)
    by_cases huv : u ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo u 1
    · rw [indicator_of_mem huv.1, indicator_of_mem huv.2]
      have hmem_iff : ∀ b : (Fin (i - 1) → ℝ) × (Fin (i * (s - 1) - 1) → ℝ) × (Fin (i - 1) → ℝ),
          φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_uv.symm (u, v), Ψ b)) ∈ S ↔
            (StrictMono b.1 ∧ ∀ j, b.1 j ∈ Ioo 0 u) ∧
            (StrictMono b.2.1 ∧ ∀ j, b.2.1 j ∈ Ioo u v) ∧
            (StrictMono b.2.2 ∧ ∀ j, b.2.2 j ∈ Ioo v 1) := by
        intro b
        let y := φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_uv.symm (u, v), Ψ b))
        have hy_e_u : y (e (Sum.inl (Sum.inl ()))) = u :=
          (h_eval_inl _ _ (Sum.inl ())).trans h_euv_l
        have hy_e_v : y (e (Sum.inl (Sum.inr ()))) = v :=
          (h_eval_inl _ _ (Sum.inr ())).trans h_euv_r
        have hy_e_l : ∀ j : Fin (i - 1), y (e (Sum.inr (Sum.inl j))) = b.1 j := fun j ↦
          h_eval_inr _ _ (Sum.inl j)
        have hy_e_m : ∀ j : Fin (i * (s - 1) - 1),
            y (e (Sum.inr (Sum.inr (Sum.inl j)))) = b.2.1 j := fun j ↦
          h_eval_inr _ _ (Sum.inr (Sum.inl j))
        have hy_e_r : ∀ j : Fin (i - 1),
            y (e (Sum.inr (Sum.inr (Sum.inr j)))) = b.2.2 j := fun j ↦
          h_eval_inr _ _ (Sum.inr (Sum.inr j))
        have hy_u : y idx₁ = u := hy_e_u
        have hy_v : y idx₂ = v := hy_e_v
        have hy_l : ∀ j : Fin (i - 1), y ⟨j.val, lt_trans j.isLt hlt1⟩ = b.1 j := hy_e_l
        have hy_m : ∀ j : Fin (i * (s - 1) - 1),
            y ⟨i + j.val, by rw [sampleSize_def]; have := j.isLt; omega⟩ = b.2.1 j := hy_e_m
        have hy_r : ∀ j : Fin (i - 1),
            y ⟨i * s + j.val, by rw [sampleSize_def]; have := j.isLt; omega⟩ = b.2.2 j := hy_e_r
        constructor
        · rintro ⟨hsm, hioo⟩
          refine ⟨⟨fun a b' hab ↦ ?_, fun j ↦ ?_⟩,
                  ⟨fun a b' hab ↦ ?_, fun j ↦ ?_⟩,
                  ⟨fun a b' hab ↦ ?_, fun j ↦ ?_⟩⟩
          · rw [← hy_l a, ← hy_l b']; exact hsm (Fin.mk_lt_mk.mpr hab)
          · rw [← hy_l j, ← hy_u]; exact ⟨(hioo _).1, hsm (Fin.mk_lt_mk.mpr j.isLt)⟩
          · rw [← hy_m a, ← hy_m b']; exact hsm (Fin.mk_lt_mk.mpr (by omega))
          · rw [← hy_m j, ← hy_u, ← hy_v]
            exact ⟨hsm (Fin.mk_lt_mk.mpr (by omega)),
              hsm (Fin.mk_lt_mk.mpr (by have := j.isLt; omega))⟩
          · rw [← hy_r a, ← hy_r b']; exact hsm (Fin.mk_lt_mk.mpr (by omega))
          · rw [← hy_r j, ← hy_v]; exact ⟨hsm (Fin.mk_lt_mk.mpr (by omega)), (hioo _).2⟩
        · rintro ⟨⟨hm1, hi1'⟩, ⟨hm2, hi2'⟩, ⟨hm3, hi3'⟩⟩
          refine ⟨fun a b' hab ↦ ?_, fun k ↦ ?_⟩
          · obtain ⟨x₁, rfl⟩ := e.surjective a
            obtain ⟨x₂, rfl⟩ := e.surjective b'
            have hval : (e x₁).val < (e x₂).val := hab
            change y (e x₁) < y (e x₂)
            rcases x₁ with (⟨⟩ | ⟨⟩) | (j₁ | (j₁ | j₁)) <;>
              rcases x₂ with (⟨⟩ | ⟨⟩) | (j₂ | (j₂ | j₂)) <;>
              dsimp only [e, splitOrderStatEquiv, Equiv.coe_fn_mk] at hval <;>
              (try have := j₁.isLt) <;>
              (try have := j₂.isLt) <;>
              (try omega) <;>
              simp only [hy_e_u, hy_e_v, hy_e_l, hy_e_m, hy_e_r]
            · exact huv.2.1
            · exact (hi2' j₂).1
            · exact huv.2.1.trans (hi3' j₂).1
            · exact (hi3' j₂).1
            · exact (hi1' j₁).2
            · exact (hi1' j₁).2.trans huv.2.1
            · exact hm1 (Fin.mk_lt_mk.mpr hval)
            · exact (hi1' j₁).2.trans (hi2' j₂).1
            · exact (hi1' j₁).2.trans (huv.2.1.trans (hi3' j₂).1)
            · exact (hi2' j₁).2
            · exact hm2 (Fin.mk_lt_mk.mpr (by omega))
            · exact (hi2' j₁).2.trans (hi3' j₂).1
            · exact hm3 (Fin.mk_lt_mk.mpr (by omega))
          · obtain ⟨x, rfl⟩ := e.surjective k
            change y (e x) ∈ Ioo (0 : ℝ) 1
            rcases x with (⟨⟩ | ⟨⟩) | (j | (j | j)) <;>
              simp only [hy_e_u, hy_e_v, hy_e_l, hy_e_m, hy_e_r]
            · exact huv.1
            · exact ⟨huv.1.1.trans huv.2.1, huv.2.2⟩
            · exact ⟨(hi1' j).1, (hi1' j).2.trans (huv.2.1.trans huv.2.2)⟩
            · exact ⟨huv.1.1.trans (hi2' j).1, (hi2' j).2.trans huv.2.2⟩
            · exact ⟨huv.1.1.trans (huv.2.1.trans (hi3' j).1), (hi3' j).2⟩
      set S₁ : Set (Fin (i - 1) → ℝ) := {z | StrictMono z ∧ ∀ j, z j ∈ Ioo 0 u}
      set S₂ : Set (Fin (i * (s - 1) - 1) → ℝ) := {z | StrictMono z ∧ ∀ j, z j ∈ Ioo u v}
      set S₃ : Set (Fin (i - 1) → ℝ) := {z | StrictMono z ∧ ∀ j, z j ∈ Ioo v 1}
      have hS₁ : MeasurableSet S₁ := measurableSet_strictMono_Ioo (i - 1) 0 u
      have hS₂ : MeasurableSet S₂ := measurableSet_strictMono_Ioo (i * (s - 1) - 1) u v
      have hS₃ : MeasurableSet S₃ := measurableSet_strictMono_Ioo (i - 1) v 1
      have hm₁ : Measurable (S₁.indicator (1 : (Fin (i - 1) → ℝ) → ℝ≥0∞)) :=
        measurable_const.indicator hS₁
      have hm₂ : Measurable (S₂.indicator (1 : (Fin (i * (s - 1) - 1) → ℝ) → ℝ≥0∞)) :=
        measurable_const.indicator hS₂
      have hm₃ : Measurable (S₃.indicator (1 : (Fin (i - 1) → ℝ) → ℝ≥0∞)) :=
        measurable_const.indicator hS₃
      have hrew : ∀ b : (Fin (i - 1) → ℝ) × (Fin (i * (s - 1) - 1) → ℝ) × (Fin (i - 1) → ℝ),
          S.indicator (fun y ↦ g (y idx₁, y idx₂))
            (φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_uv.symm (u, v), Ψ b))) =
          S₁.indicator 1 b.1 * S₂.indicator 1 b.2.1 * S₃.indicator 1 b.2.2 * g (u, v) := by
        intro b
        by_cases hb : φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_uv.symm (u, v), Ψ b)) ∈ S
        · have hparts := (hmem_iff b).mp hb
          rw [indicator_of_mem hb, hcoord b,
            indicator_of_mem (s := S₁) hparts.1,
            indicator_of_mem (s := S₂) hparts.2.1,
            indicator_of_mem (s := S₃) hparts.2.2]
          simp
        · rw [indicator_of_notMem hb]
          have hnparts := mt (hmem_iff b).mpr hb
          by_cases h1 : b.1 ∈ S₁
          · by_cases h2 : b.2.1 ∈ S₂
            · have h3 : b.2.2 ∉ S₃ := fun h3 ↦ hnparts ⟨h1, h2, h3⟩
              rw [indicator_of_notMem (s := S₃) h3]; simp
            · rw [indicator_of_notMem (s := S₂) h2]; simp
          · rw [indicator_of_notMem (s := S₁) h1]; simp
      simp_rw [hrew]
      rw [lintegral_prod]
      swap
      · exact (by fun_prop : Measurable
            (fun a : (Fin (i - 1) → ℝ) × (Fin (i * (s - 1) - 1) → ℝ) × (Fin (i - 1) → ℝ) ↦
              S₁.indicator 1 a.1 * S₂.indicator 1 a.2.1 * S₃.indicator 1 a.2.2 *
                g (u, v))).aemeasurable
      have h_inner2 : ∀ b1 : Fin (i - 1) → ℝ,
          ∫⁻ p23 : (Fin (i * (s - 1) - 1) → ℝ) × (Fin (i - 1) → ℝ),
            S₁.indicator 1 b1 * S₂.indicator 1 p23.1 * S₃.indicator 1 p23.2 *
              g (u, v) ∂(volume.prod volume) =
          S₁.indicator 1 b1 *
            (ENNReal.ofReal ((v - u) ^ (i * (s - 1) - 1) / ((i * (s - 1) - 1).factorial : ℝ)) *
              ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g (u, v)) := by
        intro b1
        rw [lintegral_prod]
        swap
        · exact (by fun_prop : Measurable
              (fun p : (Fin (i * (s - 1) - 1) → ℝ) × (Fin (i - 1) → ℝ) ↦
                S₁.indicator 1 b1 * S₂.indicator 1 p.1 * S₃.indicator 1 p.2 *
                  g (u, v))).aemeasurable
        have h_inner3 : ∀ b2 : Fin (i * (s - 1) - 1) → ℝ,
            ∫⁻ b3 : Fin (i - 1) → ℝ,
              S₁.indicator 1 b1 * S₂.indicator 1 b2 * S₃.indicator 1 b3 *
                g (u, v) ∂volume =
            S₁.indicator 1 b1 * S₂.indicator 1 b2 *
              (ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g (u, v)) := by
          intro b2
          have hpull : ∀ b3 : Fin (i - 1) → ℝ,
              S₁.indicator 1 b1 * S₂.indicator 1 b2 * S₃.indicator 1 b3 * g (u, v) =
              (S₁.indicator 1 b1 * S₂.indicator 1 b2 * g (u, v)) * S₃.indicator 1 b3 := by
            intro b3; ring
          simp_rw [hpull]
          rw [lintegral_const_mul _ hm₃, lintegral_strictMono_Ioo (i - 1) huv.2.2.le]
          ring
        simp_rw [h_inner3]
        have hpull2 : ∀ b2 : Fin (i * (s - 1) - 1) → ℝ,
            S₁.indicator 1 b1 * S₂.indicator 1 b2 *
              (ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g (u, v)) =
            (S₁.indicator 1 b1 *
              (ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g (u, v))) *
              S₂.indicator 1 b2 := by
          intro b2; ring
        simp_rw [hpull2]
        rw [lintegral_const_mul _ hm₂,
          lintegral_strictMono_Ioo (i * (s - 1) - 1) huv.2.1.le]
        ring
      simp_rw [h_inner2]
      rw [lintegral_mul_const _ hm₁, lintegral_strictMono_Ioo (i - 1) huv.1.1.le, sub_zero]
      simp only [mul_assoc]
    · have hzero : ∀ b,
          S.indicator (fun y ↦ g (y idx₁, y idx₂))
            (φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_uv.symm (u, v), Ψ b))) = 0 := by
        intro b
        apply indicator_of_notMem
        intro hy
        apply huv
        let y := φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_uv.symm (u, v), Ψ b))
        have hy_u : y idx₁ = u := (Prod.mk.inj (hcoord b)).1
        have hy_v : y idx₂ = v := (Prod.mk.inj (hcoord b)).2
        have hlt : idx₁ < idx₂ := by
          change i - 1 < i * s - 1
          have : 2 * i ≤ i * s := by nlinarith
          omega
        have hu01 : y idx₁ ∈ Ioo (0 : ℝ) 1 := hy.2 idx₁
        have hv01 : y idx₂ ∈ Ioo (0 : ℝ) 1 := hy.2 idx₂
        have huv_lt : y idx₁ < y idx₂ := hy.1 hlt
        rw [hy_u] at hu01 huv_lt
        rw [hy_v] at hv01 huv_lt
        exact ⟨hu01, huv_lt, hv01.2⟩
      simp_rw [hzero]
      rw [lintegral_zero]
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hu, indicator_of_notMem (fun hv ↦ huv ⟨hu, hv⟩)]
      · rw [indicator_of_notMem hu]
  simp_rw [hblocks]
  have houter : ∀ a : ℝ,
      (↑n.factorial : ℝ≥0∞) *
        ∫⁻ y : ℝ, (Ioo (0 : ℝ) 1).indicator (fun u ↦ (Ioo u 1).indicator (fun v ↦
          ENNReal.ofReal (u ^ (i - 1) / ((i - 1).factorial : ℝ)) *
            ENNReal.ofReal ((v - u) ^ (i * (s - 1) - 1) / ((i * (s - 1) - 1).factorial : ℝ)) *
            ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g (u, v)) y) a ∂volume =
      (Ioo (0 : ℝ) 1).indicator (fun u : ℝ ↦
        ∫⁻ v in Ioo u 1, ENNReal.ofReal (bivariateOrderStatPDF i s u v) * g (u, v) ∂volume) a := by
    intro a
    by_cases ha : a ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ha]
      simp_rw [indicator_of_mem ha]
      rw [lintegral_indicator measurableSet_Ioo, ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have h1 : 0 ≤ a ^ (i - 1) / ((i - 1).factorial : ℝ) :=
        div_nonneg (pow_nonneg ha.1.le _) (Nat.cast_nonneg _)
      have h2 : 0 ≤ (v - a) ^ (i * (s - 1) - 1) / ((i * (s - 1) - 1).factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hv.1.le) _) (Nat.cast_nonneg _)
      have h3 : 0 ≤ (1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hv.2.le) _) (Nat.cast_nonneg _)
      have hprod :
          ENNReal.ofReal ↑n.factorial *
            (ENNReal.ofReal (a ^ (i - 1) / ((i - 1).factorial : ℝ)) *
              ENNReal.ofReal ((v - a) ^ (i * (s - 1) - 1) / ((i * (s - 1) - 1).factorial : ℝ)) *
              ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ))) =
          ENNReal.ofReal (bivariateOrderStatPDF i s a v) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [bivariateOrderStatPDF_def]
        ring
      rw [← ENNReal.ofReal_natCast, ← mul_assoc, hprod]
    · rw [indicator_of_notMem ha]
      have h0 : ∀ y : ℝ,
          (Ioo (0 : ℝ) 1).indicator (fun u ↦ (Ioo u 1).indicator (fun v ↦
            ENNReal.ofReal (u ^ (i - 1) / ((i - 1).factorial : ℝ)) *
              ENNReal.ofReal ((v - u) ^ (i * (s - 1) - 1) / ((i * (s - 1) - 1).factorial : ℝ)) *
              ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g (u, v)) y) a = 0 :=
        fun _ ↦ indicator_of_notMem ha _
      simp_rw [h0]
      simp
  have houter' :
      (fun a : ℝ ↦ (↑n.factorial : ℝ≥0∞) *
        ∫⁻ y : ℝ, (Ioo (0 : ℝ) 1).indicator (fun u ↦ (Ioo u 1).indicator (fun v ↦
          ENNReal.ofReal (u ^ (i - 1) / ((i - 1).factorial : ℝ)) *
            ENNReal.ofReal ((v - u) ^ (i * (s - 1) - 1) / ((i * (s - 1) - 1).factorial : ℝ)) *
            ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g (u, v)) y) a ∂volume) =
      (Ioo (0 : ℝ) 1).indicator (fun u : ℝ ↦
        ∫⁻ v in Ioo u 1, ENNReal.ofReal (bivariateOrderStatPDF i s u v) * g (u, v) ∂volume) :=
    funext houter
  have hm_int : Measurable (fun x : ℝ ↦
      ∫⁻ y : ℝ, (Ioo (0 : ℝ) 1).indicator (fun u ↦ (Ioo u 1).indicator (fun v ↦
        ENNReal.ofReal (u ^ (i - 1) / ((i - 1).factorial : ℝ)) *
          ENNReal.ofReal ((v - u) ^ (i * (s - 1) - 1) / ((i * (s - 1) - 1).factorial : ℝ)) *
          ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) *
          g (u, v)) y) x ∂volume) := by
    have hset_uv : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo p.1 1} :=
      (measurableSet_Ioo.preimage measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const))
    have hm_pair : Measurable (fun p : ℝ × ℝ ↦
        {q : ℝ × ℝ | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo q.1 1}.indicator
          (fun q : ℝ × ℝ ↦
            ENNReal.ofReal (q.1 ^ (i - 1) / ((i - 1).factorial : ℝ)) *
              ENNReal.ofReal ((q.2 - q.1) ^ (i * (s - 1) - 1) /
                ((i * (s - 1) - 1).factorial : ℝ)) *
              ENNReal.ofReal ((1 - q.2) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g q) p) := by
      refine Measurable.indicator (by fun_prop) hset_uv
    have heq_pair :
        (fun x : ℝ ↦
          ∫⁻ y : ℝ, (Ioo (0 : ℝ) 1).indicator (fun u ↦ (Ioo u 1).indicator (fun v ↦
            ENNReal.ofReal (u ^ (i - 1) / ((i - 1).factorial : ℝ)) *
              ENNReal.ofReal ((v - u) ^ (i * (s - 1) - 1) / ((i * (s - 1) - 1).factorial : ℝ)) *
              ENNReal.ofReal ((1 - v) ^ (i - 1) / ((i - 1).factorial : ℝ)) *
              g (u, v)) y) x ∂volume) =
        fun x : ℝ ↦ ∫⁻ y : ℝ,
          {q : ℝ × ℝ | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo q.1 1}.indicator
            (fun q : ℝ × ℝ ↦
              ENNReal.ofReal (q.1 ^ (i - 1) / ((i - 1).factorial : ℝ)) *
                ENNReal.ofReal ((q.2 - q.1) ^ (i * (s - 1) - 1) /
                  ((i * (s - 1) - 1).factorial : ℝ)) *
                ENNReal.ofReal ((1 - q.2) ^ (i - 1) / ((i - 1).factorial : ℝ)) * g q)
            (x, y) ∂volume := by
      ext x
      congr 1 with y
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · by_cases hy : y ∈ Ioo x 1
        · rw [indicator_of_mem hx, indicator_of_mem hy,
            indicator_of_mem (s := {q : ℝ × ℝ | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 ∈ Set.Ioo q.1 1})
              ⟨hx, hy⟩]
        · rw [indicator_of_mem hx, indicator_of_notMem hy,
            indicator_of_notMem (s := {q : ℝ × ℝ | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 ∈ Set.Ioo q.1 1})
              fun h ↦ hy h.2]
      · rw [indicator_of_notMem hx,
          indicator_of_notMem (s := {q : ℝ × ℝ | q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 ∈ Set.Ioo q.1 1})
            fun h ↦ hx h.1]
    rw [heq_pair]
    exact hm_pair.lintegral_prod_right'
  rw [← lintegral_const_mul _ hm_int, houter', lintegral_indicator measurableSet_Ioo]

/-- Transfer of bivariate central order-statistic integrals from `Uniform(0, 1)` to any
probability measure `μ = (uniformMeasure 0 1).map Q` where `Q` is monotone on `(0, 1)`. -/
theorem lintegral_bivariate_quantile_orderStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {Q : ℝ → ℝ}
    (hQ_meas : Measurable Q) (hQ_mono : MonotoneOn Q (Ioo (0 : ℝ) 1))
    (hμ : μ = (uniformMeasure 0 1).map Q)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hlaw : P.map (X 0) = μ)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (lowerOrderStat i s (prefixTuple X (sampleSize i s) ω),
             upperOrderStat i s (prefixTuple X (sampleSize i s) ω)) ∂P =
      ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo u 1,
        ENNReal.ofReal (bivariateOrderStatPDF i s u v) * g (Q u, Q v) ∂volume ∂volume := by
  let n := sampleSize i s
  let idx₁ : Fin n := ⟨i - 1, sub_one_lt_sampleSize hi hs⟩
  let idx₂ : Fin n := ⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩
  have hpref_eq : prefixTuple X n = fun ω (j : Fin n) ↦ X j.val ω := by
    ext ω j; exact prefixTuple_apply X n ω j
  have hpi_law : P.map (prefixTuple X n) = Measure.pi fun _ : Fin n ↦ μ := by
    have hind_fin : iIndepFun (fun j : Fin n ↦ X j.val) P :=
      hindep.precomp Fin.val_injective
    have hlaw_fin : ∀ j : Fin n, HasLaw (X j.val) μ P := fun j ↦
      { aemeasurable := (hmeas j.val).aemeasurable
        map_eq := (hident j.val).map_eq.trans hlaw }
    rw [hpref_eq]
    exact (hind_fin.hasLaw_pi hlaw_fin).map_eq
  have hpi_unif : (Measure.pi fun _ : Fin n ↦ μ) =
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map
        (fun u : Fin n → ℝ ↦ fun j : Fin n ↦ Q (u j)) := by
    rw [hμ, ← Measure.pi_map_pi fun _ : Fin n ↦ hQ_meas.aemeasurable]
  have hmeas_pref : Measurable (prefixTuple X n) := by
    rw [hpref_eq]; exact measurable_pi_iff.mpr fun j ↦ hmeas j.val
  have hg_stat : Measurable (fun x : Fin n → ℝ ↦
      g (lowerOrderStat i s x, upperOrderStat i s x)) := by
    simp_rw [lowerOrderStat_of_valid hi hs, upperOrderStat_of_valid hi hs]
    exact hg.comp ((TauCeti.measurable_orderStatistic idx₁).prodMk
      (TauCeti.measurable_orderStatistic idx₂))
  have hmeas_comp : Measurable (fun u : Fin n → ℝ ↦ fun j : Fin n ↦ Q (u j)) :=
    measurable_pi_iff.mpr fun j ↦ hQ_meas.comp (measurable_pi_apply j)
  rw [← lintegral_map hg_stat hmeas_pref, hpi_law, hpi_unif, lintegral_map hg_stat hmeas_comp]
  have hae_ioo : ∀ᵐ u : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1),
      ∀ j : Fin n, u j ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have hmp_eval := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ uniformMeasure 0 1) j
    exact hmp_eval.quasiMeasurePreserving.ae ae_mem_Ioo_zero_one_uniformMeasure
  have hae_eq :
      (fun u : Fin n → ℝ ↦
        g (lowerOrderStat i s (fun j ↦ Q (u j)), upperOrderStat i s (fun j ↦ Q (u j)))) =ᵐ[
        Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1]
      fun u : Fin n → ℝ ↦
        g (Q (TauCeti.orderStatistic idx₁ u), Q (TauCeti.orderStatistic idx₂ u)) := by
    filter_upwards [hae_ioo] with u hu
    have hcomp : (fun j : Fin n ↦ Q (u j)) = Q ∘ u := rfl
    rw [hcomp, lowerOrderStat_of_valid hi hs, upperOrderStat_of_valid hi hs,
      TauCeti.orderStatistic_comp_of_monotoneOn Q hQ_mono hu idx₁,
      TauCeti.orderStatistic_comp_of_monotoneOn Q hQ_mono hu idx₂]
  rw [lintegral_congr_ae hae_eq]
  exact lintegral_bivariate_uniform_orderStat hi hs
    (hg.comp ((hQ_meas.comp measurable_fst).prodMk (hQ_meas.comp measurable_snd)))

end Papers.arxiv_2007_14842
