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

public import Papers.arxiv_2007_14842.BivariateDensity

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Logarithmic Expectations of Uniform Order Statistics

This module establishes the Beta-logarithmic integral identity and the exact expectation
`∫ u, -log U_{(r, n)} = H_n - H_{r - 1}` for the `r`-th order statistic (`1 ≤ r ≤ n`) of `n`
i.i.d. `Uniform(0, 1)` random variables (`integral_neg_log_uniform_orderStat`), supporting the
unbiasedness and expectation formulas in Theorem 2(i) and Theorem 2(iii) of Pavlina K. Jordanova
and Milan Stehlík, *"Distribution sensitive estimators of the index of regular variation based on
ratios of order statistics"* (`arXiv:2007.14842v1`, AMiTaNS '20).

## Main declarations

* `Papers.arxiv_2007_14842.integrable_neg_log_uniform_orderStat`
* `Papers.arxiv_2007_14842.integral_neg_log_uniform_orderStat`

## Source correspondence

Supports Theorem 2(i) and Theorem 2(iii) of `arXiv:2007.14842v1` (`arXiv_AMITANS_2020_April.tex`,
lines 103–108).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal Function NNReal

namespace Papers.arxiv_2007_14842

/-! ### 2. Theorem 2(i)–(iv): Unbiasedness, Expectations, and Strong Consistency -/

section Theorem2MeanAndSLLN

private lemma measurableSet_strictMono_Ioo_ll (m : ℕ) (c d : ℝ) :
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

private lemma lintegral_strictMono_Ioo_ll (m : ℕ) {c d : ℝ} (hcd : c ≤ d) :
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
      rw [Measure.pi_univ]; simp
    change ∫⁻ _ : Fin 0 → ℝ, (1 : ℝ≥0∞) ∂volume = _
    rw [lintegral_one, huniv]; simp
  | succ m ih =>
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmeas_set := measurableSet_strictMono_Ioo_ll (m + 1) c d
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
                | succ b' => simpa [e_succ] using hz.1 (Fin.succ_lt_succ_iff.mp hab)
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
        simp_rw [hzero]; simp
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

private def splitOneOrderStatEquiv {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Unit ⊕ (Fin (r - 1) ⊕ Fin (n - r)) ≃ Fin n where
  toFun
    | Sum.inl () => ⟨r - 1, by omega⟩
    | Sum.inr (Sum.inl j) => ⟨j.val, by have := j.isLt; omega⟩
    | Sum.inr (Sum.inr j) => ⟨r + j.val, by have := j.isLt; omega⟩
  invFun k :=
    if h1 : k.val < r - 1 then Sum.inr (Sum.inl ⟨k.val, h1⟩)
    else if h2 : k.val = r - 1 then Sum.inl ()
    else Sum.inr (Sum.inr ⟨k.val - r, by have := k.isLt; omega⟩)
  left_inv x := by
    rcases x with ⟨⟩ | (j | j)
    · simp
    · simp [j.isLt]
    · have hj := j.isLt
      have h1 : ¬ (r + j.val < r - 1) := by omega
      have h2 : ¬ (r + j.val = r - 1) := by omega
      simp [h1, h2]
  right_inv k := by
    dsimp only
    split_ifs with h1 h2
    · ext; rfl
    · ext; exact h2.symm
    · ext; dsimp; omega

private lemma lintegral_uniform_orderStat {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Fin n → ℝ,
      g (TauCeti.orderStatistic ⟨r - 1, by omega⟩ x)
        ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((n.factorial : ℝ) /
          (((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ)) *
          t ^ (r - 1) * (1 - t) ^ (n - r)) * g t ∂volume := by
  let idx : Fin n := ⟨r - 1, by omega⟩
  have hmeas_sort : Measurable (fun x : Fin n → ℝ ↦ fun k : Fin n ↦ TauCeti.orderStatistic k x) :=
    measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic (α := ℝ) k
  have hg_proj : Measurable (fun y : Fin n → ℝ ↦ g (y idx)) := hg.comp (measurable_pi_apply idx)
  rw [← lintegral_map hg_proj hmeas_sort,
    TauCeti.Probability.map_orderStatistics_pi_uniformMeasure n]
  let S : Set (Fin n → ℝ) := {y : Fin n → ℝ | StrictMono y ∧ ∀ j, y j ∈ Ioo (0 : ℝ) 1}
  have hS : MeasurableSet S := measurableSet_strictMono_Ioo_ll n 0 1
  rw [lintegral_withDensity_eq_lintegral_mul₀
    (Measurable.indicator measurable_const hS).aemeasurable hg_proj.aemeasurable]
  have hmul_ind :
      ((S.indicator fun _ : Fin n → ℝ ↦ (n.factorial : ℝ≥0∞)) * fun y : Fin n → ℝ ↦ g (y idx)) =
      fun y ↦ (n.factorial : ℝ≥0∞) * S.indicator (fun y ↦ g (y idx)) y := by
    ext y; by_cases hy : y ∈ S <;> simp [hy]
  rw [hmul_ind, lintegral_const_mul _ (hg_proj.indicator hS)]
  let e := splitOneOrderStatEquiv hr hrn
  let φ := MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)
  have hmp_pi : MeasurePreserving φ volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)
  rw [← hmp_pi.lintegral_comp_emb
    (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl ℝ)).measurableEmbedding]
  have hmp_sum := MeasureTheory.volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Unit ⊕ (Fin (r - 1) ⊕ Fin (n - r)) ↦ ℝ)
  rw [← hmp_sum.symm.lintegral_comp_emb
    (MeasurableEquiv.sumPiEquivProdPi _).symm.measurableEmbedding,
    Measure.volume_eq_prod, lintegral_prod]
  swap
  · exact ((hg_proj.indicator hS).comp
      ((MeasurableEquiv.sumPiEquivProdPi _).symm.trans φ).measurable).aemeasurable
  let e_u := MeasurableEquiv.funUnique Unit ℝ
  have hmp_u : MeasurePreserving e_u volume volume :=
    MeasureTheory.volume_preserving_funUnique Unit ℝ
  rw [← hmp_u.symm.lintegral_comp_emb e_u.symm.measurableEmbedding]
  have hblocks : ∀ t : ℝ,
      ∫⁻ w : (Fin (r - 1) ⊕ Fin (n - r)) → ℝ,
        S.indicator (fun y ↦ g (y idx))
          (φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_u.symm t, w))) ∂volume =
        (Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦
          ENNReal.ofReal (t ^ (r - 1) / ((r - 1).factorial : ℝ)) *
            ENNReal.ofReal ((1 - t) ^ (n - r) / ((n - r).factorial : ℝ)) * g t) t := by
    intro t
    let Ψ : (Fin (r - 1) → ℝ) × (Fin (n - r) → ℝ) ≃ᵐ ((Fin (r - 1) ⊕ Fin (n - r)) → ℝ) :=
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (r - 1) ⊕ Fin (n - r) ↦ ℝ)).symm
    have hmp_blocks : MeasurePreserving Ψ (volume.prod volume) volume :=
      (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi _).symm
    rw [← hmp_blocks.lintegral_comp_emb Ψ.measurableEmbedding]
    have h_eval_inl : ∀ (f₁ : Unit → ℝ) (f₂ : Fin (r - 1) ⊕ Fin (n - r) → ℝ),
        φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (f₁, f₂)) (e (Sum.inl ())) = f₁ () := by
      intro f₁ f₂
      dsimp only [φ, MeasurableEquiv.arrowCongr', MeasurableEquiv.refl]
      simp [Equiv.arrowCongr', MeasurableEquiv.sumPiEquivProdPi]
    have h_eval_inr : ∀ (f₁ : Unit → ℝ) (f₂ : Fin (r - 1) ⊕ Fin (n - r) → ℝ)
        (z : Fin (r - 1) ⊕ Fin (n - r)),
        φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (f₁, f₂)) (e (Sum.inr z)) = f₂ z := by
      intro f₁ f₂ z
      dsimp only [φ, MeasurableEquiv.arrowCongr', MeasurableEquiv.refl]
      simp [Equiv.arrowCongr', MeasurableEquiv.sumPiEquivProdPi]
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht]
      set S₁ : Set (Fin (r - 1) → ℝ) := {z | StrictMono z ∧ ∀ j, z j ∈ Ioo 0 t}
      set S₂ : Set (Fin (n - r) → ℝ) := {z | StrictMono z ∧ ∀ j, z j ∈ Ioo t 1}
      have hS₁ : MeasurableSet S₁ := measurableSet_strictMono_Ioo_ll (r - 1) 0 t
      have hS₂ : MeasurableSet S₂ := measurableSet_strictMono_Ioo_ll (n - r) t 1
      have hm₁ : Measurable (S₁.indicator (1 : (Fin (r - 1) → ℝ) → ℝ≥0∞)) :=
        measurable_const.indicator hS₁
      have hm₂ : Measurable (S₂.indicator (1 : (Fin (n - r) → ℝ) → ℝ≥0∞)) :=
        measurable_const.indicator hS₂
      have hmem_iff : ∀ b : (Fin (r - 1) → ℝ) × (Fin (n - r) → ℝ),
          φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_u.symm t, Ψ b)) ∈ S ↔
            b.1 ∈ S₁ ∧ b.2 ∈ S₂ := by
        intro b
        let y := φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_u.symm t, Ψ b))
        have hy_t : y (e (Sum.inl ())) = t := h_eval_inl _ _
        have hy_l : ∀ j : Fin (r - 1), y (e (Sum.inr (Sum.inl j))) = b.1 j := fun j ↦
          h_eval_inr _ _ (Sum.inl j)
        have hy_r : ∀ j : Fin (n - r), y (e (Sum.inr (Sum.inr j))) = b.2 j := fun j ↦
          h_eval_inr _ _ (Sum.inr j)
        constructor
        · rintro ⟨hsm, hioo⟩
          refine ⟨⟨fun a b' hab ↦ ?_, fun j ↦ ?_⟩, ⟨fun a b' hab ↦ ?_, fun j ↦ ?_⟩⟩
          · rw [← hy_l a, ← hy_l b']; exact hsm (Fin.mk_lt_mk.mpr hab)
          · rw [← hy_l j, ← hy_t]; exact ⟨(hioo _).1, hsm (Fin.mk_lt_mk.mpr j.isLt)⟩
          · rw [← hy_r a, ← hy_r b']; exact hsm (Fin.mk_lt_mk.mpr (by omega))
          · rw [← hy_r j, ← hy_t]; exact ⟨hsm (Fin.mk_lt_mk.mpr (by omega)), (hioo _).2⟩
        · rintro ⟨⟨hm1, hi1'⟩, ⟨hm2, hi2'⟩⟩
          refine ⟨fun a b' hab ↦ ?_, fun k ↦ ?_⟩
          · obtain ⟨x₁, rfl⟩ := e.surjective a
            obtain ⟨x₂, rfl⟩ := e.surjective b'
            have hval : (e x₁).val < (e x₂).val := hab
            change y (e x₁) < y (e x₂)
            rcases x₁ with ⟨⟩ | (j₁ | j₁) <;> rcases x₂ with ⟨⟩ | (j₂ | j₂) <;>
              dsimp only [e, splitOneOrderStatEquiv, Equiv.coe_fn_mk] at hval <;>
              (try have := j₁.isLt) <;> (try have := j₂.isLt) <;> (try omega) <;>
              simp only [hy_t, hy_l, hy_r]
            · exact (hi2' j₂).1
            · exact (hi1' j₁).2
            · exact hm1 (Fin.mk_lt_mk.mpr hval)
            · exact (hi1' j₁).2.trans (hi2' j₂).1
            · exact hm2 (Fin.mk_lt_mk.mpr (by omega))
          · obtain ⟨x, rfl⟩ := e.surjective k
            change y (e x) ∈ Ioo (0 : ℝ) 1
            rcases x with ⟨⟩ | (j | j) <;> simp only [hy_t, hy_l, hy_r]
            · exact ht
            · exact ⟨(hi1' j).1, (hi1' j).2.trans ht.2⟩
            · exact ⟨ht.1.trans (hi2' j).1, (hi2' j).2⟩
      have hrew : ∀ b : (Fin (r - 1) → ℝ) × (Fin (n - r) → ℝ),
          S.indicator (fun y ↦ g (y idx))
            (φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_u.symm t, Ψ b))) =
          S₁.indicator 1 b.1 * S₂.indicator 1 b.2 * g t := by
        intro b
        by_cases hb : φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_u.symm t, Ψ b)) ∈ S
        · have hparts := (hmem_iff b).mp hb
          have hy_idx : φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_u.symm t, Ψ b)) idx = t :=
            h_eval_inl _ _
          rw [indicator_of_mem hb, hy_idx, indicator_of_mem hparts.1, indicator_of_mem hparts.2]
          simp
        · rw [indicator_of_notMem hb]
          have hnparts := mt (hmem_iff b).mpr hb
          by_cases h1 : b.1 ∈ S₁
          · have h2 : b.2 ∉ S₂ := fun h2 ↦ hnparts ⟨h1, h2⟩
            rw [indicator_of_notMem h2]; simp
          · rw [indicator_of_notMem h1]; simp
      simp_rw [hrew]
      rw [lintegral_prod]
      swap
      · exact (by fun_prop : Measurable
            (fun a : (Fin (r - 1) → ℝ) × (Fin (n - r) → ℝ) ↦
              S₁.indicator 1 a.1 * S₂.indicator 1 a.2 * g t)).aemeasurable
      have h_in : ∀ b1 : Fin (r - 1) → ℝ,
          ∫⁻ b2 : Fin (n - r) → ℝ, S₁.indicator 1 b1 * S₂.indicator 1 b2 * g t ∂volume =
          (S₁.indicator 1 b1 * g t) *
            ENNReal.ofReal ((1 - t) ^ (n - r) / ((n - r).factorial : ℝ)) := by
        intro b1
        have hp : ∀ b2 : Fin (n - r) → ℝ,
            S₁.indicator 1 b1 * S₂.indicator 1 b2 * g t =
              (S₁.indicator 1 b1 * g t) * S₂.indicator 1 b2 := fun _ ↦ by ring
        simp_rw [hp]
        rw [lintegral_const_mul _ hm₂, lintegral_strictMono_Ioo_ll (n - r) ht.2.le]
      simp_rw [h_in]
      have hp2 : ∀ b1 : Fin (r - 1) → ℝ,
          (S₁.indicator 1 b1 * g t) *
            ENNReal.ofReal ((1 - t) ^ (n - r) / ((n - r).factorial : ℝ)) =
          (g t * ENNReal.ofReal ((1 - t) ^ (n - r) / ((n - r).factorial : ℝ))) *
            S₁.indicator 1 b1 := fun _ ↦ by ring
      simp_rw [hp2]
      rw [lintegral_const_mul _ hm₁, lintegral_strictMono_Ioo_ll (r - 1) ht.1.le, sub_zero]
      ring
    · rw [indicator_of_notMem ht]
      have hzero : ∀ b,
          S.indicator (fun y ↦ g (y idx))
            (φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_u.symm t, Ψ b))) = 0 := by
        intro b
        apply indicator_of_notMem
        intro hy
        apply ht
        have hy_idx : φ ((MeasurableEquiv.sumPiEquivProdPi _).symm (e_u.symm t, Ψ b)) idx = t :=
          h_eval_inl _ _
        simpa [hy_idx] using hy.2 idx
      simp_rw [hzero]
      exact lintegral_zero
  simp_rw [hblocks]
  have hmeas_int : Measurable (fun t : ℝ ↦
      ENNReal.ofReal (t ^ (r - 1) / ((r - 1).factorial : ℝ)) *
        ENNReal.ofReal ((1 - t) ^ (n - r) / ((n - r).factorial : ℝ)) * g t) :=
    ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (ENNReal.measurable_ofReal.comp (by fun_prop))).mul hg
  rw [lintegral_indicator measurableSet_Ioo,
    ← lintegral_const_mul _ hmeas_int]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1 : 0 ≤ t ^ (r - 1) / ((r - 1).factorial : ℝ) :=
    div_nonneg (pow_nonneg ht.1.le _) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (1 - t) ^ (n - r) / ((n - r).factorial : ℝ) :=
    div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2.le) _) (Nat.cast_nonneg _)
  rw [← ENNReal.ofReal_natCast, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

private lemma integral_beta_poly (r m : ℕ) (hr : 1 ≤ r) :
    ∫ t in Ioo (0 : ℝ) 1,
      ((r + m).factorial : ℝ) / (((r - 1).factorial : ℝ) * (m.factorial : ℝ)) *
        t ^ (r - 1) * (1 - t) ^ m = 1 := by
  have h1 := lintegral_uniform_orderStat (r := r) (n := r + m) hr (by omega)
    (g := fun _ ↦ 1) measurable_const
  have hprob : (∫⁻ _ : Fin (r + m) → ℝ, (1 : ℝ≥0∞)
      ∂(Measure.pi fun _ : Fin (r + m) ↦ uniformMeasure 0 1)) = 1 := by
    rw [lintegral_one, measure_univ]
  rw [hprob] at h1
  simp only [mul_one, Nat.add_sub_cancel_left] at h1
  rw [integral_eq_lintegral_of_nonneg_ae]
  · rw [← h1]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1' : 0 ≤ t ^ (r - 1) := pow_nonneg ht.1.le _
    have h2' : 0 ≤ (1 - t) ^ m := pow_nonneg (sub_nonneg.mpr ht.2.le) _
    positivity
  · exact ((Continuous.integrableOn_Ioc (by fun_prop)).mono_set
      Ioo_subset_Ioc_self).aestronglyMeasurable

private lemma integrableOn_and_integral_Ioo_of_tendsto_Icc {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1))
    (hf_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t) {L : ℝ} (hL : 0 ≤ L)
    (htend : Tendsto (fun k : ℕ ↦ ∫ t in (1 / ((k : ℝ) + 3))..(1 - 1 / ((k : ℝ) + 3)), f t)
      atTop (𝓝 L)) :
    IntegrableOn f (Ioo (0 : ℝ) 1) ∧ ∫ t in Ioo (0 : ℝ) 1, f t = L := by
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
  let b : ℕ → ℝ := fun k ↦ 1 - a k
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp only [a]; positivity
  have hab : ∀ k, a k < b k := fun k ↦ by
    dsimp only [b, a]
    have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1 / ((k : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk
    linarith
  have ha_anti : Antitone a := fun m n hmn ↦
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hb_mono : Monotone b := fun m n hmn ↦ sub_le_sub_left (ha_anti hmn) 1
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hb_lim : Tendsto b atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ha_lim
  let g : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ ENNReal.ofReal ((Ioc (a k) (b k)).indicator f t)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    ENNReal.measurable_ofReal.comp (hf_meas.indicator measurableSet_Ioc)
  have hg_mono : Monotone g := by
    intro m n hmn t
    apply ENNReal.ofReal_le_ofReal
    have hsub : Ioc (a m) (b m) ⊆ Ioc (a n) (b n) :=
      Ioc_subset_Ioc (ha_anti hmn) (hb_mono hmn)
    by_cases htm : t ∈ Ioc (a m) (b m)
    · rw [indicator_of_mem htm, indicator_of_mem (hsub htm)]
    · rw [indicator_of_notMem htm]
      by_cases htn : t ∈ Ioc (a n) (b n)
      · rw [indicator_of_mem htn]
        exact hf_nonneg t ⟨lt_of_le_of_lt (ha_pos n).le htn.1,
          lt_of_le_of_lt htn.2 (sub_lt_self 1 (ha_pos n))⟩
      · rw [indicator_of_notMem htn]
  have hsup_eq : (⨆ k, g k) = fun t : ℝ ↦ ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator f t) := by
    ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht]
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp ha_lim).2 t ht.1)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hb_lim).1 t ht.2)
      let N := max N₁ N₂
      have htN : t ∈ Ioc (a N) (b N) :=
        ⟨hN₁ N (le_max_left _ _), (hN₂ N (le_max_right _ _)).le⟩
      have hge : ENNReal.ofReal (f t) ≤ (⨆ k, g k) t := by
        rw [iSup_apply]
        refine le_iSup_of_le N ?_
        dsimp only [g]; rw [indicator_of_mem htN]
      have hle : (⨆ k, g k) t ≤ ENNReal.ofReal (f t) := by
        rw [iSup_apply]
        refine iSup_le fun k ↦ ?_
        dsimp only [g]
        by_cases htk : t ∈ Ioc (a k) (b k)
        · rw [indicator_of_mem htk]
        · rw [indicator_of_notMem htk, ENNReal.ofReal_zero]; exact zero_le
      exact le_antisymm hle hge
    · rw [indicator_of_notMem ht]
      have hz : ∀ k, g k t = 0 := by
        intro k
        dsimp only [g]
        rw [indicator_of_notMem, ENNReal.ofReal_zero]
        intro htk
        exact ht ⟨lt_of_le_of_lt (ha_pos k).le htk.1,
          lt_of_le_of_lt htk.2 (sub_lt_self 1 (ha_pos k))⟩
      rw [iSup_apply]
      simp [hz]
  have hlint_k : ∀ k, ∫⁻ t, g k t ∂volume = ENNReal.ofReal (∫ t in (a k)..(b k), f t) := by
    intro k
    dsimp only [g]
    have hsub : Icc (a k) (b k) ⊆ Ioo (0 : ℝ) 1 :=
      Icc_subset_Ioo (ha_pos k) (sub_lt_self 1 (ha_pos k))
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [intervalIntegral.integral_of_le (hab k).le, integral_indicator measurableSet_Ioc]
    · exact ((hf_cont.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc
    · filter_upwards with t
      by_cases htk : t ∈ Ioc (a k) (b k)
      · rw [indicator_of_mem htk]
        exact hf_nonneg t ⟨lt_of_le_of_lt (ha_pos k).le htk.1,
          lt_of_le_of_lt htk.2 (sub_lt_self 1 (ha_pos k))⟩
      · rw [indicator_of_notMem htk]; exact le_rfl
  have hlint_sup : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (f t) ∂volume) = ENNReal.ofReal L := by
    have h1 : (∫⁻ t, (⨆ k, g k) t ∂volume) = ⨆ k, ∫⁻ t, g k t ∂volume := by
      simp_rw [iSup_apply]
      exact lintegral_iSup hg_meas hg_mono
    rw [hsup_eq] at h1
    have h2 : (fun t : ℝ ↦ ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator f t)) =
        (Ioo (0 : ℝ) 1).indicator (fun t ↦ ENNReal.ofReal (f t)) := by
      ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht]
    rw [h2, lintegral_indicator measurableSet_Ioo] at h1
    simp_rw [hlint_k] at h1
    have hlim_enn : Tendsto (fun k ↦ ENNReal.ofReal (∫ t in (a k)..(b k), f t))
        atTop (𝓝 (ENNReal.ofReal L)) :=
      (ENNReal.continuous_ofReal.tendsto L).comp htend
    have hmono_int : Monotone (fun k ↦ ENNReal.ofReal (∫ t in (a k)..(b k), f t)) := by
      intro m n hmn
      dsimp only
      rw [← hlint_k m, ← hlint_k n]
      exact lintegral_mono (hg_mono hmn)
    exact h1.trans (tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) hlim_enn)
  have hint : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · rw [hlint_sup]; exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hf_nonneg t ht
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae]
  · rw [hlint_sup, ENNReal.toReal_ofReal hL]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hf_nonneg t ht
  · exact hint.aestronglyMeasurable

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma integral_beta_neg_log : ∀ (r m : ℕ), 1 ≤ r →
    IntegrableOn (fun t : ℝ ↦
      ((r + m).factorial : ℝ) / (((r - 1).factorial : ℝ) * (m.factorial : ℝ)) *
        t ^ (r - 1) * (1 - t) ^ m * (-Real.log t)) (Ioo (0 : ℝ) 1) ∧
    ∫ t in Ioo (0 : ℝ) 1,
      ((r + m).factorial : ℝ) / (((r - 1).factorial : ℝ) * (m.factorial : ℝ)) *
        t ^ (r - 1) * (1 - t) ^ m * (-Real.log t) =
      harmonicNumber (r + m) - harmonicNumber (r - 1)
  | 0, _, hr => absurd hr (by omega)
  | 1, m, _ => by
    have hsimp : (fun t : ℝ ↦
        ((1 + m).factorial : ℝ) / (((1 - 1).factorial : ℝ) * (m.factorial : ℝ)) *
          t ^ (1 - 1) * (1 - t) ^ m * (-Real.log t)) =
        fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-Real.log t) := by
      ext t
      have hfac : ((1 + m).factorial : ℝ) / (m.factorial : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.add_comm 1 m, Nat.factorial_succ, Nat.cast_mul]
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        simp [hmf]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one]
      rw [hfac]
    rw [hsimp]
    let G : ℝ → ℝ := fun t ↦
      (1 - (1 - t) ^ (m + 1)) * (-Real.log t) -
        ∑ j ∈ Finset.range (m + 1), (1 - t) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt G (((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-Real.log t)) t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
      have hd_pow : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (1 - t) ^ m) t := by
        have h1 := ((hasDerivAt_pow (m + 1) (1 - t)).comp t hd_sub).const_sub 1
        refine h1.congr_deriv ?_
        simp
      have hd_log : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-t⁻¹) t :=
        (Real.hasDerivAt_log ht0).neg
      have hd_sum : HasDerivAt
          (fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 1), (1 - x) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
          (-∑ j ∈ Finset.range (m + 1), (1 - t) ^ j) t := by
        have hterm : ∀ j ∈ Finset.range (m + 1),
            HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
              (-(1 - t) ^ j) t := by
          intro j _
          have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          have h1 := ((hasDerivAt_pow (j + 1) (1 - t)).comp t hd_sub).div_const ((j + 1 : ℕ) : ℝ)
          refine h1.congr_deriv ?_
          simp only [Nat.add_sub_cancel]
          field_simp [hj1]
        have hsum_fn :
            (fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 1), (1 - x) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) =
            ∑ j ∈ Finset.range (m + 1), fun x : ℝ ↦ (1 - x) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) := by
          ext x; simp
        rw [hsum_fn]
        refine (HasDerivAt.sum hterm).congr_deriv ?_
        rw [Finset.sum_neg_distrib]
      refine (hd_pow.mul hd_log |>.sub hd_sum).congr_deriv ?_
      have hgeom : 1 - (1 - t) ^ (m + 1) = t * ∑ j ∈ Finset.range (m + 1), (1 - t) ^ j := by
        have hg := geom_sum_mul_neg (1 - t) (m + 1)
        have h1t : 1 - (1 - t) = t := by ring
        rw [h1t] at hg
        linarith
      rw [hgeom]
      field_simp [ht0]
      ring
    let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    let b : ℕ → ℝ := fun k ↦ 1 - a k
    have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp only [a]; positivity
    have hab : ∀ k, a k < b k := fun k ↦ by
      dsimp only [b, a]
      have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk
      linarith
    have ha_lim : Tendsto a atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hb_lim : Tendsto b atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim
    have hcont : ContinuousOn (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-Real.log t))
        (Ioo (0 : ℝ) 1) := by
      intro t ht
      exact ((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow m)).mul
        (Real.continuousAt_log ht.1.ne').neg).continuousWithinAt
    have hint_k : ∀ k : ℕ,
        ∫ t in (a k)..(b k), ((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-Real.log t) =
          G (b k) - G (a k) := by
      intro k
      have hsub : Set.uIcc (a k) (b k) ⊆ Ioo (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (hab k).le]
        exact Icc_subset_Ioo (ha_pos k) (sub_lt_self 1 (ha_pos k))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hderiv t (hsub ht))
        ((hcont.mono hsub).intervalIntegrable)
    have hGb : Tendsto (fun k : ℕ ↦ G (b k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - b k) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb_lim
      have h2 : Tendsto (fun k : ℕ ↦ (1 - (1 - b k) ^ (m + 1)) * (-Real.log (b k)))
          atTop (𝓝 ((1 - (0 : ℝ) ^ (m + 1)) * (-Real.log 1))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.pow (m + 1))).mul
          ((Real.continuousAt_log one_ne_zero).tendsto.comp hb_lim).neg
      have h3 : Tendsto (fun k : ℕ ↦
          ∑ j ∈ Finset.range (m + 1), (1 - b k) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
          atTop (𝓝 (∑ j ∈ Finset.range (m + 1), (0 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) :=
        tendsto_finset_sum_nhds _ fun j _ ↦ (h1.pow (j + 1)).div_const _
      simpa [G] using h2.sub h3
    have hGa : Tendsto (fun k : ℕ ↦ G (a k)) atTop (𝓝 (-harmonicNumber (m + 1))) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - a k) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim
      have hlog_mul : Tendsto (fun k : ℕ ↦ a k * Real.log (a k)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp ha_lim
      have hterm1 : Tendsto (fun k : ℕ ↦ (1 - (1 - a k) ^ (m + 1)) * (-Real.log (a k)))
          atTop (𝓝 0) := by
        have heq : ∀ k : ℕ, (1 - (1 - a k) ^ (m + 1)) * (-Real.log (a k)) =
            -(∑ j ∈ Finset.range (m + 1), (1 - a k) ^ j) * (a k * Real.log (a k)) := by
          intro k
          have hg := geom_sum_mul_neg (1 - a k) (m + 1)
          have h1a : 1 - (1 - a k) = a k := by ring
          rw [h1a] at hg
          have hsub_a : 1 - (1 - a k) ^ (m + 1) =
              a k * ∑ j ∈ Finset.range (m + 1), (1 - a k) ^ j := by linarith
          rw [hsub_a]; ring
        simp_rw [heq]
        have hsum_lim : Tendsto (fun k : ℕ ↦ -(∑ j ∈ Finset.range (m + 1), (1 - a k) ^ j))
            atTop (𝓝 (-(∑ j ∈ Finset.range (m + 1), (1 : ℝ) ^ j))) :=
          (tendsto_finset_sum_nhds _ fun j _ ↦ h1.pow j).neg
        simpa using hsum_lim.mul hlog_mul
      have hterm2 : Tendsto (fun k : ℕ ↦
          ∑ j ∈ Finset.range (m + 1), (1 - a k) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))
          atTop (𝓝 (harmonicNumber (m + 1))) := by
        have hlim := tendsto_finset_sum_nhds (Finset.range (m + 1)) fun j _ ↦
          (h1.pow (j + 1)).div_const ((j + 1 : ℕ) : ℝ)
        have hval : ∀ k : ℕ, (∑ j ∈ Finset.range k, (1 : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) =
            harmonicNumber k := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, ihk, harmonicNumber_succ]
            simp
        rwa [hval (m + 1)] at hlim
      simpa [G] using hterm1.sub hterm2
    have hL : 0 ≤ harmonicNumber (1 + m) - harmonicNumber (1 - 1) := by
      have hpos := harmonicNumber_sub_pos (Nat.le_refl 1) (show 2 ≤ m + 2 by omega)
      have h1m : 1 * (m + 2) - 1 = 1 + m := by omega
      rw [h1m] at hpos
      exact le_of_lt hpos
    have htend : Tendsto (fun k : ℕ ↦
        ∫ t in a k..b k, ((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-Real.log t))
        atTop (𝓝 (harmonicNumber (1 + m) - harmonicNumber (1 - 1))) := by
      simp_rw [hint_k]
      have hlim_eq : (0 : ℝ) - -harmonicNumber (m + 1) =
          harmonicNumber (1 + m) - harmonicNumber (1 - 1) := by
        simp [Nat.add_comm 1 m]
      rw [← hlim_eq]
      exact hGb.sub hGa
    exact integrableOn_and_integral_Ioo_of_tendsto_Icc (by fun_prop) hcont
      (fun t ht ↦ by
        have h1' : 0 ≤ (1 - t) ^ m := pow_nonneg (sub_nonneg.mpr ht.2.le) _
        have h2' : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
        positivity)
      hL htend
  | r' + 2, m, _ => by
    set r := r' + 1
    have hr1 : 1 ≤ r := by omega
    have ih := integral_beta_neg_log r (m + 1) hr1
    have hadd_eq : r + (m + 1) = r + 1 + m := by omega
    rw [hadd_eq] at ih
    let c : ℝ := ((r + 1 + m).factorial : ℝ) / ((r.factorial : ℝ) * (m.factorial : ℝ))
    let H : ℝ → ℝ := fun t ↦ c * t ^ r * (1 - t) ^ (m + 1) * (-Real.log t)
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt H
          (((m + 1 : ℕ) : ℝ) *
            (((r + 1 + m).factorial : ℝ) / (((r - 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) *
                t ^ (r - 1) * (1 - t) ^ (m + 1) * (-Real.log t) -
              ((r + 1 + m).factorial : ℝ) / ((r.factorial : ℝ) * (m.factorial : ℝ)) *
                t ^ r * (1 - t) ^ m * (-Real.log t) -
              (r : ℝ)⁻¹ * (((r + 1 + m).factorial : ℝ) /
                (((r - 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) *
                t ^ (r - 1) * (1 - t) ^ (m + 1)))) t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd1 : HasDerivAt (fun x : ℝ ↦ c * x ^ r) (c * ((r : ℝ) * t ^ (r - 1))) t :=
        (hasDerivAt_pow r t).const_mul c
      have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m + 1))
          (-(((m + 1 : ℕ) : ℝ) * (1 - t) ^ m)) t := by
        have h := (hasDerivAt_pow (m + 1) (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
        refine h.congr_deriv ?_
        simp
      have hd3 : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-t⁻¹) t :=
        (Real.hasDerivAt_log ht0).neg
      have htot := ((hd1.mul hd2).mul hd3)
      refine htot.congr_deriv ?_
      dsimp only [Pi.mul_apply]
      have hfac_r : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
        have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
        conv_lhs => rw [hr_eq]
        rw [Nat.factorial_succ, Nat.cast_mul, ← hr_eq]
      have hfac_m : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have htr : t ^ r = t * t ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
      dsimp only [c]
      rw [hfac_r, hfac_m, htr]
      have hrf : ((r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hr_ne, hm1_ne, hrf, hmf, ht0]
      ring
    let f : ℝ → ℝ := fun t ↦
      ((r + 1 + m).factorial : ℝ) / (((r + 1 - 1).factorial : ℝ) * (m.factorial : ℝ)) *
        t ^ (r + 1 - 1) * (1 - t) ^ m * (-Real.log t)
    have hcont : ContinuousOn f (Ioo (0 : ℝ) 1) := by
      intro t ht
      dsimp only [f]
      exact (((continuousAt_const.mul (continuousAt_id.pow _)).mul
        ((continuousAt_const.sub continuousAt_id).pow m)).mul
        (Real.continuousAt_log ht.1.ne').neg).continuousWithinAt
    let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    let b : ℕ → ℝ := fun k ↦ 1 - a k
    have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp only [a]; positivity
    have hab : ∀ k, a k < b k := fun k ↦ by
      dsimp only [b, a]
      have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk
      linarith
    have ha_lim : Tendsto a atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hb_lim : Tendsto b atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim
    let g1 : ℝ → ℝ := fun t ↦
      ((r + 1 + m).factorial : ℝ) / (((r - 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) *
        t ^ (r - 1) * (1 - t) ^ (m + 1) * (-Real.log t)
    let g2 : ℝ → ℝ := fun t ↦
      (r : ℝ)⁻¹ * (((r + 1 + m).factorial : ℝ) /
        (((r - 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) *
        t ^ (r - 1) * (1 - t) ^ (m + 1))
    have hg1_int : IntegrableOn g1 (Ioo (0 : ℝ) 1) := ih.1
    have hg2_cont : Continuous g2 := by
      dsimp only [g2]; fun_prop
    have hg2_int : IntegrableOn g2 (Ioo (0 : ℝ) 1) :=
      hg2_cont.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self
    have hint_k : ∀ k : ℕ, ∫ t in (a k)..(b k), f t =
        (∫ t in (a k)..(b k), (g1 t - g2 t)) - (H (b k) - H (a k)) / ((m + 1 : ℕ) : ℝ) := by
      intro k
      have hsub_u : Set.uIcc (a k) (b k) ⊆ Ioo (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (hab k).le]
        exact Icc_subset_Ioo (ha_pos k) (sub_lt_self 1 (ha_pos k))
      have h_g12_ii : IntervalIntegrable (fun t ↦ g1 t - g2 t) volume (a k) (b k) :=
        ((hg1_int.sub hg2_int).mono_set hsub_u).intervalIntegrable
      have h_f_ii : IntervalIntegrable f volume (a k) (b k) :=
        (hcont.mono hsub_u).intervalIntegrable
      have hfeq : ∀ t : ℝ, ((m + 1 : ℕ) : ℝ) * (g1 t - g2 t - f t) =
          ((m + 1 : ℕ) : ℝ) *
            (((r + 1 + m).factorial : ℝ) / (((r - 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) *
                t ^ (r - 1) * (1 - t) ^ (m + 1) * (-Real.log t) -
              ((r + 1 + m).factorial : ℝ) / ((r.factorial : ℝ) * (m.factorial : ℝ)) *
                t ^ r * (1 - t) ^ m * (-Real.log t) -
              (r : ℝ)⁻¹ * (((r + 1 + m).factorial : ℝ) /
                (((r - 1).factorial : ℝ) * ((m + 1).factorial : ℝ)) *
                t ^ (r - 1) * (1 - t) ^ (m + 1))) := by
        intro t; dsimp only [f, g1, g2]; simp only [Nat.add_sub_cancel]; ring
      have h_int_eq :
          ∫ t in (a k)..(b k), ((m + 1 : ℕ) : ℝ) * (g1 t - g2 t - f t) =
            H (b k) - H (a k) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hderiv t (hsub_u ht))
          (IntervalIntegrable.congr_ae ((h_g12_ii.sub h_f_ii).const_mul ((m + 1 : ℕ) : ℝ))
            (Filter.Eventually.of_forall hfeq))
        simpa only [← hfeq] using hftc
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub h_g12_ii h_f_ii] at h_int_eq
      rw [← mul_left_inj' hm1_ne]
      have hmul_rhs :
          ((∫ t in (a k)..(b k), (g1 t - g2 t)) - (H (b k) - H (a k)) / ((m + 1 : ℕ) : ℝ)) *
            ((m + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (∫ t in (a k)..(b k), (g1 t - g2 t)) - (H (b k) - H (a k)) := by
        field_simp [hm1_ne]
      rw [hmul_rhs, mul_comm]
      linarith
    have hH_b : Tendsto (fun k : ℕ ↦ H (b k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - b k) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb_lim
      have hlim :=
        ((((tendsto_const_nhds (x := c)).mul (hb_lim.pow r)).mul (h1.pow (m + 1))).mul
          ((Real.continuousAt_log one_ne_zero).tendsto.comp hb_lim).neg)
      simpa [H] using hlim
    have hH_a : Tendsto (fun k : ℕ ↦ H (a k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - a k) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim
      have hlog_mul : Tendsto (fun k : ℕ ↦ a k * Real.log (a k)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp ha_lim
      have heq : ∀ k : ℕ, H (a k) =
          -(c * (a k) ^ (r - 1) * (1 - a k) ^ (m + 1)) * (a k * Real.log (a k)) := by
        intro k
        have har : (a k) ^ r = a k * (a k) ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
        dsimp only [H]; rw [har]; ring
      simp_rw [heq]
      have hpref :=
        ((((tendsto_const_nhds (x := c)).mul (ha_lim.pow (r - 1))).mul (h1.pow (m + 1))).neg)
      simpa using hpref.mul hlog_mul
    have hg_diff_lim : Tendsto (fun k : ℕ ↦ ∫ t in (a k)..(b k), (g1 t - g2 t))
        atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, (g1 t - g2 t))) := by
      have h_int_ab : ∀ k : ℕ, ∫ t in (a k)..(b k), (g1 t - g2 t) =
          ∫ t in Ioo (0 : ℝ) 1, (Ioc (a k) (b k)).indicator (fun x ↦ g1 x - g2 x) t := by
        intro k
        rw [intervalIntegral.integral_of_le (hab k).le, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Ioc_subset_Ioo (ha_pos k).le (sub_lt_self 1 (ha_pos k)))]
      simp_rw [h_int_ab]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |g1 x - g2 x|)
        (Eventually.of_forall fun k ↦
          ((hg1_int.sub hg2_int).aestronglyMeasurable.indicator measurableSet_Ioc))
        (Eventually.of_forall fun k ↦ ?_) (hg1_int.sub hg2_int).abs ?_
      · filter_upwards with x
        by_cases hxk : x ∈ Ioc (a k) (b k)
        · rw [indicator_of_mem hxk, Real.norm_eq_abs]
        · rw [indicator_of_notMem hxk, norm_zero]; exact abs_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp ha_lim).2 x hx.1)
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hb_lim).1 x hx.2)
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_ge_atTop (max N₁ N₂)] with k hk
        have hmem : x ∈ Ioc (a k) (b k) :=
          ⟨hN₁ k (le_trans (le_max_left _ _) hk), (hN₂ k (le_trans (le_max_right _ _) hk)).le⟩
        exact indicator_of_mem hmem _
    have hg_val : (∫ t in Ioo (0 : ℝ) 1, (g1 t - g2 t)) =
        harmonicNumber (r + 1 + m) - harmonicNumber (r + 1 - 1) := by
      rw [integral_sub hg1_int hg2_int, ih.2]
      have hg2_val : (∫ t in Ioo (0 : ℝ) 1, g2 t) = (r : ℝ)⁻¹ := by
        dsimp only [g2]
        rw [integral_const_mul, ← hadd_eq, integral_beta_poly r (m + 1) hr1, mul_one]
      have hr_succ : harmonicNumber r = harmonicNumber (r - 1) + (r : ℝ)⁻¹ := by
        have hsub : r - 1 + 1 = r := Nat.sub_add_cancel hr1
        calc harmonicNumber r = harmonicNumber (r - 1 + 1) := by rw [hsub]
          _ = harmonicNumber (r - 1) + ((r - 1 + 1 : ℕ) : ℝ)⁻¹ := harmonicNumber_succ (r - 1)
          _ = harmonicNumber (r - 1) + (r : ℝ)⁻¹ := by rw [hsub]
      rw [hg2_val, Nat.add_sub_cancel r 1, hr_succ]; ring
    have htend : Tendsto (fun k : ℕ ↦ ∫ t in (a k)..(b k), f t)
        atTop (𝓝 (harmonicNumber (r + 1 + m) - harmonicNumber (r + 1 - 1))) := by
      simp_rw [hint_k]
      have hlim := hg_diff_lim.sub ((hH_b.sub hH_a).div_const ((m + 1 : ℕ) : ℝ))
      rwa [hg_val, sub_zero, zero_div, sub_zero] at hlim
    have hf_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t := by
      intro t ht
      dsimp only [f]
      have h1' : 0 ≤ t ^ (r + 1 - 1) := pow_nonneg ht.1.le _
      have h2' : 0 ≤ (1 - t) ^ m := pow_nonneg (sub_nonneg.mpr ht.2.le) _
      have h3' : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
      positivity
    have hL : 0 ≤ harmonicNumber (r + 1 + m) - harmonicNumber (r + 1 - 1) := by
      refine ge_of_tendsto' htend fun k ↦ ?_
      have hsub : Ioc (a k) (b k) ⊆ Ioo (0 : ℝ) 1 :=
        Ioc_subset_Ioo (ha_pos k).le (sub_lt_self 1 (ha_pos k))
      rw [intervalIntegral.integral_of_le (hab k).le]
      exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hf_nonneg t (hsub ht)
    exact integrableOn_and_integral_Ioo_of_tendsto_Icc (by fun_prop) hcont hf_nonneg hL htend

/-- Integrability of `-log U_{(r, n)}` (`1 ≤ r ≤ n`) under `n` i.i.d. `Uniform(0, 1)` variables. -/
theorem integrable_neg_log_uniform_orderStat {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Integrable (fun u : Fin n → ℝ ↦ -Real.log (TauCeti.orderStatistic ⟨r - 1, by omega⟩ u))
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := by
  let μ_U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hmeas_log_os : Measurable
      (fun u : Fin n → ℝ ↦ -Real.log (TauCeti.orderStatistic ⟨r - 1, by omega⟩ u)) :=
    (Real.measurable_log.comp (TauCeti.measurable_orderStatistic _)).neg
  have hae_ioo : ∀ᵐ u : Fin n → ℝ ∂μ_U, ∀ j : Fin n, u j ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ uniformMeasure 0 1) j).quasiMeasurePreserving.ae
      ae_mem_Ioo_zero_one_uniformMeasure
  have hae_stat : ∀ᵐ u : Fin n → ℝ ∂μ_U,
      TauCeti.orderStatistic ⟨r - 1, by omega⟩ u ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hae_ioo] with u hu
    have hsort : TauCeti.orderStatistic ⟨r - 1, by omega⟩ u =
        u (Tuple.sort u ⟨r - 1, by omega⟩) := TauCeti.orderStatistic_def _ u
    rw [hsort]
    exact hu _
  have hbeta := integral_beta_neg_log r (n - r) hr
  have hr_add : r + (n - r) = n := Nat.add_sub_of_le hrn
  rw [hr_add] at hbeta
  have hnonneg_ae : 0 ≤ᵐ[μ_U] fun u : Fin n → ℝ ↦
      -Real.log (TauCeti.orderStatistic ⟨r - 1, by omega⟩ u) := by
    filter_upwards [hae_stat] with u hu
    exact neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
  refine ⟨hmeas_log_os.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnonneg_ae]
  dsimp only [μ_U]
  rw [lintegral_uniform_orderStat hr hrn (g := fun t : ℝ ↦ ENNReal.ofReal (-Real.log t))
      (ENNReal.measurable_ofReal.comp Real.measurable_log.neg)]
  have hcongr : (∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((n.factorial : ℝ) /
        (((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ)) *
        t ^ (r - 1) * (1 - t) ^ (n - r)) * ENNReal.ofReal (-Real.log t)) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((n.factorial : ℝ) /
          (((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ)) *
          t ^ (r - 1) * (1 - t) ^ (n - r) * (-Real.log t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1' : 0 ≤ (n.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ)) *
        t ^ (r - 1) * (1 - t) ^ (n - r) := by
      have : 0 ≤ t ^ (r - 1) := pow_nonneg ht.1.le _
      have : 0 ≤ (1 - t) ^ (n - r) := pow_nonneg (sub_nonneg.mpr ht.2.le) _
      positivity
    exact (ENNReal.ofReal_mul h1').symm
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hbeta.1, hbeta.2]
  · exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have : 0 ≤ t ^ (r - 1) := pow_nonneg ht.1.le _
    have : 0 ≤ (1 - t) ^ (n - r) := pow_nonneg (sub_nonneg.mpr ht.2.le) _
    have : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    positivity

/-- Exact expectation of `-log U_{(r, n)}` for the `r`-th order statistic (`1 ≤ r ≤ n`) of `n`
i.i.d. `Uniform(0, 1)` random variables: equals `H_n - H_{r - 1}`. -/
theorem integral_neg_log_uniform_orderStat {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫ u : Fin n → ℝ, -Real.log (TauCeti.orderStatistic ⟨r - 1, by omega⟩ u)
      ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) =
    harmonicNumber n - harmonicNumber (r - 1) := by
  let μ_U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hmeas_log_os : Measurable
      (fun u : Fin n → ℝ ↦ -Real.log (TauCeti.orderStatistic ⟨r - 1, by omega⟩ u)) :=
    (Real.measurable_log.comp (TauCeti.measurable_orderStatistic _)).neg
  have hae_ioo : ∀ᵐ u : Fin n → ℝ ∂μ_U, ∀ j : Fin n, u j ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ uniformMeasure 0 1) j).quasiMeasurePreserving.ae
      ae_mem_Ioo_zero_one_uniformMeasure
  have hae_stat : ∀ᵐ u : Fin n → ℝ ∂μ_U,
      TauCeti.orderStatistic ⟨r - 1, by omega⟩ u ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hae_ioo] with u hu
    have hsort : TauCeti.orderStatistic ⟨r - 1, by omega⟩ u =
        u (Tuple.sort u ⟨r - 1, by omega⟩) := TauCeti.orderStatistic_def _ u
    rw [hsort]
    exact hu _
  have hbeta := integral_beta_neg_log r (n - r) hr
  have hr_add : r + (n - r) = n := Nat.add_sub_of_le hrn
  rw [hr_add] at hbeta
  have hlint : ∫⁻ u : Fin n → ℝ,
      ENNReal.ofReal (-Real.log (TauCeti.orderStatistic ⟨r - 1, by omega⟩ u)) ∂μ_U =
      ENNReal.ofReal (harmonicNumber n - harmonicNumber (r - 1)) := by
    dsimp only [μ_U]
    rw [lintegral_uniform_orderStat hr hrn (g := fun t : ℝ ↦ ENNReal.ofReal (-Real.log t))
        (ENNReal.measurable_ofReal.comp Real.measurable_log.neg)]
    have hcongr : (∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((n.factorial : ℝ) /
          (((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ)) *
          t ^ (r - 1) * (1 - t) ^ (n - r)) * ENNReal.ofReal (-Real.log t)) =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((n.factorial : ℝ) /
            (((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ)) *
            t ^ (r - 1) * (1 - t) ^ (n - r) * (-Real.log t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have h1' : 0 ≤ (n.factorial : ℝ) / (((r - 1).factorial : ℝ) * ((n - r).factorial : ℝ)) *
          t ^ (r - 1) * (1 - t) ^ (n - r) := by
        have : 0 ≤ t ^ (r - 1) := pow_nonneg ht.1.le _
        have : 0 ≤ (1 - t) ^ (n - r) := pow_nonneg (sub_nonneg.mpr ht.2.le) _
        positivity
      exact (ENNReal.ofReal_mul h1').symm
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hbeta.1, hbeta.2]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have : 0 ≤ t ^ (r - 1) := pow_nonneg ht.1.le _
    have : 0 ≤ (1 - t) ^ (n - r) := pow_nonneg (sub_nonneg.mpr ht.2.le) _
    have : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
    positivity
  have hnonneg_ae : 0 ≤ᵐ[μ_U] fun u : Fin n → ℝ ↦
      -Real.log (TauCeti.orderStatistic ⟨r - 1, by omega⟩ u) := by
    filter_upwards [hae_stat] with u hu
    exact neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_ae hmeas_log_os.aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal]
  rw [← hbeta.2]
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have : 0 ≤ t ^ (r - 1) := pow_nonneg ht.1.le _
  have : 0 ≤ (1 - t) ^ (n - r) := pow_nonneg (sub_nonneg.mpr ht.2.le) _
  have : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
  positivity

end Theorem2MeanAndSLLN

end Papers.arxiv_2007_14842
