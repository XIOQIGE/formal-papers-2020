module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00444.MomentPerturbations
public import Papers.arxiv_2012_00444.Assouad

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Minimax Lower Bound for Bounded $p$-th Moment Mixing Measures (Theorem 2.3)

Pairwise squared Hellinger separation $h^2(f_{\bm\alpha}, f_{\bm\beta}) \ge \Upsilon(\bm\alpha,
\bm\beta) / (40 n)$, neighboring $\chi^2$-divergence bound $\chi^2(f_{\bm\alpha} \|
f_{\bm\beta}) \le n^{-1}$ when $\Upsilon(\bm\alpha, \bm\beta) = 1$, and Theorem 2.3
(`hellingerMinimaxRisk_moment_ge_rate`), following Kim and Guntuboyina (*Minimax bounds for
estimating multivariate Gaussian location mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».hellingerMinimaxRisk_moment_ge_rate`: Theorem 2.3 (`\label{lb_pth}`):
  for every dimension `1 ≤ d` and moment order `0 < p`, there exists `c > 0` depending only on
  `d` and `p` such that for all sample sizes `2 ≤ n` and moment bounds `c⁻¹ ≤ K`,
  `ENNReal.ofReal (c * n ^ (-p / (p + d)) * (log n) ^ (-(3 * d / 2))) ≤`
  `hellingerMinimaxRisk d n (gaussianLocationMixturesOf d (momentMixingMeasures d p K))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 2, Theorem 2.3 (`\label{lb_pth}`, lines 460–467) and Section 3.4 (lines 1148–1322):
  `hellingerMinimaxRisk_moment_ge_rate`.

## Formalization notes

See `README.md#formalization-notes` for the `0 < p < 1` WLOG reduction (`main.tex:1274`) and
the `l = 1` integral endpoint (`main.tex:1292`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2012_00444

/-! ### 1. Hellinger Separation and Neighboring Chi-Squared Divergence -/

section MomentHypercubeBounds

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma sqrt_finset_sum_le {ι : Type*} (s : Finset ι) {u : ι → ℝ} (hu : ∀ i ∈ s, 0 ≤ u i) :
    Real.sqrt (∑ i ∈ s, u i) ≤ ∑ i ∈ s, Real.sqrt (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha0 : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, u i :=
        Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
      have hadd : Real.sqrt (u a + ∑ i ∈ s, u i) ≤ Real.sqrt (u a) + Real.sqrt (∑ i ∈ s, u i) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hs0,
            Real.sqrt_nonneg (u a), Real.sqrt_nonneg (∑ i ∈ s, u i)]⟩
      exact hadd.trans
        (add_le_add_right (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)) _)

private lemma one_sub_exp_neg_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    4 / 5 * t ≤ 1 - Real.exp (-t) := by
  have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hinv : Real.exp (-t) ≤ (t + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp_ge
  have hrat : (t + 1)⁻¹ ≤ 1 - 4 / 5 * t := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

private lemma hellingerSqLoss_momentLBPDF_ge {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hn : 3 ≤ n) (hk0 : 3 ≤ momentGridK0 d n p) (hM : 1 ≤ momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p)
    (hspacing : momentLBSpacing d n p / 2 ≤ Real.log (n : ℝ))
    (α β : (Fin d → Fin (momentGridK0 d n p)) → Bool) :
    ENNReal.ofReal ((40 * (n : ℝ))⁻¹ * (hammingDist α β : ℝ)) ≤
      hellingerSqLoss d (momentLBPDF d n p α) (momentLBPDF d n p β) := by
  by_cases hαβ : α = β
  · subst hαβ
    simp
  have hk0_pos : 1 ≤ momentGridK0 d n p := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_pos : 0 < momentGridM d n p := lt_of_lt_of_le zero_lt_one hM
  have hM'_pos : 0 < momentLBSpacing d n p :=
    lt_of_lt_of_le hM_pos (momentGridM_le_momentLBSpacing d n p)
  have hC : 1 / 2 < momentLBNormConst d n p :=
    half_lt_momentLBNormConst d n hp hk0_pos hM_pos hMp
  have hprob_α : IsProbabilityMeasure (momentLBMeasure d n p α) :=
    momentLBMeasure_isProbabilityMeasure d n p hk0_pos α
  have hprob_β : IsProbabilityMeasure (momentLBMeasure d n p β) :=
    momentLBMeasure_isProbabilityMeasure d n p hk0_pos β
  have hpdf_eq : ∀ γ, momentLBPDF d n p γ =
      gaussianLocationMixturePDF d (momentLBMeasure d n p γ) :=
    fun γ ↦ funext (momentLBPDF_def d n p γ)
  have hfα_nn : ∀ x, 0 ≤ momentLBPDF d n p α x := fun x ↦ by
    rw [momentLBPDF_def]
    exact (gaussianLocationMixturePDF_pos d _ x).le
  have hfβ_nn : ∀ x, 0 ≤ momentLBPDF d n p β x := fun x ↦ by
    rw [momentLBPDF_def]
    exact (gaussianLocationMixturePDF_pos d _ x).le
  have hfα_cont : Continuous (momentLBPDF d n p α) := by
    rw [hpdf_eq α]
    exact continuous_gaussianLocationMixturePDF d _
  have hfβ_cont : Continuous (momentLBPDF d n p β) := by
    rw [hpdf_eq β]
    exact continuous_gaussianLocationMixturePDF d _
  have hfα_int : Integrable (momentLBPDF d n p α) volume := by
    rw [hpdf_eq α]
    exact integrable_gaussianLocationMixturePDF d _
  have hfβ_int : Integrable (momentLBPDF d n p β) volume := by
    rw [hpdf_eq β]
    exact integrable_gaussianLocationMixturePDF d _
  rw [hellingerSqLoss_eq_ofReal_integral hfα_nn hfβ_nn
    (integrable_sqrt_sub_sqrt_sq hfα_nn hfβ_nn hfα_int hfβ_int)]
  refine ENNReal.ofReal_le_ofReal ?_
  let ι := Fin d → Fin (momentGridK0 d n p)
  let Φ : ι × ι → ℝ := fun q ↦
    Real.sqrt (momentLBWeight d n p q.1 * momentLBWeight d n p q.2) *
      Real.exp (-‖momentLBCenter d n p α q.1 - momentLBCenter d n p β q.2‖ ^ 2 / 8)
  have hsqrt_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x) ≤
        ∑ q : ι × ι,
          Real.sqrt (momentLBWeight d n p q.1 * momentLBWeight d n p q.2) *
            Real.sqrt (mvNormalDensity d (x - momentLBCenter d n p α q.1) *
              mvNormalDensity d (x - momentLBCenter d n p β q.2)) := by
    intro x
    rw [momentLBPDF_eq_sum d n p hk0_pos α x, momentLBPDF_eq_sum d n p hk0_pos β x,
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    have hprod_eq :
        (∑ q : ι × ι,
          (momentLBWeight d n p q.1 * mvNormalDensity d (x - momentLBCenter d n p α q.1)) *
            (momentLBWeight d n p q.2 * mvNormalDensity d (x - momentLBCenter d n p β q.2))) =
        ∑ q : ι × ι,
          (momentLBWeight d n p q.1 * momentLBWeight d n p q.2) *
            (mvNormalDensity d (x - momentLBCenter d n p α q.1) *
              mvNormalDensity d (x - momentLBCenter d n p β q.2)) :=
      Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hprod_eq]
    calc Real.sqrt (∑ q : ι × ι,
            (momentLBWeight d n p q.1 * momentLBWeight d n p q.2) *
              (mvNormalDensity d (x - momentLBCenter d n p α q.1) *
                mvNormalDensity d (x - momentLBCenter d n p β q.2)))
        ≤ ∑ q : ι × ι,
            Real.sqrt ((momentLBWeight d n p q.1 * momentLBWeight d n p q.2) *
              (mvNormalDensity d (x - momentLBCenter d n p α q.1) *
                mvNormalDensity d (x - momentLBCenter d n p β q.2))) :=
          sqrt_finset_sum_le Finset.univ fun q _ ↦
            mul_nonneg (mul_nonneg (momentLBWeight_pos d n p hk0_pos q.1).le
              (momentLBWeight_pos d n p hk0_pos q.2).le)
              (mul_nonneg (mvNormalDensity_nonneg d _) (mvNormalDensity_nonneg d _))
      _ = ∑ q : ι × ι,
            Real.sqrt (momentLBWeight d n p q.1 * momentLBWeight d n p q.2) *
              Real.sqrt (mvNormalDensity d (x - momentLBCenter d n p α q.1) *
                mvNormalDensity d (x - momentLBCenter d n p β q.2)) :=
          Finset.sum_congr rfl fun q _ ↦
            Real.sqrt_mul (mul_nonneg (momentLBWeight_pos d n p hk0_pos q.1).le
              (momentLBWeight_pos d n p hk0_pos q.2).le) _
  have hsqrt_int_meas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x)) volume :=
    (continuous_sqrt.comp (hfα_cont.mul hfβ_cont)).aestronglyMeasurable
  have hsqrt_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x)) volume := by
    refine ((hfα_int.add hfβ_int).mono' hsqrt_int_meas (.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x) ≤
        momentLBPDF d n p α x + momentLBPDF d n p β x := by
      have h1 : momentLBPDF d n p α x * momentLBPDF d n p β x ≤
          (momentLBPDF d n p α x + momentLBPDF d n p β x) ^ 2 := by
        nlinarith [hfα_nn x, hfβ_nn x]
      calc Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x)
          ≤ Real.sqrt ((momentLBPDF d n p α x + momentLBPDF d n p β x) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = momentLBPDF d n p α x + momentLBPDF d n p β x :=
            Real.sqrt_sq (add_nonneg (hfα_nn x) (hfβ_nn x))
    exact hsq
  have haff_le : ∫ x : EuclideanSpace ℝ (Fin d),
      Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x) ≤ ∑ q : ι × ι, Φ q := by
    have hrhs_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∑ q : ι × ι,
            Real.sqrt (momentLBWeight d n p q.1 * momentLBWeight d n p q.2) *
              Real.sqrt (mvNormalDensity d (x - momentLBCenter d n p α q.1) *
                mvNormalDensity d (x - momentLBCenter d n p β q.2))) volume :=
      integrable_finset_sum' Finset.univ fun q _ ↦
        (integrable_sqrt_mvNormalDensity_mul d _ _).const_mul _
    calc ∫ x : EuclideanSpace ℝ (Fin d),
            Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x)
        ≤ ∫ x : EuclideanSpace ℝ (Fin d),
            ∑ q : ι × ι,
              Real.sqrt (momentLBWeight d n p q.1 * momentLBWeight d n p q.2) *
                Real.sqrt (mvNormalDensity d (x - momentLBCenter d n p α q.1) *
                  mvNormalDensity d (x - momentLBCenter d n p β q.2)) :=
          integral_mono hsqrt_int hrhs_int hsqrt_pt
      _ = ∑ q : ι × ι,
            ∫ x : EuclideanSpace ℝ (Fin d),
              Real.sqrt (momentLBWeight d n p q.1 * momentLBWeight d n p q.2) *
                Real.sqrt (mvNormalDensity d (x - momentLBCenter d n p α q.1) *
                  mvNormalDensity d (x - momentLBCenter d n p β q.2)) :=
          integral_finset_sum' Finset.univ fun q _ ↦
            (integrable_sqrt_mvNormalDensity_mul d _ _).const_mul _
      _ = ∑ q : ι × ι, Φ q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [integral_const_mul, integral_sqrt_mvNormalDensity_mul]
  have hsplit_sum : ∑ q : ι × ι, Φ q =
      (∑ ℓ : ι, Φ (ℓ, ℓ)) + ∑ ℓ : ι, ∑ ℓ' ∈ Finset.univ.erase ℓ, Φ (ℓ, ℓ') := by
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    exact (Finset.add_sum_erase Finset.univ (fun ℓ' ↦ Φ (ℓ, ℓ')) (Finset.mem_univ ℓ)).symm
  have hdiag_bound :
      (hammingDist α β : ℝ) * (20 * (n : ℝ))⁻¹ ≤ 1 - ∑ ℓ : ι, Φ (ℓ, ℓ) := by
    have h1_sub : 1 - ∑ ℓ : ι, Φ (ℓ, ℓ) =
        ∑ ℓ : ι, momentLBWeight d n p ℓ *
          (1 - Real.exp (-‖momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ‖ ^ 2 / 8)) := by
      conv_lhs => rw [← sum_momentLBWeight_eq_one d n p hk0_pos]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [Φ]
      rw [Real.sqrt_mul_self (momentLBWeight_pos d n p hk0_pos ℓ).le]
      ring
    rw [h1_sub, hammingDist, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    by_cases hne_ℓ : α ℓ ≠ β ℓ
    · have hind : (if α ℓ ≠ β ℓ then 1 else 0 : ℕ) = 1 := ite_eq_left hne_ℓ
      rw [hind, Nat.cast_one, one_mul]
      have hdist_eq : ‖momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ‖ =
          momentLBDelta d n p ℓ := by
        rw [momentLBCenter_def, momentLBCenter_def]
        cases h1 : α ℓ <;> cases h2 : β ℓ
        · exact absurd (h1.trans h2.symm) hne_ℓ
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [norm_sub_rev, norm_momentLBPerturbPt_sub hd (by omega) hk0_pos ℓ]
        · simp only [↓reduceIte, Bool.false_eq_true]
          exact norm_momentLBPerturbPt_sub hd (by omega) hk0_pos ℓ
        · exact absurd (h1.trans h2.symm) hne_ℓ
      rw [hdist_eq]
      have hδ_pos := momentLBDelta_pos (by omega : 1 ≤ n) hk0_pos ℓ
      have hδ_lt1 := momentLBDelta_lt_one hd hp hn hk0_pos hC ℓ
      have ht_le : momentLBDelta d n p ℓ ^ 2 / 8 ≤ 1 / 4 := by nlinarith
      have hexp_ge := one_sub_exp_neg_ge (by positivity) ht_le
      calc (20 * (n : ℝ))⁻¹
          = (2 * (n : ℝ) * momentLBWeight d n p ℓ * momentLBDelta d n p ℓ ^ 2) *
              (20 * (n : ℝ))⁻¹ := by
            rw [two_mul_n_mul_weight_mul_delta_sq (by omega : 1 ≤ n) hk0_pos ℓ, one_mul]
        _ = momentLBWeight d n p ℓ * (4 / 5 * (momentLBDelta d n p ℓ ^ 2 / 8)) := by
            field_simp [hn_pos.ne']
            ring
        _ ≤ momentLBWeight d n p ℓ * (1 - Real.exp (-(momentLBDelta d n p ℓ ^ 2 / 8))) :=
            mul_le_mul_of_nonneg_left hexp_ge (momentLBWeight_pos d n p hk0_pos ℓ).le
        _ = momentLBWeight d n p ℓ * (1 - Real.exp (-momentLBDelta d n p ℓ ^ 2 / 8)) := by
            rw [neg_div]
    · have hind : (if α ℓ ≠ β ℓ then 1 else 0 : ℕ) = 0 := ite_eq_right hne_ℓ
      rw [hind, Nat.cast_zero, zero_mul]
      have heq_ℓ : α ℓ = β ℓ := not_not.mp hne_ℓ
      simp only [momentLBCenter_def, heq_ℓ, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, sub_self, mul_zero,
        le_rfl]
  have hoff_bound :
      ∑ ℓ : ι, ∑ ℓ' ∈ Finset.univ.erase ℓ, Φ (ℓ, ℓ') ≤ (40 * (n : ℝ))⁻¹ := by
    have hM2_ge : 2 ≤ momentLBSpacing d n p := two_le_momentLBSpacing d hn hp
    have hterm_le : ∀ ℓ : ι, ∀ ℓ' ∈ Finset.univ.erase ℓ,
        Φ (ℓ, ℓ') ≤ Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) := by
      intro ℓ ℓ' hℓ'
      have hne : ℓ ≠ ℓ' := (Finset.ne_of_mem_erase hℓ').symm
      dsimp only [Φ]
      have hw_le1 : Real.sqrt (momentLBWeight d n p ℓ * momentLBWeight d n p ℓ') ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact (mul_le_mul (momentLBWeight_le_one d n p hk0_pos ℓ)
          (momentLBWeight_le_one d n p hk0_pos ℓ')
          (momentLBWeight_pos d n p hk0_pos ℓ').le zero_le_one).trans_eq (one_mul 1)
      have htri : momentLBSpacing d n p - 2 ≤
          ‖momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ'‖ := by
        have hM_le := momentLBSpacing_le_norm_sub_momentLBPt hM'_pos hne
        have h1 := norm_momentLBCenter_sub_momentLBPt_le hd hp hn hk0_pos hC α ℓ
        have h2 := norm_momentLBCenter_sub_momentLBPt_le hd hp hn hk0_pos hC β ℓ'
        have hdecomp : momentLBPt d n p ℓ - momentLBPt d n p ℓ' =
            (momentLBPt d n p ℓ - momentLBCenter d n p α ℓ) +
              (momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ') +
              (momentLBCenter d n p β ℓ' - momentLBPt d n p ℓ') := by abel
        have hnorm_tri : ‖momentLBPt d n p ℓ - momentLBPt d n p ℓ'‖ ≤
            ‖momentLBCenter d n p α ℓ - momentLBPt d n p ℓ‖ +
              ‖momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ'‖ +
              ‖momentLBCenter d n p β ℓ' - momentLBPt d n p ℓ'‖ := by
          rw [hdecomp]
          calc ‖(momentLBPt d n p ℓ - momentLBCenter d n p α ℓ) +
                  (momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ') +
                  (momentLBCenter d n p β ℓ' - momentLBPt d n p ℓ')‖
              ≤ ‖(momentLBPt d n p ℓ - momentLBCenter d n p α ℓ) +
                    (momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ')‖ +
                  ‖momentLBCenter d n p β ℓ' - momentLBPt d n p ℓ'‖ := norm_add_le _ _
            _ ≤ ‖momentLBPt d n p ℓ - momentLBCenter d n p α ℓ‖ +
                  ‖momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ'‖ +
                  ‖momentLBCenter d n p β ℓ' - momentLBPt d n p ℓ'‖ := by
                gcongr
                exact norm_add_le _ _
            _ = ‖momentLBCenter d n p α ℓ - momentLBPt d n p ℓ‖ +
                  ‖momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ'‖ +
                  ‖momentLBCenter d n p β ℓ' - momentLBPt d n p ℓ'‖ := by
                rw [norm_sub_rev (momentLBPt d n p ℓ) (momentLBCenter d n p α ℓ)]
        linarith
      have hsq : (momentLBSpacing d n p - 2) ^ 2 ≤
          ‖momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ'‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) htri 2
      have hexp_le : Real.exp (-‖momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ'‖ ^ 2 / 8) ≤
          Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) :=
        Real.exp_le_exp.mpr (by linarith)
      calc Real.sqrt (momentLBWeight d n p ℓ * momentLBWeight d n p ℓ') *
              Real.exp (-‖momentLBCenter d n p α ℓ - momentLBCenter d n p β ℓ'‖ ^ 2 / 8)
          ≤ 1 * Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) :=
            mul_le_mul hw_le1 hexp_le (Real.exp_pos _).le zero_le_one
        _ = Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) := one_mul _
    have hcount_le :
        ∑ ℓ : ι, ∑ ℓ' ∈ Finset.univ.erase ℓ, Φ (ℓ, ℓ') ≤
          (momentGridK0 d n p : ℝ) ^ (2 * d) *
            Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) := by
      calc ∑ ℓ : ι, ∑ ℓ' ∈ Finset.univ.erase ℓ, Φ (ℓ, ℓ')
          ≤ ∑ ℓ : ι, ∑ _ℓ' ∈ Finset.univ.erase ℓ,
              Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) :=
            Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun ℓ' hℓ' ↦ hterm_le ℓ ℓ' hℓ'
        _ ≤ ∑ _ℓ : ι, ∑ _ℓ' : ι, Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) := by
            refine Finset.sum_le_sum fun ℓ _ ↦ ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              (Real.exp_pos _).le
        _ = (momentGridK0 d n p : ℝ) ^ (2 * d) *
              Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
              Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, ι]
            rw [← mul_assoc, ← pow_add, show d + d = 2 * d by ring]
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp : Real.exp 1 ≤ (n : ℝ) :=
        (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hn3
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_ge1
    have hpd_pos : 0 < p + (d : ℝ) := by positivity
    have hk0_2d : (momentGridK0 d n p : ℝ) ^ (2 * d) ≤
        (40 : ℝ)⁻¹ * Real.exp ((2 * (d : ℝ) / (p + (d : ℝ))) * Real.log (n : ℝ)) := by
      have hlog_neg : (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlogn_ge1 (by norm_num)
      have hk0_le1 : (momentGridK0 d n p : ℝ) ≤
          Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + (d : ℝ))) := by
        calc (momentGridK0 d n p : ℝ)
            ≤ Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + d)) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) :=
              momentGridK0_le d n p
          _ ≤ Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + (d : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left hlog_neg (by positivity)
          _ = Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + (d : ℝ))) := mul_one _
      have hpow40 : (Real.sqrt 40⁻¹) ^ (2 * d) ≤ (40 : ℝ)⁻¹ := by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]
        have hd1 : d = (d - 1) + 1 := by omega
        rw [hd1, pow_succ]
        exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      have hpown : ((n : ℝ) ^ (1 / (p + (d : ℝ)))) ^ (2 * d) =
          Real.exp ((2 * (d : ℝ) / (p + (d : ℝ))) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (p + (d : ℝ)))) (2 * d),
          ← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
        congr 1
        push_cast
        ring
      calc (momentGridK0 d n p : ℝ) ^ (2 * d)
          ≤ (Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + (d : ℝ)))) ^ (2 * d) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hk0_le1 (2 * d)
        _ = (Real.sqrt 40⁻¹) ^ (2 * d) * ((n : ℝ) ^ (1 / (p + (d : ℝ)))) ^ (2 * d) := by
            rw [mul_pow]
        _ ≤ (40 : ℝ)⁻¹ * Real.exp ((2 * (d : ℝ) / (p + (d : ℝ))) * Real.log (n : ℝ)) := by
            rw [hpown]
            exact mul_le_mul_of_nonneg_right hpow40 (Real.exp_pos _).le
    have hexp_M' : Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) ≤
        Real.exp (-((2 * (d : ℝ) / (p + (d : ℝ)) + 1) * Real.log (n : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hM'sq : momentLBSpacing d n p ^ 2 / 8 =
          (2 * (d : ℝ) / (p + (d : ℝ)) + 2) * Real.log (n : ℝ) := by
        rw [momentLBSpacing_def, momentLBScale_def, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt hlogn_pos.le]
        ring
      have hsub_expand : -(momentLBSpacing d n p - 2) ^ 2 / 8 =
          -(momentLBSpacing d n p ^ 2 / 8) + momentLBSpacing d n p / 2 - 1 / 2 := by ring
      linarith
    calc ∑ ℓ : ι, ∑ ℓ' ∈ Finset.univ.erase ℓ, Φ (ℓ, ℓ')
        ≤ (momentGridK0 d n p : ℝ) ^ (2 * d) *
            Real.exp (-(momentLBSpacing d n p - 2) ^ 2 / 8) := hcount_le
      _ ≤ ((40 : ℝ)⁻¹ * Real.exp ((2 * (d : ℝ) / (p + (d : ℝ))) * Real.log (n : ℝ))) *
            Real.exp (-((2 * (d : ℝ) / (p + (d : ℝ)) + 1) * Real.log (n : ℝ))) :=
          mul_le_mul hk0_2d hexp_M' (Real.exp_pos _).le (by positivity)
      _ = (40 : ℝ)⁻¹ * Real.exp (-Real.log (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ = (40 * (n : ℝ))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hn_pos, mul_inv]
  have hham_pos : (1 : ℝ) ≤ (hammingDist α β : ℝ) := by
    have hpos : 0 < hammingDist α β := Nat.pos_of_ne_zero (mt hammingDist_eq_zero.1 hαβ)
    exact_mod_cast hpos
  have hint_id : ∫ x : EuclideanSpace ℝ (Fin d),
      (Real.sqrt (momentLBPDF d n p α x) - Real.sqrt (momentLBPDF d n p β x)) ^ 2 =
      2 * (1 - ∫ x : EuclideanSpace ℝ (Fin d),
        Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x)) := by
    have hpt_sq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt (momentLBPDF d n p α x) - Real.sqrt (momentLBPDF d n p β x)) ^ 2) =
        fun x ↦ momentLBPDF d n p α x + momentLBPDF d n p β x -
          2 * Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x) := by
      ext x
      rw [sub_sq, Real.sq_sqrt (hfα_nn x), Real.sq_sqrt (hfβ_nn x),
        Real.sqrt_mul (hfα_nn x)]
      ring
    have hadd_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        momentLBPDF d n p α x + momentLBPDF d n p β x) volume :=
      hfα_int.add hfβ_int
    rw [hpt_sq, integral_sub hadd_int (hsqrt_int.const_mul 2),
      integral_add hfα_int hfβ_int, integral_const_mul,
      hpdf_eq α, hpdf_eq β, integral_gaussianLocationMixturePDF_eq_one,
      integral_gaussianLocationMixturePDF_eq_one]
    ring
  rw [hint_id]
  have h1_sub_aff : (hammingDist α β : ℝ) * (20 * (n : ℝ))⁻¹ - (40 * (n : ℝ))⁻¹ ≤
      1 - ∫ x : EuclideanSpace ℝ (Fin d),
        Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x) := by
    linarith [haff_le, hsplit_sum, hdiag_bound, hoff_bound]
  have hterm_nn : 0 ≤ (hammingDist α β : ℝ) * (40 * (n : ℝ))⁻¹ := by positivity
  calc (40 * (n : ℝ))⁻¹ * (hammingDist α β : ℝ)
      ≤ 2 * ((hammingDist α β : ℝ) * (40 * (n : ℝ))⁻¹) := by linarith
    _ ≤ 2 * ((hammingDist α β : ℝ) * (20 * (n : ℝ))⁻¹ - (40 * (n : ℝ))⁻¹) := by
        have hpos_inv : 0 ≤ (40 * (n : ℝ))⁻¹ := by positivity
        have hstep : (hammingDist α β : ℝ) * (40 * (n : ℝ))⁻¹ ≤
            (hammingDist α β : ℝ) * (20 * (n : ℝ))⁻¹ - (40 * (n : ℝ))⁻¹ := by
          have h1 : (40 * (n : ℝ))⁻¹ ≤ (hammingDist α β : ℝ) * (40 * (n : ℝ))⁻¹ := by
            simpa using mul_le_mul_of_nonneg_right hham_pos hpos_inv
          have h2 : (20 * (n : ℝ))⁻¹ = 2 * (40 * (n : ℝ))⁻¹ := by
            field_simp [hn_pos.ne']
            ring
          rw [h2]
          linarith
        linarith
    _ ≤ 2 * (1 - ∫ x : EuclideanSpace ℝ (Fin d),
          Real.sqrt (momentLBPDF d n p α x * momentLBPDF d n p β x)) := by linarith

private lemma chiSqDiv_momentLBPDF_neighbor_le {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hn : 3 ≤ n) (hk0 : 3 ≤ momentGridK0 d n p) (hM : 1 ≤ momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p)
    (α β : (Fin d → Fin (momentGridK0 d n p)) → Bool) (hham : hammingDist α β = 1) :
    chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (momentLBPDF d n p α x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (momentLBPDF d n p β x)) ≤
      ENNReal.ofReal ((n : ℝ)⁻¹) := by
  have hk0_pos : 1 ≤ momentGridK0 d n p := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_pos : 0 < momentGridM d n p := lt_of_lt_of_le zero_lt_one hM
  have hC : 1 / 2 < momentLBNormConst d n p :=
    half_lt_momentLBNormConst d n hp hk0_pos hM_pos hMp
  have hprob_α : IsProbabilityMeasure (momentLBMeasure d n p α) :=
    momentLBMeasure_isProbabilityMeasure d n p hk0_pos α
  have hprob_β : IsProbabilityMeasure (momentLBMeasure d n p β) :=
    momentLBMeasure_isProbabilityMeasure d n p hk0_pos β
  have hpdf_eq : ∀ γ, momentLBPDF d n p γ =
      gaussianLocationMixturePDF d (momentLBMeasure d n p γ) :=
    fun γ ↦ funext (momentLBPDF_def d n p γ)
  have hfα_cont : Continuous (momentLBPDF d n p α) := by
    rw [hpdf_eq α]
    exact continuous_gaussianLocationMixturePDF d _
  have hfβ_cont : Continuous (momentLBPDF d n p β) := by
    rw [hpdf_eq β]
    exact continuous_gaussianLocationMixturePDF d _
  have hfα_nn : ∀ x, 0 ≤ momentLBPDF d n p α x := fun x ↦ by
    rw [momentLBPDF_def]
    exact (gaussianLocationMixturePDF_pos d _ x).le
  have hfβ_pos : ∀ x, 0 < momentLBPDF d n p β x := fun x ↦ by
    rw [momentLBPDF_def]
    exact gaussianLocationMixturePDF_pos d _ x
  have hfα_int : Integrable (momentLBPDF d n p α) volume := by
    rw [hpdf_eq α]
    exact integrable_gaussianLocationMixturePDF d _
  have hfβ_int : Integrable (momentLBPDF d n p β) volume := by
    rw [hpdf_eq β]
    exact integrable_gaussianLocationMixturePDF d _
  rw [chiSqDiv_withDensity_eq hfα_cont.measurable hfβ_cont.measurable
    hfα_nn hfβ_pos hfα_int hfβ_int]
  let ι := Fin d → Fin (momentGridK0 d n p)
  have hex_idx : ∃ ℓ₀ : ι, α ℓ₀ ≠ β ℓ₀ ∧ ∀ ℓ : ι, ℓ ≠ ℓ₀ → α ℓ = β ℓ := by
    have hcard : (Finset.univ.filter fun ℓ : ι ↦ α ℓ ≠ β ℓ).card = 1 := by
      simpa [hammingDist] using hham
    obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_eq_one.mp hcard
    refine ⟨ℓ₀, ?_, fun ℓ hne ↦ ?_⟩
    · have hmem : ℓ₀ ∈ Finset.univ.filter fun ℓ : ι ↦ α ℓ ≠ β ℓ := by
        rw [hℓ₀]
        exact Finset.mem_singleton_self ℓ₀
      exact (Finset.mem_filter.mp hmem).2
    · by_contra hdiff
      have hmem : ℓ ∈ Finset.univ.filter fun ℓ : ι ↦ α ℓ ≠ β ℓ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
      rw [hℓ₀, Finset.mem_singleton] at hmem
      exact hne hmem
  obtain ⟨ℓ₀, hℓ₀_ne, hℓ₀_uniq⟩ := hex_idx
  let μ₀ := momentLBCenter d n p α ℓ₀
  let ν₀ := momentLBCenter d n p β ℓ₀
  let w₀ := momentLBWeight d n p ℓ₀
  have hw₀_pos : 0 < w₀ := momentLBWeight_pos d n p hk0_pos ℓ₀
  have hpt_le : ∀ x : EuclideanSpace ℝ (Fin d),
      (momentLBPDF d n p α x - momentLBPDF d n p β x) ^ 2 / momentLBPDF d n p β x ≤
        w₀ * (mvNormalDensity d (x - μ₀) ^ 2 / mvNormalDensity d (x - ν₀) -
          2 * mvNormalDensity d (x - μ₀) + mvNormalDensity d (x - ν₀)) := by
    intro x
    have hdiff : momentLBPDF d n p α x - momentLBPDF d n p β x =
        w₀ * (mvNormalDensity d (x - μ₀) - mvNormalDensity d (x - ν₀)) := by
      rw [momentLBPDF_eq_sum d n p hk0_pos α x, momentLBPDF_eq_sum d n p hk0_pos β x,
        ← Finset.sum_sub_distrib, Finset.sum_eq_single ℓ₀]
      · dsimp only [w₀, μ₀, ν₀]
        ring
      · intro ℓ _ hne
        simp [momentLBCenter_def, hℓ₀_uniq ℓ hne]
      · intro hnot
        exact absurd (Finset.mem_univ ℓ₀) hnot
    have hden_ge : w₀ * mvNormalDensity d (x - ν₀) ≤ momentLBPDF d n p β x := by
      rw [momentLBPDF_eq_sum d n p hk0_pos β x]
      dsimp only [w₀, ν₀]
      exact Finset.single_le_sum
        (f := fun ℓ ↦
          momentLBWeight d n p ℓ * mvNormalDensity d (x - momentLBCenter d n p β ℓ))
        (fun ℓ _ ↦ mul_nonneg (momentLBWeight_pos d n p hk0_pos ℓ).le
          (mvNormalDensity_nonneg d _))
        (Finset.mem_univ ℓ₀)
    have hϕν_pos : 0 < mvNormalDensity d (x - ν₀) := mvNormalDensity_pos d (x - ν₀)
    calc (momentLBPDF d n p α x - momentLBPDF d n p β x) ^ 2 / momentLBPDF d n p β x
        ≤ (w₀ * (mvNormalDensity d (x - μ₀) - mvNormalDensity d (x - ν₀))) ^ 2 /
            (w₀ * mvNormalDensity d (x - ν₀)) := by
          rw [hdiff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hw₀_pos hϕν_pos) hden_ge
      _ = w₀ * (mvNormalDensity d (x - μ₀) ^ 2 / mvNormalDensity d (x - ν₀) -
            2 * mvNormalDensity d (x - μ₀) + mvNormalDensity d (x - ν₀)) := by
          field_simp [hw₀_pos.ne', hϕν_pos.ne']
          ring
  let gDom : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    w₀ * (mvNormalDensity d (x - μ₀) ^ 2 / mvNormalDensity d (x - ν₀) -
      2 * mvNormalDensity d (x - μ₀) + mvNormalDensity d (x - ν₀))
  have hgDom_int : Integrable gDom volume :=
    (((integrable_mvNormalDensity_sq_div d ν₀ μ₀).sub
      ((integrable_mvNormalDensity d).comp_sub_right μ₀ |>.const_mul 2)).add
      ((integrable_mvNormalDensity d).comp_sub_right ν₀)).const_mul w₀
  have hquot_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (momentLBPDF d n p α x - momentLBPDF d n p β x) ^ 2 / momentLBPDF d n p β x) volume := by
    refine hgDom_int.mono'
      ((((hfα_cont.measurable.sub hfβ_cont.measurable).pow_const 2).div
        hfβ_cont.measurable).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hfβ_pos x).le)]
    exact hpt_le x
  have hdist_eq : ‖ν₀ - μ₀‖ = momentLBDelta d n p ℓ₀ := by
    dsimp only [ν₀, μ₀]
    rw [momentLBCenter_def, momentLBCenter_def]
    cases h1 : α ℓ₀ <;> cases h2 : β ℓ₀
    · exact absurd (h1.trans h2.symm) hℓ₀_ne
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact norm_momentLBPerturbPt_sub hd (by omega) hk0_pos ℓ₀
    · simp only [↓reduceIte, Bool.false_eq_true]
      rw [norm_sub_rev]
      exact norm_momentLBPerturbPt_sub hd (by omega) hk0_pos ℓ₀
    · exact absurd (h1.trans h2.symm) hℓ₀_ne
  have hδ_pos := momentLBDelta_pos (by omega : 1 ≤ n) hk0_pos ℓ₀
  have hδ_lt1 := momentLBDelta_lt_one hd hp hn hk0_pos hC ℓ₀
  have hδ_sq_le1 : momentLBDelta d n p ℓ₀ ^ 2 ≤ 1 := by nlinarith
  have hexp_le : Real.exp (momentLBDelta d n p ℓ₀ ^ 2) ≤ 1 + 2 * momentLBDelta d n p ℓ₀ ^ 2 := by
    set t := momentLBDelta d n p ℓ₀ ^ 2
    have ht0 : 0 ≤ t := sq_nonneg _
    have ht1 : t ≤ 1 := hδ_sq_le1
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show 0 ≤ 1 - t by linarith) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
    have he1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    nlinarith
  have hint_le : ∫ x : EuclideanSpace ℝ (Fin d),
      (momentLBPDF d n p α x - momentLBPDF d n p β x) ^ 2 / momentLBPDF d n p β x ≤ (n : ℝ)⁻¹ := by
    calc ∫ x : EuclideanSpace ℝ (Fin d),
            (momentLBPDF d n p α x - momentLBPDF d n p β x) ^ 2 / momentLBPDF d n p β x
        ≤ ∫ x : EuclideanSpace ℝ (Fin d), gDom x := integral_mono hquot_int hgDom_int hpt_le
      _ = w₀ * (∫ x : EuclideanSpace ℝ (Fin d),
              (mvNormalDensity d (x - μ₀) ^ 2 / mvNormalDensity d (x - ν₀) -
                2 * mvNormalDensity d (x - μ₀) + mvNormalDensity d (x - ν₀))) :=
          integral_const_mul w₀ _
      _ = w₀ * ((∫ x : EuclideanSpace ℝ (Fin d),
              mvNormalDensity d (x - μ₀) ^ 2 / mvNormalDensity d (x - ν₀)) -
            2 * (∫ x : EuclideanSpace ℝ (Fin d), mvNormalDensity d (x - μ₀)) +
            ∫ x : EuclideanSpace ℝ (Fin d), mvNormalDensity d (x - ν₀)) := by
          congr 1
          have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
              mvNormalDensity d (x - μ₀) ^ 2 / mvNormalDensity d (x - ν₀) -
                2 * mvNormalDensity d (x - μ₀)) volume :=
            (integrable_mvNormalDensity_sq_div d ν₀ μ₀).sub
              ((integrable_mvNormalDensity d).comp_sub_right μ₀ |>.const_mul 2)
          have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
              mvNormalDensity d (x - ν₀)) volume :=
            (integrable_mvNormalDensity d).comp_sub_right ν₀
          have h2m : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
              2 * mvNormalDensity d (x - μ₀)) volume :=
            (integrable_mvNormalDensity d).comp_sub_right μ₀ |>.const_mul 2
          rw [integral_add h1 h2,
            integral_sub (integrable_mvNormalDensity_sq_div d ν₀ μ₀) h2m,
            integral_const_mul]
      _ = w₀ * (Real.exp (‖ν₀ - μ₀‖ ^ 2) - 1) := by
          rw [integral_mvNormalDensity_sq_div, integral_sub_right_eq_self,
            integral_sub_right_eq_self, integral_mvNormalDensity_eq_one]
          ring
      _ = w₀ * (Real.exp (momentLBDelta d n p ℓ₀ ^ 2) - 1) := by rw [hdist_eq]
      _ ≤ w₀ * (2 * momentLBDelta d n p ℓ₀ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hw₀_pos.le
      _ = (2 * (n : ℝ) * w₀ * momentLBDelta d n p ℓ₀ ^ 2) * (n : ℝ)⁻¹ := by
          field_simp [hn_pos.ne']
      _ = (n : ℝ)⁻¹ := by
          rw [two_mul_n_mul_weight_mul_delta_sq (by omega : 1 ≤ n) hk0_pos ℓ₀, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hquot_int
    (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (hfβ_pos x).le)]
  exact ENNReal.ofReal_le_ofReal hint_le

end MomentHypercubeBounds

/-! ### 2. Main Minimax Lower Bound (Theorem 2.3) -/

section MainTheorem

/-- Minimax squared Hellinger lower bound over `p`-th moment mixing measures: for every
dimension `1 ≤ d` and moment order `0 < p`, there exists a positive constant `c > 0` depending only
on `d` and `p` such that for all sample sizes `2 ≤ n` and moment bounds `c⁻¹ ≤ K`,
`ENNReal.ofReal (c * n ^ (-p / (p + d)) * (log n) ^ (-(3 * d / 2))) ≤`
`hellingerMinimaxRisk d n (gaussianLocationMixturesOf d (momentMixingMeasures d p K))`. -/
theorem hellingerMinimaxRisk_moment_ge_rate {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ K : ℝ, c⁻¹ ≤ K →
      ENNReal.ofReal (c * (n : ℝ) ^ (-p / (p + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2))) ≤
        hellingerMinimaxRisk d n (gaussianLocationMixturesOf d (momentMixingMeasures d p K)) := by
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_momentGrid hd hp
  let N₁ : ℕ := max N₀ (max 3 (Nat.ceil (Real.exp 9)))
  have hN₁_ge3 : 3 ≤ N₁ := (le_max_left 3 _).trans (le_max_right N₀ _)
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpd_pos : 0 < p + (d : ℝ) := by positivity
  let K₀ : ℝ := (6 * max ((d : ℝ) ^ p) (d : ℝ)) ^ (1 / p)
  have hK₀_pos : 0 < K₀ := by
    have hmax_pos : 0 < max ((d : ℝ) ^ p) (d : ℝ) := lt_of_lt_of_le hd_pos (le_max_right _ _)
    exact Real.rpow_pos_of_pos (by positivity) _
  let c₁ : ℝ := ((1 - Real.sqrt (1 / 2)) / 320) * (Real.sqrt 40⁻¹ / 2) ^ d
  have hc₁_pos : 0 < c₁ := by
    have hsqrt_lt : Real.sqrt (1 / 2) < 1 := by
      calc Real.sqrt (1 / 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 1 := Real.sqrt_one
    have hsub_pos : 0 < 1 - Real.sqrt (1 / 2) := by linarith
    positivity
  have hlarge : ∀ n : ℕ, N₁ ≤ n → ∀ K : ℝ, K₀ ≤ K →
      ENNReal.ofReal (c₁ * (n : ℝ) ^ (-p / (p + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2))) ≤
        hellingerMinimaxRisk d n (gaussianLocationMixturesOf d (momentMixingMeasures d p K)) := by
    intro n hn K hK
    have hn3 : 3 ≤ n := hN₁_ge3.trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨hk0, hloglog, hMp, hM⟩ := hN₀ n ((le_max_left _ _).trans hn)
    have hk0_pos : 1 ≤ momentGridK0 d n p := by omega
    have hlogn_ge9 : (9 : ℝ) ≤ Real.log (n : ℝ) := by
      have hceil_le : (Nat.ceil (Real.exp 9) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast ((le_max_right 3 _).trans (le_max_right N₀ _)).trans hn
      have hexp_le : Real.exp 9 ≤ (n : ℝ) := (Nat.le_ceil _).trans hceil_le
      exact (Real.log_le_log (Real.exp_pos 9) hexp_le).trans_eq' (Real.log_exp 9)
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hspacing : momentLBSpacing d n p / 2 ≤ Real.log (n : ℝ) := by
      have hsqrtn_ge3 : (3 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
        calc (3 : ℝ) = Real.sqrt (3 ^ (2 : ℕ)) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (Real.log (n : ℝ)) :=
              Real.sqrt_le_sqrt (by linarith : (3 : ℝ) ^ (2 : ℕ) ≤ Real.log (n : ℝ))
      have hC_lt6 : momentLBScale d p ≤ 6 := by
        calc momentLBScale d p ≤ Real.sqrt 32 := momentLBScale_le_sqrt_32 d hp
          _ ≤ Real.sqrt (6 ^ (2 : ℕ)) := Real.sqrt_le_sqrt (by norm_num)
          _ = 6 := Real.sqrt_sq (by norm_num)
      have hsq :
          Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
        Real.mul_self_sqrt hlogn_pos.le
      rw [momentLBSpacing_def]
      nlinarith
    let N : ℕ := momentGridK0 d n p ^ d
    let eIdx : Fin N ≃ (Fin d → Fin (momentGridK0 d n p)) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, N])).symm
    let fHyp : (Fin N → Bool) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun τ ↦ momentLBPDF d n p (fun ℓ ↦ τ (eIdx.symm ℓ))
    have hfHyp_mem : ∀ τ, fHyp τ ∈ gaussianLocationMixturesOf d (momentMixingMeasures d p K) :=
      fun τ ↦ momentLBPDF_mem_gaussianLocationMixturesOf hd hp hn3 hk0 hM hloglog hMp hK _
    have hF_props : ∀ g ∈ gaussianLocationMixturesOf d (momentMixingMeasures d p K),
        Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧ ∫ x, g x = 1 := by
      intro g hg
      have hg' := gaussianLocationMixturesOf_subset_gaussianLocationMixtures d _ hg
      obtain ⟨hpos, hcont, hint, hone, _, _⟩ := mem_gaussianLocationMixtures_props hg'
      exact ⟨hcont.measurable, fun x ↦ (hpos x).le, hint, hone⟩
    have hsep : ∀ τ τ',
        ENNReal.ofReal ((40 * (n : ℝ))⁻¹ * (hammingDist τ τ' : ℝ)) ≤
          hellingerSqLoss d (fHyp τ) (fHyp τ') := by
      intro τ τ'
      have hham_eq : hammingDist (fun ℓ ↦ τ (eIdx.symm ℓ))
          (fun ℓ ↦ τ' (eIdx.symm ℓ)) = hammingDist τ τ' := by
        simp only [hammingDist]
        exact Finset.card_bij (fun ℓ _ ↦ eIdx.symm ℓ)
          (fun ℓ hℓ ↦ by simpa using hℓ)
          (fun _ _ _ _ h ↦ eIdx.symm.injective h)
          (fun j hj ↦ ⟨eIdx j, by simpa using hj, by simp⟩)
      have hbd := hellingerSqLoss_momentLBPDF_ge hd hp hn3 hk0 hM hMp hspacing
        (fun ℓ ↦ τ (eIdx.symm ℓ)) (fun ℓ ↦ τ' (eIdx.symm ℓ))
      rwa [hham_eq] at hbd
    have hchi : ∀ τ τ', hammingDist τ τ' = 1 →
        chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (fHyp τ x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (fHyp τ' x)) ≤
          ENNReal.ofReal ((n : ℝ)⁻¹) := by
      intro τ τ' h1
      have hham_eq : hammingDist (fun ℓ ↦ τ (eIdx.symm ℓ))
          (fun ℓ ↦ τ' (eIdx.symm ℓ)) = 1 := by
        rw [← h1]
        simp only [hammingDist]
        exact Finset.card_bij (fun ℓ _ ↦ eIdx.symm ℓ)
          (fun ℓ hℓ ↦ by simpa using hℓ)
          (fun _ _ _ _ h ↦ eIdx.symm.injective h)
          (fun j hj ↦ ⟨eIdx j, by simpa using hj, by simp⟩)
      exact chiSqDiv_momentLBPDF_neighbor_le hd hp hn3 hk0 hM hMp _ _ hham_eq
    have hγ : 1 - Real.sqrt (1 / 2) ≤ 1 - Real.sqrt ((n : ℝ) / 2 * (n : ℝ)⁻¹) := by
      have hcancel : (n : ℝ) / 2 * (n : ℝ)⁻¹ = 1 / 2 := by
        field_simp [hn_pos.ne']
      rw [hcancel]
    have hass := assouad_hellingerMinimaxRisk_ge fHyp hfHyp_mem hF_props
      (by positivity) (by positivity) hsep hchi hγ
    refine (ENNReal.ofReal_le_ofReal ?_).trans hass
    let A : ℝ := Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / (p + (d : ℝ))) *
      (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))
    have hk0_ge3 : (3 : ℝ) ≤ (momentGridK0 d n p : ℝ) := by exact_mod_cast hk0
    have hA_ge3 : 3 ≤ A := hk0_ge3.trans (momentGridK0_le d n p)
    have hA_half_le : A / 2 ≤ (momentGridK0 d n p : ℝ) := by
      have hlt : A - 1 < (momentGridK0 d n p : ℝ) := by
        rw [momentGridK0_def]
        exact Nat.sub_one_lt_floor _
      linarith
    have hk0d_ge : (Real.sqrt 40⁻¹ / 2) ^ d * (n : ℝ) ^ ((d : ℝ) / (p + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2)) ≤ (N : ℝ) := by
      have hA_half_eq : A / 2 =
          (Real.sqrt 40⁻¹ / 2) * (n : ℝ) ^ (1 / (p + (d : ℝ))) *
            (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) := by
        dsimp only [A]
        ring
      have hpown : ((n : ℝ) ^ (1 / (p + (d : ℝ)))) ^ d = (n : ℝ) ^ ((d : ℝ) / (p + (d : ℝ))) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (p + (d : ℝ)))) d, ← Real.rpow_mul hn_pos.le]
        congr 1
        ring
      have hpowlog : ((Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) ^ d =
          (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2)) := by
        rw [← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) d,
          ← Real.rpow_mul hlogn_pos.le]
        congr 1
        ring
      calc (Real.sqrt 40⁻¹ / 2) ^ d * (n : ℝ) ^ ((d : ℝ) / (p + (d : ℝ))) *
              (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2))
          = (A / 2) ^ d := by
              rw [hA_half_eq, mul_pow, mul_pow, hpown, hpowlog]
        _ ≤ (momentGridK0 d n p : ℝ) ^ d :=
              pow_le_pow_left₀ (by positivity) hA_half_le d
        _ = (N : ℝ) := by simp [N]
    have hrate_eq : (n : ℝ) ^ ((d : ℝ) / (p + (d : ℝ))) * (n : ℝ)⁻¹ =
        (n : ℝ) ^ (-p / (p + (d : ℝ))) := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
      congr 1
      field_simp [hpd_pos.ne']
      ring
    calc c₁ * (n : ℝ) ^ (-p / (p + (d : ℝ))) * (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2))
        = ((1 - Real.sqrt (1 / 2)) / 320) *
            ((Real.sqrt 40⁻¹ / 2) ^ d * (n : ℝ) ^ ((d : ℝ) / (p + (d : ℝ))) *
              (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2))) * (n : ℝ)⁻¹ := by
          dsimp only [c₁]
          rw [← hrate_eq]
          ring
      _ ≤ ((1 - Real.sqrt (1 / 2)) / 320) * (N : ℝ) * (n : ℝ)⁻¹ := by
          have h1 : 0 ≤ (1 - Real.sqrt (1 / 2)) / 320 :=
            div_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr (by norm_num))) (by norm_num)
          have h2 := mul_le_mul_of_nonneg_left hk0d_ge h1
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (N : ℝ) / 8 * (40 * (n : ℝ))⁻¹ * (1 - Real.sqrt (1 / 2)) := by
          field_simp [hn_pos.ne']
          ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN₁_pos : 0 < Real.log (N₁ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₁))
  let B_N₁ : ℝ := (N₁ : ℝ) ^ (-p / (p + (d : ℝ))) * (Real.log (N₁ : ℝ)) ^ (-(3 * (d : ℝ) / 2))
  let B_2 : ℝ := (2 : ℝ) ^ (-p / (p + (d : ℝ))) * (Real.log 2) ^ (-(3 * (d : ℝ) / 2))
  have hB_N₁_pos : 0 < B_N₁ := by positivity
  have hB_2_pos : 0 < B_2 := by positivity
  let r : ℝ := min 1 (B_N₁ / B_2)
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := min_le_left _ _
  let c_final : ℝ := min (r * c₁) K₀⁻¹
  refine ⟨c_final, by positivity, fun n hn2 K hK ↦ ?_⟩
  have hK_ge_K₀ : K₀ ≤ K := by
    have hc_le : c_final ≤ K₀⁻¹ := min_le_right _ _
    have hinv : (K₀⁻¹)⁻¹ ≤ c_final⁻¹ := inv_anti₀ (by positivity) hc_le
    rw [inv_inv] at hinv
    exact hinv.trans hK
  have hc_le_rc₁ : c_final ≤ r * c₁ := min_le_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  by_cases hn_ge : N₁ ≤ n
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (hlarge n hn_ge K hK_ge_K₀)
    have hc_le_c₁ : c_final ≤ c₁ := hc_le_rc₁.trans (mul_le_of_le_one_left hc₁_pos.le hr_le1)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc_le_c₁ (by positivity)) (by positivity)
  · have hn_le : n ≤ N₁ := le_of_not_ge hn_ge
    have hanti := hellingerMinimaxRisk_antitone (d := d) hn_le
      (F := gaussianLocationMixturesOf d (momentMixingMeasures d p K)) fun g hg ↦ by
        have hg' := gaussianLocationMixturesOf_subset_gaussianLocationMixtures d _ hg
        obtain ⟨hpos, hcont, hint, hone, _, _⟩ := mem_gaussianLocationMixtures_props hg'
        exact ⟨hcont.measurable, fun x ↦ (hpos x).le, hint, hone⟩
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((hlarge N₁ le_rfl K hK_ge_K₀).trans hanti)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hpow_n_le : (n : ℝ) ^ (-p / (p + (d : ℝ))) ≤ (2 : ℝ) ^ (-p / (p + (d : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < (2 : ℝ)) hn_ge2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hpd_pos.le)
    have hpow_log_le : (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2)) ≤
        (Real.log 2) ^ (-(3 * (d : ℝ) / 2)) := by
      have hlog_le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) hn_ge2
      exact Real.rpow_le_rpow_of_nonpos hlog2_pos hlog_le (neg_nonpos.mpr (by positivity))
    have hBn_le_B2 : (n : ℝ) ^ (-p / (p + (d : ℝ))) *
        (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2)) ≤ B_2 :=
      mul_le_mul hpow_n_le hpow_log_le (by positivity) (by positivity)
    have hr_B2 : r * B_2 ≤ B_N₁ := by
      have hr2 : r ≤ B_N₁ / B_2 := min_le_right _ _
      exact (le_div_iff₀ hB_2_pos).mp hr2
    calc c_final * (n : ℝ) ^ (-p / (p + (d : ℝ))) *
            (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2))
        = c_final * ((n : ℝ) ^ (-p / (p + (d : ℝ))) *
            (Real.log (n : ℝ)) ^ (-(3 * (d : ℝ) / 2))) := by ring
      _ ≤ (r * c₁) * B_2 := mul_le_mul hc_le_rc₁ hBn_le_B2 (by positivity) (by positivity)
      _ = c₁ * (r * B_2) := by ring
      _ ≤ c₁ * B_N₁ := mul_le_mul_of_nonneg_left hr_B2 hc₁_pos.le
      _ = c₁ * (N₁ : ℝ) ^ (-p / (p + (d : ℝ))) *
            (Real.log (N₁ : ℝ)) ^ (-(3 * (d : ℝ) / 2)) := by
          dsimp only [B_N₁]
          ring

end MainTheorem

end Papers.arxiv_2012_00444
