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

public import Papers.arxiv_2012_00444.L2Perturbations
public import Papers.arxiv_2012_00444.L2UpperBound

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# L² Minimax Lower Bound and Matching Two-Sided Minimax Rate (Theorem 2.1)

Neighboring $\chi^2$-divergence bound via box/tail decomposition and the sharp minimax lower bound
`R_n(𝓕_d, L²) ≥ c_d (log n)^{d/2} / n`, combined with `l2MinimaxRisk_le_rate` to establish the
two-sided minimax rate `c_d (log n)^{d/2} / n ≤ R_n(𝓕_d, L²) ≤ C_d (log n)^{d/2} / n`, following
Kim and Guntuboyina (*Minimax bounds for estimating multivariate Gaussian location mixtures*,
`arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».l2MinimaxRisk_ge_rate`: Theorem 2.1 (`\label{l2rate}`,
  `\eqref{l2rate.eq}`) lower bound: for every `1 ≤ d`, there exists `c > 0` depending only on `d`
  such that for all `2 ≤ n`, `ENNReal.ofReal (c * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ)) ≤
  l2MinimaxRisk d n (gaussianLocationMixtures d)`.
- `Papers.«arxiv-2012.00444».l2MinimaxRisk_rate`: complete two-sided Theorem 2.1
  (`\label{l2rate}`, `\eqref{l2rate.eq}`) matching upper and lower bounds for `1 ≤ d` and `2 ≤ n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 2 (`\label{l2rate}`, `\eqref{l2rate.eq}`, lines 387–393) & Section 3.2 (lines 886–949):
  `l2MinimaxRisk_ge_rate`, `l2MinimaxRisk_rate`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2012_00444

/-! ### 1. Neighboring Chi-Squared Divergence Bound -/

section ChiSqNeighbor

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

private lemma integral_euclid_prod' (d : ℕ) (f : Fin d → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, f i (x i)) =
      ∏ i : Fin d, ∫ t : ℝ, f i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : (fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i ((WithLp.toLp 2 y) i)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i) := rfl
  rw [hcomp, integral_fintype_prod_volume_eq_prod f]

private lemma setIntegral_gaussianPDFReal_four_abs_gt {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in {t : ℝ | a < |t|}, gaussianPDFReal 0 4 t ≤ Real.exp (-a ^ 2 / 8) := by
  have hsplit : {t : ℝ | a < |t|} = Ioi a ∪ Iio (-a) := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hdisj : Disjoint (Ioi a) (Iio (-a)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [mem_Ioi] at ht1
    simp only [mem_Iio] at ht2
    linarith
  have hint4 : Integrable (gaussianPDFReal 0 4) volume := integrable_gaussianPDFReal 0 4
  have hscale : ∀ t : ℝ, gaussianPDFReal 0 4 t = (1 / 2 : ℝ) * gaussianPDFReal 0 1 (t / 2) :=
    fun t ↦ by
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      simp only [NNReal.coe_ofNat, NNReal.coe_one, mul_one, sub_zero]
      have h8 : Real.sqrt (2 * Real.pi * 4) = 2 * Real.sqrt (2 * Real.pi) := by
        rw [show 2 * Real.pi * 4 = 2 ^ 2 * (2 * Real.pi) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [h8, mul_inv, mul_assoc, show -(t ^ 2) / (2 * 4) = -((t / 2) ^ 2) / 2 by ring]
      norm_num
  have hIoi : ∫ t in Ioi a, gaussianPDFReal 0 4 t ≤ (1 / 2 : ℝ) * Real.exp (-a ^ 2 / 8) := by
    have hchg := Measure.integral_comp_mul_left
      (Set.indicator (Ioi a) (gaussianPDFReal 0 4)) (2 : ℝ)
    have hind_eq : (fun s : ℝ ↦ Set.indicator (Ioi a) (gaussianPDFReal 0 4) (2 * s)) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * Set.indicator (Ioi (a / 2)) (gaussianPDFReal 0 1) s := by
      ext s
      by_cases hs : a / 2 < s
      · have hs2 : a < 2 * s := by linarith
        simp [Set.mem_Ioi.mpr hs, Set.mem_Ioi.mpr hs2, hscale (2 * s)]
      · have hs2 : ¬ a < 2 * s := by linarith
        simp [hs, hs2]
    have hIoi_eq : ∫ t : ℝ, Set.indicator (Ioi a) (gaussianPDFReal 0 4) t =
        2 * ∫ s : ℝ, Set.indicator (Ioi a) (gaussianPDFReal 0 4) (2 * s) := by
      rw [hchg, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    rw [← integral_indicator measurableSet_Ioi, hIoi_eq]
    simp_rw [hind_eq]
    rw [integral_const_mul, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      integral_indicator measurableSet_Ioi,
      ← ProbabilityTheory.gaussianQ_eq_integral_gaussianPDFReal]
    calc gaussianQ (a / 2)
        ≤ (1 / 2 : ℝ) * Real.exp (-(a / 2) ^ 2 / 2) :=
          ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (-a ^ 2 / 8) := by
          congr 2
          ring
  have hIio : ∫ t in Iio (-a), gaussianPDFReal 0 4 t = ∫ t in Ioi a, gaussianPDFReal 0 4 t := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (Set.indicator (Iio (-a)) (gaussianPDFReal 0 4))
    have hind : (fun t : ℝ ↦ Set.indicator (Iio (-a)) (gaussianPDFReal 0 4) (-t)) =
        Set.indicator (Ioi a) (gaussianPDFReal 0 4) := by
      ext t
      by_cases ht : a < t
      · have ht' : -t < -a := by linarith
        simp [Set.mem_Ioi.mpr ht, Set.mem_Iio.mpr ht', gaussianPDFReal_def]
      · have ht' : ¬ (-t < -a) := by linarith
        simp [ht, ht']
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← hneg, hind]
  rw [hsplit, setIntegral_union hdisj measurableSet_Iio hint4.integrableOn hint4.integrableOn,
    hIio]
  linarith

private lemma mvGaussianDensityVar_one_add_ge_box {d m : ℕ} (hm : 3 ≤ m) {M : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, |x i| ≤ M * Real.sqrt (m : ℝ)) :
    (Real.exp (-M ^ 2 / 2) / 4) ^ d * (m : ℝ) ^ (-(d : ℝ) / 2) ≤
      mvGaussianDensityVar d (1 + (m : ℝ≥0)) x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [mvGaussianDensityVar_def]
  have hcoord : ∀ i : Fin d,
      (Real.exp (-M ^ 2 / 2) / 4) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        gaussianPDFReal 0 (1 + (m : ℝ≥0)) (x i) := fun i ↦ by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast]
    have hden : Real.sqrt (2 * Real.pi * (1 + (m : ℝ))) ≤ 4 * Real.sqrt (m : ℝ) := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      calc Real.sqrt (2 * Real.pi * (1 + (m : ℝ)))
          ≤ Real.sqrt (4 ^ 2 * (m : ℝ)) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 4 * Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hinv_ge : (Real.sqrt (m : ℝ))⁻¹ / 4 ≤ (Real.sqrt (2 * Real.pi * (1 + (m : ℝ))))⁻¹ := by
      rw [div_eq_mul_inv, mul_comm, ← mul_inv]
      exact inv_anti₀ (by positivity) hden
    have hexp_ge : Real.exp (-M ^ 2 / 2) ≤ Real.exp (-(x i) ^ 2 / (2 * (1 + (m : ℝ)))) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (x i) ^ 2 ≤ M ^ 2 * (m : ℝ) := by
        calc (x i) ^ 2 = |x i| ^ 2 := (sq_abs _).symm
          _ ≤ (M * Real.sqrt (m : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
          _ = M ^ 2 * (m : ℝ) := by rw [mul_pow, Real.sq_sqrt hm_pos.le]
      have hdiv : (x i) ^ 2 / (2 * (1 + (m : ℝ))) ≤ M ^ 2 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg M]
      simp only [neg_div]
      linarith
    have hrpow_eq : (m : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (m : ℝ))⁻¹ := by
      rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow]
    rw [hrpow_eq]
    calc (Real.exp (-M ^ 2 / 2) / 4) * (Real.sqrt (m : ℝ))⁻¹
        = ((Real.sqrt (m : ℝ))⁻¹ / 4) * Real.exp (-M ^ 2 / 2) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi * (1 + (m : ℝ))))⁻¹ *
            Real.exp (-(x i) ^ 2 / (2 * (1 + (m : ℝ)))) :=
          mul_le_mul hinv_ge hexp_ge (Real.exp_pos _).le (by positivity)
  calc (Real.exp (-M ^ 2 / 2) / 4) ^ d * (m : ℝ) ^ (-(d : ℝ) / 2)
      = ∏ _i : Fin d, ((Real.exp (-M ^ 2 / 2) / 4) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_fin,
          ← Real.rpow_natCast ((m : ℝ) ^ (-(1 / 2 : ℝ))) d, ← Real.rpow_mul hm_pos.le]
        congr 2
        ring
    _ ≤ ∏ i : Fin d, gaussianPDFReal 0 (1 + (m : ℝ≥0)) (x i) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hcoord i

private lemma mvGaussianDensityVar_one_add_ge_four {d m : ℕ} (hm : 3 ≤ m)
    (x : EuclideanSpace ℝ (Fin d)) :
    (m : ℝ) ^ (-(d : ℝ) / 2) * mvGaussianDensityVar d 4 x ≤
      mvGaussianDensityVar d (1 + (m : ℝ≥0)) x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [mvGaussianDensityVar_def, mvGaussianDensityVar_def]
  have hcoord : ∀ i : Fin d,
      (m : ℝ) ^ (-(1 / 2 : ℝ)) * gaussianPDFReal 0 4 (x i) ≤
        gaussianPDFReal 0 (1 + (m : ℝ≥0)) (x i) := fun i ↦ by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast, NNReal.coe_ofNat]
    have hden : Real.sqrt (2 * Real.pi * (1 + (m : ℝ))) ≤
        Real.sqrt (m : ℝ) * Real.sqrt (2 * Real.pi * 4) := by
      rw [← Real.sqrt_mul hm_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    have hinv_ge : (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi * 4))⁻¹ ≤
        (Real.sqrt (2 * Real.pi * (1 + (m : ℝ))))⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) hden
    have hexp_ge : Real.exp (-(x i) ^ 2 / (2 * 4)) ≤
        Real.exp (-(x i) ^ 2 / (2 * (1 + (m : ℝ)))) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (x i) ^ 2 / (2 * (1 + (m : ℝ))) ≤ (x i) ^ 2 / (2 * 4) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
      simp only [neg_div]
      linarith
    rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow]
    calc (Real.sqrt (m : ℝ))⁻¹ *
          ((Real.sqrt (2 * Real.pi * 4))⁻¹ * Real.exp (-(x i) ^ 2 / (2 * 4)))
        = ((Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi * 4))⁻¹) *
            Real.exp (-(x i) ^ 2 / (2 * 4)) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi * (1 + (m : ℝ))))⁻¹ *
            Real.exp (-(x i) ^ 2 / (2 * (1 + (m : ℝ)))) :=
          mul_le_mul hinv_ge hexp_ge (Real.exp_pos _).le (by positivity)
  calc (m : ℝ) ^ (-(d : ℝ) / 2) * ∏ i : Fin d, gaussianPDFReal 0 4 (x i)
      = ∏ i : Fin d, ((m : ℝ) ^ (-(1 / 2 : ℝ)) * gaussianPDFReal 0 4 (x i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          ← Real.rpow_natCast ((m : ℝ) ^ (-(1 / 2 : ℝ))) d, ← Real.rpow_mul hm_pos.le]
        congr 2
        ring
    _ ≤ ∏ i : Fin d, gaussianPDFReal 0 (1 + (m : ℝ≥0)) (x i) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hm_pos.le _)
          (gaussianPDFReal_nonneg 0 4 _)) fun i _ ↦ hcoord i

private lemma integral_mvGaussianDensityVar_four_compl_le (d m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ M * Real.sqrt (m : ℝ)}ᶜ,
      mvGaussianDensityVar d 4 x ≤ (d : ℝ) * Real.exp (-M ^ 2 * (m : ℝ) / 8) := by
  let R : Set (EuclideanSpace ℝ (Fin d)) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ M * Real.sqrt (m : ℝ)}
  let E : Fin d → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    {x : EuclideanSpace ℝ (Fin d) | M * Real.sqrt (m : ℝ) < |x i|}
  have hR_meas : MeasurableSet R := by
    have heq : R = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| ≤ M * Real.sqrt (m : ℝ)} := by
      ext x
      simp [R]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    exact measurableSet_le
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).measurable
      measurable_const
  have hE_meas : ∀ i : Fin d, MeasurableSet (E i) := fun i ↦
    measurableSet_lt measurable_const
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).measurable
  have hcompl_eq : Rᶜ = ⋃ i : Fin d, E i := by
    ext x
    simp [R, E]
  have hpt_ind : ∀ x : EuclideanSpace ℝ (Fin d),
      Set.indicator Rᶜ (mvGaussianDensityVar d 4) x ≤
        ∑ i : Fin d, Set.indicator (E i) (mvGaussianDensityVar d 4) x := fun x ↦ by
    by_cases hx : x ∈ Rᶜ
    · rw [Set.indicator_of_mem hx]
      rw [hcompl_eq, Set.mem_iUnion] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      calc mvGaussianDensityVar d 4 x
          = Set.indicator (E i₀) (mvGaussianDensityVar d 4) x :=
            (Set.indicator_of_mem hi₀ _).symm
        _ ≤ ∑ i : Fin d, Set.indicator (E i) (mvGaussianDensityVar d 4) x :=
            Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg
              (fun y _ ↦ mvGaussianDensityVar_nonneg d 4 y) x) (Finset.mem_univ i₀)
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg
        (fun y _ ↦ mvGaussianDensityVar_nonneg d 4 y) x
  have hint4 := integrable_mvGaussianDensityVar d 4
  have hE_int : ∀ i : Fin d, Integrable (Set.indicator (E i) (mvGaussianDensityVar d 4)) volume :=
    fun i ↦ hint4.indicator (hE_meas i)
  have hE_eval : ∀ i : Fin d,
      ∫ x : EuclideanSpace ℝ (Fin d), Set.indicator (E i) (mvGaussianDensityVar d 4) x ≤
        Real.exp (-M ^ 2 * (m : ℝ) / 8) := fun i ↦ by
    let g : Fin d → ℝ → ℝ := fun j t ↦
      if j = i then Set.indicator {s : ℝ | M * Real.sqrt (m : ℝ) < |s|} (gaussianPDFReal 0 4) t
      else gaussianPDFReal 0 4 t
    have hprod : Set.indicator (E i) (mvGaussianDensityVar d 4) =
        fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, g j (x j) := by
      ext x
      by_cases hx : x ∈ E i
      · have hxi : x i ∈ {s : ℝ | M * Real.sqrt (m : ℝ) < |s|} := hx
        rw [Set.indicator_of_mem hx, mvGaussianDensityVar_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [g]
        split_ifs with hji
        · subst hji
          rw [Set.indicator_of_mem hxi]
        · rfl
      · have hxi : x i ∉ {s : ℝ | M * Real.sqrt (m : ℝ) < |s|} := hx
        rw [Set.indicator_of_notMem hx]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [g, hxi]
    rw [hprod, integral_euclid_prod']
    have hprod_val : (∏ j : Fin d, ∫ t : ℝ, g j t) =
        ∫ t : ℝ, Set.indicator {s : ℝ | M * Real.sqrt (m : ℝ) < |s|} (gaussianPDFReal 0 4) t := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_val : ∫ t : ℝ, g i t =
          ∫ t : ℝ, Set.indicator {s : ℝ | M * Real.sqrt (m : ℝ) < |s|} (gaussianPDFReal 0 4) t := by
        simp [g]
      have hrest : ∏ j ∈ Finset.univ.erase i, ∫ t : ℝ, g j t = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [g, hji, integral_gaussianPDFReal_eq_one 0 (by norm_num : (4 : ℝ≥0) ≠ 0)]
      rw [hi_val, hrest, mul_one]
    rw [hprod_val, integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
    calc ∫ t in {s : ℝ | M * Real.sqrt (m : ℝ) < |s|}, gaussianPDFReal 0 4 t
        ≤ Real.exp (-(M * Real.sqrt (m : ℝ)) ^ 2 / 8) :=
          setIntegral_gaussianPDFReal_four_abs_gt (by positivity)
      _ = Real.exp (-M ^ 2 * (m : ℝ) / 8) := by
          congr 1
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          ring
  rw [← integral_indicator hR_meas.compl]
  calc ∫ x : EuclideanSpace ℝ (Fin d), Set.indicator Rᶜ (mvGaussianDensityVar d 4) x
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          ∑ i : Fin d, Set.indicator (E i) (mvGaussianDensityVar d 4) x :=
        integral_mono (hint4.indicator hR_meas.compl)
          (integrable_finset_sum' Finset.univ fun i _ ↦ hE_int i) hpt_ind
    _ = ∑ i : Fin d, ∫ x : EuclideanSpace ℝ (Fin d),
          Set.indicator (E i) (mvGaussianDensityVar d 4) x :=
        integral_finset_sum' Finset.univ fun i _ ↦ hE_int i
    _ ≤ ∑ _i : Fin d, Real.exp (-M ^ 2 * (m : ℝ) / 8) :=
        Finset.sum_le_sum fun i _ ↦ hE_eval i
    _ = (d : ℝ) * Real.exp (-M ^ 2 * (m : ℝ) / 8) := by simp

private noncomputable def l2PerturbScale (d : ℕ) : ℝ :=
  let M : ℝ := 4 * Real.sqrt ((d : ℝ) * Real.log 3) + 1
  let C1 : ℝ := (4 * Real.exp (M ^ 2 / 2)) ^ d * (2 * Real.pi) ^ d
  let C2 : ℝ := (d : ℝ) * 720 ^ (2 * d)
  min (1 / 4) (min (1 / (2 * Real.sqrt C1)) (1 / (2 * Real.sqrt C2)))

private lemma l2PerturbScale_pos {d : ℕ} (hd : 1 ≤ d) : 0 < l2PerturbScale d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  dsimp only [l2PerturbScale]
  positivity

private lemma l2PerturbScale_le_quarter (d : ℕ) : l2PerturbScale d ≤ 1 / 4 :=
  min_le_left _ _

private lemma chiSqDiv_l2MixturePDF_neighbor_le {d m n : ℕ} (hd : 1 ≤ d) (hm : 3 ≤ m)
    (hcond : (m : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * m) ≤ Real.sqrt (n : ℝ))
    (hn_pos : 0 < n) (α β : (Fin d → Fin m) → Bool) (hham : hammingDist α β = 1) :
    chiSqDiv
      (volume.withDensity fun x ↦ ENNReal.ofReal
        (l2MixturePDF d m
          (l2PerturbScale d * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) α x))
      (volume.withDensity fun x ↦ ENNReal.ofReal
        (l2MixturePDF d m
          (l2PerturbScale d * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)) β x)) ≤
      ENNReal.ofReal (1 / (2 * (n : ℝ) * (1 - l2PerturbScale d))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let M : ℝ := 4 * Real.sqrt ((d : ℝ) * Real.log 3) + 1
  have hM_pos : 0 < M := by positivity
  let C1 : ℝ := (4 * Real.exp (M ^ 2 / 2)) ^ d * (2 * Real.pi) ^ d
  let C2 : ℝ := (d : ℝ) * 720 ^ (2 * d)
  have hC1_pos : 0 < C1 := by positivity
  have hC2_pos : 0 < C2 := by positivity
  set c : ℝ := l2PerturbScale d
  have hc_pos : 0 < c := l2PerturbScale_pos hd
  have hc_le_quarter : c ≤ 1 / 4 := l2PerturbScale_le_quarter d
  have hc_lt_one : c < 1 := by linarith
  have hc_C1 : c ^ 2 * C1 ≤ 1 / 4 := by
    have h1 : c ≤ 1 / (2 * Real.sqrt C1) := by
      dsimp only [c, l2PerturbScale]
      exact (min_le_right _ _).trans (min_le_left _ _)
    calc c ^ 2 * C1 ≤ (1 / (2 * Real.sqrt C1)) ^ 2 * C1 := by gcongr
      _ = 1 / 4 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hC1_pos.le]
          field_simp [hC1_pos.ne']
          norm_num
  have hc_C2 : c ^ 2 * C2 ≤ 1 / 4 := by
    have h2 : c ≤ 1 / (2 * Real.sqrt C2) := by
      dsimp only [c, l2PerturbScale]
      exact (min_le_right _ _).trans (min_le_right _ _)
    calc c ^ 2 * C2 ≤ (1 / (2 * Real.sqrt C2)) ^ 2 * C2 := by gcongr
      _ = 1 / 4 := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hC2_pos.le]
          field_simp [hC2_pos.ne']
          norm_num
  set ε : ℝ := c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hε_nn : 0 ≤ ε := by positivity
  have hε_sq : ε ^ 2 = c ^ 2 * (n : ℝ)⁻¹ * (m : ℝ) ^ (-(d : ℝ) / 2) := by
    dsimp only [ε]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hn_rpos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
      ← Real.rpow_natCast ((m : ℝ) ^ (-(d : ℝ) / 4)) 2, ← Real.rpow_mul hm_pos.le]
    congr 1
    congr 1
    ring
  have hα_mem := l2MixturePDF_mem_gaussianLocationMixtures hd hm hc_pos.le hc_lt_one hcond hn_pos α
  have hβ_mem := l2MixturePDF_mem_gaussianLocationMixtures hd hm hc_pos.le hc_lt_one hcond hn_pos β
  obtain ⟨hα_pos, hα_cont, hα_int, _, _, _⟩ := mem_gaussianLocationMixtures_props hα_mem
  obtain ⟨hβ_pos, hβ_cont, hβ_int, _, _, _⟩ := mem_gaussianLocationMixtures_props hβ_mem
  rw [chiSqDiv_withDensity_eq hα_cont.measurable hβ_cont.measurable
    (fun x ↦ (hα_pos x).le) hβ_pos hα_int hβ_int]
  have hex_idx : ∃ idx₀ : Fin d → Fin m,
      α idx₀ ≠ β idx₀ ∧ ∀ idx : Fin d → Fin m, idx ≠ idx₀ → α idx = β idx := by
    have hcard : (Finset.univ.filter fun idx : Fin d → Fin m ↦ α idx ≠ β idx).card = 1 := by
      simpa [hammingDist] using hham
    obtain ⟨idx₀, hidx₀⟩ := Finset.card_eq_one.mp hcard
    refine ⟨idx₀, ?_, fun idx hne ↦ ?_⟩
    · have hmem : idx₀ ∈ Finset.univ.filter fun idx : Fin d → Fin m ↦ α idx ≠ β idx := by
        rw [hidx₀]
        exact Finset.mem_singleton_self idx₀
      exact (Finset.mem_filter.mp hmem).2
    · by_contra hdiff
      have hmem : idx ∈ Finset.univ.filter fun idx : Fin d → Fin m ↦ α idx ≠ β idx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩
      rw [hidx₀, Finset.mem_singleton] at hmem
      exact hne hmem
  obtain ⟨idx₀, hidx₀_ne, hidx₀_uniq⟩ := hex_idx
  have hg_nn : ∀ γ : (Fin d → Fin m) → Bool, ∀ u, 0 ≤ l2MixDensity d m ε γ u := fun γ u ↦
    (mul_nonneg (by linarith) (mvGaussianDensityVar_nonneg d _ u)).trans
      (l2MixDensity_ge_and_le hm hc_pos.le hcond hn_pos γ u).1
  have hdiff_single : ∀ x : EuclideanSpace ℝ (Fin d),
      (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 =
        ε ^ 2 * l2PerturbConv d m idx₀ x ^ 2 := fun x ↦ by
    rw [l2MixturePDF_eq_base_add_sum hm (hg_nn α) x,
      l2MixturePDF_eq_base_add_sum hm (hg_nn β) x, add_sub_add_left_eq_sub, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single idx₀]
    · rw [mul_pow]
      congr 1
      cases h1 : α idx₀ <;> cases h2 : β idx₀
      · exact absurd (h1.trans h2.symm) hidx₀_ne
      · norm_num
      · norm_num
      · exact absurd (h1.trans h2.symm) hidx₀_ne
    · intro idx _ hne
      rw [hidx₀_uniq idx hne]
      ring
    · intro hnot
      exact absurd (Finset.mem_univ idx₀) hnot
  let f0 : EuclideanSpace ℝ (Fin d) → ℝ := mvGaussianDensityVar d (1 + (m : ℝ≥0))
  have hf0_pos : ∀ x, 0 < f0 x := fun x ↦
    mvGaussianDensityVar_pos d (by exact_mod_cast (by omega : 1 + m ≠ 0)) x
  have hratio_le_f0 : ∀ x : EuclideanSpace ℝ (Fin d),
      (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 / l2MixturePDF d m ε β x ≤
        (1 - c)⁻¹ * ((l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 / f0 x) := fun x ↦ by
    have hlb : f0 x * (1 - c) ≤ l2MixturePDF d m ε β x := by
      rw [mul_comm]
      exact l2MixturePDF_ge_base hm hc_pos.le hc_lt_one hcond hn_pos β x
    rw [inv_mul_eq_div, div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (hf0_pos x) (by linarith)) hlb
  let Ksum : ℕ := ∑ i : Fin d, l2OddMultiIdx idx₀ i
  have hKsum_le : Ksum ≤ 2 * d * m := by
    calc Ksum = ∑ i : Fin d, (2 * (idx₀ i).1 + 1) := by simp only [Ksum, l2OddMultiIdx_def]
      _ ≤ ∑ _i : Fin d, (2 * m) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have := (idx₀ i).2
          omega
      _ = d * (2 * m) := by simp
      _ = 2 * d * m := by ring
  have hquot_four : ∀ x : EuclideanSpace ℝ (Fin d),
      (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 / f0 x ≤
        c ^ 2 * (n : ℝ)⁻¹ * 720 ^ (2 * d) * (3 : ℝ) ^ Ksum * mvGaussianDensityVar d 4 x :=
    fun x ↦ by
      rw [hdiff_single x]
      have hsq_le : l2PerturbConv d m idx₀ x ^ 2 ≤
          720 ^ (2 * d) * (3 : ℝ) ^ Ksum * mvGaussianDensityVar d 4 x ^ 2 := by
        rw [← sq_abs]
        calc |l2PerturbConv d m idx₀ x| ^ 2
            ≤ (720 ^ d * (3 : ℝ) ^ ((Ksum : ℝ) / 2) * mvGaussianDensityVar d 4 x) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_l2PerturbConv_le_gaussianPDFReal_four idx₀ x) 2
          _ = (720 ^ d) ^ 2 * ((3 : ℝ) ^ ((Ksum : ℝ) / 2)) ^ 2 *
                mvGaussianDensityVar d 4 x ^ 2 := by ring
          _ = 720 ^ (2 * d) * (3 : ℝ) ^ Ksum * mvGaussianDensityVar d 4 x ^ 2 := by
              rw [← pow_mul, mul_comm d 2, ← Real.rpow_natCast ((3 : ℝ) ^ ((Ksum : ℝ) / 2)) 2,
                ← Real.rpow_mul (by norm_num),
                show ((Ksum : ℝ) / 2) * (2 : ℕ) = (Ksum : ℝ) by norm_num,
                Real.rpow_natCast]
      have hf4_pos : 0 < mvGaussianDensityVar d 4 x :=
        mvGaussianDensityVar_pos d (by norm_num) x
      calc ε ^ 2 * l2PerturbConv d m idx₀ x ^ 2 / f0 x
          ≤ (ε ^ 2 * (720 ^ (2 * d) * (3 : ℝ) ^ Ksum * mvGaussianDensityVar d 4 x ^ 2)) /
              ((m : ℝ) ^ (-(d : ℝ) / 2) * mvGaussianDensityVar d 4 x) := by
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg ε))
              (mul_pos (by positivity) hf4_pos)
              (mvGaussianDensityVar_one_add_ge_four hm x)
        _ = c ^ 2 * (n : ℝ)⁻¹ * 720 ^ (2 * d) * (3 : ℝ) ^ Ksum *
              mvGaussianDensityVar d 4 x := by
            rw [hε_sq]
            have hm_ne : (m : ℝ) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
            have hf4_ne : mvGaussianDensityVar d 4 x ≠ 0 := hf4_pos.ne'
            field_simp [hm_ne, hf4_ne]
  let R : Set (EuclideanSpace ℝ (Fin d)) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ M * Real.sqrt (m : ℝ)}
  have hR_meas : MeasurableSet R := by
    have heq : R = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| ≤ M * Real.sqrt (m : ℝ)} := by
      ext x
      simp [R]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).measurable
      measurable_const
  let gQuot : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 / f0 x
  have hgQuot_meas : Measurable gQuot :=
    ((hα_cont.measurable.sub hβ_cont.measurable).pow_const 2).div
      (measurable_mvGaussianDensityVar d (1 + (m : ℝ≥0)))
  have hgQuot_nn : ∀ x, 0 ≤ gQuot x := fun x ↦ div_nonneg (sq_nonneg _) (hf0_pos x).le
  have hgQuot_int : Integrable gQuot volume := by
    refine ((integrable_mvGaussianDensityVar d 4).const_mul
      (c ^ 2 * (n : ℝ)⁻¹ * 720 ^ (2 * d) * (3 : ℝ) ^ Ksum)).mono'
      hgQuot_meas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hgQuot_nn x)]
    exact hquot_four x
  have hR_le : ∫ x in R, gQuot x ≤ 1 / (4 * (n : ℝ)) := by
    let B_in : ℝ := (4 * Real.exp (M ^ 2 / 2)) ^ d * (m : ℝ) ^ ((d : ℝ) / 2)
    have hB_in_pos : 0 < B_in := by positivity
    have hpt_in : ∀ x ∈ R, gQuot x ≤ B_in * (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 :=
      fun x hx ↦ by
        dsimp only [gQuot]
        have hf0_lb := mvGaussianDensityVar_one_add_ge_box hm hx
        have hinv_eq : ((Real.exp (-M ^ 2 / 2) / 4) ^ d * (m : ℝ) ^ (-(d : ℝ) / 2))⁻¹ = B_in := by
          dsimp only [B_in]
          rw [mul_inv, ← inv_pow, inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_neg,
            ← Real.rpow_neg hm_pos.le, neg_div, neg_neg]
        rw [div_eq_mul_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (inv_anti₀ (by positivity) hf0_lb).trans_eq hinv_eq
    have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2) volume := by
      have h1 := l2SqLoss_l2MixturePDF_eq hm hc_pos.le hc_lt_one hcond hn_pos α β
      rw [l2SqLoss_def] at h1
      refine ⟨((hα_cont.measurable.sub hβ_cont.measurable).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
      rw [h1]
      exact ENNReal.ofReal_lt_top
    have hsq_val : ∫ x : EuclideanSpace ℝ (Fin d),
        (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 =
        ε ^ 2 * (2 * Real.pi) ^ d := by
      have hham1 : hammingDist α β = 1 := by
        rw [hammingDist, Finset.card_eq_one]
        refine ⟨idx₀, ?_⟩
        ext idx
        by_cases h : idx = idx₀
        · subst h
          simp [hidx₀_ne]
        · simp [h, hidx₀_uniq idx h]
      have h1 := l2SqLoss_l2MixturePDF_eq hm hc_pos.le hc_lt_one hcond hn_pos α β
      rw [l2SqLoss_eq_ofReal_integral hsq_int, hham1, Nat.cast_one, mul_one] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).mp h1
    calc ∫ x in R, gQuot x
        ≤ ∫ x in R, B_in * (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 :=
          setIntegral_mono_on hgQuot_int.integrableOn (hsq_int.const_mul B_in).integrableOn
            hR_meas hpt_in
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin d),
            B_in * (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 :=
          setIntegral_le_integral (hsq_int.const_mul B_in) (.of_forall fun _ ↦ by positivity)
      _ = B_in * (ε ^ 2 * (2 * Real.pi) ^ d) := by
          rw [integral_const_mul, hsq_val]
      _ = (c ^ 2 * C1) * (n : ℝ)⁻¹ := by
          dsimp only [B_in, C1]
          rw [hε_sq]
          have hm_cancel : (m : ℝ) ^ ((d : ℝ) / 2) * (m : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add hm_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
          calc (4 * Real.exp (M ^ 2 / 2)) ^ d * (m : ℝ) ^ ((d : ℝ) / 2) *
                (c ^ 2 * (n : ℝ)⁻¹ * (m : ℝ) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ d)
              = c ^ 2 * ((4 * Real.exp (M ^ 2 / 2)) ^ d * (2 * Real.pi) ^ d) *
                  ((m : ℝ) ^ ((d : ℝ) / 2) * (m : ℝ) ^ (-(d : ℝ) / 2)) * (n : ℝ)⁻¹ := by ring
            _ = (c ^ 2 * C1) * (n : ℝ)⁻¹ := by rw [hm_cancel, mul_one]
      _ ≤ (1 / 4) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hc_C1 (by positivity)
      _ = 1 / (4 * (n : ℝ)) := by ring
  have hRc_le : ∫ x in Rᶜ, gQuot x ≤ 1 / (4 * (n : ℝ)) := by
    have htail_kill : (3 : ℝ) ^ Ksum * Real.exp (-M ^ 2 * (m : ℝ) / 8) ≤ 1 := by
      have h3_le : (3 : ℝ) ^ Ksum ≤ Real.exp (2 * (d : ℝ) * (m : ℝ) * Real.log 3) := by
        calc (3 : ℝ) ^ Ksum
            ≤ (3 : ℝ) ^ (2 * d * m) := pow_le_pow_right₀ (by norm_num) hKsum_le
          _ = ((3 : ℝ) ^ ((2 * d * m : ℕ) : ℝ)) := (Real.rpow_natCast 3 (2 * d * m)).symm
          _ = Real.exp (((2 * d * m : ℕ) : ℝ) * Real.log 3) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
          _ = Real.exp (2 * (d : ℝ) * (m : ℝ) * Real.log 3) := by
              push_cast
              ring
      have hM_sq : 16 * ((d : ℝ) * Real.log 3) ≤ M ^ 2 := by
        dsimp only [M]
        have hs : Real.sqrt ((d : ℝ) * Real.log 3) ^ 2 = (d : ℝ) * Real.log 3 :=
          Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg ((d : ℝ) * Real.log 3)]
      calc (3 : ℝ) ^ Ksum * Real.exp (-M ^ 2 * (m : ℝ) / 8)
          ≤ Real.exp (2 * (d : ℝ) * (m : ℝ) * Real.log 3) *
              Real.exp (-M ^ 2 * (m : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right h3_le (Real.exp_pos _).le
        _ = Real.exp ((2 * (d : ℝ) * Real.log 3 - M ^ 2 / 8) * (m : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp 0 :=
            Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hm_pos.le)
        _ = 1 := Real.exp_zero
    calc ∫ x in Rᶜ, gQuot x
        ≤ ∫ x in Rᶜ, c ^ 2 * (n : ℝ)⁻¹ * 720 ^ (2 * d) * (3 : ℝ) ^ Ksum *
            mvGaussianDensityVar d 4 x :=
          setIntegral_mono_on hgQuot_int.integrableOn
            ((integrable_mvGaussianDensityVar d 4).const_mul _).integrableOn
            hR_meas.compl fun x _ ↦ hquot_four x
      _ = c ^ 2 * (n : ℝ)⁻¹ * 720 ^ (2 * d) * (3 : ℝ) ^ Ksum *
            ∫ x in Rᶜ, mvGaussianDensityVar d 4 x := integral_const_mul _ _
      _ ≤ c ^ 2 * (n : ℝ)⁻¹ * 720 ^ (2 * d) * (3 : ℝ) ^ Ksum *
            ((d : ℝ) * Real.exp (-M ^ 2 * (m : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left
            (integral_mvGaussianDensityVar_four_compl_le d m hM_pos.le) (by positivity)
      _ = (c ^ 2 * C2) * (n : ℝ)⁻¹ * ((3 : ℝ) ^ Ksum * Real.exp (-M ^ 2 * (m : ℝ) / 8)) := by
          dsimp only [C2]
          ring
      _ ≤ (1 / 4) * (n : ℝ)⁻¹ * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hc_C2 (by positivity)) htail_kill
            (by positivity) (by positivity)
      _ = 1 / (4 * (n : ℝ)) := by ring
  have hsum_R : ∫ x : EuclideanSpace ℝ (Fin d), gQuot x =
      (∫ x in R, gQuot x) + ∫ x in Rᶜ, gQuot x :=
    (integral_add_compl hR_meas hgQuot_int).symm
  have htotal : ∫ x : EuclideanSpace ℝ (Fin d),
      (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 / l2MixturePDF d m ε β x ≤
      1 / (2 * (n : ℝ) * (1 - c)) := by
    have hint_fβ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 / l2MixturePDF d m ε β x) volume := by
      refine (hgQuot_int.const_mul (1 - c)⁻¹).mono' ?_ (.of_forall fun x ↦ ?_)
      · exact (((hα_cont.measurable.sub hβ_cont.measurable).pow_const 2).div
          hβ_cont.measurable).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hβ_pos x).le)]
        exact hratio_le_f0 x
    calc ∫ x : EuclideanSpace ℝ (Fin d),
          (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 / l2MixturePDF d m ε β x
        ≤ ∫ x : EuclideanSpace ℝ (Fin d), (1 - c)⁻¹ * gQuot x :=
          integral_mono hint_fβ (hgQuot_int.const_mul _) hratio_le_f0
      _ = (1 - c)⁻¹ * ((∫ x in R, gQuot x) + ∫ x in Rᶜ, gQuot x) := by
          rw [integral_const_mul, hsum_R]
      _ ≤ (1 - c)⁻¹ * (1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hR_le hRc_le) (by positivity)
      _ = 1 / (2 * (n : ℝ) * (1 - c)) := by
          field_simp [hn_rpos.ne', (show (1 - c : ℝ) ≠ 0 by linarith)]
          ring
  have hint_fβ' : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (l2MixturePDF d m ε α x - l2MixturePDF d m ε β x) ^ 2 / l2MixturePDF d m ε β x) volume := by
    refine (hgQuot_int.const_mul (1 - c)⁻¹).mono' ?_ (.of_forall fun x ↦ ?_)
    · exact (((hα_cont.measurable.sub hβ_cont.measurable).pow_const 2).div
        hβ_cont.measurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hβ_pos x).le)]
      exact hratio_le_f0 x
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fβ'
    (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (hβ_pos x).le)]
  exact ENNReal.ofReal_le_ofReal htotal

end ChiSqNeighbor

/-! ### 2. Grid Scaling and Theorem 2.1 Minimax Lower Bound and Rate -/

section MainTheorem

private noncomputable def l2GridSize (d n : ℕ) : ℕ :=
  Nat.floor (Real.log (n : ℝ) / (10 * (d : ℝ)))

private noncomputable def l2Threshold (d : ℕ) : ℕ :=
  max 2 (Nat.ceil (Real.exp (120 * (d : ℝ))))

private lemma two_le_l2Threshold (d : ℕ) : 2 ≤ l2Threshold d := le_max_left _ _

private lemma l2GridSize_ge_twelve {d n : ℕ} (hd : 1 ≤ d) (hn : l2Threshold d ≤ n) :
    12 ≤ l2GridSize d n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hceil_le : (Nat.ceil (Real.exp (120 * (d : ℝ))) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right 2 (Nat.ceil (Real.exp (120 * (d : ℝ))))).trans hn
  have hexp_le : Real.exp (120 * (d : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans hceil_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans_le hexp_le
  have hlog_ge : 120 * (d : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.log_le_log (Real.exp_pos _) hexp_le).trans_eq' (Real.log_exp _)
  have hdiv_ge : (12 : ℝ) ≤ Real.log (n : ℝ) / (10 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact Nat.le_floor hdiv_ge

private lemma l2GridSize_ge_log_div {d n : ℕ} (hd : 1 ≤ d) (hn : l2Threshold d ≤ n) :
    Real.log (n : ℝ) / (20 * (d : ℝ)) ≤ (l2GridSize d n : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm12 : (12 : ℝ) ≤ (l2GridSize d n : ℝ) := by exact_mod_cast l2GridSize_ge_twelve hd hn
  have hlt : Real.log (n : ℝ) / (10 * (d : ℝ)) - 1 < (l2GridSize d n : ℝ) :=
    Nat.sub_one_lt_floor _
  have hdiv : Real.log (n : ℝ) / (10 * (d : ℝ)) ≤ 2 * (l2GridSize d n : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : Real.log (n : ℝ) ≤ 2 * (l2GridSize d n : ℝ) * (10 * (d : ℝ)) :=
    (div_le_iff₀ (by positivity)).mp hdiv
  linarith

private lemma l2GridSize_growth_le_sqrt {d n : ℕ} (hd : 1 ≤ d) (hn : l2Threshold d ≤ n) :
    (l2GridSize d n : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * l2GridSize d n) ≤
      Real.sqrt (n : ℝ) := by
  set m : ℕ := l2GridSize d n
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm12 : 12 ≤ m := l2GridSize_ge_twelve hd hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le_div : (m : ℝ) ≤ Real.log (n : ℝ) / (10 * (d : ℝ)) :=
    Nat.floor_le (by positivity)
  have h10dm : 10 * (d : ℝ) * (m : ℝ) ≤ Real.log (n : ℝ) := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 10 * (d : ℝ))).mp hm_le_div
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (two_le_l2Threshold d).trans hn
    exact_mod_cast (by omega : 0 < n)
  have hm_exp : (m : ℝ) ^ (5 * (d : ℝ) / 4) ≤ Real.exp (2 * (d : ℝ) * (m : ℝ)) := by
    have hm_le_e : (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    calc (m : ℝ) ^ (5 * (d : ℝ) / 4)
        ≤ (Real.exp (m : ℝ)) ^ (5 * (d : ℝ) / 4) :=
          Real.rpow_le_rpow hm_pos.le hm_le_e (by positivity)
      _ = Real.exp ((5 * (d : ℝ) / 4) * (m : ℝ)) := by
          rw [← Real.exp_mul]
          ring_nf
      _ ≤ Real.exp (2 * (d : ℝ) * (m : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  have h720_3 : (720 : ℝ) ^ d * (3 : ℝ) ^ (d * m) ≤ Real.exp (2 * (d : ℝ) * ((m : ℝ) + 6)) := by
    have h720 : (720 : ℝ) ≤ (3 : ℝ) ^ 6 := by norm_num
    have h3_exp : (3 : ℝ) ≤ Real.exp 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    calc (720 : ℝ) ^ d * (3 : ℝ) ^ (d * m)
        ≤ ((3 : ℝ) ^ 6) ^ d * (3 : ℝ) ^ (d * m) := by gcongr
      _ = (3 : ℝ) ^ (d * (m + 6)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ (Real.exp 2) ^ (d * (m + 6)) := pow_le_pow_left₀ (by norm_num) h3_exp _
      _ = Real.exp (2 * (d : ℝ) * ((m : ℝ) + 6)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have h12_le : 12 * (d : ℝ) ≤ (d : ℝ) * (m : ℝ) := by
    have hm12' : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm12
    nlinarith
  calc (m : ℝ) ^ (5 * (d : ℝ) / 4) * 720 ^ d * (3 : ℝ) ^ (d * m)
      = (m : ℝ) ^ (5 * (d : ℝ) / 4) * ((720 : ℝ) ^ d * (3 : ℝ) ^ (d * m)) := by ring
    _ ≤ Real.exp (2 * (d : ℝ) * (m : ℝ)) * Real.exp (2 * (d : ℝ) * ((m : ℝ) + 6)) :=
        mul_le_mul hm_exp h720_3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (4 * (d : ℝ) * (m : ℝ) + 12 * (d : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        linarith
    _ = Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]

/-- Minimax squared `L²` lower bound over all multivariate Gaussian location mixtures: for every
dimension `1 ≤ d`, there exists a constant `c > 0` depending only on `d` such that for every
sample size `2 ≤ n`, `ENNReal.ofReal (c * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ)) ≤
l2MinimaxRisk d n (gaussianLocationMixtures d)`. -/
theorem l2MinimaxRisk_ge_rate {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ENNReal.ofReal (c * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ)) ≤
        l2MinimaxRisk d n (gaussianLocationMixtures d) := by
  let N₀ : ℕ := l2Threshold d
  have hN₀_ge2 : 2 ≤ N₀ := two_le_l2Threshold d
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let c₀ : ℝ := l2PerturbScale d
  have hc₀_pos : 0 < c₀ := l2PerturbScale_pos hd
  have hc₀_le : c₀ ≤ 1 / 4 := l2PerturbScale_le_quarter d
  have hc₀_lt : c₀ < 1 := by linarith
  let c₁ : ℝ := c₀ ^ 2 / (24 * (20 * (d : ℝ)) ^ ((d : ℝ) / 2))
  have hc₁_pos : 0 < c₁ := by positivity
  have hF_props : ∀ g ∈ gaussianLocationMixtures d,
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧
        (∫ x, g x = 1) ∧ MemLp g 2 volume := fun g hg ↦ by
    obtain ⟨hpos, hcont, hint, hone, hmemLp, _⟩ := mem_gaussianLocationMixtures_props hg
    exact ⟨hcont.measurable, fun x ↦ (hpos x).le, hint, hone, hmemLp⟩
  have hlarge : ∀ n : ℕ, N₀ ≤ n →
      ENNReal.ofReal (c₁ * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ)) ≤
        l2MinimaxRisk d n (gaussianLocationMixtures d) := by
    intro n hn
    have hn_pos : 0 < n := by omega
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    set m : ℕ := l2GridSize d n
    have hm12 : 12 ≤ m := l2GridSize_ge_twelve hd hn
    have hm3 : 3 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hcond := l2GridSize_growth_le_sqrt hd hn
    set ε : ℝ := c₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(d : ℝ) / 4)
    have hε_nn : 0 ≤ ε := by positivity
    let eIdx : Fin (m ^ d) ≃ (Fin d → Fin m) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])).symm
    let fHyp : (Fin (m ^ d) → Bool) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun τ ↦ l2MixturePDF d m ε (fun idx ↦ τ (eIdx.symm idx))
    have hfHyp_mem : ∀ τ, fHyp τ ∈ gaussianLocationMixtures d := fun τ ↦
      l2MixturePDF_mem_gaussianLocationMixtures hd hm3 hc₀_pos.le hc₀_lt hcond hn_pos _
    have hsep : ∀ τ τ',
        ENNReal.ofReal (ε ^ 2 * (hammingDist τ τ' : ℝ)) ≤ l2SqLoss d (fHyp τ) (fHyp τ') := by
      intro τ τ'
      rw [l2SqLoss_l2MixturePDF_eq hm3 hc₀_pos.le hc₀_lt hcond hn_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have hham_eq : hammingDist (fun idx ↦ τ (eIdx.symm idx))
          (fun idx ↦ τ' (eIdx.symm idx)) = hammingDist τ τ' := by
        simp only [hammingDist]
        exact Finset.card_bij (fun idx _ ↦ eIdx.symm idx)
          (fun idx hidx ↦ by simpa using hidx)
          (fun _ _ _ _ h ↦ eIdx.symm.injective h)
          (fun j hj ↦ ⟨eIdx j, by simpa using hj, by simp⟩)
      rw [hham_eq]
      have h2pi_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ d :=
        one_le_pow₀ (by linarith [Real.two_le_pi])
      calc ε ^ 2 * (hammingDist τ τ' : ℝ)
          = ε ^ 2 * 1 * (hammingDist τ τ' : ℝ) := by ring
        _ ≤ ε ^ 2 * (2 * Real.pi) ^ d * (hammingDist τ τ' : ℝ) := by gcongr
    have hchi : ∀ τ τ', hammingDist τ τ' = 1 →
        chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (fHyp τ x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (fHyp τ' x)) ≤
          ENNReal.ofReal (1 / (2 * (n : ℝ) * (1 - c₀))) := by
      intro τ τ' h1
      have hham_eq : hammingDist (fun idx ↦ τ (eIdx.symm idx))
          (fun idx ↦ τ' (eIdx.symm idx)) = 1 := by
        rw [← h1]
        simp only [hammingDist]
        exact Finset.card_bij (fun idx _ ↦ eIdx.symm idx)
          (fun idx hidx ↦ by simpa using hidx)
          (fun _ _ _ _ h ↦ eIdx.symm.injective h)
          (fun j hj ↦ ⟨eIdx j, by simpa using hj, by simp⟩)
      exact chiSqDiv_l2MixturePDF_neighbor_le hd hm3 hcond hn_pos _ _ hham_eq
    have hγ : (1 / 3 : ℝ) ≤ 1 - Real.sqrt ((n : ℝ) / 2 * (1 / (2 * (n : ℝ) * (1 - c₀)))) := by
      have hprod_le : (n : ℝ) / 2 * (1 / (2 * (n : ℝ) * (1 - c₀))) ≤ 4 / 9 := by
        have h1c : (3 / 4 : ℝ) ≤ 1 - c₀ := by linarith
        have hcancel : (n : ℝ) / 2 * (1 / (2 * (n : ℝ) * (1 - c₀))) =
            1 / (4 * (1 - c₀)) := by
          field_simp [hn_rpos.ne', (show (1 - c₀ : ℝ) ≠ 0 by linarith)]
          ring
        rw [hcancel, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hsqrt_le : Real.sqrt ((n : ℝ) / 2 * (1 / (2 * (n : ℝ) * (1 - c₀)))) ≤ 2 / 3 := by
        calc Real.sqrt ((n : ℝ) / 2 * (1 / (2 * (n : ℝ) * (1 - c₀))))
            ≤ Real.sqrt (4 / 9) := Real.sqrt_le_sqrt hprod_le
          _ = 2 / 3 := by
              rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hass := assouad_l2MinimaxRisk_ge fHyp hfHyp_mem hF_props
      (sq_nonneg ε) (by positivity) hsep hchi hγ
    refine (ENNReal.ofReal_le_ofReal ?_).trans hass
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hm_rpow : (Real.log (n : ℝ)) ^ ((d : ℝ) / 2) / (20 * (d : ℝ)) ^ ((d : ℝ) / 2) ≤
        (m : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← Real.div_rpow hlog_nn (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (l2GridSize_ge_log_div hd hn) (by positivity)
    have hε_sq : ε ^ 2 = c₀ ^ 2 * (n : ℝ)⁻¹ * (m : ℝ) ^ (-(d : ℝ) / 2) := by
      dsimp only [ε]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hn_rpos.le,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
        ← Real.rpow_natCast ((m : ℝ) ^ (-(d : ℝ) / 4)) 2, ← Real.rpow_mul hm_pos.le]
      congr 1
      congr 1
      ring
    have hm_comb : ((m ^ d : ℕ) : ℝ) * (m : ℝ) ^ (-(d : ℝ) / 2) = (m : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_add hm_pos]
      congr 1
      ring
    calc c₁ * (Real.log (n : ℝ)) ^ ((d : ℝ) / 2) / (n : ℝ)
        = (c₀ ^ 2 / 24) * ((Real.log (n : ℝ)) ^ ((d : ℝ) / 2) / (20 * (d : ℝ)) ^ ((d : ℝ) / 2)) *
            (n : ℝ)⁻¹ := by
          dsimp only [c₁]
          ring
      _ ≤ (c₀ ^ 2 / 24) * (m : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ)⁻¹ := by gcongr
      _ = ((m ^ d : ℕ) : ℝ) / 8 * ε ^ 2 * (1 / 3) := by
          rw [hε_sq, ← hm_comb]
          ring
  let c_final : ℝ := (2 / (N₀ : ℝ)) * c₁
  refine ⟨c_final, by positivity, fun n hn2 ↦ ?_⟩
  by_cases hn_ge : N₀ ≤ n
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (hlarge n hn_ge)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hratio : 2 / (N₀ : ℝ) ≤ 1 := (div_le_one hN₀_pos).mpr (by exact_mod_cast hN₀_ge2)
    dsimp only [c_final]
    calc (2 / (N₀ : ℝ)) * c₁ * (Real.log (n : ℝ)) ^ ((d : ℝ) / 2) / (n : ℝ)
        = (2 / (N₀ : ℝ)) * (c₁ * (Real.log (n : ℝ)) ^ ((d : ℝ) / 2) / (n : ℝ)) := by ring
      _ ≤ 1 * (c₁ * (Real.log (n : ℝ)) ^ ((d : ℝ) / 2) / (n : ℝ)) := by gcongr
      _ = c₁ * (Real.log (n : ℝ)) ^ ((d : ℝ) / 2) / (n : ℝ) := one_mul _
  · have hn_le : n ≤ N₀ := le_of_not_ge hn_ge
    have hanti := l2MinimaxRisk_antitone (d := d) hn_le fun g hg ↦ by
      obtain ⟨hpos, hcont, hint, hone, _, _⟩ := mem_gaussianLocationMixtures_props hg
      exact ⟨hcont.measurable, fun x ↦ (hpos x).le, hint, hone⟩
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((hlarge N₀ le_rfl).trans hanti)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_le_N₀ : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn_le
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hlog_pow : (Real.log (n : ℝ)) ^ ((d : ℝ) / 2) ≤ (Real.log (N₀ : ℝ)) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow hlog_n_nn (Real.log_le_log (by linarith) hn_le_N₀) (by positivity)
    have hinv_n : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn_ge2
    dsimp only [c_final]
    calc (2 / (N₀ : ℝ)) * c₁ * (Real.log (n : ℝ)) ^ ((d : ℝ) / 2) / (n : ℝ)
        = c₁ * (Real.log (n : ℝ)) ^ ((d : ℝ) / 2) * (n : ℝ)⁻¹ * (2 / (N₀ : ℝ)) := by ring
      _ ≤ c₁ * (Real.log (N₀ : ℝ)) ^ ((d : ℝ) / 2) * (2 : ℝ)⁻¹ * (2 / (N₀ : ℝ)) := by gcongr
      _ = c₁ * (Real.log (N₀ : ℝ)) ^ ((d : ℝ) / 2) / (N₀ : ℝ) := by
          field_simp [hN₀_pos.ne']

/-- Matching two-sided minimax `L²` rate over `gaussianLocationMixtures d`: for every
dimension `1 ≤ d`, there exist positive constants `c, C > 0` depending only on `d` such that for
all sample sizes `2 ≤ n`, `ENNReal.ofReal (c * (log n)^{d/2} / n) ≤ l2MinimaxRisk d n
(gaussianLocationMixtures d)` and `l2MinimaxRisk d n (gaussianLocationMixtures d) ≤
ENNReal.ofReal (C * (log n)^{d/2} / n)`. -/
theorem l2MinimaxRisk_rate {d : ℕ} (hd : 1 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ENNReal.ofReal (c * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ)) ≤
        l2MinimaxRisk d n (gaussianLocationMixtures d) ∧
      l2MinimaxRisk d n (gaussianLocationMixtures d) ≤
        ENNReal.ofReal (C * (Real.log n) ^ ((d : ℝ) / 2) / (n : ℝ)) := by
  obtain ⟨c, hc, hlb⟩ := l2MinimaxRisk_ge_rate hd
  obtain ⟨C, hC, hub⟩ := l2MinimaxRisk_le_rate d
  exact ⟨c, C, hc, hC, fun n hn ↦ ⟨hlb n hn, hub n hn⟩⟩

end MainTheorem

end Papers.arxiv_2012_00444
