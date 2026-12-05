module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Alexey A. Naumov, and
Vladimir V. Ulyanov, "Two-sided inequalities for the density function's maximum of weighted sum
of chi-square variables", arXiv:2012.10747 (v1, 2020-12-19), https://arxiv.org/abs/2012.10747.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2012_10747.CharFunBounds
public import Papers.arxiv_2012_10747.DensityFormulas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Main Two-Sided Density-Maximum Theorems for Weighted Chi-Squared Sums

Dimension-free two-sided bounds on the essential density supremum (`ProbabilityTheory.densityMax`
and `ProbabilityTheory.densityEssSup`) of finite weighted sums of centered and non-centered
chi-square random variables

$$W_a = \sum_{k=1}^{n} \lambda_k (Z_k - a_k)^2$$

for independent standard normal random variables $Z_k \sim N(0, 1)$, together with concrete
non-degenerate finite-dimensional witnesses, from Sergey G. Bobkov, Alexey A. Naumov, and
Vladimir V. Ulyanov, *Two-sided inequalities for the density function's maximum of weighted sum of
chi-square variables* (`BNU_Arxiv_2020.tex`, `arXiv:2012.10747v1`).

## Main declarations

* `ProbabilityTheory.theorem1_central_weightedChiSq`: dimension-free two-sided density-maximum
  bounds $c_0 (A_1 A_2)^{-1/4} \le M(W_0) \le c_1 (A_1 A_2)^{-1/4}$ for centered sums with
  $2 \le n$ and antitone strictly positive weights.
* `ProbabilityTheory.theorem1_central_weightedChiSq_essSup`: extended-nonnegative form of the
  centered two-sided bounds valid for all $1 \le n$ in `ℝ≥0∞`, including divergence
  $M(W_0) = \infty$ at $n = 1$ where $A_2 = 0$.
* `ProbabilityTheory.theorem2_weightedChiSq_lower_essSup`: unconditional extended-nonnegative lower
  bound $\mathrm{ENNReal.ofReal}((4\sqrt{3}\sqrt{A_1 + B_1})^{-1}) \le \mathrm{densityEssSup}$
  for arbitrary $1 \le n$ and shifts $a$.
* `ProbabilityTheory.theorem2_weightedChiSq_lower`: real-valued lower bound
  $(4\sqrt{3}\sqrt{A_1 + B_1})^{-1} \le M(W_a)$ for all $2 \le n$ and arbitrary shifts $a$ without
  dominance restrictions on $\lambda_1$.
* `ProbabilityTheory.theorem2_weightedChiSq_twoSided`: two-sided bounds
  $(4\sqrt{3}\sqrt{A_1 + B_1})^{-1} \le M(W_a) \le 2 / \sqrt{A_1 + B_1}$ under
  $\lambda_1^2 \le A_1 / 3$.
* `ProbabilityTheory.theorem1_witness_five`: concrete five-variable product-Gaussian witness
  inhabiting all hypotheses and the conclusion of
  `ProbabilityTheory.theorem1_central_weightedChiSq`.
* `ProbabilityTheory.theorem2_witness_three`: concrete three-variable shifted product-Gaussian
  witness inhabiting all hypotheses and the conclusion of
  `ProbabilityTheory.theorem2_weightedChiSq_twoSided`.

## Source correspondence

* `BNU_Arxiv_2020.tex` (`arXiv:2012.10747v1`):
  - Section 2 and Section 4 (`\label{1}`, `\label{conv}`, `\label{convlow}`, lines 177–194 and
    423–590): `ProbabilityTheory.theorem1_central_weightedChiSq`,
    `ProbabilityTheory.theorem1_central_weightedChiSq_essSup`, and
    `ProbabilityTheory.theorem1_witness_five`.
  - Section 2 and Section 4 (`\label{2}`, lines 218–243 and 592–745):
    `ProbabilityTheory.theorem2_weightedChiSq_lower_essSup`,
    `ProbabilityTheory.theorem2_weightedChiSq_lower`,
    `ProbabilityTheory.theorem2_weightedChiSq_twoSided`, and
    `ProbabilityTheory.theorem2_witness_three`.

## Formalization notes

None for the main theorem statements (Theorem 1, Theorem 2); see
`Papers/arxiv_2012_10747/CharFunBounds.lean` and `Papers/arxiv_2012_10747/DensityFormulas.lean`
for formalization notes on intermediate formulas in Section 4.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.«arxiv_2012_10747»

/-! ### Auxiliary numerical and scaling lemmas -/

private lemma theorem1LowerConst_lt_half : theorem1LowerConst < 1 / 2 := by
  rw [theorem1LowerConst_def, one_div, inv_lt_inv₀ (by positivity) two_pos]
  have hexp : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
  have hsqrt : 1 < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  nlinarith

private lemma one_le_theorem1UpperConst : 1 ≤ theorem1UpperConst := by
  rw [theorem1UpperConst_def, le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
  have hsqrt : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  linarith

private lemma two_rpow_neg_three_fourths_le_theorem1UpperConst :
    (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ theorem1UpperConst :=
  (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)).trans one_le_theorem1UpperConst

private lemma theorem1LowerConst_mul_two_le :
    theorem1LowerConst * 2 ≤ (4 * Real.sqrt 3)⁻¹ := by
  rw [theorem1LowerConst_def]
  have hexp1 : (27 : ℝ) / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp2 : 7 < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    rw [h2]
    nlinarith
  have hsqrt2pi : 2 < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hinv1 : (4 * Real.exp 2 * Real.sqrt (2 * Real.pi))⁻¹ < 1 / 56 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) (by nlinarith)
  have hsqrt3 : 4 * Real.sqrt 3 < 8 := by
    have h : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hinv2 : (1 / 8 : ℝ) < (4 * Real.sqrt 3)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) hsqrt3
  linarith

private lemma densityMax_weightedChiSq_homog {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Fin n → Ω → ℝ}
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (lam a : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    densityMax (P.map (weightedChiSq Z lam a)) =
      s⁻¹ * densityMax (P.map (weightedChiSq Z (fun k ↦ s⁻¹ * lam k) a)) := by
  let lam' : Fin n → ℝ := fun k ↦ s⁻¹ * lam k
  have hsc : weightedChiSq Z lam a = fun ω ↦ s * weightedChiSq Z lam' a ω := by
    rw [← weightedChiSq_scale]
    congr 1
    ext k
    simp [lam', mul_inv_cancel_left₀ hs.ne']
  have hm : AEMeasurable (weightedChiSq Z lam' a) P := aemeasurable_weightedChiSq hlaw lam' a
  have hfn :
      (fun ω ↦ s * weightedChiSq Z lam' a ω) = (fun x : ℝ ↦ s * x) ∘ weightedChiSq Z lam' a :=
    rfl
  rw [hsc, hfn, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm,
    densityMax_map_const_mul, abs_of_pos hs]

private lemma weightedChiSqA1_inv_sqrt_mul {n : ℕ} {lam : Fin n → ℝ}
    (hA1 : 0 < weightedChiSqA1 lam) :
    weightedChiSqA1 (fun k ↦ (Real.sqrt (weightedChiSqA1 lam))⁻¹ * lam k) = 1 := by
  rw [weightedChiSqA1_scale, inv_pow, Real.sq_sqrt hA1.le, inv_mul_cancel₀ hA1.ne']

/-! ### Independence, convolution, and integral estimates for Theorem 1 -/

private lemma weightedChiSqA1_tail_div_sqrt {m : ℕ} {lam : Fin (m + 1) → ℝ}
    (hA2 : 0 < weightedChiSqA2 lam) :
    weightedChiSqA1 (fun j : Fin m ↦ lam j.succ / Real.sqrt (weightedChiSqA2 lam)) = 1 := by
  have hA2_succ : ∑ j : Fin m, lam j.succ ^ 2 = weightedChiSqA2 lam := by
    rw [weightedChiSqA2_succ, weightedChiSqA1_def]
    rfl
  rw [weightedChiSqA1_def]
  calc ∑ j : Fin m, (lam j.succ / Real.sqrt (weightedChiSqA2 lam)) ^ 2
      = (∑ j : Fin m, lam j.succ ^ 2) / Real.sqrt (weightedChiSqA2 lam) ^ 2 := by
        simp only [div_pow, ← Finset.sum_div]
    _ = weightedChiSqA2 lam / weightedChiSqA2 lam := by rw [hA2_succ, Real.sq_sqrt hA2.le]
    _ = 1 := div_self hA2.ne'

private lemma weightedChiSq_split_head_tail {m : ℕ} {Ω : Type*} (Z : Fin (m + 1) → Ω → ℝ)
    {lam : Fin (m + 1) → ℝ} (hA2 : 0 < weightedChiSqA2 lam) :
    weightedChiSq Z lam 0 = fun ω ↦
      lam 0 * Z 0 ω ^ 2 +
        Real.sqrt (weightedChiSqA2 lam) *
          weightedChiSq (fun j ↦ Z j.succ)
            (fun j ↦ lam j.succ / Real.sqrt (weightedChiSqA2 lam)) 0 ω := by
  ext ω
  rw [weightedChiSq_apply, Fin.sum_univ_succ]
  simp only [weightedChiSq_apply, Pi.zero_apply, sub_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrt_ne : Real.sqrt (weightedChiSqA2 lam) ≠ 0 := (Real.sqrt_pos.mpr hA2).ne'
  field_simp

private lemma indepFun_head_tail_weightedChiSq {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin (m + 1) → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (alpha : Fin m → ℝ) :
    IndepFun (Z 0) (weightedChiSq (fun j ↦ Z j.succ) alpha 0) P := by
  let S₀ : Finset (Fin (m + 1)) := {0}
  let S₁ : Finset (Fin (m + 1)) := Finset.univ.erase 0
  have hdisj : Disjoint S₀ S₁ := by simp [S₀, S₁]
  have hmeas : ∀ k, AEMeasurable (Z k) P := fun k ↦ (hlaw k).aemeasurable
  have hind := hindep.indepFun_finset₀ S₀ S₁ hdisj hmeas
  let φ : (↥S₀ → ℝ) → ℝ := fun f ↦ f ⟨0, Finset.mem_singleton_self 0⟩
  let ψ : (↥S₁ → ℝ) → ℝ := fun f ↦
    ∑ j : Fin m, alpha j *
      (f ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩⟩) ^ 2
  have hφ : Measurable φ := by fun_prop
  have hψ : Measurable ψ := by fun_prop
  have hres := hind.comp hφ hψ
  refine hres.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [ψ, weightedChiSq_apply]

private lemma intervalIntegrable_inv_sqrt_sub {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun y : ℝ ↦ (Real.sqrt (x - y))⁻¹) volume 0 x := by
  have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hcomp : IntervalIntegrable (fun y : ℝ ↦ (x - y) ^ (-(1 / 2 : ℝ))) volume 0 x := by
    simpa only [sub_self, sub_zero] using (hrpow.comp_sub_left x).symm
  refine hcomp.congr fun y hy ↦ ?_
  rw [Set.uIoc_of_le hx] at hy
  rw [Real.rpow_neg (sub_nonneg.mpr hy.2), ← Real.sqrt_eq_rpow]

private lemma integral_inv_sqrt_sub_eq {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, (Real.sqrt (b - y))⁻¹ = 2 * Real.sqrt (b - a) := by
  have hsub :
      (∫ y in a..b, (Real.sqrt (b - y))⁻¹) = ∫ u in (0 : ℝ)..(b - a), u ^ (-(1 / 2 : ℝ)) := by
    have hcomp :
        (∫ y in a..b, (Real.sqrt (b - y))⁻¹) = ∫ u in (0 : ℝ)..(b - a), (Real.sqrt u)⁻¹ := by
      simpa only [sub_self] using
        (intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (Real.sqrt u)⁻¹) b (a := a)
          (b := b))
    rw [hcomp]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [Set.uIoc_of_le (sub_nonneg.mpr hab)] at hu
    rw [Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
  rw [hsub, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
  have hpos : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
  rw [hpos, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  ring

private lemma integral_convLow_integrand_le {lam₀ : ℝ} (A₂ : ℝ) (hl0 : 0 < lam₀)
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_nn : ∀ y, 0 ≤ q y) (hq_half : ∀ y, q y ≤ 1 / 2)
    (hq_int : Integrable q volume) (hq_one : ∫ y, q y = 1) {x : ℝ} (hx : 0 < x) :
    ∫ y in (0 : ℝ)..x,
        (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y ≤
      2 := by
  let f : ℝ → ℝ := fun y ↦
    (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y
  have hf_meas : Measurable f := by
    have hq_meas : Measurable q := hq_cont.measurable
    dsimp [f]
    fun_prop
  have hf_int : IntervalIntegrable f volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    have hdom : IntegrableOn (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (x - y))⁻¹) (Set.Ioc 0 x)
        volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp
        (intervalIntegrable_inv_sqrt_sub hx.le)).const_mul (1 / 2)
    refine hdom.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hxy_nn : 0 ≤ x - y := sub_nonneg.mpr hy.2
    have hexp_le : Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul, neg_div, neg_nonpos]; positivity
    have hsqrt_nn : 0 ≤ (Real.sqrt (x - y))⁻¹ := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hsqrt_nn (Real.exp_pos _).le) (hq_nn y))]
    calc (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y
        ≤ (Real.sqrt (x - y))⁻¹ * 1 * (1 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hsqrt_nn) (hq_half y) (hq_nn y)
            (mul_nonneg hsqrt_nn zero_le_one)
      _ = (1 / 2 : ℝ) * (Real.sqrt (x - y))⁻¹ := by ring
  let c : ℝ := max (x - 1) 0
  have hc_ge : 0 ≤ c := le_max_right _ _
  have hc_le : c ≤ x := max_le (by linarith) hx.le
  have hc_uIcc : c ∈ Set.uIcc 0 x := Set.mem_uIcc.mpr (Or.inl ⟨hc_ge, hc_le⟩)
  have hf_0c : IntervalIntegrable f volume 0 c :=
    hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hc_uIcc)
  have hf_cx : IntervalIntegrable f volume c x :=
    hf_int.mono_set (Set.uIcc_subset_uIcc hc_uIcc Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_0c hf_cx]
  have hpart1 : ∫ y in (0 : ℝ)..c, f y ≤ 1 := by
    rcases eq_or_lt_of_le hc_ge with hc0 | hc_pos
    · rw [← hc0, intervalIntegral.integral_same]
      norm_num
    · have hc_eq : c = x - 1 := by
        rcases lt_max_iff.mp hc_pos with h1 | h2
        · exact max_eq_left h1.le
        · exact absurd h2 (lt_irrefl 0)
      have hmono : ∫ y in (0 : ℝ)..c, f y ≤ ∫ y in (0 : ℝ)..c, q y := by
        refine intervalIntegral.integral_mono_on hc_ge hf_0c (hq_cont.intervalIntegrable 0 c)
          fun y hy ↦ ?_
        have hxy1 : 1 ≤ x - y := by
          have hyc : y ≤ x - 1 := hc_eq ▸ hy.2
          linarith
        have hsqrt1 : 1 ≤ Real.sqrt (x - y) := Real.one_le_sqrt.mpr hxy1
        have hinv1 : (Real.sqrt (x - y))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt1
        have hexp1 : Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_mul, neg_div, neg_nonpos]
          have hxy0 : 0 ≤ x - y := by linarith
          positivity
        dsimp [f]
        calc (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y
            ≤ 1 * 1 * q y :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hinv1 hexp1 (Real.exp_pos _).le zero_le_one) (hq_nn y)
          _ = q y := by ring
      have hq_le : ∫ y in (0 : ℝ)..c, q y ≤ 1 := by
        rw [intervalIntegral.integral_of_le hc_ge, ← hq_one]
        exact setIntegral_le_integral hq_int (Filter.Eventually.of_forall hq_nn)
      exact hmono.trans hq_le
  have hpart2 : ∫ y in c..x, f y ≤ 1 := by
    have hdom_cx :
        IntervalIntegrable (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt (x - y))⁻¹) volume c x :=
      ((intervalIntegrable_inv_sqrt_sub hx.le).mono_set
        (Set.uIcc_subset_uIcc hc_uIcc Set.right_mem_uIcc)).const_mul (1 / 2)
    have hmono : ∫ y in c..x, f y ≤ ∫ y in c..x, (1 / 2 : ℝ) * (Real.sqrt (x - y))⁻¹ := by
      refine intervalIntegral.integral_mono_on hc_le hf_cx hdom_cx fun y hy ↦ ?_
      have hxy0 : 0 ≤ x - y := sub_nonneg.mpr hy.2
      have hexp1 : Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul, neg_div, neg_nonpos]
        positivity
      dsimp [f]
      calc (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A₂ / (2 * lam₀)) * q y
          ≤ (Real.sqrt (x - y))⁻¹ * 1 * (1 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (by positivity)) (hq_half y) (hq_nn y)
              (by positivity)
        _ = (1 / 2 : ℝ) * (Real.sqrt (x - y))⁻¹ := by ring
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub_eq hc_le] at hmono
    have hxc_le : x - c ≤ 1 := by
      have : x - 1 ≤ c := le_max_left _ _
      linarith
    have hsqrt_le : Real.sqrt (x - c) ≤ 1 := Real.sqrt_le_one.mpr hxc_le
    linarith
  linarith

/-! ### Unit-normalized (`A₁ = 1`, `n ≥ 3`) proof of Theorem 1 -/

private lemma theorem1_unit_upper {n : ℕ} (hn : 3 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hmono : Antitone lam) (hpos : ∀ k, 0 < lam k) (hA1 : weightedChiSqA1 lam = 1) :
    densityMax (P.map (weightedChiSq Z lam 0)) ≤
      theorem1UpperConst * (weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set A2 : ℝ := weightedChiSqA2 lam
  have hA2_pos : 0 < A2 := weightedChiSqA2_pos (by omega) hpos
  let k₀ : Fin n := ⟨0, by omega⟩
  let k₁ : Fin n := ⟨1, by omega⟩
  have hA1_split : 1 = lam k₀ ^ 2 + A2 := by
    rw [← hA1, weightedChiSqA1_eq_sq_add_A2 (by omega) lam]
  have hA2_lt_one : A2 < 1 := by
    have hk0_pos : 0 < lam k₀ ^ 2 := sq_pos_of_pos (hpos k₀)
    linarith
  have hA2_rpow_ge_one : 1 ≤ A2 ^ (-(1 / 4 : ℝ)) := by
    have h1 : A2 ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hA2_pos.le hA2_lt_one.le (by norm_num)
    rw [Real.rpow_neg hA2_pos.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hA2_pos _) |>.mpr h1
  by_cases hlam0 : lam k₀ ≤ 1 / 2
  · have hsum : ∑ k : Fin n, lam k ^ 2 = 1 := by rwa [← weightedChiSqA1_def]
    have hbdd : ∀ k : Fin n, lam k ^ 2 ≤ 1 / 4 := fun k ↦ by
      have hk_le : lam k ≤ lam k₀ := hmono (Fin.mk_le_mk.mpr (Nat.zero_le k))
      have hk_pos : 0 < lam k := hpos k
      nlinarith
    have hm4 := (centralWeightedChiSq_m4_le_half hindep hlaw hsum hbdd).2.1
    have hconst : (1 / 2 : ℝ) ≤ theorem1UpperConst * A2 ^ (-(1 / 4 : ℝ)) := by
      have hc1 : 1 ≤ theorem1UpperConst := one_le_theorem1UpperConst
      nlinarith
    exact hm4.trans hconst
  · push Not at hlam0
    by_cases hlam1 : Real.sqrt A2 / 2 ≤ lam k₁
    · have hk01 : k₀ ≠ k₁ := Fin.ne_of_val_ne zero_ne_one
      have hle_ess := densityEssSup_weightedChiSq_le_pair hindep hlaw hpos 0 hk01
      have hpair_eq :
          densityEssSup (P.map (fun ω ↦ lam k₀ * (Z k₀ ω - 0) ^ 2 + lam k₁ * (Z k₁ ω - 0) ^ 2)) =
            ENNReal.ofReal ((2 * Real.sqrt (lam k₀ * lam k₁))⁻¹) := by
        simpa only [sub_zero] using
          densityEssSup_central_two (hindep.indepFun hk01) (hlaw k₀) (hlaw k₁)
            (hpos k₀) (hpos k₁)
      have hmax_le :
          densityMax (P.map (weightedChiSq Z lam 0)) ≤ (2 * Real.sqrt (lam k₀ * lam k₁))⁻¹ := by
        rw [densityMax_def, ← ENNReal.toReal_ofReal (by positivity :
          0 ≤ (2 * Real.sqrt (lam k₀ * lam k₁))⁻¹), ← hpair_eq]
        exact ENNReal.toReal_mono (hpair_eq ▸ ENNReal.ofReal_ne_top) hle_ess
      have hprod_ge : Real.sqrt A2 / 4 ≤ lam k₀ * lam k₁ := by
        have hrt_nn : 0 ≤ Real.sqrt A2 := Real.sqrt_nonneg A2
        nlinarith
      have hsqrt_prod :
          A2 ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt (lam k₀ * lam k₁) := by
        have hsqrt_eq : A2 ^ (1 / 4 : ℝ) = 2 * Real.sqrt (Real.sqrt A2 / 4) := by
          rw [Real.sqrt_div (Real.sqrt_nonneg A2), show Real.sqrt 4 = 2 by
            rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hA2_pos.le]
          ring_nf
        rw [hsqrt_eq]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_ge) zero_le_two
      have hinv_le : (2 * Real.sqrt (lam k₀ * lam k₁))⁻¹ ≤ A2 ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hA2_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hA2_pos _) hsqrt_prod
      have hc1 : A2 ^ (-(1 / 4 : ℝ)) ≤ theorem1UpperConst * A2 ^ (-(1 / 4 : ℝ)) := by
        have h1 : 1 ≤ theorem1UpperConst := one_le_theorem1UpperConst
        have hr_nn : 0 ≤ A2 ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hA2_pos.le _
        nlinarith
      exact hmax_le.trans (hinv_le.trans hc1)
    · push Not at hlam1
      cases n with
      | zero => omega
      | succ m =>
        let Z' : Fin m → Ω → ℝ := fun j ω ↦ Z j.succ ω
        let alpha : Fin m → ℝ := fun j ↦ lam j.succ / Real.sqrt A2
        let ξ : Ω → ℝ := weightedChiSq Z' alpha 0
        have hZ'_indep : iIndepFun Z' P := hindep.precomp (Fin.succ_injective m)
        have hZ'_law : ∀ j : Fin m, HasLaw (Z' j) (gaussianReal 0 1) P := fun j ↦ hlaw j.succ
        have halpha_sum : ∑ j : Fin m, alpha j ^ 2 = 1 := by
          rw [← weightedChiSqA1_def]
          exact weightedChiSqA1_tail_div_sqrt hA2_pos
        have halpha_bdd : ∀ j : Fin m, alpha j ^ 2 ≤ 1 / 4 := by
          intro j
          have hj_ge : (1 : ℕ) ≤ (j.succ : ℕ) := by simp
          have hj_le : lam j.succ ≤ lam k₁ := hmono (Fin.mk_le_mk.mpr hj_ge)
          have halpha_le : alpha j ≤ 1 / 2 := by
            dsimp [alpha]
            rw [div_le_iff₀ (Real.sqrt_pos.mpr hA2_pos)]
            linarith
          have halpha_nn : 0 ≤ alpha j := div_nonneg (hpos j.succ).le (Real.sqrt_nonneg A2)
          nlinarith
        obtain ⟨_, _, hq_le, hq_law⟩ :=
          centralWeightedChiSq_m4_le_half hZ'_indep hZ'_law halpha_sum halpha_bdd
        let q : ℝ → ℝ := (P.map ξ).charFunDensity
        have hq_cont : Continuous q := Measure.continuous_charFunDensity
        have hq_nn : ∀ y, 0 ≤ q y := fun y ↦ Measure.charFunDensity_nonneg (μ := P.map ξ) y
        have hξ_meas : AEMeasurable ξ P := aemeasurable_weightedChiSq hZ'_law alpha 0
        have hξ_nn : ∀ ω, 0 ≤ ξ ω := weightedChiSq_nonneg fun j ↦
          div_nonneg (hpos j.succ).le (Real.sqrt_nonneg A2)
        have hq_iio : (volume.withDensity fun y ↦ ENNReal.ofReal (q y)) (Set.Iio 0) = 0 := by
          rw [← hq_law, Measure.map_apply_of_aemeasurable hξ_meas measurableSet_Iio]
          have hpre : ξ ⁻¹' Set.Iio 0 = ∅ := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
            exact hξ_nn ω
          rw [hpre, measure_empty]
        have hq_zero : ∀ y ≤ 0, q y = 0 :=
          continuous_eq_zero_on_Iic_of_withDensity_Iio_eq_zero hq_cont hq_nn hq_iio
        have hq_int : Integrable q volume := by
          refine ⟨hq_cont.measurable.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hq_nn)]
          have huniv : (P.map ξ) Set.univ = 1 := measure_univ
          rw [hq_law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
          exact huniv ▸ ENNReal.one_lt_top
        have hq_one : ∫ y, q y = 1 := by
          have huniv : (P.map ξ) Set.univ = 1 := measure_univ
          rw [hq_law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
          rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hq_nn)
            hq_cont.measurable.aestronglyMeasurable, huniv, ENNReal.toReal_one]
        have hind_Z0ξ : IndepFun (Z 0) ξ P := indepFun_head_tail_weightedChiSq hindep hlaw alpha
        have hW_eq := weightedChiSq_split_head_tail Z hA2_pos
        change weightedChiSq Z lam 0 = fun ω ↦ lam 0 * Z 0 ω ^ 2 + Real.sqrt A2 * ξ ω at hW_eq
        rw [hW_eq]
        refine densityMax_convLow_le_of_forall_le (hpos 0) hA2_pos hind_Z0ξ (hlaw 0) hq_law
          hq_cont hq_nn hq_zero
          (mul_nonneg theorem1UpperConst_pos.le (Real.rpow_nonneg hA2_pos.le _)) fun x hx ↦ ?_
        rw [convLowPDFReal_of_pos (lam 0) A2 q hx]
        have hint_le := integral_convLow_integrand_le A2 (hpos 0) hq_cont hq_nn hq_le
          hq_int hq_one hx
        have hlam0_ge : 1 / 2 ≤ lam 0 := le_of_lt hlam0
        have hinv_le : (Real.sqrt (2 * Real.pi * lam 0))⁻¹ ≤ (Real.sqrt Real.pi)⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
        calc (Real.sqrt (2 * Real.pi * lam 0))⁻¹ * A2 ^ (-(1 / 4 : ℝ)) *
              ∫ y in (0 : ℝ)..x,
                (Real.sqrt (x - y))⁻¹ * Real.exp (-(x - y) * Real.sqrt A2 / (2 * lam 0)) * q y
            ≤ (Real.sqrt Real.pi)⁻¹ * A2 ^ (-(1 / 4 : ℝ)) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hA2_pos.le _))
                hint_le (intervalIntegral.integral_nonneg hx.le fun y _ ↦
                  mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hq_nn y))
                (by positivity)
          _ = theorem1UpperConst * A2 ^ (-(1 / 4 : ℝ)) := by
              rw [theorem1UpperConst_def]; ring

private lemma prob_tail_Ioo_ge_half {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z' : Fin m → Ω → ℝ} (hindep : iIndepFun Z' P)
    (hlaw : ∀ j, HasLaw (Z' j) (gaussianReal 0 1) P) {alpha : Fin m → ℝ}
    (halpha_pos : ∀ j, 0 < alpha j) (halpha_A1 : weightedChiSqA1 alpha = 1) :
    (1 / 2 : ℝ≥0∞) ≤
      (P.map (weightedChiSq Z' alpha 0))
        (Set.Ioo (max (P[weightedChiSq Z' alpha 0] - 2) 0) (P[weightedChiSq Z' alpha 0] + 2)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ξ : Ω → ℝ := weightedChiSq Z' alpha 0
  set μ₀ : ℝ := P[ξ]
  let Δ : Set ℝ := Set.Ioo (max (μ₀ - 2) 0) (μ₀ + 2)
  have hξ_meas : AEMeasurable ξ P := aemeasurable_weightedChiSq hlaw alpha 0
  have hξ_lp : MemLp ξ 2 P := memLp_two_weightedChiSq hlaw alpha 0
  have hξ_pdf : HasPDF ξ P := hasPDF_weightedChiSq hm hindep hlaw halpha_pos 0
  have hξ_var : Var[ξ; P] = 2 := by
    dsimp [ξ]
    rw [variance_weightedChiSq hindep hlaw alpha 0, halpha_A1, weightedChiSqB1_zero_shift]
    ring
  have hξ_nn : ∀ ω, 0 ≤ ξ ω := weightedChiSq_nonneg fun j ↦ (halpha_pos j).le
  have hcheb : (P.map ξ) {y : ℝ | 2 ≤ |y - μ₀|} ≤ 1 / 2 := by
    have hmeas_dev : MeasurableSet {y : ℝ | 2 ≤ |y - μ₀|} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [Measure.map_apply_of_aemeasurable hξ_meas hmeas_dev]
    have hpre : ξ ⁻¹' {y : ℝ | 2 ≤ |y - μ₀|} = {ω : Ω | 2 ≤ |ξ ω - μ₀|} := rfl
    rw [hpre]
    have hle := meas_ge_le_variance_div_sq hξ_lp (c := (2 : ℝ)) (by norm_num)
    rw [hξ_var] at hle
    have hhalf : ENNReal.ofReal (2 / (2 : ℝ) ^ 2) = 1 / 2 := by
      rw [show (2 : ℝ) / (2 : ℝ) ^ 2 = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    exact hle.trans_eq hhalf
  have hIic_zero : (P.map ξ) (Set.Iic 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hξ_meas measurableSet_Iic]
    have hsub : ξ ⁻¹' Set.Iic 0 ⊆ ξ ⁻¹' {0} := fun ω hω ↦ le_antisymm hω (hξ_nn ω)
    have hzero_eq : P (ξ ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hξ_meas (measurableSet_singleton 0)]
      exact hξ_pdf.absolutelyContinuous (measure_singleton 0)
    exact measure_mono_null hsub hzero_eq
  have hcompl_sub : Δᶜ ⊆ Set.Iic 0 ∪ {y : ℝ | 2 ≤ |y - μ₀|} := by
    intro y hy
    simp only [Δ, Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hy
    rcases hy with hlow | hhigh
    · rcases le_max_iff.mp hlow with h1 | h2
      · right; change 2 ≤ |y - μ₀|; rw [abs_of_nonpos (by linarith)]; linarith
      · exact Or.inl h2
    · right; change 2 ≤ |y - μ₀|; rw [abs_of_nonneg (by linarith)]; linarith
  have hcompl_le : (P.map ξ) Δᶜ ≤ 1 / 2 := by
    calc (P.map ξ) Δᶜ ≤ (P.map ξ) (Set.Iic 0 ∪ {y : ℝ | 2 ≤ |y - μ₀|}) :=
          measure_mono hcompl_sub
      _ ≤ (P.map ξ) (Set.Iic 0) + (P.map ξ) {y : ℝ | 2 ≤ |y - μ₀|} := measure_union_le _ _
      _ ≤ 0 + 1 / 2 := add_le_add hIic_zero.le hcheb
      _ = 1 / 2 := zero_add _
  have hsum1 : (P.map ξ) Δ + (P.map ξ) Δᶜ = 1 := by
    rw [measure_add_measure_compl measurableSet_Ioo, measure_univ]
  have hadd_le : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ (P.map ξ) Δ + 1 / 2 := by
    have h1 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
    calc (1 / 2 : ℝ≥0∞) + 1 / 2 = (P.map ξ) Δ + (P.map ξ) Δᶜ := h1.trans hsum1.symm
      _ ≤ (P.map ξ) Δ + 1 / 2 := add_le_add le_rfl hcompl_le
  exact ENNReal.le_of_add_le_add_right (by norm_num) hadd_le

private lemma conv_head_tail_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam₀ A₂ : ℝ} (hl0 : 0 < lam₀) {Z₀ ξ : Ω → ℝ}
    (hZξ : IndepFun Z₀ ξ P) (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P) (hξ : AEMeasurable ξ P) :
    P.map (fun ω ↦ lam₀ * Z₀ ω ^ 2 + Real.sqrt A₂ * ξ ω) =
      volume.withDensity fun z ↦
        ∫⁻ y, ENNReal.ofReal (centralOneWeightPDFReal lam₀ (z - Real.sqrt A₂ * y))
          ∂(P.map ξ) := by
  let X₀ : Ω → ℝ := fun ω ↦ lam₀ * Z₀ ω ^ 2
  let Y₀ : Ω → ℝ := fun ω ↦ Real.sqrt A₂ * ξ ω
  have hind_XY : IndepFun X₀ Y₀ P :=
    hZξ.comp (φ := fun z ↦ lam₀ * z ^ 2) (ψ := fun y ↦ Real.sqrt A₂ * y)
      (by fun_prop) (by fun_prop)
  have hX₀_meas : AEMeasurable X₀ P := (hZ₀.aemeasurable.pow_const 2).const_mul lam₀
  have hY₀_map : P.map Y₀ = (P.map ξ).map (fun y ↦ Real.sqrt A₂ * y) := by
    have hfn : Y₀ = (fun y : ℝ ↦ Real.sqrt A₂ * y) ∘ ξ := rfl
    rw [hfn, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hξ]
  change P.map (X₀ + Y₀) = _
  rw [hind_XY.map_add_eq_map_conv_map₀ hX₀_meas (hξ.const_mul (Real.sqrt A₂)),
    hasLaw_central_one_withDensity hl0 hZ₀,
    conv_withDensity_measure_eq
      (measurable_centralOneWeightPDFReal lam₀).ennreal_ofReal.aemeasurable (P.map Y₀)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hfz : Measurable fun u : ℝ ↦ ENNReal.ofReal (centralOneWeightPDFReal lam₀ (z - u)) := by
    have hm : Measurable fun u : ℝ ↦ z - u := measurable_const.sub measurable_id
    exact ((measurable_centralOneWeightPDFReal lam₀).comp hm).ennreal_ofReal
  simpa only [hY₀_map] using
    lintegral_map (μ := P.map ξ) hfz (measurable_const_mul (Real.sqrt A₂))

private lemma conv_oneWeight_kernel_lower {lam₀ A₂ ε μ₀ z y : ℝ} (hl0 : 0 < lam₀)
    (hl1 : lam₀ < 1) (hA2 : 0 < A₂) (hsqrt_lt : Real.sqrt A₂ < lam₀) (hε : 0 < ε)
    (hy_low : μ₀ - 2 < y) (hy_high : y < μ₀ + 2)
    (hz_low : (μ₀ + 2) * Real.sqrt A₂ < z) (hz_high : z < (μ₀ + 2 + ε) * Real.sqrt A₂) :
    2 * ((2 * Real.sqrt (4 + ε) * Real.sqrt (2 * Real.pi) * Real.exp ((4 + ε) / 2))⁻¹ *
        A₂ ^ (-(1 / 4 : ℝ))) ≤
      centralOneWeightPDFReal lam₀ (z - Real.sqrt A₂ * y) := by
  have hu_pos : 0 < z - Real.sqrt A₂ * y := by nlinarith
  have hu_lt : z - Real.sqrt A₂ * y < (4 + ε) * Real.sqrt A₂ := by nlinarith
  rw [centralOneWeightPDFReal_of_pos lam₀ hu_pos]
  have hrad_le : Real.sqrt (2 * Real.pi * lam₀ * (z - Real.sqrt A₂ * y)) ≤
      Real.sqrt (4 + ε) * Real.sqrt (2 * Real.pi) * A₂ ^ (1 / 4 : ℝ) := by
    have hmul_le : 2 * Real.pi * lam₀ * (z - Real.sqrt A₂ * y) ≤
        (4 + ε) * (2 * Real.pi) * Real.sqrt A₂ := by
      calc 2 * Real.pi * lam₀ * (z - Real.sqrt A₂ * y)
          ≤ 2 * Real.pi * 1 * ((4 + ε) * Real.sqrt A₂) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hl1.le (by positivity))
              hu_lt.le hu_pos.le (by positivity)
        _ = (4 + ε) * (2 * Real.pi) * Real.sqrt A₂ := by ring
    have hsqrt_eq : Real.sqrt ((4 + ε) * (2 * Real.pi) * Real.sqrt A₂) =
        Real.sqrt (4 + ε) * Real.sqrt (2 * Real.pi) * A₂ ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hA2.le]; norm_num
    exact (Real.sqrt_le_sqrt hmul_le).trans_eq hsqrt_eq
  have hinv_ge :
      (Real.sqrt (4 + ε) * Real.sqrt (2 * Real.pi))⁻¹ * A₂ ^ (-(1 / 4 : ℝ)) ≤
        (Real.sqrt (2 * Real.pi * lam₀ * (z - Real.sqrt A₂ * y)))⁻¹ := by
    have hrad_pos : 0 < 2 * Real.pi * lam₀ * (z - Real.sqrt A₂ * y) := by positivity
    have h1 := inv_anti₀ (Real.sqrt_pos.mpr hrad_pos) hrad_le
    refine le_trans ?_ h1
    rw [Real.rpow_neg hA2.le, ← mul_inv]
  have hexp_ge :
      (Real.exp ((4 + ε) / 2))⁻¹ ≤ Real.exp (-(z - Real.sqrt A₂ * y) / (2 * lam₀)) := by
    rw [← Real.exp_neg, Real.exp_le_exp]
    have hlam_pos : 0 < 2 * lam₀ := mul_pos two_pos hl0
    have hdiv : (z - Real.sqrt A₂ * y) / (2 * lam₀) ≤ (4 + ε) / 2 := by
      rw [div_le_div_iff₀ hlam_pos zero_lt_two]; nlinarith
    rw [neg_div]; linarith
  have hprod := mul_le_mul hinv_ge hexp_ge (by positivity) (by positivity)
  refine le_trans ?_ hprod
  ring_nf; rfl

private lemma theorem1_unit_lower_large {m : ℕ} (hm : 2 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin (m + 1) → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin (m + 1) → ℝ}
    (hpos : ∀ k, 0 < lam k) (hA1 : weightedChiSqA1 lam = 1) (hlam0_sq : 1 / 2 < lam 0 ^ 2) :
    theorem1LowerConst * (weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) ≤
      densityMax (P.map (weightedChiSq Z lam 0)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set A2 : ℝ := weightedChiSqA2 lam
  have hA2_pos : 0 < A2 := weightedChiSqA2_pos (by omega) hpos
  have hsqrtA2_pos : 0 < Real.sqrt A2 := Real.sqrt_pos.mpr hA2_pos
  have hA1_split : 1 = lam 0 ^ 2 + A2 := by
    rw [← hA1, weightedChiSqA1_eq_sq_add_A2 (by omega) lam]; rfl
  have hlam0_lt_one : lam 0 < 1 := by nlinarith [hpos 0]
  have hsqrtA2_lt_lam0 : Real.sqrt A2 < lam 0 := by
    nlinarith [Real.sq_sqrt hA2_pos.le, hpos 0, hsqrtA2_pos]
  let Z' : Fin m → Ω → ℝ := fun j ω ↦ Z j.succ ω
  let alpha : Fin m → ℝ := fun j ↦ lam j.succ / Real.sqrt A2
  let ξ : Ω → ℝ := weightedChiSq Z' alpha 0
  have hZ'_law : ∀ j : Fin m, HasLaw (Z' j) (gaussianReal 0 1) P := fun j ↦ hlaw j.succ
  have hξ_meas : AEMeasurable ξ P := aemeasurable_weightedChiSq hZ'_law alpha 0
  set μ₀ : ℝ := P[ξ]
  let Δ : Set ℝ := Set.Ioo (max (μ₀ - 2) 0) (μ₀ + 2)
  have hΔ_ge : (1 / 2 : ℝ≥0∞) ≤ (P.map ξ) Δ :=
    prob_tail_Ioo_ge_half (by omega) (hindep.precomp (Fin.succ_injective m)) hZ'_law
      (fun j ↦ div_pos (hpos j.succ) hsqrtA2_pos) (weightedChiSqA1_tail_div_sqrt hA2_pos)
  have hW_conv : P.map (weightedChiSq Z lam 0) =
      volume.withDensity fun z ↦
        ∫⁻ y, ENNReal.ofReal (centralOneWeightPDFReal (lam 0) (z - Real.sqrt A2 * y))
          ∂(P.map ξ) := by
    rw [weightedChiSq_split_head_tail Z hA2_pos]
    exact conv_head_tail_withDensity (hpos 0)
      (indepFun_head_tail_weightedChiSq hindep hlaw alpha) (hlaw 0) hξ_meas
  have hW_pdf : HasPDF (weightedChiSq Z lam 0) P :=
    hasPDF_weightedChiSq (by omega) hindep hlaw hpos 0
  have hW_fin : densityEssSup (P.map (weightedChiSq Z lam 0)) ≠ ⊤ :=
    densityEssSup_weightedChiSq_ne_top (by omega) hindep hlaw hpos 0
  have h_eps_bound : ∀ ε : ℝ, 0 < ε →
      (2 * Real.sqrt (4 + ε) * Real.sqrt (2 * Real.pi) * Real.exp ((4 + ε) / 2))⁻¹ *
          A2 ^ (-(1 / 4 : ℝ)) ≤
        densityMax (P.map (weightedChiSq Z lam 0)) := by
    intro ε hε
    let Cε : ℝ :=
      (2 * Real.sqrt (4 + ε) * Real.sqrt (2 * Real.pi) * Real.exp ((4 + ε) / 2))⁻¹ *
        A2 ^ (-(1 / 4 : ℝ))
    let S : Set ℝ := Set.Ioo ((μ₀ + 2) * Real.sqrt A2) ((μ₀ + 2 + ε) * Real.sqrt A2)
    have hvol_S : volume S = ENNReal.ofReal (ε * Real.sqrt A2) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have hS_pos : 0 < volume S := hvol_S ▸ ENNReal.ofReal_pos.mpr (mul_pos hε hsqrtA2_pos)
    have hS_ne_top : volume S ≠ ⊤ := hvol_S ▸ ENNReal.ofReal_ne_top
    have hpt_lower : ∀ z ∈ S, ∀ y ∈ Δ,
        2 * Cε ≤ centralOneWeightPDFReal (lam 0) (z - Real.sqrt A2 * y) :=
      fun z hz y hy ↦ conv_oneWeight_kernel_lower (hpos 0) hlam0_lt_one hA2_pos hsqrtA2_lt_lam0
        hε ((le_max_left (μ₀ - 2) 0).trans_lt hy.1) hy.2 hz.1 hz.2
    have hinner_ge : ∀ z ∈ S, ENNReal.ofReal Cε ≤
        ∫⁻ y, ENNReal.ofReal (centralOneWeightPDFReal (lam 0) (z - Real.sqrt A2 * y))
          ∂(P.map ξ) := by
      intro z hz
      have hfm : Measurable fun y : ℝ ↦
          ENNReal.ofReal (centralOneWeightPDFReal (lam 0) (z - Real.sqrt A2 * y)) := by
        have hm1 : Measurable fun y : ℝ ↦ z - Real.sqrt A2 * y :=
          measurable_const.sub (measurable_const_mul (Real.sqrt A2))
        exact ((measurable_centralOneWeightPDFReal (lam 0)).comp hm1).ennreal_ofReal
      have hCε_nn : 0 ≤ Cε := by dsimp [Cε]; positivity
      calc ENNReal.ofReal Cε
          = ENNReal.ofReal (2 * Cε * (1 / 2)) := by ring_nf
        _ = ENNReal.ofReal (2 * Cε) * (1 / 2 : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)]
            norm_num
        _ ≤ ENNReal.ofReal (2 * Cε) * (P.map ξ) Δ := mul_le_mul_right hΔ_ge _
        _ = ∫⁻ _ in Δ, ENNReal.ofReal (2 * Cε) ∂(P.map ξ) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ y in Δ, ENNReal.ofReal (centralOneWeightPDFReal (lam 0) (z - Real.sqrt A2 * y))
              ∂(P.map ξ) :=
            setLIntegral_mono hfm fun y hy ↦ ENNReal.ofReal_le_ofReal (hpt_lower z hz y hy)
        _ ≤ ∫⁻ y, ENNReal.ofReal (centralOneWeightPDFReal (lam 0) (z - Real.sqrt A2 * y))
              ∂(P.map ξ) :=
            setLIntegral_le_lintegral _ _
    have hmeas_S : ENNReal.ofReal Cε * volume S ≤ (P.map (weightedChiSq Z lam 0)) S := by
      rw [hW_conv, withDensity_apply _ measurableSet_Ioo]
      calc ENNReal.ofReal Cε * volume S
          = ∫⁻ _ in S, ENNReal.ofReal Cε ∂volume := (setLIntegral_const S _).symm
        _ ≤ ∫⁻ z in S,
              ∫⁻ y, ENNReal.ofReal (centralOneWeightPDFReal (lam 0) (z - Real.sqrt A2 * y))
                ∂(P.map ξ) ∂volume :=
            setLIntegral_mono' measurableSet_Ioo hinner_ge
    have hmul_le : ENNReal.ofReal Cε * volume S ≤
        densityEssSup (P.map (weightedChiSq Z lam 0)) * volume S :=
      hmeas_S.trans (measure_le_densityEssSup_mul hW_pdf.absolutelyContinuous S)
    have hCε_ess : ENNReal.ofReal Cε ≤ densityEssSup (P.map (weightedChiSq Z lam 0)) := by
      have hscaled := mul_le_mul_left hmul_le (volume S)⁻¹
      rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hS_pos.ne' hS_ne_top, mul_one, mul_one]
        at hscaled
    rwa [← ofReal_densityMax hW_fin, ENNReal.ofReal_le_ofReal_iff (densityMax_nonneg _)]
      at hCε_ess
  have htend :
      Tendsto
        (fun ε : ℝ ↦
          (2 * Real.sqrt (4 + ε) * Real.sqrt (2 * Real.pi) * Real.exp ((4 + ε) / 2))⁻¹ *
            A2 ^ (-(1 / 4 : ℝ)))
        (𝓝[>] 0) (𝓝 (theorem1LowerConst * A2 ^ (-(1 / 4 : ℝ)))) := by
    have hlim :
        (2 * Real.sqrt (4 + 0) * Real.sqrt (2 * Real.pi) * Real.exp ((4 + 0) / 2))⁻¹ *
            A2 ^ (-(1 / 4 : ℝ)) =
          theorem1LowerConst * A2 ^ (-(1 / 4 : ℝ)) := by
      rw [theorem1LowerConst_def, add_zero, show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
        show (4 : ℝ) / 2 = 2 by norm_num]; ring_nf
    rw [← hlim]
    have hcont : ContinuousAt
        (fun ε : ℝ ↦
          (2 * Real.sqrt (4 + ε) * Real.sqrt (2 * Real.pi) * Real.exp ((4 + ε) / 2))⁻¹ *
            A2 ^ (-(1 / 4 : ℝ))) 0 := by
      refine ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) ?_) continuousAt_const
      rw [add_zero, show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]; positivity
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall h_eps_bound)

private lemma theorem1_unit_lower {n : ℕ} (hn : 3 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hpos : ∀ k, 0 < lam k) (hA1 : weightedChiSqA1 lam = 1) :
    theorem1LowerConst * (weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) ≤
      densityMax (P.map (weightedChiSq Z lam 0)) := by
  by_cases hlam0 : lam ⟨0, by omega⟩ ^ 2 ≤ 1 / 2
  · have hA1_split : 1 = lam ⟨0, by omega⟩ ^ 2 + weightedChiSqA2 lam := by
      rw [← hA1, weightedChiSqA1_eq_sq_add_A2 (by omega) lam]
    have hA2_ge : 1 / 2 ≤ weightedChiSqA2 lam := by linarith
    have hA2_rpow : (weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) ≤ 2 := by
      have h16 : (1 / 16 : ℝ) ≤ weightedChiSqA2 lam := by linarith
      have h14 : (1 / 2 : ℝ) ≤ (weightedChiSqA2 lam) ^ (1 / 4 : ℝ) := by
        have hpow : (1 / 2 : ℝ) = (1 / 16 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [hpow]
        exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
      rw [Real.rpow_neg (by linarith)]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h14
      simpa using hinv
    have hlow := weightedChiSq_lower (by omega : 1 ≤ n) hindep hlaw hpos 0
      (densityEssSup_weightedChiSq_ne_top (by omega) hindep hlaw hpos 0)
    rw [hA1, weightedChiSqB1_zero_shift, add_zero, Real.sqrt_one, mul_one] at hlow
    have hconst : theorem1LowerConst * (weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) ≤
        (4 * Real.sqrt 3)⁻¹ := by
      have h1 : theorem1LowerConst * (weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) ≤
          theorem1LowerConst * 2 :=
        mul_le_mul_of_nonneg_left hA2_rpow theorem1LowerConst_pos.le
      exact h1.trans theorem1LowerConst_mul_two_le
    exact hconst.trans hlow
  · push Not at hlam0
    cases n with
    | zero => omega
    | succ m => exact theorem1_unit_lower_large (by omega) hindep hlaw hpos hA1 hlam0

/-! ### Main density-maximum theorems -/

/-- Dimension-free two-sided bounds on the essential density maximum `densityMax` of a centered
weighted chi-square sum `weightedChiSq Z lam 0` (`2 ≤ n`), with antitone strictly positive weights.
-/
theorem theorem1_central_weightedChiSq {n : ℕ} (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hmono : Antitone lam) (hpos : ∀ k, 0 < lam k) :
    theorem1LowerConst * (weightedChiSqA1 lam * weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) ≤
        densityMax (P.map (weightedChiSq Z lam 0)) ∧
      densityMax (P.map (weightedChiSq Z lam 0)) ≤
        theorem1UpperConst * (weightedChiSqA1 lam * weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hW : weightedChiSq Z lam 0 = fun ω ↦ lam 0 * Z 0 ω ^ 2 + lam 1 * Z 1 ω ^ 2 := by
      ext ω
      simp [weightedChiSq_apply, Fin.sum_univ_two]
    have hA1 : weightedChiSqA1 lam = lam 0 ^ 2 + lam 1 ^ 2 := by
      rw [weightedChiSqA1_def, Fin.sum_univ_two]
    have hA2 : weightedChiSqA2 lam = lam 1 ^ 2 := by
      rw [weightedChiSqA2_def, Fin.sum_univ_two]
      simp
    have h12 : IndepFun (Z 0) (Z 1) P := hindep.indepFun (by decide : (0 : Fin 2) ≠ 1)
    have hmax := densityMax_central_two h12 (hlaw 0) (hlaw 1) (hpos 0) (hpos 1)
    have hbds := central_two_bounds (hpos 1) (hmono (Fin.zero_le 1))
    rw [hW, hmax, hA1, hA2]
    have hrpow_nn : 0 ≤ ((lam 0 ^ 2 + lam 1 ^ 2) * lam 1 ^ 2) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_nonneg (by positivity) _
    constructor
    · exact le_trans
        (mul_le_mul_of_nonneg_right theorem1LowerConst_lt_half.le hrpow_nn)
        (by simpa [one_div] using hbds.1)
    · exact le_trans hbds.2
        (mul_le_mul_of_nonneg_right two_rpow_neg_three_fourths_le_theorem1UpperConst hrpow_nn)
  · have hA1_pos : 0 < weightedChiSqA1 lam :=
      weightedChiSqA1_pos (by omega) fun k ↦ (hpos k).ne'
    set s : ℝ := Real.sqrt (weightedChiSqA1 lam)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hA1_pos
    let lam' : Fin n → ℝ := fun k ↦ s⁻¹ * lam k
    have hmono' : Antitone lam' := fun i j hij ↦
      mul_le_mul_of_nonneg_left (hmono hij) (inv_nonneg.mpr hs_pos.le)
    have hpos' : ∀ k, 0 < lam' k := fun k ↦ mul_pos (inv_pos.mpr hs_pos) (hpos k)
    have hA1' : weightedChiSqA1 lam' = 1 := weightedChiSqA1_inv_sqrt_mul hA1_pos
    have hA2_scale : weightedChiSqA2 lam = s ^ 2 * weightedChiSqA2 lam' := by
      have heq : lam = fun k ↦ s * lam' k := by
        ext k; simp [lam', mul_inv_cancel_left₀ hs_pos.ne']
      conv_lhs => rw [heq, weightedChiSqA2_scale]
    have hpow_scale :
        (weightedChiSqA1 lam * weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) =
          s⁻¹ * (weightedChiSqA2 lam') ^ (-(1 / 4 : ℝ)) := by
      have hs2 : weightedChiSqA1 lam = s ^ 2 := (Real.sq_sqrt hA1_pos.le).symm
      rw [hs2, hA2_scale, show s ^ 2 * (s ^ 2 * weightedChiSqA2 lam') =
          s ^ 4 * weightedChiSqA2 lam' by ring,
        Real.mul_rpow (by positivity) (weightedChiSqA2_nonneg lam')]
      rw [show (s ^ 4) ^ (-(1 / 4 : ℝ)) = s⁻¹ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
          show ((4 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]]
    have hmax_scale := densityMax_weightedChiSq_homog hlaw lam 0 hs_pos
    have hlow' := theorem1_unit_lower hn3 hindep hlaw hpos' hA1'
    have hupp' := theorem1_unit_upper hn3 hindep hlaw hmono' hpos' hA1'
    rw [hmax_scale, hpow_scale]
    constructor
    · calc theorem1LowerConst * (s⁻¹ * (weightedChiSqA2 lam') ^ (-(1 / 4 : ℝ)))
          = s⁻¹ * (theorem1LowerConst * (weightedChiSqA2 lam') ^ (-(1 / 4 : ℝ))) := by ring
        _ ≤ s⁻¹ * densityMax (P.map (weightedChiSq Z lam' 0)) :=
            mul_le_mul_of_nonneg_left hlow' (inv_nonneg.mpr hs_pos.le)
    · calc s⁻¹ * densityMax (P.map (weightedChiSq Z lam' 0))
          ≤ s⁻¹ * (theorem1UpperConst * (weightedChiSqA2 lam') ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hupp' (inv_nonneg.mpr hs_pos.le)
        _ = theorem1UpperConst * (s⁻¹ * (weightedChiSqA2 lam') ^ (-(1 / 4 : ℝ))) := by ring

/-- Extended-nonnegative two-sided bounds on `densityEssSup (P.map (weightedChiSq Z lam 0))` for
every `1 ≤ n` in `ℝ≥0∞`, including divergence `⊤` at `n = 1` where `weightedChiSqA2 lam = 0`. -/
theorem theorem1_central_weightedChiSq_essSup {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hmono : Antitone lam) (hpos : ∀ k, 0 < lam k) :
    ENNReal.ofReal theorem1LowerConst *
        (ENNReal.ofReal (weightedChiSqA1 lam * weightedChiSqA2 lam)) ^ (-(1 / 4 : ℝ)) ≤
      densityEssSup (P.map (weightedChiSq Z lam 0)) ∧
      densityEssSup (P.map (weightedChiSq Z lam 0)) ≤
        ENNReal.ofReal theorem1UpperConst *
          (ENNReal.ofReal (weightedChiSqA1 lam * weightedChiSqA2 lam)) ^ (-(1 / 4 : ℝ)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hW : weightedChiSq Z lam 0 = fun ω ↦ lam 0 * Z 0 ω ^ 2 := by
      ext ω
      simp [weightedChiSq_apply]
    rw [hW, densityEssSup_central_one_eq_top (hpos 0) (hlaw 0), weightedChiSqA2_one, mul_zero,
      ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)]
    have hc0 : ENNReal.ofReal theorem1LowerConst ≠ 0 :=
      (ENNReal.ofReal_pos.mpr theorem1LowerConst_pos).ne'
    have hc1 : ENNReal.ofReal theorem1UpperConst ≠ 0 :=
      (ENNReal.ofReal_pos.mpr theorem1UpperConst_pos).ne'
    rw [ENNReal.mul_top hc0, ENNReal.mul_top hc1]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨hlow, hupp⟩ := theorem1_central_weightedChiSq hn2 hindep hlaw hmono hpos
    have hfin : densityEssSup (P.map (weightedChiSq Z lam 0)) ≠ ⊤ :=
      densityEssSup_weightedChiSq_ne_top hn2 hindep hlaw hpos 0
    have hA1_pos : 0 < weightedChiSqA1 lam :=
      weightedChiSqA1_pos hn fun k ↦ (hpos k).ne'
    have hA2_pos : 0 < weightedChiSqA2 lam := weightedChiSqA2_pos hn2 hpos
    have hprod_pos : 0 < weightedChiSqA1 lam * weightedChiSqA2 lam := mul_pos hA1_pos hA2_pos
    have hrpow :
        (ENNReal.ofReal (weightedChiSqA1 lam * weightedChiSqA2 lam)) ^ (-(1 / 4 : ℝ)) =
          ENNReal.ofReal ((weightedChiSqA1 lam * weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ))) :=
      ENNReal.ofReal_rpow_of_pos hprod_pos
    rw [← ofReal_densityMax hfin, hrpow, ← ENNReal.ofReal_mul theorem1LowerConst_pos.le,
      ← ENNReal.ofReal_mul theorem1UpperConst_pos.le]
    exact ⟨ENNReal.ofReal_le_ofReal hlow, ENNReal.ofReal_le_ofReal hupp⟩

/-- Unconditional extended-nonnegative lower bound on
`densityEssSup (P.map (weightedChiSq Z lam a))` for every `1 ≤ n`, strictly positive weights `lam`,
and arbitrary shifts `a`. -/
theorem theorem2_weightedChiSq_lower_essSup {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hpos : ∀ k, 0 < lam k) (a : Fin n → ℝ) :
    ENNReal.ofReal ((4 * Real.sqrt 3 *
        Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a))⁻¹) ≤
      densityEssSup (P.map (weightedChiSq Z lam a)) :=
  weightedChiSq_lower_essSup hn hindep hlaw hpos a

/-- Real-valued essential density-maximum lower bound
`(4 * √3 * √(A₁ + B₁))⁻¹ ≤ densityMax (P.map (weightedChiSq Z lam a))` for `2 ≤ n`, strictly
positive weights `lam`, and arbitrary shifts `a` without dominance restrictions on `lam 0`. -/
theorem theorem2_weightedChiSq_lower {n : ℕ} (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hpos : ∀ k, 0 < lam k) (a : Fin n → ℝ) :
    (4 * Real.sqrt 3 * Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a))⁻¹ ≤
      densityMax (P.map (weightedChiSq Z lam a)) :=
  weightedChiSq_lower (by omega) hindep hlaw hpos a
    (densityEssSup_weightedChiSq_ne_top hn hindep hlaw hpos a)

/-- Two-sided density-maximum bounds for non-centered weighted chi-square sums `Wₐ` when the
largest weight satisfies `lam ⟨0, hn⟩ ^ 2 ≤ weightedChiSqA1 lam / 3`. -/
theorem theorem2_weightedChiSq_twoSided {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hmono : Antitone lam) (hpos : ∀ k, 0 < lam k)
    (hdom : lam ⟨0, hn⟩ ^ 2 ≤ weightedChiSqA1 lam / 3) (a : Fin n → ℝ) :
    (4 * Real.sqrt 3 * Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a))⁻¹ ≤
        densityMax (P.map (weightedChiSq Z lam a)) ∧
      densityMax (P.map (weightedChiSq Z lam a)) ≤
        2 / Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn3 : 3 ≤ n := three_le_of_antitone_sq_le_sumSq_div_three hn hmono hpos hdom
  refine ⟨theorem2_weightedChiSq_lower (by omega) hindep hlaw hpos a, ?_⟩
  have hA1_pos : 0 < weightedChiSqA1 lam := weightedChiSqA1_pos hn fun k ↦ (hpos k).ne'
  set s : ℝ := Real.sqrt (weightedChiSqA1 lam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hA1_pos
  let lam' : Fin n → ℝ := fun k ↦ s⁻¹ * lam k
  have hmono' : Antitone lam' := fun i j hij ↦
    mul_le_mul_of_nonneg_left (hmono hij) (inv_nonneg.mpr hs_pos.le)
  have hpos' : ∀ k, 0 < lam' k := fun k ↦ mul_pos (inv_pos.mpr hs_pos) (hpos k)
  have hA1' : weightedChiSqA1 lam' = 1 := weightedChiSqA1_inv_sqrt_mul hA1_pos
  have hdom' : lam' ⟨0, hn⟩ ^ 2 ≤ 1 / 3 := by
    dsimp [lam']
    rw [mul_pow, inv_pow, Real.sq_sqrt hA1_pos.le]
    calc (weightedChiSqA1 lam)⁻¹ * lam ⟨0, hn⟩ ^ 2
        ≤ (weightedChiSqA1 lam)⁻¹ * (weightedChiSqA1 lam / 3) :=
          mul_le_mul_of_nonneg_left hdom (inv_nonneg.mpr hA1_pos.le)
      _ = 1 / 3 := by have := hA1_pos.ne'; field_simp
  have hupp' := (theorem2_unit_upper hn hindep hlaw hmono' hpos' hA1' hdom' a).2
  have hmax_scale := densityMax_weightedChiSq_homog hlaw lam a hs_pos
  have hB1_scale : weightedChiSqB1 lam' a = (s⁻¹) ^ 2 * weightedChiSqB1 lam a :=
    weightedChiSqB1_scale lam a s⁻¹
  have hsqrt_scale :
      s * Real.sqrt (1 + weightedChiSqB1 lam' a) =
        Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a) := by
    rw [← Real.sqrt_sq hs_pos.le, ← Real.sqrt_mul (sq_nonneg s)]
    congr 1
    rw [hB1_scale, Real.sq_sqrt hA1_pos.le]
    have hne : weightedChiSqA1 lam ≠ 0 := hA1_pos.ne'
    rw [inv_pow, Real.sq_sqrt hA1_pos.le]
    field_simp
  calc densityMax (P.map (weightedChiSq Z lam a))
      = s⁻¹ * densityMax (P.map (weightedChiSq Z lam' a)) := hmax_scale
    _ ≤ s⁻¹ * (2 / Real.sqrt (1 + weightedChiSqB1 lam' a)) :=
        mul_le_mul_of_nonneg_left hupp' (inv_nonneg.mpr hs_pos.le)
    _ = 2 / (s * Real.sqrt (1 + weightedChiSqB1 lam' a)) := by
        have hs_ne : s ≠ 0 := hs_pos.ne'
        field_simp
    _ = 2 / Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a) := by rw [hsqrt_scale]

/-! ### Concrete non-degenerate intended-domain witnesses -/

/-- Concrete five-variable standard-normal witness inhabiting all hypotheses and the two-sided
density-maximum conclusion of `ProbabilityTheory.theorem1_central_weightedChiSq`. -/
theorem theorem1_witness_five :
    let P : Measure (Fin 5 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let Z : Fin 5 → (Fin 5 → ℝ) → ℝ := fun k ω ↦ ω k
    let lam : Fin 5 → ℝ := ![1, 1 / 4, 1 / 4, 1 / 4, 1 / 4]
    iIndepFun Z P ∧
      (∀ k, HasLaw (Z k) (gaussianReal 0 1) P) ∧
      Antitone lam ∧
      (∀ k, 0 < lam k) ∧
      theorem1LowerConst * (weightedChiSqA1 lam * weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) ≤
        densityMax (P.map (weightedChiSq Z lam 0)) ∧
      densityMax (P.map (weightedChiSq Z lam 0)) ≤
        theorem1UpperConst * (weightedChiSqA1 lam * weightedChiSqA2 lam) ^ (-(1 / 4 : ℝ)) := by
  intro P Z lam
  have hindep : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 5 ↦ gaussianReal 0 1) k).map_eq⟩
  have hmono : Antitone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam] <;> norm_num
  have hpos : ∀ k, 0 < lam k := by
    intro k
    fin_cases k <;> norm_num [lam]
  exact ⟨hindep, hlaw, hmono, hpos,
    theorem1_central_weightedChiSq (by norm_num) hindep hlaw hmono hpos⟩

/-- Concrete three-variable shifted standard-normal witness inhabiting all hypotheses and the
two-sided density-maximum conclusion of `ProbabilityTheory.theorem2_weightedChiSq_twoSided`. -/
theorem theorem2_witness_three :
    let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let Z : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k ω ↦ ω k
    let lam : Fin 3 → ℝ := ![1, 1, 1]
    let a : Fin 3 → ℝ := ![1, 2, 0]
    iIndepFun Z P ∧
      (∀ k, HasLaw (Z k) (gaussianReal 0 1) P) ∧
      Antitone lam ∧
      (∀ k, 0 < lam k) ∧
      lam ⟨0, by norm_num⟩ ^ 2 ≤ weightedChiSqA1 lam / 3 ∧
      (4 * Real.sqrt 3 * Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a))⁻¹ ≤
        densityMax (P.map (weightedChiSq Z lam a)) ∧
      densityMax (P.map (weightedChiSq Z lam a)) ≤
        2 / Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a) := by
  intro P Z lam a
  have hindep : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 3 ↦ gaussianReal 0 1) k).map_eq⟩
  have hmono : Antitone lam := by
    intro i j _
    fin_cases i <;> fin_cases j <;> norm_num [lam]
  have hpos : ∀ k, 0 < lam k := by
    intro k
    fin_cases k <;> norm_num [lam]
  have hdom : lam ⟨0, by norm_num⟩ ^ 2 ≤ weightedChiSqA1 lam / 3 := by
    rw [weightedChiSqA1_def, Fin.sum_univ_three]
    norm_num [lam]
  exact ⟨hindep, hlaw, hmono, hpos, hdom,
    theorem2_weightedChiSq_twoSided (by norm_num) hindep hlaw hmono hpos hdom a⟩

end Papers.«arxiv_2012_10747»
