module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Mosunov, "On the Area of the
   Fundamental Region of a Binary Form Associated with Algebraic Trigonometric Quantities",
   arXiv:2012.13274, https://arxiv.org/abs/2012.13274, DOI: https://doi.org/10.1112/mtk.12087.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDiscriminant
public import PaperLib.NumberTheory.BinaryForm.FundamentalRegion

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Algebra.Polynomial.Homogenize

/-!
# Fundamental Region Area of Chebyshev Binary Forms of the First Kind

This module formalizes the homogenized Chebyshev binary forms $T_n(X_0, X_1)$ of the first kind,
establishes whole-line integrability and two-sided bounds on
$\int_{\mathbb{R}} |T_n(x)|^{-\alpha}\,dx$, proves the folded trigonometric $[0, 1]$ bound, and
derives two-sided bounds and $\lim_{n \to \infty} A_{T_n} = 8/3$ for their fundamental region area.

## Main declarations

- `Papers.arxiv_2012_13274.chebyshevTForm`, `Papers.arxiv_2012_13274.chebyshevTForm_def`,
  `Papers.arxiv_2012_13274.isHomogeneous_chebyshevTForm`,
  `Papers.arxiv_2012_13274.chebyshevTForm_eq_map_int`,
  `Papers.arxiv_2012_13274.chebyshevTForm_eq_prod`,
  `Papers.arxiv_2012_13274.eval_chebyshevTForm_one`,
  `Papers.arxiv_2012_13274.binaryFormClassicDiscr_chebyshevTForm`,
  `Papers.arxiv_2012_13274.binaryFormClassicDiscr_chebyshevTForm_ne_zero`.
- `Papers.arxiv_2012_13274.integrable_abs_eval_T_rpow_neg`,
  `Papers.arxiv_2012_13274.chebyshev1_integral_bounds`.
- `Papers.arxiv_2012_13274.integral_Icc_zero_one_abs_eval_T_rpow_le`,
  `Papers.arxiv_2012_13274.fundamentalRegionArea_chebyshevTForm_lt_folded`.
- `Papers.arxiv_2012_13274.fundamentalRegionArea_chebyshevTForm_bounds`,
  `Papers.arxiv_2012_13274.tendsto_fundamentalRegionArea_chebyshevTForm`,
  `Papers.arxiv_2012_13274.binaryFormClassicDiscr_chebyshevTForm_three`,
  `Papers.arxiv_2012_13274.fundamentalRegionArea_chebyshevTForm_three_bounds`.

## Source correspondence

Corresponds to `mosunov-chebyshev-area.tex`:
- Homogenization $T_n(x, y)$ over $\mathbb{Z}$ (`lines 113–136`), product formula (`line 116`), and
  discriminant $D_{T_n}$ (, `line 1070`):
  `chebyshevTForm`, `chebyshevTForm_eq_map_int`, `chebyshevTForm_eq_prod`,
  `binaryFormClassicDiscr_chebyshevTForm`.
- Theorem 1.3 (, , `lines 180–188`, `718–726`):
  `fundamentalRegionArea_chebyshevTForm_bounds`, `tendsto_fundamentalRegionArea_chebyshevTForm`.
- Section 6 (, Lemma 6.1 , ,
  `lines 704–825`): `integrable_abs_eval_T_rpow_neg`, `chebyshev1_integral_bounds`.
- Folded $[0, 1]$ bound for Section 8:
  `integral_Icc_zero_one_abs_eval_T_rpow_le`, `fundamentalRegionArea_chebyshevTForm_lt_folded`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13274

open Filter MeasureTheory Polynomial Polynomial.Chebyshev Set Topology

/-! ### Section 1: Homogenized Chebyshev Binary Form of the First Kind -/

/-- The degree-$n$ complex binary form $T_n(X_0, X_1)$ obtained by homogenizing $T_n(X)$. -/
noncomputable def chebyshevTForm (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  (Polynomial.Chebyshev.T ℂ n).homogenize n

lemma chebyshevTForm_def (n : ℕ) :
    chebyshevTForm n = (Polynomial.Chebyshev.T ℂ n).homogenize n := by
  simp only [chebyshevTForm]

/-- `chebyshevTForm n` is homogeneous of degree `n`. -/
@[simp]
theorem isHomogeneous_chebyshevTForm (n : ℕ) : (chebyshevTForm n).IsHomogeneous n :=
  Polynomial.isHomogeneous_homogenize _

/-- `chebyshevTForm n` arises by base change from `(T ℤ n).homogenize n`. -/
theorem chebyshevTForm_eq_map_int (n : ℕ) :
    chebyshevTForm n =
      MvPolynomial.map (Int.castRingHom ℂ) ((Polynomial.Chebyshev.T ℤ n).homogenize n) := by
  rw [chebyshevTForm_def, ← Polynomial.homogenize_map, Polynomial.Chebyshev.map_T]

/-- **Chebyshev first-kind binary-form product formula** (`arXiv:2012.13274`, §1): for
`1 ≤ n`, $T_n(X_0, X_1) = 2^{n - 1} \prod_{k = 0}^{n - 1} (X_0 - \cos(\frac{(2k + 1)\pi}{2n}) X_1)$.
-/
theorem chebyshevTForm_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    chebyshevTForm n =
      MvPolynomial.C ((2 : ℂ) ^ (n - 1)) *
        ∏ k ∈ Finset.range n,
          (MvPolynomial.X 0 -
            MvPolynomial.C ((Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * n)) : ℝ) : ℂ) *
              MvPolynomial.X 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  have hnsub : n - 1 = m := by omega
  set r : ℕ → ℝ := fun k ↦ Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * n))
  have hroots : (T ℝ n).roots = (Finset.range n).val.map r := by
    rw [roots_T_real]
    exact (roots_T_real_nodup n).dedup
  have hsplits : (T ℝ n).Splits :=
    Polynomial.splits_iff_card_roots.mpr (by
      rw [hroots, Multiset.card_map, Finset.card_val, Finset.card_range, natDegree_T ℝ (n : ℤ),
        Int.natAbs_natCast])
  have hT_eq : T ℝ n =
      C ((2 : ℝ) ^ m) * (((Finset.range n).val.map r).map (X - C ·)).prod := by
    have h1 := hsplits.eq_prod_roots
    rw [hroots, leadingCoeff_T ℝ (n : ℤ), Int.natAbs_natCast, hnsub] at h1
    exact h1
  have hhom_real : (T ℝ n).homogenize n =
      MvPolynomial.C ((2 : ℝ) ^ m) *
        ∏ k ∈ Finset.range n, (MvPolynomial.X 0 - MvPolynomial.C (r k) * MvPolynomial.X 1) := by
    have hcard : Multiset.card ((Finset.range n).val.map r) = n := by simp
    have hprod := Polynomial.homogenize_multiset_prod_X_sub_C ((Finset.range n).val.map r)
    rw [hcard] at hprod
    rw [hT_eq, Polynomial.homogenize_C_mul, hprod, Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  have hmap : chebyshevTForm n = MvPolynomial.map Complex.ofRealHom ((T ℝ n).homogenize n) := by
    rw [chebyshevTForm_def, ← Polynomial.homogenize_map, Polynomial.Chebyshev.map_T]
  rw [hmap, hhom_real, hnsub, map_mul, MvPolynomial.map_C, map_pow, map_ofNat, map_prod]
  refine congr_arg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
  simp [r]

/-- Dehomogenizing `chebyshevTForm n` at `(x, 1)` evaluates to `T_n(x)`. -/
@[simp, grind =]
theorem eval_chebyshevTForm_one (n : ℕ) (x : ℂ) :
    (chebyshevTForm n).eval ![x, 1] = (Polynomial.Chebyshev.T ℂ n).eval x := by
  rw [chebyshevTForm_def, Polynomial.eval_homogenize (by simp) ![x, 1] (by simp)]; simp

private lemma norm_eval_chebyshevTForm_real_one (n : ℕ) (x : ℝ) :
    ‖(chebyshevTForm n).eval ![(x : ℂ), 1]‖ = |(T ℝ n).eval x| := by
  rw [eval_chebyshevTForm_one, ← complex_ofReal_eval_T, Complex.norm_real, Real.norm_eq_abs]

/-- Exact classical discriminant of `chebyshevTForm n` for `1 ≤ n`:
`binaryFormClassicDiscr n (chebyshevTForm n) = 2 ^ ((n - 1) ^ 2) * n ^ n`. -/
theorem binaryFormClassicDiscr_chebyshevTForm {n : ℕ} (hn : 1 ≤ n) :
    binaryFormClassicDiscr n (chebyshevTForm n) = (2 : ℂ) ^ ((n - 1) ^ 2) * (n : ℂ) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [binaryFormClassicDiscr_def]; norm_num
  · have hmap : chebyshevTForm n = MvPolynomial.map Complex.ofRealHom ((T ℝ n).homogenize n) := by
      rw [chebyshevTForm_def, ← Polynomial.homogenize_map, Polynomial.Chebyshev.map_T]
    rw [hmap, ← binaryFormClassicDiscr_map Complex.ofRealHom n ((T ℝ n).homogenize n),
      binaryFormClassicDiscr_homogenize hn2 (by simp), discr_T_real hn]
    simp

/-- For `1 ≤ n`, the classical discriminant of `chebyshevTForm n` is nonzero. -/
theorem binaryFormClassicDiscr_chebyshevTForm_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    binaryFormClassicDiscr n (chebyshevTForm n) ≠ 0 := by
  rw [binaryFormClassicDiscr_chebyshevTForm hn]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))

/-! ### Section 2: Positivity Helper and Hyperbolic Tail Bounds on $(1, \infty)$ -/

private lemma setIntegral_pos_of_ae_nonneg_of_continuousOn_open {s U : Set ℝ} {d : ℝ → ℝ}
    (hd_int : IntegrableOn d s) (hd_nn : 0 ≤ᵐ[volume.restrict s] d)
    (hU_sub : U ⊆ s) (hU_open : IsOpen U) (hd_cont : ContinuousOn d U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hd₀ : 0 < d t₀) : 0 < ∫ t in s, d t :=
  (setIntegral_pos_iff_support_of_nonneg_ae hd_nn hd_int).mpr <|
    lt_of_lt_of_le
      ((hd_cont.isOpen_inter_preimage hU_open isOpen_Ioi).measure_pos volume ⟨t₀, ht₀, hd₀⟩)
      (measure_mono fun _ ⟨h1, h2⟩ ↦ ⟨h2.ne', hU_sub h1⟩)

private lemma image_cosh_Ioi : Real.cosh '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ Real.one_lt_cosh.mpr ht.ne',
    fun hx ↦ ⟨Real.arcosh x, Real.arcosh_pos hx, Real.cosh_arcosh hx.le⟩⟩

private lemma two_mul_sinh_mul_exp_neg (β t : ℝ) :
    2 * (Real.sinh t * Real.exp (-β * t)) =
      Real.exp (-(β - 1) * t) - Real.exp (-(β + 1) * t) := by
  rw [Real.sinh_eq]
  have h1 : Real.exp t * Real.exp (-β * t) = Real.exp (-(β - 1) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-t) * Real.exp (-β * t) = Real.exp (-(β + 1) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination h1 - h2

private lemma integrableOn_and_integral_two_mul_sinh_mul_exp_neg {β : ℝ} (hβ : 1 < β) :
    IntegrableOn (fun t : ℝ ↦ 2 * (Real.sinh t * Real.exp (-β * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), 2 * (Real.sinh t * Real.exp (-β * t)) = 2 / (β ^ 2 - 1) := by
  have h1 := integrableOn_exp_mul_Ioi (by linarith : -(β - 1) < 0) 0
  have h2 := integrableOn_exp_mul_Ioi (by linarith : -(β + 1) < 0) 0
  refine ⟨(h1.sub h2).congr_fun (fun t _ ↦ (two_mul_sinh_mul_exp_neg β t).symm) measurableSet_Ioi,
    ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ two_mul_sinh_mul_exp_neg β t),
    integral_sub h1 h2, integral_exp_mul_Ioi (by linarith) 0,
    integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  have hm1 : -(β - 1) ≠ 0 := by linarith
  have hp1 : -(β + 1) ≠ 0 := by linarith
  have hsq : β ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hm1, hp1, hsq]; ring

private lemma cosh_rpow_pointwise_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {t : ℝ} (ht : 0 < t) :
    Real.exp (-((n : ℝ) * α) * t) < |(T ℝ n).eval (Real.cosh t)| ^ (-α) ∧
      |(T ℝ n).eval (Real.cosh t)| ^ (-α) < (2 : ℝ) ^ α * Real.exp (-((n : ℝ) * α) * t) := by
  obtain ⟨hlo, hhi⟩ := T_real_cosh_bounds hn ht
  have hexp_pos : 0 < Real.exp ((n : ℝ) * t) := Real.exp_pos _
  have hT_pos : 0 < (T ℝ n).eval (Real.cosh t) := lt_trans (half_pos hexp_pos) hlo
  have hexp_rpow : Real.exp ((n : ℝ) * t) ^ (-α) = Real.exp (-((n : ℝ) * α) * t) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [abs_of_pos hT_pos]
  refine ⟨hexp_rpow ▸ Real.rpow_lt_rpow_of_neg hT_pos hhi (neg_lt_zero.mpr hα), ?_⟩
  calc ((T ℝ n).eval (Real.cosh t)) ^ (-α)
      < (Real.exp ((n : ℝ) * t) / 2) ^ (-α) :=
        Real.rpow_lt_rpow_of_neg (half_pos hexp_pos) hlo (neg_lt_zero.mpr hα)
    _ = Real.exp ((n : ℝ) * t) ^ (-α) / (2 : ℝ) ^ (-α) :=
        Real.div_rpow hexp_pos.le zero_le_two (-α)
    _ = (2 : ℝ) ^ α * Real.exp (-((n : ℝ) * α) * t) := by
        rw [hexp_rpow, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]

private lemma integrableOn_and_integral_Ioi_one_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα_pos : 0 < α) (hnα : 1 < (n : ℝ) * α) :
    IntegrableOn (fun x : ℝ ↦ |(T ℝ n).eval x| ^ (-α)) (Ioi 1) ∧
      2 / ((n : ℝ) ^ 2 * α ^ 2 - 1) <
        2 * ∫ x in Ioi (1 : ℝ), |(T ℝ n).eval x| ^ (-α) ∧
      2 * ∫ x in Ioi (1 : ℝ), |(T ℝ n).eval x| ^ (-α) <
        (2 : ℝ) ^ (1 + α) / ((n : ℝ) ^ 2 * α ^ 2 - 1) := by
  obtain ⟨hint_base, hval_base⟩ := integrableOn_and_integral_two_mul_sinh_mul_exp_neg hnα
  rw [mul_pow] at hval_base
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ |Real.sinh t| • |(T ℝ n).eval (Real.cosh t)| ^ (-α))
      (volume.restrict (Ioi 0)) := by
    rw [show (fun t : ℝ ↦ |Real.sinh t| • |(T ℝ n).eval (Real.cosh t)| ^ (-α)) =
      fun t : ℝ ↦ |Real.sinh t| • |Real.cosh ((n : ℝ) * t)| ^ (-α) by ext t; simp [T_real_cosh]]
    exact (Real.continuous_sinh.abs.measurable.smul
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).abs.measurable.pow_const
        (-α))).aestronglyMeasurable
  have hint_smul : IntegrableOn
      (fun t : ℝ ↦ |Real.sinh t| • |(T ℝ n).eval (Real.cosh t)| ^ (-α)) (Ioi 0) := by
    refine (hint_base.const_mul ((2 : ℝ) ^ α / 2)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hsinh := Real.sinh_pos_iff.mpr ht
    rw [smul_eq_mul, abs_of_pos hsinh,
      Real.norm_of_nonneg (mul_nonneg hsinh.le (Real.rpow_nonneg (abs_nonneg _) _))]
    nlinarith [(cosh_rpow_pointwise_bounds hn hα_pos ht).2]
  have hint_x : IntegrableOn (fun x : ℝ ↦ |(T ℝ n).eval x| ^ (-α)) (Ioi 1) := by
    rw [← image_cosh_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (Real.hasDerivAt_cosh t).hasDerivWithinAt)
      (Real.cosh_injOn.mono Ioi_subset_Ici_self)]
    exact hint_smul
  have hint_t : IntegrableOn
      (fun t : ℝ ↦ 2 * (Real.sinh t * |(T ℝ n).eval (Real.cosh t)| ^ (-α))) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_smul.const_mul 2)
      (fun t ht ↦ by rw [smul_eq_mul, abs_of_pos (Real.sinh_pos_iff.mpr ht)]) measurableSet_Ioi
  have hsubst : 2 * ∫ x in Ioi (1 : ℝ), |(T ℝ n).eval x| ^ (-α) =
      ∫ t in Ioi (0 : ℝ), 2 * (Real.sinh t * |(T ℝ n).eval (Real.cosh t)| ^ (-α)) := by
    rw [← image_cosh_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (Real.hasDerivAt_cosh t).hasDerivWithinAt)
      (Real.cosh_injOn.mono Ioi_subset_Ici_self), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [smul_eq_mul, abs_of_pos (Real.sinh_pos_iff.mpr ht)]
  have hcont_t : ContinuousOn
      (fun t : ℝ ↦ 2 * (Real.sinh t * |(T ℝ n).eval (Real.cosh t)| ^ (-α))) (Ioi 0) := by
    refine continuousOn_const.mul (Real.continuous_sinh.continuousOn.mul ?_)
    have heq : (fun t : ℝ ↦ |(T ℝ n).eval (Real.cosh t)|) =
        fun t : ℝ ↦ |Real.cosh ((n : ℝ) * t)| := by ext t; simp [T_real_cosh]
    exact ContinuousOn.rpow_const (by rw [heq]; fun_prop) fun t ht ↦ Or.inl <|
      abs_ne_zero.mpr (lt_trans (half_pos (Real.exp_pos _)) (T_real_cosh_bounds hn ht).1).ne'
  have hcont_base : ContinuousOn
      (fun t : ℝ ↦ 2 * (Real.sinh t * Real.exp (-((n : ℝ) * α) * t))) (Ioi 0) := by fun_prop
  refine ⟨hint_x, ?_, ?_⟩ <;> rw [hsubst]
  · rw [← hval_base, ← sub_pos, ← integral_sub hint_t hint_base]
    refine setIntegral_pos_of_ae_nonneg_of_continuousOn_open (hint_t.sub hint_base) ?_
      Subset.rfl isOpen_Ioi (hcont_t.sub hcont_base) (t₀ := 1) one_pos ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [Pi.zero_apply]
      nlinarith [Real.sinh_pos_iff.mpr ht, (cosh_rpow_pointwise_bounds hn hα_pos ht).1]
    · nlinarith [Real.sinh_pos_iff.mpr one_pos, (cosh_rpow_pointwise_bounds hn hα_pos one_pos).1]
  · have hval_hi : ∫ t in Ioi (0 : ℝ),
        (2 : ℝ) ^ α * (2 * (Real.sinh t * Real.exp (-((n : ℝ) * α) * t))) =
        (2 : ℝ) ^ (1 + α) / ((n : ℝ) ^ 2 * α ^ 2 - 1) := by
      rw [integral_const_mul, hval_base, Real.rpow_add two_pos, Real.rpow_one]; ring
    rw [← hval_hi, ← sub_pos, ← integral_sub (hint_base.const_mul ((2 : ℝ) ^ α)) hint_t]
    refine setIntegral_pos_of_ae_nonneg_of_continuousOn_open
      ((hint_base.const_mul ((2 : ℝ) ^ α)).sub hint_t) ?_ Subset.rfl isOpen_Ioi
      ((continuousOn_const.mul hcont_base).sub hcont_t) (t₀ := 1) one_pos ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [Pi.zero_apply]
      nlinarith [Real.sinh_pos_iff.mpr ht, (cosh_rpow_pointwise_bounds hn hα_pos ht).2]
    · nlinarith [Real.sinh_pos_iff.mpr one_pos, (cosh_rpow_pointwise_bounds hn hα_pos one_pos).2]

/-! ### Section 3: Folded Trigonometric Identity and $[0, 1]$ Bounds -/

private noncomputable def foldedAngle (k : ℕ) (s : ℝ) : ℝ :=
  if Even k then (k : ℝ) * (Real.pi / 2) + s else ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) - s

private lemma abs_cos_foldedAngle (k : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    |Real.cos (foldedAngle k s)| = Real.cos s := by
  have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  by_cases hk : Even k
  · obtain ⟨m, rfl⟩ := hk
    rw [show foldedAngle (m + m) s = s + (m : ℝ) * Real.pi by simp [foldedAngle]; ring,
      Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hcos_nn]
  · have hk1 : Even (k + 1) := by
      rw [← Nat.not_odd_iff_even, Nat.odd_add_one, not_not]; exact Nat.not_even_iff_odd.mp hk
    obtain ⟨m, hm⟩ := hk1
    have hm' : ((k + 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm.trans (two_mul m).symm
    rw [show foldedAngle k s = (-s) + (m : ℝ) * Real.pi by
        simp only [foldedAngle, hk, ↓reduceIte]; rw [hm']; ring,
      Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Real.cos_neg, abs_of_nonneg hcos_nn]

private lemma foldedAngle_mem_Ioo {n k : ℕ} (hk : k < n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    foldedAngle k s ∈ Ioo (0 : ℝ) ((n : ℝ) * (Real.pi / 2)) := by
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  simp only [foldedAngle]; split_ifs with hev
  · refine ⟨by linarith [hs.1, show 0 ≤ (k : ℝ) * (Real.pi / 2) by positivity], ?_⟩
    push_cast at hk1; nlinarith [hs.2, Real.pi_pos]
  · have hk_pos : (1 : ℝ) ≤ k := by
      exact_mod_cast (show 1 ≤ k by
        rcases eq_or_ne k 0 with rfl | _
        · exact absurd Even.zero hev
        · omega)
    exact ⟨by push_cast; nlinarith [hs.2, Real.pi_pos], by nlinarith [hs.1, Real.pi_pos]⟩

private lemma sum_two_mul_sin_foldedAngle_partial (m : ℕ) (s B : ℝ) :
    ∑ k ∈ Finset.range (m + 1),
        2 * Real.sin (Real.pi * B / 2) * Real.sin (foldedAngle k s * B) =
      2 * Real.cos ((Real.pi / 2 - s) * B) -
        Real.cos ((foldedAngle m s + Real.pi / 2) * B) -
        Real.cos ((foldedAngle (m + 1) s - Real.pi / 2) * B) := by
  have hprod : ∀ x y : ℝ, 2 * Real.sin x * Real.sin y = Real.cos (y - x) - Real.cos (y + x) :=
    fun x y ↦ by rw [Real.cos_sub, Real.cos_add]; ring
  induction m with
  | zero =>
    rw [Finset.sum_range_one, hprod, show foldedAngle 0 s = s by simp [foldedAngle],
      show foldedAngle 1 s = Real.pi - s by simp [foldedAngle]; ring,
      show Real.cos (s * B - Real.pi * B / 2) = Real.cos ((Real.pi / 2 - s) * B) by
        rw [← Real.cos_neg]; congr 1; ring,
      show Real.cos ((Real.pi - s - Real.pi / 2) * B) = Real.cos ((Real.pi / 2 - s) * B) by
        congr 1; ring,
      show Real.cos (s * B + Real.pi * B / 2) = Real.cos ((s + Real.pi / 2) * B) by
        congr 1; ring]
    ring
  | succ m ih =>
    have hadd2 : foldedAngle (m + 2) s = foldedAngle m s + Real.pi := by
      simp only [foldedAngle, show Even (m + 2) ↔ Even m by simp [Nat.even_add]]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_range_succ, ih, hprod,
      show (foldedAngle (m + 2) s - Real.pi / 2) * B = (foldedAngle m s + Real.pi / 2) * B by
        rw [hadd2]; congr 1; ring,
      show foldedAngle (m + 1) s * B - Real.pi * B / 2 =
        (foldedAngle (m + 1) s - Real.pi / 2) * B by ring,
      show foldedAngle (m + 1) s * B + Real.pi * B / 2 =
        (foldedAngle (m + 1) s + Real.pi / 2) * B by ring]
    ring

private lemma two_mul_sin_mul_sum_foldedAngle {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    2 * Real.sin (Real.pi / (2 * n)) *
        (∑ k ∈ Finset.range n, Real.sin (foldedAngle k s / n)) =
      2 * Real.cos ((Real.pi / 2 - s) / n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Finset.mul_sum, show Real.pi / (2 * ((m + 1 : ℕ) : ℝ)) =
      Real.pi * (1 / ((m + 1 : ℕ) : ℝ)) / 2 by ring,
    Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_one_div (foldedAngle k s)],
    sum_two_mul_sin_foldedAngle_partial]
  have hnum : (foldedAngle m s + Real.pi / 2) + (foldedAngle (m + 1) s - Real.pi / 2) =
      ((m + 1 : ℕ) : ℝ) * Real.pi := by
    simp only [foldedAngle, Nat.even_add_one]
    by_cases hm : Even m <;> [simp [hm]; simp [hm]] <;> ring
  set u := (foldedAngle m s + Real.pi / 2) * (1 / ((m + 1 : ℕ) : ℝ))
  have hv : (foldedAngle (m + 1) s - Real.pi / 2) * (1 / ((m + 1 : ℕ) : ℝ)) = Real.pi - u := by
    have hsum : u + (foldedAngle (m + 1) s - Real.pi / 2) * (1 / ((m + 1 : ℕ) : ℝ)) = Real.pi := by
      dsimp only [u]
      calc _ = ((foldedAngle m s + Real.pi / 2) + (foldedAngle (m + 1) s - Real.pi / 2)) /
              ((m + 1 : ℕ) : ℝ) := by ring
        _ = Real.pi := by rw [hnum, mul_div_cancel_left₀ Real.pi hn0]
    linarith
  rw [hv, Real.cos_pi_sub, ← div_eq_mul_one_div]; ring

private lemma intervalIntegrable_cos_rpow_neg {α : ℝ} (hα : α < 1) :
    IntervalIntegrable (fun s : ℝ ↦ Real.cos s ^ (-α)) volume 0 (Real.pi / 2) := by
  simpa [show 2 * ((1 : ℝ) / 2) - 1 = 0 by norm_num, show 2 * ((1 - α) / 2) - 1 = -α by ring]
    using Real.intervalIntegrable_sin_rpow_mul_cos_rpow (x := 1 / 2) (y := (1 - α) / 2)
      (by norm_num) (by linarith)

private lemma subinterval_folded_integral {n k : ℕ} {α : ℝ} (hα : α < 1) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.sin (θ / n) * |Real.cos θ| ^ (-α))
      volume ((k : ℝ) * (Real.pi / 2)) (((k + 1 : ℕ) : ℝ) * (Real.pi / 2)) ∧
      (∫ θ in ((k : ℝ) * (Real.pi / 2))..(((k + 1 : ℕ) : ℝ) * (Real.pi / 2)),
          Real.sin (θ / n) * |Real.cos θ| ^ (-α)) =
        ∫ s in (0 : ℝ)..(Real.pi / 2),
          Real.cos s ^ (-α) * Real.sin (foldedAngle k s / n) := by
  set H : ℝ → ℝ := fun θ ↦ Real.sin (θ / n) * |Real.cos θ| ^ (-α)
  have hbase : IntervalIntegrable
      (fun s : ℝ ↦ Real.cos s ^ (-α) * Real.sin (foldedAngle k s / n)) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_cos_rpow_neg hα).mul_continuousOn <| by
      unfold foldedAngle; split_ifs <;> fun_prop
  have huIcc : uIcc (0 : ℝ) (Real.pi / 2) = Icc 0 (Real.pi / 2) := uIcc_of_le (by positivity)
  by_cases hk : Even k
  · set c : ℝ := (k : ℝ) * (Real.pi / 2)
    have heq : EqOn (fun s : ℝ ↦ H (s + c))
        (fun s : ℝ ↦ Real.cos s ^ (-α) * Real.sin (foldedAngle k s / n))
        (uIcc 0 (Real.pi / 2)) := fun s hs ↦ by
      rw [huIcc] at hs
      have hf : foldedAngle k s = s + c := by simp [foldedAngle, hk, c, add_comm]
      dsimp only [H]; rw [← hf, abs_cos_foldedAngle k hs, mul_comm]
    have h1 := (IntervalIntegrable.comp_add_right_iff (f := H) (a := 0) (b := Real.pi / 2)
      (c := c)).mp (hbase.congr (heq.symm.mono uIoc_subset_uIcc))
    refine ⟨by simpa [c, add_mul, one_mul, add_comm] using h1, ?_⟩
    have hval := intervalIntegral.integral_comp_add_right H c (a := 0) (b := Real.pi / 2)
    rw [zero_add, show Real.pi / 2 + c = ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) by
      dsimp [c]; push_cast; ring] at hval
    exact hval ▸ intervalIntegral.integral_congr heq
  · set d : ℝ := ((k + 1 : ℕ) : ℝ) * (Real.pi / 2)
    have heq : EqOn (fun s : ℝ ↦ H (d - s))
        (fun s : ℝ ↦ Real.cos s ^ (-α) * Real.sin (foldedAngle k s / n))
        (uIcc 0 (Real.pi / 2)) := fun s hs ↦ by
      rw [huIcc] at hs
      have hf : foldedAngle k s = d - s := by simp [foldedAngle, hk, d]
      dsimp only [H]; rw [← hf, abs_cos_foldedAngle k hs, mul_comm]
    have h1 := (hbase.congr (heq.symm.mono uIoc_subset_uIcc)).comp_sub_left d
    have hdp : d - Real.pi / 2 = (k : ℝ) * (Real.pi / 2) := by dsimp [d]; push_cast; ring
    rw [sub_zero, hdp] at h1
    refine ⟨by simpa [sub_sub_cancel] using h1.symm, ?_⟩
    have hval := intervalIntegral.integral_comp_sub_left H d (a := 0) (b := Real.pi / 2)
    rw [sub_zero, hdp] at hval
    exact hval ▸ intervalIntegral.integral_congr heq

private lemma intervalIntegrable_and_folded_eq_Icc_zero_one {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α < 1) :
    IntervalIntegrable (fun x : ℝ ↦ |(T ℝ n).eval x| ^ (-α)) volume 0 1 ∧
      2 * (∫ x in (0 : ℝ)..1, |(T ℝ n).eval x| ^ (-α)) =
        (2 / (n : ℝ)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
          Real.cos s ^ (-α) * ∑ k ∈ Finset.range n, Real.sin (foldedAngle k s / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set H : ℝ → ℝ := fun θ ↦ Real.sin (θ / n) * |Real.cos θ| ^ (-α)
  have hH_int : IntervalIntegrable H volume 0 ((n : ℝ) * (Real.pi / 2)) := by
    simpa using IntervalIntegrable.trans_iterate (a := fun k : ℕ ↦ (k : ℝ) * (Real.pi / 2))
      (n := n) fun k _ ↦ (subinterval_folded_integral (n := n) (k := k) hα).1
  have hH_sum : ∫ θ in (0 : ℝ)..((n : ℝ) * (Real.pi / 2)), H θ =
      ∫ s in (0 : ℝ)..(Real.pi / 2),
        Real.cos s ^ (-α) * ∑ k ∈ Finset.range n, Real.sin (foldedAngle k s / n) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := H) (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) * (Real.pi / 2)) (n := n)
      fun k _ ↦ (subinterval_folded_integral (n := n) (k := k) hα).1
    simp only [Nat.cast_zero, zero_mul] at hadj
    rw [← hadj, Finset.sum_congr rfl fun k _ ↦ (subinterval_folded_integral hα).2,
      ← intervalIntegral.integral_finsetSum]
    · exact intervalIntegral.integral_congr fun s _ ↦ (Finset.mul_sum _ _ _).symm
    · intro k _
      exact (intervalIntegrable_cos_rpow_neg hα).mul_continuousOn <| by
        unfold foldedAngle; split_ifs <;> fun_prop
  have hderiv : ∀ θ : ℝ, HasDerivWithinAt (fun t : ℝ ↦ Real.cos (t / n))
      (-Real.sin (θ / n) * (1 / (n : ℝ))) (Ioo 0 ((n : ℝ) * (Real.pi / 2))) θ := fun θ ↦
    (((hasDerivAt_id θ).div_const (n : ℝ)).cos).hasDerivWithinAt.congr_deriv (by dsimp)
  have hinj : InjOn (fun θ : ℝ ↦ Real.cos (θ / n)) (Ioo 0 ((n : ℝ) * (Real.pi / 2))) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have hmem : ∀ {θ : ℝ}, θ ∈ Ioo 0 ((n : ℝ) * (Real.pi / 2)) → θ / n ∈ Icc 0 Real.pi :=
      fun hθ ↦ ⟨div_nonneg hθ.1.le hn_pos.le,
        (div_le_iff₀ hn_pos).mpr (by nlinarith [hθ.2, Real.pi_pos])⟩
    exact (div_left_inj₀ hn_pos.ne').mp (Real.injOn_cos (hmem h₁) (hmem h₂) heq)
  have himg : (fun θ : ℝ ↦ Real.cos (θ / n)) '' Ioo 0 ((n : ℝ) * (Real.pi / 2)) = Ioo 0 1 := by
    ext x; simp only [mem_image, mem_Ioo]
    refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ ⟨(n : ℝ) * Real.arccos x,
      ⟨mul_pos hn_pos (Real.arccos_pos.mpr hx1),
        mul_lt_mul_of_pos_left (Real.arccos_lt_pi_div_two.mpr hx0) hn_pos⟩,
      by rw [mul_div_cancel_left₀ _ hn_pos.ne', Real.cos_arccos (by linarith) hx1.le]⟩⟩
    rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hdp : 0 < θ / n := div_pos h0 hn_pos
    have hdl : θ / n < Real.pi / 2 := (div_lt_iff₀ hn_pos).mpr (by linarith)
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdl⟩, ?_⟩
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hdp.le, by linarith [Real.pi_pos]⟩ hdp
  have hpt : ∀ θ ∈ Ioo (0 : ℝ) ((n : ℝ) * (Real.pi / 2)),
      |-Real.sin (θ / n) * (1 / (n : ℝ))| • |(T ℝ n).eval (Real.cos (θ / n))| ^ (-α) =
        (1 / (n : ℝ)) * H θ := fun θ hθ ↦ by
    have hsin_pos : 0 < Real.sin (θ / n) := Real.sin_pos_of_pos_of_lt_pi
      (div_pos hθ.1 hn_pos) ((div_lt_iff₀ hn_pos).mpr (by nlinarith [hθ.2, Real.pi_pos]))
    rw [smul_eq_mul, neg_mul, abs_neg, abs_of_pos (mul_pos hsin_pos (by positivity)),
      T_real_cos, Int.cast_natCast, mul_div_cancel₀ _ hn_pos.ne']
    dsimp only [H]; ring
  have hx_ioo : IntegrableOn (fun x : ℝ ↦ |(T ℝ n).eval x| ^ (-α)) (Ioo 0 1) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ hderiv θ) hinj]
    exact IntegrableOn.congr_fun
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hH_int).const_mul
        (1 / (n : ℝ))) (fun θ hθ ↦ (hpt θ hθ).symm) measurableSet_Ioo
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hx_ioo, ?_⟩
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ hderiv θ) hinj (fun x : ℝ ↦ |(T ℝ n).eval x| ^ (-α))
  rw [himg, setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
    setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ) * (Real.pi / 2)),
    hH_sum] at hjac
  rw [hjac]; ring

private lemma continuous_sum_sin_foldedAngle (n m : ℕ) :
    Continuous (fun s : ℝ ↦ ∑ k ∈ Finset.range m, Real.sin (foldedAngle k s / n)) := by
  have hterm : ∀ k : ℕ, Continuous (fun s : ℝ ↦ Real.sin (foldedAngle k s / n)) := fun k ↦ by
    refine Real.continuous_sin.comp (Continuous.div_const ?_ _)
    unfold foldedAngle; split_ifs <;> fun_prop
  induction m with
  | zero => simp [continuous_const]
  | succ m ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hterm m)

private lemma integral_Icc_zero_one_abs_eval_T_rpow_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα_pos : 0 < α) (hα_hi : α < 1) :
    2 < 2 * (∫ x in (0 : ℝ)..1, |(T ℝ n).eval x| ^ (-α)) ∧
      2 * (∫ x in (0 : ℝ)..1, |(T ℝ n).eval x| ^ (-α)) ≤
        2 + ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set G : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range n, Real.sin (foldedAngle k s / n)
  have hG_cont : Continuous G := continuous_sum_sin_foldedAngle n n
  have hcos_int := intervalIntegrable_cos_rpow_neg hα_hi
  have h1_int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (Real.pi / 2) :=
    intervalIntegrable_const
  have hdiff_int := (hcos_int.sub h1_int).mul_continuousOn hG_cont.continuousOn
  have hG_mean : (2 / (n : ℝ)) * ∫ s in (0 : ℝ)..(Real.pi / 2), G s = 2 := by
    have h0 := (intervalIntegrable_and_folded_eq_Icc_zero_one hn (α := 0) zero_lt_one).2
    simp only [neg_zero, Real.rpow_zero, one_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one] at h0
    exact h0.symm
  have hC2_sub : 2 * (∫ x in (0 : ℝ)..1, |(T ℝ n).eval x| ^ (-α)) - 2 =
      (2 / (n : ℝ)) * ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.cos s ^ (-α) - 1) * G s := by
    calc 2 * (∫ x in (0 : ℝ)..1, |(T ℝ n).eval x| ^ (-α)) - 2
        = (2 / (n : ℝ)) * (∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s ^ (-α) * G s) -
            (2 / (n : ℝ)) * (∫ s in (0 : ℝ)..(Real.pi / 2), G s) :=
          congr_arg₂ HSub.hSub (intervalIntegrable_and_folded_eq_Icc_zero_one hn hα_hi).2
            hG_mean.symm
      _ = (2 / (n : ℝ)) * ((∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s ^ (-α) * G s) -
            ∫ s in (0 : ℝ)..(Real.pi / 2), G s) := by ring
      _ = (2 / (n : ℝ)) * ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.cos s ^ (-α) - 1) * G s := by
            rw [← intervalIntegral.integral_sub (hcos_int.mul_continuousOn hG_cont.continuousOn)
              (hG_cont.intervalIntegrable _ _)]
            congr 2; ext s; ring
  have hG_le : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < G s ∧ G s ≤ n := fun s hs ↦
    ⟨Finset.sum_pos (fun k hk ↦ by
        have hf := foldedAngle_mem_Ioo (Finset.mem_range.mp hk) hs
        exact Real.sin_pos_of_pos_of_lt_pi (div_pos hf.1 hn_pos)
          ((div_lt_iff₀ hn_pos).mpr (by nlinarith [hf.2, Real.pi_pos])))
        (Finset.nonempty_range_iff.mpr (by omega)),
      (Finset.sum_le_sum fun k _ ↦ Real.sin_le_one _).trans (by simp)⟩
  have hcos_gt_one : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos s ^ (-α) - 1 := fun s hs ↦ by
    have hc_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hc_lt : Real.cos s < 1 := Real.cos_zero ▸ Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hs.1.le, by linarith [hs.2, Real.pi_pos]⟩ hs.1
    have hrpow := Real.rpow_lt_rpow_of_neg hc_pos hc_lt (neg_lt_zero.mpr hα_pos)
    rw [Real.one_rpow] at hrpow; linarith
  constructor
  · suffices 0 < 2 * (∫ x in (0 : ℝ)..1, |(T ℝ n).eval x| ^ (-α)) - 2 by linarith
    rw [hC2_sub]; refine mul_pos (by positivity) ?_
    rw [intervalIntegral.integral_of_le (by positivity), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hd_cont : ContinuousOn (fun s : ℝ ↦ (Real.cos s ^ (-α) - 1) * G s)
        (Ioo 0 (Real.pi / 2)) :=
      (ContinuousOn.sub (ContinuousOn.rpow_const Real.continuous_cos.continuousOn
        fun (s : ℝ) (hs : s ∈ Ioo 0 (Real.pi / 2)) ↦
          Or.inl (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).ne')
        continuousOn_const).mul hG_cont.continuousOn
    have hpi4 : Real.pi / 4 ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    refine setIntegral_pos_of_ae_nonneg_of_continuousOn_open
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hdiff_int) ?_
      Subset.rfl isOpen_Ioo hd_cont hpi4 (mul_pos (hcos_gt_one _ hpi4) (hG_le _ hpi4).1)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (hcos_gt_one s hs).le (hG_le s hs).1.le
  · have hle_int : (∫ s in (0 : ℝ)..(Real.pi / 2), (Real.cos s ^ (-α) - 1) * G s) ≤
        ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.cos s ^ (-α) - 1) * (n : ℝ) := by
      rw [intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_of_le (by positivity),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hdiff_int)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
          ((hcos_int.sub h1_int).mul_const (n : ℝ)))
        measurableSet_Ioo fun s hs ↦ mul_le_mul_of_nonneg_left (hG_le s hs).2 (hcos_gt_one s hs).le
    have hrhs_eval : (2 / (n : ℝ)) *
        (∫ s in (0 : ℝ)..(Real.pi / 2), (Real.cos s ^ (-α) - 1) * (n : ℝ)) =
        ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi := by
      rw [intervalIntegral.integral_mul_const,
        show (2 / (n : ℝ)) * ((∫ s in (0 : ℝ)..(Real.pi / 2), (Real.cos s ^ (-α) - 1)) * n) =
          2 * ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.cos s ^ (-α) - 1) by field_simp [hn_pos.ne'],
        intervalIntegral.integral_sub hcos_int h1_int, mul_sub,
        Real.two_mul_integral_cos_rpow hα_hi]
      simp [intervalIntegral.integral_const]; ring
    linarith [mul_le_mul_of_nonneg_left hle_int (by positivity : 0 ≤ 2 / (n : ℝ))]

/-- Folded trigonometric upper bound on $[0, 1]$: for all `1 ≤ n` and `α < 1`,
`2 * ∫ x in 0..1, |T_n(x)| ^ (-α) ≤ B((1 - α) / 2, 1 / 2) / (n * sin(π / (2 * n)))`. -/
theorem integral_Icc_zero_one_abs_eval_T_rpow_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α < 1) :
    2 * (∫ x in (0 : ℝ)..1, |(Polynomial.Chebyshev.T ℝ n).eval x| ^ (-α)) ≤
      ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) /
        ((n : ℝ) * Real.sin (Real.pi / (2 * n))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * n)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]))
  set G : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range n, Real.sin (foldedAngle k s / n)
  have hG_le_inv : ∀ s : ℝ, G s ≤ (Real.sin (Real.pi / (2 * n)))⁻¹ := fun s ↦ by
    have h2 : 2 * Real.sin (Real.pi / (2 * n)) * G s ≤ 2 := by
      dsimp only [G]; rw [two_mul_sin_mul_sum_foldedAngle hn s]
      nlinarith [Real.cos_le_one ((Real.pi / 2 - s) / n)]
    rw [← one_div, le_div_iff₀ hsin_pos]; linarith
  have hcos_int := intervalIntegrable_cos_rpow_neg hα
  rw [(intervalIntegrable_and_folded_eq_Icc_zero_one hn hα).2]
  have hmono : (∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s ^ (-α) * G s) ≤
      ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s ^ (-α) * (Real.sin (Real.pi / (2 * n)))⁻¹ :=
    intervalIntegral.integral_mono_on (by positivity)
      (hcos_int.mul_continuousOn (continuous_sum_sin_foldedAngle n n).continuousOn)
      (hcos_int.mul_const _) fun s hs ↦
        mul_le_mul_of_nonneg_left (hG_le_inv s)
          (Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩) _)
  calc (2 / (n : ℝ)) * (∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s ^ (-α) * G s)
      ≤ (2 / (n : ℝ)) * (∫ s in (0 : ℝ)..(Real.pi / 2),
          Real.cos s ^ (-α) * (Real.sin (Real.pi / (2 * n)))⁻¹) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (2 * ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cos s ^ (-α)) /
          ((n : ℝ) * Real.sin (Real.pi / (2 * n))) := by
        rw [intervalIntegral.integral_mul_const]; field_simp [hn_pos.ne', hsin_pos.ne']
    _ = ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) /
          ((n : ℝ) * Real.sin (Real.pi / (2 * n))) := by rw [Real.two_mul_integral_cos_rpow hα]

/-! ### Section 4: Whole-Line Integrability and Two-Sided Power-Integral Bounds -/

private lemma abs_eval_T_abs_eq (n : ℕ) (x : ℝ) :
    abs ((T ℝ n).eval |x|) = |(T ℝ n).eval x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, T_eval_neg, Int.cast_negOnePow_natCast, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]

private lemma alpha_pos_and_one_lt_mul {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα_lo : (2 : ℝ) / n ≤ α) :
    0 < α ∧ 1 < (n : ℝ) * α := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact ⟨lt_of_lt_of_le (by positivity) hα_lo, by linarith [(div_le_iff₀ hn_pos).mp hα_lo]⟩

/-- For `3 ≤ n` and `2 / n ≤ α < 1`, the function `x ↦ |T_n(x)| ^ (-α)` is Lebesgue integrable on
the whole real line `ℝ`. -/
theorem integrable_abs_eval_T_rpow_neg {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα_lo : (2 : ℝ) / n ≤ α) (hα_hi : α < 1) :
    MeasureTheory.Integrable (fun x : ℝ ↦ |(Polynomial.Chebyshev.T ℝ n).eval x| ^ (-α)) := by
  obtain ⟨hα_pos, hnα⟩ := alpha_pos_and_one_lt_mul hn hα_lo
  set g : ℝ → ℝ := fun x ↦ |(T ℝ n).eval x| ^ (-α)
  have hg_ioi0 : IntegrableOn g (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_and_folded_eq_Icc_zero_one (by omega) hα_hi).1).union
      (integrableOn_and_integral_Ioi_one_bounds (by omega) hα_pos hnα).1
  have hg_abs_ioi0 : IntegrableOn (fun x : ℝ ↦ g |x|) (Ioi 0) :=
    hg_ioi0.congr_fun (fun x hx ↦ by dsimp [g]; rw [abs_of_pos hx]) measurableSet_Ioi
  have hg_abs_iic0 : IntegrableOn (fun x : ℝ ↦ g |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hg_abs_ioi0
  have hg_abs_univ : Integrable (fun x : ℝ ↦ g |x|) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hg_abs_iic0.union hg_abs_ioi0
  exact hg_abs_univ.congr (Eventually.of_forall fun x ↦ by dsimp [g]; rw [abs_eval_T_abs_eq])

private lemma integral_univ_abs_eval_T_rpow_split {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα_lo : (2 : ℝ) / n ≤ α) (hα_hi : α < 1) :
    (∫ x : ℝ, |(T ℝ n).eval x| ^ (-α)) =
      2 * (∫ x in Ioi (1 : ℝ), |(T ℝ n).eval x| ^ (-α)) +
        2 * (∫ x in (0 : ℝ)..1, |(T ℝ n).eval x| ^ (-α)) := by
  obtain ⟨hα_pos, hnα⟩ := alpha_pos_and_one_lt_mul hn hα_lo
  set g : ℝ → ℝ := fun x ↦ |(T ℝ n).eval x| ^ (-α)
  have heven : (∫ x : ℝ, g x) = 2 * ∫ x in Ioi (0 : ℝ), g x := by
    rw [← integral_comp_abs (f := g)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg (· ^ (-α)) (abs_eval_T_abs_eq n x).symm)
  rw [heven, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_and_folded_eq_Icc_zero_one (by omega) hα_hi).1)
      (integrableOn_and_integral_Ioi_one_bounds (by omega) hα_pos hnα).1,
    ← intervalIntegral.integral_of_le zero_le_one]
  ring

/-- Two-sided strict inequality for the whole-line power integral of the Chebyshev polynomial of
the first kind: for `3 ≤ n` and `2 / n ≤ α < 1`,
`2 + 2 / (n ^ 2 * α ^ 2 - 1) < ∫ x : ℝ, |T_n(x)| ^ (-α) <
2 + 2 ^ (1 + α) / (n ^ 2 * α ^ 2 - 1) + B((1 - α) / 2, 1 / 2) - π`. -/
theorem chebyshev1_integral_bounds {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα_lo : (2 : ℝ) / n ≤ α) (hα_hi : α < 1) :
    2 + 2 / ((n : ℝ) ^ 2 * α ^ 2 - 1) <
        ∫ x : ℝ, |(Polynomial.Chebyshev.T ℝ n).eval x| ^ (-α) ∧
      ∫ x : ℝ, |(Polynomial.Chebyshev.T ℝ n).eval x| ^ (-α) <
        2 + (2 : ℝ) ^ (1 + α) / ((n : ℝ) ^ 2 * α ^ 2 - 1) +
          ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi := by
  obtain ⟨hα_pos, hnα⟩ := alpha_pos_and_one_lt_mul hn hα_lo
  obtain ⟨_, hC1_lo, hC1_hi⟩ :=
    integrableOn_and_integral_Ioi_one_bounds (n := n) (by omega) hα_pos hnα
  obtain ⟨hC2_lo, hC2_hi⟩ :=
    integral_Icc_zero_one_abs_eval_T_rpow_bounds (n := n) (by omega) hα_pos hα_hi
  rw [integral_univ_abs_eval_T_rpow_split hn hα_lo hα_hi]
  constructor <;> linarith

/-! ### Section 5: Fundamental Region Area Bounds, Sharpened Folded Bound, and Limit -/

private lemma fundamentalRegionArea_chebyshevTForm_eq_integral {n : ℕ} (hn : 3 ≤ n) :
    fundamentalRegionArea (chebyshevTForm n) =
      ∫ x : ℝ, |(T ℝ n).eval x| ^ (-((2 : ℝ) / n)) := by
  rw [fundamentalRegionArea_eq_integral hn (isHomogeneous_chebyshevTForm n)
    (binaryFormClassicDiscr_chebyshevTForm_ne_zero (by omega))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [norm_eval_chebyshevTForm_real_one, neg_div]

private lemma two_rpow_one_add_two_div_nat (n : ℕ) :
    (2 : ℝ) ^ (1 + (2 : ℝ) / n) = 2 * (4 : ℝ) ^ ((1 : ℝ) / n) := by
  rw [Real.rpow_add two_pos, Real.rpow_one]; congr 1
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two]
  congr 1; push_cast; ring

private lemma two_div_nat_lt_one_and_sq_sub_one {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℝ) / n < 1 ∧ (n : ℝ) ^ 2 * ((2 : ℝ) / n) ^ 2 - 1 = 3 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨(div_lt_one hn_pos).mpr (by linarith), by field_simp [hn_pos.ne']; norm_num⟩

/-- Sharpened upper bound on `fundamentalRegionArea (chebyshevTForm n)` for `3 ≤ n` obtained by
combining the hyperbolic tail bound on `(1, ∞)` with the folded trigonometric bound on `[0, 1]`. -/
theorem fundamentalRegionArea_chebyshevTForm_lt_folded {n : ℕ} (hn : 3 ≤ n) :
    fundamentalRegionArea (chebyshevTForm n) <
      2 / 3 * (4 : ℝ) ^ ((1 : ℝ) / n) +
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) /
          ((n : ℝ) * Real.sin (Real.pi / (2 * n))) := by
  obtain ⟨hα_hi, hdenom⟩ := two_div_nat_lt_one_and_sq_sub_one hn
  obtain ⟨hα_pos, hnα⟩ := alpha_pos_and_one_lt_mul hn (le_refl ((2 : ℝ) / n))
  rw [fundamentalRegionArea_chebyshevTForm_eq_integral hn,
    integral_univ_abs_eval_T_rpow_split hn le_rfl hα_hi]
  have hC1 := (integrableOn_and_integral_Ioi_one_bounds (n := n) (by omega) hα_pos hnα).2.2
  rw [hdenom, two_rpow_one_add_two_div_nat] at hC1
  have hC2 := integral_Icc_zero_one_abs_eval_T_rpow_le (n := n) (by omega) hα_hi
  rw [show (1 - (2 : ℝ) / n) / 2 = 1 / 2 - (1 : ℝ) / n by ring] at hC2
  linarith

/-- Two-sided area bounds for the fundamental region of the homogenized Chebyshev polynomial of the
first kind: for all `3 ≤ n`,
`8 / 3 < A_{T_n} < 8 / 3 + 2 / 3 * (4 ^ (1 / n) - 1) + B(1 / 2 - 1 / n, 1 / 2) - π`. -/
theorem fundamentalRegionArea_chebyshevTForm_bounds {n : ℕ} (hn : 3 ≤ n) :
    8 / 3 < fundamentalRegionArea (chebyshevTForm n) ∧
      fundamentalRegionArea (chebyshevTForm n) <
        8 / 3 + 2 / 3 * ((4 : ℝ) ^ ((1 : ℝ) / n) - 1) +
          ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) - Real.pi := by
  obtain ⟨hα_hi, hdenom⟩ := two_div_nat_lt_one_and_sq_sub_one hn
  obtain ⟨hlo, hhi⟩ := chebyshev1_integral_bounds hn le_rfl hα_hi
  rw [hdenom] at hlo
  rw [hdenom, two_rpow_one_add_two_div_nat,
    show (1 - (2 : ℝ) / n) / 2 = 1 / 2 - (1 : ℝ) / n by ring] at hhi
  rw [fundamentalRegionArea_chebyshevTForm_eq_integral hn]
  constructor <;> linarith

/-- The area `A_{T_n}` of the fundamental region of the homogenized Chebyshev polynomial of the
first kind converges to `8 / 3` as `n → ∞`. -/
theorem tendsto_fundamentalRegionArea_chebyshevTForm :
    Filter.Tendsto (fun n : ℕ ↦ fundamentalRegionArea (chebyshevTForm n))
      Filter.atTop (nhds (8 / 3)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ ((1 : ℝ) / n)) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (by norm_num : (4 : ℝ) ≠ 0)).tendsto.comp hinv
  have hbeta_cont : ContinuousAt (fun x : ℝ ↦ ProbabilityTheory.beta x (1 / 2)) (1 / 2) := by
    have hG_half : ContinuousAt Real.Gamma (1 / 2) :=
      (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hG_one : ContinuousAt Real.Gamma (1 / 2 + 1 / 2) :=
      (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hG_ne : Real.Gamma (1 / 2 + 1 / 2) ≠ 0 := by norm_num [Real.Gamma_one]
    change ContinuousAt
      (fun x : ℝ ↦ Real.Gamma x * Real.Gamma (1 / 2) / Real.Gamma (x + 1 / 2)) (1 / 2)
    exact (hG_half.mul continuousAt_const).div
      (ContinuousAt.comp (g := Real.Gamma) (f := fun x : ℝ ↦ x + 1 / 2) hG_one
        (continuous_add_const ((1 : ℝ) / 2)).continuousAt) hG_ne
  have hbeta : Tendsto (fun n : ℕ ↦ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2))
      atTop (nhds Real.pi) := by
    simpa only [Function.comp_def, ProbabilityTheory.beta_half_half] using
      hbeta_cont.tendsto.comp (by simpa using tendsto_const_nhds.sub hinv)
  have hupper : Tendsto (fun n : ℕ ↦
      8 / 3 + 2 / 3 * ((4 : ℝ) ^ ((1 : ℝ) / n) - 1) +
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) - Real.pi)
      atTop (nhds (8 / 3)) := by
    have h := (((tendsto_const_nhds (x := (8 : ℝ) / 3)).add
      ((tendsto_const_nhds (x := (2 : ℝ) / 3)).mul
        (hrpow.sub (tendsto_const_nhds (x := (1 : ℝ)))))).add hbeta).sub
      (tendsto_const_nhds (x := Real.pi))
    convert h using 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (fundamentalRegionArea_chebyshevTForm_bounds hn).1.le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (fundamentalRegionArea_chebyshevTForm_bounds hn).2.le

/-! ### Section 6: Concrete Non-Vacuity Witnesses at Degree `n = 3` -/

/-- Concrete degree-$3$ witness: the classical discriminant of
$T_3(X_0, X_1) = 4 X_0^3 - 3 X_0 X_1^2$ equals `432`. -/
theorem binaryFormClassicDiscr_chebyshevTForm_three :
    binaryFormClassicDiscr 3 (chebyshevTForm 3) = 432 := by
  rw [binaryFormClassicDiscr_chebyshevTForm (by omega)]
  norm_num

/-- Concrete degree-$3$ non-vacuity witness: the planar area of the fundamental region of
`chebyshevTForm 3` has finite positive Lebesgue area strictly between `8 / 3` and
`8 / 3 + 2 / 3 * (4 ^ (1 / 3) - 1) + B(1 / 6, 1 / 2) - π`. -/
theorem fundamentalRegionArea_chebyshevTForm_three_bounds :
    8 / 3 < fundamentalRegionArea (chebyshevTForm 3) ∧
      fundamentalRegionArea (chebyshevTForm 3) <
        8 / 3 + 2 / 3 * ((4 : ℝ) ^ ((1 : ℝ) / 3) - 1) +
          ProbabilityTheory.beta (1 / 6) (1 / 2) - Real.pi := by
  have h := fundamentalRegionArea_chebyshevTForm_bounds (n := 3) le_rfl
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, show (1 : ℝ) / 2 - 1 / 3 = 1 / 6 by norm_num] at h
  exact h

end Papers.arxiv_2012_13274
