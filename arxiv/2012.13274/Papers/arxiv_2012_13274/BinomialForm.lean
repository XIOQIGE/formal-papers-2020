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

public import PaperLib.NumberTheory.BinaryForm.FundamentalRegion
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDiscriminant
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Fundamental Region Area and Asymptotic Limit for Binomial Binary Forms

Formalizes the Stewart–Xiao area formula and the asymptotic limit $\lim_{n \to \infty} A_{F_n} = 4$
for binomial binary forms $F_n(x, y) = a x^n + b y^n$ with non-zero $a, b \in \mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2012_13274.binomialBinaryForm`,
  `Papers.arxiv_2012_13274.binomialBinaryForm_def`,
  `Papers.arxiv_2012_13274.eval_binomialBinaryForm`,
  `Papers.arxiv_2012_13274.isHomogeneous_binomialBinaryForm`,
  `Papers.arxiv_2012_13274.binaryFormClassicDiscr_binomialBinaryForm_ne_zero`.
- `Papers.arxiv_2012_13274.fundamentalRegionArea_binomialBinaryForm`,
  `Papers.arxiv_2012_13274.fundamentalRegionArea_binomialBinaryForm_one_neg_one_three`,
  `Papers.arxiv_2012_13274.fundamentalRegionArea_binomialBinaryForm_two_three_four`,
  `Papers.arxiv_2012_13274.fundamentalRegionArea_binomialBinaryForm_one_neg_one_four`.
- `Papers.arxiv_2012_13274.tendsto_inv_nat_mul_beta_inv_one_sub_two_div`,
  `Papers.arxiv_2012_13274.tendsto_inv_nat_mul_beta_inv_inv`,
  `Papers.arxiv_2012_13274.tendsto_fundamentalRegionArea_binomialBinaryForm`,
  `Papers.arxiv_2012_13274.tendsto_fundamentalRegionArea_binomialBinaryForm_two_three`.

## Source correspondence

Corresponds to `mosunov-chebyshev-area.tex`:

- Section 1,  (lines 70–78): `binomialBinaryForm`,
  `binaryFormClassicDiscr_binomialBinaryForm_ne_zero`,
  `fundamentalRegionArea_binomialBinaryForm`, and concrete specializations
  `fundamentalRegionArea_binomialBinaryForm_one_neg_one_three`,
  `fundamentalRegionArea_binomialBinaryForm_two_three_four`,
  `fundamentalRegionArea_binomialBinaryForm_one_neg_one_four`.
- Section 3,  (lines 337–385):
  `tendsto_inv_nat_mul_beta_inv_one_sub_two_div`,
  `tendsto_inv_nat_mul_beta_inv_inv`,
  `tendsto_fundamentalRegionArea_binomialBinaryForm`, and
  `tendsto_fundamentalRegionArea_binomialBinaryForm_two_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13274

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped Polynomial

/-! ### Section 1: Binomial Binary Form Definition, Homogeneity, and Nonzero Discriminant -/

/-- The binomial binary form $F_n(X_0, X_1) = a X_0^n + b X_1^n$ over $\mathbb{C}$ with integer
coefficients $a, b \in \mathbb{Z}$ and degree $n \in \mathbb{N}$. -/
noncomputable def binomialBinaryForm (a b : ℤ) (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (a : ℂ) * MvPolynomial.X 0 ^ n + MvPolynomial.C (b : ℂ) * MvPolynomial.X 1 ^ n

lemma binomialBinaryForm_def (a b : ℤ) (n : ℕ) :
    binomialBinaryForm a b n =
      MvPolynomial.C (a : ℂ) * MvPolynomial.X 0 ^ n +
        MvPolynomial.C (b : ℂ) * MvPolynomial.X 1 ^ n := by
  simp only [binomialBinaryForm]

@[simp, grind =]
theorem eval_binomialBinaryForm (a b : ℤ) (n : ℕ) (v : Fin 2 → ℂ) :
    (binomialBinaryForm a b n).eval v = (a : ℂ) * v 0 ^ n + (b : ℂ) * v 1 ^ n := by
  simp [binomialBinaryForm_def]

/-- For any $a, b \in \mathbb{Z}$ and $n \in \mathbb{N}$, $a X_0^n + b X_1^n$ is homogeneous of
degree $n$. -/
theorem isHomogeneous_binomialBinaryForm (a b : ℤ) (n : ℕ) :
    (binomialBinaryForm a b n).IsHomogeneous n := by
  rw [binomialBinaryForm_def]; refine MvPolynomial.IsHomogeneous.add ?_ ?_
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (a : ℂ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ 0).pow n)
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (b : ℂ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ 1).pow n)

/-- For non-zero integers $a, b \in \mathbb{Z}$ and degree $n \ge 2$, the binomial binary form
$a X_0^n + b X_1^n$ has non-zero classical discriminant. -/
theorem binaryFormClassicDiscr_binomialBinaryForm_ne_zero {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) :
    binaryFormClassicDiscr n (binomialBinaryForm a b n) ≠ 0 := by
  have haC : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbC : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c : ℂ := -(b : ℂ) / (a : ℂ); set p : ℂ[X] := C (a : ℂ) * (X ^ n - C c)
  have hp_deg : p.natDegree = n := by rw [natDegree_C_mul haC, natDegree_X_pow_sub_C]
  have hp_hom : p.homogenize n = binomialBinaryForm a b n := by
    refine homogenize_eq_of_isHomogeneous (isHomogeneous_binomialBinaryForm a b n) ?_
    rw [binomialBinaryForm_def]; simp only [p, c, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
      algebraMap_eq]
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ haC, map_neg, sub_neg_eq_add]
  rw [← hp_hom, binaryFormClassicDiscr_homogenize hn hp_deg, TauCeti.discr_C_mul (a : ℂ) haC,
    natDegree_X_pow_sub_C, discr_X_pow_sub_C]
  have hnc : -c ≠ 0 := by simpa only [c, neg_div, neg_neg] using div_ne_zero hbC haC
  exact mul_ne_zero (pow_ne_zero _ haC) (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hnC)) (pow_ne_zero _ hnc))

/-! ### Section 2: Half-Line Beta Integrals and Stewart–Xiao Area Formula -/

private lemma integral_Ioi_one_add_pow_rpow {n : ℕ} (hn : 3 ≤ n) :
    ∫ u in Ioi (0 : ℝ), (1 + u ^ n) ^ (-(2 : ℝ) / n) =
      ProbabilityTheory.beta (1 / n) (1 / n) / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsub := integral_comp_rpow_Ioi
    (fun t : ℝ ↦ t ^ (1 / (n : ℝ) - 1) * (1 + t) ^ (-(1 / (n : ℝ) + 1 / (n : ℝ)))) hn_pos.ne'
  rw [TauCeti.integral_rpow_mul_one_add_rpow (one_div_pos.mpr hn_pos)
    (one_div_pos.mpr hn_pos)] at hsub
  rw [← hsub, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hpow : u ^ ((n : ℝ) - 1) * (u ^ (n : ℝ)) ^ (1 / (n : ℝ) - 1) = 1 := by
    rw [← Real.rpow_mul hu.le, ← Real.rpow_add hu,
      show (n : ℝ) - 1 + (n : ℝ) * (1 / (n : ℝ) - 1) = 0 by field_simp [hn_pos.ne']; ring,
      Real.rpow_zero]
  rw [abs_of_pos hn_pos, smul_eq_mul, show -(1 / (n : ℝ) + 1 / (n : ℝ)) = -(2 : ℝ) / n by ring,
    Real.rpow_natCast]
  calc (1 + u ^ n) ^ (-(2 : ℝ) / n)
      = ((n : ℝ) * (u ^ ((n : ℝ) - 1) * (u ^ (n : ℝ)) ^ (1 / (n : ℝ) - 1)) *
          (1 + u ^ n) ^ (-(2 : ℝ) / n)) / n := by
        rw [hpow, mul_one, mul_div_cancel_left₀ _ hn_pos.ne']
    _ = ((n : ℝ) * u ^ ((n : ℝ) - 1) * ((u ^ n) ^ (1 / (n : ℝ) - 1) *
          (1 + u ^ n) ^ (-(2 : ℝ) / n))) / n := by rw [Real.rpow_natCast]; ring

private lemma integrableOn_Ioi_one_add_pow_rpow {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (fun u : ℝ ↦ (1 + u ^ n) ^ (-(2 : ℝ) / n)) (Ioi 0) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply Integrable.of_integral_ne_zero; rw [integral_Ioi_one_add_pow_rpow hn]
  exact div_ne_zero (ProbabilityTheory.beta_pos (one_div_pos.mpr hn_pos)
    (one_div_pos.mpr hn_pos)).ne' hn_pos.ne'

private lemma integrableOn_and_integral_Ioc_abs_pow_sub_one {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (fun u : ℝ ↦ |u ^ n - 1| ^ (-(2 : ℝ) / n)) (Ioc 0 1) ∧
      ∫ u in Ioc (0 : ℝ) 1, |u ^ n - 1| ^ (-(2 : ℝ) / n) =
        ProbabilityTheory.beta (1 / n) (1 - 2 / n) / n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hb_pos : 0 < 1 - 2 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; linarith
  have hcongr : ∀ u ∈ Ioc (0 : ℝ) 1,
      (1 - u ^ (n : ℝ)) ^ (1 - 2 / (n : ℝ) - 1) = |u ^ n - 1| ^ (-(2 : ℝ) / n) := fun u hu ↦ by
    rw [Real.rpow_natCast, abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hu.1.le hu.2)), neg_sub]
    congr 1; ring
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (TauCeti.intervalIntegrable_one_sub_rpow_rpow hn_pos hb_pos)).congr_fun hcongr
    measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le
    zero_le_one, TauCeti.integral_one_sub_rpow_rpow hn_pos hb_pos, one_div]

private lemma inv_subst_abs_pow_sub_one {n : ℕ} (hn : 3 ≤ n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    |-(v ^ 2)⁻¹| • |(v⁻¹) ^ n - 1| ^ (-(2 : ℝ) / n) = (1 - v ^ n) ^ (-(2 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hvn_pos : 0 < v ^ n := pow_pos hv.1 n
  have hsub_pos : 0 < 1 - v ^ n := sub_pos.mpr (pow_lt_one₀ hv.1.le hv.2 (by omega))
  have hvpow : ((v ^ n)⁻¹) ^ (-(2 : ℝ) / n) = v ^ 2 := by
    rw [Real.inv_rpow hvn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hv.1.le,
      ← Real.rpow_neg hv.1.le,
      show -((n : ℝ) * (-(2 : ℝ) / n)) = (2 : ℕ) by field_simp [hn_pos.ne']; norm_num,
      Real.rpow_natCast]
  rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hv.1)),
    show (v⁻¹) ^ n - 1 = (1 - v ^ n) * (v ^ n)⁻¹ by rw [inv_pow]; field_simp [hvn_pos.ne'],
    abs_of_pos (mul_pos hsub_pos (inv_pos.mpr hvn_pos)),
    Real.mul_rpow hsub_pos.le (inv_nonneg.mpr hvn_pos.le), hvpow, mul_comm _ (v ^ 2),
    inv_mul_cancel_left₀ (sq_pos_of_pos hv.1).ne']

private lemma integrableOn_and_integral_Ioi_abs_pow_sub_one {n : ℕ} (hn : 3 ≤ n) :
    IntegrableOn (fun u : ℝ ↦ |u ^ n - 1| ^ (-(2 : ℝ) / n)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), |u ^ n - 1| ^ (-(2 : ℝ) / n) =
        2 * (ProbabilityTheory.beta (1 / n) (1 - 2 / n) / n) := by
  obtain ⟨h1_int, h1_val⟩ := integrableOn_and_integral_Ioc_abs_pow_sub_one hn
  have himg : (fun v : ℝ ↦ v⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
    ext u; simp only [mem_image, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨v, ⟨hv0, hv1⟩, hvu⟩ ↦ hvu ▸ (one_lt_inv₀ hv0).mpr hv1, fun hu ↦
      ⟨u⁻¹, ⟨inv_pos.mpr (lt_trans zero_lt_one hu), inv_lt_one_of_one_lt₀ hu⟩, inv_inv u⟩⟩
  have hcongr : ∀ v ∈ Ioo (0 : ℝ) 1,
      |v ^ n - 1| ^ (-(2 : ℝ) / n) = (1 - v ^ n) ^ (-(2 : ℝ) / n) := fun v hv ↦ by
    rw [abs_of_neg (sub_neg.mpr (pow_lt_one₀ hv.1.le hv.2 (by omega))), neg_sub]
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(v ^ 2)⁻¹) (Ioo 0 1) v :=
    fun v hv ↦ (hasDerivAt_inv hv.1.ne').hasDerivWithinAt
  have h2_int : IntegrableOn (fun u : ℝ ↦ |u ^ n - 1| ^ (-(2 : ℝ) / n)) (Ioi 1) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
      inv_injective.injOn]
    exact ((h1_int.mono_set Ioo_subset_Ioc_self).congr_fun hcongr measurableSet_Ioo).congr_fun
      (fun v hv ↦ (inv_subst_abs_pow_sub_one hn hv).symm) measurableSet_Ioo
  have h2_val : ∫ u in Ioi (1 : ℝ), |u ^ n - 1| ^ (-(2 : ℝ) / n) =
      ProbabilityTheory.beta (1 / n) (1 - 2 / n) / n := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      inv_injective.injOn, setIntegral_congr_fun measurableSet_Ioo
      (fun v hv ↦ inv_subst_abs_pow_sub_one hn hv),
      ← setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, h1_val]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; refine ⟨h1_int.union h2_int, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1_int h2_int,
    h1_val, h2_val]; ring

private lemma integral_univ_eq_add_Ioi {f : ℝ → ℝ}
    (hpos : IntegrableOn f (Ioi 0)) (hneg : IntegrableOn (fun u ↦ f (-u)) (Ioi 0)) :
    ∫ u : ℝ, f u = (∫ u in Ioi (0 : ℝ), f u) + ∫ u in Ioi (0 : ℝ), f (-u) := by
  have hint_Iic : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa [Function.comp_def, neg_preimage, neg_Iic] using
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hneg
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hpos,
    show ∫ u in Iic (0 : ℝ), f u = ∫ u in Ioi (0 : ℝ), f (-u) by simp, add_comm]

private lemma integral_abs_pow_add_one {n : ℕ} (hn : 3 ≤ n) :
    ∫ u : ℝ, |u ^ n + 1| ^ (-(2 : ℝ) / n) =
      if Odd n then (2 * ProbabilityTheory.beta (1 / n) (1 - 2 / n) +
        ProbabilityTheory.beta (1 / n) (1 / n)) / n
      else 2 * ProbabilityTheory.beta (1 / n) (1 / n) / n := by
  by_cases hodd : Odd n
  · have hpos_eq : ∀ u ∈ Ioi (0 : ℝ),
        |u ^ n + 1| ^ (-(2 : ℝ) / n) = (1 + u ^ n) ^ (-(2 : ℝ) / n) :=
      fun u (hu : 0 < u) ↦ by rw [abs_of_pos (by positivity), add_comm]
    have hneg_eq : ∀ u ∈ Ioi (0 : ℝ),
        |(-u) ^ n + 1| ^ (-(2 : ℝ) / n) = |u ^ n - 1| ^ (-(2 : ℝ) / n) :=
      fun u _ ↦ by rw [hodd.neg_pow, show -(u ^ n) + 1 = -(u ^ n - 1) by ring, abs_neg]
    obtain ⟨hm_int, hm_val⟩ := integrableOn_and_integral_Ioi_abs_pow_sub_one hn
    rw [ite_eq_left hodd, integral_univ_eq_add_Ioi
      ((integrableOn_Ioi_one_add_pow_rpow hn).congr_fun
        (fun u hu ↦ (hpos_eq u hu).symm) measurableSet_Ioi)
      (hm_int.congr_fun (fun u hu ↦ (hneg_eq u hu).symm) measurableSet_Ioi),
      setIntegral_congr_fun measurableSet_Ioi hpos_eq, integral_Ioi_one_add_pow_rpow hn,
      setIntegral_congr_fun measurableSet_Ioi hneg_eq, hm_val]; ring
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have habs := integral_comp_abs (f := fun u : ℝ ↦ (1 + u ^ n) ^ (-(2 : ℝ) / n))
    simp only [heven.pow_abs] at habs
    rw [ite_eq_right hodd, show (fun x : ℝ ↦ |x ^ n + 1| ^ (-(2 : ℝ) / n)) =
        fun x : ℝ ↦ (1 + x ^ n) ^ (-(2 : ℝ) / n) by
      ext x; rw [abs_of_pos (by linarith [heven.pow_nonneg x]), add_comm],
      habs, integral_Ioi_one_add_pow_rpow hn]; ring

private lemma integral_abs_pow_sub_one {n : ℕ} (hn : 3 ≤ n) :
    ∫ u : ℝ, |u ^ n - 1| ^ (-(2 : ℝ) / n) =
      if Odd n then (2 * ProbabilityTheory.beta (1 / n) (1 - 2 / n) +
        ProbabilityTheory.beta (1 / n) (1 / n)) / n
      else 4 * ProbabilityTheory.beta (1 / n) (1 - 2 / n) / n := by
  by_cases hodd : Odd n
  · have hsym := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ |u ^ n + 1| ^ (-(2 : ℝ) / n)) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul, hodd.neg_pow] at hsym
    rw [ite_eq_left hodd, ← show (fun x : ℝ ↦ |-(x ^ n) + 1| ^ (-(2 : ℝ) / n)) =
        fun x : ℝ ↦ |x ^ n - 1| ^ (-(2 : ℝ) / n) by
      ext x; rw [show -(x ^ n) + 1 = -(x ^ n - 1) by ring, abs_neg],
      hsym, integral_abs_pow_add_one hn, ite_eq_left hodd]
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have habs := integral_comp_abs (f := fun u : ℝ ↦ |u ^ n - 1| ^ (-(2 : ℝ) / n))
    simp only [heven.pow_abs] at habs
    rw [ite_eq_right hodd, habs, (integrableOn_and_integral_Ioi_abs_pow_sub_one hn).2]; ring

/-- **Stewart–Xiao exact area formula for binomial binary forms**: for any non-zero integers
$a, b \in \mathbb{Z}$ and degree $n \ge 3$, the planar Lebesgue area of the fundamental region of
$F_n(x, y) = a x^n + b y^n$ is $\frac{1}{n |ab|^{1/n}} (2 B(1/n, 1 - 2/n) + B(1/n, 1/n))$ when $n$
is odd, $\frac{2}{n |ab|^{1/n}} B(1/n, 1/n)$ when $n$ is even and $ab > 0$, and
$\frac{4}{n |ab|^{1/n}} B(1/n, 1 - 2/n)$ when $n$ is even and $ab < 0$. -/
theorem fundamentalRegionArea_binomialBinaryForm {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) :
    fundamentalRegionArea (binomialBinaryForm a b n) =
      if Odd n then
        1 / ((n : ℝ) * (|(a * b : ℤ)| : ℝ) ^ ((1 : ℝ) / n)) *
          (2 * ProbabilityTheory.beta (1 / n) (1 - 2 / n) +
            ProbabilityTheory.beta (1 / n) (1 / n))
      else if 0 < a * b then
        2 / ((n : ℝ) * (|(a * b : ℤ)| : ℝ) ^ ((1 : ℝ) / n)) *
          ProbabilityTheory.beta (1 / n) (1 / n)
      else
        4 / ((n : ℝ) * (|(a * b : ℤ)| : ℝ) ^ ((1 : ℝ) / n)) *
          ProbabilityTheory.beta (1 / n) (1 - 2 / n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set A : ℝ := |(a : ℝ)|; set B : ℝ := |(b : ℝ)|
  have hA_pos : 0 < A := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
  have hB_pos : 0 < B := abs_pos.mpr (Int.cast_ne_zero.mpr hb)
  set r : ℝ := (B / A) ^ ((1 : ℝ) / n)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hB_pos hA_pos) _
  have hr_pow : A * r ^ n = B := by dsimp only [r]; rw [← Real.rpow_natCast,
    ← Real.rpow_mul (div_nonneg hB_pos.le hA_pos.le), one_div_mul_cancel hn_pos.ne',
    Real.rpow_one, mul_div_cancel₀ _ hA_pos.ne']
  have har_sq : ((a : ℝ) * r ^ n) ^ 2 = (b : ℝ) ^ 2 := by
    rw [← sq_abs, ← sq_abs (b : ℝ), abs_mul, abs_of_pos (pow_pos hr_pos n)]
    exact congrArg (· ^ 2) hr_pow
  have hpref : r * B ^ (-(2 : ℝ) / n) = ((|(a * b : ℤ)| : ℝ) ^ ((1 : ℝ) / n))⁻¹ := by
    rw [Int.cast_mul, abs_mul, Real.mul_rpow hA_pos.le hB_pos.le]
    dsimp only [r]; rw [Real.div_rpow hB_pos.le hA_pos.le, div_eq_mul_inv, mul_right_comm,
      ← Real.rpow_add hB_pos, show (1 : ℝ) / n + -(2 : ℝ) / n = -((1 : ℝ) / n) by ring,
      Real.rpow_neg hB_pos.le, mul_comm, mul_inv]
  rw [fundamentalRegionArea_eq_integral hn (isHomogeneous_binomialBinaryForm a b n)
    (binaryFormClassicDiscr_binomialBinaryForm_ne_zero ha hb (by omega))]
  simp_rw [show ∀ x : ℝ, ‖(binomialBinaryForm a b n).eval ![↑x, 1]‖ = |(a : ℝ) * x ^ n + (b : ℝ)|
    from fun x ↦ by rw [show (binomialBinaryForm a b n).eval ![↑x, 1] =
      (((a : ℝ) * x ^ n + (b : ℝ) : ℝ) : ℂ) by simp [eval_binomialBinaryForm],
      Complex.norm_real, Real.norm_eq_abs]]
  have hscale := Measure.integral_comp_inv_mul_left
    (fun x : ℝ ↦ |(a : ℝ) * x ^ n + (b : ℝ)| ^ (-(2 : ℝ) / n)) r⁻¹
  simp only [inv_inv, abs_inv, abs_of_pos hr_pos, smul_eq_mul] at hscale
  rw [show (∫ x : ℝ, |(a : ℝ) * x ^ n + (b : ℝ)| ^ (-(2 : ℝ) / n)) = r * ∫ u : ℝ,
      |(a : ℝ) * (r * u) ^ n + (b : ℝ)| ^ (-(2 : ℝ) / n) by
    rw [← mul_inv_cancel_left₀ hr_pos.ne' (∫ x : ℝ, _), ← hscale]]
  by_cases hab_pos : 0 < a * b
  · have har_eq : (a : ℝ) * r ^ n = (b : ℝ) :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp har_sq).resolve_right fun h ↦ by
        have habR : 0 < (a : ℝ) * (b : ℝ) := by exact_mod_cast hab_pos
        nlinarith [pow_pos hr_pos n, sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hb : (b : ℝ) ≠ 0)]
    have hpt : ∀ u : ℝ, |(a : ℝ) * (r * u) ^ n + (b : ℝ)| = B * |u ^ n + 1| :=
      fun u ↦ by rw [mul_pow, ← mul_assoc, har_eq, ← mul_add_one, abs_mul]
    simp_rw [hpt, Real.mul_rpow hB_pos.le (abs_nonneg _), integral_const_mul, ← mul_assoc, hpref,
      integral_abs_pow_add_one hn]
    by_cases hodd : Odd n <;> simp only [hodd, ↓reduceIte, hab_pos] <;> ring
  · have har_eq : (a : ℝ) * r ^ n = -(b : ℝ) :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp har_sq).resolve_left fun h ↦ by
        have hab_neg : a * b < 0 := lt_of_le_of_ne (not_lt.mp hab_pos) (mul_ne_zero ha hb)
        have habR : (a : ℝ) * (b : ℝ) < 0 := by exact_mod_cast hab_neg
        nlinarith [pow_pos hr_pos n, sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hb : (b : ℝ) ≠ 0)]
    have hpt : ∀ u : ℝ, |(a : ℝ) * (r * u) ^ n + (b : ℝ)| = B * |u ^ n - 1| := fun u ↦ by
      rw [mul_pow, ← mul_assoc, har_eq,
        show -(b : ℝ) * u ^ n + (b : ℝ) = -(b : ℝ) * (u ^ n - 1) by ring, abs_mul, abs_neg]
    simp_rw [hpt, Real.mul_rpow hB_pos.le (abs_nonneg _), integral_const_mul, ← mul_assoc, hpref,
      integral_abs_pow_sub_one hn]
    by_cases hodd : Odd n <;> simp only [hodd, ↓reduceIte, hab_pos] <;> ring

/-! ### Section 3: Asymptotic Beta Limits and Limit of $A_{F_n}$ -/

private lemma tendsto_const_div_nat_nhdsWithin_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
    by filter_upwards [eventually_ge_atTop 1] with n hn; exact div_ne_zero hc (by positivity)⟩

private lemma tendsto_Gamma_one_sub_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma (1 - c / (n : ℝ))) atTop (nhds 1) := by
  have hcont : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma (s := 1) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      |>.continuousAt
  have harg : Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at harg; simpa [Function.comp_def, Real.Gamma_one] using hcont.tendsto.comp harg

/-- As $n \to \infty$ in $\mathbb{N}$, $\frac{1}{n} B(1/n, 1 - 2/n) \to 1$. -/
theorem tendsto_inv_nat_mul_beta_inv_one_sub_two_div :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ProbabilityTheory.beta (1 / (n : ℝ)) (1 - 2 / (n : ℝ)))
      atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.Gamma (1 / (n : ℝ))) atTop (nhds 1) :=
    Real.tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_const_div_nat_nhdsWithin_zero one_ne_zero)
  have hlim := (h1.mul (tendsto_Gamma_one_sub_div_nat 2)).div
    (tendsto_Gamma_one_sub_div_nat 1) one_ne_zero
  rw [one_mul, div_one] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  dsimp only [Pi.div_apply]
  rw [ProbabilityTheory.beta, show (1 : ℝ) / n + (1 - 2 / n) = 1 - 1 / n by ring]; ring

/-- As $n \to \infty$ in $\mathbb{N}$, $\frac{1}{n} B(1/n, 1/n) \to 2$. -/
theorem tendsto_inv_nat_mul_beta_inv_inv :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ProbabilityTheory.beta (1 / (n : ℝ)) (1 / (n : ℝ)))
      atTop (nhds 2) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.Gamma (1 / (n : ℝ))) atTop (nhds 1) :=
    Real.tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_const_div_nat_nhdsWithin_zero one_ne_zero)
  have h2 : Tendsto (fun n : ℕ ↦ (2 / (n : ℝ)) * Real.Gamma (2 / (n : ℝ))) atTop (nhds 1) :=
    Real.tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_const_div_nat_nhdsWithin_zero two_ne_zero)
  have hlim := ((h1.pow 2).div h2 one_ne_zero).const_mul (2 : ℝ)
  rw [show (2 : ℝ) * (1 ^ 2 / 1) = 2 by norm_num] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]
  rw [ProbabilityTheory.beta, show (1 : ℝ) / n + 1 / n = 2 / n by ring]; field_simp [hn0]

/-- For any non-zero integers $a, b \in \mathbb{Z}$, the fundamental-region area $A_{F_n}$ of the
binomial binary form $F_n(x, y) = a x^n + b y^n$ converges to $4$ as $n \to \infty$. -/
theorem tendsto_fundamentalRegionArea_binomialBinaryForm {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ fundamentalRegionArea (binomialBinaryForm a b n))
      Filter.atTop (nhds 4) := by
  set C : ℝ := (|(a * b : ℤ)| : ℝ)
  have hC_pos : 0 < C := by dsimp only [C]; exact_mod_cast abs_pos.mpr (mul_ne_zero ha hb)
  have hC_inv : Tendsto (fun n : ℕ ↦ (C ^ ((1 : ℝ) / n))⁻¹) atTop (nhds 1) := by
    have hc := ((Real.continuous_const_rpow hC_pos.ne').continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).inv₀
      (by rw [Real.rpow_zero]; exact one_ne_zero)
    rw [Real.rpow_zero, inv_one] at hc; exact hc.congr fun _ ↦ rfl
  have hb1 := tendsto_inv_nat_mul_beta_inv_one_sub_two_div
  have hb2 := tendsto_inv_nat_mul_beta_inv_inv
  let fOdd : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * C ^ ((1 : ℝ) / n)) *
    (2 * ProbabilityTheory.beta (1 / n) (1 - 2 / n) + ProbabilityTheory.beta (1 / n) (1 / n))
  let fEven : ℕ → ℝ := fun n ↦ if 0 < a * b then
    2 / ((n : ℝ) * C ^ ((1 : ℝ) / n)) * ProbabilityTheory.beta (1 / n) (1 / n)
  else 4 / ((n : ℝ) * C ^ ((1 : ℝ) / n)) * ProbabilityTheory.beta (1 / n) (1 - 2 / n)
  have hodd_lim : Tendsto fOdd atTop (nhds 4) := by
    have h := hC_inv.mul ((hb1.const_mul 2).add hb2)
    rw [show (1 : ℝ) * (2 * 1 + 2) = 4 by norm_num] at h
    exact h.congr fun n ↦ by dsimp [fOdd]; ring
  have heven_lim : Tendsto fEven atTop (nhds 4) := by
    by_cases hab : 0 < a * b
    · have h := hC_inv.mul (hb2.const_mul 2); rw [show (1 : ℝ) * (2 * 2) = 4 by norm_num] at h
      exact h.congr fun n ↦ by simp only [fEven, hab, ↓reduceIte]; ring
    · have h := hC_inv.mul (hb1.const_mul 4); rw [show (1 : ℝ) * (4 * 1) = 4 by norm_num] at h
      exact h.congr fun n ↦ by simp only [fEven, hab, ↓reduceIte]; ring
  have hite : Tendsto (fun n : ℕ ↦ if Odd n then fOdd n else fEven n) atTop (nhds 4) := by
    rw [Filter.tendsto_def]; intro s hs
    filter_upwards [Filter.tendsto_def.mp hodd_lim s hs,
      Filter.tendsto_def.mp heven_lim s hs] with n h1 h2
    by_cases hodd : Odd n <;> simpa only [Set.mem_preimage, hodd, ↓reduceIte]
  exact hite.congr' <| by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact (fundamentalRegionArea_binomialBinaryForm ha hb hn).symm

/-! ### Section 4: Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete odd-degree specialization ($a = 1$, $b = -1$, $n = 3$): the fundamental-region area of
$X_0^3 - X_1^3$ equals $B(1 / 3, 1 / 3)$. -/
theorem fundamentalRegionArea_binomialBinaryForm_one_neg_one_three :
    fundamentalRegionArea (binomialBinaryForm 1 (-1) 3) =
      ProbabilityTheory.beta (1 / 3) (1 / 3) := by
  rw [fundamentalRegionArea_binomialBinaryForm (by decide) (by decide) (by decide),
    ite_eq_left (by decide : Odd 3)]; norm_num; ring

/-- Concrete even-degree same-sign specialization ($a = 2$, $b = 3$, $n = 4$): the
fundamental-region area of $2 X_0^4 + 3 X_1^4$ is $\frac{1}{2 \cdot 6^{1/4}} B(1 / 4, 1 / 4)$. -/
theorem fundamentalRegionArea_binomialBinaryForm_two_three_four :
    fundamentalRegionArea (binomialBinaryForm 2 3 4) =
      1 / (2 * (6 : ℝ) ^ ((1 : ℝ) / 4)) * ProbabilityTheory.beta (1 / 4) (1 / 4) := by
  rw [fundamentalRegionArea_binomialBinaryForm (by decide) (by decide) (by decide),
    ite_eq_right (by decide : ¬ Odd 4), ite_eq_left (by decide : 0 < (2 : ℤ) * 3)]
  have h6_ne : (6 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [show (|(2 * 3 : ℤ)| : ℝ) = 6 by norm_num, Nat.cast_ofNat]; field_simp [h6_ne]; ring

/-- Concrete even-degree opposite-sign specialization ($a = 1$, $b = -1$, $n = 4$): the
fundamental-region area of $X_0^4 - X_1^4$ equals $B(1 / 4, 1 / 2)$. -/
theorem fundamentalRegionArea_binomialBinaryForm_one_neg_one_four :
    fundamentalRegionArea (binomialBinaryForm 1 (-1) 4) =
      ProbabilityTheory.beta (1 / 4) (1 / 2) := by
  rw [fundamentalRegionArea_binomialBinaryForm (by decide) (by decide) (by decide),
    ite_eq_right (by decide : ¬ Odd 4), ite_eq_right (by decide : ¬ 0 < (1 : ℤ) * (-1))]; norm_num

/-- Concrete asymptotic specialization ($a = 2$, $b = 3$): the fundamental-region area of
$2 X_0^n + 3 X_1^n$ converges to $4$ as $n \to \infty$. -/
theorem tendsto_fundamentalRegionArea_binomialBinaryForm_two_three :
    Filter.Tendsto (fun n : ℕ ↦ fundamentalRegionArea (binomialBinaryForm 2 3 n))
      Filter.atTop (nhds 4) :=
  tendsto_fundamentalRegionArea_binomialBinaryForm (by decide) (by decide)

end Papers.arxiv_2012_13274
