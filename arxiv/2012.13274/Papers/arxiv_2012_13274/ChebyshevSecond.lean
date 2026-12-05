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
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDiscriminant
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Algebra.Polynomial.Homogenize

/-!
# Fundamental Region Area of Chebyshev Forms of the Second Kind (`arXiv:2012.13274`, §7)

This module formalizes the binary form $U_n(X_0, X_1)$ obtained by homogenizing the $n$-th
Chebyshev polynomial of the second kind $U_n(X)$, establishes its linear factorization and exact
classical discriminant, proves the folded integral representations of the tail and core integrals
of $|U_n(x)|^{-\alpha}$, establishes the sharp Beta-function bounds for
$\int_{-\infty}^{+\infty} |U_n(x)|^{-\alpha} dx$, and deduces the sharp two-sided bounds and
asymptotic limit $\lim_{n \to \infty} A_{U_n} = 8 / 3$ for the planar Lebesgue area $A_{U_n}$ of
the fundamental region $|U_n(x, y)| \le 1$.

## Main declarations

- **Homogenized Chebyshev form of the second kind**:
  `Papers.arxiv_2012_13274.chebyshevUForm`,
  `Papers.arxiv_2012_13274.chebyshevUForm_def`,
  `Papers.arxiv_2012_13274.isHomogeneous_chebyshevUForm`,
  `Papers.arxiv_2012_13274.chebyshevUForm_eq_map_int`,
  `Papers.arxiv_2012_13274.chebyshevUForm_eq_prod`,
  `Papers.arxiv_2012_13274.eval_chebyshevUForm_one`,
  `Papers.arxiv_2012_13274.norm_eval_chebyshevUForm_ofReal_one`,
  `Papers.arxiv_2012_13274.binaryFormClassicDiscr_chebyshevUForm`,
  `Papers.arxiv_2012_13274.binaryFormClassicDiscr_chebyshevUForm_ne_zero`.
- **Folded tail and core integral identities**:
  `Papers.arxiv_2012_13274.integral_Ioi_one_eval_U_rpow_eq`,
  `Papers.arxiv_2012_13274.integral_Icc_zero_one_abs_eval_U_rpow_eq`.
- **Full-line integrability and Beta-function bounds**:
  `Papers.arxiv_2012_13274.integrable_abs_eval_U_rpow_neg`,
  `Papers.arxiv_2012_13274.chebyshev2_integral_bounds`.
- **Fundamental region area bounds, asymptotic limit, and degree-$3$ witnesses**:
  `Papers.arxiv_2012_13274.fundamentalRegionArea_chebyshevUForm_bounds`,
  `Papers.arxiv_2012_13274.tendsto_fundamentalRegionArea_chebyshevUForm`,
  `Papers.arxiv_2012_13274.binaryFormClassicDiscr_chebyshevUForm_three`,
  `Papers.arxiv_2012_13274.volume_fundamentalRegion_chebyshevUForm_three_lt_top`,
  `Papers.arxiv_2012_13274.fundamentalRegionArea_chebyshevUForm_three_pos`.

## Source correspondence

Corresponds to `mosunov-chebyshev-area.tex`:

- Section 1 (`line 122`): `chebyshevUForm_eq_prod`.
- Theorem 1.4 (, , lines 190–199):
  `fundamentalRegionArea_chebyshevUForm_bounds`, `tendsto_fundamentalRegionArea_chebyshevUForm`.
- Section 7 (, Lemma 7.1 , ,
  lines 854–1011): `integrable_abs_eval_U_rpow_neg`, `chebyshev2_integral_bounds`,
  `integral_Ioi_one_eval_U_rpow_eq`, `integral_Icc_zero_one_abs_eval_U_rpow_eq`.
- Section 8 (, Table 1 , lines 1051 & 1070):
  `binaryFormClassicDiscr_chebyshevUForm`, `binaryFormClassicDiscr_chebyshevUForm_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13274

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Polynomial Polynomial.Chebyshev Set

/-! ### Section 1: Homogenized Chebyshev Binary Form of the Second Kind -/

/-- The degree-`n` homogenized complex binary form $U_n(X_0, X_1)$ associated with the `n`-th
Chebyshev polynomial of the second kind $U_n(X)$. -/
noncomputable def chebyshevUForm (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  (Polynomial.Chebyshev.U ℂ n).homogenize n

/-- Definitional unfolding theorem for `chebyshevUForm`. -/
theorem chebyshevUForm_def (n : ℕ) :
    chebyshevUForm n = (Polynomial.Chebyshev.U ℂ n).homogenize n := by
  unfold chebyshevUForm; rfl

/-- `chebyshevUForm n` is homogeneous of degree `n`. -/
theorem isHomogeneous_chebyshevUForm (n : ℕ) : (chebyshevUForm n).IsHomogeneous n :=
  isHomogeneous_homogenize (Polynomial.Chebyshev.U ℂ n)

/-- `chebyshevUForm n` arises by scalar extension from `(U ℤ n).homogenize n`. -/
theorem chebyshevUForm_eq_map_int (n : ℕ) :
    chebyshevUForm n =
      MvPolynomial.map (Int.castRingHom ℂ) ((Polynomial.Chebyshev.U ℤ n).homogenize n) := by
  rw [chebyshevUForm_def, ← homogenize_map, map_U]

/-- **Chebyshev second-kind binary-form product formula** (`arXiv:2012.13274`, §1): for
`n : ℕ`, $U_n(X_0, X_1) = 2^n \prod_{k = 1}^{n} (X_0 - \cos(\frac{k\pi}{n + 1}) X_1)$. -/
theorem chebyshevUForm_eq_prod (n : ℕ) :
    chebyshevUForm n =
      MvPolynomial.C ((2 : ℂ) ^ n) *
        ∏ k ∈ Finset.Icc 1 n,
          (MvPolynomial.X 0 -
            MvPolynomial.C ((Real.cos ((k : ℝ) * Real.pi / (n + 1)) : ℝ) : ℂ) *
              MvPolynomial.X 1) := by
  let r : ℕ → ℝ := fun k ↦ Real.cos (((k : ℝ) + 1) * Real.pi / (n + 1))
  have hroots : (Polynomial.Chebyshev.U ℝ n).roots = (Finset.range n).val.map r := by
    rw [roots_U_real, Finset.image_val, Finset.range_val, (roots_U_real_nodup n).dedup]
  have hcard : Multiset.card (Polynomial.Chebyshev.U ℝ n).roots =
      (Polynomial.Chebyshev.U ℝ n).natDegree := by
    rw [hroots, Multiset.card_map, Finset.card_val, Finset.card_range, natDegree_U_natCast]
  have hpoly : Polynomial.Chebyshev.U ℝ n =
      Polynomial.C ((2 : ℝ) ^ n) *
        ((Finset.range n).val.map fun k ↦ X - Polynomial.C (r k)).prod := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [leadingCoeff_U_natCast, hroots, Multiset.map_map] at h
    exact h.symm
  have hhom : (Polynomial.Chebyshev.U ℝ n).homogenize n =
      MvPolynomial.C ((2 : ℝ) ^ n) *
        ∏ k ∈ Finset.range n, (MvPolynomial.X 0 - MvPolynomial.C (r k) * MvPolynomial.X 1) := by
    have hcard' : Multiset.card ((Finset.range n).val.map r) = n := by
      rw [Multiset.card_map, Finset.card_val, Finset.card_range]
    calc (Polynomial.Chebyshev.U ℝ n).homogenize n
        = (Polynomial.C ((2 : ℝ) ^ n) *
            (((Finset.range n).val.map r).map fun a ↦ X - Polynomial.C a).prod).homogenize
              (Multiset.card ((Finset.range n).val.map r)) := by
          rw [hpoly, Multiset.map_map, hcard']; rfl
      _ = MvPolynomial.C ((2 : ℝ) ^ n) *
            ∏ k ∈ Finset.range n, (MvPolynomial.X 0 - MvPolynomial.C (r k) * MvPolynomial.X 1) := by
          rw [homogenize_C_mul, homogenize_multiset_prod_X_sub_C, Multiset.map_map]
          rfl
  have hmap_form : chebyshevUForm n =
      MvPolynomial.map Complex.ofRealHom ((Polynomial.Chebyshev.U ℝ n).homogenize n) := by
    rw [chebyshevUForm_def, ← homogenize_map, map_U]
  rw [hmap_form, hhom, map_mul, MvPolynomial.map_C, _root_.map_prod]
  simp only [Complex.ofRealHom_eq_coe, map_pow, map_ofNat, map_sub, map_mul,
    MvPolynomial.map_X, MvPolynomial.map_C]
  congr 1
  refine Finset.prod_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
      by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun k _ ↦ ?_)
  dsimp only [r]
  push_cast
  rfl

@[simp, grind =]
theorem eval_chebyshevUForm_one (n : ℕ) (x : ℂ) :
    (chebyshevUForm n).eval ![x, 1] = (Polynomial.Chebyshev.U ℂ n).eval x := by
  rw [chebyshevUForm_def, eval_homogenize (natDegree_U_natCast ℂ n).le ![x, 1] one_ne_zero]; simp

@[simp, grind =]
theorem norm_eval_chebyshevUForm_ofReal_one (n : ℕ) (x : ℝ) :
    ‖(chebyshevUForm n).eval ![↑x, 1]‖ = |(Polynomial.Chebyshev.U ℝ n).eval x| := by
  rw [eval_chebyshevUForm_one, ← complex_ofReal_eval_U, Complex.norm_real, Real.norm_eq_abs]

/-- Exact classical discriminant of `chebyshevUForm n`: for `2 ≤ n`,
$D_{U_n} = 2^{n^2} (n + 1)^{n - 2}$. -/
theorem binaryFormClassicDiscr_chebyshevUForm {n : ℕ} (hn : 2 ≤ n) :
    binaryFormClassicDiscr n (chebyshevUForm n) =
      (2 : ℂ) ^ (n ^ 2) * ((n : ℂ) + 1) ^ (n - 2) := by
  have hmap_form : chebyshevUForm n =
      MvPolynomial.map Complex.ofRealHom ((Polynomial.Chebyshev.U ℝ n).homogenize n) := by
    rw [chebyshevUForm_def, ← homogenize_map, map_U]
  rw [hmap_form, ← binaryFormClassicDiscr_map Complex.ofRealHom n,
    binaryFormClassicDiscr_homogenize hn (natDegree_U_natCast ℝ n), discr_U_real hn]
  simp only [Complex.ofRealHom_eq_coe]; push_cast; rfl

/-- For `2 ≤ n`, the classical discriminant of `chebyshevUForm n` is nonzero. -/
theorem binaryFormClassicDiscr_chebyshevUForm_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    binaryFormClassicDiscr n (chebyshevUForm n) ≠ 0 := by
  rw [binaryFormClassicDiscr_chebyshevUForm hn]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n))

/-! ### Section 2: Hyperbolic Tail Analysis and Folded Rational Integral on `(1, ∞)` -/

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma strictIntegral_lt_of_forall_lt {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_vol : 0 < volume s) {f g : ℝ → ℝ} (hfi : IntegrableOn f s) (hgi : IntegrableOn g s)
    (hlt : ∀ x ∈ s, f x < g x) : ∫ x in s, f x < ∫ x in s, g x := by
  have hpos : 0 < ∫ x in s, (g x - f x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hs_meas fun x hx ↦ sub_nonneg.mpr (hlt x hx).le) (hgi.sub hfi)]
    exact lt_of_lt_of_le hs_vol (measure_mono fun x hx ↦ ⟨sub_ne_zero.mpr (hlt x hx).ne', hx⟩)
  rwa [integral_sub hgi hfi, sub_pos] at hpos

private lemma injOn_cosh_Ioi : InjOn Real.cosh (Ioi 0) := fun _ ht₁ _ ht₂ h ↦ by
  rw [← Real.arcosh_cosh (mem_Ioi.mp ht₁).le, ← Real.arcosh_cosh (mem_Ioi.mp ht₂).le, h]

private lemma image_cosh_Ioi : Real.cosh '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ Real.one_lt_cosh.mpr ht.ne', fun hx ↦
    ⟨Real.arcosh x, lt_of_le_of_ne (Real.arcosh_nonneg hx.le)
      fun h ↦ hx.ne' ((Real.arcosh_eq_zero_iff hx.le).mp h.symm), Real.cosh_arcosh hx.le⟩⟩

private lemma eval_U_pos_of_one_lt {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 < x) :
    0 < (U ℝ n).eval x := by
  obtain ⟨t, ht, rfl⟩ := image_cosh_Ioi.symm.subset hx
  exact lt_trans (Real.exp_pos _) (U_real_cosh_bounds hn ht).1

private lemma two_mul_sinh_mul_exp_neg {c t : ℝ} :
    2 * Real.sinh t * Real.exp (-(c * t)) =
      Real.exp ((-(c - 1)) * t) - Real.exp ((-(c + 1)) * t) := by
  rw [Real.sinh_eq]
  have h1 : Real.exp t * Real.exp (-(c * t)) = Real.exp ((-(c - 1)) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-t) * Real.exp (-(c * t)) = Real.exp ((-(c + 1)) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

private lemma integrableOn_two_mul_sinh_mul_exp_neg {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun t : ℝ ↦ 2 * Real.sinh t * Real.exp (-(c * t))) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (by linarith : -(c - 1) < 0) 0).sub
    (integrableOn_exp_mul_Ioi (by linarith : -(c + 1) < 0) 0)).congr_fun
    (fun _ _ ↦ two_mul_sinh_mul_exp_neg.symm) measurableSet_Ioi

private lemma integral_two_mul_sinh_mul_exp_neg {c : ℝ} (hc : 1 < c) :
    ∫ t in Ioi (0 : ℝ), 2 * Real.sinh t * Real.exp (-(c * t)) = 2 / (c ^ 2 - 1) := by
  have h1 := integrableOn_exp_mul_Ioi (by linarith : -(c - 1) < 0) 0
  have h2 := integrableOn_exp_mul_Ioi (by linarith : -(c + 1) < 0) 0
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ two_mul_sinh_mul_exp_neg,
    integral_sub h1 h2, integral_exp_mul_Ioi (by linarith) 0, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [show c - 1 ≠ 0 by linarith, show c + 1 ≠ 0 by linarith,
    show c ^ 2 - 1 ≠ 0 by nlinarith]
  ring

private lemma continuous_eval_U_cosh (n : ℕ) :
    Continuous (fun t : ℝ ↦ (U ℝ n).eval (Real.cosh t)) := by
  have heq : (fun t : ℝ ↦ (U ℝ n).eval (Real.cosh t)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), Real.exp (((n : ℝ) - 2 * (k : ℝ)) * t) :=
    _root_.funext fun t ↦ U_real_cosh_eq_sum_exp n t
  rw [heq]; exact continuous_sum_finset _ fun _ _ ↦ by fun_prop

private lemma integrableOn_sinh_mul_eval_U_cosh_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : 1 / (n : ℝ) < α) :
    IntegrableOn (fun t : ℝ ↦ Real.sinh t * ((U ℝ n).eval (Real.cosh t)) ^ (-α)) (Ioi 0) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 1 < (n : ℝ) * α := by have := (div_lt_iff₀ hn_pos).mp hα; linarith
  have hα_pos : 0 < α := lt_trans (by positivity) hα
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.sinh t * Real.exp (-((n : ℝ) * α * t))) (Ioi 0) := by
    have h : IntegrableOn
        (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (2 * Real.sinh t * Real.exp (-((n : ℝ) * α * t)))) (Ioi 0) :=
      (integrableOn_two_mul_sinh_mul_exp_neg hc).const_mul (2 : ℝ)⁻¹
    exact h.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.sinh t * ((U ℝ n).eval (Real.cosh t)) ^ (-α)) (Ioi 0) :=
    Real.continuous_sinh.continuousOn.mul <|
      (continuous_eval_U_cosh n).continuousOn.rpow_const fun _ ht ↦
        Or.inl (lt_trans (Real.exp_pos _) (U_real_cosh_bounds hn ht).1).ne'
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hU_gt := (U_real_cosh_bounds hn ht).1
  have hU_pos : 0 < (U ℝ n).eval (Real.cosh t) := lt_trans (Real.exp_pos _) hU_gt
  rw [Real.norm_of_nonneg (mul_nonneg hsinh.le (Real.rpow_nonneg hU_pos.le _))]
  refine mul_le_mul_of_nonneg_left ?_ hsinh.le
  calc ((U ℝ n).eval (Real.cosh t)) ^ (-α)
      ≤ (Real.exp ((n : ℝ) * t)) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hU_gt.le (by linarith)
    _ = Real.exp (-((n : ℝ) * α * t)) := by rw [← Real.exp_mul]; congr 1; ring

private lemma integrableOn_Ioi_one_eval_U_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : 1 / (n : ℝ) < α) : IntegrableOn (fun x : ℝ ↦ ((U ℝ n).eval x) ^ (-α)) (Ioi 1) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_cosh t).hasDerivWithinAt) injOn_cosh_Ioi
    (fun x : ℝ ↦ ((U ℝ n).eval x) ^ (-α))
  rw [image_cosh_Ioi] at h
  exact h.mpr ((integrableOn_sinh_mul_eval_U_cosh_rpow hn hα).congr_fun
    (fun _ ht ↦ by rw [smul_eq_mul, abs_of_pos (Real.sinh_pos_iff.mpr ht)]) measurableSet_Ioi)

private lemma integral_Ioi_one_eval_U_rpow_eq_cosh (n : ℕ) (β : ℝ) :
    ∫ x in Ioi (1 : ℝ), ((U ℝ n).eval x) ^ β =
      ∫ t in Ioi (0 : ℝ), Real.sinh t * ((U ℝ n).eval (Real.cosh t)) ^ β := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_cosh t).hasDerivWithinAt) injOn_cosh_Ioi
    (fun x : ℝ ↦ ((U ℝ n).eval x) ^ β)
  rw [image_cosh_Ioi] at h; rw [h]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ by
    rw [smul_eq_mul, abs_of_pos (Real.sinh_pos_iff.mpr ht)]

private lemma tail_integral_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 / (n : ℝ) < α) :
    2 / ((n : ℝ) ^ 2 * α ^ 2 - 1) * ((n : ℝ) + 1) ^ (-α) <
      2 * ∫ x in Ioi (1 : ℝ), ((U ℝ n).eval x) ^ (-α) ∧
    2 * ∫ x in Ioi (1 : ℝ), ((U ℝ n).eval x) ^ (-α) <
      2 / ((n : ℝ) ^ 2 * α ^ 2 - 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := (n : ℝ) * α
  have hc : 1 < c := by have := (div_lt_iff₀ hn_pos).mp hα; dsimp [c]; linarith
  have hα_pos : 0 < α := lt_trans (by positivity) hα
  have hc_sq : c ^ 2 = (n : ℝ) ^ 2 * α ^ 2 := by dsimp [c]; ring
  rw [integral_Ioi_one_eval_U_rpow_eq_cosh n (-α), ← integral_const_mul]
  have hint_mid : IntegrableOn
      (fun t : ℝ ↦ 2 * (Real.sinh t * ((U ℝ n).eval (Real.cosh t)) ^ (-α))) (Ioi 0) :=
    (integrableOn_sinh_mul_eval_U_cosh_rpow hn hα).const_mul 2
  have hint_hi := integrableOn_two_mul_sinh_mul_exp_neg hc
  have hint_lo := hint_hi.mul_const (((n : ℝ) + 1) ^ (-α))
  have hvol : 0 < volume (Ioi (0 : ℝ)) := by simp [Real.volume_Ioi]
  constructor
  · rw [← hc_sq, ← integral_two_mul_sinh_mul_exp_neg hc, ← integral_mul_const]
    refine strictIntegral_lt_of_forall_lt measurableSet_Ioi hvol hint_lo hint_mid fun t ht ↦ ?_
    have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    obtain ⟨hU_gt, hU_lt⟩ := U_real_cosh_bounds hn ht
    have hpow_lt := Real.rpow_lt_rpow_of_neg (lt_trans (Real.exp_pos _) hU_gt) hU_lt
      (by linarith : -α < 0)
    have hpow_eq : (((n : ℝ) + 1) * Real.exp ((n : ℝ) * t)) ^ (-α) =
        Real.exp (-(c * t)) * ((n : ℝ) + 1) ^ (-α) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        show (n : ℝ) * t * -α = -(c * t) by dsimp [c]; ring, mul_comm]
    rw [hpow_eq] at hpow_lt; nlinarith
  · rw [← hc_sq, ← integral_two_mul_sinh_mul_exp_neg hc]
    refine strictIntegral_lt_of_forall_lt measurableSet_Ioi hvol hint_mid hint_hi fun t ht ↦ ?_
    have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hpow_lt := Real.rpow_lt_rpow_of_neg (Real.exp_pos _) (U_real_cosh_bounds hn ht).1
      (by linarith : -α < 0)
    have hpow_eq : (Real.exp ((n : ℝ) * t)) ^ (-α) = Real.exp (-(c * t)) := by
      rw [← Real.exp_mul]; congr 1; dsimp [c]; ring
    rw [hpow_eq] at hpow_lt; nlinarith

private lemma injOn_exp_neg_Ioi : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)

private lemma image_exp_neg_Ioi : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext v; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨t, ht, htv⟩ ↦ htv ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨hv0, hv1⟩ ↦ ⟨-Real.log v, by have := Real.log_neg hv0 hv1; linarith,
      by rw [neg_neg, Real.exp_log hv0]⟩⟩

/-- Folded rational-power identity for the exterior integral of $U_n(x)^{-2/n}$: for `1 ≤ n`,
$$2 \int_1^{+\infty} U_n(x)^{-2/n} \, dx =
\int_0^1 (1 - v^2) \left(\sum_{k=0}^n v^{2k}\right)^{-2/n} dv.$$ -/
theorem integral_Ioi_one_eval_U_rpow_eq {n : ℕ} (hn : 1 ≤ n) :
    2 * ∫ x in Set.Ioi 1, ((Polynomial.Chebyshev.U ℝ n).eval x) ^ (-(2 : ℝ) / n) =
      ∫ v in (0 : ℝ)..1,
        (1 - v ^ 2) * (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [integral_Ioi_one_eval_U_rpow_eq_cosh n (-(2 : ℝ) / n), ← integral_const_mul]
  let g : ℝ → ℝ := fun v ↦
    (1 - v ^ 2) * (∑ k ∈ Finset.range (n + 1), v ^ (2 * k)) ^ (-(2 : ℝ) / n)
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) (Ioi 0) t := fun t _ ↦ by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).hasDerivWithinAt (s := Ioi 0)
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd injOn_exp_neg_Ioi g
  rw [image_exp_neg_Ioi, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_eq_mul, mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]; dsimp only [g]
  have hsum_eq : (U ℝ n).eval (Real.cosh t) =
      Real.exp ((n : ℝ) * t) * ∑ k ∈ Finset.range (n + 1), (Real.exp (-t)) ^ (2 * k) := by
    rw [U_real_cosh_eq_sum_exp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1), (Real.exp (-t)) ^ (2 * k) :=
    Finset.sum_pos (fun _ _ ↦ pow_pos (Real.exp_pos _) _)
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  have hrpow : ((U ℝ n).eval (Real.cosh t)) ^ (-(2 : ℝ) / n) =
      Real.exp (-2 * t) *
        (∑ k ∈ Finset.range (n + 1), (Real.exp (-t)) ^ (2 * k)) ^ (-(2 : ℝ) / n) := by
    rw [hsum_eq, Real.mul_rpow (Real.exp_pos _).le hsum_pos.le, ← Real.exp_mul]
    congr 2; field_simp [hn0]
  have hsinh_exp : 2 * Real.sinh t * Real.exp (-2 * t) =
      Real.exp (-t) * (1 - (Real.exp (-t)) ^ 2) := by
    rw [Real.sinh_eq]
    have e1 : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-t) * Real.exp (-2 * t) = Real.exp (-t) * (Real.exp (-t)) ^ 2 := by
      rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith
  rw [hrpow]
  calc 2 * (Real.sinh t * (Real.exp (-2 * t) *
        (∑ k ∈ Finset.range (n + 1), (Real.exp (-t)) ^ (2 * k)) ^ (-(2 : ℝ) / n)))
      = (2 * Real.sinh t * Real.exp (-2 * t)) *
          (∑ k ∈ Finset.range (n + 1), (Real.exp (-t)) ^ (2 * k)) ^ (-(2 : ℝ) / n) := by ring
    _ = Real.exp (-t) * ((1 - (Real.exp (-t)) ^ 2) *
          (∑ k ∈ Finset.range (n + 1), (Real.exp (-t)) ^ (2 * k)) ^ (-(2 : ℝ) / n)) := by
        rw [hsinh_exp]; ring

/-! ### Section 3: Trigonometric Core Folding on `[0, 1]` and Full-Line Beta Bounds -/

private noncomputable def foldedAngle (k : ℕ) (s : ℝ) : ℝ :=
  if Even k then ((k / 2 : ℕ) : ℝ) * Real.pi + s else ((k / 2 + 1 : ℕ) : ℝ) * Real.pi - s

private lemma continuous_foldedAngle (k : ℕ) : Continuous (foldedAngle k) := by
  unfold foldedAngle; split_ifs <;> fun_prop

private lemma odd_div_two_add_one_mul_pi {k : ℕ} (hev : ¬ Even k) :
    ((k / 2 + 1 : ℕ) : ℝ) * Real.pi = ((k : ℝ) + 1) * (Real.pi / 2) := by
  have hodd : 2 * (k / 2 + 1) = k + 1 := by rw [Nat.even_iff] at hev; omega
  have hcast : (2 : ℝ) * ((k / 2 + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hodd
  linear_combination (Real.pi / 2) * hcast

private lemma abs_sin_foldedAngle (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (Real.pi / 2)) :
    |Real.sin (foldedAngle k s)| = Real.sin s := by
  have hsin_nn : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  dsimp only [foldedAngle]; split_ifs with hk
  · rw [add_comm, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hsin_nn]
  · rw [Real.sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hsin_nn]

private lemma foldedAngle_mem_Ioo {n k : ℕ} (hk : k < n + 1) {s : ℝ}
    (hs : s ∈ Ioo 0 (Real.pi / 2)) :
    foldedAngle k s ∈ Ioo 0 (((n : ℝ) + 1) * Real.pi / 2) := by
  dsimp only [foldedAngle]; split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    rw [show m + m = 2 * m by ring, Nat.mul_div_right m two_pos]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) * Real.pi := by positivity
    have hle : (2 * (m : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * m + 1 ≤ n + 1)
    exact ⟨by linarith [hs.1], by nlinarith [hs.2, Real.pi_pos]⟩
  · rw [odd_div_two_add_one_mul_pi hev]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hk
    exact ⟨by nlinarith [hs.2, Real.pi_pos], by nlinarith [hs.1, Real.pi_pos]⟩

private lemma foldedAngle_mem_Icc {n k : ℕ} (hk : k < n + 1) {s : ℝ}
    (hs : s ∈ Icc 0 (Real.pi / 2)) :
    foldedAngle k s ∈ Icc 0 (((n : ℝ) + 1) * Real.pi / 2) := by
  have hcl : s ∈ closure (Ioo 0 (Real.pi / 2)) := by
    rwa [closure_Ioo (by positivity : (0 : ℝ) ≠ Real.pi / 2)]
  have himg : foldedAngle k s ∈ closure (foldedAngle k '' Ioo 0 (Real.pi / 2)) :=
    image_closure_subset_closure_image (continuous_foldedAngle k)
      (mem_image_of_mem (foldedAngle k) hcl)
  have hsub : foldedAngle k '' Ioo 0 (Real.pi / 2) ⊆ Icc 0 (((n : ℝ) + 1) * Real.pi / 2) :=
    image_subset_iff.mpr fun _ ht ↦ Ioo_subset_Icc_self (foldedAngle_mem_Ioo hk ht)
  exact isClosed_Icc.closure_subset_iff.mpr hsub himg

private lemma intervalIntegrable_and_integral_folded (n : ℕ) (G F : ℝ → ℝ)
    (hG : IntervalIntegrable (fun s : ℝ ↦ G (Real.sin s)) volume 0 (Real.pi / 2))
    (hF : ContinuousOn F (Icc 0 (((n : ℝ) + 1) * Real.pi / 2))) :
    IntervalIntegrable (fun θ : ℝ ↦ G |Real.sin θ| * F θ) volume
        0 (((n : ℝ) + 1) * Real.pi / 2) ∧
      (∫ θ in (0 : ℝ)..(((n : ℝ) + 1) * Real.pi / 2), G |Real.sin θ| * F θ) =
        ∫ s in (0 : ℝ)..(Real.pi / 2), G (Real.sin s) *
          ∑ k ∈ Finset.range (n + 1), F (foldedAngle k s) := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * (Real.pi / 2)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a (n + 1) = ((n : ℝ) + 1) * Real.pi / 2 := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hFoldCont : ∀ k < n + 1, ContinuousOn (fun s ↦ F (foldedAngle k s)) (uIcc 0 (Real.pi / 2)) :=
    fun k hk ↦ by
      rw [uIcc_of_le (by positivity)]
      exact hF.comp (continuous_foldedAngle k).continuousOn fun _ hs ↦ foldedAngle_mem_Icc hk hs
  have hpiece : ∀ k < n + 1,
      IntervalIntegrable (fun θ : ℝ ↦ G |Real.sin θ| * F θ) volume (a k) (a (k + 1)) ∧
        (∫ θ in (a k)..(a (k + 1)), G |Real.sin θ| * F θ) =
          ∫ s in (0 : ℝ)..(Real.pi / 2), G (Real.sin s) * F (foldedAngle k s) := by
    intro k hk
    have hprod_int := hG.mul_continuousOn (hFoldCont k hk)
    by_cases hev : Even k
    · set c : ℝ := ((k / 2 : ℕ) : ℝ) * Real.pi
      have hc0 : a k = c + 0 := by
        obtain ⟨m, rfl⟩ := hev
        simp only [a, c, show m + m = 2 * m by ring, Nat.mul_div_right m two_pos, Nat.cast_mul,
          Nat.cast_ofNat]; ring
      have hc1 : a (k + 1) = c + Real.pi / 2 := by
        rw [show a (k + 1) = a k + Real.pi / 2 by simp only [a, Nat.cast_add, Nat.cast_one]; ring,
          hc0]; ring
      have hcongr : EqOn (fun s : ℝ ↦ G |Real.sin (c + s)| * F (c + s))
          (fun s : ℝ ↦ G (Real.sin s) * F (foldedAngle k s)) (uIcc 0 (Real.pi / 2)) := fun s hs ↦ by
        rw [uIcc_of_le (by positivity)] at hs
        have hfa : foldedAngle k s = c + s := by simp [foldedAngle, hev, c]
        dsimp only; rw [← hfa, abs_sin_foldedAngle k hs]
      have hint_shift := hprod_int.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc
        fun s hs ↦ (hcongr (uIoc_subset_uIcc hs)).symm)
      have hint_k : IntervalIntegrable
          (fun θ : ℝ ↦ G |Real.sin θ| * F θ) volume (a k) (a (k + 1)) := by
        have h := hint_shift.comp_add_right (-c)
        have h_eq : (fun x : ℝ ↦ G |Real.sin (c + (x + -c))| * F (c + (x + -c))) =
            fun θ : ℝ ↦ G |Real.sin θ| * F θ := by
          ext θ
          have hθ : c + (θ + -c) = θ := by ring
          rw [hθ]
        rwa [h_eq, show (0 : ℝ) - -c = a k by rw [hc0]; ring,
          show Real.pi / 2 - -c = a (k + 1) by rw [hc1]; ring] at h
      exact ⟨hint_k, by
        rw [hc0, hc1, ← intervalIntegral.integral_comp_add_left]
        exact intervalIntegral.integral_congr hcongr⟩
    · set c : ℝ := ((k / 2 + 1 : ℕ) : ℝ) * Real.pi
      have hc_eq : c = ((k : ℝ) + 1) * (Real.pi / 2) := odd_div_two_add_one_mul_pi hev
      have hc0 : a k = c - Real.pi / 2 := by simp only [a, hc_eq]; ring
      have hc1 : a (k + 1) = c - 0 := by simp only [a, hc_eq, Nat.cast_add, Nat.cast_one]; ring
      have hcongr : EqOn (fun s : ℝ ↦ G |Real.sin (c - s)| * F (c - s))
          (fun s : ℝ ↦ G (Real.sin s) * F (foldedAngle k s)) (uIcc 0 (Real.pi / 2)) := fun s hs ↦ by
        rw [uIcc_of_le (by positivity)] at hs
        have hfa : foldedAngle k s = c - s := by simp [foldedAngle, hev, c]
        dsimp only; rw [← hfa, abs_sin_foldedAngle k hs]
      have hint_shift := hprod_int.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc
        fun s hs ↦ (hcongr (uIoc_subset_uIcc hs)).symm)
      have hint_k : IntervalIntegrable
          (fun θ : ℝ ↦ G |Real.sin θ| * F θ) volume (a k) (a (k + 1)) := by
        have h := (hint_shift.comp_sub_left c).symm
        have h_eq : (fun x : ℝ ↦ G |Real.sin (c - (c - x))| * F (c - (c - x))) =
            fun θ : ℝ ↦ G |Real.sin θ| * F θ := by
          ext θ
          have hθ : c - (c - θ) = θ := by ring
          rw [hθ]
        rwa [h_eq, ← hc0, ← hc1] at h
      exact ⟨hint_k, by
        rw [hc0, hc1, ← intervalIntegral.integral_comp_sub_left]
        exact intervalIntegral.integral_congr hcongr⟩
  have hint_all := IntervalIntegrable.trans_iterate_Ico (Nat.zero_le (n + 1))
    fun k hk ↦ (hpiece k hk.2).1
  refine ⟨by rwa [ha0, haN] at hint_all, ?_⟩
  conv_lhs =>
    rw [← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ (hpiece k hk).1]
  rw [Finset.sum_congr rfl fun k hk ↦ (hpiece k (Finset.mem_range.mp hk)).2,
    ← intervalIntegral.integral_finsetSum
      (fun k hk ↦ hG.mul_continuousOn (hFoldCont k (Finset.mem_range.mp hk)))]
  exact intervalIntegral.integral_congr fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma hasDerivWithinAt_cos_div (N θ : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.cos (t / N)) (-Real.sin (θ / N) / N)
      (Ioo 0 (N * Real.pi / 2)) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / N) (1 / N) θ := by
    simpa using (hasDerivAt_id θ).div_const N
  have hcomp := (Real.hasDerivAt_cos (θ / N)).comp θ hlin
  simpa [Function.comp_def, div_eq_mul_inv] using
    hcomp.hasDerivWithinAt (s := Ioo 0 (N * Real.pi / 2))

private lemma injOn_cos_div_Ioo {N : ℝ} (hN : 0 < N) :
    InjOn (fun t : ℝ ↦ Real.cos (t / N)) (Ioo 0 (N * Real.pi / 2)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hlt₁ : θ₁ / N < Real.pi / 2 := (div_lt_iff₀ hN).mpr (by linarith [h₁.2])
  have hlt₂ : θ₂ / N < Real.pi / 2 := (div_lt_iff₀ hN).mpr (by linarith [h₂.2])
  exact (div_left_inj₀ hN.ne').mp <| Real.injOn_cos
    ⟨(div_pos h₁.1 hN).le, le_trans hlt₁.le (by linarith [Real.pi_pos])⟩
    ⟨(div_pos h₂.1 hN).le, le_trans hlt₂.le (by linarith [Real.pi_pos])⟩ heq

private lemma image_cos_div_Ioo {N : ℝ} (hN : 0 < N) :
    (fun t : ℝ ↦ Real.cos (t / N)) '' Ioo 0 (N * Real.pi / 2) = Ioo (0 : ℝ) 1 := by
  ext x; simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have hu0 : 0 < θ / N := div_pos h0 hN
    have hu1 : θ / N < Real.pi / 2 := (div_lt_iff₀ hN).mpr (by linarith)
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu0, Real.pi_pos], hu1⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
    exact ⟨hcos, by nlinarith [Real.sin_sq_add_cos_sq (θ / N), sq_pos_of_pos hsin]⟩
  · rintro ⟨hx0, hx1⟩
    have harc : Real.arccos x < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hx0
    exact ⟨N * Real.arccos x, ⟨mul_pos hN (Real.arccos_pos.mpr hx1), by nlinarith⟩,
      by rw [mul_div_cancel_left₀ _ hN.ne', Real.cos_arccos (by linarith) hx1.le]⟩

private lemma cos_div_subst_pointwise (n : ℕ) {α θ : ℝ}
    (hθ : θ ∈ Ioo 0 (((n : ℝ) + 1) * Real.pi / 2)) :
    |-Real.sin (θ / ((n : ℝ) + 1)) / ((n : ℝ) + 1)| •
        |(U ℝ n).eval (Real.cos (θ / ((n : ℝ) + 1)))| ^ (-α) =
      (1 / ((n : ℝ) + 1)) *
        (|Real.sin θ| ^ (-α) * (Real.sin (θ / ((n : ℝ) + 1))) ^ (1 + α)) := by
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hu0 : 0 < θ / N := div_pos hθ.1 hN
  have hu1 : θ / N < Real.pi / 2 := (div_lt_iff₀ hN).mpr (by linarith [hθ.2])
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have hU_eq : (U ℝ n).eval (Real.cos (θ / N)) = Real.sin θ / Real.sin (θ / N) := by
    apply eq_div_of_mul_eq hsin_pos.ne'
    have h := U_real_cos (θ / N) n
    rw [Int.cast_natCast, show ((n : ℝ) + 1) * (θ / N) = θ from mul_div_cancel₀ θ hN.ne'] at h
    exact h
  rw [smul_eq_mul, neg_div, abs_neg, abs_of_pos (div_pos hsin_pos hN), hU_eq, abs_div,
    abs_of_pos hsin_pos, Real.div_rpow (abs_nonneg _) hsin_pos.le,
    div_eq_mul_inv (|Real.sin θ| ^ (-α)), Real.rpow_neg hsin_pos.le, inv_inv]
  have hpow_comb : Real.sin (θ / N) * (Real.sin (θ / N)) ^ α = (Real.sin (θ / N)) ^ (1 + α) :=
    calc Real.sin (θ / N) * (Real.sin (θ / N)) ^ α
        = (Real.sin (θ / N)) ^ (1 : ℝ) * (Real.sin (θ / N)) ^ α := by rw [Real.rpow_one]
      _ = (Real.sin (θ / N)) ^ (1 + α) := (Real.rpow_add hsin_pos 1 α).symm
  calc Real.sin (θ / N) / N * (|Real.sin θ| ^ (-α) * (Real.sin (θ / N)) ^ α)
      = (1 / N) * (|Real.sin θ| ^ (-α) * (Real.sin (θ / N) * (Real.sin (θ / N)) ^ α)) := by ring
    _ = (1 / N) * (|Real.sin θ| ^ (-α) * (Real.sin (θ / N)) ^ (1 + α)) := by rw [hpow_comb]

private lemma intervalIntegrable_sin_rpow_neg {α : ℝ} (h1 : α < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sin s) ^ (-α)) volume 0 (Real.pi / 2) := by
  have h := Real.intervalIntegrable_sin_rpow_mul_cos_rpow
    (x := (1 - α) / 2) (y := 1 / 2) (by linarith) (by norm_num)
  simpa [show 2 * ((1 - α) / 2) - 1 = -α by ring, show 2 * ((1 : ℝ) / 2) - 1 = 0 by norm_num]
    using h

private lemma continuousOn_sin_div_rpow (n : ℕ) {α : ℝ} (h0 : -1 ≤ α) :
    ContinuousOn (fun θ : ℝ ↦ (Real.sin (θ / ((n : ℝ) + 1))) ^ (1 + α))
      (Icc 0 (((n : ℝ) + 1) * Real.pi / 2)) :=
  ((Real.continuous_sin.comp (continuous_id.div_const _)).rpow_const
    fun _ ↦ Or.inr (by linarith)).continuousOn

private lemma intervalIntegrable_zero_one_abs_eval_U_rpow (n : ℕ) {α : ℝ}
    (h0 : -1 ≤ α) (h1 : α < 1) :
    IntervalIntegrable (fun x : ℝ ↦ |(U ℝ n).eval x| ^ (-α)) volume 0 1 := by
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  obtain ⟨hint_θ, _⟩ := intervalIntegrable_and_integral_folded n
    (fun y ↦ y ^ (-α)) (fun θ ↦ (Real.sin (θ / N)) ^ (1 + α))
    (intervalIntegrable_sin_rpow_neg h1) (continuousOn_sin_div_rpow (α := α) n h0)
  have hint_Ioo : IntegrableOn
      (fun θ : ℝ ↦ |Real.sin θ| ^ (-α) * (Real.sin (θ / N)) ^ (1 + α))
      (Ioo 0 (N * Real.pi / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp hint_θ
  have hscaled : IntegrableOn
      (fun θ : ℝ ↦ (1 / N) * (|Real.sin θ| ^ (-α) * (Real.sin (θ / N)) ^ (1 + α)))
      (Ioo 0 (N * Real.pi / 2)) := hint_Ioo.const_mul (1 / N)
  have hsub := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ hasDerivWithinAt_cos_div N θ) (injOn_cos_div_Ioo hN)
    (fun x : ℝ ↦ |(U ℝ n).eval x| ^ (-α))
  rw [image_cos_div_Ioo hN] at hsub
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr <|
    hsub.mpr (hscaled.congr_fun (fun _ hθ ↦ (cos_div_subst_pointwise n hθ).symm) measurableSet_Ioo)

/-- Folded trigonometric integral representation of $2 \int_0^1 |U_n(x)|^{-\alpha} dx$: for `1 ≤ n`
and `0 < α < 1`, folding the cosine-angle domain `[0, (n + 1) π / 2]` across subintervals of length
`π / 2` isolates the `(sin s) ^ (-α)` kernel against a smooth positive trigonometric sum. -/
theorem integral_Icc_zero_one_abs_eval_U_rpow_eq {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    2 * ∫ x in (0 : ℝ)..1, |(Polynomial.Chebyshev.U ℝ n).eval x| ^ (-α) =
      (2 / ((n : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
        (Real.sin s) ^ (-α) * ∑ k ∈ Finset.range (n + 1),
          (Real.sin ((if Even k then ((k / 2 : ℕ) : ℝ) * Real.pi + s
            else ((k / 2 + 1 : ℕ) : ℝ) * Real.pi - s) / ((n : ℝ) + 1))) ^ (1 + α) := by
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := add_pos (Nat.cast_pos.mpr hn) one_pos
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ hasDerivWithinAt_cos_div N θ) (injOn_cos_div_Ioo hN)
    (fun x : ℝ ↦ |(U ℝ n).eval x| ^ (-α))
  rw [image_cos_div_Ioo hN, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioo (fun _ hθ ↦ cos_div_subst_pointwise n hθ),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ N * Real.pi / 2)] at hsub
  obtain ⟨_, hfold⟩ := intervalIntegrable_and_integral_folded n
    (fun y ↦ y ^ (-α)) (fun θ ↦ (Real.sin (θ / N)) ^ (1 + α))
    (intervalIntegrable_sin_rpow_neg h1) (continuousOn_sin_div_rpow (α := α) n (by linarith))
  rw [hsub, hfold]; simp only [foldedAngle, N]; ring

private lemma core_integral_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ProbabilityTheory.beta ((2 + α) / 2) (1 / 2) <
      2 * ∫ x in (0 : ℝ)..1, |(U ℝ n).eval x| ^ (-α) ∧
    2 * ∫ x in (0 : ℝ)..1, |(U ℝ n).eval x| ^ (-α) <
      ProbabilityTheory.beta ((2 + α) / 2) (1 / 2) +
        ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi := by
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  let S : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range (n + 1),
    (Real.sin (foldedAngle k s / N)) ^ (1 + α)
  have hS_cont : Continuous S := continuous_sum_finset _ fun k _ ↦
    (Real.continuous_sin.comp ((continuous_foldedAngle k).div_const N)).rpow_const
      fun _ ↦ Or.inr (by linarith)
  obtain ⟨_, hfold_one⟩ := intervalIntegrable_and_integral_folded n
    (fun _ ↦ (1 : ℝ)) (fun θ ↦ (Real.sin (θ / N)) ^ (1 + α))
    intervalIntegrable_const (continuousOn_sin_div_rpow (α := α) n (by linarith))
  have hbeta_main : (2 / N) * (∫ s in (0 : ℝ)..(Real.pi / 2), S s) =
      ProbabilityTheory.beta ((2 + α) / 2) (1 / 2) := by
    have h1_fold : (∫ θ in (0 : ℝ)..(N * Real.pi / 2), (Real.sin (θ / N)) ^ (1 + α)) =
        ∫ s in (0 : ℝ)..(Real.pi / 2), S s := by simpa [S, N] using hfold_one
    have hscale : (∫ θ in (0 : ℝ)..(N * Real.pi / 2), (Real.sin (θ / N)) ^ (1 + α)) =
        N * ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u) ^ (1 + α) := by
      have h := intervalIntegral.integral_comp_div (f := fun u : ℝ ↦ (Real.sin u) ^ (1 + α))
        (a := 0) (b := N * Real.pi / 2) hN.ne'
      simpa [show N * Real.pi / 2 / N = Real.pi / 2 by field_simp [hN.ne'], smul_eq_mul] using h
    rw [← h1_fold, hscale,
      show 2 / N * (N * ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u) ^ (1 + α)) =
        2 * ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.sin u) ^ (1 + α) by field_simp [hN.ne']]
    exact Real.two_mul_integral_sin_rpow_one_add (by linarith)
  have hC2_eq : 2 * ∫ x in (0 : ℝ)..1, |(U ℝ n).eval x| ^ (-α) =
      (2 / N) * ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.sin s) ^ (-α) * S s := by
    simpa [N, S, foldedAngle] using integral_Icc_zero_one_abs_eval_U_rpow_eq hn h0 h1
  have hint_sin := intervalIntegrable_sin_rpow_neg h1
  have hint_sinS := hint_sin.mul_continuousOn hS_cont.continuousOn
  have hint_S : IntervalIntegrable S volume 0 (Real.pi / 2) :=
    hS_cont.intervalIntegrable 0 (Real.pi / 2)
  have hdiff_eq : (2 * ∫ x in (0 : ℝ)..1, |(U ℝ n).eval x| ^ (-α)) -
      ProbabilityTheory.beta ((2 + α) / 2) (1 / 2) =
      (2 / N) * ∫ s in Ioo (0 : ℝ) (Real.pi / 2), ((Real.sin s) ^ (-α) - 1) * S s := by
    rw [hC2_eq, ← hbeta_main, ← mul_sub, ← intervalIntegral.integral_sub hint_sinS hint_S,
      intervalIntegral.integral_of_le (by positivity), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact congrArg ((2 / N) * ·) (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring)
  have hS_bounds : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < S s ∧ S s < N := fun s hs ↦ by
    have hterm : ∀ k ∈ Finset.range (n + 1),
        0 < (Real.sin (foldedAngle k s / N)) ^ (1 + α) ∧
          (Real.sin (foldedAngle k s / N)) ^ (1 + α) < 1 := fun k hk ↦ by
      have hfa := foldedAngle_mem_Ioo (Finset.mem_range.mp hk) hs
      have hu0 : 0 < foldedAngle k s / N := div_pos hfa.1 hN
      have hu1 : foldedAngle k s / N < Real.pi / 2 := (div_lt_iff₀ hN).mpr (by linarith [hfa.2])
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
      have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu0, Real.pi_pos], hu1⟩
      have hsin_lt : Real.sin (foldedAngle k s / N) < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (foldedAngle k s / N), sq_pos_of_pos hcos_pos]
      exact ⟨Real.rpow_pos_of_pos hsin_pos _, Real.rpow_lt_one hsin_pos.le hsin_lt (by linarith)⟩
    have hne := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)
    refine ⟨Finset.sum_pos (fun k hk ↦ (hterm k hk).1) hne, ?_⟩
    simpa [N] using Finset.sum_lt_sum_of_nonempty hne fun k hk ↦ (hterm k hk).2
  have hsin_gt_one : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < (Real.sin s) ^ (-α) - 1 := fun s hs ↦ by
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hsin_lt : Real.sin s < 1 := by nlinarith [Real.sin_sq_add_cos_sq s, sq_pos_of_pos hcos_pos]
    have hgt := Real.rpow_lt_rpow_of_neg hsin_pos hsin_lt (by linarith : -α < 0)
    rw [Real.one_rpow] at hgt; linarith
  have hvol_Ioo : 0 < volume (Ioo (0 : ℝ) (Real.pi / 2)) := by simp [Real.volume_Ioo, Real.pi_pos]
  have hint_eps : IntegrableOn
      (fun s : ℝ ↦ ((Real.sin s) ^ (-α) - 1) * S s) (Ioo 0 (Real.pi / 2)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp (hint_sinS.sub hint_S))
      |>.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioo
  have hint_cap : IntegrableOn
      (fun s : ℝ ↦ ((Real.sin s) ^ (-α) - 1) * N) (Ioo 0 (Real.pi / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
      ((hint_sin.sub intervalIntegrable_const).mul_const N)
  constructor
  · have hpos_int : 0 < ∫ s in Ioo (0 : ℝ) (Real.pi / 2), ((Real.sin s) ^ (-α) - 1) * S s := by
      simpa using strictIntegral_lt_of_forall_lt measurableSet_Ioo hvol_Ioo integrableOn_zero
        hint_eps fun s hs ↦ mul_pos (hsin_gt_one s hs) (hS_bounds s hs).1
    linarith [hdiff_eq, mul_pos (div_pos two_pos hN) hpos_int]
  · have hlt_int := strictIntegral_lt_of_forall_lt measurableSet_Ioo hvol_Ioo hint_eps hint_cap
      fun s hs ↦ mul_lt_mul_of_pos_left (hS_bounds s hs).2 (hsin_gt_one s hs)
    have hcap_val : (2 / N) * (∫ s in Ioo (0 : ℝ) (Real.pi / 2), ((Real.sin s) ^ (-α) - 1) * N) =
        ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi := by
      rw [integral_mul_const, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_sub hint_sin intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      have hcancel : (2 / N) *
          (((∫ s in (0 : ℝ)..(Real.pi / 2), (Real.sin s) ^ (-α)) - Real.pi / 2) * N) =
          2 * (∫ s in (0 : ℝ)..(Real.pi / 2), (Real.sin s) ^ (-α)) - Real.pi := by
        field_simp [hN.ne']
      rw [hcancel, Real.two_mul_integral_sin_rpow h1]
    have hlt_scaled := mul_lt_mul_of_pos_left hlt_int (div_pos two_pos hN)
    rw [hcap_val] at hlt_scaled; linarith [hdiff_eq]

private lemma abs_eval_U_neg (n : ℕ) (x : ℝ) : |(U ℝ n).eval (-x)| = |(U ℝ n).eval x| := by
  rw [U_eval_neg, Int.cast_negOnePow_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma abs_eval_U_abs (n : ℕ) (x : ℝ) : |(U ℝ n).eval (|x|)| = |(U ℝ n).eval x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, abs_eval_U_neg]

private lemma integrable_and_split_abs_eval_U_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα_lo : 1 / (n : ℝ) < α) (hα_hi : α < 1) :
    Integrable (fun x : ℝ ↦ |(U ℝ n).eval x| ^ (-α)) ∧
      (∫ x : ℝ, |(U ℝ n).eval x| ^ (-α)) =
        (2 * ∫ x in (0 : ℝ)..1, |(U ℝ n).eval x| ^ (-α)) +
          2 * ∫ x in Ioi (1 : ℝ), ((U ℝ n).eval x) ^ (-α) := by
  let f : ℝ → ℝ := fun x ↦ |(U ℝ n).eval x| ^ (-α)
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lo
  have hint_01 : IntegrableOn f (Ioc 0 1) :=
    (intervalIntegrable_zero_one_abs_eval_U_rpow n (by linarith) hα_hi).1
  have hint_1inf : IntegrableOn f (Ioi 1) :=
    (integrableOn_Ioi_one_eval_U_rpow hn hα_lo).congr_fun
      (fun x hx ↦ by dsimp [f]; rw [abs_of_pos (eval_U_pos_of_one_lt hn hx)]) measurableSet_Ioi
  have hIoi_eq : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hint_pos : IntegrableOn f (Ioi 0) := hIoi_eq ▸ hint_01.union hint_1inf
  have hint_neg : IntegrableOn f (Iic 0) := by
    let m : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), m.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact ((integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).mpr hint_pos).congr_fun
      (fun x _ ↦ by dsimp [f]; rw [abs_eval_U_neg]) measurableSet_Ici
  have hint_full : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]; exact hint_neg.union hint_pos
  refine ⟨hint_full, ?_⟩
  have heven : f = fun x ↦ f (|x|) := _root_.funext fun x ↦ by dsimp [f]; rw [abs_eval_U_abs]
  change (∫ x : ℝ, f x) = _
  conv_lhs => rw [heven]
  rw [integral_comp_abs, ← hIoi_eq,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_01 hint_1inf,
    ← intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ show f x = ((U ℝ n).eval x) ^ (-α) by
      dsimp [f]; rw [abs_of_pos (eval_U_pos_of_one_lt hn hx)]),
    mul_add]

/-- Full-line Lebesgue integrability of $x \mapsto |U_n(x)|^{-\alpha}$ for `3 ≤ n` and
`2 / n ≤ α < 1`. -/
theorem integrable_abs_eval_U_rpow_neg {n : ℕ} {α : ℝ} (hn : 3 ≤ n)
    (hα_lo : (2 : ℝ) / n ≤ α) (hα_hi : α < 1) :
    MeasureTheory.Integrable (fun x : ℝ ↦ |(Polynomial.Chebyshev.U ℝ n).eval x| ^ (-α)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1n : 1 / (n : ℝ) < α := lt_of_lt_of_le (div_lt_div_of_pos_right one_lt_two hn_pos) hα_lo
  exact (integrable_and_split_abs_eval_U_rpow hn1 h1n hα_hi).1

/-- Two-sided strict Beta-function bounds on $\int_{-\infty}^{+\infty} |U_n(x)|^{-\alpha} dx$ for
`3 ≤ n` and `2 / n ≤ α < 1`:
$$B\!\left(\frac{2 + \alpha}{2}, \frac{1}{2}\right) + \frac{2}{n^2 \alpha^2 - 1} (n + 1)^{-\alpha}
< \int_{-\infty}^{+\infty} |U_n(x)|^{-\alpha} dx <
B\!\left(\frac{2 + \alpha}{2}, \frac{1}{2}\right) + \frac{2}{n^2 \alpha^2 - 1} +
B\!\left(\frac{1 - \alpha}{2}, \frac{1}{2}\right) - \pi.$$ -/
theorem chebyshev2_integral_bounds {n : ℕ} {α : ℝ} (hn : 3 ≤ n)
    (hα_lo : (2 : ℝ) / n ≤ α) (hα_hi : α < 1) :
    ProbabilityTheory.beta ((2 + α) / 2) (1 / 2) +
        2 / ((n : ℝ) ^ 2 * α ^ 2 - 1) * ((n : ℝ) + 1) ^ (-α) <
      ∫ x : ℝ, |(Polynomial.Chebyshev.U ℝ n).eval x| ^ (-α) ∧
    ∫ x : ℝ, |(Polynomial.Chebyshev.U ℝ n).eval x| ^ (-α) <
      ProbabilityTheory.beta ((2 + α) / 2) (1 / 2) + 2 / ((n : ℝ) ^ 2 * α ^ 2 - 1) +
        ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - Real.pi := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1n : 1 / (n : ℝ) < α := lt_of_lt_of_le (div_lt_div_of_pos_right one_lt_two hn_pos) hα_lo
  have hα_pos : 0 < α := lt_trans (by positivity) h1n
  rw [(integrable_and_split_abs_eval_U_rpow hn1 h1n hα_hi).2]
  obtain ⟨htail_lo, htail_hi⟩ := tail_integral_bounds hn1 h1n
  obtain ⟨hcore_lo, hcore_hi⟩ := core_integral_bounds hn1 hα_pos hα_hi
  constructor <;> linarith

/-! ### Section 4: Fundamental Region Area Bounds, Asymptotic Limit, and `n = 3` Witnesses -/

/-- Sharp two-sided bounds on the planar Lebesgue area $A_{U_n}$ of the fundamental region
$|U_n(x, y)| \le 1$ of `chebyshevUForm n` for `3 ≤ n`. -/
theorem fundamentalRegionArea_chebyshevUForm_bounds {n : ℕ} (hn : 3 ≤ n) :
    8 / 3 + (ProbabilityTheory.beta (1 + (1 : ℝ) / n) (1 / 2) - 2) +
        2 / 3 * (((n : ℝ) + 1) ^ (-(2 : ℝ) / n) - 1) <
      fundamentalRegionArea (chebyshevUForm n) ∧
    fundamentalRegionArea (chebyshevUForm n) <
      8 / 3 + (ProbabilityTheory.beta (1 + (1 : ℝ) / n) (1 / 2) - 2) +
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) - Real.pi := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fundamentalRegionArea_eq_integral hn (isHomogeneous_chebyshevUForm n)
    (binaryFormClassicDiscr_chebyshevUForm_ne_zero (by omega))]
  have heq_int : (∫ x : ℝ, ‖(chebyshevUForm n).eval ![↑x, 1]‖ ^ (-(2 : ℝ) / n)) =
      ∫ x : ℝ, |(U ℝ n).eval x| ^ (-((2 : ℝ) / n)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [norm_eval_chebyshevUForm_ofReal_one, neg_div]
  rw [heq_int]
  obtain ⟨hlo, hhi⟩ := chebyshev2_integral_bounds hn le_rfl (by rw [div_lt_one hn_pos]; linarith)
  have hb1 : (2 + (2 : ℝ) / n) / 2 = 1 + (1 : ℝ) / n := by ring
  have hb2 : (1 - (2 : ℝ) / n) / 2 = 1 / 2 - (1 : ℝ) / n := by ring
  have hden : (n : ℝ) ^ 2 * ((2 : ℝ) / n) ^ 2 - 1 = 3 := by field_simp [hn_pos.ne']; norm_num
  have hp : ((n : ℝ) + 1) ^ (-((2 : ℝ) / n)) = ((n : ℝ) + 1) ^ (-(2 : ℝ) / n) := by
    congr 1; ring
  rw [hb1, hden, hp] at hlo
  rw [hb1, hb2, hden] at hhi
  constructor <;> linarith

private lemma continuousAt_beta_half {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t : ℝ ↦ ProbabilityTheory.beta t (1 / 2)) x := by
  have hΓx : ContinuousAt Real.Gamma x :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hΓsum : ContinuousAt (fun t : ℝ ↦ Real.Gamma (t + 1 / 2)) x :=
    ContinuousAt.comp (g := Real.Gamma)
      ((Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt)
      (continuous_add_const (1 / 2 : ℝ)).continuousAt
  exact (hΓx.mul continuousAt_const).div hΓsum (Real.Gamma_pos_of_pos (by linarith)).ne'

private lemma tendsto_add_one_rpow_neg_two_div :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(2 : ℝ) / n)) atTop (nhds 1) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hexp_arg : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) * (-(2 : ℝ) / n)) atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1) / (n : ℝ)) * (-(2 : ℝ)))
        atTop (nhds 0) := by simpa using hlog_div.mul_const (-(2 : ℝ))
    exact h.congr fun _ ↦ by ring
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log ((n : ℝ) + 1) * (-(2 : ℝ) / n)))
      atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  exact (Real.rpow_def_of_pos (by positivity) _).symm

/-- Asymptotic limit of the fundamental region area of `chebyshevUForm n`:
$\lim_{n \to \infty} A_{U_n} = 8 / 3$. -/
theorem tendsto_fundamentalRegionArea_chebyshevUForm :
    Filter.Tendsto (fun n : ℕ ↦ fundamentalRegionArea (chebyshevUForm n))
      Filter.atTop (nhds (8 / 3)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hbeta1 : Tendsto (fun n : ℕ ↦ ProbabilityTheory.beta (1 + (1 : ℝ) / n) (1 / 2))
      atTop (nhds 2) := by
    have harg : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / n) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    simpa only [Function.comp_def, ProbabilityTheory.beta_one_half] using
      (continuousAt_beta_half one_pos).tendsto.comp harg
  have hbeta2 : Tendsto (fun n : ℕ ↦ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2))
      atTop (nhds Real.pi) := by
    have harg : Tendsto (fun n : ℕ ↦ 1 / 2 - (1 : ℝ) / n) atTop (nhds (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub hinv
    simpa only [Function.comp_def, ProbabilityTheory.beta_half_half] using
      (continuousAt_beta_half (by norm_num)).tendsto.comp harg
  have hlo_lim : Tendsto (fun n : ℕ ↦
      8 / 3 + (ProbabilityTheory.beta (1 + (1 : ℝ) / n) (1 / 2) - 2) +
        2 / 3 * (((n : ℝ) + 1) ^ (-(2 : ℝ) / n) - 1)) atTop (nhds (8 / 3)) := by
    have h1 := (tendsto_const_nhds (x := (8 : ℝ) / 3)).add
      (hbeta1.sub (tendsto_const_nhds (x := (2 : ℝ))))
    have h2 := (tendsto_const_nhds (x := (2 : ℝ) / 3)).mul
      (tendsto_add_one_rpow_neg_two_div.sub (tendsto_const_nhds (x := (1 : ℝ))))
    simpa using h1.add h2
  have hhi_lim : Tendsto (fun n : ℕ ↦
      8 / 3 + (ProbabilityTheory.beta (1 + (1 : ℝ) / n) (1 / 2) - 2) +
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) - Real.pi) atTop (nhds (8 / 3)) := by
    have h1 := (tendsto_const_nhds (x := (8 : ℝ) / 3)).add
      (hbeta1.sub (tendsto_const_nhds (x := (2 : ℝ))))
    simpa using (h1.add hbeta2).sub (tendsto_const_nhds (x := Real.pi))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (fundamentalRegionArea_chebyshevUForm_bounds hn).1.le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact (fundamentalRegionArea_chebyshevUForm_bounds hn).2.le

/-- Concrete `n = 3` non-vacuity witness: the cubic Chebyshev form $U_3(X_0, X_1) =
8 X_0^3 - 4 X_0 X_1^2$ has classical discriminant $2^{11} = 2048$. -/
theorem binaryFormClassicDiscr_chebyshevUForm_three :
    binaryFormClassicDiscr 3 (chebyshevUForm 3) = 2048 := by
  have h := binaryFormClassicDiscr_chebyshevUForm (n := 3) (by omega)
  norm_num at h; exact h

/-- Concrete `n = 3` non-vacuity witness: the fundamental region of `chebyshevUForm 3` has finite
planar Lebesgue measure. -/
theorem volume_fundamentalRegion_chebyshevUForm_three_lt_top :
    MeasureTheory.volume (fundamentalRegion (chebyshevUForm 3)) < ⊤ :=
  volume_fundamentalRegion_lt_top_of_discr_ne_zero le_rfl (isHomogeneous_chebyshevUForm 3)
    (binaryFormClassicDiscr_chebyshevUForm_ne_zero (by omega))

/-- Concrete `n = 3` non-vacuity witness: the fundamental region area of `chebyshevUForm 3` is
strictly positive and strictly bounded above by its specialized Beta-function value. -/
theorem fundamentalRegionArea_chebyshevUForm_three_pos :
    0 < fundamentalRegionArea (chebyshevUForm 3) ∧
      fundamentalRegionArea (chebyshevUForm 3) <
        8 / 3 + (ProbabilityTheory.beta (4 / 3) (1 / 2) - 2) +
          ProbabilityTheory.beta (1 / 6) (1 / 2) - Real.pi := by
  obtain ⟨hlo, hhi⟩ := fundamentalRegionArea_chebyshevUForm_bounds (n := 3) le_rfl
  have hbeta_pos : 0 < ProbabilityTheory.beta (4 / 3) (1 / 2) := by
    rw [ProbabilityTheory.beta]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num))
  have hrpow_pos : 0 < ((3 : ℝ) + 1) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have h13 : (1 : ℝ) + (1 : ℝ) / (3 : ℕ) = 4 / 3 := by norm_num
  have h16 : (1 : ℝ) / 2 - (1 : ℝ) / (3 : ℕ) = 1 / 6 := by norm_num
  rw [h13] at hlo; rw [h13, h16] at hhi
  exact ⟨by linarith, hhi⟩

end Papers.arxiv_2012_13274
