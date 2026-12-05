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
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Analysis.Polynomial.L1Norm

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDiscriminant
import PaperLib.NumberTheory.Cyclotomic.Evaluation
import PaperLib.NumberTheory.Cyclotomic.RealMinpoly
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Papers.arxiv_2012_13274.PsiIntegral
import TauCeti.Algebra.Polynomial.Homogenize
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Fundamental Region Areas of Algebraic Trigonometric Binary Forms (`arXiv:2012.13274`, §§1, 4, 5)

Formalizes the binary forms $\Psi_n(X_0, X_1)$ and $\Pi_n(X_0, X_1)$ obtained by homogenizing the
minimal polynomials of $2\cos(2\pi/n)$ and $2\sin(2\pi/n)$, their Watkins–Zeitlin product formula,
classical discriminant bounds, Lehmer's trigonometric and hyperbolic evaluations, the two-sided
Beta-function bounds on $\int_{\mathbb{R}} |\Psi_n(x)|^{-\alpha}\,dx$ and $A_{\Psi_n}$, the
asymptotic limits $\lim_{n \to \infty} A_{\Psi_n} = \lim_{n \to \infty} A_{\Pi_n} = 16/3$, and the
exact five-case conjugacy reduction $\Pi_n = \Psi_{c(n)}$.

Note on the proof of Lemma 4.1: in line 598 of
`mosunov-chebyshev-area.tex`, the paper establishes the true integrated inequality
$\int_0^\pi \sin\theta |e^{in\theta} - 1|^{-\alpha}\,d\theta \le 2 + 2^{-\alpha} B((1-\alpha)/2,
1/2) - \pi$ via a pointwise step $\sin\theta(|e^{in\theta}-1|^{-\alpha} - 1) \le
|e^{in\theta}-1|^{-\alpha} - 1$ that requires $|e^{in\theta}-1| \le 1$. The integrated inequality
is proved rigorously in `Papers/arxiv_2012_13274/PsiIntegral.lean` via angle-folding and
Chebyshev's rearrangement inequality `Real.integral_mul_ge_of_antitoneOn`.

## Main declarations

- **Binary forms and discriminant API**: `psiPoly`, `piPoly`, `psiForm`, `piForm`,
  `natDegree_psiPoly`, `isHomogeneous_psiForm`, `isHomogeneous_psiForm_half_totient`,
  `isHomogeneous_piForm`, `psiForm_eq_map_int`, `piForm_eq_map_int`, `eval_psiForm_one`,
  `norm_eval_psiForm_ofReal_one`, `eval_piForm_one`, `psiForm_eq_prod`,
  `binaryFormClassicDiscr_psiForm_eq_int_discr`, `binaryFormClassicDiscr_psiForm_ne_zero`,
  `one_le_norm_binaryFormClassicDiscr_psiForm`, `norm_binaryFormClassicDiscr_psiForm_le`.
- **Lemma 4.2**: `eval_psiPoly_two_mul_cos`, `eval_psiPoly_neg_two_mul_cos`,
  `eval_psiPoly_two_mul_cosh`, `eval_psiPoly_neg_two_mul_cosh`.
- **Lemmas 4.3 & 4.4**: `l1Norm_cyclotomic_le`,
  `prod_l1Norm_cyclotomic_le`.
- **Lemma 4.1**: `integrable_abs_eval_psiPoly_rpow_neg`,
  `psi_integral_bounds`.
- **Theorem 1.1**: `fundamentalRegionArea_psiForm_bounds`,
  `tendsto_fundamentalRegionArea_psiForm`.
- **Corollary 1.2**: `sinConjIndex`, `sinConjIndex_pos`,
  `sinConjIndex_ge_div_four`, `tendsto_sinConjIndex`, `piPoly_eq_psiPoly_sinConjIndex`,
  `piForm_eq_psiForm_sinConjIndex`, `fundamentalRegionArea_piForm_eq`,
  `tendsto_fundamentalRegionArea_piForm`.
- **Concrete witnesses**: `sinConjIndex_one`, `sinConjIndex_two`, `sinConjIndex_four`,
  `sinConjIndex_eight`, `sinConjIndex_twelve`, `piForm_five_eq_psiForm_twenty`,
  `binaryFormClassicDiscr_psiForm_seven_ne_zero`, `fundamentalRegionArea_psiForm_seven_bounds`.

## Source correspondence

Corresponds to `mosunov-chebyshev-area.tex` (`arXiv:2012.13274`):
- Section 1 (, , ,
  , lines 91–103, 141–153, 163–178).
- Section 4 (, Lemmas 4.1–4.4 , ,
   via `l1Norm_cyclotomic_le`,  via
  `prod_l1Norm_cyclotomic_le`, lines 400–674).
- Section 5 (, lines 678–695).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13274

open scoped BigOperators ENNReal Polynomial Topology
open Filter MeasureTheory Polynomial Set

/-! ### Section 1: Minimal Polynomials, Binary Forms, and Discriminant Bounds -/

/-- Minimal polynomial $\Psi_n(X) \in \mathbb{Q}[X]$ of $2\cos(2\pi/n)$. -/
noncomputable def psiPoly (n : ℕ) : ℚ[X] :=
  minpoly ℚ (2 * Real.cos (2 * Real.pi / n))

/-- Definitional unfolding lemma for `psiPoly`. -/
lemma psiPoly_def (n : ℕ) : psiPoly n = minpoly ℚ (2 * Real.cos (2 * Real.pi / n)) := by rfl

/-- Minimal polynomial $\Pi_n(X) \in \mathbb{Q}[X]$ of $2\sin(2\pi/n)$. -/
noncomputable def piPoly (n : ℕ) : ℚ[X] :=
  minpoly ℚ (2 * Real.sin (2 * Real.pi / n))

/-- Definitional unfolding lemma for `piPoly`. -/
lemma piPoly_def (n : ℕ) : piPoly n = minpoly ℚ (2 * Real.sin (2 * Real.pi / n)) := by rfl

/-- Homogenized complex binary form $\Psi_n(X_0, X_1)$ associated with `psiPoly n`. -/
noncomputable def psiForm (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ((psiPoly n).map (algebraMap ℚ ℂ)).homogenize (psiPoly n).natDegree

/-- Definitional unfolding lemma for `psiForm`. -/
lemma psiForm_def (n : ℕ) :
    psiForm n = ((psiPoly n).map (algebraMap ℚ ℂ)).homogenize (psiPoly n).natDegree := by rfl

/-- Homogenized complex binary form $\Pi_n(X_0, X_1)$ associated with `piPoly n`. -/
noncomputable def piForm (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ((piPoly n).map (algebraMap ℚ ℂ)).homogenize (piPoly n).natDegree

/-- Definitional unfolding lemma for `piForm`. -/
lemma piForm_def (n : ℕ) :
    piForm n = ((piPoly n).map (algebraMap ℚ ℂ)).homogenize (piPoly n).natDegree := by rfl

private lemma three_le_of_four_le_totient {n : ℕ} (hn : 4 ≤ n.totient) : 3 ≤ n := by
  by_contra h
  have hle : n ≤ 2 := by omega
  interval_cases n <;> simp at hn

private lemma isIntegral_int_two_mul_cos_two_pi_div {n : ℕ} (hn : 1 ≤ n) :
    IsIntegral ℤ (2 * Real.cos (2 * Real.pi / n)) := by
  simpa using Real.isIntegral_two_mul_cos_two_pi_mul_div 1 (by omega : n ≠ 0)

private lemma natCast_half_totient {n : ℕ} (hn : 3 ≤ n) :
    ((n.totient / 2 : ℕ) : ℝ) = (n.totient : ℝ) / 2 := by
  rcases Nat.totient_even (by omega : 2 < n) with ⟨m, hm⟩
  have hdiv : n.totient / 2 = m := by omega
  rw [hdiv, hm]; push_cast; ring

/-- For `3 ≤ n`, the degree of `psiPoly n` equals `n.totient / 2`. -/
theorem natDegree_psiPoly {n : ℕ} (hn : 3 ≤ n) : (psiPoly n).natDegree = n.totient / 2 := by
  rw [psiPoly_def, Polynomial.natDegree_minpoly_two_mul_cos_two_pi_div hn]

/-- `psiForm n` is homogeneous of degree `(psiPoly n).natDegree`. -/
theorem isHomogeneous_psiForm (n : ℕ) : (psiForm n).IsHomogeneous (psiPoly n).natDegree := by
  rw [psiForm_def]; exact Polynomial.isHomogeneous_homogenize _

/-- For `3 ≤ n`, `psiForm n` is homogeneous of degree `n.totient / 2`. -/
theorem isHomogeneous_psiForm_half_totient {n : ℕ} (hn : 3 ≤ n) :
    (psiForm n).IsHomogeneous (n.totient / 2) := by
  rw [← natDegree_psiPoly hn]; exact isHomogeneous_psiForm n

/-- `piForm n` is homogeneous of degree `(piPoly n).natDegree`. -/
theorem isHomogeneous_piForm (n : ℕ) : (piForm n).IsHomogeneous (piPoly n).natDegree := by
  rw [piForm_def]; exact Polynomial.isHomogeneous_homogenize _

private lemma comp_intCast_rat_complex :
    (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
  RingHom.ext_int _ _

private lemma comp_ofReal_rat_complex :
    Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by
  ext; simp

/-- For `1 ≤ n`, `psiForm n` arises by scalar extension from the integer homogenization of
`minpoly ℤ (2 * Real.cos (2 * Real.pi / n))`. -/
theorem psiForm_eq_map_int {n : ℕ} (hn : 1 ≤ n) :
    psiForm n = MvPolynomial.map (Int.castRingHom ℂ)
      ((minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).homogenize
        (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).natDegree) := by
  have hne : n ≠ 0 := by omega
  have hmon : (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).Monic :=
    minpoly.monic (isIntegral_int_two_mul_cos_two_pi_div hn)
  have hmap : (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).map (Int.castRingHom ℚ) = psiPoly n :=
    Polynomial.map_minpoly_int_two_mul_cos_two_pi_div hne
  have hdeg : (psiPoly n).natDegree =
      (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).natDegree := by
    rw [← hmap, hmon.natDegree_map]
  rw [psiForm_def, hdeg, ← hmap, Polynomial.map_map, comp_intCast_rat_complex,
    Polynomial.homogenize_map]

/-- For `1 ≤ n`, `piForm n` arises by scalar extension from the integer homogenization of
`minpoly ℤ (2 * Real.sin (2 * Real.pi / n))`. -/
theorem piForm_eq_map_int {n : ℕ} (hn : 1 ≤ n) :
    piForm n = MvPolynomial.map (Int.castRingHom ℂ)
      ((minpoly ℤ (2 * Real.sin (2 * Real.pi / n))).homogenize
        (minpoly ℤ (2 * Real.sin (2 * Real.pi / n))).natDegree) := by
  have hne : n ≠ 0 := by omega
  have hmon : (minpoly ℤ (2 * Real.sin (2 * Real.pi / n))).Monic :=
    minpoly.monic (Real.isIntegral_two_mul_sin_two_pi_div hne)
  have hmap : (minpoly ℤ (2 * Real.sin (2 * Real.pi / n))).map (Int.castRingHom ℚ) = piPoly n :=
    Polynomial.map_minpoly_int_two_mul_sin_two_pi_div hne
  have hdeg : (piPoly n).natDegree =
      (minpoly ℤ (2 * Real.sin (2 * Real.pi / n))).natDegree := by
    rw [← hmap, hmon.natDegree_map]
  rw [piForm_def, hdeg, ← hmap, Polynomial.map_map, comp_intCast_rat_complex,
    Polynomial.homogenize_map]

/-- Evaluating `psiForm n` at `(x, 1)` recovers `((psiPoly n).map (algebraMap ℚ ℂ)).eval x`. -/
@[simp]
theorem eval_psiForm_one (n : ℕ) (x : ℂ) :
    (psiForm n).eval ![x, 1] = ((psiPoly n).map (algebraMap ℚ ℂ)).eval x := by
  rw [psiForm_def, Polynomial.eval_homogenize Polynomial.natDegree_map_le ![x, 1] one_ne_zero]
  simp

/-- The norm of `(psiForm n).eval ![↑x, 1]` equals `|((psiPoly n).map (algebraMap ℚ ℝ)).eval x|`. -/
@[simp]
theorem norm_eval_psiForm_ofReal_one (n : ℕ) (x : ℝ) :
    ‖(psiForm n).eval ![↑x, 1]‖ = |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| := by
  rw [eval_psiForm_one, ← comp_ofReal_rat_complex, ← Polynomial.map_map,
    show (↑x : ℂ) = Complex.ofRealHom x from rfl, Polynomial.eval_map_apply,
    Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]

/-- Evaluating `piForm n` at `(x, 1)` recovers `((piPoly n).map (algebraMap ℚ ℂ)).eval x`. -/
@[simp]
theorem eval_piForm_one (n : ℕ) (x : ℂ) :
    (piForm n).eval ![x, 1] = ((piPoly n).map (algebraMap ℚ ℂ)).eval x := by
  rw [piForm_def, Polynomial.eval_homogenize Polynomial.natDegree_map_le ![x, 1] one_ne_zero]
  simp

/-- **Watkins–Zeitlin binary-form product formula**: for `3 ≤ n`,
$\Psi_n(X_0, X_1) = \prod_{1 \le k < (n+1)/2,\, \gcd(k, n) = 1} (X_0 - 2\cos(2\pi k/n) X_1)$. -/
theorem psiForm_eq_prod {n : ℕ} (hn : 3 ≤ n) :
    psiForm n =
      ∏ k ∈ (Finset.Ico 1 ((n + 1) / 2)).filter (fun k ↦ Nat.Coprime k n),
        (MvPolynomial.X 0 -
          MvPolynomial.C ((2 * Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ) * MvPolynomial.X 1) := by
  set S : Finset ℕ := (Finset.Ico 1 ((n + 1) / 2)).filter (fun k ↦ Nat.Coprime k n)
  set r : ℕ → ℂ := fun k ↦ ((2 * Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ)
  have hmap_C : (psiPoly n).map (algebraMap ℚ ℂ) = ∏ k ∈ S, (X - C (r k)) := by
    rw [← comp_ofReal_rat_complex, ← Polynomial.map_map, psiPoly_def,
      Polynomial.minpoly_two_mul_cos_two_pi_div_map_real hn, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [r]
  have hdeg_eq : (psiPoly n).natDegree = S.card := by
    have hmon : (psiPoly n).Monic :=
      minpoly.monic (isIntegral_int_two_mul_cos_two_pi_div (by omega)).tower_top
    rw [← hmon.natDegree_map (algebraMap ℚ ℂ), hmap_C,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  rw [psiForm_def, hmap_C, hdeg_eq]
  have hcard : Multiset.card (S.val.map r) = S.card := by simp
  have hprod_eq : (∏ k ∈ S, (X - C (r k))) = ((S.val.map r).map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod_eq, ← hcard, Polynomial.homogenize_multiset_prod_X_sub_C, Multiset.map_map]
  rw [Finset.prod_eq_multiset_prod]; rfl

/-- For `4 ≤ n.totient`, the classical binary-form discriminant of `psiForm n` equals the integer
discriminant of `minpoly ℤ (2 * Real.cos (2 * Real.pi / n))`. -/
theorem binaryFormClassicDiscr_psiForm_eq_int_discr {n : ℕ} (hn : 4 ≤ n.totient) :
    Polynomial.binaryFormClassicDiscr (n.totient / 2) (psiForm n) =
      ((minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).discr : ℂ) := by
  have hn3 : 3 ≤ n := three_le_of_four_le_totient hn
  have hne : n ≠ 0 := by omega
  have hmon_int : (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).Monic :=
    minpoly.monic (isIntegral_int_two_mul_cos_two_pi_div (by omega))
  have hmap : (psiPoly n).map (algebraMap ℚ ℂ) =
      (minpoly ℤ (2 * Real.cos (2 * Real.pi / n))).map (Int.castRingHom ℂ) := by
    rw [psiPoly_def, ← Polynomial.map_minpoly_int_two_mul_cos_two_pi_div hne,
      Polynomial.map_map, comp_intCast_rat_complex]
  have hdeg_C : ((psiPoly n).map (algebraMap ℚ ℂ)).natDegree = n.totient / 2 := by
    rw [← natDegree_psiPoly hn3, psiPoly_def,
      ← Polynomial.map_minpoly_int_two_mul_cos_two_pi_div hne, Polynomial.map_map,
      comp_intCast_rat_complex, hmon_int.natDegree_map, hmon_int.natDegree_map]
  rw [psiForm_def, natDegree_psiPoly hn3,
    Polynomial.binaryFormClassicDiscr_homogenize (by omega) hdeg_C, hmap,
    hmon_int.discr_map (Int.castRingHom ℂ)]
  simp

/-- For `4 ≤ n.totient`, the classical discriminant of `psiForm n` is nonzero. -/
theorem binaryFormClassicDiscr_psiForm_ne_zero {n : ℕ} (hn : 4 ≤ n.totient) :
    Polynomial.binaryFormClassicDiscr (n.totient / 2) (psiForm n) ≠ 0 := by
  rw [binaryFormClassicDiscr_psiForm_eq_int_discr hn]
  have h1 := Polynomial.one_le_abs_discr_minpoly_int_two_mul_cos (three_le_of_four_le_totient hn)
  exact Int.cast_ne_zero.mpr (abs_pos.mp (by omega))

/-- For `4 ≤ n.totient`, `1 ≤ ‖binaryFormClassicDiscr (n.totient / 2) (psiForm n)‖`. -/
theorem one_le_norm_binaryFormClassicDiscr_psiForm {n : ℕ} (hn : 4 ≤ n.totient) :
    1 ≤ ‖Polynomial.binaryFormClassicDiscr (n.totient / 2) (psiForm n)‖ := by
  rw [binaryFormClassicDiscr_psiForm_eq_int_discr hn, Complex.norm_intCast]
  have h1 := Polynomial.one_le_abs_discr_minpoly_int_two_mul_cos (three_le_of_four_le_totient hn)
  exact_mod_cast h1

/-- For `4 ≤ n.totient`, `‖binaryFormClassicDiscr (n.totient / 2) (psiForm n)‖ ≤ n ^ (φ(n) / 2)`. -/
theorem norm_binaryFormClassicDiscr_psiForm_le {n : ℕ} (hn : 4 ≤ n.totient) :
    ‖Polynomial.binaryFormClassicDiscr (n.totient / 2) (psiForm n)‖ ≤
      (n : ℝ) ^ (n.totient / 2) := by
  rw [binaryFormClassicDiscr_psiForm_eq_int_discr hn, Complex.norm_intCast]
  have hle := Polynomial.abs_discr_minpoly_int_two_mul_cos_le (three_le_of_four_le_totient hn)
  simpa [Int.cast_abs] using hle

/-! ### Section 2: Lemma 4.2 — Trigonometric and Hyperbolic Evaluations of $\Psi_n$ -/

private lemma zpow_neg_half_totient {n : ℕ} (hn : 3 ≤ n) (z : ℂ) :
    z ^ (-(n.totient / 2 : ℤ)) = (z ^ (n.totient / 2))⁻¹ := by
  have hev : (-(n.totient / 2 : ℤ)) = -((n.totient / 2 : ℕ) : ℤ) := by
    rcases Nat.totient_even (by omega : 2 < n) with ⟨m, hm⟩
    have hdiv : n.totient / 2 = m := by omega
    rw [hdiv, hm]; push_cast; omega
  rw [hev, zpow_neg, zpow_natCast]

/-- Lemma 4.2 (, plus sign): for `3 ≤ n` and `θ : ℝ`,
$\Psi_n(2\cos\theta) = e^{-(\varphi(n)/2)\theta i} \Phi_n(e^{\theta i})$. -/
theorem eval_psiPoly_two_mul_cos {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ((psiPoly n).map (algebraMap ℚ ℂ)).eval ((2 * Real.cos θ : ℝ) : ℂ) =
      Complex.exp (-((n.totient / 2 : ℕ) : ℂ) * θ * Complex.I) *
        (Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I)) := by
  rw [psiPoly_def, Real.two_mul_cos_eq_exp_add_inv,
    Polynomial.eval_minpoly_two_mul_cos_add_inv hn (Complex.exp_ne_zero _),
    zpow_neg_half_totient hn, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 2; ring

/-- Lemma 4.2 (, minus sign): for `3 ≤ n` and `θ : ℝ`,
$\Psi_n(-2\cos\theta) = (-1)^{\varphi(n)/2} e^{-(\varphi(n)/2)\theta i} \Phi_n(-e^{\theta i})$. -/
theorem eval_psiPoly_neg_two_mul_cos {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ((psiPoly n).map (algebraMap ℚ ℂ)).eval ((-(2 * Real.cos θ) : ℝ) : ℂ) =
      (-1 : ℂ) ^ (n.totient / 2) * Complex.exp (-((n.totient / 2 : ℕ) : ℂ) * θ * Complex.I) *
        (Polynomial.cyclotomic n ℂ).eval (-Complex.exp (θ * Complex.I)) := by
  set z : ℂ := -Complex.exp (θ * Complex.I)
  have hz : z ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have harg : ((-(2 * Real.cos θ) : ℝ) : ℂ) = z + z⁻¹ := by
    rw [Complex.ofReal_neg, Real.two_mul_cos_eq_exp_add_inv]; simp [z]; ring
  rw [psiPoly_def, harg, Polynomial.eval_minpoly_two_mul_cos_add_inv hn hz,
    zpow_neg_half_totient hn]
  have hpow : (z ^ (n.totient / 2))⁻¹ =
      (-1 : ℂ) ^ (n.totient / 2) * Complex.exp (-((n.totient / 2 : ℕ) : ℂ) * θ * Complex.I) := by
    dsimp only [z]
    rw [neg_eq_neg_one_mul, mul_pow, mul_inv, ← inv_pow, inv_neg, inv_one,
      ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 2; ring
  rw [hpow]

/-- Lemma 4.2 (, plus sign): for `3 ≤ n` and `θ : ℝ`,
$\Psi_n(2\cosh\theta) = e^{(\varphi(n)/2)\theta} \Phi_n(e^{-\theta})$. -/
theorem eval_psiPoly_two_mul_cosh {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ((psiPoly n).map (algebraMap ℚ ℝ)).eval (2 * Real.cosh θ) =
      Real.exp (((n.totient / 2 : ℕ) : ℝ) * θ) *
        (Polynomial.cyclotomic n ℝ).eval (Real.exp (-θ)) := by
  apply Complex.ofReal_injective
  have hlhs : ((((psiPoly n).map (algebraMap ℚ ℝ)).eval (2 * Real.cosh θ) : ℝ) : ℂ) =
      ((psiPoly n).map (algebraMap ℚ ℂ)).eval ((2 * Real.cosh θ : ℝ) : ℂ) := by
    rw [← comp_ofReal_rat_complex, ← Polynomial.map_map]
    exact (Polynomial.eval_map_apply Complex.ofRealHom (p := (psiPoly n).map (algebraMap ℚ ℝ))
      (x := 2 * Real.cosh θ)).symm
  have hcyc : (((Polynomial.cyclotomic n ℝ).eval (Real.exp (-θ)) : ℝ) : ℂ) =
      (Polynomial.cyclotomic n ℂ).eval (Complex.exp (-(θ : ℂ))) := by
    have h := (Polynomial.eval_map_apply Complex.ofRealHom (p := Polynomial.cyclotomic n ℝ)
      (x := Real.exp (-θ))).symm
    rw [Polynomial.map_cyclotomic] at h
    simpa [Complex.ofReal_exp] using h
  have harg : ((2 * Real.cosh θ : ℝ) : ℂ) =
      Complex.exp (-(θ : ℂ)) + (Complex.exp (-(θ : ℂ)))⁻¹ := by
    rw [Real.cosh_eq, ← Complex.exp_neg, neg_neg]
    push_cast [Complex.ofReal_exp]; ring
  rw [hlhs, harg, Complex.ofReal_mul, Complex.ofReal_exp, hcyc, psiPoly_def,
    Polynomial.eval_minpoly_two_mul_cos_add_inv hn (Complex.exp_ne_zero _),
    zpow_neg_half_totient hn, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 2; push_cast; ring

/-- Lemma 4.2 (, minus sign): for `3 ≤ n` and `θ : ℝ`,
$\Psi_n(-2\cosh\theta) = (-1)^{\varphi(n)/2} e^{(\varphi(n)/2)\theta} \Phi_n(-e^{-\theta})$. -/
theorem eval_psiPoly_neg_two_mul_cosh {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ((psiPoly n).map (algebraMap ℚ ℝ)).eval (-(2 * Real.cosh θ)) =
      (-1 : ℝ) ^ (n.totient / 2) * Real.exp (((n.totient / 2 : ℕ) : ℝ) * θ) *
        (Polynomial.cyclotomic n ℝ).eval (-Real.exp (-θ)) := by
  apply Complex.ofReal_injective
  have hlhs : ((((psiPoly n).map (algebraMap ℚ ℝ)).eval (-(2 * Real.cosh θ)) : ℝ) : ℂ) =
      ((psiPoly n).map (algebraMap ℚ ℂ)).eval ((-(2 * Real.cosh θ) : ℝ) : ℂ) := by
    rw [← comp_ofReal_rat_complex, ← Polynomial.map_map]
    exact (Polynomial.eval_map_apply Complex.ofRealHom (p := (psiPoly n).map (algebraMap ℚ ℝ))
      (x := -(2 * Real.cosh θ))).symm
  have hcyc : (((Polynomial.cyclotomic n ℝ).eval (-Real.exp (-θ)) : ℝ) : ℂ) =
      (Polynomial.cyclotomic n ℂ).eval (-Complex.exp (-(θ : ℂ))) := by
    have h := (Polynomial.eval_map_apply Complex.ofRealHom (p := Polynomial.cyclotomic n ℝ)
      (x := -Real.exp (-θ))).symm
    rw [Polynomial.map_cyclotomic] at h
    simpa [Complex.ofReal_exp] using h
  set z : ℂ := -Complex.exp (-(θ : ℂ))
  have hz : z ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have harg : ((-(2 * Real.cosh θ) : ℝ) : ℂ) = z + z⁻¹ := by
    dsimp only [z]
    rw [Real.cosh_eq, inv_neg, ← Complex.exp_neg, neg_neg]
    push_cast [Complex.ofReal_exp]; ring
  rw [hlhs, harg, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_exp, hcyc, psiPoly_def,
    Polynomial.eval_minpoly_two_mul_cos_add_inv hn hz, zpow_neg_half_totient hn]
  have hpow : (z ^ (n.totient / 2))⁻¹ =
      (-1 : ℂ) ^ (n.totient / 2) * Complex.exp (((n.totient / 2 : ℕ) : ℂ) * (θ : ℂ)) := by
    dsimp only [z]
    rw [neg_eq_neg_one_mul, mul_pow, mul_inv, ← inv_pow, inv_neg, inv_one,
      ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 2; ring
  rw [hpow]; push_cast; rfl

/-! ### Section 3: Lemma 4.1 — Whole-Line Integrability and Two-Sided Power-Integral Bounds -/

/-- **Lemma 4.3**: for every integer $n > 1$,
$L(\Phi_n) \le n^{d(n) / 2}$. -/
theorem l1Norm_cyclotomic_le {n : ℕ} (hn : 1 < n) :
    (Polynomial.cyclotomic n ℝ).l1Norm ≤ (n : ℝ) ^ ((n.divisors.card : ℝ) / 2) :=
  Polynomial.l1Norm_cyclotomic_le hn

/-- **Lemma 4.4**: for every positive integer $n$,
$\prod_{m \mid n,\, m \neq 1} L(\Phi_m) \le \exp(d(n)^2 \log n / 2)$. -/
theorem prod_l1Norm_cyclotomic_le {n : ℕ} (hn : 1 ≤ n) :
    ∏ m ∈ n.divisors.erase 1, (Polynomial.cyclotomic m ℝ).l1Norm ≤
      Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n) / 2) :=
  Polynomial.prod_l1Norm_cyclotomic_le hn

private lemma psi_C1_integrable_and_bounds {n : ℕ} (hn : 4 ≤ n.totient) {α : ℝ}
    (hα_pos : 0 < α) (hα_hi : α < 1) :
    IntegrableOn (fun x : ℝ ↦ |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α))
        (Ioo (-2) 2) ∧
      4 * Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α) ≤
        (∫ x in Ioo (-2 : ℝ) 2, |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α)) ∧
      (∫ x in Ioo (-2 : ℝ) 2, |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α)) ≤
        (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α) *
          (4 + (2 : ℝ) ^ (1 - α) * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - 2 * Real.pi) := by
  have hn3 : 3 ≤ n := three_le_of_four_le_totient hn
  have hcos_deriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt (fun t : ℝ ↦ 2 * Real.cos t) (-(2 * Real.sin θ)) (Ioo 0 Real.pi) θ :=
    fun θ _ ↦ by
      simpa [mul_neg] using ((Real.hasDerivAt_cos θ).const_mul 2).hasDerivWithinAt
  have hcos_inj : InjOn (fun t : ℝ ↦ 2 * Real.cos t) (Ioo 0 Real.pi) :=
    fun _ h₁ _ h₂ h ↦ Real.injOn_cos (Ioo_subset_Icc_self h₁) (Ioo_subset_Icc_self h₂)
      (mul_left_cancel₀ two_ne_zero h)
  have hcos_img : (fun t : ℝ ↦ 2 * Real.cos t) '' Ioo (0 : ℝ) Real.pi = Ioo (-2 : ℝ) 2 := by
    ext x; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨θ, hθ, h⟩ ↦ h ▸ ?_, fun ⟨hx1, hx2⟩ ↦ ⟨Real.arccos (x / 2),
      ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩,
      by rw [Real.cos_arccos (by linarith) (by linarith)]; ring⟩⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsq : Real.cos θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin]
    constructor <;> nlinarith
  have hpt : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      |-(2 * Real.sin θ)| • |((psiPoly n).map (algebraMap ℚ ℝ)).eval (2 * Real.cos θ)| ^ (-α) =
        2 * (Real.sin θ *
          ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α)) :=
    fun θ hθ ↦ by
      rw [smul_eq_mul, abs_neg,
        abs_of_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))]
      have heval : |((psiPoly n).map (algebraMap ℚ ℝ)).eval (2 * Real.cos θ)| =
          ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ := by
        rw [← norm_eval_psiForm_ofReal_one, eval_psiForm_one, eval_psiPoly_two_mul_cos hn3 θ,
          norm_mul, show -((n.totient / 2 : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
            ((-(((n.totient / 2 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [heval]; ring
  obtain ⟨hC1_int, hC1_lo, hC1_hi⟩ := cyclotomic_C1_integrable_and_bounds hn3 hα_pos hα_hi
  have hint_x : IntegrableOn (fun x : ℝ ↦ |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α))
      (Ioo (-2) 2) := by
    rw [← hcos_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hcos_deriv hcos_inj]
    exact hC1_int.congr_fun (fun θ hθ ↦ (hpt θ hθ).symm) measurableSet_Ioo
  have hC1_eq : ∫ x in Ioo (-2 : ℝ) 2, |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α) =
      ∫ θ in Ioo (0 : ℝ) Real.pi, 2 * (Real.sin θ *
        ‖(Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖ ^ (-α)) := by
    rw [← hcos_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hcos_deriv hcos_inj]
    exact setIntegral_congr_fun measurableSet_Ioo hpt
  exact ⟨hint_x, hC1_eq.symm ▸ hC1_lo, hC1_eq.symm ▸ hC1_hi⟩

private lemma psi_tail_integrable_and_bounds {n : ℕ} (hn : 4 ≤ n.totient) {α : ℝ}
    (hα_lo : 2 / (n.totient : ℝ) < α) (hα_hi : α < 1) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let I : Set ℝ := if sgn = 1 then Ioi 2 else Iio (-2)
    IntegrableOn (fun x : ℝ ↦ |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α)) I ∧
      8 / ((n.totient : ℝ) ^ 2 * α ^ 2 - 4) *
          Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α) <
        (∫ x in I, |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α)) ∧
      (∫ x in I, |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α)) <
        (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α) *
          ((1 / (n : ℝ)) * ProbabilityTheory.beta (((n.totient : ℝ) * α - 2) / (2 * n)) (1 - α) -
            (1 / (n : ℝ)) *
              ProbabilityTheory.beta (((n.totient : ℝ) * α + 2) / (2 * n)) (1 - α)) := by
  intro I
  have hn3 : 3 ≤ n := three_le_of_four_le_totient hn
  have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast (by omega : 0 < n.totient)
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lo
  set c : ℝ := (n.totient : ℝ) * α / 2
  have hc : 1 < c := by have := (div_lt_iff₀ hphi_pos).mp hα_lo; dsimp [c]; linarith
  have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hderiv : ∀ θ ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ sgn * (2 * Real.cosh t)) (sgn * (2 * Real.sinh θ))
        (Ioi 0) θ := fun θ _ ↦
    (((Real.hasDerivAt_cosh θ).const_mul 2).const_mul sgn).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ sgn * (2 * Real.cosh t)) (Ioi 0) :=
    fun _ h₁ _ h₂ h ↦ Real.cosh_injOn h₁.le h₂.le
      (mul_left_cancel₀ two_ne_zero (mul_left_cancel₀ hsgn_ne h))
  have himg : (fun t : ℝ ↦ sgn * (2 * Real.cosh t)) '' Ioi (0 : ℝ) = I := by
    ext x; simp only [mem_image, mem_Ioi]
    rcases hsgn with rfl | rfl
    · simp only [I, ↓reduceIte, one_mul, mem_Ioi]
      refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by linarith [Real.one_lt_cosh.mpr ht.ne'],
        fun hx ↦ ⟨Real.arcosh (x / 2), Real.arcosh_pos (by linarith),
          by rw [Real.cosh_arcosh (by linarith)]; ring⟩⟩
    · simp only [I, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul, mem_Iio]
      refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by linarith [Real.one_lt_cosh.mpr ht.ne'],
        fun hx ↦ ⟨Real.arcosh (-x / 2), Real.arcosh_pos (by linarith),
          by rw [Real.cosh_arcosh (by linarith)]; ring⟩⟩
  have hpt : ∀ θ ∈ Ioi (0 : ℝ),
      |sgn * (2 * Real.sinh θ)| •
          |((psiPoly n).map (algebraMap ℚ ℝ)).eval (sgn * (2 * Real.cosh θ))| ^ (-α) =
        2 * (Real.sinh θ * Real.exp (-(c * θ)) *
          ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α)) := fun θ hθ ↦ by
    have hsinh_pos := Real.sinh_pos_iff.mpr (mem_Ioi.mp hθ)
    have hcyc_pos := cyclotomic_eval_real_pos hn3 (sgn * Real.exp (-θ))
    have heval : |((psiPoly n).map (algebraMap ℚ ℝ)).eval (sgn * (2 * Real.cosh θ))| =
        Real.exp (((n.totient / 2 : ℕ) : ℝ) * θ) *
          (Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ)) := by
      rcases hsgn with rfl | rfl
      · rw [one_mul] at hcyc_pos
        rw [one_mul, one_mul, eval_psiPoly_two_mul_cosh hn3 θ,
          abs_of_pos (mul_pos (Real.exp_pos _) hcyc_pos)]
      · rw [neg_one_mul] at hcyc_pos
        rw [neg_one_mul, neg_one_mul, eval_psiPoly_neg_two_mul_cosh hn3 θ, abs_mul, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos hcyc_pos]
    rw [smul_eq_mul, abs_mul, habs_sgn, one_mul, abs_of_pos (mul_pos two_pos hsinh_pos), heval,
      Real.mul_rpow (Real.exp_pos _).le hcyc_pos.le, ← Real.exp_mul, natCast_half_totient hn3,
      show (n.totient : ℝ) / 2 * θ * -α = -(c * θ) by dsimp [c]; ring]
    ring
  obtain ⟨hint_t, hlo_t, hhi_t⟩ :=
    cyclotomic_tail_integrable_and_bounds hn3 hc hα_pos hα_hi sgn hsgn
  have hint_x : IntegrableOn
      (fun x : ℝ ↦ |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α)) I := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact hint_t.congr_fun (fun θ hθ ↦ (hpt θ hθ).symm) measurableSet_Ioi
  have heq_I : ∫ x in I, |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α) =
      ∫ θ in Ioi (0 : ℝ), 2 * (Real.sinh θ * Real.exp (-(c * θ)) *
        ((Polynomial.cyclotomic n ℝ).eval (sgn * Real.exp (-θ))) ^ (-α)) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  have hlo_eq : 2 / (c ^ 2 - 1) = 8 / ((n.totient : ℝ) ^ 2 * α ^ 2 - 4) := by
    have h1 : c ^ 2 - 1 = ((n.totient : ℝ) ^ 2 * α ^ 2 - 4) / 4 := by dsimp [c]; ring
    rw [h1, div_div_eq_mul_div]; ring
  have hc1 : (c - 1) / (n : ℝ) = ((n.totient : ℝ) * α - 2) / (2 * (n : ℝ)) := by dsimp [c]; ring
  have hc2 : (c + 1) / (n : ℝ) = ((n.totient : ℝ) * α + 2) / (2 * (n : ℝ)) := by dsimp [c]; ring
  rw [hlo_eq] at hlo_t
  rw [hc1, hc2] at hhi_t
  exact ⟨hint_x, heq_I.symm ▸ hlo_t, heq_I.symm ▸ hhi_t⟩

/-- Whole-line integrability of `x ↦ |Ψ_n(x)| ^ (-α)` for `4 ≤ n.totient` and
`2 / n.totient < α < 1`. -/
theorem integrable_abs_eval_psiPoly_rpow_neg {n : ℕ} (hn : 4 ≤ n.totient) {α : ℝ}
    (hα_lo : 2 / (n.totient : ℝ) < α) (hα_hi : α < 1) :
    MeasureTheory.Integrable (fun x : ℝ ↦ |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α)) := by
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lo
  have hC1 := (psi_C1_integrable_and_bounds hn hα_pos hα_hi).1
  have hC2 := (psi_tail_integrable_and_bounds hn hα_lo hα_hi 1 (Or.inl rfl)).1
  have hC3 := (psi_tail_integrable_and_bounds hn hα_lo hα_hi (-1) (Or.inr rfl)).1
  simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hC2 hC3
  have hIic := hC3.congr_set_ae Iio_ae_eq_Iic.symm
  have hIoc := hC1.congr_set_ae Ioo_ae_eq_Ioc.symm
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = (Iic (-2 : ℝ) ∪ Ioc (-2) 2) ∪ Ioi 2 := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
    by_cases h1 : x ≤ -2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 2
      · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr (lt_of_not_ge h2)
  rw [huniv]; exact (hIic.union hIoc).union hC2

/-- **Lemma 4.1**: for any `n : ℕ` and `α : ℝ` with `4 ≤ φ(n)` and
`2 / φ(n) < α < 1`, sharp two-sided Beta-function bounds on
$\int_{-\infty}^{+\infty} |\Psi_n(x)|^{-\alpha}\,dx$. -/
theorem psi_integral_bounds {n : ℕ} (hn : 4 ≤ n.totient) {α : ℝ}
    (hα_lo : 2 / (n.totient : ℝ) < α) (hα_hi : α < 1) :
    (4 + 16 / ((n.totient : ℝ) ^ 2 * α ^ 2 - 4)) *
        Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α) <
      ∫ x : ℝ, |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α) ∧
    ∫ x : ℝ, |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α) <
      (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α) *
        (4 + (2 : ℝ) ^ (1 - α) * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - 2 * Real.pi +
          (2 / (n : ℝ)) *
            ProbabilityTheory.beta (((n.totient : ℝ) * α - 2) / (2 * n)) (1 - α) -
          (2 / (n : ℝ)) *
            ProbabilityTheory.beta (((n.totient : ℝ) * α + 2) / (2 * n)) (1 - α)) := by
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lo
  obtain ⟨hC1_int, hC1_lo, hC1_hi⟩ := psi_C1_integrable_and_bounds hn hα_pos hα_hi
  obtain ⟨hC2_int, hC2_lo, hC2_hi⟩ := psi_tail_integrable_and_bounds hn hα_lo hα_hi 1 (Or.inl rfl)
  obtain ⟨hC3_int, hC3_lo, hC3_hi⟩ :=
    psi_tail_integrable_and_bounds hn hα_lo hα_hi (-1) (Or.inr rfl)
  simp only [↓reduceIte] at hC2_int hC2_lo hC2_hi
  simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hC3_int hC3_lo hC3_hi
  set f : ℝ → ℝ := fun x ↦ |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-α)
  have hIic : IntegrableOn f (Iic (-2)) := hC3_int.congr_set_ae Iio_ae_eq_Iic.symm
  have hIoc : IntegrableOn f (Ioc (-2) 2) := hC1_int.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hsplit : ∫ x : ℝ, f x =
      (∫ x in Ioo (-2 : ℝ) 2, f x) + (∫ x in Ioi (2 : ℝ), f x) + (∫ x in Iio (-2 : ℝ), f x) := by
    have huniv : (univ : Set ℝ) = (Iic (-2 : ℝ) ∪ Ioc (-2) 2) ∪ Ioi 2 := by
      ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
      by_cases h1 : x ≤ -2
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : x ≤ 2
        · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (lt_of_not_ge h2)
    have hdisj1 : Disjoint (Iic (-2 : ℝ)) (Ioc (-2) 2) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Iic.mp h1) (mem_Ioc.mp h2).1
    have hdisj2 : Disjoint (Iic (-2 : ℝ) ∪ Ioc (-2) 2) (Ioi 2) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases h1 with h1 | h1
        · linarith [mem_Iic.mp h1, mem_Ioi.mp h2]
        · linarith [(mem_Ioc.mp h1).2, mem_Ioi.mp h2]
    rw [← setIntegral_univ, huniv,
      setIntegral_union hdisj2 measurableSet_Ioi (hIic.union hIoc) hC2_int,
      setIntegral_union hdisj1 measurableSet_Ioc hIic hIoc,
      setIntegral_congr_set Iio_ae_eq_Iic.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    ring
  rw [hsplit]
  constructor
  · calc (4 + 16 / ((n.totient : ℝ) ^ 2 * α ^ 2 - 4)) *
            Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α)
        = 4 * Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α) +
            8 / ((n.totient : ℝ) ^ 2 * α ^ 2 - 4) *
              Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α) +
            8 / ((n.totient : ℝ) ^ 2 * α ^ 2 - 4) *
              Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * α) := by ring
      _ < (∫ x in Ioo (-2 : ℝ) 2, f x) + (∫ x in Ioi (2 : ℝ), f x) +
            (∫ x in Iio (-2 : ℝ), f x) := by linarith
  · calc (∫ x in Ioo (-2 : ℝ) 2, f x) + (∫ x in Ioi (2 : ℝ), f x) + (∫ x in Iio (-2 : ℝ), f x)
        < (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α) *
              (4 + (2 : ℝ) ^ (1 - α) * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - 2 * Real.pi) +
            (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α) *
              ((1 / (n : ℝ)) *
                  ProbabilityTheory.beta (((n.totient : ℝ) * α - 2) / (2 * n)) (1 - α) -
                (1 / (n : ℝ)) *
                  ProbabilityTheory.beta (((n.totient : ℝ) * α + 2) / (2 * n)) (1 - α)) +
            (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α) *
              ((1 / (n : ℝ)) *
                  ProbabilityTheory.beta (((n.totient : ℝ) * α - 2) / (2 * n)) (1 - α) -
                (1 / (n : ℝ)) *
                  ProbabilityTheory.beta (((n.totient : ℝ) * α + 2) / (2 * n)) (1 - α)) := by
          linarith
      _ = (2 : ℝ) ^ α * Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * α) *
            (4 + (2 : ℝ) ^ (1 - α) * ProbabilityTheory.beta ((1 - α) / 2) (1 / 2) - 2 * Real.pi +
              (2 / (n : ℝ)) *
                ProbabilityTheory.beta (((n.totient : ℝ) * α - 2) / (2 * n)) (1 - α) -
              (2 / (n : ℝ)) *
                ProbabilityTheory.beta (((n.totient : ℝ) * α + 2) / (2 * n)) (1 - α)) := by ring

/-! ### Section 4: Theorem 1.1 — Fundamental Region Area Bounds and Limit for $\Psi_n$ -/

/-- **Theorem 1.1**: for every positive integer
`n` with `6 ≤ φ(n)`, sharp two-sided bounds on the fundamental-region area $A_{\Psi_n}$. -/
theorem fundamentalRegionArea_psiForm_bounds {n : ℕ} (hn : 6 ≤ n.totient) :
    (16 / 3 : ℝ) * Real.exp (-(2 * (n.divisors.card : ℝ) * Real.log n / (n.totient : ℝ))) <
      Polynomial.fundamentalRegionArea (psiForm n) ∧
    Polynomial.fundamentalRegionArea (psiForm n) <
      (2 : ℝ) ^ (4 / (n.totient : ℝ)) *
        Real.exp (2 * (n.divisors.card : ℝ) ^ 2 * Real.log n / (n.totient : ℝ)) *
        (16 / 3 +
          (2 : ℝ) ^ (1 - 4 / (n.totient : ℝ)) *
            ProbabilityTheory.beta (1 / 2) (1 / 2 - 2 / (n.totient : ℝ)) - 2 * Real.pi +
          ((2 / (n : ℝ)) * ProbabilityTheory.beta (1 / (n : ℝ)) (1 - 4 / (n.totient : ℝ)) - 2) -
          ((2 / (n : ℝ)) * ProbabilityTheory.beta (3 / (n : ℝ)) (1 - 4 / (n.totient : ℝ)) -
            2 / 3)) := by
  have hn3 : 3 ≤ n := three_le_of_four_le_totient (by omega)
  have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast (by omega : 0 < n.totient)
  have hphi6 : (6 : ℝ) ≤ (n.totient : ℝ) := by exact_mod_cast hn
  have harea : Polynomial.fundamentalRegionArea (psiForm n) =
      ∫ x : ℝ, |((psiPoly n).map (algebraMap ℚ ℝ)).eval x| ^ (-(4 / (n.totient : ℝ))) := by
    rw [Polynomial.fundamentalRegionArea_eq_integral (n := n.totient / 2) (by omega)
      (isHomogeneous_psiForm_half_totient hn3) (binaryFormClassicDiscr_psiForm_ne_zero (by omega))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_eval_psiForm_ofReal_one, natCast_half_totient hn3]
    congr 1; field_simp [hphi_pos.ne']; ring
  rw [harea]
  obtain ⟨hlo, hhi⟩ := psi_integral_bounds (n := n) (by omega) (α := 4 / (n.totient : ℝ))
    (div_lt_div_of_pos_right (by norm_num) hphi_pos)
    ((div_lt_one hphi_pos).mpr (by linarith))
  have hlo_eq : (4 + 16 / ((n.totient : ℝ) ^ 2 * (4 / (n.totient : ℝ)) ^ 2 - 4)) *
      Real.exp (-((n.divisors.card : ℝ) * Real.log n / 2) * (4 / (n.totient : ℝ))) =
      (16 / 3 : ℝ) * Real.exp (-(2 * (n.divisors.card : ℝ) * Real.log n / (n.totient : ℝ))) := by
    have h1 : (n.totient : ℝ) ^ 2 * (4 / (n.totient : ℝ)) ^ 2 - 4 = 12 := by
      field_simp [hphi_pos.ne']; ring
    have h2 : -((n.divisors.card : ℝ) * Real.log n / 2) * (4 / (n.totient : ℝ)) =
        -(2 * (n.divisors.card : ℝ) * Real.log n / (n.totient : ℝ)) := by ring
    rw [h1, h2]; norm_num
  have hhi_eq : (2 : ℝ) ^ (4 / (n.totient : ℝ)) *
        Real.exp (((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * (4 / (n.totient : ℝ))) *
        (4 + (2 : ℝ) ^ (1 - 4 / (n.totient : ℝ)) *
            ProbabilityTheory.beta ((1 - 4 / (n.totient : ℝ)) / 2) (1 / 2) - 2 * Real.pi +
          (2 / (n : ℝ)) *
            ProbabilityTheory.beta (((n.totient : ℝ) * (4 / (n.totient : ℝ)) - 2) / (2 * n))
              (1 - 4 / (n.totient : ℝ)) -
          (2 / (n : ℝ)) *
            ProbabilityTheory.beta (((n.totient : ℝ) * (4 / (n.totient : ℝ)) + 2) / (2 * n))
              (1 - 4 / (n.totient : ℝ))) =
      (2 : ℝ) ^ (4 / (n.totient : ℝ)) *
        Real.exp (2 * (n.divisors.card : ℝ) ^ 2 * Real.log n / (n.totient : ℝ)) *
        (16 / 3 +
          (2 : ℝ) ^ (1 - 4 / (n.totient : ℝ)) *
            ProbabilityTheory.beta (1 / 2) (1 / 2 - 2 / (n.totient : ℝ)) - 2 * Real.pi +
          ((2 / (n : ℝ)) * ProbabilityTheory.beta (1 / (n : ℝ)) (1 - 4 / (n.totient : ℝ)) - 2) -
          ((2 / (n : ℝ)) * ProbabilityTheory.beta (3 / (n : ℝ)) (1 - 4 / (n.totient : ℝ)) -
            2 / 3)) := by
    have he : ((n.divisors.card : ℝ) ^ 2 * Real.log n / 2) * (4 / (n.totient : ℝ)) =
        2 * (n.divisors.card : ℝ) ^ 2 * Real.log n / (n.totient : ℝ) := by ring
    have hb0 : ProbabilityTheory.beta ((1 - 4 / (n.totient : ℝ)) / 2) (1 / 2) =
        ProbabilityTheory.beta (1 / 2) (1 / 2 - 2 / (n.totient : ℝ)) := by
      rw [ProbabilityTheory.beta_comm]; congr 1; ring
    have hb1 : ((n.totient : ℝ) * (4 / (n.totient : ℝ)) - 2) / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
      rw [mul_div_cancel₀ _ hphi_pos.ne']; ring
    have hb2 : ((n.totient : ℝ) * (4 / (n.totient : ℝ)) + 2) / (2 * (n : ℝ)) = 3 / (n : ℝ) := by
      rw [mul_div_cancel₀ _ hphi_pos.ne']; ring
    rw [he, hb0, hb1, hb2]; ring
  rw [hlo_eq] at hlo
  rw [hhi_eq] at hhi
  exact ⟨hlo, hhi⟩

private lemma tendsto_totient_real_atTop :
    Tendsto (fun n : ℕ ↦ (n.totient : ℝ)) atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  exact tendsto_atTop_mono Nat.sqrt_half_le_totient hsqrt

private lemma tendsto_const_div_nat_mul_beta (k : ℝ) (hk : k ≠ 0) :
    Tendsto (fun n : ℕ ↦ (k / (n : ℝ)) *
      ProbabilityTheory.beta (k / (n : ℝ)) (1 - 4 / (n.totient : ℝ))) atTop (nhds 1) := by
  have hkn : Tendsto (fun n : ℕ ↦ k / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hkn_nhds : Tendsto (fun n : ℕ ↦ k / (n : ℝ)) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hkn, by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_ne_zero hk (Nat.cast_ne_zero.mpr (by omega))⟩
  have hG1 : Tendsto (fun n : ℕ ↦ (k / (n : ℝ)) * Real.Gamma (k / (n : ℝ))) atTop (nhds 1) :=
    Real.tendsto_self_mul_Gamma_nhds_zero.comp hkn_nhds
  have hcont_G1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma (s := 1) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      |>.continuousAt
  have h4phi : Tendsto (fun n : ℕ ↦ 4 / (n.totient : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_totient_real_atTop
  have hG2 : Tendsto (fun n : ℕ ↦ Real.Gamma (1 - 4 / (n.totient : ℝ))) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.Gamma_one] using
      hcont_G1.tendsto.comp (by simpa using tendsto_const_nhds.sub h4phi)
  have hG3 : Tendsto (fun n : ℕ ↦ Real.Gamma (k / (n : ℝ) + (1 - 4 / (n.totient : ℝ))))
      atTop (nhds 1) := by
    simpa [Function.comp_def, Real.Gamma_one] using
      hcont_G1.tendsto.comp (by
        simpa using hkn.add (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h4phi))
  have hlim := (hG1.mul hG2).div hG3 one_ne_zero
  rw [one_mul, div_one] at hlim
  exact hlim.congr fun n ↦ by dsimp only [Pi.div_apply]; rw [ProbabilityTheory.beta]; ring

/-- **Theorem 1.1 (, limit)**: $\lim_{n \to \infty} A_{\Psi_n} = 16/3$. -/
theorem tendsto_fundamentalRegionArea_psiForm :
    Filter.Tendsto (fun n : ℕ ↦ Polynomial.fundamentalRegionArea (psiForm n))
      Filter.atTop (nhds (16 / 3)) := by
  have h4phi : Tendsto (fun n : ℕ ↦ 4 / (n.totient : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_totient_real_atTop
  have h2phi : Tendsto (fun n : ℕ ↦ 2 / (n.totient : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_totient_real_atTop
  have hlo_exp : Tendsto
      (fun n : ℕ ↦ Real.exp (-(2 * (n.divisors.card : ℝ) * Real.log n / (n.totient : ℝ))))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ -(2 * (n.divisors.card : ℝ) * Real.log n / (n.totient : ℝ)))
        atTop (nhds 0) := by
      have h := Nat.tendsto_card_divisors_mul_log_div_totient.const_mul (-2)
      rw [mul_zero] at h
      exact h.congr fun n ↦ by ring
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  have hhi_exp : Tendsto
      (fun n : ℕ ↦ Real.exp (2 * (n.divisors.card : ℝ) ^ 2 * Real.log n / (n.totient : ℝ)))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 * (n.divisors.card : ℝ) ^ 2 * Real.log n / (n.totient : ℝ))
        atTop (nhds 0) := by
      have h := Nat.tendsto_card_divisors_sq_mul_log_div_totient.const_mul 2
      rw [mul_zero] at h
      exact h.congr fun n ↦ by ring
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  have hpow1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (4 / (n.totient : ℝ))) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp h4phi
  have hpow2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 - 4 / (n.totient : ℝ))) atTop (nhds 2) := by
    have h : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 - 4 / (n.totient : ℝ)))
        atTop (nhds ((2 : ℝ) ^ (1 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h4phi)
    rwa [Real.rpow_one] at h
  have hbeta_half : Tendsto
      (fun n : ℕ ↦ ProbabilityTheory.beta (1 / 2) (1 / 2 - 2 / (n.totient : ℝ)))
      atTop (nhds Real.pi) := by
    have hG_half : ContinuousAt Real.Gamma (1 / 2) :=
      (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hG_one : ContinuousAt Real.Gamma (1 / 2 + 1 / 2) :=
      (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hcont : ContinuousAt (fun x : ℝ ↦ ProbabilityTheory.beta (1 / 2) x) (1 / 2) := by
      change ContinuousAt
        (fun x : ℝ ↦ Real.Gamma (1 / 2) * Real.Gamma x / Real.Gamma (1 / 2 + x)) (1 / 2)
      exact (continuousAt_const.mul hG_half).div
        (hG_one.comp (continuous_const_add ((1 : ℝ) / 2)).continuousAt)
        (by norm_num [Real.Gamma_one])
    rw [← ProbabilityTheory.beta_half_half]
    exact hcont.tendsto.comp (by simpa using (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub h2phi)
  have hbeta1 : Tendsto
      (fun n : ℕ ↦ (2 / (n : ℝ)) * ProbabilityTheory.beta (1 / (n : ℝ))
        (1 - 4 / (n.totient : ℝ))) atTop (nhds 2) := by
    have h := (tendsto_const_div_nat_mul_beta 1 one_ne_zero).const_mul 2
    rw [mul_one] at h; exact h.congr fun n ↦ by ring
  have hbeta3 : Tendsto
      (fun n : ℕ ↦ (2 / (n : ℝ)) * ProbabilityTheory.beta (3 / (n : ℝ))
        (1 - 4 / (n.totient : ℝ))) atTop (nhds (2 / 3)) := by
    have h := (tendsto_const_div_nat_mul_beta 3 (by norm_num)).const_mul (2 / 3 : ℝ)
    rw [mul_one] at h; exact h.congr fun n ↦ by ring
  have hlo_lim : Tendsto
      (fun n : ℕ ↦ (16 / 3 : ℝ) *
        Real.exp (-(2 * (n.divisors.card : ℝ) * Real.log n / (n.totient : ℝ))))
      atTop (nhds (16 / 3)) := by
    simpa using hlo_exp.const_mul (16 / 3 : ℝ)
  have hhi_lim : Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ (4 / (n.totient : ℝ)) *
        Real.exp (2 * (n.divisors.card : ℝ) ^ 2 * Real.log n / (n.totient : ℝ)) *
        (16 / 3 +
          (2 : ℝ) ^ (1 - 4 / (n.totient : ℝ)) *
            ProbabilityTheory.beta (1 / 2) (1 / 2 - 2 / (n.totient : ℝ)) - 2 * Real.pi +
          ((2 / (n : ℝ)) * ProbabilityTheory.beta (1 / (n : ℝ)) (1 - 4 / (n.totient : ℝ)) - 2) -
          ((2 / (n : ℝ)) * ProbabilityTheory.beta (3 / (n : ℝ)) (1 - 4 / (n.totient : ℝ)) -
            2 / 3))) atTop (nhds (16 / 3)) := by
    have h := (hpow1.mul hhi_exp).mul
      (((((tendsto_const_nhds (x := (16 / 3 : ℝ))).add (hpow2.mul hbeta_half)).sub
        (tendsto_const_nhds (x := 2 * Real.pi))).add
        (hbeta1.sub (tendsto_const_nhds (x := (2 : ℝ))))).sub
        (hbeta3.sub (tendsto_const_nhds (x := (2 / 3 : ℝ)))))
    convert h using 2; ring
  have hev6 : ∀ᶠ n : ℕ in atTop, 6 ≤ n.totient := by
    filter_upwards [eventually_ge_atTop 72] with n hn
    have hle : (6 : ℝ) ≤ (n.totient : ℝ) :=
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by
        have : (72 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)).trans (Nat.sqrt_half_le_totient n)
    exact_mod_cast hle
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hev6] with n hn; exact (fundamentalRegionArea_psiForm_bounds hn).1.le
  · filter_upwards [hev6] with n hn; exact (fundamentalRegionArea_psiForm_bounds hn).2.le

/-! ### Section 5: Corollary 1.2 — Conjugacy Index $c(n)$ and Limit for $\Pi_n$ -/

/-- The reduced denominator $c(n)$ of $(n - 4) / (4n)$ in lowest terms, governing the identity
$\Pi_n = \Psi_{c(n)}$ across the five congruence classes modulo $16$. -/
def sinConjIndex (n : ℕ) : ℕ :=
  if n % 2 = 1 then 4 * n
  else if n % 4 = 2 then 2 * n
  else if n % 8 = 0 then n
  else if n % 16 = 12 then n / 2
  else n / 4

/-- Definitional unfolding lemma for `sinConjIndex`. -/
lemma sinConjIndex_def (n : ℕ) :
    sinConjIndex n =
      if n % 2 = 1 then 4 * n
      else if n % 4 = 2 then 2 * n
      else if n % 8 = 0 then n
      else if n % 16 = 12 then n / 2
      else n / 4 := by rfl

/-- For every `1 ≤ n`, `1 ≤ sinConjIndex n`. -/
theorem sinConjIndex_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sinConjIndex n := by
  rw [sinConjIndex_def]; split_ifs <;> omega

/-- For every `n`, `n / 4 ≤ sinConjIndex n`. -/
theorem sinConjIndex_ge_div_four (n : ℕ) : n / 4 ≤ sinConjIndex n := by
  rw [sinConjIndex_def]; split_ifs <;> omega

/-- `sinConjIndex n → ∞` as `n → ∞`. -/
theorem tendsto_sinConjIndex : Filter.Tendsto sinConjIndex Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro b
  refine ⟨4 * b, fun n hn ↦ ?_⟩
  have := sinConjIndex_ge_div_four n; omega

private lemma coprime_of_no_prime_dvd {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → False) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact h p hp (hpd.trans (Nat.gcd_dvd_left a b)) (hpd.trans (Nat.gcd_dvd_right a b))

/-- **Corollary 1.2 (minimal polynomial identity)**: for every `1 ≤ n`,
$\Pi_n(X) = \Psi_{c(n)}(X)$. -/
theorem piPoly_eq_psiPoly_sinConjIndex {n : ℕ} (hn : 1 ≤ n) :
    piPoly n = psiPoly (sinConjIndex n) := by
  rw [piPoly_def, psiPoly_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsin_eq : 2 * Real.sin (2 * Real.pi / n) =
      2 * Real.cos (2 * Real.pi * ((n : ℤ) - 4 : ℝ) / ((4 * n : ℕ) : ℝ)) := by
    rw [show 2 * Real.pi * ((n : ℤ) - 4 : ℝ) / ((4 * n : ℕ) : ℝ) = Real.pi / 2 - 2 * Real.pi / n by
      push_cast; field_simp [hn_pos.ne']; ring, Real.cos_pi_div_two_sub]
  rw [sinConjIndex_def]
  split_ifs with h1 h2 h3 h4
  · rw [hsin_eq]
    have hcop : Nat.Coprime ((n : ℤ) - 4).natAbs (4 * n) := by
      refine coprime_of_no_prime_dvd fun p hp hpa hpb ↦ ?_
      have hp_int : (p : ℤ) ∣ (n : ℤ) - 4 := Int.natCast_dvd.mpr hpa
      rcases hp.dvd_mul.mp hpb with hp4 | hpn
      · have hp2 : p = 2 := by
          have := Nat.le_of_dvd (by decide) hp4; have := hp.two_le; interval_cases p <;> omega
        subst hp2
        have : 2 ∣ n := Int.natCast_dvd_natCast.mp
          (by simpa using dvd_add hp_int (by decide : (2 : ℤ) ∣ 4))
        omega
      · have hp4' : p ∣ 4 := Int.natCast_dvd_natCast.mp
          (by simpa using dvd_sub (Int.natCast_dvd_natCast.mpr hpn) hp_int)
        have := Nat.le_of_dvd (by decide) hp4'; have := hp.two_le
        have hp2 : p = 2 := by interval_cases p <;> omega
        subst hp2; omega
    simpa [Int.cast_sub] using
      Polynomial.minpoly_two_mul_cos_two_pi_mul_div_eq (d := 4 * n) (by omega) hcop
  · set k : ℕ := n / 4
    have hnk : n = 4 * k + 2 := by omega
    have harg : 2 * Real.sin (2 * Real.pi / n) =
        2 * Real.cos (2 * Real.pi * ((2 * (k : ℤ) - 1 : ℤ) : ℝ) / ((2 * n : ℕ) : ℝ)) := by
      rw [hsin_eq]; congr 2; rw [hnk]; push_cast
      field_simp [show (4 * (k : ℝ) + 2) ≠ 0 by positivity]; ring
    rw [harg]
    have hcop : Nat.Coprime (2 * (k : ℤ) - 1).natAbs (2 * n) := by
      refine coprime_of_no_prime_dvd fun p hp hpa hpb ↦ ?_
      have hp_int : (p : ℤ) ∣ 2 * (k : ℤ) - 1 := Int.natCast_dvd.mpr hpa
      have hp_ne2 : p ≠ 2 := by
        rintro rfl; have : (2 : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_mul_right 2 (k : ℤ)) hp_int
        omega
      have hp_dvd : (p : ℤ) ∣ (2 * (k : ℤ) + 1) := by
        have h2n : 2 * n = 4 * (2 * k + 1) := by omega
        rw [h2n] at hpb
        rcases hp.dvd_mul.mp hpb with hp4 | hp2k1
        · have := Nat.le_of_dvd (by decide) hp4; have := hp.two_le; interval_cases p <;> omega
        · exact Int.natCast_dvd_natCast.mpr hp2k1
      have : p ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hp_dvd hp_int)
      have := Nat.le_of_dvd (by decide) this; have := hp.two_le; omega
    exact Polynomial.minpoly_two_mul_cos_two_pi_mul_div_eq (d := 2 * n) (by omega) hcop
  · set k : ℕ := n / 8
    have hnk : n = 8 * k := by omega
    have hk_pos : 1 ≤ k := by omega
    have harg : 2 * Real.sin (2 * Real.pi / n) =
        2 * Real.cos (2 * Real.pi * ((2 * (k : ℤ) - 1 : ℤ) : ℝ) / (n : ℝ)) := by
      rw [hsin_eq]; congr 2; rw [hnk]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]; ring
    rw [harg]
    have hcop : Nat.Coprime (2 * (k : ℤ) - 1).natAbs n := by
      refine coprime_of_no_prime_dvd fun p hp hpa hpb ↦ ?_
      have hp_int : (p : ℤ) ∣ 2 * (k : ℤ) - 1 := Int.natCast_dvd.mpr hpa
      have hp_ne2 : p ≠ 2 := by
        rintro rfl; have : (2 : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_mul_right 2 (k : ℤ)) hp_int
        omega
      rw [hnk] at hpb
      rcases hp.dvd_mul.mp hpb with hp8 | hpk
      · have := Nat.le_of_dvd (by decide) hp8; have := hp.two_le; interval_cases p <;> omega
      · have hpk' : (p : ℤ) ∣ 2 * (k : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpk) 2
        exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hpk' hp_int))
    exact Polynomial.minpoly_two_mul_cos_two_pi_mul_div_eq (d := n) hn hcop
  · set k : ℕ := n / 16
    have hnk : n = 16 * k + 12 := by omega
    have hn2 : n / 2 = 8 * k + 6 := by omega
    have harg : 2 * Real.sin (2 * Real.pi / n) =
        2 * Real.cos (2 * Real.pi * ((2 * (k : ℤ) + 1 : ℤ) : ℝ) / ((n / 2 : ℕ) : ℝ)) := by
      rw [hsin_eq]; congr 2; rw [hn2, hnk]; push_cast
      field_simp [show 4 * (16 * (k : ℝ) + 12) ≠ 0 by positivity,
        show 8 * (k : ℝ) + 6 ≠ 0 by positivity]; ring
    rw [harg]
    have hcop : Nat.Coprime (2 * (k : ℤ) + 1).natAbs (n / 2) := by
      refine coprime_of_no_prime_dvd fun p hp hpa hpb ↦ ?_
      have hp_int : (p : ℤ) ∣ 2 * (k : ℤ) + 1 := Int.natCast_dvd.mpr hpa
      have hp_ne2 : p ≠ 2 := by
        rintro rfl; have : (2 : ℤ) ∣ 1 := by simpa using dvd_sub hp_int (dvd_mul_right 2 (k : ℤ))
        omega
      have hpb' : (p : ℤ) ∣ 8 * (k : ℤ) + 6 := by
        exact_mod_cast (hn2 ▸ hpb)
      have hp2 : (p : ℤ) ∣ 2 := by
        have hsub : 8 * (k : ℤ) + 6 - 4 * (2 * (k : ℤ) + 1) = 2 := by ring
        rw [← hsub]; exact dvd_sub hpb' (dvd_mul_of_dvd_right hp_int 4)
      have : p ∣ 2 := Int.natCast_dvd_natCast.mp hp2
      have := Nat.le_of_dvd (by decide) this; have := hp.two_le; omega
    exact Polynomial.minpoly_two_mul_cos_two_pi_mul_div_eq (d := n / 2) (by omega) hcop
  · set k : ℕ := n / 16
    have hnk : n = 16 * k + 4 := by omega
    have hn4 : n / 4 = 4 * k + 1 := by omega
    have harg : 2 * Real.sin (2 * Real.pi / n) =
        2 * Real.cos (2 * Real.pi * ((k : ℤ) : ℝ) / ((n / 4 : ℕ) : ℝ)) := by
      rw [hsin_eq]; congr 2; rw [hn4, hnk]; push_cast
      field_simp [show 4 * (16 * (k : ℝ) + 4) ≠ 0 by positivity,
        show 4 * (k : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [harg]
    have hcop : Nat.Coprime (k : ℤ).natAbs (n / 4) := by
      rw [Int.natAbs_natCast, hn4]
      refine coprime_of_no_prime_dvd fun p hp hpa hpb ↦ ?_
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpa 4)).mp hpb)
    exact Polynomial.minpoly_two_mul_cos_two_pi_mul_div_eq (d := n / 4) (by omega) hcop

/-- **Corollary 1.2 (, binary form identity)**: for every `1 ≤ n`,
$\Pi_n(X_0, X_1) = \Psi_{c(n)}(X_0, X_1)$. -/
theorem piForm_eq_psiForm_sinConjIndex {n : ℕ} (hn : 1 ≤ n) :
    piForm n = psiForm (sinConjIndex n) := by
  rw [piForm_def, psiForm_def, piPoly_eq_psiPoly_sinConjIndex hn]

/-- For every `1 ≤ n`, $A_{\Pi_n} = A_{\Psi_{c(n)}}$. -/
theorem fundamentalRegionArea_piForm_eq {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.fundamentalRegionArea (piForm n) =
      Polynomial.fundamentalRegionArea (psiForm (sinConjIndex n)) :=
  congrArg Polynomial.fundamentalRegionArea (piForm_eq_psiForm_sinConjIndex hn)

/-- **Corollary 1.2 (, limit)**: $\lim_{n \to \infty} A_{\Pi_n} = 16/3$. -/
theorem tendsto_fundamentalRegionArea_piForm :
    Filter.Tendsto (fun n : ℕ ↦ Polynomial.fundamentalRegionArea (piForm n))
      Filter.atTop (nhds (16 / 3)) := by
  refine (tendsto_fundamentalRegionArea_psiForm.comp tendsto_sinConjIndex).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (fundamentalRegionArea_piForm_eq hn).symm

/-! ### Section 6: Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Congruence class `n ≡ 1 (mod 2)`: `sinConjIndex 1 = 4`. -/
theorem sinConjIndex_one : sinConjIndex 1 = 4 := by rw [sinConjIndex_def]; decide

/-- Congruence class `n ≡ 2 (mod 4)`: `sinConjIndex 2 = 4`. -/
theorem sinConjIndex_two : sinConjIndex 2 = 4 := by rw [sinConjIndex_def]; decide

/-- Congruence class `n ≡ 4 (mod 16)`: `sinConjIndex 4 = 1`. -/
theorem sinConjIndex_four : sinConjIndex 4 = 1 := by rw [sinConjIndex_def]; decide

/-- Congruence class `n ≡ 0 (mod 8)`: `sinConjIndex 8 = 8`. -/
theorem sinConjIndex_eight : sinConjIndex 8 = 8 := by rw [sinConjIndex_def]; decide

/-- Congruence class `n ≡ 12 (mod 16)`: `sinConjIndex 12 = 6`. -/
theorem sinConjIndex_twelve : sinConjIndex 12 = 6 := by rw [sinConjIndex_def]; decide

/-- Concrete binary-form conjugacy witness: $\Pi_5(X_0, X_1) = \Psi_{20}(X_0, X_1)$. -/
theorem piForm_five_eq_psiForm_twenty : piForm 5 = psiForm 20 := by
  rw [piForm_eq_psiForm_sinConjIndex (by decide), sinConjIndex_def]; norm_num

/-- Concrete cubic non-vacuity witness at `n = 7` (`φ(7) = 6`, degree `3`):
the classical discriminant of $\Psi_7$ is nonzero. -/
theorem binaryFormClassicDiscr_psiForm_seven_ne_zero :
    Polynomial.binaryFormClassicDiscr 3 (psiForm 7) ≠ 0 := by
  have hphi : Nat.totient 7 = 6 := by decide
  have h := binaryFormClassicDiscr_psiForm_ne_zero (n := 7) (by omega)
  rwa [hphi] at h

/-- Concrete cubic non-vacuity witness at `n = 7` (`φ(7) = 6`, `d(7) = 2`, degree `3`):
explicit strict two-sided area bounds on $A_{\Psi_7}$. -/
theorem fundamentalRegionArea_psiForm_seven_bounds :
    (16 / 3 : ℝ) * Real.exp (-(2 * Real.log 7 / 3)) <
      Polynomial.fundamentalRegionArea (psiForm 7) ∧
    Polynomial.fundamentalRegionArea (psiForm 7) <
      (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.exp (4 * Real.log 7 / 3) *
        (16 / 3 +
          (2 : ℝ) ^ ((1 : ℝ) / 3) * ProbabilityTheory.beta (1 / 2) (1 / 6) - 2 * Real.pi +
          ((2 / 7 : ℝ) * ProbabilityTheory.beta (1 / 7) (1 / 3) - 2) -
          ((2 / 7 : ℝ) * ProbabilityTheory.beta (3 / 7) (1 / 3) - 2 / 3)) := by
  have hphi : Nat.totient 7 = 6 := by decide
  have hdiv : (Nat.divisors 7).card = 2 := by decide
  have h := fundamentalRegionArea_psiForm_bounds (n := 7) (by omega)
  rw [hphi, hdiv] at h
  norm_num at h
  rw [show (4 : ℝ) * Real.log 7 / 6 = 2 * Real.log 7 / 3 by ring,
    show (8 : ℝ) * Real.log 7 / 6 = 4 * Real.log 7 / 3 by ring] at h
  exact h

end Papers.arxiv_2012_13274
