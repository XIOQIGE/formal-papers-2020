module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import PaperLib.Analysis.MvPolynomial.SphericalBernstein
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Cartesian Real Scalar Spherical Harmonics on $\mathbb{S}^2$

Formalizes the scalar spherical harmonic theory in Section 2.3 and Section 2.4 of
Kathryn P. Drake and Grady B. Wright, *A stable algorithm for divergence-free radial basis
functions in the flat limit* (`arXiv:2001.04557v2`).

Specifically, we construct the globally smooth ($C^\infty$) Cartesian real scalar spherical
harmonics `SphericalHarmonic.cartesianRealHarmonic` matching Eq. (8) on $\mathbb{S}^2$, prove their
polar equivalence with `SphericalHarmonic.sphericalHarmonicRe` and
`SphericalHarmonic.sphericalHarmonicIm` as well as the exact `Real.arctan` formula of Eq. (8) on
the open hemisphere $x_0 > 0$, realize them both as ambient polynomials
(`SphericalHarmonic.cartesianRealHarmonicMvPoly`) and as homogeneous harmonic polynomials
(`SphericalHarmonic.solidRealHarmonicMvPoly`), establish the Laplace–Beltrami eigenvalue
$-\mu(\mu + 1)$ weakly on $L^p(\mathbb{S}^2)$ and pointwise via the Casimir operator, prove the
halved-order real addition theorem underlying Eq. (13), compute exact $L^2(\mathbb{S}^2)$ inner
products, exhibit the normalization discrepancy between Eq. (8) and Eq. (9) on $Y_1^1$, and prove
full $L^2(\mathbb{S}^2)$ orthonormality and completeness for the unit-normalized basis
`SphericalHarmonic.unitCartesianRealHarmonic`.

## Main declarations

* `SphericalHarmonic.cartesianRealHarmonic`, `SphericalHarmonic.contDiff_cartesianRealHarmonic`,
  `SphericalHarmonic.cartesianRealHarmonic_polar_of_nonneg`,
  `SphericalHarmonic.cartesianRealHarmonic_polar_of_neg`,
  `SphericalHarmonic.cartesianRealHarmonic_eq_arctan_of_nonneg`,
  `SphericalHarmonic.cartesianRealHarmonic_eq_arctan_of_neg`: smooth Cartesian real spherical
  harmonics, polar coordinate bridges, and open-hemisphere `Real.arctan` formulas.
* `SphericalHarmonic.azimuthalReImMvPoly`, `SphericalHarmonic.cartesianRealHarmonicMvPoly`,
  `SphericalHarmonic.solidRealHarmonicMvPoly`,
  `SphericalHarmonic.solidRealHarmonicMvPoly_mem_harmonicSubmodule`,
  `SphericalHarmonic.aeval_solidRealHarmonicMvPoly_sphere`,
  `SphericalHarmonic.aeval_angularDeriv_solidRealHarmonicMvPoly_sphere`,
  `SphericalHarmonic.cartesianRealHarmonicSphere`,
  `SphericalHarmonic.cartesianRealHarmonicSphere_mem_sphericalHarmonicSubmodule`,
  `SphericalHarmonic.hasWeakSphereLaplaceBeltrami_cartesianRealHarmonic`,
  `SphericalHarmonic.sum_sq_angularDeriv_cartesianRealHarmonicMvPoly_sphere`: polynomial
  realizations, harmonicity via the $k$-th derivative Legendre ODE, and the $-\mu(\mu + 1)$
  Laplace–Beltrami eigenvalue.
* `SphericalHarmonic.halvedOrderWeight`,
  `SphericalHarmonic.sum_halvedOrderWeight_cartesianRealHarmonic_mul`: halved-order weight and real
  spherical harmonic addition theorem.
* `SphericalHarmonic.integral_toSphere_cartesianRealHarmonic_mul`,
  `SphericalHarmonic.integral_toSphere_cartesianRealHarmonic_one_one_sq`,
  `SphericalHarmonic.tsum_unweighted_cartesianRealHarmonic_one_one_ne_self`: exact
  $L^2(\mathbb{S}^2)$ inner products and counterexample to the unweighted expansion in Eq. (9).
* `SphericalHarmonic.unitCartesianRealHarmonic`,
  `SphericalHarmonic.unitCartesianRealHarmonicSphere`,
  `SphericalHarmonic.unitCartesianRealHarmonicLp`,
  `SphericalHarmonic.integral_toSphere_unitCartesianRealHarmonic_mul`,
  `SphericalHarmonic.linearIndependent_unitCartesianRealHarmonicSphere`,
  `SphericalHarmonic.span_unitCartesianRealHarmonicSphere_eq`,
  `SphericalHarmonic.unitCartesianRealHarmonicHilbertBasis`,
  `SphericalHarmonic.hasSum_degree_unitCartesianRealHarmonicLp`: repaired unit-orthonormal real
  spherical harmonics and $L^2(\mathbb{S}^2)$ completeness.

## Source correspondence

* Section 2.3 (`arXiv:2001.04557v2`, line 489,
  $\Delta_{\mathbb{S}^2} Y_\mu^\nu = -\mu(\mu + 1) Y_\mu^\nu$):
  `solidRealHarmonicMvPoly_mem_harmonicSubmodule`,
  `cartesianRealHarmonicSphere_mem_sphericalHarmonicSubmodule`,
  `hasWeakSphereLaplaceBeltrami_cartesianRealHarmonic`,
  `sum_sq_angularDeriv_cartesianRealHarmonicMvPoly_sphere`.
* Section 2.3, Eq. (8): `cartesianRealHarmonic`,
  `cartesianRealHarmonic_polar_of_nonneg`, `cartesianRealHarmonic_polar_of_neg`,
  `cartesianRealHarmonic_eq_arctan_of_nonneg`, `cartesianRealHarmonic_eq_arctan_of_neg`,
  `cartesianRealHarmonic_eq_arctan`.
* Section 2.3, Eq. (9): `integral_toSphere_cartesianRealHarmonic_mul`,
  `unitCartesianRealHarmonic`, `integral_toSphere_unitCartesianRealHarmonic_mul`,
  `unitCartesianRealHarmonicHilbertBasis`, `hasSum_degree_unitCartesianRealHarmonicLp`.
* Section 2.4, Eq. (13) (halved-order sum $\sideset{}{'}\sum_{\nu=-\mu}^\mu$):
  `halvedOrderWeight`, `sum_halvedOrderWeight_cartesianRealHarmonic_mul`.

## Formalization notes

* Normalization discrepancy between Eq. (8) and Eq. (9) in
  `arXiv:2001.04557v2` (Section 2.3, lines 490–501): Eq. (8) defines $Y_\mu^\nu$ for all
  $-\mu \le \nu \le \mu$ with prefactor $\sqrt{(2\mu + 1)/(4\pi)}\sqrt{(\mu - \nu)!/(\mu + \nu)!}$
  and without a $\sqrt{2}$ factor on the $\nu \ne 0$ cosine/sine modes (following the convention of
  Fornberg–Piret 2007 used with the halved $\nu = 0$ summation $\sideset{}{'}\sum$ in Eq. (13)).
  Under the standard surface measure $dS$ on $\mathbb{S}^2$, modes with $\nu \ne 0$ have squared
  $L^2(\mathbb{S}^2)$ norm $1 / 2$ rather than $1$
  (`integral_toSphere_cartesianRealHarmonic_one_one_sq`), so the unweighted expansion in Eq. (9)
  evaluates to $\frac{1}{2} Y_1^1 \ne Y_1^1$ on $f = Y_1^1$
  (`tsum_unweighted_cartesianRealHarmonic_one_one_ne_self`). Multiplying $\nu \ne 0$ modes by
  $\sqrt{2}$ (`unitCartesianRealHarmonic`) restores unit $L^2(\mathbb{S}^2)$ orthonormality and the
  expansion of Eq. (9) (`hasSum_degree_unitCartesianRealHarmonicLp`).
-/

@[expose] public section

namespace Papers.arxiv_2001_04557
open _root_.SphericalHarmonic


noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology
namespace SphericalHarmonic
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Section 1: Smooth Cartesian Real Spherical Harmonics -/

/-- Smooth real-valued Cartesian scalar spherical harmonic $Y_\mu^\nu(x)$ on $\mathbb{R}^3$,
extended smoothly across the polar axis via the real and imaginary parts of
$(x_0 + i x_1)^{|\nu|}$ and zero for $|\nu| > \mu$. -/
def cartesianRealHarmonic (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : ℝ :=
  if |ν| ≤ (μ : ℤ) then
    let m := ν.natAbs
    let pv := ((Polynomial.derivative^[m]) (Polynomial.legendre μ)).eval (x 2)
    let zxy : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
    if 0 ≤ ν then (-1 : ℝ) ^ m * normFactor μ (m : ℤ) * pv * (zxy ^ m).re
    else normFactor μ (m : ℤ) * pv * (zxy ^ m).im
  else 0

/-- Definitional unfolding of `SphericalHarmonic.cartesianRealHarmonic`. -/
lemma cartesianRealHarmonic_def (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    cartesianRealHarmonic μ ν x =
      if |ν| ≤ (μ : ℤ) then
        let m := ν.natAbs
        let pv := ((Polynomial.derivative^[m]) (Polynomial.legendre μ)).eval (x 2)
        let zxy : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
        if 0 ≤ ν then (-1 : ℝ) ^ m * normFactor μ (m : ℤ) * pv * (zxy ^ m).re
        else normFactor μ (m : ℤ) * pv * (zxy ^ m).im
      else 0 := rfl
@[simp, grind =] theorem cartesianRealHarmonic_eq_zero_of_lt {μ : ℕ} {ν : ℤ}
    (hν : ν < -(μ : ℤ)) (x : Fin 3 → ℝ) : cartesianRealHarmonic μ ν x = 0 := by
  simp only [cartesianRealHarmonic_def, show ¬|ν| ≤ (μ : ℤ) by rw [abs_le]; omega, ↓reduceIte]
@[simp, grind =] theorem cartesianRealHarmonic_eq_zero_of_gt {μ : ℕ} {ν : ℤ}
    (hν : (μ : ℤ) < ν) (x : Fin 3 → ℝ) : cartesianRealHarmonic μ ν x = 0 := by
  simp only [cartesianRealHarmonic_def, show ¬|ν| ≤ (μ : ℤ) by rw [abs_le]; omega, ↓reduceIte]
/-- Vanishing of `cartesianRealHarmonic μ ν` outside `|ν| ≤ μ`. -/
theorem cartesianRealHarmonic_eq_zero_of_abs_gt {μ : ℕ} {ν : ℤ} (hν : (μ : ℤ) < |ν|)
    (x : Fin 3 → ℝ) : cartesianRealHarmonic μ ν x = 0 := by
  simp only [cartesianRealHarmonic_def, not_le_of_gt hν, ↓reduceIte]
@[simp, grind =] theorem cartesianRealHarmonic_zero_right (μ : ℕ) (x : Fin 3 → ℝ) :
    cartesianRealHarmonic μ 0 x =
      Real.sqrt ((2 * (μ : ℝ) + 1) / (4 * π)) * (Polynomial.legendre μ).eval (x 2) := by
  simp [cartesianRealHarmonic_def]
private lemma contDiff_poly_eval (P : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ P.eval t) := by
  rw [show (fun t : ℝ ↦ P.eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i from
    funext P.eval_eq_sum_range]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
/-- Global $C^\infty$ smoothness of `cartesianRealHarmonic μ ν` on `Fin 3 → ℝ`. -/
theorem contDiff_cartesianRealHarmonic (μ : ℕ) (ν : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (cartesianRealHarmonic μ ν) := by
  by_cases hν : |ν| ≤ (μ : ℤ)
  · set m := ν.natAbs
    set P : Polynomial ℝ := (Polynomial.derivative^[m]) (Polynomial.legendre μ)
    have hproj (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦ x i) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i
    have hP : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦ P.eval (x 2)) :=
      (contDiff_poly_eval P).comp (hproj 2)
    have hz : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Fin 3 → ℝ ↦ ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m) :=
      ((Complex.ofRealCLM.contDiff.comp (hproj 0)).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hproj 1)))).pow m
    by_cases h0 : 0 ≤ ν
    · rw [show cartesianRealHarmonic μ ν = fun x ↦ (-1 : ℝ) ^ m * normFactor μ (m : ℤ) *
          P.eval (x 2) * Complex.reCLM (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m) by
        ext x; simp [cartesianRealHarmonic_def, hν, h0, m, P]]
      exact (contDiff_const.mul hP).mul (Complex.reCLM.contDiff.comp hz)
    · rw [show cartesianRealHarmonic μ ν = fun x ↦ normFactor μ (m : ℤ) * P.eval (x 2) *
          Complex.imCLM (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m) by
        ext x; simp [cartesianRealHarmonic_def, hν, h0, m, P]]
      exact (contDiff_const.mul hP).mul (Complex.imCLM.contDiff.comp hz)
  · rw [show cartesianRealHarmonic μ ν = fun _ ↦ 0 by
      ext x; simp [cartesianRealHarmonic_def, hν]]
    exact contDiff_const

/-- Continuity of `cartesianRealHarmonic μ ν` on `Fin 3 → ℝ`. -/
theorem continuous_cartesianRealHarmonic (μ : ℕ) (ν : ℤ) :
    Continuous (cartesianRealHarmonic μ ν) :=
  (contDiff_cartesianRealHarmonic μ ν).continuous

/-- Degree-$0$ closed form: $Y_0^0(x) = \sqrt{1 / (4\pi)}$. -/
@[grind =] theorem cartesianRealHarmonic_zero_zero (x : Fin 3 → ℝ) :
    cartesianRealHarmonic 0 0 x = Real.sqrt (1 / (4 * π)) := by simp
private lemma normFactor_one_one : normFactor 1 1 = Real.sqrt (3 / (8 * π)) := by
  rw [normFactor_of_abs_le (by norm_num)]; congr 1; norm_num [Nat.factorial]; ring
/-- Closed form $Y_1^{-1}(x) = \sqrt{3 / (8\pi)}\,x_1$. -/
theorem cartesianRealHarmonic_one_neg_one (x : Fin 3 → ℝ) :
    cartesianRealHarmonic 1 (-1) x = Real.sqrt (3 / (8 * π)) * x 1 := by
  simp only [cartesianRealHarmonic_def, show |(-1 : ℤ)| ≤ (1 : ℤ) by norm_num, ↓reduceIte,
    show ¬(0 : ℤ) ≤ -1 by norm_num, show (-1 : ℤ).natAbs = 1 by rfl, Nat.cast_one,
    Function.iterate_one, Polynomial.legendre_one, Polynomial.derivative_X, Polynomial.eval_one,
    pow_one, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    Complex.I_im]
  rw [normFactor_one_one]; ring
/-- Closed form $Y_1^0(x) = \sqrt{3 / (4\pi)}\,x_2$. -/
theorem cartesianRealHarmonic_one_zero (x : Fin 3 → ℝ) :
    cartesianRealHarmonic 1 0 x = Real.sqrt (3 / (4 * π)) * x 2 := by
  simp only [cartesianRealHarmonic_zero_right, Nat.cast_one, Polynomial.legendre_one,
    Polynomial.eval_X]; ring_nf

/-- Closed form $Y_1^1(x) = -\sqrt{3 / (8\pi)}\,x_0$. -/
theorem cartesianRealHarmonic_one_one (x : Fin 3 → ℝ) :
    cartesianRealHarmonic 1 1 x = -Real.sqrt (3 / (8 * π)) * x 0 := by
  simp only [cartesianRealHarmonic_def, show |(1 : ℤ)| ≤ (1 : ℤ) by norm_num, ↓reduceIte,
    show (0 : ℤ) ≤ 1 by norm_num, show (1 : ℤ).natAbs = 1 by rfl, Nat.cast_one,
    Function.iterate_one, Polynomial.legendre_one, Polynomial.derivative_X, Polynomial.eval_one,
    pow_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  rw [normFactor_one_one]; ring
private lemma complex_polar_pow (r θ : ℝ) (m : ℕ) :
    (((r * Real.cos θ : ℝ) : ℂ) + Complex.I * ((r * Real.sin θ : ℝ) : ℂ)) ^ m =
      ((r ^ m * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) +
        Complex.I * ((r ^ m * Real.sin ((m : ℝ) * θ) : ℝ) : ℂ) := by
  rw [show ((r * Real.cos θ : ℝ) : ℂ) + Complex.I * ((r * Real.sin θ : ℝ) : ℂ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring,
    mul_pow, ← Complex.exp_nat_mul,
    show (m : ℂ) * ((θ : ℂ) * Complex.I) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- Polar-coordinate equivalence for nonnegative order `0 ≤ ν`: for any azimuth `θ : ℝ` and
colatitude `φ ∈ [0, π]`, `cartesianRealHarmonic μ ν` agrees with `sphericalHarmonicRe μ ν θ φ`. -/
theorem cartesianRealHarmonic_polar_of_nonneg (μ : ℕ) {ν : ℤ} (hν : 0 ≤ ν) (θ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 π) :
    cartesianRealHarmonic μ ν ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ] =
      sphericalHarmonicRe μ ν θ φ := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hν
  by_cases hm : m ≤ μ
  · have habs : |(m : ℤ)| ≤ (μ : ℤ) := by
      rw [abs_of_nonneg (Int.natCast_nonneg m)]; exact_mod_cast hm
    rw [cartesianRealHarmonic_def, ite_eq_left habs]
    simp only [Int.natAbs_natCast, Int.natCast_nonneg, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hpow := congr_arg Complex.re (complex_polar_pow (Real.sin φ) θ m)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero] at hpow
    rw [hpow, sphericalHarmonicRe_eq, Real.assocLegendre_cos μ (m : ℤ) hφ]
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast, Int.cast_natCast]; ring
  · have hgt : (μ : ℤ) < (m : ℤ) := by exact_mod_cast not_le.mp hm
    rw [cartesianRealHarmonic_eq_zero_of_gt hgt, sphericalHarmonicRe_eq_zero_of_gt hgt]

/-- Polar-coordinate equivalence for negative order `ν < 0`: for any azimuth `θ : ℝ` and
colatitude `φ ∈ [0, π]`, `cartesianRealHarmonic μ ν` equals `-sphericalHarmonicIm μ ν θ φ`. -/
theorem cartesianRealHarmonic_polar_of_neg (μ : ℕ) {ν : ℤ} (hν : ν < 0) (θ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 π) :
    cartesianRealHarmonic μ ν ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ] =
      -sphericalHarmonicIm μ ν θ φ := by
  obtain ⟨m, _, rfl⟩ : ∃ m : ℕ, 0 < m ∧ ν = -(m : ℤ) :=
    ⟨ν.natAbs, Int.natAbs_pos.mpr hν.ne, by omega⟩
  by_cases hm : m ≤ μ
  · have habs : |-(m : ℤ)| ≤ (μ : ℤ) := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg m)]; exact_mod_cast hm
    rw [cartesianRealHarmonic_def, ite_eq_left habs]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, not_le_of_gt hν, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hpow := congr_arg Complex.im (complex_polar_pow (Real.sin φ) θ m)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_re, zero_add] at hpow
    rw [hpow, sphericalHarmonicIm_eq, Real.assocLegendre_cos μ (-(m : ℤ)) hφ]
    simp only [not_le_of_gt hν, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg,
      Int.cast_natCast, neg_mul, Real.sin_neg]
    linear_combination -(((Polynomial.derivative^[m]) (Polynomial.legendre μ)).eval (Real.cos φ) *
      Real.sin φ ^ m * Real.sin ((m : ℝ) * θ) * normFactor_neg_mul_factorial_ratio hm)
  · have hlt : -(m : ℤ) < -(μ : ℤ) := by omega
    rw [cartesianRealHarmonic_eq_zero_of_lt hlt, sphericalHarmonicIm_eq_zero_of_lt hlt, neg_zero]

/-- Polar-coordinate equivalence for negative order `ν < 0` in terms of positive order `ν.natAbs`:
`cartesianRealHarmonic μ ν` equals `(-1) ^ ν.natAbs * sphericalHarmonicIm μ (ν.natAbs : ℤ) θ φ`. -/
theorem cartesianRealHarmonic_polar_of_neg_eq_natAbs (μ : ℕ) {ν : ℤ} (hν : ν < 0) (θ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 π) :
    cartesianRealHarmonic μ ν ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ] =
      (-1 : ℝ) ^ ν.natAbs * sphericalHarmonicIm μ (ν.natAbs : ℤ) θ φ := by
  rw [cartesianRealHarmonic_polar_of_neg μ hν θ hφ]
  have h1 : ν = -(ν.natAbs : ℤ) := by omega
  conv_lhs => rw [h1, sphericalHarmonicIm_neg, zpow_natCast, neg_neg]

/-- Combined polar-coordinate equivalence for `cartesianRealHarmonic` for all orders `ν : ℤ`. -/
theorem cartesianRealHarmonic_polar (μ : ℕ) (ν : ℤ) (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    cartesianRealHarmonic μ ν ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ] =
      if 0 ≤ ν then sphericalHarmonicRe μ ν θ φ else -sphericalHarmonicIm μ ν θ φ := by
  split_ifs with hν
  · exact cartesianRealHarmonic_polar_of_nonneg μ hν θ hφ
  · exact cartesianRealHarmonic_polar_of_neg μ (not_le.mp hν) θ hφ
private lemma open_hemisphere_polar {x : Fin 3 → ℝ}
    (hsphere : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hx0 : 0 < x 0) :
    let θ := Real.arctan (x 1 / x 0)
    let r := Real.sqrt (1 - x 2 ^ 2)
    x 0 = r * Real.cos θ ∧ x 1 = r * Real.sin θ ∧
      ∀ m : ℕ, r ^ m = (1 - x 2 ^ 2) ^ ((m : ℝ) / 2) := by
  intro θ r
  have h1x2 : 1 - x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by linarith
  have hnn : 0 ≤ 1 - x 2 ^ 2 := by rw [h1x2]; positivity
  have hden : Real.sqrt (1 + (x 1 / x 0) ^ 2) = r / x 0 := by
    rw [show 1 + (x 1 / x 0) ^ 2 = (1 - x 2 ^ 2) / x 0 ^ 2 by rw [h1x2]; field_simp [hx0.ne'],
      Real.sqrt_div hnn, Real.sqrt_sq hx0.le]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by rw [h1x2]; positivity)
  refine ⟨by rw [Real.cos_arctan, hden]; field_simp [hx0.ne', hr_pos.ne'],
    by rw [Real.sin_arctan, hden]; field_simp [hx0.ne', hr_pos.ne'], fun m ↦ ?_⟩
  rw [show r = (1 - x 2 ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
    ← Real.rpow_natCast _ m, ← Real.rpow_mul hnn,
    show (1 / 2 : ℝ) * (m : ℝ) = (m : ℝ) / 2 by ring]

/-- Exact Cartesian `Real.arctan` formula for `0 ≤ ν` on the open hemisphere
`x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1` with `0 < x 0` and `|ν| ≤ μ`. -/
theorem cartesianRealHarmonic_eq_arctan_of_nonneg {μ : ℕ} {ν : ℤ} (hν : |ν| ≤ (μ : ℤ))
    (hν0 : 0 ≤ ν) {x : Fin 3 → ℝ} (hsphere : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hx0 : 0 < x 0) :
    cartesianRealHarmonic μ ν x =
      normFactor μ ν * Real.assocLegendre μ ν (x 2) *
        Real.cos ((ν : ℝ) * Real.arctan (x 1 / x 0)) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hν0
  obtain ⟨hx0_eq, hx1_eq, hr_pow⟩ := open_hemisphere_polar hsphere hx0
  set θ := Real.arctan (x 1 / x 0)
  rw [cartesianRealHarmonic_def, ite_eq_left hν]
  simp only [Int.natAbs_natCast, Int.natCast_nonneg, ↓reduceIte]
  have hpow := congr_arg Complex.re (complex_polar_pow (Real.sqrt (1 - x 2 ^ 2)) θ m)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_zero] at hpow
  rw [hx0_eq, hx1_eq, hpow, hr_pow m, Real.assocLegendre_natCast, Int.cast_natCast]; ring
/-- Exact Cartesian `Real.arctan` formula for `ν < 0` on the open hemisphere
`x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1` with `0 < x 0` and `|ν| ≤ μ`. -/
theorem cartesianRealHarmonic_eq_arctan_of_neg {μ : ℕ} {ν : ℤ} (hν : |ν| ≤ (μ : ℤ))
    (hν0 : ν < 0) {x : Fin 3 → ℝ} (hsphere : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hx0 : 0 < x 0) :
    cartesianRealHarmonic μ ν x =
      normFactor μ ν * Real.assocLegendre μ ν (x 2) *
        Real.sin (-(ν : ℝ) * Real.arctan (x 1 / x 0)) := by
  obtain ⟨m, _, rfl⟩ : ∃ m : ℕ, 0 < m ∧ ν = -(m : ℤ) :=
    ⟨ν.natAbs, Int.natAbs_pos.mpr hν0.ne, by omega⟩
  have hm : m ≤ μ := by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg m)] at hν; exact_mod_cast hν
  obtain ⟨hx0_eq, hx1_eq, hr_pow⟩ := open_hemisphere_polar hsphere hx0
  set θ := Real.arctan (x 1 / x 0)
  rw [cartesianRealHarmonic_def, ite_eq_left hν]
  simp only [Int.natAbs_neg, Int.natAbs_natCast, not_le_of_gt hν0, ↓reduceIte]
  have hpow := congr_arg Complex.im (complex_polar_pow (Real.sqrt (1 - x 2 ^ 2)) θ m)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_re, zero_add] at hpow
  rw [hx0_eq, hx1_eq, hpow, hr_pow m, Real.assocLegendre_neg_natCast, Int.cast_neg,
    Int.cast_natCast, neg_neg]
  linear_combination -(((Polynomial.derivative^[m]) (Polynomial.legendre μ)).eval (x 2) *
    (1 - x 2 ^ 2) ^ ((m : ℝ) / 2) * Real.sin ((m : ℝ) * θ) * normFactor_neg_mul_factorial_ratio hm)

/-- Combined Cartesian `Real.arctan` formula on the open hemisphere `0 < x 0` for `|ν| ≤ μ`. -/
theorem cartesianRealHarmonic_eq_arctan {μ : ℕ} {ν : ℤ} (hν : |ν| ≤ (μ : ℤ))
    {x : Fin 3 → ℝ} (hsphere : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hx0 : 0 < x 0) :
    cartesianRealHarmonic μ ν x =
      if 0 ≤ ν then
        normFactor μ ν * Real.assocLegendre μ ν (x 2) *
          Real.cos ((ν : ℝ) * Real.arctan (x 1 / x 0))
      else
        normFactor μ ν * Real.assocLegendre μ ν (x 2) *
          Real.sin (-(ν : ℝ) * Real.arctan (x 1 / x 0)) := by
  split_ifs with hν0
  · exact cartesianRealHarmonic_eq_arctan_of_nonneg hν hν0 hsphere hx0
  · exact cartesianRealHarmonic_eq_arctan_of_neg hν (not_le.mp hν0) hsphere hx0

/-! ## Section 2: Harmonic Polynomial Realization and Laplace–Beltrami Eigenvalue -/

/-- Pair of homogeneous harmonic polynomials
$(\mathrm{Re}(X_0 + i X_1)^m, \mathrm{Im}(X_0 + i X_1)^m)$ in `MvPolynomial (Fin 3) ℝ`. -/
def azimuthalReImMvPoly : ℕ → MvPolynomial (Fin 3) ℝ × MvPolynomial (Fin 3) ℝ
  | 0 => (1, 0)
  | m + 1 =>
    let p := azimuthalReImMvPoly m
    (MvPolynomial.X 0 * p.1 - MvPolynomial.X 1 * p.2,
     MvPolynomial.X 0 * p.2 + MvPolynomial.X 1 * p.1)
@[simp, grind =] theorem azimuthalReImMvPoly_zero : azimuthalReImMvPoly 0 = (1, 0) := rfl
@[simp, grind =] theorem azimuthalReImMvPoly_succ (m : ℕ) :
    azimuthalReImMvPoly (m + 1) =
      (MvPolynomial.X 0 * (azimuthalReImMvPoly m).1 -
          MvPolynomial.X 1 * (azimuthalReImMvPoly m).2,
       MvPolynomial.X 0 * (azimuthalReImMvPoly m).2 +
          MvPolynomial.X 1 * (azimuthalReImMvPoly m).1) := rfl
private lemma aeval_azimuthalReImMvPoly (m : ℕ) (x : Fin 3 → ℝ) :
    MvPolynomial.aeval x (azimuthalReImMvPoly m).1 =
        (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).re ∧
      MvPolynomial.aeval x (azimuthalReImMvPoly m).2 =
        (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).im := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [azimuthalReImMvPoly_succ, pow_succ']
    simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_X, ih.1, ih.2,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, zero_mul, Complex.I_im,
      one_mul, Complex.ofReal_im, sub_zero, zero_add, Complex.mul_im, Complex.add_im]
    exact ⟨by ring, by ring⟩
private lemma isHomogeneous_azimuthalReImMvPoly (m : ℕ) :
    (azimuthalReImMvPoly m).1.IsHomogeneous m ∧ (azimuthalReImMvPoly m).2.IsHomogeneous m := by
  induction m with
  | zero => exact ⟨MvPolynomial.isHomogeneous_one _ _, MvPolynomial.isHomogeneous_zero _ _ 0⟩
  | succ m ih =>
    rw [azimuthalReImMvPoly_succ]
    exact ⟨(add_comm 1 m ▸ (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).mul ih.1).sub
        (add_comm 1 m ▸ (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).mul ih.2),
      (add_comm 1 m ▸ (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).mul ih.2).add
        (add_comm 1 m ▸ (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).mul ih.1)⟩
private lemma pderiv_two_azimuthalReImMvPoly (m : ℕ) :
    MvPolynomial.pderiv (2 : Fin 3) (azimuthalReImMvPoly m).1 = 0 ∧
      MvPolynomial.pderiv (2 : Fin 3) (azimuthalReImMvPoly m).2 = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [azimuthalReImMvPoly_succ]; simp [MvPolynomial.pderiv_X, ih.1, ih.2]
private lemma pderiv_zero_one_azimuthalReImMvPoly_succ (m : ℕ) :
    MvPolynomial.pderiv (0 : Fin 3) (azimuthalReImMvPoly (m + 1)).1 =
        ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℝ) * (azimuthalReImMvPoly m).1 ∧
      MvPolynomial.pderiv (1 : Fin 3) (azimuthalReImMvPoly (m + 1)).1 =
        -(((m + 1 : ℕ) : MvPolynomial (Fin 3) ℝ) * (azimuthalReImMvPoly m).2) ∧
      MvPolynomial.pderiv (0 : Fin 3) (azimuthalReImMvPoly (m + 1)).2 =
        ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℝ) * (azimuthalReImMvPoly m).2 ∧
      MvPolynomial.pderiv (1 : Fin 3) (azimuthalReImMvPoly (m + 1)).2 =
        ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℝ) * (azimuthalReImMvPoly m).1 := by
  induction m with
  | zero => simp [MvPolynomial.pderiv_X]
  | succ m ih =>
    rcases ih with ⟨ih0r, ih1r, ih0i, ih1i⟩
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [show m + 2 = (m + 1) + 1 by rfl, azimuthalReImMvPoly_succ]
    · simp only [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        ↓reduceIte, Fin.isValue, h10, one_mul, zero_mul, zero_add, ih0r, ih0i]
      rw [azimuthalReImMvPoly_succ]; push_cast; ring
    · simp only [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        ↓reduceIte, Fin.isValue, h01, one_mul, zero_mul, zero_add, ih1r, ih1i]
      rw [azimuthalReImMvPoly_succ]; push_cast; ring
    · simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        ↓reduceIte, Fin.isValue, h10, one_mul, zero_mul, zero_add, ih0r, ih0i]
      rw [azimuthalReImMvPoly_succ]; push_cast; ring
    · simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        ↓reduceIte, Fin.isValue, h01, one_mul, zero_mul, zero_add, ih1r, ih1i]
      rw [azimuthalReImMvPoly_succ]; push_cast; ring
private lemma laplacian_azimuthalReImMvPoly (m : ℕ) :
    MvPolynomial.laplacian (azimuthalReImMvPoly m).1 = 0 ∧
      MvPolynomial.laplacian (azimuthalReImMvPoly m).2 = 0 := by
  rcases m with _ | _ | m
  · exact ⟨(isHomogeneous_azimuthalReImMvPoly 0).1.laplacian_eq_zero_of_le_one (by omega),
      (isHomogeneous_azimuthalReImMvPoly 0).2.laplacian_eq_zero_of_le_one (by omega)⟩
  · exact ⟨(isHomogeneous_azimuthalReImMvPoly 1).1.laplacian_eq_zero_of_le_one (by omega),
      (isHomogeneous_azimuthalReImMvPoly 1).2.laplacian_eq_zero_of_le_one (by omega)⟩
  · rcases pderiv_zero_one_azimuthalReImMvPoly_succ (m + 1) with ⟨h0r, h1r, h0i, h1i⟩
    rcases pderiv_zero_one_azimuthalReImMvPoly_succ m with ⟨g0r, _, g0i, g1i⟩
    have g1r := (pderiv_zero_one_azimuthalReImMvPoly_succ m).2.1
    rcases pderiv_two_azimuthalReImMvPoly (m + 2) with ⟨h2r, h2i⟩
    have hc (i : Fin 3) (k : ℕ) : MvPolynomial.pderiv i (k : MvPolynomial (Fin 3) ℝ) = 0 := by simp
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three, h0r, h1r, h2r]
      simp only [map_neg, map_zero, MvPolynomial.pderiv_mul, hc, zero_mul, zero_add, g0r, g1i]
      ring
    · rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three, h0i, h1i, h2i]
      simp only [map_zero, MvPolynomial.pderiv_mul, hc, zero_mul, zero_add, g0i, g1r]
      ring

/-- Multivariate polynomial in $\mathbb{R}[X_0, X_1, X_2]$ whose evaluation at every
$x \in \mathbb{R}^3$ equals `cartesianRealHarmonic μ ν x`. -/
def cartesianRealHarmonicMvPoly (μ : ℕ) (ν : ℤ) : MvPolynomial (Fin 3) ℝ :=
  if |ν| ≤ (μ : ℤ) then
    let m := ν.natAbs
    let pv := Polynomial.aeval (MvPolynomial.X (2 : Fin 3))
      ((Polynomial.derivative^[m]) (Polynomial.legendre μ))
    if 0 ≤ ν then
      MvPolynomial.C ((-1 : ℝ) ^ m * normFactor μ (m : ℤ)) * pv * (azimuthalReImMvPoly m).1
    else
      MvPolynomial.C (normFactor μ (m : ℤ)) * pv * (azimuthalReImMvPoly m).2
  else 0

/-- Definitional unfolding of `SphericalHarmonic.cartesianRealHarmonicMvPoly`. -/
lemma cartesianRealHarmonicMvPoly_def (μ : ℕ) (ν : ℤ) :
    cartesianRealHarmonicMvPoly μ ν =
      if |ν| ≤ (μ : ℤ) then
        let m := ν.natAbs
        let pv := Polynomial.aeval (MvPolynomial.X (2 : Fin 3))
          ((Polynomial.derivative^[m]) (Polynomial.legendre μ))
        if 0 ≤ ν then
          MvPolynomial.C ((-1 : ℝ) ^ m * normFactor μ (m : ℤ)) * pv * (azimuthalReImMvPoly m).1
        else
          MvPolynomial.C (normFactor μ (m : ℤ)) * pv * (azimuthalReImMvPoly m).2
      else 0 := rfl
@[simp, grind =] theorem cartesianRealHarmonicMvPoly_eq_zero_of_lt {μ : ℕ} {ν : ℤ}
    (hν : ν < -(μ : ℤ)) : cartesianRealHarmonicMvPoly μ ν = 0 := by
  simp only [cartesianRealHarmonicMvPoly_def, show ¬|ν| ≤ (μ : ℤ) by rw [abs_le]; omega, ↓reduceIte]
@[simp, grind =] theorem cartesianRealHarmonicMvPoly_eq_zero_of_gt {μ : ℕ} {ν : ℤ}
    (hν : (μ : ℤ) < ν) : cartesianRealHarmonicMvPoly μ ν = 0 := by
  simp only [cartesianRealHarmonicMvPoly_def, show ¬|ν| ≤ (μ : ℤ) by rw [abs_le]; omega, ↓reduceIte]
/-- Evaluating `cartesianRealHarmonicMvPoly μ ν` at any `x : Fin 3 → ℝ` yields
`cartesianRealHarmonic μ ν x`. -/
@[simp, grind =]
theorem aeval_cartesianRealHarmonicMvPoly (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    MvPolynomial.aeval x (cartesianRealHarmonicMvPoly μ ν) = cartesianRealHarmonic μ ν x := by
  rw [cartesianRealHarmonicMvPoly_def, cartesianRealHarmonic_def]
  by_cases hν : |ν| ≤ (μ : ℤ)
  · simp only [hν, ↓reduceIte]
    have hpv (P : Polynomial ℝ) :
        MvPolynomial.aeval x
          (Polynomial.aeval (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) P) =
            P.eval (x 2) := by
      induction P using Polynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul, ih]; simp
    rcases aeval_azimuthalReImMvPoly ν.natAbs x with ⟨hre, him⟩
    split_ifs with h0
    · rw [map_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        hpv, hre]
    · rw [map_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        hpv, him]
  · simp [hν]

/-- Homogeneous solid harmonic polynomial in $\mathbb{R}[X_0, X_1, X_2]$ of degree $\mu$ obtained
by homogenizing $P_\mu^{(|\nu|)}(X_2)$ with powers of $r^2 = X_0^2 + X_1^2 + X_2^2$. -/
def solidRealHarmonicMvPoly (μ : ℕ) (ν : ℤ) : MvPolynomial (Fin 3) ℝ :=
  if |ν| ≤ (μ : ℤ) then
    let m := ν.natAbs
    let d := μ - m
    let Q := (Polynomial.derivative^[m]) (Polynomial.legendre μ)
    let pv := ∑ k ∈ Finset.range (d / 2 + 1),
      MvPolynomial.C (Q.coeff (d - 2 * k)) *
        MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k) *
        MvPolynomial.normSq (Fin 3) ℝ ^ k
    if 0 ≤ ν then
      MvPolynomial.C ((-1 : ℝ) ^ m * normFactor μ (m : ℤ)) * pv * (azimuthalReImMvPoly m).1
    else
      MvPolynomial.C (normFactor μ (m : ℤ)) * pv * (azimuthalReImMvPoly m).2
  else 0

/-- Definitional unfolding of `SphericalHarmonic.solidRealHarmonicMvPoly`. -/
lemma solidRealHarmonicMvPoly_def (μ : ℕ) (ν : ℤ) :
    solidRealHarmonicMvPoly μ ν =
      if |ν| ≤ (μ : ℤ) then
        let m := ν.natAbs
        let d := μ - m
        let Q := (Polynomial.derivative^[m]) (Polynomial.legendre μ)
        let pv := ∑ k ∈ Finset.range (d / 2 + 1),
          MvPolynomial.C (Q.coeff (d - 2 * k)) *
            MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k) *
            MvPolynomial.normSq (Fin 3) ℝ ^ k
        if 0 ≤ ν then
          MvPolynomial.C ((-1 : ℝ) ^ m * normFactor μ (m : ℤ)) * pv * (azimuthalReImMvPoly m).1
        else
          MvPolynomial.C (normFactor μ (m : ℤ)) * pv * (azimuthalReImMvPoly m).2
      else 0 := rfl
@[simp, grind =] theorem solidRealHarmonicMvPoly_eq_zero_of_lt {μ : ℕ} {ν : ℤ}
    (hν : ν < -(μ : ℤ)) : solidRealHarmonicMvPoly μ ν = 0 := by
  simp only [solidRealHarmonicMvPoly_def, show ¬|ν| ≤ (μ : ℤ) by rw [abs_le]; omega, ↓reduceIte]
@[simp, grind =] theorem solidRealHarmonicMvPoly_eq_zero_of_gt {μ : ℕ} {ν : ℤ}
    (hν : (μ : ℤ) < ν) : solidRealHarmonicMvPoly μ ν = 0 := by
  simp only [solidRealHarmonicMvPoly_def, show ¬|ν| ≤ (μ : ℤ) by rw [abs_le]; omega, ↓reduceIte]
private lemma coeff_comp_neg_X (P : Polynomial ℝ) (j : ℕ) :
    (P.comp (-Polynomial.X)).coeff j = (-1 : ℝ) ^ j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp,
      show (-Polynomial.X : Polynomial ℝ) ^ n = Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n by
        rw [show (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp,
          mul_pow, ← Polynomial.C_pow],
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hnj : n = j
    · subst hnj; simp; ring
    · simp [Ne.symm hnj]
private lemma coeff_eq_zero_of_comp_neg_X {d : ℕ} {Q : Polynomial ℝ}
    (hpar : Q.comp (-Polynomial.X) = Polynomial.C ((-1 : ℝ) ^ d) * Q)
    {j : ℕ} (hj : j ≤ d) (hodd : (d - j) % 2 = 1) : Q.coeff j = 0 := by
  have hc := congr_arg (fun p : Polynomial ℝ ↦ p.coeff j) hpar
  rw [coeff_comp_neg_X, Polynomial.coeff_C_mul] at hc
  have hsign : (-1 : ℝ) ^ d = -((-1 : ℝ) ^ j) := by
    obtain ⟨k, hk⟩ : ∃ k, d - j = 2 * k + 1 := ⟨(d - j) / 2, by omega⟩
    rw [show d = j + (2 * k + 1) by omega, pow_add, pow_add, pow_mul]; norm_num
  rw [hsign] at hc
  exact (mul_eq_zero.mp (by linarith : (-1 : ℝ) ^ j * Q.coeff j = 0)).resolve_left
    (pow_ne_zero j (by norm_num))
private lemma sum_parity_coeffs {M : Type*} [AddCommMonoid M] {d : ℕ} {Q : Polynomial ℝ}
    (hpar : Q.comp (-Polynomial.X) = Polynomial.C ((-1 : ℝ) ^ d) * Q)
    (f : ℝ → ℕ → M) (hf0 : ∀ j, f 0 j = 0) :
    ∑ k ∈ Finset.range (d / 2 + 1), f (Q.coeff (d - 2 * k)) (d - 2 * k) =
      ∑ j ∈ Finset.range (d + 1), f (Q.coeff j) j := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun j ↦ (d - j) % 2 = 0)]
  have hodd_zero : ∑ j ∈ (Finset.range (d + 1)).filter (fun j ↦ ¬(d - j) % 2 = 0),
      f (Q.coeff j) j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [coeff_eq_zero_of_comp_neg_X hpar (by omega) (by omega), hf0]
  rw [hodd_zero, add_zero]
  refine Finset.sum_bij (fun k _ ↦ d - 2 * k)
    (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_range] at hk₁ hk₂; omega)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  exact ⟨(d - j) / 2, Finset.mem_range.mpr (by omega), by omega⟩
private lemma legendre_iterDeriv_parity {μ m : ℕ} (hm : m ≤ μ) :
    ((Polynomial.derivative^[m]) (Polynomial.legendre μ)).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ (μ - m)) *
        (Polynomial.derivative^[m]) (Polynomial.legendre μ) := by
  rw [Polynomial.iterate_derivative_legendre_comp_neg]
  congr 2; rw [show μ + m = (μ - m) + 2 * m by omega, pow_add, pow_mul]; norm_num
private lemma legendre_iterDeriv_natDegree_le (μ m : ℕ) :
    ((Polynomial.derivative^[m]) (Polynomial.legendre μ)).natDegree ≤ μ - m := by
  simpa [Polynomial.natDegree_legendre] using
    Polynomial.natDegree_iterate_derivative (Polynomial.legendre μ) m
private lemma pderiv_X2_pow_mul_normSq_pow (a k : ℕ) :
    let Z : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
    let R : MvPolynomial (Fin 3) ℝ := MvPolynomial.normSq (Fin 3) ℝ
    MvPolynomial.pderiv 0 (Z ^ a * R ^ k) =
        MvPolynomial.C (2 * (k : ℝ)) * (MvPolynomial.X 0 * Z ^ a * R ^ (k - 1)) ∧
      MvPolynomial.pderiv 1 (Z ^ a * R ^ k) =
        MvPolynomial.C (2 * (k : ℝ)) * (MvPolynomial.X 1 * Z ^ a * R ^ (k - 1)) ∧
      MvPolynomial.pderiv 2 (Z ^ a * R ^ k) =
        MvPolynomial.C (a : ℝ) * (Z ^ (a - 1) * R ^ k) +
          MvPolynomial.C (2 * (k : ℝ)) * (Z ^ (a + 1) * R ^ (k - 1)) := by
  intro Z R
  have hpZ0 : MvPolynomial.pderiv 0 (Z ^ a) = 0 := by
    rw [MvPolynomial.pderiv_pow,
      show MvPolynomial.pderiv 0 Z = 0 by simp [Z, MvPolynomial.pderiv_X], mul_zero]
  have hpZ1 : MvPolynomial.pderiv 1 (Z ^ a) = 0 := by
    rw [MvPolynomial.pderiv_pow,
      show MvPolynomial.pderiv 1 Z = 0 by simp [Z, MvPolynomial.pderiv_X], mul_zero]
  have hpZ2 : MvPolynomial.pderiv 2 (Z ^ a) = MvPolynomial.C (a : ℝ) * Z ^ (a - 1) := by
    rw [MvPolynomial.pderiv_pow,
      show MvPolynomial.pderiv 2 Z = 1 by simp [Z, MvPolynomial.pderiv_X], mul_one,
      MvPolynomial.C_eq_natCast]
  have hpR (i : Fin 3) : MvPolynomial.pderiv i (R ^ k) =
      MvPolynomial.C (2 * (k : ℝ)) * (MvPolynomial.X i * R ^ (k - 1)) := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_normSq, map_mul, map_ofNat, map_natCast]; ring
  exact ⟨by rw [MvPolynomial.pderiv_mul, hpZ0, zero_mul, zero_add, hpR 0]; ring,
    by rw [MvPolynomial.pderiv_mul, hpZ1, zero_mul, zero_add, hpR 1]; ring,
    by rw [MvPolynomial.pderiv_mul, hpZ2, hpR 2]; dsimp only [Z]; ring⟩
private lemma laplacian_X2_pow_mul_normSq_pow (a k : ℕ) :
    let Z : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
    let R : MvPolynomial (Fin 3) ℝ := MvPolynomial.normSq (Fin 3) ℝ
    MvPolynomial.laplacian (Z ^ a * R ^ k) =
      MvPolynomial.C (((a * (a - 1) : ℕ) : ℝ)) * (Z ^ (a - 2) * R ^ k) +
        MvPolynomial.C (2 * (k : ℝ) * (2 * (a : ℝ) + 2 * (k : ℝ) + 1)) *
          (Z ^ a * R ^ (k - 1)) := by
  intro Z R
  have hlapZ : MvPolynomial.laplacian (Z ^ a) =
      MvPolynomial.C (((a * (a - 1) : ℕ) : ℝ)) * Z ^ (a - 2) := by
    rcases pderiv_X2_pow_mul_normSq_pow a 0 with ⟨h0, h1, h2⟩
    rcases pderiv_X2_pow_mul_normSq_pow (a - 1) 0 with ⟨_, _, h2'⟩
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero, pow_zero, mul_one]
      at h0 h1 h2 h2'
    rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three, h0, h1, h2]
    simp only [map_zero, add_zero, zero_add, MvPolynomial.pderiv_C_mul, h2', Nat.sub_sub,
      Nat.cast_mul, map_mul]
    dsimp only [Z]; ring
  have hlapR : MvPolynomial.laplacian (R ^ k) =
      MvPolynomial.C (2 * (k : ℝ) * (2 * (k : ℝ) + 1)) * R ^ (k - 1) := by
    rcases k with _ | k
    · simpa using MvPolynomial.laplacian_C (σ := Fin 3) (1 : ℝ)
    · have h := MvPolynomial.laplacian_normSq_pow_mul (σ := Fin 3)
        (MvPolynomial.isHomogeneous_one (Fin 3) ℝ)
        (by simpa using MvPolynomial.laplacian_C (1 : ℝ)) k
      simp only [mul_one, Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel] at h ⊢
      rw [h]; simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, map_mul, map_add, map_natCast,
        map_ofNat, map_one]; dsimp only [R]; ring
  have hcross : ∑ i : Fin 3, MvPolynomial.pderiv i (Z ^ a) * MvPolynomial.pderiv i (R ^ k) =
      MvPolynomial.C (2 * (a : ℝ) * (k : ℝ)) * (Z ^ a * R ^ (k - 1)) := by
    rcases pderiv_X2_pow_mul_normSq_pow a 0 with ⟨h0, h1, h2⟩
    rcases pderiv_X2_pow_mul_normSq_pow 0 k with ⟨_, _, hR2⟩
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero, pow_zero, mul_one,
      one_mul, zero_add, pow_one] at h0 h1 h2 hR2
    rw [Fin.sum_univ_three, h0, h1, h2, hR2, zero_mul, zero_mul, add_zero, zero_add]
    rcases a with _ | a
    · simp
    · simp only [Nat.add_sub_cancel, map_mul, pow_succ']; dsimp only [Z, R]; ring
  rw [MvPolynomial.laplacian_mul, hlapZ, hcross, hlapR]
  simp only [map_add, map_mul, map_ofNat, map_one]; ring
private lemma sum_coeff_mul_deriv_eval {d : ℕ} {Q : Polynomial ℝ} (hdeg : Q.natDegree ≤ d)
    (z : ℝ) :
    (∑ j ∈ Finset.range (d + 1), Q.coeff j * z ^ j = Q.eval z) ∧
      (∑ j ∈ Finset.range (d + 1), Q.coeff j * ((j : ℝ) * z ^ j) =
        z * (Polynomial.derivative Q).eval z) ∧
      (∑ j ∈ Finset.range (d + 1), Q.coeff j * (((j * (j - 1) : ℕ) : ℝ) * z ^ (j - 2)) =
        (Polynomial.derivative^[2] Q).eval z) := by
  refine ⟨(Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) z).symm, ?_, ?_⟩
  · rcases d with _ | d
    · rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero,
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg), Polynomial.derivative_C,
        Polynomial.eval_zero, mul_zero]
    · rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero,
        Polynomial.eval_eq_sum_range'
          (by have := Polynomial.natDegree_derivative_le Q; omega : _ < d + 1) z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_derivative, pow_succ']; push_cast; ring
  · rcases d with _ | _ | d
    · rw [Finset.sum_range_one, Polynomial.iterate_derivative_eq_zero (by omega)]; simp
    · rw [Finset.sum_range_succ, Finset.sum_range_one,
        Polynomial.iterate_derivative_eq_zero (by omega)]; simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.zero_sub, mul_zero, Nat.cast_zero, zero_mul, add_zero, Nat.sub_self]
      rw [Polynomial.eval_eq_sum_range'
        (by have := Polynomial.natDegree_iterate_derivative Q 2; omega : _ < d + 1) z]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Function.iterate_succ_apply', Function.iterate_one, Polynomial.coeff_derivative,
        Polynomial.coeff_derivative]
      simp only [show i + 1 + 1 - 1 = i + 1 by omega, show i + 1 + 1 - 2 = i by omega]
      push_cast; ring
private lemma homog_product_mem_harmonicSubmodule {μ m : ℕ} (hm : m ≤ μ)
    {H : MvPolynomial (Fin 3) ℝ} (hH_hom : H.IsHomogeneous m)
    (hH_lap : MvPolynomial.laplacian H = 0) (hH_z : MvPolynomial.pderiv 2 H = 0) :
    let d := μ - m
    let Q := (Polynomial.derivative^[m]) (Polynomial.legendre μ)
    let Φ := ∑ k ∈ Finset.range (d / 2 + 1),
      MvPolynomial.C (Q.coeff (d - 2 * k)) *
        MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k) *
        MvPolynomial.normSq (Fin 3) ℝ ^ k
    Φ * H ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ μ := by
  intro d Q Φ
  have hΦ_hom : Φ.IsHomogeneous d := MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦ by
    have hk_le : 2 * k ≤ d := by rw [Finset.mem_range] at hk; omega
    have h1 : (MvPolynomial.C (Q.coeff (d - 2 * k)) *
        MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k)).IsHomogeneous (d - 2 * k) := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (Q.coeff (d - 2 * k))).mul
        ((MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)).pow (d - 2 * k))
    simpa [Nat.sub_add_cancel hk_le] using
      h1.mul ((MvPolynomial.isHomogeneous_normSq (Fin 3) ℝ).pow k)
  have hprod_hom : (Φ * H).IsHomogeneous μ := by
    simpa [d, Nat.sub_add_cancel hm] using hΦ_hom.mul hH_hom
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨hprod_hom, ?_⟩
  rcases lt_or_ge μ 2 with hμ2 | hμ2
  · exact hprod_hom.laplacian_eq_zero_of_le_one (by omega)
  · refine (hprod_hom.laplacian.sphereEval_inj (MvPolynomial.isHomogeneous_zero _ _ _)).mp ?_
    ext x
    rw [map_zero, ContinuousMap.zero_apply, MvPolynomial.sphereEval_apply]
    have hRx : MvPolynomial.eval (fun i ↦ x.val i) (MvPolynomial.normSq (Fin 3) ℝ) = 1 := by
      rw [← MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_normSq, ContinuousMap.one_apply]
    have hEulH : MvPolynomial.X 0 * MvPolynomial.pderiv 0 H +
        MvPolynomial.X 1 * MvPolynomial.pderiv 1 H = (m : MvPolynomial (Fin 3) ℝ) * H := by
      have he := hH_hom.sum_X_mul_pderiv
      rwa [Fin.sum_univ_three, hH_z, mul_zero, add_zero, nsmul_eq_mul] at he
    let G : MvPolynomial (Fin 3) ℝ := ∑ k ∈ Finset.range (d / 2 + 1),
      MvPolynomial.C (Q.coeff (d - 2 * k) * (2 * (k : ℝ))) *
        (MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k) * MvPolynomial.normSq (Fin 3) ℝ ^ (k - 1))
    have hpΦ0 : MvPolynomial.pderiv 0 Φ = MvPolynomial.X 0 * G := by
      dsimp only [Φ, G]; rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_assoc, MvPolynomial.pderiv_C_mul, (pderiv_X2_pow_mul_normSq_pow (d - 2 * k) k).1]
        simp only [map_mul]; ring
    have hpΦ1 : MvPolynomial.pderiv 1 Φ = MvPolynomial.X 1 * G := by
      dsimp only [Φ, G]; rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_assoc, MvPolynomial.pderiv_C_mul, (pderiv_X2_pow_mul_normSq_pow (d - 2 * k) k).2.1]
        simp only [map_mul]; ring
    have hcross : ∑ i : Fin 3, MvPolynomial.pderiv i Φ * MvPolynomial.pderiv i H =
        (m : MvPolynomial (Fin 3) ℝ) * G * H := by
      rw [Fin.sum_univ_three, hH_z, mul_zero, add_zero, hpΦ0, hpΦ1,
        show MvPolynomial.X 0 * G * MvPolynomial.pderiv 0 H +
            MvPolynomial.X 1 * G * MvPolynomial.pderiv 1 H =
          G * (MvPolynomial.X 0 * MvPolynomial.pderiv 0 H +
            MvPolynomial.X 1 * MvPolynomial.pderiv 1 H) by ring, hEulH]; ring
    have hlapΦ : MvPolynomial.laplacian Φ = ∑ k ∈ Finset.range (d / 2 + 1),
        MvPolynomial.C (Q.coeff (d - 2 * k)) *
          (MvPolynomial.C ((((d - 2 * k) * (d - 2 * k - 1) : ℕ) : ℝ)) *
              (MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k - 2) * MvPolynomial.normSq (Fin 3) ℝ ^ k) +
            MvPolynomial.C (2 * (k : ℝ) * (2 * ((d - 2 * k : ℕ) : ℝ) + 2 * (k : ℝ) + 1)) *
              (MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k) *
                MvPolynomial.normSq (Fin 3) ℝ ^ (k - 1))) := by
      dsimp only [Φ]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul,
        laplacian_X2_pow_mul_normSq_pow, MvPolynomial.smul_eq_C_mul]
    rw [MvPolynomial.laplacian_mul, hH_lap, mul_zero, add_zero, hcross, hlapΦ]
    set z : ℝ := x.val 2
    simp only [map_add, map_mul, map_sum, map_natCast, map_ofNat, MvPolynomial.eval_C,
      MvPolynomial.eval_pow, MvPolynomial.eval_X, hRx, one_pow, mul_one, G]
    have hpar := legendre_iterDeriv_parity hm
    rcases sum_coeff_mul_deriv_eval (legendre_iterDeriv_natDegree_le μ m) z with ⟨he0, he1, he2⟩
    have halg (k : ℕ) (hk : k ∈ Finset.range (d / 2 + 1)) :
        let a := d - 2 * k
        Q.coeff a * ((((a * (a - 1) : ℕ) : ℝ) * z ^ (a - 2) +
            2 * (k : ℝ) * (2 * (a : ℝ) + 2 * (k : ℝ) + 1) * z ^ a)) +
          2 * (m : ℝ) * (Q.coeff a * (2 * (k : ℝ)) * z ^ a) =
        Q.coeff a * (((a * (a - 1) : ℕ) : ℝ) * z ^ (a - 2)) -
          z ^ 2 * (Q.coeff a * (((a * (a - 1) : ℕ) : ℝ) * z ^ (a - 2))) -
          2 * ((m : ℝ) + 1) * (Q.coeff a * ((a : ℝ) * z ^ a)) +
          ((μ : ℝ) - (m : ℝ)) * ((μ : ℝ) + (m : ℝ) + 1) * (Q.coeff a * z ^ a) := by
      intro a
      have h2k : 2 * (k : ℝ) = (d : ℝ) - (a : ℝ) := by
        have h1 : a + 2 * k = d := by rw [Finset.mem_range] at hk; omega
        have hc := congr_arg (Nat.cast : ℕ → ℝ) h1; push_cast at hc; linarith
      have hd_cast : (d : ℝ) = (μ : ℝ) - (m : ℝ) := Nat.cast_sub hm
      have ha_pow : z ^ 2 * (Q.coeff a * (((a * (a - 1) : ℕ) : ℝ) * z ^ (a - 2))) =
          Q.coeff a * (((a * (a - 1) : ℕ) : ℝ) * z ^ a) := by
        rcases a with _ | _ | a' <;> [simp; simp;
          (simp only [show a' + 2 - 2 = a' by omega, pow_add]; ring)]
      have ha_mul : ((a * (a - 1) : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
        rcases a with _ | a' <;> simp [Nat.cast_mul]
      rw [ha_pow, h2k, hd_cast]
      linear_combination 2 * Q.coeff a * z ^ a * ha_mul - Q.coeff a * z ^ a * ha_mul
    have hcomb : (∑ k ∈ Finset.range (d / 2 + 1),
          Q.coeff (d - 2 * k) *
            (((((d - 2 * k) * (d - 2 * k - 1) : ℕ) : ℝ) * z ^ (d - 2 * k - 2) +
              2 * (k : ℝ) * (2 * ((d - 2 * k : ℕ) : ℝ) + 2 * (k : ℝ) + 1) * z ^ (d - 2 * k)))) +
        2 * (m : ℝ) * ∑ k ∈ Finset.range (d / 2 + 1),
          Q.coeff (d - 2 * k) * (2 * (k : ℝ)) * z ^ (d - 2 * k) =
        (1 - z ^ 2) * (Polynomial.derivative^[2] Q).eval z -
          2 * ((m : ℝ) + 1) * z * (Polynomial.derivative Q).eval z +
          ((μ : ℝ) - (m : ℝ)) * ((μ : ℝ) + (m : ℝ) + 1) * Q.eval z := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl halg,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_parity_coeffs hpar (fun c j ↦ c * (((j * (j - 1) : ℕ) : ℝ) * z ^ (j - 2))) (by simp),
        sum_parity_coeffs hpar (fun c j ↦ c * ((j : ℝ) * z ^ j)) (by simp),
        sum_parity_coeffs hpar (fun c j ↦ c * z ^ j) (by simp), he0, he1, he2]; ring
    have hode : (1 - z ^ 2) * (Polynomial.derivative^[2] Q).eval z -
        2 * ((m : ℝ) + 1) * z * (Polynomial.derivative Q).eval z +
        ((μ : ℝ) - (m : ℝ)) * ((μ : ℝ) + (m : ℝ) + 1) * Q.eval z = 0 := by
      rw [show Polynomial.derivative^[2] Q =
            Polynomial.derivative^[m + 2] (Polynomial.legendre μ) by
          dsimp only [Q]; rw [← Function.iterate_add_apply Polynomial.derivative 2 m, Nat.add_comm],
        show Polynomial.derivative Q = Polynomial.derivative^[m + 1] (Polynomial.legendre μ) by
          dsimp only [Q]; rw [← Function.iterate_succ_apply' Polynomial.derivative m]]
      exact Polynomial.iterate_derivative_legendre_eval_ode μ m z
    have hfactor : (∑ k ∈ Finset.range (d / 2 + 1),
          Q.coeff (d - 2 * k) *
            (((((d - 2 * k) * (d - 2 * k - 1) : ℕ) : ℝ) * z ^ (d - 2 * k - 2) +
              2 * (k : ℝ) * (2 * ((d - 2 * k : ℕ) : ℝ) + 2 * (k : ℝ) + 1) * z ^ (d - 2 * k)))) *
          MvPolynomial.eval (fun i ↦ x.val i) H +
        2 * (m : ℝ) * (∑ k ∈ Finset.range (d / 2 + 1),
          Q.coeff (d - 2 * k) * (2 * (k : ℝ)) * z ^ (d - 2 * k)) *
          MvPolynomial.eval (fun i ↦ x.val i) H = 0 := by
      linear_combination MvPolynomial.eval (fun i ↦ x.val i) H * (hcomb.trans hode)
    simpa [z, mul_assoc] using hfactor

/-- Every `solidRealHarmonicMvPoly μ ν` belongs to `MvPolynomial.harmonicSubmodule (Fin 3) ℝ μ`. -/
theorem solidRealHarmonicMvPoly_mem_harmonicSubmodule (μ : ℕ) (ν : ℤ) :
    solidRealHarmonicMvPoly μ ν ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ μ := by
  rw [solidRealHarmonicMvPoly_def]
  by_cases hν : |ν| ≤ (μ : ℤ)
  · simp only [hν, ↓reduceIte]
    have hm : ν.natAbs ≤ μ := by have := abs_le.mp hν; omega
    rcases isHomogeneous_azimuthalReImMvPoly ν.natAbs with ⟨hhr, hhi⟩
    rcases laplacian_azimuthalReImMvPoly ν.natAbs with ⟨hlr, hli⟩
    rcases pderiv_two_azimuthalReImMvPoly ν.natAbs with ⟨hzr, hzi⟩
    split_ifs with h0
    · simpa [MvPolynomial.smul_eq_C_mul, mul_assoc] using
        Submodule.smul_mem _ ((-1 : ℝ) ^ ν.natAbs * normFactor μ (ν.natAbs : ℤ))
          (homog_product_mem_harmonicSubmodule hm hhr hlr hzr)
    · simpa [MvPolynomial.smul_eq_C_mul, mul_assoc] using
        Submodule.smul_mem _ (normFactor μ (ν.natAbs : ℤ))
          (homog_product_mem_harmonicSubmodule hm hhi hli hzi)
  · simp [hν]
private lemma exists_normSq_sub_one_mul_solid_sub_cart (μ : ℕ) (ν : ℤ) :
    ∃ q : MvPolynomial (Fin 3) ℝ,
      solidRealHarmonicMvPoly μ ν - cartesianRealHarmonicMvPoly μ ν =
        (MvPolynomial.normSq (Fin 3) ℝ - 1) * q := by
  rw [solidRealHarmonicMvPoly_def, cartesianRealHarmonicMvPoly_def]
  by_cases hν : |ν| ≤ (μ : ℤ)
  · simp only [hν, ↓reduceIte]
    set m := ν.natAbs
    set d := μ - m
    set Q := (Polynomial.derivative^[m]) (Polynomial.legendre μ)
    set R := MvPolynomial.normSq (Fin 3) ℝ
    have hm : m ≤ μ := by have := abs_le.mp hν; omega
    have hpow_sub (k : ℕ) : ∃ g : MvPolynomial (Fin 3) ℝ, R ^ k - 1 = (R - 1) * g := by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨g, hg⟩ := ih
        exact ⟨R * g + 1, by rw [pow_succ']; linear_combination R * hg⟩
    have haeval_eq : Polynomial.aeval (MvPolynomial.X (2 : Fin 3)) Q =
        ∑ k ∈ Finset.range (d / 2 + 1),
          MvPolynomial.C (Q.coeff (d - 2 * k)) * MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k) := by
      have hsum : Polynomial.aeval (MvPolynomial.X (2 : Fin 3)) Q =
          ∑ j ∈ Finset.range (d + 1),
            MvPolynomial.C (Q.coeff j) * MvPolynomial.X (2 : Fin 3) ^ j := by
        conv_lhs =>
          rw [Polynomial.as_sum_range' Q (d + 1)
            (Nat.lt_succ_of_le (legendre_iterDeriv_natDegree_le μ m))]
        simp only [map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one]
      rw [hsum]
      exact (sum_parity_coeffs (legendre_iterDeriv_parity hm)
        (fun c j ↦ MvPolynomial.C c * MvPolynomial.X (2 : Fin 3) ^ j) (by simp)).symm
    have hpv_diff : ∃ q₀ : MvPolynomial (Fin 3) ℝ,
        (∑ k ∈ Finset.range (d / 2 + 1),
            MvPolynomial.C (Q.coeff (d - 2 * k)) * MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k) *
              R ^ k) - Polynomial.aeval (MvPolynomial.X (2 : Fin 3)) Q = (R - 1) * q₀ := by
      rw [haeval_eq, ← Finset.sum_sub_distrib]
      refine ⟨∑ k ∈ Finset.range (d / 2 + 1),
        MvPolynomial.C (Q.coeff (d - 2 * k)) * MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k) *
          Classical.choose (hpow_sub k), ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        linear_combination MvPolynomial.C (Q.coeff (d - 2 * k)) *
          MvPolynomial.X (2 : Fin 3) ^ (d - 2 * k) * Classical.choose_spec (hpow_sub k)
    obtain ⟨q₀, hq₀⟩ := hpv_diff
    split_ifs with h0
    · exact ⟨MvPolynomial.C ((-1 : ℝ) ^ m * normFactor μ (m : ℤ)) * q₀ *
          (azimuthalReImMvPoly m).1,
        by linear_combination MvPolynomial.C ((-1 : ℝ) ^ m * normFactor μ (m : ℤ)) *
          (azimuthalReImMvPoly m).1 * hq₀⟩
    · exact ⟨MvPolynomial.C (normFactor μ (m : ℤ)) * q₀ * (azimuthalReImMvPoly m).2,
        by linear_combination MvPolynomial.C (normFactor μ (m : ℤ)) *
          (azimuthalReImMvPoly m).2 * hq₀⟩
  · simp [hν]
private lemma angularDeriv_normSq (i j : Fin 3) :
    MvPolynomial.angularDeriv i j (MvPolynomial.normSq (Fin 3) ℝ) = 0 := by
  rw [MvPolynomial.angularDeriv_apply, MvPolynomial.pderiv_normSq, MvPolynomial.pderiv_normSq]; ring
private lemma exists_normSq_sub_one_mul_angularDeriv {P₁ P₂ : MvPolynomial (Fin 3) ℝ}
    (h : ∃ q, P₁ - P₂ = (MvPolynomial.normSq (Fin 3) ℝ - 1) * q) (i j : Fin 3) :
    ∃ q', MvPolynomial.angularDeriv i j P₁ - MvPolynomial.angularDeriv i j P₂ =
      (MvPolynomial.normSq (Fin 3) ℝ - 1) * q' := by
  obtain ⟨q, hq⟩ := h
  refine ⟨MvPolynomial.angularDeriv i j q, ?_⟩
  have hd := congr_arg (MvPolynomial.angularDeriv i j) hq
  rwa [map_sub, Derivation.leibniz, map_sub, angularDeriv_normSq, Derivation.map_one_eq_zero,
    sub_zero, smul_zero, add_zero, smul_eq_mul] at hd
private lemma aeval_eq_of_exists_normSq_sub_one_mul {P₁ P₂ : MvPolynomial (Fin 3) ℝ}
    (h : ∃ q, P₁ - P₂ = (MvPolynomial.normSq (Fin 3) ℝ - 1) * q) (x : S2) :
    MvPolynomial.aeval x.1.ofLp P₁ = MvPolynomial.aeval x.1.ofLp P₂ := by
  obtain ⟨q, hq⟩ := h
  have hR : MvPolynomial.aeval x.1.ofLp (MvPolynomial.normSq (Fin 3) ℝ) = 1 := by
    rw [MvPolynomial.aeval_eq_eval, ← MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_normSq,
      ContinuousMap.one_apply]
  have he := congr_arg (MvPolynomial.aeval x.1.ofLp) hq
  rwa [map_sub, map_mul, map_sub, hR, map_one, sub_self, zero_mul, sub_eq_zero] at he
/-- On the unit sphere $\mathbb{S}^2$, `solidRealHarmonicMvPoly μ ν` evaluates to
`cartesianRealHarmonic μ ν`. -/
theorem aeval_solidRealHarmonicMvPoly_sphere (μ : ℕ) (ν : ℤ) (x : S2) :
    MvPolynomial.aeval x.1.ofLp (solidRealHarmonicMvPoly μ ν) =
      cartesianRealHarmonic μ ν x.1.ofLp := by
  rw [aeval_eq_of_exists_normSq_sub_one_mul (exists_normSq_sub_one_mul_solid_sub_cart μ ν) x,
    aeval_cartesianRealHarmonicMvPoly]

/-- Every angular momentum derivation `MvPolynomial.angularDeriv i j` agrees on
`solidRealHarmonicMvPoly μ ν` and `cartesianRealHarmonicMvPoly μ ν` along $\mathbb{S}^2$. -/
theorem aeval_angularDeriv_solidRealHarmonicMvPoly_sphere (μ : ℕ) (ν : ℤ) (i j : Fin 3) (x : S2) :
    MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν)) =
      MvPolynomial.aeval x.1.ofLp
        (MvPolynomial.angularDeriv i j (cartesianRealHarmonicMvPoly μ ν)) :=
  aeval_eq_of_exists_normSq_sub_one_mul
    (exists_normSq_sub_one_mul_angularDeriv (exists_normSq_sub_one_mul_solid_sub_cart μ ν) i j) x

/-- Restriction of `cartesianRealHarmonic μ ν` to the unit sphere $\mathbb{S}^2$ as a bundled
continuous map. -/
def cartesianRealHarmonicSphere (μ : ℕ) (ν : ℤ) : C(S2, ℝ) :=
  ⟨fun x ↦ cartesianRealHarmonic μ ν x.1.ofLp,
    (continuous_cartesianRealHarmonic μ ν).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)⟩

/-- Definitional unfolding of `SphericalHarmonic.cartesianRealHarmonicSphere`. -/
lemma cartesianRealHarmonicSphere_def (μ : ℕ) (ν : ℤ) :
    cartesianRealHarmonicSphere μ ν =
      ⟨fun x ↦ cartesianRealHarmonic μ ν x.1.ofLp,
        (continuous_cartesianRealHarmonic μ ν).comp
          ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)⟩ := rfl
@[simp, grind =] theorem cartesianRealHarmonicSphere_apply (μ : ℕ) (ν : ℤ) (x : S2) :
    cartesianRealHarmonicSphere μ ν x = cartesianRealHarmonic μ ν x.1.ofLp := rfl

/-- The spherical restriction `cartesianRealHarmonicSphere μ ν` belongs to
`MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ`. -/
theorem cartesianRealHarmonicSphere_mem_sphericalHarmonicSubmodule (μ : ℕ) (ν : ℤ) :
    cartesianRealHarmonicSphere μ ν ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ := by
  refine MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr
    ⟨solidRealHarmonicMvPoly μ ν, solidRealHarmonicMvPoly_mem_harmonicSubmodule μ ν, ?_⟩
  ext x
  rw [MvPolynomial.sphereEval_apply, ← MvPolynomial.aeval_eq_eval,
    aeval_solidRealHarmonicMvPoly_sphere, cartesianRealHarmonicSphere_apply]

/-- Weak $L^p(\mathbb{S}^2)$ Laplace–Beltrami eigenvalue equation
$\Delta_{\mathbb{S}^2} Y_\mu^\nu = -\mu(\mu + 1) Y_\mu^\nu$ for all $1 \le p \le \infty$. -/
theorem hasWeakSphereLaplaceBeltrami_cartesianRealHarmonic (μ : ℕ) (ν : ℤ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    MvPolynomial.HasWeakSphereLaplaceBeltrami 3 p (by decide) 1
      (ContinuousMap.toLp p (volume : Measure E3).toSphere ℝ (cartesianRealHarmonicSphere μ ν))
      ((-((μ : ℝ) * ((μ : ℝ) + 1))) •
        ContinuousMap.toLp p (volume : Measure E3).toSphere ℝ
          (cartesianRealHarmonicSphere μ ν)) := by
  have hmem : ContinuousMap.toLp p (volume : Measure E3).toSphere ℝ
        (cartesianRealHarmonicSphere μ ν) ∈ MvPolynomial.sphericalHarmonicLpSubmoduleP 3 p μ :=
    ⟨cartesianRealHarmonicSphere μ ν,
      cartesianRealHarmonicSphere_mem_sphericalHarmonicSubmodule μ ν, rfl⟩
  convert MvPolynomial.HasWeakSphereLaplaceBeltrami.of_mem_sphericalHarmonicLpSubmoduleP
    (by decide : 3 ≤ 3) 1 hmem using 2
  ring

/-- Pointwise Casimir / Laplace–Beltrami identity on $\mathbb{S}^2$:
$\frac{1}{2} \sum_{i, j} L_{ij}^2 Y_\mu^\nu(x) = -\mu(\mu + 1) Y_\mu^\nu(x)$. -/
theorem sum_sq_angularDeriv_cartesianRealHarmonicMvPoly_sphere (μ : ℕ) (ν : ℤ) (x : S2) :
    (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j
            (MvPolynomial.angularDeriv i j (cartesianRealHarmonicMvPoly μ ν))) =
      -((μ : ℝ) * ((μ : ℝ) + 1)) * cartesianRealHarmonic μ ν x.1.ofLp := by
  have h2eq (i j : Fin 3) :
      MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j
            (MvPolynomial.angularDeriv i j (cartesianRealHarmonicMvPoly μ ν))) =
        MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j
            (MvPolynomial.angularDeriv i j (solidRealHarmonicMvPoly μ ν))) :=
    (aeval_eq_of_exists_normSq_sub_one_mul
      (exists_normSq_sub_one_mul_angularDeriv
        (exists_normSq_sub_one_mul_angularDeriv
          (exists_normSq_sub_one_mul_solid_sub_cart μ ν) i j) i j) x).symm
  simp_rw [h2eq, ← map_sum,
    MvPolynomial.sum_sq_angularDeriv_eq_of_mem_harmonicSubmodule
      (solidRealHarmonicMvPoly_mem_harmonicSubmodule μ ν)]
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, aeval_solidRealHarmonicMvPoly_sphere, Fintype.card_fin]
  push_cast; ring


end SphericalHarmonic


end

end Papers.arxiv_2001_04557
