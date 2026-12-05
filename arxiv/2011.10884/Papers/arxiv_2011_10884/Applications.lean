/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Fasondini, Sheehan Olver, Yuan Xu,
   "Orthogonal Polynomials on Planar Cubic Curves", arXiv:2011.10884v1,
   https://arxiv.org/abs/2011.10884v1, DOI: https://doi.org/10.1007/s10208-021-09540-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2011_10884.CoordinateRing
public import Papers.arxiv_2011_10884.UnivariateQuadrature

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Applications: Function Approximation, Hermite–Padé, and Differential Equations

Formalizes Section 4 (`Applications`, lines 1655–1913) of Fasondini, Olver, and Xu,
*Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`). Note that the Legendre Jacobi-matrix
inner product identity (`line 1674`) and DLMF (18.9.15) Legendre derivative formula
(`line 1676`) are already formalized in `Papers.«arxiv-2011.10884».UnivariateQuadrature`.

## Main declarations

- **Singular transforms** (`eq:singforward`, `eq:singinverse`, using `Real.signedCbrt`):
  `singForward`, `singForward_mem_locus`, `singForward_evalPoint_evenOdd`,
  `singForward_eq_evalPoint`, `singForward_mvPolynomial`, `singInverse`, `singInverse_mem_locus`,
  `singInverse_evalPoint_evenOdd`, `singInverse_eq_evalPoint`, `singInverse_mvPolynomial`.
- **Bessel approximation & curve lift** (using `Real.besselJ` and `Real.signedCbrt`):
  `besselCubicLift`, `analyticOnNhd_besselCubicLift`, `besselEx1Poly`,
  `isPosCubic_besselEx1Poly`, `besselCubicLift_on_curve`, `singInverse_bessel_eq`,
  `not_differentiableAt_signedCbrt_sq_zero`, `bessel_lift_vs_base_regularity_witness`.
- **Algebraic Hermite–Padé approximation**: `hpDiscreteInner`,
  `hpDiscreteInner_comm`, `hpDiscreteInner_self_nonneg`,
  `hpEvalAt`, `hpEvalAt_one_eq_zero_iff`,
  `hpEvalAt_one_monic_eq_zero_iff`, `hpPolyOfCoeffs`,
  `hpPolyOfCoeffs_mem_degreeLT`, `hpPolyOfCoeffs_coeffs_eq_self`,
  `hpResidualNormSq`, `hpUnitSphere`, `isCompact_hpUnitSphere`,
  `exists_isMinOn_hpResidualNormSq`, `hpEvalLinearMap`,
  `exists_unit_sphere_hpResidualNormSq_eq_zero`,
  `isMinOn_unit_sphere_hpResidualNormSq_eq_zero`,
  `exists_degreeLT_hpEvalAt_eq_zero`,
  `hpResidualNormSq_overdetermined_pos_witness`.
- **Differential equations on cubic curves**: `hasDerivAt_even_add_sqrt_eval_mul_odd`,
  `deriv_even_add_sqrt_eval_mul_odd`, `deriv_poly_collocation_sum`,
  `collocation_deriv_orthoZero`,
  `collocation_erratum_line1818_counterexample`,
  `ellipticEx1Poly`, `isPosCubic_ellipticEx1Poly`,
  `ellipticEx1Poly_eval_pos`, `ellipticEx1Sol`,
  `hasDerivAt_ellipticEx1Sol`, `deriv_ellipticEx1Sol`,
  `singEx2Poly`, `isPosCubic_singEx2Poly`, `singEx2Aux`,
  `singEx2P2`, `singEx2P1`, `singEx2P0`,
  `evalPoint_singEx2P2`, `evalPoint_singEx2P1`,
  `evalPoint_singEx2P0`, `singEx2_poly_cubed_rel`,
  `singEx2P2_mem_polySubspace_four`, `singEx2P2_mem_polySubspace_six`,
  `singEx2P1_mem_polySubspace_four`, `singEx2P1_mem_polySubspace_five`,
  `singEx2P0_mem_polySubspace_six`, `singEx2P0_mem_polySubspace_nine`,
  `singEx2_ode_satisfied`, `singEx2_concrete_witness`.

## Source correspondence

- `paper_OPs_cubic.tex` §4:
  - Eq. (4.1): `singForward`, `singForward_mem_locus`,
    `singForward_evalPoint_evenOdd`, `singForward_mvPolynomial`.
  - Eq. (4.2): `singInverse`, `singInverse_mem_locus`,
    `singInverse_evalPoint_evenOdd`, `singInverse_eq_evalPoint`,
    `singInverse_mvPolynomial` (paired with `Real.signedCbrt` from
    `PaperLib.Analysis.Real.CardanoCubic`).
  - `ll. 1674, 1676`: formalized in `Papers.«arxiv-2011.10884».UnivariateQuadrature`
    (`integral_normalizedLegendre_mul_eval_eq_aeval_legendreJacobiEnd`,
    `derivative_legendre_succ_eq_jacobiPoly`).
- `paper_OPs_cubic.tex` §4.1:
  - Eq. (4.4), Eq. (4.5): `besselCubicLift`,
    `analyticOnNhd_besselCubicLift`, `besselCubicLift_on_curve`, `singInverse_bessel_eq`,
    `not_differentiableAt_signedCbrt_sq_zero`, `bessel_lift_vs_base_regularity_witness`.
  - Eqs. (4.6)–(4.11):
    `hpDiscreteInner`, `hpEvalAt`, `hpResidualNormSq`,
    `exists_isMinOn_hpResidualNormSq`,
    `exists_unit_sphere_hpResidualNormSq_eq_zero`,
    `isMinOn_unit_sphere_hpResidualNormSq_eq_zero`,
    `hpResidualNormSq_overdetermined_pos_witness`.
- `paper_OPs_cubic.tex` §4.2:
  - Eq. (4.12): `deriv_even_add_sqrt_eval_mul_odd`,
    `deriv_poly_collocation_sum`, `collocation_deriv_orthoZero`,
    `collocation_erratum_line1818_counterexample`.
  - Eq. (4.13): `ellipticEx1Poly`, `ellipticEx1Sol`,
    `deriv_ellipticEx1Sol`.
  - Eq. (4.14), Eq. (4.15), Figure 6:
    `singEx2Poly`, `singEx2P2`, `singEx2P1`,
    `singEx2P0`, `singEx2_poly_cubed_rel`,
    `singEx2P2_mem_polySubspace_six`, `singEx2P1_mem_polySubspace_five`,
    `singEx2P0_mem_polySubspace_nine`, `singEx2_ode_satisfied`,
    `singEx2_concrete_witness`.

## Formalization notes

- `paper_OPs_cubic.tex` l. 1670 writes `p_k(w) = \sum_{j=0}^k c_{kj} \tilde P_k` with index
  `k` instead of `j` on `\tilde P_j`.
- `paper_OPs_cubic.tex` ll. 1805, 1810 write `Y_{n,i}` instead of `Y_{k,i}` inside
  `\sum_{k=2}^{n-1}`.
- `paper_OPs_cubic.tex` ll. 1893–1896 (Eq. (4.15)) state `y\phi a_2 \in \Pi_6(\gamma)`
  and `y\phi a_1 \in \Pi_5(\gamma)`, which hold as valid degree upper bounds
  (`singEx2P2_mem_polySubspace_six`, `singEx2P1_mem_polySubspace_five`), alongside the sharp
  filtration memberships `singEx2P2 c₁ c₂ ∈ polySubspace singEx2Poly 4` and
  `singEx2P1 c₂ ∈ polySubspace singEx2Poly 4`.
- `paper_OPs_cubic.tex` l. 1818 (Eq. (4.12)) prints
  `p_k'(w) + \frac{\phi'}{2\phi} p_k'(w)` in the odd part instead of
  `p_k'(w) + \frac{\phi'}{2\phi} p_k(w)` (`collocation_erratum_line1818_counterexample`).
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2011_10884

/-! ### 1. Singular Forward and Inverse Transforms (`eq:singforward`, `eq:singinverse`) -/

section SingularTransforms

/-- Singular forward transform `g(t) := f(t, √φ(t))` (`eq:singforward`). -/
noncomputable def singForward (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  f (t, Real.sqrt (φ.eval t))

/-- Definitional unfolding of `singForward`. -/
lemma singForward_def (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) :
    singForward φ f = fun t ↦ f (t, Real.sqrt (φ.eval t)) := rfl

/-- Pointwise evaluation of `singForward`. -/
@[simp, grind =] lemma singForward_apply (φ : ℝ[X]) (f : ℝ × ℝ → ℝ) (t : ℝ) :
    singForward φ f t = f (t, Real.sqrt (φ.eval t)) := rfl

/-- For `t ∈ nonnegDomain φ`, `(t, √φ(t))` lies on the curve `locus φ`. -/
lemma singForward_mem_locus {φ : ℝ[X]} {t : ℝ} (ht : t ∈ nonnegDomain φ) :
    (t, Real.sqrt (φ.eval t)) ∈ locus φ := by
  rw [mem_locus_iff, Real.sq_sqrt (mem_nonnegDomain_iff.mp ht)]

/-- Agreement of `singForward` with `evalPoint` when `f` is written in `{1, y}` coordinates. -/
theorem singForward_evalPoint_evenOdd (φ : ℝ[X]) (p : CoordinateRing φ)
    {t : ℝ} (ht : t ∈ nonnegDomain φ) :
    singForward φ (fun q ↦ (evenPart φ p).eval q.1 + (oddPart φ p).eval q.1 * q.2) t =
      evalPoint φ (t, Real.sqrt (φ.eval t)) (singForward_mem_locus ht) p := by
  rw [singForward_apply, evalPoint_eq_evenPart_add_oddPart_mul]

/-- Agreement of `singForward` with any function matching `evalPoint` on `locus φ`. -/
theorem singForward_eq_evalPoint {φ : ℝ[X]} {f : ℝ × ℝ → ℝ} (p : CoordinateRing φ)
    (hf : ∀ q (hq : q ∈ locus φ), f q = evalPoint φ q hq p)
    {t : ℝ} (ht : t ∈ nonnegDomain φ) :
    singForward φ f t = evalPoint φ (t, Real.sqrt (φ.eval t)) (singForward_mem_locus ht) p :=
  hf _ (singForward_mem_locus ht)

/-- Agreement of `singForward` on a bivariate polynomial with `evalPoint` on `mvToCoordinateRing`.
-/
theorem singForward_mvPolynomial (φ : ℝ[X]) (P : MvPolynomial (Fin 2) ℝ)
    {t : ℝ} (ht : t ∈ nonnegDomain φ) :
    singForward φ (fun q ↦ MvPolynomial.eval ![q.1, q.2] P) t =
      evalPoint φ (t, Real.sqrt (φ.eval t)) (singForward_mem_locus ht)
        (mvToCoordinateRing φ P) := by
  rw [singForward_apply, evalPoint_mvToCoordinateRing]

/-- Singular inverse transform `t ↦ f(φ⁻¹(t²), t)` (`eq:singinverse`). -/
def singInverse (φInv : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  f (φInv (t ^ 2), t)

/-- Definitional unfolding of `singInverse`. -/
lemma singInverse_def (φInv : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    singInverse φInv f = fun t ↦ f (φInv (t ^ 2), t) := rfl

/-- Pointwise evaluation of `singInverse`. -/
@[simp, grind =] lemma singInverse_apply (φInv : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (t : ℝ) :
    singInverse φInv f t = f (φInv (t ^ 2), t) := rfl

/-- If `φ.eval (φInv (t ^ 2)) = t ^ 2`, then `(φInv (t ^ 2), t)` lies on `locus φ`. -/
lemma singInverse_mem_locus {φ : ℝ[X]} {φInv : ℝ → ℝ} {t : ℝ}
    (hinv : φ.eval (φInv (t ^ 2)) = t ^ 2) : (φInv (t ^ 2), t) ∈ locus φ := by
  rw [mem_locus_iff, hinv]

/-- Agreement of `singInverse` with `evalPoint` when `f` is written in `{1, y}` coordinates. -/
theorem singInverse_evalPoint_evenOdd (φ : ℝ[X]) (φInv : ℝ → ℝ) (p : CoordinateRing φ)
    {t : ℝ} (hinv : φ.eval (φInv (t ^ 2)) = t ^ 2) :
    singInverse φInv (fun q ↦ (evenPart φ p).eval q.1 + (oddPart φ p).eval q.1 * q.2) t =
      evalPoint φ (φInv (t ^ 2), t) (singInverse_mem_locus hinv) p := by
  rw [singInverse_apply, evalPoint_eq_evenPart_add_oddPart_mul]

/-- Agreement of `singInverse` with any function matching `evalPoint` on `locus φ`. -/
theorem singInverse_eq_evalPoint {φ : ℝ[X]} {φInv : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (p : CoordinateRing φ) (hf : ∀ q (hq : q ∈ locus φ), f q = evalPoint φ q hq p)
    {t : ℝ} (hinv : φ.eval (φInv (t ^ 2)) = t ^ 2) :
    singInverse φInv f t = evalPoint φ (φInv (t ^ 2), t) (singInverse_mem_locus hinv) p :=
  hf _ (singInverse_mem_locus hinv)

/-- Agreement of `singInverse` on a bivariate polynomial with `evalPoint` on `mvToCoordinateRing`.
-/
theorem singInverse_mvPolynomial (φ : ℝ[X]) (φInv : ℝ → ℝ) (P : MvPolynomial (Fin 2) ℝ)
    {t : ℝ} (hinv : φ.eval (φInv (t ^ 2)) = t ^ 2) :
    singInverse φInv (fun q ↦ MvPolynomial.eval ![q.1, q.2] P) t =
      evalPoint φ (φInv (t ^ 2), t) (singInverse_mem_locus hinv)
        (mvToCoordinateRing φ P) := by
  rw [singInverse_apply, evalPoint_mvToCoordinateRing]

end SingularTransforms

/-! ### 2. Bessel Approximation and Curve Lift (`eq:funapproxex1`, `eq:cubiccurveex1`) -/

section BesselLift

/-- Entire bivariate lift `(x, y) ↦ J₁(10y + 20x)` on `ℂ × ℂ` (`§4.1`). -/
noncomputable def besselCubicLift (x y : ℂ) : ℂ :=
  Complex.besselJ 1 (10 * y + 20 * x)

/-- Definitional unfolding of `besselCubicLift`. -/
lemma besselCubicLift_def :
    besselCubicLift = fun x y ↦ Complex.besselJ 1 (10 * y + 20 * x) := rfl

/-- Pointwise evaluation of `besselCubicLift`. -/
@[simp, grind =] lemma besselCubicLift_apply (x y : ℂ) :
    besselCubicLift x y = Complex.besselJ 1 (10 * y + 20 * x) := rfl

/-- `besselCubicLift` is entire on `ℂ × ℂ`. -/
theorem analyticOnNhd_besselCubicLift :
    AnalyticOnNhd ℂ (Function.uncurry besselCubicLift) Set.univ := by
  intro p _
  have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ 10 * q.2 + 20 * q.1) p :=
    (analyticAt_const.mul analyticAt_snd).add (analyticAt_const.mul analyticAt_fst)
  have hfun : Function.uncurry besselCubicLift =
      Complex.besselJ ((1 : ℤ) : ℂ) ∘ fun q : ℂ × ℂ ↦ 10 * q.2 + 20 * q.1 := by
    ext ⟨x, y⟩; simp
  rw [hfun]
  exact (Complex.analyticOnNhd_besselJ_int 1 _ (Set.mem_univ _)).comp hlin

/-- Defining cubic polynomial `φ(x) = x³ - ε²` from `eq:cubiccurveex1`. -/
noncomputable def besselEx1Poly (ε : ℝ) : ℝ[X] := X ^ 3 - C (ε ^ 2)

/-- Definitional unfolding of `besselEx1Poly`. -/
lemma besselEx1Poly_def (ε : ℝ) : besselEx1Poly ε = X ^ 3 - C (ε ^ 2) := rfl

/-- Pointwise evaluation of `besselEx1Poly`. -/
@[simp, grind =] lemma eval_besselEx1Poly (ε x : ℝ) :
    (besselEx1Poly ε).eval x = x ^ 3 - ε ^ 2 := by
  simp [besselEx1Poly_def]

/-- `besselEx1Poly ε` is a positive-leading cubic polynomial for every `ε : ℝ`. -/
lemma isPosCubic_besselEx1Poly (ε : ℝ) : IsPosCubic (besselEx1Poly ε) := by
  rw [isPosCubic_iff, besselEx1Poly_def]
  have hmon : (X ^ 3 - C (ε ^ 2) : ℝ[X]).Monic := monic_X_pow_sub_C (ε ^ 2) three_ne_zero
  have hdeg : (X ^ 3 - C (ε ^ 2) : ℝ[X]).natDegree = 3 := natDegree_X_pow_sub_C (ε ^ 2)
  exact ⟨hdeg, by rw [hmon.leadingCoeff]; exact zero_lt_one⟩

/-- Curve parameterization and exact lift identity for `eq:funapproxex1` and `eq:cubiccurveex1`. -/
theorem besselCubicLift_on_curve (ε : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    let φ : ℝ[X] := X ^ 3 - C (ε ^ 2)
    let x : ℝ := Real.signedCbrt (t ^ 2 + ε ^ 2)
    let y : ℝ := t
    (x, y) ∈ locus φ ∧ y ∈ Set.Icc (-1 : ℝ) 1 ∧
      x ∈ Set.Icc (Real.signedCbrt (ε ^ 2)) (Real.signedCbrt (1 + ε ^ 2)) ∧
      besselCubicLift (x : ℂ) (y : ℂ) =
        (Real.besselJ 1 (10 * t + 20 * Real.signedCbrt (t ^ 2 + ε ^ 2)) : ℂ) := by
  intro φ x y
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hloc : (x, y) ∈ locus φ := by
    rw [mem_locus_iff]
    change y ^ 2 = (X ^ 3 - C (ε ^ 2) : ℝ[X]).eval x
    simp only [eval_sub, eval_pow, eval_X, eval_C, x, y, Real.signedCbrt_pow_three]
    ring
  have hx_mem : x ∈ Set.Icc (Real.signedCbrt (ε ^ 2)) (Real.signedCbrt (1 + ε ^ 2)) :=
    ⟨Real.strictMono_signedCbrt.monotone (by linarith [sq_nonneg t]),
      Real.strictMono_signedCbrt.monotone (by linarith [ht2_le])⟩
  refine ⟨hloc, ht, hx_mem, ?_⟩
  simp only [besselCubicLift_apply, x, y]
  have hcast := Real.ofReal_besselJ_natCast 1 (10 * t + 20 * Real.signedCbrt (t ^ 2 + ε ^ 2))
  push_cast at hcast ⊢
  rw [hcast]

/-- Connection between `singInverse` and `besselCubicLift` for `eq:funapproxex1`, expressed via
`Real.besselJ` and `Real.signedCbrt`. -/
theorem singInverse_bessel_eq (ε t : ℝ) :
    singInverse (fun u ↦ Real.signedCbrt (u + ε ^ 2))
        (fun q ↦ (besselCubicLift (q.1 : ℂ) (q.2 : ℂ)).re) t =
      Real.besselJ 1 (10 * t + 20 * Real.signedCbrt (t ^ 2 + ε ^ 2)) := by
  simp only [singInverse_apply, besselCubicLift_apply]
  have hcast := Real.ofReal_besselJ_natCast 1 (10 * t + 20 * Real.signedCbrt (t ^ 2 + ε ^ 2))
  push_cast at hcast ⊢
  rw [← hcast, Complex.ofReal_re]

/-- Sharpness witness for `ε = 0` in `eq:funapproxex1`: `t ↦ Real.signedCbrt (t ^ 2)` is not
differentiable at `0` because the difference quotients at `t = s ^ 3` equal `1 / s → ∞` as
`s → 0⁺`. -/
theorem not_differentiableAt_signedCbrt_sq_zero :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ Real.signedCbrt (t ^ 2)) 0 := by
  intro hdiff
  set L := deriv (fun t : ℝ ↦ Real.signedCbrt (t ^ 2)) 0
  have hL : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ • (Real.signedCbrt ((0 + t) ^ 2) - Real.signedCbrt (0 ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
    hdiff.hasDerivAt.tendsto_slope_zero_right
  have hbound : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      x⁻¹ • (Real.signedCbrt ((0 + x) ^ 2) - Real.signedCbrt (0 ^ 2)) < |L| + 1 :=
    hL.eventually (Iio_mem_nhds (by linarith [le_abs_self L]))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδ, hmem⟩ := hbound
  set s := min (δ / 2) (min (1 / (|L| + 2)) 1)
  have hs_pos : 0 < s := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hs_le_one : s ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hs3_pos : 0 < s ^ 3 := pow_pos hs_pos 3
  have hs3_lt : s ^ 3 < δ := by
    have h1 : s ^ 3 ≤ s := by nlinarith [sq_nonneg s]
    have h2 : s ≤ δ / 2 := min_le_left _ _
    linarith
  have hlt := hmem (y := s ^ 3) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs3_pos]
    exact hs3_lt) hs3_pos
  have hval :
      (s ^ 3)⁻¹ • (Real.signedCbrt ((0 + s ^ 3) ^ 2) - Real.signedCbrt (0 ^ 2)) = 1 / s := by
    rw [zero_add, show (s ^ 3) ^ 2 = (s ^ 2) ^ 3 by ring, Real.signedCbrt_cube,
      show (0 : ℝ) ^ 2 = 0 by norm_num, Real.signedCbrt_zero, sub_zero, smul_eq_mul]
    field_simp [hs_pos.ne']
  rw [hval] at hlt
  have hinv : |L| + 2 ≤ 1 / s := by
    rw [le_div_iff₀ hs_pos]
    have hs_le : s ≤ 1 / (|L| + 2) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hs_le (show 0 ≤ |L| + 2 by positivity)
    rwa [mul_one_div_cancel (by positivity)] at hmul
  linarith

/-- Regularity contrast at `ε = 0`: `besselCubicLift` is entire on `ℂ × ℂ`, whereas the univariate
cube-root singularity `t ↦ Real.signedCbrt (t ^ 2)` fails to be differentiable at `0`. -/
theorem bessel_lift_vs_base_regularity_witness :
    AnalyticOnNhd ℂ (Function.uncurry besselCubicLift) Set.univ ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ Real.signedCbrt (t ^ 2)) 0 :=
  ⟨analyticOnNhd_besselCubicLift, not_differentiableAt_signedCbrt_sq_zero⟩

end BesselLift

/-! ### 4. Algebraic Hermite–Padé Approximation (`eq:minprob`–`eq:HPinterp`) -/

section HermitePade

/-- Discrete bilinear pairing `⟨f, g⟩_N = ∑ k, w_k f(x_{k,N}) g(x_{k,N})` (`eq:HPdiscinnerprod`).
-/
def hpDiscreteInner {N : ℕ} (w xN : Fin N → ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∑ k : Fin N, w k * f (xN k) * g (xN k)

/-- Definitional unfolding of `hpDiscreteInner`. -/
lemma hpDiscreteInner_def {N : ℕ} (w xN : Fin N → ℝ) :
    hpDiscreteInner w xN = fun f g ↦ ∑ k : Fin N, w k * f (xN k) * g (xN k) := rfl

/-- Pointwise evaluation of `hpDiscreteInner`. -/
@[simp, grind =] lemma hpDiscreteInner_apply {N : ℕ} (w xN : Fin N → ℝ) (f g : ℝ → ℝ) :
    hpDiscreteInner w xN f g = ∑ k : Fin N, w k * f (xN k) * g (xN k) := rfl

/-- Symmetry of `hpDiscreteInner`. -/
lemma hpDiscreteInner_comm {N : ℕ} (w xN : Fin N → ℝ) (f g : ℝ → ℝ) :
    hpDiscreteInner w xN f g = hpDiscreteInner w xN g f := by
  simp only [hpDiscreteInner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Left additivity of `hpDiscreteInner`. -/
lemma hpDiscreteInner_add_left {N : ℕ} (w xN : Fin N → ℝ) (f₁ f₂ g : ℝ → ℝ) :
    hpDiscreteInner w xN (fun x ↦ f₁ x + f₂ x) g =
      hpDiscreteInner w xN f₁ g + hpDiscreteInner w xN f₂ g := by
  simp only [hpDiscreteInner_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Left scalar homogeneity of `hpDiscreteInner`. -/
lemma hpDiscreteInner_smul_left {N : ℕ} (w xN : Fin N → ℝ) (c : ℝ) (f g : ℝ → ℝ) :
    hpDiscreteInner w xN (fun x ↦ c * f x) g = c * hpDiscreteInner w xN f g := by
  simp only [hpDiscreteInner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Nonnegativity of `hpDiscreteInner w xN f f` when `∀ k, 0 ≤ w k`. -/
lemma hpDiscreteInner_self_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k, 0 ≤ w k)
    (xN : Fin N → ℝ) (f : ℝ → ℝ) : 0 ≤ hpDiscreteInner w xN f f := by
  rw [hpDiscreteInner_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [mul_assoc, ← sq]
  exact mul_nonneg (hw k) (sq_nonneg _)

/-- Evaluation of the algebraic Hermite–Padé relation `∑ i, P_i(x) ψ^i` (`eq:psidef`). -/
def hpEvalAt {m : ℕ} (P : Fin (m + 1) → ℝ[X]) (x ψ : ℝ) : ℝ :=
  ∑ i : Fin (m + 1), (P i).eval x * ψ ^ i.1

/-- Definitional unfolding of `hpEvalAt`. -/
lemma hpEvalAt_def {m : ℕ} (P : Fin (m + 1) → ℝ[X]) :
    hpEvalAt P = fun x ψ ↦ ∑ i : Fin (m + 1), (P i).eval x * ψ ^ i.1 := rfl

/-- Evaluation of `hpEvalAt`. -/
@[simp, grind =] lemma hpEvalAt_apply {m : ℕ} (P : Fin (m + 1) → ℝ[X]) (x ψ : ℝ) :
    hpEvalAt P x ψ = ∑ i : Fin (m + 1), (P i).eval x * ψ ^ i.1 := rfl

/-- Rational branch characterization for `m = 1` Hermite–Padé approximation (`§4.1`). -/
theorem hpEvalAt_one_eq_zero_iff (P : Fin 2 → ℝ[X]) {x ψ : ℝ} (h1 : (P 1).eval x ≠ 0) :
    hpEvalAt P x ψ = 0 ↔ ψ = -(P 0).eval x / (P 1).eval x := by
  rw [hpEvalAt_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]
  constructor <;> intro h
  · rw [eq_div_iff h1]; linarith
  · rw [h, mul_div_cancel₀ _ h1]; ring

/-- Polynomial branch characterization for `m = 1` with `P 1 = 1` (`§4.1`). -/
theorem hpEvalAt_one_monic_eq_zero_iff (P : Fin 2 → ℝ[X]) (h1 : P 1 = 1) (x ψ : ℝ) :
    hpEvalAt P x ψ = 0 ↔ ψ = -(P 0).eval x := by
  have hev : (P 1).eval x = 1 := by rw [h1, eval_one]
  have hiff := hpEvalAt_one_eq_zero_iff P (by rw [hev]; exact one_ne_zero) (ψ := ψ)
  rwa [hev, div_one] at hiff

/-- Polynomial of degree at most `d` determined by coefficient vector `c : Fin (d + 1) → ℝ`. -/
noncomputable def hpPolyOfCoeffs {d : ℕ} (c : Fin (d + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (d + 1), C (c j) * X ^ j.1

/-- Definitional unfolding of `hpPolyOfCoeffs`. -/
lemma hpPolyOfCoeffs_def {d : ℕ} (c : Fin (d + 1) → ℝ) :
    hpPolyOfCoeffs c = ∑ j : Fin (d + 1), C (c j) * X ^ j.1 := rfl

/-- Pointwise evaluation of `hpPolyOfCoeffs`. -/
@[simp, grind =] lemma hpPolyOfCoeffs_eval {d : ℕ} (c : Fin (d + 1) → ℝ) (x : ℝ) :
    (hpPolyOfCoeffs c).eval x = ∑ j : Fin (d + 1), c j * x ^ j.1 := by
  simp [hpPolyOfCoeffs_def, eval_finsetSum]

/-- Every `hpPolyOfCoeffs c` lies in `degreeLT ℝ (d + 1)`. -/
lemma hpPolyOfCoeffs_mem_degreeLT {d : ℕ} (c : Fin (d + 1) → ℝ) :
    hpPolyOfCoeffs c ∈ degreeLT ℝ (d + 1) := by
  rw [hpPolyOfCoeffs_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  refine mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_))
  have hnd : (C (c j) * X ^ j.1).natDegree ≤ j.1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le j.1)
  exact hnd.trans_lt j.isLt

/-- Recovery of any polynomial `p ∈ degreeLT ℝ (d + 1)` from its first `d + 1` coefficients. -/
lemma hpPolyOfCoeffs_coeffs_eq_self {d : ℕ} {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (d + 1)) :
    hpPolyOfCoeffs (fun j : Fin (d + 1) ↦ p.coeff j.1) = p := by
  rw [hpPolyOfCoeffs_def, Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) (d + 1)]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · exact (p.as_sum_range_C_mul_X_pow' ((natDegree_lt_iff_degree_lt hp0).mpr
      (mem_degreeLT.mp hp))).symm

/-- Injectivity of `hpPolyOfCoeffs`. -/
lemma hpPolyOfCoeffs_injective (d : ℕ) : Function.Injective (hpPolyOfCoeffs (d := d)) := by
  intro c₁ c₂ h
  ext j
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff j.1) h
  simpa [hpPolyOfCoeffs_def, coeff_C_mul_X_pow, Fin.val_inj] using hc

/-- Squared discrete residual norm `‖∑ i, p_i f^i‖_N²` on coefficient space (`eq:minprob`). -/
noncomputable def hpResidualNormSq {N m d : ℕ} (w xN : Fin N → ℝ) (f : ℝ → ℝ)
    (c : Fin (m + 1) → Fin (d + 1) → ℝ) : ℝ :=
  hpDiscreteInner w xN
    (fun x ↦ hpEvalAt (fun i ↦ hpPolyOfCoeffs (c i)) x (f x))
    (fun x ↦ hpEvalAt (fun i ↦ hpPolyOfCoeffs (c i)) x (f x))

/-- Definitional unfolding of `hpResidualNormSq`. -/
lemma hpResidualNormSq_def {N m d : ℕ} (w xN : Fin N → ℝ) (f : ℝ → ℝ)
    (c : Fin (m + 1) → Fin (d + 1) → ℝ) :
    hpResidualNormSq w xN f c =
      hpDiscreteInner w xN
        (fun x ↦ hpEvalAt (fun i ↦ hpPolyOfCoeffs (c i)) x (f x))
        (fun x ↦ hpEvalAt (fun i ↦ hpPolyOfCoeffs (c i)) x (f x)) := rfl

/-- Explicit sum formula for `hpResidualNormSq`. -/
@[simp, grind =] lemma hpResidualNormSq_apply {N m d : ℕ} (w xN : Fin N → ℝ) (f : ℝ → ℝ)
    (c : Fin (m + 1) → Fin (d + 1) → ℝ) :
    hpResidualNormSq w xN f c =
      ∑ k : Fin N, w k *
        (∑ i : Fin (m + 1), (∑ j : Fin (d + 1), c i j * xN k ^ j.1) * f (xN k) ^ i.1) ^ 2 := by
  simp only [hpResidualNormSq_def, hpDiscreteInner_def, hpEvalAt_apply, hpPolyOfCoeffs_eval,
    mul_assoc, ← sq]

/-- Euclidean unit sphere in the coefficient space `Fin (m + 1) → Fin (d + 1) → ℝ`. -/
def hpUnitSphere (m d : ℕ) : Set (Fin (m + 1) → Fin (d + 1) → ℝ) :=
  {c | ∑ i : Fin (m + 1), ∑ j : Fin (d + 1), c i j ^ 2 = 1}

/-- Definitional unfolding of `hpUnitSphere`. -/
lemma hpUnitSphere_def (m d : ℕ) :
    hpUnitSphere m d = {c | ∑ i : Fin (m + 1), ∑ j : Fin (d + 1), c i j ^ 2 = 1} := rfl

/-- Membership characterization for `hpUnitSphere`. -/
@[simp, grind =] lemma mem_hpUnitSphere_iff {m d : ℕ} {c : Fin (m + 1) → Fin (d + 1) → ℝ} :
    c ∈ hpUnitSphere m d ↔ ∑ i : Fin (m + 1), ∑ j : Fin (d + 1), c i j ^ 2 = 1 := Iff.rfl

/-- `hpUnitSphere m d` is nonempty for all `m, d : ℕ`. -/
lemma hpUnitSphere_nonempty (m d : ℕ) : (hpUnitSphere m d).Nonempty := by
  refine ⟨fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, ?_⟩
  rw [mem_hpUnitSphere_iff]
  rw [Finset.sum_eq_single 0 (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun h ↦ absurd (Finset.mem_univ 0) h)]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
  simp

/-- `hpUnitSphere m d` is compact in `Fin (m + 1) → Fin (d + 1) → ℝ`. -/
theorem isCompact_hpUnitSphere (m d : ℕ) : IsCompact (hpUnitSphere m d) := by
  have hcont : Continuous (fun c : Fin (m + 1) → Fin (d + 1) → ℝ ↦
      ∑ i : Fin (m + 1), ∑ j : Fin (d + 1), c i j ^ 2) := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_apply j).comp (continuous_apply i)).pow 2
  have hclosed : IsClosed (hpUnitSphere m d) := isClosed_singleton.preimage hcont
  have hsub : hpUnitSphere m d ⊆ Metric.closedBall 0 1 := by
    intro c hc
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hsq : c i j ^ 2 ≤ 1 := by
      have h1 : c i j ^ 2 ≤ ∑ j' : Fin (d + 1), c i j' ^ 2 :=
        Finset.single_le_sum (fun j' _ ↦ sq_nonneg (c i j')) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin (d + 1), c i j' ^ 2 ≤
          ∑ i' : Fin (m + 1), ∑ j' : Fin (d + 1), c i' j' ^ 2 :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (c i' j'))
          (Finset.mem_univ i)
      linarith [mem_hpUnitSphere_iff.mp hc]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  exact (isCompact_closedBall (0 : Fin (m + 1) → Fin (d + 1) → ℝ) 1).of_isClosed_subset
    hclosed hsub

private lemma continuous_hpResidualNormSq {N m d : ℕ} (w xN : Fin N → ℝ) (f : ℝ → ℝ) :
    Continuous (hpResidualNormSq (N := N) (m := m) (d := d) w xN f) := by
  have hfun : (hpResidualNormSq (N := N) (m := m) (d := d) w xN f) = fun c ↦
      ∑ k : Fin N, w k *
        (∑ i : Fin (m + 1), (∑ j : Fin (d + 1), c i j * xN k ^ j.1) * f (xN k) ^ i.1) ^ 2 := by
    ext c; exact hpResidualNormSq_apply w xN f c
  rw [hfun]
  refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((continuous_finsetSum _ fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp (continuous_apply i)).mul continuous_const).mul
        continuous_const).pow 2)

/-- Existence of a unit-sphere minimizer for the Hermite–Padé least-squares objective (`eq:minprob`)
whenever `∀ k, 0 ≤ w k`. -/
theorem exists_isMinOn_hpResidualNormSq {N m d : ℕ} {w : Fin N → ℝ} (hw : ∀ k, 0 ≤ w k)
    (xN : Fin N → ℝ) (f : ℝ → ℝ) :
    ∃ c ∈ hpUnitSphere m d,
      IsMinOn (hpResidualNormSq w xN f) (hpUnitSphere m d) c ∧ 0 ≤ hpResidualNormSq w xN f c := by
  obtain ⟨c, hc_mem, hc_min⟩ := (isCompact_hpUnitSphere m d).exists_isMinOn
    (hpUnitSphere_nonempty m d) (continuous_hpResidualNormSq w xN f).continuousOn
  exact ⟨c, hc_mem, hc_min, hpDiscreteInner_self_nonneg hw xN _⟩

/-- Linear evaluation map `(c i j) ↦ (∑ i, (∑ j, c i j * x_k^j) * f(x_k)^i)_{k < N}` used in the
Hermite–Padé interpolation theorem (`eq:HPinterp`). -/
def hpEvalLinearMap {N m d : ℕ} (xN : Fin N → ℝ) (f : ℝ → ℝ) :
    (Fin (m + 1) → Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun c k := ∑ i : Fin (m + 1), (∑ j : Fin (d + 1), c i j * xN k ^ j.1) * f (xN k) ^ i.1
  map_add' c₁ c₂ := by
    ext k
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      calc (∑ j : Fin (d + 1), r * c i j * xN k ^ j.1) * f (xN k) ^ i.1
          = (r * ∑ j : Fin (d + 1), c i j * xN k ^ j.1) * f (xN k) ^ i.1 := by
              rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = r * ((∑ j : Fin (d + 1), c i j * xN k ^ j.1) * f (xN k) ^ i.1) := by ring

/-- Definitional unfolding of `hpEvalLinearMap`. -/
lemma hpEvalLinearMap_def {N m d : ℕ} (xN : Fin N → ℝ) (f : ℝ → ℝ)
    (c : Fin (m + 1) → Fin (d + 1) → ℝ) :
    hpEvalLinearMap xN f c =
      fun k ↦ ∑ i : Fin (m + 1), (∑ j : Fin (d + 1), c i j * xN k ^ j.1) * f (xN k) ^ i.1 := rfl

/-- Pointwise evaluation of `hpEvalLinearMap`. -/
@[simp, grind =] lemma hpEvalLinearMap_apply {N m d : ℕ} (xN : Fin N → ℝ) (f : ℝ → ℝ)
    (c : Fin (m + 1) → Fin (d + 1) → ℝ) (k : Fin N) :
    hpEvalLinearMap xN f c k =
      ∑ i : Fin (m + 1), (∑ j : Fin (d + 1), c i j * xN k ^ j.1) * f (xN k) ^ i.1 := rfl

/-- **Hermite–Padé interpolation theorem (`eq:HPinterp`)**: when `N ≤ m * (d + 1) + d`, the
evaluation map has a nontrivial kernel, yielding a unit-sphere coefficient family whose residual
vanishes at every sample point (hence `hpResidualNormSq = 0`). -/
theorem exists_unit_sphere_hpResidualNormSq_eq_zero {N m d : ℕ} (w xN : Fin N → ℝ)
    (f : ℝ → ℝ) (hN : N ≤ m * (d + 1) + d) :
    ∃ c ∈ hpUnitSphere m d,
      (∀ k : Fin N, hpEvalAt (fun i ↦ hpPolyOfCoeffs (c i)) (xN k) (f (xN k)) = 0) ∧
      hpResidualNormSq w xN f c = 0 := by
  let T := hpEvalLinearMap (m := m) (d := d) xN f
  have hdom : Module.finrank ℝ (Fin (m + 1) → Fin (d + 1) → ℝ) = (m + 1) * (d + 1) := by
    simp [Module.finrank_pi_fintype]
  have hcod : Module.finrank ℝ (Fin N → ℝ) = N := by
    simp
  have hrk : Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (LinearMap.ker T) =
      (m + 1) * (d + 1) := by
    rw [← hdom]; exact LinearMap.finrank_range_add_finrank_ker T
  have hrange_le : Module.finrank ℝ (LinearMap.range T) ≤ N :=
    (Submodule.finrank_le (LinearMap.range T)).trans hcod.le
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have hlt : N < (m + 1) * (d + 1) := by nlinarith
    omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hsum_pos : 0 < ∑ i : Fin (m + 1), ∑ j : Fin (d + 1), c₀ i j ^ 2 := by
    have hne_coord : ∃ i j, c₀ i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hc₀_ne (funext fun i ↦ funext fun j ↦ h i j)
    obtain ⟨i₀, j₀, hij⟩ := hne_coord
    have hsq_pos : 0 < c₀ i₀ j₀ ^ 2 := sq_pos_of_ne_zero hij
    have h1 : c₀ i₀ j₀ ^ 2 ≤ ∑ j : Fin (d + 1), c₀ i₀ j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (c₀ i₀ j)) (Finset.mem_univ j₀)
    have h2 : ∑ j : Fin (d + 1), c₀ i₀ j ^ 2 ≤
        ∑ i : Fin (m + 1), ∑ j : Fin (d + 1), c₀ i j ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (c₀ i j))
        (Finset.mem_univ i₀)
    linarith
  set r : ℝ := Real.sqrt (∑ i : Fin (m + 1), ∑ j : Fin (d + 1), c₀ i j ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
  let c : Fin (m + 1) → Fin (d + 1) → ℝ := r⁻¹ • c₀
  have hc_sph : c ∈ hpUnitSphere m d := by
    rw [mem_hpUnitSphere_iff]
    have hsq : ∑ i : Fin (m + 1), ∑ j : Fin (d + 1), (r⁻¹ * c₀ i j) ^ 2 =
        (r ^ 2)⁻¹ * ∑ i : Fin (m + 1), ∑ j : Fin (d + 1), c₀ i j ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, inv_pow]
    change ∑ i : Fin (m + 1), ∑ j : Fin (d + 1), (r⁻¹ * c₀ i j) ^ 2 = 1
    rw [hsq, Real.sq_sqrt hsum_pos.le, inv_mul_cancel₀ hsum_pos.ne']
  have hc_ker : T c = 0 := by
    have hmem : c ∈ LinearMap.ker T := Submodule.smul_mem (LinearMap.ker T) r⁻¹ hc₀_mem
    exact LinearMap.mem_ker.mp hmem
  have hpt : ∀ k : Fin N, hpEvalAt (fun i ↦ hpPolyOfCoeffs (c i)) (xN k) (f (xN k)) = 0 := by
    intro k
    have hk := congrFun hc_ker k
    simpa [T, hpEvalLinearMap_apply, hpEvalAt_apply, hpPolyOfCoeffs_eval] using hk
  refine ⟨c, hc_sph, hpt, ?_⟩
  rw [hpResidualNormSq_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    have hk := hpt k
    simp only [hpEvalAt_apply, hpPolyOfCoeffs_eval] at hk
    simp [hk]

/-- In the interpolation regime `N ≤ m * (d + 1) + d` with nonnegative weights, the minimum of
`hpResidualNormSq` on the Euclidean unit sphere is `0`. -/
theorem isMinOn_unit_sphere_hpResidualNormSq_eq_zero {N m d : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k, 0 ≤ w k) (xN : Fin N → ℝ) (f : ℝ → ℝ) (hN : N ≤ m * (d + 1) + d) :
    ∃ c ∈ hpUnitSphere m d,
      IsMinOn (hpResidualNormSq w xN f) (hpUnitSphere m d) c ∧ hpResidualNormSq w xN f c = 0 := by
  obtain ⟨c, hc_sph, _, hc_zero⟩ := exists_unit_sphere_hpResidualNormSq_eq_zero w xN f hN
  refine ⟨c, hc_sph, fun c' _ ↦ ?_, hc_zero⟩
  rw [hc_zero]
  exact hpDiscreteInner_self_nonneg hw xN _

/-- Interpolation corollary in `degreeLT ℝ (d + 1)` (`eq:HPinterp`): when `N ≤ m * (d + 1) + d`,
there exists a nonzero tuple `P : Fin (m + 1) → degreeLT ℝ (d + 1)` interpolating `f` at `xN`. -/
theorem exists_degreeLT_hpEvalAt_eq_zero {N m d : ℕ} (xN : Fin N → ℝ) (f : ℝ → ℝ)
    (hN : N ≤ m * (d + 1) + d) :
    ∃ P : Fin (m + 1) → degreeLT ℝ (d + 1), P ≠ 0 ∧
      ∀ k : Fin N, hpEvalAt (fun i ↦ (P i : ℝ[X])) (xN k) (f (xN k)) = 0 := by
  obtain ⟨c, hc_sph, hpt, _⟩ := exists_unit_sphere_hpResidualNormSq_eq_zero 0 xN f hN
  refine ⟨fun i ↦ ⟨hpPolyOfCoeffs (c i), hpPolyOfCoeffs_mem_degreeLT (c i)⟩, ?_, hpt⟩
  intro hzero
  have hc0 : c = 0 := by
    ext i j
    have hi : hpPolyOfCoeffs (c i) = 0 := congrArg Subtype.val (congrFun hzero i)
    have hz : hpPolyOfCoeffs (0 : Fin (d + 1) → ℝ) = 0 := by simp [hpPolyOfCoeffs_def]
    have hic := hpPolyOfCoeffs_injective d (hi.trans hz.symm)
    exact congrFun hic j
  have h01 : (0 : ℝ) = 1 := by
    simpa [hc0] using mem_hpUnitSphere_iff.mp hc_sph
  norm_num at h01

/-- Sharpness witness for overdetermined Hermite–Padé approximation (`N > m * (d + 1) + d`):
for `m = 1, d = 0, N = 2`, `w = ![1, 1]`, `xN = ![0, 1]`, `f 0 = 0`, `f 1 = 1`, every unit-sphere
coefficient choice has strictly positive `hpResidualNormSq`. -/
theorem hpResidualNormSq_overdetermined_pos_witness (c : Fin 2 → Fin 1 → ℝ)
    (hc : c ∈ hpUnitSphere 1 0) (f : ℝ → ℝ) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    0 < hpResidualNormSq ![1, 1] ![0, 1] f c := by
  have hc_eq : c 0 0 ^ 2 + c 1 0 ^ 2 = 1 := by
    simpa [hpUnitSphere_def, Fin.sum_univ_two, Fin.sum_univ_one] using hc
  have hres : hpResidualNormSq ![1, 1] ![0, 1] f c =
      c 0 0 ^ 2 + (c 0 0 + c 1 0) ^ 2 := by
    simp [hpResidualNormSq_apply, Fin.sum_univ_two, hf0, hf1]
  rw [hres]
  by_contra hle
  push Not at hle
  have h1 : c 0 0 ^ 2 = 0 := by nlinarith [sq_nonneg (c 0 0), sq_nonneg (c 0 0 + c 1 0)]
  have h2 : (c 0 0 + c 1 0) ^ 2 = 0 := by nlinarith [sq_nonneg (c 0 0), sq_nonneg (c 0 0 + c 1 0)]
  have hc0 : c 0 0 = 0 := sq_eq_zero_iff.mp h1
  have hc01 : c 0 0 + c 1 0 = 0 := sq_eq_zero_iff.mp h2
  have hc1 : c 1 0 = 0 := by linarith
  nlinarith

end HermitePade

/-! ### 5. Differential Equations on Cubic Curves (`eq:collder`–`eq:decoeffs`) -/

section DifferentialEquations

/-- `HasDerivAt` version of the collocation differentiation identity (`eq:collder`) at any point
`x` with `0 < φ.eval x`. -/
theorem hasDerivAt_even_add_sqrt_eval_mul_odd (φ : ℝ[X]) {u_e u_o : ℝ → ℝ} {x de do_ : ℝ}
    (hφ : 0 < φ.eval x) (he : HasDerivAt u_e de x) (ho : HasDerivAt u_o do_ x) :
    HasDerivAt (fun t ↦ u_e t + Real.sqrt (φ.eval t) * u_o t)
      (de + Real.sqrt (φ.eval x) * (do_ + (φ.derivative.eval x / (2 * φ.eval x)) * u_o x)) x := by
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (φ.eval t))
      ((1 / (2 * Real.sqrt (φ.eval x))) * φ.derivative.eval x) x :=
    (Real.hasDerivAt_sqrt hφ.ne').comp x (φ.hasDerivAt x)
  have hprod : HasDerivAt (fun t ↦ Real.sqrt (φ.eval t) * u_o t)
      ((1 / (2 * Real.sqrt (φ.eval x)) * φ.derivative.eval x) * u_o x +
        Real.sqrt (φ.eval x) * do_) x :=
    hsqrt.mul ho
  have hsum := he.add hprod
  refine hsum.congr_deriv ?_
  have hsq : Real.sqrt (φ.eval x) * Real.sqrt (φ.eval x) = φ.eval x := Real.mul_self_sqrt hφ.le
  have hsqrt_ne : Real.sqrt (φ.eval x) ≠ 0 := (Real.sqrt_pos.mpr hφ).ne'
  calc de + (1 / (2 * Real.sqrt (φ.eval x)) * φ.derivative.eval x * u_o x +
          Real.sqrt (φ.eval x) * do_)
      = de + Real.sqrt (φ.eval x) *
          (do_ + (φ.derivative.eval x / (2 * (Real.sqrt (φ.eval x) * Real.sqrt (φ.eval x)))) *
            u_o x) := by
        field_simp [hsqrt_ne]
        ring
    _ = de + Real.sqrt (φ.eval x) * (do_ + (φ.derivative.eval x / (2 * φ.eval x)) * u_o x) := by
        rw [hsq]

/-- Derivative identity (`eq:collder`) for `u_e(x) + √φ(x) u_o(x)` at `0 < φ.eval x`. -/
theorem deriv_even_add_sqrt_eval_mul_odd (φ : ℝ[X]) {u_e u_o : ℝ → ℝ} {x : ℝ}
    (hφ : 0 < φ.eval x) (he : DifferentiableAt ℝ u_e x) (ho : DifferentiableAt ℝ u_o x) :
    deriv (fun t ↦ u_e t + Real.sqrt (φ.eval t) * u_o t) x =
      deriv u_e x + Real.sqrt (φ.eval x) *
        (deriv u_o x + (φ.derivative.eval x / (2 * φ.eval x)) * u_o x) :=
  (hasDerivAt_even_add_sqrt_eval_mul_odd φ hφ he.hasDerivAt ho.hasDerivAt).deriv

private lemma hasDerivAt_poly_sum (p : ℕ → ℝ[X]) (a : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ ∑ k ∈ Finset.range N, a k * (p k).eval t)
      (∑ k ∈ Finset.range N, a k * (p k).derivative.eval x) x := by
  simpa using HasDerivAt.fun_sum fun k _ ↦ ((p k).hasDerivAt x).const_mul (a k)

/-- Polynomial collocation derivative expansion (`eq:collder`) at any `x` with `0 < φ.eval x`. -/
theorem deriv_poly_collocation_sum (φ : ℝ[X]) (p : ℕ → ℝ[X]) (a b : ℕ → ℝ) (N : ℕ)
    {x : ℝ} (hφ : 0 < φ.eval x) :
    deriv (fun t ↦ (∑ k ∈ Finset.range N, a k * (p k).eval t) +
        Real.sqrt (φ.eval t) * (∑ k ∈ Finset.range N, b k * (p k).eval t)) x =
      (∑ k ∈ Finset.range N, a k * (p k).derivative.eval x) +
        Real.sqrt (φ.eval x) * ∑ k ∈ Finset.range N,
          b k * ((p k).derivative.eval x +
            (φ.derivative.eval x / (2 * φ.eval x)) * (p k).eval x) := by
  have hd := (hasDerivAt_even_add_sqrt_eval_mul_odd φ hφ (hasDerivAt_poly_sum p a N x)
    (hasDerivAt_poly_sum p b N x)).deriv
  rw [hd]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg (Real.sqrt (φ.eval x) * ·) (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Collocation derivative identity (`eq:collder`, `l. 1820`) evaluated at orthogonal-polynomial
collocation nodes `orthoZero p N k` inside `(A, B) ⊆ posDomain φ`. -/
theorem collocation_deriv_orthoZero {μ : MeasureTheory.Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {A B : ℝ}
    (hsupp : μ (Set.Icc A B)ᶜ = 0) {φ : ℝ[X]} (hsub : Set.Ioo A B ⊆ posDomain φ)
    (a b : ℕ → ℝ) (N : ℕ) (k : Fin N) :
    let x := orthoZero p N k
    0 < φ.eval x ∧
      deriv (fun t ↦ (∑ j ∈ Finset.range N, a j * (p j).eval t) +
          Real.sqrt (φ.eval t) * (∑ j ∈ Finset.range N, b j * (p j).eval t)) x =
        (∑ j ∈ Finset.range N, a j * (p j).derivative.eval x) +
          Real.sqrt (φ.eval x) * ∑ j ∈ Finset.range N, b j *
            ((p j).derivative.eval x + (φ.derivative.eval x / (2 * φ.eval x)) * (p j).eval x) := by
  have hx : orthoZero p N k ∈ Set.Ioo A B :=
    orthoZero_mem_Ioo hO hsupp N k
  have hφ : 0 < φ.eval (orthoZero p N k) := mem_posDomain_iff.mp (hsub hx)
  exact ⟨hφ, deriv_poly_collocation_sum φ p a b N hφ⟩

/-- Counterexample for `paper_OPs_cubic.tex` `l. 1818` (`eq:collder`), where `p_k(w)` in
`\frac{\phi'}{2\phi} p_k(w)` is printed as `p_k'(w)`: on `φ = X ^ 3` with Laguerre weight
`e^{-x}` on `(0, ∞)` (`p = genLaguerre ℝ 0`), at the Gauss–Laguerre collocation node
`x = orthoZero p 1 0 = 1`, `N = 1`, `a 0 = 0`, `b 0 = 1`, the printed formula gives `0`, whereas
the true derivative is `3 / 2`. -/
theorem collocation_erratum_line1818_counterexample :
    let φ : ℝ[X] := X ^ 3
    let μ : MeasureTheory.Measure ℝ :=
      weightMeasure (Set.Ioi 0) (fun t ↦ t ^ (0 : ℝ) * Real.exp (-t))
    let p : ℕ → ℝ[X] := genLaguerre ℝ 0
    let h : ℕ → ℝ := fun n ↦ Real.Gamma ((0 : ℝ) + n + 1) / (Nat.factorial n : ℝ)
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun _ ↦ 1
    let x : ℝ := orthoZero p 1 0
    IsPosCubic φ ∧ μ (posDomain φ)ᶜ = 0 ∧ IsOrthogonalPolyMeasure μ p h ∧
      x = 1 ∧ 0 < φ.eval x ∧
      deriv (fun t ↦ (∑ k ∈ Finset.range 1, a k * (p k).eval t) +
        Real.sqrt (φ.eval t) * (∑ k ∈ Finset.range 1, b k * (p k).eval t)) x = 3 / 2 ∧
      ((∑ k ∈ Finset.range 1, a k * (p k).derivative.eval x) +
        Real.sqrt (φ.eval x) * ∑ k ∈ Finset.range 1, b k *
          ((p k).derivative.eval x +
            (φ.derivative.eval x / (2 * φ.eval x)) * (p k).derivative.eval x)) = 0 ∧
      (3 / 2 : ℝ) ≠ 0 := by
  intro φ μ p h a b x
  have hcubic : IsPosCubic φ := ⟨natDegree_X_pow 3, by simp [φ]⟩
  have hsupp : μ (posDomain φ)ᶜ = 0 := weightMeasure_compl_eq_zero measurableSet_Ioi
    (fun t (ht : 0 < t) ↦ by rw [mem_posDomain_iff]; simp [φ, pow_pos ht 3]) _
  have hO : IsOrthogonalPolyMeasure μ p h := isOrthogonalPolyMeasure_laguerre (α := 0) (by norm_num)
  have hx : x = 1 := by
    have hrt := eval_orthoZero hO 1 0
    rw [show p 1 = C ((0 : ℝ) + 1) - X from genLaguerre_one ℝ 0, zero_add, C_1,
      eval_sub, eval_one, eval_X] at hrt
    linarith
  have hφ : 0 < φ.eval x := by rw [hx]; simp [φ]
  refine ⟨hcubic, hsupp, hO, hx, hφ, ?_, ?_, by norm_num⟩
  · rw [deriv_poly_collocation_sum φ p a b 1 hφ, hx]
    simp [φ, p, a, b]
    norm_num
  · rw [hx]; simp [φ, p, a, b]

/-- Cubic polynomial `φ(x) = (x + 1 + ε)(x + 2)(x + 3)` for Example 1 (`eq:ell_int_sol`). -/
noncomputable def ellipticEx1Poly (ε : ℝ) : ℝ[X] :=
  (X + C (1 + ε)) * (X + C 2) * (X + C 3)

/-- Definitional unfolding of `ellipticEx1Poly`. -/
lemma ellipticEx1Poly_def (ε : ℝ) :
    ellipticEx1Poly ε = (X + C (1 + ε)) * (X + C 2) * (X + C 3) := rfl

/-- Pointwise evaluation of `ellipticEx1Poly`. -/
@[simp, grind =] lemma eval_ellipticEx1Poly (ε x : ℝ) :
    (ellipticEx1Poly ε).eval x = (x + 1 + ε) * (x + 2) * (x + 3) := by
  simp only [ellipticEx1Poly_def, eval_mul, eval_add, eval_X, eval_C]
  ring

/-- `ellipticEx1Poly ε` is a positive-leading cubic for every `ε : ℝ` (in particular `0 ≤ ε`). -/
lemma isPosCubic_ellipticEx1Poly (ε : ℝ) : IsPosCubic (ellipticEx1Poly ε) := by
  have hm1 : (X + C (1 + ε) : ℝ[X]).Monic := monic_X_add_C (1 + ε)
  have hm2 : (X + C (2 : ℝ)).Monic := monic_X_add_C 2
  have hm3 : (X + C (3 : ℝ)).Monic := monic_X_add_C 3
  have hm : (ellipticEx1Poly ε).Monic := by
    rw [ellipticEx1Poly_def]
    exact (hm1.mul hm2).mul hm3
  have hdeg : (ellipticEx1Poly ε).natDegree = 3 := by
    rw [ellipticEx1Poly_def, (hm1.mul hm2).natDegree_mul hm3, hm1.natDegree_mul hm2,
      natDegree_X_add_C, natDegree_X_add_C, natDegree_X_add_C]
  exact ⟨hdeg, by rw [hm.leadingCoeff]; exact zero_lt_one⟩

/-- For `0 < ε` and `x ∈ [-1, 1]`, `ellipticEx1Poly ε` is strictly positive at `x`. -/
lemma ellipticEx1Poly_eval_pos {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (ellipticEx1Poly ε).eval x := by
  rw [eval_ellipticEx1Poly]
  exact mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.1])) (by linarith [hx.1])

/-- Elliptic integral solution `u(x) = ∫_{-1}^x (φ(t))^{-1/2} dt` for `eq:ell_int_sol`. -/
noncomputable def ellipticEx1Sol (ε x : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..x, 1 / Real.sqrt ((ellipticEx1Poly ε).eval t)

/-- Definitional unfolding of `ellipticEx1Sol`. -/
lemma ellipticEx1Sol_def (ε x : ℝ) :
    ellipticEx1Sol ε x = ∫ t in (-1 : ℝ)..x, 1 / Real.sqrt ((ellipticEx1Poly ε).eval t) := rfl

/-- Boundary condition `u(-1) = 0` for `ellipticEx1Sol`. -/
@[simp, grind =] lemma ellipticEx1Sol_neg_one (ε : ℝ) : ellipticEx1Sol ε (-1) = 0 := by
  simp [ellipticEx1Sol_def]

/-- `HasDerivAt` for `ellipticEx1Sol` on `[-1, 1]` when `0 < ε`. -/
theorem hasDerivAt_ellipticEx1Sol {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (ellipticEx1Sol ε) (1 / Real.sqrt ((ellipticEx1Poly ε).eval x)) x := by
  let f : ℝ → ℝ := fun t ↦ 1 / Real.sqrt ((ellipticEx1Poly ε).eval t)
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_eps : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hf_cont_Ioo : ContinuousOn f (Set.Ioo (-1 - δ) 2) := by
    intro t ht
    have hpos : 0 < (ellipticEx1Poly ε).eval t := by
      rw [eval_ellipticEx1Poly]
      have ht1 : -1 - δ < t := ht.1
      exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    exact (continuousAt_const.div ((ellipticEx1Poly ε).continuousAt.sqrt)
      (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
  have huIcc_sub : Set.uIcc (-1 : ℝ) x ⊆ Set.Ioo (-1 - δ) 2 := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with h1 | h1
    · exact ⟨by linarith [h1.1, hδ_pos], by linarith [h1.2, hx.2]⟩
    · exact ⟨by linarith [hx.1, h1.1, hδ_pos], by linarith [h1.2]⟩
  have hint : IntervalIntegrable f MeasureTheory.volume (-1) x :=
    (hf_cont_Ioo.mono huIcc_sub).intervalIntegrable
  have hx_Ioo : x ∈ Set.Ioo (-1 - δ) 2 := ⟨by linarith [hx.1, hδ_pos], by linarith [hx.2]⟩
  have hmeas : StronglyMeasurableAtFilter f (nhds x) MeasureTheory.volume :=
    hf_cont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo x hx_Ioo
  have hcontAt : ContinuousAt f x :=
    continuousAt_const.div ((ellipticEx1Poly ε).continuousAt.sqrt)
      (Real.sqrt_pos.mpr (ellipticEx1Poly_eval_pos hε hx)).ne'
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- Differential equation `√φ(x) u'(x) = 1` (`eq:ell_int_sol`) holds on `[-1, 1]` for `0 < ε`. -/
theorem deriv_ellipticEx1Sol {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt ((ellipticEx1Poly ε).eval x) * deriv (ellipticEx1Sol ε) x = 1 := by
  rw [(hasDerivAt_ellipticEx1Sol hε hx).deriv]
  have hne : Real.sqrt ((ellipticEx1Poly ε).eval x) ≠ 0 :=
    (Real.sqrt_pos.mpr (ellipticEx1Poly_eval_pos hε hx)).ne'
  exact mul_one_div_cancel hne

/-- Cubic polynomial `φ(x) = (1 - x²)(2 - x)` for Example 2 (`eq:de2sol`, `eq:decoeffs`). -/
noncomputable def singEx2Poly : ℝ[X] := (1 - X ^ 2) * (2 - X)

/-- Definitional unfolding of `singEx2Poly`. -/
lemma singEx2Poly_def : singEx2Poly = (1 - X ^ 2) * (2 - X) := rfl

/-- Pointwise evaluation of `singEx2Poly`. -/
@[simp, grind =] lemma eval_singEx2Poly (x : ℝ) :
    singEx2Poly.eval x = (1 - x ^ 2) * (2 - x) := by
  simp [singEx2Poly_def]

/-- `singEx2Poly` is monic. -/
lemma monic_singEx2Poly : singEx2Poly.Monic := by
  have heq : singEx2Poly = (X ^ 2 - C 1) * (X - C 2) := by
    rw [singEx2Poly_def]; simp only [map_one, map_ofNat]; ring
  rw [heq]
  exact (monic_X_pow_sub_C 1 two_ne_zero).mul (monic_X_sub_C 2)

/-- `singEx2Poly` has degree `3`. -/
lemma natDegree_singEx2Poly : singEx2Poly.natDegree = 3 := by
  have heq : singEx2Poly = (X ^ 2 - C 1) * (X - C 2) := by
    rw [singEx2Poly_def]; simp only [map_one, map_ofNat]; ring
  rw [heq, (monic_X_pow_sub_C (1 : ℝ) two_ne_zero).natDegree_mul (monic_X_sub_C 2),
    natDegree_X_pow_sub_C, natDegree_X_sub_C]

/-- `singEx2Poly` is a positive-leading cubic polynomial. -/
lemma isPosCubic_singEx2Poly : IsPosCubic singEx2Poly :=
  ⟨natDegree_singEx2Poly, by rw [monic_singEx2Poly.leadingCoeff]; exact zero_lt_one⟩

/-- Positivity of `singEx2Poly` on `(-1, 1)`. -/
lemma singEx2Poly_eval_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < singEx2Poly.eval x := by
  rw [eval_singEx2Poly]
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 : 0 < 2 - x := by linarith [hx.2]
  exact mul_pos h1 h2

/-- Auxiliary polynomial `A(c₂) = c₂ (½ x φ' + φ)` in `eq:decoeffs`. -/
noncomputable def singEx2Aux (c₂ : ℝ) : ℝ[X] :=
  C c₂ * (C (1 / 2 : ℝ) * X * singEx2Poly.derivative + singEx2Poly)

/-- Definitional unfolding of `singEx2Aux`. -/
lemma singEx2Aux_def (c₂ : ℝ) :
    singEx2Aux c₂ = C c₂ * (C (1 / 2 : ℝ) * X * singEx2Poly.derivative + singEx2Poly) := rfl

/-- Pointwise evaluation of `singEx2Aux`. -/
@[simp, grind =] lemma eval_singEx2Aux (c₂ x : ℝ) :
    (singEx2Aux c₂).eval x =
      c₂ * ((1 / 2 : ℝ) * x * singEx2Poly.derivative.eval x + singEx2Poly.eval x) := by
  simp [singEx2Aux_def]

private lemma natDegree_singEx2Aux_le (c₂ : ℝ) : (singEx2Aux c₂).natDegree ≤ 3 := by
  rw [singEx2Aux_def]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  · refine (natDegree_mul_le).trans ?_
    have h1 : (C (1 / 2 : ℝ) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    have h2 : singEx2Poly.derivative.natDegree ≤ 2 :=
      (natDegree_derivative_le _).trans (by rw [natDegree_singEx2Poly])
    omega
  · rw [natDegree_singEx2Poly]

/-- Coordinate-ring coefficient `y φ a₂ = φ A + c₁ φ y` (`eq:decoeffs`). -/
noncomputable def singEx2P2 (c₁ c₂ : ℝ) : CoordinateRing singEx2Poly :=
  algebraMap ℝ[X] (CoordinateRing singEx2Poly) (singEx2Poly * singEx2Aux c₂) +
    algebraMap ℝ[X] (CoordinateRing singEx2Poly) (C c₁ * singEx2Poly) * y singEx2Poly

/-- Definitional unfolding of `singEx2P2`. -/
lemma singEx2P2_def (c₁ c₂ : ℝ) :
    singEx2P2 c₁ c₂ =
      algebraMap ℝ[X] (CoordinateRing singEx2Poly) (singEx2Poly * singEx2Aux c₂) +
        algebraMap ℝ[X] (CoordinateRing singEx2Poly) (C c₁ * singEx2Poly) * y singEx2Poly := rfl

/-- Pointwise evaluation of `singEx2P2` on `locus singEx2Poly`. -/
lemma evalPoint_singEx2P2 (c₁ c₂ : ℝ) {pt : ℝ × ℝ} (hpt : pt ∈ locus singEx2Poly) :
    evalPoint singEx2Poly pt hpt (singEx2P2 c₁ c₂) =
      singEx2Poly.eval pt.1 * (singEx2Aux c₂).eval pt.1 +
        c₁ * singEx2Poly.eval pt.1 * pt.2 := by
  simp [singEx2P2_def]

/-- Coordinate-ring coefficient `y φ a₁ = -(A' φ - ½ A φ')` (`eq:decoeffs`). -/
noncomputable def singEx2P1 (c₂ : ℝ) : CoordinateRing singEx2Poly :=
  -algebraMap ℝ[X] (CoordinateRing singEx2Poly)
    ((singEx2Aux c₂).derivative * singEx2Poly -
      C (1 / 2 : ℝ) * singEx2Aux c₂ * singEx2Poly.derivative)

/-- Definitional unfolding of `singEx2P1`. -/
lemma singEx2P1_def (c₂ : ℝ) :
    singEx2P1 c₂ =
      -algebraMap ℝ[X] (CoordinateRing singEx2Poly)
        ((singEx2Aux c₂).derivative * singEx2Poly -
          C (1 / 2 : ℝ) * singEx2Aux c₂ * singEx2Poly.derivative) := rfl

/-- Pointwise evaluation of `singEx2P1` on `locus singEx2Poly`. -/
lemma evalPoint_singEx2P1 (c₂ : ℝ) {pt : ℝ × ℝ} (hpt : pt ∈ locus singEx2Poly) :
    evalPoint singEx2Poly pt hpt (singEx2P1 c₂) =
      -((singEx2Aux c₂).derivative.eval pt.1 * singEx2Poly.eval pt.1 -
        (1 / 2 : ℝ) * (singEx2Aux c₂).eval pt.1 * singEx2Poly.derivative.eval pt.1) := by
  simp [singEx2P1_def]

/-- Coordinate-ring coefficient `y φ a₀ = (A + c₁ y)³` (`eq:decoeffs`). -/
noncomputable def singEx2P0 (c₁ c₂ : ℝ) : CoordinateRing singEx2Poly :=
  (algebraMap ℝ[X] (CoordinateRing singEx2Poly) (singEx2Aux c₂) +
    algebraMap ℝ[X] (CoordinateRing singEx2Poly) (C c₁) * y singEx2Poly) ^ 3

/-- Definitional unfolding of `singEx2P0`. -/
lemma singEx2P0_def (c₁ c₂ : ℝ) :
    singEx2P0 c₁ c₂ =
      (algebraMap ℝ[X] (CoordinateRing singEx2Poly) (singEx2Aux c₂) +
        algebraMap ℝ[X] (CoordinateRing singEx2Poly) (C c₁) * y singEx2Poly) ^ 3 := rfl

/-- Pointwise evaluation of `singEx2P0` on `locus singEx2Poly`. -/
lemma evalPoint_singEx2P0 (c₁ c₂ : ℝ) {pt : ℝ × ℝ} (hpt : pt ∈ locus singEx2Poly) :
    evalPoint singEx2Poly pt hpt (singEx2P0 c₁ c₂) =
      ((singEx2Aux c₂).eval pt.1 + c₁ * pt.2) ^ 3 := by
  simp [singEx2P0_def]

/-- Exact algebraic relation `φ³ · (y φ a₀) = (y φ a₂)³` in `CoordinateRing singEx2Poly`. -/
theorem singEx2_poly_cubed_rel (c₁ c₂ : ℝ) :
    algebraMap ℝ[X] (CoordinateRing singEx2Poly) (singEx2Poly ^ 3) * singEx2P0 c₁ c₂ =
      singEx2P2 c₁ c₂ ^ 3 := by
  rw [singEx2P0_def, singEx2P2_def, map_pow, ← mul_pow, mul_add, ← map_mul]
  congr 1
  rw [← mul_assoc, ← map_mul, mul_comm singEx2Poly (C c₁)]

private lemma mem_degreeLT_of_natDegree_lt_real {p : ℝ[X]} {d : ℕ} (h : p.natDegree < d) :
    p ∈ degreeLT ℝ d :=
  mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h))

/-- Sharp degree-filtration membership `singEx2P2 c₁ c₂ ∈ Π₄(γ)` (`eq:decoeffs`). -/
theorem singEx2P2_mem_polySubspace_four (c₁ c₂ : ℝ) :
    singEx2P2 c₁ c₂ ∈ polySubspace singEx2Poly 4 := by
  have hlc : IsUnit singEx2Poly.leadingCoeff := by
    rw [monic_singEx2Poly.leadingCoeff]; exact isUnit_one
  rw [mem_polySubspace_iff natDegree_singEx2Poly hlc 4, singEx2P2_def,
    evenPart_algebraMap_add_mul_y, oddPart_algebraMap_add_mul_y,
    show xBound 4 = 7 by decide, show yBound 4 = 5 by decide]
  refine ⟨mem_degreeLT_of_natDegree_lt_real ?_, mem_degreeLT_of_natDegree_lt_real ?_⟩
  · have h1 := natDegree_mul_le (p := singEx2Poly) (q := singEx2Aux c₂)
    have h2 := natDegree_singEx2Aux_le c₂
    rw [natDegree_singEx2Poly] at h1; omega
  · have h1 := natDegree_C_mul_le c₁ singEx2Poly
    rw [natDegree_singEx2Poly] at h1; omega

/-- Degree-filtration membership `singEx2P2 c₁ c₂ ∈ Π₆(γ)` (`eq:decoeffs`). -/
theorem singEx2P2_mem_polySubspace_six (c₁ c₂ : ℝ) :
    singEx2P2 c₁ c₂ ∈ polySubspace singEx2Poly 6 :=
  polySubspace_mono singEx2Poly (by decide) (singEx2P2_mem_polySubspace_four c₁ c₂)

/-- Sharp degree-filtration membership `singEx2P1 c₂ ∈ Π₄(γ)` (`eq:decoeffs`). -/
theorem singEx2P1_mem_polySubspace_four (c₂ : ℝ) :
    singEx2P1 c₂ ∈ polySubspace singEx2Poly 4 := by
  have hlc : IsUnit singEx2Poly.leadingCoeff := by
    rw [monic_singEx2Poly.leadingCoeff]; exact isUnit_one
  rw [mem_polySubspace_iff natDegree_singEx2Poly hlc 4, singEx2P1_def, ← map_neg,
    evenPart_algebraMap, oddPart_algebraMap,
    show xBound 4 = 7 by decide, show yBound 4 = 5 by decide]
  refine ⟨mem_degreeLT_of_natDegree_lt_real ?_, zero_mem _⟩
  rw [natDegree_neg]
  refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · have h1 := natDegree_mul_le (p := (singEx2Aux c₂).derivative) (q := singEx2Poly)
    have h2 : (singEx2Aux c₂).derivative.natDegree ≤ 2 :=
      (natDegree_derivative_le _).trans (by have := natDegree_singEx2Aux_le c₂; omega)
    rw [natDegree_singEx2Poly] at h1; omega
  · have h1 := natDegree_mul_le (p := C (1 / 2 : ℝ) * singEx2Aux c₂) (q := singEx2Poly.derivative)
    have h2 : (C (1 / 2 : ℝ) * singEx2Aux c₂).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (natDegree_singEx2Aux_le c₂)
    have h3 : singEx2Poly.derivative.natDegree ≤ 2 :=
      (natDegree_derivative_le _).trans (by rw [natDegree_singEx2Poly])
    omega

/-- Degree-filtration membership `singEx2P1 c₂ ∈ Π₅(γ)` (`eq:decoeffs`). -/
theorem singEx2P1_mem_polySubspace_five (c₂ : ℝ) :
    singEx2P1 c₂ ∈ polySubspace singEx2Poly 5 :=
  polySubspace_mono singEx2Poly (by decide) (singEx2P1_mem_polySubspace_four c₂)

private lemma singEx2P0_normal_form (c₁ c₂ : ℝ) :
    singEx2P0 c₁ c₂ =
      algebraMap ℝ[X] (CoordinateRing singEx2Poly)
        (singEx2Aux c₂ ^ 3 + C (3 * c₁ ^ 2) * singEx2Aux c₂ * singEx2Poly) +
      algebraMap ℝ[X] (CoordinateRing singEx2Poly)
        (C (3 * c₁) * singEx2Aux c₂ ^ 2 + C (c₁ ^ 3) * singEx2Poly) * y singEx2Poly := by
  set A := algebraMap ℝ[X] (CoordinateRing singEx2Poly) (singEx2Aux c₂)
  set φ := algebraMap ℝ[X] (CoordinateRing singEx2Poly) singEx2Poly
  set c := algebraMap ℝ[X] (CoordinateRing singEx2Poly) (C c₁)
  have hy2 : y singEx2Poly ^ 2 = φ := y_sq singEx2Poly
  have hy3 : y singEx2Poly ^ 3 = φ * y singEx2Poly := by rw [pow_succ', hy2, mul_comm]
  have hC3 : C (3 : ℝ) = (3 : ℝ[X]) := C_ofNat 3
  have hC32 : C (3 * c₁ ^ 2) = (3 : ℝ[X]) * C c₁ ^ 2 := by rw [C_mul, C_pow, hC3]
  have hC31 : C (3 * c₁) = (3 : ℝ[X]) * C c₁ := by rw [C_mul, hC3]
  have hC13 : C (c₁ ^ 3) = C c₁ ^ 3 := by rw [C_pow]
  rw [singEx2P0_def, hC32, hC31, hC13]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  calc (A + c * y singEx2Poly) ^ 3
      = A ^ 3 + 3 * A ^ 2 * c * y singEx2Poly +
          3 * A * c ^ 2 * y singEx2Poly ^ 2 + c ^ 3 * y singEx2Poly ^ 3 := by ring
    _ = A ^ 3 + 3 * A ^ 2 * c * y singEx2Poly +
          3 * A * c ^ 2 * φ + c ^ 3 * (φ * y singEx2Poly) := by rw [hy2, hy3]
    _ = (A ^ 3 + 3 * c ^ 2 * A * φ) + (3 * c * A ^ 2 + c ^ 3 * φ) * y singEx2Poly := by ring

/-- Sharp degree-filtration membership `singEx2P0 c₁ c₂ ∈ Π₆(γ)` (`eq:decoeffs`). -/
theorem singEx2P0_mem_polySubspace_six (c₁ c₂ : ℝ) :
    singEx2P0 c₁ c₂ ∈ polySubspace singEx2Poly 6 := by
  have hlc : IsUnit singEx2Poly.leadingCoeff := by
    rw [monic_singEx2Poly.leadingCoeff]; exact isUnit_one
  rw [mem_polySubspace_iff natDegree_singEx2Poly hlc 6, singEx2P0_normal_form,
    evenPart_algebraMap_add_mul_y, oddPart_algebraMap_add_mul_y,
    show xBound 6 = 10 by decide, show yBound 6 = 8 by decide]
  have hA := natDegree_singEx2Aux_le c₂
  refine ⟨mem_degreeLT_of_natDegree_lt_real ?_, mem_degreeLT_of_natDegree_lt_real ?_⟩
  · refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have h1 := natDegree_pow_le (p := singEx2Aux c₂) (n := 3)
      omega
    · have h1 := natDegree_mul_le (p := C (3 * c₁ ^ 2) * singEx2Aux c₂) (q := singEx2Poly)
      have h2 := natDegree_C_mul_le (3 * c₁ ^ 2) (singEx2Aux c₂)
      rw [natDegree_singEx2Poly] at h1; omega
  · refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have h1 := natDegree_C_mul_le (3 * c₁) (singEx2Aux c₂ ^ 2)
      have h2 := natDegree_pow_le (p := singEx2Aux c₂) (n := 2)
      omega
    · have h1 := natDegree_C_mul_le (c₁ ^ 3) singEx2Poly
      rw [natDegree_singEx2Poly] at h1; omega

/-- Degree-filtration membership `singEx2P0 c₁ c₂ ∈ Π₉(γ)` (`eq:decoeffs`). -/
theorem singEx2P0_mem_polySubspace_nine (c₁ c₂ : ℝ) :
    singEx2P0 c₁ c₂ ∈ polySubspace singEx2Poly 9 :=
  polySubspace_mono singEx2Poly (by decide) (singEx2P0_mem_polySubspace_six c₁ c₂)

/-- Exact second-order ODE satisfaction on `(-1, 1)` for Example 2 (`eq:de2sol`, `eq:decoeffs`):
`u(x) = sin(c₁ x + c₂ x √φ(x))` satisfies
`(y φ a₂) u''(x) + (y φ a₁) u'(x) + (y φ a₀) u(x) = 0`. -/
theorem singEx2_ode_satisfied (c₁ c₂ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    let y₀ : ℝ := Real.sqrt (singEx2Poly.eval x)
    let hpt : (x, y₀) ∈ locus singEx2Poly :=
      singForward_mem_locus (posDomain_subset_nonnegDomain _ (singEx2Poly_eval_pos_of_mem_Ioo hx))
    let u : ℝ → ℝ := fun t ↦ Real.sin (c₁ * t + c₂ * t * Real.sqrt (singEx2Poly.eval t))
    evalPoint singEx2Poly (x, y₀) hpt (singEx2P2 c₁ c₂) * deriv (deriv u) x +
      evalPoint singEx2Poly (x, y₀) hpt (singEx2P1 c₂) * deriv u x +
      evalPoint singEx2Poly (x, y₀) hpt (singEx2P0 c₁ c₂) * u x = 0 := by
  intro y₀ hpt u
  let yFun : ℝ → ℝ := fun t ↦ Real.sqrt (singEx2Poly.eval t)
  let θ : ℝ → ℝ := fun t ↦ c₁ * t + c₂ * t * yFun t
  let θ' : ℝ → ℝ := fun t ↦ ((singEx2Aux c₂).eval t + c₁ * yFun t) / yFun t
  let θ'' : ℝ → ℝ := fun t ↦
    ((singEx2Aux c₂).derivative.eval t * singEx2Poly.eval t -
      (1 / 2 : ℝ) * (singEx2Aux c₂).eval t * singEx2Poly.derivative.eval t) /
      (yFun t * singEx2Poly.eval t)
  have hθ_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt θ (θ' t) t := by
    intro t ht
    have hφ_pos : 0 < singEx2Poly.eval t := singEx2Poly_eval_pos_of_mem_Ioo ht
    have hy_pos : 0 < yFun t := Real.sqrt_pos.mpr hφ_pos
    have hy_sq : yFun t ^ 2 = singEx2Poly.eval t := Real.sq_sqrt hφ_pos.le
    have hy_deriv : HasDerivAt yFun ((1 / (2 * yFun t)) * singEx2Poly.derivative.eval t) t :=
      (Real.hasDerivAt_sqrt hφ_pos.ne').comp t (singEx2Poly.hasDerivAt t)
    have hθ_raw : HasDerivAt θ (c₁ * 1 + (c₂ * 1 * yFun t +
        (c₂ * t) * ((1 / (2 * yFun t)) * singEx2Poly.derivative.eval t))) t :=
      ((hasDerivAt_id t).const_mul c₁).add
        ((((hasDerivAt_id t).const_mul c₂).mul hy_deriv))
    refine hθ_raw.congr_deriv ?_
    have hA_ev : (singEx2Aux c₂).eval t =
        c₂ * ((1 / 2 : ℝ) * t * singEx2Poly.derivative.eval t + singEx2Poly.eval t) := by
      simp [singEx2Aux_def]
    dsimp only [θ']
    rw [hA_ev]
    field_simp [hy_pos.ne']
    rw [hy_sq]
    ring
  have hu_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt u (Real.cos (θ t) * θ' t) t := fun t ht ↦
    (Real.hasDerivAt_sin (θ t)).comp t (hθ_deriv t ht)
  have heq_on : Set.EqOn (deriv u) (fun t ↦ Real.cos (θ t) * θ' t) (Set.Ioo (-1 : ℝ) 1) :=
    fun t ht ↦ (hu_deriv t ht).deriv
  have hev_nhd : deriv u =ᶠ[nhds x] fun t ↦ Real.cos (θ t) * θ' t :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) heq_on
  have hφ_pos : 0 < singEx2Poly.eval x := singEx2Poly_eval_pos_of_mem_Ioo hx
  have hy_pos : 0 < y₀ := Real.sqrt_pos.mpr hφ_pos
  have hy_sq : y₀ ^ 2 = singEx2Poly.eval x := Real.sq_sqrt hφ_pos.le
  have hy_deriv : HasDerivAt yFun (singEx2Poly.derivative.eval x / (2 * y₀)) x := by
    have h := (Real.hasDerivAt_sqrt hφ_pos.ne').comp x (singEx2Poly.hasDerivAt x)
    refine h.congr_deriv ?_
    change (1 / (2 * y₀)) * singEx2Poly.derivative.eval x = _
    ring
  have hnum_deriv : HasDerivAt (fun t ↦ (singEx2Aux c₂).eval t + c₁ * yFun t)
      ((singEx2Aux c₂).derivative.eval x + c₁ * (singEx2Poly.derivative.eval x / (2 * y₀))) x :=
    ((singEx2Aux c₂).hasDerivAt x).add (hy_deriv.const_mul c₁)
  have hθ'_deriv : HasDerivAt θ' (θ'' x) x := by
    have hdiv := hnum_deriv.div hy_deriv hy_pos.ne'
    refine hdiv.congr_deriv ?_
    dsimp only [θ'', yFun, y₀]
    have hsq : Real.sqrt (singEx2Poly.eval x) ^ 2 = singEx2Poly.eval x := Real.sq_sqrt hφ_pos.le
    field_simp [hy_pos.ne', hφ_pos.ne']
    ring_nf
    simp only [hsq]
    ring
  have hu2_has : HasDerivAt (fun t ↦ Real.cos (θ t) * θ' t)
      ((-Real.sin (θ x) * θ' x) * θ' x + Real.cos (θ x) * θ'' x) x :=
    ((Real.hasDerivAt_cos (θ x)).comp x (hθ_deriv x hx)).mul hθ'_deriv
  have hu2_deriv : deriv (deriv u) x =
      -(θ' x) ^ 2 * u x + Real.cos (θ x) * θ'' x := by
    rw [hev_nhd.deriv_eq, hu2_has.deriv]
    dsimp only [u, θ]
    ring
  have hu1_deriv : deriv u x = Real.cos (θ x) * θ' x := (hu_deriv x hx).deriv
  have hp2 : evalPoint singEx2Poly (x, y₀) hpt (singEx2P2 c₁ c₂) =
      y₀ * singEx2Poly.eval x * θ' x := by
    simp only [singEx2P2_def, map_add, map_mul, evalPoint_algebraMap, evalPoint_y, eval_C]
    dsimp only [θ', yFun, y₀]
    field_simp [hy_pos.ne']
  have hp1 : evalPoint singEx2Poly (x, y₀) hpt (singEx2P1 c₂) =
      -(y₀ * singEx2Poly.eval x * θ'' x) := by
    rw [singEx2P1_def, map_neg, evalPoint_algebraMap]
    simp only [eval_sub, eval_mul, eval_C]
    dsimp only [θ'', yFun, y₀]
    field_simp [hy_pos.ne', hφ_pos.ne']
  have hp0 : evalPoint singEx2Poly (x, y₀) hpt (singEx2P0 c₁ c₂) =
      y₀ * singEx2Poly.eval x * (θ' x) ^ 3 := by
    simp only [singEx2P0_def, map_pow, map_add, map_mul, evalPoint_algebraMap, evalPoint_y, eval_C]
    dsimp only [θ', yFun, y₀]
    have hsq : Real.sqrt (singEx2Poly.eval x) ^ 2 = singEx2Poly.eval x := Real.sq_sqrt hφ_pos.le
    field_simp [hy_pos.ne']
    rw [hsq, mul_comm]
  rw [hu2_deriv, hu1_deriv, hp2, hp1, hp0]
  ring

/-- Concrete witness for Example 2 (`fig:singdesol`) with `c₁ = 10, c₂ = 5`: exact ODE
satisfaction on `(-1, 1)`, filtration memberships in `Π₆, Π₅, Π₉`, and nontriviality of the
leading coefficient `singEx2P2 10 5` at `(0, √2)`. -/
theorem singEx2_concrete_witness :
    let c₁ : ℝ := 10
    let c₂ : ℝ := 5
    singEx2P2 c₁ c₂ ∈ polySubspace singEx2Poly 6 ∧
      singEx2P1 c₂ ∈ polySubspace singEx2Poly 5 ∧
      singEx2P0 c₁ c₂ ∈ polySubspace singEx2Poly 9 ∧
      (∀ x (hx : x ∈ Set.Ioo (-1 : ℝ) 1),
        let y₀ : ℝ := Real.sqrt (singEx2Poly.eval x)
        let hpt : (x, y₀) ∈ locus singEx2Poly :=
          singForward_mem_locus (posDomain_subset_nonnegDomain _
            (singEx2Poly_eval_pos_of_mem_Ioo hx))
        let u : ℝ → ℝ := fun t ↦ Real.sin (c₁ * t + c₂ * t * Real.sqrt (singEx2Poly.eval t))
        evalPoint singEx2Poly (x, y₀) hpt (singEx2P2 c₁ c₂) * deriv (deriv u) x +
          evalPoint singEx2Poly (x, y₀) hpt (singEx2P1 c₂) * deriv u x +
          evalPoint singEx2Poly (x, y₀) hpt (singEx2P0 c₁ c₂) * u x = 0) ∧
      ∃ hpt0 : ((0 : ℝ), Real.sqrt (singEx2Poly.eval 0)) ∈ locus singEx2Poly,
        evalPoint singEx2Poly ((0 : ℝ), Real.sqrt (singEx2Poly.eval 0)) hpt0 (singEx2P2 c₁ c₂) ≠
          0 := by
  intro c₁ c₂
  refine ⟨singEx2P2_mem_polySubspace_six c₁ c₂, singEx2P1_mem_polySubspace_five c₂,
    singEx2P0_mem_polySubspace_nine c₁ c₂, fun x hx ↦ singEx2_ode_satisfied c₁ c₂ hx, ?_⟩
  have hx0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpt0 : ((0 : ℝ), Real.sqrt (singEx2Poly.eval 0)) ∈ locus singEx2Poly :=
    singForward_mem_locus (posDomain_subset_nonnegDomain _ (singEx2Poly_eval_pos_of_mem_Ioo hx0))
  refine ⟨hpt0, ?_⟩
  simp only [singEx2P2_def, map_add, map_mul, evalPoint_algebraMap, evalPoint_y, eval_C,
    singEx2Aux_def, eval_X, eval_singEx2Poly, c₁, c₂]
  have hval :
      ((1 - 0 ^ 2) * (2 - 0) * (5 * (1 / 2 * 0 * singEx2Poly.derivative.eval 0 +
          (1 - 0 ^ 2) * (2 - 0))) +
        10 * ((1 - 0 ^ 2) * (2 - 0)) * Real.sqrt ((1 - 0 ^ 2) * (2 - 0)) : ℝ) =
      20 + 20 * Real.sqrt 2 := by
    norm_num
  rw [hval]
  positivity

end DifferentialEquations

end Papers.arxiv_2011_10884
