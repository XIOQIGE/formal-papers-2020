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

public import Papers.arxiv_2011_10884.CurveMeasure

import Mathlib.Topology.Algebra.Polynomial

/-!
# Gaussian Quadrature, Lagrange Interpolation, and Discretized Curve Orthogonality

Formalizes Sections 3.1–3.3 (Theorem 3.1, Theorem 3.2, Eq. (3.8), Proposition 3.4, Eqs.
(3.9)–(3.11))
of Fasondini, Olver, and Xu, *Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`, lines 1133–1345). The alternative inner
product `[·, ·]_{γ, w}` and interpolation via Gaussian quadrature (Eq. (3.12), Proposition 3.5,
Theorem 3.6) appear in `BracketQuadrature`.

## Main declarations

- **Quadrature node count and curve Gaussian quadrature** (`thm:Gaussian`, `rem:gaussCF`):
  `quadNodeCount`, `quadNodeCount_def`, `quadNodeCount_even`, `quadNodeCount_odd`,
  `quadNodeCount_zero`, `quadNodeCount_one`, `curveQuad`, `curveQuad_def`, `curveQuad_zero`,
  `curveQuad_add`, `curveQuad_neg`, `curveQuad_sub`, `curveQuad_smul`, `curveQuad_curveEval`,
  `integral_curveEval_eq_curveQuad`, `two_mul_quadNodeCount_odd`, `two_mul_quadNodeCount_even`,
  `finrank_polySubspace_two_mul_sub_one`.
- **Curve Lagrange interpolation** (`thm:laginterp`):
  `curveInterpPoly`, `curveInterpPoly_def`, `evenPart_curveInterpPoly`, `oddPart_curveInterpPoly`,
  `curveEval_curveInterpPoly`, `eval_orthoZero_pos_of_Icc_subset`,
  `eval_orthoZero_pos_of_Ici_subset`, `curveEval_curveInterpPoly_pos`,
  `curveEval_curveInterpPoly_neg`, `curveInterpPoly_mem_polySubspace_odd`,
  `curveInterpPoly_mem_polySubspace_even_sup`, `eq_curveInterpPoly_of_degree_lt`,
  `interpolates_polySubspace_odd_iff`, `interpolates_polySubspace_even_sup_iff`,
  `laginterp_nonuniqueness_counterexample`, `laginterp_n0_nonuniqueness_counterexample`,
  `orthoZero_outside_posDomain_counterexample`.
- **Discretized curve inner product and obstruction** (`eq:Gip`, `eq:oddsetg`, `eq:evensetg`,
  `eq:b1interpexp`):
  `curveDiscreteInner`, `curveDiscreteInner_def`, `curveDiscreteInner_comm`,
  `curveDiscreteInner_even_odd_eq_zero`, `curveDiscreteInner_even_eq`,
  `curveDiscreteInner_odd_eq`, `curveDiscreteInner_obstruction_even_ge`,
  `curveDiscreteInner_obstruction_odd_top`, `curveDiscreteInner_n1_counterexample`,
  `exists_unique_curveInterpPoly_expansion`.

## Source correspondence

- `paper_OPs_cubic.tex` §3.1 (Theorem 3.1, Eq. (3.2), Eq. (3.3), Remark 3.1):
  `quadNodeCount`, `curveQuad`, `integral_curveEval_eq_curveQuad`,
  `two_mul_quadNodeCount_odd`, `two_mul_quadNodeCount_even`,
  `finrank_polySubspace_two_mul_sub_one`.
- `paper_OPs_cubic.tex` §3.2 (Theorem 3.2, Eq. (3.7)):
  `curveInterpPoly`, `curveEval_curveInterpPoly_pos`, `curveEval_curveInterpPoly_neg`,
  `curveInterpPoly_mem_polySubspace_odd`, `curveInterpPoly_mem_polySubspace_even_sup`,
  `eq_curveInterpPoly_of_degree_lt`, `interpolates_polySubspace_odd_iff`,
  `interpolates_polySubspace_even_sup_iff`.
- `paper_OPs_cubic.tex` §3.3 (Eq. (3.8), Proposition 3.4, Eqs. (3.9)–(3.11)):
  `curveDiscreteInner`, `curveDiscreteInner_even_odd_eq_zero`, `curveDiscreteInner_even_eq`,
  `curveDiscreteInner_odd_eq`, `curveDiscreteInner_obstruction_even_ge`,
  `curveDiscreteInner_obstruction_odd_top`, `exists_unique_curveInterpPoly_expansion`.

## Formalization notes

- **Non-uniqueness and `n = 0` (`m = 0`) failure in Theorem 3.2 (`lines 1240–1252`)**: The
  source claims `curveInterpPoly` is the unique interpolant for all `n \in \mathbb{N}_0` in
  `\Pi_{2m+1}(\gamma)` (and in `\Pi_{2m}(\gamma) \cup \{Y_{2m+1,3}\}`). This fails for every
  `n \ge 1` because `p_{N_n}(w)` lies in the space and vanishes at all `2 N_n` nodes, leaving a
  1-dimensional affine line of interpolants (`interpolates_polySubspace_odd_iff`,
  `interpolates_polySubspace_even_sup_iff`, `laginterp_nonuniqueness_counterexample`). Moreover,
  at `n = 0` (`m = 0`, `N_0 = 0` nodes), `3m - 1 = -1` so `Y_{1,3}` does not exist (`dim V_1 = 2`)
  and uniqueness fails in `\Pi_0(\gamma)` since `0 \ne 1` both interpolate vacuously on `Fin 0`
  (`laginterp_n0_nonuniqueness_counterexample`); accordingly
  `curveInterpPoly_mem_polySubspace_even_sup` and `interpolates_polySubspace_even_sup_iff`
  guard `hm : 1 \le m`.
- **Interior zero claim in Theorem 3.2 (`line 1268`)**: The source asserts that every zero of
  `p_N(w)` lies in the interior of `\Omega_\gamma`. This holds when the weight is supported on a
  single interval inside `\Omega_\gamma`, but fails in Case (II) when the support meets both
  disjoint components of `\Omega_\gamma` (`orthoZero_outside_posDomain_counterexample`).
- **Missing `m ≥ 1` (`N ≥ 2`) guard in the obstruction proposition (`lines 1310–1321`)**: At
  `n = 1` (`m = 0`, `N = 1`), `{p_0(w), y q_0(φ w)}` consists of `2 = 2N > 2N - 1 = 1` functions
  that are orthogonal with strictly positive norms under `⟨·, ·⟩_{1, γ}`
  (`curveDiscreteInner_n1_counterexample`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Polynomial

namespace Papers.arxiv_2011_10884

private lemma evenPart_smul_real (φ : ℝ[X]) (c : ℝ) (f : CoordinateRing φ) :
    evenPart φ (c • f) = C c * evenPart φ f := by
  rw [← LinearMap.restrictScalars_apply ℝ, map_smul, LinearMap.restrictScalars_apply,
    Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma oddPart_smul_real (φ : ℝ[X]) (c : ℝ) (f : CoordinateRing φ) :
    oddPart φ (c • f) = C c * oddPart φ f := by
  rw [← LinearMap.restrictScalars_apply ℝ, map_smul, LinearMap.restrictScalars_apply,
    Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma curveOddPart_curveEval_algebraMap (φ : ℝ[X]) (r : ℝ[X]) (x : ℝ) :
    curveOddPart φ (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) r)) x = 0 := by
  rw [curveOddPart_apply, curveEval_algebraMap, curveEval_algebraMap, sub_self, zero_div]

private lemma algebraMap_C_mul (φ : ℝ[X]) (c : ℝ) (r : ℝ[X]) :
    algebraMap ℝ[X] (CoordinateRing φ) (C c * r) =
      c • algebraMap ℝ[X] (CoordinateRing φ) r := by
  rw [map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℝ ℝ[X] (CoordinateRing φ), ← Algebra.smul_def]

/-! ### Section 1: Quadrature Node Count and Curve Gaussian Quadrature (`thm:Gaussian`) -/

section GaussianQuadrature

/-- Number of base univariate Gaussian quadrature nodes `N_n`: `N_{2m} = 3m`, `N_{2m+1} = 3m+1`. -/
def quadNodeCount (n : ℕ) : ℕ :=
  if Even n then 3 * (n / 2) else 3 * (n / 2) + 1

/-- Definitional unfolding of `quadNodeCount`. -/
theorem quadNodeCount_def (n : ℕ) :
    quadNodeCount n = if Even n then 3 * (n / 2) else 3 * (n / 2) + 1 := rfl

/-- Evaluation of `quadNodeCount` on even integers: `N_{2m} = 3m`. -/
@[simp, grind =] theorem quadNodeCount_even (m : ℕ) : quadNodeCount (2 * m) = 3 * m := by
  simp [quadNodeCount_def]

/-- Evaluation of `quadNodeCount` on odd integers: `N_{2m+1} = 3m + 1`. -/
@[simp, grind =] theorem quadNodeCount_odd (m : ℕ) : quadNodeCount (2 * m + 1) = 3 * m + 1 := by
  simp [quadNodeCount_def, Nat.not_even_two_mul_add_one m, show (2 * m + 1) / 2 = m by omega]

/-- `quadNodeCount 0 = 0`. -/
@[simp] theorem quadNodeCount_zero : quadNodeCount 0 = 0 := by simp [quadNodeCount_def]

/-- `quadNodeCount 1 = 1`. -/
@[simp] theorem quadNodeCount_one : quadNodeCount 1 = 1 := by simpa using quadNodeCount_odd 0

/-- Curve Gaussian quadrature rule `I_N(f) = ∑ k, λ_k (f(x_k, √φ(x_k)) + f(x_k, -√φ(x_k)))`
(`eq:quad1`). -/
def curveQuad (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ k : Fin N, gaussQuadWeight μ p N k *
    (f (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) +
      f (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))))

/-- Definitional unfolding of `curveQuad`. -/
theorem curveQuad_def (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ) (f : ℝ × ℝ → ℝ) :
    curveQuad φ μ p N f = ∑ k : Fin N, gaussQuadWeight μ p N k *
      (f (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) +
        f (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k)))) := rfl

/-- Zero annihilation of `curveQuad`. -/
@[simp] theorem curveQuad_zero (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ) :
    curveQuad φ μ p N 0 = 0 := by simp [curveQuad_def]

/-- Additivity of `curveQuad`. -/
theorem curveQuad_add (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ) (f g : ℝ × ℝ → ℝ) :
    curveQuad φ μ p N (f + g) = curveQuad φ μ p N f + curveQuad φ μ p N g := by
  simp only [curveQuad_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation under `curveQuad`. -/
theorem curveQuad_neg (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ) (f : ℝ × ℝ → ℝ) :
    curveQuad φ μ p N (-f) = -curveQuad φ μ p N f := by
  simp only [curveQuad_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction under `curveQuad`. -/
theorem curveQuad_sub (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ) (f g : ℝ × ℝ → ℝ) :
    curveQuad φ μ p N (f - g) = curveQuad φ μ p N f - curveQuad φ μ p N g := by
  rw [sub_eq_add_neg, curveQuad_add, curveQuad_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `curveQuad`. -/
theorem curveQuad_smul (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ) (c : ℝ)
    (f : ℝ × ℝ → ℝ) : curveQuad φ μ p N (c • f) = c * curveQuad φ μ p N f := by
  simp only [curveQuad_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On algebraic evaluations `curveEval φ f`, the odd part cancels and `curveQuad` equals
`2 * ∑ k, λ_k * (evenPart φ f).eval (x_k)`. -/
theorem curveQuad_curveEval (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ)
    (f : CoordinateRing φ) :
    curveQuad φ μ p N (curveEval φ f) =
      2 * ∑ k : Fin N, gaussQuadWeight μ p N k * (evenPart φ f).eval (orthoZero p N k) := by
  simp only [curveQuad_def, curveEval_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Theorem `thm:Gaussian` (`eq:quad2`)**: For any cubic polynomial `φ`, orthogonal polynomial
system `IsOrthogonalPolyMeasure μ p h`, `1 ≤ n`, and `f ∈ polySubspace φ (2 * n - 1)`, the
curve integral equals the `N_n`-point curve Gaussian quadrature rule `curveQuad`. -/
theorem integral_curveEval_eq_curveQuad {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {n : ℕ} (hn : 1 ≤ n) {f : CoordinateRing φ}
    (hf : f ∈ polySubspace φ (2 * n - 1)) :
    ∫ z, curveEval φ f z ∂(curveMeasure φ μ) =
      curveQuad φ μ p (quadNodeCount n) (curveEval φ f) := by
  have hlc : IsUnit φ.leadingCoeff :=
    (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  have hev_lt : evenPart φ f ∈ degreeLT ℝ (xBound (2 * n - 1)) :=
    ((mem_polySubspace_iff hdeg hlc (2 * n - 1) f).mp hf).1
  have hdeg_lt : (evenPart φ f).degree < (2 * quadNodeCount n : ℕ) := by
    have hx_le : xBound (2 * n - 1) ≤ 2 * quadNodeCount n := by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, xBound_odd]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;>
        [rw [quadNodeCount_even]; rw [quadNodeCount_odd]] <;> omega
    exact (mem_degreeLT.mp hev_lt).trans_le (Nat.cast_le.mpr hx_le)
  have hint : Integrable (curveEval φ f) (curveMeasure φ μ) := by
    simpa only [curveEval_algebraMap, eval_one, mul_one] using
      integrable_curveEval_mul hO.hasFiniteMoments hsupp f (algebraMap ℝ[X] (CoordinateRing φ) 1)
  have hbr := integrable_curveMeasure_iff.mp hint
  rw [integral_curveMeasure hint, ← integral_add hbr.1 hbr.2]
  have hadd_eq : (fun x ↦ curveEval φ f (x, Real.sqrt (φ.eval x)) +
      curveEval φ f (x, -Real.sqrt (φ.eval x))) = fun x ↦ 2 * (evenPart φ f).eval x := by
    ext x; simp only [curveEval_apply]; ring
  rw [hadd_eq, integral_const_mul,
    integral_eval_eq_sum_gaussQuadWeight hO (quadNodeCount n) hdeg_lt, curveQuad_curveEval]

/-- **Remark `rem:gaussCF`** (odd node count): `2 * quadNodeCount (2 * m + 1) = 6 * m + 2`. -/
theorem two_mul_quadNodeCount_odd (m : ℕ) :
    2 * quadNodeCount (2 * m + 1) = 6 * m + 2 ∧
      2 * quadNodeCount (2 * m + 1) = 3 * (2 * m + 1) - 1 := by rw [quadNodeCount_odd]; omega

/-- **Remark `rem:gaussCF`** (even node count): `2 * quadNodeCount (2 * m) = 6 * m`. -/
theorem two_mul_quadNodeCount_even (m : ℕ) :
    2 * quadNodeCount (2 * m) = 6 * m ∧ 2 * quadNodeCount (2 * m) = 3 * (2 * m) := by
  rw [quadNodeCount_even]; omega

/-- **Remark `rem:gaussCF`** (exactness space dimension):
`Module.finrank ℝ (polySubspace φ (2 * n - 1)) = 6 * n - 3` for `1 ≤ n`. -/
theorem finrank_polySubspace_two_mul_sub_one {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {n : ℕ} (hn : 1 ≤ n) : Module.finrank ℝ (polySubspace φ (2 * n - 1)) = 6 * n - 3 := by
  rw [finrank_polySubspace hdeg (by omega : 1 ≤ 2 * n - 1)]; omega

end GaussianQuadrature

/-! ### Section 2: Curve Lagrange Interpolation (`thm:laginterp`) -/

section CurveLagrangeInterpolation

/-- Curve Lagrange interpolation polynomial (`eq:interp`):
`L_N(f_e; x) + L_N(f_o; x) * y` in `CoordinateRing φ`. -/
def curveInterpPoly (φ : ℝ[X]) (p : ℕ → ℝ[X]) (N : ℕ) (f : ℝ × ℝ → ℝ) : CoordinateRing φ :=
  algebraMap ℝ[X] (CoordinateRing φ)
      (Lagrange.interpolate Finset.univ (orthoZero p N)
        (fun k ↦ curveEvenPart φ f (orthoZero p N k))) +
    algebraMap ℝ[X] (CoordinateRing φ)
      (Lagrange.interpolate Finset.univ (orthoZero p N)
        (fun k ↦ curveOddPart φ f (orthoZero p N k))) * y φ

/-- Definitional unfolding of `curveInterpPoly`. -/
theorem curveInterpPoly_def (φ : ℝ[X]) (p : ℕ → ℝ[X]) (N : ℕ) (f : ℝ × ℝ → ℝ) :
    curveInterpPoly φ p N f =
      algebraMap ℝ[X] (CoordinateRing φ)
        (Lagrange.interpolate Finset.univ (orthoZero p N)
          (fun k ↦ curveEvenPart φ f (orthoZero p N k))) +
      algebraMap ℝ[X] (CoordinateRing φ)
        (Lagrange.interpolate Finset.univ (orthoZero p N)
          (fun k ↦ curveOddPart φ f (orthoZero p N k))) * y φ := rfl

/-- The even part of `curveInterpPoly φ p N f` is `Lagrange.interpolate` of `curveEvenPart φ f`. -/
@[simp, grind =]
theorem evenPart_curveInterpPoly (φ : ℝ[X]) (p : ℕ → ℝ[X]) (N : ℕ) (f : ℝ × ℝ → ℝ) :
    evenPart φ (curveInterpPoly φ p N f) =
      Lagrange.interpolate Finset.univ (orthoZero p N)
        (fun k ↦ curveEvenPart φ f (orthoZero p N k)) :=
  evenPart_algebraMap_add_mul_y φ _ _

/-- The odd part of `curveInterpPoly φ p N f` is `Lagrange.interpolate` of `curveOddPart φ f`. -/
@[simp, grind =]
theorem oddPart_curveInterpPoly (φ : ℝ[X]) (p : ℕ → ℝ[X]) (N : ℕ) (f : ℝ × ℝ → ℝ) :
    oddPart φ (curveInterpPoly φ p N f) =
      Lagrange.interpolate Finset.univ (orthoZero p N)
        (fun k ↦ curveOddPart φ f (orthoZero p N k)) :=
  oddPart_algebraMap_add_mul_y φ _ _

/-- Pointwise evaluation of `curveInterpPoly φ p N f`. -/
theorem curveEval_curveInterpPoly (φ : ℝ[X]) (p : ℕ → ℝ[X]) (N : ℕ) (f : ℝ × ℝ → ℝ)
    (pt : ℝ × ℝ) :
    curveEval φ (curveInterpPoly φ p N f) pt =
      (Lagrange.interpolate Finset.univ (orthoZero p N)
        (fun k ↦ curveEvenPart φ f (orthoZero p N k))).eval pt.1 +
      (Lagrange.interpolate Finset.univ (orthoZero p N)
        (fun k ↦ curveOddPart φ f (orthoZero p N k))).eval pt.1 * pt.2 := by
  rw [curveEval_apply, evenPart_curveInterpPoly, oddPart_curveInterpPoly]

/-- Support localization on `[a, b]` with `(a, b) ⊆ posDomain φ` guarantees `φ(x_{k,N}) > 0`. -/
theorem eval_orthoZero_pos_of_Icc_subset {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0)
    (hsub : Set.Ioo a b ⊆ posDomain φ) (N : ℕ) (k : Fin N) :
    0 < φ.eval (orthoZero p N k) :=
  mem_posDomain_iff.mp (hsub (orthoZero_mem_Ioo hO hsupp N k))

/-- Support localization on `[a, ∞)` with `(a, ∞) ⊆ posDomain φ` guarantees `φ(x_{k,N}) > 0`. -/
theorem eval_orthoZero_pos_of_Ici_subset {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {a : ℝ} (hsupp : μ (Set.Ici a)ᶜ = 0)
    (hsub : Set.Ioi a ⊆ posDomain φ) (N : ℕ) (k : Fin N) :
    0 < φ.eval (orthoZero p N k) :=
  mem_posDomain_iff.mp (hsub (orthoZero_mem_Ioi hO hsupp N k))

/-- **Theorem `thm:laginterp` (upper branch)**: `curveInterpPoly φ p N f` interpolates `f` at
every upper-branch node `(orthoZero p N k, √(φ(orthoZero p N k)))`. -/
theorem curveEval_curveInterpPoly_pos {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (f : ℝ × ℝ → ℝ) (k : Fin N) :
    curveEval φ (curveInterpPoly φ p N f)
        (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) =
      f (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) := by
  have hinj : Set.InjOn (orthoZero p N) (Finset.univ : Finset (Fin N)) :=
    (injective_orthoZero hO N).injOn
  rw [curveEval_curveInterpPoly, Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k),
    Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k), mul_comm]
  exact curveEvenPart_add_sqrt_mul_curveOddPart φ f (orthoZero p N k)

/-- **Theorem `thm:laginterp` (lower branch)**: `curveInterpPoly φ p N f` interpolates `f` at
every lower-branch node `(orthoZero p N k, -√(φ(orthoZero p N k)))`. -/
theorem curveEval_curveInterpPoly_neg {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (f : ℝ × ℝ → ℝ) (k : Fin N) :
    curveEval φ (curveInterpPoly φ p N f)
        (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))) =
      f (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))) := by
  have hinj : Set.InjOn (orthoZero p N) (Finset.univ : Finset (Fin N)) :=
    (injective_orthoZero hO N).injOn
  rw [curveEval_curveInterpPoly, Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k),
    Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k), mul_neg, mul_comm,
    ← sub_eq_add_neg]
  exact curveEvenPart_sub_sqrt_mul_curveOddPart φ f (orthoZero p N k)

/-- **Theorem `thm:laginterp` (odd-degree membership)**: for `n = 2m + 1`,
`curveInterpPoly φ p (quadNodeCount (2 * m + 1)) f ∈ polySubspace φ (2 * m + 1)`. -/
theorem curveInterpPoly_mem_polySubspace_odd {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h)
    (m : ℕ) (f : ℝ × ℝ → ℝ) :
    curveInterpPoly φ p (quadNodeCount (2 * m + 1)) f ∈ polySubspace φ (2 * m + 1) := by
  have hlc : IsUnit φ.leadingCoeff :=
    (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  have hinj : Set.InjOn (orthoZero p (quadNodeCount (2 * m + 1)))
      (Finset.univ : Finset (Fin (quadNodeCount (2 * m + 1)))) :=
    (injective_orthoZero hO (quadNodeCount (2 * m + 1))).injOn
  rw [mem_polySubspace_iff hdeg hlc, evenPart_curveInterpPoly, oddPart_curveInterpPoly,
    xBound_odd, yBound_odd, mem_degreeLT, mem_degreeLT]
  have h1 := Lagrange.degree_interpolate_lt
    (fun k ↦ curveEvenPart φ f (orthoZero p (quadNodeCount (2 * m + 1)) k)) hinj
  have h2 := Lagrange.degree_interpolate_lt
    (fun k ↦ curveOddPart φ f (orthoZero p (quadNodeCount (2 * m + 1)) k)) hinj
  simp only [Finset.card_univ, Fintype.card_fin, quadNodeCount_odd] at h1 h2
  exact ⟨h1.trans_le (Nat.cast_le.mpr (by omega)), h2⟩

/-- **Theorem `thm:laginterp` (even-degree membership)**: for `n = 2m` with `1 ≤ m` and any
polynomial `q` of degree `3 * m - 1`, `curveInterpPoly φ p (quadNodeCount (2 * m)) f` lies in
`polySubspace φ (2 * m) ⊔ Submodule.span ℝ {algebraMap ℝ[X] (CoordinateRing φ) q * y φ}`. -/
theorem curveInterpPoly_mem_polySubspace_even_sup {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h)
    {m : ℕ} (hm : 1 ≤ m) {q : ℝ[X]} (hq : q.natDegree = 3 * m - 1) (f : ℝ × ℝ → ℝ) :
    curveInterpPoly φ p (quadNodeCount (2 * m)) f ∈
      polySubspace φ (2 * m) ⊔
        Submodule.span ℝ {algebraMap ℝ[X] (CoordinateRing φ) q * y φ} := by
  have hlc : IsUnit φ.leadingCoeff :=
    (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  have hinj : Set.InjOn (orthoZero p (quadNodeCount (2 * m)))
      (Finset.univ : Finset (Fin (quadNodeCount (2 * m)))) :=
    (injective_orthoZero hO (quadNodeCount (2 * m))).injOn
  set Le := Lagrange.interpolate Finset.univ (orthoZero p (quadNodeCount (2 * m)))
    (fun k ↦ curveEvenPart φ f (orthoZero p (quadNodeCount (2 * m)) k))
  set Lo := Lagrange.interpolate Finset.univ (orthoZero p (quadNodeCount (2 * m)))
    (fun k ↦ curveOddPart φ f (orthoZero p (quadNodeCount (2 * m)) k))
  have hLe_lt : Le.degree < (3 * m : ℕ) := by
    simpa [Le, Finset.card_univ, Fintype.card_fin, quadNodeCount_even] using
      Lagrange.degree_interpolate_lt
        (fun k ↦ curveEvenPart φ f (orthoZero p (quadNodeCount (2 * m)) k)) hinj
  have hLo_lt : Lo.degree < (3 * m : ℕ) := by
    simpa [Lo, Finset.card_univ, Fintype.card_fin, quadNodeCount_even] using
      Lagrange.degree_interpolate_lt
        (fun k ↦ curveOddPart φ f (orthoZero p (quadNodeCount (2 * m)) k)) hinj
  have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hq; omega
  let c : ℝ := Lo.coeff (3 * m - 1) / q.leadingCoeff
  let r : ℝ[X] := Lo - C c * q
  have hr_lt : r.degree < (3 * m - 1 : ℕ) := by
    rw [degree_lt_iff_coeff_zero]; intro d hd
    simp only [r, c, coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le hd with rfl | hgt
    · rw [show q.coeff (3 * m - 1) = q.leadingCoeff by rw [leadingCoeff, hq],
        div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hq_ne), sub_self]
    · have hLod : Lo.coeff d = 0 := (degree_lt_iff_coeff_zero _ _).mp hLo_lt d (by omega)
      have hqd : q.coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hLod, hqd, mul_zero, sub_zero]
  have hsplit : curveInterpPoly φ p (quadNodeCount (2 * m)) f =
      (algebraMap ℝ[X] (CoordinateRing φ) Le + algebraMap ℝ[X] (CoordinateRing φ) r * y φ) +
      c • (algebraMap ℝ[X] (CoordinateRing φ) q * y φ) := by
    rw [curveInterpPoly_def]
    have hLo_eq : Lo = r + C c * q := by simp [r]
    change algebraMap ℝ[X] (CoordinateRing φ) Le + algebraMap ℝ[X] (CoordinateRing φ) Lo * y φ = _
    rw [hLo_eq, map_add, algebraMap_C_mul, add_mul, smul_mul_assoc, add_assoc]
  rw [hsplit]
  refine Submodule.add_mem_sup ?_
    (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)))
  rw [mem_polySubspace_iff hdeg hlc, evenPart_algebraMap_add_mul_y, oddPart_algebraMap_add_mul_y,
    xBound_even, yBound_even, mem_degreeLT, mem_degreeLT]
  exact ⟨hLe_lt.trans_le (Nat.cast_le.mpr (by omega)), hr_lt⟩

/-- **Sharp uniqueness of `curveInterpPoly`**: under `0 < φ(x_{k,N})`, `curveInterpPoly φ p N f`
is the unique `P : CoordinateRing φ` with `(evenPart φ P).degree < N` and
`(oddPart φ P).degree < N` that interpolates `f` at `(x_{k,N}, ±√φ(x_{k,N}))` for all `k`. -/
theorem eq_curveInterpPoly_of_degree_lt {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ)
    (hφ_pos : ∀ k : Fin N, 0 < φ.eval (orthoZero p N k))
    (f : ℝ × ℝ → ℝ) {P : CoordinateRing φ}
    (he : (evenPart φ P).degree < N) (ho : (oddPart φ P).degree < N)
    (hpos : ∀ k : Fin N,
      curveEval φ P (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) =
        f (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))))
    (hneg : ∀ k : Fin N,
      curveEval φ P (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))) =
        f (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k)))) :
    P = curveInterpPoly φ p N f := by
  have hinj : Set.InjOn (orthoZero p N) (Finset.univ : Finset (Fin N)) :=
    (injective_orthoZero hO N).injOn
  have he_eq : evenPart φ P = Lagrange.interpolate Finset.univ (orthoZero p N)
      (fun k ↦ curveEvenPart φ f (orthoZero p N k)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hinj (by simpa using he) fun k _ ↦ ?_
    have h1 := hpos k; have h2 := hneg k; rw [curveEval_apply] at h1 h2
    rw [curveEvenPart_apply, ← h1, ← h2]; ring
  have ho_eq : oddPart φ P = Lagrange.interpolate Finset.univ (orthoZero p N)
      (fun k ↦ curveOddPart φ f (orthoZero p N k)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hinj (by simpa using ho) fun k _ ↦ ?_
    have h1 := hpos k; have h2 := hneg k; rw [curveEval_apply] at h1 h2
    have hs : Real.sqrt (φ.eval (orthoZero p N k)) ≠ 0 := (Real.sqrt_pos.mpr (hφ_pos k)).ne'
    rw [curveOddPart_apply, ← h1, ← h2]; field_simp; ring
  rw [← evenPart_add_oddPart_mul_y φ P, he_eq, ho_eq, curveInterpPoly_def]

private lemma polynomial_vanish_on_orthoZero_iff_eq_C_mul {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) {q : ℝ[X]}
    (hq : q.degree < (N + 1 : ℕ)) :
    (∀ k : Fin N, q.eval (orthoZero p N k) = 0) ↔ ∃ c : ℝ, q = C c * p N := by
  constructor
  · intro hvan
    have hinj := injective_orthoZero hO N
    have hdvd_nodal : Lagrange.nodal Finset.univ (orthoZero p N) ∣ q := by
      rw [Lagrange.nodal]
      refine Finset.prod_dvd_of_coprime ?_ fun k _ ↦ dvd_iff_isRoot.mpr (hvan k)
      exact fun i _ j _ hij ↦
        isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr (hinj.ne hij)))
    obtain ⟨u, hu⟩ := hdvd_nodal
    have hnodal_deg : (Lagrange.nodal Finset.univ (orthoZero p N)).natDegree = N := by
      rw [Lagrange.nodal, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
    have hnodal_ne : Lagrange.nodal Finset.univ (orthoZero p N) ≠ 0 := by
      rw [Lagrange.nodal]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
    have hu_deg : u.natDegree = 0 := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hq_ne : q ≠ 0 := by rw [hu]; exact mul_ne_zero hnodal_ne hu0
        have hq_nd : q.natDegree < N + 1 := by
          rw [degree_eq_natDegree hq_ne] at hq; exact_mod_cast hq
        have hmul := natDegree_mul hnodal_ne hu0
        rw [← hu, hnodal_deg] at hmul; omega
    refine ⟨u.coeff 0 / (p N).leadingCoeff, ?_⟩
    have hfac := eq_C_leadingCoeff_mul_nodal_orthoZero hO N
    have huC : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hu_deg
    calc q = Lagrange.nodal Finset.univ (orthoZero p N) * C (u.coeff 0) := by rw [hu, ← huC]
      _ = C (u.coeff 0 / (p N).leadingCoeff * (p N).leadingCoeff) *
            Lagrange.nodal Finset.univ (orthoZero p N) := by
          rw [div_mul_cancel₀ _ (hO.leadingCoeff_ne_zero N), mul_comm]
      _ = C (u.coeff 0 / (p N).leadingCoeff) * p N := by rw [map_mul, mul_assoc, ← hfac]
  · rintro ⟨c, rfl⟩ k; simp [eval_mul, eval_C, eval_orthoZero hO N k]

private lemma interpolates_iff_exists_smul_pN {φ : ℝ[X]} {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ)
    (hφ_pos : ∀ k : Fin N, 0 < φ.eval (orthoZero p N k))
    (f : ℝ × ℝ → ℝ) {P : CoordinateRing φ}
    (he : (evenPart φ P).degree < (N + 1 : ℕ)) (ho : (oddPart φ P).degree < N) :
    ((∀ k : Fin N,
        curveEval φ P (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) =
          f (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k)))) ∧
      (∀ k : Fin N,
        curveEval φ P (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))) =
          f (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))))) ↔
    ∃ c : ℝ, P = curveInterpPoly φ p N f + c • algebraMap ℝ[X] (CoordinateRing φ) (p N) := by
  set L := curveInterpPoly φ p N f
  have hinj : Set.InjOn (orthoZero p N) (Finset.univ : Finset (Fin N)) :=
    (injective_orthoZero hO N).injOn
  have hLe : (evenPart φ L).degree < N := by
    rw [evenPart_curveInterpPoly]
    simpa using Lagrange.degree_interpolate_lt
      (fun k ↦ curveEvenPart φ f (orthoZero p N k)) hinj
  have hLo : (oddPart φ L).degree < N := by
    rw [oddPart_curveInterpPoly]
    simpa using Lagrange.degree_interpolate_lt
      (fun k ↦ curveOddPart φ f (orthoZero p N k)) hinj
  constructor
  · rintro ⟨hpos, hneg⟩
    have hdiff_e : (evenPart φ (P - L)).degree < (N + 1 : ℕ) := by
      rw [map_sub]; exact (degree_sub_le _ _).trans_lt
        (max_lt he (hLe.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N))))
    have hdiff_o : (oddPart φ (P - L)).degree < N := by
      rw [map_sub]; exact (degree_sub_le _ _).trans_lt (max_lt ho hLo)
    have hvan : ∀ k : Fin N, (evenPart φ (P - L)).eval (orthoZero p N k) = 0 ∧
        (oddPart φ (P - L)).eval (orthoZero p N k) = 0 := fun k ↦ by
      have h1 : curveEval φ (P - L)
          (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) = 0 := by
        rw [curveEval_sub, hpos k, curveEval_curveInterpPoly_pos hO N f k, sub_self]
      have h2 : curveEval φ (P - L)
          (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))) = 0 := by
        rw [curveEval_sub, hneg k, curveEval_curveInterpPoly_neg hO N f k, sub_self]
      rw [curveEval_apply] at h1 h2
      have hs : Real.sqrt (φ.eval (orthoZero p N k)) ≠ 0 := (Real.sqrt_pos.mpr (hφ_pos k)).ne'
      exact ⟨by linarith, (mul_eq_zero.mp (by linarith : (oddPart φ (P - L)).eval
        (orthoZero p N k) * Real.sqrt (φ.eval (orthoZero p N k)) = 0)).resolve_right hs⟩
    obtain ⟨c, hc⟩ :=
      (polynomial_vanish_on_orthoZero_iff_eq_C_mul hO N hdiff_e).mp fun k ↦ (hvan k).1
    have ho0 : oddPart φ (P - L) = 0 := by
      simpa using Lagrange.eq_interpolate_of_eval_eq (fun _ : Fin N ↦ (0 : ℝ)) hinj
        (by simpa using hdiff_o) fun k _ ↦ (hvan k).2
    refine ⟨c, ?_⟩
    have hPL : P - L = c • algebraMap ℝ[X] (CoordinateRing φ) (p N) := by
      rw [← evenPart_add_oddPart_mul_y φ (P - L), hc, ho0, map_zero, zero_mul, add_zero,
        algebraMap_C_mul]
    rw [eq_add_of_sub_eq hPL, add_comm]
  · rintro ⟨c, rfl⟩
    constructor <;> intro k
    · rw [curveEval_add, curveEval_smul, curveEval_algebraMap, eval_orthoZero hO N k, mul_zero,
        add_zero, curveEval_curveInterpPoly_pos hO N f k]
    · rw [curveEval_add, curveEval_smul, curveEval_algebraMap, eval_orthoZero hO N k, mul_zero,
        add_zero, curveEval_curveInterpPoly_neg hO N f k]

/-- **Full characterization of all interpolants in `polySubspace φ (2 * m + 1)`**:
`P ∈ polySubspace φ (2 * m + 1)` interpolates `f` at all `2(3m + 1)` nodes iff
`P = curveInterpPoly φ p (3 * m + 1) f + c • algebraMap (p (3 * m + 1))` for some `c : ℝ`. -/
theorem interpolates_polySubspace_odd_iff {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h)
    (m : ℕ) (hφ_pos : ∀ k : Fin (3 * m + 1), 0 < φ.eval (orthoZero p (3 * m + 1) k))
    (f : ℝ × ℝ → ℝ) {P : CoordinateRing φ} (hP : P ∈ polySubspace φ (2 * m + 1)) :
    ((∀ k : Fin (3 * m + 1),
        curveEval φ P (orthoZero p (3 * m + 1) k,
            Real.sqrt (φ.eval (orthoZero p (3 * m + 1) k))) =
          f (orthoZero p (3 * m + 1) k, Real.sqrt (φ.eval (orthoZero p (3 * m + 1) k)))) ∧
      (∀ k : Fin (3 * m + 1),
        curveEval φ P (orthoZero p (3 * m + 1) k,
            -Real.sqrt (φ.eval (orthoZero p (3 * m + 1) k))) =
          f (orthoZero p (3 * m + 1) k, -Real.sqrt (φ.eval (orthoZero p (3 * m + 1) k))))) ↔
    ∃ c : ℝ, P = curveInterpPoly φ p (3 * m + 1) f +
      c • algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m + 1)) := by
  have hlc : IsUnit φ.leadingCoeff :=
    (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  have hmem := (mem_polySubspace_iff hdeg hlc (2 * m + 1) P).mp hP
  rw [xBound_odd, yBound_odd, mem_degreeLT, mem_degreeLT] at hmem
  exact interpolates_iff_exists_smul_pN hO (3 * m + 1) hφ_pos f hmem.1 hmem.2

/-- **Full characterization of all interpolants in
`polySubspace φ (2 * m) ⊔ span {algebraMap q * y}`** (`1 ≤ m`, `q.natDegree = 3 * m - 1`):
`P` interpolates `f` at all `2(3m)` nodes iff
`P = curveInterpPoly φ p (3 * m) f + c • algebraMap (p (3 * m))` for some `c : ℝ`. -/
theorem interpolates_polySubspace_even_sup_iff {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h)
    {m : ℕ} (hm : 1 ≤ m) {q : ℝ[X]} (hq : q.natDegree = 3 * m - 1)
    (hφ_pos : ∀ k : Fin (3 * m), 0 < φ.eval (orthoZero p (3 * m) k))
    (f : ℝ × ℝ → ℝ) {P : CoordinateRing φ}
    (hP : P ∈ polySubspace φ (2 * m) ⊔
      Submodule.span ℝ {algebraMap ℝ[X] (CoordinateRing φ) q * y φ}) :
    ((∀ k : Fin (3 * m),
        curveEval φ P (orthoZero p (3 * m) k, Real.sqrt (φ.eval (orthoZero p (3 * m) k))) =
          f (orthoZero p (3 * m) k, Real.sqrt (φ.eval (orthoZero p (3 * m) k)))) ∧
      (∀ k : Fin (3 * m),
        curveEval φ P (orthoZero p (3 * m) k, -Real.sqrt (φ.eval (orthoZero p (3 * m) k))) =
          f (orthoZero p (3 * m) k, -Real.sqrt (φ.eval (orthoZero p (3 * m) k))))) ↔
    ∃ c : ℝ, P = curveInterpPoly φ p (3 * m) f +
      c • algebraMap ℝ[X] (CoordinateRing φ) (p (3 * m)) := by
  have hlc : IsUnit φ.leadingCoeff :=
    (Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdeg)).isUnit
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hP
  rw [Submodule.mem_span_singleton] at hv; obtain ⟨a, rfl⟩ := hv
  have hu_mem := (mem_polySubspace_iff hdeg hlc (2 * m) u).mp hu
  rw [xBound_even, yBound_even, mem_degreeLT, mem_degreeLT] at hu_mem
  have he : (evenPart φ (u + a • (algebraMap ℝ[X] (CoordinateRing φ) q * y φ))).degree <
      (3 * m + 1 : ℕ) := by
    rw [map_add, evenPart_smul_real, evenPart_algebraMap_mul_y, mul_zero, add_zero]; exact hu_mem.1
  have hlt_nat : 3 * m - 1 < 3 * m := by omega
  have ho : (oddPart φ (u + a • (algebraMap ℝ[X] (CoordinateRing φ) q * y φ))).degree <
      (3 * m : ℕ) := by
    rw [map_add, oddPart_smul_real, oddPart_algebraMap_mul_y]
    refine (degree_add_le _ _).trans_lt
      (max_lt (hu_mem.2.trans (WithBot.coe_lt_coe.mpr hlt_nat)) ?_)
    exact (degree_mul_le (C a) q).trans_lt ((add_le_add degree_C_le degree_le_natDegree).trans_lt
      (by rw [zero_add, hq]; exact WithBot.coe_lt_coe.mpr hlt_nat))
  exact interpolates_iff_exists_smul_pN hO (3 * m) hφ_pos f he ho

/-- **Source erratum counterexample (`thm:laginterp`, lines 1240–1242)**:
On `φ = X^3` with Laguerre weight `e^{-x}` on `(0, ∞)` at `n = 1` (`N = 1`), there exist two
distinct polynomials `P₁ ≠ P₂` in `polySubspace φ 1` that both interpolate `0` at all `2N = 2`
nodes `(x_{0,1}, ±√φ(x_{0,1}))`. -/
theorem laginterp_nonuniqueness_counterexample :
    let φ : ℝ[X] := X ^ 3
    let p : ℕ → ℝ[X] := genLaguerre ℝ 0
    ∃ P₁ P₂ : CoordinateRing φ, P₁ ∈ polySubspace φ 1 ∧ P₂ ∈ polySubspace φ 1 ∧ P₁ ≠ P₂ ∧
      (∀ k : Fin 1,
        curveEval φ P₁ (orthoZero p 1 k, Real.sqrt (φ.eval (orthoZero p 1 k))) = 0 ∧
        curveEval φ P₁ (orthoZero p 1 k, -Real.sqrt (φ.eval (orthoZero p 1 k))) = 0 ∧
        curveEval φ P₂ (orthoZero p 1 k, Real.sqrt (φ.eval (orthoZero p 1 k))) = 0 ∧
        curveEval φ P₂ (orthoZero p 1 k, -Real.sqrt (φ.eval (orthoZero p 1 k))) = 0) := by
  intro φ p
  have hO := isOrthogonalPolyMeasure_laguerre (α := 0) (by norm_num)
  have hdeg : φ.natDegree = 3 := natDegree_X_pow 3
  have hlc : IsUnit φ.leadingCoeff := by simp [φ]
  refine ⟨0, algebraMap ℝ[X] (CoordinateRing φ) (p 1), zero_mem _, ?_, ?_, fun k ↦ ?_⟩
  · rw [mem_polySubspace_iff hdeg hlc, evenPart_algebraMap, oddPart_algebraMap, xBound_one,
      yBound_one, mem_degreeLT, mem_degreeLT, degree_zero]
    exact ⟨by rw [hO.degree_eq 1]; exact WithBot.coe_lt_coe.mpr (by omega), WithBot.bot_lt_coe 1⟩
  · intro h0
    have he := congrArg (evenPart φ) h0
    rw [map_zero, evenPart_algebraMap] at he; exact hO.ne_zero 1 he.symm
  · refine ⟨by simp, by simp, ?_, ?_⟩ <;> rw [curveEval_algebraMap, eval_orthoZero hO 1 k]

/-- **Source erratum counterexample (`thm:laginterp`, `n = 0`, lines 1240–1252)**:
At `n = 0` (`m = 0`), `quadNodeCount 0 = 0` gives zero interpolation nodes (`Fin 0`),
`y φ` does not lie in `Π₀(γ)` (there is no third basis polynomial `Y_{1,3}`), and two distinct
elements `0 ≠ 1` of `polySubspace (X ^ 3) 0` vacuously satisfy all `2 * quadNodeCount 0 = 0`
interpolation conditions while differing at `(0, 0)`. -/
theorem laginterp_n0_nonuniqueness_counterexample :
    let φ : ℝ[X] := X ^ 3
    let p : ℕ → ℝ[X] := genLaguerre ℝ 0
    quadNodeCount 0 = 0 ∧
      y φ ∉ polySubspace φ 0 ∧
      (0 : CoordinateRing φ) ∈ polySubspace φ 0 ∧
      (1 : CoordinateRing φ) ∈ polySubspace φ 0 ∧
      (0 : CoordinateRing φ) ≠ 1 ∧
      curveEval φ (0 : CoordinateRing φ) (0, 0) ≠ curveEval φ (1 : CoordinateRing φ) (0, 0) ∧
      (∀ k : Fin (quadNodeCount 0),
        curveEval φ (0 : CoordinateRing φ)
          (orthoZero p (quadNodeCount 0) k,
            Real.sqrt (φ.eval (orthoZero p (quadNodeCount 0) k))) = 0 ∧
        curveEval φ (0 : CoordinateRing φ)
          (orthoZero p (quadNodeCount 0) k,
            -Real.sqrt (φ.eval (orthoZero p (quadNodeCount 0) k))) = 0 ∧
        curveEval φ (1 : CoordinateRing φ)
          (orthoZero p (quadNodeCount 0) k,
            Real.sqrt (φ.eval (orthoZero p (quadNodeCount 0) k))) = 0 ∧
        curveEval φ (1 : CoordinateRing φ)
          (orthoZero p (quadNodeCount 0) k,
            -Real.sqrt (φ.eval (orthoZero p (quadNodeCount 0) k))) = 0) := by
  intro φ p
  have hdeg : φ.natDegree = 3 := natDegree_X_pow 3
  have hlc : IsUnit φ.leadingCoeff := by simp [φ]
  have hy_not : y φ ∉ polySubspace φ 0 := by
    intro hy
    have hmem := ((mem_polySubspace_iff hdeg hlc 0 (y φ)).mp hy).2
    rw [yBound_zero, oddPart_y, mem_degreeLT, degree_one] at hmem
    exact (lt_self_iff_false (0 : WithBot ℕ)).mp hmem
  have h1_mem : (1 : CoordinateRing φ) ∈ polySubspace φ 0 := by
    rw [mem_polySubspace_iff hdeg hlc, show (1 : CoordinateRing φ) =
      algebraMap ℝ[X] (CoordinateRing φ) 1 from (map_one _).symm,
      evenPart_algebraMap, oddPart_algebraMap, xBound_zero, yBound_zero, mem_degreeLT,
      mem_degreeLT, degree_one, degree_zero]
    exact ⟨by decide, WithBot.bot_lt_coe 0⟩
  have h01 : (0 : CoordinateRing φ) ≠ 1 := by
    intro h0
    have he := congrArg (evenPart φ) h0
    rw [map_zero, show (1 : CoordinateRing φ) = algebraMap ℝ[X] (CoordinateRing φ) 1 from
      (map_one _).symm, evenPart_algebraMap] at he
    exact zero_ne_one he
  have hev01 :
      curveEval φ (0 : CoordinateRing φ) (0, 0) ≠ curveEval φ (1 : CoordinateRing φ) (0, 0) := by
    rw [curveEval_zero, show (1 : CoordinateRing φ) = algebraMap ℝ[X] (CoordinateRing φ) 1 from
      (map_one _).symm, curveEval_algebraMap, eval_one]
    exact zero_ne_one
  refine ⟨quadNodeCount_zero, hy_not, zero_mem _, h1_mem, h01, hev01, fun k ↦ ?_⟩
  exact Fin.elim0 (k.cast quadNodeCount_zero)

private lemma weightMeasure_Icc_union_symm_moments :
    let S : Set ℝ := Set.Icc (-7 / 4 : ℝ) (-5 / 4) ∪ Set.Icc (5 / 4) (7 / 4)
    let μ : Measure ℝ := weightMeasure S (fun _ ↦ 1)
    HasFiniteMoments μ ∧ (∀ q : ℝ[X], q ≠ 0 → 0 < ∫ x, q.eval x ^ 2 ∂μ) ∧ ∫ x, x ∂μ = 0 := by
  intro S μ
  have hS_sub : S ⊆ Set.Icc (-2 : ℝ) 2 := Set.union_subset
    (Set.Icc_subset_Icc (by norm_num) (by norm_num))
    (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hwm : AEMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict S) := aemeasurable_const
  have hw0 : ∀ᵐ x ∂(volume.restrict S), 0 ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦ zero_le_one
  refine ⟨hasFiniteMoments_iff.mpr fun n ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · rw [integrable_weightMeasure_iff hwm hw0]
    exact ((continuous_const.mul (continuous_pow n)).integrableOn_Icc (μ := volume)).mono_set hS_sub
  · rw [integral_weightMeasure hwm hw0]
    obtain ⟨c, hc_mem, hc_not_root⟩ :=
      ((Set.Ioo_infinite (by norm_num : (5 / 4 : ℝ) < 7 / 4)).sdiff
        q.roots.toFinset.finite_toSet).nonempty
    have hqc : q.eval c ≠ 0 :=
      fun h0 ↦ hc_not_root (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h0))
    have hint : IntegrableOn (fun x ↦ (1 : ℝ) * q.eval x ^ 2) S volume :=
      ((continuous_const.mul (q.continuous.pow 2)).integrableOn_Icc (μ := volume)).mono_set hS_sub
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg zero_le_one (sq_nonneg _)) hint]
    have hU : IsOpen
        (Set.Ioo (5 / 4 : ℝ) (7 / 4) ∩ (fun x ↦ (1 : ℝ) * q.eval x ^ 2) ⁻¹' Set.Ioi 0) :=
      (continuous_const.mul (q.continuous.pow 2)).continuousOn.isOpen_inter_preimage
        isOpen_Ioo isOpen_Ioi
    exact (hU.measure_pos volume ⟨c, hc_mem, by simp [sq_pos_of_ne_zero hqc]⟩).trans_le
      (measure_mono fun _ hx ↦ ⟨Function.mem_support.mpr (ne_of_gt hx.2),
        Or.inr (Set.Ioo_subset_Icc_self hx.1)⟩)
  · rw [integral_weightMeasure hwm hw0]; simp only [one_mul]
    have hdisj : Disjoint (Set.Icc (-7 / 4 : ℝ) (-5 / 4)) (Set.Icc (5 / 4 : ℝ) (7 / 4)) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
    change ∫ x in Set.Icc (-7 / 4 : ℝ) (-5 / 4) ∪ Set.Icc (5 / 4 : ℝ) (7 / 4), (id x) = 0
    rw [setIntegral_union hdisj measurableSet_Icc
        (continuous_id.integrableOn_Icc (μ := volume))
        (continuous_id.integrableOn_Icc (μ := volume)),
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-7 / 4 : ℝ) ≤ -5 / 4),
      ← intervalIntegral.integral_of_le (by norm_num : (5 / 4 : ℝ) ≤ 7 / 4)]
    simp only [id_eq, integral_id]; norm_num

/-- **Source erratum counterexample (`thm:laginterp`, line 1268)**:
For the Case (II) cubic `φ(x) = (x + 2)(x + 1)(x - 1)` and the symmetric weight
`μ = 1_{[-7/4, -5/4] ∪ [5/4, 7/4]} dx` compactly supported inside open `posDomain φ`, the unique
zero of the degree-`1` orthogonal polynomial `p_1(x) = x` is `0 ∉ nonnegDomain φ`
(in fact `φ(0) = -2 < 0`). -/
theorem orthoZero_outside_posDomain_counterexample :
    let φ : ℝ[X] := (X + C 2) * (X + C 1) * (X - C 1)
    let S : Set ℝ := Set.Icc (-7 / 4 : ℝ) (-5 / 4) ∪ Set.Icc (5 / 4) (7 / 4)
    let μ : Measure ℝ := weightMeasure S (fun _ ↦ 1)
    IsPosCubic φ ∧ μ (posDomain φ)ᶜ = 0 ∧ μ (nonnegDomain φ)ᶜ = 0 ∧
      ∃ (p : ℕ → ℝ[X]) (h : ℕ → ℝ), IsOrthogonalPolyMeasure μ p h ∧
        orthoZero p 1 0 = 0 ∧ φ.eval (orthoZero p 1 0) = -2 ∧
        orthoZero p 1 0 ∉ nonnegDomain φ := by
  intro φ S μ
  have hφ_pos : IsPosCubic φ := by
    have h1 := monic_X_add_C (2 : ℝ); have h2 := monic_X_add_C (1 : ℝ)
    have h3 := monic_X_sub_C (1 : ℝ)
    have hd : φ.natDegree = 3 := by
      rw [show φ = (X + C 2) * (X + C 1) * (X - C 1) from rfl,
        (h1.mul h2).natDegree_mul h3, h1.natDegree_mul h2, natDegree_X_add_C, natDegree_X_add_C,
        natDegree_X_sub_C]
    exact ⟨hd, by rw [((h1.mul h2).mul h3).leadingCoeff]; norm_num⟩
  have hS_pos : S ⊆ posDomain φ := by
    intro x hx; rw [mem_posDomain_iff]
    rw [show φ.eval x = (x + 2) * (x + 1) * (x - 1) by simp [φ]]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hsupp_pos : μ (posDomain φ)ᶜ = 0 :=
    weightMeasure_compl_eq_zero (measurableSet_Icc.union measurableSet_Icc) hS_pos _
  have hsupp : μ (nonnegDomain φ)ᶜ = 0 :=
    weightMeasure_compl_eq_zero (measurableSet_Icc.union measurableSet_Icc)
      (hS_pos.trans (posDomain_subset_nonnegDomain φ)) _
  obtain ⟨hfin, hpos, hsymm⟩ := weightMeasure_Icc_union_symm_moments
  obtain ⟨p, h, hmon, hO⟩ := exists_monic_isOrthogonalPolyMeasure hfin hpos
  have hp0 : p 0 = 1 := eq_one_of_monic_natDegree_zero (hmon 0) (hO.natDegree_eq 0)
  have hp1_eq : p 1 = X := by
    have hdeg1 := hO.natDegree_eq 1
    have hlin : p 1 = X + C ((p 1).coeff 0) := by
      have h1 := eq_X_add_C_of_degree_le_one
        (degree_le_natDegree.trans (by rw [hdeg1]; exact le_rfl))
      rwa [show (p 1).coeff 1 = (p 1).leadingCoeff by rw [leadingCoeff, hdeg1],
        (hmon 1).leadingCoeff, C_1, one_mul] at h1
    have horth := hO.integral_mul_eq_zero (m := 0) (n := 1) (by decide)
    have hfun : (fun x ↦ (p 0).eval x * (p 1).eval x) = fun x ↦ x + (p 1).coeff 0 := by
      ext x; rw [hp0, hlin]; simp [eval_add, eval_X, eval_C]
    have hintX : Integrable (fun x : ℝ ↦ x) μ := by
      simpa [eval_X] using integrable_eval_of_hasFiniteMoments hfin X
    have hintC : Integrable (fun _ : ℝ ↦ (p 1).coeff 0) μ := by
      simpa [eval_C] using integrable_eval_of_hasFiniteMoments hfin (C ((p 1).coeff 0))
    rw [hfun, integral_add hintX hintC, hsymm, zero_add] at horth
    have hc0 : (p 1).coeff 0 = 0 := by
      have h1pos : 0 < ∫ _ : ℝ, (1 : ℝ) ∂μ := by
        simpa [eval_one] using hpos (1 : ℝ[X]) one_ne_zero
      rw [show ∫ _ : ℝ, (p 1).coeff 0 ∂μ = (p 1).coeff 0 * ∫ _ : ℝ, (1 : ℝ) ∂μ by
        rw [← integral_const_mul]; simp] at horth
      exact (mul_eq_zero.mp horth).resolve_right h1pos.ne'
    rw [hlin, hc0, map_zero, add_zero]
  have hz0 : orthoZero p 1 0 = 0 := by
    have hr := eval_orthoZero hO 1 0; rwa [hp1_eq, eval_X] at hr
  have hev0 : φ.eval 0 = -2 := by simp [φ]
  refine ⟨hφ_pos, hsupp_pos, hsupp, p, h, hO, hz0, by rw [hz0, hev0], ?_⟩
  rw [hz0, mem_nonnegDomain_iff, hev0]; norm_num

end CurveLagrangeInterpolation

/-! ### Section 3: Discretized Curve Inner Product `⟨·, ·⟩_{N, γ}` and Obstruction -/

section CurveDiscreteInner

/-- Discretized curve inner product `⟨f, g⟩_{N, γ}` (`eq:Gip`). -/
def curveDiscreteInner (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ)
    (f g : ℝ × ℝ → ℝ) : ℝ :=
  ∑ k : Fin N, gaussQuadWeight μ p N k *
    (f (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) *
        g (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) +
      f (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))) *
        g (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))))

/-- Definitional unfolding of `curveDiscreteInner`. -/
theorem curveDiscreteInner_def (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ)
    (f g : ℝ × ℝ → ℝ) :
    curveDiscreteInner φ μ p N f g =
      ∑ k : Fin N, gaussQuadWeight μ p N k *
        (f (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) *
            g (orthoZero p N k, Real.sqrt (φ.eval (orthoZero p N k))) +
          f (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k))) *
            g (orthoZero p N k, -Real.sqrt (φ.eval (orthoZero p N k)))) := rfl

/-- Symmetry of `curveDiscreteInner`. -/
theorem curveDiscreteInner_comm (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ)
    (f g : ℝ × ℝ → ℝ) :
    curveDiscreteInner φ μ p N f g = curveDiscreteInner φ μ p N g f := by
  simp only [curveDiscreteInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Parity orthogonality under `curveDiscreteInner`: `⟨r(x), y s(x)⟩_{N, γ} = 0`. -/
theorem curveDiscreteInner_even_odd_eq_zero (φ : ℝ[X]) (μ : Measure ℝ) (p : ℕ → ℝ[X]) (N : ℕ)
    (r s : ℝ[X]) :
    curveDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) r))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) s * y φ)) = 0 := by
  simp only [curveDiscreteInner_def, curveEval_algebraMap, curveEval_algebraMap_mul_y]
  exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- Even-even discrete orthogonality (`eq:2to1gx`): for `k, j < N`,
`⟨p_k(w), p_j(w)⟩_{N, γ} = 2 δ_{k, j} h_k(w)`. -/
theorem curveDiscreteInner_even_eq (φ : ℝ[X]) {μ : Measure ℝ} {p : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsOrthogonalPolyMeasure μ p h) {N k j : ℕ} (hk : k < N) (hj : j < N) :
    curveDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k)))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p j))) =
      if k = j then 2 * h j else 0 := by
  have hsum : curveDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p k)))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p j))) =
      2 * ∑ i : Fin N, gaussQuadWeight μ p N i *
        (p k).eval (orthoZero p N i) * (p j).eval (orthoZero p N i) := by
    simp only [curveDiscreteInner_def, curveEval_algebraMap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, sum_gaussQuadWeight_mul_eval_mul_eval hO hk hj]; split_ifs <;> ring

/-- Odd-odd discrete orthogonality (`eq:2to1gyx`): for a cubic `φ`, `k, j < N - 1`, and
`0 ≤ φ(x_{i,N})` at all nodes, `⟨y q_k(φ w), y q_j(φ w)⟩_{N, γ} = 2 δ_{k, j} h_q j`. -/
theorem curveDiscreteInner_odd_eq {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {N : ℕ}
    (hφ_nn : ∀ i : Fin N, 0 ≤ φ.eval (orthoZero p N i))
    {k j : ℕ} (hk : k + 1 < N) (hj : j + 1 < N) :
    curveDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q k) * y φ))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q j) * y φ)) =
      if k = j then 2 * hq j else 0 := by
  have hsum : curveDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q k) * y φ))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q j) * y φ)) =
      2 * ∑ i : Fin N, gaussQuadWeight μ p N i * (φ * q k * q j).eval (orthoZero p N i) := by
    simp only [curveDiscreteInner_def, curveEval_algebraMap_mul_y, Finset.mul_sum, eval_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination 2 * gaussQuadWeight μ p N i * (q k).eval (orthoZero p N i) *
      (q j).eval (orthoZero p N i) * Real.mul_self_sqrt (hφ_nn i)
  have hnd : (φ * q k * q j).natDegree < 2 * N := by
    have hle : (φ * q k * q j).natDegree ≤ 3 + k + j :=
      natDegree_mul_le.trans (add_le_add
        (natDegree_mul_le.trans (add_le_add hdeg.le (hOq.natDegree_eq k).le))
        (hOq.natDegree_eq j).le)
    omega
  have hprod_deg : (φ * q k * q j).degree < (2 * N : ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnd)
  rw [hsum, ← integral_eval_eq_sum_gaussQuadWeight hOp N hprod_deg]
  have hφ0 : ∀ᵐ x ∂μ, 0 ≤ φ.eval x :=
    (ae_iff.mpr hsupp).mono fun _ hx ↦ mem_nonnegDomain_iff.mp hx
  rw [show (fun x ↦ (φ * q k * q j).eval x) =
      fun x ↦ φ.eval x * ((q k).eval x * (q j).eval x) by ext x; simp [eval_mul]; ring,
    ← integral_mulWeightMeasure hφ0, hOq.integral_mul_eq k j]
  split_ifs <;> ring

/-- **Obstruction Proposition, Part 1 (`lines 1310–1338`)**: No polynomial `q` (in particular no
`p_k(w)` with `k ≥ N`) can be added to `{p_j(w) | j < N}` with nonzero norm and remaining
orthogonal under `⟨·, ·⟩_{N, γ}`: orthogonality to all `p_j(w)` (`j < N`) forces
`⟨q, q⟩_{N, γ} = 0`. -/
theorem curveDiscreteInner_obstruction_even_ge (φ : ℝ[X]) {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    {h : ℕ → ℝ} (hO : IsOrthogonalPolyMeasure μ p h) (N : ℕ) (q : ℝ[X])
    (horth : ∀ j < N, curveDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p j))) = 0) :
    curveDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q)) = 0 := by
  let pm : ℝ[X] := C (p N).leadingCoeff⁻¹ * p N
  have hmon : pm.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (hO.leadingCoeff_ne_zero N)]
  have hdeg_mon : pm.natDegree = N := by
    rw [natDegree_C_mul (inv_ne_zero (hO.leadingCoeff_ne_zero N)), hO.natDegree_eq N]
  let r : ℝ[X] := q %ₘ pm
  have hr_deg : r.degree < (N : ℕ) := by
    have hlt := degree_modByMonic_lt q hmon
    rwa [degree_eq_natDegree hmon.ne_zero, hdeg_mon] at hlt
  have hev_eq : ∀ i : Fin N, q.eval (orthoZero p N i) = r.eval (orthoZero p N i) := fun i ↦ by
    have hev := congrArg (eval (orthoZero p N i)) (modByMonic_add_div q pm)
    simp only [pm, eval_add, eval_mul, eval_C, eval_orthoZero hO N i, mul_zero, zero_mul,
      add_zero] at hev
    exact hev.symm
  have hr_orth : ∀ j < N, ∑ i : Fin N, gaussQuadWeight μ p N i *
      r.eval (orthoZero p N i) * (p j).eval (orthoZero p N i) = 0 := fun j hj ↦ by
    have h0 := horth j hj
    have hrew : curveDiscreteInner φ μ p N
        (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) q))
        (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p j))) =
        2 * ∑ i : Fin N, gaussQuadWeight μ p N i *
          r.eval (orthoZero p N i) * (p j).eval (orthoZero p N i) := by
      simp only [curveDiscreteInner_def, curveEval_algebraMap, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hev_eq i]; ring
    rw [hrew] at h0; linarith
  have hr_zero : r = 0 := by
    rw [hO.eq_sum_proj_of_degree_lt hr_deg]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    have hprod_deg : (r * p j).degree < (2 * N : ℕ) := by
      by_cases hr0 : r = 0
      · rw [hr0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe (2 * N)
      · have hr_nd : r.natDegree < N := (natDegree_lt_iff_degree_lt hr0).mpr hr_deg
        have hle : (r * p j).natDegree < 2 * N :=
          (natDegree_mul_le.trans (add_le_add hr_nd.le (hO.natDegree_eq j).le)).trans_lt (by omega)
        exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hle)
    have hint : ∫ x, r.eval x * (p j).eval x ∂μ = 0 := by
      rw [show (fun x ↦ r.eval x * (p j).eval x) = fun x ↦ (r * p j).eval x by
          ext x; simp [eval_mul],
        integral_eval_eq_sum_gaussQuadWeight hO N hprod_deg]
      simpa [eval_mul, mul_assoc] using hr_orth j hjN
    simp [hint]
  simp only [curveDiscreteInner_def, curveEval_algebraMap]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hev_eq i, hr_zero, eval_zero]; ring

/-- **Obstruction Proposition, Part 2 (`line 1337`)**: for `N ≥ 2`, `y q_{N-1}(φ w)` fails to be
orthogonal to `y q_{N-2}(φ w)` under `⟨·, ·⟩_{N, γ}` because `deg(φ q_{N-1} q_{N-2}) = 2N`. -/
theorem curveDiscreteInner_obstruction_odd_top {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    {μ : Measure ℝ} {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (hsupp : μ (nonnegDomain φ)ᶜ = 0) {N : ℕ} (hN : 2 ≤ N)
    (hφ_nn : ∀ i : Fin N, 0 ≤ φ.eval (orthoZero p N i)) :
    curveDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q (N - 1)) * y φ))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q (N - 2)) * y φ)) ≠ 0 := by
  have hsum : curveDiscreteInner φ μ p N
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q (N - 1)) * y φ))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q (N - 2)) * y φ)) =
      2 * ∑ i : Fin N, gaussQuadWeight μ p N i *
        (φ * q (N - 1) * q (N - 2)).eval (orthoZero p N i) := by
    simp only [curveDiscreteInner_def, curveEval_algebraMap_mul_y, Finset.mul_sum, eval_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination 2 * gaussQuadWeight μ p N i * (q (N - 1)).eval (orthoZero p N i) *
      (q (N - 2)).eval (orthoZero p N i) * Real.mul_self_sqrt (hφ_nn i)
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hprod_ne : φ * q (N - 1) * q (N - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hφ_ne (hOq.ne_zero (N - 1))) (hOq.ne_zero (N - 2))
  have hprod_deg : (φ * q (N - 1) * q (N - 2)).natDegree = 2 * N := by
    rw [natDegree_mul (mul_ne_zero hφ_ne (hOq.ne_zero (N - 1))) (hOq.ne_zero (N - 2)),
      natDegree_mul hφ_ne (hOq.ne_zero (N - 1)), hdeg, hOq.natDegree_eq (N - 1),
      hOq.natDegree_eq (N - 2)]
    omega
  have hdef := integral_eval_sub_sum_gaussQuadWeight_ne_zero hOp N hprod_ne hprod_deg
  have hφ0 : ∀ᵐ x ∂μ, 0 ≤ φ.eval x :=
    (ae_iff.mpr hsupp).mono fun _ hx ↦ mem_nonnegDomain_iff.mp hx
  have hint_zero : ∫ x, (φ * q (N - 1) * q (N - 2)).eval x ∂μ = 0 := by
    rw [show (fun x ↦ (φ * q (N - 1) * q (N - 2)).eval x) =
        fun x ↦ φ.eval x * ((q (N - 1)).eval x * (q (N - 2)).eval x) by
          ext x; simp [eval_mul]; ring,
      ← integral_mulWeightMeasure hφ0, hOq.integral_mul_eq_zero (by omega)]
  rw [hint_zero, zero_sub, neg_ne_zero] at hdef
  rw [hsum]; exact mul_ne_zero two_ne_zero hdef

private lemma laguerre_zero_mulWeight_eq :
    let φ : ℝ[X] := X ^ 3
    let μ : Measure ℝ := weightMeasure (Set.Ioi 0) (fun x ↦ x ^ (0 : ℝ) * Real.exp (-x))
    mulWeightMeasure μ φ =
      weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ (3 : ℝ) * Real.exp (-x)) := by
  intro φ μ
  have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (0 : ℝ) * Real.exp (-x))) := by
    have hfn : (fun x : ℝ ↦ ENNReal.ofReal (x ^ (0 : ℝ) * Real.exp (-x))) =
        fun x ↦ ENNReal.ofReal (Real.exp (-x)) := by ext x; simp [Real.rpow_zero]
    rw [hfn]; exact (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  rw [mulWeightMeasure_def]; dsimp only [μ]
  rw [weightMeasure_def, weightMeasure_def, ← withDensity_mul (volume.restrict (Set.Ioi 0)) hm1
    φ.continuous.measurable.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by simp [Real.rpow_zero, (Real.exp_pos _).le])]
  congr 1
  rw [Real.rpow_zero, one_mul, show (x : ℝ) ^ (3 : ℝ) = x ^ (3 : ℕ) from Real.rpow_natCast x 3]
  simp only [φ, eval_pow, eval_X]; ring

/-- **Source erratum counterexample (`lines 1310–1321`, missing `m ≥ 1` guard)**:
At `n = 1` (`m = 0`, `N = 1`) on `φ = X^3` with Laguerre weight `e^{-x}`, the TWO functions
`p_0(w)` and `y q_0(φ w)` are orthogonal and both have strictly positive norms under
`⟨·, ·⟩_{1, γ}` (`2 = 2N > 2N - 1 = 1`). -/
theorem curveDiscreteInner_n1_counterexample :
    let φ : ℝ[X] := X ^ 3
    let μ : Measure ℝ := weightMeasure (Set.Ioi 0) (fun x ↦ x ^ (0 : ℝ) * Real.exp (-x))
    let p : ℕ → ℝ[X] := genLaguerre ℝ 0
    let q : ℕ → ℝ[X] := genLaguerre ℝ 3
    curveDiscreteInner φ μ p 1
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p 0)))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ)) = 0 ∧
    0 < curveDiscreteInner φ μ p 1
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p 0)))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p 0))) ∧
    0 < curveDiscreteInner φ μ p 1
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ)) := by
  intro φ μ p q
  have hOp := isOrthogonalPolyMeasure_laguerre (α := 0) (by norm_num)
  have hsupp_Ici : μ (Set.Ici (0 : ℝ))ᶜ = 0 :=
    weightMeasure_compl_eq_zero measurableSet_Ioi Set.Ioi_subset_Ici_self _
  have hpos0 : 0 < φ.eval (orthoZero p 1 0) :=
    eval_orthoZero_pos_of_Ici_subset hOp hsupp_Ici
      (fun x (hx : 0 < x) ↦ by simp [φ, eval_pow, eval_X, pow_pos hx 3]) 1 0
  have hq0_eq : q 0 = 1 := by simp [q]
  have h1 := curveDiscreteInner_even_odd_eq_zero φ μ p 1 (p 0) (q 0)
  have h2 : 0 < curveDiscreteInner φ μ p 1
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p 0)))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (p 0))) := by
    rw [curveDiscreteInner_even_eq φ hOp (by decide : 0 < 1) (by decide : 0 < 1), ite_eq_left rfl]
    exact mul_pos two_pos (hOp.normSq_pos 0)
  have h3 : 0 < curveDiscreteInner φ μ p 1
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ))
      (curveEval φ (algebraMap ℝ[X] (CoordinateRing φ) (q 0) * y φ)) := by
    simp only [curveDiscreteInner_def, curveEval_algebraMap_mul_y, hq0_eq, eval_one, one_mul,
      Fin.sum_univ_one]
    have hsq : Real.sqrt (φ.eval (orthoZero p 1 0)) * Real.sqrt (φ.eval (orthoZero p 1 0)) +
        (-Real.sqrt (φ.eval (orthoZero p 1 0))) * (-Real.sqrt (φ.eval (orthoZero p 1 0))) =
        2 * φ.eval (orthoZero p 1 0) := by
      rw [neg_mul_neg, Real.mul_self_sqrt hpos0.le]; ring
    rw [hsq]; exact mul_pos (gaussQuadWeight_pos hOp 1 0) (mul_pos two_pos hpos0)
  exact ⟨h1, h2, h3⟩

/-- **Representation (`eq:b1interpexp`, line 1343)**: for any orthogonal families `p` (for `μ`)
and `q` (for `mulWeightMeasure μ φ`), `curveInterpPoly φ p N f` has a unique expansion
`∑ k < N, a k • algebraMap (p k) + (∑ k < N, b k • algebraMap (q k)) * y φ`. -/
theorem exists_unique_curveInterpPoly_expansion (φ : ℝ[X]) {μ : Measure ℝ}
    {p q : ℕ → ℝ[X]} {hp hq : ℕ → ℝ}
    (hOp : IsOrthogonalPolyMeasure μ p hp)
    (hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq)
    (N : ℕ) (f : ℝ × ℝ → ℝ) :
    ∃! ab : (Fin N → ℝ) × (Fin N → ℝ),
      curveInterpPoly φ p N f =
        (∑ k : Fin N, ab.1 k • algebraMap ℝ[X] (CoordinateRing φ) (p k)) +
          (∑ k : Fin N, ab.2 k • algebraMap ℝ[X] (CoordinateRing φ) (q k)) * y φ := by
  set Le := Lagrange.interpolate Finset.univ (orthoZero p N)
    (fun k ↦ curveEvenPart φ f (orthoZero p N k))
  set Lo := Lagrange.interpolate Finset.univ (orthoZero p N)
    (fun k ↦ curveOddPart φ f (orthoZero p N k))
  have hinj : Set.InjOn (orthoZero p N) (Finset.univ : Finset (Fin N)) :=
    (injective_orthoZero hOp N).injOn
  have hLe_lt : Le.degree < N := by
    simpa [Le] using Lagrange.degree_interpolate_lt
      (fun k ↦ curveEvenPart φ f (orthoZero p N k)) hinj
  have hLo_lt : Lo.degree < N := by
    simpa [Lo] using Lagrange.degree_interpolate_lt
      (fun k ↦ curveOddPart φ f (orthoZero p N k)) hinj
  let a₀ : Fin N → ℝ := fun k ↦ (∫ x, Le.eval x * (p k).eval x ∂μ) / hp k
  let b₀ : Fin N → ℝ := fun k ↦
    (∫ x, Lo.eval x * (q k).eval x ∂(mulWeightMeasure μ φ)) / hq k
  have hsum_map : ∀ (r : ℕ → ℝ[X]) (c : Fin N → ℝ),
      algebraMap ℝ[X] (CoordinateRing φ) (∑ k : Fin N, C (c k) * r k) =
        ∑ k : Fin N, c k • algebraMap ℝ[X] (CoordinateRing φ) (r k) := fun r c ↦ by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ algebraMap_C_mul φ (c k) (r k)
  have hLe_eq : Le = ∑ k : Fin N, C (a₀ k) * p k := by
    rw [hOp.eq_sum_proj_of_degree_lt hLe_lt, ← Fin.sum_univ_eq_sum_range]
  have hLo_eq : Lo = ∑ k : Fin N, C (b₀ k) * q k := by
    rw [hOq.eq_sum_proj_of_degree_lt hLo_lt, ← Fin.sum_univ_eq_sum_range]
  refine ⟨(a₀, b₀), ?_, ?_⟩
  · rw [curveInterpPoly_def]
    change algebraMap ℝ[X] (CoordinateRing φ) Le + algebraMap ℝ[X] (CoordinateRing φ) Lo * y φ = _
    rw [hLe_eq, hLo_eq, hsum_map, hsum_map]
  · rintro ⟨a, b⟩ hab
    have hpoly_eq : ∀ {ν : Measure ℝ} {r : ℕ → ℝ[X]} {hr : ℕ → ℝ}
        (hOr : IsOrthogonalPolyMeasure ν r hr) {u v : Fin N → ℝ},
        (∑ k : Fin N, C (u k) * r k) = (∑ k : Fin N, C (v k) * r k) → u = v := by
      intro ν r hr hOr u v huv; ext j
      have hdiff : ∫ x, (∑ k : Fin N, C (u k) * r k).eval x * (r j).eval x ∂ν =
          ∫ x, (∑ k : Fin N, C (v k) * r k).eval x * (r j).eval x ∂ν := by rw [huv]
      have hcalc : ∀ w : Fin N → ℝ,
          ∫ x, (∑ k : Fin N, C (w k) * r k).eval x * (r j).eval x ∂ν = w j * hr j := fun w ↦ by
        have hfun : (fun x ↦ (∑ k : Fin N, C (w k) * r k).eval x * (r j).eval x) =
            fun x ↦ ∑ k : Fin N, w k * ((r k).eval x * (r j).eval x) := by
          ext x; rw [eval_finsetSum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [eval_mul, eval_C]; ring
        rw [hfun, integral_finsetSum (Finset.univ : Finset (Fin N))
          (fun (k : Fin N) _ ↦ (hOr.integrable_eval_mul (r k) (r j)).const_mul (w k))]
        simp_rw [integral_const_mul, hOr.integral_mul_eq]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Fin.val_ne_of_ne hkj])
          (fun hnot ↦ absurd (Finset.mem_univ j) hnot)]
        simp
      rw [hcalc u, hcalc v] at hdiff
      exact mul_right_cancel₀ (hOr.normSq_ne_zero j) hdiff
    have hab' : curveInterpPoly φ p N f =
        algebraMap ℝ[X] (CoordinateRing φ) (∑ k : Fin N, C (a k) * p k) +
          algebraMap ℝ[X] (CoordinateRing φ) (∑ k : Fin N, C (b k) * q k) * y φ := by
      rw [hab, hsum_map, hsum_map]
    have he_eq : Le = ∑ k : Fin N, C (a k) * p k := by
      have h := congrArg (evenPart φ) hab'
      rwa [evenPart_curveInterpPoly, evenPart_algebraMap_add_mul_y] at h
    have ho_eq : Lo = ∑ k : Fin N, C (b k) * q k := by
      have h := congrArg (oddPart φ) hab'
      rwa [oddPart_curveInterpPoly, oddPart_algebraMap_add_mul_y] at h
    exact Prod.ext (hpoly_eq hOp (he_eq.symm.trans hLe_eq))
      (hpoly_eq hOq (ho_eq.symm.trans hLo_eq))

end CurveDiscreteInner

end Papers.arxiv_2011_10884

