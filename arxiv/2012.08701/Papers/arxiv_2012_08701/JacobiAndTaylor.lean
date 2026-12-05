module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cory V. Frontin, Gage S. Walters, Freddie D. Witherden, Carl W. Lee, David M. Williams, and
David L. Darmofal, "Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation,
and Integration", arXiv:2012.08701, https://arxiv.org/abs/2012.08701. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, constructions, and theorems translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Orthonormal Jacobi Polynomials, Homogenized Substitution, and Multivariate Taylor Bounds

Formalizes three analytic and algebraic building blocks used in space-time finite element bases
and quadrature error estimates:

1. **1D Orthonormal Jacobi Polynomials**: natural-number-parameter specializations of
   `Polynomial.jacobiNormSq` and `Polynomial.orthonormalJacobiPoly`, including the factorial
   normalization formula, interval-integral orthonormality on `[-1, 1]`, and exact degrees.
2. **Homogenized Polynomial Substitution**: `Papers.«arxiv-2012.08701».homogSubst`, lifting a
univariate
   polynomial `p : ℝ[X]` of degree `≤ n` into `MvPolynomial σ ℝ` via two polynomials `U, V` so
   that rational arguments `U / V` become denominator-free multivariate polynomials `V ^ n * p(U/V)`
   with controlled total degree.
3. **Multivariate Taylor Polynomials and Remainder Estimates**:
`Papers.«arxiv-2012.08701».mvTaylorPoly`, the
   degree-`≤ k` Taylor polynomial of `f : EuclideanSpace ℝ (Fin d) → ℝ` at `x₀`, proved to agree
   with the univariate Taylor polynomial along line segments and to satisfy the `C^{k+1}` Lagrange
   remainder bound on convex sets and uniform bounds on compact convex sets.

## Main declarations

* `Papers.«arxiv-2012.08701».jacobiNormSq_natCast`,
`Papers.«arxiv-2012.08701».orthonormalJacobiPoly_natCast_eq`,
  `Papers.«arxiv-2012.08701».eval_orthonormalJacobiPoly_natCast`,
  `Papers.«arxiv-2012.08701».orthonormalJacobiPoly_natCast_integral_mul`,
  `Papers.«arxiv-2012.08701».natDegree_orthonormalJacobiPoly_natCast`,
  `Papers.«arxiv-2012.08701».orthonormalJacobiPoly_natCast_ne_zero`,
  `Papers.«arxiv-2012.08701».jacobi1D_witness`.
* `Papers.«arxiv-2012.08701».homogSubst`, `Papers.«arxiv-2012.08701».homogSubst_def`,
`Papers.«arxiv-2012.08701».homogSubst_zero`,
  `Papers.«arxiv-2012.08701».homogSubst_zero_left`, `Papers.«arxiv-2012.08701».homogSubst_C`,
  `Papers.«arxiv-2012.08701».homogSubst_add`,
  `Papers.«arxiv-2012.08701».homogSubst_smul`,
  `Papers.«arxiv-2012.08701».totalDegree_homogSubst_le`,
  `Papers.«arxiv-2012.08701».homogSubst_mem_restrictTotalDegree`,
  `Papers.«arxiv-2012.08701».eval_homogSubst`,
  `Papers.«arxiv-2012.08701».eval_homogSubst_zero`, `Papers.«arxiv-2012.08701».homogSubst_witness`.
* `Papers.«arxiv-2012.08701».mvTaylorPoly`, `Papers.«arxiv-2012.08701».mvTaylorPoly_def`,
`Papers.«arxiv-2012.08701».mvTaylorPoly_zero`,
  `Papers.«arxiv-2012.08701».mvTaylorPoly_succ`,
  `Papers.«arxiv-2012.08701».totalDegree_mvTaylorPoly_le`,
  `Papers.«arxiv-2012.08701».mvTaylorPoly_mem_restrictTotalDegree`,
  `Papers.«arxiv-2012.08701».eval_mvTaylorPoly_eq_sum`,
  `Papers.«arxiv-2012.08701».eval_mvTaylorPoly_self`,
  `Papers.«arxiv-2012.08701».eval_mvTaylorPoly_eq_taylor_line`,
  `Papers.«arxiv-2012.08701».abs_sub_eval_mvTaylorPoly_le`,
  `Papers.«arxiv-2012.08701».exists_mvTaylorPoly_bound_of_contDiff`,
  `Papers.«arxiv-2012.08701».mvTaylorPoly_exp_witness`.

## Source correspondence

* `main.tex`:
  - Section 3, Subsection "Preliminaries" (line 401):
    `Papers.«arxiv-2012.08701».jacobiNormSq_natCast`,
    `Papers.«arxiv-2012.08701».orthonormalJacobiPoly_natCast_eq`,
    `Papers.«arxiv-2012.08701».eval_orthonormalJacobiPoly_natCast`,
    `Papers.«arxiv-2012.08701».orthonormalJacobiPoly_natCast_integral_mul`.
  - Section 3 (PKDO / Dubiner bases on prism and pentatope elements):
    `Papers.«arxiv-2012.08701».homogSubst` and its total-degree and evaluation identities.
  - Section 6 (convergence bounds for `C^{k+1}` integrands):
    `Papers.«arxiv-2012.08701».mvTaylorPoly`,
    `Papers.«arxiv-2012.08701».abs_sub_eval_mvTaylorPoly_le`, and
    `Papers.«arxiv-2012.08701».exists_mvTaylorPoly_bound_of_contDiff`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2012_08701

section Jacobi1D

/-- Closed-form squared `L²` norm of the classical Jacobi polynomial `P_n^{(α, β)}` on `[-1, 1]`
for natural-number weight parameters `α β : ℕ`:
`‖P_n^{(α, β)}‖² = (2^{α + β + 1} / (2n + α + β + 1)) * ((n + α)! (n + β)! / (n! (n + α + β)!))`.
-/
theorem jacobiNormSq_natCast (α β n : ℕ) :
    Polynomial.jacobiNormSq (α : ℝ) (β : ℝ) n =
      (2 : ℝ) ^ (α + β + 1) / (2 * n + α + β + 1) *
        ((((n + α).factorial * (n + β).factorial : ℕ) : ℝ) /
          (((n.factorial * (n + α + β).factorial : ℕ) : ℝ))) := by
  have hα : (-1 : ℝ) < (α : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) α]
  have hβ : (-1 : ℝ) < (β : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) β]
  have hne : n ≠ 0 ∨ (α : ℝ) + (β : ℝ) + 1 ≠ 0 := Or.inr (by positivity)
  rw [Polynomial.jacobiNormSq_eq hα hβ n hne]
  have hΓα : Real.Gamma ((n : ℝ) + (α : ℝ) + 1) = (((n + α).factorial : ℕ) : ℝ) := by
    rw [show (n : ℝ) + (α : ℝ) + 1 = ((n + α : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hΓβ : Real.Gamma ((n : ℝ) + (β : ℝ) + 1) = (((n + β).factorial : ℕ) : ℝ) := by
    rw [show (n : ℝ) + (β : ℝ) + 1 = ((n + β : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hΓαβ : Real.Gamma ((n : ℝ) + (α : ℝ) + (β : ℝ) + 1) =
      (((n + α + β).factorial : ℕ) : ℝ) := by
    rw [show (n : ℝ) + (α : ℝ) + (β : ℝ) + 1 = ((n + α + β : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have h2 : (2 : ℝ) ^ ((α : ℝ) + (β : ℝ) + 1) = (2 : ℝ) ^ (α + β + 1) := by
    rw [← Real.rpow_natCast 2 (α + β + 1)]
    congr 1
    push_cast
    ring
  rw [hΓα, hΓβ, hΓαβ, h2]
  push_cast
  ring

/-- Explicit normalization formula for the 1D orthonormal Jacobi polynomial
`Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) n` with natural-number parameters `α β : ℕ`. -/
theorem orthonormalJacobiPoly_natCast_eq (α β n : ℕ) :
    Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) n =
      Polynomial.C (Real.sqrt ((2 : ℝ) ^ (α + β + 1) / (2 * n + α + β + 1) *
        ((((n + α).factorial * (n + β).factorial : ℕ) : ℝ) /
          (((n.factorial * (n + α + β).factorial : ℕ) : ℝ)))))⁻¹ *
        Polynomial.jacobiPoly ℝ (α : ℝ) (β : ℝ) n := by
  rw [Polynomial.orthonormalJacobiPoly_def, jacobiNormSq_natCast]

/-- Pointwise evaluation formula for `Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) n` as
`P_n^{(α, β)}(x) / √(norm)`. -/
theorem eval_orthonormalJacobiPoly_natCast (α β n : ℕ) (x : ℝ) :
    (Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) n).eval x =
      (Polynomial.jacobiPoly ℝ (α : ℝ) (β : ℝ) n).eval x /
        Real.sqrt ((2 : ℝ) ^ (α + β + 1) / (2 * n + α + β + 1) *
          ((((n + α).factorial * (n + β).factorial : ℕ) : ℝ) /
            (((n.factorial * (n + α + β).factorial : ℕ) : ℝ)))) := by
  rw [orthonormalJacobiPoly_natCast_eq, Polynomial.eval_mul, Polynomial.eval_C, mul_comm,
    ← div_eq_mul_inv]

/-- Weighted `L²([-1, 1])` orthonormality of `Polynomial.orthonormalJacobiPoly` for natural-number
parameters `α β : ℕ` against `(1 - x) ^ α * (1 + x) ^ β`. -/
theorem orthonormalJacobiPoly_natCast_integral_mul (α β m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
        (Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) m).eval x *
        (Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) n).eval x =
      if m = n then 1 else 0 := by
  have hα : (-1 : ℝ) < (α : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) α]
  have hβ : (-1 : ℝ) < (β : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) β]
  rw [← Polynomial.integral_orthonormalJacobiPoly_mul_intervalIntegral hα hβ m n]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Polynomial.jacobiWeight_def, Real.rpow_natCast, Real.rpow_natCast]

/-- Exact natural degree of `Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) n` for `α β : ℕ`.
-/
@[simp, grind =]
theorem natDegree_orthonormalJacobiPoly_natCast (α β n : ℕ) :
    (Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) n).natDegree = n :=
  Polynomial.natDegree_orthonormalJacobiPoly
    (by linarith [Nat.cast_nonneg (α := ℝ) α])
    (by linarith [Nat.cast_nonneg (α := ℝ) β]) n

/-- Nonvanishing of `Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) n` for `α β : ℕ`. -/
theorem orthonormalJacobiPoly_natCast_ne_zero (α β n : ℕ) :
    Polynomial.orthonormalJacobiPoly (α : ℝ) (β : ℝ) n ≠ 0 :=
  Polynomial.orthonormalJacobiPoly_ne_zero
    (by linarith [Nat.cast_nonneg (α := ℝ) α])
    (by linarith [Nat.cast_nonneg (α := ℝ) β]) n

/-- Concrete witness for 1D orthonormal Jacobi polynomials: `jacobiNormSq 1 2 1 = 4 / 3` and
`orthonormalJacobiPoly 1 2 1` is non-zero with degree `1` and unit `L²` norm. -/
theorem jacobi1D_witness :
    Polynomial.jacobiNormSq (1 : ℝ) 2 1 = 4 / 3 ∧
      (Polynomial.orthonormalJacobiPoly (1 : ℝ) 2 1).natDegree = 1 ∧
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ (1 : ℕ) * (1 + x) ^ (2 : ℕ) *
          (Polynomial.orthonormalJacobiPoly (1 : ℝ) 2 1).eval x *
          (Polynomial.orthonormalJacobiPoly (1 : ℝ) 2 1).eval x = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := jacobiNormSq_natCast 1 2 1
    norm_num [Nat.factorial] at h
    exact h
  · simpa using natDegree_orthonormalJacobiPoly_natCast 1 2 1
  · simpa using orthonormalJacobiPoly_natCast_integral_mul 1 2 1 1

end Jacobi1D

section HomogSubst

/-- Homogenized polynomial substitution of `p : ℝ[X]` up to degree `n` into multivariate
polynomials `U, V : MvPolynomial σ ℝ`:
`homogSubst p n U V = ∑ m ∈ Finset.range (n + 1), C (p.coeff m) * U ^ m * V ^ (n - m)`.
When `p.natDegree ≤ n` and `V` evaluates to a nonzero scalar, this equals `V ^ n * p(U / V)`,
yielding denominator-free multivariate expressions for Dubiner/PKDO bases. -/
def homogSubst {σ : Type*} (p : ℝ[X]) (n : ℕ) (U V : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ m ∈ Finset.range (n + 1), MvPolynomial.C (p.coeff m) * U ^ m * V ^ (n - m)

/-- Definitional expansion of `Papers.«arxiv-2012.08701».homogSubst`. -/
theorem homogSubst_def {σ : Type*} (p : ℝ[X]) (n : ℕ) (U V : MvPolynomial σ ℝ) :
    homogSubst p n U V =
      ∑ m ∈ Finset.range (n + 1), MvPolynomial.C (p.coeff m) * U ^ m * V ^ (n - m) :=
  (rfl)

/-- At degree `n = 0`, `homogSubst p 0 U V` reduces to the constant polynomial `C (p.coeff 0)`. -/
@[simp, grind =]
theorem homogSubst_zero {σ : Type*} (p : ℝ[X]) (U V : MvPolynomial σ ℝ) :
    homogSubst p 0 U V = MvPolynomial.C (p.coeff 0) := by
  simp [homogSubst_def]

/-- Homogenized substitution of the zero polynomial vanishes. -/
@[simp, grind =]
theorem homogSubst_zero_left {σ : Type*} (n : ℕ) (U V : MvPolynomial σ ℝ) :
    homogSubst 0 n U V = 0 := by
  simp [homogSubst_def]

/-- Homogenized substitution of a constant polynomial `C c` equals `C c * V ^ n`. -/
@[simp, grind =]
theorem homogSubst_C {σ : Type*} (c : ℝ) (n : ℕ) (U V : MvPolynomial σ ℝ) :
    homogSubst (Polynomial.C c) n U V = MvPolynomial.C c * V ^ n := by
  rw [homogSubst_def, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    simp [Polynomial.coeff_C, hm0]
  · simp

/-- Homogenized substitution is additive in the univariate polynomial argument. -/
theorem homogSubst_add {σ : Type*} (p q : ℝ[X]) (n : ℕ) (U V : MvPolynomial σ ℝ) :
    homogSubst (p + q) n U V = homogSubst p n U V + homogSubst q n U V := by
  simp only [homogSubst_def, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

/-- Homogenized substitution is `ℝ`-linear in scalar multiples of the univariate polynomial. -/
theorem homogSubst_smul {σ : Type*} (c : ℝ) (p : ℝ[X]) (n : ℕ) (U V : MvPolynomial σ ℝ) :
    homogSubst (c • p) n U V = MvPolynomial.C c * homogSubst p n U V := by
  simp only [homogSubst_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Total-degree bound for homogenized substitution: if `U.totalDegree ≤ d` and
`V.totalDegree ≤ d`, then `(homogSubst p n U V).totalDegree ≤ n * d`. -/
theorem totalDegree_homogSubst_le {σ : Type*} (p : ℝ[X]) (n : ℕ)
    {U V : MvPolynomial σ ℝ} {d : ℕ} (hU : U.totalDegree ≤ d) (hV : V.totalDegree ≤ d) :
    (homogSubst p n U V).totalDegree ≤ n * d := by
  rw [homogSubst_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  calc
    (MvPolynomial.C (p.coeff m) * U ^ m * V ^ (n - m)).totalDegree
        ≤ (MvPolynomial.C (p.coeff m) * U ^ m).totalDegree + (V ^ (n - m)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ ((MvPolynomial.C (p.coeff m)).totalDegree + (U ^ m).totalDegree) +
          (V ^ (n - m)).totalDegree :=
          Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
    _ ≤ (0 + m * U.totalDegree) + (n - m) * V.totalDegree := by
          rw [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add
            (Nat.add_le_add_left (MvPolynomial.totalDegree_pow U m) 0)
            (MvPolynomial.totalDegree_pow V (n - m))
    _ ≤ m * d + (n - m) * d := by
          rw [zero_add]
          exact Nat.add_le_add (Nat.mul_le_mul_left m hU) (Nat.mul_le_mul_left (n - m) hV)
    _ = n * d := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hmn]

/-- Submodule membership form of `totalDegree_homogSubst_le` in
`MvPolynomial.restrictTotalDegree σ ℝ (n * d)`. -/
theorem homogSubst_mem_restrictTotalDegree {σ : Type*} (p : ℝ[X]) (n : ℕ)
    {U V : MvPolynomial σ ℝ} {d : ℕ}
    (hU : U ∈ MvPolynomial.restrictTotalDegree σ ℝ d)
    (hV : V ∈ MvPolynomial.restrictTotalDegree σ ℝ d) :
    homogSubst p n U V ∈ MvPolynomial.restrictTotalDegree σ ℝ (n * d) :=
  (MvPolynomial.mem_restrictTotalDegree σ (n * d) _).mpr
    (totalDegree_homogSubst_le p n
      ((MvPolynomial.mem_restrictTotalDegree σ d U).mp hU)
      ((MvPolynomial.mem_restrictTotalDegree σ d V).mp hV))

/-- Pointwise evaluation of `homogSubst p n U V` recovers `(eval x V) ^ n * p.eval (eval x U /
eval x V)` whenever `p.natDegree ≤ n` and `MvPolynomial.eval x V ≠ 0`. -/
theorem eval_homogSubst {σ : Type*} (p : ℝ[X]) {n : ℕ} (hn : p.natDegree ≤ n)
    (U V : MvPolynomial σ ℝ) {x : σ → ℝ} (hV : MvPolynomial.eval x V ≠ 0) :
    MvPolynomial.eval x (homogSubst p n U V) =
      (MvPolynomial.eval x V) ^ n * p.eval (MvPolynomial.eval x U / MvPolynomial.eval x V) := by
  rw [homogSubst_def, MvPolynomial.eval_sum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow]
  rw [div_pow, div_eq_mul_inv, pow_sub₀ _ hV hmn]
  ring

/-- Unconditional degree-zero evaluation of `homogSubst p 0 U V`, holding even when
`MvPolynomial.eval x V = 0` or `0 < p.natDegree`. -/
theorem eval_homogSubst_zero {σ : Type*} (p : ℝ[X]) (U V : MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval x (homogSubst p 0 U V) = p.coeff 0 := by
  simp

/-- Concrete witness for homogenized substitution: substituting `p = X^2 + 3` of degree `2`
at `U = X 0` and `V = 1 - X 1` yields total degree `≤ 2`, evaluates to `16` at `![2, 3]`, and
evaluates cleanly to `4` along the singular locus `x 1 = 1` where `V` vanishes. -/
theorem homogSubst_witness :
    let p : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C 3
    let U : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    let V : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 1
    (homogSubst p 2 U V).totalDegree ≤ 2 ∧
      MvPolynomial.eval ![2, 3] (homogSubst p 2 U V) = 16 ∧
      MvPolynomial.eval ![2, 1] (homogSubst p 2 U V) = 4 := by
  intro p U V
  have hU : U.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X (R := ℝ) 0).le
  have hV : V.totalDegree ≤ 1 := by
    rw [show V = MvPolynomial.C 1 + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X 1 by
      simp [V, sub_eq_add_neg]]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  refine ⟨totalDegree_homogSubst_le p 2 hU hV, ?_, ?_⟩
  · have hdeg : p.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      simp
    have hVne : MvPolynomial.eval ![2, 3] V ≠ 0 := by
      simp only [V, map_sub, map_one, MvPolynomial.eval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    rw [eval_homogSubst p hdeg U V hVne]
    simp only [p, U, V, map_sub, map_one, MvPolynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [homogSubst_def, MvPolynomial.eval_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [p, U, V, map_sub, map_one, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

end HomogSubst

section MvTaylor

/-- Degree-`≤ k` multivariate Taylor polynomial of `f : EuclideanSpace ℝ (Fin d) → ℝ` expanded
around `x₀ : EuclideanSpace ℝ (Fin d)`, formed from the iterated Fréchet derivatives
`iteratedFDeriv ℝ m f x₀` evaluated on basis tuples `j ↦ EuclideanSpace.single (σ j) 1`. -/
def mvTaylorPoly (d k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin d) ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    MvPolynomial.C ((m.factorial : ℝ)⁻¹) *
      ∑ σ : Fin m → Fin d,
        MvPolynomial.C (iteratedFDeriv ℝ m f x₀ fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ)) *
          ∏ j : Fin m, (MvPolynomial.X (σ j) - MvPolynomial.C (x₀ (σ j)))

/-- Definitional expansion of `Papers.«arxiv-2012.08701».mvTaylorPoly`. -/
theorem mvTaylorPoly_def (d k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    mvTaylorPoly d k f x₀ =
      ∑ m ∈ Finset.range (k + 1),
        MvPolynomial.C ((m.factorial : ℝ)⁻¹) *
          ∑ σ : Fin m → Fin d,
            MvPolynomial.C (iteratedFDeriv ℝ m f x₀ fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ)) *
              ∏ j : Fin m, (MvPolynomial.X (σ j) - MvPolynomial.C (x₀ (σ j))) :=
  (rfl)

/-- The zeroth-order multivariate Taylor polynomial is the constant `C (f x₀)`. -/
@[simp, grind =]
theorem mvTaylorPoly_zero (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    mvTaylorPoly d 0 f x₀ = MvPolynomial.C (f x₀) := by
  simp [mvTaylorPoly_def]

/-- Successor recurrence for `mvTaylorPoly`. -/
theorem mvTaylorPoly_succ (d k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    mvTaylorPoly d (k + 1) f x₀ =
      mvTaylorPoly d k f x₀ +
        MvPolynomial.C (((k + 1).factorial : ℝ)⁻¹) *
          ∑ σ : Fin (k + 1) → Fin d,
            MvPolynomial.C
                (iteratedFDeriv ℝ (k + 1) f x₀ fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ)) *
              ∏ j : Fin (k + 1), (MvPolynomial.X (σ j) - MvPolynomial.C (x₀ (σ j))) := by
  simp only [mvTaylorPoly_def, Finset.sum_range_succ]

/-- The total degree of `mvTaylorPoly d k f x₀` is at most `k`. -/
theorem totalDegree_mvTaylorPoly_le (d k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (mvTaylorPoly d k f x₀).totalDegree ≤ k := by
  rw [mvTaylorPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hlin : ∀ j : Fin m, (MvPolynomial.X (σ j) - MvPolynomial.C (x₀ (σ j))).totalDegree ≤ 1 := by
    intro j
    rw [sub_eq_add_neg, ← map_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (σ j)).le
    · simp
  exact (Finset.sum_le_sum fun j _ ↦ hlin j).trans (by simp [hmk])

/-- `mvTaylorPoly d k f x₀` lies in `MvPolynomial.restrictTotalDegree (Fin d) ℝ k`. -/
theorem mvTaylorPoly_mem_restrictTotalDegree (d k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    mvTaylorPoly d k f x₀ ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k :=
  (MvPolynomial.mem_restrictTotalDegree (Fin d) k _).mpr
    (totalDegree_mvTaylorPoly_le d k f x₀)

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  change v.ofLp j = (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)).ofLp j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [EuclideanSpace.single]

private lemma continuousMultilinearMap_const_eq_sum {d m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    M (fun _ : Fin m ↦ v) =
      ∑ σ : Fin m → Fin d,
        (M fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ)) * ∏ j : Fin m, v (σ j) := by
  have hv : (fun _ : Fin m ↦ v) =
      fun _ : Fin m ↦ ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    funext _
    exact euclideanSpace_eq_sum_single v
  change M.toMultilinearMap (fun _ : Fin m ↦ v) = _
  rw [hv, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change M (fun j ↦ v (σ j) • EuclideanSpace.single (σ j) (1 : ℝ)) = _
  rw [M.map_smul_univ, smul_eq_mul, mul_comm]

/-- Evaluation of `mvTaylorPoly d k f x₀` at `x` expands into the coordinate-free Fréchet sum
`∑ m ≤ k, (m!)⁻¹ * D^m f(x₀)(x - x₀, …, x - x₀)`. -/
theorem eval_mvTaylorPoly_eq_sum (d k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x (mvTaylorPoly d k f x₀) =
      ∑ m ∈ Finset.range (k + 1),
        (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m f x₀ (fun _ : Fin m ↦ x - x₀) := by
  rw [mvTaylorPoly_def, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_sum]
  congr 1
  rw [continuousMultilinearMap_const_eq_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Evaluating `mvTaylorPoly d k f x₀` at the expansion center `x₀` yields `f x₀`. -/
@[simp, grind =]
theorem eval_mvTaylorPoly_self (d k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x₀ (mvTaylorPoly d k f x₀) = f x₀ := by
  rw [eval_mvTaylorPoly_eq_sum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    rw [sub_self]
    have hzero : (iteratedFDeriv ℝ m f x₀) (fun _ : Fin m ↦ (0 : EuclideanSpace ℝ (Fin d))) = 0 :=
      (iteratedFDeriv ℝ m f x₀).map_coord_zero ⟨0, hm_pos⟩ rfl
    rw [hzero, mul_zero]
  · simp

private lemma iteratedDeriv_line_eq {d : ℕ} {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ n f) (x₀ v : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : (m : WithTop ℕ∞) ≤ n) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ f (x₀ + s • v)) t =
      iteratedFDeriv ℝ m f (x₀ + t • v) (fun _ : Fin m ↦ v) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearMap.toSpanSingleton ℝ v
  let fshift : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f (x₀ + y)
  have hfshift : ContDiff ℝ n fshift := hf.comp (contDiff_const.add contDiff_id)
  have hcomp : (fun s : ℝ ↦ f (x₀ + s • v)) = fshift ∘ L := by
    ext s
    simp [fshift, L]
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hfshift t hm]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, fshift]
  rw [iteratedFDeriv_comp_add_left m x₀ (L t)]
  simp [L]

/-- Evaluation of `mvTaylorPoly d k f x₀` at `x` coincides with the 1D Taylor polynomial of the
line-segment restriction `t ↦ f (x₀ + t • (x - x₀))` expanded at `0` and evaluated at `1`. -/
theorem eval_mvTaylorPoly_eq_taylor_line {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (k + 1) f) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x (mvTaylorPoly d k f x₀) =
      taylorWithinEval (fun t ↦ f (x₀ + t • (x - x₀))) k (Set.Icc 0 1) 0 1 := by
  rw [eval_mvTaylorPoly_eq_sum, taylor_within_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm_le : ((m : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ_of_le hmk
  have hg : ContDiff ℝ (k + 1) (fun t : ℝ ↦ f (x₀ + t • (x - x₀))) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg_at : ContDiffAt ℝ m (fun t : ℝ ↦ f (x₀ + t • (x - x₀))) 0 :=
    (hg.of_le hm_le).contDiffAt
  rw [sub_zero, one_pow, mul_one, smul_eq_mul,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hg_at
      (Set.left_mem_Icc.mpr zero_le_one),
    iteratedDeriv_line_eq hf x₀ (x - x₀) hm_le 0, zero_smul, add_zero]

/-- Quantitative `C^{k+1}` multivariate Taylor remainder bound on any convex set `K` in
`EuclideanSpace ℝ (Fin d)`: if `‖D^{k+1} f(y)‖ ≤ M` on `K`, then
`|f x - MvPolynomial.eval x (mvTaylorPoly d k f x₀)| ≤ (M / (k + 1)!) * ‖x - x₀‖ ^ (k + 1)`
for all `x₀, x ∈ K`. -/
theorem abs_sub_eval_mvTaylorPoly_le {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (k + 1) f) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K)
    {M : ℝ} (hM : ∀ y ∈ K, ‖iteratedFDeriv ℝ (k + 1) f y‖ ≤ M)
    {x₀ x : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ K) (hx : x ∈ K) :
    |f x - MvPolynomial.eval x (mvTaylorPoly d k f x₀)| ≤
      (M / ((k + 1).factorial : ℝ)) * ‖x - x₀‖ ^ (k + 1) := by
  let g : ℝ → ℝ := fun t ↦ f (x₀ + t • (x - x₀))
  have hg : ContDiff ℝ (k + 1) g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨t', ht', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := (0 : ℝ))
    (x := 1) zero_ne_one hg.contDiffOn
  have ht'_icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le zero_le_one] at ht'
    exact Set.Ioo_subset_Icc_self ht'
  have hyK : x₀ + t' • (x - x₀) ∈ K := hK.add_smul_sub_mem hx₀ hx ht'_icc
  rw [Set.uIcc_of_le zero_le_one] at hrem
  have hg1 : g 1 = f x := by simp [g]
  rw [eval_mvTaylorPoly_eq_taylor_line hf x₀ x, ← hg1, hrem, sub_zero, one_pow, mul_one,
    iteratedDeriv_line_eq hf x₀ (x - x₀) le_rfl t']
  have hnum :
      |iteratedFDeriv ℝ (k + 1) f (x₀ + t' • (x - x₀)) (fun _ : Fin (k + 1) ↦ x - x₀)| ≤
        M * ‖x - x₀‖ ^ (k + 1) := by
    calc
      |iteratedFDeriv ℝ (k + 1) f (x₀ + t' • (x - x₀)) (fun _ : Fin (k + 1) ↦ x - x₀)|
          = ‖iteratedFDeriv ℝ (k + 1) f (x₀ + t' • (x - x₀))
              (fun _ : Fin (k + 1) ↦ x - x₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ (k + 1) f (x₀ + t' • (x - x₀))‖ * ∏ _i : Fin (k + 1), ‖x - x₀‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (k + 1) f (x₀ + t' • (x - x₀))‖ * ‖x - x₀‖ ^ (k + 1) := by simp
      _ ≤ M * ‖x - x₀‖ ^ (k + 1) := mul_le_mul_of_nonneg_right (hM _ hyK) (by positivity)
  calc
    |iteratedFDeriv ℝ (k + 1) f (x₀ + t' • (x - x₀)) (fun _ : Fin (k + 1) ↦ x - x₀) /
        ((k + 1).factorial : ℝ)|
        = |iteratedFDeriv ℝ (k + 1) f (x₀ + t' • (x - x₀)) (fun _ : Fin (k + 1) ↦ x - x₀)| /
            ((k + 1).factorial : ℝ) := by rw [abs_div, Nat.abs_cast]
    _ ≤ (M * ‖x - x₀‖ ^ (k + 1)) / ((k + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ = (M / ((k + 1).factorial : ℝ)) * ‖x - x₀‖ ^ (k + 1) := by ring

/-- Uniform polynomial-approximation bound on compact convex sets `K ⊆ EuclideanSpace ℝ (Fin d)`:
for any `ContDiff ℝ (k + 1) f`, there exists `M ≥ 0` such that every `x₀ ∈ K` admits a polynomial
`P` of total degree `≤ k` with `|f x - MvPolynomial.eval x P| ≤ M * ‖x - x₀‖ ^ (k + 1)` on `K`.
-/
theorem exists_mvTaylorPoly_bound_of_contDiff {d : ℕ} (k : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (k + 1) f)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hKconv : Convex ℝ K) :
    ∃ M ≥ 0, ∀ x₀ ∈ K,
      ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
        ∀ x ∈ K, |f x - MvPolynomial.eval x P| ≤ M * ‖x - x₀‖ ^ (k + 1) := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ (k + 1) f y‖) :=
    (hf.continuous_iteratedFDeriv (m := k + 1) le_rfl).norm
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
  let C₀ := max 0 C
  refine ⟨C₀ / ((k + 1).factorial : ℝ), by positivity, fun x₀ hx₀ ↦ ?_⟩
  refine ⟨mvTaylorPoly d k f x₀, mvTaylorPoly_mem_restrictTotalDegree d k f x₀, fun x hx ↦ ?_⟩
  exact abs_sub_eval_mvTaylorPoly_le hf hKconv
    (fun y hy ↦ (le_abs_self _ |>.trans (hC y hy)).trans (le_max_right 0 C)) hx₀ hx

/-- Concrete non-vacuity witness for multivariate Taylor approximation on
`EuclideanSpace ℝ (Fin 2)`: for `f x = Real.exp (x 0)` and `k = 1` on the closed unit ball around
`0`, `mvTaylorPoly 2 1 f 0` equals `1 + X 0` and satisfies
`|Real.exp (x 0) - (1 + x 0)| ≤ (Real.exp 1 / 2) * ‖x‖ ^ 2`. -/
theorem mvTaylorPoly_exp_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x 0)
    mvTaylorPoly 2 1 f 0 = 1 + MvPolynomial.X 0 ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |f x - MvPolynomial.eval x (mvTaylorPoly 2 1 f 0)| ≤ (Real.exp 1 / 2) * ‖x‖ ^ 2 := by
  intro f
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hf_eq : f = Real.exp ∘ π₀ := rfl
  have hf : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) f :=
    Real.contDiff_exp.comp π₀.contDiff
  have hder : ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin 2)) (v : Fin m → EuclideanSpace ℝ (Fin 2)),
      iteratedFDeriv ℝ m f y v = Real.exp (y 0) * ∏ j : Fin m, (v j) 0 := by
    intro m y v
    rw [hf_eq, π₀.iteratedFDeriv_comp_right (Real.contDiff_exp (n := m)) y le_rfl]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_eq_iterate,
      Real.iter_deriv_exp, smul_eq_mul, mul_comm]
    rfl
  have hpoly : mvTaylorPoly 2 1 f 0 = 1 + MvPolynomial.X 0 := by
    rw [mvTaylorPoly_succ, mvTaylorPoly_zero]
    have h00 : iteratedFDeriv ℝ 1 f 0 (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
      rw [hder 1 0 _]
      simp [EuclideanSpace.single]
    have h01 : iteratedFDeriv ℝ 1 f 0 (fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
      rw [hder 1 0 _]
      simp [EuclideanSpace.single]
    have hsum : (∑ σ : Fin 1 → Fin 2,
          MvPolynomial.C (iteratedFDeriv ℝ 1 f 0 fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ)) *
            ∏ j : Fin 1,
              (MvPolynomial.X (σ j) - MvPolynomial.C ((0 : EuclideanSpace ℝ (Fin 2)) (σ j)))) =
        MvPolynomial.X 0 := by
      have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
        (fun σ : Fin 1 → Fin 2 ↦
          MvPolynomial.C (iteratedFDeriv ℝ 1 f 0 fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ)) *
            ∏ j : Fin 1,
              (MvPolynomial.X (σ j) - MvPolynomial.C ((0 : EuclideanSpace ℝ (Fin 2)) (σ j))))
        (fun i : Fin 2 ↦
          MvPolynomial.C (iteratedFDeriv ℝ 1 f 0 fun _ ↦ EuclideanSpace.single i (1 : ℝ)) *
            (MvPolynomial.X i - MvPolynomial.C ((0 : EuclideanSpace ℝ (Fin 2)) i)))
        (fun σ ↦ by
          have hσ : (fun j : Fin 1 ↦ EuclideanSpace.single (σ j) (1 : ℝ)) =
              fun _ : Fin 1 ↦ EuclideanSpace.single (σ 0) (1 : ℝ) := by
            funext j
            rw [Fin.eq_zero j]
          rw [hσ, Fin.prod_univ_one]
          rfl)
      rw [heq, Fin.sum_univ_two, h00, h01]
      simp [PiLp.zero_apply]
    rw [hsum]
    simp [f, Nat.factorial]
  refine ⟨hpoly, fun x hx ↦ ?_⟩
  have hM : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖iteratedFDeriv ℝ (1 + 1) f y‖ ≤ Real.exp 1 := by
    intro y hy
    refine ContinuousMultilinearMap.opNorm_le_bound (Real.exp_pos 1).le fun v ↦ ?_
    rw [hder 2 y v, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hy0 : y 0 ≤ 1 := by
      have hn : ‖y 0‖ ≤ ‖y‖ := PiLp.norm_apply_le y 0
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact (le_abs_self (y 0)).trans (by simpa [Real.norm_eq_abs] using hn.trans hy)
    have hv : |∏ j : Fin 2, v j 0| ≤ ∏ j : Fin 2, ‖v j‖ := by
      rw [Finset.abs_prod]
      gcongr with j _
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v j) 0
    exact mul_le_mul (Real.exp_le_exp.mpr hy0) hv (abs_nonneg _) (Real.exp_pos 1).le
  have hbound := abs_sub_eval_mvTaylorPoly_le (k := 1) hf (convex_closedBall 0 1) hM
    (Metric.mem_closedBall_self zero_le_one) hx
  simpa [sub_zero, Nat.factorial] using hbound

end MvTaylor

end Papers.arxiv_2012_08701
