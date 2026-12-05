/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06782.LeastSquares

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Gaussian Quadratic-Form Identities and Least-Squares Growth Bounds

Formalization of the multivariate Gaussian least-squares regression growth bound discussed in
Section 1.1 of Chen–Na–Kolar (arXiv:2006.06782v4): the Tracy–Sultan fourth-order expectation
identity for `TauCeti.Probability.multivariateGaussian`, exact and spectral-bounded variance
formulas for noiseless Gaussian least-squares regression showing `SatisfiesGrowthCondition` with
`δ > 1`, and the $\Sigma^{-1}$-weighted gradient norm expectation identity.

## Main declarations

- `integral_quadForm_mul_quadForm_multivariateGaussian`
- `gaussian_lsr_expected_grad_eq`
- `gaussian_lsr_variance_eq`
- `gaussian_lsr_variance_le`
- `satisfiesGrowthCondition_gaussian_lsr`
- `integral_invSigma_quadForm_lsrGrad`

## Source correspondence

Read against `main.tex` (arXiv:2006.06782v4):
- Section 1.1 (`Definition 1.1` and Gaussian least-squares regression):
  `integral_quadForm_mul_quadForm_multivariateGaussian`, `gaussian_lsr_expected_grad_eq`,
  `gaussian_lsr_variance_eq`, `gaussian_lsr_variance_le`, `satisfiesGrowthCondition_gaussian_lsr`,
  `integral_invSigma_quadForm_lsrGrad`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2006_06782

section AppendixG

private lemma integrable_coord_prod4_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j k l : ι) :
    Integrable (fun a : EuclideanSpace ℝ ι ↦ a i * a j * a k * a l) (multivariateGaussian 0 S) := by
  have h := ProbabilityTheory.IsGaussian.integrable_prod_clm (multivariateGaussian 0 S)
    (Finset.univ : Finset (Fin 4))
    ![EuclideanSpace.proj i, EuclideanSpace.proj j, EuclideanSpace.proj k, EuclideanSpace.proj l] 0
  simpa [Fin.prod_univ_four] using h

private lemma integrable_coord_prod2_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun a : EuclideanSpace ℝ ι ↦ a i * a j) (multivariateGaussian 0 S) := by
  have h := ProbabilityTheory.IsGaussian.integrable_prod_clm (multivariateGaussian 0 S)
    (Finset.univ : Finset (Fin 2)) ![EuclideanSpace.proj i, EuclideanSpace.proj j] 0
  simpa [Fin.prod_univ_two] using h

private lemma integrable_lsrStochGrad_norm_sq_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    Integrable (fun a : EuclideanSpace ℝ ι ↦ ‖⟪a, u⟫ • a‖ ^ 2) (multivariateGaussian 0 S) := by
  have heq : (fun a : EuclideanSpace ℝ ι ↦ ‖⟪a, u⟫ • a‖ ^ 2) =
      fun a : EuclideanSpace ℝ ι ↦
        ∑ i : ι, ∑ j : ι, ∑ k : ι, (u i * u j) * (a i * a j * a k * a k) := by
    ext a
    have hin : ⟪a, u⟫ = ∑ i : ι, u i * a i := by simp [PiLp.inner_apply]
    have hnorm : ‖a‖ ^ 2 = ∑ k : ι, a k * a k := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [sq]
    have hsq : (∑ i : ι, u i * a i) ^ 2 =
        ∑ i : ι, ∑ j : ι, (u i * a i) * (u j * a j) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hin, hnorm, hsq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦
      (integrable_coord_prod4_multivariateGaussian S i j k k).const_mul _

/-- **Tracy–Sultan fourth-order Gaussian quadratic-form expectation** (`main.tex` line 1795):
for any matrix `A`, symmetric matrix `B` (`B.IsSymm`), and positive-semidefinite covariance `S`
(`S.PosSemidef`),
`∫ a, (a ⬝ᵥ A *ᵥ a) * (a ⬝ᵥ B *ᵥ a) ∂N(0, S) = tr(A * S) * tr(B * S) + 2 * tr(A * S * B * S)`.
-/
theorem integral_quadForm_mul_quadForm_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B S : Matrix ι ι ℝ} (hB : B.IsSymm) (hS : S.PosSemidef) :
    ∫ a : EuclideanSpace ℝ ι,
        (a.ofLp ⬝ᵥ A.mulVec a.ofLp) * (a.ofLp ⬝ᵥ B.mulVec a.ofLp)
        ∂multivariateGaussian 0 S =
      (A * S).trace * (B * S).trace + 2 * (A * S * B * S).trace := by
  have hSsym : S.IsSymm := Matrix.isHermitian_iff_isSymm.1 hS.isHermitian
  have hdot : ∀ (M : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι),
      a.ofLp ⬝ᵥ M.mulVec a.ofLp = ∑ i : ι, ∑ j : ι, M i j * a i * a j := fun M a ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hexpand : (fun a : EuclideanSpace ℝ ι ↦
      (a.ofLp ⬝ᵥ A.mulVec a.ofLp) * (a.ofLp ⬝ᵥ B.mulVec a.ofLp)) =
      fun a : EuclideanSpace ℝ ι ↦
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (A i j * B k l) * (a i * a j * a k * a l) := by
    ext a
    rw [hdot A a, hdot B a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexpand]
  have hint1 : ∀ i : ι, Integrable (fun a : EuclideanSpace ℝ ι ↦
      ∑ j : ι, ∑ k : ι, ∑ l : ι, (A i j * B k l) * (a i * a j * a k * a l))
      (multivariateGaussian 0 S) := fun i ↦
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦
        (integrable_coord_prod4_multivariateGaussian S i j k l).const_mul _
  have hint2 : ∀ i j : ι, Integrable (fun a : EuclideanSpace ℝ ι ↦
      ∑ k : ι, ∑ l : ι, (A i j * B k l) * (a i * a j * a k * a l))
      (multivariateGaussian 0 S) := fun i j ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (integrable_coord_prod4_multivariateGaussian S i j k l).const_mul _
  have hint3 : ∀ i j k : ι, Integrable (fun a : EuclideanSpace ℝ ι ↦
      ∑ l : ι, (A i j * B k l) * (a i * a j * a k * a l))
      (multivariateGaussian 0 S) := fun i j k ↦
    integrable_finsetSum _ fun l _ ↦
      (integrable_coord_prod4_multivariateGaussian S i j k l).const_mul _
  rw [integral_finsetSum _ fun i _ ↦ hint1 i]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint2 _ j]
  simp_rw [integral_finsetSum _ fun k _ ↦ hint3 _ _ k]
  simp_rw [integral_finsetSum _ fun l _ ↦
    (integrable_coord_prod4_multivariateGaussian S _ _ _ l).const_mul _]
  simp_rw [integral_const_mul,
    TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hS]
  have ht1 : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (A i j * B k l) * (S i j * S k l) =
      (A * S).trace * (B * S).trace := by
    have htr : ∀ (M : Matrix ι ι ℝ), (M * S).trace = ∑ i : ι, ∑ j : ι, M i j * S i j := fun M ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hSsym.apply j i]
    rw [htr A, htr B, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have htr4 : (A * S * B * S).trace =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, A i j * S j k * B k l * S l i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => enter [2, l]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  have ht2 : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (A i j * B k l) * (S i k * S j l) =
      (A * S * B * S).trace := by
    rw [htr4]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hB.apply k l, hSsym.apply i k]
    ring
  have ht3 : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (A i j * B k l) * (S i l * S j k) =
      (A * S * B * S).trace := by
    rw [htr4]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hSsym.apply i l]
    ring
  simp_rw [mul_add, Finset.sum_add_distrib, ht1, ht2, ht3]
  ring

private lemma trace_vecMulVec_mul {ι : Type*} [Fintype ι]
    (u : ι → ℝ) {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (Matrix.vecMulVec u u * M).trace = u ⬝ᵥ M.mulVec u := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM.apply j i]
  ring

private lemma quadForm_vecMulVec {ι : Type*} [Fintype ι] (u a : ι → ℝ) :
    a ⬝ᵥ (Matrix.vecMulVec u u).mulVec a = (a ⬝ᵥ u) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_toEuclideanLin_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ M.mulVec u.ofLp = ⟪u, M.toEuclideanLin u⟫ := by
  have hmul : (M.toEuclideanLin u).ofLp = M.mulVec u.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M u
  simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← hmul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Expected LSR stochastic gradient under `a ~ N(0, S)` equals `S.toEuclideanLin u`. -/
theorem gaussian_lsr_expected_grad_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (u : EuclideanSpace ℝ ι) :
    ∫ a : EuclideanSpace ℝ ι, ⟪a, u⟫ • a ∂multivariateGaussian 0 S = S.toEuclideanLin u := by
  have hint : Integrable (fun a : EuclideanSpace ℝ ι ↦ ⟪a, u⟫ • a)
      (multivariateGaussian 0 S) := by
    have heq : (fun a : EuclideanSpace ℝ ι ↦ ⟪a, u⟫ • a) =
        fun a : EuclideanSpace ℝ ι ↦
          ∑ i : ι, (∑ j : ι, u j * (a j * a i)) • EuclideanSpace.single i (1 : ℝ) := by
      ext a k
      simp [PiLp.inner_apply, Pi.single_apply, Finset.sum_mul, mul_assoc]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦
      (integrable_finsetSum _ fun j _ ↦
        (integrable_coord_prod2_multivariateGaussian S j i).const_mul _).smul_const _
  ext k
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint
  have hproj_lhs : (EuclideanSpace.proj (𝕜 := ℝ) k)
      (∫ a : EuclideanSpace ℝ ι, ⟪a, u⟫ • a ∂multivariateGaussian 0 S) =
      (∫ a : EuclideanSpace ℝ ι, ⟪a, u⟫ • a ∂multivariateGaussian 0 S) k := rfl
  rw [← hproj_lhs, ← hproj]
  have hcoord : (fun a : EuclideanSpace ℝ ι ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) (⟪a, u⟫ • a)) =
      fun a : EuclideanSpace ℝ ι ↦ ∑ j : ι, u j * (a j * a k) := by
    ext a
    simp [PiLp.inner_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [hcoord, integral_finsetSum _ fun j _ ↦
    (integrable_coord_prod2_multivariateGaussian S j k).const_mul _]
  have hcov : ∀ j : ι, ∫ a : EuclideanSpace ℝ ι, a j * a k ∂multivariateGaussian 0 S = S k j := by
    intro j
    have hm (p : ι) : ∫ a : EuclideanSpace ℝ ι, a p ∂multivariateGaussian 0 S = 0 := by
      simp [TauCeti.Probability.integral_eval_multivariateGaussian]
    have hc : ∫ a : EuclideanSpace ℝ ι, a j * a k ∂multivariateGaussian 0 S = S j k := by
      simpa [covariance, hm j, hm k] using
        covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS j k
    have hSsym : S.IsSymm := Matrix.isHermitian_iff_isSymm.1 hS.isHermitian
    rw [hc, hSsym.apply j k]
  simp_rw [integral_const_mul, hcov]
  have hmul : (S.toEuclideanLin u).ofLp = S.mulVec u.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S u
  change ∑ j : ι, u.ofLp j * S k j = (S.toEuclideanLin u).ofLp k
  rw [hmul, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Exact variance equality for Gaussian LSR** (`main.tex` lines 1800–1802):
for `a ~ N(0, S)` (`S.PosSemidef`) and `u = x - x_star`,
`∫ a, ‖⟪a, u⟫ • a - S.toEuclideanLin u‖ ^ 2 ∂N(0, S)` equals both
`tr(u uᵀ * S) * tr(S) + 2 * tr(u uᵀ * S * S) - ‖S.toEuclideanLin u‖ ^ 2` and
`(u ⬝ᵥ S *ᵥ u) * tr(S) + ‖S.toEuclideanLin u‖ ^ 2`. -/
theorem gaussian_lsr_variance_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x x_star : EuclideanSpace ℝ ι) :
    let u := x - x_star
    ∫ a : EuclideanSpace ℝ ι, ‖⟪a, u⟫ • a - S.toEuclideanLin u‖ ^ 2
        ∂multivariateGaussian 0 S =
      (Matrix.vecMulVec u.ofLp u.ofLp * S).trace * S.trace +
          2 * (Matrix.vecMulVec u.ofLp u.ofLp * (S * S)).trace -
        ‖S.toEuclideanLin u‖ ^ 2 ∧
      ∫ a : EuclideanSpace ℝ ι, ‖⟪a, u⟫ • a - S.toEuclideanLin u‖ ^ 2
          ∂multivariateGaussian 0 S =
        (u.ofLp ⬝ᵥ S.mulVec u.ofLp) * S.trace + ‖S.toEuclideanLin u‖ ^ 2 := by
  dsimp only
  set u := x - x_star
  let X : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun a ↦ ⟪a, u⟫ • a
  have hXmeas : AEStronglyMeasurable X (multivariateGaussian 0 S) := by fun_prop
  have hXsq_eq : (fun a : EuclideanSpace ℝ ι ↦ ‖X a‖ ^ 2) =
      fun a : EuclideanSpace ℝ ι ↦
        (a.ofLp ⬝ᵥ (Matrix.vecMulVec u.ofLp u.ofLp).mulVec a.ofLp) *
          (a.ofLp ⬝ᵥ (1 : Matrix ι ι ℝ).mulVec a.ofLp) := by
    ext a
    have hin : ⟪a, u⟫ = a.ofLp ⬝ᵥ u.ofLp := by
      simp [dotProduct, PiLp.inner_apply, mul_comm]
    have hnorm : ‖a‖ ^ 2 = a.ofLp ⬝ᵥ (1 : Matrix ι ι ℝ).mulVec a.ofLp := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [dotProduct, sq]
    rw [show ‖X a‖ ^ 2 = ⟪a, u⟫ ^ 2 * ‖a‖ ^ 2 by
      simp [X, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], hin, hnorm, quadForm_vecMulVec]
  have hXsq_int : Integrable (fun a : EuclideanSpace ℝ ι ↦ ‖X a‖ ^ 2)
      (multivariateGaussian 0 S) :=
    integrable_lsrStochGrad_norm_sq_multivariateGaussian S u
  obtain ⟨_, _, hvar⟩ := integral_norm_sub_integral_sq hXmeas hXsq_int
  rw [gaussian_lsr_expected_grad_eq hS u] at hvar
  rw [hXsq_eq] at hvar
  have hts := integral_quadForm_mul_quadForm_multivariateGaussian
    (A := Matrix.vecMulVec u.ofLp u.ofLp) (B := (1 : Matrix ι ι ℝ))
    Matrix.isSymm_one hS
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc] at hts
  rw [hts] at hvar
  have hSsym : S.IsSymm := Matrix.isHermitian_iff_isSymm.1 hS.isHermitian
  have hS2sym : (S * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, hSsym.eq]
  have hnorm_lin : ‖S.toEuclideanLin u‖ ^ 2 = u.ofLp ⬝ᵥ (S * S).mulVec u.ofLp := by
    rw [← real_inner_self_eq_norm_sq, dotProduct_toEuclideanLin_eq]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, hSsym.eq] using
      S.inner_toEuclideanLin_toEuclideanLin 1 u
  have htr1 : (Matrix.vecMulVec u.ofLp u.ofLp * S).trace = u.ofLp ⬝ᵥ S.mulVec u.ofLp :=
    trace_vecMulVec_mul u.ofLp hSsym
  have htr2 : (Matrix.vecMulVec u.ofLp u.ofLp * (S * S)).trace = ‖S.toEuclideanLin u‖ ^ 2 := by
    rw [hnorm_lin]
    exact trace_vecMulVec_mul u.ofLp hS2sym
  refine ⟨hvar, ?_⟩
  rw [hvar, htr1, htr2]
  ring

/-- **Gaussian LSR growth bound (`\label{eq:GC-SGD}`, `main.tex` line 1803)**:
for `0 < d`, `S.PosDef` with `m * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp ≤ L * ‖u‖ ^ 2` (`0 < m`),
we have `m ≤ L` and `∫ a, ‖⟪a, x - x_star⟫ • a - S.toEuclideanLin (x - x_star)‖ ^ 2 ∂N(0, S) ≤
(d * L / m + 1) * ‖S.toEuclideanLin (x - x_star)‖ ^ 2`. -/
theorem gaussian_lsr_variance_le {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {m L : ℝ} (hm : 0 < m)
    (hlb : ∀ u : EuclideanSpace ℝ (Fin d), m * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp)
    (hub : ∀ u : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ S.mulVec u.ofLp ≤ L * ‖u‖ ^ 2)
    (x x_star : EuclideanSpace ℝ (Fin d)) :
    m ≤ L ∧
      ∫ a : EuclideanSpace ℝ (Fin d),
          ‖⟪a, x - x_star⟫ • a - S.toEuclideanLin (x - x_star)‖ ^ 2
          ∂multivariateGaussian 0 S ≤
        ((d : ℝ) * L / m + 1) * ‖S.toEuclideanLin (x - x_star)‖ ^ 2 := by
  have hmL : m ≤ L := by
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have h1 := hlb e₀
    have h2 := hub e₀
    rw [he₀, one_pow, mul_one] at h1 h2
    linarith
  have htr_le : S.trace ≤ (d : ℝ) * L := by
    have hdiag : ∀ i : Fin d, S i i ≤ L := fun i ↦ by
      let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
      have hei_norm : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
      have hei_quad : ei.ofLp ⬝ᵥ S.mulVec ei.ofLp = S i i := by
        simp [ei, dotProduct, Matrix.mulVec, PiLp.single_apply]
      have h2 := hub ei
      rw [hei_norm, one_pow, mul_one, hei_quad] at h2
      exact h2
    calc
      S.trace = ∑ i : Fin d, S i i := rfl
      _ ≤ ∑ _i : Fin d, L := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (d : ℝ) * L := by simp [Finset.sum_const, nsmul_eq_mul]
  have hquad_le : ∀ u : EuclideanSpace ℝ (Fin d),
      u.ofLp ⬝ᵥ S.mulVec u.ofLp ≤ (1 / m) * ‖S.toEuclideanLin u‖ ^ 2 := fun u ↦ by
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    have hquad_diag : u.ofLp ⬝ᵥ S.mulVec u.ofLp =
        ∑ k : Fin (Fintype.card (Fin d)),
          hS.isHermitian.eigenvalues₀ k * ‖b.repr u k‖ ^ 2 := by
      rw [dotProduct_toEuclideanLin_eq, real_inner_comm]
      simpa only [RCLike.re_to_real, Matrix.IsHermitian.eigenvalues₀] using
        hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace u
    have hnorm_diag : ‖S.toEuclideanLin u‖ ^ 2 =
        ∑ k : Fin (Fintype.card (Fin d)),
          (hS.isHermitian.eigenvalues₀ k) ^ 2 * ‖b.repr u k‖ ^ 2 := by
      have h := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis S.toEuclideanLin b
        (hT.apply_eigenvectorBasis finrank_euclideanSpace) u
      simpa only [RCLike.norm_ofReal, sq_abs, Matrix.IsHermitian.eigenvalues₀] using h
    have heig_ge : ∀ k : Fin (Fintype.card (Fin d)), m ≤ hS.isHermitian.eigenvalues₀ k :=
      fun k ↦ by
        have hunit : ‖b k‖ = 1 := b.orthonormal.1 k
        have heig : S.toEuclideanLin (b k) = hS.isHermitian.eigenvalues₀ k • b k :=
          hT.apply_eigenvectorBasis finrank_euclideanSpace k
        have hlbk := hlb (b k)
        rw [dotProduct_toEuclideanLin_eq, heig, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hunit, one_pow, mul_one, mul_one] at hlbk
        exact hlbk
    have hmul : m * (u.ofLp ⬝ᵥ S.mulVec u.ofLp) ≤ ‖S.toEuclideanLin u‖ ^ 2 := by
      rw [hquad_diag, Finset.mul_sum, hnorm_diag]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := heig_ge k
      have hk_nn : 0 ≤ hS.isHermitian.eigenvalues₀ k := hm.le.trans hk
      have hc_nn : 0 ≤ ‖b.repr u k‖ ^ 2 := sq_nonneg _
      calc
        m * (hS.isHermitian.eigenvalues₀ k * ‖b.repr u k‖ ^ 2)
          = (m * hS.isHermitian.eigenvalues₀ k) * ‖b.repr u k‖ ^ 2 := by ring
        _ ≤ (hS.isHermitian.eigenvalues₀ k * hS.isHermitian.eigenvalues₀ k) *
              ‖b.repr u k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hk_nn) hc_nn
        _ = (hS.isHermitian.eigenvalues₀ k) ^ 2 * ‖b.repr u k‖ ^ 2 := by ring
    have hdiv := mul_le_mul_of_nonneg_left hmul (one_div_nonneg.2 hm.le)
    rwa [← mul_assoc, one_div_mul_cancel hm.ne', one_mul] at hdiv
  set u := x - x_star
  have hvar := (gaussian_lsr_variance_eq hS.posSemidef x x_star).2
  have htr_nn : 0 ≤ S.trace := hS.posSemidef.trace_nonneg
  have h1 : (u.ofLp ⬝ᵥ S.mulVec u.ofLp) * S.trace ≤
      ((1 / m) * ‖S.toEuclideanLin u‖ ^ 2) * ((d : ℝ) * L) :=
    mul_le_mul (hquad_le u) htr_le htr_nn (by positivity)
  refine ⟨hmL, ?_⟩
  rw [hvar]
  have halg : ((1 / m) * ‖S.toEuclideanLin u‖ ^ 2) * ((d : ℝ) * L) + ‖S.toEuclideanLin u‖ ^ 2 =
      ((d : ℝ) * L / m + 1) * ‖S.toEuclideanLin u‖ ^ 2 := by
    field_simp [hm.ne']
  linarith

/-- Gaussian least-squares regression satisfies `SatisfiesGrowthCondition` with
`δ = d * L / m + 1` and `σ_sq = 0`. -/
theorem satisfiesGrowthCondition_gaussian_lsr {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {m L : ℝ} (hm : 0 < m)
    (hlb : ∀ u : EuclideanSpace ℝ (Fin d), m * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp)
    (hub : ∀ u : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ S.mulVec u.ofLp ≤ L * ‖u‖ ^ 2)
    (x_star : EuclideanSpace ℝ (Fin d)) :
    SatisfiesGrowthCondition (multivariateGaussian 0 S)
      (fun x ↦ S.toEuclideanLin (x - x_star))
      (fun x a ↦ ⟪a, x - x_star⟫ • a - S.toEuclideanLin (x - x_star))
      ((d : ℝ) * L / m + 1) 0 := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hXmeas : AEStronglyMeasurable
        (fun a : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x - x_star⟫ • a)
        (multivariateGaussian 0 S) := by fun_prop
    have hXsq := integrable_lsrStochGrad_norm_sq_multivariateGaussian S (x - x_star)
    simpa [gaussian_lsr_expected_grad_eq hS.posSemidef (x - x_star)] using
      (integral_norm_sub_integral_sq hXmeas hXsq).2.1
  · simpa only [add_zero] using (gaussian_lsr_variance_le hd hS hm hlb hub x x_star).2

/-- **Repaired $\Sigma^{-1}$-weighted norm expectation identity** (`main.tex` line 1808):
for `S.PosDef` on `Fin d`,
`∫ a, (((a ⬝ᵥ u) • a) ⬝ᵥ S⁻¹ *ᵥ ((a ⬝ᵥ u) • a)) ∂N(0, S) = (d + 2) * ((S *ᵥ u) ⬝ᵥ S⁻¹ *ᵥ (S *ᵥ u))`.
-/
theorem integral_invSigma_quadForm_lsrGrad {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ a : EuclideanSpace ℝ (Fin d),
        (((a.ofLp ⬝ᵥ u.ofLp) • a.ofLp) ⬝ᵥ S⁻¹.mulVec ((a.ofLp ⬝ᵥ u.ofLp) • a.ofLp))
        ∂multivariateGaussian 0 S =
      ((d : ℝ) + 2) * ((S.mulVec u.ofLp) ⬝ᵥ S⁻¹.mulVec (S.mulVec u.ofLp)) := by
  have heq : (fun a : EuclideanSpace ℝ (Fin d) ↦
      (((a.ofLp ⬝ᵥ u.ofLp) • a.ofLp) ⬝ᵥ S⁻¹.mulVec ((a.ofLp ⬝ᵥ u.ofLp) • a.ofLp))) =
      fun a : EuclideanSpace ℝ (Fin d) ↦
        (a.ofLp ⬝ᵥ (Matrix.vecMulVec u.ofLp u.ofLp).mulVec a.ofLp) *
          (a.ofLp ⬝ᵥ S⁻¹.mulVec a.ofLp) := by
    ext a
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      quadForm_vecMulVec]
    ring
  rw [heq]
  have hSinv_sym : S⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.1 hS.inv.isHermitian
  have hSsym : S.IsSymm := Matrix.isHermitian_iff_isSymm.1 hS.isHermitian
  rw [integral_quadForm_mul_quadForm_multivariateGaussian hSinv_sym hS.posSemidef]
  have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit
  have hmul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit
  have htr_id : (1 : Matrix (Fin d) (Fin d) ℝ).trace = (d : ℝ) := by
    simp [Matrix.trace]
  have htr_prod : Matrix.vecMulVec u.ofLp u.ofLp * S * S⁻¹ * S =
      Matrix.vecMulVec u.ofLp u.ofLp * S := by
    rw [Matrix.mul_assoc (Matrix.vecMulVec u.ofLp u.ofLp) S S⁻¹, hmul_inv, Matrix.mul_one]
  rw [hinv_mul, htr_id, htr_prod, trace_vecMulVec_mul u.ofLp hSsym]
  have hrhs : (S.mulVec u.ofLp) ⬝ᵥ S⁻¹.mulVec (S.mulVec u.ofLp) = u.ofLp ⬝ᵥ S.mulVec u.ofLp := by
    rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    exact dotProduct_comm (S.mulVec u.ofLp) u.ofLp
  rw [hrhs]
  ring

end AppendixG

end Papers.arxiv_2006_06782

end
