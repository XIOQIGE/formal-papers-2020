module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas O'Leary-Roseberry, Umberto Villa,
   Peng Chen, and Omar Ghattas, "Derivative-Informed Projected Neural Networks for
   High-Dimensional Parametric Maps Governed by PDEs", arXiv:2011.15110 (v1),
   https://arxiv.org/abs/2011.15110. Original paper copyright (c) 2020 Thomas O'Leary-Roseberry,
   Umberto Villa, Peng Chen, and Omar Ghattas, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2011_15110.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Input, Output, and Input-Output Ridge Surrogate Error Bounds

Formalization of Section 2 of O'Leary-Roseberry, Villa, Chen, and Ghattas (`arXiv:2011.15110v1`)
under standard Lean axioms: Ky Fan variational trace bounds, Karhunen-Loève expansion (KLE)
projection optimality and the repaired linear-eigenvalue tail formula, active-subspace (AS)
conditional-expectation error bounds, KLE Lipschitz ridge bounds and spectral domination of AS
over KLE, Proper Orthogonal Decomposition (POD) optimality (Proposition 2.1), combined
input-output ridge error bounds (Proposition 2.2), and an implicit elliptic PDE witness.

## Main declarations

- Ky Fan variational trace bounds:
  `Papers.arxiv_2011_15110.IsOrderedOrthonormalEigenbasis.trace_transpose_mul_le_sum_prefix`,
  `Papers.arxiv_2011_15110.IsOrderedOrthonormalEigenbasis.trace_one_sub_basisPrefix_mul`,
  `Papers.arxiv_2011_15110.IsOrderedOrthonormalEigenbasis.sum_tail_le_trace_one_sub_mul`,
  `Papers.arxiv_2011_15110.IsOrderedOrthonormalEigenbasis.sum_tail_le_trace_sq_one_sub_mul`.
- Section 2.1 KLE optimality, AS bound, KLE Lipschitz bound & spectral domination:
  `Papers.arxiv_2011_15110.integral_norm_toEuclideanLin_sub_mean_sq_multivariateGaussian`,
  `Papers.arxiv_2011_15110.kle_projection_error_eq_tail_sum`,
  `Papers.arxiv_2011_15110.kle_projection_error_isLeast`,
  `Papers.arxiv_2011_15110.kle_projection_error_unconstrained_isLeast`,
  `Papers.arxiv_2011_15110.erratum_kle_eigenvalue_sq_counterexample`,
  `Papers.arxiv_2011_15110.activeSubspace_condExp_error_le`,
  `Papers.arxiv_2011_15110.kle_lipschitz_ridge_error_le`,
  `Papers.arxiv_2011_15110.activeSubspace_eigenvalue_le_lipschitz_sq_mul_cov`,
  `Papers.arxiv_2011_15110.sum_tail_activeSubspace_eigenvalues_le_kle`.
- Section 2.2 & Section 2.3 POD and input-output bounds (Propositions 2.1 & 2.2) + PDE witness:
  `Papers.arxiv_2011_15110.integral_norm_sub_proj_sq_eq_trace_outputCorrelationMatrix`,
  `Papers.arxiv_2011_15110.pod_projection_error_isLeast`,
  `Papers.arxiv_2011_15110.pod_projection_error_eq_tail_sum`,
  `Papers.arxiv_2011_15110.integral_norm_sub_pod_condExpRidge_sq_eq`,
  `Papers.arxiv_2011_15110.posSemidef_outputCorrelationMatrix_sub_condExpRidge`,
  `Papers.arxiv_2011_15110.input_output_ridge_error_bound`,
  `Papers.arxiv_2011_15110.input_output_ridge_error_bound_fullPOD`,
  `Papers.arxiv_2011_15110.input_output_ridge_error_bound_lipschitz`,
  `Papers.arxiv_2011_15110.input_output_kle_pod_error_bound_lipschitz`,
  `Papers.arxiv_2011_15110.pod_condExpRidge_eq_precondProjectedRidgeSurrogate`,
  `Papers.arxiv_2011_15110.exists_implicit_pde_input_output_bound_witness`.

## Source correspondence

- Section 2.1 (`dim_reduced_nn.tex`, lines 387–435): Eq. (2.3),
  `\label{trailing_bound_active_subspace_vs_kle}`.
- Section 2.2, Proposition 2.1 (`\label{POD_bound_proposition}`, lines 483–493).
- Section 2.3, Proposition 2.2 (`\label{prop_input_output_error_bound}`, lines 517–544).

## Formalization Notes

- Section 2.1, Eq. (2.3) (`dim_reduced_nn.tex`, line 389, `arXiv:2011.15110v1`): prints
  $\sum_{i=r+1}^{d_M} c_i^2$ for $\min_{V_r} \mathbb{E}_{m \sim \mathcal{N}(m_0, C)}[\lVert (I -
  V_r V_r^{\mathsf{T}})(m - m_0) \rVert_2^2]$ where $C = \Psi \mathrm{diag}(c) \Psi^{\mathsf{T}}$.
  Because $c_i$ are already the eigenvalues of $C$, the true minimum error is
  $\sum_{i=r+1}^{d_M} c_i$ (`kle_projection_error_isLeast`,
  `kle_projection_error_unconstrained_isLeast`), matching the linear $c_i$ in Eqs. (2.10)–(2.11).
  See `erratum_kle_eigenvalue_sq_counterexample` ($C = \mathrm{diagonal}\,![4, 2] \succ 0$,
  $r = 1$, true minimum $2 \ne 4 = c_1^2$).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_15110

/-! ### 1. Ky Fan Variational Trace Bounds and Loewner Eigenvalue Monotonicity -/

private lemma IsOrderedOrthonormalEigenbasis.orth {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) : Uᵀ * U = 1 :=
  (isOrderedOrthonormalEigenbasis_iff.mp h).1

private lemma IsOrderedOrthonormalEigenbasis.antitone {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) : Antitone lam :=
  (isOrderedOrthonormalEigenbasis_iff.mp h).2.1

private lemma IsOrderedOrthonormalEigenbasis.mul_eq_mul_diagonal {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) : A * U = U * Matrix.diagonal lam :=
  (isOrderedOrthonormalEigenbasis_iff.mp h).2.2

private lemma IsActiveSubspaceEigenbasis.orth_inv {d_M : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (h : IsActiveSubspaceEigenbasis H_GN C V lam) : Vᵀ * C⁻¹ * V = 1 :=
  (isActiveSubspaceEigenbasis_iff.mp h).1

private lemma IsActiveSubspaceEigenbasis.antitone {d_M : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (h : IsActiveSubspaceEigenbasis H_GN C V lam) : Antitone lam :=
  (isActiveSubspaceEigenbasis_iff.mp h).2.1

private lemma IsActiveSubspaceEigenbasis.mul_eq_inv_mul_diagonal {d_M : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (h : IsActiveSubspaceEigenbasis H_GN C V lam) : H_GN * V = C⁻¹ * V * Matrix.diagonal lam :=
  (isActiveSubspaceEigenbasis_iff.mp h).2.2.2

private lemma one_sub_mul_transpose_idem {d r : ℕ} {W : Matrix (Fin d) (Fin r) ℝ}
    (hW : Wᵀ * W = 1) :
    (1 - W * Wᵀ)ᵀ = 1 - W * Wᵀ ∧ (1 - W * Wᵀ) * (1 - W * Wᵀ) = 1 - W * Wᵀ ∧
      (1 - W * Wᵀ)ᵀ * (1 - W * Wᵀ) = 1 - W * Wᵀ := by
  have hsymm : (1 - W * Wᵀ)ᵀ = 1 - W * Wᵀ := by simp [Matrix.transpose_sub, Matrix.transpose_mul]
  have hidem : (1 - W * Wᵀ) * (1 - W * Wᵀ) = 1 - W * Wᵀ := by
    calc
      (1 - W * Wᵀ) * (1 - W * Wᵀ)
        = 1 - W * Wᵀ - W * Wᵀ + W * (Wᵀ * W) * Wᵀ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]; abel
      _ = 1 - W * Wᵀ := by rw [hW, Matrix.mul_one]; abel
  exact ⟨hsymm, hidem, by rw [hsymm, hidem]⟩

private lemma one_sub_toEuclideanLin_apply {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (1 - P).toEuclideanLin v = v - P.toEuclideanLin v := by
  ext k; simp [Matrix.toLpLin_apply]

private lemma isHermitian_of_isOrderedOrthonormalEigenbasis {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) : A.IsHermitian := by
  rw [← h.spectral_decomp, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma trace_eq_sum_of_isOrderedOrthonormalEigenbasis {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) : A.trace = ∑ i : Fin d, lam i := by
  rw [← h.spectral_decomp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.orth, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma trace_basisPrefix_transpose_mul_eq_sum_prefix {d r : ℕ}
    {T U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis T U lam) (hr : r ≤ d) :
    ((basisPrefix U hr)ᵀ * T * basisPrefix U hr).trace =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), lam i := by
  let D_r : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal fun i : Fin d ↦ if i.1 < r then (1 : ℝ) else 0
  calc
    ((basisPrefix U hr)ᵀ * T * basisPrefix U hr).trace
      = (basisPrefix U hr * ((basisPrefix U hr)ᵀ * T)).trace := Matrix.trace_mul_comm _ _
    _ = ((U * D_r * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)).trace := by
        rw [← Matrix.mul_assoc (basisPrefix U hr), basisPrefix_mul_transpose_eq_mul_diagonal U hr,
          h.spectral_decomp]
    _ = (Uᵀ * (U * D_r * (Uᵀ * U) * Matrix.diagonal lam)).trace := by
        rw [show (U * D_r * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) =
          (U * D_r * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
    _ = (D_r * Matrix.diagonal lam).trace := by
        rw [h.orth, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, h.orth,
          Matrix.one_mul]
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), lam i := by
        simp [D_r, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Finset.sum_filter]

private lemma card_filter_lt_eq {d r : ℕ} (hr : r ≤ d) :
    ((Finset.univ.filter (fun i : Fin d ↦ i.1 < r)).card : ℝ) = r := by
  have heq : Finset.univ.filter (fun i : Fin d ↦ i.1 < r) =
      Finset.univ.map ⟨Fin.castLE hr, Fin.castLE_injective hr⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- **Ky Fan prefix-trace upper bound.** For an ordered orthonormal eigenbasis $(U, \lambda)$ of
$T \in \mathbb{R}^{d \times d}$ and any $W \in \mathbb{R}^{d \times r}$ ($r \le d$) with
orthonormal columns $W^{\mathsf{T}} W = I_r$, $\mathrm{tr}(W^{\mathsf{T}} T W)$ is at most the
sum of the $r$ largest eigenvalues $\sum_{i < r} \lambda_i$. -/
theorem IsOrderedOrthonormalEigenbasis.trace_transpose_mul_le_sum_prefix {d r : ℕ}
    {T U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis T U lam) (hr : r ≤ d)
    {W : Matrix (Fin d) (Fin r) ℝ} (hW : Wᵀ * W = 1) :
    (Wᵀ * T * W).trace ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), lam i := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp [Matrix.trace]
  · let Q : Matrix (Fin d) (Fin r) ℝ := Uᵀ * W
    have hQ : Qᵀ * Q = 1 := by
      calc
        Qᵀ * Q = Wᵀ * (U * Uᵀ) * W := by simp only [Q, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [h.mul_transpose_self, Matrix.mul_one, hW]
    let w : Fin d → ℝ := fun i ↦ ∑ j : Fin r, (Q i j) ^ 2
    have htr : (Wᵀ * T * W).trace = ∑ i : Fin d, lam i * w i := by
      have hWTW : Wᵀ * T * W = Qᵀ * (Matrix.diagonal lam * Q) := by
        rw [← h.spectral_decomp]
        simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [hWTW, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hw_nonneg (i : Fin d) : 0 ≤ w i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hw_le_one (i : Fin d) : w i ≤ 1 := by
      let P : Matrix (Fin d) (Fin d) ℝ := 1 - Q * Qᵀ
      have hP := one_sub_mul_transpose_idem hQ
      have hPii_nonneg : 0 ≤ P i i := by
        rw [show P = Pᵀ * P from hP.2.2.symm]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
        exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      have hPii_eq : P i i = 1 - w i := by simp [P, w, Matrix.sub_apply, Matrix.mul_apply, sq]
      linarith
    have hw_sum : ∑ i : Fin d, w i = r := by
      calc
        ∑ i : Fin d, ∑ j : Fin r, (Q i j) ^ 2
          = ∑ j : Fin r, (Qᵀ * Q) j j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ by
                simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
        _ = r := by simp [hQ]
    let μ : ℝ := lam ⟨r - 1, by omega⟩
    let s_lo := Finset.univ.filter (fun i : Fin d ↦ i.1 < r)
    let s_hi := Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < r)
    have hshift : (∑ i : Fin d, lam i * w i) - (∑ i ∈ s_lo, lam i) =
        (∑ i ∈ s_lo, (lam i - μ) * (w i - 1)) + ∑ i ∈ s_hi, (lam i - μ) * w i := by
      have hsplit_w := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin d ↦ i.1 < r) (fun i ↦ (lam i - μ) * w i)).symm
      have hlin_lo : ∑ i ∈ s_lo, (lam i - μ) * (w i - 1) =
          (∑ i ∈ s_lo, (lam i - μ) * w i) - ∑ i ∈ s_lo, (lam i - μ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hexp_w : ∑ i : Fin d, (lam i - μ) * w i = (∑ i : Fin d, lam i * w i) - μ * r := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum]
      have hexp_lo : ∑ i ∈ s_lo, (lam i - μ) = (∑ i ∈ s_lo, lam i) - μ * r := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_lt_eq hr, mul_comm]
      linarith [hsplit_w, hlin_lo, hexp_w, hexp_lo]
    have hlo : ∑ i ∈ s_lo, (lam i - μ) * (w i - 1) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (h.antitone (Fin.mk_le_mk.mpr
          (by have := (Finset.mem_filter.mp hi).2; omega))))
        (sub_nonpos.mpr (hw_le_one i))
    have hhi : ∑ i ∈ s_hi, (lam i - μ) * w i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (h.antitone (Fin.mk_le_mk.mpr
          (by have := (Finset.mem_filter.mp hi).2; omega))))
        (hw_nonneg i)
    rw [htr]; linarith

/-- Exact residual trace identity for the rank-$r$ spectral prefix `basisPrefix U hr`. -/
theorem IsOrderedOrthonormalEigenbasis.trace_one_sub_basisPrefix_mul {d r : ℕ}
    {T U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis T U lam) (hr : r ≤ d) :
    ((1 - basisPrefix U hr * (basisPrefix U hr)ᵀ) * T).trace =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), lam i := by
  let U_r := basisPrefix U hr
  have hsplit : ∑ i : Fin d, lam i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), lam i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), lam i := by
    simpa [not_lt] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < r) lam).symm
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc U_r,
    Matrix.trace_mul_comm U_r (U_rᵀ * T), trace_eq_sum_of_isOrderedOrthonormalEigenbasis h,
    trace_basisPrefix_transpose_mul_eq_sum_prefix h hr]
  linarith

/-- **Ky Fan tail-trace lower bound (orthonormal basis).** For any $W \in \mathbb{R}^{d \times r}$
with $W^{\mathsf{T}} W = I_r$, $\mathrm{tr}((I_d - W W^{\mathsf{T}}) T) \ge \sum_{i \ge r}
\lambda_i$. -/
theorem IsOrderedOrthonormalEigenbasis.sum_tail_le_trace_one_sub_mul {d r : ℕ}
    {T U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis T U lam) (hr : r ≤ d)
    {W : Matrix (Fin d) (Fin r) ℝ} (hW : Wᵀ * W = 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), lam i ≤
      ((1 - W * Wᵀ) * T).trace := by
  have hsplit : ∑ i : Fin d, lam i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), lam i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), lam i := by
    simpa [not_lt] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < r) lam).symm
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc W,
    Matrix.trace_mul_comm W (Wᵀ * T), trace_eq_sum_of_isOrderedOrthonormalEigenbasis h]
  linarith [h.trace_transpose_mul_le_sum_prefix hr hW]

private lemma eigenvalues_unique_of_isOrderedOrthonormalEigenbasis {d : ℕ}
    {A U₁ U₂ : Matrix (Fin d) (Fin d) ℝ} {lam₁ lam₂ : Fin d → ℝ}
    (h₁ : IsOrderedOrthonormalEigenbasis A U₁ lam₁)
    (h₂ : IsOrderedOrthonormalEigenbasis A U₂ lam₂) :
    lam₁ = lam₂ := by
  have hpref_eq (r : ℕ) (hr : r ≤ d) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < r), lam₁ j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < r), lam₂ j := by
    refine le_antisymm ?_ ?_
    · rw [← trace_basisPrefix_transpose_mul_eq_sum_prefix h₁ hr]
      exact h₂.trace_transpose_mul_le_sum_prefix hr (transpose_basisPrefix_mul_self h₁.orth hr)
    · rw [← trace_basisPrefix_transpose_mul_eq_sum_prefix h₂ hr]
      exact h₁.trace_transpose_mul_le_sum_prefix hr (transpose_basisPrefix_mul_self h₂.orth hr)
  funext i
  have hset : Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hi_not : i ∉ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1) := by simp
  have h1 := hpref_eq i.1 (Nat.le_of_lt i.isLt)
  have h2 := hpref_eq (i.1 + 1) i.isLt
  rw [hset, Finset.sum_insert hi_not, Finset.sum_insert hi_not] at h2
  linarith

private lemma eigenvalues_eq_eigenvalues₀_of_isOrderedOrthonormalEigenbasis {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) (hA : A.IsHermitian) (i : Fin d) :
    lam i = hA.eigenvalues₀ ((finCongr (Fintype.card_fin d)).symm i) := by
  obtain ⟨U₀, hU₀⟩ := exists_isOrderedOrthonormalEigenbasis hA
  exact congr_fun (eigenvalues_unique_of_isOrderedOrthonormalEigenbasis h hU₀) i

private lemma eigenvalues_le_of_posSemidef_sub {d : ℕ}
    {A B U_A U_B : Matrix (Fin d) (Fin d) ℝ} {lam_A lam_B : Fin d → ℝ}
    (hA : IsOrderedOrthonormalEigenbasis A U_A lam_A)
    (hB : IsOrderedOrthonormalEigenbasis B U_B lam_B)
    (hBA : (B - A).PosSemidef) (i : Fin d) :
    lam_A i ≤ lam_B i := by
  have hA_herm : A.IsHermitian := isHermitian_of_isOrderedOrthonormalEigenbasis hA
  have hB' : IsOrderedOrthonormalEigenbasis (A + (B - A)) U_B lam_B := by
    simpa [add_sub_cancel] using hB
  let e : Fin d ≃ Fin (Fintype.card (Fin d)) := (finCongr (Fintype.card_fin d)).symm
  have hd_pos : 0 < Fintype.card (Fin d) := by
    rw [Fintype.card_fin]; exact Nat.zero_lt_of_lt i.isLt
  let j_last : Fin (Fintype.card (Fin d)) := ⟨Fintype.card (Fin d) - 1, Nat.sub_lt hd_pos one_pos⟩
  have hk : ((e i : ℕ) + Fintype.card (Fin d) ≤ (e i : ℕ) + (j_last : ℕ) + 1) := by
    simp only [j_last]; omega
  have hweyl := hA_herm.le_eigenvalues₀_add hBA.isHermitian (i := e i) (j := j_last) (k := e i) hk
  rw [eigenvalues_eq_eigenvalues₀_of_isOrderedOrthonormalEigenbasis hA hA_herm i,
    eigenvalues_eq_eigenvalues₀_of_isOrderedOrthonormalEigenbasis hB'
      (hA_herm.add hBA.isHermitian) i]
  linarith [hBA.eigenvalues₀_nonneg j_last]

private lemma trace_transpose_mul_posSemidef_mul_nonneg {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (Q : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (Qᵀ * (M * Q)).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (Q.col i)
  have hentry : (Qᵀ * (M * Q)) i i = dotProduct (star (Q.col i)) (M *ᵥ Q.col i) := by
    simp [star_trivial, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Matrix.col_apply]
  simpa [Matrix.diag, hentry] using hquad

/-- **Unconstrained Ky Fan quadratic-residual lower bound.** If $T \succeq 0$ has ordered
orthonormal eigenbasis $(U, \lambda)$ and $V_r \in \mathbb{R}^{d \times r}$ ($r \le d$) is an
arbitrary (not necessarily orthonormal) $d \times r$ matrix, then
$\mathrm{tr}((I_d - V_r V_r^{\mathsf{T}})^{\mathsf{T}} (I_d - V_r V_r^{\mathsf{T}}) T) \ge
\sum_{i \ge r} \lambda_i$. -/
theorem IsOrderedOrthonormalEigenbasis.sum_tail_le_trace_sq_one_sub_mul {d r : ℕ}
    {T U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis T U lam) (hT : T.PosSemidef) (hr : r ≤ d)
    (V_r : Matrix (Fin d) (Fin r) ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ r ≤ i.1), lam i ≤
      ((1 - V_r * V_rᵀ)ᵀ * (1 - V_r * V_rᵀ) * T).trace := by
  let S : Matrix (Fin d) (Fin d) ℝ := V_r * V_rᵀ
  have hS_psd : S.PosSemidef := by
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose V_r
  have hS_rank : S.rank ≤ r := (S.rank_le_iff_exists_eq_mul r).mpr ⟨V_r, V_rᵀ, rfl⟩
  obtain ⟨U_S, hU_S⟩ := exists_isOrderedOrthonormalEigenbasis hS_psd.isHermitian
  let mu : Fin d → ℝ := fun i ↦
    hS_psd.isHermitian.eigenvalues₀ ((finCongr (Fintype.card_fin d)).symm i)
  let W_S := basisPrefix U_S hr
  have hWS_orth : W_Sᵀ * W_S = 1 := transpose_basisPrefix_mul_self hU_S.orth hr
  let d_vec : Fin d → ℝ := fun i ↦ (1 - mu i) ^ 2 - if i.1 < r then 0 else 1
  have hd_nonneg (i : Fin d) : 0 ≤ d_vec i := by
    simp only [d_vec]
    split_ifs with hi
    · simpa using sq_nonneg (1 - mu i)
    · have h0 : mu i = 0 := hS_psd.eigenvalues₀_eq_zero_of_rank_le hS_rank _
        (by simpa using Nat.le_of_not_lt hi)
      rw [h0]; norm_num
  have hdiff : (1 - S) * (1 - S) - (1 - W_S * W_Sᵀ) = U_S * Matrix.diagonal d_vec * U_Sᵀ := by
    have h1_eq : (1 : Matrix (Fin d) (Fin d) ℝ) =
        U_S * Matrix.diagonal (fun _ : Fin d ↦ (1 : ℝ)) * U_Sᵀ := by
      simp [Matrix.diagonal_one, hU_S.mul_transpose_self]
    have h1S_eq : 1 - S = U_S * Matrix.diagonal (fun i ↦ 1 - mu i) * U_Sᵀ := by
      rw [h1_eq, ← hU_S.spectral_decomp, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    have h1S_sq : (1 - S) * (1 - S) =
        U_S * Matrix.diagonal (fun i ↦ (1 - mu i) ^ 2) * U_Sᵀ := by
      calc
        (1 - S) * (1 - S)
          = (U_S * Matrix.diagonal (fun i ↦ 1 - mu i) * (U_Sᵀ * U_S) *
              Matrix.diagonal (fun i ↦ 1 - mu i)) * U_Sᵀ := by
              rw [h1S_eq]; simp only [Matrix.mul_assoc]
        _ = U_S * Matrix.diagonal (fun i ↦ (1 - mu i) ^ 2) * U_Sᵀ := by
            rw [hU_S.orth, Matrix.mul_one]
            simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, sq]
    have h1W_eq : 1 - W_S * W_Sᵀ =
        U_S * Matrix.diagonal (fun i : Fin d ↦ if i.1 < r then (0 : ℝ) else 1) * U_Sᵀ := by
      rw [h1_eq, show W_S * W_Sᵀ =
          U_S * Matrix.diagonal (fun i : Fin d ↦ if i.1 < r then (1 : ℝ) else 0) * U_Sᵀ from
          basisPrefix_mul_transpose_eq_mul_diagonal U_S hr,
        ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      congr 3; funext i; split_ifs <;> ring
    rw [h1S_sq, h1W_eq, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have htr_diff_nonneg : 0 ≤ (((1 - S) * (1 - S) - (1 - W_S * W_Sᵀ)) * T).trace := by
    rw [hdiff, show U_S * Matrix.diagonal d_vec * U_Sᵀ * T =
        U_S * (Matrix.diagonal d_vec * U_Sᵀ * T) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm U_S, show Matrix.diagonal d_vec * U_Sᵀ * T * U_S =
        Matrix.diagonal d_vec * (U_Sᵀ * (T * U_S)) by simp only [Matrix.mul_assoc],
      Matrix.trace]
    simp only [Matrix.diag, Matrix.diagonal_mul]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd_nonneg i) ?_
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 (U_S.col i)
    have hentry : (U_Sᵀ * (T * U_S)) i i = dotProduct (star (U_S.col i)) (T *ᵥ U_S.col i) := by
      simp [star_trivial, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Matrix.col_apply]
    rwa [hentry]
  have h1S_symm : (1 - S)ᵀ = 1 - S := by simp [S, Matrix.transpose_sub, Matrix.transpose_mul]
  rw [h1S_symm]
  rw [Matrix.sub_mul, Matrix.trace_sub] at htr_diff_nonneg
  linarith [h.sum_tail_le_trace_one_sub_mul hr hWS_orth, htr_diff_nonneg]

/-! ### 2. Section 2.1: KLE Optimal Projection Error and Eq. (2.3) Discrepancy Repair -/

/-- Exact Gaussian quadratic-moment identity: for $\nu = \mathcal{N}(m_0, C)$ ($C \succeq 0$) and
any matrix $M \in \mathbb{R}^{d_M \times d_M}$,
$\int \lVert M(m - m_0) \rVert_2^2\, d\nu(m) = \mathrm{tr}(M^{\mathsf{T}} M C)$. -/
theorem integral_norm_toEuclideanLin_sub_mean_sq_multivariateGaussian {d_M : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin d_M)) {C : Matrix (Fin d_M) (Fin d_M) ℝ}
    (hC : C.PosSemidef) (M : Matrix (Fin d_M) (Fin d_M) ℝ) :
    ∫ m, ‖M.toEuclideanLin (m - m₀)‖ ^ 2 ∂(multivariateGaussian m₀ C) =
      (Mᵀ * M * C).trace := by
  set ν := multivariateGaussian m₀ C
  have hmem : MemLp id 2 ν := IsGaussian.memLp_id ν 2 (by norm_num)
  have hmean : ∫ y, y ∂ν = m₀ := integral_id_multivariateGaussian
  have hcov : TauCeti.covMatrix ν = C := TauCeti.Probability.covMatrix_multivariateGaussian m₀ hC
  have hnorm_inner (v : EuclideanSpace ℝ (Fin d_M)) :
      ‖M.toEuclideanLin v‖ ^ 2 = ⟪(Mᵀ * M).toEuclideanLin v, v⟫ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, sq]
    calc
      ∑ k : Fin d_M, (∑ i : Fin d_M, M k i * v.ofLp i) * ∑ j : Fin d_M, M k j * v.ofLp j
        = ∑ i : Fin d_M, ∑ j : Fin d_M, ∑ k : Fin d_M,
            (M k i * v.ofLp i) * (M k j * v.ofLp j) := by
          simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d_M, v.ofLp i *
            ∑ j : Fin d_M, (∑ k : Fin d_M, M k i * M k j) * v.ofLp j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hnorm_inner, ← hmean]
  rw [TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix ν hmem (Mᵀ * M),
    hcov]

/-- Expected squared KLE projection error for the leading $r$ eigenvectors of $C$ equals the
linear tail sum $\sum_{i \ge r} c_i$. -/
theorem kle_projection_error_eq_tail_sum {d_M r : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin d_M)) {C Ψ : Matrix (Fin d_M) (Fin d_M) ℝ} {c : Fin d_M → ℝ}
    (hC : C.PosSemidef) (hΨ : IsOrderedOrthonormalEigenbasis C Ψ c) (hr : r ≤ d_M) :
    let Ψ_r := basisPrefix Ψ hr
    ∫ m, ‖(1 - Ψ_r * Ψ_rᵀ).toEuclideanLin (m - m₀)‖ ^ 2 ∂(multivariateGaussian m₀ C) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.1), c i := by
  dsimp only
  rw [integral_norm_toEuclideanLin_sub_mean_sq_multivariateGaussian m₀ hC,
    (one_sub_mul_transpose_idem (transpose_basisPrefix_mul_self hΨ.orth hr)).2.2]
  exact hΨ.trace_one_sub_basisPrefix_mul hr

/-- **Repaired Eq. (2.3) (orthonormal KLE basis optimality).** Among all $V_r \in
\mathbb{R}^{d_M \times r}$ with orthonormal columns $V_r^{\mathsf{T}} V_r = I_r$, the minimum
expected squared centered projection error under $\mathcal{N}(m_0, C)$ is $\sum_{i \ge r} c_i$,
attained at `basisPrefix Ψ hr`. -/
theorem kle_projection_error_isLeast {d_M r : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin d_M)) {C Ψ : Matrix (Fin d_M) (Fin d_M) ℝ} {c : Fin d_M → ℝ}
    (hC : C.PosSemidef) (hΨ : IsOrderedOrthonormalEigenbasis C Ψ c) (hr : r ≤ d_M) :
    IsLeast
      { E : ℝ | ∃ V_r : Matrix (Fin d_M) (Fin r) ℝ, V_rᵀ * V_r = 1 ∧
        E = ∫ m, ‖(1 - V_r * V_rᵀ).toEuclideanLin (m - m₀)‖ ^ 2 ∂(multivariateGaussian m₀ C) }
      (∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.1), c i) := by
  refine ⟨⟨basisPrefix Ψ hr, transpose_basisPrefix_mul_self hΨ.orth hr,
    (kle_projection_error_eq_tail_sum m₀ hC hΨ hr).symm⟩, ?_⟩
  rintro E ⟨V_r, _hVr, rfl⟩
  rw [integral_norm_toEuclideanLin_sub_mean_sq_multivariateGaussian m₀ hC]
  exact hΨ.sum_tail_le_trace_sq_one_sub_mul hC hr V_r

/-- **Repaired Eq. (2.3) (unconstrained KLE basis optimality).** Over all unconstrained matrices
$V_r \in \mathbb{R}^{d_M \times r}$, the minimum expected squared centered projection error
$\mathbb{E}_{m \sim \mathcal{N}(m_0, C)}[\lVert (I - V_r V_r^{\mathsf{T}})(m - m_0) \rVert_2^2]$
is $\sum_{i \ge r} c_i$, attained at `basisPrefix Ψ hr`. -/
theorem kle_projection_error_unconstrained_isLeast {d_M r : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin d_M)) {C Ψ : Matrix (Fin d_M) (Fin d_M) ℝ} {c : Fin d_M → ℝ}
    (hC : C.PosSemidef) (hΨ : IsOrderedOrthonormalEigenbasis C Ψ c) (hr : r ≤ d_M) :
    IsLeast
      { E : ℝ | ∃ V_r : Matrix (Fin d_M) (Fin r) ℝ,
        E = ∫ m, ‖(1 - V_r * V_rᵀ).toEuclideanLin (m - m₀)‖ ^ 2 ∂(multivariateGaussian m₀ C) }
      (∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.1), c i) := by
  refine ⟨⟨basisPrefix Ψ hr, (kle_projection_error_eq_tail_sum m₀ hC hΨ hr).symm⟩, ?_⟩
  rintro E ⟨V_r, rfl⟩
  rw [integral_norm_toEuclideanLin_sub_mean_sq_multivariateGaussian m₀ hC]
  exact hΨ.sum_tail_le_trace_sq_one_sub_mul hC hr V_r

private lemma antitone_vec2 {a b : ℝ} (hab : b ≤ a) : Antitone ![a, b] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- **Counterexample to the squared-eigenvalue expression $\sum_{i > r} c_i^2$ in Eq. (2.3).**
For $d_M = 2$, $r = 1$, $m_0 = 0$, and $C = \mathrm{diagonal}\,![4, 2] \succ 0$, $(I_2, ![4, 2])$
is an ordered orthonormal eigenbasis of $C$ and the minimum expected squared projection error
(both orthonormal and unconstrained) equals $c_1 = 2$, whereas $\sum_{i \ge 1} c_i^2 = 4 \ne 2$. -/
theorem erratum_kle_eigenvalue_sq_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 2]
    let c : Fin 2 → ℝ := ![4, 2]
    let m₀ : EuclideanSpace ℝ (Fin 2) := 0
    C.PosDef ∧ IsOrderedOrthonormalEigenbasis C 1 c ∧
      IsLeast
        { E : ℝ | ∃ V_r : Matrix (Fin 2) (Fin 1) ℝ, V_rᵀ * V_r = 1 ∧
          E = ∫ m, ‖(1 - V_r * V_rᵀ).toEuclideanLin (m - m₀)‖ ^ 2 ∂(multivariateGaussian m₀ C) }
        2 ∧
      IsLeast
        { E : ℝ | ∃ V_r : Matrix (Fin 2) (Fin 1) ℝ,
          E = ∫ m, ‖(1 - V_r * V_rᵀ).toEuclideanLin (m - m₀)‖ ^ 2 ∂(multivariateGaussian m₀ C) }
        2 ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1), (c i) ^ 2) = 4 ∧
      ¬ IsLeast
        { E : ℝ | ∃ V_r : Matrix (Fin 2) (Fin 1) ℝ,
          E = ∫ m, ‖(1 - V_r * V_rᵀ).toEuclideanLin (m - m₀)‖ ^ 2 ∂(multivariateGaussian m₀ C) }
        (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1), (c i) ^ 2) := by
  dsimp only
  let c : Fin 2 → ℝ := ![4, 2]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal c
  have hC : C.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [c]
  have hΨ : IsOrderedOrthonormalEigenbasis C 1 c :=
    isOrderedOrthonormalEigenbasis_iff.mpr ⟨by simp, antitone_vec2 (by norm_num), by simp [C]⟩
  have hsum_lin : (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1), c i) = 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]; norm_num [c]
  have hsum_sq : (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1), (c i) ^ 2) = 4 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]; norm_num [c]
  have hleast_orth := kle_projection_error_isLeast 0 hC.posSemidef hΨ (by decide : 1 ≤ 2)
  have hleast_unc :=
    kle_projection_error_unconstrained_isLeast 0 hC.posSemidef hΨ (by decide : 1 ≤ 2)
  rw [hsum_lin] at hleast_orth hleast_unc
  refine ⟨hC, hΨ, hleast_orth, hleast_unc, hsum_sq, ?_⟩
  rw [hsum_sq]; intro h4
  have heq : (2 : ℝ) = 4 := hleast_unc.unique h4
  norm_num at heq

/-! ### 3. Section 2.1: Active Subspace Bound, KLE Ridge Bound, and Spectral Domination -/

/-- **Active-subspace conditional-expectation error bound (Eq. 2.6).** For $\nu =
\mathcal{N}(m_0, C)$ with $C \succ 0$, a $C^1$ map $q \in L^2(\nu)$ with $\lVert Dq \rVert \in
L^2(\nu)$, and an active-subspace generalized eigenbasis $(V, \lambda)$, the $L^2(\nu)$ error of
`condExpRidge` along $P_{r_M} = V_{r_M} V_{r_M}^{\mathsf{T}} C^{-1}$ is bounded by
$\sum_{i \ge r_M} \lambda_i$. -/
theorem activeSubspace_condExp_error_le {d_M d_Q r_M : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C V : Matrix (Fin d_M) (Fin d_M) ℝ}
    {lam : Fin d_M → ℝ} {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosDef) (hq : ContDiff ℝ 1 q)
    (hq_mem : MemLp q 2 (multivariateGaussian m₀ C))
    (hdq_mem : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 (multivariateGaussian m₀ C))
    (hAS : IsActiveSubspaceEigenbasis (gaussNewtonHessian (multivariateGaussian m₀ C) q) C V lam)
    (hr : r_M ≤ d_M) :
    expectedL2ErrorSq (multivariateGaussian m₀ C) q
      (condExpRidge (multivariateGaussian m₀ C)
        (activeSubspaceProjector C (basisPrefix V hr)) q) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r_M ≤ i.1), lam i := by
  rw [expectedL2ErrorSq_def, condExpRidge_def]
  refine (ActiveSubspace.integral_norm_sub_gaussianSubspaceCondExp_sq_le hC.posSemidef
    (hAS.mul_transpose_eq_cov hC) (hAS.isCovOrthogonalProj_activeSubspaceProjector hC hr)
    (hAS.activeSubspaceProjector_mul_col hr) hq hq_mem hdq_mem).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← dotProduct_gaussNewtonHessian_mulVec hq hdq_mem (V.col i), hAS.rayleigh_col i]

private lemma memLp_two_of_lipschitz_multivariateGaussian {d_M d_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C : Matrix (Fin d_M) (Fin d_M) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} {L : ℝ≥0}
    (hq_lip : LipschitzWith L q) :
    MemLp q 2 (multivariateGaussian m₀ C) := by
  set ν := multivariateGaussian m₀ C
  have hm_id : MemLp (fun m ↦ m - m₀) 2 ν :=
    (IsGaussian.memLp_id ν 2 (by norm_num)).sub (memLp_const m₀)
  refine ((hm_id.norm.const_mul (L : ℝ)).add (memLp_const ‖q m₀‖)).mono'
    hq_lip.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun m ↦ ?_)
  calc
    ‖q m‖ = ‖(q m - q m₀) + q m₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖q m - q m₀‖ + ‖q m₀‖ := norm_add_le _ _
    _ ≤ (L : ℝ) * ‖m - m₀‖ + ‖q m₀‖ := add_le_add_left (hq_lip.norm_sub_le m m₀) _

/-- **KLE Lipschitz ridge error bound (Eq. 2.10).** If $C \succeq 0$ has KLE eigenbasis
$(\Psi, c)$ and $q$ is $L$-Lipschitz (`LipschitzWith L q`), then with
$P_r = \Psi_r \Psi_r^{\mathsf{T}}$ both the centered ridge surrogate
$m \mapsto q(P_r m + (I - P_r) m_0)$ and the conditional expectation `condExpRidge ν P_r q`
achieve $L^2(\nu)$ error at most $L^2 \sum_{i \ge r} c_i$. -/
theorem kle_lipschitz_ridge_error_le {d_M d_Q r : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C Ψ : Matrix (Fin d_M) (Fin d_M) ℝ} {c : Fin d_M → ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} {L : ℝ≥0}
    (hC : C.PosSemidef) (hΨ : IsOrderedOrthonormalEigenbasis C Ψ c) (hr : r ≤ d_M)
    (hq_lip : LipschitzWith L q) :
    let ν := multivariateGaussian m₀ C
    let P_r := kleProjector (basisPrefix Ψ hr)
    expectedL2ErrorSq ν q (fun m ↦ q (P_r.toEuclideanLin m + (1 - P_r).toEuclideanLin m₀)) ≤
        (L : ℝ) ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.1), c i ∧
      expectedL2ErrorSq ν q (condExpRidge ν P_r q) ≤
        (L : ℝ) ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.1), c i := by
  dsimp only
  set ν := multivariateGaussian m₀ C
  let P_r := kleProjector (basisPrefix Ψ hr)
  let g : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) :=
    fun z ↦ q (z + (1 - P_r).toEuclideanLin m₀)
  have hq_mem : MemLp q 2 ν := memLp_two_of_lipschitz_multivariateGaussian hq_lip
  have hg_lip : LipschitzWith (L * ‖P_r.toEuclideanLin.toContinuousLinearMap‖₊)
      (fun m ↦ g (P_r.toEuclideanLin m)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, coe_nnNorm]
    have hsub : (P_r.toEuclideanLin x + (1 - P_r).toEuclideanLin m₀) -
        (P_r.toEuclideanLin y + (1 - P_r).toEuclideanLin m₀) =
        P_r.toEuclideanLin.toContinuousLinearMap (x - y) := by
      simp only [LinearMap.coe_toContinuousLinearMap', map_sub]; abel
    calc
      ‖g (P_r.toEuclideanLin x) - g (P_r.toEuclideanLin y)‖
        ≤ (L : ℝ) * ‖(P_r.toEuclideanLin x + (1 - P_r).toEuclideanLin m₀) -
            (P_r.toEuclideanLin y + (1 - P_r).toEuclideanLin m₀)‖ := hq_lip.norm_sub_le _ _
      _ ≤ ((L : ℝ) * ‖P_r.toEuclideanLin.toContinuousLinearMap‖) * ‖x - y‖ := by
          rw [hsub, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (P_r.toEuclideanLin.toContinuousLinearMap.le_opNorm (x - y)) L.2
  have hg_mem : MemLp (fun m ↦ g (P_r.toEuclideanLin m)) 2 ν :=
    memLp_two_of_lipschitz_multivariateGaussian hg_lip
  have hdiff_mem : MemLp (fun m ↦ q m - g (P_r.toEuclideanLin m)) 2 ν := hq_mem.sub hg_mem
  have hint_lhs : Integrable (fun m ↦ ‖q m - g (P_r.toEuclideanLin m)‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hdiff_mem.aestronglyMeasurable).mp hdiff_mem
  have hproj_mem : MemLp (fun m ↦ (1 - P_r).toEuclideanLin (m - m₀)) 2 ν :=
    (1 - P_r).toEuclideanLin.toContinuousLinearMap.comp_memLp'
      ((IsGaussian.memLp_id ν 2 (by norm_num)).sub (memLp_const m₀))
  have hint_rhs :
      Integrable (fun m ↦ (L : ℝ) ^ 2 * ‖(1 - P_r).toEuclideanLin (m - m₀)‖ ^ 2) ν :=
    ((memLp_two_iff_integrable_sq_norm hproj_mem.aestronglyMeasurable).mp hproj_mem).const_mul _
  have hpt (m : EuclideanSpace ℝ (Fin d_M)) :
      ‖q m - g (P_r.toEuclideanLin m)‖ ^ 2 ≤
        (L : ℝ) ^ 2 * ‖(1 - P_r).toEuclideanLin (m - m₀)‖ ^ 2 := by
    have harg : m - (P_r.toEuclideanLin m + (1 - P_r).toEuclideanLin m₀) =
        (1 - P_r).toEuclideanLin (m - m₀) := by
      rw [one_sub_toEuclideanLin_apply, one_sub_toEuclideanLin_apply, map_sub]; abel
    have hbnd :
        ‖q m - g (P_r.toEuclideanLin m)‖ ≤ (L : ℝ) * ‖(1 - P_r).toEuclideanLin (m - m₀)‖ := by
      simpa only [g, harg] using
        hq_lip.norm_sub_le m (P_r.toEuclideanLin m + (1 - P_r).toEuclideanLin m₀)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbnd 2
  have h1_int : ∫ m, ‖q m - g (P_r.toEuclideanLin m)‖ ^ 2 ∂ν ≤
      (L : ℝ) ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.1), c i := by
    calc
      ∫ m, ‖q m - g (P_r.toEuclideanLin m)‖ ^ 2 ∂ν
        ≤ ∫ m, (L : ℝ) ^ 2 * ‖(1 - P_r).toEuclideanLin (m - m₀)‖ ^ 2 ∂ν :=
          integral_mono_ae hint_lhs hint_rhs (Filter.Eventually.of_forall hpt)
      _ = (L : ℝ) ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.1), c i := by
          rw [integral_const_mul, show P_r = basisPrefix Ψ hr * (basisPrefix Ψ hr)ᵀ from
            kleProjector_def _, kle_projection_error_eq_tail_sum m₀ hC hΨ hr]
  refine ⟨by rw [expectedL2ErrorSq_def]; exact h1_int, ?_⟩
  rw [expectedL2ErrorSq_def, condExpRidge_def]
  exact (ActiveSubspace.le_error_of_ridge_multivariateGaussian hC
    (isCovOrthogonalProj_kleProjector_basisPrefix hΨ hr) hq_mem hg_mem).trans h1_int

private lemma memLp_two_norm_fderiv_of_lipschitz {d_M d_Q : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))} [IsProbabilityMeasure ν]
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} {L : ℝ≥0}
    (hq : ContDiff ℝ 1 q) (hq_lip : LipschitzWith L q) :
    MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 ν := by
  refine MemLp.of_bound ((hq.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable) (L : ℝ)
    (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact norm_fderiv_le_of_lipschitz ℝ hq_lip

/-- **Pointwise spectral domination of active-subspace eigenvalues by KLE eigenvalues.**
For any probability measure $\nu$, positive-definite covariance $C$ with KLE eigenbasis
$(\Psi, c)$, and $C^1$ $L$-Lipschitz map $q$ (`LipschitzWith L q`) with active-subspace eigenbasis
$(V, \lambda)$, every ordered eigenvalue satisfies $\lambda_i \le L^2 c_i$. -/
theorem activeSubspace_eigenvalue_le_lipschitz_sq_mul_cov {d_M d_Q : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))} [IsProbabilityMeasure ν]
    {C V Ψ : Matrix (Fin d_M) (Fin d_M) ℝ} {lam c : Fin d_M → ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} {L : ℝ≥0}
    (hC : C.PosDef) (hq : ContDiff ℝ 1 q) (hq_lip : LipschitzWith L q)
    (hAS : IsActiveSubspaceEigenbasis (gaussNewtonHessian ν q) C V lam)
    (hΨ : IsOrderedOrthonormalEigenbasis C Ψ c) (i : Fin d_M) :
    lam i ≤ (L : ℝ) ^ 2 * c i := by
  let H_GN := gaussNewtonHessian ν q
  have hdq_mem : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 ν :=
    memLp_two_norm_fderiv_of_lipschitz hq hq_lip
  have hdom_one : ((L : ℝ) ^ 2 • (1 : Matrix (Fin d_M) (Fin d_M) ℝ) - H_GN).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [H_GN, (isSymm_gaussNewtonHessian ν q).eq]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, dotProduct_gaussNewtonHessian_mulVec hq hdq_mem v]
      have hpt (m : EuclideanSpace ℝ (Fin d_M)) :
          ‖fderiv ℝ q m (WithLp.toLp 2 v)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ q m).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hq_lip) (norm_nonneg _))) 2
      have hfn_int : Integrable (fun m ↦ ‖fderiv ℝ q m (WithLp.toLp 2 v)‖ ^ 2) ν := by
        have hcont : Continuous (fun m ↦ ‖fderiv ℝ q m (WithLp.toLp 2 v)‖ ^ 2) :=
          (((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm).pow 2
        refine Integrable.of_bound hcont.aestronglyMeasurable
          ((L : ℝ) ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2) (Filter.Eventually.of_forall fun m ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt m
      have hbnd := integral_mono_ae hfn_int (integrable_const _) (Filter.Eventually.of_forall hpt)
      rw [integral_const, probReal_univ, one_smul, EuclideanSpace.real_norm_sq_eq] at hbnd
      have hv_eq : (∑ i : Fin d_M, (WithLp.toLp 2 v).ofLp i ^ 2) = dotProduct v v := by
        simp [dotProduct, sq]
      rw [hv_eq] at hbnd; linarith
  let S := CFC.sqrt C
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hS_symm : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_psd.isHermitian
  have hSS : S * S = C := by simpa [S, hS_symm] using hC.posSemidef.sqrt_mul_transpose_sqrt
  have hC_det : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC.isUnit
  have hS_det : IsUnit S.det :=
    isUnit_of_mul_isUnit_left (by rw [← Matrix.det_mul, hSS]; exact hC_det)
  have hC_inv : C⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hAS_ord : IsOrderedOrthonormalEigenbasis (S * H_GN * S) (S⁻¹ * V) lam := by
    rw [isOrderedOrthonormalEigenbasis_iff]
    refine ⟨?_, hAS.antitone, ?_⟩
    · rw [Matrix.transpose_mul, hSinv_symm, Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc S⁻¹,
        ← hC_inv, ← Matrix.mul_assoc]
      exact hAS.orth_inv
    · calc
        (S * H_GN * S) * (S⁻¹ * V)
          = S * (H_GN * V) := by
              rw [show (S * H_GN * S) * (S⁻¹ * V) = S * H_GN * (S * S⁻¹) * V by
                simp only [Matrix.mul_assoc], S.mul_nonsing_inv hS_det, Matrix.mul_one,
                Matrix.mul_assoc]
        _ = (S⁻¹ * V) * Matrix.diagonal lam := by
            rw [hAS.mul_eq_inv_mul_diagonal, hC_inv, show S * (S⁻¹ * S⁻¹ * V * Matrix.diagonal lam)
              = (S * S⁻¹) * S⁻¹ * V * Matrix.diagonal lam by simp only [Matrix.mul_assoc],
              S.mul_nonsing_inv hS_det, Matrix.one_mul]
  have hKLE_ord :
      IsOrderedOrthonormalEigenbasis ((L : ℝ) ^ 2 • C) Ψ (fun j ↦ (L : ℝ) ^ 2 * c j) := by
    rw [isOrderedOrthonormalEigenbasis_iff]
    refine ⟨hΨ.orth,
      fun a b hab ↦ mul_le_mul_of_nonneg_left (hΨ.antitone hab) (sq_nonneg (L : ℝ)), ?_⟩
    rw [Matrix.smul_mul, hΨ.mul_eq_mul_diagonal]
    ext a b; simp [Matrix.mul_diagonal, mul_left_comm]
  have hdom_S : ((L : ℝ) ^ 2 • C - S * H_GN * S).PosSemidef := by
    have heq : (L : ℝ) ^ 2 • C - S * H_GN * S = S * ((L : ℝ) ^ 2 • 1 - H_GN) * Sᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hSS]
    rw [heq]; exact hdom_one.mul_mul_conjTranspose_same S
  exact eigenvalues_le_of_posSemidef_sub hAS_ord hKLE_ord hdom_S i

/-- **Spectral tail domination of active subspaces over KLE (Eq. 2.11).** Under the hypotheses of
`activeSubspace_eigenvalue_le_lipschitz_sq_mul_cov`, $\sum_{i \ge r} \lambda_i \le L^2
\sum_{i \ge r} c_i$ for every truncation rank $r$. -/
theorem sum_tail_activeSubspace_eigenvalues_le_kle {d_M d_Q : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))} [IsProbabilityMeasure ν]
    {C V Ψ : Matrix (Fin d_M) (Fin d_M) ℝ} {lam c : Fin d_M → ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} {L : ℝ≥0}
    (hC : C.PosDef) (hq : ContDiff ℝ 1 q) (hq_lip : LipschitzWith L q)
    (hAS : IsActiveSubspaceEigenbasis (gaussNewtonHessian ν q) C V lam)
    (hΨ : IsOrderedOrthonormalEigenbasis C Ψ c) (r : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.1), lam i ≤
      (L : ℝ) ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.1), c i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    activeSubspace_eigenvalue_le_lipschitz_sq_mul_cov hC hq hq_lip hAS hΨ i

/-! ### 4. Section 2.2: Proper Orthogonal Decomposition Optimality (Proposition 2.1) -/

private lemma outputCorrelationMatrix_toEuclideanLin {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    {ν : Measure α} {q : α → EuclideanSpace ℝ (Fin d_Q)} (hq : MemLp q 2 ν)
    (M : Matrix (Fin d_Q) (Fin d_Q) ℝ) :
    outputCorrelationMatrix ν (fun m ↦ M.toEuclideanLin (q m)) =
      M * outputCorrelationMatrix ν q * Mᵀ := by
  have hq_coord (k : Fin d_Q) : MemLp (fun m ↦ (q m).ofLp k) 2 ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hq
  ext i j
  simp only [outputCorrelationMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hint (k l : Fin d_Q) :
      Integrable (fun m ↦ M i k * ((q m).ofLp k * (q m).ofLp l) * M j l) ν :=
    (((hq_coord k).integrable_mul (hq_coord l)).const_mul (M i k)).mul_const (M j l)
  have hexp (m : α) :
      (M.toEuclideanLin (q m)).ofLp i * (M.toEuclideanLin (q m)).ofLp j =
        ∑ l : Fin d_Q, ∑ k : Fin d_Q, M i k * ((q m).ofLp k * (q m).ofLp l) * M j l := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ (fun l _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    hint k l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hint k l), Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_mul_const, integral_const_mul]

private lemma integral_norm_toEuclideanLin_sq_eq_trace_outputCorrelationMatrix
    {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    {ν : Measure α} {q : α → EuclideanSpace ℝ (Fin d_Q)} (hq : MemLp q 2 ν)
    (M : Matrix (Fin d_Q) (Fin d_Q) ℝ) :
    ∫ m, ‖M.toEuclideanLin (q m)‖ ^ 2 ∂ν = (Mᵀ * M * outputCorrelationMatrix ν q).trace := by
  have hq' : MemLp (fun m ↦ M.toEuclideanLin (q m)) 2 ν :=
    M.toEuclideanLin.toContinuousLinearMap.comp_memLp' hq
  rw [← trace_outputCorrelationMatrix hq', outputCorrelationMatrix_toEuclideanLin hq M,
    Matrix.trace_mul_comm _ Mᵀ, ← Matrix.mul_assoc]

/-- Trace representation of the expected squared POD projection residual for any tall matrix
$W \in \mathbb{R}^{d_Q \times r_Q}$ with orthonormal columns $W^{\mathsf{T}} W = I_{r_Q}$. -/
theorem integral_norm_sub_proj_sq_eq_trace_outputCorrelationMatrix
    {α : Type*} [MeasurableSpace α] {d_Q r_Q : ℕ}
    {ν : Measure α} {q : α → EuclideanSpace ℝ (Fin d_Q)} (hq : MemLp q 2 ν)
    {W : Matrix (Fin d_Q) (Fin r_Q) ℝ} (hW : Wᵀ * W = 1) :
    ∫ m, ‖q m - (W * Wᵀ).toEuclideanLin (q m)‖ ^ 2 ∂ν =
      ((1 - W * Wᵀ) * outputCorrelationMatrix ν q).trace := by
  simp_rw [← one_sub_toEuclideanLin_apply]
  rw [integral_norm_toEuclideanLin_sq_eq_trace_outputCorrelationMatrix hq (1 - W * Wᵀ),
    (one_sub_mul_transpose_idem hW).2.2]

/-- **Proposition 2.1 (POD basis optimality, first display).** Among all $W \in
\mathbb{R}^{d_Q \times r_Q}$ ($r_Q \le d_Q$) with orthonormal columns $W^{\mathsf{T}} W =
I_{r_Q}$, the POD prefix $\Phi_{r_Q} = \mathrm{basisPrefix}\,\Phi\,hr_Q$ minimizes
$\int \lVert q(m) - W W^{\mathsf{T}} q(m) \rVert_2^2\, d\nu(m)$. -/
theorem pod_projection_error_isLeast {α : Type*} [MeasurableSpace α] {d_Q r_Q : ℕ}
    {ν : Measure α} {q : α → EuclideanSpace ℝ (Fin d_Q)}
    {Φ : Matrix (Fin d_Q) (Fin d_Q) ℝ} {lam_Q : Fin d_Q → ℝ}
    (hq : MemLp q 2 ν)
    (hΦ : IsOrderedOrthonormalEigenbasis (outputCorrelationMatrix ν q) Φ lam_Q)
    (hr_Q : r_Q ≤ d_Q) :
    let Φ_r := basisPrefix Φ hr_Q
    IsLeast
      { E : ℝ | ∃ W : Matrix (Fin d_Q) (Fin r_Q) ℝ, Wᵀ * W = 1 ∧
        E = ∫ m, ‖q m - (W * Wᵀ).toEuclideanLin (q m)‖ ^ 2 ∂ν }
      (∫ m, ‖q m - (Φ_r * Φ_rᵀ).toEuclideanLin (q m)‖ ^ 2 ∂ν) := by
  dsimp only
  let Φ_r := basisPrefix Φ hr_Q
  have hΦ_r : Φ_rᵀ * Φ_r = 1 := transpose_basisPrefix_mul_self hΦ.orth hr_Q
  refine ⟨⟨Φ_r, hΦ_r, rfl⟩, ?_⟩
  rintro E ⟨W, hW, rfl⟩
  rw [integral_norm_sub_proj_sq_eq_trace_outputCorrelationMatrix hq hΦ_r,
    integral_norm_sub_proj_sq_eq_trace_outputCorrelationMatrix hq hW,
    hΦ.trace_one_sub_basisPrefix_mul hr_Q]
  exact hΦ.sum_tail_le_trace_one_sub_mul hr_Q hW

/-- **Proposition 2.1 (POD trailing-eigenvalue formula, second display).** The minimum POD
projection error equals both the full trailing sum $\sum_{i \ge r_Q} \lambda_i^Q$ and the
rank-truncated trailing sum $\sum_{r_Q \le i < \mathrm{rank}(\mathbb{E}_\nu[q q^{\mathsf{T}}])}
\lambda_i^Q$. -/
theorem pod_projection_error_eq_tail_sum {α : Type*} [MeasurableSpace α] {d_Q r_Q : ℕ}
    {ν : Measure α} {q : α → EuclideanSpace ℝ (Fin d_Q)}
    {Φ : Matrix (Fin d_Q) (Fin d_Q) ℝ} {lam_Q : Fin d_Q → ℝ}
    (hq : MemLp q 2 ν)
    (hΦ : IsOrderedOrthonormalEigenbasis (outputCorrelationMatrix ν q) Φ lam_Q)
    (hr_Q : r_Q ≤ d_Q) :
    let Φ_r := basisPrefix Φ hr_Q
    ∫ m, ‖q m - (Φ_r * Φ_rᵀ).toEuclideanLin (q m)‖ ^ 2 ∂ν =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d_Q ↦ r_Q ≤ i.1), lam_Q i ∧
      ∫ m, ‖q m - (Φ_r * Φ_rᵀ).toEuclideanLin (q m)‖ ^ 2 ∂ν =
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin d_Q ↦ r_Q ≤ i.1 ∧ i.1 < (outputCorrelationMatrix ν q).rank),
          lam_Q i := by
  dsimp only
  let Φ_r := basisPrefix Φ hr_Q
  let T := outputCorrelationMatrix ν q
  have hT : T.PosSemidef := posSemidef_outputCorrelationMatrix hq
  have hΦ_r : Φ_rᵀ * Φ_r = 1 := transpose_basisPrefix_mul_self hΦ.orth hr_Q
  have hfull : ∫ m, ‖q m - (Φ_r * Φ_rᵀ).toEuclideanLin (q m)‖ ^ 2 ∂ν =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d_Q ↦ r_Q ≤ i.1), lam_Q i := by
    rw [integral_norm_sub_proj_sq_eq_trace_outputCorrelationMatrix hq hΦ_r]
    exact hΦ.trace_one_sub_basisPrefix_mul hr_Q
  refine ⟨hfull, hfull.trans ?_⟩
  symm
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hni
    have hge : T.rank ≤ i.1 := Nat.le_of_not_lt (fun hlt ↦ hni ⟨hi, hlt⟩)
    rw [eigenvalues_eq_eigenvalues₀_of_isOrderedOrthonormalEigenbasis hΦ hT.isHermitian i]
    exact hT.eigenvalues₀_eq_zero_of_rank_le (le_refl T.rank) _ (by simpa using hge)

/-! ### 5. Section 2.3: Input-Output Ridge Error Bound (Proposition 2.2) -/

private lemma integrable_inner_of_memLp_two {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : α → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun x ↦ ⟪u x, v x⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx; rw [hux, hvx]

/-- **Exact Pythagorean splitting for projected conditional-expectation ridge surrogates
(sharpening Eq. 2.18 to exact equality).** For any $C$-orthogonal projector $P$, any
$q \in L^2(\nu)$ under $\nu = \mathcal{N}(m_0, C)$, and any output operator $M_Q \in
\mathbb{R}^{d_Q \times d_Q}$,
$\int \lVert q - M_Q q_P \rVert_2^2\, d\nu = \int \lVert q - q_P \rVert_2^2\, d\nu +
\int \lVert q_P - M_Q q_P \rVert_2^2\, d\nu$. -/
theorem integral_norm_sub_pod_condExpRidge_sq_eq {d_M d_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosSemidef) (hP : ActiveSubspace.IsCovOrthogonalProj C P)
    (hq : MemLp q 2 (multivariateGaussian m₀ C)) (M_Q : Matrix (Fin d_Q) (Fin d_Q) ℝ) :
    let ν := multivariateGaussian m₀ C
    let q_P := condExpRidge ν P q
    ∫ m, ‖q m - M_Q.toEuclideanLin (q_P m)‖ ^ 2 ∂ν =
      (∫ m, ‖q m - q_P m‖ ^ 2 ∂ν) + ∫ m, ‖q_P m - M_Q.toEuclideanLin (q_P m)‖ ^ 2 ∂ν := by
  dsimp only
  set ν := multivariateGaussian m₀ C
  set q_P := condExpRidge ν P q
  have hq_P : MemLp q_P 2 ν := by
    rw [show q_P = ActiveSubspace.gaussianSubspaceCondExp ν P q from condExpRidge_def _ _ _]
    exact ActiveSubspace.memLp_two_gaussianSubspaceCondExp hC hP hq
  let h : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) :=
    fun z ↦ q_P z - M_Q.toEuclideanLin (q_P z)
  have hh_proj (m : EuclideanSpace ℝ (Fin d_M)) :
      h (P.toEuclideanLin m) = q_P m - M_Q.toEuclideanLin (q_P m) := by
    simp only [h, q_P, condExpRidge_apply,
      ActiveSubspace.gaussianSubspaceCondExp_toEuclideanLin ν hP.mul_self q m]
  have hh_mem : MemLp (fun m ↦ h (P.toEuclideanLin m)) 2 ν := by
    simp_rw [hh_proj]
    exact hq_P.sub (M_Q.toEuclideanLin.toContinuousLinearMap.comp_memLp' hq_P)
  have herr_mem : MemLp (fun m ↦ q m - q_P m) 2 ν := hq.sub hq_P
  have herr_sq_int : Integrable (fun m ↦ ‖q m - q_P m‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm herr_mem.aestronglyMeasurable).mp herr_mem
  have hh_sq_int : Integrable (fun m ↦ ‖h (P.toEuclideanLin m)‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hh_mem.aestronglyMeasurable).mp hh_mem
  have hcross2_int : Integrable (fun m ↦ 2 * ⟪q m - q_P m, h (P.toEuclideanLin m)⟫) ν :=
    (integrable_inner_of_memLp_two herr_mem hh_mem).const_mul 2
  have hsum12_int : Integrable
      (fun m ↦ ‖q m - q_P m‖ ^ 2 + 2 * ⟪q m - q_P m, h (P.toEuclideanLin m)⟫) ν :=
    herr_sq_int.add hcross2_int
  have horth : ∫ m, ⟪q m - q_P m, h (P.toEuclideanLin m)⟫ ∂ν = 0 := by
    simpa only [q_P, condExpRidge_apply] using
      ActiveSubspace.integral_inner_sub_gaussianSubspaceCondExp_eq_zero hC hP hq hh_mem
  have hexp (m : EuclideanSpace ℝ (Fin d_M)) :
      ‖q m - M_Q.toEuclideanLin (q_P m)‖ ^ 2 =
        (‖q m - q_P m‖ ^ 2 + 2 * ⟪q m - q_P m, h (P.toEuclideanLin m)⟫) +
          ‖h (P.toEuclideanLin m)‖ ^ 2 := by
    rw [show q m - M_Q.toEuclideanLin (q_P m) = (q m - q_P m) + h (P.toEuclideanLin m) by
      rw [hh_proj]; abel, norm_add_sq_real]
  simp_rw [hexp]
  rw [integral_add hsum12_int hh_sq_int, integral_add herr_sq_int hcross2_int,
    integral_const_mul, horth, mul_zero, add_zero]
  simp_rw [hh_proj]

/-- **Loewner domination of output correlation matrices under subspace marginalization.**
For $\nu = \mathcal{N}(m_0, C)$ ($C \succeq 0$), a $C$-orthogonal projector $P$, and $q \in
L^2(\nu)$, $\mathbb{E}_\nu[q q^{\mathsf{T}}] - \mathbb{E}_\nu[q_P q_P^{\mathsf{T}}] \succeq 0$. -/
theorem posSemidef_outputCorrelationMatrix_sub_condExpRidge {d_M d_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosSemidef) (hP : ActiveSubspace.IsCovOrthogonalProj C P)
    (hq : MemLp q 2 (multivariateGaussian m₀ C)) :
    (outputCorrelationMatrix (multivariateGaussian m₀ C) q -
      outputCorrelationMatrix (multivariateGaussian m₀ C)
        (condExpRidge (multivariateGaussian m₀ C) P q)).PosSemidef := by
  set ν := multivariateGaussian m₀ C
  set q_P := condExpRidge ν P q
  have hq_P : MemLp q_P 2 ν := by
    rw [show q_P = ActiveSubspace.gaussianSubspaceCondExp ν P q from condExpRidge_def _ _ _]
    exact ActiveSubspace.memLp_two_gaussianSubspaceCondExp hC hP hq
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      (isSymm_outputCorrelationMatrix ν q).eq, (isSymm_outputCorrelationMatrix ν q_P).eq]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
      dotProduct_outputCorrelationMatrix_mulVec hq u,
      dotProduct_outputCorrelationMatrix_mulVec hq_P u]
    simpa only [q_P, condExpRidge_apply, sub_nonneg] using
      ActiveSubspace.integral_inner_gaussianSubspaceCondExp_sq_le hC hP hq (WithLp.toLp 2 u)

/-- **Proposition 2.2, Part 1 (Input-Output Ridge Function Error Bound, Eq. 2.16).**
Combining the rank-$r_M$ active-subspace conditional expectation $q_{r_M}$ with its rank-$r_Q$
POD projector $\widehat{\Phi}_{r_Q} \widehat{\Phi}_{r_Q}^{\mathsf{T}}$ yields total expected
squared $L^2(\nu)$ error bounded by $\sum_{i \ge r_M} \lambda_i^M + \sum_{i \ge r_Q}
\lambda_i^Q$. -/
theorem input_output_ridge_error_bound {d_M d_Q r_M r_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C V : Matrix (Fin d_M) (Fin d_M) ℝ}
    {lam_M : Fin d_M → ℝ} {Φ Φhat : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    {lam_Q lamHat_Q : Fin d_Q → ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosDef) (hq : ContDiff ℝ 1 q)
    (hq_mem : MemLp q 2 (multivariateGaussian m₀ C))
    (hdq_mem : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 (multivariateGaussian m₀ C))
    (hr_M : r_M ≤ d_M) (hr_Q : r_Q ≤ d_Q)
    (hAS : IsActiveSubspaceEigenbasis
      (gaussNewtonHessian (multivariateGaussian m₀ C) q) C V lam_M)
    (hΦ : IsOrderedOrthonormalEigenbasis
      (outputCorrelationMatrix (multivariateGaussian m₀ C) q) Φ lam_Q)
    (hΦhat : IsOrderedOrthonormalEigenbasis
      (outputCorrelationMatrix (multivariateGaussian m₀ C)
        (condExpRidge (multivariateGaussian m₀ C)
          (activeSubspaceProjector C (basisPrefix V hr_M)) q)) Φhat lamHat_Q) :
    let ν := multivariateGaussian m₀ C
    let P_M := activeSubspaceProjector C (basisPrefix V hr_M)
    let q_M := condExpRidge ν P_M q
    let Φhat_r := basisPrefix Φhat hr_Q
    ∫ m, ‖q m - (Φhat_r * Φhat_rᵀ).toEuclideanLin (q_M m)‖ ^ 2 ∂ν ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r_M ≤ i.1), lam_M i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d_Q ↦ r_Q ≤ i.1), lam_Q i := by
  dsimp only
  set ν := multivariateGaussian m₀ C
  let P_M := activeSubspaceProjector C (basisPrefix V hr_M)
  have hP := hAS.isCovOrthogonalProj_activeSubspaceProjector hC hr_M
  have hq_M : MemLp (condExpRidge ν P_M q) 2 ν := by
    rw [condExpRidge_def]
    exact ActiveSubspace.memLp_two_gaussianSubspaceCondExp hC.posSemidef hP hq_mem
  rw [integral_norm_sub_pod_condExpRidge_sq_eq hC.posSemidef hP hq_mem]
  have h_in := activeSubspace_condExp_error_le hC hq hq_mem hdq_mem hAS hr_M
  rw [expectedL2ErrorSq_def] at h_in
  have h_out : ∫ m, ‖condExpRidge ν P_M q m -
      (basisPrefix Φhat hr_Q * (basisPrefix Φhat hr_Q)ᵀ).toEuclideanLin
        (condExpRidge ν P_M q m)‖ ^ 2 ∂ν ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d_Q ↦ r_Q ≤ i.1), lam_Q i := by
    rw [(pod_projection_error_eq_tail_sum hq_M hΦhat hr_Q).1]
    have hdom := posSemidef_outputCorrelationMatrix_sub_condExpRidge hC.posSemidef hP hq_mem
    exact Finset.sum_le_sum fun i _ ↦ eigenvalues_le_of_posSemidef_sub hΦhat hΦ hdom i
  exact add_le_add h_in h_out

/-- **Companion to Proposition 2.2, Part 1 using the unreduced POD basis $\Phi_{r_Q}$ of $q$.**
Projecting $q_{r_M}$ onto the rank-$r_Q$ POD basis $\Phi_{r_Q}$ of $q$ itself obeys the same
upper bound $\sum_{i \ge r_M} \lambda_i^M + \sum_{i \ge r_Q} \lambda_i^Q$. -/
theorem input_output_ridge_error_bound_fullPOD {d_M d_Q r_M r_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C V : Matrix (Fin d_M) (Fin d_M) ℝ}
    {lam_M : Fin d_M → ℝ} {Φ : Matrix (Fin d_Q) (Fin d_Q) ℝ} {lam_Q : Fin d_Q → ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosDef) (hq : ContDiff ℝ 1 q)
    (hq_mem : MemLp q 2 (multivariateGaussian m₀ C))
    (hdq_mem : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 (multivariateGaussian m₀ C))
    (hr_M : r_M ≤ d_M) (hr_Q : r_Q ≤ d_Q)
    (hAS : IsActiveSubspaceEigenbasis
      (gaussNewtonHessian (multivariateGaussian m₀ C) q) C V lam_M)
    (hΦ : IsOrderedOrthonormalEigenbasis
      (outputCorrelationMatrix (multivariateGaussian m₀ C) q) Φ lam_Q) :
    let ν := multivariateGaussian m₀ C
    let P_M := activeSubspaceProjector C (basisPrefix V hr_M)
    let q_M := condExpRidge ν P_M q
    let Φ_r := basisPrefix Φ hr_Q
    ∫ m, ‖q m - (Φ_r * Φ_rᵀ).toEuclideanLin (q_M m)‖ ^ 2 ∂ν ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r_M ≤ i.1), lam_M i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d_Q ↦ r_Q ≤ i.1), lam_Q i := by
  dsimp only
  set ν := multivariateGaussian m₀ C
  let P_M := activeSubspaceProjector C (basisPrefix V hr_M)
  let q_M := condExpRidge ν P_M q
  let Φ_r := basisPrefix Φ hr_Q
  have hP := hAS.isCovOrthogonalProj_activeSubspaceProjector hC hr_M
  have hq_M : MemLp q_M 2 ν := by
    rw [show q_M = ActiveSubspace.gaussianSubspaceCondExp ν P_M q from condExpRidge_def _ _ _]
    exact ActiveSubspace.memLp_two_gaussianSubspaceCondExp hC.posSemidef hP hq_mem
  have hΦ_r_orth : Φ_rᵀ * Φ_r = 1 := transpose_basisPrefix_mul_self hΦ.orth hr_Q
  have hQ := one_sub_mul_transpose_idem hΦ_r_orth
  rw [integral_norm_sub_pod_condExpRidge_sq_eq hC.posSemidef hP hq_mem]
  have h_in := activeSubspace_condExp_error_le hC hq hq_mem hdq_mem hAS hr_M
  rw [expectedL2ErrorSq_def] at h_in
  have htr_nonneg : 0 ≤ ((1 - Φ_r * Φ_rᵀ) *
      (outputCorrelationMatrix ν q - outputCorrelationMatrix ν q_M)).trace := by
    rw [← hQ.2.1, Matrix.mul_assoc, Matrix.trace_mul_comm (1 - Φ_r * Φ_rᵀ), Matrix.mul_assoc]
    nth_rw 1 [← hQ.1]
    exact trace_transpose_mul_posSemidef_mul_nonneg
      (posSemidef_outputCorrelationMatrix_sub_condExpRidge hC.posSemidef hP hq_mem)
      (1 - Φ_r * Φ_rᵀ)
  rw [Matrix.mul_sub, Matrix.trace_sub] at htr_nonneg
  have h_out : ∫ m, ‖q_M m - (Φ_r * Φ_rᵀ).toEuclideanLin (q_M m)‖ ^ 2 ∂ν ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d_Q ↦ r_Q ≤ i.1), lam_Q i := by
    rw [integral_norm_sub_proj_sq_eq_trace_outputCorrelationMatrix hq_M hΦ_r_orth,
      ← hΦ.trace_one_sub_basisPrefix_mul hr_Q]
    linarith
  exact add_le_add h_in h_out

/-- **Proposition 2.2, Part 2 (Active-Subspace/POD Lipschitz Error Bound via KLE, Eq. 2.17).**
When $q$ is additionally $L$-Lipschitz (`LipschitzWith L q`) and $(\Psi, c)$ is a KLE eigenbasis
of $C$, the active-subspace/POD ridge approximation error is bounded by
$L^2 \sum_{i \ge r_M} c_i + \sum_{i \ge r_Q} \lambda_i^Q$. -/
theorem input_output_ridge_error_bound_lipschitz {d_M d_Q r_M r_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C V Ψ : Matrix (Fin d_M) (Fin d_M) ℝ}
    {lam_M c : Fin d_M → ℝ} {Φ Φhat : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    {lam_Q lamHat_Q : Fin d_Q → ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} {L : ℝ≥0}
    (hC : C.PosDef) (hq : ContDiff ℝ 1 q) (hq_lip : LipschitzWith L q)
    (hr_M : r_M ≤ d_M) (hr_Q : r_Q ≤ d_Q)
    (hAS : IsActiveSubspaceEigenbasis
      (gaussNewtonHessian (multivariateGaussian m₀ C) q) C V lam_M)
    (hΨ : IsOrderedOrthonormalEigenbasis C Ψ c)
    (hΦ : IsOrderedOrthonormalEigenbasis
      (outputCorrelationMatrix (multivariateGaussian m₀ C) q) Φ lam_Q)
    (hΦhat : IsOrderedOrthonormalEigenbasis
      (outputCorrelationMatrix (multivariateGaussian m₀ C)
        (condExpRidge (multivariateGaussian m₀ C)
          (activeSubspaceProjector C (basisPrefix V hr_M)) q)) Φhat lamHat_Q) :
    let ν := multivariateGaussian m₀ C
    let P_M := activeSubspaceProjector C (basisPrefix V hr_M)
    let q_M := condExpRidge ν P_M q
    let Φhat_r := basisPrefix Φhat hr_Q
    ∫ m, ‖q m - (Φhat_r * Φhat_rᵀ).toEuclideanLin (q_M m)‖ ^ 2 ∂ν ≤
      (L : ℝ) ^ 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r_M ≤ i.1), c i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d_Q ↦ r_Q ≤ i.1), lam_Q i := by
  dsimp only
  have hq_mem : MemLp q 2 (multivariateGaussian m₀ C) :=
    memLp_two_of_lipschitz_multivariateGaussian hq_lip
  have hdq_mem : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 (multivariateGaussian m₀ C) :=
    memLp_two_norm_fderiv_of_lipschitz hq hq_lip
  refine (input_output_ridge_error_bound hC hq hq_mem hdq_mem hr_M hr_Q hAS hΦ hΦhat).trans ?_
  exact add_le_add_left (sum_tail_activeSubspace_eigenvalues_le_kle hC hq hq_lip hAS hΨ r_M) _

/-- **Proposition 2.2, Part 2 (Direct KLE-POD Lipschitz Error Bound, Eq. 2.17).**
For any positive-semidefinite covariance $C \succeq 0$ with KLE eigenbasis $(\Psi, c)$ and any
$L$-Lipschitz map $q$ (`LipschitzWith L q`, without requiring differentiability of $q$ or
invertibility of $C$), combining the rank-$r_M$ KLE conditional-expectation ridge map
$q_{r_M} = \mathbb{E}_\nu[q \mid \Psi_{r_M}^{\mathsf{T}} \cdot]$ with its rank-$r_Q$ POD projector
$\widehat{\Phi}_{r_Q} \widehat{\Phi}_{r_Q}^{\mathsf{T}}$ achieves expected squared $L^2(\nu)$ error
at most $L^2 \sum_{i \ge r_M} c_i + \sum_{i \ge r_Q} \lambda_i^Q$. -/
theorem input_output_kle_pod_error_bound_lipschitz {d_M d_Q r_M r_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C Ψ : Matrix (Fin d_M) (Fin d_M) ℝ}
    {c : Fin d_M → ℝ} {Φ Φhat : Matrix (Fin d_Q) (Fin d_Q) ℝ}
    {lam_Q lamHat_Q : Fin d_Q → ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)} {L : ℝ≥0}
    (hC : C.PosSemidef) (hq_lip : LipschitzWith L q)
    (hr_M : r_M ≤ d_M) (hr_Q : r_Q ≤ d_Q)
    (hΨ : IsOrderedOrthonormalEigenbasis C Ψ c)
    (hΦ : IsOrderedOrthonormalEigenbasis
      (outputCorrelationMatrix (multivariateGaussian m₀ C) q) Φ lam_Q)
    (hΦhat : IsOrderedOrthonormalEigenbasis
      (outputCorrelationMatrix (multivariateGaussian m₀ C)
        (condExpRidge (multivariateGaussian m₀ C)
          (kleProjector (basisPrefix Ψ hr_M)) q)) Φhat lamHat_Q) :
    let ν := multivariateGaussian m₀ C
    let P_M := kleProjector (basisPrefix Ψ hr_M)
    let q_M := condExpRidge ν P_M q
    let Φhat_r := basisPrefix Φhat hr_Q
    ∫ m, ‖q m - (Φhat_r * Φhat_rᵀ).toEuclideanLin (q_M m)‖ ^ 2 ∂ν ≤
      (L : ℝ) ^ 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r_M ≤ i.1), c i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d_Q ↦ r_Q ≤ i.1), lam_Q i := by
  dsimp only
  set ν := multivariateGaussian m₀ C
  let P_M := kleProjector (basisPrefix Ψ hr_M)
  have hq_mem : MemLp q 2 ν := memLp_two_of_lipschitz_multivariateGaussian hq_lip
  have hP := isCovOrthogonalProj_kleProjector_basisPrefix hΨ hr_M
  have hq_M : MemLp (condExpRidge ν P_M q) 2 ν := by
    rw [condExpRidge_def]
    exact ActiveSubspace.memLp_two_gaussianSubspaceCondExp hC hP hq_mem
  rw [integral_norm_sub_pod_condExpRidge_sq_eq hC hP hq_mem]
  have h_in := (kle_lipschitz_ridge_error_le (m₀ := m₀) hC hΨ hr_M hq_lip).2
  rw [expectedL2ErrorSq_def] at h_in
  have h_out : ∫ m, ‖condExpRidge ν P_M q m -
      (basisPrefix Φhat hr_Q * (basisPrefix Φhat hr_Q)ᵀ).toEuclideanLin
        (condExpRidge ν P_M q m)‖ ^ 2 ∂ν ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d_Q ↦ r_Q ≤ i.1), lam_Q i := by
    rw [(pod_projection_error_eq_tail_sum hq_M hΦhat hr_Q).1]
    have hdom := posSemidef_outputCorrelationMatrix_sub_condExpRidge hC hP hq_mem
    exact Finset.sum_le_sum fun i _ ↦ eigenvalues_le_of_posSemidef_sub hΦhat hΦ hdom i
  exact add_le_add h_in h_out

/-- Architectural factorization of the Proposition 2.2 approximant
$m \mapsto (\widehat{\Phi}_{r_Q} \widehat{\Phi}_{r_Q}^{\mathsf{T}}) q_{r_M}(m)$ as an explicit
three-stage `precondProjectedRidgeSurrogate` mapping $\mathbb{R}^{d_M} \to \mathbb{R}^{r_M} \to
\mathbb{R}^{r_Q} \to \mathbb{R}^{d_Q}$ (Figure 1). -/
theorem pod_condExpRidge_eq_precondProjectedRidgeSurrogate {d_M d_Q r_M r_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (C : Matrix (Fin d_M) (Fin d_M) ℝ) (V_r : Matrix (Fin d_M) (Fin r_M) ℝ)
    (Φhat_r : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    let P_M := activeSubspaceProjector C V_r
    let f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q) :=
      fun z ↦ Φhat_rᵀ.toEuclideanLin
        (∫ y, q (V_r.toEuclideanLin z + (1 - P_M).toEuclideanLin y) ∂ν)
    (fun m ↦ (Φhat_r * Φhat_rᵀ).toEuclideanLin (condExpRidge ν P_M q m)) =
      precondProjectedRidgeSurrogate C V_r Φhat_r 0 f_r := by
  funext m
  simp only [precondProjectedRidgeSurrogate_apply, add_zero, condExpRidge_apply,
    ActiveSubspace.gaussianSubspaceCondExp_def, activeSubspaceProjector_def, Matrix.mul_assoc,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-! ### 6. Joint Non-Degenerate Elliptic PDE Witness (`d_M = d_U = d_Q = 2`, `r_M = r_Q = 1`) -/

/-- **Non-degenerate implicit elliptic PDE witness for Propositions 2.1 and 2.2.**
On $d_M = d_U = d_Q = 2$ and $r_M = r_Q = 1$, using $A_0 = \mathrm{ellipticStiffness2} \succ 0$,
$R(u, m) = A_0 u - m$, $u(m) = A_0^{-1} m$, $q_{\mathrm{state}}(u) = (\mathrm{diag}(1, 1/2) A_0)
u$, and $\nu = \mathcal{N}(0, \mathrm{diag}(4, 1))$, all hypotheses of Propositions 2.1 and 2.2
hold simultaneously, $q$ is smooth, surjective, and $1$-Lipschitz (`LipschitzWith 1 q`), and the
active-subspace bound is strictly tighter than the KLE Lipschitz bound:
$0 < \sum_{i \ge 1} \lambda_i^M = 1/4 < 1 = L^2 \sum_{i \ge 1} c_i$. -/
theorem exists_implicit_pde_input_output_bound_witness :
    ∃ (R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u_sol : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (q_state : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (C V Ψ Φ Φhat : Matrix (Fin 2) (Fin 2) ℝ)
      (lam_M c lam_Q lamHat_Q : Fin 2 → ℝ) (L : ℝ≥0),
      let q := parametricOutputMap q_state u_sol
      let ν := multivariateGaussian 0 C
      let P_M := activeSubspaceProjector C (basisPrefix V (by decide : 1 ≤ 2))
      let q_M := condExpRidge ν P_M q
      let Φhat_r := basisPrefix Φhat (by decide : 1 ≤ 2)
      IsImplicitPDESolution R u_sol ∧ (∀ m, IsUnit (stateJacobian R (u_sol m) m)) ∧
        C.PosDef ∧ Function.Surjective q ∧ ContDiff ℝ 1 q ∧ LipschitzWith L q ∧
        IsOrderedOrthonormalEigenbasis C Ψ c ∧
        IsActiveSubspaceEigenbasis (gaussNewtonHessian ν q) C V lam_M ∧
        IsOrderedOrthonormalEigenbasis (outputCorrelationMatrix ν q) Φ lam_Q ∧
        IsOrderedOrthonormalEigenbasis (outputCorrelationMatrix ν q_M) Φhat lamHat_Q ∧
        0 < (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1), lam_M i) ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1), lam_M i) <
          (L : ℝ) ^ 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1), c i) ∧
        ∫ m, ‖q m - (Φhat_r * Φhat_rᵀ).toEuclideanLin (q_M m)‖ ^ 2 ∂ν ≤
          (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1), lam_M i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1), lam_Q i := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := ellipticStiffness2
  let D₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u m ↦ A₀.toEuclideanLin u - m
  let u_sol : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun m ↦ (A₀⁻¹).toEuclideanLin m
  let q_state : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (D₀ * A₀).toEuclideanLin u
  let q := parametricOutputMap q_state u_sol
  let c : Fin 2 → ℝ := ![4, 1]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal c
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) C
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let lam_M : Fin 2 → ℝ := ![4, (1 / 4 : ℝ)]
  let lam_Q : Fin 2 → ℝ := ![4, (1 / 4 : ℝ)]
  have hdetA : IsUnit A₀.det := A₀.isUnit_iff_isUnit_det.mp isUnit_ellipticStiffness2
  have hsol : IsImplicitPDESolution R u_sol := by
    rw [isImplicitPDESolution_iff]; intro m
    dsimp only [R, u_sol]
    rw [show A₀.toEuclideanLin ((A₀⁻¹).toEuclideanLin m) = (A₀ * A₀⁻¹).toEuclideanLin m by
      simp [Matrix.toLpLin_mul_same], A₀.mul_nonsing_inv hdetA, Matrix.toLpLin_one,
      LinearMap.id_apply, sub_self]
  have hA_unit (m : EuclideanSpace ℝ (Fin 2)) : IsUnit (stateJacobian R (u_sol m) m) := by
    let LA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      A₀.toEuclideanLin.toContinuousLinearMap
    have hd : HasFDerivAt (fun u' ↦ R u' m) LA (u_sol m) := LA.hasFDerivAt.sub_const m
    rw [stateJacobian_def, hd.fderiv, clmMatrix_toContinuousLinearMap]
    exact isUnit_ellipticStiffness2
  let LD : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    D₀.toEuclideanLin.toContinuousLinearMap
  have hq_eq : q = LD := by
    funext m
    simp only [q, LD, parametricOutputMap_apply, q_state, u_sol,
      LinearMap.coe_toContinuousLinearMap']
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc,
      A₀.mul_nonsing_inv hdetA, Matrix.mul_one]
  have hC : C.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [c]
  have hq_surj : Function.Surjective q := by
    rw [hq_eq]; intro y
    refine ⟨(Matrix.diagonal ![1, (2 : ℝ)]).toEuclideanLin y, ?_⟩
    ext i; fin_cases i <;> simp [LD, D₀, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hq_cd : ContDiff ℝ 1 q := by rw [hq_eq]; exact LD.contDiff
  have hq_lip : LipschitzWith 1 q := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hq_eq, ← map_sub]
    have hsq : ‖LD (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [LD, D₀, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg ((x - y).ofLp 1)]
    nlinarith [norm_nonneg (LD (x - y)), norm_nonneg (x - y)]
  have hΨ : IsOrderedOrthonormalEigenbasis C 1 c :=
    isOrderedOrthonormalEigenbasis_iff.mpr ⟨by simp, antitone_vec2 (by norm_num), by simp [C]⟩
  have hH_eq : gaussNewtonHessian ν q = Matrix.diagonal ![1, (1 / 4 : ℝ)] := by
    have hf (m : EuclideanSpace ℝ (Fin 2)) : clmMatrix (fderiv ℝ q m) = D₀ := by
      rw [hq_eq, LD.fderiv, clmMatrix_toContinuousLinearMap]
    ext i j; rw [gaussNewtonHessian_apply]; simp_rw [hf]
    simp only [D₀, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, integral_const,
      probReal_univ, one_smul]
    fin_cases i <;> fin_cases j <;> norm_num
  have hC_inv : C⁻¹ = Matrix.diagonal ![(1 / 4 : ℝ), 1] :=
    Matrix.inv_eq_left_inv (by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [C, c, Matrix.mul_apply, Fin.sum_univ_two])
  have hAS : IsActiveSubspaceEigenbasis (gaussNewtonHessian ν q) C V lam_M := by
    rw [isActiveSubspaceEigenbasis_iff, hH_eq, hC_inv]
    refine ⟨?_, antitone_vec2 (by norm_num), fun i ↦ by fin_cases i <;> norm_num [lam_M], ?_⟩
    · ext i j; simp only [V, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
    · ext i j; simp only [V, Matrix.diagonal_mul_diagonal]
      fin_cases i <;> fin_cases j <;> norm_num [lam_M]
  have hT_eq : outputCorrelationMatrix ν q = Matrix.diagonal lam_Q := by
    have hid_mem : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 ν :=
      IsGaussian.memLp_id ν 2 (by norm_num)
    have hcov_id : outputCorrelationMatrix ν id = C := by
      ext i j; rw [outputCorrelationMatrix_apply]
      have hmi : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) 2 ν :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hid_mem
      have hmj : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) 2 ν :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hid_mem
      have hij : TauCeti.covMatrix ν i j = C i j := by
        rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hC.posSemidef]
      rw [TauCeti.covMatrix_apply, covariance_eq_sub hmi hmj,
        TauCeti.Probability.integral_eval_multivariateGaussian,
        TauCeti.Probability.integral_eval_multivariateGaussian] at hij
      simpa [Pi.mul_apply] using hij
    have hq_id : q = fun m ↦ D₀.toEuclideanLin (id m) := by rw [hq_eq]; rfl
    rw [hq_id, outputCorrelationMatrix_toEuclideanLin hid_mem D₀, hcov_id]
    ext i j; simp only [D₀, C, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    fin_cases i <;> fin_cases j <;> norm_num [c, lam_Q]
  have hΦ : IsOrderedOrthonormalEigenbasis (outputCorrelationMatrix ν q) 1 lam_Q :=
    isOrderedOrthonormalEigenbasis_iff.mpr
      ⟨by simp, antitone_vec2 (by norm_num), by rw [hT_eq]; simp⟩
  have hq_mem : MemLp q 2 ν := memLp_two_of_lipschitz_multivariateGaussian hq_lip
  have hdq_mem : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 ν :=
    memLp_two_norm_fderiv_of_lipschitz hq_cd hq_lip
  let P_M := activeSubspaceProjector C (basisPrefix V (by decide : 1 ≤ 2))
  let q_M := condExpRidge ν P_M q
  have hP_M := hAS.isCovOrthogonalProj_activeSubspaceProjector hC (by decide : 1 ≤ 2)
  have hq_M_mem : MemLp q_M 2 ν := by
    rw [show q_M = ActiveSubspace.gaussianSubspaceCondExp ν P_M q from condExpRidge_def _ _ _]
    exact ActiveSubspace.memLp_two_gaussianSubspaceCondExp hC.posSemidef hP_M hq_mem
  obtain ⟨Φhat, hΦhat⟩ :=
    exists_isOrderedOrthonormalEigenbasis (posSemidef_outputCorrelationMatrix hq_M_mem).isHermitian
  let lamHat_Q : Fin 2 → ℝ := fun i ↦
    (posSemidef_outputCorrelationMatrix hq_M_mem).isHermitian.eigenvalues₀
      ((finCongr (Fintype.card_fin 2)).symm i)
  refine ⟨R, u_sol, q_state, C, V, 1, 1, Φhat, lam_M, c, lam_Q, lamHat_Q, 1,
    hsol, hA_unit, hC, hq_surj, hq_cd, hq_lip, hΨ, hAS, hΦ, hΦhat, ?_, ?_, ?_⟩
  · rw [Finset.sum_filter, Fin.sum_univ_two]; norm_num [lam_M]
  · rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [lam_M, c]
  · exact input_output_ridge_error_bound hC hq_cd hq_mem hdq_mem
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hAS hΦ hΦhat

end Papers.arxiv_2011_15110
