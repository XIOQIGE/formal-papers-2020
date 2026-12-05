module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Philip A. Etter and Lexing Ying, "Operator shifting for noisy elliptic systems" (preprint
   title "Operator Augmentation for Noisy Elliptic Systems"), arXiv:2010.09656,
   https://arxiv.org/abs/2010.09656, DOI https://doi.org/10.1007/s40687-023-00414-x. Original
   paper copyright (c) 2023 Philip A. Etter and Lexing Ying, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2010_09656.Defs

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Random-Matrix Moment Decay and $L^2$/$L^1$ Neumann Series Convergence (Lemma A.1 & Lemma 9.1)

Formalization of Appendix Lemma A.1 (`lem:momentslemma`) and Section 9 Lemma 9.1
(`lem:regionofconvergence`) of Philip A. Etter and Lexing Ying, *Operator Shifting for Noisy
Elliptic Systems* (`arXiv:2010.09656v5`):

1. **Appendix Lemma A.1 (`moments_lemma`)**: For a symmetric random matrix $\hat{\mathbf{W}}$
   satisfying $-(1 - \varepsilon)\mathbf{I} \preceq \hat{\mathbf{W}} \prec \mathbf{I}$ almost
   surely ($\varepsilon > 0$) with $\mathbb{E}[\mathrm{tr}((\mathbf{I} - \hat{\mathbf{W}})^{-2})]
   < \infty$, we have $k^2 \mathbb{E}\|\hat{\mathbf{W}}^k\|_F^2 \to 0$, i.e.,
   $\mathbb{E}\|\hat{\mathbf{W}}^k\|_F^2 = o(1/k^2)$.
2. **Lemma 9.1 (`region_of_convergence_L2`, `region_of_convergence_denom_L1`,
   `region_of_convergence_denom_L2`)**: For SPD $\hat{\mathbf{X}} \preceq (2 - \varepsilon)
   \mathbf{Y}$ almost surely ($\mathbf{Y} \succ 0$, $\varepsilon > 0$) and
   $\hat{\mathbf{W}} = -\mathbf{Y}^{-1/2}(\hat{\mathbf{X}} - \mathbf{Y})\mathbf{Y}^{-1/2}$:
   - Under $\mathbb{E}\|\hat{\mathbf{X}}^{-1}\|_F^2 < \infty$, the Neumann series
     $\mathbf{Y}^{-1/2} \sum_{k=0}^N \hat{\mathbf{W}}^k \mathbf{Y}^{-1/2}$ converges to
     $\hat{\mathbf{X}}^{-1}$ in mean-squared Frobenius norm ($L^2_F$).
   - Under $\mathbb{E}\|\hat{\mathbf{X}}^{-1}\|_F^2 < \infty$, the Cauchy-product series
     $\mathbf{Y}^{-1/2} \sum_{k=0}^N (k + 1) \hat{\mathbf{W}}^k \mathbf{Y}^{-1/2}$ converges to
     $\hat{\mathbf{X}}^{-1} \mathbf{Y} \hat{\mathbf{X}}^{-1}$ in mean Frobenius norm ($L^1_F$),
     matching the Section 9 application (`ex_article.tex:807`).
   - Under the fourth-moment condition $\mathbb{E}\|\hat{\mathbf{X}}^{-1} \mathbf{Y}
     \hat{\mathbf{X}}^{-1}\|_F^2 < \infty$, the Cauchy-product series converges to
     $\hat{\mathbf{X}}^{-1} \mathbf{Y} \hat{\mathbf{X}}^{-1}$ in mean-squared Frobenius norm
     ($L^2_F$).
3. **Counterexamples to local defects in literal Lemma 9.1**:
   - `literalLem9_1_lhs_counterexample`: non-commuting $2 \times 2$ SPD matrices witnessing
     $\hat{\mathbf{X}}^{-1} \mathbf{Y} \hat{\mathbf{X}}^{-1} \neq \hat{\mathbf{X}}^{-2}$.
   - `literalLem9_1_fourthMoment_counterexample`: $1 \times 1$ discrete distribution on $\mathbb{N}$
     with $0 \prec \hat{\mathbf{X}} \preceq (2 - \tfrac{1}{2})\mathbf{Y}$ and
     $\mathbb{E}\|\hat{\mathbf{X}}^{-1}\|_F^2 = 7/4 < \infty$, whose second-series remainder fails
     to be $L^2_F$-integrable at every truncation order $N$.

## Source correspondence

- `ex_article.tex` (`arXiv:2010.09656v5`):
  Section 9 Lemma 9.1 (lines 762–771, proof Appendix A lines 1771–1799; $L^1_F$ usage line 807),
  Appendix A Lemma A.1 (lines 1692–1769).

## Formalization notes

- Lemma A.1 (`ex_article.tex:1693`) omits the minus sign on the lower bound and prints
  $(1 - \varepsilon)\mathbf{I} \preceq \hat{\mathbf{W}} \prec \mathbf{I}$, whereas its own proof
  (`ex_article.tex:1706`) and Lemma 9.1 (`ex_article.tex:1778`) use the intended bound
  $-(1 - \varepsilon)\mathbf{I} \preceq \hat{\mathbf{W}} \prec \mathbf{I}$. `moments_lemma`
  proves the stronger result under $-(1 - \varepsilon)\mathbf{I} \preceq \hat{\mathbf{W}} \prec
  \mathbf{I}$ (which strictly subsumes $(1 - \varepsilon)\mathbf{I} \preceq \hat{\mathbf{W}}$).
- Lemma 9.1 (`ex_article.tex:767`) writes $\hat{\mathbf{X}}^{-2}$ on the left-hand side of the
  second series, whereas the right-hand side converges to $\hat{\mathbf{X}}^{-1} \mathbf{Y}
  \hat{\mathbf{X}}^{-1}$ (`literalLem9_1_lhs_counterexample`; matching the actual application at
  `ex_article.tex:800–805`).
- Mean-squared ($L^2_F$) convergence of the second series requires the fourth inverse moment
  $\mathbb{E}\|\hat{\mathbf{X}}^{-1} \mathbf{Y} \hat{\mathbf{X}}^{-1}\|_F^2 < \infty$; under
  $\mathbb{E}[\hat{\mathbf{X}}^{-2}] < \infty$ alone, $L^1_F$ convergence holds
  (`region_of_convergence_denom_L1`, matching `ex_article.tex:807`), while $L^2_F$ integrability
  can fail at every truncation order $N$ (`literalLem9_1_fourthMoment_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2010_09656

/-! ### Spectral and Frobenius Norm Helpers -/

section SpectralFrobenius

variable {ι : Type*} [Fintype ι]

private lemma frobenius_norm_sq_eq_sum_sq (M : Matrix ι ι ℝ) :
    ‖M‖ ^ 2 = ∑ i : ι, ∑ j : ι, (M i j) ^ 2 := by
  rw [frobeniusNorm_sq_eq_trace_transpose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

private lemma frobenius_norm_sq_mul_le (A B : Matrix ι ι ℝ) :
    ‖A * B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  calc ∑ i : ι, ∑ j : ι, ((A * B) i j) ^ 2
      ≤ ∑ i : ι, ∑ j : ι, (∑ k : ι, (A i k) ^ 2) * (∑ k : ι, (B k j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          simpa only [Matrix.mul_apply] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
    _ = (∑ i : ι, ∑ k : ι, (A i k) ^ 2) * (∑ j : ι, ∑ k : ι, (B k j) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : ι, ∑ k : ι, (A i k) ^ 2) * (∑ k : ι, ∑ j : ι, (B k j) ^ 2) := by
          congr 1; exact Finset.sum_comm

private lemma frobenius_norm_mul_le (A B : Matrix ι ι ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have h := frobenius_norm_sq_mul_le A B
  rw [← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

private lemma sqrt_sum_sq_le_sum_abs (f : ι → ℝ) :
    Real.sqrt (∑ i : ι, (f i) ^ 2) ≤ ∑ i : ι, |f i| := by
  have hnn : 0 ≤ ∑ i : ι, |f i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  have hle : ∑ i : ι, (f i) ^ 2 ≤ (∑ i : ι, |f i|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : |f i| ≤ ∑ j : ι, |f j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ i)
    calc (f i) ^ 2 = |f i| * |f i| := by rw [← sq, sq_abs]
      _ ≤ |f i| * ∑ j : ι, |f j| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  exact hle

variable [DecidableEq ι]

private lemma frobenius_norm_sq_conj_unitary_diag {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (d : ι → ℝ) :
    let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
    ‖U * diagonal d * star U‖ ^ 2 = ∑ i : ι, (d i) ^ 2 := by
  intro U
  have hU_mem : (star U) ∈ Matrix.unitaryGroup ι ℝ :=
    Unitary.star_mem hW.eigenvectorUnitary.2
  have hconj : ‖U * diagonal d * star U‖ ^ 2 = ‖diagonal d‖ ^ 2 := by
    have h := Matrix.frobenius_norm_sq_conj_unitary (star U) (diagonal d) hU_mem
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.star_eq_conjTranspose,
      Matrix.transpose_transpose] using h
  rw [hconj, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diagonal_apply]

private lemma trace_conj_unitary_diag {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (d : ι → ℝ) :
    let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
    (U * diagonal d * star U).trace = ∑ i : ι, d i := by
  intro U
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hW.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal]

private lemma hermitian_pow_eq_spectral {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (k : ℕ) :
    let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
    W ^ k = U * diagonal (fun i ↦ hW.eigenvalues i ^ k) * star U := by
  intro U
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hW.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hW.eigenvectorUnitary
  have hspec : W = U * diagonal hW.eigenvalues * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hW.spectral_theorem
  induction k with
  | zero => simp [hU2]
  | succ m ih =>
    rw [pow_succ, ih]
    nth_rw 2 [hspec]
    calc (U * diagonal (fun i ↦ hW.eigenvalues i ^ m) * star U) *
          (U * diagonal hW.eigenvalues * star U)
        = U * (diagonal (fun i ↦ hW.eigenvalues i ^ m) *
            ((star U * U) * diagonal hW.eigenvalues)) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ hW.eigenvalues i ^ m) * diagonal hW.eigenvalues) * star U := by
            rw [hU1, Matrix.one_mul]
      _ = U * diagonal (fun i ↦ hW.eigenvalues i ^ (m + 1)) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            have hfn : (fun i ↦ hW.eigenvalues i ^ m * hW.eigenvalues i) =
                (fun i ↦ hW.eigenvalues i ^ (m + 1)) := funext fun i ↦ (pow_succ _ m).symm
            rw [hfn]

private lemma one_sub_eigenvalue_pos {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (h1W : (1 - W).PosDef) (i : ι) : 0 < 1 - hW.eigenvalues i := by
  let v : ι → ℝ := (hW.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 : ‖hW.eigenvectorBasis i‖ = 1 := hW.eigenvectorBasis.orthonormal.1 i
    have h2 : hW.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hW.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hW.eigenvectorBasis.orthonormal.1 i, one_pow]
    rwa [← quadForm_one_eq_norm_sq, quadForm_one] at h1
  have hv_eig : W *ᵥ v = hW.eigenvalues i • v := by
    simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hW.mulVec_eigenvectorBasis i
  have hpos := h1W.dotProduct_mulVec_pos hv_ne
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hpos
  linarith

private lemma one_sub_hermitian_inv_eq_spectral {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (h1W : (1 - W).PosDef) :
    let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
    (1 - W)⁻¹ = U * diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹) * star U := by
  intro U
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hW.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hW.eigenvectorUnitary
  have hspec : W = U * diagonal hW.eigenvalues * star U := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hW.spectral_theorem
  have h1W_spec : 1 - W = U * diagonal (fun i ↦ 1 - hW.eigenvalues i) * star U := by
    have hdiag : diagonal (fun i ↦ 1 - hW.eigenvalues i) = (1 : Matrix ι ι ℝ) -
        diagonal hW.eigenvalues := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> ring
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2, ← hspec]
  have hne : ∀ i : ι, 1 - hW.eigenvalues i ≠ 0 := fun i ↦ (one_sub_eigenvalue_pos hW h1W i).ne'
  apply Matrix.inv_eq_right_inv
  rw [h1W_spec]
  calc (U * diagonal (fun i ↦ 1 - hW.eigenvalues i) * star U) *
        (U * diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹) * star U)
      = U * (diagonal (fun i ↦ 1 - hW.eigenvalues i) *
          ((star U * U) * diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹))) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i ↦ 1 - hW.eigenvalues i) *
          diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹)) * star U := by rw [hU1, Matrix.one_mul]
    _ = U * (1 : Matrix ι ι ℝ) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : diagonal (fun i ↦ (1 - hW.eigenvalues i) * (1 - hW.eigenvalues i)⁻¹) = 1 := by
            ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hne i)]
          rw [h1]
    _ = 1 := by rw [Matrix.mul_one, hU2]

private lemma eigenvalues_bounds_of_lo_hi {W : Matrix ι ι ℝ} (hW : W.IsHermitian) {ε : ℝ}
    (hW_lo : (-(1 - ε)) • (1 : Matrix ι ι ℝ) ≤ W) (hW_hi : (1 - W).PosDef) (i : ι) :
    -(1 - ε) ≤ hW.eigenvalues i ∧ hW.eigenvalues i < 1 := by
  have hlt1 : hW.eigenvalues i < 1 := sub_pos.mp (one_sub_eigenvalue_pos hW hW_hi i)
  let v : ι → ℝ := (hW.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hW.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hW.eigenvectorBasis.orthonormal.1 i, one_pow]
    rwa [← quadForm_one_eq_norm_sq, quadForm_one] at h1
  have hv_eig : W *ᵥ v = hW.eigenvalues i • v := by
    simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hW.mulVec_eigenvectorBasis i
  have hge : -(1 - ε) ≤ hW.eigenvalues i := by
    have hpsd : (W - (-(1 - ε)) • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.le_iff.mp hW_lo
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hnn
    linarith
  exact ⟨hge, hlt1⟩

private lemma frobenius_norm_sq_hermitian_pow {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (k : ℕ) :
    ‖W ^ k‖ ^ 2 = ∑ i : ι, (hW.eigenvalues i) ^ (2 * k) := by
  rw [hermitian_pow_eq_spectral hW k, frobenius_norm_sq_conj_unitary_diag hW]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_comm]

private lemma one_sub_hermitian_inv_sq_eq_spectral {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (h1W : (1 - W).PosDef) :
    let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
    (1 - W)⁻¹ ^ 2 = U * diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹) * star U := by
  intro U
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hW.eigenvectorUnitary
  have hinv := one_sub_hermitian_inv_eq_spectral hW h1W
  rw [sq, hinv]
  calc (U * diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹) * star U) *
        (U * diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹) * star U)
      = U * (diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹) *
          ((star U * U) * diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹))) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹) *
          diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹)) * star U := by rw [hU1, Matrix.one_mul]
    _ = U * diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          have hfn : (fun i ↦ (1 - hW.eigenvalues i)⁻¹ * (1 - hW.eigenvalues i)⁻¹) =
              fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹ := funext fun i ↦ by
            rw [← mul_inv, sq]
          rw [hfn]

private lemma trace_one_sub_inv_sq {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (h1W : (1 - W).PosDef) :
    ((1 - W)⁻¹ ^ 2).trace = ∑ i : ι, ((1 - hW.eigenvalues i) ^ 2)⁻¹ := by
  rw [one_sub_hermitian_inv_sq_eq_spectral hW h1W, trace_conj_unitary_diag hW]

private lemma trace_one_sub_inv_pow_four {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (h1W : (1 - W).PosDef) :
    ((1 - W)⁻¹ ^ 4).trace = ∑ i : ι, ((1 - hW.eigenvalues i) ^ 4)⁻¹ := by
  let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hW.eigenvectorUnitary
  have hsq := one_sub_hermitian_inv_sq_eq_spectral hW h1W
  have h4 : (1 - W)⁻¹ ^ 4 =
      U * diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 4)⁻¹) * star U := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hsq]
    calc (U * diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹) * star U) *
          (U * diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹) * star U)
        = U * (diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹) *
            ((star U * U) * diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹))) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹) *
            diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹)) * star U := by
            rw [hU1, Matrix.one_mul]
      _ = U * diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 4)⁻¹) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            have hfn : (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹ *
                ((1 - hW.eigenvalues i) ^ 2)⁻¹) =
                fun i ↦ ((1 - hW.eigenvalues i) ^ 4)⁻¹ := funext fun i ↦ by
              rw [← mul_inv]; congr 1; ring
            rw [hfn]
  rw [h4, trace_conj_unitary_diag hW]

private lemma scalar_k_mul_pow_le_inv_one_sub' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (k : ℝ) * x ^ k ≤ (1 - x)⁻¹ := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [← one_div, le_div_iff₀ h1x]
  have hgeom : (∑ j ∈ Finset.range k, x ^ j) * (1 - x) = 1 - x ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hsum : (k : ℝ) * x ^ k ≤ ∑ j ∈ Finset.range k, x ^ j := by
    have hconst : (k : ℝ) * x ^ k = ∑ _j ∈ Finset.range k, x ^ k := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact pow_le_pow_of_le_one hx0 hx1.le (Finset.mem_range.mp hj).le
  calc (k : ℝ) * x ^ k * (1 - x)
      ≤ (∑ j ∈ Finset.range k, x ^ j) * (1 - x) := mul_le_mul_of_nonneg_right hsum h1x.le
    _ = 1 - x ^ k := hgeom
    _ ≤ 1 := sub_le_self 1 (pow_nonneg hx0 k)

private lemma scalar_k_sq_mul_pow_two_k_le {lam ε : ℝ} (hε : 0 < ε) (hlo : -(1 - ε) ≤ lam)
    (hhi : lam < 1) (k : ℕ) :
    (k : ℝ) ^ 2 * lam ^ (2 * k) ≤ max 1 (4 / ε ^ 2) * ((1 - lam) ^ 2)⁻¹ := by
  have h1l : 0 < 1 - lam := sub_pos.mpr hhi
  by_cases h0 : 0 ≤ lam
  · have h1 := scalar_k_mul_pow_le_inv_one_sub' h0 hhi k
    have hsq : ((k : ℝ) * lam ^ k) ^ 2 ≤ ((1 - lam)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hlhs : (k : ℝ) ^ 2 * lam ^ (2 * k) = ((k : ℝ) * lam ^ k) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    rw [hlhs]
    calc ((k : ℝ) * lam ^ k) ^ 2 ≤ ((1 - lam) ^ 2)⁻¹ := by rwa [inv_pow] at hsq
      _ = 1 * ((1 - lam) ^ 2)⁻¹ := (one_mul _).symm
      _ ≤ max 1 (4 / ε ^ 2) * ((1 - lam) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at h0
    set x := -lam
    have hx0 : 0 ≤ x := by linarith
    have hx_le : x ≤ 1 - ε := by linarith
    have hx1 : x < 1 := by linarith
    have h1x_ge : ε ≤ 1 - x := by linarith
    have h1l_lt : 1 - lam < 2 := by linarith
    have h1 := scalar_k_mul_pow_le_inv_one_sub' hx0 hx1 k
    have hsq : ((k : ℝ) * x ^ k) ^ 2 ≤ ((1 - x)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hlhs : (k : ℝ) ^ 2 * lam ^ (2 * k) = ((k : ℝ) * x ^ k) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
      simp only [x, pow_mul, neg_sq]
    have hinv_le : ((1 - x) ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le h1x_ge 2)
    have h1l_sq_le : (1 - lam) ^ 2 ≤ 4 := by nlinarith
    have hone_le : 1 ≤ 4 * ((1 - lam) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact h1l_sq_le
    rw [hlhs]
    calc ((k : ℝ) * x ^ k) ^ 2
        ≤ ((1 - x) ^ 2)⁻¹ := by rwa [inv_pow] at hsq
      _ ≤ (ε ^ 2)⁻¹ := hinv_le
      _ ≤ (ε ^ 2)⁻¹ * (4 * ((1 - lam) ^ 2)⁻¹) :=
          le_mul_of_one_le_right (by positivity) hone_le
      _ = (4 / ε ^ 2) * ((1 - lam) ^ 2)⁻¹ := by ring
      _ ≤ max 1 (4 / ε ^ 2) * ((1 - lam) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma scalar_denom_rem_abs_le {lam ε : ℝ} (hε : 0 < ε) (hlo : -(1 - ε) ≤ lam)
    (hhi : lam < 1) (N : ℕ) :
    |((N : ℝ) + 2) * lam ^ (N + 1) - ((N : ℝ) + 1) * lam ^ (N + 2)| / (1 - lam) ^ 2 ≤
      max 2 (2 / ε + 1) * ((1 - lam) ^ 2)⁻¹ := by
  have h1l : 0 < 1 - lam := sub_pos.mpr hhi
  have hfac : ((N : ℝ) + 2) * lam ^ (N + 1) - ((N : ℝ) + 1) * lam ^ (N + 2) =
      lam ^ (N + 1) * (((N : ℝ) + 1) * (1 - lam) + 1) := by
    rw [pow_succ]; ring
  rw [hfac, abs_mul, abs_pow, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hpos_rhs : 0 ≤ ((N : ℝ) + 1) * (1 - lam) + 1 := by positivity
  rw [abs_of_nonneg hpos_rhs]
  by_cases h0 : 0 ≤ lam
  · rw [abs_of_nonneg h0]
    have h1 := scalar_k_mul_pow_le_inv_one_sub' h0 hhi (N + 1)
    have hprod : ((N : ℝ) + 1) * lam ^ (N + 1) * (1 - lam) ≤ 1 := by
      have h1' : ((N : ℝ) + 1) * lam ^ (N + 1) ≤ (1 - lam)⁻¹ := by simpa [Nat.cast_add] using h1
      calc ((N : ℝ) + 1) * lam ^ (N + 1) * (1 - lam)
          ≤ (1 - lam)⁻¹ * (1 - lam) := mul_le_mul_of_nonneg_right h1' h1l.le
        _ = 1 := inv_mul_cancel₀ h1l.ne'
    have hpow : lam ^ (N + 1) ≤ 1 := pow_le_one₀ h0 hhi.le
    calc lam ^ (N + 1) * (((N : ℝ) + 1) * (1 - lam) + 1)
        = ((N : ℝ) + 1) * lam ^ (N + 1) * (1 - lam) + lam ^ (N + 1) := by ring
      _ ≤ 1 + 1 := add_le_add hprod hpow
      _ = 2 := by norm_num
      _ ≤ max 2 (2 / ε + 1) := le_max_left _ _
  · push Not at h0
    set x := -lam
    have hx0 : 0 ≤ x := by linarith
    have hx_le : x ≤ 1 - ε := by linarith
    have hx1 : x < 1 := by linarith
    have h1x_ge : ε ≤ 1 - x := by linarith
    have h1l_lt : 1 - lam < 2 := by linarith
    have habs : |lam| = x := abs_of_neg h0
    rw [habs]
    have h1 := scalar_k_mul_pow_le_inv_one_sub' hx0 hx1 (N + 1)
    have h1' : ((N : ℝ) + 1) * x ^ (N + 1) ≤ ε⁻¹ := by
      have h1a : ((N : ℝ) + 1) * x ^ (N + 1) ≤ (1 - x)⁻¹ := by simpa [Nat.cast_add] using h1
      exact h1a.trans (inv_anti₀ hε h1x_ge)
    have hpow : x ^ (N + 1) ≤ 1 := pow_le_one₀ hx0 hx1.le
    calc x ^ (N + 1) * (((N : ℝ) + 1) * (1 - lam) + 1)
        = ((N : ℝ) + 1) * x ^ (N + 1) * (1 - lam) + x ^ (N + 1) := by ring
      _ ≤ ε⁻¹ * 2 + 1 :=
          add_le_add (mul_le_mul h1' h1l_lt.le h1l.le (by positivity)) hpow
      _ = 2 / ε + 1 := by ring
      _ ≤ max 2 (2 / ε + 1) := le_max_right _ _

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ a ∈ s, f a n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have h2 : Tendsto (fun n : ℕ ↦ ∑ b ∈ s, f b n) atTop (𝓝 0) :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum : (fun n : ℕ ↦ ∑ b ∈ insert a s, f b n) = fun n ↦ f a n + ∑ b ∈ s, f b n :=
      funext fun n ↦ Finset.sum_insert ha
    rw [hsum]
    simpa only [add_zero] using h1.add h2

private lemma tendsto_k_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * r ^ k) atTop (𝓝 0) := by
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])).summable
  exact hsum.tendsto_atTop_zero

omit [DecidableEq ι] in
private lemma aemeasurable_mul_entries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → Matrix ι ι ℝ}
    (hA : ∀ i j, AEMeasurable (fun ω ↦ A ω i j) μ)
    (hB : ∀ i j, AEMeasurable (fun ω ↦ B ω i j) μ) :
    ∀ i j, AEMeasurable (fun ω ↦ (A ω * B ω) i j) μ := fun i j ↦ by
  have heq : (fun ω ↦ (A ω * B ω) i j) = fun ω ↦ ∑ l : ι, A ω i l * B ω l j :=
    funext fun ω ↦ by rw [Matrix.mul_apply]
  rw [heq]
  exact Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦ (hA i l).mul (hB l j)

private lemma aemeasurable_pow_entries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → Matrix ι ι ℝ} (hW : ∀ i j, AEMeasurable (fun ω ↦ W ω i j) μ) (k : ℕ) :
    ∀ i j, AEMeasurable (fun ω ↦ (W ω ^ k) i j) μ := by
  induction k with
  | zero =>
    intro i j
    simpa only [pow_zero] using aemeasurable_const
  | succ m ih =>
    simpa only [pow_succ] using aemeasurable_mul_entries ih hW

end SpectralFrobenius

/-! ### Appendix Lemma A.1: Moments Lemma (`lem:momentslemma`) -/

section MomentsLemma

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- **Appendix Lemma A.1** (`lem:momentslemma`, `ex_article.tex:1692–1769`):
Let $\hat{\mathbf{W}}$ be an almost surely symmetric random matrix satisfying
$-(1 - \varepsilon)\mathbf{I} \preceq \hat{\mathbf{W}} \prec \mathbf{I}$ almost surely for some
$\varepsilon > 0$ and $\mathbb{E}[\mathrm{tr}((\mathbf{I} - \hat{\mathbf{W}})^{-2})] < \infty$.
Then $k^2 \mathbb{E}[\|\hat{\mathbf{W}}^k\|_F^2] \to 0$ as $k \to \infty$, equivalently
$\mathbb{E}[\|\hat{\mathbf{W}}^k\|_F^2] = o(1 / k^2)$. -/
theorem moments_lemma {μ : Measure Ω}
    {W : Ω → Matrix ι ι ℝ}
    (hW_herm : ∀ᵐ ω ∂μ, (W ω).IsHermitian)
    (hW_meas : ∀ i j, AEMeasurable (fun ω ↦ W ω i j) μ)
    {ε : ℝ} (hε : 0 < ε)
    (hW_lo : ∀ᵐ ω ∂μ, (-(1 - ε)) • (1 : Matrix ι ι ℝ) ≤ W ω)
    (hW_hi : ∀ᵐ ω ∂μ, (1 - W ω).PosDef)
    (hInt : Integrable (fun ω ↦ ((1 - W ω)⁻¹ ^ 2).trace) μ) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖W ω ^ k‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Asymptotics.IsLittleO atTop
        (fun k : ℕ ↦ ∫ ω, ‖W ω ^ k‖ ^ 2 ∂μ)
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  let C : ℝ := max 1 (4 / ε ^ 2)
  have hC_nn : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  let F : ℕ → Ω → ℝ := fun k ω ↦ (k : ℝ) ^ 2 * ‖W ω ^ k‖ ^ 2
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦ by
    have hnorm_meas : AEMeasurable (fun ω ↦ ‖W ω ^ k‖ ^ 2) μ := by
      have hsum : (fun ω ↦ ‖W ω ^ k‖ ^ 2) =
          fun ω ↦ ∑ i : ι, ∑ j : ι, ((W ω ^ k) i j) ^ 2 :=
        funext fun ω ↦ frobenius_norm_sq_eq_sum_sq (W ω ^ k)
      rw [hsum]
      exact Finset.aemeasurable_fun_sum _ fun i _ ↦
        Finset.aemeasurable_fun_sum _ fun j _ ↦
          (aemeasurable_pow_entries hW_meas k i j).pow_const 2
    exact (hnorm_meas.const_mul _).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ ω ∂μ, ‖F k ω‖ ≤ C * ((1 - W ω)⁻¹ ^ 2).trace := fun k ↦ by
    filter_upwards [hW_herm, hW_lo, hW_hi] with ω hWh hlo hhi
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ F k ω)]
    simp only [F]
    rw [frobenius_norm_sq_hermitian_pow hWh k, trace_one_sub_inv_sq hWh hhi,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hge, hlt⟩ := eigenvalues_bounds_of_lo_hi hWh hlo hhi i
    exact scalar_k_sq_mul_pow_two_k_le hε hge hlt k
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ F k ω) atTop (𝓝 0) := by
    filter_upwards [hW_herm, hW_lo, hW_hi] with ω hWh hlo hhi
    have heq : (fun k : ℕ ↦ F k ω) =
        fun k : ℕ ↦ ∑ i : ι, ((k : ℝ) * |hWh.eigenvalues i| ^ k) ^ 2 := funext fun k ↦ by
      simp only [F, frobenius_norm_sq_hermitian_pow hWh k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, ← sq_abs (hWh.eigenvalues i), ← pow_mul]
    rw [heq]
    refine tendsto_finset_sum_zero Finset.univ fun i _ ↦ ?_
    obtain ⟨hge, hlt⟩ := eigenvalues_bounds_of_lo_hi hWh hlo hhi i
    have habs_lt : |hWh.eigenvalues i| < 1 := abs_lt.mpr ⟨by linarith, hlt⟩
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
      (tendsto_k_mul_pow_zero (abs_nonneg _) habs_lt).pow 2
  have htend_F : Tendsto (fun k : ℕ ↦ ∫ ω, F k ω ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun ω ↦ C * ((1 - W ω)⁻¹ ^ 2).trace)
        hF_meas (hInt.const_mul C) hbound hlim
  have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖W ω ^ k‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hmul : (fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖W ω ^ k‖ ^ 2 ∂μ) =
        fun k ↦ ∫ ω, F k ω ∂μ := funext fun k ↦ (integral_const_mul _ _).symm
    rw [hmul]
    exact htend_F
  refine ⟨htend, ?_⟩
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hev : (fun k : ℕ ↦ (∫ ω, ‖W ω ^ k‖ ^ 2 ∂μ) / ((1 : ℝ) / (k : ℝ) ^ 2)) =
        fun k : ℕ ↦ (k : ℝ) ^ 2 * ∫ ω, ‖W ω ^ k‖ ^ 2 ∂μ := funext fun k ↦ by
      rw [div_div_eq_mul_div, div_one, mul_comm]
    rw [hev]
    exact htend
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk h0
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hne : (1 : ℝ) / (k : ℝ) ^ 2 ≠ 0 := by positivity
    exact (hne h0).elim

end MomentsLemma

/-! ### Section 9 Lemma 9.1: Random-Matrix Neumann Series Convergence (`lem:regionofconvergence`) -/

section RegionOfConvergenceL2

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private lemma inv_sqrt_mul_sqrt_eq_one' {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    (CFC.sqrt Y)⁻¹ * CFC.sqrt Y = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hY.isStrictlyPositive.isUnit_cfcSqrt Y))

private lemma sqrt_mul_inv_sqrt_eq_one' {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    CFC.sqrt Y * (CFC.sqrt Y)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hY.isStrictlyPositive.isUnit_cfcSqrt Y))

private lemma neg_conj_sub_properties {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    {ε : ℝ} (hXY : X ≤ (2 - ε) • Y) :
    let W : Matrix ι ι ℝ := -((CFC.sqrt Y)⁻¹ * (X - Y) * (CFC.sqrt Y)⁻¹)
    W.IsHermitian ∧
      (-(1 - ε)) • (1 : Matrix ι ι ℝ) ≤ W ∧
      (1 - W).PosDef ∧
      (1 - W)⁻¹ = CFC.sqrt Y * X⁻¹ * CFC.sqrt Y := by
  intro W
  let _ : Invertible X := hX.isUnit.invertible
  have hS_herm : (CFC.sqrt Y)⁻¹.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.inv
  have hS_inj : Function.Injective (CFC.sqrt Y)⁻¹.mulVec := fun u v huv ↦ by
    have h1 := congrArg (CFC.sqrt Y).mulVec huv
    simpa only [Matrix.mulVec_mulVec, sqrt_mul_inv_sqrt_eq_one' hY, Matrix.one_mulVec] using h1
  have hYeq : (CFC.sqrt Y)⁻¹ * Y * (CFC.sqrt Y)⁻¹ = 1 := by
    calc (CFC.sqrt Y)⁻¹ * Y * (CFC.sqrt Y)⁻¹
        = (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y * CFC.sqrt Y) * (CFC.sqrt Y)⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]
      _ = ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * (CFC.sqrt Y * (CFC.sqrt Y)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_sqrt_mul_sqrt_eq_one' hY, sqrt_mul_inv_sqrt_eq_one' hY, Matrix.mul_one]
  have hW_eq : W = 1 - (CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹ := by
    simp only [W, Matrix.mul_sub, Matrix.sub_mul, hYeq, neg_sub]
  have hW_herm : W.IsHermitian := by
    rw [hW_eq]
    have hconj : ((CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹).IsHermitian := by
      simpa only [hS_herm.eq] using Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt Y)⁻¹ hX.1
    exact Matrix.isHermitian_one.sub hconj
  have h1W_eq : 1 - W = (CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹ := by
    rw [hW_eq, sub_sub_cancel]
  have h1W_pd : (1 - W).PosDef := by
    rw [h1W_eq]
    simpa only [hS_herm.eq] using hX.conjTranspose_mul_mul_same hS_inj
  have hW_lo : (-(1 - ε)) • (1 : Matrix ι ι ℝ) ≤ W := by
    rw [Matrix.le_iff]
    have hdiff : W - (-(1 - ε)) • (1 : Matrix ι ι ℝ) =
        (CFC.sqrt Y)⁻¹ᴴ * ((2 - ε) • Y - X) * (CFC.sqrt Y)⁻¹ := by
      rw [hW_eq, hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hYeq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hdiff]
    exact (Matrix.le_iff.mp hXY).conjTranspose_mul_mul_same (CFC.sqrt Y)⁻¹
  have h1W_inv : (1 - W)⁻¹ = CFC.sqrt Y * X⁻¹ * CFC.sqrt Y := by
    apply Matrix.inv_eq_right_inv
    rw [h1W_eq]
    calc (CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y)
        = (CFC.sqrt Y)⁻¹ * X * ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * X⁻¹ * CFC.sqrt Y := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt Y)⁻¹ * (X * X⁻¹) * CFC.sqrt Y := by
            rw [inv_sqrt_mul_sqrt_eq_one' hY, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, inv_sqrt_mul_sqrt_eq_one' hY]
  exact ⟨hW_herm, hW_lo, h1W_pd, h1W_inv⟩

private lemma trace_one_sub_inv_sq_le_norm_sq {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    {ε : ℝ} (hXY : X ≤ (2 - ε) • Y) :
    let W : Matrix ι ι ℝ := -((CFC.sqrt Y)⁻¹ * (X - Y) * (CFC.sqrt Y)⁻¹)
    ((1 - W)⁻¹ ^ 2).trace ≤ ‖CFC.sqrt Y‖ ^ 4 * ‖X⁻¹‖ ^ 2 := by
  intro W
  obtain ⟨_, _, h1W_pd, h1W_inv⟩ := neg_conj_sub_properties hX hY hXY
  have h1W_inv_t : ((1 - W)⁻¹)ᵀ = (1 - W)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h1W_pd.inv.isHermitian.eq
  have htr : ((1 - W)⁻¹ ^ 2).trace = ‖(1 - W)⁻¹‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_trace_transpose_mul, h1W_inv_t, sq]
  rw [htr, h1W_inv]
  calc ‖CFC.sqrt Y * X⁻¹ * CFC.sqrt Y‖ ^ 2
      ≤ ‖CFC.sqrt Y * X⁻¹‖ ^ 2 * ‖CFC.sqrt Y‖ ^ 2 := frobenius_norm_sq_mul_le _ _
    _ ≤ (‖CFC.sqrt Y‖ ^ 2 * ‖X⁻¹‖ ^ 2) * ‖CFC.sqrt Y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (frobenius_norm_sq_mul_le _ _) (sq_nonneg _)
    _ = ‖CFC.sqrt Y‖ ^ 4 * ‖X⁻¹‖ ^ 2 := by ring

private lemma trace_one_sub_inv_pow_four_le_norm_sq {X Y : Matrix ι ι ℝ} (hX : X.PosDef)
    (hY : Y.PosDef) {ε : ℝ} (hXY : X ≤ (2 - ε) • Y) :
    let W : Matrix ι ι ℝ := -((CFC.sqrt Y)⁻¹ * (X - Y) * (CFC.sqrt Y)⁻¹)
    ((1 - W)⁻¹ ^ 4).trace ≤ ‖CFC.sqrt Y‖ ^ 4 * ‖X⁻¹ * Y * X⁻¹‖ ^ 2 := by
  intro W
  obtain ⟨_, _, h1W_pd, h1W_inv⟩ := neg_conj_sub_properties hX hY hXY
  have h1W_inv_sq_t : ((1 - W)⁻¹ ^ 2)ᵀ = (1 - W)⁻¹ ^ 2 := by
    have h1 := h1W_pd.inv.isHermitian
    rw [sq, Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial, h1.eq]
  have htr : ((1 - W)⁻¹ ^ 4).trace = ‖(1 - W)⁻¹ ^ 2‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_trace_transpose_mul, h1W_inv_sq_t, ← pow_add]
  have hsq : (1 - W)⁻¹ ^ 2 = CFC.sqrt Y * (X⁻¹ * Y * X⁻¹) * CFC.sqrt Y := by
    rw [sq, h1W_inv]
    calc (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y)
        = CFC.sqrt Y * (X⁻¹ * (CFC.sqrt Y * CFC.sqrt Y) * X⁻¹) * CFC.sqrt Y := by
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt Y * (X⁻¹ * Y * X⁻¹) * CFC.sqrt Y := by
            rw [CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]
  rw [htr, hsq]
  calc ‖CFC.sqrt Y * (X⁻¹ * Y * X⁻¹) * CFC.sqrt Y‖ ^ 2
      ≤ ‖CFC.sqrt Y * (X⁻¹ * Y * X⁻¹)‖ ^ 2 * ‖CFC.sqrt Y‖ ^ 2 := frobenius_norm_sq_mul_le _ _
    _ ≤ (‖CFC.sqrt Y‖ ^ 2 * ‖X⁻¹ * Y * X⁻¹‖ ^ 2) * ‖CFC.sqrt Y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (frobenius_norm_sq_mul_le _ _) (sq_nonneg _)
    _ = ‖CFC.sqrt Y‖ ^ 4 * ‖X⁻¹ * Y * X⁻¹‖ ^ 2 := by ring

private lemma aemeasurable_det_entries {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) μ) :
    AEMeasurable (fun ω ↦ (M ω).det) μ := by
  have hdet : (fun ω ↦ (M ω).det) =
      fun ω ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M ω (σ i) i :=
    funext fun ω ↦ by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
    (Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦ hM (σ i) i).const_mul _

private lemma aemeasurable_inv_entries {μ : Measure Ω} {Xhat : Ω → Matrix ι ι ℝ}
    (hXhat_meas : ∀ i j, AEMeasurable (fun ω ↦ Xhat ω i j) μ) :
    ∀ i j, AEMeasurable (fun ω ↦ (Xhat ω)⁻¹ i j) μ := by
  have hdet := aemeasurable_det_entries hXhat_meas
  intro i j
  have hadj : AEMeasurable (fun ω ↦ (Xhat ω).adjugate i j) μ := by
    have heq : (fun ω ↦ (Xhat ω).adjugate i j) =
        fun ω ↦ ((Xhat ω).updateRow j (Pi.single i 1)).det :=
      funext fun ω ↦ Matrix.adjugate_apply _ i j
    rw [heq]
    refine aemeasurable_det_entries fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr
      simpa only [Matrix.updateRow_self] using aemeasurable_const
    · simpa only [Matrix.updateRow_ne hr] using hXhat_meas r c
  have hinv : (fun ω ↦ (Xhat ω)⁻¹ i j) = fun ω ↦ ((Xhat ω).det)⁻¹ * (Xhat ω).adjugate i j :=
    funext fun ω ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hinv]
  exact hdet.inv.mul hadj

private lemma aemeasurable_neg_conj_sub_entries {μ : Measure Ω} (Y : Matrix ι ι ℝ)
    {Xhat : Ω → Matrix ι ι ℝ} (hXhat_meas : ∀ i j, AEMeasurable (fun ω ↦ Xhat ω i j) μ) :
    ∀ i j, AEMeasurable (fun ω ↦ (-((CFC.sqrt Y)⁻¹ * (Xhat ω - Y) * (CFC.sqrt Y)⁻¹)) i j) μ := by
  have hsub : ∀ r c, AEMeasurable (fun ω ↦ (Xhat ω - Y) r c) μ := fun r c ↦
    (hXhat_meas r c).sub aemeasurable_const
  have h1 := aemeasurable_mul_entries (A := fun _ ↦ (CFC.sqrt Y)⁻¹)
    (fun _ _ ↦ aemeasurable_const) hsub
  have h2 := aemeasurable_mul_entries (B := fun _ ↦ (CFC.sqrt Y)⁻¹) h1
    (fun _ _ ↦ aemeasurable_const)
  intro i j
  have heq : (fun ω ↦ (-((CFC.sqrt Y)⁻¹ * (Xhat ω - Y) * (CFC.sqrt Y)⁻¹)) i j) =
      fun ω ↦ (-1 : ℝ) * (((CFC.sqrt Y)⁻¹ * (Xhat ω - Y) * (CFC.sqrt Y)⁻¹) i j) :=
    funext fun ω ↦ by simp [Matrix.neg_apply]
  rw [heq]
  exact (h2 i j).const_mul (-1)

private lemma scalar_geom_tail (lam : ℝ) (hl : 1 - lam ≠ 0) (N : ℕ) :
    (1 - lam)⁻¹ - ∑ k ∈ Finset.range (N + 1), lam ^ k = lam ^ (N + 1) / (1 - lam) := by
  have hgeom : (1 - lam) * ∑ k ∈ Finset.range (N + 1), lam ^ k = 1 - lam ^ (N + 1) := by
    induction N + 1 with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  field_simp [hl]
  linarith

private lemma scalar_denom_tail (lam : ℝ) (hl : 1 - lam ≠ 0) (N : ℕ) :
    ((1 - lam) ^ 2)⁻¹ - ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * lam ^ k =
      (((N : ℝ) + 2) * lam ^ (N + 1) - ((N : ℝ) + 1) * lam ^ (N + 2)) / (1 - lam) ^ 2 := by
  have hsum : (1 - lam) ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * lam ^ k =
      1 - ((N : ℝ) + 2) * lam ^ (N + 1) + ((N : ℝ) + 1) * lam ^ (N + 2) := by
    induction N with
    | zero => simp; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ, pow_succ, pow_succ]
      ring
  have hl2 : (1 - lam) ^ 2 ≠ 0 := pow_ne_zero 2 hl
  field_simp [hl2]
  linarith

private lemma spectral_geom_rem_norm_sq {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (h1W : (1 - W).PosDef) (N : ℕ) :
    ‖(1 - W)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ^ k‖ ^ 2 =
      ∑ i : ι, (hW.eigenvalues i) ^ (2 * (N + 1)) / (1 - hW.eigenvalues i) ^ 2 := by
  let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
  have hinv := one_sub_hermitian_inv_eq_spectral hW h1W
  have hsum : ∑ k ∈ Finset.range (N + 1), W ^ k =
      U * diagonal (fun i ↦ ∑ k ∈ Finset.range (N + 1), hW.eigenvalues i ^ k) * star U := by
    have hterm : ∀ k, W ^ k = U * diagonal (fun i ↦ hW.eigenvalues i ^ k) * star U :=
      fun k ↦ hermitian_pow_eq_spectral hW k
    simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
    congr 2
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdiff : (1 - W)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ^ k =
      U * diagonal (fun i ↦ (1 - hW.eigenvalues i)⁻¹ -
        ∑ k ∈ Finset.range (N + 1), hW.eigenvalues i ^ k) * star U := by
    rw [hinv, hsum, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
  rw [hdiff, frobenius_norm_sq_conj_unitary_diag hW]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalar_geom_tail _ (one_sub_eigenvalue_pos hW h1W i).ne' N, div_pow, ← pow_mul,
    mul_comm (N + 1) 2]

private lemma spectral_denom_rem_norm_sq {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (h1W : (1 - W).PosDef) (N : ℕ) :
    ‖(1 - W)⁻¹ ^ 2 - ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ^ k‖ ^ 2 =
      ∑ i : ι, ((((N : ℝ) + 2) * hW.eigenvalues i ^ (N + 1) -
        ((N : ℝ) + 1) * hW.eigenvalues i ^ (N + 2)) / (1 - hW.eigenvalues i) ^ 2) ^ 2 := by
  let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
  have hsq := one_sub_hermitian_inv_sq_eq_spectral hW h1W
  have hsum : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ^ k =
      U * diagonal (fun i ↦ ∑ k ∈ Finset.range (N + 1),
        ((k : ℝ) + 1) * hW.eigenvalues i ^ k) * star U := by
    have hterm : ∀ k : ℕ, ((k : ℝ) + 1) • W ^ k =
        U * diagonal (fun i ↦ ((k : ℝ) + 1) * hW.eigenvalues i ^ k) * star U := fun k ↦ by
      rw [hermitian_pow_eq_spectral hW k, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j; simp [Matrix.diagonal_apply]
    simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
    congr 2
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdiff : (1 - W)⁻¹ ^ 2 - ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ^ k =
      U * diagonal (fun i ↦ ((1 - hW.eigenvalues i) ^ 2)⁻¹ -
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * hW.eigenvalues i ^ k) * star U := by
    rw [hsq, hsum, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
  rw [hdiff, frobenius_norm_sq_conj_unitary_diag hW]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalar_denom_tail _ (one_sub_eigenvalue_pos hW h1W i).ne' N]

private lemma denom_rem_factor_eq {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    {ε : ℝ} (hXY : X ≤ (2 - ε) • Y) (N : ℕ) :
    let W := -((CFC.sqrt Y)⁻¹ * (X - Y) * (CFC.sqrt Y)⁻¹)
    X⁻¹ * Y * X⁻¹ -
        (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ^ k) * (CFC.sqrt Y)⁻¹ =
      (CFC.sqrt Y)⁻¹ * ((1 - W)⁻¹ ^ 2 -
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ^ k) * (CFC.sqrt Y)⁻¹ := by
  intro W
  obtain ⟨_, _, _, h1W_inv⟩ := neg_conj_sub_properties hX hY hXY
  have hXYX : (CFC.sqrt Y)⁻¹ * (1 - W)⁻¹ ^ 2 * (CFC.sqrt Y)⁻¹ = X⁻¹ * Y * X⁻¹ := by
    rw [sq, h1W_inv]
    calc (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y *
            (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y)) * (CFC.sqrt Y)⁻¹
        = ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * X⁻¹ * (CFC.sqrt Y * CFC.sqrt Y) *
            X⁻¹ * (CFC.sqrt Y * (CFC.sqrt Y)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X⁻¹ * Y * X⁻¹ := by
          rw [inv_sqrt_mul_sqrt_eq_one' hY, sqrt_mul_inv_sqrt_eq_one' hY,
            CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg, Matrix.one_mul, Matrix.mul_one]
  rw [← hXYX, ← Matrix.sub_mul, ← Matrix.mul_sub]

private lemma aemeasurable_denom_rem_entries {μ : Measure Ω} (Y : Matrix ι ι ℝ)
    {Xhat : Ω → Matrix ι ι ℝ} (hXhat_meas : ∀ i j, AEMeasurable (fun ω ↦ Xhat ω i j) μ) (N : ℕ) :
    let W : Ω → Matrix ι ι ℝ := fun ω ↦ -((CFC.sqrt Y)⁻¹ * (Xhat ω - Y) * (CFC.sqrt Y)⁻¹)
    ∀ i j, AEMeasurable (fun ω ↦ ((Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹ -
      (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) *
        (CFC.sqrt Y)⁻¹) i j) μ := by
  intro W
  have hW_meas := aemeasurable_neg_conj_sub_entries Y hXhat_meas
  have hinv_meas := aemeasurable_inv_entries hXhat_meas
  have hXYX_meas := aemeasurable_mul_entries
    (aemeasurable_mul_entries (B := fun _ ↦ Y) hinv_meas (fun _ _ ↦ aemeasurable_const)) hinv_meas
  have hsum_meas : ∀ r c, AEMeasurable (fun ω ↦
      (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) r c) μ := fun r c ↦ by
    have heq : (fun ω ↦ (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) r c) =
        fun ω ↦ ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (W ω ^ k) r c :=
      funext fun ω ↦ by simp [Matrix.sum_apply, Matrix.smul_apply]
    rw [heq]
    exact Finset.aemeasurable_fun_sum _ fun k _ ↦
      (aemeasurable_pow_entries hW_meas k r c).const_mul _
  have hS_meas := aemeasurable_mul_entries (B := fun _ ↦ (CFC.sqrt Y)⁻¹)
    (aemeasurable_mul_entries (A := fun _ ↦ (CFC.sqrt Y)⁻¹)
      (fun _ _ ↦ aemeasurable_const) hsum_meas)
    (fun _ _ ↦ aemeasurable_const)
  intro i j
  exact (hXYX_meas i j).sub (hS_meas i j)

private lemma tendsto_denom_rem_spectral_sum_zero {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    {ε : ℝ} (hε : 0 < ε) (hlo : (-(1 - ε)) • (1 : Matrix ι ι ℝ) ≤ W) (hhi : (1 - W).PosDef) :
    Tendsto (fun N : ℕ ↦ ∑ i : ι,
      ((((N : ℝ) + 2) * hW.eigenvalues i ^ (N + 1) -
        ((N : ℝ) + 1) * hW.eigenvalues i ^ (N + 2)) / (1 - hW.eigenvalues i) ^ 2) ^ 2)
      atTop (𝓝 0) := by
  refine tendsto_finset_sum_zero Finset.univ fun i _ ↦ ?_
  obtain ⟨hge, hlt⟩ := eigenvalues_bounds_of_lo_hi hW hlo hhi i
  have habs_lt : |hW.eigenvalues i| < 1 := abs_lt.mpr ⟨by linarith, hlt⟩
  have ht1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * |hW.eigenvalues i| ^ (N + 1)) atTop (𝓝 0) := by
    have h := (tendsto_k_mul_pow_zero (abs_nonneg _) habs_lt).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have ht2 : Tendsto (fun N : ℕ ↦ |hW.eigenvalues i| ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) habs_lt).comp (tendsto_add_atTop_nat 1)
  have hnum_tend : Tendsto (fun N : ℕ ↦
      |((N : ℝ) + 2) * hW.eigenvalues i ^ (N + 1) -
        ((N : ℝ) + 1) * hW.eigenvalues i ^ (N + 2)|) atTop (𝓝 0) := by
    have hfac : ∀ N : ℕ, |((N : ℝ) + 2) * hW.eigenvalues i ^ (N + 1) -
        ((N : ℝ) + 1) * hW.eigenvalues i ^ (N + 2)| =
        (((N : ℝ) + 1) * |hW.eigenvalues i| ^ (N + 1)) * (1 - hW.eigenvalues i) +
          |hW.eigenvalues i| ^ (N + 1) := fun N ↦ by
      have heq : ((N : ℝ) + 2) * hW.eigenvalues i ^ (N + 1) -
          ((N : ℝ) + 1) * hW.eigenvalues i ^ (N + 2) =
          hW.eigenvalues i ^ (N + 1) * (((N : ℝ) + 1) * (1 - hW.eigenvalues i) + 1) := by
        rw [pow_succ]; ring
      rw [heq, abs_mul, abs_pow,
        abs_of_nonneg (by nlinarith : 0 ≤ ((N : ℝ) + 1) * (1 - hW.eigenvalues i) + 1)]
      ring
    simp_rw [hfac]
    simpa only [zero_mul, add_zero] using (ht1.mul_const (1 - hW.eigenvalues i)).add ht2
  have hsq_eq : (fun N : ℕ ↦
      ((((N : ℝ) + 2) * hW.eigenvalues i ^ (N + 1) -
        ((N : ℝ) + 1) * hW.eigenvalues i ^ (N + 2)) / (1 - hW.eigenvalues i) ^ 2) ^ 2) =
      fun N : ℕ ↦ (|((N : ℝ) + 2) * hW.eigenvalues i ^ (N + 1) -
        ((N : ℝ) + 1) * hW.eigenvalues i ^ (N + 2)| / (1 - hW.eigenvalues i) ^ 2) ^ 2 :=
    funext fun N ↦ by rw [div_pow, div_pow, sq_abs]
  rw [hsq_eq]
  simpa only [zero_div, zero_pow (by norm_num : 2 ≠ 0)] using
    (hnum_tend.div_const ((1 - hW.eigenvalues i) ^ 2)).pow 2

/-- **Lemma 9.1, Series 1 ($L^2_F$ convergence)** (`lem:regionofconvergence`,
`ex_article.tex:762–771`):
For SPD $\mathbf{Y}$, an almost surely SPD random matrix $\hat{\mathbf{X}} \preceq (2 - \varepsilon)
\mathbf{Y}$ ($\varepsilon > 0$) with $\mathbb{E}\|\hat{\mathbf{X}}^{-1}\|_F^2 < \infty$, the Neumann
series $\mathbf{Y}^{-1/2} \sum_{k=0}^N (-\mathbf{Y}^{-1/2}(\hat{\mathbf{X}} - \mathbf{Y})
\mathbf{Y}^{-1/2})^k \mathbf{Y}^{-1/2}$ converges to $\hat{\mathbf{X}}^{-1}$ in mean-squared
Frobenius norm. -/
theorem region_of_convergence_L2 {μ : Measure Ω}
    {Y : Matrix ι ι ℝ} (hY : Y.PosDef)
    {Xhat : Ω → Matrix ι ι ℝ}
    (hXhat_ae : ∀ᵐ ω ∂μ, (Xhat ω).PosDef)
    (hXhat_meas : ∀ i j, AEMeasurable (fun ω ↦ Xhat ω i j) μ)
    {ε : ℝ} (hε : 0 < ε)
    (hXhat_le : ∀ᵐ ω ∂μ, Xhat ω ≤ (2 - ε) • Y)
    (hInt : Integrable (fun ω ↦ ‖(Xhat ω)⁻¹‖ ^ 2) μ) :
    let W : Ω → Matrix ι ι ℝ := fun ω ↦ -((CFC.sqrt Y)⁻¹ * (Xhat ω - Y) * (CFC.sqrt Y)⁻¹)
    Tendsto (fun N : ℕ ↦
      ∫ ω, ‖(Xhat ω)⁻¹ -
        (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), W ω ^ k) * (CFC.sqrt Y)⁻¹‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  intro W
  let SYinv := (CFC.sqrt Y)⁻¹
  let S : ℕ → Ω → Matrix ι ι ℝ := fun N ω ↦
    (Xhat ω)⁻¹ - SYinv * (∑ k ∈ Finset.range (N + 1), W ω ^ k) * SYinv
  let R : ℕ → Ω → ℝ := fun N ω ↦ ‖S N ω‖ ^ 2
  have hW_meas := aemeasurable_neg_conj_sub_entries Y hXhat_meas
  have hinv_meas := aemeasurable_inv_entries hXhat_meas
  have hR_meas : ∀ N : ℕ, AEStronglyMeasurable (R N) μ := fun N ↦ by
    have hsum_meas : ∀ r c, AEMeasurable (fun ω ↦
        (∑ k ∈ Finset.range (N + 1), W ω ^ k) r c) μ := fun r c ↦ by
      have heq : (fun ω ↦ (∑ k ∈ Finset.range (N + 1), W ω ^ k) r c) =
          fun ω ↦ ∑ k ∈ Finset.range (N + 1), (W ω ^ k) r c :=
        funext fun ω ↦ by simp [Matrix.sum_apply]
      rw [heq]
      exact Finset.aemeasurable_fun_sum _ fun k _ ↦ aemeasurable_pow_entries hW_meas k r c
    have h2 := aemeasurable_mul_entries (B := fun _ ↦ SYinv)
      (aemeasurable_mul_entries (A := fun _ ↦ SYinv) (fun _ _ ↦ aemeasurable_const) hsum_meas)
      (fun _ _ ↦ aemeasurable_const)
    have hsum : R N = fun ω ↦ ∑ i : ι, ∑ j : ι, (S N ω i j) ^ 2 :=
      funext fun ω ↦ frobenius_norm_sq_eq_sum_sq _
    rw [hsum]
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
      ((hinv_meas i j).sub (h2 i j)).pow_const 2).aestronglyMeasurable
  have hfactor : ∀ N : ℕ, ∀ᵐ ω ∂μ,
      S N ω = SYinv * ((1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k) * SYinv := fun N ↦ by
    filter_upwards [hXhat_ae, hXhat_le] with ω hX hle
    obtain ⟨_, _, _, h1W_inv⟩ := neg_conj_sub_properties hX hY hle
    have hXinv : SYinv * (1 - W ω)⁻¹ * SYinv = (Xhat ω)⁻¹ := by
      rw [h1W_inv]
      simp only [SYinv, ← Matrix.mul_assoc]
      rw [inv_sqrt_mul_sqrt_eq_one' hY, Matrix.one_mul, Matrix.mul_assoc,
        sqrt_mul_inv_sqrt_eq_one' hY, Matrix.mul_one]
    simp only [S]
    rw [← hXinv, ← Matrix.sub_mul, ← Matrix.mul_sub]
  let C : ℝ := ‖SYinv‖ ^ 4 * ‖CFC.sqrt Y‖ ^ 4
  have hbound : ∀ N : ℕ, ∀ᵐ ω ∂μ, ‖R N ω‖ ≤ C * ‖(Xhat ω)⁻¹‖ ^ 2 := fun N ↦ by
    filter_upwards [hXhat_ae, hXhat_le, hfactor N] with ω hX hle hfac
    obtain ⟨hWh, hlo, hhi, _⟩ := neg_conj_sub_properties hX hY hle
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [hfac]
    have hmul : ‖SYinv * ((1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k) * SYinv‖ ^ 2 ≤
        ‖SYinv‖ ^ 4 * ‖(1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k‖ ^ 2 := by
      calc ‖SYinv * ((1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k) * SYinv‖ ^ 2
          ≤ ‖SYinv * ((1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k)‖ ^ 2 * ‖SYinv‖ ^ 2 :=
            frobenius_norm_sq_mul_le _ _
        _ ≤ (‖SYinv‖ ^ 2 * ‖(1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k‖ ^ 2) *
              ‖SYinv‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (frobenius_norm_sq_mul_le _ _) (sq_nonneg _)
        _ = ‖SYinv‖ ^ 4 * ‖(1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k‖ ^ 2 := by ring
    have hspec_le : ‖(1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k‖ ^ 2 ≤
        ((1 - W ω)⁻¹ ^ 2).trace := by
      rw [spectral_geom_rem_norm_sq hWh hhi N, trace_one_sub_inv_sq hWh hhi]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨hge, hlt⟩ := eigenvalues_bounds_of_lo_hi hWh hlo hhi i
      have habs : |hWh.eigenvalues i| ≤ 1 := abs_le.mpr ⟨by linarith, hlt.le⟩
      have hpow : hWh.eigenvalues i ^ (2 * (N + 1)) ≤ 1 := by
        rw [pow_mul]
        have hsq : hWh.eigenvalues i ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (hWh.eigenvalues i)]
        exact pow_le_one₀ (sq_nonneg _) hsq
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) hpow
    calc ‖SYinv * ((1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k) * SYinv‖ ^ 2
        ≤ ‖SYinv‖ ^ 4 * ((1 - W ω)⁻¹ ^ 2).trace :=
          hmul.trans (mul_le_mul_of_nonneg_left hspec_le (by positivity))
      _ ≤ ‖SYinv‖ ^ 4 * (‖CFC.sqrt Y‖ ^ 4 * ‖(Xhat ω)⁻¹‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (trace_one_sub_inv_sq_le_norm_sq hX hY hle) (by positivity)
      _ = C * ‖(Xhat ω)⁻¹‖ ^ 2 := by simp only [C]; ring
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ R N ω) atTop (𝓝 0) := by
    filter_upwards [hXhat_ae, hXhat_le] with ω hX hle
    obtain ⟨hWh, hlo, hhi, h1W_inv⟩ := neg_conj_sub_properties hX hY hle
    have hXinv : SYinv * (1 - W ω)⁻¹ * SYinv = (Xhat ω)⁻¹ := by
      rw [h1W_inv]
      simp only [SYinv, ← Matrix.mul_assoc]
      rw [inv_sqrt_mul_sqrt_eq_one' hY, Matrix.one_mul, Matrix.mul_assoc,
        sqrt_mul_inv_sqrt_eq_one' hY, Matrix.mul_one]
    refine squeeze_zero (fun N ↦ sq_nonneg ‖S N ω‖)
      (g := fun N ↦ ‖SYinv‖ ^ 4 * ∑ i : ι,
        (hWh.eigenvalues i ^ 2) ^ (N + 1) / (1 - hWh.eigenvalues i) ^ 2)
      (fun N ↦ ?_) ?_
    · simp only [R, S]
      rw [← hXinv, ← Matrix.sub_mul, ← Matrix.mul_sub]
      calc ‖SYinv * ((1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k) * SYinv‖ ^ 2
          ≤ ‖SYinv * ((1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k)‖ ^ 2 * ‖SYinv‖ ^ 2 :=
            frobenius_norm_sq_mul_le _ _
        _ ≤ (‖SYinv‖ ^ 2 * ‖(1 - W ω)⁻¹ - ∑ k ∈ Finset.range (N + 1), W ω ^ k‖ ^ 2) *
              ‖SYinv‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (frobenius_norm_sq_mul_le _ _) (sq_nonneg _)
        _ = ‖SYinv‖ ^ 4 * ∑ i : ι,
              (hWh.eigenvalues i ^ 2) ^ (N + 1) / (1 - hWh.eigenvalues i) ^ 2 := by
            rw [spectral_geom_rem_norm_sq hWh hhi N]
            simp_rw [pow_mul]; ring
    · have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ i : ι,
          (hWh.eigenvalues i ^ 2) ^ (N + 1) / (1 - hWh.eigenvalues i) ^ 2) atTop (𝓝 0) := by
        refine tendsto_finset_sum_zero Finset.univ fun i _ ↦ ?_
        obtain ⟨hge, hlt⟩ := eigenvalues_bounds_of_lo_hi hWh hlo hhi i
        have hsq_lt : hWh.eigenvalues i ^ 2 < 1 := by
          have habs : |hWh.eigenvalues i| < 1 := abs_lt.mpr ⟨by linarith, hlt⟩
          rw [← sq_abs]; nlinarith [abs_nonneg (hWh.eigenvalues i)]
        have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hsq_lt).comp
          (tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def, zero_div] using ht.div_const ((1 - hWh.eigenvalues i) ^ 2)
      simpa only [mul_zero] using hsum_tend.const_mul (‖SYinv‖ ^ 4)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun ω ↦ C * ‖(Xhat ω)⁻¹‖ ^ 2)
      hR_meas (hInt.const_mul C) hbound hlim

/-- **Lemma 9.1, Series 2 ($L^1_F$ convergence under $\mathbb{E}[\hat{\mathbf{X}}^{-2}] < \infty$)**
(`ex_article.tex:767, 807`):
Under the exact second-moment hypothesis $\mathbb{E}\|\hat{\mathbf{X}}^{-1}\|_F^2 < \infty$ of
Lemma 9.1, the Cauchy-product series $\mathbf{Y}^{-1/2} \sum_{k=0}^N (k + 1) \hat{\mathbf{W}}^k
\mathbf{Y}^{-1/2}$ converges to $\hat{\mathbf{X}}^{-1} \mathbf{Y} \hat{\mathbf{X}}^{-1}$ in mean
Frobenius norm ($L^1_F$), justifying the term-by-term trace interchange in Section 9
(`ex_article.tex:800–807`). -/
theorem region_of_convergence_denom_L1 {μ : Measure Ω}
    {Y : Matrix ι ι ℝ} (hY : Y.PosDef)
    {Xhat : Ω → Matrix ι ι ℝ}
    (hXhat_ae : ∀ᵐ ω ∂μ, (Xhat ω).PosDef)
    (hXhat_meas : ∀ i j, AEMeasurable (fun ω ↦ Xhat ω i j) μ)
    {ε : ℝ} (hε : 0 < ε)
    (hXhat_le : ∀ᵐ ω ∂μ, Xhat ω ≤ (2 - ε) • Y)
    (hInt : Integrable (fun ω ↦ ‖(Xhat ω)⁻¹‖ ^ 2) μ) :
    let W : Ω → Matrix ι ι ℝ := fun ω ↦ -((CFC.sqrt Y)⁻¹ * (Xhat ω - Y) * (CFC.sqrt Y)⁻¹)
    Tendsto (fun N : ℕ ↦
      ∫ ω, ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹ -
        (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) *
          (CFC.sqrt Y)⁻¹‖ ∂μ)
      atTop (𝓝 0) := by
  intro W
  let SYinv := (CFC.sqrt Y)⁻¹
  let S : ℕ → Ω → Matrix ι ι ℝ := fun N ω ↦
    (Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹ -
      SYinv * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv
  let R : ℕ → Ω → ℝ := fun N ω ↦ ‖S N ω‖
  have hR_meas : ∀ N : ℕ, AEStronglyMeasurable (R N) μ := fun N ↦ by
    have hS_meas := aemeasurable_denom_rem_entries Y hXhat_meas N
    have hnorm : R N = fun ω ↦ Real.sqrt (∑ i : ι, ∑ j : ι, (S N ω i j) ^ 2) := funext fun ω ↦ by
      simp only [R, ← frobenius_norm_sq_eq_sum_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
        (hS_meas i j).pow_const 2)).aestronglyMeasurable
  let M_ε : ℝ := max 2 (2 / ε + 1)
  let C : ℝ := ‖SYinv‖ ^ 2 * M_ε * ‖CFC.sqrt Y‖ ^ 4
  have hbound : ∀ N : ℕ, ∀ᵐ ω ∂μ, ‖R N ω‖ ≤ C * ‖(Xhat ω)⁻¹‖ ^ 2 := fun N ↦ by
    filter_upwards [hXhat_ae, hXhat_le] with ω hX hle
    obtain ⟨hWh, hlo, hhi, _⟩ := neg_conj_sub_properties hX hY hle
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hfac := denom_rem_factor_eq hX hY hle N
    change ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹ -
      (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * (CFC.sqrt Y)⁻¹‖ ≤ _
    rw [hfac]
    change ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
      ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖ ≤ _
    have hmul : ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖ ≤
        ‖SYinv‖ ^ 2 * ‖(1 - W ω)⁻¹ ^ 2 -
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖ := by
      calc ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖
          ≤ ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k)‖ * ‖SYinv‖ :=
            frobenius_norm_mul_le _ _
        _ ≤ (‖SYinv‖ * ‖(1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖) * ‖SYinv‖ :=
            mul_le_mul_of_nonneg_right (frobenius_norm_mul_le _ _) (norm_nonneg _)
        _ = ‖SYinv‖ ^ 2 * ‖(1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖ := by ring
    have hspec_le : ‖(1 - W ω)⁻¹ ^ 2 -
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖ ≤
        M_ε * ((1 - W ω)⁻¹ ^ 2).trace := by
      rw [← Real.sqrt_sq (norm_nonneg _), spectral_denom_rem_norm_sq hWh hhi N,
        trace_one_sub_inv_sq hWh hhi, Finset.mul_sum]
      refine (sqrt_sum_sq_le_sum_abs _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      obtain ⟨hge, hlt⟩ := eigenvalues_bounds_of_lo_hi hWh hlo hhi i
      rw [abs_div, abs_of_nonneg (sq_nonneg (1 - hWh.eigenvalues i))]
      exact scalar_denom_rem_abs_le hε hge hlt N
    have hM_nn : 0 ≤ M_ε := le_trans (by norm_num) (le_max_left _ _)
    calc ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
            ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖
        ≤ ‖SYinv‖ ^ 2 * (M_ε * ((1 - W ω)⁻¹ ^ 2).trace) :=
          hmul.trans (mul_le_mul_of_nonneg_left hspec_le (sq_nonneg _))
      _ ≤ ‖SYinv‖ ^ 2 * (M_ε * (‖CFC.sqrt Y‖ ^ 4 * ‖(Xhat ω)⁻¹‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (trace_one_sub_inv_sq_le_norm_sq hX hY hle) hM_nn)
            (sq_nonneg _)
      _ = C * ‖(Xhat ω)⁻¹‖ ^ 2 := by simp only [C]; ring
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ R N ω) atTop (𝓝 0) := by
    filter_upwards [hXhat_ae, hXhat_le] with ω hX hle
    obtain ⟨hWh, hlo, hhi, _⟩ := neg_conj_sub_properties hX hY hle
    refine squeeze_zero (f := fun N : ℕ ↦ R N ω)
      (g := fun N : ℕ ↦ ‖SYinv‖ ^ 2 * Real.sqrt (∑ i : ι,
        ((((N : ℝ) + 2) * hWh.eigenvalues i ^ (N + 1) -
          ((N : ℝ) + 1) * hWh.eigenvalues i ^ (N + 2)) / (1 - hWh.eigenvalues i) ^ 2) ^ 2))
      (fun N ↦ norm_nonneg (S N ω)) (fun N ↦ ?_) ?_
    · change ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹ -
        (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) *
          (CFC.sqrt Y)⁻¹‖ ≤ _
      rw [denom_rem_factor_eq hX hY hle N]
      change ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖ ≤ _
      calc ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖
          ≤ ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k)‖ * ‖SYinv‖ :=
            frobenius_norm_mul_le _ _
        _ ≤ (‖SYinv‖ * ‖(1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖) * ‖SYinv‖ :=
            mul_le_mul_of_nonneg_right (frobenius_norm_mul_le _ _) (norm_nonneg _)
        _ = ‖SYinv‖ ^ 2 * Real.sqrt (∑ i : ι,
              ((((N : ℝ) + 2) * hWh.eigenvalues i ^ (N + 1) -
                ((N : ℝ) + 1) * hWh.eigenvalues i ^ (N + 2)) /
                (1 - hWh.eigenvalues i) ^ 2) ^ 2) := by
            have hmid : ‖(1 - W ω)⁻¹ ^ 2 -
                ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖ =
                Real.sqrt (∑ i : ι,
                  ((((N : ℝ) + 2) * hWh.eigenvalues i ^ (N + 1) -
                    ((N : ℝ) + 1) * hWh.eigenvalues i ^ (N + 2)) /
                    (1 - hWh.eigenvalues i) ^ 2) ^ 2) := by
              rw [← Real.sqrt_sq (norm_nonneg _), spectral_denom_rem_norm_sq hWh hhi N]
            rw [hmid]; ring
    · have hsqrt_tend := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_denom_rem_spectral_sum_zero hWh hε hlo hhi)
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        hsqrt_tend.const_mul (‖SYinv‖ ^ 2)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun ω ↦ C * ‖(Xhat ω)⁻¹‖ ^ 2)
      hR_meas (hInt.const_mul C) hbound hlim

/-- **Lemma 9.1, Series 2 ($L^2_F$ convergence under fourth inverse moment)**
(`lem:regionofconvergence`, `ex_article.tex:762–771`):
Under the repaired fourth-moment condition
$\mathbb{E}\|\hat{\mathbf{X}}^{-1} \mathbf{Y} \hat{\mathbf{X}}^{-1}\|_F^2 < \infty$, the
Cauchy-product series $\mathbf{Y}^{-1/2} \sum_{k=0}^N (k + 1) \hat{\mathbf{W}}^k \mathbf{Y}^{-1/2}$
converges to $\hat{\mathbf{X}}^{-1} \mathbf{Y} \hat{\mathbf{X}}^{-1}$ in mean-squared Frobenius
norm ($L^2_F$). -/
theorem region_of_convergence_denom_L2 {μ : Measure Ω}
    {Y : Matrix ι ι ℝ} (hY : Y.PosDef)
    {Xhat : Ω → Matrix ι ι ℝ}
    (hXhat_ae : ∀ᵐ ω ∂μ, (Xhat ω).PosDef)
    (hXhat_meas : ∀ i j, AEMeasurable (fun ω ↦ Xhat ω i j) μ)
    {ε : ℝ} (hε : 0 < ε)
    (hXhat_le : ∀ᵐ ω ∂μ, Xhat ω ≤ (2 - ε) • Y)
    (hInt4 : Integrable (fun ω ↦ ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹‖ ^ 2) μ) :
    let W : Ω → Matrix ι ι ℝ := fun ω ↦ -((CFC.sqrt Y)⁻¹ * (Xhat ω - Y) * (CFC.sqrt Y)⁻¹)
    Tendsto (fun N : ℕ ↦
      ∫ ω, ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹ -
        (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) *
          (CFC.sqrt Y)⁻¹‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  intro W
  let SYinv := (CFC.sqrt Y)⁻¹
  let S : ℕ → Ω → Matrix ι ι ℝ := fun N ω ↦
    (Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹ -
      SYinv * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv
  let R : ℕ → Ω → ℝ := fun N ω ↦ ‖S N ω‖ ^ 2
  have hR_meas : ∀ N : ℕ, AEStronglyMeasurable (R N) μ := fun N ↦ by
    have hS_meas := aemeasurable_denom_rem_entries Y hXhat_meas N
    have hnorm : R N = fun ω ↦ ∑ i : ι, ∑ j : ι, (S N ω i j) ^ 2 :=
      funext fun ω ↦ frobenius_norm_sq_eq_sum_sq _
    rw [hnorm]
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
      (hS_meas i j).pow_const 2).aestronglyMeasurable
  let M_ε : ℝ := max 2 (2 / ε + 1)
  let C : ℝ := ‖SYinv‖ ^ 4 * M_ε ^ 2 * ‖CFC.sqrt Y‖ ^ 4
  have hbound : ∀ N : ℕ, ∀ᵐ ω ∂μ, ‖R N ω‖ ≤ C * ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹‖ ^ 2 := fun N ↦ by
    filter_upwards [hXhat_ae, hXhat_le] with ω hX hle
    obtain ⟨hWh, hlo, hhi, _⟩ := neg_conj_sub_properties hX hY hle
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hfac := denom_rem_factor_eq hX hY hle N
    change ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹ -
      (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) *
        (CFC.sqrt Y)⁻¹‖ ^ 2 ≤ _
    rw [hfac]
    change ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
      ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖ ^ 2 ≤ _
    have hmul : ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖ ^ 2 ≤
        ‖SYinv‖ ^ 4 * ‖(1 - W ω)⁻¹ ^ 2 -
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖ ^ 2 := by
      calc ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖ ^ 2
          ≤ ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k)‖ ^ 2 * ‖SYinv‖ ^ 2 :=
            frobenius_norm_sq_mul_le _ _
        _ ≤ (‖SYinv‖ ^ 2 * ‖(1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖ ^ 2) * ‖SYinv‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (frobenius_norm_sq_mul_le _ _) (sq_nonneg _)
        _ = ‖SYinv‖ ^ 4 * ‖(1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖ ^ 2 := by ring
    have hspec_le : ‖(1 - W ω)⁻¹ ^ 2 -
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖ ^ 2 ≤
        M_ε ^ 2 * ((1 - W ω)⁻¹ ^ 4).trace := by
      rw [spectral_denom_rem_norm_sq hWh hhi N, trace_one_sub_inv_pow_four hWh hhi, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨hge, hlt⟩ := eigenvalues_bounds_of_lo_hi hWh hlo hhi i
      have h1 := scalar_denom_rem_abs_le hε hge hlt N
      have hsq : (|((N : ℝ) + 2) * hWh.eigenvalues i ^ (N + 1) -
          ((N : ℝ) + 1) * hWh.eigenvalues i ^ (N + 2)| / (1 - hWh.eigenvalues i) ^ 2) ^ 2 ≤
          (M_ε * ((1 - hWh.eigenvalues i) ^ 2)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hlhs : ((((N : ℝ) + 2) * hWh.eigenvalues i ^ (N + 1) -
          ((N : ℝ) + 1) * hWh.eigenvalues i ^ (N + 2)) / (1 - hWh.eigenvalues i) ^ 2) ^ 2 =
          (|((N : ℝ) + 2) * hWh.eigenvalues i ^ (N + 1) -
            ((N : ℝ) + 1) * hWh.eigenvalues i ^ (N + 2)| / (1 - hWh.eigenvalues i) ^ 2) ^ 2 := by
        rw [div_pow, div_pow, sq_abs]
      rw [hlhs]
      calc _ ≤ (M_ε * ((1 - hWh.eigenvalues i) ^ 2)⁻¹) ^ 2 := hsq
        _ = M_ε ^ 2 * ((1 - hWh.eigenvalues i) ^ 4)⁻¹ := by
            rw [mul_pow, inv_pow]; ring
    calc ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
            ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖ ^ 2
        ≤ ‖SYinv‖ ^ 4 * (M_ε ^ 2 * ((1 - W ω)⁻¹ ^ 4).trace) :=
          hmul.trans (mul_le_mul_of_nonneg_left hspec_le (by positivity))
      _ ≤ ‖SYinv‖ ^ 4 * (M_ε ^ 2 * (‖CFC.sqrt Y‖ ^ 4 * ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (trace_one_sub_inv_pow_four_le_norm_sq hX hY hle)
              (sq_nonneg _))
            (by positivity)
      _ = C * ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹‖ ^ 2 := by simp only [C]; ring
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ R N ω) atTop (𝓝 0) := by
    filter_upwards [hXhat_ae, hXhat_le] with ω hX hle
    obtain ⟨hWh, hlo, hhi, _⟩ := neg_conj_sub_properties hX hY hle
    refine squeeze_zero (f := fun N : ℕ ↦ R N ω)
      (g := fun N : ℕ ↦ ‖SYinv‖ ^ 4 * ∑ i : ι,
        ((((N : ℝ) + 2) * hWh.eigenvalues i ^ (N + 1) -
          ((N : ℝ) + 1) * hWh.eigenvalues i ^ (N + 2)) / (1 - hWh.eigenvalues i) ^ 2) ^ 2)
      (fun N ↦ sq_nonneg ‖S N ω‖) (fun N ↦ ?_) ?_
    · change ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹ -
        (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) *
          (CFC.sqrt Y)⁻¹‖ ^ 2 ≤ _
      rw [denom_rem_factor_eq hX hY hle N]
      change ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖ ^ 2 ≤ _
      calc ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k) * SYinv‖ ^ 2
          ≤ ‖SYinv * ((1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k)‖ ^ 2 * ‖SYinv‖ ^ 2 :=
            frobenius_norm_sq_mul_le _ _
        _ ≤ (‖SYinv‖ ^ 2 * ‖(1 - W ω)⁻¹ ^ 2 -
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W ω ^ k‖ ^ 2) * ‖SYinv‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (frobenius_norm_sq_mul_le _ _) (sq_nonneg _)
        _ = ‖SYinv‖ ^ 4 * ∑ i : ι,
              ((((N : ℝ) + 2) * hWh.eigenvalues i ^ (N + 1) -
                ((N : ℝ) + 1) * hWh.eigenvalues i ^ (N + 2)) /
                (1 - hWh.eigenvalues i) ^ 2) ^ 2 := by
            rw [spectral_denom_rem_norm_sq hWh hhi N]; ring
    · simpa only [mul_zero] using
        (tendsto_denom_rem_spectral_sum_zero hWh hε hlo hhi).const_mul (‖SYinv‖ ^ 4)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun ω ↦ C * ‖(Xhat ω)⁻¹ * Y * (Xhat ω)⁻¹‖ ^ 2)
      hR_meas (hInt4.const_mul C) hbound hlim

end RegionOfConvergenceL2

/-! ### Counterexamples to Local Defects in Literal Lemma 9.1 -/

section Lemma91Counterexamples

/-- **Counterexample to the literal $\hat{\mathbf{X}}^{-2}$ left-hand side of Lemma 9.1**
(`ex_article.tex:767`):
For $2 \times 2$ SPD matrices $\mathbf{X} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and
$\mathbf{Y} = \begin{pmatrix} 3 & 0 \\ 0 & 2 \end{pmatrix}$ satisfying $\mathbf{X} \prec 2
\mathbf{Y}$, the true Cauchy-product limit $\mathbf{X}^{-1} \mathbf{Y} \mathbf{X}^{-1}$ differs
from $\mathbf{X}^{-2}$ ($14/9 \neq 5/9$ in the $(0,0)$ entry). -/
theorem literalLem9_1_lhs_counterexample :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 2]
    X.PosDef ∧ Y.PosDef ∧ (2 • Y - X).PosDef ∧ X⁻¹ * Y * X⁻¹ ≠ X⁻¹ ^ 2 := by
  intro X Y
  have hX : X.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [X], ?_⟩
    intro x hx
    have hq : star x ⬝ᵥ X *ᵥ x = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [X, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
      have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 1)]
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  have hY : Y.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Y], ?_⟩
    intro x hx
    have hq : star x ⬝ᵥ Y *ᵥ x = 3 * (x 0) ^ 2 + 2 * (x 1) ^ 2 := by
      simp [Y, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
      have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1)]
  have h2YX : (2 • Y - X).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y], ?_⟩
    intro x hx
    have hq : star x ⬝ᵥ (2 • Y - X) *ᵥ x = 3 * (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1) ^ 2 := by
      simp [X, Y, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
      have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 - x 1)]
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
  have hXinv : X⁻¹ = !![2 / 3, -(1 / 3); -(1 / 3), 2 / 3] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hX, hY, h2YX, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [hXinv, sq] at h00
  simp [Y, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

/-- **Counterexample to $L^2_F$ convergence of Lemma 9.1 Series 2 under $\mathbb{E}[\hat{\mathbf{X}}
^{-2}] < \infty$ alone** (`ex_article.tex:763–770`):
On $\mathbb{N}$ with geometric probability weights $p_m = \tfrac{7}{8} (\tfrac{1}{8})^m$,
$\mathbf{Y} = \mathbf{I}_1$, and $\hat{\mathbf{X}}(m) = 2^{-m} \mathbf{I}_1$, we have
$0 \prec \hat{\mathbf{X}} \preceq (2 - \tfrac{1}{2}) \mathbf{Y}$ everywhere and
$\mathbb{E}\|\hat{\mathbf{X}}^{-1}\|_F^2 = 7/4 < \infty$, yet for every truncation order $N \in
\mathbb{N}$ the squared Frobenius remainder
$\|\hat{\mathbf{X}}^{-1} \mathbf{Y} \hat{\mathbf{X}}^{-1} - \mathbf{S}_N\|_F^2$ is not
integrable. -/
theorem literalLem9_1_fourthMoment_counterexample :
    let w : ℕ → ENNReal := fun m ↦ ENNReal.ofReal ((7 / 8 : ℝ) * (1 / 8 : ℝ) ^ m)
    let D : Measure ℕ := Measure.count.withDensity w
    let Y : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Xhat : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun m ↦ ((2 : ℝ)⁻¹ ^ m) • 1
    let W : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun m ↦ -((CFC.sqrt Y)⁻¹ * (Xhat m - Y) * (CFC.sqrt Y)⁻¹)
    IsProbabilityMeasure D ∧ Y.PosDef ∧ (∀ m, (Xhat m).PosDef) ∧
      (∀ m, Xhat m ≤ (2 - (1 / 2 : ℝ)) • Y) ∧
      Integrable (fun m ↦ ‖(Xhat m)⁻¹‖ ^ 2) D ∧
      ∀ N : ℕ, ¬ Integrable (fun m ↦
        ‖(Xhat m)⁻¹ * Y * (Xhat m)⁻¹ -
          (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W m ^ k) *
            (CFC.sqrt Y)⁻¹‖ ^ 2) D := by
  intro w D Y Xhat W
  have hw_meas : Measurable w := Measurable.of_discrete
  have hD_prob : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
    have hsum : HasSum (fun m : ℕ ↦ (7 / 8 : ℝ) * (1 / 8 : ℝ) ^ m) 1 := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num : (1 / 8 : ℝ) < 1)).mul_left (7 / 8 : ℝ)
      simpa only [show (7 / 8 : ℝ) * (1 - 1 / 8)⁻¹ = 1 by norm_num] using h
    have htsum : ∑' m : ℕ, w m = ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum.summable, hsum.tsum_eq]
    simpa only [ENNReal.ofReal_one] using htsum
  have hY : Y.PosDef := Matrix.PosDef.one
  have hXhat_pd : ∀ m, (Xhat m).PosDef := fun m ↦
    Matrix.PosDef.one.smul (by positivity)
  have hXhat_le : ∀ m, Xhat m ≤ (2 - (1 / 2 : ℝ)) • Y := fun m ↦ by
    rw [Matrix.le_iff]
    have hpow : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hdiff : (2 - (1 / 2 : ℝ)) • Y - Xhat m = ((3 / 2 : ℝ) - (2 : ℝ)⁻¹ ^ m) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [Y, Xhat, ← sub_smul]; norm_num
    rw [hdiff]
    exact Matrix.PosSemidef.one.smul (by linarith)
  have hXinv : ∀ m : ℕ, (Xhat m)⁻¹ = ((2 : ℝ) ^ m) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun m ↦ by
    apply Matrix.inv_eq_right_inv
    have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
    simp only [Xhat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← mul_pow,
      h2, one_pow, one_smul]
  have hnorm_smul1 : ∀ c : ℝ, ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := fun c ↦ by
    have hsq : ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 = c ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  have hInt2 : Integrable (fun m ↦ ‖(Xhat m)⁻¹‖ ^ 2) D := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_withDensity_eq_lintegral_mul _ hw_meas
      (Measurable.of_discrete.eNorm), lintegral_count]
    simp only [Pi.mul_apply]
    have hterm : (fun m : ℕ ↦ w m * ‖‖(Xhat m)⁻¹‖ ^ 2‖ₑ) =
        fun m ↦ ENNReal.ofReal ((7 / 8 : ℝ) * (1 / 2 : ℝ) ^ m) := funext fun m ↦ by
      rw [hXinv m, hnorm_smul1, sq_abs, Real.eNorm_of_nonneg (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : (1 / 8 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 = (1 / 2 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num
      linarith [hpow]
    rw [hterm]
    have hsum : Summable (fun m : ℕ ↦ (7 / 8 : ℝ) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  refine ⟨hD_prob, hY, hXhat_pd, hXhat_le, hInt2, ?_⟩
  intro N hIntN
  have hfin := hIntN.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm, lintegral_withDensity_eq_lintegral_mul _ hw_meas
    (Measurable.of_discrete.eNorm), lintegral_count] at hfin
  simp only [Pi.mul_apply] at hfin
  have hW_eq : ∀ m : ℕ, W m = (1 - (2 : ℝ)⁻¹ ^ m) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun m ↦ by
    simp only [W, Y, Xhat, CFC.sqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j; simp
  have hsum_eq : ∀ m : ℕ,
      (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W m ^ k) * (CFC.sqrt Y)⁻¹ =
        (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (1 - (2 : ℝ)⁻¹ ^ m) ^ k) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun m ↦ by
    simp only [Y, CFC.sqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one]
    have hpow : ∀ k : ℕ, W m ^ k = ((1 - (2 : ℝ)⁻¹ ^ m) ^ k) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun k ↦ by
      rw [hW_eq m, smul_pow, one_pow]
    simp_rw [hpow, smul_smul, ← Finset.sum_smul]
  let B : ℝ := ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1)
  have hS_le : ∀ m : ℕ,
      ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (1 - (2 : ℝ)⁻¹ ^ m) ^ k ≤ B := fun m ↦ by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h0 : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ m := by
      have : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h1 : 1 - (2 : ℝ)⁻¹ ^ m ≤ 1 := by
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
      linarith
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)
  have hbig : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal (7 / 32 : ℝ) ≤ w m * ‖‖(Xhat m)⁻¹ * Y * (Xhat m)⁻¹ -
        (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W m ^ k) *
          (CFC.sqrt Y)⁻¹‖ ^ 2‖ₑ := by
    have h4_tend : Tendsto (fun m : ℕ ↦ (4 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)
    filter_upwards [h4_tend.eventually_ge_atTop (2 * B)] with m hm
    have hmat_diff : (Xhat m)⁻¹ * Y * (Xhat m)⁻¹ -
        (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W m ^ k) * (CFC.sqrt Y)⁻¹ =
        ((4 : ℝ) ^ m - ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (1 - (2 : ℝ)⁻¹ ^ m) ^ k) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hXinv m, hsum_eq m]
      simp only [Y, Matrix.mul_one, Matrix.mul_smul, smul_smul, ← sub_smul]
      congr 1
      have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      linarith
    rw [hmat_diff, hnorm_smul1, sq_abs, Real.eNorm_of_nonneg (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff_ge : (1 / 2 : ℝ) * (4 : ℝ) ^ m ≤
        (4 : ℝ) ^ m - ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (1 - (2 : ℝ)⁻¹ ^ m) ^ k := by
      linarith [hS_le m]
    have hsq_ge : (1 / 4 : ℝ) * (16 : ℝ) ^ m ≤
        ((4 : ℝ) ^ m - ∑ k ∈ Finset.range (N + 1),
          ((k : ℝ) + 1) * (1 - (2 : ℝ)⁻¹ ^ m) ^ k) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hdiff_ge 2
      have h16 : ((1 / 2 : ℝ) * (4 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) * (16 : ℝ) ^ m := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      linarith
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hprod : (7 / 8 : ℝ) * (1 / 8 : ℝ) ^ m * ((1 / 4 : ℝ) * (16 : ℝ) ^ m) =
        (7 / 32 : ℝ) * (2 : ℝ) ^ m := by
      have h816 : (1 / 8 : ℝ) ^ m * (16 : ℝ) ^ m = (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      linarith [h816]
    calc (7 / 32 : ℝ) ≤ (7 / 32 : ℝ) * (2 : ℝ) ^ m := by nlinarith
      _ = (7 / 8 : ℝ) * (1 / 8 : ℝ) ^ m * ((1 / 4 : ℝ) * (16 : ℝ) ^ m) := hprod.symm
      _ ≤ (7 / 8 : ℝ) * (1 / 8 : ℝ) ^ m *
          ((4 : ℝ) ^ m - ∑ k ∈ Finset.range (N + 1),
            ((k : ℝ) + 1) * (1 - (2 : ℝ)⁻¹ ^ m) ^ k) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)
  have hzero : Tendsto (fun m : ℕ ↦ w m * ‖‖(Xhat m)⁻¹ * Y * (Xhat m)⁻¹ -
      (CFC.sqrt Y)⁻¹ * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) • W m ^ k) *
        (CFC.sqrt Y)⁻¹‖ ^ 2‖ₑ) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne
  have hge_lim : ENNReal.ofReal (7 / 32 : ℝ) ≤ 0 :=
    ge_of_tendsto hzero hbig
  have hpos : (0 : ENNReal) < ENNReal.ofReal (7 / 32 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact not_lt_of_ge hge_lim hpos

end Lemma91Counterexamples

end Papers.arxiv_2010_09656
