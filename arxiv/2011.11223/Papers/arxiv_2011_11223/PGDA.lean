module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazar Emirov, Cheng Cheng, Qiyu Sun, Zhihua
   Qu, "Distributed algorithms to determine eigenvectors of matrices on spatially distributed
   networks", arXiv:2011.11223 (v1), https://arxiv.org/abs/2011.11223v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11223.GeodesicWidth
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Preconditioned Gradient Descent Algorithm for Network Eigenvectors

This module formalizes the Preconditioned Gradient Descent Algorithm (PGDA) for computing
eigenvectors of matrices with small geodesic-width on connected finite simple graphs, following
Section 2 and Appendix A of Nazar Emirov, Cheng Cheng, Qiyu Sun, and Zhihua Qu, *"Distributed
algorithms to determine eigenvectors of matrices on spatially distributed networks"*
(`arXiv:2011.11223v1`).

## Main declarations

- **Unified Hermitian contraction convergence**: `Papers.arxiv_2011_11223.hermitianUnitProj`
  (orthogonal projection onto the `1`-eigenspace of a Hermitian contraction),
  `Papers.arxiv_2011_11223.hermitian_contraction_converges` (quantitative exponential decay
  bound in both squared and Euclidean norms), `Papers.arxiv_2011_11223.uniform01PiMeasure`, and
  `Papers.arxiv_2011_11223.ae_ne_zero_of_linearFunctional`.
- **PGDA iteration and convergence**: `Papers.arxiv_2011_11223.pgdaStep`,
  `Papers.arxiv_2011_11223.pgdaIter`, `Papers.arxiv_2011_11223.pgdaLimit`,
  `Papers.arxiv_2011_11223.pgda_converges`, `Papers.arxiv_2011_11223.pgda_converges_tendsto`,
  `Papers.arxiv_2011_11223.pgdaLimit_eq_zero_iff`, and
  `Papers.arxiv_2011_11223.pgdaLimit_ae_ne_zero`.
- **Constructive distributed preconditioner**: `Papers.arxiv_2011_11223.distPrecondDiag`,
  `Papers.arxiv_2011_11223.distPrecondMatrix`, `Papers.arxiv_2011_11223.distPrecondMatrixC`,
  and `Papers.arxiv_2011_11223.pgda_distPrecond_converges`.
- **Arbitrary eigenvalue reduction**:
  `Papers.arxiv_2011_11223.sub_smul_one_mulVec_eq_zero_iff`,
  `Papers.arxiv_2011_11223.pgda_eigenvalue_converges`, and
  `Papers.arxiv_2011_11223.pgda_eigenvalue_ae_ne_zero`.
- **Vertex-level message-passing equivalence**: `Papers.arxiv_2011_11223.pgdaAlgoPreA`,
  `Papers.arxiv_2011_11223.pgdaAlgoPreTildeA`, `Papers.arxiv_2011_11223.pgdaAlgoStep`,
  `Papers.arxiv_2011_11223.pgdaAlgoIter`, and
  `Papers.arxiv_2011_11223.pgdaAlgoIter_eq_pgdaIter`.
- **Hyperlink matrix application**: `Papers.arxiv_2011_11223.hyperlinkMatrix`,
  `Papers.arxiv_2011_11223.hyperlinkMatrix_nonneg`,
  `Papers.arxiv_2011_11223.hasGeodesicWidthLe_hyperlinkMatrix`,
  `Papers.arxiv_2011_11223.sum_hyperlinkMatrix_col`,
  `Papers.arxiv_2011_11223.hyperlinkMatrix_mulVec_deg`,
  `Papers.arxiv_2011_11223.pgda_hyperlinkMatrix_converges`, and
  `Papers.arxiv_2011_11223.pgda_hyperlinkMatrix_ae_ne_zero`.

## Source correspondence

- Section 2 (`EigenvaluesArXiv3.tex`, Theorem , eqs.
  `\eqref{maintheorem1.thm.eq1}`–`\eqref{maintheorem1.thm.eq2}`) and Appendix A:
  `hermitianUnitProj`, `hermitian_contraction_converges`, `pgdaStep`,
  `pgdaIter`, `pgdaLimit`, `pgda_converges`, `pgda_converges_tendsto`.
- Section 2 (`EigenvaluesArXiv3.tex`, eq. `\eqref{distributedQii.def}`): `distPrecondDiag`,
  `distPrecondMatrix`, `distPrecondMatrixC`, `pgda_distPrecond_converges`.
- Section 2 (`EigenvaluesArXiv3.tex`, lines 218–228): `uniform01PiMeasure`,
  `ae_ne_zero_of_linearFunctional`, `pgda_eigenvalue_converges`, `pgda_eigenvalue_ae_ne_zero`.
- Section 2 (`EigenvaluesArXiv3.tex`, Algorithm ):
  `pgdaAlgoPreA`, `pgdaAlgoPreTildeA`, `pgdaAlgoStep`, `pgdaAlgoIter`,
  `pgdaAlgoIter_eq_pgdaIter`.
- Section 2 (`EigenvaluesArXiv3.tex`, lines 300–312): `hyperlinkMatrix` and its spectral and PGDA
  convergence properties.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2011_11223

private lemma mulVec_assoc' {m n o α : Type*} [Fintype n] [Fintype o] [Semiring α]
    (M : Matrix m n α) (N : Matrix n o α) (v : o → α) :
    (M * N) *ᵥ v = M *ᵥ (N *ᵥ v) :=
  (Matrix.mulVec_mulVec v M N).symm

private lemma vecMul_dotProduct' {m n α : Type*} [Fintype m] [Fintype n] [Semiring α]
    (v : m → α) (M : Matrix m n α) (w : n → α) :
    (v ᵥ* M) ⬝ᵥ w = v ⬝ᵥ (M *ᵥ w) :=
  (Matrix.dotProduct_mulVec v M w).symm

/-! ### 1. Unified Hermitian Contraction Convergence and Almost-Sure Non-Vanishing -/

section HermitianContraction

variable {V 𝕜 : Type*} [Fintype V] [DecidableEq V] [RCLike 𝕜]

/-- Orthogonal projection matrix onto the `1`-eigenspace of a Hermitian matrix `B`, built via
unitary conjugation by `hB.eigenvectorUnitary` of the indicator diagonal for eigenvalue `1`. -/
noncomputable def hermitianUnitProj {B : Matrix V V 𝕜} (hB : B.IsHermitian) : Matrix V V 𝕜 :=
  Unitary.conjStarAlgAut 𝕜 (Matrix V V 𝕜) hB.eigenvectorUnitary
    (Matrix.diagonal fun i ↦ if hB.eigenvalues i = 1 then (1 : 𝕜) else 0)

/-- Definitional expansion of `hermitianUnitProj`. -/
theorem hermitianUnitProj_def {B : Matrix V V 𝕜} (hB : B.IsHermitian) :
    hermitianUnitProj hB =
      Unitary.conjStarAlgAut 𝕜 (Matrix V V 𝕜) hB.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ if hB.eigenvalues i = 1 then (1 : 𝕜) else 0) :=
  rfl

/-- `hermitianUnitProj hB` is Hermitian. -/
theorem hermitianUnitProj_isHermitian {B : Matrix V V 𝕜} (hB : B.IsHermitian) :
    (hermitianUnitProj hB).IsHermitian := by
  rw [hermitianUnitProj_def, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases hi : hB.eigenvalues i = 1 <;> simp [hi]

/-- `hermitianUnitProj hB` is idempotent. -/
theorem hermitianUnitProj_mul_self {B : Matrix V V 𝕜} (hB : B.IsHermitian) :
    hermitianUnitProj hB * hermitianUnitProj hB = hermitianUnitProj hB := by
  rw [hermitianUnitProj_def, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  by_cases hi : hB.eigenvalues i = 1 <;> simp [hi]

/-- Multiplying `B` by `hermitianUnitProj hB` recovers `hermitianUnitProj hB`. -/
theorem mul_hermitianUnitProj {B : Matrix V V 𝕜} (hB : B.IsHermitian) :
    B * hermitianUnitProj hB = hermitianUnitProj hB := by
  conv_lhs =>
    arg 1
    rw [hB.spectral_theorem]
  rw [hermitianUnitProj_def, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  by_cases hi : hB.eigenvalues i = 1 <;> simp [hi]

/-- `(1 - B) * hermitianUnitProj hB = 0`. -/
theorem one_sub_mul_hermitianUnitProj {B : Matrix V V 𝕜} (hB : B.IsHermitian) :
    (1 - B) * hermitianUnitProj hB = 0 := by
  rw [sub_mul, one_mul, mul_hermitianUnitProj hB, sub_self]

/-- A vector `w` is a `1`-eigenvector of `B` if and only if it lies in the range of
`hermitianUnitProj hB`. -/
theorem mulVec_eq_self_iff_hermitianUnitProj_mulVec {B : Matrix V V 𝕜} (hB : B.IsHermitian)
    (w : V → 𝕜) :
    B *ᵥ w = w ↔ hermitianUnitProj hB *ᵥ w = w := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · set U : Matrix V V 𝕜 := (hB.eigenvectorUnitary : Matrix V V 𝕜)
    set Ustar : Matrix V V 𝕜 := ((star hB.eigenvectorUnitary : Matrix.unitaryGroup V 𝕜) :
      Matrix V V 𝕜)
    set z : V → 𝕜 := Ustar *ᵥ w
    have hUUstar : U * Ustar = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
    have hUstarU : Ustar * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    have hUz : U *ᵥ z = w := by
      dsimp only [z]
      rw [← mulVec_assoc' U Ustar w, hUUstar, one_mulVec]
    have hspec : B = U * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) * Ustar := by
      simpa [U, Ustar, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
    have hDz : Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *ᵥ z = z := by
      have h1 : Ustar *ᵥ (U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *ᵥ z)) =
          Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) *ᵥ z := by
        rw [← mulVec_assoc' Ustar U, hUstarU, one_mulVec]
      rw [← h1]
      dsimp only [z]
      rw [← mulVec_assoc' U (Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)) (Ustar *ᵥ w),
        ← mulVec_assoc' (U * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)) Ustar w,
        ← hspec, hw]
    have hP1z :
        (Matrix.diagonal fun i ↦ if hB.eigenvalues i = 1 then (1 : 𝕜) else 0) *ᵥ z = z := by
      funext i
      have hzi : (hB.eigenvalues i : 𝕜) * z i = z i := by
        simpa [Matrix.mulVec_diagonal] using congr_fun hDz i
      rw [Matrix.mulVec_diagonal]
      by_cases hi : hB.eigenvalues i = 1
      · simp [hi]
      · have hne : (hB.eigenvalues i : 𝕜) - 1 ≠ 0 := by
          rw [← RCLike.ofReal_one]
          exact sub_ne_zero.mpr (RCLike.ofReal_injective.ne hi)
        have hzero : ((hB.eigenvalues i : 𝕜) - 1) * z i = 0 := by
          rw [sub_mul, one_mul, sub_eq_zero]
          exact hzi
        have hzi0 : z i = 0 := (mul_eq_zero.mp hzero).resolve_left hne
        simp [hi, hzi0]
    have hproj : hermitianUnitProj hB =
        U * (Matrix.diagonal fun i ↦ if hB.eigenvalues i = 1 then (1 : 𝕜) else 0) * Ustar := by
      simp [U, Ustar, hermitianUnitProj_def, Unitary.conjStarAlgAut_apply]
    rw [hproj, mulVec_assoc', mulVec_assoc']
    change U *ᵥ ((Matrix.diagonal fun i ↦ if hB.eigenvalues i = 1 then (1 : 𝕜) else 0) *ᵥ z) = w
    rw [hP1z, hUz]
  · calc B *ᵥ w = B *ᵥ (hermitianUnitProj hB *ᵥ w) := by rw [hw]
      _ = (B * hermitianUnitProj hB) *ᵥ w := (mulVec_assoc' B (hermitianUnitProj hB) w).symm
      _ = hermitianUnitProj hB *ᵥ w := by rw [mul_hermitianUnitProj hB]
      _ = w := hw

/-- If `B` and `1 - B` are positive semidefinite, every eigenvalue of `B` lies in `[0, 1]`. -/
theorem eigenvalues_mem_Icc_of_posSemidef {B : Matrix V V 𝕜}
    (hB_nonneg : B.PosSemidef) (h1B_nonneg : (1 - B).PosSemidef) (i : V) :
    hB_nonneg.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hB_nonneg.eigenvalues_nonneg i, ?_⟩
  have hB : B.IsHermitian := hB_nonneg.isHermitian
  set v : V → 𝕜 := ⇑(hB.eigenvectorBasis i)
  have h1B_re : 0 ≤ RCLike.re (star v ⬝ᵥ ((1 - B) *ᵥ v)) :=
    h1B_nonneg.re_dotProduct_nonneg v
  have hvv : RCLike.re (star v ⬝ᵥ v) = 1 := by
    have horth : ⟪hB.eigenvectorBasis i, hB.eigenvectorBasis i⟫_𝕜 = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hB.eigenvectorBasis.orthonormal.1 i]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
    have hre := congrArg RCLike.re horth
    simpa [v] using hre
  have hBv : RCLike.re (star v ⬝ᵥ (B *ᵥ v)) = hB.eigenvalues i :=
    (hB.eigenvalues_eq i).symm
  have hdiff : RCLike.re (star v ⬝ᵥ ((1 - B) *ᵥ v)) = 1 - hB.eigenvalues i := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub, hvv, hBv]
  rw [hdiff] at h1B_re
  exact sub_nonneg.mp h1B_re

private lemma diagonal_pow_eq {d : V → 𝕜} (n : ℕ) :
    (Matrix.diagonal d) ^ n = Matrix.diagonal (fun i ↦ d i ^ n) := by
  induction n with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [pow_succ]

private lemma sum_norm_sq_unitary_mulVec (U : Matrix.unitaryGroup V 𝕜) (z : V → 𝕜) :
    ∑ i : V, ‖((U : Matrix V V 𝕜) *ᵥ z) i‖ ^ 2 = ∑ i : V, ‖z i‖ ^ 2 := by
  have hdot_eq : ∀ w : V → 𝕜, star w ⬝ᵥ w = ((∑ i : V, ‖w i‖ ^ 2 : ℝ) : 𝕜) := by
    intro w
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    push_cast
    rfl
  have hU : (U : Matrix V V 𝕜)ᴴ * (U : Matrix V V 𝕜) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have h𝕜 : ((∑ i : V, ‖((U : Matrix V V 𝕜) *ᵥ z) i‖ ^ 2 : ℝ) : 𝕜) =
      ((∑ i : V, ‖z i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← hdot_eq, ← hdot_eq, Matrix.star_mulVec, vecMul_dotProduct',
      ← mulVec_assoc' (U : Matrix V V 𝕜)ᴴ (U : Matrix V V 𝕜) z, hU, Matrix.one_mulVec]
  exact RCLike.ofReal_injective h𝕜

/-- Quantitative exponential convergence of `B ^ n *ᵥ y₀` to `hermitianUnitProj hB *ᵥ y₀` for any
Hermitian matrix `B` satisfying `B.PosSemidef` and `(1 - B).PosSemidef`. -/
theorem hermitian_contraction_converges {B : Matrix V V 𝕜}
    (hB_nonneg : B.PosSemidef) (h1B_nonneg : (1 - B).PosSemidef) :
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ (y₀ : V → 𝕜) (n : ℕ),
      (∑ i : V, ‖(B ^ n *ᵥ y₀ - hermitianUnitProj hB_nonneg.isHermitian *ᵥ y₀) i‖ ^ 2 ≤
        r ^ (2 * n) * ∑ i : V, ‖y₀ i‖ ^ 2) ∧
      (Real.sqrt (∑ i : V,
          ‖(B ^ n *ᵥ y₀ - hermitianUnitProj hB_nonneg.isHermitian *ᵥ y₀) i‖ ^ 2) ≤
        r ^ n * Real.sqrt (∑ i : V, ‖y₀ i‖ ^ 2)) := by
  have hB : B.IsHermitian := hB_nonneg.isHermitian
  set f : V → ℝ := fun i ↦ if hB.eigenvalues i < 1 then hB.eigenvalues i else 0
  have hf_nonneg : ∀ i : V, 0 ≤ f i := by
    intro i
    by_cases hi : hB.eigenvalues i < 1
    · simp [f, hi, (eigenvalues_mem_Icc_of_posSemidef hB_nonneg h1B_nonneg i).1]
    · simp [f, hi]
  have hf_lt_one : ∀ i : V, f i < 1 := by
    intro i
    by_cases hi : hB.eigenvalues i < 1 <;> simp [f, hi]
  obtain ⟨r, hr0, hr1, hfr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i : V, f i ≤ r := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨0, le_rfl, zero_lt_one, fun i ↦ (IsEmpty.false i).elim⟩
    · refine ⟨Finset.univ.sup' Finset.univ_nonempty f, ?_, ?_, fun i ↦
        Finset.le_sup' f (Finset.mem_univ i)⟩
      · obtain ⟨i₀⟩ := hV
        exact (hf_nonneg i₀).trans (Finset.le_sup' f (Finset.mem_univ i₀))
      · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hf_lt_one i
  refine ⟨r, ⟨hr0, hr1⟩, fun y₀ n ↦ ?_⟩
  set U := hB.eigenvectorUnitary
  set dB : V → 𝕜 := RCLike.ofReal ∘ hB.eigenvalues
  set dP : V → 𝕜 := fun i ↦ if hB.eigenvalues i = 1 then (1 : 𝕜) else 0
  set dE : V → 𝕜 := fun i ↦ dB i ^ n - dP i
  set z : V → 𝕜 := ((star U : Matrix.unitaryGroup V 𝕜) : Matrix V V 𝕜) *ᵥ y₀
  have hz_norm : ∑ i : V, ‖z i‖ ^ 2 = ∑ i : V, ‖y₀ i‖ ^ 2 :=
    sum_norm_sq_unitary_mulVec (star U) y₀
  have hdiff_mat : B ^ n - hermitianUnitProj hB =
      Unitary.conjStarAlgAut 𝕜 (Matrix V V 𝕜) U (Matrix.diagonal dE) := by
    have hBn : B ^ n =
        Unitary.conjStarAlgAut 𝕜 (Matrix V V 𝕜) U (Matrix.diagonal (fun i ↦ dB i ^ n)) := by
      conv_lhs => rw [hB.spectral_theorem]
      rw [← map_pow, diagonal_pow_eq]
    rw [hBn, hermitianUnitProj_def, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [dE, dP, hij]
  have hdiff_vec : B ^ n *ᵥ y₀ - hermitianUnitProj hB *ᵥ y₀ =
      (U : Matrix V V 𝕜) *ᵥ (Matrix.diagonal dE *ᵥ z) := by
    rw [← Matrix.sub_mulVec, hdiff_mat, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star (U := U),
      mulVec_assoc' ((U : Matrix V V 𝕜) * Matrix.diagonal dE)
        ((star U : Matrix.unitaryGroup V 𝕜) : Matrix V V 𝕜) y₀,
      mulVec_assoc' (U : Matrix V V 𝕜) (Matrix.diagonal dE) z]
  have hsq : ∑ i : V, ‖(B ^ n *ᵥ y₀ - hermitianUnitProj hB *ᵥ y₀) i‖ ^ 2 ≤
      r ^ (2 * n) * ∑ i : V, ‖y₀ i‖ ^ 2 := by
    rw [hdiff_vec, sum_norm_sq_unitary_mulVec U (Matrix.diagonal dE *ᵥ z), ← hz_norm,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    have hicc := eigenvalues_mem_Icc_of_posSemidef hB_nonneg h1B_nonneg i
    by_cases hi : hB.eigenvalues i = 1
    · have hdE0 : dE i = 0 := by simp [dE, dB, dP, hi]
      rw [hdE0, norm_zero, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _)
    · have hlt : hB.eigenvalues i < 1 := lt_of_le_of_ne hicc.2 hi
      have hle_r : hB.eigenvalues i ≤ r := by
        simpa [f, hlt] using hfr i
      have hdE_eq : dE i = ((hB.eigenvalues i : 𝕜) ^ n) := by
        simp [dE, dB, dP, hi]
      have hnorm_le : ‖dE i‖ ^ 2 ≤ r ^ (2 * n) := by
        rw [hdE_eq, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hicc.1, ← pow_mul, mul_comm n 2]
        exact pow_le_pow_left₀ hicc.1 hle_r (2 * n)
      exact mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg _)
  refine ⟨hsq, ?_⟩
  calc Real.sqrt (∑ i : V, ‖(B ^ n *ᵥ y₀ - hermitianUnitProj hB *ᵥ y₀) i‖ ^ 2)
      ≤ Real.sqrt (r ^ (2 * n) * ∑ i : V, ‖y₀ i‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((r ^ n) ^ 2 * ∑ i : V, ‖y₀ i‖ ^ 2) := by rw [mul_comm 2 n, pow_mul]
    _ = r ^ n * Real.sqrt (∑ i : V, ‖y₀ i‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hr0 n)]

end HermitianContraction

section AlmostSureNonVanishing

/-- The product probability measure on `V → ℝ` with i.i.d. uniform marginals on `[0, 1]`. -/
noncomputable def uniform01PiMeasure (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi (fun _ : V ↦ (volume : Measure ℝ).restrict (Set.Icc 0 1))

/-- Definitional expansion of `uniform01PiMeasure`. -/
theorem uniform01PiMeasure_def (V : Type*) [Fintype V] :
    uniform01PiMeasure V = Measure.pi (fun _ : V ↦ (volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  rfl

/-- `uniform01PiMeasure V` is a probability measure. -/
instance isProbabilityMeasure_uniform01PiMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (uniform01PiMeasure V) := by
  refine ⟨?_⟩
  rw [uniform01PiMeasure_def, Measure.pi_univ]
  simp [Real.volume_Icc]

/-- `uniform01PiMeasure V` is dominated by Lebesgue volume on `V → ℝ`. -/
theorem uniform01PiMeasure_le_volume (V : Type*) [Fintype V] :
    uniform01PiMeasure V ≤ (volume : Measure (V → ℝ)) := by
  rw [uniform01PiMeasure_def, ← Measure.restrict_pi_pi]
  exact Measure.restrict_le_self

/-- Any nonzero `ℝ`-linear map `L : (V → ℝ) →ₗ[ℝ] E` is nonzero almost everywhere with respect to
`uniform01PiMeasure V`. -/
theorem ae_ne_zero_of_linearFunctional {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : (V → ℝ) →ₗ[ℝ] E) (hL : L ≠ 0) :
    ∀ᵐ x ∂(uniform01PiMeasure V), L x ≠ 0 := by
  have hker_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    apply hL
    ext x
    change L x = 0
    rw [← LinearMap.mem_ker, htop]
    exact Submodule.mem_top
  have hvol0 : (volume : Measure (V → ℝ)) (LinearMap.ker L : Set (V → ℝ)) = 0 :=
    Measure.addHaar_submodule (volume : Measure (V → ℝ)) (LinearMap.ker L) hker_ne
  have hpi0 : uniform01PiMeasure V (LinearMap.ker L : Set (V → ℝ)) = 0 :=
    le_antisymm ((uniform01PiMeasure_le_volume V _).trans_eq hvol0) bot_le
  rw [ae_iff]
  convert hpi0 using 2
  ext x
  simp

end AlmostSureNonVanishing

/-! ### 2. PGDA Iteration and Convergence for Zero Eigenvalue -/

section PGDAZero

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step of the preconditioned gradient descent algorithm:
`pgdaStep Q A x = (1 - Q⁻¹ ^ 2 * Aᴴ * A) *ᵥ x`. -/
noncomputable def pgdaStep (Q A : Matrix V V ℂ) (x : V → ℂ) : V → ℂ :=
  (1 - Q⁻¹ ^ 2 * Aᴴ * A) *ᵥ x

/-- Definitional expansion of `pgdaStep`. -/
theorem pgdaStep_def (Q A : Matrix V V ℂ) (x : V → ℂ) :
    pgdaStep Q A x = (1 - Q⁻¹ ^ 2 * Aᴴ * A) *ᵥ x :=
  rfl

/-- Sequence of iterates produced by PGDA starting from `x₀`. -/
noncomputable def pgdaIter (Q A : Matrix V V ℂ) (x₀ : V → ℂ) : ℕ → V → ℂ
  | 0 => x₀
  | n + 1 => pgdaStep Q A (pgdaIter Q A x₀ n)

/-- Zeroth iterate of `pgdaIter`. -/
@[simp]
theorem pgdaIter_zero (Q A : Matrix V V ℂ) (x₀ : V → ℂ) :
    pgdaIter Q A x₀ 0 = x₀ :=
  rfl

/-- Successor iterate of `pgdaIter`. -/
@[simp]
theorem pgdaIter_succ (Q A : Matrix V V ℂ) (x₀ : V → ℂ) (n : ℕ) :
    pgdaIter Q A x₀ (n + 1) = pgdaStep Q A (pgdaIter Q A x₀ n) :=
  rfl

/-- Closed-form matrix power representation of `pgdaIter`. -/
theorem pgdaIter_eq_pow_mulVec (Q A : Matrix V V ℂ) (x₀ : V → ℂ) (n : ℕ) :
    pgdaIter Q A x₀ n = (1 - Q⁻¹ ^ 2 * Aᴴ * A) ^ n *ᵥ x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pgdaIter_succ, pgdaStep_def, ih, pow_succ' _ n,
      ← mulVec_assoc' (1 - Q⁻¹ ^ 2 * Aᴴ * A) ((1 - Q⁻¹ ^ 2 * Aᴴ * A) ^ n) x₀]

/-- Symmetrized iteration matrix `B = 1 - Q⁻¹ * Aᴴ * A * Q⁻¹` in the `Q`-weighted coordinates. -/
noncomputable def pgdaContractionMatrix (Q A : Matrix V V ℂ) : Matrix V V ℂ :=
  1 - Q⁻¹ * Aᴴ * A * Q⁻¹

/-- Definitional expansion of `pgdaContractionMatrix`. -/
theorem pgdaContractionMatrix_def (Q A : Matrix V V ℂ) :
    pgdaContractionMatrix Q A = 1 - Q⁻¹ * Aᴴ * A * Q⁻¹ :=
  rfl

private lemma isHermitian_of_isDiag_posSemidef_sub {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) :
    Q.IsHermitian := by
  rw [Matrix.IsHermitian, ← hQ_diag.diagonal_diag, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  exact Complex.ext rfl (by simp [(precondDiag_le_re_of_posSemidef_sub hG hQ_diag hQP i).1])

private lemma inv_conjTranspose_eq_of_isDiag_posSemidef_sub {G : SimpleGraph V}
    (hG : G.Connected) {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) :
    Q⁻¹ᴴ = Q⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv,
    (isHermitian_of_isDiag_posSemidef_sub hG hQ_diag hQP).eq]

/-- Under `Q - precondMatrixC hG A succeq 0` with `Q` diagonal and nonsingular,
`pgdaContractionMatrix Q A` is positive semidefinite. -/
theorem pgdaContractionMatrix_posSemidef {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) :
    (pgdaContractionMatrix Q A).PosSemidef := by
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
  have hinv_herm : Q⁻¹ᴴ = Q⁻¹ :=
    inv_conjTranspose_eq_of_isDiag_posSemidef_sub hG hQ_diag hQP
  have hpos : (Q ^ 2 - Aᴴ * A).PosSemidef :=
    posSemidef_sq_sub_conjTranspose_mul_self hG hQ_diag hQP
  have hconj : (Q⁻¹ᴴ * (Q ^ 2 - Aᴴ * A) * Q⁻¹).PosSemidef :=
    hpos.conjTranspose_mul_mul_same Q⁻¹
  have heq : Q⁻¹ᴴ * (Q ^ 2 - Aᴴ * A) * Q⁻¹ = pgdaContractionMatrix Q A := by
    rw [hinv_herm, pgdaContractionMatrix_def, mul_sub, sub_mul, sq]
    have h1 : Q⁻¹ * (Q * Q) * Q⁻¹ = 1 := by
      calc Q⁻¹ * (Q * Q) * Q⁻¹ = (Q⁻¹ * Q) * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul Q hQ_det, Matrix.mul_nonsing_inv Q hQ_det]
        _ = 1 := one_mul 1
    rw [h1]
    simp only [Matrix.mul_assoc]
  exact heq ▸ hconj

/-- `1 - pgdaContractionMatrix Q A` is positive semidefinite whenever `Q - precondMatrixC hG A` is
positive semidefinite and `Q` is diagonal. -/
theorem one_sub_pgdaContractionMatrix_posSemidef {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) :
    (1 - pgdaContractionMatrix Q A).PosSemidef := by
  have hinv_herm : Q⁻¹ᴴ = Q⁻¹ :=
    inv_conjTranspose_eq_of_isDiag_posSemidef_sub hG hQ_diag hQP
  have heq : 1 - pgdaContractionMatrix Q A = (A * Q⁻¹)ᴴ * (A * Q⁻¹) := by
    rw [pgdaContractionMatrix_def, sub_sub_cancel, Matrix.conjTranspose_mul, hinv_herm]
    simp only [Matrix.mul_assoc]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (A * Q⁻¹)

/-- `pgdaContractionMatrix Q A` is Hermitian. -/
theorem pgdaContractionMatrix_isHermitian {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) :
    (pgdaContractionMatrix Q A).IsHermitian :=
  (pgdaContractionMatrix_posSemidef hG hQ_diag hQ_unit hQP).isHermitian

/-- Explicit limit vector `u = Q⁻¹ *ᵥ (P *ᵥ (Q *ᵥ x₀))` of the PGDA iteration starting at `x₀`,
where `P = hermitianUnitProj hB` is the orthogonal projection onto the `1`-eigenspace of
`B = 1 - Q⁻¹ * Aᴴ * A * Q⁻¹`. -/
noncomputable def pgdaLimit {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) (x₀ : V → ℂ) : V → ℂ :=
  Q⁻¹ *ᵥ (hermitianUnitProj (pgdaContractionMatrix_isHermitian hG hQ_diag hQ_unit hQP) *ᵥ
    (Q *ᵥ x₀))

/-- Definitional expansion of `pgdaLimit`. -/
theorem pgdaLimit_def {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) (x₀ : V → ℂ) :
    pgdaLimit hG hQ_diag hQ_unit hQP x₀ =
      Q⁻¹ *ᵥ (hermitianUnitProj (pgdaContractionMatrix_isHermitian hG hQ_diag hQ_unit hQP) *ᵥ
        (Q *ᵥ x₀)) :=
  rfl

private lemma pgdaLimit_congr_matrix {G : SimpleGraph V} (hG : G.Connected)
    {A₁ A₂ Q : Matrix V V ℂ} (hA : A₁ = A₂) (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP₁ : (Q - precondMatrixC hG A₁).PosSemidef)
    (hQP₂ : (Q - precondMatrixC hG A₂).PosSemidef) (x₀ : V → ℂ) :
    pgdaLimit hG hQ_diag hQ_unit hQP₁ x₀ = pgdaLimit hG hQ_diag hQ_unit hQP₂ x₀ := by
  subst hA
  rfl

/-- The PGDA limit `pgdaLimit hG hQ_diag hQ_unit hQP x₀` always lies in the kernel of `A` (so it is
either `0` or a `0`-eigenvector of `A`). -/
theorem mulVec_pgdaLimit_eq_zero {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) (x₀ : V → ℂ) :
    A *ᵥ pgdaLimit hG hQ_diag hQ_unit hQP x₀ = 0 := by
  let hB : (pgdaContractionMatrix Q A).IsHermitian :=
    pgdaContractionMatrix_isHermitian hG hQ_diag hQ_unit hQP
  let P : Matrix V V ℂ := hermitianUnitProj hB
  let w : V → ℂ := P *ᵥ (Q *ᵥ x₀)
  have hBw : pgdaContractionMatrix Q A *ᵥ w = w := by
    dsimp only [w]
    rw [← mulVec_assoc' (pgdaContractionMatrix Q A) P (Q *ᵥ x₀), mul_hermitianUnitProj hB]
  have h1Bw : (1 - pgdaContractionMatrix Q A) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hBw, sub_self]
  have hinv_herm : Q⁻¹ᴴ = Q⁻¹ :=
    inv_conjTranspose_eq_of_isDiag_posSemidef_sub hG hQ_diag hQP
  have h1B_eq : 1 - pgdaContractionMatrix Q A = (A * Q⁻¹)ᴴ * (A * Q⁻¹) := by
    rw [pgdaContractionMatrix_def, sub_sub_cancel, Matrix.conjTranspose_mul, hinv_herm]
    simp only [Matrix.mul_assoc]
  have hgram0 : ((A * Q⁻¹)ᴴ * (A * Q⁻¹)) *ᵥ w = 0 := h1B_eq ▸ h1Bw
  have hdot0 : star ((A * Q⁻¹) *ᵥ w) ⬝ᵥ ((A * Q⁻¹) *ᵥ w) = 0 := by
    rw [Matrix.star_mulVec, vecMul_dotProduct',
      ← mulVec_assoc' (A * Q⁻¹)ᴴ (A * Q⁻¹) w, hgram0, dotProduct_zero]
  have hAQ0 : (A * Q⁻¹) *ᵥ w = 0 := dotProduct_star_self_eq_zero.mp hdot0
  rw [pgdaLimit_def, ← mulVec_assoc' A Q⁻¹]
  exact hAQ0

private lemma pgdaIter_eq_inv_mulVec_contraction {A Q : Matrix V V ℂ}
    (hQ_unit : IsUnit Q) (x₀ : V → ℂ) (n : ℕ) :
    pgdaIter Q A x₀ n = Q⁻¹ *ᵥ (pgdaContractionMatrix Q A ^ n *ᵥ (Q *ᵥ x₀)) := by
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_det
  have hstep_mat : 1 - Q⁻¹ ^ 2 * Aᴴ * A = Q⁻¹ * pgdaContractionMatrix Q A * Q := by
    rw [pgdaContractionMatrix_def, mul_sub, sub_mul, mul_one, hQinvQ, sq]
    have hmul : Q⁻¹ * (Q⁻¹ * Aᴴ * A * Q⁻¹) * Q = Q⁻¹ * Q⁻¹ * Aᴴ * A := by
      calc Q⁻¹ * (Q⁻¹ * Aᴴ * A * Q⁻¹) * Q
          = Q⁻¹ * Q⁻¹ * Aᴴ * A * (Q⁻¹ * Q) := by simp only [Matrix.mul_assoc]
        _ = Q⁻¹ * Q⁻¹ * Aᴴ * A * 1 := by rw [hQinvQ]
        _ = Q⁻¹ * Q⁻¹ * Aᴴ * A := Matrix.mul_one _
    rw [hmul]
  have hpow_mat : (1 - Q⁻¹ ^ 2 * Aᴴ * A) ^ n = Q⁻¹ * pgdaContractionMatrix Q A ^ n * Q := by
    rw [hstep_mat]
    induction n with
    | zero =>
      simp [hQinvQ]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc (Q⁻¹ * pgdaContractionMatrix Q A ^ n * Q) *
              (Q⁻¹ * pgdaContractionMatrix Q A * Q)
          = Q⁻¹ * pgdaContractionMatrix Q A ^ n * (Q * Q⁻¹) *
              pgdaContractionMatrix Q A * Q := by
            simp only [Matrix.mul_assoc]
        _ = Q⁻¹ * pgdaContractionMatrix Q A ^ n * 1 * pgdaContractionMatrix Q A * Q := by
            rw [hQQinv]
        _ = Q⁻¹ * (pgdaContractionMatrix Q A ^ n * pgdaContractionMatrix Q A) * Q := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [pgdaIter_eq_pow_mulVec, hpow_mat,
    mulVec_assoc' (Q⁻¹ * pgdaContractionMatrix Q A ^ n) Q x₀,
    mulVec_assoc' Q⁻¹ (pgdaContractionMatrix Q A ^ n) (Q *ᵥ x₀)]

private lemma inv_eq_diagonal_of_isDiag {Q : Matrix V V ℂ}
    (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q) :
    Q⁻¹ = Matrix.diagonal (fun i ↦ (Q i i)⁻¹) := by
  have hdiag_unit : IsUnit (Matrix.diag Q) := by
    rw [← Matrix.isUnit_diagonal, hQ_diag.diagonal_diag]
    exact hQ_unit
  have hne : ∀ i : V, Q i i ≠ 0 := fun i ↦ (Pi.isUnit_iff.mp hdiag_unit i).ne_zero
  refine Matrix.inv_eq_left_inv ?_
  conv_lhs => rhs; rw [← hQ_diag.diagonal_diag]
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij, hne, Matrix.one_apply]

/-- Quantitative exponential convergence of PGDA: there exists `0 ≤ r < 1` (depending only on `A`
and `Q`) such that for every initial vector `x₀ : V → ℂ`, `pgdaIter Q A x₀` converges exponentially
to `u := pgdaLimit hG hQ_diag hQ_unit hQP x₀`, which satisfies `A *ᵥ u = 0`. -/
theorem pgda_converges {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) :
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
      let u := pgdaLimit hG hQ_diag hQ_unit hQP x₀
      A *ᵥ u = 0 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        Real.sqrt (∑ i : V, ‖pgdaIter Q A x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
      Filter.Tendsto (pgdaIter Q A x₀) Filter.atTop (nhds u) := by
  have hB_nonneg := pgdaContractionMatrix_posSemidef hG hQ_diag hQ_unit hQP
  have h1B_nonneg := one_sub_pgdaContractionMatrix_posSemidef hG hQ_diag hQP
  obtain ⟨r, ⟨hr0, hr1⟩, hconv⟩ := hermitian_contraction_converges hB_nonneg h1B_nonneg
  have hQinv_diag : Q⁻¹ = Matrix.diagonal (fun i ↦ (Q i i)⁻¹) :=
    inv_eq_diagonal_of_isDiag hQ_diag hQ_unit
  have huniv_ne : (Finset.univ : Finset V).Nonempty := @Finset.univ_nonempty V _ hG.nonempty
  set M : ℝ := Finset.univ.sup' huniv_ne (fun i ↦ ‖(Q i i)⁻¹‖)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀⟩ := hG.nonempty
    exact le_trans (norm_nonneg _) (Finset.le_sup' (fun i ↦ ‖(Q i i)⁻¹‖) (Finset.mem_univ i₀))
  have hM_le : ∀ i : V, ‖(Q i i)⁻¹‖ ≤ M := fun i ↦
    Finset.le_sup' (fun j ↦ ‖(Q j j)⁻¹‖) (Finset.mem_univ i)
  refine ⟨r, ⟨hr0, hr1⟩, fun x₀ ↦ ?_⟩
  have hAu : A *ᵥ pgdaLimit hG hQ_diag hQ_unit hQP x₀ = 0 :=
    mulVec_pgdaLimit_eq_zero hG hQ_diag hQ_unit hQP x₀
  set C : ℝ := M * Real.sqrt (∑ i : V, ‖(Q *ᵥ x₀) i‖ ^ 2)
  have hC_nonneg : 0 ≤ C := mul_nonneg hM_nonneg (Real.sqrt_nonneg _)
  have hbound : ∀ n : ℕ,
      Real.sqrt (∑ i : V,
        ‖pgdaIter Q A x₀ n i - pgdaLimit hG hQ_diag hQ_unit hQP x₀ i‖ ^ 2) ≤ C * r ^ n := by
    intro n
    set w := pgdaContractionMatrix Q A ^ n *ᵥ (Q *ᵥ x₀) -
      hermitianUnitProj hB_nonneg.isHermitian *ᵥ (Q *ᵥ x₀)
    have hdiff : pgdaIter Q A x₀ n - pgdaLimit hG hQ_diag hQ_unit hQP x₀ = Q⁻¹ *ᵥ w := by
      rw [pgdaIter_eq_inv_mulVec_contraction hQ_unit x₀ n, pgdaLimit_def,
        ← Matrix.mulVec_sub Q⁻¹]
    have hsum_w :
        ∑ i : V, ‖pgdaIter Q A x₀ n i - pgdaLimit hG hQ_diag hQ_unit hQP x₀ i‖ ^ 2 ≤
          M ^ 2 * ∑ i : V, ‖w i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_eq :
          pgdaIter Q A x₀ n i - pgdaLimit hG hQ_diag hQ_unit hQP x₀ i = (Q i i)⁻¹ * w i := by
        simpa [hQinv_diag, Matrix.mulVec_diagonal] using congr_fun hdiff i
      rw [hi_eq, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hM_le i) 2) (sq_nonneg _)
    have hsqrt1 :
        Real.sqrt
          (∑ i : V, ‖pgdaIter Q A x₀ n i - pgdaLimit hG hQ_diag hQ_unit hQP x₀ i‖ ^ 2) ≤
          M * Real.sqrt (∑ i : V, ‖w i‖ ^ 2) := by
      calc Real.sqrt
            (∑ i : V, ‖pgdaIter Q A x₀ n i - pgdaLimit hG hQ_diag hQ_unit hQP x₀ i‖ ^ 2)
          ≤ Real.sqrt (M ^ 2 * ∑ i : V, ‖w i‖ ^ 2) := Real.sqrt_le_sqrt hsum_w
        _ = M * Real.sqrt (∑ i : V, ‖w i‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_nonneg]
    have hsqrt2 : Real.sqrt (∑ i : V, ‖w i‖ ^ 2) ≤
        r ^ n * Real.sqrt (∑ i : V, ‖(Q *ᵥ x₀) i‖ ^ 2) :=
      (hconv (Q *ᵥ x₀) n).2
    calc Real.sqrt
          (∑ i : V, ‖pgdaIter Q A x₀ n i - pgdaLimit hG hQ_diag hQ_unit hQP x₀ i‖ ^ 2)
        ≤ M * Real.sqrt (∑ i : V, ‖w i‖ ^ 2) := hsqrt1
      _ ≤ M * (r ^ n * Real.sqrt (∑ i : V, ‖(Q *ᵥ x₀) i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt2 hM_nonneg
      _ = C * r ^ n := by ring
  have htend :
      Filter.Tendsto (pgdaIter Q A x₀) Filter.atTop
        (nhds (pgdaLimit hG hQ_diag hQ_unit hQP x₀)) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ C * r ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim_zero
    have hsingle :
        ‖pgdaIter Q A x₀ n i - pgdaLimit hG hQ_diag hQ_unit hQP x₀ i‖ ^ 2 ≤
          ∑ j : V, ‖pgdaIter Q A x₀ n j - pgdaLimit hG hQ_diag hQ_unit hQP x₀ j‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun j : V ↦ ‖pgdaIter Q A x₀ n j - pgdaLimit hG hQ_diag hQ_unit hQP x₀ j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    calc ‖pgdaIter Q A x₀ n i - pgdaLimit hG hQ_diag hQ_unit hQP x₀ i‖
        = Real.sqrt (‖pgdaIter Q A x₀ n i - pgdaLimit hG hQ_diag hQ_unit hQP x₀ i‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt
            (∑ j : V, ‖pgdaIter Q A x₀ n j - pgdaLimit hG hQ_diag hQ_unit hQP x₀ j‖ ^ 2) :=
          Real.sqrt_le_sqrt hsingle
      _ ≤ C * r ^ n := hbound n
  exact ⟨hAu, ⟨C, hC_nonneg, hbound⟩, htend⟩

/-- Topological limit statement for PGDA: `pgdaIter Q A x₀` converges to
`pgdaLimit hG hQ_diag hQ_unit hQP x₀`. -/
theorem pgda_converges_tendsto {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) (x₀ : V → ℂ) :
    Filter.Tendsto (pgdaIter Q A x₀) Filter.atTop
      (nhds (pgdaLimit hG hQ_diag hQ_unit hQP x₀)) := by
  obtain ⟨_, _, h⟩ := pgda_converges hG hQ_diag hQ_unit hQP
  exact (h x₀).2.2

/-- Characterization of when the PGDA limit vanishes: `pgdaLimit ... x₀ = 0` if and only if
`Q *ᵥ x₀` is orthogonal to `Q *ᵥ v` for every `v ∈ ker A`. -/
theorem pgdaLimit_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef) (x₀ : V → ℂ) :
    pgdaLimit hG hQ_diag hQ_unit hQP x₀ = 0 ↔
      ∀ v : V → ℂ, A *ᵥ v = 0 → star (Q *ᵥ x₀) ⬝ᵥ (Q *ᵥ v) = 0 := by
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
  let hB : (pgdaContractionMatrix Q A).IsHermitian :=
    pgdaContractionMatrix_isHermitian hG hQ_diag hQ_unit hQP
  let P : Matrix V V ℂ := hermitianUnitProj hB
  have hPherm : Pᴴ = P := (hermitianUnitProj_isHermitian hB).eq
  have hPidem : P * P = P := hermitianUnitProj_mul_self hB
  constructor
  · intro hu0 v hv
    have hPy0 : P *ᵥ (Q *ᵥ x₀) = 0 := by
      calc P *ᵥ (Q *ᵥ x₀)
          = (Q * Q⁻¹) *ᵥ (P *ᵥ (Q *ᵥ x₀)) := by
            rw [Matrix.mul_nonsing_inv Q hQ_det, Matrix.one_mulVec]
        _ = Q *ᵥ (Q⁻¹ *ᵥ (P *ᵥ (Q *ᵥ x₀))) := mulVec_assoc' Q Q⁻¹ (P *ᵥ (Q *ᵥ x₀))
        _ = Q *ᵥ pgdaLimit hG hQ_diag hQ_unit hQP x₀ := rfl
        _ = Q *ᵥ 0 := by rw [hu0]
        _ = 0 := Matrix.mulVec_zero Q
    have hBw : pgdaContractionMatrix Q A *ᵥ (Q *ᵥ v) = Q *ᵥ v := by
      rw [pgdaContractionMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
      have hterm : (Q⁻¹ * Aᴴ * A * Q⁻¹) *ᵥ (Q *ᵥ v) = 0 := by
        calc (Q⁻¹ * Aᴴ * A * Q⁻¹) *ᵥ (Q *ᵥ v)
            = (Q⁻¹ * Aᴴ * A) *ᵥ (Q⁻¹ *ᵥ (Q *ᵥ v)) :=
              mulVec_assoc' (Q⁻¹ * Aᴴ * A) Q⁻¹ (Q *ᵥ v)
          _ = (Q⁻¹ * Aᴴ * A) *ᵥ ((Q⁻¹ * Q) *ᵥ v) := by
              rw [← mulVec_assoc' Q⁻¹ Q v]
          _ = (Q⁻¹ * Aᴴ * A) *ᵥ v := by
              rw [Matrix.nonsing_inv_mul Q hQ_det, Matrix.one_mulVec]
          _ = (Q⁻¹ * Aᴴ) *ᵥ (A *ᵥ v) :=
              mulVec_assoc' (Q⁻¹ * Aᴴ) A v
          _ = 0 := by rw [hv, Matrix.mulVec_zero]
      rw [hterm, sub_zero]
    have hPw : P *ᵥ (Q *ᵥ v) = Q *ᵥ v :=
      (mulVec_eq_self_iff_hermitianUnitProj_mulVec hB (Q *ᵥ v)).mp hBw
    calc star (Q *ᵥ x₀) ⬝ᵥ (Q *ᵥ v)
        = star (Q *ᵥ x₀) ⬝ᵥ (P *ᵥ (Q *ᵥ v)) := by rw [hPw]
      _ = (star (Q *ᵥ x₀) ᵥ* P) ⬝ᵥ (Q *ᵥ v) :=
          (vecMul_dotProduct' (star (Q *ᵥ x₀)) P (Q *ᵥ v)).symm
      _ = (star (Q *ᵥ x₀) ᵥ* Pᴴ) ⬝ᵥ (Q *ᵥ v) := by rw [hPherm]
      _ = star (P *ᵥ (Q *ᵥ x₀)) ⬝ᵥ (Q *ᵥ v) := by
          rw [← Matrix.star_mulVec]
      _ = 0 := by rw [hPy0, star_zero, zero_dotProduct]
  · intro horth
    have hAu : A *ᵥ pgdaLimit hG hQ_diag hQ_unit hQP x₀ = 0 :=
      mulVec_pgdaLimit_eq_zero hG hQ_diag hQ_unit hQP x₀
    have hQu : Q *ᵥ pgdaLimit hG hQ_diag hQ_unit hQP x₀ = P *ᵥ (Q *ᵥ x₀) := by
      rw [pgdaLimit_def, ← mulVec_assoc' Q Q⁻¹ (P *ᵥ (Q *ᵥ x₀)),
        Matrix.mul_nonsing_inv Q hQ_det, Matrix.one_mulVec]
    have hdot : star (P *ᵥ (Q *ᵥ x₀)) ⬝ᵥ (P *ᵥ (Q *ᵥ x₀)) = 0 := by
      calc star (P *ᵥ (Q *ᵥ x₀)) ⬝ᵥ (P *ᵥ (Q *ᵥ x₀))
          = (star (Q *ᵥ x₀) ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ (Q *ᵥ x₀)) := by rw [Matrix.star_mulVec]
        _ = star (Q *ᵥ x₀) ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ (Q *ᵥ x₀))) :=
            vecMul_dotProduct' (star (Q *ᵥ x₀)) Pᴴ (P *ᵥ (Q *ᵥ x₀))
        _ = star (Q *ᵥ x₀) ⬝ᵥ ((Pᴴ * P) *ᵥ (Q *ᵥ x₀)) := by
            rw [← mulVec_assoc' Pᴴ P (Q *ᵥ x₀)]
        _ = star (Q *ᵥ x₀) ⬝ᵥ ((P * P) *ᵥ (Q *ᵥ x₀)) := by rw [hPherm]
        _ = star (Q *ᵥ x₀) ⬝ᵥ (P *ᵥ (Q *ᵥ x₀)) := by rw [hPidem]
        _ = star (Q *ᵥ x₀) ⬝ᵥ (Q *ᵥ pgdaLimit hG hQ_diag hQ_unit hQP x₀) := by rw [← hQu]
        _ = 0 := horth (pgdaLimit hG hQ_diag hQ_unit hQP x₀) hAu
    have hPy0 : P *ᵥ (Q *ᵥ x₀) = 0 := dotProduct_star_self_eq_zero.mp hdot
    rw [pgdaLimit_def, hPy0, Matrix.mulVec_zero]

/-- If `ker A` is nontrivial, there exists a nonzero `ℝ`-linear functional `L : (V → ℝ) →ₗ[ℝ] ℂ`
that vanishes whenever `pgdaLimit ... (Complex.ofReal ∘ x₀) = 0`. -/
theorem exists_linearFunctional_of_ker_ne_bot {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef)
    (hker : ∃ v : V → ℂ, v ≠ 0 ∧ A *ᵥ v = 0) :
    ∃ L : (V → ℝ) →ₗ[ℝ] ℂ, L ≠ 0 ∧
      ∀ x₀ : V → ℝ, pgdaLimit hG hQ_diag hQ_unit hQP (Complex.ofReal ∘ x₀) = 0 → L x₀ = 0 := by
  obtain ⟨v, hv_ne, hv_ker⟩ := hker
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ_unit
  have hQH_det : IsUnit Qᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hQ_det.star
  have hQ_inj : ∀ w : V → ℂ, Q *ᵥ w = 0 → w = 0 := by
    intro w hw
    rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul Q hQ_det,
      mulVec_assoc' Q⁻¹ Q w, hw, Matrix.mulVec_zero]
  have hQH_inj : ∀ w : V → ℂ, Qᴴ *ᵥ w = 0 → w = 0 := by
    intro w hw
    rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul Qᴴ hQH_det,
      mulVec_assoc' Qᴴ⁻¹ Qᴴ w, hw, Matrix.mulVec_zero]
  set z : V → ℂ := Qᴴ *ᵥ (Q *ᵥ v)
  have hz_ne : z ≠ 0 := fun hz0 ↦ hv_ne (hQ_inj v (hQH_inj (Q *ᵥ v) hz0))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
  let L : (V → ℝ) →ₗ[ℝ] ℂ := {
    toFun := fun x₀ ↦ ∑ i : V, (x₀ i : ℂ) * z i
    map_add' := fun x y ↦ by
      simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum,
        RingHom.id_apply]
      rfl
  }
  refine ⟨L, ?_, ?_⟩
  · intro hL0
    let e : V → ℝ := Pi.single i₀ 1
    have hval := LinearMap.congr_fun hL0 e
    have hsum : L e = z i₀ := by
      change (∑ i : V, (e i : ℂ) * z i) = z i₀
      rw [Finset.sum_eq_single i₀]
      · simp [e]
      · intro i _ hi
        simp [e, hi]
      · simp
    rw [hsum, LinearMap.zero_apply] at hval
    exact hi₀ hval
  · intro x₀ hx₀
    have horth :=
      (pgdaLimit_eq_zero_iff hG hQ_diag hQ_unit hQP (Complex.ofReal ∘ x₀)).mp hx₀ v hv_ker
    have hstar_real : star (Complex.ofReal ∘ x₀) = (Complex.ofReal ∘ x₀) := by
      funext i
      simp
    have hL_eq : L x₀ = star (Q *ᵥ (Complex.ofReal ∘ x₀)) ⬝ᵥ (Q *ᵥ v) := by
      rw [Matrix.star_mulVec, hstar_real, vecMul_dotProduct' (Complex.ofReal ∘ x₀) Qᴴ (Q *ᵥ v)]
      rfl
    rw [hL_eq, horth]

/-- When `ker A` is nontrivial, `pgdaLimit hG hQ_diag hQ_unit hQP (Complex.ofReal ∘ x₀)` is nonzero
almost surely with respect to `uniform01PiMeasure V`. -/
theorem pgdaLimit_ae_ne_zero {G : SimpleGraph V} (hG : G.Connected)
    {A Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG A).PosSemidef)
    (hker : ∃ v : V → ℂ, v ≠ 0 ∧ A *ᵥ v = 0) :
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      pgdaLimit hG hQ_diag hQ_unit hQP (Complex.ofReal ∘ x₀) ≠ 0 := by
  obtain ⟨L, hL_ne, hL_van⟩ := exists_linearFunctional_of_ker_ne_bot hG hQ_diag hQ_unit hQP hker
  exact (ae_ne_zero_of_linearFunctional L hL_ne).mono fun x₀ hLx₀ hlim ↦ hLx₀ (hL_van x₀ hlim)

end PGDAZero

/-! ### 3. Constructive Distributed Diagonal Preconditioner $\mathbf{Q}_c$ -/

section DistPrecond

variable {V 𝕜 : Type*} [Fintype V] [RCLike 𝕜]

/-- Vertex-level diagonal entry `Q_c(i, i) = max (precondDiag G A w i) c`. -/
noncomputable def distPrecondDiag (G : SimpleGraph V) (A : Matrix V V 𝕜) (w : ℕ) (c : ℝ)
    (i : V) : ℝ :=
  max (precondDiag G A w i) c

/-- Definitional expansion of `distPrecondDiag`. -/
theorem distPrecondDiag_def (G : SimpleGraph V) (A : Matrix V V 𝕜) (w : ℕ) (c : ℝ) (i : V) :
    distPrecondDiag G A w c i = max (precondDiag G A w i) c :=
  rfl

/-- Real-valued constructive distributed diagonal preconditioner `Q_c`. -/
noncomputable def distPrecondMatrix [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (distPrecondDiag G A (geodesicWidth hG A) c)

/-- Complex-valued constructive distributed diagonal preconditioner `Q_c`. -/
noncomputable def distPrecondMatrixC [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) : Matrix V V 𝕜 :=
  Matrix.diagonal (RCLike.ofReal ∘ distPrecondDiag G A (geodesicWidth hG A) c)

/-- Definitional expansion of `distPrecondMatrix`. -/
theorem distPrecondMatrix_def [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) :
    distPrecondMatrix hG A c = Matrix.diagonal (distPrecondDiag G A (geodesicWidth hG A) c) :=
  rfl

/-- Definitional expansion of `distPrecondMatrixC`. -/
theorem distPrecondMatrixC_def [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) :
    distPrecondMatrixC hG A c =
      Matrix.diagonal (RCLike.ofReal ∘ distPrecondDiag G A (geodesicWidth hG A) c) :=
  rfl

@[simp, grind =]
theorem distPrecondMatrix_apply_self [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) (i : V) :
    distPrecondMatrix hG A c i i = distPrecondDiag G A (geodesicWidth hG A) c i := by
  simp [distPrecondMatrix_def]

@[simp, grind =]
theorem distPrecondMatrix_apply_of_ne [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) {i j : V} (hij : i ≠ j) :
    distPrecondMatrix hG A c i j = 0 := by
  simp [distPrecondMatrix_def, hij]

@[simp, grind =]
theorem distPrecondMatrixC_apply_self [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) (i : V) :
    distPrecondMatrixC hG A c i i =
      RCLike.ofReal (distPrecondDiag G A (geodesicWidth hG A) c i) := by
  simp [distPrecondMatrixC_def]

@[simp, grind =]
theorem distPrecondMatrixC_apply_of_ne [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) {i j : V} (hij : i ≠ j) :
    distPrecondMatrixC hG A c i j = 0 := by
  simp [distPrecondMatrixC_def, hij]

/-- `distPrecondMatrixC hG A c` equals `(distPrecondMatrix hG A c).map RCLike.ofReal`. -/
theorem distPrecondMatrixC_eq_map [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) :
    distPrecondMatrixC hG A c = (distPrecondMatrix hG A c).map RCLike.ofReal := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- `distPrecondMatrixC hG A c` is a diagonal matrix. -/
theorem distPrecondMatrixC_isDiag [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) (c : ℝ) :
    (distPrecondMatrixC hG A c).IsDiag := by
  rw [distPrecondMatrixC_def]
  exact Matrix.isDiag_diagonal _

/-- When `0 < c`, `distPrecondMatrixC hG A c` is nonsingular (`IsUnit`). -/
theorem isUnit_distPrecondMatrixC [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V 𝕜) {c : ℝ} (hc : 0 < c) :
    IsUnit (distPrecondMatrixC hG A c) := by
  rw [distPrecondMatrixC_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  refine Ne.isUnit ?_
  simp only [Function.comp_apply, distPrecondDiag_def, ne_eq, RCLike.ofReal_eq_zero]
  exact ne_of_gt (lt_of_lt_of_le hc (le_max_right _ _))

/-- For any `c : ℝ`, `distPrecondMatrixC hG A c - precondMatrixC hG A` is positive semidefinite. -/
theorem posSemidef_distPrecondMatrixC_sub [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V ℂ) (c : ℝ) :
    (distPrecondMatrixC hG A c - precondMatrixC hG A).PosSemidef := by
  have heq : distPrecondMatrixC hG A c - precondMatrixC hG A =
      Matrix.diagonal (fun i ↦
        ((distPrecondDiag G A (geodesicWidth hG A) c i -
          precondDiag G A (geodesicWidth hG A) i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq, Matrix.posSemidef_diagonal_iff]
  intro i
  rw [Complex.nonneg_iff]
  refine ⟨?_, rfl⟩
  simp only [Complex.ofReal_re, sub_nonneg, distPrecondDiag_def]
  exact le_max_left _ _

/-- PGDA converges exponentially when using the constructive distributed preconditioner
`distPrecondMatrixC hG A c` for any `0 < c`. -/
theorem pgda_distPrecond_converges [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (A : Matrix V V ℂ) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
      let u := pgdaLimit hG (distPrecondMatrixC_isDiag hG A c)
        (isUnit_distPrecondMatrixC hG A hc) (posSemidef_distPrecondMatrixC_sub hG A c) x₀
      A *ᵥ u = 0 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        Real.sqrt (∑ i : V, ‖pgdaIter (distPrecondMatrixC hG A c) A x₀ n i - u i‖ ^ 2) ≤
          C * r ^ n) ∧
      Filter.Tendsto (pgdaIter (distPrecondMatrixC hG A c) A x₀) Filter.atTop (nhds u) :=
  pgda_converges hG (distPrecondMatrixC_isDiag hG A c)
    (isUnit_distPrecondMatrixC hG A hc) (posSemidef_distPrecondMatrixC_sub hG A c)

end DistPrecond

/-! ### 4. Arbitrary Eigenvalue $\lambda$ Reduction and Almost-Sure Non-Vanishing -/

section EigenvalueReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Shifted-kernel equivalence: `(H - lam • 1) *ᵥ u = 0 ↔ H *ᵥ u = lam • u`. -/
theorem sub_smul_one_mulVec_eq_zero_iff (H : Matrix V V ℂ) (lam : ℂ) (u : V → ℂ) :
    (H - lam • (1 : Matrix V V ℂ)) *ᵥ u = 0 ↔ H *ᵥ u = lam • u := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- PGDA applied to `A := H - lam • 1` preserves `geodesicWidth` and converges exponentially to
a vector `u` satisfying `H *ᵥ u = lam • u`. -/
theorem pgda_eigenvalue_converges {G : SimpleGraph V} (hG : G.Connected)
    (H Q : Matrix V V ℂ) (lam : ℂ) (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG (H - lam • (1 : Matrix V V ℂ))).PosSemidef) :
    geodesicWidth hG (H - lam • (1 : Matrix V V ℂ)) = geodesicWidth hG H ∧
      ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
        let u := pgdaLimit hG hQ_diag hQ_unit hQP x₀
        H *ᵥ u = lam • u ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
          Real.sqrt (∑ i : V,
            ‖pgdaIter Q (H - lam • (1 : Matrix V V ℂ)) x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
        Filter.Tendsto (pgdaIter Q (H - lam • (1 : Matrix V V ℂ)) x₀) Filter.atTop (nhds u) := by
  refine ⟨geodesicWidth_sub_smul_one hG H lam, ?_⟩
  obtain ⟨r, hr, hconv⟩ := pgda_converges hG hQ_diag hQ_unit hQP
  refine ⟨r, hr, fun x₀ ↦ ?_⟩
  obtain ⟨hAu, hbound, htend⟩ := hconv x₀
  exact ⟨(sub_smul_one_mulVec_eq_zero_iff H lam _).mp hAu, hbound, htend⟩

/-- When `lam` is an eigenvalue of `H` (`∃ v ≠ 0, H *ᵥ v = lam • v`), for `x₀` distributed according
to `uniform01PiMeasure V`, the PGDA limit `u` is almost surely nonzero and satisfies
`H *ᵥ u = lam • u`. -/
theorem pgda_eigenvalue_ae_ne_zero {G : SimpleGraph V} (hG : G.Connected)
    (H Q : Matrix V V ℂ) (lam : ℂ) (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG (H - lam • (1 : Matrix V V ℂ))).PosSemidef)
    (heig : ∃ v : V → ℂ, v ≠ 0 ∧ H *ᵥ v = lam • v) :
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      let u := pgdaLimit hG hQ_diag hQ_unit hQP (Complex.ofReal ∘ x₀)
      u ≠ 0 ∧ H *ᵥ u = lam • u := by
  have hker : ∃ v : V → ℂ, v ≠ 0 ∧ (H - lam • (1 : Matrix V V ℂ)) *ᵥ v = 0 := by
    obtain ⟨v, hv_ne, hv_eig⟩ := heig
    exact ⟨v, hv_ne, (sub_smul_one_mulVec_eq_zero_iff H lam v).mpr hv_eig⟩
  have hae := pgdaLimit_ae_ne_zero hG hQ_diag hQ_unit hQP hker
  refine hae.mono fun x₀ hx₀ ↦ ⟨hx₀, ?_⟩
  exact (sub_smul_one_mulVec_eq_zero_iff H lam _).mp
    (mulVec_pgdaLimit_eq_zero hG hQ_diag hQ_unit hQP (Complex.ofReal ∘ x₀))

end EigenvalueReduction

/-! ### 5. Vertex-Level Distributed Realization Equivalence -/

section AlgorithmPreIter

variable {V : Type*} [DecidableEq V]

/-- Pre-iteration local matrix entry `A_loc(i, j) = H(i, j) - lam * δ(i, j)` at vertex `i`. -/
def pgdaAlgoPreA (H : Matrix V V ℂ) (lam : ℂ) (i j : V) : ℂ :=
  H i j - lam * (if i = j then 1 else 0)

/-- Definitional expansion of `pgdaAlgoPreA`. -/
theorem pgdaAlgoPreA_def (H : Matrix V V ℂ) (lam : ℂ) (i j : V) :
    pgdaAlgoPreA H lam i j = H i j - lam * (if i = j then 1 else 0) :=
  rfl

/-- Pre-iteration scaled adjoint entry
`\tilde A_loc(j, i) = (Q i i)⁻¹ ^ 2 * star (H j i - lam * δ j i)` stored at vertex `i`. -/
noncomputable def pgdaAlgoPreTildeA (Q H : Matrix V V ℂ) (lam : ℂ) (j i : V) : ℂ :=
  (Q i i)⁻¹ ^ 2 * star (H j i - lam * (if j = i then 1 else 0))

/-- Definitional expansion of `pgdaAlgoPreTildeA`. -/
theorem pgdaAlgoPreTildeA_def (Q H : Matrix V V ℂ) (lam : ℂ) (j i : V) :
    pgdaAlgoPreTildeA Q H lam j i =
      (Q i i)⁻¹ ^ 2 * star (H j i - lam * (if j = i then 1 else 0)) :=
  rfl

end AlgorithmPreIter

section AlgorithmRealization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One synchronous 2-round `hopBall` message-passing iteration of PGDA at vertex `i`:
round 1 computes `tilde_x(k) = ∑ j ∈ B(k, w), A_loc(k, j) * x(j)` and exchanges `tilde_x` with
`w`-hop neighbors; round 2 computes `hat_x(i) = ∑ j ∈ B(i, w), \tilde A_loc(j, i) * tilde_x(j)` and
updates `x(i) - hat_x(i)`. -/
noncomputable def pgdaAlgoStep {G : SimpleGraph V} (hG : G.Connected)
    (H : Matrix V V ℂ) (lam : ℂ) (Q : Matrix V V ℂ) (x : V → ℂ) (i : V) : ℂ :=
  let w := geodesicWidth hG H
  let tildeX : V → ℂ := fun k ↦ ∑ j ∈ hopBall G k w, pgdaAlgoPreA H lam k j * x j
  let hatX : ℂ := ∑ j ∈ hopBall G i w, pgdaAlgoPreTildeA Q H lam j i * tildeX j
  x i - hatX

/-- Definitional expansion of `pgdaAlgoStep`. -/
theorem pgdaAlgoStep_def {G : SimpleGraph V} (hG : G.Connected)
    (H : Matrix V V ℂ) (lam : ℂ) (Q : Matrix V V ℂ) (x : V → ℂ) (i : V) :
    pgdaAlgoStep hG H lam Q x i =
      x i - ∑ j ∈ hopBall G i (geodesicWidth hG H),
        pgdaAlgoPreTildeA Q H lam j i *
          ∑ m ∈ hopBall G j (geodesicWidth hG H), pgdaAlgoPreA H lam j m * x m :=
  rfl

/-- Sequence of iterates produced by the vertex-level distributed realization of PGDA. -/
noncomputable def pgdaAlgoIter {G : SimpleGraph V} (hG : G.Connected)
    (H : Matrix V V ℂ) (lam : ℂ) (Q : Matrix V V ℂ) (x₀ : V → ℂ) : ℕ → V → ℂ
  | 0 => x₀
  | n + 1 => pgdaAlgoStep hG H lam Q (pgdaAlgoIter hG H lam Q x₀ n)

/-- Zeroth iterate of `pgdaAlgoIter`. -/
@[simp]
theorem pgdaAlgoIter_zero {G : SimpleGraph V} (hG : G.Connected)
    (H : Matrix V V ℂ) (lam : ℂ) (Q : Matrix V V ℂ) (x₀ : V → ℂ) :
    pgdaAlgoIter hG H lam Q x₀ 0 = x₀ :=
  rfl

/-- Successor iterate of `pgdaAlgoIter`. -/
@[simp]
theorem pgdaAlgoIter_succ {G : SimpleGraph V} (hG : G.Connected)
    (H : Matrix V V ℂ) (lam : ℂ) (Q : Matrix V V ℂ) (x₀ : V → ℂ) (n : ℕ) :
    pgdaAlgoIter hG H lam Q x₀ (n + 1) =
      pgdaAlgoStep hG H lam Q (pgdaAlgoIter hG H lam Q x₀ n) :=
  rfl

private lemma pgdaAlgoStep_eq_pgdaStep {G : SimpleGraph V} (hG : G.Connected)
    (H : Matrix V V ℂ) (lam : ℂ) {Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (x : V → ℂ) :
    pgdaAlgoStep hG H lam Q x = pgdaStep Q (H - lam • (1 : Matrix V V ℂ)) x := by
  set A : Matrix V V ℂ := H - lam • (1 : Matrix V V ℂ)
  set w : ℕ := geodesicWidth hG H
  have hwA : HasGeodesicWidthLe G A w := by
    simpa [w, A, geodesicWidth_sub_smul_one] using hasGeodesicWidthLe_geodesicWidth hG A
  have hpreA : ∀ k m : V, pgdaAlgoPreA H lam k m = A k m := by
    intro k m
    by_cases hkm : k = m <;> simp [pgdaAlgoPreA_def, A, hkm]
  have hpreTildeA : ∀ j i : V, pgdaAlgoPreTildeA Q H lam j i = (Q i i)⁻¹ ^ 2 * Aᴴ i j := by
    intro j i
    by_cases hji : j = i <;> simp [pgdaAlgoPreTildeA_def, Matrix.conjTranspose_apply, A, hji]
  have htilde : ∀ j : V, (∑ m ∈ hopBall G j w, pgdaAlgoPreA H lam j m * x m) = (A *ᵥ x) j := by
    intro j
    rw [Matrix.mulVec_apply, dotProduct]
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
    rw [hpreA j m, eq_zero_of_not_mem_hopBall hwA hm, zero_mul]
  have hQinv_diag : Q⁻¹ = Matrix.diagonal (fun i ↦ (Q i i)⁻¹) :=
    inv_eq_diagonal_of_isDiag hQ_diag hQ_unit
  funext i
  rw [pgdaAlgoStep_def, pgdaStep_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  congr 1
  have hhat : (∑ j ∈ hopBall G i w,
      pgdaAlgoPreTildeA Q H lam j i * ∑ m ∈ hopBall G j w, pgdaAlgoPreA H lam j m * x m) =
      ∑ j : V, ((Q i i)⁻¹ ^ 2 * Aᴴ i j) * (A *ᵥ x) j := by
    simp_rw [htilde, hpreTildeA]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hAji0 : A j i = 0 := eq_zero_of_not_mem_hopBall_col hwA hj
    have hAHij0 : Aᴴ i j = 0 := by rw [Matrix.conjTranspose_apply, hAji0, star_zero]
    rw [hAHij0, mul_zero, zero_mul]
  rw [hhat]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hQinv2 : Q⁻¹ ^ 2 = Matrix.diagonal (fun k ↦ (Q k k)⁻¹ ^ 2) := by
    rw [hQinv_diag, sq, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    rw [sq]
  calc (Q i i)⁻¹ ^ 2 * ∑ j : V, Aᴴ i j * (A *ᵥ x) j
      = (Q i i)⁻¹ ^ 2 * (Aᴴ *ᵥ (A *ᵥ x)) i := by
        simp [Matrix.mulVec_apply, dotProduct]
    _ = (Q⁻¹ ^ 2 *ᵥ (Aᴴ *ᵥ (A *ᵥ x))) i := by
        rw [hQinv2, Matrix.mulVec_diagonal]
    _ = ((Q⁻¹ ^ 2 * Aᴴ) *ᵥ (A *ᵥ x)) i := by
        rw [← mulVec_assoc' (Q⁻¹ ^ 2) Aᴴ (A *ᵥ x)]
    _ = ((Q⁻¹ ^ 2 * (Aᴴ * A)) *ᵥ x) i := by
        rw [← mulVec_assoc' (Q⁻¹ ^ 2 * Aᴴ) A x, Matrix.mul_assoc]

/-- Exact equivalence between the vertex-level distributed 2-round `hopBall` algorithm
`pgdaAlgoIter` and the centralized matrix iteration `pgdaIter Q (H - lam • 1)`. -/
theorem pgdaAlgoIter_eq_pgdaIter {G : SimpleGraph V} (hG : G.Connected)
    (H : Matrix V V ℂ) (lam : ℂ) {Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (x₀ : V → ℂ) (n : ℕ) :
    pgdaAlgoIter hG H lam Q x₀ n = pgdaIter Q (H - lam • (1 : Matrix V V ℂ)) x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pgdaAlgoIter_succ, pgdaIter_succ, ih]
    exact pgdaAlgoStep_eq_pgdaStep hG H lam hQ_diag hQ_unit _

end AlgorithmRealization

/-! ### 6. Hyperlink Matrix $\mathbf{W}$ -/

section HyperlinkMatrix

variable {V : Type*} [Fintype V]

/-- The hyperlink matrix `W` of a finite simple graph `G`, with entries `W i j = (G.degree j)⁻¹`
when `G.Adj i j` and `0` otherwise. -/
noncomputable def hyperlinkMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if G.Adj i j then (G.degree j : ℝ)⁻¹ else 0

/-- Definitional expansion of `hyperlinkMatrix`. -/
theorem hyperlinkMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    hyperlinkMatrix G = Matrix.of fun i j ↦ if G.Adj i j then (G.degree j : ℝ)⁻¹ else 0 :=
  rfl

/-- Entrywise evaluation of `hyperlinkMatrix`. -/
@[simp, grind =]
theorem hyperlinkMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    hyperlinkMatrix G i j = if G.Adj i j then (G.degree j : ℝ)⁻¹ else 0 :=
  rfl

/-- Every entry of `hyperlinkMatrix G` is nonnegative. -/
theorem hyperlinkMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ hyperlinkMatrix G i j := by
  rw [hyperlinkMatrix_apply]
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- `hyperlinkMatrix G` has geodesic-width at most `1` on `G`. -/
theorem hasGeodesicWidthLe_hyperlinkMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasGeodesicWidthLe G (hyperlinkMatrix G) 1 := by
  intro i j hij
  rw [hyperlinkMatrix_apply]
  split_ifs with hadj
  · have hed1 : G.edist i j = 1 := G.edist_eq_one_iff_adj.mpr hadj
    rw [hed1] at hij
    exact absurd hij (lt_irrefl _)
  · rfl

/-- When `0 < G.degree j`, column `j` of `hyperlinkMatrix G` sums to `1` (so `hyperlinkMatrix G` is
left stochastic whenever `G` has no isolated vertices). -/
theorem sum_hyperlinkMatrix_col (G : SimpleGraph V) [DecidableRel G.Adj] {j : V}
    (hj : 0 < G.degree j) :
    ∑ i : V, hyperlinkMatrix G i j = 1 := by
  have hdeg_ne : (G.degree j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hj)
  have hsum : (∑ i : V, hyperlinkMatrix G i j) =
      ∑ _i ∈ G.neighborFinset j, (G.degree j : ℝ)⁻¹ := by
    simp only [hyperlinkMatrix_apply]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  rw [hsum, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
    mul_inv_cancel₀ hdeg_ne]

/-- The degree vector `j ↦ (G.degree j : ℝ)` is a right eigenvector of `hyperlinkMatrix G` with
eigenvalue `1` whenever every vertex has positive degree. -/
theorem hyperlinkMatrix_mulVec_deg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ j : V, 0 < G.degree j) :
    hyperlinkMatrix G *ᵥ (fun j ↦ (G.degree j : ℝ)) = fun j ↦ (G.degree j : ℝ) := by
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, hyperlinkMatrix_apply, ite_mul,
    zero_mul]
  have hsum :
      (∑ j : V, if G.Adj i j then (G.degree j : ℝ)⁻¹ * (G.degree j : ℝ) else 0) =
        ∑ _j ∈ G.neighborFinset i, (1 : ℝ) := by
    rw [← Finset.sum_filter]
    have hsub : Finset.univ.filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
      ext j
      simp [SimpleGraph.mem_neighborFinset]
    rw [hsub]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hj
    have hne : (G.degree j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hdeg j))
    exact inv_mul_cancel₀ hne
  rw [hsum, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]

/-- Every vertex in a connected graph on at least `2` vertices has positive degree. -/
theorem hyperlinkMatrix_connected_degree_pos {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) (j : V) :
    0 < G.degree j := by
  have h1 : 1 < Fintype.card V := lt_of_lt_of_le one_lt_two hcard
  obtain ⟨i, hij⟩ := Fintype.exists_ne_of_one_lt_card h1 j
  exact (hG j i).degree_pos_left hij.symm

/-- For a connected graph on at least `2` vertices, `1` is an eigenvalue of the complexified
hyperlink matrix `(hyperlinkMatrix G).map Complex.ofReal`, witnessed by the nonzero degree
vector. -/
theorem hyperlinkMatrixC_mulVec_deg {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V → ℂ, v ≠ 0 ∧
      (hyperlinkMatrix G).map Complex.ofReal *ᵥ v = (1 : ℂ) • v := by
  have hdeg := hyperlinkMatrix_connected_degree_pos hG hcard
  refine ⟨fun j ↦ ((G.degree j : ℝ) : ℂ), ?_, ?_⟩
  · obtain ⟨j₀⟩ := hG.nonempty
    intro hv0
    have h0 := congr_fun hv0 j₀
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero, Nat.cast_eq_zero] at h0
    exact (Nat.pos_iff_ne_zero.mp (hdeg j₀)) h0
  · rw [one_smul]
    funext i
    have hreal := congr_fun (hyperlinkMatrix_mulVec_deg G hdeg) i
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply] at hreal ⊢
    simp only [Matrix.map_apply]
    exact_mod_cast hreal

/-- PGDA applied to the complexified hyperlink matrix `(hyperlinkMatrix G).map Complex.ofReal` at
eigenvalue `1` converges exponentially to a vector `u` satisfying `W_C *ᵥ u = u`. -/
theorem pgda_hyperlinkMatrix_converges [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] {Q : Matrix V V ℂ} (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG
      ((hyperlinkMatrix G).map Complex.ofReal - (1 : Matrix V V ℂ))).PosSemidef) :
    geodesicWidth hG ((hyperlinkMatrix G).map Complex.ofReal) ≤ 1 ∧
      ∃ r : ℝ, (0 ≤ r ∧ r < 1) ∧ ∀ x₀ : V → ℂ,
        let Wc := (hyperlinkMatrix G).map Complex.ofReal
        let u := pgdaLimit hG hQ_diag hQ_unit hQP x₀
        Wc *ᵥ u = u ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
          Real.sqrt (∑ i : V, ‖pgdaIter Q (Wc - 1) x₀ n i - u i‖ ^ 2) ≤ C * r ^ n) ∧
        Filter.Tendsto (pgdaIter Q (Wc - 1) x₀) Filter.atTop (nhds u) := by
  set Wc : Matrix V V ℂ := (hyperlinkMatrix G).map Complex.ofReal
  have hwidth : geodesicWidth hG Wc ≤ 1 := by
    refine geodesicWidth_le hG fun i j hij ↦ ?_
    dsimp only [Wc]
    rw [Matrix.map_apply, hasGeodesicWidthLe_hyperlinkMatrix G i j hij, Complex.ofReal_zero]
  have h1 : Wc - (1 : ℂ) • (1 : Matrix V V ℂ) = Wc - 1 := by rw [one_smul]
  have hQP' : (Q - precondMatrixC hG (Wc - (1 : ℂ) • (1 : Matrix V V ℂ))).PosSemidef := by
    rwa [h1]
  obtain ⟨_, r, hr, hconv⟩ := pgda_eigenvalue_converges hG Wc Q 1 hQ_diag hQ_unit hQP'
  refine ⟨hwidth, r, hr, fun x₀ ↦ ?_⟩
  obtain ⟨hu, hbound, htend⟩ := hconv x₀
  have hu_eq :
      pgdaLimit hG hQ_diag hQ_unit hQP' x₀ = pgdaLimit hG hQ_diag hQ_unit hQP x₀ :=
    pgdaLimit_congr_matrix hG h1 hQ_diag hQ_unit hQP' hQP x₀
  have hiter_eq : pgdaIter Q (Wc - (1 : ℂ) • (1 : Matrix V V ℂ)) x₀ = pgdaIter Q (Wc - 1) x₀ := by
    rw [h1]
  have hone : ∀ v : V → ℂ, (1 : ℂ) • v = v := one_smul ℂ
  rw [hone] at hu
  rw [hu_eq] at hu
  rw [hiter_eq, hu_eq] at htend
  refine ⟨hu, ?_, htend⟩
  obtain ⟨C, hC0, hCn⟩ := hbound
  refine ⟨C, hC0, fun n ↦ ?_⟩
  have hCn' := hCn n
  rw [hiter_eq, hu_eq] at hCn'
  exact hCn'

/-- On a connected graph with at least `2` vertices, PGDA applied to the complexified hyperlink
matrix at eigenvalue `1` with i.i.d. `Uniform[0, 1]` initialization almost surely converges to a
nonzero `1`-eigenvector. -/
theorem pgda_hyperlinkMatrix_ae_ne_zero [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) {Q : Matrix V V ℂ}
    (hQ_diag : Q.IsDiag) (hQ_unit : IsUnit Q)
    (hQP : (Q - precondMatrixC hG
      ((hyperlinkMatrix G).map Complex.ofReal - (1 : Matrix V V ℂ))).PosSemidef) :
    ∀ᵐ x₀ ∂(uniform01PiMeasure V),
      let u := pgdaLimit hG hQ_diag hQ_unit hQP (Complex.ofReal ∘ x₀)
      u ≠ 0 ∧ (hyperlinkMatrix G).map Complex.ofReal *ᵥ u = u := by
  set Wc : Matrix V V ℂ := (hyperlinkMatrix G).map Complex.ofReal
  have h1 : Wc - (1 : ℂ) • (1 : Matrix V V ℂ) = Wc - 1 := by rw [one_smul]
  have hQP' : (Q - precondMatrixC hG (Wc - (1 : ℂ) • (1 : Matrix V V ℂ))).PosSemidef := by
    rwa [h1]
  have hae := pgda_eigenvalue_ae_ne_zero hG Wc Q 1 hQ_diag hQ_unit hQP'
    (hyperlinkMatrixC_mulVec_deg hG hcard)
  refine hae.mono fun x₀ hx₀ ↦ ?_
  dsimp only at hx₀ ⊢
  have hu_eq :
      pgdaLimit hG hQ_diag hQ_unit hQP' (Complex.ofReal ∘ x₀) =
        pgdaLimit hG hQ_diag hQ_unit hQP (Complex.ofReal ∘ x₀) :=
    pgdaLimit_congr_matrix hG h1 hQ_diag hQ_unit hQP' hQP (Complex.ofReal ∘ x₀)
  have hone : ∀ v : V → ℂ, (1 : ℂ) • v = v := one_smul ℂ
  rw [hone] at hx₀
  rw [hu_eq] at hx₀
  exact hx₀

end HyperlinkMatrix

end Papers.arxiv_2011_11223
