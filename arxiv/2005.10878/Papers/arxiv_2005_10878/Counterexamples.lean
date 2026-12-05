module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamideh Sadat Fazael Ardakani, Sajad Daei,
   Farzan Haddadi, "Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in
   Presence of Subspace Prior Information", arXiv:2005.10878 (v2),
   https://arxiv.org/abs/2005.10878, DOI: https://doi.org/10.1109/TSP.2022.3169896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_10878.PrincipalBases
public import Papers.arxiv_2005_10878.ErrorBounds

import Mathlib.Data.Finset.Powerset
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Genuine-Carrier Counterexamples and Sharp RIP Rank-Upscaling Repair

This module formalizes four concrete genuine-carrier counterexamples and repairs for statement
discrepancies in `multiweight_main.tex` (`arXiv:2005.10878v2`), under standard Lean axioms:

1. **Unscaled noise bound in Theorem 1** (Eq. (11), `multiweight_main.tex`, L301–303):
   `Papers.arxiv_2005_10878.not_unscaled_bound_theorem1_fin_two` exhibits a `2 × 2` rank-`1`
   matrix, exact subspace prior, `measurementOp` on `EuclideanSpace ℝ (Fin 4)` with
   `\delta_{32} = 2/5 \le \mathrm{eftekhariRIPBound}(2, 0)`, and noise `e = 1` where the
   minimizer `\widehat{X}` satisfies `\|\widehat{X} - X\|_F = 10/3 > 1`.
2. **Remark 1 RIP rank-upscaling** (Section II, `multiweight_main.tex`, L313–315):
   `Papers.arxiv_2005_10878.not_hasUnsquaredRankRIP_thirtyTwo_of_five_fin_thirtyTwo` constructs
   a scaled trace-zero projection on `Matrix (Fin 32) (Fin 32) ℝ` with `\delta_5 \le 0.05` and
   `\delta_{32} = 1 > 0.42`, while
   `Papers.arxiv_2005_10878.hasUnsquaredRankRIP_thirtyTwo_of_five` proves the sharp positive
   subset-averaging repair `\delta_{5r} \le 0.02 \implies \delta_{32r} \le 0.42`.
3. **Boundary RIP denominator vanishing** (Eqs. (13), (19), (53)–(54),
   `multiweight_main.tex`, L338–358, L870–877):
   `Papers.arxiv_2005_10878.recovery_denominator_eq_zero_at_ripBound` verifies that at
   `\delta = \mathrm{multiWeightRIPBound}(\rho)` the algebraic denominator `1 - ((1+\delta)/
   (1-\delta))\rho` vanishes identically.
4. **Unadjusted Theorem 2 when `r' > r`** (Section III, `multiweight_main.tex`,
   L330–359; Appendix B, L861, L891):
   `Papers.arxiv_2005_10878.not_unadjusted_theorem2_when_prior_dim_large` exhibits a rank-`1`
   recovery instance in `Matrix (Fin 202) (Fin 202) ℝ` with `r' = 201`, `\Lambda_2 = \Gamma_2 = 0`,
   and `\delta_{32} = 1/10 < \mathrm{multiWeightRIPBound}(\rho)` where exact noiseless recovery
   fails with Frobenius error `\sqrt{200}`.

## Main declarations

- `Papers.arxiv_2005_10878.not_unscaled_bound_theorem1_fin_two`
- `Papers.arxiv_2005_10878.not_hasUnsquaredRankRIP_thirtyTwo_of_five_fin_thirtyTwo`
- `Papers.arxiv_2005_10878.hasUnsquaredRankRIP_thirtyTwo_of_five`
- `Papers.arxiv_2005_10878.recovery_denominator_eq_zero_at_ripBound`
- `Papers.arxiv_2005_10878.not_unadjusted_theorem2_when_prior_dim_large`

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Section II: Theorem 1 (Eqs. (10)–(12), L295–311) and Remark 1 (L313–315).
  - Section III & Appendix B: Theorem 2 (Eqs. (13)–(19), L330–359), and Eqs. (53)–(54)
    (L861, L870–877, L891).

## Formalization notes

- See `README.md#formalization-notes` for full documentation of all four statement discrepancies
  and repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Counterexample to the Unscaled Error Bound in Theorem 1 -/

section Theorem1Counterexample

private lemma trace_mul_transpose_single {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Z : Matrix m n ℝ) (i : m) (j : n) (c : ℝ) :
    (Z * (c • Matrix.single i j (1 : ℝ))ᵀ).trace = c * Z i j := by
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.transpose_single, Matrix.trace]
  congr 1
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro a _ hai
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hai.symm]
  · intro h
    exact absurd (Finset.mem_univ i) h

private def measScalingFinTwo : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k ↦ ((3 : ℝ) / 5) • Matrix.single ⟨k.1 / 2, by omega⟩ ⟨k.1 % 2, by omega⟩ 1

private lemma norm_measurementOp_measScalingFinTwo (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖measurementOp measScalingFinTwo Z‖ = (3 / 5) * matrixFrobNorm Z := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (matrixFrobNorm_nonneg Z))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, matrixFrobNorm_sq, Fin.sum_univ_four]
  have hcomp : ∀ k : Fin 4,
      ((measurementOp measScalingFinTwo Z).ofLp k) ^ 2 =
        ((3 : ℝ) / 5) ^ 2 * (Z ⟨k.1 / 2, by omega⟩ ⟨k.1 % 2, by omega⟩) ^ 2 := fun k ↦ by
    rw [measurementOp_apply, measScalingFinTwo, trace_mul_transpose_single, mul_pow]
  simp_rw [hcomp]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [Fin.mk.injEq]
  ring

private lemma abs_entry_le_matrixFrobNorm {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℝ) (i : m) (j : n) : |Z i j| ≤ matrixFrobNorm Z := by
  refine (sq_le_sq₀ (abs_nonneg _) (matrixFrobNorm_nonneg Z)).mp ?_
  rw [sq_abs, matrixFrobNorm_sq]
  have hrow : Z i j ^ 2 ≤ ∑ b : n, Z i b ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun b ↦ ‖Z i b‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hcol : ∑ b : n, Z i b ^ 2 ≤ ∑ a : m, ∑ b : n, ‖Z a b‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun a ↦ ∑ b : n, ‖Z a b‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact hrow.trans hcol

private lemma truncatedSVD_eq_self_of_rank_le_aux {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {r : ℕ} (hA : A.rank ≤ r) :
    A.truncatedSVD r = A := by
  have h0 : ‖A - A.truncatedSVD r‖ = 0 := by
    rw [A.l2_opNorm_sub_truncatedSVD r, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin]
    exact hA
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

private lemma rank_diagonal_one_fin_two (a : ℝ) (ha : a ≠ 0) :
    (Matrix.diagonal ![a, (0 : ℝ)]).rank = 1 := by
  rw [Matrix.rank_diagonal, Fintype.card_eq_one_iff]
  refine ⟨⟨0, by simp [ha]⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  fin_cases i
  · rfl
  · simp at hi

/-- **Counterexample to the unscaled error bound in Theorem 1** (Eq. (11), `multiweight_main.tex`,
L301–303): for `X = \mathrm{diag}(10, 0)`, exact rank-`1` prior subspaces, `\lambda = \gamma = 1`,
`\delta_{32}(\mathcal{A}) = 2/5 \le \mathrm{eftekhariRIPBound}(2, 0)`, and noise `e = 1`, the
uniformly weighted minimizer `\widehat{X} = \mathrm{diag}(20/3, 0)` violates
`\|\widehat{X} - X\|_F \le \|X_{r^+}\|_* / \sqrt{r} + e` (`10/3 > 1`). -/
theorem not_unscaled_bound_theorem1_fin_two :
    ∃ (𝒜 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (X E_mat X_hat : Matrix (Fin 2) (Fin 2) ℝ)
      (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (e δ : ℝ),
      X.rank = 1 ∧ X.truncatedSVD 1 = X ∧ truncatedSVDResidual X 1 = 0 ∧
      Module.finrank ℝ U_tilde = 1 ∧ Module.finrank ℝ V_tilde = 1 ∧
      HasUnsquaredRankRIP 𝒜 (32 * 1) δ ∧
      let θ_u := (colSubspace (X.truncatedSVD 1)).principalAngles U_tilde 0
      let θ_v := (rowSubspace (X.truncatedSVD 1)).principalAngles V_tilde 0
      δ ≤ eftekhariRIPBound (eftekhariAlpha1 1 1 θ_u θ_v)
        (eftekhariAlpha2 1 1 θ_u θ_v) ∧
      0 ≤ e ∧ ‖𝒜 E_mat‖ ≤ e ∧
      IsUniformWeightedMinSolution 𝒜 (𝒜 (X + E_mat)) e U_tilde V_tilde 1 1 X_hat ∧
      nuclearNorm (truncatedSVDResidual X 1) / Real.sqrt (1 : ℝ) + e <
        matrixFrobNorm (X_hat - X) := by
  let 𝒜 := measurementOp measScalingFinTwo
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 0]
  let E_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-5 / 3, 0]
  let X_hat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![20 / 3, 0]
  let U_tilde := colSubspace X
  let V_tilde := rowSubspace X
  refine ⟨𝒜, X, E_mat, X_hat, U_tilde, V_tilde, 1, 2 / 5, ?_⟩
  have hX_rank : X.rank = 1 := rank_diagonal_one_fin_two 10 (by norm_num)
  have hX_svd : X.truncatedSVD 1 = X := truncatedSVD_eq_self_of_rank_le_aux hX_rank.le
  have hX_res : truncatedSVDResidual X 1 = 0 := by
    rw [truncatedSVDResidual_def, hX_svd, sub_self]
  have hU_dim : Module.finrank ℝ U_tilde = 1 := by
    rw [finrank_colSubspace, hX_rank]
  have hV_dim : Module.finrank ℝ V_tilde = 1 := by
    rw [finrank_rowSubspace, hX_rank]
  have hRIP : HasUnsquaredRankRIP 𝒜 (32 * 1) (2 / 5) := by
    rw [hasUnsquaredRankRIP_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun Z _ ↦ ?_⟩
    rw [norm_measurementOp_measScalingFinTwo]
    have hnn := matrixFrobNorm_nonneg Z
    constructor <;> linarith
  have hδ_le :
      (2 : ℝ) / 5 ≤ eftekhariRIPBound
        (eftekhariAlpha1 1 1
          ((colSubspace (X.truncatedSVD 1)).principalAngles U_tilde 0)
          ((rowSubspace (X.truncatedSVD 1)).principalAngles V_tilde 0))
        (eftekhariAlpha2 1 1
          ((colSubspace (X.truncatedSVD 1)).principalAngles U_tilde 0)
          ((rowSubspace (X.truncatedSVD 1)).principalAngles V_tilde 0)) := by
    rw [eftekhariAlpha1_one_one, eftekhariAlpha2_one_one]
    linarith [eftekhariRIPBound_one_one_gt.1]
  have hE_frob : matrixFrobNorm E_mat = 5 / 3 := by
    refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (by norm_num)).mp ?_
    rw [matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [E_mat, Matrix.diagonal_apply]
  have hE_norm : ‖𝒜 E_mat‖ ≤ 1 := by
    rw [norm_measurementOp_measScalingFinTwo, hE_frob]
    norm_num
  have hfeas : IsFeasibleMeasurement 𝒜 (𝒜 (X + E_mat)) 1 X_hat := by
    rw [isFeasibleMeasurement_iff, ← map_sub, norm_measurementOp_measScalingFinTwo]
    have hdiff : matrixFrobNorm (X + E_mat - X_hat) = 5 / 3 := by
      refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (by norm_num)).mp ?_
      rw [matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [X, E_mat, X_hat, Matrix.diagonal_apply]
    rw [hdiff]
    norm_num
  have hopt : IsUniformWeightedMinSolution 𝒜 (𝒜 (X + E_mat)) 1 U_tilde V_tilde 1 1 X_hat := by
    rw [isUniformWeightedMinSolution_def]
    refine ⟨hfeas, fun Z hZ ↦ ?_⟩
    simp only [uniformWeightMatrix_one, Matrix.one_mul, Matrix.mul_one]
    rw [isFeasibleMeasurement_iff, ← map_sub, norm_measurementOp_measScalingFinTwo] at hZ
    have hZ_frob : matrixFrobNorm (X + E_mat - Z) ≤ 5 / 3 := by linarith
    have h00_abs := (abs_entry_le_matrixFrobNorm (X + E_mat - Z) 0 0).trans hZ_frob
    have h00 : (X + E_mat - Z) 0 0 = 25 / 3 - Z 0 0 := by
      simp [X, E_mat]
      norm_num
    rw [h00] at h00_abs
    have hZ00 : 20 / 3 ≤ Z 0 0 := by linarith [(abs_le.mp h00_abs).2]
    have hXhat_nuc : nuclearNorm X_hat = 20 / 3 := by
      simp only [X_hat]
      rw [Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]
      norm_num
    have hZ_nuc : matrixFrobNorm Z ≤ nuclearNorm Z := by
      open scoped Matrix.Norms.Frobenius in
      rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
      exact Matrix.frobenius_norm_le_nuclearNorm Z
    have hZ00_le : 20 / 3 ≤ matrixFrobNorm Z :=
      hZ00.trans ((le_abs_self _).trans (abs_entry_le_matrixFrobNorm Z 0 0))
    linarith
  have hgap : nuclearNorm (truncatedSVDResidual X 1) / Real.sqrt (1 : ℝ) + 1 <
      matrixFrobNorm (X_hat - X) := by
    have hdiff : matrixFrobNorm (X_hat - X) = 10 / 3 := by
      refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (by norm_num)).mp ?_
      rw [matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [X, X_hat, Matrix.diagonal_apply]
    rw [hX_res, Matrix.nuclearNorm_zero, zero_div, zero_add, hdiff]
    norm_num
  exact ⟨hX_rank, hX_svd, hX_res, hU_dim, hV_dim, hRIP, hδ_le, zero_le_one, hE_norm, hopt, hgap⟩

end Theorem1Counterexample

/-! ### 2. Remark 1 RIP Rank-Upscaling Counterexample and Sharp Repair -/

section Remark1RankUpscaling

private lemma matrixFrobNorm_traceZeroProjVec_sq (N : ℕ) (hN : 1 ≤ N)
    (X : Matrix (Fin N) (Fin N) ℝ) :
    ‖Matrix.traceZeroProjVec N X‖ ^ 2 = matrixFrobNorm X ^ 2 - X.trace ^ 2 / N := by
  have h := Matrix.norm_sq_traceZeroProj hN X
  rw [Matrix.norm_traceZeroProjVec, h, Matrix.matrixFrobNorm_eq_frobenius_norm]

/-- **Counterexample to unadjusted Remark 1 rank-upscaling** (`multiweight_main.tex`, L313–315):
the scaled trace-zero projection `\mathcal{A} = (26/25) \mathrm{traceZeroProjVec}_{32}` satisfies
`HasUnsquaredRankRIP 𝒜 (5 * 1) (5 / 100)`, yet fails `HasUnsquaredRankRIP 𝒜 (32 * 1) \delta` for
every `\delta \le 42 / 100` (since `\mathcal{A}(I_{32}) = 0`). -/
theorem not_hasUnsquaredRankRIP_thirtyTwo_of_five_fin_thirtyTwo :
    ∃ 𝒜 : Matrix (Fin 32) (Fin 32) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (32 * 32 - 1)),
      HasUnsquaredRankRIP 𝒜 (5 * 1) (5 / 100) ∧
        ¬ HasUnsquaredRankRIP 𝒜 (32 * 1) (42 / 100) ∧
        ∀ δ : ℝ, δ ≤ 42 / 100 → ¬ HasUnsquaredRankRIP 𝒜 (32 * 1) δ := by
  let 𝒜 : Matrix (Fin 32) (Fin 32) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (32 * 32 - 1)) :=
    ((26 : ℝ) / 25) • Matrix.traceZeroProjVec 32
  have hrip5 := Matrix.hasRankRIP_traceZeroProjVec (N := 32) (by norm_num) 5
  have h5 : HasUnsquaredRankRIP 𝒜 (5 * 1) (5 / 100) := by
    rw [hasUnsquaredRankRIP_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun X hX ↦ ?_⟩
    have hnorm_eq : ‖𝒜 X‖ = (26 / 25) * ‖Matrix.traceZeroProjVec 32 X‖ := by
      simp only [𝒜, LinearMap.smul_apply, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 26 / 25)]
    have hlow_sq := hrip5.le_norm_sq hX
    rw [← Matrix.matrixFrobNorm_eq_frobenius_norm,
      show (1 - ((5 : ℕ) : ℝ) / ((32 : ℕ) : ℝ)) = 27 / 32 by norm_num] at hlow_sq
    have hup_sq : ‖Matrix.traceZeroProjVec 32 X‖ ^ 2 ≤ matrixFrobNorm X ^ 2 := by
      rw [matrixFrobNorm_traceZeroProjVec_sq 32 (by norm_num) X]
      have hnn : 0 ≤ X.trace ^ 2 / (32 : ℕ) := by positivity
      linarith
    have hxf := matrixFrobNorm_nonneg X
    constructor
    · refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [hnorm_eq, mul_pow, mul_pow]
      nlinarith [sq_nonneg (matrixFrobNorm X)]
    · have hup : ‖Matrix.traceZeroProjVec 32 X‖ ≤ matrixFrobNorm X :=
        (sq_le_sq₀ (norm_nonneg _) hxf).mp hup_sq
      rw [hnorm_eq]
      linarith
  have hnot : ∀ δ : ℝ, δ < 1 → ¬ HasUnsquaredRankRIP 𝒜 (32 * 1) δ := fun δ hδ hrip ↦ by
    have h1_rank : (1 : Matrix (Fin 32) (Fin 32) ℝ).rank ≤ 32 * 1 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    have htr0 : Matrix.traceZeroProj 32 1 = 0 := by
      rw [Matrix.traceZeroProj_apply, Matrix.trace_one, Fintype.card_fin]
      norm_num
    have hvec0 : Matrix.traceZeroProjVec 32 1 = 0 := by
      rw [← norm_eq_zero, Matrix.norm_traceZeroProjVec, htr0,
        ← Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_zero]
    have hA1 : ‖𝒜 1‖ = 0 := by
      simp [𝒜, hvec0]
    have hf1_sq : matrixFrobNorm (1 : Matrix (Fin 32) (Fin 32) ℝ) ^ 2 = 32 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_one,
        Fintype.card_fin] using
        Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul
          (1 : Matrix (Fin 32) (Fin 32) ℝ)
    have hf1_pos : 0 < matrixFrobNorm (1 : Matrix (Fin 32) (Fin 32) ℝ) := by
      by_contra hle
      have h0 : matrixFrobNorm (1 : Matrix (Fin 32) (Fin 32) ℝ) = 0 :=
        le_antisymm (not_lt.mp hle) (matrixFrobNorm_nonneg _)
      rw [h0] at hf1_sq
      norm_num at hf1_sq
    have hlow := hrip.lower_bound h1_rank
    rw [hA1] at hlow
    have hpos : 0 < (1 - δ) * matrixFrobNorm (1 : Matrix (Fin 32) (Fin 32) ℝ) :=
      mul_pos (sub_pos.mpr hδ) hf1_pos
    linarith
  exact ⟨𝒜, h5, hnot (42 / 100) (by norm_num), fun δ hδ ↦ hnot δ (by linarith)⟩

private lemma card_powersetCard_filter_mem_erase {α : Type*} [DecidableEq α]
    (U : Finset α) {a : α} (ha : a ∈ U) {k : ℕ} (hk : 1 ≤ k)
    (P : Finset α → Prop) [DecidablePred P]
    (hP : ∀ S : Finset α, a ∈ S → (P S ↔ P (S.erase a))) :
    ((U.powersetCard k).filter fun S ↦ a ∈ S ∧ P S).card =
      (((U.erase a).powersetCard (k - 1)).filter P).card := by
  refine Finset.card_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    rcases hS with ⟨⟨hSU, hcard⟩, haS, hPS⟩
    refine ⟨⟨Finset.erase_subset_erase a hSU, ?_⟩, (hP S haS).mp hPS⟩
    rw [Finset.card_erase_of_mem haS, hcard]
  · intro S₁ h₁ S₂ h₂ heq
    have ha₁ := (Finset.mem_filter.mp h₁).2.1
    have ha₂ := (Finset.mem_filter.mp h₂).2.1
    rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTU, hcard⟩, hPT⟩
    have haT : a ∉ T := fun haT ↦ (Finset.mem_erase.mp (hTU haT)).1 rfl
    refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    have hsub : insert a T ⊆ U :=
      Finset.insert_subset_iff.mpr ⟨ha, hTU.trans (Finset.erase_subset a U)⟩
    have hcard' : (insert a T).card = k := by
      rw [Finset.card_insert_of_notMem haT, hcard]
      exact Nat.sub_add_cancel hk
    have ha_in : a ∈ insert a T := Finset.mem_insert_self a T
    refine ⟨⟨hsub, hcard'⟩, ha_in, (hP (insert a T) ha_in).mpr ?_⟩
    rwa [Finset.erase_insert haT]

private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    (U : Finset α) {a : α} (ha : a ∈ U) {k : ℕ} (hk : 1 ≤ k) :
    ((U.powersetCard k).filter fun S ↦ a ∈ S).card = (U.card - 1).choose (k - 1) := by
  have h1 : (U.powersetCard k).filter (fun S ↦ a ∈ S) =
      (U.powersetCard k).filter fun S ↦ a ∈ S ∧ True := by ext S; simp
  rw [h1, card_powersetCard_filter_mem_erase U ha hk (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)]
  simp [Finset.card_powersetCard, Finset.card_erase_of_mem ha]

private lemma card_powersetCard_filter_mem_pair {α : Type*} [DecidableEq α]
    (U : Finset α) {a b : α} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) {k : ℕ} (hk : 2 ≤ k) :
    ((U.powersetCard k).filter fun S ↦ a ∈ S ∧ b ∈ S).card =
      (U.card - 2).choose (k - 2) := by
  rw [card_powersetCard_filter_mem_erase U ha (by omega) (fun S ↦ b ∈ S)
    (fun S _ ↦ (Finset.mem_erase.trans (and_iff_right hab.symm)).symm)]
  have hb' : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [card_powersetCard_filter_mem (U.erase a) hb' (by omega), Finset.card_erase_of_mem ha]
  congr 1

private lemma sum_powersetCard_sum_val {α : Type*}
    (U : Finset α) {k : ℕ} (hk : 1 ≤ k) (g : α → ℝ) :
    ∑ S ∈ U.powersetCard k, ∑ i ∈ S, g i =
      ((U.card - 1).choose (k - 1) : ℝ) * ∑ i ∈ U, g i := by
  classical
  have hsub : ∀ S ∈ U.powersetCard k, ∑ i ∈ S, g i = ∑ i ∈ U, if i ∈ S then g i else 0 := by
    intro S hS
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_powersetCard_filter_mem U hi hk]

private lemma sum_powersetCard_sum_sq {α E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Finset α) {k : ℕ} (hk : 2 ≤ k) (f : α → E) :
    ∑ S ∈ U.powersetCard k, ‖∑ i ∈ S, f i‖ ^ 2 =
      ((U.card - 2).choose (k - 2) : ℝ) * ‖∑ i ∈ U, f i‖ ^ 2 +
        (((U.card - 1).choose (k - 1) : ℝ) - ((U.card - 2).choose (k - 2) : ℝ)) *
          ∑ i ∈ U, ‖f i‖ ^ 2 := by
  classical
  let c₁ : ℝ := ((U.card - 1).choose (k - 1) : ℝ)
  let c₂ : ℝ := ((U.card - 2).choose (k - 2) : ℝ)
  have hexpand : ∀ S ∈ U.powersetCard k,
      ‖∑ i ∈ S, f i‖ ^ 2 =
        ∑ i ∈ U, ∑ j ∈ U, if i ∈ S ∧ j ∈ S then ⟪f i, f j⟫_ℝ else 0 := by
    intro S hS
    have hSU : S ⊆ U := (Finset.mem_powersetCard.mp hS).1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    symm
    calc ∑ i ∈ U, ∑ j ∈ U, (if i ∈ S ∧ j ∈ S then ⟪f i, f j⟫_ℝ else 0)
        = ∑ i ∈ U, (if i ∈ S then ∑ j ∈ U, (if j ∈ S then ⟪f i, f j⟫_ℝ else 0) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]
      _ = ∑ i ∈ U, (if i ∈ S then ∑ j ∈ S, ⟪f i, f j⟫_ℝ else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            congr 1; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hSU]
      _ = ∑ i ∈ S, ∑ j ∈ S, ⟪f i, f j⟫_ℝ := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSU]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := U.powersetCard k) (t := U)]
  have hcount : ∑ i ∈ U, ∑ j ∈ U, ∑ S ∈ U.powersetCard k,
        (if i ∈ S ∧ j ∈ S then ⟪f i, f j⟫_ℝ else 0) =
      ∑ i ∈ U, ∑ j ∈ U,
        (c₂ * ⟪f i, f j⟫_ℝ + if i = j then (c₁ - c₂) * ‖f i‖ ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hf : (U.powersetCard k).filter (fun S ↦ i ∈ S ∧ i ∈ S) =
          (U.powersetCard k).filter (fun S ↦ i ∈ S) := by ext S; simp
      rw [hf, card_powersetCard_filter_mem U hi (by omega), real_inner_self_eq_norm_sq]
      simp only [↓reduceIte]; dsimp [c₁, c₂]; ring
    · rw [card_powersetCard_filter_mem_pair U hi hj hij hk]
      simp only [hij, ↓reduceIte, add_zero]; dsimp [c₂]
  rw [hcount]
  simp_rw [Finset.sum_add_distrib]
  have hmain : (∑ i ∈ U, ∑ j ∈ U, c₂ * ⟪f i, f j⟫_ℝ) = c₂ * ‖∑ i ∈ U, f i‖ ^ 2 := by
    simp_rw [← Finset.mul_sum]
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  have hdiag : (∑ i ∈ U, ∑ j ∈ U, if i = j then (c₁ - c₂) * ‖f i‖ ^ 2 else 0) =
      (c₁ - c₂) * ∑ i ∈ U, ‖f i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd hi h
  dsimp [c₁, c₂] at hmain hdiag
  rw [hmain, hdiag]

private lemma matrixFrobNorm_sq_eq_trace_mul_rect {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixFrobNorm A ^ 2 = (Aᵀ * A).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul A

private lemma matrixFrobNorm_sum_sq_of_orth {n m : ℕ} {ι : Type*}
    (B : ι → Matrix (Fin n) (Fin m) ℝ)
    (horth : ∀ i j, i ≠ j → (B i)ᵀ * B j = 0) (S : Finset ι) :
    matrixFrobNorm (∑ i ∈ S, B i) ^ 2 = ∑ i ∈ S, matrixFrobNorm (B i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ih]
    have ha_t : (B a)ᵀ * (∑ i ∈ t, B i) = 0 := by
      rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a i (fun h ↦ hat (h ▸ hi))
    have ht_a : (∑ i ∈ t, B i)ᵀ * B a = 0 := by
      rw [Matrix.transpose_sum, Matrix.sum_mul]
      exact Finset.sum_eq_zero fun i hi ↦ horth i a (fun h ↦ hat (h.symm ▸ hi))
    rw [matrixFrobNorm_sq_eq_trace_mul_rect, matrixFrobNorm_sq_eq_trace_mul_rect,
      matrixFrobNorm_sq_eq_trace_mul_rect, Matrix.transpose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      ha_t, ht_a, Matrix.trace_zero]
    ring

private lemma rank_sum_le_sum_rank {n m : ℕ} {ι : Type*}
    (B : ι → Matrix (Fin n) (Fin m) ℝ) (S : Finset ι) :
    (∑ i ∈ S, B i).rank ≤ ∑ i ∈ S, (B i).rank := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (Matrix.rank_add_le (B a) (∑ i ∈ t, B i)).trans (Nat.add_le_add_left ih _)

private lemma exists_svdBlocks_thirtyTwo {n m r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin n) (Fin m) ℝ) (hX : X.rank ≤ 32 * r) :
    ∃ B : Fin 32 → Matrix (Fin n) (Fin m) ℝ,
      (∑ k : Fin 32, B k = X) ∧
      (∀ k : Fin 32, (B k).rank ≤ r) ∧
      (∀ k₁ k₂ : Fin 32, k₁ ≠ k₂ → (B k₁)ᵀ * B k₂ = 0) := by
  obtain ⟨U, V, σ, hU, _, _, hX_svd⟩ := Matrix.exists_compactSVD_pos X
  let s : Fin 32 → Fin X.rank → ℝ := fun k t ↦
    if k.1 * r ≤ t.1 ∧ t.1 < (k.1 + 1) * r then σ t else 0
  let B : Fin 32 → Matrix (Fin n) (Fin m) ℝ := fun k ↦ U * Matrix.diagonal (s k) * Vᵀ
  have hdisj : ∀ {k₁ k₂ : Fin 32} {t : ℕ}, k₁ ≠ k₂ →
      (k₁.1 * r ≤ t ∧ t < (k₁.1 + 1) * r) →
      (k₂.1 * r ≤ t ∧ t < (k₂.1 + 1) * r) → False := by
    intro k₁ k₂ t hne h₁ h₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle := Nat.mul_le_mul_right r (Nat.add_one_le_iff.mpr hlt)
      omega
    · have hle := Nat.mul_le_mul_right r (Nat.add_one_le_iff.mpr hgt)
      omega
  refine ⟨B, ?_, ?_, ?_⟩
  · have hsum_s : ∀ t : Fin X.rank, ∑ k : Fin 32, s k t = σ t := fun t ↦ by
      have ht_lt : t.1 < r * 32 := by linarith [t.2]
      let k₀ : Fin 32 := ⟨t.1 / r, Nat.div_lt_of_lt_mul ht_lt⟩
      have hk₀_in : k₀.1 * r ≤ t.1 ∧ t.1 < (k₀.1 + 1) * r := by
        have hdiv := Nat.div_add_mod t.1 r
        have hmod := Nat.mod_lt t.1 hr
        have h1 : k₀.1 * r = r * (t.1 / r) := Nat.mul_comm _ _
        have h2 : (k₀.1 + 1) * r = r * (t.1 / r) + r := by
          dsimp [k₀]
          ring
        omega
      rw [Finset.sum_eq_single k₀]
      · simp [s, hk₀_in]
      · intro k _ hne
        have hnot : ¬ (k.1 * r ≤ t.1 ∧ t.1 < (k.1 + 1) * r) := fun hk_in ↦
          hdisj hne hk_in hk₀_in
        simp [s, hnot]
      · intro h
        exact absurd (Finset.mem_univ k₀) h
    have hdiag_sum : ∑ k : Fin 32, Matrix.diagonal (s k) = Matrix.diagonal σ := by
      ext t₁ t₂
      rw [Matrix.sum_apply]
      by_cases ht : t₁ = t₂
      · subst ht
        simp only [Matrix.diagonal_apply_eq]
        exact hsum_s t₁
      · simp [Matrix.diagonal_apply_ne _ ht]
    simp_rw [B, ← Matrix.sum_mul, ← Matrix.mul_sum, hdiag_sum, ← hX_svd]
  · intro k
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    let S := Finset.univ.filter fun t : Fin X.rank ↦ k.1 * r ≤ t.1 ∧ t.1 < (k.1 + 1) * r
    have hsub : (Finset.univ.filter fun t : Fin X.rank ↦ s k t ≠ 0) ⊆ S := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ t, ?_⟩
      by_contra hnot
      exact ht.2 (by simp [s, hnot])
    have hinj : ∀ a ∈ S, ∀ b ∈ S, a.1 - k.1 * r = b.1 - k.1 * r → a = b := by
      intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      exact Fin.ext (by omega)
    have hmaps : ∀ a ∈ S, a.1 - k.1 * r ∈ Finset.range r := by
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      have hmul : (k.1 + 1) * r = k.1 * r + r := by ring
      exact Finset.mem_range.mpr (by omega)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_le_card_of_injOn (fun t : Fin X.rank ↦ t.1 - k.1 * r) hmaps hinj).trans
        (Finset.card_range r).le)
  · intro k₁ k₂ hne
    have hmul0 : (fun t ↦ s k₁ t * s k₂ t) = 0 := by
      funext t
      simp only [s, Pi.zero_apply]
      split_ifs with h₁ h₂
      · exact False.elim (hdisj hne h₁ h₂)
      · ring
      · ring
      · ring
    calc (B k₁)ᵀ * B k₂
        = V * Matrix.diagonal (s k₁) * (Uᵀ * U) * Matrix.diagonal (s k₂) * Vᵀ := by
          simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (s k₁) * Matrix.diagonal (s k₂)) * Vᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [Matrix.diagonal_mul_diagonal, hmul0]
          simp

/-- **Sharp Remark 1 RIP rank-upscaling repair** (`multiweight_main.tex`, L313–315): for any
`r > 0`, if `\mathcal{A}` satisfies `HasUnsquaredRankRIP` at rank `5 r` with `\delta_{5r} \le 0.02`,
then 32-block subset averaging on `Finset.powersetCard 5` yields
`HasUnsquaredRankRIP 𝒜 (32 * r) (42 / 100)`. -/
theorem hasUnsquaredRankRIP_thirtyTwo_of_five {n m r : ℕ} (hr : 0 < r)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {𝒜 : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] E} {δ₅ : ℝ}
    (hRIP : HasUnsquaredRankRIP 𝒜 (5 * r) δ₅) (hδ₅ : δ₅ ≤ 2 / 100) :
    HasUnsquaredRankRIP 𝒜 (32 * r) (42 / 100) := by
  rw [hasUnsquaredRankRIP_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, fun X hX ↦ ?_⟩
  obtain ⟨B, hB_sum, hB_rank, hB_orth⟩ := exists_svdBlocks_thirtyTwo hr X hX
  let U : Finset (Fin 32) := Finset.univ
  have hc1 : (U.card - 1).choose (5 - 1) = 31465 := by rw [Finset.card_univ]; decide
  have hc2 : (U.card - 2).choose (5 - 2) = 4060 := by rw [Finset.card_univ]; decide
  have hid := sum_powersetCard_sum_sq U (by norm_num : 2 ≤ 5) (fun i ↦ 𝒜 (B i))
  rw [hc1, hc2] at hid
  push_cast at hid
  simp only [U] at hid
  have hAX : (∑ i : Fin 32, 𝒜 (B i)) = 𝒜 X := by rw [← map_sum, hB_sum]
  have hAS : ∀ S : Finset (Fin 32), (∑ i ∈ S, 𝒜 (B i)) = 𝒜 (∑ i ∈ S, B i) :=
    fun S ↦ (map_sum 𝒜 B S).symm
  rw [hAX] at hid
  simp_rw [hAS] at hid
  have hnorm_sum := sum_powersetCard_sum_val U (by norm_num : 1 ≤ 5)
    (fun i ↦ matrixFrobNorm (B i) ^ 2)
  rw [hc1] at hnorm_sum
  push_cast at hnorm_sum
  simp only [U] at hnorm_sum
  have hX_frob : ∑ i : Fin 32, matrixFrobNorm (B i) ^ 2 = matrixFrobNorm X ^ 2 := by
    rw [← matrixFrobNorm_sum_sq_of_orth B hB_orth Finset.univ, hB_sum]
  have hS_frob : ∀ S : Finset (Fin 32),
      ∑ i ∈ S, matrixFrobNorm (B i) ^ 2 = matrixFrobNorm (∑ i ∈ S, B i) ^ 2 :=
    fun S ↦ (matrixFrobNorm_sum_sq_of_orth B hB_orth S).symm
  rw [hX_frob] at hnorm_sum
  simp_rw [hS_frob] at hnorm_sum
  have hlow_sq : ∀ Z : Matrix (Fin n) (Fin m) ℝ, Z.rank ≤ 5 * r →
      (49 / 50 : ℝ) ^ 2 * matrixFrobNorm Z ^ 2 ≤ ‖𝒜 Z‖ ^ 2 := fun Z hZ ↦ by
    have h1 : (49 / 50 : ℝ) * matrixFrobNorm Z ≤ ‖𝒜 Z‖ := by
      nlinarith [hRIP.lower_bound hZ, matrixFrobNorm_nonneg Z]
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (matrixFrobNorm_nonneg Z)) h1 2
    linarith [mul_pow (49 / 50 : ℝ) (matrixFrobNorm Z) 2]
  have hup_sq : ∀ Z : Matrix (Fin n) (Fin m) ℝ, Z.rank ≤ 5 * r →
      ‖𝒜 Z‖ ^ 2 ≤ (51 / 50 : ℝ) ^ 2 * matrixFrobNorm Z ^ 2 := fun Z hZ ↦ by
    have h1 : ‖𝒜 Z‖ ≤ (51 / 50 : ℝ) * matrixFrobNorm Z := by
      nlinarith [hRIP.upper_bound hZ, matrixFrobNorm_nonneg Z]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [mul_pow (51 / 50 : ℝ) (matrixFrobNorm Z) 2]
  have hS_rank : ∀ S ∈ (Finset.univ : Finset (Fin 32)).powersetCard 5,
      (∑ i ∈ S, B i).rank ≤ 5 * r := fun S hS ↦ by
    refine (rank_sum_le_sum_rank B S).trans ?_
    calc ∑ i ∈ S, (B i).rank ≤ ∑ _ ∈ S, r := Finset.sum_le_sum fun i _ ↦ hB_rank i
      _ = 5 * r := by rw [Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, smul_eq_mul]
  have hi_rank : ∀ i : Fin 32, (B i).rank ≤ 5 * r :=
    fun i ↦ (hB_rank i).trans (Nat.le_mul_of_pos_left r (by norm_num))
  have hS_low : (49 / 50 : ℝ) ^ 2 * (31465 * matrixFrobNorm X ^ 2) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin 32)).powersetCard 5, ‖𝒜 (∑ i ∈ S, B i)‖ ^ 2 := by
    rw [← hnorm_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS ↦ hlow_sq _ (hS_rank S hS)
  have hS_up : (∑ S ∈ (Finset.univ : Finset (Fin 32)).powersetCard 5, ‖𝒜 (∑ i ∈ S, B i)‖ ^ 2) ≤
      (51 / 50 : ℝ) ^ 2 * (31465 * matrixFrobNorm X ^ 2) := by
    rw [← hnorm_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS ↦ hup_sq _ (hS_rank S hS)
  have hi_low : (49 / 50 : ℝ) ^ 2 * matrixFrobNorm X ^ 2 ≤ ∑ i : Fin 32, ‖𝒜 (B i)‖ ^ 2 := by
    rw [← hX_frob, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hlow_sq _ (hi_rank i)
  have hi_up : (∑ i : Fin 32, ‖𝒜 (B i)‖ ^ 2) ≤ (51 / 50 : ℝ) ^ 2 * matrixFrobNorm X ^ 2 := by
    rw [← hX_frob, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hup_sq _ (hi_rank i)
  have hxf := matrixFrobNorm_nonneg X
  have hxf_sq : 0 ≤ matrixFrobNorm X ^ 2 := sq_nonneg _
  constructor
  · refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    norm_num at hid hS_low hi_up ⊢; nlinarith
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    norm_num at hid hS_up hi_low ⊢; nlinarith

end Remark1RankUpscaling

/-! ### 3. Boundary RIP Denominator Vanishing -/

section BoundaryDenominator

/-- **Boundary denominator vanishing** (Eqs. (13), (19), (53)–(54), `multiweight_main.tex`,
L338–358, L870–877): for any `0 < \rho < 1`, evaluating at the equality threshold
`\delta = \mathrm{multiWeightRIPBound}(\rho) = (1 - \rho) / (1 + \rho)` makes the algebraic
denominator `1 - ((1 + \delta) / (1 - \delta)) \rho` vanish, so `recoveryC0` and `recoveryC1`
degenerate to `0` by Lean's totalized division-by-zero. -/
theorem recovery_denominator_eq_zero_at_ripBound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let δ := multiWeightRIPBound ρ
    δ ∈ Set.Ioc 0 1 ∧ δ ≤ multiWeightRIPBound ρ ∧
      1 - ((1 + δ) / (1 - δ)) * ρ = 0 ∧
      (∀ r : ℕ, recoveryC0 r δ ρ = 0) ∧ recoveryC1 δ ρ = 0 := by
  intro δ
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := by linarith
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [multiWeightRIPBound_def]
    exact div_pos h1m h1p
  have hδ_lt_one : δ < 1 := by
    dsimp [δ]
    rw [multiWeightRIPBound_def, div_lt_one h1p]
    linarith
  have hden : 1 - ((1 + δ) / (1 - δ)) * ρ = 0 := by
    dsimp [δ]
    rw [multiWeightRIPBound_def]
    have h1δ : 1 - (1 - ρ) / (1 + ρ) ≠ 0 := by
      have : 1 - (1 - ρ) / (1 + ρ) = (2 * ρ) / (1 + ρ) := by
        field_simp [h1p.ne']
        ring
      rw [this]
      exact div_ne_zero (mul_ne_zero two_ne_zero hρ0.ne') h1p.ne'
    field_simp [h1p.ne', h1δ, hρ0.ne']
    ring
  refine ⟨⟨hδ_pos, hδ_lt_one.le⟩, le_rfl, hden, fun r ↦ ?_, ?_⟩
  · rw [recoveryC0_def, hden, div_zero]
  · rw [recoveryC1_def, hden, div_zero]

end BoundaryDenominator

/-! ### 4. Counterexample to Unadjusted Theorem 2 when `r' > r` -/

section Theorem2Counterexample

private def t2X : Matrix (Fin 202) (Fin 202) ℝ := Matrix.single 0 0 1

private def t2UPrior : Matrix (Fin 202) (Fin 201) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private def t2Lam : Fin 201 → ℝ := fun j ↦ if j.1 = 0 then 1 else 0

private def t2H0 : Matrix (Fin 202) (Fin 202) ℝ :=
  Matrix.diagonal fun i ↦ if 1 ≤ i.1 ∧ i.1 ≤ 200 then 1 else 0

private def t2E0 : Matrix (Fin 202) (Fin 202) ℝ := (1 / Real.sqrt 200) • t2H0

private def t2XHat : Matrix (Fin 202) (Fin 202) ℝ := t2X + t2H0

private def t2MeasOp :
    Matrix (Fin 202) (Fin 202) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 202 × Fin 202) where
  toFun Z :=
    Matrix.matrixFrobLinIso 202 Z -
      ((t2E0ᵀ * Z).trace) • Matrix.matrixFrobLinIso 202 t2E0
  map_add' A B := by
    rw [map_add, Matrix.mul_add, Matrix.trace_add, add_smul]
    abel
  map_smul' c A := by
    rw [show Matrix.matrixFrobLinIso 202 (c • A) = c • Matrix.matrixFrobLinIso 202 A from
      open scoped Matrix.Norms.Frobenius in map_smul (Matrix.matrixFrobLinIso 202) c A,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul, smul_sub, RingHom.id_apply]

private lemma t2MeasOp_apply (Z : Matrix (Fin 202) (Fin 202) ℝ) :
    t2MeasOp Z =
      Matrix.matrixFrobLinIso 202 Z -
        ((t2E0ᵀ * Z).trace) • Matrix.matrixFrobLinIso 202 t2E0 := rfl

private lemma t2X_eq_vecMulVec :
    t2X =
      Matrix.vecMulVec (fun i : Fin 202 ↦ if i = 0 then 1 else 0)
        (fun j : Fin 202 ↦ if j = 0 then 1 else 0) := by
  ext i j
  simp only [t2X, Matrix.single_apply, Matrix.vecMulVec_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [hj, hj.symm]
  · simp [hi, hi.symm]

private lemma t2X_transpose : t2Xᵀ = t2X := by
  ext i j
  simp only [Matrix.transpose_apply, t2X, Matrix.single_apply, and_comm]

private lemma t2X_toEuclideanLin_apply (c : EuclideanSpace ℝ (Fin 202)) (i : Fin 202) :
    (t2X.toEuclideanLin c) i = if i = 0 then c.ofLp 0 else 0 := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin 202)]
  · rcases eq_or_ne i 0 with rfl | hi
    · simp [t2X]
    · simp [t2X, hi, hi.symm]
  · intro j _ hj
    simp [t2X, hj.symm]
  · intro h
    exact absurd (Finset.mem_univ (0 : Fin 202)) h

private lemma t2X_rank : t2X.rank = 1 := by
  have hle : t2X.rank ≤ 1 := by
    rw [t2X_eq_vecMulVec]
    exact Matrix.rank_vecMulVec_le _ _
  have hpos : 0 < t2X.rank := by
    by_contra h0
    have hr0 : t2X.rank = 0 := Nat.eq_zero_of_not_pos h0
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero] at hr0
    have hmv : t2X.toEuclideanLin = 0 := LinearMap.range_eq_bot.mp hr0
    have h00 := congrFun (congrArg WithLp.ofLp
      (LinearMap.congr_fun hmv (WithLp.toLp 2 (fun _ ↦ 1)))) 0
    change (t2X.toEuclideanLin (WithLp.toLp 2 (fun _ ↦ 1))) 0 = 0 at h00
    rw [t2X_toEuclideanLin_apply] at h00
    simp at h00
  omega

private lemma t2X_nuclearNorm : nuclearNorm t2X = 1 := by
  rw [t2X_eq_vecMulVec, Matrix.nuclearNorm_vecMulVec]
  have hu : ‖WithLp.toLp 2 (fun i : Fin 202 ↦ if i = 0 then (1 : ℝ) else 0)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single (0 : Fin 202)]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 202)) h
  rw [hu, mul_one]

private lemma t2UPrior_isOrthonormalCols : t2UPrior.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  let i₀ : Fin 202 := ⟨j₁.1, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · by_cases hij : j₁ = j₂
    · subst hij; simp [i₀, t2UPrior]
    · have hne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hij
      simp [i₀, t2UPrior, hij, hne]
  · intro i _ hi
    have hne : i.1 ≠ j₁.1 := fun h ↦ hi (Fin.ext h)
    simp [t2UPrior, hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma finrank_colSubspace_t2UPrior :
    Module.finrank ℝ (colSubspace t2UPrior) = 201 := by
  rw [finrank_colSubspace, ← Matrix.mul_one t2UPrior,
    Matrix.rank_mul_left_of_transpose_mul_self
      (Matrix.isOrthonormalCols_iff.mp t2UPrior_isOrthonormalCols),
    Matrix.rank_one, Fintype.card_fin]

private lemma colSubspace_t2X_le : colSubspace t2X ≤ colSubspace t2UPrior := by
  intro y hy
  rw [colSubspace_def, LinearMap.mem_range] at hy ⊢
  rcases hy with ⟨c, rfl⟩
  refine ⟨WithLp.toLp 2 (fun j : Fin 201 ↦ if j = 0 then c.ofLp 0 else 0), ?_⟩
  ext i
  rw [t2X_toEuclideanLin_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_toLp]
  rw [Finset.sum_eq_single (0 : Fin 201)]
  · rcases eq_or_ne i 0 with rfl | hi
    · simp [t2UPrior]
    · simp [t2UPrior, hi]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ (0 : Fin 201)) h

private lemma isPrincipalAlignedBasis_t2X :
    IsPrincipalAlignedBasis 1 (colSubspace t2X) (colSubspace t2UPrior) t2UPrior := by
  rw [isPrincipalAlignedBasis_def]
  let U_true : Matrix (Fin 202) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hUt_orth : U_true.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 202)]
    · simp [U_true]
    · intro l _ hl; simp [U_true, hl]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 202)) h
  have hUt_apply : ∀ (c : EuclideanSpace ℝ (Fin 1)) (i : Fin 202),
      (U_true.toEuclideanLin c) i = if i = 0 then c.ofLp 0 else 0 := fun c i ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, U_true]
  have hUt_col : colSubspace U_true = colSubspace t2X := by
    ext y
    rw [colSubspace_def, colSubspace_def, LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨WithLp.toLp 2 (fun j : Fin 202 ↦ if j = 0 then c.ofLp 0 else 0), ?_⟩
      ext i
      rw [hUt_apply, t2X_toEuclideanLin_apply]
      simp
    · rintro ⟨c, rfl⟩
      refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ c.ofLp 0), ?_⟩
      ext i
      rw [hUt_apply, t2X_toEuclideanLin_apply]
  have hang : (colSubspace t2X).principalAngles (colSubspace t2UPrior) = 0 :=
    (Submodule.principalAngles_eq_zero_iff _ _).mpr colSubspace_t2X_le
  refine ⟨by norm_num, t2UPrior_isOrthonormalCols, rfl, U_true, hUt_orth, hUt_col, fun i j ↦ ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 202)]
  · fin_cases i
    rw [hang, Finsupp.coe_zero, Pi.zero_apply, Real.cos_zero]
    simp only [Matrix.transpose_apply, U_true, Matrix.of_apply, ↓reduceIte, one_mul, t2UPrior,
      Fin.val_zero]
  · intro l _ hl; simp [U_true, hl]
  · intro h; exact absurd (Finset.mem_univ (0 : Fin 202)) h

private lemma t2H0_transpose : t2H0ᵀ = t2H0 := Matrix.diagonal_transpose _

private lemma t2H0_l2_opNorm_le_one : ‖t2H0‖ ≤ 1 := by
  rw [t2H0, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split_ifs <;> norm_num

private lemma trace_t2H0_mul_self : (t2H0 * t2H0).trace = 200 := by
  simp only [t2H0, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hsum : (∑ i : Fin 202,
      (if 1 ≤ i.1 ∧ i.1 ≤ 200 then (1 : ℝ) else 0) *
        (if 1 ≤ i.1 ∧ i.1 ≤ 200 then 1 else 0)) =
      ∑ i : Fin 202, if 1 ≤ i.1 ∧ i.1 ≤ 200 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hsum, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if 1 ≤ i ∧ i ≤ 200 then (1 : ℝ) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Finset.range 202).filter (fun i ↦ 1 ≤ i ∧ i ≤ 200) = Finset.Ico 1 201 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt, Nat.card_Ico]
  norm_num

private lemma matrixFrobNorm_t2H0_sq : matrixFrobNorm t2H0 ^ 2 = 200 := by
  rw [matrixFrobNorm_sq_eq_trace_mul_rect, t2H0_transpose, trace_t2H0_mul_self]

private lemma matrixFrobNorm_t2H0 : matrixFrobNorm t2H0 = Real.sqrt 200 := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [matrixFrobNorm_t2H0_sq, Real.sq_sqrt (by norm_num)]

private lemma trace_t2E0_transpose_mul_self : (t2E0ᵀ * t2E0).trace = 1 := by
  simp only [t2E0, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, t2H0_transpose, trace_t2H0_mul_self]
  have hs : Real.sqrt 200 ≠ 0 := by positivity
  field_simp [hs]
  rw [Real.sq_sqrt (by norm_num)]

private lemma inner_matrixFrobLinIso (A B : Matrix (Fin 202) (Fin 202) ℝ) :
    ⟪Matrix.matrixFrobLinIso 202 A, Matrix.matrixFrobLinIso 202 B⟫_ℝ = (Aᵀ * B).trace := by
  have hsq : ∀ M : Matrix (Fin 202) (Fin 202) ℝ,
      ‖Matrix.matrixFrobLinIso 202 M‖ ^ 2 = (Mᵀ * M).trace := fun M ↦ by
    open scoped Matrix.Norms.Frobenius in
    rw [(Matrix.matrixFrobLinIso 202).norm_map, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
      matrixFrobNorm_sq_eq_trace_mul_rect]
  have hsum := hsq (A + B)
  rw [map_add, norm_add_sq_real, hsq A, hsq B] at hsum
  have htr : ((A + B)ᵀ * (A + B)).trace =
      (Aᵀ * A).trace + (Aᵀ * B).trace + (Bᵀ * A).trace + (Bᵀ * B).trace := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add]
    ring
  have hsym : (Bᵀ * A).trace = (Aᵀ * B).trace := by
    rw [← Matrix.trace_transpose (Bᵀ * A), Matrix.transpose_mul, Matrix.transpose_transpose]
  linarith

private lemma norm_sq_t2MeasOp (Z : Matrix (Fin 202) (Fin 202) ℝ) :
    ‖t2MeasOp Z‖ ^ 2 = matrixFrobNorm Z ^ 2 - (t2E0ᵀ * Z).trace ^ 2 := by
  let z := Matrix.matrixFrobLinIso 202 Z
  let e₀ := Matrix.matrixFrobLinIso 202 t2E0
  let c : ℝ := (t2E0ᵀ * Z).trace
  have hz : ‖z‖ ^ 2 = matrixFrobNorm Z ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [(Matrix.matrixFrobLinIso 202).norm_map, ← Matrix.matrixFrobNorm_eq_frobenius_norm]
  have he : ‖e₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_matrixFrobLinIso, trace_t2E0_transpose_mul_self]
  have hze : ⟪z, e₀⟫_ℝ = c := by rw [real_inner_comm, inner_matrixFrobLinIso]
  rw [t2MeasOp_apply]
  change ‖z - c • e₀‖ ^ 2 = matrixFrobNorm Z ^ 2 - c ^ 2
  rw [norm_sub_sq_real, hz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he,
    real_inner_smul_right, hze]
  ring

private lemma hasUnsquaredRankRIP_t2MeasOp : HasUnsquaredRankRIP t2MeasOp (32 * 1) (1 / 10) := by
  rw [hasUnsquaredRankRIP_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, fun Z hZ ↦ ?_⟩
  have hnsq := norm_sq_t2MeasOp Z
  have hzf := matrixFrobNorm_nonneg Z
  constructor
  · have htr_eq : (t2E0ᵀ * Z).trace = (1 / Real.sqrt 200) * (t2H0ᵀ * Z).trace := by
      simp [t2E0, Matrix.transpose_smul, Matrix.trace_smul]
    have htr_abs : |(t2H0ᵀ * Z).trace| ≤ Real.sqrt 32 * matrixFrobNorm Z := by
      have h1 := Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm t2H0 Z
      have h2 : ‖t2H0‖ * nuclearNorm Z ≤ 1 * nuclearNorm Z :=
        mul_le_mul_of_nonneg_right t2H0_l2_opNorm_le_one (Matrix.nuclearNorm_nonneg Z)
      have h3 := Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius Z
      rw [← Matrix.matrixFrobNorm_eq_frobenius_norm] at h3
      have h4 : Real.sqrt (Z.rank : ℝ) ≤ Real.sqrt 32 :=
        Real.sqrt_le_sqrt (by exact_mod_cast hZ)
      exact h1.trans ((h2.trans (one_mul _).le).trans
        (h3.trans (mul_le_mul_of_nonneg_right h4 hzf)))
    have htr_e0 : |(t2E0ᵀ * Z).trace| ≤ (Real.sqrt 32 / Real.sqrt 200) * matrixFrobNorm Z := by
      rw [htr_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 200)]
      calc (1 / Real.sqrt 200) * |(t2H0ᵀ * Z).trace|
          ≤ (1 / Real.sqrt 200) * (Real.sqrt 32 * matrixFrobNorm Z) :=
            mul_le_mul_of_nonneg_left htr_abs (by positivity)
        _ = (Real.sqrt 32 / Real.sqrt 200) * matrixFrobNorm Z := by ring
    have htr_sq : (t2E0ᵀ * Z).trace ^ 2 ≤ (32 / 200 : ℝ) * matrixFrobNorm Z ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) htr_e0 2
      rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
      exact hsq
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    have hxf2 : 0 ≤ matrixFrobNorm Z ^ 2 := sq_nonneg _
    nlinarith
  · have hle_sq : ‖t2MeasOp Z‖ ^ 2 ≤ matrixFrobNorm Z ^ 2 := by
      rw [hnsq]; linarith [sq_nonneg (t2E0ᵀ * Z).trace]
    have hle : ‖t2MeasOp Z‖ ≤ matrixFrobNorm Z := (sq_le_sq₀ (norm_nonneg _) hzf).mp hle_sq
    linarith

private lemma multiWeightMatrix_t2UPrior_t2Lam :
    multiWeightMatrix t2UPrior t2Lam =
      Matrix.diagonal (fun i : Fin 202 ↦ if i.1 = 0 ∨ i.1 = 201 then 1 else 0) := by
  rw [multiWeightMatrix_eq_of_isOrthonormalCols t2UPrior_isOrthonormalCols t2Lam]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  have h1 : (t2UPrior * Matrix.diagonal t2Lam * t2UPriorᵀ) i j =
      if i.1 = 0 ∧ j.1 = 0 then 1 else 0 := by
    rw [Matrix.mul_apply]
    have hsum : (∑ k : Fin 201, (t2UPrior * Matrix.diagonal t2Lam) i k * t2UPriorᵀ k j) =
        ∑ k : Fin 201, t2UPrior i k * t2Lam k * t2UPrior j k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [hsum, Finset.sum_eq_single (0 : Fin 201)]
    · by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [t2UPrior, t2Lam, hi, hj]
    · intro k _ hk; simp [t2Lam, hk]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 201)) h
  have h2 : (t2UPrior * t2UPriorᵀ) i j = if i = j ∧ i.1 < 201 then 1 else 0 := by
    rw [Matrix.mul_apply]
    by_cases hi : i.1 < 201
    · let k₀ : Fin 201 := ⟨i.1, hi⟩
      rw [Finset.sum_eq_single k₀]
      · by_cases hij : i = j
        · subst hij; simp [k₀, t2UPrior, hi]
        · have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
          simp [k₀, t2UPrior, hij, hne]
      · intro k _ hk
        have hne : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
        simp [t2UPrior, hne]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · have hzero : ∑ k : Fin 201, t2UPrior i k * t2UPriorᵀ k j = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [t2UPrior, show i.1 ≠ k.1 by omega]
      rw [hzero]
      simp [hi]
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · by_cases hi201 : i.1 = 201
      · simp [hi201]
      · simp [hi0, hi201, show i.1 < 201 by omega]
  · simp only [hij, false_and, ↓reduceIte, sub_zero, add_zero]
    split_ifs with h
    · exact absurd (Fin.ext (h.1.trans h.2.symm)) hij
    · rfl

private lemma isMultiWeightMinSolution_t2XHat :
    IsMultiWeightMinSolution t2MeasOp (t2MeasOp t2X) 0 t2UPrior t2UPrior t2Lam t2Lam t2XHat := by
  have hmeas0 : t2MeasOp t2H0 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_t2MeasOp, matrixFrobNorm_t2H0_sq]
    have htr : (t2E0ᵀ * t2H0).trace = Real.sqrt 200 := by
      simp only [t2E0, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        t2H0_transpose, trace_t2H0_mul_self]
      have hs : Real.sqrt 200 ≠ 0 := by positivity
      field_simp [hs]
      rw [Real.sq_sqrt (by norm_num)]
    rw [htr, Real.sq_sqrt (by norm_num), sub_self]
  have hfeas : IsFeasibleMeasurement t2MeasOp (t2MeasOp t2X) 0 t2XHat := by
    rw [isFeasibleMeasurement_iff, t2XHat, map_add, hmeas0, add_zero, sub_self, norm_zero]
  rw [isMultiWeightMinSolution_def]
  refine ⟨hfeas, fun Z hZ ↦ ?_⟩
  rw [isFeasibleMeasurement_iff] at hZ
  have hker : t2MeasOp (Z - t2X) = 0 := by
    rw [map_sub, ← neg_sub (t2MeasOp t2X) (t2MeasOp Z), neg_eq_zero]
    exact norm_eq_zero.mp (le_antisymm hZ (norm_nonneg _))
  have hdiff : Z - t2X = ((t2E0ᵀ * (Z - t2X)).trace) • t2E0 := by
    open scoped Matrix.Norms.Frobenius in
    have hlin : Matrix.matrixFrobLinIso 202 (Z - t2X) =
        Matrix.matrixFrobLinIso 202 (((t2E0ᵀ * (Z - t2X)).trace) • t2E0) := by
      rw [map_smul]
      exact sub_eq_zero.mp (by simpa only [t2MeasOp_apply] using hker)
    open scoped Matrix.Norms.Frobenius in
    exact (Matrix.matrixFrobLinIso 202).injective hlin
  have hZ00 : Z 0 0 = 1 := by
    have h00 := congrFun (congrFun hdiff 0) 0
    have hE00 : t2E0 0 0 = 0 := by simp [t2E0, t2H0]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hE00, mul_zero] at h00
    have hX00 : t2X 0 0 = 1 := by simp [t2X]
    linarith
  have hQ_XHat : multiWeightMatrix t2UPrior t2Lam * t2XHat * multiWeightMatrix t2UPrior t2Lam =
      t2X := by
    rw [multiWeightMatrix_t2UPrior_t2Lam, t2XHat, Matrix.mul_add, Matrix.add_mul]
    have hQX : Matrix.diagonal (fun i : Fin 202 ↦ if i.1 = 0 ∨ i.1 = 201 then (1 : ℝ) else 0) *
        t2X * Matrix.diagonal (fun i : Fin 202 ↦ if i.1 = 0 ∨ i.1 = 201 then 1 else 0) = t2X := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, t2X, Matrix.single_apply]
      rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj <;>
        simp [*, Ne.symm]
    have hQH : Matrix.diagonal (fun i : Fin 202 ↦ if i.1 = 0 ∨ i.1 = 201 then (1 : ℝ) else 0) *
        t2H0 * Matrix.diagonal (fun i : Fin 202 ↦ if i.1 = 0 ∨ i.1 = 201 then 1 else 0) = 0 := by
      simp only [t2H0, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · by_cases hi201 : i.1 = 201
          · simp [hi201]
          · simp [hi0, hi201]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hQX, hQH, add_zero]
  have hZ_nuc : 1 ≤ nuclearNorm
      (multiWeightMatrix t2UPrior t2Lam * Z * multiWeightMatrix t2UPrior t2Lam) := by
    let W := multiWeightMatrix t2UPrior t2Lam * Z * multiWeightMatrix t2UPrior t2Lam
    have hW00 : W 0 0 = 1 := by
      simp [W, multiWeightMatrix_t2UPrior_t2Lam, Matrix.diagonal_mul, Matrix.mul_diagonal, hZ00]
    have hle := Matrix.norm_apply_le_l2_opNorm W 0 0
    rw [hW00, norm_one] at hle
    exact hle.trans (Matrix.l2_opNorm_le_nuclearNorm W)
  rw [hQ_XHat, t2X_nuclearNorm]
  exact hZ_nuc

/-- **Counterexample to unadjusted Theorem 2 when `r' > r`** (Section III, `multiweight_main.tex`,
L330–359; Appendix B, L861, L891): in ambient dimension `n = 202` with `r = 1`, `r' = 201`,
exact aligned priors (`\theta_u = \theta_v = 0`), weights `\lambda = \gamma = (1, 0, \dots, 0)`
(`r' - r = 200` zero trailing weights), and `\delta_{32} = 1/10`
`< \mathrm{multiWeightRIPBound}(\rho)` for `\rho = \sqrt{8/15}`, exact noiseless minimization
returns `\widehat{X} = X + H_0` with Frobenius error `\|\widehat{X} - X\|_F = \sqrt{200} > 0`. -/
theorem not_unadjusted_theorem2_when_prior_dim_large :
    ∃ (𝒜 : Matrix (Fin 202) (Fin 202) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 202 × Fin 202))
      (X X_hat : Matrix (Fin 202) (Fin 202) ℝ)
      (U_prior V_prior : Matrix (Fin 202) (Fin 201) ℝ)
      (lam gam : Fin 201 → ℝ),
      X.rank = 1 ∧ X.truncatedSVD 1 = X ∧ truncatedSVDResidual X 1 = 0 ∧
      U_prior.IsOrthonormalCols ∧ V_prior.IsOrthonormalCols ∧
      Module.finrank ℝ (colSubspace U_prior) = 201 ∧
      Module.finrank ℝ (colSubspace V_prior) = 201 ∧
      IsPrincipalAlignedBasis 1 (colSubspace (X.truncatedSVD 1)) (colSubspace U_prior) U_prior ∧
      IsPrincipalAlignedBasis 1 (rowSubspace (X.truncatedSVD 1)) (colSubspace V_prior) V_prior ∧
      (∀ j : Fin 201, 0 ≤ lam j ∧ lam j ≤ 1) ∧ Antitone lam ∧
      (∀ j : Fin 201, 0 ≤ gam j ∧ gam j ≤ 1) ∧ Antitone gam ∧
      (∀ j : Fin 200, lam ⟨1 + j.1, by omega⟩ = 0) ∧
      (∀ j : Fin 200, gam ⟨1 + j.1, by omega⟩ = 0) ∧
      let θ_u : Fin 1 → ℝ := fun i ↦
        (colSubspace (X.truncatedSVD 1)).principalAngles (colSubspace U_prior) i.1
      let θ_v : Fin 1 → ℝ := fun i ↦
        (rowSubspace (X.truncatedSVD 1)).principalAngles (colSubspace V_prior) i.1
      let lam1 : Fin 1 → ℝ := fun i ↦ lam ⟨i.1, by omega⟩
      let gam1 : Fin 1 → ℝ := fun i ↦ gam ⟨i.1, by omega⟩
      let lam2 : Fin 200 → ℝ := fun j ↦ lam ⟨1 + j.1, by omega⟩
      let gam2 : Fin 200 → ℝ := fun j ↦ gam ⟨1 + j.1, by omega⟩
      let α₃ := alpha3 θ_u θ_v lam1 gam1
      let α₄ := alpha4 θ_u θ_v lam1 gam1 lam2 gam2
      let ρ := ripRatio α₃ α₄
      θ_u = 0 ∧ θ_v = 0 ∧ α₃ = 2 ∧ α₄ = 2 ∧ ρ = Real.sqrt (8 / 15) ∧
      (1 : ℝ) / 10 < multiWeightRIPBound ρ ∧
      HasUnsquaredRankRIP 𝒜 (32 * 1) (1 / 10) ∧
      IsMultiWeightMinSolution 𝒜 (𝒜 X) 0 U_prior V_prior lam gam X_hat ∧
      matrixFrobNorm (X_hat - X) = Real.sqrt 200 ∧
      recoveryC0 1 (1 / 10) ρ * nuclearNorm (truncatedSVDResidual X 1) +
        recoveryC1 (1 / 10) ρ * 0 < matrixFrobNorm (X_hat - X) := by
  refine ⟨t2MeasOp, t2X, t2XHat, t2UPrior, t2UPrior, t2Lam, t2Lam, ?_⟩
  have hsvd : t2X.truncatedSVD 1 = t2X := truncatedSVD_eq_self_of_rank_le_aux t2X_rank.le
  have hres : truncatedSVDResidual t2X 1 = 0 := by rw [truncatedSVDResidual_def, hsvd, sub_self]
  have hrow_col : rowSubspace t2X = colSubspace t2X := by
    rw [rowSubspace_def, t2X_transpose, ← colSubspace_def]
  have haligned_col : IsPrincipalAlignedBasis 1 (colSubspace (t2X.truncatedSVD 1))
      (colSubspace t2UPrior) t2UPrior := by rw [hsvd]; exact isPrincipalAlignedBasis_t2X
  have haligned_row : IsPrincipalAlignedBasis 1 (rowSubspace (t2X.truncatedSVD 1))
      (colSubspace t2UPrior) t2UPrior := by rw [hsvd, hrow_col]; exact isPrincipalAlignedBasis_t2X
  have hlam_bd : ∀ j : Fin 201, 0 ≤ t2Lam j ∧ t2Lam j ≤ 1 := fun j ↦ by
    simp only [t2Lam]; split_ifs <;> constructor <;> norm_num
  have hlam_anti : Antitone t2Lam := fun a b hab ↦ by
    have hab' : a.1 ≤ b.1 := hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp [t2Lam, ha, hb]
    omega
  have hlam2 : ∀ j : Fin 200, t2Lam ⟨1 + j.1, by omega⟩ = 0 := fun j ↦ by simp [t2Lam]
  have hθ : (fun i : Fin 1 ↦
      (colSubspace (t2X.truncatedSVD 1)).principalAngles (colSubspace t2UPrior) i.1) = 0 := by
    ext i; rw [hsvd, (Submodule.principalAngles_eq_zero_iff _ _).mpr colSubspace_t2X_le]; rfl
  have hθv : (fun i : Fin 1 ↦
      (rowSubspace (t2X.truncatedSVD 1)).principalAngles (colSubspace t2UPrior) i.1) = 0 := by
    rw [hsvd, hrow_col]; simpa [hsvd] using hθ
  have hlam1 : (fun i : Fin 1 ↦ t2Lam ⟨i.1, by omega⟩) = fun _ ↦ 1 := by
    ext i; fin_cases i; simp [t2Lam]
  have hlam2_eq : (fun j : Fin 200 ↦ t2Lam ⟨1 + j.1, by omega⟩) = fun _ ↦ 0 := by
    ext j; exact hlam2 j
  have hf1 : finMaxNonneg (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (finMaxNonneg_le_iff.mpr ⟨by norm_num, fun _ ↦ le_rfl⟩)
      (le_finMaxNonneg (fun _ : Fin 1 ↦ (1 : ℝ)) 0)
  have hf0 : finMaxNonneg (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 :=
    le_antisymm (finMaxNonneg_le_iff.mpr ⟨le_rfl, fun _ ↦ le_rfl⟩) (finMaxNonneg_nonneg _)
  have hd2_1 : d2 (fun _ : Fin 200 ↦ (0 : ℝ)) = 1 := by
    rw [d2_def]
    refine le_antisymm (finMaxNonneg_le_iff.mpr ⟨by norm_num, fun _ ↦ by norm_num⟩) ?_
    calc (1 : ℝ) = ((0 : ℝ) - 1) ^ 2 := by norm_num
      _ ≤ finMaxNonneg (fun _ : Fin 200 ↦ ((0 : ℝ) - 1) ^ 2) :=
        le_finMaxNonneg (fun _ : Fin 200 ↦ ((0 : ℝ) - 1) ^ 2) 0
  have hα3 : alpha3 0 0 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) = 2 := by
    rw [alpha3_def]; simp only [alpha3Term_one, hf1]; norm_num
  have hα4 : alpha4 0 0 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
      (fun _ : Fin 200 ↦ 0) (fun _ : Fin 200 ↦ 0) = 2 := by
    rw [alpha4_def, dMax_def, d1_def]
    simp only [d1Term_one, hf0, hd2_1, max_eq_right (zero_le_one' ℝ), Real.sqrt_one]; norm_num
  have hρ : ripRatio 2 2 = Real.sqrt (8 / 15) := by rw [ripRatio_def]; norm_num
  have hbound : (1 : ℝ) / 10 < multiWeightRIPBound (Real.sqrt (8 / 15)) := by
    have hlt : Real.sqrt (8 / 15) < 3 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hanti := multiWeightRIPBound_anti (Real.sqrt_nonneg _) hlt.le
    have hval : (1 : ℝ) / 10 < multiWeightRIPBound (3 / 4) := by
      rw [multiWeightRIPBound_def]; norm_num
    linarith
  have hdiff_frob : matrixFrobNorm (t2XHat - t2X) = Real.sqrt 200 := by
    rw [show t2XHat - t2X = t2H0 by simp [t2XHat], matrixFrobNorm_t2H0]
  have hgap : recoveryC0 1 (1 / 10) (Real.sqrt (8 / 15)) *
        nuclearNorm (truncatedSVDResidual t2X 1) +
      recoveryC1 (1 / 10) (Real.sqrt (8 / 15)) * 0 < matrixFrobNorm (t2XHat - t2X) := by
    rw [hres, Matrix.nuclearNorm_zero, mul_zero, mul_zero, add_zero, hdiff_frob]; positivity
  refine ⟨t2X_rank, hsvd, hres, t2UPrior_isOrthonormalCols, t2UPrior_isOrthonormalCols,
    finrank_colSubspace_t2UPrior, finrank_colSubspace_t2UPrior, haligned_col, haligned_row,
    hlam_bd, hlam_anti, hlam_bd, hlam_anti, hlam2, hlam2, ?_⟩
  dsimp only
  rw [hθ, hθv, hlam1, hlam2_eq, hα3, hα4, hρ]
  exact ⟨rfl, rfl, rfl, rfl, rfl, hbound, hasUnsquaredRankRIP_t2MeasOp,
    isMultiWeightMinSolution_t2XHat, hdiff_frob, hgap⟩

end Theorem2Counterexample

end Papers.arxiv_2005_10878

end
