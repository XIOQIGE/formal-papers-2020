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

public import Papers.arxiv_2005_10878.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Intended-Domain Joint Non-Vacuity Witness for Theorem 2 (`Matrix (Fin 4) (Fin 4) ℝ`)

This module constructs an explicit, non-degenerate joint witness in `Matrix (Fin 4) (Fin 4) ℝ`
(`r = 1, r' = 2, \hat{r} = 60, \tilde{r} = 62`) satisfying every standing and local hypothesis of
Theorem 2 from Hamideh Sadat Fazael Ardakani, Sajad Daei, and Farzan Haddadi, *Multi-weight Nuclear
Norm Minimization for Low-rank Matrix Recovery in Presence of Subspace Prior Information*
(`arXiv:2005.10878v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2005_10878.exists_joint_witness_theorem2_fin_four`

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Section III, Theorem 2 (Eqs. (13)–(19), L330–359).
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

section JointNonVacuityWitness

private lemma truncatedSVD_eq_self_of_rank_le_jw {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {r : ℕ} (hA : A.rank ≤ r) :
    A.truncatedSVD r = A := by
  have h0 : ‖A - A.truncatedSVD r‖ = 0 := by
    rw [A.l2_opNorm_sub_truncatedSVD r, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin]
    exact hA
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

private lemma finMaxNonneg_fin_one_jw (f : Fin 1 → ℝ) (hf : 0 ≤ f 0) :
    finMaxNonneg f = f 0 := by
  refine le_antisymm ?_ (le_finMaxNonneg f 0)
  rw [finMaxNonneg_le_iff]
  exact ⟨hf, fun i ↦ by fin_cases i; exact le_rfl⟩

private lemma multiWeightRIPBound_strictAnti_jw {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ₂) :
    multiWeightRIPBound ρ₂ < multiWeightRIPBound ρ₁ := by
  rw [multiWeightRIPBound_def, multiWeightRIPBound_def,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma cos_sq_pi_div_six_jw : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_six, div_pow]
  linarith

private lemma sin_sq_pi_div_six_jw : Real.sin (Real.pi / 6) ^ 2 = 1 / 4 := by
  rw [Real.sin_pi_div_six]
  norm_num

private def nvMeasWeights : Fin 16 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun k ↦
    (if Even k.1 then (19 : ℝ) / 20 else 21 / 20) •
      Matrix.single ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.isLt⟩
        ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩ 1

private def nvMeasOp :
    Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 16) :=
  measurementOp nvMeasWeights

private def nvX : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![4, 0, 0, 0]

private def nvE : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 0 (1 / 10)

private def nvPrior : Matrix (Fin 4) (Fin 2) ℝ :=
  priorCoordMatrix 4 1 2 (fun _ ↦ Real.pi / 6)

private def nvLam : Fin 2 → ℝ := ![1 / 2, 1]

private lemma nvMeasOp_norm_sq (Z : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖nvMeasOp Z‖ ^ 2 =
      ∑ k : Fin 16,
        ((if Even k.1 then (19 : ℝ) / 20 else 21 / 20) *
          Z ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.isLt⟩ ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nvMeasOp, measurementOp_apply, nvMeasWeights, Matrix.transpose_smul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.transpose_single, Matrix.trace]
  congr 1
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  let i₀ : Fin 4 := ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.isLt⟩
  let j₀ : Fin 4 := ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp [i₀, j₀]
    · intro l _ hl
      have hne : j₀ ≠ l := hl.symm
      simp [j₀, hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : i₀ ≠ a := ha.symm
    simp [i₀, hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma matrixFrobNorm_sq_fin4 (Z : Matrix (Fin 4) (Fin 4) ℝ) :
    matrixFrobNorm Z ^ 2 =
      ∑ k : Fin 16,
        (Z ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.isLt⟩ ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩) ^ 2 := by
  rw [matrixFrobNorm_sq]
  let e : Fin 16 ≃ Fin 4 × Fin 4 :=
    { toFun := fun k ↦ (⟨k.1 / 4, Nat.div_lt_of_lt_mul k.isLt⟩,
        ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩)
      invFun := fun p ↦ ⟨4 * p.1.1 + p.2.1, by omega⟩
      left_inv := fun k ↦ Fin.ext (Nat.div_add_mod k.1 4)
      right_inv := fun p ↦ by
        rcases p with ⟨a, b⟩
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases k with ⟨a, b⟩
  have hd : (4 * a.1 + b.1) / 4 = a.1 := by omega
  have hm : (4 * a.1 + b.1) % 4 = b.1 := by omega
  simp [e, hd, hm]

private lemma hasUnsquaredRankRIP_nvMeasOp :
    HasUnsquaredRankRIP nvMeasOp 62 (1 / 20) := by
  rw [hasUnsquaredRankRIP_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, fun Z _ ↦ ?_⟩
  have hA := nvMeasOp_norm_sq Z
  have hF := matrixFrobNorm_sq_fin4 Z
  have hlow : (19 / 20 : ℝ) ^ 2 * matrixFrobNorm Z ^ 2 ≤ ‖nvMeasOp Z‖ ^ 2 := by
    rw [hA, hF, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_pow, ← mul_pow]
    split_ifs <;> nlinarith [sq_nonneg (Z ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.isLt⟩
      ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩)]
  have hup : ‖nvMeasOp Z‖ ^ 2 ≤ (21 / 20 : ℝ) ^ 2 * matrixFrobNorm Z ^ 2 := by
    rw [hA, hF, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_pow]
    split_ifs <;> nlinarith [sq_nonneg (Z ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.isLt⟩
      ⟨k.1 % 4, Nat.mod_lt _ (by norm_num)⟩)]
  have hzf := matrixFrobNorm_nonneg Z
  constructor
  · exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      (by nlinarith [mul_pow (19 / 20 : ℝ) (matrixFrobNorm Z) 2])
  · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by nlinarith [mul_pow (21 / 20 : ℝ) (matrixFrobNorm Z) 2])

private lemma nvX_rank : nvX.rank = 1 := by
  rw [nvX, Matrix.rank_diagonal, Fintype.card_eq_one_iff]
  refine ⟨⟨0, by norm_num⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  fin_cases i
  · rfl
  · simp at hi
  · simp at hi
  · simp at hi

private lemma nvX_transpose : nvXᵀ = nvX := Matrix.diagonal_transpose _

private lemma nvUTrue_apply (c : EuclideanSpace ℝ (Fin 1)) (i : Fin 4) :
    ((Matrix.of fun (i : Fin 4) (_ : Fin 1) ↦
        if i = 0 then (1 : ℝ) else 0).toEuclideanLin c) i =
      if i = 0 then c.ofLp 0 else 0 := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma nvX_toEuclideanLin_apply (c : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    (nvX.toEuclideanLin c) i = if i = 0 then 4 * c.ofLp 0 else 0 := by
  simp only [nvX, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four]
  fin_cases i <;> simp

private lemma colSubspace_nvX_eq :
    colSubspace nvX =
      Submodule.span ℝ {WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else 0)} := by
  ext x
  rw [colSubspace_def, LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨4 * c.ofLp 0, ?_⟩
    ext i
    rw [nvX_toEuclideanLin_apply]
    simp [smul_eq_mul]
  · rintro ⟨a, rfl⟩
    refine ⟨WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then a / 4 else 0), ?_⟩
    ext i
    rw [nvX_toEuclideanLin_apply]
    simp [smul_eq_mul]
    split_ifs <;> ring

private lemma starProjection_colSubspace_nvX (x : EuclideanSpace ℝ (Fin 4)) :
    (colSubspace nvX).starProjection x =
      (x.ofLp 0) • WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else 0)
  have he₀_mem : (x.ofLp 0) • e₀ ∈ colSubspace nvX := by
    rw [colSubspace_nvX_eq, Submodule.mem_span_singleton]
    exact ⟨x.ofLp 0, rfl⟩
  have he₀_orth : x - (x.ofLp 0) • e₀ ∈ (colSubspace nvX)ᗮ := by
    rw [colSubspace_nvX_eq, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [e₀]
  have hsplit : x = (x.ofLp 0) • e₀ + (x - (x.ofLp 0) • e₀) := by abel
  conv_lhs => rw [hsplit]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr he₀_mem,
    (Submodule.starProjection_apply_eq_zero_iff (colSubspace nvX)).mpr he₀_orth, add_zero]

private lemma starProjection_orth_colSubspace_nvPrior_e0 :
    let e₀ : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else 0)
    ‖(colSubspace nvPrior)ᗮ.starProjection e₀‖ = 1 / 2 := by
  intro e₀
  let v₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i ↦ nvPrior i 0
  let v₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i ↦ nvPrior i 1
  have hv₀_mem : v₀ ∈ colSubspace nvPrior := by
    rw [colSubspace_eq_span_cols]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hv₁_mem : v₁ ∈ colSubspace nvPrior := by
    rw [colSubspace_eq_span_cols]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hP_proj : (colSubspace nvPrior).starProjection e₀ =
      Real.cos (Real.pi / 6) • v₀ := by
    have hmem : Real.cos (Real.pi / 6) • v₀ ∈ colSubspace nvPrior :=
      Submodule.smul_mem _ _ hv₀_mem
    have horth : e₀ - Real.cos (Real.pi / 6) • v₀ ∈ (colSubspace nvPrior)ᗮ := by
      rw [colSubspace_eq_span_cols, Submodule.mem_orthogonal]
      rintro w hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      rcases hw with ⟨c, rfl⟩
      have hv0_0 : v₀.ofLp 0 = Real.cos (Real.pi / 6) := by
        simp [v₀, nvPrior, priorCoordMatrix_apply]
      have hv0_1 : v₀.ofLp 1 = -Real.sin (Real.pi / 6) := by
        simp [v₀, nvPrior, priorCoordMatrix_apply]
      have hv0_2 : v₀.ofLp 2 = 0 := by simp [v₀, nvPrior, priorCoordMatrix_apply]
      have hv0_3 : v₀.ofLp 3 = 0 := by simp [v₀, nvPrior, priorCoordMatrix_apply]
      have h0 : ⟪e₀ - Real.cos (Real.pi / 6) • v₀, v₀⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
          hv0_0, hv0_1, hv0_2, hv0_3]
        have h00 : e₀.ofLp 0 = 1 := by simp [e₀]
        have h01 : e₀.ofLp 1 = 0 := by simp [e₀]
        have h02 : e₀.ofLp 2 = 0 := by simp [e₀]
        have h03 : e₀.ofLp 3 = 0 := by simp [e₀]
        rw [h00, h01, h02, h03]
        linear_combination (-Real.cos (Real.pi / 6)) * Real.cos_sq_add_sin_sq (Real.pi / 6)
      have h1 : ⟪e₀ - Real.cos (Real.pi / 6) • v₀, v₁⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_four]
        simp [v₀, v₁, e₀, nvPrior, priorCoordMatrix_apply, RCLike.inner_apply]
      have hsum : (∑ j : Fin 2, c j • WithLp.toLp 2 fun i ↦ nvPrior i j) =
          c 0 • v₀ + c 1 • v₁ := by
        rw [Fin.sum_univ_two]
      have h0' : ⟪v₀, e₀ - Real.cos (Real.pi / 6) • v₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h0
      have h1' : ⟪v₁, e₀ - Real.cos (Real.pi / 6) • v₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
      rw [hsum, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, h0', h1', mul_zero, mul_zero, add_zero]
    have hsplit : e₀ = Real.cos (Real.pi / 6) • v₀ + (e₀ - Real.cos (Real.pi / 6) • v₀) := by
      abel
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
      (Submodule.starProjection_apply_eq_zero_iff (colSubspace nvPrior)).mpr horth, add_zero]
  have hQ_proj : (colSubspace nvPrior)ᗮ.starProjection e₀ = e₀ - Real.cos (Real.pi / 6) • v₀ := by
    rw [Submodule.starProjection_orthogonal]
    change e₀ - (colSubspace nvPrior).starProjection e₀ = _
    rw [hP_proj]
  rw [hQ_proj]
  refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hv0_0 : v₀.ofLp 0 = Real.cos (Real.pi / 6) := by simp [v₀, nvPrior, priorCoordMatrix_apply]
  have hv0_1 : v₀.ofLp 1 = -Real.sin (Real.pi / 6) := by simp [v₀, nvPrior, priorCoordMatrix_apply]
  have hv0_2 : v₀.ofLp 2 = 0 := by simp [v₀, nvPrior, priorCoordMatrix_apply]
  have hv0_3 : v₀.ofLp 3 = 0 := by simp [v₀, nvPrior, priorCoordMatrix_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hv0_0, hv0_1, hv0_2, hv0_3]
  have h00 : e₀.ofLp 0 = 1 := by simp [e₀]
  have h01 : e₀.ofLp 1 = 0 := by simp [e₀]
  have h02 : e₀.ofLp 2 = 0 := by simp [e₀]
  have h03 : e₀.ofLp 3 = 0 := by simp [e₀]
  rw [h00, h01, h02, h03]
  have hc2 := cos_sq_pi_div_six_jw
  have hs2 := sin_sq_pi_div_six_jw
  nlinarith [sq_nonneg (Real.cos (Real.pi / 6)), sq_nonneg (Real.sin (Real.pi / 6)), hc2, hs2]

private lemma principalAngles_nvX_zero :
    (colSubspace nvX).principalAngles (colSubspace nvPrior) 0 = Real.pi / 6 := by
  let U := colSubspace nvX
  let V := colSubspace nvPrior
  let e₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else 0)
  have he₀_norm : ‖e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp [e₀]
  have hPe₀ : U.starProjection e₀ = e₀ := by
    rw [starProjection_colSubspace_nvX]
    simp [e₀]
  have hgap_norm : ‖U.sinThetaMap V‖ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      rw [Submodule.sinThetaMap_apply, starProjection_colSubspace_nvX, map_smul, norm_smul,
        Real.norm_eq_abs, starProjection_orth_colSubspace_nvPrior_e0]
      have hx0 : |x.ofLp 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      nlinarith
    · have hle := (U.sinThetaMap V).le_opNorm e₀
      rw [Submodule.sinThetaMap_apply, hPe₀, starProjection_orth_colSubspace_nvPrior_e0,
        he₀_norm, mul_one] at hle
      exact hle
  rw [Submodule.principalAngles_apply, Submodule.principalSines_zero, ← Submodule.norm_sinThetaMap,
    hgap_norm, ← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]

private lemma isPrincipalAlignedBasis_nv :
    IsPrincipalAlignedBasis 1 (colSubspace (nvX.truncatedSVD 1))
      (colSubspace nvPrior) nvPrior := by
  have hsvd : nvX.truncatedSVD 1 = nvX := truncatedSVD_eq_self_of_rank_le_jw nvX_rank.le
  rw [hsvd, isPrincipalAlignedBasis_def]
  let U_true : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hUt_orth : U_true.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [U_true]
  have hUt_col : colSubspace U_true = colSubspace nvX := by
    rw [colSubspace_nvX_eq]
    ext x
    rw [colSubspace_def, LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c.ofLp 0, ?_⟩
      ext i
      rw [nvUTrue_apply]
      simp [smul_eq_mul]
    · rintro ⟨a, rfl⟩
      refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ a), ?_⟩
      ext i
      rw [nvUTrue_apply]
      simp [smul_eq_mul]
  have hUp_orth : nvPrior.IsOrthonormalCols :=
    isOrthonormalCols_priorCoordMatrix (by norm_num) (fun _ ↦ Real.pi / 6)
  refine ⟨by norm_num, hUp_orth, rfl, U_true, hUt_orth, hUt_col, fun i j ↦ ?_⟩
  fin_cases i
  rw [principalAngles_nvX_zero]
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_four, U_true, nvPrior, priorCoordMatrix_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_four, U_true, nvPrior, priorCoordMatrix_apply]

/-- **Intended-domain joint non-vacuity witness for Theorem 2**:
on `Matrix (Fin 4) (Fin 4) ℝ` (`r = 1, r' = 2, \hat{r} = 60, \tilde{r} = 62`), constructs a
non-scalar measurement operator `nvMeasOp` with `HasUnsquaredRankRIP nvMeasOp 62 (1/20)`, rank-`1`
ground truth `nvX`, nonzero additive noise `nvE \ne 0` (`e = 1/5`), `2`-dimensional prior subspaces
with nonzero principal angles `\theta_u(0) = \theta_v(0) = \pi/6`, strictly non-uniform weights
`\lambda = \gamma = ![1/2, 1]`, and a compactness-derived minimizer `\widehat{X}` satisfying
`IsMultiWeightMinSolution`, jointly inhabiting every hypothesis of
`theorem2_multiWeight_recovery_general`. -/
theorem exists_joint_witness_theorem2_fin_four :
    ∃ (𝒜 : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 16))
      (X E_mat X_hat : Matrix (Fin 4) (Fin 4) ℝ)
      (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (U_prior V_prior : Matrix (Fin 4) (Fin 2) ℝ)
      (lam gam : Fin 2 → ℝ) (e δ : ℝ),
      X.rank = 1 ∧ E_mat ≠ 0 ∧ 0 < e ∧ ‖𝒜 E_mat‖ ≤ e ∧
      (∃ Z₁ Z₂ : Matrix (Fin 4) (Fin 4) ℝ,
        matrixFrobNorm Z₁ = 1 ∧ matrixFrobNorm Z₂ = 1 ∧ ‖𝒜 Z₁‖ ≠ ‖𝒜 Z₂‖) ∧
      Module.finrank ℝ U_tilde = 2 ∧ Module.finrank ℝ V_tilde = 2 ∧
      IsPrincipalAlignedBasis 1 (colSubspace (X.truncatedSVD 1)) U_tilde U_prior ∧
      IsPrincipalAlignedBasis 1 (rowSubspace (X.truncatedSVD 1)) V_tilde V_prior ∧
      (colSubspace (X.truncatedSVD 1)).principalAngles U_tilde 0 = Real.pi / 6 ∧
      (rowSubspace (X.truncatedSVD 1)).principalAngles V_tilde 0 = Real.pi / 6 ∧
      (∀ j, lam j ∈ Set.Icc 0 1) ∧ (∀ j, gam j ∈ Set.Icc 0 1) ∧
      lam 0 < lam 1 ∧ gam 0 < gam 1 ∧
      HasUnsquaredRankRIP 𝒜 62 δ ∧
      IsFeasibleMeasurement 𝒜 (𝒜 (X + E_mat)) e X ∧
      IsMultiWeightMinSolution 𝒜 (𝒜 (X + E_mat)) e U_prior V_prior lam gam X_hat ∧
      (let X_r := X.truncatedSVD 1
       let hr : 1 ≤ 2 := by omega
       let θ_u : Fin 1 → ℝ := fun i ↦ (colSubspace X_r).principalAngles U_tilde i.1
       let θ_v : Fin 1 → ℝ := fun i ↦ (rowSubspace X_r).principalAngles V_tilde i.1
       let α₃ := alpha3 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
       let α₄ := alpha4 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
         (splitWeights2 1 lam) (splitWeights2 1 gam)
       let ρ := ripRatioGeneral 1 2 60 α₃ α₄
       δ < multiWeightRIPBound ρ ∧
       matrixFrobNorm (X_hat - X) ≤
         recoveryC0General 60 δ ρ * nuclearNorm (truncatedSVDResidual X 1) +
           recoveryC1 δ ρ * e) := by
  let y := nvMeasOp (nvX + nvE)
  let e : ℝ := 1 / 5
  let δ : ℝ := 1 / 20
  let U_tilde := colSubspace nvPrior
  have hsvd : nvX.truncatedSVD 1 = nvX := truncatedSVD_eq_self_of_rank_le_jw nvX_rank.le
  have hrow_eq : rowSubspace (nvX.truncatedSVD 1) = colSubspace (nvX.truncatedSVD 1) := by
    rw [rowSubspace_def, hsvd, nvX_transpose, ← colSubspace_def]
  have hAlU : IsPrincipalAlignedBasis 1 (colSubspace (nvX.truncatedSVD 1)) U_tilde nvPrior :=
    isPrincipalAlignedBasis_nv
  have hAlV : IsPrincipalAlignedBasis 1 (rowSubspace (nvX.truncatedSVD 1)) U_tilde nvPrior := by
    rw [hrow_eq]; exact hAlU
  have hE_ne : nvE ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [nvE] at h00
  have hE_frob : matrixFrobNorm nvE = 1 / 10 := by
    refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) (by norm_num)).mp ?_
    rw [matrixFrobNorm_sq, Fin.sum_univ_four]
    norm_num [Fin.sum_univ_four, nvE, Matrix.single_apply]
  have hE_norm : ‖nvMeasOp nvE‖ ≤ e := by
    have hup := hasUnsquaredRankRIP_nvMeasOp.upper_bound (X := nvE)
      (by exact (Matrix.rank_le_card_height nvE).trans (by norm_num))
    rw [hE_frob] at hup
    dsimp [e]
    linarith [show (1 + (1 / 20 : ℝ)) * (1 / 10) ≤ 1 / 5 by norm_num]
  have hnvX_feas : IsFeasibleMeasurement nvMeasOp y e nvX := by
    rw [isFeasibleMeasurement_iff, show y - nvMeasOp nvX = nvMeasOp nvE by
      dsimp [y]; rw [map_add]; abel]
    exact hE_norm
  have hnonscalar : ∃ Z₁ Z₂ : Matrix (Fin 4) (Fin 4) ℝ,
      matrixFrobNorm Z₁ = 1 ∧ matrixFrobNorm Z₂ = 1 ∧ ‖nvMeasOp Z₁‖ ≠ ‖nvMeasOp Z₂‖ := by
    let Z₁ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 0 1
    let Z₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 1 1
    refine ⟨Z₁, Z₂, ?_, ?_, ?_⟩
    · refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) zero_le_one).mp ?_
      rw [matrixFrobNorm_sq_fin4]
      rw [Finset.sum_eq_single (0 : Fin 16)]
      · simp [Z₁]
      · intro k _ hk
        have hkv : k.1 ≠ 0 := Fin.val_ne_of_ne hk
        have hnot : ¬ (0 = k.1 / 4 ∧ 0 = k.1 % 4) := by omega
        simp [Z₁, Fin.ext_iff, hnot]
      · intro h; exact absurd (Finset.mem_univ (0 : Fin 16)) h
    · refine (sq_eq_sq₀ (matrixFrobNorm_nonneg _) zero_le_one).mp ?_
      rw [matrixFrobNorm_sq_fin4]
      rw [Finset.sum_eq_single (1 : Fin 16)]
      · simp [Z₂]
      · intro k _ hk
        have hkv : k.1 ≠ 1 := Fin.val_ne_of_ne hk
        have hnot : ¬ (0 = k.1 / 4 ∧ 1 = k.1 % 4) := by omega
        simp [Z₂, Fin.ext_iff, hnot]
      · intro h; exact absurd (Finset.mem_univ (1 : Fin 16)) h
    · have h1 : ‖nvMeasOp Z₁‖ ^ 2 = (19 / 20 : ℝ) ^ 2 := by
        rw [nvMeasOp_norm_sq, Finset.sum_eq_single (0 : Fin 16)]
        · simp [Z₁]
        · intro k _ hk
          have hkv : k.1 ≠ 0 := Fin.val_ne_of_ne hk
          have hnot : ¬ (0 = k.1 / 4 ∧ 0 = k.1 % 4) := by omega
          simp [Z₁, Fin.ext_iff, hnot]
        · intro h; exact absurd (Finset.mem_univ (0 : Fin 16)) h
      have h2 : ‖nvMeasOp Z₂‖ ^ 2 = (21 / 20 : ℝ) ^ 2 := by
        rw [nvMeasOp_norm_sq, Finset.sum_eq_single (1 : Fin 16)]
        · simp [Z₂]
        · intro k _ hk
          have hkv : k.1 ≠ 1 := Fin.val_ne_of_ne hk
          have hnot : ¬ (0 = k.1 / 4 ∧ 1 = k.1 % 4) := by omega
          simp [Z₂, Fin.ext_iff, hnot]
        · intro h; exact absurd (Finset.mem_univ (1 : Fin 16)) h
      intro heq
      have heq2 : ‖nvMeasOp Z₁‖ ^ 2 = ‖nvMeasOp Z₂‖ ^ 2 := by rw [heq]
      rw [h1, h2] at heq2
      norm_num at heq2
  have hU_orth : nvPrior.IsOrthonormalCols :=
    isOrthonormalCols_priorCoordMatrix (by norm_num) (fun _ ↦ Real.pi / 6)
  have hUt_dim : Module.finrank ℝ U_tilde = 2 := by
    rw [finrank_colSubspace, ← Matrix.mul_one nvPrior,
      Matrix.rank_mul_left_of_transpose_mul_self (Matrix.isOrthonormalCols_iff.mp hU_orth),
      Matrix.rank_one, Fintype.card_fin]
  have hlam_mem : ∀ j : Fin 2, nvLam j ∈ Set.Icc 0 1 := fun j ↦ by
    fin_cases j <;> simp [nvLam]; norm_num
  have hlam_lt : nvLam 0 < nvLam 1 := by simp [nvLam]; norm_num
  have hangU : (colSubspace (nvX.truncatedSVD 1)).principalAngles U_tilde 0 = Real.pi / 6 := by
    rw [hsvd]; exact principalAngles_nvX_zero
  have hangV : (rowSubspace (nvX.truncatedSVD 1)).principalAngles U_tilde 0 = Real.pi / 6 := by
    rw [hrow_eq]; exact hangU
  let S : Set (Matrix (Fin 4) (Fin 4) ℝ) := {Z | IsFeasibleMeasurement nvMeasOp y e Z}
  let M : ℝ := (20 / 19) * (‖y‖ + e)
  let K : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
    Set.pi Set.univ (fun _ ↦ Set.pi Set.univ (fun _ ↦ Set.Icc (-M) M))
  have hK_compact : IsCompact K :=
    isCompact_univ_pi (fun _ ↦ isCompact_univ_pi (fun _ ↦ isCompact_Icc))
  have hS_sub : S ⊆ K := by
    intro Z hZ i _ j _
    rw [Set.mem_ofPred_eq, isFeasibleMeasurement_iff] at hZ
    have hAZ : ‖nvMeasOp Z‖ ≤ ‖y‖ + e := by
      calc ‖nvMeasOp Z‖ = ‖y - (y - nvMeasOp Z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y‖ + ‖y - nvMeasOp Z‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + e := by linarith
    have hlow := hasUnsquaredRankRIP_nvMeasOp.lower_bound (X := Z)
      (by exact (Matrix.rank_le_card_height Z).trans (by norm_num))
    have hZf : matrixFrobNorm Z ≤ M := by
      have h1 : (19 : ℝ) / 20 * matrixFrobNorm Z ≤ ‖y‖ + e := by
        norm_num at hlow; exact hlow.trans hAZ
      calc matrixFrobNorm Z = (20 / 19) * ((19 : ℝ) / 20 * matrixFrobNorm Z) := by ring
        _ ≤ (20 / 19) * (‖y‖ + e) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hij_abs : |Z i j| ≤ matrixFrobNorm Z := by
      refine (sq_le_sq₀ (abs_nonneg _) (matrixFrobNorm_nonneg Z)).mp ?_
      rw [sq_abs, matrixFrobNorm_sq]
      have hr : Z i j ^ 2 ≤ ∑ b : Fin 4, Z i b ^ 2 := by
        simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun b : Fin 4 ↦ ‖Z i b‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hc : ∑ b : Fin 4, Z i b ^ 2 ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖Z a b‖ ^ 2 := by
        simpa [Real.norm_eq_abs] using Finset.single_le_sum
          (f := fun a : Fin 4 ↦ ∑ b : Fin 4, ‖Z a b‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact hr.trans hc
    exact abs_le.mp (hij_abs.trans hZf)
  have hA_cont : Continuous nvMeasOp := LinearMap.continuous_of_finiteDimensional nvMeasOp
  have hS_closed : IsClosed S := by
    have hS_eq : S = (fun Z : Matrix (Fin 4) (Fin 4) ℝ ↦ ‖y - nvMeasOp Z‖) ⁻¹' Set.Iic e := by
      ext Z
      simp [S, isFeasibleMeasurement_iff]
    rw [hS_eq]
    exact isClosed_Iic.preimage (continuous_const.sub hA_cont).norm
  have hS_compact : IsCompact S := hK_compact.of_isClosed_subset hS_closed hS_sub
  let obj : Matrix (Fin 4) (Fin 4) ℝ → ℝ := fun Z ↦
    nuclearNorm (multiWeightMatrix nvPrior nvLam * Z * multiWeightMatrix nvPrior nvLam)
  have hlin_cont : Continuous (fun Z : Matrix (Fin 4) (Fin 4) ℝ ↦
      multiWeightMatrix nvPrior nvLam * Z * multiWeightMatrix nvPrior nvLam) :=
    (Continuous.matrix_mul continuous_const continuous_id).matrix_mul continuous_const
  have hobj_cont : Continuous obj := Matrix.continuous_nuclearNorm.comp hlin_cont
  obtain ⟨X_hat, hX_hat_feas, hX_hat_min⟩ :=
    hS_compact.exists_isMinOn ⟨nvX, hnvX_feas⟩ hobj_cont.continuousOn
  have hopt : IsMultiWeightMinSolution nvMeasOp y e nvPrior nvPrior nvLam nvLam X_hat := by
    rw [isMultiWeightMinSolution_def]
    exact ⟨hX_hat_feas, fun Z hZ ↦ hX_hat_min hZ⟩
  let θ_u : Fin 1 → ℝ := fun i ↦ (colSubspace (nvX.truncatedSVD 1)).principalAngles U_tilde i.1
  let θ_v : Fin 1 → ℝ := fun i ↦ (rowSubspace (nvX.truncatedSVD 1)).principalAngles U_tilde i.1
  let α₃ := alpha3 θ_u θ_v (splitWeights1 (by omega : 1 ≤ 2) nvLam)
    (splitWeights1 (by omega : 1 ≤ 2) nvLam)
  let α₄ := alpha4 θ_u θ_v (splitWeights1 (by omega : 1 ≤ 2) nvLam)
    (splitWeights1 (by omega : 1 ≤ 2) nvLam) (splitWeights2 1 nvLam) (splitWeights2 1 nvLam)
  let ρ := ripRatioGeneral 1 2 60 α₃ α₄
  have hδ_lt : δ < multiWeightRIPBound ρ := by
    have hθu : θ_u 0 = Real.pi / 6 := hangU
    have hθv : θ_v 0 = Real.pi / 6 := hangV
    have hlam1_val : splitWeights1 (by omega : 1 ≤ 2) nvLam 0 = 1 / 2 := by
      simp [splitWeights1_apply, nvLam]
    have hlam2_val : splitWeights2 1 nvLam 0 = 1 := by
      simp [splitWeights2_apply, nvLam]
    have hc := cos_sq_pi_div_six_jw
    have hs := sin_sq_pi_div_six_jw
    have ha3_term : alpha3Term (1 / 2) (Real.pi / 6) ^ 2 = 19 / 28 := by
      rw [alpha3Term_def, hc, hs]
      have hd : (1 / 2 : ℝ) ^ 2 * (3 / 4) + 1 / 4 ≠ 0 := by norm_num
      simp only [hd, ↓reduceIte]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hα3_eq : α₃ = 2 * alpha3Term (1 / 2) (Real.pi / 6) := by
      dsimp [α₃]
      rw [alpha3_def]
      have hu : finMaxNonneg (fun i : Fin 1 ↦
          alpha3Term (splitWeights1 (by omega : 1 ≤ 2) nvLam i) (θ_u i)) =
          alpha3Term (1 / 2) (Real.pi / 6) := by
        rw [finMaxNonneg_fin_one_jw _ (alpha3Term_nonneg _ _), hlam1_val, hθu]
      have hv : finMaxNonneg (fun i : Fin 1 ↦
          alpha3Term (splitWeights1 (by omega : 1 ≤ 2) nvLam i) (θ_v i)) =
          alpha3Term (1 / 2) (Real.pi / 6) := by
        rw [finMaxNonneg_fin_one_jw _ (alpha3Term_nonneg _ _), hlam1_val, hθv]
      rw [hu, hv]; ring
    have hα3_sq : α₃ ^ 2 = 19 / 7 := by
      rw [hα3_eq, mul_pow, ha3_term]; norm_num
    have hd1_lt : d1Term (1 / 2) (Real.pi / 6) < 1 / 2 := by
      rw [d1Term_def, hc, hs]
      have hd : (1 / 2 : ℝ) ^ 2 * (3 / 4) + 1 / 4 ≠ 0 := by norm_num
      simp only [hd, ↓reduceIte]
      have hden : (1 / 2 : ℝ) ^ 2 * (3 / 4) + 1 / 4 = 7 / 16 := by norm_num
      have hsq16 : Real.sqrt (7 / 16) = Real.sqrt 7 / 4 := by
        rw [Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [hden, hsq16]
      have hsqrt_pos : 0 < Real.sqrt 7 := by positivity
      have hsqrt_lt : Real.sqrt 7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      have hexp : ((1 / 2 : ℝ) / (Real.sqrt 7 / 4) - 1) ^ 2 +
          (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * (3 / 4) * (1 / 4) / (7 / 16) =
          29 / 16 - 4 / Real.sqrt 7 := by
        field_simp [hsqrt_pos.ne']
        nlinarith [h7]
      have hinv : (4 : ℝ) / 3 < 4 / Real.sqrt 7 :=
        div_lt_div_of_pos_left (by norm_num) hsqrt_pos hsqrt_lt
      rw [hexp]; linarith
    have hd2_0 : d2 (splitWeights2 1 nvLam) = 0 := by
      rw [d2_def, finMaxNonneg_fin_one_jw _ (sq_nonneg _), hlam2_val]; norm_num
    have hα4_eq : α₄ = 2 * Real.sqrt (d1Term (1 / 2) (Real.pi / 6)) := by
      dsimp [α₄]
      have hu : finMaxNonneg (fun i : Fin 1 ↦
          d1Term (splitWeights1 (by omega : 1 ≤ 2) nvLam i) (θ_u i)) =
          d1Term (1 / 2) (Real.pi / 6) := by
        rw [finMaxNonneg_fin_one_jw _ (d1Term_nonneg _ _), hlam1_val, hθu]
      have hv : finMaxNonneg (fun i : Fin 1 ↦
          d1Term (splitWeights1 (by omega : 1 ≤ 2) nvLam i) (θ_v i)) =
          d1Term (1 / 2) (Real.pi / 6) := by
        rw [finMaxNonneg_fin_one_jw _ (d1Term_nonneg _ _), hlam1_val, hθv]
      rw [alpha4_def, dMax_def, dMax_def, hd2_0, d1_def, d1_def, hu, hv,
        max_eq_left (d1Term_nonneg _ _)]
      ring
    have hα4_sq : α₄ ^ 2 < 2 := by
      rw [hα4_eq, mul_pow, Real.sq_sqrt (d1Term_nonneg _ _)]
      linarith
    have hρ_lt : ρ < 1 / 2 := by
      dsimp [ρ]
      rw [ripRatioGeneral_def, Real.sqrt_lt' (by norm_num)]
      push_cast
      linarith
    have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; rw [ripRatioGeneral_def]; exact Real.sqrt_nonneg _
    have hm12 : (1 : ℝ) / 3 = multiWeightRIPBound (1 / 2) := by
      rw [multiWeightRIPBound_def]; norm_num
    have hm_gt := multiWeightRIPBound_strictAnti_jw hρ_nn hρ_lt
    dsimp [δ]
    linarith
  have hrec := theorem2_multiWeight_recovery_general (n := 4) (r := 1) (r' := 2) (r_hat := 60)
    (r_tilde := 62) (by omega) (by omega) (by omega) (by omega) hAlU hAlV hlam_mem hlam_mem
    hasUnsquaredRankRIP_nvMeasOp hnvX_feas hopt hδ_lt
  exact ⟨nvMeasOp, nvX, nvE, X_hat, U_tilde, U_tilde, nvPrior, nvPrior, nvLam, nvLam, e, δ,
    nvX_rank, hE_ne, by dsimp [e]; norm_num, hE_norm, hnonscalar, hUt_dim, hUt_dim, hAlU, hAlV,
    hangU, hangV, hlam_mem, hlam_mem, hlam_lt, hlam_lt, hasUnsquaredRankRIP_nvMeasOp, hnvX_feas,
    hopt, hδ_lt, hrec⟩

end JointNonVacuityWitness

end Papers.arxiv_2005_10878

end
