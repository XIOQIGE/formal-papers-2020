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

public import Papers.arxiv_2005_10878.Defs

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Principal-Angle Aligned Orthonormal Bases (Appendix A-A, Lemma 1)

This module formalizes the four-block orthonormal basis partition and principal-angle aligned prior
bases of Lemma 1 (Eq. (25)) from Appendix A-A (`Constructing the Bases`) of Hamideh Sadat Fazael
Ardakani, Sajad Daei, and Farzan Haddadi, *Multi-weight Nuclear Norm Minimization for Low-rank
Matrix Recovery in Presence of Subspace Prior Information* (`arXiv:2005.10878v2`), under standard
Lean axioms.

## Main declarations

- **Four-block orthonormal basis partition (Eq. (25))**:
  `Papers.arxiv_2005_10878.basisBlock1`, `Papers.arxiv_2005_10878.basisBlock2`,
  `Papers.arxiv_2005_10878.basisBlock3`, `Papers.arxiv_2005_10878.basisBlock4`,
  `Papers.arxiv_2005_10878.fourBlockMatrix`,
  `Papers.arxiv_2005_10878.fourBlockMatrix_basisBlocks`,
  `Papers.arxiv_2005_10878.isOrthonormalCols_basisBlock1`,
  `Papers.arxiv_2005_10878.priorCoordMatrix`,
  `Papers.arxiv_2005_10878.isOrthonormalCols_priorCoordMatrix`.
- **Principal-angle aligned bases (Lemma 1)**:
  `Papers.arxiv_2005_10878.exists_isPrincipalAlignedBasis`,
  `Papers.arxiv_2005_10878.exists_orthogonal_basis_of_isPrincipalAlignedBasis`,
  `Papers.arxiv_2005_10878.exists_principalBasis_of_subspaces`,
  `Papers.arxiv_2005_10878.exists_principalBasis_pair_of_matrix`,
  `Papers.arxiv_2005_10878.not_exists_four_block_orthogonal_fin_three`.

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Section V-A (`Numerical experiments`, L433–437) and Appendix A-A (Lemma 1, Eqs. (25)–(26),
    L549–570).

## Formalization notes

- In Lemma 1 (`multiweight_main.tex`, L552, L556–559), `\widetilde{\mathcal{U}}_{r'} =
  \mathrm{span}(V_r)` is a typographical slip for `\mathcal{V}_r = \mathrm{span}(V_r)`, and the
  four-block partition `[U_r, U'_{1,r}, U'_{2,r'-r}, U''_{n-r-r'}]` requires the ambient dimension
  bound `r + r' \le n` (`not_exists_four_block_orthogonal_fin_three`).
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Four-Block Orthonormal Basis Partition and Principal-Angle Alignment -/

section PrincipalBasis

/-- First `r` columns (`U_r`) of an `n × n` basis matrix `B` (Eq. (25), `multiweight_main.tex`,
L556–559). -/
def basisBlock1 {n : ℕ} (r : ℕ) (hr : r ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i k ↦ B i ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩

theorem basisBlock1_def {n : ℕ} (r : ℕ) (hr : r ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    basisBlock1 r hr B = Matrix.of fun i k ↦ B i ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩ := by rfl

@[simp]
theorem basisBlock1_apply {n : ℕ} (r : ℕ) (hr : r ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (k : Fin r) :
    basisBlock1 r hr B i k = B i ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩ := by rfl

/-- Second `r` columns (`U'_{1,r}`, indices `r .. 2r - 1`) of an `n × n` basis matrix `B`
(Eq. (25), `multiweight_main.tex`, L556–559). -/
def basisBlock2 {n r : ℕ} (h2r : 2 * r ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i k ↦ B i ⟨r + k.1, by omega⟩

theorem basisBlock2_def {n r : ℕ} (h2r : 2 * r ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    basisBlock2 h2r B = Matrix.of fun i k ↦ B i ⟨r + k.1, by omega⟩ := by rfl

@[simp]
theorem basisBlock2_apply {n r : ℕ} (h2r : 2 * r ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (k : Fin r) :
    basisBlock2 h2r B i k = B i ⟨r + k.1, by omega⟩ := by rfl

/-- Third block (`U'_{2, r' - r}`, indices `2r .. r + r' - 1`) of an `n × n` basis matrix `B`
(Eq. (25), `multiweight_main.tex`, L556–559). -/
def basisBlock3 {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin (r' - r)) ℝ :=
  Matrix.of fun i k ↦ B i ⟨2 * r + k.1, by omega⟩

theorem basisBlock3_def {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    basisBlock3 hr hrr' B = Matrix.of fun i k ↦ B i ⟨2 * r + k.1, by omega⟩ := by rfl

@[simp]
theorem basisBlock3_apply {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (k : Fin (r' - r)) :
    basisBlock3 hr hrr' B i k = B i ⟨2 * r + k.1, by omega⟩ := by rfl

/-- Fourth block (`U''_{n - r - r'}`, indices `r + r' .. n - 1`) of an `n × n` basis matrix `B`
(Eq. (25), `multiweight_main.tex`, L556–559). -/
def basisBlock4 {n r r' : ℕ} (hrr' : r + r' ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin (n - (r + r'))) ℝ :=
  Matrix.of fun i k ↦ B i ⟨r + r' + k.1, by omega⟩

theorem basisBlock4_def {n r r' : ℕ} (hrr' : r + r' ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    basisBlock4 hrr' B = Matrix.of fun i k ↦ B i ⟨r + r' + k.1, by omega⟩ := by rfl

@[simp]
theorem basisBlock4_apply {n r r' : ℕ} (hrr' : r + r' ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (k : Fin (n - (r + r'))) :
    basisBlock4 hrr' B i k = B i ⟨r + r' + k.1, by omega⟩ := by rfl

/-- Horizontal concatenation `[U_1, U_2, U_3, U_4] \in \mathbb{R}^{n \times n}` of the four column
blocks in Eq. (25) (`multiweight_main.tex`, L556–559). -/
def fourBlockMatrix {n r r' : ℕ} (U1 U2 : Matrix (Fin n) (Fin r) ℝ)
    (U3 : Matrix (Fin n) (Fin (r' - r)) ℝ) (U4 : Matrix (Fin n) (Fin (n - (r + r'))) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hj1 : j.1 < r then U1 i ⟨j.1, hj1⟩
    else if hj2 : j.1 < 2 * r then U2 i ⟨j.1 - r, by omega⟩
    else if hj3 : j.1 < r + r' then U3 i ⟨j.1 - 2 * r, by omega⟩
    else U4 i ⟨j.1 - (r + r'), by omega⟩

theorem fourBlockMatrix_def {n r r' : ℕ} (U1 U2 : Matrix (Fin n) (Fin r) ℝ)
    (U3 : Matrix (Fin n) (Fin (r' - r)) ℝ) (U4 : Matrix (Fin n) (Fin (n - (r + r'))) ℝ) :
    fourBlockMatrix U1 U2 U3 U4 =
      Matrix.of fun i j ↦
        if hj1 : j.1 < r then U1 i ⟨j.1, hj1⟩
        else if hj2 : j.1 < 2 * r then U2 i ⟨j.1 - r, by omega⟩
        else if hj3 : j.1 < r + r' then U3 i ⟨j.1 - 2 * r, by omega⟩
        else U4 i ⟨j.1 - (r + r'), by omega⟩ := by rfl

@[simp]
theorem fourBlockMatrix_apply {n r r' : ℕ} (U1 U2 : Matrix (Fin n) (Fin r) ℝ)
    (U3 : Matrix (Fin n) (Fin (r' - r)) ℝ) (U4 : Matrix (Fin n) (Fin (n - (r + r'))) ℝ)
    (i j : Fin n) :
    fourBlockMatrix U1 U2 U3 U4 i j =
      if hj1 : j.1 < r then U1 i ⟨j.1, hj1⟩
      else if hj2 : j.1 < 2 * r then U2 i ⟨j.1 - r, by omega⟩
      else if hj3 : j.1 < r + r' then U3 i ⟨j.1 - 2 * r, by omega⟩
      else U4 i ⟨j.1 - (r + r'), by omega⟩ := by rfl

/-- Any `n × n` matrix `B` equals the horizontal concatenation of its four canonical column blocks
`[U_r, U'_{1,r}, U'_{2,r'-r}, U''_{n-r-r'}]` (Eq. (25), `multiweight_main.tex`, L556–559). -/
theorem fourBlockMatrix_basisBlocks {n r r' : ℕ} (hr : r ≤ r') (hrr' : r + r' ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    fourBlockMatrix (basisBlock1 r (by omega) B) (basisBlock2 (by omega) B)
      (basisBlock3 hr hrr' B) (basisBlock4 hrr' B) = B := by
  ext i j
  simp only [fourBlockMatrix_apply, basisBlock1_apply, basisBlock2_apply, basisBlock3_apply,
    basisBlock4_apply]
  split_ifs with hj1 hj2 hj3 <;> congr 1 <;> ext <;> dsimp <;> omega

/-- If `B` has orthonormal columns (`Bᵀ * B = 1`), then its first block `basisBlock1` has
orthonormal columns. -/
theorem isOrthonormalCols_basisBlock1 {n : ℕ} (r : ℕ) (hr : r ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ * B = 1) :
    (basisBlock1 r hr B).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext k₁ k₂
  have h := congr_fun (congr_fun hB ⟨k₁.1, Nat.lt_of_lt_of_le k₁.2 hr⟩)
    ⟨k₂.1, Nat.lt_of_lt_of_le k₂.2 hr⟩
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h

/-- Coordinate matrix `[\mathrm{diag}(\cos \theta), 0; -\mathrm{diag}(\sin \theta), 0; 0, -I; 0, 0]`
expressing `\widetilde{U}_{r'}` in the adapted basis `B` (Eq. (26), `multiweight_main.tex`,
L563–570). -/
def priorCoordMatrix (n r r' : ℕ) (θ : Fin r → ℝ) : Matrix (Fin n) (Fin r') ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin r') ↦
    if hj : j.1 < r then
      if i.1 = j.1 then Real.cos (θ ⟨j.1, hj⟩)
      else if i.1 = r + j.1 then -Real.sin (θ ⟨j.1, hj⟩)
      else 0
    else
      if i.1 = r + j.1 then -1 else 0

theorem priorCoordMatrix_def (n r r' : ℕ) (θ : Fin r → ℝ) :
    priorCoordMatrix n r r' θ =
      Matrix.of fun (i : Fin n) (j : Fin r') ↦
        if hj : j.1 < r then
          if i.1 = j.1 then Real.cos (θ ⟨j.1, hj⟩)
          else if i.1 = r + j.1 then -Real.sin (θ ⟨j.1, hj⟩)
          else 0
        else
          if i.1 = r + j.1 then -1 else 0 := by rfl

@[simp]
theorem priorCoordMatrix_apply (n r r' : ℕ) (θ : Fin r → ℝ) (i : Fin n) (j : Fin r') :
    priorCoordMatrix n r r' θ i j =
      if hj : j.1 < r then
        if i.1 = j.1 then Real.cos (θ ⟨j.1, hj⟩)
        else if i.1 = r + j.1 then -Real.sin (θ ⟨j.1, hj⟩)
        else 0
      else
        if i.1 = r + j.1 then -1 else 0 := by rfl

/-- Under `r + r' ≤ n`, `priorCoordMatrix n r r' θ` has orthonormal columns. -/
theorem isOrthonormalCols_priorCoordMatrix {n r r' : ℕ} (hrr' : r + r' ≤ n)
    (θ : Fin r → ℝ) : (priorCoordMatrix n r r' θ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, Matrix.transpose_apply, priorCoordMatrix_apply]
    by_cases hj1 : j₁.1 < r
    · simp only [hj1, ↓reduceDIte]
      let i₁ : Fin n := ⟨j₁.1, by omega⟩
      let i₂ : Fin n := ⟨r + j₁.1, by omega⟩
      have hne : i₁ ≠ i₂ := by
        intro h
        have hv := congr_arg Fin.val h
        dsimp [i₁, i₂] at hv
        omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
      have hzero : ∑ x ∈ (Finset.univ.erase i₁).erase i₂,
          (if x.1 = j₁.1 then Real.cos (θ ⟨j₁.1, hj1⟩)
           else if x.1 = r + j₁.1 then -Real.sin (θ ⟨j₁.1, hj1⟩) else 0) *
          (if x.1 = j₁.1 then Real.cos (θ ⟨j₁.1, hj1⟩)
           else if x.1 = r + j₁.1 then -Real.sin (θ ⟨j₁.1, hj1⟩) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rcases Finset.mem_erase.mp hx with ⟨hx2, hx1⟩
        rcases Finset.mem_erase.mp hx1 with ⟨hx1, _⟩
        have h1 : x.1 ≠ j₁.1 := fun h ↦ hx1 (Fin.ext h)
        have h2 : x.1 ≠ r + j₁.1 := fun h ↦ hx2 (Fin.ext h)
        simp [h1, h2]
      rw [hzero, add_zero]
      have h12 : ¬ (r + j₁.1 = j₁.1) := by omega
      simp only [i₁, i₂, ↓reduceIte, h12]
      linear_combination Real.cos_sq_add_sin_sq (θ ⟨j₁.1, hj1⟩)
    · simp only [hj1, ↓reduceDIte]
      let i₂ : Fin n := ⟨r + j₁.1, by omega⟩
      rw [Finset.sum_eq_single i₂]
      · simp [i₂]
      · intro x _ hx
        have h2 : x.1 ≠ r + j₁.1 := fun h ↦ hx (Fin.ext h)
        simp [h2]
      · intro h
        exact absurd (Finset.mem_univ i₂) h
  · simp only [hj, ↓reduceIte, Matrix.transpose_apply, priorCoordMatrix_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hjv : j₁.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext h)
    split_ifs <;> first | omega | ring

private lemma matrix_of_orthonormalBasis_isOrthonormalCols {n m : ℕ}
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (b : OrthonormalBasis (Fin m) ℝ U) :
    (Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)).ofLp i).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  have hb := b.inner_eq_ite j₁ j₂
  have hsub : ⟪(b j₁ : EuclideanSpace ℝ (Fin n)), (b j₂ : EuclideanSpace ℝ (Fin n))⟫_ℝ =
      ⟪b j₁, b j₂⟫_ℝ := rfl
  rw [← hsub, PiLp.inner_apply] at hb
  rw [Matrix.mul_apply, Matrix.one_apply, ← hb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

private lemma colSubspace_matrix_of_orthonormalBasis {n m : ℕ}
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (b : OrthonormalBasis (Fin m) ℝ U) :
    colSubspace (Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)).ofLp i) = U := by
  rw [colSubspace_eq_span_cols]
  have hrange : (Set.range fun j : Fin m ↦
      WithLp.toLp 2 fun i ↦ (Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)).ofLp i) i j) =
      U.subtype '' Set.range b := by
    ext x
    simp only [Matrix.of_apply, WithLp.toLp_ofLp, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨b j, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
  have hspan : span ℝ (Set.range (b : Fin m → U)) = ⊤ := by simpa using b.toBasis.span_eq
  rw [hrange, ← Submodule.map_span, hspan, Submodule.map_top, Submodule.range_subtype]

private lemma inner_cols_eq_transpose_mul_apply {n r r' : ℕ}
    (A : Matrix (Fin n) (Fin r) ℝ) (C : Matrix (Fin n) (Fin r') ℝ) (i : Fin r) (j : Fin r') :
    ⟪WithLp.toLp 2 (fun l ↦ A l i), WithLp.toLp 2 (fun l ↦ C l j)⟫_ℝ = (Aᵀ * C) i j := by
  rw [PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

private lemma starProjection_add_orthogonal_apply {n : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    U.starProjection x + Uᗮ.starProjection x = x := by
  rw [Submodule.starProjection_orthogonal]
  simp

/-- Existence of a principal-angle aligned orthonormal basis `U_prior` of any `r'`-dimensional prior
subspace `U_tilde` relative to an `r`-dimensional subspace `U` with `r ≤ r'` (Lemma 1,
`multiweight_main.tex`, L433–437, L549–561). -/
theorem exists_isPrincipalAlignedBasis {n r r' : ℕ}
    (U U_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hU : Module.finrank ℝ U = r) (hUt : Module.finrank ℝ U_tilde = r') (hr : r ≤ r') :
    ∃ U_prior : Matrix (Fin n) (Fin r') ℝ, IsPrincipalAlignedBasis r U U_tilde U_prior := by
  classical
  let S : U →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (U.sinThetaEmbedding U_tilde).toLinearMap
  have hS_sv : S.singularValues = U.principalSines U_tilde :=
    Submodule.singularValues_sinThetaEmbedding U U_tilde
  let bU : OrthonormalBasis (Fin r) ℝ U := S.rightSingularBasis.reindex (finCongr hU)
  let u : Fin r → EuclideanSpace ℝ (Fin n) := fun i ↦ (bU i : EuclideanSpace ℝ (Fin n))
  let U_true : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun l i ↦ (u i).ofLp l
  let θ : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
  let p : Fin r → U_tilde := fun i ↦
    ⟨U_tilde.starProjection (u i), U_tilde.starProjection_apply_mem (u i)⟩
  have hp_inner : ∀ i m : Fin r,
      ⟪p i, p m⟫_ℝ = if i = m then Real.cos (θ i) ^ 2 else 0 := by
    intro i m
    let i₀ : Fin (Module.finrank ℝ U) := (finCongr hU).symm i
    let m₀ : Fin (Module.finrank ℝ U) := (finCongr hU).symm m
    have hbU_i : bU i = S.rightSingularBasis i₀ := by simp [bU, i₀]
    have hbU_m : bU m = S.rightSingularBasis m₀ := by simp [bU, m₀]
    have hSu_i : U_tildeᗮ.starProjection (u i) = S (S.rightSingularBasis i₀) := by
      rw [← hbU_i]
      exact (Submodule.sinThetaEmbedding_apply U U_tilde (bU i)).symm
    have hSu_m : U_tildeᗮ.starProjection (u m) = S (S.rightSingularBasis m₀) := by
      rw [← hbU_m]
      exact (Submodule.sinThetaEmbedding_apply U U_tilde (bU m)).symm
    have hsplit_i := (starProjection_add_orthogonal_apply U_tilde (u i)).symm
    have hsplit_m := (starProjection_add_orthogonal_apply U_tilde (u m)).symm
    have horth1 : ⟪U_tilde.starProjection (u i), U_tildeᗮ.starProjection (u m)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (U_tilde.starProjection_apply_mem _)
        (U_tildeᗮ.starProjection_apply_mem _)
    have horth2 : ⟪U_tildeᗮ.starProjection (u i), U_tilde.starProjection (u m)⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (U_tilde.starProjection_apply_mem _)
        (U_tildeᗮ.starProjection_apply_mem _)
    have huu : ⟪u i, u m⟫_ℝ = if i = m then 1 else 0 := bU.inner_eq_ite i m
    have hSS : ⟪S (S.rightSingularBasis i₀), S (S.rightSingularBasis m₀)⟫_ℝ =
        S.singularValues i₀ ^ 2 * (if i = m then 1 else 0) := by
      rw [LinearMap.inner_apply_rightSingularBasis, S.rightSingularBasis.inner_eq_ite]
      have him : (i₀ = m₀) ↔ (i = m) := (finCongr hU).symm.injective.eq_iff
      simp [him]
    have hsv_eq : S.singularValues i₀ = Real.sin (θ i) := by
      have hi₀ : (i₀ : ℕ) = i.1 := rfl
      rw [hi₀, hS_sv, ← Submodule.sin_principalAngles]
    have hpyth : ⟪u i, u m⟫_ℝ =
        ⟪p i, p m⟫_ℝ + ⟪S (S.rightSingularBasis i₀), S (S.rightSingularBasis m₀)⟫_ℝ := by
      have h1 : ⟪(p i : EuclideanSpace ℝ (Fin n)), (p m : EuclideanSpace ℝ (Fin n))⟫_ℝ =
          ⟪p i, p m⟫_ℝ := rfl
      conv_lhs => rw [hsplit_i, hsplit_m]
      rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2, hSu_i, hSu_m, ← h1]
      ring
    rw [huu, hSS, hsv_eq] at hpyth
    by_cases him : i = m
    · subst him
      simp only [↓reduceIte] at hpyth ⊢
      linarith [Real.cos_sq_add_sin_sq (θ i)]
    · simp only [him, ↓reduceIte, mul_zero] at hpyth ⊢
      linarith
  let s : Set (Fin r') := {j : Fin r' | ∃ hj : j.1 < r, Real.cos (θ ⟨j.1, hj⟩) ≠ 0}
  let v : Fin r' → U_tilde := fun j ↦
    if hj : j.1 < r then (Real.cos (θ ⟨j.1, hj⟩))⁻¹ • p ⟨j.1, hj⟩ else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j₁, hj₁, hcos₁⟩ ⟨j₂, hj₂, hcos₂⟩
    simp only [Set.domRestrict_apply, v, hj₁, hj₂, ↓reduceDIte, Subtype.mk.injEq, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hp_inner, Fin.ext_iff]
    by_cases h12 : j₁.1 = j₂.1
    · have hj_eq : j₁ = j₂ := Fin.ext h12
      subst hj_eq
      simp only [↓reduceIte]
      field_simp [hcos₁]
    · simp [h12]
  have hcard : Module.finrank ℝ U_tilde = Fintype.card (Fin r') := by simp [hUt]
  obtain ⟨bUt, hbUt⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let U_prior : Matrix (Fin n) (Fin r') ℝ :=
    Matrix.of fun l j ↦ (bUt j : EuclideanSpace ℝ (Fin n)).ofLp l
  refine ⟨U_prior, ?_⟩
  rw [isPrincipalAlignedBasis_def]
  refine ⟨hr, matrix_of_orthonormalBasis_isOrthonormalCols bUt,
    colSubspace_matrix_of_orthonormalBasis bUt, U_true,
    matrix_of_orthonormalBasis_isOrthonormalCols bU,
    colSubspace_matrix_of_orthonormalBasis bU, fun i j ↦ ?_⟩
  rw [← inner_cols_eq_transpose_mul_apply]
  have hcol_u : (WithLp.toLp 2 fun l ↦ U_true l i) = u i := by
    ext l
    simp [U_true]
  have hcol_up : (WithLp.toLp 2 fun l ↦ U_prior l j) = (bUt j : EuclideanSpace ℝ (Fin n)) := by
    ext l
    simp [U_prior]
  rw [hcol_u, hcol_up]
  have hproj : ⟪u i, (bUt j : EuclideanSpace ℝ (Fin n))⟫_ℝ = ⟪p i, bUt j⟫_ℝ := by
    have hsplit := (starProjection_add_orthogonal_apply U_tilde (u i)).symm
    have horth : ⟪U_tildeᗮ.starProjection (u i), (bUt j : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (bUt j).2 (U_tildeᗮ.starProjection_apply_mem _)
    conv_lhs => rw [hsplit]
    rw [inner_add_left, horth, add_zero]
    rfl
  rw [hproj]
  by_cases hcos0 : Real.cos (θ i) = 0
  · have hp0 : p i = 0 := by
      have hsq : ‖p i‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hp_inner i i]
        simp [hcos0]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [hp0, inner_zero_left]
    change (0 : ℝ) = if i.1 = j.1 then Real.cos (θ i) else 0
    rw [hcos0, ite_self]
  · let i' : Fin r' := ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩
    have hi'_mem : i' ∈ s := ⟨i.2, hcos0⟩
    have hb_eq : bUt i' = (Real.cos (θ i))⁻¹ • p i := by
      simpa [v, i', i.2] using hbUt i' hi'_mem
    have hp_eq : p i = Real.cos (θ i) • bUt i' := by
      rw [hb_eq, smul_smul, mul_inv_cancel₀ hcos0, one_smul]
    rw [hp_eq, inner_smul_left, RCLike.conj_to_real, bUt.inner_eq_ite]
    have hij : (i' = j) ↔ (i.1 = j.1) := by simp [i', Fin.ext_iff]
    simp only [hij]
    change Real.cos (θ i) * (if i.1 = j.1 then 1 else 0) =
      if i.1 = j.1 then Real.cos (θ i) else 0
    split_ifs <;> ring

/-- **Lemma 1 for any aligned prior basis** (Appendix A-A, `multiweight_main.tex`, L549–570): given
any `U_prior` satisfying `IsPrincipalAlignedBasis r U U_tilde U_prior` and `r + r' ≤ n`, there
exists an orthogonal matrix `B : Matrix (Fin n) (Fin n) ℝ` whose first `r` columns span `U` and
with respect to which `U_prior = B * priorCoordMatrix n r r' θ`. -/
theorem exists_orthogonal_basis_of_isPrincipalAlignedBasis {n r r' : ℕ}
    {U U_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {U_prior : Matrix (Fin n) (Fin r') ℝ}
    (hAligned : IsPrincipalAlignedBasis r U U_tilde U_prior) (hrr' : r + r' ≤ n) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      Bᵀ * B = 1 ∧ B * Bᵀ = 1 ∧
      colSubspace (basisBlock1 r (by omega) B) = U ∧
      U_prior = B * priorCoordMatrix n r r' (fun i : Fin r ↦ U.principalAngles U_tilde i.1) := by
  classical
  rcases (isPrincipalAlignedBasis_def r U U_tilde U_prior).mp hAligned with
    ⟨hr, hUp_orth, _, U_true, hUt_orth, hUt_col, hGram⟩
  let θ : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
  let u : Fin r → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 fun l ↦ U_true l i
  let up : Fin r' → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun l ↦ U_prior l j
  have hu_inner : ∀ i m : Fin r, ⟪u i, u m⟫_ℝ = if i = m then 1 else 0 := by
    intro i m
    rw [inner_cols_eq_transpose_mul_apply, Matrix.isOrthonormalCols_iff.mp hUt_orth,
      Matrix.one_apply]
  have hup_inner : ∀ j₁ j₂ : Fin r', ⟪up j₁, up j₂⟫_ℝ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    rw [inner_cols_eq_transpose_mul_apply, Matrix.isOrthonormalCols_iff.mp hUp_orth,
      Matrix.one_apply]
  have hu_up : ∀ (i : Fin r) (j : Fin r'),
      ⟪u i, up j⟫_ℝ = if i.1 = j.1 then Real.cos (θ i) else 0 := by
    intro i j
    rw [inner_cols_eq_transpose_mul_apply, hGram]
  let w : Fin r → EuclideanSpace ℝ (Fin n) := fun i ↦
    Real.cos (θ i) • u i - up ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩
  have hu_w : ∀ m i : Fin r, ⟪u m, w i⟫_ℝ = 0 := by
    intro m i
    simp only [w, inner_sub_right, inner_smul_right, hu_inner, hu_up, Fin.ext_iff]
    by_cases hmi : m.1 = i.1
    · have hmeq : m = i := Fin.ext hmi
      subst hmeq
      simp
    · simp [hmi]
  have hw_w : ∀ i m : Fin r, ⟪w i, w m⟫_ℝ = if i = m then Real.sin (θ i) ^ 2 else 0 := by
    intro i m
    have hup_u : ⟪up ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩, u m⟫_ℝ =
        if m.1 = i.1 then Real.cos (θ m) else 0 := by
      rw [real_inner_comm, hu_up]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hu_inner, hu_up, hup_u, hup_inner, Fin.ext_iff]
    by_cases him : i.1 = m.1
    · have hieq : i = m := Fin.ext him
      subst hieq
      simp only [↓reduceIte]
      linear_combination -(Real.cos_sq_add_sin_sq (θ i))
    · have hmi : m.1 ≠ i.1 := Ne.symm him
      simp [him, hmi]
  let z : Fin (r' - r) → EuclideanSpace ℝ (Fin n) := fun k ↦ -up ⟨r + k.1, by omega⟩
  have hu_z : ∀ (m : Fin r) (k : Fin (r' - r)), ⟪u m, z k⟫_ℝ = 0 := by
    intro m k
    have hne : m.1 ≠ r + k.1 := by omega
    simp [z, hu_up, hne]
  have hw_z : ∀ (i : Fin r) (k : Fin (r' - r)), ⟪w i, z k⟫_ℝ = 0 := by
    intro i k
    have hne1 : i.1 ≠ r + k.1 := by omega
    have hne2 : (⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ : Fin r') ≠ ⟨r + k.1, by omega⟩ := by
      simp [Fin.ext_iff, hne1]
    simp [w, z, inner_sub_left, inner_smul_left, hu_up, hup_inner, hne1, hne2]
  have hz_z : ∀ k₁ k₂ : Fin (r' - r), ⟪z k₁, z k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    simp only [z, inner_neg_left, inner_neg_right, neg_neg, hup_inner, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  let s : Set (Fin n) :=
    {j : Fin n | j.1 < r ∨
      (∃ h : r ≤ j.1 ∧ j.1 < 2 * r, Real.sin (θ ⟨j.1 - r, by omega⟩) ≠ 0) ∨
      (2 * r ≤ j.1 ∧ j.1 < r + r')}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj1 : j.1 < r then u ⟨j.1, hj1⟩
    else if hj2 : j.1 < 2 * r then
      (Real.sin (θ ⟨j.1 - r, by omega⟩))⁻¹ • w ⟨j.1 - r, by omega⟩
    else if hj3 : j.1 < r + r' then z ⟨j.1 - 2 * r, by omega⟩
    else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j₁, hj₁_mem⟩ ⟨j₂, hj₂_mem⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    by_cases h1 : j₁.1 < r
    · have hv1 : v j₁ = u ⟨j₁.1, h1⟩ := by simp [v, h1]
      rw [hv1]
      by_cases h2 : j₂.1 < r
      · have hv2 : v j₂ = u ⟨j₂.1, h2⟩ := by simp [v, h2]
        rw [hv2, hu_inner]
        simp [Fin.ext_iff]
      · have hj12 : j₁ ≠ j₂ := fun heq ↦ h2 (heq ▸ h1)
        rw [(show (if j₁ = j₂ then (1 : ℝ) else 0) = 0 by simp [hj12])]
        by_cases h2' : j₂.1 < 2 * r
        · have hv2 : v j₂ = (Real.sin (θ ⟨j₂.1 - r, by omega⟩))⁻¹ • w ⟨j₂.1 - r, by omega⟩ := by
            simp [v, h2, h2']
          rw [hv2, inner_smul_right, hu_w, mul_zero]
        · have h2'' : j₂.1 < r + r' := by
            rcases hj₂_mem with ha | ⟨⟨_, hb⟩, _⟩ | ⟨_, hc⟩
            · exact absurd ha h2
            · exact absurd hb h2'
            · exact hc
          have hv2 : v j₂ = z ⟨j₂.1 - 2 * r, by omega⟩ := by simp [v, h2, h2', h2'']
          rw [hv2, hu_z]
    · by_cases h1' : j₁.1 < 2 * r
      · have hsin1 : Real.sin (θ ⟨j₁.1 - r, by omega⟩) ≠ 0 := by
          rcases hj₁_mem with ha | ⟨_, hs⟩ | ⟨hc, _⟩
          · exact absurd ha h1
          · exact hs
          · omega
        have hv1 : v j₁ = (Real.sin (θ ⟨j₁.1 - r, by omega⟩))⁻¹ • w ⟨j₁.1 - r, by omega⟩ := by
          simp [v, h1, h1']
        rw [hv1]
        by_cases h2 : j₂.1 < r
        · have hj12 : j₁ ≠ j₂ := fun heq ↦ h1 (heq ▸ h2)
          have hv2 : v j₂ = u ⟨j₂.1, h2⟩ := by simp [v, h2]
          rw [hv2, (show (if j₁ = j₂ then (1 : ℝ) else 0) = 0 by simp [hj12]),
            inner_smul_left, RCLike.conj_to_real, real_inner_comm, hu_w, mul_zero]
        · by_cases h2' : j₂.1 < 2 * r
          · have hv2 : v j₂ = (Real.sin (θ ⟨j₂.1 - r, by omega⟩))⁻¹ • w ⟨j₂.1 - r, by omega⟩ := by
              simp [v, h2, h2']
            rw [hv2, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hw_w]
            by_cases hj12 : j₁ = j₂
            · subst hj12
              simp only [↓reduceIte]
              field_simp [hsin1]
            · have hk_ne : (⟨j₁.1 - r, by omega⟩ : Fin r) ≠ ⟨j₂.1 - r, by omega⟩ := by
                intro hk
                have hkv := congr_arg Fin.val hk
                dsimp at hkv
                exact hj12 (Fin.ext (by omega))
              simp [hj12, hk_ne]
          · have hj12 : j₁ ≠ j₂ := fun heq ↦ h2' (heq ▸ h1')
            have h2'' : j₂.1 < r + r' := by
              rcases hj₂_mem with ha | ⟨⟨_, hb⟩, _⟩ | ⟨_, hc⟩
              · exact absurd ha h2
              · exact absurd hb h2'
              · exact hc
            have hv2 : v j₂ = z ⟨j₂.1 - 2 * r, by omega⟩ := by simp [v, h2, h2', h2'']
            rw [hv2, (show (if j₁ = j₂ then (1 : ℝ) else 0) = 0 by simp [hj12]),
              inner_smul_left, RCLike.conj_to_real, hw_z, mul_zero]
      · have h1'' : 2 * r ≤ j₁.1 ∧ j₁.1 < r + r' := by
          rcases hj₁_mem with ha | ⟨⟨_, hb⟩, _⟩ | hc
          · exact absurd ha h1
          · exact absurd hb h1'
          · exact hc
        have hv1 : v j₁ = z ⟨j₁.1 - 2 * r, by omega⟩ := by simp [v, h1, h1', h1''.2]
        rw [hv1]
        by_cases h2 : j₂.1 < r
        · have hj12 : j₁ ≠ j₂ := fun heq ↦ h1 (heq ▸ h2)
          have hv2 : v j₂ = u ⟨j₂.1, h2⟩ := by simp [v, h2]
          rw [hv2, (show (if j₁ = j₂ then (1 : ℝ) else 0) = 0 by simp [hj12]),
            real_inner_comm, hu_z]
        · by_cases h2' : j₂.1 < 2 * r
          · have hj12 : j₁ ≠ j₂ := fun heq ↦ h1' (heq ▸ h2')
            have hv2 : v j₂ = (Real.sin (θ ⟨j₂.1 - r, by omega⟩))⁻¹ • w ⟨j₂.1 - r, by omega⟩ := by
              simp [v, h2, h2']
            rw [hv2, (show (if j₁ = j₂ then (1 : ℝ) else 0) = 0 by simp [hj12]),
              inner_smul_right, real_inner_comm, hw_z, mul_zero]
          · have h2'' : j₂.1 < r + r' := by
              rcases hj₂_mem with ha | ⟨⟨_, hb⟩, _⟩ | ⟨_, hc⟩
              · exact absurd ha h2
              · exact absurd hb h2'
              · exact hc
            have hv2 : v j₂ = z ⟨j₂.1 - 2 * r, by omega⟩ := by simp [v, h2, h2', h2'']
            rw [hv2, hz_z]
            by_cases hj12 : j₁ = j₂
            · subst hj12
              simp
            · have hk_ne :
                  (⟨j₁.1 - 2 * r, by omega⟩ : Fin (r' - r)) ≠ ⟨j₂.1 - 2 * r, by omega⟩ := by
                intro hk
                have hkv := congr_arg Fin.val hk
                dsimp at hkv
                exact hj12 (Fin.ext (by omega))
              simp [hj12, hk_ne]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun l j ↦ (b j).ofLp l
  have hBtB : Bᵀ * B = 1 := by
    ext j₁ j₂
    have h := b.inner_eq_ite j₁ j₂
    rw [PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [B, RCLike.inner_apply, mul_comm]
  have hBBt : B * Bᵀ = 1 := mul_eq_one_comm.mp hBtB
  have hB1 : basisBlock1 r (by omega) B = U_true := by
    ext l k
    have hk_mem : (⟨k.1, by omega⟩ : Fin n) ∈ s := Or.inl k.2
    have hbk := hb ⟨k.1, by omega⟩ hk_mem
    simp [basisBlock1_apply, B, hbk, v, k.2, u]
  refine ⟨B, hBtB, hBBt, by rw [hB1, hUt_col], ?_⟩
  ext l j
  rw [Matrix.mul_apply]
  by_cases hj : j.1 < r
  · let i : Fin r := ⟨j.1, hj⟩
    let k₁ : Fin n := ⟨j.1, by omega⟩
    let k₂ : Fin n := ⟨r + j.1, by omega⟩
    have hne : k₁ ≠ k₂ := by
      intro h
      have hv := congr_arg Fin.val h
      dsimp [k₁, k₂] at hv
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase k₁).erase k₂,
        B l x * priorCoordMatrix n r r' θ x j = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rcases Finset.mem_erase.mp hx with ⟨hx2, hx1⟩
      rcases Finset.mem_erase.mp hx1 with ⟨hx1, _⟩
      have h1 : x.1 ≠ j.1 := fun h ↦ hx1 (Fin.ext h)
      have h2 : x.1 ≠ r + j.1 := fun h ↦ hx2 (Fin.ext h)
      simp [priorCoordMatrix_apply, hj, h1, h2]
    rw [hrest, add_zero]
    have hk₁_mem : k₁ ∈ s := Or.inl hj
    have hbk₁ : b k₁ = u i := by simpa [v, k₁, hj, i] using hb k₁ hk₁_mem
    have h12 : ¬ (r + j.1 = j.1) := by omega
    simp only [priorCoordMatrix_apply, hj, ↓reduceDIte, k₁, k₂, ↓reduceIte, h12]
    change U_prior l j =
      (b k₁).ofLp l * Real.cos (θ i) + (b k₂).ofLp l * (-Real.sin (θ i))
    rw [hbk₁]
    by_cases hsin0 : Real.sin (θ i) = 0
    · have hw0 : w i = 0 := by
        have hsq : ‖w i‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, hw_w i i]
          simp [hsin0]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hup_eq : up j = Real.cos (θ i) • u i := by
        have hsub := sub_eq_zero.mp hw0
        simpa [w, i] using hsub.symm
      have hup_l := congr_fun (congr_arg WithLp.ofLp hup_eq) l
      simp only [up, u, PiLp.smul_apply, smul_eq_mul] at hup_l ⊢
      rw [hsin0, hup_l]
      ring
    · have hk₂_mem : k₂ ∈ s := by
        refine Or.inr (Or.inl ⟨?_, by simpa [k₂, i] using hsin0⟩)
        dsimp [k₂]
        omega
      have hbk₂ : b k₂ = (Real.sin (θ i))⁻¹ • w i := by
        have h1 : ¬ (r + j.1 < r) := by omega
        have h2 : r + j.1 < 2 * r := by omega
        have h3 : (⟨r + j.1 - r, by omega⟩ : Fin r) = i := by ext; simp [i]
        simpa [v, k₂, h1, h2, h3] using hb k₂ hk₂_mem
      have hwl : (w i).ofLp l = Real.cos (θ i) * U_true l i - U_prior l j := rfl
      have hul : (u i).ofLp l = U_true l i := rfl
      rw [hbk₂, PiLp.smul_apply, smul_eq_mul, hwl, hul]
      field_simp [hsin0]
      ring
  · let k₃ : Fin n := ⟨r + j.1, by omega⟩
    rw [Finset.sum_eq_single k₃]
    · have hk₃_mem : k₃ ∈ s := by
        refine Or.inr (Or.inr ?_)
        dsimp [k₃]
        omega
      have hbk₃ : b k₃ = z ⟨j.1 - r, by omega⟩ := by
        have h1 : ¬ (r + j.1 < r) := by omega
        have h2 : ¬ (r + j.1 < 2 * r) := by omega
        have h3 : r + j.1 < r + r' := by omega
        have h4 : (⟨r + j.1 - 2 * r, by omega⟩ : Fin (r' - r)) = ⟨j.1 - r, by omega⟩ := by
          ext; dsimp; omega
        simpa [v, k₃, h1, h2, h3, h4] using hb k₃ hk₃_mem
      have hup_idx : (⟨r + (j.1 - r), by omega⟩ : Fin r') = j := by ext; dsimp; omega
      simp only [priorCoordMatrix_apply, hj, ↓reduceDIte, k₃, ↓reduceIte]
      change U_prior l j = (b k₃).ofLp l * (-1)
      rw [hbk₃]
      simp [z, up, hup_idx]
    · intro x _ hx
      have hx_ne : x.1 ≠ r + j.1 := fun h ↦ hx (Fin.ext h)
      simp [priorCoordMatrix_apply, hj, hx_ne]
    · intro h
      exact absurd (Finset.mem_univ k₃) h

/-- **Subspace form of Lemma 1** (Appendix A-A, `multiweight_main.tex`, L549–570): for any
subspaces `U` of dimension `r` and `U_tilde` of dimension `r'` in `\mathbb{R}^n` with `r ≤ r'` and
`r + r' ≤ n`, there exist a principal-aligned basis `U_prior` of `U_tilde` and an orthogonal matrix
`B` whose first `r` columns span `U` and satisfy `U_prior = B * priorCoordMatrix n r r' θ`. -/
theorem exists_principalBasis_of_subspaces {n r r' : ℕ}
    (U U_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hU : Module.finrank ℝ U = r) (hUt : Module.finrank ℝ U_tilde = r')
    (hr : r ≤ r') (hrr' : r + r' ≤ n) :
    ∃ (U_prior : Matrix (Fin n) (Fin r') ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      IsPrincipalAlignedBasis r U U_tilde U_prior ∧
      Bᵀ * B = 1 ∧ B * Bᵀ = 1 ∧
      colSubspace (basisBlock1 r (by omega) B) = U ∧
      colSubspace U_prior = U_tilde ∧
      U_prior = B * priorCoordMatrix n r r' (fun i : Fin r ↦ U.principalAngles U_tilde i.1) := by
  obtain ⟨U_prior, hAligned⟩ := exists_isPrincipalAlignedBasis U U_tilde hU hUt hr
  obtain ⟨B, hBtB, hBBt, hB1, hEq⟩ :=
    exists_orthogonal_basis_of_isPrincipalAlignedBasis hAligned hrr'
  have hUp_col : colSubspace U_prior = U_tilde :=
    ((isPrincipalAlignedBasis_def r U U_tilde U_prior).mp hAligned).2.2.1
  exact ⟨U_prior, B, hAligned, hBtB, hBBt, hB1, hUp_col, hEq⟩

/-- **Matrix form of Lemma 1** (Appendix A-A, Eq. (25), `multiweight_main.tex`, L549–570,
repairing L552 `\widetilde{\mathcal{U}}_{r'} = \mathrm{span}(V_r)` to
`\mathcal{V}_r = \mathrm{span}(V_r)` and adding `r + r' ≤ n`): for a rank-`r` matrix `X_r` and
`r'`-dimensional prior subspaces `U_tilde` and `V_tilde` with `r ≤ r'` and `r + r' ≤ n`, there
exist principal-aligned orthonormal bases `U_prior, V_prior` and orthogonal `B_L, B_R` realizing
both column and row block decompositions simultaneously. -/
theorem exists_principalBasis_pair_of_matrix {n r r' : ℕ}
    (X_r : Matrix (Fin n) (Fin n) ℝ) (hXr : X_r.rank = r)
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r') (hVt : Module.finrank ℝ V_tilde = r')
    (hr : r ≤ r') (hrr' : r + r' ≤ n) :
    ∃ (U_prior V_prior : Matrix (Fin n) (Fin r') ℝ) (B_L B_R : Matrix (Fin n) (Fin n) ℝ),
      IsPrincipalAlignedBasis r (colSubspace X_r) U_tilde U_prior ∧
      IsPrincipalAlignedBasis r (rowSubspace X_r) V_tilde V_prior ∧
      B_Lᵀ * B_L = 1 ∧ B_L * B_Lᵀ = 1 ∧
      B_Rᵀ * B_R = 1 ∧ B_R * B_Rᵀ = 1 ∧
      colSubspace (basisBlock1 r (by omega) B_L) = colSubspace X_r ∧
      colSubspace (basisBlock1 r (by omega) B_R) = rowSubspace X_r ∧
      colSubspace U_prior = U_tilde ∧ colSubspace V_prior = V_tilde ∧
      U_prior = B_L * priorCoordMatrix n r r'
        (fun i : Fin r ↦ (colSubspace X_r).principalAngles U_tilde i.1) ∧
      V_prior = B_R * priorCoordMatrix n r r'
        (fun i : Fin r ↦ (rowSubspace X_r).principalAngles V_tilde i.1) := by
  have hcol : Module.finrank ℝ (colSubspace X_r) = r := by rw [finrank_colSubspace, hXr]
  have hrow : Module.finrank ℝ (rowSubspace X_r) = r := by rw [finrank_rowSubspace, hXr]
  obtain ⟨U_prior, B_L, hAU, hBL1, hBL2, hU1, hU2, hU3⟩ :=
    exists_principalBasis_of_subspaces (colSubspace X_r) U_tilde hcol hUt hr hrr'
  obtain ⟨V_prior, B_R, hAV, hBR1, hBR2, hV1, hV2, hV3⟩ :=
    exists_principalBasis_of_subspaces (rowSubspace X_r) V_tilde hrow hVt hr hrr'
  exact ⟨U_prior, V_prior, B_L, B_R, hAU, hAV, hBL1, hBL2, hBR1, hBR2,
    hU1, hV1, hU2, hV2, hU3, hV3⟩

private lemma card_le_of_isOrthonormalCols {n m : ℕ} {U : Matrix (Fin n) (Fin m) ℝ}
    (hU : U.IsOrthonormalCols) : m ≤ n := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hinj : Function.Injective U.mulVecLin := by
    intro x y hxy
    have hxy' : U *ᵥ x = U *ᵥ y := hxy
    have h1 : (Uᵀ * U) *ᵥ x = (Uᵀ * U) *ᵥ y := by
      simp only [← Matrix.mulVec_mulVec, hxy']
    simpa only [hUtU, Matrix.one_mulVec] using h1
  have hfr := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hfr

/-- **Dimension sharpness counterexample for Lemma 1** (Appendix A-A, Eq. (25)): when `n = 3` and
`r = r' = 2` (`r ≤ r'`, `r ≤ n`, `r' ≤ n`, while `r + r' = 4 > 3`), there do not exist two blocks
`U_r, U'_{1,r} : Matrix (Fin 3) (Fin 2) ℝ` with mutually orthonormal columns in `\mathbb{R}^3`. -/
theorem not_exists_four_block_orthogonal_fin_three :
    ¬ ∃ U_r U_prime : Matrix (Fin 3) (Fin 2) ℝ,
      (Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
        if hj : j.1 < 2 then U_r i ⟨j.1, hj⟩
        else U_prime i ⟨j.1 - 2, by omega⟩).IsOrthonormalCols := by
  rintro ⟨U_r, U_prime, horth⟩
  have hle := card_le_of_isOrthonormalCols horth
  omega

end PrincipalBasis

end Papers.arxiv_2005_10878

end
