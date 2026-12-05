module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Menzen, Manon Kok, Kim Batselier,
   "Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation",
   arXiv:2012.11228, https://arxiv.org/abs/2012.11228, DOI: https://doi.org/10.1137/20m1386414.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_11228.Defs

/-!
# Tensor Preliminaries, Multilinear ALS Design Matrices, and Mixed-Canonical Norm Concentration

Formalization of the multilinear least-squares residual setup `(1.2)`–`(1.3)` of Section 1
(`1_Introduction.tex`) and the CP, Tucker, and Tensor-Train multilinear design matrices, core
orthogonality, and site-`n`-mixed-canonical Frobenius norm concentration of Section 2
(`2_Preliminaries.tex`, lines 1–178) of Clara Menzen, Manon Kok, and Kim Batselier, *Alternating
Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation* (`arXiv:2012.11228`).

## Main declarations

* **Vectorization–Kronecker and mode-unfolding bridges (`def:modenunf`, `eq:optproblem`,
  `eq:mingn`)**: `vec_mul_mul_transpose_eq_kronecker_mulVec`, `vec_mul_eq_one_kronecker_mulVec`,
  `vec_mul_transpose_eq_kronecker_one_mulVec`, `modeUnfoldPermMatrix_mulVec_modeUnfold_vec`,
  `isOrthonormalCols_modeUnfoldPermMatrix`, `frobeniusNorm_sub_eq_norm_sub_mulVec`,
  `frobeniusNorm_sub_eq_norm_sub_perm_mulVec`.
* **CP & Tucker multilinear design matrices (`def:cpd`, `eq:U_cp`, `def:tucker`, `eq:U_tucker`)**:
  `CPDecomposition.isCPDecomp`, `CPDecomposition.exists_cpDecomposition_of_isCPDecomp`,
  `CPDecomposition.modeUnfold_eval_eq`, `CPDecomposition.modeUnfold_eval_vec_eq_envMatrix_mulVec`,
  `CPDecomposition.eval_eq_perm_envMatrix_mulVec`, `CPDecomposition.eval_absorbWeights`,
  `CPDecomposition.eval_normalizeFactorCols`, `modeUnfold_tuckerEval_vec_eq_tuckerEnvMatrix_mulVec`,
  `tuckerEval_eq_perm_tuckerEnvMatrix_mulVec`, `tuckerEval_eq_modeKronOp_mulVec`.
* **TT multilinear design matrix, site-`n`-mixed-canonical orthonormality, and Frobenius norm
  concentration (`def:tt`, `eq:multilin`, `fig_lr_unf`)**: `coreLeftMat_vec_eq_comp_coreVec`,
  `coreRightMat_vec_eq_comp_coreVec`, `coreFrobeniusNorm_eq_norm_coreVec`,
  `eval_comp_ttSiteSplitEquiv_eq_ttEnvMatrix_mulVec`, `eval_eq_ttEnvMatrixFull_mulVec`,
  `isOrthonormalCols_ttLeftEnvMat`, `isOrthonormalCols_ttRightEnvMat`,
  `isOrthonormalCols_ttEnvMatrix`, `isOrthonormalCols_ttEnvMatrixFull`,
  `frobeniusNorm_eval_eq_coreFrobeniusNorm`, plus `Fin 2` separation witnesses.

## Source correspondence

* `1_Introduction.tex` (`arXiv:2012.11228`):
  , .
* `2_Preliminaries.tex` (`arXiv:2012.11228`):
  , , , ,
  , , , ,
  , and site-`n`-mixed-canonical Frobenius norm concentration (lines 142–168).

## Formalization Notes

None.
-/

public section

open Matrix TensorTrain
open scoped Kronecker Matrix

namespace Papers.arxiv_2012_11228

/-! ### 1. Vectorization–Kronecker, mode-unfolding, and least-squares bridges -/

section VecKroneckerBridges
variable {i k p q R : Type*} [Fintype p] [Fintype q] [CommSemiring R]

/-- Fundamental matrix-vectorization Kronecker identity: `(B * X * Aᵀ).vec = (A ⊗ₖ B) *ᵥ X.vec`. -/
theorem vec_mul_mul_transpose_eq_kronecker_mulVec (B : Matrix k p R) (X : Matrix p q R)
    (A : Matrix i q R) : (B * X * Aᵀ).vec = (A ⊗ₖ B) *ᵥ X.vec :=
  (Matrix.kronecker_mulVec_vec B X A).symm

/-- Left-multiplication specialization: `(B * X).vec = (1 ⊗ₖ B) *ᵥ X.vec`. -/
theorem vec_mul_eq_one_kronecker_mulVec [DecidableEq q] (B : Matrix k p R) (X : Matrix p q R) :
    (B * X).vec = ((1 : Matrix q q R) ⊗ₖ B) *ᵥ X.vec := by
  simpa [transpose_one, Matrix.mul_one] using
    vec_mul_mul_transpose_eq_kronecker_mulVec B X (1 : Matrix q q R)

/-- Right-transpose-multiplication specialization: `(X * Aᵀ).vec = (A ⊗ₖ 1) *ᵥ X.vec`. -/
theorem vec_mul_transpose_eq_kronecker_one_mulVec [DecidableEq p] (X : Matrix p q R)
    (A : Matrix i q R) : (X * Aᵀ).vec = (A ⊗ₖ (1 : Matrix p p R)) *ᵥ X.vec := by
  simpa [Matrix.one_mul] using vec_mul_mul_transpose_eq_kronecker_mulVec (1 : Matrix p p R) X A

end VecKroneckerBridges

section ModeUnfoldPermProps
variable {d : ℕ}

/-- Multiplying by `modeUnfoldPermMatrix` reindexes along `(modeUnfoldVecEquiv I n).symm`. -/
theorem modeUnfoldPermMatrix_mulVec {I : Fin d → ℕ} {R : Type*} [Semiring R] (n : Fin d)
    (v : (((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) → R) :
    modeUnfoldPermMatrix I n R *ᵥ v = v ∘ (modeUnfoldVecEquiv I n).symm := by
  ext idx; simp only [mulVec, dotProduct, modeUnfoldPermMatrix_apply, Function.comp_apply]
  rw [Finset.sum_eq_single ((modeUnfoldVecEquiv I n).symm idx)]
  · rw [Equiv.apply_symm_apply, ite_eq_left rfl, one_mul]
  · intro p _ hp
    rw [ite_eq_right (fun h ↦ hp ((modeUnfoldVecEquiv I n).injective
      (h.trans (Equiv.apply_symm_apply _ _).symm))), zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Applying `modeUnfoldPermMatrix` to `(Matrix.modeUnfold n Y).vec` recovers `Y`. -/
@[simp] theorem modeUnfoldPermMatrix_mulVec_modeUnfold_vec {I : Fin d → ℕ} {R : Type*}
    [Semiring R] (n : Fin d) (Y : ((j : Fin d) → Fin (I j)) → R) :
    modeUnfoldPermMatrix I n R *ᵥ (modeUnfold n Y).vec = Y := by
  rw [modeUnfoldPermMatrix_mulVec]; ext idx
  rw [Function.comp_apply, modeUnfold_vec_apply, Equiv.apply_symm_apply]

/-- `modeUnfoldPermMatrix` has orthonormal columns (`Pᵀ * P = 1`). -/
theorem transpose_modeUnfoldPermMatrix_mul_self (I : Fin d → ℕ) (n : Fin d) (R : Type*)
    [Semiring R] : (modeUnfoldPermMatrix I n R)ᵀ * modeUnfoldPermMatrix I n R = 1 := by
  ext p q
  simp only [Matrix.mul_apply, transpose_apply, modeUnfoldPermMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (modeUnfoldVecEquiv I n p)]
  · simp [eq_comm]
  · intro idx _ hidx; simp [Ne.symm hidx]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- `modeUnfoldPermMatrix` has orthonormal rows (`P * Pᵀ = 1`). -/
theorem modeUnfoldPermMatrix_mul_transpose_self (I : Fin d → ℕ) (n : Fin d) (R : Type*)
    [Semiring R] : modeUnfoldPermMatrix I n R * (modeUnfoldPermMatrix I n R)ᵀ = 1 := by
  ext idx₁ idx₂
  simp only [Matrix.mul_apply, transpose_apply, modeUnfoldPermMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((modeUnfoldVecEquiv I n).symm idx₁)]
  · rw [Equiv.apply_symm_apply, ite_eq_left rfl, one_mul]
  · intro p _ hp
    rw [ite_eq_right (fun h ↦ hp ((modeUnfoldVecEquiv I n).injective
      (h.trans (Equiv.apply_symm_apply _ _).symm))), zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- `modeUnfoldPermMatrix` satisfies `Matrix.IsOrthonormalCols`. -/
theorem isOrthonormalCols_modeUnfoldPermMatrix (I : Fin d → ℕ) (n : Fin d) (R : Type*)
    [Semiring R] : (modeUnfoldPermMatrix I n R).IsOrthonormalCols :=
  isOrthonormalCols_iff.mpr (transpose_modeUnfoldPermMatrix_mul_self I n R)

/-- Real Frobenius residual equivalence `‖Y - G‖_F = ‖Y - U *ᵥ g‖₂` whenever `G = U *ᵥ g`. -/
theorem frobeniusNorm_sub_eq_norm_sub_mulVec {I : Fin d → ℕ} {κ : Type*} [Fintype κ]
    (Y G : ((j : Fin d) → Fin (I j)) → ℝ)
    (U : Matrix ((j : Fin d) → Fin (I j)) κ ℝ) (g : κ → ℝ) (hG : G = U *ᵥ g) :
    frobeniusNorm (Y - G) = ‖tensorEuclideanEquiv (Y - U *ᵥ g)‖ := by
  rw [hG, frobeniusNorm_eq_norm]

/-- Mode-unfolded Frobenius residual equivalence: if `(modeUnfold n G).vec = U *ᵥ g`, then
`‖Y - G‖_F = ‖(modeUnfold n Y).vec - U *ᵥ g‖₂` (`eq:optproblem`, `eq:mingn`). -/
theorem frobeniusNorm_sub_eq_norm_sub_perm_mulVec {I : Fin d → ℕ} {κ : Type*} [Fintype κ]
    (n : Fin d) (Y G : ((j : Fin d) → Fin (I j)) → ℝ)
    (U : Matrix (((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) κ ℝ) (g : κ → ℝ)
    (hG : (modeUnfold n G).vec = U *ᵥ g) :
    frobeniusNorm (Y - G) =
      ‖(EuclideanSpace.equiv _ ℝ).symm ((modeUnfold n Y).vec - U *ᵥ g)‖ := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_frobeniusNorm, frobeniusInner_def, PiLp.norm_sq_eq_of_L2,
    ← (modeUnfoldVecEquiv I n).sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hGp : G (modeUnfoldVecEquiv I n p) = (U *ᵥ g) p :=
    (modeUnfold_vec_apply n G p).symm.trans (congr_fun hG p)
  have hYp : (modeUnfold n Y).vec p = Y (modeUnfoldVecEquiv I n p) := modeUnfold_vec_apply n Y p
  simp only [Pi.sub_apply, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
    Real.norm_eq_abs, hGp, hYp, sq_abs]; rw [sq]

end ModeUnfoldPermProps

/-! ### 2. CP and Tucker multilinear design matrices -/

namespace CPDecomposition
section Semiring
variable {d R : ℕ} {I : Fin d → ℕ} {α : Type*} [CommSemiring α]

/-- Evaluation of a `CPDecomposition` as a weighted sum of rank-one outer products. -/
theorem eval_eq_sum_smul_outerProd (C : CPDecomposition d I R α) :
    C.eval = ∑ r : Fin R, C.weights r • outerProd (fun k i ↦ C.factors k i r) := by
  ext idx; simp [Finset.sum_apply, outerProd_apply]

/-- Every `CPDecomposition` of length `R` witnesses `Matrix.IsCPDecomp C.eval R`. -/
theorem isCPDecomp (C : CPDecomposition d I R α) : IsCPDecomp C.eval R :=
  ⟨C.weights, fun r k i ↦ C.factors k i r, C.eval_eq_sum_smul_outerProd⟩

/-- Construct a `CPDecomposition` from any `Matrix.IsCPDecomp A R` witness. -/
theorem exists_cpDecomposition_of_isCPDecomp {A : ((k : Fin d) → Fin (I k)) → α}
    (h : IsCPDecomp A R) : ∃ C : CPDecomposition d I R α, C.eval = A := by
  rcases h with ⟨c, u, rfl⟩
  exact ⟨⟨c, fun k ↦ Matrix.of fun i r ↦ u r k i⟩,
    by ext idx; simp [Finset.sum_apply, outerProd_apply]⟩

/-- Mode-`n` unfolding factorization of a CP decomposition. -/
theorem modeUnfold_eval_eq (C : CPDecomposition d I R α) (n : Fin d) :
    modeUnfold n C.eval =
      (C.factors n * diagonal C.weights) *
        (piKhatriRao (fun j : {j : Fin d // j ≠ n} ↦ C.factors j.1))ᵀ := by
  ext i rest; rw [modeUnfold_apply, eval_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_diagonal, transpose_apply, piKhatriRao_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
  simp only [↓reduceDIte]
  have hprod : (∏ j ∈ Finset.univ.erase n,
      C.factors j (if h : j = n then h ▸ i else rest ⟨j, h⟩) r) =
      ∏ j : {j : Fin d // j ≠ n}, C.factors j.1 (rest j) r :=
    (Finset.prod_subtype (Finset.univ.erase n)
      (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
      (fun j ↦ C.factors j (if h : j = n then h ▸ i else rest ⟨j, h⟩) r)).trans
      (Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj])
  rw [hprod]; ring

/-- Vectorized mode-`n` multilinear CP factorization (`eq:U_cp`). -/
theorem modeUnfold_eval_vec_eq_envMatrix_mulVec (C : CPDecomposition d I R α) (n : Fin d) :
    (modeUnfold n C.eval).vec = C.envMatrix n *ᵥ (C.factors n * diagonal C.weights).vec := by
  rw [C.modeUnfold_eval_eq n, vec_mul_transpose_eq_kronecker_one_mulVec, envMatrix_def]

/-- Unit-weight specialization when `C.weights = 1`. -/
theorem modeUnfold_eval_vec_eq_envMatrix_mulVec_of_weights_one
    (C : CPDecomposition d I R α) (n : Fin d) (hw : C.weights = 1) :
    (modeUnfold n C.eval).vec = C.envMatrix n *ᵥ (C.factors n).vec := by
  rw [C.modeUnfold_eval_vec_eq_envMatrix_mulVec n, hw]
  have h1 : (diagonal (1 : Fin R → α)) = 1 := diagonal_one; rw [h1, Matrix.mul_one]

/-- Ambient-ordered multilinear CP factorization with `modeUnfoldPermMatrix`. -/
theorem eval_eq_perm_envMatrix_mulVec (C : CPDecomposition d I R α) (n : Fin d) :
    C.eval =
      (modeUnfoldPermMatrix I n α * C.envMatrix n) *ᵥ (C.factors n * diagonal C.weights).vec := by
  rw [← mulVec_mulVec, ← C.modeUnfold_eval_vec_eq_envMatrix_mulVec n,
    modeUnfoldPermMatrix_mulVec_modeUnfold_vec]

/-- Absorbing the weights into mode `n` preserves `C.eval`. -/
theorem eval_absorbWeights (C : CPDecomposition d I R α) (n : Fin d) :
    (C.absorbWeights n).eval = C.eval := by
  ext idx; simp only [eval_apply, absorbWeights_weights, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
    absorbWeights_factors_same, mul_diagonal]
  have hrest : (∏ k ∈ Finset.univ.erase n, (C.absorbWeights n).factors k (idx k) r) =
      ∏ k ∈ Finset.univ.erase n, C.factors k (idx k) r :=
    Finset.prod_congr rfl fun k hk ↦ by rw [absorbWeights_factors_ne C (Finset.ne_of_mem_erase hk)]
  rw [hrest]; ring

end Semiring

section RealNormalization
variable {d R : ℕ} {I : Fin d → ℕ}

/-- Normalizing columns of factor `n` and moving column norms into `weights` preserves `C.eval`. -/
theorem eval_normalizeFactorCols (C : CPDecomposition d I R ℝ) (n : Fin d) :
    (C.normalizeFactorCols n).eval = C.eval := by
  ext idx; simp only [eval_apply, normalizeFactorCols_weights]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n),
    normalizeFactorCols_factors_same_apply]
  have hrest : (∏ k ∈ Finset.univ.erase n, (C.normalizeFactorCols n).factors k (idx k) r) =
      ∏ k ∈ Finset.univ.erase n, C.factors k (idx k) r :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [normalizeFactorCols_factors_ne C (Finset.ne_of_mem_erase hk)]
  rw [hrest]
  by_cases h0 : C.factorColNorm n r = 0
  · have hsum0 : ∑ i : Fin (I n), (C.factors n i r) ^ 2 = 0 := by
      rw [← C.sq_factorColNorm n r, h0]; norm_num
    have hsq0 : (C.factors n (idx n) r) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 (idx n) (Finset.mem_univ _)
    simp [h0, sq_eq_zero_iff.mp hsq0]
  · simp only [h0, ↓reduceIte]; field_simp [h0]

/-- Every column with nonzero norm becomes unit norm under `normalizeFactorCols`. -/
theorem factorColNorm_normalizeFactorCols_of_ne_zero (C : CPDecomposition d I R ℝ) (n : Fin d)
    {r : Fin R} (hr : C.factorColNorm n r ≠ 0) :
    (C.normalizeFactorCols n).factorColNorm n r = 1 := by
  rw [factorColNorm_def]
  have hsum : ∑ i : Fin (I n), ((C.normalizeFactorCols n).factors n i r) ^ 2 = 1 := by
    simp only [normalizeFactorCols_factors_same_apply, hr, ↓reduceIte, div_pow, ← Finset.sum_div,
      ← C.sq_factorColNorm n r]
    exact div_self (pow_ne_zero 2 hr)
  rw [hsum, Real.sqrt_one]

end RealNormalization
end CPDecomposition

section TuckerProps
variable {d : ℕ} {I R : Fin d → ℕ} {α : Type*} [CommSemiring α]

/-- Vectorized mode-`n` multilinear Tucker factorization (`eq:U_tucker`). -/
theorem modeUnfold_tuckerEval_vec_eq_tuckerEnvMatrix_mulVec
    (T : TuckerDecomp d I R α) (n : Fin d) :
    (modeUnfold n T.eval).vec = tuckerEnvMatrix T n *ᵥ (T.factors n).vec := by
  have htr : modeUnfold n T.core * (modeKronOp (fun j : {j : Fin d // j ≠ n} ↦ T.factors j.1))ᵀ =
      (modeKronOp (fun j : {j : Fin d // j ≠ n} ↦ T.factors j.1) * (modeUnfold n T.core)ᵀ)ᵀ := by
    rw [transpose_mul, transpose_transpose]
  rw [TuckerDecomp.eval_def, modeUnfold_multilinearContract, Matrix.mul_assoc, htr,
    vec_mul_transpose_eq_kronecker_one_mulVec, tuckerEnvMatrix_def]

/-- Ambient-ordered multilinear Tucker factorization with `modeUnfoldPermMatrix`. -/
theorem tuckerEval_eq_perm_tuckerEnvMatrix_mulVec (T : TuckerDecomp d I R α) (n : Fin d) :
    T.eval = (modeUnfoldPermMatrix I n α * tuckerEnvMatrix T n) *ᵥ (T.factors n).vec := by
  rw [← mulVec_mulVec, ← modeUnfold_tuckerEval_vec_eq_tuckerEnvMatrix_mulVec T n,
    modeUnfoldPermMatrix_mulVec_modeUnfold_vec]

/-- Core recomputation equation `T.eval = modeKronOp T.factors *ᵥ T.core`. -/
theorem tuckerEval_eq_modeKronOp_mulVec (T : TuckerDecomp d I R α) :
    T.eval = modeKronOp T.factors *ᵥ T.core := by rw [modeKronOp_mulVec, TuckerDecomp.eval_def]

end TuckerProps

/-! ### 3. TT core vectorization, multilinear design matrix, and site-`n`-mixed-canonical form -/

section CoreVecProps
variable {rL m rR : ℕ} {α : Type*}

/-- Exact compatibility between `(TensorTrain.coreLeftMat G).vec` and `coreVec G`. -/
@[grind =] theorem coreLeftMat_vec_eq_coreVec (G : Fin rL → Fin m → Fin rR → α)
    (β : Fin rR) (α_idx : Fin rL) (s : Fin m) :
    (coreLeftMat G).vec (β, α_idx, s) = coreVec G (β, s, α_idx) := by
  rw [Matrix.vec, coreLeftMat_apply, coreVec_apply]

theorem coreLeftMat_vec_eq_comp_coreVec (G : Fin rL → Fin m → Fin rR → α) :
    (coreLeftMat G).vec = coreVec G ∘ coreLeftVecEquiv rL m rR := by
  ext ⟨β, α_idx, s⟩; exact coreLeftMat_vec_eq_coreVec G β α_idx s

/-- Exact compatibility between `(TensorTrain.coreRightMat G).vec` and `coreVec G`. -/
@[grind =] theorem coreRightMat_vec_eq_coreVec (G : Fin rL → Fin m → Fin rR → α)
    (s : Fin m) (β : Fin rR) (α_idx : Fin rL) :
    (coreRightMat G).vec ((s, β), α_idx) = coreVec G (β, s, α_idx) := by
  rw [Matrix.vec, coreRightMat_apply, coreVec_apply]

theorem coreRightMat_vec_eq_comp_coreVec (G : Fin rL → Fin m → Fin rR → α) :
    (coreRightMat G).vec = coreVec G ∘ coreRightVecEquiv rL m rR := by
  ext ⟨⟨s, β⟩, α_idx⟩; exact coreRightMat_vec_eq_coreVec G s β α_idx

/-- Euclidean norm identification for `coreFrobeniusNorm` via `coreVec`. -/
theorem coreFrobeniusNorm_eq_norm_coreVec (G : Fin rL → Fin m → Fin rR → ℝ) :
    coreFrobeniusNorm G = ‖(EuclideanSpace.equiv _ ℝ).symm (coreVec G)‖ := by
  refine (sq_eq_sq₀ (coreFrobeniusNorm_nonneg G) (norm_nonneg _)).mp ?_
  rw [sq_coreFrobeniusNorm, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  calc ∑ α_idx : Fin rL, ∑ s : Fin m, ∑ β : Fin rR, (G α_idx s β) ^ 2
      = ∑ s : Fin m, ∑ α_idx : Fin rL, ∑ β : Fin rR, (G α_idx s β) ^ 2 := Finset.sum_comm
    _ = ∑ s : Fin m, ∑ β : Fin rR, ∑ α_idx : Fin rL, (G α_idx s β) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ β : Fin rR, ∑ s : Fin m, ∑ α_idx : Fin rL, (G α_idx s β) ^ 2 := Finset.sum_comm

end CoreVecProps

section TTMultilinearProps
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}

section EnvBridges
variable {α : Type*} [Semiring α]

theorem ttPrefixEnvMat_eq_prefixMat [NeZero (r 0)] (T : TTDecomposition d I r α)
    (k : ℕ) (hk : k ≤ d) (i : (q : Fin d) → Fin (I q))
    (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    ttPrefixEnvMat T k hk (fun q ↦ i q.1) β = T.prefixMat k hk i ⟨0, NeZero.pos (r 0)⟩ β := by
  induction k with
  | zero =>
    simp only [ttPrefixEnvMat_zero, TTDecomposition.prefixMat_zero, Matrix.one_apply,
      Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [ttPrefixEnvMat_succ, TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk) γ, TTDecomposition.slice_apply]

theorem ttSuffixEnvMat_eq_suffixMat [NeZero (r (Fin.last d))] (T : TTDecomposition d I r α)
    (k : ℕ) (hk : k ≤ d) (i : (q : Fin d) → Fin (I q))
    (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    ttSuffixEnvMat T k hk (fun q ↦ i q.1) β =
      T.suffixMat k hk i β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd; simp [ttSuffixEnvMat_last, TTDecomposition.suffixMat_last, Matrix.one_apply,
      Fin.ext_iff]
  | succ m ih =>
    have hlt : k < d := by omega
    rw [ttSuffixEnvMat_eq_sum T k hlt, T.suffixMat_eq_slice_mul k hlt i, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [TTDecomposition.slice_apply, ih (k + 1) hlt γ (by omega)]

theorem ttLeftEnvMat_eq_prefixMat [NeZero (r 0)] (T : TTDecomposition d I r α) (n : Fin d)
    (i : (q : Fin d) → Fin (I q)) (α_idx : Fin (r n.castSucc)) :
    ttLeftEnvMat T n (fun q ↦ i q.1) α_idx =
      T.prefixMat n.1 n.2.le i ⟨0, NeZero.pos (r 0)⟩ α_idx := by
  rw [ttLeftEnvMat_apply]
  exact ttPrefixEnvMat_eq_prefixMat T n.1 n.2.le i α_idx

theorem ttRightEnvMat_eq_suffixMat [NeZero (r (Fin.last d))] (T : TTDecomposition d I r α)
    (n : Fin d) (i : (q : Fin d) → Fin (I q)) (β : Fin (r n.succ)) :
    ttRightEnvMat T n (fun q ↦ i q.1) β =
      T.suffixMat (n.1 + 1) n.2 i β ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  rw [ttRightEnvMat_apply]
  exact ttSuffixEnvMat_eq_suffixMat T (n.1 + 1) n.2 i β

end EnvBridges

/-- Multilinear TT factorization in split site-`n` coordinates (`eq:multilin`). -/
theorem eval_comp_ttSiteSplitEquiv_eq_ttEnvMatrix_mulVec {R : Type*} [CommSemiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d I r R) (n : Fin d) :
    T.eval ∘ ttSiteSplitEquiv I n = ttEnvMatrix T n *ᵥ coreVec (T.cores n) := by
  ext ⟨hi, s, lo⟩; let i := ttSiteSplitEquiv I n (hi, s, lo)
  have hlo : (fun q : {q : Fin d // q < n} ↦ i q.1) = lo :=
    funext fun ⟨q, hq⟩ ↦ ttSiteSplitEquiv_apply_lt I n hi s lo hq
  have hs : i n = s := ttSiteSplitEquiv_apply_self I n hi s lo
  have hhi : (fun q : {q : Fin d // n < q} ↦ i q.1) = hi :=
    funext fun ⟨q, hq⟩ ↦ ttSiteSplitEquiv_apply_gt I n hi s lo hq
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, ttEnvMatrix_apply]
  rw [T.eval_eq_sum_prefix_slice_suffix n i, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun α_idx _ ↦ ?_
    have hL : T.prefixMat n.1 n.2.le i ⟨0, NeZero.pos (r 0)⟩ α_idx = ttLeftEnvMat T n lo α_idx := by
      rw [← hlo]; exact (ttLeftEnvMat_eq_prefixMat T n i α_idx).symm
    have hR : T.suffixMat (n.1 + 1) n.2 i β ⟨0, NeZero.pos (r (Fin.last d))⟩ =
        ttRightEnvMat T n hi β := by
      rw [← hhi]; exact (ttRightEnvMat_eq_suffixMat T n i β).symm
    have hc : T.cores n α_idx (i n) β = coreVec (T.cores n) (β, s, α_idx) := by
      rw [hs, coreVec_apply]
    calc _ = ttLeftEnvMat T n lo α_idx * coreVec (T.cores n) (β, s, α_idx) *
              ttRightEnvMat T n hi β :=
            congrArg₂ (· * ·) (congrArg₂ (· * ·) hL hc) hR
      _ = _ := by ring
  · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hs']
  · exact fun h ↦ False.elim (h (Finset.mem_univ s))

/-- Ambient multilinear TT factorization: `T.eval = ttEnvMatrixFull T n *ᵥ coreVec (T.cores n)`. -/
theorem eval_eq_ttEnvMatrixFull_mulVec {R : Type*} [CommSemiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d I r R) (n : Fin d) :
    T.eval = ttEnvMatrixFull T n *ᵥ coreVec (T.cores n) := by
  ext i
  have h := congr_fun (eval_comp_ttSiteSplitEquiv_eq_ttEnvMatrix_mulVec T n)
    ((ttSiteSplitEquiv I n).symm i)
  rw [Function.comp_apply, Equiv.apply_symm_apply] at h
  rw [h, ttEnvMatrixFull_def]
  rfl

private def prefixSplitEquiv (I : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d) :
    ((q : {q : Fin d // q.1 < k + 1}) → Fin (I q.1)) ≃
      (((q : {q : Fin d // q.1 < k}) → Fin (I q.1)) × Fin (I ⟨k, hk⟩)) where
  toFun u := (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩, u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
  invFun p q :=
    if h : q.1.1 < k then p.1 ⟨q.1, h⟩
    else Fin.cast (congrArg I (Fin.ext (by have hq := q.2; dsimp at hq ⊢; omega))) p.2
  left_inv u := funext fun ⟨q, hq⟩ ↦ by
    by_cases h : q.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hqk : q = ⟨k, hk⟩ := Fin.ext (by dsimp at hq h ⊢; omega); subst hqk; rfl
  right_inv p := Prod.ext (funext fun ⟨q, hq⟩ ↦ by simp [hq]) (by simp)

private def suffixSplitEquiv (I : Fin d → ℕ) (k : ℕ) (hk : k < d) :
    ((q : {q : Fin d // k ≤ q.1}) → Fin (I q.1)) ≃
      (Fin (I ⟨k, hk⟩) × ((q : {q : Fin d // k + 1 ≤ q.1}) → Fin (I q.1))) where
  toFun v := (v ⟨⟨k, hk⟩, le_rfl⟩, fun q ↦ v ⟨q.1, Nat.le_of_succ_le q.2⟩)
  invFun p q :=
    if h : k + 1 ≤ q.1.1 then p.2 ⟨q.1, h⟩
    else Fin.cast (congrArg I (Fin.ext (by have hq := q.2; dsimp at hq ⊢; omega))) p.1
  left_inv v := funext fun ⟨q, hq⟩ ↦ by
    by_cases h : k + 1 ≤ q.1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hqk : q = ⟨k, hk⟩ := Fin.ext (by dsimp at hq h ⊢; omega); subst hqk; rfl
  right_inv p := Prod.ext (by simp) (funext fun ⟨q, hq⟩ ↦ by simp [hq])

private lemma isOrthonormalCols_submatrix_left {m m' n R : Type*} [Fintype m] [Fintype m']
    [DecidableEq n] [Semiring R] {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) (e : m' ≃ m) :
    (Q.submatrix e id).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i j
  rw [Matrix.mul_apply, ← Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_apply]
  simpa [Matrix.transpose_apply, Matrix.submatrix_apply] using e.sum_comp fun k ↦ Q k i * Q k j

/-- If cores `< k` are left-orthogonal and `r 0 = 1`, `ttPrefixEnvMat T k hk` has orthonormal
columns. -/
theorem isOrthonormalCols_ttPrefixEnvMat {R : Type*} [CommSemiring R] [NeZero (r 0)]
    (T : TTDecomposition d I r R) (hr0 : r 0 = 1) (k : ℕ) (hk : k ≤ d)
    (hL : ∀ i : Fin d, i.1 < k → IsCoreLeftOrthogonal (T.cores i)) :
    (ttPrefixEnvMat T k hk).IsOrthonormalCols := by
  induction k with
  | zero =>
    rw [Matrix.isOrthonormalCols_iff]; ext β₁ β₂
    have h1 : β₁.1 = 0 := by have := β₁.2; have h0 : r ⟨0, Nat.lt_succ_of_le hk⟩ = 1 := hr0; omega
    have h2 : β₂.1 = 0 := by have := β₂.2; have h0 : r ⟨0, Nat.lt_succ_of_le hk⟩ = 1 := hr0; omega
    have heq : β₁ = β₂ := Fin.ext (by omega); subst heq
    have : Unique ((q : {q : Fin d // q.1 < 0}) → Fin (I q.1)) :=
      ⟨⟨fun q ↦ absurd q.2 (Nat.not_lt_zero _)⟩,
        fun _ ↦ funext fun q ↦ absurd q.2 (Nat.not_lt_zero _)⟩
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.transpose_apply, ttPrefixEnvMat_zero,
      ite_eq_left h1, mul_one, Matrix.one_apply_eq]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk) fun i hi ↦ hL i (Nat.lt_succ_of_lt hi)
    have hcur : (coreLeftMat (T.cores ⟨k, hk⟩)).IsOrthonormalCols :=
      (isCoreLeftOrthogonal_def _).mp (hL ⟨k, hk⟩ (Nat.lt_succ_self k))
    let P : Matrix ((q : {q : Fin d // q.1 < k}) → Fin (I q.1))
        (Fin (r (⟨k, hk⟩ : Fin d).castSucc)) R := ttPrefixEnvMat T k (Nat.le_of_succ_le hk)
    have hkron : (P ⊗ₖ (1 : Matrix (Fin (I ⟨k, hk⟩)) (Fin (I ⟨k, hk⟩)) R)).IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.isOrthonormalCols_iff.mp hprev, Matrix.transpose_one, Matrix.one_mul,
        Matrix.one_kronecker_one]
    have hfac : ttPrefixEnvMat T (k + 1) hk =
        ((P ⊗ₖ (1 : Matrix (Fin (I ⟨k, hk⟩)) (Fin (I ⟨k, hk⟩)) R)) *
          coreLeftMat (T.cores ⟨k, hk⟩)).submatrix (prefixSplitEquiv I k hk) id := by
      ext u β
      rw [ttPrefixEnvMat_succ, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.sum_eq_single (u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)]
      · simp [P, prefixSplitEquiv]
      · intro s _ hs; simp [prefixSplitEquiv, Matrix.one_apply_ne (Ne.symm hs)]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    rw [hfac]; exact isOrthonormalCols_submatrix_left (hkron.mul hcur) (prefixSplitEquiv I k hk)

/-- If cores `< n` are left-orthogonal and `r 0 = 1`, `ttLeftEnvMat T n` has orthonormal columns. -/
theorem isOrthonormalCols_ttLeftEnvMat {R : Type*} [CommSemiring R] [NeZero (r 0)]
    (T : TTDecomposition d I r R) (hr0 : r 0 = 1) (n : Fin d)
    (hL : ∀ i : Fin d, i < n → IsCoreLeftOrthogonal (T.cores i)) :
    (ttLeftEnvMat T n).IsOrthonormalCols := by
  let e : ((q : {q : Fin d // q < n}) → Fin (I q.1)) ≃
      ((q : {q : Fin d // q.1 < n.1}) → Fin (I q.1)) :=
    { toFun := fun lo q ↦ lo ⟨q.1, q.2⟩, invFun := fun u q ↦ u ⟨q.1, q.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsub : ttLeftEnvMat T n = (ttPrefixEnvMat T n.1 n.2.le).submatrix e id := by
    ext lo α_idx; simp [e]
  rw [hsub]; exact isOrthonormalCols_submatrix_left
    (isOrthonormalCols_ttPrefixEnvMat T hr0 n.1 n.2.le fun i hi ↦ hL i hi) e

/-- If cores `≥ k` are right-orthogonal and `r (Fin.last d) = 1`, `ttSuffixEnvMat T k hk` has
orthonormal columns. -/
theorem isOrthonormalCols_ttSuffixEnvMat {R : Type*} [CommSemiring R] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r R) (hrd : r (Fin.last d) = 1) (k : ℕ) (hk : k ≤ d)
    (hR : ∀ i : Fin d, k ≤ i.1 → IsCoreRightOrthogonal (T.cores i)) :
    (ttSuffixEnvMat T k hk).IsOrthonormalCols := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd; rw [Matrix.isOrthonormalCols_iff]; ext β₁ β₂
    have h1 : β₁.1 = 0 := by have := β₁.2; have hd' : r ⟨k, Nat.lt_succ_self k⟩ = 1 := hrd; omega
    have h2 : β₂.1 = 0 := by have := β₂.2; have hd' : r ⟨k, Nat.lt_succ_self k⟩ = 1 := hrd; omega
    have heq : β₁ = β₂ := Fin.ext (by omega); subst heq
    have : Unique ((q : {q : Fin k // k ≤ q.1}) → Fin (I q.1)) :=
      ⟨⟨fun q ↦ absurd q.2 (not_le.mpr q.1.2)⟩,
        fun _ ↦ funext fun q ↦ absurd q.2 (not_le.mpr q.1.2)⟩
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.transpose_apply, ttSuffixEnvMat_last,
      ite_eq_left h1, mul_one, Matrix.one_apply_eq]
  | succ m ih =>
    have hlt : k < d := by omega
    have hnext := ih (k + 1) hlt (fun i hi ↦ hR i (Nat.le_of_succ_le hi)) (by omega)
    have hcur : (coreRightMat (T.cores ⟨k, hlt⟩))ᵀ.IsOrthonormalCols :=
      (isCoreRightOrthogonal_def _).mp (hR ⟨k, hlt⟩ le_rfl)
    let S : Matrix ((q : {q : Fin d // k + 1 ≤ q.1}) → Fin (I q.1))
        (Fin (r (⟨k, hlt⟩ : Fin d).succ)) R := ttSuffixEnvMat T (k + 1) hlt
    have hkron : ((1 : Matrix (Fin (I ⟨k, hlt⟩)) (Fin (I ⟨k, hlt⟩)) R) ⊗ₖ S).IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.transpose_one, Matrix.one_mul, Matrix.isOrthonormalCols_iff.mp hnext,
        Matrix.one_kronecker_one]
    have hfac : ttSuffixEnvMat T k hk =
        (((1 : Matrix (Fin (I ⟨k, hlt⟩)) (Fin (I ⟨k, hlt⟩)) R) ⊗ₖ S) *
          (coreRightMat (T.cores ⟨k, hlt⟩))ᵀ).submatrix (suffixSplitEquiv I k hlt) id := by
      ext v β
      rw [ttSuffixEnvMat_eq_sum T k hlt, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (v ⟨⟨k, hlt⟩, le_rfl⟩)]
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_; simp [S, suffixSplitEquiv, mul_comm]
      · intro s _ hs
        exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [suffixSplitEquiv, Matrix.one_apply_ne (Ne.symm hs)]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    rw [hfac]; exact isOrthonormalCols_submatrix_left (hkron.mul hcur) (suffixSplitEquiv I k hlt)

/-- If cores `> n` are right-orthogonal and `r (Fin.last d) = 1`, `ttRightEnvMat T n` has
orthonormal columns. -/
theorem isOrthonormalCols_ttRightEnvMat {R : Type*} [CommSemiring R] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r R) (hrd : r (Fin.last d) = 1) (n : Fin d)
    (hR : ∀ i : Fin d, n < i → IsCoreRightOrthogonal (T.cores i)) :
    (ttRightEnvMat T n).IsOrthonormalCols := by
  let e : ((q : {q : Fin d // n < q}) → Fin (I q.1)) ≃
      ((q : {q : Fin d // n.1 + 1 ≤ q.1}) → Fin (I q.1)) :=
    { toFun := fun hi q ↦ hi ⟨q.1, Nat.lt_of_succ_le q.2⟩
      invFun := fun v q ↦ v ⟨q.1, Nat.succ_le_of_lt q.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsub : ttRightEnvMat T n = (ttSuffixEnvMat T (n.1 + 1) n.2).submatrix e id := by
    ext hi β; simp [e]
  rw [hsub]; exact isOrthonormalCols_submatrix_left
    (isOrthonormalCols_ttSuffixEnvMat T hrd (n.1 + 1) n.2 fun i hi ↦ hR i (Nat.lt_of_succ_le hi)) e

/-- For a TT decomposition in site-`n`-mixed-canonical form with unit boundary ranks,
`ttEnvMatrix T n` has orthonormal columns (`U_{\setminus n}ᵀ * U_{\setminus n} = 1`). -/
theorem isOrthonormalCols_ttEnvMatrix {R : Type*} [CommSemiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))] {T : TTDecomposition d I r R} {n : Fin d}
    (hcan : IsSiteMixedCanonical T n) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    (ttEnvMatrix T n).IsOrthonormalCols := by
  obtain ⟨hcanL, hcanR⟩ := isSiteMixedCanonical_iff.mp hcan
  have hL := isOrthonormalCols_ttLeftEnvMat T hr0 n hcanL
  have hR := isOrthonormalCols_ttRightEnvMat T hrd n hcanR
  rw [ttEnvMatrix_def, Matrix.isOrthonormalCols_iff, Matrix.transpose_kronecker,
    Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.isOrthonormalCols_iff.mp hR, Matrix.transpose_one, Matrix.one_mul,
    Matrix.isOrthonormalCols_iff.mp hL, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-- Ambient design matrix `ttEnvMatrixFull T n` has orthonormal columns in site-`n`-mixed-canonical
form with unit boundary ranks. -/
theorem isOrthonormalCols_ttEnvMatrixFull {R : Type*} [CommSemiring R] [NeZero (r 0)]
    [NeZero (r (Fin.last d))] {T : TTDecomposition d I r R} {n : Fin d}
    (hcan : IsSiteMixedCanonical T n) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    (ttEnvMatrixFull T n).IsOrthonormalCols := by
  rw [ttEnvMatrixFull_def]
  exact isOrthonormalCols_submatrix_left (isOrthonormalCols_ttEnvMatrix hcan hr0 hrd)
    (ttSiteSplitEquiv I n).symm

/-- **Frobenius norm concentration in site-`n`-mixed-canonical form**:
`Matrix.frobeniusNorm T.eval = coreFrobeniusNorm (T.cores n)`. -/
theorem frobeniusNorm_eval_eq_coreFrobeniusNorm [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {T : TTDecomposition d I r ℝ} {n : Fin d}
    (hcan : IsSiteMixedCanonical T n) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) :
    Matrix.frobeniusNorm T.eval = coreFrobeniusNorm (T.cores n) := by
  have horth := isOrthonormalCols_ttEnvMatrixFull hcan hr0 hrd
  refine (sq_eq_sq₀ (Matrix.frobeniusNorm_nonneg _) (coreFrobeniusNorm_nonneg _)).mp ?_
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_eq_dotProduct,
    eval_eq_ttEnvMatrixFull_mulVec T n, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp horth, Matrix.one_mulVec,
    coreFrobeniusNorm_eq_norm_coreVec, PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
    Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

end TTMultilinearProps

/-! ### 4. Core orthogonality and site-mixed-canonical `Fin 2` witnesses -/

section Witnesses

/-- Positive witness: a nontrivial left-orthogonal core on `Fin 1 → Fin 2 → Fin 2 → ℝ`. -/
theorem exists_isCoreLeftOrthogonal_fin_two :
    ∃ G : Fin 1 → Fin 2 → Fin 2 → ℝ, IsCoreLeftOrthogonal G ∧ G 0 0 1 ≠ 0 := by
  let G : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ s β ↦ Matrix.givensFinTwo s β
  refine ⟨G, isCoreLeftOrthogonal_iff.mpr ?_,
    by simpa [G] using Matrix.givensFinTwo_offDiag_ne_zero⟩
  have hG : (coreLeftMat G)ᵀ * coreLeftMat G = Matrix.givensFinTwoᵀ * Matrix.givensFinTwo := by
    ext β₁ β₂; simp [Matrix.mul_apply, Fintype.sum_prod_type, G]
  exact hG.trans (Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo)

/-- Negative witness: the zero core on `Fin 1 → Fin 2 → Fin 2 → ℝ` is not left-orthogonal. -/
theorem exists_not_isCoreLeftOrthogonal_fin_two :
    ∃ G : Fin 1 → Fin 2 → Fin 2 → ℝ, ¬ IsCoreLeftOrthogonal G :=
  ⟨0, fun h ↦ by
    have h00 := congr_fun (congr_fun (isCoreLeftOrthogonal_iff.mp h) 0) 0
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply_eq] at h00; simp at h00⟩

/-- Positive witness: a nontrivial right-orthogonal core on `Fin 2 → Fin 2 → Fin 1 → ℝ`. -/
theorem exists_isCoreRightOrthogonal_fin_two :
    ∃ G : Fin 2 → Fin 2 → Fin 1 → ℝ, IsCoreRightOrthogonal G ∧ G 0 1 0 ≠ 0 := by
  let G : Fin 2 → Fin 2 → Fin 1 → ℝ := fun α s _ ↦ Matrix.givensFinTwo α s
  refine ⟨G, isCoreRightOrthogonal_iff.mpr ?_,
    by simpa [G] using Matrix.givensFinTwo_offDiag_ne_zero⟩
  have hsq : Matrix.givensFinTwo * Matrix.givensFinTwoᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.givensFinTwo_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hG : coreRightMat G * (coreRightMat G)ᵀ = Matrix.givensFinTwo * Matrix.givensFinTwoᵀ := by
    ext α₁ α₂; simp [Matrix.mul_apply, Fintype.sum_prod_type, G]
  exact hG.trans hsq

/-- Negative witness: the zero core on `Fin 2 → Fin 2 → Fin 1 → ℝ` is not right-orthogonal. -/
theorem exists_not_isCoreRightOrthogonal_fin_two :
    ∃ G : Fin 2 → Fin 2 → Fin 1 → ℝ, ¬ IsCoreRightOrthogonal G :=
  ⟨0, fun h ↦ by
    have h00 := congr_fun (congr_fun (isCoreRightOrthogonal_iff.mp h) 0) 0
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply_eq] at h00; simp at h00⟩

/-- Positive witness: a 2-mode TT decomposition on `Fin 2 → Fin 2` with ranks `![1, 2, 1]` in
site-`1`-mixed-canonical form with strictly positive Frobenius norm. -/
theorem exists_isSiteMixedCanonical_fin_two :
    ∃ T : TTDecomposition 2 (fun _ ↦ 2) ![1, 2, 1] ℝ,
      IsSiteMixedCanonical T 1 ∧
      ∃ (_ : NeZero ((![1, 2, 1] : Fin 3 → ℕ) 0))
        (_ : NeZero ((![1, 2, 1] : Fin 3 → ℕ) (Fin.last 2))),
        0 < Matrix.frobeniusNorm T.eval := by
  have h0 : NeZero ((![1, 2, 1] : Fin 3 → ℕ) 0) := ⟨by decide⟩
  have h2 : NeZero ((![1, 2, 1] : Fin 3 → ℕ) (Fin.last 2)) := ⟨by decide⟩
  let T : TTDecomposition 2 (fun _ ↦ 2) ![1, 2, 1] ℝ :=
    { cores := fun p ↦ match p with
        | ⟨0, _⟩ => fun _ s β ↦ Matrix.givensFinTwo s β
        | ⟨1, _⟩ => fun α s _ ↦ if α.1 = s.1 then 1 else 0 }
  have hcan : IsSiteMixedCanonical T 1 := by
    rw [isSiteMixedCanonical_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · exact (isCoreLeftOrthogonal_iff.mpr <| by
          have hG : (coreLeftMat (fun (_ : Fin 1) s β ↦ Matrix.givensFinTwo s β))ᵀ *
              coreLeftMat (fun (_ : Fin 1) s β ↦ Matrix.givensFinTwo s β) =
              Matrix.givensFinTwoᵀ * Matrix.givensFinTwo := by
            ext β₁ β₂; simp [Matrix.mul_apply, Fintype.sum_prod_type]
          exact hG.trans (Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo))
      · exact absurd hi (lt_irrefl _)
    · fin_cases i <;> omega
  refine ⟨T, hcan, h0, h2, ?_⟩
  rw [frobeniusNorm_eval_eq_coreFrobeniusNorm hcan rfl rfl, coreFrobeniusNorm_def]
  apply Real.sqrt_pos.mpr
  change (0 : ℝ) < ∑ α_idx : Fin 2, ∑ s : Fin 2, ∑ _ : Fin 1,
    (if α_idx.1 = s.1 then (1 : ℝ) else 0) ^ 2
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

/-- Negative witness: the zero 2-mode TT decomposition on `Fin 2 → Fin 2` with ranks `![1, 2, 1]`
is not in site-`1`-mixed-canonical form. -/
theorem exists_not_isSiteMixedCanonical_fin_two :
    ∃ T : TTDecomposition 2 (fun _ ↦ 2) ![1, 2, 1] ℝ, ¬ IsSiteMixedCanonical T 1 :=
  ⟨⟨fun _ _ _ _ ↦ 0⟩, fun h ↦ by
    obtain ⟨hL, _⟩ := isSiteMixedCanonical_iff.mp h
    have h00 := congr_fun (congr_fun (isCoreLeftOrthogonal_iff.mp (hL 0 (by decide)))
      ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply_eq] at h00; simp at h00⟩

end Witnesses

end Papers.arxiv_2012_11228
