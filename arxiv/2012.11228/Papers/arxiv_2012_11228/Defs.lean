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

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain

/-!
# Core Tensor Decompositions, Environment Matrices, and Tensor-Train Matrices

Core definitions, structures, coordinate equivalences, and basic simplification lemmas for
Sections 1–2 (`1_Introduction.tex`, `2_Preliminaries.tex`) and Sections 5–6 (`5_UT.tex`,
`6_NumExp.tex`) of Clara Menzen, Manon Kok, and Kim Batselier, *Alternating Linear Scheme in a
Bayesian Framework for Low-Rank Tensor Approximation* (`arXiv:2012.11228`).

## Main declarations

* **Mode-unfolding permutation (`def:modenunf`)**: `modeUnfoldVecEquiv`, `modeUnfoldPermMatrix`.
* **CP & Tucker decompositions and ALS environment matrices (`def:cpd`, `eq:U_cp`, `def:tucker`,
  `eq:U_tucker`)**: `CPDecomposition`, `CPDecomposition.eval`, `CPDecomposition.envMatrix`,
  `CPDecomposition.absorbWeights`, `CPDecomposition.factorColNorm`,
  `CPDecomposition.normalizeFactorCols`, `tuckerEnvMatrix`.
* **TT core vectorizations, orthogonality, mixed-canonical form, and ALS environment matrices
  (`def:tt`, `eq:multilin`, `fig_lr_unf`)**: `coreVec`, `coreVecEquiv`, `coreLeftVecEquiv`,
  `coreRightVecEquiv`, `coreFrobeniusNorm`, `IsCoreLeftOrthogonal`, `IsCoreRightOrthogonal`,
  `ttSiteSplitEquiv`, `ttPrefixEnvMat`, `ttSuffixEnvMat`, `ttLeftEnvMat`, `ttRightEnvMat`,
  `ttEnvMatrix`, `ttEnvMatrixFull`, `IsSiteMixedCanonical`.
* **Tensor-train matrices (`def:TTm`, `fig:TTm`)**: `TTMatrix`, `TTMatrix.slice`,
  `TTMatrix.prefixMat`, `TTMatrix.evalMatrix`, `TTMatrix.evalTensor2N`.

## Source correspondence

* `2_Preliminaries.tex` (`arXiv:2012.11228`):
  , , , ,
  , , , ,
  , , , .
* `6_NumExp.tex` (`arXiv:2012.11228`): Section 6.2.

## Formalization Notes

None.
-/

public section

open Matrix TensorTrain
open scoped Kronecker Matrix

namespace Papers.arxiv_2012_11228

/-! ### 1. Mode-unfolding vectorization equivalence and permutation matrix -/

section ModeUnfoldPerm
variable {d : ℕ}

/-- Bijection between the index type of `(Matrix.modeUnfold n Y).vec` and ambient tensor indices
`(j : Fin d) → Fin (I j)`. -/
@[expose] def modeUnfoldVecEquiv (I : Fin d → ℕ) (n : Fin d) :
    (((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) ≃ ((j : Fin d) → Fin (I j)) where
  toFun p j := if h : j = n then h ▸ p.2 else p.1 ⟨j, h⟩
  invFun idx := (fun j ↦ idx j.1, idx n)
  left_inv p := Prod.ext (funext fun ⟨j, hj⟩ ↦ by simp [hj]) (by simp)
  right_inv idx := funext fun j ↦ by
    by_cases h : j = n
    · subst h; simp
    · simp [h]

theorem modeUnfoldVecEquiv_def (I : Fin d → ℕ) (n : Fin d)
    (p : ((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) :
    modeUnfoldVecEquiv I n p = fun j ↦ if h : j = n then h ▸ p.2 else p.1 ⟨j, h⟩ := by rfl

@[simp, grind =] theorem modeUnfoldVecEquiv_apply (I : Fin d → ℕ) (n : Fin d)
    (p : ((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) (j : Fin d) :
    modeUnfoldVecEquiv I n p j = if h : j = n then h ▸ p.2 else p.1 ⟨j, h⟩ := by rfl

@[simp, grind =] theorem modeUnfoldVecEquiv_symm_apply (I : Fin d → ℕ) (n : Fin d)
    (idx : (j : Fin d) → Fin (I j)) :
    (modeUnfoldVecEquiv I n).symm idx = (fun (j : {j : Fin d // j ≠ n}) ↦ idx j.1, idx n) := by rfl

@[grind =] theorem modeUnfold_vec_apply {I : Fin d → ℕ} {R : Type*} (n : Fin d)
    (Y : ((j : Fin d) → Fin (I j)) → R)
    (p : ((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) :
    (modeUnfold n Y).vec p = Y (modeUnfoldVecEquiv I n p) := by rfl

/-- Orthogonal permutation matrix mapping `(Matrix.modeUnfold n Y).vec` to ambient ordering. -/
def modeUnfoldPermMatrix (I : Fin d → ℕ) (n : Fin d) (R : Type*) [Semiring R] :
    Matrix ((j : Fin d) → Fin (I j))
      (((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) R :=
  Matrix.of fun idx p ↦ if modeUnfoldVecEquiv I n p = idx then 1 else 0

theorem modeUnfoldPermMatrix_def (I : Fin d → ℕ) (n : Fin d) (R : Type*) [Semiring R] :
    modeUnfoldPermMatrix I n R =
      Matrix.of fun idx p ↦ if modeUnfoldVecEquiv I n p = idx then 1 else 0 := by rfl

@[simp, grind =] theorem modeUnfoldPermMatrix_apply (I : Fin d → ℕ) (n : Fin d) (R : Type*)
    [Semiring R] (idx : (j : Fin d) → Fin (I j))
    (p : ((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) :
    modeUnfoldPermMatrix I n R idx p = if modeUnfoldVecEquiv I n p = idx then 1 else 0 := by rfl

end ModeUnfoldPerm

/-! ### 2. CP and Tucker decompositions and ALS environment matrices -/

/-- Bundled order-`d` canonical polyadic (CP) decomposition of shape `I : Fin d → ℕ` and rank `R`
over `α`, with weight vector `weights : Fin R → α` and factor matrices `factors`. -/
@[ext]
structure CPDecomposition (d : ℕ) (I : Fin d → ℕ) (R : ℕ) (α : Type*) where
  /-- Component weights `λ : Fin R → α`. -/
  weights : Fin R → α
  /-- Mode-`k` factor matrices `G_k : Matrix (Fin (I k)) (Fin R) α`. -/
  factors : (k : Fin d) → Matrix (Fin (I k)) (Fin R) α

namespace CPDecomposition
section Semiring
variable {d R : ℕ} {I : Fin d → ℕ} {α : Type*} [CommSemiring α]

/-- Multilinear evaluation `C.eval idx = ∑ r, C.weights r * ∏ k, C.factors k (idx k) r`. -/
def eval (C : CPDecomposition d I R α) (idx : (k : Fin d) → Fin (I k)) : α :=
  ∑ r : Fin R, C.weights r * ∏ k : Fin d, C.factors k (idx k) r

theorem eval_def (C : CPDecomposition d I R α) :
    C.eval = fun idx ↦ ∑ r : Fin R, C.weights r * ∏ k : Fin d, C.factors k (idx k) r := by rfl

@[simp, grind =] theorem eval_apply (C : CPDecomposition d I R α) (idx : (k : Fin d) → Fin (I k)) :
    C.eval idx = ∑ r : Fin R, C.weights r * ∏ k : Fin d, C.factors k (idx k) r := by rfl

/-- Multilinear ALS design matrix `U_{\setminus n} = (⊙_{j ≠ n} G_j) ⊗ 1_{I_n}` for CP. -/
def envMatrix (C : CPDecomposition d I R α) (n : Fin d) :
    Matrix (((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) (Fin R × Fin (I n)) α :=
  piKhatriRao (fun j : {j : Fin d // j ≠ n} ↦ C.factors j.1) ⊗ₖ
    (1 : Matrix (Fin (I n)) (Fin (I n)) α)

theorem envMatrix_def (C : CPDecomposition d I R α) (n : Fin d) :
    C.envMatrix n =
      piKhatriRao (fun j : {j : Fin d // j ≠ n} ↦ C.factors j.1) ⊗ₖ
        (1 : Matrix (Fin (I n)) (Fin (I n)) α) := by rfl

@[simp, grind =] theorem envMatrix_apply (C : CPDecomposition d I R α) (n : Fin d)
    (p : ((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) (q : Fin R × Fin (I n)) :
    C.envMatrix n p q =
      (∏ j : {j : Fin d // j ≠ n}, C.factors j.1 (p.1 j) q.1) *
        (if p.2 = q.2 then 1 else 0) := by simp [envMatrix_def, Matrix.one_apply]

/-- Absorb `C.weights` into mode `n`, setting new weights to `1`. -/
def absorbWeights (C : CPDecomposition d I R α) (n : Fin d) : CPDecomposition d I R α where
  weights := 1
  factors k := if h : k = n then h ▸ (C.factors n * diagonal C.weights) else C.factors k

theorem absorbWeights_def (C : CPDecomposition d I R α) (n : Fin d) :
    C.absorbWeights n =
      ⟨1, fun k ↦ if h : k = n then h ▸ (C.factors n * diagonal C.weights) else C.factors k⟩ := by
  rfl

@[simp, grind =] theorem absorbWeights_weights (C : CPDecomposition d I R α) (n : Fin d) :
    (C.absorbWeights n).weights = 1 := by rfl

@[simp, grind =] theorem absorbWeights_factors_same (C : CPDecomposition d I R α) (n : Fin d) :
    (C.absorbWeights n).factors n = C.factors n * diagonal C.weights := by simp [absorbWeights_def]

@[simp, grind =] theorem absorbWeights_factors_ne (C : CPDecomposition d I R α) {n k : Fin d}
    (hk : k ≠ n) : (C.absorbWeights n).factors k = C.factors k := by simp [absorbWeights_def, hk]

end Semiring

section RealNormalization
variable {d R : ℕ} {I : Fin d → ℕ}

/-- Column Euclidean norm `‖(C.factors n) · r‖₂` of column `r` of factor matrix `n`. -/
noncomputable def factorColNorm (C : CPDecomposition d I R ℝ) (n : Fin d) (r : Fin R) : ℝ :=
  Real.sqrt (∑ i : Fin (I n), (C.factors n i r) ^ 2)

theorem factorColNorm_def (C : CPDecomposition d I R ℝ) (n : Fin d) (r : Fin R) :
    C.factorColNorm n r = Real.sqrt (∑ i : Fin (I n), (C.factors n i r) ^ 2) := by rfl

theorem factorColNorm_nonneg (C : CPDecomposition d I R ℝ) (n : Fin d) (r : Fin R) :
    0 ≤ C.factorColNorm n r := Real.sqrt_nonneg _

@[simp, grind =] theorem sq_factorColNorm (C : CPDecomposition d I R ℝ) (n : Fin d) (r : Fin R) :
    C.factorColNorm n r ^ 2 = ∑ i : Fin (I n), (C.factors n i r) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Normalize the columns of factor matrix `n` and move the column norms into `weights`. -/
noncomputable def normalizeFactorCols (C : CPDecomposition d I R ℝ) (n : Fin d) :
    CPDecomposition d I R ℝ where
  weights r := C.weights r * C.factorColNorm n r
  factors k :=
    if h : k = n then
      h ▸ Matrix.of fun i r ↦
        if C.factorColNorm n r = 0 then 0 else C.factors n i r / C.factorColNorm n r
    else C.factors k

theorem normalizeFactorCols_def (C : CPDecomposition d I R ℝ) (n : Fin d) :
    C.normalizeFactorCols n =
      ⟨fun r ↦ C.weights r * C.factorColNorm n r, fun k ↦ if h : k = n then
        h ▸ Matrix.of fun i r ↦
          if C.factorColNorm n r = 0 then 0 else C.factors n i r / C.factorColNorm n r
      else C.factors k⟩ := by rfl

@[simp, grind =] theorem normalizeFactorCols_weights (C : CPDecomposition d I R ℝ) (n : Fin d)
    (r : Fin R) : (C.normalizeFactorCols n).weights r = C.weights r * C.factorColNorm n r := by rfl

@[simp, grind =] theorem normalizeFactorCols_factors_ne (C : CPDecomposition d I R ℝ)
    {n k : Fin d} (hk : k ≠ n) : (C.normalizeFactorCols n).factors k = C.factors k := by
  simp [normalizeFactorCols_def, hk]

@[simp, grind =] theorem normalizeFactorCols_factors_same_apply (C : CPDecomposition d I R ℝ)
    (n : Fin d) (i : Fin (I n)) (r : Fin R) :
    (C.normalizeFactorCols n).factors n i r =
      if C.factorColNorm n r = 0 then 0 else C.factors n i r / C.factorColNorm n r := by
  simp [normalizeFactorCols_def]

end RealNormalization
end CPDecomposition

section TuckerEnv
variable {d : ℕ} {I R : Fin d → ℕ} {α : Type*} [CommSemiring α]

/-- Multilinear ALS design matrix `U_{\setminus n}` for a Tucker decomposition (`eq:U_tucker`). -/
def tuckerEnvMatrix (T : TuckerDecomp d I R α) (n : Fin d) :
    Matrix (((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) (Fin (R n) × Fin (I n)) α :=
  (modeKronOp (fun j : {j : Fin d // j ≠ n} ↦ T.factors j.1) * (modeUnfold n T.core)ᵀ) ⊗ₖ
    (1 : Matrix (Fin (I n)) (Fin (I n)) α)

theorem tuckerEnvMatrix_def (T : TuckerDecomp d I R α) (n : Fin d) :
    tuckerEnvMatrix T n =
      (modeKronOp (fun j : {j : Fin d // j ≠ n} ↦ T.factors j.1) * (modeUnfold n T.core)ᵀ) ⊗ₖ
        (1 : Matrix (Fin (I n)) (Fin (I n)) α) := by rfl

@[simp, grind =] theorem tuckerEnvMatrix_apply (T : TuckerDecomp d I R α) (n : Fin d)
    (p : ((j : {j : Fin d // j ≠ n}) → Fin (I j.1)) × Fin (I n)) (q : Fin (R n) × Fin (I n)) :
    tuckerEnvMatrix T n p q =
      (modeKronOp (fun j : {j : Fin d // j ≠ n} ↦ T.factors j.1) * (modeUnfold n T.core)ᵀ)
        p.1 q.1 * (if p.2 = q.2 then 1 else 0) := by simp [tuckerEnvMatrix_def, Matrix.one_apply]

end TuckerEnv

/-! ### 3. TT core vectorization, orthogonality, mixed-canonical form, and environment matrices -/

section CoreVectorization
variable {rL m rR : ℕ} {α : Type*}

/-- Column-major vectorization of a 3-way TT core `G` into `Fin rR × Fin m × Fin rL → α`. -/
@[expose] def coreVec (G : Fin rL → Fin m → Fin rR → α) : Fin rR × Fin m × Fin rL → α :=
  fun p ↦ G p.2.2 p.2.1 p.1

theorem coreVec_def (G : Fin rL → Fin m → Fin rR → α) :
    coreVec G = fun p ↦ G p.2.2 p.2.1 p.1 := by rfl

@[simp, grind =] theorem coreVec_apply (G : Fin rL → Fin m → Fin rR → α)
    (β : Fin rR) (s : Fin m) (α_idx : Fin rL) : coreVec G (β, s, α_idx) = G α_idx s β := by rfl

/-- `coreVec` bundled as an `α`-linear equivalence. -/
@[expose] def coreVecEquiv (rL m rR : ℕ) (α : Type*) [Semiring α] :
    (Fin rL → Fin m → Fin rR → α) ≃ₗ[α] (Fin rR × Fin m × Fin rL → α) where
  toFun := coreVec
  invFun v α_idx s β := v (β, s, α_idx)
  map_add' _ _ := by funext ⟨β, s, α_idx⟩; rfl
  map_smul' _ _ := by funext ⟨β, s, α_idx⟩; rfl
  left_inv _ := by funext α_idx s β; rfl
  right_inv _ := by funext ⟨β, s, α_idx⟩; rfl

@[simp, grind =] theorem coreVecEquiv_apply [Semiring α] (G : Fin rL → Fin m → Fin rR → α) :
    coreVecEquiv rL m rR α G = coreVec G := by rfl

@[simp, grind =] theorem coreVecEquiv_symm_apply [Semiring α]
    (v : Fin rR × Fin m × Fin rL → α) (α_idx : Fin rL) (s : Fin m) (β : Fin rR) :
    (coreVecEquiv rL m rR α).symm v α_idx s β = v (β, s, α_idx) := by rfl

/-- Coordinate bijection from `Fin rR × (Fin rL × Fin m)` to `Fin rR × Fin m × Fin rL`. -/
@[expose] def coreLeftVecEquiv (rL m rR : ℕ) :
    (Fin rR × (Fin rL × Fin m)) ≃ (Fin rR × Fin m × Fin rL) where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun q := (q.1, q.2.2, q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem coreLeftVecEquiv_apply (rL m rR : ℕ) (p : Fin rR × (Fin rL × Fin m)) :
    coreLeftVecEquiv rL m rR p = (p.1, p.2.2, p.2.1) := by rfl

@[simp, grind =] theorem coreLeftVecEquiv_symm_apply (rL m rR : ℕ)
    (q : Fin rR × Fin m × Fin rL) :
    (coreLeftVecEquiv rL m rR).symm q = (q.1, q.2.2, q.2.1) := by rfl

/-- Coordinate bijection from `(Fin m × Fin rR) × Fin rL` to `Fin rR × Fin m × Fin rL`. -/
@[expose] def coreRightVecEquiv (rL m rR : ℕ) :
    ((Fin m × Fin rR) × Fin rL) ≃ (Fin rR × Fin m × Fin rL) where
  toFun p := (p.1.2, p.1.1, p.2)
  invFun q := ((q.2.1, q.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem coreRightVecEquiv_apply (rL m rR : ℕ) (p : (Fin m × Fin rR) × Fin rL) :
    coreRightVecEquiv rL m rR p = (p.1.2, p.1.1, p.2) := by rfl

@[simp, grind =] theorem coreRightVecEquiv_symm_apply (rL m rR : ℕ)
    (q : Fin rR × Fin m × Fin rL) :
    (coreRightVecEquiv rL m rR).symm q = ((q.2.1, q.1), q.2.2) := by rfl

/-- Real Frobenius norm `‖G‖_F = √(∑ α, ∑ s, ∑ β, (G α s β) ^ 2)` of a 3-way TT core. -/
noncomputable def coreFrobeniusNorm (G : Fin rL → Fin m → Fin rR → ℝ) : ℝ :=
  Real.sqrt (∑ α_idx : Fin rL, ∑ s : Fin m, ∑ β : Fin rR, (G α_idx s β) ^ 2)

theorem coreFrobeniusNorm_def (G : Fin rL → Fin m → Fin rR → ℝ) :
    coreFrobeniusNorm G =
      Real.sqrt (∑ α_idx : Fin rL, ∑ s : Fin m, ∑ β : Fin rR, (G α_idx s β) ^ 2) := by rfl

theorem coreFrobeniusNorm_nonneg (G : Fin rL → Fin m → Fin rR → ℝ) :
    0 ≤ coreFrobeniusNorm G := Real.sqrt_nonneg _

@[simp, grind =] theorem sq_coreFrobeniusNorm (G : Fin rL → Fin m → Fin rR → ℝ) :
    coreFrobeniusNorm G ^ 2 =
      ∑ α_idx : Fin rL, ∑ s : Fin m, ∑ β : Fin rR, (G α_idx s β) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- A 3-way TT core `G` is *left-orthogonal* if `(coreLeftMat G)ᵀ * coreLeftMat G = 1`. -/
def IsCoreLeftOrthogonal [Semiring α] (G : Fin rL → Fin m → Fin rR → α) : Prop :=
  (coreLeftMat G).IsOrthonormalCols

theorem isCoreLeftOrthogonal_def [Semiring α] (G : Fin rL → Fin m → Fin rR → α) :
    IsCoreLeftOrthogonal G ↔ (coreLeftMat G).IsOrthonormalCols := by rfl

@[simp, grind =] theorem isCoreLeftOrthogonal_iff [Semiring α] {G : Fin rL → Fin m → Fin rR → α} :
    IsCoreLeftOrthogonal G ↔ (coreLeftMat G)ᵀ * coreLeftMat G = 1 := Matrix.isOrthonormalCols_iff

/-- A 3-way TT core `G` is *right-orthogonal* if `coreRightMat G * (coreRightMat G)ᵀ = 1`. -/
def IsCoreRightOrthogonal [Semiring α] (G : Fin rL → Fin m → Fin rR → α) : Prop :=
  (coreRightMat G)ᵀ.IsOrthonormalCols

theorem isCoreRightOrthogonal_def [Semiring α] (G : Fin rL → Fin m → Fin rR → α) :
    IsCoreRightOrthogonal G ↔ (coreRightMat G)ᵀ.IsOrthonormalCols := by rfl

@[simp, grind =] theorem isCoreRightOrthogonal_iff [Semiring α] {G : Fin rL → Fin m → Fin rR → α} :
    IsCoreRightOrthogonal G ↔ coreRightMat G * (coreRightMat G)ᵀ = 1 := by
  rw [isCoreRightOrthogonal_def, Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]

end CoreVectorization

section TTMultilinearEnv
variable {d : ℕ}

/-- Column-major site-`n` multi-index splitting equivalence ordering modes `< n` rightmost
(fastest), `n` in the middle, and `> n` leftmost (slowest). -/
@[expose] def ttSiteSplitEquiv (I : Fin d → ℕ) (n : Fin d) :
    (((q : {q : Fin d // n < q}) → Fin (I q.1)) × Fin (I n) ×
      ((q : {q : Fin d // q < n}) → Fin (I q.1))) ≃ ((q : Fin d) → Fin (I q)) where
  toFun p q :=
    if hlt : q < n then p.2.2 ⟨q, hlt⟩
    else if heq : q = n then heq ▸ p.2.1
    else p.1 ⟨q, lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)⟩
  invFun i := (fun q ↦ i q.1, i n, fun q ↦ i q.1)
  left_inv p := by
    rcases p with ⟨hi, s, lo⟩
    refine Prod.ext (funext fun ⟨q, hq⟩ ↦ ?_)
      (Prod.ext (by simp) (funext fun ⟨q, hq⟩ ↦ by simp [hq]))
    simp [not_lt.mpr (le_of_lt hq), ne_of_gt hq]
  right_inv i := funext fun q ↦ by
    by_cases hlt : q < n
    · simp [hlt]
    · by_cases heq : q = n
      · subst heq; simp
      · simp [hlt, heq]

theorem ttSiteSplitEquiv_def (I : Fin d → ℕ) (n : Fin d)
    (p : ((q : {q : Fin d // n < q}) → Fin (I q.1)) × Fin (I n) ×
      ((q : {q : Fin d // q < n}) → Fin (I q.1))) (q : Fin d) :
    ttSiteSplitEquiv I n p q =
      if hlt : q < n then p.2.2 ⟨q, hlt⟩
      else if heq : q = n then heq ▸ p.2.1
      else p.1 ⟨q, lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)⟩ := by rfl

@[simp, grind =] theorem ttSiteSplitEquiv_apply_lt (I : Fin d → ℕ) (n : Fin d)
    (hi : (q : {q : Fin d // n < q}) → Fin (I q.1)) (s : Fin (I n))
    (lo : (q : {q : Fin d // q < n}) → Fin (I q.1)) {q : Fin d} (hq : q < n) :
    ttSiteSplitEquiv I n (hi, s, lo) q = lo ⟨q, hq⟩ := by simp [ttSiteSplitEquiv, hq]

@[simp, grind =] theorem ttSiteSplitEquiv_apply_self (I : Fin d → ℕ) (n : Fin d)
    (hi : (q : {q : Fin d // n < q}) → Fin (I q.1)) (s : Fin (I n))
    (lo : (q : {q : Fin d // q < n}) → Fin (I q.1)) :
    ttSiteSplitEquiv I n (hi, s, lo) n = s := by simp [ttSiteSplitEquiv]

@[simp, grind =] theorem ttSiteSplitEquiv_apply_gt (I : Fin d → ℕ) (n : Fin d)
    (hi : (q : {q : Fin d // n < q}) → Fin (I q.1)) (s : Fin (I n))
    (lo : (q : {q : Fin d // q < n}) → Fin (I q.1)) {q : Fin d} (hq : n < q) :
    ttSiteSplitEquiv I n (hi, s, lo) q = hi ⟨q, hq⟩ := by
  simp [ttSiteSplitEquiv, not_lt.mpr (le_of_lt hq), ne_of_gt hq]

@[simp, grind =] theorem ttSiteSplitEquiv_symm_apply (I : Fin d → ℕ) (n : Fin d)
    (i : (q : Fin d) → Fin (I q)) :
    (ttSiteSplitEquiv I n).symm i =
      (fun (q : {q : Fin d // n < q}) ↦ i q.1, i n, fun (q : {q : Fin d // q < n}) ↦ i q.1) := by
  rfl

section EnvDefs
variable {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {α : Type*} [Semiring α]

/-- Left-contracted TT prefix matrix `G_{i < k}ᵀ` through the first `k ≤ d` cores. -/
def ttPrefixEnvMat [NeZero (r 0)] (T : TTDecomposition d I r α) :
    (k : ℕ) → (hk : k ≤ d) →
      Matrix ((q : {q : Fin d // q.1 < k}) → Fin (I q.1)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) α
  | 0, _ => Matrix.of fun _ β ↦ if β.1 = 0 then 1 else 0
  | k + 1, hk => Matrix.of fun u β ↦
      ∑ γ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        ttPrefixEnvMat T k (Nat.le_of_succ_le hk) (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩) γ *
        T.cores ⟨k, hk⟩ γ (u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) β

@[simp, grind =] theorem ttPrefixEnvMat_zero [NeZero (r 0)] (T : TTDecomposition d I r α)
    (h₀ : 0 ≤ d) (u : (q : {q : Fin d // q.1 < 0}) → Fin (I q.1))
    (β : Fin (r ⟨0, Nat.lt_succ_of_le h₀⟩)) :
    ttPrefixEnvMat T 0 h₀ u β = if β.1 = 0 then 1 else 0 := by rfl

@[simp, grind =] theorem ttPrefixEnvMat_succ [NeZero (r 0)] (T : TTDecomposition d I r α)
    (k : ℕ) (hk : k + 1 ≤ d) (u : (q : {q : Fin d // q.1 < k + 1}) → Fin (I q.1))
    (β : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩)) :
    ttPrefixEnvMat T (k + 1) hk u β =
      ∑ γ : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
        ttPrefixEnvMat T k (Nat.le_of_succ_le hk) (fun q ↦ u ⟨q.1, Nat.lt_succ_of_lt q.2⟩) γ *
        T.cores ⟨k, hk⟩ γ (u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) β := by rfl

/-- Right-contracted TT suffix matrix `G_{i ≥ k}` from mode `k ≤ d` through `d - 1`. -/
def ttSuffixEnvMat [NeZero (r (Fin.last d))] (T : TTDecomposition d I r α) (k : ℕ) (hk : k ≤ d) :
    Matrix ((q : {q : Fin d // k ≤ q.1}) → Fin (I q.1)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) α :=
  if hlt : k < d then
    Matrix.of fun v β ↦
      ∑ γ : Fin (r ⟨k + 1, Nat.lt_succ_of_le hlt⟩),
        T.cores ⟨k, hlt⟩ β (v ⟨⟨k, hlt⟩, le_rfl⟩) γ *
        ttSuffixEnvMat T (k + 1) hlt (fun q ↦ v ⟨q.1, Nat.le_of_succ_le q.2⟩) γ
  else Matrix.of fun _ β ↦ if β.1 = 0 then 1 else 0
termination_by d - k
decreasing_by omega

@[simp, grind =] theorem ttSuffixEnvMat_last [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r α) (v : (q : {q : Fin d // d ≤ q.1}) → Fin (I q.1))
    (β : Fin (r ⟨d, Nat.lt_succ_self d⟩)) :
    ttSuffixEnvMat T d le_rfl v β = if β.1 = 0 then 1 else 0 := by rw [ttSuffixEnvMat]; simp

theorem ttSuffixEnvMat_eq_sum [NeZero (r (Fin.last d))] (T : TTDecomposition d I r α)
    (k : ℕ) (hk : k < d) (v : (q : {q : Fin d // k ≤ q.1}) → Fin (I q.1))
    (β : Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) :
    ttSuffixEnvMat T k hk.le v β =
      ∑ γ : Fin (r ⟨k + 1, Nat.lt_succ_of_le hk⟩),
        T.cores ⟨k, hk⟩ β (v ⟨⟨k, hk⟩, le_rfl⟩) γ *
        ttSuffixEnvMat T (k + 1) hk (fun q ↦ v ⟨q.1, Nat.le_of_succ_le q.2⟩) γ := by
  rw [ttSuffixEnvMat]; simp [hk]

/-- Left environment matrix `G_{i < n}ᵀ` at site `n`. -/
def ttLeftEnvMat [NeZero (r 0)] (T : TTDecomposition d I r α) (n : Fin d) :
    Matrix ((q : {q : Fin d // q < n}) → Fin (I q.1)) (Fin (r n.castSucc)) α :=
  Matrix.of fun lo α_idx ↦ ttPrefixEnvMat T n.1 n.2.le (fun q ↦ lo ⟨q.1, q.2⟩) α_idx

theorem ttLeftEnvMat_def [NeZero (r 0)] (T : TTDecomposition d I r α) (n : Fin d) :
    ttLeftEnvMat T n =
      Matrix.of fun lo α_idx ↦ ttPrefixEnvMat T n.1 n.2.le (fun q ↦ lo ⟨q.1, q.2⟩) α_idx := by rfl

@[simp, grind =] theorem ttLeftEnvMat_apply [NeZero (r 0)] (T : TTDecomposition d I r α)
    (n : Fin d) (lo : (q : {q : Fin d // q < n}) → Fin (I q.1)) (α_idx : Fin (r n.castSucc)) :
    ttLeftEnvMat T n lo α_idx = ttPrefixEnvMat T n.1 n.2.le (fun q ↦ lo ⟨q.1, q.2⟩) α_idx := by rfl

/-- Right environment matrix `G_{i > n}` at site `n`. -/
def ttRightEnvMat [NeZero (r (Fin.last d))] (T : TTDecomposition d I r α) (n : Fin d) :
    Matrix ((q : {q : Fin d // n < q}) → Fin (I q.1)) (Fin (r n.succ)) α :=
  Matrix.of fun hi β ↦ ttSuffixEnvMat T (n.1 + 1) n.2 (fun q ↦ hi ⟨q.1, Nat.lt_of_succ_le q.2⟩) β

theorem ttRightEnvMat_def [NeZero (r (Fin.last d))] (T : TTDecomposition d I r α) (n : Fin d) :
    ttRightEnvMat T n = Matrix.of fun hi β ↦
      ttSuffixEnvMat T (n.1 + 1) n.2 (fun q ↦ hi ⟨q.1, Nat.lt_of_succ_le q.2⟩) β := by rfl

@[simp, grind =] theorem ttRightEnvMat_apply [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r α) (n : Fin d)
    (hi : (q : {q : Fin d // n < q}) → Fin (I q.1)) (β : Fin (r n.succ)) :
    ttRightEnvMat T n hi β =
      ttSuffixEnvMat T (n.1 + 1) n.2 (fun q ↦ hi ⟨q.1, Nat.lt_of_succ_le q.2⟩) β := by rfl

/-- Multilinear ALS design matrix `U_{\setminus n} = G_{i > n} ⊗ I_{I_n} ⊗ G_{i < n}ᵀ` in split
site-`n` coordinates (`eq:multilin`). -/
def ttEnvMatrix [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r α) (n : Fin d) :
    Matrix
      (((q : {q : Fin d // n < q}) → Fin (I q.1)) × Fin (I n) ×
        ((q : {q : Fin d // q < n}) → Fin (I q.1)))
      (Fin (r n.succ) × Fin (I n) × Fin (r n.castSucc)) α :=
  ttRightEnvMat T n ⊗ₖ ((1 : Matrix (Fin (I n)) (Fin (I n)) α) ⊗ₖ ttLeftEnvMat T n)

theorem ttEnvMatrix_def [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r α) (n : Fin d) :
    ttEnvMatrix T n =
      ttRightEnvMat T n ⊗ₖ ((1 : Matrix (Fin (I n)) (Fin (I n)) α) ⊗ₖ ttLeftEnvMat T n) := by rfl

@[simp, grind =] theorem ttEnvMatrix_apply [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r α) (n : Fin d)
    (p : ((q : {q : Fin d // n < q}) → Fin (I q.1)) × Fin (I n) ×
      ((q : {q : Fin d // q < n}) → Fin (I q.1)))
    (q : Fin (r n.succ) × Fin (I n) × Fin (r n.castSucc)) :
    ttEnvMatrix T n p q =
      ttRightEnvMat T n p.1 q.1 *
        ((if p.2.1 = q.2.1 then 1 else 0) * ttLeftEnvMat T n p.2.2 q.2.2) := by
  simp [ttEnvMatrix_def, Matrix.one_apply]

/-- Ambient-indexed multilinear ALS design matrix `U_{\setminus n}` on `(q : Fin d) → Fin (I q)`. -/
def ttEnvMatrixFull [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r α) (n : Fin d) :
    Matrix ((q : Fin d) → Fin (I q)) (Fin (r n.succ) × Fin (I n) × Fin (r n.castSucc)) α :=
  (ttEnvMatrix T n).submatrix (ttSiteSplitEquiv I n).symm id

theorem ttEnvMatrixFull_def [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r α) (n : Fin d) :
    ttEnvMatrixFull T n = (ttEnvMatrix T n).submatrix (ttSiteSplitEquiv I n).symm id := by rfl

@[simp, grind =] theorem ttEnvMatrixFull_apply [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r α) (n : Fin d) (i : (q : Fin d) → Fin (I q))
    (q : Fin (r n.succ) × Fin (I n) × Fin (r n.castSucc)) :
    ttEnvMatrixFull T n i q = ttEnvMatrix T n ((ttSiteSplitEquiv I n).symm i) q := by rfl

/-- A TT decomposition `T` is in *site-`n`-mixed-canonical form* if cores `< n` are
left-orthogonal and cores `> n` are right-orthogonal. -/
def IsSiteMixedCanonical (T : TTDecomposition d I r α) (n : Fin d) : Prop :=
  (∀ i : Fin d, i < n → IsCoreLeftOrthogonal (T.cores i)) ∧
  (∀ i : Fin d, n < i → IsCoreRightOrthogonal (T.cores i))

theorem isSiteMixedCanonical_def (T : TTDecomposition d I r α) (n : Fin d) :
    IsSiteMixedCanonical T n ↔
      (∀ i : Fin d, i < n → IsCoreLeftOrthogonal (T.cores i)) ∧
      (∀ i : Fin d, n < i → IsCoreRightOrthogonal (T.cores i)) := by rfl

@[simp, grind =] theorem isSiteMixedCanonical_iff {T : TTDecomposition d I r α} {n : Fin d} :
    IsSiteMixedCanonical T n ↔
      (∀ i : Fin d, i < n → IsCoreLeftOrthogonal (T.cores i)) ∧
      (∀ i : Fin d, n < i → IsCoreRightOrthogonal (T.cores i)) := by rfl

end EnvDefs
end TTMultilinearEnv

/-! ### 4. Tensor-train matrices (`TTMatrix`) and algebraic operations -/

/-- A `d`-mode tensor-train matrix (TTm) representing a matrix on multi-indices `I` (rows) and
`J` (columns) with bond-rank profile `r : Fin (d + 1) → ℕ` via four-way cores (`def:TTm`). -/
@[ext]
structure TTMatrix (d : ℕ) (I J : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (R : Type*) where
  /-- The `d` four-way TTm cores of shape `r_p × I_p × J_p × r_{p + 1}`. -/
  cores : (p : Fin d) → Fin (r p.castSucc) → Fin (I p) → Fin (J p) → Fin (r p.succ) → R

namespace TTMatrix
section SliceAndEval
variable {d : ℕ} {I J : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}

/-- The `r_p × r_{p + 1}` lateral matrix slice `G_p[:, i_p, j_p, :]` of TTm core `p`. -/
def slice (A : TTMatrix d I J r R) (p : Fin d) (ip : Fin (I p)) (jp : Fin (J p)) :
    Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩)) (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) R :=
  Matrix.of fun α β ↦ A.cores p α ip jp β

@[simp, grind =] theorem slice_apply (A : TTMatrix d I J r R) (p : Fin d) (ip : Fin (I p))
    (jp : Fin (J p)) (α : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
    (β : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    A.slice p ip jp α β = A.cores p α ip jp β := by rfl

/-- Left-prefix matrix chain `G_0[:, i_0, j_0, :] * ⋯ * G_{k - 1}[:, i_{k - 1}, j_{k - 1}, :]`. -/
def prefixMat [Semiring R] (A : TTMatrix d I J r R) :
    (k : ℕ) → (hk : k ≤ d) → ((p : Fin d) → Fin (I p)) → ((p : Fin d) → Fin (J p)) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _, _, _ => 1
  | k + 1, hk, i, j =>
      A.prefixMat k (Nat.le_of_succ_le hk) i j * A.slice ⟨k, hk⟩ (i ⟨k, hk⟩) (j ⟨k, hk⟩)

@[simp, grind =] theorem prefixMat_zero [Semiring R] (A : TTMatrix d I J r R) (h₀ : 0 ≤ d)
    (i : (p : Fin d) → Fin (I p)) (j : (p : Fin d) → Fin (J p)) :
    A.prefixMat 0 h₀ i j = 1 := by rfl

@[simp, grind =] theorem prefixMat_succ [Semiring R] (A : TTMatrix d I J r R) (k : ℕ)
    (hk : k + 1 ≤ d) (i : (p : Fin d) → Fin (I p)) (j : (p : Fin d) → Fin (J p)) :
    A.prefixMat (k + 1) hk i j =
      A.prefixMat k (Nat.le_of_succ_le hk) i j * A.slice ⟨k, hk⟩ (i ⟨k, hk⟩) (j ⟨k, hk⟩) := by rfl

/-- Matrix evaluation of a `TTMatrix`, extracting entry `(0, 0)` of `prefixMat d`. -/
def evalMatrix [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] (A : TTMatrix d I J r R) :
    Matrix ((p : Fin d) → Fin (I p)) ((p : Fin d) → Fin (J p)) R :=
  Matrix.of fun i j ↦
    A.prefixMat d le_rfl i j ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩

@[simp, grind =] theorem evalMatrix_apply [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (A : TTMatrix d I J r R) (i : (p : Fin d) → Fin (I p)) (j : (p : Fin d) → Fin (J p)) :
    A.evalMatrix i j =
      A.prefixMat d le_rfl i j ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

/-- Paired-mode `2d`-way tensor evaluation of a `TTMatrix` at `(i_1, j_1, …, i_d, j_d)`. -/
def evalTensor2N [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] (A : TTMatrix d I J r R)
    (ij : (p : Fin d) → Fin (I p) × Fin (J p)) : R :=
  A.evalMatrix (fun p ↦ (ij p).1) (fun p ↦ (ij p).2)

@[simp, grind =] theorem evalTensor2N_apply [Semiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (A : TTMatrix d I J r R) (ij : (p : Fin d) → Fin (I p) × Fin (J p)) :
    A.evalTensor2N ij = A.evalMatrix (fun p ↦ (ij p).1) (fun p ↦ (ij p).2) := by rfl

end SliceAndEval
end TTMatrix

end Papers.arxiv_2012_11228
