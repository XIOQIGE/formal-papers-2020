module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Generalized Ihara–Bass Formula and Spectral Transfer (Sections C & D)

This module formalizes Appendix C and Appendix D of Mohanty–O'Donnell–Paredes (STACS 2020):

* **Per-group adjacency decomposition**: `groupAdjMatrix` decomposes `instanceAdjMatrix A H ξ`
  into `c` block-diagonal signed copies `M_j` of the two-eigenvalue atoms `A j`, each satisfying
  `M_j² = (λ₁ + λ₂) M_j - (λ₁ λ₂) I`.
* **Nomadic polynomials and walks (Claim 39)**: `nomadicPoly`, `nomadicWalkWeight`, and
  `nomadicPoly_aeval_eq_walkWeight` showing `p_k(A_I)_{u, v}` equals the total weight of length-`k`
  nomadic walks from `u` to `v`.
* **Jacobi's formula (Proposition 40 & Corollary 41)**: `hasDerivAt_log_det` via
  `TauCeti.Analysis.Calculus.FDeriv.Det.Basic`, and the power-series expansion of
  `-t · (d/dt) log det(I - t H)`.
* **Generating function recurrence (Lemma 42 & Corollary 43)**: `deformedLaplacian`,
  `nomadicGenFun`, and `deformedLaplacian_mul_nomadicGenFun`.
* **Generalized Ihara–Bass formula (Theorem 21 / Theorem 38)**: proved unconditionally in both
  cleared-denominator polynomial form (`ihara_bass_poly`, `ihara_bass_real`, `ihara_bass_complex`)
  and rational/`zpow` form (`ihara_bass_zpow`, with the repaired exponent
  `|V| · (c λ₂ / (λ₂ - λ₁) - 1) = n · (c m₁ - r)`), together with **Definition 44 / Corollary 45**
  (`simpleCircuits_eq_trace_formula`).
* **Deterministic spectral transfer (Section D)**: `exists_nomadic_eigenvalue_of_adj_gt`,
  `exists_nomadic_eigenvalue_of_adj_lt`, `exists_nomadic_eigenvalue_of_adj_outside_or_outlier`,
  and `spectralRadius_absBaseNomadic_eq_alphaGr` showing `ρ(|B₁|) = α_gr`.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix Matrix.Norms.Operator Polynomial Kronecker
open Matrix

/-- Growth rate `α_gr = (c - 1) (-λ₁ λ₂)` of the additive product of `c` two-eigenvalue atoms.
(Section C, Section D, Section E) -/
def alphaGr (lam₁ lam₂ : ℝ) (c : ℕ) : ℝ :=
  ((c : ℝ) - 1) * (-(lam₁ * lam₂))

theorem alphaGr_eq (lam₁ lam₂ : ℝ) (c : ℕ) :
    alphaGr lam₁ lam₂ c = ((c : ℝ) - 1) * (-(lam₁ * lam₂)) := by
  unfold alphaGr; rfl

/-- Spectral half-width `r_X = 2 √α_gr` of the infinite additive product `X`. (Section E) -/
noncomputable def rX (lam₁ lam₂ : ℝ) (c : ℕ) : ℝ :=
  2 * Real.sqrt (alphaGr lam₁ lam₂ c)

theorem rX_eq (lam₁ lam₂ : ℝ) (c : ℕ) :
    rX lam₁ lam₂ c = 2 * Real.sqrt (alphaGr lam₁ lam₂ c) := by
  unfold rX; rfl

/-! ### Sylvester's determinant identity for rectangular matrices -/

/-- Sylvester's determinant identity `det (1 - P * Q) = det (1 - Q * P)` over any commutative
ring `K` and finite index types `α, β`. -/
theorem det_one_sub_mul_comm {α β K : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing K]
    (P : Matrix α β K) (Q : Matrix β α K) :
    (1 - P * Q).det = (1 - Q * P).det := by
  let L₁ : Matrix (α ⊕ β) (α ⊕ β) K := Matrix.fromBlocks 1 0 Q 1
  let U₁ : Matrix (α ⊕ β) (α ⊕ β) K := Matrix.fromBlocks 1 P 0 (1 - Q * P)
  let U₂ : Matrix (α ⊕ β) (α ⊕ β) K := Matrix.fromBlocks (1 - P * Q) P 0 1
  have h1 : L₁ * U₁ = Matrix.fromBlocks 1 P Q 1 := by
    simp [L₁, U₁, Matrix.fromBlocks_multiply]
  have h2 : U₂ * L₁ = Matrix.fromBlocks 1 P Q 1 := by
    simp [U₂, L₁, Matrix.fromBlocks_multiply]
  have hdet1 : (L₁ * U₁).det = (1 - Q * P).det := by
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
    simp only [Matrix.det_one, one_mul, mul_one]
  have hdet2 : (U₂ * L₁).det = (1 - P * Q).det := by
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
    simp only [Matrix.det_one, mul_one]
  rw [← hdet2, h2, ← h1, hdet1]

/-! ### Per-group adjacency matrices and atom conjugation -/

/-- Adjacency matrix `M_j` contributed by constraint group `j : Fin c` in the lifted instance
`A(H, ξ)`. -/
def groupAdjMatrix {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (j : Fin c) :
    Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
  Matrix.of fun u v ↦
    if H u.1 j u.2 = H v.1 j v.2 then
      signedAtomWeight A ξ j (H u.1 j u.2) u.1 v.1
    else 0

theorem groupAdjMatrix_apply {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (j : Fin c) (u v : Fin r × Fin n) :
    groupAdjMatrix A H ξ j u v =
      if H u.1 j u.2 = H v.1 j v.2 then
        signedAtomWeight A ξ j (H u.1 j u.2) u.1 v.1
      else 0 := by
  unfold groupAdjMatrix
  rfl

theorem sum_groupAdjMatrix {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    ∑ j : Fin c, groupAdjMatrix A H ξ j = instanceAdjMatrix A H ξ := by
  ext u v
  simp [Matrix.sum_apply, groupAdjMatrix_apply, instanceAdjMatrix_apply]

/-- Lift permutation equivalence `(i, a) ↦ (i, H i j a)` aligning vertices with constraint
copies in group `j`. -/
def groupCopyEquiv {r c n : ℕ} (H : ConstraintLift r c n) (j : Fin c) :
    (Fin r × Fin n) ≃ (Fin r × Fin n) where
  toFun u := (u.1, H u.1 j u.2)
  invFun u := (u.1, (H u.1 j).symm u.2)
  left_inv u := by simp
  right_inv u := by simp

/-- Diagonal sign matrix `D_j` assigning `ξ(j, H u.1 j u.2, u.1)` to vertex `u`. -/
def groupSignDiag {r c n : ℕ} (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (j : Fin c) : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
  Matrix.diagonal fun u ↦ ((ξ (j, H u.1 j u.2) u.1 : ℤ) : ℝ)

theorem groupSignDiag_mul_self {r c n : ℕ} (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (j : Fin c) : groupSignDiag H ξ j * groupSignDiag H ξ j = 1 := by
  rw [groupSignDiag, Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rcases Int.units_eq_one_or (ξ (j, H u.1 j u.2) u.1) with h | h <;> simp [h]
  · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]

/-- Each per-group adjacency matrix `M_j` is orthogonally conjugate to `A j ⊗ₖ I_n`. -/
theorem groupAdjMatrix_eq_conj {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (j : Fin c) :
    groupAdjMatrix A H ξ j =
      groupSignDiag H ξ j *
        (Matrix.reindex (groupCopyEquiv H j).symm (groupCopyEquiv H j).symm
          (A j ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))) *
        groupSignDiag H ξ j := by
  ext u v
  simp only [groupAdjMatrix_apply, groupSignDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, groupCopyEquiv,
    Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Matrix.one_apply, signedAtomWeight_eq]
  by_cases hH : H u.1 j u.2 = H v.1 j v.2
  · simp only [hH, ite_true, mul_one]
    ring
  · simp [hH]

private lemma reindex_mul_eq {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (e : α ≃ β) (X Y : Matrix α α R) :
    Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ X (e.symm i) k * Y k (e.symm j))

private lemma reindex_one_eq {α β R : Type*} [DecidableEq α] [DecidableEq β] [Zero R] [One R]
    (e : α ≃ β) : Matrix.reindex e e (1 : Matrix α α R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma reindex_add_eq {α β R : Type*} [Add R] (e : α ≃ β) (X Y : Matrix α α R) :
    Matrix.reindex e e (X + Y) = Matrix.reindex e e X + Matrix.reindex e e Y := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma reindex_sub_eq {α β R : Type*} [Sub R] (e : α ≃ β) (X Y : Matrix α α R) :
    Matrix.reindex e e (X - Y) = Matrix.reindex e e X - Matrix.reindex e e Y := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma reindex_smul_eq {α β R : Type*} [SMul R R] (e : α ≃ β) (a : R) (X : Matrix α α R) :
    Matrix.reindex e e (a • X) = a • Matrix.reindex e e X := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Each per-group adjacency matrix `M_j` satisfies the exact same quadratic identity
`M_j² = (λ₁ + λ₂) M_j - (λ₁ λ₂) I` as the two-eigenvalue atom `A j`. -/
theorem groupAdjMatrix_sq_eq {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (j : Fin c) :
    groupAdjMatrix A H ξ j * groupAdjMatrix A H ξ j =
      (lam₁ + lam₂) • groupAdjMatrix A H ξ j -
        (lam₁ * lam₂) • (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) := by
  set D := groupSignDiag H ξ j
  set e := (groupCopyEquiv H j).symm
  set B := A j ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  have hDD : D * D = 1 := groupSignDiag_mul_self H ξ j
  have hM : groupAdjMatrix A H ξ j = D * Matrix.reindex e e B * D :=
    groupAdjMatrix_eq_conj A H ξ j
  have hBsq : B * B = (lam₁ + lam₂) • B - (lam₁ * lam₂) • 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, (hA j).sq_eq]
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    simp only [B, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases ha : a₁ = a₂ <;> by_cases hi : i₁ = i₂ <;> simp [ha, hi]
  calc
    groupAdjMatrix A H ξ j * groupAdjMatrix A H ξ j
        = D * (Matrix.reindex e e B * (D * D) * Matrix.reindex e e B) * D := by
          rw [hM]; simp only [Matrix.mul_assoc]
    _ = D * Matrix.reindex e e (B * B) * D := by
          rw [hDD, Matrix.mul_one, reindex_mul_eq]
    _ = D * ((lam₁ + lam₂) • Matrix.reindex e e B - (lam₁ * lam₂) • 1) * D := by
          rw [hBsq, reindex_sub_eq, reindex_smul_eq, reindex_smul_eq, reindex_one_eq]
    _ = (lam₁ + lam₂) • (D * Matrix.reindex e e B * D) - (lam₁ * lam₂) • (D * D) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
    _ = (lam₁ + lam₂) • groupAdjMatrix A H ξ j - (lam₁ * lam₂) • 1 := by
          rw [hDD, hM]

theorem groupAdjMatrix_diag_zero {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (j : Fin c) (u : Fin r × Fin n) :
    groupAdjMatrix A H ξ j u u = 0 := by
  simp [groupAdjMatrix_apply, signedAtomWeight_eq, (hA j).diag_zero]

/-- Determinant of `I + t • M_j` equals `(1 + λ₁ t)^{n m₁} (1 + λ₂ t)^{n m₂}`. -/
theorem det_one_add_smul_groupAdjMatrix {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (j : Fin c) (t : ℝ) :
    (1 + t • groupAdjMatrix A H ξ j).det =
      (1 + lam₁ * t) ^ (n * (hA j).mult₁) * (1 + lam₂ * t) ^ (n * (hA j).mult₂) := by
  set D := groupSignDiag H ξ j
  set e := (groupCopyEquiv H j).symm
  set B := A j ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  have hDD : D * D = 1 := groupSignDiag_mul_self H ξ j
  have hconj : 1 + t • groupAdjMatrix A H ξ j =
      D * Matrix.reindex e e (1 + t • B) * D := by
    rw [groupAdjMatrix_eq_conj, reindex_add_eq, reindex_one_eq, reindex_smul_eq,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hDD]
  have hdetD2 : D.det * D.det = 1 := by
    rw [← Matrix.det_mul, hDD, Matrix.det_one]
  rw [hconj, Matrix.det_mul, Matrix.det_mul]
  calc
    D.det * (Matrix.reindex e e (1 + t • B)).det * D.det
        = (D.det * D.det) * (Matrix.reindex e e (1 + t • B)).det := by ring
    _ = (1 + t • B).det := by rw [hdetD2, one_mul, Matrix.det_reindex_self]
    _ = (1 + lam₁ * t) ^ (n * (hA j).mult₁) * (1 + lam₂ * t) ^ (n * (hA j).mult₂) := by
        have hH := (hA j).isHermitian
        let U : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
        have hspec : A j = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
        have hUUT : U * Uᵀ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using
            Unitary.coe_mul_star_self hH.eigenvectorUnitary
        let Q : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
          U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
        let QT : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
          Uᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
        have hQQT : Q * QT = 1 := by
          rw [← Matrix.mul_kronecker_mul, hUUT, Matrix.mul_one, Matrix.one_kronecker_one]
        have hdetQ : Q.det * QT.det = 1 := by
          rw [← Matrix.det_mul, hQQT, Matrix.det_one]
        let diagM : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
          Matrix.diagonal fun p ↦ 1 + t * hH.eigenvalues p.1
        have hBdiag : 1 + t • B = Q * diagM * QT := by
          have hBspec : B = Q * (Matrix.diagonal hH.eigenvalues ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
              * QT := by
            simp only [B, Q, QT, hspec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
          have hdiag_eq : 1 + t • (Matrix.diagonal hH.eigenvalues ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)) = diagM := by
            ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
              Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, diagM]
            by_cases hi : i₁ = i₂ <;> by_cases ha : a₁ = a₂ <;> simp [hi, ha]
          rw [hBspec, ← hdiag_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
            Matrix.mul_smul, Matrix.smul_mul, hQQT]
        rw [hBdiag, Matrix.det_mul, Matrix.det_mul]
        calc
          Q.det * diagM.det * QT.det = (Q.det * QT.det) * diagM.det := by ring
          _ = diagM.det := by rw [hdetQ, one_mul]
          _ = ∏ p : Fin r × Fin n, (1 + t * hH.eigenvalues p.1) := by
              rw [Matrix.det_diagonal]
          _ = (∏ i : Fin r, (1 + t * hH.eigenvalues i)) ^ n := by
              rw [Fintype.prod_prod_type_right]
              simp [Finset.prod_const]
          _ = ((1 + lam₁ * t) ^ (hA j).mult₁ * (1 + lam₂ * t) ^ (hA j).mult₂) ^ n := by
              congr 1
              let s₁ := Finset.univ.filter fun i : Fin r ↦ hH.eigenvalues i = lam₁
              let s₂ := Finset.univ.filter fun i : Fin r ↦ hH.eigenvalues i = lam₂
              have hdisj : Disjoint s₁ s₂ := by
                rw [Finset.disjoint_filter]
                intro i _ h1 h2
                exact (hA j).ne (h1.symm.trans h2)
              have hunion : s₁ ∪ s₂ = Finset.univ := by
                ext i; simp [s₁, s₂, (hA j).eigenvalues_mem i]
              rw [← hunion, Finset.prod_union hdisj]
              have hp1 : ∏ i ∈ s₁, (1 + t * hH.eigenvalues i) = (1 + lam₁ * t) ^ (hA j).mult₁ := by
                have hconst : ∏ i ∈ s₁, (1 + t * hH.eigenvalues i) =
                    ∏ _ ∈ s₁, (1 + lam₁ * t) := by
                  refine Finset.prod_congr rfl fun i hi ↦ ?_
                  rw [(Finset.mem_filter.mp hi).2, mul_comm]
                rw [hconst, Finset.prod_const, (hA j).mult₁_eq_card]
              have hp2 : ∏ i ∈ s₂, (1 + t * hH.eigenvalues i) = (1 + lam₂ * t) ^ (hA j).mult₂ := by
                have hconst : ∏ i ∈ s₂, (1 + t * hH.eigenvalues i) =
                    ∏ _ ∈ s₂, (1 + lam₂ * t) := by
                  refine Finset.prod_congr rfl fun i hi ↦ ?_
                  rw [(Finset.mem_filter.mp hi).2, mul_comm]
                rw [hconst, Finset.prod_const, (hA j).mult₂_eq_card]
              rw [hp1, hp2]
          _ = (1 + lam₁ * t) ^ (n * (hA j).mult₁) * (1 + lam₂ * t) ^ (n * (hA j).mult₂) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ n, mul_comm _ n]

/-! ### Group-indexed nomadic matrix and Sylvester factorization `B = R * S` -/

/-- The `(|V| c) × (|V| c)` group-indexed nomadic walk operator `B̃` whose `((u, j₁), (v, j₂))`
entry is `(M_{j₂})_{u, v}` when `j₁ ≠ j₂` and `0` when `j₁ = j₂`. -/
def groupNomadicMatrix {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    Matrix ((Fin r × Fin n) × Fin c) ((Fin r × Fin n) × Fin c) ℝ :=
  Matrix.of fun p q ↦ if p.2 ≠ q.2 then groupAdjMatrix A H ξ q.2 p.1 q.1 else 0

/-- Dart-to-(vertex, group) incidence matrix `R` in the factorization `B = R * S`. -/
private def dartTargetMat {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) :
    Matrix (InstanceDart (n := n) A) ((Fin r × Fin n) × Fin c) ℝ :=
  Matrix.of fun d p ↦ if d.tgtVertex H = p.1 ∧ d.grp = p.2 then 1 else 0

/-- (Vertex, group)-to-dart weighted incidence matrix `S` in `B = R * S`. -/
private def dartSourceMat {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    Matrix ((Fin r × Fin n) × Fin c) (InstanceDart (n := n) A) ℝ :=
  Matrix.of fun p d ↦ if p.1 = d.srcVertex H ∧ p.2 ≠ d.grp then d.weight ξ else 0

private theorem dartTargetMat_mul_dartSourceMat {r c n : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (H : ConstraintLift r c n)
    (ξ : SignAssignment r c n) :
    dartTargetMat A H * dartSourceMat A H ξ = nomadicMatrix A H ξ := by
  ext d₁ d₂
  simp only [Matrix.mul_apply, dartTargetMat, dartSourceMat, Matrix.of_apply, nomadicMatrix_apply]
  rw [Finset.sum_eq_single (d₁.tgtVertex H, d₁.grp)]
  · simp
  · intro p _ hne
    have hfalse : ¬(d₁.tgtVertex H = p.1 ∧ d₁.grp = p.2) := by
      rintro ⟨h1, h2⟩
      exact hne (Prod.ext h1.symm h2.symm)
    simp [hfalse]
  · simp

private theorem dartSourceMat_mul_dartTargetMat {r c n : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (H : ConstraintLift r c n)
    (ξ : SignAssignment r c n) :
    dartSourceMat A H ξ * dartTargetMat A H = groupNomadicMatrix A H ξ := by
  ext ⟨u, j₁⟩ ⟨v, j₂⟩
  simp only [Matrix.mul_apply, dartSourceMat, dartTargetMat, Matrix.of_apply, groupNomadicMatrix,
    groupAdjMatrix_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [ne_eq, not_true_eq_false, ite_false]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hdg : d.grp = j₁ <;> simp [hdg, Ne.symm]
  · simp only [ne_eq, hj, not_false_eq_true, ite_true]
    by_cases hH : H u.1 j₂ u.2 = H v.1 j₂ v.2
    · by_cases hnz : A j₂ u.1 v.1 ≠ 0
      · let d₀ : InstanceDart (n := n) A := ⟨j₂, H u.1 j₂ u.2, u.1, v.1, hnz⟩
        rw [Finset.sum_eq_single d₀]
        · have hsrc : d₀.srcVertex H = u := by
            rw [InstanceDart.srcVertex_eq]
            exact Prod.ext rfl (by simp [d₀])
          have htgt : d₀.tgtVertex H = v := by
            rw [InstanceDart.tgtVertex_eq]
            exact Prod.ext rfl (by simp [d₀, hH])
          rw [hsrc, htgt, InstanceDart.weight_eq]
          simp [d₀, hj, hH]
        · intro d _ hne
          have hfalse : ¬((u = d.srcVertex H ∧ j₁ ≠ d.grp) ∧
              (d.tgtVertex H = v ∧ d.grp = j₂)) := by
            rintro ⟨⟨hsrc, _⟩, ⟨htgt, hgrp⟩⟩
            rw [InstanceDart.srcVertex_eq] at hsrc
            rw [InstanceDart.tgtVertex_eq] at htgt
            apply hne
            have hs : d.src = u.1 := (congr_arg Prod.fst hsrc).symm
            have ht : d.tgt = v.1 := congr_arg Prod.fst htgt
            have hc : (H d.src d.grp).symm d.copy = u.2 := (congr_arg Prod.snd hsrc).symm
            have hcopy : d.copy = H u.1 j₂ u.2 := by
              rw [hs, hgrp] at hc
              exact (Equiv.symm_apply_eq _).mp hc
            exact InstanceDart.ext hgrp hcopy hs ht
          by_cases h1 : u = d.srcVertex H ∧ j₁ ≠ d.grp
          · by_cases h2 : d.tgtVertex H = v ∧ d.grp = j₂
            · exact absurd ⟨h1, h2⟩ hfalse
            · simp [h1, h2]
          · simp [h1]
        · simp
      · push Not at hnz
        simp only [hH, ite_true, signedAtomWeight_eq, hnz, mul_zero]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        by_cases h1 : u = d.srcVertex H ∧ j₁ ≠ d.grp
        · by_cases h2 : d.tgtVertex H = v ∧ d.grp = j₂
          · exfalso
            have h1s := h1.1
            have h2t := h2.1
            rw [InstanceDart.srcVertex_eq] at h1s
            rw [InstanceDart.tgtVertex_eq] at h2t
            have hs : d.src = u.1 := (congr_arg Prod.fst h1s).symm
            have ht : d.tgt = v.1 := congr_arg Prod.fst h2t
            exact d.nonzero (by rw [h2.2, hs, ht]; exact hnz)
          · simp [h1, h2]
        · simp [h1]
    · simp only [hH, ite_false]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases h1 : u = d.srcVertex H ∧ j₁ ≠ d.grp
      · by_cases h2 : d.tgtVertex H = v ∧ d.grp = j₂
        · exfalso
          have h1s := h1.1
          have h2t := h2.1
          rw [InstanceDart.srcVertex_eq] at h1s
          rw [InstanceDart.tgtVertex_eq] at h2t
          have hs : d.src = u.1 := (congr_arg Prod.fst h1s).symm
          have ht : d.tgt = v.1 := congr_arg Prod.fst h2t
          have hc1 : (H d.src d.grp).symm d.copy = u.2 := (congr_arg Prod.snd h1s).symm
          have hc2 : (H d.tgt d.grp).symm d.copy = v.2 := congr_arg Prod.snd h2t
          rw [hs, h2.2] at hc1
          rw [ht, h2.2] at hc2
          exact hH (((Equiv.symm_apply_eq _).mp hc1).symm.trans ((Equiv.symm_apply_eq _).mp hc2))
        · simp [h1, h2]
      · simp [h1]

/-- Sylvester equivalence between the dart nomadic walk matrix `B` and the group-indexed nomadic
matrix `B̃`: `det (1 - t • B) = det (1 - t • B̃)` for all `t ∈ ℝ`. -/
theorem det_one_sub_smul_nomadicMatrix_eq_group {r c n : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (H : ConstraintLift r c n)
    (ξ : SignAssignment r c n) (t : ℝ) :
    (1 - t • nomadicMatrix A H ξ).det = (1 - t • groupNomadicMatrix A H ξ).det := by
  have h1 : t • nomadicMatrix A H ξ = (t • dartTargetMat A H) * dartSourceMat A H ξ := by
    rw [Matrix.smul_mul, dartTargetMat_mul_dartSourceMat]
  have h2 : t • groupNomadicMatrix A H ξ = dartSourceMat A H ξ * (t • dartTargetMat A H) := by
    rw [Matrix.mul_smul, dartSourceMat_mul_dartTargetMat]
  rw [h1, h2]
  exact det_one_sub_mul_comm (t • dartTargetMat A H) (dartSourceMat A H ξ)

/-! ### Deformed Laplacian and Generalized Ihara–Bass Formula (Theorems 21 & 38) -/

/-- The deformed Laplacian `L(t) = I - t A + (λ₁ + λ₂) t I + α_gr t² I` of the lifted instance.
(Theorem 21 / Theorem 38) -/
def deformedLaplacian {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (lam₁ lam₂ t : ℝ) :
    Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
  (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) - t • instanceAdjMatrix A H ξ +
    ((lam₁ + lam₂) * t + alphaGr lam₁ lam₂ c * t ^ 2) •
      (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)

theorem deformedLaplacian_eq {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (lam₁ lam₂ t : ℝ) :
    deformedLaplacian A H ξ lam₁ lam₂ t =
      (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) - t • instanceAdjMatrix A H ξ +
        ((lam₁ + lam₂) * t + alphaGr lam₁ lam₂ c * t ^ 2) •
          (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) := by
  unfold deformedLaplacian
  rfl

/-- All atoms in a family sharing the same two distinct eigenvalues have the same multiplicities
`m₁, m₂`. -/
theorem mult₁_eq_of_shared_eigenvalues {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (j₁ j₂ : Fin c) :
    (hA j₁).mult₁ = (hA j₂).mult₁ := by
  have h1 := (hA j₁).mult₁_eq_formula
  have h2 := (hA j₂).mult₁_eq_formula
  exact Nat.cast_injective (R := ℝ) (h1.trans h2.symm)

theorem mult₂_eq_of_shared_eigenvalues {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (j₁ j₂ : Fin c) :
    (hA j₁).mult₂ = (hA j₂).mult₂ := by
  have h1 := (hA j₁).mult₂_eq_formula
  have h2 := (hA j₂).mult₂_eq_formula
  exact Nat.cast_injective (R := ℝ) (h1.trans h2.symm)

/-- Core cleared-denominator Ihara–Bass identity for any `t : ℝ` with `(1 + λ₁ t)(1 + λ₂ t) ≠ 0`. -/
private theorem ihara_bass_real_of_ne_zero {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) {t : ℝ}
    (hs : (1 + lam₁ * t) * (1 + lam₂ * t) ≠ 0) :
    (1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) * (1 - t • nomadicMatrix A H ξ).det =
      (1 + lam₁ * t) ^ (∑ j : Fin c, n * (hA j).mult₁) *
        (1 + lam₂ * t) ^ (∑ j : Fin c, n * (hA j).mult₂) *
        (deformedLaplacian A H ξ lam₁ lam₂ t).det := by
  rw [det_one_sub_smul_nomadicMatrix_eq_group]
  set s : ℝ := (1 + lam₁ * t) * (1 + lam₂ * t)
  let M : Fin c → Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ := groupAdjMatrix A H ξ
  let Dblock : Fin c → Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
    fun j ↦ 1 + t • M j
  let DinvBlock : Fin c → Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
    fun j ↦ s⁻¹ • ((1 + (lam₁ + lam₂) * t) • 1 - t • M j)
  have hDinv_mul : ∀ j, Dblock j * DinvBlock j = 1 := by
    intro j
    have hsq := groupAdjMatrix_sq_eq hA H ξ j
    have h1 : (1 + t • M j) * ((1 + (lam₁ + lam₂) * t) • 1 - t • M j) = s • 1 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, smul_smul, hsq]
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, s]
      ring
    rw [show Dblock j * DinvBlock j = s⁻¹ • ((1 + t • M j) *
        ((1 + (lam₁ + lam₂) * t) • 1 - t • M j)) from by simp [Dblock, DinvBlock],
      h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  let D : Matrix ((Fin r × Fin n) × Fin c) ((Fin r × Fin n) × Fin c) ℝ :=
    Matrix.blockDiagonal Dblock
  let Dinv : Matrix ((Fin r × Fin n) × Fin c) ((Fin r × Fin n) × Fin c) ℝ :=
    Matrix.blockDiagonal DinvBlock
  have hDDinv : D * Dinv = 1 := by
    ext ⟨u, j₁⟩ ⟨v, j₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [D, Dinv, Matrix.blockDiagonal_apply, Matrix.one_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      have hinner : ∀ w : Fin r × Fin n,
          ∑ j : Fin c, (if j₁ = j then Dblock j₁ u w else 0) *
            (if j = j₁ then DinvBlock j w v else 0) =
          Dblock j₁ u w * DinvBlock j₁ w v := by
        intro w
        rw [Finset.sum_eq_single j₁]
        · simp
        · intro j _ hne; simp [hne]
        · simp
      simp_rw [hinner]
      have hmul : ∑ w : Fin r × Fin n, Dblock j₁ u w * DinvBlock j₁ w v =
          (Dblock j₁ * DinvBlock j₁) u v := rfl
      rw [hmul, hDinv_mul j₁, Matrix.one_apply]
      simp [Prod.mk.injEq]
    · simp only [Prod.mk.injEq, hj, and_false, ite_false]
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : j₁ = j
      · subst h1; simp [hj]
      · simp [h1]
  let U : Matrix ((Fin r × Fin n) × Fin c) (Fin r × Fin n) ℝ :=
    Matrix.of fun p w ↦ if p.1 = w then 1 else 0
  let W : Matrix (Fin r × Fin n) ((Fin r × Fin n) × Fin c) ℝ :=
    Matrix.of fun w q ↦ M q.2 w q.1
  have hUW : U * W = Matrix.of fun p q ↦ M q.2 p.1 q.1 := by
    ext ⟨u, j₁⟩ ⟨v, j₂⟩
    simp only [Matrix.mul_apply, U, W, Matrix.of_apply]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hne; simp [hne.symm]
    · simp
  have hfactor : 1 - t • groupNomadicMatrix A H ξ = D * (1 - (t • (Dinv * U)) * W) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_smul, ← Matrix.mul_assoc,
      hDDinv, Matrix.one_mul, Matrix.smul_mul, hUW]
    ext ⟨u, j₁⟩ ⟨v, j₂⟩
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, groupNomadicMatrix,
      Matrix.of_apply, D, Matrix.blockDiagonal_apply, Dblock, Matrix.add_apply, smul_eq_mul]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [ite_true, ne_eq, not_true_eq_false, ite_false, mul_zero, sub_zero,
        Prod.mk.injEq, and_true, M]
      ring
    · simp only [hj, ite_false, ite_true, ne_eq, not_false_eq_true, Prod.mk.injEq, and_false, M]
  have hWDU : W * (Dinv * U) =
      s⁻¹ • (instanceAdjMatrix A H ξ + ((c : ℝ) * (lam₁ * lam₂) * t) • 1) := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [W, Matrix.of_apply]
    have hinner : ∀ (w : Fin r × Fin n) (j : Fin c),
        (Dinv * U) (w, j) v = DinvBlock j w v := by
      intro w j
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Dinv, U, Matrix.blockDiagonal_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; simp [hne.symm]
        · simp
      · intro w' _ hne; simp [hne]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hMDinv : ∀ j : Fin c,
        M j * DinvBlock j = s⁻¹ • (M j + (lam₁ * lam₂ * t) • 1) := by
      intro j
      have hsq := groupAdjMatrix_sq_eq hA H ξ j
      rw [show M j * DinvBlock j = s⁻¹ • (M j * ((1 + (lam₁ + lam₂) * t) • 1 - t • M j)) from by
        simp [DinvBlock]]
      congr 1
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hsq]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hterm : ∀ j : Fin c,
        ∑ w : Fin r × Fin n, M j u w * DinvBlock j w v =
          s⁻¹ * (M j u v + lam₁ * lam₂ * t * (1 : Matrix _ _ ℝ) u v) := by
      intro j
      have h1 : ∑ w : Fin r × Fin n, M j u w * DinvBlock j w v = (M j * DinvBlock j) u v := rfl
      rw [h1, hMDinv j]
      simp [Matrix.smul_apply, Matrix.add_apply]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsumM : ∑ j : Fin c, M j u v = instanceAdjMatrix A H ξ u v := by
      rw [← sum_groupAdjMatrix A H ξ, Matrix.sum_apply]
    simp only [hsumM, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hschur : 1 - W * (t • (Dinv * U)) = s⁻¹ • deformedLaplacian A H ξ lam₁ lam₂ t := by
    rw [Matrix.mul_smul, hWDU, smul_smul, mul_comm t s⁻¹, ← smul_smul]
    ext u v
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      deformedLaplacian_eq, alphaGr_eq, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      simp only [ite_true, mul_one]
      have h : s * (1 - s⁻¹ * (t * (instanceAdjMatrix A H ξ u u +
          (c : ℝ) * (lam₁ * lam₂) * t))) =
          s * (s⁻¹ * (1 - t * instanceAdjMatrix A H ξ u u +
            ((lam₁ + lam₂) * t + ((c : ℝ) - 1) * -(lam₁ * lam₂) * t ^ 2))) := by
        field_simp [hs]
        simp only [s]
        ring
      exact mul_left_cancel₀ hs h
    · simp only [huv, ite_false, mul_zero]
      ring
  have hdetD : D.det = (1 + lam₁ * t) ^ (∑ j : Fin c, n * (hA j).mult₁) *
      (1 + lam₂ * t) ^ (∑ j : Fin c, n * (hA j).mult₂) := by
    rw [Matrix.det_blockDiagonal]
    have hcongr : ∀ j : Fin c, (Dblock j).det =
        (1 + lam₁ * t) ^ (n * (hA j).mult₁) * (1 + lam₂ * t) ^ (n * (hA j).mult₂) :=
      fun j ↦ det_one_add_smul_groupAdjMatrix hA H ξ j t
    simp_rw [hcongr]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hdet_schur : (1 - (t • (Dinv * U)) * W).det =
      (s⁻¹) ^ (r * n) * (deformedLaplacian A H ξ lam₁ lam₂ t).det := by
    rw [det_one_sub_mul_comm, hschur, Matrix.det_smul, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  rw [hfactor, Matrix.det_mul, hdetD, hdet_schur]
  have hpow : (1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) * (s⁻¹) ^ (r * n) = 1 := by
    rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hs, one_pow]
  calc
    (1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) *
        ((1 + lam₁ * t) ^ (∑ j : Fin c, n * (hA j).mult₁) *
          (1 + lam₂ * t) ^ (∑ j : Fin c, n * (hA j).mult₂) *
          ((s⁻¹) ^ (r * n) * (deformedLaplacian A H ξ lam₁ lam₂ t).det))
        = ((1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) * (s⁻¹) ^ (r * n)) *
            ((1 + lam₁ * t) ^ (∑ j : Fin c, n * (hA j).mult₁) *
              (1 + lam₂ * t) ^ (∑ j : Fin c, n * (hA j).mult₂) *
              (deformedLaplacian A H ξ lam₁ lam₂ t).det) := by ring
    _ = (1 + lam₁ * t) ^ (∑ j : Fin c, n * (hA j).mult₁) *
          (1 + lam₂ * t) ^ (∑ j : Fin c, n * (hA j).mult₂) *
          (deformedLaplacian A H ξ lam₁ lam₂ t).det := by rw [hpow, one_mul]

/-- Auxiliary: if two real polynomials agree at all `t : ℝ` outside a finite set, they are equal. -/
private theorem polynomial_eq_of_cofinite_eval_eq {P Q : ℝ[X]} {S : Finset ℝ}
    (h : ∀ t : ℝ, t ∉ S → P.eval t = Q.eval t) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let bad : Finset ℝ := S ∪ (P - Q).roots.toFinset
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
    by_contra hall
    push Not at hall
    exact Set.infinite_univ (bad.finite_toSet.subset fun x _ ↦ hall x)
  have htS : t ∉ S := fun h1 ↦ ht (Finset.mem_union_left _ h1)
  have htR : t ∉ (P - Q).roots := fun h1 ↦
    ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h1))
  have hev : (P - Q).eval t = 0 := by
    rw [Polynomial.eval_sub, h t htS, sub_self]
  exact htR ((Polynomial.mem_roots hsub).mpr hev)

private theorem det_map_polynomial {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ[X]) (t : ℝ) :
    (M.det).eval t = (M.map (Polynomial.evalRingHom t)).det := by
  simpa using (Polynomial.evalRingHom t).map_det M

/-- **Theorem 21 / Theorem 38 (Polynomial Ihara–Bass Formula)**: exact identity in `ℝ[X]`
valid for all `r, c, n` and every lifted instance of two-eigenvalue atoms. -/
theorem ihara_bass_poly {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    ((1 + Polynomial.C lam₁ * Polynomial.X) ^ (r * n) *
        (1 + Polynomial.C lam₂ * Polynomial.X) ^ (r * n)) *
      ((1 : Matrix (InstanceDart (n := n) A) (InstanceDart (n := n) A) ℝ[X]) -
        (Polynomial.X : ℝ[X]) • (nomadicMatrix A H ξ).map Polynomial.C).det =
    ((1 + Polynomial.C lam₁ * Polynomial.X) ^ (∑ j : Fin c, n * (hA j).mult₁) *
        (1 + Polynomial.C lam₂ * Polynomial.X) ^ (∑ j : Fin c, n * (hA j).mult₂)) *
      ((1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ[X]) -
        (Polynomial.X : ℝ[X]) • (instanceAdjMatrix A H ξ).map Polynomial.C +
        (Polynomial.C (lam₁ + lam₂) * Polynomial.X +
          Polynomial.C (alphaGr lam₁ lam₂ c) * Polynomial.X ^ 2) • 1).det := by
  classical
  let S : Finset ℝ := {-lam₁⁻¹, -lam₂⁻¹}
  refine polynomial_eq_of_cofinite_eval_eq (S := S) fun t ht ↦ ?_
  have hs : (1 + lam₁ * t) * (1 + lam₂ * t) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · by_cases h1 : lam₁ = 0
      · simp [h1]
      · intro h0
        have ht1 : t = -lam₁⁻¹ := by
          have : lam₁ * t = -1 := by linarith
          calc t = lam₁⁻¹ * (lam₁ * t) := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
            _ = -lam₁⁻¹ := by rw [this]; ring
        exact ht (by simp [S, ht1])
    · by_cases h2 : lam₂ = 0
      · simp [h2]
      · intro h0
        have ht2 : t = -lam₂⁻¹ := by
          have : lam₂ * t = -1 := by linarith
          calc t = lam₂⁻¹ * (lam₂ * t) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
            _ = -lam₂⁻¹ := by rw [this]; ring
        exact ht (by simp [S, ht2])
  have hev := ihara_bass_real_of_ne_zero hA H ξ hs
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, det_map_polynomial]
  have hBmap : ((1 : Matrix (InstanceDart (n := n) A) (InstanceDart (n := n) A) ℝ[X]) -
      (Polynomial.X : ℝ[X]) • (nomadicMatrix A H ξ).map Polynomial.C).map
      (Polynomial.evalRingHom t) = 1 - t • nomadicMatrix A H ξ := by
    ext d₁ d₂
    by_cases h : d₁ = d₂ <;> simp [h] <;> ring
  have hLmap : ((1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ[X]) -
      (Polynomial.X : ℝ[X]) • (instanceAdjMatrix A H ξ).map Polynomial.C +
      (Polynomial.C (lam₁ + lam₂) * Polynomial.X +
        Polynomial.C (alphaGr lam₁ lam₂ c) * Polynomial.X ^ 2) • 1).map
      (Polynomial.evalRingHom t) = deformedLaplacian A H ξ lam₁ lam₂ t := by
    ext u v
    by_cases h : u = v <;> simp [h, deformedLaplacian_eq] <;> ring
  rw [hBmap, hLmap]
  exact hev

/-- **Theorem 21 / Theorem 38 (Real cleared-denominator form)**: valid for ALL `t ∈ ℝ`. -/
theorem ihara_bass_real {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (t : ℝ) :
    (1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) * (1 - t • nomadicMatrix A H ξ).det =
      (1 + lam₁ * t) ^ (∑ j : Fin c, n * (hA j).mult₁) *
        (1 + lam₂ * t) ^ (∑ j : Fin c, n * (hA j).mult₂) *
        (deformedLaplacian A H ξ lam₁ lam₂ t).det := by
  have h := congr_arg (Polynomial.eval t) (ihara_bass_poly hA H ξ)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, det_map_polynomial] at h
  have hBmap : ((1 : Matrix (InstanceDart (n := n) A) (InstanceDart (n := n) A) ℝ[X]) -
      (Polynomial.X : ℝ[X]) • (nomadicMatrix A H ξ).map Polynomial.C).map
      (Polynomial.evalRingHom t) = 1 - t • nomadicMatrix A H ξ := by
    ext d₁ d₂
    by_cases h' : d₁ = d₂ <;> simp [h'] <;> ring
  have hLmap : ((1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ[X]) -
      (Polynomial.X : ℝ[X]) • (instanceAdjMatrix A H ξ).map Polynomial.C +
      (Polynomial.C (lam₁ + lam₂) * Polynomial.X +
        Polynomial.C (alphaGr lam₁ lam₂ c) * Polynomial.X ^ 2) • 1).map
      (Polynomial.evalRingHom t) = deformedLaplacian A H ξ lam₁ lam₂ t := by
    ext u v
    by_cases h' : u = v <;> simp [h', deformedLaplacian_eq] <;> ring
  rw [hBmap, hLmap] at h
  exact h

/-- **Theorem 21 / Theorem 38 (Repaired `zpow` form)**: when `1 + λ₁ t ≠ 0` and `1 + λ₂ t ≠ 0`
and `j₀ : Fin c`,
`(1 + λ₁ t)^{n (c m₁ - r)} (1 + λ₂ t)^{n (c m₂ - r)} det L(t) = det (I - t B)`,
where `n (c m₁ - r) = |V| (c λ₂ / (λ₂ - λ₁) - 1)` and `n (c m₂ - r) = |V| (c λ₁ / (λ₁ - λ₂) - 1)`.
-/
theorem ihara_bass_zpow {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (j₀ : Fin c) {t : ℝ}
    (h1 : 1 + lam₁ * t ≠ 0) (h2 : 1 + lam₂ * t ≠ 0) :
    (1 + lam₁ * t) ^ (((c * (hA j₀).mult₁ : ℕ) : ℤ) * (n : ℤ) - ((r * n : ℕ) : ℤ)) *
        (1 + lam₂ * t) ^ (((c * (hA j₀).mult₂ : ℕ) : ℤ) * (n : ℤ) - ((r * n : ℕ) : ℤ)) *
        (deformedLaplacian A H ξ lam₁ lam₂ t).det =
      (1 - t • nomadicMatrix A H ξ).det := by
  have hreal := ihara_bass_real hA H ξ t
  have hsum1 : ∑ j : Fin c, n * (hA j).mult₁ = c * (hA j₀).mult₁ * n := by
    have hcongr : ∀ j : Fin c, n * (hA j).mult₁ = n * (hA j₀).mult₁ := fun j ↦
      congr_arg (n * ·) (mult₁_eq_of_shared_eigenvalues hA j j₀)
    simp_rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsum2 : ∑ j : Fin c, n * (hA j).mult₂ = c * (hA j₀).mult₂ * n := by
    have hcongr : ∀ j : Fin c, n * (hA j).mult₂ = n * (hA j₀).mult₂ := fun j ↦
      congr_arg (n * ·) (mult₂_eq_of_shared_eigenvalues hA j j₀)
    simp_rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hsum1, hsum2] at hreal
  have hp1 : (1 + lam₁ * t) ^ (r * n) ≠ 0 := pow_ne_zero _ h1
  have hp2 : (1 + lam₂ * t) ^ (r * n) ≠ 0 := pow_ne_zero _ h2
  have hz1 : (1 + lam₁ * t) ^ (((c * (hA j₀).mult₁ : ℕ) : ℤ) * (n : ℤ) - ((r * n : ℕ) : ℤ)) =
      (1 + lam₁ * t) ^ (c * (hA j₀).mult₁ * n) / (1 + lam₁ * t) ^ (r * n) := by
    rw [zpow_sub₀ h1, ← Nat.cast_mul, zpow_natCast, zpow_natCast]
  have hz2 : (1 + lam₂ * t) ^ (((c * (hA j₀).mult₂ : ℕ) : ℤ) * (n : ℤ) - ((r * n : ℕ) : ℤ)) =
      (1 + lam₂ * t) ^ (c * (hA j₀).mult₂ * n) / (1 + lam₂ * t) ^ (r * n) := by
    rw [zpow_sub₀ h2, ← Nat.cast_mul, zpow_natCast, zpow_natCast]
  rw [hz1, hz2]
  have hmul : (1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) *
      ((1 + lam₁ * t) ^ (c * (hA j₀).mult₁ * n) / (1 + lam₁ * t) ^ (r * n) *
        ((1 + lam₂ * t) ^ (c * (hA j₀).mult₂ * n) / (1 + lam₂ * t) ^ (r * n)) *
        (deformedLaplacian A H ξ lam₁ lam₂ t).det) =
      (1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) *
        (1 - t • nomadicMatrix A H ξ).det := by
    rw [hreal]
    calc (1 + lam₁ * t) ^ (r * n) * (1 + lam₂ * t) ^ (r * n) *
          ((1 + lam₁ * t) ^ (c * (hA j₀).mult₁ * n) / (1 + lam₁ * t) ^ (r * n) *
            ((1 + lam₂ * t) ^ (c * (hA j₀).mult₂ * n) / (1 + lam₂ * t) ^ (r * n)) *
            (deformedLaplacian A H ξ lam₁ lam₂ t).det)
        = ((1 + lam₁ * t) ^ (r * n) *
            ((1 + lam₁ * t) ^ (c * (hA j₀).mult₁ * n) / (1 + lam₁ * t) ^ (r * n))) *
          ((1 + lam₂ * t) ^ (r * n) *
            ((1 + lam₂ * t) ^ (c * (hA j₀).mult₂ * n) / (1 + lam₂ * t) ^ (r * n))) *
          (deformedLaplacian A H ξ lam₁ lam₂ t).det := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hp1, mul_div_cancel₀ _ hp2]
  exact mul_left_cancel₀ (mul_ne_zero hp1 hp2) hmul

/-- Verification that the integer exponent `n (c m₁ - r)` equals the real formula
`|V| (c λ₂ / (λ₂ - λ₁) - 1)` from Section D (lines 676, 700). -/
theorem ihara_bass_exponent₁_eq {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (j₀ : Fin c) :
    ((((c * (hA j₀).mult₁ : ℕ) : ℤ) * (n : ℤ) - ((r * n : ℕ) : ℤ) : ℤ) : ℝ) =
      ((r * n : ℕ) : ℝ) * ((c : ℝ) * lam₂ / (lam₂ - lam₁) - 1) := by
  have hm := (hA j₀).mult₁_eq_formula
  push_cast
  rw [hm]
  ring

/-- Verification that the integer exponent `n (c m₂ - r)` equals the real formula
`|V| (c λ₁ / (λ₁ - λ₂) - 1)` from Section D (lines 676, 701). -/
theorem ihara_bass_exponent₂_eq {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂) (j₀ : Fin c) :
    ((((c * (hA j₀).mult₂ : ℕ) : ℤ) * (n : ℤ) - ((r * n : ℕ) : ℤ) : ℤ) : ℝ) =
      ((r * n : ℕ) : ℝ) * ((c : ℝ) * lam₁ / (lam₁ - lam₂) - 1) := by
  have hm := (hA j₀).mult₂_eq_formula
  push_cast
  rw [hm]
  ring

/-! ### Nomadic polynomials, Claim 39, Jacobi's Proposition 40, Corollaries 41, 43, 45 -/

/-- The nomadic walk polynomial sequence `p_k(x)` of Section C. -/
noncomputable def nomadicPoly (lam₁ lam₂ : ℝ) (c : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X
  | 2 => Polynomial.X ^ 2 - Polynomial.C (lam₁ + lam₂) * Polynomial.X -
      Polynomial.C ((c : ℝ) * (-(lam₁ * lam₂)))
  | k + 3 =>
      Polynomial.X * nomadicPoly lam₁ lam₂ c (k + 2) -
        Polynomial.C (lam₁ + lam₂) * nomadicPoly lam₁ lam₂ c (k + 2) -
        Polynomial.C (alphaGr lam₁ lam₂ c) * nomadicPoly lam₁ lam₂ c (k + 1)

/-- Matrix `W_k` whose `(u, v)` entry is the total weight of all length-`k` nomadic walks from
`u` to `v` in `A(H, ξ)`, defined recursively via the per-group adjacency matrices `M_j`
(where `W_{k+1} = ∑_j N_{k+1, j}` and `N_{k+1, j}` sums length-`(k+1)` nomadic walks whose last
step lies in group `j`). -/
def nomadicWalkMatrixEnd {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    ℕ → Fin c → Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ
  | 0, _ => 0
  | 1, j => groupAdjMatrix A H ξ j
  | k + 2, j =>
      groupAdjMatrix A H ξ j *
        ∑ j' ∈ Finset.univ.erase j, nomadicWalkMatrixEnd A H ξ (k + 1) j'

/-- Total length-`k` nomadic walk weight matrix: `W_0 = I`, `W_{k+1} = ∑_j N_{k+1, j}`. -/
def nomadicWalkMatrix {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    ℕ → Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ
  | 0 => 1
  | k + 1 => ∑ j : Fin c, nomadicWalkMatrixEnd A H ξ (k + 1) j

/-- **Claim 39**: For every `k : ℕ`, `p_k(A_I)` equals the matrix `W_k` of total weights of
length-`k` nomadic walks between vertices. -/
theorem nomadicPoly_aeval_eq_walkMatrix {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (k : ℕ) :
    Polynomial.aeval (instanceAdjMatrix A H ξ) (nomadicPoly lam₁ lam₂ c k) =
      nomadicWalkMatrix A H ξ k := by
  let M : Fin c → Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ := groupAdjMatrix A H ξ
  let AI := instanceAdjMatrix A H ξ
  have hsumM : ∑ j : Fin c, M j = AI := sum_groupAdjMatrix A H ξ
  have hstep1 : ∀ j : Fin c,
      M j * nomadicWalkMatrixEnd A H ξ 1 j = (lam₁ + lam₂) • M j - (lam₁ * lam₂) • 1 := by
    intro j
    simpa [nomadicWalkMatrixEnd, M] using groupAdjMatrix_sq_eq hA H ξ j
  have hstep_ge2 : ∀ (m : ℕ) (j : Fin c),
      M j * nomadicWalkMatrixEnd A H ξ (m + 2) j =
        (lam₁ + lam₂) • nomadicWalkMatrixEnd A H ξ (m + 2) j +
          (-(lam₁ * lam₂)) • ∑ j' ∈ Finset.univ.erase j, nomadicWalkMatrixEnd A H ξ (m + 1) j' := by
    intro m j
    simp only [nomadicWalkMatrixEnd]
    rw [← Matrix.mul_assoc, groupAdjMatrix_sq_eq hA H ξ j, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul]
    ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hrec2 : AI * nomadicWalkMatrix A H ξ 1 =
      nomadicWalkMatrix A H ξ 2 + (lam₁ + lam₂) • nomadicWalkMatrix A H ξ 1 +
        ((c : ℝ) * (-(lam₁ * lam₂))) • (1 : Matrix _ _ ℝ) := by
    rw [← hsumM, Finset.sum_mul]
    have hsplit : ∀ j : Fin c,
        M j * nomadicWalkMatrix A H ξ 1 =
          nomadicWalkMatrixEnd A H ξ 2 j + M j * nomadicWalkMatrixEnd A H ξ 1 j := by
      intro j
      simp only [nomadicWalkMatrix, nomadicWalkMatrixEnd]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Matrix.mul_add, add_comm]
    simp_rw [hsplit, Finset.sum_add_distrib, hstep1]
    have hsum_step1 : ∑ j : Fin c, ((lam₁ + lam₂) • M j - (lam₁ * lam₂) • (1 : Matrix _ _ ℝ)) =
        (lam₁ + lam₂) • AI + ((c : ℝ) * (-(lam₁ * lam₂))) • 1 := by
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hsumM, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsum_step1]
    have hW1_eq : nomadicWalkMatrix A H ξ 1 = AI := by
      change ∑ j : Fin c, M j = AI
      exact hsumM
    rw [hW1_eq]
    simp only [nomadicWalkMatrix]
    abel
  have hrec_ge3 : ∀ m : ℕ,
      AI * nomadicWalkMatrix A H ξ (m + 2) =
        nomadicWalkMatrix A H ξ (m + 3) + (lam₁ + lam₂) • nomadicWalkMatrix A H ξ (m + 2) +
          alphaGr lam₁ lam₂ c • nomadicWalkMatrix A H ξ (m + 1) := by
    intro m
    rw [← hsumM, Finset.sum_mul]
    have hsplit : ∀ j : Fin c,
        M j * nomadicWalkMatrix A H ξ (m + 2) =
          nomadicWalkMatrixEnd A H ξ (m + 3) j + M j * nomadicWalkMatrixEnd A H ξ (m + 2) j := by
      intro j
      simp only [nomadicWalkMatrix, nomadicWalkMatrixEnd]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Matrix.mul_add, add_comm]
    simp_rw [hsplit, Finset.sum_add_distrib, hstep_ge2]
    have hsum_rem : ∑ j : Fin c,
        ((lam₁ + lam₂) • nomadicWalkMatrixEnd A H ξ (m + 2) j +
          (-(lam₁ * lam₂)) • ∑ j' ∈ Finset.univ.erase j,
            nomadicWalkMatrixEnd A H ξ (m + 1) j') =
        (lam₁ + lam₂) • nomadicWalkMatrix A H ξ (m + 2) +
          alphaGr lam₁ lam₂ c • nomadicWalkMatrix A H ξ (m + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      congr 1
      have hdouble : ∑ j : Fin c, ∑ j' ∈ Finset.univ.erase j,
            nomadicWalkMatrixEnd A H ξ (m + 1) j' =
          ((c : ℝ) - 1) • nomadicWalkMatrix A H ξ (m + 1) := by
        have h1 : ∀ j : Fin c,
            ∑ j' ∈ Finset.univ.erase j, nomadicWalkMatrixEnd A H ξ (m + 1) j' =
              nomadicWalkMatrix A H ξ (m + 1) - nomadicWalkMatrixEnd A H ξ (m + 1) j := by
          intro j
          simp only [nomadicWalkMatrix]
          have := Finset.add_sum_erase Finset.univ (nomadicWalkMatrixEnd A H ξ (m + 1))
            (Finset.mem_univ j)
          exact eq_sub_of_add_eq' this
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ]
        simp only [nomadicWalkMatrix]
        ext u v
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hdouble, smul_smul, alphaGr]
      congr 1
      ring
    rw [hsum_rem]
    simp only [nomadicWalkMatrix]
    abel
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      match k with
      | 0 => simp [nomadicPoly, nomadicWalkMatrix]
      | 1 =>
          simp only [nomadicPoly, Polynomial.aeval_X]
          change AI = ∑ j : Fin c, M j
          exact hsumM.symm
      | 2 =>
          simp only [nomadicPoly, map_sub, map_pow, map_mul, Polynomial.aeval_X,
            Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
            smul_smul]
          have h1 : nomadicWalkMatrix A H ξ 1 = AI := by
            change ∑ j : Fin c, M j = AI
            exact hsumM
          rw [h1] at hrec2
          calc
            AI ^ 2 - (lam₁ + lam₂) • AI - ((c : ℝ) * -(lam₁ * lam₂)) • (1 : Matrix _ _ ℝ)
                = AI * AI - (lam₁ + lam₂) • AI - ((c : ℝ) * -(lam₁ * lam₂)) • 1 := by rw [sq]
            _ = nomadicWalkMatrix A H ξ 2 := by rw [hrec2]; abel
      | m + 3 =>
          simp only [nomadicPoly, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
          rw [ih (m + 2) (by omega), ih (m + 1) (by omega)]
          rw [hrec_ge3 m]
          abel

private theorem hasSum_matrix_mul_left {α : Type*} [Fintype α]
    {f : ℕ → Matrix α α ℝ} {S : Matrix α α ℝ} (C : Matrix α α ℝ) (h : HasSum f S) :
    HasSum (fun k ↦ C * f k) (C * S) :=
  h.map (AddMonoidHom.mk' (fun X ↦ C * X) fun X Y ↦ Matrix.mul_add C X Y)
    (continuous_const.matrix_mul continuous_id)

private theorem hasSum_matrix_trace {α : Type*} [Fintype α]
    {f : ℕ → Matrix α α ℝ} {S : Matrix α α ℝ} (h : HasSum f S) :
    HasSum (fun k ↦ (f k).trace) S.trace :=
  h.map (Matrix.traceLinearMap α ℝ ℝ).toAddMonoidHom continuous_id.matrix_trace

/-- **Proposition 40 (Jacobi's formula)**: if `M : ℝ → Matrix α α ℝ` has entrywise derivative `M'`
at `t` and `M t` is invertible (`(M t).det ≠ 0`), then `log |det M(s)|` (and `log det M(s)` when
`0 < det M(t)`) has derivative `tr(M' * (M t)⁻¹)` at `t`. -/
theorem hasDerivAt_log_det {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℝ → Matrix α α ℝ} {M' : Matrix α α ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) (hdet : (M t).det ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (M s).det) (Matrix.trace (M' * (M t)⁻¹)) t := by
  have hunit : IsUnit (M t).det := isUnit_iff_ne_zero.mpr hdet
  have hpi : HasFDerivAt (fun s i j ↦ M s i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (M' i j)) t :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hM i j).hasFDerivAt
  let ofCLM : (α → α → ℝ) →L[ℝ] Matrix α α ℝ :=
    (Matrix.ofContinuousLinearEquiv ℝ).toContinuousLinearMap
  have hof_apply : ∀ (X : α → α → ℝ), ofCLM X = Matrix.of X :=
    fun X ↦ congrFun (Matrix.coe_ofContinuousLinearEquiv ℝ) X
  have hM_op : HasDerivAt M M' t := by
    have h1 := (ofCLM.hasFDerivAt.comp t hpi).hasDerivAt
    have hfun : (ofCLM ∘ fun s i j ↦ M s i j) = M := by
      funext s; simp only [Function.comp_apply, hof_apply]; ext i j; rfl
    have hval : (ofCLM.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (M' i j))) 1 = M' := by
      rw [ContinuousLinearMap.comp_apply, hof_apply]
      ext i j
      simp
    rwa [hfun, hval] at h1
  have hcomp : HasDerivAt (fun s ↦ (M s).det) (fderiv ℝ Matrix.det (M t) M') t :=
    (Matrix.differentiable_det (M t)).hasFDerivAt.comp_hasDerivAt t hM_op
  rw [Matrix.fderiv_det_apply hunit M', Matrix.trace_mul_comm] at hcomp
  have hlog := hcomp.log hdet
  have hdiv : (M t).det * Matrix.trace (M' * (M t)⁻¹) / (M t).det =
      Matrix.trace (M' * (M t)⁻¹) :=
    mul_div_cancel_left₀ _ hdet
  rwa [hdiv] at hlog

/-- Derivative of `log det (1 - t • H)` via Proposition 40. -/
theorem hasDerivAt_log_det_one_sub_smul {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℝ) {t : ℝ} (hdet : (1 - t • H).det ≠ 0) :
    HasDerivAt (fun s ↦ Real.log (1 - s • H).det) (Matrix.trace ((-H) * (1 - t • H)⁻¹)) t := by
  refine hasDerivAt_log_det (fun i j ↦ ?_) hdet
  have h2 : HasDerivAt (fun s : ℝ ↦ s * H i j) (H i j) t := by
    simpa using (hasDerivAt_id t).mul_const (H i j)
  simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] using
    h2.const_sub ((1 : Matrix α α ℝ) i j)

/-- **Corollary 41**: When `(1 - t • H)` is invertible and the Neumann series
`∑' k, (t • H)^k = (1 - t • H)⁻¹` converges, the logarithmic derivative
`-t · (d/dt) log det (1 - t • H)` equals the trace generating series
`∑' k, tr(H^{k+1}) · t^{k+1}`. -/
theorem neg_mul_deriv_log_det_one_sub_smul {α : Type*} [Fintype α] [DecidableEq α]
    (H : Matrix α α ℝ) {t : ℝ}
    (hinv : IsUnit (1 - t • H))
    (hgeom : HasSum (fun k : ℕ ↦ (t • H) ^ k) (1 - t • H)⁻¹) :
    -t * deriv (fun s ↦ Real.log (1 - s • H).det) t =
      ∑' k : ℕ, Matrix.trace (H ^ (k + 1)) * t ^ (k + 1) := by
  have hdet : (1 - t • H).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp hinv |>.ne_zero
  have hd := (hasDerivAt_log_det_one_sub_smul H hdet).deriv
  rw [hd]
  have hsumL : HasSum (fun k : ℕ ↦ Matrix.trace ((t • H) * (t • H) ^ k))
      (Matrix.trace ((t • H) * (1 - t • H)⁻¹)) :=
    hasSum_matrix_trace (hasSum_matrix_mul_left (t • H) hgeom)
  have hLHS : -t * Matrix.trace ((-H) * (1 - t • H)⁻¹) =
      Matrix.trace ((t • H) * (1 - t • H)⁻¹) := by
    simp only [Matrix.neg_mul, Matrix.trace_neg, mul_neg, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    ring
  have hterm : ∀ k : ℕ, Matrix.trace ((t • H) * (t • H) ^ k) =
      Matrix.trace (H ^ (k + 1)) * t ^ (k + 1) := by
    intro k
    rw [← pow_succ', smul_pow, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [hLHS, ← hsumL.tsum_eq]
  congr 1
  ext k
  exact hterm k

/-- **Lemma 42 & Corollary 43 (Matrix generating function recurrence)**: if the nomadic walk
generating series `F(t) = ∑' k, t^k • W_k` converges at `t`, then
`L(t) * F(t) = ((1 + λ₁ t)(1 + λ₂ t)) • 1`. -/
theorem deformedLaplacian_mul_nomadicGenFun {r c n : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (t : ℝ)
    (F : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
    (hF : HasSum (fun k : ℕ ↦ t ^ k • nomadicWalkMatrix A H ξ k) F) :
    deformedLaplacian A H ξ lam₁ lam₂ t * F = ((1 + lam₁ * t) * (1 + lam₂ * t)) • 1 := by
  let AI := instanceAdjMatrix A H ξ
  let W := nomadicWalkMatrix A H ξ
  have hW0 : W 0 = 1 := rfl
  have hW1 : W 1 = AI := by
    simp [W, nomadicWalkMatrix, nomadicWalkMatrixEnd, sum_groupAdjMatrix, AI]
  have hW2 : W 2 = AI * AI - (lam₁ + lam₂) • AI - ((c : ℝ) * (-(lam₁ * lam₂))) • 1 := by
    have h := nomadicPoly_aeval_eq_walkMatrix hA H ξ 2
    simp only [nomadicPoly, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, sq] at h
    change nomadicWalkMatrix A H ξ 2 = _
    rw [← h]
    ext u v
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, AI]
    ring
  have hW3 : ∀ m : ℕ,
      W (m + 3) = AI * W (m + 2) - (lam₁ + lam₂) • W (m + 2) -
        alphaGr lam₁ lam₂ c • W (m + 1) := by
    intro m
    have h := nomadicPoly_aeval_eq_walkMatrix hA H ξ (m + 3)
    simp only [nomadicPoly, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      nomadicPoly_aeval_eq_walkMatrix hA H ξ] at h
    exact h.symm
  have hS3 : HasSum (fun m : ℕ ↦ t ^ (m + 3) • W (m + 3))
      (F - (W 0 + t • W 1 + t ^ 2 • W 2)) := by
    have h := (hasSum_nat_add_iff' 3).mpr hF
    simpa [Finset.sum_range_succ, pow_zero, pow_one, one_smul, add_assoc] using h
  have hS2 : HasSum (fun m : ℕ ↦ t ^ (m + 2) • W (m + 2)) (F - (W 0 + t • W 1)) := by
    have h := (hasSum_nat_add_iff' 2).mpr hF
    simpa [Finset.sum_range_succ, pow_zero, pow_one, one_smul] using h
  have hS1 : HasSum (fun m : ℕ ↦ t ^ (m + 1) • W (m + 1)) (F - W 0) := by
    have h := (hasSum_nat_add_iff' 1).mpr hF
    simpa [Finset.sum_range_succ, pow_zero, one_smul] using h
  have hA2 : HasSum (fun m : ℕ ↦ t ^ (m + 3) • (AI * W (m + 2)))
      ((t • AI) * (F - (W 0 + t • W 1))) := by
    have h := hasSum_matrix_mul_left (t • AI) hS2
    refine h.congr_fun fun m ↦ ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rfl
  have hL2 : HasSum (fun m : ℕ ↦ ((lam₁ + lam₂) * t ^ (m + 3)) • W (m + 2))
      (((lam₁ + lam₂) * t) • (F - (W 0 + t • W 1))) := by
    have h := hS2.const_smul ((lam₁ + lam₂) * t)
    refine h.congr_fun fun m ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  have hG1 : HasSum (fun m : ℕ ↦ (alphaGr lam₁ lam₂ c * t ^ (m + 3)) • W (m + 1))
      ((alphaGr lam₁ lam₂ c * t ^ 2) • (F - W 0)) := by
    have h := hS1.const_smul (alphaGr lam₁ lam₂ c * t ^ 2)
    refine h.congr_fun fun m ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  have hcomb := ((hS3.sub hA2).add hL2).add hG1
  have hzero_fun : (fun m : ℕ ↦
      t ^ (m + 3) • W (m + 3) - t ^ (m + 3) • (AI * W (m + 2)) +
        ((lam₁ + lam₂) * t ^ (m + 3)) • W (m + 2) +
        (alphaGr lam₁ lam₂ c * t ^ (m + 3)) • W (m + 1)) = 0 := by
    funext m
    rw [hW3 m]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Pi.zero_apply]
    ring
  have hsum0 : (F - (W 0 + t • W 1 + t ^ 2 • W 2)) - (t • AI) * (F - (W 0 + t • W 1)) +
      ((lam₁ + lam₂) * t) • (F - (W 0 + t • W 1)) +
      (alphaGr lam₁ lam₂ c * t ^ 2) • (F - W 0) = 0 := by
    rw [hzero_fun] at hcomb
    exact hcomb.unique hasSum_zero
  have hLHS : deformedLaplacian A H ξ lam₁ lam₂ t * F - ((1 + lam₁ * t) * (1 + lam₂ * t)) • 1 =
      (F - (W 0 + t • W 1 + t ^ 2 • W 2)) - (t • AI) * (F - (W 0 + t • W 1)) +
        ((lam₁ + lam₂) * t) • (F - (W 0 + t • W 1)) +
        (alphaGr lam₁ lam₂ c * t ^ 2) • (F - W 0) := by
    simp only [deformedLaplacian_eq, hW0, hW1, hW2, alphaGr, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_sub, smul_smul, AI]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  exact sub_eq_zero.mp (hLHS.trans hsum0)

/-- **Definition 44 & Corollary 45**: Connecting the simple-circuit generating function
`Simple(t) = -t · (d/dt) log det(I - t B)` to the nomadic-circuit generating function
`Tails(t) = tr(F(t) - I)` via Theorem 38, Proposition 40, and Corollary 43. -/
theorem simpleCircuits_eq_trace_formula {r c n : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) {t : ℝ}
    (h1 : 1 + lam₁ * t ≠ 0) (h2 : 1 + lam₂ * t ≠ 0)
    (hLdet : (deformedLaplacian A H ξ lam₁ lam₂ t).det ≠ 0)
    (hBdet : (1 - t • nomadicMatrix A H ξ).det ≠ 0)
    (F : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
    (hF : HasSum (fun k : ℕ ↦ t ^ k • nomadicWalkMatrix A H ξ k) F) :
    -t * deriv (fun s ↦ Real.log (1 - s • nomadicMatrix A H ξ).det) t =
      ((1 - alphaGr lam₁ lam₂ c * t ^ 2) / ((1 + lam₁ * t) * (1 + lam₂ * t))) *
        Matrix.trace (F - 1) := by
  set s : ℝ := (1 + lam₁ * t) * (1 + lam₂ * t)
  have hs : s ≠ 0 := mul_ne_zero h1 h2
  set Lmat := deformedLaplacian A H ξ lam₁ lam₂ t
  have hLF : Lmat * F = s • 1 := deformedLaplacian_mul_nomadicGenFun hA H ξ t F hF
  have hLinv : Lmat⁻¹ = s⁻¹ • F := by
    have h1' : Lmat * (s⁻¹ • F) = 1 := by
      rw [Matrix.mul_smul, hLF, smul_smul, inv_mul_cancel₀ hs, one_smul]
    exact Matrix.inv_eq_right_inv h1'
  have hL_deriv : ∀ u v, HasDerivAt (fun z ↦ deformedLaplacian A H ξ lam₁ lam₂ z u v)
      ((-instanceAdjMatrix A H ξ + (lam₁ + lam₂ + 2 * alphaGr lam₁ lam₂ c * t) • 1) u v) t := by
    intro u v
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) u v) 0 t :=
      hasDerivAt_const t _
    have hlin : HasDerivAt (fun z : ℝ ↦ z * instanceAdjMatrix A H ξ u v)
        (instanceAdjMatrix A H ξ u v) t := by
      simpa using (hasDerivAt_id t).mul_const (instanceAdjMatrix A H ξ u v)
    have hpoly : HasDerivAt (fun z ↦ (lam₁ + lam₂) * z + alphaGr lam₁ lam₂ c * z ^ 2)
        (lam₁ + lam₂ + 2 * alphaGr lam₁ lam₂ c * t) t := by
      have ha : HasDerivAt (fun z ↦ (lam₁ + lam₂) * z) (lam₁ + lam₂) t := by
        simpa using (hasDerivAt_id t).const_mul (lam₁ + lam₂)
      have hb : HasDerivAt (fun z ↦ alphaGr lam₁ lam₂ c * z ^ 2)
          (alphaGr lam₁ lam₂ c * (2 * t)) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (alphaGr lam₁ lam₂ c)
      convert ha.add hb using 1
      ring
    have hq := hpoly.mul_const ((1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) u v)
    convert (hconst.sub hlin).add hq using 1
    · funext z
      simp only [deformedLaplacian_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Pi.add_apply, Pi.sub_apply]
    · simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, zero_sub]
  have hlogL := hasDerivAt_log_det hL_deriv hLdet
  have hlogB := hasDerivAt_log_det_one_sub_smul (nomadicMatrix A H ξ) hBdet
  set M₁ : ℕ := ∑ j : Fin c, n * (hA j).mult₁
  set M₂ : ℕ := ∑ j : Fin c, n * (hA j).mult₂
  have hlog_pow : ∀ (a : ℝ) (k : ℕ), 1 + a * t ≠ 0 →
      HasDerivAt (fun u ↦ Real.log ((1 + a * u) ^ k))
        ((k : ℝ) * (a / (1 + a * t))) t := by
    intro a k ha
    have hlin : HasDerivAt (fun u ↦ 1 + a * u) a t := by
      have h2' : HasDerivAt (fun u ↦ a * u) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      exact h2'.const_add 1
    have hlog := (hlin.pow k).log (pow_ne_zero _ ha)
    convert hlog using 1
    cases k with
    | zero => simp
    | succ m =>
        simp only [Nat.succ_sub_one, Pi.pow_apply, pow_succ]
        field_simp [pow_ne_zero m ha, ha]
  have hd_lhs : HasDerivAt
      (fun u ↦ Real.log ((1 + lam₁ * u) ^ (r * n) * (1 + lam₂ * u) ^ (r * n) *
        (1 - u • nomadicMatrix A H ξ).det))
      (((r * n : ℕ) : ℝ) * (lam₁ / (1 + lam₁ * t)) +
        ((r * n : ℕ) : ℝ) * (lam₂ / (1 + lam₂ * t)) +
        Matrix.trace ((-nomadicMatrix A H ξ) * (1 - t • nomadicMatrix A H ξ)⁻¹)) t := by
    have hsum := ((hlog_pow lam₁ (r * n) h1).add (hlog_pow lam₂ (r * n) h2)).add hlogB
    have hev : (fun u ↦ Real.log ((1 + lam₁ * u) ^ (r * n) * (1 + lam₂ * u) ^ (r * n) *
        (1 - u • nomadicMatrix A H ξ).det)) =ᶠ[nhds t]
        (fun u ↦ Real.log ((1 + lam₁ * u) ^ (r * n)) + Real.log ((1 + lam₂ * u) ^ (r * n)) +
          Real.log (1 - u • nomadicMatrix A H ξ).det) := by
      have h1_ev : ∀ᶠ u in nhds t, (1 + lam₁ * u) ^ (r * n) ≠ 0 :=
        ((continuous_const.add (continuous_const.mul continuous_id)).pow
          (r * n)).continuousAt.eventually_ne (pow_ne_zero _ h1)
      have h2_ev : ∀ᶠ u in nhds t, (1 + lam₂ * u) ^ (r * n) ≠ 0 :=
        ((continuous_const.add (continuous_const.mul continuous_id)).pow
          (r * n)).continuousAt.eventually_ne (pow_ne_zero _ h2)
      have hB_ev : ∀ᶠ u in nhds t, (1 - u • nomadicMatrix A H ξ).det ≠ 0 := by
        have hcont : Continuous (fun u : ℝ ↦ (1 - u • nomadicMatrix A H ξ).det) :=
          Matrix.differentiable_det.continuous.comp
            (continuous_const.sub (continuous_id.smul continuous_const))
        exact hcont.continuousAt.eventually_ne hBdet
      filter_upwards [h1_ev, h2_ev, hB_ev] with u hu1 hu2 huB
      rw [Real.log_mul (mul_ne_zero hu1 hu2) huB, Real.log_mul hu1 hu2]
    exact hsum.congr_of_eventuallyEq hev
  have hd_rhs : HasDerivAt
      (fun u ↦ Real.log ((1 + lam₁ * u) ^ M₁ * (1 + lam₂ * u) ^ M₂ *
        (deformedLaplacian A H ξ lam₁ lam₂ u).det))
      ((M₁ : ℝ) * (lam₁ / (1 + lam₁ * t)) + (M₂ : ℝ) * (lam₂ / (1 + lam₂ * t)) +
        Matrix.trace ((-instanceAdjMatrix A H ξ +
          (lam₁ + lam₂ + 2 * alphaGr lam₁ lam₂ c * t) • 1) * Lmat⁻¹)) t := by
    have hsum := ((hlog_pow lam₁ M₁ h1).add (hlog_pow lam₂ M₂ h2)).add hlogL
    have hev : (fun u ↦ Real.log ((1 + lam₁ * u) ^ M₁ * (1 + lam₂ * u) ^ M₂ *
        (deformedLaplacian A H ξ lam₁ lam₂ u).det)) =ᶠ[nhds t]
        (fun u ↦ Real.log ((1 + lam₁ * u) ^ M₁) + Real.log ((1 + lam₂ * u) ^ M₂) +
          Real.log (deformedLaplacian A H ξ lam₁ lam₂ u).det) := by
      have h1_ev : ∀ᶠ u in nhds t, (1 + lam₁ * u) ^ M₁ ≠ 0 :=
        ((continuous_const.add (continuous_const.mul continuous_id)).pow
          M₁).continuousAt.eventually_ne (pow_ne_zero _ h1)
      have h2_ev : ∀ᶠ u in nhds t, (1 + lam₂ * u) ^ M₂ ≠ 0 :=
        ((continuous_const.add (continuous_const.mul continuous_id)).pow
          M₂).continuousAt.eventually_ne (pow_ne_zero _ h2)
      have hL_ev : ∀ᶠ u in nhds t, (deformedLaplacian A H ξ lam₁ lam₂ u).det ≠ 0 := by
        have hcont : Continuous (fun u : ℝ ↦ (deformedLaplacian A H ξ lam₁ lam₂ u).det) :=
          Matrix.differentiable_det.continuous.comp (by unfold deformedLaplacian; fun_prop)
        exact hcont.continuousAt.eventually_ne hLdet
      filter_upwards [h1_ev, h2_ev, hL_ev] with u hu1 hu2 huL
      rw [Real.log_mul (mul_ne_zero hu1 hu2) huL, Real.log_mul hu1 hu2]
    exact hsum.congr_of_eventuallyEq hev
  have hfun_eq : (fun u ↦ Real.log ((1 + lam₁ * u) ^ (r * n) * (1 + lam₂ * u) ^ (r * n) *
      (1 - u • nomadicMatrix A H ξ).det)) =
      (fun u ↦ Real.log ((1 + lam₁ * u) ^ M₁ * (1 + lam₂ * u) ^ M₂ *
        (deformedLaplacian A H ξ lam₁ lam₂ u).det)) := by
    funext u
    exact congr_arg Real.log (ihara_bass_real hA H ξ u)
  rw [hfun_eq] at hd_lhs
  have hderiv_eq := hd_lhs.unique hd_rhs
  have hMsum : (M₁ : ℝ) + (M₂ : ℝ) = (c : ℝ) * ((r * n : ℕ) : ℝ) := by
    simp only [M₁, M₂, Nat.cast_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ j : Fin c, (n : ℝ) * ((hA j).mult₁ : ℝ) + (n : ℝ) * ((hA j).mult₂ : ℝ) =
        ((r * n : ℕ) : ℝ) := by
      intro j
      have hm := (hA j).mult₁_add_mult₂
      have hmR : ((hA j).mult₁ : ℝ) + ((hA j).mult₂ : ℝ) = (r : ℝ) := by exact_mod_cast hm
      push_cast
      nlinarith
    simp_rw [Nat.cast_mul, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
  have hMtr : (M₁ : ℝ) * lam₁ + (M₂ : ℝ) * lam₂ = 0 := by
    simp only [M₁, M₂, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have htr := (hA j).mult_trace_eq_zero
    push_cast
    nlinarith
  have htr_id : Matrix.trace (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) =
      ((r * n : ℕ) : ℝ) := by
    simp [Matrix.trace_one]
  have hL_trace : -t * Matrix.trace ((-instanceAdjMatrix A H ξ +
        (lam₁ + lam₂ + 2 * alphaGr lam₁ lam₂ c * t) • 1) * Lmat⁻¹) =
      ((1 - alphaGr lam₁ lam₂ c * t ^ 2) / s) * Matrix.trace F - ((r * n : ℕ) : ℝ) := by
    rw [hLinv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hmat : (-t) • ((-instanceAdjMatrix A H ξ +
        (lam₁ + lam₂ + 2 * alphaGr lam₁ lam₂ c * t) • 1) * F) =
        (1 - alphaGr lam₁ lam₂ c * t ^ 2) • F - s • 1 := by
      have h1' : (t • instanceAdjMatrix A H ξ - ((lam₁ + lam₂) * t) • 1 -
          (2 * alphaGr lam₁ lam₂ c * t ^ 2) • 1) * F =
          (1 - alphaGr lam₁ lam₂ c * t ^ 2) • F - Lmat * F := by
        simp only [Lmat, deformedLaplacian_eq, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
          Matrix.one_mul]
        ext u v
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hLF] at h1'
      rw [← h1', ← Matrix.smul_mul]
      congr 1
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    have htr_mat := congr_arg Matrix.trace hmat
    simp only [Matrix.trace_smul, Matrix.trace_sub, htr_id, smul_eq_mul] at htr_mat
    rw [div_eq_mul_inv]
    have hmul : -t * (s⁻¹ * Matrix.trace ((-instanceAdjMatrix A H ξ +
        (lam₁ + lam₂ + 2 * alphaGr lam₁ lam₂ c * t) • 1) * F)) =
        s⁻¹ * (-t * Matrix.trace ((-instanceAdjMatrix A H ξ +
          (lam₁ + lam₂ + 2 * alphaGr lam₁ lam₂ c * t) • 1) * F)) := by ring
    rw [hmul, htr_mat]
    field_simp [hs]
  rw [hlogB.deriv]
  have hlog_diff :
      -t * (((M₁ : ℝ) * (lam₁ / (1 + lam₁ * t)) + (M₂ : ℝ) * (lam₂ / (1 + lam₂ * t))) -
        (((r * n : ℕ) : ℝ) * (lam₁ / (1 + lam₁ * t)) +
          ((r * n : ℕ) : ℝ) * (lam₂ / (1 + lam₂ * t)))) =
      ((r * n : ℕ) : ℝ) * (1 - (1 - alphaGr lam₁ lam₂ c * t ^ 2) / s) := by
    have hnum : -t * (((M₁ : ℝ) - ((r * n : ℕ) : ℝ)) * lam₁ * (1 + lam₂ * t) +
        ((M₂ : ℝ) - ((r * n : ℕ) : ℝ)) * lam₂ * (1 + lam₁ * t)) =
        ((r * n : ℕ) : ℝ) * (s - (1 - alphaGr lam₁ lam₂ c * t ^ 2)) := by
      simp only [s, alphaGr_eq]
      linear_combination -t * hMtr - t ^ 2 * lam₁ * lam₂ * hMsum
    have hmul : s * (-t * (((M₁ : ℝ) * (lam₁ / (1 + lam₁ * t)) +
          (M₂ : ℝ) * (lam₂ / (1 + lam₂ * t))) -
        (((r * n : ℕ) : ℝ) * (lam₁ / (1 + lam₁ * t)) +
          ((r * n : ℕ) : ℝ) * (lam₂ / (1 + lam₂ * t))))) =
        s * (((r * n : ℕ) : ℝ) * (1 - (1 - alphaGr lam₁ lam₂ c * t ^ 2) / s)) := by
      have hL : s * (-t * (((M₁ : ℝ) * (lam₁ / (1 + lam₁ * t)) +
            (M₂ : ℝ) * (lam₂ / (1 + lam₂ * t))) -
          (((r * n : ℕ) : ℝ) * (lam₁ / (1 + lam₁ * t)) +
            ((r * n : ℕ) : ℝ) * (lam₂ / (1 + lam₂ * t))))) =
          -t * (((M₁ : ℝ) - ((r * n : ℕ) : ℝ)) * lam₁ * (1 + lam₂ * t) +
            ((M₂ : ℝ) - ((r * n : ℕ) : ℝ)) * lam₂ * (1 + lam₁ * t)) := by
        have h1' : (1 + lam₁ * t) * (lam₁ / (1 + lam₁ * t)) = lam₁ := mul_div_cancel₀ _ h1
        have h2' : (1 + lam₂ * t) * (lam₂ / (1 + lam₂ * t)) = lam₂ := mul_div_cancel₀ _ h2
        calc s * (-t * (((M₁ : ℝ) * (lam₁ / (1 + lam₁ * t)) +
                (M₂ : ℝ) * (lam₂ / (1 + lam₂ * t))) -
              (((r * n : ℕ) : ℝ) * (lam₁ / (1 + lam₁ * t)) +
                ((r * n : ℕ) : ℝ) * (lam₂ / (1 + lam₂ * t)))))
            = -t * (((M₁ : ℝ) - ((r * n : ℕ) : ℝ)) * (1 + lam₂ * t) *
                ((1 + lam₁ * t) * (lam₁ / (1 + lam₁ * t))) +
              ((M₂ : ℝ) - ((r * n : ℕ) : ℝ)) * (1 + lam₁ * t) *
                ((1 + lam₂ * t) * (lam₂ / (1 + lam₂ * t)))) := by simp only [s]; ring
          _ = -t * (((M₁ : ℝ) - ((r * n : ℕ) : ℝ)) * lam₁ * (1 + lam₂ * t) +
                ((M₂ : ℝ) - ((r * n : ℕ) : ℝ)) * lam₂ * (1 + lam₁ * t)) := by
              rw [h1', h2']; ring
      have hR : s * (((r * n : ℕ) : ℝ) * (1 - (1 - alphaGr lam₁ lam₂ c * t ^ 2) / s)) =
          ((r * n : ℕ) : ℝ) * (s - (1 - alphaGr lam₁ lam₂ c * t ^ 2)) := by
        calc s * (((r * n : ℕ) : ℝ) * (1 - (1 - alphaGr lam₁ lam₂ c * t ^ 2) / s))
            = ((r * n : ℕ) : ℝ) * (s - s * ((1 - alphaGr lam₁ lam₂ c * t ^ 2) / s)) := by ring
          _ = ((r * n : ℕ) : ℝ) * (s - (1 - alphaGr lam₁ lam₂ c * t ^ 2)) := by
              rw [mul_div_cancel₀ _ hs]
      rw [hL, hR, hnum]
    exact mul_left_cancel₀ hs hmul
  have hB_eq : -t * Matrix.trace ((-nomadicMatrix A H ξ) * (1 - t • nomadicMatrix A H ξ)⁻¹) =
      -t * (((M₁ : ℝ) * (lam₁ / (1 + lam₁ * t)) + (M₂ : ℝ) * (lam₂ / (1 + lam₂ * t))) -
        (((r * n : ℕ) : ℝ) * (lam₁ / (1 + lam₁ * t)) +
          ((r * n : ℕ) : ℝ) * (lam₂ / (1 + lam₂ * t)))) +
      -t * Matrix.trace ((-instanceAdjMatrix A H ξ +
        (lam₁ + lam₂ + 2 * alphaGr lam₁ lam₂ c * t) • 1) * Lmat⁻¹) := by
    linear_combination -t * hderiv_eq
  rw [hB_eq, hlog_diff, hL_trace, Matrix.trace_sub, htr_id]
  ring

end Papers.lipics_stacs_2020_50
