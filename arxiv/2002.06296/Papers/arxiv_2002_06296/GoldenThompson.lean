module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Dan Feldman, Harry
   Lang, Daniela Rus, Adiel Statman, "Sparse Coresets for SVD on Infinite Streams",
   arXiv:2002.06296, https://arxiv.org/abs/2002.06296. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Order.Hom.PowersetCard

/-!
# Golden–Thompson Inequality and Symmetric Matrix Exponential Utilities (`arXiv:2002.06296`)

Self-contained proof of the Golden–Thompson trace inequality
`tr(exp(A + B)) ≤ tr(exp(A) exp(B))` for real symmetric matrices `A, B ∈ ℝ^{r × r}`, together
with spectral and Loewner-order utilities for `NormedSpace.exp` used in the Matrix Chernoff proof
of Theorem 2 (`thm:coreset`).

All results are proved unconditionally under standard Lean axioms via:
1. Weak log-majorization to trace inequality by Abel summation.
2. Spectral-radius doubling `λ_max(X Y X)² ≤ λ_max(X² Y² X²)` for symmetric matrices with
   `Y ≽ 0`.
3. Lifting to all `k`-th compound matrices via `PaperLib.LinearAlgebra.Matrix.Adjugate.compound`.
4. Elementary Banach-algebra Lie–Trotter product formula
   `(exp(A / 2^{k+1}) exp(B / 2^k) exp(A / 2^{k+1}))^{2^k} → exp(A + B)`.

## Main results

- `sum_le_sum_of_prod_prefix_le`: Weak log-majorization implies sum domination.
- `exp_eq_conj_diagonal`, `exp_posDef_of_isHermitian`, `trace_exp_eq_sum_exp_eigenvalues`:
  Spectral representation and positivity of real symmetric matrix exponentials.
- `trace_mul_posSemidef_nonneg`, `trace_mul_le_smul_trace`,
  `exp_smul_le_one_add_of_posSemidef_le`: Trace and Loewner bounds for PSD matrices.
- `tendsto_symm_trotter`: Elementary symmetric Lie–Trotter formula in a normed algebra.
- `trace_exp_add_le_trace_exp_mul_exp`: The Golden–Thompson inequality for real symmetric
  matrices.
-/

public section

namespace Papers.arxiv_2002_06296

open scoped Matrix

noncomputable section

/-! ### Weak log-majorization implies sum domination (Abel summation) -/

/-- Weak log-majorization implies sum domination: if `x, y : Fin r → ℝ` are strictly positive,
`x` is antitone, and every prefix product of `x` is bounded above by the corresponding prefix
product of `y`, then `∑ i, x i ≤ ∑ i, y i`. -/
theorem sum_le_sum_of_prod_prefix_le {r : ℕ} (x y : Fin r → ℝ)
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i) (hx_anti : Antitone x)
    (hprod : ∀ k ≤ r,
      ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), x i ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), y i) :
    ∑ i : Fin r, x i ≤ ∑ i : Fin r, y i := by
  let d : Fin r → ℝ := fun i ↦ Real.log (x i) - Real.log (y i)
  have hS_le : ∀ k ≤ r,
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), d i ≤ 0 := by
    intro k hk
    let s : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k)
    have hpx : 0 < ∏ i ∈ s, x i := Finset.prod_pos fun i _ ↦ hx_pos i
    have hpy : 0 < ∏ i ∈ s, y i := Finset.prod_pos fun i _ ↦ hy_pos i
    have hlog_le : Real.log (∏ i ∈ s, x i) ≤ Real.log (∏ i ∈ s, y i) :=
      Real.log_le_log hpx (hprod k hk)
    rw [Real.log_prod (fun i _ ↦ (hx_pos i).ne'),
      Real.log_prod (fun i _ ↦ (hy_pos i).ne')] at hlog_le
    simp only [d, Finset.sum_sub_distrib]
    linarith
  have habel : ∀ k ≤ r, ∀ c : ℝ, 0 ≤ c →
      (∀ i : Fin r, (i : ℕ) < k → c ≤ x i) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), (x i - c) * d i ≤ 0 := by
    intro k
    induction k with
    | zero => intro _ c _ _; simp
    | succ k ih =>
      intro hk c hc hcx
      let kFin : Fin r := ⟨k, hk⟩
      have hsplit :
          Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k + 1) =
            insert kFin (Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kFin]
        omega
      have hk_not_mem : kFin ∉ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k) := by
        simp [kFin]
      have hdecomp :
          ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k + 1), (x i - c) * d i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), (x i - x kFin) * d i +
          (x kFin - c) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k + 1), d i := by
        rw [hsplit, Finset.sum_insert hk_not_mem, Finset.sum_insert hk_not_mem, mul_add,
          Finset.mul_sum]
        have hstep :
            ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), (x i - c) * d i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), (x i - x kFin) * d i +
            ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), (x kFin - c) * d i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      rw [hdecomp]
      have h1 := ih (Nat.le_of_succ_le hk) (x kFin) (hx_pos kFin).le fun i hi ↦
        hx_anti (show (i : ℕ) ≤ (kFin : ℕ) from Nat.le_of_lt hi)
      have h2 : 0 ≤ x kFin - c := sub_nonneg.mpr (hcx kFin (Nat.lt_succ_self k))
      have h3 := hS_le (k + 1) hk
      nlinarith
  have hmain := habel r (le_refl r) 0 (le_refl 0) fun i _ ↦ (hx_pos i).le
  have hfilt : Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < r) = Finset.univ := by
    ext i; simp
  rw [hfilt] at hmain
  have hpt : ∀ i : Fin r, x i - y i ≤ x i * d i := by
    intro i
    have hexp := Real.add_one_le_exp (Real.log (y i) - Real.log (x i))
    rw [Real.exp_sub, Real.exp_log (hy_pos i), Real.exp_log (hx_pos i)] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (hx_pos i).le
    rw [mul_div_cancel₀ _ (hx_pos i).ne'] at hmul
    simp only [d]
    linarith
  have hsum_sub : ∑ i : Fin r, (x i - y i) ≤ ∑ i : Fin r, (x i - 0) * d i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [sub_zero] using hpt i
  rw [Finset.sum_sub_distrib] at hsum_sub
  linarith

/-! ### Spectral and matrix exponential utilities for real symmetric matrices -/

private theorem eigenvectorUnitary_mul_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem eigenvectorUnitary_transpose_mul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem eigenvectorUnitary_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    IsUnit (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) :=
  ⟨⟨hA.eigenvectorUnitary, (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ,
    eigenvectorUnitary_mul_transpose hA, eigenvectorUnitary_transpose_mul hA⟩, rfl⟩

private theorem dotProduct_mulVec_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (w : Fin n → ℝ) :
    dotProduct v (M *ᵥ w) = dotProduct (Mᵀ *ᵥ v) w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem dotProduct_conj_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (N : Matrix (Fin m) (Fin m) ℝ) (v : Fin n → ℝ) :
    dotProduct v ((Mᵀ * N * M) *ᵥ v) = dotProduct (M *ᵥ v) (N *ᵥ (M *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose,
    Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]

/-- Spectral decomposition of a real Hermitian (symmetric) matrix in explicit product form
`A = U * diagonal (hA.eigenvalues) * Uᵀ`. -/
theorem symm_spectral_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

private theorem eigenvectorUnitary_inv_eq_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    ((hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ :=
  Matrix.inv_eq_right_inv (eigenvectorUnitary_mul_transpose hA)

private theorem symm_pow_eq_conj_diagonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : ℕ) :
    A ^ k = (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ k) *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hA
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hA
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := symm_spectral_eq hA
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
    exact (eigenvectorUnitary_mul_transpose hA).symm
  | succ k ih =>
    calc
      A ^ (k + 1) = A ^ k * A := pow_succ A k
      _ = (U * Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ k) * Uᵀ) *
          (U * Matrix.diagonal hA.eigenvalues * Uᵀ) := by
          rw [ih]; exact congrArg (_ * ·) hspec
      _ = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ k) * (Uᵀ * U) *
          Matrix.diagonal hA.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ k) *
          Matrix.diagonal hA.eigenvalues) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i ^ (k + 1)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hd : (fun i ↦ hA.eigenvalues i ^ k * hA.eigenvalues i) =
              (fun i ↦ hA.eigenvalues i ^ (k + 1)) := by
            ext i; rw [pow_succ]
          rw [hd]

/-- Spectral diagonalization of `NormedSpace.exp A` for a real symmetric matrix `A`. -/
theorem exp_eq_conj_diagonal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    NormedSpace.exp A =
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.diagonal (fun i ↦ Real.exp (hA.eigenvalues i)) *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
  have hU_inv : U⁻¹ = Uᵀ := eigenvectorUnitary_inv_eq_transpose hA
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * U⁻¹ := by
    rw [hU_inv]; exact symm_spectral_eq hA
  calc
    NormedSpace.exp A = NormedSpace.exp (U * Matrix.diagonal hA.eigenvalues * U⁻¹) :=
      congrArg NormedSpace.exp hspec
    _ = U * NormedSpace.exp (Matrix.diagonal hA.eigenvalues) * U⁻¹ :=
      Matrix.exp_conj U (Matrix.diagonal hA.eigenvalues) (eigenvectorUnitary_isUnit hA)
    _ = U * Matrix.diagonal (fun i ↦ Real.exp (hA.eigenvalues i)) * Uᵀ := by
      rw [Matrix.exp_diagonal, hU_inv]
      have hexp_pi : NormedSpace.exp hA.eigenvalues = fun i ↦ Real.exp (hA.eigenvalues i) := by
        ext i; rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
      rw [hexp_pi]

/-- For any real symmetric matrix `A`, `NormedSpace.exp A` is positive definite. -/
theorem exp_posDef_of_isHermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosDef := by
  rw [exp_eq_conj_diagonal hA]
  let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hA
  have hdiag : (Matrix.diagonal (fun i ↦ Real.exp (hA.eigenvalues i))).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ Real.exp_pos _
  have hU_inj : Function.Injective (fun v : Fin m → ℝ ↦ v ᵥ* U) := by
    intro a b hab
    have h1 := congrArg (· ᵥ* Uᵀ) hab
    simpa [Matrix.vecMul_vecMul, hU_mul] using h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same hU_inj

/-- For any real symmetric matrix `A`, `NormedSpace.exp A` is positive semidefinite. -/
theorem exp_posSemidef_of_isHermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosSemidef :=
  (exp_posDef_of_isHermitian hA).posSemidef

/-- Trace of the exponential of a real symmetric matrix equals the sum of exponentials of its
eigenvalues. -/
theorem trace_exp_eq_sum_exp_eigenvalues {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    (NormedSpace.exp A).trace = ∑ i : Fin m, Real.exp (hA.eigenvalues i) := by
  rw [exp_eq_conj_diagonal hA, Matrix.trace_mul_cycle, eigenvectorUnitary_transpose_mul hA,
    Matrix.one_mul, Matrix.trace_diagonal]

/-- Quadratic-form upper bound from an eigenvalue bound for a real symmetric matrix. -/
theorem dotProduct_mulVec_le_of_eigenvalues_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (hM : ∀ i, hA.eigenvalues i ≤ M) (v : Fin m → ℝ) :
    dotProduct v (A *ᵥ v) ≤ M * dotProduct v v := by
  let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
  let w : Fin m → ℝ := Uᵀ *ᵥ v
  have hquad : dotProduct v (A *ᵥ v) = ∑ i : Fin m, hA.eigenvalues i * (w i) ^ 2 := by
    have h1 : dotProduct v (A *ᵥ v) =
        dotProduct v ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ v) :=
      congrArg (fun X ↦ dotProduct v (X *ᵥ v)) (symm_spectral_eq hA)
    rw [h1]
    have h2 : dotProduct v ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ v) =
        dotProduct w (Matrix.diagonal hA.eigenvalues *ᵥ w) := by
      have hU : U = (Uᵀ)ᵀ := (Matrix.transpose_transpose U).symm
      conv_lhs => rw [hU]
      exact dotProduct_conj_mulVec Uᵀ (Matrix.diagonal hA.eigenvalues) v
    rw [h2]
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm : dotProduct v v = ∑ i : Fin m, (w i) ^ 2 := by
    calc
      dotProduct v v = dotProduct v ((U * Uᵀ) *ᵥ v) := by
        rw [eigenvectorUnitary_mul_transpose hA, Matrix.one_mulVec]
      _ = dotProduct w w := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
      _ = ∑ i : Fin m, (w i) ^ 2 := by simp [dotProduct, sq]
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)

/-- Eigenvalue upper bound from a quadratic-form upper bound on a real symmetric matrix. -/
theorem eigenvalues_le_of_dotProduct_mulVec_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {M : ℝ}
    (hM : ∀ v : Fin m → ℝ, dotProduct v (A *ᵥ v) ≤ M * dotProduct v v) (i : Fin m) :
    hA.eigenvalues i ≤ M := by
  let v : Fin m → ℝ := (hA.eigenvectorBasis i).ofLp
  have hv : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have hnorm : dotProduct v v = 1 := by
    have hn := hA.eigenvectorBasis.orthonormal.1 i
    have hsq := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i)
    rw [hn, one_pow] at hsq
    simpa [v, dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hle := hM v
  rw [hv, dotProduct_smul, smul_eq_mul, hnorm, mul_one, mul_one] at hle
  exact hle

/-- Eigenvalue lower bound from a quadratic-form lower bound on a real symmetric matrix. -/
theorem le_eigenvalues_of_mul_dotProduct_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ v : Fin m → ℝ, c * dotProduct v v ≤ dotProduct v (A *ᵥ v)) (i : Fin m) :
    c ≤ hA.eigenvalues i := by
  let v : Fin m → ℝ := (hA.eigenvectorBasis i).ofLp
  have hv : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have hnorm : dotProduct v v = 1 := by
    have hn := hA.eigenvectorBasis.orthonormal.1 i
    have hsq := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i)
    rw [hn, one_pow] at hsq
    simpa [v, dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hle := hc v
  rw [hv, dotProduct_smul, smul_eq_mul, hnorm, mul_one, mul_one] at hle
  exact hle

/-- The trace of a product of two real positive-semidefinite matrices is nonnegative. -/
theorem trace_mul_posSemidef_nonneg {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  let U : Matrix (Fin m) (Fin m) ℝ := hP.isHermitian.eigenvectorUnitary
  calc
    (P * Q).trace = (U * Matrix.diagonal hP.isHermitian.eigenvalues * Uᵀ * Q).trace :=
      congrArg (fun X ↦ (X * Q).trace) (symm_spectral_eq hP.isHermitian)
    _ = (Matrix.diagonal hP.isHermitian.eigenvalues * (Uᵀ * Q * U)).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = ∑ i : Fin m, hP.isHermitian.eigenvalues i * (Uᵀ * Q * U) i i := by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
    _ ≥ 0 := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP.eigenvalues_nonneg i) ?_
      have hq : (Uᵀ * Q * U) i i = dotProduct (fun j ↦ U j i) (Q *ᵥ fun j ↦ U j i) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hq]
      simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (fun j ↦ U j i)

/-- Trace monotonicity under scalar domination: if `P ≽ 0` and `Q ≼ c I`, then
`tr(P Q) ≤ c tr(P)`. -/
theorem trace_mul_le_smul_trace {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (hP : P.PosSemidef) (hQc : (c • (1 : Matrix (Fin m) (Fin m) ℝ) - Q).PosSemidef) :
    (P * Q).trace ≤ c * P.trace := by
  have hnn := trace_mul_posSemidef_nonneg hP hQc
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul] at hnn
  linarith

/-- Convexity of the matrix exponential on `[0, R]`: if `0 ≼ A ≼ R I` (`R > 0`), then for every
real `θ`, `exp(θ A) ≼ I + ((exp(θ R) - 1) / R) A` in the Loewner order. -/
theorem exp_smul_le_one_add_of_posSemidef_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) {R : ℝ} (hR : 0 < R)
    (hAR : (R • (1 : Matrix (Fin m) (Fin m) ℝ) - A).PosSemidef) (θ : ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) + ((Real.exp (θ * R) - 1) / R) • A -
      NormedSpace.exp (θ • A)).PosSemidef := by
  let hH := hA.isHermitian
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hH
  have hU_inv : U⁻¹ = Uᵀ := eigenvectorUnitary_inv_eq_transpose hH
  have hA_eq : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := symm_spectral_eq hH
  have hθA_eq : θ • A = U * Matrix.diagonal (fun i ↦ θ * hH.eigenvalues i) * U⁻¹ := by
    calc
      θ • A = θ • (U * Matrix.diagonal hH.eigenvalues * Uᵀ) := congrArg (θ • ·) hA_eq
      _ = U * (θ • Matrix.diagonal hH.eigenvalues) * U⁻¹ := by
        rw [hU_inv, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * Matrix.diagonal (fun i ↦ θ * hH.eigenvalues i) * U⁻¹ := by
        congr 2; ext i j; simp [Matrix.diagonal_apply]
  have hexp_eq : NormedSpace.exp (θ • A) =
      U * Matrix.diagonal (fun i ↦ Real.exp (θ * hH.eigenvalues i)) * Uᵀ := by
    calc
      NormedSpace.exp (θ • A)
        = NormedSpace.exp (U * Matrix.diagonal (fun i ↦ θ * hH.eigenvalues i) * U⁻¹) :=
          congrArg NormedSpace.exp hθA_eq
      _ = U * NormedSpace.exp (Matrix.diagonal (fun i ↦ θ * hH.eigenvalues i)) * U⁻¹ :=
          Matrix.exp_conj U _ (eigenvectorUnitary_isUnit hH)
      _ = U * Matrix.diagonal (fun i ↦ Real.exp (θ * hH.eigenvalues i)) * Uᵀ := by
          rw [Matrix.exp_diagonal, hU_inv]
          have hexp_pi : NormedSpace.exp (fun i ↦ θ * hH.eigenvalues i) =
              fun i ↦ Real.exp (θ * hH.eigenvalues i) := by
            ext i; rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
          rw [hexp_pi]
  let c : ℝ := (Real.exp (θ * R) - 1) / R
  let gap : Fin m → ℝ := fun i ↦ 1 + c * hH.eigenvalues i - Real.exp (θ * hH.eigenvalues i)
  have hgap_nn : ∀ i : Fin m, 0 ≤ gap i := by
    intro i
    have hlam0 : 0 ≤ hH.eigenvalues i := hA.eigenvalues_nonneg i
    have hlamR : hH.eigenvalues i ≤ R := by
      apply eigenvalues_le_of_dotProduct_mulVec_le hH
      intro v
      have hnn := hAR.dotProduct_mulVec_nonneg v
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
      linarith
    have ht0 : 0 ≤ hH.eigenvalues i / R := div_nonneg hlam0 hR.le
    have ht1 : hH.eigenvalues i / R ≤ 1 := (div_le_one hR).mpr hlamR
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (θ * R))
      (show 0 ≤ 1 - hH.eigenvalues i / R by linarith) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have harg : hH.eigenvalues i / R * (θ * R) = θ * hH.eigenvalues i := by field_simp [hR.ne']
    rw [harg] at hconv
    have hrhs : 1 - hH.eigenvalues i / R + hH.eigenvalues i / R * Real.exp (θ * R) =
        1 + c * hH.eigenvalues i := by
      simp only [c]; field_simp [hR.ne']; ring
    simp only [gap]
    linarith
  have hM_eq :
      (1 : Matrix (Fin m) (Fin m) ℝ) + c • A - NormedSpace.exp (θ • A) =
        U * Matrix.diagonal gap * Uᵀ := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) =
        U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU_mul]
    have h2 : c • A = U * Matrix.diagonal (fun i ↦ c * hH.eigenvalues i) * Uᵀ := by
      calc
        c • A = c • (U * Matrix.diagonal hH.eigenvalues * Uᵀ) := congrArg (c • ·) hA_eq
        _ = U * (c • Matrix.diagonal hH.eigenvalues) * Uᵀ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        _ = U * Matrix.diagonal (fun i ↦ c * hH.eigenvalues i) * Uᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1, h2, hexp_eq, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul,
      ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [gap]
    · simp [hij]
  rw [hM_eq]
  have hdiag : (Matrix.diagonal gap).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hgap_nn
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same U

/-! ### Spectral-radius doubling and compound-matrix eigenvalue bounds -/

/-- Spectral-radius doubling lemma: for real symmetric `X, Y` with `Y ≽ 0`, every eigenvalue `λ`
of `X Y X` satisfies `λ² ≤ M` for any upper bound `M ≥ 0` on the eigenvalues of
`X² Y² X²`. -/
theorem eig_conj_sq_le {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsHermitian) (hY : Y.PosSemidef)
    (hP : (X * Y * X).IsHermitian) (hQ : (X ^ 2 * Y ^ 2 * X ^ 2).IsHermitian)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, hQ.eigenvalues i ≤ M) (i : Fin m) :
    hP.eigenvalues i ^ 2 ≤ M := by
  have hXsym : Xᵀ = X := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX
  have hYsym : Yᵀ = Y := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hY.isHermitian
  by_cases hlam : hP.eigenvalues i = 0
  · rw [hlam, zero_pow (by norm_num)]; exact hM0
  · let v : Fin m → ℝ := (hP.eigenvectorBasis i).ofLp
    have hv_eig : (X * Y * X) *ᵥ v = hP.eigenvalues i • v := hP.mulVec_eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro h0
      have hn := hP.eigenvectorBasis.orthonormal.1 i
      have hveq : (hP.eigenvectorBasis i : EuclideanSpace ℝ (Fin m)) = 0 := by
        ext j; exact congrFun h0 j
      rw [hveq, norm_zero] at hn; norm_num at hn
    let w : Fin m → ℝ := X *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 : hP.eigenvalues i • v = 0 := by
        rw [← hv_eig, ← Matrix.mulVec_mulVec]; change (X * Y) *ᵥ w = 0
        rw [hw0, Matrix.mulVec_zero]
      exact hlam ((smul_eq_zero.mp h0).resolve_right hv_ne)
    have hww_pos : 0 < dotProduct w w := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
      have hsum : dotProduct w w = ∑ k : Fin m, (w k) ^ 2 := by simp [dotProduct, sq]
      rw [hsum]
      exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
    have hX2Yw : (X ^ 2 * Y) *ᵥ w = hP.eigenvalues i • w := by
      calc
        (X ^ 2 * Y) *ᵥ w = (X * X * Y) *ᵥ (X *ᵥ v) := by rw [sq]
        _ = X *ᵥ ((X * Y * X) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = X *ᵥ (hP.eigenvalues i • v) := by rw [hv_eig]
        _ = hP.eigenvalues i • w := Matrix.mulVec_smul X (hP.eigenvalues i) v
    let A : Matrix (Fin m) (Fin m) ℝ := X ^ 2 * Y
    have hX2T : (X ^ 2)ᵀ = X ^ 2 := by rw [sq, Matrix.transpose_mul, hXsym]
    have hAAt : A * Aᵀ = X ^ 2 * Y ^ 2 * X ^ 2 := by
      calc
        A * Aᵀ = (X ^ 2 * Y) * (Yᵀ * (X ^ 2)ᵀ) := by simp only [A, Matrix.transpose_mul]
        _ = X ^ 2 * (Y * Y) * X ^ 2 := by rw [hYsym, hX2T]; simp only [Matrix.mul_assoc]
        _ = X ^ 2 * Y ^ 2 * X ^ 2 := by rw [← sq]
    have hAtA_herm : (Aᵀ * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have hAtA_eig_le : ∀ j : Fin m, hAtA_herm.eigenvalues j ≤ M := by
      intro j
      by_cases hj0 : hAtA_herm.eigenvalues j ≤ 0
      · exact hj0.trans hM0
      · have hj_pos : 0 < hAtA_herm.eigenvalues j := lt_of_not_ge hj0
        let u : Fin m → ℝ := (hAtA_herm.eigenvectorBasis j).ofLp
        have hu_eig : (Aᵀ * A) *ᵥ u = hAtA_herm.eigenvalues j • u :=
          hAtA_herm.mulVec_eigenvectorBasis j
        have hu_norm : dotProduct u u = 1 := by
          have hn := hAtA_herm.eigenvectorBasis.orthonormal.1 j
          have hsq := EuclideanSpace.norm_sq_eq (hAtA_herm.eigenvectorBasis j)
          rw [hn, one_pow] at hsq
          simpa [u, dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq.symm
        have hAu_norm : dotProduct (A *ᵥ u) (A *ᵥ u) = hAtA_herm.eigenvalues j := by
          calc
            dotProduct (A *ᵥ u) (A *ᵥ u) = dotProduct u ((Aᵀ * A) *ᵥ u) := by
              symm
              rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
            _ = hAtA_herm.eigenvalues j * dotProduct u u := by
              rw [hu_eig, dotProduct_smul, smul_eq_mul]
            _ = hAtA_herm.eigenvalues j := by rw [hu_norm, mul_one]
        have hAu_eig : (A * Aᵀ) *ᵥ (A *ᵥ u) = hAtA_herm.eigenvalues j • (A *ᵥ u) := by
          calc
            (A * Aᵀ) *ᵥ (A *ᵥ u) = A *ᵥ ((Aᵀ * A) *ᵥ u) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = A *ᵥ (hAtA_herm.eigenvalues j • u) := by rw [hu_eig]
            _ = hAtA_herm.eigenvalues j • (A *ᵥ u) := Matrix.mulVec_smul A _ u
        have hQ_bound := dotProduct_mulVec_le_of_eigenvalues_le hQ hM (A *ᵥ u)
        rw [← hAAt, hAu_eig, dotProduct_smul, smul_eq_mul, hAu_norm] at hQ_bound
        nlinarith
    have hquad_le := dotProduct_mulVec_le_of_eigenvalues_le hAtA_herm hAtA_eig_le w
    have hlhs : dotProduct w ((Aᵀ * A) *ᵥ w) = hP.eigenvalues i ^ 2 * dotProduct w w := by
      calc
        dotProduct w ((Aᵀ * A) *ᵥ w) = dotProduct (A *ᵥ w) (A *ᵥ w) := by
          rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
        _ = dotProduct (hP.eigenvalues i • w) (hP.eigenvalues i • w) := by rw [hX2Yw]
        _ = hP.eigenvalues i ^ 2 * dotProduct w w := by
          rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [hlhs] at hquad_le
    nlinarith

/-- Iterated spectral-radius doubling: for real symmetric `X, Y` with `Y ≽ 0` and any `k : ℕ`,
every eigenvalue `λ` of `X Y X` satisfies
`λ ^ (2 ^ k) ≤ M` for any upper bound `M ≥ 0` on the eigenvalues of
`X^(2^k) Y^(2^k) X^(2^k)`. -/
theorem eig_conj_pow_two_pow_le {m : ℕ} :
    ∀ k : ℕ, ∀ {X Y : Matrix (Fin m) (Fin m) ℝ},
      X.IsHermitian → Y.PosSemidef →
      (hP : (X * Y * X).IsHermitian) →
      (hQ : (X ^ (2 ^ k) * Y ^ (2 ^ k) * X ^ (2 ^ k)).IsHermitian) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ i, hQ.eigenvalues i ≤ M) →
      ∀ i : Fin m, hP.eigenvalues i ^ (2 ^ k) ≤ M := by
  intro k
  induction k with
  | zero =>
    intro X Y _ _ hP hQ M _ hM i
    simp only [pow_zero, pow_one] at hQ hM ⊢
    exact hM i
  | succ k ih =>
    intro X Y hX hY hP hQ M hM0 hM i
    have hXsym : Xᵀ = X := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX
    have hYsym : Yᵀ = Y := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hY.isHermitian
    have hX2 : (X ^ 2).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, sq,
        Matrix.transpose_mul, hXsym]
    have hY2 : (Y ^ 2).PosSemidef := by
      have h : Y ^ 2 = Yᴴ * Y := by rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hYsym]
      rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self Y
    have hX2T : (X ^ 2)ᵀ = X ^ 2 := by rw [sq, Matrix.transpose_mul, hXsym]
    have hY2T : (Y ^ 2)ᵀ = Y ^ 2 := by rw [sq, Matrix.transpose_mul, hYsym]
    have hP2 : (X ^ 2 * Y ^ 2 * X ^ 2).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, hX2T, hY2T, Matrix.mul_assoc]
    have hpow_eq : (X ^ 2) ^ (2 ^ k) * (Y ^ 2) ^ (2 ^ k) * (X ^ 2) ^ (2 ^ k) =
        X ^ (2 ^ (k + 1)) * Y ^ (2 ^ (k + 1)) * X ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
    have hQ' : ((X ^ 2) ^ (2 ^ k) * (Y ^ 2) ^ (2 ^ k) * (X ^ 2) ^ (2 ^ k)).IsHermitian := by
      rw [hpow_eq]; exact hQ
    have hM' : ∀ j, hQ'.eigenvalues j ≤ M := by
      intro j; convert hM j using 1; simp only [hpow_eq]
    have hstep_ih : ∀ j : Fin m, hP2.eigenvalues j ^ (2 ^ k) ≤ M :=
      ih hX2 hY2 hP2 hQ' hM0 hM'
    have hP2_nn : ∀ j : Fin m, 0 ≤ hP2.eigenvalues j := by
      have hP2_psd : (X ^ 2 * Y ^ 2 * X ^ 2).PosSemidef := by
        have h : X ^ 2 * Y ^ 2 * X ^ 2 = (Y * X ^ 2)ᴴ * (Y * X ^ 2) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hYsym, hX2T]
          simp only [sq, Matrix.mul_assoc]
        rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self (Y * X ^ 2)
      exact hP2_psd.eigenvalues_nonneg
    have hP_nn : 0 ≤ hP.eigenvalues i := by
      have hP_psd : (X * Y * X).PosSemidef := by
        have h : X * Y * X = Xᴴ * Y * X := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, hXsym]
        rw [h]; exact hY.conjTranspose_mul_mul_same X
      exact hP_psd.eigenvalues_nonneg i
    let ePow : ℝ := ((2 ^ k : ℕ) : ℝ)
    have hePow_pos : 0 < ePow := by positivity
    have hM_root_nn : 0 ≤ M ^ ePow⁻¹ := Real.rpow_nonneg hM0 _
    have hP2_le : ∀ j : Fin m, hP2.eigenvalues j ≤ M ^ ePow⁻¹ := by
      intro j
      have h1 : (hP2.eigenvalues j) ^ ePow ≤ M := by
        rw [show (hP2.eigenvalues j) ^ ePow = (hP2.eigenvalues j) ^ (2 ^ k) from
          Real.rpow_natCast _ (2 ^ k)]
        exact hstep_ih j
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hP2_nn j) _) h1 (inv_nonneg.mpr hePow_pos.le)
      rw [← Real.rpow_mul (hP2_nn j), mul_inv_cancel₀ hePow_pos.ne', Real.rpow_one] at h2
      exact h2
    have hsq : hP.eigenvalues i ^ 2 ≤ M ^ ePow⁻¹ :=
      eig_conj_sq_le hX hY hP hP2 hM_root_nn hP2_le i
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hsq (2 ^ k)
    have hrhs : (M ^ ePow⁻¹) ^ (2 ^ k) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0, inv_mul_cancel₀ hePow_pos.ne',
        Real.rpow_one]
    rw [hrhs, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at hpow
    exact hpow

/-! ### Compound matrix spectral properties (via `PaperLib.LinearAlgebra.Matrix.Adjugate`) -/

private theorem compound_pow (k : ℕ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (n : ℕ) :
    Matrix.compound k (A ^ n) = (Matrix.compound k A) ^ n := by
  induction n with
  | zero => simp [Matrix.compound_one]
  | succ n ih => rw [pow_succ, pow_succ, Matrix.compound_mul, ih]

private theorem compound_diagonal (k : ℕ) {r : ℕ} (d : Fin r → ℝ) :
    Matrix.compound k (Matrix.diagonal d) =
      Matrix.diagonal (fun idx : Fin (r.choose k) ↦
        ∏ i : Fin k,
          d ((Set.powersetCard.ofFinEmbEquiv.symm
            ((Set.powersetCard.finChooseEquiv r k).symm idx)) i)) := by
  ext a b
  rw [Matrix.compound_apply, Matrix.diagonal_apply]
  set ea := Set.powersetCard.ofFinEmbEquiv.symm ((Set.powersetCard.finChooseEquiv r k).symm a)
  set eb := Set.powersetCard.ofFinEmbEquiv.symm ((Set.powersetCard.finChooseEquiv r k).symm b)
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hsub : (Matrix.diagonal d).submatrix ea ea =
        Matrix.diagonal (fun i : Fin k ↦ d (ea i)) := by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, ea.injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
  · simp only [hab, ↓reduceIte]
    have hex : ∃ i : Fin k, ∀ j : Fin k, ea i ≠ eb j := by
      let sa := (Set.powersetCard.finChooseEquiv r k).symm a
      let sb := (Set.powersetCard.finChooseEquiv r k).symm b
      have hset_ne : sa.1 ≠ sb.1 := fun h ↦
        hab ((Set.powersetCard.finChooseEquiv r k).symm.injective (Subtype.ext h))
      have hnot_sub : ¬ (sa.1 ⊆ sb.1) := fun hsub ↦
        hset_ne (Finset.eq_of_subset_of_card_le hsub (by rw [sa.2, sb.2]))
      obtain ⟨x, hxa, hxb⟩ := Finset.not_subset.mp hnot_sub
      have hx_mem : x ∈ Set.range ea :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sa x).mpr hxa
      obtain ⟨i, hi⟩ := hx_mem
      refine ⟨i, fun j h ↦ hxb ?_⟩
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sb x).mp ⟨j, h.symm.trans hi⟩
    obtain ⟨i, hi⟩ := hex
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, hi j, ↓reduceIte]

private def eigOrderEquiv (r : ℕ) : Fin r ≃ Fin r :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))).symm.trans
    (Fin.castOrderIso (Fintype.card_fin r)).toEquiv

private theorem eigenvalues_eq_eigenvalues₀_comp {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (i : Fin r) :
    hA.eigenvalues i =
      hA.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm (eigOrderEquiv r i)) := by
  simp only [Matrix.IsHermitian.eigenvalues, eigOrderEquiv, Equiv.trans_apply,
    RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_eq_self]

/-- For a real symmetric PSD matrix `M ∈ ℝ^{r × r}` and `k ≤ r`, the `k`-th compound matrix
`compound k M` is symmetric PSD, its quadratic form is bounded above by the product of the top
`k` ordered eigenvalues of `M`, and that bound is achieved on a unit vector. -/
private theorem compound_spectral_bounds {r : ℕ} (k : ℕ) (hk : k ≤ r)
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef) :
    let d := fun i : Fin r ↦ hM.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm i)
    let prodTop := ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), d i
    (Matrix.compound k M).PosSemidef ∧
    (∀ v : Fin (r.choose k) → ℝ,
      dotProduct v (Matrix.compound k M *ᵥ v) ≤ prodTop * dotProduct v v) ∧
    (∃ u : Fin (r.choose k) → ℝ, dotProduct u u = 1 ∧
      dotProduct u (Matrix.compound k M *ᵥ u) = prodTop) := by
  intro d prodTop
  let σ := eigOrderEquiv r
  have hd_eq : ∀ i : Fin r, hM.isHermitian.eigenvalues i = d (σ i) :=
    eigenvalues_eq_eigenvalues₀_comp hM.isHermitian
  let U0 : Matrix (Fin r) (Fin r) ℝ := hM.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ U0 i (σ.symm j)
  have hU_orth : Uᵀ * U = 1 := by
    have h0 := eigenvectorUnitary_transpose_mul hM.isHermitian
    ext a b
    have hent := congrFun (congrFun h0 (σ.symm a)) (σ.symm b)
    simpa [U, U0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      σ.symm.injective.eq_iff] using hent
  have hU_orth' : U * Uᵀ = 1 := by
    have h0 := eigenvectorUnitary_mul_transpose hM.isHermitian
    ext a b
    have hent := congrFun (congrFun h0 a) b
    simp only [U, U0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply] at hent ⊢
    exact (Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl).trans hent
  have hM_eq : M = U * Matrix.diagonal d * Uᵀ := by
    rw [symm_spectral_eq hM.isHermitian]
    ext a b
    simp only [U, U0, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    symm
    refine Fintype.sum_equiv σ.symm _ _ fun j ↦ ?_
    rw [hd_eq (σ.symm j), Equiv.apply_symm_apply]
  have hd_nn : ∀ i : Fin r, 0 ≤ d i := fun i ↦ by
    have := hM.eigenvalues_nonneg (σ.symm i)
    rwa [hd_eq, Equiv.apply_symm_apply] at this
  have hd_anti : Antitone d := fun a b hab ↦
    hM.isHermitian.eigenvalues₀_antitone (show (Fin.cast _ a : ℕ) ≤ Fin.cast _ b from hab)
  let cU : Matrix (Fin (r.choose k)) (Fin (r.choose k)) ℝ := Matrix.compound k U
  let cDiag : Fin (r.choose k) → ℝ := fun idx ↦
    ∏ i : Fin k,
      d ((Set.powersetCard.ofFinEmbEquiv.symm
        ((Set.powersetCard.finChooseEquiv r k).symm idx)) i)
  have hcM_eq : Matrix.compound k M = cU * Matrix.diagonal cDiag * cUᵀ := by
    rw [hM_eq, Matrix.compound_mul, Matrix.compound_mul, Matrix.compound_transpose,
      compound_diagonal]
  have hcU_orth : cU * cUᵀ = 1 := by
    rw [← Matrix.compound_transpose, ← Matrix.compound_mul, hU_orth', Matrix.compound_one]
  have hcU_orth' : cUᵀ * cU = 1 := by
    rw [← Matrix.compound_transpose, ← Matrix.compound_mul, hU_orth, Matrix.compound_one]
  have hcM_psd : (Matrix.compound k M).PosSemidef := by
    rw [hcM_eq]
    have hdiag : (Matrix.diagonal cDiag).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun idx ↦ Finset.prod_nonneg fun i _ ↦ hd_nn _
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.mul_mul_conjTranspose_same cU
  have hcDiag_le : ∀ idx : Fin (r.choose k), cDiag idx ≤ prodTop := by
    intro idx
    let e := Set.powersetCard.ofFinEmbEquiv.symm ((Set.powersetCard.finChooseEquiv r k).symm idx)
    have hle_i : ∀ i : Fin k, (i : ℕ) ≤ (e i : ℕ) := by
      have haux : ∀ n : ℕ, ∀ (hn : n < k), n ≤ (e ⟨n, hn⟩ : ℕ) := by
        intro n
        induction n with
        | zero => intro _; exact Nat.zero_le _
        | succ n ih =>
          intro hn
          have hlt : (e ⟨n, Nat.lt_of_succ_lt hn⟩ : ℕ) < (e ⟨n + 1, hn⟩ : ℕ) :=
            e.strictMono (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) < ⟨n + 1, hn⟩ from
              Nat.lt_succ_self n)
          have hprev := ih (Nat.lt_of_succ_lt hn)
          omega
      intro i
      exact haux i.val i.isLt
    have hprodTop_eq : prodTop = ∏ i : Fin k, d (Fin.castLE hk i) := by
      simp only [prodTop]
      symm
      refine Finset.prod_bij (fun i _ ↦ Fin.castLE hk i)
        (fun i _ ↦ by simp [i.isLt])
        (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hprodTop_eq]
    exact Finset.prod_le_prod₀ (fun i _ ↦ hd_nn (e i)) fun i _ ↦
      hd_anti (show (Fin.castLE hk i : ℕ) ≤ (e i : ℕ) from hle_i i)
  have hbound : ∀ v : Fin (r.choose k) → ℝ,
      dotProduct v (Matrix.compound k M *ᵥ v) ≤ prodTop * dotProduct v v := by
    intro v
    let w : Fin (r.choose k) → ℝ := cUᵀ *ᵥ v
    have hquad : dotProduct v (Matrix.compound k M *ᵥ v) = ∑ idx, cDiag idx * (w idx) ^ 2 := by
      rw [hcM_eq]
      have h1 : dotProduct v ((cU * Matrix.diagonal cDiag * cUᵀ) *ᵥ v) =
          dotProduct w (Matrix.diagonal cDiag *ᵥ w) := by
        have hcU : cU = (cUᵀ)ᵀ := (Matrix.transpose_transpose cU).symm
        conv_lhs => rw [hcU]
        exact dotProduct_conj_mulVec cUᵀ (Matrix.diagonal cDiag) v
      rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal, sq]
      exact Finset.sum_congr rfl fun idx _ ↦ by ring
    have hnorm : dotProduct v v = ∑ idx, (w idx) ^ 2 := by
      calc
        dotProduct v v = dotProduct v ((cU * cUᵀ) *ᵥ v) := by rw [hcU_orth, Matrix.one_mulVec]
        _ = dotProduct w w := by rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
        _ = ∑ idx, (w idx) ^ 2 := by simp [dotProduct, sq]
    rw [hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_right (hcDiag_le idx) (sq_nonneg _)
  have hsTop_card : (Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k)).card = k := by
    have hbij := Finset.card_bij
      (s := Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k))
      (t := (Finset.univ : Finset (Fin k)))
      (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun i _ ↦ ⟨Fin.castLE hk i, by simp [i.isLt], Fin.ext rfl⟩)
    simpa using hbij
  let sTop : Set.powersetCard (Fin r) k :=
    ⟨Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < k), hsTop_card⟩
  let idxTop : Fin (r.choose k) := Set.powersetCard.finChooseEquiv r k sTop
  have hdiag_top : cDiag idxTop = prodTop := by
    simp only [cDiag, idxTop, Equiv.symm_apply_apply]
    exact Set.powersetCard.prod_comp_ofFinEmbEquiv_symm sTop d
  let u : Fin (r.choose k) → ℝ := cU *ᵥ Pi.single idxTop (1 : ℝ)
  have hu_norm : dotProduct u u = 1 := by
    calc
      dotProduct u u = dotProduct (Pi.single idxTop 1) ((cUᵀ * cU) *ᵥ Pi.single idxTop 1) := by
        symm
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
      _ = dotProduct (Pi.single idxTop 1) (Pi.single idxTop (1 : ℝ)) := by
        rw [hcU_orth', Matrix.one_mulVec]
      _ = 1 := by simp [dotProduct, Pi.single_apply]
  have hu_quad : dotProduct u (Matrix.compound k M *ᵥ u) = prodTop := by
    have hcUt_u : cUᵀ *ᵥ u = Pi.single idxTop (1 : ℝ) := by
      simp only [u, Matrix.mulVec_mulVec, hcU_orth', Matrix.one_mulVec]
    rw [hcM_eq]
    have h1 : dotProduct u ((cU * Matrix.diagonal cDiag * cUᵀ) *ᵥ u) =
        dotProduct (cUᵀ *ᵥ u) (Matrix.diagonal cDiag *ᵥ (cUᵀ *ᵥ u)) := by
      have hcU : cU = (cUᵀ)ᵀ := (Matrix.transpose_transpose cU).symm
      conv_lhs => rw [hcU]
      exact dotProduct_conj_mulVec cUᵀ (Matrix.diagonal cDiag) u
    rw [h1, hcUt_u]
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, hdiag_top]
  exact ⟨hcM_psd, hbound, u, hu_norm, hu_quad⟩

private theorem posDef_conj_symm {r : ℕ} {X Y : Matrix (Fin r) (Fin r) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (X * Y * X).PosDef := by
  have hXsym : Xᵀ = X := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.isHermitian
  have hYsym : Yᵀ = Y := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hY.isHermitian
  have hX_inj : Function.Injective X.mulVec := by
    intro a b hab
    have hsub : X *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    by_contra hne
    have hpos := hX.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [hsub, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, hXsym, hYsym, Matrix.mul_assoc]
  · intro v hv
    have hXv : X *ᵥ v ≠ 0 := fun h0 ↦ hv (hX_inj (by rw [h0, Matrix.mulVec_zero]))
    have hdot : dotProduct (star v) ((X * Y * X) *ᵥ v) =
        dotProduct (star (X *ᵥ v)) (Y *ᵥ (X *ᵥ v)) := by
      simp only [star_trivial]
      have hXeq : X * Y * X = Xᵀ * Y * X := by rw [hXsym]
      rw [hXeq]
      exact dotProduct_conj_mulVec X Y v
    rw [hdot]
    exact hY.dotProduct_mulVec_pos hXv

private theorem posDef_pow {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) (m : ℕ) :
    (A ^ m).PosDef := by
  rw [symm_pow_eq_conj_diagonal hA.isHermitian m]
  let U : Matrix (Fin r) (Fin r) ℝ := hA.isHermitian.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hA.isHermitian
  have hdiag : (Matrix.diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ m)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ pow_pos (hA.eigenvalues_pos i) m
  have hU_inj : Function.Injective (fun v : Fin r → ℝ ↦ v ᵥ* U) := by
    intro a b hab
    have h1 := congrArg (· ᵥ* Uᵀ) hab
    simpa [Matrix.vecMul_vecMul, hU_mul] using h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same hU_inj

/-- Trace inequality at every dyadic Trotter step: for real symmetric positive-definite matrices
`X, Y ∈ ℝ^{r × r}` and any `k : ℕ`, `tr((X Y X)^{2^k}) ≤ tr(X^{2^k} Y^{2^k} X^{2^k})`. -/
theorem trace_conj_pow_two_pow_le {r : ℕ} (k : ℕ) {X Y : Matrix (Fin r) (Fin r) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    ((X * Y * X) ^ (2 ^ k)).trace ≤ (X ^ (2 ^ k) * Y ^ (2 ^ k) * X ^ (2 ^ k)).trace := by
  have hXsym : Xᵀ = X := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.isHermitian
  have hP_pd : (X * Y * X).PosDef := posDef_conj_symm hX hY
  have hQ_pd : (X ^ (2 ^ k) * Y ^ (2 ^ k) * X ^ (2 ^ k)).PosDef :=
    posDef_conj_symm (posDef_pow hX (2 ^ k)) (posDef_pow hY (2 ^ k))
  let x : Fin r → ℝ := fun i ↦
    (hP_pd.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm i)) ^ (2 ^ k)
  let y : Fin r → ℝ := fun i ↦
    hQ_pd.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm i)
  have hP_eig0_pos : ∀ i : Fin r,
      0 < hP_pd.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm i) := by
    intro i
    have h1 := hP_pd.eigenvalues_pos ((eigOrderEquiv r).symm i)
    rwa [eigenvalues_eq_eigenvalues₀_comp hP_pd.isHermitian, Equiv.apply_symm_apply] at h1
  have hx_pos : ∀ i, 0 < x i := fun i ↦ pow_pos (hP_eig0_pos i) (2 ^ k)
  have hy_pos : ∀ i, 0 < y i := fun i ↦ by
    have h1 := hQ_pd.eigenvalues_pos ((eigOrderEquiv r).symm i)
    rwa [eigenvalues_eq_eigenvalues₀_comp hQ_pd.isHermitian, Equiv.apply_symm_apply] at h1
  have hx_anti : Antitone x := fun a b hab ↦
    pow_le_pow_left₀ (hP_eig0_pos b).le
      (hP_pd.isHermitian.eigenvalues₀_antitone
        (show (Fin.cast _ a : ℕ) ≤ Fin.cast _ b from hab)) _
  let ePow : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hePow_pos : 0 < ePow := by positivity
  have hprod : ∀ j ≤ r,
      ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < j), x i ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < j), y i := by
    intro j hj
    obtain ⟨hcP_psd, _, u, hu_norm, hu_quad⟩ := compound_spectral_bounds j hj hP_pd.posSemidef
    obtain ⟨hcQ_psd, hcQ_bound, _, _, _⟩ := compound_spectral_bounds j hj hQ_pd.posSemidef
    have hcX_herm : (Matrix.compound j X).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.compound_transpose, hXsym]
    have hcY_psd : (Matrix.compound j Y).PosSemidef :=
      (compound_spectral_bounds j hj hY.posSemidef).1
    have hcP_eq : Matrix.compound j (X * Y * X) =
        Matrix.compound j X * Matrix.compound j Y * Matrix.compound j X := by
      rw [Matrix.compound_mul, Matrix.compound_mul]
    have hcQ_eq : Matrix.compound j (X ^ (2 ^ k) * Y ^ (2 ^ k) * X ^ (2 ^ k)) =
        Matrix.compound j X ^ (2 ^ k) * Matrix.compound j Y ^ (2 ^ k) *
          Matrix.compound j X ^ (2 ^ k) := by
      rw [Matrix.compound_mul, Matrix.compound_mul, compound_pow, compound_pow]
    have hcP_herm :
        (Matrix.compound j X * Matrix.compound j Y * Matrix.compound j X).IsHermitian := by
      rw [← hcP_eq]; exact hcP_psd.isHermitian
    have hcQ_herm :
        (Matrix.compound j X ^ (2 ^ k) * Matrix.compound j Y ^ (2 ^ k) *
          Matrix.compound j X ^ (2 ^ k)).IsHermitian := by
      rw [← hcQ_eq]; exact hcQ_psd.isHermitian
    set M := ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < j), y i
    have hM0 : 0 ≤ M := Finset.prod_nonneg fun i _ ↦ (hy_pos i).le
    have hcQ_eig_le : ∀ idx, hcQ_herm.eigenvalues idx ≤ M := fun idx ↦
      eigenvalues_le_of_dotProduct_mulVec_le hcQ_herm
        (fun v ↦ by rw [← hcQ_eq]; exact hcQ_bound v) idx
    have hstep := eig_conj_pow_two_pow_le k hcX_herm hcY_psd hcP_herm hcQ_herm hM0 hcQ_eig_le
    set prodP := ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < j),
      hP_pd.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm i)
    have hcP_eig_le : ∀ idx, hcP_herm.eigenvalues idx ≤ M ^ ePow⁻¹ := by
      intro idx
      have hnn : 0 ≤ hcP_herm.eigenvalues idx := by
        have : (Matrix.compound j X * Matrix.compound j Y * Matrix.compound j X).PosSemidef := by
          rw [← hcP_eq]; exact hcP_psd
        exact this.eigenvalues_nonneg idx
      have h1 : (hcP_herm.eigenvalues idx) ^ ePow ≤ M := by
        rw [show (hcP_herm.eigenvalues idx) ^ ePow = (hcP_herm.eigenvalues idx) ^ (2 ^ k) from
          Real.rpow_natCast _ (2 ^ k)]
        exact hstep idx
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 (inv_nonneg.mpr hePow_pos.le)
      rw [← Real.rpow_mul hnn, mul_inv_cancel₀ hePow_pos.ne', Real.rpow_one] at h2
      exact h2
    have hu_le := dotProduct_mulVec_le_of_eigenvalues_le hcP_herm hcP_eig_le u
    rw [← hcP_eq, hu_quad, hu_norm, mul_one] at hu_le
    have hprodP_nn : 0 ≤ prodP := Finset.prod_nonneg fun i _ ↦ (hP_eig0_pos i).le
    have hpow := pow_le_pow_left₀ hprodP_nn hu_le (2 ^ k)
    have hrhs : (M ^ ePow⁻¹) ^ (2 ^ k) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0, inv_mul_cancel₀ hePow_pos.ne',
        Real.rpow_one]
    rw [hrhs] at hpow
    have hprod_x : ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ (i : ℕ) < j), x i =
        prodP ^ (2 ^ k) := by
      simp only [x, prodP, Finset.prod_pow]
    rwa [hprod_x]
  have hsum := sum_le_sum_of_prod_prefix_le x y hx_pos hy_pos hx_anti hprod
  have htr_P : ((X * Y * X) ^ (2 ^ k)).trace = ∑ i : Fin r, x i := by
    rw [symm_pow_eq_conj_diagonal hP_pd.isHermitian (2 ^ k), Matrix.trace_mul_cycle,
      eigenvectorUnitary_transpose_mul hP_pd.isHermitian, Matrix.one_mul, Matrix.trace_diagonal]
    exact Fintype.sum_equiv (eigOrderEquiv r) _ _ fun i ↦ by
      simp only [x, eigenvalues_eq_eigenvalues₀_comp hP_pd.isHermitian]
  have htr_Q : (X ^ (2 ^ k) * Y ^ (2 ^ k) * X ^ (2 ^ k)).trace = ∑ i : Fin r, y i := by
    rw [hQ_pd.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Fintype.sum_equiv (eigOrderEquiv r) _ _ fun i ↦ by
      simp only [y, eigenvalues_eq_eigenvalues₀_comp hQ_pd.isHermitian]
  rw [htr_P, htr_Q]
  exact hsum

/-! ### Elementary Banach-algebra Lie–Trotter product formula -/

section LieTrotter

variable {𝔸 : Type*} [NormedRing 𝔸]

private theorem norm_pow_sub_pow_le {S T : 𝔸} {M : ℝ} (hS : ‖S‖ ≤ M) (hT : ‖T‖ ≤ M)
    (hM : 0 ≤ M) :
    ∀ n : ℕ, ‖S ^ n - T ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖S - T‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hdecomp : S ^ (n + 2) - T ^ (n + 2) =
          S ^ (n + 1) * (S - T) + (S ^ (n + 1) - T ^ (n + 1)) * T := by
        rw [pow_succ, pow_succ]; noncomm_ring
      rw [hdecomp]
      have h1 : ‖S ^ (n + 1) * (S - T)‖ ≤ M ^ (n + 1) * ‖S - T‖ := by
        calc
          ‖S ^ (n + 1) * (S - T)‖ ≤ ‖S ^ (n + 1)‖ * ‖S - T‖ := norm_mul_le _ _
          _ ≤ ‖S‖ ^ (n + 1) * ‖S - T‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le' S (Nat.succ_pos n)) (norm_nonneg _)
          _ ≤ M ^ (n + 1) * ‖S - T‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg S) hS _) (norm_nonneg _)
      have h2 : ‖(S ^ (n + 1) - T ^ (n + 1)) * T‖ ≤
          ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * ‖S - T‖ := by
        calc
          ‖(S ^ (n + 1) - T ^ (n + 1)) * T‖
            ≤ ‖S ^ (n + 1) - T ^ (n + 1)‖ * ‖T‖ := norm_mul_le _ _
          _ ≤ (((n + 1 : ℕ) : ℝ) * M ^ n * ‖S - T‖) * M :=
            mul_le_mul ih hT (norm_nonneg T) (by positivity)
          _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * ‖S - T‖ := by rw [pow_succ]; ring
      have hadd : M ^ (n + 1) * ‖S - T‖ + ((n + 1 : ℕ) : ℝ) * M ^ (n + 1) * ‖S - T‖ =
          ((n + 2 : ℕ) : ℝ) * M ^ (n + 1) * ‖S - T‖ := by push_cast; ring
      simpa only [Nat.add_sub_cancel] using
        (norm_add_le _ _).trans ((add_le_add h1 h2).trans hadd.le)

variable [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

omit [CompleteSpace 𝔸] in
private theorem norm_exp_le_of_norm_one_le (h1 : ‖(1 : 𝔸)‖ ≤ 1) (Z : 𝔸) :
    ‖NormedSpace.exp Z‖ ≤ Real.exp ‖Z‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ,
    NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hbound : ∀ n : ℕ,
      ‖((n.factorial : ℝ)⁻¹) • Z ^ n‖ ≤ ((n.factorial : ℝ)⁻¹) * ‖Z‖ ^ n := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    cases n with
    | zero => simpa using h1
    | succ n =>
      exact mul_le_mul_of_nonneg_left (norm_pow_le' Z (Nat.succ_pos n))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsum : Summable (fun n : ℕ ↦ ‖((n.factorial : ℝ)⁻¹) • Z ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
      (by simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖Z‖)
  calc
    ‖∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • Z ^ n‖
      ≤ ∑' n : ℕ, ‖((n.factorial : ℝ)⁻¹) • Z ^ n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • ‖Z‖ ^ n :=
      Summable.tsum_le_tsum (fun n ↦ by simpa [smul_eq_mul] using hbound n) hsum
        (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖Z‖)

private theorem norm_exp_sub_one_add_le (Z : 𝔸) :
    ‖NormedSpace.exp Z - (1 + Z)‖ ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ := by
  have hhas : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • Z ^ n) (NormedSpace.exp Z) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z
  have hshift := (hasSum_nat_add_iff' 2).mpr hhas
  have hhead : ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹) • Z ^ i = 1 + Z := by
    simp [Finset.sum_range_succ]
  rw [hhead] at hshift
  rw [← hshift.tsum_eq]
  have hterm : ∀ n : ℕ,
      ‖(((n + 2).factorial : ℝ)⁻¹) • Z ^ (n + 2)‖ ≤
        ‖Z‖ ^ 2 * (((n.factorial : ℝ)⁻¹) * ‖Z‖ ^ n) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hinv : (((n + 2).factorial : ℝ)⁻¹) ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n 2)))
    have hpow : ‖Z ^ (n + 2)‖ ≤ ‖Z‖ ^ 2 * ‖Z‖ ^ n :=
      (norm_pow_le' Z (Nat.succ_pos (n + 1))).trans_eq (by
        rw [show (n + 1).succ = n + 2 from rfl, pow_add, mul_comm])
    calc
      (((n + 2).factorial : ℝ)⁻¹) * ‖Z ^ (n + 2)‖
        ≤ (n.factorial : ℝ)⁻¹ * (‖Z‖ ^ 2 * ‖Z‖ ^ n) :=
          mul_le_mul hinv hpow (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ‖Z‖ ^ 2 * ((n.factorial : ℝ)⁻¹ * ‖Z‖ ^ n) := by ring
  have hrhs_sum :
      Summable (fun n : ℕ ↦ ‖Z‖ ^ 2 * (((n.factorial : ℝ)⁻¹) * ‖Z‖ ^ n)) := by
    simpa [smul_eq_mul] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖Z‖).mul_left (‖Z‖ ^ 2)
  have hlhs_sum :
      Summable (fun n : ℕ ↦ ‖(((n + 2).factorial : ℝ)⁻¹) • Z ^ (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hrhs_sum
  calc
    ‖∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • Z ^ (n + 2)‖
      ≤ ∑' n : ℕ, ‖(((n + 2).factorial : ℝ)⁻¹) • Z ^ (n + 2)‖ :=
        norm_tsum_le_tsum_norm hlhs_sum
    _ ≤ ∑' n : ℕ, ‖Z‖ ^ 2 * (((n.factorial : ℝ)⁻¹) * ‖Z‖ ^ n) :=
      Summable.tsum_le_tsum hterm hlhs_sum hrhs_sum
    _ = ‖Z‖ ^ 2 * Real.exp ‖Z‖ := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      simp [smul_eq_mul]

private theorem exp_nsmul_real [NormedAlgebra ℚ 𝔸] (n : ℕ) (Z : 𝔸) :
    NormedSpace.exp ((n : ℝ) • Z) = NormedSpace.exp Z ^ n := by
  rw [← NormedSpace.exp_nsmul, Nat.cast_smul_eq_nsmul]

/-- Symmetric Lie–Trotter product formula in a Banach algebra with `‖1‖ ≤ 1`:
`(exp(X / (2n)) * exp(Y / n) * exp(X / (2n)))^n → exp(X + Y)` as `n → ∞`. -/
theorem tendsto_symm_trotter [NormedAlgebra ℚ 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (X Y : 𝔸) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (NormedSpace.exp ((1 / (2 * (n : ℝ))) • X) *
          NormedSpace.exp ((1 / (n : ℝ)) • Y) *
          NormedSpace.exp ((1 / (2 * (n : ℝ))) • X)) ^ n)
      Filter.atTop (nhds (NormedSpace.exp (X + Y))) := by
  let a : ℝ := ‖X‖ + ‖Y‖
  have ha0 : 0 ≤ a := add_nonneg (norm_nonneg X) (norm_nonneg Y)
  let E : ℝ := Real.exp a
  have hE1 : 1 ≤ E := Real.one_le_exp ha0
  let C0 : ℝ := 8 * (a ^ 2 * E ^ 3)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖(NormedSpace.exp ((1 / (2 * (n : ℝ))) • X) *
          NormedSpace.exp ((1 / (n : ℝ)) • Y) *
          NormedSpace.exp ((1 / (2 * (n : ℝ))) • X)) ^ n -
        NormedSpace.exp (X + Y)‖ ≤ E * C0 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    let t : ℝ := 1 / (n : ℝ)
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
    let eX : 𝔸 := NormedSpace.exp ((t / 2) • X)
    let eY : 𝔸 := NormedSpace.exp (t • Y)
    let S : 𝔸 := eX * eY * eX
    let T : 𝔸 := NormedSpace.exp (t • (X + Y))
    have hTn : T ^ n = NormedSpace.exp (X + Y) := by
      rw [← exp_nsmul_real, smul_smul,
        show (n : ℝ) * t = 1 by simp only [t]; field_simp [hn_pos.ne'], one_smul]
    have hS_eq :
        NormedSpace.exp ((1 / (2 * (n : ℝ))) • X) *
          NormedSpace.exp ((1 / (n : ℝ)) • Y) *
          NormedSpace.exp ((1 / (2 * (n : ℝ))) • X) = S := by
      have ht2 : 1 / (2 * (n : ℝ)) = t / 2 := by simp only [t]; ring
      rw [ht2]
    rw [hS_eq, ← hTn]
    let M : ℝ := Real.exp (t * a)
    have hM0 : 0 ≤ M := (Real.exp_pos _).le
    have hX_le : ‖X‖ ≤ a := le_add_of_nonneg_right (norm_nonneg Y)
    have hY_le : ‖Y‖ ≤ a := le_add_of_nonneg_left (norm_nonneg X)
    have heX_norm : ‖eX‖ ≤ Real.exp (t / 2 * ‖X‖) :=
      (norm_exp_le_of_norm_one_le h1 _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg (by positivity)])
    have heY_norm : ‖eY‖ ≤ Real.exp (t * ‖Y‖) :=
      (norm_exp_le_of_norm_one_le h1 _).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg ht0.le])
    have hS_norm : ‖S‖ ≤ M := by
      calc
        ‖S‖ ≤ ‖eX‖ * ‖eY‖ * ‖eX‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Real.exp (t / 2 * ‖X‖) * Real.exp (t * ‖Y‖) *
            Real.exp (t / 2 * ‖X‖) := by gcongr
        _ = M := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [a]; ring
    have hT_norm : ‖T‖ ≤ M :=
      (norm_exp_le_of_norm_one_le h1 _).trans (Real.exp_le_exp.mpr (by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
        exact mul_le_mul_of_nonneg_left (norm_add_le X Y) ht0.le))
    have hMpow : M ^ (n - 1) ≤ E := by
      have hMn : M ^ n = E := by
        rw [← Real.exp_nat_mul]; congr 1; simp only [t, a]; field_simp [hn_pos.ne']
      exact (pow_le_pow_right₀ (Real.one_le_exp (mul_nonneg ht0.le ha0))
        (Nat.sub_le n 1)).trans_eq hMn
    -- Bound the 8 remainder terms of `S - T`.
    let rX : 𝔸 := eX - (1 + (t / 2) • X)
    let rY : 𝔸 := eY - (1 + t • Y)
    let rT : 𝔸 := T - (1 + t • (X + Y))
    have hrem_le : ∀ {Z : 𝔸}, ‖Z‖ ≤ t * a →
        ‖NormedSpace.exp Z - (1 + Z)‖ ≤ t ^ 2 * a ^ 2 * E := by
      intro Z hZ
      have h1' : ‖Z‖ ^ 2 ≤ t ^ 2 * a ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg Z) hZ 2
      have h2' : Real.exp ‖Z‖ ≤ E := Real.exp_le_exp.mpr (hZ.trans (by nlinarith))
      exact (norm_exp_sub_one_add_le Z).trans
        (mul_le_mul h1' h2' (Real.exp_pos _).le (by positivity))
    have hrX : ‖rX‖ ≤ t ^ 2 * a ^ 2 * E := hrem_le (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith)
    have hrY : ‖rY‖ ≤ t ^ 2 * a ^ 2 * E := hrem_le (by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]; nlinarith)
    have hrT : ‖rT‖ ≤ t ^ 2 * a ^ 2 * E := hrem_le (by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_left (norm_add_le X Y) ht0.le)
    have heX_E : ‖eX‖ ≤ E := heX_norm.trans (Real.exp_le_exp.mpr (by nlinarith))
    have heY_E : ‖eY‖ ≤ E := heY_norm.trans (Real.exp_le_exp.mpr (by nlinarith))
    have h1a_E : 1 + t * a ≤ E := by
      have hle : t * a ≤ a := by nlinarith
      have h1' := (Real.add_one_le_exp (t * a)).trans (Real.exp_le_exp.mpr hle)
      linarith
    have hnorm_1X : ‖(1 : 𝔸) + (t / 2) • X‖ ≤ E := by
      calc
        ‖(1 : 𝔸) + (t / 2) • X‖
          ≤ ‖(1 : 𝔸)‖ + ‖(t / 2) • X‖ := norm_add_le _ _
        _ = ‖(1 : 𝔸)‖ + t / 2 * ‖X‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 1 + t * a := by nlinarith
        _ ≤ E := h1a_E
    have hnorm_1Y : ‖(1 : 𝔸) + t • Y‖ ≤ E := by
      calc
        ‖(1 : 𝔸) + t • Y‖ ≤ ‖(1 : 𝔸)‖ + ‖t • Y‖ := norm_add_le _ _
        _ = ‖(1 : 𝔸)‖ + t * ‖Y‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
        _ ≤ 1 + t * a := by nlinarith
        _ ≤ E := h1a_E
    have hpoly :
        (1 + (t / 2) • X) * (1 + t • Y) * (1 + (t / 2) • X) - (1 + t • (X + Y)) =
          (t ^ 2 / 2) • (X * Y) + (t ^ 2 / 2) • (Y * X) +
          (t ^ 2 / 4) • (X * X) + (t ^ 3 / 4) • (X * Y * X) := by
      have hx2 : (t / 2) • X + (t / 2) • X = t • X := by rw [← add_smul]; ring_nf
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        smul_smul, smul_add]
      rw [show t / 2 * t = t ^ 2 / 2 by ring, show t * (t / 2) = t ^ 2 / 2 by ring,
        show t / 2 * (t / 2) = t ^ 2 / 4 by ring,
        show t / 2 * (t ^ 2 / 2) = t ^ 3 / 4 by ring]
      have h1' : (1 : 𝔸) + (t / 2) • X + (t • Y + (t ^ 2 / 2) • (X * Y)) +
          ((t / 2) • X + (t ^ 2 / 4) • (X * X) +
            ((t ^ 2 / 2) • (Y * X) + (t ^ 3 / 4) • (X * Y * X))) =
          (1 + ((t / 2) • X + (t / 2) • X) + t • Y) +
          ((t ^ 2 / 2) • (X * Y) + (t ^ 2 / 2) • (Y * X) +
            (t ^ 2 / 4) • (X * X) + (t ^ 3 / 4) • (X * Y * X)) := by abel
      rw [h1', hx2]
      abel
    have hST_eq : S - T =
        rX * (eY * eX) +
        (1 + (t / 2) • X) * (rY * eX) +
        (1 + (t / 2) • X) * (1 + t • Y) * rX +
        (t ^ 2 / 2) • (X * Y) + (t ^ 2 / 2) • (Y * X) +
        (t ^ 2 / 4) • (X * X) + (t ^ 3 / 4) • (X * Y * X) - rT := by
      have hdecomp : S - T =
          rX * (eY * eX) +
          (1 + (t / 2) • X) * (rY * eX) +
          (1 + (t / 2) • X) * (1 + t • Y) * rX +
          ((1 + (t / 2) • X) * (1 + t • Y) * (1 + (t / 2) • X) -
            (1 + t • (X + Y))) - rT := by
        simp only [S, rX, rY, rT]
        noncomm_ring
      rw [hdecomp, hpoly]
      abel
    let B : ℝ := t ^ 2 * a ^ 2 * E ^ 3
    have hE3 : 1 ≤ E ^ 3 := one_le_pow₀ hE1
    have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
    have b1 : ‖rX * (eY * eX)‖ ≤ B := by
      calc
        ‖rX * (eY * eX)‖ ≤ ‖rX‖ * (‖eY‖ * ‖eX‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (t ^ 2 * a ^ 2 * E) * (E * E) := by gcongr
        _ = B := by simp only [B]; ring
    have b2 : ‖(1 + (t / 2) • X) * (rY * eX)‖ ≤ B := by
      calc
        ‖(1 + (t / 2) • X) * (rY * eX)‖
          ≤ ‖(1 : 𝔸) + (t / 2) • X‖ * (‖rY‖ * ‖eX‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ E * (t ^ 2 * a ^ 2 * E * E) := by gcongr
        _ = B := by simp only [B]; ring
    have b3 : ‖(1 + (t / 2) • X) * (1 + t • Y) * rX‖ ≤ B := by
      calc
        ‖(1 + (t / 2) • X) * (1 + t • Y) * rX‖
          ≤ ‖(1 : 𝔸) + (t / 2) • X‖ * ‖(1 : 𝔸) + t • Y‖ * ‖rX‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ E * E * (t ^ 2 * a ^ 2 * E) := by gcongr
        _ = B := by simp only [B]; ring
    have hmul_le_B : ∀ {c : ℝ} {W : 𝔸},
        0 ≤ c → c ≤ t ^ 2 → ‖W‖ ≤ a ^ 2 → ‖c • W‖ ≤ B := by
      intro c W hc0 hcW hW
      rw [norm_smul, Real.norm_of_nonneg hc0]
      calc
        c * ‖W‖ ≤ t ^ 2 * a ^ 2 := mul_le_mul hcW hW (norm_nonneg W) (sq_nonneg t)
        _ ≤ t ^ 2 * a ^ 2 * E ^ 3 := le_mul_of_one_le_right (by positivity) hE3
        _ = B := rfl
    have hXY : ‖X * Y‖ ≤ a ^ 2 :=
      (norm_mul_le X Y).trans ((mul_le_mul hX_le hY_le (norm_nonneg Y) ha0).trans_eq (sq a).symm)
    have hYX : ‖Y * X‖ ≤ a ^ 2 :=
      (norm_mul_le Y X).trans ((mul_le_mul hY_le hX_le (norm_nonneg X) ha0).trans_eq (sq a).symm)
    have hXX : ‖X * X‖ ≤ a ^ 2 :=
      (norm_mul_le X X).trans ((mul_le_mul hX_le hX_le (norm_nonneg X) ha0).trans_eq (sq a).symm)
    have b4 : ‖(t ^ 2 / 2) • (X * Y)‖ ≤ B :=
      hmul_le_B (by positivity) (by linarith [sq_nonneg t]) hXY
    have b5 : ‖(t ^ 2 / 2) • (Y * X)‖ ≤ B :=
      hmul_le_B (by positivity) (by linarith [sq_nonneg t]) hYX
    have b6 : ‖(t ^ 2 / 4) • (X * X)‖ ≤ B :=
      hmul_le_B (by positivity) (by linarith [sq_nonneg t]) hXX
    have b7 : ‖(t ^ 3 / 4) • (X * Y * X)‖ ≤ B := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hXYX : ‖X * Y * X‖ ≤ a ^ 3 := by
        calc
          ‖X * Y * X‖ ≤ ‖X * Y‖ * ‖X‖ := norm_mul_le _ _
          _ ≤ a ^ 2 * a := mul_le_mul hXY hX_le (norm_nonneg X) (sq_nonneg a)
          _ = a ^ 3 := by ring
      have ha_E : a ≤ E := by linarith [Real.add_one_le_exp a]
      have ha_E3 : a ≤ E ^ 3 := ha_E.trans (le_self_pow₀ hE1 (by norm_num))
      have ha3 : a ^ 3 ≤ a ^ 2 * E ^ 3 := by
        calc
          a ^ 3 = a ^ 2 * a := by ring
          _ ≤ a ^ 2 * E ^ 3 := mul_le_mul_of_nonneg_left ha_E3 (sq_nonneg a)
      have ht3 : t ^ 3 / 4 ≤ t ^ 2 := by
        have ht_le : t ^ 3 ≤ t ^ 2 := by
          calc
            t ^ 3 = t ^ 2 * t := by ring
            _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)
            _ = t ^ 2 := mul_one _
        linarith [pow_nonneg ht0.le 3]
      exact (mul_le_mul ht3 (hXYX.trans ha3) (norm_nonneg _) (by positivity)).trans_eq
        (by simp only [B]; ring)
    have b8 : ‖rT‖ ≤ B := by
      calc
        ‖rT‖ ≤ t ^ 2 * a ^ 2 * E := hrT
        _ ≤ t ^ 2 * a ^ 2 * E * E ^ 2 := le_mul_of_one_le_right (by positivity) hE2
        _ = B := by simp only [B]; ring
    have hST_bound : ‖S - T‖ ≤ C0 * t ^ 2 := by
      rw [hST_eq]
      let u1 : 𝔸 := rX * (eY * eX)
      let u2 : 𝔸 := (1 + (t / 2) • X) * (rY * eX)
      let u3 : 𝔸 := (1 + (t / 2) • X) * (1 + t • Y) * rX
      let u4 : 𝔸 := (t ^ 2 / 2) • (X * Y)
      let u5 : 𝔸 := (t ^ 2 / 2) • (Y * X)
      let u6 : 𝔸 := (t ^ 2 / 4) • (X * X)
      let u7 : 𝔸 := (t ^ 3 / 4) • (X * Y * X)
      have h12 : ‖u1 + u2‖ ≤ 2 * B := by linarith [norm_add_le u1 u2, b1, b2]
      have h13 : ‖u1 + u2 + u3‖ ≤ 3 * B := by linarith [norm_add_le (u1 + u2) u3, h12, b3]
      have h14 : ‖u1 + u2 + u3 + u4‖ ≤ 4 * B := by
        linarith [norm_add_le (u1 + u2 + u3) u4, h13, b4]
      have h15 : ‖u1 + u2 + u3 + u4 + u5‖ ≤ 5 * B := by
        linarith [norm_add_le (u1 + u2 + u3 + u4) u5, h14, b5]
      have h16 : ‖u1 + u2 + u3 + u4 + u5 + u6‖ ≤ 6 * B := by
        linarith [norm_add_le (u1 + u2 + u3 + u4 + u5) u6, h15, b6]
      have h17 : ‖u1 + u2 + u3 + u4 + u5 + u6 + u7‖ ≤ 7 * B := by
        linarith [norm_add_le (u1 + u2 + u3 + u4 + u5 + u6) u7, h16, b7]
      have h18 : ‖u1 + u2 + u3 + u4 + u5 + u6 + u7 - rT‖ ≤ 8 * B := by
        linarith [norm_sub_le (u1 + u2 + u3 + u4 + u5 + u6 + u7) rT, h17, b8]
      exact h18.trans_eq (by simp only [C0, B]; ring)
    calc
      ‖S ^ n - T ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖S - T‖ :=
        norm_pow_sub_pow_le hS_norm hT_norm hM0 n
      _ ≤ (n : ℝ) * E * (C0 * t ^ 2) := by gcongr
      _ = E * C0 / (n : ℝ) := by simp only [t]; field_simp [hn_pos.ne']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ E * C0 / (n : ℝ)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound n hn
  · simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := E * C0)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

end LieTrotter

/-! ### Golden–Thompson inequality (`tr(exp(A + B)) ≤ tr(exp(A) exp(B))`) -/

/-- **Golden–Thompson Inequality** for real symmetric matrices `A, B ∈ ℝ^{r × r}`:
`tr(exp(A + B)) ≤ tr(exp(A) exp(B))`. -/
theorem trace_exp_add_le_trace_exp_mul_exp {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  by_cases hr : r = 0
  · subst hr; simp [Matrix.trace]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
    have htrot : Filter.Tendsto
        (fun n : ℕ ↦
          (NormedSpace.exp ((1 / (2 * (n : ℝ))) • A) *
            NormedSpace.exp ((1 / (n : ℝ)) • B) *
            NormedSpace.exp ((1 / (2 * (n : ℝ))) • A)) ^ n)
        Filter.atTop (nhds (NormedSpace.exp (A + B))) := by
      open scoped Matrix.Norms.Operator in
      have h1 : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 := by
        have : NormOneClass (Matrix (Fin r) (Fin r) ℝ) := Matrix.linfty_opNormOneClass
        simp
      exact tendsto_symm_trotter (𝔸 := Matrix (Fin r) (Fin r) ℝ) h1 A B
    have hsubseq : Filter.Tendsto (fun k : ℕ ↦ 2 ^ k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k ↦ (Nat.lt_two_pow_self (n := k)).le) Filter.tendsto_id
    have htrot2 := htrot.comp hsubseq
    have htrace_cont : Continuous (Matrix.trace : Matrix (Fin r) (Fin r) ℝ → ℝ) := by
      have haux : ∀ s : Finset (Fin r),
          Continuous (fun M : Matrix (Fin r) (Fin r) ℝ ↦ ∑ i ∈ s, M i i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have ha_cont : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M a a) :=
            (continuous_apply a).comp (continuous_apply a)
          exact (ha_cont.add ih).congr fun M ↦ by simp [Pi.add_apply, Finset.sum_insert ha]
      exact haux Finset.univ
    have htr_tendsto := (htrace_cont.tendsto (NormedSpace.exp (A + B))).comp htrot2
    refine le_of_tendsto htr_tendsto (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    let X : Matrix (Fin r) (Fin r) ℝ := NormedSpace.exp ((1 / (2 * ((2 ^ k : ℕ) : ℝ))) • A)
    let Y : Matrix (Fin r) (Fin r) ℝ := NormedSpace.exp ((1 / ((2 ^ k : ℕ) : ℝ)) • B)
    have hX_herm : ((1 / (2 * ((2 ^ k : ℕ) : ℝ))) • A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]
    have hY_herm : ((1 / ((2 ^ k : ℕ) : ℝ)) • B).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hB.eq]
    have hX_pd : X.PosDef := exp_posDef_of_isHermitian hX_herm
    have hY_pd : Y.PosDef := exp_posDef_of_isHermitian hY_herm
    have hstep := trace_conj_pow_two_pow_le k hX_pd hY_pd
    have hpos : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    have hXk : X ^ (2 ^ k) = NormedSpace.exp ((1 / 2 : ℝ) • A) := by
      simp only [X]
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 2; field_simp [hpos]
    have hYk : Y ^ (2 ^ k) = NormedSpace.exp B := by
      simp only [Y]
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        show ((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ)) = 1 by field_simp [hpos], one_smul]
    have hrhs : (X ^ (2 ^ k) * Y ^ (2 ^ k) * X ^ (2 ^ k)).trace =
        (NormedSpace.exp A * NormedSpace.exp B).trace := by
      rw [hXk, hYk, Matrix.trace_mul_cycle]
      have hcomm : Commute ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • A) := Commute.refl _
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
      norm_num
    rw [← hrhs]
    exact hstep

end

end Papers.arxiv_2002_06296
