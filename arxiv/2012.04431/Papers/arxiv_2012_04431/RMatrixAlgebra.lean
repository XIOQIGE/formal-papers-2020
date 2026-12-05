module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Caudrelier, Matteo Stoppato, Benoît
   Vicedo, "On the Zakharov–Mikhailov action: 4d Chern–Simons origin and covariant
   Poisson algebra of the Lax connection", arXiv:2012.04431, https://arxiv.org/abs/2012.04431,
   DOI: https://doi.org/10.1007/s11005-021-01425-x. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04431.LaxResidues

/-!
# Tensor-Leg Permutation Algebra and Rational Classical $r$-Matrix for Zakharov–Mikhailov Systems

This module constructs the matrix tensor-leg embeddings (`matLeg1`, `matLeg2`, `tripleLeg12`,
`tripleLeg13`, `tripleLeg23`), the permutation operator $P_{12}$, and the rational classical
$r$-matrix $r_{12}(z) = -z^{-1} P_{12}$ over $M_N(\mathbb{C}) \otimes_{\mathbb{C}} M_N(\mathbb{C})$,
and proves the spectral partial-fraction bracket identities, skew-symmetry, classical Yang–Baxter
equation, and concrete $GL_2(\mathbb{C})$ sign discrepancy under standard Lean axioms.

## Main declarations

- **Tensor-leg embeddings, permutation operator, and rational $r$-matrix**:
  `Papers.«arxiv-2012.04431».matLeg1`, `Papers.«arxiv-2012.04431».matLeg2`,
  `Papers.«arxiv-2012.04431».permTensor`, `Papers.«arxiv-2012.04431».permTensor_mul_permTensor`,
  `Papers.«arxiv-2012.04431».permTensor_mul_tmul_mul_permTensor`,
  `Papers.«arxiv-2012.04431».sum_kronecker_eq_commutator_matLeg1_permTensor`,
  `Papers.«arxiv-2012.04431».commutator_matLeg1_permTensor_eq_neg_matLeg2`,
  `Papers.«arxiv-2012.04431».rationalRMatrix`, `Papers.«arxiv-2012.04431».unnegatedRMatrix`,
  `Papers.«arxiv-2012.04431».laxXi_rMatrix_bracket`,
  `Papers.«arxiv-2012.04431».laxEta_rMatrix_bracket`,
  `Papers.«arxiv-2012.04431».rationalRMatrix_skew`, `Papers.«arxiv-2012.04431».tripleLeg12`,
  `Papers.«arxiv-2012.04431».tripleLeg13`, `Papers.«arxiv-2012.04431».tripleLeg23`,
  `Papers.«arxiv-2012.04431».rationalRMatrix_cybe`,
  `Papers.«arxiv-2012.04431».exists_unnegatedRMatrix_sign_discrepancy`.

## Source correspondence

- Section 3.2–3.3 (eqs. (3.7), (3.8)): tensor-leg embeddings, permutation
  operator $P_{12}$, rational $r$-matrix identities, skew-symmetry, and classical Yang–Baxter
  equation.

## Formalization notes

- In Section 3.3, combining the negative sign in eq. (2.13) with eq. (3.8) yields
  `rationalRMatrix N (z - w) = -((z - w)⁻¹ • permTensor N)` rather than
  `+((z - w)⁻¹ • permTensor N)`; `exists_unnegatedRMatrix_sign_discrepancy` gives a concrete
  $GL_2(\mathbb{C})$ counterexample.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Papers.arxiv_2012_04431

private lemma matrix_eq_sum_single_one_aux {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    M = ∑ i : Fin N, ∑ j : Fin N, M i j • Matrix.single i j (1 : ℂ) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q] <;> simp +contextual
  · intro i _ hip
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hip]
  · simp

/-! ### 1. Tensor-Leg Embeddings and Permutation Operator -/

section TensorRMatrix

/-- First tensor-leg embedding $M \mapsto M \otimes 1$ in $M_N(\mathbb{C}) \otimes_{\mathbb{C}}
M_N(\mathbb{C})$. -/
def matLeg1 {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  M ⊗ₜ[ℂ] 1

/-- Definitional unfolding of `matLeg1`. -/
theorem matLeg1_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    matLeg1 M = M ⊗ₜ[ℂ] (1 : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

@[simp, grind =]
theorem matLeg1_zero {N : ℕ} : matLeg1 (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  simp [matLeg1]

@[simp, grind =]
theorem matLeg1_one {N : ℕ} : matLeg1 (1 : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  rfl

@[simp, grind =]
theorem matLeg1_add {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    matLeg1 (M₁ + M₂) = matLeg1 M₁ + matLeg1 M₂ := by
  simp [matLeg1, TensorProduct.add_tmul]

@[simp, grind =]
theorem matLeg1_sub {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    matLeg1 (M₁ - M₂) = matLeg1 M₁ - matLeg1 M₂ := by
  simp [matLeg1, TensorProduct.sub_tmul]

@[simp, grind =]
theorem matLeg1_neg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    matLeg1 (-M) = -matLeg1 M := by
  simp [matLeg1, TensorProduct.neg_tmul]

@[simp, grind =]
theorem matLeg1_smul {N : ℕ} (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    matLeg1 (c • M) = c • matLeg1 M := by
  simp [matLeg1, TensorProduct.smul_tmul']

@[simp, grind =]
theorem matLeg1_mul {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    matLeg1 (M₁ * M₂) = matLeg1 M₁ * matLeg1 M₂ := by
  simp [matLeg1]

@[simp]
theorem matLeg1_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℂ) :
    matLeg1 (∑ i ∈ s, M i) = ∑ i ∈ s, matLeg1 (M i) := by
  simp [matLeg1, TensorProduct.sum_tmul]

/-- Second tensor-leg embedding $M \mapsto 1 \otimes M$ in $M_N(\mathbb{C}) \otimes_{\mathbb{C}}
M_N(\mathbb{C})$. -/
def matLeg2 {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  1 ⊗ₜ[ℂ] M

/-- Definitional unfolding of `matLeg2`. -/
theorem matLeg2_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    matLeg2 M = (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₜ[ℂ] M :=
  rfl

@[simp, grind =]
theorem matLeg2_zero {N : ℕ} : matLeg2 (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  simp [matLeg2]

@[simp, grind =]
theorem matLeg2_one {N : ℕ} : matLeg2 (1 : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  rfl

@[simp, grind =]
theorem matLeg2_add {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    matLeg2 (M₁ + M₂) = matLeg2 M₁ + matLeg2 M₂ := by
  simp [matLeg2, TensorProduct.tmul_add]

@[simp, grind =]
theorem matLeg2_sub {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    matLeg2 (M₁ - M₂) = matLeg2 M₁ - matLeg2 M₂ := by
  simp [matLeg2, TensorProduct.tmul_sub]

@[simp, grind =]
theorem matLeg2_neg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    matLeg2 (-M) = -matLeg2 M := by
  simp [matLeg2, TensorProduct.tmul_neg]

@[simp, grind =]
theorem matLeg2_smul {N : ℕ} (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    matLeg2 (c • M) = c • matLeg2 M := by
  simp [matLeg2, TensorProduct.tmul_smul]

@[simp, grind =]
theorem matLeg2_mul {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    matLeg2 (M₁ * M₂) = matLeg2 M₁ * matLeg2 M₂ := by
  simp [matLeg2]

@[simp]
theorem matLeg2_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin N) (Fin N) ℂ) :
    matLeg2 (∑ i ∈ s, M i) = ∑ i ∈ s, matLeg2 (M i) := by
  simp [matLeg2, TensorProduct.tmul_sum]

/-- Tensor legs `matLeg1 A` and `matLeg2 B` always commute and multiply to $A \otimes B$. -/
theorem matLeg1_mul_matLeg2 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matLeg1 A * matLeg2 B = A ⊗ₜ[ℂ] B := by
  simp [matLeg1, matLeg2]

theorem matLeg2_mul_matLeg1 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matLeg2 B * matLeg1 A = A ⊗ₜ[ℂ] B := by
  simp [matLeg1, matLeg2]

/-- Permutation operator $P_{12} = \sum_{i,j=1}^N E_{ij} \otimes E_{ji}$ in
$M_N(\mathbb{C}) \otimes_{\mathbb{C}} M_N(\mathbb{C})$. -/
def permTensor (N : ℕ) : Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  ∑ i : Fin N, ∑ j : Fin N, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ)

/-- Definitional unfolding of `permTensor`. -/
theorem permTensor_def (N : ℕ) :
    permTensor N =
      ∑ i : Fin N, ∑ j : Fin N, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ) :=
  rfl

private lemma sum_single_diag_one (N : ℕ) :
    ∑ i : Fin N, Matrix.single i i (1 : ℂ) = 1 := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p] <;> simp +contextual [eq_comm]

/-- Involution identity $P_{12}^2 = 1$. -/
@[simp]
theorem permTensor_mul_permTensor (N : ℕ) : permTensor N * permTensor N = 1 := by
  calc
    permTensor N * permTensor N
        = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (Matrix.single i j (1 : ℂ) * Matrix.single k l (1 : ℂ)) ⊗ₜ[ℂ]
              (Matrix.single j i (1 : ℂ) * Matrix.single l k (1 : ℂ)) := by
          rw [permTensor_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [Algebra.TensorProduct.tmul_mul_tmul]
    _ = ∑ i : Fin N, ∑ j : Fin N,
          Matrix.single i i (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j j (1 : ℂ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hl
              rw [Matrix.single_mul_single_of_ne _ _ _ _ hl.symm, TensorProduct.tmul_zero]
            · simp
          · intro k _ hk
            exact Finset.sum_eq_zero fun l _ ↦ by
              rw [Matrix.single_mul_single_of_ne _ _ _ _ hk.symm, TensorProduct.zero_tmul]
          · simp
    _ = (∑ i : Fin N, Matrix.single i i (1 : ℂ)) ⊗ₜ[ℂ]
          (∑ j : Fin N, Matrix.single j j (1 : ℂ)) := by
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TensorProduct.tmul_sum]
    _ = 1 := by simp [sum_single_diag_one, Algebra.TensorProduct.one_def]

private lemma triple_sum_rotate {M : Type*} [AddCommMonoid M] {N : ℕ}
    (f : Fin N → Fin N → Fin N → M) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, f i j k) =
      ∑ j : Fin N, ∑ k : Fin N, ∑ i : Fin N, f i j k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

/-- Swap conjugation identity $P_{12} (A \otimes B) P_{12} = B \otimes A$. -/
@[simp]
theorem permTensor_mul_tmul_mul_permTensor {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    permTensor N * (A ⊗ₜ[ℂ] B) * permTensor N = B ⊗ₜ[ℂ] A := by
  have hterm : ∀ i j k l : Fin N,
      (Matrix.single i j (1 : ℂ) * A * Matrix.single k l (1 : ℂ)) ⊗ₜ[ℂ]
        (Matrix.single j i (1 : ℂ) * B * Matrix.single l k (1 : ℂ)) =
      (B i l • Matrix.single i l (1 : ℂ)) ⊗ₜ[ℂ] (A j k • Matrix.single j k (1 : ℂ)) := by
    intro i j k l
    rw [Matrix.single_mul_mul_single, Matrix.single_mul_mul_single]
    have h1 : Matrix.single i l (1 * A j k * 1) = A j k • Matrix.single i l (1 : ℂ) := by
      ext p q; simp [Matrix.single_apply]
    have h2 : Matrix.single j k (1 * B i l * 1) = B i l • Matrix.single j k (1 : ℂ) := by
      ext p q; simp [Matrix.single_apply]
    rw [h1, h2, TensorProduct.smul_tmul, smul_comm (A j k) (B i l), ← TensorProduct.smul_tmul]
  calc
    permTensor N * (A ⊗ₜ[ℂ] B) * permTensor N
        = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (Matrix.single i j (1 : ℂ) * A * Matrix.single k l (1 : ℂ)) ⊗ₜ[ℂ]
              (Matrix.single j i (1 : ℂ) * B * Matrix.single l k (1 : ℂ)) := by
          rw [permTensor_def, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [Algebra.TensorProduct.tmul_mul_tmul]
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N, ∑ k : Fin N,
          (B i l • Matrix.single i l (1 : ℂ)) ⊗ₜ[ℂ] (A j k • Matrix.single j k (1 : ℂ)) := by
          simp_rw [hterm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ i : Fin N, ∑ l : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (B i l • Matrix.single i l (1 : ℂ)) ⊗ₜ[ℂ] (A j k • Matrix.single j k (1 : ℂ)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = B ⊗ₜ[ℂ] A := by
          simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul,
            ← matrix_eq_sum_single_one_aux]

@[simp]
theorem permTensor_mul_matLeg1_mul_permTensor {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    permTensor N * matLeg1 M * permTensor N = matLeg2 M := by
  simp [matLeg1, matLeg2]

@[simp]
theorem permTensor_mul_matLeg2_mul_permTensor {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    permTensor N * matLeg2 M * permTensor N = matLeg1 M := by
  simp [matLeg1, matLeg2]

/-- Coordinate commutator identity
$\sum_{i,j,k,l} (\delta_{jk} M_{il} - \delta_{il} M_{kj}) E_{ij} \otimes E_{kl} = [M_1, P_{12}]$.
-/
theorem sum_kronecker_eq_commutator_matLeg1_permTensor {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      ((if j = k then M i l else 0) - (if i = l then M k j else 0)) •
        (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ))) =
      matLeg1 M * permTensor N - permTensor N * matLeg1 M := by
  have hcol : ∀ p q : Fin N,
      M * Matrix.single p q (1 : ℂ) = ∑ i : Fin N, M i p • Matrix.single i q (1 : ℂ) := by
    intro p q; ext r s
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    rw [Finset.sum_eq_single p, Finset.sum_eq_single r] <;> simp +contextual [eq_comm]
  have hrow : ∀ p q : Fin N,
      Matrix.single p q (1 : ℂ) * M = ∑ j : Fin N, M q j • Matrix.single p j (1 : ℂ) := by
    intro p q; ext r s
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    rw [Finset.sum_eq_single q, Finset.sum_eq_single s] <;> simp +contextual [eq_comm]
  have h1 : matLeg1 M * permTensor N =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (if j = k then M i l else 0) •
          (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ)) := by
    calc
      matLeg1 M * permTensor N
          = ∑ p : Fin N, ∑ q : Fin N, ∑ i : Fin N,
              M i p • (Matrix.single i q (1 : ℂ) ⊗ₜ[ℂ] Matrix.single q p (1 : ℂ)) := by
            rw [matLeg1_def, permTensor_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [Algebra.TensorProduct.tmul_mul_tmul, Matrix.one_mul, hcol,
              TensorProduct.sum_tmul, TensorProduct.smul_tmul']
      _ = ∑ q : Fin N, ∑ p : Fin N, ∑ i : Fin N,
            M i p • (Matrix.single i q (1 : ℂ) ⊗ₜ[ℂ] Matrix.single q p (1 : ℂ)) := Finset.sum_comm
      _ = ∑ q : Fin N, ∑ i : Fin N, ∑ p : Fin N,
            M i p • (Matrix.single i q (1 : ℂ) ⊗ₜ[ℂ] Matrix.single q p (1 : ℂ)) :=
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            M i l • (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j l (1 : ℂ)) := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (if j = k then M i l else 0) •
              (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          symm
          rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
  have h2 : permTensor N * matLeg1 M =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (if i = l then M k j else 0) •
          (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ)) := by
    calc
      permTensor N * matLeg1 M
          = ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin N,
              M q j • (Matrix.single p j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single q p (1 : ℂ)) := by
            rw [matLeg1_def, permTensor_def, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [Algebra.TensorProduct.tmul_mul_tmul, Matrix.mul_one, hrow,
              TensorProduct.sum_tmul, TensorProduct.smul_tmul']
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            M k j • (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k i (1 : ℂ)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (if i = l then M k j else 0) •
              (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k l (1 : ℂ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          symm
          rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  rw [h1, h2]
  simp_rw [sub_smul, Finset.sum_sub_distrib]

/-- Antisymmetry $[M_1, P_{12}] = -[M_2, P_{12}]$. -/
theorem commutator_matLeg1_permTensor_eq_neg_matLeg2 {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    matLeg1 M * permTensor N - permTensor N * matLeg1 M =
      -(matLeg2 M * permTensor N - permTensor N * matLeg2 M) := by
  have h1 : matLeg1 M * permTensor N = permTensor N * matLeg2 M := by
    calc
      matLeg1 M * permTensor N
          = permTensor N * (permTensor N * matLeg1 M * permTensor N) := by
            simp only [← mul_assoc, permTensor_mul_permTensor, one_mul]
      _ = permTensor N * matLeg2 M := by rw [permTensor_mul_matLeg1_mul_permTensor]
  have h2 : permTensor N * matLeg1 M = matLeg2 M * permTensor N := by
    calc
      permTensor N * matLeg1 M
          = (permTensor N * matLeg1 M * permTensor N) * permTensor N := by
            simp only [mul_assoc, permTensor_mul_permTensor, mul_one]
      _ = matLeg2 M * permTensor N := by rw [permTensor_mul_matLeg1_mul_permTensor]
  rw [h1, h2]
  abel

/-! ### 2. Rational Classical $r$-Matrix, Skew-Symmetry, and CYBE -/

/-- Repaired rational classical $r$-matrix $r_{12}(z) = -z^{-1} P_{12}$ matching the minus sign in
`laxXi` and `laxEta`. -/
def rationalRMatrix (N : ℕ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  -(z⁻¹ • permTensor N)

/-- Definitional unfolding of `rationalRMatrix`. -/
theorem rationalRMatrix_def (N : ℕ) (z : ℂ) :
    rationalRMatrix N z = -(z⁻¹ • permTensor N) :=
  rfl

/-- Unnegated rational $r$-matrix $z^{-1} P_{12}$ (as written on line 733 of `main.tex`). -/
def unnegatedRMatrix (N : ℕ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  z⁻¹ • permTensor N

/-- Definitional unfolding of `unnegatedRMatrix`. -/
theorem unnegatedRMatrix_def (N : ℕ) (z : ℂ) :
    unnegatedRMatrix N z = z⁻¹ • permTensor N :=
  rfl

/-- Relation between `rationalRMatrix` and `unnegatedRMatrix`. -/
theorem rationalRMatrix_eq_neg_unnegatedRMatrix (N : ℕ) (z : ℂ) :
    rationalRMatrix N z = -unnegatedRMatrix N z :=
  rfl

@[simp]
theorem rationalRMatrix_zero (N : ℕ) : rationalRMatrix N 0 = 0 := by
  simp [rationalRMatrix]

@[simp]
theorem rationalRMatrix_neg (N : ℕ) (z : ℂ) :
    rationalRMatrix N (-z) = -rationalRMatrix N z := by
  simp [rationalRMatrix, inv_neg]

/-- Exact spectral partial-fraction $r$-matrix identity for `laxXi 0 a U`:
$$\sum_{m=1}^{N_1} \frac{[(U_m)_1, P_{12}]}{(z - a_m)(w - a_m)}
= [r_{12}(z - w), (\mathcal{L}_\xi)_1(z) + (\mathcal{L}_\xi)_2(w)].$$ -/
theorem laxXi_rMatrix_bracket {N N₁ : ℕ} (a : Fin N₁ → ℂ)
    (U : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) {z w : ℂ} (hzw : z ≠ w)
    (hza : ∀ m : Fin N₁, z ≠ a m) (hwa : ∀ m : Fin N₁, w ≠ a m) :
    ∑ m : Fin N₁, ((z - a m) * (w - a m))⁻¹ •
        (matLeg1 (U m) * permTensor N - permTensor N * matLeg1 (U m)) =
      rationalRMatrix N (z - w) * (matLeg1 (laxXi 0 a U z) + matLeg2 (laxXi 0 a U w)) -
        (matLeg1 (laxXi 0 a U z) + matLeg2 (laxXi 0 a U w)) * rationalRMatrix N (z - w) := by
  have hr : rationalRMatrix N (z - w) = (w - z)⁻¹ • permTensor N := by
    rw [rationalRMatrix_def, ← neg_smul, ← inv_neg, neg_sub]
  have hlhs :
      ∑ m : Fin N₁, ((z - a m) * (w - a m))⁻¹ •
          (matLeg1 (U m) * permTensor N - permTensor N * matLeg1 (U m)) =
        (w - z)⁻¹ • (∑ m : Fin N₁, (z - a m)⁻¹ •
          (matLeg1 (U m) * permTensor N - permTensor N * matLeg1 (U m)) -
          ∑ m : Fin N₁, (w - a m)⁻¹ •
          (matLeg1 (U m) * permTensor N - permTensor N * matLeg1 (U m))) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inv_sub_mul_sub_eq (hza m) (hwa m) hzw]
    module
  have h1 :
      permTensor N * matLeg1 (laxXi 0 a U z) - matLeg1 (laxXi 0 a U z) * permTensor N =
        ∑ m : Fin N₁, (z - a m)⁻¹ •
          (matLeg1 (U m) * permTensor N - permTensor N * matLeg1 (U m)) := by
    rw [laxXi_zero_left, matLeg1_neg, matLeg1_sum]
    simp_rw [matLeg1_smul, mul_neg, neg_mul, neg_sub_neg, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
  have h2 :
      permTensor N * matLeg2 (laxXi 0 a U w) - matLeg2 (laxXi 0 a U w) * permTensor N =
        -∑ m : Fin N₁, (w - a m)⁻¹ •
          (matLeg1 (U m) * permTensor N - permTensor N * matLeg1 (U m)) := by
    rw [laxXi_zero_left, matLeg2_neg, matLeg2_sum]
    simp_rw [matLeg2_smul, mul_neg, neg_mul, neg_sub_neg, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    have hc : matLeg2 (U m) * permTensor N - permTensor N * matLeg2 (U m) =
        -(matLeg1 (U m) * permTensor N - permTensor N * matLeg1 (U m)) := by
      rw [commutator_matLeg1_permTensor_eq_neg_matLeg2, neg_neg]
    rw [hc, smul_neg]
  rw [hlhs, hr, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
  congr 1
  rw [mul_add, add_mul]
  calc
    ∑ m : Fin N₁, (z - a m)⁻¹ •
          (matLeg1 (U m) * permTensor N - permTensor N * matLeg1 (U m)) -
        ∑ m : Fin N₁, (w - a m)⁻¹ •
          (matLeg1 (U m) * permTensor N - permTensor N * matLeg1 (U m))
        = (permTensor N * matLeg1 (laxXi 0 a U z) - matLeg1 (laxXi 0 a U z) * permTensor N) +
            (permTensor N * matLeg2 (laxXi 0 a U w) - matLeg2 (laxXi 0 a U w) * permTensor N) := by
          rw [h1, h2, sub_eq_add_neg]
    _ = permTensor N * matLeg1 (laxXi 0 a U z) + permTensor N * matLeg2 (laxXi 0 a U w) -
          (matLeg1 (laxXi 0 a U z) * permTensor N + matLeg2 (laxXi 0 a U w) * permTensor N) := by
          abel

/-- Exact spectral partial-fraction $r$-matrix identity for `laxEta 0 b V`:
$$\sum_{n=1}^{N_2} \frac{[(V_n)_1, P_{12}]}{(z - b_n)(w - b_n)}
= [r_{12}(z - w), (\mathcal{L}_\eta)_1(z) + (\mathcal{L}_\eta)_2(w)].$$ -/
theorem laxEta_rMatrix_bracket {N N₂ : ℕ} (b : Fin N₂ → ℂ)
    (V : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) {z w : ℂ} (hzw : z ≠ w)
    (hzb : ∀ n : Fin N₂, z ≠ b n) (hwb : ∀ n : Fin N₂, w ≠ b n) :
    ∑ n : Fin N₂, ((z - b n) * (w - b n))⁻¹ •
        (matLeg1 (V n) * permTensor N - permTensor N * matLeg1 (V n)) =
      rationalRMatrix N (z - w) * (matLeg1 (laxEta 0 b V z) + matLeg2 (laxEta 0 b V w)) -
        (matLeg1 (laxEta 0 b V z) + matLeg2 (laxEta 0 b V w)) * rationalRMatrix N (z - w) :=
  laxXi_rMatrix_bracket b V hzw hzb hwb

/-- Skew-symmetry (ultralocality) $P_{12} r_{12}(-z) P_{12} = -r_{12}(z)$ of `rationalRMatrix`.
-/
theorem rationalRMatrix_skew (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    permTensor N * rationalRMatrix N (-z) * permTensor N = -rationalRMatrix N z := by
  have hswap : permTensor N * permTensor N * permTensor N = permTensor N := by
    rw [permTensor_mul_permTensor, one_mul]
  have hinv_neg : (-z)⁻¹ = -z⁻¹ := by field_simp [hz]
  calc
    permTensor N * rationalRMatrix N (-z) * permTensor N
        = permTensor N * (-((-z)⁻¹ • permTensor N)) * permTensor N := rfl
    _ = -((-z)⁻¹ • (permTensor N * permTensor N * permTensor N)) := by
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    _ = z⁻¹ • permTensor N := by
      rw [hswap, hinv_neg, neg_smul, neg_neg]
    _ = -rationalRMatrix N z := by
      simp [rationalRMatrix]

/-- First two-leg embedding into the threefold tensor algebra $(M_N \otimes M_N) \otimes M_N$. -/
def tripleLeg12 {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    (Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ) ⊗[ℂ]
      Matrix (Fin N) (Fin N) ℂ :=
  X ⊗ₜ[ℂ] 1

/-- Definitional unfolding of `tripleLeg12`. -/
theorem tripleLeg12_def {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    tripleLeg12 X = X ⊗ₜ[ℂ] (1 : Matrix (Fin N) (Fin N) ℂ) :=
  rfl

@[simp, grind =]
theorem tripleLeg12_smul {N : ℕ} (c : ℂ)
    (X : Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    tripleLeg12 (c • X) = c • tripleLeg12 X := by
  simp [tripleLeg12, TensorProduct.smul_tmul']

@[simp, grind =]
theorem tripleLeg12_neg {N : ℕ}
    (X : Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    tripleLeg12 (-X) = -tripleLeg12 X := by
  simp [tripleLeg12, TensorProduct.neg_tmul]

@[simp, grind =]
theorem tripleLeg12_mul {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    tripleLeg12 (X * Y) = tripleLeg12 X * tripleLeg12 Y := by
  simp [tripleLeg12]

/-- Embedding of the first and third tensor legs into $(M_N \otimes M_N) \otimes M_N$. -/
def tripleLeg13 {N : ℕ} :
    Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ →ₐ[ℂ]
      (Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ) ⊗[ℂ]
        Matrix (Fin N) (Fin N) ℂ :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id ℂ _)

/-- Definitional evaluation of `tripleLeg13` on a pure tensor. -/
@[simp, grind =]
theorem tripleLeg13_tmul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    tripleLeg13 (A ⊗ₜ[ℂ] B) = (A ⊗ₜ[ℂ] (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₜ[ℂ] B :=
  rfl

/-- Embedding of the second and third tensor legs into $(M_N \otimes M_N) \otimes M_N$. -/
def tripleLeg23 {N : ℕ} :
    Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ →ₐ[ℂ]
      (Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] Matrix (Fin N) (Fin N) ℂ) ⊗[ℂ]
        Matrix (Fin N) (Fin N) ℂ :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id ℂ _)

/-- Definitional evaluation of `tripleLeg23` on a pure tensor. -/
@[simp, grind =]
theorem tripleLeg23_tmul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    tripleLeg23 (A ⊗ₜ[ℂ] B) = ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₜ[ℂ] A) ⊗ₜ[ℂ] B :=
  rfl

private lemma triple_perm_cycle_eq (N : ℕ) :
    (tripleLeg23 (permTensor N) * tripleLeg12 (permTensor N) =
      tripleLeg12 (permTensor N) * tripleLeg13 (permTensor N)) ∧
    (tripleLeg13 (permTensor N) * tripleLeg23 (permTensor N) =
      tripleLeg12 (permTensor N) * tripleLeg13 (permTensor N)) ∧
    (tripleLeg23 (permTensor N) * tripleLeg13 (permTensor N) =
      tripleLeg13 (permTensor N) * tripleLeg12 (permTensor N)) ∧
    (tripleLeg12 (permTensor N) * tripleLeg23 (permTensor N) =
      tripleLeg13 (permTensor N) * tripleLeg12 (permTensor N)) := by
  have h12 : tripleLeg12 (permTensor N) =
      ∑ i : Fin N, ∑ j : Fin N,
        (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ)) ⊗ₜ[ℂ]
          (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simp only [tripleLeg12_def, permTensor_def, TensorProduct.sum_tmul]
  have h13 : tripleLeg13 (permTensor N) =
      ∑ i : Fin N, ∑ j : Fin N,
        (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₜ[ℂ]
          Matrix.single j i (1 : ℂ) := by
    simp only [permTensor_def, map_sum, tripleLeg13_tmul]
  have h23 : tripleLeg23 (permTensor N) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₜ[ℂ] Matrix.single i j (1 : ℂ)) ⊗ₜ[ℂ]
          Matrix.single j i (1 : ℂ) := by
    simp only [permTensor_def, map_sum, tripleLeg23_tmul]
  have h1213 : tripleLeg12 (permTensor N) * tripleLeg13 (permTensor N) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (Matrix.single i k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ)) ⊗ₜ[ℂ]
          Matrix.single k j (1 : ℂ) := by
    rw [h12, h13, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    · intro p _ hpj
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne _ _ _ _ hpj.symm]
    · simp
  have h1312 : tripleLeg13 (permTensor N) * tripleLeg12 (permTensor N) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j k (1 : ℂ)) ⊗ₜ[ℂ]
          Matrix.single k i (1 : ℂ) := by
    calc
      tripleLeg13 (permTensor N) * tripleLeg12 (permTensor N)
          = ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N,
              (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j k (1 : ℂ)) ⊗ₜ[ℂ]
                Matrix.single k i (1 : ℂ) := by
            rw [h13, h12, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single k]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [Algebra.TensorProduct.tmul_mul_tmul]
            · intro p _ hpk
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun j _ ↦ by
                simp [Algebra.TensorProduct.tmul_mul_tmul,
                  Matrix.single_mul_single_of_ne _ _ _ _ hpk.symm]
            · simp
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  have h1223 : tripleLeg12 (permTensor N) * tripleLeg23 (permTensor N) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j k (1 : ℂ)) ⊗ₜ[ℂ]
          Matrix.single k i (1 : ℂ) := by
    rw [h12, h23, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    · intro p _ hpi
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [Algebra.TensorProduct.tmul_mul_tmul, Matrix.single_mul_single_of_ne _ _ _ _ hpi.symm]
    · simp
  refine ⟨?_, ?_, ?_, h1223.trans h1312.symm⟩
  · rw [h1213]
    calc
      tripleLeg23 (permTensor N) * tripleLeg12 (permTensor N)
          = ∑ p : Fin N, ∑ k : Fin N, ∑ i : Fin N,
              (Matrix.single i k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single p i (1 : ℂ)) ⊗ₜ[ℂ]
                Matrix.single k p (1 : ℂ) := by
            rw [h23, h12, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single k]
            · simp [Algebra.TensorProduct.tmul_mul_tmul]
            · intro j _ hjk
              simp only [Algebra.TensorProduct.tmul_mul_tmul, Matrix.one_mul, Matrix.mul_one]
              rw [Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm, TensorProduct.tmul_zero,
                TensorProduct.zero_tmul]
            · simp
      _ = ∑ p : Fin N, ∑ i : Fin N, ∑ k : Fin N,
            (Matrix.single i k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single p i (1 : ℂ)) ⊗ₜ[ℂ]
              Matrix.single k p (1 : ℂ) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  · rw [h1213]
    calc
      tripleLeg13 (permTensor N) * tripleLeg23 (permTensor N)
          = ∑ p : Fin N, ∑ k : Fin N, ∑ i : Fin N,
              (Matrix.single p k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single i p (1 : ℂ)) ⊗ₜ[ℂ]
                Matrix.single k i (1 : ℂ) := by
            rw [h13, h23, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single p]
            · simp [Algebra.TensorProduct.tmul_mul_tmul]
            · intro j _ hjp
              simp only [Algebra.TensorProduct.tmul_mul_tmul, Matrix.one_mul, Matrix.mul_one]
              rw [Matrix.single_mul_single_of_ne _ _ _ _ hjp.symm, TensorProduct.tmul_zero]
            · simp
      _ = ∑ k : Fin N, ∑ p : Fin N, ∑ i : Fin N,
            (Matrix.single p k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single i p (1 : ℂ)) ⊗ₜ[ℂ]
              Matrix.single k i (1 : ℂ) := Finset.sum_comm
      _ = ∑ p : Fin N, ∑ i : Fin N, ∑ k : Fin N,
            (Matrix.single p k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single i p (1 : ℂ)) ⊗ₜ[ℂ]
              Matrix.single k i (1 : ℂ) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm)
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (Matrix.single i k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ)) ⊗ₜ[ℂ]
              Matrix.single k j (1 : ℂ) := rfl
  · rw [h1312]
    calc
      tripleLeg23 (permTensor N) * tripleLeg13 (permTensor N)
          = ∑ i : Fin N, ∑ j : Fin N, ∑ p : Fin N,
              (Matrix.single p i (1 : ℂ) ⊗ₜ[ℂ] Matrix.single i j (1 : ℂ)) ⊗ₜ[ℂ]
                Matrix.single j p (1 : ℂ) := by
            rw [h23, h13, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single i]
            · simp [Algebra.TensorProduct.tmul_mul_tmul]
            · intro k _ hki
              simp only [Algebra.TensorProduct.tmul_mul_tmul, Matrix.one_mul, Matrix.mul_one]
              rw [Matrix.single_mul_single_of_ne _ _ _ _ hki.symm, TensorProduct.tmul_zero]
            · simp
      _ = ∑ i : Fin N, ∑ p : Fin N, ∑ j : Fin N,
            (Matrix.single p i (1 : ℂ) ⊗ₜ[ℂ] Matrix.single i j (1 : ℂ)) ⊗ₜ[ℂ]
              Matrix.single j p (1 : ℂ) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm

/-- Classical Yang–Baxter equation (CYBE) for `rationalRMatrix` in
$(M_N(\mathbb{C}) \otimes M_N(\mathbb{C})) \otimes M_N(\mathbb{C})$ at distinct spectral parameters
$z_1, z_2, z_3 \in \mathbb{C}$:
$$[r_{12}(z_1 - z_2), r_{13}(z_1 - z_3)] + [r_{12}(z_1 - z_2), r_{23}(z_2 - z_3)] +
[r_{13}(z_1 - z_3), r_{23}(z_2 - z_3)] = 0.$$ -/
theorem rationalRMatrix_cybe (N : ℕ) {z₁ z₂ z₃ : ℂ} (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃)
    (h₂₃ : z₂ ≠ z₃) :
    (tripleLeg12 (rationalRMatrix N (z₁ - z₂)) * tripleLeg13 (rationalRMatrix N (z₁ - z₃)) -
      tripleLeg13 (rationalRMatrix N (z₁ - z₃)) * tripleLeg12 (rationalRMatrix N (z₁ - z₂))) +
    (tripleLeg12 (rationalRMatrix N (z₁ - z₂)) * tripleLeg23 (rationalRMatrix N (z₂ - z₃)) -
      tripleLeg23 (rationalRMatrix N (z₂ - z₃)) * tripleLeg12 (rationalRMatrix N (z₁ - z₂))) +
    (tripleLeg13 (rationalRMatrix N (z₁ - z₃)) * tripleLeg23 (rationalRMatrix N (z₂ - z₃)) -
      tripleLeg23 (rationalRMatrix N (z₂ - z₃)) * tripleLeg13 (rationalRMatrix N (z₁ - z₃))) =
      0 := by
  obtain ⟨hc2312, hc1323, hc2313, hc1223⟩ := triple_perm_cycle_eq N
  have hscalar :
      ((z₁ - z₂)⁻¹ * (z₁ - z₃)⁻¹) - ((z₁ - z₂)⁻¹ * (z₂ - z₃)⁻¹) +
        ((z₁ - z₃)⁻¹ * (z₂ - z₃)⁻¹) = 0 := by
    have d12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h₁₂
    have d13 : z₁ - z₃ ≠ 0 := sub_ne_zero.mpr h₁₃
    have d23 : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h₂₃
    field_simp
    ring
  set A := tripleLeg12 (permTensor N) * tripleLeg13 (permTensor N) -
    tripleLeg13 (permTensor N) * tripleLeg12 (permTensor N)
  set B := tripleLeg12 (permTensor N) * tripleLeg23 (permTensor N) -
    tripleLeg23 (permTensor N) * tripleLeg12 (permTensor N)
  set C := tripleLeg13 (permTensor N) * tripleLeg23 (permTensor N) -
    tripleLeg23 (permTensor N) * tripleLeg13 (permTensor N)
  have hBA : B = -A := by
    dsimp [A, B]
    rw [hc1223, hc2312]
    abel
  have hCA : C = A := by
    dsimp [A, C]
    rw [hc1323, hc2313]
  have hAB :
      (tripleLeg12 (rationalRMatrix N (z₁ - z₂)) * tripleLeg13 (rationalRMatrix N (z₁ - z₃)) -
        tripleLeg13 (rationalRMatrix N (z₁ - z₃)) * tripleLeg12 (rationalRMatrix N (z₁ - z₂))) =
        ((z₁ - z₂)⁻¹ * (z₁ - z₃)⁻¹) • A := by
    simp only [rationalRMatrix_def, tripleLeg12_neg, tripleLeg12_smul, map_neg, map_smul,
      neg_mul, mul_neg, neg_sub_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    dsimp [A]
    module
  have hAC :
      (tripleLeg12 (rationalRMatrix N (z₁ - z₂)) * tripleLeg23 (rationalRMatrix N (z₂ - z₃)) -
        tripleLeg23 (rationalRMatrix N (z₂ - z₃)) * tripleLeg12 (rationalRMatrix N (z₁ - z₂))) =
        ((z₁ - z₂)⁻¹ * (z₂ - z₃)⁻¹) • B := by
    simp only [rationalRMatrix_def, tripleLeg12_neg, tripleLeg12_smul, map_neg, map_smul,
      neg_mul, mul_neg, neg_sub_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    dsimp [B]
    module
  have hBC :
      (tripleLeg13 (rationalRMatrix N (z₁ - z₃)) * tripleLeg23 (rationalRMatrix N (z₂ - z₃)) -
        tripleLeg23 (rationalRMatrix N (z₂ - z₃)) * tripleLeg13 (rationalRMatrix N (z₁ - z₃))) =
        ((z₁ - z₃)⁻¹ * (z₂ - z₃)⁻¹) • C := by
    simp only [rationalRMatrix_def, map_neg, map_smul, neg_mul, mul_neg, neg_sub_neg,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    dsimp [C]
    module
  rw [hAB, hAC, hBC, hBA, hCA]
  calc
    ((z₁ - z₂)⁻¹ * (z₁ - z₃)⁻¹) • A + ((z₁ - z₂)⁻¹ * (z₂ - z₃)⁻¹) • (-A) +
        ((z₁ - z₃)⁻¹ * (z₂ - z₃)⁻¹) • A
        = ((z₁ - z₂)⁻¹ * (z₁ - z₃)⁻¹ - (z₁ - z₂)⁻¹ * (z₂ - z₃)⁻¹ +
            (z₁ - z₃)⁻¹ * (z₂ - z₃)⁻¹) • A := by module
    _ = 0 := by rw [hscalar, zero_smul]

/-- Concrete $GL_2(\mathbb{C})$ orbit witness showing that the unnegated `+P_{12}/(z - w)` sign does
not satisfy the spectral $r$-matrix bracket identity with `laxXi`. -/
theorem exists_unnegatedRMatrix_sign_discrepancy :
    ∃ (a : Fin 1 → ℂ) (U₀_orb : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (φ : Fin 1 → Matrix.GeneralLinearGroup (Fin 2) ℂ) (z w : ℂ),
      z ≠ w ∧ (∀ m : Fin 1, z ≠ a m) ∧ (∀ m : Fin 1, w ≠ a m) ∧
      let U := dressedU U₀_orb φ
      (∑ m : Fin 1, ((z - a m) * (w - a m))⁻¹ •
          (matLeg1 (U m) * permTensor 2 - permTensor 2 * matLeg1 (U m))) ≠ 0 ∧
      (∑ m : Fin 1, ((z - a m) * (w - a m))⁻¹ •
          (matLeg1 (U m) * permTensor 2 - permTensor 2 * matLeg1 (U m))) =
        -(unnegatedRMatrix 2 (z - w) *
            (matLeg1 (laxXi 0 a U z) + matLeg2 (laxXi 0 a U w)) -
          (matLeg1 (laxXi 0 a U z) + matLeg2 (laxXi 0 a U w)) *
            unnegatedRMatrix 2 (z - w)) := by
  refine ⟨![0], ![Matrix.single 0 0 1], ![1], 2, 3, by norm_num,
    fun m ↦ by fin_cases m; norm_num, fun m ↦ by fin_cases m; norm_num, ?_⟩
  have hid :
      (∑ m : Fin 1, (((2 : ℂ) - (![0] : Fin 1 → ℂ) m) * ((3 : ℂ) - ![0] m))⁻¹ •
          (matLeg1 (dressedU ![Matrix.single 0 0 1] ![1] m) * permTensor 2 -
            permTensor 2 * matLeg1 (dressedU ![Matrix.single 0 0 1] ![1] m))) =
        rationalRMatrix 2 (2 - 3) *
            (matLeg1 (laxXi 0 ![0] (dressedU ![Matrix.single 0 0 1] ![1]) 2) +
              matLeg2 (laxXi 0 ![0] (dressedU ![Matrix.single 0 0 1] ![1]) 3)) -
          (matLeg1 (laxXi 0 ![0] (dressedU ![Matrix.single 0 0 1] ![1]) 2) +
              matLeg2 (laxXi 0 ![0] (dressedU ![Matrix.single 0 0 1] ![1]) 3)) *
            rationalRMatrix 2 (2 - 3) :=
    laxXi_rMatrix_bracket ![0] (dressedU ![Matrix.single 0 0 1] ![1])
      (by norm_num) (fun m ↦ by fin_cases m; norm_num) (fun m ↦ by fin_cases m; norm_num)
  have hne :
      (∑ m : Fin 1, (((2 : ℂ) - (![0] : Fin 1 → ℂ) m) * ((3 : ℂ) - ![0] m))⁻¹ •
          (matLeg1 (dressedU ![Matrix.single 0 0 1] ![1] m) * permTensor 2 -
            permTensor 2 * matLeg1 (dressedU ![Matrix.single 0 0 1] ![1] m))) ≠ 0 := by
    have hcoeff :
        (∑ m : Fin 1, (((2 : ℂ) - (![0] : Fin 1 → ℂ) m) * ((3 : ℂ) - ![0] m))⁻¹ •
            (matLeg1 (dressedU ![Matrix.single 0 0 1] ![1] m) * permTensor 2 -
              permTensor 2 * matLeg1 (dressedU ![Matrix.single 0 0 1] ![1] m))) =
          (6 : ℂ)⁻¹ • (matLeg1 (Matrix.single 0 0 (1 : ℂ)) * permTensor 2 -
            permTensor 2 * matLeg1 (Matrix.single 0 0 (1 : ℂ))) := by
      simp [dressedU_apply]
      norm_num
    rw [hcoeff]
    intro hzero
    have hcomm :
        matLeg1 (Matrix.single 0 0 (1 : ℂ)) * permTensor 2 -
          permTensor 2 * matLeg1 (Matrix.single 0 0 (1 : ℂ)) = 0 := by
      have := congrArg ((6 : ℂ) • ·) hzero
      simpa [smul_smul, show (6 : ℂ) * (6 : ℂ)⁻¹ = 1 by norm_num] using this
    let φ : Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
      TensorProduct.lift
        { toFun := fun A ↦
            { toFun := fun B ↦ A 0 1 * B 1 0
              map_add' := fun B₁ B₂ ↦ by simp [mul_add]
              map_smul' := fun c B ↦ by simp; ring }
          map_add' := fun A₁ A₂ ↦ by ext B; simp [add_mul]
          map_smul' := fun c A ↦ by ext B; simp; ring }
    have hEval : φ (matLeg1 (Matrix.single 0 0 (1 : ℂ)) * permTensor 2 -
        permTensor 2 * matLeg1 (Matrix.single 0 0 (1 : ℂ))) = 1 := by
      simp only [φ, permTensor_def, matLeg1_def, Finset.mul_sum, Finset.sum_mul, map_sub,
        map_sum, Algebra.TensorProduct.tmul_mul_tmul, Matrix.one_mul, Matrix.mul_one,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      simp [Fin.sum_univ_two, Matrix.single_apply, Matrix.mul_apply]
    rw [hcomm, map_zero] at hEval
    exact one_ne_zero hEval.symm
  refine ⟨hne, ?_⟩
  rw [hid]
  simp only [rationalRMatrix_eq_neg_unnegatedRMatrix, neg_mul, mul_neg]
  abel

end TensorRMatrix

end Papers.arxiv_2012_04431

end
