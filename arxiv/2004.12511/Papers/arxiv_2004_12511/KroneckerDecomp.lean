module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, "Hierarchical Low-Rank
   Approximation of Regularized Wasserstein Distance", arXiv:2004.12511 (v1),
   https://arxiv.org/abs/2004.12511. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2004_12511.Basic

/-!
# Kronecker Decomposition and 1D Reduction for Separable Cost Matrices

This module formalizes the all-ones Kronecker sum, the $d$-dimensional Kronecker decomposition
of Gibbs and cost-weighted Gibbs kernels under Assumption A1, the $L^p$ regular-grid realization
of Assumption A1, and the recursive matrix-vector multiplication algorithm with its exact
one-dimensional operation counts and Step 1 complexity bounds from Mohammad Motamed,
*Hierarchical Low-Rank Approximation of Regularized Wasserstein Distance* (`arXiv:2004.12511v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2004_12511.allOnesMatrix` and
  `Papers.arxiv_2004_12511.allOnesKroneckerSum`: the all-ones matrix $J_p$ and the all-ones
  Kronecker sum $A \oplus B := A \otimes J_q + J_p \otimes B$ (Definition 1).
* `Papers.arxiv_2004_12511.KronIdx`, `Papers.arxiv_2004_12511.kronIdxEquivPi`,
  `Papers.arxiv_2004_12511.kronProd`, and `Papers.arxiv_2004_12511.kronSumOnes`:
  recursive $d$-fold Kronecker index types, products $A^{(d)} \otimes \dots \otimes A^{(1)}$,
  and all-ones Kronecker sums $C^{(d)} \oplus \dots \oplus C^{(1)}$.
* `Papers.arxiv_2004_12511.entryExp_kronSumOnes` (Appendix Lemma 1) and
  `Papers.arxiv_2004_12511.kronSumOnes_hadamard_kronProd` (Appendix Lemma 2).
* `Papers.arxiv_2004_12511.gibbsKernel_kronSumOnes`,
  `Papers.arxiv_2004_12511.weightedGibbsKernel_kronSumOnes` (Section 3.2.1 Proposition 2),
  and `Papers.arxiv_2004_12511.lpGridCost_eq_kronSumOnes` (Section 3.1 Assumption A1 for $L^p$).
* `Papers.arxiv_2004_12511.kronMulVec`, `Papers.arxiv_2004_12511.kronMulVec_eq_mulVec`,
  `Papers.arxiv_2004_12511.kronMulVecCount`,
  `Papers.arxiv_2004_12511.kronMulVecCount_eq_prod_erase` (Section 3.2.1 Proposition 3),
  and Step 1 cost theorems `kronMulVecCost_quadratic`, `kronMulVecCost_quadratic_uniform`,
  `weightedKronMulVecCost`, and `weightedKronMulVecCost_eq_mul`.

## Source correspondence

* Section 3.1 Definition 1, Assumption A1 (Eq. (16)), and $L^p$ cost functions (Eq. (17),
  `Fast_Sink.tex`): `allOnesMatrix`, `allOnesKroneckerSum`, `reindex_allOnesKroneckerSum_assoc`,
  `allOnesKroneckerSum_mem_metricMatrixCone`, `kronSumOnes`, `kronSumOnes_mem_metricMatrixCone`,
  `lpGridCost_eq_kronSumOnes`.
* Appendix Lemma 1 and Lemma 2 (`Fast_Sink.tex`): `entryExp_allOnesKroneckerSum`,
  `entryExp_kronSumOnes`, `allOnesKroneckerSum_hadamard_kronecker`,
  `kronSumOnes_hadamard_kronProd`.
* Section 3.2.1 Proposition 2 (Eqs. (18)–(19)):
  `gibbsKernel_kronSumOnes`, `weightedGibbsKernel_kronSumOnes`.
* Section 3.2.1 Proposition 3 (Eq. (20)) and Step 1 complexity (Eq. (21)):
  `kronMulVec`, `kronMulVec_eq_mulVec`, `gibbsKernel_kronSumOnes_mulVec`,
  `transpose_gibbsKernel_kronSumOnes_mulVec`, `weightedGibbsKernel_kronSumOnes_mulVec`,
  `kronMulVecCount`, `kronMulVecCount_eq_prod_erase`, `kronMulVecCost`,
  `kronMulVecCost_eq_sum_prod_erase`, `kronMulVecCost_quadratic`,
  `kronMulVecCost_quadratic_uniform`, `kronMulVecCost_quadratic_uniform_rpow`,
  `weightedKronMulVecCost`, `weightedKronMulVecCost_eq`, `weightedKronMulVecCost_eq_mul`.

## Formalization notes

None specific to this module; see `README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2004_12511

section AllOnesKroneckerSum

/-- The all-ones real matrix $J$ of size $m \times n$ whose entries are all equal to $1$. -/
def allOnesMatrix (m n : Type*) : Matrix m n ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (m n : Type*) :
    allOnesMatrix m n = Matrix.of fun _ _ ↦ (1 : ℝ) := by
  rfl

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp]
theorem allOnesMatrix_apply {m n : Type*} (i : m) (j : n) :
    allOnesMatrix m n i j = 1 := by
  rfl

/-- Transpose of `allOnesMatrix`. -/
@[simp]
theorem transpose_allOnesMatrix (m n : Type*) :
    (allOnesMatrix m n)ᵀ = allOnesMatrix n m := by
  ext i j
  rfl

/-- Hadamard product with `allOnesMatrix` on the right is the identity. -/
@[simp]
theorem hadamard_allOnesMatrix {m n : Type*} (A : Matrix m n ℝ) :
    A ⊙ allOnesMatrix m n = A := by
  ext i j
  simp [allOnesMatrix_apply]

/-- Hadamard product with `allOnesMatrix` on the left is the identity. -/
@[simp]
theorem allOnesMatrix_hadamard {m n : Type*} (A : Matrix m n ℝ) :
    allOnesMatrix m n ⊙ A = A := by
  ext i j
  simp [allOnesMatrix_apply]

/-- The all-ones Kronecker sum $A \oplus B := A \otimes J_q + J_p \otimes B$ of two square real
matrices $A \in \mathbb{R}^{p \times p}$ and $B \in \mathbb{R}^{q \times q}$. -/
def allOnesKroneckerSum {p q : Type*} (A : Matrix p p ℝ) (B : Matrix q q ℝ) :
    Matrix (p × q) (p × q) ℝ :=
  A ⊗ₖ allOnesMatrix q q + allOnesMatrix p p ⊗ₖ B

/-- Definitional unfolding of `allOnesKroneckerSum`. -/
theorem allOnesKroneckerSum_def {p q : Type*} (A : Matrix p p ℝ) (B : Matrix q q ℝ) :
    allOnesKroneckerSum A B = A ⊗ₖ allOnesMatrix q q + allOnesMatrix p p ⊗ₖ B := by
  rfl

/-- Entrywise evaluation of the all-ones Kronecker sum. -/
@[simp]
theorem allOnesKroneckerSum_apply {p q : Type*} (A : Matrix p p ℝ) (B : Matrix q q ℝ)
    (i₁ j₁ : p) (i₂ j₂ : q) :
    allOnesKroneckerSum A B (i₁, i₂) (j₁, j₂) = A i₁ j₁ + B i₂ j₂ := by
  simp [allOnesKroneckerSum_def, allOnesMatrix_apply]

/-- The all-ones Kronecker sum equals `Matrix.kroneckerMap (· + ·)`. -/
theorem allOnesKroneckerSum_eq_kroneckerMap {p q : Type*} (A : Matrix p p ℝ) (B : Matrix q q ℝ) :
    allOnesKroneckerSum A B = Matrix.kroneckerMap (· + ·) A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [allOnesKroneckerSum_apply]

/-- Scalar multiplication distributes over the all-ones Kronecker sum. -/
theorem smul_allOnesKroneckerSum {p q : Type*} (c : ℝ) (A : Matrix p p ℝ) (B : Matrix q q ℝ) :
    c • allOnesKroneckerSum A B = allOnesKroneckerSum (c • A) (c • B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [allOnesKroneckerSum_apply, mul_add]

/-- Associativity of the all-ones Kronecker sum up to the canonical index reindexing
$(p \times q) \times r \simeq p \times (q \times r)$. -/
theorem reindex_allOnesKroneckerSum_assoc {p q r : Type*}
    (A : Matrix p p ℝ) (B : Matrix q q ℝ) (C : Matrix r r ℝ) :
    Matrix.reindex (Equiv.prodAssoc p q r) (Equiv.prodAssoc p q r)
      (allOnesKroneckerSum (allOnesKroneckerSum A B) C) =
      allOnesKroneckerSum A (allOnesKroneckerSum B C) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  simp [allOnesKroneckerSum_apply, add_assoc]

/-- Two-factor entrywise exponential identity:
$\exp[A \oplus B] = \exp[A] \otimes \exp[B]$. -/
theorem entryExp_allOnesKroneckerSum {p q : Type*} (A : Matrix p p ℝ) (B : Matrix q q ℝ) :
    entryExp (allOnesKroneckerSum A B) = entryExp A ⊗ₖ entryExp B := by
  calc
    entryExp (allOnesKroneckerSum A B)
        = entryExp (A ⊗ₖ allOnesMatrix q q + allOnesMatrix p p ⊗ₖ B) := by
            rw [allOnesKroneckerSum_def]
    _ = entryExp (A ⊗ₖ allOnesMatrix q q) ⊙ entryExp (allOnesMatrix p p ⊗ₖ B) := by
            rw [entryExp_add]
    _ = (entryExp A ⊗ₖ allOnesMatrix q q) ⊙ (allOnesMatrix p p ⊗ₖ entryExp B) := by
            congr 1
            · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
              simp [entryExp_apply, allOnesMatrix_apply]
            · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
              simp [entryExp_apply, allOnesMatrix_apply]
    _ = (entryExp A ⊙ allOnesMatrix p p) ⊗ₖ (allOnesMatrix q q ⊙ entryExp B) := by
            rw [Matrix.kronecker_hadamard_kronecker]
    _ = entryExp A ⊗ₖ entryExp B := by
            rw [hadamard_allOnesMatrix, allOnesMatrix_hadamard]

/-- Two-factor Hadamard-Kronecker identity:
$(C_2 \oplus C_1) \odot (Q_2 \otimes Q_1) = (C_2 \odot Q_2) \otimes Q_1
+ Q_2 \otimes (C_1 \odot Q_1)$. -/
theorem allOnesKroneckerSum_hadamard_kronecker {p q : Type*}
    (C₂ Q₂ : Matrix p p ℝ) (C₁ Q₁ : Matrix q q ℝ) :
    allOnesKroneckerSum C₂ C₁ ⊙ (Q₂ ⊗ₖ Q₁) =
      (C₂ ⊙ Q₂) ⊗ₖ Q₁ + Q₂ ⊗ₖ (C₁ ⊙ Q₁) := by
  calc
    allOnesKroneckerSum C₂ C₁ ⊙ (Q₂ ⊗ₖ Q₁)
        = (C₂ ⊗ₖ allOnesMatrix q q + allOnesMatrix p p ⊗ₖ C₁) ⊙ (Q₂ ⊗ₖ Q₁) := by
            rw [allOnesKroneckerSum_def]
    _ = (C₂ ⊗ₖ allOnesMatrix q q) ⊙ (Q₂ ⊗ₖ Q₁) +
          (allOnesMatrix p p ⊗ₖ C₁) ⊙ (Q₂ ⊗ₖ Q₁) := by
            rw [Matrix.add_hadamard]
    _ = (C₂ ⊙ Q₂) ⊗ₖ (allOnesMatrix q q ⊙ Q₁) +
          (allOnesMatrix p p ⊙ Q₂) ⊗ₖ (C₁ ⊙ Q₁) := by
            rw [Matrix.kronecker_hadamard_kronecker, Matrix.kronecker_hadamard_kronecker]
    _ = (C₂ ⊙ Q₂) ⊗ₖ Q₁ + Q₂ ⊗ₖ (C₁ ⊙ Q₁) := by
            rw [allOnesMatrix_hadamard, allOnesMatrix_hadamard]

/-- The all-ones Kronecker sum preserves membership in the metric matrix cone
$\mathcal{M}^{p \times p} \times \mathcal{M}^{q \times q} \to \mathcal{M}^{(p \times q) \times
(p \times q)}$. -/
theorem allOnesKroneckerSum_mem_metricMatrixCone {p q : Type*}
    {A : Matrix p p ℝ} {B : Matrix q q ℝ}
    (hA : A ∈ metricMatrixCone p) (hB : B ∈ metricMatrixCone q) :
    allOnesKroneckerSum A B ∈ metricMatrixCone (p × q) := by
  rw [mem_metricMatrixCone] at hA hB ⊢
  refine ⟨fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_, fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_,
    fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ ↦ ?_⟩
  · rw [allOnesKroneckerSum_apply]
    exact add_nonneg (hA.1 i₁ j₁) (hB.1 i₂ j₂)
  · rw [allOnesKroneckerSum_apply, add_eq_zero_iff_of_nonneg (hA.1 i₁ j₁) (hB.1 i₂ j₂),
      hA.2.1 i₁ j₁, hB.2.1 i₂ j₂, Prod.mk.injEq]
  · simp only [allOnesKroneckerSum_apply]
    linarith [hA.2.2 i₁ j₁ k₁, hB.2.2 i₂ j₂ k₂]

end AllOnesKroneckerSum

section RecursiveKronecker

universe u

/-- Recursive index type matching the $d$-fold Kronecker ordering
$A^{(d)} \otimes A^{(d-1)} \otimes \dots \otimes A^{(1)}$:
for $d = 0$ it is `PUnit`, for $d = 1$ it is $\iota(0)$, and for $d + 2$ it is
$\iota(\mathrm{last}) \times \mathrm{KronIdx}(d + 1, \iota \circ \mathrm{castSucc})$. -/
@[expose]
def KronIdx : (d : ℕ) → (Fin d → Type u) → Type u
  | 0, _ => PUnit
  | 1, ι => ι 0
  | d + 2, ι => ι (Fin.last (d + 1)) × KronIdx (d + 1) (fun k ↦ ι k.castSucc)

/-- Finite-type instance on `KronIdx d ι` induced by finite factor index types. -/
instance instFintypeKronIdx : {d : ℕ} → {ι : Fin d → Type u} →
    [∀ k : Fin d, Fintype (ι k)] → Fintype (KronIdx d ι)
  | 0, _, _ => inferInstanceAs (Fintype PUnit)
  | 1, _, h => h 0
  | d + 2, ι, h =>
      let _ : Fintype (ι (Fin.last (d + 1))) := h (Fin.last (d + 1))
      let _ : Fintype (KronIdx (d + 1) (fun k ↦ ι k.castSucc)) :=
        @instFintypeKronIdx (d + 1) (fun k ↦ ι k.castSucc) (fun k ↦ h k.castSucc)
      inferInstanceAs
        (Fintype (ι (Fin.last (d + 1)) × KronIdx (d + 1) (fun k ↦ ι k.castSucc)))

/-- Nonemptiness instance on `KronIdx d ι` induced by nonempty factor index types. -/
instance instNonemptyKronIdx : {d : ℕ} → {ι : Fin d → Type u} →
    [∀ k : Fin d, Nonempty (ι k)] → Nonempty (KronIdx d ι)
  | 0, _, _ => ⟨PUnit.unit⟩
  | 1, _, h => h 0
  | d + 2, ι, h =>
      let _ : Nonempty (ι (Fin.last (d + 1))) := h (Fin.last (d + 1))
      let _ : Nonempty (KronIdx (d + 1) (fun k ↦ ι k.castSucc)) :=
        @instNonemptyKronIdx (d + 1) (fun k ↦ ι k.castSucc) (fun k ↦ h k.castSucc)
      inferInstanceAs
        (Nonempty (ι (Fin.last (d + 1)) × KronIdx (d + 1) (fun k ↦ ι k.castSucc)))

/-- Decidable equality instance on `KronIdx d ι` induced by factor decidable equality. -/
instance instDecidableEqKronIdx : {d : ℕ} → {ι : Fin d → Type u} →
    [∀ k : Fin d, DecidableEq (ι k)] → DecidableEq (KronIdx d ι)
  | 0, _, _ => inferInstanceAs (DecidableEq PUnit)
  | 1, _, h => h 0
  | d + 2, ι, h =>
      let _ : DecidableEq (ι (Fin.last (d + 1))) := h (Fin.last (d + 1))
      let _ : DecidableEq (KronIdx (d + 1) (fun k ↦ ι k.castSucc)) :=
        @instDecidableEqKronIdx (d + 1) (fun k ↦ ι k.castSucc) (fun k ↦ h k.castSucc)
      inferInstanceAs
        (DecidableEq (ι (Fin.last (d + 1)) × KronIdx (d + 1) (fun k ↦ ι k.castSucc)))

/-- Canonical equivalence between the recursive Kronecker index type `KronIdx d ι` and the
dependent product `∀ k : Fin d, ι k`. -/
def kronIdxEquivPi : {d : ℕ} → {ι : Fin d → Type u} → KronIdx d ι ≃ (∀ k : Fin d, ι k)
  | 0, _ =>
      { toFun := fun _ k ↦ Fin.elim0 k
        invFun := fun _ ↦ PUnit.unit
        left_inv := fun x ↦ by cases x; rfl
        right_inv := fun f ↦ funext fun k ↦ Fin.elim0 k }
  | 1, _ =>
      { toFun := fun x k ↦ (Fin.eq_zero k).symm ▸ x
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun k ↦ by
          have hk : k = 0 := Fin.eq_zero k
          subst hk
          rfl }
  | d + 2, ι =>
      { toFun := fun p ↦
          Fin.snoc (kronIdxEquivPi (d := d + 1) (ι := fun k ↦ ι k.castSucc) p.2) p.1
        invFun := fun f ↦
          (f (Fin.last (d + 1)),
            (kronIdxEquivPi (d := d + 1) (ι := fun k ↦ ι k.castSucc)).symm
              (fun k ↦ f k.castSucc))
        left_inv := fun p ↦ by
          rcases p with ⟨x, xs⟩
          change (Fin.snoc (kronIdxEquivPi xs) x (Fin.last (d + 1)),
            kronIdxEquivPi.symm (fun k : Fin (d + 1) ↦ Fin.snoc (kronIdxEquivPi xs) x k.castSucc))
            = (x, xs)
          refine Prod.ext (Fin.snoc_last _ _) ?_
          have hcast :
              (fun k : Fin (d + 1) ↦ Fin.snoc (kronIdxEquivPi xs) x k.castSucc) =
                kronIdxEquivPi xs := by
            funext k
            exact Fin.snoc_castSucc _ _ _
          rw [hcast, Equiv.symm_apply_apply]
        right_inv := fun f ↦ by
          funext k
          change Fin.snoc
            (kronIdxEquivPi (kronIdxEquivPi.symm (fun j : Fin (d + 1) ↦ f j.castSucc)))
            (f (Fin.last (d + 1))) k = f k
          refine Fin.lastCases ?_ ?_ k
          · exact Fin.snoc_last _ _
          · intro j
            rw [Fin.snoc_castSucc, Equiv.apply_symm_apply] }

/-- Evaluation of `kronIdxEquivPi` at dimension $d = 1$. -/
@[simp]
theorem kronIdxEquivPi_one {ι : Fin 1 → Type u} (x : ι 0) :
    kronIdxEquivPi (d := 1) (ι := ι) x 0 = x := by
  rfl

/-- Evaluation of `kronIdxEquivPi.symm` at dimension $d = 1$. -/
@[simp]
theorem kronIdxEquivPi_symm_one {ι : Fin 1 → Type u} (f : ∀ k : Fin 1, ι k) :
    (kronIdxEquivPi (d := 1) (ι := ι)).symm f = f 0 := by
  rfl

/-- Evaluation of `kronIdxEquivPi` at `Fin.last (d + 1)` in dimension $d + 2$. -/
@[simp]
theorem kronIdxEquivPi_succ_succ_last {d : ℕ} {ι : Fin (d + 2) → Type u}
    (x : ι (Fin.last (d + 1))) (xs : KronIdx (d + 1) (fun k ↦ ι k.castSucc)) :
    kronIdxEquivPi (d := d + 2) (ι := ι) (x, xs) (Fin.last (d + 1)) = x := by
  exact Fin.snoc_last _ _

/-- Evaluation of `kronIdxEquivPi` at `k.castSucc` in dimension $d + 2$. -/
@[simp]
theorem kronIdxEquivPi_succ_succ_castSucc {d : ℕ} {ι : Fin (d + 2) → Type u}
    (x : ι (Fin.last (d + 1))) (xs : KronIdx (d + 1) (fun k ↦ ι k.castSucc)) (k : Fin (d + 1)) :
    kronIdxEquivPi (d := d + 2) (ι := ι) (x, xs) k.castSucc =
      kronIdxEquivPi (d := d + 1) (ι := fun j ↦ ι j.castSucc) xs k := by
  exact Fin.snoc_castSucc _ _ _

/-- Evaluation of `kronIdxEquivPi.symm` in dimension $d + 2$. -/
@[simp]
theorem kronIdxEquivPi_symm_succ_succ {d : ℕ} {ι : Fin (d + 2) → Type u}
    (f : ∀ k : Fin (d + 2), ι k) :
    (kronIdxEquivPi (d := d + 2) (ι := ι)).symm f =
      (f (Fin.last (d + 1)),
        (kronIdxEquivPi (d := d + 1) (ι := fun k ↦ ι k.castSucc)).symm
          (fun k ↦ f k.castSucc)) := by
  rfl

/-- The cardinality of `KronIdx d ι` equals the product of the factor cardinalities
$n = \prod_{k=1}^d n_k$. -/
theorem card_kronIdx {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)] :
    Fintype.card (KronIdx d ι) = ∏ k : Fin d, Fintype.card (ι k) := by
  classical
  rw [Fintype.card_congr (kronIdxEquivPi (d := d) (ι := ι)), Fintype.card_pi]

/-- Recursive $d$-fold Kronecker product
$A^{(d)} \otimes A^{(d-1)} \otimes \dots \otimes A^{(1)}$. -/
def kronProd : {d : ℕ} → {ι : Fin d → Type u} →
    (∀ k : Fin d, Matrix (ι k) (ι k) ℝ) → Matrix (KronIdx d ι) (KronIdx d ι) ℝ
  | 0, _, _ => (1 : Matrix PUnit PUnit ℝ)
  | 1, _, A => A 0
  | d + 2, _, A => A (Fin.last (d + 1)) ⊗ₖ kronProd (d := d + 1) (fun k ↦ A k.castSucc)

/-- Evaluation of `kronProd` at $d = 0$. -/
@[simp]
theorem kronProd_zero {ι : Fin 0 → Type u} (A : ∀ k : Fin 0, Matrix (ι k) (ι k) ℝ) :
    kronProd (d := 0) A = (1 : Matrix PUnit PUnit ℝ) := by
  rfl

/-- Evaluation of `kronProd` at $d = 1$. -/
@[simp]
theorem kronProd_one {ι : Fin 1 → Type u} (A : ∀ k : Fin 1, Matrix (ι k) (ι k) ℝ) :
    kronProd (d := 1) A = A 0 := by
  rfl

/-- Recursive unfolding of `kronProd` at $d + 2$. -/
@[simp]
theorem kronProd_succ_succ {d : ℕ} {ι : Fin (d + 2) → Type u}
    (A : ∀ k : Fin (d + 2), Matrix (ι k) (ι k) ℝ) :
    kronProd (d := d + 2) A =
      A (Fin.last (d + 1)) ⊗ₖ kronProd (d := d + 1) (fun k ↦ A k.castSucc) := by
  rfl

/-- Entrywise formula for the $d$-fold Kronecker product via `kronIdxEquivPi`. -/
theorem kronProd_apply : {d : ℕ} → {ι : Fin d → Type u} →
    (A : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) → (i j : KronIdx d ι) →
    kronProd A i j = ∏ k : Fin d, A k (kronIdxEquivPi i k) (kronIdxEquivPi j k)
  | 0, _, _, i, j => by
      cases i
      cases j
      change (1 : Matrix PUnit PUnit ℝ) PUnit.unit PUnit.unit = _
      simp
  | 1, _, A, i, j => by
      change A 0 i j = _
      simp only [Fin.prod_univ_one]
      rfl
  | d + 2, _, A, (i₁, i₂), (j₁, j₂) => by
      change (A (Fin.last (d + 1)) ⊗ₖ kronProd (d := d + 1) (fun k ↦ A k.castSucc))
        (i₁, i₂) (j₁, j₂) = _
      rw [Matrix.kroneckerMap_apply,
        kronProd_apply (d := d + 1) (fun k ↦ A k.castSucc) i₂ j₂]
      conv_rhs => rw [Fin.prod_univ_castSucc, mul_comm]
      rw [kronIdxEquivPi_succ_succ_last, kronIdxEquivPi_succ_succ_last]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [kronIdxEquivPi_succ_succ_castSucc, kronIdxEquivPi_succ_succ_castSucc]

/-- Transpose of a $d$-fold Kronecker product equals the Kronecker product of transposes. -/
theorem transpose_kronProd : {d : ℕ} → {ι : Fin d → Type u} →
    (A : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) →
    (kronProd A)ᵀ = kronProd (fun k ↦ (A k)ᵀ)
  | 0, _, _ => by
      ext i j
      cases i
      cases j
      rfl
  | 1, _, _ => by
      rfl
  | d + 2, _, A => by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      change (A (Fin.last (d + 1)) ⊗ₖ kronProd (d := d + 1) (fun k ↦ A k.castSucc))
          (j₁, j₂) (i₁, i₂) =
        ((A (Fin.last (d + 1)))ᵀ ⊗ₖ kronProd (d := d + 1) (fun k ↦ (A k.castSucc)ᵀ))
          (i₁, i₂) (j₁, j₂)
      have ih := congrArg (fun M ↦ M i₂ j₂)
        (transpose_kronProd (d := d + 1) (fun k ↦ A k.castSucc))
      simpa [Matrix.transpose_apply, Matrix.kroneckerMap_apply] using
        congrArg (fun x ↦ A (Fin.last (d + 1)) j₁ i₁ * x) ih

/-- Recursive $d$-fold all-ones Kronecker sum
$C^{(d)} \oplus C^{(d-1)} \oplus \dots \oplus C^{(1)}$. -/
def kronSumOnes : {d : ℕ} → {ι : Fin d → Type u} →
    (∀ k : Fin d, Matrix (ι k) (ι k) ℝ) → Matrix (KronIdx d ι) (KronIdx d ι) ℝ
  | 0, _, _ => 0
  | 1, _, C => C 0
  | d + 2, _, C =>
      allOnesKroneckerSum (C (Fin.last (d + 1))) (kronSumOnes (d := d + 1) (fun k ↦ C k.castSucc))

/-- Evaluation of `kronSumOnes` at $d = 0$. -/
@[simp]
theorem kronSumOnes_zero {ι : Fin 0 → Type u} (C : ∀ k : Fin 0, Matrix (ι k) (ι k) ℝ) :
    kronSumOnes (d := 0) C = 0 := by
  rfl

/-- Evaluation of `kronSumOnes` at $d = 1$. -/
@[simp]
theorem kronSumOnes_one {ι : Fin 1 → Type u} (C : ∀ k : Fin 1, Matrix (ι k) (ι k) ℝ) :
    kronSumOnes (d := 1) C = C 0 := by
  rfl

/-- Recursive unfolding of `kronSumOnes` at $d + 2$. -/
@[simp]
theorem kronSumOnes_succ_succ {d : ℕ} {ι : Fin (d + 2) → Type u}
    (C : ∀ k : Fin (d + 2), Matrix (ι k) (ι k) ℝ) :
    kronSumOnes (d := d + 2) C =
      allOnesKroneckerSum (C (Fin.last (d + 1)))
        (kronSumOnes (d := d + 1) (fun k ↦ C k.castSucc)) := by
  rfl

/-- Entrywise formula for the $d$-fold all-ones Kronecker sum via `kronIdxEquivPi`. -/
theorem kronSumOnes_apply : {d : ℕ} → {ι : Fin d → Type u} →
    (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) → (i j : KronIdx d ι) →
    kronSumOnes C i j = ∑ k : Fin d, C k (kronIdxEquivPi i k) (kronIdxEquivPi j k)
  | 0, _, _, _, _ => by
      change (0 : ℝ) = _
      simp
  | 1, _, C, i, j => by
      change C 0 i j = _
      simp only [Fin.sum_univ_one]
      rfl
  | d + 2, _, C, (i₁, i₂), (j₁, j₂) => by
      change allOnesKroneckerSum (C (Fin.last (d + 1)))
        (kronSumOnes (d := d + 1) (fun k ↦ C k.castSucc)) (i₁, i₂) (j₁, j₂) = _
      rw [allOnesKroneckerSum_apply,
        kronSumOnes_apply (d := d + 1) (fun k ↦ C k.castSucc) i₂ j₂]
      conv_rhs => rw [Fin.sum_univ_castSucc, add_comm]
      rw [kronIdxEquivPi_succ_succ_last, kronIdxEquivPi_succ_succ_last]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [kronIdxEquivPi_succ_succ_castSucc, kronIdxEquivPi_succ_succ_castSucc]

/-- Scalar multiplication distributes over the $d$-fold all-ones Kronecker sum. -/
theorem smul_kronSumOnes : {d : ℕ} → {ι : Fin d → Type u} →
    (c : ℝ) → (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) →
    c • kronSumOnes C = kronSumOnes (fun k ↦ c • C k)
  | 0, _, _, _ => by
      ext i j
      simp [kronSumOnes_zero]
  | 1, _, _, _ => by
      rfl
  | d + 2, _, c, C => by
      change c • allOnesKroneckerSum (C (Fin.last (d + 1)))
          (kronSumOnes (d := d + 1) (fun k ↦ C k.castSucc)) =
        allOnesKroneckerSum (c • C (Fin.last (d + 1)))
          (kronSumOnes (d := d + 1) (fun k ↦ c • C k.castSucc))
      rw [smul_allOnesKroneckerSum, smul_kronSumOnes (d := d + 1)]

/-- The $d$-fold all-ones Kronecker sum of metric matrices belongs to `metricMatrixCone`. -/
theorem kronSumOnes_mem_metricMatrixCone : {d : ℕ} → {ι : Fin d → Type u} →
    {C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ} →
    (∀ k : Fin d, C k ∈ metricMatrixCone (ι k)) →
    kronSumOnes C ∈ metricMatrixCone (KronIdx d ι)
  | 0, _, _, _ => by
      rw [mem_metricMatrixCone]
      refine ⟨fun _ _ ↦ le_rfl,
        fun i j ↦ by cases i; cases j; change (0 : ℝ) = 0 ↔ PUnit.unit = PUnit.unit; simp,
        fun _ _ _ ↦ by change (0 : ℝ) ≤ (0 : ℝ) + (0 : ℝ); simp⟩
  | 1, _, _, hC => hC 0
  | d + 2, _, _, hC =>
      allOnesKroneckerSum_mem_metricMatrixCone (hC (Fin.last (d + 1)))
        (kronSumOnes_mem_metricMatrixCone (d := d + 1) (fun k ↦ hC k.castSucc))

end RecursiveKronecker

section AppendixLemmas

universe u

/-- Entrywise exponential converts a $d$-fold all-ones Kronecker sum into the $d$-fold Kronecker
product of entrywise exponentials:
$\exp[C^{(d)} \oplus \dots \oplus C^{(1)}] = \exp[C^{(d)}] \otimes \dots \otimes \exp[C^{(1)}]$. -/
theorem entryExp_kronSumOnes : {d : ℕ} → {ι : Fin d → Type u} →
    (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) →
    entryExp (kronSumOnes C) = kronProd (fun k ↦ entryExp (C k))
  | 0, _, _ => by
      ext i j
      cases i; cases j
      change entryExp (0 : Matrix PUnit PUnit ℝ) PUnit.unit PUnit.unit =
        (1 : Matrix PUnit PUnit ℝ) PUnit.unit PUnit.unit
      simp [entryExp_apply]
  | 1, _, _ => by rfl
  | d + 2, _, C => by
      change entryExp (allOnesKroneckerSum (C (Fin.last (d + 1)))
          (kronSumOnes (d := d + 1) (fun k ↦ C k.castSucc))) =
        entryExp (C (Fin.last (d + 1))) ⊗ₖ
          kronProd (d := d + 1) (fun k ↦ entryExp (C k.castSucc))
      rw [entryExp_allOnesKroneckerSum, entryExp_kronSumOnes (d := d + 1) (fun k ↦ C k.castSucc)]

/-- Hadamard product of a $d$-fold all-ones Kronecker sum with a $d$-fold Kronecker product
decomposes as a sum of $d$ Kronecker products, each applying Hadamard multiplication in a single
coordinate:
$$(C^{(d)} \oplus \dots \oplus C^{(1)}) \odot (Q^{(d)} \otimes \dots \otimes Q^{(1)})
  = \sum_{k=1}^d A_k^{(d)} \otimes \dots \otimes A_k^{(1)}.$$ -/
theorem kronSumOnes_hadamard_kronProd : {d : ℕ} → {ι : Fin d → Type u} →
    (C Q : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) →
    kronSumOnes C ⊙ kronProd Q =
      ∑ k : Fin d, kronProd (fun m ↦ if k = m then C m ⊙ Q m else Q m)
  | 0, _, _, _ => by
      ext i j
      cases i; cases j
      change (0 : Matrix PUnit PUnit ℝ) PUnit.unit PUnit.unit *
        (1 : Matrix PUnit PUnit ℝ) PUnit.unit PUnit.unit = 0
      simp
  | 1, _, C, Q => by
      rw [Fin.sum_univ_one]
      change C 0 ⊙ Q 0 = if (0 : Fin 1) = 0 then C 0 ⊙ Q 0 else Q 0
      simp
  | d + 2, ι, C, Q => by
      classical
      conv_rhs => rw [Fin.sum_univ_castSucc, add_comm]
      have hlhs :
          kronSumOnes (d := d + 2) C ⊙ kronProd (d := d + 2) Q =
            (C (Fin.last (d + 1)) ⊙ Q (Fin.last (d + 1))) ⊗ₖ
              kronProd (d := d + 1) (fun k ↦ Q k.castSucc) +
            Q (Fin.last (d + 1)) ⊗ₖ
              ∑ k : Fin (d + 1), kronProd (d := d + 1) (fun m ↦
                if k = m then C m.castSucc ⊙ Q m.castSucc else Q m.castSucc) := by
        change allOnesKroneckerSum (C (Fin.last (d + 1)))
            (kronSumOnes (d := d + 1) (fun k ↦ C k.castSucc)) ⊙
          (Q (Fin.last (d + 1)) ⊗ₖ kronProd (d := d + 1) (fun k ↦ Q k.castSucc)) = _
        rw [allOnesKroneckerSum_hadamard_kronecker,
          kronSumOnes_hadamard_kronProd (d := d + 1) (fun k ↦ C k.castSucc) (fun k ↦ Q k.castSucc)]
      rw [hlhs]
      congr 1
      · change (C (Fin.last (d + 1)) ⊙ Q (Fin.last (d + 1))) ⊗ₖ
            kronProd (d := d + 1) (fun k ↦ Q k.castSucc) =
          (if Fin.last (d + 1) = Fin.last (d + 1) then
              C (Fin.last (d + 1)) ⊙ Q (Fin.last (d + 1)) else Q (Fin.last (d + 1))) ⊗ₖ
          kronProd (d := d + 1) (fun m ↦
            if Fin.last (d + 1) = m.castSucc then C m.castSucc ⊙ Q m.castSucc else Q m.castSucc)
        simp only [↓reduceIte]
        congr 2
        funext m
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.castSucc_lt_last m).ne).symm
      · let f : Fin (d + 1) →
            Matrix (ι (Fin.last (d + 1)) × KronIdx (d + 1) (fun m ↦ ι m.castSucc))
              (ι (Fin.last (d + 1)) × KronIdx (d + 1) (fun m ↦ ι m.castSucc)) ℝ :=
          fun k ↦
            (if k.castSucc = Fin.last (d + 1) then
              C (Fin.last (d + 1)) ⊙ Q (Fin.last (d + 1)) else Q (Fin.last (d + 1))) ⊗ₖ
            kronProd (d := d + 1) (fun m ↦
              if k.castSucc = m.castSucc then C m.castSucc ⊙ Q m.castSucc else Q m.castSucc)
        change Q (Fin.last (d + 1)) ⊗ₖ
            (∑ k : Fin (d + 1), kronProd (d := d + 1) (fun m ↦
              if k = m then C m.castSucc ⊙ Q m.castSucc else Q m.castSucc)) =
          ∑ k : Fin (d + 1), f k
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        simp only [f, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have houter :
            (if k.castSucc = Fin.last (d + 1) then
              C (Fin.last (d + 1)) ⊙ Q (Fin.last (d + 1)) else Q (Fin.last (d + 1))) =
            Q (Fin.last (d + 1)) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_last k).ne
        have hinner :
            (fun m : Fin (d + 1) ↦
              if k.castSucc = m.castSucc then C m.castSucc ⊙ Q m.castSucc else Q m.castSucc) =
            fun m : Fin (d + 1) ↦
              if k = m then C m.castSucc ⊙ Q m.castSucc else Q m.castSucc := by
          funext m; simp [Fin.castSucc_inj]
        rw [houter, hinner]

end AppendixLemmas

section SeparableGibbsAndLpGrid

universe u

/-- Separable Kronecker product form of the Gibbs kernel $Q = \exp[-\lambda C]$ for a
$d$-fold all-ones Kronecker sum cost matrix:
$Q = Q^{(d)} \otimes \dots \otimes Q^{(1)}$ with $Q^{(k)} = \exp[-\lambda C^{(k)}]$. -/
theorem gibbsKernel_kronSumOnes {d : ℕ} {ι : Fin d → Type u}
    (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (lam : ℝ) :
    gibbsKernel (kronSumOnes C) lam = kronProd (fun k ↦ gibbsKernel (C k) lam) := by
  simp only [gibbsKernel_def]
  rw [smul_kronSumOnes, entryExp_kronSumOnes]

/-- Separable sum-of-Kronecker-products form of the cost-weighted Gibbs kernel
$\hat{Q} = Q \odot C$ for a $d$-fold all-ones Kronecker sum cost matrix:
$\hat{Q} = \sum_{k=1}^d A_k^{(d)} \otimes \dots \otimes A_k^{(1)}$ where
$A_k^{(m)} = \hat{Q}^{(m)}$ for $k = m$ and $A_k^{(m)} = Q^{(m)}$ for $k \neq m$. -/
theorem weightedGibbsKernel_kronSumOnes {d : ℕ} {ι : Fin d → Type u}
    (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (lam : ℝ) :
    weightedGibbsKernel (kronSumOnes C) lam =
      ∑ k : Fin d, kronProd (fun m ↦
        if k = m then weightedGibbsKernel (C m) lam else gibbsKernel (C m) lam) := by
  rw [weightedGibbsKernel_def, gibbsKernel_kronSumOnes, Matrix.hadamard_comm,
    kronSumOnes_hadamard_kronProd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  funext m
  split_ifs
  · rw [weightedGibbsKernel_def, Matrix.hadamard_comm]
  · rfl

/-- The $L^p$ cost matrix on a $d$-dimensional regular product grid generated by one-dimensional
point arrays $x_k, y_k : \iota_k \to \mathbb{R}$, with entries
$C_{ij} = \sum_{k=1}^d |x_k(i_k) - y_k(j_k)|^p$. -/
noncomputable def lpGridCost {d : ℕ} {ι : Fin d → Type u}
    (x y : ∀ k : Fin d, ι k → ℝ) (p : ℝ) : Matrix (KronIdx d ι) (KronIdx d ι) ℝ :=
  Matrix.of fun i j ↦
    ∑ k : Fin d, |x k (kronIdxEquivPi i k) - y k (kronIdxEquivPi j k)| ^ p

/-- Definitional unfolding of `lpGridCost`. -/
theorem lpGridCost_def {d : ℕ} {ι : Fin d → Type u}
    (x y : ∀ k : Fin d, ι k → ℝ) (p : ℝ) :
    lpGridCost x y p = Matrix.of fun i j ↦
      ∑ k : Fin d, |x k (kronIdxEquivPi i k) - y k (kronIdxEquivPi j k)| ^ p := by
  rfl

/-- Entrywise evaluation of `lpGridCost`. -/
@[simp]
theorem lpGridCost_apply {d : ℕ} {ι : Fin d → Type u}
    (x y : ∀ k : Fin d, ι k → ℝ) (p : ℝ) (i j : KronIdx d ι) :
    lpGridCost x y p i j =
      ∑ k : Fin d, |x k (kronIdxEquivPi i k) - y k (kronIdxEquivPi j k)| ^ p := by
  rfl

/-- Separable all-ones Kronecker sum representation of the $L^p$ cost matrix on a regular product
grid: the grid $L^p$ cost matrix equals the $d$-fold all-ones Kronecker sum of the coordinatewise
one-dimensional cost matrices $C^{(k)}_{ab} = |x_k(a) - y_k(b)|^p$. -/
theorem lpGridCost_eq_kronSumOnes {d : ℕ} {ι : Fin d → Type u}
    (x y : ∀ k : Fin d, ι k → ℝ) (p : ℝ) :
    lpGridCost x y p =
      kronSumOnes (fun k ↦ Matrix.of fun a b ↦ |x k a - y k b| ^ p) := by
  ext i j
  rw [lpGridCost_apply, kronSumOnes_apply]
  rfl

end SeparableGibbsAndLpGrid

section RecursiveMatVecAndCost

universe u

/-- Recursive Kronecker matrix-vector product implementing
$(A^{(d)} \otimes \tilde{A}) \mathrm{vec}(W) = \mathrm{vec}(\tilde{A} (W A^{(d)\top}))$:
for $d + 2$, reshape $w$ into $W$ with $\mathrm{vec}(W) = w$, apply $A^{(d+2)}$ to each row of $W$
to form $G = W A^{(d+2)\top}$, recursively apply the $(d + 1)$-dimensional product to each column
of $G$, and re-vectorize. -/
def kronMulVec : {d : ℕ} → {ι : Fin d → Type u} → [∀ k : Fin d, Fintype (ι k)] →
    (∀ k : Fin d, Matrix (ι k) (ι k) ℝ) → (KronIdx d ι → ℝ) → (KronIdx d ι → ℝ)
  | 0, _, _, _, w => w
  | 1, _, _, A, w => A 0 *ᵥ w
  | d + 2, ι, h, A, w =>
      let _ : Fintype (ι (Fin.last (d + 1))) := h (Fin.last (d + 1))
      let W : Matrix (KronIdx (d + 1) (fun k ↦ ι k.castSucc)) (ι (Fin.last (d + 1))) ℝ :=
        Matrix.of fun i j ↦ w (j, i)
      let G : Matrix (KronIdx (d + 1) (fun k ↦ ι k.castSucc)) (ι (Fin.last (d + 1))) ℝ :=
        Matrix.of fun i j ↦ (A (Fin.last (d + 1)) *ᵥ W i) j
      let H : Matrix (KronIdx (d + 1) (fun k ↦ ι k.castSucc)) (ι (Fin.last (d + 1))) ℝ :=
        Matrix.of fun i j ↦
          kronMulVec (d := d + 1) (ι := fun k ↦ ι k.castSucc) (fun k ↦ A k.castSucc)
            (fun r ↦ G r j) i
      Matrix.vec H

/-- Evaluation of `kronMulVec` at $d = 0$. -/
@[simp]
theorem kronMulVec_zero {ι : Fin 0 → Type u} [∀ k : Fin 0, Fintype (ι k)]
    (A : ∀ k : Fin 0, Matrix (ι k) (ι k) ℝ) (w : KronIdx 0 ι → ℝ) :
    kronMulVec (d := 0) A w = w := by
  rfl

/-- Evaluation of `kronMulVec` at $d = 1$. -/
@[simp]
theorem kronMulVec_one {ι : Fin 1 → Type u} [∀ k : Fin 1, Fintype (ι k)]
    (A : ∀ k : Fin 1, Matrix (ι k) (ι k) ℝ) (w : KronIdx 1 ι → ℝ) :
    kronMulVec (d := 1) A w = A 0 *ᵥ w := by
  rfl

/-- Correctness of the recursive Kronecker matrix-vector multiplication algorithm:
`kronMulVec A w` computes the exact matrix-vector product `kronProd A *ᵥ w`. -/
theorem kronMulVec_eq_mulVec : {d : ℕ} → {ι : Fin d → Type u} → [∀ k : Fin d, Fintype (ι k)] →
    (A : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) → (w : KronIdx d ι → ℝ) →
    kronMulVec A w = kronProd A *ᵥ w
  | 0, _, _, _, w => by
      funext i; cases i
      let w' : PUnit → ℝ := w
      change w' PUnit.unit = ((1 : Matrix PUnit PUnit ℝ) *ᵥ w') PUnit.unit
      simp
  | 1, _, _, _, _ => by rfl
  | d + 2, ι, h, A, w => by
      let _ : Fintype (ι (Fin.last (d + 1))) := h (Fin.last (d + 1))
      let W : Matrix (KronIdx (d + 1) (fun k ↦ ι k.castSucc)) (ι (Fin.last (d + 1))) ℝ :=
        Matrix.of fun i j ↦ w (j, i)
      let G : Matrix (KronIdx (d + 1) (fun k ↦ ι k.castSucc)) (ι (Fin.last (d + 1))) ℝ :=
        Matrix.of fun i j ↦ (A (Fin.last (d + 1)) *ᵥ W i) j
      let H : Matrix (KronIdx (d + 1) (fun k ↦ ι k.castSucc)) (ι (Fin.last (d + 1))) ℝ :=
        Matrix.of fun i j ↦
          kronMulVec (d := d + 1) (ι := fun k ↦ ι k.castSucc) (fun k ↦ A k.castSucc)
            (fun r ↦ G r j) i
      have hvecW : Matrix.vec W = w := by funext ⟨j, i⟩; rfl
      have hG : G = W * (A (Fin.last (d + 1)))ᵀ := by
        ext i j
        change (A (Fin.last (d + 1)) *ᵥ W i) j = (W * (A (Fin.last (d + 1)))ᵀ) i j
        simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      have hH : H = kronProd (d := d + 1) (fun k ↦ A k.castSucc) * G := by
        ext i j
        change kronMulVec (d := d + 1) (ι := fun k ↦ ι k.castSucc) (fun k ↦ A k.castSucc)
          (fun r ↦ G r j) i = (kronProd (d := d + 1) (fun k ↦ A k.castSucc) * G) i j
        rw [kronMulVec_eq_mulVec (d := d + 1) (fun k ↦ A k.castSucc) (fun r ↦ G r j)]
        rfl
      change Matrix.vec H =
        (A (Fin.last (d + 1)) ⊗ₖ kronProd (d := d + 1) (fun k ↦ A k.castSucc)) *ᵥ w
      rw [hH, hG, ← Matrix.mul_assoc, ← Matrix.kronecker_mulVec_vec, hvecW]

/-- Computing $Q \mathbf{w}$ for a separable cost matrix via `kronMulVec` without forming $Q$. -/
theorem gibbsKernel_kronSumOnes_mulVec {d : ℕ} {ι : Fin d → Type u} [∀ k : Fin d, Fintype (ι k)]
    (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (lam : ℝ) (w : KronIdx d ι → ℝ) :
    gibbsKernel (kronSumOnes C) lam *ᵥ w =
      kronMulVec (fun k ↦ gibbsKernel (C k) lam) w := by
  rw [gibbsKernel_kronSumOnes, kronMulVec_eq_mulVec]

/-- Computing $Q^\top \mathbf{w}$ for a separable cost matrix via `kronMulVec` without forming
$Q$. -/
theorem transpose_gibbsKernel_kronSumOnes_mulVec {d : ℕ} {ι : Fin d → Type u}
    [∀ k : Fin d, Fintype (ι k)] (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (lam : ℝ)
    (w : KronIdx d ι → ℝ) :
    (gibbsKernel (kronSumOnes C) lam)ᵀ *ᵥ w =
      kronMulVec (fun k ↦ (gibbsKernel (C k) lam)ᵀ) w := by
  rw [gibbsKernel_kronSumOnes, transpose_kronProd, kronMulVec_eq_mulVec]

/-- Computing $\hat{Q} \mathbf{w}$ for a separable cost matrix as a sum of $d$ calls to
`kronMulVec` without forming $\hat{Q}$. -/
theorem weightedGibbsKernel_kronSumOnes_mulVec {d : ℕ} {ι : Fin d → Type u}
    [∀ k : Fin d, Fintype (ι k)] (C : ∀ k : Fin d, Matrix (ι k) (ι k) ℝ) (lam : ℝ)
    (w : KronIdx d ι → ℝ) :
    weightedGibbsKernel (kronSumOnes C) lam *ᵥ w =
      ∑ k : Fin d, kronMulVec
        (fun m ↦ if k = m then weightedGibbsKernel (C m) lam else gibbsKernel (C m) lam) w := by
  rw [weightedGibbsKernel_kronSumOnes]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kronMulVec_eq_mulVec]
  rfl

/-- Exact recursive count of one-dimensional matrix-vector multiplications performed by
`kronMulVec` for each coordinate factor $k \in \mathrm{Fin}\, d$, given factor sizes $n_k$:
for $d = 1$ the count is $1$; for $d + 2$, factor $d + 1$ is applied $\prod_{i=1}^{d+1} n_i$ times
to the rows of $W$, while each remaining factor $j$ is applied $n_{d+2}$ times its
$(d + 1)$-dimensional count across the columns of $G$. -/
def kronMulVecCount : {d : ℕ} → (Fin d → ℕ) → Fin d → ℕ
  | 0, _, k => Fin.elim0 k
  | 1, _, _ => 1
  | d + 2, n, k =>
      Fin.lastCases
        (∏ i : Fin (d + 1), n i.castSucc)
        (fun j ↦ n (Fin.last (d + 1)) * kronMulVecCount (d := d + 1) (fun i ↦ n i.castSucc) j)
        k

/-- Count of 1D matrix-vector multiplications at $d = 1$. -/
@[simp]
theorem kronMulVecCount_one (n : Fin 1 → ℕ) (k : Fin 1) :
    kronMulVecCount (d := 1) n k = 1 := by
  rfl

/-- Count of 1D matrix-vector multiplications for the outermost factor `Fin.last (d + 1)`. -/
@[simp]
theorem kronMulVecCount_succ_succ_last {d : ℕ} (n : Fin (d + 2) → ℕ) :
    kronMulVecCount (d := d + 2) n (Fin.last (d + 1)) = ∏ i : Fin (d + 1), n i.castSucc := by
  exact Fin.lastCases_last

/-- Count of 1D matrix-vector multiplications for inner factor `j.castSucc`. -/
@[simp]
theorem kronMulVecCount_succ_succ_castSucc {d : ℕ} (n : Fin (d + 2) → ℕ) (j : Fin (d + 1)) :
    kronMulVecCount (d := d + 2) n j.castSucc =
      n (Fin.last (d + 1)) * kronMulVecCount (d := d + 1) (fun i ↦ n i.castSucc) j := by
  exact Fin.lastCases_castSucc j

/-- Closed-form count of one-dimensional matrix-vector multiplications performed by `kronMulVec`:
for each factor $k$, the algorithm performs exactly $\tilde{n}_k = \prod_{i \neq k} n_i$
one-dimensional multiplications by $A^{(k)}$. -/
theorem kronMulVecCount_eq_prod_erase : {d : ℕ} → (n : Fin d → ℕ) → (k : Fin d) →
    kronMulVecCount n k = ∏ i ∈ Finset.univ.erase k, n i
  | 0, _, k => Fin.elim0 k
  | 1, _, k => by
      have hk : k = 0 := Fin.eq_zero k
      subst hk; simp [kronMulVecCount_one]
  | d + 2, n, k => by
      refine Fin.lastCases ?_ ?_ k
      · rw [kronMulVecCount_succ_succ_last]
        have herase :
            Finset.univ.erase (Fin.last (d + 1)) = Finset.univ.map Fin.castSuccEmb := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Fin.coe_castSuccEmb, true_and]
          exact ⟨fun hi ↦ ⟨i.castPred hi, Fin.castSucc_castPred i hi⟩,
            fun ⟨j, hj⟩ ↦ hj ▸ (Fin.castSucc_lt_last j).ne⟩
        rw [herase, Finset.prod_map]; rfl
      · intro j
        rw [kronMulVecCount_succ_succ_castSucc,
          kronMulVecCount_eq_prod_erase (d := d + 1) (fun i ↦ n i.castSucc) j]
        have herase :
            Finset.univ.erase j.castSucc =
              insert (Fin.last (d + 1)) ((Finset.univ.erase j).map Fin.castSuccEmb) := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
            Finset.mem_map, Fin.coe_castSuccEmb]
          refine Fin.lastCases ?_ ?_ i
          · simp [(Fin.castSucc_lt_last j).ne.symm]
          · intro r; simp [(Fin.castSucc_lt_last r).ne, Fin.castSucc_inj]
        have hnotmem : Fin.last (d + 1) ∉ (Finset.univ.erase j).map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
            Fin.coe_castSuccEmb, not_exists, not_and]
          intro r _; exact (Fin.castSucc_lt_last r).ne
        rw [herase, Finset.prod_insert hnotmem, Finset.prod_map]; rfl

/-- Total operation cost of a $d$-fold Kronecker matrix-vector product $Q \mathbf{w}$ when each
one-dimensional multiplication by $Q^{(k)}$ has cost `cost1D k`:
$\mathrm{cost}(Q \mathbf{w}) = \sum_{k=1}^d \tilde{n}_k \, \mathrm{cost}(Q^{(k)} \mathbf{z})$. -/
def kronMulVecCost {d : ℕ} (n : Fin d → ℕ) (cost1D : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (kronMulVecCount n k : ℝ) * cost1D k

/-- Definitional unfolding of `kronMulVecCost`. -/
theorem kronMulVecCost_def {d : ℕ} (n : Fin d → ℕ) (cost1D : Fin d → ℝ) :
    kronMulVecCost n cost1D = ∑ k : Fin d, (kronMulVecCount n k : ℝ) * cost1D k := by
  rfl

/-- Kronecker matrix-vector product cost written in terms of
$\tilde{n}_k = \prod_{i \neq k} n_i$. -/
theorem kronMulVecCost_eq_sum_prod_erase {d : ℕ} (n : Fin d → ℕ) (cost1D : Fin d → ℝ) :
    kronMulVecCost n cost1D =
      ∑ k : Fin d, (∏ i ∈ Finset.univ.erase k, (n i : ℝ)) * cost1D k := by
  rw [kronMulVecCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kronMulVecCount_eq_prod_erase, Nat.cast_prod]

/-- Complexity of Kronecker matrix-vector multiplication with direct $\mathcal{O}(n_k^2)$
one-dimensional multiplications:
$\sum_{k=1}^d \tilde{n}_k (c n_k^2) = c \left(\prod_{k=1}^d n_k\right) \sum_{k=1}^d n_k$. -/
theorem kronMulVecCost_quadratic {d : ℕ} (n : Fin d → ℕ) (c : ℝ) :
    kronMulVecCost n (fun k ↦ c * (n k : ℝ) ^ 2) =
      c * (∏ k : Fin d, (n k : ℝ)) * ∑ k : Fin d, (n k : ℝ) := by
  rw [kronMulVecCost_eq_sum_prod_erase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod : (n k : ℝ) * ∏ i ∈ Finset.univ.erase k, (n i : ℝ) = ∏ i : Fin d, (n i : ℝ) :=
    Finset.mul_prod_erase Finset.univ (fun i ↦ (n i : ℝ)) (Finset.mem_univ k)
  calc
    (∏ i ∈ Finset.univ.erase k, (n i : ℝ)) * (c * (n k : ℝ) ^ 2)
        = c * ((n k : ℝ) * ∏ i ∈ Finset.univ.erase k, (n i : ℝ)) * (n k : ℝ) := by ring
    _ = c * (∏ i : Fin d, (n i : ℝ)) * (n k : ℝ) := by rw [hprod]

/-- Uniform-grid quadratic complexity: when $n_k = m$ for all $k$, the total cost equals
$d c m^{d + 1}$. -/
theorem kronMulVecCost_quadratic_uniform {d : ℕ} (n : Fin d → ℕ) (m : ℕ)
    (hn : ∀ k, n k = m) (c : ℝ) :
    kronMulVecCost n (fun k ↦ c * (n k : ℝ) ^ 2) =
      (d : ℝ) * (c * (m : ℝ) ^ (d + 1)) := by
  rw [kronMulVecCost_quadratic]
  simp only [hn, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [pow_succ]; ring

/-- Uniform-grid quadratic complexity in terms of total grid size $n = m^d$:
for $d \ge 1$ and $n_k = m$ for all $k$, the cost equals $d \cdot c \cdot (m^d)^{1 + 1/d}$. -/
theorem kronMulVecCost_quadratic_uniform_rpow {d : ℕ} (n : Fin d → ℕ) (m : ℕ)
    (hd : 1 ≤ d) (hn : ∀ k, n k = m) (c : ℝ) :
    kronMulVecCost n (fun k ↦ c * (n k : ℝ) ^ 2) =
      (d : ℝ) * (c * ((m : ℝ) ^ d) ^ (1 + (1 : ℝ) / (d : ℝ))) := by
  rw [kronMulVecCost_quadratic_uniform n m hn c]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  have hpow : ((m : ℝ) ^ d) ^ (1 + (1 : ℝ) / (d : ℝ)) = (m : ℝ) ^ (d + 1) := by
    rw [← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul hm0,
      ← Real.rpow_natCast (m : ℝ) (d + 1)]
    congr 1; push_cast; field_simp [hd0]
  rw [hpow]

/-- Total operation cost of computing the cost-weighted matrix-vector product
$\hat{Q} \mathbf{w} = \sum_{k=1}^d \left(\bigotimes_{m=1}^d A_k^{(m)}\right) \mathbf{w}$
given one-dimensional costs `costQ m` for $Q^{(m)}$ and `costQhat m` for $\hat{Q}^{(m)}$. -/
def weightedKronMulVecCost {d : ℕ} (n : Fin d → ℕ) (costQ costQhat : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, kronMulVecCost n (fun m ↦ if k = m then costQhat m else costQ m)

/-- Definitional unfolding of `weightedKronMulVecCost`. -/
theorem weightedKronMulVecCost_def {d : ℕ} (n : Fin d → ℕ) (costQ costQhat : Fin d → ℝ) :
    weightedKronMulVecCost n costQ costQhat =
      ∑ k : Fin d, kronMulVecCost n (fun m ↦ if k = m then costQhat m else costQ m) := by
  rfl

/-- Exact cost identity for $\hat{Q} \mathbf{w}$ in terms of the costs of $Q \mathbf{w}$
and the one-dimensional weighted factors $\hat{Q}^{(m)}$:
$\mathrm{cost}(\hat{Q} \mathbf{w}) = (d - 1)\,\mathrm{cost}(Q \mathbf{w}) +
\sum_{m=1}^d \tilde{n}_m \, \mathrm{cost}(\hat{Q}^{(m)} \mathbf{z})$. -/
theorem weightedKronMulVecCost_eq {d : ℕ} (n : Fin d → ℕ) (costQ costQhat : Fin d → ℝ) :
    weightedKronMulVecCost n costQ costQhat =
      ((d : ℝ) - 1) * kronMulVecCost n costQ + kronMulVecCost n costQhat := by
  rw [weightedKronMulVecCost_def]
  simp only [kronMulVecCost_def]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum]
  have hsum :
      (∑ k : Fin d, if k = m then costQhat m else costQ m) =
        ((d : ℝ) - 1) * costQ m + costQhat m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    have hdiag : (if m = m then costQhat m else costQ m) = costQhat m := by simp
    have hoff :
        (∑ k ∈ Finset.univ.erase m, if k = m then costQhat m else costQ m) =
          ∑ _k ∈ Finset.univ.erase m, costQ m :=
      Finset.sum_congr rfl fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hk)
    rw [hdiag, hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos m)), Nat.cast_one]
    ring
  rw [hsum]; ring

/-- When each one-dimensional factor $Q^{(m)}$ and $\hat{Q}^{(m)}$ has the same cost `cost1D m`,
the total cost of computing $\hat{Q} \mathbf{w}$ equals $d \cdot \mathrm{cost}(Q \mathbf{w})$. -/
theorem weightedKronMulVecCost_eq_mul {d : ℕ} (n : Fin d → ℕ) (cost1D : Fin d → ℝ) :
    weightedKronMulVecCost n cost1D cost1D = (d : ℝ) * kronMulVecCost n cost1D := by
  rw [weightedKronMulVecCost_eq]
  ring

end RecursiveMatVecAndCost

end Papers.arxiv_2004_12511
