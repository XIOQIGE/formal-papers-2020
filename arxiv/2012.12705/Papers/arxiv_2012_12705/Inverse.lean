module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2012_12705.Determinant
public import Papers.arxiv_2012_12705.SpecialLaplacian

/-!
# Inverse of Helm Distance Matrices and Moore–Penrose Pseudoinverse Identities

Explicit closed-form inverse formulas for the all-pairs distance matrices of helm graphs $H_n$
built from wheel graphs $W_n$ on an even number of vertices $n \ge 4$, concrete $7 \times 7$ and
$11 \times 11$ evaluations for $H_4$ and $H_6$, and the Moore–Penrose pseudoinverse identities
relating $\mathcal{L}^\dagger$ and $D(H_n)$ via the centering projection onto
$\{\mathbf{1}_m\}^\perp$, following Goel (2021), *"On distance matrices of helm graphs obtained
from wheel graphs with an even number of vertices"* (`main.tex`).

## Main declarations

* **Product identities $\mathcal{L} D$ and $D u$, and inverse formula (`SimpleGraph`)**:
  `SimpleGraph.helmSpecialLaplacianBlock_mul_distanceMatrix_eq_B`,
  `SimpleGraph.helmSpecialLaplacianBlock_mul_distanceMatrix_add_two`,
  `SimpleGraph.helmSpecialLaplacian_mul_distanceMatrix_add_two`,
  `SimpleGraph.distanceMatrix_mul_helmSpecialLaplacian_add_two`,
  `SimpleGraph.distanceMatrix_helmGraphBlock_mulVec_helmVecUBlock`,
  `SimpleGraph.distanceMatrix_helmGraph_mulVec_helmVecU`,
  `SimpleGraph.helmVecU_vecMul_distanceMatrix_helmGraph`,
  `SimpleGraph.inv_distanceMatrix_helmGraphBlock`,
  `SimpleGraph.inv_distanceMatrix_helmGraph`.
* **Explicit small distance matrix inverses for $H_4$ and $H_6$ (`SimpleGraph`)**:
  `SimpleGraph.helmFourExplicitEighteenInv`, `SimpleGraph.helmFourExplicitEighteenInv_def`,
  `SimpleGraph.helmFour_inv_formula_eq`, `SimpleGraph.inv_distanceMatrix_helmGraph_four`,
  `SimpleGraph.helmSixExplicitThirtyInv`, `SimpleGraph.helmSixExplicitThirtyInv_def`,
  `SimpleGraph.helmSix_inv_formula_eq`, `SimpleGraph.inv_distanceMatrix_helmGraph_six`.
* **Centering projection and Moore–Penrose pseudoinverse identities (`SimpleGraph`)**:
  `SimpleGraph.helmCenteringProj`, `SimpleGraph.helmCenteringProj_def`,
  `SimpleGraph.helmCenteringProj_apply`, `SimpleGraph.isSymm_helmCenteringProj`,
  `SimpleGraph.isHermitian_helmCenteringProj`, `SimpleGraph.helmCenteringProj_mulVec_one`,
  `SimpleGraph.one_vecMul_helmCenteringProj`, `SimpleGraph.helmCenteringProj_mul_self`,
  `SimpleGraph.pinv_helmSpecialLaplacian_eq`,
  `SimpleGraph.helmCenteringProj_mul_distanceMatrix_mul_helmCenteringProj`,
  `SimpleGraph.helmSpecialLaplacian_mul_pinv`, `SimpleGraph.pinv_mul_helmSpecialLaplacian`,
  `SimpleGraph.isSymm_pinv_helmSpecialLaplacian`,
  `SimpleGraph.isHermitian_pinv_helmSpecialLaplacian`,
  `SimpleGraph.posSemidef_pinv_helmSpecialLaplacian`,
  `SimpleGraph.pinv_helmSpecialLaplacian_mulVec_one`,
  `SimpleGraph.one_vecMul_pinv_helmSpecialLaplacian`,
  `SimpleGraph.distanceMatrix_helmGraph_apply_eq_pinv`,
  `SimpleGraph.distanceMatrix_helmGraph_eq_pinv`.

## Source correspondence

Anchored to `main.tex`:

* Section 3.2, Eq. `(11)` and the unnumbered $H_6$ inverse display equation ($H_4$ and $H_6$
  explicit inverse formulas, lines 564--629): `helmFourExplicitEighteenInv`,
  `helmFourExplicitEighteenInv_def`, `helmFour_inv_formula_eq`,
  `inv_distanceMatrix_helmGraph_four`, `helmSixExplicitThirtyInv`,
  `helmSixExplicitThirtyInv_def`, `helmSix_inv_formula_eq`,
  `inv_distanceMatrix_helmGraph_six`.
* Section 3.2, Lemma 5 (block product expression for $\mathcal{L} D$, proved here for all even
  $n \ge 4$, lines 634--703):
  `helmSpecialLaplacianBlock_mul_distanceMatrix_eq_B`.
* Section 3.2, Theorem 3, Eq. `(13)`, and Eq. `(14)` ($\mathcal{L} D + 2 I_m = 2 u \mathbf{1}_m'$,
  $D u = \frac{3(n - 1)}{4} \mathbf{1}_m$, and
  $D^{-1} = -\frac{1}{2} \mathcal{L} + \frac{4}{3(n - 1)} u u'$, lines 706--754):
  `helmSpecialLaplacianBlock_mul_distanceMatrix_add_two`,
  `helmSpecialLaplacian_mul_distanceMatrix_add_two`,
  `distanceMatrix_mul_helmSpecialLaplacian_add_two`,
  `distanceMatrix_helmGraphBlock_mulVec_helmVecUBlock`,
  `distanceMatrix_helmGraph_mulVec_helmVecU`, `helmVecU_vecMul_distanceMatrix_helmGraph`,
  `inv_distanceMatrix_helmGraphBlock`, `inv_distanceMatrix_helmGraph`.
* Section 3.3, proof of Theorem 5 and Eq. `(16)` (centering projection $P$, $P D P =
  -2 \mathcal{L}^\dagger$, entrywise $d_{ij} = a_{ii} + a_{jj} - 2 a_{ij}$, and matrix recovery of
  $D$ from $\mathcal{L}^\dagger$, lines 787--794 and 845):
  `helmCenteringProj`, `helmCenteringProj_def`, `helmCenteringProj_apply`,
  `isSymm_helmCenteringProj`, `isHermitian_helmCenteringProj`, `helmCenteringProj_mulVec_one`,
  `one_vecMul_helmCenteringProj`, `helmCenteringProj_mul_self`, `pinv_helmSpecialLaplacian_eq`,
  `helmCenteringProj_mul_distanceMatrix_mul_helmCenteringProj`,
  `helmSpecialLaplacian_mul_pinv`, `pinv_mul_helmSpecialLaplacian`,
  `isSymm_pinv_helmSpecialLaplacian`, `isHermitian_pinv_helmSpecialLaplacian`,
  `posSemidef_pinv_helmSpecialLaplacian`, `pinv_helmSpecialLaplacian_mulVec_one`,
  `one_vecMul_pinv_helmSpecialLaplacian`, `distanceMatrix_helmGraph_apply_eq_pinv`,
  `distanceMatrix_helmGraph_eq_pinv`.

## Formalization notes

* In `main.tex` line 788 (proof of Theorem 5), the orthogonal centering projection onto
  $\{\mathbf{1}_m\}^\perp$ is written $I_m - \frac{J_m}{n}$ instead of $I_m - \frac{J_m}{m}$
  (where $m = 2n - 1$ is the order of $\mathcal{L}$ and $D(H_n)$); `helmCenteringProj` uses the
  dimension-matched denominator $2n - 1$.
-/

@[expose] public section

open SimpleGraph
open scoped Matrix

namespace Papers.«arxiv_2012_12705»

/-! ### 1. Block Product $\mathcal{L} D$, All-Ones Identities, and Inverse Formula -/

section InverseFormula

private lemma reindex_mul_reindex_self {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (e : α ≃ β) (A B : Matrix α α R) :
    A.reindex e e * B.reindex e e = (A * B).reindex e e := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)

/-- For every even `n ≥ 4`, the product of `helmSpecialLaplacianBlock n` and
`(helmGraphBlock (n - 1)).distanceMatrix ℝ` decomposes into `3 × 3` `(hub ⊕ rim) ⊕ pendant` blocks
with row `0` equal to `((1 - n) / 2, ((5 - n) / 2) • 1', ((5 - n) / 2) • 1')`, row `1` equal to
`(-(1 / 2) • 1, helmMatrixB n, 2 • 1 + helmMatrixB n)`, and row `2` equal to `(1, J, J - 2 • 1)`. -/
theorem helmSpecialLaplacianBlock_mul_distanceMatrix_eq_B {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmSpecialLaplacianBlock n * (helmGraphBlock (n - 1)).distanceMatrix ℝ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (((1 - (n : ℝ)) / 2) • (1 : Matrix Unit Unit ℝ))
          (((5 - (n : ℝ)) / 2) • Matrix.of fun _ _ ↦ (1 : ℝ))
          (-(1 / 2 : ℝ) • Matrix.of fun _ _ ↦ (1 : ℝ))
          (helmMatrixB n))
        (Matrix.of (Sum.elim
          (fun u ↦ (((5 - (n : ℝ)) / 2) • Matrix.of fun (_ : Unit) (_ : Fin (n - 1)) ↦ (1 : ℝ)) u)
          fun i ↦ ((2 : ℝ) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) + helmMatrixB n) i))
        (Matrix.of fun i ↦ Sum.elim (fun (_ : Unit) ↦ (1 : ℝ))
          ((Matrix.of fun _ _ ↦ (1 : ℝ)) i))
        ((Matrix.of fun _ _ ↦ (1 : ℝ)) - (2 : ℝ) • 1) := by
  rw [helmSpecialLaplacianBlock_eq_wheelRimLaplacian, helmGraphBlock_distanceMatrix_eq hn,
    wheelGraphBlock_distanceMatrix_eq (by omega : 3 ≤ n - 1), helmMatrixB_eq hn heven]
  have hcol : ∀ j : Fin (n - 1),
      ∑ k : Fin (n - 1), helmCycleCirculant (n - 1) k j = 2 * ((n : ℝ) - 3) := fun j ↦ by
    simpa only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.smul_apply, smul_eq_mul,
      mul_one] using congrFun (one_vecMul_helmCycleCirculant hn) j
  have hR1 : ∀ i : Fin (n - 1), ∑ k : Fin (n - 1), wheelRimLaplacian n i k = 1 / 2 := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul] using
      congrFun (wheelRimLaplacian_mulVec_one hn heven) i
  have hRD : ∀ i j : Fin (n - 1),
      ∑ k : Fin (n - 1), wheelRimLaplacian n i k * helmCycleCirculant (n - 1) k j =
        (if i = j then (-2 : ℝ) else 0) + 1 := fun i j ↦ by
    simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using
      congrFun (congrFun (wheelRimLaplacian_mul_helmCycleCirculant hn heven) i) j
  have hcard : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ext ((⟨⟨⟩⟩ | i) | i) ((⟨⟨⟩⟩ | j) | j)
  · simp [Matrix.mul_apply, hcard]
    ring
  · simp [Matrix.mul_apply, ← Finset.mul_sum, hcol j]
    ring
  · simp [Matrix.mul_apply, ← Finset.mul_sum, Finset.sum_add_distrib, hcol j, hcard]
    ring
  · simp [Matrix.mul_apply, Matrix.one_apply, Finset.sum_add_distrib, hR1 i]
    ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.of_apply, Sum.elim_inr, Matrix.transpose_apply, helmBlockZ_inr,
      Matrix.one_apply, smul_eq_mul, mul_one, add_mul, Finset.sum_add_distrib, hRD i j, ite_mul,
      one_mul, zero_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [(isSymm_helmCycleCirculant (n - 1)).apply j i]
    split_ifs <;> ring
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.of_apply, Sum.elim_inr, helmBlockZ_inl, helmBlockZ_inr,
      Matrix.one_apply, smul_eq_mul, mul_one, mul_add, add_mul, Finset.sum_add_distrib, hRD i j,
      hR1 i, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  · simp [Matrix.mul_apply, Matrix.one_apply]
    ring
  · simp [Matrix.mul_apply, Matrix.one_apply, (isSymm_helmCycleCirculant (n - 1)).apply j i]
  · by_cases hij : i = j <;> simp [Matrix.mul_apply, Matrix.one_apply, hij] <;> ring

/-- Block matrix identity `helmSpecialLaplacianBlock n * D + 2 • 1 =
2 • vecMulVec (helmVecUBlock n) 1` for every even `n ≥ 4`. -/
theorem helmSpecialLaplacianBlock_mul_distanceMatrix_add_two {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmSpecialLaplacianBlock n * (helmGraphBlock (n - 1)).distanceMatrix ℝ + (2 : ℝ) • 1 =
      (2 : ℝ) • Matrix.vecMulVec (helmVecUBlock n) 1 := by
  rw [helmSpecialLaplacianBlock_mul_distanceMatrix_eq_B hn heven, helmMatrixB_eq hn heven]
  ext ((⟨⟨⟩⟩ | i) | i) ((⟨⟨⟩⟩ | j) | j)
  · simp; ring
  · simp; ring
  · simp; ring
  · simp; ring
  · by_cases hij : i = j <;> simp [hij] <;> ring
  · by_cases hij : i = j <;> simp [hij] <;> ring
  · simp
  · simp
  · by_cases hij : i = j <;> simp [hij]

/-- Rank-one identity `helmSpecialLaplacian n * (helmGraph n).distanceMatrix ℝ + 2 • 1 =
2 • vecMulVec (helmVecU n) 1` for every even `n ≥ 4`. -/
theorem helmSpecialLaplacian_mul_distanceMatrix_add_two {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmSpecialLaplacian n * (helmGraph n).distanceMatrix ℝ + (2 : ℝ) • 1 =
      (2 : ℝ) • Matrix.vecMulVec (helmVecU n) 1 := by
  have hn1 : 1 ≤ n := by omega
  let e := helmBlockEquiv hn1
  have hre := congrArg (fun M ↦ M.reindex e e)
    (helmSpecialLaplacianBlock_mul_distanceMatrix_add_two hn heven)
  rw [helmSpecialLaplacian_eq_reindex hn1, ← reindex_helmBlockEquiv_distanceMatrix hn1 ℝ,
    reindex_mul_reindex_self]
  have hu : ∀ i : Fin (2 * n - 1), helmVecUBlock n (e.symm i) = helmVecU n i :=
    congrFun (helmVecUBlock_comp_helmBlockEquiv_symm hn1)
  ext i j
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Equiv.apply_eq_iff_eq, Matrix.vecMulVec_apply, Pi.one_apply, hu] using
    congrFun (congrFun hre i) j

/-- Transposed rank-one identity `(helmGraph n).distanceMatrix ℝ * helmSpecialLaplacian n + 2 • 1 =
2 • vecMulVec 1 (helmVecU n)` for every even `n ≥ 4`. -/
theorem distanceMatrix_mul_helmSpecialLaplacian_add_two {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmGraph n).distanceMatrix ℝ * helmSpecialLaplacian n + (2 : ℝ) • 1 =
      (2 : ℝ) • Matrix.vecMulVec 1 (helmVecU n) := by
  have htr := congrArg Matrix.transpose (helmSpecialLaplacian_mul_distanceMatrix_add_two hn heven)
  simpa only [Matrix.transpose_add, Matrix.transpose_mul,
    ((helmGraph n).isSymm_distanceMatrix ℝ).eq, (isSymm_helmSpecialLaplacian n).eq,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_vecMulVec] using htr

/-- For every `n ≥ 4` (even or odd), multiplying `(helmGraphBlock (n - 1)).distanceMatrix ℝ` by
`helmVecUBlock n` yields `(3 * (n - 1) / 4) • 1`. -/
theorem distanceMatrix_helmGraphBlock_mulVec_helmVecUBlock {n : ℕ} (hn : 4 ≤ n) :
    (helmGraphBlock (n - 1)).distanceMatrix ℝ *ᵥ helmVecUBlock n =
      (3 * ((n : ℝ) - 1) / 4) • 1 := by
  rw [helmGraphBlock_distanceMatrix_eq hn, wheelGraphBlock_distanceMatrix_eq (by omega : 3 ≤ n - 1)]
  have hrow : ∀ i : Fin (n - 1),
      ∑ j : Fin (n - 1), helmCycleCirculant (n - 1) i j = 2 * ((n : ℝ) - 3) := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul] using
      congrFun (helmCycleCirculant_mulVec_one hn) i
  have hcol : ∀ i : Fin (n - 1),
      ∑ j : Fin (n - 1), helmCycleCirculant (n - 1) j i = 2 * ((n : ℝ) - 3) := fun i ↦ by
    simpa only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.smul_apply, smul_eq_mul,
      mul_one] using congrFun (one_vecMul_helmCycleCirculant hn) i
  have hcard : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsub : ∀ i : Fin (n - 1),
      (∑ x : Fin (n - 1), (2 : ℝ) * (1 - if i = x then 1 else 0)) = 2 * ((n : ℝ) - 1) - 2 :=
    fun i ↦ by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [hcard]
      ring
  ext ((⟨⟨⟩⟩ | i) | i)
  · simp [Matrix.mulVec, dotProduct, hcard]
    ring
  · simp [Matrix.mulVec, dotProduct, add_mul, ← Finset.sum_mul, Finset.sum_add_distrib, hrow i,
      hcard]
    ring
  · simp [Matrix.mulVec, dotProduct, Matrix.one_apply, add_mul, sub_mul, ← Finset.sum_mul,
      Finset.sum_add_distrib, hcol i, hrow i, hsub i, hcard]
    ring

private lemma helmVecUBlock_vecMul_distanceMatrix_helmGraphBlock {n : ℕ} (hn : 4 ≤ n) :
    helmVecUBlock n ᵥ* (helmGraphBlock (n - 1)).distanceMatrix ℝ =
      (3 * ((n : ℝ) - 1) / 4) • 1 := by
  rw [← Matrix.mulVec_transpose, ((helmGraphBlock (n - 1)).isSymm_distanceMatrix ℝ).eq,
    distanceMatrix_helmGraphBlock_mulVec_helmVecUBlock hn]

/-- For every `n ≥ 4` (even or odd), multiplying `(helmGraph n).distanceMatrix ℝ` by `helmVecU n`
yields `(3 * (n - 1) / 4) • 1`. -/
theorem distanceMatrix_helmGraph_mulVec_helmVecU {n : ℕ} (hn : 4 ≤ n) :
    (helmGraph n).distanceMatrix ℝ *ᵥ helmVecU n = (3 * ((n : ℝ) - 1) / 4) • 1 := by
  have hn1 : 1 ≤ n := by omega
  let e := helmBlockEquiv hn1
  rw [← reindex_helmBlockEquiv_distanceMatrix hn1 ℝ]
  have hmul :
      ((helmGraphBlock (n - 1)).distanceMatrix ℝ).reindex e e *ᵥ helmVecU n =
        ((helmGraphBlock (n - 1)).distanceMatrix ℝ *ᵥ (helmVecU n ∘ e)) ∘ e.symm := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp
  rw [hmul, helmVecU_comp_helmBlockEquiv hn1,
    distanceMatrix_helmGraphBlock_mulVec_helmVecUBlock hn]
  ext i
  simp

/-- Left vector-matrix form `helmVecU n ᵥ* (helmGraph n).distanceMatrix ℝ = (3 * (n - 1) / 4) • 1`
for every `n ≥ 4`. -/
theorem helmVecU_vecMul_distanceMatrix_helmGraph {n : ℕ} (hn : 4 ≤ n) :
    helmVecU n ᵥ* (helmGraph n).distanceMatrix ℝ = (3 * ((n : ℝ) - 1) / 4) • 1 := by
  rw [← Matrix.mulVec_transpose, ((helmGraph n).isSymm_distanceMatrix ℝ).eq,
    distanceMatrix_helmGraph_mulVec_helmVecU hn]

/-- Closed-form inverse of the block distance matrix `(helmGraphBlock (n - 1)).distanceMatrix ℝ`
for every even `n ≥ 4`. -/
theorem inv_distanceMatrix_helmGraphBlock {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((helmGraphBlock (n - 1)).distanceMatrix ℝ)⁻¹ =
      -(1 / 2 : ℝ) • helmSpecialLaplacianBlock n +
        (4 / (3 * ((n : ℝ) - 1))) • Matrix.vecMulVec (helmVecUBlock n) (helmVecUBlock n) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcoeff : (4 / (3 * ((n : ℝ) - 1))) * (3 * ((n : ℝ) - 1) / 4) = 1 := by
    field_simp [hn1]
  have hLD :
      helmSpecialLaplacianBlock n * (helmGraphBlock (n - 1)).distanceMatrix ℝ =
        (2 : ℝ) • Matrix.vecMulVec (helmVecUBlock n) 1 - (2 : ℝ) • 1 :=
    eq_sub_of_add_eq (helmSpecialLaplacianBlock_mul_distanceMatrix_add_two hn heven)
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hLD, Matrix.vecMulVec_mul,
    helmVecUBlock_vecMul_distanceMatrix_helmGraphBlock hn, Matrix.vecMulVec_smul, smul_smul, hcoeff,
    one_smul]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, smul_eq_mul, mul_one]
  ring

/-- Closed-form inverse `D⁻¹ = -(1 / 2) • helmSpecialLaplacian n +
(4 / (3 * (n - 1))) • vecMulVec (helmVecU n) (helmVecU n)` for the real distance matrix of
`helmGraph n` for every even `n ≥ 4`. -/
theorem inv_distanceMatrix_helmGraph {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    ((helmGraph n).distanceMatrix ℝ)⁻¹ =
      -(1 / 2 : ℝ) • helmSpecialLaplacian n +
        (4 / (3 * ((n : ℝ) - 1))) • Matrix.vecMulVec (helmVecU n) (helmVecU n) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcoeff : (4 / (3 * ((n : ℝ) - 1))) * (3 * ((n : ℝ) - 1) / 4) = 1 := by
    field_simp [hn1]
  have hLD :
      helmSpecialLaplacian n * (helmGraph n).distanceMatrix ℝ =
        (2 : ℝ) • Matrix.vecMulVec (helmVecU n) 1 - (2 : ℝ) • 1 :=
    eq_sub_of_add_eq (helmSpecialLaplacian_mul_distanceMatrix_add_two hn heven)
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hLD, Matrix.vecMulVec_mul,
    helmVecU_vecMul_distanceMatrix_helmGraph hn, Matrix.vecMulVec_smul, smul_smul, hcoeff,
    one_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, smul_eq_mul, mul_one]
  ring

end InverseFormula

/-! ### 2. Explicit Inverse Matrices for $H_4$ and $H_6$ -/

section SmallHelmInverses

/-- Explicit `7 × 7` real matrix equal to `18 • ((helmGraph 4).distanceMatrix ℝ)⁻¹` for the helm
graph $H_4$. -/
noncomputable def helmFourExplicitEighteenInv : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of
    ![![-13, 4, 4, 4, 1, 1, 1],
      ![4, -22, 5, 5, 8, -1, -1],
      ![4, 5, -22, 5, -1, 8, -1],
      ![4, 5, 5, -22, -1, -1, 8],
      ![1, 8, -1, -1, -7, 2, 2],
      ![1, -1, 8, -1, 2, -7, 2],
      ![1, -1, -1, 8, 2, 2, -7]]

/-- Definitional unfolding of `SimpleGraph.helmFourExplicitEighteenInv`. -/
theorem helmFourExplicitEighteenInv_def :
    helmFourExplicitEighteenInv = Matrix.of
      ![![-13, 4, 4, 4, 1, 1, 1],
        ![4, -22, 5, 5, 8, -1, -1],
        ![4, 5, -22, 5, -1, 8, -1],
        ![4, 5, 5, -22, -1, -1, 8],
        ![1, 8, -1, -1, -7, 2, 2],
        ![1, -1, 8, -1, 2, -7, 2],
        ![1, -1, -1, 8, 2, 2, -7]] := rfl

/-- Explicit evaluation of `-(1 / 2) • helmSpecialLaplacian 4 +
(4 / (3 * (4 - 1))) • vecMulVec (helmVecU 4) (helmVecU 4)` as
`(1 / 18) • helmFourExplicitEighteenInv`. -/
theorem helmFour_inv_formula_eq :
    -(1 / 2 : ℝ) • helmSpecialLaplacian 4 +
        (4 / (3 * ((4 : ℝ) - 1))) • Matrix.vecMulVec (helmVecU 4) (helmVecU 4) =
      (1 / 18 : ℝ) • helmFourExplicitEighteenInv := by
  rw [helmSpecialLaplacian_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [helmFourExplicitTwoLap_def, helmFourExplicitEighteenInv_def, Matrix.vecMulVec_apply]

/-- Concrete evaluation
`((helmGraph 4).distanceMatrix ℝ)⁻¹ = (1 / 18) • helmFourExplicitEighteenInv` for the `7`-vertex
helm graph $H_4$. -/
theorem inv_distanceMatrix_helmGraph_four :
    ((helmGraph 4).distanceMatrix ℝ)⁻¹ = (1 / 18 : ℝ) • helmFourExplicitEighteenInv := by
  rw [inv_distanceMatrix_helmGraph (by decide : 4 ≤ 4) (by decide : Even 4)]
  simpa using helmFour_inv_formula_eq

/-- Explicit `11 × 11` real matrix equal to `30 • ((helmGraph 6).distanceMatrix ℝ)⁻¹` for the helm
graph $H_6$. -/
noncomputable def helmSixExplicitThirtyInv : Matrix (Fin 11) (Fin 11) ℝ :=
  Matrix.of
    ![![-37, 8, 8, 8, 8, 8, -1, -1, -1, -1, -1],
      ![8, -52, 23, -7, -7, 23, 14, -1, -1, -1, -1],
      ![8, 23, -52, 23, -7, -7, -1, 14, -1, -1, -1],
      ![8, -7, 23, -52, 23, -7, -1, -1, 14, -1, -1],
      ![8, -7, -7, 23, -52, 23, -1, -1, -1, 14, -1],
      ![8, 23, -7, -7, 23, -52, -1, -1, -1, -1, 14],
      ![-1, 14, -1, -1, -1, -1, -13, 2, 2, 2, 2],
      ![-1, -1, 14, -1, -1, -1, 2, -13, 2, 2, 2],
      ![-1, -1, -1, 14, -1, -1, 2, 2, -13, 2, 2],
      ![-1, -1, -1, -1, 14, -1, 2, 2, 2, -13, 2],
      ![-1, -1, -1, -1, -1, 14, 2, 2, 2, 2, -13]]

/-- Definitional unfolding of `SimpleGraph.helmSixExplicitThirtyInv`. -/
theorem helmSixExplicitThirtyInv_def :
    helmSixExplicitThirtyInv = Matrix.of
      ![![-37, 8, 8, 8, 8, 8, -1, -1, -1, -1, -1],
        ![8, -52, 23, -7, -7, 23, 14, -1, -1, -1, -1],
        ![8, 23, -52, 23, -7, -7, -1, 14, -1, -1, -1],
        ![8, -7, 23, -52, 23, -7, -1, -1, 14, -1, -1],
        ![8, -7, -7, 23, -52, 23, -1, -1, -1, 14, -1],
        ![8, 23, -7, -7, 23, -52, -1, -1, -1, -1, 14],
        ![-1, 14, -1, -1, -1, -1, -13, 2, 2, 2, 2],
        ![-1, -1, 14, -1, -1, -1, 2, -13, 2, 2, 2],
        ![-1, -1, -1, 14, -1, -1, 2, 2, -13, 2, 2],
        ![-1, -1, -1, -1, 14, -1, 2, 2, 2, -13, 2],
        ![-1, -1, -1, -1, -1, 14, 2, 2, 2, 2, -13]] := rfl

/-- Explicit evaluation of `-(1 / 2) • helmSpecialLaplacian 6 +
(4 / (3 * (6 - 1))) • vecMulVec (helmVecU 6) (helmVecU 6)` as
`(1 / 30) • helmSixExplicitThirtyInv`. -/
theorem helmSix_inv_formula_eq :
    -(1 / 2 : ℝ) • helmSpecialLaplacian 6 +
        (4 / (3 * ((6 : ℝ) - 1))) • Matrix.vecMulVec (helmVecU 6) (helmVecU 6) =
      (1 / 30 : ℝ) • helmSixExplicitThirtyInv := by
  rw [helmSpecialLaplacian_six]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [helmSixExplicitTwoLap_def, helmSixExplicitThirtyInv_def, Matrix.vecMulVec_apply]

/-- Concrete evaluation `((helmGraph 6).distanceMatrix ℝ)⁻¹ = (1 / 30) • helmSixExplicitThirtyInv`
for the `11`-vertex helm graph $H_6$. -/
theorem inv_distanceMatrix_helmGraph_six :
    ((helmGraph 6).distanceMatrix ℝ)⁻¹ = (1 / 30 : ℝ) • helmSixExplicitThirtyInv := by
  rw [inv_distanceMatrix_helmGraph (by decide : 4 ≤ 6) (by decide : Even 6)]
  simpa using helmSix_inv_formula_eq

end SmallHelmInverses

/-! ### 3. Centering Projection and Moore–Penrose Pseudoinverse Identities -/

section MoorePenrosePseudoinverse

/-- Orthogonal centering projection `1 - (1 / (2n - 1)) • J` on `Fin (2 * n - 1)` onto the
hyperplane orthogonal to the all-ones vector. -/
noncomputable def helmCenteringProj (n : ℕ) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℝ :=
  1 - (1 / (2 * (n : ℝ) - 1)) • Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `SimpleGraph.helmCenteringProj`. -/
theorem helmCenteringProj_def (n : ℕ) :
    helmCenteringProj n = 1 - (1 / (2 * (n : ℝ) - 1)) • Matrix.of fun _ _ ↦ 1 := rfl

/-- Entrywise evaluation of `SimpleGraph.helmCenteringProj n`. -/
@[simp, grind =]
theorem helmCenteringProj_apply (n : ℕ) (i j : Fin (2 * n - 1)) :
    helmCenteringProj n i j = (if i = j then 1 else 0) - 1 / (2 * (n : ℝ) - 1) := by
  simp [helmCenteringProj_def, Matrix.one_apply]

/-- The centering projection `SimpleGraph.helmCenteringProj n` is symmetric for every `n : ℕ`. -/
theorem isSymm_helmCenteringProj (n : ℕ) : (helmCenteringProj n).IsSymm := by
  ext i j
  simp [eq_comm]

/-- The centering projection `SimpleGraph.helmCenteringProj n` is Hermitian for every `n : ℕ`. -/
theorem isHermitian_helmCenteringProj (n : ℕ) : (helmCenteringProj n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_helmCenteringProj n

/-- Right all-ones kernel identity `helmCenteringProj n *ᵥ 1 = 0` for `1 ≤ n`. -/
theorem helmCenteringProj_mulVec_one {n : ℕ} (hn : 1 ≤ n) :
    helmCenteringProj n *ᵥ 1 = 0 := by
  have hm_ne : 2 * (n : ℝ) - 1 ≠ 0 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcard : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ext i
  simp only [Matrix.mulVec, dotProduct, helmCenteringProj_apply, Pi.one_apply, Pi.zero_apply,
    mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard]
  rw [mul_one_div, div_self hm_ne, sub_self]

/-- Left all-ones kernel identity `1 ᵥ* helmCenteringProj n = 0` for `1 ≤ n`. -/
theorem one_vecMul_helmCenteringProj {n : ℕ} (hn : 1 ≤ n) :
    (1 : Fin (2 * n - 1) → ℝ) ᵥ* helmCenteringProj n = 0 := by
  rw [← Matrix.mulVec_transpose, (isSymm_helmCenteringProj n).eq,
    helmCenteringProj_mulVec_one hn]

/-- Idempotence `helmCenteringProj n * helmCenteringProj n = helmCenteringProj n` for `1 ≤ n`. -/
theorem helmCenteringProj_mul_self {n : ℕ} (hn : 1 ≤ n) :
    helmCenteringProj n * helmCenteringProj n = helmCenteringProj n := by
  have hJP : (Matrix.of fun (_ : Fin (2 * n - 1)) (_ : Fin (2 * n - 1)) ↦ (1 : ℝ)) *
      helmCenteringProj n = 0 := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.vecMul, dotProduct,
      Pi.one_apply, Pi.zero_apply] using congrFun (one_vecMul_helmCenteringProj hn) j
  nth_rw 1 [helmCenteringProj_def]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_zero, sub_zero]

private lemma helmSpecialLaplacian_mul_helmCenteringProj {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmSpecialLaplacian n * helmCenteringProj n = helmSpecialLaplacian n := by
  have hLJ : helmSpecialLaplacian n *
      (Matrix.of fun (_ : Fin (2 * n - 1)) (_ : Fin (2 * n - 1)) ↦ (1 : ℝ)) = 0 := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.mulVec, dotProduct,
      Pi.one_apply, Pi.zero_apply] using congrFun (helmSpecialLaplacian_mulVec_one hn heven) i
  rw [helmCenteringProj_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hLJ, smul_zero,
    sub_zero]

private lemma helmCenteringProj_mul_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmCenteringProj n * helmSpecialLaplacian n = helmSpecialLaplacian n := by
  have htr := congrArg Matrix.transpose (helmSpecialLaplacian_mul_helmCenteringProj hn heven)
  simpa only [Matrix.transpose_mul, (isSymm_helmCenteringProj n).eq,
    (isSymm_helmSpecialLaplacian n).eq] using htr

private lemma helmSpecialLaplacian_mul_cand_pinv {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmSpecialLaplacian n *
        (-(1 / 2 : ℝ) •
          (helmCenteringProj n * (helmGraph n).distanceMatrix ℝ * helmCenteringProj n)) =
      helmCenteringProj n := by
  have hLD :
      helmSpecialLaplacian n * (helmGraph n).distanceMatrix ℝ =
        (2 : ℝ) • Matrix.vecMulVec (helmVecU n) 1 - (2 : ℝ) • 1 :=
    eq_sub_of_add_eq (helmSpecialLaplacian_mul_distanceMatrix_add_two hn heven)
  calc helmSpecialLaplacian n *
        (-(1 / 2 : ℝ) •
          (helmCenteringProj n * (helmGraph n).distanceMatrix ℝ * helmCenteringProj n))
      = -(1 / 2 : ℝ) • (((helmSpecialLaplacian n * helmCenteringProj n) *
          (helmGraph n).distanceMatrix ℝ) * helmCenteringProj n) := by
          rw [Matrix.mul_smul]
          simp only [Matrix.mul_assoc]
    _ = -(1 / 2 : ℝ) • ((helmSpecialLaplacian n * (helmGraph n).distanceMatrix ℝ) *
          helmCenteringProj n) := by
          rw [helmSpecialLaplacian_mul_helmCenteringProj hn heven]
    _ = -(1 / 2 : ℝ) • (((2 : ℝ) • Matrix.vecMulVec (helmVecU n) 1 - (2 : ℝ) • 1) *
          helmCenteringProj n) := by
          rw [hLD]
    _ = helmCenteringProj n := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.vecMulVec_mul,
            one_vecMul_helmCenteringProj (by omega : 1 ≤ n), Matrix.vecMulVec_zero, smul_zero,
            zero_sub, Matrix.smul_mul, Matrix.one_mul, smul_neg, smul_smul]
          norm_num

private lemma cand_pinv_mul_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (-(1 / 2 : ℝ) •
        (helmCenteringProj n * (helmGraph n).distanceMatrix ℝ * helmCenteringProj n)) *
      helmSpecialLaplacian n = helmCenteringProj n := by
  have htr := congrArg Matrix.transpose (helmSpecialLaplacian_mul_cand_pinv hn heven)
  have hsymm :
      (helmCenteringProj n * (helmGraph n).distanceMatrix ℝ * helmCenteringProj n)ᵀ =
        helmCenteringProj n * (helmGraph n).distanceMatrix ℝ * helmCenteringProj n := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_helmCenteringProj n).eq,
      ((helmGraph n).isSymm_distanceMatrix ℝ).eq, Matrix.mul_assoc]
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, hsymm,
    (isSymm_helmSpecialLaplacian n).eq, (isSymm_helmCenteringProj n).eq] using htr

/-- Closed-form formula `(helmSpecialLaplacian n).pinv =
-(1 / 2) • (helmCenteringProj n * (helmGraph n).distanceMatrix ℝ * helmCenteringProj n)` for the
Moore–Penrose pseudoinverse of `helmSpecialLaplacian n` for every even `n ≥ 4`. -/
theorem pinv_helmSpecialLaplacian_eq {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacian n).pinv =
      -(1 / 2 : ℝ) •
        (helmCenteringProj n * (helmGraph n).distanceMatrix ℝ * helmCenteringProj n) := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [helmSpecialLaplacian_mul_cand_pinv hn heven,
      helmCenteringProj_mul_helmSpecialLaplacian hn heven]
  · rw [cand_pinv_mul_helmSpecialLaplacian hn heven, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, helmCenteringProj_mul_self (by omega : 1 ≤ n)]
  · rw [helmSpecialLaplacian_mul_cand_pinv hn heven]
    exact isHermitian_helmCenteringProj n
  · rw [cand_pinv_mul_helmSpecialLaplacian hn heven]
    exact isHermitian_helmCenteringProj n

/-- Sandwiching `(helmGraph n).distanceMatrix ℝ` by `helmCenteringProj n` yields
`(-2) • (helmSpecialLaplacian n).pinv` for every even `n ≥ 4`. -/
theorem helmCenteringProj_mul_distanceMatrix_mul_helmCenteringProj {n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) :
    helmCenteringProj n * (helmGraph n).distanceMatrix ℝ * helmCenteringProj n =
      (-2 : ℝ) • (helmSpecialLaplacian n).pinv := by
  rw [pinv_helmSpecialLaplacian_eq hn heven, smul_smul]
  norm_num

/-- Right range-projection identity `helmSpecialLaplacian n * (helmSpecialLaplacian n).pinv =
helmCenteringProj n` for every even `n ≥ 4`. -/
theorem helmSpecialLaplacian_mul_pinv {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    helmSpecialLaplacian n * (helmSpecialLaplacian n).pinv = helmCenteringProj n := by
  rw [pinv_helmSpecialLaplacian_eq hn heven]
  exact helmSpecialLaplacian_mul_cand_pinv hn heven

/-- Left row-space-projection identity `(helmSpecialLaplacian n).pinv * helmSpecialLaplacian n =
helmCenteringProj n` for every even `n ≥ 4`. -/
theorem pinv_mul_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacian n).pinv * helmSpecialLaplacian n = helmCenteringProj n := by
  rw [pinv_helmSpecialLaplacian_eq hn heven]
  exact cand_pinv_mul_helmSpecialLaplacian hn heven

/-- The Moore–Penrose pseudoinverse `(helmSpecialLaplacian n).pinv` is symmetric for every
`n : ℕ`. -/
theorem isSymm_pinv_helmSpecialLaplacian (n : ℕ) : (helmSpecialLaplacian n).pinv.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
    (isHermitian_helmSpecialLaplacian n).eq]

/-- The Moore–Penrose pseudoinverse `(helmSpecialLaplacian n).pinv` is Hermitian for every
`n : ℕ`. -/
theorem isHermitian_pinv_helmSpecialLaplacian (n : ℕ) :
    (helmSpecialLaplacian n).pinv.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_pinv_helmSpecialLaplacian n

/-- For every even `n ≥ 4`, the Moore–Penrose pseudoinverse `(helmSpecialLaplacian n).pinv` is
positive semidefinite. -/
theorem posSemidef_pinv_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacian n).pinv.PosSemidef := by
  have hMP :
      (helmSpecialLaplacian n).pinv * helmSpecialLaplacian n * (helmSpecialLaplacian n).pinvᴴ =
        (helmSpecialLaplacian n).pinv := by
    rw [(isHermitian_pinv_helmSpecialLaplacian n).eq, Matrix.pinv_mul_self_mul_pinv]
  simpa only [hMP] using
    (posSemidef_helmSpecialLaplacian hn heven).mul_mul_conjTranspose_same
      (helmSpecialLaplacian n).pinv

/-- Right all-ones kernel identity `(helmSpecialLaplacian n).pinv *ᵥ 1 = 0` for even `n ≥ 4`. -/
theorem pinv_helmSpecialLaplacian_mulVec_one {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmSpecialLaplacian n).pinv *ᵥ 1 = 0 := by
  rw [pinv_helmSpecialLaplacian_eq hn heven, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    helmCenteringProj_mulVec_one (by omega : 1 ≤ n), Matrix.mulVec_zero, smul_zero]

/-- Left all-ones kernel identity `1 ᵥ* (helmSpecialLaplacian n).pinv = 0` for even `n ≥ 4`. -/
theorem one_vecMul_pinv_helmSpecialLaplacian {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (1 : Fin (2 * n - 1) → ℝ) ᵥ* (helmSpecialLaplacian n).pinv = 0 := by
  rw [← Matrix.mulVec_transpose, (isSymm_pinv_helmSpecialLaplacian n).eq,
    pinv_helmSpecialLaplacian_mulVec_one hn heven]

private lemma helmCenteringProj_sandwich_apply {n : ℕ}
    (M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℝ) (hM : M.IsSymm)
    (i j : Fin (2 * n - 1)) :
    (helmCenteringProj n * M * helmCenteringProj n) i j =
      M i j - (1 / (2 * (n : ℝ) - 1)) * (∑ k, M j k) -
        (1 / (2 * (n : ℝ) - 1)) * (∑ k, M i k) +
        (1 / (2 * (n : ℝ) - 1)) ^ 2 * ∑ l, ∑ k, M l k := by
  set c : ℝ := 1 / (2 * (n : ℝ) - 1)
  have hleft : ∀ r s : Fin (2 * n - 1),
      (helmCenteringProj n * M) r s = M r s - c * ∑ k, M s k := fun r s ↦ by
    simp only [Matrix.mul_apply, helmCenteringProj_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, c]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ hM.apply s k
  simp only [Matrix.mul_apply, hleft, helmCenteringProj_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, c]
  have hsum :
      (∑ l : Fin (2 * n - 1), c * ∑ k : Fin (2 * n - 1), M l k) * c =
        c ^ 2 * ∑ l : Fin (2 * n - 1), ∑ k : Fin (2 * n - 1), M l k := by
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Entrywise Euclidean-distance recovery formula `(helmGraph n).distanceMatrix ℝ i j =
a i i + a j j - 2 * a i j` for `a = (helmSpecialLaplacian n).pinv` and every even `n ≥ 4`. -/
theorem distanceMatrix_helmGraph_apply_eq_pinv {n : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (i j : Fin (2 * n - 1)) :
    (helmGraph n).distanceMatrix ℝ i j =
      (helmSpecialLaplacian n).pinv i i + (helmSpecialLaplacian n).pinv j j -
        2 * (helmSpecialLaplacian n).pinv i j := by
  let D := (helmGraph n).distanceMatrix ℝ
  let A := (helmSpecialLaplacian n).pinv
  have hPDP := helmCenteringProj_mul_distanceMatrix_mul_helmCenteringProj hn heven
  have hij := (helmCenteringProj_sandwich_apply D ((helmGraph n).isSymm_distanceMatrix ℝ) i j).symm
  have hii := (helmCenteringProj_sandwich_apply D ((helmGraph n).isSymm_distanceMatrix ℝ) i i).symm
  have hjj := (helmCenteringProj_sandwich_apply D ((helmGraph n).isSymm_distanceMatrix ℝ) j j).symm
  rw [hPDP, Matrix.smul_apply, smul_eq_mul] at hij hii hjj
  have hdii : D i i = 0 := (helmGraph n).distanceMatrix_self ℝ i
  have hdjj : D j j = 0 := (helmGraph n).distanceMatrix_self ℝ j
  change D i j = A i i + A j j - 2 * A i j
  linarith

/-- Matrix recovery identity `(helmGraph n).distanceMatrix ℝ =
diagonal a.diag * J + J * diagonal a.diag - 2 • a` for `a = (helmSpecialLaplacian n).pinv` and
every even `n ≥ 4`. -/
theorem distanceMatrix_helmGraph_eq_pinv {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    (helmGraph n).distanceMatrix ℝ =
      Matrix.diagonal (helmSpecialLaplacian n).pinv.diag * (Matrix.of fun _ _ ↦ 1) +
        (Matrix.of fun _ _ ↦ 1) * Matrix.diagonal (helmSpecialLaplacian n).pinv.diag -
        (2 : ℝ) • (helmSpecialLaplacian n).pinv := by
  ext i j
  rw [distanceMatrix_helmGraph_apply_eq_pinv hn heven]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, sub_eq_add_neg]

end MoorePenrosePseudoinverse

end Papers.«arxiv_2012_12705»
