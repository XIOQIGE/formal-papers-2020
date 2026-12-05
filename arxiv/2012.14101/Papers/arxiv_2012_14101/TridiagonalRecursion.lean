module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Understanding Partial
   PT symmetry as weighted composition conjugation in Reproducing Kernel Hilbert Space :An
   application to non-hermitian Bose-Hubbard type Hamiltonian in Fock space", arXiv:2012.14101,
   https://arxiv.org/abs/2012.14101, DOI: https://doi.org/10.1007/s10773-021-04946-2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Three-Term Recursion Polynomials and Eigenpairs of Tridiagonal Matrices

This module formalizes the spectral characterization of finite tridiagonal matrices with nonzero
superdiagonal entries via three-term recursion polynomials over an arbitrary field `K`:

1. **Three-term recursion polynomials**: `tridiagRecPoly` defines $P_n(\lambda)$ by
   $P_0(\lambda) = 1$, $P_1(\lambda) = d_0^{-1}(\lambda - b_0)$, and
   $P_{n+2}(\lambda) = d_{n+1}^{-1}((\lambda - b_{n+1}) P_{n+1}(\lambda) - c_n P_n(\lambda))$,
   together with unified $P_{-1} = 0$ step equations, point evaluations, exact degree `n`, leading
   coefficient $(\prod_{i < n} d_i)^{-1}$, and nonvanishing when `∀ i < n, d i ≠ 0`.
2. **Characteristic polynomial factorization and candidate eigenvectors**:
   `prod_mul_tridiagRecPoly_eq_charpoly` proves
   $(\prod_{i < l} d_i) P_l(\lambda) = \det(\lambda I - \mathcal{M})$ for
   $\mathcal{M} = \mathrm{tridiagonalMatrix}\ c\ b\ d\ l$, yielding root equivalence with the
   characteristic polynomial and defining `tridiagEigenvector` with first coordinate `1`.
3. **Eigenvector coordinate recursion, eigenvalue equivalence, and eigenspace structure**:
   `eq_eval_tridiagRecPoly_mul_of_mulVec_eq_smul` establishes $v_k = P_k(\mu) v_0$ for every
   eigenvector $v$, `eval_tridiagRecPoly_mul_eq_zero_of_mulVec_eq_smul` derives the boundary
   equation $P_l(\mu) v_0 = 0$, and `hasEigenvalue_tridiagonalMatrix_iff_isRoot`,
   `hasEigenvector_tridiagEigenvector_iff_isRoot`, and
   `eigenspace_tridiagonalMatrix_eq_span` characterize all eigenvalues, eigenvectors, and
   one-dimensional eigenspaces, accompanied by rational `3 × 3` non-vacuity and `d 0 ≠ 0`
   sharpness witnesses.

## Main declarations

* `tridiagRecPoly`, `tridiagRecPoly_succ`, `eval_tridiagRecPoly_succ`
* `tridiagRecPoly_eq_inv_prod_mul_charpoly`, `natDegree_tridiagRecPoly`,
  `leadingCoeff_tridiagRecPoly`, `tridiagRecPoly_ne_zero`
* `charmatrix_tridiagonalMatrix`, `prod_mul_tridiagRecPoly_eq_charpoly`,
  `isRoot_tridiagRecPoly_iff_isRoot_charpoly_of_lt`,
  `isRoot_tridiagRecPoly_iff_isRoot_charpoly`
* `tridiagEigenvector`, `tridiagEigenvector_zero`,
  `tridiagEigenvector_ne_zero`
* `mulVec_tridiagonalMatrix_apply`,
  `eq_eval_tridiagRecPoly_mul_of_mulVec_eq_smul`,
  `eq_smul_tridiagEigenvector_of_mulVec_eq_smul`,
  `apply_zero_ne_zero_of_mulVec_eq_smul`,
  `eval_tridiagRecPoly_mul_eq_zero_of_mulVec_eq_smul`,
  `mulVec_tridiagEigenvector_eq_smul_iff_isRoot`
* `hasEigenvalue_tridiagonalMatrix_iff_isRoot_of_lt`,
  `hasEigenvalue_tridiagonalMatrix_iff_isRoot`,
  `hasEigenvector_tridiagEigenvector_iff_isRoot_of_lt`,
  `hasEigenvector_tridiagEigenvector_iff_isRoot`,
  `eigenspace_tridiagonalMatrix_eq_span`,
  `finrank_eigenspace_tridiagonalMatrix_eq_one`
* `hasEigenvector_tridiagEigenvector_rat_three`,
  `exists_eigenvector_apply_zero_eq_zero_of_superdiag_zero`

## Source correspondence

* Section 3, Theorem 1 and its proof (`hilbert_romp.tex`,
  lines 169–230):
  - `\label{tri2}` and `\label{rec1}` (eqs. 15–16, lines 171–186) -> `tridiagRecPoly`,
    `tridiagRecPoly_succ`, `prod_mul_tridiagRecPoly_eq_charpoly`
  - Candidate eigenvector (eq. 17, lines 189–198) -> `tridiagEigenvector`,
    `hasEigenvector_tridiagEigenvector_iff_isRoot_of_lt`,
    `hasEigenvector_tridiagEigenvector_iff_isRoot`
  - Proof coordinate recurrence `\label{rec2}` and characteristic boundary equation (eqs. 18–20,
    lines 200–230) -> `eq_eval_tridiagRecPoly_mul_of_mulVec_eq_smul`,
    `eval_tridiagRecPoly_mul_eq_zero_of_mulVec_eq_smul`,
    `hasEigenvalue_tridiagonalMatrix_iff_isRoot_of_lt`,
    `hasEigenvalue_tridiagonalMatrix_iff_isRoot`,
    `eigenspace_tridiagonalMatrix_eq_span`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_14101

open Matrix Finset Polynomial

/-! ### 1. Three-term recursion polynomials -/

section RecPoly

variable {K : Type*} [Field K]

/-- Three-term recursion polynomial sequence $P_n(\lambda)$ associated with diagonal sequence `b`,
subdiagonal sequence `c`, and superdiagonal sequence `d`, defined by $P_0(\lambda) = 1$,
$P_1(\lambda) = d_0^{-1}(\lambda - b_0)$, and
$P_{n+2}(\lambda) = d_{n+1}^{-1}((\lambda - b_{n+1}) P_{n+1}(\lambda) - c_n P_n(\lambda))$. -/
noncomputable def tridiagRecPoly (b c d : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | 1 => C (d 0)⁻¹ * (X - C (b 0))
  | n + 2 =>
    C (d (n + 1))⁻¹ *
      ((X - C (b (n + 1))) * tridiagRecPoly b c d (n + 1) - C (c n) * tridiagRecPoly b c d n)

/-- Definitional pattern equation for `tridiagRecPoly`. -/
theorem tridiagRecPoly_def (b c d : ℕ → K) (n : ℕ) :
    tridiagRecPoly b c d n =
      match n with
      | 0 => 1
      | 1 => C (d 0)⁻¹ * (X - C (b 0))
      | m + 2 =>
        C (d (m + 1))⁻¹ *
          ((X - C (b (m + 1))) * tridiagRecPoly b c d (m + 1) -
            C (c m) * tridiagRecPoly b c d m) := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem tridiagRecPoly_zero (b c d : ℕ → K) : tridiagRecPoly b c d 0 = 1 := rfl

@[simp, grind =]
theorem tridiagRecPoly_one (b c d : ℕ → K) :
    tridiagRecPoly b c d 1 = C (d 0)⁻¹ * (X - C (b 0)) := rfl

@[simp, grind =]
theorem tridiagRecPoly_add_two (b c d : ℕ → K) (n : ℕ) :
    tridiagRecPoly b c d (n + 2) =
      C (d (n + 1))⁻¹ *
        ((X - C (b (n + 1))) * tridiagRecPoly b c d (n + 1) -
          C (c n) * tridiagRecPoly b c d n) := rfl

/-- Unified three-term step equation for `tridiagRecPoly` with boundary convention
$P_{-1} = 0$. -/
theorem tridiagRecPoly_succ (b c d : ℕ → K) (n : ℕ) :
    tridiagRecPoly b c d (n + 1) =
      C (d n)⁻¹ *
        ((X - C (b n)) * tridiagRecPoly b c d n -
          if n = 0 then 0 else C (c (n - 1)) * tridiagRecPoly b c d (n - 1)) := by
  cases n <;> simp

@[grind =]
theorem eval_tridiagRecPoly_zero (b c d : ℕ → K) (μ : K) :
    (tridiagRecPoly b c d 0).eval μ = 1 := by simp

@[grind =]
theorem eval_tridiagRecPoly_one (b c d : ℕ → K) (μ : K) :
    (tridiagRecPoly b c d 1).eval μ = (d 0)⁻¹ * (μ - b 0) := by simp

@[grind =]
theorem eval_tridiagRecPoly_add_two (b c d : ℕ → K) (n : ℕ) (μ : K) :
    (tridiagRecPoly b c d (n + 2)).eval μ =
      (d (n + 1))⁻¹ *
        ((μ - b (n + 1)) * (tridiagRecPoly b c d (n + 1)).eval μ -
          c n * (tridiagRecPoly b c d n).eval μ) := by simp

/-- Point evaluation of the unified three-term step relation for `tridiagRecPoly`. -/
theorem eval_tridiagRecPoly_succ (b c d : ℕ → K) (n : ℕ) (μ : K) :
    (tridiagRecPoly b c d (n + 1)).eval μ =
      (d n)⁻¹ *
        ((μ - b n) * (tridiagRecPoly b c d n).eval μ -
          if n = 0 then 0 else c (n - 1) * (tridiagRecPoly b c d (n - 1)).eval μ) := by
  cases n <;> simp

end RecPoly

/-! ### 2. Characteristic polynomial factorization, degree, and candidate eigenvector -/

section Charmatrix

variable {R : Type*} [CommRing R]

/-- The characteristic matrix $\lambda I - T$ of `Matrix.tridiagonalMatrix a b c n` is itself a
tridiagonal matrix over `R[X]` with subdiagonal `-C (a j)`, diagonal `X - C (b i)`, and
superdiagonal `-C (c i)`. -/
theorem charmatrix_tridiagonalMatrix (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c n).charmatrix =
      tridiagonalMatrix (fun j ↦ -C (a j)) (fun i ↦ X - C (b i)) (fun i ↦ -C (c i)) n := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hval : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    rw [charmatrix_apply_ne _ _ _ hij, tridiagonalMatrix_apply, tridiagonalMatrix_apply]
    split_ifs <;> simp_all

end Charmatrix

section CharpolyAndDegree

variable {K : Type*} [Field K]

/-- Exact factorization relating `tridiagRecPoly b c d l` to the characteristic polynomial
of `Matrix.tridiagonalMatrix c b d l` whenever `d i ≠ 0` for all `i < l`. -/
theorem prod_mul_tridiagRecPoly_eq_charpoly {b c d : ℕ → K} {l : ℕ}
    (hd : ∀ i < l, d i ≠ 0) :
    (∏ i ∈ Finset.range l, C (d i)) * tridiagRecPoly b c d l =
      (tridiagonalMatrix c b d l).charpoly := by
  symm
  rw [Matrix.charpoly, charmatrix_tridiagonalMatrix]
  refine det_tridiagonalMatrix_eq_of_threeTerm
    (u := fun k ↦ (∏ i ∈ Finset.range k, C (d i)) * tridiagRecPoly b c d k)
    ?_ ?_ fun k hk ↦ ?_
  · simp
  · intro hl
    have hd0 : d 0 ≠ 0 := hd 0 hl
    have hcancel : C (d 0) * C (d 0)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hd0, map_one]
    rw [Finset.prod_range_one, tridiagRecPoly_one, ← mul_assoc, hcancel, one_mul]
  · have hdk1 : d (k + 1) ≠ 0 := hd (k + 1) (by omega)
    have hcancel : C (d (k + 1)) * C (d (k + 1))⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hdk1, map_one]
    rw [Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k, tridiagRecPoly_add_two]
    calc
      ((∏ i ∈ Finset.range k, C (d i)) * C (d k) * C (d (k + 1))) *
          (C (d (k + 1))⁻¹ *
            ((X - C (b (k + 1))) * tridiagRecPoly b c d (k + 1) -
              C (c k) * tridiagRecPoly b c d k))
        = (∏ i ∈ Finset.range k, C (d i)) * C (d k) * (C (d (k + 1)) * C (d (k + 1))⁻¹) *
            ((X - C (b (k + 1))) * tridiagRecPoly b c d (k + 1) -
              C (c k) * tridiagRecPoly b c d k) := by ring
      _ = (X - C (b (k + 1))) *
            ((∏ i ∈ Finset.range k, C (d i)) * C (d k) * tridiagRecPoly b c d (k + 1)) -
            -C (c k) * -C (d k) *
              ((∏ i ∈ Finset.range k, C (d i)) * tridiagRecPoly b c d k) := by
        rw [hcancel]; ring

/-- Closed-form rescaled characteristic polynomial identity for `tridiagRecPoly b c d n`
when `d i ≠ 0` for all `i < n`. -/
theorem tridiagRecPoly_eq_inv_prod_mul_charpoly {b c d : ℕ → K} {n : ℕ}
    (hd : ∀ i < n, d i ≠ 0) :
    tridiagRecPoly b c d n =
      C (∏ i ∈ Finset.range n, d i)⁻¹ * (tridiagonalMatrix c b d n).charpoly := by
  have hprod : ∏ i ∈ Finset.range n, d i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ hd i (Finset.mem_range.mp hi)
  have hfac := prod_mul_tridiagRecPoly_eq_charpoly (b := b) (c := c) hd
  rw [← map_prod] at hfac
  rw [← hfac, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hprod, map_one, one_mul]

/-- When `d i ≠ 0` for all `i < n`, `tridiagRecPoly b c d n` has degree `n`. -/
theorem natDegree_tridiagRecPoly {b c d : ℕ → K} {n : ℕ} (hd : ∀ i < n, d i ≠ 0) :
    (tridiagRecPoly b c d n).natDegree = n := by
  have hprod : (∏ i ∈ Finset.range n, d i)⁻¹ ≠ 0 :=
    inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hd i (Finset.mem_range.mp hi))
  rw [tridiagRecPoly_eq_inv_prod_mul_charpoly hd, Polynomial.natDegree_C_mul hprod,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- When `d i ≠ 0` for all `i < n`, the leading coefficient of `tridiagRecPoly b c d n`
is `(∏ i ∈ Finset.range n, d i)⁻¹`. -/
theorem leadingCoeff_tridiagRecPoly {b c d : ℕ → K} {n : ℕ} (hd : ∀ i < n, d i ≠ 0) :
    (tridiagRecPoly b c d n).leadingCoeff = (∏ i ∈ Finset.range n, d i)⁻¹ := by
  rw [tridiagRecPoly_eq_inv_prod_mul_charpoly hd, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, (Matrix.charpoly_monic _).leadingCoeff, mul_one]

/-- When `d i ≠ 0` for all `i < n`, `tridiagRecPoly b c d n` is nonzero. -/
theorem tridiagRecPoly_ne_zero {b c d : ℕ → K} {n : ℕ} (hd : ∀ i < n, d i ≠ 0) :
    tridiagRecPoly b c d n ≠ 0 := by
  have hprod : (∏ i ∈ Finset.range n, d i)⁻¹ ≠ 0 :=
    inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hd i (Finset.mem_range.mp hi))
  rw [tridiagRecPoly_eq_inv_prod_mul_charpoly hd]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hprod) (Matrix.charpoly_monic _).ne_zero

/-- Root equivalence between `tridiagRecPoly b c d l` and the characteristic polynomial of
`Matrix.tridiagonalMatrix c b d l` under the sharp bound `∀ i < l, d i ≠ 0`. -/
theorem isRoot_tridiagRecPoly_iff_isRoot_charpoly_of_lt {b c d : ℕ → K} {l : ℕ} {μ : K}
    (hd : ∀ i < l, d i ≠ 0) :
    (tridiagRecPoly b c d l).IsRoot μ ↔ (tridiagonalMatrix c b d l).charpoly.IsRoot μ := by
  have hprod : (∏ i ∈ Finset.range l, d i)⁻¹ ≠ 0 :=
    inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hd i (Finset.mem_range.mp hi))
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, tridiagRecPoly_eq_inv_prod_mul_charpoly hd,
    Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, or_iff_right hprod]

/-- Root equivalence between `tridiagRecPoly b c d l` and the characteristic polynomial of
`Matrix.tridiagonalMatrix c b d l` when `∀ i, d i ≠ 0`. -/
theorem isRoot_tridiagRecPoly_iff_isRoot_charpoly {b c d : ℕ → K} {l : ℕ} {μ : K}
    (hd : ∀ i, d i ≠ 0) :
    (tridiagRecPoly b c d l).IsRoot μ ↔ (tridiagonalMatrix c b d l).charpoly.IsRoot μ :=
  isRoot_tridiagRecPoly_iff_isRoot_charpoly_of_lt fun i _ ↦ hd i

/-- Candidate eigenvector $(P_0(\mu), P_1(\mu), \dots, P_{l-1}(\mu)) \in K^l$ built by evaluating
`tridiagRecPoly b c d` at `μ`. -/
noncomputable def tridiagEigenvector (b c d : ℕ → K) (l : ℕ) (μ : K) : Fin l → K :=
  fun k ↦ (tridiagRecPoly b c d k).eval μ

/-- Definitional equation for `tridiagEigenvector`. -/
theorem tridiagEigenvector_def (b c d : ℕ → K) (l : ℕ) (μ : K) :
    tridiagEigenvector b c d l μ = fun k : Fin l ↦ (tridiagRecPoly b c d k).eval μ := rfl

@[simp, grind =]
theorem tridiagEigenvector_apply (b c d : ℕ → K) {l : ℕ} (μ : K) (k : Fin l) :
    tridiagEigenvector b c d l μ k = (tridiagRecPoly b c d k).eval μ := rfl

/-- The initial coordinate of `tridiagEigenvector` at `⟨0, hl⟩` is `1`. -/
theorem tridiagEigenvector_zero (b c d : ℕ → K) {l : ℕ} (hl : 0 < l) (μ : K) :
    tridiagEigenvector b c d l μ ⟨0, hl⟩ = 1 := by simp

/-- For positive dimension `0 < l`, `tridiagEigenvector b c d l μ` is nonzero. -/
theorem tridiagEigenvector_ne_zero {b c d : ℕ → K} {l : ℕ} (hl : 0 < l) (μ : K) :
    tridiagEigenvector b c d l μ ≠ 0 := by
  intro hzero
  have h0 : tridiagEigenvector b c d l μ ⟨0, hl⟩ = 0 := congr_fun hzero ⟨0, hl⟩
  rw [tridiagEigenvector_zero] at h0
  exact one_ne_zero h0

end CharpolyAndDegree

/-! ### 3. Coordinate recursion, eigenvalue equivalence, and eigenspace structure -/

section MulVecSemiring

variable {R : Type*} [Semiring R]

/-- Entrywise expansion of `(Matrix.tridiagonalMatrix a b c l).mulVec v` at row `i : Fin l` into
subdiagonal, diagonal, and superdiagonal contributions. -/
theorem mulVec_tridiagonalMatrix_apply (a b c : ℕ → R) {l : ℕ} (v : Fin l → R) (i : Fin l) :
    (tridiagonalMatrix a b c l).mulVec v i =
      (if hi0 : 0 < (i : ℕ) then a ((i : ℕ) - 1) * v ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        b i * v i +
        (if hi1 : (i : ℕ) + 1 < l then c i * v ⟨(i : ℕ) + 1, hi1⟩ else 0) := by
  rw [mulVec, dotProduct]
  have hterm : ∀ j : Fin l, tridiagonalMatrix a b c l i j * v j =
      (if (i : ℕ) = (j : ℕ) + 1 then a j * v j else 0) +
        (if j = i then b i * v j else 0) +
        (if (i : ℕ) + 1 = j then c i * v j else 0) := by
    intro j
    rw [tridiagonalMatrix_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : (i : ℕ) ≠ j := fun h ↦ hji (Fin.ext h.symm)
      split_ifs <;> first | (exfalso; omega) | simp_all
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsub :
      (∑ j : Fin l, if (i : ℕ) = (j : ℕ) + 1 then a j * v j else 0) =
        if hi0 : 0 < (i : ℕ) then a ((i : ℕ) - 1) * v ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
    split_ifs with hi0
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · have hidx : (i : ℕ) = (i : ℕ) - 1 + 1 := by omega
        simp [← hidx]
      · intro j _ hj
        have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hj (Fin.ext (by simp; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [hne]
  have hsup :
      (∑ j : Fin l, if (i : ℕ) + 1 = j then c i * v j else 0) =
        if hi1 : (i : ℕ) + 1 < l then c i * v ⟨(i : ℕ) + 1, hi1⟩ else 0 := by
    split_ifs with hi1
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi1⟩]
      · simp
      · intro j _ hj
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext (by simp [h]))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by have := j.isLt; omega
      simp [hne]
  rw [hsub, hsup]

end MulVecSemiring

section Eigenstructure

variable {K : Type*} [Field K]

private theorem mul_eval_tridiagRecPoly_succ {b c d : ℕ → K} {n : ℕ} (hd : d n ≠ 0) (μ : K) :
    d n * (tridiagRecPoly b c d (n + 1)).eval μ =
      (μ - b n) * (tridiagRecPoly b c d n).eval μ -
        if n = 0 then 0 else c (n - 1) * (tridiagRecPoly b c d (n - 1)).eval μ := by
  rw [eval_tridiagRecPoly_succ, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

/-- Exact row action of `Matrix.tridiagonalMatrix c b d l` on `tridiagEigenvector b c d l μ`
when `d k ≠ 0` for all `k < l`: rows `0, …, l - 2` equal `μ * P_i(μ)`, and the final row `l - 1`
differs from `μ * P_{l-1}(μ)` by `-d (l - 1) * P_l(μ)`. -/
theorem mulVec_tridiagEigenvector_apply {b c d : ℕ → K} {l : ℕ} (hd : ∀ k < l, d k ≠ 0)
    (μ : K) (i : Fin l) :
    (tridiagonalMatrix c b d l).mulVec (tridiagEigenvector b c d l μ) i =
      μ * tridiagEigenvector b c d l μ i -
        if (i : ℕ) + 1 = l then d (l - 1) * (tridiagRecPoly b c d l).eval μ else 0 := by
  rw [mulVec_tridiagonalMatrix_apply]
  have hstep := mul_eval_tridiagRecPoly_succ (b := b) (c := c) (hd i i.isLt) μ
  have hsub_eq :
      (if hi0 : 0 < (i : ℕ) then
          c ((i : ℕ) - 1) * tridiagEigenvector b c d l μ ⟨(i : ℕ) - 1, by omega⟩
        else 0) =
        if (i : ℕ) = 0 then 0
        else c ((i : ℕ) - 1) * (tridiagRecPoly b c d ((i : ℕ) - 1)).eval μ := by
    split_ifs with h1 h2
    · omega
    · simp
    · rfl
    · omega
  rw [hsub_eq, tridiagEigenvector_apply]
  by_cases hi1 : (i : ℕ) + 1 < l
  · have hnotlast : (i : ℕ) + 1 ≠ l := Nat.ne_of_lt hi1
    simp only [hi1, ↓reduceDIte, hnotlast, ↓reduceIte, tridiagEigenvector_apply, sub_zero]
    linear_combination hstep
  · have hlast : (i : ℕ) + 1 = l := by have := i.isLt; omega
    have hpred : (i : ℕ) = l - 1 := by omega
    simp only [hi1, ↓reduceDIte, add_zero]
    simp only [hlast, ↓reduceIte]
    rw [hlast] at hstep
    rw [← hpred]
    linear_combination hstep

/-- For `0 < l` and `d i ≠ 0` (`i < l`), `tridiagEigenvector b c d l μ` satisfies the
matrix eigenvalue equation for `Matrix.tridiagonalMatrix c b d l` if and only if `μ` is a root of
`tridiagRecPoly b c d l`. -/
theorem mulVec_tridiagEigenvector_eq_smul_iff_isRoot {b c d : ℕ → K} {l : ℕ} {μ : K}
    (hl : 0 < l) (hd : ∀ i < l, d i ≠ 0) :
    (tridiagonalMatrix c b d l).mulVec (tridiagEigenvector b c d l μ) =
      μ • tridiagEigenvector b c d l μ ↔ (tridiagRecPoly b c d l).IsRoot μ := by
  rw [Polynomial.IsRoot.def]
  constructor
  · intro hv
    let ilast : Fin l := ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩
    have hrow : (tridiagonalMatrix c b d l).mulVec (tridiagEigenvector b c d l μ) ilast =
        μ * tridiagEigenvector b c d l μ ilast := by
      simpa [Pi.smul_apply] using congr_fun hv ilast
    rw [mulVec_tridiagEigenvector_apply hd] at hrow
    have hlast : (ilast : ℕ) + 1 = l := Nat.sub_add_cancel hl
    simp only [hlast, ↓reduceIte, sub_eq_self] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (hd (l - 1) (Nat.sub_lt hl zero_lt_one))
  · intro hroot
    ext i
    rw [mulVec_tridiagEigenvector_apply hd, hroot, mul_zero, ite_self, sub_zero, Pi.smul_apply,
      smul_eq_mul]

/-- Coordinate recurrence for any vector `v : Fin l → K` satisfying
`(tridiagonalMatrix c b d l).mulVec v = μ • v`: when `d i ≠ 0` for all `i + 1 < l` and `0 < l`,
every coordinate satisfies `v k = (tridiagRecPoly b c d k).eval μ * v ⟨0, hl⟩`. -/
theorem eq_eval_tridiagRecPoly_mul_of_mulVec_eq_smul {b c d : ℕ → K} {l : ℕ} {μ : K}
    {v : Fin l → K} (hd : ∀ i, i + 1 < l → d i ≠ 0) (hl : 0 < l)
    (hv : (tridiagonalMatrix c b d l).mulVec v = μ • v) (k : Fin l) :
    v k = (tridiagRecPoly b c d k).eval μ * v ⟨0, hl⟩ := by
  suffices ∀ m (hm : m < l), v ⟨m, hm⟩ = (tridiagRecPoly b c d m).eval μ * v ⟨0, hl⟩ from
    this k.val k.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    cases m with
    | zero => simp
    | succ n =>
      have hn : n < l := Nat.lt_of_succ_lt hm
      have hrow : (tridiagonalMatrix c b d l).mulVec v ⟨n, hn⟩ = μ * v ⟨n, hn⟩ := by
        simpa [Pi.smul_apply] using congr_fun hv ⟨n, hn⟩
      rw [mulVec_tridiagonalMatrix_apply] at hrow
      simp only [hm, ↓reduceDIte] at hrow
      have hvn : v ⟨n, hn⟩ = (tridiagRecPoly b c d n).eval μ * v ⟨0, hl⟩ :=
        ih n (Nat.lt_succ_self n) hn
      have hprev :
          (if hi0 : 0 < n then c (n - 1) * v ⟨n - 1, by omega⟩ else 0) =
            (if n = 0 then 0 else c (n - 1) * (tridiagRecPoly b c d (n - 1)).eval μ) *
              v ⟨0, hl⟩ := by
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
          simp only [hpos, ↓reduceDIte, hn0, ↓reduceIte]
          rw [ih (n - 1) (by omega) (by omega), mul_assoc]
      rw [hprev, hvn] at hrow
      have hdn_mul :
          d n * v ⟨n + 1, hm⟩ =
            ((μ - b n) * (tridiagRecPoly b c d n).eval μ -
              if n = 0 then 0 else c (n - 1) * (tridiagRecPoly b c d (n - 1)).eval μ) *
              v ⟨0, hl⟩ := by
        linear_combination hrow
      have hdn : d n ≠ 0 := hd n hm
      rw [eval_tridiagRecPoly_succ, mul_assoc]
      calc
        v ⟨n + 1, hm⟩ = (d n)⁻¹ * (d n * v ⟨n + 1, hm⟩) := by
          rw [← mul_assoc, inv_mul_cancel₀ hdn, one_mul]
        _ = (d n)⁻¹ *
              (((μ - b n) * (tridiagRecPoly b c d n).eval μ -
                if n = 0 then 0 else c (n - 1) * (tridiagRecPoly b c d (n - 1)).eval μ) *
                v ⟨0, hl⟩) := by rw [hdn_mul]

/-- Vector form of `eq_eval_tridiagRecPoly_mul_of_mulVec_eq_smul`: any vector satisfying
`(tridiagonalMatrix c b d l).mulVec v = μ • v` is `v ⟨0, hl⟩` times
`tridiagEigenvector b c d l μ`. -/
theorem eq_smul_tridiagEigenvector_of_mulVec_eq_smul {b c d : ℕ → K} {l : ℕ} {μ : K}
    {v : Fin l → K} (hd : ∀ i, i + 1 < l → d i ≠ 0) (hl : 0 < l)
    (hv : (tridiagonalMatrix c b d l).mulVec v = μ • v) :
    v = v ⟨0, hl⟩ • tridiagEigenvector b c d l μ := by
  ext k
  rw [eq_eval_tridiagRecPoly_mul_of_mulVec_eq_smul hd hl hv k, Pi.smul_apply, smul_eq_mul,
    tridiagEigenvector_apply, mul_comm]

/-- Any nonzero vector `v` satisfying `(tridiagonalMatrix c b d l).mulVec v = μ • v` with
nonzero superdiagonal (`∀ i, i + 1 < l → d i ≠ 0`) has nonzero initial coordinate `v ⟨0, hl⟩ ≠ 0`.
-/
theorem apply_zero_ne_zero_of_mulVec_eq_smul {b c d : ℕ → K} {l : ℕ} {μ : K}
    {v : Fin l → K} (hd : ∀ i, i + 1 < l → d i ≠ 0) (hl : 0 < l)
    (hv : (tridiagonalMatrix c b d l).mulVec v = μ • v) (hv0 : v ≠ 0) :
    v ⟨0, hl⟩ ≠ 0 := by
  intro h0
  apply hv0
  rw [eq_smul_tridiagEigenvector_of_mulVec_eq_smul hd hl hv, h0, zero_smul]

/-- Characteristic boundary equation $P_l(\mu) v_0 = 0$ for any vector `v : Fin l → K` satisfying
`(tridiagonalMatrix c b d l).mulVec v = μ • v` when `0 < l` and `d i ≠ 0` for all `i < l`. -/
theorem eval_tridiagRecPoly_mul_eq_zero_of_mulVec_eq_smul {b c d : ℕ → K} {l : ℕ} {μ : K}
    {v : Fin l → K} (hd : ∀ i < l, d i ≠ 0) (hl : 0 < l)
    (hv : (tridiagonalMatrix c b d l).mulVec v = μ • v) :
    (tridiagRecPoly b c d l).eval μ * v ⟨0, hl⟩ = 0 := by
  have hv_eq := eq_smul_tridiagEigenvector_of_mulVec_eq_smul (fun i hi ↦ hd i (by omega)) hl hv
  let ilast : Fin l := ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩
  have hilast : (ilast : ℕ) + 1 = l := Nat.sub_add_cancel hl
  have hrow := congr_fun hv ilast
  rw [hv_eq] at hrow
  simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_tridiagEigenvector_apply hd,
    hilast, ↓reduceIte] at hrow
  have hprod : d (l - 1) * ((tridiagRecPoly b c d l).eval μ * v ⟨0, hl⟩) = 0 := by
    linear_combination -hrow
  exact (mul_eq_zero.mp hprod).resolve_left (hd (l - 1) (Nat.sub_lt hl zero_lt_one))

/-- Eigenvalue characterization for `Matrix.tridiagonalMatrix c b d l` under the sharp bound
`∀ i < l, d i ≠ 0`: `μ` is an eigenvalue of `Matrix.toLin' (tridiagonalMatrix c b d l)` if and
only if `μ` is a root of `tridiagRecPoly b c d l`. -/
theorem hasEigenvalue_tridiagonalMatrix_iff_isRoot_of_lt {b c d : ℕ → K} {l : ℕ} {μ : K}
    (hd : ∀ i < l, d i ≠ 0) :
    Module.End.HasEigenvalue (Matrix.toLin' (tridiagonalMatrix c b d l)) μ ↔
      (tridiagRecPoly b c d l).IsRoot μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    isRoot_tridiagRecPoly_iff_isRoot_charpoly_of_lt hd]

/-- Eigenvalue characterization for `Matrix.tridiagonalMatrix c b d l` when `∀ i, d i ≠ 0`:
`μ` is an eigenvalue of `Matrix.toLin' (tridiagonalMatrix c b d l)` if and only if `μ` is a root
of `tridiagRecPoly b c d l`. -/
theorem hasEigenvalue_tridiagonalMatrix_iff_isRoot {b c d : ℕ → K} {l : ℕ} {μ : K}
    (hd : ∀ i, d i ≠ 0) :
    Module.End.HasEigenvalue (Matrix.toLin' (tridiagonalMatrix c b d l)) μ ↔
      (tridiagRecPoly b c d l).IsRoot μ :=
  hasEigenvalue_tridiagonalMatrix_iff_isRoot_of_lt fun i _ ↦ hd i

/-- Eigenvector characterization for `tridiagEigenvector b c d l μ` under `0 < l` and the
sharp bound `∀ i < l, d i ≠ 0`. -/
theorem hasEigenvector_tridiagEigenvector_iff_isRoot_of_lt {b c d : ℕ → K} {l : ℕ} {μ : K}
    (hl : 0 < l) (hd : ∀ i < l, d i ≠ 0) :
    Module.End.HasEigenvector (Matrix.toLin' (tridiagonalMatrix c b d l)) μ
      (tridiagEigenvector b c d l μ) ↔ (tridiagRecPoly b c d l).IsRoot μ := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
    and_iff_left (tridiagEigenvector_ne_zero hl μ),
    mulVec_tridiagEigenvector_eq_smul_iff_isRoot hl hd]

/-- Eigenvector characterization for `tridiagEigenvector b c d l μ` under `0 < l` and
`∀ i, d i ≠ 0`. -/
theorem hasEigenvector_tridiagEigenvector_iff_isRoot {b c d : ℕ → K} {l : ℕ} {μ : K}
    (hl : 0 < l) (hd : ∀ i, d i ≠ 0) :
    Module.End.HasEigenvector (Matrix.toLin' (tridiagonalMatrix c b d l)) μ
      (tridiagEigenvector b c d l μ) ↔ (tridiagRecPoly b c d l).IsRoot μ :=
  hasEigenvector_tridiagEigenvector_iff_isRoot_of_lt hl fun i _ ↦ hd i

/-- When `0 < l`, `d i ≠ 0` for all `i < l`, and `μ` is a root of `tridiagRecPoly b c d l`,
the `μ`-eigenspace of `Matrix.toLin' (tridiagonalMatrix c b d l)` is spanned by
`tridiagEigenvector b c d l μ`. -/
theorem eigenspace_tridiagonalMatrix_eq_span {b c d : ℕ → K} {l : ℕ} {μ : K}
    (hl : 0 < l) (hd : ∀ i < l, d i ≠ 0) (hμ : (tridiagRecPoly b c d l).IsRoot μ) :
    Module.End.eigenspace (Matrix.toLin' (tridiagonalMatrix c b d l)) μ =
      Submodule.span K {tridiagEigenvector b c d l μ} := by
  refine le_antisymm ?_ ?_
  · intro v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    rw [Submodule.mem_span_singleton]
    exact ⟨v ⟨0, hl⟩, (eq_smul_tridiagEigenvector_of_mulVec_eq_smul
      (fun i hi ↦ hd i (by omega)) hl hv).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ((hasEigenvector_tridiagEigenvector_iff_isRoot_of_lt hl hd).mpr hμ).1

/-- Every eigenvalue of a positive-dimensional tridiagonal matrix with nonzero superdiagonal has
geometric multiplicity `1`. -/
theorem finrank_eigenspace_tridiagonalMatrix_eq_one {b c d : ℕ → K} {l : ℕ} {μ : K}
    (hl : 0 < l) (hd : ∀ i < l, d i ≠ 0) (hμ : (tridiagRecPoly b c d l).IsRoot μ) :
    Module.finrank K (Module.End.eigenspace (Matrix.toLin' (tridiagonalMatrix c b d l)) μ) = 1 := by
  rw [eigenspace_tridiagonalMatrix_eq_span hl hd hμ,
    finrank_span_singleton (tridiagEigenvector_ne_zero hl μ)]

end Eigenstructure

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `3 × 3` non-symmetric rational tridiagonal benchmark with diagonal `(3, 0, -3)`,
subdiagonal `(-2, -1)`, and superdiagonal `(2, 4, 1)`: `μ = 1` is a root of `tridiagRecPoly`, an
eigenvalue with eigenvector `(1, -1, 1/4)`, and spans a one-dimensional eigenspace. -/
theorem hasEigenvector_tridiagEigenvector_rat_three :
    let b : ℕ → ℚ := fun i ↦ 3 - 3 * (i : ℚ)
    let c : ℕ → ℚ := fun i ↦ -2 + (i : ℚ)
    let d : ℕ → ℚ := fun i ↦ if i = 0 then 2 else if i = 1 then 4 else 1
    (tridiagRecPoly b c d 3).IsRoot 1 ∧
      tridiagEigenvector b c d 3 1 = ![1, -1, (1 / 4 : ℚ)] ∧
      Module.End.HasEigenvector (Matrix.toLin' (tridiagonalMatrix c b d 3)) 1
        (tridiagEigenvector b c d 3 1) ∧
      Module.End.eigenspace (Matrix.toLin' (tridiagonalMatrix c b d 3)) 1 =
        Submodule.span ℚ {tridiagEigenvector b c d 3 1} := by
  intro b c d
  have hd : ∀ i : ℕ, d i ≠ 0 := by
    intro i; dsimp [d]; split_ifs <;> norm_num
  have hroot : (tridiagRecPoly b c d 3).IsRoot 1 := by
    rw [Polynomial.IsRoot.def]
    simp only [Nat.reduceAdd, eval_tridiagRecPoly_add_two, eval_tridiagRecPoly_one,
      eval_tridiagRecPoly_zero, b, c, d]
    norm_num
  have hvec : tridiagEigenvector b c d 3 1 = ![1, -1, (1 / 4 : ℚ)] := by
    ext k
    fin_cases k <;>
      simp [tridiagEigenvector_apply, b, c, d] <;>
      norm_num
  exact ⟨hroot, hvec,
    (hasEigenvector_tridiagEigenvector_iff_isRoot (by decide) hd).mpr hroot,
    eigenspace_tridiagonalMatrix_eq_span (by decide) (fun i _ ↦ hd i) hroot⟩

/-- Hypothesis-sharpness witness showing `d 0 ≠ 0` is essential: at `l = 2` with `d 0 = 0`,
`c 0 = 0`, `b 0 = 0`, and `b 1 = 1` over `ℚ`, `μ = 1` is an eigenvalue with eigenvector
`![0, 1]` whose initial coordinate vanishes, while `tridiagEigenvector` fails to be an
eigenvector for `μ = 1`. -/
theorem exists_eigenvector_apply_zero_eq_zero_of_superdiag_zero :
    let b : ℕ → ℚ := fun i ↦ if i = 0 then 0 else 1
    let c : ℕ → ℚ := fun _ ↦ 0
    let d : ℕ → ℚ := fun i ↦ if i = 0 then 0 else 1
    Module.End.HasEigenvector (Matrix.toLin' (tridiagonalMatrix c b d 2)) 1 ![0, 1] ∧
      (![0, 1] : Fin 2 → ℚ) ⟨0, by decide⟩ = 0 ∧
      ¬Module.End.HasEigenvector (Matrix.toLin' (tridiagonalMatrix c b d 2)) 1
        (tridiagEigenvector b c d 2 1) := by
  intro b c d
  refine ⟨?_, rfl, ?_⟩
  · rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;> simp [mulVec_tridiagonalMatrix_apply, b, c, d]
    · intro h0
      have h1 : (![0, 1] : Fin 2 → ℚ) 1 = 0 := congr_fun h0 1
      norm_num at h1
  · rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    rintro ⟨hmul, _⟩
    have h0 := congr_fun hmul 0
    simp [mulVec_tridiagonalMatrix_apply, b, c, d] at h0

end Witnesses

end Papers.arxiv_2012_14101
