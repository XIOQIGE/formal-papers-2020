module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Yang, "A Problem of Erd\"{o}s
   Concerning Lattice Cubes", arXiv:2011.15010, https://arxiv.org/abs/2011.15010. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Linarith

/-!
# Zero-One Matrix Minor Extremal Function and Middle Even Case

This module formalizes the $\{0,1\}$-matrix formulation of the Zarankiewicz-type problem studied in
Sections 3 and 3.1 of Chengcheng Yang's preprint *A Problem of Erd\"{o}s Concerning Lattice Cubes*
(`arXiv:2011.15010`): the extremal function $\alpha(k, n)$ counting the minimum number of $1$s in an
$n \times n$ $\{0,1\}$-matrix having no $k \times k$ all-zero submatrix, the base values
$\alpha(1, n) = n^2$ and $\alpha(n, n) = 1$, and the exact value $\alpha(k, 2k) = 3k + 1$ for
$k \ge 2$ (`alpha_even_mid`).

## Main declarations

* `Papers.arxiv_2011_15010.IsZeroOneMatrix`: $\{0, 1\}$-valued matrices on finite `Fin` grids.
* `Papers.arxiv_2011_15010.onesCount`: number of $1$-entries of a matrix.
* `Papers.arxiv_2011_15010.HasNoZeroMinor`: every $k \times k$ submatrix contains a nonzero
  entry, with equivalences `hasNoZeroMinor_iff_forall_emb` and
  `hasNoZeroMinor_iff_card_nonnull_cols`.
* `Papers.arxiv_2011_15010.RowColEquiv`: equivalence of matrices up to row and column
  permutations.
* `Papers.arxiv_2011_15010.alpha`: minimum number of $1$s $\alpha(k, n)$, with base values
  `alpha_one` and `alpha_self`.
* `Papers.arxiv_2011_15010.evenMidBlock`, `Papers.arxiv_2011_15010.evenMidMatrix`,
  `Papers.arxiv_2011_15010.alpha_even_mid`: canonical construction and exact minimum $3k + 1$
  for $n = 2k$, $k \ge 2$.

## Source correspondence

* `part0.tex` (lines 1--42): Section 3 matrix formulation,
  definitions of $\alpha(k, n)$, and base cases `k = 1`, `k = n`.
* `part1.tex` (lines 1--173): Section 3.1,
  Theorem 3.2 value $\alpha(k, 2k) = 3k + 1$ for $k \ge 2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_15010

open scoped Finset Matrix

/-! ## Core Definitions and Equivalence API -/

section CoreDefinitions

/-- A matrix on `Fin m × Fin n` is a $\{0, 1\}$-matrix if every entry is `0` or `1`. -/
def IsZeroOneMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- Definitional unfolding of `IsZeroOneMatrix`. -/
lemma isZeroOneMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    IsZeroOneMatrix A = (∀ i j, A i j = 0 ∨ A i j = 1) := rfl

/-- Entrywise characterization of `IsZeroOneMatrix`. -/
@[simp, grind =]
lemma isZeroOneMatrix_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ} :
    IsZeroOneMatrix A ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := Iff.rfl

/-- Decidability of `IsZeroOneMatrix` on finite matrices over `ℕ`. -/
instance instDecidablePredIsZeroOneMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    Decidable (IsZeroOneMatrix A) :=
  @Fintype.decidableForallFintype _ _ (fun _ ↦ @Fintype.decidableForallFintype _ _ _ _) _

/-- The transpose of a $\{0, 1\}$-matrix is a $\{0, 1\}$-matrix. -/
lemma IsZeroOneMatrix.transpose {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : IsZeroOneMatrix Aᵀ :=
  fun i j ↦ hA j i

/-- Any submatrix of a $\{0, 1\}$-matrix is a $\{0, 1\}$-matrix. -/
lemma IsZeroOneMatrix.submatrix {l m n o : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (r : Fin l → Fin m) (c : Fin o → Fin n) :
    IsZeroOneMatrix (A.submatrix r c) :=
  fun i j ↦ hA (r i) (c j)

/-- A $\{0, 1\}$-matrix has nonzero entry iff the entry equals `1`. -/
lemma IsZeroOneMatrix.ne_zero_iff_eq_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (i : Fin m) (j : Fin n) : A i j ≠ 0 ↔ A i j = 1 := by
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- An entry of a $\{0, 1\}$-matrix is at most `1`. -/
lemma IsZeroOneMatrix.le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (i : Fin m) (j : Fin n) : A i j ≤ 1 := by
  rcases hA i j with h0 | h1 <;> omega

/-- Number of entries equal to `1` in an `m × n` matrix. -/
def onesCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : ℕ :=
  #(Finset.univ.filter (fun p : Fin m × Fin n ↦ A p.1 p.2 = 1))

/-- Definitional unfolding of `onesCount`. -/
lemma onesCount_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    onesCount A = #(Finset.univ.filter (fun p : Fin m × Fin n ↦ A p.1 p.2 = 1)) := rfl

/-- Sum of entries in row `i` of a matrix. -/
def rowSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin n, A i j

/-- Definitional unfolding of `rowSum`. -/
lemma rowSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    rowSum A i = ∑ j : Fin n, A i j := rfl

/-- Sum of entries in column `j` of a matrix. -/
def colSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) : ℕ :=
  ∑ i : Fin m, A i j

/-- Definitional unfolding of `colSum`. -/
lemma colSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    colSum A j = ∑ i : Fin m, A i j := rfl

/-- For a $\{0, 1\}$-matrix, `onesCount` equals the sum of all entries. -/
lemma onesCount_eq_sum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : onesCount A = ∑ i : Fin m, ∑ j : Fin n, A i j := by
  rw [onesCount_def, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a $\{0, 1\}$-matrix, `onesCount` equals the sum of row sums. -/
lemma onesCount_eq_sum_rowSum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : onesCount A = ∑ i : Fin m, rowSum A i :=
  onesCount_eq_sum hA

/-- For a $\{0, 1\}$-matrix, `onesCount` equals the sum of column sums. -/
lemma onesCount_eq_sum_colSum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : onesCount A = ∑ j : Fin n, colSum A j := by
  rw [onesCount_eq_sum hA]
  exact Finset.sum_comm

/-- Transpose preserves `onesCount`. -/
@[simp]
lemma onesCount_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    onesCount Aᵀ = onesCount A := by
  rw [onesCount_def, onesCount_def]
  refine Finset.card_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by simpa [Matrix.transpose_apply] using hp.2⟩
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by simpa [Matrix.transpose_apply] using hp.2⟩
  · intro p _; rfl
  · intro p _; rfl

/-- Permuting rows and columns preserves `onesCount`. -/
@[simp]
lemma onesCount_submatrix_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    onesCount (A.submatrix σ τ) = onesCount A := by
  rw [onesCount_def, onesCount_def]
  refine Finset.card_nbij' (fun p ↦ (σ p.1, τ p.2))
    (fun p ↦ (σ.symm p.1, τ.symm p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by simpa [Matrix.submatrix_apply] using hp.2⟩
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, by simpa [Matrix.submatrix_apply] using hp.2⟩
  · intro p _; simp
  · intro p _; simp

/-- Row sum of a $\{0, 1\}$-matrix equals the number of columns with a `1` in that row. -/
lemma rowSum_eq_card_filter {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (i : Fin m) :
    rowSum A i = #(Finset.univ.filter fun j : Fin n ↦ A i j = 1) := by
  rw [rowSum_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Column sum of a $\{0, 1\}$-matrix equals the number of rows with a `1` in that column. -/
lemma colSum_eq_card_filter {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (j : Fin n) :
    colSum A j = #(Finset.univ.filter fun i : Fin m ↦ A i j = 1) := by
  rw [colSum_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

@[simp]
lemma rowSum_submatrix_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (i : Fin m) :
    rowSum (A.submatrix σ τ) i = rowSum A (σ i) := by
  rw [rowSum_def, rowSum_def]
  exact Equiv.sum_comp τ (fun j ↦ A (σ i) j)

@[simp]
lemma colSum_submatrix_perm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    colSum (A.submatrix σ τ) j = colSum A (τ j) := by
  rw [colSum_def, colSum_def]
  exact Equiv.sum_comp σ (fun i ↦ A i (τ j))

/-- `HasNoZeroMinor k A` asserts that every `k × k` submatrix (combinatorial minor) of `A`
contains at least one nonzero entry. -/
def HasNoZeroMinor (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∀ R C : Finset (Fin n), #R = k → #C = k → ∃ i ∈ R, ∃ j ∈ C, A i j ≠ 0

/-- Definitional unfolding of `HasNoZeroMinor`. -/
lemma hasNoZeroMinor_def (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    HasNoZeroMinor k A =
      (∀ R C : Finset (Fin n), #R = k → #C = k → ∃ i ∈ R, ∃ j ∈ C, A i j ≠ 0) := rfl

/-- Characterization of `HasNoZeroMinor` via `Fin k ↪ Fin n` submatrix embeddings. -/
lemma hasNoZeroMinor_iff_forall_emb (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    HasNoZeroMinor k A ↔ ∀ r c : Fin k ↪ Fin n, A.submatrix r c ≠ 0 := by
  constructor
  · intro h r c hzero
    let R := Finset.univ.image r
    let C := Finset.univ.image c
    have hR : #R = k := by
      rw [Finset.card_image_of_injective _ r.injective, Finset.card_fin]
    have hC : #C = k := by
      rw [Finset.card_image_of_injective _ c.injective, Finset.card_fin]
    obtain ⟨i, hi, j, hj, hij⟩ := h R C hR hC
    rw [Finset.mem_image] at hi hj
    obtain ⟨a, _, rfl⟩ := hi
    obtain ⟨b, _, rfl⟩ := hj
    have hz : A.submatrix r c a b = 0 := congrFun (congrFun hzero a) b
    exact hij hz
  · intro h R C hR hC
    let r : Fin k ↪ Fin n := (Finset.orderEmbOfFin R hR).toEmbedding
    let c : Fin k ↪ Fin n := (Finset.orderEmbOfFin C hC).toEmbedding
    have hne := h r c
    by_contra! hall
    apply hne
    ext a b
    have ha : r a ∈ R := Finset.orderEmbOfFin_mem R hR a
    have hb : c b ∈ C := Finset.orderEmbOfFin_mem C hC b
    exact hall (r a) ha (c b) hb

/-- Transpose preserves `HasNoZeroMinor`. -/
lemma HasNoZeroMinor.transpose {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : HasNoZeroMinor k A) : HasNoZeroMinor k Aᵀ := by
  intro R C hR hC
  obtain ⟨j, hj, i, hi, hij⟩ := hA C R hC hR
  exact ⟨i, hi, j, hj, hij⟩

/-- Characterization of `HasNoZeroMinor` by non-null columns: for `1 ≤ k ≤ n`, every `k` rows
contain at least `n - k + 1` columns with a nonzero entry. -/
lemma hasNoZeroMinor_iff_card_nonnull_cols {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℕ) :
    HasNoZeroMinor k A ↔
      ∀ R : Finset (Fin n), #R = k →
        n - k + 1 ≤ #(Finset.univ.filter (fun j : Fin n ↦ ∃ i ∈ R, A i j ≠ 0)) := by
  constructor
  · intro hA R hR
    by_contra! hlt
    let N := Finset.univ.filter (fun j : Fin n ↦ ∃ i ∈ R, A i j ≠ 0)
    have hNle : #N ≤ n - k := Nat.lt_succ_iff.mp hlt
    have hNc : k ≤ #Nᶜ := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hNc
    obtain ⟨i, hi, j, hj, hij⟩ := hA R C hR hCcard
    have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, hij⟩
    have hjNc : j ∈ Nᶜ := hCsub hj
    exact (Finset.mem_compl.mp hjNc) hjN
  · intro h R C hR hC
    let N := Finset.univ.filter (fun j : Fin n ↦ ∃ i ∈ R, A i j ≠ 0)
    have hN : n - k + 1 ≤ #N := h R hR
    by_contra! hall
    have hdisj : Disjoint N C := by
      rw [Finset.disjoint_left]
      intro j hjN hjC
      rw [Finset.mem_filter] at hjN
      obtain ⟨_, i, hi, hij⟩ := hjN
      exact hij (hall i hi j hjC)
    have hle : #(N ∪ C) ≤ n := by
      simpa using Finset.card_le_univ (N ∪ C)
    rw [Finset.card_union_of_disjoint hdisj, hC] at hle
    omega

/-- In any $\{0, 1\}$-matrix, the number of columns containing a `1` in row set `R` is at most the
sum of row sums over `R`. -/
lemma card_nonnull_cols_le_sum_rowSum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) (R : Finset (Fin m)) :
    #(Finset.univ.filter (fun j : Fin n ↦ ∃ i ∈ R, A i j ≠ 0)) ≤ ∑ i ∈ R, rowSum A i := by
  let N := Finset.univ.filter (fun j : Fin n ↦ ∃ i ∈ R, A i j ≠ 0)
  have hsub : N ⊆ R.biUnion (fun i ↦ Finset.univ.filter (fun j : Fin n ↦ A i j = 1)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨_, i, hiR, hij⟩ := hj
    rw [Finset.mem_biUnion]
    exact ⟨i, hiR, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (h01.ne_zero_iff_eq_one i j).mp hij⟩⟩
  calc #N
      ≤ #(R.biUnion fun i ↦ Finset.univ.filter (fun j : Fin n ↦ A i j = 1)) :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ R, #(Finset.univ.filter fun j : Fin n ↦ A i j = 1) := Finset.card_biUnion_le
    _ = ∑ i ∈ R, rowSum A i :=
        Finset.sum_congr rfl fun i _ ↦ (rowSum_eq_card_filter h01 i).symm

/-- Two `n × n` matrices are row-and-column equivalent if one is obtained from the other by
permuting rows and columns. -/
def RowColEquiv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), B = A.submatrix σ τ

/-- Definitional unfolding of `RowColEquiv`. -/
lemma rowColEquiv_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℕ) :
    RowColEquiv A B = (∃ σ τ : Equiv.Perm (Fin n), B = A.submatrix σ τ) := rfl

/-- Reflexivity of row-and-column equivalence. -/
lemma RowColEquiv.refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : RowColEquiv A A :=
  ⟨Equiv.refl _, Equiv.refl _, rfl⟩

/-- Symmetry of row-and-column equivalence. -/
lemma RowColEquiv.symm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ} (h : RowColEquiv A B) :
    RowColEquiv B A := by
  rcases h with ⟨σ, τ, rfl⟩
  refine ⟨σ.symm, τ.symm, ?_⟩
  ext i j
  simp

/-- Transitivity of row-and-column equivalence. -/
lemma RowColEquiv.trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℕ}
    (h1 : RowColEquiv A B) (h2 : RowColEquiv B C) : RowColEquiv A C := by
  rcases h1 with ⟨σ₁, τ₁, rfl⟩
  rcases h2 with ⟨σ₂, τ₂, rfl⟩
  refine ⟨σ₂.trans σ₁, τ₂.trans τ₁, ?_⟩
  ext i j
  simp

/-- Row-and-column equivalence is preserved under matrix transposition. -/
lemma RowColEquiv.transpose {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : RowColEquiv A B) : RowColEquiv Aᵀ Bᵀ := by
  rcases h with ⟨σ, τ, rfl⟩
  exact ⟨τ, σ, rfl⟩

/-- Row-and-column equivalence preserves the $\{0, 1\}$-matrix property. -/
lemma RowColEquiv.isZeroOneMatrix {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : RowColEquiv A B) (hA : IsZeroOneMatrix A) : IsZeroOneMatrix B := by
  rcases h with ⟨σ, τ, rfl⟩
  exact hA.submatrix σ τ

/-- Row-and-column equivalent matrices have the same number of $1$-entries. -/
lemma RowColEquiv.onesCount {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : RowColEquiv A B) : onesCount B = onesCount A := by
  rcases h with ⟨σ, τ, rfl⟩
  exact onesCount_submatrix_perm A σ τ

/-- Row-and-column equivalence preserves `HasNoZeroMinor k`. -/
lemma RowColEquiv.hasNoZeroMinor {k n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : RowColEquiv A B) (hA : HasNoZeroMinor k A) : HasNoZeroMinor k B := by
  rcases h with ⟨σ, τ, rfl⟩
  intro R C hR hC
  let R' := R.image σ
  let C' := C.image τ
  have hR' : #R' = k := by
    rw [Finset.card_image_of_injective _ σ.injective, hR]
  have hC' : #C' = k := by
    rw [Finset.card_image_of_injective _ τ.injective, hC]
  obtain ⟨i', hi', j', hj', hij⟩ := hA R' C' hR' hC'
  rw [Finset.mem_image] at hi' hj'
  obtain ⟨i, hi, rfl⟩ := hi'
  obtain ⟨j, hj, rfl⟩ := hj'
  exact ⟨i, hi, j, hj, hij⟩

/-- Permuting rows and columns gives `HasNoZeroMinor k` iff the original matrix does. -/
lemma hasNoZeroMinor_submatrix_perm_iff {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (σ τ : Equiv.Perm (Fin n)) :
    HasNoZeroMinor k (A.submatrix σ τ) ↔ HasNoZeroMinor k A :=
  ⟨fun h ↦ (RowColEquiv.symm ⟨σ, τ, rfl⟩).hasNoZeroMinor h,
    fun h ↦ RowColEquiv.hasNoZeroMinor ⟨σ, τ, rfl⟩ h⟩

/-- The extremal number $\alpha(k, n)$: the minimum number of $1$s in an $n \times n$
$\{0, 1\}$-matrix having no $k \times k$ all-zero submatrix. Meaningful when `1 ≤ k ≤ n`. -/
noncomputable def alpha (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A : Matrix (Fin n) (Fin n) ℕ,
    IsZeroOneMatrix A ∧ HasNoZeroMinor k A ∧ onesCount A = m}

/-- Definitional unfolding of `alpha`. -/
lemma alpha_def (k n : ℕ) :
    alpha k n = sInf {m : ℕ | ∃ A : Matrix (Fin n) (Fin n) ℕ,
      IsZeroOneMatrix A ∧ HasNoZeroMinor k A ∧ onesCount A = m} := rfl

private lemma allOnes_isZeroOneMatrix (n : ℕ) :
    IsZeroOneMatrix (Matrix.of fun _ _ : Fin n ↦ (1 : ℕ)) :=
  fun _ _ ↦ Or.inr rfl

private lemma allOnes_onesCount (n : ℕ) :
    onesCount (Matrix.of fun _ _ : Fin n ↦ (1 : ℕ)) = n ^ 2 := by
  rw [onesCount_eq_sum (allOnes_isZeroOneMatrix n)]
  simp [sq]

private lemma allOnes_hasNoZeroMinor {k n : ℕ} (hk : 1 ≤ k) (_hkn : k ≤ n) :
    HasNoZeroMinor k (Matrix.of fun _ _ : Fin n ↦ (1 : ℕ)) := by
  intro R C hR hC
  have hRne : R.Nonempty := Finset.card_pos.mp (hR.symm ▸ hk)
  have hCne : C.Nonempty := Finset.card_pos.mp (hC.symm ▸ hk)
  obtain ⟨i, hi⟩ := hRne
  obtain ⟨j, hj⟩ := hCne
  exact ⟨i, hi, j, hj, by simp⟩

/-- When `1 ≤ k ≤ n`, there exists an `n × n` $\{0, 1\}$-matrix with no $k \times k$ zero minor
attaining `onesCount A = alpha k n`. -/
lemma exists_isZeroOneMatrix_onesCount_eq_alpha {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℕ,
      IsZeroOneMatrix A ∧ HasNoZeroMinor k A ∧ onesCount A = alpha k n := by
  let S : Set ℕ := {m : ℕ | ∃ A : Matrix (Fin n) (Fin n) ℕ,
    IsZeroOneMatrix A ∧ HasNoZeroMinor k A ∧ onesCount A = m}
  have hne : S.Nonempty :=
    ⟨n ^ 2, Matrix.of fun _ _ ↦ 1, allOnes_isZeroOneMatrix n,
      allOnes_hasNoZeroMinor hk hkn, allOnes_onesCount n⟩
  exact Nat.sInf_mem hne

/-- Any `n × n` $\{0, 1\}$-matrix with no $k \times k$ zero minor satisfies
`alpha k n ≤ onesCount A`. -/
lemma alpha_le_onesCount {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) : alpha k n ≤ onesCount A :=
  Nat.sInf_le ⟨A, h01, hA, rfl⟩

/-- Exact formula for $k = 1$: $\alpha(1, n) = n^2$ for all $n \ge 1$. -/
theorem alpha_one (n : ℕ) (hn : 1 ≤ n) : alpha 1 n = n ^ 2 := by
  apply le_antisymm
  · exact (alpha_le_onesCount (allOnes_isZeroOneMatrix n)
      (allOnes_hasNoZeroMinor le_rfl hn)).trans (allOnes_onesCount n).le
  · obtain ⟨A, h01, hA, hcnt⟩ := exists_isZeroOneMatrix_onesCount_eq_alpha le_rfl hn
    rw [← hcnt, onesCount_eq_sum h01]
    have hall : ∀ i j : Fin n, A i j = 1 := by
      intro i j
      obtain ⟨i', hi', j', hj', hij⟩ := hA {i} {j} rfl rfl
      rw [Finset.mem_singleton] at hi' hj'
      subst i' j'
      exact (h01.ne_zero_iff_eq_one i j).mp hij
    simp [hall, sq]

/-- Exact formula for $k = n$: $\alpha(n, n) = 1$ for all $n \ge 1$. -/
theorem alpha_self (n : ℕ) (hn : 1 ≤ n) : alpha n n = 1 := by
  let E : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
  have hE01 : IsZeroOneMatrix E := fun i j ↦ by
    dsimp [E]
    split_ifs <;> simp
  have hEcnt : onesCount E = 1 := by
    rw [onesCount_eq_sum hE01]
    let z : Fin n := ⟨0, hn⟩
    have hrow : ∀ i : Fin n, (∑ j : Fin n, E i j) = if i = z then 1 else 0 := by
      intro i
      by_cases hi : i = z
      · subst hi
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single z]
        · simp [E, z]
        · intro j _ hj
          have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [E, hj0]
        · simp
      · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [E, hi0]
    simp [hrow]
  have hEA : HasNoZeroMinor n E := by
    intro R C hR hC
    have hRu : R = Finset.univ := Finset.eq_univ_of_card R (by simpa using hR)
    have hCu : C = Finset.univ := Finset.eq_univ_of_card C (by simpa using hC)
    let z : Fin n := ⟨0, hn⟩
    exact ⟨z, hRu ▸ Finset.mem_univ z, z, hCu ▸ Finset.mem_univ z, by simp [E, z]⟩
  apply le_antisymm
  · exact (alpha_le_onesCount hE01 hEA).trans hEcnt.le
  · obtain ⟨A, h01, hA, hcnt⟩ := exists_isZeroOneMatrix_onesCount_eq_alpha hn le_rfl
    rw [← hcnt]
    obtain ⟨i, _, j, _, hij⟩ := hA Finset.univ Finset.univ (Finset.card_fin n) (Finset.card_fin n)
    have h1 : A i j = 1 := (h01.ne_zero_iff_eq_one i j).mp hij
    rw [onesCount_def]
    exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩

end CoreDefinitions

/-! ## Middle Even Case $n = 2k$, $k \ge 2$ -/

section EvenMiddleCase

/-- The `(k + 1) × (k + 1)` 2-regular irreducible block matrix from the middle even construction:
row `0` has `1`s at columns `0, 1`; row `k` has `1`s at columns `k - 1, k`; and each middle row
`1 ≤ i ≤ k - 1` has `1`s at columns `i - 1, i + 1`. -/
def evenMidBlock (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 ∨ j.1 = 1 then 1 else 0
    else if i.1 = k then
      if j.1 = k - 1 ∨ j.1 = k then 1 else 0
    else
      if j.1 + 1 = i.1 ∨ j.1 = i.1 + 1 then 1 else 0

lemma evenMidBlock_apply (k : ℕ) (i j : Fin (k + 1)) :
    evenMidBlock k i j =
      if i.1 = 0 then (if j.1 = 0 ∨ j.1 = 1 then 1 else 0)
      else if i.1 = k then (if j.1 = k - 1 ∨ j.1 = k then 1 else 0)
      else (if j.1 + 1 = i.1 ∨ j.1 = i.1 + 1 then 1 else 0) := rfl

/-- For every `k`, `evenMidBlock k` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_evenMidBlock (k : ℕ) : IsZeroOneMatrix (evenMidBlock k) := by
  intro i j
  rw [evenMidBlock_apply]
  split_ifs <;> simp

private lemma evenMidBlock_apply_zero_row {k : ℕ} (j : Fin (k + 1)) :
    evenMidBlock k ⟨0, Nat.succ_pos k⟩ j = if j.1 = 0 ∨ j.1 = 1 then 1 else 0 := by
  simp [evenMidBlock_apply]

private lemma evenMidBlock_apply_last_row {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    evenMidBlock k ⟨k, Nat.lt_succ_self k⟩ j = if j.1 = k - 1 ∨ j.1 = k then 1 else 0 := by
  have hne : k ≠ 0 := by omega
  simp [evenMidBlock_apply, hne]

private lemma evenMidBlock_apply_mid_row {k : ℕ} {i j : Fin (k + 1)} (hi0 : i.1 ≠ 0)
    (hik : i.1 ≠ k) :
    evenMidBlock k i j = if j.1 + 1 = i.1 ∨ j.1 = i.1 + 1 then 1 else 0 := by
  simp [evenMidBlock_apply, hi0, hik]

private lemma evenMidBlock_rowSum_eq_two {k : ℕ} (hk : 2 ≤ k) (i : Fin (k + 1)) :
    rowSum (evenMidBlock k) i = 2 := by
  rw [rowSum_def]
  by_cases hi0 : i.1 = 0
  · let c0 : Fin (k + 1) := ⟨0, by omega⟩
    let c1 : Fin (k + 1) := ⟨1, by omega⟩
    have hc01 : c0 ≠ c1 := by simp [c0, c1, Fin.ext_iff]
    rw [Finset.sum_eq_add c0 c1 hc01]
    · simp [evenMidBlock_apply, hi0, c0, c1]
    · intro j _ hj
      have hne0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
      have hne1 : j.1 ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
      simp [evenMidBlock_apply, hi0, hne0, hne1]
    · simp
    · simp
  · by_cases hik : i.1 = k
    · let c0 : Fin (k + 1) := ⟨k - 1, by omega⟩
      let c1 : Fin (k + 1) := ⟨k, by omega⟩
      have hc01 : c0 ≠ c1 := by
        simp only [c0, c1, ne_eq, Fin.ext_iff]
        omega
      have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      rw [hieq, Finset.sum_eq_add c0 c1 hc01]
      · simp [evenMidBlock_apply_last_row (by omega : 1 ≤ k), c0, c1]
      · intro j _ hj
        have hne0 : j.1 ≠ k - 1 := fun h ↦ hj.1 (Fin.ext h)
        have hne1 : j.1 ≠ k := fun h ↦ hj.2 (Fin.ext h)
        simp [evenMidBlock_apply_last_row (by omega : 1 ≤ k), hne0, hne1]
      · simp
      · simp
    · let c0 : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
      let c1 : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
      have hc01 : c0 ≠ c1 := by
        simp only [c0, c1, ne_eq, Fin.ext_iff]
        omega
      rw [Finset.sum_eq_add c0 c1 hc01]
      · have h1 : c0.1 + 1 = i.1 := by simp [c0]; omega
        have h2 : c1.1 = i.1 + 1 := by simp [c1]
        simp [evenMidBlock_apply_mid_row hi0 hik, h1, h2]
      · intro j _ hj
        have hne0 : j.1 + 1 ≠ i.1 := fun h ↦ hj.1 (Fin.ext (by simp [c0]; omega))
        have hne1 : j.1 ≠ i.1 + 1 := fun h ↦ hj.2 (Fin.ext h)
        simp [evenMidBlock_apply_mid_row hi0 hik, hne0, hne1]
      · simp
      · simp

/-- The canonical `(2 * k) × (2 * k)` extremal $\{0, 1\}$-matrix for $n = 2k$, $k \ge 2$:
first `k - 1` diagonal entries equal `1`, bottom-right `(k + 1) × (k + 1)` block is
`evenMidBlock k`, and all other entries equal `0`. -/
def evenMidMatrix (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℕ :=
  Matrix.of fun i j ↦
    if i.1 < k - 1 then
      if i.1 = j.1 then 1 else 0
    else if j.1 < k - 1 then
      0
    else
      if h3 : i.1 - (k - 1) < k + 1 ∧ j.1 - (k - 1) < k + 1 then
        evenMidBlock k ⟨i.1 - (k - 1), h3.1⟩ ⟨j.1 - (k - 1), h3.2⟩
      else 0

/-- For every `k`, `evenMidMatrix k` is a $\{0, 1\}$-matrix. -/
lemma isZeroOneMatrix_evenMidMatrix (k : ℕ) : IsZeroOneMatrix (evenMidMatrix k) := by
  intro i j
  dsimp [evenMidMatrix]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact isZeroOneMatrix_evenMidBlock k _ _
  · exact Or.inl rfl

/-- Entry formula for `evenMidMatrix k` in its first `k - 1` rows. -/
lemma evenMidMatrix_apply_top_left {k : ℕ} {i j : Fin (2 * k)} (hi : i.1 < k - 1) :
    evenMidMatrix k i j = if i.1 = j.1 then 1 else 0 := by
  dsimp [evenMidMatrix]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd hi h)

/-- Entries of `evenMidMatrix k` in rows `≥ k - 1` and columns `< k - 1` vanish. -/
lemma evenMidMatrix_apply_bot_left {k : ℕ} {i j : Fin (2 * k)} (hi : ¬ i.1 < k - 1)
    (hj : j.1 < k - 1) : evenMidMatrix k i j = 0 := by
  dsimp [evenMidMatrix]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]

/-- Entries of `evenMidMatrix k` in the bottom-right `(k + 1) × (k + 1)` block agree with
`evenMidBlock k`. -/
lemma evenMidMatrix_apply_bot_right {k : ℕ} (_hk : 1 ≤ k) {i j : Fin (2 * k)}
    (hi : ¬ i.1 < k - 1) (hj : ¬ j.1 < k - 1) :
    evenMidMatrix k i j = evenMidBlock k ⟨i.1 - (k - 1), by have := i.2; omega⟩
      ⟨j.1 - (k - 1), by have := j.2; omega⟩ := by
  have h3 : i.1 - (k - 1) < k + 1 ∧ j.1 - (k - 1) < k + 1 := by
    have := i.2; have := j.2; omega
  dsimp [evenMidMatrix]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
  exact dite_eq_left h3

/-- For `2 ≤ k`, `evenMidMatrix k` has `3 * k + 1` entries equal to `1`. -/
lemma onesCount_evenMidMatrix {k : ℕ} (hk : 2 ≤ k) : onesCount (evenMidMatrix k) = 3 * k + 1 := by
  rw [onesCount_eq_sum_rowSum (isZeroOneMatrix_evenMidMatrix k)]
  let e : Fin (2 * k) ≃ Fin (k - 1) ⊕ Fin (k + 1) :=
    { toFun := fun i ↦ if h : i.1 < k - 1 then Sum.inl ⟨i.1, h⟩
        else Sum.inr ⟨i.1 - (k - 1), by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl t => ⟨t.1, by omega⟩
        | Sum.inr u => ⟨k - 1 + u.1, by omega⟩
      left_inv := fun i ↦ by
        dsimp
        split_ifs with h
        · rfl
        · ext; simp; omega
      right_inv := fun s ↦ by
        rcases s with t | u
        · dsimp
          rw [dite_eq_left_iff.mpr (fun h ↦ absurd t.2 h)]
        · dsimp
          have hnot : ¬ (k - 1 + u.1 < k - 1) := by omega
          rw [dite_eq_right hnot]
          congr 1; ext; simp }
  rw [← Equiv.sum_comp e.symm (rowSum (evenMidMatrix k))]
  rw [Fintype.sum_sum_type]
  have hleft : ∀ t : Fin (k - 1), rowSum (evenMidMatrix k) (e.symm (Sum.inl t)) = 1 := by
    intro t
    rw [rowSum_def]
    let jt : Fin (2 * k) := ⟨t.1, by omega⟩
    rw [Finset.sum_eq_single jt]
    · dsimp [e, jt]
      rw [evenMidMatrix_apply_top_left t.2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro j _ hj
      have hne : t.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      dsimp [e]
      rw [evenMidMatrix_apply_top_left t.2, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    · simp
  have hright : ∀ u : Fin (k + 1), rowSum (evenMidMatrix k) (e.symm (Sum.inr u)) = 2 := by
    intro u
    rw [rowSum_def, ← Equiv.sum_comp e.symm]
    rw [Fintype.sum_sum_type]
    have hl : (∑ t : Fin (k - 1),
        evenMidMatrix k (e.symm (Sum.inr u)) (e.symm (Sum.inl t))) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      dsimp [e]
      exact evenMidMatrix_apply_bot_left (by change ¬ (k - 1 + u.1 < k - 1); omega) t.2
    have hr : (∑ v : Fin (k + 1), evenMidMatrix k (e.symm (Sum.inr u)) (e.symm (Sum.inr v))) =
        rowSum (evenMidBlock k) u := by
      rw [rowSum_def]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp [e]
      rw [evenMidMatrix_apply_bot_right (by omega)
        (by change ¬ (k - 1 + u.1 < k - 1); omega)
        (by change ¬ (k - 1 + v.1 < k - 1); omega)]
      congr 1 <;> ext <;> simp
    rw [hl, zero_add, hr, evenMidBlock_rowSum_eq_two hk u]
  simp [hleft, hright]
  omega

private lemma evenMidBlock_nonnull_cols_ge_add_one {k : ℕ} (hk : 2 ≤ k)
    {R : Finset (Fin (k + 1))} (hRpos : 1 ≤ #R) (hRle : #R ≤ k) :
    #R + 1 ≤ #(Finset.univ.filter (fun j : Fin (k + 1) ↦
      ∃ i ∈ R, evenMidBlock k i j ≠ 0)) := by
  let m := #R
  let f : Fin m ↪o Fin (k + 1) := Finset.orderEmbOfFin R rfl
  let z0 : Fin (k + 1) := ⟨0, by omega⟩
  let zk : Fin (k + 1) := ⟨k, by omega⟩
  let N := Finset.univ.filter (fun j : Fin (k + 1) ↦ ∃ i ∈ R, evenMidBlock k i j ≠ 0)
  have hmemN : ∀ i ∈ R, ∀ j : Fin (k + 1), evenMidBlock k i j = 1 → j ∈ N := by
    intro i hi j hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, by simp [hij]⟩
  have hfi : ∀ p : Fin m, f p ∈ R := fun p ↦ Finset.orderEmbOfFin_mem R rfl p
  by_cases h0 : z0 ∈ R
  · have hf0 : (f ⟨0, hRpos⟩).1 = 0 := by
      have hle : f ⟨0, hRpos⟩ ≤ z0 := by
        by_contra! hlt
        obtain ⟨q, hq⟩ : ∃ q : Fin m, f q = z0 := by
          have : z0 ∈ Set.range f := by
            rw [Finset.range_orderEmbOfFin]
            exact h0
          exact this
        have hq0 : q < ⟨0, hRpos⟩ := f.lt_iff_lt.mp (hq ▸ hlt)
        exact Nat.not_lt_zero _ hq0
      exact Nat.eq_zero_of_le_zero hle
    by_cases hkmem : zk ∈ R
    · have hm2 : 2 ≤ m := by
        have hsub : ({z0, zk} : Finset (Fin (k + 1))) ⊆ R := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hne : z0 ≠ zk := by simp [z0, zk, Fin.ext_iff]; omega
        calc 2 = #({z0, zk} : Finset (Fin (k + 1))) := (Finset.card_pair hne).symm
          _ ≤ #R := Finset.card_le_card hsub
      have hflast : (f ⟨m - 1, by omega⟩).1 = k := by
        have hge : zk ≤ f ⟨m - 1, by omega⟩ := by
          by_contra! hlt
          obtain ⟨q, hq⟩ : ∃ q : Fin m, f q = zk := by
            have : zk ∈ Set.range f := by
              rw [Finset.range_orderEmbOfFin]
              exact hkmem
            exact this
          have hq2 := f.lt_iff_lt.mp (hq ▸ hlt)
          change (m - 1) < q.1 at hq2
          omega
        exact le_antisymm (Nat.lt_succ_iff.mp (f ⟨m - 1, by omega⟩).2) hge
      let P : ℕ → Prop := fun p ↦ ∃ hp : p < m, p < (f ⟨p, hp⟩).1
      classical
      have hexP : ∃ p, P p := ⟨m - 1, by omega, by
        rw [hflast]
        omega⟩
      let j := Nat.find hexP
      obtain ⟨hjm, hjlt⟩ := Nat.find_spec hexP
      have hjge1 : 1 ≤ j := by
        by_contra! hj0
        have hjz : j = 0 := by omega
        have hP0 : P 0 := hjz ▸ ⟨hjm, hjlt⟩
        obtain ⟨_, h0lt⟩ := hP0
        have hfz : (f ⟨0, by omega⟩).1 = 0 := by
          have : (⟨0, by omega⟩ : Fin m) = ⟨0, hRpos⟩ := Fin.ext rfl
          rw [this, hf0]
        omega
      have hjle : j ≤ m - 1 := Nat.le_sub_one_of_lt hjm
      have hprefix : ∀ t (ht : t < j), (f ⟨t, by omega⟩).1 = t := by
        intro t ht
        have hnot : ¬ P t := Nat.find_min hexP ht
        have hle1 : (f ⟨t, by omega⟩).1 ≤ t := by
          by_contra! hgt
          exact hnot ⟨by omega, hgt⟩
        have hle2 : t ≤ (f ⟨t, by omega⟩).1 := by
          induction t with
          | zero => omega
          | succ t ih =>
            have h1 := ih (by omega)
            have h2 : (f ⟨t, by omega⟩).1 < (f ⟨t + 1, by omega⟩).1 :=
              f.strictMono (show (⟨t, by omega⟩ : Fin m) < ⟨t + 1, by omega⟩ from
                Nat.lt_succ_self t)
            omega
        omega
      let g : Fin (m + 1) → Fin (k + 1) := fun t ↦
        if _ht1 : t.1 < j then ⟨t.1, by omega⟩
        else if _ht2 : t.1 < m - 1 then ⟨(f ⟨t.1, by omega⟩).1 - 1, by omega⟩
        else if t.1 = m - 1 then ⟨k - 1, by omega⟩
        else ⟨k, by omega⟩
      have hg_mono : StrictMono g := by
        intro a b hab
        change (g a).1 < (g b).1
        have hfmono : ∀ {x y : ℕ} (hx : x < m) (hy : y < m), x < y →
            (f ⟨x, hx⟩).1 < (f ⟨y, hy⟩).1 := fun hx hy hxy ↦ f.strictMono hxy
        have hfb_le : ∀ {x : ℕ} (hx : x < m - 1), (f ⟨x, by omega⟩).1 < k := fun hx ↦ by
          have hlt := hfmono (by omega) (by omega : m - 1 < m) hx
          omega
        have hfa_ge : ∀ {x : ℕ} (_hx1 : j ≤ x) (hx2 : x < m), j < (f ⟨x, hx2⟩).1 := by
          intro x hx1 hx2
          rcases hx1.eq_or_lt with rfl | hlt
          · exact hjlt
          · exact lt_trans hjlt (hfmono hjm hx2 hlt)
        have hlt_ab : a.1 < b.1 := hab
        dsimp [g]
        split_ifs with ha1 hb1 ha2 hb2 ha3 hb3 <;> try omega
        · have := hfa_ge (by omega) (by omega : b.1 < m)
          change a.1 < (f ⟨b.1, by omega⟩).1 - 1
          omega
        · change a.1 < k - 1; omega
        · change a.1 < k; omega
        · have := hfmono (by omega : a.1 < m) (by omega : b.1 < m) hlt_ab
          have := hfa_ge (by omega) (by omega : a.1 < m)
          change (f ⟨a.1, by omega⟩).1 - 1 < (f ⟨b.1, by omega⟩).1 - 1
          omega
        · have := hfb_le (by omega : a.1 < m - 1)
          change (f ⟨a.1, by omega⟩).1 - 1 < k - 1
          omega
        · have := hfb_le (by omega : a.1 < m - 1)
          change (f ⟨a.1, by omega⟩).1 - 1 < k
          omega
        · change k - 1 < k; omega
      have hg_mem : ∀ t : Fin (m + 1), g t ∈ N := by
        intro t
        dsimp [g]
        split_ifs with ht1 ht2 ht3
        · by_cases ht0 : t.1 = 0
          · refine hmemN (f ⟨0, hRpos⟩) (hfi _) _ ?_
            have hf0eq : f ⟨0, hRpos⟩ = z0 := Fin.ext hf0
            rw [hf0eq, evenMidBlock_apply_zero_row]
            simp [ht0]
          · have htm1_lt : t.1 - 1 < j := by omega
            have hftm1 : (f ⟨t.1 - 1, by omega⟩).1 = t.1 - 1 := hprefix (t.1 - 1) htm1_lt
            refine hmemN (f ⟨t.1 - 1, by omega⟩) (hfi _) _ ?_
            by_cases ht_eq1 : t.1 = 1
            · have hf0eq : f ⟨t.1 - 1, by omega⟩ = z0 := Fin.ext (by
                change (f ⟨t.1 - 1, by omega⟩).1 = 0; omega)
              rw [hf0eq, evenMidBlock_apply_zero_row]
              simp [ht_eq1]
            · have hne0 : (f ⟨t.1 - 1, by omega⟩).1 ≠ 0 := by omega
              have hnek : (f ⟨t.1 - 1, by omega⟩).1 ≠ k := by omega
              rw [evenMidBlock_apply_mid_row hne0 hnek,
                ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr (by dsimp; omega)) h)]
        · have hft_pos : 0 < (f ⟨t.1, by omega⟩).1 := by
            have hf_lt : f ⟨0, hRpos⟩ < f ⟨t.1, by omega⟩ :=
              f.strictMono (Fin.mk_lt_mk.mpr (by omega))
            change (f ⟨0, hRpos⟩).1 < (f ⟨t.1, by omega⟩).1 at hf_lt
            omega
          have hft_ltk : (f ⟨t.1, by omega⟩).1 < k := by
            have hf_lt : f ⟨t.1, by omega⟩ < f ⟨m - 1, by omega⟩ :=
              f.strictMono (Fin.mk_lt_mk.mpr (by omega))
            change (f ⟨t.1, by omega⟩).1 < (f ⟨m - 1, by omega⟩).1 at hf_lt
            omega
          refine hmemN (f ⟨t.1, by omega⟩) (hfi _) _ ?_
          have hne0 : (f ⟨t.1, by omega⟩).1 ≠ 0 := by omega
          have hnek : (f ⟨t.1, by omega⟩).1 ≠ k := by omega
          rw [evenMidBlock_apply_mid_row hne0 hnek,
            ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl (by dsimp; omega)) h)]
        · refine hmemN (f ⟨m - 1, by omega⟩) (hfi _) _ ?_
          have hfeq : f ⟨m - 1, by omega⟩ = zk := Fin.ext hflast
          rw [hfeq, evenMidBlock_apply_last_row (by omega : 1 ≤ k)]
          simp
        · refine hmemN (f ⟨m - 1, by omega⟩) (hfi _) _ ?_
          have hfeq : f ⟨m - 1, by omega⟩ = zk := Fin.ext hflast
          rw [hfeq, evenMidBlock_apply_last_row (by omega : 1 ≤ k)]
          simp
      calc m + 1 = #(Finset.univ : Finset (Fin (m + 1))) := (Finset.card_fin (m + 1)).symm
        _ = #(Finset.univ.image g) := (Finset.card_image_of_injective _ hg_mono.injective).symm
        _ ≤ #N := Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ ↦ hg_mem t)
    · have hne_k : ∀ t : Fin m, (f t).1 ≠ k := by
        intro t ht
        apply hkmem
        have : f t = zk := Fin.ext ht
        rw [← this]
        exact hfi t
      let g : Fin (m + 1) → Fin (k + 1) := fun t ↦
        if _ht : t.1 = 0 then z0
        else ⟨(f ⟨t.1 - 1, by omega⟩).1 + 1, by
          have := hne_k ⟨t.1 - 1, by omega⟩
          have := (f ⟨t.1 - 1, by omega⟩).2
          omega⟩
      have hg_mono : StrictMono g := by
        intro a b hab
        change (g a).1 < (g b).1
        have hlt_ab : a.1 < b.1 := hab
        dsimp [g]
        split_ifs with ha hb
        · omega
        · change 0 < (f ⟨b.1 - 1, by omega⟩).1 + 1
          omega
        · exact absurd ha (by omega)
        · have hlt : (⟨a.1 - 1, by omega⟩ : Fin m) < ⟨b.1 - 1, by omega⟩ := by
            change a.1 - 1 < b.1 - 1; omega
          have hflt : (f ⟨a.1 - 1, by omega⟩).1 < (f ⟨b.1 - 1, by omega⟩).1 := f.strictMono hlt
          change (f ⟨a.1 - 1, by omega⟩).1 + 1 < (f ⟨b.1 - 1, by omega⟩).1 + 1
          omega
      have hg_mem : ∀ t : Fin (m + 1), g t ∈ N := by
        intro t
        dsimp [g]
        split_ifs with ht
        · refine hmemN (f ⟨0, hRpos⟩) (hfi _) z0 ?_
          have hf0eq : f ⟨0, hRpos⟩ = z0 := Fin.ext hf0
          rw [hf0eq, evenMidBlock_apply_zero_row]
          simp [z0]
        · by_cases ht1 : t.1 = 1
          · refine hmemN (f ⟨0, hRpos⟩) (hfi _) _ ?_
            have h0eq : (⟨t.1 - 1, by omega⟩ : Fin m) = ⟨0, hRpos⟩ := by
              ext; change t.1 - 1 = 0; omega
            have hft0 : (f ⟨t.1 - 1, by omega⟩).1 = 0 := by rw [h0eq, hf0]
            have hf0eq : f ⟨0, hRpos⟩ = z0 := Fin.ext hf0
            rw [hf0eq, evenMidBlock_apply_zero_row]
            simp [hft0]
          · refine hmemN (f ⟨t.1 - 1, by omega⟩) (hfi _) _ ?_
            have hpos : 0 < (f ⟨t.1 - 1, by omega⟩).1 := by
              have hlt : (⟨0, hRpos⟩ : Fin m) < ⟨t.1 - 1, by omega⟩ := by
                change 0 < t.1 - 1; omega
              have hf_lt := f.strictMono hlt
              change (f ⟨0, hRpos⟩).1 < (f ⟨t.1 - 1, by omega⟩).1 at hf_lt
              omega
            have hnek := hne_k ⟨t.1 - 1, by omega⟩
            rw [evenMidBlock_apply_mid_row (Nat.ne_of_gt hpos) hnek,
              ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h)]
      calc m + 1 = #(Finset.univ : Finset (Fin (m + 1))) := (Finset.card_fin (m + 1)).symm
        _ = #(Finset.univ.image g) := (Finset.card_image_of_injective _ hg_mono.injective).symm
        _ ≤ #N := Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ ↦ hg_mem t)
  · have hne_0 : ∀ t : Fin m, (f t).1 ≠ 0 := by
      intro t ht
      apply h0
      have : f t = z0 := Fin.ext ht
      rw [← this]
      exact hfi t
    by_cases hkmem : zk ∈ R
    · have hflast : (f ⟨m - 1, by omega⟩).1 = k := by
        have hge : zk ≤ f ⟨m - 1, by omega⟩ := by
          by_contra! hlt
          obtain ⟨q, hq⟩ : ∃ q : Fin m, f q = zk := by
            have : zk ∈ Set.range f := by
              rw [Finset.range_orderEmbOfFin]
              exact hkmem
            exact this
          have hq2 := f.lt_iff_lt.mp (hq ▸ hlt)
          change (m - 1) < q.1 at hq2
          omega
        exact le_antisymm (Nat.lt_succ_iff.mp (f ⟨m - 1, by omega⟩).2) hge
      let g : Fin (m + 1) → Fin (k + 1) := fun t ↦
        if ht : t.1 < m then ⟨(f ⟨t.1, ht⟩).1 - 1, by omega⟩
        else zk
      have hg_mono : StrictMono g := by
        intro a b hab
        change (g a).1 < (g b).1
        have hlt_ab : a.1 < b.1 := hab
        dsimp [g]
        split_ifs with ha hb
        · have hflt : (f ⟨a.1, ha⟩).1 < (f ⟨b.1, hb⟩).1 :=
            f.strictMono (show (⟨a.1, ha⟩ : Fin m) < ⟨b.1, hb⟩ from hlt_ab)
          have ha0 := hne_0 ⟨a.1, ha⟩
          change (f ⟨a.1, ha⟩).1 - 1 < (f ⟨b.1, hb⟩).1 - 1
          omega
        · have hle : (f ⟨a.1, ha⟩).1 ≤ k := Nat.lt_succ_iff.mp (f ⟨a.1, ha⟩).2
          have ha0 := hne_0 ⟨a.1, ha⟩
          change (f ⟨a.1, ha⟩).1 - 1 < k
          omega
        · exfalso; omega
        · exfalso; omega
      have hg_mem : ∀ t : Fin (m + 1), g t ∈ N := by
        intro t
        dsimp [g]
        split_ifs with ht
        · refine hmemN (f ⟨t.1, ht⟩) (hfi _) _ ?_
          have ht0 := hne_0 ⟨t.1, ht⟩
          by_cases htk : (f ⟨t.1, ht⟩).1 = k
          · have hfeq : f ⟨t.1, ht⟩ = zk := Fin.ext htk
            have hfeq' : (f ⟨t.1, ht⟩).1 = k := htk
            rw [show evenMidBlock k (f ⟨t.1, ht⟩) ⟨(f ⟨t.1, ht⟩).1 - 1, by omega⟩ =
              evenMidBlock k zk ⟨k - 1, by omega⟩ from
                congrArg₂ (evenMidBlock k) hfeq (Fin.ext (by simp [hfeq'])),
              evenMidBlock_apply_last_row (by omega : 1 ≤ k)]
            simp
          · rw [evenMidBlock_apply_mid_row ht0 htk,
              ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl (by dsimp; omega)) h)]
        · refine hmemN (f ⟨m - 1, by omega⟩) (hfi _) zk ?_
          have hfeq : f ⟨m - 1, by omega⟩ = zk := Fin.ext hflast
          rw [hfeq, evenMidBlock_apply_last_row (by omega : 1 ≤ k)]
          simp [zk]
      calc m + 1 = #(Finset.univ : Finset (Fin (m + 1))) := (Finset.card_fin (m + 1)).symm
        _ = #(Finset.univ.image g) := (Finset.card_image_of_injective _ hg_mono.injective).symm
        _ ≤ #N := Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ ↦ hg_mem t)
    · have hne_k : ∀ t : Fin m, (f t).1 ≠ k := by
        intro t ht
        apply hkmem
        have : f t = zk := Fin.ext ht
        rw [← this]
        exact hfi t
      let g : Fin (m + 1) → Fin (k + 1) := fun t ↦
        if ht : t.1 < m then ⟨(f ⟨t.1, ht⟩).1 - 1, by omega⟩
        else ⟨(f ⟨m - 1, by omega⟩).1 + 1, by
          have := hne_k ⟨m - 1, by omega⟩
          have := (f ⟨m - 1, by omega⟩).2
          omega⟩
      have hg_mono : StrictMono g := by
        intro a b hab
        change (g a).1 < (g b).1
        have hlt_ab : a.1 < b.1 := hab
        dsimp [g]
        split_ifs with ha hb
        · have hflt : (f ⟨a.1, ha⟩).1 < (f ⟨b.1, hb⟩).1 :=
            f.strictMono (show (⟨a.1, ha⟩ : Fin m) < ⟨b.1, hb⟩ from hlt_ab)
          have ha0 := hne_0 ⟨a.1, ha⟩
          change (f ⟨a.1, ha⟩).1 - 1 < (f ⟨b.1, hb⟩).1 - 1
          omega
        · have hle : (f ⟨a.1, ha⟩).1 ≤ (f ⟨m - 1, by omega⟩).1 := by
            by_cases heq : a.1 = m - 1
            · have : (⟨a.1, ha⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext heq
              rw [this]
            · exact (f.strictMono (show (⟨a.1, ha⟩ : Fin m) < ⟨m - 1, by omega⟩ by
                change a.1 < m - 1; omega)).le
          have ha0 := hne_0 ⟨a.1, ha⟩
          change (f ⟨a.1, ha⟩).1 - 1 < (f ⟨m - 1, by omega⟩).1 + 1
          omega
        · exfalso; omega
        · exfalso; omega
      have hg_mem : ∀ t : Fin (m + 1), g t ∈ N := by
        intro t
        dsimp [g]
        split_ifs with ht
        · refine hmemN (f ⟨t.1, ht⟩) (hfi _) _ ?_
          have ht0 := hne_0 ⟨t.1, ht⟩
          have htk := hne_k ⟨t.1, ht⟩
          rw [evenMidBlock_apply_mid_row ht0 htk,
            ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl (by dsimp; omega)) h)]
        · refine hmemN (f ⟨m - 1, by omega⟩) (hfi _) _ ?_
          have hm0 := hne_0 ⟨m - 1, by omega⟩
          have hmk := hne_k ⟨m - 1, by omega⟩
          rw [evenMidBlock_apply_mid_row hm0 hmk,
            ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h)]
      calc m + 1 = #(Finset.univ : Finset (Fin (m + 1))) := (Finset.card_fin (m + 1)).symm
        _ = #(Finset.univ.image g) := (Finset.card_image_of_injective _ hg_mono.injective).symm
        _ ≤ #N := Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ ↦ hg_mem t)

/-- `evenMidMatrix k` has no `k × k` all-zero submatrix for `k ≥ 2`. -/
lemma hasNoZeroMinor_evenMidMatrix {k : ℕ} (hk : 2 ≤ k) :
    HasNoZeroMinor k (evenMidMatrix k) := by
  rw [hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega)]
  intro R hR
  have hnk : 2 * k - k + 1 = k + 1 := by omega
  rw [hnk]
  let R1 := R.filter (fun i : Fin (2 * k) ↦ i.1 < k - 1)
  let R2 := R.filter (fun i : Fin (2 * k) ↦ k - 1 ≤ i.1)
  have hpart : #R1 + #R2 = #R := by
    simpa [R1, R2, not_lt] using Finset.card_filter_add_card_filter_not
      (fun i : Fin (2 * k) ↦ i.1 < k - 1) (s := R)
  have hR2pos : 1 ≤ #R2 := by
    have hR1le : #R1 ≤ k - 1 := by
      have hsub : R1 ⊆ Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < k - 1) :=
        fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      calc #R1 ≤ #(Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k - 1) :=
              Finset.card_le_card hsub
        _ ≤ k - 1 := by
          have : (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k - 1).image Fin.val ⊆
              Finset.range (k - 1) := by
            intro y hy
            rw [Finset.mem_image] at hy
            obtain ⟨i, hi, rfl⟩ := hy
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          calc #(Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k - 1)
              = #((Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k - 1).image Fin.val) :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ #(Finset.range (k - 1)) := Finset.card_le_card this
            _ = k - 1 := Finset.card_range (k - 1)
    omega
  have hR2le : #R2 ≤ k := by omega
  let R2' : Finset (Fin (k + 1)) :=
    R2.attach.image fun x ↦ ⟨x.1.1 - (k - 1), by
      have hx := (Finset.mem_filter.mp x.2).2
      have hx2 := x.1.2
      omega⟩
  have hR2'_card : #R2' = #R2 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      ext1; apply Fin.ext
      have hx := (Finset.mem_filter.mp x.2).2
      have hy := (Finset.mem_filter.mp y.2).2
      have hval := congrArg Fin.val hxy
      dsimp at hval
      omega
  let N := Finset.univ.filter (fun j : Fin (2 * k) ↦ ∃ i ∈ R, evenMidMatrix k i j ≠ 0)
  let N1 := R1
  let N2' := Finset.univ.filter (fun j : Fin (k + 1) ↦ ∃ i ∈ R2', evenMidBlock k i j ≠ 0)
  let N2 : Finset (Fin (2 * k)) :=
    N2'.attach.image fun y ↦ ⟨k - 1 + y.1.1, by have := y.1.2; omega⟩
  have hN1sub : N1 ⊆ N := by
    intro j hj
    have hjR := (Finset.mem_filter.mp hj).1
    have hjlt := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, j, hjR, ?_⟩
    rw [evenMidMatrix_apply_top_left hjlt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    omega
  have hN2sub : N2 ⊆ N := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨y, _, hyj⟩ := hj
    have hyN := (Finset.mem_filter.mp y.2).2
    obtain ⟨i', hi', hii'⟩ := hyN
    rw [Finset.mem_image] at hi'
    obtain ⟨x, _, rfl⟩ := hi'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, x.1, (Finset.mem_filter.mp x.2).1, ?_⟩
    subst hyj
    have hxge := (Finset.mem_filter.mp x.2).2
    rw [evenMidMatrix_apply_bot_right (by omega) (by omega) (by dsimp; omega)]
    convert hii' using 2
    ext; simp
  have hN2card : #N2 = #N2' := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro a b hab
      ext1; apply Fin.ext
      have hval := congrArg Fin.val hab
      dsimp at hval
      omega
  have hdisj : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hj1lt := (Finset.mem_filter.mp hj1).2
    rw [Finset.mem_image] at hj2
    obtain ⟨y, _, hyj⟩ := hj2
    have : j.1 = k - 1 + y.1.1 := congrArg Fin.val hyj.symm
    omega
  have hN2'ge := evenMidBlock_nonnull_cols_ge_add_one hk
    (show 1 ≤ #R2' by omega) (show #R2' ≤ k by omega)
  calc k + 1 = #R + 1 := by rw [hR]
    _ = #R1 + (#R2' + 1) := by omega
    _ ≤ #N1 + #N2' := Nat.add_le_add_left hN2'ge _
    _ = #(N1 ∪ N2) := by rw [Finset.card_union_of_disjoint hdisj, hN2card]
    _ ≤ #N := Finset.card_le_card (Finset.union_subset hN1sub hN2sub)

/-- Lower bound for $n = 2k$, $k \ge 2$: any `(2 * k) × (2 * k)` $\{0, 1\}$-matrix with no
`k × k` zero minor has at least `3 * k + 1` ones. -/
theorem three_mul_add_one_le_onesCount_of_hasNoZeroMinor_two_mul {k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A) :
    3 * k + 1 ≤ onesCount A := by
  let r : Fin (2 * k) → ℕ := rowSum A
  let σ : Equiv.Perm (Fin (2 * k)) := Tuple.sort r
  let r' : Fin (2 * k) → ℕ := r ∘ σ
  have hmono : Monotone r' := Tuple.monotone_sort r
  have hsum : onesCount A = ∑ i : Fin (2 * k), r' i := by
    rw [onesCount_eq_sum_rowSum h01]
    exact (Equiv.sum_comp σ r).symm
  have hrow_k : ∀ R : Finset (Fin (2 * k)), #R = k → k + 1 ≤ ∑ i ∈ R, r' i := by
    intro R hR
    let A' := A.submatrix σ (Equiv.refl (Fin (2 * k)))
    have h01' : IsZeroOneMatrix A' := h01.submatrix σ (Equiv.refl _)
    have hA' : HasNoZeroMinor k A' :=
      (hasNoZeroMinor_submatrix_perm_iff A σ (Equiv.refl _)).mpr hA
    have hnonnull :=
      (hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega) A').mp hA' R hR
    have hnk : 2 * k - k + 1 = k + 1 := by omega
    rw [hnk] at hnonnull
    have hle := card_nonnull_cols_le_sum_rowSum h01' R
    have hr'_eq : ∀ i : Fin (2 * k), rowSum A' i = r' i := fun i ↦
      rowSum_submatrix_perm A σ (Equiv.refl _) i
    simpa [hr'_eq] using hnonnull.trans hle
  let P : Finset (Fin (2 * k)) := Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < k - 1)
  let Q : Finset (Fin (2 * k)) := Finset.univ.filter (fun i : Fin (2 * k) ↦ k - 1 ≤ i.1)
  have hPcard : #P = k - 1 := by
    have hbij : P.image Fin.val = Finset.range (k - 1) := by
      ext y
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨i, hi, hy⟩ ↦ hy ▸ hi, fun hy ↦ ⟨⟨y, by omega⟩, hy, rfl⟩⟩
    rw [← Finset.card_image_of_injective P Fin.val_injective, hbij, Finset.card_range]
  have hQcard : #Q = k + 1 := by
    have hpart := Finset.card_filter_add_card_filter_not (fun i : Fin (2 * k) ↦ i.1 < k - 1)
      (s := (Finset.univ : Finset (Fin (2 * k))))
    have hQeq : Q = Finset.univ.filter (fun i : Fin (2 * k) ↦ ¬ (i.1 < k - 1)) := by
      ext i; simp [Q]
    rw [← hQeq] at hpart
    change #P + #Q = #(Finset.univ : Finset (Fin (2 * k))) at hpart
    rw [hPcard, Finset.card_fin] at hpart
    omega
  have hdisjPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    have h1 := (Finset.mem_filter.mp hiP).2
    have h2 := (Finset.mem_filter.mp hiQ).2
    omega
  have hunionPQ : P ∪ Q = Finset.univ := by
    ext i
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge i.1 (k - 1)
  have hsplit : onesCount A = ∑ i ∈ P, r' i + ∑ j ∈ Q, r' j := by
    rw [hsum, ← Finset.sum_union hdisjPQ, hunionPQ]
  let S := ∑ i ∈ P, r' i
  have hS_bound : ∀ j ∈ Q, k + 1 ≤ S + r' j := by
    intro j hjQ
    have hjnotP : j ∉ P := fun hjP ↦ Finset.disjoint_left.mp hdisjPQ hjP hjQ
    have hcard : #(insert j P) = k := by
      rw [Finset.card_insert_of_notMem hjnotP, hPcard]
      omega
    have hle := hrow_k (insert j P) hcard
    rw [Finset.sum_insert hjnotP] at hle
    omega
  by_cases hS_lt : S < k - 1
  · have hj3 : ∀ j ∈ Q, 3 ≤ r' j := fun j hjQ ↦ by
      have := hS_bound j hjQ
      omega
    have hQsum : 3 * (k + 1) ≤ ∑ j ∈ Q, r' j := by
      calc 3 * (k + 1) = ∑ _j ∈ Q, 3 := by simp [hQcard, mul_comm]
        _ ≤ ∑ j ∈ Q, r' j := Finset.sum_le_sum fun j hj ↦ hj3 j hj
    omega
  · by_cases hS_eq : S = k - 1
    · have hj2 : ∀ j ∈ Q, 2 ≤ r' j := fun j hjQ ↦ by
        have := hS_bound j hjQ
        omega
      have hQsum : 2 * (k + 1) ≤ ∑ j ∈ Q, r' j := by
        calc 2 * (k + 1) = ∑ _j ∈ Q, 2 := by simp [hQcard, mul_comm]
          _ ≤ ∑ j ∈ Q, r' j := Finset.sum_le_sum fun j hj ↦ hj2 j hj
      omega
    · have hS_gt : k ≤ S := by omega
      have hmaxP : ∃ i₀ ∈ P, 2 ≤ r' i₀ := by
        by_contra! hall
        have hS_le : S ≤ k - 1 := by
          calc S = ∑ i ∈ P, r' i := rfl
            _ ≤ ∑ _i ∈ P, 1 := Finset.sum_le_sum fun i hi ↦ Nat.lt_succ_iff.mp (hall i hi)
            _ = k - 1 := by simp [hPcard]
        omega
      obtain ⟨i₀, hi₀P, hi₀2⟩ := hmaxP
      have hj2 : ∀ j ∈ Q, 2 ≤ r' j := by
        intro j hjQ
        have hi₀lt : i₀ < j := Fin.mk_lt_mk.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hi₀P).2
          (Finset.mem_filter.mp hjQ).2)
        exact hi₀2.trans (hmono hi₀lt.le)
      have hQsum : 2 * (k + 1) ≤ ∑ j ∈ Q, r' j := by
        calc 2 * (k + 1) = ∑ _j ∈ Q, 2 := by simp [hQcard, mul_comm]
          _ ≤ ∑ j ∈ Q, r' j := Finset.sum_le_sum fun j hj ↦ hj2 j hj
      omega

/-- Exact value of $\alpha(k, 2k)$ for $k \ge 2$: $\alpha(k, 2k) = 3k + 1$. -/
theorem alpha_even_mid {k : ℕ} (hk : 2 ≤ k) : alpha k (2 * k) = 3 * k + 1 := by
  apply le_antisymm
  · exact (alpha_le_onesCount (isZeroOneMatrix_evenMidMatrix k)
      (hasNoZeroMinor_evenMidMatrix hk)).trans (onesCount_evenMidMatrix hk).le
  · obtain ⟨A, h01, hA, hcnt⟩ := exists_isZeroOneMatrix_onesCount_eq_alpha
      (by omega : 1 ≤ k) (by omega : k ≤ 2 * k)
    rw [← hcnt]
    exact three_mul_add_one_le_onesCount_of_hasNoZeroMinor_two_mul hk h01 hA

end EvenMiddleCase

end Papers.arxiv_2011_15010
