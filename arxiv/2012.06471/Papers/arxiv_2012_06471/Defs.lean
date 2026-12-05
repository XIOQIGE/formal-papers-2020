module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paria Abbasi, Andreas Klingler, Tim Netzer,
   "Approximate completely positive semidefinite factorizations and their ranks",
   arXiv:2012.06471, https://arxiv.org/abs/2012.06471, DOI:
   https://doi.org/10.1016/j.laa.2023.08.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Completely Positive Semidefinite Matrices and Basic Cone Structure

This module formalizes the foundational definitions and basic cone properties from Section 2
(*Notations and preliminaries*, lines 200–238) of Paria Abbasi, Andreas Klingler, and Tim Netzer,
*Approximate Completely Positive Semidefinite Rank* (`arXiv:2012.06471`,
`main.tex`):

1. **Euclidean Gram representations of PSD matrices**: `posSemidef_and_rank_le_iff_exists_gram`,
   `posSemidef_iff_exists_gram`, and `sInf_gram_dim_eq_rank`.
2. **Doubly nonnegative matrices (`IsDoublyNonneg`, `dnnCone`)**: positive semidefinite entrywise
   nonnegative matrices, acute-angle Gram characterization, and salience of `dnnCone`.
3. **Completely positive matrices (`IsCompletelyPos`, `completelyPosRank`)**: nonnegative vector
   Gram representations, transpose factorization `A = Vᵀ * V`, diagonal PSD trace characterization,
   and basic properties of `completelyPosRank`.
4. **Completely positive semidefinite matrices (`IsCompletelyPosSemidef`, `cpsdCone`)**: PSD matrix
   Gram representations, convex cone structure via block-diagonal direct sums, inclusions
   `IsCompletelyPos → IsCompletelyPosSemidef → IsDoublyNonneg`, and pointedness
   $\mathcal{CPSD}^n \cap -\mathcal{CPSD}^n = \{0\}$.

## Main declarations

- `Papers.arxiv_2012_06471.posSemidef_and_rank_le_iff_exists_gram`,
  `Papers.arxiv_2012_06471.posSemidef_iff_exists_gram`,
  `Papers.arxiv_2012_06471.sInf_gram_dim_eq_rank`.
- `Papers.arxiv_2012_06471.IsDoublyNonneg`, `Papers.arxiv_2012_06471.dnnCone`,
  `Papers.arxiv_2012_06471.isSalient_dnnCone`.
- `Papers.arxiv_2012_06471.IsCompletelyPos`, `Papers.arxiv_2012_06471.completelyPosRank`.
- `Papers.arxiv_2012_06471.IsCompletelyPosSemidef`, `Papers.arxiv_2012_06471.cpsdCone`,
  `Papers.arxiv_2012_06471.cpsdCone_subset_dnnCone`,
  `Papers.arxiv_2012_06471.cpsdCone_inter_neg_eq_singleton`.

## Source correspondence

`main.tex`, Section 2 (`\label{Sec:Not}`, lines 200–238):
- Lines 207–214: `posSemidef_iff_exists_gram`, `sInf_gram_dim_eq_rank`, `IsDoublyNonneg`,
  `dnnCone`, `IsCompletelyPos`, `completelyPosRank`.
- Lines 215–235 (Definition, Lemma, Eq. `(1)`): `IsCompletelyPosSemidef`, `cpsdCone`,
  `IsCompletelyPos.isCompletelyPosSemidef`, `IsCompletelyPosSemidef.isDoublyNonneg`,
  `cpsdCone_subset_dnnCone`, `cpsdCone_inter_neg_eq_singleton`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06471

open Matrix ProperCone
open scoped Pointwise

/-! ### 1. Euclidean Gram representations of positive semidefinite matrices -/

section GramPsd

/-- A real `n × n` matrix `A` is positive semidefinite of rank at most `d` iff it admits a
Euclidean Gram representation `A i j = inner ℝ (v i) (v j)` in `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_and_rank_le_iff_exists_gram {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {d : ℕ} : A.PosSemidef ∧ A.rank ≤ d ↔
      ∃ v : n → EuclideanSpace ℝ (Fin d), ∀ i j, A i j = inner ℝ (v i) (v j) := by
  have hcard : d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
  rw [hcard, Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self, ← hcard]
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · subst hM; refine ⟨fun i ↦ WithLp.toLp 2 (fun k ↦ M k i), fun i j ↦ ?_⟩
    rw [Matrix.mul_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [conjTranspose_apply, star_trivial, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  · refine ⟨Matrix.of fun k i ↦ (v i).ofLp k, Matrix.ext fun i j ↦ ?_⟩
    rw [hv i j, Matrix.mul_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [conjTranspose_apply, of_apply, star_trivial, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _

/-- A real `n × n` matrix `A` on a finite index type `n` is positive semidefinite iff it admits a
Euclidean Gram representation `A i j = inner ℝ (v i) (v j)` in `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_iff_exists_gram {n : Type*} [Finite n] {A : Matrix n n ℝ} :
    A.PosSemidef ↔
      ∃ (d : ℕ) (v : n → EuclideanSpace ℝ (Fin d)), ∀ i j, A i j = inner ℝ (v i) (v j) := by
  cases nonempty_fintype n
  exact ⟨fun hA ↦ ⟨A.rank, posSemidef_and_rank_le_iff_exists_gram.mp ⟨hA, le_rfl⟩⟩,
    fun ⟨_, v, hv⟩ ↦ (posSemidef_and_rank_le_iff_exists_gram.mpr ⟨v, hv⟩).1⟩

/-- Any Euclidean Gram representation of `A` in `EuclideanSpace ℝ (Fin d)` gives `A.rank ≤ d`. -/
theorem rank_le_of_gram {n : Type*} [Fintype n] {A : Matrix n n ℝ} {d : ℕ}
    {v : n → EuclideanSpace ℝ (Fin d)} (hv : ∀ i j, A i j = inner ℝ (v i) (v j)) : A.rank ≤ d :=
  (posSemidef_and_rank_le_iff_exists_gram.mpr ⟨v, hv⟩).2

/-- Every real positive semidefinite `n × n` matrix `A` admits a Euclidean Gram representation in
`EuclideanSpace ℝ (Fin A.rank)`. -/
theorem exists_gram_rank {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ∃ v : n → EuclideanSpace ℝ (Fin A.rank), ∀ i j, A i j = inner ℝ (v i) (v j) :=
  posSemidef_and_rank_le_iff_exists_gram.mp ⟨hA, le_rfl⟩

/-- The minimal dimension `d : ℕ` of a Euclidean Gram representation of a positive semidefinite
matrix `A` equals `A.rank`. -/
theorem sInf_gram_dim_eq_rank {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    sInf {d : ℕ | ∃ v : n → EuclideanSpace ℝ (Fin d), ∀ i j, A i j = inner ℝ (v i) (v j)} =
      A.rank :=
  le_antisymm (Nat.sInf_le (exists_gram_rank hA))
    (le_csInf ⟨A.rank, exists_gram_rank hA⟩ fun _ ⟨_, hv⟩ ↦ rank_le_of_gram hv)

end GramPsd

/-! ### 2. Doubly nonnegative matrices and `dnnCone` -/

section DoublyNonneg
variable {n : Type*}

/-- A real square matrix `A` is *doubly nonnegative* if it is positive semidefinite and entrywise
nonnegative. -/
def IsDoublyNonneg (A : Matrix n n ℝ) : Prop := A.PosSemidef ∧ ∀ i j, 0 ≤ A i j

/-- Definitional expansion of `IsDoublyNonneg`. -/
lemma isDoublyNonneg_def (A : Matrix n n ℝ) :
    IsDoublyNonneg A ↔ A.PosSemidef ∧ ∀ i j, 0 ≤ A i j := .rfl

@[simp, grind =] lemma isDoublyNonneg_iff {A : Matrix n n ℝ} :
    IsDoublyNonneg A ↔ A.PosSemidef ∧ ∀ i j, 0 ≤ A i j := .rfl

/-- Every doubly nonnegative matrix is positive semidefinite. -/
theorem IsDoublyNonneg.posSemidef {A : Matrix n n ℝ} (hA : IsDoublyNonneg A) : A.PosSemidef :=
  hA.1

/-- Every entry of a doubly nonnegative matrix is nonnegative. -/
theorem IsDoublyNonneg.apply_nonneg {A : Matrix n n ℝ} (hA : IsDoublyNonneg A) (i j : n) :
    0 ≤ A i j := hA.2 i j

/-- Every doubly nonnegative matrix is Hermitian. -/
theorem IsDoublyNonneg.isHermitian {A : Matrix n n ℝ} (hA : IsDoublyNonneg A) : A.IsHermitian :=
  hA.1.isHermitian

/-- Every doubly nonnegative matrix is symmetric. -/
theorem IsDoublyNonneg.isSymm {A : Matrix n n ℝ} (hA : IsDoublyNonneg A) : A.IsSymm :=
  isHermitian_iff_isSymm.mp hA.isHermitian

/-- The zero matrix is doubly nonnegative. -/
theorem IsDoublyNonneg.zero : IsDoublyNonneg (0 : Matrix n n ℝ) :=
  ⟨PosSemidef.zero, fun _ _ ↦ le_rfl⟩

/-- Doubly nonnegative matrices are closed under addition. -/
theorem IsDoublyNonneg.add {A B : Matrix n n ℝ}
    (hA : IsDoublyNonneg A) (hB : IsDoublyNonneg B) : IsDoublyNonneg (A + B) :=
  ⟨hA.posSemidef.add hB.posSemidef,
    fun i j ↦ add_nonneg (hA.apply_nonneg i j) (hB.apply_nonneg i j)⟩

/-- Doubly nonnegative matrices are closed under nonnegative scalar multiplication. -/
theorem IsDoublyNonneg.smul {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : IsDoublyNonneg A) :
    IsDoublyNonneg (c • A) :=
  ⟨hA.posSemidef.smul hc, fun i j ↦ mul_nonneg hc (hA.apply_nonneg i j)⟩

/-- Principal submatrices of a doubly nonnegative matrix are doubly nonnegative. -/
theorem IsDoublyNonneg.submatrix {m : Type*} {A : Matrix n n ℝ} (hA : IsDoublyNonneg A)
    (e : m → n) : IsDoublyNonneg (A.submatrix e e) :=
  ⟨hA.posSemidef.submatrix e, fun i j ↦ hA.apply_nonneg (e i) (e j)⟩

/-- Acute-angle Euclidean Gram characterization of doubly nonnegative matrices. -/
theorem isDoublyNonneg_iff_exists_gram [Finite n] {A : Matrix n n ℝ} :
    IsDoublyNonneg A ↔ ∃ (d : ℕ) (v : n → EuclideanSpace ℝ (Fin d)),
      (∀ i j, 0 ≤ inner ℝ (v i) (v j)) ∧ ∀ i j, A i j = inner ℝ (v i) (v j) := by
  rw [isDoublyNonneg_iff, posSemidef_iff_exists_gram]
  exact ⟨fun ⟨⟨d, v, hv⟩, hnn⟩ ↦ ⟨d, v, fun i j ↦ hv i j ▸ hnn i j, hv⟩,
    fun ⟨d, v, hnn, hv⟩ ↦ ⟨⟨d, v, hv⟩, fun i j ↦ (hv i j).symm ▸ hnn i j⟩⟩

/-- The proper cone $\mathcal{DNN}^n$ of doubly nonnegative symmetric `n × n` real matrices in
`Matrix.SymmFrobenius n`. -/
noncomputable def dnnCone (n : Type*) [Fintype n] : ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {X | IsDoublyNonneg X.toMatrix}
  add_mem' {X Y} hX hY := by simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢; exact hX.add hY
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact IsDoublyNonneg.zero
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change IsDoublyNonneg ((c : ℝ) • X).toMatrix; rw [map_smul]; exact hX.smul c.2
  isClosed' := by
    have heq : {X : Matrix.SymmFrobenius n | IsDoublyNonneg X.toMatrix} =
        (psdCone n : Set (Matrix.SymmFrobenius n)) ∩
          ⋂ (i : n) (j : n), {X : Matrix.SymmFrobenius n | 0 ≤ X.toMatrix i j} := by
      ext X; simp [isDoublyNonneg_iff]
    rw [heq]; exact (psdCone n).isClosed.inter <| isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_Ici.preimage (Matrix.SymmFrobenius.continuous_toMatrix_apply i j)

/-- Definitional carrier equality for `dnnCone n`. -/
lemma dnnCone_def (n : Type*) [Fintype n] :
    (dnnCone n : Set (Matrix.SymmFrobenius n)) = {X | IsDoublyNonneg X.toMatrix} := by rfl

@[simp, grind =] lemma mem_dnnCone_iff {n : Type*} [Fintype n] {X : Matrix.SymmFrobenius n} :
    X ∈ dnnCone n ↔ IsDoublyNonneg X.toMatrix := .rfl

/-- Inclusion `dnnCone n ≤ ProperCone.psdCone n`. -/
theorem dnnCone_le_psdCone (n : Type*) [Fintype n] : dnnCone n ≤ psdCone n :=
  fun _ hX ↦ hX.posSemidef

/-- `dnnCone n` is salient (pointed). -/
theorem isSalient_dnnCone (n : Type*) [Fintype n] : (dnnCone n).IsSalient :=
  (isSalient_psdCone n).anti (dnnCone_le_psdCone n)

end DoublyNonneg

/-! ### 3. Completely positive matrices and `completelyPosRank` -/

section CompletelyPos
variable {n : Type*}

/-- A real `n × n` matrix `A` is *completely positive* if there exist `d ≥ 1` and entrywise
nonnegative vectors `v : n → Fin d → ℝ` such that `A i j = ∑ k, v i k * v j k` for all `i, j`. -/
def IsCompletelyPos (A : Matrix n n ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ v : n → Fin d → ℝ,
    (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k

/-- Definitional expansion of `IsCompletelyPos`. -/
lemma isCompletelyPos_def (A : Matrix n n ℝ) :
    IsCompletelyPos A ↔
      ∃ d : ℕ, 1 ≤ d ∧ ∃ v : n → Fin d → ℝ,
        (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k := .rfl

@[simp, grind =]
lemma isCompletelyPos_iff {A : Matrix n n ℝ} :
    IsCompletelyPos A ↔
      ∃ d : ℕ, 1 ≤ d ∧ ∃ v : n → Fin d → ℝ,
        (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k := .rfl

/-- The zero matrix is completely positive. -/
theorem IsCompletelyPos.zero : IsCompletelyPos (0 : Matrix n n ℝ) :=
  ⟨1, le_rfl, 0, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩

/-- Equivalence of `IsCompletelyPos` with existence of a nonnegative vector Gram representation
over any `d : ℕ` (including `d = 0`). -/
theorem isCompletelyPos_iff_exists_nat {A : Matrix n n ℝ} :
    IsCompletelyPos A ↔
      ∃ (d : ℕ) (v : n → Fin d → ℝ), (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k := by
  refine ⟨fun ⟨d, _, v, hv, hA⟩ ↦ ⟨d, v, hv, hA⟩, fun ⟨d, v, hv, hA⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hA0 : A = 0 := Matrix.ext fun i j ↦ by simp [hA i j]
    exact hA0 ▸ IsCompletelyPos.zero
  · exact ⟨d, hd, v, hv, hA⟩

/-- Matrix factorization characterization: `A` is completely positive iff `A = Vᵀ * V` for some
entrywise nonnegative `d × n` matrix `V` with `1 ≤ d`. -/
theorem isCompletelyPos_iff_exists_transpose_mul_self {A : Matrix n n ℝ} :
    IsCompletelyPos A ↔
      ∃ d : ℕ, 1 ≤ d ∧ ∃ V : Matrix (Fin d) n ℝ, (∀ k i, 0 ≤ V k i) ∧ A = Vᵀ * V := by
  rw [isCompletelyPos_iff]
  exact ⟨fun ⟨d, hd, v, hv, hA⟩ ↦ ⟨d, hd, Matrix.of fun k i ↦ v i k, fun k i ↦ hv i k,
      Matrix.ext fun i j ↦ by rw [hA i j, Matrix.mul_apply]; simp⟩,
    fun ⟨d, hd, V, hV, hA⟩ ↦ ⟨d, hd, fun i k ↦ V k i, fun i k ↦ hV k i,
      fun i j ↦ by rw [hA, Matrix.mul_apply]; simp⟩⟩

/-- Diagonal positive-semidefinite Gram characterization of completely positive matrices. -/
theorem isCompletelyPos_iff_exists_diagonal_trace {A : Matrix n n ℝ} :
    IsCompletelyPos A ↔ ∃ d : ℕ, 1 ≤ d ∧ ∃ v : n → Fin d → ℝ,
      (∀ i, (Matrix.diagonal (v i)).PosSemidef) ∧
        ∀ i j, A i j = (Matrix.diagonal (v i) * Matrix.diagonal (v j)).trace := by
  rw [isCompletelyPos_iff]
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦ ?_
  simp only [posSemidef_diagonal_iff, diagonal_mul_diagonal, trace_diagonal]

/-- Every completely positive matrix is symmetric. -/
theorem IsCompletelyPos.isSymm {A : Matrix n n ℝ} (hA : IsCompletelyPos A) : A.IsSymm := by
  obtain ⟨_, _, v, _, hAv⟩ := hA; ext i j
  rw [transpose_apply, hAv j i, hAv i j]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Completely positive matrices are closed under nonnegative scalar multiplication. -/
theorem IsCompletelyPos.smul {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : IsCompletelyPos A) :
    IsCompletelyPos (c • A) := by
  obtain ⟨d, hd, v, hv, hAv⟩ := hA
  refine ⟨d, hd, fun i k ↦ √c * v i k, fun i k ↦ mul_nonneg (Real.sqrt_nonneg c) (hv i k),
    fun i j ↦ ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, hAv i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc c * (v i k * v j k) = (√c * √c) * (v i k * v j k) := by rw [Real.mul_self_sqrt hc]
    _ = (√c * v i k) * (√c * v j k) := by ring

/-- Completely positive matrices are closed under addition. -/
theorem IsCompletelyPos.add {A B : Matrix n n ℝ}
    (hA : IsCompletelyPos A) (hB : IsCompletelyPos B) : IsCompletelyPos (A + B) := by
  obtain ⟨d₁, hd₁, v₁, hv₁, hAv₁⟩ := hA
  obtain ⟨d₂, _, v₂, hv₂, hBv₂⟩ := hB
  let e : Fin d₁ ⊕ Fin d₂ ≃ Fin (d₁ + d₂) := finSumFinEquiv
  refine ⟨d₁ + d₂, Nat.le_add_right_of_le hd₁, fun i k ↦ Sum.elim (v₁ i) (v₂ i) (e.symm k),
    fun i k ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only
    rcases e.symm k with k₁ | k₂
    · exact hv₁ i k₁
    · exact hv₂ i k₂
  · rw [Matrix.add_apply, hAv₁ i j, hBv₂ i j, ← e.sum_comp]
    simp [Fintype.sum_sum_type]

/-- Every rank-one outer product `vecMulVec u u` of an entrywise nonnegative vector `u` is
completely positive. -/
theorem isCompletelyPos_vecMulVec_of_nonneg {u : n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    IsCompletelyPos (Matrix.vecMulVec u u) :=
  ⟨1, le_rfl, fun i _ ↦ u i, fun i _ ↦ hu i, fun i j ↦ by simp [vecMulVec_apply]⟩

/-- The *completely positive rank* (`cp-rank`) of `A : Matrix n n ℝ`. -/
noncomputable def completelyPosRank (A : Matrix n n ℝ) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧ ∃ v : n → Fin d → ℝ,
    (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k}

/-- Definitional equality for `completelyPosRank`. -/
lemma completelyPosRank_def (A : Matrix n n ℝ) :
    completelyPosRank A = sInf {d : ℕ | 1 ≤ d ∧ ∃ v : n → Fin d → ℝ,
      (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k} := by rfl

/-- For every completely positive matrix `A`, `1 ≤ completelyPosRank A`. -/
theorem IsCompletelyPos.one_le_completelyPosRank {A : Matrix n n ℝ} (hA : IsCompletelyPos A) :
    1 ≤ completelyPosRank A := by
  rw [completelyPosRank_def]
  exact (Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧ ∃ v : n → Fin d → ℝ,
    (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k}) hA).1

/-- Attainment of `completelyPosRank` on completely positive matrices. -/
theorem IsCompletelyPos.exists_completelyPosRank_repr {A : Matrix n n ℝ} (hA : IsCompletelyPos A) :
    ∃ v : n → Fin (completelyPosRank A) → ℝ,
      (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k :=
  (Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧ ∃ v : n → Fin d → ℝ,
    (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k}) hA).2

/-- Any nonnegative Gram representation of `A` of size `d ≥ 1` gives `completelyPosRank A ≤ d`. -/
theorem completelyPosRank_le_of_repr {A : Matrix n n ℝ} {d : ℕ} (hd : 1 ≤ d) {v : n → Fin d → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) (hA : ∀ i j, A i j = ∑ k, v i k * v j k) :
    completelyPosRank A ≤ d :=
  Nat.sInf_le ⟨hd, v, hv, hA⟩

/-- If `A = Vᵀ * V` for nonnegative `d × n` matrix `V` (`1 ≤ d`), `completelyPosRank A ≤ d`. -/
theorem completelyPosRank_le_of_transpose_mul {A : Matrix n n ℝ} {d : ℕ} (hd : 1 ≤ d)
    {V : Matrix (Fin d) n ℝ} (hV : ∀ k i, 0 ≤ V k i) (hA : A = Vᵀ * V) :
    completelyPosRank A ≤ d :=
  completelyPosRank_le_of_repr hd (fun i k ↦ hV k i) fun i j ↦ by rw [hA, Matrix.mul_apply]; simp

/-- If `A = B * Bᵀ` for nonnegative `n × d` matrix `B` (`1 ≤ d`), `completelyPosRank A ≤ d`. -/
theorem completelyPosRank_le_of_mul_transpose {A : Matrix n n ℝ} {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix n (Fin d) ℝ} (hB : ∀ i k, 0 ≤ B i k) (hA : A = B * Bᵀ) :
    completelyPosRank A ≤ d :=
  completelyPosRank_le_of_repr hd hB fun i j ↦ by rw [hA, Matrix.mul_apply]; simp

/-- For `A ≠ 0`, `completelyPosRank A` agrees with the unguarded infimum over all `d : ℕ`. -/
theorem completelyPosRank_eq_sInf_of_ne_zero {A : Matrix n n ℝ} (hA0 : A ≠ 0) :
    completelyPosRank A = sInf {d : ℕ | ∃ v : n → Fin d → ℝ,
      (∀ i k, 0 ≤ v i k) ∧ ∀ i j, A i j = ∑ k, v i k * v j k} := by
  rw [completelyPosRank_def]; congr 1; ext d
  refine ⟨fun h ↦ h.2, fun ⟨v, hv, hA⟩ ↦ ⟨?_, v, hv, hA⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact False.elim (hA0 (Matrix.ext fun i j ↦ by simp [hA i j]))
  · exact hd

/-- The completely positive rank of the zero matrix is `1`. -/
@[simp] theorem completelyPosRank_zero : completelyPosRank (0 : Matrix n n ℝ) = 1 :=
  le_antisymm (completelyPosRank_le_of_repr le_rfl (v := 0) (fun _ _ ↦ le_rfl) fun _ _ ↦ by simp)
    IsCompletelyPos.zero.one_le_completelyPosRank

end CompletelyPos

/-! ### 4. Completely positive semidefinite matrices and `cpsdCone` -/

section BlockTraceHelpers

private lemma sumElim_dotProduct_sumElim {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [CommSemiring R] (u₁ u₂ : m₁ → R) (v₁ v₂ : m₂ → R) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma reindex_mul_self {m k R : Type*} [Fintype m] [Fintype k] [Semiring R]
    (e : m ≃ k) (M₁ M₂ : Matrix m m R) : M₁.reindex e e * M₂.reindex e e = (M₁ * M₂).reindex e e :=
  by simp [reindex_apply, submatrix_mul_equiv]

private lemma trace_reindex {m k R : Type*} [Fintype m] [Fintype k] [AddCommMonoid R]
    (e : m ≃ k) (M : Matrix m m R) : (M.reindex e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, reindex_apply, submatrix_apply, ← e.sum_comp,
    Equiv.symm_apply_apply]

private lemma trace_fromBlocks_eq {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂] [AddCommMonoid R]
    (A : Matrix m₁ m₁ R) (B : Matrix m₁ m₂ R) (C : Matrix m₂ m₁ R) (D : Matrix m₂ m₂ R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma posSemidef_fromBlocks_zero {m₁ m₂ : Type*} [Finite m₁] [Finite m₂]
    {P : Matrix m₁ m₁ ℝ} {Q : Matrix m₂ m₂ ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P 0 0 Q).PosSemidef := by
  cases nonempty_fintype m₁; cases nonempty_fintype m₂
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext (i | i) (j | j)
    · simpa using hP.isHermitian.apply i j
    · simp
    · simp
    · simpa using hQ.isHermitian.apply i j
  · rw [star_trivial, show Matrix.fromBlocks P 0 0 Q *ᵥ x =
        Sum.elim (P *ᵥ (x ∘ Sum.inl)) (Q *ᵥ (x ∘ Sum.inr)) by
      rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec]; simp]
    nth_rw 1 [← Sum.elim_comp_inl_inr x]; rw [sumElim_dotProduct_sumElim]
    exact add_nonneg (by simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

end BlockTraceHelpers

section Cpsd
variable {n : Type*}

/-- A real `n × n` matrix `A` is *completely positive semidefinite* (`cpsd`) if there exist `d ≥ 1`
and positive semidefinite matrices `B : n → Matrix (Fin d) (Fin d) ℝ` such that
`A i j = (B i * B j).trace` for all `i, j`. -/
def IsCompletelyPosSemidef (A : Matrix n n ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
    (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace

/-- Definitional expansion of `IsCompletelyPosSemidef`. -/
lemma isCompletelyPosSemidef_def (A : Matrix n n ℝ) :
    IsCompletelyPosSemidef A ↔ ∃ d : ℕ, 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace := .rfl

@[simp, grind =] lemma isCompletelyPosSemidef_iff {A : Matrix n n ℝ} :
    IsCompletelyPosSemidef A ↔ ∃ d : ℕ, 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace := .rfl

/-- The zero matrix is completely positive semidefinite. -/
theorem IsCompletelyPosSemidef.zero : IsCompletelyPosSemidef (0 : Matrix n n ℝ) :=
  ⟨1, le_rfl, 0, fun _ ↦ PosSemidef.zero, fun _ _ ↦ by simp⟩

/-- Equivalence of `IsCompletelyPosSemidef` with existence of a positive semidefinite matrix
Gram representation over any `d : ℕ` (including `d = 0`). -/
theorem isCompletelyPosSemidef_iff_exists_nat {A : Matrix n n ℝ} :
    IsCompletelyPosSemidef A ↔ ∃ (d : ℕ) (B : n → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace := by
  refine ⟨fun ⟨d, _, B, hB, hA⟩ ↦ ⟨d, B, hB, hA⟩, fun ⟨d, B, hB, hA⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hA0 : A = 0 := Matrix.ext fun i j ↦ by simp [hA i j]
    exact hA0 ▸ IsCompletelyPosSemidef.zero
  · exact ⟨d, hd, B, hB, hA⟩

/-- Every completely positive semidefinite matrix is symmetric. -/
theorem IsCompletelyPosSemidef.isSymm {A : Matrix n n ℝ} (hA : IsCompletelyPosSemidef A) :
    A.IsSymm := by
  obtain ⟨_, _, B, _, hAB⟩ := hA; ext i j; rw [transpose_apply, hAB j i, hAB i j, trace_mul_comm]

/-- Completely positive semidefinite matrices are closed under nonnegative scalar multiplication. -/
theorem IsCompletelyPosSemidef.smul {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : IsCompletelyPosSemidef A) : IsCompletelyPosSemidef (c • A) := by
  obtain ⟨d, hd, B, hB, hAB⟩ := hA
  refine ⟨d, hd, fun i ↦ √c • B i, fun i ↦ (hB i).smul (Real.sqrt_nonneg c), fun i j ↦ ?_⟩
  dsimp only; rw [Matrix.smul_apply, smul_eq_mul, hAB i j, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt hc, trace_smul, smul_eq_mul]

/-- Completely positive semidefinite matrices are closed under addition, via block-diagonal direct
sums of positive semidefinite Gram factors. -/
theorem IsCompletelyPosSemidef.add {A₁ A₂ : Matrix n n ℝ}
    (h₁ : IsCompletelyPosSemidef A₁) (h₂ : IsCompletelyPosSemidef A₂) :
    IsCompletelyPosSemidef (A₁ + A₂) := by
  obtain ⟨d₁, hd₁, B₁, hB₁, htr₁⟩ := h₁; obtain ⟨d₂, _, B₂, hB₂, htr₂⟩ := h₂
  let e : Fin d₁ ⊕ Fin d₂ ≃ Fin (d₁ + d₂) := finSumFinEquiv
  refine ⟨d₁ + d₂, Nat.le_add_right_of_le hd₁,
    fun i ↦ (Matrix.fromBlocks (B₁ i) 0 0 (B₂ i)).reindex e e,
    fun i ↦ (posSemidef_fromBlocks_zero (hB₁ i) (hB₂ i)).submatrix e.symm, fun i j ↦ ?_⟩
  dsimp only; rw [Matrix.add_apply, htr₁ i j, htr₂ i j, reindex_mul_self, trace_reindex,
    fromBlocks_multiply, trace_fromBlocks_eq]; simp

/-- Every completely positive matrix is completely positive semidefinite. -/
theorem IsCompletelyPos.isCompletelyPosSemidef {A : Matrix n n ℝ} (hA : IsCompletelyPos A) :
    IsCompletelyPosSemidef A := by
  obtain ⟨d, hd, v, hv, hAv⟩ := isCompletelyPos_iff_exists_diagonal_trace.mp hA
  exact ⟨d, hd, fun i ↦ Matrix.diagonal (v i), hv, hAv⟩

/-- Every completely positive semidefinite matrix is doubly nonnegative. -/
theorem IsCompletelyPosSemidef.isDoublyNonneg {A : Matrix n n ℝ} (hA : IsCompletelyPosSemidef A) :
    IsDoublyNonneg A := by
  have hsymm : A.IsSymm := hA.isSymm
  obtain ⟨d, _, B, hB, hAB⟩ := hA
  refine ⟨⟨isHermitian_iff_isSymm.mpr hsymm, fun x ↦ ?_⟩,
    fun i j ↦ hAB i j ▸ (hB i).trace_mul_nonneg (hB j)⟩
  let S : Matrix (Fin d) (Fin d) ℝ := x.sum fun i xi ↦ xi • B i
  have hS_herm : S.IsHermitian := by
    ext p q; simp only [S, Finsupp.sum, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi : B i q p = B i p q := by simpa using (hB i).isHermitian.apply p q
    rw [hBi]
  have htr : x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) = (Sᴴ * S).trace := by
    rw [hS_herm.eq]; simp only [S, Finsupp.sum, star_trivial, hAB]
    rw [Finset.sum_mul, trace_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, trace_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]; ring
  rw [htr]; exact (posSemidef_conjTranspose_mul_self S).trace_nonneg

/-- Every completely positive matrix is doubly nonnegative. -/
theorem IsCompletelyPos.isDoublyNonneg {A : Matrix n n ℝ} (hA : IsCompletelyPos A) :
    IsDoublyNonneg A := hA.isCompletelyPosSemidef.isDoublyNonneg

/-- The pointed convex cone $\mathcal{CPSD}^n$ of completely positive semidefinite `n × n` real
symmetric matrices in `Matrix.SymmFrobenius n`. -/
def cpsdCone (n : Type*) : PointedCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {X | IsCompletelyPosSemidef X.toMatrix}
  add_mem' {X Y} hX hY := by simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢; exact hX.add hY
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact IsCompletelyPosSemidef.zero
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change IsCompletelyPosSemidef ((c : ℝ) • X).toMatrix; rw [map_smul]; exact hX.smul c.2

/-- Definitional carrier equality for `cpsdCone n`. -/
lemma cpsdCone_def (n : Type*) :
    (cpsdCone n : Set (Matrix.SymmFrobenius n)) = {X | IsCompletelyPosSemidef X.toMatrix} := by rfl

@[simp, grind =] lemma mem_cpsdCone_iff {n : Type*} {X : Matrix.SymmFrobenius n} :
    X ∈ cpsdCone n ↔ IsCompletelyPosSemidef X.toMatrix := .rfl

/-- `cpsdCone n` is convex over `ℝ`. -/
theorem convex_cpsdCone (n : Type*) : Convex ℝ (cpsdCone n : Set (Matrix.SymmFrobenius n)) :=
  (cpsdCone n).convex

/-- Inclusion $\mathcal{CPSD}^n \subseteq \mathcal{DNN}^n$ on `Matrix.SymmFrobenius n`. -/
theorem cpsdCone_subset_dnnCone (n : Type*) [Fintype n] :
    (cpsdCone n : Set (Matrix.SymmFrobenius n)) ⊆
      (dnnCone n : Set (Matrix.SymmFrobenius n)) := fun _ hX ↦ hX.isDoublyNonneg

/-- `cpsdCone n` is salient as a `ConvexCone`. -/
theorem salient_cpsdCone (n : Type*) [Finite n] :
    (cpsdCone n : ConvexCone ℝ (Matrix.SymmFrobenius n)).Salient := by
  cases nonempty_fintype n; intro X hX hne hnX
  exact hne ((isSalient_dnnCone n)
    (cpsdCone_subset_dnnCone n hX) (cpsdCone_subset_dnnCone n hnX))

/-- Pointedness $\mathcal{CPSD}^n \cap -\mathcal{CPSD}^n = \{0\}$ of `cpsdCone n`. -/
theorem cpsdCone_inter_neg_eq_singleton (n : Type*) [Finite n] :
    ((cpsdCone n : Set (Matrix.SymmFrobenius n)) ∩
      -(cpsdCone n : Set (Matrix.SymmFrobenius n))) = {0} := by
  cases nonempty_fintype n; rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨⟨(cpsdCone n).zero_mem, by simp [(cpsdCone n).zero_mem]⟩, fun X ⟨hX, hnX⟩ ↦ ?_⟩
  exact (isSalient_dnnCone n) (cpsdCone_subset_dnnCone n hX)
    (cpsdCone_subset_dnnCone n (Set.mem_neg.mp hnX))

end Cpsd

end Papers.arxiv_2012_06471
