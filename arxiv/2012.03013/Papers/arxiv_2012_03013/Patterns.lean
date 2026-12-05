module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Pudlák, "On matrices potentially useful for tree codes", arXiv:2012.03013 (v1),
https://arxiv.org/abs/2012.03013v1. Original paper copyright (c) 2020 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Zero-Star Patterns, Admissibility, and Irreducible Decompositions

This module formalizes Section 2.1, Section 2.2 (triangular total nonsingularity), and the
pattern decomposition theory of Section 5 of Pavel Pudlák, *"On matrices potentially useful for
tree codes"* (`arXiv:2012.03013v1`), using canonical Mathlib matrices (`Matrix (Fin m) (Fin n) Bool`
with `false` representing `0` and `true` representing `*`).

## Main declarations

* `Papers.arxiv_2012_03013.Pattern`: `m × n` matrices over `Bool` (`false` = `0`, `true` = `*`).
* `Papers.arxiv_2012_03013.allStarPattern`, `Papers.arxiv_2012_03013.allZeroPattern`,
  `Papers.arxiv_2012_03013.triangularPattern`, `Papers.arxiv_2012_03013.lowerTriPattern`,
  `Papers.arxiv_2012_03013.minimalIrreduciblePattern`: canonical pattern families.
* `Papers.arxiv_2012_03013.IsConsistentWith`,
  `Papers.arxiv_2012_03013.isConsistentWith_triangularPattern_iff_isLowerTriangular`,
  `Papers.arxiv_2012_03013.consistentFinsetEquiv`: consistency of matrices with a pattern,
  equivalence with `Matrix.IsLowerTriangular` for `triangularPattern`, and explicit
  product-coordinate bijection on finite subsets containing `0`.
* `Papers.arxiv_2012_03013.IsLBPattern`, `Papers.arxiv_2012_03013.IsAdmissible`,
  `Papers.arxiv_2012_03013.IsTriangularTotallyNonsingular`,
  `Papers.arxiv_2012_03013.isTriangularTotallyNonsingular_iff_field`: left-bottom, admissible
  patterns, and triangular total nonsingularity.
* `Papers.arxiv_2012_03013.isAdmissible_submatrix_triangularPattern_iff`: characterization of
  admissible subpatterns of the triangular pattern `T_n`.
* `Papers.arxiv_2012_03013.exists_leading_admissible_and_zero_block_of_not_isAdmissible`: block
  decomposition of non-admissible square lb-patterns with `*` in the top-left corner.
* `Papers.arxiv_2012_03013.IsReducibleLiteral`, `Papers.arxiv_2012_03013.IsReducible`,
  `Papers.arxiv_2012_03013.IsIrreducible`, `Papers.arxiv_2012_03013.starSubpattern`,
  `Papers.arxiv_2012_03013.starSubpattern_minimalIrreduciblePattern`,
  `Papers.arxiv_2012_03013.det_starSubpattern_minimalIrreducible_ne_zero_iff`,
  `Papers.arxiv_2012_03013.isAdmissible_starSubpattern`,
  `Papers.arxiv_2012_03013.exists_irreducibleDecomposition`,
  `Papers.arxiv_2012_03013.det_eq_prod_of_isIrreducibleDecomposition`,
  `Papers.arxiv_2012_03013.det_ne_zero_iff_of_isIrreducibleDecomposition`,
  `Papers.arxiv_2012_03013.forall_admissible_det_ne_zero_iff_forall_irreducible`,
  `Papers.arxiv_2012_03013.isTriangularTotallyNonsingular_iff_forall_irreducible`: reducible and
  irreducible lb-patterns, the `P^*` shift operation, determinant factorization along irreducible
  blocks, and the irreducible characterization of triangular total nonsingularity.

## Source correspondence

Compiled source `matrices.tex` (`arXiv:2012.03013v1`):
* Section 2.1 (`L45-L72`): patterns, consistency, lb-patterns, admissibility, Fact 1 (`L51-L53`),
  and Fact 2 (, `L55-L69`).
* Section 2.2 (`L76-L80`): submatrices `M[P]` and `IsTriangularTotallyNonsingular`.
* Section 5 (`L266, L275-L290`): reducibility/irreducibility, `P^*`, minimal irreducible patterns,
  Fact 3 (, `L279-L282`), and irreducible reduction of total nonsingularity (`L290`).

## Formalization Notes

`IsReducibleLiteral` preserves the literal `1 ≤ k ≤ n` phrasing in `matrices.tex` (`L266`),
while `IsReducible` requires `1 ≤ k < n`; boundary counterexamples (`k = n` and `n = 1`) are
isolated in `Papers/arxiv_2012_03013/Errata.lean`.
-/

public section

namespace Papers.arxiv_2012_03013

/-- A `{0, *}`-pattern of dimensions `m × n`, represented as `Matrix (Fin m) (Fin n) Bool`
where `false` represents `0` and `true` represents `*`. -/
abbrev Pattern (m n : ℕ) : Type := Matrix (Fin m) (Fin n) Bool

/-- Contiguous principal subblock `M[rStart .. rStart + rLen - 1 | cStart .. cStart + cLen - 1]`. -/
abbrev principalBlock {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R)
    (rStart rLen cStart cLen : ℕ) (hr : rStart + rLen ≤ m) (hc : cStart + cLen ≤ n) :
    Matrix (Fin rLen) (Fin cLen) R :=
  M.submatrix
    (fun i ↦ ⟨rStart + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 rStart) hr⟩)
    (fun j ↦ ⟨cStart + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 cStart) hc⟩)

/-- The `m × n` all-star pattern whose entries are all `*` (`true`). -/
abbrev allStarPattern (m n : ℕ) : Pattern m n := Matrix.of fun _ _ ↦ true

/-- The `m × n` all-zero pattern whose entries are all `0` (`false`). -/
abbrev allZeroPattern (m n : ℕ) : Pattern m n := Matrix.of fun _ _ ↦ false

/-- The `m × n` lower-triangular pattern having `*` (`true`) at `(i, j)` iff `j ≤ i`. -/
abbrev lowerTriPattern (m n : ℕ) : Pattern m n :=
  Matrix.of fun i j ↦ decide (j.1 ≤ i.1)

/-- The `n × n` square triangular left-bottom pattern `T_n`. -/
abbrev triangularPattern (n : ℕ) : Pattern n n := lowerTriPattern n n

/-- Minimal irreducible `n × n` lb-pattern having `P_{i,j} = 0` iff `i + 1 < j`. -/
abbrev minimalIrreduciblePattern (n : ℕ) : Pattern n n :=
  Matrix.of fun i j ↦ decide (j.1 ≤ i.1 + 1)

/-- A matrix `M` is consistent with a pattern `P` if `M` vanishes wherever `P` has `0` (`false`). -/
def IsConsistentWith {m n : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin m) (Fin n) R) (P : Pattern m n) : Prop :=
  ∀ i j, P i j = false → M i j = 0

theorem isConsistentWith_def {m n : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin m) (Fin n) R) (P : Pattern m n) :
    IsConsistentWith M P ↔ ∀ i j, P i j = false → M i j = 0 :=
  Iff.rfl

@[simp]
theorem isConsistentWith_allStarPattern {m n : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin m) (Fin n) R) :
    IsConsistentWith M (allStarPattern m n) := by
  intro i j h
  simp at h

@[simp]
theorem isConsistentWith_allZeroPattern_iff {m n : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin m) (Fin n) R) :
    IsConsistentWith M (allZeroPattern m n) ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h i j _ ↦ by simp [h]⟩
  ext i j
  exact h i j rfl

theorem isConsistentWith_triangularPattern_iff {n : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) :
    IsConsistentWith M (triangularPattern n) ↔ ∀ i j : Fin n, i.1 < j.1 → M i j = 0 := by
  refine ⟨fun h i j hij ↦ h i j ?_, fun h i j hij ↦ h i j ?_⟩ <;>
    simpa using hij

/-- A square matrix is consistent with `triangularPattern n` iff it is lower triangular. -/
theorem isConsistentWith_triangularPattern_iff_isLowerTriangular {n : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) :
    IsConsistentWith M (triangularPattern n) ↔ M.IsLowerTriangular := by
  rw [isConsistentWith_triangularPattern_iff]
  exact ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩

theorem IsConsistentWith.submatrix {m n k l : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin m) (Fin n) R} {P : Pattern m n} (hM : IsConsistentWith M P)
    (r : Fin k → Fin m) (c : Fin l → Fin n) :
    IsConsistentWith (M.submatrix r c) (P.submatrix r c) :=
  fun i j hij ↦ hM (r i) (c j) hij

theorem IsConsistentWith.principalBlock {m n : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin m) (Fin n) R} {P : Pattern m n} (hM : IsConsistentWith M P)
    (rStart rLen cStart cLen : ℕ) (hr : rStart + rLen ≤ m) (hc : cStart + cLen ≤ n) :
    IsConsistentWith (principalBlock M rStart rLen cStart cLen hr hc)
      (principalBlock P rStart rLen cStart cLen hr hc) :=
  hM.submatrix _ _

/-- Coordinates `(i, j)` where pattern `P` carries `*` (`true`). -/
abbrev starPositions {m n : ℕ} (P : Pattern m n) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun x ↦ P x.1 x.2 = true

/-- Bijection between matrices over `S` consistent with pattern `P` and functions on
`starPositions P` taking values in `S`, provided `(0 : R) ∈ S`. -/
def consistentFinsetEquiv {m n : ℕ} {R : Type*} [Zero R]
    (P : Pattern m n) (S : Finset R) (h0 : (0 : R) ∈ S) :
    {M : Matrix (Fin m) (Fin n) R // (∀ i j, M i j ∈ S) ∧ IsConsistentWith M P} ≃
      (starPositions P → S) where
  toFun M x := ⟨M.1 x.1.1 x.1.2, M.2.1 x.1.1 x.1.2⟩
  invFun f :=
    ⟨Matrix.of fun i j ↦
      if h : P i j = true then (f ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).1
      else 0,
      fun i j ↦ by
        dsimp only [Matrix.of_apply]
        split_ifs with h
        · exact (f ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).2
        · exact h0,
      fun i j hij ↦ by
        dsimp only [Matrix.of_apply]
        split_ifs with h
        · exact absurd (hij.symm.trans h) Bool.false_ne_true
        · rfl⟩
  left_inv M := by
    ext i j
    dsimp only [Subtype.coe_mk, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact (M.2.2 i j (Bool.eq_false_iff.mpr h)).symm
  right_inv f := by
    ext x
    have hx : P x.1.1 x.1.2 = true := (Finset.mem_filter.mp x.2).2
    simp [hx]

/-- A pattern `P` is a left-bottom pattern (lb-pattern) if every entry before or below a `*`
is also `*`: whenever `i₁ ≤ i₂`, `j₂ ≤ j₁`, and `P i₁ j₁ = true`, we have `P i₂ j₂ = true`. -/
def IsLBPattern {m n : ℕ} (P : Pattern m n) : Prop :=
  ∀ ⦃i₁ i₂ : Fin m⦄ ⦃j₁ j₂ : Fin n⦄,
    i₁.1 ≤ i₂.1 → j₂.1 ≤ j₁.1 → P i₁ j₁ = true → P i₂ j₂ = true

theorem isLBPattern_def {m n : ℕ} (P : Pattern m n) :
    IsLBPattern P ↔
      ∀ ⦃i₁ i₂ : Fin m⦄ ⦃j₁ j₂ : Fin n⦄,
        i₁.1 ≤ i₂.1 → j₂.1 ≤ j₁.1 → P i₁ j₁ = true → P i₂ j₂ = true :=
  Iff.rfl

theorem isLBPattern_allStarPattern (m n : ℕ) : IsLBPattern (allStarPattern m n) :=
  fun _ _ _ _ _ _ _ ↦ rfl

theorem isLBPattern_allZeroPattern (m n : ℕ) : IsLBPattern (allZeroPattern m n) :=
  fun _ _ _ _ _ _ h ↦ h

theorem isLBPattern_lowerTriPattern (m n : ℕ) : IsLBPattern (lowerTriPattern m n) := by
  intro i₁ i₂ j₁ j₂ hi hj h
  simp only [Matrix.of_apply, decide_eq_true_eq] at h ⊢
  exact le_trans hj (le_trans h hi)

theorem isLBPattern_triangularPattern (n : ℕ) : IsLBPattern (triangularPattern n) :=
  isLBPattern_lowerTriPattern n n

theorem isLBPattern_minimalIrreduciblePattern (n : ℕ) :
    IsLBPattern (minimalIrreduciblePattern n) := by
  intro i₁ i₂ j₁ j₂ hi hj h
  simp only [Matrix.of_apply, decide_eq_true_eq] at h ⊢
  exact le_trans hj (le_trans h (Nat.add_le_add_right hi 1))

theorem IsLBPattern.submatrix {m n k l : ℕ} {P : Pattern m n} (hLB : IsLBPattern P)
    {r : Fin k → Fin m} {c : Fin l → Fin n} (hr : Monotone r) (hc : Monotone c) :
    IsLBPattern (P.submatrix r c) := by
  intro i₁ i₂ j₁ j₂ hi hj h
  exact hLB (hr (Fin.mk_le_mk.mpr hi)) (hc (Fin.mk_le_mk.mpr hj)) h

theorem IsLBPattern.principalBlock {m n : ℕ} {P : Pattern m n} (hLB : IsLBPattern P)
    (rStart rLen cStart cLen : ℕ) (hr : rStart + rLen ≤ m) (hc : cStart + cLen ≤ n) :
    IsLBPattern (principalBlock P rStart rLen cStart cLen hr hc) :=
  hLB.submatrix
    (fun _ _ hij ↦ Fin.mk_le_mk.mpr (Nat.add_le_add_left hij rStart))
    (fun _ _ hij ↦ Fin.mk_le_mk.mpr (Nat.add_le_add_left hij cStart))

/-- A square pattern `P` is admissible if it is an lb-pattern and has `*` (`true`) on its
main diagonal. -/
def IsAdmissible {n : ℕ} (P : Pattern n n) : Prop :=
  IsLBPattern P ∧ ∀ i : Fin n, P i i = true

theorem isAdmissible_def {n : ℕ} (P : Pattern n n) :
    IsAdmissible P ↔ IsLBPattern P ∧ ∀ i : Fin n, P i i = true :=
  Iff.rfl

theorem IsAdmissible.isLBPattern {n : ℕ} {P : Pattern n n} (h : IsAdmissible P) :
    IsLBPattern P :=
  h.1

theorem IsAdmissible.diag {n : ℕ} {P : Pattern n n} (h : IsAdmissible P) (i : Fin n) :
    P i i = true :=
  h.2 i

theorem isAdmissible_triangularPattern (n : ℕ) : IsAdmissible (triangularPattern n) :=
  ⟨isLBPattern_triangularPattern n, fun _ ↦ by simp⟩

theorem isAdmissible_allStarPattern (n : ℕ) : IsAdmissible (allStarPattern n n) :=
  ⟨isLBPattern_allStarPattern n n, fun _ ↦ rfl⟩

/-- A `k × k` subpattern `P'` of `triangularPattern n` determined by strictly increasing rows `r`
and columns `c` is admissible iff `c s ≤ r s` for all `s`. -/
theorem isAdmissible_submatrix_triangularPattern_iff {n k : ℕ}
    {r c : Fin k → Fin n} (hr : StrictMono r) (hc : StrictMono c) :
    IsAdmissible ((triangularPattern n).submatrix r c) ↔ ∀ s : Fin k, (c s).1 ≤ (r s).1 := by
  refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · have hs := h.diag s
    simpa using hs
  · refine ⟨(isLBPattern_triangularPattern n).submatrix hr.monotone hc.monotone, fun s ↦ ?_⟩
    simpa using h s

private lemma exists_minimal_diag_false {n : ℕ} (P : Pattern n n)
    (h00 : ∀ h0 : 0 < n, P ⟨0, h0⟩ ⟨0, h0⟩ = true)
    (hNotAll : ¬ ∀ i : Fin n, P i i = true) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (hmn : m < n),
      (∀ (i : ℕ) (hi : i < m), P ⟨i, lt_trans hi hmn⟩ ⟨i, lt_trans hi hmn⟩ = true) ∧
      P ⟨m, hmn⟩ ⟨m, hmn⟩ = false := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ P i i = false
  have hsne : s.Nonempty := by
    rw [not_forall] at hNotAll
    obtain ⟨i, hi⟩ := hNotAll
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hi⟩⟩
  let mFin : Fin n := s.min' hsne
  have hmMem : mFin ∈ s := Finset.min'_mem s hsne
  have hmFalse : P mFin mFin = false := (Finset.mem_filter.mp hmMem).2
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 mFin
  have hmPos : 0 < mFin.1 := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    have hm0 : mFin = ⟨0, hn0⟩ := Fin.ext h
    have h1 : P ⟨0, hn0⟩ ⟨0, hn0⟩ = true := h00 hn0
    rw [← hm0, hmFalse] at h1
    exact Bool.false_ne_true h1
  refine ⟨mFin.1, hmPos, mFin.2, fun i hi ↦ ?_, by simpa using hmFalse⟩
  by_contra hiNotTrue
  have hiMem : (⟨i, lt_trans hi mFin.2⟩ : Fin n) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hiNotTrue⟩
  have hle : mFin ≤ ⟨i, lt_trans hi mFin.2⟩ := Finset.min'_le s _ hiMem
  exact absurd (lt_of_lt_of_le hi hle) (lt_irrefl i)

/-- If `P` is a non-admissible square lb-pattern with `*` in its upper-left corner, then `P`
decomposes into a leading admissible `m × m` principal block (`0 < m < n`), a zero block in rows
`0..m` and columns `m..n-1` (hence across rows `0..m-1` and columns `m..n-1`), and a bottom
block. -/
theorem exists_leading_admissible_and_zero_block_of_not_isAdmissible {n : ℕ} (hn : 0 < n)
    {P : Pattern n n} (hLB : IsLBPattern P) (h00 : P ⟨0, hn⟩ ⟨0, hn⟩ = true)
    (hNotAdm : ¬ IsAdmissible P) :
    ∃ m : ℕ, 0 < m ∧ ∃ hmn : m < n,
      IsAdmissible (principalBlock P 0 m 0 m (by omega) (by omega)) ∧
      (∀ (i : Fin (m + 1)) (j : Fin (n - m)),
        P ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
          ⟨m + j.1, Nat.add_comm m j.1 ▸ Nat.add_lt_of_lt_sub j.2⟩ = false) ∧
      (∀ (i : Fin m) (j : Fin (n - m)),
        P ⟨i.1, lt_trans i.2 hmn⟩
          ⟨m + j.1, Nat.add_comm m j.1 ▸ Nat.add_lt_of_lt_sub j.2⟩ = false) := by
  have hNotDiag : ¬ ∀ i : Fin n, P i i = true :=
    fun hDiag ↦ hNotAdm ⟨hLB, hDiag⟩
  obtain ⟨m, hm0, hmn, hPrefixTrue, hmFalse⟩ :=
    exists_minimal_diag_false P (fun _ ↦ h00) hNotDiag
  have hZeroExt : ∀ (i : Fin (m + 1)) (j : Fin (n - m)),
      P ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩
        ⟨m + j.1, Nat.add_comm m j.1 ▸ Nat.add_lt_of_lt_sub j.2⟩ = false := by
    intro i j
    refine Bool.eq_false_iff.mpr fun hij ↦ ?_
    have hiLe : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
    have hjLe : m ≤ m + j.1 := Nat.le_add_right m j.1
    have hmm : P ⟨m, hmn⟩ ⟨m, hmn⟩ = true := hLB hiLe hjLe hij
    exact Bool.false_ne_true (hmFalse.symm.trans hmm)
  refine ⟨m, hm0, hmn, ?_, hZeroExt, fun i j ↦ hZeroExt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j⟩
  refine ⟨hLB.principalBlock 0 m 0 m (by omega) (by omega), fun i ↦ ?_⟩
  simpa using hPrefixTrue i.1 i.2

/-- An `n × n` matrix `M` over a commutative ring is triangular totally nonsingular if it is
consistent with `triangularPattern n` and every square submatrix induced by an admissible
subpattern of `triangularPattern n` has unit determinant. -/
def IsTriangularTotallyNonsingular {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  IsConsistentWith M (triangularPattern n) ∧
    ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      IsAdmissible ((triangularPattern n).submatrix r c) → IsUnit (M.submatrix r c).det

theorem isTriangularTotallyNonsingular_def {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    IsTriangularTotallyNonsingular M ↔
      IsConsistentWith M (triangularPattern n) ∧
        ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
          IsAdmissible ((triangularPattern n).submatrix r c) → IsUnit (M.submatrix r c).det :=
  Iff.rfl

/-- Over a field, triangular total nonsingularity is equivalent to being consistent with
`triangularPattern n` and having nonzero determinant on every admissible submatrix. -/
theorem isTriangularTotallyNonsingular_iff_field {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) :
    IsTriangularTotallyNonsingular M ↔
      IsConsistentWith M (triangularPattern n) ∧
        ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
          IsAdmissible ((triangularPattern n).submatrix r c) → (M.submatrix r c).det ≠ 0 := by
  simp only [isTriangularTotallyNonsingular_def, isUnit_iff_ne_zero]

/-- Literal reducibility condition (`1 ≤ k ≤ n`) where `k = n` makes the column range empty and
any pattern vacuously reducible. -/
def IsReducibleLiteral {n : ℕ} (P : Pattern n n) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ hkn : k ≤ n,
    ∀ (i : Fin k) (j : Fin (n - k)),
      P ⟨i.1, lt_of_lt_of_le i.2 hkn⟩
        ⟨k + j.1, Nat.add_comm k j.1 ▸ Nat.add_lt_of_lt_sub j.2⟩ = false

theorem isReducibleLiteral_def {n : ℕ} (P : Pattern n n) :
    IsReducibleLiteral P ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ hkn : k ≤ n,
        ∀ (i : Fin k) (j : Fin (n - k)),
          P ⟨i.1, lt_of_lt_of_le i.2 hkn⟩
            ⟨k + j.1, Nat.add_comm k j.1 ▸ Nat.add_lt_of_lt_sub j.2⟩ = false :=
  Iff.rfl

/-- An `n × n` pattern `P` is reducible if for some `1 ≤ k < n`, the upper-right block
`P[0..k-1 | k..n-1]` is all-zero. -/
def IsReducible {n : ℕ} (P : Pattern n n) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ hkn : k < n,
    ∀ (i : Fin k) (j : Fin (n - k)),
      P ⟨i.1, lt_trans i.2 hkn⟩
        ⟨k + j.1, Nat.add_comm k j.1 ▸ Nat.add_lt_of_lt_sub j.2⟩ = false

theorem isReducible_def {n : ℕ} (P : Pattern n n) :
    IsReducible P ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ hkn : k < n,
        ∀ (i : Fin k) (j : Fin (n - k)),
          P ⟨i.1, lt_trans i.2 hkn⟩
            ⟨k + j.1, Nat.add_comm k j.1 ▸ Nat.add_lt_of_lt_sub j.2⟩ = false :=
  Iff.rfl

/-- An `n × n` pattern `P` is irreducible if it is admissible and not reducible. -/
def IsIrreducible {n : ℕ} (P : Pattern n n) : Prop :=
  IsAdmissible P ∧ ¬ IsReducible P

theorem isIrreducible_def {n : ℕ} (P : Pattern n n) :
    IsIrreducible P ↔ IsAdmissible P ∧ ¬ IsReducible P :=
  Iff.rfl

/-- For an admissible lb-pattern `P`, irreducibility is equivalent to having `*` at every
superdiagonal entry `(i, i + 1)`. -/
theorem isIrreducible_iff_superdiag {n : ℕ} {P : Pattern n n} (hAdm : IsAdmissible P) :
    IsIrreducible P ↔ ∀ i : Fin (n - 1),
      P ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = true := by
  rw [isIrreducible_def, and_iff_right hAdm, isReducible_def]
  constructor
  · intro hNotRed i
    have hiLt := i.isLt
    refine Bool.eq_true_of_not_eq_false fun hFalse ↦ hNotRed ?_
    refine ⟨i.1 + 1, by omega, by omega, fun a b ↦ ?_⟩
    refine Bool.eq_false_iff.mpr fun hab ↦ ?_
    have haLe : a.1 ≤ i.1 := Nat.lt_succ_iff.mp a.2
    have hbLe : i.1 + 1 ≤ i.1 + 1 + b.1 := Nat.le_add_right _ _
    exact Bool.false_ne_true (hFalse.symm.trans (hAdm.isLBPattern haLe hbLe hab))
  · rintro hSuper ⟨k, hk1, hkn, hZero⟩
    have h1 := hZero ⟨k - 1, by omega⟩ ⟨0, by omega⟩
    have h2 := hSuper ⟨k - 1, by omega⟩
    have hIdx2 : (⟨k + 0, Nat.add_comm k 0 ▸ Nat.add_lt_of_lt_sub (by omega)⟩ : Fin n) =
        ⟨k - 1 + 1, by omega⟩ := by
      ext
      simp only
      omega
    rw [hIdx2, h2] at h1
    exact Bool.false_ne_true h1.symm

/-- For `2 ≤ n` and any lb-pattern `P`, superdiagonal stars imply admissibility automatically. -/
theorem isAdmissible_of_isLBPattern_of_superdiag {n : ℕ} (hn : 2 ≤ n) {P : Pattern n n}
    (hLB : IsLBPattern P)
    (hSuper : ∀ i : Fin (n - 1), P ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = true) :
    IsAdmissible P := by
  refine ⟨hLB, fun i ↦ ?_⟩
  have hiLt := i.isLt
  by_cases hi : i.1 + 1 < n
  · exact hLB le_rfl (Nat.le_succ i.1) (hSuper ⟨i.1, by omega⟩)
  · have hPrev := hSuper ⟨n - 2, by omega⟩
    have heq : (⟨n - 2 + 1, by omega⟩ : Fin n) = i := by
      ext
      simp only
      omega
    rw [heq] at hPrev
    exact hLB (by omega) le_rfl hPrev

/-- For `2 ≤ n` and any lb-pattern `P`, `IsIrreducible P` holds iff all superdiagonal entries
are `*`. -/
theorem isIrreducible_of_two_le_iff {n : ℕ} (hn : 2 ≤ n) {P : Pattern n n} (hLB : IsLBPattern P) :
    IsIrreducible P ↔ ∀ i : Fin (n - 1),
      P ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = true := by
  constructor
  · intro hIrr
    exact (isIrreducible_iff_superdiag hIrr.1).mp hIrr
  · intro hSuper
    exact (isIrreducible_iff_superdiag (isAdmissible_of_isLBPattern_of_superdiag hn hLB hSuper)).mpr
      hSuper

theorem isIrreducible_minimalIrreduciblePattern (n : ℕ) :
    IsIrreducible (minimalIrreduciblePattern n) := by
  have hAdm : IsAdmissible (minimalIrreduciblePattern n) :=
    ⟨isLBPattern_minimalIrreduciblePattern n, fun _ ↦ by simp⟩
  rw [isIrreducible_iff_superdiag hAdm]
  intro _
  simp

theorem IsIrreducible.principalBlock {n : ℕ} {P : Pattern n n} (hLB : IsLBPattern P)
    (start len : ℕ) (hBound : start + len ≤ n)
    (hDiag : ∀ i : Fin len,
      P ⟨start + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 start) hBound⟩
        ⟨start + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 start) hBound⟩ = true)
    (hSuper : ∀ i : Fin (len - 1),
      P ⟨start + i.1, by omega⟩ ⟨start + (i.1 + 1), by omega⟩ = true) :
    IsIrreducible
      (Papers.arxiv_2012_03013.principalBlock P start len start len hBound hBound) := by
  have hAdm : IsAdmissible
      (Papers.arxiv_2012_03013.principalBlock P start len start len hBound hBound) :=
    ⟨hLB.principalBlock start len start len hBound hBound, hDiag⟩
  rw [isIrreducible_iff_superdiag hAdm]
  intro i
  simpa using hSuper i

/-- The shifted `(n - 1) × (n - 1)` subpattern `P^* := P[0..n-2 | 1..n-1]`. -/
abbrev starSubpattern {n : ℕ} (P : Pattern n n) : Pattern (n - 1) (n - 1) :=
  P.submatrix (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨j.1 + 1, by omega⟩)

/-- If `P` is irreducible, then its shifted subpattern `starSubpattern P` is admissible. -/
theorem isAdmissible_starSubpattern {n : ℕ} {P : Pattern n n} (hIrr : IsIrreducible P) :
    IsAdmissible (starSubpattern P) := by
  have hLB : IsLBPattern (starSubpattern P) :=
    hIrr.1.isLBPattern.submatrix
      (fun _ _ hij ↦ Fin.mk_le_mk.mpr hij)
      (fun _ _ hij ↦ Fin.mk_le_mk.mpr (Nat.add_le_add_right hij 1))
  refine ⟨hLB, fun i ↦ ?_⟩
  exact (isIrreducible_iff_superdiag hIrr.1).mp hIrr i

/-- Shifting the minimal irreducible `n × n` pattern yields the `(n - 1) × (n - 1)` triangular
pattern. -/
theorem starSubpattern_minimalIrreduciblePattern (n : ℕ) :
    starSubpattern (minimalIrreduciblePattern n) = triangularPattern (n - 1) := by
  ext i j
  simp

/-- For a matrix `M` over an integral domain consistent with `minimalIrreduciblePattern n`, the
shifted `(n - 1) × (n - 1)` submatrix `M[0..n-2 | 1..n-1]` is nonsingular iff every
superdiagonal entry `M_{i, i+1}` is nonzero. -/
theorem det_starSubpattern_minimalIrreducible_ne_zero_iff {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsConsistentWith M (minimalIrreduciblePattern n)) :
    (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
      (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩)).det ≠ 0 ↔
      ∀ i : Fin (n - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0 := by
  have hCons : IsConsistentWith
      (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
        (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩))
      (triangularPattern (n - 1)) := by
    rw [← starSubpattern_minimalIrreduciblePattern n]
    exact hM.submatrix _ _
  have hLower : (M.submatrix (fun i : Fin (n - 1) ↦ ⟨i.1, by omega⟩)
      (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩)).IsLowerTriangular :=
    (isConsistentWith_triangularPattern_iff_isLowerTriangular _).mp hCons
  rw [Matrix.IsLowerTriangular.det_ne_zero_iff hLower]
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]

/-- A contiguous diagonal block inside `Fin n` with positive length. -/
@[ext]
structure IrreducibleBlock (n : ℕ) where
  /-- Starting index of the contiguous diagonal block. -/
  start : ℕ
  /-- Length of the contiguous diagonal block. -/
  len : ℕ
  /-- Positivity of the block length. -/
  pos_len : 0 < len
  /-- Upper bound ensuring the block stays within `Fin n`. -/
  bound : start + len ≤ n
  deriving DecidableEq

/-- Adjacent-block coverage of `[s, n)` by a list of diagonal blocks. -/
def CoversSuffix (n s : ℕ) : List (IrreducibleBlock n) → Prop
  | [] => s = n
  | b :: rest => b.start = s ∧ CoversSuffix n (s + b.len) rest

theorem coversSuffix_def (n s : ℕ) :
    CoversSuffix n s [] ↔ s = n :=
  Iff.rfl

@[simp]
theorem coversSuffix_nil (n s : ℕ) : CoversSuffix n s [] ↔ s = n :=
  Iff.rfl

@[simp]
theorem coversSuffix_cons (n s : ℕ) (b : IrreducibleBlock n) (rest : List (IrreducibleBlock n)) :
    CoversSuffix n s (b :: rest) ↔ b.start = s ∧ CoversSuffix n (s + b.len) rest :=
  Iff.rfl

private lemma exists_mem_of_coversSuffix {n : ℕ} :
    ∀ (blocks : List (IrreducibleBlock n)) (s : ℕ),
      CoversSuffix n s blocks → ∀ x : ℕ, s ≤ x → x < n →
        ∃ b ∈ blocks, b.start ≤ x ∧ x < b.start + b.len := by
  intro blocks
  induction blocks with
  | nil =>
    intro s hs x hsx hxn
    have hEq : s = n := hs
    omega
  | cons b rest ih =>
    intro s ⟨hb, hRest⟩ x hsx hxn
    by_cases hbx : x < b.start + b.len
    · exact ⟨b, List.mem_cons_self, hb ▸ hsx, hbx⟩
    · obtain ⟨b₂, hb₂, h1, h2⟩ := ih (s + b.len) hRest x (by omega) hxn
      exact ⟨b₂, List.mem_cons_of_mem b hb₂, h1, h2⟩

/-- Predicate stating that `blocks` partitions `[0, n)` into adjacent contiguous diagonal blocks
such that every block in `P` is irreducible and every entry strictly above the block diagonal is
zero (`false`). -/
def IsIrreducibleDecomposition {n : ℕ} (P : Pattern n n) (blocks : List (IrreducibleBlock n)) :
    Prop :=
  (∀ b ∈ blocks, IsIrreducible (principalBlock P b.start b.len b.start b.len b.bound b.bound)) ∧
  CoversSuffix n 0 blocks ∧
  (∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁.start + b₁.len ≤ b₂.start →
    ∀ (i : Fin b₁.len) (j : Fin b₂.len),
      P ⟨b₁.start + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 b₁.start) b₁.bound⟩
        ⟨b₂.start + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 b₂.start) b₂.bound⟩ = false)

theorem isIrreducibleDecomposition_def {n : ℕ} (P : Pattern n n)
    (blocks : List (IrreducibleBlock n)) :
    IsIrreducibleDecomposition P blocks ↔
      (∀ b ∈ blocks, IsIrreducible (principalBlock P b.start b.len b.start b.len b.bound b.bound)) ∧
      CoversSuffix n 0 blocks ∧
      (∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁.start + b₁.len ≤ b₂.start →
        ∀ (i : Fin b₁.len) (j : Fin b₂.len),
          P ⟨b₁.start + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 b₁.start) b₁.bound⟩
            ⟨b₂.start + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 b₂.start) b₂.bound⟩ =
              false) :=
  Iff.rfl

private lemma exists_next_cut {n : ℕ} (P : Pattern n n) (s : ℕ) (hs : s < n) :
    ∃ len : ℕ, 0 < len ∧ ∃ hBound : s + len ≤ n,
      (∀ i : Fin (len - 1), P ⟨s + i.1, by omega⟩ ⟨s + (i.1 + 1), by omega⟩ = true) ∧
      (∀ hlt : s + len < n, P ⟨s + len - 1, by omega⟩ ⟨s + len, hlt⟩ = false) := by
  classical
  let cuts : Finset ℕ := (Finset.Icc (s + 1) n).filter fun e ↦
    e = n ∨ ∃ hlt : e < n, P ⟨e - 1, by omega⟩ ⟨e, hlt⟩ = false
  have hnMem : n ∈ cuts :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, Or.inl rfl⟩
  let e : ℕ := cuts.min' ⟨n, hnMem⟩
  have heMem := Finset.min'_mem cuts ⟨n, hnMem⟩
  have heIcc := (Finset.mem_filter.mp heMem).1
  have heCond := (Finset.mem_filter.mp heMem).2
  have heGe : s + 1 ≤ e := (Finset.mem_Icc.mp heIcc).1
  have heLe : e ≤ n := (Finset.mem_Icc.mp heIcc).2
  refine ⟨e - s, by omega, by omega, fun i ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hNotTrue
    have hFalse : P ⟨s + i.1, by omega⟩ ⟨s + i.1 + 1, by omega⟩ = false :=
      Bool.eq_false_iff.mpr hNotTrue
    have hCutMem : s + i.1 + 1 ∈ cuts :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Or.inr ⟨by omega, by simpa [Nat.add_sub_cancel] using hFalse⟩⟩
    have hMinLe := Finset.min'_le cuts (s + i.1 + 1) hCutMem
    omega
  · have hlt' : e < n := by omega
    rcases heCond with heEqN | ⟨hlt'', hFalse⟩
    · exact False.elim (Nat.lt_irrefl _ (heEqN ▸ hlt'))
    · have hIdx1 : (⟨s + (e - s) - 1, by omega⟩ : Fin n) = ⟨e - 1, by omega⟩ := by
        ext
        simp only
        omega
      have hIdx2 : (⟨s + (e - s), hlt⟩ : Fin n) = ⟨e, hlt''⟩ := by
        ext
        simp only
        omega
      rw [hIdx1, hIdx2]
      exact hFalse

private lemma exists_decomposition_suffix :
    ∀ (k n s : ℕ), n - s ≤ k → s ≤ n → ∀ (P : Pattern n n),
      IsAdmissible P →
      ∃ blocks : List (IrreducibleBlock n),
        (∀ b ∈ blocks,
          IsIrreducible (principalBlock P b.start b.len b.start b.len b.bound b.bound)) ∧
        CoversSuffix n s blocks ∧
        (∀ b ∈ blocks, ∀ hlt : b.start + b.len < n,
          P ⟨b.start + b.len - 1, by omega⟩ ⟨b.start + b.len, hlt⟩ = false) := by
  intro k
  induction k with
  | zero =>
    intro n s hk hs _ _
    have hsn : s = n := by omega
    exact ⟨[], by simp, hsn, by simp⟩
  | succ k ih =>
    intro n s hk hs P hAdm
    by_cases hsn : s = n
    · exact ⟨[], by simp, hsn, by simp⟩
    · have hsLt : s < n := lt_of_le_of_ne hs hsn
      obtain ⟨len, hlen, hBound, hSuper, hCut⟩ := exists_next_cut P s hsLt
      have hIrr : IsIrreducible (principalBlock P s len s len hBound hBound) :=
        IsIrreducible.principalBlock hAdm.isLBPattern s len hBound
          (fun _ ↦ hAdm.diag _) hSuper
      have hk' : n - (s + len) ≤ k := by omega
      obtain ⟨rest, hRestIrr, hRestCov, hRestCut⟩ :=
        ih n (s + len) hk' hBound P hAdm
      let first : IrreducibleBlock n := ⟨s, len, hlen, hBound⟩
      refine ⟨first :: rest, ?_, ⟨rfl, hRestCov⟩, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hIrr
        · exact hRestIrr b hb
      · intro b hb hlt
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hCut hlt
        · exact hRestCut b hb hlt

/-- Every admissible pattern admits a decomposition into adjacent diagonal irreducible blocks. -/
theorem exists_irreducibleDecomposition {n : ℕ} {P : Pattern n n} (hAdm : IsAdmissible P) :
    ∃ blocks : List (IrreducibleBlock n), IsIrreducibleDecomposition P blocks := by
  obtain ⟨blocks, hIrr, hCov, hCut⟩ :=
    exists_decomposition_suffix n n 0 (Nat.sub_zero n).le (Nat.zero_le n) P hAdm
  refine ⟨blocks, hIrr, hCov, ?_⟩
  intro b₁ hb₁ b₂ hb₂ hle i j
  have hpos1 := b₁.pos_len
  have hb1Bound := b₁.bound
  have hb2Bound := b₂.bound
  have hiLt := i.isLt
  have hjLt := j.isLt
  have hlt1 : b₁.start + b₁.len - 1 < n := by omega
  have hlt2 : b₁.start + b₁.len < n := by omega
  have hBoundaryFalse : P ⟨b₁.start + b₁.len - 1, hlt1⟩ ⟨b₁.start + b₁.len, hlt2⟩ = false :=
    hCut b₁ hb₁ hlt2
  refine Bool.eq_false_iff.mpr fun hij ↦ ?_
  have hRowLe : (⟨b₁.start + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 b₁.start) b₁.bound⟩ :
      Fin n).1 ≤ (⟨b₁.start + b₁.len - 1, hlt1⟩ : Fin n).1 := by
    simp only
    omega
  have hColLe : (⟨b₁.start + b₁.len, hlt2⟩ : Fin n).1 ≤
      (⟨b₂.start + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 b₂.start) b₂.bound⟩ : Fin n).1 := by
    simp only
    omega
  exact Bool.false_ne_true (hBoundaryFalse.symm.trans (hAdm.isLBPattern hRowLe hColLe hij))

/-- Determinant factorization across a leading `m × m` block when the upper-right `m × (n - m)`
block vanishes. -/
theorem det_split_leading_zero_block {n m : ℕ} (hm : m ≤ n) {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R)
    (hZero : ∀ (i : Fin m) (j : Fin (n - m)),
      M ⟨i.1, lt_of_lt_of_le i.2 hm⟩
        ⟨m + j.1, Nat.add_comm m j.1 ▸ Nat.add_lt_of_lt_sub j.2⟩ = 0) :
    M.det =
      (principalBlock M 0 m 0 m (by omega) (by omega)).det *
        (principalBlock M m (n - m) m (n - m)
          (Nat.add_sub_of_le hm).le (Nat.add_sub_of_le hm).le).det := by
  let e : Fin n ≃ Fin m ⊕ Fin (n - m) :=
    (finCongr (Nat.add_sub_of_le hm).symm).trans finSumFinEquiv.symm
  rw [← Matrix.det_reindex_self e]
  let A := principalBlock M 0 m 0 m (by omega) (by omega)
  let C : Matrix (Fin (n - m)) (Fin m) R :=
    Matrix.of fun i j ↦
      M ⟨m + i.1, Nat.add_comm m i.1 ▸ Nat.add_lt_of_lt_sub i.2⟩ ⟨j.1, lt_of_lt_of_le j.2 hm⟩
  let D := principalBlock M m (n - m) m (n - m)
    (Nat.add_sub_of_le hm).le (Nat.add_sub_of_le hm).le
  have hMat : M.reindex e e = Matrix.fromBlocks A 0 C D := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, A,
        principalBlock, e]
      congr 2 <;> ext <;> simp
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, e]
      convert hZero i j using 2 <;> ext <;> simp
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, e,
        C, Matrix.of_apply]
      congr 2
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, D,
        principalBlock, e]
      convert rfl using 2 <;> ext <;> simp
  rw [hMat, Matrix.det_fromBlocks_zero₁₂]

private lemma start_ge_of_mem_of_coversSuffix {n : ℕ} :
    ∀ (blocks : List (IrreducibleBlock n)) (s : ℕ),
      CoversSuffix n s blocks → ∀ b ∈ blocks, s ≤ b.start := by
  intro blocks
  induction blocks with
  | nil => intro _ _ _ hb; cases hb
  | cons x xs ih =>
    intro s ⟨hx, hxs⟩ b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hx.symm.le
    · exact le_trans (Nat.le_add_right s x.len) (ih (s + x.len) hxs b hb)

private lemma det_eq_prod_of_suffix_blocks {n : ℕ}
    (blocks : List (IrreducibleBlock n)) (s : ℕ) (hs : s ≤ n) (P : Pattern n n)
    (hCov : CoversSuffix n s blocks)
    (hZero : ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁.start + b₁.len ≤ b₂.start →
      ∀ (i : Fin b₁.len) (j : Fin b₂.len),
        P ⟨b₁.start + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 b₁.start) b₁.bound⟩
          ⟨b₂.start + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 b₂.start) b₂.bound⟩ =
            false)
    {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (hM : IsConsistentWith M P) :
    (principalBlock M s (n - s) s (n - s)
      (Nat.add_sub_of_le hs).le (Nat.add_sub_of_le hs).le).det =
      (blocks.map fun b ↦
        (principalBlock M b.start b.len b.start b.len b.bound b.bound).det).prod := by
  induction blocks generalizing s with
  | nil =>
    have hsn : s = n := hCov
    subst hsn
    simp
  | cons b rest ih =>
    rcases hCov with ⟨hbStart, hRestCov⟩
    have hbBound := b.bound
    have hm : b.len ≤ n - s := by omega
    have hOffZero : ∀ (i : Fin b.len) (j : Fin (n - s - b.len)),
        (principalBlock M s (n - s) s (n - s)
          (Nat.add_sub_of_le hs).le (Nat.add_sub_of_le hs).le)
          ⟨i.1, lt_of_lt_of_le i.2 hm⟩
          ⟨b.len + j.1, Nat.add_comm b.len j.1 ▸ Nat.add_lt_of_lt_sub j.2⟩ = 0 := by
      intro i j
      have hjLt := j.isLt
      have hiLt := i.isLt
      obtain ⟨b₂, hb₂, hGe, hLt⟩ :=
        exists_mem_of_coversSuffix rest (s + b.len) hRestCov (s + b.len + j.1)
          (Nat.le_add_right _ _) (by omega)
      have hb₂Ge := start_ge_of_mem_of_coversSuffix rest (s + b.len) hRestCov b₂ hb₂
      have hb12 : b.start + b.len ≤ b₂.start := by omega
      have hPatFalse := hZero b List.mem_cons_self b₂ (List.mem_cons_of_mem b hb₂) hb12
        i ⟨s + b.len + j.1 - b₂.start, by omega⟩
      have hIdxRow : (⟨b.start + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 b.start) b.bound⟩ :
          Fin n) = ⟨s + i.1, by omega⟩ := by
        ext
        simp only
        omega
      have hIdxCol : (⟨b₂.start + (s + b.len + j.1 - b₂.start),
          lt_of_lt_of_le (Nat.add_lt_add_left (by omega) b₂.start) b₂.bound⟩ : Fin n) =
          ⟨s + (b.len + j.1), by omega⟩ := by
        ext
        simp only
        omega
      rw [hIdxRow, hIdxCol] at hPatFalse
      simpa using hM _ _ hPatFalse
    have hSplit := det_split_leading_zero_block hm
      (principalBlock M s (n - s) s (n - s)
        (Nat.add_sub_of_le hs).le (Nat.add_sub_of_le hs).le)
      hOffZero
    have hSubEq :
        principalBlock
          (principalBlock M s (n - s) s (n - s)
            (Nat.add_sub_of_le hs).le (Nat.add_sub_of_le hs).le)
          0 b.len 0 b.len (by omega) (by omega) =
        principalBlock M b.start b.len b.start b.len b.bound b.bound := by
      ext i j
      simp [hbStart]
    let eSub : Fin (n - (s + b.len)) ≃ Fin (n - s - b.len) :=
      finCongr (Nat.sub_add_eq n s b.len)
    have hSubRest :
        principalBlock
          (principalBlock M s (n - s) s (n - s)
            (Nat.add_sub_of_le hs).le (Nat.add_sub_of_le hs).le)
          b.len (n - s - b.len) b.len (n - s - b.len)
          (Nat.add_sub_of_le hm).le (Nat.add_sub_of_le hm).le =
        (principalBlock M (s + b.len) (n - (s + b.len)) (s + b.len) (n - (s + b.len))
          (Nat.add_sub_of_le (by omega)).le (Nat.add_sub_of_le (by omega)).le).reindex
          eSub eSub := by
      ext i j
      simp only [principalBlock, Matrix.reindex_apply, Matrix.submatrix_apply, eSub]
      congr 2 <;> simp [add_assoc]
    rw [hSplit, hSubEq, hSubRest, Matrix.det_reindex_self]
    have hIH := ih (s + b.len) (by omega) hRestCov
      (fun x hx y hy hxy ↦
        hZero x (List.mem_cons_of_mem b hx) y (List.mem_cons_of_mem b hy) hxy)
    simp only [List.map_cons, List.prod_cons, hIH]

/-- Determinant factorization across an irreducible decomposition: for any matrix `M` over a
commutative ring consistent with `P`, `M.det` equals the product of the determinants of the
diagonal blocks of `M`. -/
theorem det_eq_prod_of_isIrreducibleDecomposition {n : ℕ} {P : Pattern n n}
    {blocks : List (IrreducibleBlock n)} (hDec : IsIrreducibleDecomposition P blocks)
    {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R} (hM : IsConsistentWith M P) :
    M.det = (blocks.map fun b ↦
      (principalBlock M b.start b.len b.start b.len b.bound b.bound).det).prod := by
  have hMain : principalBlock M 0 n 0 n (by omega) (by omega) = M := by
    ext i j
    simp
  have hDet := det_eq_prod_of_suffix_blocks blocks 0 (Nat.zero_le n) P hDec.2.1 hDec.2.2 M hM
  simpa [hMain] using hDet

private lemma list_map_prod_ne_zero_iff {α R : Type*} [CommRing R] [IsDomain R]
    (l : List α) (f : α → R) :
    (l.map f).prod ≠ 0 ↔ ∀ x ∈ l, f x ≠ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, mul_ne_zero_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Over any integral domain `R`, a matrix `M` consistent with an admissible pattern `P` is
nonsingular iff every diagonal block in an irreducible decomposition of `P` is nonsingular. -/
theorem det_ne_zero_iff_of_isIrreducibleDecomposition {n : ℕ} {P : Pattern n n}
    {blocks : List (IrreducibleBlock n)} (hDec : IsIrreducibleDecomposition P blocks)
    {R : Type*} [CommRing R] [IsDomain R] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsConsistentWith M P) :
    M.det ≠ 0 ↔ ∀ b ∈ blocks,
      (principalBlock M b.start b.len b.start b.len b.bound b.bound).det ≠ 0 := by
  rw [det_eq_prod_of_isIrreducibleDecomposition hDec hM]
  exact list_map_prod_ne_zero_iff blocks _

/-- Over an integral domain, a matrix `M` consistent with `triangularPattern n` has nonzero
determinant on every admissible submatrix iff it has nonzero determinant on every irreducible
submatrix of `triangularPattern n`. -/
theorem forall_admissible_det_ne_zero_iff_forall_irreducible {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsConsistentWith M (triangularPattern n)) :
    (∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      IsAdmissible ((triangularPattern n).submatrix r c) → (M.submatrix r c).det ≠ 0) ↔
    (∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      IsIrreducible ((triangularPattern n).submatrix r c) → (M.submatrix r c).det ≠ 0) := by
  refine ⟨fun hAdm k r c hr hc hIrr ↦ hAdm k r c hr hc hIrr.1, fun hIrr k r c hr hc hAdm ↦ ?_⟩
  obtain ⟨blocks, hDec⟩ := exists_irreducibleDecomposition hAdm
  rw [det_ne_zero_iff_of_isIrreducibleDecomposition hDec (hM.submatrix r c)]
  intro b hb
  let r' : Fin b.len → Fin n :=
    fun i ↦ r ⟨b.start + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 b.start) b.bound⟩
  let c' : Fin b.len → Fin n :=
    fun j ↦ c ⟨b.start + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 b.start) b.bound⟩
  have hr' : StrictMono r' := fun i₁ i₂ hi ↦
    hr (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hi b.start))
  have hc' : StrictMono c' := fun j₁ j₂ hj ↦
    hc (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hj b.start))
  have hIrrBlock : IsIrreducible ((triangularPattern n).submatrix r' c') := hDec.1 b hb
  exact hIrr b.len r' c' hr' hc' hIrrBlock

/-- Over a field, a matrix `M` consistent with `triangularPattern n` is triangular totally
nonsingular iff every irreducible subpattern of `triangularPattern n` induces a submatrix of `M`
with nonzero determinant. -/
theorem isTriangularTotallyNonsingular_iff_forall_irreducible {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin n) (Fin n) F} (hM : IsConsistentWith M (triangularPattern n)) :
    IsTriangularTotallyNonsingular M ↔
      ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
        IsIrreducible ((triangularPattern n).submatrix r c) → (M.submatrix r c).det ≠ 0 := by
  rw [isTriangularTotallyNonsingular_iff_field, and_iff_right hM]
  exact forall_admissible_det_ne_zero_iff_forall_irreducible hM

end Papers.arxiv_2012_03013
