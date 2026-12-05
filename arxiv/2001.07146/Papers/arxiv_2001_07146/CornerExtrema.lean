module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Shary, Behnam Moradi, "Solving
   interval linear least squares problems by PPS-methods", arXiv:2001.07146,
   https://arxiv.org/abs/2001.07146. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Corner Extrema and Solution Sets for Interval Linear Systems

This module formalizes the theory of united and symmetric solution sets for square interval
linear algebraic systems under standard Lean axioms, establishing topological compactness,
coordinate extrema attainment, Cramer's rule affine dependence on right-hand side entries, the
Beeck-Nickel corner attainment theorem for regular interval systems, right-hand side endpoint
attainment for regular symmetric interval systems, and a concrete `2 × 2` witness demonstrating
that matrix endpoint splitting fails under symmetry constraints.

## Main declarations

- `Papers.arxiv_2001_07146.unitedSolSet`,
  `Papers.arxiv_2001_07146.symSolSet`,
  `Papers.arxiv_2001_07146.unitedSolSet_def`,
  `Papers.arxiv_2001_07146.symSolSet_def`,
  `Papers.arxiv_2001_07146.mem_unitedSolSet_iff`,
  `Papers.arxiv_2001_07146.mem_symSolSet_iff`,
  `Papers.arxiv_2001_07146.symSolSet_subset_unitedSolSet`,
  `Papers.arxiv_2001_07146.unitedSolSet_mono`,
  `Papers.arxiv_2001_07146.symSolSet_mono`,
  `Papers.arxiv_2001_07146.unitedSolSet_nonempty`,
  `Papers.arxiv_2001_07146.symSolSet_nonempty`,
  `Papers.arxiv_2001_07146.unitedSolSet_eq_iUnion_inv_mulVec`,
  `Papers.arxiv_2001_07146.symSolSet_eq_iUnion_inv_mulVec`,
  `Papers.arxiv_2001_07146.coordImage_unitedSolSet_eq`,
  `Papers.arxiv_2001_07146.coordImage_symSolSet_eq`,
  `Papers.arxiv_2001_07146.isLeast_unitedSolSet_iff_inv_mulVec`,
  `Papers.arxiv_2001_07146.isGreatest_unitedSolSet_iff_inv_mulVec`,
  `Papers.arxiv_2001_07146.isLeast_symSolSet_iff_inv_mulVec`,
  `Papers.arxiv_2001_07146.isGreatest_symSolSet_iff_inv_mulVec`.
- `Papers.arxiv_2001_07146.isCompact_matrixIntervalBox`,
  `Papers.arxiv_2001_07146.isClosed_matrixIsSymm`,
  `Papers.arxiv_2001_07146.isCompact_symMatrixIntervalBox`,
  `Papers.arxiv_2001_07146.isCompact_vecIntervalBox`,
  `Papers.arxiv_2001_07146.continuousOn_matrix_inv`,
  `Papers.arxiv_2001_07146.continuousOn_inv_mulVec`,
  `Papers.arxiv_2001_07146.isCompact_unitedSolSet`,
  `Papers.arxiv_2001_07146.isCompact_symSolSet`,
  `Papers.arxiv_2001_07146.exists_isLeast_unitedSolSet`,
  `Papers.arxiv_2001_07146.exists_isGreatest_unitedSolSet`,
  `Papers.arxiv_2001_07146.exists_isLeast_symSolSet`,
  `Papers.arxiv_2001_07146.exists_isGreatest_symSolSet`,
  `Papers.arxiv_2001_07146.le_inv_mulVec_of_isLeast_unitedSolSet`,
  `Papers.arxiv_2001_07146.inv_mulVec_le_of_isGreatest_unitedSolSet`,
  `Papers.arxiv_2001_07146.le_inv_mulVec_of_isLeast_symSolSet`,
  `Papers.arxiv_2001_07146.inv_mulVec_le_of_isGreatest_symSolSet`.
- `Papers.arxiv_2001_07146.cramer_coord_eq`,
  `Papers.arxiv_2001_07146.inv_mulVec_update_eq_affine`,
  `Papers.arxiv_2001_07146.exists_cramer_affine_rhs`,
  `Papers.arxiv_2001_07146.exists_rhs_corner_le_of_isUnit`,
  `Papers.arxiv_2001_07146.exists_rhs_corner_ge_of_isUnit`,
  `Papers.arxiv_2001_07146.exists_rhs_corner_isLeast_symSolSet`,
  `Papers.arxiv_2001_07146.exists_rhs_corner_isGreatest_symSolSet`,
  `Papers.arxiv_2001_07146.exists_rhs_corner_extrema_symSolSet`.
- `Papers.arxiv_2001_07146.inv_mulVec_updateEntry_mem_Icc_min_max`,
  `Papers.arxiv_2001_07146.exists_matrix_corner_le_of_regular`,
  `Papers.arxiv_2001_07146.exists_matrix_corner_ge_of_regular`,
  `Papers.arxiv_2001_07146.exists_corner_isLeast_unitedSolSet`,
  `Papers.arxiv_2001_07146.exists_corner_isGreatest_unitedSolSet`,
  `Papers.arxiv_2001_07146.exists_corner_extrema_unitedSolSet`.
- `Papers.arxiv_2001_07146.symExMatrix`,
  `Papers.arxiv_2001_07146.symExRhs`,
  `Papers.arxiv_2001_07146.not_forall_corner_attained_symSolSet`,
  `Papers.arxiv_2001_07146.symEx_united_vs_sym_benchmark`.

## Source correspondence

From `SharyMoradi-IntervalLSQ-PPS.tex` (`arXiv:2001.07146`):
- Section 2 (lines 618–632), Theorem 3 (Beeck–Nickel theorem):
  `unitedSolSet`, `exists_corner_isLeast_unitedSolSet`, `exists_corner_isGreatest_unitedSolSet`,
  `exists_corner_extrema_unitedSolSet`.
- Section 2 (lines 639–645), failure of matrix endpoint splitting under parameter dependence:
  `symExMatrix`, `symExRhs`, `not_forall_corner_attained_symSolSet`,
  `symEx_united_vs_sym_benchmark`.
- Section 2 (lines 656–699), Theorem 4 and equation `\eqref{CramerFrac}`:
  `symSolSet`, `cramer_coord_eq`, `inv_mulVec_update_eq_affine`, `exists_cramer_affine_rhs`,
  `exists_rhs_corner_isLeast_symSolSet`, `exists_rhs_corner_isGreatest_symSolSet`,
  `exists_rhs_corner_extrema_symSolSet`.
- Section 3.1 (lines 707–735), equation `\eqref{GlOptReform}`:
  `unitedSolSet_eq_iUnion_inv_mulVec`, `symSolSet_eq_iUnion_inv_mulVec`,
  `coordImage_unitedSolSet_eq`, `coordImage_symSolSet_eq`,
  `isLeast_unitedSolSet_iff_inv_mulVec`, `isGreatest_unitedSolSet_iff_inv_mulVec`,
  `isLeast_symSolSet_iff_inv_mulVec`, `isGreatest_symSolSet_iff_inv_mulVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2001_07146

open Matrix NumericalAnalysis

/-! ### United and symmetric solution sets -/

section SolutionSets

variable {n : Type*} [Fintype n]

/-- The united solution set of a square interval linear system `A x = b`, consisting of all
real vectors `x` solving `M *ᵥ x = v` for some point matrix `M` in `A` and point vector `v` in
`b`. -/
def unitedSolSet (A : Matrix n n RealInterval) (b : n → RealInterval) : Set (n → ℝ) :=
  { x : n → ℝ | ∃ (M : Matrix n n ℝ) (v : n → ℝ),
    (∀ i j, (A i j).mem (M i j)) ∧ (∀ i, (b i).mem (v i)) ∧ M *ᵥ x = v }

/-- The symmetric solution set of a square interval linear system `A x = b`, restricting the
point matrix `M` in `A` to be symmetric (`M.IsSymm`). -/
def symSolSet (A : Matrix n n RealInterval) (b : n → RealInterval) : Set (n → ℝ) :=
  { x : n → ℝ | ∃ (M : Matrix n n ℝ) (v : n → ℝ),
    (∀ i j, (A i j).mem (M i j)) ∧ (∀ i, (b i).mem (v i)) ∧ M.IsSymm ∧ M *ᵥ x = v }

/-- Definitional expansion of `unitedSolSet`. -/
theorem unitedSolSet_def (A : Matrix n n RealInterval) (b : n → RealInterval) :
    unitedSolSet A b = { x : n → ℝ | ∃ (M : Matrix n n ℝ) (v : n → ℝ),
      (∀ i j, (A i j).mem (M i j)) ∧ (∀ i, (b i).mem (v i)) ∧ M *ᵥ x = v } :=
  rfl

/-- Definitional expansion of `symSolSet`. -/
theorem symSolSet_def (A : Matrix n n RealInterval) (b : n → RealInterval) :
    symSolSet A b = { x : n → ℝ | ∃ (M : Matrix n n ℝ) (v : n → ℝ),
      (∀ i j, (A i j).mem (M i j)) ∧ (∀ i, (b i).mem (v i)) ∧ M.IsSymm ∧ M *ᵥ x = v } :=
  rfl

/-- Membership characterization for the united solution set `unitedSolSet`. -/
@[simp, grind =]
theorem mem_unitedSolSet_iff (A : Matrix n n RealInterval) (b : n → RealInterval)
    (x : n → ℝ) :
    x ∈ unitedSolSet A b ↔ ∃ (M : Matrix n n ℝ) (v : n → ℝ),
      (∀ i j, (A i j).mem (M i j)) ∧ (∀ i, (b i).mem (v i)) ∧ M *ᵥ x = v :=
  Iff.rfl

/-- Membership characterization for the symmetric solution set `symSolSet`. -/
@[simp, grind =]
theorem mem_symSolSet_iff (A : Matrix n n RealInterval) (b : n → RealInterval) (x : n → ℝ) :
    x ∈ symSolSet A b ↔ ∃ (M : Matrix n n ℝ) (v : n → ℝ),
      (∀ i j, (A i j).mem (M i j)) ∧ (∀ i, (b i).mem (v i)) ∧ M.IsSymm ∧ M *ᵥ x = v :=
  Iff.rfl

/-- Every element of the symmetric solution set belongs to the united solution set. -/
theorem symSolSet_subset_unitedSolSet (A : Matrix n n RealInterval) (b : n → RealInterval) :
    symSolSet A b ⊆ unitedSolSet A b := by
  rintro x ⟨M, v, hM, hv, -, hMx⟩
  exact ⟨M, v, hM, hv, hMx⟩

/-- Inclusion monotonicity of `unitedSolSet` with respect to entrywise interval containment. -/
theorem unitedSolSet_mono {A₁ A₂ : Matrix n n RealInterval} {b₁ b₂ : n → RealInterval}
    (hA : ∀ i j x, (A₁ i j).mem x → (A₂ i j).mem x)
    (hb : ∀ i y, (b₁ i).mem y → (b₂ i).mem y) :
    unitedSolSet A₁ b₁ ⊆ unitedSolSet A₂ b₂ := by
  rintro x ⟨M, v, hM, hv, hMx⟩
  exact ⟨M, v, fun i j ↦ hA i j (M i j) (hM i j), fun i ↦ hb i (v i) (hv i), hMx⟩

/-- Inclusion monotonicity of `symSolSet` with respect to entrywise interval containment. -/
theorem symSolSet_mono {A₁ A₂ : Matrix n n RealInterval} {b₁ b₂ : n → RealInterval}
    (hA : ∀ i j x, (A₁ i j).mem x → (A₂ i j).mem x)
    (hb : ∀ i y, (b₁ i).mem y → (b₂ i).mem y) :
    symSolSet A₁ b₁ ⊆ symSolSet A₂ b₂ := by
  rintro x ⟨M, v, hM, hv, hMsym, hMx⟩
  exact ⟨M, v, fun i j ↦ hA i j (M i j) (hM i j), fun i ↦ hb i (v i) (hv i), hMsym, hMx⟩

end SolutionSets

section RegularSolutionSets

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mulVec_inv_mulVec_of_isUnit {M : Matrix n n ℝ} (hM : IsUnit M) (v : n → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

private lemma eq_inv_mulVec_of_mulVec_eq {M : Matrix n n ℝ} (hM : IsUnit M) {x v : n → ℝ}
    (h : M *ᵥ x = v) : x = M⁻¹ *ᵥ v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- Nonemptiness of the united solution set of a regular interval linear system. -/
theorem unitedSolSet_nonempty {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M) :
    (unitedSolSet A b).Nonempty := by
  let M : Matrix n n ℝ := Matrix.of fun i j ↦ (A i j).lo
  let v : n → ℝ := fun i ↦ (b i).lo
  have hM : ∀ i j, (A i j).mem (M i j) := fun i j ↦ (A i j).mem_lo
  have hv : ∀ i, (b i).mem (v i) := fun i ↦ (b i).mem_lo
  exact ⟨M⁻¹ *ᵥ v, M, v, hM, hv, mulVec_inv_mulVec_of_isUnit (hreg M hM) v⟩

/-- Nonemptiness of the symmetric solution set when the interval matrix is entrywise symmetric
and symmetrically regular. -/
theorem symSolSet_nonempty {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M) :
    (symSolSet A b).Nonempty := by
  let M : Matrix n n ℝ := Matrix.of fun i j ↦ (A i j).lo
  let v : n → ℝ := fun i ↦ (b i).lo
  have hM : ∀ i j, (A i j).mem (M i j) := fun i j ↦ (A i j).mem_lo
  have hMsym : M.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    change (A j i).lo = (A i j).lo
    rw [hAsym j i]
  have hv : ∀ i, (b i).mem (v i) := fun i ↦ (b i).mem_lo
  exact ⟨M⁻¹ *ᵥ v, M, v, hM, hv, hMsym, mulVec_inv_mulVec_of_isUnit (hreg M hM hMsym) v⟩

/-- Inverse-image representation of the united solution set for a regular interval matrix. -/
theorem unitedSolSet_eq_iUnion_inv_mulVec {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M) :
    unitedSolSet A b = { x : n → ℝ | ∃ (M : Matrix n n ℝ) (v : n → ℝ),
      (∀ i j, (A i j).mem (M i j)) ∧ (∀ i, (b i).mem (v i)) ∧ x = M⁻¹ *ᵥ v } := by
  ext x
  constructor
  · rintro ⟨M, v, hM, hv, hMx⟩
    exact ⟨M, v, hM, hv, eq_inv_mulVec_of_mulVec_eq (hreg M hM) hMx⟩
  · rintro ⟨M, v, hM, hv, rfl⟩
    exact ⟨M, v, hM, hv, mulVec_inv_mulVec_of_isUnit (hreg M hM) v⟩

/-- Inverse-image representation of the symmetric solution set for a symmetrically regular
interval matrix. -/
theorem symSolSet_eq_iUnion_inv_mulVec {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M) :
    symSolSet A b = { x : n → ℝ | ∃ (M : Matrix n n ℝ) (v : n → ℝ),
      (∀ i j, (A i j).mem (M i j)) ∧ (∀ i, (b i).mem (v i)) ∧ M.IsSymm ∧ x = M⁻¹ *ᵥ v } := by
  ext x
  constructor
  · rintro ⟨M, v, hM, hv, hMsym, hMx⟩
    exact ⟨M, v, hM, hv, hMsym, eq_inv_mulVec_of_mulVec_eq (hreg M hM hMsym) hMx⟩
  · rintro ⟨M, v, hM, hv, hMsym, rfl⟩
    exact ⟨M, v, hM, hv, hMsym, mulVec_inv_mulVec_of_isUnit (hreg M hM hMsym) v⟩

/-- Coordinate image of the united solution set expressed as the image of `(M, v) ↦ (M⁻¹ *ᵥ v) ν`
over the matrix-vector interval box. -/
theorem coordImage_unitedSolSet_eq {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M) (ν : n) :
    (fun x : n → ℝ ↦ x ν) '' unitedSolSet A b =
      (fun p : Matrix n n ℝ × (n → ℝ) ↦ (p.1⁻¹ *ᵥ p.2) ν) ''
        ({ M : Matrix n n ℝ | ∀ i j, (A i j).mem (M i j) } ×ˢ
          { v : n → ℝ | ∀ i, (b i).mem (v i) }) := by
  rw [unitedSolSet_eq_iUnion_inv_mulVec b hreg]
  ext y
  constructor
  · rintro ⟨x, ⟨M, v, hM, hv, rfl⟩, rfl⟩
    exact ⟨(M, v), ⟨hM, hv⟩, rfl⟩
  · rintro ⟨⟨M, v⟩, ⟨hM, hv⟩, rfl⟩
    exact ⟨M⁻¹ *ᵥ v, ⟨M, v, hM, hv, rfl⟩, rfl⟩

/-- Coordinate image of the symmetric solution set expressed as the image of
`(M, v) ↦ (M⁻¹ *ᵥ v) ν` over the symmetric matrix box and right-hand side box. -/
theorem coordImage_symSolSet_eq {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M) (ν : n) :
    (fun x : n → ℝ ↦ x ν) '' symSolSet A b =
      (fun p : Matrix n n ℝ × (n → ℝ) ↦ (p.1⁻¹ *ᵥ p.2) ν) ''
        ({ M : Matrix n n ℝ | (∀ i j, (A i j).mem (M i j)) ∧ M.IsSymm } ×ˢ
          { v : n → ℝ | ∀ i, (b i).mem (v i) }) := by
  rw [symSolSet_eq_iUnion_inv_mulVec b hreg]
  ext y
  constructor
  · rintro ⟨x, ⟨M, v, hM, hv, hMsym, rfl⟩, rfl⟩
    exact ⟨(M, v), ⟨⟨hM, hMsym⟩, hv⟩, rfl⟩
  · rintro ⟨⟨M, v⟩, ⟨⟨hM, hMsym⟩, hv⟩, rfl⟩
    exact ⟨M⁻¹ *ᵥ v, ⟨M, v, hM, hv, hMsym, rfl⟩, rfl⟩

/-- Reduction of the coordinate minimization problem on `unitedSolSet` to minimizing
`(M⁻¹ *ᵥ v) ν` over `A × b`. -/
theorem isLeast_unitedSolSet_iff_inv_mulVec {A : Matrix n n RealInterval}
    (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M) (ν : n) (l : ℝ) :
    IsLeast ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) l ↔
      IsLeast ((fun p : Matrix n n ℝ × (n → ℝ) ↦ (p.1⁻¹ *ᵥ p.2) ν) ''
        ({ M : Matrix n n ℝ | ∀ i j, (A i j).mem (M i j) } ×ˢ
          { v : n → ℝ | ∀ i, (b i).mem (v i) })) l := by
  rw [coordImage_unitedSolSet_eq b hreg ν]

/-- Reduction of the coordinate maximization problem on `unitedSolSet` to maximizing
`(M⁻¹ *ᵥ v) ν` over `A × b`. -/
theorem isGreatest_unitedSolSet_iff_inv_mulVec {A : Matrix n n RealInterval}
    (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M) (ν : n) (u : ℝ) :
    IsGreatest ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) u ↔
      IsGreatest ((fun p : Matrix n n ℝ × (n → ℝ) ↦ (p.1⁻¹ *ᵥ p.2) ν) ''
        ({ M : Matrix n n ℝ | ∀ i j, (A i j).mem (M i j) } ×ˢ
          { v : n → ℝ | ∀ i, (b i).mem (v i) })) u := by
  rw [coordImage_unitedSolSet_eq b hreg ν]

/-- Reduction of the coordinate minimization problem on `symSolSet` to minimizing
`(M⁻¹ *ᵥ v) ν` over symmetric `M ∈ A` and `v ∈ b`. -/
theorem isLeast_symSolSet_iff_inv_mulVec {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (ν : n) (l : ℝ) :
    IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) l ↔
      IsLeast ((fun p : Matrix n n ℝ × (n → ℝ) ↦ (p.1⁻¹ *ᵥ p.2) ν) ''
        ({ M : Matrix n n ℝ | (∀ i j, (A i j).mem (M i j)) ∧ M.IsSymm } ×ˢ
          { v : n → ℝ | ∀ i, (b i).mem (v i) })) l := by
  rw [coordImage_symSolSet_eq b hreg ν]

/-- Reduction of the coordinate maximization problem on `symSolSet` to maximizing
`(M⁻¹ *ᵥ v) ν` over symmetric `M ∈ A` and `v ∈ b`. -/
theorem isGreatest_symSolSet_iff_inv_mulVec {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (ν : n) (u : ℝ) :
    IsGreatest ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) u ↔
      IsGreatest ((fun p : Matrix n n ℝ × (n → ℝ) ↦ (p.1⁻¹ *ᵥ p.2) ν) ''
        ({ M : Matrix n n ℝ | (∀ i j, (A i j).mem (M i j)) ∧ M.IsSymm } ×ˢ
          { v : n → ℝ | ∀ i, (b i).mem (v i) })) u := by
  rw [coordImage_symSolSet_eq b hreg ν]

end RegularSolutionSets

/-! ### Compactness and attainment of coordinate extrema -/

section CompactnessAndExtrema

variable {n : Type*}

/-- The box of point matrices enclosed entrywise by an interval matrix `A` is compact. -/
theorem isCompact_matrixIntervalBox (A : Matrix n n RealInterval) :
    IsCompact { M : Matrix n n ℝ | ∀ i j, (A i j).mem (M i j) } := by
  have h : IsCompact { M : Matrix n n ℝ | ∀ i j, M i j ∈ Set.Icc (A i j).lo (A i j).hi } :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  simpa only [RealInterval.mem_Icc_iff] using h

/-- The set of real symmetric matrices is closed in `Matrix n n ℝ`. -/
theorem isClosed_matrixIsSymm : IsClosed { M : Matrix n n ℝ | M.IsSymm } :=
  isClosed_eq continuous_id.matrix_transpose continuous_id

/-- The box of symmetric point matrices enclosed entrywise by an interval matrix `A` is
compact. -/
theorem isCompact_symMatrixIntervalBox (A : Matrix n n RealInterval) :
    IsCompact { M : Matrix n n ℝ | (∀ i j, (A i j).mem (M i j)) ∧ M.IsSymm } :=
  (isCompact_matrixIntervalBox A).inter_right isClosed_matrixIsSymm

/-- The box of point vectors enclosed componentwise by an interval vector `b` is compact. -/
theorem isCompact_vecIntervalBox (b : n → RealInterval) :
    IsCompact { v : n → ℝ | ∀ i, (b i).mem (v i) } := by
  have h : IsCompact { v : n → ℝ | ∀ i, v i ∈ Set.Icc (b i).lo (b i).hi } :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  simpa only [RealInterval.mem_Icc_iff] using h

variable [Fintype n] [DecidableEq n]

/-- Matrix inversion is continuous on the locus of invertible real square matrices. -/
theorem continuousOn_matrix_inv :
    ContinuousOn (Inv.inv : Matrix n n ℝ → Matrix n n ℝ)
      { M : Matrix n n ℝ | IsUnit M } := by
  intro M hM
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  have hring : ContinuousAt (Ring.inverse : ℝ → ℝ) M.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv M hring).continuousWithinAt

/-- The solution map `(M, v) ↦ M⁻¹ *ᵥ v` is continuous on `{ M | IsUnit M } ×ˢ Set.univ`. -/
theorem continuousOn_inv_mulVec :
    ContinuousOn (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1⁻¹ *ᵥ p.2)
      ({ M : Matrix n n ℝ | IsUnit M } ×ˢ (Set.univ : Set (n → ℝ))) := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have hinv : Continuous
      (fun p : ↥({ M : Matrix n n ℝ | IsUnit M } ×ˢ (Set.univ : Set (n → ℝ))) ↦ p.1.1⁻¹) :=
    continuousOn_matrix_inv.comp_continuous (continuous_fst.comp continuous_subtype_val)
      fun p ↦ p.2.1
  have hrhs : Continuous
      (fun p : ↥({ M : Matrix n n ℝ | IsUnit M } ×ˢ (Set.univ : Set (n → ℝ))) ↦ p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  exact hinv.matrix_mulVec hrhs

/-- Compactness of the united solution set of a regular square interval linear system. -/
theorem isCompact_unitedSolSet {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M) :
    IsCompact (unitedSolSet A b) := by
  have hEq : unitedSolSet A b =
      (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1⁻¹ *ᵥ p.2) ''
        ({ M : Matrix n n ℝ | ∀ i j, (A i j).mem (M i j) } ×ˢ
          { v : n → ℝ | ∀ i, (b i).mem (v i) }) := by
    rw [unitedSolSet_eq_iUnion_inv_mulVec b hreg]
    ext x
    constructor
    · rintro ⟨M, v, hM, hv, rfl⟩
      exact ⟨(M, v), ⟨hM, hv⟩, rfl⟩
    · rintro ⟨⟨M, v⟩, ⟨hM, hv⟩, rfl⟩
      exact ⟨M, v, hM, hv, rfl⟩
  rw [hEq]
  refine ((isCompact_matrixIntervalBox A).prod (isCompact_vecIntervalBox b)).image_of_continuousOn
    (continuousOn_inv_mulVec.mono ?_)
  rintro ⟨M, v⟩ ⟨hM, -⟩
  exact ⟨hreg M hM, Set.mem_univ v⟩

/-- Compactness of the symmetric solution set of a symmetrically regular square interval
linear system. -/
theorem isCompact_symSolSet {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M) :
    IsCompact (symSolSet A b) := by
  have hEq : symSolSet A b =
      (fun p : Matrix n n ℝ × (n → ℝ) ↦ p.1⁻¹ *ᵥ p.2) ''
        ({ M : Matrix n n ℝ | (∀ i j, (A i j).mem (M i j)) ∧ M.IsSymm } ×ˢ
          { v : n → ℝ | ∀ i, (b i).mem (v i) }) := by
    rw [symSolSet_eq_iUnion_inv_mulVec b hreg]
    ext x
    constructor
    · rintro ⟨M, v, hM, hv, hMsym, rfl⟩
      exact ⟨(M, v), ⟨⟨hM, hMsym⟩, hv⟩, rfl⟩
    · rintro ⟨⟨M, v⟩, ⟨⟨hM, hMsym⟩, hv⟩, rfl⟩
      exact ⟨M, v, hM, hv, hMsym, rfl⟩
  rw [hEq]
  refine ((isCompact_symMatrixIntervalBox A).prod
      (isCompact_vecIntervalBox b)).image_of_continuousOn
    (continuousOn_inv_mulVec.mono ?_)
  rintro ⟨M, v⟩ ⟨⟨hM, hMsym⟩, -⟩
  exact ⟨hreg M hM hMsym, Set.mem_univ v⟩

/-- Existence of a minimum for every coordinate `ν` over the united solution set of a regular
interval linear system. -/
theorem exists_isLeast_unitedSolSet {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M) (ν : n) :
    ∃ l : ℝ, IsLeast ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) l :=
  ((isCompact_unitedSolSet b hreg).image (continuous_apply ν)).exists_isLeast
    ((unitedSolSet_nonempty b hreg).image _)

/-- Existence of a maximum for every coordinate `ν` over the united solution set of a regular
interval linear system. -/
theorem exists_isGreatest_unitedSolSet {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M) (ν : n) :
    ∃ u : ℝ, IsGreatest ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) u :=
  ((isCompact_unitedSolSet b hreg).image (continuous_apply ν)).exists_isGreatest
    ((unitedSolSet_nonempty b hreg).image _)

/-- Existence of a minimum for every coordinate `ν` over the symmetric solution set of a
symmetrically regular symmetric interval linear system. -/
theorem exists_isLeast_symSolSet {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (ν : n) :
    ∃ l : ℝ, IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) l :=
  ((isCompact_symSolSet b hreg).image (continuous_apply ν)).exists_isLeast
    ((symSolSet_nonempty b hAsym hreg).image _)

/-- Existence of a maximum for every coordinate `ν` over the symmetric solution set of a
symmetrically regular symmetric interval linear system. -/
theorem exists_isGreatest_symSolSet {A : Matrix n n RealInterval} (b : n → RealInterval)
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (ν : n) :
    ∃ u : ℝ, IsGreatest ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) u :=
  ((isCompact_symSolSet b hreg).image (continuous_apply ν)).exists_isGreatest
    ((symSolSet_nonempty b hAsym hreg).image _)

/-- Any point system `(M, v)` in `A × b` satisfies `l ≤ (M⁻¹ *ᵥ v) ν` when `l` is the
minimum coordinate value of `unitedSolSet A b`. -/
theorem le_inv_mulVec_of_isLeast_unitedSolSet {A : Matrix n n RealInterval}
    {b : n → RealInterval} {ν : n} {l : ℝ}
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M)
    (hl : IsLeast ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) l)
    {M : Matrix n n ℝ} {v : n → ℝ}
    (hM : ∀ i j, (A i j).mem (M i j)) (hv : ∀ i, (b i).mem (v i)) :
    l ≤ (M⁻¹ *ᵥ v) ν := by
  refine hl.2 ⟨M⁻¹ *ᵥ v, ?_, rfl⟩
  exact ⟨M, v, hM, hv, mulVec_inv_mulVec_of_isUnit (hreg M hM) v⟩

/-- Any point system `(M, v)` in `A × b` satisfies `(M⁻¹ *ᵥ v) ν ≤ u` when `u` is the
maximum coordinate value of `unitedSolSet A b`. -/
theorem inv_mulVec_le_of_isGreatest_unitedSolSet {A : Matrix n n RealInterval}
    {b : n → RealInterval} {ν : n} {u : ℝ}
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M)
    (hu : IsGreatest ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) u)
    {M : Matrix n n ℝ} {v : n → ℝ}
    (hM : ∀ i j, (A i j).mem (M i j)) (hv : ∀ i, (b i).mem (v i)) :
    (M⁻¹ *ᵥ v) ν ≤ u := by
  refine hu.2 ⟨M⁻¹ *ᵥ v, ?_, rfl⟩
  exact ⟨M, v, hM, hv, mulVec_inv_mulVec_of_isUnit (hreg M hM) v⟩

/-- Any symmetric point system `(M, v)` in `A × b` satisfies `l ≤ (M⁻¹ *ᵥ v) ν` when `l` is
the minimum coordinate value of `symSolSet A b`. -/
theorem le_inv_mulVec_of_isLeast_symSolSet {A : Matrix n n RealInterval}
    {b : n → RealInterval} {ν : n} {l : ℝ}
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (hl : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) l)
    {M : Matrix n n ℝ} {v : n → ℝ}
    (hM : ∀ i j, (A i j).mem (M i j)) (hMsym : M.IsSymm) (hv : ∀ i, (b i).mem (v i)) :
    l ≤ (M⁻¹ *ᵥ v) ν := by
  refine hl.2 ⟨M⁻¹ *ᵥ v, ?_, rfl⟩
  exact ⟨M, v, hM, hv, hMsym, mulVec_inv_mulVec_of_isUnit (hreg M hM hMsym) v⟩

/-- Any symmetric point system `(M, v)` in `A × b` satisfies `(M⁻¹ *ᵥ v) ν ≤ u` when `u` is
the maximum coordinate value of `symSolSet A b`. -/
theorem inv_mulVec_le_of_isGreatest_symSolSet {A : Matrix n n RealInterval}
    {b : n → RealInterval} {ν : n} {u : ℝ}
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (hu : IsGreatest ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) u)
    {M : Matrix n n ℝ} {v : n → ℝ}
    (hM : ∀ i j, (A i j).mem (M i j)) (hMsym : M.IsSymm) (hv : ∀ i, (b i).mem (v i)) :
    (M⁻¹ *ᵥ v) ν ≤ u := by
  refine hu.2 ⟨M⁻¹ *ᵥ v, ?_, rfl⟩
  exact ⟨M, v, hM, hv, hMsym, mulVec_inv_mulVec_of_isUnit (hreg M hM hMsym) v⟩

end CompactnessAndExtrema

/-! ### Cramer's rule and right-hand side corner attainment for symmetric systems -/

section UpdateVecHelper

private lemma update_eq_smul_single_add_update_zero {n : Type*} [DecidableEq n] (v : n → ℝ)
    (i : n) (t : ℝ) :
    Function.update v i t = t • Pi.single i (1 : ℝ) + Function.update v i 0 := by
  ext j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_apply, Function.update_apply,
    Pi.single_apply]
  split_ifs with h
  · simp
  · simp

private lemma corner_vec_mem {n : Type*} {b : n → RealInterval} {v : n → ℝ}
    (hv : ∀ i, v i = (b i).lo ∨ v i = (b i).hi) :
    ∀ i, (b i).mem (v i) := by
  intro i
  rcases hv i with h | h <;> rw [h]
  · exact (b i).mem_lo
  · exact (b i).mem_hi

end UpdateVecHelper

section CramerAndTheorem4

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cramer's rule coordinate formula for `M⁻¹ *ᵥ v` when `M` is invertible. -/
theorem cramer_coord_eq (M : Matrix n n ℝ) (hM : IsUnit M) (v : n → ℝ) (ν : n) :
    (M⁻¹ *ᵥ v) ν = (M.updateCol ν v).det / M.det := by
  have hdet_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdet : M.det ≠ 0 := hdet_unit.ne_zero
  have hmul : M⁻¹ *ᵥ (M *ᵥ M.cramer v) = M⁻¹ *ᵥ (M.det • v) := by
    rw [Matrix.mulVec_cramer]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet_unit, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hmul
  have hcoord : M.cramer v ν = M.det * (M⁻¹ *ᵥ v) ν := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul ν
  rw [Matrix.cramer_apply] at hcoord
  field_simp [hdet]
  linarith

private lemma adjugate_mulVec_single_apply (M : Matrix n n ℝ) (ν i : n) :
    (M.adjugate *ᵥ Pi.single i (1 : ℝ)) ν = M.adjugate ν i := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Explicit affine dependence of `(M⁻¹ *ᵥ Function.update v i t) ν` on the updated
right-hand side entry `t`, with numerator slope `M.adjugate ν i` and constant term
`(M.updateCol ν (Function.update v i 0)).det` independent of `v i`. -/
theorem inv_mulVec_update_eq_affine (M : Matrix n n ℝ) (hM : IsUnit M)
    (v : n → ℝ) (i ν : n) (t : ℝ) :
    (M⁻¹ *ᵥ Function.update v i t) ν =
      (M.adjugate ν i * t + (M.updateCol ν (Function.update v i 0)).det) / M.det := by
  rw [cramer_coord_eq M hM (Function.update v i t) ν, ← Matrix.cramer_apply,
    update_eq_smul_single_add_update_zero v i t, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cramer_eq_adjugate_mulVec,
    adjugate_mulVec_single_apply, Matrix.cramer_apply, mul_comm t]

/-- Existential form of the affine dependence of `(M⁻¹ *ᵥ Function.update v i t) ν` on
`t`, separating coefficients `ξ` and `η` independent of the `i`-th right-hand side entry. -/
theorem exists_cramer_affine_rhs (M : Matrix n n ℝ) (hM : IsUnit M)
    (v : n → ℝ) (i ν : n) :
    ∃ ξ η : ℝ, ∀ t : ℝ, (M⁻¹ *ᵥ Function.update v i t) ν = (ξ * t + η) / M.det :=
  ⟨M.adjugate ν i, (M.updateCol ν (Function.update v i 0)).det,
    fun t ↦ inv_mulVec_update_eq_affine M hM v i ν t⟩

private lemma affine_mem_Icc_min_max (a c lo hi t : ℝ) (hlo : lo ≤ t) (ht : t ≤ hi) :
    min (a * lo + c) (a * hi + c) ≤ a * t + c ∧
      a * t + c ≤ max (a * lo + c) (a * hi + c) := by
  rcases le_total 0 a with ha | ha
  · have h1 : a * lo + c ≤ a * t + c := by nlinarith
    have h2 : a * t + c ≤ a * hi + c := by nlinarith
    exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
  · have h1 : a * hi + c ≤ a * t + c := by nlinarith
    have h2 : a * t + c ≤ a * lo + c := by nlinarith
    exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩

private lemma exists_rhs_corner_rel (M : Matrix n n ℝ) (hM : IsUnit M)
    (b : n → RealInterval) (ν : n) (R : ℝ → ℝ → Prop) [IsTrans ℝ R]
    (hR : ∀ f₀ f₁ f : ℝ, min f₀ f₁ ≤ f → f ≤ max f₀ f₁ → R f₀ f ∨ R f₁ f)
    (s : Finset n) :
    ∀ v : n → ℝ, (∀ i, (b i).mem (v i)) →
      ∃ v' : n → ℝ, (∀ i, (b i).mem (v' i)) ∧
        (∀ i ∈ s, v' i = (b i).lo ∨ v' i = (b i).hi) ∧
        (∀ i ∉ s, v' i = v i) ∧
        R ((M⁻¹ *ᵥ v') ν) ((M⁻¹ *ᵥ v) ν) := by
  refine Finset.induction_on s ?_ ?_
  · intro v hv
    exact ⟨v, hv, fun i hi ↦ absurd hi (Finset.notMem_empty i), fun _ _ ↦ rfl, by
      have hm := min_le_left ((M⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν)
      have hM' := le_max_left ((M⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν)
      rcases hR ((M⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν) hm hM' with h | h <;> exact h⟩
  · intro i s hi ih v hv
    obtain ⟨ξ, η, haff⟩ := exists_cramer_affine_rhs M hM v i ν
    have ha : ∀ t : ℝ, (M⁻¹ *ᵥ Function.update v i t) ν = (ξ / M.det) * t + η / M.det := by
      intro t
      rw [haff t]
      ring
    have hvi : (b i).lo ≤ v i ∧ v i ≤ (b i).hi := (RealInterval.mem_def (b i) (v i)).mp (hv i)
    have hbounds := affine_mem_Icc_min_max (ξ / M.det) (η / M.det) (b i).lo (b i).hi (v i)
      hvi.1 hvi.2
    rw [← ha (b i).lo, ← ha (b i).hi, ← ha (v i), Function.update_eq_self] at hbounds
    have hchoice := hR _ _ _ hbounds.1 hbounds.2
    have hstep : ∃ e : ℝ, (e = (b i).lo ∨ e = (b i).hi) ∧ (b i).mem e ∧
        R ((M⁻¹ *ᵥ Function.update v i e) ν) ((M⁻¹ *ᵥ v) ν) := by
      rcases hchoice with hlo | hhi
      · exact ⟨(b i).lo, Or.inl rfl, (b i).mem_lo, hlo⟩
      · exact ⟨(b i).hi, Or.inr rfl, (b i).mem_hi, hhi⟩
    rcases hstep with ⟨e, he_end, he_mem, hRe⟩
    let w : n → ℝ := Function.update v i e
    have hw : ∀ j, (b j).mem (w j) := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [w] using he_mem
      · simpa [w, hji] using hv j
    obtain ⟨v', hv'_mem, hv'_corner, hv'_out, hRv'⟩ := ih w hw
    refine ⟨v', hv'_mem, ?_, ?_, IsTrans.trans _ _ _ hRv' hRe⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · rw [hv'_out j hi]
        simpa [w] using he_end
      · exact hv'_corner j hjs
    · intro j hj
      have hjs : j ∉ s := fun hs ↦ hj (Finset.mem_insert_of_mem hs)
      have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i s)
      rw [hv'_out j hjs]
      simp [w, hji]

/-- For any invertible matrix `M` and right-hand side `v ∈ b`, there exists an endpoint
right-hand side `v'` in `b` attaining a value no larger than `(M⁻¹ *ᵥ v) ν`. -/
theorem exists_rhs_corner_le_of_isUnit (M : Matrix n n ℝ) (hM : IsUnit M)
    (b : n → RealInterval) (ν : n) {v : n → ℝ} (hv : ∀ i, (b i).mem (v i)) :
    ∃ v' : n → ℝ, (∀ i, v' i = (b i).lo ∨ v' i = (b i).hi) ∧
      (M⁻¹ *ᵥ v') ν ≤ (M⁻¹ *ᵥ v) ν := by
  have hR : ∀ f₀ f₁ f : ℝ, min f₀ f₁ ≤ f → f ≤ max f₀ f₁ → f₀ ≤ f ∨ f₁ ≤ f := by
    intro f₀ f₁ f hmin _
    exact le_total f₀ f₁ |>.elim
      (fun h ↦ Or.inl (by simpa [min_eq_left h] using hmin))
      (fun h ↦ Or.inr (by simpa [min_eq_right h] using hmin))
  obtain ⟨v', -, hv'_corner, -, hle⟩ :=
    exists_rhs_corner_rel M hM b ν (· ≤ ·) hR Finset.univ v hv
  exact ⟨v', fun i ↦ hv'_corner i (Finset.mem_univ i), hle⟩

/-- For any invertible matrix `M` and right-hand side `v ∈ b`, there exists an endpoint
right-hand side `v'` in `b` attaining a value no smaller than `(M⁻¹ *ᵥ v) ν`. -/
theorem exists_rhs_corner_ge_of_isUnit (M : Matrix n n ℝ) (hM : IsUnit M)
    (b : n → RealInterval) (ν : n) {v : n → ℝ} (hv : ∀ i, (b i).mem (v i)) :
    ∃ v' : n → ℝ, (∀ i, v' i = (b i).lo ∨ v' i = (b i).hi) ∧
      (M⁻¹ *ᵥ v) ν ≤ (M⁻¹ *ᵥ v') ν := by
  have hR : ∀ f₀ f₁ f : ℝ, min f₀ f₁ ≤ f → f ≤ max f₀ f₁ → f₀ ≥ f ∨ f₁ ≥ f := by
    intro f₀ f₁ f _ hmax
    exact le_total f₀ f₁ |>.elim
      (fun h ↦ Or.inr (by simpa [max_eq_right h] using hmax))
      (fun h ↦ Or.inl (by simpa [max_eq_left h] using hmax))
  obtain ⟨v', -, hv'_corner, -, hge⟩ :=
    exists_rhs_corner_rel M hM b ν (· ≥ ·) hR Finset.univ v hv
  exact ⟨v', fun i ↦ hv'_corner i (Finset.mem_univ i), hge⟩

/-- Minimum coordinate attainment on `symSolSet A b` with a right-hand side vector composed
solely of interval endpoints of `b`. -/
theorem exists_rhs_corner_isLeast_symSolSet (A : Matrix n n RealInterval)
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (b : n → RealInterval) (ν : n) :
    ∃ (M_min : Matrix n n ℝ) (v_min : n → ℝ),
      (∀ i j, (A i j).mem (M_min i j)) ∧ M_min.IsSymm ∧
      (∀ i, v_min i = (b i).lo ∨ v_min i = (b i).hi) ∧
      IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) ((M_min⁻¹ *ᵥ v_min) ν) := by
  obtain ⟨l, hl⟩ := exists_isLeast_symSolSet b hAsym hreg ν
  obtain ⟨x, hx, hxl⟩ := hl.1
  rw [symSolSet_eq_iUnion_inv_mulVec b hreg] at hx
  obtain ⟨M, v, hM, hv, hMsym, rfl⟩ := hx
  obtain ⟨v_min, hv_corner, hv_le⟩ :=
    exists_rhs_corner_le_of_isUnit M (hreg M hM hMsym) b ν hv
  have hge : l ≤ (M⁻¹ *ᵥ v_min) ν :=
    le_inv_mulVec_of_isLeast_symSolSet hreg hl hM hMsym (corner_vec_mem hv_corner)
  have heq : (M⁻¹ *ᵥ v_min) ν = l := le_antisymm (hv_le.trans hxl.le) hge
  exact ⟨M, v_min, hM, hMsym, hv_corner, heq.symm ▸ hl⟩

/-- Maximum coordinate attainment on `symSolSet A b` with a right-hand side vector composed
solely of interval endpoints of `b`. -/
theorem exists_rhs_corner_isGreatest_symSolSet (A : Matrix n n RealInterval)
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (b : n → RealInterval) (ν : n) :
    ∃ (M_max : Matrix n n ℝ) (v_max : n → ℝ),
      (∀ i j, (A i j).mem (M_max i j)) ∧ M_max.IsSymm ∧
      (∀ i, v_max i = (b i).lo ∨ v_max i = (b i).hi) ∧
      IsGreatest ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) ((M_max⁻¹ *ᵥ v_max) ν) := by
  obtain ⟨u, hu⟩ := exists_isGreatest_symSolSet b hAsym hreg ν
  obtain ⟨x, hx, hxu⟩ := hu.1
  rw [symSolSet_eq_iUnion_inv_mulVec b hreg] at hx
  obtain ⟨M, v, hM, hv, hMsym, rfl⟩ := hx
  obtain ⟨v_max, hv_corner, hv_ge⟩ :=
    exists_rhs_corner_ge_of_isUnit M (hreg M hM hMsym) b ν hv
  have hle : (M⁻¹ *ᵥ v_max) ν ≤ u :=
    inv_mulVec_le_of_isGreatest_symSolSet hreg hu hM hMsym (corner_vec_mem hv_corner)
  have heq : (M⁻¹ *ᵥ v_max) ν = u := le_antisymm hle (hxu.symm.le.trans hv_ge)
  exact ⟨M, v_max, hM, hMsym, hv_corner, heq.symm ▸ hu⟩

/-- Simultaneous minimum and maximum coordinate attainment on `symSolSet A b` at symmetric
point matrices and endpoint right-hand side vectors. -/
theorem exists_rhs_corner_extrema_symSolSet (A : Matrix n n RealInterval)
    (hAsym : ∀ i j, A i j = A j i)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → M.IsSymm → IsUnit M)
    (b : n → RealInterval) (ν : n) :
    (∃ (M_min : Matrix n n ℝ) (v_min : n → ℝ),
      (∀ i j, (A i j).mem (M_min i j)) ∧ M_min.IsSymm ∧
      (∀ i, v_min i = (b i).lo ∨ v_min i = (b i).hi) ∧
      IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) ((M_min⁻¹ *ᵥ v_min) ν)) ∧
    (∃ (M_max : Matrix n n ℝ) (v_max : n → ℝ),
      (∀ i j, (A i j).mem (M_max i j)) ∧ M_max.IsSymm ∧
      (∀ i, v_max i = (b i).lo ∨ v_max i = (b i).hi) ∧
      IsGreatest ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) ((M_max⁻¹ *ᵥ v_max) ν)) :=
  ⟨exists_rhs_corner_isLeast_symSolSet A hAsym hreg b ν,
    exists_rhs_corner_isGreatest_symSolSet A hAsym hreg b ν⟩

end CramerAndTheorem4

/-! ### Beeck–Nickel theorem for regular interval linear systems -/

section BeeckNickel

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma affine_same_sign_of_ne_zero {α β lo hi : ℝ} (hle : lo ≤ hi)
    (hne : ∀ t ∈ Set.Icc lo hi, α * t + β ≠ 0) :
    0 < (α * lo + β) * (α * hi + β) := by
  have hdlo : α * lo + β ≠ 0 := hne lo ⟨le_rfl, hle⟩
  have hdhi : α * hi + β ≠ 0 := hne hi ⟨hle, le_rfl⟩
  by_contra hnonpos
  rw [not_lt] at hnonpos
  have hopp : (α * lo + β < 0 ∧ 0 < α * hi + β) ∨ (0 < α * lo + β ∧ α * hi + β < 0) := by
    rcases lt_or_gt_of_ne hdlo with h1 | h1 <;> rcases lt_or_gt_of_ne hdhi with h2 | h2
    · exfalso; linarith [mul_pos_of_neg_of_neg h1 h2]
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exfalso; linarith [mul_pos h1 h2]
  have hdiff : (α * hi + β) - (α * lo + β) ≠ 0 := by
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  let t₀ : ℝ := ((α * hi + β) * lo - (α * lo + β) * hi) / ((α * hi + β) - (α * lo + β))
  have ht₀_mem : t₀ ∈ Set.Icc lo hi := by
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpos : 0 < (α * hi + β) - (α * lo + β) := by linarith
      constructor
      · rw [le_div_iff₀ hpos]; nlinarith
      · rw [div_le_iff₀ hpos]; nlinarith
    · have hneg : (α * hi + β) - (α * lo + β) < 0 := by linarith
      constructor
      · rw [le_div_iff_of_neg hneg]; nlinarith
      · rw [div_le_iff_of_neg hneg]; nlinarith
  have ht₀_zero : α * t₀ + β = 0 := by
    dsimp [t₀]
    field_simp [hdiff]
    ring
  exact hne t₀ ht₀_mem ht₀_zero

private lemma affine_div_mem_Icc_min_max {α β γ δ lo hi t : ℝ} (hle : lo ≤ hi)
    (hne : ∀ s ∈ Set.Icc lo hi, α * s + β ≠ 0) (ht : t ∈ Set.Icc lo hi) :
    min ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) ≤
      (γ * t + δ) / (α * t + β) ∧
    (γ * t + δ) / (α * t + β) ≤
      max ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have htl : t = lo := le_antisymm ht.2 ht.1
    subst htl
    simp
  have hprod : 0 < (α * lo + β) * (α * hi + β) := affine_same_sign_of_ne_zero hlt.le hne
  have hdlo : α * lo + β ≠ 0 := hne lo ⟨le_rfl, hlt.le⟩
  have hdhi : α * hi + β ≠ 0 := hne hi ⟨hlt.le, le_rfl⟩
  have hdt : α * t + β ≠ 0 := hne t ht
  let lam : ℝ := (t - lo) / (hi - lo)
  have hden : 0 < hi - lo := sub_pos.mpr hlt
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht.1) hden.le
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right ht.2 lo)
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have ht_conv : t = (1 - lam) * lo + lam * hi := by
    dsimp [lam]; field_simp [hden.ne']; ring
  have hd_conv : α * t + β = (1 - lam) * (α * lo + β) + lam * (α * hi + β) := by
    rw [ht_conv]; ring
  have hn_conv : γ * t + δ = (1 - lam) * (γ * lo + δ) + lam * (γ * hi + δ) := by
    rw [ht_conv]; ring
  let w₁ : ℝ := (1 - lam) * (α * lo + β) / (α * t + β)
  let w₂ : ℝ := lam * (α * hi + β) / (α * t + β)
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    rw [← add_div, ← hd_conv, div_self hdt]
  have hw_nonneg : 0 ≤ w₁ ∧ 0 ≤ w₂ := by
    rcases lt_or_gt_of_ne hdlo with h1 | h1 <;> rcases lt_or_gt_of_ne hdhi with h2 | h2
    · have hdt_neg : α * t + β < 0 := by
        rcases eq_or_lt_of_le hlam0 with hlamz | hlam_pos
        · rw [hd_conv, ← hlamz]; linarith
        · have : (1 - lam) * (α * lo + β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1lam h1.le
          have : lam * (α * hi + β) < 0 := mul_neg_of_pos_of_neg hlam_pos h2
          linarith [hd_conv]
      exact ⟨div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h1lam h1.le) hdt_neg.le,
        div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hlam0 h2.le) hdt_neg.le⟩
    · exfalso; linarith [mul_neg_of_neg_of_pos h1 h2]
    · exfalso; linarith [mul_neg_of_pos_of_neg h1 h2]
    · have hdt_pos : 0 < α * t + β := by
        rcases eq_or_lt_of_le hlam0 with hlamz | hlam_pos
        · rw [hd_conv, ← hlamz]; linarith
        · have : 0 ≤ (1 - lam) * (α * lo + β) := mul_nonneg h1lam h1.le
          have : 0 < lam * (α * hi + β) := mul_pos hlam_pos h2
          linarith [hd_conv]
      exact ⟨div_nonneg (mul_nonneg h1lam h1.le) hdt_pos.le,
        div_nonneg (mul_nonneg hlam0 h2.le) hdt_pos.le⟩
  have hval : (γ * t + δ) / (α * t + β) =
      w₁ * ((γ * lo + δ) / (α * lo + β)) + w₂ * ((γ * hi + δ) / (α * hi + β)) := by
    dsimp [w₁, w₂]
    rw [hn_conv]
    have h1 : (1 - lam) * (α * lo + β) / (α * t + β) * ((γ * lo + δ) / (α * lo + β)) =
        (1 - lam) * (γ * lo + δ) / (α * t + β) := by
      field_simp
    have h2 : lam * (α * hi + β) / (α * t + β) * ((γ * hi + δ) / (α * hi + β)) =
        lam * (γ * hi + δ) / (α * t + β) := by
      field_simp
    rw [h1, h2, ← add_div]
  have hm1 : min ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) ≤
      (γ * lo + δ) / (α * lo + β) := min_le_left _ _
  have hm2 : min ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) ≤
      (γ * hi + δ) / (α * hi + β) := min_le_right _ _
  have hM1 : (γ * lo + δ) / (α * lo + β) ≤
      max ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) := le_max_left _ _
  have hM2 : (γ * hi + δ) / (α * hi + β) ≤
      max ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) := le_max_right _ _
  rw [hval]
  constructor
  · calc min ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β))
        = (w₁ + w₂) * min ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) := by
          rw [hw_sum, one_mul]
      _ = w₁ * min ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) +
          w₂ * min ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) :=
          add_mul _ _ _
      _ ≤ w₁ * ((γ * lo + δ) / (α * lo + β)) + w₂ * ((γ * hi + δ) / (α * hi + β)) :=
          add_le_add (mul_le_mul_of_nonneg_left hm1 hw_nonneg.1)
            (mul_le_mul_of_nonneg_left hm2 hw_nonneg.2)
  · calc w₁ * ((γ * lo + δ) / (α * lo + β)) + w₂ * ((γ * hi + δ) / (α * hi + β))
        ≤ w₁ * max ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) +
          w₂ * max ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) :=
          add_le_add (mul_le_mul_of_nonneg_left hM1 hw_nonneg.1)
            (mul_le_mul_of_nonneg_left hM2 hw_nonneg.2)
      _ = (w₁ + w₂) * max ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) :=
          (add_mul _ _ _).symm
      _ = max ((γ * lo + δ) / (α * lo + β)) ((γ * hi + δ) / (α * hi + β)) := by
          rw [hw_sum, one_mul]

end BeeckNickel

section UpdateEntryHelpers

variable {n : Type*} [DecidableEq n]

private abbrev updateEntry (M : Matrix n n ℝ) (k l : n) (t : ℝ) : Matrix n n ℝ :=
  M.updateRow k (Function.update (M.row k) l t)

@[simp]
private lemma updateEntry_apply_self (M : Matrix n n ℝ) (k l : n) (t : ℝ) :
    updateEntry M k l t k l = t := by
  simp [updateEntry]

private lemma updateEntry_apply_ne (M : Matrix n n ℝ) {k l i j : n} (h : (i, j) ≠ (k, l))
    (t : ℝ) :
    updateEntry M k l t i j = M i j := by
  by_cases hik : i = k
  · subst hik
    have hjl : j ≠ l := fun hj ↦ h (by simp [hj])
    simp [updateEntry, hjl, Matrix.row]
  · simp [updateEntry, hik]

private lemma updateEntry_eq_self (M : Matrix n n ℝ) (k l : n) :
    updateEntry M k l (M k l) = M := by
  ext i j
  by_cases hij : (i, j) = (k, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
    exact updateEntry_apply_self M i j (M i j)
  · exact updateEntry_apply_ne M hij (M k l)

private lemma updateEntry_mem {A : Matrix n n RealInterval} {M : Matrix n n ℝ}
    (hM : ∀ i j, (A i j).mem (M i j)) {k l : n} {t : ℝ} (ht : (A k l).mem t) :
    ∀ i j, (A i j).mem (updateEntry M k l t i j) := by
  intro i j
  by_cases hij : (i, j) = (k, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
    simpa [updateEntry_apply_self] using ht
  · rw [updateEntry_apply_ne M hij t]
    exact hM i j

private lemma updateEntry_eq_updateRow_affine (M : Matrix n n ℝ) (k l : n) (t : ℝ) :
    updateEntry M k l t =
      M.updateRow k (t • Pi.single l (1 : ℝ) + Function.update (M.row k) l 0) := by
  rw [← update_eq_smul_single_add_update_zero (M.row k) l t]

end UpdateEntryHelpers

section BeeckNickelMain

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma det_updateEntry_affine (M : Matrix n n ℝ) (k l : n) :
    ∃ α β : ℝ, ∀ t : ℝ, (updateEntry M k l t).det = α * t + β := by
  refine ⟨(M.updateRow k (Pi.single l (1 : ℝ))).det,
    (M.updateRow k (Function.update (M.row k) l 0)).det, fun t ↦ ?_⟩
  rw [updateEntry_eq_updateRow_affine, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

private lemma det_updateCol_updateEntry_affine (M : Matrix n n ℝ) (k l ν : n) (v : n → ℝ) :
    ∃ γ δ : ℝ, ∀ t : ℝ, ((updateEntry M k l t).updateCol ν v).det = γ * t + δ := by
  by_cases hlν : l = ν
  · subst hlν
    refine ⟨0, (M.updateCol l v).det, fun t ↦ ?_⟩
    have hEq : (updateEntry M k l t).updateCol l v = M.updateCol l v := by
      ext i j
      by_cases hj : j = l
      · subst hj; simp [Matrix.updateCol_self]
      · have hij : (i, j) ≠ (k, l) := fun h ↦ hj (congrArg Prod.snd h)
        rw [Matrix.updateCol_ne hj, Matrix.updateCol_ne hj, updateEntry_apply_ne M hij t]
    rw [hEq, zero_mul, zero_add]
  · refine ⟨((M.updateCol ν v).updateRow k (Pi.single l (1 : ℝ))).det,
      ((M.updateCol ν v).updateRow k (Function.update ((M.updateCol ν v).row k) l 0)).det,
      fun t ↦ ?_⟩
    have hEq : (updateEntry M k l t).updateCol ν v =
        (M.updateCol ν v).updateRow k
          (t • Pi.single l (1 : ℝ) + Function.update ((M.updateCol ν v).row k) l 0) := by
      ext i j
      rw [← update_eq_smul_single_add_update_zero ((M.updateCol ν v).row k) l t]
      by_cases hik : i = k
      · subst hik
        rw [Matrix.updateRow_self]
        by_cases hjl : j = l
        · subst hjl
          rw [Matrix.updateCol_ne hlν, updateEntry_apply_self, Function.update_self]
        · rw [Function.update_of_ne hjl]
          by_cases hjν : j = ν
          · subst hjν; simp [Matrix.updateCol_self]
          · have hij : (i, j) ≠ (i, l) := fun h ↦ hjl (congrArg Prod.snd h)
            simp [Matrix.updateCol_ne hjν, updateEntry_apply_ne M hij t, Matrix.row]
      · rw [Matrix.updateRow_ne hik]
        by_cases hjν : j = ν
        · subst hjν; simp [Matrix.updateCol_self]
        · have hij : (i, j) ≠ (k, l) := fun h ↦ hik (congrArg Prod.fst h)
          rw [Matrix.updateCol_ne hjν, Matrix.updateCol_ne hjν, updateEntry_apply_ne M hij t]
    rw [hEq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    ring

/-- Rank-1 entry perturbation interval enclosure: varying a single entry `M k l` across
`A k l` in a regular interval matrix `A` keeps `(M(t)⁻¹ *ᵥ v) ν` between its values at the
endpoints `(A k l).lo` and `(A k l).hi`. -/
theorem inv_mulVec_updateEntry_mem_Icc_min_max {A : Matrix n n RealInterval}
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M)
    {M : Matrix n n ℝ} (hM : ∀ i j, (A i j).mem (M i j))
    (v : n → ℝ) (k l ν : n) {t : ℝ} (ht : (A k l).mem t) :
    min (((M.updateRow k (Function.update (M.row k) l (A k l).lo))⁻¹ *ᵥ v) ν)
        (((M.updateRow k (Function.update (M.row k) l (A k l).hi))⁻¹ *ᵥ v) ν) ≤
      (((M.updateRow k (Function.update (M.row k) l t))⁻¹ *ᵥ v) ν) ∧
    (((M.updateRow k (Function.update (M.row k) l t))⁻¹ *ᵥ v) ν) ≤
      max (((M.updateRow k (Function.update (M.row k) l (A k l).lo))⁻¹ *ᵥ v) ν)
        (((M.updateRow k (Function.update (M.row k) l (A k l).hi))⁻¹ *ᵥ v) ν) := by
  obtain ⟨α, β, hdet⟩ := det_updateEntry_affine M k l
  obtain ⟨γ, δ, hnum⟩ := det_updateCol_updateEntry_affine M k l ν v
  have hunit : ∀ s ∈ Set.Icc (A k l).lo (A k l).hi, IsUnit (updateEntry M k l s) := by
    intro s hs
    exact hreg (updateEntry M k l s)
      (updateEntry_mem hM ((RealInterval.mem_Icc_iff (A k l) s).mpr hs))
  have hne : ∀ s ∈ Set.Icc (A k l).lo (A k l).hi, α * s + β ≠ 0 := by
    intro s hs
    rw [← hdet s]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (hunit s hs)).ne_zero
  have hlo_unit := hunit (A k l).lo ⟨le_rfl, (A k l).le⟩
  have hhi_unit := hunit (A k l).hi ⟨(A k l).le, le_rfl⟩
  have ht_Icc : t ∈ Set.Icc (A k l).lo (A k l).hi := (RealInterval.mem_Icc_iff (A k l) t).mp ht
  have ht_unit := hunit t ht_Icc
  have hcoord : ∀ (s : ℝ) (hs_unit : IsUnit (updateEntry M k l s)),
      ((M.updateRow k (Function.update (M.row k) l s))⁻¹ *ᵥ v) ν =
        (γ * s + δ) / (α * s + β) := by
    intro s hs_unit
    exact (cramer_coord_eq (updateEntry M k l s) hs_unit v ν).trans (by rw [hnum s, hdet s])
  have hlo := hcoord (A k l).lo hlo_unit
  have hhi := hcoord (A k l).hi hhi_unit
  have ht_eq := hcoord t ht_unit
  have hres := affine_div_mem_Icc_min_max (γ := γ) (δ := δ) (A k l).le hne ht_Icc
  exact ⟨(congrArg₂ min hlo hhi).trans_le (hres.1.trans_eq ht_eq.symm),
    ht_eq.trans_le (hres.2.trans_eq (congrArg₂ max hlo hhi).symm)⟩

private lemma exists_matrix_corner_rel {A : Matrix n n RealInterval}
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M)
    (v : n → ℝ) (ν : n) (R : ℝ → ℝ → Prop) [IsTrans ℝ R]
    (hR : ∀ f₀ f₁ f : ℝ, min f₀ f₁ ≤ f → f ≤ max f₀ f₁ → R f₀ f ∨ R f₁ f)
    (s : Finset (n × n)) :
    ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) →
      ∃ M' : Matrix n n ℝ, (∀ i j, (A i j).mem (M' i j)) ∧
        (∀ p ∈ s, M' p.1 p.2 = (A p.1 p.2).lo ∨ M' p.1 p.2 = (A p.1 p.2).hi) ∧
        (∀ p ∉ s, M' p.1 p.2 = M p.1 p.2) ∧
        R ((M'⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν) := by
  refine Finset.induction_on s ?_ ?_
  · intro M hM
    exact ⟨M, hM, fun p hp ↦ absurd hp (Finset.notMem_empty p), fun _ _ ↦ rfl, by
      have hm := min_le_left ((M⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν)
      have hM' := le_max_left ((M⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν)
      rcases hR ((M⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν) hm hM' with h | h <;> exact h⟩
  · intro ⟨k, l⟩ s hkl ih M hM
    have hbounds := inv_mulVec_updateEntry_mem_Icc_min_max hreg hM v k l ν (hM k l)
    have hself : M.updateRow k (Function.update (M.row k) l (M k l)) = M :=
      updateEntry_eq_self M k l
    have hself_val :
        ((M.updateRow k (Function.update (M.row k) l (M k l)))⁻¹ *ᵥ v) ν = (M⁻¹ *ᵥ v) ν :=
      congrArg (fun X : Matrix n n ℝ ↦ (X⁻¹ *ᵥ v) ν) hself
    have hchoice := hR _ _ _ (hbounds.1.trans_eq hself_val) (hself_val.symm.trans_le hbounds.2)
    have hstep : ∃ e : ℝ, (e = (A k l).lo ∨ e = (A k l).hi) ∧ (A k l).mem e ∧
        R (((updateEntry M k l e)⁻¹ *ᵥ v) ν) ((M⁻¹ *ᵥ v) ν) := by
      rcases hchoice with hlo | hhi
      · exact ⟨(A k l).lo, Or.inl rfl, (A k l).mem_lo, hlo⟩
      · exact ⟨(A k l).hi, Or.inr rfl, (A k l).mem_hi, hhi⟩
    rcases hstep with ⟨e, he_end, he_mem, hRe⟩
    let M₁ : Matrix n n ℝ := updateEntry M k l e
    have hM₁ : ∀ i j, (A i j).mem (M₁ i j) := updateEntry_mem hM he_mem
    obtain ⟨M', hM'_mem, hM'_corner, hM'_out, hRM'⟩ := ih M₁ hM₁
    refine ⟨M', hM'_mem, ?_, ?_, IsTrans.trans _ _ _ hRM' hRe⟩
    · intro ⟨i, j⟩ hp
      rcases Finset.mem_insert.mp hp with hp_eq | hps
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
        rw [hM'_out (i, j) hkl]
        simpa [M₁, updateEntry_apply_self] using he_end
      · exact hM'_corner (i, j) hps
    · intro ⟨i, j⟩ hp
      have hps : (i, j) ∉ s := fun hs ↦ hp (Finset.mem_insert_of_mem hs)
      have hne : (i, j) ≠ (k, l) := fun h ↦ hp (h ▸ Finset.mem_insert_self (k, l) s)
      rw [hM'_out (i, j) hps]
      exact updateEntry_apply_ne M hne e

/-- For any point matrix `M ∈ A` and vector `v`, there exists an endpoint matrix `M'` in `A`
attaining a value no larger than `(M⁻¹ *ᵥ v) ν`. -/
theorem exists_matrix_corner_le_of_regular {A : Matrix n n RealInterval}
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M)
    (v : n → ℝ) (ν : n) {M : Matrix n n ℝ} (hM : ∀ i j, (A i j).mem (M i j)) :
    ∃ M' : Matrix n n ℝ, (∀ i j, M' i j = (A i j).lo ∨ M' i j = (A i j).hi) ∧
      (M'⁻¹ *ᵥ v) ν ≤ (M⁻¹ *ᵥ v) ν := by
  have hR : ∀ f₀ f₁ f : ℝ, min f₀ f₁ ≤ f → f ≤ max f₀ f₁ → f₀ ≤ f ∨ f₁ ≤ f := by
    intro f₀ f₁ f hmin _
    exact le_total f₀ f₁ |>.elim
      (fun h ↦ Or.inl (by simpa [min_eq_left h] using hmin))
      (fun h ↦ Or.inr (by simpa [min_eq_right h] using hmin))
  obtain ⟨M', -, hM'_corner, -, hle⟩ :=
    exists_matrix_corner_rel hreg v ν (· ≤ ·) hR Finset.univ M hM
  exact ⟨M', fun i j ↦ hM'_corner (i, j) (Finset.mem_univ (i, j)), hle⟩

/-- For any point matrix `M ∈ A` and vector `v`, there exists an endpoint matrix `M'` in `A`
attaining a value no smaller than `(M⁻¹ *ᵥ v) ν`. -/
theorem exists_matrix_corner_ge_of_regular {A : Matrix n n RealInterval}
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M)
    (v : n → ℝ) (ν : n) {M : Matrix n n ℝ} (hM : ∀ i j, (A i j).mem (M i j)) :
    ∃ M' : Matrix n n ℝ, (∀ i j, M' i j = (A i j).lo ∨ M' i j = (A i j).hi) ∧
      (M⁻¹ *ᵥ v) ν ≤ (M'⁻¹ *ᵥ v) ν := by
  have hR : ∀ f₀ f₁ f : ℝ, min f₀ f₁ ≤ f → f ≤ max f₀ f₁ → f₀ ≥ f ∨ f₁ ≥ f := by
    intro f₀ f₁ f _ hmax
    exact le_total f₀ f₁ |>.elim
      (fun h ↦ Or.inr (by simpa [max_eq_right h] using hmax))
      (fun h ↦ Or.inl (by simpa [max_eq_left h] using hmax))
  obtain ⟨M', -, hM'_corner, -, hge⟩ :=
    exists_matrix_corner_rel hreg v ν (· ≥ ·) hR Finset.univ M hM
  exact ⟨M', fun i j ↦ hM'_corner (i, j) (Finset.mem_univ (i, j)), hge⟩

end BeeckNickelMain

section CornerMatrixMem

private lemma corner_matrix_mem {n : Type*} {A : Matrix n n RealInterval} {M : Matrix n n ℝ}
    (hM : ∀ i j, M i j = (A i j).lo ∨ M i j = (A i j).hi) :
    ∀ i j, (A i j).mem (M i j) := by
  intro i j
  rcases hM i j with h | h <;> rw [h]
  · exact (A i j).mem_lo
  · exact (A i j).mem_hi

end CornerMatrixMem

section BeeckNickelTheorems

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Minimum coordinate attainment on `unitedSolSet A b` at a corner system `(M_min, v_min)`
constructed from the endpoints of `A` and `b`. -/
theorem exists_corner_isLeast_unitedSolSet (A : Matrix n n RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M)
    (b : n → RealInterval) (ν : n) :
    ∃ (M_min : Matrix n n ℝ) (v_min : n → ℝ),
      (∀ i j, M_min i j = (A i j).lo ∨ M_min i j = (A i j).hi) ∧
      (∀ i, v_min i = (b i).lo ∨ v_min i = (b i).hi) ∧
      IsLeast ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) ((M_min⁻¹ *ᵥ v_min) ν) := by
  obtain ⟨l, hl⟩ := exists_isLeast_unitedSolSet b hreg ν
  obtain ⟨x, hx, hxl⟩ := hl.1
  rw [unitedSolSet_eq_iUnion_inv_mulVec b hreg] at hx
  obtain ⟨M, v, hM, hv, rfl⟩ := hx
  obtain ⟨M_min, hM_corner, hM_le⟩ := exists_matrix_corner_le_of_regular hreg v ν hM
  have hM_mem := corner_matrix_mem hM_corner
  obtain ⟨v_min, hv_corner, hv_le⟩ :=
    exists_rhs_corner_le_of_isUnit M_min (hreg M_min hM_mem) b ν hv
  have hge : l ≤ (M_min⁻¹ *ᵥ v_min) ν :=
    le_inv_mulVec_of_isLeast_unitedSolSet hreg hl hM_mem (corner_vec_mem hv_corner)
  have heq : (M_min⁻¹ *ᵥ v_min) ν = l := le_antisymm ((hv_le.trans hM_le).trans hxl.le) hge
  exact ⟨M_min, v_min, hM_corner, hv_corner, heq.symm ▸ hl⟩

/-- Maximum coordinate attainment on `unitedSolSet A b` at a corner system `(M_max, v_max)`
constructed from the endpoints of `A` and `b`. -/
theorem exists_corner_isGreatest_unitedSolSet (A : Matrix n n RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M)
    (b : n → RealInterval) (ν : n) :
    ∃ (M_max : Matrix n n ℝ) (v_max : n → ℝ),
      (∀ i j, M_max i j = (A i j).lo ∨ M_max i j = (A i j).hi) ∧
      (∀ i, v_max i = (b i).lo ∨ v_max i = (b i).hi) ∧
      IsGreatest ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) ((M_max⁻¹ *ᵥ v_max) ν) := by
  obtain ⟨u, hu⟩ := exists_isGreatest_unitedSolSet b hreg ν
  obtain ⟨x, hx, hxu⟩ := hu.1
  rw [unitedSolSet_eq_iUnion_inv_mulVec b hreg] at hx
  obtain ⟨M, v, hM, hv, rfl⟩ := hx
  obtain ⟨M_max, hM_corner, hM_ge⟩ := exists_matrix_corner_ge_of_regular hreg v ν hM
  have hM_mem := corner_matrix_mem hM_corner
  obtain ⟨v_max, hv_corner, hv_ge⟩ :=
    exists_rhs_corner_ge_of_isUnit M_max (hreg M_max hM_mem) b ν hv
  have hle : (M_max⁻¹ *ᵥ v_max) ν ≤ u :=
    inv_mulVec_le_of_isGreatest_unitedSolSet hreg hu hM_mem (corner_vec_mem hv_corner)
  have heq : (M_max⁻¹ *ᵥ v_max) ν = u :=
    le_antisymm hle ((hxu.symm.le.trans hM_ge).trans hv_ge)
  exact ⟨M_max, v_max, hM_corner, hv_corner, heq.symm ▸ hu⟩

/-- Simultaneous minimum and maximum coordinate attainment on `unitedSolSet A b` at corner
point systems constructed from the endpoints of `A` and `b`. -/
theorem exists_corner_extrema_unitedSolSet (A : Matrix n n RealInterval)
    (hreg : ∀ M : Matrix n n ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M)
    (b : n → RealInterval) (ν : n) :
    (∃ (M_min : Matrix n n ℝ) (v_min : n → ℝ),
      (∀ i j, M_min i j = (A i j).lo ∨ M_min i j = (A i j).hi) ∧
      (∀ i, v_min i = (b i).lo ∨ v_min i = (b i).hi) ∧
      IsLeast ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) ((M_min⁻¹ *ᵥ v_min) ν)) ∧
    (∃ (M_max : Matrix n n ℝ) (v_max : n → ℝ),
      (∀ i j, M_max i j = (A i j).lo ∨ M_max i j = (A i j).hi) ∧
      (∀ i, v_max i = (b i).lo ∨ v_max i = (b i).hi) ∧
      IsGreatest ((fun x : n → ℝ ↦ x ν) '' unitedSolSet A b) ((M_max⁻¹ *ᵥ v_max) ν)) :=
  ⟨exists_corner_isLeast_unitedSolSet A hreg b ν,
    exists_corner_isGreatest_unitedSolSet A hreg b ν⟩

end BeeckNickelTheorems

/-! ### Failure of matrix endpoint splitting under symmetry and `2 × 2` benchmark -/

section SymmetricCounterexample

/-- Concrete symmetric regular `2 × 2` interval matrix with diagonal `[1, 1]` and off-diagonal
`[-1/2, 1/2]`. -/
noncomputable def symExMatrix : Matrix (Fin 2) (Fin 2) RealInterval :=
  Matrix.of fun i j ↦
    if i = j then RealInterval.singleton 1 else ⟨-1 / 2, 1 / 2, by norm_num⟩

/-- Concrete `2 × 2` interval right-hand side vector `([0, 0], [1, 1])ᵀ`. -/
noncomputable def symExRhs : Fin 2 → RealInterval :=
  fun i ↦ if i = 0 then RealInterval.singleton 0 else RealInterval.singleton 1

private lemma symExMatrix_symm (i j : Fin 2) : symExMatrix i j = symExMatrix j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma symExMatrix_regular (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ i j, (symExMatrix i j).mem (M i j)) : IsUnit M := by
  have h00 : M 0 0 = 1 := by simpa [symExMatrix] using hM 0 0
  have h11 : M 1 1 = 1 := by simpa [symExMatrix] using hM 1 1
  have h01 : -1 / 2 ≤ M 0 1 ∧ M 0 1 ≤ 1 / 2 := by
    simpa [symExMatrix, RealInterval.mem_def] using hM 0 1
  have h10 : -1 / 2 ≤ M 1 0 ∧ M 1 0 ≤ 1 / 2 := by
    simpa [symExMatrix, RealInterval.mem_def] using hM 1 0
  have hdet_pos : 0 < M.det := by
    rw [Matrix.det_fin_two, h00, h11]
    nlinarith [h01.1, h01.2, h10.1, h10.2]
  exact (Matrix.isUnit_iff_isUnit_det M).mpr hdet_pos.ne'.isUnit

private lemma symEx_mulVec_coords {M : Matrix (Fin 2) (Fin 2) ℝ} {x v : Fin 2 → ℝ}
    (hM : ∀ i j, (symExMatrix i j).mem (M i j))
    (hv : ∀ i, (symExRhs i).mem (v i))
    (hMx : M *ᵥ x = v) :
    (1 - M 0 1 * M 1 0) * x 1 = 1 ∧
      -1 / 2 ≤ M 0 1 ∧ M 0 1 ≤ 1 / 2 ∧
      -1 / 2 ≤ M 1 0 ∧ M 1 0 ≤ 1 / 2 := by
  have h00 : M 0 0 = 1 := by simpa [symExMatrix] using hM 0 0
  have h11 : M 1 1 = 1 := by simpa [symExMatrix] using hM 1 1
  have h01 : -1 / 2 ≤ M 0 1 ∧ M 0 1 ≤ 1 / 2 := by
    simpa [symExMatrix, RealInterval.mem_def] using hM 0 1
  have h10 : -1 / 2 ≤ M 1 0 ∧ M 1 0 ≤ 1 / 2 := by
    simpa [symExMatrix, RealInterval.mem_def] using hM 1 0
  have hv0 : v 0 = 0 := by simpa [symExRhs] using hv 0
  have hv1 : v 1 = 1 := by simpa [symExRhs] using hv 1
  have eq0 : M 0 0 * x 0 + M 0 1 * x 1 = v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMx 0
  have eq1 : M 1 0 * x 0 + M 1 1 * x 1 = v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMx 1
  rw [h00, hv0] at eq0
  rw [h11, hv1] at eq1
  have hx0 : x 0 = -(M 0 1 * x 1) := by linarith
  have hx1 : M 1 0 * (-(M 0 1 * x 1)) + x 1 = (1 - M 0 1 * M 1 0) * x 1 := by ring
  rw [hx0, one_mul] at eq1
  exact ⟨by linarith, h01.1, h01.2, h10.1, h10.2⟩

private lemma symEx_mem_united_of_offDiag (a b : ℝ) (ha : -1 / 2 ≤ a ∧ a ≤ 1 / 2)
    (hb : -1 / 2 ≤ b ∧ b ≤ 1 / 2) {x : Fin 2 → ℝ}
    (hx0 : x 0 + a * x 1 = 0) (hx1 : b * x 0 + x 1 = 1) :
    x ∈ unitedSolSet symExMatrix symExRhs := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 then a else b
  refine ⟨M, ![0, 1], ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [M, symExMatrix, RealInterval.mem_def] <;>
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · intro i
    fin_cases i <;> simp [symExRhs]
  · ext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0, hx1]

private lemma symEx_symSolSet_isLeast :
    IsLeast ((fun x : Fin 2 → ℝ ↦ x 1) '' symSolSet symExMatrix symExRhs) 1 := by
  refine ⟨⟨fun i ↦ if i = 0 then 0 else 1, ?_, rfl⟩, ?_⟩
  · refine ⟨1, fun i ↦ if i = 0 then 0 else 1, ?_, ?_, Matrix.isSymm_one, Matrix.one_mulVec _⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [symExMatrix, RealInterval.mem_def] <;> norm_num
    · intro i
      fin_cases i <;> simp [symExRhs]
  · rintro y ⟨x, ⟨M, v, hM, hv, hMsym, hMx⟩, rfl⟩
    obtain ⟨heq, h01l, h01r, -, -⟩ := symEx_mulVec_coords hM hv hMx
    have hsym : M 1 0 = M 0 1 := hMsym.apply 0 1
    rw [hsym] at heq
    have hpos : 0 < 1 - M 0 1 * M 0 1 := by nlinarith
    have hle1 : 1 - M 0 1 * M 0 1 ≤ 1 := by nlinarith
    nlinarith

/-- Non-attainment counterexample for symmetric endpoint splitting: there exist a symmetric
regular `2 × 2` interval matrix `A`, an interval vector `b`, and a coordinate index `ν` such that
no symmetric corner system `(M, v)` attains the minimum of `x ν` over `symSolSet A b`. -/
theorem not_forall_corner_attained_symSolSet :
    ∃ (A : Matrix (Fin 2) (Fin 2) RealInterval) (b : Fin 2 → RealInterval) (ν : Fin 2),
      (∀ i j, A i j = A j i) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, (A i j).mem (M i j)) → IsUnit M) ∧
      ¬ ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
        (∀ i j, (A i j).mem (M i j)) ∧ M.IsSymm ∧
        (∀ i j, M i j = (A i j).lo ∨ M i j = (A i j).hi) ∧
        (∀ i, v i = (b i).lo ∨ v i = (b i).hi) ∧
        IsLeast ((fun x : Fin 2 → ℝ ↦ x ν) '' symSolSet A b) ((M⁻¹ *ᵥ v) ν) := by
  refine ⟨symExMatrix, symExRhs, 1, symExMatrix_symm, symExMatrix_regular, ?_⟩
  rintro ⟨M, v, hM, hMsym, hM_corner, hv_corner, hleast⟩
  have heq_min : (M⁻¹ *ᵥ v) 1 = 1 := hleast.unique symEx_symSolSet_isLeast
  have hMx : M *ᵥ (M⁻¹ *ᵥ v) = v := mulVec_inv_mulVec_of_isUnit (symExMatrix_regular M hM) v
  obtain ⟨heq, -, -, -, -⟩ := symEx_mulVec_coords hM (corner_vec_mem hv_corner) hMx
  have hsym : M 1 0 = M 0 1 := hMsym.apply 0 1
  have hc01 : M 0 1 = -1 / 2 ∨ M 0 1 = 1 / 2 := by
    simpa [symExMatrix] using hM_corner 0 1
  rw [hsym, heq_min, mul_one] at heq
  rcases hc01 with h | h <;> rw [h] at heq <;> norm_num at heq

/-- Concrete `2 × 2` benchmark comparing `unitedSolSet` and `symSolSet` on the same symmetric
regular system: `unitedSolSet` attains its coordinate minimum `4 / 5` at an asymmetric corner
matrix, while `symSolSet` has strictly larger minimum `1` (attained in the interior) and both
sets share the coordinate maximum `4 / 3`. -/
theorem symEx_united_vs_sym_benchmark :
    IsLeast ((fun x : Fin 2 → ℝ ↦ x 1) '' unitedSolSet symExMatrix symExRhs) (4 / 5) ∧
    IsLeast ((fun x : Fin 2 → ℝ ↦ x 1) '' symSolSet symExMatrix symExRhs) 1 ∧
    IsGreatest ((fun x : Fin 2 → ℝ ↦ x 1) '' unitedSolSet symExMatrix symExRhs) (4 / 3) ∧
    IsGreatest ((fun x : Fin 2 → ℝ ↦ x 1) '' symSolSet symExMatrix symExRhs) (4 / 3) := by
  have hmem_min : ![2 / 5, 4 / 5] ∈ unitedSolSet symExMatrix symExRhs :=
    symEx_mem_united_of_offDiag (-1 / 2) (1 / 2) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (x := ![2 / 5, 4 / 5]) (by norm_num) (by norm_num)
  have hmem_max : ![-2 / 3, 4 / 3] ∈ unitedSolSet symExMatrix symExRhs :=
    symEx_mem_united_of_offDiag (1 / 2) (1 / 2) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (x := ![-2 / 3, 4 / 3]) (by norm_num) (by norm_num)
  refine ⟨?_, symEx_symSolSet_isLeast, ?_, ?_⟩
  · refine ⟨⟨![2 / 5, 4 / 5], hmem_min, rfl⟩, ?_⟩
    rintro y ⟨x, ⟨M, v, hM, hv, hMx⟩, rfl⟩
    obtain ⟨heq, h01l, h01r, h10l, h10r⟩ := symEx_mulVec_coords hM hv hMx
    have hpos : 0 < 1 - M 0 1 * M 1 0 := by nlinarith
    have hle : 1 - M 0 1 * M 1 0 ≤ 5 / 4 := by nlinarith
    nlinarith
  · refine ⟨⟨![-2 / 3, 4 / 3], hmem_max, rfl⟩, ?_⟩
    rintro y ⟨x, ⟨M, v, hM, hv, hMx⟩, rfl⟩
    obtain ⟨heq, h01l, h01r, h10l, h10r⟩ := symEx_mulVec_coords hM hv hMx
    have hge : 3 / 4 ≤ 1 - M 0 1 * M 1 0 := by nlinarith
    nlinarith
  · refine ⟨⟨![-2 / 3, 4 / 3], ?_, rfl⟩, ?_⟩
    · refine ⟨Matrix.of fun i j ↦ if i = j then 1 else (1 / 2 : ℝ), ![0, 1], ?_, ?_,
        Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [symExMatrix, RealInterval.mem_def] <;> norm_num
      · intro i
        fin_cases i <;> simp [symExRhs]
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · rintro y ⟨x, ⟨M, v, hM, hv, -, hMx⟩, rfl⟩
      obtain ⟨heq, h01l, h01r, h10l, h10r⟩ := symEx_mulVec_coords hM hv hMx
      have hge : 3 / 4 ≤ 1 - M 0 1 * M 1 0 := by nlinarith
      nlinarith

/-- Entrywise formula for `symExMatrix`. -/
theorem symExMatrix_apply (i j : Fin 2) :
    symExMatrix i j =
      if i = j then RealInterval.singleton 1 else ⟨-1 / 2, 1 / 2, by norm_num⟩ := rfl

/-- Coordinatewise formula for `symExRhs`. -/
theorem symExRhs_apply (i : Fin 2) :
    symExRhs i = if i = 0 then RealInterval.singleton 0 else RealInterval.singleton 1 := rfl

/-- `symExMatrix` is entrywise symmetric. -/
theorem symExMatrix_isSymm (i j : Fin 2) : symExMatrix i j = symExMatrix j i :=
  symExMatrix_symm i j

/-- Every matrix inside `symExMatrix` is invertible. -/
theorem symExMatrix_isRegular (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ i j, (symExMatrix i j).mem (M i j)) : IsUnit M :=
  symExMatrix_regular M hM

attribute [simp, grind =] symExMatrix_apply symExRhs_apply

end SymmetricCounterexample

end Papers.arxiv_2001_07146
