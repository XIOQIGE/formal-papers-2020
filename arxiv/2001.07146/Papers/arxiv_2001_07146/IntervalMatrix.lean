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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Interval Matrices, Full-Rank Criteria, and Extended Symmetric Least-Squares Systems

This module formalizes the foundational interval linear algebra and least-squares reduction
framework from Section 1 of Shary and Moradi (*Solving interval linear least squares problems by
PPS-methods*, `arXiv:2001.07146`) under standard Lean axioms:

1. **Interval vectors, matrices, inclusion, corners, and interval hull**: `IntervalVec`,
   `IntervalMatrix`, `RealInterval.memInterior`, pointwise membership, componentwise
   `lo`/`hi`/`mid`/`rad`/`wid`/`abs`/`singleton` operations, center–radius characterizations,
   inclusion (`Subset`), corners (`IsCorner`), and least enclosing box (`intervalHull`).
2. **Full-rank interval matrices, regularity, and sufficiency criteria**: `HasFullRankReal`,
   `IntervalMatrix.HasFullRank`, `IntervalMatrix.IsRegular`, `IntervalMatrix.IsSingularMatrix`,
   the singular-value criterion `hasFullRank_of_opNorm_radMatrix_lt_minSingularValue_midMatrix`, the
   repaired spectral-radius criterion
   `hasFullRank_of_spectralRadius_abs_pinv_midMatrix_mul_radMatrix_lt_one`, and an explicit `2 × 2`
   counterexample refuting `|\mathrm{mid}\,\mathbf{A}|^+ \cdot \mathrm{rad}\,\mathbf{A}`.
3. **Interval quantities, dependence, and extended symmetric reductions**: `IntervalQuantity`,
   `AreIndependent`, `AreDependent` (with a `2 × 1` normal-equation dependence witness),
   equality of `lsqSolSet`, `normalSolSet`, and `extendedSolSet`, symmetry-restricted regularity,
   the alternative extended system (`altExtendedPointMatrix`, `altExtendedPointRhs`), and
   benchmark verification on `sampleILSMatrix`, `sampleILSRhs`.

## Main declarations

- `IntervalVec`, `IntervalMatrix`, `RealInterval.memInterior`, `IntervalVec.mem`,
  `IntervalMatrix.mem`, `IntervalVec.Subset`, `IntervalMatrix.Subset`, `IntervalVec.IsCorner`,
  `IntervalMatrix.IsCorner`, `intervalHull`.
- `HasFullRankReal`, `IntervalMatrix.HasFullRank`, `IntervalMatrix.IsRegular`,
  `IntervalMatrix.IsSingularMatrix`, `matAbs`, `realSpectralRadius`.
- `hasFullRank_of_opNorm_radMatrix_lt_minSingularValue_midMatrix`,
  `hasFullRank_of_spectralRadius_abs_pinv_midMatrix_mul_radMatrix_lt_one`,
  `exists_counterexample_literal_criteria1`.
- `IntervalQuantity`, `AreIndependent`, `AreDependent`,
  `exists_areDependent_normalEquation_fin_two_one`.
- `lsqSolSet`, `normalSolSet`, `extendedPointMatrix`, `extendedPointRhs`,
  `extendedIntervalMatrix`, `extendedIntervalRhs`, `extendedSolSet`,
  `altExtendedPointMatrix`, `altExtendedPointRhs`, `lsqSolSet_eq_normalSolSet`,
  `lsqSolSet_eq_extendedSolSet`, `extendedIntervalMatrix_isRegularOnSymm_iff_hasFullRank`,
  `sampleILSMatrix`, `sampleILSRhs`, `sampleILSMatrix_hasFullRank`.

## Source correspondence

From `SharyMoradi-IntervalLSQ-PPS.tex`, Section 1 (lines 127–595):
- Section 1.1 (lines 240–286): `IntervalVec`, `IntervalMatrix`, `RealInterval.memInterior`,
  componentwise operations, `Subset`, `IsCorner`, `intervalHull`.
- Section 1.1 (lines 287–348): `HasFullRankReal`, `IntervalMatrix.HasFullRank`, `IsRegular`,
  `IsSingularMatrix`; Theorem  / `\eqref{fullrank1}`
  (`hasFullRank_of_spectralRadius_abs_pinv_midMatrix_mul_radMatrix_lt_one`,
  `exists_counterexample_literal_criteria1`); Theorem  / `\eqref{fullrank2}`
  (`hasFullRank_of_opNorm_radMatrix_lt_minSingularValue_midMatrix`).
- Section 1.2 (lines 352–595): Definitions 1–2 (`IntervalQuantity`, `AreIndependent`,
  `AreDependent`, `exists_areDependent_normalEquation_fin_two_one`), `\eqref{ILSQSolSet}` /
  `\eqref{NormSolSet}` (`lsqSolSet_eq_normalSolSet`), `\eqref{SymSys}`–`\eqref{LSQSSRedd}`
  (`extendedPointMatrix`, `extendedIntervalMatrix`, `extendedSolSet`,
  `lsqSolSet_eq_extendedSolSet`), `\eqref{AltSymSys}` (`altExtendedPointMatrix`,
  `altExtendedPointRhs`), and `\eqref{SampleILS}` (`sampleILSMatrix`, `sampleILSRhs`).

## Formalization Notes

- Theorem 1 (, eq. `\eqref{fullrank1}`) in `arXiv:2001.07146` writes
  `\rho(|\mathrm{mid}\,\mathbf{A}|^+ \cdot \mathrm{rad}\,\mathbf{A}) < 1` instead of
  `\rho(|(\mathrm{mid}\,\mathbf{A})^+| \cdot \mathrm{rad}\,\mathbf{A}) < 1`. This literal
  parenthesization fails on the `2 × 2` interval matrix with midpoint `[-1, -3; -5, -3]` and
  radius `[2, 0; 2, 0]`, formalized in `exists_counterexample_literal_criteria1` and repaired in
  `hasFullRank_of_spectralRadius_abs_pinv_midMatrix_mul_radMatrix_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2001_07146

open NumericalAnalysis
open scoped Matrix

/-! ### Interval vectors, interval matrices, inclusion, corners, and interval hull -/

section IntervalTypes

/-- An `n`-dimensional real interval vector (box), assigning a `RealInterval` per coordinate. -/
abbrev IntervalVec (n : Type*) := n → RealInterval

/-- A real `m × n` interval matrix, assigning a `RealInterval` to each `(i, j)` entry. -/
abbrev IntervalMatrix (m n : Type*) := Matrix m n RealInterval

namespace RealInterval

/-- Interior membership predicate for a closed real interval: `I.lo < x ∧ x < I.hi`. -/
def memInterior (I : NumericalAnalysis.RealInterval) (x : ℝ) : Prop := I.lo < x ∧ x < I.hi
/-- Definitional unfolding of `RealInterval.memInterior`. -/
theorem memInterior_def (I : NumericalAnalysis.RealInterval) (x : ℝ) :
    memInterior I x ↔ I.lo < x ∧ x < I.hi := Iff.rfl
/-- Simplification characterization of `RealInterval.memInterior`. -/
@[simp, grind =] theorem memInterior_iff {I : NumericalAnalysis.RealInterval} {x : ℝ} :
    memInterior I x ↔ I.lo < x ∧ x < I.hi := Iff.rfl
/-- Every interior point of a closed interval belongs to the interval. -/
theorem memInterior.mem {I : NumericalAnalysis.RealInterval} {x : ℝ}
    (hx : memInterior I x) : I.mem x := ⟨hx.1.le, hx.2.le⟩
/-- A singleton interval has empty interior. -/
theorem not_memInterior_singleton (x y : ℝ) :
    ¬ memInterior (NumericalAnalysis.RealInterval.singleton x) y := by
  intro ⟨h1, h2⟩
  simp only [NumericalAnalysis.RealInterval.singleton_lo,
    NumericalAnalysis.RealInterval.singleton_hi] at h1 h2
  linarith

end RealInterval
end IntervalTypes

section IntervalVecAPI
variable {m : Type*}
namespace IntervalVec

/-- Pointwise membership predicate for an interval vector `b : IntervalVec m`. -/
def mem (b : IntervalVec m) (v : m → ℝ) : Prop := ∀ i, (b i).mem (v i)
/-- Definitional unfolding of `IntervalVec.mem`. -/
theorem mem_def (b : IntervalVec m) (v : m → ℝ) : b.mem v ↔ ∀ i, (b i).mem (v i) := Iff.rfl
/-- Simplification characterization of `IntervalVec.mem`. -/
@[simp, grind =] theorem mem_iff {b : IntervalVec m} {v : m → ℝ} :
    b.mem v ↔ ∀ i, (b i).mem (v i) := Iff.rfl
/-- Componentwise lower-endpoint vector of an interval vector. -/
def loVec (b : IntervalVec m) : m → ℝ := fun i ↦ (b i).lo
/-- Componentwise upper-endpoint vector of an interval vector. -/
def hiVec (b : IntervalVec m) : m → ℝ := fun i ↦ (b i).hi
/-- Componentwise midpoint vector of an interval vector. -/
noncomputable def midVec (b : IntervalVec m) : m → ℝ := fun i ↦ (b i).mid
/-- Componentwise radius vector of an interval vector. -/
noncomputable def radVec (b : IntervalVec m) : m → ℝ := fun i ↦ (b i).rad
/-- Componentwise width vector of an interval vector. -/
noncomputable def widVec (b : IntervalVec m) : m → ℝ := fun i ↦ (b i).wid
/-- Componentwise interval magnitude vector `max |lo| |hi|` of an interval vector. -/
noncomputable def absVec (b : IntervalVec m) : m → ℝ := fun i ↦ (b i).abs.hi
/-- Point vector lifted to a degenerate singleton interval vector. -/
def singletonVec (v : m → ℝ) : IntervalVec m := fun i ↦ RealInterval.singleton (v i)
/-- Definitional formula for `IntervalVec.loVec`. -/
theorem loVec_def (b : IntervalVec m) : b.loVec = fun i ↦ (b i).lo := rfl
/-- Definitional formula for `IntervalVec.hiVec`. -/
theorem hiVec_def (b : IntervalVec m) : b.hiVec = fun i ↦ (b i).hi := rfl
/-- Definitional formula for `IntervalVec.midVec`. -/
theorem midVec_def (b : IntervalVec m) : b.midVec = fun i ↦ (b i).mid := rfl
/-- Definitional formula for `IntervalVec.radVec`. -/
theorem radVec_def (b : IntervalVec m) : b.radVec = fun i ↦ (b i).rad := rfl
/-- Definitional formula for `IntervalVec.widVec`. -/
theorem widVec_def (b : IntervalVec m) : b.widVec = fun i ↦ (b i).wid := rfl
/-- Definitional formula for `IntervalVec.absVec`. -/
theorem absVec_def (b : IntervalVec m) : b.absVec = fun i ↦ (b i).abs.hi := rfl
/-- Definitional formula for `IntervalVec.singletonVec`. -/
theorem singletonVec_def (v : m → ℝ) : singletonVec v = fun i ↦ RealInterval.singleton (v i) := rfl
/-- Coordinatewise value of `IntervalVec.loVec`. -/
@[simp, grind =] theorem loVec_apply (b : IntervalVec m) (i : m) : b.loVec i = (b i).lo := rfl
/-- Coordinatewise value of `IntervalVec.hiVec`. -/
@[simp, grind =] theorem hiVec_apply (b : IntervalVec m) (i : m) : b.hiVec i = (b i).hi := rfl
/-- Coordinatewise value of `IntervalVec.midVec`. -/
@[simp, grind =] theorem midVec_apply (b : IntervalVec m) (i : m) : b.midVec i = (b i).mid := rfl
/-- Coordinatewise value of `IntervalVec.radVec`. -/
@[simp, grind =] theorem radVec_apply (b : IntervalVec m) (i : m) : b.radVec i = (b i).rad := rfl
/-- Coordinatewise value of `IntervalVec.widVec`. -/
@[simp, grind =] theorem widVec_apply (b : IntervalVec m) (i : m) : b.widVec i = (b i).wid := rfl
/-- Coordinatewise value of `IntervalVec.absVec`. -/
@[simp, grind =] theorem absVec_apply (b : IntervalVec m) (i : m) :
    b.absVec i = (b i).abs.hi := rfl
/-- Coordinatewise value of `IntervalVec.singletonVec`. -/
@[simp, grind =] theorem singletonVec_apply (v : m → ℝ) (i : m) :
    singletonVec v i = RealInterval.singleton (v i) := rfl
/-- Membership in a singleton interval vector reduces to point equality. -/
theorem mem_singletonVec_iff (v w : m → ℝ) :
    (singletonVec v).mem w ↔ w = v := by simp [mem_def, funext_iff]
/-- Every interval vector satisfies `loVec ≤ hiVec` componentwise. -/
theorem loVec_le_hiVec (b : IntervalVec m) (i : m) : b.loVec i ≤ b.hiVec i := (b i).le
/-- Every coordinate radius of an interval vector is nonnegative. -/
theorem radVec_nonneg (b : IntervalVec m) (i : m) : 0 ≤ b.radVec i := (b i).rad_nonneg
/-- Every coordinate width of an interval vector is nonnegative. -/
theorem widVec_nonneg (b : IntervalVec m) (i : m) : 0 ≤ b.widVec i := (b i).wid_nonneg
/-- Coordinate width equals twice the coordinate radius. -/
theorem widVec_eq_two_mul_radVec (b : IntervalVec m) (i : m) : b.widVec i = 2 * b.radVec i :=
  (b i).wid_eq_two_mul_rad
/-- Every coordinate magnitude `absVec` equals `max |lo| |hi|`. -/
theorem absVec_eq_max_abs (b : IntervalVec m) (i : m) :
    b.absVec i = max |(b i).lo| |(b i).hi| := (b i).abs_hi_eq_max_abs
/-- Every interval vector contains its lower-endpoint vector. -/
theorem mem_loVec (b : IntervalVec m) : b.mem b.loVec := fun i ↦ (b i).mem_lo
/-- Every interval vector contains its upper-endpoint vector. -/
theorem mem_hiVec (b : IntervalVec m) : b.mem b.hiVec := fun i ↦ (b i).mem_hi
/-- Every interval vector contains its midpoint vector. -/
theorem mem_midVec (b : IntervalVec m) : b.mem b.midVec := fun i ↦
  ((b i).mem_iff_abs_sub_mid_le_rad _).mpr (by simpa using (b i).rad_nonneg)
/-- Non-vacuity: every interval vector encloses at least one real vector. -/
theorem nonempty (b : IntervalVec m) : ∃ v : m → ℝ, b.mem v := ⟨b.loVec, b.mem_loVec⟩
/-- Center–radius characterization of interval-vector membership. -/
theorem mem_iff_abs_sub_midVec_le_radVec (b : IntervalVec m) (v : m → ℝ) :
    b.mem v ↔ ∀ i, |v i - b.midVec i| ≤ b.radVec i := by
  simp [mem_def, RealInterval.mem_iff_abs_sub_mid_le_rad]
/-- Componentwise absolute-value bound for any member of an interval vector. -/
theorem abs_le_absVec_of_mem {b : IntervalVec m} {v : m → ℝ} (hv : b.mem v) (i : m) :
    |v i| ≤ b.absVec i := (b i).abs_le_of_mem (hv i)
/-- Interval inclusion `b' ⊆ b` for interval vectors, defined endpointwise. -/
def Subset (b' b : IntervalVec m) : Prop :=
  ∀ i, (b i).lo ≤ (b' i).lo ∧ (b' i).hi ≤ (b i).hi
/-- Definitional unfolding of `IntervalVec.Subset`. -/
theorem subset_def (b' b : IntervalVec m) :
    b'.Subset b ↔ ∀ i, (b i).lo ≤ (b' i).lo ∧ (b' i).hi ≤ (b i).hi := Iff.rfl
/-- Simplification characterization of `IntervalVec.Subset`. -/
@[simp, grind =] theorem subset_iff {b' b : IntervalVec m} :
    b'.Subset b ↔ ∀ i, (b i).lo ≤ (b' i).lo ∧ (b' i).hi ≤ (b i).hi := Iff.rfl
/-- Reflexivity of interval-vector inclusion. -/
theorem subset_refl (b : IntervalVec m) : b.Subset b := fun _ ↦ ⟨le_rfl, le_rfl⟩
/-- Transitivity of interval-vector inclusion. -/
theorem subset_trans {b₁ b₂ b₃ : IntervalVec m} (h₁₂ : b₁.Subset b₂) (h₂₃ : b₂.Subset b₃) :
    b₁.Subset b₃ := fun i ↦ ⟨(h₂₃ i).1.trans (h₁₂ i).1, (h₁₂ i).2.trans (h₂₃ i).2⟩
/-- Antisymmetry of interval-vector inclusion. -/
theorem subset_antisymm {b₁ b₂ : IntervalVec m} (h₁₂ : b₁.Subset b₂) (h₂₁ : b₂.Subset b₁) :
    b₁ = b₂ := by
  ext i
  · exact le_antisymm (h₂₁ i).1 (h₁₂ i).1
  · exact le_antisymm (h₁₂ i).2 (h₂₁ i).2
/-- Soundness of interval-vector inclusion with respect to membership. -/
theorem mem_of_subset {b' b : IntervalVec m} (hsub : b'.Subset b) {v : m → ℝ} (hv : b'.mem v) :
    b.mem v := fun i ↦ RealInterval.mem_of_le (hsub i).1 (hsub i).2 (hv i)
/-- Equivalence between endpointwise interval-vector inclusion and set inclusion of members. -/
theorem subset_iff_forall_mem (b' b : IntervalVec m) :
    b'.Subset b ↔ ∀ v : m → ℝ, b'.mem v → b.mem v := by
  refine ⟨fun h v hv ↦ mem_of_subset h hv, fun h i ↦ ?_⟩
  exact ⟨(h b'.loVec b'.mem_loVec i).1, (h b'.hiVec b'.mem_hiVec i).2⟩
/-- Corner predicate for interval vectors: each coordinate equals a lower or upper endpoint. -/
def IsCorner (b : IntervalVec m) (v : m → ℝ) : Prop :=
  ∀ i, v i = (b i).lo ∨ v i = (b i).hi
/-- Definitional unfolding of `IntervalVec.IsCorner`. -/
theorem isCorner_def (b : IntervalVec m) (v : m → ℝ) :
    b.IsCorner v ↔ ∀ i, v i = (b i).lo ∨ v i = (b i).hi := Iff.rfl
/-- Simplification characterization of `IntervalVec.IsCorner`. -/
@[simp, grind =] theorem isCorner_iff {b : IntervalVec m} {v : m → ℝ} :
    b.IsCorner v ↔ ∀ i, v i = (b i).lo ∨ v i = (b i).hi := Iff.rfl
/-- Every corner vector of an interval box belongs to the box. -/
theorem IsCorner.mem {b : IntervalVec m} {v : m → ℝ} (hv : b.IsCorner v) : b.mem v := fun i ↦ by
  rcases hv i with h | h <;> simp [h, RealInterval.mem_lo, RealInterval.mem_hi]
/-- The lower-endpoint vector is a corner of the interval vector. -/
theorem isCorner_loVec (b : IntervalVec m) : b.IsCorner b.loVec := fun _ ↦ Or.inl rfl
/-- The upper-endpoint vector is a corner of the interval vector. -/
theorem isCorner_hiVec (b : IntervalVec m) : b.IsCorner b.hiVec := fun _ ↦ Or.inr rfl

end IntervalVec
end IntervalVecAPI

section IntervalMatrixAPI
variable {m n : Type*}
namespace IntervalMatrix

/-- Entrywise membership predicate for an interval matrix `A : IntervalMatrix m n`. -/
def mem (A : IntervalMatrix m n) (M : Matrix m n ℝ) : Prop := ∀ i j, (A i j).mem (M i j)
/-- Definitional unfolding of `IntervalMatrix.mem`. -/
theorem mem_def (A : IntervalMatrix m n) (M : Matrix m n ℝ) :
    A.mem M ↔ ∀ i j, (A i j).mem (M i j) := Iff.rfl
/-- Simplification characterization of `IntervalMatrix.mem`. -/
@[simp, grind =] theorem mem_iff {A : IntervalMatrix m n} {M : Matrix m n ℝ} :
    A.mem M ↔ ∀ i j, (A i j).mem (M i j) := Iff.rfl
/-- Entrywise lower-endpoint matrix of an interval matrix. -/
def loMatrix (A : IntervalMatrix m n) : Matrix m n ℝ := Matrix.of fun i j ↦ (A i j).lo
/-- Entrywise upper-endpoint matrix of an interval matrix. -/
def hiMatrix (A : IntervalMatrix m n) : Matrix m n ℝ := Matrix.of fun i j ↦ (A i j).hi
/-- Entrywise midpoint matrix of an interval matrix. -/
noncomputable def midMatrix (A : IntervalMatrix m n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A i j).mid
/-- Entrywise radius matrix of an interval matrix. -/
noncomputable def radMatrix (A : IntervalMatrix m n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A i j).rad
/-- Entrywise width matrix of an interval matrix. -/
noncomputable def widMatrix (A : IntervalMatrix m n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A i j).wid
/-- Entrywise interval magnitude matrix `max |lo| |hi|` of an interval matrix. -/
noncomputable def absMatrix (A : IntervalMatrix m n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A i j).abs.hi
/-- Point matrix lifted to a degenerate singleton interval matrix. -/
def singletonMatrix (M : Matrix m n ℝ) : IntervalMatrix m n :=
  Matrix.of fun i j ↦ RealInterval.singleton (M i j)
/-- Transpose of an interval matrix. -/
def transpose (A : IntervalMatrix m n) : IntervalMatrix n m := Matrix.of fun i j ↦ A j i
/-- Symmetry predicate for a square interval matrix: `A i j = A j i` for all `i, j`. -/
def IsSymmetric (A : IntervalMatrix n n) : Prop := ∀ i j, A i j = A j i
/-- Definitional formula for `IntervalMatrix.loMatrix`. -/
theorem loMatrix_def (A : IntervalMatrix m n) :
    A.loMatrix = Matrix.of fun i j ↦ (A i j).lo := rfl
/-- Definitional formula for `IntervalMatrix.hiMatrix`. -/
theorem hiMatrix_def (A : IntervalMatrix m n) :
    A.hiMatrix = Matrix.of fun i j ↦ (A i j).hi := rfl
/-- Definitional formula for `IntervalMatrix.midMatrix`. -/
theorem midMatrix_def (A : IntervalMatrix m n) :
    A.midMatrix = Matrix.of fun i j ↦ (A i j).mid := rfl
/-- Definitional formula for `IntervalMatrix.radMatrix`. -/
theorem radMatrix_def (A : IntervalMatrix m n) :
    A.radMatrix = Matrix.of fun i j ↦ (A i j).rad := rfl
/-- Definitional formula for `IntervalMatrix.widMatrix`. -/
theorem widMatrix_def (A : IntervalMatrix m n) :
    A.widMatrix = Matrix.of fun i j ↦ (A i j).wid := rfl
/-- Definitional formula for `IntervalMatrix.absMatrix`. -/
theorem absMatrix_def (A : IntervalMatrix m n) :
    A.absMatrix = Matrix.of fun i j ↦ (A i j).abs.hi := rfl
/-- Definitional formula for `IntervalMatrix.singletonMatrix`. -/
theorem singletonMatrix_def (M : Matrix m n ℝ) :
    singletonMatrix M = Matrix.of fun i j ↦ RealInterval.singleton (M i j) := rfl
/-- Definitional formula for `IntervalMatrix.transpose`. -/
theorem transpose_def (A : IntervalMatrix m n) :
    A.transpose = Matrix.of fun i j ↦ A j i := rfl
/-- Definitional unfolding of `IntervalMatrix.IsSymmetric`. -/
theorem isSymmetric_def (A : IntervalMatrix n n) :
    A.IsSymmetric ↔ ∀ i j, A i j = A j i := Iff.rfl
/-- Entrywise value of `IntervalMatrix.loMatrix`. -/
@[simp, grind =] theorem loMatrix_apply (A : IntervalMatrix m n) (i : m) (j : n) :
    A.loMatrix i j = (A i j).lo := rfl
/-- Entrywise value of `IntervalMatrix.hiMatrix`. -/
@[simp, grind =] theorem hiMatrix_apply (A : IntervalMatrix m n) (i : m) (j : n) :
    A.hiMatrix i j = (A i j).hi := rfl
/-- Entrywise value of `IntervalMatrix.midMatrix`. -/
@[simp, grind =] theorem midMatrix_apply (A : IntervalMatrix m n) (i : m) (j : n) :
    A.midMatrix i j = (A i j).mid := rfl
/-- Entrywise value of `IntervalMatrix.radMatrix`. -/
@[simp, grind =] theorem radMatrix_apply (A : IntervalMatrix m n) (i : m) (j : n) :
    A.radMatrix i j = (A i j).rad := rfl
/-- Entrywise value of `IntervalMatrix.widMatrix`. -/
@[simp, grind =] theorem widMatrix_apply (A : IntervalMatrix m n) (i : m) (j : n) :
    A.widMatrix i j = (A i j).wid := rfl
/-- Entrywise value of `IntervalMatrix.absMatrix`. -/
@[simp, grind =] theorem absMatrix_apply (A : IntervalMatrix m n) (i : m) (j : n) :
    A.absMatrix i j = (A i j).abs.hi := rfl
/-- Entrywise value of `IntervalMatrix.singletonMatrix`. -/
@[simp, grind =] theorem singletonMatrix_apply (M : Matrix m n ℝ) (i : m) (j : n) :
    singletonMatrix M i j = RealInterval.singleton (M i j) := rfl
/-- Entrywise value of `IntervalMatrix.transpose`. -/
@[simp, grind =] theorem transpose_apply (A : IntervalMatrix m n) (i : n) (j : m) :
    A.transpose i j = A j i := rfl
/-- Simplification characterization of `IntervalMatrix.IsSymmetric`. -/
@[simp, grind =] theorem isSymmetric_iff {A : IntervalMatrix n n} :
    A.IsSymmetric ↔ ∀ i j, A i j = A j i := Iff.rfl
/-- Double transposition of an interval matrix is the identity. -/
@[simp] theorem transpose_transpose (A : IntervalMatrix m n) : A.transpose.transpose = A := rfl
/-- Membership in a singleton interval matrix reduces to matrix equality. -/
theorem mem_singletonMatrix_iff (M N : Matrix m n ℝ) :
    (singletonMatrix M).mem N ↔ N = M := by simp [mem_def, Matrix.ext_iff]
/-- Membership in the transposed interval matrix characterizes membership of the transpose. -/
theorem mem_transpose_iff (A : IntervalMatrix m n) (M : Matrix n m ℝ) :
    A.transpose.mem M ↔ A.mem Mᵀ := by
  simp only [mem_def, transpose_apply, Matrix.transpose_apply]
  exact forall_comm
/-- A square interval matrix is symmetric iff it equals its interval transpose. -/
theorem isSymmetric_iff_transpose_eq (A : IntervalMatrix n n) :
    A.IsSymmetric ↔ A.transpose = A :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ h j i, fun h i j ↦ congrFun (congrFun h j) i⟩
/-- Every interval matrix satisfies `loMatrix ≤ hiMatrix` entrywise. -/
theorem loMatrix_le_hiMatrix (A : IntervalMatrix m n) (i : m) (j : n) :
    A.loMatrix i j ≤ A.hiMatrix i j := (A i j).le
/-- Every entry radius of an interval matrix is nonnegative. -/
theorem radMatrix_nonneg (A : IntervalMatrix m n) (i : m) (j : n) : 0 ≤ A.radMatrix i j :=
  (A i j).rad_nonneg
/-- Every entry width of an interval matrix is nonnegative. -/
theorem widMatrix_nonneg (A : IntervalMatrix m n) (i : m) (j : n) : 0 ≤ A.widMatrix i j :=
  (A i j).wid_nonneg
/-- Entrywise magnitude `absMatrix` equals `max |lo| |hi|`. -/
theorem absMatrix_eq_max_abs (A : IntervalMatrix m n) (i : m) (j : n) :
    A.absMatrix i j = max |(A i j).lo| |(A i j).hi| := (A i j).abs_hi_eq_max_abs
/-- Every interval matrix contains its lower-endpoint matrix. -/
theorem mem_loMatrix (A : IntervalMatrix m n) : A.mem A.loMatrix := fun i j ↦ (A i j).mem_lo
/-- Every interval matrix contains its upper-endpoint matrix. -/
theorem mem_hiMatrix (A : IntervalMatrix m n) : A.mem A.hiMatrix := fun i j ↦ (A i j).mem_hi
/-- Every interval matrix contains its midpoint matrix. -/
theorem mem_midMatrix (A : IntervalMatrix m n) : A.mem A.midMatrix := fun i j ↦
  ((A i j).mem_iff_abs_sub_mid_le_rad _).mpr (by simpa using (A i j).rad_nonneg)
/-- Non-vacuity: every interval matrix encloses at least one real matrix. -/
theorem nonempty (A : IntervalMatrix m n) : ∃ M : Matrix m n ℝ, A.mem M :=
  ⟨A.loMatrix, A.mem_loMatrix⟩
/-- Center–radius characterization of interval-matrix membership. -/
theorem mem_iff_abs_sub_midMatrix_le_radMatrix (A : IntervalMatrix m n) (M : Matrix m n ℝ) :
    A.mem M ↔ ∀ i j, |M i j - A.midMatrix i j| ≤ A.radMatrix i j := by
  simp [mem_def, RealInterval.mem_iff_abs_sub_mid_le_rad]
/-- Entrywise absolute-value bound for any member of an interval matrix. -/
theorem abs_le_absMatrix_of_mem {A : IntervalMatrix m n} {M : Matrix m n ℝ} (hM : A.mem M)
    (i : m) (j : n) : |M i j| ≤ A.absMatrix i j := (A i j).abs_le_of_mem (hM i j)
/-- The midpoint matrix of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.midMatrix_isSymm {A : IntervalMatrix n n} (hA : A.IsSymmetric) :
    A.midMatrix.IsSymm := by ext i j; simp [hA i j]
/-- The radius matrix of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.radMatrix_isSymm {A : IntervalMatrix n n} (hA : A.IsSymmetric) :
    A.radMatrix.IsSymm := by ext i j; simp [hA i j]
/-- Interval inclusion `A' ⊆ A` for interval matrices, defined endpointwise. -/
def Subset (A' A : IntervalMatrix m n) : Prop :=
  ∀ i j, (A i j).lo ≤ (A' i j).lo ∧ (A' i j).hi ≤ (A i j).hi
/-- Definitional unfolding of `IntervalMatrix.Subset`. -/
theorem subset_def (A' A : IntervalMatrix m n) :
    A'.Subset A ↔ ∀ i j, (A i j).lo ≤ (A' i j).lo ∧ (A' i j).hi ≤ (A i j).hi := Iff.rfl
/-- Simplification characterization of `IntervalMatrix.Subset`. -/
@[simp, grind =] theorem subset_iff {A' A : IntervalMatrix m n} :
    A'.Subset A ↔ ∀ i j, (A i j).lo ≤ (A' i j).lo ∧ (A' i j).hi ≤ (A i j).hi := Iff.rfl
/-- Reflexivity of interval-matrix inclusion. -/
theorem subset_refl (A : IntervalMatrix m n) : A.Subset A := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
/-- Transitivity of interval-matrix inclusion. -/
theorem subset_trans {A₁ A₂ A₃ : IntervalMatrix m n} (h₁₂ : A₁.Subset A₂) (h₂₃ : A₂.Subset A₃) :
    A₁.Subset A₃ := fun i j ↦ ⟨(h₂₃ i j).1.trans (h₁₂ i j).1, (h₁₂ i j).2.trans (h₂₃ i j).2⟩
/-- Antisymmetry of interval-matrix inclusion. -/
theorem subset_antisymm {A₁ A₂ : IntervalMatrix m n} (h₁₂ : A₁.Subset A₂) (h₂₁ : A₂.Subset A₁) :
    A₁ = A₂ := by
  ext i j
  · exact le_antisymm (h₂₁ i j).1 (h₁₂ i j).1
  · exact le_antisymm (h₁₂ i j).2 (h₂₁ i j).2
/-- Soundness of interval-matrix inclusion with respect to membership. -/
theorem mem_of_subset {A' A : IntervalMatrix m n} (hsub : A'.Subset A) {M : Matrix m n ℝ}
    (hM : A'.mem M) : A.mem M := fun i j ↦
  RealInterval.mem_of_le (hsub i j).1 (hsub i j).2 (hM i j)
/-- Equivalence between endpointwise interval-matrix inclusion and set inclusion of members. -/
theorem subset_iff_forall_mem (A' A : IntervalMatrix m n) :
    A'.Subset A ↔ ∀ M : Matrix m n ℝ, A'.mem M → A.mem M := by
  refine ⟨fun h M hM ↦ mem_of_subset h hM, fun h i j ↦ ?_⟩
  exact ⟨(h A'.loMatrix A'.mem_loMatrix i j).1, (h A'.hiMatrix A'.mem_hiMatrix i j).2⟩
/-- Corner predicate for interval matrices: each entry equals a lower or upper endpoint. -/
def IsCorner (A : IntervalMatrix m n) (M : Matrix m n ℝ) : Prop :=
  ∀ i j, M i j = (A i j).lo ∨ M i j = (A i j).hi
/-- Definitional unfolding of `IntervalMatrix.IsCorner`. -/
theorem isCorner_def (A : IntervalMatrix m n) (M : Matrix m n ℝ) :
    A.IsCorner M ↔ ∀ i j, M i j = (A i j).lo ∨ M i j = (A i j).hi := Iff.rfl
/-- Simplification characterization of `IntervalMatrix.IsCorner`. -/
@[simp, grind =] theorem isCorner_iff {A : IntervalMatrix m n} {M : Matrix m n ℝ} :
    A.IsCorner M ↔ ∀ i j, M i j = (A i j).lo ∨ M i j = (A i j).hi := Iff.rfl
/-- Every corner matrix of an interval matrix belongs to it. -/
theorem IsCorner.mem {A : IntervalMatrix m n} {M : Matrix m n ℝ} (hM : A.IsCorner M) :
    A.mem M := fun i j ↦ by
  rcases hM i j with h | h <;> simp [h, RealInterval.mem_lo, RealInterval.mem_hi]
/-- The lower-endpoint matrix is a corner matrix. -/
theorem isCorner_loMatrix (A : IntervalMatrix m n) : A.IsCorner A.loMatrix :=
  fun _ _ ↦ Or.inl rfl
/-- The upper-endpoint matrix is a corner matrix. -/
theorem isCorner_hiMatrix (A : IntervalMatrix m n) : A.IsCorner A.hiMatrix :=
  fun _ _ ↦ Or.inr rfl

end IntervalMatrix
end IntervalMatrixAPI

section IntervalHull
variable {n : Type*}

/-- The interval hull of a nonempty bounded set `S : Set (n → ℝ)`, formed coordinatewise from
`sInf` and `sSup` of each coordinate projection. -/
noncomputable def intervalHull (S : Set (n → ℝ)) (hne : S.Nonempty)
    (hbdd : BddBelow S ∧ BddAbove S) : IntervalVec n :=
  fun i ↦ ⟨sInf ((fun x : n → ℝ ↦ x i) '' S), sSup ((fun x : n → ℝ ↦ x i) '' S),
    csInf_le_csSup (hne.image _)
      (by obtain ⟨a, ha⟩ := hbdd.1; exact ⟨a i, by rintro _ ⟨_, h, rfl⟩; exact ha h i⟩)
      (by obtain ⟨b, hb⟩ := hbdd.2; exact ⟨b i, by rintro _ ⟨_, h, rfl⟩; exact hb h i⟩)⟩
/-- Lower coordinate endpoint of `intervalHull`. -/
@[simp, grind =] theorem intervalHull_lo (S : Set (n → ℝ)) (hne : S.Nonempty)
    (hbdd : BddBelow S ∧ BddAbove S) (i : n) :
    (intervalHull S hne hbdd i).lo = sInf ((fun x : n → ℝ ↦ x i) '' S) := rfl
/-- Upper coordinate endpoint of `intervalHull`. -/
@[simp, grind =] theorem intervalHull_hi (S : Set (n → ℝ)) (hne : S.Nonempty)
    (hbdd : BddBelow S ∧ BddAbove S) (i : n) :
    (intervalHull S hne hbdd i).hi = sSup ((fun x : n → ℝ ↦ x i) '' S) := rfl
/-- Every point of `S` belongs to `intervalHull S hne hbdd`. -/
theorem mem_intervalHull_of_mem {S : Set (n → ℝ)} (hne : S.Nonempty)
    (hbdd : BddBelow S ∧ BddAbove S) {x : n → ℝ} (hx : x ∈ S) :
    (intervalHull S hne hbdd).mem x := fun i ↦
  ⟨csInf_le (by obtain ⟨a, ha⟩ := hbdd.1; exact ⟨a i, by rintro _ ⟨_, h, rfl⟩; exact ha h i⟩)
      ⟨x, hx, rfl⟩,
    le_csSup (by obtain ⟨b, hb⟩ := hbdd.2; exact ⟨b i, by rintro _ ⟨_, h, rfl⟩; exact hb h i⟩)
      ⟨x, hx, rfl⟩⟩
/-- Any interval box enclosing `S` contains `intervalHull S hne hbdd`. -/
theorem intervalHull_subset_of_forall_mem {S : Set (n → ℝ)} (hne : S.Nonempty)
    (hbdd : BddBelow S ∧ BddAbove S) {b : IntervalVec n} (hb : ∀ x ∈ S, b.mem x) :
    (intervalHull S hne hbdd).Subset b := fun i ↦ by
  refine ⟨le_csInf (hne.image _) ?_, csSup_le (hne.image _) ?_⟩
  · rintro y ⟨x, hx, rfl⟩; exact (hb x hx i).1
  · rintro y ⟨x, hx, rfl⟩; exact (hb x hx i).2
/-- `intervalHull S hne hbdd` is the inclusion-least interval vector enclosing `S`. -/
theorem intervalHull_subset_iff {S : Set (n → ℝ)} (hne : S.Nonempty)
    (hbdd : BddBelow S ∧ BddAbove S) (b : IntervalVec n) :
    (intervalHull S hne hbdd).Subset b ↔ ∀ x ∈ S, b.mem x :=
  ⟨fun hsub _ hx ↦ IntervalVec.mem_of_subset hsub (mem_intervalHull_of_mem hne hbdd hx),
    intervalHull_subset_of_forall_mem hne hbdd⟩
/-- The interval hull of the member set of an interval box equals the box itself. -/
theorem intervalHull_mem_set (b : IntervalVec n) :
    intervalHull {v : n → ℝ | b.mem v} b.nonempty
      ⟨⟨b.loVec, fun _ hv i ↦ (hv i).1⟩, ⟨b.hiVec, fun _ hv i ↦ (hv i).2⟩⟩ = b := by
  refine IntervalVec.subset_antisymm
    (intervalHull_subset_of_forall_mem _ _ fun _ hv ↦ hv) (fun i ↦ ?_)
  exact ⟨csInf_le ⟨b.loVec i, fun _ ⟨_, hv, hy⟩ ↦ hy ▸ (hv i).1⟩ ⟨b.loVec, b.mem_loVec, rfl⟩,
    le_csSup ⟨b.hiVec i, fun _ ⟨_, hv, hy⟩ ↦ hy ▸ (hv i).2⟩ ⟨b.hiVec, b.mem_hiVec, rfl⟩⟩

end IntervalHull

/-! ### Full-rank real and interval matrices, regularity, and sufficiency criteria -/

section FullRankRealAndInterval

/-- Full-rank predicate for a real `m × n` matrix: `M.rank = min (Fintype.card m) (Fintype.card n)`.
-/
def HasFullRankReal {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : Prop :=
  M.rank = min (Fintype.card m) (Fintype.card n)
/-- Definitional unfolding of `HasFullRankReal`. -/
theorem hasFullRankReal_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    HasFullRankReal M ↔ M.rank = min (Fintype.card m) (Fintype.card n) := Iff.rfl
/-- Simplification characterization of `HasFullRankReal`. -/
@[simp, grind =] theorem hasFullRankReal_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} :
    HasFullRankReal M ↔ M.rank = min (Fintype.card m) (Fintype.card n) := Iff.rfl
/-- For `m ≥ n`, `HasFullRankReal M` reduces to full column rank `M.rank = Fintype.card n`. -/
theorem hasFullRankReal_iff_rank_eq_card {m n : Type*} [Fintype m] [Fintype n]
    (hmn : Fintype.card n ≤ Fintype.card m) (M : Matrix m n ℝ) :
    HasFullRankReal M ↔ M.rank = Fintype.card n := by rw [hasFullRankReal_def, min_eq_right hmn]
/-- For `m ≥ n`, `HasFullRankReal M` is equivalent to injectivity of `M.mulVec`. -/
theorem hasFullRankReal_iff_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    (hmn : Fintype.card n ≤ Fintype.card m) (M : Matrix m n ℝ) :
    HasFullRankReal M ↔ Function.Injective M.mulVec := by
  rw [hasFullRankReal_iff_rank_eq_card hmn, Matrix.rank_eq_card_iff_mulVec_injective]
/-- For `m ≥ n`, `HasFullRankReal M` is equivalent to injectivity of `M.mulVecLin`. -/
theorem hasFullRankReal_iff_mulVecLin_injective {m n : Type*} [Fintype m] [Fintype n]
    (hmn : Fintype.card n ≤ Fintype.card m) (M : Matrix m n ℝ) :
    HasFullRankReal M ↔ Function.Injective M.mulVecLin :=
  hasFullRankReal_iff_mulVec_injective hmn M
/-- For `m ≥ n`, `HasFullRankReal M` is equivalent to injectivity of `M.toEuclideanLin`. -/
theorem hasFullRankReal_iff_toEuclideanLin_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hmn : Fintype.card n ≤ Fintype.card m) (M : Matrix m n ℝ) :
    HasFullRankReal M ↔ Function.Injective M.toEuclideanLin := by
  classical
  rw [hasFullRankReal_iff_mulVec_injective hmn]
  exact ⟨fun hinj x y hxy ↦ WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp hxy)),
    fun hinj x y hxy ↦ congrArg WithLp.ofLp (hinj (WithLp.ofLp_injective 2 hxy))⟩
/-- For `m ≥ n`, `HasFullRankReal M` is equivalent to invertibility of `Mᵀ * M`. -/
theorem hasFullRankReal_iff_isUnit_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hmn : Fintype.card n ≤ Fintype.card m) (M : Matrix m n ℝ) :
    HasFullRankReal M ↔ IsUnit (Mᵀ * M) := by
  rw [hasFullRankReal_iff_mulVec_injective hmn, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective]
/-- Under `m ≥ n` and `HasFullRankReal M`, `M.pinv = (Mᵀ * M)⁻¹ * Mᵀ`. -/
theorem pinv_eq_of_hasFullRankReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hmn : Fintype.card n ≤ Fintype.card m) {M : Matrix m n ℝ} (hM : HasFullRankReal M) :
    M.pinv = (Mᵀ * M)⁻¹ * Mᵀ := by
  have hinj : Function.Injective M.mulVec := (hasFullRankReal_iff_mulVec_injective hmn M).mp hM
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_mulVec_injective hinj
/-- Under `m ≥ n` and `HasFullRankReal M`, `M.pinv * M = 1`. -/
theorem pinv_mul_self_of_hasFullRankReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hmn : Fintype.card n ≤ Fintype.card m) {M : Matrix m n ℝ} (hM : HasFullRankReal M) :
    M.pinv * M = 1 := by
  have hu : IsUnit (Mᵀ * M) := (hasFullRankReal_iff_isUnit_transpose_mul_self hmn M).mp hM
  rw [pinv_eq_of_hasFullRankReal hmn hM, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul (Mᵀ * M) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
/-- For a square real matrix `M`, `HasFullRankReal M` is equivalent to `IsUnit M`. -/
theorem hasFullRankReal_iff_isUnit {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    HasFullRankReal M ↔ IsUnit M := by
  rw [hasFullRankReal_iff_mulVec_injective le_rfl, Matrix.mulVec_injective_iff_isUnit]

namespace IntervalMatrix

/-- An interval matrix has full rank if every real matrix inside it has full rank. -/
def HasFullRank {m n : Type*} [Fintype m] [Fintype n] (A : IntervalMatrix m n) : Prop :=
  ∀ M : Matrix m n ℝ, A.mem M → HasFullRankReal M
/-- Definitional unfolding of `IntervalMatrix.HasFullRank`. -/
theorem hasFullRank_def {m n : Type*} [Fintype m] [Fintype n] (A : IntervalMatrix m n) :
    A.HasFullRank ↔ ∀ M : Matrix m n ℝ, A.mem M → HasFullRankReal M := Iff.rfl
/-- Simplification characterization of `IntervalMatrix.HasFullRank`. -/
@[simp, grind =] theorem hasFullRank_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : IntervalMatrix m n} :
    A.HasFullRank ↔ ∀ M : Matrix m n ℝ, A.mem M → HasFullRankReal M := Iff.rfl
/-- A square interval matrix is singular if it contains at least one singular real matrix. -/
def IsSingularMatrix {n : Type*} [Fintype n] [DecidableEq n] (A : IntervalMatrix n n) : Prop :=
  ∃ M : Matrix n n ℝ, A.mem M ∧ ¬ IsUnit M
/-- Definitional unfolding of `IntervalMatrix.IsSingularMatrix`. -/
theorem isSingularMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (A : IntervalMatrix n n) :
    A.IsSingularMatrix ↔ ∃ M : Matrix n n ℝ, A.mem M ∧ ¬ IsUnit M := Iff.rfl
/-- Simplification characterization of `IntervalMatrix.IsSingularMatrix`. -/
@[simp, grind =] theorem isSingularMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : IntervalMatrix n n} :
    A.IsSingularMatrix ↔ ∃ M : Matrix n n ℝ, A.mem M ∧ ¬ IsUnit M := Iff.rfl
/-- A square interval matrix is regular (nonsingular) if every real matrix inside it is a unit. -/
def IsRegular {n : Type*} [Fintype n] [DecidableEq n] (A : IntervalMatrix n n) : Prop :=
  ∀ M : Matrix n n ℝ, A.mem M → IsUnit M
/-- Definitional unfolding of `IntervalMatrix.IsRegular`. -/
theorem isRegular_def {n : Type*} [Fintype n] [DecidableEq n] (A : IntervalMatrix n n) :
    A.IsRegular ↔ ∀ M : Matrix n n ℝ, A.mem M → IsUnit M := Iff.rfl
/-- Simplification characterization of `IntervalMatrix.IsRegular`. -/
@[simp, grind =] theorem isRegular_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : IntervalMatrix n n} :
    A.IsRegular ↔ ∀ M : Matrix n n ℝ, A.mem M → IsUnit M := Iff.rfl
/-- A square interval matrix is regular iff it is not singular. -/
theorem isRegular_iff_not_isSingularMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : IntervalMatrix n n) : A.IsRegular ↔ ¬ A.IsSingularMatrix := by
  simp [isRegular_def, isSingularMatrix_def]
/-- For square interval matrices, full rank coincides with regularity. -/
theorem hasFullRank_iff_isRegular {n : Type*} [Fintype n] [DecidableEq n]
    (A : IntervalMatrix n n) : A.HasFullRank ↔ A.IsRegular := by
  simp only [hasFullRank_def, isRegular_def, hasFullRankReal_iff_isUnit]
/-- A full-rank interval matrix has a full-rank midpoint matrix. -/
theorem HasFullRank.midMatrix {m n : Type*} [Fintype m] [Fintype n] {A : IntervalMatrix m n}
    (hA : A.HasFullRank) : HasFullRankReal A.midMatrix := hA A.midMatrix A.mem_midMatrix
/-- Full-rankness is downward-closed under interval-matrix inclusion. -/
theorem HasFullRank.mono {m n : Type*} [Fintype m] [Fintype n] {A' A : IntervalMatrix m n}
    (hsub : A'.Subset A) (hA : A.HasFullRank) : A'.HasFullRank :=
  fun M hM ↦ hA M (mem_of_subset hsub hM)

end IntervalMatrix

/-! ### Singular-value and spectral-radius full-rank sufficiency criteria -/

section FullRankCriteria

/-- Entrywise absolute value of a real matrix: `matAbs M i j = |M i j|`. -/
def matAbs {k l : Type*} (M : Matrix k l ℝ) : Matrix k l ℝ := Matrix.of fun i j ↦ |M i j|
/-- Definitional formula for `matAbs`. -/
theorem matAbs_def {k l : Type*} (M : Matrix k l ℝ) : matAbs M = Matrix.of fun i j ↦ |M i j| := rfl
/-- Entrywise value of `matAbs`. -/
@[simp, grind =] theorem matAbs_apply {k l : Type*} (M : Matrix k l ℝ) (i : k) (j : l) :
    matAbs M i j = |M i j| := rfl
/-- Every entry of `matAbs M` is nonnegative. -/
theorem matAbs_nonneg {k l : Type*} (M : Matrix k l ℝ) (i : k) (j : l) : 0 ≤ matAbs M i j :=
  abs_nonneg _
/-- Entrywise absolute value of the zero matrix is zero. -/
@[simp, grind =] theorem matAbs_zero {k l : Type*} : matAbs (0 : Matrix k l ℝ) = 0 := by
  ext i j; simp
/-- Entrywise absolute value commutes with transposition. -/
@[simp, grind =] theorem matAbs_transpose {k l : Type*} (M : Matrix k l ℝ) :
    matAbs Mᵀ = (matAbs M)ᵀ := by ext i j; simp
/-- Real spectral radius of a square real matrix, computed in `ℂ` as
`(spectralRadius ℂ (B.map Complex.ofReal)).toReal`. -/
noncomputable def realSpectralRadius {n : Type*} [Fintype n] (B : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (B.map Complex.ofReal)).toReal
/-- Definitional formula for `realSpectralRadius`. -/
theorem realSpectralRadius_def {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    realSpectralRadius B = (spectralRadius ℂ (B.map Complex.ofReal)).toReal := rfl
/-- `realSpectralRadius B` is always nonnegative. -/
theorem realSpectralRadius_nonneg {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    0 ≤ realSpectralRadius B := ENNReal.toReal_nonneg
/-- `realSpectralRadius 0 = 0`. -/
@[simp, grind =] theorem realSpectralRadius_zero {n : Type*} [Fintype n] :
    realSpectralRadius (0 : Matrix n n ℝ) = 0 := by simp [realSpectralRadius_def]
/-- Equivalence between `realSpectralRadius B < 1` and
`spectralRadius ℂ (B.map Complex.ofReal) < 1`. -/
theorem realSpectralRadius_lt_one_iff {n : Type*} [Fintype n]
    (B : Matrix n n ℝ) :
    realSpectralRadius B < 1 ↔ spectralRadius ℂ (B.map Complex.ofReal) < 1 := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hlt : spectralRadius ℂ (B.map Complex.ofReal) < ⊤ :=
    (spectralRadius_le_nnNorm _).trans_lt ENNReal.coe_lt_top
  rw [realSpectralRadius_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_lt_toReal hlt.ne ENNReal.one_ne_top

private lemma spectralRadius_eq_zero_of_sq_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (hsq : B ^ 2 = 0) :
    spectralRadius ℂ (B.map Complex.ofReal) = 0 := by
  let T : Matrix n n ℂ := B.map Complex.ofReal
  have hTsq : T ^ 2 = 0 := by
    change (B.map (Complex.ofRealHom : ℝ →+* ℂ)) ^ 2 = 0
    rw [← RingHom.mapMatrix_apply, ← map_pow, hsq, map_zero]
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) bot_le
  by_contra hne
  have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hne
  have hunit : IsUnit (k • (1 : Matrix n n ℂ) - T) := by
    refine isUnit_iff_exists_inv.mpr ⟨k⁻¹ • 1 + (k⁻¹ ^ 2) • T, ?_⟩
    have h1 : (k • (1 : Matrix n n ℂ)) * (k⁻¹ • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hk0,
        one_smul]
    have h2 : (k • (1 : Matrix n n ℂ)) * ((k⁻¹ ^ 2) • T) = k⁻¹ • T := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        show k * k⁻¹ ^ 2 = k⁻¹ by field_simp]
    have h3 : T * (k⁻¹ • (1 : Matrix n n ℂ)) = k⁻¹ • T := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    have h4 : T * ((k⁻¹ ^ 2) • T) = 0 := by
      rw [Matrix.mul_smul, ← pow_two, hTsq, smul_zero]
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3, h4, add_zero,
      add_sub_cancel_right]
  have hnot := (spectrum.mem_iff.mp hk)
  change ¬ IsUnit (algebraMap ℂ (Matrix n n ℂ) k - T) at hnot
  rw [Algebra.algebraMap_eq_smul_one] at hnot
  exact hnot hunit

/-- If `B ^ 2 = 0`, then `realSpectralRadius B = 0`. -/
theorem realSpectralRadius_eq_zero_of_sq_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (hsq : B ^ 2 = 0) : realSpectralRadius B = 0 := by
  rw [realSpectralRadius_def, spectralRadius_eq_zero_of_sq_eq_zero B hsq, ENNReal.toReal_zero]

private lemma norm_toEuclideanLin_le_singularValues_zero_of_abs_le {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {Δ R : Matrix m n ℝ} (habs : ∀ i j, |Δ i j| ≤ R i j)
    (x : EuclideanSpace ℝ n) :
    ‖Δ.toEuclideanLin x‖ ≤ (Matrix.toEuclideanLin R).singularValues 0 * ‖x‖ := by
  open scoped Matrix.Norms.L2Operator in
  let absX : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ |x j|
  have hnorm_absX : ‖absX‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [absX, EuclideanSpace.norm_sq_eq, sq_abs]
  have hcoord : ∀ i : m, ‖(Δ.toEuclideanLin x) i‖ ≤ (R.toEuclideanLin absX) i := fun i ↦ by
    change |∑ j, Δ i j * x j| ≤ ∑ j, R i j * |x j|
    calc |∑ j, Δ i j * x j|
        ≤ ∑ j, |Δ i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |Δ i j| * |x j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j, R i j * |x j| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (habs i j) (abs_nonneg _)
  have hnn : ∀ i : m, 0 ≤ (R.toEuclideanLin absX) i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg ((abs_nonneg _).trans (habs i j)) (abs_nonneg _)
  have hnorm_le : ‖Δ.toEuclideanLin x‖ ≤ ‖R.toEuclideanLin absX‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [Real.norm_of_nonneg (hnn i)] using pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
  have hR_norm : ‖R.toEuclideanLin absX‖ ≤ ‖R‖ * ‖absX‖ := R.l2_opNorm_mulVec absX
  rw [Matrix.l2_opNorm_eq_singularValues_zero] at hR_norm
  exact hnorm_le.trans (hR_norm.trans_eq (by rw [hnorm_absX]))

/-- **Singular-value full-rank sufficiency criterion**: if `Fintype.card n ≤ Fintype.card m` and
`σ_max(rad A) < σ_min(mid A)`, then `A` has full rank. -/
theorem hasFullRank_of_opNorm_radMatrix_lt_minSingularValue_midMatrix {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : IntervalMatrix m n} (hmn : Fintype.card n ≤ Fintype.card m)
    (hsig : (Matrix.toEuclideanLin A.radMatrix).singularValues 0 < A.midMatrix.minSingularValue) :
    A.HasFullRank := by
  intro M hM
  rw [hasFullRankReal_iff_toEuclideanLin_injective hmn]
  refine (injective_iff_map_eq_zero M.toEuclideanLin).mpr fun x hx ↦ ?_
  by_contra hx0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let Δ : Matrix m n ℝ := M - A.midMatrix
  have hΔ : ∀ i j, |Δ i j| ≤ A.radMatrix i j := fun i j ↦
    (A.mem_iff_abs_sub_midMatrix_le_radMatrix M).mp hM i j
  have hpert := norm_toEuclideanLin_le_singularValues_zero_of_abs_le hΔ x
  have hcoerc := A.midMatrix.minSingularValue_mul_norm_le x
  have hsplit : M.toEuclideanLin x = A.midMatrix.toEuclideanLin x + Δ.toEuclideanLin x := by
    apply WithLp.ofLp_injective 2; ext i; simp [Δ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have htri : ‖A.midMatrix.toEuclideanLin x‖ ≤ ‖M.toEuclideanLin x‖ + ‖Δ.toEuclideanLin x‖ := by
    rw [hsplit]
    simpa [add_sub_cancel_right] using
      norm_sub_le (A.midMatrix.toEuclideanLin x + Δ.toEuclideanLin x) (Δ.toEuclideanLin x)
  have hgap : 0 < (A.midMatrix.minSingularValue -
      (Matrix.toEuclideanLin A.radMatrix).singularValues 0) * ‖x‖ :=
    mul_pos (sub_pos.mpr hsig) hx_pos
  have hpos : 0 < ‖M.toEuclideanLin x‖ := by linarith
  rw [hx, norm_zero] at hpos
  exact lt_irrefl 0 hpos

section
open scoped Matrix.Norms.L2Operator

/-- Operator-norm form of the singular-value full-rank sufficiency criterion (`‖A.radMatrix‖ <
A.midMatrix.minSingularValue` in the `Matrix.Norms.L2Operator` scope). -/
theorem hasFullRank_of_l2_opNorm_radMatrix_lt_minSingularValue_midMatrix {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {A : IntervalMatrix m n}
    (hmn : Fintype.card n ≤ Fintype.card m)
    (hsig : ‖A.radMatrix‖ < A.midMatrix.minSingularValue) :
    A.HasFullRank := by
  rw [Matrix.l2_opNorm_eq_singularValues_zero] at hsig
  exact hasFullRank_of_opNorm_radMatrix_lt_minSingularValue_midMatrix hmn hsig

end

private lemma mulVec_nonneg_mono {n : Type*} [Fintype n] {B : Matrix n n ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {u v : n → ℝ} (huv : ∀ j, u j ≤ v j) (i : n) :
    (B *ᵥ u) i ≤ (B *ᵥ v) i :=
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hB i j)

/-- **Repaired spectral-radius full-rank sufficiency criterion**: if
`Fintype.card n ≤ Fintype.card m`, `A.midMatrix` has full rank, and
`realSpectralRadius (matAbs A.midMatrix.pinv * A.radMatrix) < 1`, then `A` has full rank. -/
theorem hasFullRank_of_spectralRadius_abs_pinv_midMatrix_mul_radMatrix_lt_one {m n : Type*}
    [Fintype m] [Fintype n] {A : IntervalMatrix m n}
    (hmn : Fintype.card n ≤ Fintype.card m) (hmid : HasFullRankReal A.midMatrix)
    (hrho : realSpectralRadius (matAbs A.midMatrix.pinv * A.radMatrix) < 1) :
    A.HasFullRank := by
  classical
  intro M hM
  rw [hasFullRankReal_iff_mulVec_injective hmn]
  refine (injective_iff_map_eq_zero M.mulVecLin).mpr fun x hx ↦ ?_
  change M *ᵥ x = 0 at hx
  let Δ : Matrix m n ℝ := M - A.midMatrix
  have hΔ : ∀ i j, |Δ i j| ≤ A.radMatrix i j := fun i j ↦
    (A.mem_iff_abs_sub_midMatrix_le_radMatrix M).mp hM i j
  have hpinv : A.midMatrix.pinv * A.midMatrix = 1 := pinv_mul_self_of_hasFullRankReal hmn hmid
  have hx_eq : x = -((A.midMatrix.pinv * Δ) *ᵥ x) := by
    have hmul : A.midMatrix.pinv *ᵥ (M *ᵥ x) = 0 := by rw [hx, Matrix.mulVec_zero]
    have hdecomp : M = A.midMatrix + Δ := by ext i j; simp [Δ]
    rw [hdecomp, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, hpinv,
      Matrix.one_mulVec, Matrix.mulVec_mulVec] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  let absX : n → ℝ := fun j ↦ |x j|
  let B : Matrix n n ℝ := matAbs A.midMatrix.pinv * A.radMatrix
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
    dsimp only [B]; rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (matAbs_nonneg _ _ _) (A.radMatrix_nonneg l j)
  have hstep : ∀ i : n, absX i ≤ (B *ᵥ absX) i := fun i ↦ by
    have hxi : absX i = |((A.midMatrix.pinv * Δ) *ᵥ x) i| := by
      dsimp only [absX]; conv_lhs => rw [hx_eq]
      simp
    rw [hxi, ← Matrix.mulVec_mulVec]
    calc |∑ k, A.midMatrix.pinv i k * (Δ *ᵥ x) k|
        ≤ ∑ k, |A.midMatrix.pinv i k * (Δ *ᵥ x) k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |A.midMatrix.pinv i k| * |∑ j, Δ k j * x j| :=
          Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ k, |A.midMatrix.pinv i k| * ∑ j, |Δ k j * x j| :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ ∑ k, |A.midMatrix.pinv i k| * ∑ j, A.radMatrix k j * absX j := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hΔ k j) (abs_nonneg _)
      _ = (matAbs A.midMatrix.pinv *ᵥ (A.radMatrix *ᵥ absX)) i := rfl
      _ = (B *ᵥ absX) i := by rw [Matrix.mulVec_mulVec]
  have hiter : ∀ k : ℕ, ∀ i : n, absX i ≤ ((B ^ k) *ᵥ absX) i := fun k ↦ by
    induction k with
    | zero => intro i; simp [absX]
    | succ k ih =>
      intro i; rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hstep i).trans (mulVec_nonneg_mono hB_nn ih i)
  have htendC : Filter.Tendsto (fun k : ℕ ↦ (B.map Complex.ofReal) ^ k) Filter.atTop (nhds 0) :=
    (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mpr
      ((realSpectralRadius_lt_one_iff B).mp hrho)
  have hcont : Continuous (fun T : Matrix n n ℂ ↦ T *ᵥ (Complex.ofReal ∘ absX)) := by
    refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
  have htendVecC : Filter.Tendsto (fun k : ℕ ↦ (B.map Complex.ofReal) ^ k *ᵥ
      (Complex.ofReal ∘ absX)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Matrix.zero_mulVec] using (hcont.tendsto 0).comp htendC
  ext i
  have hvec_tend : Filter.Tendsto (fun k : ℕ ↦ ((B ^ k) *ᵥ absX) i) Filter.atTop (nhds 0) := by
    have hcoord := ((continuous_apply i : Continuous fun v : n → ℂ ↦ v i).tendsto 0).comp
      htendVecC
    have hre : Filter.Tendsto (fun k ↦ (((B.map Complex.ofReal) ^ k *ᵥ
        (Complex.ofReal ∘ absX)) i).re) Filter.atTop (nhds (0 : ℝ)) := by
      rw [← Complex.zero_re]
      exact (Complex.continuous_re.tendsto 0).comp hcoord
    refine hre.congr fun k ↦ ?_
    have hpow : (B.map Complex.ofReal) ^ k = (B ^ k).map Complex.ofReal := by
      change (B.map (Complex.ofRealHom : ℝ →+* ℂ)) ^ k = (B ^ k).map (Complex.ofRealHom : ℝ →+* ℂ)
      rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
    rw [hpow, Matrix.mulVec, dotProduct]
    simp [Matrix.mulVec, dotProduct]
  have hle0 := ge_of_tendsto hvec_tend (Filter.Eventually.of_forall fun k ↦ hiter k i)
  exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg (x i)))

/-- **Counterexample to the literal parenthesization `|(mid A)|⁺ * rad A`**: there exists a `2 × 2`
interval matrix `A` whose midpoint matrix has full rank and satisfies
`realSpectralRadius ((matAbs A.midMatrix).pinv * A.radMatrix) < 1`, yet `A` is not full rank. -/
theorem exists_counterexample_literal_criteria1 :
    ∃ A : IntervalMatrix (Fin 2) (Fin 2),
      HasFullRankReal A.midMatrix ∧
      realSpectralRadius ((matAbs A.midMatrix).pinv * A.radMatrix) < 1 ∧
      ¬ A.HasFullRank := by
  let lo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![-3, -3], ![-7, -3] ]
  let hi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![1, -3], ![-3, -3] ]
  let A : IntervalMatrix (Fin 2) (Fin 2) := Matrix.of fun i j ↦ ⟨lo i j, hi i j, by
    fin_cases i <;> fin_cases j <;> norm_num [lo, hi]⟩
  have hmid : A.midMatrix = Matrix.of ![ ![-1, -3], ![-5, -3] ] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, lo, hi, RealInterval.mid_def]
  have hrad : A.radMatrix = Matrix.of ![ ![2, 0], ![2, 0] ] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, lo, hi, RealInterval.rad_def]
  have hmid_rank : HasFullRankReal A.midMatrix :=
    (hasFullRankReal_iff_isUnit A.midMatrix).mpr <| by
      rw [Matrix.isUnit_iff_isUnit_det, hmid, Matrix.det_fin_two_of]; norm_num
  let B : Matrix (Fin 2) (Fin 2) ℝ := matAbs A.midMatrix
  have hB : B = Matrix.of ![ ![1, 3], ![5, 3] ] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, hmid]
  let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![-1 / 4, 1 / 4], ![5 / 12, -1 / 12] ]
  have hBBinv : B * Binv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Binv, hB, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hB_pinv : B.pinv = Binv :=
    (Matrix.IsUnit.pinv_eq_inv (isUnit_iff_exists_inv.mpr ⟨Binv, hBBinv⟩)).trans
      (Matrix.inv_eq_right_inv hBBinv)
  let P : Matrix (Fin 2) (Fin 2) ℝ := B.pinv * A.radMatrix
  have hP : P = Matrix.of ![ ![0, 0], ![2 / 3, 0] ] := by
    dsimp only [P]; rw [hB_pinv, hrad]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Binv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hP_sq : P ^ 2 = 0 := by
    rw [sq, hP]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hrho : realSpectralRadius ((matAbs A.midMatrix).pinv * A.radMatrix) < 1 := by
    change realSpectralRadius P < 1
    rw [realSpectralRadius_eq_zero_of_sq_eq_zero P hP_sq]
    exact zero_lt_one
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![-3, -3], ![-3, -3] ]
  have hS_mem : A.mem S := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A, lo, hi, S, RealInterval.mem_def]
  have hS_not_unit : ¬ IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det, show S.det = 0 by rw [Matrix.det_fin_two_of]; norm_num]
    exact not_isUnit_zero
  exact ⟨A, hmid_rank, hrho, fun hfull ↦
    hS_not_unit ((hasFullRankReal_iff_isUnit S).mp (hfull S hS_mem))⟩

end FullRankCriteria
end FullRankRealAndInterval

/-! ### Interval quantities, dependence, least-squares sets, and extended systems -/

section IntervalQuantities

/-- An *interval quantity* (interval parameter) over an underlying state space `Ω`, pairing a
real-valued variable `val : Ω → ℝ` with an enclosing interval `bounds : RealInterval`. -/
@[ext]
structure IntervalQuantity (Ω : Type*) where
  /-- Real-valued realization of the quantity at parameter state `ω`. -/
  val : Ω → ℝ
  /-- Guaranteed enclosing interval for all realizations of `val`. -/
  bounds : NumericalAnalysis.RealInterval
  /-- Soundness invariant: every realization lies in `bounds`. -/
  mem_bounds : ∀ ω, bounds.mem (val ω)

/-- A family of interval quantities is *independent* (untied) if every tuple of values within the
coordinate intervals is jointly attained by some state `ω : Ω`. -/
def AreIndependent {Ω ι : Type*} (q : ι → IntervalQuantity Ω) : Prop :=
  ∀ z : ι → ℝ, (∀ i, (q i).bounds.mem (z i)) → ∃ ω : Ω, ∀ i, (q i).val ω = z i
/-- A family of interval quantities is *dependent* (tied) if it is not independent. -/
def AreDependent {Ω ι : Type*} (q : ι → IntervalQuantity Ω) : Prop := ¬ AreIndependent q
/-- Definitional unfolding of `AreIndependent`. -/
theorem areIndependent_def {Ω ι : Type*} (q : ι → IntervalQuantity Ω) :
    AreIndependent q ↔
      ∀ z : ι → ℝ, (∀ i, (q i).bounds.mem (z i)) → ∃ ω : Ω, ∀ i, (q i).val ω = z i := Iff.rfl
/-- Simplification characterization of `AreIndependent`. -/
@[simp, grind =] theorem areIndependent_iff {Ω ι : Type*} {q : ι → IntervalQuantity Ω} :
    AreIndependent q ↔
      ∀ z : ι → ℝ, (∀ i, (q i).bounds.mem (z i)) → ∃ ω : Ω, ∀ i, (q i).val ω = z i := Iff.rfl
/-- Definitional unfolding of `AreDependent`. -/
theorem areDependent_def {Ω ι : Type*} (q : ι → IntervalQuantity Ω) :
    AreDependent q ↔ ¬ AreIndependent q := Iff.rfl
/-- Simplification characterization of `AreDependent`. -/
@[simp, grind =] theorem areDependent_iff {Ω ι : Type*} {q : ι → IntervalQuantity Ω} :
    AreDependent q ↔ ¬ AreIndependent q := Iff.rfl

/-- Coordinate projections on the member box of an interval vector form an independent family of
interval quantities. -/
theorem areIndependent_intervalVec_coords {m : Type*} (b : IntervalVec m) :
    AreIndependent (Ω := {v : m → ℝ // b.mem v}) fun i ↦
      ⟨fun v ↦ v.1 i, b i, fun v ↦ v.2 i⟩ := fun z hz ↦ ⟨⟨z, hz⟩, fun _ ↦ rfl⟩

/-- **Dependence of interval normal-equation entries**: there exist a `2 × 1` interval matrix `A`
and `2`-vector `b` such that the normal-equation matrix entry `(Mᵀ * M) 0 0` and right-hand-side
entry `(Mᵀ *ᵥ v) 0` over `{ (M, v) | A.mem M ∧ b.mem v }` are dependent. -/
theorem exists_areDependent_normalEquation_fin_two_one :
    ∃ (A : IntervalMatrix (Fin 2) (Fin 1)) (b : IntervalVec (Fin 2))
      (q : Fin 2 → IntervalQuantity {p : Matrix (Fin 2) (Fin 1) ℝ × (Fin 2 → ℝ) //
        A.mem p.1 ∧ b.mem p.2}),
      (∀ p, (q 0).val p = ((p.1.1)ᵀ * p.1.1) 0 0 ∧ (q 1).val p = ((p.1.1)ᵀ *ᵥ p.1.2) 0) ∧
      AreDependent q := by
  let A : IntervalMatrix (Fin 2) (Fin 1) :=
    Matrix.of ![ ![⟨-1, 1, by norm_num⟩], ![⟨0, 1, by norm_num⟩] ]
  let b : IntervalVec (Fin 2) := ![⟨1, 1, le_rfl⟩, ⟨0, 0, le_rfl⟩]
  let Ω := {p : Matrix (Fin 2) (Fin 1) ℝ × (Fin 2 → ℝ) // A.mem p.1 ∧ b.mem p.2}
  let q₀ : IntervalQuantity Ω :=
    { val := fun p ↦ ((p.1.1)ᵀ * p.1.1) 0 0
      bounds := ⟨0, 2, by norm_num⟩
      mem_bounds := fun p ↦ by
        have h0 : -1 ≤ p.1.1 0 0 ∧ p.1.1 0 0 ≤ 1 := p.2.1 0 0
        have h1 : 0 ≤ p.1.1 1 0 ∧ p.1.1 1 0 ≤ 1 := p.2.1 1 0
        have hexp : ((p.1.1)ᵀ * p.1.1) 0 0 = p.1.1 0 0 ^ 2 + p.1.1 1 0 ^ 2 := by
          simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
        rw [RealInterval.mem_def, hexp]
        exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), by nlinarith [h0.1, h0.2, h1.1, h1.2]⟩ }
  let q₁ : IntervalQuantity Ω :=
    { val := fun p ↦ ((p.1.1)ᵀ *ᵥ p.1.2) 0
      bounds := ⟨-1, 1, by norm_num⟩
      mem_bounds := fun p ↦ by
        have h0 : -1 ≤ p.1.1 0 0 ∧ p.1.1 0 0 ≤ 1 := p.2.1 0 0
        have hb0 : p.1.2 0 = 1 := le_antisymm (p.2.2 0).2 (p.2.2 0).1
        have hb1 : p.1.2 1 = 0 := le_antisymm (p.2.2 1).2 (p.2.2 1).1
        have hexp : ((p.1.1)ᵀ *ᵥ p.1.2) 0 = p.1.1 0 0 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb0, hb1]
        rw [RealInterval.mem_def, hexp]; exact h0 }
  let q : Fin 2 → IntervalQuantity Ω := ![q₀, q₁]
  refine ⟨A, b, q, fun p ↦ ⟨rfl, rfl⟩, fun hind ↦ ?_⟩
  let z : Fin 2 → ℝ := ![0, 1]
  have hz : ∀ i : Fin 2, (q i).bounds.mem (z i) := fun i ↦ by
    fin_cases i <;> norm_num [q, q₀, q₁, z, RealInterval.mem_def]
  obtain ⟨p, hp⟩ := hind z hz
  have hp0 : ((p.1.1)ᵀ * p.1.1) 0 0 = 0 := by simpa [q, q₀, z] using hp 0
  have hp1 : ((p.1.1)ᵀ *ᵥ p.1.2) 0 = 1 := by simpa [q, q₁, z] using hp 1
  have hb0 : p.1.2 0 = 1 := le_antisymm (p.2.2 0).2 (p.2.2 0).1
  have hb1 : p.1.2 1 = 0 := le_antisymm (p.2.2 1).2 (p.2.2 1).1
  have hsq : p.1.1 0 0 ^ 2 + p.1.1 1 0 ^ 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using hp0
  have hval : p.1.1 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb0, hb1] using hp1
  nlinarith [sq_nonneg (p.1.1 1 0)]

end IntervalQuantities

section LeastSquaresAndExtendedSystems

/-- The least-squares solution set of an interval linear system `A x = b`, consisting of all
`x : n → ℝ` minimizing `‖M x - v‖₂` for some `M ∈ A` and `v ∈ b`. -/
def lsqSolSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : IntervalMatrix m n) (b : IntervalVec m) : Set (n → ℝ) :=
  {x : n → ℝ | ∃ (M : Matrix m n ℝ) (v : m → ℝ),
    A.mem M ∧ b.mem v ∧ M.IsLeastSquaresSol (WithLp.toLp 2 v) (WithLp.toLp 2 x)}
/-- Definitional unfolding of `lsqSolSet`. -/
theorem lsqSolSet_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : IntervalMatrix m n) (b : IntervalVec m) :
    lsqSolSet A b = {x : n → ℝ | ∃ (M : Matrix m n ℝ) (v : m → ℝ),
      A.mem M ∧ b.mem v ∧ M.IsLeastSquaresSol (WithLp.toLp 2 v) (WithLp.toLp 2 x)} := rfl
/-- Membership characterization for `lsqSolSet`. -/
@[simp, grind =] theorem mem_lsqSolSet_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : IntervalMatrix m n} {b : IntervalVec m} {x : n → ℝ} :
    x ∈ lsqSolSet A b ↔ ∃ (M : Matrix m n ℝ) (v : m → ℝ),
      A.mem M ∧ b.mem v ∧ M.IsLeastSquaresSol (WithLp.toLp 2 v) (WithLp.toLp 2 x) := Iff.rfl

/-- The normal-equation solution set of an interval linear system `A x = b`, consisting of all
`x : n → ℝ` solving `Mᵀ M x = Mᵀ v` for some `M ∈ A` and `v ∈ b`. -/
def normalSolSet {m n : Type*} [Fintype m] [Fintype n]
    (A : IntervalMatrix m n) (b : IntervalVec m) : Set (n → ℝ) :=
  {x : n → ℝ | ∃ (M : Matrix m n ℝ) (v : m → ℝ), A.mem M ∧ b.mem v ∧ (Mᵀ * M) *ᵥ x = Mᵀ *ᵥ v}
/-- Definitional unfolding of `normalSolSet`. -/
theorem normalSolSet_def {m n : Type*} [Fintype m] [Fintype n]
    (A : IntervalMatrix m n) (b : IntervalVec m) :
    normalSolSet A b = {x : n → ℝ | ∃ (M : Matrix m n ℝ) (v : m → ℝ),
      A.mem M ∧ b.mem v ∧ (Mᵀ * M) *ᵥ x = Mᵀ *ᵥ v} := rfl
/-- Membership characterization for `normalSolSet`. -/
@[simp, grind =] theorem mem_normalSolSet_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : IntervalMatrix m n} {b : IntervalVec m} {x : n → ℝ} :
    x ∈ normalSolSet A b ↔ ∃ (M : Matrix m n ℝ) (v : m → ℝ),
      A.mem M ∧ b.mem v ∧ (Mᵀ * M) *ᵥ x = Mᵀ *ᵥ v := Iff.rfl

/-- Unconditional equality between the interval least-squares solution set and the normal-equation
solution set (valid even without full rank). -/
theorem lsqSolSet_eq_normalSolSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : IntervalMatrix m n) (b : IntervalVec m) : lsqSolSet A b = normalSolSet A b := by
  ext x
  simp only [mem_lsqSolSet_iff, mem_normalSolSet_iff]
  refine exists₂_congr fun M v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isLeastSquaresSol_iff_normal_mulVec (A := M) (b := WithLp.toLp 2 v)
      (x := WithLp.toLp 2 x))

/-- Every interval least-squares solution set is nonempty, containing
`A.midMatrix.pinv *ᵥ b.midVec`. -/
theorem lsqSolSet_nonempty {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : IntervalMatrix m n) (b : IntervalVec m) : (lsqSolSet A b).Nonempty := by
  refine ⟨A.midMatrix.pinv *ᵥ b.midVec, ?_⟩
  rw [lsqSolSet_eq_normalSolSet, mem_normalSolSet_iff]
  refine ⟨A.midMatrix, b.midVec, A.mem_midMatrix, b.mem_midVec, ?_⟩
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.conjTranspose_mul_self_mulVec_pinv A.midMatrix b.midVec

/-- Under full column rank (`m ≥ n` and `A.HasFullRank`), membership in `lsqSolSet A b` is
characterized explicitly by `(Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ v)`. -/
theorem mem_lsqSolSet_iff_eq_inv_normal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hmn : Fintype.card n ≤ Fintype.card m) {A : IntervalMatrix m n} (hA : A.HasFullRank)
    (b : IntervalVec m) (x : n → ℝ) :
    x ∈ lsqSolSet A b ↔ ∃ (M : Matrix m n ℝ) (v : m → ℝ),
      A.mem M ∧ b.mem v ∧ x = (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ v) := by
  rw [lsqSolSet_eq_normalSolSet, mem_normalSolSet_iff]
  refine exists₂_congr fun M v ↦ ⟨?_, ?_⟩
  · rintro ⟨hM, hv, heq⟩
    refine ⟨hM, hv, ?_⟩
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      ((hasFullRankReal_iff_isUnit_transpose_mul_self hmn M).mp (hA M hM))
    calc x = ((Mᵀ * M)⁻¹ * (Mᵀ * M)) *ᵥ x := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (Mᵀ * M)⁻¹ *ᵥ ((Mᵀ * M) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ v) := by rw [heq]
  · rintro ⟨hM, hv, rfl⟩
    refine ⟨hM, hv, ?_⟩
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      ((hasFullRankReal_iff_isUnit_transpose_mul_self hmn M).mp (hA M hM))
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Under full column rank (`m ≥ n` and `A.HasFullRank`), membership in `lsqSolSet A b` is
characterized explicitly by `x = M.pinv *ᵥ v`. -/
theorem mem_lsqSolSet_iff_eq_pinv_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hmn : Fintype.card n ≤ Fintype.card m) {A : IntervalMatrix m n} (hA : A.HasFullRank)
    (b : IntervalVec m) (x : n → ℝ) :
    x ∈ lsqSolSet A b ↔ ∃ (M : Matrix m n ℝ) (v : m → ℝ),
      A.mem M ∧ b.mem v ∧ x = M.pinv *ᵥ v := by
  rw [mem_lsqSolSet_iff_eq_inv_normal hmn hA b x]
  refine exists₂_congr fun M v ↦ ⟨?_, ?_⟩ <;> rintro ⟨hM, hv, rfl⟩ <;>
    exact ⟨hM, hv, by rw [pinv_eq_of_hasFullRankReal hmn (hA M hM), Matrix.mulVec_mulVec]⟩

/-- The symmetric `(m + n) × (m + n)` extended point matrix `[I, M; Mᵀ, 0]` associated with
`M : Matrix m n ℝ`. -/
def extendedPointMatrix {m n : Type*} [DecidableEq m] (M : Matrix m n ℝ) :
    Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 1 M Mᵀ 0
/-- The extended `(m + n)`-vector `[v; 0]` associated with a point right-hand side `v : m → ℝ`. -/
def extendedPointRhs {m n : Type*} (v : m → ℝ) : m ⊕ n → ℝ := Sum.elim v 0
/-- Definitional formula for `extendedPointMatrix`. -/
theorem extendedPointMatrix_def {m n : Type*} [DecidableEq m] (M : Matrix m n ℝ) :
    extendedPointMatrix M = Matrix.fromBlocks 1 M Mᵀ 0 := rfl
/-- Definitional formula for `extendedPointRhs`. -/
theorem extendedPointRhs_def {m n : Type*} (v : m → ℝ) :
    extendedPointRhs (n := n) v = Sum.elim v 0 := rfl
/-- Block `(inl, inl)` entry of `extendedPointMatrix`. -/
@[simp, grind =] theorem extendedPointMatrix_inl_inl {m n : Type*} [DecidableEq m]
    (M : Matrix m n ℝ) (i j : m) :
    extendedPointMatrix M (Sum.inl i) (Sum.inl j) = (1 : Matrix m m ℝ) i j := rfl
/-- Block `(inl, inr)` entry of `extendedPointMatrix`. -/
@[simp, grind =] theorem extendedPointMatrix_inl_inr {m n : Type*} [DecidableEq m]
    (M : Matrix m n ℝ) (i : m) (j : n) :
    extendedPointMatrix M (Sum.inl i) (Sum.inr j) = M i j := rfl
/-- Block `(inr, inl)` entry of `extendedPointMatrix`. -/
@[simp, grind =] theorem extendedPointMatrix_inr_inl {m n : Type*} [DecidableEq m]
    (M : Matrix m n ℝ) (i : n) (j : m) :
    extendedPointMatrix M (Sum.inr i) (Sum.inl j) = M j i := rfl
/-- Block `(inr, inr)` entry of `extendedPointMatrix`. -/
@[simp, grind =] theorem extendedPointMatrix_inr_inr {m n : Type*} [DecidableEq m]
    (M : Matrix m n ℝ) (i j : n) :
    extendedPointMatrix M (Sum.inr i) (Sum.inr j) = 0 := rfl
/-- Left block value of `extendedPointRhs`. -/
@[simp, grind =] theorem extendedPointRhs_inl {m n : Type*} (v : m → ℝ) (i : m) :
    extendedPointRhs (n := n) v (Sum.inl i) = v i := rfl
/-- Right block value of `extendedPointRhs`. -/
@[simp, grind =] theorem extendedPointRhs_inr {m n : Type*} (v : m → ℝ) (j : n) :
    extendedPointRhs (n := n) v (Sum.inr j) = 0 := rfl
/-- Every extended point matrix `[I, M; Mᵀ, 0]` is symmetric. -/
theorem extendedPointMatrix_isSymm {m n : Type*} [DecidableEq m] (M : Matrix m n ℝ) :
    (extendedPointMatrix M).IsSymm :=
  Matrix.IsSymm.fromBlocks Matrix.isSymm_one rfl Matrix.isSymm_zero

/-- Point-level equivalence between the extended symmetric system `[I, M; Mᵀ, 0] [y; x] = [v; 0]`
and the normal equations `Mᵀ M x = Mᵀ v`. -/
theorem exists_extendedPointMatrix_mulVec_eq_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (M : Matrix m n ℝ) (v : m → ℝ) (x : n → ℝ) :
    (∃ y : m → ℝ, extendedPointMatrix M *ᵥ Sum.elim y x = extendedPointRhs v) ↔
      (Mᵀ * M) *ᵥ x = Mᵀ *ᵥ v := by
  constructor
  · rintro ⟨y, hy⟩
    rw [extendedPointMatrix_def, Matrix.fromBlocks_mulVec, extendedPointRhs_def] at hy
    have hinl : y + M *ᵥ x = v := funext fun i ↦ by
      simpa [Function.comp_def] using congrFun hy (Sum.inl i)
    have hinr : Mᵀ *ᵥ y = 0 := funext fun j ↦ by
      simpa [Function.comp_def] using congrFun hy (Sum.inr j)
    rw [eq_sub_of_add_eq hinl, Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at hinr
    exact hinr.symm
  · intro hnorm
    refine ⟨v - M *ᵥ x, ?_⟩
    rw [extendedPointMatrix_def, Matrix.fromBlocks_mulVec, extendedPointRhs_def]
    have hcomp1 : Sum.elim (v - M *ᵥ x) x ∘ Sum.inl = v - M *ᵥ x := rfl
    have hcomp2 : Sum.elim (v - M *ᵥ x) x ∘ Sum.inr = x := rfl
    rw [hcomp1, hcomp2, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, sub_add_cancel,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]

/-- Point-level regularity equivalence: when `m ≥ n`, `extendedPointMatrix M` is invertible iff
`M` has full column rank. -/
theorem isUnit_extendedPointMatrix_iff_hasFullRankReal {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (hmn : Fintype.card n ≤ Fintype.card m) (M : Matrix m n ℝ) :
    IsUnit (extendedPointMatrix M) ↔ HasFullRankReal M := by
  classical
  rw [← Matrix.mulVec_injective_iff_isUnit, hasFullRankReal_iff_isUnit_transpose_mul_self hmn,
    ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (extendedPointMatrix M).mulVecLin ↔
    Function.Injective (Mᵀ * M).mulVecLin
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  constructor
  · intro hinj x hx
    change (Mᵀ * M) *ᵥ x = 0 at hx
    have hz : (extendedPointMatrix M).mulVecLin (Sum.elim (-(M *ᵥ x)) x) = 0 := by
      change extendedPointMatrix M *ᵥ Sum.elim (-(M *ᵥ x)) x = 0
      rw [extendedPointMatrix_def, Matrix.fromBlocks_mulVec]
      have hcomp1 : Sum.elim (-(M *ᵥ x)) x ∘ Sum.inl = -(M *ᵥ x) := rfl
      have hcomp2 : Sum.elim (-(M *ᵥ x)) x ∘ Sum.inr = x := rfl
      rw [hcomp1, hcomp2, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, neg_add_cancel,
        Matrix.mulVec_neg, Matrix.mulVec_mulVec, hx, neg_zero]
      ext (i | j) <;> simp
    exact congrArg (fun f ↦ f ∘ Sum.inr) (hinj (Sum.elim (-(M *ᵥ x)) x) hz)
  · intro hinj z hz
    change extendedPointMatrix M *ᵥ z = 0 at hz
    have heq : extendedPointMatrix M *ᵥ Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) =
        extendedPointRhs (0 : m → ℝ) := by
      convert hz using 1
      · congr 1; ext (i | j) <;> simp
      · ext (i | j) <;> simp
    have hnorm := (exists_extendedPointMatrix_mulVec_eq_iff M 0 (z ∘ Sum.inr)).mp
      ⟨z ∘ Sum.inl, heq⟩
    rw [Matrix.mulVec_zero] at hnorm
    have hzr : z ∘ Sum.inr = 0 := hinj (z ∘ Sum.inr) hnorm
    rw [extendedPointMatrix_def, Matrix.fromBlocks_mulVec] at hz
    have hzl : z ∘ Sum.inl + M *ᵥ (z ∘ Sum.inr) = 0 := funext fun i ↦ by
      simpa [Function.comp_def] using congrFun hz (Sum.inl i)
    rw [hzr, Matrix.mulVec_zero, add_zero] at hzl
    ext (i | j)
    · exact congrFun hzl i
    · exact congrFun hzr j

/-- The symmetric `(m + n) × (m + n)` extended interval matrix `[I, A; Aᵀ, 0]` associated with
an interval matrix `A : IntervalMatrix m n`. -/
def extendedIntervalMatrix {m n : Type*} [DecidableEq m] (A : IntervalMatrix m n) :
    IntervalMatrix (m ⊕ n) (m ⊕ n) :=
  Matrix.fromBlocks (IntervalMatrix.singletonMatrix (1 : Matrix m m ℝ)) A A.transpose
    (IntervalMatrix.singletonMatrix (0 : Matrix n n ℝ))
/-- The extended `(m + n)`-dimensional interval right-hand side `[b; 0]` associated with
`b : IntervalVec m`. -/
def extendedIntervalRhs {m n : Type*} (b : IntervalVec m) : IntervalVec (m ⊕ n) :=
  Sum.elim b (IntervalVec.singletonVec (0 : n → ℝ))
/-- Definitional formula for `extendedIntervalMatrix`. -/
theorem extendedIntervalMatrix_def {m n : Type*} [DecidableEq m] (A : IntervalMatrix m n) :
    extendedIntervalMatrix A = Matrix.fromBlocks
      (IntervalMatrix.singletonMatrix (1 : Matrix m m ℝ)) A A.transpose
      (IntervalMatrix.singletonMatrix (0 : Matrix n n ℝ)) := rfl
/-- Definitional formula for `extendedIntervalRhs`. -/
theorem extendedIntervalRhs_def {m n : Type*} (b : IntervalVec m) :
    extendedIntervalRhs (n := n) b = Sum.elim b (IntervalVec.singletonVec (0 : n → ℝ)) := rfl
/-- Block `(inl, inl)` entry of `extendedIntervalMatrix`. -/
@[simp, grind =] theorem extendedIntervalMatrix_inl_inl {m n : Type*} [DecidableEq m]
    (A : IntervalMatrix m n) (i j : m) :
    extendedIntervalMatrix A (Sum.inl i) (Sum.inl j) =
      RealInterval.singleton ((1 : Matrix m m ℝ) i j) := rfl
/-- Block `(inl, inr)` entry of `extendedIntervalMatrix`. -/
@[simp, grind =] theorem extendedIntervalMatrix_inl_inr {m n : Type*} [DecidableEq m]
    (A : IntervalMatrix m n) (i : m) (j : n) :
    extendedIntervalMatrix A (Sum.inl i) (Sum.inr j) = A i j := rfl
/-- Block `(inr, inl)` entry of `extendedIntervalMatrix`. -/
@[simp, grind =] theorem extendedIntervalMatrix_inr_inl {m n : Type*} [DecidableEq m]
    (A : IntervalMatrix m n) (i : n) (j : m) :
    extendedIntervalMatrix A (Sum.inr i) (Sum.inl j) = A j i := rfl
/-- Block `(inr, inr)` entry of `extendedIntervalMatrix`. -/
@[simp, grind =] theorem extendedIntervalMatrix_inr_inr {m n : Type*} [DecidableEq m]
    (A : IntervalMatrix m n) (i j : n) :
    extendedIntervalMatrix A (Sum.inr i) (Sum.inr j) = RealInterval.singleton 0 := rfl
/-- Left block entry of `extendedIntervalRhs`. -/
@[simp, grind =] theorem extendedIntervalRhs_inl {m n : Type*} (b : IntervalVec m) (i : m) :
    extendedIntervalRhs (n := n) b (Sum.inl i) = b i := rfl
/-- Right block entry of `extendedIntervalRhs`. -/
@[simp, grind =] theorem extendedIntervalRhs_inr {m n : Type*} (b : IntervalVec m) (j : n) :
    extendedIntervalRhs (n := n) b (Sum.inr j) = RealInterval.singleton 0 := rfl
/-- Every extended interval matrix `[I, A; Aᵀ, 0]` is symmetric as an interval matrix. -/
theorem extendedIntervalMatrix_isSymmetric {m n : Type*} [DecidableEq m]
    (A : IntervalMatrix m n) : (extendedIntervalMatrix A).IsSymmetric := by
  rintro (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm]

/-- Exact bijection between symmetric real matrices in `extendedIntervalMatrix A` and real
matrices in `A` via `extendedPointMatrix`. -/
theorem mem_extendedIntervalMatrix_and_isSymm_iff {m n : Type*} [DecidableEq m]
    (A : IntervalMatrix m n) (Q : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    ((extendedIntervalMatrix A).mem Q ∧ Q.IsSymm) ↔
      ∃ M : Matrix m n ℝ, A.mem M ∧ Q = extendedPointMatrix M := by
  constructor
  · rintro ⟨hQ, hsymm⟩
    let M : Matrix m n ℝ := Matrix.of fun i j ↦ Q (Sum.inl i) (Sum.inr j)
    refine ⟨M, fun i j ↦ by simpa [M] using hQ (Sum.inl i) (Sum.inr j), ?_⟩
    ext (i | i) (j | j)
    · simpa using hQ (Sum.inl i) (Sum.inl j)
    · rfl
    · simpa [M] using hsymm.apply (Sum.inl j) (Sum.inr i)
    · simpa using hQ (Sum.inr i) (Sum.inr j)
  · rintro ⟨M, hM, rfl⟩
    refine ⟨?_, extendedPointMatrix_isSymm M⟩
    rintro (i | i) (j | j)
    · simp
    · exact hM i j
    · exact hM j i
    · simp

/-- Exact characterization of real vectors belonging to `extendedIntervalRhs b`. -/
theorem mem_extendedIntervalRhs_iff {m n : Type*} (b : IntervalVec m) (r : m ⊕ n → ℝ) :
    (extendedIntervalRhs b).mem r ↔ ∃ v : m → ℝ, b.mem v ∧ r = extendedPointRhs v := by
  constructor
  · intro hr
    refine ⟨fun i ↦ r (Sum.inl i), fun i ↦ hr (Sum.inl i), ?_⟩
    ext (i | j)
    · rfl
    · simpa using hr (Sum.inr j)
  · rintro ⟨v, hv, rfl⟩ (i | j)
    · exact hv i
    · simp

/-- Symmetry-restricted regularity of `extendedIntervalMatrix A` is equivalent to `A.HasFullRank`
whenever `m ≥ n`. -/
theorem extendedIntervalMatrix_isRegularOnSymm_iff_hasFullRank {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (hmn : Fintype.card n ≤ Fintype.card m)
    (A : IntervalMatrix m n) :
    (∀ Q : Matrix (m ⊕ n) (m ⊕ n) ℝ,
      (extendedIntervalMatrix A).mem Q → Q.IsSymm → IsUnit Q) ↔ A.HasFullRank := by
  constructor
  · intro hreg M hM
    exact (isUnit_extendedPointMatrix_iff_hasFullRankReal hmn M).mp
      (hreg (extendedPointMatrix M)
        ((mem_extendedIntervalMatrix_and_isSymm_iff A _).mpr ⟨M, hM, rfl⟩).1
        (extendedPointMatrix_isSymm M))
  · intro hfull Q hQ hsymm
    obtain ⟨M, hM, rfl⟩ := (mem_extendedIntervalMatrix_and_isSymm_iff A Q).mp ⟨hQ, hsymm⟩
    exact (isUnit_extendedPointMatrix_iff_hasFullRankReal hmn M).mpr (hfull M hM)

/-- The projected `x`-solution set of the symmetric extended interval system
`extendedIntervalMatrix A *ᵥ z = extendedIntervalRhs b`. -/
def extendedSolSet {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : IntervalMatrix m n) (b : IntervalVec m) : Set (n → ℝ) :=
  {x : n → ℝ | ∃ (Q : Matrix (m ⊕ n) (m ⊕ n) ℝ) (r : m ⊕ n → ℝ) (z : m ⊕ n → ℝ),
    (extendedIntervalMatrix A).mem Q ∧ (extendedIntervalRhs b).mem r ∧
      Q.IsSymm ∧ Q *ᵥ z = r ∧ x = z ∘ Sum.inr}
/-- Definitional unfolding of `extendedSolSet`. -/
theorem extendedSolSet_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : IntervalMatrix m n) (b : IntervalVec m) :
    extendedSolSet A b = {x : n → ℝ | ∃ (Q : Matrix (m ⊕ n) (m ⊕ n) ℝ) (r : m ⊕ n → ℝ)
      (z : m ⊕ n → ℝ), (extendedIntervalMatrix A).mem Q ∧ (extendedIntervalRhs b).mem r ∧
        Q.IsSymm ∧ Q *ᵥ z = r ∧ x = z ∘ Sum.inr} := rfl
/-- Membership characterization for `extendedSolSet`. -/
@[simp, grind =] theorem mem_extendedSolSet_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {A : IntervalMatrix m n} {b : IntervalVec m} {x : n → ℝ} :
    x ∈ extendedSolSet A b ↔ ∃ (Q : Matrix (m ⊕ n) (m ⊕ n) ℝ) (r : m ⊕ n → ℝ)
      (z : m ⊕ n → ℝ), (extendedIntervalMatrix A).mem Q ∧ (extendedIntervalRhs b).mem r ∧
        Q.IsSymm ∧ Q *ᵥ z = r ∧ x = z ∘ Sum.inr := Iff.rfl

/-- Equivalence between `lsqSolSet A b` and the point-block form of the symmetric extended
system. -/
theorem lsqSolSet_eq_extendedPointSolSet {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : IntervalMatrix m n) (b : IntervalVec m) :
    lsqSolSet A b = {x : n → ℝ | ∃ (M : Matrix m n ℝ) (v : m → ℝ) (y : m → ℝ),
      A.mem M ∧ b.mem v ∧ extendedPointMatrix M *ᵥ Sum.elim y x = extendedPointRhs v} := by
  rw [lsqSolSet_eq_normalSolSet]
  ext x
  simp only [mem_normalSolSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, v, hM, hv, hnorm⟩
    obtain ⟨y, hy⟩ := (exists_extendedPointMatrix_mulVec_eq_iff M v x).mpr hnorm
    exact ⟨M, v, y, hM, hv, hy⟩
  · rintro ⟨M, v, y, hM, hv, hy⟩
    exact ⟨M, v, hM, hv, (exists_extendedPointMatrix_mulVec_eq_iff M v x).mp ⟨y, hy⟩⟩

/-- Unconditional equivalence between the interval least-squares solution set and the projected
solution set of the symmetric extended interval system. -/
theorem lsqSolSet_eq_extendedSolSet {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : IntervalMatrix m n) (b : IntervalVec m) :
    lsqSolSet A b = extendedSolSet A b := by
  rw [lsqSolSet_eq_extendedPointSolSet]
  ext x
  simp only [Set.mem_ofPred_eq, mem_extendedSolSet_iff]
  constructor
  · rintro ⟨M, v, y, hM, hv, hy⟩
    refine ⟨extendedPointMatrix M, extendedPointRhs v, Sum.elim y x,
      ((mem_extendedIntervalMatrix_and_isSymm_iff A _).mpr ⟨M, hM, rfl⟩).1,
      (mem_extendedIntervalRhs_iff b _).mpr ⟨v, hv, rfl⟩,
      extendedPointMatrix_isSymm M, hy, rfl⟩
  · rintro ⟨Q, r, z, hQ, hr, hsymm, hQz, hxz⟩
    obtain ⟨M, hM, rfl⟩ := (mem_extendedIntervalMatrix_and_isSymm_iff A Q).mp ⟨hQ, hsymm⟩
    obtain ⟨v, hv, rfl⟩ := (mem_extendedIntervalRhs_iff b r).mp hr
    refine ⟨M, v, z ∘ Sum.inl, hM, hv, ?_⟩
    convert hQz using 2
    ext (i | j)
    · rfl
    · exact congrFun hxz j

/-- Equivalence between `normalSolSet A b` and `extendedSolSet A b`. -/
theorem normalSolSet_eq_extendedSolSet {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : IntervalMatrix m n) (b : IntervalVec m) :
    normalSolSet A b = extendedSolSet A b := by
  classical
  exact (lsqSolSet_eq_normalSolSet A b).symm.trans (lsqSolSet_eq_extendedSolSet A b)

/-- Alternative symmetric extended point matrix `[-I, M; Mᵀ, 0]` associated with `M : Matrix m n ℝ`.
-/
def altExtendedPointMatrix {m n : Type*} [DecidableEq m] (M : Matrix m n ℝ) :
    Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks (-1) M Mᵀ 0
/-- Alternative extended right-hand side `[0; Mᵀ v]` associated with `M` and `v`. -/
def altExtendedPointRhs {m n : Type*} [Fintype m] (M : Matrix m n ℝ) (v : m → ℝ) :
    m ⊕ n → ℝ := Sum.elim (0 : m → ℝ) (Mᵀ *ᵥ v)
/-- Definitional formula for `altExtendedPointMatrix`. -/
theorem altExtendedPointMatrix_def {m n : Type*} [DecidableEq m] (M : Matrix m n ℝ) :
    altExtendedPointMatrix M = Matrix.fromBlocks (-1) M Mᵀ 0 := rfl
/-- Definitional formula for `altExtendedPointRhs`. -/
theorem altExtendedPointRhs_def {m n : Type*} [Fintype m] (M : Matrix m n ℝ) (v : m → ℝ) :
    altExtendedPointRhs M v = Sum.elim (0 : m → ℝ) (Mᵀ *ᵥ v) := rfl
/-- Every alternative extended point matrix `[-I, M; Mᵀ, 0]` is symmetric. -/
theorem altExtendedPointMatrix_isSymm {m n : Type*} [DecidableEq m] (M : Matrix m n ℝ) :
    (altExtendedPointMatrix M).IsSymm :=
  Matrix.IsSymm.fromBlocks Matrix.isSymm_one.neg rfl Matrix.isSymm_zero

/-- Equivalence between the alternative extended symmetric system `[-I, M; Mᵀ, 0] [y; x] =
[0; Mᵀ v]` and the normal equations `Mᵀ M x = Mᵀ v`. -/
theorem exists_altExtendedPointMatrix_mulVec_eq_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (M : Matrix m n ℝ) (v : m → ℝ) (x : n → ℝ) :
    (∃ y : m → ℝ, altExtendedPointMatrix M *ᵥ Sum.elim y x = altExtendedPointRhs M v) ↔
      (Mᵀ * M) *ᵥ x = Mᵀ *ᵥ v := by
  constructor
  · rintro ⟨y, hy⟩
    rw [altExtendedPointMatrix_def, Matrix.fromBlocks_mulVec, altExtendedPointRhs_def] at hy
    have hinl : -y + M *ᵥ x = 0 := funext fun i ↦ by
      simpa [Function.comp_def, Matrix.neg_mulVec] using congrFun hy (Sum.inl i)
    have hinr : Mᵀ *ᵥ y = Mᵀ *ᵥ v := funext fun j ↦ by
      simpa [Function.comp_def] using congrFun hy (Sum.inr j)
    have hy_eq : y = M *ᵥ x := funext fun i ↦ by
      have hi : -y i + (M *ᵥ x) i = 0 := congrFun hinl i
      linarith
    rw [hy_eq, Matrix.mulVec_mulVec] at hinr
    exact hinr
  · intro hnorm
    refine ⟨M *ᵥ x, ?_⟩
    rw [altExtendedPointMatrix_def, Matrix.fromBlocks_mulVec, altExtendedPointRhs_def]
    have hcomp1 : Sum.elim (M *ᵥ x) x ∘ Sum.inl = M *ᵥ x := rfl
    have hcomp2 : Sum.elim (M *ᵥ x) x ∘ Sum.inr = x := rfl
    rw [hcomp1, hcomp2, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
      neg_add_cancel, Matrix.mulVec_mulVec, hnorm]

end LeastSquaresAndExtendedSystems

/-! ### Benchmark verification on the 3 × 2 interval linear system -/

section SampleBenchmark

/-- The `3 × 2` benchmark overdetermined interval matrix with midpoint `[-12, -6; -2, 2; 6, 12]`
and unit entry radii. -/
def sampleILSMatrix : IntervalMatrix (Fin 3) (Fin 2) :=
  Matrix.of ![
    ![⟨-13, -11, by norm_num⟩, ⟨-7, -5, by norm_num⟩],
    ![⟨-3, -1, by norm_num⟩, ⟨1, 3, by norm_num⟩],
    ![⟨5, 7, by norm_num⟩, ⟨11, 13, by norm_num⟩]
  ]
/-- The `3`-dimensional benchmark interval right-hand side `([-1, 0], [0, 1], [-1, 1])ᵀ`. -/
def sampleILSRhs : IntervalVec (Fin 3) :=
  ![⟨-1, 0, by norm_num⟩, ⟨0, 1, by norm_num⟩, ⟨-1, 1, by norm_num⟩]
/-- Entry radii of `sampleILSMatrix` all equal `1`. -/
theorem sampleILSMatrix_radMatrix :
    sampleILSMatrix.radMatrix = Matrix.of ![ ![1, 1], ![1, 1], ![1, 1] ] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sampleILSMatrix, RealInterval.rad_def]
/-- Midpoint matrix of `sampleILSMatrix`. -/
theorem sampleILSMatrix_midMatrix :
    sampleILSMatrix.midMatrix = Matrix.of ![ ![-12, -6], ![-2, 2], ![6, 12] ] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sampleILSMatrix, RealInterval.mid_def]

/-- `sampleILSMatrix` satisfies the singular-value full-rank criterion and hence has full rank. -/
theorem sampleILSMatrix_hasFullRank : sampleILSMatrix.HasFullRank := by
  open scoped Matrix.Norms.L2Operator in
  have hrad_le : (Matrix.toEuclideanLin sampleILSMatrix.radMatrix).singularValues 0 ≤
      Real.sqrt 6 := by
    rw [← Matrix.l2_opNorm_eq_singularValues_zero]
    have hnorm := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul
      sampleILSMatrix.radMatrix).1
    refine hnorm.trans_eq ?_
    rw [sampleILSMatrix_radMatrix, Fin.sum_univ_three]
    norm_num [Fin.sum_univ_two]
  have hmid_ge : Real.sqrt 44 ≤ sampleILSMatrix.midMatrix.minSingularValue := by
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
      ⟨Fintype.card (Fin 2) - 1, by simp [finrank_euclideanSpace]⟩
    let u : EuclideanSpace ℝ (Fin 2) :=
      sampleILSMatrix.midMatrix.toEuclideanLin.rightSingularBasis idx
    have hu_norm : ‖u‖ = 1 :=
      sampleILSMatrix.midMatrix.toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hu_val : ‖sampleILSMatrix.midMatrix.toEuclideanLin u‖ =
        sampleILSMatrix.midMatrix.minSingularValue := by
      simp [Matrix.minSingularValue_def, u, idx]
    have hquad : 44 ≤ ‖sampleILSMatrix.midMatrix.toEuclideanLin u‖ ^ 2 := by
      have hsum : ‖sampleILSMatrix.midMatrix.toEuclideanLin u‖ ^ 2 =
          184 * u 0 ^ 2 + 280 * u 0 * u 1 + 184 * u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sampleILSMatrix_midMatrix]
        simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        ring
      have hunit : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu_norm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hsum]
      nlinarith [sq_nonneg (u 0 + u 1), hunit]
    rw [← hu_val]
    exact Real.sqrt_le_iff.mpr ⟨sampleILSMatrix.midMatrix.minSingularValue_nonneg.trans_eq
      hu_val.symm, hquad⟩
  have hlt : Real.sqrt 6 < Real.sqrt 44 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact hasFullRank_of_opNorm_radMatrix_lt_minSingularValue_midMatrix (by norm_num)
    (hrad_le.trans_lt (hlt.trans_le hmid_ge))

/-- The least-squares solution set of the `3 × 2` benchmark system equals the projected solution
set of its `5 × 5` symmetric extended system and is nonempty. -/
theorem sampleILS_lsqSolSet_eq_extendedSolSet :
    lsqSolSet sampleILSMatrix sampleILSRhs = extendedSolSet sampleILSMatrix sampleILSRhs ∧
      (lsqSolSet sampleILSMatrix sampleILSRhs).Nonempty :=
  ⟨lsqSolSet_eq_extendedSolSet _ _, lsqSolSet_nonempty _ _⟩

end SampleBenchmark

end Papers.arxiv_2001_07146
