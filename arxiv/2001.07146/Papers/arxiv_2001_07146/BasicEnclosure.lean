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
public import Papers.arxiv_2001_07146.CornerExtrema
public import Papers.arxiv_2001_07146.IntervalMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Enclosure Methods and Descendant Subdivision Inequalities

This module formalizes the basic enclosure framework from Section 3.2 (`\S 3.2`) of Shary and
Moradi (*Solving interval linear least squares problems by PPS-methods*, `arXiv:2001.07146`) in
standard Lean axioms:

1. **Symmetric matrix halving and right-hand side endpoint splitting**:
   `halveSymLeft`, `halveSymRight`, `halveSymLeftAt`, `halveSymRightAt`, `splitRhsLeft`, and
   `splitRhsRight`, together with symmetry preservation, box containment, and minimizer-coverage
   theorems.
2. **Basic enclosure methods (`BasicEnclosureMethod`)**:
   Axiomatization of outer box enclosures `Encl(Q, r) ⊇ symSolSet Q r` satisfying inclusion
   monotonicity `(C1)` and exactness on invertible symmetric point systems `(C2)`, together with
   `lowerEst` (`\Upsilon(Q, r) = (Encl(Q, r)_ν).lo`).
3. **Constructive and universal instantiations**:
   - `cramerEnclosureMethod`: constructive Leibniz-determinant and Cramer interval enclosure
     (`intervalDet`, `cramerEncl`) proved sound, `(C1)`-monotonic, and `(C2)`-exact for all
     dimensions `n`, and verified non-vacuous on the `2 × 2` symmetric system `symExMatrix`.
   - `symHullEnclosureMethod`: exact symmetric hull enclosure `intervalHull (symSolSet Q r)`
     defined on every symmetric, symmetrically regular interval system.
4. **Descendant lower-bound inequalities**:
   Formal proofs of `\eqref{StartIneq11}`–`\eqref{LastIneq11}` (symmetric matrix halving) and
   `\eqref{StartIneq22}`–`\eqref{LastIneq22}` (right-hand side endpoint splitting using endpoint
   attainment from Theorem 4).

## Main declarations

- `halveSymLeft`, `halveSymRight`, `halveSymLeftAt`, `halveSymRightAt`,
  `splitRhsLeft`, `splitRhsRight`, `halveSymLeft_isSymmetric`, `halveSymRight_isSymmetric`,
  `halveSymLeft_subset`, `halveSymRight_subset`, `splitRhsLeft_subset`, `splitRhsRight_subset`.
- `BasicEnclosureMethod`, `lowerEst`, `encl_lo_le_of_isLeast`, `encl_mono_lo`.
- `intervalProdFin`, `intervalSumFin`, `intervalSum`, `intervalDet`, `cramerEncl`,
  `cramerEnclosureMethod`, `cramerEncl_symExMatrix_isSome`, `symHullEncl`,
  `symHullEncl_eq_some_iff`, `symHullEnclosureMethod`.
- `halveSym_startIneq`, `halveSym_lastIneq`, `halveSym_descendant_bound`,
  `splitRhs_startIneq`, `splitRhs_lastIneq`, `splitRhs_descendant_bound`.

## Source correspondence

From `SharyMoradi-IntervalLSQ-PPS.tex`:
- Section 3.2.1 (lines 818–914), conditions `(C1)` and `(C2)`: `BasicEnclosureMethod`,
  `lowerEst`, `cramerEnclosureMethod`, `symHullEnclosureMethod`.
- Section 3.2.2 (lines 917–1016), `\eqref{StartIneq11}` and `\eqref{LastIneq11}`:
  `halveSymLeft`, `halveSymRight`, `halveSymLeftAt`, `halveSymRightAt`,
  `halveSym_startIneq`, `halveSym_lastIneq`, `halveSym_descendant_bound`.
- Section 3.2.3 (lines 1019–1110), `\eqref{StartIneq22}` and `\eqref{LastIneq22}`:
  `splitRhsLeft`, `splitRhsRight`, `splitRhs_startIneq`, `splitRhs_lastIneq`,
  `splitRhs_descendant_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2001_07146

open Matrix NumericalAnalysis

/-! ### Real-interval ordering and halving helpers -/

section IntervalHalvingHelpers

/-- Every real closed interval satisfies `I.lo ≤ I.mid`. -/
theorem realInterval_lo_le_mid (I : RealInterval) : I.lo ≤ I.mid := by
  rw [RealInterval.mid_def]; linarith [I.le]

/-- Every real closed interval satisfies `I.mid ≤ I.hi`. -/
theorem realInterval_mid_le_hi (I : RealInterval) : I.mid ≤ I.hi := by
  rw [RealInterval.mid_def]; linarith [I.le]

/-- Left half `[I.lo, I.mid]` of a real interval `I`. -/
noncomputable def halveIntervalLeft (I : RealInterval) : RealInterval :=
  ⟨I.lo, I.mid, realInterval_lo_le_mid I⟩

/-- Right half `[I.mid, I.hi]` of a real interval `I`. -/
noncomputable def halveIntervalRight (I : RealInterval) : RealInterval :=
  ⟨I.mid, I.hi, realInterval_mid_le_hi I⟩

/-- Lower endpoint of `halveIntervalLeft I`. -/
@[simp, grind =] theorem halveIntervalLeft_lo (I : RealInterval) :
    (halveIntervalLeft I).lo = I.lo := rfl

/-- Upper endpoint of `halveIntervalLeft I`. -/
@[simp, grind =] theorem halveIntervalLeft_hi (I : RealInterval) :
    (halveIntervalLeft I).hi = I.mid := rfl

/-- Lower endpoint of `halveIntervalRight I`. -/
@[simp, grind =] theorem halveIntervalRight_lo (I : RealInterval) :
    (halveIntervalRight I).lo = I.mid := rfl

/-- Upper endpoint of `halveIntervalRight I`. -/
@[simp, grind =] theorem halveIntervalRight_hi (I : RealInterval) :
    (halveIntervalRight I).hi = I.hi := rfl

/-- Every member of `halveIntervalLeft I` belongs to `I`. -/
theorem mem_of_mem_halveIntervalLeft {I : RealInterval} {x : ℝ}
    (hx : (halveIntervalLeft I).mem x) : I.mem x :=
  ⟨hx.1, hx.2.trans (realInterval_mid_le_hi I)⟩

/-- Every member of `halveIntervalRight I` belongs to `I`. -/
theorem mem_of_mem_halveIntervalRight {I : RealInterval} {x : ℝ}
    (hx : (halveIntervalRight I).mem x) : I.mem x :=
  ⟨(realInterval_lo_le_mid I).trans hx.1, hx.2⟩

/-- Every member of `I` lies in `halveIntervalLeft I` or `halveIntervalRight I`. -/
theorem mem_halveIntervalLeft_or_right {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (halveIntervalLeft I).mem x ∨ (halveIntervalRight I).mem x := by
  rw [RealInterval.mem_def] at hx ⊢
  rcases le_total x I.mid with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

/-- Width of `halveIntervalLeft I` equals half of `I.wid`. -/
theorem halveIntervalLeft_wid (I : RealInterval) :
    (halveIntervalLeft I).wid = I.wid / 2 := by
  rw [RealInterval.wid_def, halveIntervalLeft_lo, halveIntervalLeft_hi,
    RealInterval.mid_def, RealInterval.wid_def]
  ring

/-- Width of `halveIntervalRight I` equals half of `I.wid`. -/
theorem halveIntervalRight_wid (I : RealInterval) :
    (halveIntervalRight I).wid = I.wid / 2 := by
  rw [RealInterval.wid_def, halveIntervalRight_lo, halveIntervalRight_hi,
    RealInterval.mid_def, RealInterval.wid_def]
  ring

end IntervalHalvingHelpers

/-! ### Descendant splitting for symmetric interval matrices and RHS vectors -/

section DescendantSplitting

variable {n : Type*} [DecidableEq n]

/-- Left symmetric matrix-halving descendant `Q'`, replacing `(k, l)` and `(l, k)` entries of `Q`
with `[ (Q k l).lo, (Q k l).mid ]`. -/
noncomputable def halveSymLeft (Q : IntervalMatrix n n) (k l : n) : IntervalMatrix n n :=
  Matrix.of fun i j ↦
    if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalLeft (Q k l) else Q i j

/-- Right symmetric matrix-halving descendant `Q''`, replacing `(k, l)` and `(l, k)` entries of
`Q` with `[ (Q k l).mid, (Q k l).hi ]`. -/
noncomputable def halveSymRight (Q : IntervalMatrix n n) (k l : n) : IntervalMatrix n n :=
  Matrix.of fun i j ↦
    if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalRight (Q k l) else Q i j

/-- Point-template left symmetric descendant `\tilde{Q}'`, replacing `(k, l)` and `(l, k)` entries
of a point matrix `M` with `halveIntervalLeft I`. -/
noncomputable def halveSymLeftAt (M : Matrix n n ℝ) (I : RealInterval) (k l : n) :
    IntervalMatrix n n :=
  Matrix.of fun i j ↦
    if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalLeft I
    else RealInterval.singleton (M i j)

/-- Point-template right symmetric descendant `\tilde{Q}''`, replacing `(k, l)` and `(l, k)`
entries of a point matrix `M` with `halveIntervalRight I`. -/
noncomputable def halveSymRightAt (M : Matrix n n ℝ) (I : RealInterval) (k l : n) :
    IntervalMatrix n n :=
  Matrix.of fun i j ↦
    if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalRight I
    else RealInterval.singleton (M i j)

/-- Definitional formula for `halveSymLeft`. -/
theorem halveSymLeft_def (Q : IntervalMatrix n n) (k l : n) :
    halveSymLeft Q k l = Matrix.of fun i j ↦
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalLeft (Q k l) else Q i j := rfl

/-- Definitional formula for `halveSymRight`. -/
theorem halveSymRight_def (Q : IntervalMatrix n n) (k l : n) :
    halveSymRight Q k l = Matrix.of fun i j ↦
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalRight (Q k l) else Q i j := rfl

/-- Entrywise evaluation of `halveSymLeft`. -/
@[simp, grind =] theorem halveSymLeft_apply (Q : IntervalMatrix n n) (k l i j : n) :
    halveSymLeft Q k l i j =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalLeft (Q k l) else Q i j := rfl

/-- Entrywise evaluation of `halveSymRight`. -/
@[simp, grind =] theorem halveSymRight_apply (Q : IntervalMatrix n n) (k l i j : n) :
    halveSymRight Q k l i j =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalRight (Q k l) else Q i j := rfl

/-- Entrywise evaluation of `halveSymLeftAt`. -/
@[simp, grind =] theorem halveSymLeftAt_apply (M : Matrix n n ℝ) (I : RealInterval)
    (k l i j : n) :
    halveSymLeftAt M I k l i j =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalLeft I
      else RealInterval.singleton (M i j) := rfl

/-- Entrywise evaluation of `halveSymRightAt`. -/
@[simp, grind =] theorem halveSymRightAt_apply (M : Matrix n n ℝ) (I : RealInterval)
    (k l i j : n) :
    halveSymRightAt M I k l i j =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then halveIntervalRight I
      else RealInterval.singleton (M i j) := rfl

/-- Left symmetric halving preserves matrix symmetry. -/
theorem halveSymLeft_isSymmetric {Q : IntervalMatrix n n} (hQ : Q.IsSymmetric) (k l : n) :
    (halveSymLeft Q k l).IsSymmetric := fun i j ↦ by
  simp only [halveSymLeft_apply]
  by_cases h1 : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · have h2 : (j = k ∧ i = l) ∨ (j = l ∧ i = k) := by tauto
    simp [h1, h2]
  · have h2 : ¬ ((j = k ∧ i = l) ∨ (j = l ∧ i = k)) := by tauto
    simp [h1, h2, hQ i j]

/-- Right symmetric halving preserves matrix symmetry. -/
theorem halveSymRight_isSymmetric {Q : IntervalMatrix n n} (hQ : Q.IsSymmetric) (k l : n) :
    (halveSymRight Q k l).IsSymmetric := fun i j ↦ by
  simp only [halveSymRight_apply]
  by_cases h1 : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · have h2 : (j = k ∧ i = l) ∨ (j = l ∧ i = k) := by tauto
    simp [h1, h2]
  · have h2 : ¬ ((j = k ∧ i = l) ∨ (j = l ∧ i = k)) := by tauto
    simp [h1, h2, hQ i j]

/-- `halveSymLeftAt` is symmetric whenever `M` is symmetric. -/
theorem halveSymLeftAt_isSymmetric {M : Matrix n n ℝ} (hM : M.IsSymm) (I : RealInterval)
    (k l : n) : (halveSymLeftAt M I k l).IsSymmetric := fun i j ↦ by
  simp only [halveSymLeftAt_apply]
  by_cases h1 : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · have h2 : (j = k ∧ i = l) ∨ (j = l ∧ i = k) := by tauto
    simp [h1, h2]
  · have h2 : ¬ ((j = k ∧ i = l) ∨ (j = l ∧ i = k)) := by tauto
    simp [h1, h2, hM.apply i j]

/-- `halveSymRightAt` is symmetric whenever `M` is symmetric. -/
theorem halveSymRightAt_isSymmetric {M : Matrix n n ℝ} (hM : M.IsSymm) (I : RealInterval)
    (k l : n) : (halveSymRightAt M I k l).IsSymmetric := fun i j ↦ by
  simp only [halveSymRightAt_apply]
  by_cases h1 : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · have h2 : (j = k ∧ i = l) ∨ (j = l ∧ i = k) := by tauto
    simp [h1, h2]
  · have h2 : ¬ ((j = k ∧ i = l) ∨ (j = l ∧ i = k)) := by tauto
    simp [h1, h2, hM.apply i j]

/-- `halveSymLeft Q k l` is contained in `Q` when `Q` is symmetric. -/
theorem halveSymLeft_subset {Q : IntervalMatrix n n} (hQ : Q.IsSymmetric) (k l : n) :
    (halveSymLeft Q k l).Subset Q := fun i j ↦ by
  simp only [halveSymLeft_apply]
  split_ifs with hij
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, realInterval_mid_le_hi _⟩
    · rw [hQ j i]; exact ⟨le_rfl, realInterval_mid_le_hi _⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- `halveSymRight Q k l` is contained in `Q` when `Q` is symmetric. -/
theorem halveSymRight_subset {Q : IntervalMatrix n n} (hQ : Q.IsSymmetric) (k l : n) :
    (halveSymRight Q k l).Subset Q := fun i j ↦ by
  simp only [halveSymRight_apply]
  split_ifs with hij
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨realInterval_lo_le_mid _, le_rfl⟩
    · rw [hQ j i]; exact ⟨realInterval_lo_le_mid _, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- Point-template left descendant is contained in `halveSymLeft Q k l`. -/
theorem halveSymLeftAt_subset_halveSymLeft {Q : IntervalMatrix n n} {M : Matrix n n ℝ}
    (hM : Q.mem M) (k l : n) :
    (halveSymLeftAt M (Q k l) k l).Subset (halveSymLeft Q k l) := fun i j ↦ by
  simp only [halveSymLeftAt_apply, halveSymLeft_apply]
  split_ifs
  · exact ⟨le_rfl, le_rfl⟩
  · simp only [RealInterval.singleton_lo, RealInterval.singleton_hi]
    exact hM i j

/-- Point-template right descendant is contained in `halveSymRight Q k l`. -/
theorem halveSymRightAt_subset_halveSymRight {Q : IntervalMatrix n n} {M : Matrix n n ℝ}
    (hM : Q.mem M) (k l : n) :
    (halveSymRightAt M (Q k l) k l).Subset (halveSymRight Q k l) := fun i j ↦ by
  simp only [halveSymRightAt_apply, halveSymRight_apply]
  split_ifs
  · exact ⟨le_rfl, le_rfl⟩
  · simp only [RealInterval.singleton_lo, RealInterval.singleton_hi]
    exact hM i j

/-- Every symmetric point matrix `M ∈ Q` belongs to either `halveSymLeft Q k l` or
`halveSymRight Q k l`. -/
theorem mem_halveSymLeft_or_right {Q : IntervalMatrix n n} {M : Matrix n n ℝ}
    (hM : Q.mem M) (hMsym : M.IsSymm) (k l : n) :
    (halveSymLeft Q k l).mem M ∨ (halveSymRight Q k l).mem M := by
  rcases mem_halveIntervalLeft_or_right (hM k l) with hL | hR
  · refine Or.inl fun i j ↦ ?_
    simp only [halveSymLeft_apply]
    split_ifs with hij
    · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hL
      · rwa [hMsym.apply j i]
    · exact hM i j
  · refine Or.inr fun i j ↦ ?_
    simp only [halveSymRight_apply]
    split_ifs with hij
    · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hR
      · rwa [hMsym.apply j i]
    · exact hM i j

/-- The singleton matrix of a symmetric `M ∈ Q` is contained in either `halveSymLeftAt M (Q k l)`
or `halveSymRightAt M (Q k l)`. -/
theorem singletonMatrix_subset_halveSymAt_or_right {Q : IntervalMatrix n n} {M : Matrix n n ℝ}
    (hM : Q.mem M) (hMsym : M.IsSymm) (k l : n) :
    (IntervalMatrix.singletonMatrix M).Subset (halveSymLeftAt M (Q k l) k l) ∨
      (IntervalMatrix.singletonMatrix M).Subset (halveSymRightAt M (Q k l) k l) := by
  rcases mem_halveIntervalLeft_or_right (hM k l) with hL | hR
  · refine Or.inl fun i j ↦ ?_
    simp only [IntervalMatrix.singletonMatrix_apply, halveSymLeftAt_apply,
      RealInterval.singleton_lo, RealInterval.singleton_hi]
    split_ifs with hij
    · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hL
      · rwa [hMsym.apply j i]
    · exact ⟨le_rfl, le_rfl⟩
  · refine Or.inr fun i j ↦ ?_
    simp only [IntervalMatrix.singletonMatrix_apply, halveSymRightAt_apply,
      RealInterval.singleton_lo, RealInterval.singleton_hi]
    split_ifs with hij
    · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hR
      · rwa [hMsym.apply j i]
    · exact ⟨le_rfl, le_rfl⟩

/-- Left right-hand side endpoint descendant `r'`, replacing coordinate `k` of `r` with its lower
endpoint singleton `RealInterval.singleton (r k).lo`. -/
def splitRhsLeft (r : IntervalVec n) (k : n) : IntervalVec n :=
  Function.update r k (RealInterval.singleton (r k).lo)

/-- Right right-hand side endpoint descendant `r''`, replacing coordinate `k` of `r` with its
upper endpoint singleton `RealInterval.singleton (r k).hi`. -/
def splitRhsRight (r : IntervalVec n) (k : n) : IntervalVec n :=
  Function.update r k (RealInterval.singleton (r k).hi)

/-- Definitional formula for `splitRhsLeft`. -/
theorem splitRhsLeft_def (r : IntervalVec n) (k : n) :
    splitRhsLeft r k = Function.update r k (RealInterval.singleton (r k).lo) := rfl

/-- Definitional formula for `splitRhsRight`. -/
theorem splitRhsRight_def (r : IntervalVec n) (k : n) :
    splitRhsRight r k = Function.update r k (RealInterval.singleton (r k).hi) := rfl

/-- Coordinatewise value of `splitRhsLeft`. -/
@[simp, grind =] theorem splitRhsLeft_apply (r : IntervalVec n) (k i : n) :
    splitRhsLeft r k i = if i = k then RealInterval.singleton (r k).lo else r i := by
  rw [splitRhsLeft_def, Function.update_apply]

/-- Coordinatewise value of `splitRhsRight`. -/
@[simp, grind =] theorem splitRhsRight_apply (r : IntervalVec n) (k i : n) :
    splitRhsRight r k i = if i = k then RealInterval.singleton (r k).hi else r i := by
  rw [splitRhsRight_def, Function.update_apply]

/-- `splitRhsLeft r k` is contained in `r`. -/
theorem splitRhsLeft_subset (r : IntervalVec n) (k : n) : (splitRhsLeft r k).Subset r := by
  intro i
  simp only [splitRhsLeft_apply]
  split_ifs with hik
  · subst hik
    simp only [RealInterval.singleton_lo, RealInterval.singleton_hi]
    exact ⟨le_rfl, (r i).le⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- `splitRhsRight r k` is contained in `r`. -/
theorem splitRhsRight_subset (r : IntervalVec n) (k : n) : (splitRhsRight r k).Subset r := by
  intro i
  simp only [splitRhsRight_apply]
  split_ifs with hik
  · subst hik
    simp only [RealInterval.singleton_lo, RealInterval.singleton_hi]
    exact ⟨(r i).le, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- Every corner vector `v` of `r` belongs to either `splitRhsLeft r k` or `splitRhsRight r k`. -/
theorem mem_splitRhsLeft_or_right_of_corner {r : IntervalVec n} {v : n → ℝ}
    (hv : r.IsCorner v) (k : n) :
    (splitRhsLeft r k).mem v ∨ (splitRhsRight r k).mem v := by
  rcases hv k with hk | hk
  · refine Or.inl fun i ↦ ?_
    simp only [splitRhsLeft_apply]
    split_ifs with hik
    · subst hik; rw [RealInterval.mem_singleton]; exact hk
    · exact (hv.mem i)
  · refine Or.inr fun i ↦ ?_
    simp only [splitRhsRight_apply]
    split_ifs with hik
    · subst hik; rw [RealInterval.mem_singleton]; exact hk
    · exact (hv.mem i)

/-- Point-template RHS splitting at an endpoint vector `v` of `r` encloses `singletonVec v`. -/
theorem singletonVec_subset_splitRhs_of_corner {r : IntervalVec n} {v : n → ℝ}
    (hv : r.IsCorner v) (k : n) :
    (IntervalVec.singletonVec v).Subset
        (Function.update (IntervalVec.singletonVec v) k (RealInterval.singleton (r k).lo)) ∨
      (IntervalVec.singletonVec v).Subset
        (Function.update (IntervalVec.singletonVec v) k (RealInterval.singleton (r k).hi)) := by
  rcases hv k with hk | hk
  · refine Or.inl fun i ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik]
  · refine Or.inr fun i ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik]

end DescendantSplitting

/-! ### Basic enclosure methods and conditions (C1)–(C2) -/

section BasicEnclosureInterface

/-- Abstract interface for a basic outer enclosure method `Encl` on symmetric interval linear
systems, returning an enclosing box `Option (IntervalVec n)` satisfying soundness for `symSolSet`,
inclusion monotonicity `(C1)` along symmetric subboxes, and point exactness `(C2)`. -/
@[ext]
structure BasicEnclosureMethod (n : Type*) [Fintype n] [DecidableEq n] where
  /-- Outer interval box enclosure of the solution set of `Q x = r`. -/
  encl : IntervalMatrix n n → IntervalVec n → Option (IntervalVec n)
  /-- Soundness: every computed box encloses `symSolSet Q r`. -/
  sound : ∀ {Q : IntervalMatrix n n} {r X : IntervalVec n},
    encl Q r = some X → ∀ ⦃x : n → ℝ⦄, x ∈ symSolSet Q r → X.mem x
  /-- Inclusion monotonicity `(C1)`: shrinking `(Q, r)` to a symmetric subbox `(Q', r')` preserves
  success and shrinks the enclosure box. -/
  mono : ∀ {Q' Q : IntervalMatrix n n} {r' r X : IntervalVec n},
    Q'.IsSymmetric → Q.IsSymmetric → Q'.Subset Q → r'.Subset r → encl Q r = some X →
      ∃ X' : IntervalVec n, encl Q' r' = some X' ∧ X'.Subset X
  /-- Point exactness `(C2)`: on any symmetric invertible point system `(M, v)`, `encl` yields
  the exact singleton solution vector `M⁻¹ *ᵥ v`. -/
  exact_point : ∀ (M : Matrix n n ℝ) (v : n → ℝ), M.IsSymm → IsUnit M →
    encl (IntervalMatrix.singletonMatrix M) (IntervalVec.singletonVec v) =
      some (IntervalVec.singletonVec (M⁻¹ *ᵥ v))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Lower endpoint estimate `\Upsilon(Q, r)` for coordinate `ν` produced by a basic enclosure
method. -/
def lowerEst (E : BasicEnclosureMethod n) (Q : IntervalMatrix n n) (r : IntervalVec n)
    (ν : n) : Option ℝ :=
  (E.encl Q r).map fun X ↦ (X ν).lo

/-- Definitional expansion of `lowerEst`. -/
theorem lowerEst_def (E : BasicEnclosureMethod n) (Q : IntervalMatrix n n) (r : IntervalVec n)
    (ν : n) : lowerEst E Q r ν = (E.encl Q r).map fun X ↦ (X ν).lo := rfl

/-- If `E.encl Q r = some X`, then `lowerEst E Q r ν = some (X ν).lo`. -/
theorem lowerEst_of_encl_eq_some {E : BasicEnclosureMethod n}
    {Q : IntervalMatrix n n} {r X : IntervalVec n} (hX : E.encl Q r = some X) (ν : n) :
    lowerEst E Q r ν = some (X ν).lo := by
  simp [lowerEst_def, hX]

/-- Any sound enclosure lower bound `(X ν).lo` is at most the minimum coordinate `l` over
`symSolSet Q r`. -/
theorem encl_lo_le_of_isLeast {E : BasicEnclosureMethod n} {Q : IntervalMatrix n n}
    {r X : IntervalVec n} (hX : E.encl Q r = some X) {ν : n} {l : ℝ}
    (hl : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q r) l) : (X ν).lo ≤ l := by
  obtain ⟨x, hx, rfl⟩ := hl.1
  exact (E.sound hX hx ν).1

/-- Monotonicity of lower bounds (`C1`): if `Q', r'` is a symmetric subbox of `Q, r` and
`E.encl Q r = some X`, then `E.encl Q' r' = some X'` with `(X ν).lo ≤ (X' ν).lo`. -/
theorem encl_mono_lo {E : BasicEnclosureMethod n} {Q' Q : IntervalMatrix n n}
    {r' r X : IntervalVec n} (hQ' : Q'.IsSymmetric) (hQ : Q.IsSymmetric)
    (hsubQ : Q'.Subset Q) (hsubr : r'.Subset r) (hX : E.encl Q r = some X) (ν : n) :
    ∃ X' : IntervalVec n, E.encl Q' r' = some X' ∧ X'.Subset X ∧ (X ν).lo ≤ (X' ν).lo := by
  obtain ⟨X', hX', hsub⟩ := E.mono hQ' hQ hsubQ hsubr hX
  exact ⟨X', hX', hsub, (hsub ν).1⟩

end BasicEnclosureInterface

/-! ### Constructive interval Cramer enclosure (`cramerEnclosureMethod`) -/

section IntervalDetAndCramer

private lemma realInterval_add_subset {I' I J' J : RealInterval}
    (hI : I.lo ≤ I'.lo ∧ I'.hi ≤ I.hi) (hJ : J.lo ≤ J'.lo ∧ J'.hi ≤ J.hi) :
    (I.add J).lo ≤ (I'.add J').lo ∧ (I'.add J').hi ≤ (I.add J).hi := by
  simp only [RealInterval.add_lo, RealInterval.add_hi]
  exact ⟨add_le_add hI.1 hJ.1, add_le_add hI.2 hJ.2⟩

private lemma realInterval_smul_subset (c : ℝ) {I' I : RealInterval}
    (hI : I.lo ≤ I'.lo ∧ I'.hi ≤ I.hi) :
    (RealInterval.smul c I).lo ≤ (RealInterval.smul c I').lo ∧
      (RealInterval.smul c I').hi ≤ (RealInterval.smul c I).hi := by
  rcases le_total 0 c with hc | hc
  · simp only [RealInterval.smul_lo_of_nonneg hc, RealInterval.smul_hi_of_nonneg hc]
    exact ⟨mul_le_mul_of_nonneg_left hI.1 hc, mul_le_mul_of_nonneg_left hI.2 hc⟩
  · simp only [RealInterval.smul_lo_of_nonpos hc, RealInterval.smul_hi_of_nonpos hc]
    exact ⟨mul_le_mul_of_nonpos_left hI.2 hc, mul_le_mul_of_nonpos_left hI.1 hc⟩

private lemma realInterval_mul_subset {I' I J' J : RealInterval}
    (hI : I.lo ≤ I'.lo ∧ I'.hi ≤ I.hi) (hJ : J.lo ≤ J'.lo ∧ J'.hi ≤ J.hi) :
    (I.mul J).lo ≤ (I'.mul J').lo ∧ (I'.mul J').hi ≤ (I.mul J).hi := by
  have hmem : ∀ {x y : ℝ}, I'.mem x → J'.mem y → (I.mul J).mem (x * y) := fun hx hy ↦
    RealInterval.mem_mul (RealInterval.mem_of_le hI.1 hI.2 hx)
      (RealInterval.mem_of_le hJ.1 hJ.2 hy)
  have h1 := hmem I'.mem_lo J'.mem_lo
  have h2 := hmem I'.mem_lo J'.mem_hi
  have h3 := hmem I'.mem_hi J'.mem_lo
  have h4 := hmem I'.mem_hi J'.mem_hi
  rw [RealInterval.mem_def] at h1 h2 h3 h4
  rw [RealInterval.mul_lo, RealInterval.mul_hi]
  exact ⟨le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1),
    max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)⟩

private lemma realInterval_add_singleton (a b : ℝ) :
    (RealInterval.singleton a).add (RealInterval.singleton b) = RealInterval.singleton (a + b) := by
  ext <;> simp

private lemma realInterval_smul_singleton (c a : ℝ) :
    RealInterval.smul c (RealInterval.singleton a) = RealInterval.singleton (c * a) := by
  ext <;> simp

private lemma realInterval_mul_singleton (a b : ℝ) :
    (RealInterval.singleton a).mul (RealInterval.singleton b) = RealInterval.singleton (a * b) := by
  ext
  · rw [RealInterval.mul_lo]; simp
  · rw [RealInterval.mul_hi]; simp

/-- Sequential interval product over `Fin k`. -/
def intervalProdFin {k : ℕ} (f : Fin k → RealInterval) : RealInterval :=
  Fin.foldl k (fun acc i ↦ acc.mul (f i)) (RealInterval.singleton 1)

/-- Soundness of `intervalProdFin`: if `x i ∈ f i` for all `i`, then `∏ i, x i ∈ intervalProdFin f`.
-/
theorem mem_intervalProdFin {k : ℕ} (f : Fin k → RealInterval) (x : Fin k → ℝ)
    (hx : ∀ i, (f i).mem (x i)) : (intervalProdFin f).mem (∏ i, x i) := by
  induction k with
  | zero => simp [intervalProdFin]
  | succ k ih =>
    rw [intervalProdFin, Fin.foldl_succ_last, Fin.prod_univ_castSucc]
    exact RealInterval.mem_mul (ih (fun i ↦ f i.castSucc) (fun i ↦ x i.castSucc)
      (fun i ↦ hx i.castSucc)) (hx (Fin.last k))

/-- Inclusion monotonicity of `intervalProdFin`. -/
theorem intervalProdFin_subset {k : ℕ} (f' f : Fin k → RealInterval)
    (hsub : ∀ i, (f i).lo ≤ (f' i).lo ∧ (f' i).hi ≤ (f i).hi) :
    (intervalProdFin f).lo ≤ (intervalProdFin f').lo ∧
      (intervalProdFin f').hi ≤ (intervalProdFin f).hi := by
  induction k with
  | zero => simp [intervalProdFin]
  | succ k ih =>
    rw [intervalProdFin, Fin.foldl_succ_last, intervalProdFin, Fin.foldl_succ_last]
    exact realInterval_mul_subset (ih (fun i ↦ f' i.castSucc) (fun i ↦ f i.castSucc)
      (fun i ↦ hsub i.castSucc)) (hsub (Fin.last k))

/-- Point exactness of `intervalProdFin`. -/
theorem intervalProdFin_singleton {k : ℕ} (x : Fin k → ℝ) :
    intervalProdFin (fun i ↦ RealInterval.singleton (x i)) =
      RealInterval.singleton (∏ i, x i) := by
  induction k with
  | zero => simp [intervalProdFin]
  | succ k ih =>
    rw [intervalProdFin, Fin.foldl_succ_last, Fin.prod_univ_castSucc]
    change (intervalProdFin (fun i : Fin k ↦ RealInterval.singleton (x i.castSucc))).mul
      (RealInterval.singleton (x (Fin.last k))) = _
    rw [ih, realInterval_mul_singleton]

/-- Sequential interval sum over `Fin k`. -/
def intervalSumFin {k : ℕ} (f : Fin k → RealInterval) : RealInterval :=
  Fin.foldl k (fun acc i ↦ acc.add (f i)) (RealInterval.singleton 0)

/-- Soundness of `intervalSumFin`. -/
theorem mem_intervalSumFin {k : ℕ} (f : Fin k → RealInterval) (x : Fin k → ℝ)
    (hx : ∀ i, (f i).mem (x i)) : (intervalSumFin f).mem (∑ i, x i) := by
  induction k with
  | zero => simp [intervalSumFin]
  | succ k ih =>
    rw [intervalSumFin, Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    exact RealInterval.mem_add (ih (fun i ↦ f i.castSucc) (fun i ↦ x i.castSucc)
      (fun i ↦ hx i.castSucc)) (hx (Fin.last k))

/-- Inclusion monotonicity of `intervalSumFin`. -/
theorem intervalSumFin_subset {k : ℕ} (f' f : Fin k → RealInterval)
    (hsub : ∀ i, (f i).lo ≤ (f' i).lo ∧ (f' i).hi ≤ (f i).hi) :
    (intervalSumFin f).lo ≤ (intervalSumFin f').lo ∧
      (intervalSumFin f').hi ≤ (intervalSumFin f).hi := by
  induction k with
  | zero => simp [intervalSumFin]
  | succ k ih =>
    rw [intervalSumFin, Fin.foldl_succ_last, intervalSumFin, Fin.foldl_succ_last]
    exact realInterval_add_subset (ih (fun i ↦ f' i.castSucc) (fun i ↦ f i.castSucc)
      (fun i ↦ hsub i.castSucc)) (hsub (Fin.last k))

/-- Point exactness of `intervalSumFin`. -/
theorem intervalSumFin_singleton {k : ℕ} (x : Fin k → ℝ) :
    intervalSumFin (fun i ↦ RealInterval.singleton (x i)) =
      RealInterval.singleton (∑ i, x i) := by
  induction k with
  | zero => simp [intervalSumFin]
  | succ k ih =>
    rw [intervalSumFin, Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    change (intervalSumFin (fun i : Fin k ↦ RealInterval.singleton (x i.castSucc))).add
      (RealInterval.singleton (x (Fin.last k))) = _
    rw [ih, realInterval_add_singleton]

/-- Interval sum over a finite index type `ι`. -/
noncomputable def intervalSum {ι : Type*} [Fintype ι] (f : ι → RealInterval) : RealInterval :=
  intervalSumFin fun i ↦ f ((Fintype.equivFin ι).symm i)

/-- Soundness of `intervalSum`. -/
theorem mem_intervalSum {ι : Type*} [Fintype ι] (f : ι → RealInterval) (g : ι → ℝ)
    (hg : ∀ i, (f i).mem (g i)) : (intervalSum f).mem (∑ i, g i) := by
  rw [← (Fintype.equivFin ι).symm.sum_comp g]
  exact mem_intervalSumFin _ _ fun i ↦ hg _

/-- Inclusion monotonicity of `intervalSum`. -/
theorem intervalSum_subset {ι : Type*} [Fintype ι] (f' f : ι → RealInterval)
    (hsub : ∀ i, (f i).lo ≤ (f' i).lo ∧ (f' i).hi ≤ (f i).hi) :
    (intervalSum f).lo ≤ (intervalSum f').lo ∧ (intervalSum f').hi ≤ (intervalSum f).hi :=
  intervalSumFin_subset _ _ fun _ ↦ hsub _

/-- Point exactness of `intervalSum`. -/
theorem intervalSum_singleton {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    intervalSum (fun i ↦ RealInterval.singleton (g i)) = RealInterval.singleton (∑ i, g i) := by
  rw [intervalSum, intervalSumFin_singleton, (Fintype.equivFin ι).symm.sum_comp g]

/-- Leibniz interval determinant enclosing `{ M.det | M ∈ Q }`. -/
noncomputable def intervalDet {n : Type*} [Fintype n] [DecidableEq n]
    (Q : IntervalMatrix n n) : RealInterval :=
  let e := Fintype.equivFin n
  intervalSum fun σ : Equiv.Perm n ↦
    RealInterval.smul ((Equiv.Perm.sign σ : ℤ) : ℝ)
      (intervalProdFin fun i : Fin (Fintype.card n) ↦ Q (σ (e.symm i)) (e.symm i))

/-- Soundness of `intervalDet`: for every real matrix `M ∈ Q`, `M.det ∈ intervalDet Q`. -/
theorem mem_intervalDet {n : Type*} [Fintype n] [DecidableEq n]
    {Q : IntervalMatrix n n} {M : Matrix n n ℝ} (hM : Q.mem M) :
    (intervalDet Q).mem M.det := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine mem_intervalSum _ (fun σ : Equiv.Perm n ↦
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, M (σ i) i) fun σ ↦ ?_
  have hprod : (intervalProdFin fun i : Fin (Fintype.card n) ↦
      Q (σ ((Fintype.equivFin n).symm i)) ((Fintype.equivFin n).symm i)).mem
      (∏ i : n, M (σ i) i) := by
    rw [← (Fintype.equivFin n).symm.prod_comp (fun i ↦ M (σ i) i)]
    exact mem_intervalProdFin _ _ fun i ↦ hM _ _
  exact RealInterval.mem_smul hprod

/-- Inclusion monotonicity of `intervalDet`. -/
theorem intervalDet_subset {n : Type*} [Fintype n] [DecidableEq n]
    {Q' Q : IntervalMatrix n n} (hsub : Q'.Subset Q) :
    (intervalDet Q).lo ≤ (intervalDet Q').lo ∧ (intervalDet Q').hi ≤ (intervalDet Q).hi := by
  refine intervalSum_subset _ _ fun σ ↦ realInterval_smul_subset _ ?_
  exact intervalProdFin_subset _ _ fun i ↦ hsub _ _

/-- Point exactness of `intervalDet`. -/
theorem intervalDet_singleton {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    intervalDet (IntervalMatrix.singletonMatrix M) = RealInterval.singleton M.det := by
  rw [intervalDet, Matrix.det_apply]
  have hfn : (fun σ : Equiv.Perm n ↦ RealInterval.smul ((Equiv.Perm.sign σ : ℤ) : ℝ)
      (intervalProdFin fun i : Fin (Fintype.card n) ↦
        (IntervalMatrix.singletonMatrix M) (σ ((Fintype.equivFin n).symm i))
          ((Fintype.equivFin n).symm i))) =
      (fun σ : Equiv.Perm n ↦
        RealInterval.singleton (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, M (σ i) i)) := by
    funext σ
    simp only [IntervalMatrix.singletonMatrix_apply, intervalProdFin_singleton]
    rw [realInterval_smul_singleton, (Fintype.equivFin n).symm.prod_comp (fun i ↦ M (σ i) i)]
  rw [hfn]
  simpa only [Units.smul_def, zsmul_eq_mul] using intervalSum_singleton _

/-- Constructive interval Cramer enclosure for `Q x = r`, returning `some X` whenever
`0 ∉ intervalDet Q`. -/
noncomputable def cramerEncl {n : Type*} [Fintype n] [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) : Option (IntervalVec n) :=
  (intervalDet Q).inv?.map fun Dinv ν ↦ (intervalDet (Q.updateCol ν r)).mul Dinv

/-- `cramerEncl Q r` succeeds iff `0 ∉ intervalDet Q`. -/
theorem cramerEncl_isSome_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) :
    (cramerEncl Q r).isSome ↔ ¬ (intervalDet Q).mem 0 := by
  rw [cramerEncl, Option.isSome_map, RealInterval.inv?_isSome_iff, RealInterval.mem_def]
  constructor
  · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  · intro h; by_contra hnot; push Not at hnot; exact h hnot

/-- If `cramerEncl Q r` succeeds, then `Q` is regular (and hence symmetrically regular). -/
theorem isRegular_of_cramerEncl_isSome {n : Type*} [Fintype n] [DecidableEq n]
    {Q : IntervalMatrix n n} {r : IntervalVec n} (hs : (cramerEncl Q r).isSome) : Q.IsRegular := by
  intro M hM
  have h0 : ¬ (intervalDet Q).mem 0 := (cramerEncl_isSome_iff Q r).mp hs
  have hdet_mem : (intervalDet Q).mem M.det := mem_intervalDet hM
  have hdet_ne : M.det ≠ 0 := fun h ↦ h0 (h ▸ hdet_mem)
  exact (Matrix.isUnit_iff_isUnit_det M).mpr hdet_ne.isUnit

private lemma updateCol_mem {n : Type*} [DecidableEq n] {Q : IntervalMatrix n n}
    {r : IntervalVec n} {M : Matrix n n ℝ} {v : n → ℝ} (hM : Q.mem M) (hv : r.mem v) (ν : n) :
    IntervalMatrix.mem (Q.updateCol ν r) (M.updateCol ν v) := by
  intro i j
  by_cases hj : j = ν
  · subst hj; simp only [Matrix.updateCol_self]; exact hv i
  · simp only [Matrix.updateCol_ne hj]; exact hM i j

private lemma updateCol_subset {n : Type*} [DecidableEq n] {Q' Q : IntervalMatrix n n}
    {r' r : IntervalVec n} (hQ : Q'.Subset Q) (hr : r'.Subset r) (ν : n) :
    IntervalMatrix.Subset (Q'.updateCol ν r') (Q.updateCol ν r) := by
  intro i j
  by_cases hj : j = ν
  · subst hj; simp only [Matrix.updateCol_self]; exact hr i
  · simp only [Matrix.updateCol_ne hj]; exact hQ i j

/-- Constructive interval Cramer instantiation of `BasicEnclosureMethod`, proved sound, `(C1)`
inclusion-monotonic, and `(C2)` exact on every invertible point system for all finite
dimensions `n`. -/
noncomputable def cramerEnclosureMethod (n : Type*) [Fintype n] [DecidableEq n] :
    BasicEnclosureMethod n where
  encl := cramerEncl
  sound := by
    intro Q r X hX x hx ν
    rw [cramerEncl, Option.map_eq_some_iff] at hX
    rcases hX with ⟨Dinv, hDinv, rfl⟩
    have h0 : ¬ (intervalDet Q).mem 0 := by
      rw [← RealInterval.inv?_eq_none_iff]
      intro hnone; simp [hnone] at hDinv
    have hreg : Q.IsRegular := fun M hM ↦ by
      have hdet_ne : M.det ≠ 0 := fun h ↦ h0 (h ▸ mem_intervalDet hM)
      exact (Matrix.isUnit_iff_isUnit_det M).mpr hdet_ne.isUnit
    have hx_united := symSolSet_subset_unitedSolSet Q r hx
    rw [unitedSolSet_eq_iUnion_inv_mulVec r hreg] at hx_united
    rcases hx_united with ⟨M, v, hM, hv, rfl⟩
    rw [cramer_coord_eq M (hreg M hM) v ν, div_eq_mul_inv]
    exact RealInterval.mem_mul (mem_intervalDet (updateCol_mem hM hv ν))
      (RealInterval.mem_inv? hDinv (mem_intervalDet hM))
  mono := by
    intro Q' Q r' r X _ _ hsubQ hsubr hX
    rw [cramerEncl, Option.map_eq_some_iff] at hX
    rcases hX with ⟨Dinv, hDinv, rfl⟩
    obtain ⟨hD, hlo, hhi⟩ := (RealInterval.inv?_eq_some_iff (intervalDet Q) Dinv).mp hDinv
    have hdet_sub := intervalDet_subset hsubQ
    have hD' : 0 < (intervalDet Q').lo ∨ (intervalDet Q').hi < 0 := by
      rcases hD with hpos | hneg
      · exact Or.inl (lt_of_lt_of_le hpos hdet_sub.1)
      · exact Or.inr (lt_of_le_of_lt hdet_sub.2 hneg)
    have hinv_some : (intervalDet Q').inv?.isSome :=
      (RealInterval.inv?_isSome_iff _).mpr hD'
    obtain ⟨Dinv', hDinv'⟩ := Option.isSome_iff_exists.mp hinv_some
    obtain ⟨_, hlo', hhi'⟩ := (RealInterval.inv?_eq_some_iff (intervalDet Q') Dinv').mp hDinv'
    have hDinv_sub : Dinv.lo ≤ Dinv'.lo ∧ Dinv'.hi ≤ Dinv.hi := by
      rw [hlo, hlo', hhi, hhi']
      rcases hD with hpos | hneg
      · have hpos' : 0 < (intervalDet Q').lo := lt_of_lt_of_le hpos hdet_sub.1
        have hhi_pos : 0 < (intervalDet Q').hi := lt_of_lt_of_le hpos' (intervalDet Q').le
        exact ⟨inv_anti₀ hhi_pos hdet_sub.2, inv_anti₀ hpos hdet_sub.1⟩
      · have hneg' : (intervalDet Q').hi < 0 := lt_of_le_of_lt hdet_sub.2 hneg
        have hlo_neg : (intervalDet Q').lo < 0 := lt_of_le_of_lt (intervalDet Q').le hneg'
        exact ⟨(inv_le_inv_of_neg hneg hneg').mpr hdet_sub.2,
          (inv_le_inv_of_neg hlo_neg (lt_of_le_of_lt (intervalDet Q).le hneg)).mpr hdet_sub.1⟩
    refine ⟨fun ν ↦ (intervalDet (Q'.updateCol ν r')).mul Dinv', ?_, fun ν ↦ ?_⟩
    · simp [cramerEncl, hDinv']
    · exact realInterval_mul_subset (intervalDet_subset (updateCol_subset hsubQ hsubr ν)) hDinv_sub
  exact_point := by
    intro M v _ hM
    have hdet_ne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
    have hD : 0 < (intervalDet (IntervalMatrix.singletonMatrix M)).lo ∨
        (intervalDet (IntervalMatrix.singletonMatrix M)).hi < 0 := by
      rw [intervalDet_singleton]
      simpa using lt_or_gt_of_ne hdet_ne.symm
    obtain ⟨Dinv, hDinv⟩ := Option.isSome_iff_exists.mp ((RealInterval.inv?_isSome_iff _).mpr hD)
    obtain ⟨_, hlo, hhi⟩ := (RealInterval.inv?_eq_some_iff _ Dinv).mp hDinv
    simp only [intervalDet_singleton, RealInterval.singleton_lo, RealInterval.singleton_hi]
      at hlo hhi
    have hDinv_eq : Dinv = RealInterval.singleton M.det⁻¹ := RealInterval.ext hlo hhi
    rw [cramerEncl, Option.map_eq_some_iff]
    refine ⟨Dinv, hDinv, ?_⟩
    funext ν
    have hupd : (IntervalMatrix.singletonMatrix M).updateCol ν (IntervalVec.singletonVec v) =
        IntervalMatrix.singletonMatrix (M.updateCol ν v) := by
      funext i j
      by_cases hj : j = ν
      · subst hj; simp
      · simp [hj]
    ext
    · rw [hupd, intervalDet_singleton, hDinv_eq, realInterval_mul_singleton,
        RealInterval.singleton_lo, IntervalVec.singletonVec_apply, RealInterval.singleton_lo,
        cramer_coord_eq M hM v ν, div_eq_mul_inv]
    · rw [hupd, intervalDet_singleton, hDinv_eq, realInterval_mul_singleton,
        RealInterval.singleton_hi, IntervalVec.singletonVec_apply, RealInterval.singleton_hi,
        cramer_coord_eq M hM v ν, div_eq_mul_inv]

/-- Non-degenerate `2 × 2` verification: `cramerEnclosureMethod` succeeds on the benchmark
symmetric interval system `(symExMatrix, symExRhs)`, returning a sound enclosure without needing
branch-and-bound pre-splitting. -/
theorem cramerEncl_symExMatrix_isSome :
    (cramerEncl symExMatrix symExRhs).isSome := by
  rw [cramerEncl_isSome_iff]
  have hlo_pos : 0 < (intervalDet symExMatrix).lo := by
    let e := Fintype.equivFin (Fin 2)
    let ep := Fintype.equivFin (Equiv.Perm (Fin 2))
    let term : Equiv.Perm (Fin 2) → RealInterval := fun σ ↦
      RealInterval.smul ((Equiv.Perm.sign σ : ℤ) : ℝ)
        (intervalProdFin fun i : Fin (Fintype.card (Fin 2)) ↦
          symExMatrix (σ (e.symm i)) (e.symm i))
    have hterm_id : term 1 = RealInterval.singleton 1 := by
      have hfn : (fun i : Fin (Fintype.card (Fin 2)) ↦
          symExMatrix ((1 : Equiv.Perm (Fin 2)) (e.symm i)) (e.symm i)) =
          fun _ ↦ RealInterval.singleton 1 := by
        funext i; simp
      change RealInterval.smul ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : ℝ)
        (intervalProdFin _) = _
      rw [hfn, intervalProdFin_singleton]
      simp [realInterval_smul_singleton]
    have hterm_swap : RealInterval.mk (-1 / 4) (1 / 4) (by norm_num) =
        term (Equiv.swap 0 1) := by
      have hne_all : ∀ x : Fin 2, Equiv.swap (0 : Fin 2) 1 x ≠ x := by decide
      have hfn : (fun i : Fin (Fintype.card (Fin 2)) ↦
          symExMatrix (Equiv.swap (0 : Fin 2) 1 (e.symm i)) (e.symm i)) =
          fun _ ↦ ⟨-1 / 2, 1 / 2, by norm_num⟩ := by
        funext i
        simp [hne_all (e.symm i)]
      change _ = RealInterval.smul ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℝ)
        (intervalProdFin _)
      rw [hfn]
      have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
      have hprod_lo_hi : ∀ {k : ℕ} (hk : k = 2),
          intervalProdFin (fun _ : Fin k ↦ (⟨-1 / 2, 1 / 2, by norm_num⟩ : RealInterval)) =
            ⟨-1 / 4, 1 / 4, by norm_num⟩ := by
        intro k hk; subst hk
        ext <;> simp only [intervalProdFin, Fin.foldl_succ_last, Fin.foldl_zero,
          RealInterval.mul_lo, RealInterval.mul_hi, RealInterval.singleton_lo,
          RealInterval.singleton_hi] <;> norm_num
      rw [hprod_lo_hi hcard, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      ext <;> simp <;> norm_num
    have hcard_p : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
    have hperm_cases : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by
      intro σ
      by_cases h0 : σ 0 = 0
      · left; apply Equiv.ext; intro i
        have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        fin_cases i <;> simp_all; omega
      · right; apply Equiv.ext; intro i
        have h0' : σ 0 = 1 := by omega
        have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        fin_cases i <;> simp_all; omega
    have hsum_lo : ∀ (g : Fin (Fintype.card (Equiv.Perm (Fin 2))) → RealInterval)
        (hlo : ∀ k, (g k = RealInterval.singleton 1 ∨
          g k = ⟨-1 / 4, 1 / 4, by norm_num⟩))
        (hne : g (Fin.cast hcard_p.symm 0) ≠ g (Fin.cast hcard_p.symm 1)),
        0 < (intervalSumFin g).lo := by
      intro g hlo hne
      have heq_sum : intervalSumFin g =
          ((RealInterval.singleton 0).add (g (Fin.cast hcard_p.symm 0))).add
            (g (Fin.cast hcard_p.symm 1)) := by
        have hs : ∀ {m : ℕ} (hm : m = 2) (f : Fin m → RealInterval),
            intervalSumFin f =
              ((RealInterval.singleton 0).add (f (Fin.cast hm.symm 0))).add
                (f (Fin.cast hm.symm 1)) := by
          intro m hm f; subst hm
          rfl
        exact hs hcard_p g
      rw [heq_sum, RealInterval.add_lo, RealInterval.add_lo, RealInterval.singleton_lo, zero_add]
      rcases hlo (Fin.cast hcard_p.symm 0) with h0 | h0 <;>
        rcases hlo (Fin.cast hcard_p.symm 1) with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · rw [h0, h1, RealInterval.singleton_lo]; norm_num
      · rw [h0, h1, RealInterval.singleton_lo]; norm_num
      · exact absurd (h0.trans h1.symm) hne
    change 0 < (intervalSumFin fun k ↦ term (ep.symm k)).lo
    refine hsum_lo _ ?_ ?_
    · intro k
      rcases hperm_cases (ep.symm k) with hk | hk <;> rw [hk]
      · exact Or.inl hterm_id
      · exact Or.inr hterm_swap.symm
    · have hne_perm : ep.symm (Fin.cast hcard_p.symm 0) ≠ ep.symm (Fin.cast hcard_p.symm 1) := by
        intro heq
        have hinj := ep.symm.injective heq
        exact (by decide : (0 : Fin 2) ≠ 1) (Fin.ext (congrArg Fin.val hinj))
      rcases hperm_cases (ep.symm (Fin.cast hcard_p.symm 0)) with h0 | h0 <;>
        rcases hperm_cases (ep.symm (Fin.cast hcard_p.symm 1)) with h1 | h1
      · exact absurd (h0.trans h1.symm) hne_perm
      · rw [h0, h1, hterm_id, ← hterm_swap]
        intro heq
        have hlo_eq := congrArg RealInterval.lo heq
        norm_num at hlo_eq
      · rw [h0, h1, hterm_id, ← hterm_swap]
        intro heq
        have hlo_eq := congrArg RealInterval.lo heq
        norm_num at hlo_eq
      · exact absurd (h0.trans h1.symm) hne_perm
  intro hmem
  linarith [hmem.1]

end IntervalDetAndCramer

/-! ### Exact symmetric hull enclosure (`symHullEnclosureMethod`) -/

section SymHullMethod

/-- Every symmetrically regular interval system has bounded `symSolSet Q r` from below and above.
-/
theorem symSolSet_bddBelow_bddAbove {n : Type*} [Fintype n] [DecidableEq n]
    {Q : IntervalMatrix n n} (r : IntervalVec n)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M) :
    BddBelow (symSolSet Q r) ∧ BddAbove (symSolSet Q r) := by
  have hcomp := isCompact_symSolSet r hreg
  have hcoord : ∀ i : n, BddBelow ((fun x : n → ℝ ↦ x i) '' symSolSet Q r) ∧
      BddAbove ((fun x : n → ℝ ↦ x i) '' symSolSet Q r) := fun i ↦
    ⟨(hcomp.image (continuous_apply i)).bddBelow,
      (hcomp.image (continuous_apply i)).bddAbove⟩
  refine ⟨⟨fun i ↦ sInf ((fun x : n → ℝ ↦ x i) '' symSolSet Q r), fun x hx i ↦ ?_⟩,
    ⟨fun i ↦ sSup ((fun x : n → ℝ ↦ x i) '' symSolSet Q r), fun x hx i ↦ ?_⟩⟩
  · exact csInf_le (hcoord i).1 ⟨x, hx, rfl⟩
  · exact le_csSup (hcoord i).2 ⟨x, hx, rfl⟩

/-- Exact interval hull enclosure of `symSolSet Q r` when `Q` is symmetric and symmetrically
regular, and `none` otherwise. -/
noncomputable def symHullEncl {n : Type*} [Fintype n] [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) : Option (IntervalVec n) := by
  classical
  exact if h : Q.IsSymmetric ∧ ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M then
    some (intervalHull (symSolSet Q r)
      (symSolSet_nonempty r (IntervalMatrix.isSymmetric_iff.mp h.1) h.2)
      (symSolSet_bddBelow_bddAbove r h.2))
  else none

/-- Characterization of when `symHullEncl Q r = some X`. -/
theorem symHullEncl_eq_some_iff {n : Type*} [Fintype n] [DecidableEq n]
    {Q : IntervalMatrix n n} {r X : IntervalVec n} :
    symHullEncl Q r = some X ↔
      ∃ h : Q.IsSymmetric ∧ ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M,
        X = intervalHull (symSolSet Q r)
          (symSolSet_nonempty r (IntervalMatrix.isSymmetric_iff.mp h.1) h.2)
          (symSolSet_bddBelow_bddAbove r h.2) := by
  classical
  unfold symHullEncl
  split_ifs with h
  · constructor
    · intro hX
      obtain rfl := Option.some.inj hX
      exact ⟨h, rfl⟩
    · rintro ⟨_, rfl⟩
      rfl
  · constructor
    · intro hX; simp at hX
    · rintro ⟨h', -⟩; exact absurd h' h

/-- Exact symmetric hull instantiation of `BasicEnclosureMethod`, returning
`intervalHull (symSolSet Q r)` whenever `Q` is symmetric and symmetrically regular. -/
noncomputable def symHullEnclosureMethod (n : Type*) [Fintype n] [DecidableEq n] :
    BasicEnclosureMethod n where
  encl := symHullEncl
  sound := by
    intro Q r X hX x hx
    obtain ⟨_, rfl⟩ := symHullEncl_eq_some_iff.mp hX
    exact mem_intervalHull_of_mem _ _ hx
  mono := by
    intro Q' Q r' r X hQ' _ hsubQ hsubr hX
    obtain ⟨h, rfl⟩ := symHullEncl_eq_some_iff.mp hX
    have hreg' : ∀ M : Matrix n n ℝ, Q'.mem M → M.IsSymm → IsUnit M :=
      fun M hM hsym ↦ h.2 M (IntervalMatrix.mem_of_subset hsubQ hM) hsym
    have hsub_sol : symSolSet Q' r' ⊆ symSolSet Q r :=
      symSolSet_mono (fun i j _ hx ↦ RealInterval.mem_of_le (hsubQ i j).1 (hsubQ i j).2 hx)
        (fun i _ hy ↦ RealInterval.mem_of_le (hsubr i).1 (hsubr i).2 hy)
    refine ⟨intervalHull (symSolSet Q' r')
      (symSolSet_nonempty r' (IntervalMatrix.isSymmetric_iff.mp hQ') hreg')
      (symSolSet_bddBelow_bddAbove r' hreg'), ?_, ?_⟩
    · exact symHullEncl_eq_some_iff.mpr ⟨⟨hQ', hreg'⟩, rfl⟩
    · refine intervalHull_subset_of_forall_mem _ _ fun x hx ↦ ?_
      exact mem_intervalHull_of_mem _ _ (hsub_sol hx)
  exact_point := by
    intro M v hMsym hMunit
    have hsym : (IntervalMatrix.singletonMatrix M).IsSymmetric := fun i j ↦ by
      simp [hMsym.apply i j]
    have hreg : ∀ N : Matrix n n ℝ,
        (IntervalMatrix.singletonMatrix M).mem N → N.IsSymm → IsUnit N := by
      intro N hN _
      rw [IntervalMatrix.mem_singletonMatrix_iff] at hN
      rwa [hN]
    have heq_set : symSolSet (IntervalMatrix.singletonMatrix M) (IntervalVec.singletonVec v) =
        {M⁻¹ *ᵥ v} := by
      ext x
      rw [symSolSet_eq_iUnion_inv_mulVec _ hreg, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨N, w, hN, hw, -, rfl⟩
        change (IntervalMatrix.singletonMatrix M).mem N at hN
        change (IntervalVec.singletonVec v).mem w at hw
        rw [IntervalMatrix.mem_singletonMatrix_iff] at hN
        rw [IntervalVec.mem_singletonVec_iff] at hw
        rw [hN, hw]
      · rintro rfl
        exact ⟨M, v, by simp, by simp, hMsym, rfl⟩
    have hHull : ∀ hne hbdd,
        intervalHull (symSolSet (IntervalMatrix.singletonMatrix M) (IntervalVec.singletonVec v))
          hne hbdd = IntervalVec.singletonVec (M⁻¹ *ᵥ v) := by
      intro hne hbdd
      ext i
      · simp [heq_set]
      · simp [heq_set]
    exact symHullEncl_eq_some_iff.mpr ⟨⟨hsym, hreg⟩, (hHull _ _).symm⟩

end SymHullMethod

/-! ### Descendant subdivision lower-bound theorems -/

section DescendantInequalities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **First descendant inequality chain for symmetric matrix halving**:
splitting `(k, l)` and `(l, k)` of `Q` yields lower bounds improving `υ(Q, r)` and dominated by
the point-template estimates around a minimizer `(M_min, v_min)`. -/
theorem halveSym_startIneq (E : BasicEnclosureMethod n) {Q : IntervalMatrix n n}
    {r X : IntervalVec n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    (hX : E.encl Q r = some X) (k l ν : n) :
    ∃ (M_min : Matrix n n ℝ) (v_min : n → ℝ)
      (X' X'' Xt' Xt'' : IntervalVec n),
      Q.mem M_min ∧ M_min.IsSymm ∧ r.IsCorner v_min ∧
      IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q r) ((M_min⁻¹ *ᵥ v_min) ν) ∧
      E.encl (halveSymLeft Q k l) r = some X' ∧
      E.encl (halveSymRight Q k l) r = some X'' ∧
      E.encl (halveSymLeftAt M_min (Q k l) k l) (IntervalVec.singletonVec v_min) = some Xt' ∧
      E.encl (halveSymRightAt M_min (Q k l) k l) (IntervalVec.singletonVec v_min) = some Xt'' ∧
      (X ν).lo ≤ min (X' ν).lo (X'' ν).lo ∧
      min (X' ν).lo (X'' ν).lo ≤ min (Xt' ν).lo (Xt'' ν).lo := by
  obtain ⟨M_min, v_min, hM_mem, hM_sym, hv_corner, hl⟩ :=
    exists_rhs_corner_isLeast_symSolSet Q hQ hreg r ν
  have hQ'_sym := halveSymLeft_isSymmetric hQ k l
  have hQ''_sym := halveSymRight_isSymmetric hQ k l
  obtain ⟨X', hX', -, hle'⟩ :=
    encl_mono_lo hQ'_sym hQ (halveSymLeft_subset hQ k l) (IntervalVec.subset_refl r) hX ν
  obtain ⟨X'', hX'', -, hle''⟩ :=
    encl_mono_lo hQ''_sym hQ (halveSymRight_subset hQ k l) (IntervalVec.subset_refl r) hX ν
  have hv_sub : (IntervalVec.singletonVec v_min).Subset r := fun i ↦ by
    simp only [IntervalVec.singletonVec_apply, RealInterval.singleton_lo,
      RealInterval.singleton_hi]
    exact (IntervalVec.IsCorner.mem hv_corner) i
  obtain ⟨Xt', hXt', -, hlet'⟩ :=
    encl_mono_lo (halveSymLeftAt_isSymmetric hM_sym (Q k l) k l) hQ'_sym
      (halveSymLeftAt_subset_halveSymLeft hM_mem k l) hv_sub hX' ν
  obtain ⟨Xt'', hXt'', -, hlet''⟩ :=
    encl_mono_lo (halveSymRightAt_isSymmetric hM_sym (Q k l) k l) hQ''_sym
      (halveSymRightAt_subset_halveSymRight hM_mem k l) hv_sub hX'' ν
  exact ⟨M_min, v_min, X', X'', Xt', Xt'', hM_mem, hM_sym, hv_corner, hl, hX', hX'',
    hXt', hXt'', le_min hle' hle'', min_le_min hlet' hlet''⟩

/-- **Second descendant inequality chain for symmetric matrix halving**:
because the symmetric minimizer `M_min` lies in either `halveSymLeftAt` or `halveSymRightAt`,
`min (Xt' ν).lo (Xt'' ν).lo ≤ (M_min⁻¹ *ᵥ v_min) ν = min { x ν | x ∈ symSolSet Q r }`. -/
theorem halveSym_lastIneq (E : BasicEnclosureMethod n) {Q : IntervalMatrix n n}
    {k l : n} (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    {M_min : Matrix n n ℝ} {v_min : n → ℝ}
    (hM_mem : Q.mem M_min) (hM_sym : M_min.IsSymm)
    {Xt' Xt'' : IntervalVec n}
    (hXt' : E.encl (halveSymLeftAt M_min (Q k l) k l) (IntervalVec.singletonVec v_min) = some Xt')
    (hXt'' :
      E.encl (halveSymRightAt M_min (Q k l) k l) (IntervalVec.singletonVec v_min) = some Xt'')
    (ν : n) :
    min (Xt' ν).lo (Xt'' ν).lo ≤ (M_min⁻¹ *ᵥ v_min) ν := by
  have hM_unit : IsUnit M_min := hreg M_min hM_mem hM_sym
  have hpt_sym : (IntervalMatrix.singletonMatrix M_min).IsSymmetric := fun i j ↦ by
    simp [hM_sym.apply i j]
  have hex := E.exact_point M_min v_min hM_sym hM_unit
  rcases singletonMatrix_subset_halveSymAt_or_right hM_mem hM_sym k l with hsub | hsub
  · obtain ⟨_, hpt, -, hle⟩ := encl_mono_lo hpt_sym
      (halveSymLeftAt_isSymmetric hM_sym (Q k l) k l) hsub (IntervalVec.subset_refl _) hXt' ν
    rw [hex] at hpt
    obtain rfl := Option.some.inj hpt
    exact (min_le_left _ _).trans (by simpa using hle)
  · obtain ⟨_, hpt, -, hle⟩ := encl_mono_lo hpt_sym
      (halveSymRightAt_isSymmetric hM_sym (Q k l) k l) hsub (IntervalVec.subset_refl _) hXt'' ν
    rw [hex] at hpt
    obtain rfl := Option.some.inj hpt
    exact (min_le_right _ _).trans (by simpa using hle)

/-- **Combined descendant lower-bound guarantee for symmetric matrix halving**:
`(X ν).lo ≤ min (X' ν).lo (X'' ν).lo ≤ l_min`. -/
theorem halveSym_descendant_bound (E : BasicEnclosureMethod n) {Q : IntervalMatrix n n}
    {r X : IntervalVec n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    (hX : E.encl Q r = some X) (k l ν : n) :
    ∃ (X' X'' : IntervalVec n) (l_min : ℝ),
      E.encl (halveSymLeft Q k l) r = some X' ∧
      E.encl (halveSymRight Q k l) r = some X'' ∧
      IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q r) l_min ∧
      (X ν).lo ≤ min (X' ν).lo (X'' ν).lo ∧
      min (X' ν).lo (X'' ν).lo ≤ l_min := by
  obtain ⟨M_min, v_min, X', X'', Xt', Xt'', hM_mem, hM_sym, -, hl, hX', hX'', hXt', hXt'',
    h1, h2⟩ := halveSym_startIneq E hQ hreg hX k l ν
  have h3 := halveSym_lastIneq E hreg hM_mem hM_sym hXt' hXt'' ν
  exact ⟨X', X'', (M_min⁻¹ *ᵥ v_min) ν, hX', hX'', hl, h1, h2.trans h3⟩

/-- **First descendant inequality chain for right-hand side endpoint splitting**:
splitting component `k` of `r` to its endpoints improves `υ(Q, r)` and is dominated by the
point-template estimates at a corner-RHS minimizer `(M_min, v_min)`. -/
theorem splitRhs_startIneq (E : BasicEnclosureMethod n) {Q : IntervalMatrix n n}
    {r X : IntervalVec n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    (hX : E.encl Q r = some X) (k ν : n) :
    ∃ (M_min : Matrix n n ℝ) (v_min : n → ℝ)
      (X' X'' Xt' Xt'' : IntervalVec n),
      Q.mem M_min ∧ M_min.IsSymm ∧ r.IsCorner v_min ∧
      IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q r) ((M_min⁻¹ *ᵥ v_min) ν) ∧
      E.encl Q (splitRhsLeft r k) = some X' ∧
      E.encl Q (splitRhsRight r k) = some X'' ∧
      E.encl (IntervalMatrix.singletonMatrix M_min)
        (Function.update (IntervalVec.singletonVec v_min) k (RealInterval.singleton (r k).lo)) =
        some Xt' ∧
      E.encl (IntervalMatrix.singletonMatrix M_min)
        (Function.update (IntervalVec.singletonVec v_min) k (RealInterval.singleton (r k).hi)) =
        some Xt'' ∧
      (X ν).lo ≤ min (X' ν).lo (X'' ν).lo ∧
      min (X' ν).lo (X'' ν).lo ≤ min (Xt' ν).lo (Xt'' ν).lo := by
  obtain ⟨M_min, v_min, hM_mem, hM_sym, hv_corner, hl⟩ :=
    exists_rhs_corner_isLeast_symSolSet Q hQ hreg r ν
  obtain ⟨X', hX', -, hle'⟩ :=
    encl_mono_lo hQ hQ (IntervalMatrix.subset_refl Q) (splitRhsLeft_subset r k) hX ν
  obtain ⟨X'', hX'', -, hle''⟩ :=
    encl_mono_lo hQ hQ (IntervalMatrix.subset_refl Q) (splitRhsRight_subset r k) hX ν
  have hM_sub : (IntervalMatrix.singletonMatrix M_min).Subset Q := fun i j ↦ by
    simp only [IntervalMatrix.singletonMatrix_apply, RealInterval.singleton_lo,
      RealInterval.singleton_hi]
    exact hM_mem i j
  have hpt_sym : (IntervalMatrix.singletonMatrix M_min).IsSymmetric := fun i j ↦ by
    simp [hM_sym.apply i j]
  have hsub_rt' : IntervalVec.Subset
      (Function.update (IntervalVec.singletonVec v_min) k (RealInterval.singleton (r k).lo))
      (splitRhsLeft r k) := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp
    · simp only [Function.update_of_ne hik, IntervalVec.singletonVec_apply,
        RealInterval.singleton_lo, RealInterval.singleton_hi, splitRhsLeft_apply, hik, ↓reduceIte]
      exact (IntervalVec.IsCorner.mem hv_corner) i
  have hsub_rt'' : IntervalVec.Subset
      (Function.update (IntervalVec.singletonVec v_min) k (RealInterval.singleton (r k).hi))
      (splitRhsRight r k) := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp
    · simp only [Function.update_of_ne hik, IntervalVec.singletonVec_apply,
        RealInterval.singleton_lo, RealInterval.singleton_hi, splitRhsRight_apply, hik, ↓reduceIte]
      exact (IntervalVec.IsCorner.mem hv_corner) i
  obtain ⟨Xt', hXt', -, hlet'⟩ := encl_mono_lo hpt_sym hQ hM_sub hsub_rt' hX' ν
  obtain ⟨Xt'', hXt'', -, hlet''⟩ := encl_mono_lo hpt_sym hQ hM_sub hsub_rt'' hX'' ν
  exact ⟨M_min, v_min, X', X'', Xt', Xt'', hM_mem, hM_sym, hv_corner, hl, hX', hX'',
    hXt', hXt'', le_min hle' hle'', min_le_min hlet' hlet''⟩

/-- **Second descendant inequality chain for right-hand side endpoint splitting**:
by endpoint RHS attainment (`r.IsCorner v_min`), the minimizer `v_min` matches either the lower
or upper endpoint on coordinate `k`, so `min (Xt' ν).lo (Xt'' ν).lo ≤ (M_min⁻¹ *ᵥ v_min) ν`. -/
theorem splitRhs_lastIneq (E : BasicEnclosureMethod n) {Q : IntervalMatrix n n}
    {r : IntervalVec n} {k : n} (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    {M_min : Matrix n n ℝ} {v_min : n → ℝ}
    (hM_mem : Q.mem M_min) (hM_sym : M_min.IsSymm) (hv_corner : r.IsCorner v_min)
    {Xt' Xt'' : IntervalVec n}
    (hXt' : E.encl (IntervalMatrix.singletonMatrix M_min)
      (Function.update (IntervalVec.singletonVec v_min) k (RealInterval.singleton (r k).lo)) =
      some Xt')
    (hXt'' : E.encl (IntervalMatrix.singletonMatrix M_min)
      (Function.update (IntervalVec.singletonVec v_min) k (RealInterval.singleton (r k).hi)) =
      some Xt'')
    (ν : n) :
    min (Xt' ν).lo (Xt'' ν).lo ≤ (M_min⁻¹ *ᵥ v_min) ν := by
  have hM_unit : IsUnit M_min := hreg M_min hM_mem hM_sym
  have hpt_sym : (IntervalMatrix.singletonMatrix M_min).IsSymmetric := fun i j ↦ by
    simp [hM_sym.apply i j]
  have hex := E.exact_point M_min v_min hM_sym hM_unit
  rcases singletonVec_subset_splitRhs_of_corner hv_corner k with hsub | hsub
  · obtain ⟨_, hpt, -, hle⟩ := encl_mono_lo hpt_sym hpt_sym
      (IntervalMatrix.subset_refl _) hsub hXt' ν
    rw [hex] at hpt
    obtain rfl := Option.some.inj hpt
    exact (min_le_left _ _).trans (by simpa using hle)
  · obtain ⟨_, hpt, -, hle⟩ := encl_mono_lo hpt_sym hpt_sym
      (IntervalMatrix.subset_refl _) hsub hXt'' ν
    rw [hex] at hpt
    obtain rfl := Option.some.inj hpt
    exact (min_le_right _ _).trans (by simpa using hle)

/-- **Combined descendant lower-bound guarantee for right-hand side endpoint splitting**:
`(X ν).lo ≤ min (X' ν).lo (X'' ν).lo ≤ l_min`. -/
theorem splitRhs_descendant_bound (E : BasicEnclosureMethod n) {Q : IntervalMatrix n n}
    {r X : IntervalVec n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    (hX : E.encl Q r = some X) (k ν : n) :
    ∃ (X' X'' : IntervalVec n) (l_min : ℝ),
      E.encl Q (splitRhsLeft r k) = some X' ∧
      E.encl Q (splitRhsRight r k) = some X'' ∧
      IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q r) l_min ∧
      (X ν).lo ≤ min (X' ν).lo (X'' ν).lo ∧
      min (X' ν).lo (X'' ν).lo ≤ l_min := by
  obtain ⟨M_min, v_min, X', X'', Xt', Xt'', hM_mem, hM_sym, hv_corner, hl, hX', hX'',
    hXt', hXt'', h1, h2⟩ := splitRhs_startIneq E hQ hreg hX k ν
  have h3 := splitRhs_lastIneq E hreg hM_mem hM_sym hv_corner hXt' hXt'' ν
  exact ⟨X', X'', (M_min⁻¹ *ᵥ v_min) ν, hX', hX'', hl, h1, h2.trans h3⟩

end DescendantInequalities

end Papers.arxiv_2001_07146
