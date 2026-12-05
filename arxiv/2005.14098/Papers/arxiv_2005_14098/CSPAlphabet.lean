module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohei Nishikawa, Takahisa Toda, "Exact
   Method for Generating Strategy-Solvable Sudoku Clues", arXiv:2005.14098,
   https://arxiv.org/abs/2005.14098, DOI: https://doi.org/10.3390/a13070171. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CSP
public import Papers.arxiv_2005_14098.Strategies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# CSP Variable Alphabet, Relation Semantics, and Grid Enumerations

This module defines the computable grid enumerations, variable alphabet (`ZTag`, `CSPVar`),
relation alphabet (`CSPRel`), and computable Boolean semantics (`cspSem`) over
`Fin (m ^ 2 + 1)` used to instantiate `Cslib.Logic.PL.CSP` for the encodings in Sections 4–6
of Kohei Nishikawa and Takahisa Toda, *Exact Method for Generating Strategy-Solvable Sudoku
Clues* (`arXiv:2005.14098`).

## Main definitions

* `allDigits`, `allCells`, `allGroups`, `allCellDigits`, `groupsContaining`, `otherDigits`,
  `groupOtherCells`, `sdiffCells`, `allLockedPairs`, `lockedPairsFor`: computable finite lists
  enumerating Sudoku grid structures.
* `ZTag`, `CSPVar`: $X$-, $Y$-, and $Z$-variables (`main.tex:387-401`).
* `CSPRel`, `cspSem`, `boolToFin`: constraint relation alphabet and computable semantics over
  `Fin (m ^ 2 + 1)`.

## Main results

* `eval_isBool`, `eval_neZero`, `eval_eqZero`, `eval_eqDigitIffOr`, `eval_iffEqDigit`,
  `eval_notBoolIffOr`, `eval_iffNotBool`, `cspSem_finalCheck_append`, `eval_iffAllFalse`,
  `eval_anyTrue`, `eval_iffAnyEqOther`, `eval_iffAnyEqDigit`, `eval_eqVar`, `eval_iffNeZero`,
  `eval_sumLe`, `eval_iffAnyFalse`, `eval_iffAnyCellEqOther`, `csp_eval_append`,
  `csp_eval_eq_true_iff`: exact semantic characterizations of every relation symbol and CSP
  concatenation under `Cslib.Logic.PL.Constraint.eval` and `Cslib.Logic.PL.CSP.eval`.
-/

public section

namespace Papers.arxiv_2005_14098

open Finset Cslib.Logic.PL

/-! ### Canonical Computable Enumerations -/

/-- Canonical list of all nonzero digits `Fin (m ^ 2)`. -/
def allDigits (m : ℕ) : List (Fin (m ^ 2)) :=
  List.finRange (m ^ 2)

/-- Every digit belongs to `allDigits m`. -/
@[simp]
theorem mem_allDigits {m : ℕ} (n : Fin (m ^ 2)) : n ∈ allDigits m := by
  simp [allDigits]

/-- Canonical list of all cells in the `m ^ 2 × m ^ 2` grid. -/
def allCells (m : ℕ) : List (Cell m) :=
  (List.finRange (m ^ 2)).flatMap fun i ↦ (List.finRange (m ^ 2)).map fun j ↦ (i, j)

/-- Every cell belongs to `allCells m`. -/
@[simp]
theorem mem_allCells {m : ℕ} (c : Cell m) : c ∈ allCells m := by
  simp [allCells]

/-- `allCells m` has no duplicate entries. -/
theorem nodup_allCells (m : ℕ) : (allCells m).Nodup := by
  unfold allCells
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (List.nodup_finRange _).map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
  exact (List.nodup_finRange _).pairwise_of_forall_ne fun i _ j _ hne ↦ by
    intro c hc1 hc2
    simp only [List.mem_map, List.mem_finRange, true_and] at hc1 hc2
    rcases hc1 with ⟨_, rfl⟩
    rcases hc2 with ⟨_, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- Canonical list of all `3 * m ^ 2` Sudoku groups. -/
def allGroups (m : ℕ) : List (SudokuGroup m) :=
  (List.finRange (m ^ 2)).map SudokuGroup.row ++
    (List.finRange (m ^ 2)).map SudokuGroup.col ++
    (List.finRange m).flatMap fun a ↦
      (List.finRange m).map fun b ↦ SudokuGroup.block a b

/-- Every Sudoku group belongs to `allGroups m`. -/
@[simp]
theorem mem_allGroups {m : ℕ} (G : SudokuGroup m) : G ∈ allGroups m := by
  cases G with
  | row i => simp [allGroups]
  | col j => simp [allGroups]
  | block a b => simp [allGroups]

/-- Canonical list of all cell-digit pairs. -/
def allCellDigits (m : ℕ) : List (Cell m × Fin (m ^ 2)) :=
  (allCells m).flatMap fun c ↦ (allDigits m).map fun n ↦ (c, n)

/-- Every cell-digit pair belongs to `allCellDigits m`. -/
@[simp]
theorem mem_allCellDigits {m : ℕ} (p : Cell m × Fin (m ^ 2)) : p ∈ allCellDigits m := by
  simp [allCellDigits]

/-- List of all groups containing cell `c`. -/
def groupsContaining (m : ℕ) (c : Cell m) : List (SudokuGroup m) :=
  (allGroups m).filter fun G ↦ decide (c ∈ G.cells)

/-- Membership in `groupsContaining m c`. -/
@[simp]
theorem mem_groupsContaining {m : ℕ} {c : Cell m} {G : SudokuGroup m} :
    G ∈ groupsContaining m c ↔ c ∈ G.cells := by
  simp [groupsContaining]

/-- List of all nonzero digits distinct from `n`. -/
def otherDigits (m : ℕ) (n : Fin (m ^ 2)) : List (Fin (m ^ 2)) :=
  (allDigits m).filter fun n' ↦ decide (n' ≠ n)

/-- Membership in `otherDigits m n`. -/
@[simp]
theorem mem_otherDigits {m : ℕ} {n n' : Fin (m ^ 2)} :
    n' ∈ otherDigits m n ↔ n' ≠ n := by
  simp [otherDigits]

/-- List of all cells in `G.cells.erase c`. -/
def groupOtherCells (m : ℕ) (G : SudokuGroup m) (c : Cell m) : List (Cell m) :=
  (allCells m).filter fun c' ↦ decide (c' ∈ G.cells.erase c)

/-- Membership in `groupOtherCells m G c`. -/
@[simp]
theorem mem_groupOtherCells {m : ℕ} {G : SudokuGroup m} {c c' : Cell m} :
    c' ∈ groupOtherCells m G c ↔ c' ∈ G.cells.erase c := by
  simp [groupOtherCells]

/-- List of all cells in `A.cells \ B.cells`. -/
def sdiffCells (m : ℕ) (A B : SudokuGroup m) : List (Cell m) :=
  (allCells m).filter fun c' ↦ decide (c' ∈ A.cells \ B.cells)

/-- Membership in `sdiffCells m A B`. -/
@[simp]
theorem mem_sdiffCells {m : ℕ} {A B : SudokuGroup m} {c' : Cell m} :
    c' ∈ sdiffCells m A B ↔ c' ∈ A.cells \ B.cells := by
  simp [sdiffCells]

/-- List of all pairs `(A, B)` of groups with `|A ∩ B| = m`. -/
def allLockedPairs (m : ℕ) : List (SudokuGroup m × SudokuGroup m) :=
  (allGroups m).flatMap fun A ↦
    (allGroups m).filterMap fun B ↦
      if (A.cells ∩ B.cells).card = m then some (A, B) else none

/-- Membership in `allLockedPairs m`. -/
@[simp]
theorem mem_allLockedPairs {m : ℕ} {p : SudokuGroup m × SudokuGroup m} :
    p ∈ allLockedPairs m ↔ (p.1.cells ∩ p.2.cells).card = m := by
  rcases p with ⟨A, B⟩
  simp [allLockedPairs]

/-- List of all pairs `(A, B)` of groups with `|A ∩ B| = m` and `c ∈ B \ A`. -/
def lockedPairsFor (m : ℕ) (c : Cell m) : List (SudokuGroup m × SudokuGroup m) :=
  (allLockedPairs m).filter fun p ↦ decide (c ∈ p.2.cells \ p.1.cells)

/-- Membership in `lockedPairsFor m c`. -/
@[simp]
theorem mem_lockedPairsFor {m : ℕ} {c : Cell m} {p : SudokuGroup m × SudokuGroup m} :
    p ∈ lockedPairsFor m c ↔
      (p.1.cells ∩ p.2.cells).card = m ∧ c ∈ p.2.cells \ p.1.cells := by
  simp [lockedPairsFor]

/-! ### CSP Variables, Relations, and Semantics -/

/-- Auxiliary `Z`-variable identifiers distinguishing each particular number-placement or
number-removal condition (`main.tex:396-401`). -/
inductive ZTag (m K : ℕ) : Type
  /-- Persistence of placed digit from step `k` to `k + 1` (`eq:xvar_prev`, `main.tex:433`). -/
  | xPrev (c : Cell m) (n : Fin (m ^ 2)) (k : Fin K)
  /-- Naked single firing at `(c, n)` in step `k + 1` (`eq:f`, `main.tex:492`). -/
  | nakedSingle (c : Cell m) (n : Fin (m ^ 2)) (k : Fin K)
  /-- Hidden single firing at `(c, n)` via group `G` in step `k + 1` (`eq:hs`, `main.tex:504`). -/
  | hiddenSingle (c : Cell m) (n : Fin (m ^ 2)) (G : SudokuGroup m) (k : Fin K)
  /-- Persistence of candidate removal from step `k` to `k + 1` (`main.tex:450`). -/
  | yPrev (c : Cell m) (n : Fin (m ^ 2)) (k : Fin K)
  /-- Condition $S_2$ part 1 at `(c, n, k)` (`eq:s2-1`, `main.tex:527`). -/
  | s2Digit (c : Cell m) (n : Fin (m ^ 2)) (k : Fin (K + 1))
  /-- Condition $S_2$ part 2 at `(c, n, G, k)` (`eq:s2-2`, `main.tex:535`). -/
  | s2Group (c : Cell m) (n : Fin (m ^ 2)) (G : SudokuGroup m) (k : Fin (K + 1))
  /-- Locked candidate firing for `(A, B, n)` in step `k + 1`, shared across all cells in
  `B \ A` (`eq:lc`, `main.tex:545`, `main.tex:549`). -/
  | lockedCand (A B : SudokuGroup m) (n : Fin (m ^ 2)) (k : Fin K)
  deriving DecidableEq

/-- CSP variable alphabet for horizon `K` (`main.tex:387-401`): integer placement variables
`X(i, j, k)`, Boolean candidate variables `Y(i, j, n, k)`, and auxiliary Boolean variables
`Z(m)`. -/
inductive CSPVar (m K : ℕ) : Type
  /-- Integer variable `X(i, j, k)` encoding `f_k(i, j) ∈ {0, …, m ^ 2}`. -/
  | x (c : Cell m) (k : Fin (K + 1))
  /-- Boolean variable `Y(i, j, n, k)` encoding `n ∈ g_k(i, j)`. -/
  | y (c : Cell m) (n : Fin (m ^ 2)) (k : Fin (K + 1))
  /-- Auxiliary Boolean variable `Z(tag)`. -/
  | z (tag : ZTag m K)
  deriving DecidableEq

/-- Relation alphabet for the Sudoku strategy-solvability CSP and its Section 5–6 variants. -/
inductive CSPRel (m : ℕ) : Type
  /-- Boolean domain restriction: `v ∈ {0, 1}`. -/
  | isBool
  /-- `v ≠ 0` (`eq:init1`). -/
  | neZero
  /-- `v = 0` (`eq:init2`). -/
  | eqZero
  /-- `(x = n.succ) ↔ ⋁ z ∈ zs` (`eq:xvar`). -/
  | eqDigitIffOr (n : Fin (m ^ 2))
  /-- `z ↔ (x = n.succ)` (`eq:xvar_prev`). -/
  | iffEqDigit (n : Fin (m ^ 2))
  /-- `¬ y ↔ ⋁ z ∈ zs` (`eq:yvar`). -/
  | notBoolIffOr
  /-- `z ↔ ¬ y` (`main.tex:450`). -/
  | iffNotBool
  /-- Final-state filter (`eq:final`) on `numY` previous `Y`-vars, `numY` current `Y`-vars,
  and the current `X`-vars. -/
  | finalCheck (numY : ℕ)
  /-- `z ↔ ⋀ y ∈ ys, ¬ y` (`eq:f`, `eq:hs`, repaired `eq:lc`). -/
  | iffAllFalse
  /-- `⋁ y ∈ ys, y` (`eq:s1`). -/
  | anyTrue
  /-- `z ↔ (x ≠ 0 ∧ x ≠ n.succ)` (repaired `eq:s2-1`). -/
  | iffAnyEqOther (n : Fin (m ^ 2))
  /-- `z ↔ ⋁ x ∈ xs, (x = n.succ)` (`eq:s2-2`). -/
  | iffAnyEqDigit (n : Fin (m ^ 2))
  /-- Equality `a = b` between two variables (Section 5.1 clue-cell reduction). -/
  | eqVar
  /-- `u = 1 ↔ x ≠ 0` (Section 6 minimum Sudoku, `main.tex:613`). -/
  | iffNeZero
  /-- `∑ u ≤ θ` (Section 6 minimum Sudoku, `main.tex:617`). -/
  | sumLe (θ : ℕ)
  /-- Literal `\bigvee` variant `z ↔ ⋁ y ∈ ys, ¬ y` (for the `eq:lc` counterexample). -/
  | iffAnyFalse
  /-- Literal all-cells variant `z ↔ ⋁ x ∈ xs, (x ≠ 0 ∧ x ≠ n.succ)` (for `eq:s2-1`). -/
  | iffAnyCellEqOther (n : Fin (m ^ 2))
  deriving DecidableEq

/-- Computable semantics of `CSPRel m` over domain `Fin (m ^ 2 + 1)`, where `0` encodes
`false`/empty and `1` encodes `true` for Boolean variables. -/
def cspSem (m : ℕ) : CSPRel m → List (Fin (m ^ 2 + 1)) → Bool
  | .isBool, [v] => decide (v.val ≤ 1)
  | .neZero, [v] => decide (v ≠ 0)
  | .eqZero, [v] => decide (v = 0)
  | .eqDigitIffOr n, x :: zs =>
      decide (x = n.succ) == zs.any (fun z ↦ decide (z.val = 1))
  | .iffEqDigit n, [z, x] =>
      decide (z.val = 1) == decide (x = n.succ)
  | .notBoolIffOr, y :: zs =>
      decide (y.val = 0) == zs.any (fun z ↦ decide (z.val = 1))
  | .iffNotBool, [z, y] =>
      decide (z.val = 1) == decide (y.val = 0)
  | .finalCheck numY, vs =>
      let yPrev := vs.take numY
      let rest := vs.drop numY
      let yCurr := rest.take numY
      let xs := rest.drop numY
      !(yPrev == yCurr) || xs.all (fun x ↦ decide (x ≠ 0))
  | .iffAllFalse, z :: ys =>
      decide (z.val = 1) == ys.all (fun y ↦ decide (y.val = 0))
  | .anyTrue, ys =>
      ys.any (fun y ↦ decide (y.val = 1))
  | .iffAnyEqOther n, [z, x] =>
      decide (z.val = 1) == decide (x ≠ 0 ∧ x ≠ n.succ)
  | .iffAnyEqDigit n, z :: xs =>
      decide (z.val = 1) == xs.any (fun x ↦ decide (x = n.succ))
  | .eqVar, [a, b] => decide (a = b)
  | .iffNeZero, [u, x] => decide (u.val = 1) == decide (x ≠ 0)
  | .sumLe θ, us => decide ((us.map Fin.val).sum ≤ θ)
  | .iffAnyFalse, z :: ys =>
      decide (z.val = 1) == ys.any (fun y ↦ decide (y.val = 0))
  | .iffAnyCellEqOther n, z :: xs =>
      decide (z.val = 1) == xs.any (fun x ↦ decide (x ≠ 0 ∧ x ≠ n.succ))
  | _, _ => false

/-- Encode a Boolean as `0` or `1` in `Fin (m ^ 2 + 1)` (requires `1 ≤ m`). -/
def boolToFin {m : ℕ} (hm : 1 ≤ m) (b : Bool) : Fin (m ^ 2 + 1) :=
  if b then ⟨1, by nlinarith⟩ else 0

/-- `boolToFin` always satisfies `.val ≤ 1`. -/
@[simp]
theorem boolToFin_val_le_one {m : ℕ} (hm : 1 ≤ m) (b : Bool) :
    (boolToFin hm b).val ≤ 1 := by
  cases b <;> simp [boolToFin]

/-- `boolToFin hm b` equals `1` iff `b = true`. -/
@[simp]
theorem boolToFin_val_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (b : Bool) :
    (boolToFin hm b).val = 1 ↔ b = true := by
  cases b <;> simp [boolToFin]

/-- `boolToFin hm b` equals `0` iff `b = false`. -/
theorem boolToFin_val_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (b : Bool) :
    (boolToFin hm b).val = 0 ↔ b = false := by
  cases b <;> simp [boolToFin]

/-- `boolToFin hm b = 0` iff `b = false`. -/
@[simp]
theorem boolToFin_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (b : Bool) :
    boolToFin hm b = 0 ↔ b = false := by
  rw [← Fin.val_eq_zero_iff, boolToFin_val_eq_zero_iff]

/-- Semantics of `CSPRel.isBool`. -/
theorem eval_isBool {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (v : V) :
    Constraint.eval (cspSem m) σ ⟨.isBool, [v]⟩ = true ↔ (σ v).val ≤ 1 := by
  simp [Constraint.eval, cspSem]

/-- Semantics of `CSPRel.neZero`. -/
theorem eval_neZero {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (v : V) :
    Constraint.eval (cspSem m) σ ⟨.neZero, [v]⟩ = true ↔ σ v ≠ 0 := by
  simp [Constraint.eval, cspSem]

/-- Semantics of `CSPRel.eqZero`. -/
theorem eval_eqZero {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (v : V) :
    Constraint.eval (cspSem m) σ ⟨.eqZero, [v]⟩ = true ↔ σ v = 0 := by
  simp [Constraint.eval, cspSem]

/-- Semantics of `CSPRel.eqDigitIffOr`. -/
theorem eval_eqDigitIffOr {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (n : Fin (m ^ 2))
    (x : V) (zs : List V) :
    Constraint.eval (cspSem m) σ ⟨.eqDigitIffOr n, x :: zs⟩ = true ↔
      (σ x = n.succ ↔ ∃ v ∈ zs, (σ v).val = 1) := by
  simp only [Constraint.eval, List.map_cons, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Semantics of `CSPRel.iffEqDigit`. -/
theorem eval_iffEqDigit {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (n : Fin (m ^ 2))
    (z x : V) :
    Constraint.eval (cspSem m) σ ⟨.iffEqDigit n, [z, x]⟩ = true ↔
      ((σ z).val = 1 ↔ σ x = n.succ) := by
  simp only [Constraint.eval, List.map_cons, List.map_nil, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Semantics of `CSPRel.notBoolIffOr`. -/
theorem eval_notBoolIffOr {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1))
    (y : V) (zs : List V) :
    Constraint.eval (cspSem m) σ ⟨.notBoolIffOr, y :: zs⟩ = true ↔
      ((σ y).val = 0 ↔ ∃ v ∈ zs, (σ v).val = 1) := by
  simp only [Constraint.eval, List.map_cons, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Semantics of `CSPRel.iffNotBool`. -/
theorem eval_iffNotBool {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (z y : V) :
    Constraint.eval (cspSem m) σ ⟨.iffNotBool, [z, y]⟩ = true ↔
      ((σ z).val = 1 ↔ (σ y).val = 0) := by
  simp only [Constraint.eval, List.map_cons, List.map_nil, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Semantics of `CSPRel.finalCheck` on concatenated `yPrev ++ yCurr ++ xs`. -/
theorem cspSem_finalCheck_append {m : ℕ} (yPrev yCurr xs : List (Fin (m ^ 2 + 1)))
    (hlen : yPrev.length = yCurr.length) :
    cspSem m (.finalCheck yPrev.length) (yPrev ++ yCurr ++ xs) = true ↔
      (yPrev = yCurr → ∀ x ∈ xs, x ≠ 0) := by
  simp only [cspSem, List.append_assoc]
  have ht1 : (yPrev ++ (yCurr ++ xs)).take yPrev.length = yPrev := by simp
  have hd1 : (yPrev ++ (yCurr ++ xs)).drop yPrev.length = yCurr ++ xs := by simp
  have ht2 : (yCurr ++ xs).take yPrev.length = yCurr := by rw [hlen]; simp
  have hd2 : (yCurr ++ xs).drop yPrev.length = xs := by rw [hlen]; simp
  rw [ht1, hd1, ht2, hd2]
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.all_eq_true,
    decide_eq_true_eq]
  tauto

/-- Semantics of `CSPRel.iffAllFalse`. -/
theorem eval_iffAllFalse {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1))
    (z : V) (ys : List V) :
    Constraint.eval (cspSem m) σ ⟨.iffAllFalse, z :: ys⟩ = true ↔
      ((σ z).val = 1 ↔ ∀ v ∈ ys, (σ v).val = 0) := by
  simp only [Constraint.eval, List.map_cons, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Semantics of `CSPRel.anyTrue`. -/
theorem eval_anyTrue {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (ys : List V) :
    Constraint.eval (cspSem m) σ ⟨.anyTrue, ys⟩ = true ↔
      ∃ v ∈ ys, (σ v).val = 1 := by
  simp [Constraint.eval, cspSem]

/-- Semantics of `CSPRel.iffAnyEqOther`. -/
theorem eval_iffAnyEqOther {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (n : Fin (m ^ 2))
    (z x : V) :
    Constraint.eval (cspSem m) σ ⟨.iffAnyEqOther n, [z, x]⟩ = true ↔
      ((σ z).val = 1 ↔ σ x ≠ 0 ∧ σ x ≠ n.succ) := by
  simp only [Constraint.eval, List.map_cons, List.map_nil, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Semantics of `CSPRel.iffAnyEqDigit`. -/
theorem eval_iffAnyEqDigit {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (n : Fin (m ^ 2))
    (z : V) (xs : List V) :
    Constraint.eval (cspSem m) σ ⟨.iffAnyEqDigit n, z :: xs⟩ = true ↔
      ((σ z).val = 1 ↔ ∃ v ∈ xs, σ v = n.succ) := by
  simp only [Constraint.eval, List.map_cons, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Semantics of `CSPRel.eqVar`. -/
theorem eval_eqVar {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (a b : V) :
    Constraint.eval (cspSem m) σ ⟨.eqVar, [a, b]⟩ = true ↔ σ a = σ b := by
  simp [Constraint.eval, cspSem]

/-- Semantics of `CSPRel.iffNeZero`. -/
theorem eval_iffNeZero {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (u x : V) :
    Constraint.eval (cspSem m) σ ⟨.iffNeZero, [u, x]⟩ = true ↔
      ((σ u).val = 1 ↔ σ x ≠ 0) := by
  simp only [Constraint.eval, List.map_cons, List.map_nil, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Semantics of `CSPRel.sumLe`. -/
theorem eval_sumLe {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (θ : ℕ) (us : List V) :
    Constraint.eval (cspSem m) σ ⟨.sumLe θ, us⟩ = true ↔
      ((us.map fun v ↦ (σ v).val).sum ≤ θ) := by
  simp [Constraint.eval, cspSem, List.map_map, Function.comp_def]

/-- Semantics of `CSPRel.iffAnyFalse` (literal `\bigvee` variant). -/
theorem eval_iffAnyFalse {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1))
    (z : V) (ys : List V) :
    Constraint.eval (cspSem m) σ ⟨.iffAnyFalse, z :: ys⟩ = true ↔
      ((σ z).val = 1 ↔ ∃ v ∈ ys, (σ v).val = 0) := by
  simp only [Constraint.eval, List.map_cons, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Semantics of `CSPRel.iffAnyCellEqOther` (literal all-cells variant). -/
theorem eval_iffAnyCellEqOther {m : ℕ} {V : Type*} (σ : V → Fin (m ^ 2 + 1)) (n : Fin (m ^ 2))
    (z : V) (xs : List V) :
    Constraint.eval (cspSem m) σ ⟨.iffAnyCellEqOther n, z :: xs⟩ = true ↔
      ((σ z).val = 1 ↔ ∃ v ∈ xs, σ v ≠ 0 ∧ σ v ≠ n.succ) := by
  simp only [Constraint.eval, List.map_cons, cspSem, beq_iff_eq]
  rw [Bool.eq_iff_iff]
  simp

/-- Helper characterizing `CSP.eval` on concatenated CSPs. -/
theorem csp_eval_append {Rel V D : Type*} (sem : Rel → List D → Bool) (σ : V → D)
    (F₁ F₂ : CSP Rel V) :
    (F₁ ++ F₂).eval sem σ = true ↔ F₁.eval sem σ = true ∧ F₂.eval sem σ = true := by
  simp [CSP.eval]

/-- Helper characterizing `CSP.eval` via universal quantification over constraints. -/
theorem csp_eval_eq_true_iff {Rel V D : Type*} (sem : Rel → List D → Bool) (σ : V → D)
    (F : CSP Rel V) :
    F.eval sem σ = true ↔ ∀ c ∈ F, Constraint.eval sem σ c = true := by
  simp [CSP.eval]

end Papers.arxiv_2005_14098
