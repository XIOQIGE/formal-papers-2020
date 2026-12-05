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
public import Papers.arxiv_2001_07146.BasicEnclosure
public import Papers.arxiv_2001_07146.CornerExtrema
public import Papers.arxiv_2001_07146.IntervalMatrix
public import Papers.arxiv_2001_07146.MeanValueBounds
public import Papers.arxiv_2001_07146.Sensitivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Simplest and Modified PPS-Methods (`ILSQ-PPS`)

This module formalizes Sections 3.2.4, 4.3, and 4.4 of Shary and Moradi (*Solving interval linear
least squares problems by PPS-methods*, `arXiv:2001.07146`) under standard Lean axioms:

1. **Simplest PPS-method (`Table 1`, eq. `\eqref{Triple}`)**:
   Worklist triples `PPSSimpleRecord` `(Q, r, υ)`, widest-element target selection
   (`maxWidthSystem`, `chooseMaxWidthTarget`), sorted worklist insertion (`insertSortedSimple`),
   single subdivision step `ppsSimpleStep`, and finite-horizon execution `ppsSimpleRun` (with the
   repaired loop guard `ε < maxWidthSystem` and repaired second descendant bound `υ''`), together
   with soundness, monotonicity, and minimizer-coverage invariants (`PPSSimpleInvariant`), plus
   concrete counterexamples refuting the literal `max_width ≤ ε` loop guard and the
   `(Q'', r'', υ')` typo.
2. **Constructive inverse matrix enclosure (`invMatrixEncl`)**:
   Solving `E.encl Q (singletonVec (Pi.single j 1))` column-by-column to enclose `{ M⁻¹ | M ∈ Q,
   M = Mᵀ }`, with soundness (`mem_inv_of_invMatrixEncl`), inclusion monotonicity
   (`invMatrixEncl_mono`), and universal instantiations for `cramerEnclosureMethod` and
   `symHullEnclosureMethod`.
3. **Modified PPS-method (`Table 2`) and `ILSQ-PPS`**:
   Worklist cleaning (`cleanWorklist`, eq. `\eqref{UnpromisIneq}`), five-field records
   `PPSModRecord` `(Q, r, υ, Y, x)`, derivative-weighted subdivision (`chooseMaxDerivTarget`),
   midpoint upper-bound pruning (`ω ← min ω μ`), single step `ppsModStep`, loop `ppsModRun`,
   invariant preservation (`PPSModInvariant`), non-vacuous execution on `(symExMatrix, symExRhs)`,
   a counterexample to the repeated `Y' ⊇ (Q')⁻¹` typo, and end-to-end soundness of `ilsqPpsRun`
   for `lsqSolSet A b`.

## Main declarations

- `PPSSimpleRecord`, `maxWidthSystem`, `chooseMaxWidthTarget`, `insertSortedSimple`,
  `ppsSimpleStep`, `ppsSimpleRun`, `PPSSimpleInvariant`, `ppsSimpleInit_invariant`,
  `ppsSimpleStep_invariant`, `ppsSimpleRun_invariant`,
  `exists_counterexample_do_while_le_eps`, `exists_counterexample_ppsSimple_typo_upsilon_prime`.
- `invMatrixEncl`, `invMatrixEncl_eq_some_iff`, `mem_inv_of_invMatrixEncl`, `invMatrixEncl_mono`,
  `invMatrixEncl_cramer_isSome`, `invMatrixEncl_symHull_isSome`.
- `PPSModRecord`, `chooseMaxDerivTarget`, `insertSortedMod`, `cleanWorklist`, `ppsModStep`,
  `ppsModRun`, `PPSModInvariant`, `ppsModInit_invariant`, `ppsModStep_invariant`,
  `ppsModRun_invariant`, `ppsModStep_symEx_isSome`,
  `exists_counterexample_table2_repeated_invEncl`, `ilsqPpsRun`, `ilsqPpsRun_sound_for_lsqSolSet`,
  `ilsqPpsRun_symHull_sound`.

## Source correspondence

From `SharyMoradi-IntervalLSQ-PPS.tex`:
- Section 3.2.4 (lines 1113–1242), Table 1 and `\eqref{Triple}`: `PPSSimpleRecord`,
  `maxWidthSystem`, `chooseMaxWidthTarget`, `insertSortedSimple`, `ppsSimpleStep`, `ppsSimpleRun`,
  `PPSSimpleInvariant`, `ppsSimpleRun_invariant`, `exists_counterexample_do_while_le_eps`,
  `exists_counterexample_ppsSimple_typo_upsilon_prime`.
- Section 4.3 (lines 1607–1667), `\eqref{UnpromisIneq}` and midpoint upper bound:
  `cleanWorklist`, `cleanWorklist_preserves_minimizer`.
- Section 4.4 (lines 1671–1808), Table 2 and `ILSQ-PPS`:
  `invMatrixEncl`, `PPSModRecord`, `chooseMaxDerivTarget`, `ppsModStep`, `ppsModRun`,
  `PPSModInvariant`, `ppsModRun_invariant`, `ppsModStep_symEx_isSome`,
  `exists_counterexample_table2_repeated_invEncl`, `ilsqPpsRun`, `ilsqPpsRun_sound_for_lsqSolSet`.

## Formalization Notes

- Table 1 (line 1143) and Table 2 (line 1710) write the loop condition `DO WHILE (max_width ≤ ε)`
  instead of `max_width > ε`, causing immediate termination whenever the initial system has
  maximum element width `> ε` (witnessed in `exists_counterexample_do_while_le_eps`).
- Table 1 (line 1168) writes `(Q'', r'', υ')` instead of `(Q'', r'', υ'')`, which can insert an
  invalid lower bound exceeding the minimum over `(Q'', r'')` (witnessed in
  `exists_counterexample_ppsSimple_typo_upsilon_prime`).
- Table 2 (line 1750) writes `Y' ⊇ (Q')⁻¹ and Y' ⊇ (Q')⁻¹` instead of `Y'' ⊇ (Q'')⁻¹` for the
  second descendant (witnessed in `exists_counterexample_table2_repeated_invEncl`).
-/

@[expose] public section

namespace Papers.arxiv_2001_07146

open Matrix NumericalAnalysis

/-! ### Shared descendant coverage and sorted-list helpers -/

section CoverageHelpers

private lemma inv_mulVec_mem_symSolSet {n : Type*} [Fintype n] [DecidableEq n]
    {Q : IntervalMatrix n n} {r : IntervalVec n} {M : Matrix n n ℝ} {v : n → ℝ}
    (hM : Q.mem M) (hMsym : M.IsSymm) (hMunit : IsUnit M) (hv : r.mem v) :
    M⁻¹ *ᵥ v ∈ symSolSet Q r := by
  refine ⟨M, v, hM, hv, hMsym, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hMunit),
    Matrix.one_mulVec]

private lemma applySubdiv_covers_bound {n : Type*} [Fintype n] [DecidableEq n]
    {Q : IntervalMatrix n n} {r : IntervalVec n}
    (hQ : Q.IsSymmetric) (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M)
    (t : SubdivTarget n) (ν : n) {l_bound : ℝ}
    (hcov : ∃ x ∈ symSolSet Q r, x ν ≤ l_bound) :
    (∃ x ∈ symSolSet (applySubdivLeft Q r t).1 (applySubdivLeft Q r t).2, x ν ≤ l_bound) ∨
      (∃ x ∈ symSolSet (applySubdivRight Q r t).1 (applySubdivRight Q r t).2, x ν ≤ l_bound) := by
  obtain ⟨M, v, hM, hMsym, hv_corner, hl⟩ := exists_rhs_corner_isLeast_symSolSet Q hQ hreg r ν
  obtain ⟨x, hx, hx_le⟩ := hcov
  have hm_le : (M⁻¹ *ᵥ v) ν ≤ l_bound := (hl.2 ⟨x, hx, rfl⟩).trans hx_le
  have hMunit : IsUnit M := hreg M hM hMsym
  cases t with
  | matrixEntry k l =>
    rcases mem_halveSymLeft_or_right hM hMsym k l with hL | hR
    · exact Or.inl
        ⟨M⁻¹ *ᵥ v, inv_mulVec_mem_symSolSet hL hMsym hMunit (IntervalVec.IsCorner.mem hv_corner),
          hm_le⟩
    · exact Or.inr
        ⟨M⁻¹ *ᵥ v, inv_mulVec_mem_symSolSet hR hMsym hMunit (IntervalVec.IsCorner.mem hv_corner),
          hm_le⟩
  | rhsEntry k =>
    rcases mem_splitRhsLeft_or_right_of_corner hv_corner k with hL | hR
    · exact Or.inl ⟨M⁻¹ *ᵥ v, inv_mulVec_mem_symSolSet hM hMsym hMunit hL, hm_le⟩
    · exact Or.inr ⟨M⁻¹ *ᵥ v, inv_mulVec_mem_symSolSet hM hMsym hMunit hR, hm_le⟩

private lemma head?_exists_of_ne_nil {α : Type*} {L : List α} (h : L ≠ []) :
    ∃ x, L.head? = some x :=
  match L with
  | [] => absurd rfl h
  | x :: _ => ⟨x, rfl⟩

end CoverageHelpers

/-! ### The simplest PPS-method (Table 1) -/

section SimplestPPS

/-- Worklist record `(Q, r, υ)` used by the simplest PPS-method. -/
@[ext]
structure PPSSimpleRecord (n : Type*) where
  /-- Symmetric interval matrix `Q` of the subproblem. -/
  mat : IntervalMatrix n n
  /-- Interval right-hand side vector `r` of the subproblem. -/
  rhs : IntervalVec n
  /-- Computed lower endpoint estimate `υ = (Encl(Q, r)_ν).lo`. -/
  est : ℝ

/-- Maximum width across all matrix entries and right-hand side components of `(Q, r)`. -/
noncomputable def maxWidthSystem {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (subdivWidth Q r)

/-- Definitional formula for `maxWidthSystem`. -/
theorem maxWidthSystem_def {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) :
    maxWidthSystem Q r = Finset.univ.sup' Finset.univ_nonempty (subdivWidth Q r) := rfl

/-- Every subdivision target width is bounded above by `maxWidthSystem Q r`. -/
theorem subdivWidth_le_maxWidthSystem {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) (s : SubdivTarget n) :
    subdivWidth Q r s ≤ maxWidthSystem Q r :=
  Finset.le_sup' (subdivWidth Q r) (Finset.mem_univ s)

/-- `maxWidthSystem Q r` is always nonnegative. -/
theorem maxWidthSystem_nonneg {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) : 0 ≤ maxWidthSystem Q r :=
  (subdivWidth_nonneg Q r (Classical.arbitrary (SubdivTarget n))).trans
    (subdivWidth_le_maxWidthSystem Q r _)

/-- Canonical widest-element subdivision target `s` maximizing `subdivWidth Q r`. -/
noncomputable def chooseMaxWidthTarget {n : Type*} [Finite n] [Nonempty n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) : SubdivTarget n :=
  Classical.choose (exists_max_subdivWidth Q r)

/-- Maximality specification for `chooseMaxWidthTarget`. -/
theorem subdivWidth_le_chooseMaxWidthTarget {n : Type*} [Finite n] [Nonempty n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) (s : SubdivTarget n) :
    subdivWidth Q r s ≤ subdivWidth Q r (chooseMaxWidthTarget Q r) :=
  Classical.choose_spec (exists_max_subdivWidth Q r) s

/-- The width of `chooseMaxWidthTarget Q r` equals `maxWidthSystem Q r`. -/
theorem subdivWidth_chooseMaxWidthTarget_eq {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (Q : IntervalMatrix n n) (r : IntervalVec n) :
    subdivWidth Q r (chooseMaxWidthTarget Q r) = maxWidthSystem Q r := by
  refine le_antisymm (subdivWidth_le_maxWidthSystem Q r _) ?_
  exact Finset.sup'_le _ _ fun s _ ↦ subdivWidth_le_chooseMaxWidthTarget Q r s

/-- Insert a record `rec` into a worklist `L`, maintaining ascending order by `est`. -/
noncomputable def insertSortedSimple {n : Type*} (rec : PPSSimpleRecord n) :
    List (PPSSimpleRecord n) → List (PPSSimpleRecord n)
  | [] => [rec]
  | hd :: tl => if rec.est ≤ hd.est then rec :: hd :: tl else hd :: insertSortedSimple rec tl

/-- Membership characterization for `insertSortedSimple`. -/
@[simp, grind =] theorem mem_insertSortedSimple_iff {n : Type*}
    (rec x : PPSSimpleRecord n) (L : List (PPSSimpleRecord n)) :
    x ∈ insertSortedSimple rec L ↔ x = rec ∨ x ∈ L := by
  induction L with
  | nil => simp [insertSortedSimple]
  | cons hd tl ih =>
    rw [insertSortedSimple]
    split_ifs with hle
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      tauto

/-- `insertSortedSimple` always produces a nonempty list. -/
theorem insertSortedSimple_ne_nil {n : Type*} (rec : PPSSimpleRecord n)
    (L : List (PPSSimpleRecord n)) : insertSortedSimple rec L ≠ [] := by
  cases L with
  | nil => simp [insertSortedSimple]
  | cons hd tl => rw [insertSortedSimple]; split_ifs <;> simp

/-- `insertSortedSimple` preserves ascending order by `est`. -/
theorem pairwise_insertSortedSimple {n : Type*} (rec : PPSSimpleRecord n)
    {L : List (PPSSimpleRecord n)} (hL : L.Pairwise (fun a b ↦ a.est ≤ b.est)) :
    (insertSortedSimple rec L).Pairwise (fun a b ↦ a.est ≤ b.est) := by
  induction L with
  | nil => simp [insertSortedSimple]
  | cons hd tl ih =>
    rw [insertSortedSimple]
    split_ifs with hle
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hL⟩
      rcases List.mem_cons.mp hy with rfl | hy_tl
      · exact hle
      · exact hle.trans ((List.pairwise_cons.mp hL).1 y hy_tl)
    · have hlt : hd.est ≤ rec.est := (lt_of_not_ge hle).le
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih (List.pairwise_cons.mp hL).2⟩
      rw [mem_insertSortedSimple_iff] at hy
      rcases hy with rfl | hy_tl
      · exact hlt
      · exact (List.pairwise_cons.mp hL).1 y hy_tl

/-- Single branch-and-bound step of the simplest PPS-method:
pops the leading record `hd`, selects the widest element `t`, generates symmetric/endpoint
descendants `(Q', r')` and `(Q'', r'')`, computes `υ' = (XL ν).lo` and `υ'' = (XR ν).lo`,
and inserts `(Q', r', υ')` and `(Q'', r'', υ'')` in ascending order of `est`. -/
noncomputable def ppsSimpleStep {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (E : BasicEnclosureMethod n) (ν : n) (L : List (PPSSimpleRecord n)) :
    Option (List (PPSSimpleRecord n)) :=
  match L with
  | [] => none
  | hd :: tl =>
    let t := chooseMaxWidthTarget hd.mat hd.rhs
    let descL := applySubdivLeft hd.mat hd.rhs t
    let descR := applySubdivRight hd.mat hd.rhs t
    match E.encl descL.1 descL.2, E.encl descR.1 descR.2 with
    | some XL, some XR =>
      let rL : PPSSimpleRecord n := ⟨descL.1, descL.2, (XL ν).lo⟩
      let rR : PPSSimpleRecord n := ⟨descR.1, descR.2, (XR ν).lo⟩
      some (insertSortedSimple rR (insertSortedSimple rL tl))
    | _, _ => none

/-- Bounded-fuel loop of the simplest PPS-method with repaired stopping condition
`maxWidthSystem hd.mat hd.rhs > ε`. -/
noncomputable def ppsSimpleRun {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (E : BasicEnclosureMethod n) (ν : n) (ε : ℝ) :
    ℕ → List (PPSSimpleRecord n) → Option (List (PPSSimpleRecord n))
  | 0, L => some L
  | k + 1, L =>
    match L with
    | [] => none
    | hd :: _ =>
      if ε < maxWidthSystem hd.mat hd.rhs then
        match ppsSimpleStep E ν L with
        | some L' => ppsSimpleRun E ν ε k L'
        | none => none
      else some L

/-- Worklist invariant for the simplest PPS-method on symmetric regular system `(A, b)` at
coordinate `ν` with minimum value `l_min`. -/
def PPSSimpleInvariant {n : Type*} [Fintype n] [DecidableEq n]
    (A : IntervalMatrix n n) (b : IntervalVec n) (E : BasicEnclosureMethod n) (ν : n)
    (l_min : ℝ) (L : List (PPSSimpleRecord n)) : Prop :=
  L ≠ [] ∧
  L.Pairwise (fun a b ↦ a.est ≤ b.est) ∧
  (∀ rec ∈ L,
    rec.mat.IsSymmetric ∧ rec.mat.Subset A ∧ rec.rhs.Subset b ∧
      ∃ X : IntervalVec n, E.encl rec.mat rec.rhs = some X ∧ rec.est = (X ν).lo) ∧
  (∃ rec ∈ L, ∃ x ∈ symSolSet rec.mat rec.rhs, x ν ≤ l_min)

/-- Every record in a valid `PPSSimpleInvariant` worklist has `hd.est ≤ l_min` at the leading
record `hd`. -/
theorem head_est_le_of_ppsSimpleInvariant {n : Type*} [Fintype n] [DecidableEq n]
    {A : IntervalMatrix n n} {b : IntervalVec n} {E : BasicEnclosureMethod n} {ν : n}
    {l_min : ℝ} {L : List (PPSSimpleRecord n)}
    (hinv : PPSSimpleInvariant A b E ν l_min L) {hd : PPSSimpleRecord n}
    (hhead : L.head? = some hd) : hd.est ≤ l_min := by
  obtain ⟨_, hsorted, hsound, rec_cov, hcov_mem, x, hx_sol, hx_le⟩ := hinv
  have hhd_le : hd.est ≤ rec_cov.est := by
    cases L with
    | nil => simp at hhead
    | cons a tl =>
      obtain rfl := Option.some.inj hhead
      rcases List.mem_cons.mp hcov_mem with rfl | htl
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsorted).1 rec_cov htl
  obtain ⟨X, hX, hest⟩ := (hsound rec_cov hcov_mem).2.2.2
  have hsound_rec : rec_cov.est ≤ x ν := by
    rw [hest]
    exact (E.sound hX hx_sol ν).1
  exact hhd_le.trans (hsound_rec.trans hx_le)

/-- Initialization of the simplest PPS-method preserves `PPSSimpleInvariant`. -/
theorem ppsSimpleInit_invariant {n : Type*} [Fintype n] [DecidableEq n]
    {A : IntervalMatrix n n} {b : IntervalVec n} {E : BasicEnclosureMethod n} {ν : n}
    (hA : A.IsSymmetric) {X₀ : IntervalVec n} (hX₀ : E.encl A b = some X₀)
    {l_min : ℝ} (hl : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) l_min) :
    PPSSimpleInvariant A b E ν l_min [⟨A, b, (X₀ ν).lo⟩] := by
  obtain ⟨x, hx, rfl⟩ := hl.1
  refine ⟨by simp, List.pairwise_singleton _ _, fun rec hrec ↦ ?_,
    ⟨⟨A, b, (X₀ ν).lo⟩, List.mem_singleton_self _, x, hx, le_rfl⟩⟩
  rw [List.mem_singleton] at hrec
  subst hrec
  exact ⟨hA, IntervalMatrix.subset_refl A, IntervalVec.subset_refl b, X₀, hX₀, rfl⟩

/-- `ppsSimpleStep` preserves `PPSSimpleInvariant` and monotonically does not decrease the
leading lower bound. -/
theorem ppsSimpleStep_invariant {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {A : IntervalMatrix n n} {b : IntervalVec n} {E : BasicEnclosureMethod n} {ν : n}
    (hreg : ∀ M : Matrix n n ℝ, A.mem M → M.IsSymm → IsUnit M)
    {l_min : ℝ} {L : List (PPSSimpleRecord n)}
    (hinv : PPSSimpleInvariant A b E ν l_min L) :
    ∃ L' : List (PPSSimpleRecord n),
      ppsSimpleStep E ν L = some L' ∧
      PPSSimpleInvariant A b E ν l_min L' ∧
      (∀ hd hd', L.head? = some hd → L'.head? = some hd' → hd.est ≤ hd'.est) := by
  rcases hinv with ⟨hne, hsorted, hsound, rec_cov, hcov_mem, x, hx_sol, hx_le⟩
  cases L with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    have hhd_sound := hsound hd List.mem_cons_self
    rcases hhd_sound with ⟨hhd_sym, hhd_subQ, hhd_subr, X, hX, hhd_est⟩
    have hreg_hd : ∀ M : Matrix n n ℝ, hd.mat.mem M → M.IsSymm → IsUnit M :=
      fun M hM hsym ↦ hreg M (IntervalMatrix.mem_of_subset hhd_subQ hM) hsym
    let t := chooseMaxWidthTarget hd.mat hd.rhs
    have hdesc := applySubdiv_descendant_bound E hhd_sym hreg_hd hX t ν
    dsimp only at hdesc
    rcases hdesc with ⟨hL_sym, hR_sym, hL_subQ, hL_subr, hR_subQ, hR_subr,
      XL, XR, _, hXL, hXR, -, hmono, -⟩
    have hhd_le_L : hd.est ≤ (XL ν).lo := by
      rw [hhd_est]
      exact hmono.trans (min_le_left _ _)
    have hhd_le_R : hd.est ≤ (XR ν).lo := by
      rw [hhd_est]
      exact hmono.trans (min_le_right _ _)
    let descL := applySubdivLeft hd.mat hd.rhs t
    let descR := applySubdivRight hd.mat hd.rhs t
    let rL : PPSSimpleRecord n := ⟨descL.1, descL.2, (XL ν).lo⟩
    let rR : PPSSimpleRecord n := ⟨descR.1, descR.2, (XR ν).lo⟩
    let L' := insertSortedSimple rR (insertSortedSimple rL tl)
    have hstep_eq : ppsSimpleStep E ν (hd :: tl) = some L' := by
      change (match E.encl descL.1 descL.2, E.encl descR.1 descR.2 with
        | some XL', some XR' =>
          some (insertSortedSimple ⟨descR.1, descR.2, (XR' ν).lo⟩
            (insertSortedSimple ⟨descL.1, descL.2, (XL' ν).lo⟩ tl))
        | _, _ => none) = some L'
      rw [hXL, hXR]
    have hne' : L' ≠ [] := insertSortedSimple_ne_nil rR _
    have hsorted' : L'.Pairwise (fun a b ↦ a.est ≤ b.est) :=
      pairwise_insertSortedSimple rR
        (pairwise_insertSortedSimple rL (List.pairwise_cons.mp hsorted).2)
    have hsound' : ∀ rec ∈ L',
        rec.mat.IsSymmetric ∧ rec.mat.Subset A ∧ rec.rhs.Subset b ∧
          ∃ X' : IntervalVec n, E.encl rec.mat rec.rhs = some X' ∧ rec.est = (X' ν).lo := by
      intro rec hrec
      simp only [L', mem_insertSortedSimple_iff] at hrec
      rcases hrec with rfl | rfl | htl
      · exact ⟨hR_sym, IntervalMatrix.subset_trans hR_subQ hhd_subQ,
          IntervalVec.subset_trans hR_subr hhd_subr, XR, hXR, rfl⟩
      · exact ⟨hL_sym, IntervalMatrix.subset_trans hL_subQ hhd_subQ,
          IntervalVec.subset_trans hL_subr hhd_subr, XL, hXL, rfl⟩
      · exact hsound rec (List.mem_cons_of_mem _ htl)
    have hcov' : ∃ rec ∈ L', ∃ x' ∈ symSolSet rec.mat rec.rhs, x' ν ≤ l_min := by
      rcases List.mem_cons.mp hcov_mem with rfl | htl
      · rcases applySubdiv_covers_bound hhd_sym hreg_hd t ν ⟨x, hx_sol, hx_le⟩ with hL | hR
        · refine ⟨rL, ?_, hL⟩
          simp [L', mem_insertSortedSimple_iff]
        · refine ⟨rR, ?_, hR⟩
          simp [L', mem_insertSortedSimple_iff]
      · refine ⟨rec_cov, ?_, x, hx_sol, hx_le⟩
        simp [L', mem_insertSortedSimple_iff, htl]
    refine ⟨L', hstep_eq, ⟨hne', hsorted', hsound', hcov'⟩, ?_⟩
    intro hd0 hd' h0 h'
    obtain rfl := Option.some.inj h0
    have hhd'_mem : hd' ∈ L' := List.mem_of_head? h'
    simp only [L', mem_insertSortedSimple_iff] at hhd'_mem
    rcases hhd'_mem with rfl | rfl | htl
    · exact hhd_le_R
    · exact hhd_le_L
    · exact (List.pairwise_cons.mp hsorted).1 hd' htl

/-- Fuel-bounded execution of `ppsSimpleRun` always succeeds from a valid state, preserves
`PPSSimpleInvariant`, and maintains `hd_init.est ≤ hd_final.est ≤ l_min`. -/
theorem ppsSimpleRun_invariant {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {A : IntervalMatrix n n} {b : IntervalVec n} {E : BasicEnclosureMethod n} {ν : n}
    (hreg : ∀ M : Matrix n n ℝ, A.mem M → M.IsSymm → IsUnit M) (ε : ℝ) (fuel : ℕ)
    {l_min : ℝ} {L : List (PPSSimpleRecord n)}
    (hinv : PPSSimpleInvariant A b E ν l_min L) :
    ∃ L' : List (PPSSimpleRecord n),
      ppsSimpleRun E ν ε fuel L = some L' ∧
      PPSSimpleInvariant A b E ν l_min L' ∧
      (∀ hd hd', L.head? = some hd → L'.head? = some hd' → hd.est ≤ hd'.est) ∧
      (∀ hd', L'.head? = some hd' → hd'.est ≤ l_min) := by
  induction fuel generalizing L with
  | zero =>
    refine ⟨L, rfl, hinv, fun _ _ h1 h2 ↦ ?_,
      fun hd' h' ↦ head_est_le_of_ppsSimpleInvariant hinv h'⟩
    rw [h1] at h2; obtain rfl := Option.some.inj h2; exact le_rfl
  | succ k ih =>
    cases L with
    | nil => exact absurd rfl hinv.1
    | cons hd tl =>
      by_cases hgt : ε < maxWidthSystem hd.mat hd.rhs
      · obtain ⟨L₁, hstep, hinv₁, hmono₁⟩ := ppsSimpleStep_invariant hreg hinv
        obtain ⟨L', hrun', hinv', hmono', hle'⟩ := ih hinv₁
        have hrun_eq : ppsSimpleRun E ν ε (k + 1) (hd :: tl) = some L' := by
          simp only [ppsSimpleRun, hgt, ↓reduceIte, hstep, hrun']
        refine ⟨L', hrun_eq, hinv', fun hd0 hd' h0 h' ↦ ?_, hle'⟩
        obtain ⟨hd₁, h1⟩ := head?_exists_of_ne_nil hinv₁.1
        exact (hmono₁ hd0 hd₁ h0 h1).trans (hmono' hd₁ hd' h1 h')
      · have hrun_eq : ppsSimpleRun E ν ε (k + 1) (hd :: tl) = some (hd :: tl) := by
          simp only [ppsSimpleRun, hgt, ↓reduceIte]
        refine ⟨hd :: tl, hrun_eq, hinv, fun _ _ h0 h' ↦ ?_,
          fun hd' h' ↦ head_est_le_of_ppsSimpleInvariant hinv h'⟩
        rw [h0] at h'
        obtain rfl := Option.some.inj h'
        exact le_rfl

/-- **Counterexample to the literal `DO WHILE (max_width ≤ ε)` loop guard**:
there exists a symmetric regular `1 × 1` interval system with `maxWidthSystem Q r = 1 > ε = 1 / 4`
for which the literal `max_width ≤ ε` condition is false at iteration 0 (terminating without any
subdivision even though the width exceeds `ε`), whereas the repaired `ε < maxWidthSystem` condition
enters the subdivision step. -/
theorem exists_counterexample_do_while_le_eps :
    ∃ (Q : IntervalMatrix (Fin 1) (Fin 1)) (r : IntervalVec (Fin 1)) (ε : ℝ),
      0 < ε ∧ Q.IsSymmetric ∧
      (∀ M : Matrix (Fin 1) (Fin 1) ℝ, Q.mem M → M.IsSymm → IsUnit M) ∧
      ¬ (maxWidthSystem Q r ≤ ε) ∧ ε < maxWidthSystem Q r := by
  let Q : IntervalMatrix (Fin 1) (Fin 1) := Matrix.of ![ ![⟨1, 2, by norm_num⟩] ]
  let r : IntervalVec (Fin 1) := ![RealInterval.singleton 1]
  have hQ : Q.IsSymmetric := fun i j ↦ by fin_cases i; fin_cases j; rfl
  have hreg : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, Q.mem M → M.IsSymm → IsUnit M := by
    intro M hM _
    have h00 : 1 ≤ M 0 0 ∧ M 0 0 ≤ 2 := by simpa [Q, RealInterval.mem_def] using hM 0 0
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    exact Ne.isUnit (by linarith)
  have hwid : 1 ≤ maxWidthSystem Q r := by
    have hs := subdivWidth_le_maxWidthSystem Q r (SubdivTarget.matrixEntry 0 0)
    have h1 : subdivWidth Q r (SubdivTarget.matrixEntry 0 0) = 1 := by
      change (Q 0 0).wid = 1
      simp [Q, RealInterval.wid_def]
      norm_num
    linarith
  exact ⟨Q, r, 1 / 4, by norm_num, hQ, hreg, by linarith, by linarith⟩

/-- **Counterexample to the erroneous `(Q'', r'', υ')` descendant-record assignment**:
when splitting `[1, 2] x = [1, 1]` into `[1, 3 / 2]` and `[3 / 2, 2]`, assigning `υ'` (`2 / 3`)
to the right descendant `(Q'', r'')` produces a lower bound strictly larger than `min { x 0 |
x ∈ symSolSet Q'' r } = 1 / 2`. -/
theorem exists_counterexample_ppsSimple_typo_upsilon_prime :
    ∃ (Q : IntervalMatrix (Fin 1) (Fin 1)) (r : IntervalVec (Fin 1)) (X' X'' : IntervalVec (Fin 1))
      (l'' : ℝ),
      Q.IsSymmetric ∧
      (∀ M : Matrix (Fin 1) (Fin 1) ℝ, Q.mem M → M.IsSymm → IsUnit M) ∧
      (symHullEnclosureMethod (Fin 1)).encl (halveSymLeft Q 0 0) r = some X' ∧
      (symHullEnclosureMethod (Fin 1)).encl (halveSymRight Q 0 0) r = some X'' ∧
      IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' symSolSet (halveSymRight Q 0 0) r) l'' ∧
      (X'' 0).lo = l'' ∧ l'' < (X' 0).lo := by
  let Q : IntervalMatrix (Fin 1) (Fin 1) := Matrix.of ![ ![⟨1, 2, by norm_num⟩] ]
  let r : IntervalVec (Fin 1) := ![RealInterval.singleton 1]
  have hQ : Q.IsSymmetric := fun i j ↦ by fin_cases i; fin_cases j; rfl
  have hreg : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, Q.mem M → M.IsSymm → IsUnit M := by
    intro M hM _
    have h00 : 1 ≤ M 0 0 ∧ M 0 0 ≤ 2 := by simpa [Q, RealInterval.mem_def] using hM 0 0
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    exact Ne.isUnit (by linarith)
  have hL_reg : ∀ M : Matrix (Fin 1) (Fin 1) ℝ,
      (halveSymLeft Q 0 0).mem M → M.IsSymm → IsUnit M :=
    fun M hM hs ↦ hreg M (IntervalMatrix.mem_of_subset (halveSymLeft_subset hQ 0 0) hM) hs
  have hR_reg : ∀ M : Matrix (Fin 1) (Fin 1) ℝ,
      (halveSymRight Q 0 0).mem M → M.IsSymm → IsUnit M :=
    fun M hM hs ↦ hreg M (IntervalMatrix.mem_of_subset (halveSymRight_subset hQ 0 0) hM) hs
  let E := symHullEnclosureMethod (Fin 1)
  have hX'_ex : ∃ X', E.encl (halveSymLeft Q 0 0) r = some X' :=
    ⟨_, symHullEncl_eq_some_iff.mpr ⟨⟨halveSymLeft_isSymmetric hQ 0 0, hL_reg⟩, rfl⟩⟩
  obtain ⟨X', hX'⟩ := hX'_ex
  have hX''_ex : ∃ X'', E.encl (halveSymRight Q 0 0) r = some X'' :=
    ⟨_, symHullEncl_eq_some_iff.mpr ⟨⟨halveSymRight_isSymmetric hQ 0 0, hR_reg⟩, rfl⟩⟩
  obtain ⟨X'', hX''⟩ := hX''_ex
  have hl' : IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' symSolSet (halveSymLeft Q 0 0) r) (2 / 3) := by
    refine ⟨⟨![2 / 3], ⟨Matrix.of ![ ![3 / 2] ], ![1], ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro i j; fin_cases i; fin_cases j
      have hlo : (Q 0 0).lo = 1 := rfl
      have hhi : (Q 0 0).hi = 2 := rfl
      simp [halveSymLeft_apply, RealInterval.mid_def, RealInterval.mem_def, hlo, hhi]; norm_num
    · intro i; fin_cases i; simp [r]
    · ext i j; fin_cases i; fin_cases j; rfl
    · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    · rintro y ⟨x, ⟨M, v, hM, hv, -, hMx⟩, rfl⟩
      have hM00 := hM 0 0
      have hlo : (Q 0 0).lo = 1 := rfl
      have hhi : (Q 0 0).hi = 2 := rfl
      simp only [halveSymLeft_apply, and_self, or_self, ↓reduceIte, RealInterval.mem_def,
        halveIntervalLeft_lo, halveIntervalLeft_hi, RealInterval.mid_def, hlo, hhi] at hM00
      have hv0 : v 0 = 1 := by simpa [r] using hv 0
      have hmul : M 0 0 * x 0 = 1 := by
        simpa [Matrix.mulVec, dotProduct, hv0] using congrFun hMx 0
      nlinarith [hM00.1, hM00.2]
  have hl'' : IsLeast ((fun x : Fin 1 → ℝ ↦ x 0) '' symSolSet (halveSymRight Q 0 0) r) (1 / 2) := by
    refine ⟨⟨![1 / 2], ⟨Matrix.of ![ ![2] ], ![1], ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro i j; fin_cases i; fin_cases j
      have hlo : (Q 0 0).lo = 1 := rfl
      have hhi : (Q 0 0).hi = 2 := rfl
      simp [halveSymRight_apply, RealInterval.mid_def, RealInterval.mem_def, hlo, hhi]; norm_num
    · intro i; fin_cases i; simp [r]
    · ext i j; fin_cases i; fin_cases j; rfl
    · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    · rintro y ⟨x, ⟨M, v, hM, hv, -, hMx⟩, rfl⟩
      have hM00 := hM 0 0
      have hlo : (Q 0 0).lo = 1 := rfl
      have hhi : (Q 0 0).hi = 2 := rfl
      simp only [halveSymRight_apply, and_self, or_self, ↓reduceIte, RealInterval.mem_def,
        halveIntervalRight_lo, halveIntervalRight_hi, RealInterval.mid_def, hlo, hhi] at hM00
      have hv0 : v 0 = 1 := by simpa [r] using hv 0
      have hmul : M 0 0 * x 0 = 1 := by
        simpa [Matrix.mulVec, dotProduct, hv0] using congrFun hMx 0
      nlinarith [hM00.1, hM00.2]
  have hX'_lo : (X' 0).lo = 2 / 3 := by
    obtain ⟨_, rfl⟩ := symHullEncl_eq_some_iff.mp hX'
    rw [intervalHull_lo]
    exact hl'.csInf_eq
  have hX''_lo : (X'' 0).lo = 1 / 2 := by
    obtain ⟨_, rfl⟩ := symHullEncl_eq_some_iff.mp hX''
    rw [intervalHull_lo]
    exact hl''.csInf_eq
  refine ⟨Q, r, X', X'', 1 / 2, hQ, hreg, hX', hX'', hl'', hX''_lo, ?_⟩
  rw [hX'_lo]; norm_num

end SimplestPPS

/-! ### Constructive inverse matrix enclosure (`invMatrixEncl`) -/

section InverseMatrixEnclosure

/-- Constructive interval enclosure of `{ M⁻¹ | M ∈ Q, M = Mᵀ }` obtained by calling `E.encl` on
each standard basis right-hand side vector `Pi.single j 1`. -/
noncomputable def invMatrixEncl {n : Type*} [Fintype n] [DecidableEq n]
    (E : BasicEnclosureMethod n) (Q : IntervalMatrix n n) : Option (Matrix n n RealInterval) :=
  if h : ∀ j : n, (E.encl Q (IntervalVec.singletonVec (Pi.single j 1))).isSome then
    some (Matrix.of fun i j ↦
      (E.encl Q (IntervalVec.singletonVec (Pi.single j 1))).get (h j) i)
  else none

/-- Characterization of when `invMatrixEncl E Q = some Y`. -/
theorem invMatrixEncl_eq_some_iff {n : Type*} [Fintype n] [DecidableEq n]
    (E : BasicEnclosureMethod n) (Q : IntervalMatrix n n) (Y : Matrix n n RealInterval) :
    invMatrixEncl E Q = some Y ↔
      ∀ j : n, ∃ col : IntervalVec n,
        E.encl Q (IntervalVec.singletonVec (Pi.single j 1)) = some col ∧
          ∀ i : n, Y i j = col i := by
  unfold invMatrixEncl
  split_ifs with h
  · constructor
    · intro hY j
      obtain rfl := Option.some.inj hY
      exact ⟨_, (Option.some_get (h j)).symm, fun _ ↦ rfl⟩
    · intro hcol
      congr 1
      apply Matrix.ext
      intro i j
      obtain ⟨col, hcol_eq, hcol_val⟩ := hcol j
      rw [hcol_val i]
      have hget : (E.encl Q (IntervalVec.singletonVec (Pi.single j 1))).get (h j) = col :=
        Option.some.inj ((Option.some_get (h j)).trans hcol_eq)
      simp [hget]
  · constructor
    · intro hY; simp at hY
    · intro hcol
      exfalso
      apply h
      intro j
      obtain ⟨col, hcol_eq, _⟩ := hcol j
      simp [hcol_eq]

/-- Soundness of `invMatrixEncl`: if `invMatrixEncl E Q = some Y`, then `M⁻¹ i j ∈ Y i j` for
every symmetric invertible real matrix `M ∈ Q`. -/
theorem mem_inv_of_invMatrixEncl {n : Type*} [Fintype n] [DecidableEq n]
    {E : BasicEnclosureMethod n} {Q : IntervalMatrix n n} {Y : Matrix n n RealInterval}
    (hY : invMatrixEncl E Q = some Y) {M : Matrix n n ℝ}
    (hM : Q.mem M) (hMsym : M.IsSymm) (hMunit : IsUnit M) (i j : n) :
    (Y i j).mem (M⁻¹ i j) := by
  obtain ⟨col, hcol, hval⟩ := (invMatrixEncl_eq_some_iff E Q Y).mp hY j
  rw [hval i]
  have hsol : M⁻¹ *ᵥ Pi.single j (1 : ℝ) ∈ symSolSet Q (IntervalVec.singletonVec (Pi.single j 1)) :=
    inv_mulVec_mem_symSolSet hM hMsym hMunit (by simp)
  have hmem := E.sound hcol hsol i
  have hcoord : (M⁻¹ *ᵥ Pi.single j (1 : ℝ)) i = M⁻¹ i j := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rwa [hcoord] at hmem

/-- Inclusion monotonicity of `invMatrixEncl` along symmetric submatrices. -/
theorem invMatrixEncl_mono {n : Type*} [Fintype n] [DecidableEq n]
    {E : BasicEnclosureMethod n} {Q' Q : IntervalMatrix n n} {Y : Matrix n n RealInterval}
    (hQ' : Q'.IsSymmetric) (hQ : Q.IsSymmetric) (hsub : Q'.Subset Q)
    (hY : invMatrixEncl E Q = some Y) :
    ∃ Y' : Matrix n n RealInterval,
      invMatrixEncl E Q' = some Y' ∧
      ∀ i j, (Y i j).lo ≤ (Y' i j).lo ∧ (Y' i j).hi ≤ (Y i j).hi := by
  have hcol : ∀ j : n, ∃ col' : IntervalVec n,
      E.encl Q' (IntervalVec.singletonVec (Pi.single j 1)) = some col' ∧
      ∃ col : IntervalVec n,
        E.encl Q (IntervalVec.singletonVec (Pi.single j 1)) = some col ∧
        col'.Subset col ∧ ∀ i : n, Y i j = col i := by
    intro j
    obtain ⟨col, hcol_eq, hcol_val⟩ := (invMatrixEncl_eq_some_iff E Q Y).mp hY j
    obtain ⟨col', hcol'_eq, hsub_col⟩ :=
      E.mono hQ' hQ hsub (IntervalVec.subset_refl _) hcol_eq
    exact ⟨col', hcol'_eq, col, hcol_eq, hsub_col, hcol_val⟩
  choose col' hcol' col hcol hsub_col hval using hcol
  refine ⟨Matrix.of fun i j ↦ col' j i, (invMatrixEncl_eq_some_iff E Q' _).mpr ?_, fun i j ↦ ?_⟩
  · intro j; exact ⟨col' j, hcol' j, fun _ ↦ rfl⟩
  · simp only [Matrix.of_apply, hval j i]
    exact hsub_col j i

/-- `invMatrixEncl` succeeds for `cramerEnclosureMethod` whenever `0 ∉ intervalDet Q`. -/
theorem invMatrixEncl_cramer_isSome {n : Type*} [Fintype n] [DecidableEq n]
    {Q : IntervalMatrix n n} (hdet : ¬ (intervalDet Q).mem 0) :
    (invMatrixEncl (cramerEnclosureMethod n) Q).isSome := by
  have hmem : ∀ j : n,
      ∃ col : IntervalVec n,
        (cramerEnclosureMethod n).encl Q
          (IntervalVec.singletonVec (Pi.single j 1)) = some col := by
    intro j
    have his :
        ((cramerEnclosureMethod n).encl Q
          (IntervalVec.singletonVec (Pi.single j 1))).isSome :=
      (cramerEncl_isSome_iff Q _).mpr hdet
    exact Option.isSome_iff_exists.mp his
  choose col hcol using hmem
  have hsome := (invMatrixEncl_eq_some_iff (cramerEnclosureMethod n) Q
    (Matrix.of fun i j ↦ col j i)).mpr fun j ↦ ⟨col j, hcol j, fun _ ↦ rfl⟩
  simp [hsome]

/-- `invMatrixEncl` succeeds for `symHullEnclosureMethod` on every symmetric, symmetrically
regular interval matrix. -/
theorem invMatrixEncl_symHull_isSome {n : Type*} [Fintype n] [DecidableEq n]
    {Q : IntervalMatrix n n} (hQ : Q.IsSymmetric)
    (hreg : ∀ M : Matrix n n ℝ, Q.mem M → M.IsSymm → IsUnit M) :
    (invMatrixEncl (symHullEnclosureMethod n) Q).isSome := by
  have hmem : ∀ j : n,
      ∃ col : IntervalVec n,
        (symHullEnclosureMethod n).encl Q
          (IntervalVec.singletonVec (Pi.single j 1)) = some col := by
    intro j
    exact ⟨intervalHull (symSolSet Q (IntervalVec.singletonVec (Pi.single j 1)))
        (symSolSet_nonempty _ (IntervalMatrix.isSymmetric_iff.mp hQ) hreg)
        (symSolSet_bddBelow_bddAbove _ hreg),
      symHullEncl_eq_some_iff.mpr ⟨⟨hQ, hreg⟩, rfl⟩⟩
  choose col hcol using hmem
  have hsome := (invMatrixEncl_eq_some_iff (symHullEnclosureMethod n) Q
    (Matrix.of fun i j ↦ col j i)).mpr fun j ↦ ⟨col j, hcol j, fun _ ↦ rfl⟩
  simp [hsome]

end InverseMatrixEnclosure

/-! ### List cleaning, modified PPS-method (Table 2), and `ILSQ-PPS` -/

section ModifiedPPS

/-- Five-field worklist record `(Q, r, υ, Y, x)` used by the modified PPS-method. -/
@[ext]
structure PPSModRecord (n : Type*) where
  /-- Symmetric interval matrix `Q` of the subproblem. -/
  mat : IntervalMatrix n n
  /-- Interval right-hand side vector `r` of the subproblem. -/
  rhs : IntervalVec n
  /-- Computed lower endpoint estimate `υ = (Encl(Q, r)_ν).lo`. -/
  est : ℝ
  /-- Sound enclosure `Y ⊇ { M⁻¹ | M ∈ Q, M = Mᵀ }` of the inverse matrices. -/
  invEncl : Matrix n n RealInterval
  /-- Sound outer enclosure `x ⊇ symSolSet Q r` of the symmetric solution set. -/
  solEncl : IntervalVec n

/-- Canonical subdivision target maximizing `subdivDerivScore Q r D Dr`. -/
noncomputable def chooseMaxDerivTarget {n : Type*} [Finite n] [Nonempty n]
    (Q : IntervalMatrix n n) (r : IntervalVec n)
    (D : Matrix n n RealInterval) (Dr : n → RealInterval) : SubdivTarget n :=
  Classical.choose (exists_max_subdivDerivScore Q r D Dr)

/-- Maximality specification for `chooseMaxDerivTarget`. -/
theorem subdivDerivScore_le_chooseMaxDerivTarget {n : Type*} [Finite n] [Nonempty n]
    (Q : IntervalMatrix n n) (r : IntervalVec n)
    (D : Matrix n n RealInterval) (Dr : n → RealInterval) (s : SubdivTarget n) :
    subdivDerivScore Q r D Dr s ≤
      subdivDerivScore Q r D Dr (chooseMaxDerivTarget Q r D Dr) :=
  Classical.choose_spec (exists_max_subdivDerivScore Q r D Dr) s

/-- Insert a `PPSModRecord` into a worklist `L`, maintaining ascending order by `est`. -/
noncomputable def insertSortedMod {n : Type*} (rec : PPSModRecord n) :
    List (PPSModRecord n) → List (PPSModRecord n)
  | [] => [rec]
  | hd :: tl => if rec.est ≤ hd.est then rec :: hd :: tl else hd :: insertSortedMod rec tl

/-- Membership characterization for `insertSortedMod`. -/
@[simp, grind =] theorem mem_insertSortedMod_iff {n : Type*}
    (rec x : PPSModRecord n) (L : List (PPSModRecord n)) :
    x ∈ insertSortedMod rec L ↔ x = rec ∨ x ∈ L := by
  induction L with
  | nil => simp [insertSortedMod]
  | cons hd tl ih =>
    rw [insertSortedMod]
    split_ifs with hle
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      tauto

/-- `insertSortedMod` preserves ascending order by `est`. -/
theorem pairwise_insertSortedMod {n : Type*} (rec : PPSModRecord n)
    {L : List (PPSModRecord n)} (hL : L.Pairwise (fun a b ↦ a.est ≤ b.est)) :
    (insertSortedMod rec L).Pairwise (fun a b ↦ a.est ≤ b.est) := by
  induction L with
  | nil => simp [insertSortedMod]
  | cons hd tl ih =>
    rw [insertSortedMod]
    split_ifs with hle
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hL⟩
      rcases List.mem_cons.mp hy with rfl | hy_tl
      · exact hle
      · exact hle.trans ((List.pairwise_cons.mp hL).1 y hy_tl)
    · have hlt : hd.est ≤ rec.est := (lt_of_not_ge hle).le
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih (List.pairwise_cons.mp hL).2⟩
      rw [mem_insertSortedMod_iff] at hy
      rcases hy with rfl | hy_tl
      · exact hlt
      · exact (List.pairwise_cons.mp hL).1 y hy_tl

/-- Pruning unpromising worklist records whose lower estimate strictly exceeds the current upper
bound `ω` (`υ > ω`). -/
noncomputable def cleanWorklist {n : Type*} (ω : WithTop ℝ)
    (L : List (PPSModRecord n)) : List (PPSModRecord n) :=
  L.filter fun rec ↦ decide ((rec.est : WithTop ℝ) ≤ ω)

/-- Membership characterization for `cleanWorklist`. -/
@[simp, grind =] theorem mem_cleanWorklist_iff {n : Type*} (ω : WithTop ℝ)
    (L : List (PPSModRecord n)) (rec : PPSModRecord n) :
    rec ∈ cleanWorklist ω L ↔ rec ∈ L ∧ (rec.est : WithTop ℝ) ≤ ω := by
  simp [cleanWorklist]

/-- `cleanWorklist` preserves ascending order by `est`. -/
theorem pairwise_cleanWorklist {n : Type*} (ω : WithTop ℝ)
    {L : List (PPSModRecord n)} (hL : L.Pairwise (fun a b ↦ a.est ≤ b.est)) :
    (cleanWorklist ω L).Pairwise (fun a b ↦ a.est ≤ b.est) :=
  hL.sublist (List.filter_sublist)

/-- Any record covering a value `≤ l_min` is retained by `cleanWorklist ω` whenever
`(l_min : WithTop ℝ) ≤ ω`. -/
theorem cleanWorklist_preserves_minimizer {n : Type*} {ω : WithTop ℝ} {l_min : ℝ}
    (hω : (l_min : WithTop ℝ) ≤ ω) {L : List (PPSModRecord n)} {rec : PPSModRecord n}
    (hrec : rec ∈ L) (hrec_le : rec.est ≤ l_min) :
    rec ∈ cleanWorklist ω L :=
  (mem_cleanWorklist_iff ω L rec).mpr ⟨hrec, (WithTop.coe_le_coe.mpr hrec_le).trans hω⟩

/-- Single step of the modified PPS-method:
1. Pops leading record `(Q, r, υ, Y, x)` from `L`.
2. Forms derivative enclosures `D k l = symDerivMatrixEnclosure Y x k l ν` and
   `Dr k = derivRhsEnclosure Y k ν`.
3. Squeezes `(Q, r)` symmetrically via `squeezeSymMatrix Q D` and `squeezeRhs r Dr`.
4. Selects `t = chooseMaxDerivTarget Q_sq r_sq D Dr` and builds descendants `descL`, `descR`.
5. Computes `E.encl`, `invMatrixEncl` (with repaired `Y''` for `descR`), and midpoint upper
   estimates `μ = min Υ(mid Q', mid r') Υ(mid Q'', mid r'')`.
6. Conditionally inserts descendants with `υ' ≤ ω`, `υ'' ≤ ω`, updates `ω ← min ω μ`, and
   cleans unpromising records `υ > ω`. -/
noncomputable def ppsModStep {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (E : BasicEnclosureMethod n) (ν : n) (ω : WithTop ℝ) (L : List (PPSModRecord n)) :
    Option (WithTop ℝ × List (PPSModRecord n)) :=
  match L with
  | [] => none
  | hd :: tl =>
    let D : Matrix n n RealInterval :=
      Matrix.of fun k l ↦ symDerivMatrixEnclosure hd.invEncl hd.solEncl k l ν
    let Dr : n → RealInterval := fun k ↦ derivRhsEnclosure hd.invEncl k ν
    let Q_sq := squeezeSymMatrix hd.mat D
    let r_sq := squeezeRhs hd.rhs Dr
    let t := chooseMaxDerivTarget Q_sq r_sq D Dr
    let descL := applySubdivLeft Q_sq r_sq t
    let descR := applySubdivRight Q_sq r_sq t
    match E.encl descL.1 descL.2, E.encl descR.1 descR.2,
          invMatrixEncl E descL.1, invMatrixEncl E descR.1,
          lowerEst E (IntervalMatrix.singletonMatrix descL.1.midMatrix)
            (IntervalVec.singletonVec descL.2.midVec) ν,
          lowerEst E (IntervalMatrix.singletonMatrix descR.1.midMatrix)
            (IntervalVec.singletonVec descR.2.midVec) ν with
    | some XL, some XR, some YL, some YR, some mL, some mR =>
      let rL : PPSModRecord n := ⟨descL.1, descL.2, (XL ν).lo, YL, XL⟩
      let rR : PPSModRecord n := ⟨descR.1, descR.2, (XR ν).lo, YR, XR⟩
      let L₁ := if (rL.est : WithTop ℝ) ≤ ω then insertSortedMod rL tl else tl
      let L₂ := if (rR.est : WithTop ℝ) ≤ ω then insertSortedMod rR L₁ else L₁
      let μ : ℝ := min mL mR
      if (μ : WithTop ℝ) < ω then
        some ((μ : WithTop ℝ), cleanWorklist (μ : WithTop ℝ) L₂)
      else
        some (ω, L₂)
    | _, _, _, _, _, _ => none

/-- Bounded-fuel loop of the modified PPS-method with repaired loop guard
`ε < maxWidthSystem hd.mat hd.rhs`. -/
noncomputable def ppsModRun {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (E : BasicEnclosureMethod n) (ν : n) (ε : ℝ) :
    ℕ → WithTop ℝ × List (PPSModRecord n) → Option (WithTop ℝ × List (PPSModRecord n))
  | 0, state => some state
  | k + 1, (ω, L) =>
    match L with
    | [] => none
    | hd :: _ =>
      if ε < maxWidthSystem hd.mat hd.rhs then
        match ppsModStep E ν ω L with
        | some state' => ppsModRun E ν ε k state'
        | none => none
      else some (ω, L)

/-- Worklist state invariant for the modified PPS-method:
`ω` remains an upper bound for `l_min`, `L` stays nonempty and sorted ascending by `est`, every
record carries valid symmetric enclosures `solEncl` and `invEncl`, and at least one record in `L`
covers a solution with `x ν ≤ l_min`. -/
def PPSModInvariant {n : Type*} [Fintype n] [DecidableEq n]
    (A : IntervalMatrix n n) (b : IntervalVec n) (E : BasicEnclosureMethod n) (ν : n)
    (l_min : ℝ) (ω : WithTop ℝ) (L : List (PPSModRecord n)) : Prop :=
  (l_min : WithTop ℝ) ≤ ω ∧
  L ≠ [] ∧
  L.Pairwise (fun a b ↦ a.est ≤ b.est) ∧
  (∀ rec ∈ L,
    rec.mat.IsSymmetric ∧ rec.mat.Subset A ∧ rec.rhs.Subset b ∧
      E.encl rec.mat rec.rhs = some rec.solEncl ∧
      rec.est = (rec.solEncl ν).lo ∧
      invMatrixEncl E rec.mat = some rec.invEncl) ∧
  (∃ rec ∈ L, ∃ x ∈ symSolSet rec.mat rec.rhs, x ν ≤ l_min)

/-- Leading lower bound of any `PPSModInvariant` worklist satisfies `hd.est ≤ l_min`. -/
theorem head_est_le_of_ppsModInvariant {n : Type*} [Fintype n] [DecidableEq n]
    {A : IntervalMatrix n n} {b : IntervalVec n} {E : BasicEnclosureMethod n} {ν : n}
    {l_min : ℝ} {ω : WithTop ℝ} {L : List (PPSModRecord n)}
    (hinv : PPSModInvariant A b E ν l_min ω L) {hd : PPSModRecord n}
    (hhead : L.head? = some hd) : hd.est ≤ l_min := by
  rcases hinv with ⟨_, _, hsorted, hsound, rec_cov, hcov_mem, x, hx_sol, hx_le⟩
  have hhd_le : hd.est ≤ rec_cov.est := by
    cases L with
    | nil => simp at hhead
    | cons a tl =>
      obtain rfl := Option.some.inj hhead
      rcases List.mem_cons.mp hcov_mem with rfl | htl
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsorted).1 rec_cov htl
  obtain ⟨_, _, _, hX, hest, _⟩ := hsound rec_cov hcov_mem
  have hsound_rec : rec_cov.est ≤ x ν := by
    rw [hest]
    exact (E.sound hX hx_sol ν).1
  exact hhd_le.trans (hsound_rec.trans hx_le)

/-- Initialization `(⊤, [⟨A, b, (X₀ ν).lo, Y₀, X₀⟩])` satisfies `PPSModInvariant`. -/
theorem ppsModInit_invariant {n : Type*} [Fintype n] [DecidableEq n]
    {A : IntervalMatrix n n} {b : IntervalVec n} {E : BasicEnclosureMethod n} {ν : n}
    (hA : A.IsSymmetric) {X₀ : IntervalVec n} (hX₀ : E.encl A b = some X₀)
    {Y₀ : Matrix n n RealInterval} (hY₀ : invMatrixEncl E A = some Y₀)
    {l_min : ℝ} (hl : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) l_min) :
    PPSModInvariant A b E ν l_min ⊤ [⟨A, b, (X₀ ν).lo, Y₀, X₀⟩] := by
  obtain ⟨x, hx, rfl⟩ := hl.1
  refine ⟨le_top, by simp, List.pairwise_singleton _ _, fun rec hrec ↦ ?_,
    ⟨⟨A, b, (X₀ ν).lo, Y₀, X₀⟩, List.mem_singleton_self _, x, hx, le_rfl⟩⟩
  rw [List.mem_singleton] at hrec
  subst hrec
  exact ⟨hA, IntervalMatrix.subset_refl A, IntervalVec.subset_refl b, hX₀, rfl, hY₀⟩

/-- `ppsModStep` preserves `PPSModInvariant`, tightens `ω' ≤ ω`, and monotonically does not
decrease the leading lower estimate `hd.est ≤ hd'.est`. -/
theorem ppsModStep_invariant {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {A : IntervalMatrix n n} {b : IntervalVec n} {E : BasicEnclosureMethod n} {ν : n}
    (hreg : ∀ M : Matrix n n ℝ, A.mem M → M.IsSymm → IsUnit M)
    {l_min : ℝ} (hl_min : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) l_min)
    {ω : WithTop ℝ} {L : List (PPSModRecord n)}
    (hinv : PPSModInvariant A b E ν l_min ω L) :
    ∃ (ω' : WithTop ℝ) (L' : List (PPSModRecord n)),
      ppsModStep E ν ω L = some (ω', L') ∧
      ω' ≤ ω ∧
      PPSModInvariant A b E ν l_min ω' L' ∧
      (∀ hd hd', L.head? = some hd → L'.head? = some hd' → hd.est ≤ hd'.est) := by
  rcases hinv with ⟨hω, hne, hsorted, hsound, rec_cov, hcov_mem, x_cov, hx_cov_sol, hx_cov_le⟩
  cases L with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    obtain ⟨hhd_sym, hhd_subQ, hhd_subr, hX, hhd_est, hY⟩ := hsound hd List.mem_cons_self
    have hreg_hd : ∀ M : Matrix n n ℝ, hd.mat.mem M → M.IsSymm → IsUnit M :=
      fun M hM hsym ↦ hreg M (IntervalMatrix.mem_of_subset hhd_subQ hM) hsym
    let D : Matrix n n RealInterval :=
      Matrix.of fun k l ↦ symDerivMatrixEnclosure hd.invEncl hd.solEncl k l ν
    let Dr : n → RealInterval := fun k ↦ derivRhsEnclosure hd.invEncl k ν
    have hD_sym : ∀ k l, D k l = D l k := fun k l ↦ symDerivMatrixEnclosure_comm _ _ k l ν
    let Q_sq : IntervalMatrix n n := squeezeSymMatrix hd.mat D
    let r_sq : IntervalVec n := squeezeRhs hd.rhs Dr
    have hQ_sq_sym : Q_sq.IsSymmetric := squeezeSymMatrix_isSymmetric hhd_sym hD_sym
    have hQ_sq_sub : Q_sq.Subset hd.mat := fun i j ↦
      ⟨(squeezeSymMatrix_subset hd.mat D i j (Q_sq i j).lo (Q_sq i j).mem_lo).1,
       (squeezeSymMatrix_subset hd.mat D i j (Q_sq i j).hi (Q_sq i j).mem_hi).2⟩
    have hr_sq_sub : r_sq.Subset hd.rhs := fun i ↦
      ⟨(squeezeRhs_subset hd.rhs Dr i (r_sq i).lo (r_sq i).mem_lo).1,
       (squeezeRhs_subset hd.rhs Dr i (r_sq i).hi (r_sq i).mem_hi).2⟩
    have hreg_sq : ∀ M : Matrix n n ℝ, Q_sq.mem M → M.IsSymm → IsUnit M :=
      fun M hM hsym ↦ hreg_hd M (IntervalMatrix.mem_of_subset hQ_sq_sub hM) hsym
    obtain ⟨X_sq, hX_sq, -, hhd_le_sq⟩ :=
      encl_mono_lo hQ_sq_sym hhd_sym hQ_sq_sub hr_sq_sub hX ν
    let t := chooseMaxDerivTarget Q_sq r_sq D Dr
    have hdesc := applySubdiv_descendant_bound E hQ_sq_sym hreg_sq hX_sq t ν
    dsimp only at hdesc
    rcases hdesc with ⟨hL_sym, hR_sym, hL_subQ, hL_subr, hR_subQ, hR_subr,
      XL, XR, _, hXL, hXR, -, hmono, -⟩
    let descL := applySubdivLeft Q_sq r_sq t
    let descR := applySubdivRight Q_sq r_sq t
    obtain ⟨YL, hYL, _⟩ := invMatrixEncl_mono hL_sym hhd_sym
      (IntervalMatrix.subset_trans hL_subQ hQ_sq_sub) hY
    obtain ⟨YR, hYR, _⟩ := invMatrixEncl_mono hR_sym hhd_sym
      (IntervalMatrix.subset_trans hR_subQ hQ_sq_sub) hY
    have hmidL_sym : descL.1.midMatrix.IsSymm := hL_sym.midMatrix_isSymm
    have hmidL_memA : A.mem descL.1.midMatrix :=
      IntervalMatrix.mem_of_subset
        (IntervalMatrix.subset_trans hL_subQ (IntervalMatrix.subset_trans hQ_sq_sub hhd_subQ))
        descL.1.mem_midMatrix
    have hmidL_unit : IsUnit descL.1.midMatrix := hreg _ hmidL_memA hmidL_sym
    have hmidR_sym : descR.1.midMatrix.IsSymm := hR_sym.midMatrix_isSymm
    have hmidR_memA : A.mem descR.1.midMatrix :=
      IntervalMatrix.mem_of_subset
        (IntervalMatrix.subset_trans hR_subQ (IntervalMatrix.subset_trans hQ_sq_sub hhd_subQ))
        descR.1.mem_midMatrix
    have hmidR_unit : IsUnit descR.1.midMatrix := hreg _ hmidR_memA hmidR_sym
    let mL := (descL.1.midMatrix⁻¹ *ᵥ descL.2.midVec) ν
    let mR := (descR.1.midMatrix⁻¹ *ᵥ descR.2.midVec) ν
    have hmL_est : lowerEst E (IntervalMatrix.singletonMatrix descL.1.midMatrix)
        (IntervalVec.singletonVec descL.2.midVec) ν = some mL := by
      rw [lowerEst_of_encl_eq_some (E.exact_point _ _ hmidL_sym hmidL_unit) ν]
      simp [mL]
    have hmR_est : lowerEst E (IntervalMatrix.singletonMatrix descR.1.midMatrix)
        (IntervalVec.singletonVec descR.2.midVec) ν = some mR := by
      rw [lowerEst_of_encl_eq_some (E.exact_point _ _ hmidR_sym hmidR_unit) ν]
      simp [mR]
    let rL : PPSModRecord n := ⟨descL.1, descL.2, (XL ν).lo, YL, XL⟩
    let rR : PPSModRecord n := ⟨descR.1, descR.2, (XR ν).lo, YR, XR⟩
    let L₁ := if (rL.est : WithTop ℝ) ≤ ω then insertSortedMod rL tl else tl
    let L₂ := if (rR.est : WithTop ℝ) ≤ ω then insertSortedMod rR L₁ else L₁
    let μ : ℝ := min mL mR
    have hmL_mem_sol : descL.1.midMatrix⁻¹ *ᵥ descL.2.midVec ∈ symSolSet A b :=
      inv_mulVec_mem_symSolSet hmidL_memA hmidL_sym hmidL_unit
        (IntervalVec.mem_of_subset
          (IntervalVec.subset_trans hL_subr (IntervalVec.subset_trans hr_sq_sub hhd_subr))
          descL.2.mem_midVec)
    have hmR_mem_sol : descR.1.midMatrix⁻¹ *ᵥ descR.2.midVec ∈ symSolSet A b :=
      inv_mulVec_mem_symSolSet hmidR_memA hmidR_sym hmidR_unit
        (IntervalVec.mem_of_subset
          (IntervalVec.subset_trans hR_subr (IntervalVec.subset_trans hr_sq_sub hhd_subr))
          descR.2.mem_midVec)
    have hμ_ge : l_min ≤ μ :=
      le_min (hl_min.2 ⟨_, hmL_mem_sol, rfl⟩) (hl_min.2 ⟨_, hmR_mem_sol, rfl⟩)
    have hhd_le_L : hd.est ≤ rL.est := by
      change hd.est ≤ (XL ν).lo
      rw [hhd_est]
      exact hhd_le_sq.trans (hmono.trans (min_le_left _ _))
    have hhd_le_R : hd.est ≤ rR.est := by
      change hd.est ≤ (XR ν).lo
      rw [hhd_est]
      exact hhd_le_sq.trans (hmono.trans (min_le_right _ _))
    have hsorted_tl : tl.Pairwise (fun a b ↦ a.est ≤ b.est) := (List.pairwise_cons.mp hsorted).2
    have hsorted_L₁ : L₁.Pairwise (fun a b ↦ a.est ≤ b.est) := by
      dsimp only [L₁]
      split_ifs
      · exact pairwise_insertSortedMod rL hsorted_tl
      · exact hsorted_tl
    have hsorted_L₂ : L₂.Pairwise (fun a b ↦ a.est ≤ b.est) := by
      dsimp only [L₂]
      split_ifs
      · exact pairwise_insertSortedMod rR hsorted_L₁
      · exact hsorted_L₁
    have hL₂_mem : ∀ rec ∈ L₂,
        (rec = rR ∧ (rR.est : WithTop ℝ) ≤ ω) ∨
        (rec = rL ∧ (rL.est : WithTop ℝ) ≤ ω) ∨ rec ∈ tl := by
      intro rec hrec
      have hL₁_mem : ∀ u ∈ L₁, (u = rL ∧ (rL.est : WithTop ℝ) ≤ ω) ∨ u ∈ tl := by
        intro u hu
        dsimp only [L₁] at hu
        split_ifs at hu with h1
        · rw [mem_insertSortedMod_iff] at hu
          rcases hu with rfl | hu'
          · exact Or.inl ⟨rfl, h1⟩
          · exact Or.inr hu'
        · exact Or.inr hu
      dsimp only [L₂] at hrec
      split_ifs at hrec with h2
      · rw [mem_insertSortedMod_iff] at hrec
        rcases hrec with rfl | hrec'
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr (hL₁_mem rec hrec')
      · exact Or.inr (hL₁_mem rec hrec)
    have hsound_L₂ : ∀ rec ∈ L₂,
        rec.mat.IsSymmetric ∧ rec.mat.Subset A ∧ rec.rhs.Subset b ∧
          E.encl rec.mat rec.rhs = some rec.solEncl ∧
          rec.est = (rec.solEncl ν).lo ∧
          invMatrixEncl E rec.mat = some rec.invEncl := by
      intro rec hrec
      rcases hL₂_mem rec hrec with ⟨rfl, -⟩ | ⟨rfl, -⟩ | htl
      · exact ⟨hR_sym, IntervalMatrix.subset_trans hR_subQ
          (IntervalMatrix.subset_trans hQ_sq_sub hhd_subQ),
          IntervalVec.subset_trans hR_subr (IntervalVec.subset_trans hr_sq_sub hhd_subr),
          hXR, rfl, hYR⟩
      · exact ⟨hL_sym, IntervalMatrix.subset_trans hL_subQ
          (IntervalMatrix.subset_trans hQ_sq_sub hhd_subQ),
          IntervalVec.subset_trans hL_subr (IntervalVec.subset_trans hr_sq_sub hhd_subr),
          hXL, rfl, hYL⟩
      · exact hsound rec (List.mem_cons_of_mem _ htl)
    have hcov_L₂ : ∃ rec ∈ L₂, ∃ x ∈ symSolSet rec.mat rec.rhs,
        x ν ≤ l_min ∧ rec.est ≤ l_min := by
      rcases List.mem_cons.mp hcov_mem with hcov_eq | htl
      · rw [hcov_eq] at hx_cov_sol
        obtain ⟨l_hd, hl_hd⟩ := exists_isLeast_symSolSet hd.rhs hhd_sym hreg_hd ν
        have hl_hd_le : l_hd ≤ l_min := (hl_hd.2 ⟨x_cov, hx_cov_sol, rfl⟩).trans hx_cov_le
        have hl_sq : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet Q_sq r_sq) l_hd :=
          isLeast_symSolSet_squeeze hhd_sym hreg_hd hd.invEncl hd.solEncl ν
            (fun M hM hsym i j ↦ mem_inv_of_invMatrixEncl hY hM hsym (hreg_hd M hM hsym) i j)
            (fun M v hM hsym hv i ↦ E.sound hX (inv_mulVec_mem_symSolSet hM hsym
              (hreg_hd M hM hsym) hv) i) hl_hd
        obtain ⟨x_sq, hx_sq, hx_sq_val⟩ := hl_sq.1
        have hcov_sq : ∃ x ∈ symSolSet Q_sq r_sq, x ν ≤ l_min :=
          ⟨x_sq, hx_sq, hx_sq_val.le.trans hl_hd_le⟩
        rcases applySubdiv_covers_bound hQ_sq_sym hreg_sq t ν hcov_sq with ⟨x', hx', hx'le⟩ |
            ⟨x', hx', hx'le⟩
        · have hrL_est_le : rL.est ≤ l_min := by
            change (XL ν).lo ≤ l_min
            exact (E.sound hXL hx' ν).1.trans hx'le
          have hrL_mem1 : rL ∈ L₁ := by
            dsimp only [L₁]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ((WithTop.coe_le_coe.mpr hrL_est_le).trans hω) h]
            exact (mem_insertSortedMod_iff rL rL tl).mpr (Or.inl rfl)
          have hrL_mem2 : rL ∈ L₂ := by
            dsimp only [L₂]
            split_ifs
            · rw [mem_insertSortedMod_iff]; exact Or.inr hrL_mem1
            · exact hrL_mem1
          exact ⟨rL, hrL_mem2, x', hx', hx'le, hrL_est_le⟩
        · have hrR_est_le : rR.est ≤ l_min := by
            change (XR ν).lo ≤ l_min
            exact (E.sound hXR hx' ν).1.trans hx'le
          have hrR_mem2 : rR ∈ L₂ := by
            dsimp only [L₂]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ((WithTop.coe_le_coe.mpr hrR_est_le).trans hω) h]
            exact (mem_insertSortedMod_iff rR rR L₁).mpr (Or.inl rfl)
          exact ⟨rR, hrR_mem2, x', hx', hx'le, hrR_est_le⟩
      · obtain ⟨_, _, _, hX_cov, hest_cov, _⟩ := hsound rec_cov hcov_mem
        have hrec_est_le : rec_cov.est ≤ l_min := by
          rw [hest_cov]
          exact (E.sound hX_cov hx_cov_sol ν).1.trans hx_cov_le
        have hmem1 : rec_cov ∈ L₁ := by
          dsimp only [L₁]
          split_ifs
          · rw [mem_insertSortedMod_iff]; exact Or.inr htl
          · exact htl
        have hmem2 : rec_cov ∈ L₂ := by
          dsimp only [L₂]
          split_ifs
          · rw [mem_insertSortedMod_iff]; exact Or.inr hmem1
          · exact hmem1
        exact ⟨rec_cov, hmem2, x_cov, hx_cov_sol, hx_cov_le, hrec_est_le⟩
    have hhd_le_L₂ : ∀ rec ∈ L₂, hd.est ≤ rec.est := fun rec hrec ↦ by
      rcases hL₂_mem rec hrec with ⟨rfl, -⟩ | ⟨rfl, -⟩ | htl
      · exact hhd_le_R
      · exact hhd_le_L
      · exact (List.pairwise_cons.mp hsorted).1 rec htl
    by_cases hlt : (μ : WithTop ℝ) < ω
    · let ω' : WithTop ℝ := μ
      let L' := cleanWorklist ω' L₂
      have hstep_eq : ppsModStep E ν ω (hd :: tl) = some (ω', L') := by
        change (match E.encl descL.1 descL.2, E.encl descR.1 descR.2,
            invMatrixEncl E descL.1, invMatrixEncl E descR.1,
            lowerEst E (IntervalMatrix.singletonMatrix descL.1.midMatrix)
              (IntervalVec.singletonVec descL.2.midVec) ν,
            lowerEst E (IntervalMatrix.singletonMatrix descR.1.midMatrix)
              (IntervalVec.singletonVec descR.2.midVec) ν with
          | some XL', some XR', some YL', some YR', some mL', some mR' =>
            let rL' : PPSModRecord n := ⟨descL.1, descL.2, (XL' ν).lo, YL', XL'⟩
            let rR' : PPSModRecord n := ⟨descR.1, descR.2, (XR' ν).lo, YR', XR'⟩
            let L₁' := if (rL'.est : WithTop ℝ) ≤ ω then insertSortedMod rL' tl else tl
            let L₂' := if (rR'.est : WithTop ℝ) ≤ ω then insertSortedMod rR' L₁' else L₁'
            let μ' : ℝ := min mL' mR'
            if (μ' : WithTop ℝ) < ω then
              some ((μ' : WithTop ℝ), cleanWorklist (μ' : WithTop ℝ) L₂')
            else some (ω, L₂')
          | _, _, _, _, _, _ => none) = some (ω', L')
        rw [hXL, hXR, hYL, hYR, hmL_est, hmR_est]
        change (if (μ : WithTop ℝ) < ω then some ((μ : WithTop ℝ), cleanWorklist (μ : WithTop ℝ) L₂)
          else some (ω, L₂)) = some (ω', L')
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      have hω' : (l_min : WithTop ℝ) ≤ ω' := WithTop.coe_le_coe.mpr hμ_ge
      obtain ⟨rec_c, hrec_c_mem, x_c, hx_c_sol, hx_c_le, hrec_c_est⟩ := hcov_L₂
      have hrec_c_mem' : rec_c ∈ L' := cleanWorklist_preserves_minimizer hω' hrec_c_mem hrec_c_est
      refine ⟨ω', L', hstep_eq, hlt.le, ⟨hω', List.ne_nil_of_mem hrec_c_mem',
        pairwise_cleanWorklist ω' hsorted_L₂, fun rec hr ↦ hsound_L₂ rec
          ((mem_cleanWorklist_iff ω' L₂ rec).mp hr).1,
        ⟨rec_c, hrec_c_mem', x_c, hx_c_sol, hx_c_le⟩⟩, ?_⟩
      intro hd0 hd' h0 h'
      obtain rfl := Option.some.inj h0
      exact hhd_le_L₂ hd' ((mem_cleanWorklist_iff ω' L₂ hd').mp (List.mem_of_head? h')).1
    · have hstep_eq : ppsModStep E ν ω (hd :: tl) = some (ω, L₂) := by
        change (match E.encl descL.1 descL.2, E.encl descR.1 descR.2,
            invMatrixEncl E descL.1, invMatrixEncl E descR.1,
            lowerEst E (IntervalMatrix.singletonMatrix descL.1.midMatrix)
              (IntervalVec.singletonVec descL.2.midVec) ν,
            lowerEst E (IntervalMatrix.singletonMatrix descR.1.midMatrix)
              (IntervalVec.singletonVec descR.2.midVec) ν with
          | some XL', some XR', some YL', some YR', some mL', some mR' =>
            let rL' : PPSModRecord n := ⟨descL.1, descL.2, (XL' ν).lo, YL', XL'⟩
            let rR' : PPSModRecord n := ⟨descR.1, descR.2, (XR' ν).lo, YR', XR'⟩
            let L₁' := if (rL'.est : WithTop ℝ) ≤ ω then insertSortedMod rL' tl else tl
            let L₂' := if (rR'.est : WithTop ℝ) ≤ ω then insertSortedMod rR' L₁' else L₁'
            let μ' : ℝ := min mL' mR'
            if (μ' : WithTop ℝ) < ω then
              some ((μ' : WithTop ℝ), cleanWorklist (μ' : WithTop ℝ) L₂')
            else some (ω, L₂')
          | _, _, _, _, _, _ => none) = some (ω, L₂)
        rw [hXL, hXR, hYL, hYR, hmL_est, hmR_est]
        change (if (μ : WithTop ℝ) < ω then some ((μ : WithTop ℝ), cleanWorklist (μ : WithTop ℝ) L₂)
          else some (ω, L₂)) = some (ω, L₂)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      obtain ⟨rec_c, hrec_c_mem, x_c, hx_c_sol, hx_c_le, -⟩ := hcov_L₂
      refine ⟨ω, L₂, hstep_eq, le_rfl, ⟨hω, List.ne_nil_of_mem hrec_c_mem, hsorted_L₂, hsound_L₂,
        ⟨rec_c, hrec_c_mem, x_c, hx_c_sol, hx_c_le⟩⟩, ?_⟩
      intro hd0 hd' h0 h'
      obtain rfl := Option.some.inj h0
      exact hhd_le_L₂ hd' (List.mem_of_head? h')

/-- Fuel-bounded execution of `ppsModRun` preserves `PPSModInvariant`, tightens `ω' ≤ ω`, keeps
`hd_init.est ≤ hd_final.est ≤ l_min ≤ ω'`, and guarantees nonemptiness despite pruning. -/
theorem ppsModRun_invariant {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {A : IntervalMatrix n n} {b : IntervalVec n} {E : BasicEnclosureMethod n} {ν : n}
    (hreg : ∀ M : Matrix n n ℝ, A.mem M → M.IsSymm → IsUnit M) (ε : ℝ) (fuel : ℕ)
    {l_min : ℝ} (hl_min : IsLeast ((fun x : n → ℝ ↦ x ν) '' symSolSet A b) l_min)
    {ω : WithTop ℝ} {L : List (PPSModRecord n)}
    (hinv : PPSModInvariant A b E ν l_min ω L) :
    ∃ (ω' : WithTop ℝ) (L' : List (PPSModRecord n)),
      ppsModRun E ν ε fuel (ω, L) = some (ω', L') ∧
      ω' ≤ ω ∧
      PPSModInvariant A b E ν l_min ω' L' ∧
      (∀ hd hd', L.head? = some hd → L'.head? = some hd' → hd.est ≤ hd'.est) ∧
      (∀ hd', L'.head? = some hd' → hd'.est ≤ l_min ∧ (l_min : WithTop ℝ) ≤ ω') := by
  induction fuel generalizing ω L with
  | zero =>
    refine ⟨ω, L, rfl, le_rfl, hinv,
      fun _ _ h1 h2 ↦ by rw [h1] at h2; obtain rfl := Option.some.inj h2; exact le_rfl,
      fun hd' h' ↦ ⟨head_est_le_of_ppsModInvariant hinv h', hinv.1⟩⟩
  | succ k ih =>
    cases L with
    | nil => exact absurd rfl hinv.2.1
    | cons hd tl =>
      by_cases hgt : ε < maxWidthSystem hd.mat hd.rhs
      · obtain ⟨ω₁, L₁, hstep, hω₁, hinv₁, hmono₁⟩ := ppsModStep_invariant hreg hl_min hinv
        obtain ⟨ω', L', hrun', hω', hinv', hmono', hle'⟩ := ih hinv₁
        have hrun_eq : ppsModRun E ν ε (k + 1) (ω, hd :: tl) = some (ω', L') := by
          simp only [ppsModRun, hgt, ↓reduceIte, hstep, hrun']
        refine ⟨ω', L', hrun_eq, hω'.trans hω₁, hinv', fun hd0 hd' h0 h' ↦ ?_, hle'⟩
        obtain ⟨hd₁, h1⟩ := head?_exists_of_ne_nil hinv₁.2.1
        exact (hmono₁ hd0 hd₁ h0 h1).trans (hmono' hd₁ hd' h1 h')
      · have hrun_eq : ppsModRun E ν ε (k + 1) (ω, hd :: tl) = some (ω, hd :: tl) := by
          simp only [ppsModRun, hgt, ↓reduceIte]
        refine ⟨ω, hd :: tl, hrun_eq, le_rfl, hinv,
          fun _ _ h0 h' ↦ by rw [h0] at h'; obtain rfl := Option.some.inj h'; exact le_rfl,
          fun hd' h' ↦ ⟨head_est_le_of_ppsModInvariant hinv h', hinv.1⟩⟩

/-- Non-degenerate `2 × 2` execution witness: `cramerEnclosureMethod (Fin 2)` initializes and
completes `ppsModStep` and `ppsModRun` on `(symExMatrix, symExRhs)` without failure, tightening or
preserving the sound lower bound for `min { x 0 | x ∈ symSolSet symExMatrix symExRhs } = -2 / 3`.
-/
theorem ppsModStep_symEx_isSome :
    let E := cramerEnclosureMethod (Fin 2)
    ∃ (X₀ : IntervalVec (Fin 2)) (Y₀ : Matrix (Fin 2) (Fin 2) RealInterval)
      (ω₁ ω₂ : WithTop ℝ) (L₁ L₂ : List (PPSModRecord (Fin 2)))
      (hd₀ hd₁ hd₂ : PPSModRecord (Fin 2)),
      E.encl symExMatrix symExRhs = some X₀ ∧
      invMatrixEncl E symExMatrix = some Y₀ ∧
      hd₀ = ⟨symExMatrix, symExRhs, (X₀ 0).lo, Y₀, X₀⟩ ∧
      ppsModStep E 0 ⊤ [hd₀] = some (ω₁, L₁) ∧
      ppsModRun E 0 (1 / 4) 2 (⊤, [hd₀]) = some (ω₂, L₂) ∧
      L₁.head? = some hd₁ ∧ L₂.head? = some hd₂ ∧
      hd₀.est ≤ hd₁.est ∧ hd₁.est ≤ hd₂.est ∧ hd₂.est ≤ (-2 / 3 : ℝ) := by
  let E := cramerEnclosureMethod (Fin 2)
  have hX_isSome : (E.encl symExMatrix symExRhs).isSome := cramerEncl_symExMatrix_isSome
  have hdet0 : ¬ (intervalDet symExMatrix).mem 0 :=
    (cramerEncl_isSome_iff symExMatrix symExRhs).mp hX_isSome
  have hY_isSome : (invMatrixEncl E symExMatrix).isSome := invMatrixEncl_cramer_isSome hdet0
  obtain ⟨X₀, hX₀⟩ := Option.isSome_iff_exists.mp hX_isSome
  obtain ⟨Y₀, hY₀⟩ := Option.isSome_iff_exists.mp hY_isSome
  have hreg_symEx : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      IntervalMatrix.mem symExMatrix M → M.IsSymm → IsUnit M :=
    fun M hM _ ↦ symExMatrix_isRegular M hM
  obtain ⟨l_min, hl_min⟩ :=
    exists_isLeast_symSolSet symExRhs symExMatrix_isSymm hreg_symEx (0 : Fin 2)
  have hl_eq : l_min = -2 / 3 := by
    have hmem : (-2 / 3 : ℝ) ∈ (fun x : Fin 2 → ℝ ↦ x 0) '' symSolSet symExMatrix symExRhs := by
      refine ⟨![-2 / 3, 4 / 3], ⟨Matrix.of ![ ![1, 1 / 2], ![1 / 2, 1] ], ![0, 1], ?_, ?_, ?_, ?_⟩,
        rfl⟩
      · intro i j; fin_cases i <;> fin_cases j <;> simp [RealInterval.mem_def] <;> norm_num
      · intro i; fin_cases i <;> simp
      · exact Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
    have hle : l_min ≤ -2 / 3 := hl_min.2 hmem
    have hge : -2 / 3 ≤ l_min := by
      obtain ⟨x, ⟨M, v, hM, hv, hMsym, hMx⟩, hx0⟩ := hl_min.1
      have h00 : M 0 0 = 1 := by simpa [RealInterval.mem_singleton] using hM 0 0
      have h11 : M 1 1 = 1 := by simpa [RealInterval.mem_singleton] using hM 1 1
      have h01 : -1 / 2 ≤ M 0 1 ∧ M 0 1 ≤ 1 / 2 := by
        simpa [RealInterval.mem_def] using hM 0 1
      have hsym10 : M 1 0 = M 0 1 := hMsym.apply 0 1
      have hv0 : v 0 = 0 := by simpa [RealInterval.mem_singleton] using hv 0
      have hv1 : v 1 = 1 := by simpa [RealInterval.mem_singleton] using hv 1
      have heq0 : x 0 + M 0 1 * x 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, h00, hv0] using congrFun hMx 0
      have heq1 : M 0 1 * x 0 + x 1 = 1 := by
        simpa [Matrix.mulVec, dotProduct, h11, hv1, hsym10] using congrFun hMx 1
      have hdet_pos : 0 < 1 - M 0 1 ^ 2 := by nlinarith [h01.1, h01.2]
      have hnum : (1 - M 0 1 ^ 2) * x 0 = -M 0 1 := by linear_combination heq0 - M 0 1 * heq1
      have hprod : 0 ≤ (2 + M 0 1) * (1 - 2 * M 0 1) :=
        mul_nonneg (by linarith [h01.1]) (by linarith [h01.2])
      have hlb : -2 / 3 ≤ x 0 := by
        nlinarith [hdet_pos, hnum, hprod]
      linarith [hx0]
    exact le_antisymm hle hge
  subst hl_eq
  let hd₀ : PPSModRecord (Fin 2) := ⟨symExMatrix, symExRhs, (X₀ 0).lo, Y₀, X₀⟩
  have hinv₀ := ppsModInit_invariant symExMatrix_isSymm hX₀ hY₀ hl_min
  obtain ⟨ω₁, L₁, hstep₁, -, hinv₁, hmono₁⟩ :=
    ppsModStep_invariant hreg_symEx hl_min hinv₀
  have hwid0 : (1 / 4 : ℝ) < maxWidthSystem hd₀.mat hd₀.rhs := by
    have hs := subdivWidth_le_maxWidthSystem hd₀.mat hd₀.rhs (SubdivTarget.matrixEntry 0 1)
    have h1 : subdivWidth hd₀.mat hd₀.rhs (SubdivTarget.matrixEntry 0 1) = 1 := by
      change (hd₀.mat 0 1).wid = 1
      simp [hd₀, RealInterval.wid_def]
      norm_num
    linarith
  have hrun1_eq : ppsModRun E 0 (1 / 4) 1 (ω₁, L₁) = ppsModRun E 0 (1 / 4) 2 (⊤, [hd₀]) := by
    conv_rhs => rw [ppsModRun]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwid0 h), hstep₁]
  obtain ⟨ω₂, L₂, hrun₂, -, hinv₂, hmono₂, hle₂⟩ :=
    ppsModRun_invariant hreg_symEx (1 / 4) 1 hl_min hinv₁
  obtain ⟨hd₁, hhd₁⟩ := head?_exists_of_ne_nil hinv₁.2.1
  obtain ⟨hd₂, hhd₂⟩ := head?_exists_of_ne_nil hinv₂.2.1
  exact ⟨X₀, Y₀, ω₁, ω₂, L₁, L₂, hd₀, hd₁, hd₂, hX₀, hY₀, rfl, hstep₁,
    hrun1_eq.symm.trans hrun₂, hhd₁, hhd₂, hmono₁ hd₀ hd₁ rfl hhd₁, hmono₂ hd₁ hd₂ hhd₁ hhd₂,
    (hle₂ hd₂ hhd₂).1⟩

/-- **Counterexample to reusing `Y' ⊇ (Q')⁻¹` for the second descendant**:
splitting the symmetric regular `1 × 1` matrix `Q = [1, 3]` into `Q' = [1, 2]` and `Q'' = [2, 3]`
yields `Y' = [[1 / 2, 1]]` for `Q'`, which fails to enclose `(M'')⁻¹ 0 0 = 1 / 3` for `M'' = [[3]]
∈ Q''`, whereas computing `Y''` for `Q''` does enclose `(M'')⁻¹`. -/
theorem exists_counterexample_table2_repeated_invEncl :
    ∃ (Q : IntervalMatrix (Fin 1) (Fin 1)) (Y' Y'' : Matrix (Fin 1) (Fin 1) RealInterval)
      (M'' : Matrix (Fin 1) (Fin 1) ℝ),
      Q.IsSymmetric ∧
      (∀ M : Matrix (Fin 1) (Fin 1) ℝ, Q.mem M → M.IsSymm → IsUnit M) ∧
      invMatrixEncl (symHullEnclosureMethod (Fin 1)) (halveSymLeft Q 0 0) = some Y' ∧
      invMatrixEncl (symHullEnclosureMethod (Fin 1)) (halveSymRight Q 0 0) = some Y'' ∧
      (halveSymRight Q 0 0).mem M'' ∧ M''.IsSymm ∧ IsUnit M'' ∧
      ¬ (Y' 0 0).mem (M''⁻¹ 0 0) ∧ (Y'' 0 0).mem (M''⁻¹ 0 0) := by
  let Q : IntervalMatrix (Fin 1) (Fin 1) := Matrix.of ![ ![⟨1, 3, by norm_num⟩] ]
  have hQ : Q.IsSymmetric := fun i j ↦ by fin_cases i; fin_cases j; rfl
  have hreg : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, Q.mem M → M.IsSymm → IsUnit M := by
    intro M hM _
    have h00 : 1 ≤ M 0 0 ∧ M 0 0 ≤ 3 := by simpa [Q, RealInterval.mem_def] using hM 0 0
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    exact Ne.isUnit (by linarith)
  have hQ' : (halveSymLeft Q 0 0).IsSymmetric := halveSymLeft_isSymmetric hQ 0 0
  have hQ'' : (halveSymRight Q 0 0).IsSymmetric := halveSymRight_isSymmetric hQ 0 0
  have hreg' : ∀ M : Matrix (Fin 1) (Fin 1) ℝ,
      (halveSymLeft Q 0 0).mem M → M.IsSymm → IsUnit M :=
    fun M hM hs ↦ hreg M (IntervalMatrix.mem_of_subset (halveSymLeft_subset hQ 0 0) hM) hs
  have hreg'' : ∀ M : Matrix (Fin 1) (Fin 1) ℝ,
      (halveSymRight Q 0 0).mem M → M.IsSymm → IsUnit M :=
    fun M hM hs ↦ hreg M (IntervalMatrix.mem_of_subset (halveSymRight_subset hQ 0 0) hM) hs
  obtain ⟨Y', hY'⟩ := Option.isSome_iff_exists.mp (invMatrixEncl_symHull_isSome hQ' hreg')
  obtain ⟨Y'', hY''⟩ := Option.isSome_iff_exists.mp (invMatrixEncl_symHull_isSome hQ'' hreg'')
  let M'' : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![ ![3] ]
  have hM''_mem : (halveSymRight Q 0 0).mem M'' := fun i j ↦ by
    fin_cases i; fin_cases j
    have hlo : (Q 0 0).lo = 1 := rfl
    have hhi : (Q 0 0).hi = 3 := rfl
    simp [M'', halveSymRight_apply, RealInterval.mid_def, RealInterval.mem_def, hlo, hhi]
    norm_num
  have hM''_sym : M''.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
  have hM''_unit : IsUnit M'' := hreg'' M'' hM''_mem hM''_sym
  have hM''_inv : M''⁻¹ 0 0 = 1 / 3 := by
    have hmul := Matrix.mul_nonsing_inv M'' ((Matrix.isUnit_iff_isUnit_det M'').mp hM''_unit)
    have h00 := congrFun (congrFun hmul 0) 0
    simp only [M'', Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
      Matrix.cons_val_zero] at h00
    linarith
  have hnot_mem : ¬ (Y' 0 0).mem (M''⁻¹ 0 0) := by
    obtain ⟨col, hcol, hval⟩ :=
      (invMatrixEncl_eq_some_iff (symHullEnclosureMethod (Fin 1)) (halveSymLeft Q 0 0) Y').mp
        hY' 0
    obtain ⟨_, rfl⟩ := symHullEncl_eq_some_iff.mp hcol
    have hle_lo : (1 / 2 : ℝ) ≤ (Y' 0 0).lo := by
      rw [hval 0, intervalHull_lo]
      refine le_csInf
        ((symSolSet_nonempty (IntervalVec.singletonVec (Pi.single 0 1))
          (IntervalMatrix.isSymmetric_iff.mp hQ') hreg').image _) ?_
      rintro y ⟨x, ⟨M, v, hM, hv, -, hMx⟩, rfl⟩
      have hM00 := hM 0 0
      have hlo : (Q 0 0).lo = 1 := rfl
      have hhi : (Q 0 0).hi = 3 := rfl
      simp only [halveSymLeft_apply, and_self, or_self, ↓reduceIte, RealInterval.mem_def,
        halveIntervalLeft_lo, halveIntervalLeft_hi, RealInterval.mid_def, hlo, hhi] at hM00
      have hv0 : v 0 = 1 := by simpa using hv 0
      have hmul : M 0 0 * x 0 = 1 := by
        simpa [Matrix.mulVec, dotProduct, hv0] using congrFun hMx 0
      nlinarith [hM00.1, hM00.2]
    intro hmem
    linarith [hmem.1, hM''_inv]
  exact ⟨Q, Y', Y'', M'', hQ, hreg, hY', hY'', hM''_mem, hM''_sym, hM''_unit, hnot_mem,
    mem_inv_of_invMatrixEncl hY'' hM''_mem hM''_sym hM''_unit 0 0⟩

/-- End-to-end `ILSQ-PPS` lower-bound procedure: initializes the modified PPS
worklist on `(extendedIntervalMatrix A, extendedIntervalRhs b)` for the block coordinate
`Sum.inr k` representing `x k`, executes `ppsModRun`, and returns the resulting `(ω', L')`
state (or `none` if initialization or a step fails). -/
noncomputable def ilsqPpsRun {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (E : BasicEnclosureMethod (m ⊕ n))
    (A : IntervalMatrix m n) (b : IntervalVec m) (k : n) (ε : ℝ) (fuel : ℕ) :
    Option (WithTop ℝ × List (PPSModRecord (m ⊕ n))) :=
  match E.encl (extendedIntervalMatrix A) (extendedIntervalRhs b),
        invMatrixEncl E (extendedIntervalMatrix A) with
  | some X₀, some Y₀ =>
    let hd₀ : PPSModRecord (m ⊕ n) :=
      ⟨extendedIntervalMatrix A, extendedIntervalRhs b, (X₀ (Sum.inr k)).lo, Y₀, X₀⟩
    @ppsModRun (m ⊕ n) _ ⟨Sum.inr k⟩ _ E (Sum.inr k) ε fuel (⊤, [hd₀])
  | _, _ => none

private lemma coordImage_extendedSymSolSet_eq_lsqSolSet {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : IntervalMatrix m n) (b : IntervalVec m) (k : n) :
    (fun z : m ⊕ n → ℝ ↦ z (Sum.inr k)) ''
        symSolSet (extendedIntervalMatrix A) (extendedIntervalRhs b) =
      (fun x : n → ℝ ↦ x k) '' lsqSolSet A b := by
  rw [lsqSolSet_eq_extendedSolSet]
  ext y
  simp only [Set.mem_image, mem_symSolSet_iff, mem_extendedSolSet_iff]
  constructor
  · rintro ⟨z, ⟨Q, r, hQ, hr, hsym, hQz⟩, rfl⟩
    exact ⟨z ∘ Sum.inr, ⟨Q, r, z, hQ, hr, hsym, hQz, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨Q, r, z, hQ, hr, hsym, hQz, rfl⟩, rfl⟩
    exact ⟨z, ⟨Q, r, hQ, hr, hsym, hQz⟩, rfl⟩

/-- End-to-end soundness and monotone improvement of `ilsqPpsRun` for `lsqSolSet A b`:
whenever `m ≥ n`, `A.HasFullRank`, and initialization succeeds on the extended symmetric system,
`ilsqPpsRun` returns a nonempty worklist whose leading estimate satisfies
`(X₀ (Sum.inr k)).lo ≤ hd'.est ≤ min { x k | x ∈ lsqSolSet A b } ≤ ω'` and bounds every
least-squares solution coordinate from below. -/
theorem ilsqPpsRun_sound_for_lsqSolSet {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : IntervalMatrix m n} {b : IntervalVec m}
    (E : BasicEnclosureMethod (m ⊕ n)) (hmn : Fintype.card n ≤ Fintype.card m)
    (hA : A.HasFullRank) {X₀ : IntervalVec (m ⊕ n)}
    (hX₀ : E.encl (extendedIntervalMatrix A) (extendedIntervalRhs b) = some X₀)
    {Y₀ : Matrix (m ⊕ n) (m ⊕ n) RealInterval}
    (hY₀ : invMatrixEncl E (extendedIntervalMatrix A) = some Y₀)
    (k : n) (ε : ℝ) (fuel : ℕ) :
    ∃ (ω' : WithTop ℝ) (L' : List (PPSModRecord (m ⊕ n))) (hd' : PPSModRecord (m ⊕ n))
      (l_min : ℝ),
      ilsqPpsRun E A b k ε fuel = some (ω', L') ∧
      L'.head? = some hd' ∧
      IsLeast ((fun x : n → ℝ ↦ x k) '' lsqSolSet A b) l_min ∧
      (X₀ (Sum.inr k)).lo ≤ hd'.est ∧
      hd'.est ≤ l_min ∧
      (l_min : WithTop ℝ) ≤ ω' ∧
      (∀ x ∈ lsqSolSet A b, hd'.est ≤ x k) := by
  have hsym : (extendedIntervalMatrix A).IsSymmetric := extendedIntervalMatrix_isSymmetric A
  have hreg : ∀ Q : Matrix (m ⊕ n) (m ⊕ n) ℝ,
      (extendedIntervalMatrix A).mem Q → Q.IsSymm → IsUnit Q :=
    (extendedIntervalMatrix_isRegularOnSymm_iff_hasFullRank hmn A).mpr hA
  obtain ⟨l_min, hl_sym⟩ :=
    exists_isLeast_symSolSet (extendedIntervalRhs b) hsym hreg (Sum.inr k)
  have hl_lsq : IsLeast ((fun x : n → ℝ ↦ x k) '' lsqSolSet A b) l_min := by
    simpa only [coordImage_extendedSymSolSet_eq_lsqSolSet] using hl_sym
  let hd₀ : PPSModRecord (m ⊕ n) :=
    ⟨extendedIntervalMatrix A, extendedIntervalRhs b, (X₀ (Sum.inr k)).lo, Y₀, X₀⟩
  have hinv₀ := ppsModInit_invariant hsym hX₀ hY₀ hl_sym
  obtain ⟨ω', L', hrun, -, hinv', hmono, hle⟩ :=
    @ppsModRun_invariant (m ⊕ n) _ ⟨Sum.inr k⟩ _ (extendedIntervalMatrix A)
      (extendedIntervalRhs b) E (Sum.inr k) hreg ε fuel l_min hl_sym ⊤ [hd₀] hinv₀
  obtain ⟨hd', hhd'⟩ := head?_exists_of_ne_nil hinv'.2.1
  have hrun_ilsq : ilsqPpsRun E A b k ε fuel = some (ω', L') := by
    simp only [ilsqPpsRun, hX₀, hY₀]
    exact hrun
  have ⟨hd_est_le, hl_le_ω'⟩ := hle hd' hhd'
  refine ⟨ω', L', hd', l_min, hrun_ilsq, hhd', hl_lsq, hmono hd₀ hd' rfl hhd',
    hd_est_le, hl_le_ω', fun x hx ↦ hd_est_le.trans (hl_lsq.2 ⟨x, hx, rfl⟩)⟩

/-- Unconditional instantiation of `ilsqPpsRun` via `symHullEnclosureMethod (m ⊕ n)`:
for any full-rank `m × n` interval system with `m ≥ n`, `ilsqPpsRun` unconditionally succeeds and
produces a sound lower bound for `lsqSolSet A b`. -/
theorem ilsqPpsRun_symHull_sound {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : IntervalMatrix m n} (b : IntervalVec m)
    (hmn : Fintype.card n ≤ Fintype.card m) (hA : A.HasFullRank)
    (k : n) (ε : ℝ) (fuel : ℕ) :
    ∃ (ω' : WithTop ℝ) (L' : List (PPSModRecord (m ⊕ n))) (hd' : PPSModRecord (m ⊕ n))
      (l_min : ℝ),
      ilsqPpsRun (symHullEnclosureMethod (m ⊕ n)) A b k ε fuel = some (ω', L') ∧
      L'.head? = some hd' ∧
      IsLeast ((fun x : n → ℝ ↦ x k) '' lsqSolSet A b) l_min ∧
      hd'.est ≤ l_min ∧
      (l_min : WithTop ℝ) ≤ ω' ∧
      (∀ x ∈ lsqSolSet A b, hd'.est ≤ x k) := by
  have hsym : (extendedIntervalMatrix A).IsSymmetric := extendedIntervalMatrix_isSymmetric A
  have hreg : ∀ Q : Matrix (m ⊕ n) (m ⊕ n) ℝ,
      (extendedIntervalMatrix A).mem Q → Q.IsSymm → IsUnit Q :=
    (extendedIntervalMatrix_isRegularOnSymm_iff_hasFullRank hmn A).mpr hA
  let E := symHullEnclosureMethod (m ⊕ n)
  have hX₀_ex : ∃ X₀, E.encl (extendedIntervalMatrix A) (extendedIntervalRhs b) = some X₀ :=
    ⟨_, symHullEncl_eq_some_iff.mpr ⟨⟨hsym, hreg⟩, rfl⟩⟩
  obtain ⟨X₀, hX₀⟩ := hX₀_ex
  obtain ⟨Y₀, hY₀⟩ := Option.isSome_iff_exists.mp (invMatrixEncl_symHull_isSome hsym hreg)
  obtain ⟨ω', L', hd', l_min, hrun, hhd', hl_lsq, -, hd_est_le, hl_le_ω', hbound⟩ :=
    ilsqPpsRun_sound_for_lsqSolSet E hmn hA hX₀ hY₀ k ε fuel
  exact ⟨ω', L', hd', l_min, hrun, hhd', hl_lsq, hd_est_le, hl_le_ω', hbound⟩

end ModifiedPPS

end Papers.arxiv_2001_07146
