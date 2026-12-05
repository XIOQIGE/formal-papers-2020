module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cezar-Constantin Andrici, Ştefan Ciobâcă,
   "Who Verifies the Verifiers? A Computer-Checked Implementation of the DPLL Algorithm in
   Dafny", arXiv:2007.10842, https://arxiv.org/abs/2007.10842. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DPLL
public import Papers.arxiv_2007_10842.Heuristics
public import Papers.arxiv_2007_10842.Operations
import Mathlib.Tactic.Linarith

/-!
# Verified DPLL Solver (`solve`, `step`, Algorithm 1, and `Int32` Bounds; `arXiv:2007.10842`)

This module formalizes the core mutually recursive DPLL solver (`solveWith` and `stepWith`,
modeling `solve()` and `step(literal, value)` from Section 3.3 and Figure 3 of `main.tex`,
lines 774–974), proves soundness, completeness, termination, and state restoration for every
valid branching heuristic (`IsValidLiteralSelector`), instantiates the solver with the MOMS
heuristic (`solveFormulaMOMS`) and first-unset-literal heuristic (`solveFormulaFirst`),
formalizes Algorithm 1 (`dpllRecursive`, `main.tex` lines 334–361), proves equivalence with
upstream `Cslib.Algorithms.Lean.DPLL.solve`, and establishes the signed 32-bit machine integer
index bounds (`FitsInt32`, Section 1 item 1, `main.tex` lines 274–277).

## Main definitions

* `Papers.arxiv_2007_10842.SatResult`: `SAT(tau)` / `UNSAT` return datatype (`SAT_UNSAT`).
* `Papers.arxiv_2007_10842.solveWith`, `stepWith`: mutually recursive verified DPLL solver
  and branching step matching Section 3.3 and Figure 3 (`fig:flowchartsolve`).
* `Papers.arxiv_2007_10842.solveMOMS`, `solveFormulaMOMS`, `solveFirst`, `solveFormulaFirst`:
  concrete solver instantiations with MOMS and first-unset-literal heuristics.
* `Papers.arxiv_2007_10842.dpllRecursive`: functional DPLL matching Algorithm 1 (`main.tex`
  lines 334–361).
* `Papers.arxiv_2007_10842.Int32Range`, `FitsInt32`: signed 32-bit machine-integer bounds.

## Main results

* `Papers.arxiv_2007_10842.solveWith_spec`: complete Hoare specification of `solve()`
  (lines 781–810), including soundness, completeness, and exact state restoration.
* `Papers.arxiv_2007_10842.stepWith_spec`: complete Hoare specification of `step()`
  (lines 936–974).
* `Papers.arxiv_2007_10842.solveFormulaMOMS_isSat_iff`: end-to-end decision theorem against
  canonical `Cslib.Logic.PL.CNF.Satisfiable`.
* `Papers.arxiv_2007_10842.solveFormulaMOMS_eq_cslib_dpll`: exact agreement with upstream
  `Cslib.Algorithms.Lean.DPLL.solve`.
* `Papers.arxiv_2007_10842.dpllRecursive_isSat_iff`: soundness, completeness, and termination
  of Algorithm 1.
* `Papers.arxiv_2007_10842.valid_fitsInt32`: signed 32-bit overflow-freedom invariant.
-/

public section

namespace Papers.arxiv_2007_10842

open Cslib.Logic.PL FormulaState

/-- Result datatype modeling `SAT_UNSAT` (`main.tex` lines 781, 801, 936, 961). -/
inductive SatResult : Type
  /-- Satisfiable, carrying a satisfying partial truth assignment `tau`. -/
  | sat (tau : List ℤ)
  /-- Unsatisfiable (no extension of the current assignment satisfies the formula). -/
  | unsat
  deriving DecidableEq, Repr

/-- Whether a `SatResult` is `.sat _`. -/
@[expose] def SatResult.isSat : SatResult → Bool
  | .sat _ => true
  | .unsat => false

/-- `(.sat tau).isSat` evaluates to `true`. -/
@[simp] theorem SatResult.isSat_sat (tau : List ℤ) : (SatResult.sat tau).isSat = true := rfl

/-- `SatResult.unsat.isSat` evaluates to `false`. -/
@[simp] theorem SatResult.isSat_unsat : SatResult.unsat.isSat = false := rfl

/-! ### Mutually recursive `solve` and `step` (Section 3.3 & Figure 3, `main.tex` lines 774–974) -/

mutual

/-- Mutually recursive DPLL entry point parameterized by a branching literal selector `chooseLit`,
matching `solve()` and Figure 3 (`main.tex` lines 781–811, 838–923). Termination uses the
lexicographic rank `(s.countUnset, 1)`, encoded as `2 * s.countUnset + 1`. -/
@[expose] def solveWith (chooseLit : FormulaState → ℤ) (s : FormulaState) :
    SatResult × FormulaState :=
  if s.hasEmptyClause then
    (.unsat, s)
  else if s.isEmpty then
    (.sat s.truthAssignment.toList, s)
  else
    let ℓ := chooseLit s
    let r₁ := stepWith chooseLit s ℓ true
    if r₁.1.isSat then
      r₁
    else
      if _hlt : r₁.2.countUnset ≤ s.countUnset then
        stepWith chooseLit r₁.2 ℓ false
      else
        (.unsat, r₁.2)
termination_by 2 * s.countUnset + 1
decreasing_by
  · omega
  · dsimp only [ℓ, r₁] at _hlt ⊢; omega

/-- Single branching step: open a new decision level, call `setLiteral literal value` (which
performs unit propagation), recursively call `solveWith`, and revert the decision level,
matching `step(literal, value)` (`main.tex` lines 925–974). Termination uses the lexicographic
rank `(s.countUnset, 0)`, encoded as `2 * s.countUnset`. -/
@[expose] def stepWith (chooseLit : FormulaState → ℤ) (s : FormulaState)
    (literal : ℤ) (value : Bool) : SatResult × FormulaState :=
  let s₁ := s.increaseDecisionLevel
  let s₂ := s₁.setLiteral literal value
  if _hlt : s₂.countUnset < s.countUnset then
    let r := solveWith chooseLit s₂
    (r.1, r.2.revertLastDecisionLevel)
  else
    (.unsat, s₂.revertLastDecisionLevel)
termination_by 2 * s.countUnset
decreasing_by
  dsimp only [s₁, s₂] at _hlt ⊢; omega

end

/-! ### Hoare specification predicates for `solve` and `step` -/

/-- Postcondition bundle of `solveWith` (`main.tex` lines 792–808), strengthened with explicit
witness validity and model evaluation for `SAT(tau)`. -/
def SolvePost (s : FormulaState) (res : SatResult) (s' : FormulaState) : Prop :=
  s'.Valid ∧
  s'.decisionLevel = s.decisionLevel ∧
  s'.assignmentsTrace = s.assignmentsTrace ∧
  s'.truthAssignment = s.truthAssignment ∧
  s'.variablesCount = s.variablesCount ∧
  s'.clauses = s.clauses ∧
  (∀ i : ℕ, (i : ℤ) ≤ s'.decisionLevel → s.getDecisionLevel i = s'.getDecisionLevel i) ∧
  (s'.decisionLevel > -1 →
    s'.traceDLStart[s'.decisionLevel.toNat]?.getD 0 <
      s'.traceDLEnd[s'.decisionLevel.toNat]?.getD 0) ∧
  s'.countUnset = s.countUnset ∧
  (∀ tau, res = .sat tau →
    validValuesTruthAssignment s.variablesCount tau ∧
    Extends s.truthAssignment.toList (completeAssignment tau) ∧
    (toCNF s.clauses).eval (completeAssignment tau) = true ∧
    isSatisfiableExtend s.clauses s.truthAssignment.toList) ∧
  (res = .unsat → ¬ isSatisfiableExtend s.clauses s.truthAssignment.toList)

/-- Postcondition bundle of `stepWith` (`main.tex` lines 952–971), including exact state
restoration and satisfiability equivalence on `truthAssignment[variable := val]`. -/
def StepPost (s : FormulaState) (literal : ℤ) (value : Bool)
    (res : SatResult) (s' : FormulaState) : Prop :=
  let vi := convertLVtoVI literal value
  s'.Valid ∧
  s'.decisionLevel = s.decisionLevel ∧
  s'.assignmentsTrace = s.assignmentsTrace ∧
  s'.truthAssignment = s.truthAssignment ∧
  s'.variablesCount = s.variablesCount ∧
  s'.clauses = s.clauses ∧
  (∀ i : ℕ, (i : ℤ) ≤ s'.decisionLevel → s.getDecisionLevel i = s'.getDecisionLevel i) ∧
  (s'.decisionLevel > -1 →
    s'.traceDLStart[s'.decisionLevel.toNat]?.getD 0 <
      s'.traceDLEnd[s'.decisionLevel.toNat]?.getD 0) ∧
  s'.countUnset = s.countUnset ∧
  (∀ tau, res = .sat tau →
    validValuesTruthAssignment s.variablesCount tau ∧
    Extends s.truthAssignment.toList (completeAssignment tau) ∧
    (toCNF s.clauses).eval (completeAssignment tau) = true ∧
    isSatisfiableExtend s.clauses (s.truthAssignment.toList.set vi.1 vi.2)) ∧
  (res = .unsat → ¬ isSatisfiableExtend s.clauses (s.truthAssignment.toList.set vi.1 vi.2))

private theorem stepWith_spec_of_ih {chooseLit : FormulaState → ℤ}
    {s : FormulaState}
    (ih : ∀ s' : FormulaState, s'.countUnset < s.countUnset →
      s'.Valid →
      (s'.decisionLevel > -1 →
        s'.traceDLStart[s'.decisionLevel.toNat]?.getD 0 <
          s'.traceDLEnd[s'.decisionLevel.toNat]?.getD 0) →
      SolvePost s' (solveWith chooseLit s').1 (solveWith chooseLit s').2)
    (hvalid : s.Valid)
    (hdl_lt : s.decisionLevel < (s.variablesCount : ℤ) - 1)
    (htop : s.decisionLevel > -1 →
      s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
        s.traceDLEnd[s.decisionLevel.toNat]?.getD 0)
    {literal : ℤ} (hlit : validLiteral s.variablesCount literal)
    (hunset : s.litVal literal = -1) (value : Bool) :
    StepPost s literal value
      (stepWith chooseLit s literal value).1 (stepWith chooseLit s literal value).2 := by
  have htop' : 0 ≤ s.decisionLevel →
      s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
        s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 := fun h0 ↦ htop (by omega)
  obtain ⟨h₁_valid, h₁_dl, h₁_se, _, h₁_lower, h₁_ghost, h₁_truth, h₁_cls, h₁_vars⟩ :=
    increaseDecisionLevel_spec hvalid hdl_lt htop'
  set s₁ := s.increaseDecisionLevel
  set s₂ := s₁.setLiteral literal value
  have h₁_dl_nonneg : 0 ≤ s₁.decisionLevel := by
    have := hvalid.trace_ok.dl_bounds; omega
  have h₁_lit : validLiteral s₁.variablesCount literal := h₁_vars.symm ▸ hlit
  have h₁_unset : s₁.litVal literal = -1 := by
    change getLiteralValue s₁.truthAssignment.toList literal = -1
    rw [h₁_truth]; exact hunset
  obtain ⟨h₂_valid, h₂_dl, h₂_vars, h₂_cls, h₂_start, h₂_lt, h₂_end_lt, h₂_prefix,
    h₂_union, h₂_lower, h₂_cnt, h₂_equiv, _⟩ :=
    setLiteral_spec s₁ h₁_valid h₁_lit h₁_unset h₁_dl_nonneg value
  have h₁_cnt_eq : s₁.countUnset = s.countUnset := by
    simp only [countUnset, h₁_truth]
  have hlt_cnt : s₂.countUnset < s.countUnset := h₁_cnt_eq ▸ h₂_cnt
  have h₂_dl_eq : s₂.decisionLevel = s.decisionLevel + 1 := h₂_dl.trans h₁_dl
  have h₂_top : s₂.decisionLevel > -1 →
      s₂.traceDLStart[s₂.decisionLevel.toNat]?.getD 0 <
        s₂.traceDLEnd[s₂.decisionLevel.toNat]?.getD 0 := fun _ ↦ by
    rw [h₂_dl]; exact h₂_lt
  have hstep_eq :
      stepWith chooseLit s literal value =
        ((solveWith chooseLit s₂).1, (solveWith chooseLit s₂).2.revertLastDecisionLevel) := by
    rw [stepWith]
    have hlt' : (s.increaseDecisionLevel.setLiteral literal value).countUnset < s.countUnset :=
      hlt_cnt
    simp only [hlt', ↓reduceDIte]
    rfl
  rw [hstep_eq]
  dsimp only
  obtain ⟨h₃_valid, h₃_dl, h₃_ghost, h₃_truth, h₃_vars, h₃_cls, h₃_layers, _, _,
    h₃_sat, h₃_unsat⟩ := ih s₂ hlt_cnt h₂_valid h₂_top
  set res := (solveWith chooseLit s₂).1
  set s₃ := (solveWith chooseLit s₂).2
  have h₃_dl_nonneg : 0 ≤ s₃.decisionLevel := by omega
  obtain ⟨h₄_dl, h₄_ghost, h₄_valid, h₄_layers, h₄_top, h₄_vars, h₄_cls⟩ :=
    revertLastDecisionLevel_spec h₃_valid h₃_dl_nonneg
  set s₄ := s₃.revertLastDecisionLevel
  have h₄_dl_eq : s₄.decisionLevel = s.decisionLevel := by omega
  have hdisj : Disjoint s.assignmentsTrace (s₂.getDecisionLevel s₂.decisionLevel.toNat) := by
    apply disjoint_assignmentsTrace_topLayer h₂_valid (h₂_dl.symm ▸ h₁_dl_nonneg)
    intro p hp
    have hp₁ : p ∈ s₁.assignmentsTrace := h₁_ghost.symm ▸ hp
    obtain ⟨i, hi, hpEq⟩ := h₁_valid.trace_ok.ghost_subset_trace h₁_dl_nonneg p hp₁
    have hi_start : i < s₂.traceDLStart[s₂.decisionLevel.toNat]?.getD 0 := by
      rw [h₂_dl, h₂_start, h₁_se]; exact hi
    have hpref := h₂_prefix i hi
    exact ⟨i, hi_start, by rw [hpref.1, hpref.2, hpEq]⟩
  have h₃_top_layer : s₂.getDecisionLevel s₂.decisionLevel.toNat =
      s₃.getDecisionLevel s₃.decisionLevel.toNat := by
    rw [h₃_dl]
    exact h₃_layers s₂.decisionLevel.toNat (by omega)
  have h₄_ghost_eq : s₄.assignmentsTrace = s.assignmentsTrace := by
    rw [h₄_ghost, h₃_ghost, ← h₃_top_layer, h₂_union, h₁_ghost]
    rw [← h₂_dl, Finset.union_sdiff_cancel_right hdisj]
  have h₄_vars_eq : s₄.variablesCount = s.variablesCount :=
    h₄_vars.trans (h₃_vars.trans (h₂_vars.trans h₁_vars))
  have h₄_cls_eq : s₄.clauses = s.clauses :=
    h₄_cls.trans (h₃_cls.trans (h₂_cls.trans h₁_cls))
  have h₄_truth_eq : s₄.truthAssignment = s.truthAssignment :=
    Valid.truthAssignment_eq_of_assignmentsTrace_eq h₄_valid hvalid h₄_vars_eq h₄_ghost_eq
  have h₄_cnt_eq : s₄.countUnset = s.countUnset := by
    simp only [countUnset, h₄_truth_eq]
  have h₄_layers_eq : ∀ i : ℕ, (i : ℤ) ≤ s₄.decisionLevel →
      s.getDecisionLevel i = s₄.getDecisionLevel i := by
    intro i hi
    have hi_lt : i < s₁.decisionLevel.toNat := by omega
    have h01 := h₁_lower i hi_lt
    have h12 := h₂_lower i hi_lt
    have h23 := h₃_layers i (by omega)
    have h34 := h₄_layers i hi
    exact h01.trans (h12.trans (h23.trans h34))
  have h₂_ext : ∀ σ : ℕ → Bool, Extends s₂.truthAssignment.toList σ →
      Extends s.truthAssignment.toList σ := by
    intro σ hσ
    rw [extends_iff] at hσ ⊢
    intro i hi
    have hi_lt : i < s.variablesCount := by simpa [hvalid.truth_ok.truthAssignment_size] using hi
    have hi_sz : i < s.truthAssignment.size := hvalid.truth_ok.truthAssignment_size.symm ▸ hi_lt
    have hi_sz₂ : i < s₂.truthAssignment.size := by
      rw [h₂_valid.truth_ok.truthAssignment_size, h₂_vars, h₁_vars]; exact hi_lt
    have hi_len₂ : i < s₂.truthAssignment.toList.length := by simpa using hi_sz₂
    have hg : s.truthAssignment[i]?.getD (-1) = s.truthAssignment.toList[i] := by
      rw [Array.getElem?_eq_getElem hi_sz, Option.getD_some]; rfl
    have hg₂ : s₂.truthAssignment[i]?.getD (-1) = s₂.truthAssignment.toList[i] := by
      rw [Array.getElem?_eq_getElem hi_sz₂, Option.getD_some]; rfl
    constructor
    · intro h0
      have hm : (i, false) ∈ s.assignmentsTrace :=
        (hvalid.mem_trace_iff i false).mpr ⟨hi_lt, hg.trans h0⟩
      have hm₂ : (i, false) ∈ s₂.assignmentsTrace := by
        rw [h₂_union, h₁_ghost]; exact Finset.mem_union_left _ hm
      have h0₂ : s₂.truthAssignment.toList[i] = 0 :=
        hg₂.symm.trans ((h₂_valid.mem_trace_iff i false).mp hm₂).2
      exact (hσ i hi_len₂).1 h0₂
    · intro h1
      have hm : (i, true) ∈ s.assignmentsTrace :=
        (hvalid.mem_trace_iff i true).mpr ⟨hi_lt, hg.trans h1⟩
      have hm₂ : (i, true) ∈ s₂.assignmentsTrace := by
        rw [h₂_union, h₁_ghost]; exact Finset.mem_union_left _ hm
      have h1₂ : s₂.truthAssignment.toList[i] = 1 :=
        hg₂.symm.trans ((h₂_valid.mem_trace_iff i true).mp hm₂).2
      exact (hσ i hi_len₂).2 h1₂
  have hsat_equiv :
      isSatisfiableExtend s.clauses
        (s.truthAssignment.toList.set (convertLVtoVI literal value).1
          (convertLVtoVI literal value).2) ↔
      isSatisfiableExtend s₂.clauses s₂.truthAssignment.toList := by
    rw [← h₁_cls, ← h₁_truth]
    exact h₂_equiv
  refine ⟨h₄_valid, h₄_dl_eq, h₄_ghost_eq, h₄_truth_eq, h₄_vars_eq, h₄_cls_eq,
    h₄_layers_eq, h₄_top, h₄_cnt_eq, ?_, ?_⟩
  · intro tau hres
    obtain ⟨htau_val, htau_ext₂, htau_eval, htau_sat₂⟩ := h₃_sat tau hres
    rw [h₂_vars, h₁_vars] at htau_val
    rw [h₂_cls, h₁_cls] at htau_eval
    exact ⟨htau_val, h₂_ext _ htau_ext₂, htau_eval, hsat_equiv.mpr htau_sat₂⟩
  · intro hres hsat_set
    exact h₃_unsat hres (hsat_equiv.mp hsat_set)

/-- Complete Hoare specification of `solveWith` (`main.tex` lines 781–811) for any valid
branching literal selector `chooseLit`: preserves `Valid`, restores `decisionLevel`,
`assignmentsTrace`, `truthAssignment`, `countUnset`, and all decision layers `0..decisionLevel`,
returns a valid satisfying witness on `SAT`, and certifies unsatisfiability on `UNSAT`. -/
theorem solveWith_spec {chooseLit : FormulaState → ℤ}
    (hChoose : IsValidLiteralSelector chooseLit) (s : FormulaState)
    (hvalid : s.Valid)
    (htop : s.decisionLevel > -1 →
      s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
        s.traceDLEnd[s.decisionLevel.toNat]?.getD 0) :
    SolvePost s (solveWith chooseLit s).1 (solveWith chooseLit s).2 := by
  induction hn : s.countUnset using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    have ih' : ∀ s' : FormulaState, s'.countUnset < s.countUnset →
        s'.Valid →
        (s'.decisionLevel > -1 →
          s'.traceDLStart[s'.decisionLevel.toNat]?.getD 0 <
            s'.traceDLEnd[s'.decisionLevel.toNat]?.getD 0) →
        SolvePost s' (solveWith chooseLit s').1 (solveWith chooseLit s').2 :=
      fun s' hlt hv ht ↦ ih s'.countUnset (hn ▸ hlt) s' hv ht rfl
    by_cases hemp : s.hasEmptyClause = true
    · have hsol : solveWith chooseLit s = (.unsat, s) := by
        rw [solveWith]; simp only [hemp, ↓reduceIte]
      rw [hsol]
      exact ⟨hvalid, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, htop, rfl,
        (fun _ h ↦ by cases h),
        fun _ ↦ not_isSatisfiableExtend_of_hasEmptyClause hvalid hemp⟩
    · have hno : s.hasEmptyClause = false := Bool.eq_false_iff.mpr hemp
      by_cases hsat : s.isEmpty = true
      · have hsol : solveWith chooseLit s = (.sat s.truthAssignment.toList, s) := by
          rw [solveWith]; simp only [hno, Bool.false_eq_true, ↓reduceIte, hsat]
        rw [hsol]
        refine ⟨hvalid, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, htop, rfl, ?_,
          fun h ↦ by cases h⟩
        intro tau htau
        injection htau with hEq
        subst hEq
        exact ⟨hvalid.validValuesTruthAssignment,
          extends_completeAssignment s.truthAssignment.toList,
          eval_completeAssignment_of_isEmpty hvalid hsat,
          isSatisfiableExtend_of_isEmpty hvalid hsat⟩
      · have hne : s.isEmpty = false := Bool.eq_false_iff.mpr hsat
        have hpos : 0 < s.countUnset :=
          countUnset_pos_of_not_hasEmptyClause_of_not_isEmpty hvalid hno hne
        have hdl_lt : s.decisionLevel < (s.variablesCount : ℤ) - 1 :=
          hvalid.decisionLevel_lt_sub_one_of_countUnset_pos (fun h0 ↦ htop (by omega)) hpos
        obtain ⟨hlit, hunset⟩ := hChoose.apply hvalid hno hne
        let ℓ := chooseLit s
        obtain ⟨h₁_valid, h₁_dl, h₁_ghost, h₁_truth, h₁_vars, h₁_cls, h₁_layers,
          h₁_top, h₁_cnt, h₁_sat, h₁_unsat⟩ :=
          stepWith_spec_of_ih ih' hvalid hdl_lt htop hlit hunset true
        set r₁ := stepWith chooseLit s ℓ true
        have hbranch := isSatisfiableExtend_branch_iff (clauses := s.clauses)
          hvalid.validValuesTruthAssignment hlit hunset
        cases hr₁ : r₁.1 with
        | sat tau =>
          have hsol : solveWith chooseLit s = (.sat tau, r₁.2) := by
            rw [solveWith]
            simp only [hno, hne, Bool.false_eq_true, ↓reduceIte]
            change (if r₁.1.isSat = true then r₁ else _) = (.sat tau, r₁.2)
            rw [hr₁]
            simp only [SatResult.isSat_sat, ↓reduceIte]
            exact Prod.ext hr₁ rfl
          rw [hsol]
          refine ⟨h₁_valid, h₁_dl, h₁_ghost, h₁_truth, h₁_vars, h₁_cls, h₁_layers,
            h₁_top, h₁_cnt, ?_, fun h ↦ by cases h⟩
          intro tau' hEq
          injection hEq with hEq'
          subst hEq'
          obtain ⟨hv, hext, heval, hsatT⟩ := h₁_sat tau hr₁
          exact ⟨hv, hext, heval, hbranch.mpr (Or.inl hsatT)⟩
        | unsat =>
          have hle_cnt : r₁.2.countUnset ≤ s.countUnset := by omega
          have hsol : solveWith chooseLit s = stepWith chooseLit r₁.2 ℓ false := by
            rw [solveWith]
            simp only [hno, hne, Bool.false_eq_true, ↓reduceIte]
            change (if r₁.1.isSat = true then r₁
              else if _ : r₁.2.countUnset ≤ s.countUnset then stepWith chooseLit r₁.2 ℓ false
              else (.unsat, r₁.2)) = stepWith chooseLit r₁.2 ℓ false
            rw [hr₁]
            simp only [SatResult.isSat_unsat, Bool.false_eq_true, ↓reduceIte, hle_cnt, ↓reduceDIte]
          rw [hsol]
          have h₁_ih : ∀ s' : FormulaState, s'.countUnset < r₁.2.countUnset →
              s'.Valid →
              (s'.decisionLevel > -1 →
                s'.traceDLStart[s'.decisionLevel.toNat]?.getD 0 <
                  s'.traceDLEnd[s'.decisionLevel.toNat]?.getD 0) →
              SolvePost s' (solveWith chooseLit s').1 (solveWith chooseLit s').2 :=
            fun s' hlt hv ht ↦ ih' s' (by omega) hv ht
          have h₁_dl_lt : r₁.2.decisionLevel < (r₁.2.variablesCount : ℤ) - 1 := by
            rw [h₁_dl, h₁_vars]; exact hdl_lt
          have h₁_lit : validLiteral r₁.2.variablesCount ℓ := h₁_vars.symm ▸ hlit
          have h₁_unset : r₁.2.litVal ℓ = -1 := by
            change getLiteralValue r₁.2.truthAssignment.toList ℓ = -1
            rw [h₁_truth]; exact hunset
          obtain ⟨h₂_valid, h₂_dl, h₂_ghost, h₂_truth, h₂_vars, h₂_cls, h₂_layers,
            h₂_top, h₂_cnt, h₂_sat, h₂_unsat⟩ :=
            stepWith_spec_of_ih h₁_ih h₁_valid h₁_dl_lt h₁_top h₁_lit h₁_unset false
          refine ⟨h₂_valid, h₂_dl.trans h₁_dl, h₂_ghost.trans h₁_ghost, h₂_truth.trans h₁_truth,
            h₂_vars.trans h₁_vars, h₂_cls.trans h₁_cls,
            fun i hi ↦ (h₁_layers i (h₂_dl ▸ hi)).trans (h₂_layers i hi),
            h₂_top, h₂_cnt.trans h₁_cnt, ?_, ?_⟩
          · intro tau hres
            obtain ⟨hv, hext, heval, hsatF⟩ := h₂_sat tau hres
            rw [h₁_vars] at hv
            rw [h₁_truth] at hext hsatF
            rw [h₁_cls] at heval hsatF
            exact ⟨hv, hext, heval, hbranch.mpr (Or.inr hsatF)⟩
          · intro hres
            have hnotT := h₁_unsat hr₁
            have hnotF := h₂_unsat hres
            rw [h₁_cls, h₁_truth] at hnotF
            rw [hbranch]
            exact not_or.mpr ⟨hnotT, hnotF⟩

/-- Complete Hoare specification of `stepWith` (`main.tex` lines 936–974) for any valid
branching literal selector `chooseLit`. -/
theorem stepWith_spec {chooseLit : FormulaState → ℤ}
    (hChoose : IsValidLiteralSelector chooseLit) (s : FormulaState)
    (hvalid : s.Valid)
    (hdl_lt : s.decisionLevel < (s.variablesCount : ℤ) - 1)
    (htop : s.decisionLevel > -1 →
      s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
        s.traceDLEnd[s.decisionLevel.toNat]?.getD 0)
    {literal : ℤ} (hlit : validLiteral s.variablesCount literal)
    (hunset : s.litVal literal = -1) (value : Bool) :
    StepPost s literal value
      (stepWith chooseLit s literal value).1 (stepWith chooseLit s literal value).2 :=
  stepWith_spec_of_ih (fun s' _ hv ht ↦ solveWith_spec hChoose s' hv ht)
    hvalid hdl_lt htop hlit hunset value

/-! ### Top-level entrypoints and equivalence with `Cslib.Algorithms.Lean.DPLL` -/

/-- Run the verified DPLL solver with the MOMS variable ordering heuristic. -/
@[expose] def solveMOMS (s : FormulaState) : SatResult × FormulaState :=
  solveWith chooseLiteralMOMS s

/-- Run the verified DPLL solver with the first-unset-literal heuristic. -/
@[expose] def solveFirst (s : FormulaState) : SatResult × FormulaState :=
  solveWith chooseLiteralFirst s

/-- Solve a CNF formula `(n, clauses)` from its initial state using a heuristic `chooseLit`. -/
@[expose] def solveFormulaWith (chooseLit : FormulaState → ℤ)
    (n : ℕ) (clauses : List (List ℤ)) : SatResult :=
  (solveWith chooseLit (FormulaState.init n clauses)).1

/-- Solve a CNF formula `(n, clauses)` using the verified MOMS DPLL solver. -/
@[expose] def solveFormulaMOMS (n : ℕ) (clauses : List (List ℤ)) : SatResult :=
  solveFormulaWith chooseLiteralMOMS n clauses

/-- Solve a CNF formula `(n, clauses)` using the first-unset-literal DPLL solver. -/
@[expose] def solveFormulaFirst (n : ℕ) (clauses : List (List ℤ)) : SatResult :=
  solveFormulaWith chooseLiteralFirst n clauses

/-- End-to-end soundness, completeness, and termination of `solveFormulaWith` for every valid
branching heuristic `chooseLit` and every well-formed CNF formula `(n, clauses)`. -/
theorem solveFormulaWith_spec {chooseLit : FormulaState → ℤ}
    (hChoose : IsValidLiteralSelector chooseLit) {n : ℕ} {clauses : List (List ℤ)}
    (hclauses : ∀ c ∈ clauses, ∀ ℓ ∈ c, validLiteral n ℓ) :
    (∀ tau, solveFormulaWith chooseLit n clauses = .sat tau →
      validValuesTruthAssignment n tau ∧
      (toCNF clauses).eval (completeAssignment tau) = true) ∧
    (solveFormulaWith chooseLit n clauses = .unsat → ¬ (toCNF clauses).Satisfiable) ∧
    ((solveFormulaWith chooseLit n clauses).isSat = true ↔ (toCNF clauses).Satisfiable) := by
  have hinit := init_valid hclauses
  have htop : (FormulaState.init n clauses).decisionLevel > -1 →
      (FormulaState.init n clauses).traceDLStart[
          (FormulaState.init n clauses).decisionLevel.toNat]?.getD 0 <
        (FormulaState.init n clauses).traceDLEnd[
          (FormulaState.init n clauses).decisionLevel.toNat]?.getD 0 := fun hgt ↦ by
    rw [init_decisionLevel] at hgt
    omega
  obtain ⟨_, _, _, _, _, _, _, _, _, hsat, hunsat⟩ :=
    solveWith_spec hChoose (FormulaState.init n clauses) hinit htop
  have hrep : (FormulaState.init n clauses).truthAssignment.toList = List.replicate n (-1) :=
    init_truthAssignment_toList n clauses
  have hequiv : isSatisfiableExtend clauses (FormulaState.init n clauses).truthAssignment.toList ↔
      (toCNF clauses).Satisfiable := by
    rw [hrep]
    exact isSatisfiableExtend_replicate_neg_one n clauses
  have hsound : ∀ tau, solveFormulaWith chooseLit n clauses = .sat tau →
      validValuesTruthAssignment n tau ∧
      (toCNF clauses).eval (completeAssignment tau) = true := by
    intro tau hres
    obtain ⟨hv, _, heval, _⟩ := hsat tau hres
    exact ⟨hv, heval⟩
  have hcomp : solveFormulaWith chooseLit n clauses = .unsat → ¬ (toCNF clauses).Satisfiable := by
    intro hres
    exact mt hequiv.mpr (hunsat hres)
  refine ⟨hsound, hcomp, ?_⟩
  cases hres : solveFormulaWith chooseLit n clauses with
  | sat tau =>
    exact ⟨fun _ ↦ ⟨completeAssignment tau, (hsound tau hres).2⟩, fun _ ↦ rfl⟩
  | unsat =>
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (hcomp hres)⟩

/-- End-to-end soundness, completeness, and termination of the MOMS DPLL solver against
canonical `Cslib.Logic.PL.CNF.Satisfiable`. -/
theorem solveFormulaMOMS_isSat_iff {n : ℕ} {clauses : List (List ℤ)}
    (hclauses : ∀ c ∈ clauses, ∀ ℓ ∈ c, validLiteral n ℓ) :
    (solveFormulaMOMS n clauses).isSat = true ↔ (toCNF clauses).Satisfiable :=
  (solveFormulaWith_spec isValidLiteralSelector_chooseLiteralMOMS hclauses).2.2

/-- Exact witness soundness of `solveFormulaMOMS`: any returned assignment `tau` is valid and
its completion satisfies `toCNF clauses`. -/
theorem solveFormulaMOMS_sat {n : ℕ} {clauses : List (List ℤ)}
    (hclauses : ∀ c ∈ clauses, ∀ ℓ ∈ c, validLiteral n ℓ) {tau : List ℤ}
    (hres : solveFormulaMOMS n clauses = .sat tau) :
    validValuesTruthAssignment n tau ∧ (toCNF clauses).eval (completeAssignment tau) = true :=
  (solveFormulaWith_spec isValidLiteralSelector_chooseLiteralMOMS hclauses).1 tau hres

/-- Exact agreement between our verified MOMS DPLL solver and upstream
`Cslib.Algorithms.Lean.DPLL.solve` on every well-formed CNF formula. -/
theorem solveFormulaMOMS_eq_cslib_dpll {n : ℕ} {clauses : List (List ℤ)}
    (hclauses : ∀ c ∈ clauses, ∀ ℓ ∈ c, validLiteral n ℓ) :
    (solveFormulaMOMS n clauses).isSat =
      (Cslib.Algorithms.Lean.DPLL.solve (toCNF clauses)).isSat := by
  rw [Bool.eq_iff_iff, solveFormulaMOMS_isSat_iff hclauses,
    Cslib.Algorithms.Lean.DPLL.isSat_solve_iff]

/-! ### Algorithm 1 (`DPLL-recursive`, Section 2, `main.tex` lines 334–361) -/

/-- Repeatedly propagate all unit clauses in a state (the `while ∃ unit clause ∈ F` loop of
Algorithm 1, `main.tex` lines 344–347). -/
@[expose] def propagateUnitsLoop (s : FormulaState) : FormulaState :=
  match s.findUnitLiteral? with
  | none => s
  | some u =>
    let s₁ := s.setLiteral u true
    if _hlt : s₁.countUnset < s.countUnset then
      propagateUnitsLoop s₁
    else
      s₁
termination_by s.countUnset

/-- Specification of `propagateUnitsLoop`: preserves `Valid`, `decisionLevel`, `variablesCount`,
and `clauses`, never increases `countUnset`, and preserves `isSatisfiableExtend`. -/
theorem propagateUnitsLoop_spec (s : FormulaState) (hvalid : s.Valid)
    (hdl : 0 ≤ s.decisionLevel) :
    let s' := propagateUnitsLoop s
    s'.Valid ∧
    s'.decisionLevel = s.decisionLevel ∧
    s'.variablesCount = s.variablesCount ∧
    s'.clauses = s.clauses ∧
    s'.countUnset ≤ s.countUnset ∧
    (isSatisfiableExtend s.clauses s.truthAssignment.toList ↔
      isSatisfiableExtend s'.clauses s'.truthAssignment.toList) := by
  induction hn : s.countUnset using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases hfind : s.findUnitLiteral? with
    | none =>
      have hstep : propagateUnitsLoop s = s := by
        rw [propagateUnitsLoop]
        change (match s.findUnitLiteral? with | none => s | some _ => _) = s
        rw [hfind]
      rw [hstep]
      exact ⟨hvalid, rfl, rfl, rfl, hn.le, Iff.rfl⟩
    | some u =>
      obtain ⟨hu_valid, hu_unset, hu_equiv⟩ := findUnitLiteral?_some_spec hvalid hfind
      obtain ⟨h₁_valid, h₁_dl, h₁_vars, h₁_cls, _, _, _, _, _, _, h₁_cnt, h₁_equiv, _⟩ :=
        setLiteral_spec s hvalid hu_valid hu_unset hdl true
      set s₁ := s.setLiteral u true
      have hstep : propagateUnitsLoop s = propagateUnitsLoop s₁ := by
        rw [propagateUnitsLoop]
        change (match s.findUnitLiteral? with
          | none => s
          | some u =>
            let s₁ := s.setLiteral u true
            if _ : s₁.countUnset < s.countUnset then propagateUnitsLoop s₁ else s₁) =
          propagateUnitsLoop s₁
        rw [hfind]
        change (if _ : s₁.countUnset < s.countUnset then propagateUnitsLoop s₁ else s₁) =
          propagateUnitsLoop s₁
        simp only [h₁_cnt, ↓reduceDIte]
      rw [hstep]
      have hrec := ih s₁.countUnset (hn ▸ h₁_cnt) s₁ h₁_valid (h₁_dl.symm ▸ hdl) rfl
      obtain ⟨h₂_valid, h₂_dl, h₂_vars, h₂_cls, h₂_cnt, h₂_equiv⟩ := hrec
      exact ⟨h₂_valid, h₂_dl.trans h₁_dl, h₂_vars.trans h₁_vars, h₂_cls.trans h₁_cls,
        by omega, hu_equiv.trans (h₁_equiv.trans h₂_equiv)⟩

/-- Direct functional formalization of Algorithm 1 (`DPLL-recursive(F, tau)`, `main.tex`
lines 334–361): propagate all unit clauses first, check for an empty (falsified) clause,
check if all clauses are satisfied, and otherwise branch on `chooseLit` with `true` then
`false`. -/
@[expose] def dpllRecursive (chooseLit : FormulaState → ℤ) (s : FormulaState) : SatResult :=
  let s₁ := propagateUnitsLoop s
  if s₁.hasEmptyClause then
    .unsat
  else if s₁.isEmpty then
    .sat s₁.truthAssignment.toList
  else
    let ℓ := chooseLit s₁
    let pT := convertLVtoBool ℓ true
    let pF := convertLVtoBool ℓ false
    let sT := s₁.setVariable pT.1 pT.2
    let sF := s₁.setVariable pF.1 pF.2
    if _hltT : sT.countUnset < s.countUnset then
      match dpllRecursive chooseLit sT with
      | .sat tau => .sat tau
      | .unsat =>
        if _hltF : sF.countUnset < s.countUnset then
          dpllRecursive chooseLit sF
        else
          .unsat
    else
      .unsat
termination_by s.countUnset

/-- Soundness, completeness, and termination of Algorithm 1 (`dpllRecursive`, `main.tex`
lines 334–361): starting from any valid state at decision level `≥ 0`, `dpllRecursive` returns
`SAT` iff `truthAssignment` extends to a satisfying assignment of `clauses`. -/
theorem dpllRecursive_isSat_iff {chooseLit : FormulaState → ℤ}
    (hChoose : IsValidLiteralSelector chooseLit) (s : FormulaState)
    (hvalid : s.Valid) (hdl : 0 ≤ s.decisionLevel) :
    (dpllRecursive chooseLit s).isSat = true ↔
      isSatisfiableExtend s.clauses s.truthAssignment.toList := by
  induction hn : s.countUnset using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    obtain ⟨h₁_valid, h₁_dl, h₁_vars, h₁_cls, h₁_cnt_le, h₁_equiv⟩ :=
      propagateUnitsLoop_spec s hvalid hdl
    set s₁ := propagateUnitsLoop s
    rw [h₁_equiv]
    by_cases hemp : s₁.hasEmptyClause = true
    · have hstep : dpllRecursive chooseLit s = SatResult.unsat := by
        rw [dpllRecursive]
        change (if s₁.hasEmptyClause = true then SatResult.unsat else _) = SatResult.unsat
        simp only [hemp, ↓reduceIte]
      rw [hstep]
      exact ⟨fun h ↦ absurd h (by decide),
        fun h ↦ absurd h (not_isSatisfiableExtend_of_hasEmptyClause h₁_valid hemp)⟩
    · have hno : s₁.hasEmptyClause = false := Bool.eq_false_iff.mpr hemp
      by_cases hsat : s₁.isEmpty = true
      · have hstep : dpllRecursive chooseLit s = SatResult.sat s₁.truthAssignment.toList := by
          rw [dpllRecursive]
          change (if s₁.hasEmptyClause = true then SatResult.unsat
            else if s₁.isEmpty = true then SatResult.sat s₁.truthAssignment.toList else _) = _
          simp only [hno, Bool.false_eq_true, ↓reduceIte, hsat]
        rw [hstep]
        exact ⟨fun _ ↦ isSatisfiableExtend_of_isEmpty h₁_valid hsat, fun _ ↦ rfl⟩
      · have hne : s₁.isEmpty = false := Bool.eq_false_iff.mpr hsat
        obtain ⟨hlit, hunset⟩ := hChoose.apply h₁_valid hno hne
        let ℓ := chooseLit s₁
        let pT := convertLVtoBool ℓ true
        let pF := convertLVtoBool ℓ false
        have hv : validVariable s₁.variablesCount (litVar ℓ) := litVar_lt_of_validLiteral hlit
        have hunset_v : s₁.truthAssignment[litVar ℓ]?.getD (-1) = -1 := by
          have h1 := (getLiteralValue_eq_neg_one_iff h₁_valid.validValuesTruthAssignment hlit).mp
            hunset
          have hv_sz : litVar ℓ < s₁.truthAssignment.size :=
            h₁_valid.truth_ok.truthAssignment_size.symm ▸ hv
          have h2 : s₁.truthAssignment.toList[litVar ℓ]?.getD (-1) =
              s₁.truthAssignment[litVar ℓ]?.getD (-1) := by
            rw [List.getElem?_eq_getElem (by simpa), Array.getElem?_eq_getElem hv_sz]; rfl
          exact h2.symm.trans h1
        have h₁_dl_nonneg : 0 ≤ s₁.decisionLevel := h₁_dl.symm ▸ hdl
        obtain ⟨hT_valid, hT_dl, _, hT_cls, _, _, _, _, _, hT_truth, _, _, _, _, _, hT_cnt⟩ :=
          setVariable_spec h₁_valid hv hunset_v h₁_dl_nonneg pT.2
        obtain ⟨hF_valid, hF_dl, _, hF_cls, _, _, _, _, _, hF_truth, _, _, _, _, _, hF_cnt⟩ :=
          setVariable_spec h₁_valid hv hunset_v h₁_dl_nonneg pF.2
        set sT := s₁.setVariable (litVar ℓ) pT.2
        set sF := s₁.setVariable (litVar ℓ) pF.2
        have hltT : sT.countUnset < s.countUnset := by
          have : sT.countUnset + 1 = s₁.countUnset := hT_cnt; omega
        have hltF : sF.countUnset < s.countUnset := by
          have : sF.countUnset + 1 = s₁.countUnset := hF_cnt; omega
        have hrecT := ih sT.countUnset (hn ▸ hltT) sT hT_valid (hT_dl.symm ▸ h₁_dl_nonneg) rfl
        have hrecF := ih sF.countUnset (hn ▸ hltF) sF hF_valid (hF_dl.symm ▸ h₁_dl_nonneg) rfl
        have hbranch := isSatisfiableExtend_branch_iff (clauses := s₁.clauses)
          h₁_valid.validValuesTruthAssignment hlit hunset
        have hT_sat_eq : isSatisfiableExtend sT.clauses sT.truthAssignment.toList =
            isSatisfiableExtend s₁.clauses
              (s₁.truthAssignment.toList.set (convertLVtoVI ℓ true).1
                (convertLVtoVI ℓ true).2) := by
          rw [hT_cls, hT_truth]; rfl
        have hF_sat_eq : isSatisfiableExtend sF.clauses sF.truthAssignment.toList =
            isSatisfiableExtend s₁.clauses
              (s₁.truthAssignment.toList.set (convertLVtoVI ℓ false).1
                (convertLVtoVI ℓ false).2) := by
          rw [hF_cls, hF_truth]; rfl
        rw [hT_sat_eq] at hrecT
        rw [hF_sat_eq] at hrecF
        cases hdT : dpllRecursive chooseLit sT with
        | sat tau =>
          have hstep : dpllRecursive chooseLit s = SatResult.sat tau := by
            rw [dpllRecursive]
            change (if s₁.hasEmptyClause = true then SatResult.unsat
              else if s₁.isEmpty = true then SatResult.sat s₁.truthAssignment.toList
              else if _ : sT.countUnset < s.countUnset then
                match dpllRecursive chooseLit sT with
                | SatResult.sat tau => SatResult.sat tau
                | SatResult.unsat =>
                  if _ : sF.countUnset < s.countUnset then dpllRecursive chooseLit sF
                  else SatResult.unsat
              else SatResult.unsat) = SatResult.sat tau
            simp only [hno, hne, Bool.false_eq_true, ↓reduceIte, hltT, ↓reduceDIte, hdT]
          rw [hstep, hbranch]
          rw [hdT] at hrecT
          exact ⟨fun _ ↦ Or.inl (hrecT.mp rfl), fun _ ↦ rfl⟩
        | unsat =>
          have hstep : dpllRecursive chooseLit s = dpllRecursive chooseLit sF := by
            rw [dpllRecursive]
            change (if s₁.hasEmptyClause = true then SatResult.unsat
              else if s₁.isEmpty = true then SatResult.sat s₁.truthAssignment.toList
              else if _ : sT.countUnset < s.countUnset then
                match dpllRecursive chooseLit sT with
                | SatResult.sat tau => SatResult.sat tau
                | SatResult.unsat =>
                  if _ : sF.countUnset < s.countUnset then dpllRecursive chooseLit sF
                  else SatResult.unsat
              else SatResult.unsat) = dpllRecursive chooseLit sF
            simp only [hno, hne, Bool.false_eq_true, ↓reduceIte, hltT, hltF, ↓reduceDIte, hdT]
          rw [hstep, hbranch, hrecF]
          rw [hdT] at hrecT
          have hnotT : ¬ isSatisfiableExtend s₁.clauses
              (s₁.truthAssignment.toList.set (convertLVtoVI ℓ true).1
                (convertLVtoVI ℓ true).2) := by
            intro h
            have hfalse := hrecT.mpr h
            simp only [SatResult.isSat_unsat, Bool.false_eq_true] at hfalse
          exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hnotT⟩

/-! ### Signed 32-bit machine integer (`Int32.t`) bounds (Section 1 item 1, lines 274–277) -/

/-- Signed 32-bit machine integer range `[-2^31, 2^31 - 1]` modeling `Int32.t`. -/
@[expose] def Int32Range (x : ℤ) : Prop :=
  -(2 ^ 31 : ℤ) ≤ x ∧ x < (2 ^ 31 : ℤ)

/-- Every scalar, literal, index, and counter stored in `FormulaState` lies within signed 32-bit
machine integer bounds (`Int32.t`). -/
structure FitsInt32 (s : FormulaState) : Prop where
  /-- `variablesCount` fits in `Int32.t`. -/
  vars_int32 : Int32Range (s.variablesCount : ℤ)
  /-- `clauses.length` fits in `Int32.t`. -/
  clauses_len_int32 : Int32Range (s.clauses.length : ℤ)
  /-- Every literal and its negation fit in `Int32.t`. -/
  literals_int32 : ∀ c ∈ s.clauses, ∀ ℓ ∈ c, Int32Range ℓ ∧ Int32Range (-ℓ)
  /-- `decisionLevel` fits in `Int32.t`. -/
  dl_int32 : Int32Range s.decisionLevel
  /-- Every active `traceVariable` entry fits in `Int32.t`. -/
  traceVar_int32 : 0 ≤ s.decisionLevel →
    ∀ i < s.traceDLEnd[s.decisionLevel.toNat]?.getD 0,
    Int32Range (s.traceVariable[i]?.getD 0 : ℤ)
  /-- Active `traceDLStart` and `traceDLEnd` indices fit in `Int32.t`. -/
  traceBounds_int32 : 0 ≤ s.decisionLevel →
    ∀ k ≤ s.decisionLevel.toNat,
    Int32Range (s.traceDLStart[k]?.getD 0 : ℤ) ∧ Int32Range (s.traceDLEnd[k]?.getD 0 : ℤ)
  /-- Every `truthAssignment` entry (`-1`, `0`, `1`) fits in `Int32.t`. -/
  truth_int32 : ∀ i < s.variablesCount, Int32Range (s.truthAssignment[i]?.getD (-1))
  /-- Every `trueLiteralsCount` and `falseLiteralsCount` entry fits in `Int32.t`. -/
  counts_int32 : ∀ i < s.clauses.length,
    Int32Range (s.trueLiteralsCount[i]?.getD 0 : ℤ) ∧
    Int32Range (s.falseLiteralsCount[i]?.getD 0 : ℤ)
  /-- Every occurrence-list clause index fits in `Int32.t`. -/
  occ_int32 : ∀ v < s.variablesCount,
    (∀ cIdx ∈ s.positiveLiteralsToClauses[v]?.getD [], Int32Range (cIdx : ℤ)) ∧
    (∀ cIdx ∈ s.negativeLiteralsToClauses[v]?.getD [], Int32Range (cIdx : ℤ))

/-- Machine-integer overflow-freedom theorem (Section 1 item 1, `main.tex` lines 274–277):
any valid `FormulaState` whose variable count, clause count, and clause lengths are `< 2^31`
satisfies `FitsInt32` (every stored scalar, literal, index, and counter stays within signed
32-bit bounds). -/
theorem valid_fitsInt32 {s : FormulaState} (h : s.Valid)
    (hvars : (s.variablesCount : ℤ) < 2 ^ 31)
    (hcls : (s.clauses.length : ℤ) < 2 ^ 31)
    (hclen : ∀ c ∈ s.clauses, (c.length : ℤ) < 2 ^ 31) :
    FitsInt32 s := by
  have hle_end : 0 ≤ s.decisionLevel → ∀ k ≤ s.decisionLevel.toNat,
      s.traceDLEnd[k]?.getD 0 ≤ s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 := by
    intro hdl k hk
    induction hd : s.decisionLevel.toNat - k generalizing k with
    | zero =>
      have : k = s.decisionLevel.toNat := by omega
      subst this; exact le_rfl
    | succ d ih =>
      have hklt : k < s.decisionLevel.toNat := by omega
      have h1 := h.trace_ok.layer_contiguous hdl k hklt
      have h2 := h.trace_ok.layer_le hdl (k + 1) (by omega)
      have h3 := ih (k + 1) (by omega) (by omega)
      omega
  refine ⟨⟨by omega, hvars⟩, ⟨by omega, hcls⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc ℓ hℓ
    have hlit := h.clauses_ok.mem hc hℓ
    have habs : (ℓ.natAbs : ℤ) ≤ s.variablesCount := Int.ofNat_le.mpr hlit.2
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · have hdl := h.trace_ok.dl_bounds
    exact ⟨by omega, by omega⟩
  · intro hdl i hi
    have hlt := h.trace_ok.trace_var_lt hdl i hi
    exact ⟨by omega, by omega⟩
  · intro hdl k hk
    have h1 := h.trace_ok.layer_le hdl k hk
    have h2 := hle_end hdl k hk
    have h3 := h.trace_ok.end_le_vars hdl
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro i hi
    rcases h.truth_ok.values_valid i hi with hv | hv | hv <;> rw [hv] <;> exact ⟨by omega, by omega⟩
  · intro i hi
    have hc_le : (s.clauses[i].length : ℤ) < 2 ^ 31 := hclen _ (List.getElem_mem hi)
    have ht_le : s.trueLiteralsCount[i]?.getD 0 ≤ s.clauses[i].length := by
      rw [h.counts_ok.trueCount_eq i hi]; exact List.countP_le_length
    have hf_le : s.falseLiteralsCount[i]?.getD 0 ≤ s.clauses[i].length := by
      rw [h.counts_ok.falseCount_eq i hi]; exact List.countP_le_length
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro v hv
    constructor
    · intro cIdx hcIdx
      obtain ⟨hlt, _⟩ := h.occ_ok.pos_mem v hv cIdx hcIdx
      exact ⟨by omega, by omega⟩
    · intro cIdx hcIdx
      obtain ⟨hlt, _⟩ := h.occ_ok.neg_mem v hv cIdx hcIdx
      exact ⟨by omega, by omega⟩

end Papers.arxiv_2007_10842
