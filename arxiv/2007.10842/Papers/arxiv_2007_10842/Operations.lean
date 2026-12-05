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

public import Papers.arxiv_2007_10842.DataStructures
import Mathlib.Tactic.Linarith

/-!
# Verified Data-Structure Operations (`arXiv:2007.10842`, Section 3.2 & Section 5)

This module implements and verifies all four state-mutating operations on `FormulaState`
from Section 3.2 of Andrici and Ciobâcă (`arXiv:2007.10842`), together with the single-variable
rollback helper `removeLastVariable` described in Section 5 (item 1, `main.tex` lines 1244–1251):

1. `FormulaState.increaseDecisionLevel` (Section 3.2.1, `main.tex` lines 620–646)
2. `FormulaState.setVariable` (Section 3.2.2, `main.tex` lines 648–695)
3. `FormulaState.setLiteral` with recursive unit propagation (Section 3.2.3, lines 697–745)
4. `FormulaState.removeLastVariable` and `FormulaState.revertLastDecisionLevel`
   (Section 3.2.4, lines 746–772; Section 5, lines 1244–1251)

Each operation is proved to satisfy its complete Dafny `requires`/`modifies`/`ensures`
specification and termination measure (`decreases`) from the paper.

## Main definitions

* `Papers.arxiv_2007_10842.FormulaState.increaseDecisionLevel`
* `Papers.arxiv_2007_10842.FormulaState.setVariable`
* `Papers.arxiv_2007_10842.FormulaState.setLiteral`
* `Papers.arxiv_2007_10842.FormulaState.removeLastVariable`
* `Papers.arxiv_2007_10842.FormulaState.revertLastDecisionLevel`

## Main results

* `Papers.arxiv_2007_10842.FormulaState.increaseDecisionLevel_spec`
* `Papers.arxiv_2007_10842.FormulaState.setVariable_spec`
* `Papers.arxiv_2007_10842.FormulaState.setLiteral_spec`
* `Papers.arxiv_2007_10842.FormulaState.revertLastDecisionLevel_spec`
-/

public section

namespace Papers.arxiv_2007_10842

namespace FormulaState

/-! ### Helper array-count updates along occurrence lists -/

/-- Increment `counts[cIdx]` by `(clauses[cIdx]).count lit` for each `cIdx ∈ idxs`. -/
@[expose] def addLiteralCounts (counts : Array ℕ) (clauses : List (List ℤ))
    (lit : ℤ) (idxs : List ℕ) : Array ℕ :=
  idxs.foldl (fun acc cIdx ↦
    acc.setIfInBounds cIdx (acc[cIdx]?.getD 0 + (clauses[cIdx]?.getD []).count lit)) counts

/-- Decrement `counts[cIdx]` by `(clauses[cIdx]).count lit` for each `cIdx ∈ idxs`. -/
@[expose] def subLiteralCounts (counts : Array ℕ) (clauses : List (List ℤ))
    (lit : ℤ) (idxs : List ℕ) : Array ℕ :=
  idxs.foldl (fun acc cIdx ↦
    acc.setIfInBounds cIdx (acc[cIdx]?.getD 0 - (clauses[cIdx]?.getD []).count lit)) counts

/-- `addLiteralCounts` preserves the array size. -/
theorem size_addLiteralCounts (counts : Array ℕ) (clauses : List (List ℤ))
    (lit : ℤ) (idxs : List ℕ) :
    (addLiteralCounts counts clauses lit idxs).size = counts.size := by
  induction idxs generalizing counts with
  | nil => rfl
  | cons x xs ih =>
    simp only [addLiteralCounts, List.foldl_cons] at ih ⊢
    rw [ih, Array.size_setIfInBounds]

/-- `subLiteralCounts` preserves the array size. -/
theorem size_subLiteralCounts (counts : Array ℕ) (clauses : List (List ℤ))
    (lit : ℤ) (idxs : List ℕ) :
    (subLiteralCounts counts clauses lit idxs).size = counts.size := by
  induction idxs generalizing counts with
  | nil => rfl
  | cons x xs ih =>
    simp only [subLiteralCounts, List.foldl_cons] at ih ⊢
    rw [ih, Array.size_setIfInBounds]

private theorem getElem?_setIfInBounds_getD {α : Type*} (a : Array α) (idx i : ℕ) (v d : α)
    (hi : i < a.size) :
    (a.setIfInBounds idx v)[i]?.getD d = if idx = i then v else a[i]?.getD d := by
  have hi' : i < (a.setIfInBounds idx v).size := by simpa
  rw [Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hi,
    Option.getD_some, Option.getD_some, Array.getElem_setIfInBounds]

/-- Pointwise semantics of `addLiteralCounts` on a duplicate-free list of clause indices. -/
theorem getElem?_addLiteralCounts {counts : Array ℕ} {clauses : List (List ℤ)}
    {lit : ℤ} {idxs : List ℕ} (hnd : idxs.Nodup) {i : ℕ} (hi : i < counts.size) :
    (addLiteralCounts counts clauses lit idxs)[i]?.getD 0 =
      counts[i]?.getD 0 + if i ∈ idxs then (clauses[i]?.getD []).count lit else 0 := by
  induction idxs generalizing counts with
  | nil => simp [addLiteralCounts]
  | cons x xs ih =>
    obtain ⟨hx_notMem, hxs_nd⟩ := List.nodup_cons.mp hnd
    simp only [addLiteralCounts, List.foldl_cons] at ih ⊢
    have hi' : i < (counts.setIfInBounds x
        (counts[x]?.getD 0 + (clauses[x]?.getD []).count lit)).size := by
      simpa using hi
    rw [ih hxs_nd hi', getElem?_setIfInBounds_getD _ _ _ _ _ hi]
    by_cases hxi : x = i
    · subst hxi
      simp only [↓reduceIte, List.mem_cons, true_or, hx_notMem]
      omega
    · have hix : i ≠ x := Ne.symm hxi
      simp only [hxi, ↓reduceIte, List.mem_cons, hix, false_or]

/-- Pointwise semantics of `subLiteralCounts` on a duplicate-free list of clause indices. -/
theorem getElem?_subLiteralCounts {counts : Array ℕ} {clauses : List (List ℤ)}
    {lit : ℤ} {idxs : List ℕ} (hnd : idxs.Nodup) {i : ℕ} (hi : i < counts.size) :
    (subLiteralCounts counts clauses lit idxs)[i]?.getD 0 =
      counts[i]?.getD 0 - if i ∈ idxs then (clauses[i]?.getD []).count lit else 0 := by
  induction idxs generalizing counts with
  | nil => simp [subLiteralCounts]
  | cons x xs ih =>
    obtain ⟨hx_notMem, hxs_nd⟩ := List.nodup_cons.mp hnd
    simp only [subLiteralCounts, List.foldl_cons] at ih ⊢
    have hi' : i < (counts.setIfInBounds x
        (counts[x]?.getD 0 - (clauses[x]?.getD []).count lit)).size := by
      simpa using hi
    rw [ih hxs_nd hi', getElem?_setIfInBounds_getD _ _ _ _ _ hi]
    by_cases hxi : x = i
    · subst hxi
      simp only [↓reduceIte, List.mem_cons, true_or, hx_notMem]
      omega
    · have hix : i ≠ x := Ne.symm hxi
      simp only [hxi, ↓reduceIte, List.mem_cons, hix, false_or]

private theorem nodup_of_pairwise_lt {l : List ℕ} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp fun hlt ↦ Nat.ne_of_lt hlt

/-! ### 1. `increaseDecisionLevel` (Section 3.2.1, `main.tex` lines 620–646) -/

/-- Increment `decisionLevel` by one and open a new empty trace layer at the top of the stack,
matching `increaseDecisionLevel()` (Section 3.2.1, `main.tex` lines 626–641). -/
@[expose] def increaseDecisionLevel (s : FormulaState) : FormulaState :=
  let newDL : ℤ := s.decisionLevel + 1
  let newDLNat : ℕ := newDL.toNat
  let startIdx : ℕ :=
    if s.decisionLevel < 0 then 0 else s.traceDLEnd[s.decisionLevel.toNat]?.getD 0
  { s with
    decisionLevel := newDL
    traceDLStart := s.traceDLStart.setIfInBounds newDLNat startIdx
    traceDLEnd := s.traceDLEnd.setIfInBounds newDLNat startIdx }

/-- `increaseDecisionLevel` preserves `ValidAssignmentTrace` and satisfies every postcondition
in Section 3.2.1 (`main.tex` lines 635–640). -/
theorem increaseDecisionLevel_validAssignmentTrace {s : FormulaState}
    (htr : s.ValidAssignmentTrace)
    (hlt : s.decisionLevel < (s.variablesCount : ℤ) - 1)
    (hnonempty : 0 ≤ s.decisionLevel →
      s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
        s.traceDLEnd[s.decisionLevel.toNat]?.getD 0) :
    let s' := s.increaseDecisionLevel
    s'.decisionLevel = s.decisionLevel + 1 ∧
    s'.ValidAssignmentTrace ∧
    s'.traceDLStart[s'.decisionLevel.toNat]?.getD 0 =
      s'.traceDLEnd[s'.decisionLevel.toNat]?.getD 0 ∧
    s'.getDecisionLevel s'.decisionLevel.toNat = ∅ ∧
    (∀ i < s'.decisionLevel.toNat, s.getDecisionLevel i = s'.getDecisionLevel i) := by
  dsimp only
  let s' := s.increaseDecisionLevel
  have hdl_eq : s'.decisionLevel = s.decisionLevel + 1 := rfl
  have hvars_eq : s'.variablesCount = s.variablesCount := rfl
  have hdl_ge : -1 ≤ s.decisionLevel := htr.dl_bounds.1
  have hnew_lt : (s.decisionLevel + 1).toNat < s.variablesCount := by omega
  have hstart_size : s.traceDLStart.size = s.variablesCount := htr.traceDLStart_size
  have hend_size : s.traceDLEnd.size = s.variablesCount := htr.traceDLEnd_size
  let startIdx : ℕ :=
    if s.decisionLevel < 0 then 0 else s.traceDLEnd[s.decisionLevel.toNat]?.getD 0
  have hstart_at : ∀ k < s.variablesCount,
      s'.traceDLStart[k]?.getD 0 =
        if (s.decisionLevel + 1).toNat = k then startIdx else s.traceDLStart[k]?.getD 0 := by
    intro k hk
    exact getElem?_setIfInBounds_getD s.traceDLStart (s.decisionLevel + 1).toNat k startIdx 0
      (hstart_size.symm ▸ hk)
  have hend_at : ∀ k < s.variablesCount,
      s'.traceDLEnd[k]?.getD 0 =
        if (s.decisionLevel + 1).toNat = k then startIdx else s.traceDLEnd[k]?.getD 0 := by
    intro k hk
    exact getElem?_setIfInBounds_getD s.traceDLEnd (s.decisionLevel + 1).toNat k startIdx 0
      (hend_size.symm ▸ hk)
  have hstart_new : s'.traceDLStart[(s.decisionLevel + 1).toNat]?.getD 0 = startIdx := by
    rw [hstart_at _ hnew_lt]; simp
  have hend_new : s'.traceDLEnd[(s.decisionLevel + 1).toNat]?.getD 0 = startIdx := by
    rw [hend_at _ hnew_lt]; simp
  have hlower_eq : ∀ i < (s.decisionLevel + 1).toNat,
      s.getDecisionLevel i = s'.getDecisionLevel i := by
    intro i hi
    have hi_lt : i < s.variablesCount := by omega
    have hne : (s.decisionLevel + 1).toNat ≠ i := by omega
    ext p
    simp only [mem_getDecisionLevel_iff, hstart_at i hi_lt, hend_at i hi_lt, hne, ↓reduceIte]
    rfl
  have htr' : s'.ValidAssignmentTrace := by
    refine ⟨⟨by omega, by omega⟩, htr.traceVariable_size, htr.traceValue_size,
      by simp [s', increaseDecisionLevel, hstart_size],
      by simp [s', increaseDecisionLevel, hend_size],
      fun hneg ↦ by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      by_cases hneg : s.decisionLevel < 0
      · have h0 : (s.decisionLevel + 1).toNat = 0 := by omega
        have hstart0 : s'.traceDLStart[0]?.getD 0 = startIdx := by
          simpa [h0] using hstart_new
        rw [hstart0]
        simp [startIdx, hneg]
      · have h0_lt : 0 < s.variablesCount := by omega
        have hne : (s.decisionLevel + 1).toNat ≠ 0 := by omega
        rw [hstart_at 0 h0_lt]
        simp only [hne, ↓reduceIte]
        exact htr.start_zero (by omega)
    · intro _ k hk
      have hk_lt : k < s.variablesCount := by omega
      by_cases hkeq : k = (s.decisionLevel + 1).toNat
      · subst hkeq; rw [hstart_new, hend_new]
      · have hne : (s.decisionLevel + 1).toNat ≠ k := Ne.symm hkeq
        rw [hstart_at k hk_lt, hend_at k hk_lt]
        simp only [hne, ↓reduceIte]
        exact htr.layer_le (by omega) k (by omega)
    · intro _ k hk
      have hk_lt : k < s.variablesCount := by omega
      have hne : (s.decisionLevel + 1).toNat ≠ k := by omega
      rw [hstart_at k hk_lt, hend_at k hk_lt]
      simp only [hne, ↓reduceIte]
      have hnonneg : 0 ≤ s.decisionLevel := by omega
      by_cases htop : k = s.decisionLevel.toNat
      · subst htop; exact hnonempty hnonneg
      · exact htr.lower_layer_lt hnonneg k (by omega)
    · intro _ k hk
      have hk_lt : k < s.variablesCount := by omega
      have hk1_lt : k + 1 < s.variablesCount := by omega
      have hne : (s.decisionLevel + 1).toNat ≠ k := by omega
      rw [hend_at k hk_lt]
      simp only [hne, ↓reduceIte]
      have hnonneg : 0 ≤ s.decisionLevel := by omega
      by_cases htop : k + 1 = (s.decisionLevel + 1).toNat
      · rw [htop, hstart_new]
        have hkeq : k = s.decisionLevel.toNat := by omega
        have hnotlt : ¬ s.decisionLevel < 0 := by omega
        simp [startIdx, hnotlt, hkeq]
      · have hne1 : (s.decisionLevel + 1).toNat ≠ k + 1 := Ne.symm htop
        rw [hstart_at (k + 1) hk1_lt]
        simp only [hne1, ↓reduceIte]
        exact htr.layer_contiguous hnonneg k (by omega)
    · intro _
      rw [hdl_eq, hend_new]
      by_cases hneg : s.decisionLevel < 0
      · simp [startIdx, hneg]
      · simp only [startIdx, hneg, ↓reduceIte]
        exact htr.end_le_vars (by omega)
    · intro _ i hi
      rw [hdl_eq, hend_new] at hi
      by_cases hneg : s.decisionLevel < 0
      · simp [startIdx, hneg] at hi
      · simp only [startIdx, hneg, ↓reduceIte] at hi
        exact htr.trace_var_lt (by omega) i hi
    · intro _ i hi j hj heq
      rw [hdl_eq, hend_new] at hi hj
      by_cases hneg : s.decisionLevel < 0
      · simp [startIdx, hneg] at hi
      · simp only [startIdx, hneg, ↓reduceIte] at hi hj
        exact htr.trace_var_nodup (by omega) i hi j hj heq
    · intro _ i hi
      rw [hdl_eq, hend_new] at hi
      by_cases hneg : s.decisionLevel < 0
      · simp [startIdx, hneg] at hi
      · simp only [startIdx, hneg, ↓reduceIte] at hi
        exact htr.trace_subset_ghost (by omega) i hi
    · intro _ p hp
      rw [hdl_eq, hend_new]
      by_cases hneg : s.decisionLevel < 0
      · have hneg1 : s.decisionLevel = -1 := by omega
        have hp' : p ∈ s.assignmentsTrace := hp
        rw [htr.empty_at_neg_one hneg1] at hp'
        simp at hp'
      · simp only [startIdx, hneg, ↓reduceIte]
        exact htr.ghost_subset_trace (by omega) p hp
  refine ⟨hdl_eq, htr', ?_, ?_, ?_⟩
  · rw [hdl_eq, hstart_new, hend_new]
  · exact getDecisionLevel_eq_empty_of_le s' s'.decisionLevel.toNat
      (by rw [hdl_eq, hstart_new, hend_new])
  · intro i hi
    exact hlower_eq i hi

/-- Complete specification of `increaseDecisionLevel` preserving full `Valid` and frame
invariants (Section 3.2.1, `main.tex` lines 626–641). -/
theorem increaseDecisionLevel_spec {s : FormulaState} (h : s.Valid)
    (hlt : s.decisionLevel < (s.variablesCount : ℤ) - 1)
    (hnonempty : 0 ≤ s.decisionLevel →
      s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
        s.traceDLEnd[s.decisionLevel.toNat]?.getD 0) :
    let s' := s.increaseDecisionLevel
    s'.Valid ∧
    s'.decisionLevel = s.decisionLevel + 1 ∧
    s'.traceDLStart[s'.decisionLevel.toNat]?.getD 0 =
      s'.traceDLEnd[s'.decisionLevel.toNat]?.getD 0 ∧
    s'.getDecisionLevel s'.decisionLevel.toNat = ∅ ∧
    (∀ i < s'.decisionLevel.toNat, s.getDecisionLevel i = s'.getDecisionLevel i) ∧
    s'.assignmentsTrace = s.assignmentsTrace ∧
    s'.truthAssignment = s.truthAssignment ∧
    s'.clauses = s.clauses ∧
    s'.variablesCount = s.variablesCount := by
  obtain ⟨hdl, htr', heq, hemp, hlower⟩ :=
    increaseDecisionLevel_validAssignmentTrace h.trace_ok hlt hnonempty
  exact ⟨⟨h.clauses_ok.of_eq rfl rfl, htr', h.truth_ok.of_eq rfl rfl rfl,
    h.counts_ok.of_eq rfl rfl rfl rfl, h.occ_ok.of_eq rfl rfl rfl rfl⟩,
    hdl, heq, hemp, hlower, rfl, rfl, rfl, rfl⟩

/-! ### 2. `setVariable` (Section 3.2.2, `main.tex` lines 648–695) -/

/-- Assign an unset variable `v` to `value` at the current decision level, updating
`truthAssignment`, the trace arrays, `assignmentsTrace`, and (via `positiveLiteralsToClauses`
and `negativeLiteralsToClauses`) `trueLiteralsCount` and `falseLiteralsCount`, matching
`setVariable(variable, value)` (Section 3.2.2, `main.tex` lines 660–695). -/
@[expose] def setVariable (s : FormulaState) (v : ℕ) (value : Bool) : FormulaState :=
  let dl := s.decisionLevel.toNat
  let pos := s.traceDLEnd[dl]?.getD 0
  let posClauses := s.positiveLiteralsToClauses[v]?.getD []
  let negClauses := s.negativeLiteralsToClauses[v]?.getD []
  let posLit : ℤ := (v : ℤ) + 1
  let negLit : ℤ := -((v : ℤ) + 1)
  { s with
    truthAssignment := s.truthAssignment.setIfInBounds v (boolToInt value)
    traceVariable := s.traceVariable.setIfInBounds pos v
    traceValue := s.traceValue.setIfInBounds pos value
    traceDLEnd := s.traceDLEnd.setIfInBounds dl (pos + 1)
    assignmentsTrace := insert (v, value) s.assignmentsTrace
    trueLiteralsCount :=
      if value then addLiteralCounts s.trueLiteralsCount s.clauses posLit posClauses
      else addLiteralCounts s.trueLiteralsCount s.clauses negLit negClauses
    falseLiteralsCount :=
      if value then addLiteralCounts s.falseLiteralsCount s.clauses negLit negClauses
      else addLiteralCounts s.falseLiteralsCount s.clauses posLit posClauses }

/-- Complete Hoare specification of `setVariable` (Section 3.2.2, `main.tex` lines 660–695):
preserves `Valid`, records `(v, value)` at the end of the current trace layer, updates only the
indicated positions, adds `(v, value)` to `assignmentsTrace`, and decrements `countUnset` by 1. -/
theorem setVariable_spec {s : FormulaState} (h : s.Valid) {v : ℕ}
    (hv : validVariable s.variablesCount v)
    (hunset : s.truthAssignment[v]?.getD (-1) = -1)
    (hdl : 0 ≤ s.decisionLevel) (value : Bool) :
    let s' := s.setVariable v value
    let dl := s.decisionLevel.toNat
    let pos := s.traceDLEnd[dl]?.getD 0
    s'.Valid ∧
    s'.decisionLevel = s.decisionLevel ∧
    s'.variablesCount = s.variablesCount ∧
    s'.clauses = s.clauses ∧
    s'.traceDLStart = s.traceDLStart ∧
    s'.traceDLStart[dl]?.getD 0 < s'.traceDLEnd[dl]?.getD 0 ∧
    s'.traceDLEnd[dl]?.getD 0 = pos + 1 ∧
    s'.traceVariable[pos]?.getD 0 = v ∧
    s'.traceValue[pos]?.getD false = value ∧
    s'.truthAssignment.toList = s.truthAssignment.toList.set v (boolToInt value) ∧
    (∀ i < s.variablesCount, i ≠ dl → s'.traceDLEnd[i]?.getD 0 = s.traceDLEnd[i]?.getD 0) ∧
    (∀ i < s.variablesCount, i ≠ pos →
      s'.traceVariable[i]?.getD 0 = s.traceVariable[i]?.getD 0 ∧
      s'.traceValue[i]?.getD false = s.traceValue[i]?.getD false) ∧
    (∀ i < dl, s.getDecisionLevel i = s'.getDecisionLevel i) ∧
    s'.assignmentsTrace = insert (v, value) s.assignmentsTrace ∧
    s'.getDecisionLevel dl = insert (v, value) (s.getDecisionLevel dl) ∧
    s'.countUnset + 1 = s.countUnset := by
  dsimp only
  let s' := s.setVariable v value
  let dl := s.decisionLevel.toNat
  let pos := s.traceDLEnd[dl]?.getD 0
  have hdl'_eq : s'.decisionLevel = s.decisionLevel := rfl
  have hvars'_eq : s'.variablesCount = s.variablesCount := rfl
  have hcls'_eq : s'.clauses = s.clauses := rfl
  have hpos_def : pos = s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 := rfl
  have hv_lt : v < s.variablesCount := hv
  have hdl_lt : dl < s.variablesCount := by have := h.trace_ok.dl_bounds; omega
  have hpos_lt : pos < s.variablesCount := h.traceDLEnd_lt_of_unset hdl hv_lt hunset
  have hstart_le_pos : s.traceDLStart[dl]?.getD 0 ≤ pos := h.trace_ok.layer_le hdl dl le_rfl
  have htruth_size : s.truthAssignment.size = s.variablesCount := h.truth_ok.truthAssignment_size
  have htvar_size : s.traceVariable.size = s.variablesCount := h.trace_ok.traceVariable_size
  have htval_size : s.traceValue.size = s.variablesCount := h.trace_ok.traceValue_size
  have hend_size : s.traceDLEnd.size = s.variablesCount := h.trace_ok.traceDLEnd_size
  have htvar_at : ∀ i < s.variablesCount,
      s'.traceVariable[i]?.getD 0 = if pos = i then v else s.traceVariable[i]?.getD 0 := fun i hi ↦
    getElem?_setIfInBounds_getD s.traceVariable pos i v 0 (htvar_size.symm ▸ hi)
  have htval_at : ∀ i < s.variablesCount,
      s'.traceValue[i]?.getD false =
        if pos = i then value else s.traceValue[i]?.getD false := fun i hi ↦
    getElem?_setIfInBounds_getD s.traceValue pos i value false (htval_size.symm ▸ hi)
  have hend_at : ∀ i < s.variablesCount,
      s'.traceDLEnd[i]?.getD 0 =
        if dl = i then pos + 1 else s.traceDLEnd[i]?.getD 0 := fun i hi ↦
    getElem?_setIfInBounds_getD s.traceDLEnd dl i (pos + 1) 0 (hend_size.symm ▸ hi)
  have htruth_at : ∀ i < s.variablesCount,
      s'.truthAssignment[i]?.getD (-1) =
        if v = i then boolToInt value else s.truthAssignment[i]?.getD (-1) := fun i hi ↦
    getElem?_setIfInBounds_getD s.truthAssignment v i (boolToInt value) (-1) (htruth_size.symm ▸ hi)
  have hend_dl : s'.traceDLEnd[dl]?.getD 0 = pos + 1 := by rw [hend_at dl hdl_lt]; simp
  have htvar_pos : s'.traceVariable[pos]?.getD 0 = v := by rw [htvar_at pos hpos_lt]; simp
  have htval_pos : s'.traceValue[pos]?.getD false = value := by rw [htval_at pos hpos_lt]; simp
  have htruth_toList :
      s'.truthAssignment.toList = s.truthAssignment.toList.set v (boolToInt value) := by
    simp [s', setVariable]
  have hv_not_active : ∀ i < pos, s.traceVariable[i]?.getD 0 ≠ v := by
    intro i hi heq
    have hmem := h.trace_ok.trace_subset_ghost hdl i hi
    rw [heq] at hmem
    have hnot := h.truth_ok.unset_notMem_trace v hv_lt hunset
    cases hb : s.traceValue[i]?.getD false
    · rw [hb] at hmem; exact hnot.1 hmem
    · rw [hb] at hmem; exact hnot.2 hmem
  have hlower_end_le_pos : ∀ k < dl, s.traceDLEnd[k]?.getD 0 ≤ pos := by
    have hmono : ∀ k ≤ dl, s.traceDLEnd[k]?.getD 0 ≤ pos := by
      intro k hk
      induction hk_diff : dl - k generalizing k with
      | zero =>
        have : k = dl := by omega
        subst this; exact le_rfl
      | succ d ih =>
        have hklt : k < dl := by omega
        have hstep := h.trace_ok.layer_contiguous hdl k hklt
        have hle := h.trace_ok.layer_le hdl (k + 1) (by omega)
        have hrec := ih (k + 1) (by omega) (by omega)
        omega
    intro k hk; exact hmono k (Nat.le_of_lt hk)
  have htr' : s'.ValidAssignmentTrace := by
    refine ⟨h.trace_ok.dl_bounds,
      by simp [s', setVariable, htvar_size],
      by simp [s', setVariable, htval_size],
      h.trace_ok.traceDLStart_size,
      by simp [s', setVariable, hend_size],
      fun hneg ↦ by omega,
      fun _ ↦ h.trace_ok.start_zero hdl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ k hk
      have hk_lt : k < s.variablesCount := by omega
      rw [hend_at k hk_lt]
      by_cases hkeq : dl = k
      · subst hkeq; simp only [↓reduceIte]; change s.traceDLStart[dl]?.getD 0 ≤ pos + 1; omega
      · simp only [hkeq, ↓reduceIte]; exact h.trace_ok.layer_le hdl k hk
    · intro _ k hk
      have hk_lt : k < s.variablesCount := by omega
      have hne : dl ≠ k := by omega
      rw [hend_at k hk_lt]
      simp only [hne, ↓reduceIte]
      exact h.trace_ok.lower_layer_lt hdl k hk
    · intro _ k hk
      have hk_lt : k < s.variablesCount := by omega
      have hne : dl ≠ k := by omega
      rw [hend_at k hk_lt]
      simp only [hne, ↓reduceIte]
      exact h.trace_ok.layer_contiguous hdl k hk
    · intro _
      change s'.traceDLEnd[dl]?.getD 0 ≤ s.variablesCount
      rw [hend_dl]; omega
    · intro _ i hi
      change i < s'.traceDLEnd[dl]?.getD 0 at hi
      rw [hend_dl] at hi
      have hi_lt : i < s.variablesCount := by omega
      rw [htvar_at i hi_lt]
      split_ifs with hpi
      · exact hv_lt
      · exact h.trace_ok.trace_var_lt hdl i (by omega)
    · intro _ i hi j hj heq
      change i < s'.traceDLEnd[dl]?.getD 0 at hi
      change j < s'.traceDLEnd[dl]?.getD 0 at hj
      rw [hend_dl] at hi hj
      have hi_lt : i < s.variablesCount := by omega
      have hj_lt : j < s.variablesCount := by omega
      rw [htvar_at i hi_lt, htvar_at j hj_lt] at heq
      split_ifs at heq with hpi hpj
      · omega
      · exact absurd heq.symm (hv_not_active j (by omega))
      · exact absurd heq (hv_not_active i (by omega))
      · exact h.trace_ok.trace_var_nodup hdl i (by omega) j (by omega) heq
    · intro _ i hi
      change i < s'.traceDLEnd[dl]?.getD 0 at hi
      rw [hend_dl] at hi
      have hi_lt : i < s.variablesCount := by omega
      rw [htvar_at i hi_lt, htval_at i hi_lt]
      change (if pos = i then v else s.traceVariable[i]?.getD 0,
          if pos = i then value else s.traceValue[i]?.getD false) ∈
        insert (v, value) s.assignmentsTrace
      split_ifs with hpi
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h.trace_ok.trace_subset_ghost hdl i (by omega))
    · intro _ p hp
      change p ∈ insert (v, value) s.assignmentsTrace at hp
      change ∃ i < s'.traceDLEnd[dl]?.getD 0,
        (s'.traceVariable[i]?.getD 0, s'.traceValue[i]?.getD false) = p
      rw [hend_dl]
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact ⟨pos, by omega, by rw [htvar_pos, htval_pos]⟩
      · obtain ⟨i, hi, hpEq⟩ := h.trace_ok.ghost_subset_trace hdl p hp'
        have hi_lt : i < s.variablesCount := by omega
        have hne : pos ≠ i := by omega
        refine ⟨i, by omega, ?_⟩
        rw [htvar_at i hi_lt, htval_at i hi_lt]
        simp only [hne, ↓reduceIte, hpEq]
  have htruth' : s'.ValidTruthAssignment := by
    refine ⟨by simp [s', setVariable, htruth_size], ?_, ?_, ?_⟩
    · intro i hi
      rw [htruth_at i hi]
      split_ifs
      · exact boolToInt_mem value
      · exact h.truth_ok.values_valid i hi
    · intro i hi hne
      rw [htruth_at i hi] at hne ⊢
      change
        (i, decide ((if v = i then boolToInt value else s.truthAssignment[i]?.getD (-1)) = 1)) ∈
        insert (v, value) s.assignmentsTrace
      split_ifs at hne ⊢ with hvi
      · subst hvi
        have hdec : decide (boolToInt value = 1) = value := by cases value <;> decide
        rw [hdec]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h.truth_ok.assigned_mem_trace i hi hne)
    · intro i hi heq
      rw [htruth_at i hi] at heq
      split_ifs at heq with hvi
      · exact absurd heq (boolToInt_ne_neg_one value)
      · have hnot := h.truth_ok.unset_notMem_trace i hi heq
        have hne : i ≠ v := Ne.symm hvi
        change (i, false) ∉ insert (v, value) s.assignmentsTrace ∧
          (i, true) ∉ insert (v, value) s.assignmentsTrace
        simp [Finset.mem_insert, hne, hnot.1, hnot.2]
  have hcounts' : s'.ValidLiteralsCount := by
    have hpos_nd := nodup_of_pairwise_lt (h.occ_ok.pos_sorted v hv_lt)
    have hneg_nd := nodup_of_pairwise_lt (h.occ_ok.neg_sorted v hv_lt)
    have ht_size : s.trueLiteralsCount.size = s.clauses.length := h.counts_ok.trueCount_size
    have hf_size : s.falseLiteralsCount.size = s.clauses.length := h.counts_ok.falseCount_size
    have hpos_cnt : ∀ i, (hi : i < s.clauses.length) →
        (if i ∈ s.positiveLiteralsToClauses[v]?.getD [] then s.clauses[i].count ((v : ℤ) + 1)
         else 0) = s.clauses[i].count ((v : ℤ) + 1) := by
      intro i hi
      split_ifs with hmem
      · rfl
      · symm; exact List.count_eq_zero.mpr (h.occ_ok.pos_complete v hv_lt i hi hmem)
    have hneg_cnt : ∀ i, (hi : i < s.clauses.length) →
        (if i ∈ s.negativeLiteralsToClauses[v]?.getD [] then s.clauses[i].count (-((v : ℤ) + 1))
         else 0) = s.clauses[i].count (-((v : ℤ) + 1)) := by
      intro i hi
      split_ifs with hmem
      · rfl
      · symm; exact List.count_eq_zero.mpr (h.occ_ok.neg_complete v hv_lt i hi hmem)
    have hunset_list : s.truthAssignment.toList[v]?.getD (-1) = -1 := by
      have hv_sz : v < s.truthAssignment.size := htruth_size.symm ▸ hv_lt
      have h1 : s.truthAssignment.toList[v]?.getD (-1) = s.truthAssignment[v]?.getD (-1) := by
        rw [List.getElem?_eq_getElem (by simpa), Array.getElem?_eq_getElem hv_sz]
        rfl
      rw [h1, hunset]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [s', setVariable]
      cases value <;> simp [size_addLiteralCounts, ht_size]
    · simp only [s', setVariable]
      cases value <;> simp [size_addLiteralCounts, hf_size]
    · intro i hi
      have hi' : i < s.clauses.length := hcls'_eq ▸ hi
      change s'.trueLiteralsCount[i]?.getD 0 =
        countTrueLiterals s'.truthAssignment.toList s.clauses[i]
      rw [htruth_toList,
        countTrueLiterals_set h.validValuesTruthAssignment hv_lt hunset_list value
          (fun _ hℓ ↦ h.clauses_ok.mem (List.getElem_mem hi') hℓ),
        ← h.counts_ok.trueCount_eq i hi']
      simp only [s', setVariable]
      cases value
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [getElem?_addLiteralCounts hneg_nd (ht_size.symm ▸ hi'),
          List.getElem?_eq_getElem hi', Option.getD_some, hneg_cnt i hi']
      · simp only [↓reduceIte]
        rw [getElem?_addLiteralCounts hpos_nd (ht_size.symm ▸ hi'),
          List.getElem?_eq_getElem hi', Option.getD_some, hpos_cnt i hi']
    · intro i hi
      have hi' : i < s.clauses.length := hcls'_eq ▸ hi
      change s'.falseLiteralsCount[i]?.getD 0 =
        countFalseLiterals s'.truthAssignment.toList s.clauses[i]
      rw [htruth_toList,
        countFalseLiterals_set h.validValuesTruthAssignment hv_lt hunset_list value
          (fun _ hℓ ↦ h.clauses_ok.mem (List.getElem_mem hi') hℓ),
        ← h.counts_ok.falseCount_eq i hi']
      simp only [s', setVariable]
      cases value
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [getElem?_addLiteralCounts hpos_nd (hf_size.symm ▸ hi'),
          List.getElem?_eq_getElem hi', Option.getD_some, hpos_cnt i hi']
      · simp only [↓reduceIte]
        rw [getElem?_addLiteralCounts hneg_nd (hf_size.symm ▸ hi'),
          List.getElem?_eq_getElem hi', Option.getD_some, hneg_cnt i hi']
  have hlower_dl : ∀ i < dl, s.getDecisionLevel i = s'.getDecisionLevel i := by
    intro i hi
    have hi_lt : i < s.variablesCount := by omega
    have hne : dl ≠ i := by omega
    have hend_le : s.traceDLEnd[i]?.getD 0 ≤ pos := hlower_end_le_pos i hi
    ext p
    simp only [mem_getDecisionLevel_iff, hend_at i hi_lt, hne, ↓reduceIte]
    constructor
    · rintro ⟨j, hlo, hhi, hp⟩
      have hj_lt : j < s.variablesCount := by omega
      have hne_j : pos ≠ j := by omega
      refine ⟨j, hlo, hhi, ?_⟩
      rw [htvar_at j hj_lt, htval_at j hj_lt]
      simp only [hne_j, ↓reduceIte, hp]
    · rintro ⟨j, hlo, hhi, hp⟩
      have hj_lt : j < s.variablesCount := by omega
      have hne_j : pos ≠ j := by omega
      rw [htvar_at j hj_lt, htval_at j hj_lt] at hp
      simp only [hne_j, ↓reduceIte] at hp
      exact ⟨j, hlo, hhi, hp⟩
  have htop_dl : s'.getDecisionLevel dl = insert (v, value) (s.getDecisionLevel dl) := by
    ext p
    simp only [mem_getDecisionLevel_iff, Finset.mem_insert, hend_dl]
    change (∃ i, s.traceDLStart[dl]?.getD 0 ≤ i ∧ i < pos + 1 ∧
        (s'.traceVariable[i]?.getD 0, s'.traceValue[i]?.getD false) = p) ↔
      p = (v, value) ∨ ∃ i, s.traceDLStart[dl]?.getD 0 ≤ i ∧ i < pos ∧
        (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false) = p
    constructor
    · rintro ⟨i, hlo, hhi, hp⟩
      by_cases hpi : i = pos
      · subst hpi
        rw [htvar_pos, htval_pos] at hp
        exact Or.inl hp.symm
      · have hi_lt : i < s.variablesCount := by omega
        have hne : pos ≠ i := Ne.symm hpi
        rw [htvar_at i hi_lt, htval_at i hi_lt] at hp
        simp only [hne, ↓reduceIte] at hp
        exact Or.inr ⟨i, hlo, by omega, hp⟩
    · rintro (rfl | ⟨i, hlo, hhi, hp⟩)
      · exact ⟨pos, hstart_le_pos, by omega, by rw [htvar_pos, htval_pos]⟩
      · have hi_lt : i < s.variablesCount := by omega
        have hne : pos ≠ i := by omega
        refine ⟨i, hlo, by omega, ?_⟩
        rw [htvar_at i hi_lt, htval_at i hi_lt]
        simp only [hne, ↓reduceIte, hp]
  have hcount : s'.countUnset + 1 = s.countUnset :=
    countUnset_add_one_of_set (htruth_size.symm ▸ hv_lt) hunset (boolToInt_ne_neg_one value)
      htruth_toList
  refine ⟨⟨h.clauses_ok.of_eq rfl rfl, htr', htruth', hcounts',
    h.occ_ok.of_eq rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl,
    ?_, hend_dl, htvar_pos, htval_pos, htruth_toList, ?_, ?_, hlower_dl, rfl, htop_dl, hcount⟩
  · change s.traceDLStart[dl]?.getD 0 < s'.traceDLEnd[dl]?.getD 0
    rw [hend_dl]; omega
  · intro i hi hne
    have hne' : dl ≠ i := Ne.symm hne
    rw [hend_at i hi]
    simp only [hne', ↓reduceIte]
  · intro i hi hne
    have hne' : pos ≠ i := Ne.symm hne
    rw [htvar_at i hi, htval_at i hi]
    simp only [hne', ↓reduceIte, and_self]

/-! ### 3. `setLiteral` with Recursive Unit Propagation (Section 3.2.3, `main.tex` lines 697–745) -/

/-- Set `literal` to `value` via `setVariable` and recursively propagate all resulting unit
clauses until no unit clause remains, matching `setLiteral(literal, value)` (Section 3.2.3,
`main.tex` lines 709–736). Termination uses `countUnset` (`decreases countUnsetVariables`). -/
@[expose] def setLiteral (s : FormulaState) (literal : ℤ) (value : Bool) : FormulaState :=
  let p := convertLVtoBool literal value
  let s₁ := s.setVariable p.1 p.2
  match s₁.findUnitLiteral? with
  | none => s₁
  | some u =>
    if _hlt : s₁.countUnset < s.countUnset then
      setLiteral s₁ u true
    else
      s₁
termination_by s.countUnset

/-- Complete Hoare specification of `setLiteral` (Section 3.2.3, `main.tex` lines 709–736):
preserves `Valid`, strictly decreases `countUnset`, updates `assignmentsTrace` by
`getDecisionLevel(decisionLevel)`, preserves all prior trace prefixes and lower decision levels,
propagates until no unit clause remains, and preserves `isSatisfiableExtend`. -/
theorem setLiteral_spec (s : FormulaState) (h : s.Valid) {literal : ℤ}
    (hlit : validLiteral s.variablesCount literal)
    (hunset : s.litVal literal = -1)
    (hdl : 0 ≤ s.decisionLevel) (value : Bool) :
    let s' := s.setLiteral literal value
    let dl := s.decisionLevel.toNat
    let vi := convertLVtoVI literal value
    s'.Valid ∧
    s'.decisionLevel = s.decisionLevel ∧
    s'.variablesCount = s.variablesCount ∧
    s'.clauses = s.clauses ∧
    s'.traceDLStart = s.traceDLStart ∧
    s'.traceDLStart[dl]?.getD 0 < s'.traceDLEnd[dl]?.getD 0 ∧
    s.traceDLEnd[dl]?.getD 0 < s'.traceDLEnd[dl]?.getD 0 ∧
    (∀ x < s.traceDLEnd[dl]?.getD 0,
      s'.traceVariable[x]?.getD 0 = s.traceVariable[x]?.getD 0 ∧
      s'.traceValue[x]?.getD false = s.traceValue[x]?.getD false) ∧
    s'.assignmentsTrace = s.assignmentsTrace ∪ s'.getDecisionLevel dl ∧
    (∀ i < dl, s.getDecisionLevel i = s'.getDecisionLevel i) ∧
    s'.countUnset < s.countUnset ∧
    (isSatisfiableExtend s.clauses (s.truthAssignment.toList.set vi.1 vi.2) ↔
      isSatisfiableExtend s'.clauses s'.truthAssignment.toList) ∧
    s'.findUnitLiteral? = none := by
  induction hn : s.countUnset using Nat.strong_induction_on generalizing s literal value with
  | ind n ih =>
    dsimp only
    let p := convertLVtoBool literal value
    let s₁ := s.setVariable p.1 p.2
    have hv : validVariable s.variablesCount p.1 := litVar_lt_of_validLiteral hlit
    have hunset_v : s.truthAssignment[p.1]?.getD (-1) = -1 := by
      have h1 := (getLiteralValue_eq_neg_one_iff h.validValuesTruthAssignment hlit).mp hunset
      have hv_sz : p.1 < s.truthAssignment.size := h.truth_ok.truthAssignment_size.symm ▸ hv
      have h2 : s.truthAssignment.toList[p.1]?.getD (-1) = s.truthAssignment[p.1]?.getD (-1) := by
        rw [List.getElem?_eq_getElem (by simpa), Array.getElem?_eq_getElem hv_sz]
        rfl
      exact h2.symm.trans h1
    obtain ⟨h₁_valid, h₁_dl, h₁_vars, h₁_cls, h₁_start, h₁_lt, h₁_end, _, _,
      h₁_truth, _, h₁_tr_ne, h₁_lower, h₁_ghost, h₁_top, h₁_cnt⟩ :=
      setVariable_spec h hv hunset_v hdl p.2
    have h₁_cnt' : s₁.countUnset + 1 = s.countUnset := h₁_cnt
    have hlt_cnt : s₁.countUnset < s.countUnset := by omega
    have h₁_dl_nonneg : 0 ≤ s₁.decisionLevel := h₁_dl.symm ▸ hdl
    have hsub_top : s.getDecisionLevel s.decisionLevel.toNat ⊆ s.assignmentsTrace := by
      intro x hx
      obtain ⟨i, _, hhi, rfl⟩ := (mem_getDecisionLevel_iff s s.decisionLevel.toNat x).mp hx
      exact h.trace_ok.trace_subset_ghost hdl i hhi
    have h₁_union : s₁.assignmentsTrace =
        s.assignmentsTrace ∪ s₁.getDecisionLevel s.decisionLevel.toNat := by
      rw [h₁_ghost, h₁_top]
      ext x
      simp only [Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro (rfl | hx)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hx
      · rintro (hx | rfl | hx)
        · exact Or.inr hx
        · exact Or.inl rfl
        · exact Or.inr (hsub_top hx)
    have h₁_prefix : ∀ x < s.traceDLEnd[s.decisionLevel.toNat]?.getD 0,
        s₁.traceVariable[x]?.getD 0 = s.traceVariable[x]?.getD 0 ∧
        s₁.traceValue[x]?.getD false = s.traceValue[x]?.getD false := by
      intro x hx
      have hpos_lt := h.traceDLEnd_lt_of_unset hdl hv hunset_v
      exact h₁_tr_ne x (by omega) (by omega)
    cases hfind : s₁.findUnitLiteral? with
    | none =>
      have hstep : s.setLiteral literal value = s₁ := by
        rw [setLiteral]
        change (match s₁.findUnitLiteral? with
          | none => s₁
          | some u => if _ : s₁.countUnset < s.countUnset then s₁.setLiteral u true else s₁) = s₁
        rw [hfind]
      rw [hstep]
      have h₁_end' : s₁.traceDLEnd[s.decisionLevel.toNat]?.getD 0 =
          s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 + 1 := h₁_end
      refine ⟨h₁_valid, h₁_dl, h₁_vars, h₁_cls, h₁_start, h₁_lt, by omega, h₁_prefix,
        h₁_union, h₁_lower, hn ▸ hlt_cnt, ?_, hfind⟩
      rw [h₁_cls, h₁_truth]
      rfl
    | some u =>
      have hstep : s.setLiteral literal value = s₁.setLiteral u true := by
        rw [setLiteral]
        change (match s₁.findUnitLiteral? with
          | none => s₁
          | some u => if _ : s₁.countUnset < s.countUnset then s₁.setLiteral u true else s₁) =
          s₁.setLiteral u true
        rw [hfind]
        simp only [hlt_cnt, ↓reduceDIte]
      rw [hstep]
      obtain ⟨hu_valid, hu_unset, hu_equiv⟩ := findUnitLiteral?_some_spec h₁_valid hfind
      have hrec := ih s₁.countUnset (hn ▸ hlt_cnt) s₁ h₁_valid hu_valid hu_unset h₁_dl_nonneg
        true rfl
      dsimp only at hrec
      obtain ⟨h₂_valid, h₂_dl, h₂_vars, h₂_cls, h₂_start, h₂_lt, h₂_end, h₂_prefix,
        h₂_union, h₂_lower, h₂_cnt, h₂_equiv, h₂_none⟩ := hrec
      rw [h₁_dl] at h₂_lt h₂_end h₂_prefix h₂_union h₂_lower
      have h₁_end' : s₁.traceDLEnd[s.decisionLevel.toNat]?.getD 0 =
          s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 + 1 := h₁_end
      refine ⟨h₂_valid, h₂_dl.trans h₁_dl, h₂_vars.trans h₁_vars, h₂_cls.trans h₁_cls,
        h₂_start.trans h₁_start, h₂_lt, by omega, ?_, ?_, ?_, by omega, ?_, h₂_none⟩
      · intro x hx
        have h1 := h₁_prefix x hx
        have h2 := h₂_prefix x (by omega)
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      · have hsub₁ : s₁.getDecisionLevel s.decisionLevel.toNat ⊆
            (s₁.setLiteral u true).getDecisionLevel s.decisionLevel.toNat := by
          intro x hx
          obtain ⟨i, hlo, hhi, rfl⟩ :=
            (mem_getDecisionLevel_iff s₁ s.decisionLevel.toNat x).mp hx
          rw [mem_getDecisionLevel_iff]
          have hpi := h₂_prefix i hhi
          exact ⟨i, h₂_start ▸ hlo, by omega, by rw [hpi.1, hpi.2]⟩
        rw [h₂_union, h₁_union]
        ext x
        simp only [Finset.mem_union]
        tauto
      · intro i hi
        exact (h₁_lower i hi).trans (h₂_lower i hi)
      · have hstep0 :
            s.truthAssignment.toList.set (convertLVtoVI literal value).1
              (convertLVtoVI literal value).2 = s₁.truthAssignment.toList := by
          rw [h₁_truth]; rfl
        rw [hstep0, ← h₁_cls]
        exact hu_equiv.trans h₂_equiv

/-! ### 4. `removeLastVariable` and `revertLastDecisionLevel` (Section 3.2.4 & Section 5) -/

/-- Unassign the most recently assigned variable at the top of the current decision level,
updating `truthAssignment`, `traceDLEnd`, `assignmentsTrace`, and (via
`positiveLiteralsToClauses`/`negativeLiteralsToClauses`) `trueLiteralsCount` and
`falseLiteralsCount`, matching `removeLastVariable()` (Section 5 item 1, lines 1244–1251). -/
@[expose] def removeLastVariable (s : FormulaState) : FormulaState :=
  let dl := s.decisionLevel.toNat
  let pos := s.traceDLEnd[dl]?.getD 0 - 1
  let v := s.traceVariable[pos]?.getD 0
  let value := s.traceValue[pos]?.getD false
  let posClauses := s.positiveLiteralsToClauses[v]?.getD []
  let negClauses := s.negativeLiteralsToClauses[v]?.getD []
  let posLit : ℤ := (v : ℤ) + 1
  let negLit : ℤ := -((v : ℤ) + 1)
  { s with
    truthAssignment := s.truthAssignment.setIfInBounds v (-1)
    traceDLEnd := s.traceDLEnd.setIfInBounds dl pos
    assignmentsTrace := s.assignmentsTrace.erase (v, value)
    trueLiteralsCount :=
      if value then subLiteralCounts s.trueLiteralsCount s.clauses posLit posClauses
      else subLiteralCounts s.trueLiteralsCount s.clauses negLit negClauses
    falseLiteralsCount :=
      if value then subLiteralCounts s.falseLiteralsCount s.clauses negLit negClauses
      else subLiteralCounts s.falseLiteralsCount s.clauses posLit posClauses }

/-- Complete specification of `removeLastVariable`: preserves `Valid`, pops the last trace entry
from `assignmentsTrace` and the current layer, preserves all lower layers, and decrements
`traceDLEnd[dl]` by 1. -/
theorem removeLastVariable_spec {s : FormulaState} (h : s.Valid)
    (hdl : 0 ≤ s.decisionLevel)
    (hnonempty : s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
      s.traceDLEnd[s.decisionLevel.toNat]?.getD 0) :
    let s' := s.removeLastVariable
    let dl := s.decisionLevel.toNat
    let pos := s.traceDLEnd[dl]?.getD 0 - 1
    let v := s.traceVariable[pos]?.getD 0
    let value := s.traceValue[pos]?.getD false
    s'.Valid ∧
    s'.decisionLevel = s.decisionLevel ∧
    s'.variablesCount = s.variablesCount ∧
    s'.clauses = s.clauses ∧
    s'.traceVariable = s.traceVariable ∧
    s'.traceValue = s.traceValue ∧
    s'.traceDLStart = s.traceDLStart ∧
    s'.traceDLEnd[dl]?.getD 0 = pos ∧
    (∀ i < s.variablesCount, i ≠ dl → s'.traceDLEnd[i]?.getD 0 = s.traceDLEnd[i]?.getD 0) ∧
    s'.assignmentsTrace = s.assignmentsTrace.erase (v, value) ∧
    (∀ i < dl, s.getDecisionLevel i = s'.getDecisionLevel i) ∧
    s'.getDecisionLevel dl = (s.getDecisionLevel dl).erase (v, value) := by
  dsimp only
  let s' := s.removeLastVariable
  let dl := s.decisionLevel.toNat
  let oldEnd := s.traceDLEnd[dl]?.getD 0
  let pos := oldEnd - 1
  let v := s.traceVariable[pos]?.getD 0
  let value := s.traceValue[pos]?.getD false
  have hdl'_eq : s'.decisionLevel = s.decisionLevel := rfl
  have hvars'_eq : s'.variablesCount = s.variablesCount := rfl
  have hcls'_eq : s'.clauses = s.clauses := rfl
  have hold_def : oldEnd = s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 := rfl
  have hpos_def : pos = oldEnd - 1 := rfl
  have hdl_lt : dl < s.variablesCount := by have := h.trace_ok.dl_bounds; omega
  have hpos_lt_end : pos < oldEnd := by omega
  have hend_le : oldEnd ≤ s.variablesCount := h.trace_ok.end_le_vars hdl
  have hv : v < s.variablesCount := h.trace_ok.trace_var_lt hdl pos hpos_lt_end
  have hmem_top : (v, value) ∈ s.assignmentsTrace :=
    h.trace_ok.trace_subset_ghost hdl pos hpos_lt_end
  have hval_v : s.truthAssignment[v]?.getD (-1) = boolToInt value :=
    (h.truthAssignment_eq_of_mem_trace hmem_top).2
  have htruth_size : s.truthAssignment.size = s.variablesCount := h.truth_ok.truthAssignment_size
  have hend_size : s.traceDLEnd.size = s.variablesCount := h.trace_ok.traceDLEnd_size
  have hend_at : ∀ i < s.variablesCount,
      s'.traceDLEnd[i]?.getD 0 = if dl = i then pos else s.traceDLEnd[i]?.getD 0 := fun i hi ↦
    getElem?_setIfInBounds_getD s.traceDLEnd dl i pos 0 (hend_size.symm ▸ hi)
  have htruth_at : ∀ i < s.variablesCount,
      s'.truthAssignment[i]?.getD (-1) =
        if v = i then -1 else s.truthAssignment[i]?.getD (-1) := fun i hi ↦
    getElem?_setIfInBounds_getD s.truthAssignment v i (-1) (-1) (htruth_size.symm ▸ hi)
  have hend_dl : s'.traceDLEnd[dl]?.getD 0 = pos := by rw [hend_at dl hdl_lt]; simp
  have hv_not_below : ∀ i < pos, s.traceVariable[i]?.getD 0 ≠ v := by
    intro i hi heq
    have hij := h.trace_ok.trace_var_nodup hdl i (by omega) pos hpos_lt_end heq
    omega
  have htr' : s'.ValidAssignmentTrace := by
    refine ⟨h.trace_ok.dl_bounds, h.trace_ok.traceVariable_size, h.trace_ok.traceValue_size,
      h.trace_ok.traceDLStart_size, by simp [s', removeLastVariable, hend_size],
      fun hneg ↦ by omega, fun _ ↦ h.trace_ok.start_zero hdl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ k hk
      have hk_lt : k < s.variablesCount := by omega
      rw [hend_at k hk_lt]
      split_ifs with hkeq
      · subst hkeq
        have hstart_def : s.traceDLStart[dl]?.getD 0 =
            s.traceDLStart[s.decisionLevel.toNat]?.getD 0 := rfl
        change s.traceDLStart[dl]?.getD 0 ≤ pos
        omega
      · exact h.trace_ok.layer_le hdl k hk
    · intro _ k hk
      have hk_lt : k < s.variablesCount := by omega
      have hne : dl ≠ k := by omega
      rw [hend_at k hk_lt]
      simp only [hne, ↓reduceIte]
      exact h.trace_ok.lower_layer_lt hdl k hk
    · intro _ k hk
      have hk_lt : k < s.variablesCount := by omega
      have hne : dl ≠ k := by omega
      rw [hend_at k hk_lt]
      simp only [hne, ↓reduceIte]
      exact h.trace_ok.layer_contiguous hdl k hk
    · intro _
      change s'.traceDLEnd[dl]?.getD 0 ≤ s.variablesCount
      rw [hend_dl]; omega
    · intro _ i hi
      change i < s'.traceDLEnd[dl]?.getD 0 at hi
      rw [hend_dl] at hi
      exact h.trace_ok.trace_var_lt hdl i (by omega)
    · intro _ i hi j hj heq
      change i < s'.traceDLEnd[dl]?.getD 0 at hi
      change j < s'.traceDLEnd[dl]?.getD 0 at hj
      rw [hend_dl] at hi hj
      exact h.trace_ok.trace_var_nodup hdl i (by omega) j (by omega) heq
    · intro _ i hi
      change i < s'.traceDLEnd[dl]?.getD 0 at hi
      rw [hend_dl] at hi
      change (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false) ∈
        s.assignmentsTrace.erase (v, value)
      rw [Finset.mem_erase]
      refine ⟨?_, h.trace_ok.trace_subset_ghost hdl i (by omega)⟩
      intro heq
      exact hv_not_below i hi (congrArg Prod.fst heq)
    · intro _ p hp
      change p ∈ s.assignmentsTrace.erase (v, value) at hp
      obtain ⟨hne, hp_mem⟩ := Finset.mem_erase.mp hp
      obtain ⟨i, hi, hpEq⟩ := h.trace_ok.ghost_subset_trace hdl p hp_mem
      have hi_lt_pos : i < pos := by
        by_contra hge
        have hip : i = pos := by omega
        subst hip
        exact hne hpEq.symm
      change ∃ i < s'.traceDLEnd[dl]?.getD 0,
        (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false) = p
      rw [hend_dl]
      exact ⟨i, hi_lt_pos, hpEq⟩
  have htruth' : s'.ValidTruthAssignment := by
    refine ⟨by simp [s', removeLastVariable, htruth_size], ?_, ?_, ?_⟩
    · intro i hi
      rw [htruth_at i hi]
      split_ifs
      · exact Or.inl rfl
      · exact h.truth_ok.values_valid i hi
    · intro i hi hne
      rw [htruth_at i hi] at hne ⊢
      change (i, decide ((if v = i then -1 else s.truthAssignment[i]?.getD (-1)) = 1)) ∈
        s.assignmentsTrace.erase (v, value)
      split_ifs at hne ⊢ with hvi
      · exact absurd rfl hne
      · rw [Finset.mem_erase]
        refine ⟨fun heq ↦ hvi (congrArg Prod.fst heq).symm,
          h.truth_ok.assigned_mem_trace i hi hne⟩
    · intro i hi heq
      rw [htruth_at i hi] at heq
      change (i, false) ∉ s.assignmentsTrace.erase (v, value) ∧
        (i, true) ∉ s.assignmentsTrace.erase (v, value)
      split_ifs at heq with hvi
      · subst hvi
        constructor
        · intro hm
          obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hm
          have hval := (h.truthAssignment_eq_of_mem_trace hm').2
          have heq' : boolToInt value = boolToInt false := hval_v.symm.trans hval
          have hbf : value = false := boolToInt_injective heq'
          exact hne (by simp [hbf])
        · intro hm
          obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hm
          have hval := (h.truthAssignment_eq_of_mem_trace hm').2
          have heq' : boolToInt value = boolToInt true := hval_v.symm.trans hval
          have hbt : value = true := boolToInt_injective heq'
          exact hne (by simp [hbt])
      · have hnot := h.truth_ok.unset_notMem_trace i hi heq
        exact ⟨fun hm ↦ hnot.1 (Finset.mem_of_mem_erase hm),
          fun hm ↦ hnot.2 (Finset.mem_of_mem_erase hm)⟩
  have hcounts' : s'.ValidLiteralsCount := by
    have hpos_nd := nodup_of_pairwise_lt (h.occ_ok.pos_sorted v hv)
    have hneg_nd := nodup_of_pairwise_lt (h.occ_ok.neg_sorted v hv)
    have ht_size : s.trueLiteralsCount.size = s.clauses.length := h.counts_ok.trueCount_size
    have hf_size : s.falseLiteralsCount.size = s.clauses.length := h.counts_ok.falseCount_size
    have hvalid_truth' : validValuesTruthAssignment s.variablesCount s'.truthAssignment.toList :=
      htruth'.validValuesTruthAssignment
    have hs_eq_set :
        s.truthAssignment.toList = s'.truthAssignment.toList.set v (boolToInt value) := by
      apply List.ext_getElem
      · simp [htruth_size, s', removeLastVariable]
      · intro i hi₁ hi₂
        have hi_lt : i < s.variablesCount := by simpa [htruth_size] using hi₁
        have hi_sz : i < s.truthAssignment.size := htruth_size.symm ▸ hi_lt
        have hi_sz' : i < s'.truthAssignment.size := htruth'.truthAssignment_size.symm ▸ hi_lt
        by_cases hvi : v = i
        · subst hvi
          rw [List.getElem_set_self]
          have : s.truthAssignment[v]?.getD (-1) = s.truthAssignment.toList[v] := by
            rw [Array.getElem?_eq_getElem hi_sz, Option.getD_some]; rfl
          exact this.symm.trans hval_v
        · rw [List.getElem_set_ne hvi]
          have h1 : s.truthAssignment[i]?.getD (-1) = s.truthAssignment.toList[i] := by
            rw [Array.getElem?_eq_getElem hi_sz, Option.getD_some]; rfl
          have h2 : s'.truthAssignment[i]?.getD (-1) = s'.truthAssignment.toList[i] := by
            rw [Array.getElem?_eq_getElem hi_sz', Option.getD_some]; rfl
          rw [← h1, ← h2, htruth_at i hi_lt]
          simp only [hvi, ↓reduceIte]
    have hunset' : s'.truthAssignment.toList[v]?.getD (-1) = -1 := by
      have hv_sz' : v < s'.truthAssignment.size := htruth'.truthAssignment_size.symm ▸ hv
      have h2 : s'.truthAssignment.toList[v]?.getD (-1) = s'.truthAssignment[v]?.getD (-1) := by
        rw [List.getElem?_eq_getElem (by simpa), Array.getElem?_eq_getElem hv_sz']; rfl
      rw [h2, htruth_at v hv]; simp
    have hpos_cnt : ∀ i, (hi : i < s.clauses.length) →
        (if i ∈ s.positiveLiteralsToClauses[v]?.getD [] then s.clauses[i].count ((v : ℤ) + 1)
         else 0) = s.clauses[i].count ((v : ℤ) + 1) := by
      intro i hi
      split_ifs with hmem
      · rfl
      · symm; exact List.count_eq_zero.mpr (h.occ_ok.pos_complete v hv i hi hmem)
    have hneg_cnt : ∀ i, (hi : i < s.clauses.length) →
        (if i ∈ s.negativeLiteralsToClauses[v]?.getD [] then s.clauses[i].count (-((v : ℤ) + 1))
         else 0) = s.clauses[i].count (-((v : ℤ) + 1)) := by
      intro i hi
      split_ifs with hmem
      · rfl
      · symm; exact List.count_eq_zero.mpr (h.occ_ok.neg_complete v hv i hi hmem)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (if value then subLiteralCounts s.trueLiteralsCount s.clauses ((v : ℤ) + 1)
          (s.positiveLiteralsToClauses[v]?.getD [])
        else subLiteralCounts s.trueLiteralsCount s.clauses (-((v : ℤ) + 1))
          (s.negativeLiteralsToClauses[v]?.getD [])).size = s.clauses.length
      split_ifs <;> simp [size_subLiteralCounts, ht_size]
    · change (if value then subLiteralCounts s.falseLiteralsCount s.clauses (-((v : ℤ) + 1))
          (s.negativeLiteralsToClauses[v]?.getD [])
        else subLiteralCounts s.falseLiteralsCount s.clauses ((v : ℤ) + 1)
          (s.positiveLiteralsToClauses[v]?.getD [])).size = s.clauses.length
      split_ifs <;> simp [size_subLiteralCounts, hf_size]
    · intro i hi
      have hi' : i < s.clauses.length := hcls'_eq ▸ hi
      have hadd := countTrueLiterals_set hvalid_truth' hv hunset' value
        (fun _ hℓ ↦ h.clauses_ok.mem (List.getElem_mem hi') hℓ)
      rw [← hs_eq_set, ← h.counts_ok.trueCount_eq i hi'] at hadd
      change (if value then subLiteralCounts s.trueLiteralsCount s.clauses ((v : ℤ) + 1)
          (s.positiveLiteralsToClauses[v]?.getD [])
        else subLiteralCounts s.trueLiteralsCount s.clauses (-((v : ℤ) + 1))
          (s.negativeLiteralsToClauses[v]?.getD []))[i]?.getD 0 =
        countTrueLiterals s'.truthAssignment.toList s.clauses[i]
      split_ifs at hadd ⊢ with hvb
      · rw [getElem?_subLiteralCounts hpos_nd (ht_size.symm ▸ hi'),
          List.getElem?_eq_getElem hi', Option.getD_some, hpos_cnt i hi']
        omega
      · rw [getElem?_subLiteralCounts hneg_nd (ht_size.symm ▸ hi'),
          List.getElem?_eq_getElem hi', Option.getD_some, hneg_cnt i hi']
        omega
    · intro i hi
      have hi' : i < s.clauses.length := hcls'_eq ▸ hi
      have hadd := countFalseLiterals_set hvalid_truth' hv hunset' value
        (fun _ hℓ ↦ h.clauses_ok.mem (List.getElem_mem hi') hℓ)
      rw [← hs_eq_set, ← h.counts_ok.falseCount_eq i hi'] at hadd
      change (if value then subLiteralCounts s.falseLiteralsCount s.clauses (-((v : ℤ) + 1))
          (s.negativeLiteralsToClauses[v]?.getD [])
        else subLiteralCounts s.falseLiteralsCount s.clauses ((v : ℤ) + 1)
          (s.positiveLiteralsToClauses[v]?.getD []))[i]?.getD 0 =
        countFalseLiterals s'.truthAssignment.toList s.clauses[i]
      split_ifs at hadd ⊢ with hvb
      · rw [getElem?_subLiteralCounts hneg_nd (hf_size.symm ▸ hi'),
          List.getElem?_eq_getElem hi', Option.getD_some, hneg_cnt i hi']
        omega
      · rw [getElem?_subLiteralCounts hpos_nd (hf_size.symm ▸ hi'),
          List.getElem?_eq_getElem hi', Option.getD_some, hpos_cnt i hi']
        omega
  have hlower_dl : ∀ i < dl, s.getDecisionLevel i = s'.getDecisionLevel i := by
    intro i hi
    have hi_lt : i < s.variablesCount := by omega
    have hne : dl ≠ i := by omega
    ext p
    simp only [mem_getDecisionLevel_iff, hend_at i hi_lt, hne, ↓reduceIte]
    rfl
  have htop_dl : s'.getDecisionLevel dl = (s.getDecisionLevel dl).erase (v, value) := by
    ext p
    simp only [mem_getDecisionLevel_iff, Finset.mem_erase, hend_dl]
    change (∃ i, s.traceDLStart[dl]?.getD 0 ≤ i ∧ i < pos ∧
        (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false) = p) ↔
      p ≠ (v, value) ∧ ∃ i, s.traceDLStart[dl]?.getD 0 ≤ i ∧ i < oldEnd ∧
        (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false) = p
    constructor
    · rintro ⟨i, hlo, hhi, rfl⟩
      refine ⟨fun heq ↦ hv_not_below i hhi (congrArg Prod.fst heq), i, hlo, by omega, rfl⟩
    · rintro ⟨hne, i, hlo, hhi, hp⟩
      have hi_lt : i < pos := by
        by_contra hge
        have hip : i = pos := by omega
        subst hip
        exact hne hp.symm
      exact ⟨i, hlo, hi_lt, hp⟩
  refine ⟨⟨h.clauses_ok.of_eq rfl rfl, htr', htruth', hcounts',
    h.occ_ok.of_eq rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl,
    rfl, rfl, hend_dl, fun i hi hne ↦ by
      have hne' : dl ≠ i := Ne.symm hne
      rw [hend_at i hi]
      simp only [hne', ↓reduceIte],
    rfl, hlower_dl, htop_dl⟩

/-- Repeatedly call `removeLastVariable` until the top decision layer is empty, matching the
while loop in `revertLastDecisionLevel` (Section 5 item 1, `main.tex` lines 1244–1251). -/
@[expose] def revertCurrentLayer (s : FormulaState) : FormulaState :=
  if _h : 0 ≤ s.decisionLevel ∧
      s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
        s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 then
    let s' := s.removeLastVariable
    if _hlt :
        s'.traceDLEnd[s'.decisionLevel.toNat]?.getD 0 -
          s'.traceDLStart[s'.decisionLevel.toNat]?.getD 0 <
        s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 -
          s.traceDLStart[s.decisionLevel.toNat]?.getD 0 then
      revertCurrentLayer s'
    else
      s'
  else
    s
termination_by
  s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 - s.traceDLStart[s.decisionLevel.toNat]?.getD 0

private theorem revertCurrentLayer_spec (s : FormulaState) (h : s.Valid)
    (hdl : 0 ≤ s.decisionLevel) :
    let s' := s.revertCurrentLayer
    let dl := s.decisionLevel.toNat
    s'.Valid ∧
    s'.decisionLevel = s.decisionLevel ∧
    s'.variablesCount = s.variablesCount ∧
    s'.clauses = s.clauses ∧
    s'.traceVariable = s.traceVariable ∧
    s'.traceValue = s.traceValue ∧
    s'.traceDLStart = s.traceDLStart ∧
    s'.traceDLEnd[dl]?.getD 0 = s.traceDLStart[dl]?.getD 0 ∧
    (∀ i < s.variablesCount, i ≠ dl → s'.traceDLEnd[i]?.getD 0 = s.traceDLEnd[i]?.getD 0) ∧
    s'.assignmentsTrace = s.assignmentsTrace \ s.getDecisionLevel dl ∧
    (∀ i < dl, s.getDecisionLevel i = s'.getDecisionLevel i) := by
  induction hk :
      s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 -
        s.traceDLStart[s.decisionLevel.toNat]?.getD 0
      using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    dsimp only
    let dl := s.decisionLevel.toNat
    have hle : s.traceDLStart[dl]?.getD 0 ≤ s.traceDLEnd[dl]?.getD 0 :=
      h.trace_ok.layer_le hdl dl le_rfl
    by_cases hlt : s.traceDLStart[dl]?.getD 0 < s.traceDLEnd[dl]?.getD 0
    · have hcond : 0 ≤ s.decisionLevel ∧
          s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
            s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 := ⟨hdl, hlt⟩
      obtain ⟨h₁_valid, h₁_dl, h₁_vars, h₁_cls, h₁_tvar, h₁_tval, h₁_start, h₁_end,
        h₁_end_ne, h₁_ghost, h₁_lower, h₁_top⟩ := removeLastVariable_spec h hdl hlt
      let s₁ := s.removeLastVariable
      have hmeas_lt :
          s₁.traceDLEnd[s₁.decisionLevel.toNat]?.getD 0 -
            s₁.traceDLStart[s₁.decisionLevel.toNat]?.getD 0 <
          s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 -
            s.traceDLStart[s.decisionLevel.toNat]?.getD 0 := by
        rw [h₁_dl, h₁_start, h₁_end]
        omega
      have hstep : s.revertCurrentLayer = s₁.revertCurrentLayer := by
        rw [revertCurrentLayer]
        simp only [hcond]
        change (if _hlt :
            s₁.traceDLEnd[s₁.decisionLevel.toNat]?.getD 0 -
              s₁.traceDLStart[s₁.decisionLevel.toNat]?.getD 0 <
            s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 -
              s.traceDLStart[s.decisionLevel.toNat]?.getD 0 then
          s₁.revertCurrentLayer else s₁) = s₁.revertCurrentLayer
        simp only [hmeas_lt, ↓reduceDIte]
      rw [hstep]
      have hrec := ih _ (hk ▸ hmeas_lt) s₁ h₁_valid (h₁_dl.symm ▸ hdl) rfl
      dsimp only at hrec
      obtain ⟨h₂_valid, h₂_dl, h₂_vars, h₂_cls, h₂_tvar, h₂_tval, h₂_start, h₂_end,
        h₂_end_ne, h₂_ghost, h₂_lower⟩ := hrec
      rw [h₁_dl] at h₂_end h₂_end_ne h₂_ghost h₂_lower
      refine ⟨h₂_valid, h₂_dl.trans h₁_dl, h₂_vars.trans h₁_vars, h₂_cls.trans h₁_cls,
        h₂_tvar.trans h₁_tvar, h₂_tval.trans h₁_tval, h₂_start.trans h₁_start,
        h₂_end.trans (congrArg (fun a : Array ℕ ↦ a[dl]?.getD 0) h₁_start), ?_, ?_, ?_⟩
      · intro i hi hne
        exact (h₂_end_ne i (h₁_vars.symm ▸ hi) hne).trans (h₁_end_ne i hi hne)
      · rw [h₂_ghost, h₁_ghost, h₁_top]
        let topPair := (s.traceVariable[s.traceDLEnd[dl]?.getD 0 - 1]?.getD 0,
          s.traceValue[s.traceDLEnd[dl]?.getD 0 - 1]?.getD false)
        have hmem_top_dl : topPair ∈ s.getDecisionLevel dl := by
          rw [mem_getDecisionLevel_iff]
          exact ⟨s.traceDLEnd[dl]?.getD 0 - 1, by omega, by omega, rfl⟩
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hne, hmem⟩, hnot⟩
          exact ⟨hmem, fun hx ↦ hnot ⟨hne, hx⟩⟩
        · rintro ⟨hmem, hnot⟩
          refine ⟨⟨fun heq ↦ hnot (heq ▸ hmem_top_dl), hmem⟩, fun ⟨_, hx⟩ ↦ hnot hx⟩
      · intro i hi
        exact (h₁_lower i hi).trans (h₂_lower i hi)
    · have hnot : ¬ (0 ≤ s.decisionLevel ∧
          s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
            s.traceDLEnd[s.decisionLevel.toNat]?.getD 0) := fun hc ↦ hlt hc.2
      have hstep : s.revertCurrentLayer = s := by
        rw [revertCurrentLayer]
        simp only [hnot, ↓reduceDIte]
      rw [hstep]
      have heq_se : s.traceDLEnd[dl]?.getD 0 = s.traceDLStart[dl]?.getD 0 := by omega
      have hemp : s.getDecisionLevel dl = ∅ :=
        getDecisionLevel_eq_empty_of_le s dl (by omega)
      refine ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, heq_se, fun _ _ _ ↦ rfl,
        by rw [hemp, Finset.sdiff_empty], fun _ _ ↦ rfl⟩

/-- Revert all assignments made at the top decision level and decrement `decisionLevel` by 1,
matching `revertLastDecisionLevel()` (Section 3.2.4, `main.tex` lines 757–772). -/
@[expose] def revertLastDecisionLevel (s : FormulaState) : FormulaState :=
  let s₁ := s.revertCurrentLayer
  { s₁ with decisionLevel := s₁.decisionLevel - 1 }

/-- Complete Hoare specification of `revertLastDecisionLevel` (Section 3.2.4, `main.tex`
lines 757–772): decrements `decisionLevel`, removes `getDecisionLevel(old decisionLevel)` from
`assignmentsTrace`, preserves `Valid`, preserves all remaining layers `0..decisionLevel`, and
restores `traceDLStart[decisionLevel] < traceDLEnd[decisionLevel]` when `decisionLevel > -1`. -/
theorem revertLastDecisionLevel_spec {s : FormulaState} (h : s.Valid)
    (hdl : 0 ≤ s.decisionLevel) :
    let s' := s.revertLastDecisionLevel
    s'.decisionLevel = s.decisionLevel - 1 ∧
    s'.assignmentsTrace = s.assignmentsTrace \ s.getDecisionLevel s.decisionLevel.toNat ∧
    s'.Valid ∧
    (∀ i : ℕ, (i : ℤ) ≤ s'.decisionLevel → s.getDecisionLevel i = s'.getDecisionLevel i) ∧
    (s'.decisionLevel > -1 →
      s'.traceDLStart[s'.decisionLevel.toNat]?.getD 0 <
        s'.traceDLEnd[s'.decisionLevel.toNat]?.getD 0) ∧
    s'.variablesCount = s.variablesCount ∧
    s'.clauses = s.clauses := by
  dsimp only
  let s₁ := s.revertCurrentLayer
  let s' := s.revertLastDecisionLevel
  let dl := s.decisionLevel.toNat
  obtain ⟨h₁_valid, h₁_dl, h₁_vars, h₁_cls, _, _, h₁_start, h₁_end,
    _, h₁_ghost, h₁_lower⟩ := revertCurrentLayer_spec s h hdl
  have hdl'_eq : s'.decisionLevel = s.decisionLevel - 1 := by
    simp [s', revertLastDecisionLevel, h₁_dl]
  have hvars'_eq : s'.variablesCount = s.variablesCount := h₁_vars
  have htr' : s'.ValidAssignmentTrace := by
    refine ⟨⟨by omega, by have := h.trace_ok.dl_bounds; omega⟩,
      h₁_valid.trace_ok.traceVariable_size,
      h₁_valid.trace_ok.traceValue_size,
      h₁_valid.trace_ok.traceDLStart_size,
      h₁_valid.trace_ok.traceDLEnd_size,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hneg
      have hdl0 : s.decisionLevel.toNat = 0 := by omega
      have hstart0 : s.traceDLStart[0]?.getD 0 = 0 := h.trace_ok.start_zero hdl
      have hend0 : s₁.traceDLEnd[s.decisionLevel.toNat]?.getD 0 = 0 := by
        rw [h₁_end, hdl0, hstart0]
      have hcard := Valid.card_assignmentsTrace_eq_traceDLEnd h₁_valid.trace_ok
        (h₁_dl.symm ▸ hdl)
      rw [h₁_dl] at hcard
      change s₁.assignmentsTrace = ∅
      rw [← Finset.card_eq_zero, hcard, hend0]
    · intro hnonneg
      exact h₁_valid.trace_ok.start_zero (by omega)
    · intro hnonneg k hk
      exact h₁_valid.trace_ok.layer_le (by omega) k (by omega)
    · intro hnonneg k hk
      exact h₁_valid.trace_ok.lower_layer_lt (by omega) k (by omega)
    · intro hnonneg k hk
      exact h₁_valid.trace_ok.layer_contiguous (by omega) k (by omega)
    · intro hnonneg
      have hdl₁_nonneg : 0 ≤ s₁.decisionLevel := h₁_dl.symm ▸ hdl
      have hlt_dl : s'.decisionLevel.toNat < s₁.decisionLevel.toNat := by
        rw [h₁_dl, hdl'_eq]; omega
      have hcontig := h₁_valid.trace_ok.layer_contiguous hdl₁_nonneg s'.decisionLevel.toNat hlt_dl
      have heq_succ : s'.decisionLevel.toNat + 1 = dl := by rw [hdl'_eq]; omega
      have hle := h₁_valid.trace_ok.end_le_vars hdl₁_nonneg
      rw [h₁_dl] at hle
      change s₁.traceDLEnd[s'.decisionLevel.toNat]?.getD 0 ≤ s₁.variablesCount
      rw [hcontig, heq_succ, h₁_start, ← h₁_end]
      exact hle
    · intro hnonneg i hi
      have hdl₁_nonneg : 0 ≤ s₁.decisionLevel := h₁_dl.symm ▸ hdl
      have hlt_dl : s'.decisionLevel.toNat < s₁.decisionLevel.toNat := by
        rw [h₁_dl, hdl'_eq]; omega
      have hcontig := h₁_valid.trace_ok.layer_contiguous hdl₁_nonneg s'.decisionLevel.toNat hlt_dl
      have heq_succ : s'.decisionLevel.toNat + 1 = dl := by rw [hdl'_eq]; omega
      change i < s₁.traceDLEnd[s'.decisionLevel.toNat]?.getD 0 at hi
      rw [hcontig, heq_succ, h₁_start, ← h₁_end] at hi
      exact h₁_valid.trace_ok.trace_var_lt hdl₁_nonneg i (by rw [h₁_dl]; exact hi)
    · intro hnonneg i hi j hj heq
      have hdl₁_nonneg : 0 ≤ s₁.decisionLevel := h₁_dl.symm ▸ hdl
      have hlt_dl : s'.decisionLevel.toNat < s₁.decisionLevel.toNat := by
        rw [h₁_dl, hdl'_eq]; omega
      have hcontig := h₁_valid.trace_ok.layer_contiguous hdl₁_nonneg s'.decisionLevel.toNat hlt_dl
      have heq_succ : s'.decisionLevel.toNat + 1 = dl := by rw [hdl'_eq]; omega
      change i < s₁.traceDLEnd[s'.decisionLevel.toNat]?.getD 0 at hi
      change j < s₁.traceDLEnd[s'.decisionLevel.toNat]?.getD 0 at hj
      rw [hcontig, heq_succ, h₁_start, ← h₁_end] at hi hj
      exact h₁_valid.trace_ok.trace_var_nodup hdl₁_nonneg i (by rw [h₁_dl]; exact hi)
        j (by rw [h₁_dl]; exact hj) heq
    · intro hnonneg i hi
      have hdl₁_nonneg : 0 ≤ s₁.decisionLevel := h₁_dl.symm ▸ hdl
      have hlt_dl : s'.decisionLevel.toNat < s₁.decisionLevel.toNat := by
        rw [h₁_dl, hdl'_eq]; omega
      have hcontig := h₁_valid.trace_ok.layer_contiguous hdl₁_nonneg s'.decisionLevel.toNat hlt_dl
      have heq_succ : s'.decisionLevel.toNat + 1 = dl := by rw [hdl'_eq]; omega
      change i < s₁.traceDLEnd[s'.decisionLevel.toNat]?.getD 0 at hi
      rw [hcontig, heq_succ, h₁_start, ← h₁_end] at hi
      exact h₁_valid.trace_ok.trace_subset_ghost hdl₁_nonneg i (by rw [h₁_dl]; exact hi)
    · intro hnonneg p hp
      have hdl₁_nonneg : 0 ≤ s₁.decisionLevel := h₁_dl.symm ▸ hdl
      have hlt_dl : s'.decisionLevel.toNat < s₁.decisionLevel.toNat := by
        rw [h₁_dl, hdl'_eq]; omega
      have hcontig := h₁_valid.trace_ok.layer_contiguous hdl₁_nonneg s'.decisionLevel.toNat hlt_dl
      have heq_succ : s'.decisionLevel.toNat + 1 = dl := by rw [hdl'_eq]; omega
      obtain ⟨i, hi, hpEq⟩ := h₁_valid.trace_ok.ghost_subset_trace hdl₁_nonneg p hp
      rw [h₁_dl] at hi
      change ∃ i < s₁.traceDLEnd[s'.decisionLevel.toNat]?.getD 0,
        (s₁.traceVariable[i]?.getD 0, s₁.traceValue[i]?.getD false) = p
      rw [hcontig, heq_succ, h₁_start, ← h₁_end]
      exact ⟨i, hi, hpEq⟩
  have hvalid' : s'.Valid :=
    ⟨h₁_valid.clauses_ok.of_eq rfl rfl, htr', h₁_valid.truth_ok.of_eq rfl rfl rfl,
      h₁_valid.counts_ok.of_eq rfl rfl rfl rfl, h₁_valid.occ_ok.of_eq rfl rfl rfl rfl⟩
  have hdl_eq_layer : ∀ i, s₁.getDecisionLevel i = s'.getDecisionLevel i := fun i ↦ by
    ext p; simp only [mem_getDecisionLevel_iff]; rfl
  refine ⟨hdl'_eq, h₁_ghost, hvalid', ?_, ?_, h₁_vars, h₁_cls⟩
  · intro i hi
    have hi_lt : i < s.decisionLevel.toNat := by
      have : (i : ℤ) ≤ s.decisionLevel - 1 := hdl'_eq ▸ hi
      omega
    exact (h₁_lower i hi_lt).trans (hdl_eq_layer i)
  · intro hgt
    have hdl₁_nonneg : 0 ≤ s₁.decisionLevel := h₁_dl.symm ▸ hdl
    have hgt' : s.decisionLevel - 1 > -1 := by
      have : s'.decisionLevel > -1 := hgt
      omega
    have hlt_dl : s'.decisionLevel.toNat < s₁.decisionLevel.toNat := by
      rw [h₁_dl, hdl'_eq]; omega
    exact h₁_valid.trace_ok.lower_layer_lt hdl₁_nonneg s'.decisionLevel.toNat hlt_dl

/-- Disjointness between the assignments already present before `increaseDecisionLevel` and the
new assignments added at the freshly opened top decision level. -/
theorem disjoint_assignmentsTrace_topLayer {s : FormulaState} (h : s.Valid)
    (hdl : 0 ≤ s.decisionLevel) {T : Finset (ℕ × Bool)}
    (hT : ∀ p ∈ T, ∃ i < s.traceDLStart[s.decisionLevel.toNat]?.getD 0,
      (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false) = p) :
    Disjoint T (s.getDecisionLevel s.decisionLevel.toNat) := by
  rw [Finset.disjoint_left]
  intro p hpT hpTop
  obtain ⟨i, hi, rfl⟩ := hT p hpT
  obtain ⟨j, hlo, hhi, hpEq⟩ := (mem_getDecisionLevel_iff s s.decisionLevel.toNat _).mp hpTop
  have hle : s.traceDLStart[s.decisionLevel.toNat]?.getD 0 ≤
      s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 :=
    h.trace_ok.layer_le hdl s.decisionLevel.toNat le_rfl
  have hij := h.trace_ok.trace_var_nodup hdl i (by omega) j hhi (congrArg Prod.fst hpEq).symm
  omega

end FormulaState

end Papers.arxiv_2007_10842
