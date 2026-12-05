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

public import Papers.arxiv_2007_10842.Semantics
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# DPLL Data Structures and Class Invariants (`arXiv:2007.10842`, Section 3.1)

This module formalizes the imperative-style state record (`FormulaState`, modeling
`trait DataStructures` in Figure 2 of `main.tex`), the full class invariant (`FormulaState.Valid`),
initial state construction (`FormulaState.init`), and fast query predicates (`hasEmptyClause`,
`isEmpty`, `findUnitLiteral?`) from Section 3.1 and Figure 3 of Andrici and Ciobâcă,
*Who Verifies the Verifiers? A Computer-Checked Implementation of the DPLL Algorithm in Dafny*
(`arXiv:2007.10842`).

## Main definitions

* `Papers.arxiv_2007_10842.FormulaState`: state record mirroring all 13 fields of Figure 2
  (`variablesCount`, `clauses`, `decisionLevel`, `traceVariable`, `traceValue`, `traceDLStart`,
  `traceDLEnd`, `assignmentsTrace`, `truthAssignment`, `trueLiteralsCount`, `falseLiteralsCount`,
  `positiveLiteralsToClauses`, `negativeLiteralsToClauses`).
* `Papers.arxiv_2007_10842.FormulaState.Valid`: full class invariant combining clause bounds,
  layered assignment-trace invariants, truth-assignment–trace coherence, literal-count invariants,
  and sorted occurrence-list invariants.
* `Papers.arxiv_2007_10842.FormulaState.init`, `hasEmptyClause`, `isEmpty`, `findUnitLiteral?`:
  initial state construction and fast unit/conflict/satisfaction queries.

## Main results

* `Papers.arxiv_2007_10842.FormulaState.init_valid`: `FormulaState.init` establishes `Valid`.
* `Papers.arxiv_2007_10842.FormulaState.not_isSatisfiableExtend_of_hasEmptyClause`,
  `isSatisfiableExtend_of_isEmpty`, `exists_unset_literal_of_not_hasEmptyClause_of_not_isEmpty`:
  flowchart invariants (Figure 3, `propunsat`, `propfstsat`, and `prop2`).
* `Papers.arxiv_2007_10842.FormulaState.findUnitLiteral?_some_spec`: unit-clause forcing
  preserves `isSatisfiableExtend`.
-/

public section

namespace Papers.arxiv_2007_10842

open Cslib.Logic.PL

/-! ### The `FormulaState` data structure (Figure 2, `trait DataStructures`) -/

/-- State record modeling all 13 fields of `trait DataStructures` (Figure 2, `main.tex`
lines 454–470) in Andrici and Ciobâcă's verified Dafny DPLL solver. -/
@[ext]
structure FormulaState where
  /-- Number of propositional variables (`variablesCount`). -/
  variablesCount : ℕ
  /-- Input CNF formula as a list of signed-integer clauses (`clauses`). -/
  clauses : List (List ℤ)
  /-- Current decision level, initialized to `-1` (`decisionLevel`). -/
  decisionLevel : ℤ
  /-- Order in which variables were assigned (`traceVariable`). -/
  traceVariable : Array ℕ
  /-- Truth values assigned in trace order (`traceValue`). -/
  traceValue : Array Bool
  /-- Start index in the trace for each decision level (`traceDLStart`). -/
  traceDLStart : Array ℕ
  /-- Exclusive end index in the trace for each decision level (`traceDLEnd`). -/
  traceDLEnd : Array ℕ
  /-- Ghost set of currently active `(variable, value)` assignments (`assignmentsTrace`). -/
  assignmentsTrace : Finset (ℕ × Bool)
  /-- Current partial truth assignment with values in `{-1, 0, 1}` (`truthAssignment`). -/
  truthAssignment : Array ℤ
  /-- Number of currently true literals per clause (`trueLiteralsCount`). -/
  trueLiteralsCount : Array ℕ
  /-- Number of currently false literals per clause (`falseLiteralsCount`). -/
  falseLiteralsCount : Array ℕ
  /-- Sorted clause indices containing each positive literal `+(v + 1)`. -/
  positiveLiteralsToClauses : Array (List ℕ)
  /-- Sorted clause indices containing each negative literal `-(v + 1)`. -/
  negativeLiteralsToClauses : Array (List ℕ)

namespace FormulaState

/-- The set of `(variable, value)` assignments recorded at decision level `dl`, matching
`getDecisionLevel(dl)` (Section 3.2.1, lines 645–646). -/
def getDecisionLevel (s : FormulaState) (dl : ℕ) : Finset (ℕ × Bool) :=
  ((List.range' (s.traceDLStart[dl]?.getD 0)
      (s.traceDLEnd[dl]?.getD 0 - s.traceDLStart[dl]?.getD 0)).map fun i ↦
    (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false)).toFinset

/-- Membership characterization for `getDecisionLevel`. -/
theorem mem_getDecisionLevel_iff (s : FormulaState) (dl : ℕ) (p : ℕ × Bool) :
    p ∈ s.getDecisionLevel dl ↔
      ∃ i, s.traceDLStart[dl]?.getD 0 ≤ i ∧ i < s.traceDLEnd[dl]?.getD 0 ∧
        (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false) = p := by
  simp only [getDecisionLevel, List.mem_toFinset, List.mem_map, List.mem_range']
  constructor
  · rintro ⟨i, ⟨k, hk, rfl⟩, hp⟩
    exact ⟨s.traceDLStart[dl]?.getD 0 + k, by omega, by omega, by simpa using hp⟩
  · rintro ⟨i, hlo, hhi, hp⟩
    refine ⟨i, ⟨i - s.traceDLStart[dl]?.getD 0, by omega, by omega⟩, hp⟩

/-- When `traceDLEnd[dl] ≤ traceDLStart[dl]`, `getDecisionLevel dl` is empty. -/
theorem getDecisionLevel_eq_empty_of_le (s : FormulaState) (dl : ℕ)
    (h : s.traceDLEnd[dl]?.getD 0 ≤ s.traceDLStart[dl]?.getD 0) :
    s.getDecisionLevel dl = ∅ := by
  ext p
  simp only [mem_getDecisionLevel_iff, Finset.notMem_empty, iff_false, not_exists]
  intro i ⟨hlo, hhi, _⟩
  omega

/-- Number of unset variables in `s.truthAssignment`. -/
@[expose] def countUnset (s : FormulaState) : ℕ :=
  countUnsetVariables s.truthAssignment.toList

/-- If `s'` updates a single unset entry `v` of `s.truthAssignment` to a non-sentinel value,
then `s'.countUnset + 1 = s.countUnset`. -/
theorem countUnset_add_one_of_set {s s' : FormulaState} {v : ℕ} {val : ℤ}
    (hv : v < s.truthAssignment.size)
    (hunset : s.truthAssignment[v]?.getD (-1) = -1)
    (hval : val ≠ -1)
    (heq : s'.truthAssignment.toList = s.truthAssignment.toList.set v val) :
    s'.countUnset + 1 = s.countUnset := by
  have hv_len : v < s.truthAssignment.toList.length := by simpa using hv
  have hunset' : s.truthAssignment.toList[v] = -1 := by
    have hget : s.truthAssignment[v]?.getD (-1) = s.truthAssignment.toList[v] := by
      rw [Array.getElem?_eq_getElem hv, Option.getD_some]; rfl
    exact hget.symm.trans hunset
  simp only [countUnset, heq]
  exact countUnsetVariables_set_of_eq_neg_one hv_len hunset' hval

/-- Value of a signed literal `ℓ` in `s.truthAssignment`. -/
@[expose] def litVal (s : FormulaState) (ℓ : ℤ) : ℤ :=
  getLiteralValue s.truthAssignment.toList ℓ

/-! ### Class invariants (`valid`, Section 3.1, lines 514–600) -/

/-- All literals in `s.clauses` are valid for `s.variablesCount`. -/
def ValidClauses (s : FormulaState) : Prop :=
  ∀ c ∈ s.clauses, ∀ ℓ ∈ c, validLiteral s.variablesCount ℓ

/-- Invariant on the layered assignments trace (`validAssignmentTrace`, lines 514–522 & 628). -/
structure ValidAssignmentTrace (s : FormulaState) : Prop where
  /-- Decision level lies in `[-1, variablesCount)`. -/
  dl_bounds : -1 ≤ s.decisionLevel ∧ s.decisionLevel < s.variablesCount
  /-- `traceVariable` has length `variablesCount`. -/
  traceVariable_size : s.traceVariable.size = s.variablesCount
  /-- `traceValue` has length `variablesCount`. -/
  traceValue_size : s.traceValue.size = s.variablesCount
  /-- `traceDLStart` has length `variablesCount`. -/
  traceDLStart_size : s.traceDLStart.size = s.variablesCount
  /-- `traceDLEnd` has length `variablesCount`. -/
  traceDLEnd_size : s.traceDLEnd.size = s.variablesCount
  /-- At initial level `-1`, the ghost trace is empty. -/
  empty_at_neg_one : s.decisionLevel = -1 → s.assignmentsTrace = ∅
  /-- When `decisionLevel ≥ 0`, level `0` starts at index `0`. -/
  start_zero : 0 ≤ s.decisionLevel → s.traceDLStart[0]?.getD 0 = 0
  /-- Every active layer `k ≤ dl` has `start ≤ end`. -/
  layer_le : 0 ≤ s.decisionLevel → ∀ k ≤ s.decisionLevel.toNat,
    s.traceDLStart[k]?.getD 0 ≤ s.traceDLEnd[k]?.getD 0
  /-- Every strictly lower active layer `k < dl` is nonempty (`start < end`). -/
  lower_layer_lt : 0 ≤ s.decisionLevel → ∀ k < s.decisionLevel.toNat,
    s.traceDLStart[k]?.getD 0 < s.traceDLEnd[k]?.getD 0
  /-- Consecutive active layers are contiguous (`end[k] = start[k + 1]`). -/
  layer_contiguous : 0 ≤ s.decisionLevel → ∀ k < s.decisionLevel.toNat,
    s.traceDLEnd[k]?.getD 0 = s.traceDLStart[k + 1]?.getD 0
  /-- The active prefix of the trace stays within `variablesCount`. -/
  end_le_vars : 0 ≤ s.decisionLevel →
    s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 ≤ s.variablesCount
  /-- Every active trace entry stores a valid variable `< variablesCount`. -/
  trace_var_lt : 0 ≤ s.decisionLevel → ∀ i < s.traceDLEnd[s.decisionLevel.toNat]?.getD 0,
    s.traceVariable[i]?.getD 0 < s.variablesCount
  /-- No variable appears twice in the active trace prefix. -/
  trace_var_nodup : 0 ≤ s.decisionLevel →
    ∀ i < s.traceDLEnd[s.decisionLevel.toNat]?.getD 0,
    ∀ j < s.traceDLEnd[s.decisionLevel.toNat]?.getD 0,
    s.traceVariable[i]?.getD 0 = s.traceVariable[j]?.getD 0 → i = j
  /-- Forward link between imperative trace arrays and ghost `assignmentsTrace` (lines 516–517). -/
  trace_subset_ghost : 0 ≤ s.decisionLevel →
    ∀ i < s.traceDLEnd[s.decisionLevel.toNat]?.getD 0,
    (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false) ∈ s.assignmentsTrace
  /-- Backward link between ghost `assignmentsTrace` and imperative trace arrays (lines 519–521). -/
  ghost_subset_trace : 0 ≤ s.decisionLevel →
    ∀ p ∈ s.assignmentsTrace,
    ∃ i < s.traceDLEnd[s.decisionLevel.toNat]?.getD 0,
      (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false) = p

/-- Invariant linking `truthAssignment` and `assignmentsTrace` (lines 533–540). -/
structure ValidTruthAssignment (s : FormulaState) : Prop where
  /-- `truthAssignment` has length `variablesCount`. -/
  truthAssignment_size : s.truthAssignment.size = s.variablesCount
  /-- Entries lie in `{-1, 0, 1}`. -/
  values_valid : ∀ i < s.variablesCount,
    s.truthAssignment[i]?.getD (-1) = -1 ∨
    s.truthAssignment[i]?.getD (-1) = 0 ∨
    s.truthAssignment[i]?.getD (-1) = 1
  /-- Assigned variables appear in `assignmentsTrace` with matching boolean polarity. -/
  assigned_mem_trace : ∀ i < s.variablesCount, s.truthAssignment[i]?.getD (-1) ≠ -1 →
    (i, decide (s.truthAssignment[i]?.getD (-1) = 1)) ∈ s.assignmentsTrace
  /-- Unset variables appear in `assignmentsTrace` with neither polarity. -/
  unset_notMem_trace : ∀ i < s.variablesCount, s.truthAssignment[i]?.getD (-1) = -1 →
    (i, false) ∉ s.assignmentsTrace ∧ (i, true) ∉ s.assignmentsTrace

/-- Invariant linking `trueLiteralsCount` and `falseLiteralsCount` to specification counts
(lines 560–565). -/
structure ValidLiteralsCount (s : FormulaState) : Prop where
  /-- `trueLiteralsCount` has one entry per clause. -/
  trueCount_size : s.trueLiteralsCount.size = s.clauses.length
  /-- `falseLiteralsCount` has one entry per clause. -/
  falseCount_size : s.falseLiteralsCount.size = s.clauses.length
  /-- `trueLiteralsCount[i]` matches `countTrueLiterals` on `clauses[i]`. -/
  trueCount_eq : ∀ i, (hi : i < s.clauses.length) →
    s.trueLiteralsCount[i]?.getD 0 = countTrueLiterals s.truthAssignment.toList s.clauses[i]
  /-- `falseLiteralsCount[i]` matches `countFalseLiterals` on `clauses[i]`. -/
  falseCount_eq : ∀ i, (hi : i < s.clauses.length) →
    s.falseLiteralsCount[i]?.getD 0 = countFalseLiterals s.truthAssignment.toList s.clauses[i]

/-- Invariant for occurrence lists `positiveLiteralsToClauses` and `negativeLiteralsToClauses`
(lines 579–591). -/
structure ValidLiteralsToClauses (s : FormulaState) : Prop where
  /-- `positiveLiteralsToClauses` has one entry per variable. -/
  pos_size : s.positiveLiteralsToClauses.size = s.variablesCount
  /-- `negativeLiteralsToClauses` has one entry per variable. -/
  neg_size : s.negativeLiteralsToClauses.size = s.variablesCount
  /-- Positive occurrence lists are strictly ascending (`orderedAsc`). -/
  pos_sorted : ∀ v < s.variablesCount, (s.positiveLiteralsToClauses[v]?.getD []).Pairwise (· < ·)
  /-- Positive occurrence lists contain valid clause indices in which `+(v + 1)` occurs. -/
  pos_mem : ∀ v < s.variablesCount, ∀ cIdx ∈ s.positiveLiteralsToClauses[v]?.getD [],
    ∃ hc : cIdx < s.clauses.length, ((v : ℤ) + 1) ∈ s.clauses[cIdx]
  /-- Positive occurrence lists omit no clause containing `+(v + 1)`. -/
  pos_complete : ∀ v < s.variablesCount, ∀ cIdx, (hc : cIdx < s.clauses.length) →
    cIdx ∉ s.positiveLiteralsToClauses[v]?.getD [] → ((v : ℤ) + 1) ∉ s.clauses[cIdx]
  /-- Negative occurrence lists are strictly ascending (`orderedAsc`). -/
  neg_sorted : ∀ v < s.variablesCount, (s.negativeLiteralsToClauses[v]?.getD []).Pairwise (· < ·)
  /-- Negative occurrence lists contain valid clause indices in which `-(v + 1)` occurs. -/
  neg_mem : ∀ v < s.variablesCount, ∀ cIdx ∈ s.negativeLiteralsToClauses[v]?.getD [],
    ∃ hc : cIdx < s.clauses.length, (-((v : ℤ) + 1)) ∈ s.clauses[cIdx]
  /-- Negative occurrence lists omit no clause containing `-(v + 1)`. -/
  neg_complete : ∀ v < s.variablesCount, ∀ cIdx, (hc : cIdx < s.clauses.length) →
    cIdx ∉ s.negativeLiteralsToClauses[v]?.getD [] → (-((v : ℤ) + 1)) ∉ s.clauses[cIdx]

/-- Full class invariant `valid()` of `Formula` / `DataStructures` (Section 3.1, lines 593–600). -/
structure Valid (s : FormulaState) : Prop where
  /-- All clauses contain only valid literals. -/
  clauses_ok : s.ValidClauses
  /-- Layered assignment trace and ghost set are coherent. -/
  trace_ok : s.ValidAssignmentTrace
  /-- `truthAssignment` matches `assignmentsTrace`. -/
  truth_ok : s.ValidTruthAssignment
  /-- `trueLiteralsCount` and `falseLiteralsCount` match specification counts. -/
  counts_ok : s.ValidLiteralsCount
  /-- Occurrence lists accurately index positive and negative literals. -/
  occ_ok : s.ValidLiteralsToClauses

/-! ### Key consequences of `Valid` -/

/-- Transfer `ValidClauses` across states with equal `variablesCount` and `clauses`. -/
theorem ValidClauses.of_eq {s₁ s₂ : FormulaState} (h : s₁.ValidClauses)
    (hv : s₁.variablesCount = s₂.variablesCount) (hc : s₁.clauses = s₂.clauses) :
    s₂.ValidClauses := by
  intro c hcm ℓ hℓ
  rw [← hv]
  exact h c (hc ▸ hcm) ℓ hℓ

/-- Transfer `ValidTruthAssignment` across states with equal `variablesCount`, `truthAssignment`,
and `assignmentsTrace`. -/
theorem ValidTruthAssignment.of_eq {s₁ s₂ : FormulaState} (h : s₁.ValidTruthAssignment)
    (hv : s₁.variablesCount = s₂.variablesCount)
    (ht : s₁.truthAssignment = s₂.truthAssignment)
    (ha : s₁.assignmentsTrace = s₂.assignmentsTrace) :
    s₂.ValidTruthAssignment := by
  refine ⟨by rw [← hv, ← ht]; exact h.truthAssignment_size,
    fun i hi ↦ by rw [← ht]; exact h.values_valid i (hv ▸ hi),
    fun i hi hne ↦ by rw [← ht, ← ha]; exact h.assigned_mem_trace i (hv ▸ hi) (ht.symm ▸ hne),
    fun i hi heq ↦ by rw [← ha]; exact h.unset_notMem_trace i (hv ▸ hi) (ht.symm ▸ heq)⟩

/-- Transfer `ValidLiteralsCount` across states with equal `clauses`, `truthAssignment`,
`trueLiteralsCount`, and `falseLiteralsCount`. -/
theorem ValidLiteralsCount.of_eq {s₁ s₂ : FormulaState} (h : s₁.ValidLiteralsCount)
    (hc : s₁.clauses = s₂.clauses)
    (ht : s₁.truthAssignment = s₂.truthAssignment)
    (htc : s₁.trueLiteralsCount = s₂.trueLiteralsCount)
    (hfc : s₁.falseLiteralsCount = s₂.falseLiteralsCount) :
    s₂.ValidLiteralsCount := by
  refine ⟨by rw [← htc, ← hc]; exact h.trueCount_size,
    by rw [← hfc, ← hc]; exact h.falseCount_size,
    fun i hi ↦ by
      have hi₁ : i < s₁.clauses.length := hc ▸ hi
      have hcl : s₁.clauses[i] = s₂.clauses[i] := by simp [hc]
      rw [← htc, ← ht, h.trueCount_eq i hi₁, hcl],
    fun i hi ↦ by
      have hi₁ : i < s₁.clauses.length := hc ▸ hi
      have hcl : s₁.clauses[i] = s₂.clauses[i] := by simp [hc]
      rw [← hfc, ← ht, h.falseCount_eq i hi₁, hcl]⟩

/-- Transfer `ValidLiteralsToClauses` across states with equal `variablesCount`, `clauses`,
`positiveLiteralsToClauses`, and `negativeLiteralsToClauses`. -/
theorem ValidLiteralsToClauses.of_eq {s₁ s₂ : FormulaState} (h : s₁.ValidLiteralsToClauses)
    (hv : s₁.variablesCount = s₂.variablesCount)
    (hc : s₁.clauses = s₂.clauses)
    (hp : s₁.positiveLiteralsToClauses = s₂.positiveLiteralsToClauses)
    (hn : s₁.negativeLiteralsToClauses = s₂.negativeLiteralsToClauses) :
    s₂.ValidLiteralsToClauses := by
  refine ⟨by rw [← hp, ← hv]; exact h.pos_size,
    by rw [← hn, ← hv]; exact h.neg_size,
    fun v hvv ↦ by rw [← hp]; exact h.pos_sorted v (hv ▸ hvv),
    fun v hvv cIdx hmem ↦ by
      obtain ⟨hci, hlit⟩ := h.pos_mem v (hv ▸ hvv) cIdx (hp ▸ hmem)
      exact ⟨hc ▸ hci, by simpa [hc] using hlit⟩,
    fun v hvv cIdx hci hnot ↦ by
      have h1 := h.pos_complete v (hv ▸ hvv) cIdx (hc ▸ hci) (hp ▸ hnot)
      simpa [hc] using h1,
    fun v hvv ↦ by rw [← hn]; exact h.neg_sorted v (hv ▸ hvv),
    fun v hvv cIdx hmem ↦ by
      obtain ⟨hci, hlit⟩ := h.neg_mem v (hv ▸ hvv) cIdx (hn ▸ hmem)
      exact ⟨hc ▸ hci, by simpa [hc] using hlit⟩,
    fun v hvv cIdx hci hnot ↦ by
      have h1 := h.neg_complete v (hv ▸ hvv) cIdx (hc ▸ hci) (hn ▸ hnot)
      simpa [hc] using h1⟩

/-- Every literal of a clause in a `ValidClauses` state is valid for `variablesCount`. -/
theorem ValidClauses.mem {s : FormulaState} (h : s.ValidClauses) {c : List ℤ} (hc : c ∈ s.clauses)
    {ℓ : ℤ} (hℓ : ℓ ∈ c) : validLiteral s.variablesCount ℓ :=
  h c hc ℓ hℓ

/-- Derive `validValuesTruthAssignment` directly from `ValidTruthAssignment`. -/
theorem ValidTruthAssignment.validValuesTruthAssignment {s : FormulaState}
    (h : s.ValidTruthAssignment) :
    validValuesTruthAssignment s.variablesCount s.truthAssignment.toList := by
  rw [validValuesTruthAssignment_iff]
  refine ⟨by simp [h.truthAssignment_size], fun x hx ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hlt : i < s.variablesCount := by simpa [h.truthAssignment_size] using hi
  have hi' : i < s.truthAssignment.size := h.truthAssignment_size.symm ▸ hlt
  have hget : s.truthAssignment[i]?.getD (-1) = s.truthAssignment.toList[i] := by
    rw [Array.getElem?_eq_getElem hi', Option.getD_some]
    rfl
  rw [← hget]
  exact h.values_valid i hlt

/-- Every `Valid` state has a well-valued `truthAssignment`. -/
theorem Valid.validValuesTruthAssignment {s : FormulaState} (h : s.Valid) :
    validValuesTruthAssignment s.variablesCount s.truthAssignment.toList :=
  h.truth_ok.validValuesTruthAssignment

/-- Every `(v, b)` in the ghost set `assignmentsTrace` corresponds to `v < variablesCount` and
`truthAssignment[v] = boolToInt b`. -/
theorem Valid.truthAssignment_eq_of_mem_trace {s : FormulaState} (h : s.Valid)
    {v : ℕ} {b : Bool} (hmem : (v, b) ∈ s.assignmentsTrace) :
    v < s.variablesCount ∧ s.truthAssignment[v]?.getD (-1) = boolToInt b := by
  by_cases hdl : 0 ≤ s.decisionLevel
  · obtain ⟨i, hi, hp⟩ := h.trace_ok.ghost_subset_trace hdl (v, b) hmem
    have hv_eq : s.traceVariable[i]?.getD 0 = v := congrArg Prod.fst hp
    have hb_eq : s.traceValue[i]?.getD false = b := congrArg Prod.snd hp
    have hv : v < s.variablesCount := hv_eq ▸ h.trace_ok.trace_var_lt hdl i hi
    refine ⟨hv, ?_⟩
    have hne : s.truthAssignment[v]?.getD (-1) ≠ -1 := by
      intro heq
      have hnot := h.truth_ok.unset_notMem_trace v hv heq
      cases b
      · exact hnot.1 hmem
      · exact hnot.2 hmem
    have hmem' := h.truth_ok.assigned_mem_trace v hv hne
    obtain ⟨j, hj, hp'⟩ := h.trace_ok.ghost_subset_trace hdl _ hmem'
    have hj_var : s.traceVariable[j]?.getD 0 = v := congrArg Prod.fst hp'
    have hj_val : s.traceValue[j]?.getD false = decide (s.truthAssignment[v]?.getD (-1) = 1) :=
      congrArg Prod.snd hp'
    have hij : i = j := h.trace_ok.trace_var_nodup hdl i hi j hj (hv_eq.trans hj_var.symm)
    have hb' : b = decide (s.truthAssignment[v]?.getD (-1) = 1) := by
      rw [← hb_eq, hij, hj_val]
    rcases h.truth_ok.values_valid v hv with hval | hval | hval
    · exact absurd hval hne
    · rw [hval] at hb' ⊢; simp [hb']
    · rw [hval] at hb' ⊢; simp [hb']
  · have hneg : s.decisionLevel = -1 := by have := h.trace_ok.dl_bounds; omega
    rw [h.trace_ok.empty_at_neg_one hneg] at hmem
    simp at hmem

/-- Exact equivalence between membership in `assignmentsTrace` and `truthAssignment`. -/
theorem Valid.mem_trace_iff {s : FormulaState} (h : s.Valid) (v : ℕ) (b : Bool) :
    (v, b) ∈ s.assignmentsTrace ↔
      v < s.variablesCount ∧ s.truthAssignment[v]?.getD (-1) = boolToInt b := by
  constructor
  · exact h.truthAssignment_eq_of_mem_trace
  · rintro ⟨hv, heq⟩
    have hne : s.truthAssignment[v]?.getD (-1) ≠ -1 := by
      rw [heq]; exact boolToInt_ne_neg_one b
    have hmem := h.truth_ok.assigned_mem_trace v hv hne
    have hdec : decide (s.truthAssignment[v]?.getD (-1) = 1) = b := by
      rw [heq]; cases b <;> decide
    rwa [hdec] at hmem

/-- Two valid states with equal `variablesCount` and equal ghost `assignmentsTrace` have
identical `truthAssignment` arrays. -/
theorem Valid.truthAssignment_eq_of_assignmentsTrace_eq {s₁ s₂ : FormulaState}
    (h₁ : s₁.Valid) (h₂ : s₂.Valid)
    (hvars : s₁.variablesCount = s₂.variablesCount)
    (htrace : s₁.assignmentsTrace = s₂.assignmentsTrace) :
    s₁.truthAssignment = s₂.truthAssignment := by
  apply Array.ext
  · rw [h₁.truth_ok.truthAssignment_size, h₂.truth_ok.truthAssignment_size, hvars]
  · intro i hi₁ hi₂
    have hi : i < s₁.variablesCount := by rwa [h₁.truth_ok.truthAssignment_size] at hi₁
    have hi' : i < s₂.variablesCount := hvars ▸ hi
    have hg₁ : s₁.truthAssignment[i]?.getD (-1) = s₁.truthAssignment[i] := by
      rw [Array.getElem?_eq_getElem hi₁, Option.getD_some]
    have hg₂ : s₂.truthAssignment[i]?.getD (-1) = s₂.truthAssignment[i] := by
      rw [Array.getElem?_eq_getElem hi₂, Option.getD_some]
    rw [← hg₁, ← hg₂]
    rcases h₁.truth_ok.values_valid i hi with h1 | h1 | h1
    · rw [h1]
      rcases h₂.truth_ok.values_valid i hi' with h2 | h2 | h2
      · exact h2.symm
      · have hm : (i, false) ∈ s₁.assignmentsTrace := by
          rw [htrace]; exact (h₂.mem_trace_iff i false).mpr ⟨hi', h2⟩
        exact absurd hm (h₁.truth_ok.unset_notMem_trace i hi h1).1
      · have hm : (i, true) ∈ s₁.assignmentsTrace := by
          rw [htrace]; exact (h₂.mem_trace_iff i true).mpr ⟨hi', h2⟩
        exact absurd hm (h₁.truth_ok.unset_notMem_trace i hi h1).2
    · have hm : (i, false) ∈ s₂.assignmentsTrace := by
        rw [← htrace]; exact (h₁.mem_trace_iff i false).mpr ⟨hi, h1⟩
      rw [h1, ((h₂.mem_trace_iff i false).mp hm).2]
      rfl
    · have hm : (i, true) ∈ s₂.assignmentsTrace := by
        rw [← htrace]; exact (h₁.mem_trace_iff i true).mpr ⟨hi, h1⟩
      rw [h1, ((h₂.mem_trace_iff i true).mp hm).2]
      rfl

/-- At decision level `≥ 0`, the cardinality of `assignmentsTrace` equals `traceDLEnd[dl]`. -/
theorem Valid.card_assignmentsTrace_eq_traceDLEnd {s : FormulaState}
    (h : s.ValidAssignmentTrace) (hdl : 0 ≤ s.decisionLevel) :
    s.assignmentsTrace.card = s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 := by
  set m := s.traceDLEnd[s.decisionLevel.toNat]?.getD 0
  let f : ℕ → ℕ × Bool := fun i ↦ (s.traceVariable[i]?.getD 0, s.traceValue[i]?.getD false)
  have heq : s.assignmentsTrace = (Finset.range m).image f := by
    ext p
    simp only [Finset.mem_image, Finset.mem_range, f]
    constructor
    · intro hp
      obtain ⟨i, hi, hp'⟩ := h.ghost_subset_trace hdl p hp
      exact ⟨i, hi, hp'⟩
    · rintro ⟨i, hi, rfl⟩
      exact h.trace_subset_ghost hdl i hi
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  exact h.trace_var_nodup hdl i hi j hj (congrArg Prod.fst hij)

/-- Conservation identity: `assignmentsTrace.card + countUnset = variablesCount`. -/
theorem Valid.card_assignmentsTrace_add_countUnset {s : FormulaState} (h : s.Valid) :
    s.assignmentsTrace.card + s.countUnset = s.variablesCount := by
  let assigned : Finset ℕ := (Finset.range s.variablesCount).filter fun i ↦
    s.truthAssignment[i]?.getD (-1) ≠ -1
  let unset : Finset ℕ := (Finset.range s.variablesCount).filter fun i ↦
    s.truthAssignment[i]?.getD (-1) = -1
  have hsum : assigned.card + unset.card = s.variablesCount := by
    have hdisj : Disjoint assigned unset := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [assigned, unset, Finset.mem_filter] at hi₁ hi₂
      exact hi₁.2 hi₂.2
    have hunion : assigned ∪ unset = Finset.range s.variablesCount := by
      ext i
      simp only [assigned, unset, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        by_cases hneg : s.truthAssignment[i]?.getD (-1) = -1
        · exact Or.inr ⟨hi, hneg⟩
        · exact Or.inl ⟨hi, hneg⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hassigned : s.assignmentsTrace.card = assigned.card := by
    have heq : assigned = s.assignmentsTrace.image Prod.fst := by
      ext v
      simp only [assigned, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hv, hne⟩
        exact ⟨(v, decide (s.truthAssignment[v]?.getD (-1) = 1)),
          h.truth_ok.assigned_mem_trace v hv hne, rfl⟩
      · rintro ⟨⟨w, b⟩, hmem, (rfl : w = v)⟩
        obtain ⟨hv, hval⟩ := h.truthAssignment_eq_of_mem_trace hmem
        exact ⟨hv, hval ▸ boolToInt_ne_neg_one b⟩
    rw [heq, Finset.card_image_of_injOn]
    rintro ⟨v₁, b₁⟩ h₁ ⟨v₂, b₂⟩ h₂ (rfl : v₁ = v₂)
    have hv₁ := (h.truthAssignment_eq_of_mem_trace h₁).2
    have hv₂ := (h.truthAssignment_eq_of_mem_trace h₂).2
    rw [boolToInt_injective (hv₁.symm.trans hv₂)]
  have hunset : s.countUnset = unset.card := by
    have hlen : s.truthAssignment.toList.length = s.variablesCount := by
      simp [h.truth_ok.truthAssignment_size]
    have hsetEq :
        unset = ((List.range s.variablesCount).filter
          (fun i ↦ decide (s.truthAssignment.toList[i]?.getD (-1) = -1))).toFinset := by
      ext i
      simp only [unset, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
        List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hi, hval⟩
        have hi' : i < s.truthAssignment.size := h.truth_ok.truthAssignment_size.symm ▸ hi
        have heq : s.truthAssignment.toList[i]?.getD (-1) = s.truthAssignment[i]?.getD (-1) := by
          rw [List.getElem?_eq_getElem (by simpa), Array.getElem?_eq_getElem hi']; rfl
        exact ⟨hi, heq.trans hval⟩
      · rintro ⟨hi, hval⟩
        have hi' : i < s.truthAssignment.size := h.truth_ok.truthAssignment_size.symm ▸ hi
        have heq : s.truthAssignment.toList[i]?.getD (-1) = s.truthAssignment[i]?.getD (-1) := by
          rw [List.getElem?_eq_getElem (by simpa), Array.getElem?_eq_getElem hi']; rfl
        exact ⟨hi, heq.symm.trans hval⟩
    rw [hsetEq, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    change countUnsetVariables s.truthAssignment.toList = _
    rw [countUnsetVariables_eq_length_filter_range, hlen]
  omega

/-- If an unset variable exists at `decisionLevel ≥ 0`, then `traceDLEnd[dl] < variablesCount`. -/
theorem Valid.traceDLEnd_lt_of_unset {s : FormulaState} (h : s.Valid) (hdl : 0 ≤ s.decisionLevel)
    {v : ℕ} (hv : v < s.variablesCount) (hunset : s.truthAssignment[v]?.getD (-1) = -1) :
    s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 < s.variablesCount := by
  have hcard := h.card_assignmentsTrace_add_countUnset
  have hend := Valid.card_assignmentsTrace_eq_traceDLEnd h.trace_ok hdl
  have hpos : 0 < s.countUnset := by
    change 0 < countUnsetVariables s.truthAssignment.toList
    rw [countUnsetVariables_pos_iff]
    have hv' : v < s.truthAssignment.size := h.truth_ok.truthAssignment_size.symm ▸ hv
    have hvList : v < s.truthAssignment.toList.length := by simpa
    have hget : s.truthAssignment.toList[v] = -1 := by
      have : s.truthAssignment[v]?.getD (-1) = s.truthAssignment[v] := by
        rw [Array.getElem?_eq_getElem hv', Option.getD_some]
      exact this.symm.trans hunset
    rw [← hget]
    exact List.getElem_mem hvList
  omega

/-- When every active layer (including the top layer) is nonempty, `dl + 1 ≤ traceDLEnd[dl]`. -/
theorem ValidAssignmentTrace.dl_add_one_le_traceDLEnd {s : FormulaState}
    (h : s.ValidAssignmentTrace) (hdl : 0 ≤ s.decisionLevel)
    (htop : s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
      s.traceDLEnd[s.decisionLevel.toNat]?.getD 0) :
    s.decisionLevel.toNat + 1 ≤ s.traceDLEnd[s.decisionLevel.toNat]?.getD 0 := by
  have haux : ∀ k ≤ s.decisionLevel.toNat, k ≤ s.traceDLStart[k]?.getD 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have hk' : k < s.decisionLevel.toNat := by omega
      have h1 := ih (by omega)
      have h2 := h.lower_layer_lt hdl k hk'
      have h3 := h.layer_contiguous hdl k hk'
      omega
  have hlast := haux s.decisionLevel.toNat le_rfl
  omega

/-- If at least one variable is unset and any active top layer is nonempty, then
`decisionLevel < variablesCount - 1`, satisfying `increaseDecisionLevel`'s precondition. -/
theorem Valid.decisionLevel_lt_sub_one_of_countUnset_pos {s : FormulaState} (h : s.Valid)
    (htop : 0 ≤ s.decisionLevel →
      s.traceDLStart[s.decisionLevel.toNat]?.getD 0 <
      s.traceDLEnd[s.decisionLevel.toNat]?.getD 0)
    (hpos : 0 < s.countUnset) :
    s.decisionLevel < (s.variablesCount : ℤ) - 1 := by
  have hsum := h.card_assignmentsTrace_add_countUnset
  by_cases hdl : 0 ≤ s.decisionLevel
  · have hle := h.trace_ok.dl_add_one_le_traceDLEnd hdl (htop hdl)
    have hend := Valid.card_assignmentsTrace_eq_traceDLEnd h.trace_ok hdl
    omega
  · have hneg : s.decisionLevel = -1 := by have := h.trace_ok.dl_bounds; omega
    omega

/-! ### Initial state construction -/

/-- Initial valid state for `n` variables and `clauses` (Section 3.1, lines 485–486 & 528). -/
@[expose] def init (n : ℕ) (clauses : List (List ℤ)) : FormulaState where
  variablesCount := n
  clauses := clauses
  decisionLevel := -1
  traceVariable := Array.replicate n 0
  traceValue := Array.replicate n false
  traceDLStart := Array.replicate n 0
  traceDLEnd := Array.replicate n 0
  assignmentsTrace := ∅
  truthAssignment := Array.replicate n (-1)
  trueLiteralsCount := Array.replicate clauses.length 0
  falseLiteralsCount := Array.replicate clauses.length 0
  positiveLiteralsToClauses := Array.ofFn fun (v : Fin n) ↦
    (List.range clauses.length).filter fun i ↦
      decide (((v : ℤ) + 1) ∈ clauses[i]?.getD [])
  negativeLiteralsToClauses := Array.ofFn fun (v : Fin n) ↦
    (List.range clauses.length).filter fun i ↦
      decide ((-((v : ℤ) + 1)) ∈ clauses[i]?.getD [])

/-- The initial state starts at `decisionLevel = -1`. -/
theorem init_decisionLevel (n : ℕ) (clauses : List (List ℤ)) :
    (init n clauses).decisionLevel = -1 := rfl

/-- The initial state records `variablesCount = n`. -/
theorem init_variablesCount (n : ℕ) (clauses : List (List ℤ)) :
    (init n clauses).variablesCount = n := rfl

/-- The initial state stores `clauses`. -/
theorem init_clauses (n : ℕ) (clauses : List (List ℤ)) :
    (init n clauses).clauses = clauses := rfl

/-- The initial state's truth assignment is `List.replicate n (-1)`. -/
theorem init_truthAssignment_toList (n : ℕ) (clauses : List (List ℤ)) :
    (init n clauses).truthAssignment.toList = List.replicate n (-1) := by
  simp [init]

/-- `FormulaState.init n clauses` satisfies the full class invariant `Valid` whenever all literals
in `clauses` are valid for `n` variables. -/
theorem init_valid {n : ℕ} {clauses : List (List ℤ)}
    (hclauses : ∀ c ∈ clauses, ∀ ℓ ∈ c, validLiteral n ℓ) :
    (init n clauses).Valid := by
  have hrep : (Array.replicate n (-1 : ℤ)).toList = List.replicate n (-1) := by
    simp
  refine ⟨hclauses, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨by simp [init], by simp only [init]; omega⟩, by simp [init], by simp [init],
      by simp [init], by simp [init], fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · intro h; simp [init] at h
  · refine ⟨by simp [init], ?_, ?_, ?_⟩
    · intro i hi
      simp only [init] at hi ⊢
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_replicate]
      exact Or.inl rfl
    · intro i hi hne
      simp only [init] at hi hne
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_replicate] at hne
      exact absurd rfl hne
    · intro i _ _
      simp [init]
  · refine ⟨by simp [init], by simp [init], ?_, ?_⟩
    · intro i hi
      simp only [init] at hi ⊢
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_replicate, hrep]
      exact (countTrueLiterals_replicate_neg_one n clauses[i]).symm
    · intro i hi
      simp only [init] at hi ⊢
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_replicate, hrep]
      exact (countFalseLiterals_replicate_neg_one n clauses[i]).symm
  · refine ⟨by simp [init], by simp [init], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [init] at hv ⊢
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_ofFn]
      exact List.pairwise_lt_range.filter _
    · intro v hv cIdx hcIdx
      simp only [init] at hv hcIdx ⊢
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_ofFn,
        List.mem_filter, List.mem_range, decide_eq_true_eq] at hcIdx
      refine ⟨hcIdx.1, ?_⟩
      simpa [List.getElem?_eq_getElem hcIdx.1] using hcIdx.2
    · intro v hv cIdx hc hnot
      simp only [init] at hv hc hnot ⊢
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_ofFn,
        List.mem_filter, List.mem_range, decide_eq_true_eq, not_and] at hnot
      have := hnot hc
      simpa [List.getElem?_eq_getElem hc] using this
    · intro v hv
      simp only [init] at hv ⊢
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_ofFn]
      exact List.pairwise_lt_range.filter _
    · intro v hv cIdx hcIdx
      simp only [init] at hv hcIdx ⊢
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_ofFn,
        List.mem_filter, List.mem_range, decide_eq_true_eq] at hcIdx
      refine ⟨hcIdx.1, ?_⟩
      simpa [List.getElem?_eq_getElem hcIdx.1] using hcIdx.2
    · intro v hv cIdx hc hnot
      simp only [init] at hv hc hnot ⊢
      rw [Array.getElem?_eq_getElem (by simpa), Option.getD_some, Array.getElem_ofFn,
        List.mem_filter, List.mem_range, decide_eq_true_eq, not_and] at hnot
      have := hnot hc
      simpa [List.getElem?_eq_getElem hc] using this

/-! ### Fast query predicates (`hasEmptyClause`, `isEmpty`, `findUnitLiteral?`) and Figure 3 -/

/-- Whether the formula has a falsified ("empty") clause (`falseLiteralsCount[i] == |clauses[i]|`),
matching `hasEmptyClause()` (Figure 3, line 850 & line 887). -/
@[expose] def hasEmptyClause (s : FormulaState) : Bool :=
  (List.range s.clauses.length).any fun i ↦
    decide (s.falseLiteralsCount[i]?.getD 0 = (s.clauses[i]?.getD []).length)

/-- Whether all clauses are satisfied (`∀ i, trueLiteralsCount[i] > 0`), matching `isEmpty()`
(Figure 3, line 859 & line 894). -/
@[expose] def isEmpty (s : FormulaState) : Bool :=
  (List.range s.clauses.length).all fun i ↦
    decide (0 < s.trueLiteralsCount[i]?.getD 0)

/-- Find the unset literal of the first unit clause (`trueLiteralsCount[i] = 0` and
`falseLiteralsCount[i] + 1 = |clauses[i]|`), if any. -/
@[expose] def findUnitLiteral? (s : FormulaState) : Option ℤ :=
  (List.range s.clauses.length).findSome? fun i ↦
    if s.trueLiteralsCount[i]?.getD 0 == 0 &&
        s.falseLiteralsCount[i]?.getD 0 + 1 == (s.clauses[i]?.getD []).length then
      (s.clauses[i]?.getD []).find? fun ℓ ↦ decide (s.litVal ℓ = -1)
    else
      none

/-- Characterization of `hasEmptyClause = true` as existence of a fully falsified clause. -/
theorem hasEmptyClause_eq_true_iff (s : FormulaState) :
    s.hasEmptyClause = true ↔
      ∃ (i : ℕ) (hi : i < s.clauses.length),
        s.falseLiteralsCount[i]?.getD 0 = s.clauses[i].length := by
  simp only [hasEmptyClause, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, heq⟩
    exact ⟨i, hi, by simpa [List.getElem?_eq_getElem hi] using heq⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨i, hi, by simpa [List.getElem?_eq_getElem hi] using heq⟩

/-- Characterization of `hasEmptyClause = false` as no clause having all literals false. -/
theorem hasEmptyClause_eq_false_iff (s : FormulaState) :
    s.hasEmptyClause = false ↔
      ∀ i, (hi : i < s.clauses.length) →
        s.falseLiteralsCount[i]?.getD 0 ≠ s.clauses[i].length := by
  rw [Bool.eq_false_iff, ne_eq, hasEmptyClause_eq_true_iff]
  push Not
  rfl

/-- Characterization of `isEmpty = true` as every clause having at least one true literal. -/
theorem isEmpty_eq_true_iff (s : FormulaState) :
    s.isEmpty = true ↔
      ∀ i, (hi : i < s.clauses.length) → 0 < s.trueLiteralsCount[i]?.getD 0 := by
  simp only [isEmpty, List.all_eq_true, List.mem_range, decide_eq_true_eq]

/-- Characterization of `isEmpty = false` as existence of a clause with zero true literals. -/
theorem isEmpty_eq_false_iff (s : FormulaState) :
    s.isEmpty = false ↔
      ∃ (i : ℕ), i < s.clauses.length ∧ s.trueLiteralsCount[i]?.getD 0 = 0 := by
  rw [Bool.eq_false_iff, ne_eq, isEmpty_eq_true_iff]
  push Not
  constructor
  · rintro ⟨i, hi, hle⟩; exact ⟨i, hi, Nat.eq_zero_of_le_zero hle⟩
  · rintro ⟨i, hi, heq⟩; exact ⟨i, hi, by omega⟩

/-- Flowchart assertion `propunsat` (Figure 3, `main.tex` line 887): if a clause has all its
literals false, no extension of `truthAssignment` can satisfy the formula. -/
theorem not_isSatisfiableExtend_of_hasEmptyClause {s : FormulaState} (h : s.Valid)
    (hemp : s.hasEmptyClause = true) :
    ¬ isSatisfiableExtend s.clauses s.truthAssignment.toList := by
  obtain ⟨i, hi, hcnt⟩ := (hasEmptyClause_eq_true_iff s).mp hemp
  rw [h.counts_ok.falseCount_eq i hi, countFalseLiterals_eq_length_iff] at hcnt
  rw [isSatisfiableExtend_iff]
  rintro ⟨σ, hext, hsat⟩
  have hcMem : s.clauses[i] ∈ s.clauses := List.getElem_mem hi
  have hcSat : (toClause s.clauses[i]).eval σ = true :=
    (CNF.eval_eq_true_iff σ (toCNF s.clauses)).mp hsat _ (List.mem_map.mpr ⟨_, hcMem, rfl⟩)
  obtain ⟨lit, hlit, heval⟩ := (Clause.eval_eq_true_iff σ (toClause s.clauses[i])).mp hcSat
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hlit
  have hfalse := literal_eval_of_extends_false h.validValuesTruthAssignment hext
    (h.clauses_ok _ hcMem ℓ hℓ) (hcnt ℓ hℓ)
  have htrue : Literal.eval σ (toLiteral ℓ) = true :=
    (Literal.eval_eq_true_iff σ (toLiteral ℓ)).mpr heval
  rw [htrue] at hfalse
  cases hfalse

/-- Flowchart assertion `prop1` (Figure 3, `main.tex` line 890): if `hasEmptyClause = false`,
every clause has strictly fewer false literals than its length. -/
theorem falseLiteralsCount_lt_length_of_not_hasEmptyClause {s : FormulaState} (h : s.Valid)
    (hno : s.hasEmptyClause = false) {i : ℕ} (hi : i < s.clauses.length) :
    s.falseLiteralsCount[i]?.getD 0 < s.clauses[i].length := by
  have hne := (hasEmptyClause_eq_false_iff s).mp hno i hi
  have hle : s.falseLiteralsCount[i]?.getD 0 ≤ s.clauses[i].length := by
    rw [h.counts_ok.falseCount_eq i hi]
    exact countFalseLiterals_le_length _ _
  omega

/-- Flowchart assertion `propfstsat` (Figure 3, `main.tex` line 894): if every clause has at least
one true literal, then `completeAssignment` satisfies the formula (and hence `isSatisfiableExtend`
holds). -/
theorem eval_completeAssignment_of_isEmpty {s : FormulaState} (h : s.Valid)
    (hsat : s.isEmpty = true) :
    (toCNF s.clauses).eval (completeAssignment s.truthAssignment.toList) = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
  have hpos := (isEmpty_eq_true_iff s).mp hsat i hi
  rw [h.counts_ok.trueCount_eq i hi, countTrueLiterals_pos_iff] at hpos
  obtain ⟨ℓ, hℓ, h1⟩ := hpos
  rw [Clause.eval_eq_true_iff]
  refine ⟨toLiteral ℓ, List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩, ?_⟩
  exact (Literal.eval_eq_true_iff _ _).mp <|
    literal_eval_of_extends_true h.validValuesTruthAssignment
      (extends_completeAssignment s.truthAssignment.toList)
      (h.clauses_ok _ (List.getElem_mem hi) ℓ hℓ) h1

/-- If `s.isEmpty = true`, then `s.truthAssignment` extends to a satisfying assignment. -/
theorem isSatisfiableExtend_of_isEmpty {s : FormulaState} (h : s.Valid)
    (hsat : s.isEmpty = true) :
    isSatisfiableExtend s.clauses s.truthAssignment.toList :=
  (isSatisfiableExtend_iff _ _).mpr
    ⟨completeAssignment s.truthAssignment.toList,
      extends_completeAssignment s.truthAssignment.toList,
      eval_completeAssignment_of_isEmpty h hsat⟩

/-- Flowchart assertion `prop2` (Figure 3, `main.tex` line 897): if the formula has neither an
empty clause nor all clauses satisfied, then some clause contains an unset literal. -/
theorem exists_unset_literal_of_not_hasEmptyClause_of_not_isEmpty {s : FormulaState} (h : s.Valid)
    (hno : s.hasEmptyClause = false) (hne : s.isEmpty = false) :
    ∃ (i : ℕ) (hi : i < s.clauses.length), s.trueLiteralsCount[i]?.getD 0 = 0 ∧
      ∃ ℓ ∈ s.clauses[i], validLiteral s.variablesCount ℓ ∧ s.litVal ℓ = -1 := by
  obtain ⟨i, hi, hzero⟩ := (isEmpty_eq_false_iff s).mp hne
  have hlt := falseLiteralsCount_lt_length_of_not_hasEmptyClause h hno hi
  have hsum := countTrue_add_countFalse_add_countUnset h.validValuesTruthAssignment s.clauses[i]
  rw [← h.counts_ok.trueCount_eq i hi, ← h.counts_ok.falseCount_eq i hi, hzero] at hsum
  have hunset_pos : 0 < countUnsetLiterals s.truthAssignment.toList s.clauses[i] := by omega
  obtain ⟨ℓ, hℓ, hval⟩ := (countUnsetLiterals_pos_iff _ _).mp hunset_pos
  exact ⟨i, hi, hzero, ℓ, hℓ, h.clauses_ok _ (List.getElem_mem hi) ℓ hℓ, hval⟩

/-- If `s.Valid`, `hasEmptyClause = false`, and `isEmpty = false`, then `countUnset > 0`. -/
theorem countUnset_pos_of_not_hasEmptyClause_of_not_isEmpty {s : FormulaState} (h : s.Valid)
    (hno : s.hasEmptyClause = false) (hne : s.isEmpty = false) :
    0 < s.countUnset := by
  obtain ⟨_, _, _, ℓ, _, hℓ, hval⟩ :=
    exists_unset_literal_of_not_hasEmptyClause_of_not_isEmpty h hno hne
  have hlt : litVar ℓ < s.truthAssignment.toList.length := by
    rw [Array.length_toList, h.truth_ok.truthAssignment_size]
    exact litVar_lt_of_validLiteral hℓ
  have hneg : s.truthAssignment.toList[litVar ℓ] = -1 := by
    have hget : s.truthAssignment.toList[litVar ℓ]?.getD (-1) =
        s.truthAssignment.toList[litVar ℓ] := by
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [← hget]
    exact (getLiteralValue_eq_neg_one_iff h.validValuesTruthAssignment hℓ).mp hval
  change 0 < countUnsetVariables s.truthAssignment.toList
  rw [countUnsetVariables_pos_iff]
  exact hneg ▸ List.getElem_mem hlt

/-- Specification of `findUnitLiteral?`: when it returns `some ℓ`, `ℓ` is a valid unset literal
forced by a unit clause, so setting `ℓ` to `true` preserves `isSatisfiableExtend`. -/
theorem findUnitLiteral?_some_spec {s : FormulaState} (h : s.Valid) {ℓ : ℤ}
    (hfind : s.findUnitLiteral? = some ℓ) :
    validLiteral s.variablesCount ℓ ∧
    s.litVal ℓ = -1 ∧
    (isSatisfiableExtend s.clauses s.truthAssignment.toList ↔
      isSatisfiableExtend s.clauses
        (s.truthAssignment.toList.set (convertLVtoVI ℓ true).1 (convertLVtoVI ℓ true).2)) := by
  rw [findUnitLiteral?, List.findSome?_eq_some_iff] at hfind
  obtain ⟨l₁, i, l₂, hrange, hcond, -⟩ := hfind
  have hi : i < s.clauses.length := by
    have hmem : i ∈ List.range s.clauses.length := by rw [hrange]; simp
    exact List.mem_range.mp hmem
  split_ifs at hcond with hunit
  simp only [Bool.and_eq_true, beq_iff_eq] at hunit
  obtain ⟨htrue0, hfalse1⟩ := hunit
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at hfalse1 hcond
  have hℓc : ℓ ∈ s.clauses[i] := List.mem_of_find?_eq_some hcond
  have hℓval : s.litVal ℓ = -1 := by
    have h1 := List.find?_some hcond
    simpa using h1
  have hcMem : s.clauses[i] ∈ s.clauses := List.getElem_mem hi
  have hcValid : ∀ x ∈ s.clauses[i], validLiteral s.variablesCount x := h.clauses_ok _ hcMem
  have hℓ : validLiteral s.variablesCount ℓ := hcValid ℓ hℓc
  have hsum := countTrue_add_countFalse_add_countUnset h.validValuesTruthAssignment s.clauses[i]
  rw [← h.counts_ok.trueCount_eq i hi, ← h.counts_ok.falseCount_eq i hi, htrue0] at hsum
  have hunset1 : countUnsetLiterals s.truthAssignment.toList s.clauses[i] = 1 := by omega
  have hother : ∀ x ∈ s.clauses[i], x ≠ ℓ →
      getLiteralValue s.truthAssignment.toList x = 0 := by
    intro x hxc hne
    rcases getLiteralValue_mem_values h.validValuesTruthAssignment x with hxm | hx0 | hx1
    · exfalso
      have hcount_ge : 2 ≤ countUnsetLiterals s.truthAssignment.toList s.clauses[i] :=
        two_le_countUnsetLiterals_of_mem_ne hxc hℓc hne hxm hℓval
      omega
    · exact hx0
    · exfalso
      have hpos : 0 < countTrueLiterals s.truthAssignment.toList s.clauses[i] :=
        (countTrueLiterals_pos_iff _ _).mpr ⟨x, hxc, hx1⟩
      rw [← h.counts_ok.trueCount_eq i hi, htrue0] at hpos
      omega
  exact ⟨hℓ, hℓval, isSatisfiableExtend_unit_iff h.validValuesTruthAssignment hcMem hcValid
    hℓc hℓval hother⟩

end FormulaState

end Papers.arxiv_2007_10842
