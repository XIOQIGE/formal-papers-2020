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
# Branching Heuristics and MOMS Literal Selection (`arXiv:2007.10842`, Sections 1–3)

This module formalizes the branching-literal selection interface (`IsValidLiteralSelector`,
corresponding to `chooseLiteral()` and assertion `prop3` in Figure 3 of `main.tex`, lines
868 and 900) and provides two verified concrete heuristics:

1. `chooseLiteralFirst`: selects the first unset literal in the first unsatisfied clause,
   reproducing the step-by-step walkthrough of Example 1 (`main.tex` lines 363–375) and
   Figure 1 (`fig:stackpresentation`, lines 393–417).
2. `chooseLiteralMOMS`: implements the MOMS (Maximum Occurrences in clauses of Minimum Size)
   variable-ordering heuristic of Hooker and Vinay (1995), cited in Section 1 (`main.tex`
   lines 227–228 and 286), and proves both soundness (`IsValidLiteralSelector`) and score
   optimality among unset literals in minimum-size unsatisfied clauses.

## Main definitions

* `Papers.arxiv_2007_10842.IsValidLiteralSelector`
* `Papers.arxiv_2007_10842.chooseLiteralFirst`
* `Papers.arxiv_2007_10842.chooseLiteralMOMS`

## Main results

* `Papers.arxiv_2007_10842.isValidLiteralSelector_chooseLiteralFirst`
* `Papers.arxiv_2007_10842.isValidLiteralSelector_chooseLiteralMOMS`
* `Papers.arxiv_2007_10842.chooseLiteralMOMS_score_ge`
-/

public section

namespace Papers.arxiv_2007_10842

open FormulaState

/-- Specification of a sound branching heuristic (`chooseLiteral()` in Figure 3, `main.tex`
line 868 & assertion `prop3`, line 900): whenever a valid state has no empty clause and is not
yet satisfied, the selected literal is valid and currently unset (`getLiteralValue = -1`). -/
def IsValidLiteralSelector (chooseLit : FormulaState → ℤ) : Prop :=
  ∀ s : FormulaState, s.Valid → s.hasEmptyClause = false → s.isEmpty = false →
    validLiteral s.variablesCount (chooseLit s) ∧ s.litVal (chooseLit s) = -1

/-- Apply a sound branching literal selector on a valid non-conflicting unsatisfied state. -/
theorem IsValidLiteralSelector.apply {chooseLit : FormulaState → ℤ}
    (h : IsValidLiteralSelector chooseLit) {s : FormulaState}
    (hvalid : s.Valid) (hno : s.hasEmptyClause = false) (hne : s.isEmpty = false) :
    validLiteral s.variablesCount (chooseLit s) ∧ s.litVal (chooseLit s) = -1 :=
  h s hvalid hno hne

/-! ### 1. First-unset-literal heuristic (Example 1 & Figure 1 walkthrough) -/

/-- Return the first unset literal in the first unsatisfied clause, or `0` if none exists. -/
@[expose] def chooseLiteralFirst (s : FormulaState) : ℤ :=
  ((List.range s.clauses.length).findSome? fun i ↦
    if s.trueLiteralsCount[i]?.getD 0 == 0 then
      (s.clauses[i]?.getD []).find? fun ℓ ↦ decide (s.litVal ℓ = -1)
    else
      none).getD 0

/-- `chooseLiteralFirst` satisfies `IsValidLiteralSelector`. -/
theorem isValidLiteralSelector_chooseLiteralFirst :
    IsValidLiteralSelector chooseLiteralFirst := by
  intro s hvalid hno hne
  obtain ⟨i₀, hi₀, hzero₀, ℓ₀, hℓ₀c, _, hℓ₀val⟩ :=
    exists_unset_literal_of_not_hasEmptyClause_of_not_isEmpty hvalid hno hne
  let f : ℕ → Option ℤ := fun i ↦
    if s.trueLiteralsCount[i]?.getD 0 == 0 then
      (s.clauses[i]?.getD []).find? fun ℓ ↦ decide (s.litVal ℓ = -1)
    else
      none
  have hsome_ex : ∃ ℓ, (List.range s.clauses.length).findSome? f = some ℓ := by
    have hfi₀_ne : f i₀ ≠ none := by
      simp only [f, hzero₀, beq_self_eq_true, ↓reduceIte,
        List.getElem?_eq_getElem hi₀, Option.getD_some]
      intro hnone
      have hbad := List.find?_eq_none.mp hnone ℓ₀ hℓ₀c
      simp [hℓ₀val] at hbad
    cases hres : (List.range s.clauses.length).findSome? f with
    | none =>
      have hnone := List.findSome?_eq_none_iff.mp hres i₀ (List.mem_range.mpr hi₀)
      exact absurd hnone hfi₀_ne
    | some ℓ => exact ⟨ℓ, rfl⟩
  obtain ⟨ℓ, hℓ⟩ := hsome_ex
  have hchoose : chooseLiteralFirst s = ℓ := by
    change ((List.range s.clauses.length).findSome? f).getD 0 = ℓ
    rw [hℓ, Option.getD_some]
  rw [hchoose]
  rw [List.findSome?_eq_some_iff] at hℓ
  obtain ⟨l₁, i, l₂, hrange, hcond, -⟩ := hℓ
  have hi : i < s.clauses.length := List.mem_range.mp (by rw [hrange]; simp)
  dsimp only [f] at hcond
  split_ifs at hcond with hzero
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at hcond
  have hmem : ℓ ∈ s.clauses[i] := List.mem_of_find?_eq_some hcond
  have hval : s.litVal ℓ = -1 := by
    have h1 := List.find?_some hcond
    simpa using h1
  exact ⟨hvalid.clauses_ok.mem (List.getElem_mem hi) hmem, hval⟩

/-! ### 2. MOMS variable/literal ordering heuristic (Section 1, Hooker–Vinay 1995) -/

/-- Remaining open (non-false) size of clause `i` in state `s`. -/
@[expose] def clauseOpenSize (s : FormulaState) (i : ℕ) : ℕ :=
  (s.clauses[i]?.getD []).length - s.falseLiteralsCount[i]?.getD 0

/-- Indices of all currently unsatisfied clauses (`trueLiteralsCount[i] = 0`). -/
@[expose] def unsatClauseIndices (s : FormulaState) : List ℕ :=
  (List.range s.clauses.length).filter fun i ↦ decide (s.trueLiteralsCount[i]?.getD 0 = 0)

/-- Minimum value of a function `g : ℕ → ℕ` over a list (returning `0` on `[]`). -/
@[expose] def listMinBy (g : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.foldl (fun acc y ↦ min acc (g y)) (g x)

private theorem foldl_min_le_init (g : ℕ → ℕ) (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun acc y ↦ min acc (g y)) init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (Nat.min_le_left _ _)

private theorem foldl_min_le_mem (g : ℕ → ℕ) (xs : List ℕ) (init : ℕ) {z : ℕ} (hz : z ∈ xs) :
    xs.foldl (fun acc y ↦ min acc (g y)) init ≤ g z := by
  induction xs generalizing init with
  | nil => simp at hz
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact (foldl_min_le_init g ys _).trans (Nat.min_le_right _ _)
    · exact ih _ hz'

private theorem exists_eq_foldl_min (g : ℕ → ℕ) (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun acc y ↦ min acc (g y)) init = init ∨
      ∃ z ∈ xs, xs.foldl (fun acc y ↦ min acc (g y)) init = g z := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (min init (g y)) with heq | ⟨z, hz, heq⟩
    · by_cases hle : init ≤ g y
      · exact Or.inl (heq.trans (Nat.min_eq_left hle))
      · exact Or.inr ⟨y, List.mem_cons_self, heq.trans (Nat.min_eq_right (Nat.le_of_not_le hle))⟩
    · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, heq⟩

/-- `listMinBy g l` is attained by some element of every nonempty list `l`. -/
theorem exists_mem_eq_listMinBy (g : ℕ → ℕ) {l : List ℕ} (hl : l ≠ []) :
    ∃ z ∈ l, g z = listMinBy g l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rcases exists_eq_foldl_min g xs (g x) with heq | ⟨z, hz, heq⟩
    · exact ⟨x, List.mem_cons_self, heq.symm⟩
    · exact ⟨z, List.mem_cons_of_mem _ hz, heq.symm⟩

/-- `listMinBy g l` is a lower bound on `g z` for every `z ∈ l`. -/
theorem listMinBy_le_of_mem (g : ℕ → ℕ) {l : List ℕ} {z : ℕ} (hz : z ∈ l) :
    listMinBy g l ≤ g z := by
  cases l with
  | nil => simp at hz
  | cons x xs =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact foldl_min_le_init g xs (g z)
    · exact foldl_min_le_mem g xs (g x) hz'

/-- Unsatisfied clauses achieving the minimum open clause size in state `s`. -/
@[expose] def minSizeUnsatClauses (s : FormulaState) : List ℕ :=
  let unsat := unsatClauseIndices s
  let m := listMinBy (clauseOpenSize s) unsat
  unsat.filter fun i ↦ decide (clauseOpenSize s i = m)

/-- All unset literal occurrences appearing in minimum-size unsatisfied clauses. -/
@[expose] def momsCandidateLiterals (s : FormulaState) : List ℤ :=
  ((minSizeUnsatClauses s).flatMap fun i ↦ s.clauses[i]?.getD []).filter
    fun ℓ ↦ decide (s.litVal ℓ = -1)

/-- Hooker–Vinay MOMS score for literal `ℓ` with respect to candidate occurrence list `cands`:
`2 * (f(ℓ) + f(-ℓ)) + f(ℓ) * f(-ℓ)` (prioritizing total occurrences in minimum-size clauses
plus balanced positive/negative occurrences), scaled to break ties in favor of higher `f(ℓ)`. -/
@[expose] def momsScore (cands : List ℤ) (ℓ : ℤ) : ℕ :=
  let fPos := cands.count ℓ
  let fNeg := cands.count (-ℓ)
  ((fPos + fNeg) * 2 + fPos * fNeg) * (cands.length + 1) + fPos

/-- Pick an element of a nonempty list maximizing `score : ℤ → ℕ` (returning `0` on `[]`). -/
@[expose] def argmaxByScore (score : ℤ → ℕ) : List ℤ → ℤ
  | [] => 0
  | x :: xs =>
    xs.foldl (fun best y ↦ if score best < score y then y else best) x

private theorem foldl_argmax_mem (score : ℤ → ℕ) (xs : List ℤ) (init : ℤ) :
    xs.foldl (fun best y ↦ if score best < score y then y else best) init = init ∨
      xs.foldl (fun best y ↦ if score best < score y then y else best) init ∈ xs := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (if score init < score y then y else init) with heq | hmem
    · by_cases hlt : score init < score y
      · have hval :
            ys.foldl (fun best y ↦ if score best < score y then y else best)
              (if score init < score y then y else init) = y := by
          simpa [hlt] using heq
        exact Or.inr (by rw [hval]; exact List.mem_cons_self)
      · have hval :
            ys.foldl (fun best y ↦ if score best < score y then y else best)
              (if score init < score y then y else init) = init := by
          simpa [hlt] using heq
        exact Or.inl hval
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

private theorem score_le_foldl_argmax_init (score : ℤ → ℕ) (xs : List ℤ) (init : ℤ) :
    score init ≤
      score (xs.foldl (fun best y ↦ if score best < score y then y else best) init) := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hstep : score init ≤ score (if score init < score y then y else init) := by
      split_ifs with h <;> omega
    exact hstep.trans (ih _)

private theorem score_le_foldl_argmax_mem (score : ℤ → ℕ) (xs : List ℤ) (init : ℤ)
    {z : ℤ} (hz : z ∈ xs) :
    score z ≤
      score (xs.foldl (fun best y ↦ if score best < score y then y else best) init) := by
  induction xs generalizing init with
  | nil => simp at hz
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hz with rfl | hz'
    · have hstep : score z ≤ score (if score init < score z then z else init) := by
        split_ifs with h <;> omega
      exact hstep.trans (score_le_foldl_argmax_init score ys _)
    · exact ih _ hz'

/-- `argmaxByScore score l` belongs to `l` whenever `l` is nonempty. -/
theorem argmaxByScore_mem (score : ℤ → ℕ) {l : List ℤ} (hl : l ≠ []) :
    argmaxByScore score l ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    simp only [argmaxByScore]
    rcases foldl_argmax_mem score xs x with heq | hmem
    · rw [heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hmem

/-- `argmaxByScore score l` maximizes `score` over all elements of `l`. -/
theorem le_score_argmaxByScore (score : ℤ → ℕ) {l : List ℤ} {z : ℤ} (hz : z ∈ l) :
    score z ≤ score (argmaxByScore score l) := by
  cases l with
  | nil => simp at hz
  | cons x xs =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact score_le_foldl_argmax_init score xs z
    · exact score_le_foldl_argmax_mem score xs x hz'

/-- MOMS variable/literal ordering heuristic (Hooker–Vinay 1995; Section 1, `main.tex`
lines 227–228 and 286): picks an unset literal from the minimum-size unsatisfied clauses
maximizing `momsScore`. -/
@[expose] def chooseLiteralMOMS (s : FormulaState) : ℤ :=
  let cands := momsCandidateLiterals s
  argmaxByScore (momsScore cands) cands

/-- When `s.Valid`, `s.hasEmptyClause = false`, and `s.isEmpty = false`, the MOMS candidate
literal list is nonempty. -/
theorem momsCandidateLiterals_ne_nil {s : FormulaState} (hvalid : s.Valid)
    (hno : s.hasEmptyClause = false) (hne : s.isEmpty = false) :
    momsCandidateLiterals s ≠ [] := by
  obtain ⟨i₀, hi₀, hzero₀⟩ := (isEmpty_eq_false_iff s).mp hne
  have hunsat_ne : unsatClauseIndices s ≠ [] := by
    intro hemp
    have hmem : i₀ ∈ unsatClauseIndices s := by
      simp [unsatClauseIndices, hi₀, hzero₀]
    rw [hemp] at hmem
    simp at hmem
  obtain ⟨i, hi_unsat, hi_min⟩ := exists_mem_eq_listMinBy (clauseOpenSize s) hunsat_ne
  have hi_mem : i ∈ minSizeUnsatClauses s := by
    simp only [minSizeUnsatClauses, List.mem_filter, decide_eq_true_eq]
    exact ⟨hi_unsat, hi_min⟩
  simp only [unsatClauseIndices, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi_unsat
  obtain ⟨hi_lt, hzero_i⟩ := hi_unsat
  have hlt_false := falseLiteralsCount_lt_length_of_not_hasEmptyClause hvalid hno hi_lt
  have hsum :=
    countTrue_add_countFalse_add_countUnset hvalid.validValuesTruthAssignment s.clauses[i]
  rw [← hvalid.counts_ok.trueCount_eq i hi_lt, ← hvalid.counts_ok.falseCount_eq i hi_lt,
    hzero_i] at hsum
  have hunset_pos : 0 < countUnsetLiterals s.truthAssignment.toList s.clauses[i] := by omega
  obtain ⟨ℓ, hℓc, hℓval⟩ := (countUnsetLiterals_pos_iff _ _).mp hunset_pos
  intro hemp
  have hmem_cand : ℓ ∈ momsCandidateLiterals s := by
    simp only [momsCandidateLiterals, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
    refine ⟨⟨i, hi_mem, ?_⟩, hℓval⟩
    simpa [List.getElem?_eq_getElem hi_lt] using hℓc
  rw [hemp] at hmem_cand
  simp at hmem_cand

/-- `chooseLiteralMOMS` satisfies `IsValidLiteralSelector`: it always returns a valid unset
literal whenever a valid state has no empty clause and is not yet satisfied. -/
theorem isValidLiteralSelector_chooseLiteralMOMS :
    IsValidLiteralSelector chooseLiteralMOMS := by
  intro s hvalid hno hne
  have hcands_ne := momsCandidateLiterals_ne_nil hvalid hno hne
  have hmem : chooseLiteralMOMS s ∈ momsCandidateLiterals s :=
    argmaxByScore_mem (momsScore (momsCandidateLiterals s)) hcands_ne
  simp only [momsCandidateLiterals, List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at hmem
  obtain ⟨⟨i, hi_min, hℓ_getD⟩, hℓval⟩ := hmem
  simp only [minSizeUnsatClauses, unsatClauseIndices, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hi_min
  have hi_lt : i < s.clauses.length := hi_min.1.1
  rw [List.getElem?_eq_getElem hi_lt, Option.getD_some] at hℓ_getD
  exact ⟨hvalid.clauses_ok.mem (List.getElem_mem hi_lt) hℓ_getD, hℓval⟩

/-- Score optimality of `chooseLiteralMOMS`: the selected literal achieves the maximum MOMS
score over all unset literals occurring in minimum-size unsatisfied clauses. -/
theorem chooseLiteralMOMS_score_ge {s : FormulaState} {ℓ : ℤ}
    (hℓ : ℓ ∈ momsCandidateLiterals s) :
    momsScore (momsCandidateLiterals s) ℓ ≤
      momsScore (momsCandidateLiterals s) (chooseLiteralMOMS s) :=
  le_score_argmaxByScore (momsScore (momsCandidateLiterals s)) hℓ

end Papers.arxiv_2007_10842
