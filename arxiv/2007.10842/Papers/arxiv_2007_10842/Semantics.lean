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

public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Tactic.NormNum

/-!
# DIMACS CNF Semantics and Partial Truth Assignments (`arXiv:2007.10842`, Sections 2 & 3.1)

This module formalizes the propositional literal representation, partial truth-assignment
semantics, clause literal-count specification functions, and assignment-extension satisfiability
(`isSatisfiableExtend`) from Sections 2 and 3.1–3.3 of Andrici and Ciobâcă,
*Who Verifies the Verifiers? A Computer-Checked Implementation of the DPLL Algorithm in Dafny*
(`arXiv:2007.10842`).

Signed DIMACS integer literals (`±(v + 1)`) are translated directly into canonical
`Cslib.Logic.PL.Literal ℕ`, `Cslib.Logic.PL.Clause ℕ`, and `Cslib.Logic.PL.CNF ℕ` carriers from
`CslibFrontier.Logics.Propositional.CNF`.

## Main definitions

* `Papers.arxiv_2007_10842.toLiteral`, `toClause`, `toCNF`: canonical translation from
  DIMACS signed integer literals (`±(v + 1)`) to `Cslib.Logic.PL.CNF ℕ`.
* `Papers.arxiv_2007_10842.validValuesTruthAssignment`, `getLiteralValue`,
  `countTrueLiterals`, `countFalseLiterals`, `countUnsetLiterals`, `countUnsetVariables`:
  specification-level partial-assignment predicates and counters.
* `Papers.arxiv_2007_10842.Extends`, `isSatisfiableExtend`, `completeAssignment`:
  assignment extension and partial-assignment satisfiability semantics (`main.tex` lines 821–825).

## Main results

* `Papers.arxiv_2007_10842.countTrue_add_countFalse_add_countUnset`: partition identity
  `countTrueLiterals + countFalseLiterals + countUnsetLiterals = c.length`.
* `Papers.arxiv_2007_10842.countTrueLiterals_set`, `countFalseLiterals_set`: exact single-step
  count deltas when assigning an unset variable.
* `Papers.arxiv_2007_10842.isSatisfiableExtend_replicate_neg_one`: equivalence between
  `isSatisfiableExtend` from the all-unset assignment and `Cslib.Logic.PL.CNF.Satisfiable`.
* `Papers.arxiv_2007_10842.isSatisfiableExtend_branch_iff`, `isSatisfiableExtend_unit_iff`:
  branching dichotomy and unit-clause forcing laws for `isSatisfiableExtend`.
-/

public section

namespace Papers.arxiv_2007_10842

open Cslib.Logic.PL

/-! ### Variables, literals, and translation to `Cslib.Logic.PL.CNF` -/

/-- Boolean value encoded as `1` (`true`) or `0` (`false`), matching `truthAssignment`. -/
@[expose] def boolToInt (b : Bool) : ℤ :=
  if b then 1 else 0

/-- `boolToInt true` equals `1`. -/
@[simp] theorem boolToInt_true : boolToInt true = 1 := rfl

/-- `boolToInt false` equals `0`. -/
@[simp] theorem boolToInt_false : boolToInt false = 0 := rfl

/-- `boolToInt b = 1` iff `b = true`. -/
theorem boolToInt_eq_one_iff (b : Bool) : boolToInt b = 1 ↔ b = true := by
  cases b <;> simp [boolToInt]

/-- `boolToInt b = 0` iff `b = false`. -/
theorem boolToInt_eq_zero_iff (b : Bool) : boolToInt b = 0 ↔ b = false := by
  cases b <;> simp [boolToInt]

/-- `boolToInt b` is never the unset sentinel `-1`. -/
theorem boolToInt_ne_neg_one (b : Bool) : boolToInt b ≠ -1 := by
  cases b <;> decide

/-- `boolToInt b` always lies in the valid truth-assignment range `{-1, 0, 1}`. -/
theorem boolToInt_mem (b : Bool) :
    boolToInt b = -1 ∨ boolToInt b = 0 ∨ boolToInt b = 1 := by
  cases b <;> simp [boolToInt]

/-- `boolToInt` is injective on `Bool`. -/
theorem boolToInt_injective {a b : Bool} (h : boolToInt a = boolToInt b) : a = b := by
  cases a <;> cases b <;> simp [boolToInt] at h ⊢

/-- A propositional variable `v` is valid for `n` variables when `v < n`. -/
@[expose] def validVariable (n v : ℕ) : Prop :=
  v < n

/-- A DIMACS-style signed literal `ℓ` is valid for `n` variables when `ℓ ∈ {-n, …, -1, 1, …, n}`. -/
@[expose] def validLiteral (n : ℕ) (ℓ : ℤ) : Prop :=
  ℓ ≠ 0 ∧ ℓ.natAbs ≤ n

instance (n : ℕ) (ℓ : ℤ) : Decidable (validLiteral n ℓ) :=
  inferInstanceAs (Decidable (ℓ ≠ 0 ∧ ℓ.natAbs ≤ n))

/-- The 0-based variable index of a nonzero signed literal `ℓ`. -/
@[expose] def litVar (ℓ : ℤ) : ℕ :=
  ℓ.natAbs - 1

/-- The polarity of a signed literal `ℓ` (`true` for positive, `false` for negative). -/
@[expose] def litPol (ℓ : ℤ) : Bool :=
  decide (0 < ℓ)

/-- A valid literal for `n` variables has 0-based variable index `< n`. -/
theorem litVar_lt_of_validLiteral {n : ℕ} {ℓ : ℤ} (h : validLiteral n ℓ) : litVar ℓ < n := by
  have hpos : 0 < ℓ.natAbs := Int.natAbs_pos.mpr h.1
  have hle := h.2
  simp only [litVar]
  omega

/-- The positive signed literal `+(v + 1)` is valid whenever `v < n`. -/
theorem validLiteral_pos_of_lt {n v : ℕ} (hv : v < n) : validLiteral n ((v : ℤ) + 1) := by
  refine ⟨by omega, ?_⟩
  have hnat : ((v : ℤ) + 1).natAbs = v + 1 := by omega
  omega

/-- The negative signed literal `-(v + 1)` is valid whenever `v < n`. -/
theorem validLiteral_neg_of_lt {n v : ℕ} (hv : v < n) : validLiteral n (-((v : ℤ) + 1)) := by
  refine ⟨by omega, ?_⟩
  have hnat : (-((v : ℤ) + 1)).natAbs = v + 1 := by omega
  omega

/-- Convert a signed literal `ℓ` and desired truth value `value` to `(variable, boolVal)`. -/
@[expose] def convertLVtoBool (ℓ : ℤ) (value : Bool) : ℕ × Bool :=
  (litVar ℓ, if 0 < ℓ then value else !value)

/-- Convert a signed literal `ℓ` and desired truth value `value` to `(variable, intVal)` with
`intVal ∈ {0, 1}`, matching `convertLVtoVI` in Section 3.2.3. -/
@[expose] def convertLVtoVI (ℓ : ℤ) (value : Bool) : ℕ × ℤ :=
  let p := convertLVtoBool ℓ value
  (p.1, boolToInt p.2)

/-- Canonical translation from a DIMACS signed literal `ℓ` to `Cslib.Logic.PL.Literal ℕ`. -/
@[expose] def toLiteral (ℓ : ℤ) : Literal ℕ :=
  (litVar ℓ, litPol ℓ)

/-- Canonical translation from a clause of signed integers to `Cslib.Logic.PL.Clause ℕ`. -/
@[expose] def toClause (c : List ℤ) : Clause ℕ :=
  c.map toLiteral

/-- Canonical translation from a list of integer clauses to `Cslib.Logic.PL.CNF ℕ`. -/
@[expose] def toCNF (clauses : List (List ℤ)) : CNF ℕ :=
  clauses.map toClause

/-- `toLiteral` maps `+(v + 1)` to the positive `Cslib.Logic.PL.Literal` `(v, true)`. -/
theorem toLiteral_pos (v : ℕ) : toLiteral ((v : ℤ) + 1) = (v, true) := by
  simp only [toLiteral, litVar, litPol]
  have h1 : ((v : ℤ) + 1).natAbs - 1 = v := by omega
  have h2 : decide (0 < (v : ℤ) + 1) = true := by simp
  rw [h1, h2]

/-- `toLiteral` maps `-(v + 1)` to the negative `Cslib.Logic.PL.Literal` `(v, false)`. -/
theorem toLiteral_neg (v : ℕ) : toLiteral (-((v : ℤ) + 1)) = (v, false) := by
  simp only [toLiteral, litVar, litPol]
  have h1 : (-((v : ℤ) + 1)).natAbs - 1 = v := by omega
  have h2 : decide (0 < -((v : ℤ) + 1)) = false := by simp
  rw [h1, h2]

/-- Every valid literal `ℓ` equals either `+(litVar ℓ + 1)` or `-(litVar ℓ + 1)`. -/
theorem eq_pos_or_neg_of_validLiteral {n : ℕ} {ℓ : ℤ} (h : validLiteral n ℓ) :
    ℓ = (litVar ℓ : ℤ) + 1 ∨ ℓ = -((litVar ℓ : ℤ) + 1) := by
  have hne := h.1
  simp only [litVar]
  omega

/-! ### Partial truth assignments and specification-level predicates -/

/-- A partial truth assignment `tau` is well-valued for `n` variables if it has length `n` and
every entry is `-1` (unset), `0` (false), or `1` (true). -/
def validValuesTruthAssignment (n : ℕ) (tau : List ℤ) : Prop :=
  tau.length = n ∧ ∀ x ∈ tau, x = -1 ∨ x = 0 ∨ x = 1

/-- Characterization of `validValuesTruthAssignment`. -/
theorem validValuesTruthAssignment_iff (n : ℕ) (tau : List ℤ) :
    validValuesTruthAssignment n tau ↔ tau.length = n ∧ ∀ x ∈ tau, x = -1 ∨ x = 0 ∨ x = 1 :=
  Iff.rfl

/-- Value of a signed literal `ℓ` under partial assignment `tau` (`-1` unset, `0` false, `1` true),
matching `getLiteralValue` in Section 3.2.3. -/
@[expose] def getLiteralValue (tau : List ℤ) (ℓ : ℤ) : ℤ :=
  if 0 < ℓ then
    tau[litVar ℓ]?.getD (-1)
  else if ℓ < 0 then
    let v := tau[litVar ℓ]?.getD (-1)
    if v = -1 then -1 else 1 - v
  else
    -1

/-- Evaluation of a positive literal `+(v + 1)` under `getLiteralValue`. -/
theorem getLiteralValue_pos (tau : List ℤ) (v : ℕ) :
    getLiteralValue tau ((v : ℤ) + 1) = tau[v]?.getD (-1) := by
  have hpos : (0 : ℤ) < (v : ℤ) + 1 := by omega
  have hvar : litVar ((v : ℤ) + 1) = v := by simp only [litVar]; omega
  simp only [getLiteralValue, hpos, ↓reduceIte, hvar]

/-- Evaluation of a negative literal `-(v + 1)` under `getLiteralValue`. -/
theorem getLiteralValue_neg (tau : List ℤ) (v : ℕ) :
    getLiteralValue tau (-((v : ℤ) + 1)) =
      if tau[v]?.getD (-1) = -1 then -1 else 1 - tau[v]?.getD (-1) := by
  have hnotpos : ¬ (0 : ℤ) < -((v : ℤ) + 1) := by omega
  have hneg : -((v : ℤ) + 1) < (0 : ℤ) := by omega
  have hvar : litVar (-((v : ℤ) + 1)) = v := by simp only [litVar]; omega
  simp only [getLiteralValue, hnotpos, hneg, ↓reduceIte, hvar]

/-- Under the all-unset partial assignment `List.replicate n (-1)`, every literal evaluates
to `-1`. -/
theorem getLiteralValue_replicate_neg_one (n : ℕ) (ℓ : ℤ) :
    getLiteralValue (List.replicate n (-1)) ℓ = -1 := by
  have hget : (List.replicate n (-1 : ℤ))[litVar ℓ]?.getD (-1) = -1 := by
    by_cases hlt : litVar ℓ < n
    · rw [List.getElem?_eq_getElem (by simpa), Option.getD_some, List.getElem_replicate]
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
  unfold getLiteralValue
  split_ifs <;> simp [hget]

/-- Under a well-valued partial assignment, `getLiteralValue` returns `-1`, `0`, or `1`. -/
theorem getLiteralValue_mem_values {n : ℕ} {tau : List ℤ}
    (htau : validValuesTruthAssignment n tau) (ℓ : ℤ) :
    getLiteralValue tau ℓ = -1 ∨ getLiteralValue tau ℓ = 0 ∨ getLiteralValue tau ℓ = 1 := by
  have hget : tau[litVar ℓ]?.getD (-1) = -1 ∨ tau[litVar ℓ]?.getD (-1) = 0 ∨
      tau[litVar ℓ]?.getD (-1) = 1 := by
    by_cases hlt : litVar ℓ < tau.length
    · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      exact htau.2 _ (List.getElem_mem hlt)
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
      exact Or.inl rfl
  unfold getLiteralValue
  split_ifs with h1 h2
  · exact hget
  · rcases hget with h | h | h <;> simp [h]
  · exact Or.inl rfl

/-- A valid literal is unset (`-1`) iff its underlying variable is unset in `tau`. -/
theorem getLiteralValue_eq_neg_one_iff {n : ℕ} {tau : List ℤ}
    (htau : validValuesTruthAssignment n tau) {ℓ : ℤ} (hℓ : validLiteral n ℓ) :
    getLiteralValue tau ℓ = -1 ↔ tau[litVar ℓ]?.getD (-1) = -1 := by
  have hlt : litVar ℓ < tau.length := htau.1.symm ▸ litVar_lt_of_validLiteral hℓ
  have hget : tau[litVar ℓ]?.getD (-1) = -1 ∨ tau[litVar ℓ]?.getD (-1) = 0 ∨
      tau[litVar ℓ]?.getD (-1) = 1 := by
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact htau.2 _ (List.getElem_mem hlt)
  unfold getLiteralValue
  split_ifs with h1 h2
  · rfl
  · rcases hget with h | h | h <;> simp [h]
  · exact absurd (by omega : ℓ = 0) hℓ.1

/-- Setting the variable of `ℓ` according to `convertLVtoVI ℓ value` gives `ℓ` value
`boolToInt value`. -/
theorem getLiteralValue_set_convertLVtoVI {n : ℕ} {tau : List ℤ}
    (hlen : tau.length = n) {ℓ : ℤ} (hℓ : validLiteral n ℓ) (value : Bool) :
    getLiteralValue (tau.set (convertLVtoVI ℓ value).1 (convertLVtoVI ℓ value).2) ℓ =
      boolToInt value := by
  have hlt : litVar ℓ < tau.length := hlen.symm ▸ litVar_lt_of_validLiteral hℓ
  have hget :
      (tau.set (litVar ℓ) (convertLVtoVI ℓ value).2)[litVar ℓ]?.getD (-1) =
        (convertLVtoVI ℓ value).2 := by
    rw [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_set_self]
  unfold getLiteralValue
  split_ifs with h1 h2
  · simp only [convertLVtoVI, convertLVtoBool] at hget ⊢
    rw [hget]
    simp [h1]
  · simp only [convertLVtoVI, convertLVtoBool] at hget ⊢
    have hnot : ¬ (0 < ℓ) := by omega
    simp only [hnot, ↓reduceIte] at hget ⊢
    simp only [hget]
    cases value <;> decide
  · exact absurd (by omega : ℓ = 0) hℓ.1

/-- Updating variable `v` does not change the value of a literal whose variable is `≠ v`. -/
theorem getLiteralValue_set_ne {tau : List ℤ} {v : ℕ} {val ℓ : ℤ} (hne : litVar ℓ ≠ v) :
    getLiteralValue (tau.set v val) ℓ = getLiteralValue tau ℓ := by
  have hget : (tau.set v val)[litVar ℓ]?.getD (-1) = tau[litVar ℓ]?.getD (-1) := by
    by_cases hlt : litVar ℓ < tau.length
    · rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem?_eq_getElem hlt,
        Option.getD_some, Option.getD_some, List.getElem_set_ne hne.symm]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  unfold getLiteralValue
  split_ifs <;> simp [hget]

/-- Specification function counting true literals in clause `c` under partial assignment `tau`. -/
@[expose] def countTrueLiterals (tau : List ℤ) (c : List ℤ) : ℕ :=
  c.countP fun ℓ ↦ decide (getLiteralValue tau ℓ = 1)

/-- Specification function counting false literals in clause `c` under partial assignment `tau`. -/
@[expose] def countFalseLiterals (tau : List ℤ) (c : List ℤ) : ℕ :=
  c.countP fun ℓ ↦ decide (getLiteralValue tau ℓ = 0)

/-- Specification function counting unset literals in clause `c` under partial assignment `tau`. -/
@[expose] def countUnsetLiterals (tau : List ℤ) (c : List ℤ) : ℕ :=
  c.countP fun ℓ ↦ decide (getLiteralValue tau ℓ = -1)

/-- Specification function counting unset variables (`-1`) in partial assignment `tau`. -/
@[expose] def countUnsetVariables (tau : List ℤ) : ℕ :=
  tau.countP fun x ↦ decide (x = -1)

/-- Every literal in a clause is true, false, or unset under a well-valued partial assignment. -/
theorem countTrue_add_countFalse_add_countUnset {n : ℕ} {tau : List ℤ}
    (htau : validValuesTruthAssignment n tau) (c : List ℤ) :
    countTrueLiterals tau c + countFalseLiterals tau c + countUnsetLiterals tau c = c.length := by
  induction c with
  | nil => rfl
  | cons ℓ cs ih =>
    simp only [countTrueLiterals, countFalseLiterals, countUnsetLiterals,
      List.countP_cons, List.length_cons] at ih ⊢
    rcases getLiteralValue_mem_values htau ℓ with h | h | h <;> simp [h] <;> omega

/-- A clause has a positive count of true literals iff some literal in it evaluates to `1`. -/
theorem countTrueLiterals_pos_iff (tau c : List ℤ) :
    0 < countTrueLiterals tau c ↔ ∃ ℓ ∈ c, getLiteralValue tau ℓ = 1 := by
  simp [countTrueLiterals, List.countP_pos_iff]

/-- Every literal in `c` is false iff `countFalseLiterals tau c = c.length`. -/
theorem countFalseLiterals_eq_length_iff (tau c : List ℤ) :
    countFalseLiterals tau c = c.length ↔ ∀ ℓ ∈ c, getLiteralValue tau ℓ = 0 := by
  simp [countFalseLiterals, List.countP_eq_length]

/-- A clause has a positive count of unset literals iff some literal in it evaluates to `-1`. -/
theorem countUnsetLiterals_pos_iff (tau c : List ℤ) :
    0 < countUnsetLiterals tau c ↔ ∃ ℓ ∈ c, getLiteralValue tau ℓ = -1 := by
  simp [countUnsetLiterals, List.countP_pos_iff]

/-- Under the all-unset partial assignment, no literal in any clause is true. -/
theorem countTrueLiterals_replicate_neg_one (n : ℕ) (c : List ℤ) :
    countTrueLiterals (List.replicate n (-1)) c = 0 := by
  rw [countTrueLiterals, List.countP_eq_zero]
  intro ℓ _
  rw [getLiteralValue_replicate_neg_one]
  decide

/-- Under the all-unset partial assignment, no literal in any clause is false. -/
theorem countFalseLiterals_replicate_neg_one (n : ℕ) (c : List ℤ) :
    countFalseLiterals (List.replicate n (-1)) c = 0 := by
  rw [countFalseLiterals, List.countP_eq_zero]
  intro ℓ _
  rw [getLiteralValue_replicate_neg_one]
  decide

/-- Any clause has at most `c.length` false literals. -/
theorem countFalseLiterals_le_length (tau c : List ℤ) :
    countFalseLiterals tau c ≤ c.length :=
  List.countP_le_length

/-- If two distinct literals in `c` are unset under `tau`, then `countUnsetLiterals tau c ≥ 2`. -/
theorem two_le_countUnsetLiterals_of_mem_ne {tau c : List ℤ} {a b : ℤ}
    (ha : a ∈ c) (hb : b ∈ c) (hab : a ≠ b)
    (hfa : getLiteralValue tau a = -1) (hfb : getLiteralValue tau b = -1) :
    2 ≤ countUnsetLiterals tau c := by
  induction c with
  | nil => simp at ha
  | cons y ys ih =>
    simp only [countUnsetLiterals, List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · have hpos : 0 < countUnsetLiterals tau ys :=
          (countUnsetLiterals_pos_iff _ _).mpr ⟨b, hb', hfb⟩
        simp only [countUnsetLiterals] at hpos
        simp only [hfa, decide_true, ↓reduceIte]
        omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hpos : 0 < countUnsetLiterals tau ys :=
          (countUnsetLiterals_pos_iff _ _).mpr ⟨a, ha', hfa⟩
        simp only [countUnsetLiterals] at hpos
        simp only [hfb, decide_true, ↓reduceIte]
        omega
      · have := ih ha' hb'
        simp only [countUnsetLiterals] at this
        omega

/-- `countUnsetVariables tau` is positive iff `-1 ∈ tau`. -/
theorem countUnsetVariables_pos_iff (tau : List ℤ) :
    0 < countUnsetVariables tau ↔ (-1 : ℤ) ∈ tau := by
  simp [countUnsetVariables, List.countP_pos_iff]

/-- Express `countUnsetVariables tau` as the length of the filtered index list of `-1` entries. -/
theorem countUnsetVariables_eq_length_filter_range (tau : List ℤ) :
    countUnsetVariables tau =
      ((List.range tau.length).filter fun i ↦ decide (tau[i]?.getD (-1) = -1)).length := by
  rw [← List.countP_eq_length_filter]
  have hmap : tau = (List.range tau.length).map fun i ↦ tau[i]?.getD (-1) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ _
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getElem?_eq_getElem hi₁, Option.getD_some]
  conv_lhs => rw [hmap]
  simp only [countUnsetVariables, List.countP_map]
  rfl

/-- Exact delta of `countTrueLiterals` when assigning an unset variable `v` to `b`. -/
theorem countTrueLiterals_set {n : ℕ} {tau : List ℤ} (htau : validValuesTruthAssignment n tau)
    {v : ℕ} (hv : v < n) (hunset : tau[v]?.getD (-1) = -1) (b : Bool)
    {c : List ℤ} (hc : ∀ ℓ ∈ c, validLiteral n ℓ) :
    countTrueLiterals (tau.set v (boolToInt b)) c =
      countTrueLiterals tau c +
        if b then c.count ((v : ℤ) + 1) else c.count (-((v : ℤ) + 1)) := by
  have hlt : v < tau.length := htau.1.symm ▸ hv
  have hset : (tau.set v (boolToInt b))[v]?.getD (-1) = boolToInt b := by
    rw [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_set_self]
  induction c with
  | nil => simp [countTrueLiterals]
  | cons ℓ cs ih =>
    have hℓ := hc ℓ List.mem_cons_self
    have hcs := ih fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)
    simp only [countTrueLiterals, List.countP_cons, List.count_cons] at hcs ⊢
    by_cases hvar : litVar ℓ = v
    · rcases eq_pos_or_neg_of_validLiteral hℓ with hpos | hneg
      · rw [hvar] at hpos
        subst hpos
        rw [getLiteralValue_pos, getLiteralValue_pos, hunset, hset]
        cases b
        · have hne : ((v : ℤ) + 1 == -((v : ℤ) + 1)) = false := by
            rw [beq_eq_false_iff_ne]; omega
          simp only [Bool.false_eq_true, ↓reduceIte, boolToInt, hne] at hcs ⊢
          norm_num at hcs ⊢; omega
        · simp only [↓reduceIte, boolToInt, beq_self_eq_true] at hcs ⊢
          norm_num at hcs ⊢; omega
      · rw [hvar] at hneg
        subst hneg
        rw [getLiteralValue_neg, getLiteralValue_neg, hunset, hset]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, boolToInt, beq_self_eq_true] at hcs ⊢
          norm_num at hcs ⊢; omega
        · have hne : (-((v : ℤ) + 1) == (v : ℤ) + 1) = false := by
            rw [beq_eq_false_iff_ne]; omega
          simp only [↓reduceIte, boolToInt, hne, Bool.false_eq_true] at hcs ⊢
          norm_num at hcs ⊢; omega
    · have hne1 : (ℓ == (v : ℤ) + 1) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; apply hvar; rw [heq]; simp only [litVar]; omega
      have hne2 : (ℓ == -((v : ℤ) + 1)) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; apply hvar; rw [heq]; simp only [litVar]; omega
      rw [getLiteralValue_set_ne hvar]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hne2] at hcs ⊢; omega
      · simp only [↓reduceIte, hne1, Bool.false_eq_true] at hcs ⊢; omega

/-- Exact delta of `countFalseLiterals` when assigning an unset variable `v` to `b`. -/
theorem countFalseLiterals_set {n : ℕ} {tau : List ℤ} (htau : validValuesTruthAssignment n tau)
    {v : ℕ} (hv : v < n) (hunset : tau[v]?.getD (-1) = -1) (b : Bool)
    {c : List ℤ} (hc : ∀ ℓ ∈ c, validLiteral n ℓ) :
    countFalseLiterals (tau.set v (boolToInt b)) c =
      countFalseLiterals tau c +
        if b then c.count (-((v : ℤ) + 1)) else c.count ((v : ℤ) + 1) := by
  have hlt : v < tau.length := htau.1.symm ▸ hv
  have hset : (tau.set v (boolToInt b))[v]?.getD (-1) = boolToInt b := by
    rw [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some, List.getElem_set_self]
  induction c with
  | nil => simp [countFalseLiterals]
  | cons ℓ cs ih =>
    have hℓ := hc ℓ List.mem_cons_self
    have hcs := ih fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)
    simp only [countFalseLiterals, List.countP_cons, List.count_cons] at hcs ⊢
    by_cases hvar : litVar ℓ = v
    · rcases eq_pos_or_neg_of_validLiteral hℓ with hpos | hneg
      · rw [hvar] at hpos
        subst hpos
        rw [getLiteralValue_pos, getLiteralValue_pos, hunset, hset]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, boolToInt, beq_self_eq_true] at hcs ⊢
          norm_num at hcs ⊢; omega
        · have hne : ((v : ℤ) + 1 == -((v : ℤ) + 1)) = false := by
            rw [beq_eq_false_iff_ne]; omega
          simp only [↓reduceIte, boolToInt, hne, Bool.false_eq_true] at hcs ⊢
          norm_num at hcs ⊢; omega
      · rw [hvar] at hneg
        subst hneg
        rw [getLiteralValue_neg, getLiteralValue_neg, hunset, hset]
        cases b
        · have hne : (-((v : ℤ) + 1) == (v : ℤ) + 1) = false := by
            rw [beq_eq_false_iff_ne]; omega
          simp only [Bool.false_eq_true, ↓reduceIte, boolToInt, hne] at hcs ⊢
          norm_num at hcs ⊢; omega
        · simp only [↓reduceIte, boolToInt, beq_self_eq_true] at hcs ⊢
          norm_num at hcs ⊢; omega
    · have hne1 : (ℓ == (v : ℤ) + 1) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; apply hvar; rw [heq]; simp only [litVar]; omega
      have hne2 : (ℓ == -((v : ℤ) + 1)) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; apply hvar; rw [heq]; simp only [litVar]; omega
      rw [getLiteralValue_set_ne hvar]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hne1] at hcs ⊢; omega
      · simp only [↓reduceIte, hne2, Bool.false_eq_true] at hcs ⊢; omega

/-- Assigning an unset variable `v` to a non-sentinel value decreases `countUnsetVariables`
by `1`. -/
theorem countUnsetVariables_set_of_eq_neg_one {tau : List ℤ} {v : ℕ} {val : ℤ}
    (hv : v < tau.length) (hunset : tau[v] = -1) (hval : val ≠ -1) :
    countUnsetVariables (tau.set v val) + 1 = countUnsetVariables tau := by
  induction tau generalizing v with
  | nil => simp at hv
  | cons x xs ih =>
    cases v with
    | zero =>
      simp only [List.getElem_cons_zero] at hunset
      simp only [List.set_cons_zero, countUnsetVariables, List.countP_cons, hunset,
        decide_true, decide_eq_false hval, Bool.false_eq_true, ↓reduceIte]
    | succ v' =>
      simp only [List.getElem_cons_succ] at hunset
      simp only [List.length_cons] at hv
      have hsub := ih (by omega) hunset
      simp only [List.set_cons_succ, countUnsetVariables, List.countP_cons] at hsub ⊢
      omega

/-- Unsetting a previously assigned variable `v` increases `countUnsetVariables` by `1`. -/
theorem countUnsetVariables_set_neg_one_of_ne {tau : List ℤ} {v : ℕ}
    (hv : v < tau.length) (hset : tau[v] ≠ -1) :
    countUnsetVariables (tau.set v (-1)) = countUnsetVariables tau + 1 := by
  induction tau generalizing v with
  | nil => simp at hv
  | cons x xs ih =>
    cases v with
    | zero =>
      simp only [List.getElem_cons_zero] at hset
      simp only [List.set_cons_zero, countUnsetVariables, List.countP_cons,
        decide_true, decide_eq_false hset, Bool.false_eq_true, ↓reduceIte]
    | succ v' =>
      simp only [List.getElem_cons_succ] at hset
      simp only [List.length_cons] at hv
      have hsub := ih (by omega) hset
      simp only [List.set_cons_succ, countUnsetVariables, List.countP_cons] at hsub ⊢
      omega

/-! ### Extensions and satisfiability semantics (`isSatisfiableExtend`) -/

/-- A total truth assignment `σ : ℕ → Bool` extends a partial truth assignment `tau` when `σ`
agrees with every variable assigned `0` (`false`) or `1` (`true`) in `tau`. -/
def Extends (tau : List ℤ) (σ : ℕ → Bool) : Prop :=
  ∀ i, (hi : i < tau.length) → (tau[i] = 0 → σ i = false) ∧ (tau[i] = 1 → σ i = true)

/-- Characterization of `Extends` by pointwise agreement on assigned (`0`/`1`) entries. -/
theorem extends_iff (tau : List ℤ) (σ : ℕ → Bool) :
    Extends tau σ ↔
      ∀ i, (hi : i < tau.length) → (tau[i] = 0 → σ i = false) ∧ (tau[i] = 1 → σ i = true) :=
  Iff.rfl

/-- Specification predicate `isSatisfiableExtend(tau, clauses)` (Section 3.3, lines 821–825):
there exists a complete assignment extending `tau` that satisfies `toCNF clauses`. -/
def isSatisfiableExtend (clauses : List (List ℤ)) (tau : List ℤ) : Prop :=
  ∃ σ : ℕ → Bool, Extends tau σ ∧ (toCNF clauses).eval σ = true

/-- Characterization of `isSatisfiableExtend` as existence of a satisfying extension `σ`. -/
theorem isSatisfiableExtend_iff (clauses : List (List ℤ)) (tau : List ℤ) :
    isSatisfiableExtend clauses tau ↔
      ∃ σ : ℕ → Bool, Extends tau σ ∧ (toCNF clauses).eval σ = true :=
  Iff.rfl

/-- Canonical total completion of a partial assignment `tau` (assigning `false` to unset vars). -/
@[expose] def completeAssignment (tau : List ℤ) (i : ℕ) : Bool :=
  decide (tau[i]?.getD (-1) = 1)

/-- `completeAssignment tau` always extends the partial assignment `tau`. -/
theorem extends_completeAssignment (tau : List ℤ) :
    Extends tau (completeAssignment tau) := by
  intro i hi
  have hget : tau[i]?.getD (-1) = tau[i] := by
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
  constructor
  · intro h0
    simp [completeAssignment, hget, h0]
  · intro h1
    simp [completeAssignment, hget, h1]

/-- Any extension `σ` of `tau` satisfies every literal evaluated to `1` in `tau`. -/
theorem literal_eval_of_extends_true {n : ℕ} {tau : List ℤ} {σ : ℕ → Bool}
    (htau : validValuesTruthAssignment n tau) (hext : Extends tau σ)
    {ℓ : ℤ} (hℓ : validLiteral n ℓ) (h1 : getLiteralValue tau ℓ = 1) :
    Literal.eval σ (toLiteral ℓ) = true := by
  have hlt : litVar ℓ < tau.length := htau.1.symm ▸ litVar_lt_of_validLiteral hℓ
  have hget : tau[litVar ℓ]?.getD (-1) = tau[litVar ℓ] := by
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  rcases eq_pos_or_neg_of_validLiteral hℓ with hpos | hneg
  · rw [hpos] at h1 ⊢
    rw [getLiteralValue_pos, hget] at h1
    rw [toLiteral_pos, Literal.eval_eq_true_iff]
    exact (hext (litVar ℓ) hlt).2 h1
  · rw [hneg] at h1 ⊢
    rw [getLiteralValue_neg, hget] at h1
    have hval : tau[litVar ℓ] = 0 := by
      rcases htau.2 _ (List.getElem_mem hlt) with h | h | h <;> simp [h] at h1; omega
    rw [toLiteral_neg, Literal.eval_eq_true_iff]
    exact (hext (litVar ℓ) hlt).1 hval

/-- Any extension `σ` of `tau` falsifies every literal evaluated to `0` in `tau`. -/
theorem literal_eval_of_extends_false {n : ℕ} {tau : List ℤ} {σ : ℕ → Bool}
    (htau : validValuesTruthAssignment n tau) (hext : Extends tau σ)
    {ℓ : ℤ} (hℓ : validLiteral n ℓ) (h0 : getLiteralValue tau ℓ = 0) :
    Literal.eval σ (toLiteral ℓ) = false := by
  have hlt : litVar ℓ < tau.length := htau.1.symm ▸ litVar_lt_of_validLiteral hℓ
  have hget : tau[litVar ℓ]?.getD (-1) = tau[litVar ℓ] := by
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  rcases eq_pos_or_neg_of_validLiteral hℓ with hpos | hneg
  · rw [hpos] at h0 ⊢
    rw [getLiteralValue_pos, hget] at h0
    rw [toLiteral_pos, Literal.eval_mk, (hext (litVar ℓ) hlt).1 h0]
    rfl
  · rw [hneg] at h0 ⊢
    rw [getLiteralValue_neg, hget] at h0
    have hval : tau[litVar ℓ] = 1 := by
      rcases htau.2 _ (List.getElem_mem hlt) with h | h | h <;> simp [h] at h0; omega
    rw [toLiteral_neg, Literal.eval_mk, (hext (litVar ℓ) hlt).2 hval]
    rfl

/-- Extending `tau.set v (boolToInt b)` (for unset `v`) is equivalent to extending `tau` with
`σ v = b`. -/
theorem extends_set_iff {tau : List ℤ} {σ : ℕ → Bool} {v : ℕ} (hv : v < tau.length)
    (hunset : tau[v] = -1) (b : Bool) :
    Extends (tau.set v (boolToInt b)) σ ↔ Extends tau σ ∧ σ v = b := by
  constructor
  · intro hext
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · by_cases hiv : i = v
      · subst hiv; simp [hunset]
      · have hhi : i < (tau.set v (boolToInt b)).length := by simp [hi]
        have h := hext i hhi
        rwa [List.getElem_set_ne (Ne.symm hiv)] at h
    · have hhi : v < (tau.set v (boolToInt b)).length := by simp [hv]
      have h := hext v hhi
      rw [List.getElem_set_self] at h
      cases b
      · exact h.1 rfl
      · exact h.2 rfl
  · rintro ⟨hext, hσ⟩ i hi
    have hi' : i < tau.length := by simpa using hi
    by_cases hiv : i = v
    · subst hiv
      rw [List.getElem_set_self]
      cases b <;> simp [boolToInt, hσ]
    · rw [List.getElem_set_ne (Ne.symm hiv)]
      exact hext i hi'

/-- From the all-unset assignment `List.replicate n (-1)`, `isSatisfiableExtend` is equivalent
to canonical `Cslib.Logic.PL.CNF.Satisfiable`. -/
theorem isSatisfiableExtend_replicate_neg_one (n : ℕ) (clauses : List (List ℤ)) :
    isSatisfiableExtend clauses (List.replicate n (-1)) ↔ (toCNF clauses).Satisfiable := by
  constructor
  · rintro ⟨σ, -, hsat⟩
    exact ⟨σ, hsat⟩
  · rintro ⟨σ, hsat⟩
    refine ⟨σ, fun i hi ↦ ?_, hsat⟩
    simp [List.getElem_replicate]

/-- Branching dichotomy: for an unset literal `ℓ`, `tau` extends to a satisfying assignment iff
setting `ℓ` to `true` or setting `ℓ` to `false` extends to a satisfying assignment. -/
theorem isSatisfiableExtend_branch_iff {n : ℕ} {clauses : List (List ℤ)} {tau : List ℤ}
    (htau : validValuesTruthAssignment n tau) {ℓ : ℤ} (hℓ : validLiteral n ℓ)
    (hunset : getLiteralValue tau ℓ = -1) :
    isSatisfiableExtend clauses tau ↔
      isSatisfiableExtend clauses
        (tau.set (convertLVtoVI ℓ true).1 (convertLVtoVI ℓ true).2) ∨
      isSatisfiableExtend clauses
        (tau.set (convertLVtoVI ℓ false).1 (convertLVtoVI ℓ false).2) := by
  have hv : litVar ℓ < tau.length := htau.1.symm ▸ litVar_lt_of_validLiteral hℓ
  have htauv : tau[litVar ℓ] = -1 := by
    have hget : tau[litVar ℓ]?.getD (-1) = tau[litVar ℓ] := by
      rw [List.getElem?_eq_getElem hv, Option.getD_some]
    rw [← hget]
    exact (getLiteralValue_eq_neg_one_iff htau hℓ).mp hunset
  have hT := fun (σ : ℕ → Bool) ↦
    extends_set_iff hv htauv (if 0 < ℓ then true else false) (σ := σ)
  have hF := fun (σ : ℕ → Bool) ↦
    extends_set_iff hv htauv (if 0 < ℓ then false else true) (σ := σ)
  simp only [convertLVtoVI, convertLVtoBool, Bool.not_true, Bool.not_false]
  constructor
  · rintro ⟨σ, hext, hsat⟩
    by_cases hpos : 0 < ℓ
    · cases hσ : σ (litVar ℓ)
      · exact Or.inr ⟨σ, (hF σ).mpr ⟨hext, by simpa [hpos] using hσ⟩, hsat⟩
      · exact Or.inl ⟨σ, (hT σ).mpr ⟨hext, by simpa [hpos] using hσ⟩, hsat⟩
    · cases hσ : σ (litVar ℓ)
      · exact Or.inl ⟨σ, (hT σ).mpr ⟨hext, by simpa [hpos] using hσ⟩, hsat⟩
      · exact Or.inr ⟨σ, (hF σ).mpr ⟨hext, by simpa [hpos] using hσ⟩, hsat⟩
  · rintro (⟨σ, hext, hsat⟩ | ⟨σ, hext, hsat⟩)
    · exact ⟨σ, ((hT σ).mp hext).1, hsat⟩
    · exact ⟨σ, ((hF σ).mp hext).1, hsat⟩

/-- Unit-clause forcing law: if `c ∈ clauses` has a single unset literal `ℓ` and all other literals
in `c` are false under `tau`, then forcing `ℓ` to `true` preserves `isSatisfiableExtend`. -/
theorem isSatisfiableExtend_unit_iff {n : ℕ} {clauses : List (List ℤ)} {tau : List ℤ}
    (htau : validValuesTruthAssignment n tau)
    {c : List ℤ} (hc : c ∈ clauses) (hcValid : ∀ x ∈ c, validLiteral n x)
    {ℓ : ℤ} (hℓc : ℓ ∈ c) (hunset : getLiteralValue tau ℓ = -1)
    (hother : ∀ x ∈ c, x ≠ ℓ → getLiteralValue tau x = 0) :
    isSatisfiableExtend clauses tau ↔
      isSatisfiableExtend clauses
        (tau.set (convertLVtoVI ℓ true).1 (convertLVtoVI ℓ true).2) := by
  have hℓ : validLiteral n ℓ := hcValid ℓ hℓc
  have hv : litVar ℓ < tau.length := htau.1.symm ▸ litVar_lt_of_validLiteral hℓ
  have htauv : tau[litVar ℓ] = -1 := by
    have hget : tau[litVar ℓ]?.getD (-1) = tau[litVar ℓ] := by
      rw [List.getElem?_eq_getElem hv, Option.getD_some]
    rw [← hget]
    exact (getLiteralValue_eq_neg_one_iff htau hℓ).mp hunset
  have hT := fun (σ : ℕ → Bool) ↦
    extends_set_iff hv htauv (if 0 < ℓ then true else false) (σ := σ)
  simp only [convertLVtoVI, convertLVtoBool, Bool.not_true]
  constructor
  · rintro ⟨σ, hext, hsat⟩
    have hcSat : (toClause c).eval σ = true :=
      (CNF.eval_eq_true_iff σ (toCNF clauses)).mp hsat (toClause c)
        (List.mem_map.mpr ⟨c, hc, rfl⟩)
    obtain ⟨lit, hlit, heval⟩ := (Clause.eval_eq_true_iff σ (toClause c)).mp hcSat
    obtain ⟨x, hxc, rfl⟩ := List.mem_map.mp hlit
    have hxEq : x = ℓ := by
      by_contra hne
      have hfalse := literal_eval_of_extends_false htau hext (hcValid x hxc) (hother x hxc hne)
      have htrue : Literal.eval σ (toLiteral x) = true :=
        (Literal.eval_eq_true_iff σ (toLiteral x)).mpr heval
      rw [htrue] at hfalse
      cases hfalse
    subst hxEq
    have hσ : σ (litVar x) = if 0 < x then true else false := by
      simpa [toLiteral, litPol] using heval
    exact ⟨σ, (hT σ).mpr ⟨hext, hσ⟩, hsat⟩
  · rintro ⟨σ, hext, hsat⟩
    exact ⟨σ, ((hT σ).mp hext).1, hsat⟩

end Papers.arxiv_2007_10842
