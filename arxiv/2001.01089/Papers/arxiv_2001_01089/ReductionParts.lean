module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bichler, Michael Morak, Stefan
   Woltran, "selp: A Single-Shot Epistemic Logic Program Solver", arXiv:2001.01089,
   https://arxiv.org/abs/2001.01089. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01089.ReductionAtoms
import Mathlib.Data.List.Dedup

/-!
# Five-Part Reduction Sub-Programs (`reduceLiteral` and `reduceRepaired`)

This module defines the five sub-programs (`Π'_facts`, `Π'_guess`, `Π'_{check_1}`, `Π'_{check_2}`,
`Π'_{check_3}`), the verbatim literal reduction `reduceLiteral`, the repaired reduction
`reduceRepaired`, and grounding `RedNGProgram.groundRed` from Section 3.1 of Bichler, Morak, and
Woltran (`arXiv:2001.01089`), together with their membership, arity, size, and grounding APIs.

## Main definitions

* `distinctElits`, `falsifyingBit`, `factsRules`, `guessRules`, `check1RulesLiteral`,
  `check1RulesRepaired`, `check2RulesLiteral`, `check2RulesRepaired`, `check3ElitSatBody`,
  `check3RulesLiteral`, `check3RulesRepaired`.
* `reduceLiteral`, `reduceRepaired`, `RedNGProgram.groundRed`.
-/

public section

namespace Papers.arxiv_2001_01089

open Cslib.Logic.PL

universe u

private theorem sum_map_const_parts {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem sum_map_flatMap_parts {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x ↦ ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x rest ih => simp [ih]

/-! ### Auxiliary Definitions (`distinctElits`, `falsifyingBit`) -/

section AuxDefs

variable {A : Type u}

/-- Expected truth value `η` falsifying literal `ℓ`: `false` (`0`) if `ℓ = a`, `true` (`1`) if
`ℓ = ¬a` (lines 788–789). -/
def falsifyingBit (el : EpistemicLit A) : Bool :=
  !el.isPos

@[simp] theorem falsifyingBit_mk_pos (a : A) :
    falsifyingBit (⟨(a, true)⟩ : EpistemicLit A) = false := by
  simp [falsifyingBit]

@[simp] theorem falsifyingBit_mk_neg (a : A) :
    falsifyingBit (⟨(a, false)⟩ : EpistemicLit A) = true := by
  simp [falsifyingBit]

/-- Characterization of `falsifyingBit` in terms of `EpistemicLit.isPos`. -/
theorem falsifyingBit_eq_not_isPos (el : EpistemicLit A) :
    falsifyingBit el = !el.isPos := by rfl

/-- Distinct epistemic literals of `P` in deterministic order. -/
def distinctElits [DecidableEq A] (P : ELP A) : List (EpistemicLit A) :=
  P.elitsList.dedup

/-- Membership in `distinctElits P` coincides with membership in `P.elits`. -/
theorem mem_distinctElits_iff [DecidableEq A] (P : ELP A) (el : EpistemicLit A) :
    el ∈ distinctElits P ↔ el ∈ P.elits := by
  rw [distinctElits, List.mem_dedup, ← ELP.mem_elits_iff_mem_elitsList]

/-- `distinctElits P` contains no duplicates. -/
theorem distinctElits_nodup [DecidableEq A] (P : ELP A) : (distinctElits P).Nodup :=
  List.nodup_dedup P.elitsList

@[simp] theorem distinctElits_nil_rules [DecidableEq A] :
    distinctElits ({ rules := [] } : ELP A) = [] := by
  simp [distinctElits]

/-- If `P.elitsList` is a singleton `[el]`, then `distinctElits P = [el]`. -/
theorem distinctElits_of_elitsList_singleton [DecidableEq A] {P : ELP A} {el : EpistemicLit A}
    (h : P.elitsList = [el]) : distinctElits P = [el] := by
  simp [distinctElits, h]

end AuxDefs

/-! ### Sub-Programs `Π'_facts`, `Π'_guess`, `Π'_{check_1..3}` -/

section SubPrograms

variable {A : Type u} {n : ℕ}

/-- Sub-program `Π'_facts` (lines 620–639). -/
def factsRules [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) : List (RedNGRule A) :=
  ((List.finRange n).map fun i ↦ ngFact (ngAtom (.const (.atom (e i))))) ++
  ((distinctElits P).map fun el ↦ ngFact (ngElit (.const (.lit el.lit)))) ++
  [ngFact (ngLeq (bitTerm false) (bitTerm false)),
   ngFact (ngLeq (bitTerm false) (bitTerm true)),
   ngFact (ngLeq (bitTerm true) (bitTerm true)),
   ngFact (ngOr (bitTerm false) (bitTerm false) (bitTerm false)),
   ngFact (ngOr (bitTerm false) (bitTerm true) (bitTerm true)),
   ngFact (ngOr (bitTerm true) (bitTerm false) (bitTerm true)),
   ngFact (ngOr (bitTerm true) (bitTerm true) (bitTerm true))]

/-- Membership characterization for `factsRules`. -/
theorem mem_factsRules_iff [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) (r : RedNGRule A) :
    r ∈ factsRules e P ↔
      (∃ i : Fin n, r = ngFact (ngAtom (.const (.atom (e i))))) ∨
      (∃ el ∈ distinctElits P, r = ngFact (ngElit (.const (.lit el.lit)))) ∨
      r = ngFact (ngLeq (bitTerm false) (bitTerm false)) ∨
      r = ngFact (ngLeq (bitTerm false) (bitTerm true)) ∨
      r = ngFact (ngLeq (bitTerm true) (bitTerm true)) ∨
      r = ngFact (ngOr (bitTerm false) (bitTerm false) (bitTerm false)) ∨
      r = ngFact (ngOr (bitTerm false) (bitTerm true) (bitTerm true)) ∨
      r = ngFact (ngOr (bitTerm true) (bitTerm false) (bitTerm true)) ∨
      r = ngFact (ngOr (bitTerm true) (bitTerm true) (bitTerm true)) := by
  simp only [factsRules, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, eq_comm]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Every rule in `factsRules` has maximum predicate arity at most 3. -/
theorem factsRules_arity_le [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ∀ r ∈ factsRules e P, r.maxArity ≤ 3 := by
  intro r hr
  rw [mem_factsRules_iff] at hr
  rcases hr with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ngFact_maxArity_le (by simp)

/-- Exact total syntactic size of `factsRules`. -/
theorem factsRules_rules_size [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ((factsRules e P).map NGRule.size).sum = 3 * n + 3 * (distinctElits P).length + 32 := by
  simp only [factsRules, List.map_append, List.sum_append, List.map_map, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def, ngFact_size, ngAtom_size,
    ngElit_size, ngLeq_size, ngOr_size, NGTerm.size_const, bitTerm_size]
  have h1 : ((List.finRange n).map fun _ : Fin n ↦ (1 + (1 + 1) : ℕ)).sum = 3 * n := by
    rw [sum_map_const_parts, List.length_finRange]
  have h2 : ((distinctElits P).map fun _ ↦ (1 + (1 + 1) : ℕ)).sum =
      3 * (distinctElits P).length :=
    sum_map_const_parts _ 3
  omega

/-- Sub-program `Π'_guess` (lines 641–646). -/
def guessRules : List (RedNGRule A) :=
  [⟨[ngGuess (.var .litArg) (bitTerm true), ngGuess (.var .litArg) (bitTerm false)],
    [ngElit (.var .litArg)],
    []⟩]

/-- Membership characterization for `guessRules`. -/
theorem mem_guessRules_iff (r : RedNGRule A) :
    r ∈ (guessRules (A := A)) ↔
      r = ⟨[ngGuess (.var .litArg) (bitTerm true), ngGuess (.var .litArg) (bitTerm false)],
        [ngElit (.var .litArg)], []⟩ := by
  simp [guessRules]

/-- Every rule in `guessRules` has maximum predicate arity at most 3. -/
theorem guessRules_arity_le : ∀ r ∈ (guessRules (A := A)), r.maxArity ≤ 3 := by
  intro r hr
  rw [mem_guessRules_iff] at hr
  subst hr
  rw [NGRule.maxArity_le_iff]
  intro a ha
  simp only [NGRule.atoms_mk, List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  rcases ha with (rfl | rfl) | rfl <;> simp

/-- Exact total syntactic size of `guessRules`. -/
theorem guessRules_rules_size : ((guessRules (A := A)).map NGRule.size).sum = 9 := by
  simp [guessRules]

/-- Sub-program `Π'_{check_1}` — literal version (lines 752–762). -/
def check1RulesLiteral (e : Fin n ≃ A) (P : ELP A) : List (RedNGRule A) :=
  [⟨hValHead .check1, [ngAtom (.var .atomArg)], []⟩] ++
  ((P.rules.zipIdx).map fun ⟨r, idx⟩ ↦
    ⟨[], bValAtoms e .check1 ++ bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩) ++
  [⟨[], bRedAtoms e .check1 P, []⟩]

/-- Membership characterization for `check1RulesLiteral`. -/
theorem mem_check1RulesLiteral_iff (e : Fin n ≃ A) (P : ELP A) (r : RedNGRule A) :
    r ∈ check1RulesLiteral e P ↔
      r = ⟨hValHead .check1, [ngAtom (.var .atomArg)], []⟩ ∨
      (∃ p ∈ P.rules.zipIdx,
        r = ⟨[], bValAtoms e .check1 ++ bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1, []⟩) ∨
      r = ⟨[], bRedAtoms e .check1 P, []⟩ := by
  simp only [check1RulesLiteral, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, eq_comm]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Syntactic size decomposition of `check1RulesLiteral`. -/
theorem check1RulesLiteral_rules_size (e : Fin n ≃ A) (P : ELP A) :
    ((check1RulesLiteral e P).map NGRule.size).sum =
      9 +
      ((P.rules.zipIdx).map fun p ↦
        1 + (((bValAtoms e .check1).map NGAtom.size).sum +
          ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)).sum +
      (1 + ((bRedAtoms e .check1 P).map NGAtom.size).sum) := by
  simp [check1RulesLiteral, hValHead_atomsSize, List.map_map, Function.comp_def]
  omega

/-- Sub-program `Π'_{check_1}` — linear-size repaired version using rule-scoped `B_val^{C, r}`. -/
def check1RulesRepaired (e : Fin n ≃ A) (P : ELP A) : List (RedNGRule A) :=
  [⟨hValHead .check1, [ngAtom (.var .atomArg)], []⟩] ++
  ((P.rules.zipIdx).map fun ⟨r, idx⟩ ↦
    ⟨[], bValRuleAtoms .check1 r ++ bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩) ++
  [⟨[], bRedAtoms e .check1 P, []⟩]

/-- Membership characterization for `check1RulesRepaired`. -/
theorem mem_check1RulesRepaired_iff (e : Fin n ≃ A) (P : ELP A) (r : RedNGRule A) :
    r ∈ check1RulesRepaired e P ↔
      r = ⟨hValHead .check1, [ngAtom (.var .atomArg)], []⟩ ∨
      (∃ p ∈ P.rules.zipIdx,
        r = ⟨[], bValRuleAtoms .check1 p.1 ++
          bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1, []⟩) ∨
      r = ⟨[], bRedAtoms e .check1 P, []⟩ := by
  simp only [check1RulesRepaired, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, eq_comm]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- Syntactic size decomposition of `check1RulesRepaired`. -/
theorem check1RulesRepaired_rules_size (e : Fin n ≃ A) (P : ELP A) :
    ((check1RulesRepaired e P).map NGRule.size).sum =
      9 +
      ((P.rules.zipIdx).map fun p ↦
        1 + (((bValRuleAtoms .check1 p.1).map NGAtom.size).sum +
          ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)).sum +
      (1 + ((bRedAtoms e .check1 P).map NGAtom.size).sum) := by
  simp [check1RulesRepaired, hValHead_atomsSize, List.map_map, Function.comp_def]
  omega

/-- Sub-program `Π'_{check_2}` — literal version with unconditional fact `v_ℓ(a, η)` and full
`B_val^ℓ` (lines 784–796). -/
def check2RulesLiteral [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) : List (RedNGRule A) :=
  (distinctElits P).flatMap fun el ↦
    let ctx := RedCtx.check2 el
    [⟨hValHead ctx,
      [ngAtom (.var .atomArg), ngGuess (.const (.lit el.lit)) (bitTerm true)],
      []⟩,
     ngFact (ngVal ctx (.const (.atom el.atom)) (bitTerm (falsifyingBit el)))] ++
    ((P.rules.zipIdx).map fun ⟨r, idx⟩ ↦
      ⟨[], bValAtoms e ctx ++ bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩) ++
    [⟨[], bRedAtoms e ctx P, []⟩]

/-- Membership characterization for `check2RulesLiteral`. -/
theorem mem_check2RulesLiteral_iff [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) (r : RedNGRule A) :
    r ∈ check2RulesLiteral e P ↔
      ∃ el ∈ distinctElits P,
        let ctx := RedCtx.check2 el
        r = ⟨hValHead ctx,
              [ngAtom (.var .atomArg), ngGuess (.const (.lit el.lit)) (bitTerm true)], []⟩ ∨
        r = ngFact (ngVal ctx (.const (.atom el.atom)) (bitTerm (falsifyingBit el))) ∨
        (∃ p ∈ P.rules.zipIdx,
          r = ⟨[], bValAtoms e ctx ++ bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1, []⟩) ∨
        r = ⟨[], bRedAtoms e ctx P, []⟩ := by
  simp only [check2RulesLiteral, List.mem_flatMap, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, eq_comm]
  constructor
  · rintro ⟨el, hel, ((h1 | h2) | h3) | h4⟩
    · exact ⟨el, hel, Or.inl h1⟩
    · exact ⟨el, hel, Or.inr (Or.inl h2)⟩
    · exact ⟨el, hel, Or.inr (Or.inr (Or.inl h3))⟩
    · exact ⟨el, hel, Or.inr (Or.inr (Or.inr h4))⟩
  · rintro ⟨el, hel, h1 | h2 | h3 | h4⟩
    · exact ⟨el, hel, Or.inl (Or.inl (Or.inl h1))⟩
    · exact ⟨el, hel, Or.inl (Or.inl (Or.inr h2))⟩
    · exact ⟨el, hel, Or.inl (Or.inr h3)⟩
    · exact ⟨el, hel, Or.inr h4⟩

/-- Syntactic size decomposition of `check2RulesLiteral`. -/
theorem check2RulesLiteral_rules_size [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ((check2RulesLiteral e P).map NGRule.size).sum =
      ((distinctElits P).map fun el ↦
        let ctx := RedCtx.check2 el
        16 +
        ((P.rules.zipIdx).map fun p ↦
          1 + (((bValAtoms e ctx).map NGAtom.size).sum +
            ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum)).sum +
        (1 + ((bRedAtoms e ctx P).map NGAtom.size).sum)).sum := by
  rw [check2RulesLiteral, sum_map_flatMap_parts]
  congr 1
  apply List.map_congr_left
  intro el _
  simp [hValHead_atomsSize, List.map_map, Function.comp_def]
  omega

/-- Sub-program `Π'_{check_2}` — repaired version conditioning `v_ℓ(a, η) ← g(ℓ, 1)`, scoping
per-rule checks to `B_val^{ℓ, r}`, and guarding per-rule/reduct constraints by `g(ℓ, 1)`. -/
def check2RulesRepaired [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) : List (RedNGRule A) :=
  (distinctElits P).flatMap fun el ↦
    let ctx := RedCtx.check2 el
    let gGuard := ngGuess (.const (.lit el.lit)) (bitTerm true)
    [⟨hValHead ctx, [ngAtom (.var .atomArg), gGuard], []⟩,
     ⟨[ngVal ctx (.const (.atom el.atom)) (bitTerm (falsifyingBit el))], [gGuard], []⟩] ++
    ((P.rules.zipIdx).map fun ⟨r, idx⟩ ↦
      ⟨[], gGuard :: (bValRuleAtoms ctx r ++
        bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r), []⟩) ++
    [⟨[], gGuard :: bRedAtoms e ctx P, []⟩]

/-- Membership characterization for `check2RulesRepaired`. -/
theorem mem_check2RulesRepaired_iff [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) (r : RedNGRule A) :
    r ∈ check2RulesRepaired e P ↔
      ∃ el ∈ distinctElits P,
        let ctx := RedCtx.check2 el
        let gGuard := ngGuess (.const (.lit el.lit)) (bitTerm true)
        r = ⟨hValHead ctx, [ngAtom (.var .atomArg), gGuard], []⟩ ∨
        r = ⟨[ngVal ctx (.const (.atom el.atom)) (bitTerm (falsifyingBit el))], [gGuard], []⟩ ∨
        (∃ p ∈ P.rules.zipIdx,
          r = ⟨[], gGuard :: (bValRuleAtoms ctx p.1 ++
            bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1), []⟩) ∨
        r = ⟨[], gGuard :: bRedAtoms e ctx P, []⟩ := by
  simp only [check2RulesRepaired, List.mem_flatMap, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, eq_comm]
  constructor
  · rintro ⟨el, hel, ((h1 | h2) | h3) | h4⟩
    · exact ⟨el, hel, Or.inl h1⟩
    · exact ⟨el, hel, Or.inr (Or.inl h2)⟩
    · exact ⟨el, hel, Or.inr (Or.inr (Or.inl h3))⟩
    · exact ⟨el, hel, Or.inr (Or.inr (Or.inr h4))⟩
  · rintro ⟨el, hel, h1 | h2 | h3 | h4⟩
    · exact ⟨el, hel, Or.inl (Or.inl (Or.inl h1))⟩
    · exact ⟨el, hel, Or.inl (Or.inl (Or.inr h2))⟩
    · exact ⟨el, hel, Or.inl (Or.inr h3)⟩
    · exact ⟨el, hel, Or.inr h4⟩

/-- Syntactic size decomposition of `check2RulesRepaired`. -/
theorem check2RulesRepaired_rules_size [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ((check2RulesRepaired e P).map NGRule.size).sum =
      ((distinctElits P).map fun el ↦
        let ctx := RedCtx.check2 el
        19 +
        ((P.rules.zipIdx).map fun p ↦
          1 + (3 + (((bValRuleAtoms ctx p.1).map NGAtom.size).sum +
            ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum))).sum +
        (1 + (3 + ((bRedAtoms e ctx P).map NGAtom.size).sum))).sum := by
  rw [check2RulesRepaired, sum_map_flatMap_parts]
  congr 1
  apply List.map_congr_left
  intro el _
  simp [hValHead_atomsSize, List.map_map, Function.comp_def]
  omega

/-- Body of the final saturation rule (Rule 7) in `Π'_{check_3}` (lines 843–852). -/
def check3ElitSatBody [DecidableEq A] (P : ELP A) : List (RedNGAtom A) :=
  (distinctElits P).flatMap fun el ↦
    if el.isPos then
      [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
       ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
       ngOr (.var (.c3N el)) (.var (.c3X el)) (bitTerm true)]
    else
      [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
       ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
       ngOr (.var (.c3N el)) (.oneSub (.var (.c3X el))) (bitTerm true)]

/-- Membership characterization for `check3ElitSatBody`. -/
theorem mem_check3ElitSatBody_iff [DecidableEq A] (P : ELP A) (a : RedNGAtom A) :
    a ∈ check3ElitSatBody P ↔
      ∃ el ∈ distinctElits P,
        a = ngGuess (.const (.lit el.lit)) (.var (.c3N el)) ∨
        a = ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)) ∨
        (el.isPos = true ∧ a = ngOr (.var (.c3N el)) (.var (.c3X el)) (bitTerm true)) ∨
        (el.isPos = false ∧
          a = ngOr (.var (.c3N el)) (.oneSub (.var (.c3X el))) (bitTerm true)) := by
  simp only [check3ElitSatBody, List.mem_flatMap]
  constructor
  · rintro ⟨el, hel, h⟩
    cases hp : el.isPos
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨el, hel, Or.inl rfl⟩
      · exact ⟨el, hel, Or.inr (Or.inl rfl)⟩
      · exact ⟨el, hel, Or.inr (Or.inr (Or.inr ⟨hp, rfl⟩))⟩
    · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨el, hel, Or.inl rfl⟩
      · exact ⟨el, hel, Or.inr (Or.inl rfl)⟩
      · exact ⟨el, hel, Or.inr (Or.inr (Or.inl ⟨hp, rfl⟩))⟩
  · rintro ⟨el, hel, h⟩
    refine ⟨el, hel, ?_⟩
    cases hp : el.isPos
    · rcases h with rfl | rfl | ⟨h1, rfl⟩ | ⟨_, rfl⟩
      · simp
      · simp
      · simp [hp] at h1
      · simp
    · rcases h with rfl | rfl | ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · simp
      · simp
      · simp
      · simp [hp] at h1

/-- Every atom in `check3ElitSatBody` has arity at most 3. -/
theorem check3ElitSatBody_arity_le [DecidableEq A] (P : ELP A) :
    ∀ a ∈ check3ElitSatBody P, a.arity ≤ 3 := by
  intro a ha
  obtain ⟨el, _, rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := (mem_check3ElitSatBody_iff P a).1 ha <;> simp

/-- Syntactic size upper bound of `check3ElitSatBody`. -/
theorem check3ElitSatBody_atomsSize_le [DecidableEq A] (P : ELP A) :
    ((check3ElitSatBody P).map NGAtom.size).sum ≤ 11 * (distinctElits P).length := by
  rw [check3ElitSatBody, sum_map_flatMap_parts]
  have haux : ∀ l : List (EpistemicLit A),
      (l.map fun el ↦
        ((if el.isPos = true then
          [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
           ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
           ngOr (.var (.c3N el)) (.var (.c3X el)) (bitTerm true)]
        else
          [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
           ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
           ngOr (.var (.c3N el)) (.oneSub (.var (.c3X el))) (bitTerm true)]).map
            NGAtom.size).sum).sum ≤ 11 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons el rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hel : ((if el.isPos = true then
          [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
           ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
           ngOr (.var (.c3N el)) (.var (.c3X el)) (bitTerm true)]
        else
          [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
           ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
           ngOr (.var (.c3N el)) (.oneSub (.var (.c3X el))) (bitTerm true)]).map
            NGAtom.size).sum ≤ 11 := by
        cases hpos : el.isPos <;> simp
      omega
  exact haux (distinctElits P)

/-- Evaluation of `check3ElitSatBody` into a target set `I`. -/
theorem exists_mapM_eval_check3ElitSatBody_subset_iff [DecidableEq A] (P : ELP A)
    (θ : RedVar A → RedDom A) (I : Set (RedGroundAtom A)) :
    (∃ gs, (check3ElitSatBody P).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧
        ∀ g ∈ gs, g ∈ I) ↔
      ∀ el ∈ distinctElits P,
        (⟨.g, [.lit el.lit, θ (.c3N el)]⟩ : RedGroundAtom A) ∈ I ∧
        (⟨.v .check3, [.atom el.atom, θ (.c3X el)]⟩ : RedGroundAtom A) ∈ I ∧
        (if el.isPos then
          (⟨.or, [θ (.c3N el), θ (.c3X el), .bit true]⟩ : RedGroundAtom A) ∈ I
        else
          ∃ d : RedDom A,
            (NGTerm.oneSub (.var (.c3X el))).eval RedDom.ofBit RedDom.asBit θ = some d ∧
            (⟨.or, [θ (.c3N el), d, .bit true]⟩ : RedGroundAtom A) ∈ I) := by
  let f : EpistemicLit A → List (RedNGAtom A) := fun el ↦
    if el.isPos then
      [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
       ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
       ngOr (.var (.c3N el)) (.var (.c3X el)) (bitTerm true)]
    else
      [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
       ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
       ngOr (.var (.c3N el)) (.oneSub (.var (.c3X el))) (bitTerm true)]
  have haux : ∀ l : List (EpistemicLit A),
      (∃ gs, (l.flatMap f).mapM
          (NGAtom.eval RedDom.ofBit RedDom.asBit θ) = some gs ∧ ∀ g ∈ gs, g ∈ I) ↔
        ∀ el ∈ l,
          (⟨.g, [.lit el.lit, θ (.c3N el)]⟩ : RedGroundAtom A) ∈ I ∧
          (⟨.v .check3, [.atom el.atom, θ (.c3X el)]⟩ : RedGroundAtom A) ∈ I ∧
          (if el.isPos then
            (⟨.or, [θ (.c3N el), θ (.c3X el), .bit true]⟩ : RedGroundAtom A) ∈ I
          else
            ∃ d : RedDom A,
              (NGTerm.oneSub (.var (.c3X el))).eval RedDom.ofBit RedDom.asBit θ = some d ∧
              (⟨.or, [θ (.c3N el), d, .bit true]⟩ : RedGroundAtom A) ∈ I) := by
    intro l
    induction l with
    | nil => simp
    | cons el rest ih =>
      simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp]
      have h1 := eval_ngGuess_of_eval (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.lit el.lit))
        (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ (.c3N el))
      have h2 := eval_ngVal_of_eval (ctx := .check3)
        (NGTerm.eval_const RedDom.ofBit RedDom.asBit θ (.atom el.atom))
        (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ (.c3X el))
      cases hp : el.isPos
      · have hfel : f el =
            [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
             ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
             ngOr (.var (.c3N el)) (.oneSub (.var (.c3X el))) (bitTerm true)] := by
          simp [f, hp]
        rw [hfel]
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.mapM_cons, h1, h2, Option.bind_eq_bind, Option.bind_some]
        cases hdx : (NGTerm.oneSub (.var (.c3X el))).eval RedDom.ofBit RedDom.asBit θ with
        | none =>
          have h3 : (ngOr (.var (.c3N el)) (.oneSub (.var (.c3X el))) (bitTerm true)).eval
              RedDom.ofBit RedDom.asBit θ = none := by
            cases h3' : (ngOr (.var (.c3N el)) (.oneSub (.var (.c3X el))) (bitTerm true)).eval
                RedDom.ofBit RedDom.asBit θ with
            | none => rfl
            | some g =>
              have ⟨_, hargs⟩ := (NGAtom.eval_eq_some_iff ..).1 h3'
              simp [hdx] at hargs
          simp [h3]
        | some d =>
          have h3 := eval_ngOr_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ (.c3N el))
            hdx (eval_bitTerm θ true)
          simp only [h3, Option.bind_some, Option.pure_def]
          constructor
          · rintro ⟨gs, hgs, hgsI⟩
            cases hrest : (rest.flatMap f).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) with
            | none => rw [hrest] at hgs; simp at hgs
            | some gs2 =>
              rw [hrest] at hgs
              have hEq : _ = gs := Option.some.inj (by simpa using hgs)
              subst hEq
              refine ⟨⟨hgsI _ (by simp), hgsI _ (by simp), d, rfl, hgsI _ (by simp)⟩,
                ih.1 ⟨gs2, hrest, fun g hg ↦ hgsI g (by simp [hg])⟩⟩
          · rintro ⟨⟨hg1, hg2, d', hd', hg3⟩, hrest⟩
            obtain rfl : d = d' := Option.some.inj hd'
            obtain ⟨gs2, hgs2, hgs2I⟩ := ih.2 hrest
            refine ⟨⟨.g, [.lit el.lit, θ (.c3N el)]⟩ ::
              ⟨.v .check3, [.atom el.atom, θ (.c3X el)]⟩ ::
              ⟨.or, [θ (.c3N el), d, .bit true]⟩ :: gs2, by rw [hgs2]; rfl, fun g hg ↦ ?_⟩
            simp only [List.mem_cons] at hg
            rcases hg with rfl | rfl | rfl | hg2'
            · exact hg1
            · exact hg2
            · exact hg3
            · exact hgs2I g hg2'
      · have hfel : f el =
            [ngGuess (.const (.lit el.lit)) (.var (.c3N el)),
             ngVal .check3 (.const (.atom el.atom)) (.var (.c3X el)),
             ngOr (.var (.c3N el)) (.var (.c3X el)) (bitTerm true)] := by
          simp [f, hp]
        rw [hfel]
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.mapM_cons, h1, h2,
          Option.bind_eq_bind, Option.bind_some]
        have h3 := eval_ngOr_of_eval (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ (.c3N el))
          (NGTerm.eval_var RedDom.ofBit RedDom.asBit θ (.c3X el)) (eval_bitTerm θ true)
        simp only [h3, Option.bind_some, Option.pure_def]
        constructor
        · rintro ⟨gs, hgs, hgsI⟩
          cases hrest : (rest.flatMap f).mapM (NGAtom.eval RedDom.ofBit RedDom.asBit θ) with
          | none => rw [hrest] at hgs; simp at hgs
          | some gs2 =>
            rw [hrest] at hgs
            have hEq : _ = gs := Option.some.inj (by simpa using hgs)
            subst hEq
            refine ⟨⟨hgsI _ (by simp), hgsI _ (by simp), hgsI _ (by simp)⟩,
              ih.1 ⟨gs2, hrest, fun g hg ↦ hgsI g (by simp [hg])⟩⟩
        · rintro ⟨⟨hg1, hg2, hg3⟩, hrest⟩
          obtain ⟨gs2, hgs2, hgs2I⟩ := ih.2 hrest
          refine ⟨⟨.g, [.lit el.lit, θ (.c3N el)]⟩ ::
            ⟨.v .check3, [.atom el.atom, θ (.c3X el)]⟩ ::
            ⟨.or, [θ (.c3N el), θ (.c3X el), .bit true]⟩ :: gs2, by rw [hgs2]; rfl, fun g hg ↦ ?_⟩
          simp only [List.mem_cons] at hg
          rcases hg with rfl | rfl | rfl | hg2'
          · exact hg1
          · exact hg2
          · exact hg3
          · exact hgs2I g hg2'
  exact haux (distinctElits P)

/-- Sub-program `Π'_{check_3}` — literal version (lines 810–852). -/
def check3RulesLiteral [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) : List (RedNGRule A) :=
  [⟨hValHead .check3, [ngAtom (.var .atomArg)], []⟩,
   ⟨[ngVal .check3 (.var .atomArg) (bitTerm false)], [ngSat, ngAtom (.var .atomArg)], []⟩,
   ⟨[ngVal .check3 (.var .atomArg) (bitTerm true)], [ngSat, ngAtom (.var .atomArg)], []⟩,
   ⟨[], [], [ngSat]⟩] ++
  ((P.rules.zipIdx).map fun ⟨r, idx⟩ ↦
    ⟨[ngSat], bValAtoms e .check3 ++ bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩) ++
  [⟨[ngSat], bRedAtoms e .check3 P, []⟩,
   ⟨[ngSat], check3ElitSatBody P, []⟩]

/-- Membership characterization for `check3RulesLiteral`. -/
theorem mem_check3RulesLiteral_iff [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) (r : RedNGRule A) :
    r ∈ check3RulesLiteral e P ↔
      r = ⟨hValHead .check3, [ngAtom (.var .atomArg)], []⟩ ∨
      r = ⟨[ngVal .check3 (.var .atomArg) (bitTerm false)], [ngSat, ngAtom (.var .atomArg)], []⟩ ∨
      r = ⟨[ngVal .check3 (.var .atomArg) (bitTerm true)], [ngSat, ngAtom (.var .atomArg)], []⟩ ∨
      r = ⟨[], [], [ngSat]⟩ ∨
      (∃ p ∈ P.rules.zipIdx,
        r = ⟨[ngSat], bValAtoms e .check3 ++
          bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1, []⟩) ∨
      r = ⟨[ngSat], bRedAtoms e .check3 P, []⟩ ∨
      r = ⟨[ngSat], check3ElitSatBody P, []⟩ := by
  simp only [check3RulesLiteral, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, eq_comm]
  constructor
  · rintro (((h1 | h2 | h3 | h4) | h5) | (h6 | h7))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
  · rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h3))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h4))))
    · exact Or.inl (Or.inr h5)
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr h7)

/-- Syntactic size decomposition of `check3RulesLiteral`. -/
theorem check3RulesLiteral_rules_size [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ((check3RulesLiteral e P).map NGRule.size).sum =
      25 +
      ((P.rules.zipIdx).map fun p ↦
        1 + (1 + (((bValAtoms e .check3).map NGAtom.size).sum +
          ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum))).sum +
      (2 + ((bRedAtoms e .check3 P).map NGAtom.size).sum) +
      (2 + ((check3ElitSatBody P).map NGAtom.size).sum) := by
  simp [check3RulesLiteral, hValHead_atomsSize, List.map_map, Function.comp_def]
  omega

/-- Sub-program `Π'_{check_3}` — linear-size repaired version using rule-scoped
`B_val^{check_3, r}`. -/
def check3RulesRepaired [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) : List (RedNGRule A) :=
  [⟨hValHead .check3, [ngAtom (.var .atomArg)], []⟩,
   ⟨[ngVal .check3 (.var .atomArg) (bitTerm false)], [ngSat, ngAtom (.var .atomArg)], []⟩,
   ⟨[ngVal .check3 (.var .atomArg) (bitTerm true)], [ngSat, ngAtom (.var .atomArg)], []⟩,
   ⟨[], [], [ngSat]⟩] ++
  ((P.rules.zipIdx).map fun ⟨r, idx⟩ ↦
    ⟨[ngSat], bValRuleAtoms .check3 r ++ bSatAtoms idx RedVar.x RedVar.x (bitTerm false) r, []⟩) ++
  [⟨[ngSat], bRedAtoms e .check3 P, []⟩,
   ⟨[ngSat], check3ElitSatBody P, []⟩]

/-- Membership characterization for `check3RulesRepaired`. -/
theorem mem_check3RulesRepaired_iff [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) (r : RedNGRule A) :
    r ∈ check3RulesRepaired e P ↔
      r = ⟨hValHead .check3, [ngAtom (.var .atomArg)], []⟩ ∨
      r = ⟨[ngVal .check3 (.var .atomArg) (bitTerm false)], [ngSat, ngAtom (.var .atomArg)], []⟩ ∨
      r = ⟨[ngVal .check3 (.var .atomArg) (bitTerm true)], [ngSat, ngAtom (.var .atomArg)], []⟩ ∨
      r = ⟨[], [], [ngSat]⟩ ∨
      (∃ p ∈ P.rules.zipIdx,
        r = ⟨[ngSat], bValRuleAtoms .check3 p.1 ++
          bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1, []⟩) ∨
      r = ⟨[ngSat], bRedAtoms e .check3 P, []⟩ ∨
      r = ⟨[ngSat], check3ElitSatBody P, []⟩ := by
  simp only [check3RulesRepaired, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, eq_comm]
  constructor
  · rintro (((h1 | h2 | h3 | h4) | h5) | (h6 | h7))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
  · rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h2)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h3))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h4))))
    · exact Or.inl (Or.inr h5)
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr h7)

/-- Syntactic size decomposition of `check3RulesRepaired`. -/
theorem check3RulesRepaired_rules_size [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    ((check3RulesRepaired e P).map NGRule.size).sum =
      25 +
      ((P.rules.zipIdx).map fun p ↦
        1 + (1 + (((bValRuleAtoms .check3 p.1).map NGAtom.size).sum +
          ((bSatAtoms p.2 RedVar.x RedVar.x (bitTerm false) p.1).map NGAtom.size).sum))).sum +
      (2 + ((bRedAtoms e .check3 P).map NGAtom.size).sum) +
      (2 + ((check3ElitSatBody P).map NGAtom.size).sum) := by
  simp [check3RulesRepaired, hValHead_atomsSize, List.map_map, Function.comp_def]
  omega

/-- The verbatim five-part single-shot reduction `Π'` from Section 3.1 (lines 610–853). -/
def reduceLiteral [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) : RedNGProgram A :=
  { rules :=
      factsRules e P ++ guessRules ++
      check1RulesLiteral e P ++ check2RulesLiteral e P ++ check3RulesLiteral e P }

/-- Structure projection for the rules of `reduceLiteral`. -/
theorem reduceLiteral_rules [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    (reduceLiteral e P).rules =
      factsRules e P ++ guessRules ++
      check1RulesLiteral e P ++ check2RulesLiteral e P ++ check3RulesLiteral e P := by rfl

/-- Syntactic size decomposition of `reduceLiteral`. -/
theorem reduceLiteral_size [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    (reduceLiteral e P).size =
      ((factsRules e P).map NGRule.size).sum +
      ((guessRules (A := A)).map NGRule.size).sum +
      ((check1RulesLiteral e P).map NGRule.size).sum +
      ((check2RulesLiteral e P).map NGRule.size).sum +
      ((check3RulesLiteral e P).map NGRule.size).sum := by
  simp only [reduceLiteral, NGProgram.size_mk, List.map_append, List.sum_append]

/-- The repaired five-part single-shot reduction `Π'` conditioning `v_ℓ(a, η) ← g(ℓ, 1)` and
scoping per-rule model-check extractions to `atoms(r)`. -/
def reduceRepaired [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) : RedNGProgram A :=
  { rules :=
      factsRules e P ++ guessRules ++
      check1RulesRepaired e P ++ check2RulesRepaired e P ++ check3RulesRepaired e P }

/-- Structure projection for the rules of `reduceRepaired`. -/
theorem reduceRepaired_rules [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    (reduceRepaired e P).rules =
      factsRules e P ++ guessRules ++
      check1RulesRepaired e P ++ check2RulesRepaired e P ++ check3RulesRepaired e P := by rfl

/-- Syntactic size decomposition of `reduceRepaired`. -/
theorem reduceRepaired_size [DecidableEq A] (e : Fin n ≃ A) (P : ELP A) :
    (reduceRepaired e P).size =
      ((factsRules e P).map NGRule.size).sum +
      ((guessRules (A := A)).map NGRule.size).sum +
      ((check1RulesRepaired e P).map NGRule.size).sum +
      ((check2RulesRepaired e P).map NGRule.size).sum +
      ((check3RulesRepaired e P).map NGRule.size).sum := by
  simp only [reduceRepaired, NGProgram.size_mk, List.map_append, List.sum_append]

/-- Grounding of a reduction non-ground program over `RedDom A`. -/
def RedNGProgram.groundRed (prog : RedNGProgram A) : AspProgram (RedGroundAtom A) :=
  prog.ground RedDom.ofBit RedDom.asBit

/-- Model characterization for `RedNGProgram.groundRed`. -/
theorem RedNGProgram.mem_groundRed_models_iff (prog : RedNGProgram A)
    (M : Set (RedGroundAtom A)) :
    M ∈ prog.groundRed.models ↔
      ∀ r ∈ prog.rules, ∀ (θ : RedVar A → RedDom A) (gr : AspRule (RedGroundAtom A)),
        r.groundWith RedDom.ofBit RedDom.asBit θ = some gr → gr.IsModel M :=
  NGProgram.mem_ground_models_iff RedDom.ofBit RedDom.asBit prog M

/-- GL-reduct model characterization for `RedNGProgram.groundRed`. -/
theorem RedNGProgram.mem_groundRed_glReduct_models_iff (prog : RedNGProgram A)
    (I N : Set (RedGroundAtom A)) :
    N ∈ (prog.groundRed.glReduct I).models ↔
      ∀ r ∈ prog.rules, ∀ (θ : RedVar A → RedDom A) (gr : AspRule (RedGroundAtom A)),
        r.groundWith RedDom.ofBit RedDom.asBit θ = some gr →
          (∀ a ∈ gr.negBody, a ∉ I) → (∀ a ∈ gr.posBody, a ∈ N) → ∃ a ∈ gr.head, a ∈ N :=
  NGProgram.mem_ground_glReduct_models_iff RedDom.ofBit RedDom.asBit prog I N

end SubPrograms

end Papers.arxiv_2001_01089
