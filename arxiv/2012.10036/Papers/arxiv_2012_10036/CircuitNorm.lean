module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Suman Kalyan Maity, Sourav
   Medya, Arlei Silva, "Network Robustness via Global k-cores", arXiv:2012.10036,
   https://arxiv.org/abs/2012.10036. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Kleene
public import CslibFrontier.Computability.Circuit.Encoding.Layer
public import CslibFrontier.Computability.Circuit.Weft
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Static-Depth Normalization of Weft-`≤ 2` Boolean Circuits

Normalizes any unbounded fan-in Boolean circuit of weft `≤ 2` and fixed depth `d` into an
equivalent disjunction of `Π_{2, 2^d}` formulas (`OrPi2`) in polynomial time, supporting the
`W[2]`-hardness proof for unweighted `SetCover` in `SetCoverW2Hard.lean`.
-/

public section

namespace Papers.arxiv_2012_10036

open Cslib.Circuits Cslib.Circuits.Boolean.Unbounded
open Turing.MultiTapeTM

/-! ### Static-Depth Normalization of Weft-`≤ 2` Circuits -/

section Normalization

/-- A propositional literal `(variable, polarity)`. -/
abbrev Lit := ℕ × Bool
/-- A conjunction (term) of literals. -/
abbrev Term := List Lit
/-- A DNF clause (disjunction of terms). -/
abbrev Clause := List Term
/-- A `Π₂` formula (conjunction of DNF clauses). -/
abbrev Pi2 := List Clause
/-- A disjunction of `Π₂` formulas. -/
abbrev OrPi2 := List Pi2

/-- Encoding of `Lit`. -/
abbrev encLit : Lit ↪ List Bool := encPair encNat encBool
/-- Encoding of `Term`. -/
abbrev encTerm : Term ↪ List Bool := encList encLit
/-- Encoding of `Clause`. -/
abbrev encClause : Clause ↪ List Bool := encList encTerm
/-- Encoding of `Pi2`. -/
abbrev encPi2 : Pi2 ↪ List Bool := encList encClause
/-- Encoding of `OrPi2`. -/
abbrev encOrPi2 : OrPi2 ↪ List Bool := encList encPi2

/-- Evaluate a literal under assignment `x`. -/
@[expose] def evalLit (x : ℕ → Bool) (l : Lit) : Bool := x l.1 == l.2
/-- Evaluate a conjunction of literals under `x`. -/
@[expose] def evalTerm (x : ℕ → Bool) (t : Term) : Bool := t.all (evalLit x)
/-- Evaluate a DNF clause under `x`. -/
@[expose] def evalClause (x : ℕ → Bool) (cl : Clause) : Bool := cl.any (evalTerm x)
/-- Evaluate a `Π₂` formula under `x`. -/
@[expose] def evalPi2 (x : ℕ → Bool) (p : Pi2) : Bool := p.all (evalClause x)
/-- Evaluate a disjunction of `Π₂` formulas under `x`. -/
@[expose] def evalOrPi2 (x : ℕ → Bool) (f : OrPi2) : Bool := f.any (evalPi2 x)

/-- Truth condition for `evalLit`. -/
theorem evalLit_eq_true (x : ℕ → Bool) (l : Lit) : evalLit x l = true ↔ x l.1 = l.2 :=
  beq_iff_eq

/-- Cons reduction for `evalTerm`. -/
theorem evalTerm_cons (x : ℕ → Bool) (l : Lit) (rest : Term) :
    evalTerm x (l :: rest) = (evalLit x l && evalTerm x rest) := rfl

/-- Truth condition for `evalTerm`. -/
theorem evalTerm_eq_true (x : ℕ → Bool) (t : Term) :
    evalTerm x t = true ↔ ∀ l ∈ t, evalLit x l = true :=
  List.all_eq_true

/-- Truth condition for `evalClause`. -/
theorem evalClause_eq_true (x : ℕ → Bool) (cl : Clause) :
    evalClause x cl = true ↔ ∃ t ∈ cl, evalTerm x t = true :=
  List.any_eq_true

/-- Truth condition for `evalPi2`. -/
theorem evalPi2_eq_true (x : ℕ → Bool) (p : Pi2) :
    evalPi2 x p = true ↔ ∀ cl ∈ p, evalClause x cl = true :=
  List.all_eq_true

/-- Truth condition for `evalOrPi2`. -/
theorem evalOrPi2_eq_true (x : ℕ → Bool) (f : OrPi2) :
    evalOrPi2 x f = true ↔ ∃ p ∈ f, evalPi2 x p = true :=
  List.any_eq_true

/-- Distributing concatenation across two lists of lists. -/
private def crossAppend {α : Type*} (a b : List (List α)) : List (List α) :=
  a.flatMap fun u => b.map fun v => u ++ v

private lemma evalClause_append (x : ℕ → Bool) (a b : Clause) :
    evalClause x (a ++ b) = (evalClause x a || evalClause x b) := by
  simp [evalClause, List.any_append]

private lemma evalClause_crossAppend (x : ℕ → Bool) (a b : Clause) :
    evalClause x (crossAppend a b) = (evalClause x a && evalClause x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalClause, crossAppend, evalTerm, List.any_eq_true, List.mem_flatMap, List.mem_map,
    Bool.and_eq_true]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, huv⟩
    rw [List.all_append, Bool.and_eq_true] at huv
    exact ⟨⟨u, hu, huv.1⟩, ⟨v, hv, huv.2⟩⟩
  · rintro ⟨⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, by rw [List.all_append, h1, h2]; rfl⟩

private lemma evalPi2_append (x : ℕ → Bool) (a b : Pi2) :
    evalPi2 x (a ++ b) = (evalPi2 x a && evalPi2 x b) := by
  simp [evalPi2, List.all_append]

private lemma evalPi2_crossAppend (x : ℕ → Bool) (a b : Pi2) :
    evalPi2 x (crossAppend a b) = (evalPi2 x a || evalPi2 x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalPi2, crossAppend, List.all_eq_true, List.mem_flatMap, List.mem_map,
    Bool.or_eq_true]
  constructor
  · intro h
    by_cases ha : ∀ c ∈ a, evalClause x c = true
    · exact Or.inl ha
    · refine Or.inr fun d hd => ?_
      push Not at ha
      obtain ⟨c, hc, hcf⟩ := ha
      have hcd := h (c ++ d) ⟨c, hc, d, hd, rfl⟩
      rw [evalClause_append, Bool.or_eq_true] at hcd
      exact hcd.resolve_left hcf
  · rintro (ha | hb) _ ⟨c, hc, d, hd, rfl⟩
    · rw [evalClause_append, ha c hc]; rfl
    · rw [evalClause_append, hb d hd]; simp

private lemma evalOrPi2_append (x : ℕ → Bool) (a b : OrPi2) :
    evalOrPi2 x (a ++ b) = (evalOrPi2 x a || evalOrPi2 x b) := by
  simp [evalOrPi2, List.any_append]

private lemma evalOrPi2_crossAppend (x : ℕ → Bool) (a b : OrPi2) :
    evalOrPi2 x (crossAppend a b) = (evalOrPi2 x a && evalOrPi2 x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalOrPi2, crossAppend, evalPi2, List.any_eq_true, List.mem_flatMap, List.mem_map,
    Bool.and_eq_true]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, huv⟩
    rw [List.all_append, Bool.and_eq_true] at huv
    exact ⟨⟨u, hu, huv.1⟩, ⟨v, hv, huv.2⟩⟩
  · rintro ⟨⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, by rw [List.all_append, h1, h2]; rfl⟩

private lemma computableInPolyTime_crossAppend {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {f g : γ → List (List α)}
    (hf : ComputableInPolyTime f encIn (encList (encList encA)))
    (hg : ComputableInPolyTime g encIn (encList (encList encA))) :
    ComputableInPolyTime (fun x => crossAppend (f x) (g x)) encIn (encList (encList encA)) := by
  unfold crossAppend
  refine ComputableInPolyTime.flatMapWithInput hf ?_
  refine ComputableInPolyTime.mapWithInput (hg.comp (ComputableInPolyTime.fst _ _)) ?_
  exact ComputableInPolyTime.listAppend' (by fun_prop) (by fun_prop)

private def isNotOp (op : Op) : Bool := op.toNat == 0
private def isAndOp (op : Op) : Bool := op.toNat % 2 == 1

private lemma isNotOp_eq (op : Op) :
    isNotOp op = match op with | .not => true | _ => false := by
  cases op <;> simp [isNotOp, Op.toNat]

private lemma isAndOp_eq (op : Op) :
    isAndOp op = match op with | .and _ => true | _ => false := by
  cases op with
  | not => simp [isAndOp, Op.toNat]
  | and m => simp [isAndOp, Op.toNat]
  | or m => simp [isAndOp, Op.toNat]

/-- Effective polarity-adjusted gate kind: `true` for conjunction, `false` for disjunction. -/
private def effAnd (op : Op) (pol : Bool) : Bool :=
  isAndOp op == pol

/-- Convert a weft-`0` wire of depth `≤ d` with polarity `pol` into a DNF (`Clause`) whose terms
each have at most `2 ^ d` literals. -/
private def toDNF : ℕ → ℕ → List (Op × List ℕ) → ℕ → Bool → Clause
  | 0, n, _, w, pol => if w < n then [[(w, pol)]] else []
  | d + 1, n, gates, w, pol =>
    if w < n then [[(w, pol)]]
    else
      let g := gates.getD (w - n) (.not, [])
      if isNotOp g.1 then toDNF d n gates (g.2.getD 0 0) (!pol)
      else if effAnd g.1 pol then
        if g.2.isEmpty then [[]]
        else if g.2.length == 1 then toDNF d n gates (g.2.getD 0 0) pol
        else crossAppend (toDNF d n gates (g.2.getD 0 0) pol)
          (toDNF d n gates (g.2.getD 1 0) pol)
      else
        if g.2.isEmpty then []
        else if g.2.length == 1 then toDNF d n gates (g.2.getD 0 0) pol
        else toDNF d n gates (g.2.getD 0 0) pol ++ toDNF d n gates (g.2.getD 1 0) pol

/-- Convert a weft-`≤ 1` wire of depth `≤ d` with polarity `pol` into a `Π_{2, 2^d}` formula
(`∧` of `∨` of terms of length `≤ 2 ^ d`). -/
private def toPi2 : ℕ → ℕ → List (Op × List ℕ) → ℕ → Bool → Pi2
  | 0, n, _, w, pol => if w < n then [[[(w, pol)]]] else [[]]
  | d + 1, n, gates, w, pol =>
    if w < n then [[[(w, pol)]]]
    else
      let g := gates.getD (w - n) (.not, [])
      if isNotOp g.1 then toPi2 d n gates (g.2.getD 0 0) (!pol)
      else if effAnd g.1 pol then
        if g.2.length ≤ 2 then
          if g.2.isEmpty then []
          else if g.2.length == 1 then toPi2 d n gates (g.2.getD 0 0) pol
          else toPi2 d n gates (g.2.getD 0 0) pol ++ toPi2 d n gates (g.2.getD 1 0) pol
        else g.2.map fun c => toDNF d n gates c pol
      else
        if g.2.length ≤ 2 then
          if g.2.isEmpty then [[]]
          else if g.2.length == 1 then toPi2 d n gates (g.2.getD 0 0) pol
          else crossAppend (toPi2 d n gates (g.2.getD 0 0) pol)
            (toPi2 d n gates (g.2.getD 1 0) pol)
        else [g.2.flatMap fun c => toDNF d n gates c pol]

/-- Convert a weft-`≤ 2` wire of depth `≤ d` with polarity `pol` into a disjunction (`OrPi2`) of
`Π_{2, 2^d}` formulas. -/
def toOrPi2 : ℕ → ℕ → List (Op × List ℕ) → ℕ → Bool → OrPi2
  | 0, n, _, w, pol => if w < n then [[[[(w, pol)]]]] else []
  | d + 1, n, gates, w, pol =>
    if w < n then [[[[(w, pol)]]]]
    else
      let g := gates.getD (w - n) (.not, [])
      if isNotOp g.1 then toOrPi2 d n gates (g.2.getD 0 0) (!pol)
      else if effAnd g.1 pol then
        if g.2.length ≤ 2 then
          if g.2.isEmpty then [[]]
          else if g.2.length == 1 then toOrPi2 d n gates (g.2.getD 0 0) pol
          else crossAppend (toOrPi2 d n gates (g.2.getD 0 0) pol)
            (toOrPi2 d n gates (g.2.getD 1 0) pol)
        else [g.2.flatMap fun c => toPi2 d n gates c pol]
      else
        if g.2.length ≤ 2 then
          if g.2.isEmpty then []
          else if g.2.length == 1 then toOrPi2 d n gates (g.2.getD 0 0) pol
          else toOrPi2 d n gates (g.2.getD 0 0) pol ++ toOrPi2 d n gates (g.2.getD 1 0) pol
        else g.2.map fun c => toPi2 d n gates c pol

private lemma term_len_toDNF (d n : ℕ) (gates : List (Op × List ℕ)) (w : ℕ)
    (pol : Bool) : ∀ t ∈ toDNF d n gates w pol, t.length ≤ 2 ^ d := by
  induction d generalizing w pol with
  | zero =>
    intro t ht
    simp only [toDNF] at ht
    split_ifs at ht with h
    · simp only [List.mem_singleton] at ht; subst ht; simp
    · simp at ht
  | succ d ih =>
    intro t ht
    simp only [toDNF] at ht
    split_ifs at ht
    · simp only [List.mem_singleton] at ht; subst ht
      exact Nat.one_le_two_pow
    · exact (ih _ _ t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp only [List.mem_singleton] at ht; subst ht; simp
    · exact (ih _ _ t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp only [crossAppend, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨u, hu, v, hv, rfl⟩ := ht
      have hu' := ih _ _ u hu
      have hv' := ih _ _ v hv
      simp only [List.length_append, Nat.pow_succ]
      omega
    · simp at ht
    · exact (ih _ _ t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · rcases List.mem_append.mp ht with ht | ht
      · exact (ih _ _ t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
      · exact (ih _ _ t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))

private lemma term_len_toPi2 (d n : ℕ) (gates : List (Op × List ℕ)) (w : ℕ)
    (pol : Bool) : ∀ cl ∈ toPi2 d n gates w pol, ∀ t ∈ cl, t.length ≤ 2 ^ d := by
  induction d generalizing w pol with
  | zero =>
    intro cl hcl t ht
    simp only [toPi2] at hcl
    split_ifs at hcl
    · simp only [List.mem_singleton] at hcl; subst hcl
      simp only [List.mem_singleton] at ht; subst ht; simp
    · simp only [List.mem_singleton] at hcl; subst hcl; simp at ht
  | succ d ih =>
    intro cl hcl t ht
    simp only [toPi2] at hcl
    split_ifs at hcl
    · simp only [List.mem_singleton] at hcl; subst hcl
      simp only [List.mem_singleton] at ht; subst ht
      exact Nat.one_le_two_pow
    · exact (ih _ _ cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp at hcl
    · exact (ih _ _ cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · rcases List.mem_append.mp hcl with hcl | hcl
      · exact (ih _ _ cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
      · exact (ih _ _ cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hcl
      exact (term_len_toDNF d n gates c pol t ht).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp only [List.mem_singleton] at hcl; subst hcl; simp at ht
    · exact (ih _ _ cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp only [crossAppend, List.mem_flatMap, List.mem_map] at hcl
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hcl
      rcases List.mem_append.mp ht with ht | ht
      · exact (ih _ _ c₁ hc₁ t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
      · exact (ih _ _ c₂ hc₂ t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp only [List.mem_singleton] at hcl; subst hcl
      obtain ⟨c, -, ht⟩ := List.mem_flatMap.mp ht
      exact (term_len_toDNF d n gates c pol t ht).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))

/-- Every term produced by `toOrPi2` at depth `d` has length at most `2 ^ d`. -/
theorem term_len_toOrPi2 (d n : ℕ) (gates : List (Op × List ℕ)) (w : ℕ)
    (pol : Bool) : ∀ p ∈ toOrPi2 d n gates w pol, ∀ cl ∈ p, ∀ t ∈ cl, t.length ≤ 2 ^ d := by
  induction d generalizing w pol with
  | zero =>
    intro p hp cl hcl t ht
    simp only [toOrPi2] at hp
    split_ifs at hp
    · simp only [List.mem_singleton] at hp; subst hp
      simp only [List.mem_singleton] at hcl; subst hcl
      simp only [List.mem_singleton] at ht; subst ht; simp
    · simp at hp
  | succ d ih =>
    intro p hp cl hcl t ht
    simp only [toOrPi2] at hp
    split_ifs at hp
    · simp only [List.mem_singleton] at hp; subst hp
      simp only [List.mem_singleton] at hcl; subst hcl
      simp only [List.mem_singleton] at ht; subst ht
      exact Nat.one_le_two_pow
    · exact (ih _ _ p hp cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp only [List.mem_singleton] at hp; subst hp; simp at hcl
    · exact (ih _ _ p hp cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp only [crossAppend, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hp
      rcases List.mem_append.mp hcl with hcl | hcl
      · exact (ih _ _ p₁ hp₁ cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
      · exact (ih _ _ p₂ hp₂ cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp only [List.mem_singleton] at hp; subst hp
      obtain ⟨c, -, hcl⟩ := List.mem_flatMap.mp hcl
      exact (term_len_toPi2 d n gates c pol cl hcl t ht).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · simp at hp
    · exact (ih _ _ p hp cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · rcases List.mem_append.mp hp with hp | hp
      · exact (ih _ _ p hp cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
      · exact (ih _ _ p hp cl hcl t ht).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
      exact (term_len_toPi2 d n gates c pol cl hcl t ht).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))

/-! #### Semantic equivalence of `toDNF`, `toPi2`, `toOrPi2` -/

private def gateEvalList (op : signature.Op) (l : List Bool) : Bool :=
  match op with
  | .not => !l.getD 0 false
  | .and _ => l.all id
  | .or _ => l.any id

private lemma interpretation_eq_list (op : signature.Op) (a : Fin (signature.Arity op) → Bool) :
    interpretation op a = gateEvalList op (List.ofFn a) := by
  cases op with
  | not => simp [interpretation, gateEvalList]
  | and m =>
    apply Bool.eq_iff_iff.mpr
    simp [interpretation, gateEvalList, List.all_eq_true, List.mem_ofFn]
  | or m =>
    apply Bool.eq_iff_iff.mpr
    simp [interpretation, gateEvalList, List.any_eq_true, List.mem_ofFn]

private lemma evalCode_gate_eq {n : ℕ} {gates : List (Op × List ℕ)}
    (hcode : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {j : ℕ} {g : Op × List ℕ} (hg : gates[j]? = some g) :
    let vals := evalCode interpretation false x gates
    vals.getD (n + j) false =
      match g.1 with
      | .not => !vals.getD (g.2.getD 0 0) false
      | .and _ => g.2.all fun c => vals.getD c false
      | .or _ => g.2.any fun c => vals.getD c false := by
  intro vals
  have h := getD_evalCode_eq_map (σ := signature) (I := interpretation)
    (F := gateEvalList) interpretation_eq_list false hx hcode hg
  rw [h]
  cases h1 : g.1 with
  | not =>
    obtain ⟨hj, hge⟩ := List.getElem?_eq_some_iff.mp hg
    have hlen : g.2.length = 1 := by
      have := (hcode.getElem j hj).1; rw [hge, h1] at this; exact this
    rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp_all [vals, gateEvalList]
  | and m => simp [vals, gateEvalList, List.all_map]
  | or m => simp [vals, gateEvalList, List.any_map]

/-- Wire depth vector of a circuit gate list. -/
abbrev depthVec (n : ℕ) (gates : List (Op × List ℕ)) : List ℕ :=
  evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) gates

/-- Wire weft vector of a circuit gate list. -/
abbrev weftVec (n : ℕ) (gates : List (Op × List ℕ)) : List ℕ :=
  evalCode (depthInterpretation (largeGateCost signature)) 0 (List.replicate n 0) gates

private lemma lt_of_depthVec_le_zero {n : ℕ} {gates : List (Op × List ℕ)}
    (hcode : Program.IsCodeFrom signature n 0 gates) {w : ℕ} (hw : w < n + gates.length)
    (hdep : (depthVec n gates).getD w 0 ≤ 0) : w < n := by
  by_contra hge
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hge)
  have hj : j < gates.length := by omega
  have h1 := cost_le_getD_evalCode_depth (σ := signature) 1 hcode (List.getElem?_eq_getElem hj)
  simp only [Pi.one_apply] at h1
  dsimp only [depthVec] at hdep
  omega

private lemma gate_child_bounds {n : ℕ} {gates : List (Op × List ℕ)}
    (hcode : Program.IsCodeFrom signature n 0 gates) {j d wlim : ℕ} (hj : j < gates.length)
    {g : Op × List ℕ} (hg : gates[j]? = some g)
    (hdep : (depthVec n gates).getD (n + j) 0 ≤ d + 1)
    (hweft : (weftVec n gates).getD (n + j) 0 ≤ wlim) :
    gates.getD (n + j - n) (.not, []) = g ∧
    ∀ c ∈ g.2, c < n + gates.length ∧
      (depthVec n gates).getD c 0 ≤ d ∧
      (weftVec n gates).getD c 0 + largeGateCost signature g.1 ≤ wlim := by
  refine ⟨by simp [List.getD_eq_getElem?_getD, hg], fun c hc => ?_⟩
  have hge : gates[j] = g := by simpa [List.getElem?_eq_getElem hj] using hg
  have hlt := (hcode.getElem j hj).2 c (hge ▸ hc)
  have hd := getD_evalCode_depth_le (σ := signature) 1 hcode hg hc
  have hwf := getD_evalCode_depth_le (σ := signature) (largeGateCost signature) hcode hg hc
  simp only [Pi.one_apply] at hd
  dsimp only [depthVec, weftVec] at hdep hweft ⊢
  exact ⟨by omega, by omega, by omega⟩

private lemma eval_toDNF {n : ℕ} {gates : List (Op × List ℕ)}
    (hcode : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n)
    (d : ℕ) :
    ∀ (w : ℕ) (pol : Bool), w < n + gates.length →
      (depthVec n gates).getD w 0 ≤ d →
      (weftVec n gates).getD w 0 = 0 →
      evalClause (fun i => x.getD i false) (toDNF d n gates w pol) =
        ((evalCode interpretation false x gates).getD w false == pol) := by
  induction d with
  | zero =>
    intro w pol hw hdep _
    have hwn : w < n := lt_of_depthVec_le_zero hcode hw hdep
    simp only [toDNF, hwn, ↓reduceIte, evalClause, evalTerm, evalLit, List.any_cons, List.any_nil,
      List.all_cons, List.all_nil, Bool.and_true, Bool.or_false]
    rw [getD_evalCode_of_lt interpretation false x gates (by omega)]
  | succ d ih =>
    intro w pol hw hdep hweft
    by_cases hwn : w < n
    · simp only [toDNF, hwn, ↓reduceIte, evalClause, evalTerm, evalLit, List.any_cons, List.any_nil,
        List.all_cons, List.all_nil, Bool.and_true, Bool.or_false]
      rw [getD_evalCode_of_lt interpretation false x gates (by omega)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hwn)
      have hj : j < gates.length := by omega
      set g := gates[j]
      have hg : gates[j]? = some g := List.getElem?_eq_getElem hj
      obtain ⟨hgD, hcb⟩ := gate_child_bounds hcode hj hg hdep
        (by omega : (weftVec n gates).getD (n + j) 0 ≤ 0)
      have hchild : ∀ c ∈ g.2, c < n + gates.length ∧
          (depthVec n gates).getD c 0 ≤ d ∧ (weftVec n gates).getD c 0 = 0 := fun c hc =>
        ⟨(hcb c hc).1, (hcb c hc).2.1, by have := (hcb c hc).2.2; omega⟩
      have hlen_le2 : g.2.length ≤ 2 := by
        have hcost := cost_le_getD_evalCode_depth (σ :=
          signature) (largeGateCost signature) hcode hg
        have har : g.2.length = signature.Arity g.1 := (hcode.getElem j hj).1
        dsimp only [weftVec] at hweft
        have hcost' : largeGateCost signature g.1 = 0 := by omega
        unfold largeGateCost at hcost'
        by_cases hgt : 2 < signature.Arity g.1
        · simp [hgt] at hcost'
        · omega
      have hval := evalCode_gate_eq hcode hx hg
      dsimp only at hval
      simp only [toDNF, hwn, ↓reduceIte, hgD]
      cases hop : g.1 with
      | not =>
        have hlen1 : g.2.length = 1 := by
          have := (hcode.getElem j hj).1; rw [hop] at this; exact this
        rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp [hg2] at hlen1
        · have ha := hchild a (by simp [hg2])
          simp only [isNotOp_eq, ↓reduceIte, List.getD_cons_zero]
          rw [ih a (!pol) ha.1 ha.2.1 ha.2.2, hval, hop, hg2, List.getD_cons_zero]
          cases (evalCode interpretation false x gates).getD a false <;> cases pol <;> rfl
        · simp [hg2] at hlen1
      | and m =>
        simp only [isNotOp_eq, effAnd, isAndOp_eq, Bool.false_eq_true, ↓reduceIte, Bool.true_beq]
        rw [hval, hop]
        rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
        · cases pol <;> simp [evalClause, evalTerm]
        · have ha := hchild a (by simp [hg2])
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
              List.length_nil, Nat.reduceAdd, beq_self_eq_true, List.getD_cons_zero,
              List.all_cons, List.all_nil, Bool.and_true]
            exact ih a false ha.1 ha.2.1 ha.2.2
          · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
              List.length_nil, Nat.reduceAdd, beq_self_eq_true, List.getD_cons_zero,
              List.all_cons, List.all_nil, Bool.and_true]
            exact ih a true ha.1 ha.2.1 ha.2.2
        · have ha := hchild a (by simp [hg2])
          have hb := hchild b (by simp [hg2])
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
              List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.getD_cons_zero,
              List.getD_cons_succ, evalClause_append, ih a false ha.1 ha.2.1 ha.2.2,
              ih b false hb.1 hb.2.1 hb.2.2, List.all_cons, List.all_nil, Bool.and_true]
            cases (evalCode interpretation false x gates).getD a false <;>
              cases (evalCode interpretation false x gates).getD b false <;> rfl
          · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
              List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.getD_cons_zero,
              List.getD_cons_succ, evalClause_crossAppend, ih a true ha.1 ha.2.1 ha.2.2,
              ih b true hb.1 hb.2.1 hb.2.2, List.all_cons, List.all_nil, Bool.and_true]
            cases (evalCode interpretation false x gates).getD a false <;>
              cases (evalCode interpretation false x gates).getD b false <;> rfl
        · simp [hg2] at hlen_le2
      | or m =>
        simp only [isNotOp_eq, effAnd, isAndOp_eq, Bool.false_eq_true, ↓reduceIte, Bool.false_beq]
        rw [hval, hop]
        rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
        · cases pol <;> simp [evalClause, evalTerm]
        · have ha := hchild a (by simp [hg2])
          cases pol
          · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
              List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
              List.getD_cons_zero, List.any_cons, List.any_nil, Bool.or_false]
            exact ih a false ha.1 ha.2.1 ha.2.2
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
              List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
              List.getD_cons_zero, List.any_cons, List.any_nil, Bool.or_false]
            exact ih a true ha.1 ha.2.1 ha.2.2
        · have ha := hchild a (by simp [hg2])
          have hb := hchild b (by simp [hg2])
          cases pol
          · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
              List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.getD_cons_zero,
              List.getD_cons_succ, evalClause_crossAppend, ih a false ha.1 ha.2.1 ha.2.2,
              ih b false hb.1 hb.2.1 hb.2.2, List.any_cons, List.any_nil, Bool.or_false]
            cases (evalCode interpretation false x gates).getD a false <;>
              cases (evalCode interpretation false x gates).getD b false <;> rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
              List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq,
              List.getD_cons_zero, List.getD_cons_succ, evalClause_append,
              ih a true ha.1 ha.2.1 ha.2.2, ih b true hb.1 hb.2.1 hb.2.2, List.any_cons,
              List.any_nil, Bool.or_false]
            cases (evalCode interpretation false x gates).getD a false <;>
              cases (evalCode interpretation false x gates).getD b false <;> rfl
        · simp [hg2] at hlen_le2

private lemma eval_toPi2 {n : ℕ} {gates : List (Op × List ℕ)}
    (hcode : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n)
    (d : ℕ) :
    ∀ (w : ℕ) (pol : Bool), w < n + gates.length →
      (depthVec n gates).getD w 0 ≤ d →
      (weftVec n gates).getD w 0 ≤ 1 →
      evalPi2 (fun i => x.getD i false) (toPi2 d n gates w pol) =
        ((evalCode interpretation false x gates).getD w false == pol) := by
  induction d with
  | zero =>
    intro w pol hw hdep _
    have hwn : w < n := lt_of_depthVec_le_zero hcode hw hdep
    simp only [toPi2, hwn, ↓reduceIte, evalPi2, evalClause, evalTerm, evalLit, List.all_cons,
      List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false]
    rw [getD_evalCode_of_lt interpretation false x gates (by omega)]
  | succ d ih =>
    intro w pol hw hdep hweft
    by_cases hwn : w < n
    · simp only [toPi2, hwn, ↓reduceIte, evalPi2, evalClause, evalTerm, evalLit, List.all_cons,
        List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false]
      rw [getD_evalCode_of_lt interpretation false x gates (by omega)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hwn)
      have hj : j < gates.length := by omega
      set g := gates[j]
      have hg : gates[j]? = some g := List.getElem?_eq_getElem hj
      obtain ⟨hgD, hchild⟩ := gate_child_bounds hcode hj hg hdep hweft
      have har : g.2.length = signature.Arity g.1 := (hcode.getElem j hj).1
      have hval := evalCode_gate_eq hcode hx hg
      dsimp only at hval
      simp only [toPi2, hwn, ↓reduceIte, hgD]
      cases hop : g.1 with
      | not =>
        have hlen1 : g.2.length = 1 := by rw [har, hop]
        rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp [hg2] at hlen1
        · have ha := hchild a (by simp [hg2])
          simp only [isNotOp_eq, ↓reduceIte, List.getD_cons_zero]
          rw [ih a (!pol) ha.1 ha.2.1 (by omega), hval, hop, hg2, List.getD_cons_zero]
          cases (evalCode interpretation false x gates).getD a false <;> cases pol <;> rfl
        · simp [hg2] at hlen1
      | and m =>
        simp only [isNotOp_eq, effAnd, isAndOp_eq, Bool.false_eq_true, ↓reduceIte, Bool.true_beq]
        rw [hval, hop]
        by_cases hle2 : g.2.length ≤ 2
        · simp only [hle2, ↓reduceIte]
          rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
          · cases pol <;> simp [evalPi2, evalClause]
          · have ha := hchild a (by simp [hg2])
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
                List.length_nil, Nat.reduceAdd, beq_self_eq_true, List.getD_cons_zero,
                List.all_cons, List.all_nil, Bool.and_true]
              exact ih a false ha.1 ha.2.1 (by omega)
            · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
                List.length_nil, Nat.reduceAdd, beq_self_eq_true, List.getD_cons_zero,
                List.all_cons, List.all_nil, Bool.and_true]
              exact ih a true ha.1 ha.2.1 (by omega)
          · have ha := hchild a (by simp [hg2])
            have hb := hchild b (by simp [hg2])
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
                List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.getD_cons_zero,
                List.getD_cons_succ, evalPi2_crossAppend, ih a false ha.1 ha.2.1 (by omega),
                ih b false hb.1 hb.2.1 (by omega), List.all_cons, List.all_nil, Bool.and_true]
              cases (evalCode interpretation false x gates).getD a false <;>
                cases (evalCode interpretation false x gates).getD b false <;> rfl
            · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
                List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.getD_cons_zero,
                List.getD_cons_succ, evalPi2_append, ih a true ha.1 ha.2.1 (by omega),
                ih b true hb.1 hb.2.1 (by omega), List.all_cons, List.all_nil, Bool.and_true]
              cases (evalCode interpretation false x gates).getD a false <;>
                cases (evalCode interpretation false x gates).getD b false <;> rfl
          · simp [hg2] at hle2
        · have hcost1 : largeGateCost signature g.1 = 1 := by
            simp only [largeGateCost, show 2 < signature.Arity g.1 by omega, ↓reduceIte]
          simp only [hle2, ↓reduceIte]
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, evalPi2, List.all_cons, List.all_nil,
              Bool.and_true, evalClause, List.any_flatMap]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, beq_false, Bool.not_eq_true']
            rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
            push Not
            constructor
            · rintro ⟨c, hc, t, ht, hte⟩
              have hc' := hchild c hc
              have hev := eval_toDNF hcode hx d c false hc'.1 hc'.2.1 (by omega)
              have hcl : evalClause (fun i => x.getD i false) (toDNF d n gates c false) = true :=
                List.any_eq_true.mpr ⟨t, ht, hte⟩
              rw [hev] at hcl
              exact ⟨c, hc, fun htrue => by rw [htrue] at hcl; cases hcl⟩
            · rintro ⟨c, hc, hcf⟩
              have hc' := hchild c hc
              have hev := eval_toDNF hcode hx d c false hc'.1 hc'.2.1 (by omega)
              have hcf' : (evalCode interpretation false x gates).getD c false = false :=
                Bool.eq_false_iff.mpr hcf
              have hcl : evalClause (fun i => x.getD i false) (toDNF d n gates c false) = true := by
                rw [hev, hcf']; rfl
              obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp hcl
              exact ⟨c, hc, t, ht, hte⟩
          · simp only [↓reduceIte, evalPi2, List.all_map]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, Function.comp_apply, beq_true]
            constructor
            · intro h c hc
              have hc' := hchild c hc
              have hev := eval_toDNF hcode hx d c true hc'.1 hc'.2.1 (by omega)
              have hcl := h c hc
              rw [hev, beq_true] at hcl
              exact hcl
            · intro h c hc
              have hc' := hchild c hc
              have hev := eval_toDNF hcode hx d c true hc'.1 hc'.2.1 (by omega)
              rw [hev, h c hc]; rfl
      | or m =>
        simp only [isNotOp_eq, effAnd, isAndOp_eq, Bool.false_eq_true, ↓reduceIte, Bool.false_beq]
        rw [hval, hop]
        by_cases hle2 : g.2.length ≤ 2
        · simp only [hle2, ↓reduceIte]
          rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
          · cases pol <;> simp [evalPi2, evalClause]
          · have ha := hchild a (by simp [hg2])
            cases pol
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
                List.getD_cons_zero, List.any_cons, List.any_nil, Bool.or_false]
              exact ih a false ha.1 ha.2.1 (by omega)
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
                List.getD_cons_zero, List.any_cons, List.any_nil, Bool.or_false]
              exact ih a true ha.1 ha.2.1 (by omega)
          · have ha := hchild a (by simp [hg2])
            have hb := hchild b (by simp [hg2])
            cases pol
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq,
                List.getD_cons_zero, List.getD_cons_succ, evalPi2_append,
                ih a false ha.1 ha.2.1 (by omega), ih b false hb.1 hb.2.1 (by omega),
                List.any_cons, List.any_nil, Bool.or_false]
              cases (evalCode interpretation false x gates).getD a false <;>
                cases (evalCode interpretation false x gates).getD b false <;> rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq,
                List.getD_cons_zero, List.getD_cons_succ, evalPi2_crossAppend,
                ih a true ha.1 ha.2.1 (by omega), ih b true hb.1 hb.2.1 (by omega),
                List.any_cons, List.any_nil, Bool.or_false]
              cases (evalCode interpretation false x gates).getD a false <;>
                cases (evalCode interpretation false x gates).getD b false <;> rfl
          · simp [hg2] at hle2
        · have hcost1 : largeGateCost signature g.1 = 1 := by
            simp only [largeGateCost, show 2 < signature.Arity g.1 by omega, ↓reduceIte]
          simp only [hle2, ↓reduceIte]
          cases pol
          · simp only [Bool.not_false, ↓reduceIte, evalPi2, List.all_map]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, Function.comp_apply, beq_false, Bool.not_eq_true',
              List.any_eq_false]
            constructor
            · intro h c hc
              have hc' := hchild c hc
              have hev := eval_toDNF hcode hx d c false hc'.1 hc'.2.1 (by omega)
              have hcl := h c hc
              rw [hev] at hcl
              intro htrue; rw [htrue] at hcl; cases hcl
            · intro h c hc
              have hc' := hchild c hc
              have hev := eval_toDNF hcode hx d c false hc'.1 hc'.2.1 (by omega)
              have hcf : (evalCode interpretation false x gates).getD c false = false :=
                Bool.eq_false_iff.mpr (h c hc)
              rw [hev, hcf]; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalPi2, List.all_cons,
              List.all_nil, Bool.and_true, evalClause, List.any_flatMap]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, beq_true]
            constructor
            · rintro ⟨c, hc, t, ht, hte⟩
              have hc' := hchild c hc
              have hev := eval_toDNF hcode hx d c true hc'.1 hc'.2.1 (by omega)
              have hcl : evalClause (fun i => x.getD i false) (toDNF d n gates c true) = true :=
                List.any_eq_true.mpr ⟨t, ht, hte⟩
              rw [hev, beq_true] at hcl
              exact ⟨c, hc, hcl⟩
            · rintro ⟨c, hc, hct⟩
              have hc' := hchild c hc
              have hev := eval_toDNF hcode hx d c true hc'.1 hc'.2.1 (by omega)
              have hcl : evalClause (fun i => x.getD i false) (toDNF d n gates c true) = true := by
                rw [hev, hct]; rfl
              obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp hcl
              exact ⟨c, hc, t, ht, hte⟩

/-- Semantic correctness of `toOrPi2` on weft-`≤ 2`, depth-`≤ d` wires. -/
theorem eval_toOrPi2 {n : ℕ} {gates : List (Op × List ℕ)}
    (hcode : Program.IsCodeFrom signature n 0 gates) {x : List Bool} (hx : x.length = n)
    (d : ℕ) :
    ∀ (w : ℕ) (pol : Bool), w < n + gates.length →
      (depthVec n gates).getD w 0 ≤ d →
      (weftVec n gates).getD w 0 ≤ 2 →
      evalOrPi2 (fun i => x.getD i false) (toOrPi2 d n gates w pol) =
        ((evalCode interpretation false x gates).getD w false == pol) := by
  induction d with
  | zero =>
    intro w pol hw hdep _
    have hwn : w < n := lt_of_depthVec_le_zero hcode hw hdep
    simp only [toOrPi2, hwn, ↓reduceIte, evalOrPi2, evalPi2, evalClause, evalTerm, evalLit,
      List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.or_false]
    rw [getD_evalCode_of_lt interpretation false x gates (by omega)]
  | succ d ih =>
    intro w pol hw hdep hweft
    by_cases hwn : w < n
    · simp only [toOrPi2, hwn, ↓reduceIte, evalOrPi2, evalPi2, evalClause, evalTerm, evalLit,
        List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.or_false]
      rw [getD_evalCode_of_lt interpretation false x gates (by omega)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hwn)
      have hj : j < gates.length := by omega
      set g := gates[j]
      have hg : gates[j]? = some g := List.getElem?_eq_getElem hj
      obtain ⟨hgD, hchild⟩ := gate_child_bounds hcode hj hg hdep hweft
      have har : g.2.length = signature.Arity g.1 := (hcode.getElem j hj).1
      have hval := evalCode_gate_eq hcode hx hg
      dsimp only at hval
      simp only [toOrPi2, hwn, ↓reduceIte, hgD]
      cases hop : g.1 with
      | not =>
        have hlen1 : g.2.length = 1 := by rw [har, hop]
        rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp [hg2] at hlen1
        · have ha := hchild a (by simp [hg2])
          simp only [isNotOp_eq, ↓reduceIte, List.getD_cons_zero]
          rw [ih a (!pol) ha.1 ha.2.1 (by omega), hval, hop, hg2, List.getD_cons_zero]
          cases (evalCode interpretation false x gates).getD a false <;> cases pol <;> rfl
        · simp [hg2] at hlen1
      | and m =>
        simp only [isNotOp_eq, effAnd, isAndOp_eq, Bool.false_eq_true, ↓reduceIte, Bool.true_beq]
        rw [hval, hop]
        by_cases hle2 : g.2.length ≤ 2
        · simp only [hle2, ↓reduceIte]
          rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
          · cases pol <;> simp [evalOrPi2, evalPi2]
          · have ha := hchild a (by simp [hg2])
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
                List.length_nil, Nat.reduceAdd, beq_self_eq_true, List.getD_cons_zero,
                List.all_cons, List.all_nil, Bool.and_true]
              exact ih a false ha.1 ha.2.1 (by omega)
            · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
                List.length_nil, Nat.reduceAdd, beq_self_eq_true, List.getD_cons_zero,
                List.all_cons, List.all_nil, Bool.and_true]
              exact ih a true ha.1 ha.2.1 (by omega)
          · have ha := hchild a (by simp [hg2])
            have hb := hchild b (by simp [hg2])
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
                List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.getD_cons_zero,
                List.getD_cons_succ, evalOrPi2_append, ih a false ha.1 ha.2.1 (by omega),
                ih b false hb.1 hb.2.1 (by omega), List.all_cons, List.all_nil, Bool.and_true]
              cases (evalCode interpretation false x gates).getD a false <;>
                cases (evalCode interpretation false x gates).getD b false <;> rfl
            · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.length_cons,
                List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.getD_cons_zero,
                List.getD_cons_succ, evalOrPi2_crossAppend, ih a true ha.1 ha.2.1 (by omega),
                ih b true hb.1 hb.2.1 (by omega), List.all_cons, List.all_nil, Bool.and_true]
              cases (evalCode interpretation false x gates).getD a false <;>
                cases (evalCode interpretation false x gates).getD b false <;> rfl
          · simp [hg2] at hle2
        · have hcost1 : largeGateCost signature g.1 = 1 := by
            simp only [largeGateCost, show 2 < signature.Arity g.1 by omega, ↓reduceIte]
          simp only [hle2, ↓reduceIte]
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, evalOrPi2, List.any_map]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, Function.comp_apply, beq_false, Bool.not_eq_true']
            rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
            push Not
            constructor
            · rintro ⟨c, hc, hct⟩
              have hc' := hchild c hc
              have hev := eval_toPi2 hcode hx d c false hc'.1 hc'.2.1 (by omega)
              rw [hev] at hct
              exact ⟨c, hc, fun htrue => by rw [htrue] at hct; cases hct⟩
            · rintro ⟨c, hc, hcf⟩
              have hc' := hchild c hc
              have hev := eval_toPi2 hcode hx d c false hc'.1 hc'.2.1 (by omega)
              have hcf' : (evalCode interpretation false x gates).getD c false = false :=
                Bool.eq_false_iff.mpr hcf
              exact ⟨c, hc, by rw [hev, hcf']; rfl⟩
          · simp only [↓reduceIte, evalOrPi2, List.any_cons, List.any_nil, Bool.or_false, evalPi2,
              List.all_flatMap]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, beq_true]
            constructor
            · intro h c hc
              have hc' := hchild c hc
              have hev := eval_toPi2 hcode hx d c true hc'.1 hc'.2.1 (by omega)
              have hp : evalPi2 (fun i => x.getD i false) (toPi2 d n gates c true) = true :=
                List.all_eq_true.mpr (h c hc)
              rw [hev, beq_true] at hp
              exact hp
            · intro h c hc cl hcl
              have hc' := hchild c hc
              have hev := eval_toPi2 hcode hx d c true hc'.1 hc'.2.1 (by omega)
              have hp : evalPi2 (fun i => x.getD i false) (toPi2 d n gates c true) = true := by
                rw [hev, h c hc]; rfl
              exact List.all_eq_true.mp hp cl hcl
      | or m =>
        simp only [isNotOp_eq, effAnd, isAndOp_eq, Bool.false_eq_true, ↓reduceIte, Bool.false_beq]
        rw [hval, hop]
        by_cases hle2 : g.2.length ≤ 2
        · simp only [hle2, ↓reduceIte]
          rcases hg2 : g.2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
          · cases pol <;> simp [evalOrPi2, evalPi2]
          · have ha := hchild a (by simp [hg2])
            cases pol
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
                List.getD_cons_zero, List.any_cons, List.any_nil, Bool.or_false]
              exact ih a false ha.1 ha.2.1 (by omega)
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.length_cons, List.length_nil, Nat.reduceAdd, beq_self_eq_true,
                List.getD_cons_zero, List.any_cons, List.any_nil, Bool.or_false]
              exact ih a true ha.1 ha.2.1 (by omega)
          · have ha := hchild a (by simp [hg2])
            have hb := hchild b (by simp [hg2])
            cases pol
            · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq,
                List.getD_cons_zero, List.getD_cons_succ, evalOrPi2_crossAppend,
                ih a false ha.1 ha.2.1 (by omega), ih b false hb.1 hb.2.1 (by omega),
                List.any_cons, List.any_nil, Bool.or_false]
              cases (evalCode interpretation false x gates).getD a false <;>
                cases (evalCode interpretation false x gates).getD b false <;> rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq,
                List.getD_cons_zero, List.getD_cons_succ, evalOrPi2_append,
                ih a true ha.1 ha.2.1 (by omega), ih b true hb.1 hb.2.1 (by omega),
                List.any_cons, List.any_nil, Bool.or_false]
              cases (evalCode interpretation false x gates).getD a false <;>
                cases (evalCode interpretation false x gates).getD b false <;> rfl
          · simp [hg2] at hle2
        · have hcost1 : largeGateCost signature g.1 = 1 := by
            simp only [largeGateCost, show 2 < signature.Arity g.1 by omega, ↓reduceIte]
          simp only [hle2, ↓reduceIte]
          cases pol
          · simp only [Bool.not_false, ↓reduceIte, evalOrPi2, List.any_cons, List.any_nil,
              Bool.or_false, evalPi2, List.all_flatMap]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, beq_false, Bool.not_eq_true', List.any_eq_false]
            constructor
            · intro h c hc
              have hc' := hchild c hc
              have hev := eval_toPi2 hcode hx d c false hc'.1 hc'.2.1 (by omega)
              have hp : evalPi2 (fun i => x.getD i false) (toPi2 d n gates c false) = true :=
                List.all_eq_true.mpr (h c hc)
              rw [hev] at hp
              intro htrue; rw [htrue] at hp; cases hp
            · intro h c hc cl hcl
              have hc' := hchild c hc
              have hev := eval_toPi2 hcode hx d c false hc'.1 hc'.2.1 (by omega)
              have hcf : (evalCode interpretation false x gates).getD c false = false :=
                Bool.eq_false_iff.mpr (h c hc)
              have hp : evalPi2 (fun i => x.getD i false) (toPi2 d n gates c false) = true := by
                rw [hev, hcf]; rfl
              exact List.all_eq_true.mp hp cl hcl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalOrPi2, List.any_map]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, Function.comp_apply, beq_true]
            constructor
            · rintro ⟨c, hc, hct⟩
              have hc' := hchild c hc
              have hev := eval_toPi2 hcode hx d c true hc'.1 hc'.2.1 (by omega)
              rw [hev, beq_true] at hct
              exact ⟨c, hc, hct⟩
            · rintro ⟨c, hc, hct⟩
              have hc' := hchild c hc
              have hev := eval_toPi2 hcode hx d c true hc'.1 hc'.2.1 (by omega)
              exact ⟨c, hc, by rw [hev, hct]; rfl⟩

/-! #### Polynomial-time certificates for `toDNF`, `toPi2`, `toOrPi2` -/

private lemma computableInPolyTime_opToNat :
    ComputableInPolyTime Op.toNat encOp encUnary :=
  ComputableInPolyTime.of_enc_eq (f := id) ComputableInPolyTime.id' fun _ => rfl

private lemma computableInPolyTime_isNotOp :
    ComputableInPolyTime isNotOp encOp encBool := by
  unfold isNotOp
  exact ComputableInPolyTime.unary_beq computableInPolyTime_opToNat (ComputableInPolyTime.const 0)

private lemma computableInPolyTime_isAndOp :
    ComputableInPolyTime isAndOp encOp encBool := by
  have hmod : ComputableInPolyTime (fun op : Op => op.toNat % 2) encOp encNat :=
    ComputableInPolyTime.binary_mod.comp'
      ((ComputableInPolyTime.unary_to_binary.comp' computableInPolyTime_opToNat).prod
        (ComputableInPolyTime.const 2))
  unfold isAndOp
  exact ComputableInPolyTime.beq hmod (ComputableInPolyTime.const 1)

private lemma computableInPolyTime_effAnd :
    ComputableInPolyTime (fun p : Op × Bool => effAnd p.1 p.2)
      (encPair encOp encBool) encBool := by
  unfold effAnd
  exact ComputableInPolyTime.beq
    (computableInPolyTime_isAndOp.comp' (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)

/-- Input tuple `((n, gates), (w, pol))` for circuit normalization. -/
abbrev NormIn := (ℕ × List (Op × List ℕ)) × (ℕ × Bool)
/-- Encoding of `NormIn`. -/
abbrev encNormIn : NormIn ↪ List Bool :=
  encPair (encPair encUnary (encList (Circuit.encGate encOp))) (encPair encNat encBool)

private lemma computableInPolyTime_gateLookup :
    ComputableInPolyTime
      (fun q : NormIn => q.1.2.getD (q.2.1 - q.1.1) (.not, []))
      encNormIn (Circuit.encGate encOp) := by
  have hsub : ComputableInPolyTime (fun q : NormIn => q.2.1 - q.1.1) encNormIn encNat :=
    ComputableInPolyTime.binary_sub' (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp' (by fun_prop))
  exact ComputableInPolyTime.listGetD_binary (encA := Circuit.encGate encOp)
    (.not, []) (by fun_prop) hsub

private lemma computableInPolyTime_normLt :
    ComputableInPolyTime (fun q : NormIn => decide (q.2.1 < q.1.1)) encNormIn encBool :=
  ComputableInPolyTime.binary_lt' (by fun_prop)
    (ComputableInPolyTime.unary_to_binary.comp' (by fun_prop))

private lemma computableInPolyTime_gateOp :
    ComputableInPolyTime (fun q : NormIn => (q.1.2.getD (q.2.1 - q.1.1) (.not, [])).1)
      encNormIn encOp :=
  (ComputableInPolyTime.fst _ _).comp' computableInPolyTime_gateLookup

private lemma computableInPolyTime_gateArgs :
    ComputableInPolyTime (fun q : NormIn => (q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2)
      encNormIn (encList encNat) :=
  (ComputableInPolyTime.snd _ _).comp' computableInPolyTime_gateLookup

private lemma computableInPolyTime_normPol :
    ComputableInPolyTime (fun q : NormIn => q.2.2) encNormIn encBool :=
  (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)

private lemma computableInPolyTime_gateArg0 :
    ComputableInPolyTime
      (fun q : NormIn => (q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.getD 0 0) encNormIn encNat :=
  ComputableInPolyTime.listGetDWithInput computableInPolyTime_gateArgs
    (ComputableInPolyTime.const 0) 0

private lemma computableInPolyTime_gateArg1 :
    ComputableInPolyTime
      (fun q : NormIn => (q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.getD 1 0) encNormIn encNat :=
  ComputableInPolyTime.listGetDWithInput computableInPolyTime_gateArgs
    (ComputableInPolyTime.const 1) 0

private lemma computableInPolyTime_recNot {α : Type} {encA : α ↪ List Bool}
    {f : ℕ → List (Op × List ℕ) → ℕ → Bool → α}
    (hf : ComputableInPolyTime (fun q : NormIn => f q.1.1 q.1.2 q.2.1 q.2.2) encNormIn encA) :
    ComputableInPolyTime (fun q : NormIn =>
      f q.1.1 q.1.2 ((q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.getD 0 0) (!q.2.2))
      encNormIn encA :=
  hf.comp' ((ComputableInPolyTime.fst _ _).prod
    (computableInPolyTime_gateArg0.prod
      (ComputableInPolyTime.bool_not.comp' computableInPolyTime_normPol)))

private lemma computableInPolyTime_recArg0 {α : Type} {encA : α ↪ List Bool}
    {f : ℕ → List (Op × List ℕ) → ℕ → Bool → α}
    (hf : ComputableInPolyTime (fun q : NormIn => f q.1.1 q.1.2 q.2.1 q.2.2) encNormIn encA) :
    ComputableInPolyTime (fun q : NormIn =>
      f q.1.1 q.1.2 ((q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.getD 0 0) q.2.2)
      encNormIn encA :=
  hf.comp' ((ComputableInPolyTime.fst _ _).prod
    (computableInPolyTime_gateArg0.prod computableInPolyTime_normPol))

private lemma computableInPolyTime_recArg1 {α : Type} {encA : α ↪ List Bool}
    {f : ℕ → List (Op × List ℕ) → ℕ → Bool → α}
    (hf : ComputableInPolyTime (fun q : NormIn => f q.1.1 q.1.2 q.2.1 q.2.2) encNormIn encA) :
    ComputableInPolyTime (fun q : NormIn =>
      f q.1.1 q.1.2 ((q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.getD 1 0) q.2.2)
      encNormIn encA :=
  hf.comp' ((ComputableInPolyTime.fst _ _).prod
    (computableInPolyTime_gateArg1.prod computableInPolyTime_normPol))

private lemma computableInPolyTime_gateEmpty :
    ComputableInPolyTime (fun q : NormIn => (q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.isEmpty)
      encNormIn encBool :=
  (ComputableInPolyTime.listIsEmpty' encNat).comp' computableInPolyTime_gateArgs

private lemma computableInPolyTime_gateLen1 :
    ComputableInPolyTime (fun q : NormIn => (q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.length == 1)
      encNormIn encBool :=
  ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encNat).comp' computableInPolyTime_gateArgs)
    (ComputableInPolyTime.const 1)

private lemma computableInPolyTime_gateDispatch {α : Type} {encA : α ↪ List Bool}
    {lit recNot hand hor : NormIn → α}
    (hlit : ComputableInPolyTime lit encNormIn encA)
    (hrecNot : ComputableInPolyTime recNot encNormIn encA)
    (hhand : ComputableInPolyTime hand encNormIn encA)
    (hhor : ComputableInPolyTime hor encNormIn encA) :
    ComputableInPolyTime
      (fun q : NormIn =>
        if q.2.1 < q.1.1 then lit q
        else
          let g := q.1.2.getD (q.2.1 - q.1.1) (.not, [])
          if isNotOp g.1 then recNot q
          else if effAnd g.1 q.2.2 then hand q
          else hor q)
      encNormIn encA := by
  have hgate := ComputableInPolyTime.ite'
    (computableInPolyTime_isNotOp.comp' computableInPolyTime_gateOp) hrecNot
    (ComputableInPolyTime.ite'
      (computableInPolyTime_effAnd.comp'
        (computableInPolyTime_gateOp.prod computableInPolyTime_normPol))
      hhand hhor)
  exact (ComputableInPolyTime.ite' computableInPolyTime_normLt hlit hgate).of_enc_eq fun q => by
    simp only [decide_eq_true_eq]

private lemma computableInPolyTime_toDNF (d : ℕ) :
    ComputableInPolyTime (fun q : NormIn => toDNF d q.1.1 q.1.2 q.2.1 q.2.2)
      encNormIn encClause := by
  induction d with
  | zero =>
    unfold toDNF
    have hlit : ComputableInPolyTime (fun q : NormIn => [[(q.2.1,
      q.2.2)]]) encNormIn encClause := by
      fun_prop
    exact (ComputableInPolyTime.ite' computableInPolyTime_normLt hlit
      (ComputableInPolyTime.const [])).of_enc_eq fun q => by simp only [decide_eq_true_eq]
  | succ d ih =>
    unfold toDNF
    have hlit : ComputableInPolyTime (fun q : NormIn => [[(q.2.1,
      q.2.2)]]) encNormIn encClause := by
      fun_prop
    have hrecNot := computableInPolyTime_recNot ih
    have hrec0 := computableInPolyTime_recArg0 ih
    have hrec1 := computableInPolyTime_recArg1 ih
    have handBranch := ComputableInPolyTime.ite' computableInPolyTime_gateEmpty
      (ComputableInPolyTime.const [[]])
      (ComputableInPolyTime.ite' computableInPolyTime_gateLen1 hrec0
        (computableInPolyTime_crossAppend hrec0 hrec1))
    have horBranch := ComputableInPolyTime.ite' computableInPolyTime_gateEmpty
      (ComputableInPolyTime.const [])
      (ComputableInPolyTime.ite' computableInPolyTime_gateLen1 hrec0
        (ComputableInPolyTime.listAppend' hrec0 hrec1))
    exact computableInPolyTime_gateDispatch hlit hrecNot handBranch horBranch

private lemma computableInPolyTime_gateLe2 :
    ComputableInPolyTime
      (fun q : NormIn => decide ((q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.length ≤ 2))
      encNormIn encBool :=
  ComputableInPolyTime.unary_le'
    ((ComputableInPolyTime.length_list encNat).comp' computableInPolyTime_gateArgs)
    (ComputableInPolyTime.const 2)

private lemma computableInPolyTime_toPi2 (d : ℕ) :
    ComputableInPolyTime (fun q : NormIn => toPi2 d q.1.1 q.1.2 q.2.1 q.2.2)
      encNormIn encPi2 := by
  induction d with
  | zero =>
    unfold toPi2
    have hlit : ComputableInPolyTime (fun q : NormIn => [[[(q.2.1, q.2.2)]]]) encNormIn encPi2 := by
      fun_prop
    exact (ComputableInPolyTime.ite' computableInPolyTime_normLt hlit
      (ComputableInPolyTime.const [[]])).of_enc_eq fun q => by simp only [decide_eq_true_eq]
  | succ d ih =>
    unfold toPi2
    have hlit : ComputableInPolyTime (fun q : NormIn => [[[(q.2.1, q.2.2)]]]) encNormIn encPi2 := by
      fun_prop
    have hrecNot := computableInPolyTime_recNot ih
    have hrec0 := computableInPolyTime_recArg0 ih
    have hrec1 := computableInPolyTime_recArg1 ih
    have hdnfChild : ComputableInPolyTime
        (fun p : NormIn × ℕ => toDNF d p.1.1.1 p.1.1.2 p.2 p.1.2.2)
        (encPair encNormIn encNat) encClause :=
      (computableInPolyTime_toDNF d).comp'
        (((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.snd _ _).prod
            ((ComputableInPolyTime.snd _ _).comp'
              ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)))))
    have hlargeAnd : ComputableInPolyTime
        (fun q : NormIn => (q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.map fun c =>
          toDNF d q.1.1 q.1.2 c q.2.2) encNormIn encPi2 :=
      ComputableInPolyTime.mapWithInput computableInPolyTime_gateArgs hdnfChild
    have hlargeOr : ComputableInPolyTime
        (fun q : NormIn => [(q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.flatMap fun c =>
          toDNF d q.1.1 q.1.2 c q.2.2]) encNormIn encPi2 :=
      ComputableInPolyTime.cons'
        (ComputableInPolyTime.flatMapWithInput computableInPolyTime_gateArgs hdnfChild)
        (ComputableInPolyTime.const [])
    have hsmallAnd := ComputableInPolyTime.ite' computableInPolyTime_gateEmpty
      (ComputableInPolyTime.const [])
      (ComputableInPolyTime.ite' computableInPolyTime_gateLen1 hrec0
        (ComputableInPolyTime.listAppend' hrec0 hrec1))
    have hsmallOr := ComputableInPolyTime.ite' computableInPolyTime_gateEmpty
      (ComputableInPolyTime.const [[]])
      (ComputableInPolyTime.ite' computableInPolyTime_gateLen1 hrec0
        (computableInPolyTime_crossAppend hrec0 hrec1))
    have handBranch := ComputableInPolyTime.ite' computableInPolyTime_gateLe2 hsmallAnd hlargeAnd
    have horBranch := ComputableInPolyTime.ite' computableInPolyTime_gateLe2 hsmallOr hlargeOr
    exact (computableInPolyTime_gateDispatch hlit hrecNot handBranch horBranch).of_enc_eq fun q =>
      by simp only [decide_eq_true_eq]

/-- `toOrPi2 d` is computable in polynomial time for each fixed depth `d`. -/
theorem computableInPolyTime_toOrPi2 (d : ℕ) :
    ComputableInPolyTime (fun q : NormIn => toOrPi2 d q.1.1 q.1.2 q.2.1 q.2.2)
      encNormIn encOrPi2 := by
  induction d with
  | zero =>
    unfold toOrPi2
    have hlit : ComputableInPolyTime (fun q : NormIn => [[[[(q.2.1, q.2.2)]]]])
        encNormIn encOrPi2 := by fun_prop
    exact (ComputableInPolyTime.ite' computableInPolyTime_normLt hlit
      (ComputableInPolyTime.const [])).of_enc_eq fun q => by simp only [decide_eq_true_eq]
  | succ d ih =>
    unfold toOrPi2
    have hlit : ComputableInPolyTime (fun q : NormIn => [[[[(q.2.1, q.2.2)]]]])
        encNormIn encOrPi2 := by fun_prop
    have hrecNot := computableInPolyTime_recNot ih
    have hrec0 := computableInPolyTime_recArg0 ih
    have hrec1 := computableInPolyTime_recArg1 ih
    have hpi2Child : ComputableInPolyTime
        (fun p : NormIn × ℕ => toPi2 d p.1.1.1 p.1.1.2 p.2 p.1.2.2)
        (encPair encNormIn encNat) encPi2 :=
      (computableInPolyTime_toPi2 d).comp'
        (((ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.snd _ _).prod
            ((ComputableInPolyTime.snd _ _).comp'
              ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)))))
    have hlargeAnd : ComputableInPolyTime
        (fun q : NormIn => [(q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.flatMap fun c =>
          toPi2 d q.1.1 q.1.2 c q.2.2]) encNormIn encOrPi2 :=
      ComputableInPolyTime.cons'
        (ComputableInPolyTime.flatMapWithInput computableInPolyTime_gateArgs hpi2Child)
        (ComputableInPolyTime.const [])
    have hlargeOr : ComputableInPolyTime
        (fun q : NormIn => (q.1.2.getD (q.2.1 - q.1.1) (.not, [])).2.map fun c =>
          toPi2 d q.1.1 q.1.2 c q.2.2) encNormIn encOrPi2 :=
      ComputableInPolyTime.mapWithInput computableInPolyTime_gateArgs hpi2Child
    have hsmallAnd := ComputableInPolyTime.ite' computableInPolyTime_gateEmpty
      (ComputableInPolyTime.const [[]])
      (ComputableInPolyTime.ite' computableInPolyTime_gateLen1 hrec0
        (computableInPolyTime_crossAppend hrec0 hrec1))
    have hsmallOr := ComputableInPolyTime.ite' computableInPolyTime_gateEmpty
      (ComputableInPolyTime.const [])
      (ComputableInPolyTime.ite' computableInPolyTime_gateLen1 hrec0
        (ComputableInPolyTime.listAppend' hrec0 hrec1))
    have handBranch := ComputableInPolyTime.ite' computableInPolyTime_gateLe2 hsmallAnd hlargeAnd
    have horBranch := ComputableInPolyTime.ite' computableInPolyTime_gateLe2 hsmallOr hlargeOr
    exact (computableInPolyTime_gateDispatch hlit hrecNot handBranch horBranch).of_enc_eq fun q =>
      by simp only [decide_eq_true_eq]

end Normalization

end Papers.arxiv_2012_10036
