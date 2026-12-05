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

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2001_01089.ASP
import Mathlib.Data.List.Nodup

/-!
# Epistemic Logic Programs and Candidate World Views

This module formalizes ground Epistemic Logic Programs (ELPs), the epistemic reduct `Π^Φ`, and
candidate world views from Section 2 of Bichler, Morak, and Woltran (`arXiv:2001.01089`), reusing
`Cslib.Logic.PL.Literal` from `CslibFrontier.Logics.Propositional.CNF` for propositional literals.

## Main definitions

* `LiteralHolds`: truth of a propositional literal `ℓ ∈ Cslib.Logic.PL.Literal A` in an atom set
  `I : Set A`.
* `EpistemicLit`, `ElpBodyElem`, `ElpRule`, `ELP`: syntax of ground epistemic logic programs,
  including `ElpRule.NoDuplicateAtoms` (Section 2 standing convention) and `ELP.elits`.
* `ELP.epistemicReduct`: the epistemic reduct `Π^Φ` w.r.t. a guess `Φ ⊆ elit(Π)` under FLP
  double-negation semantics.
* `ELP.IsCandidateWorldView` (Definition 3) and `ELP.IsConsistent`.

## Main results

* `ElpBodyElem.holdsInPair_reduct_iff`: exact truth condition for each of the six body-element
  cases in the FLP-reduct of `Π^Φ`, matching the six conjunctions of `B_sat^r` in Section 3.1.
* `ex2ELP_candidateWorldViews_iff` (Example 4): exact verification that
  `{p ← not q, q ← not p}` has precisely the two candidate world views
  `({not q}, {{p}})` and `({not p}, {{q}})`.
* `selfSupport_no_empty_guess_worldView`: verifies under FLP semantics that `p ← ¬not p` has no
  self-supported candidate world view with `Φ = ∅`.
-/

public section

namespace Papers.arxiv_2001_01089

open Cslib.Logic.PL

universe u

/-! ### Literals and Epistemic Literals -/

/-- Truth of a propositional literal `ℓ = (a, pol)` in a set of atoms `I`: positive literals
`(a, true)` hold iff `a ∈ I`, and negative literals `(a, false)` hold iff `a ∉ I`. -/
def LiteralHolds {A : Type u} (I : Set A) (l : Literal A) : Prop :=
  if l.2 then l.1 ∈ I else l.1 ∉ I

@[simp] theorem literalHolds_pos {A : Type u} (I : Set A) (a : A) :
    LiteralHolds I (a, true) ↔ a ∈ I := by
  simp [LiteralHolds]

@[simp] theorem literalHolds_neg {A : Type u} (I : Set A) (a : A) :
    LiteralHolds I (a, false) ↔ a ∉ I := by
  simp [LiteralHolds]

/-- Bridge between `LiteralHolds` and `Cslib.Logic.PL.Literal.eval` for a Boolean valuation `σ`. -/
theorem literalHolds_iff_eval {A : Type u} (σ : A → Bool) (l : Literal A) :
    LiteralHolds {a | σ a = true} l ↔ Literal.eval σ l = true := by
  rcases l with ⟨a, b⟩
  cases b <;> simp [LiteralHolds]

/-- An epistemic literal `not ℓ`, where `ℓ` is a propositional literal `a` or `¬a`. -/
@[ext]
structure EpistemicLit (A : Type u) where
  /-- The underlying literal `ℓ` inside `not ℓ`. -/
  lit : Literal A
  deriving DecidableEq

namespace EpistemicLit

variable {A : Type u}

/-- The propositional atom occurring in `not ℓ`. -/
def atom (e : EpistemicLit A) : A := e.lit.1

/-- Polarity of the literal `ℓ` inside `not ℓ` (`true` for `not a`, `false` for `not ¬a`). -/
def isPos (e : EpistemicLit A) : Bool := e.lit.2

@[simp] theorem atom_mk (l : Literal A) : (⟨l⟩ : EpistemicLit A).atom = l.1 := by rfl

@[simp] theorem isPos_mk (l : Literal A) : (⟨l⟩ : EpistemicLit A).isPos = l.2 := by rfl

end EpistemicLit

/-! ### ELP Rules, Programs, and the Epistemic Reduct -/

/-- A body element of an epistemic logic program rule: a plain literal `ℓ`, an epistemic literal
`not ℓ`, or a default-negated epistemic literal `¬not ℓ`. -/
inductive ElpBodyElem (A : Type u) where
  /-- Plain literal `a` or `¬a`. -/
  | lit (l : Literal A)
  /-- Epistemic literal `not ℓ`. -/
  | epistemic (e : EpistemicLit A)
  /-- Default-negated epistemic literal `¬not ℓ`. -/
  | negEpistemic (e : EpistemicLit A)
  deriving DecidableEq

namespace ElpBodyElem

variable {A : Type u}

/-- The atom occurring in a body element. -/
def atom : ElpBodyElem A → A
  | .lit l => l.1
  | .epistemic e => e.atom
  | .negEpistemic e => e.atom

@[simp] theorem atom_lit (l : Literal A) : (lit l).atom = l.1 := by rfl

@[simp] theorem atom_epistemic (e : EpistemicLit A) : (epistemic e).atom = e.atom := by rfl

@[simp] theorem atom_negEpistemic (e : EpistemicLit A) : (negEpistemic e).atom = e.atom := by rfl

/-- Extract the epistemic literal from a body element, if any. -/
def epistemicLit? : ElpBodyElem A → Option (EpistemicLit A)
  | .lit _ => none
  | .epistemic e => some e
  | .negEpistemic e => some e

@[simp] theorem epistemicLit?_lit (l : Literal A) : (lit l).epistemicLit? = none := by rfl

@[simp] theorem epistemicLit?_epistemic (e : EpistemicLit A) :
    (epistemic e).epistemicLit? = some e := by rfl

@[simp] theorem epistemicLit?_negEpistemic (e : EpistemicLit A) :
    (negEpistemic e).epistemicLit? = some e := by rfl

/-- Epistemic reduct of a single body element w.r.t. a guess `Φ`: replaces each `not ℓ ∈ Φ` by `⊤`
(so `¬not ℓ` becomes `⊥`) and each `not ℓ ∉ Φ` by `¬ℓ` (so `not ¬a` and `¬not a` become `¬¬a`,
while `¬not ¬a` simplifies to `¬a`). -/
noncomputable def reduct (Φ : Set (EpistemicLit A)) (b : ElpBodyElem A) : FlpBodyLit A := by
  classical
  exact match b with
    | .lit (a, true) => .pos a
    | .lit (a, false) => .neg a
    | .epistemic e =>
        if e ∈ Φ then .tru else if e.isPos then .neg e.atom else .dneg e.atom
    | .negEpistemic e =>
        if e ∈ Φ then .fls else if e.isPos then .dneg e.atom else .neg e.atom

/-- Exact truth condition of `(b.reduct Φ).Holds M` across all six body-element forms. -/
theorem holds_reduct_iff (Φ : Set (EpistemicLit A)) (M : Set A) (b : ElpBodyElem A) :
    (b.reduct Φ).Holds M ↔
      match b with
      | .lit (a, true) => a ∈ M
      | .lit (a, false) => a ∉ M
      | .epistemic ⟨(a, true)⟩ => ⟨(a, true)⟩ ∈ Φ ∨ a ∉ M
      | .epistemic ⟨(a, false)⟩ => ⟨(a, false)⟩ ∈ Φ ∨ a ∈ M
      | .negEpistemic ⟨(a, true)⟩ => ⟨(a, true)⟩ ∉ Φ ∧ a ∈ M
      | .negEpistemic ⟨(a, false)⟩ => ⟨(a, false)⟩ ∉ Φ ∧ a ∉ M := by
  classical
  cases b with
  | lit l =>
    rcases l with ⟨a, pol⟩
    cases pol <;> simp [reduct]
  | epistemic e =>
    rcases e with ⟨⟨a, pol⟩⟩
    cases pol
    · by_cases h : (⟨(a, false)⟩ : EpistemicLit A) ∈ Φ <;> simp [reduct, h]
    · by_cases h : (⟨(a, true)⟩ : EpistemicLit A) ∈ Φ <;> simp [reduct, h]
  | negEpistemic e =>
    rcases e with ⟨⟨a, pol⟩⟩
    cases pol
    · by_cases h : (⟨(a, false)⟩ : EpistemicLit A) ∈ Φ <;> simp [reduct, h]
    · by_cases h : (⟨(a, true)⟩ : EpistemicLit A) ∈ Φ <;> simp [reduct, h]

/-- Exact failure condition of `(b.reduct Φ).HoldsInPair M N` across all six body-element forms,
matching the six conjunctions of `B_sat^r` in Section 3.1. -/
theorem not_holdsInPair_reduct_iff (Φ : Set (EpistemicLit A)) (M N : Set A) (b : ElpBodyElem A) :
    ¬ (b.reduct Φ).HoldsInPair M N ↔
      match b with
      | .lit (a, true) => a ∉ N
      | .lit (a, false) => a ∈ M
      | .epistemic ⟨(a, true)⟩ => ⟨(a, true)⟩ ∉ Φ ∧ a ∈ M
      | .epistemic ⟨(a, false)⟩ => ⟨(a, false)⟩ ∉ Φ ∧ a ∉ N
      | .negEpistemic ⟨(a, true)⟩ => ⟨(a, true)⟩ ∈ Φ ∨ a ∉ N
      | .negEpistemic ⟨(a, false)⟩ => ⟨(a, false)⟩ ∈ Φ ∨ a ∈ M := by
  classical
  cases b with
  | lit l =>
    rcases l with ⟨a, pol⟩
    cases pol <;> simp [reduct]
  | epistemic e =>
    rcases e with ⟨⟨a, pol⟩⟩
    cases pol
    · by_cases h : (⟨(a, false)⟩ : EpistemicLit A) ∈ Φ <;> simp [reduct, h]
    · by_cases h : (⟨(a, true)⟩ : EpistemicLit A) ∈ Φ <;> simp [reduct, h]
  | negEpistemic e =>
    rcases e with ⟨⟨a, pol⟩⟩
    cases pol
    · by_cases h : (⟨(a, false)⟩ : EpistemicLit A) ∈ Φ <;> simp [reduct, h]
    · by_cases h : (⟨(a, true)⟩ : EpistemicLit A) ∈ Φ <;> simp [reduct, h]

end ElpBodyElem

/-- A ground epistemic logic program rule
`a₁ ∨ ⋯ ∨ aₖ ← ℓ₁, ..., ℓₘ, ξ₁, ..., ξⱼ, ¬ξⱼ₊₁, ..., ¬ξₙ`. -/
@[ext]
structure ElpRule (A : Type u) where
  /-- Head atoms `H(r)`. -/
  head : List A
  /-- Body elements `B(r)`. -/
  body : List (ElpBodyElem A)
  deriving DecidableEq

namespace ElpRule

variable {A : Type u}

/-- The list of all atom occurrences in `r` (head atoms followed by body atoms). -/
def atoms (r : ElpRule A) : List A :=
  r.head ++ r.body.map ElpBodyElem.atom

/-- The list of epistemic literals `elit(r)` occurring in `r`. -/
def elits (r : ElpRule A) : List (EpistemicLit A) :=
  r.body.filterMap ElpBodyElem.epistemicLit?

/-- Standing w.l.o.g. condition from Section 2: no atom appears twice in `r`. -/
def NoDuplicateAtoms (r : ElpRule A) : Prop :=
  r.atoms.Nodup

/-- Characterization of `ElpRule.NoDuplicateAtoms`. -/
theorem noDuplicateAtoms_iff (r : ElpRule A) : r.NoDuplicateAtoms ↔ r.atoms.Nodup :=
  Iff.rfl

/-- Syntactic size of an ELP rule. -/
def size (r : ElpRule A) : ℕ :=
  1 + r.head.length + r.body.length

@[simp] theorem atoms_mk (h : List A) (b : List (ElpBodyElem A)) :
    (⟨h, b⟩ : ElpRule A).atoms = h ++ b.map ElpBodyElem.atom := by rfl

@[simp] theorem atoms_length (r : ElpRule A) :
    r.atoms.length = r.head.length + r.body.length := by
  simp [atoms]

@[simp] theorem elits_mk (h : List A) (b : List (ElpBodyElem A)) :
    (⟨h, b⟩ : ElpRule A).elits = b.filterMap ElpBodyElem.epistemicLit? := by rfl

@[simp] theorem size_mk (h : List A) (b : List (ElpBodyElem A)) :
    (⟨h, b⟩ : ElpRule A).size = 1 + h.length + b.length := by rfl

/-- Epistemic reduct `r^Φ` of a rule `r` w.r.t. a guess `Φ`. -/
noncomputable def reduct (Φ : Set (EpistemicLit A)) (r : ElpRule A) : FlpRule A :=
  { head := r.head, body := r.body.map (ElpBodyElem.reduct Φ) }

@[simp] theorem reduct_head (Φ : Set (EpistemicLit A)) (r : ElpRule A) :
    (r.reduct Φ).head = r.head := by rfl

@[simp] theorem reduct_body (Φ : Set (EpistemicLit A)) (r : ElpRule A) :
    (r.reduct Φ).body = r.body.map (ElpBodyElem.reduct Φ) := by rfl

/-- Membership characterization for `r.atoms`. -/
theorem mem_atoms_iff (r : ElpRule A) (a : A) :
    a ∈ r.atoms ↔ a ∈ r.head ∨ ∃ b ∈ r.body, b.atom = a := by
  simp [atoms]

/-- Membership characterization for `r.elits`. -/
theorem mem_elits_iff (r : ElpRule A) (e : EpistemicLit A) :
    e ∈ r.elits ↔ ElpBodyElem.epistemic e ∈ r.body ∨ ElpBodyElem.negEpistemic e ∈ r.body := by
  simp only [elits, List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, hbe⟩
    cases b with
    | lit _ => simp at hbe
    | epistemic e' =>
      have : e' = e := by simpa using hbe
      exact Or.inl (this ▸ hb)
    | negEpistemic e' =>
      have : e' = e := by simpa using hbe
      exact Or.inr (this ▸ hb)
  · rintro (h | h)
    · exact ⟨ElpBodyElem.epistemic e, h, rfl⟩
    · exact ⟨ElpBodyElem.negEpistemic e, h, rfl⟩

/-- Characterization of FLP-reduct satisfaction of `r.reduct Φ` by `N ⊆ M`. -/
theorem reduct_flp_isModel_iff {M N : Set A} (hNM : N ⊆ M) (Φ : Set (EpistemicLit A))
    (r : ElpRule A) :
    ((r.reduct Φ).BodyHolds M → (r.reduct Φ).IsModel N) ↔
      ((∃ a ∈ r.head, a ∈ N) ∨ ∃ b ∈ r.body, ¬ (b.reduct Φ).HoldsInPair M N) := by
  rw [FlpRule.reduct_isModel_iff_of_subset hNM]
  simp only [reduct_head, reduct_body, List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨b, hb, rfl⟩, hnot⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, hb, hnot⟩
  · rintro (h | ⟨b, hb, hnot⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b.reduct Φ, ⟨b, hb, rfl⟩, hnot⟩

end ElpRule

/-- A ground epistemic logic program `Π = (A, R)` over atom type `A`. -/
@[ext]
structure ELP (A : Type u) where
  /-- The list of ELP rules `R`. -/
  rules : List (ElpRule A)
  deriving DecidableEq

namespace ELP

variable {A : Type u}

/-- The list of all epistemic literal occurrences in `P`. -/
def elitsList (P : ELP A) : List (EpistemicLit A) :=
  P.rules.flatMap ElpRule.elits

/-- The set `elit(P)` of all epistemic literals occurring in `P`. -/
def elits (P : ELP A) : Set (EpistemicLit A) :=
  { e | e ∈ P.elitsList }

/-- Standing w.l.o.g. condition from Section 2: no atom appears twice in any rule of `P`. -/
def NoDuplicateAtoms (P : ELP A) : Prop :=
  ∀ r ∈ P.rules, r.NoDuplicateAtoms

/-- Characterization of `ELP.NoDuplicateAtoms`. -/
theorem noDuplicateAtoms_iff (P : ELP A) :
    P.NoDuplicateAtoms ↔ ∀ r ∈ P.rules, r.NoDuplicateAtoms :=
  Iff.rfl

/-- Membership in `P.elits` coincides with membership in `P.elitsList`. -/
theorem mem_elits_iff_mem_elitsList (P : ELP A) (e : EpistemicLit A) :
    e ∈ P.elits ↔ e ∈ P.elitsList :=
  Iff.rfl

/-- Membership characterization for `P.elits`. -/
theorem mem_elits_iff (P : ELP A) (e : EpistemicLit A) :
    e ∈ P.elits ↔ ∃ r ∈ P.rules, e ∈ r.elits := by
  simp [elits, elitsList]

/-- The epistemic reduct `P^Φ` of an ELP `P` w.r.t. a guess `Φ`. -/
noncomputable def epistemicReduct (P : ELP A) (Φ : Set (EpistemicLit A)) : FlpProgram A :=
  { rules := { r' | ∃ r ∈ P.rules, r' = r.reduct Φ } }

/-- Characterization of models of `P.epistemicReduct Φ`. -/
theorem mem_epistemicReduct_models_iff (P : ELP A) (Φ : Set (EpistemicLit A)) (M : Set A) :
    M ∈ (P.epistemicReduct Φ).models ↔ ∀ r ∈ P.rules, (r.reduct Φ).IsModel M := by
  simp only [FlpProgram.mem_models_iff, epistemicReduct, Set.mem_ofPred_eq]
  constructor
  · intro h r hr
    exact h (r.reduct Φ) ⟨r, hr, rfl⟩
  · rintro h _ ⟨r, hr, rfl⟩
    exact h r hr

/-- Characterization of models of the FLP-reduct of `P^Φ` w.r.t. `M`. -/
theorem mem_epistemicReduct_flpReduct_models_iff (P : ELP A) (Φ : Set (EpistemicLit A))
    (M N : Set A) :
    N ∈ ((P.epistemicReduct Φ).flpReduct M).models ↔
      ∀ r ∈ P.rules, (r.reduct Φ).BodyHolds M → (r.reduct Φ).IsModel N := by
  simp only [FlpProgram.mem_flpReduct_models_iff, epistemicReduct, Set.mem_ofPred_eq]
  constructor
  · intro h r hr
    exact h (r.reduct Φ) ⟨r, hr, rfl⟩
  · rintro h _ ⟨r, hr, rfl⟩
    exact h r hr

/-- Definition 3: given a guess `Φ ⊆ elit(P)`, `ℳ = AS(P^Φ)` is a
*candidate world view* of `P` iff (1) `ℳ ≠ ∅`, (2) for each `not ℓ ∈ Φ` there exists `M ∈ ℳ`
where `ℓ` is false, and (3) for each `not ℓ ∈ elit(P) \ Φ`, `ℓ` is true in every `M ∈ ℳ`. -/
def IsCandidateWorldView (P : ELP A) (Φ : Set (EpistemicLit A)) (ℳ : Set (Set A)) : Prop :=
  Φ ⊆ P.elits ∧
  ℳ = (P.epistemicReduct Φ).answerSets ∧
  ℳ.Nonempty ∧
  (∀ e ∈ Φ, ∃ M ∈ ℳ, ¬ LiteralHolds M e.lit) ∧
  (∀ e ∈ P.elits \ Φ, ∀ M ∈ ℳ, LiteralHolds M e.lit)

/-- Characterization of `ELP.IsCandidateWorldView`. -/
theorem isCandidateWorldView_iff (P : ELP A) (Φ : Set (EpistemicLit A)) (ℳ : Set (Set A)) :
    P.IsCandidateWorldView Φ ℳ ↔
      Φ ⊆ P.elits ∧
      ℳ = (P.epistemicReduct Φ).answerSets ∧
      ℳ.Nonempty ∧
      (∀ e ∈ Φ, ∃ M ∈ ℳ, ¬ LiteralHolds M e.lit) ∧
      (∀ e ∈ P.elits \ Φ, ∀ M ∈ ℳ, LiteralHolds M e.lit) :=
  Iff.rfl

/-- An ELP `P` is *consistent* iff it admits at least one candidate world view (Section 2). -/
def IsConsistent (P : ELP A) : Prop :=
  ∃ Φ ℳ, P.IsCandidateWorldView Φ ℳ

/-- Characterization of `ELP.IsConsistent`. -/
theorem isConsistent_iff (P : ELP A) :
    P.IsConsistent ↔ ∃ Φ ℳ, P.IsCandidateWorldView Φ ℳ :=
  Iff.rfl

/-- Syntactic size of an ELP over a finite atom set of cardinality `numAtoms`. -/
def size (numAtoms : ℕ) (P : ELP A) : ℕ :=
  numAtoms + (P.rules.map ElpRule.size).sum

@[simp] theorem elitsList_mk (rs : List (ElpRule A)) :
    (⟨rs⟩ : ELP A).elitsList = rs.flatMap ElpRule.elits := by rfl

@[simp] theorem size_mk (numAtoms : ℕ) (rs : List (ElpRule A)) :
    (⟨rs⟩ : ELP A).size numAtoms = numAtoms + (rs.map ElpRule.size).sum := by rfl

end ELP

/-! ### Running Example (Example 4) and FLP Double-Negation Witness -/

/-- Atom type for Example 4. -/
inductive Ex2Atom where
  /-- Atom `p`. -/
  | p
  /-- Atom `q`. -/
  | q
  deriving DecidableEq

/-- Rule `r₁ : p ← not q` of Example 4. -/
def ex2Rule1 : ElpRule Ex2Atom :=
  { head := [.p], body := [.epistemic ⟨(.q, true)⟩] }

@[simp] theorem ex2Rule1_head : ex2Rule1.head = [.p] := by rfl

@[simp] theorem ex2Rule1_body : ex2Rule1.body = [.epistemic ⟨(.q, true)⟩] := by rfl

/-- Rule `r₂ : q ← not p` of Example 4. -/
def ex2Rule2 : ElpRule Ex2Atom :=
  { head := [.q], body := [.epistemic ⟨(.p, true)⟩] }

@[simp] theorem ex2Rule2_head : ex2Rule2.head = [.q] := by rfl

@[simp] theorem ex2Rule2_body : ex2Rule2.body = [.epistemic ⟨(.p, true)⟩] := by rfl

/-- The ELP `Π` from Example 4: `r₁ : p ← not q`, `r₂ : q ← not p`. -/
def ex2ELP : ELP Ex2Atom :=
  { rules := [ex2Rule1, ex2Rule2] }

@[simp] theorem ex2ELP_rules : ex2ELP.rules = [ex2Rule1, ex2Rule2] := by rfl

/-- Example 4 satisfies the standing no-duplicate-atoms condition. -/
theorem ex2ELP_noDuplicateAtoms : ex2ELP.NoDuplicateAtoms := by
  intro r hr
  simp only [ex2ELP, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    simp [ElpRule.noDuplicateAtoms_iff, ElpRule.atoms, ex2Rule1, ex2Rule2]

private theorem ex2ELP_elits_eq :
    ex2ELP.elits = {⟨(.q, true)⟩, ⟨(.p, true)⟩} := by
  ext e
  simp only [ELP.mem_elits_iff, ex2ELP, ex2Rule1, ex2Rule2, ElpRule.mem_elits_iff,
    List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, rfl | rfl, h⟩ <;> simp at h <;> simp [h]
  · rintro (rfl | rfl)
    · exact ⟨ex2Rule1, Or.inl rfl, Or.inl (by simp [ex2Rule1])⟩
    · exact ⟨ex2Rule2, Or.inr rfl, Or.inl (by simp [ex2Rule2])⟩

private theorem ex2ELP_answerSets_not_q :
    (ex2ELP.epistemicReduct {⟨(.q, true)⟩}).answerSets = {{.p}} := by
  ext M
  simp only [FlpProgram.mem_answerSets_iff, FlpProgram.isAnswerSet_iff_eq_of_subset,
    ELP.mem_epistemicReduct_models_iff, ELP.mem_epistemicReduct_flpReduct_models_iff,
    ex2ELP, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Set.mem_singleton_iff, FlpRule.isModel_iff, FlpRule.bodyHolds_iff]
  constructor
  · rintro ⟨⟨hr1, hr2⟩, hmin⟩
    have hp : Ex2Atom.p ∈ M := by
      have := hr1 (by
        simp [ex2Rule1, ElpBodyElem.holds_reduct_iff])
      simpa [ex2Rule1] using this
    have hsub : ({.p} : Set Ex2Atom) ⊆ M := Set.singleton_subset_iff.2 hp
    have hmod :
        ((∀ l ∈ (ex2Rule1.reduct {⟨(.q, true)⟩}).body, l.Holds M) →
          (∀ l ∈ (ex2Rule1.reduct {⟨(.q, true)⟩}).body, l.Holds {.p}) →
          ∃ a ∈ (ex2Rule1.reduct {⟨(.q, true)⟩}).head, a ∈ ({.p} : Set Ex2Atom)) ∧
        ((∀ l ∈ (ex2Rule2.reduct {⟨(.q, true)⟩}).body, l.Holds M) →
          (∀ l ∈ (ex2Rule2.reduct {⟨(.q, true)⟩}).body, l.Holds {.p}) →
          ∃ a ∈ (ex2Rule2.reduct {⟨(.q, true)⟩}).head, a ∈ ({.p} : Set Ex2Atom)) := by
      constructor
      · intro _ _; exact ⟨.p, by simp [ex2Rule1], rfl⟩
      · intro hM _
        have : Ex2Atom.p ∉ M := by
          simpa [ex2Rule2, ElpBodyElem.holds_reduct_iff] using hM
        exact (this hp).elim
    exact (hmin {.p} hsub hmod).symm
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro _; exact ⟨.p, by simp [ex2Rule1], rfl⟩
    · intro h
      simp [ex2Rule2, ElpBodyElem.holds_reduct_iff] at h
    · intro N hN ⟨hN1, _⟩
      have hpN : Ex2Atom.p ∈ N := by
        have h1 := hN1 (by simp [ex2Rule1, ElpBodyElem.holds_reduct_iff])
          (by simp [ex2Rule1, ElpBodyElem.holds_reduct_iff])
        simpa [ex2Rule1] using h1
      exact Set.Subset.antisymm hN (Set.singleton_subset_iff.2 hpN)

private theorem ex2ELP_answerSets_not_p :
    (ex2ELP.epistemicReduct {⟨(.p, true)⟩}).answerSets = {{.q}} := by
  ext M
  simp only [FlpProgram.mem_answerSets_iff, FlpProgram.isAnswerSet_iff_eq_of_subset,
    ELP.mem_epistemicReduct_models_iff, ELP.mem_epistemicReduct_flpReduct_models_iff,
    ex2ELP, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Set.mem_singleton_iff, FlpRule.isModel_iff, FlpRule.bodyHolds_iff]
  constructor
  · rintro ⟨⟨hr1, hr2⟩, hmin⟩
    have hq : Ex2Atom.q ∈ M := by
      have := hr2 (by
        simp [ex2Rule2, ElpBodyElem.holds_reduct_iff])
      simpa [ex2Rule2] using this
    have hsub : ({.q} : Set Ex2Atom) ⊆ M := Set.singleton_subset_iff.2 hq
    have hmod :
        ((∀ l ∈ (ex2Rule1.reduct {⟨(.p, true)⟩}).body, l.Holds M) →
          (∀ l ∈ (ex2Rule1.reduct {⟨(.p, true)⟩}).body, l.Holds {.q}) →
          ∃ a ∈ (ex2Rule1.reduct {⟨(.p, true)⟩}).head, a ∈ ({.q} : Set Ex2Atom)) ∧
        ((∀ l ∈ (ex2Rule2.reduct {⟨(.p, true)⟩}).body, l.Holds M) →
          (∀ l ∈ (ex2Rule2.reduct {⟨(.p, true)⟩}).body, l.Holds {.q}) →
          ∃ a ∈ (ex2Rule2.reduct {⟨(.p, true)⟩}).head, a ∈ ({.q} : Set Ex2Atom)) := by
      constructor
      · intro hM _
        have : Ex2Atom.q ∉ M := by
          simpa [ex2Rule1, ElpBodyElem.holds_reduct_iff] using hM
        exact (this hq).elim
      · intro _ _; exact ⟨.q, by simp [ex2Rule2], rfl⟩
    exact (hmin {.q} hsub hmod).symm
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      simp [ex2Rule1, ElpBodyElem.holds_reduct_iff] at h
    · intro _; exact ⟨.q, by simp [ex2Rule2], rfl⟩
    · intro N hN ⟨_, hN2⟩
      have hqN : Ex2Atom.q ∈ N := by
        have h2 := hN2 (by simp [ex2Rule2, ElpBodyElem.holds_reduct_iff])
          (by simp [ex2Rule2, ElpBodyElem.holds_reduct_iff])
        simpa [ex2Rule2] using h2
      exact Set.Subset.antisymm hN (Set.singleton_subset_iff.2 hqN)

/-- Example 4: `ex2ELP` has candidate world views `({not q}, {{p}})` and
`({not p}, {{q}})`, and no others. -/
theorem ex2ELP_candidateWorldViews_iff (Φ : Set (EpistemicLit Ex2Atom)) (ℳ : Set (Set Ex2Atom)) :
    ex2ELP.IsCandidateWorldView Φ ℳ ↔
      (Φ = {⟨(.q, true)⟩} ∧ ℳ = {{.p}}) ∨ (Φ = {⟨(.p, true)⟩} ∧ ℳ = {{.q}}) := by
  constructor
  · rintro ⟨hΦsub, rfl, ⟨M₀, hM₀⟩, h2, h3⟩
    by_cases hq : (⟨(.q, true)⟩ : EpistemicLit Ex2Atom) ∈ Φ <;>
    by_cases hp : (⟨(.p, true)⟩ : EpistemicLit Ex2Atom) ∈ Φ
    · -- Both `not q` and `not p` in `Φ`: `p` and `q` are facts, contradicting condition (2).
      obtain ⟨M, hM, hMq⟩ := h2 ⟨(.q, true)⟩ hq
      have hMas : (ex2ELP.epistemicReduct Φ).IsAnswerSet M :=
        (FlpProgram.mem_answerSets_iff _ _).1 hM
      have hMmod : M ∈ (ex2ELP.epistemicReduct Φ).models :=
        ((FlpProgram.isAnswerSet_iff _ _).1 hMas).1
      rw [ELP.mem_epistemicReduct_models_iff] at hMmod
      have hr2 := (FlpRule.isModel_iff _ _).1 (hMmod ex2Rule2 (by simp [ex2ELP]))
      have hqM : Ex2Atom.q ∈ M := by
        have := hr2 (by
          rw [FlpRule.bodyHolds_iff]
          simp [ex2Rule2, ElpBodyElem.holds_reduct_iff, hp])
        simpa [ex2Rule2] using this
      exact (hMq (by simpa using hqM)).elim
    · -- `Φ = {not q}`
      have hΦeq : Φ = {⟨(.q, true)⟩} := by
        ext e
        constructor
        · intro he
          have := hΦsub he
          rw [ex2ELP_elits_eq] at this
          rcases this with rfl | rfl
          · exact rfl
          · exact (hp he).elim
        · rintro rfl; exact hq
      subst hΦeq
      exact Or.inl ⟨rfl, ex2ELP_answerSets_not_q⟩
    · -- `Φ = {not p}`
      have hΦeq : Φ = {⟨(.p, true)⟩} := by
        ext e
        constructor
        · intro he
          have := hΦsub he
          rw [ex2ELP_elits_eq] at this
          rcases this with rfl | rfl
          · exact (hq he).elim
          · exact rfl
        · rintro rfl; exact hp
      subst hΦeq
      exact Or.inr ⟨rfl, ex2ELP_answerSets_not_p⟩
    · -- `Φ = ∅`: condition (3) forces `p ∈ M₀` and `q ∈ M₀`, violating minimality.
      have hqM₀ : Ex2Atom.q ∈ M₀ := by
        have h := h3 ⟨(.q, true)⟩ ⟨by rw [ex2ELP_elits_eq]; simp, hq⟩ M₀ hM₀
        simpa using h
      have hpM₀ : Ex2Atom.p ∈ M₀ := by
        have h := h3 ⟨(.p, true)⟩ ⟨by rw [ex2ELP_elits_eq]; simp, hp⟩ M₀ hM₀
        simpa using h
      have hM₀as : (ex2ELP.epistemicReduct Φ).IsAnswerSet M₀ :=
        (FlpProgram.mem_answerSets_iff _ _).1 hM₀
      have hmin := ((FlpProgram.isAnswerSet_iff_eq_of_subset _ _).1 hM₀as).2
      have hempty_mod : ∅ ∈ ((ex2ELP.epistemicReduct Φ).flpReduct M₀).models := by
        rw [ELP.mem_epistemicReduct_flpReduct_models_iff]
        intro r hr hbody
        rw [FlpRule.bodyHolds_iff] at hbody
        simp only [ex2ELP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · have : Ex2Atom.q ∉ M₀ := by
            simpa [ex2Rule1, ElpBodyElem.holds_reduct_iff, hq] using hbody
          exact (this hqM₀).elim
        · have : Ex2Atom.p ∉ M₀ := by
            simpa [ex2Rule2, ElpBodyElem.holds_reduct_iff, hp] using hbody
          exact (this hpM₀).elim
      have hM₀_empty : (∅ : Set Ex2Atom) = M₀ := hmin ∅ (Set.empty_subset M₀) hempty_mod
      rw [← hM₀_empty] at hpM₀
      exact hpM₀.elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨?_, ex2ELP_answerSets_not_q.symm, ⟨{.p}, rfl⟩, ?_, ?_⟩
      · rw [ex2ELP_elits_eq]; intro e he; simp_all
      · intro e he
        obtain rfl : e = ⟨(.q, true)⟩ := he
        exact ⟨{.p}, rfl, by simp⟩
      · intro e ⟨he1, he2⟩ M hM
        rw [ex2ELP_elits_eq] at he1
        obtain rfl : M = {.p} := hM
        rcases he1 with rfl | rfl
        · exact (he2 rfl).elim
        · simp
    · refine ⟨?_, ex2ELP_answerSets_not_p.symm, ⟨{.q}, rfl⟩, ?_, ?_⟩
      · rw [ex2ELP_elits_eq]; intro e he; simp_all
      · intro e he
        obtain rfl : e = ⟨(.p, true)⟩ := he
        exact ⟨{.q}, rfl, by simp⟩
      · intro e ⟨he1, he2⟩ M hM
        rw [ex2ELP_elits_eq] at he1
        obtain rfl : M = {.q} := hM
        rcases he1 with rfl | rfl
        · simp
        · exact (he2 rfl).elim

/-- Consistency witness: `ex2ELP` is consistent. -/
theorem ex2ELP_isConsistent : ex2ELP.IsConsistent :=
  ⟨{⟨(.q, true)⟩}, {{.p}}, (ex2ELP_candidateWorldViews_iff _ _).2 (Or.inl ⟨rfl, rfl⟩)⟩

/-- FLP semantics witness: the self-supporting rule `p ← ¬not p` does not admit a candidate world
view with `Φ = ∅` (since `p ← ¬¬p` has only `∅` as an FLP answer set). -/
theorem selfSupport_no_empty_guess_worldView :
    let P : ELP Unit := { rules := [{ head := [()], body := [.negEpistemic ⟨((), true)⟩] }] }
    ∀ ℳ, ¬ P.IsCandidateWorldView ∅ ℳ := by
  intro P ℳ hcwv
  obtain ⟨_, hℳ, ⟨M, hM⟩, _, h3⟩ := hcwv
  subst hℳ
  have hel : (⟨((), true)⟩ : EpistemicLit Unit) ∈ P.elits \ ∅ := by
    refine ⟨?_, by simp⟩
    rw [ELP.mem_elits_iff]
    exact ⟨{ head := [()], body := [.negEpistemic ⟨((), true)⟩] }, by simp [P],
      (ElpRule.mem_elits_iff _ _).2 (Or.inr (by simp))⟩
  have hunit : () ∈ M := by simpa using h3 ⟨((), true)⟩ hel M hM
  have hMas : (P.epistemicReduct ∅).IsAnswerSet M := (FlpProgram.mem_answerSets_iff _ _).1 hM
  have hmin := ((FlpProgram.isAnswerSet_iff_eq_of_subset _ _).1 hMas).2
  have hempty : ∅ ∈ ((P.epistemicReduct ∅).flpReduct M).models := by
    rw [ELP.mem_epistemicReduct_flpReduct_models_iff]
    intro r hr _
    rw [FlpRule.isModel_iff, FlpRule.bodyHolds_iff]
    intro hbodyN
    have hr' : r = { head := [()], body := [.negEpistemic ⟨((), true)⟩] } := by
      simpa [P] using hr
    subst hr'
    simp [ElpBodyElem.holds_reduct_iff] at hbodyN
  have hEq : (∅ : Set Unit) = M := hmin ∅ (Set.empty_subset M) hempty
  rw [← hEq] at hunit
  exact hunit

end Papers.arxiv_2001_01089
