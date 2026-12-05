module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Fisman, Hadar Frenkel, Sandra Zilles,
   "On the Complexity of Symbolic Finite-State Automata", arXiv:2011.05389,
   https://arxiv.org/abs/2011.05389. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for Symbolic Finite-State Automata

This module formalizes Sections 2 and 3 of Dana Fisman, Hadar Frenkel, and Sandra Zilles,
*On the Complexity of Symbolic Finite-State Automata* (`arXiv:2011.05389`):

- Effective Boolean algebras (`EffectiveBooleanAlgebra`, §2.1).
- Boolean formulas generated from atomic predicates (`BoolFormula`), parse-tree size (§3.1),
  atomic, basic, and DNF predicates (§2.1, §4.1), and atomic-negation closure properties.
- The propositional Boolean algebra (`propositionalAlgebra`, Example 2) and a proof that it is
  non-monotonic for `k ≥ 2` (§3).
- Symbolic finite-state automata (`SFA`, §2.2), runs, acceptance, language (integrating with
  `Cslib.Automata.Acceptor` and `Mathlib.Computability.Language`), deterministic/complete bridge
  to `Cslib.Automata.DA.FinAcc`, special forms (`IsDeterministic`, `IsComplete`, `IsNormalized`,
  `IsFeasible`, `IsNeat`, `IsAtomicNeat`), size parameters `⟨n, m, l⟩`, and isomorphisms
  (`SFA.Iso`).
-/

public section

namespace Papers.arxiv_2011_05389

open Cslib Cslib.Automata

/-! ### Section 2.1: Effective Boolean Algebras and Generated Formulas -/

/-- An effective Boolean algebra `⟨D, P, ⟦·⟧, ⊥, ⊤, ∨, ∧, ¬⟩` (§2.1, `main.tex:160-166`).
Every Boolean operation preserves semantics, and both membership and satisfiability are decidable.
-/
structure EffectiveBooleanAlgebra (D : Type*) (P : Type*) where
  /-- Semantics function `⟦·⟧ : P → Set D`. -/
  denote : P → Set D
  /-- Bottom predicate `⊥`. -/
  bot : P
  /-- Top predicate `⊤`. -/
  top : P
  /-- Disjunction `∨`. -/
  or : P → P → P
  /-- Conjunction `∧`. -/
  and : P → P → P
  /-- Negation `¬`. -/
  not : P → P
  /-- Semantics of `⊥`. -/
  denote_bot : denote bot = ∅
  /-- Semantics of `⊤`. -/
  denote_top : denote top = Set.univ
  /-- Semantics of `∨`. -/
  denote_or : ∀ φ ψ : P, denote (or φ ψ) = denote φ ∪ denote ψ
  /-- Semantics of `∧`. -/
  denote_and : ∀ φ ψ : P, denote (and φ ψ) = denote φ ∩ denote ψ
  /-- Semantics of `¬`. -/
  denote_not : ∀ φ : P, denote (not φ) = (denote φ)ᶜ
  /-- Decidability of concrete letter membership `d ∈ ⟦φ⟧`. -/
  decMem : ∀ (d : D) (φ : P), Decidable (d ∈ denote φ)
  /-- Decidability of predicate satisfiability `⟦φ⟧ ≠ ∅`. -/
  decSat : ∀ φ : P, Decidable (denote φ).Nonempty

attribute [simp] EffectiveBooleanAlgebra.denote_bot EffectiveBooleanAlgebra.denote_top
  EffectiveBooleanAlgebra.denote_or EffectiveBooleanAlgebra.denote_and
  EffectiveBooleanAlgebra.denote_not

namespace EffectiveBooleanAlgebra

variable {D : Type*} {P : Type*}

/-- Computable Boolean membership test `d ∈ ⟦φ⟧`. -/
def evalMem (A : EffectiveBooleanAlgebra D P) (d : D) (φ : P) : Bool :=
  @decide (d ∈ A.denote φ) (A.decMem d φ)

/-- Computable Boolean satisfiability test `⟦φ⟧ ≠ ∅`. -/
def isSat (A : EffectiveBooleanAlgebra D P) (φ : P) : Bool :=
  @decide (A.denote φ).Nonempty (A.decSat φ)

/-- `evalMem` reflects membership in `A.denote φ`. -/
@[simp]
theorem evalMem_eq_true (A : EffectiveBooleanAlgebra D P) (d : D) (φ : P) :
    A.evalMem d φ = true ↔ d ∈ A.denote φ := by
  simp [evalMem]

/-- `isSat` reflects nonemptiness of `A.denote φ`. -/
@[simp]
theorem isSat_eq_true (A : EffectiveBooleanAlgebra D P) (φ : P) :
    A.isSat φ = true ↔ (A.denote φ).Nonempty := by
  simp [isSat]

/-- Finite disjunction of a list of predicates in an effective Boolean algebra. -/
def orList (A : EffectiveBooleanAlgebra D P) : List P → P
  | [] => A.bot
  | [φ] => φ
  | φ :: ψ :: rest => A.or φ (A.orList (ψ :: rest))

/-- Finite conjunction of a list of predicates in an effective Boolean algebra. -/
def andList (A : EffectiveBooleanAlgebra D P) : List P → P
  | [] => A.top
  | [φ] => φ
  | φ :: ψ :: rest => A.and φ (A.andList (ψ :: rest))

/-- Semantics of `orList` is the union of member denotations. -/
theorem mem_denote_orList (A : EffectiveBooleanAlgebra D P) (l : List P) (d : D) :
    d ∈ A.denote (A.orList l) ↔ ∃ φ ∈ l, d ∈ A.denote φ := by
  induction l with
  | nil => simp [orList]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [orList]
    | cons ψ tail =>
      simp only [orList, denote_or, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨χ, hχ, hd⟩)
        · exact ⟨φ, Or.inl rfl, h⟩
        · exact ⟨χ, Or.inr hχ, hd⟩
      · rintro ⟨χ, rfl | hχ, hd⟩
        · exact Or.inl hd
        · exact Or.inr ⟨χ, hχ, hd⟩

/-- Semantics of `andList` is the intersection of member denotations. -/
theorem mem_denote_andList (A : EffectiveBooleanAlgebra D P) (l : List P) (d : D) :
    d ∈ A.denote (A.andList l) ↔ ∀ φ ∈ l, d ∈ A.denote φ := by
  induction l with
  | nil => simp [andList]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [andList]
    | cons ψ tail =>
      simp only [andList, denote_and, Set.mem_inter_iff, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩ χ (rfl | hχ)
        · exact h1
        · exact h2 χ hχ
      · intro h
        exact ⟨h φ (Or.inl rfl), fun χ hχ ↦ h χ (Or.inr hχ)⟩

end EffectiveBooleanAlgebra

/-- Boolean formulas freely generated from atomic predicates `Atom` by `⊥`, `⊤`, `¬`, `∧`, `∨`
(§2.1, `main.tex:168-171`). -/
inductive BoolFormula (Atom : Type*) where
  /-- Bottom constant `⊥`. -/
  | bot : BoolFormula Atom
  /-- Top constant `⊤`. -/
  | top : BoolFormula Atom
  /-- Atomic predicate from `ℙ₀`. -/
  | atom : Atom → BoolFormula Atom
  /-- Logical negation `¬φ`. -/
  | not : BoolFormula Atom → BoolFormula Atom
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and : BoolFormula Atom → BoolFormula Atom → BoolFormula Atom
  /-- Logical disjunction `φ ∨ ψ`. -/
  | or : BoolFormula Atom → BoolFormula Atom → BoolFormula Atom
  deriving DecidableEq

namespace BoolFormula

variable {Atom : Type*} {D : Type*}

/-- Parse-tree size of a Boolean formula: number of atomic predicates plus number of logic
operators (§3.1, `main.tex:301`). -/
def size : BoolFormula Atom → ℕ
  | .bot => 1
  | .top => 1
  | .atom _ => 1
  | .not φ => 1 + φ.size
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size

/-- Every formula has strictly positive parse-tree size. -/
theorem size_pos (φ : BoolFormula Atom) : 0 < φ.size := by
  cases φ <;> simp [size]

@[simp] theorem size_bot : (bot : BoolFormula Atom).size = 1 := by rfl
@[simp] theorem size_top : (top : BoolFormula Atom).size = 1 := by rfl
@[simp] theorem size_atom (a : Atom) : (atom a).size = 1 := by rfl
@[simp] theorem size_not (φ : BoolFormula Atom) : (not φ).size = 1 + φ.size := by rfl
@[simp] theorem size_and (φ ψ : BoolFormula Atom) :
    (and φ ψ).size = 1 + φ.size + ψ.size := by rfl
@[simp] theorem size_or (φ ψ : BoolFormula Atom) :
    (or φ ψ).size = 1 + φ.size + ψ.size := by rfl

/-- Semantics of a Boolean formula induced by an interpretation of atomic predicates. -/
def denote (atomDenote : Atom → Set D) : BoolFormula Atom → Set D
  | .bot => ∅
  | .top => Set.univ
  | .atom a => atomDenote a
  | .not φ => (φ.denote atomDenote)ᶜ
  | .and φ ψ => φ.denote atomDenote ∩ ψ.denote atomDenote
  | .or φ ψ => φ.denote atomDenote ∪ ψ.denote atomDenote

@[simp] theorem denote_bot (f : Atom → Set D) :
    (bot : BoolFormula Atom).denote f = ∅ := by rfl
@[simp] theorem denote_top (f : Atom → Set D) :
    (top : BoolFormula Atom).denote f = Set.univ := by rfl
@[simp] theorem denote_atom (f : Atom → Set D) (a : Atom) :
    (atom a).denote f = f a := by rfl
@[simp] theorem denote_not (f : Atom → Set D) (φ : BoolFormula Atom) :
    (not φ).denote f = (φ.denote f)ᶜ := by rfl
@[simp] theorem denote_and (f : Atom → Set D) (φ ψ : BoolFormula Atom) :
    (and φ ψ).denote f = φ.denote f ∩ ψ.denote f := by rfl
@[simp] theorem denote_or (f : Atom → Set D) (φ ψ : BoolFormula Atom) :
    (or φ ψ).denote f = φ.denote f ∪ ψ.denote f := by rfl

/-- Decidable membership in `φ.denote atomDenote` from decidable atomic membership. -/
def decMem (atomDenote : Atom → Set D)
    (hDec : ∀ (d : D) (a : Atom), Decidable (d ∈ atomDenote a))
    (d : D) : ∀ φ : BoolFormula Atom, Decidable (d ∈ φ.denote atomDenote)
  | .bot => isFalse (by simp)
  | .top => isTrue (by simp)
  | .atom a => hDec d a
  | .not φ =>
    have := decMem atomDenote hDec d φ
    inferInstanceAs (Decidable (d ∉ φ.denote atomDenote))
  | .and φ ψ =>
    have := decMem atomDenote hDec d φ
    have := decMem atomDenote hDec d ψ
    inferInstanceAs (Decidable (d ∈ φ.denote atomDenote ∧ d ∈ ψ.denote atomDenote))
  | .or φ ψ =>
    have := decMem atomDenote hDec d φ
    have := decMem atomDenote hDec d ψ
    inferInstanceAs (Decidable (d ∈ φ.denote atomDenote ∨ d ∈ ψ.denote atomDenote))

/-- Build an `EffectiveBooleanAlgebra` over `BoolFormula Atom`. -/
def toEffectiveBooleanAlgebra (atomDenote : Atom → Set D)
    (hDecMem : ∀ (d : D) (a : Atom), Decidable (d ∈ atomDenote a))
    (hDecSat : ∀ φ : BoolFormula Atom, Decidable (φ.denote atomDenote).Nonempty) :
    EffectiveBooleanAlgebra D (BoolFormula Atom) where
  denote := BoolFormula.denote atomDenote
  bot := .bot
  top := .top
  or := .or
  and := .and
  not := .not
  denote_bot := rfl
  denote_top := rfl
  denote_or _ _ := rfl
  denote_and _ _ := rfl
  denote_not _ := rfl
  decMem := decMem atomDenote hDecMem
  decSat := hDecSat

@[simp] theorem toEffectiveBooleanAlgebra_denote (atomDenote : Atom → Set D)
    (hDecMem : ∀ (d : D) (a : Atom), Decidable (d ∈ atomDenote a))
    (hDecSat : ∀ φ : BoolFormula Atom, Decidable (φ.denote atomDenote).Nonempty)
    (φ : BoolFormula Atom) :
    (toEffectiveBooleanAlgebra atomDenote hDecMem hDecSat).denote φ = φ.denote atomDenote := by
  rfl

@[simp] theorem toEffectiveBooleanAlgebra_bot (atomDenote : Atom → Set D)
    (hDecMem : ∀ (d : D) (a : Atom), Decidable (d ∈ atomDenote a))
    (hDecSat : ∀ φ : BoolFormula Atom, Decidable (φ.denote atomDenote).Nonempty) :
    (toEffectiveBooleanAlgebra atomDenote hDecMem hDecSat).bot = .bot := by rfl

@[simp] theorem toEffectiveBooleanAlgebra_top (atomDenote : Atom → Set D)
    (hDecMem : ∀ (d : D) (a : Atom), Decidable (d ∈ atomDenote a))
    (hDecSat : ∀ φ : BoolFormula Atom, Decidable (φ.denote atomDenote).Nonempty) :
    (toEffectiveBooleanAlgebra atomDenote hDecMem hDecSat).top = .top := by rfl

@[simp] theorem toEffectiveBooleanAlgebra_or (atomDenote : Atom → Set D)
    (hDecMem : ∀ (d : D) (a : Atom), Decidable (d ∈ atomDenote a))
    (hDecSat : ∀ φ : BoolFormula Atom, Decidable (φ.denote atomDenote).Nonempty)
    (φ ψ : BoolFormula Atom) :
    (toEffectiveBooleanAlgebra atomDenote hDecMem hDecSat).or φ ψ = .or φ ψ := by rfl

@[simp] theorem toEffectiveBooleanAlgebra_and (atomDenote : Atom → Set D)
    (hDecMem : ∀ (d : D) (a : Atom), Decidable (d ∈ atomDenote a))
    (hDecSat : ∀ φ : BoolFormula Atom, Decidable (φ.denote atomDenote).Nonempty)
    (φ ψ : BoolFormula Atom) :
    (toEffectiveBooleanAlgebra atomDenote hDecMem hDecSat).and φ ψ = .and φ ψ := by rfl

@[simp] theorem toEffectiveBooleanAlgebra_not (atomDenote : Atom → Set D)
    (hDecMem : ∀ (d : D) (a : Atom), Decidable (d ∈ atomDenote a))
    (hDecSat : ∀ φ : BoolFormula Atom, Decidable (φ.denote atomDenote).Nonempty)
    (φ : BoolFormula Atom) :
    (toEffectiveBooleanAlgebra atomDenote hDecMem hDecSat).not φ = .not φ := by rfl

/-- A formula is atomic if it is in `ℙ₀` or in `{⊤, ⊥}` (§2.1, `main.tex:169`). -/
inductive IsAtomic : BoolFormula Atom → Prop where
  /-- `⊥` is atomic. -/
  | bot : IsAtomic .bot
  /-- `⊤` is atomic. -/
  | top : IsAtomic .top
  /-- Every `a ∈ ℙ₀` is atomic. -/
  | atom (a : Atom) : IsAtomic (.atom a)

/-- Every atomic formula has parse-tree size `1`. -/
theorem IsAtomic.size_eq_one {φ : BoolFormula Atom} (h : φ.IsAtomic) : φ.size = 1 := by
  cases h <;> rfl

/-- A formula is basic if it is a conjunction of atomic formulas (§2.1, `main.tex:171`). -/
inductive IsBasic : BoolFormula Atom → Prop where
  /-- Every atomic formula is basic. -/
  | atomic {φ : BoolFormula Atom} : φ.IsAtomic → IsBasic φ
  /-- Conjunction of basic formulas is basic. -/
  | and {φ ψ : BoolFormula Atom} : IsBasic φ → IsBasic ψ → IsBasic (.and φ ψ)

/-- A formula is in disjunctive normal form (DNF) if it is a disjunction of basic formulas. -/
inductive IsDNF : BoolFormula Atom → Prop where
  /-- Every basic formula is in DNF. -/
  | basic {φ : BoolFormula Atom} : φ.IsBasic → IsDNF φ
  /-- Disjunction of DNF formulas is in DNF. -/
  | or {φ ψ : BoolFormula Atom} : IsDNF φ → IsDNF ψ → IsDNF (.or φ ψ)

/-- Conjunction of a list of formulas (returns `⊤` on empty list). -/
@[expose] def conjList : List (BoolFormula Atom) → BoolFormula Atom
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (conjList (ψ :: rest))

/-- Disjunction of a list of formulas (returns `⊥` on empty list). -/
@[expose] def disjList : List (BoolFormula Atom) → BoolFormula Atom
  | [] => .bot
  | [φ] => φ
  | φ :: ψ :: rest => .or φ (disjList (ψ :: rest))

@[simp] theorem conjList_nil : (conjList ([] : List (BoolFormula Atom))) = .top := rfl
@[simp] theorem conjList_singleton (φ : BoolFormula Atom) : conjList [φ] = φ := rfl
@[simp] theorem conjList_cons_cons (φ ψ : BoolFormula Atom) (rest : List (BoolFormula Atom)) :
    conjList (φ :: ψ :: rest) = .and φ (conjList (ψ :: rest)) := rfl

@[simp] theorem disjList_nil : (disjList ([] : List (BoolFormula Atom))) = .bot := rfl
@[simp] theorem disjList_singleton (φ : BoolFormula Atom) : disjList [φ] = φ := rfl
@[simp] theorem disjList_cons_cons (φ ψ : BoolFormula Atom) (rest : List (BoolFormula Atom)) :
    disjList (φ :: ψ :: rest) = .or φ (disjList (ψ :: rest)) := rfl

/-- Semantics of `conjList`. -/
theorem mem_denote_conjList (f : Atom → Set D) (l : List (BoolFormula Atom)) (d : D) :
    d ∈ (conjList l).denote f ↔ ∀ φ ∈ l, d ∈ φ.denote f := by
  induction l with
  | nil => simp [conjList]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [conjList]
    | cons ψ tail =>
      simp only [conjList, denote_and, Set.mem_inter_iff, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩ χ (rfl | hχ)
        · exact h1
        · exact h2 χ hχ
      · intro h
        exact ⟨h φ (Or.inl rfl), fun χ hχ ↦ h χ (Or.inr hχ)⟩

/-- Semantics of `disjList`. -/
theorem mem_denote_disjList (f : Atom → Set D) (l : List (BoolFormula Atom)) (d : D) :
    d ∈ (disjList l).denote f ↔ ∃ φ ∈ l, d ∈ φ.denote f := by
  induction l with
  | nil => simp [disjList]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [disjList]
    | cons ψ tail =>
      simp only [disjList, denote_or, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨χ, hχ, hd⟩)
        · exact ⟨φ, Or.inl rfl, h⟩
        · exact ⟨χ, Or.inr hχ, hd⟩
      · rintro ⟨χ, rfl | hχ, hd⟩
        · exact Or.inl hd
        · exact Or.inr ⟨χ, hχ, hd⟩

/-- Conjunction of basic formulas is basic. -/
theorem isBasic_conjList {l : List (BoolFormula Atom)} (h : ∀ φ ∈ l, φ.IsBasic) :
    (conjList l).IsBasic := by
  induction l with
  | nil => exact .atomic .top
  | cons φ rest ih =>
    cases rest with
    | nil => exact h φ (by simp)
    | cons ψ tail =>
      exact .and (h φ (by simp)) (ih (fun χ hχ ↦ h χ (List.mem_cons_of_mem φ hχ)))

/-- Disjunction of DNF formulas is in DNF. -/
theorem isDNF_disjList {l : List (BoolFormula Atom)} (h : ∀ φ ∈ l, φ.IsDNF) :
    (disjList l).IsDNF := by
  induction l with
  | nil => exact .basic (.atomic .bot)
  | cons φ rest ih =>
    cases rest with
    | nil => exact h φ (by simp)
    | cons ψ tail =>
      exact .or (h φ (by simp)) (ih (fun χ hχ ↦ h χ (List.mem_cons_of_mem φ hχ)))

/-- Size bound for `disjList` of formulas of size `≤ s`. -/
theorem size_disjList_le (l : List (BoolFormula Atom)) {s : ℕ} (hs : ∀ φ ∈ l, φ.size ≤ s) :
    (disjList l).size ≤ max 1 (l.length * (s + 1)) := by
  induction l with
  | nil => simp [disjList]
  | cons φ rest ih =>
    cases rest with
    | nil =>
      simp only [disjList, List.length_singleton, one_mul]
      have hφ := hs φ (by simp)
      omega
    | cons ψ tail =>
      have hφ := hs φ (by simp)
      have ih' := ih (fun χ hχ ↦ hs χ (List.mem_cons_of_mem φ hχ))
      simp only [disjList, size_or, List.length_cons] at ih' ⊢
      have hlen : 1 ≤ (tail.length + 1) * (s + 1) := by
        exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have : max 1 ((tail.length + 1) * (s + 1)) = (tail.length + 1) * (s + 1) :=
        Nat.max_eq_right hlen
      rw [this] at ih'
      have hlen2 : 1 ≤ (tail.length + 1 + 1) * (s + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      rw [Nat.max_eq_right hlen2]
      calc 1 + φ.size + (disjList (ψ :: tail)).size
          ≤ 1 + s + (tail.length + 1) * (s + 1) := by omega
        _ = (tail.length + 1 + 1) * (s + 1) := by ring

/-- Exact parse-tree size of `disjList` of atomic formulas. -/
theorem size_disjList_atomic {l : List (BoolFormula Atom)}
    (h : ∀ φ ∈ l, φ.IsAtomic) :
    (disjList l).size = if l = [] then 1 else 2 * l.length - 1 := by
  induction l with
  | nil => simp [disjList]
  | cons φ rest ih =>
    cases rest with
    | nil =>
      simp only [disjList, List.cons_ne_self, List.length_singleton, ↓reduceIte]
      have hφ := (h φ (by simp)).size_eq_one
      omega
    | cons ψ tail =>
      have hφ := (h φ (by simp)).size_eq_one
      have ih' := ih (fun χ hχ ↦ h χ (List.mem_cons_of_mem φ hχ))
      simp only [disjList, size_or, List.cons_ne_nil, ↓reduceIte, List.length_cons] at ih' ⊢
      omega

/-- Size bound for `conjList` of formulas of size `≤ s`. -/
theorem size_conjList_le (l : List (BoolFormula Atom)) {s : ℕ} (hs : ∀ φ ∈ l, φ.size ≤ s) :
    (conjList l).size ≤ max 1 (l.length * (s + 1)) := by
  induction l with
  | nil => simp [conjList]
  | cons φ rest ih =>
    cases rest with
    | nil =>
      simp only [conjList, List.length_singleton, one_mul]
      have hφ := hs φ (by simp)
      omega
    | cons ψ tail =>
      have hφ := hs φ (by simp)
      have ih' := ih (fun χ hχ ↦ hs χ (List.mem_cons_of_mem φ hχ))
      simp only [conjList, size_and, List.length_cons] at ih' ⊢
      have hlen : 1 ≤ (tail.length + 1) * (s + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      rw [Nat.max_eq_right hlen] at ih'
      have hlen2 : 1 ≤ (tail.length + 1 + 1) * (s + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      rw [Nat.max_eq_right hlen2]
      calc 1 + φ.size + (conjList (ψ :: tail)).size
          ≤ 1 + s + (tail.length + 1) * (s + 1) := by omega
        _ = (tail.length + 1 + 1) * (s + 1) := by ring

/-- Exact size bound for `orList` in an algebra generated from `BoolFormula Atom`. -/
theorem size_orList_le (A : EffectiveBooleanAlgebra D (BoolFormula Atom))
    (hBot : A.bot = .bot) (hOr : ∀ φ ψ, A.or φ ψ = .or φ ψ)
    (l : List (BoolFormula Atom)) {s : ℕ} (hs : ∀ φ ∈ l, φ.size ≤ s) :
    (A.orList l).size ≤ max 1 (l.length * (s + 1)) := by
  have heq : ∀ l : List (BoolFormula Atom), A.orList l = disjList l := by
    intro l'
    induction l' with
    | nil => exact hBot
    | cons φ rest ih =>
      cases rest with
      | nil => rfl
      | cons ψ tail => simp [EffectiveBooleanAlgebra.orList, disjList, hOr, ih]
  rw [heq l]
  exact size_disjList_le l hs

/-- Exact size bound for `andList` in an algebra generated from `BoolFormula Atom`. -/
theorem size_andList_le (A : EffectiveBooleanAlgebra D (BoolFormula Atom))
    (hTop : A.top = .top) (hAnd : ∀ φ ψ, A.and φ ψ = .and φ ψ)
    (l : List (BoolFormula Atom)) {s : ℕ} (hs : ∀ φ ∈ l, φ.size ≤ s) :
    (A.andList l).size ≤ max 1 (l.length * (s + 1)) := by
  have heq : ∀ l : List (BoolFormula Atom), A.andList l = conjList l := by
    intro l'
    induction l' with
    | nil => exact hTop
    | cons φ rest ih =>
      cases rest with
      | nil => rfl
      | cons ψ tail => simp [EffectiveBooleanAlgebra.andList, conjList, hAnd, ih]
  rw [heq l]
  exact size_conjList_le l hs

/-- Closure property of an atomic predicate system stating that every negated atomic predicate
is semantically a single atomic predicate (e.g. the propositional algebra, Example 2). -/
structure HasAtomicNegation (atomDenote : Atom → Set D) where
  /-- Atomic negation map. -/
  negAtom : Atom → Atom
  /-- Semantics of `negAtom`. -/
  denote_negAtom : ∀ a : Atom, atomDenote (negAtom a) = (atomDenote a)ᶜ

/-- Closure property stating that every negated atomic predicate decomposes as a finite
pairwise-disjoint union of basic formulas (satisfied by both propositional and monotonic
algebras). -/
structure HasDisjointBasicNegation (atomDenote : Atom → Set D) where
  /-- Pairwise-disjoint basic formulas partitioning `(atomDenote a)ᶜ`. -/
  negParts : Atom → List (BoolFormula Atom)
  /-- Every part is basic. -/
  parts_basic : ∀ a : Atom, ∀ φ ∈ negParts a, φ.IsBasic
  /-- Parts have pairwise disjoint denotations. -/
  parts_pairwise_disjoint : ∀ a : Atom,
    (negParts a).Pairwise (fun φ ψ ↦ Disjoint (φ.denote atomDenote) (ψ.denote atomDenote))
  /-- Union of parts equals `(atomDenote a)ᶜ`. -/
  denote_parts : ∀ (a : Atom) (d : D),
    d ∈ (atomDenote a)ᶜ ↔ ∃ φ ∈ negParts a, d ∈ φ.denote atomDenote

/-- Every atomic negation closure yields a disjoint basic negation decomposition. -/
def HasAtomicNegation.toDisjointBasic {atomDenote : Atom → Set D}
    (h : HasAtomicNegation atomDenote) : HasDisjointBasicNegation atomDenote where
  negParts a := [.atom (h.negAtom a)]
  parts_basic a φ hφ := by
    simp only [List.mem_singleton] at hφ
    subst hφ
    exact .atomic (.atom _)
  parts_pairwise_disjoint _ := List.pairwise_singleton _ _
  denote_parts a d := by
    simp [h.denote_negAtom]

end BoolFormula

/-! ### Example 2: Propositional Algebra and Non-Monotonicity (§2.1, §3) -/

/-- A literal over `k` atomic propositions `AP = {p_1, …, p_k}`: `pos = true` denotes `p_i`,
`pos = false` denotes `¬p_i` (Example 2, `main.tex:181-187`). -/
@[ext]
structure PropLiteral (k : ℕ) where
  /-- Index of the atomic proposition. -/
  var : Fin k
  /-- Polarity (`true` for positive `p_i`, `false` for negated `¬p_i`). -/
  pos : Bool
  deriving DecidableEq

/-- Semantics of a propositional literal over Boolean valuations `Fin k → Bool`
(Example 2, `main.tex:186`). -/
def propLiteralDenote (k : ℕ) (lit : PropLiteral k) : Set (Fin k → Bool) :=
  {v : Fin k → Bool | v lit.var = lit.pos}

@[simp] theorem mem_propLiteralDenote (k : ℕ) (lit : PropLiteral k) (v : Fin k → Bool) :
    v ∈ propLiteralDenote k lit ↔ v lit.var = lit.pos := by rfl

/-- Decidable membership for a propositional literal. -/
def decMemPropLiteral (k : ℕ) (v : Fin k → Bool) (lit : PropLiteral k) :
    Decidable (v ∈ propLiteralDenote k lit) :=
  inferInstanceAs (Decidable (v lit.var = lit.pos))

/-- The propositional Boolean algebra over `k` atomic propositions (Example 2,
`main.tex:181-187`). -/
def propositionalAlgebra (k : ℕ) :
    EffectiveBooleanAlgebra (Fin k → Bool) (BoolFormula (PropLiteral k)) :=
  BoolFormula.toEffectiveBooleanAlgebra (propLiteralDenote k) (decMemPropLiteral k)
    (fun φ ↦
      have : ∀ v, Decidable (v ∈ φ.denote (propLiteralDenote k)) :=
        fun v ↦ BoolFormula.decMem (propLiteralDenote k) (decMemPropLiteral k) v φ
      inferInstanceAs (Decidable (∃ v : Fin k → Bool, v ∈ φ.denote (propLiteralDenote k))))

@[simp] theorem propositionalAlgebra_denote (k : ℕ) (φ : BoolFormula (PropLiteral k)) :
    (propositionalAlgebra k).denote φ = φ.denote (propLiteralDenote k) := by rfl

@[simp] theorem propositionalAlgebra_bot (k : ℕ) :
    (propositionalAlgebra k).bot = .bot := by rfl

@[simp] theorem propositionalAlgebra_top (k : ℕ) :
    (propositionalAlgebra k).top = .top := by rfl

@[simp] theorem propositionalAlgebra_or (k : ℕ) (φ ψ : BoolFormula (PropLiteral k)) :
    (propositionalAlgebra k).or φ ψ = .or φ ψ := by rfl

@[simp] theorem propositionalAlgebra_and (k : ℕ) (φ ψ : BoolFormula (PropLiteral k)) :
    (propositionalAlgebra k).and φ ψ = .and φ ψ := by rfl

@[simp] theorem propositionalAlgebra_not (k : ℕ) (φ : BoolFormula (PropLiteral k)) :
    (propositionalAlgebra k).not φ = .not φ := by rfl

/-- The propositional algebra has exact atomic negation (`¬p_i` and `p_i` are both in `ℙ₀`). -/
def propositionalHasAtomicNegation (k : ℕ) :
    BoolFormula.HasAtomicNegation (propLiteralDenote k) where
  negAtom lit := ⟨lit.var, !lit.pos⟩
  denote_negAtom lit := by
    ext v
    simp only [propLiteralDenote, Set.mem_ofPred_eq, Set.mem_compl_iff]
    cases h : v lit.var <;> cases lit.pos <;> simp

/-- Helper: every half-open interval `{d | a ≤ emb d ∧ emb d < b}` is order-convex. -/
private theorem interval_order_convex {D E : Type*} [LinearOrder E] (emb : D → E)
    {a b : E} {x y z : D}
    (hxy : emb x ≤ emb y) (hyz : emb y ≤ emb z)
    (hx : a ≤ emb x ∧ emb x < b) (hz : a ≤ emb z ∧ emb z < b) :
    a ≤ emb y ∧ emb y < b :=
  ⟨le_trans hx.1 hxy, lt_of_le_of_lt hyz hz.2⟩

/-- Non-monotonicity of the propositional algebra for `k ≥ 2` (§3, `main.tex:255`):
there is no linear endpoint order `E` and injection `emb : (Fin k → Bool) → E` such that
every atomic propositional predicate is a half-open interval `{v | a ≤ emb v ∧ emb v < b}`. -/
theorem nonMonotonic_propositionalAlgebra {k : ℕ} (hk : 2 ≤ k)
    (E : Type*) [LinearOrder E] (emb : (Fin k → Bool) → E) (hemb : Function.Injective emb) :
    ¬ (∀ lit : PropLiteral k, ∃ a b : E,
      propLiteralDenote k lit = {v | a ≤ emb v ∧ emb v < b}) := by
  intro hInt
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let v00 : Fin k → Bool := fun _ ↦ false
  let v01 : Fin k → Bool := fun i ↦ decide (i = i1)
  let v10 : Fin k → Bool := fun i ↦ decide (i = i0)
  let v11 : Fin k → Bool := fun i ↦ decide (i = i0 ∨ i = i1)
  have hconvex : ∀ lit : PropLiteral k, ∀ x y z : Fin k → Bool,
      emb x ≤ emb y → emb y ≤ emb z →
      x ∈ propLiteralDenote k lit → z ∈ propLiteralDenote k lit →
      y ∈ propLiteralDenote k lit := by
    intro lit x y z hxy hyz hx hz
    obtain ⟨a, b, hab⟩ := hInt lit
    rw [hab] at hx hz ⊢
    exact interval_order_convex emb hxy hyz hx hz
  have hsep : ∀ (j : Fin k) (x₁ x₂ y₁ y₂ : Fin k → Bool),
      x₁ j = false → x₂ j = false → y₁ j = true → y₂ j = true →
      (emb x₁ < emb y₁ ∧ emb x₂ < emb y₂) ∨ (emb y₁ < emb x₁ ∧ emb y₂ < emb x₂) := by
    intro j x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
    have hneq1 : emb x₁ ≠ emb y₁ := fun h ↦ by
      have := hemb h
      rw [this, hy₁] at hx₁
      exact Bool.noConfusion hx₁
    have hneq2 : emb x₂ ≠ emb y₂ := fun h ↦ by
      have := hemb h
      rw [this, hy₂] at hx₂
      exact Bool.noConfusion hx₂
    rcases lt_or_gt_of_ne hneq1 with h1 | h1 <;> rcases lt_or_gt_of_ne hneq2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exfalso
      rcases le_total (emb x₁) (emb y₂) with hxy | hyx
      · rcases le_total (emb y₁) (emb x₂) with h3 | h3
        · have := hconvex ⟨j, false⟩ x₁ y₁ x₂ (le_of_lt h1) h3 hx₁ hx₂
          rw [propLiteralDenote, Set.mem_ofPred_eq, hy₁] at this
          exact Bool.noConfusion this
        · have := hconvex ⟨j, true⟩ y₂ x₂ y₁ (le_of_lt h2) h3 hy₂ hy₁
          rw [propLiteralDenote, Set.mem_ofPred_eq, hx₂] at this
          exact Bool.noConfusion this
      · have := hconvex ⟨j, true⟩ y₂ x₁ y₁ hyx (le_of_lt h1) hy₂ hy₁
        rw [propLiteralDenote, Set.mem_ofPred_eq, hx₁] at this
        exact Bool.noConfusion this
    · exfalso
      rcases le_total (emb y₁) (emb x₂) with h3 | h3
      · rcases le_total (emb x₁) (emb y₂) with h4 | h4
        · have := hconvex ⟨j, true⟩ y₁ x₁ y₂ (le_of_lt h1) h4 hy₁ hy₂
          rw [propLiteralDenote, Set.mem_ofPred_eq, hx₁] at this
          exact Bool.noConfusion this
        · have := hconvex ⟨j, false⟩ x₂ y₂ x₁ (le_of_lt h2) h4 hx₂ hx₁
          rw [propLiteralDenote, Set.mem_ofPred_eq, hy₂] at this
          exact Bool.noConfusion this
      · have := hconvex ⟨j, false⟩ x₂ y₁ x₁ h3 (le_of_lt h1) hx₂ hx₁
        rw [propLiteralDenote, Set.mem_ofPred_eq, hy₁] at this
        exact Bool.noConfusion this
    · exact Or.inr ⟨h1, h2⟩
  -- For `i0`: compare `(v00, v01)` (false) against `(v10, v11)` (true), and in particular
  -- `v01` vs `v10` and `v00` vs `v11`.
  have h01_f : v01 i0 = false := by simp [v01, hi01]
  have h00_f0 : v00 i0 = false := rfl
  have h10_t0 : v10 i0 = true := by simp [v10]
  have h11_t0 : v11 i0 = true := by simp [v11]
  have h00_f1 : v00 i1 = false := rfl
  have h10_f1 : v10 i1 = false := by simp [v10, hi01.symm]
  have h01_t1 : v01 i1 = true := by simp [v01]
  have h11_t1 : v11 i1 = true := by simp [v11]
  -- Apply `hsep` to `i0` on `(v00, v01)` vs `(v11, v10)` and to `i1` on `(v00, v10)` vs
  -- `(v11, v01)`.
  rcases hsep i0 v00 v01 v11 v10 h00_f0 h01_f h11_t0 h10_t0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
  rcases hsep i1 v00 v10 v11 v01 h00_f1 h10_f1 h11_t1 h01_t1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact lt_asymm hb hd
  · exact lt_asymm ha hc
  · exact lt_asymm ha hc
  · exact lt_asymm hb hd

/-! ### Section 2.2: Symbolic Finite-State Automata -/

/-- A symbolic transition `⟨src, pred, dst⟩ ∈ Q × ℙ × Q` (§2.2, `main.tex:199`). -/
@[ext]
structure Transition (Q : Type*) (P : Type*) where
  /-- Source state. -/
  src : Q
  /-- Guard predicate. -/
  pred : P
  /-- Target state. -/
  dst : Q
  deriving DecidableEq

/-- A symbolic finite-state automaton (SFA) `⟨A, Q, q₀, δ, F⟩` (§2.2, `main.tex:192-199`). -/
structure SFA {D : Type*} {P : Type*} (A : EffectiveBooleanAlgebra D P) (Q : Type*) where
  /-- Initial state `q₀ ∈ Q`. -/
  start : Q
  /-- Finite transition relation `δ ⊆ Q × ℙ × Q`. -/
  transitions : Finset (Transition Q P)
  /-- Accepting states `F ⊆ Q`. -/
  accept : Finset Q

namespace SFA

variable {D : Type*} {P : Type*} {A : EffectiveBooleanAlgebra D P} {Q : Type*}

/-- Reachability along a word `w` from state `q` to `q'` in an SFA (§2.2, `main.tex:205-208`). -/
inductive RunFrom (M : SFA A Q) : Q → List D → Q → Prop where
  /-- Empty word stays at the same state. -/
  | nil (q : Q) : RunFrom M q [] q
  /-- One symbolic transition step followed by the remaining run. -/
  | cons {q q₁ q₂ : Q} {d : D} {w : List D} {ψ : P} :
      ⟨q, ψ, q₁⟩ ∈ M.transitions → d ∈ A.denote ψ → RunFrom M q₁ w q₂ → RunFrom M q (d :: w) q₂

/-- Explicit transition-sequence run predicate matching `main.tex:205-208` 1:1. -/
def IsRun (M : SFA A Q) : Q → List D → List (Transition Q P) → Q → Prop
  | q, [], [], q' => q = q'
  | q, d :: w, t :: ts, q' =>
      t ∈ M.transitions ∧ t.src = q ∧ d ∈ A.denote t.pred ∧ M.IsRun t.dst w ts q'
  | _, _, _, _ => False

/-- `RunFrom` is equivalent to the existence of a valid transition sequence `IsRun`. -/
theorem runFrom_iff_exists_isRun (M : SFA A Q) (q q' : Q) (w : List D) :
    M.RunFrom q w q' ↔ ∃ ts, M.IsRun q w ts q' := by
  constructor
  · intro h
    induction h with
    | nil q => exact ⟨[], rfl⟩
    | cons ht hd _ ih =>
      obtain ⟨ts, hts⟩ := ih
      exact ⟨⟨_, _, _⟩ :: ts, ht, rfl, hd, hts⟩
  · rintro ⟨ts, hts⟩
    induction w generalizing q ts with
    | nil =>
      cases ts with
      | nil =>
        cases hts
        exact .nil q'
      | cons _ _ => exact False.elim hts
    | cons d w ih =>
      cases ts with
      | nil => exact False.elim hts
      | cons t ts =>
        obtain ⟨ht, rfl, hd, hrest⟩ := hts
        exact .cons ht hd (ih t.dst ts hrest)

/-- Concatenation of runs on appended words. -/
theorem RunFrom.append {M : SFA A Q} {q₁ q₂ q₃ : Q} {u v : List D}
    (hu : M.RunFrom q₁ u q₂) (hv : M.RunFrom q₂ v q₃) : M.RunFrom q₁ (u ++ v) q₃ := by
  induction hu with
  | nil _ => exact hv
  | cons ht hd _ ih => exact .cons ht hd (ih hv)

/-- Splitting a run on an appended word. -/
theorem runFrom_append_iff {M : SFA A Q} {q₁ q₃ : Q} {u v : List D} :
    M.RunFrom q₁ (u ++ v) q₃ ↔ ∃ q₂, M.RunFrom q₁ u q₂ ∧ M.RunFrom q₂ v q₃ := by
  constructor
  · intro h
    induction u generalizing q₁ with
    | nil => exact ⟨q₁, .nil q₁, h⟩
    | cons d u ih =>
      cases h with
      | cons ht hd hrest =>
        obtain ⟨q₂, hu, hv⟩ := ih hrest
        exact ⟨q₂, .cons ht hd hu, hv⟩
  · rintro ⟨q₂, hu, hv⟩
    exact hu.append hv

/-- A word is accepted by `M` if there is a run from `M.start` to an accepting state
(§2.2, `main.tex:209-210`). -/
def Accepts (M : SFA A Q) (w : List D) : Prop :=
  ∃ q ∈ M.accept, M.RunFrom M.start w q

/-- `Cslib.Automata.Acceptor` instance for symbolic finite-state automata. -/
instance : Acceptor (SFA A Q) D where
  Accepts := SFA.Accepts

/-- The formal language `ℒ(M) ⊆ D*` accepted by an SFA `M` (§2.2, `main.tex:210-211`). -/
def language (M : SFA A Q) : Language D :=
  Acceptor.language M

/-- Characterization of membership in `M.language`. -/
theorem mem_language_iff (M : SFA A Q) (w : List D) :
    w ∈ M.language ↔ ∃ q ∈ M.accept, M.RunFrom M.start w q :=
  Iff.rfl

/-! ### Section 2.2 & Section 3: Determinism, Completeness, and Special Forms -/

/-- An SFA is deterministic if for every state and concrete letter there is at most one matching
outgoing transition (§2.2, `main.tex:213-214`). -/
def IsDeterministic (M : SFA A Q) : Prop :=
  ∀ t₁ ∈ M.transitions, ∀ t₂ ∈ M.transitions,
    t₁.src = t₂.src → ∀ d : D, d ∈ A.denote t₁.pred → d ∈ A.denote t₂.pred → t₁ = t₂

/-- Characterization of `SFA.IsDeterministic`. -/
theorem isDeterministic_iff (M : SFA A Q) :
    M.IsDeterministic ↔
      ∀ t₁ ∈ M.transitions, ∀ t₂ ∈ M.transitions,
        t₁.src = t₂.src → ∀ d : D, d ∈ A.denote t₁.pred → d ∈ A.denote t₂.pred → t₁ = t₂ :=
  Iff.rfl

/-- Equivalence between `IsDeterministic` and the paper's cardinality formulation
`|{⟨q, ψ, q'⟩ ∈ δ : σ ∈ ⟦ψ⟧}| ≤ 1` (`main.tex:214`). -/
theorem isDeterministic_iff_card_le_one [DecidableEq Q] (M : SFA A Q) :
    M.IsDeterministic ↔
      ∀ (q : Q) (d : D),
        (M.transitions.filter (fun t ↦ t.src = q ∧ A.evalMem d t.pred = true)).card ≤ 1 := by
  constructor
  · intro hDet q d
    refine Finset.card_le_one.mpr ?_
    intro t₁ ht₁ t₂ ht₂
    simp only [Finset.mem_filter, EffectiveBooleanAlgebra.evalMem_eq_true] at ht₁ ht₂
    exact hDet t₁ ht₁.1 t₂ ht₂.1 (ht₁.2.1.trans ht₂.2.1.symm) d ht₁.2.2 ht₂.2.2
  · intro hCard t₁ ht₁ t₂ ht₂ hsrc d hd₁ hd₂
    have h1 : t₁ ∈ M.transitions.filter (fun t ↦ t.src = t₁.src ∧ A.evalMem d t.pred = true) := by
      simp [ht₁, hd₁]
    have h2 : t₂ ∈ M.transitions.filter (fun t ↦ t.src = t₁.src ∧ A.evalMem d t.pred = true) := by
      simp [ht₂, hsrc.symm, hd₂]
    exact Finset.card_le_one.mp (hCard t₁.src d) t₁ h1 t₂ h2

/-- An SFA is complete if for every state and concrete letter there is at least one matching
outgoing transition (§2.2, `main.tex:215-216`). -/
def IsComplete (M : SFA A Q) : Prop :=
  ∀ (q : Q) (d : D), ∃ t ∈ M.transitions, t.src = q ∧ d ∈ A.denote t.pred

/-- Characterization of `SFA.IsComplete`. -/
theorem isComplete_iff (M : SFA A Q) :
    M.IsComplete ↔ ∀ (q : Q) (d : D), ∃ t ∈ M.transitions, t.src = q ∧ d ∈ A.denote t.pred :=
  Iff.rfl

/-- Equivalence between `IsComplete` and the paper's cardinality formulation
`1 ≤ |{⟨q, ψ, q'⟩ ∈ δ : σ ∈ ⟦ψ⟧}|` (`main.tex:215`). -/
theorem isComplete_iff_one_le_card [DecidableEq Q] (M : SFA A Q) :
    M.IsComplete ↔
      ∀ (q : Q) (d : D),
        1 ≤ (M.transitions.filter (fun t ↦ t.src = q ∧ A.evalMem d t.pred = true)).card := by
  constructor
  · intro hComp q d
    obtain ⟨t, ht, hsrc, hd⟩ := hComp q d
    exact Finset.one_le_card.mpr ⟨t, by simp [ht, hsrc, hd]⟩
  · intro hCard q d
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hCard q d))
    simp only [Finset.mem_filter, EffectiveBooleanAlgebra.evalMem_eq_true] at ht
    exact ⟨t, ht.1, ht.2.1, ht.2.2⟩

/-- Unique runs in deterministic SFAs. -/
theorem RunFrom.unique_of_det {M : SFA A Q} (hDet : M.IsDeterministic)
    {q q₁ q₂ : Q} {w : List D} (h₁ : M.RunFrom q w q₁) (h₂ : M.RunFrom q w q₂) : q₁ = q₂ := by
  induction h₁ generalizing q₂ with
  | nil _ =>
    cases h₂
    rfl
  | cons ht₁ hd₁ _ ih =>
    cases h₂ with
    | cons ht₂ hd₂ hrest =>
      have heq := hDet _ ht₁ _ ht₂ rfl _ hd₁ hd₂
      cases heq
      exact ih hrest

/-- Existence of runs in complete SFAs. -/
theorem exists_runFrom_of_complete {M : SFA A Q} (hComp : M.IsComplete)
    (q : Q) (w : List D) : ∃ q', M.RunFrom q w q' := by
  induction w generalizing q with
  | nil => exact ⟨q, .nil q⟩
  | cons d w ih =>
    obtain ⟨t, ht, hsrc, hd⟩ := hComp q d
    obtain ⟨q', hq'⟩ := ih t.dst
    cases t
    simp only at hsrc hd
    subst hsrc
    exact ⟨q', .cons ht hd hq'⟩

/-- An SFA is normalized if there is at most one transition between any ordered pair of states
(§3, `main.tex:228`). -/
def IsNormalized (M : SFA A Q) : Prop :=
  ∀ t₁ ∈ M.transitions, ∀ t₂ ∈ M.transitions,
    t₁.src = t₂.src → t₁.dst = t₂.dst → t₁ = t₂

/-- Characterization of `SFA.IsNormalized`. -/
theorem isNormalized_iff (M : SFA A Q) :
    M.IsNormalized ↔
      ∀ t₁ ∈ M.transitions, ∀ t₂ ∈ M.transitions,
        t₁.src = t₂.src → t₁.dst = t₂.dst → t₁ = t₂ :=
  Iff.rfl

/-- Equivalence between `IsNormalized` and the cardinality bound per state pair. -/
theorem isNormalized_iff_card_le_one [DecidableEq Q] (M : SFA A Q) :
    M.IsNormalized ↔
      ∀ q q' : Q, (M.transitions.filter (fun t ↦ t.src = q ∧ t.dst = q')).card ≤ 1 := by
  constructor
  · intro hNorm q q'
    refine Finset.card_le_one.mpr ?_
    intro t₁ ht₁ t₂ ht₂
    simp only [Finset.mem_filter] at ht₁ ht₂
    exact hNorm t₁ ht₁.1 t₂ ht₂.1 (ht₁.2.1.trans ht₂.2.1.symm) (ht₁.2.2.trans ht₂.2.2.symm)
  · intro hCard t₁ ht₁ t₂ ht₂ hsrc hdst
    have h1 : t₁ ∈ M.transitions.filter (fun t ↦ t.src = t₁.src ∧ t.dst = t₁.dst) := by
      simp [ht₁]
    have h2 : t₂ ∈ M.transitions.filter (fun t ↦ t.src = t₁.src ∧ t.dst = t₁.dst) := by
      simp [ht₂, hsrc.symm, hdst.symm]
    exact Finset.card_le_one.mp (hCard t₁.src t₁.dst) t₁ h1 t₂ h2

/-- An SFA is feasible if every transition predicate is satisfiable (§3, `main.tex:237`). -/
def IsFeasible (M : SFA A Q) : Prop :=
  ∀ t ∈ M.transitions, (A.denote t.pred).Nonempty

/-- Characterization of `SFA.IsFeasible`. -/
theorem isFeasible_iff (M : SFA A Q) :
    M.IsFeasible ↔ ∀ t ∈ M.transitions, (A.denote t.pred).Nonempty :=
  Iff.rfl

/-- An SFA over a generated Boolean algebra is neat if every transition predicate is basic
(§3, `main.tex:231-232`). -/
def IsNeat {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (M : SFA A Q) : Prop :=
  ∀ t ∈ M.transitions, t.pred.IsBasic

/-- Characterization of `SFA.IsNeat`. -/
theorem isNeat_iff {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (M : SFA A Q) : M.IsNeat ↔ ∀ t ∈ M.transitions, t.pred.IsBasic :=
  Iff.rfl

/-- An SFA over a generated Boolean algebra is atomic-neat if every transition predicate is atomic.
-/
def IsAtomicNeat {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (M : SFA A Q) : Prop :=
  ∀ t ∈ M.transitions, t.pred.IsAtomic

/-- Characterization of `SFA.IsAtomicNeat`. -/
theorem isAtomicNeat_iff {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (M : SFA A Q) : M.IsAtomicNeat ↔ ∀ t ∈ M.transitions, t.pred.IsAtomic :=
  Iff.rfl

/-- Every atomic-neat SFA is neat. -/
theorem IsAtomicNeat.isNeat {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    {M : SFA A Q} (h : M.IsAtomicNeat) : M.IsNeat :=
  fun t ht ↦ .atomic (h t ht)

/-! ### Section 3.1: Size Parameters `⟨n, m, l⟩` -/

/-- Number of states `n = |Q|` (§3.1, `main.tex:300`). -/
def stateCount [Fintype Q] (_ : SFA A Q) : ℕ :=
  Fintype.card Q

@[simp] theorem stateCount_eq [Fintype Q] (M : SFA A Q) :
    M.stateCount = Fintype.card Q := by rfl

/-- Outgoing transitions from a state `q`. -/
def outTransitions [DecidableEq Q] (M : SFA A Q) (q : Q) : Finset (Transition Q P) :=
  M.transitions.filter (fun t ↦ t.src = q)

@[simp] theorem mem_outTransitions [DecidableEq Q] (M : SFA A Q) (q : Q) (t : Transition Q P) :
    t ∈ M.outTransitions q ↔ t ∈ M.transitions ∧ t.src = q := by
  simp [outTransitions]

/-- Out-degree of a state `q`. -/
def outDegree [DecidableEq Q] (M : SFA A Q) (q : Q) : ℕ :=
  (M.outTransitions q).card

@[simp] theorem outDegree_eq [DecidableEq Q] (M : SFA A Q) (q : Q) :
    M.outDegree q = (M.outTransitions q).card := by rfl

/-- Maximal out-degree `m` of a state (§3.1, `main.tex:300`). -/
def maxOutDegree [Fintype Q] [DecidableEq Q] (M : SFA A Q) : ℕ :=
  Finset.univ.sup M.outDegree

/-- Upper-bound characterization of `M.maxOutDegree`. -/
theorem maxOutDegree_le_iff [Fintype Q] [DecidableEq Q] (M : SFA A Q) {k : ℕ} :
    M.maxOutDegree ≤ k ↔ ∀ q : Q, M.outDegree q ≤ k := by
  simp [maxOutDegree]

/-- Every state's out-degree is bounded by `M.maxOutDegree`. -/
theorem outDegree_le_maxOutDegree [Fintype Q] [DecidableEq Q] (M : SFA A Q) (q : Q) :
    M.outDegree q ≤ M.maxOutDegree :=
  Finset.le_sup (f := M.outDegree) (Finset.mem_univ q)

/-- Total number of transitions is bounded by `n * m`. -/
theorem card_transitions_le [Fintype Q] [DecidableEq Q] (M : SFA A Q) :
    M.transitions.card ≤ M.stateCount * M.maxOutDegree := by
  classical
  have hsum : M.transitions.card = ∑ q : Q, M.outDegree q := by
    have hbi : M.transitions = Finset.univ.biUnion M.outTransitions := by
      ext t
      simp [outTransitions]
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro q₁ _ q₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [outTransitions, Finset.mem_filter] at ht₁ ht₂
      exact hne (ht₁.2.symm.trans ht₂.2)
  rw [hsum, stateCount]
  calc ∑ q : Q, M.outDegree q
      ≤ ∑ _q : Q, M.maxOutDegree := Finset.sum_le_sum (fun q _ ↦ M.outDegree_le_maxOutDegree q)
    _ = Fintype.card Q * M.maxOutDegree := by simp

/-- Size `l` of the most complex transition predicate (§3.1, `main.tex:300-301`). -/
def maxPredSize {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (M : SFA A Q) : ℕ :=
  M.transitions.sup (fun t ↦ t.pred.size)

/-- Upper-bound characterization of `M.maxPredSize`. -/
theorem maxPredSize_le_iff {Atom : Type*} {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (M : SFA A Q) {k : ℕ} :
    M.maxPredSize ≤ k ↔ ∀ t ∈ M.transitions, t.pred.size ≤ k := by
  simp [maxPredSize]

/-- Every transition predicate has size at most `M.maxPredSize`. -/
theorem pred_size_le_maxPredSize {Atom : Type*}
    {A : EffectiveBooleanAlgebra D (BoolFormula Atom)}
    (M : SFA A Q) {t : Transition Q (BoolFormula Atom)} (ht : t ∈ M.transitions) :
    t.pred.size ≤ M.maxPredSize :=
  Finset.le_sup (f := fun t : Transition Q (BoolFormula Atom) ↦ t.pred.size) ht

/-! ### Bridge to `Cslib.Automata.DA.FinAcc` -/

/-- Deterministic, complete SFA viewed as a `Cslib.Automata.DA.FinAcc Q D`. -/
noncomputable def toDA (M : SFA A Q) (_hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    DA.FinAcc Q D where
  tr q d := (hComp q d).choose.dst
  start := M.start
  accept := (M.accept : Set Q)

@[simp] theorem toDA_start {M : SFA A Q} (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    (M.toDA hDet hComp).start = M.start := by rfl

@[simp] theorem toDA_accept {M : SFA A Q} (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    (M.toDA hDet hComp).accept = (M.accept : Set Q) := by rfl

/-- Characterization of the transition function of `M.toDA`. -/
theorem toDA_tr_eq_iff {M : SFA A Q} (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    (q q' : Q) (d : D) :
    (M.toDA hDet hComp).tr q d = q' ↔
      ∃ ψ : P, ⟨q, ψ, q'⟩ ∈ M.transitions ∧ d ∈ A.denote ψ := by
  constructor
  · intro h
    have hspec := (hComp q d).choose_spec
    refine ⟨(hComp q d).choose.pred, ?_, hspec.2.2⟩
    have ht : (⟨q, (hComp q d).choose.pred, q'⟩ : Transition Q P) = (hComp q d).choose := by
      ext
      · exact hspec.2.1.symm
      · rfl
      · exact h.symm
    rw [ht]
    exact hspec.1
  · rintro ⟨ψ, ht, hd⟩
    have hspec := (hComp q d).choose_spec
    have heq := hDet (hComp q d).choose hspec.1 ⟨q, ψ, q'⟩ ht hspec.2.1 d hspec.2.2 hd
    exact congrArg Transition.dst heq

/-- Multi-step transitions in `M.toDA` agree with `M.RunFrom`. -/
theorem toDA_mtr_eq_iff_runFrom {M : SFA A Q} (hDet : M.IsDeterministic) (hComp : M.IsComplete)
    (q q' : Q) (w : List D) :
    (M.toDA hDet hComp).mtr q w = q' ↔ M.RunFrom q w q' := by
  induction w generalizing q with
  | nil =>
    simp only [FLTS.mtr_nil_eq]
    constructor
    · rintro rfl; exact .nil q
    · intro h; cases h; rfl
  | cons d w ih =>
    have hmtr : (M.toDA hDet hComp).mtr q (d :: w) =
        (M.toDA hDet hComp).mtr ((M.toDA hDet hComp).tr q d) w := rfl
    rw [hmtr, ih]
    constructor
    · intro hrun
      obtain ⟨ψ, ht, hd⟩ := (toDA_tr_eq_iff hDet hComp q _ d).mp rfl
      exact .cons ht hd hrun
    · intro hrun
      cases hrun with
      | cons ht hd hrest =>
        have htr : (M.toDA hDet hComp).tr q d = _ :=
          (toDA_tr_eq_iff hDet hComp q _ d).mpr ⟨_, ht, hd⟩
        rwa [htr]

/-- `M.toDA` accepts the exact same language as `M`. -/
theorem language_toDA {M : SFA A Q} (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    Acceptor.language (M.toDA hDet hComp) = M.language := by
  ext w
  simp only [Acceptor.mem_language, Acceptor.Accepts, toDA, mem_language_iff, Finset.mem_coe]
  constructor
  · intro hacc
    exact ⟨_, hacc, (toDA_mtr_eq_iff_runFrom hDet hComp M.start _ w).mp rfl⟩
  · rintro ⟨q, hq, hrun⟩
    have heq := (toDA_mtr_eq_iff_runFrom hDet hComp M.start q w).mpr hrun
    change (M.toDA hDet hComp).mtr M.start w ∈ M.accept
    rwa [heq]

/-- Every deterministic complete SFA over a finite state type accepts a regular language. -/
theorem isRegular_language_of_det_complete {Q : Type} [Finite Q] {M : SFA A Q}
    (hDet : M.IsDeterministic) (hComp : M.IsComplete) :
    M.language.IsRegular := by
  rw [Cslib.Language.IsRegular.iff_dfa]
  exact ⟨Q, inferInstance, M.toDA hDet hComp, language_toDA hDet hComp⟩

/-! ### SFA Isomorphisms -/

/-- An isomorphism between two SFAs over the same effective Boolean algebra is a bijection of
state sets preserving initial state, accepting states, and the exact transition relation. -/
@[ext]
structure Iso {Q₁ Q₂ : Type*} (M₁ : SFA A Q₁) (M₂ : SFA A Q₂) where
  /-- Bijection between state sets. -/
  toEquiv : Q₁ ≃ Q₂
  /-- Preservation of the initial state. -/
  map_start : toEquiv M₁.start = M₂.start
  /-- Preservation of accepting states. -/
  map_accept : ∀ q : Q₁, q ∈ M₁.accept ↔ toEquiv q ∈ M₂.accept
  /-- Preservation of transitions. -/
  map_transitions : ∀ t : Transition Q₁ P,
    t ∈ M₁.transitions ↔ ⟨toEquiv t.src, t.pred, toEquiv t.dst⟩ ∈ M₂.transitions

/-- Runs transfer across an SFA isomorphism. -/
theorem Iso.runFrom_iff {Q₁ Q₂ : Type*} {M₁ : SFA A Q₁} {M₂ : SFA A Q₂}
    (e : M₁.Iso M₂) {q q' : Q₁} {w : List D} :
    M₁.RunFrom q w q' ↔ M₂.RunFrom (e.toEquiv q) w (e.toEquiv q') := by
  constructor
  · intro h
    induction h with
    | nil q => exact .nil (e.toEquiv q)
    | cons ht hd _ ih =>
      exact .cons ((e.map_transitions _).mp ht) hd ih
  · intro h
    generalize hq : e.toEquiv q = r at h
    generalize hq' : e.toEquiv q' = r' at h
    induction h generalizing q q' with
    | nil r =>
      have : q = q' := e.toEquiv.injective (hq.trans hq'.symm)
      subst this
      exact .nil q
    | @cons r₁ r₂ r₃ d w ψ ht hd hrest ih =>
      subst hq
      have ht' : ⟨q, ψ, e.toEquiv.symm r₂⟩ ∈ M₁.transitions := by
        refine (e.map_transitions _).mpr ?_
        simpa using ht
      exact .cons ht' hd (ih (e.toEquiv.apply_symm_apply r₂) hq')

/-- Isomorphic SFAs accept the same language. -/
theorem Iso.language_eq {Q₁ Q₂ : Type*} {M₁ : SFA A Q₁} {M₂ : SFA A Q₂}
    (e : M₁.Iso M₂) : M₁.language = M₂.language := by
  ext w
  simp only [mem_language_iff]
  constructor
  · rintro ⟨q, hq, hrun⟩
    refine ⟨e.toEquiv q, (e.map_accept q).mp hq, ?_⟩
    rw [← e.map_start]
    exact (e.runFrom_iff).mp hrun
  · rintro ⟨r, hr, hrun⟩
    refine ⟨e.toEquiv.symm r, (e.map_accept _).mpr (by simpa using hr), ?_⟩
    refine (e.runFrom_iff).mpr ?_
    simpa [e.map_start] using hrun

end SFA

end Papers.arxiv_2011_05389
