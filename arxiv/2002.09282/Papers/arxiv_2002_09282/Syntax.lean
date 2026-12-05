module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Chen, "Homotopy Type Theory in
   Isabelle", arXiv:2002.09282, https://arxiv.org/abs/2002.09282. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Finset.Union

/-!
# Logical Foundations: Object Terms, Universe Levels, and the Jacobs–Melham Encoding

Formalizes Section 2 (`sec:logical-foundations`, `main.tex:187-239`) of Joshua Chen,
*Homotopy Type Theory in Isabelle* (`arXiv:2002.09282`).

## Main definitions

* `Papers.arxiv_2002_09282.Lvl`: universe level type (`O`, `S`, `<`) isomorphic to `ℕ`
  (`main.tex:197-199`).
* `Papers.arxiv_2002_09282.Term`: untyped locally nameless object terms (`o`) with Russell-style
  universes, schematic metavariables (`?`), and Church-style formers, constructors, and eliminators
  for `Π`, `Σ`, and `Id` (`main.tex:190-206`).
* `Papers.arxiv_2002_09282.Judgment`, `HypJudgment`, `InferenceRule`: object-logic typing and
  equality judgments, hypothetical judgments, and inference rules (`main.tex:208-239`).
* `Papers.arxiv_2002_09282.PureProp`, `encodeAtomic`, `encodeHyp`, `encodeRule`: the
  Jacobs–Melham encoding `ε` into Isabelle/Pure (`main.tex:209-226`) and extended schematic
  statements (`eq:statement`, `main.tex:231-239`).

## Main results

* `Lvl.equivNat`, `Lvl.lt_trans`, `Lvl.zero_lt_succ`: universe level order properties.
* `Term.isSubterm_fvar_iff`: exact equivalence between subterm occurrence of a free variable
  (`main.tex:283`) and free-variable membership.
* `encodeAtomic_defEq_type_erasure`: shallow judgmental equality encoding forgets type annotations
  (`main.tex:194-195, 213`).
* `encodeHyp_holds_iff`, `encodeRule_holds_iff`: semantic faithfulness of the Jacobs–Melham
  encoding `ε` across arbitrary Isabelle/Pure meta-models.
-/

public section

namespace Papers.arxiv_2002_09282

/-- Universe level type `lvl` with base level `O` and successor `S` (`main.tex:197-199`). -/
inductive Lvl : Type where
  /-- Base universe level `O`. -/
  | zero : Lvl
  /-- Successor universe level `S l`. -/
  | succ (l : Lvl) : Lvl
  deriving DecidableEq, Repr

namespace Lvl

/-- Convert a universe level to its corresponding natural number. -/
@[expose] public def toNat : Lvl → ℕ
  | zero => 0
  | succ l => l.toNat + 1

/-- Convert a natural number to a universe level. -/
@[expose] public def ofNat : ℕ → Lvl
  | 0 => zero
  | n + 1 => succ (ofNat n)

@[simp]
theorem toNat_zero : toNat zero = 0 := rfl

@[simp]
theorem toNat_succ (l : Lvl) : toNat (succ l) = l.toNat + 1 := rfl

@[simp]
theorem ofNat_zero : ofNat 0 = zero := rfl

@[simp]
theorem ofNat_succ (n : ℕ) : ofNat (n + 1) = succ (ofNat n) := rfl

@[simp]
theorem toNat_ofNat (n : ℕ) : (ofNat n).toNat = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp]
theorem ofNat_toNat (l : Lvl) : ofNat l.toNat = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [ih]

/-- Equivalence `lvl ≃ ℕ` expressing that universe levels are isomorphic to `ℕ`
(`main.tex:198`). -/
@[expose] public def equivNat : Lvl ≃ ℕ where
  toFun := toNat
  invFun := ofNat
  left_inv := ofNat_toNat
  right_inv := toNat_ofNat

/-- Strict order `<` on universe levels (`main.tex:198-199`). -/
@[expose] public def lt (i j : Lvl) : Prop := i.toNat < j.toNat

/-- Decidability of the strict order on universe levels. -/
public instance instDecidableRelLt : DecidableRel lt :=
  fun i j ↦ inferInstanceAs (Decidable (i.toNat < j.toNat))

/-- Maximum of two universe levels. -/
@[expose] public def max (i j : Lvl) : Lvl := ofNat (Nat.max i.toNat j.toNat)

/-- Base level `O` is strictly below every successor `S l`. -/
theorem zero_lt_succ (l : Lvl) : lt zero (succ l) := Nat.zero_lt_succ _

/-- Every level is strictly below its successor. -/
theorem lt_succ_self (l : Lvl) : lt l (succ l) := Nat.lt_succ_self _

/-- Strict order on universe levels is irreflexive. -/
theorem lt_irrefl (l : Lvl) : ¬ lt l l := Nat.lt_irrefl _

/-- Strict order on universe levels is transitive. -/
theorem lt_trans {i j k : Lvl} (hij : lt i j) (hjk : lt j k) : lt i k :=
  Nat.lt_trans hij hjk

/-- Successor preserves and reflects the strict level order. -/
theorem succ_lt_succ_iff {i j : Lvl} : lt (succ i) (succ j) ↔ lt i j :=
  Nat.succ_lt_succ_iff

/-- Either `i = max i j` or `i < max i j`. -/
theorem left_eq_or_lt_max (i j : Lvl) : i = max i j ∨ lt i (max i j) := by
  by_cases h : i.toNat = Nat.max i.toNat j.toNat
  · left
    exact equivNat.injective (by simpa [equivNat, max] using h)
  · right
    have hle : i.toNat ≤ Nat.max i.toNat j.toNat := Nat.le_max_left _ _
    have hlt : i.toNat < Nat.max i.toNat j.toNat := lt_of_le_of_ne hle h
    simpa [lt, max] using hlt

/-- Either `j = max i j` or `j < max i j`. -/
theorem right_eq_or_lt_max (i j : Lvl) : j = max i j ∨ lt j (max i j) := by
  by_cases h : j.toNat = Nat.max i.toNat j.toNat
  · left
    exact equivNat.injective (by simpa [equivNat, max] using h)
  · right
    have hle : j.toNat ≤ Nat.max i.toNat j.toNat := Nat.le_max_right _ _
    have hlt : j.toNat < Nat.max i.toNat j.toNat := lt_of_le_of_ne hle h
    simpa [lt, max] using hlt

end Lvl

/-- Object-logic terms (meta type `o`, `main.tex:190-206`) in locally nameless representation.
Bound variables use de Bruijn indices (`bvar`), context variables use natural-number names
(`fvar`), and schematic/unification holes use `metaVar` (`main.tex:238-239, 254, 260`). -/
inductive Term : Type where
  /-- Locally bound variable (de Bruijn index). -/
  | bvar (k : ℕ) : Term
  /-- Free object-logic variable (context parameter). -/
  | fvar (x : ℕ) : Term
  /-- Schematic metavariable / implicit hole (`?`). -/
  | metaVar (m : ℕ) : Term
  /-- Russell-style universe `U i` (`main.tex:199`). -/
  | univ (i : Lvl) : Term
  /-- Dependent product type `Π (x : A), B` (`B` binds `bvar 0`). -/
  | pi (A B : Term) : Term
  /-- Church-style lambda abstraction `λ (x : A), b` (`b` binds `bvar 0`). -/
  | lam (A b : Term) : Term
  /-- Function application `app f a`. -/
  | app (f a : Term) : Term
  /-- Dependent sum type `Σ (x : A), B` (`B` binds `bvar 0`). -/
  | sig (A B : Term) : Term
  /-- Dependent pair `pair a b`. -/
  | pair (a b : Term) : Term
  /-- Dependent `Σ`-eliminator `SigInd A B C f p` (`B` binds `1`, `C` binds `1`, `f` binds `2`,
  `main.tex:204`). -/
  | sigInd (A B C f p : Term) : Term
  /-- Propositional identity type `Id A x y` (`main.tex:202, 259, 287`). -/
  | idTy (A x y : Term) : Term
  /-- Reflexivity constructor `refl A a` (`main.tex:202`). -/
  | refl (A a : Term) : Term
  /-- Path induction / `Id`-eliminator `IdInd A C d x y p` (`C` binds `3`, `d` binds `1`,
  `main.tex:202, 287-288`). -/
  | idInd (A C d x y p : Term) : Term
  deriving DecidableEq, Repr

namespace Term

/-- Structural size of an object term. -/
@[expose] public def size : Term → ℕ
  | bvar _ => 1
  | fvar _ => 1
  | metaVar _ => 1
  | univ _ => 1
  | pi A B => 1 + A.size + B.size
  | lam A b => 1 + A.size + b.size
  | app f a => 1 + f.size + a.size
  | sig A B => 1 + A.size + B.size
  | pair a b => 1 + a.size + b.size
  | sigInd A B C f p => 1 + A.size + B.size + C.size + f.size + p.size
  | idTy A x y => 1 + A.size + x.size + y.size
  | refl A a => 1 + A.size + a.size
  | idInd A C d x y p => 1 + A.size + C.size + d.size + x.size + y.size + p.size

/-- Every term has strictly positive size. -/
theorem size_pos (t : Term) : 0 < t.size := by
  cases t <;> dsimp [size] <;> omega

/-- Finite set of free variable names occurring in a term. -/
@[expose, simp] public def freeVars : Term → Finset ℕ
  | bvar _ => ∅
  | fvar x => {x}
  | metaVar _ => ∅
  | univ _ => ∅
  | pi A B => A.freeVars ∪ B.freeVars
  | lam A b => A.freeVars ∪ b.freeVars
  | app f a => f.freeVars ∪ a.freeVars
  | sig A B => A.freeVars ∪ B.freeVars
  | pair a b => a.freeVars ∪ b.freeVars
  | sigInd A B C f p => A.freeVars ∪ B.freeVars ∪ C.freeVars ∪ f.freeVars ∪ p.freeVars
  | idTy A x y => A.freeVars ∪ x.freeVars ∪ y.freeVars
  | refl A a => A.freeVars ∪ a.freeVars
  | idInd A C d x y p =>
      A.freeVars ∪ C.freeVars ∪ d.freeVars ∪ x.freeVars ∪ y.freeVars ∪ p.freeVars

/-- Finite set of schematic metavariable indices (`?m`) occurring in a term. -/
@[expose, simp] public def metaVars : Term → Finset ℕ
  | bvar _ => ∅
  | fvar _ => ∅
  | metaVar m => {m}
  | univ _ => ∅
  | pi A B => A.metaVars ∪ B.metaVars
  | lam A b => A.metaVars ∪ b.metaVars
  | app f a => f.metaVars ∪ a.metaVars
  | sig A B => A.metaVars ∪ B.metaVars
  | pair a b => a.metaVars ∪ b.metaVars
  | sigInd A B C f p => A.metaVars ∪ B.metaVars ∪ C.metaVars ∪ f.metaVars ∪ p.metaVars
  | idTy A x y => A.metaVars ∪ x.metaVars ∪ y.metaVars
  | refl A a => A.metaVars ∪ a.metaVars
  | idInd A C d x y p =>
      A.metaVars ∪ C.metaVars ∪ d.metaVars ∪ x.metaVars ∪ y.metaVars ∪ p.metaVars

/-- Open bound variable index `k` by replacing `bvar k` with `u`. -/
@[expose, simp] public def openBVar (k : ℕ) (u : Term) : Term → Term
  | bvar n => if n = k then u else bvar n
  | fvar x => fvar x
  | metaVar m => metaVar m
  | univ i => univ i
  | pi A B => pi (openBVar k u A) (openBVar (k + 1) u B)
  | lam A b => lam (openBVar k u A) (openBVar (k + 1) u b)
  | app f a => app (openBVar k u f) (openBVar k u a)
  | sig A B => sig (openBVar k u A) (openBVar (k + 1) u B)
  | pair a b => pair (openBVar k u a) (openBVar k u b)
  | sigInd A B C f p =>
      sigInd (openBVar k u A) (openBVar (k + 1) u B) (openBVar (k + 1) u C)
        (openBVar (k + 2) u f) (openBVar k u p)
  | idTy A x y => idTy (openBVar k u A) (openBVar k u x) (openBVar k u y)
  | refl A a => refl (openBVar k u A) (openBVar k u a)
  | idInd A C d x y p =>
      idInd (openBVar k u A) (openBVar (k + 3) u C) (openBVar (k + 1) u d)
        (openBVar k u x) (openBVar k u y) (openBVar k u p)

/-- Open the outermost bound variable (`bvar 0`) with term `u`. -/
abbrev open0 (u t : Term) : Term := openBVar 0 u t

/-- Open two bound variables (`bvar 1` with `u`, `bvar 0` with `v`). -/
abbrev open2 (u v t : Term) : Term := openBVar 0 v (openBVar 1 u t)

/-- Open three bound variables (`bvar 2` with `u`, `bvar 1` with `v`, `bvar 0` with `w`). -/
abbrev open3 (u v w t : Term) : Term :=
  openBVar 0 w (openBVar 1 v (openBVar 2 u t))

/-- Close free variable `x` into bound variable index `k`. -/
@[expose, simp] public def closeFVar (k x : ℕ) : Term → Term
  | bvar n => bvar n
  | fvar y => if y = x then bvar k else fvar y
  | metaVar m => metaVar m
  | univ i => univ i
  | pi A B => pi (closeFVar k x A) (closeFVar (k + 1) x B)
  | lam A b => lam (closeFVar k x A) (closeFVar (k + 1) x b)
  | app f a => app (closeFVar k x f) (closeFVar k x a)
  | sig A B => sig (closeFVar k x A) (closeFVar (k + 1) x B)
  | pair a b => pair (closeFVar k x a) (closeFVar k x b)
  | sigInd A B C f p =>
      sigInd (closeFVar k x A) (closeFVar (k + 1) x B) (closeFVar (k + 1) x C)
        (closeFVar (k + 2) x f) (closeFVar k x p)
  | idTy A a b => idTy (closeFVar k x A) (closeFVar k x a) (closeFVar k x b)
  | refl A a => refl (closeFVar k x A) (closeFVar k x a)
  | idInd A C d a b p =>
      idInd (closeFVar k x A) (closeFVar (k + 3) x C) (closeFVar (k + 1) x d)
        (closeFVar k x a) (closeFVar k x b) (closeFVar k x p)

/-- Close free variable `x` into the outermost bound variable `bvar 0`. -/
abbrev close0 (x : ℕ) (t : Term) : Term := closeFVar 0 x t

/-- Substitute free variable `x` with term `u`. -/
@[expose, simp] public def substFVar (x : ℕ) (u : Term) : Term → Term
  | bvar n => bvar n
  | fvar y => if y = x then u else fvar y
  | metaVar m => metaVar m
  | univ i => univ i
  | pi A B => pi (substFVar x u A) (substFVar x u B)
  | lam A b => lam (substFVar x u A) (substFVar x u b)
  | app f a => app (substFVar x u f) (substFVar x u a)
  | sig A B => sig (substFVar x u A) (substFVar x u B)
  | pair a b => pair (substFVar x u a) (substFVar x u b)
  | sigInd A B C f p =>
      sigInd (substFVar x u A) (substFVar x u B) (substFVar x u C)
        (substFVar x u f) (substFVar x u p)
  | idTy A a b => idTy (substFVar x u A) (substFVar x u a) (substFVar x u b)
  | refl A a => refl (substFVar x u A) (substFVar x u a)
  | idInd A C d a b p =>
      idInd (substFVar x u A) (substFVar x u C) (substFVar x u d)
        (substFVar x u a) (substFVar x u b) (substFVar x u p)

/-- Instantiate schematic metavariables (`?m`) via substitution `σ` (`main.tex:254-264`). -/
@[expose, simp] public def substMeta (σ : ℕ → Term) : Term → Term
  | bvar n => bvar n
  | fvar x => fvar x
  | metaVar m => σ m
  | univ i => univ i
  | pi A B => pi (substMeta σ A) (substMeta σ B)
  | lam A b => lam (substMeta σ A) (substMeta σ b)
  | app f a => app (substMeta σ f) (substMeta σ a)
  | sig A B => sig (substMeta σ A) (substMeta σ B)
  | pair a b => pair (substMeta σ a) (substMeta σ b)
  | sigInd A B C f p =>
      sigInd (substMeta σ A) (substMeta σ B) (substMeta σ C)
        (substMeta σ f) (substMeta σ p)
  | idTy A a b => idTy (substMeta σ A) (substMeta σ a) (substMeta σ b)
  | refl A a => refl (substMeta σ A) (substMeta σ a)
  | idInd A C d a b p =>
      idInd (substMeta σ A) (substMeta σ C) (substMeta σ d)
        (substMeta σ a) (substMeta σ b) (substMeta σ p)

/-- Predicate stating that all bound variable indices in `t` are strictly less than `k`. -/
@[expose, simp] public def lcAt (k : ℕ) : Term → Prop
  | bvar n => n < k
  | fvar _ => True
  | metaVar _ => True
  | univ _ => True
  | pi A B => lcAt k A ∧ lcAt (k + 1) B
  | lam A b => lcAt k A ∧ lcAt (k + 1) b
  | app f a => lcAt k f ∧ lcAt k a
  | sig A B => lcAt k A ∧ lcAt (k + 1) B
  | pair a b => lcAt k a ∧ lcAt k b
  | sigInd A B C f p =>
      lcAt k A ∧ lcAt (k + 1) B ∧ lcAt (k + 1) C ∧ lcAt (k + 2) f ∧ lcAt k p
  | idTy A a b => lcAt k A ∧ lcAt k a ∧ lcAt k b
  | refl A a => lcAt k A ∧ lcAt k a
  | idInd A C d a b p =>
      lcAt k A ∧ lcAt (k + 3) C ∧ lcAt (k + 1) d ∧ lcAt k a ∧ lcAt k b ∧ lcAt k p

/-- A term is locally closed if it contains no dangling bound variables. -/
abbrev LocallyClosed (t : Term) : Prop := lcAt 0 t

/-- Rigid terms whose head is a constant rather than a schematic metavariable
(`main.tex:302`). -/
@[expose, simp] public def isRigid : Term → Bool
  | bvar _ => false
  | fvar _ => false
  | metaVar _ => false
  | univ _ => true
  | pi _ _ => true
  | lam _ _ => true
  | app f _ => f.isRigid
  | sig _ _ => true
  | pair _ _ => true
  | sigInd _ _ _ _ _ => true
  | idTy _ _ _ => true
  | refl _ _ => true
  | idInd _ _ _ _ _ _ => true

/-- Subterm relation `s ≼ t` on object terms (`main.tex:283`). -/
@[expose] public def isSubterm (s : Term) : Term → Prop
  | t@(bvar _) => s = t
  | t@(fvar _) => s = t
  | t@(metaVar _) => s = t
  | t@(univ _) => s = t
  | t@(pi A B) => s = t ∨ isSubterm s A ∨ isSubterm s B
  | t@(lam A b) => s = t ∨ isSubterm s A ∨ isSubterm s b
  | t@(app f a) => s = t ∨ isSubterm s f ∨ isSubterm s a
  | t@(sig A B) => s = t ∨ isSubterm s A ∨ isSubterm s B
  | t@(pair a b) => s = t ∨ isSubterm s a ∨ isSubterm s b
  | t@(sigInd A B C f p) =>
      s = t ∨ isSubterm s A ∨ isSubterm s B ∨ isSubterm s C ∨ isSubterm s f ∨ isSubterm s p
  | t@(idTy A x y) => s = t ∨ isSubterm s A ∨ isSubterm s x ∨ isSubterm s y
  | t@(refl A a) => s = t ∨ isSubterm s A ∨ isSubterm s a
  | t@(idInd A C d x y p) =>
      s = t ∨ isSubterm s A ∨ isSubterm s C ∨ isSubterm s d ∨
        isSubterm s x ∨ isSubterm s y ∨ isSubterm s p

/-- Every term is a subterm of itself. -/
theorem isSubterm_refl (t : Term) : isSubterm t t := by
  cases t <;> simp [isSubterm]

/-- Subterm inclusion implies `size` monotonicity. -/
theorem size_le_of_isSubterm {s t : Term} (h : isSubterm s t) : s.size ≤ t.size := by
  induction t with
  | bvar _ | fvar _ | metaVar _ | univ _ =>
      cases h; exact le_rfl
  | pi A B ihA ihB =>
      rcases h with rfl | h | h
      · exact le_rfl
      · exact (ihA h).trans (by dsimp [size]; omega)
      · exact (ihB h).trans (by dsimp [size]; omega)
  | lam A b ihA ihb =>
      rcases h with rfl | h | h
      · exact le_rfl
      · exact (ihA h).trans (by dsimp [size]; omega)
      · exact (ihb h).trans (by dsimp [size]; omega)
  | app f a ihf iha =>
      rcases h with rfl | h | h
      · exact le_rfl
      · exact (ihf h).trans (by dsimp [size]; omega)
      · exact (iha h).trans (by dsimp [size]; omega)
  | sig A B ihA ihB =>
      rcases h with rfl | h | h
      · exact le_rfl
      · exact (ihA h).trans (by dsimp [size]; omega)
      · exact (ihB h).trans (by dsimp [size]; omega)
  | pair a b iha ihb =>
      rcases h with rfl | h | h
      · exact le_rfl
      · exact (iha h).trans (by dsimp [size]; omega)
      · exact (ihb h).trans (by dsimp [size]; omega)
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      rcases h with rfl | h | h | h | h | h
      · exact le_rfl
      · exact (ihA h).trans (by dsimp [size]; omega)
      · exact (ihB h).trans (by dsimp [size]; omega)
      · exact (ihC h).trans (by dsimp [size]; omega)
      · exact (ihf h).trans (by dsimp [size]; omega)
      · exact (ihp h).trans (by dsimp [size]; omega)
  | idTy A x y ihA ihx ihy =>
      rcases h with rfl | h | h | h
      · exact le_rfl
      · exact (ihA h).trans (by dsimp [size]; omega)
      · exact (ihx h).trans (by dsimp [size]; omega)
      · exact (ihy h).trans (by dsimp [size]; omega)
  | refl A a ihA iha =>
      rcases h with rfl | h | h
      · exact le_rfl
      · exact (ihA h).trans (by dsimp [size]; omega)
      · exact (iha h).trans (by dsimp [size]; omega)
  | idInd A C d x y p ihA ihC ihd ihx ihy ihp =>
      rcases h with rfl | h | h | h | h | h | h
      · exact le_rfl
      · exact (ihA h).trans (by dsimp [size]; omega)
      · exact (ihC h).trans (by dsimp [size]; omega)
      · exact (ihd h).trans (by dsimp [size]; omega)
      · exact (ihx h).trans (by dsimp [size]; omega)
      · exact (ihy h).trans (by dsimp [size]; omega)
      · exact (ihp h).trans (by dsimp [size]; omega)

/-- The subterm relation is transitive. -/
theorem isSubterm_trans {r s t : Term} (hrs : isSubterm r s) (hst : isSubterm s t) :
    isSubterm r t := by
  induction t with
  | bvar _ | fvar _ | metaVar _ | univ _ =>
      cases hst; exact hrs
  | pi A B ihA ihB =>
      rcases hst with rfl | h | h
      · exact hrs
      · exact Or.inr (Or.inl (ihA h))
      · exact Or.inr (Or.inr (ihB h))
  | lam A b ihA ihb =>
      rcases hst with rfl | h | h
      · exact hrs
      · exact Or.inr (Or.inl (ihA h))
      · exact Or.inr (Or.inr (ihb h))
  | app f a ihf iha =>
      rcases hst with rfl | h | h
      · exact hrs
      · exact Or.inr (Or.inl (ihf h))
      · exact Or.inr (Or.inr (iha h))
  | sig A B ihA ihB =>
      rcases hst with rfl | h | h
      · exact hrs
      · exact Or.inr (Or.inl (ihA h))
      · exact Or.inr (Or.inr (ihB h))
  | pair a b iha ihb =>
      rcases hst with rfl | h | h
      · exact hrs
      · exact Or.inr (Or.inl (iha h))
      · exact Or.inr (Or.inr (ihb h))
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      rcases hst with rfl | h | h | h | h | h
      · exact hrs
      · exact Or.inr (Or.inl (ihA h))
      · exact Or.inr (Or.inr (Or.inl (ihB h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (ihC h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ihf h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ihp h)))))
  | idTy A x y ihA ihx ihy =>
      rcases hst with rfl | h | h | h
      · exact hrs
      · exact Or.inr (Or.inl (ihA h))
      · exact Or.inr (Or.inr (Or.inl (ihx h)))
      · exact Or.inr (Or.inr (Or.inr (ihy h)))
  | refl A a ihA iha =>
      rcases hst with rfl | h | h
      · exact hrs
      · exact Or.inr (Or.inl (ihA h))
      · exact Or.inr (Or.inr (iha h))
  | idInd A C d x y p ihA ihC ihd ihx ihy ihp =>
      rcases hst with rfl | h | h | h | h | h | h
      · exact hrs
      · exact Or.inr (Or.inl (ihA h))
      · exact Or.inr (Or.inr (Or.inl (ihC h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (ihd h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ihx h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ihy h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ihp h))))))

/-- The subterm relation is antisymmetric (hence a partial order). -/
theorem isSubterm_antisymm {s t : Term} (hst : isSubterm s t) (hts : isSubterm t s) :
    s = t := by
  have hsle := size_le_of_isSubterm hst
  have htle := size_le_of_isSubterm hts
  have heq : s.size = t.size := le_antisymm hsle htle
  cases t with
  | bvar _ | fvar _ | metaVar _ | univ _ => exact hst
  | pi A B =>
      rcases hst with rfl | h | h
      · rfl
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
  | lam A b =>
      rcases hst with rfl | h | h
      · rfl
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
  | app f a =>
      rcases hst with rfl | h | h
      · rfl
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
  | sig A B =>
      rcases hst with rfl | h | h
      · rfl
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
  | pair a b =>
      rcases hst with rfl | h | h
      · rfl
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
  | sigInd A B C f p =>
      rcases hst with rfl | h | h | h | h | h
      · rfl
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
  | idTy A x y =>
      rcases hst with rfl | h | h | h
      · rfl
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
  | refl A a =>
      rcases hst with rfl | h | h
      · rfl
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
  | idInd A C d x y p =>
      rcases hst with rfl | h | h | h | h | h | h
      · rfl
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega
      · have := size_le_of_isSubterm h; simp [size] at heq; omega

/-- A free variable `fvar x` is a subterm of `t` iff `x ∈ t.freeVars` (`main.tex:283`). -/
theorem isSubterm_fvar_iff (x : ℕ) (t : Term) : isSubterm (fvar x) t ↔ x ∈ t.freeVars := by
  induction t with
  | bvar _ => simp [isSubterm, freeVars]
  | fvar y => simp [isSubterm, freeVars]
  | metaVar _ => simp [isSubterm, freeVars]
  | univ _ => simp [isSubterm, freeVars]
  | pi A B ihA ihB => simp [isSubterm, freeVars, ihA, ihB]
  | lam A b ihA ihb => simp [isSubterm, freeVars, ihA, ihb]
  | app f a ihf iha => simp [isSubterm, freeVars, ihf, iha]
  | sig A B ihA ihB => simp [isSubterm, freeVars, ihA, ihB]
  | pair a b iha ihb => simp [isSubterm, freeVars, iha, ihb]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      simp [isSubterm, freeVars, ihA, ihB, ihC, ihf, ihp]
  | idTy A a b ihA iha ihb => simp [isSubterm, freeVars, ihA, iha, ihb]
  | refl A a ihA iha => simp [isSubterm, freeVars, ihA, iha]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      simp [isSubterm, freeVars, ihA, ihC, ihd, iha, ihb, ihp]

/-- Local closure is monotone in the bound-variable cutoff `k`. -/
theorem lcAt_mono {k m : ℕ} (hkm : k ≤ m) {t : Term} (ht : lcAt k t) : lcAt m t := by
  induction t generalizing k m with
  | bvar n => exact lt_of_lt_of_le ht hkm
  | fvar _ | metaVar _ | univ _ => trivial
  | pi A B ihA ihB => exact ⟨ihA hkm ht.1, ihB (Nat.add_le_add_right hkm 1) ht.2⟩
  | lam A b ihA ihb => exact ⟨ihA hkm ht.1, ihb (Nat.add_le_add_right hkm 1) ht.2⟩
  | app f a ihf iha => exact ⟨ihf hkm ht.1, iha hkm ht.2⟩
  | sig A B ihA ihB => exact ⟨ihA hkm ht.1, ihB (Nat.add_le_add_right hkm 1) ht.2⟩
  | pair a b iha ihb => exact ⟨iha hkm ht.1, ihb hkm ht.2⟩
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      exact ⟨ihA hkm ht.1, ihB (Nat.add_le_add_right hkm 1) ht.2.1,
        ihC (Nat.add_le_add_right hkm 1) ht.2.2.1,
        ihf (Nat.add_le_add_right hkm 2) ht.2.2.2.1, ihp hkm ht.2.2.2.2⟩
  | idTy A a b ihA iha ihb => exact ⟨ihA hkm ht.1, iha hkm ht.2.1, ihb hkm ht.2.2⟩
  | refl A a ihA iha => exact ⟨ihA hkm ht.1, iha hkm ht.2⟩
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      exact ⟨ihA hkm ht.1, ihC (Nat.add_le_add_right hkm 3) ht.2.1,
        ihd (Nat.add_le_add_right hkm 1) ht.2.2.1, iha hkm ht.2.2.2.1,
        ihb hkm ht.2.2.2.2.1, ihp hkm ht.2.2.2.2.2⟩

/-- Opening at index `k` is a no-op when `lcAt k t` holds. -/
theorem openBVar_eq_of_lcAt {k : ℕ} {t : Term} (ht : lcAt k t) (u : Term) :
    openBVar k u t = t := by
  induction t generalizing k with
  | bvar n =>
      have hne : n ≠ k := ne_of_lt ht
      simp [openBVar, hne]
  | fvar _ | metaVar _ | univ _ => rfl
  | pi A B ihA ihB => simp [openBVar, ihA ht.1, ihB ht.2]
  | lam A b ihA ihb => simp [openBVar, ihA ht.1, ihb ht.2]
  | app f a ihf iha => simp [openBVar, ihf ht.1, iha ht.2]
  | sig A B ihA ihB => simp [openBVar, ihA ht.1, ihB ht.2]
  | pair a b iha ihb => simp [openBVar, iha ht.1, ihb ht.2]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      simp [openBVar, ihA ht.1, ihB ht.2.1, ihC ht.2.2.1, ihf ht.2.2.2.1, ihp ht.2.2.2.2]
  | idTy A a b ihA iha ihb => simp [openBVar, ihA ht.1, iha ht.2.1, ihb ht.2.2]
  | refl A a ihA iha => simp [openBVar, ihA ht.1, iha ht.2]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      simp [openBVar, ihA ht.1, ihC ht.2.1, ihd ht.2.2.1, iha ht.2.2.2.1, ihb ht.2.2.2.2.1,
        ihp ht.2.2.2.2.2]

/-- Substituting a fresh free variable leaves a term unchanged. -/
theorem substFVar_eq_of_not_mem {x : ℕ} {t : Term} (hx : x ∉ t.freeVars) (u : Term) :
    substFVar x u t = t := by
  induction t with
  | bvar _ | metaVar _ | univ _ => rfl
  | fvar y =>
      have hne : y ≠ x := by simpa [freeVars] using Ne.symm (by simpa [freeVars] using hx)
      simp [substFVar, hne]
  | pi A B ihA ihB =>
      simp only [freeVars, Finset.mem_union, not_or] at hx
      simp [substFVar, ihA hx.1, ihB hx.2]
  | lam A b ihA ihb =>
      simp only [freeVars, Finset.mem_union, not_or] at hx
      simp [substFVar, ihA hx.1, ihb hx.2]
  | app f a ihf iha =>
      simp only [freeVars, Finset.mem_union, not_or] at hx
      simp [substFVar, ihf hx.1, iha hx.2]
  | sig A B ihA ihB =>
      simp only [freeVars, Finset.mem_union, not_or] at hx
      simp [substFVar, ihA hx.1, ihB hx.2]
  | pair a b iha ihb =>
      simp only [freeVars, Finset.mem_union, not_or] at hx
      simp [substFVar, iha hx.1, ihb hx.2]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      simp only [freeVars, Finset.mem_union, not_or] at hx
      simp [substFVar, ihA hx.1.1.1.1, ihB hx.1.1.1.2, ihC hx.1.1.2, ihf hx.1.2, ihp hx.2]
  | idTy A a b ihA iha ihb =>
      simp only [freeVars, Finset.mem_union, not_or] at hx
      simp [substFVar, ihA hx.1.1, iha hx.1.2, ihb hx.2]
  | refl A a ihA iha =>
      simp only [freeVars, Finset.mem_union, not_or] at hx
      simp [substFVar, ihA hx.1, iha hx.2]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      simp only [freeVars, Finset.mem_union, not_or] at hx
      simp [substFVar, ihA hx.1.1.1.1.1, ihC hx.1.1.1.1.2, ihd hx.1.1.1.2,
        iha hx.1.1.2, ihb hx.1.2, ihp hx.2]

/-- Free-variable substitution distributes over `openBVar` when the substituted term is locally
closed. -/
theorem substFVar_openBVar {x k : ℕ} {u v t : Term} (hu : LocallyClosed u) :
    substFVar x u (openBVar k v t) = openBVar k (substFVar x u v) (substFVar x u t) := by
  induction t generalizing k with
  | bvar n =>
      by_cases h : n = k
      · subst h; simp [openBVar, substFVar]
      · simp [openBVar, substFVar, h]
  | fvar y =>
      by_cases h : y = x
      · subst h
        have hlc : lcAt k u := lcAt_mono (Nat.zero_le k) hu
        simp [openBVar, substFVar, openBVar_eq_of_lcAt hlc]
      · simp [openBVar, substFVar, h]
  | metaVar _ | univ _ => rfl
  | pi A B ihA ihB => simp [openBVar, substFVar, ihA, ihB]
  | lam A b ihA ihb => simp [openBVar, substFVar, ihA, ihb]
  | app f a ihf iha => simp [openBVar, substFVar, ihf, iha]
  | sig A B ihA ihB => simp [openBVar, substFVar, ihA, ihB]
  | pair a b iha ihb => simp [openBVar, substFVar, iha, ihb]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      simp [openBVar, substFVar, ihA, ihB, ihC, ihf, ihp]
  | idTy A a b ihA iha ihb => simp [openBVar, substFVar, ihA, iha, ihb]
  | refl A a ihA iha => simp [openBVar, substFVar, ihA, iha]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      simp [openBVar, substFVar, ihA, ihC, ihd, iha, ihb, ihp]

/-- Substituting `x := u` after opening with `fvar x` equals directly opening with `u` when `x`
is fresh in `t`. -/
theorem substFVar_openBVar_var {x k : ℕ} {u t : Term}
    (hu : LocallyClosed u) (hx : x ∉ t.freeVars) :
    substFVar x u (openBVar k (fvar x) t) = openBVar k u t := by
  rw [substFVar_openBVar hu, substFVar_eq_of_not_mem hx]
  simp [substFVar]

/-- Opening after closing `x` with `fvar x` recovers `t` whenever `lcAt k t` holds. -/
theorem openBVar_closeFVar_self {k x : ℕ} {t : Term} (ht : lcAt k t) :
    openBVar k (fvar x) (closeFVar k x t) = t := by
  induction t generalizing k with
  | bvar n =>
      have hne : n ≠ k := ne_of_lt ht
      simp [closeFVar, openBVar, hne]
  | fvar y =>
      by_cases h : y = x
      · subst h; simp [closeFVar, openBVar]
      · simp [closeFVar, openBVar, h]
  | metaVar _ | univ _ => rfl
  | pi A B ihA ihB => simp [closeFVar, openBVar, ihA ht.1, ihB ht.2]
  | lam A b ihA ihb => simp [closeFVar, openBVar, ihA ht.1, ihb ht.2]
  | app f a ihf iha => simp [closeFVar, openBVar, ihf ht.1, iha ht.2]
  | sig A B ihA ihB => simp [closeFVar, openBVar, ihA ht.1, ihB ht.2]
  | pair a b iha ihb => simp [closeFVar, openBVar, iha ht.1, ihb ht.2]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      simp [closeFVar, openBVar, ihA ht.1, ihB ht.2.1, ihC ht.2.2.1, ihf ht.2.2.2.1,
        ihp ht.2.2.2.2]
  | idTy A a b ihA iha ihb => simp [closeFVar, openBVar, ihA ht.1, iha ht.2.1, ihb ht.2.2]
  | refl A a ihA iha => simp [closeFVar, openBVar, ihA ht.1, iha ht.2]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      simp [closeFVar, openBVar, ihA ht.1, ihC ht.2.1, ihd ht.2.2.1, iha ht.2.2.2.1,
        ihb ht.2.2.2.2.1, ihp ht.2.2.2.2.2]

/-- Closing `x` into `bvar k` removes `x` from `freeVars`. -/
theorem not_mem_freeVars_closeFVar (k x : ℕ) (t : Term) :
    x ∉ (closeFVar k x t).freeVars := by
  induction t generalizing k with
  | bvar _ | metaVar _ | univ _ => simp [closeFVar, freeVars]
  | fvar y =>
      by_cases h : y = x
      · subst h; simp [closeFVar, freeVars]
      · simp [closeFVar, freeVars, h, Ne.symm h]
  | pi A B ihA ihB => simp [closeFVar, freeVars, ihA, ihB]
  | lam A b ihA ihb => simp [closeFVar, freeVars, ihA, ihb]
  | app f a ihf iha => simp [closeFVar, freeVars, ihf, iha]
  | sig A B ihA ihB => simp [closeFVar, freeVars, ihA, ihB]
  | pair a b iha ihb => simp [closeFVar, freeVars, iha, ihb]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      simp [closeFVar, freeVars, ihA, ihB, ihC, ihf, ihp]
  | idTy A a b ihA iha ihb => simp [closeFVar, freeVars, ihA, iha, ihb]
  | refl A a ihA iha => simp [closeFVar, freeVars, ihA, iha]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      simp [closeFVar, freeVars, ihA, ihC, ihd, iha, ihb, ihp]

/-- Closing `x` into `bvar k` preserves `lcAt (k + 1)` from `lcAt k`. -/
theorem lcAt_closeFVar {k x : ℕ} {t : Term} (ht : lcAt k t) :
    lcAt (k + 1) (closeFVar k x t) := by
  induction t generalizing k with
  | bvar n => exact Nat.lt_succ_of_lt ht
  | fvar y =>
      by_cases h : y = x
      · subst h; simp [closeFVar, lcAt]
      · simp [closeFVar, lcAt, h]
  | metaVar _ | univ _ => trivial
  | pi A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | lam A b ihA ihb => exact ⟨ihA ht.1, ihb ht.2⟩
  | app f a ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | sig A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | pair a b iha ihb => exact ⟨iha ht.1, ihb ht.2⟩
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      exact ⟨ihA ht.1, ihB ht.2.1, ihC ht.2.2.1, ihf ht.2.2.2.1, ihp ht.2.2.2.2⟩
  | idTy A a b ihA iha ihb => exact ⟨ihA ht.1, iha ht.2.1, ihb ht.2.2⟩
  | refl A a ihA iha => exact ⟨ihA ht.1, iha ht.2⟩
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      exact ⟨ihA ht.1, ihC ht.2.1, ihd ht.2.2.1, iha ht.2.2.2.1, ihb ht.2.2.2.2.1,
        ihp ht.2.2.2.2.2⟩

/-- Opening `bvar k` with a locally closed term decreases the `lcAt` cutoff from `k + 1` to `k`. -/
theorem lcAt_openBVar {k : ℕ} {u t : Term} (hu : LocallyClosed u) (ht : lcAt (k + 1) t) :
    lcAt k (openBVar k u t) := by
  induction t generalizing k with
  | bvar n =>
      by_cases h : n = k
      · subst h
        simpa [openBVar] using lcAt_mono (Nat.zero_le n) hu
      · have hlt : n < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) h
        simpa [openBVar, h, lcAt] using hlt
  | fvar _ | metaVar _ | univ _ => trivial
  | pi A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | lam A b ihA ihb => exact ⟨ihA ht.1, ihb ht.2⟩
  | app f a ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | sig A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | pair a b iha ihb => exact ⟨iha ht.1, ihb ht.2⟩
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      exact ⟨ihA ht.1, ihB ht.2.1, ihC ht.2.2.1, ihf ht.2.2.2.1, ihp ht.2.2.2.2⟩
  | idTy A a b ihA iha ihb => exact ⟨ihA ht.1, iha ht.2.1, ihb ht.2.2⟩
  | refl A a ihA iha => exact ⟨ihA ht.1, iha ht.2⟩
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      exact ⟨ihA ht.1, ihC ht.2.1, ihd ht.2.2.1, iha ht.2.2.2.1, ihb ht.2.2.2.2.1,
        ihp ht.2.2.2.2.2⟩

/-- Free-variable substitution preserves `lcAt k` when the replacement is locally closed. -/
theorem lcAt_substFVar {k x : ℕ} {u t : Term} (hu : LocallyClosed u) (ht : lcAt k t) :
    lcAt k (substFVar x u t) := by
  induction t generalizing k with
  | bvar n => exact ht
  | fvar y =>
      by_cases h : y = x
      · subst h; simpa [substFVar] using lcAt_mono (Nat.zero_le k) hu
      · simp [substFVar, h, lcAt]
  | metaVar _ | univ _ => trivial
  | pi A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | lam A b ihA ihb => exact ⟨ihA ht.1, ihb ht.2⟩
  | app f a ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | sig A B ihA ihB => exact ⟨ihA ht.1, ihB ht.2⟩
  | pair a b iha ihb => exact ⟨iha ht.1, ihb ht.2⟩
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      exact ⟨ihA ht.1, ihB ht.2.1, ihC ht.2.2.1, ihf ht.2.2.2.1, ihp ht.2.2.2.2⟩
  | idTy A a b ihA iha ihb => exact ⟨ihA ht.1, iha ht.2.1, ihb ht.2.2⟩
  | refl A a ihA iha => exact ⟨ihA ht.1, iha ht.2⟩
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      exact ⟨ihA ht.1, ihC ht.2.1, ihd ht.2.2.1, iha ht.2.2.2.1, ihb ht.2.2.2.2.1,
        ihp ht.2.2.2.2.2⟩

/-- Substituting a hole-free assignment removes all schematic metavariables. -/
theorem metaVars_substMeta_empty {σ : ℕ → Term} (hσ : ∀ m, (σ m).metaVars = ∅) (t : Term) :
    (substMeta σ t).metaVars = ∅ := by
  induction t with
  | bvar _ | fvar _ | univ _ => rfl
  | metaVar m => exact hσ m
  | pi A B ihA ihB => simp [substMeta, metaVars, ihA, ihB]
  | lam A b ihA ihb => simp [substMeta, metaVars, ihA, ihb]
  | app f a ihf iha => simp [substMeta, metaVars, ihf, iha]
  | sig A B ihA ihB => simp [substMeta, metaVars, ihA, ihB]
  | pair a b iha ihb => simp [substMeta, metaVars, iha, ihb]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      simp [substMeta, metaVars, ihA, ihB, ihC, ihf, ihp]
  | idTy A a b ihA iha ihb => simp [substMeta, metaVars, ihA, iha, ihb]
  | refl A a ihA iha => simp [substMeta, metaVars, ihA, iha]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      simp [substMeta, metaVars, ihA, ihC, ihd, iha, ihb, ihp]

end Term

/-- Atomic object-logic judgment: either typing `t : T` or typed judgmental equality `a ≡ b : T`
(`main.tex:213`). -/
inductive Judgment : Type where
  /-- Typing assertion `t : T`. -/
  | hasType (t T : Term) : Judgment
  /-- Typed judgmental equality assertion `a ≡ b : T`. -/
  | defEq (a b T : Term) : Judgment
  deriving DecidableEq, Repr

/-- Extended hypothetical judgment `Γ ⊢ I` where the context `Γ` may contain both typing and
equality premises and metavariables `vars` (`eq:statement`, `main.tex:210-239`). -/
structure HypJudgment : Type where
  /-- Universally quantified meta-level variables `x₁, …, x_m`. -/
  vars : List ℕ
  /-- Context premises `P₁, …, P_k`. -/
  premises : List Judgment
  /-- Conclusion judgment `I`. -/
  concl : Judgment
  deriving DecidableEq, Repr

/-- Object-logic inference rule `J₁ … J_k / J` (`main.tex:215-226`). -/
structure InferenceRule : Type where
  /-- Hypothetical premises `J₁, …, J_k`. -/
  premises : List HypJudgment
  /-- Hypothetical conclusion `J`. -/
  conclusion : HypJudgment
  deriving DecidableEq, Repr

/-- Isabelle/Pure meta-logic proposition fragment (`main.tex:190-195, 209-239`): atomic typing
`has_type`, shallow meta-equality `≡`, implication `⟹`, and universal quantification `⋀`. -/
inductive PureProp : Type where
  /-- Atomic object-logic typing predicate `has_type t T`. -/
  | hasType (t T : Term) : PureProp
  /-- Shallow meta-level equality `a ≡ b` (forgetting object type information). -/
  | metaEq (a b : Term) : PureProp
  /-- Isabelle/Pure implication `P ⟹ Q`. -/
  | imp (P Q : PureProp) : PureProp
  /-- Isabelle/Pure universal quantification `⋀ x. P`. -/
  | all (x : ℕ) (P : PureProp) : PureProp
  deriving DecidableEq, Repr

/-- Jacobs–Melham encoding `ε` on atomic judgments (`main.tex:213`):
`ε(t : T) := t : T` and `ε(a ≡ b : T) := a ≡ b`. -/
@[expose] public def encodeAtomic : Judgment → PureProp
  | .hasType t T => .hasType t T
  | .defEq a b _ => .metaEq a b

/-- Jacobs–Melham encoding `ε` on hypothetical judgments (`main.tex:210-213, 231-236`):
sends `vars; P₁, …, P_k ⊢ Q` to `⋀ vars. ε(P₁) ⟹ … ⟹ ε(P_k) ⟹ ε(Q)`. -/
@[expose] public def encodeHyp (J : HypJudgment) : PureProp :=
  J.vars.foldr PureProp.all (J.premises.foldr (fun P acc ↦ .imp (encodeAtomic P) acc)
    (encodeAtomic J.concl))

/-- Recursive extension of the Jacobs–Melham encoding `ε` to inference rules
(`main.tex:215-226`). -/
@[expose] public def encodeRule (R : InferenceRule) : PureProp :=
  R.premises.foldr (fun J acc ↦ .imp (encodeHyp J) acc) (encodeHyp R.conclusion)

/-- Shallow judgmental equality encoding forgets the object type `T` (`main.tex:194-195, 213`). -/
theorem encodeAtomic_defEq_type_erasure (a b T₁ T₂ : Term) :
    encodeAtomic (.defEq a b T₁) = encodeAtomic (.defEq a b T₂) := rfl

/-- Semantic structure for Isabelle/Pure interpreting object terms `o` and the typing predicate
`has_type : o → o → Prop`, with `≡` interpreted shallowly as meta-level equality `=`. -/
structure PureModel : Type 1 where
  /-- Meta-type `o` of object terms. -/
  Obj : Type
  /-- Typing relation `has_type :: o → o → prop`, stored as a binary set of `(term, type)` pairs. -/
  typingRel : Set (Obj × Obj)
  /-- Interpretation of object terms under a free-variable valuation `ρ : ℕ → Obj`. -/
  eval : (ℕ → Obj) → Term → Obj

namespace PureModel

/-- Typing judgment `a : A` in an Isabelle/Pure meta-model `M`. -/
abbrev hasType (M : PureModel) (a A : M.Obj) : Prop := (a, A) ∈ M.typingRel

/-- Satisfaction of an Isabelle/Pure proposition in `M` under valuation `ρ`. -/
@[expose] public def holds (M : PureModel) : (ℕ → M.Obj) → PureProp → Prop
  | ρ, .hasType t T => M.hasType (M.eval ρ t) (M.eval ρ T)
  | ρ, .metaEq a b => M.eval ρ a = M.eval ρ b
  | ρ, .imp P Q => M.holds ρ P → M.holds ρ Q
  | ρ, .all x P => ∀ v : M.Obj, M.holds (Function.update ρ x v) P

/-- Satisfaction of an atomic judgment in `M` under valuation `ρ`. -/
@[expose] public def holdsAtomic (M : PureModel) (ρ : ℕ → M.Obj) : Judgment → Prop
  | .hasType t T => M.hasType (M.eval ρ t) (M.eval ρ T)
  | .defEq a b _ => M.eval ρ a = M.eval ρ b

/-- Apply a list of variable assignments `vs` for variables `xs` to a valuation `ρ`. -/
@[expose] public def updateList {α : Type*} (ρ : ℕ → α) : List ℕ → List α → ℕ → α
  | [], _ => ρ
  | _, [] => ρ
  | x :: xs, v :: vs => updateList (Function.update ρ x v) xs vs

/-- Fold of `PureProp.imp` holds iff every premise holding implies the conclusion holds. -/
theorem holds_foldr_imp (M : PureModel) (ρ : ℕ → M.Obj) (ps : List PureProp) (Q : PureProp) :
    M.holds ρ (ps.foldr PureProp.imp Q) ↔ (∀ P ∈ ps, M.holds ρ P) → M.holds ρ Q := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
      simp only [List.foldr_cons, holds, ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h ⟨hP, hps⟩ ↦ h hP hps, fun h hP hps ↦ h ⟨hP, hps⟩⟩

/-- Fold of `PureProp.all` over `xs` holds iff `P` holds for every assignment of `xs`. -/
theorem holds_foldr_all (M : PureModel) (xs : List ℕ) (P : PureProp) :
    ∀ ρ : ℕ → M.Obj,
      M.holds ρ (xs.foldr PureProp.all P) ↔
        ∀ vs : List M.Obj, vs.length = xs.length → M.holds (updateList ρ xs vs) P := by
  induction xs with
  | nil =>
      intro ρ
      constructor
      · intro h vs hlen
        cases vs with
        | nil => exact h
        | cons _ _ => simp at hlen
      · intro h
        exact h [] rfl
  | cons x xs ih =>
      intro ρ
      constructor
      · intro h vs hlen
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact (ih (Function.update ρ x v)).mp (h v) vs hlen
      · intro h v
        refine (ih (Function.update ρ x v)).mpr fun vs hlen ↦ ?_
        exact h (v :: vs) (by simp [hlen])

/-- Semantic faithfulness of `encodeHyp` (`main.tex:210-213, 231-236`): the encoded Pure
proposition holds iff for every assignment to the bound variables `J.vars`, whenever all context
premises hold, the conclusion holds. -/
theorem encodeHyp_holds_iff (M : PureModel) (ρ : ℕ → M.Obj) (J : HypJudgment) :
    M.holds ρ (encodeHyp J) ↔
      ∀ vs : List M.Obj, vs.length = J.vars.length →
        (∀ P ∈ J.premises, M.holdsAtomic (updateList ρ J.vars vs) P) →
          M.holdsAtomic (updateList ρ J.vars vs) J.concl := by
  unfold encodeHyp
  rw [holds_foldr_all]
  refine forall_congr' fun vs ↦ forall_congr' fun _ ↦ ?_
  have hfold :
      J.premises.foldr (fun P acc ↦ PureProp.imp (encodeAtomic P) acc) (encodeAtomic J.concl) =
      (J.premises.map encodeAtomic).foldr PureProp.imp (encodeAtomic J.concl) := by
    induction J.premises with
    | nil => rfl
    | cons P ps ih => simp [ih]
  rw [hfold, holds_foldr_imp]
  have hatom : ∀ (ρ' : ℕ → M.Obj) (P : Judgment),
      M.holds ρ' (encodeAtomic P) ↔ M.holdsAtomic ρ' P := by
    intro ρ' P; cases P <;> simp [encodeAtomic, holds, holdsAtomic]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hatom]

/-- Semantic faithfulness of `encodeRule` (`main.tex:215-226`): an encoded inference rule holds
iff validity of all encoded premise judgments entails validity of the encoded conclusion. -/
theorem encodeRule_holds_iff (M : PureModel) (ρ : ℕ → M.Obj) (R : InferenceRule) :
    M.holds ρ (encodeRule R) ↔
      (∀ J ∈ R.premises, M.holds ρ (encodeHyp J)) → M.holds ρ (encodeHyp R.conclusion) := by
  unfold encodeRule
  have hfold :
      R.premises.foldr (fun J acc ↦ PureProp.imp (encodeHyp J) acc) (encodeHyp R.conclusion) =
      (R.premises.map encodeHyp).foldr PureProp.imp (encodeHyp R.conclusion) := by
    induction R.premises with
    | nil => rfl
    | cons J Js ih => simp [ih]
  rw [hfold, holds_foldr_imp]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

end PureModel

end Papers.arxiv_2002_09282
