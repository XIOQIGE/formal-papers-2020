module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó, "Domain
   Theory in Constructive and Predicative Univalent Foundations", arXiv:2008.01422 (v4),
   https://arxiv.org/abs/2008.01422. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Quot
public import Mathlib.Logic.Equiv.Defs

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Predicative Constructive Foundations for Domain Theory

This module sets up the constructive, predicative, universe-stratified foundations of Sections 2
and 3 of Tom de Jong and Martín Hötzel Escardó, *Domain Theory in Constructive and Predicative
Univalent Foundations* (`arXiv:2008.01422v4`):

- Type-valued propositions `UProp.{u}` ($\Omega_{\mathcal{U}}$) living in `Type (u + 1)` with
  carriers in `Type u` satisfying `Subsingleton`.
- The explicit propositional extensionality principle `TypePropExt.{u}` for `UProp.{u}` from
  Section 2, together with constructive size tracking `HasSize.{v}`, propositional impredicativity
  `PropImpredicativity`, and propositional resizing `PropResizing`.
- Propositional truncation via Lean/Mathlib's constructive `Trunc : Type u → Type u` (whose
  `Trunc.lift` realizes factoring of weakly constant maps into sets).
- Predicative `V`-powersets `Powerset.{v} X`, membership `Powerset.mem`, subset inclusion
  `Powerset.subset`, and total types `Powerset.TotalType`.
- Kuratowski finiteness `IsKuratowskiFinite` and constructive finite choice over `Fin n` for
  `Trunc`.

All theorems and lemmas in this module are proved constructively without `Classical.choice`
(`@[constructive_zf]`).

## Main declarations

* `UProp`, `TypePropExt`, `typePropExt_def`, `typePropExt_iff`: universe-stratified propositions
  and propositional extensionality.
* `HasSize`, `HasSize.refl`, `HasSize.ofEquiv`, `HasSize.subsingleton`: explicit size witnesses
  and proof that `HasSize.{v} P` is a subsingleton for subsingleton `P` under `TypePropExt.{v}`.
* `PropImpredicativity`, `PropResizing`, `DecidableType`, `WeakExcludedMiddle`: resizing and
  decidability notions.
* `Powerset`, `Powerset.mem`, `Powerset.subset`, `Powerset.TotalType`, `Powerset.ext`: predicative
  `V`-powersets.
* `IsKuratowskiFinite`, `truncFinChoice`: Kuratowski finiteness and constructive finite choice.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 2: `UProp`, `TypePropExt`, `Trunc` elimination helpers.
- Section 3: `HasSize`, `UProp`, `Powerset`, `Powerset.mem`,
  `Powerset.subset`, `Powerset.TotalType`, `PropImpredicativity`, `PropResizing`.
- Section 6.1 (`arxiv.tex:1278-1281`): `IsKuratowskiFinite`.
-/

public section

namespace Papers.arxiv_2008_01422

universe u v w t

/-! ### Propositions in a universe (`Ω_u`) and propositional extensionality -/

/-- A type-valued proposition (subsingleton) in universe `a`, denoted $\Omega_{\mathcal{U}}$. -/
structure UProp.{a} : Type (a + 1) where
  /-- The underlying type in universe `a`. -/
  carrier : Type a
  /-- Witness that the underlying type has at most one element. -/
  isProp : Subsingleton carrier

/-- Every `UProp` carrier is a `Subsingleton`. -/
instance instSubsingletonUPropCarrier (p : UProp.{u}) : Subsingleton p.carrier :=
  p.isProp

/-- Construct a `UProp.{u}` from a type `P : Type u` carrying a `Subsingleton` instance. -/
@[expose] def UProp.mk' (P : Type u) [h : Subsingleton P] : UProp.{u} :=
  ⟨P, h⟩

@[simp, constructive_zf]
theorem UProp.mk'_carrier (P : Type u) [Subsingleton P] : (UProp.mk' P).carrier = P := by
  rfl

/-- Construct an equivalence between subsingleton types from bidirectional maps. -/
def equivOfSubsingleton {α : Type u} {β : Type v} [Subsingleton α] [Subsingleton β]
    (f : α → β) (g : β → α) : α ≃ β where
  toFun := f
  invFun := g
  left_inv a := Subsingleton.elim (g (f a)) a
  right_inv b := Subsingleton.elim (f (g b)) b

@[simp, constructive_zf]
theorem equivOfSubsingleton_apply {α : Type u} {β : Type v} [Subsingleton α] [Subsingleton β]
    (f : α → β) (g : β → α) (a : α) : equivOfSubsingleton f g a = f a := by
  rfl

@[simp, constructive_zf]
theorem equivOfSubsingleton_symm_apply {α : Type u} {β : Type v} [Subsingleton α] [Subsingleton β]
    (f : α → β) (g : β → α) (b : β) : (equivOfSubsingleton f g).symm b = g b := by
  rfl

/-- Transfer `Subsingleton` backwards along an equivalence. -/
@[constructive_zf]
theorem subsingleton_of_equiv {α : Type u} {β : Type v} (e : α ≃ β) [Subsingleton β] :
    Subsingleton α :=
  ⟨fun a₁ a₂ ↦ e.injective (Subsingleton.elim (e a₁) (e a₂))⟩

/-- Propositional extensionality for `Type u`-valued propositions (`Ω_u`): logically equivalent
subsingleton types in universe `u` are equal. This is the explicit propositional extensionality
assumption of univalent foundations (Section 2). -/
def TypePropExt.{a} : Prop :=
  ∀ (p q : UProp.{a}), (p.carrier → q.carrier) → (q.carrier → p.carrier) → p = q

/-- Definitional unfolding of `TypePropExt`. -/
@[constructive_zf]
theorem typePropExt_def :
    TypePropExt.{u} =
      (∀ (p q : UProp.{u}), (p.carrier → q.carrier) → (q.carrier → p.carrier) → p = q) := by
  rfl

/-- Logical equivalence unfolding `TypePropExt`. -/
@[simp, constructive_zf]
theorem typePropExt_iff :
    TypePropExt.{u} ↔
      ∀ (p q : UProp.{u}), (p.carrier → q.carrier) → (q.carrier → p.carrier) → p = q := by
  rfl

/-- Extract carrier equality from `TypePropExt`. -/
@[constructive_zf]
theorem TypePropExt.carrier_eq (hpe : TypePropExt.{u}) {P Q : Type u}
    [Subsingleton P] [Subsingleton Q] (f : P → Q) (g : Q → P) : P = Q :=
  congrArg UProp.carrier (hpe (UProp.mk' P) (UProp.mk' Q) f g)

/-- Two `UProp`s are equal if their carriers are equal. -/
@[constructive_zf]
theorem UProp.ext_carrier {p q : UProp.{u}} (h : p.carrier = q.carrier) : p = q := by
  cases p; cases q
  simp only at h
  cases h
  congr

/-- The false proposition in universe `u`. -/
@[expose] def UProp.false : UProp.{u} :=
  ⟨PEmpty.{u + 1}, inferInstance⟩

/-- The true proposition in universe `u`. -/
@[expose] def UProp.true : UProp.{u} :=
  ⟨PUnit.{u + 1}, inferInstance⟩

@[simp, constructive_zf]
theorem UProp.false_carrier : (UProp.false.{u}).carrier = PEmpty.{u + 1} := by
  rfl

@[simp, constructive_zf]
theorem UProp.true_carrier : (UProp.true.{u}).carrier = PUnit.{u + 1} := by
  rfl

/-- Propositional truncation of a type `X : Type u` as an element of `UProp.{u}`. -/
@[expose] def UProp.trunc (X : Type u) : UProp.{u} :=
  ⟨Trunc X, inferInstance⟩

@[simp, constructive_zf]
theorem UProp.trunc_carrier (X : Type u) : (UProp.trunc X).carrier = Trunc X := by
  rfl

/-- Existential quantification in universe `max u v` via propositional truncation. -/
@[expose] def UProp.exists {α : Type u} (P : α → Type v) : UProp.{max u v} :=
  ⟨Trunc (Σ a : α, P a), inferInstance⟩

@[simp, constructive_zf]
theorem UProp.exists_carrier {α : Type u} (P : α → Type v) :
    (UProp.exists P).carrier = Trunc (Σ a : α, P a) := by
  rfl

/-- Constructive universal property of `Trunc` for maps into subsingletons. -/
def truncRecSubsingleton {α : Type u} {β : Type v} [Subsingleton β]
    (q : Trunc α) (f : α → β) : β :=
  Trunc.lift f (fun _ _ ↦ Subsingleton.elim _ _) q

@[simp, constructive_zf]
theorem truncRecSubsingleton_mk {α : Type u} {β : Type v} [Subsingleton β]
    (a : α) (f : α → β) : truncRecSubsingleton (Trunc.mk a) f = f a := by
  rfl

/-- Constructive elimination of `Trunc` into `Prop`. -/
@[constructive_zf]
theorem trunc_ind_prop {α : Type u} {P : Trunc α → Prop} (h : ∀ a : α, P (Trunc.mk a))
    (q : Trunc α) : P q :=
  Trunc.ind h q

/-- Every weakly constant map from `α` into any type `β` factors uniquely through `Trunc α`
(Kraus–Escardó–Coquand–Altenkirch Theorem 5.4, realized constructively via `Quot.lift`). -/
def truncLiftWeaklyConst {α : Type u} {β : Type v} (f : α → β) (hf : ∀ a b : α, f a = f b) :
    Trunc α → β :=
  Trunc.lift f hf

@[simp, constructive_zf]
theorem truncLiftWeaklyConst_mk {α : Type u} {β : Type v} (f : α → β)
    (hf : ∀ a b : α, f a = f b) (a : α) :
    truncLiftWeaklyConst f hf (Trunc.mk a) = f a := by
  rfl

/-- Uniqueness of the factorization through `Trunc α`. -/
@[constructive_zf]
theorem truncLiftWeaklyConst_unique {α : Type u} {β : Type v} (f : α → β)
    (hf : ∀ a b : α, f a = f b) (g : Trunc α → β) (hg : ∀ a : α, g (Trunc.mk a) = f a) :
    g = truncLiftWeaklyConst f hf :=
  funext fun q ↦
    Trunc.ind (β := fun q ↦ g q = truncLiftWeaklyConst f hf q) (fun a ↦ hg a) q

/-- Map a function across `Trunc`. -/
def truncMap {α : Type u} {β : Type v} (f : α → β) : Trunc α → Trunc β :=
  Trunc.map f

@[simp, constructive_zf]
theorem truncMap_mk {α : Type u} {β : Type v} (f : α → β) (a : α) :
    truncMap f (Trunc.mk a) = Trunc.mk (f a) := by
  rfl

/-- Universe-lifted equality type in `Type a`, mirroring Martin-Löf's `Id_X(x, y) : U`. -/
@[expose] def UEq.{a} {α : Type a} (x y : α) : Type a :=
  ULift.{a} (PLift (x = y))

/-- Construct a universe-lifted equality witness from `x = y`. -/
@[expose] def UEq.mk {α : Type u} {x y : α} (h : x = y) : UEq x y :=
  ULift.up (PLift.up h)

/-- Extract the underlying equality proof from a `UEq` witness. -/
@[constructive_zf]
theorem UEq.eq {α : Type u} {x y : α} (h : UEq x y) : x = y :=
  h.down.down

/-- `UEq x y` is a subsingleton. -/
instance instSubsingletonUEq {α : Type u} (x y : α) : Subsingleton (UEq x y) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩

/-- Constructive decidability of a type `P : Type u` as an inductive sum `P ⊕ (P → PEmpty)`. -/
inductive DecidableType (P : Type u) : Type u where
  /-- Witness that `P` is inhabited. -/
  | isTrue (h : P) : DecidableType P
  /-- Witness that `P` is empty. -/
  | isFalse (h : P → PEmpty.{u + 1}) : DecidableType P

/-- For a subsingleton `P`, `DecidableType P` is itself a subsingleton. -/
instance instSubsingletonDecidableType {P : Type u} [Subsingleton P] :
    Subsingleton (DecidableType P) :=
  ⟨fun a b ↦ by
    cases a with
    | isTrue p₁ =>
      cases b with
      | isTrue p₂ => exact congrArg DecidableType.isTrue (Subsingleton.elim p₁ p₂)
      | isFalse np => exact PEmpty.elim (np p₁)
    | isFalse np₁ =>
      cases b with
      | isTrue p₂ => exact PEmpty.elim (np₁ p₂)
      | isFalse np₂ =>
        exact congrArg DecidableType.isFalse (funext fun p ↦ PEmpty.elim (np₁ p))⟩

/-- Weak excluded middle for `UProp.{u}`: for every `P : UProp.{u}`, `¬ P` is decidable. -/
def WeakExcludedMiddle.{a} : Prop :=
  ∀ P : UProp.{a}, Nonempty (DecidableType (P.carrier → PEmpty.{a + 1}))

/-- Definitional unfolding of `WeakExcludedMiddle`. -/
@[constructive_zf]
theorem weakExcludedMiddle_def :
    WeakExcludedMiddle.{u} =
      (∀ P : UProp.{u}, Nonempty (DecidableType (P.carrier → PEmpty.{u + 1}))) := by
  rfl

/-- Logical equivalence unfolding `WeakExcludedMiddle`. -/
@[simp, constructive_zf]
theorem weakExcludedMiddle_iff :
    WeakExcludedMiddle.{u} ↔
      ∀ P : UProp.{u}, Nonempty (DecidableType (P.carrier → PEmpty.{u + 1})) := by
  rfl

/-! ### Explicit type size (`HasSize`) and resizing principles -/

/-- A type `X : Type b` has size `a` (`X has-size 𝒱`) when there is a type `small : Type a`
together with an equivalence `small ≃ X`. -/
structure HasSize.{a, b} (X : Type b) : Type (max (a + 1) b) where
  /-- The small representative type in universe `a`. -/
  small : Type a
  /-- The equivalence between the small representative and `X`. -/
  equiv : small ≃ X

/-- Every type `X : Type v` has size `v`. -/
def HasSize.refl (X : Type v) : HasSize.{v} X :=
  ⟨X, Equiv.refl X⟩

/-- Transport `HasSize` along an equivalence. -/
def HasSize.ofEquiv {X : Type u} {Z : Type w} (e : X ≃ Z) (h : HasSize.{v} X) :
    HasSize.{v} Z :=
  ⟨h.small, h.equiv.trans e⟩

/-- Lift a `HasSize` witness to a larger universe. -/
def HasSize.ulift {X : Type u} (h : HasSize.{v} X) : HasSize.{max v w} X :=
  ⟨ULift.{w} h.small, Equiv.ulift.trans h.equiv⟩

/-- If `P` is a subsingleton, then any small witness `h : HasSize.{v} P` has subsingleton
representative `h.small`. -/
instance instSubsingletonHasSizeSmall {P : Type u} [Subsingleton P] (h : HasSize.{v} P) :
    Subsingleton h.small :=
  subsingleton_of_equiv h.equiv

/-- Under propositional extensionality `TypePropExt.{v}`, the type `HasSize.{v} P` is a
subsingleton whenever `P` is a subsingleton. -/
@[constructive_zf]
theorem HasSize.subsingleton (hpe : TypePropExt.{v}) {P : Type u} [Subsingleton P] :
    Subsingleton (HasSize.{v} P) := by
  refine ⟨fun ⟨Y₁, e₁⟩ ⟨Y₂, e₂⟩ ↦ ?_⟩
  have hY₁ : Subsingleton Y₁ := subsingleton_of_equiv e₁
  have hY₂ : Subsingleton Y₂ := subsingleton_of_equiv e₂
  have hY : Y₁ = Y₂ := hpe.carrier_eq (fun y ↦ e₂.symm (e₁ y)) (fun y ↦ e₁.symm (e₂ y))
  cases hY
  have he : e₁ = e₂ := Equiv.ext fun y ↦ Subsingleton.elim (e₁ y) (e₂ y)
  cases he
  rfl

/-- Propositional impredicativity of universe `a`: `Ω_a` has size `a`. -/
def PropImpredicativity.{a} : Prop :=
  Nonempty (HasSize.{a} UProp.{a})

/-- Definitional unfolding of `PropImpredicativity`. -/
@[constructive_zf]
theorem propImpredicativity_def :
    PropImpredicativity.{u} = Nonempty (HasSize.{u} UProp.{u}) := by
  rfl

/-- Propositional resizing from universe `a` to universe `b`: every `P : UProp.{a}` has size
`b`. -/
def PropResizing.{a, b} : Prop :=
  ∀ P : UProp.{a}, Nonempty (HasSize.{b} P.carrier)

/-- Definitional unfolding of `PropResizing`. -/
@[constructive_zf]
theorem propResizing_def :
    PropResizing.{u, v} = (∀ P : UProp.{u}, Nonempty (HasSize.{v} P.carrier)) := by
  rfl

/-! ### Predicative `V`-powersets -/

/-- The `a`-powerset $\mathcal{P}_{\mathcal{V}}(X) = X \to \Omega_{\mathcal{V}}$ of a type
`X : Type b`. -/
structure Powerset.{a, b} (X : Type b) : Type (max (a + 1) b) where
  /-- The `a`-valued characteristic predicate of the subset. -/
  pred : X → UProp.{a}

/-- Membership `x ∈ A` of `x : X` in a `v`-subset `A : Powerset.{v} X`, living in `Type v`. -/
@[expose] def Powerset.mem {X : Type u} (x : X) (A : Powerset.{v} X) : Type v :=
  (A.pred x).carrier

/-- Definitional unfolding of `Powerset.mem`. -/
@[constructive_zf]
theorem Powerset.mem_def {X : Type u} (x : X) (A : Powerset.{v} X) :
    Powerset.mem x A = (A.pred x).carrier := by
  rfl

@[simp, constructive_zf]
theorem Powerset.mem_mk {X : Type u} (f : X → UProp.{v}) (x : X) :
    Powerset.mem x ⟨f⟩ = (f x).carrier := by
  rfl

/-- Membership in a `v`-subset is a subsingleton. -/
instance instSubsingletonPowersetMem {X : Type u} (x : X) (A : Powerset.{v} X) :
    Subsingleton (Powerset.mem x A) :=
  (A.pred x).isProp

/-- Subset inclusion `A ⊆ B` for `v`-subsets of `X : Type u`, living in `Type (max u v)`. -/
structure Powerset.subset {X : Type u} (A B : Powerset.{v} X) : Type (max u v) where
  /-- Every element of `A` belongs to `B`. -/
  imp : ∀ x : X, Powerset.mem x A → Powerset.mem x B

/-- Subset inclusion is a subsingleton. -/
instance instSubsingletonPowersetSubset {X : Type u} (A B : Powerset.{v} X) :
    Subsingleton (Powerset.subset A B) :=
  ⟨fun ⟨f⟩ ⟨g⟩ ↦ congrArg Powerset.subset.mk
    (funext fun x ↦ funext fun h ↦ Subsingleton.elim (f x h) (g x h))⟩

/-- Total type $\mathbb{T}(A) = \sum_{x : X} (x \in A)$ of a `v`-subset `A`. -/
structure Powerset.TotalType {X : Type u} (A : Powerset.{v} X) : Type (max u v) where
  /-- The underlying element of `X`. -/
  val : X
  /-- Witness that `val` belongs to `A`. -/
  mem : Powerset.mem val A

/-- Extensionality for `v`-subsets under `TypePropExt.{v}` (`arxiv.tex:438`). -/
@[constructive_zf]
theorem Powerset.ext (hpe : TypePropExt.{v}) {X : Type u} {A B : Powerset.{v} X}
    (hAB : Powerset.subset A B) (hBA : Powerset.subset B A) : A = B := by
  cases A with | mk f =>
  cases B with | mk g =>
  exact congrArg Powerset.mk (funext fun x ↦ hpe (f x) (g x) (hAB.imp x) (hBA.imp x))

/-! ### Constructive finite choice over `Fin n` and Kuratowski finiteness -/

/-- Constructive finite choice over `Fin n` for propositional truncation `Trunc`: a family of
truncated witnesses indexed by `Fin n` yields a truncated choice function. -/
@[constructive_zf]
def truncFinChoice :
    ∀ (n : ℕ) (Q : Fin n → Type u),
      (∀ i : Fin n, Trunc (Q i)) → Trunc (∀ i : Fin n, Q i) := by
  intro n
  induction n with
  | zero =>
    intro Q _
    exact Trunc.mk fun i ↦ Fin.elim0 i
  | succ k ih =>
    intro Q hQ
    have hinit : Trunc (∀ i : Fin k, Q i.castSucc) :=
      ih (fun i ↦ Q i.castSucc) (fun i ↦ hQ i.castSucc)
    have hlast : Trunc (Q (Fin.last k)) := hQ (Fin.last k)
    exact truncRecSubsingleton hinit fun f ↦
      truncRecSubsingleton hlast fun qLast ↦
        Trunc.mk (Fin.lastCases qLast f)

/-- A map `e : α → β` is constructively surjective when every `b : β` has a truncated fiber. -/
structure IsTruncSurjective {α : Type u} {β : Type v} (e : α → β) : Type (max u v) where
  /-- Every target point has a truncated preimage. -/
  surj : ∀ b : β, Trunc (Σ a : α, UEq.{v} (e a) b)

/-- `IsTruncSurjective` is a subsingleton. -/
instance instSubsingletonIsTruncSurjective {α : Type u} {β : Type v} (e : α → β) :
    Subsingleton (IsTruncSurjective e) :=
  ⟨fun ⟨f⟩ ⟨g⟩ ↦ congrArg IsTruncSurjective.mk (funext fun b ↦ Subsingleton.elim (f b) (g b))⟩

/-- A type `X : Type u` is *Kuratowski finite* if there exists some `n : ℕ` and a surjective map
`e : Fin n → X` (`arxiv.tex:1278-1281`). -/
structure IsKuratowskiFinite (X : Type u) : Type u where
  /-- Truncated enumeration witness `(n, e)` with `e : Fin n → X` surjective. -/
  witness : Trunc (Σ (n : ℕ) (e : Fin n → X), IsTruncSurjective e)

/-- `IsKuratowskiFinite X` is a subsingleton. -/
instance instSubsingletonIsKuratowskiFinite (X : Type u) :
    Subsingleton (IsKuratowskiFinite X) :=
  ⟨fun ⟨w₁⟩ ⟨w₂⟩ ↦ congrArg IsKuratowskiFinite.mk (Subsingleton.elim w₁ w₂)⟩

end Papers.arxiv_2008_01422

end
