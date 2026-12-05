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

public import Papers.arxiv_2008_01422.Foundations
public import Papers.arxiv_2008_01422.Basic
public import Papers.arxiv_2008_01422.WayBelow
public import Papers.arxiv_2008_01422.Algebraic

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Abstract Bases, Rounded Ideal Completion, and Continuous Retracts of Algebraic Dcpos

This module formalizes Section 6.4 (including the ideal-completion retract and local-smallness
results) of Tom de Jong and Martín Hötzel Escardó, *Domain Theory in Constructive and Predicative
Univalent Foundations* (`arXiv:2008.01422v4`):

- Abstract bases `AbstractBasis`, small preorders `SmallPreorder`, and the examples showing that
  every basis `(B, ≪^B)` of a `V`-dcpo and every small preorder or poset yields an abstract basis
  (`basisToAbstractBasis`, `preorderToAbstractBasis`, `posetToAbstractBasis`).
- Constructive counterexample (`UnaryRel3`, `errata_unary_interp_not_ideal_counterexample`)
  verifying that the printed unary-interpolation formula in `arxiv.tex:1622-1623` does not
  suffice for principal lower sets to be directed ideals; genuine binary interpolation is
  required.
- Directed subsets `IsDirectedSubset`, lower sets `IsLowerSet`, ideals `IsIdeal` / `Ideal`, the
  rounded ideal completion `idlDCPO`
  ($\mathrm{Idl}(B, \prec) : \mathcal{V}\text{-DCPO}_{\mathcal{V}^+, \mathcal{V}}$), its local
  smallness `idlDCPO_isLocallySmall`, roundedness of ideals (`ideals_are_rounded`), principal
  ideals `principalIdeal`, and the representation of every ideal as the directed supremum of its
  principal ideals (`ideal_as_sup_of_principal_ideals`).
- Characterization of the way-below relation in `idlDCPO` (`ideals_wayBelow_iff`), continuity of
  `idlDCPO` with basis `principalIdeal` (`idlBasis`, `idl_is_continuous`), and characterization of
  compact elements and algebraicity when the relation is reflexive
  (`idl_compact_iff_principal_of_refl`, `idlCompactBasis_of_refl`, `idl_is_algebraic_of_refl`).
- Universal property of ideal completion as the free `V`-dcpo on a small preorder or poset
  (`idlFreeExtPreorder`, `free_dcpo_on_preorder`, `idlFreeExt`, `free_dcpo_on_poset`).
- Representation of every locally small `V`-dcpo with a basis as a continuous retract of the
  algebraic `V`-dcpo $\mathrm{Idl}(B, \sqsubseteq^B)$ (`continuous_retract_of_algebraic`,
  `basisOrderIdl_isAlgebraic`), and necessity of local smallness (`locallySmall_of_retract_idl`).

All declarations in this module are proved constructively without `Classical.choice`
(`@[constructive_zf]`, using only `propext` and `Quot.sound`).

## Main declarations

* `AbstractBasis`, `AbstractBasis.unary_interp`, `SmallPreorder`, `basisToAbstractBasis`,
  `preorderToAbstractBasis`, `posetToAbstractBasis`.
* `UnaryRel3`, `unaryRel3Principal2`, `errata_unary_interp_not_ideal_counterexample`.
* `IsDirectedForRel`, `IsDirectedSubset`, `IsLowerSet`, `IsIdeal`, `Ideal`, `Ideal.ext`,
  `Ideal.mem`, `Ideal.le`, `idlDCPO`, `idlDCPO_isLocallySmall`.
* `ideals_are_rounded`, `principalIdeal`, `principalIdeal_mem`,
  `isDirected_principalIdealFamily`, `ideal_as_sup_of_principal_ideals`.
* `ideals_wayBelow_iff`, `idlBasis`, `idl_is_continuous`,
  `idl_compact_iff_principal_of_refl`, `idlCompactBasis_of_refl`, `idl_is_algebraic_of_refl`.
* `IsPreorderMonotone`, `idlFreeExtPreorder`, `idlFreeExtPreorder_principal`,
  `free_dcpo_on_preorder`, `idlFreeExt`, `idlFreeExt_principal`, `free_dcpo_on_poset`.
* `basisPreorder`, `basisOrderAbstractBasis`, `basisOrderIdl_isAlgebraic`,
  `continuous_retract_of_algebraic`, `locallySmall_of_retract_idl`.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 6.4 (lines 1614–1635): `AbstractBasis`, `basisToAbstractBasis`
  (Example 62), `SmallPreorder`, `preorderToAbstractBasis`,
  `posetToAbstractBasis` (Example 63).
- Section 6.4 (lines 1640–1693): `IsDirectedSubset`, `IsLowerSet`, `IsIdeal`, `Ideal`,
  `idlDCPO`, `ideals_are_rounded` (Lemma 67), `principalIdeal`,
  `isDirected_principalIdealFamily`, `ideal_as_sup_of_principal_ideals`
  (Lemma 69).
- Section 6.4 (lines 1699–1736): `ideals_wayBelow_iff`
  (Lemma 70), `idlBasis`, `idl_is_continuous`
  (Theorem 71), `idl_compact_iff_principal_of_refl`,
  `idlCompactBasis_of_refl`, `idl_is_algebraic_of_refl` (Lemma 72).
- Section 6.4 (lines 1738–1768): `idlFreeExtPreorder`, `free_dcpo_on_preorder`, `idlFreeExt`,
  `idlFreeExt_principal`, `free_dcpo_on_poset` (Theorem 73).
- Section 6.4 (lines 1862–1910): `basisPreorder`, `basisOrderAbstractBasis`,
  `basisOrderIdl_isAlgebraic`, `continuous_retract_of_algebraic`
  (Theorem 78).
- Section 6.4 (lines 1961–1973): `locallySmall_of_retract_idl`.

## Formalization notes

In `arXiv:2008.01422v4`, `arxiv.tex:1622-1623`, clause (iv) of Definition 61 (abstract basis)
names binary interpolation but prints the unary-interpolation formula
`∀ x y, x ≺ y → ∃ z, x ≺ z ∧ z ≺ y`. `errata_unary_interp_not_ideal_counterexample` proves that
the unary formula is insufficient for principal lower sets to be directed, and `AbstractBasis`
uses the intended binary-interpolation axiom. In `arxiv.tex:1643` (Definition 64), the definition
of a directed subset of an abstract basis prints `x, y ⊑ z` where `x, y ≺ z` is intended.
-/

public section

namespace Papers.arxiv_2008_01422

universe u v t

/-! ### Abstract bases, small preorders, and examples -/

/-- An `a`-abstract basis `(carrier, rel)` consisting of a small carrier equipped with a
proposition-valued, transitive relation satisfying nullary and binary interpolation. -/
structure AbstractBasis.{a} : Type (a + 1) where
  /-- The small carrier type of the abstract basis. -/
  carrier : Type a
  /-- The proposition-valued strict approximation relation `≺`. -/
  rel : carrier → carrier → Type a
  /-- The relation `rel` is proposition-valued (subsingleton). -/
  rel_isProp : ∀ x y : carrier, Subsingleton (rel x y)
  /-- Transitivity of `rel`. -/
  rel_trans : ∀ {x y z : carrier}, rel x y → rel y z → rel x z
  /-- Nullary interpolation: every element admits some element strictly below it. -/
  nullary_interp : ∀ x : carrier, Trunc (Σ y : carrier, rel y x)
  /-- Binary interpolation: any two elements below `z` admit a common upper bound below `z`. -/
  binary_interp : ∀ {x y z : carrier}, rel x z → rel y z →
    Trunc (Σ w : carrier, rel x w × rel y w × rel w z)

/-- Relation values in an `AbstractBasis` are subsingletons. -/
instance instSubsingletonAbstractBasisRel (B : AbstractBasis.{v}) (x y : B.carrier) :
    Subsingleton (B.rel x y) :=
  B.rel_isProp x y

/-- Unary interpolation follows immediately from binary interpolation by setting `y = x`. -/
@[constructive_zf]
def AbstractBasis.unary_interp (B : AbstractBasis.{v}) {x y : B.carrier} (hxy : B.rel x y) :
    Trunc (Σ z : B.carrier, B.rel x z × B.rel z y) :=
  truncMap (fun ⟨z, hxz, _, hzy⟩ ↦ ⟨z, hxz, hzy⟩) (B.binary_interp hxy hxy)

/-- A small preorder `(carrier, le)` with carrier and proposition-valued preorder in `Type a`. -/
structure SmallPreorder.{a} : Type (a + 1) where
  /-- The underlying carrier type. -/
  carrier : Type a
  /-- The proposition-valued preorder relation. -/
  le : carrier → carrier → Type a
  /-- The preorder relation is proposition-valued (subsingleton). -/
  le_isProp : ∀ x y : carrier, Subsingleton (le x y)
  /-- Reflexivity of the preorder. -/
  le_refl : ∀ x : carrier, le x x
  /-- Transitivity of the preorder. -/
  le_trans : ∀ {x y z : carrier}, le x y → le y z → le x z

/-- Order values in a `SmallPreorder` are subsingletons. -/
instance instSubsingletonSmallPreorderLe (P : SmallPreorder.{v}) (x y : P.carrier) :
    Subsingleton (P.le x y) :=
  P.le_isProp x y

/-- Forget antisymmetry to view a small poset as a `SmallPreorder`. -/
@[expose, constructive_zf]
def Poset.toSmallPreorder (P : Poset.{v, v}) : SmallPreorder.{v} where
  carrier := P.carrier
  le := P.le
  le_isProp := P.le_isProp
  le_refl := P.le_refl
  le_trans := P.le_trans

/-- Every basis `β` of a `V`-dcpo `D` induces an abstract basis `(β.carrier, β.wayBelowSmall)`. -/
@[expose, constructive_zf]
def basisToAbstractBasis {D : DCPO.{v, u, t}} (β : Basis D) : AbstractBasis.{v} where
  carrier := β.carrier
  rel := β.wayBelowSmall
  rel_isProp := inferInstance
  rel_trans {x y z} hxy hyz :=
    (β.wayBelowSmall_equiv x z).symm
      (WayBelow.trans (β.wayBelowSmall_equiv x y hxy) (β.wayBelowSmall_equiv y z hyz))
  nullary_interp x :=
    truncMap (fun ⟨b, hb⟩ ↦ ⟨b, (β.wayBelowSmall_equiv b x).symm hb⟩)
      (nullary_interpolation β (β.fn x))
  binary_interp {x y z} hxz hyz :=
    truncMap (fun ⟨b, hxb, hyb, hbz⟩ ↦
      ⟨b, (β.wayBelowSmall_equiv x b).symm hxb,
        (β.wayBelowSmall_equiv y b).symm hyb,
        (β.wayBelowSmall_equiv b z).symm hbz⟩)
      (binary_interpolation β (β.wayBelowSmall_equiv x z hxz) (β.wayBelowSmall_equiv y z hyz))

/-- Every small preorder is an abstract basis via reflexivity for both interpolation axioms. -/
@[expose, constructive_zf]
def preorderToAbstractBasis (P : SmallPreorder.{v}) : AbstractBasis.{v} where
  carrier := P.carrier
  rel := P.le
  rel_isProp := P.le_isProp
  rel_trans := P.le_trans
  nullary_interp x := Trunc.mk ⟨x, P.le_refl x⟩
  binary_interp {_ _ z} hxz hyz := Trunc.mk ⟨z, hxz, hyz, P.le_refl z⟩

/-- Every small poset is an abstract basis via its underlying small preorder. -/
@[expose, constructive_zf]
def posetToAbstractBasis (P : Poset.{v, v}) : AbstractBasis.{v} :=
  preorderToAbstractBasis P.toSmallPreorder

/-! ### Directed subsets, lower sets, ideals, and the rounded ideal completion -/

/-- Directedness of a `v`-subset `A` with respect to an arbitrary binary relation `R`. -/
structure IsDirectedForRel {X : Type v} (R : X → X → Type v) (A : Powerset.{v} X) : Type v where
  /-- The subset `A` is propositionally inhabited. -/
  inhabited : Trunc (Powerset.TotalType A)
  /-- Any two elements of `A` admit a common `R`-upper bound in `A`. -/
  dir : ∀ {x y : X}, Powerset.mem x A → Powerset.mem y A →
    Trunc (Σ z : X, Powerset.mem z A × R x z × R y z)

/-- Directedness with respect to a binary relation is proposition-valued. -/
instance instSubsingletonIsDirectedForRel {X : Type v} (R : X → X → Type v) (A : Powerset.{v} X) :
    Subsingleton (IsDirectedForRel R A) :=
  ⟨fun ⟨h₁, d₁⟩ ⟨h₂, d₂⟩ ↦ by
    have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
    have hd : @d₁ = @d₂ := by
      funext x y hx hy
      exact Subsingleton.elim (d₁ hx hy) (d₂ hx hy)
    cases hh; cases hd; rfl⟩

/-- A `v`-subset `A` of an abstract basis `B` is *directed* if it is inhabited and every pair of
elements in `A` admits a common `B.rel`-upper bound in `A`. -/
structure IsDirectedSubset (B : AbstractBasis.{v}) (A : Powerset.{v} B.carrier) : Type v where
  /-- The subset `A` is propositionally inhabited. -/
  inhabited : Trunc (Powerset.TotalType A)
  /-- Any two elements of `A` admit a common `B.rel`-upper bound in `A`. -/
  dir : ∀ {x y : B.carrier}, Powerset.mem x A → Powerset.mem y A →
    Trunc (Σ z : B.carrier, Powerset.mem z A × B.rel x z × B.rel y z)

/-- Directedness of a subset of an abstract basis is proposition-valued. -/
instance instSubsingletonIsDirectedSubset (B : AbstractBasis.{v}) (A : Powerset.{v} B.carrier) :
    Subsingleton (IsDirectedSubset B A) :=
  ⟨fun ⟨h₁, d₁⟩ ⟨h₂, d₂⟩ ↦ by
    have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
    have hd : @d₁ = @d₂ := by
      funext x y hx hy
      exact Subsingleton.elim (d₁ hx hy) (d₂ hx hy)
    cases hh; cases hd; rfl⟩

/-- View `IsDirectedSubset B A` as `IsDirectedForRel B.rel A`. -/
@[constructive_zf]
def IsDirectedSubset.toIsDirectedForRel {B : AbstractBasis.{v}} {A : Powerset.{v} B.carrier}
    (h : IsDirectedSubset B A) : IsDirectedForRel B.rel A :=
  ⟨h.inhabited, h.dir⟩

/-! ### Counterexample: unary interpolation does not suffice for directed principal lower sets -/

/-- Case-elimination helper for `Fin 3` without tactics or classical choice. -/
private def fin3Rec {C : Fin 3 → Sort u} (h0 : C 0) (h1 : C 1) (h2 : C 2) : ∀ x : Fin 3, C x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨n + 3, h⟩ => (Nat.not_lt.mpr (Nat.le_add_left 3 n) h).elim

/-- The binary relation on `Fin 3` with `0 ≺ 0`, `1 ≺ 1`, `0 ≺ 2`, and `1 ≺ 2`, and `PEmpty` on
all other pairs. -/
@[expose] def UnaryRel3 (x y : Fin 3) : Type 0 :=
  match x.val, y.val with
  | 0, 0 => PUnit
  | 1, 1 => PUnit
  | 0, 2 => PUnit
  | 1, 2 => PUnit
  | _, _ => PEmpty

/-- `UnaryRel3` is proposition-valued. -/
instance instSubsingletonUnaryRel3 (x y : Fin 3) : Subsingleton (UnaryRel3 x y) :=
  fin3Rec (C := fun x ↦ Subsingleton (UnaryRel3 x y))
    (fin3Rec (C := fun y ↦ Subsingleton (UnaryRel3 0 y))
      (inferInstanceAs (Subsingleton PUnit)) (inferInstanceAs (Subsingleton PEmpty))
      (inferInstanceAs (Subsingleton PUnit)) y)
    (fin3Rec (C := fun y ↦ Subsingleton (UnaryRel3 1 y))
      (inferInstanceAs (Subsingleton PEmpty)) (inferInstanceAs (Subsingleton PUnit))
      (inferInstanceAs (Subsingleton PUnit)) y)
    (fin3Rec (C := fun y ↦ Subsingleton (UnaryRel3 2 y))
      (inferInstanceAs (Subsingleton PEmpty)) (inferInstanceAs (Subsingleton PEmpty))
      (inferInstanceAs (Subsingleton PEmpty)) y)
    x

/-- Helper: `2 : Fin 3` has no outgoing `UnaryRel3` edges. -/
private def unaryRel3_two_elim {y : Fin 3} (h : UnaryRel3 2 y) : PEmpty :=
  fin3Rec (C := fun y ↦ UnaryRel3 2 y → PEmpty) id id id y h

/-- `UnaryRel3` is transitive. -/
@[constructive_zf]
def unaryRel3_trans : ∀ {x y z : Fin 3}, UnaryRel3 x y → UnaryRel3 y z → UnaryRel3 x z :=
  fun {x y z} ↦
    fin3Rec (C := fun x ↦ UnaryRel3 x y → UnaryRel3 y z → UnaryRel3 x z)
      (fin3Rec (C := fun y ↦ UnaryRel3 0 y → UnaryRel3 y z → UnaryRel3 0 z)
        (fun _ hyz ↦ hyz) (fun h _ ↦ PEmpty.elim h)
        (fun _ h ↦ PEmpty.elim (unaryRel3_two_elim h)) y)
      (fin3Rec (C := fun y ↦ UnaryRel3 1 y → UnaryRel3 y z → UnaryRel3 1 z)
        (fun h _ ↦ PEmpty.elim h) (fun _ hyz ↦ hyz)
        (fun _ h ↦ PEmpty.elim (unaryRel3_two_elim h)) y)
      (fun h _ ↦ PEmpty.elim (unaryRel3_two_elim h))
      x

/-- `UnaryRel3` satisfies nullary interpolation. -/
@[constructive_zf]
def unaryRel3_nullary_interp : ∀ x : Fin 3, Trunc (Σ y : Fin 3, UnaryRel3 y x) :=
  fin3Rec
    (Trunc.mk ⟨0, PUnit.unit⟩)
    (Trunc.mk ⟨1, PUnit.unit⟩)
    (Trunc.mk ⟨0, PUnit.unit⟩)

/-- `UnaryRel3` satisfies unary interpolation. -/
@[constructive_zf]
def unaryRel3_unary_interp :
    ∀ x y : Fin 3, UnaryRel3 x y → Trunc (Σ z : Fin 3, UnaryRel3 x z × UnaryRel3 z y) :=
  fun x y ↦
    fin3Rec (C := fun x ↦ UnaryRel3 x y → Trunc (Σ z : Fin 3, UnaryRel3 x z × UnaryRel3 z y))
      (fin3Rec (C := fun y ↦ UnaryRel3 0 y → Trunc (Σ z : Fin 3, UnaryRel3 0 z × UnaryRel3 z y))
        (fun _ ↦ Trunc.mk ⟨0, PUnit.unit, PUnit.unit⟩) (fun h ↦ PEmpty.elim h)
        (fun _ ↦ Trunc.mk ⟨0, PUnit.unit, PUnit.unit⟩) y)
      (fin3Rec (C := fun y ↦ UnaryRel3 1 y → Trunc (Σ z : Fin 3, UnaryRel3 1 z × UnaryRel3 z y))
        (fun h ↦ PEmpty.elim h) (fun _ ↦ Trunc.mk ⟨1, PUnit.unit, PUnit.unit⟩)
        (fun _ ↦ Trunc.mk ⟨1, PUnit.unit, PUnit.unit⟩) y)
      (fun h ↦ PEmpty.elim (unaryRel3_two_elim h))
      x

/-- The principal lower set `{ y : Fin 3 | UnaryRel3 y 2 }` for `UnaryRel3`. -/
@[expose] def unaryRel3Principal2 : Powerset.{0} (Fin 3) :=
  ⟨fun y ↦ UProp.mk' (UnaryRel3 y 2)⟩

/-- `UnaryRel3` fails binary interpolation at `(0, 1, 2)`. -/
@[constructive_zf]
theorem unaryRel3_not_binary_interp :
    ¬ Nonempty (Trunc (Σ w : Fin 3, UnaryRel3 0 w × UnaryRel3 1 w × UnaryRel3 w 2)) := by
  rintro ⟨q⟩
  refine trunc_ind_prop (P := fun _ ↦ False) (fun ⟨w, h0w, h1w, hw2⟩ ↦ ?_) q
  refine fin3Rec (C := fun w ↦ UnaryRel3 0 w → UnaryRel3 1 w → UnaryRel3 w 2 → False)
    ?_ ?_ ?_ w h0w h1w hw2
  · intro _ h _; exact PEmpty.elim h
  · intro h _ _; exact PEmpty.elim h
  · intro _ _ h; exact PEmpty.elim h

/-- The principal lower set `unaryRel3Principal2` fails directedness with respect to `UnaryRel3`.
-/
@[constructive_zf]
theorem unaryRel3Principal2_not_directed :
    ¬ Nonempty (IsDirectedForRel UnaryRel3 unaryRel3Principal2) := by
  rintro ⟨hdir⟩
  have h0 : Powerset.mem (0 : Fin 3) unaryRel3Principal2 := PUnit.unit
  have h1 : Powerset.mem (1 : Fin 3) unaryRel3Principal2 := PUnit.unit
  exact unaryRel3_not_binary_interp ⟨truncMap (fun ⟨w, hw2, h0w, h1w⟩ ↦ ⟨w, h0w, h1w, hw2⟩)
    (hdir.dir h0 h1)⟩

/-- Verified counterexample showing that unary interpolation is insufficient for the definition of
an abstract basis: `UnaryRel3` on `Fin 3` is proposition-valued, transitive, and satisfies both
nullary and unary interpolation, yet fails binary interpolation at `(0, 1, 2)` and its principal
lower set `unaryRel3Principal2` fails directedness. -/
@[constructive_zf]
theorem errata_unary_interp_not_ideal_counterexample :
    (∀ x y : Fin 3, Subsingleton (UnaryRel3 x y)) ∧
    (∀ {x y z : Fin 3}, UnaryRel3 x y → UnaryRel3 y z → Nonempty (UnaryRel3 x z)) ∧
    (∀ x : Fin 3, Nonempty (Trunc (Σ y : Fin 3, UnaryRel3 y x))) ∧
    (∀ x y : Fin 3, UnaryRel3 x y →
      Nonempty (Trunc (Σ z : Fin 3, UnaryRel3 x z × UnaryRel3 z y))) ∧
    (¬ Nonempty (Trunc (Σ w : Fin 3, UnaryRel3 0 w × UnaryRel3 1 w × UnaryRel3 w 2))) ∧
    (¬ Nonempty (IsDirectedForRel UnaryRel3 unaryRel3Principal2)) :=
  ⟨instSubsingletonUnaryRel3,
   fun h₁ h₂ ↦ ⟨unaryRel3_trans h₁ h₂⟩,
   fun x ↦ ⟨unaryRel3_nullary_interp x⟩,
   fun x y h ↦ ⟨unaryRel3_unary_interp x y h⟩,
   unaryRel3_not_binary_interp,
   unaryRel3Principal2_not_directed⟩

/-! ### Lower sets, ideals, and the dcpo `Idl(B, ≺)` -/

/-- A `v`-subset `A` of an abstract basis `B` is a *lower set* if it is downward closed under
`B.rel`. -/
structure IsLowerSet (B : AbstractBasis.{v}) (A : Powerset.{v} B.carrier) : Type v where
  /-- Downward closure under `B.rel`. -/
  lower : ∀ {x y : B.carrier}, B.rel x y → Powerset.mem y A → Powerset.mem x A

/-- Being a lower set is proposition-valued. -/
instance instSubsingletonIsLowerSet (B : AbstractBasis.{v}) (A : Powerset.{v} B.carrier) :
    Subsingleton (IsLowerSet B A) :=
  ⟨fun ⟨l₁⟩ ⟨l₂⟩ ↦ congrArg IsLowerSet.mk (funext fun _ ↦ funext fun _ ↦ funext fun hxy ↦
    funext fun hy ↦ Subsingleton.elim (l₁ hxy hy) (l₂ hxy hy))⟩

/-- A `v`-subset `A` of an abstract basis `B` is an *ideal* if it is both a directed subset and a
lower set. -/
structure IsIdeal (B : AbstractBasis.{v}) (A : Powerset.{v} B.carrier) : Type v where
  /-- Witness that `A` is a directed subset of `B`. -/
  directed : IsDirectedSubset B A
  /-- Witness that `A` is a lower set in `B`. -/
  lowerSet : IsLowerSet B A

/-- Being an ideal is proposition-valued. -/
instance instSubsingletonIsIdeal (B : AbstractBasis.{v}) (A : Powerset.{v} B.carrier) :
    Subsingleton (IsIdeal B A) :=
  ⟨fun ⟨d₁, l₁⟩ ⟨d₂, l₂⟩ ↦ by
    have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
    have hl : l₁ = l₂ := Subsingleton.elim l₁ l₂
    cases hd; cases hl; rfl⟩

/-- An ideal of an abstract basis `B` is a `v`-subset of `B.carrier` satisfying `IsIdeal`. -/
structure Ideal (B : AbstractBasis.{v}) : Type (v + 1) where
  /-- The underlying `v`-subset of `B.carrier`. -/
  subset : Powerset.{v} B.carrier
  /-- Proof that `subset` is an ideal. -/
  isIdeal : IsIdeal B subset

/-- Membership `x ∈ I` in an ideal `I : Ideal B`, living in `Type v`. -/
@[expose] def Ideal.mem {B : AbstractBasis.{v}} (x : B.carrier) (I : Ideal B) : Type v :=
  Powerset.mem x I.subset

/-- Definitional unfolding of `Ideal.mem`. -/
@[constructive_zf]
theorem Ideal.mem_def {B : AbstractBasis.{v}} (x : B.carrier) (I : Ideal B) :
    Ideal.mem x I = Powerset.mem x I.subset := by
  rfl

/-- Membership in a constructed ideal unfolds to membership in its underlying subset. -/
@[simp, constructive_zf]
theorem Ideal.mem_mk {B : AbstractBasis.{v}} (A : Powerset.{v} B.carrier) (hA : IsIdeal B A)
    (x : B.carrier) : Ideal.mem x ⟨A, hA⟩ = Powerset.mem x A := by
  rfl

/-- Membership in an ideal is proposition-valued. -/
instance instSubsingletonIdealMem {B : AbstractBasis.{v}} (x : B.carrier) (I : Ideal B) :
    Subsingleton (Ideal.mem x I) :=
  instSubsingletonPowersetMem x I.subset

/-- Inclusion order `I ⊆ J` on ideals of an abstract basis `B`, living in `Type v`. -/
@[expose] def Ideal.le {B : AbstractBasis.{v}} (I J : Ideal B) : Type v :=
  Powerset.subset I.subset J.subset

/-- Definitional unfolding of `Ideal.le`. -/
@[constructive_zf]
theorem Ideal.le_def {B : AbstractBasis.{v}} (I J : Ideal B) :
    Ideal.le I J = Powerset.subset I.subset J.subset := by
  rfl

/-- Inclusion of ideals is proposition-valued. -/
instance instSubsingletonIdealLe {B : AbstractBasis.{v}} (I J : Ideal B) :
    Subsingleton (Ideal.le I J) :=
  instSubsingletonPowersetSubset I.subset J.subset

/-- Extensionality for ideals under propositional extensionality `TypePropExt.{v}`. -/
@[constructive_zf]
theorem Ideal.ext (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}} {I J : Ideal B}
    (hIJ : Ideal.le I J) (hJI : Ideal.le J I) : I = J := by
  cases I with | mk A hA =>
  cases J with | mk C hC =>
  have hAC : A = C := Powerset.ext hpe hIJ hJI
  cases hAC
  exact congrArg (Ideal.mk A) (Subsingleton.elim hA hC)

/-- The poset of ideals of an abstract basis `B` ordered by subset inclusion. -/
@[expose, constructive_zf]
def idealPoset (hpe : TypePropExt.{v}) (B : AbstractBasis.{v}) : Poset.{v + 1, v} where
  carrier := Ideal B
  le := Ideal.le
  le_isProp := inferInstance
  le_refl _ := ⟨fun _ h ↦ h⟩
  le_antisymm h₁ h₂ := Ideal.ext hpe h₁ h₂
  le_trans h₁ h₂ := ⟨fun x hx ↦ h₂.imp x (h₁.imp x hx)⟩

/-- Union subset `λ x. ∃ a : A, x ∈ α a` of a `v`-indexed family of ideals. -/
@[expose] def idealUnionSubset {B : AbstractBasis.{v}} {A : Type v} (α : A → Ideal B) :
    Powerset.{v} B.carrier :=
  ⟨fun x ↦ UProp.exists (fun a : A ↦ Ideal.mem x (α a))⟩

/-- The union of a directed family of ideals is again an ideal. -/
@[constructive_zf]
def isIdeal_idealUnionSubset (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}} {A : Type v}
    (α : A → Ideal B) (hα : IsDirected (P := idealPoset hpe B) α) :
    IsIdeal B (idealUnionSubset α) where
  directed :=
    { inhabited :=
        truncRecSubsingleton hα.inhabited fun a ↦
          truncMap (fun p : Powerset.TotalType (α a).subset ↦
            ⟨p.val, Trunc.mk ⟨a, p.mem⟩⟩) (α a).isIdeal.directed.inhabited
      dir := fun {x y} hx hy ↦
        truncRecSubsingleton hx fun ⟨a, hxa⟩ ↦
          truncRecSubsingleton hy fun ⟨b, hyb⟩ ↦
            truncRecSubsingleton (hα.dir a b) fun ⟨c, hac, hbc⟩ ↦
              truncMap (fun ⟨z, hzc, hxz, hyz⟩ ↦ ⟨z, Trunc.mk ⟨c, hzc⟩, hxz, hyz⟩)
                ((α c).isIdeal.directed.dir (hac.imp x hxa) (hbc.imp y hyb)) }
  lowerSet :=
    ⟨fun hxy hy ↦ truncMap (fun ⟨a, hya⟩ ↦ ⟨a, (α a).isIdeal.lowerSet.lower hxy hya⟩) hy⟩

/-- The rounded ideal completion `Idl(B, ≺)` as a `V`-dcpo in `DCPO.{v, v + 1, v}`. -/
@[expose, constructive_zf]
def idlDCPO (hpe : TypePropExt.{v}) (B : AbstractBasis.{v}) : DCPO.{v, v + 1, v} where
  carrier := Ideal B
  le := Ideal.le
  le_isProp := inferInstance
  le_refl _ := ⟨fun _ h ↦ h⟩
  le_antisymm h₁ h₂ := Ideal.ext hpe h₁ h₂
  le_trans h₁ h₂ := ⟨fun x hx ↦ h₂.imp x (h₁.imp x hx)⟩
  sup α hα := ⟨idealUnionSubset α, isIdeal_idealUnionSubset hpe α hα⟩
  isSup_sup _ _ :=
    { isUB := ⟨fun a ↦ ⟨fun _ hx ↦ Trunc.mk ⟨a, hx⟩⟩⟩
      least := fun J hJ ↦
        ⟨fun x hx ↦
          have : Subsingleton (Powerset.mem x J.subset) := instSubsingletonPowersetMem x J.subset
          truncRecSubsingleton hx fun ⟨a, hxa⟩ ↦ (hJ.ub a).imp x hxa⟩ }

/-- Membership in a directed supremum of ideals unfolds to truncated membership in some term. -/
@[simp, constructive_zf]
theorem idlDCPO_sup_mem (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}} {A : Type v}
    (α : A → Ideal B) (hα : IsDirected (P := (idlDCPO hpe B).toPoset) α) (x : B.carrier) :
    Ideal.mem x ((idlDCPO hpe B).sup α hα) = Trunc (Σ a : A, Ideal.mem x (α a)) := by
  rfl

/-- The ideal completion `idlDCPO hpe B` is locally small because its order lives in `Type v`. -/
@[constructive_zf]
def idlDCPO_isLocallySmall (hpe : TypePropExt.{v}) (B : AbstractBasis.{v}) :
    IsLocallySmall (idlDCPO hpe B) :=
  IsLocallySmall.ofSmallOrder (idlDCPO hpe B)

/-- Every ideal of an abstract basis is rounded: if `x ∈ I`, then there exists `y ∈ I` with
`x ≺ y`. -/
@[constructive_zf]
def ideals_are_rounded {B : AbstractBasis.{v}} (I : Ideal B) {x : B.carrier}
    (hx : Ideal.mem x I) : Trunc (Σ y : B.carrier, Ideal.mem y I × B.rel x y) :=
  truncMap (fun ⟨y, hyI, hxy, _⟩ ↦ ⟨y, hyI, hxy⟩) (I.isIdeal.directed.dir hx hx)

/-- The principal ideal `↓x = { y : B.carrier | y ≺ x }` of an element `x` in an abstract basis.
-/
@[expose, constructive_zf]
def principalIdeal (B : AbstractBasis.{v}) (x : B.carrier) : Ideal B where
  subset := ⟨fun y ↦ UProp.mk' (B.rel y x)⟩
  isIdeal :=
    { directed :=
        { inhabited := truncMap (fun ⟨y, hyx⟩ ↦ ⟨y, hyx⟩) (B.nullary_interp x)
          dir := fun hyx hzx ↦
            truncMap (fun ⟨w, hyw, hzw, hwx⟩ ↦ ⟨w, hwx, hyw, hzw⟩)
              (B.binary_interp hyx hzx) }
      lowerSet := ⟨fun hzy hyx ↦ B.rel_trans hzy hyx⟩ }

/-- Membership `y ∈ ↓x` in a principal ideal is `B.rel y x`. -/
@[simp, constructive_zf]
theorem principalIdeal_mem (B : AbstractBasis.{v}) (x y : B.carrier) :
    Ideal.mem y (principalIdeal B x) = B.rel y x := by
  rfl

/-- `principalIdeal B` is monotone with respect to `B.rel`. -/
@[constructive_zf]
def principalIdeal_mono {B : AbstractBasis.{v}} {x y : B.carrier} (hxy : B.rel x y) :
    Ideal.le (principalIdeal B x) (principalIdeal B y) :=
  ⟨fun _ hzx ↦ B.rel_trans hzx hxy⟩

/-- If `x ∈ I`, then `↓x ⊆ I` because `I` is a lower set. -/
@[constructive_zf]
def principalIdeal_le_of_mem {B : AbstractBasis.{v}} {I : Ideal B} {x : B.carrier}
    (hx : Ideal.mem x I) : Ideal.le (principalIdeal B x) I :=
  ⟨fun _ hyx ↦ I.isIdeal.lowerSet.lower hyx hx⟩

/-- For any ideal `I`, the family `(x, p) : TotalType I.subset ↦ ↓x` is directed in `idlDCPO`. -/
@[constructive_zf]
def isDirected_principalIdealFamily (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}}
    (I : Ideal B) :
    IsDirected (P := (idlDCPO hpe B).toPoset)
      (fun p : Powerset.TotalType I.subset ↦ principalIdeal B p.val) where
  inhabited := I.isIdeal.directed.inhabited
  dir p₁ p₂ :=
    truncMap (fun ⟨z, hzI, h₁z, h₂z⟩ ↦
      ⟨⟨z, hzI⟩, principalIdeal_mono h₁z, principalIdeal_mono h₂z⟩)
      (I.isIdeal.directed.dir p₁.mem p₂.mem)

/-- Every ideal `I` is the supremum of its family of principal ideals `↓x` for `x ∈ I`. -/
@[constructive_zf]
def isSup_principalIdealFamily (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}} (I : Ideal B) :
    IsSup (P := (idlDCPO hpe B).toPoset)
      (fun p : Powerset.TotalType I.subset ↦ principalIdeal B p.val) I where
  isUB := ⟨fun p ↦ principalIdeal_le_of_mem p.mem⟩
  least (J : Ideal B) hJ :=
    ⟨fun x hx ↦ truncRecSubsingleton (β := Powerset.mem x J.subset) (ideals_are_rounded I hx)
      fun ⟨y, hyI, hxy⟩ ↦ (hJ.ub ⟨y, hyI⟩).imp x hxy⟩

/-- Every ideal `I` equals the directed supremum of `principalIdeal B x` over `x ∈ I`. -/
@[constructive_zf]
theorem ideal_as_sup_of_principal_ideals (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}}
    (I : Ideal B) :
    I = (idlDCPO hpe B).sup
      (fun p : Powerset.TotalType I.subset ↦ principalIdeal B p.val)
      (isDirected_principalIdealFamily hpe I) :=
  ((idlDCPO hpe B).sup_eq_of_isSup (isDirected_principalIdealFamily hpe I)
    (isSup_principalIdealFamily hpe I)).symm

/-! ### Way-below in `Idl(B, ≺)`, continuity, and algebraicity -/

/-- In `idlDCPO hpe B`, `I ≪ J` holds if and only if there exists `x ∈ J` with `I ⊆ ↓x`. -/
@[constructive_zf]
def ideals_wayBelow_iff (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}} (I J : Ideal B) :
    WayBelow (D := idlDCPO hpe B) I J ≃
      Trunc (Σ x : B.carrier, Ideal.mem x J × Ideal.le I (principalIdeal B x)) :=
  have : Subsingleton (WayBelow (D := idlDCPO hpe B) I J) :=
    instSubsingletonWayBelow (D := idlDCPO hpe B) I J
  equivOfSubsingleton
    (fun hIJ ↦
      have hJsup : Ideal.le J ((idlDCPO hpe B).sup
          (fun p : Powerset.TotalType J.subset ↦ principalIdeal B p.val)
          (isDirected_principalIdealFamily hpe J)) :=
        (ideal_as_sup_of_principal_ideals hpe J) ▸ (idlDCPO hpe B).le_refl J
      truncMap (fun ⟨p, hp⟩ ↦ ⟨p.val, p.mem, hp⟩)
        (hIJ.below_dir (fun p : Powerset.TotalType J.subset ↦ principalIdeal B p.val)
          (isDirected_principalIdealFamily hpe J) hJsup))
    (fun h ↦
      truncRecSubsingleton h fun ⟨x, hxJ, hIx⟩ ↦
        { below_dir := fun α _ hJ ↦
            truncMap (fun ⟨a, hxa⟩ ↦
              ⟨a, ⟨fun y hyI ↦ (α a).isIdeal.lowerSet.lower (hIx.imp y hyI) hxa⟩⟩)
              (hJ.imp x hxJ) })

/-- If `x ∈ I`, then `↓x ≪ I` in `idlDCPO hpe B`. -/
@[constructive_zf]
def principalIdeal_wayBelow_of_mem (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}}
    (I : Ideal B) {x : B.carrier} (hx : Ideal.mem x I) :
    WayBelow (D := idlDCPO hpe B) (principalIdeal B x) I :=
  (ideals_wayBelow_iff hpe (principalIdeal B x) I).symm
    (truncMap (fun ⟨y, hyI, hxy⟩ ↦ ⟨y, hyI, principalIdeal_mono hxy⟩)
      (ideals_are_rounded I hx))

/-- The map `principalIdeal B : B.carrier → Ideal B` is a basis for `idlDCPO hpe B`. -/
@[expose, constructive_zf]
def idlBasis (hpe : TypePropExt.{v}) (B : AbstractBasis.{v}) : Basis (idlDCPO hpe B) where
  carrier := B.carrier
  fn := principalIdeal B
  approx I :=
    Trunc.mk
      { idx := Powerset.TotalType I.subset
        fam := Powerset.TotalType.val
        directed := isDirected_principalIdealFamily hpe I
        isSup := isSup_principalIdealFamily hpe I
        wayBelow := fun p ↦ principalIdeal_wayBelow_of_mem hpe I p.mem }
  wayBelowSmall b₁ b₂ :=
    Trunc (Σ x : B.carrier,
      B.rel x b₂ × Ideal.le (principalIdeal B b₁) (principalIdeal B x))
  wayBelowSmall_equiv b₁ b₂ :=
    (ideals_wayBelow_iff hpe (principalIdeal B b₁) (principalIdeal B b₂)).symm

/-- The carrier of `idlBasis hpe B` is `B.carrier`. -/
@[simp, constructive_zf]
theorem idlBasis_carrier (hpe : TypePropExt.{v}) (B : AbstractBasis.{v}) :
    (idlBasis hpe B).carrier = B.carrier := by
  rfl

/-- The basis map of `idlBasis hpe B` is `principalIdeal B`. -/
@[constructive_zf]
theorem idlBasis_fn (hpe : TypePropExt.{v}) (B : AbstractBasis.{v}) :
    (idlBasis hpe B).fn = principalIdeal B := by
  rfl

/-- The ideal completion `idlDCPO hpe B` is a continuous `V`-dcpo. -/
@[constructive_zf]
def idl_is_continuous (hpe : TypePropExt.{v}) (B : AbstractBasis.{v}) :
    IsContinuousDcpo (idlDCPO hpe B) :=
  ⟨Trunc.mk (idlBasis hpe B)⟩

/-- When `B.rel` is reflexive, every principal ideal `↓x` is compact in `idlDCPO hpe B`. -/
@[constructive_zf]
def principalIdeal_isCompact_of_refl (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}}
    (hrefl : ∀ x : B.carrier, B.rel x x) (x : B.carrier) :
    IsCompact (D := idlDCPO hpe B) (principalIdeal B x) :=
  (ideals_wayBelow_iff hpe (principalIdeal B x) (principalIdeal B x)).symm
    (Trunc.mk ⟨x, hrefl x, (idlDCPO hpe B).le_refl (principalIdeal B x)⟩)

/-- When `B.rel` is reflexive, an ideal `I` is compact in `idlDCPO hpe B` if and only if it is a
principal ideal. -/
@[constructive_zf]
def idl_compact_iff_principal_of_refl (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}}
    (hrefl : ∀ x : B.carrier, B.rel x x) (I : Ideal B) :
    IsCompact (D := idlDCPO hpe B) I ≃
      Trunc (Σ x : B.carrier, UEq.{v + 1} I (principalIdeal B x)) :=
  have : Subsingleton (IsCompact (D := idlDCPO hpe B) I) :=
    instSubsingletonIsCompact (D := idlDCPO hpe B) I
  equivOfSubsingleton
    (fun hI ↦
      truncMap (fun ⟨x, hxI, hIx⟩ ↦
        ⟨x, UEq.mk (Ideal.ext hpe hIx (principalIdeal_le_of_mem hxI))⟩)
        (ideals_wayBelow_iff hpe I I hI))
    (fun h ↦
      truncRecSubsingleton h fun ⟨x, hx⟩ ↦
        hx.eq.symm ▸ principalIdeal_isCompact_of_refl hpe hrefl x)

/-- When `B.rel` is reflexive, `idlBasis hpe B` is a compact basis for `idlDCPO hpe B`. -/
@[expose, constructive_zf]
def idlCompactBasis_of_refl (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}}
    (hrefl : ∀ x : B.carrier, B.rel x x) : CompactBasis (idlDCPO hpe B) where
  toBasis := idlBasis hpe B
  compact x := principalIdeal_isCompact_of_refl hpe hrefl x

/-- The carrier of `idlCompactBasis_of_refl` is `B.carrier`. -/
@[simp, constructive_zf]
theorem idlCompactBasis_of_refl_carrier (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}}
    (hrefl : ∀ x : B.carrier, B.rel x x) :
    (idlCompactBasis_of_refl hpe hrefl).toBasis.carrier = B.carrier := by
  rfl

/-- The basis map of `idlCompactBasis_of_refl` is `principalIdeal B`. -/
@[constructive_zf]
theorem idlCompactBasis_of_refl_fn (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}}
    (hrefl : ∀ x : B.carrier, B.rel x x) :
    (idlCompactBasis_of_refl hpe hrefl).toBasis.fn = principalIdeal B := by
  rfl

/-- When `B.rel` is reflexive, `idlDCPO hpe B` is an algebraic `V`-dcpo. -/
@[constructive_zf]
def idl_is_algebraic_of_refl (hpe : TypePropExt.{v}) {B : AbstractBasis.{v}}
    (hrefl : ∀ x : B.carrier, B.rel x x) : IsAlgebraicDcpo (idlDCPO hpe B) :=
  ⟨Trunc.mk (idlCompactBasis_of_refl hpe hrefl)⟩

/-! ### Free `V`-dcpo on a small preorder and on a small poset -/

/-- Monotonicity of a function from a small preorder to a poset. -/
structure IsPreorderMonotone {P : SmallPreorder.{v}} {Q : Poset.{u, t}}
    (f : P.carrier → Q.carrier) : Type (max v t) where
  /-- Order preservation. -/
  mono : ∀ {x y : P.carrier}, P.le x y → Q.le (f x) (f y)

/-- Monotonicity from a small preorder is proposition-valued. -/
instance instSubsingletonIsPreorderMonotone {P : SmallPreorder.{v}} {Q : Poset.{u, t}}
    (f : P.carrier → Q.carrier) : Subsingleton (IsPreorderMonotone f) :=
  ⟨fun ⟨m₁⟩ ⟨m₂⟩ ↦ congrArg IsPreorderMonotone.mk
    (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Subsingleton.elim (m₁ h) (m₂ h))⟩

/-- For any ideal `I` of a small preorder `P` and monotone `f : P → D`, the image family
`TotalType I.subset → D` is directed. -/
@[constructive_zf]
def isDirected_idealImage {P : SmallPreorder.{v}} {D : DCPO.{v, u, t}}
    {f : P.carrier → D.carrier} (hf : IsPreorderMonotone (P := P) (Q := D.toPoset) f)
    (I : Ideal (preorderToAbstractBasis P)) :
    IsDirected (P := D.toPoset) (fun p : Powerset.TotalType I.subset ↦ f p.val) where
  inhabited := I.isIdeal.directed.inhabited
  dir p₁ p₂ :=
    truncMap (fun ⟨z, hzI, h₁z, h₂z⟩ ↦ ⟨⟨z, hzI⟩, hf.mono h₁z, hf.mono h₂z⟩)
      (I.isIdeal.directed.dir p₁.mem p₂.mem)

/-- Underlying function of the free continuous extension `Idl(P, ≤) → D` of a monotone map from a
small preorder `P`. -/
@[constructive_zf]
def idlFreeExtPreorderFun {P : SmallPreorder.{v}} {D : DCPO.{v, u, t}}
    (f : P.carrier → D.carrier) (hf : IsPreorderMonotone (P := P) (Q := D.toPoset) f)
    (I : Ideal (preorderToAbstractBasis P)) : D.carrier :=
  D.sup (fun p : Powerset.TotalType I.subset ↦ f p.val) (isDirected_idealImage hf I)

/-- Monotonicity of `idlFreeExtPreorderFun`. -/
@[constructive_zf]
def idlFreeExtPreorderFun_mono (hpe : TypePropExt.{v}) {P : SmallPreorder.{v}}
    {D : DCPO.{v, u, t}} (f : P.carrier → D.carrier)
    (hf : IsPreorderMonotone (P := P) (Q := D.toPoset) f) :
    IsMonotone (P := (idlDCPO hpe (preorderToAbstractBasis P)).toPoset) (Q := D.toPoset)
      (idlFreeExtPreorderFun f hf) where
  mono {I J} hIJ :=
    D.sup_le _ (isDirected_idealImage hf I) fun p ↦
      D.le_sup (fun q : Powerset.TotalType J.subset ↦ f q.val) (isDirected_idealImage hf J)
        ⟨p.val, hIJ.imp p.val p.mem⟩

/-- The free continuous extension `Idl(P, ≤) → D` of a monotone map `f : P → D` on a small
preorder `P`. -/
@[constructive_zf]
def idlFreeExtPreorder (hpe : TypePropExt.{v}) {P : SmallPreorder.{v}} {D : DCPO.{v, u, t}}
    (f : P.carrier → D.carrier) (hf : IsPreorderMonotone (P := P) (Q := D.toPoset) f) :
    ContinuousHom (idlDCPO hpe (preorderToAbstractBasis P)) D where
  toFun := idlFreeExtPreorderFun f hf
  continuous :=
    isContinuous_of_monotone (idlFreeExtPreorderFun_mono hpe f hf) fun α hα ↦
      D.sup_le _ (isDirected_idealImage hf ((idlDCPO hpe (preorderToAbstractBasis P)).sup α hα))
        fun p ↦
          truncRecSubsingleton p.mem fun ⟨a, hpa⟩ ↦
            D.le_trans
              (D.le_sup (fun q : Powerset.TotalType (α a).subset ↦ f q.val)
                (isDirected_idealImage hf (α a)) ⟨p.val, hpa⟩)
              (D.le_sup (idlFreeExtPreorderFun f hf ∘ α)
                ((idlFreeExtPreorderFun_mono hpe f hf).preservesDirected hα) a)

/-- Evaluation of `idlFreeExtPreorder` on an ideal `I` is the directed supremum of `f` over `I`.
-/
@[constructive_zf]
theorem idlFreeExtPreorder_apply (hpe : TypePropExt.{v}) {P : SmallPreorder.{v}}
    {D : DCPO.{v, u, t}} (f : P.carrier → D.carrier)
    (hf : IsPreorderMonotone (P := P) (Q := D.toPoset) f)
    (I : Ideal (preorderToAbstractBasis P)) :
    (idlFreeExtPreorder hpe f hf).toFun I =
      D.sup (fun p : Powerset.TotalType I.subset ↦ f p.val) (isDirected_idealImage hf I) := by
  rfl

/-- `idlFreeExtPreorder` restricts along `principalIdeal` to the original monotone map `f`. -/
@[constructive_zf]
theorem idlFreeExtPreorder_principal (hpe : TypePropExt.{v}) {P : SmallPreorder.{v}}
    {D : DCPO.{v, u, t}} (f : P.carrier → D.carrier)
    (hf : IsPreorderMonotone (P := P) (Q := D.toPoset) f) (x : P.carrier) :
    (idlFreeExtPreorder hpe f hf).toFun
      (principalIdeal (preorderToAbstractBasis P) x) = f x :=
  D.le_antisymm
    (D.sup_le _ _ fun p ↦ hf.mono p.mem)
    (D.le_sup
      (fun p : Powerset.TotalType (principalIdeal (preorderToAbstractBasis P) x).subset ↦ f p.val)
      (isDirected_idealImage hf (principalIdeal (preorderToAbstractBasis P) x))
      ⟨x, P.le_refl x⟩)

/-- Uniqueness of the continuous extension from `Idl(P, ≤)` to `D`. -/
@[constructive_zf]
theorem idlFreeExtPreorder_unique (hpe : TypePropExt.{v}) {P : SmallPreorder.{v}}
    {D : DCPO.{v, u, t}} (f : P.carrier → D.carrier)
    (hf : IsPreorderMonotone (P := P) (Q := D.toPoset) f)
    (g : ContinuousHom (idlDCPO hpe (preorderToAbstractBasis P)) D)
    (hg : ∀ x : P.carrier, g.toFun (principalIdeal (preorderToAbstractBasis P) x) = f x) :
    g = idlFreeExtPreorder hpe f hf := by
  apply ContinuousHom.ext
  intro I
  have hI := ideal_as_sup_of_principal_ideals hpe I
  have hmap := g.continuous.map_sup
    (fun p : Powerset.TotalType I.subset ↦ principalIdeal (preorderToAbstractBasis P) p.val)
    (isDirected_principalIdealFamily hpe I)
  calc
    g.toFun I
      = g.toFun ((idlDCPO hpe (preorderToAbstractBasis P)).sup
          (fun p : Powerset.TotalType I.subset ↦ principalIdeal (preorderToAbstractBasis P) p.val)
          (isDirected_principalIdealFamily hpe I)) := congrArg g.toFun hI
    _ = D.sup (g.toFun ∘ fun p : Powerset.TotalType I.subset ↦
          principalIdeal (preorderToAbstractBasis P) p.val)
          (continuous_preserves_directed g.continuous
            (isDirected_principalIdealFamily hpe I)) := hmap
    _ = D.sup (fun p : Powerset.TotalType I.subset ↦ f p.val) (isDirected_idealImage hf I) :=
          D.sup_congr _ _ (fun p ↦ hg p.val)
    _ = (idlFreeExtPreorder hpe f hf).toFun I := rfl

/-- Universal property of the ideal completion as the free `V`-dcpo on a small preorder `P`. -/
@[constructive_zf]
theorem free_dcpo_on_preorder (hpe : TypePropExt.{v}) {P : SmallPreorder.{v}}
    {D : DCPO.{v, u, t}} (f : P.carrier → D.carrier)
    (hf : IsPreorderMonotone (P := P) (Q := D.toPoset) f) :
    ∃! g : ContinuousHom (idlDCPO hpe (preorderToAbstractBasis P)) D,
      ∀ x : P.carrier, g.toFun (principalIdeal (preorderToAbstractBasis P) x) = f x :=
  ⟨idlFreeExtPreorder hpe f hf,
   fun x ↦ idlFreeExtPreorder_principal hpe f hf x,
   fun g hg ↦ idlFreeExtPreorder_unique hpe f hf g hg⟩

/-- The free continuous extension `Idl(P, ≤) → D` of a monotone map `f : P → D` on a small poset
`P`. -/
@[constructive_zf]
def idlFreeExt (hpe : TypePropExt.{v}) {P : Poset.{v, v}} {D : DCPO.{v, u, t}}
    (f : P.carrier → D.carrier) (hf : IsMonotone (P := P) (Q := D.toPoset) f) :
    ContinuousHom (idlDCPO hpe (posetToAbstractBasis P)) D :=
  idlFreeExtPreorder hpe (P := P.toSmallPreorder) f ⟨fun h ↦ hf.mono h⟩

/-- `idlFreeExt` restricts along `principalIdeal` to the original monotone map `f`. -/
@[constructive_zf]
theorem idlFreeExt_principal (hpe : TypePropExt.{v}) {P : Poset.{v, v}} {D : DCPO.{v, u, t}}
    (f : P.carrier → D.carrier) (hf : IsMonotone (P := P) (Q := D.toPoset) f) (x : P.carrier) :
    (idlFreeExt hpe f hf).toFun (principalIdeal (posetToAbstractBasis P) x) = f x :=
  idlFreeExtPreorder_principal hpe (P := P.toSmallPreorder) f ⟨fun h ↦ hf.mono h⟩ x

/-- Universal property of the ideal completion as the free `V`-dcpo on a small poset `P`. -/
@[constructive_zf]
theorem free_dcpo_on_poset (hpe : TypePropExt.{v}) {P : Poset.{v, v}} {D : DCPO.{v, u, t}}
    (f : P.carrier → D.carrier) (hf : IsMonotone (P := P) (Q := D.toPoset) f) :
    ∃! g : ContinuousHom (idlDCPO hpe (posetToAbstractBasis P)) D,
      ∀ x : P.carrier, g.toFun (principalIdeal (posetToAbstractBasis P) x) = f x :=
  free_dcpo_on_preorder hpe (P := P.toSmallPreorder) f ⟨fun h ↦ hf.mono h⟩

/-! ### Continuous retracts of algebraic dcpos and local smallness -/

/-- The small preorder `(β.carrier, β.leSmall)` induced by restricting the order of `D` to a basis
`β`. -/
@[expose, constructive_zf]
def basisPreorder {D : DCPO.{v, u, t}} (β : Basis D) : SmallPreorder.{v} where
  carrier := β.carrier
  le := β.leSmall
  le_isProp := inferInstance
  le_refl b := (β.leSmall_equiv b b).symm (D.le_refl (β.fn b))
  le_trans {b₁ b₂ b₃} h₁₂ h₂₃ :=
    (β.leSmall_equiv b₁ b₃).symm
      (D.le_trans (β.leSmall_equiv b₁ b₂ h₁₂) (β.leSmall_equiv b₂ b₃ h₂₃))

/-- The abstract basis `(β.carrier, β.leSmall)` arising from the small preorder on a basis `β`. -/
@[expose, constructive_zf]
def basisOrderAbstractBasis {D : DCPO.{v, u, t}} (β : Basis D) : AbstractBasis.{v} :=
  preorderToAbstractBasis (basisPreorder β)

/-- The ideal completion `Idl(B, ⊑^B)` of the small preorder on a basis `β` is algebraic. -/
@[constructive_zf]
def basisOrderIdl_isAlgebraic (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}} (β : Basis D) :
    IsAlgebraicDcpo (idlDCPO hpe (basisOrderAbstractBasis β)) :=
  idl_is_algebraic_of_refl hpe (basisPreorder β).le_refl

/-- The small subset `↡x = { b : B | b ≪_ls x }` of basis elements way below `x` in a locally
small dcpo `D`. -/
@[expose] def ddarrowSubset {D : DCPO.{v, u, t}} (β : Basis D) (hls : IsLocallySmall D)
    (x : D.carrier) : Powerset.{v} β.carrier :=
  ⟨fun b ↦ UProp.mk' (wayBelow_small_of_locallySmall β hls x b).small⟩

/-- The subset `↡x` is an ideal of the basis preorder `(β.carrier, β.leSmall)`. -/
@[constructive_zf]
def ddarrowIdeal {D : DCPO.{v, u, t}} (β : Basis D) (hls : IsLocallySmall D) (x : D.carrier) :
    Ideal (basisOrderAbstractBasis β) where
  subset := ddarrowSubset β hls x
  isIdeal :=
    { directed :=
        { inhabited :=
            truncMap (fun ⟨b, hbx⟩ ↦
              ⟨b, (wayBelow_small_of_locallySmall β hls x b).equiv.symm hbx⟩)
              (nullary_interpolation β x)
          dir := fun {b₁ b₂} hb₁ hb₂ ↦
            truncMap (fun ⟨b, h₁b, h₂b, hbx⟩ ↦
              ⟨b, (wayBelow_small_of_locallySmall β hls x b).equiv.symm hbx,
                (β.leSmall_equiv b₁ b).symm h₁b.le,
                (β.leSmall_equiv b₂ b).symm h₂b.le⟩)
              (binary_interpolation β
                ((wayBelow_small_of_locallySmall β hls x b₁).equiv hb₁)
                ((wayBelow_small_of_locallySmall β hls x b₂).equiv hb₂)) }
      lowerSet :=
        ⟨fun {b₁ b₂} h₁₂ hb₂ ↦
          (wayBelow_small_of_locallySmall β hls x b₁).equiv.symm
            (WayBelow.le_wayBelow_le (β.leSmall_equiv b₁ b₂ h₁₂)
              ((wayBelow_small_of_locallySmall β hls x b₂).equiv hb₂) (D.le_refl x))⟩ }

/-- Monotonicity of `x ↦ ↡x`. -/
@[constructive_zf]
def ddarrowIdeal_mono (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}} (β : Basis D)
    (hls : IsLocallySmall D) :
    IsMonotone (P := D.toPoset) (Q := (idlDCPO hpe (basisOrderAbstractBasis β)).toPoset)
      (ddarrowIdeal β hls) where
  mono {x y} hxy :=
    ⟨fun b hbx ↦
      (wayBelow_small_of_locallySmall β hls y b).equiv.symm
        (order_implies_wayBelow_mono hxy (β.fn b)
          ((wayBelow_small_of_locallySmall β hls x b).equiv hbx))⟩

/-- The continuous section map `↡(-) : D → Idl(B, ⊑^B)` sending `x` to the ideal of basis elements
way below `x`. -/
@[constructive_zf]
def ddarrowHom (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}} (β : Basis D)
    (hls : IsLocallySmall D) :
    ContinuousHom D (idlDCPO hpe (basisOrderAbstractBasis β)) where
  toFun := ddarrowIdeal β hls
  continuous :=
    isContinuous_of_monotone (ddarrowIdeal_mono hpe β hls) fun α hα ↦
      ⟨fun b hb ↦
        truncRecSubsingleton
          (unary_interpolation β ((wayBelow_small_of_locallySmall β hls (D.sup α hα) b).equiv hb))
          fun ⟨_, hbb', hb'sup⟩ ↦
            truncMap (fun ⟨i, hi⟩ ↦
              ⟨i, (wayBelow_small_of_locallySmall β hls (α i) b).equiv.symm
                (WayBelow.le_wayBelow_le (D.le_refl (β.fn b)) hbb' hi)⟩)
              (hb'sup.below_dir α hα (D.le_refl (D.sup α hα)))⟩

/-- The continuous retraction map `r : Idl(B, ⊑^B) → D` induced by the universal property of the
ideal completion applied to `β.fn : (β.carrier, β.leSmall) → D`. -/
@[constructive_zf]
def basisIdlRetractHom (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}} (β : Basis D) :
    ContinuousHom (idlDCPO hpe (basisOrderAbstractBasis β)) D :=
  idlFreeExtPreorder hpe (P := basisPreorder β) β.fn ⟨fun h ↦ β.leSmall_equiv _ _ h⟩

/-- Equivalence identifying `Powerset.TotalType (ddarrowIdeal β hls x).subset` with the canonical
approximating family index type `canonicalApproxIdx β hls x`. -/
@[constructive_zf]
def ddarrowTotalTypeEquiv {D : DCPO.{v, u, t}} (β : Basis D) (hls : IsLocallySmall D)
    (x : D.carrier) :
    Powerset.TotalType (ddarrowIdeal β hls x).subset ≃ canonicalApproxIdx β hls x where
  toFun p := ⟨p.val, p.mem⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every locally small `V`-dcpo `D` with a basis `β` is a continuous retract of the algebraic
`V`-dcpo `Idl(B, ⊑^B)`. -/
@[constructive_zf]
def continuous_retract_of_algebraic (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}} (β : Basis D)
    (hls : IsLocallySmall D) :
    ContinuousRetract D (idlDCPO hpe (basisOrderAbstractBasis β)) where
  sect := ddarrowHom hpe β hls
  retract := basisIdlRetractHom hpe β
  retract_sect x :=
    D.sup_eq_of_isSup _
      ((canonical_approximating_family β hls x).isSup.reind (ddarrowTotalTypeEquiv β hls x))

/-- Conversely, if a `V`-dcpo `D` with basis `β` is a continuous retract of `Idl(B, ⊑^B)`, then
`D` must be locally small. -/
@[constructive_zf]
def locallySmall_of_retract_idl (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}} (β : Basis D)
    (ret : ContinuousRetract D (idlDCPO hpe (basisOrderAbstractBasis β))) :
    IsLocallySmall D :=
  continuousRetract_locallySmall ret (idlDCPO_isLocallySmall hpe (basisOrderAbstractBasis β))

end Papers.arxiv_2008_01422

end
