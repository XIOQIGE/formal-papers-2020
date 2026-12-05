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

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Basic Predicative Domain Theory: Posets, `V`-DCPOs, Powersets, and Exponentials

This module formalizes Section 4 (excluding Section 4.1 on lifting) of Tom de Jong and Martín
Hötzel Escardó, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2008.01422v4`):

- Universe-stratified posets `Poset.{u, t}` with proposition-valued orders in `Type t`.
- Directed families `IsDirected`, upper bounds `IsUpperBound`, suprema `IsSup`, and `V`-dcpos
  `DCPO.{v, u, t}` ($\mathcal{V}\text{-DCPO}_{\mathcal{U}, \mathcal{T}}$).
- Pointed dcpos `IsPointed`, locally small dcpos `IsLocallySmall` (including subsingleton-ness
  under `TypePropExt.{v}`), $\Omega_{\mathcal{V}}$-complete posets `IsOmegaComplete`, and
  $\mathcal{V}$-sup-lattices `IsSupLattice`.
- Scott continuous functions `IsContinuous` / `ContinuousHom`, monotonicity and directedness
  preservation, strictness `IsStrict`, and dcpo isomorphisms `ContinuousIso`.
- Subsingleton joins in pointed dcpos (`pointed_dcpo_subsingleton_sup` and
  `strict_continuous_preserves_subsingleton_sup`).
- Powersets as pointed `V`-dcpos (`powersetDCPO`) and exponential dcpos $E^D$ (`expDCPO`).
- The motivating constructive reversal showing that if `Bool` is a `V`-dcpo then weak excluded
  middle holds (`bool_dcpo_implies_wem`), and the unconditional concrete `U_0`-dcpo `propDCPO`
  providing an intended-domain non-vacuity witness without `TypePropExt`.

All theorems and lemmas in this module are proved constructively without `Classical.choice`
(`@[constructive_zf]`).

## Main declarations

* `Poset`, `IsDirected`, `IsUpperBound`, `IsSup`, `DCPO`: core predicative dcpo carriers.
* `IsPointed`, `IsLocallySmall`, `IsLocallySmall.subsingleton`, `IsOmegaComplete`, `IsSupLattice`.
* `IsMonotone`, `IsContinuous`, `ContinuousHom`, `IsStrict`, `ContinuousIso`.
* `continuous_implies_monotone`, `continuous_preserves_directed`.
* `pointed_dcpo_subsingleton_sup`, `strict_continuous_preserves_subsingleton_sup`.
* `powersetDCPO`, `powersetDCPO_isPointed`, `powersetDCPO_isLocallySmall`.
* `expDCPO`, `expDCPO_isPointed`, `expDCPO_isSupLattice`.
* `bool_dcpo_implies_wem`, `propDCPO`.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 4 (lines 479–613): `bool_dcpo_implies_wem`, `Poset`,
  `IsDirected`, `DCPO`, `IsPointed`, `IsLocallySmall`, `powersetDCPO`, `IsContinuous`,
  `continuous_implies_monotone` (Lemma 14),
  `continuous_preserves_directed`, `IsStrict`.
- Section 4.1 (Lemma 19, lines 670–688, 736–739):
  `pointed_dcpo_subsingleton_sup`, `strict_continuous_preserves_subsingleton_sup`,
  `IsOmegaComplete`.
- Section 4.2 (lines 822–859): `expDCPO`, `expDCPO_isPointed`.
-/

public section

namespace Papers.arxiv_2008_01422

universe u u' u'' v w t t' t''

/-! ### Posets, directed families, and suprema -/

/-- A poset `(carrier, le)` with carrier in `Type a` and proposition-valued order in `Type b`
(`arxiv.tex:521-532`). -/
structure Poset.{a, b} : Type (max (a + 1) (b + 1)) where
  /-- The underlying carrier type. -/
  carrier : Type a
  /-- The proposition-valued partial order relation. -/
  le : carrier → carrier → Type b
  /-- The order relation is proposition-valued (subsingleton). -/
  le_isProp : ∀ x y : carrier, Subsingleton (le x y)
  /-- Reflexivity of the order. -/
  le_refl : ∀ x : carrier, le x x
  /-- Antisymmetry of the order. -/
  le_antisymm : ∀ {x y : carrier}, le x y → le y x → x = y
  /-- Transitivity of the order. -/
  le_trans : ∀ {x y z : carrier}, le x y → le y z → le x z

/-- Order values in a `Poset` are subsingletons. -/
instance instSubsingletonPosetLe (P : Poset.{u, t}) (x y : P.carrier) :
    Subsingleton (P.le x y) :=
  P.le_isProp x y

/-- A family `α : I → P.carrier` is *directed* if `I` is inhabited (`Trunc I`) and any two
indices admit a truncated upper bound in `I` (`arxiv.tex:534-541`). -/
structure IsDirected {P : Poset.{u, t}} {I : Type v} (α : I → P.carrier) : Type (max v t) where
  /-- The index type is propositionally inhabited. -/
  inhabited : Trunc I
  /-- Every pair of indices has a common upper bound in the family. -/
  dir : ∀ i j : I, Trunc (Σ k : I, P.le (α i) (α k) × P.le (α j) (α k))

/-- Directedness of a family is a subsingleton. -/
instance instSubsingletonIsDirected {P : Poset.{u, t}} {I : Type v} (α : I → P.carrier) :
    Subsingleton (IsDirected α) :=
  ⟨fun ⟨h₁, d₁⟩ ⟨h₂, d₂⟩ ↦ by
    have hh : h₁ = h₂ := Subsingleton.elim h₁ h₂
    have hd : d₁ = d₂ := funext fun i ↦ funext fun j ↦ Subsingleton.elim (d₁ i j) (d₂ i j)
    cases hh; cases hd; rfl⟩

/-- `u` is an upper bound of the family `α : I → P.carrier`. -/
structure IsUpperBound {P : Poset.{u, t}} {I : Type v} (α : I → P.carrier) (u : P.carrier) :
    Type (max v t) where
  /-- Every element of the family lies below `u`. -/
  ub : ∀ i : I, P.le (α i) u

/-- Being an upper bound is a subsingleton. -/
instance instSubsingletonIsUpperBound {P : Poset.{u, t}} {I : Type v} (α : I → P.carrier)
    (u : P.carrier) : Subsingleton (IsUpperBound α u) :=
  ⟨fun ⟨f⟩ ⟨g⟩ ↦ congrArg IsUpperBound.mk (funext fun i ↦ Subsingleton.elim (f i) (g i))⟩

/-- `u` is the supremum (least upper bound) of the family `α : I → P.carrier`. -/
structure IsSup {P : Poset.{u, t}} {I : Type v} (α : I → P.carrier) (u : P.carrier) :
    Type (max u v t) where
  /-- `u` is an upper bound of `α`. -/
  isUB : IsUpperBound α u
  /-- `u` lies below every upper bound of `α`. -/
  least : ∀ v : P.carrier, IsUpperBound α v → P.le u v

/-- Being a supremum is a subsingleton. -/
instance instSubsingletonIsSup {P : Poset.{u, t}} {I : Type v} (α : I → P.carrier)
    (u : P.carrier) : Subsingleton (IsSup α u) :=
  ⟨fun ⟨u₁, l₁⟩ ⟨u₂, l₂⟩ ↦ by
    have hu : u₁ = u₂ := Subsingleton.elim u₁ u₂
    have hl : l₁ = l₂ := funext fun v ↦ funext fun hv ↦ Subsingleton.elim (l₁ v hv) (l₂ v hv)
    cases hu; cases hl; rfl⟩

/-- Suprema in a poset are unique. -/
@[constructive_zf]
theorem isSup_unique {P : Poset.{u, t}} {I : Type v} {α : I → P.carrier} {u₁ u₂ : P.carrier}
    (h₁ : IsSup α u₁) (h₂ : IsSup α u₂) : u₁ = u₂ :=
  P.le_antisymm (h₁.least u₂ h₂.isUB) (h₂.least u₁ h₁.isUB)

/-- Pointwise equal families have the same suprema. -/
def IsSup.congr {P : Poset.{u, t}} {I : Type v} {α β : I → P.carrier} {u : P.carrier}
    (hαβ : ∀ i : I, α i = β i) (h : IsSup α u) : IsSup β u where
  isUB := ⟨fun i ↦ hαβ i ▸ h.isUB.ub i⟩
  least v hv := h.least v ⟨fun i ↦ (hαβ i).symm ▸ hv.ub i⟩

/-- Reindexing a family along an equivalence preserves directedness. -/
def IsDirected.reind {P : Poset.{u, t}} {I : Type v} {J : Type w} {α : I → P.carrier}
    (e : J ≃ I) (h : IsDirected α) : IsDirected (α ∘ e) where
  inhabited := truncMap e.symm h.inhabited
  dir j₁ j₂ := truncMap (fun ⟨k, hk₁, hk₂⟩ ↦
    ⟨e.symm k, by
      change P.le (α (e j₁)) (α (e (e.symm k))) × P.le (α (e j₂)) (α (e (e.symm k)))
      rw [e.apply_symm_apply]
      exact ⟨hk₁, hk₂⟩⟩)
    (h.dir (e j₁) (e j₂))

/-- Reindexing a family along an equivalence preserves suprema. -/
def IsSup.reind {P : Poset.{u, t}} {I : Type v} {J : Type w} {α : I → P.carrier} {u : P.carrier}
    (e : J ≃ I) (h : IsSup α u) : IsSup (α ∘ e) u where
  isUB := ⟨fun j ↦ h.isUB.ub (e j)⟩
  least v hv := h.least v ⟨fun i ↦ (e.apply_symm_apply i) ▸ hv.ub (e.symm i)⟩

/-- Reindexing a family backwards along an equivalence preserves suprema. -/
def IsSup.ofReind {P : Poset.{u, t}} {I : Type v} {J : Type w} {α : I → P.carrier} {u : P.carrier}
    (e : J ≃ I) (h : IsSup (α ∘ e) u) : IsSup α u where
  isUB := ⟨fun i ↦ (e.apply_symm_apply i) ▸ h.isUB.ub (e.symm i)⟩
  least v hv := h.least v ⟨fun j ↦ hv.ub (e j)⟩

/-! ### `V`-directed complete posets (`V-DCPO_{U, T}`) -/

/-- A `c`-directed complete poset with carrier in `Type a` and order in `Type b`, denoted
$\mathcal{V}\text{-DCPO}_{\mathcal{U}, \mathcal{T}}$ (`arxiv.tex:542-555`). -/
structure DCPO.{c, a, b} : Type (max (c + 1) (a + 1) (b + 1)) extends Poset.{a, b} where
  /-- Chosen supremum of every `c`-indexed directed family. -/
  sup : ∀ {I : Type c} (α : I → carrier), IsDirected (P := toPoset) α → carrier
  /-- Specification that `sup α h` is the supremum of `α`. -/
  isSup_sup : ∀ {I : Type c} (α : I → carrier) (h : IsDirected (P := toPoset) α),
    IsSup (P := toPoset) α (sup α h)

/-- Every element of a directed family lies below its supremum. -/
def DCPO.le_sup (D : DCPO.{v, u, t}) {I : Type v} (α : I → D.carrier) (h : IsDirected α) (i : I) :
    D.le (α i) (D.sup α h) :=
  (D.isSup_sup α h).isUB.ub i

/-- The supremum of a directed family lies below any upper bound. -/
def DCPO.sup_le (D : DCPO.{v, u, t}) {I : Type v} (α : I → D.carrier) (h : IsDirected α)
    {u : D.carrier} (hu : ∀ i : I, D.le (α i) u) : D.le (D.sup α h) u :=
  (D.isSup_sup α h).least u ⟨hu⟩

/-- Equality characterization of `D.sup α h` from any `IsSup` witness. -/
@[constructive_zf]
theorem DCPO.sup_eq_of_isSup (D : DCPO.{v, u, t}) {I : Type v} {α : I → D.carrier}
    (h : IsDirected α) {u : D.carrier} (hu : IsSup α u) : D.sup α h = u :=
  isSup_unique (D.isSup_sup α h) hu

/-- Pointwise order of directed families implies order of their suprema. -/
def DCPO.sup_mono (D : DCPO.{v, u, t}) {I : Type v} {α β : I → D.carrier}
    (hα : IsDirected α) (hβ : IsDirected β) (h : ∀ i : I, D.le (α i) (β i)) :
    D.le (D.sup α hα) (D.sup β hβ) :=
  D.sup_le α hα fun i ↦ D.le_trans (h i) (D.le_sup β hβ i)

/-- Pointwise equal directed families have equal suprema. -/
@[constructive_zf]
theorem DCPO.sup_congr (D : DCPO.{v, u, t}) {I : Type v} {α β : I → D.carrier}
    (hα : IsDirected α) (hβ : IsDirected β) (h : ∀ i : I, α i = β i) :
    D.sup α hα = D.sup β hβ :=
  D.le_antisymm
    (D.sup_mono hα hβ fun i ↦ h i ▸ D.le_refl (α i))
    (D.sup_mono hβ hα fun i ↦ (h i).symm ▸ D.le_refl (β i))

/-- Reindexing a directed family along an equivalence preserves its supremum. -/
@[constructive_zf]
theorem DCPO.sup_reind (D : DCPO.{v, u, t}) {I J : Type v} (e : J ≃ I) {α : I → D.carrier}
    (h : IsDirected α) : D.sup (α ∘ e) (h.reind e) = D.sup α h :=
  D.sup_eq_of_isSup (h.reind e) ((D.isSup_sup α h).reind e)

/-- The constant family on any inhabited index type is directed. -/
def isDirected_const {P : Poset.{u, t}} {I : Type v} (i₀ : I) (x : P.carrier) :
    IsDirected (P := P) (fun _ : I ↦ x) where
  inhabited := Trunc.mk i₀
  dir _ _ := Trunc.mk ⟨i₀, P.le_refl x, P.le_refl x⟩

/-- The supremum of a constant family is its value. -/
@[constructive_zf]
theorem DCPO.sup_const (D : DCPO.{v, u, t}) {I : Type v} (i₀ : I) (x : D.carrier)
    (h : IsDirected (fun _ : I ↦ x)) : D.sup (fun _ : I ↦ x) h = x :=
  D.sup_eq_of_isSup h ⟨⟨fun _ ↦ D.le_refl x⟩, fun _ hv ↦ hv.ub i₀⟩

/-! ### Pointed dcpos, locally small dcpos, `Ω_V`-completeness, and `V`-sup-lattices -/

/-- A `V`-dcpo is *pointed* if it has a least element `bot` (`arxiv.tex:556-559`). -/
structure IsPointed (D : DCPO.{v, u, t}) : Type (max u t) where
  /-- The least element of `D`. -/
  bot : D.carrier
  /-- Every element lies above `bot`. -/
  bot_le : ∀ x : D.carrier, D.le bot x

/-- Having a least element is a subsingleton. -/
instance instSubsingletonIsPointed (D : DCPO.{v, u, t}) : Subsingleton (IsPointed D) :=
  ⟨fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ ↦ by
    have hb : b₁ = b₂ := D.le_antisymm (h₁ b₂) (h₂ b₁)
    cases hb
    have hh : h₁ = h₂ := funext fun x ↦ Subsingleton.elim (h₁ x) (h₂ x)
    cases hh
    rfl⟩

/-- A `V`-dcpo is *locally small* if its order relation has size `V` (`arxiv.tex:560-565`). -/
structure IsLocallySmall (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) where
  /-- Small representative of the order relation in universe `v`. -/
  leSmall : D.carrier → D.carrier → Type v
  /-- Equivalence between the small order and the dcpo order. -/
  leSmall_equiv : ∀ x y : D.carrier, leSmall x y ≃ D.le x y

/-- Small order values in a locally small dcpo are subsingletons. -/
instance instSubsingletonLeSmall {D : DCPO.{v, u, t}} (hD : IsLocallySmall D)
    (x y : D.carrier) : Subsingleton (hD.leSmall x y) :=
  subsingleton_of_equiv (hD.leSmall_equiv x y)

/-- Extract a `HasSize.{v}` witness from `IsLocallySmall`. -/
def IsLocallySmall.toHasSize {D : DCPO.{v, u, t}} (hD : IsLocallySmall D) (x y : D.carrier) :
    HasSize.{v} (D.le x y) :=
  ⟨hD.leSmall x y, hD.leSmall_equiv x y⟩

/-- Build `IsLocallySmall` from pointwise `HasSize.{v}` witnesses. -/
def IsLocallySmall.ofHasSize {D : DCPO.{v, u, t}}
    (h : ∀ x y : D.carrier, HasSize.{v} (D.le x y)) : IsLocallySmall D where
  leSmall x y := (h x y).small
  leSmall_equiv x y := (h x y).equiv

/-- Any `V`-dcpo whose order already lives in universe `v` is locally small. -/
def IsLocallySmall.ofSmallOrder (D : DCPO.{v, u, v}) : IsLocallySmall D where
  leSmall := D.le
  leSmall_equiv x y := Equiv.refl (D.le x y)

/-- Under propositional extensionality `TypePropExt.{v}`, being locally small is a subsingleton
(`arxiv.tex:1927`). -/
@[constructive_zf]
theorem IsLocallySmall.subsingleton (hpe : TypePropExt.{v}) (D : DCPO.{v, u, t}) :
    Subsingleton (IsLocallySmall D) := by
  refine ⟨fun ⟨r₁, e₁⟩ ⟨r₂, e₂⟩ ↦ ?_⟩
  have hreq : r₁ = r₂ := funext fun x ↦ funext fun y ↦ by
    have h₁ : Subsingleton (r₁ x y) := subsingleton_of_equiv (e₁ x y)
    have h₂ : Subsingleton (r₂ x y) := subsingleton_of_equiv (e₂ x y)
    exact hpe.carrier_eq (fun a ↦ (e₂ x y).symm (e₁ x y a)) (fun b ↦ (e₁ x y).symm (e₂ x y b))
  cases hreq
  have heeq : e₁ = e₂ := funext fun x ↦ funext fun y ↦
    Equiv.ext fun a ↦ Subsingleton.elim (e₁ x y a) (e₂ x y a)
  cases heeq
  rfl

/-- A poset is *`Ω_v`-complete* if it has suprema for all families indexed by propositions in
universe `v` (`arxiv.tex:736-739`). -/
structure IsOmegaComplete.{c, a, b} (P : Poset.{a, b}) : Type (max (c + 1) a b) where
  /-- Supremum of a family indexed by a `c`-proposition. -/
  subSup : ∀ (Q : UProp.{c}), (Q.carrier → P.carrier) → P.carrier
  /-- Specification that `subSup Q α` is the supremum of `α`. -/
  isSup_subSup : ∀ (Q : UProp.{c}) (α : Q.carrier → P.carrier), IsSup α (subSup Q α)

/-- A `V`-dcpo is a *`V`-sup-lattice* if it has joins for all families indexed by types in
universe `v` (`arxiv.tex:1984`). -/
structure IsSupLattice (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) where
  /-- Arbitrary `v`-indexed join. -/
  join : ∀ {I : Type v}, (I → D.carrier) → D.carrier
  /-- Specification that `join α` is the supremum of `α`. -/
  isSup_join : ∀ {I : Type v} (α : I → D.carrier), IsSup α (join α)

/-- Every `V`-sup-lattice is pointed, with least element given by the empty join. -/
def IsSupLattice.toIsPointed {D : DCPO.{v, u, t}} (hL : IsSupLattice D) : IsPointed D where
  bot := hL.join (PEmpty.elim : PEmpty.{v + 1} → D.carrier)
  bot_le x := (hL.isSup_join (PEmpty.elim : PEmpty.{v + 1} → D.carrier)).least x
    ⟨fun e ↦ PEmpty.elim e⟩

/-! ### Monotone, Scott continuous, and strict functions -/

/-- Monotonicity of a function between posets. -/
structure IsMonotone {P : Poset.{u, t}} {Q : Poset.{u', t'}} (f : P.carrier → Q.carrier) :
    Type (max u t t') where
  /-- Order preservation. -/
  mono : ∀ {x y : P.carrier}, P.le x y → Q.le (f x) (f y)

/-- Monotonicity is a subsingleton. -/
instance instSubsingletonIsMonotone {P : Poset.{u, t}} {Q : Poset.{u', t'}}
    (f : P.carrier → Q.carrier) : Subsingleton (IsMonotone f) :=
  ⟨fun ⟨m₁⟩ ⟨m₂⟩ ↦ congrArg IsMonotone.mk
    (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Subsingleton.elim (m₁ h) (m₂ h))⟩

/-- A function `f : D → E` between `V`-dcpos is *(Scott) continuous* if it preserves all
`V`-indexed directed suprema (`arxiv.tex:582-587`). -/
structure IsContinuous {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} (f : D.carrier → E.carrier) :
    Type (max (v + 1) u t u' t') where
  /-- Preservation of directed suprema. -/
  preservesSup : ∀ {I : Type v} (α : I → D.carrier) (h : IsDirected α),
    IsSup (f ∘ α) (f (D.sup α h))

/-- Scott continuity is a subsingleton. -/
instance instSubsingletonIsContinuous {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (f : D.carrier → E.carrier) : Subsingleton (IsContinuous f) :=
  ⟨fun ⟨p₁⟩ ⟨p₂⟩ ↦ congrArg IsContinuous.mk
    (funext fun _ ↦ funext fun _ ↦ funext fun h ↦ Subsingleton.elim (p₁ _ h) (p₂ _ h))⟩

/-- Every Scott continuous function is monotone (`arxiv.tex:588-598`, Lemma 14). -/
def continuous_implies_monotone {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {f : D.carrier → E.carrier} (hf : IsContinuous f) : IsMonotone f where
  mono {x y} hxy := by
    let α : PUnit.{v + 1} ⊕ PUnit.{v + 1} → D.carrier :=
      fun s ↦ match s with | Sum.inl _ => x | Sum.inr _ => y
    have hdir : IsDirected α :=
      { inhabited := Trunc.mk (Sum.inl PUnit.unit)
        dir := fun i j ↦ Trunc.mk ⟨Sum.inr PUnit.unit,
          (match i with | Sum.inl _ => hxy | Sum.inr _ => D.le_refl y),
          (match j with | Sum.inl _ => hxy | Sum.inr _ => D.le_refl y)⟩ }
    have hsup : D.sup α hdir = y :=
      D.sup_eq_of_isSup hdir
        ⟨⟨fun s ↦ match s with | Sum.inl _ => hxy | Sum.inr _ => D.le_refl y⟩,
         fun u hu ↦ hu.ub (Sum.inr PUnit.unit)⟩
    have hfSup : IsSup (f ∘ α) (f y) := hsup ▸ hf.preservesSup α hdir
    exact hfSup.isUB.ub (Sum.inl PUnit.unit)

/-- Monotone functions preserve directedness of families in any index universe `w`. -/
def IsMonotone.preservesDirected {P : Poset.{u, t}} {Q : Poset.{u', t'}}
    {f : P.carrier → Q.carrier} (hf : IsMonotone f) {I : Type w} {α : I → P.carrier}
    (h : IsDirected α) : IsDirected (f ∘ α) where
  inhabited := h.inhabited
  dir i j := truncMap (fun ⟨k, hk₁, hk₂⟩ ↦ ⟨k, hf.mono hk₁, hf.mono hk₂⟩) (h.dir i j)

/-- Scott continuous functions preserve directed families (`arxiv.tex:600-607`). -/
def continuous_preserves_directed {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {f : D.carrier → E.carrier} (hf : IsContinuous f) {I : Type w} {α : I → D.carrier}
    (h : IsDirected α) : IsDirected (f ∘ α) :=
  (continuous_implies_monotone hf).preservesDirected h

/-- Continuous functions commute with `DCPO.sup`. -/
@[constructive_zf]
theorem IsContinuous.map_sup {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {f : D.carrier → E.carrier} (hf : IsContinuous f) {I : Type v} (α : I → D.carrier)
    (h : IsDirected α) :
    f (D.sup α h) = E.sup (f ∘ α) (continuous_preserves_directed hf h) :=
  (E.sup_eq_of_isSup (continuous_preserves_directed hf h) (hf.preservesSup α h)).symm

/-- Criterion for Scott continuity from monotonicity and the upper-bound inequality on directed
suprema. -/
def isContinuous_of_monotone {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {f : D.carrier → E.carrier} (hm : IsMonotone f)
    (hsup : ∀ {I : Type v} (α : I → D.carrier) (h : IsDirected α),
      E.le (f (D.sup α h)) (E.sup (f ∘ α) (hm.preservesDirected h))) :
    IsContinuous f where
  preservesSup α h :=
    { isUB := ⟨fun i ↦ hm.mono (D.le_sup α h i)⟩
      least := fun _ hu ↦
        E.le_trans (hsup α h) (E.sup_le (f ∘ α) (hm.preservesDirected h) hu.ub) }

/-- A bundled Scott continuous map between `V`-dcpos. -/
structure ContinuousHom (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    Type (max (v + 1) u t u' t') where
  /-- The underlying function. -/
  toFun : D.carrier → E.carrier
  /-- Proof of Scott continuity. -/
  continuous : IsContinuous toFun

/-- Extensionality for bundled continuous maps. -/
@[ext, constructive_zf]
theorem ContinuousHom.ext {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {f g : ContinuousHom D E} (h : ∀ x : D.carrier, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk f hf =>
  cases g with | mk g hg =>
  have hfg : f = g := funext h
  cases hfg
  exact congrArg (ContinuousHom.mk f) (Subsingleton.elim hf hg)

/-- Monotonicity of a bundled continuous map. -/
def ContinuousHom.mono {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} (f : ContinuousHom D E) :
    IsMonotone f.toFun :=
  continuous_implies_monotone f.continuous

/-- The identity continuous map. -/
def ContinuousHom.id (D : DCPO.{v, u, t}) : ContinuousHom D D where
  toFun x := x
  continuous := ⟨fun α h ↦ D.isSup_sup α h⟩

@[simp, constructive_zf]
theorem ContinuousHom.id_apply (D : DCPO.{v, u, t}) (x : D.carrier) :
    (ContinuousHom.id D).toFun x = x := by
  rfl

/-- Composition of continuous maps across arbitrary universes. -/
def ContinuousHom.comp {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {F : DCPO.{v, u'', t''}}
    (g : ContinuousHom E F) (f : ContinuousHom D E) : ContinuousHom D F where
  toFun x := g.toFun (f.toFun x)
  continuous := ⟨fun α h ↦ by
    have h1 := f.continuous.map_sup α h
    have h2 := g.continuous.preservesSup (f.toFun ∘ α)
      (continuous_preserves_directed f.continuous h)
    exact h1.symm ▸ h2⟩

@[simp, constructive_zf]
theorem ContinuousHom.comp_apply {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {F : DCPO.{v, u'', t''}} (g : ContinuousHom E F) (f : ContinuousHom D E) (x : D.carrier) :
    (g.comp f).toFun x = g.toFun (f.toFun x) := by
  rfl

/-- Constant continuous map. -/
def ContinuousHom.const (D : DCPO.{v, u, t}) {E : DCPO.{v, u', t'}} (e : E.carrier) :
    ContinuousHom D E where
  toFun _ := e
  continuous := ⟨fun _ h ↦
    { isUB := ⟨fun _ ↦ E.le_refl e⟩
      least := fun _ hu ↦ truncRecSubsingleton h.inhabited fun i ↦ hu.ub i }⟩

@[simp, constructive_zf]
theorem ContinuousHom.const_apply (D : DCPO.{v, u, t}) {E : DCPO.{v, u', t'}}
    (e : E.carrier) (x : D.carrier) : (ContinuousHom.const D e).toFun x = e := by
  rfl

/-- A continuous map between pointed dcpos is *strict* if it preserves `bot`
(`arxiv.tex:609-613`). -/
def IsStrict {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (hD : IsPointed D) (hE : IsPointed E) (f : ContinuousHom D E) : Prop :=
  f.toFun hD.bot = hE.bot

/-- Definitional unfolding of `IsStrict`. -/
@[constructive_zf]
theorem isStrict_def {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (hD : IsPointed D) (hE : IsPointed E) (f : ContinuousHom D E) :
    IsStrict hD hE f = (f.toFun hD.bot = hE.bot) := by
  rfl

/-- Logical equivalence unfolding `IsStrict`. -/
@[simp, constructive_zf]
theorem isStrict_iff {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (hD : IsPointed D) (hE : IsPointed E) (f : ContinuousHom D E) :
    IsStrict hD hE f ↔ f.toFun hD.bot = hE.bot := by
  rfl

/-- An isomorphism of `V`-dcpos consists of inverse Scott continuous maps. -/
structure ContinuousIso (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    Type (max (v + 1) u t u' t') where
  /-- Forward continuous map. -/
  toHom : ContinuousHom D E
  /-- Inverse continuous map. -/
  invHom : ContinuousHom E D
  /-- Left inverse identity. -/
  left_inv : ∀ x : D.carrier, invHom.toFun (toHom.toFun x) = x
  /-- Right inverse identity. -/
  right_inv : ∀ y : E.carrier, toHom.toFun (invHom.toFun y) = y

/-! ### Subsingleton joins in pointed `V`-dcpos (`arxiv.tex:670-688`) -/

/-- Auxiliary directed family `1_v + P → D` mapping `inl ()` to `⊥` and `inr p` to `α p`. -/
@[expose] def subsingletonAugFamily {D : DCPO.{v, u, t}} (hD : IsPointed D) (Q : UProp.{v})
    (α : Q.carrier → D.carrier) : PUnit.{v + 1} ⊕ Q.carrier → D.carrier
  | Sum.inl _ => hD.bot
  | Sum.inr q => α q

/-- The augmented family `1_v + Q → D` is directed when `Q` is a proposition. -/
def isDirected_subsingletonAugFamily {D : DCPO.{v, u, t}} (hD : IsPointed D) (Q : UProp.{v})
    (α : Q.carrier → D.carrier) : IsDirected (subsingletonAugFamily hD Q α) where
  inhabited := Trunc.mk (Sum.inl PUnit.unit)
  dir i j :=
    match i, j with
    | Sum.inl _, Sum.inl _ => Trunc.mk ⟨Sum.inl PUnit.unit, D.le_refl _, D.le_refl _⟩
    | Sum.inl _, Sum.inr q => Trunc.mk ⟨Sum.inr q, hD.bot_le _, D.le_refl _⟩
    | Sum.inr q, Sum.inl _ => Trunc.mk ⟨Sum.inr q, D.le_refl _, hD.bot_le _⟩
    | Sum.inr q₁, Sum.inr q₂ =>
      Trunc.mk ⟨Sum.inr q₁, D.le_refl _,
        (Subsingleton.elim q₂ q₁) ▸ D.le_refl (α q₁)⟩

/-- Every pointed `V`-dcpo has suprema of families indexed by propositions in universe `v`, i.e.,
is `Ω_v`-complete (`arxiv.tex:670-688`, Lemma 19). -/
@[expose] def pointed_dcpo_subsingleton_sup {D : DCPO.{v, u, t}} (hD : IsPointed D) :
    IsOmegaComplete.{v} D.toPoset where
  subSup Q α := D.sup (subsingletonAugFamily hD Q α) (isDirected_subsingletonAugFamily hD Q α)
  isSup_subSup Q α :=
    { isUB := ⟨fun q ↦ D.le_sup (subsingletonAugFamily hD Q α)
        (isDirected_subsingletonAugFamily hD Q α) (Sum.inr q)⟩
      least := fun u hu ↦
        D.sup_le _ _ fun s ↦
          match s with
          | Sum.inl _ => hD.bot_le u
          | Sum.inr q => hu.ub q }

/-- Strict continuous functions preserve suprema of families indexed by propositions in universe
`v` (`arxiv.tex:675-688`, Lemma 19). -/
def strict_continuous_preserves_subsingleton_sup {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (hD : IsPointed D) (hE : IsPointed E) (f : ContinuousHom D E) (hf : IsStrict hD hE f)
    (Q : UProp.{v}) (α : Q.carrier → D.carrier) :
    IsSup (f.toFun ∘ α) (f.toFun ((pointed_dcpo_subsingleton_sup hD).subSup Q α)) where
  isUB := ⟨fun q ↦ f.mono.mono (((pointed_dcpo_subsingleton_sup hD).isSup_subSup Q α).isUB.ub q)⟩
  least u hu := by
    have haug := f.continuous.preservesSup (subsingletonAugFamily hD Q α)
      (isDirected_subsingletonAugFamily hD Q α)
    exact haug.least u ⟨fun s ↦
      match s with
      | Sum.inl _ => by
        change E.le (f.toFun hD.bot) u
        rw [hf]
        exact hE.bot_le u
      | Sum.inr q => hu.ub q⟩

/-! ### Powersets as pointed `V`-dcpos (`arxiv.tex:567-580`) -/

/-- The `v`-powerset of `X : Type u` as a `V`-dcpo under propositional extensionality
`TypePropExt.{v}` (`arxiv.tex:567-580`). -/
@[expose] def powersetDCPO (hpe : TypePropExt.{v}) (X : Type u) :
    DCPO.{v, max (v + 1) u, max u v} where
  carrier := Powerset.{v} X
  le := Powerset.subset
  le_isProp := inferInstance
  le_refl _ := ⟨fun _ h ↦ h⟩
  le_antisymm h₁ h₂ := Powerset.ext hpe h₁ h₂
  le_trans h₁ h₂ := ⟨fun x hx ↦ h₂.imp x (h₁.imp x hx)⟩
  sup α _ := ⟨fun x ↦ UProp.exists (fun i ↦ Powerset.mem x (α i))⟩
  isSup_sup _ _ :=
    { isUB := ⟨fun i ↦ ⟨fun _ hx ↦ Trunc.mk ⟨i, hx⟩⟩⟩
      least := fun _ hB ↦
        ⟨fun x hx ↦ truncRecSubsingleton hx fun ⟨i, hxi⟩ ↦ (hB.ub i).imp x hxi⟩ }

/-- `powersetDCPO` is pointed, with least element the empty `v`-subset. -/
@[expose] def powersetDCPO_isPointed (hpe : TypePropExt.{v}) (X : Type u) :
    IsPointed (powersetDCPO hpe X) where
  bot := ⟨fun _ ↦ UProp.false⟩
  bot_le _ := ⟨fun _ e ↦ PEmpty.elim e⟩

/-- `powersetDCPO` is in fact a `V`-sup-lattice. -/
@[expose] def powersetDCPO_isSupLattice (hpe : TypePropExt.{v}) (X : Type u) :
    IsSupLattice (powersetDCPO hpe X) where
  join α := ⟨fun x ↦ UProp.exists (fun i ↦ Powerset.mem x (α i))⟩
  isSup_join _ :=
    { isUB := ⟨fun i ↦ ⟨fun _ hx ↦ Trunc.mk ⟨i, hx⟩⟩⟩
      least := fun (B : Powerset.{v} X) hB ↦
        ⟨fun x hx ↦ truncRecSubsingleton (β := Powerset.mem x B) hx
          fun ⟨i, hxi⟩ ↦ (hB.ub i).imp x hxi⟩ }

/-- When `v = u`, the powerset dcpo $\mathcal{P}_{\mathcal{U}}(X)$ is locally small
(`arxiv.tex:578-579`). -/
def powersetDCPO_isLocallySmall (hpe : TypePropExt.{u}) (X : Type u) :
    IsLocallySmall (powersetDCPO hpe X) :=
  IsLocallySmall.ofSmallOrder (powersetDCPO hpe X)

/-! ### Exponentials of `V`-dcpos (`arxiv.tex:822-859`) -/

/-- Pointwise order on continuous functions `ContinuousHom D E`. -/
structure ExpLe {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (f g : ContinuousHom D E) : Type (max u t') where
  /-- Pointwise inequality in `E`. -/
  le_at : ∀ x : D.carrier, E.le (f.toFun x) (g.toFun x)

/-- Pointwise order on continuous functions is a subsingleton. -/
instance instSubsingletonExpLe {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (f g : ContinuousHom D E) : Subsingleton (ExpLe f g) :=
  ⟨fun ⟨h₁⟩ ⟨h₂⟩ ↦ congrArg ExpLe.mk (funext fun x ↦ Subsingleton.elim (h₁ x) (h₂ x))⟩

/-- Pointwise evaluation of a directed family of continuous functions is directed. -/
def isDirected_expEval {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {I : Type w}
    (α : I → ContinuousHom D E) (h : IsDirected (P :=
      { carrier := ContinuousHom D E
        le := ExpLe
        le_isProp := inferInstance
        le_refl := fun f ↦ ⟨fun x ↦ E.le_refl (f.toFun x)⟩
        le_antisymm := fun h₁ h₂ ↦ ContinuousHom.ext fun x ↦ E.le_antisymm (h₁.le_at x) (h₂.le_at x)
        le_trans := fun h₁ h₂ ↦ ⟨fun x ↦ E.le_trans (h₁.le_at x) (h₂.le_at x)⟩ }) α)
    (x : D.carrier) : IsDirected (fun i : I ↦ (α i).toFun x) where
  inhabited := h.inhabited
  dir i j := truncMap (fun ⟨k, hk₁, hk₂⟩ ↦ ⟨k, hk₁.le_at x, hk₂.le_at x⟩) (h.dir i j)

/-- The exponential `V`-dcpo $E^D$ of continuous functions from `D` to `E` (`arxiv.tex:823-846`). -/
@[expose] def expDCPO (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    DCPO.{v, max (v + 1) u t u' t', max u t'} where
  carrier := ContinuousHom D E
  le := ExpLe
  le_isProp := inferInstance
  le_refl f := ⟨fun x ↦ E.le_refl (f.toFun x)⟩
  le_antisymm h₁ h₂ := ContinuousHom.ext fun x ↦ E.le_antisymm (h₁.le_at x) (h₂.le_at x)
  le_trans h₁ h₂ := ⟨fun x ↦ E.le_trans (h₁.le_at x) (h₂.le_at x)⟩
  sup α h :=
    { toFun := fun x ↦ E.sup (fun i ↦ (α i).toFun x) (isDirected_expEval α h x)
      continuous :=
        { preservesSup := fun β hβ ↦
            { isUB := ⟨fun j ↦
                E.sup_mono (isDirected_expEval α h (β j))
                  (isDirected_expEval α h (D.sup β hβ))
                  (fun i ↦ (α i).mono.mono (D.le_sup β hβ j))⟩
              least := fun u hu ↦
                E.sup_le _ _ fun i ↦
                  ((α i).continuous.preservesSup β hβ).least u
                    ⟨fun j ↦ E.le_trans
                      (E.le_sup (fun k ↦ (α k).toFun (β j)) (isDirected_expEval α h (β j)) i)
                      (hu.ub j)⟩ } } }
  isSup_sup α h :=
    { isUB := ⟨fun i ↦ ⟨fun x ↦ E.le_sup _ (isDirected_expEval α h x) i⟩⟩
      least := fun _ hg ↦ ⟨fun x ↦ E.sup_le _ _ fun i ↦ (hg.ub i).le_at x⟩ }

@[simp, constructive_zf]
theorem expDCPO_sup_apply {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {I : Type v}
    (α : I → (expDCPO D E).carrier) (h : IsDirected (P := (expDCPO D E).toPoset) α)
    (x : D.carrier) :
    ((expDCPO D E).sup α h).toFun x =
      E.sup (fun i ↦ (α i).toFun x) (isDirected_expEval α h x) := by
  rfl

/-- If `E` is pointed, then $E^D$ is pointed (`arxiv.tex:843-845`). -/
@[expose] def expDCPO_isPointed (D : DCPO.{v, u, t}) {E : DCPO.{v, u', t'}} (hE : IsPointed E) :
    IsPointed (expDCPO D E) where
  bot := ContinuousHom.const D hE.bot
  bot_le f := ⟨fun x ↦ (ContinuousHom.const_apply D hE.bot x).symm ▸ hE.bot_le (f.toFun x)⟩

/-- If `E` is a `V`-sup-lattice, then $E^D$ is a `V`-sup-lattice (`arxiv.tex:1985-1986`). -/
@[expose] def expDCPO_isSupLattice (D : DCPO.{v, u, t}) {E : DCPO.{v, u', t'}}
    (hL : IsSupLattice E) : IsSupLattice (expDCPO D E) where
  join α :=
    { toFun := fun x ↦ hL.join (fun i ↦ (α i).toFun x)
      continuous :=
        { preservesSup := fun β hβ ↦
            { isUB := ⟨fun j ↦
                (hL.isSup_join (fun i ↦ (α i).toFun (β j))).least _
                  ⟨fun i ↦ E.le_trans ((α i).mono.mono (D.le_sup β hβ j))
                    ((hL.isSup_join (fun k ↦ (α k).toFun (D.sup β hβ))).isUB.ub i)⟩⟩
              least := fun u hu ↦
                (hL.isSup_join (fun k ↦ (α k).toFun (D.sup β hβ))).least u
                  ⟨fun i ↦ ((α i).continuous.preservesSup β hβ).least u
                    ⟨fun j ↦ E.le_trans
                      ((hL.isSup_join (fun k ↦ (α k).toFun (β j))).isUB.ub i) (hu.ub j)⟩⟩ } } }
  isSup_join α :=
    { isUB := ⟨fun i ↦ ⟨fun x ↦ (hL.isSup_join (fun j ↦ (α j).toFun x)).isUB.ub i⟩⟩
      least := fun g hg ↦
        ⟨fun x ↦ (hL.isSup_join (fun j ↦ (α j).toFun x)).least (g.toFun x)
          ⟨fun i ↦ (hg.ub i).le_at x⟩⟩ }

@[simp, constructive_zf]
theorem expDCPO_join_apply (D : DCPO.{v, u, t}) {E : DCPO.{v, u', t'}} (hL : IsSupLattice E)
    {I : Type v} (α : I → (expDCPO D E).carrier) (x : D.carrier) :
    ((expDCPO_isSupLattice D hL).join α).toFun x = hL.join (fun i ↦ (α i).toFun x) := by
  rfl

/-! ### Constructive reversal on `Bool` (`arxiv.tex:479-487`) and unconditional `propDCPO` -/

/-- Order on `Bool` with `false ≤ true` living in `Type 0`. -/
@[expose] def BoolLe : Bool → Bool → Type 0
  | false, false => PUnit
  | false, true => PUnit
  | true, false => PEmpty
  | true, true => PUnit

/-- `BoolLe` is a subsingleton. -/
instance instSubsingletonBoolLe (a b : Bool) : Subsingleton (BoolLe a b) := by
  cases a <;> cases b
  · exact inferInstanceAs (Subsingleton PUnit)
  · exact inferInstanceAs (Subsingleton PUnit)
  · exact inferInstanceAs (Subsingleton PEmpty)
  · exact inferInstanceAs (Subsingleton PUnit)

/-- The two-element poset `Bool` with `false ≤ true`. -/
@[expose] def boolPoset : Poset.{0, 0} where
  carrier := Bool
  le := BoolLe
  le_isProp := inferInstance
  le_refl a := by cases a <;> exact PUnit.unit
  le_antisymm {a b} h₁ h₂ := by
    cases a <;> cases b
    · rfl
    · exact PEmpty.elim h₂
    · exact PEmpty.elim h₁
    · rfl
  le_trans {a b c} h₁ h₂ := by
    cases a <;> cases b <;> cases c
    · exact PUnit.unit
    · exact PUnit.unit
    · exact PEmpty.elim h₂
    · exact PUnit.unit
    · exact PEmpty.elim h₁
    · exact PEmpty.elim h₁
    · exact PEmpty.elim h₂
    · exact PUnit.unit

/-- If the two-element poset `boolPoset` admits all `V`-indexed directed suprema, then weak
excluded middle holds for `UProp.{v}` (`arxiv.tex:479-487`). -/
@[constructive_zf]
theorem bool_dcpo_implies_wem
    (hsup : ∀ {I : Type v} (α : I → Bool),
      IsDirected (P := boolPoset) α → Σ u : Bool, IsSup (P := boolPoset) α u) :
    WeakExcludedMiddle.{v} := by
  rw [weakExcludedMiddle_iff]
  intro A
  let α : A.carrier ⊕ PUnit.{v + 1} → Bool := fun s ↦
    match s with | Sum.inl _ => true | Sum.inr _ => false
  have hdir : IsDirected (P := boolPoset) α :=
    { inhabited := Trunc.mk (Sum.inr PUnit.unit)
      dir := fun i j ↦
        match i, j with
        | Sum.inl a, Sum.inl _ => Trunc.mk ⟨Sum.inl a, PUnit.unit, PUnit.unit⟩
        | Sum.inl a, Sum.inr _ => Trunc.mk ⟨Sum.inl a, PUnit.unit, PUnit.unit⟩
        | Sum.inr _, Sum.inl a => Trunc.mk ⟨Sum.inl a, PUnit.unit, PUnit.unit⟩
        | Sum.inr _, Sum.inr _ => Trunc.mk ⟨Sum.inr PUnit.unit, PUnit.unit, PUnit.unit⟩ }
  obtain ⟨u, hu⟩ := hsup α hdir
  cases u with
  | false =>
    refine ⟨DecidableType.isTrue fun a ↦ ?_⟩
    exact PEmpty.elim (hu.isUB.ub (Sum.inl a))
  | true =>
    refine ⟨DecidableType.isFalse fun hna ↦ ?_⟩
    have hfalse : IsUpperBound (P := boolPoset) α false :=
      ⟨fun s ↦ match s with
        | Sum.inl a => PEmpty.elim (hna a)
        | Sum.inr _ => PUnit.unit⟩
    exact PEmpty.elim (hu.least false hfalse)

/-- Concrete unconditional `U_0`-dcpo in `DCPO.{0, 1, 1}` given by `ULift.{1} Prop` ordered by
implication. Uses only Lean's standard `propext` (zero `TypePropExt` and zero `Classical.choice`),
serving as a non-degenerate intended-domain witness. -/
@[expose] def propDCPO : DCPO.{0, 1, 1} where
  carrier := ULift.{1} Prop
  le p q := ULift.{1} (PLift (p.down → q.down))
  le_isProp _ _ := ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩
  le_refl _ := ⟨⟨id⟩⟩
  le_antisymm h₁ h₂ := by
    cases h₁ with | up h₁ =>
    cases h₂ with | up h₂ =>
    exact congrArg ULift.up (propext ⟨h₁.down, h₂.down⟩)
  le_trans h₁ h₂ := ⟨⟨fun hp ↦ h₂.down.down (h₁.down.down hp)⟩⟩
  sup α _ := ULift.up (∃ i, (α i).down)
  isSup_sup _ _ :=
    { isUB := ⟨fun i ↦ ⟨⟨fun h ↦ ⟨i, h⟩⟩⟩⟩
      least := fun _ hq ↦ ⟨⟨fun ⟨i, hi⟩ ↦ (hq.ub i).down.down hi⟩⟩ }

/-- `propDCPO` is pointed with least element `ULift.up False`. -/
@[expose] def propDCPO_isPointed : IsPointed propDCPO where
  bot := ULift.up False
  bot_le _ := ⟨⟨False.elim⟩⟩

/-- `propDCPO` is a `U_0`-sup-lattice. -/
@[expose] def propDCPO_isSupLattice : IsSupLattice propDCPO where
  join α := ULift.up (∃ i, (α i).down)
  isSup_join _ :=
    { isUB := ⟨fun i ↦ ⟨⟨fun h ↦ ⟨i, h⟩⟩⟩⟩
      least := fun _ hq ↦ ⟨⟨fun ⟨i, hi⟩ ↦ (hq.ub i).down.down hi⟩⟩ }

/-- `propDCPO` is locally small (`leSmall p q = PLift (p.down → q.down) : Type 0`). -/
@[expose] def propDCPO_isLocallySmall : IsLocallySmall propDCPO where
  leSmall p q := PLift (p.down → q.down)
  leSmall_equiv _ _ := Equiv.ulift.symm

/-- `propDCPO` is nontrivial (`⊥ ≠ ⊤`). -/
@[constructive_zf]
theorem propDCPO_nontrivial : (ULift.up True : propDCPO.carrier) ≠ propDCPO_isPointed.bot := by
  intro h
  have htf : True = False := congrArg ULift.down h
  exact htf ▸ trivial

end Papers.arxiv_2008_01422

end
