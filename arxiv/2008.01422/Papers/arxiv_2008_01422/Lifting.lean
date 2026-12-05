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

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Lifting Constructions and Freeness in Predicative Domain Theory

This module formalizes Section 4.1 (and the sup-lattice structure on $\mathcal{L}_{\mathcal{V}}(1)$
used in Section 6.4) of Tom de Jong and Martín Hötzel Escardó, *Domain Theory in Constructive and
Predicative Univalent Foundations* (`arXiv:2008.01422v4`):

- Partial elements `PartialElem.{v} X` and the lifting pointed `V`-dcpo `liftingDCPO`
  ($\mathcal{L}_{\mathcal{V}}(X)$), with directed suprema constructed via `truncLiftWeaklyConst`.
- The explicit predicative order characterization `LiftingOrderAlt` (`Type (max v u)`) and
  equivalence `lifting_order_alt`, exhibiting `liftingDCPO` as locally small when `X : Type v`
  (`liftingDCPO_isLocallySmall`) or more generally whenever equality on `X` has size `v`
  (`liftingDCPO_isLocallySmall_of_eqSmall`), together with the constructive converse and
  propositional-resizing obstruction (`liftingDCPO_locallySmall_implies_eqSmall`,
  `liftingDCPO_locallySmall_uprop_implies_propResizing`).
- Decomposition of partial elements as subsingleton suprema (`lifting_element_as_sup`) and the
  universal property that `liftingDCPO` is the free pointed `V`-dcpo on a type (`lifting_is_free`).
- The universal property that `liftingDCPO` is the free $\Omega_{\mathcal{V}}$-complete poset on a
  type (`PreservesOmegaSup`, `lifting_is_free_omegaComplete`).
- The pointed lifting `liftingDcpoDCPO` ($\mathcal{L}'_{\mathcal{V}}(D)$) of an arbitrary `V`-dcpo
  and its freeness as the free pointed `V`-dcpo on `D` (`liftingDcpo_is_free`).
- The `V`-sup-lattice structure and nontriviality of $\mathcal{L}_{\mathcal{V}}(1)$
  (`lifting_punit_isSupLattice`, `lifting_punit_nontrivial`).

All theorems and lemmas in this module are proved constructively without `Classical.choice`
(`@[constructive_zf]`, using only `propext` and `Quot.sound`).

## Main declarations

* `PartialElem`, `PartialElem.ext`, `PartialElem.le`, `liftingDCPO`, `liftingDCPO_isPointed`,
  `liftingEta`, `liftingEta_injective`.
* `LiftingOrderAlt`, `lifting_order_alt`, `liftingDCPO_isLocallySmall_of_eqSmall`,
  `liftingDCPO_isLocallySmall`, `liftingDCPO_locallySmall_implies_eqSmall`,
  `liftingDCPO_locallySmall_uprop_implies_propResizing`.
* `lifting_element_as_sup`, `liftingExt`, `liftingExt_isStrict`, `liftingExt_eta`,
  `lifting_is_free`.
* `PreservesOmegaSup`, `liftingOmegaExt`, `lifting_is_free_omegaComplete`.
* `LiftingDcpoLe`, `liftingDcpoDCPO`, `liftingDcpoDCPO_isPointed`, `liftingDcpoEta`,
  `liftingDcpoExt`, `liftingDcpo_is_free`.
* `lifting_punit_isSupLattice`, `lifting_punit_nontrivial`.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 4.1 (Construction 17, lines 614–651): `PartialElem`, `PartialElem.le`,
  `liftingDCPO`, `liftingDCPO_isPointed`, `liftingEta`.
- Section 4.1 (Lemma 18, lines 660–666) & Section 6.4 (lines 1913–1914):
  `LiftingOrderAlt`, `lifting_order_alt`, `liftingDCPO_isLocallySmall_of_eqSmall`,
  `liftingDCPO_isLocallySmall`, `liftingDCPO_locallySmall_implies_eqSmall`,
  `liftingDCPO_locallySmall_uprop_implies_propResizing`.
- Section 4.1 (Lemma 20, lines 690–694): `lifting_element_as_sup`.
- Section 4.1 (Theorem 21, lines 696–729): `liftingExt`, `liftingExt_isStrict`,
  `liftingExt_eta`, `lifting_is_free`.
- Section 4.1 (Theorem 23, lines 740–764): `PreservesOmegaSup`,
  `lifting_is_free_omegaComplete`.
- Section 4.1 (Theorem 25, lines 770–820): `LiftingDcpoLe`, `liftingDcpoDCPO`,
  `liftingDcpoDCPO_isPointed`, `liftingDcpoEta`, `liftingDcpo_is_free`.
- Section 6.4 (proof of Example 60, lines 1983–1984):
  `lifting_punit_isSupLattice`, `lifting_punit_nontrivial`.

## Formalization notes

In `arXiv:2008.01422v4`, `arxiv.tex:666` and `1913-1914`, the observation that
$\mathcal{L}_{\mathcal{V}}(X)$ is locally small omits the size hypothesis on $X$ (such as
$X : \mathcal{V}$, noted in line 654, or more generally that equality on $X$ has size
$\mathcal{V}$). `liftingDCPO_locallySmall_implies_eqSmall` and
`liftingDCPO_locallySmall_uprop_implies_propResizing` prove constructively that local smallness of
$\mathcal{L}_{\mathcal{V}}(X)$ requires equality on $X$ to have size $\mathcal{V}$ and, at
$X = \Omega_{\mathcal{T}}$, implies propositional resizing `PropResizing.{t, v}`.
-/

public section

namespace Papers.arxiv_2008_01422

universe u u' v w t t'

/-! ### Partial elements and the lifting `V`-dcpo -/

/-- A partial element of `X : Type b` with domain in `Ω_a`: a pair `(dom, val)` consisting of a
type-valued proposition `dom : UProp.{a}` and a value map `val : dom.carrier → X`. -/
structure PartialElem.{a, b} (X : Type b) : Type (max (a + 1) b) where
  /-- The domain of definition, a proposition in universe `a`. -/
  dom : UProp.{a}
  /-- The value map defined on `dom.carrier`. -/
  val : dom.carrier → X

/-- Equal partial elements take equal values on any inhabitants of their domains. -/
@[constructive_zf]
theorem PartialElem.val_eq_of_eq {X : Type u} {l m : PartialElem.{v} X} (h : l = m)
    (p : l.dom.carrier) (q : m.dom.carrier) : l.val p = m.val q := by
  cases h
  exact congrArg l.val (Subsingleton.elim p q)

/-- Extensionality for partial elements under propositional extensionality `TypePropExt.{v}`:
two partial elements are equal if their domains are logically equivalent and their values agree. -/
@[constructive_zf]
theorem PartialElem.ext (hpe : TypePropExt.{v}) {X : Type u} {l m : PartialElem.{v} X}
    (h1 : l.dom.carrier → m.dom.carrier) (h2 : m.dom.carrier → l.dom.carrier)
    (hval : ∀ p : l.dom.carrier, l.val p = m.val (h1 p)) : l = m := by
  cases l with | mk P φ =>
  cases m with | mk Q ψ =>
  dsimp only at h1 h2 hval
  have hPQ : P = Q := typePropExt_iff.mp hpe P Q h1 h2
  cases hPQ
  congr 1
  funext p
  rw [hval p]
  exact congrArg ψ (Subsingleton.elim (h1 p) p)

/-- Characterization of equality of partial elements under `TypePropExt.{v}`. -/
@[constructive_zf]
theorem PartialElem.ext_iff (hpe : TypePropExt.{v}) {X : Type u} {l m : PartialElem.{v} X} :
    l = m ↔
      ∃ (h1 : l.dom.carrier → m.dom.carrier) (_ : m.dom.carrier → l.dom.carrier),
        ∀ p : l.dom.carrier, l.val p = m.val (h1 p) := by
  constructor
  · intro h
    cases h
    exact ⟨id, id, fun _ ↦ rfl⟩
  · rintro ⟨h1, h2, hval⟩
    exact PartialElem.ext hpe h1 h2 hval

/-- The lifting order `l ⊑ m` on partial elements, defined as `l.dom.carrier → (l = m)` in
`Type (max (v + 1) u)`. -/
@[expose] def PartialElem.le {X : Type u} (l m : PartialElem.{v} X) : Type (max (v + 1) u) :=
  l.dom.carrier → UEq.{max (v + 1) u} l m

/-- Definitional unfolding of `PartialElem.le`. -/
@[constructive_zf]
theorem PartialElem.le_def {X : Type u} (l m : PartialElem.{v} X) :
    PartialElem.le l m = (l.dom.carrier → UEq.{max (v + 1) u} l m) := by
  rfl

/-- The lifting order `PartialElem.le l m` is a subsingleton. -/
instance instSubsingletonPartialElemLe {X : Type u} (l m : PartialElem.{v} X) :
    Subsingleton (PartialElem.le l m) :=
  ⟨fun f g ↦ funext fun p ↦ Subsingleton.elim (f p) (g p)⟩

/-- Poset structure on `PartialElem.{v} X` under `PartialElem.le`. -/
@[expose] def liftingPoset (hpe : TypePropExt.{v}) (X : Type u) :
    Poset.{max (v + 1) u, max (v + 1) u} where
  carrier := PartialElem.{v} X
  le := PartialElem.le
  le_isProp := inferInstance
  le_refl _ := fun _ ↦ UEq.mk rfl
  le_antisymm {l m} hlm hml := by
    let h1 : l.dom.carrier → m.dom.carrier :=
      fun p ↦ congrArg (fun z ↦ z.dom.carrier) (hlm p).eq ▸ p
    let h2 : m.dom.carrier → l.dom.carrier :=
      fun q ↦ congrArg (fun z ↦ z.dom.carrier) (hml q).eq ▸ q
    exact PartialElem.ext hpe h1 h2 fun p ↦ PartialElem.val_eq_of_eq (hlm p).eq p (h1 p)
  le_trans {l m n} hlm hmn := fun p ↦
    let h1 : l = m := (hlm p).eq
    let q : m.dom.carrier := congrArg (fun z ↦ z.dom.carrier) h1 ▸ p
    let h2 : m = n := (hmn q).eq
    UEq.mk (h1.trans h2)

/-- For a directed family of partial elements, the evaluation map on the total domain
`Σ i, (α i).dom.carrier` is weakly constant. -/
@[constructive_zf]
theorem liftingSup_weaklyConst (hpe : TypePropExt.{v}) {X : Type u} {I : Type v}
    (α : I → PartialElem.{v} X) (hdir : IsDirected (P := liftingPoset hpe X) α)
    (s₁ s₂ : Σ i : I, (α i).dom.carrier) : (α s₁.1).val s₁.2 = (α s₂.1).val s₂.2 := by
  rcases s₁ with ⟨i, qi⟩
  rcases s₂ with ⟨j, qj⟩
  exact trunc_ind_prop (P := fun _ ↦ (α i).val qi = (α j).val qj)
    (fun ⟨k, hik, hjk⟩ ↦
      have hij : α i = α j := (hik qi).eq.trans (hjk qj).eq.symm
      PartialElem.val_eq_of_eq hij qi qj)
    (hdir.dir i j)

/-- The lifting `V`-dcpo `ℒ_v(X)` of partial elements of `X : Type u`, with directed suprema
defined by factoring the weakly constant total value map through propositional truncation. -/
@[expose] def liftingDCPO (hpe : TypePropExt.{v}) (X : Type u) :
    DCPO.{v, max (v + 1) u, max (v + 1) u} where
  toPoset := liftingPoset hpe X
  sup α hdir :=
    ⟨UProp.exists (fun i ↦ (α i).dom.carrier),
      truncLiftWeaklyConst (fun s : Σ i, (α i).dom.carrier ↦ (α s.1).val s.2)
        (liftingSup_weaklyConst hpe α hdir)⟩
  isSup_sup α hdir := by
    let f : (Σ i, (α i).dom.carrier) → X := fun s ↦ (α s.1).val s.2
    let ψ : Trunc (Σ i, (α i).dom.carrier) → X :=
      truncLiftWeaklyConst f (liftingSup_weaklyConst hpe α hdir)
    let supVal : PartialElem.{v} X := ⟨UProp.exists (fun i ↦ (α i).dom.carrier), ψ⟩
    have hisUB : IsUpperBound (P := liftingPoset hpe X) α supVal :=
      ⟨fun i qi ↦ UEq.mk (PartialElem.ext hpe
        (fun q ↦ Trunc.mk ⟨i, q⟩)
        (fun _ ↦ qi)
        (fun q ↦ (truncLiftWeaklyConst_mk f (liftingSup_weaklyConst hpe α hdir) ⟨i, q⟩).symm))⟩
    refine ⟨hisUB, fun u hu t ↦ ?_⟩
    have : Subsingleton (UEq supVal u) := instSubsingletonUEq supVal u
    exact truncRecSubsingleton t fun ⟨i, qi⟩ ↦
      UEq.mk (((hisUB.ub i qi).eq).symm.trans (hu.ub i qi).eq)

/-- The lifting `V`-dcpo `ℒ_v(X)` is pointed, with least element `(⊥, PEmpty.elim)`. -/
@[expose] def liftingDCPO_isPointed (hpe : TypePropExt.{v}) (X : Type u) :
    IsPointed (liftingDCPO hpe X) where
  bot := ⟨UProp.false, PEmpty.elim⟩
  bot_le _ := fun e ↦ PEmpty.elim e

/-- The canonical embedding `η_X : X → ℒ_v(X)` sending `x` to `(⊤, fun _ ↦ x)`. -/
@[expose] def liftingEta {X : Type u} (x : X) : PartialElem.{v} X :=
  ⟨UProp.true, fun _ ↦ x⟩

/-- The domain of `liftingEta x` is `UProp.true`. -/
@[simp, constructive_zf]
theorem liftingEta_dom {X : Type u} (x : X) :
    (liftingEta x : PartialElem.{v} X).dom = UProp.true := by
  rfl

/-- The value of `liftingEta x` at any proof of its domain is `x`. -/
@[simp, constructive_zf]
theorem liftingEta_val {X : Type u} (x : X) (p : PUnit.{v + 1}) :
    (liftingEta x : PartialElem.{v} X).val p = x := by
  rfl

/-- The canonical embedding `liftingEta` is injective. -/
@[constructive_zf]
theorem liftingEta_injective {X : Type u} {x y : X}
    (h : (liftingEta x : PartialElem.{v} X) = liftingEta y) : x = y :=
  PartialElem.val_eq_of_eq h PUnit.unit PUnit.unit

/-! ### Explicit lifting order and local smallness -/

/-- Explicit predicative characterization of the lifting order on `PartialElem.{v} X`: a map
between domains along which the value functions agree in `UEq.{u}` (`Type (max v u)`). -/
structure LiftingOrderAlt {X : Type u} (l m : PartialElem.{v} X) : Type (max v u) where
  /-- Implication from the domain of `l` to the domain of `m`. -/
  map : l.dom.carrier → m.dom.carrier
  /-- Predicative universe-`u` agreement of values along `map`. -/
  eq : ∀ p : l.dom.carrier, UEq.{u} (l.val p) (m.val (map p))

/-- `LiftingOrderAlt l m` is a subsingleton. -/
instance instSubsingletonLiftingOrderAlt {X : Type u} (l m : PartialElem.{v} X) :
    Subsingleton (LiftingOrderAlt l m) :=
  ⟨fun ⟨f₁, e₁⟩ ⟨f₂, e₂⟩ ↦ by
    have hf : f₁ = f₂ := funext fun p ↦ Subsingleton.elim (f₁ p) (f₂ p)
    cases hf
    exact congrArg (LiftingOrderAlt.mk f₁) (funext fun p ↦ Subsingleton.elim (e₁ p) (e₂ p))⟩

/-- The lifting order `(liftingDCPO hpe X).le l m` is equivalent to `LiftingOrderAlt l m`. -/
def lifting_order_alt (hpe : TypePropExt.{v}) {X : Type u} (l m : PartialElem.{v} X) :
    (liftingDCPO hpe X).le l m ≃ LiftingOrderAlt l m :=
  @equivOfSubsingleton _ _ ((liftingDCPO hpe X).le_isProp l m) inferInstance
    (fun h ↦
      { map := fun p ↦ congrArg (fun z ↦ z.dom.carrier) (h p).eq ▸ p
        eq := fun p ↦ UEq.mk (PartialElem.val_eq_of_eq (h p).eq p _) })
    (fun ⟨f, hf⟩ p ↦ UEq.mk (PartialElem.ext hpe f (fun _ ↦ p) fun q ↦ (hf q).eq))

/-- The lifting `V`-dcpo `ℒ_v(X)` is locally small whenever equality on `X` has size `v`. -/
def liftingDCPO_isLocallySmall_of_eqSmall (hpe : TypePropExt.{v}) {X : Type u}
    (hX : ∀ x y : X, HasSize.{v} (UEq.{u} x y)) :
    IsLocallySmall (liftingDCPO hpe X) where
  leSmall l m := Σ f : l.dom.carrier → m.dom.carrier,
    ∀ p : l.dom.carrier, (hX (l.val p) (m.val (f p))).small
  leSmall_equiv l m :=
    have : Subsingleton (Σ f : l.dom.carrier → m.dom.carrier,
        ∀ p : l.dom.carrier, (hX (l.val p) (m.val (f p))).small) :=
      ⟨fun ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ ↦ by
        have hf : f₁ = f₂ := funext fun p ↦ Subsingleton.elim (f₁ p) (f₂ p)
        cases hf
        refine congrArg (Sigma.mk f₁) (funext fun p ↦ ?_)
        have : Subsingleton (hX (l.val p) (m.val (f₁ p))).small :=
          subsingleton_of_equiv (hX (l.val p) (m.val (f₁ p))).equiv
        exact Subsingleton.elim (g₁ p) (g₂ p)⟩
    have : Subsingleton ((liftingDCPO hpe X).le l m) := (liftingDCPO hpe X).le_isProp l m
    equivOfSubsingleton
      (fun ⟨f, g⟩ ↦ (lifting_order_alt hpe l m).symm
        ⟨f, fun p ↦ (hX (l.val p) (m.val (f p))).equiv (g p)⟩)
      (fun h ↦
        let alt := lifting_order_alt hpe l m h
        ⟨alt.map, fun p ↦ (hX (l.val p) (m.val (alt.map p))).equiv.symm (alt.eq p)⟩)

/-- For `X : Type v`, the lifting `V`-dcpo `ℒ_v(X)` is locally small via `LiftingOrderAlt`. -/
def liftingDCPO_isLocallySmall (hpe : TypePropExt.{v}) (X : Type v) :
    IsLocallySmall (liftingDCPO hpe X) where
  leSmall l m := LiftingOrderAlt l m
  leSmall_equiv l m := (lifting_order_alt hpe l m).symm

/-- The small order relation of `liftingDCPO_isLocallySmall` is `LiftingOrderAlt`. -/
@[simp, constructive_zf]
theorem liftingDCPO_isLocallySmall_leSmall (hpe : TypePropExt.{v}) (X : Type v)
    (l m : PartialElem.{v} X) :
    (liftingDCPO_isLocallySmall hpe X).leSmall l m = LiftingOrderAlt l m := by
  rfl

/-- Converse predicative requirement: if `ℒ_v(X)` is locally small, then equality `UEq.{u} x y`
on `X` has size `v` for all `x, y : X`. -/
@[constructive_zf]
def liftingDCPO_locallySmall_implies_eqSmall (hpe : TypePropExt.{v}) {X : Type u}
    (hls : IsLocallySmall (liftingDCPO hpe X)) (x y : X) :
    HasSize.{v} (UEq.{u} x y) where
  small := hls.leSmall (liftingEta x) (liftingEta y)
  equiv :=
    (hls.leSmall_equiv (liftingEta x) (liftingEta y)).trans <|
      (lifting_order_alt hpe (liftingEta x) (liftingEta y)).trans <|
        equivOfSubsingleton
          (fun alt ↦ alt.eq PUnit.unit)
          (fun heq ↦ ⟨fun _ ↦ PUnit.unit, fun _ ↦ heq⟩)

/-- Predicative obstruction: if `ℒ_v(Ω_t)` is locally small, then under `TypePropExt.{t}` every
proposition `P : UProp.{t}` has size `v`. -/
@[constructive_zf]
def liftingDCPO_locallySmall_uprop_hasSize (hpe_v : TypePropExt.{v}) (hpe_t : TypePropExt.{t})
    (hls : IsLocallySmall (liftingDCPO hpe_v UProp.{t})) (P : UProp.{t}) :
    HasSize.{v} P.carrier :=
  have hs := liftingDCPO_locallySmall_implies_eqSmall hpe_v hls P UProp.true
  have hpeq : UEq.{t + 1} P UProp.true ≃ P.carrier :=
    have : Subsingleton P.carrier := P.isProp
    equivOfSubsingleton
      (fun heq ↦ (congrArg UProp.carrier heq.eq).symm ▸ PUnit.unit)
      (fun p ↦ UEq.mk (typePropExt_iff.mp hpe_t P UProp.true (fun _ ↦ PUnit.unit) (fun _ ↦ p)))
  ⟨hs.small, hs.equiv.trans hpeq⟩

/-- Predicative obstruction: local smallness of `ℒ_v(Ω_t)` implies propositional resizing
`PropResizing.{t, v}` under `TypePropExt.{t}`. -/
@[constructive_zf]
theorem liftingDCPO_locallySmall_uprop_implies_propResizing (hpe_v : TypePropExt.{v})
    (hpe_t : TypePropExt.{t}) (hls : IsLocallySmall (liftingDCPO hpe_v UProp.{t})) :
    PropResizing.{t, v} := by
  rw [propResizing_def]
  exact fun P ↦ ⟨liftingDCPO_locallySmall_uprop_hasSize hpe_v hpe_t hls P⟩

/-! ### Partial elements as subsingleton suprema and freeness as a pointed `V`-dcpo -/

/-- Every partial element `l : PartialElem.{v} X` is the supremum of the proposition-indexed
family `fun p : l.dom.carrier ↦ liftingEta (l.val p)` in `liftingDCPO hpe X`. -/
def isSup_lifting_element_eta (hpe : TypePropExt.{v}) {X : Type u} (l : PartialElem.{v} X) :
    IsSup (P := (liftingDCPO hpe X).toPoset) (fun p : l.dom.carrier ↦ liftingEta (l.val p)) l where
  isUB := ⟨fun p ↦ (lifting_order_alt hpe _ l).symm ⟨fun _ ↦ p, fun _ ↦ UEq.mk rfl⟩⟩
  least u hu := (lifting_order_alt hpe l u).symm
    ⟨fun p ↦ (lifting_order_alt hpe _ u (hu.ub p)).map PUnit.unit,
     fun p ↦ (lifting_order_alt hpe _ u (hu.ub p)).eq PUnit.unit⟩

/-- Every partial element `l` equals the subsingleton supremum of `η (l.val p)` over
`p : l.dom.carrier`. -/
@[constructive_zf]
theorem lifting_element_as_sup (hpe : TypePropExt.{v}) {X : Type u} (l : PartialElem.{v} X) :
    l = (pointed_dcpo_subsingleton_sup (liftingDCPO_isPointed hpe X)).subSup l.dom
      (fun p ↦ liftingEta (l.val p)) :=
  isSup_unique (isSup_lifting_element_eta hpe l)
    ((pointed_dcpo_subsingleton_sup (liftingDCPO_isPointed hpe X)).isSup_subSup l.dom
      (fun p ↦ liftingEta (l.val p)))

/-- Underlying monotone extension of `f : X → D.carrier` to `PartialElem.{v} X` for a pointed
`V`-dcpo `D`. -/
def liftingExt_isMonotone (hpe : TypePropExt.{v}) {X : Type u} {D : DCPO.{v, u', t'}}
    (hD : IsPointed D) (f : X → D.carrier) :
    IsMonotone (P := (liftingDCPO hpe X).toPoset) (Q := D.toPoset)
      (fun l ↦ (pointed_dcpo_subsingleton_sup hD).subSup l.dom (fun p ↦ f (l.val p))) where
  mono {l m} h := by
    have halt : LiftingOrderAlt l m := lifting_order_alt hpe l m h
    refine ((pointed_dcpo_subsingleton_sup hD).isSup_subSup l.dom
      (fun p ↦ f (l.val p))).least _ ⟨fun p ↦ ?_⟩
    rw [(halt.eq p).eq]
    exact ((pointed_dcpo_subsingleton_sup hD).isSup_subSup m.dom
      (fun q ↦ f (m.val q))).isUB.ub (halt.map p)

/-- The canonical strict Scott continuous extension `f̄ : ℒ_v(X) → D` of `f : X → D.carrier`
into a pointed `V`-dcpo `D`, sending `(P, φ)` to `⋁_{p : P} f (φ p)`. -/
def liftingExt (hpe : TypePropExt.{v}) {X : Type u} {D : DCPO.{v, u', t'}}
    (hD : IsPointed D) (f : X → D.carrier) : ContinuousHom (liftingDCPO hpe X) D where
  toFun l := (pointed_dcpo_subsingleton_sup hD).subSup l.dom (fun p ↦ f (l.val p))
  continuous :=
    isContinuous_of_monotone (liftingExt_isMonotone hpe hD f) fun α hdir ↦ by
      let fbar : PartialElem.{v} X → D.carrier :=
        fun l ↦ (pointed_dcpo_subsingleton_sup hD).subSup l.dom (fun p ↦ f (l.val p))
      let s := (liftingDCPO hpe X).sup α hdir
      let U := D.sup (fbar ∘ α) ((liftingExt_isMonotone hpe hD f).preservesDirected hdir)
      refine ((pointed_dcpo_subsingleton_sup hD).isSup_subSup s.dom
        (fun q ↦ f (s.val q))).least U ⟨fun q ↦ ?_⟩
      exact truncRecSubsingleton (β := D.le (f (s.val q)) U) q fun ⟨i, qi⟩ ↦ by
        have hq : q = Trunc.mk ⟨i, qi⟩ := Subsingleton.elim q (Trunc.mk ⟨i, qi⟩)
        have hval : s.val q = (α i).val qi := by
          rw [hq]
          exact truncLiftWeaklyConst_mk (fun r : Σ j, (α j).dom.carrier ↦ (α r.1).val r.2)
            (liftingSup_weaklyConst hpe α hdir) ⟨i, qi⟩
        rw [hval]
        exact D.le_trans
          (((pointed_dcpo_subsingleton_sup hD).isSup_subSup (α i).dom
            (fun r ↦ f ((α i).val r))).isUB.ub qi)
          (D.le_sup (fbar ∘ α) ((liftingExt_isMonotone hpe hD f).preservesDirected hdir) i)

/-- Formula for applying `liftingExt` to a partial element. -/
@[constructive_zf]
theorem liftingExt_apply (hpe : TypePropExt.{v}) {X : Type u} {D : DCPO.{v, u', t'}}
    (hD : IsPointed D) (f : X → D.carrier) (l : PartialElem.{v} X) :
    (liftingExt hpe hD f).toFun l =
      (pointed_dcpo_subsingleton_sup hD).subSup l.dom (fun p ↦ f (l.val p)) := by
  rfl

/-- The canonical extension `liftingExt` is strict. -/
@[constructive_zf]
theorem liftingExt_isStrict (hpe : TypePropExt.{v}) {X : Type u} {D : DCPO.{v, u', t'}}
    (hD : IsPointed D) (f : X → D.carrier) :
    IsStrict (liftingDCPO_isPointed hpe X) hD (liftingExt hpe hD f) := by
  rw [isStrict_iff]
  exact D.le_antisymm
    (((pointed_dcpo_subsingleton_sup hD).isSup_subSup UProp.false
      (fun e ↦ f (PEmpty.elim e))).least hD.bot ⟨fun e ↦ PEmpty.elim e⟩)
    (hD.bot_le _)

/-- The canonical extension `liftingExt` extends `f` along `liftingEta`. -/
@[simp, constructive_zf]
theorem liftingExt_eta (hpe : TypePropExt.{v}) {X : Type u} {D : DCPO.{v, u', t'}}
    (hD : IsPointed D) (f : X → D.carrier) (x : X) :
    (liftingExt hpe hD f).toFun (liftingEta x) = f x :=
  D.le_antisymm
    (((pointed_dcpo_subsingleton_sup hD).isSup_subSup UProp.true (fun _ ↦ f x)).least (f x)
      ⟨fun _ ↦ D.le_refl (f x)⟩)
    (((pointed_dcpo_subsingleton_sup hD).isSup_subSup UProp.true (fun _ ↦ f x)).isUB.ub PUnit.unit)

/-- `liftingDCPO` is the free pointed `V`-dcpo on a type `X`: every map `f : X → D.carrier` into a
pointed `V`-dcpo `D` extends uniquely to a strict Scott continuous map `ℒ_v(X) → D` along `η_X`. -/
@[constructive_zf]
theorem lifting_is_free (hpe : TypePropExt.{v}) {X : Type u} {D : DCPO.{v, u', t'}}
    (hD : IsPointed D) (f : X → D.carrier) :
    ∃! g : ContinuousHom (liftingDCPO hpe X) D,
      IsStrict (liftingDCPO_isPointed hpe X) hD g ∧ ∀ x : X, g.toFun (liftingEta x) = f x := by
  refine ⟨liftingExt hpe hD f, ⟨liftingExt_isStrict hpe hD f, liftingExt_eta hpe hD f⟩, ?_⟩
  rintro g ⟨hgStrict, hgEta⟩
  apply ContinuousHom.ext
  intro l
  have hsup_g : IsSup (P := D.toPoset) (g.toFun ∘ fun p : l.dom.carrier ↦ liftingEta (l.val p))
      (g.toFun l) := by
    have h1 := strict_continuous_preserves_subsingleton_sup (liftingDCPO_isPointed hpe X) hD g
      hgStrict l.dom (fun p ↦ liftingEta (l.val p))
    rwa [← lifting_element_as_sup hpe l] at h1
  have hsup_f : IsSup (P := D.toPoset) (fun p : l.dom.carrier ↦ f (l.val p)) (g.toFun l) :=
    hsup_g.congr fun p ↦ hgEta (l.val p)
  exact isSup_unique hsup_f
    ((pointed_dcpo_subsingleton_sup hD).isSup_subSup l.dom (fun p ↦ f (l.val p)))

/-! ### Freeness as an `Ω_v`-complete poset -/

/-- A monotone function between posets preserving all suprema indexed by propositions in
universe `c`. -/
structure PreservesOmegaSup.{c, a, b, a', b'} {P : Poset.{a, b}} {Q : Poset.{a', b'}}
    (g : P.carrier → Q.carrier) : Type (max (c + 1) a b a' b') where
  /-- Order preservation. -/
  mono : IsMonotone g
  /-- Preservation of all `UProp.{c}`-indexed suprema. -/
  preservesSup : ∀ (R : UProp.{c}) (α : R.carrier → P.carrier) (u : P.carrier),
    IsSup α u → IsSup (g ∘ α) (g u)

/-- `PreservesOmegaSup g` is a subsingleton. -/
instance instSubsingletonPreservesOmegaSup {P : Poset.{u, t}} {Q : Poset.{u', t'}}
    (g : P.carrier → Q.carrier) : Subsingleton (PreservesOmegaSup.{v} g) :=
  ⟨fun ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ ↦ by
    have hm : m₁ = m₂ := Subsingleton.elim m₁ m₂
    have hp : p₁ = p₂ := funext fun R ↦ funext fun α ↦ funext fun u ↦ funext fun hu ↦
      Subsingleton.elim (p₁ R α u hu) (p₂ R α u hu)
    cases hm; cases hp; rfl⟩

/-- Canonical extension of `f : X → P.carrier` to `PartialElem.{v} X` for an `Ω_v`-complete
poset `P`, sending `(Q, φ)` to `⋁_{q : Q} f (φ q)`. -/
def liftingOmegaExt {X : Type u} {P : Poset.{u', t'}} (hP : IsOmegaComplete.{v} P)
    (f : X → P.carrier) (l : PartialElem.{v} X) : P.carrier :=
  hP.subSup l.dom (fun p ↦ f (l.val p))

/-- Formula for `liftingOmegaExt`. -/
@[constructive_zf]
theorem liftingOmegaExt_apply {X : Type u} {P : Poset.{u', t'}} (hP : IsOmegaComplete.{v} P)
    (f : X → P.carrier) (l : PartialElem.{v} X) :
    liftingOmegaExt hP f l = hP.subSup l.dom (fun p ↦ f (l.val p)) := by
  rfl

/-- `liftingOmegaExt` extends `f` along `liftingEta`. -/
@[simp, constructive_zf]
theorem liftingOmegaExt_eta {X : Type u} {P : Poset.{u', t'}} (hP : IsOmegaComplete.{v} P)
    (f : X → P.carrier) (x : X) : liftingOmegaExt hP f (liftingEta x) = f x :=
  P.le_antisymm
    ((hP.isSup_subSup UProp.true (fun _ ↦ f x)).least (f x) ⟨fun _ ↦ P.le_refl (f x)⟩)
    ((hP.isSup_subSup UProp.true (fun _ ↦ f x)).isUB.ub PUnit.unit)

/-- Monotonicity of `liftingOmegaExt`. -/
def liftingOmegaExt_isMonotone (hpe : TypePropExt.{v}) {X : Type u} {P : Poset.{u', t'}}
    (hP : IsOmegaComplete.{v} P) (f : X → P.carrier) :
    IsMonotone (P := (liftingDCPO hpe X).toPoset) (Q := P) (liftingOmegaExt hP f) where
  mono {l m} h := by
    have halt : LiftingOrderAlt l m := lifting_order_alt hpe l m h
    refine (hP.isSup_subSup l.dom (fun p ↦ f (l.val p))).least _ ⟨fun p ↦ ?_⟩
    rw [(halt.eq p).eq]
    exact (hP.isSup_subSup m.dom (fun q ↦ f (m.val q))).isUB.ub (halt.map p)

/-- `liftingOmegaExt` is monotone and preserves all `UProp.{v}`-indexed suprema. -/
def liftingOmegaExt_preservesOmegaSup (hpe : TypePropExt.{v}) {X : Type u} {P : Poset.{u', t'}}
    (hP : IsOmegaComplete.{v} P) (f : X → P.carrier) :
    PreservesOmegaSup.{v} (P := (liftingDCPO hpe X).toPoset) (Q := P) (liftingOmegaExt hP f) where
  mono := liftingOmegaExt_isMonotone hpe hP f
  preservesSup R α u hu := by
    have hmono := liftingOmegaExt_isMonotone hpe hP f
    refine ⟨⟨fun r ↦ hmono.mono (hu.isUB.ub r)⟩, fun y hy ↦ ?_⟩
    let totalVal : (Σ r : R.carrier, (α r).dom.carrier) → X := fun s ↦ (α s.1).val s.2
    have hwconst : ∀ s₁ s₂ : Σ r : R.carrier, (α r).dom.carrier,
        totalVal s₁ = totalVal s₂ := by
      rintro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
      have hr : r₁ = r₂ := Subsingleton.elim r₁ r₂
      cases hr
      exact congrArg (α r₁).val (Subsingleton.elim q₁ q₂)
    let v : PartialElem.{v} X :=
      ⟨UProp.exists (fun r : R.carrier ↦ (α r).dom.carrier),
        truncLiftWeaklyConst totalVal hwconst⟩
    have hvUB : IsUpperBound (P := (liftingDCPO hpe X).toPoset) α v :=
      ⟨fun r ↦ (lifting_order_alt hpe (α r) v).symm
        ⟨fun q ↦ Trunc.mk ⟨r, q⟩,
         fun q ↦ UEq.mk (truncLiftWeaklyConst_mk totalVal hwconst ⟨r, q⟩).symm⟩⟩
    have huv : LiftingOrderAlt u v := lifting_order_alt hpe u v (hu.least v hvUB)
    refine (hP.isSup_subSup u.dom (fun p ↦ f (u.val p))).least y ⟨fun p ↦ ?_⟩
    exact truncRecSubsingleton (β := P.le (f (u.val p)) y) (huv.map p) fun ⟨r, hr⟩ ↦ by
      have hru : α r = u := (hu.isUB.ub r hr).eq
      have hval : u.val p = (α r).val hr := (PartialElem.val_eq_of_eq hru hr p).symm
      rw [hval]
      exact P.le_trans ((hP.isSup_subSup (α r).dom (fun q ↦ f ((α r).val q))).isUB.ub hr) (hy.ub r)

/-- `liftingDCPO` is the free `Ω_v`-complete poset on a type `X`: for every `Ω_v`-complete poset
`P` and map `f : X → P.carrier`, there is a unique monotone map `g : ℒ_v(X) → P` preserving all
`UProp.{v}`-indexed suprema such that `g (η_X x) = f x`. -/
@[constructive_zf]
theorem lifting_is_free_omegaComplete (hpe : TypePropExt.{v}) {X : Type u}
    {P : Poset.{u', t'}} (hP : IsOmegaComplete.{v} P) (f : X → P.carrier) :
    ∃! g : PartialElem.{v} X → P.carrier,
      Nonempty (PreservesOmegaSup.{v} (P := (liftingDCPO hpe X).toPoset) (Q := P) g) ∧
      ∀ x : X, g (liftingEta x) = f x := by
  refine ⟨liftingOmegaExt hP f,
    ⟨⟨liftingOmegaExt_preservesOmegaSup hpe hP f⟩, liftingOmegaExt_eta hP f⟩, ?_⟩
  rintro g ⟨hg, hgEta⟩
  exact Nonempty.elim hg fun hg' ↦ funext fun l ↦ by
    have hsup_g : IsSup (P := P) (g ∘ fun p : l.dom.carrier ↦ liftingEta (l.val p)) (g l) :=
      hg'.preservesSup l.dom (fun p ↦ liftingEta (l.val p)) l (isSup_lifting_element_eta hpe l)
    have hsup_f : IsSup (P := P) (fun p : l.dom.carrier ↦ f (l.val p)) (g l) :=
      hsup_g.congr fun p ↦ hgEta (l.val p)
    exact isSup_unique hsup_f (hP.isSup_subSup l.dom (fun p ↦ f (l.val p)))

/-! ### Lifting a `V`-dcpo (`ℒ'_v(D)`) and its freeness -/

/-- The lifting order on `ℒ'_v(D)` for a `V`-dcpo `D`: `(P, φ) ⊑ (Q, ψ)` holds when there is
`map : P → Q` such that `φ p ⊑_D ψ (map p)` for all `p : P`. -/
structure LiftingDcpoLe {D : DCPO.{v, u, t}} (l m : PartialElem.{v} D.carrier) :
    Type (max v t) where
  /-- Implication between domains of definition. -/
  map : l.dom.carrier → m.dom.carrier
  /-- Pointwise order inequality in `D` along `map`. -/
  le_val : ∀ p : l.dom.carrier, D.le (l.val p) (m.val (map p))

/-- `LiftingDcpoLe l m` is a subsingleton. -/
instance instSubsingletonLiftingDcpoLe {D : DCPO.{v, u, t}}
    (l m : PartialElem.{v} D.carrier) : Subsingleton (LiftingDcpoLe l m) :=
  ⟨fun ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ ↦ by
    have hf : f₁ = f₂ := funext fun p ↦ Subsingleton.elim (f₁ p) (f₂ p)
    cases hf
    have hh : h₁ = h₂ := funext fun p ↦ Subsingleton.elim (h₁ p) (h₂ p)
    cases hh
    rfl⟩

/-- Poset structure on `PartialElem.{v} D.carrier` ordered by `LiftingDcpoLe`. -/
@[expose] def liftingDcpoPoset (hpe : TypePropExt.{v}) (D : DCPO.{v, u, t}) :
    Poset.{max (v + 1) u, max v t} where
  carrier := PartialElem.{v} D.carrier
  le := LiftingDcpoLe
  le_isProp := inferInstance
  le_refl l := ⟨id, fun p ↦ D.le_refl (l.val p)⟩
  le_antisymm {l m} h₁ h₂ :=
    PartialElem.ext hpe h₁.map h₂.map fun p ↦
      D.le_antisymm (h₁.le_val p)
        (cast (congrArg (fun r ↦ D.le (m.val (h₁.map p)) (l.val r))
          (Subsingleton.elim (h₂.map (h₁.map p)) p)) (h₂.le_val (h₁.map p)))
  le_trans h₁ h₂ := ⟨h₂.map ∘ h₁.map, fun p ↦ D.le_trans (h₁.le_val p) (h₂.le_val (h₁.map p))⟩

/-- Given a directed family `α : I → ℒ'_v(D)` and a witness that `Σ i, (α i).dom.carrier` is
inhabited, the total family `(i, q) ↦ (α i).val q` in `D` is directed. -/
def isDirected_liftingDcpoFamily (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}} {I : Type v}
    (α : I → PartialElem.{v} D.carrier) (hdir : IsDirected (P := liftingDcpoPoset hpe D) α)
    (t : Trunc (Σ i : I, (α i).dom.carrier)) :
    IsDirected (P := D.toPoset) (fun s : Σ i : I, (α i).dom.carrier ↦ (α s.1).val s.2) where
  inhabited := t
  dir s₁ s₂ :=
    truncMap
      (fun ⟨k, hik, hjk⟩ ↦
        let qk : (α k).dom.carrier := hik.map s₁.2
        ⟨⟨k, qk⟩, hik.le_val s₁.2,
          Subsingleton.elim (hjk.map s₂.2) qk ▸ hjk.le_val s₂.2⟩)
      (hdir.dir s₁.1 s₂.1)

/-- The pointed `V`-dcpo `ℒ'_v(D)` freely adding a least element to a `V`-dcpo `D`. -/
@[expose] def liftingDcpoDCPO (hpe : TypePropExt.{v}) (D : DCPO.{v, u, t}) :
    DCPO.{v, max (v + 1) u, max v t} where
  toPoset := liftingDcpoPoset hpe D
  sup α hdir :=
    ⟨UProp.exists (fun i ↦ (α i).dom.carrier),
      fun t ↦ D.sup (fun s : Σ i, (α i).dom.carrier ↦ (α s.1).val s.2)
        (isDirected_liftingDcpoFamily hpe α hdir t)⟩
  isSup_sup α hdir :=
    { isUB := ⟨fun i ↦
        ⟨fun qi ↦ Trunc.mk ⟨i, qi⟩,
         fun qi ↦ D.le_sup (fun s : Σ j, (α j).dom.carrier ↦ (α s.1).val s.2)
           (isDirected_liftingDcpoFamily hpe α hdir (Trunc.mk ⟨i, qi⟩)) ⟨i, qi⟩⟩⟩
      least := fun u hu ↦
        let m : Trunc (Σ i, (α i).dom.carrier) → u.dom.carrier :=
          fun t ↦ truncRecSubsingleton t fun s ↦ (hu.ub s.1).map s.2
        ⟨m, fun t ↦ D.sup_le (fun s : Σ j, (α j).dom.carrier ↦ (α s.1).val s.2)
          (isDirected_liftingDcpoFamily hpe α hdir t) fun s ↦
          let hq : (hu.ub s.1).map s.2 = m t := Subsingleton.elim _ _
          hq ▸ (hu.ub s.1).le_val s.2⟩ }

/-- `liftingDcpoDCPO hpe D` is pointed, with least element `(⊥, PEmpty.elim)`. -/
@[expose] def liftingDcpoDCPO_isPointed (hpe : TypePropExt.{v}) (D : DCPO.{v, u, t}) :
    IsPointed (liftingDcpoDCPO hpe D) where
  bot := ⟨UProp.false, PEmpty.elim⟩
  bot_le _ := ⟨PEmpty.elim, fun e ↦ PEmpty.elim e⟩

/-- The canonical Scott continuous embedding `η'_D : D → ℒ'_v(D)` sending `x` to `(⊤, fun _ ↦ x)`.
-/
@[expose] def liftingDcpoEta (hpe : TypePropExt.{v}) (D : DCPO.{v, u, t}) :
    ContinuousHom D (liftingDcpoDCPO hpe D) where
  toFun x := liftingEta x
  continuous :=
    isContinuous_of_monotone
      ⟨fun hxy ↦ ⟨fun _ ↦ PUnit.unit, fun _ ↦ hxy⟩⟩
      fun {I} α hdir ↦
        ⟨fun _ ↦ truncMap (fun i ↦ Sigma.mk i PUnit.unit) hdir.inhabited,
         fun _ ↦ D.sup_le α hdir fun i ↦
           D.le_sup (fun s : Σ _ : I, PUnit.{v + 1} ↦ α s.1)
             (isDirected_liftingDcpoFamily hpe (fun j ↦ liftingEta (α j))
               (IsMonotone.preservesDirected
                 (P := D.toPoset) (Q := liftingDcpoPoset hpe D)
                 (f := fun x ↦ liftingEta x)
                 ⟨fun hxy ↦ ⟨fun _ ↦ PUnit.unit, fun _ ↦ hxy⟩⟩ hdir)
               (truncMap (fun j ↦ Sigma.mk j PUnit.unit) hdir.inhabited))
             (Sigma.mk i PUnit.unit)⟩

/-- Applying `liftingDcpoEta` to `x` yields `liftingEta x`. -/
@[simp, constructive_zf]
theorem liftingDcpoEta_apply (hpe : TypePropExt.{v}) (D : DCPO.{v, u, t}) (x : D.carrier) :
    (liftingDcpoEta hpe D).toFun x = liftingEta x := by
  rfl

/-- Every partial element `l : PartialElem.{v} D.carrier` is the supremum of
`fun p : l.dom.carrier ↦ liftingEta (l.val p)` in `liftingDcpoDCPO hpe D`. -/
def isSup_liftingDcpo_element_eta (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    (l : PartialElem.{v} D.carrier) :
    IsSup (P := (liftingDcpoDCPO hpe D).toPoset)
      (fun p : l.dom.carrier ↦ liftingEta (l.val p)) l where
  isUB := ⟨fun p ↦ ⟨fun _ ↦ p, fun _ ↦ D.le_refl (l.val p)⟩⟩
  least _ hu := ⟨fun p ↦ (hu.ub p).map PUnit.unit, fun p ↦ (hu.ub p).le_val PUnit.unit⟩

/-- Every element of `ℒ'_v(D)` equals the subsingleton supremum of `η'_D (l.val p)` over
`p : l.dom.carrier`. -/
@[constructive_zf]
theorem liftingDcpo_element_as_sup (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    (l : PartialElem.{v} D.carrier) :
    l = (pointed_dcpo_subsingleton_sup (liftingDcpoDCPO_isPointed hpe D)).subSup l.dom
      (fun p ↦ liftingEta (l.val p)) :=
  isSup_unique (isSup_liftingDcpo_element_eta hpe l)
    ((pointed_dcpo_subsingleton_sup (liftingDcpoDCPO_isPointed hpe D)).isSup_subSup l.dom
      (fun p ↦ liftingEta (l.val p)))

/-- Monotonicity of the canonical extension of `f : ContinuousHom D E` to `ℒ'_v(D)`. -/
def liftingDcpoExt_isMonotone (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (hE : IsPointed E) (f : ContinuousHom D E) :
    IsMonotone (P := (liftingDcpoDCPO hpe D).toPoset) (Q := E.toPoset)
      (fun l ↦ (pointed_dcpo_subsingleton_sup hE).subSup l.dom (fun p ↦ f.toFun (l.val p))) where
  mono {l m} h :=
    ((pointed_dcpo_subsingleton_sup hE).isSup_subSup l.dom
      (fun p ↦ f.toFun (l.val p))).least _
      ⟨fun p ↦ E.le_trans (f.mono.mono (h.le_val p))
        (((pointed_dcpo_subsingleton_sup hE).isSup_subSup m.dom
          (fun q ↦ f.toFun (m.val q))).isUB.ub (h.map p))⟩

/-- The canonical strict Scott continuous extension `f̄ : ℒ'_v(D) → E` of a Scott continuous map
`f : D → E` into a pointed `V`-dcpo `E`. -/
def liftingDcpoExt (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (hE : IsPointed E) (f : ContinuousHom D E) :
    ContinuousHom (liftingDcpoDCPO hpe D) E where
  toFun l := (pointed_dcpo_subsingleton_sup hE).subSup l.dom (fun p ↦ f.toFun (l.val p))
  continuous :=
    isContinuous_of_monotone (liftingDcpoExt_isMonotone hpe hE f) fun α hdir ↦ by
      let fbar : PartialElem.{v} D.carrier → E.carrier :=
        fun l ↦ (pointed_dcpo_subsingleton_sup hE).subSup l.dom (fun p ↦ f.toFun (l.val p))
      let s := (liftingDcpoDCPO hpe D).sup α hdir
      let U := E.sup (fbar ∘ α) ((liftingDcpoExt_isMonotone hpe hE f).preservesDirected hdir)
      refine ((pointed_dcpo_subsingleton_sup hE).isSup_subSup s.dom
        (fun t ↦ f.toFun (s.val t))).least U ⟨fun t ↦ ?_⟩
      let Φ : (Σ i, (α i).dom.carrier) → D.carrier := fun r ↦ (α r.1).val r.2
      have hfSup := f.continuous.preservesSup Φ (isDirected_liftingDcpoFamily hpe α hdir t)
      exact hfSup.least U ⟨fun ⟨i, qi⟩ ↦
        E.le_trans
          (((pointed_dcpo_subsingleton_sup hE).isSup_subSup (α i).dom
            (fun r ↦ f.toFun ((α i).val r))).isUB.ub qi)
          (E.le_sup (fbar ∘ α) ((liftingDcpoExt_isMonotone hpe hE f).preservesDirected hdir) i)⟩

/-- Formula for applying `liftingDcpoExt` to a partial element. -/
@[constructive_zf]
theorem liftingDcpoExt_apply (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (hE : IsPointed E) (f : ContinuousHom D E)
    (l : PartialElem.{v} D.carrier) :
    (liftingDcpoExt hpe hE f).toFun l =
      (pointed_dcpo_subsingleton_sup hE).subSup l.dom (fun p ↦ f.toFun (l.val p)) := by
  rfl

/-- `liftingDcpoExt` is strict. -/
@[constructive_zf]
theorem liftingDcpoExt_isStrict (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (hE : IsPointed E) (f : ContinuousHom D E) :
    IsStrict (liftingDcpoDCPO_isPointed hpe D) hE (liftingDcpoExt hpe hE f) := by
  rw [isStrict_iff]
  exact E.le_antisymm
    (((pointed_dcpo_subsingleton_sup hE).isSup_subSup UProp.false
      (fun e ↦ f.toFun (PEmpty.elim e))).least hE.bot ⟨fun e ↦ PEmpty.elim e⟩)
    (hE.bot_le _)

/-- `liftingDcpoExt` recovers `f` on `liftingEta x`. -/
@[simp, constructive_zf]
theorem liftingDcpoExt_eta (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (hE : IsPointed E) (f : ContinuousHom D E) (x : D.carrier) :
    (liftingDcpoExt hpe hE f).toFun (liftingEta x) = f.toFun x :=
  E.le_antisymm
    (((pointed_dcpo_subsingleton_sup hE).isSup_subSup UProp.true (fun _ ↦ f.toFun x)).least
      (f.toFun x) ⟨fun _ ↦ E.le_refl (f.toFun x)⟩)
    (((pointed_dcpo_subsingleton_sup hE).isSup_subSup UProp.true
      (fun _ ↦ f.toFun x)).isUB.ub PUnit.unit)

/-- `liftingDcpoExt` composed with `liftingDcpoEta` equals `f`. -/
@[constructive_zf]
theorem liftingDcpoExt_comp_eta (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (hE : IsPointed E) (f : ContinuousHom D E) :
    (liftingDcpoExt hpe hE f).comp (liftingDcpoEta hpe D) = f :=
  ContinuousHom.ext fun x ↦ by
    rw [ContinuousHom.comp_apply, liftingDcpoEta_apply, liftingDcpoExt_eta]

/-- `liftingDcpoDCPO` is the free pointed `V`-dcpo on a `V`-dcpo `D`: every Scott continuous map
`f : D → E` into a pointed `V`-dcpo `E` extends uniquely to a strict Scott continuous map
`ℒ'_v(D) → E` along `η'_D`. -/
@[constructive_zf]
theorem liftingDcpo_is_free (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (hE : IsPointed E) (f : ContinuousHom D E) :
    ∃! g : ContinuousHom (liftingDcpoDCPO hpe D) E,
      IsStrict (liftingDcpoDCPO_isPointed hpe D) hE g ∧
      g.comp (liftingDcpoEta hpe D) = f := by
  refine ⟨liftingDcpoExt hpe hE f,
    ⟨liftingDcpoExt_isStrict hpe hE f, liftingDcpoExt_comp_eta hpe hE f⟩, ?_⟩
  rintro g ⟨hgStrict, hgComp⟩
  apply ContinuousHom.ext
  intro l
  have hgEta : ∀ x : D.carrier, g.toFun (liftingEta x) = f.toFun x := fun x ↦ by
    have hx := congrFun (congrArg ContinuousHom.toFun hgComp) x
    rwa [ContinuousHom.comp_apply, liftingDcpoEta_apply] at hx
  have hsup_g : IsSup (P := E.toPoset) (g.toFun ∘ fun p : l.dom.carrier ↦ liftingEta (l.val p))
      (g.toFun l) := by
    have h1 := strict_continuous_preserves_subsingleton_sup (liftingDcpoDCPO_isPointed hpe D) hE g
      hgStrict l.dom (fun p ↦ liftingEta (l.val p))
    rwa [← liftingDcpo_element_as_sup hpe l] at h1
  have hsup_f : IsSup (P := E.toPoset) (fun p : l.dom.carrier ↦ f.toFun (l.val p)) (g.toFun l) :=
    hsup_g.congr fun p ↦ hgEta (l.val p)
  exact isSup_unique hsup_f
    ((pointed_dcpo_subsingleton_sup hE).isSup_subSup l.dom (fun p ↦ f.toFun (l.val p)))

/-! ### Sup-lattice structure on `ℒ_v(PUnit)` -/

/-- `ℒ_v(PUnit)` is a `V`-sup-lattice, with join of `α : I → ℒ_v(PUnit)` given by the existential
domain `∃ i, (α i).dom` and constant value `PUnit.unit`. -/
@[expose] def lifting_punit_isSupLattice (hpe : TypePropExt.{v}) :
    IsSupLattice (liftingDCPO hpe PUnit.{u + 1}) where
  join α := ⟨UProp.exists (fun i ↦ (α i).dom.carrier), fun _ ↦ PUnit.unit⟩
  isSup_join α :=
    { isUB := ⟨fun i ↦ (lifting_order_alt hpe (α i) _).symm
        ⟨fun qi ↦ Trunc.mk ⟨i, qi⟩, fun _ ↦ UEq.mk (Subsingleton.elim _ _)⟩⟩
      least := fun u hu ↦ (lifting_order_alt hpe _ u).symm
        ⟨fun t ↦ truncRecSubsingleton t fun ⟨i, qi⟩ ↦
            (lifting_order_alt hpe (α i) u (hu.ub i)).map qi,
         fun _ ↦ UEq.mk (Subsingleton.elim _ _)⟩ }

/-- The domain of a join in `ℒ_v(PUnit)` is the existential domain `UProp.exists`. -/
@[simp, constructive_zf]
theorem lifting_punit_join_dom (hpe : TypePropExt.{v}) {I : Type v}
    (α : I → PartialElem.{v} PUnit.{u + 1}) :
    ((lifting_punit_isSupLattice hpe).join α).dom = UProp.exists (fun i ↦ (α i).dom.carrier) := by
  rfl

/-- `ℒ_v(PUnit)` is nontrivial: `η(⋆) ≠ ⊥`. -/
@[constructive_zf]
theorem lifting_punit_nontrivial (hpe : TypePropExt.{v}) :
    (liftingEta PUnit.unit : PartialElem.{v} PUnit.{u + 1}) ≠
      (liftingDCPO_isPointed hpe PUnit.{u + 1}).bot := by
  intro h
  have hd : PUnit.{v + 1} = PEmpty.{v + 1} := congrArg (fun l ↦ l.dom.carrier) h
  exact PEmpty.elim (hd ▸ PUnit.unit)

end Papers.arxiv_2008_01422

end
