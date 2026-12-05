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
public import Papers.arxiv_2008_01422.Lifting
public import Papers.arxiv_2008_01422.WayBelow

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Algebraic Dcpos, Lifting Compactness, and Concrete Algebraic Examples

This module formalizes the characterization of compact elements in the lifting dcpo from
Section 6.1 and the theory and examples of algebraic dcpos from Section 6.3 of Tom de Jong and
Martín Hötzel Escardó, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2008.01422v4`):

- Characterization of compact elements in $\mathcal{L}_{\mathcal{V}}(X)$ via decidability of their
  domain of definition (`compact_elements_in_lifting`, with corollaries `liftingEta_isCompact` and
  `liftingBot_isCompact`).
- Compact bases (`CompactBasis`), algebraic dcpos (`IsAlgebraicDcpo`), continuity of algebraic
  dcpos (`IsAlgebraicDcpo.isContinuousDcpo`), and the characterization `WayBelow x y ≃ D.le x y`
  for compact `x` (`wayBelow_iff_le_of_isCompact`).
- Compact generating families (`CompactGeneratingFamily`) and the algebraic dcpo criterion
  (`compactBasis_of_generating_of_leSmall`, `compactBasis_of_generating_of_locallySmall`,
  `algebraic_criterion`, `algebraic_criterion_of_locallySmall`, together with the constructive
  resizing and impredicativity variants `algebraic_criterion_of_propResizing`,
  `algebraic_criterion_of_propResizingMap`, `algebraic_criterion_of_truncPropResizing`, and
  `algebraic_criterion_of_propImpredicativity`) and the constructive predicative obstruction
  (`dpDCPO`, `dpDCPO_generatingFamily`, `unrepaired_algebraic_criterion_implies_propResizingMap`,
  `unrepaired_algebraic_criterion_implies_propResizing`) proving that the unrepaired two-clause
  criterion for arbitrary `DCPO.{v, u, t}` implies propositional resizing `PropResizing.{t, v}`.
- Algebraicity of the lifting dcpo $\mathcal{L}_{\mathcal{U}}(X)$ (`liftingBasisMap`,
  `liftingCompactBasis`, `lifting_is_algebraic`) and the powerset dcpo
  $\mathcal{P}_{\mathcal{U}}(X)$ (`powersetCompactBasis`, `powerset_is_algebraic`).
- Algebraicity of the concrete dcpo `propDCPO` (`propDCPO_compactBasis`, `propDCPO_isAlgebraic`)
  under `TypePropExt.{0}`, together with the sharp constructive equivalence showing that
  compactness of `ULift.up True` in `propDCPO` is constructively equivalent to subsingleton
  elimination of `Nonempty` at universe `0` (`propDCPO_true_isCompact_equiv_subsingleton_elim`).

All declarations in this module are proved constructively without `Classical.choice`
(`@[constructive_zf]`, using only `propext` and `Quot.sound`).

## Main declarations

* `compact_elements_in_lifting`, `liftingEta_isCompact`, `liftingBot_isCompact`.
* `CompactBasis`, `IsAlgebraicDcpo`, `IsAlgebraicDcpo.isContinuousDcpo`,
  `wayBelow_iff_le_of_isCompact`, `CompactGeneratingFamily`.
* `compactBasis_of_generating_of_leSmall`, `compactBasis_of_generating_of_locallySmall`,
  `algebraic_criterion`, `algebraic_criterion_of_locallySmall`,
  `algebraic_criterion_of_propResizing`, `algebraic_criterion_of_propResizingMap`,
  `algebraic_criterion_of_truncPropResizing`, `algebraic_criterion_of_propImpredicativity`.
* `DPElem`, `DPLe`, `dpDCPO`, `dpDCPO_generatingFamily`,
  `unrepaired_algebraic_criterion_implies_propResizingMap`,
  `unrepaired_algebraic_criterion_implies_propResizing`.
* `liftingBasisMap`, `liftingCompactBasis`, `lifting_is_algebraic`.
* `powersetCompactBasis`, `powerset_is_algebraic`.
* `propDCPOBasisMap`, `propDCPO_compactBasis`, `propDCPO_isAlgebraic`,
  `nontrivial_compact_implies_subsingleton_elim`,
  `propDCPO_true_isCompact_equiv_subsingleton_elim`.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 6.1 (Example 46, lines 1241–1277):
  `compact_elements_in_lifting`, `liftingEta_isCompact`, `liftingBot_isCompact`.
- Section 6.3 (Lemma 57, lines 1516–1545): `CompactBasis`, `IsAlgebraicDcpo`,
  `IsAlgebraicDcpo.isContinuousDcpo`, `CompactGeneratingFamily`,
  `compactBasis_of_generating_of_leSmall`, `compactBasis_of_generating_of_locallySmall`,
  `algebraic_criterion`, `algebraic_criterion_of_locallySmall`,
  `algebraic_criterion_of_propResizing`, `unrepaired_algebraic_criterion_implies_propResizing`.
- Section 6.3 (Example 58, lines 1546–1565): `liftingBasisMap`,
  `liftingCompactBasis`, `lifting_is_algebraic`.
- Section 6.3 (Example 59, lines 1567–1586): `powersetCompactBasis`,
  `powerset_is_algebraic`.

## Formalization notes

In `arXiv:2008.01422v4`, `arxiv.tex:1524-1534` (Lemma 57), for an arbitrary
`D : DCPO.{v, u, t}` a `Basis D` additionally requires the restricted way-below/order relation on
basis elements to have size `v` (`order_small_on_basis`). `algebraic_criterion` establishes the
exact predicative equivalence including this `HasSize.{v}` clause,
`unrepaired_algebraic_criterion_implies_propResizing` proves constructively that the unrepaired
two-clause statement for arbitrary `D : DCPO.{v, u, t}` implies `PropResizing.{t, v}`, while
`algebraic_criterion_of_locallySmall` and `algebraic_criterion_of_propResizing` establish the
two-clause characterization when `D` is locally small (covering all examples in the paper) or
under propositional resizing. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2008_01422

universe u v t

/-! ### Compact elements in the lifting dcpo -/

/-- A partial element `l` in the lifting dcpo `ℒ_v(X)` is compact if and only if its domain of
definition `l.dom.carrier` is constructively decidable. -/
@[constructive_zf]
def compact_elements_in_lifting (hpe : TypePropExt.{v}) {X : Type u} (l : PartialElem.{v} X) :
    IsCompact (D := liftingDCPO hpe X) l ≃ DecidableType l.dom.carrier :=
  have : Subsingleton (IsCompact (D := liftingDCPO hpe X) l) :=
    instSubsingletonIsCompact (D := liftingDCPO hpe X) l
  equivOfSubsingleton
    (fun hl ↦
      let α : PUnit.{v + 1} ⊕ l.dom.carrier → PartialElem.{v} X :=
        subsingletonAugFamily (liftingDCPO_isPointed hpe X) l.dom (fun _ ↦ l)
      let hdir : IsDirected (P := (liftingDCPO hpe X).toPoset) α :=
        isDirected_subsingletonAugFamily (liftingDCPO_isPointed hpe X) l.dom (fun _ ↦ l)
      have hle : (liftingDCPO hpe X).le l ((liftingDCPO hpe X).sup α hdir) :=
        fun p ↦ (liftingDCPO hpe X).le_sup α hdir (Sum.inr p) p
      truncRecSubsingleton (hl.below_dir α hdir hle) fun ⟨i, hi⟩ ↦
        match i, hi with
        | Sum.inl _, hbot =>
          DecidableType.isFalse
            (lifting_order_alt hpe l (liftingDCPO_isPointed hpe X).bot hbot).map
        | Sum.inr p, _ => DecidableType.isTrue p)
    (fun hdec ↦
      match hdec with
      | DecidableType.isFalse hnp =>
        have hbot : l = (liftingDCPO_isPointed hpe X).bot :=
          PartialElem.ext hpe hnp PEmpty.elim (fun p ↦ PEmpty.elim (hnp p))
        hbot.symm ▸ bot_isCompact (liftingDCPO_isPointed hpe X)
      | DecidableType.isTrue hp =>
        { below_dir := fun α hdir hle ↦
            let s := (liftingDCPO hpe X).sup α hdir
            have hl_eq : l = s := (hle hp).eq
            have ht : Trunc (Σ i, (α i).dom.carrier) :=
              (lifting_order_alt hpe l s hle).map hp
            truncMap (fun ⟨i, qi⟩ ↦
              ⟨i, fun _ ↦
                UEq.mk (hl_eq.trans ((liftingDCPO hpe X).le_sup α hdir i qi).eq.symm)⟩) ht })

/-- Every total element `liftingEta x` is compact in `liftingDCPO hpe X`. -/
@[constructive_zf]
def liftingEta_isCompact (hpe : TypePropExt.{v}) {X : Type u} (x : X) :
    IsCompact (D := liftingDCPO hpe X) (liftingEta x) :=
  (compact_elements_in_lifting hpe (liftingEta x)).symm (DecidableType.isTrue PUnit.unit)

/-- The bottom element of `liftingDCPO hpe X` is compact. -/
@[constructive_zf]
def liftingBot_isCompact (hpe : TypePropExt.{v}) (X : Type u) :
    IsCompact (D := liftingDCPO hpe X) (liftingDCPO_isPointed hpe X).bot :=
  (compact_elements_in_lifting hpe (liftingDCPO_isPointed hpe X).bot).symm
    (DecidableType.isFalse id)

/-! ### Algebraic dcpos, compact bases, and the algebraic criterion -/

/-- A compact basis for a `V`-dcpo `D` is a basis whose elements are all compact. -/
structure CompactBasis (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) where
  /-- The underlying predicative basis of `D`. -/
  toBasis : Basis D
  /-- Every element in the image of the basis is compact. -/
  compact : ∀ b : toBasis.carrier, IsCompact (toBasis.fn b)

/-- A `V`-dcpo is *algebraic* if there exists a compact basis for it. -/
structure IsAlgebraicDcpo (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) where
  /-- Propositionally truncated witness of a compact basis for `D`. -/
  hasCompactBasis : Trunc (CompactBasis D)

/-- Being an algebraic dcpo is proposition-valued. -/
instance instSubsingletonIsAlgebraicDcpo (D : DCPO.{v, u, t}) :
    Subsingleton (IsAlgebraicDcpo D) :=
  ⟨fun ⟨h₁⟩ ⟨h₂⟩ ↦ congrArg IsAlgebraicDcpo.mk (Subsingleton.elim h₁ h₂)⟩

/-- Every algebraic `V`-dcpo is continuous. -/
@[constructive_zf]
def IsAlgebraicDcpo.isContinuousDcpo {D : DCPO.{v, u, t}} (hD : IsAlgebraicDcpo D) :
    IsContinuousDcpo D :=
  ⟨truncMap CompactBasis.toBasis hD.hasCompactBasis⟩

/-- When `x` is compact in a `V`-dcpo `D`, the way-below relation `x ≪ y` is equivalent to the
partial order `x ≤ y`. -/
@[constructive_zf]
def wayBelow_iff_le_of_isCompact {D : DCPO.{v, u, t}} {x y : D.carrier} (hx : IsCompact x) :
    WayBelow x y ≃ D.le x y :=
  equivOfSubsingleton WayBelow.le fun hxy ↦ WayBelow.le_wayBelow_le (D.le_refl x) hx hxy

/-- A `V`-indexed family of compact elements generating every element of `D` as a `V`-directed
supremum. -/
structure CompactGeneratingFamily (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) where
  /-- The small carrier type indexing the compact generators. -/
  carrier : Type v
  /-- The map assigning compact elements of `D` to indices. -/
  fn : carrier → D.carrier
  /-- Every element in the family is compact. -/
  compact : ∀ b : carrier, IsCompact (fn b)
  /-- Every element of `D` is the supremum of a `V`-directed family factored through `fn`. -/
  directed_sup : ∀ x : D.carrier,
    Trunc (Σ (I : Type v) (α : I → carrier), IsDirected (fn ∘ α) × IsSup (fn ∘ α) x)

/-- Forget smallness of the way-below relation to obtain a `CompactGeneratingFamily` from a
`CompactBasis`. -/
@[expose, constructive_zf]
def CompactBasis.toGeneratingFamily {D : DCPO.{v, u, t}} (cb : CompactBasis D) :
    CompactGeneratingFamily D where
  carrier := cb.toBasis.carrier
  fn := cb.toBasis.fn
  compact := cb.compact
  directed_sup x :=
    truncMap (fun af ↦ ⟨af.idx, af.fam, af.directed, af.isSup⟩) (cb.toBasis.approx x)

/-- Construct a `CompactBasis` from a `CompactGeneratingFamily` whose restricted partial order
has size `v`. -/
@[expose, constructive_zf]
def compactBasis_of_generating_of_leSmall {D : DCPO.{v, u, t}}
    (g : CompactGeneratingFamily D)
    (hsmall : ∀ b₁ b₂ : g.carrier, HasSize.{v} (D.le (g.fn b₁) (g.fn b₂))) :
    CompactBasis D where
  toBasis :=
    { carrier := g.carrier
      fn := g.fn
      approx := fun x ↦
        truncMap (fun ⟨I, α, hdir, hsup⟩ ↦
          { idx := I
            fam := α
            directed := hdir
            isSup := hsup
            wayBelow := fun i ↦
              WayBelow.le_wayBelow_le (D.le_refl (g.fn (α i))) (g.compact (α i))
                (hsup.isUB.ub i) })
          (g.directed_sup x)
      wayBelowSmall := fun b₁ b₂ ↦ (hsmall b₁ b₂).small
      wayBelowSmall_equiv := fun b₁ b₂ ↦
        (hsmall b₁ b₂).equiv.trans (wayBelow_iff_le_of_isCompact (g.compact b₁)).symm }
  compact := g.compact

/-- The carrier of `compactBasis_of_generating_of_leSmall` is `g.carrier`. -/
@[simp, constructive_zf]
theorem compactBasis_of_generating_of_leSmall_carrier {D : DCPO.{v, u, t}}
    (g : CompactGeneratingFamily D)
    (hsmall : ∀ b₁ b₂ : g.carrier, HasSize.{v} (D.le (g.fn b₁) (g.fn b₂))) :
    (compactBasis_of_generating_of_leSmall g hsmall).toBasis.carrier = g.carrier := by
  rfl

/-- The basis map of `compactBasis_of_generating_of_leSmall` is `g.fn`. -/
@[constructive_zf]
theorem compactBasis_of_generating_of_leSmall_fn {D : DCPO.{v, u, t}}
    (g : CompactGeneratingFamily D)
    (hsmall : ∀ b₁ b₂ : g.carrier, HasSize.{v} (D.le (g.fn b₁) (g.fn b₂))) :
    (compactBasis_of_generating_of_leSmall g hsmall).toBasis.fn = g.fn := by
  rfl

/-- Construct a `CompactBasis` from a `CompactGeneratingFamily` in any locally small `V`-dcpo. -/
@[expose, constructive_zf]
def compactBasis_of_generating_of_locallySmall {D : DCPO.{v, u, t}}
    (g : CompactGeneratingFamily D) (hls : IsLocallySmall D) : CompactBasis D :=
  compactBasis_of_generating_of_leSmall g fun b₁ b₂ ↦ hls.toHasSize (g.fn b₁) (g.fn b₂)

/-- The carrier of `compactBasis_of_generating_of_locallySmall` is `g.carrier`. -/
@[simp, constructive_zf]
theorem compactBasis_of_generating_of_locallySmall_carrier {D : DCPO.{v, u, t}}
    (g : CompactGeneratingFamily D) (hls : IsLocallySmall D) :
    (compactBasis_of_generating_of_locallySmall g hls).toBasis.carrier = g.carrier := by
  rfl

/-- The basis map of `compactBasis_of_generating_of_locallySmall` is `g.fn`. -/
@[constructive_zf]
theorem compactBasis_of_generating_of_locallySmall_fn {D : DCPO.{v, u, t}}
    (g : CompactGeneratingFamily D) (hls : IsLocallySmall D) :
    (compactBasis_of_generating_of_locallySmall g hls).toBasis.fn = g.fn := by
  rfl

/-- Sharp predicative characterization of algebraic dcpos: a `V`-dcpo `D` is algebraic if and only
if there exists a `V`-indexed compact generating family on which the order of `D` has size `v`. -/
@[constructive_zf]
def algebraic_criterion (D : DCPO.{v, u, t}) :
    IsAlgebraicDcpo D ≃
      Trunc (Σ g : CompactGeneratingFamily D,
        ∀ b₁ b₂ : g.carrier, HasSize.{v} (D.le (g.fn b₁) (g.fn b₂))) :=
  equivOfSubsingleton
    (fun hD ↦ truncMap (fun cb ↦ ⟨cb.toGeneratingFamily, order_small_on_basis cb.toBasis⟩)
      hD.hasCompactBasis)
    (fun hg ↦ ⟨truncMap (fun ⟨g, hsmall⟩ ↦ compactBasis_of_generating_of_leSmall g hsmall) hg⟩)

/-- For any locally small `V`-dcpo `D`, algebraicity is equivalent to the existence of a compact
generating family. -/
@[constructive_zf]
def algebraic_criterion_of_locallySmall {D : DCPO.{v, u, t}} (hls : IsLocallySmall D) :
    IsAlgebraicDcpo D ≃ Trunc (CompactGeneratingFamily D) :=
  equivOfSubsingleton
    (fun hD ↦ truncMap CompactBasis.toGeneratingFamily hD.hasCompactBasis)
    (fun hg ↦ ⟨truncMap (fun g ↦ compactBasis_of_generating_of_locallySmall g hls) hg⟩)

/-! ### Constructive subsingleton elimination and resizing forms of the algebraic criterion -/

/-- Under propositional extensionality `TypePropExt.{u}`, an inhabited subsingleton type in
universe `u` can be extracted constructively from `Nonempty P` via `Eq.rec`. -/
@[constructive_zf]
def subsingleton_of_nonempty (hpe : TypePropExt.{u}) {P : Type u} [Subsingleton P]
    (h : Nonempty P) : P := by
  have heq : P = PUnit.{u + 1} := Nonempty.elim h fun p ↦
    hpe.carrier_eq (fun _ ↦ PUnit.unit) (fun _ ↦ p)
  exact heq.symm ▸ PUnit.unit

/-- Type-valued propositional resizing from universe `a` to universe `b`, associating a small
representative in `Type b` directly to each proposition in `UProp.{a}`. -/
structure PropResizingMap.{a, b} : Type (max (a + 1) (b + 1)) where
  /-- Assigns a `b`-sized equivalent representative to each proposition in `UProp.{a}`. -/
  resize : ∀ P : UProp.{a}, HasSize.{b} P.carrier

/-- Type-valued propositional resizing implies `PropResizing`. -/
@[constructive_zf]
theorem PropResizingMap.toPropResizing (hpr : PropResizingMap.{t, v}) : PropResizing.{t, v} := by
  rw [propResizing_def]
  exact fun P ↦ ⟨hpr.resize P⟩

/-- Under `TypePropExt.{v}`, truncated propositional resizing yields `PropResizingMap.{t, v}`. -/
@[constructive_zf]
def PropResizingMap.ofTrunc (hpe : TypePropExt.{v})
    (hpr : ∀ P : UProp.{t}, Trunc (HasSize.{v} P.carrier)) : PropResizingMap.{t, v} where
  resize P :=
    have : Subsingleton (HasSize.{v} P.carrier) := HasSize.subsingleton hpe
    truncRecSubsingleton (hpr P) id

/-- Under propositional extensionality at universes `v` and `max (v + 1) t`, `PropResizing.{t, v}`
yields `PropResizingMap.{t, v}` constructively without `Classical.choice`. -/
@[constructive_zf]
def PropResizingMap.ofPropResizing (hpe_v : TypePropExt.{v})
    (hpe_hi : TypePropExt.{max (v + 1) t}) (hpr : PropResizing.{t, v}) :
    PropResizingMap.{t, v} where
  resize P :=
    have : Subsingleton (HasSize.{v} P.carrier) := HasSize.subsingleton hpe_v
    have hpr' : ∀ Q : UProp.{t}, Nonempty (HasSize.{v} Q.carrier) := propResizing_def ▸ hpr
    subsingleton_of_nonempty hpe_hi (hpr' P)

/-- Under `PropResizingMap.{t, v}`, every `DCPO.{v, u, t}` is locally small. -/
@[constructive_zf]
def locallySmall_of_propResizingMap (hpr : PropResizingMap.{t, v}) (D : DCPO.{v, u, t}) :
    IsLocallySmall D :=
  IsLocallySmall.ofHasSize fun x y ↦ hpr.resize (UProp.mk' (D.le x y))

/-- Under type-valued propositional resizing `PropResizingMap.{t, v}`, algebraicity is equivalent
to having a compact generating family for an arbitrary `D : DCPO.{v, u, t}`. -/
@[constructive_zf]
def algebraic_criterion_of_propResizingMap {D : DCPO.{v, u, t}}
    (hpr : PropResizingMap.{t, v}) :
    IsAlgebraicDcpo D ≃ Trunc (CompactGeneratingFamily D) :=
  algebraic_criterion_of_locallySmall (locallySmall_of_propResizingMap hpr D)

/-- Under an inhabited `PropResizingMap.{t, v}`, an arbitrary `D : DCPO.{v, u, t}` is algebraic if
and only if it admits a compact generating family. -/
@[constructive_zf]
theorem algebraic_criterion_of_propResizing_nonempty {D : DCPO.{v, u, t}}
    (hpr : Nonempty PropResizingMap.{t, v}) :
    Nonempty (IsAlgebraicDcpo D) ↔ Nonempty (CompactGeneratingFamily D) := by
  constructor
  · rintro ⟨hD⟩
    exact trunc_ind_prop (P := fun _ ↦ Nonempty (CompactGeneratingFamily D))
      (fun cb ↦ ⟨cb.toGeneratingFamily⟩) hD.hasCompactBasis
  · rintro ⟨g⟩
    exact Nonempty.elim hpr fun hmap ↦
      ⟨(algebraic_criterion_of_propResizingMap hmap).symm (Trunc.mk g)⟩

/-- Under `TypePropExt.{v}` and truncated propositional resizing, algebraicity is equivalent to
having a compact generating family for any `D : DCPO.{v, u, t}`. -/
@[constructive_zf]
def algebraic_criterion_of_truncPropResizing {D : DCPO.{v, u, t}} (hpe : TypePropExt.{v})
    (hpr : ∀ P : UProp.{t}, Trunc (HasSize.{v} P.carrier)) :
    IsAlgebraicDcpo D ≃ Trunc (CompactGeneratingFamily D) :=
  algebraic_criterion_of_propResizingMap (PropResizingMap.ofTrunc hpe hpr)

/-- Type-level algebraic criterion under `PropResizing.{t, v}` and propositional
extensionality. -/
@[constructive_zf]
def algebraic_criterion_of_propResizing_equiv {D : DCPO.{v, u, t}}
    (hpe_v : TypePropExt.{v}) (hpe_hi : TypePropExt.{max (v + 1) t})
    (hpr : PropResizing.{t, v}) :
    IsAlgebraicDcpo D ≃ Trunc (CompactGeneratingFamily D) :=
  algebraic_criterion_of_propResizingMap (PropResizingMap.ofPropResizing hpe_v hpe_hi hpr)

/-- Under `PropResizing.{t, v}` and propositional extensionality, an arbitrary
`D : DCPO.{v, u, t}` is algebraic if and only if it admits a compact generating family. -/
@[constructive_zf]
theorem algebraic_criterion_of_propResizing {D : DCPO.{v, u, t}}
    (hpe_v : TypePropExt.{v}) (hpe_hi : TypePropExt.{max (v + 1) t})
    (hpr : PropResizing.{t, v}) :
    Nonempty (IsAlgebraicDcpo D) ↔ Nonempty (CompactGeneratingFamily D) :=
  algebraic_criterion_of_propResizing_nonempty
    ⟨PropResizingMap.ofPropResizing hpe_v hpe_hi hpr⟩

/-- Under `TypePropExt.{t}` and propositional impredicativity resizing `UProp.{t}` into universe
`v`, an arbitrary `D : DCPO.{v, u, t}` is algebraic if and only if it has a compact generating
family. -/
@[constructive_zf]
theorem algebraic_criterion_of_propImpredicativity {D : DCPO.{v, u, t}}
    (hpe : TypePropExt.{t}) (hpi : Nonempty (HasSize.{v} UProp.{t})) :
    Nonempty (IsAlgebraicDcpo D) ↔ Nonempty (CompactGeneratingFamily D) := by
  refine algebraic_criterion_of_propResizing_nonempty (Nonempty.elim hpi fun hs ↦ ⟨⟨fun P ↦ ?_⟩⟩)
  refine ⟨UEq.{v} (hs.equiv.symm P) (hs.equiv.symm UProp.true),
    equivOfSubsingleton (fun he ↦ ?_) (fun p ↦ ?_)⟩
  · have hPeq : P = UProp.true := hs.equiv.symm.injective he.eq
    exact (congrArg UProp.carrier hPeq).symm ▸ PUnit.unit
  · have hPeq : P = UProp.true :=
      typePropExt_iff.mp hpe P UProp.true (fun _ ↦ PUnit.unit) (fun _ ↦ p)
    exact UEq.mk (congrArg hs.equiv.symm hPeq)

/-! ### Predicative obstruction for the unrepaired algebraic criterion -/

/-- Carrier of the two-generator `V`-dcpo `dpDCPO hpe P` associated to a proposition
`P : UProp.{t}`: subsingleton types `Q : UProp.{v}` such that `‖Q ⊕ (Q → P)‖` holds (so `Q` is
decidedly above `⊥` or guarded by `P`, ensuring directedness of the two-element generating family).
-/
structure DPElem.{a, b} (P : UProp.{b}) : Type (max (a + 1) b) where
  /-- The underlying small proposition in universe `a`. -/
  prop : UProp.{a}
  /-- Either `prop` holds or `prop` implies `P` (truncated). -/
  cond : Trunc (Sum prop.carrier (prop.carrier → P.carrier))

/-- Equality criterion for `DPElem`: determined by mutual implication of the underlying `UProp.{v}`
carriers under `TypePropExt.{v}`. -/
@[constructive_zf]
theorem DPElem.ext {P : UProp.{t}} (hpe : TypePropExt.{v}) {x y : DPElem.{v, t} P}
    (hxy : x.prop.carrier → y.prop.carrier) (hyx : y.prop.carrier → x.prop.carrier) : x = y := by
  have hprop : x.prop = y.prop := typePropExt_iff.mp hpe x.prop y.prop hxy hyx
  cases x with
  | mk px cx =>
    cases y with
    | mk py cy =>
      cases hprop
      exact congrArg (DPElem.mk px) (Subsingleton.elim cx cy)

/-- Predicative order on `DPElem.{a, b} P` in universe `max a b`: `x ≤ y` iff `x.prop → y.prop`
and `y.prop → ‖x.prop ⊕ P‖`. -/
structure DPLe.{a, b} {P : UProp.{b}} (x y : DPElem.{a, b} P) : Type (max a b) where
  /-- Forward implication on the underlying `UProp.{a}` carriers. -/
  imp : x.prop.carrier → y.prop.carrier
  /-- Reverse witness guarded by `P.carrier`: `y.prop` implies `x.prop` or `P`. -/
  guard : y.prop.carrier → Trunc (Sum x.prop.carrier P.carrier)

/-- `DPLe x y` is proposition-valued (a `Subsingleton`). -/
instance instSubsingletonDPLe {P : UProp.{t}} (x y : DPElem.{v, t} P) :
    Subsingleton (DPLe.{v, t} x y) :=
  ⟨fun ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ ↦ by
    have : Subsingleton y.prop.carrier := y.prop.isProp
    have hf : f₁ = f₂ := funext fun q ↦ Subsingleton.elim (f₁ q) (f₂ q)
    cases hf
    exact congrArg (DPLe.mk f₁) (funext fun q ↦ Subsingleton.elim (g₁ q) (g₂ q))⟩

/-- The bottom element `⊥` of `dpDCPO hpe P`, with underlying proposition `UProp.false`. -/
@[expose, constructive_zf]
def dpFalse.{a, b} (P : UProp.{b}) : DPElem.{a, b} P where
  prop := UProp.false.{a}
  cond := Trunc.mk (Sum.inr PEmpty.elim)

/-- The top element `⊤` of `dpDCPO hpe P`, with underlying proposition `UProp.true`. -/
@[expose, constructive_zf]
def dpTrue.{a, b} (P : UProp.{b}) : DPElem.{a, b} P where
  prop := UProp.true.{a}
  cond := Trunc.mk (Sum.inl PUnit.unit)

/-- `dpFalse P ≤ dpTrue P` is equivalent to `P.carrier`. -/
@[constructive_zf]
def dpLe_false_true_equiv (P : UProp.{t}) :
    DPLe.{v, t} (dpFalse.{v, t} P) (dpTrue.{v, t} P) ≃ P.carrier :=
  have : Subsingleton P.carrier := P.isProp
  equivOfSubsingleton
    (fun h ↦ truncRecSubsingleton (h.guard PUnit.unit) fun s ↦
      match s with
      | Sum.inl e => e.elim
      | Sum.inr p => p)
    (fun p ↦ ⟨PEmpty.elim, fun _ ↦ Trunc.mk (Sum.inr p)⟩)

/-- Underlying poset `(DPElem.{v, t} P, DPLe)` in `Poset.{max (v + 1) t, max v t}`. -/
@[expose, constructive_zf]
def dpPoset (hpe : TypePropExt.{v}) (P : UProp.{t}) :
    Poset.{max (v + 1) t, max v t} where
  carrier := DPElem.{v, t} P
  le := DPLe.{v, t}
  le_isProp := instSubsingletonDPLe
  le_refl _ := ⟨id, fun q ↦ Trunc.mk (Sum.inl q)⟩
  le_antisymm h₁ h₂ := DPElem.ext hpe h₁.imp h₂.imp
  le_trans h₁ h₂ :=
    ⟨fun q ↦ h₂.imp (h₁.imp q), fun qz ↦
      truncRecSubsingleton (h₂.guard qz) fun s ↦
        match s with
        | Sum.inl qy => h₁.guard qy
        | Sum.inr p => Trunc.mk (Sum.inr p)⟩

/-- Constructive supremum of a `V`-directed family `α : I → DPElem.{v, t} P`: the union proposition
`∃ i : I, (α i).prop` satisfies `cond` because `α` is directed (hence inhabited) and any term
with `α j ≤ α k` propagates `P` when `(α k).prop` holds while `(α j).prop` fails. -/
@[expose, constructive_zf]
def dpSup (hpe : TypePropExt.{v}) (P : UProp.{t}) {I : Type v}
    (α : I → DPElem.{v, t} P) (hdir : IsDirected (P := dpPoset hpe P) α) :
    DPElem.{v, t} P where
  prop := UProp.exists (fun i : I ↦ (α i).prop.carrier)
  cond :=
    truncRecSubsingleton hdir.inhabited fun i₀ ↦
      truncRecSubsingleton (α i₀).cond fun s₀ ↦
        match s₀ with
        | Sum.inl h₀ => Trunc.mk (Sum.inl (Trunc.mk ⟨i₀, h₀⟩))
        | Sum.inr h₀P =>
          Trunc.mk (Sum.inr fun hex ↦
            have : Subsingleton P.carrier := P.isProp
            truncRecSubsingleton hex fun ⟨j, hj⟩ ↦
              truncRecSubsingleton (hdir.dir i₀ j) fun ⟨_, hi₀k, hjk⟩ ↦
                truncRecSubsingleton (hi₀k.guard (hjk.imp hj)) fun s ↦
                  match s with
                  | Sum.inl h₀ => h₀P h₀
                  | Sum.inr p => p)

/-- `dpSup` is the supremum of any directed family in `dpPoset hpe P`. -/
@[constructive_zf]
def dpSup_isSup (hpe : TypePropExt.{v}) (P : UProp.{t}) {I : Type v}
    (α : I → DPElem.{v, t} P) (hdir : IsDirected (P := dpPoset hpe P) α) :
    IsSup (P := dpPoset hpe P) α (dpSup hpe P α hdir) where
  isUB :=
    ⟨fun i ↦
      { imp := fun hi ↦ Trunc.mk ⟨i, hi⟩
        guard := fun hex ↦ truncRecSubsingleton hex fun ⟨j, hj⟩ ↦
          truncRecSubsingleton (hdir.dir i j) fun ⟨_, hik, hjk⟩ ↦
            hik.guard (hjk.imp hj) }⟩
  least u hu :=
    { imp := fun hex ↦
        have : Subsingleton u.prop.carrier := u.prop.isProp
        truncRecSubsingleton hex fun ⟨i, hi⟩ ↦ (hu.ub i).imp hi
      guard := fun huq ↦ truncRecSubsingleton hdir.inhabited fun i₀ ↦
        truncMap (fun s ↦
          match s with
          | Sum.inl hi₀ => Sum.inl (Trunc.mk ⟨i₀, hi₀⟩)
          | Sum.inr p => Sum.inr p) ((hu.ub i₀).guard huq) }

/-- The `V`-dcpo `dpDCPO hpe P : DCPO.{v, max (v + 1) t, max v t}` associated to `P : UProp.{t}`.
-/
@[expose, constructive_zf]
def dpDCPO (hpe : TypePropExt.{v}) (P : UProp.{t}) :
    DCPO.{v, max (v + 1) t, max v t} where
  toPoset := dpPoset hpe P
  sup α hdir := dpSup hpe P α hdir
  isSup_sup α hdir := dpSup_isSup hpe P α hdir

/-- Both generators `dpFalse P` and `dpTrue P` are compact in `dpDCPO hpe P`. -/
@[constructive_zf]
def dpFalse_isCompact (hpe : TypePropExt.{v}) (P : UProp.{t}) :
    IsCompact (D := dpDCPO hpe P) (dpFalse.{v, t} P) where
  below_dir _ hdir hle :=
    truncMap (fun i ↦ ⟨i, PEmpty.elim, fun hq ↦ hle.guard (Trunc.mk ⟨i, hq⟩)⟩) hdir.inhabited

/-- `dpTrue P` is compact in `dpDCPO hpe P`. -/
@[constructive_zf]
def dpTrue_isCompact (hpe : TypePropExt.{v}) (P : UProp.{t}) :
    IsCompact (D := dpDCPO hpe P) (dpTrue.{v, t} P) where
  below_dir _ _ hle :=
    truncMap (fun ⟨i, hi⟩ ↦ ⟨i, fun _ ↦ hi, fun _ ↦ Trunc.mk (Sum.inl PUnit.unit)⟩)
      (hle.imp PUnit.unit)

/-- Two-element compact generating map `ULift.{v} Bool → dpDCPO hpe P` sending `false ↦ dpFalse P`
and `true ↦ dpTrue P`. -/
@[expose, constructive_zf]
def dpGenMap (P : UProp.{t}) : ULift.{v} Bool → DPElem.{v, t} P
  | ⟨false⟩ => dpFalse.{v, t} P
  | ⟨true⟩ => dpTrue.{v, t} P

/-- `dpDCPO hpe P` unconditionally admits the two-element `CompactGeneratingFamily` on
`ULift.{v} Bool` (without requiring `P` to have size `v`). -/
@[expose, constructive_zf]
def dpDCPO_generatingFamily (hpe : TypePropExt.{v}) (P : UProp.{t}) :
    CompactGeneratingFamily (dpDCPO hpe P) where
  carrier := ULift.{v} Bool
  fn := dpGenMap P
  compact b := by
    cases b with
    | up bb =>
      cases bb
      · exact dpFalse_isCompact hpe P
      · exact dpTrue_isCompact hpe P
  directed_sup x :=
    truncRecSubsingleton x.cond fun s ↦
      match s with
      | Sum.inl hx =>
        let α : PUnit.{v + 1} → ULift.{v} Bool := fun _ ↦ ULift.up true
        have hdir : IsDirected (P := (dpDCPO hpe P).toPoset) (dpGenMap P ∘ α) :=
          { inhabited := Trunc.mk PUnit.unit
            dir := fun _ _ ↦ Trunc.mk ⟨PUnit.unit, (dpDCPO hpe P).le_refl _,
              (dpDCPO hpe P).le_refl _⟩ }
        have hsup : IsSup (P := (dpDCPO hpe P).toPoset) (dpGenMap P ∘ α) x :=
          { isUB := ⟨fun _ ↦ ⟨fun _ ↦ hx, fun _ ↦ Trunc.mk (Sum.inl PUnit.unit)⟩⟩
            least := fun u hu ↦
              ⟨fun _ ↦ (hu.ub PUnit.unit).imp PUnit.unit,
               fun _ ↦ Trunc.mk (Sum.inl hx)⟩ }
        Trunc.mk ⟨PUnit.{v + 1}, α, hdir, hsup⟩
      | Sum.inr hxP =>
        let I := PUnit.{v + 1} ⊕ x.prop.carrier
        let α : I → ULift.{v} Bool := fun i ↦
          match i with
          | Sum.inl _ => ULift.up false
          | Sum.inr _ => ULift.up true
        have hdir : IsDirected (P := (dpDCPO hpe P).toPoset) (dpGenMap P ∘ α) :=
          { inhabited := Trunc.mk (Sum.inl PUnit.unit)
            dir := fun i j ↦
              match i, j with
              | Sum.inl _, Sum.inl _ =>
                Trunc.mk ⟨Sum.inl PUnit.unit, (dpDCPO hpe P).le_refl _, (dpDCPO hpe P).le_refl _⟩
              | Sum.inl _, Sum.inr hx =>
                Trunc.mk ⟨Sum.inr hx, (dpLe_false_true_equiv P).symm (hxP hx),
                  (dpDCPO hpe P).le_refl _⟩
              | Sum.inr hx, Sum.inl _ =>
                Trunc.mk ⟨Sum.inr hx, (dpDCPO hpe P).le_refl _,
                  (dpLe_false_true_equiv P).symm (hxP hx)⟩
              | Sum.inr hx, Sum.inr _ =>
                Trunc.mk ⟨Sum.inr hx, (dpDCPO hpe P).le_refl _, (dpDCPO hpe P).le_refl _⟩ }
        have hsup : IsSup (P := (dpDCPO hpe P).toPoset) (dpGenMap P ∘ α) x :=
          { isUB :=
              ⟨fun i ↦
                match i with
                | Sum.inl _ => ⟨PEmpty.elim, fun hx ↦ Trunc.mk (Sum.inr (hxP hx))⟩
                | Sum.inr hx => ⟨fun _ ↦ hx, fun _ ↦ Trunc.mk (Sum.inl PUnit.unit)⟩⟩
            least := fun u hu ↦
              ⟨fun hx ↦ (hu.ub (Sum.inr hx)).imp PUnit.unit,
               fun huq ↦ truncMap (fun s ↦
                 match s with
                 | Sum.inl e => e.elim
                 | Sum.inr p => Sum.inr p) ((hu.ub (Sum.inl PUnit.unit)).guard huq)⟩ }
        Trunc.mk ⟨I, α, hdir, hsup⟩

/-- Predicative obstruction (type-level): if every `DCPO.{v, max (v + 1) t, max v t}` admitting a
`CompactGeneratingFamily` were algebraic, then under `TypePropExt.{v}` every proposition
`P : UProp.{t}` would have size `v` (`PropResizingMap.{t, v}`). -/
@[constructive_zf]
def unrepaired_algebraic_criterion_implies_propResizingMap (hpe : TypePropExt.{v})
    (hcrit : ∀ D : DCPO.{v, max (v + 1) t, max v t},
      CompactGeneratingFamily D → IsAlgebraicDcpo D) :
    PropResizingMap.{t, v} where
  resize P :=
    have : Subsingleton (HasSize.{v} P.carrier) := HasSize.subsingleton hpe
    truncRecSubsingleton (hcrit (dpDCPO hpe P) (dpDCPO_generatingFamily hpe P)).hasCompactBasis
      fun cb ↦
        have hls := basis_implies_locallySmall hpe cb.toBasis
        have hs := hls.toHasSize (dpFalse.{v, t} P) (dpTrue.{v, t} P)
        ⟨hs.small, hs.equiv.trans (dpLe_false_true_equiv P)⟩

/-- Predicative obstruction (`Prop`-level): the unrepaired two-clause algebraic criterion for
arbitrary `DCPO.{v, max (v + 1) t, max v t}` implies propositional resizing `PropResizing.{t, v}`
under `TypePropExt.{v}`. -/
@[constructive_zf]
theorem unrepaired_algebraic_criterion_implies_propResizing (hpe : TypePropExt.{v})
    (hcrit : ∀ D : DCPO.{v, max (v + 1) t, max v t},
      CompactGeneratingFamily D → IsAlgebraicDcpo D) :
    PropResizing.{t, v} :=
  (unrepaired_algebraic_criterion_implies_propResizingMap hpe hcrit).toPropResizing

/-! ### Algebraicity of the lifting dcpo -/

/-- The basis map `[⊥, η_X] : 1_u + X → ℒ_u(X)` for the lifting dcpo. -/
@[expose, constructive_zf]
def liftingBasisMap {X : Type u} (hpe : TypePropExt.{u}) :
    PUnit.{u + 1} ⊕ X → (liftingDCPO hpe X).carrier
  | Sum.inl _ => (liftingDCPO_isPointed hpe X).bot
  | Sum.inr x => liftingEta x

/-- Evaluation of `liftingBasisMap` on the left summand yields `⊥`. -/
@[simp, constructive_zf]
theorem liftingBasisMap_inl {X : Type u} (hpe : TypePropExt.{u}) (u : PUnit.{u + 1}) :
    liftingBasisMap hpe (Sum.inl u) = (liftingDCPO_isPointed hpe X).bot := by
  rfl

/-- Evaluation of `liftingBasisMap` on the right summand yields `liftingEta`. -/
@[simp, constructive_zf]
theorem liftingBasisMap_inr {X : Type u} (hpe : TypePropExt.{u}) (x : X) :
    liftingBasisMap hpe (Sum.inr x) = liftingEta x := by
  rfl

/-- Compact generating family for the lifting dcpo `liftingDCPO hpe X`. -/
@[expose, constructive_zf]
def liftingGeneratingFamily (hpe : TypePropExt.{u}) (X : Type u) :
    CompactGeneratingFamily (liftingDCPO hpe X) where
  carrier := PUnit.{u + 1} ⊕ X
  fn := liftingBasisMap hpe
  compact b :=
    match b with
    | Sum.inl _ => liftingBot_isCompact hpe X
    | Sum.inr x => liftingEta_isCompact hpe x
  directed_sup l := by
    let α : PUnit.{u + 1} ⊕ l.dom.carrier → PUnit.{u + 1} ⊕ X := Sum.map id l.val
    let aug := subsingletonAugFamily (liftingDCPO_isPointed hpe X) l.dom
      (fun p ↦ liftingEta (l.val p))
    have hfam : aug = liftingBasisMap hpe ∘ α := funext fun s ↦ by
      cases s <;> rfl
    have hdirAug : IsDirected (P := (liftingDCPO hpe X).toPoset) aug :=
      isDirected_subsingletonAugFamily (liftingDCPO_isPointed hpe X) l.dom
        (fun p ↦ liftingEta (l.val p))
    have hdir : IsDirected (P := (liftingDCPO hpe X).toPoset) (liftingBasisMap hpe ∘ α) :=
      hfam ▸ hdirAug
    have hsupAug : IsSup (P := (liftingDCPO hpe X).toPoset) aug l :=
      ((liftingDCPO hpe X).isSup_sup aug hdirAug).of_eq (lifting_element_as_sup hpe l).symm
    have hsup : IsSup (P := (liftingDCPO hpe X).toPoset) (liftingBasisMap hpe ∘ α) l :=
      hfam ▸ hsupAug
    exact Trunc.mk ⟨PUnit.{u + 1} ⊕ l.dom.carrier, α, hdir, hsup⟩

/-- The compact basis `[⊥, η_X] : 1_u + X → ℒ_u(X)` for the lifting dcpo. -/
@[expose, constructive_zf]
def liftingCompactBasis (hpe : TypePropExt.{u}) (X : Type u) :
    CompactBasis (liftingDCPO hpe X) :=
  compactBasis_of_generating_of_locallySmall (liftingGeneratingFamily hpe X)
    (liftingDCPO_isLocallySmall hpe X)

/-- The carrier of `liftingCompactBasis` is `PUnit.{u + 1} ⊕ X`. -/
@[simp, constructive_zf]
theorem liftingCompactBasis_carrier (hpe : TypePropExt.{u}) (X : Type u) :
    (liftingCompactBasis hpe X).toBasis.carrier = (PUnit.{u + 1} ⊕ X) := by
  rfl

/-- The basis map of `liftingCompactBasis` is `liftingBasisMap hpe`. -/
@[constructive_zf]
theorem liftingCompactBasis_fn (hpe : TypePropExt.{u}) (X : Type u) :
    (liftingCompactBasis hpe X).toBasis.fn = liftingBasisMap hpe := by
  rfl

/-- The lifting dcpo `liftingDCPO hpe X` is algebraic. -/
@[constructive_zf]
def lifting_is_algebraic (hpe : TypePropExt.{u}) (X : Type u) :
    IsAlgebraicDcpo (liftingDCPO hpe X) :=
  ⟨Trunc.mk (liftingCompactBasis hpe X)⟩

/-! ### Algebraicity of the powerset dcpo -/

/-- Compact generating family for the powerset dcpo `powersetDCPO hpe X`, indexed by `List X`. -/
@[expose, constructive_zf]
def powersetGeneratingFamily (hpe : TypePropExt.{u}) (X : Type u) :
    CompactGeneratingFamily (powersetDCPO hpe X) where
  carrier := List X
  fn := listToSubset
  compact l := listToSubset_isCompact hpe l
  directed_sup A := by
    let α : List (Powerset.TotalType A) → List X := List.map Powerset.TotalType.val
    have hfam : powersetListFamily A = listToSubset ∘ α :=
      funext (powersetListFamily_apply A)
    have hdir0 : IsDirected (P := (powersetDCPO hpe X).toPoset) (powersetListFamily A) :=
      isDirected_powersetListFamily hpe A
    have hdir : IsDirected (P := (powersetDCPO hpe X).toPoset) (listToSubset ∘ α) :=
      hfam ▸ hdir0
    have hsup0 : IsSup (P := (powersetDCPO hpe X).toPoset) (powersetListFamily A) A :=
      ((powersetDCPO hpe X).isSup_sup (powersetListFamily A) hdir0).of_eq
        (powerset_eq_sup_list hpe A).symm
    have hsup : IsSup (P := (powersetDCPO hpe X).toPoset) (listToSubset ∘ α) A :=
      hfam ▸ hsup0
    exact Trunc.mk ⟨List (Powerset.TotalType A), α, hdir, hsup⟩

/-- The compact basis `listToSubset : List X → 𝒫_u(X)` for the powerset dcpo. -/
@[expose, constructive_zf]
def powersetCompactBasis (hpe : TypePropExt.{u}) (X : Type u) :
    CompactBasis (powersetDCPO hpe X) :=
  compactBasis_of_generating_of_locallySmall (powersetGeneratingFamily hpe X)
    (powersetDCPO_isLocallySmall hpe X)

/-- The carrier of `powersetCompactBasis` is `List X`. -/
@[simp, constructive_zf]
theorem powersetCompactBasis_carrier (hpe : TypePropExt.{u}) (X : Type u) :
    (powersetCompactBasis hpe X).toBasis.carrier = List X := by
  rfl

/-- The basis map of `powersetCompactBasis` is `listToSubset`. -/
@[constructive_zf]
theorem powersetCompactBasis_fn (hpe : TypePropExt.{u}) (X : Type u) :
    (powersetCompactBasis hpe X).toBasis.fn = listToSubset := by
  rfl

/-- The powerset dcpo `powersetDCPO hpe X` is algebraic. -/
@[constructive_zf]
def powerset_is_algebraic (hpe : TypePropExt.{u}) (X : Type u) :
    IsAlgebraicDcpo (powersetDCPO hpe X) :=
  ⟨Trunc.mk (powersetCompactBasis hpe X)⟩

/-! ### Concrete algebraic dcpo `propDCPO` and constructive compactness characterization -/

/-- The two-element basis map `Bool → propDCPO.carrier` sending `false` to `⊥` and `true` to `⊤`.
-/
@[expose, constructive_zf]
def propDCPOBasisMap : Bool → propDCPO.carrier
  | false => ULift.up False
  | true => ULift.up True

/-- `propDCPOBasisMap false` is `ULift.up False`. -/
@[simp, constructive_zf]
theorem propDCPOBasisMap_false : propDCPOBasisMap false = ULift.up False := by
  rfl

/-- `propDCPOBasisMap true` is `ULift.up True`. -/
@[simp, constructive_zf]
theorem propDCPOBasisMap_true : propDCPOBasisMap true = ULift.up True := by
  rfl

/-- Any strict inequality `a < b` with `b` compact in a `V`-dcpo constructively yields large
elimination of `Nonempty` into every subsingleton type in universe `v`. -/
@[constructive_zf]
def nontrivial_compact_implies_subsingleton_elim {D : DCPO.{v, u, t}} {a b : D.carrier}
    (hab : D.le a b) (hba : D.le b a → False) (hb : IsCompact b)
    {P : Type v} [Subsingleton P] (h : Nonempty P) : P := by
  let fam (Q : UProp.{v}) : PUnit.{v + 1} ⊕ Q.carrier → D.carrier
    | Sum.inl _ => a
    | Sum.inr _ => b
  have hdir : ∀ Q : UProp.{v}, IsDirected (P := D.toPoset) (fam Q) := fun Q ↦
    { inhabited := Trunc.mk (Sum.inl PUnit.unit)
      dir := fun i j ↦
        match i, j with
        | Sum.inl _, Sum.inl _ => Trunc.mk ⟨Sum.inl PUnit.unit, D.le_refl a, D.le_refl a⟩
        | Sum.inl _, Sum.inr q => Trunc.mk ⟨Sum.inr q, hab, D.le_refl b⟩
        | Sum.inr q, Sum.inl _ => Trunc.mk ⟨Sum.inr q, D.le_refl b, hab⟩
        | Sum.inr q₁, Sum.inr _ => Trunc.mk ⟨Sum.inr q₁, D.le_refl b, D.le_refl b⟩ }
  let s (Q : UProp.{v}) : D.carrier := D.sup (fam Q) (hdir Q)
  have hseq : s (UProp.mk' P) = s UProp.true := Nonempty.elim h fun p ↦
    D.le_antisymm
      (D.sup_le (fam (UProp.mk' P)) (hdir (UProp.mk' P)) fun i ↦
        match i with
        | Sum.inl _ => D.le_sup (fam UProp.true) (hdir UProp.true) (Sum.inl PUnit.unit)
        | Sum.inr _ => D.le_sup (fam UProp.true) (hdir UProp.true) (Sum.inr PUnit.unit))
      (D.sup_le (fam UProp.true) (hdir UProp.true) fun i ↦
        match i with
        | Sum.inl _ => D.le_sup (fam (UProp.mk' P)) (hdir (UProp.mk' P)) (Sum.inl PUnit.unit)
        | Sum.inr _ => D.le_sup (fam (UProp.mk' P)) (hdir (UProp.mk' P)) (Sum.inr p))
  have hb_true : D.le b (s UProp.true) :=
    D.le_sup (fam UProp.true) (hdir UProp.true) (Sum.inr PUnit.unit)
  have hb_P : D.le b (s (UProp.mk' P)) := hseq.symm ▸ hb_true
  exact truncRecSubsingleton (hb.below_dir (fam (UProp.mk' P)) (hdir (UProp.mk' P)) hb_P)
    fun ⟨i, hi⟩ ↦
      match i, hi with
      | Sum.inl _, hba' => False.elim (hba hba')
      | Sum.inr p, _ => p

/-- Subsingleton elimination of `Nonempty` at universe `0` implies compactness of `ULift.up True`
in `propDCPO`. -/
@[constructive_zf]
def propDCPO_true_isCompact_of_subsingleton_elim
    (hs : ∀ (P : Type 0) [Subsingleton P], Nonempty P → P) :
    IsCompact (D := propDCPO) (ULift.up True) where
  below_dir {I} α _ hle :=
    have hex : ∃ i : I, (α i).down := hle.down.down trivial
    have hne : Nonempty (Trunc (Σ i : I, PLift (α i).down)) :=
      Exists.elim hex fun i hi ↦ ⟨Trunc.mk ⟨i, PLift.up hi⟩⟩
    truncMap (fun ⟨i, hi⟩ ↦ ⟨i, ⟨⟨fun _ ↦ hi.down⟩⟩⟩)
      (hs (Trunc (Σ i : I, PLift (α i).down)) hne)

/-- Compactness of `ULift.up True` in `propDCPO` is constructively equivalent to subsingleton
elimination of `Nonempty` in `Type 0`. -/
@[constructive_zf]
def propDCPO_true_isCompact_equiv_subsingleton_elim :
    IsCompact (D := propDCPO) (ULift.up True) ≃
      (∀ (P : Type 0) [Subsingleton P], Nonempty P → P) :=
  have : Subsingleton (IsCompact (D := propDCPO) (ULift.up True)) :=
    instSubsingletonIsCompact (D := propDCPO) (ULift.up True)
  have : Subsingleton (∀ (P : Type 0) [Subsingleton P], Nonempty P → P) :=
    ⟨fun f g ↦ funext fun P ↦ funext fun _ ↦ funext fun h ↦ Subsingleton.elim (f P h) (g P h)⟩
  equivOfSubsingleton
    (fun hb _ _ h ↦
      nontrivial_compact_implies_subsingleton_elim (D := propDCPO)
        (a := ULift.up False) (b := ULift.up True)
        ⟨⟨False.elim⟩⟩ (fun htf ↦ htf.down.down trivial) hb h)
    propDCPO_true_isCompact_of_subsingleton_elim

/-- Even continuity of `propDCPO` constructively implies the existence of subsingleton elimination
for `Nonempty` in `Type 0`. -/
@[constructive_zf]
theorem propDCPO_isContinuous_implies_nonempty_subsingleton_elim
    (h : IsContinuousDcpo propDCPO) :
    Nonempty (∀ (P : Type 0) [Subsingleton P], Nonempty P → P) := by
  refine trunc_ind_prop
    (P := fun _ ↦ Nonempty (∀ (P : Type 0) [Subsingleton P], Nonempty P → P))
    (fun β ↦ ?_) h.hasBasis
  refine trunc_ind_prop
    (P := fun _ ↦ Nonempty (∀ (P : Type 0) [Subsingleton P], Nonempty P → P))
    (fun af ↦ ?_) (β.approx (ULift.up True))
  have hsup : propDCPO.sup (β.fn ∘ af.fam) af.directed = ULift.up True :=
    propDCPO.sup_eq_of_isSup af.directed af.isSup
  have hex : ∃ i : af.idx, (β.fn (af.fam i)).down := by
    have htr : (propDCPO.sup (β.fn ∘ af.fam) af.directed).down := hsup.symm ▸ trivial
    exact htr
  rcases hex with ⟨i, hi⟩
  have heq : β.fn (af.fam i) = ULift.up True :=
    congrArg ULift.up (propext ⟨fun _ ↦ trivial, fun _ ↦ hi⟩)
  have hcomp : IsCompact (D := propDCPO) (ULift.up True) := by
    have hwb := af.wayBelow i
    rw [heq] at hwb
    exact hwb
  exact ⟨propDCPO_true_isCompact_equiv_subsingleton_elim hcomp⟩

/-- Algebraicity of `propDCPO` constructively implies the existence of subsingleton elimination
for `Nonempty` in `Type 0`. -/
@[constructive_zf]
theorem propDCPO_isAlgebraic_implies_nonempty_subsingleton_elim
    (h : IsAlgebraicDcpo propDCPO) :
    Nonempty (∀ (P : Type 0) [Subsingleton P], Nonempty P → P) :=
  propDCPO_isContinuous_implies_nonempty_subsingleton_elim h.isContinuousDcpo

/-- The bottom element `ULift.up False` is unconditionally compact in `propDCPO`. -/
@[constructive_zf]
def propDCPO_false_isCompact : IsCompact (D := propDCPO) (ULift.up False) :=
  bot_isCompact propDCPO_isPointed

/-- Under `TypePropExt.{0}`, `ULift.up True` is compact in `propDCPO`. -/
@[constructive_zf]
def propDCPO_true_isCompact (hpe : TypePropExt.{0}) :
    IsCompact (D := propDCPO) (ULift.up True) :=
  propDCPO_true_isCompact_of_subsingleton_elim fun _ _ h ↦ subsingleton_of_nonempty hpe h

/-- Compact generating family for `propDCPO` from subsingleton elimination of `Nonempty`. -/
@[expose, constructive_zf]
def propDCPO_generatingFamily_of_subsingleton_elim
    (hs : ∀ (P : Type 0) [Subsingleton P], Nonempty P → P) :
    CompactGeneratingFamily propDCPO where
  carrier := Bool
  fn := propDCPOBasisMap
  compact b :=
    match b with
    | false => propDCPO_false_isCompact
    | true => propDCPO_true_isCompact_of_subsingleton_elim hs
  directed_sup p := by
    let α : PUnit.{1} ⊕ PLift p.down → Bool
      | Sum.inl _ => false
      | Sum.inr _ => true
    have hdir : IsDirected (P := propDCPO.toPoset) (propDCPOBasisMap ∘ α) :=
      { inhabited := Trunc.mk (Sum.inl PUnit.unit)
        dir := fun i j ↦
          match i, j with
          | Sum.inl _, Sum.inl _ => Trunc.mk ⟨Sum.inl PUnit.unit, ⟨⟨id⟩⟩, ⟨⟨id⟩⟩⟩
          | Sum.inl _, Sum.inr hp => Trunc.mk ⟨Sum.inr hp, ⟨⟨False.elim⟩⟩, ⟨⟨id⟩⟩⟩
          | Sum.inr hp, Sum.inl _ => Trunc.mk ⟨Sum.inr hp, ⟨⟨id⟩⟩, ⟨⟨False.elim⟩⟩⟩
          | Sum.inr hp, Sum.inr _ => Trunc.mk ⟨Sum.inr hp, ⟨⟨id⟩⟩, ⟨⟨id⟩⟩⟩ }
    have hsup : IsSup (P := propDCPO.toPoset) (propDCPOBasisMap ∘ α) p :=
      { isUB := ⟨fun s ↦
          match s with
          | Sum.inl _ => ⟨⟨False.elim⟩⟩
          | Sum.inr hp => ⟨⟨fun _ ↦ hp.down⟩⟩⟩
        least := fun q hq ↦
          ⟨⟨fun hp ↦ (hq.ub (Sum.inr (PLift.up hp))).down.down trivial⟩⟩ }
    exact Trunc.mk ⟨PUnit.{1} ⊕ PLift p.down, α, hdir, hsup⟩

/-- Two-element compact basis for `propDCPO` from subsingleton elimination of `Nonempty`. -/
@[expose, constructive_zf]
def propDCPO_compactBasis_of_subsingleton_elim
    (hs : ∀ (P : Type 0) [Subsingleton P], Nonempty P → P) :
    CompactBasis propDCPO :=
  compactBasis_of_generating_of_locallySmall
    (propDCPO_generatingFamily_of_subsingleton_elim hs) propDCPO_isLocallySmall

/-- Two-element compact basis for the nontrivial dcpo `propDCPO` under `TypePropExt.{0}`. -/
@[expose, constructive_zf]
def propDCPO_compactBasis (hpe : TypePropExt.{0}) : CompactBasis propDCPO :=
  propDCPO_compactBasis_of_subsingleton_elim fun _ _ h ↦ subsingleton_of_nonempty hpe h

/-- The carrier of `propDCPO_compactBasis` is `Bool`. -/
@[simp, constructive_zf]
theorem propDCPO_compactBasis_carrier (hpe : TypePropExt.{0}) :
    (propDCPO_compactBasis hpe).toBasis.carrier = Bool := by
  rfl

/-- The basis map of `propDCPO_compactBasis` is `propDCPOBasisMap`. -/
@[constructive_zf]
theorem propDCPO_compactBasis_fn (hpe : TypePropExt.{0}) :
    (propDCPO_compactBasis hpe).toBasis.fn = propDCPOBasisMap := by
  rfl

/-- The nontrivial dcpo `propDCPO` is algebraic under `TypePropExt.{0}`. -/
@[constructive_zf]
def propDCPO_isAlgebraic (hpe : TypePropExt.{0}) : IsAlgebraicDcpo propDCPO :=
  ⟨Trunc.mk (propDCPO_compactBasis hpe)⟩

end Papers.arxiv_2008_01422

end
