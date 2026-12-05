module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioele Zardini, David I. Spivak, Andrea
   Censi, Emilio Frazzoli, "A Compositional Sheaf-Theoretic Framework for Event-Based Systems
   (Extended Version)", arXiv:2005.04715 (v1), https://arxiv.org/abs/2005.04715v1, DOI:
   https://doi.org/10.4204/EPTCS.333.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.CategoryTheory.Types.Basic

import Mathlib.Basic.NNReal.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# The Category of Continuous Intervals and $\mathsf{Int}$-Sheaves

This module formalizes Chapter 2 (Background, Sections 2.1–2.2) and the corresponding Appendix
sections of G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A Compositional Sheaf-Theoretic
Framework for Event-Based Systems (Extended Version)* (`arXiv:2005.04715v1`), under standard Lean
axioms.

It defines the small category `IntervalCat` ($\mathsf{Int}$) of non-negative real durations and
phase-shifted interval inclusions, $\mathsf{Int}$-presheaves `IntPresheaf`, compatibility and
unique gluing (`IsIntSheaf`), the category of $\mathsf{Int}$-sheaves `IntSheaf`
($\widetilde{\mathsf{Int}}$), its initial and terminal objects, closure under all small limits (in
particular finite limits, pullbacks, equalizers, and finite products), and its chosen cartesian
(and symmetric) monoidal structure.

## Main declarations

* `Papers.arxiv_2005_04715.IntervalCat`, `Papers.arxiv_2005_04715.IntervalHom`,
  `Papers.arxiv_2005_04715.IntervalCat.instSmallCategory`: the category $\mathsf{Int}$ of
  continuous intervals, with explicit unitality, associativity, and a witness
  `Papers.arxiv_2005_04715.IntervalCat.not_subsingleton_hom` showing $\mathsf{Int}$ is not a
  poset.
* `Papers.arxiv_2005_04715.IntPresheaf`, `Papers.arxiv_2005_04715.IntPresheaf.restrict`,
  `Papers.arxiv_2005_04715.IntPresheaf.Compatible`: $\mathsf{Int}$-presheaves, restriction maps
  along $\mathrm{Ph}_a$, and endpoint compatibility.
* `Papers.arxiv_2005_04715.IsIntSheaf`, `Papers.arxiv_2005_04715.isIntSheafProp`,
  `Papers.arxiv_2005_04715.IntSheaf`, `Papers.arxiv_2005_04715.IntSheaf.glue`: the sheaf
  property, full subcategory $\widetilde{\mathsf{Int}}$, and unique gluing API, plus
  `Papers.arxiv_2005_04715.IntPresheaf.exists_not_isIntSheaf` separating presheaves from sheaves.
* `Papers.arxiv_2005_04715.IntSheaf.terminal`, `Papers.arxiv_2005_04715.IntSheaf.initial`:
  terminal and initial $\mathsf{Int}$-sheaves.
* `Papers.arxiv_2005_04715.IntSheaf.instIsClosedUnderLimitsOfShape`,
  `Papers.arxiv_2005_04715.IntSheaf.instIsClosedUnderFiniteLimits`,
  `Papers.arxiv_2005_04715.IntSheaf.instCartesianMonoidalCategory`,
  `Papers.arxiv_2005_04715.IntSheaf.instBraidedCategory`: small limits, pullbacks, equalizers,
  cartesian monoidal structure, and concrete section equivalences on `IntSheaf`.

## Source correspondence

* Section 2, Definition  and Proposition
  (`20_background.tex` lines 4–32; `60_appendix.tex` lines 48–60,  lines
  390–424): `IntervalCat`, `IntervalHom`, `IntervalCat.instSmallCategory`,
  `IntervalCat.not_subsingleton_hom`.
* Section 2, Definitions , compatible sections, and $\mathsf{Int}$-sheaves
  (`20_background.tex` lines 34–60): `IntPresheaf`, `IntPresheaf.Compatible`, `IsIntSheaf`,
  `IntSheaf`, `IntSheaf.glue`.
* Section 2, Example  (`20_background.tex` lines 62–64):
  `IntSheaf.terminal`, `IntSheaf.initial`, `IntSheaf.isTerminalTerminal`,
  `IntSheaf.isInitialInitial`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite

section IntervalCategory

/-- An object of the category of continuous intervals `IntCat`, wrapping a duration `ℓ : ℝ≥0`. -/
@[ext]
structure IntervalCat : Type where
  /-- The underlying non-negative real duration `ℓ`. -/
  length : ℝ≥0
  deriving DecidableEq

namespace IntervalCat

@[simp]
lemma mk_length (x : IntervalCat) : IntervalCat.mk x.length = x := rfl

/-- Zero-length interval `0`. -/
def zero : IntervalCat := ⟨0⟩

@[simp]
lemma zero_length : zero.length = 0 := rfl

instance : Zero IntervalCat := ⟨zero⟩

@[simp]
lemma zero_eq_length : (0 : IntervalCat).length = 0 := rfl

/-- Concatenation of durations in `IntervalCat`. -/
instance : Add IntervalCat := ⟨fun x y ↦ ⟨x.length + y.length⟩⟩

@[simp]
lemma add_length (x y : IntervalCat) : (x + y).length = x.length + y.length := rfl

end IntervalCat

/-- A morphism `Ph_a : ℓ ⟶ ℓ'` in the category `IntervalCat`, consisting of a phase translation
`a : ℝ≥0` satisfying `a + ℓ.length ≤ ℓ'.length`. -/
@[ext]
structure IntervalHom (ℓ ℓ' : IntervalCat) : Type where
  /-- The translation offset `a ≥ 0` embedding `[0, ℓ]` as `[a, a + ℓ] ⊆ [0, ℓ']`. -/
  phase : ℝ≥0
  /-- Containment condition `a + ℓ ≤ ℓ'`. -/
  le : phase + ℓ.length ≤ ℓ'.length

namespace IntervalHom

/-- The identity morphism `Ph_0 : ℓ ⟶ ℓ`. -/
def id (ℓ : IntervalCat) : IntervalHom ℓ ℓ where
  phase := 0
  le := by simp

/-- Composition of morphisms `Ph_a : ℓ ⟶ ℓ'` and `Ph_b : ℓ' ⟶ ℓ''` given by `Ph_{a + b}`. -/
def comp {ℓ ℓ' ℓ'' : IntervalCat} (f : IntervalHom ℓ ℓ') (g : IntervalHom ℓ' ℓ'') :
    IntervalHom ℓ ℓ'' where
  phase := f.phase + g.phase
  le := calc
    f.phase + g.phase + ℓ.length = g.phase + (f.phase + ℓ.length) := by abel
    _ ≤ g.phase + ℓ'.length := add_le_add_right f.le g.phase
    _ ≤ ℓ''.length := g.le

@[simp]
lemma id_phase (ℓ : IntervalCat) : (id ℓ).phase = 0 := rfl

@[simp]
lemma comp_phase {ℓ ℓ' ℓ'' : IntervalCat} (f : IntervalHom ℓ ℓ') (g : IntervalHom ℓ' ℓ'') :
    (comp f g).phase = f.phase + g.phase := rfl

end IntervalHom

/-- The small category structure on `IntervalCat`. -/
instance IntervalCat.instSmallCategory : SmallCategory IntervalCat where
  Hom := IntervalHom
  id := IntervalHom.id
  comp := IntervalHom.comp
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp [add_assoc]

/-- Extensionality for morphisms in `IntervalCat` (`ℓ ⟶ ℓ'`). -/
@[ext]
lemma IntervalCat.hom_ext {ℓ ℓ' : IntervalCat} {f g : ℓ ⟶ ℓ'}
    (h : f.phase = g.phase) : f = g :=
  IntervalHom.ext h

namespace IntervalHom

/-- Constructor for morphisms `⟨ℓ'⟩ ⟶ ⟨ℓ⟩` from a non-negative phase `a` and `a + ℓ' ≤ ℓ`. -/
def mk' {ℓ' ℓ : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) : IntervalCat.mk ℓ' ⟶ IntervalCat.mk ℓ :=
  ⟨a, ha⟩

@[simp]
lemma mk'_phase {ℓ' ℓ : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) : (mk' a ha).phase = a := rfl

@[simp]
lemma id_phase_cat (ℓ : IntervalCat) : (𝟙 ℓ : ℓ ⟶ ℓ).phase = 0 := rfl

@[simp]
lemma comp_phase_cat {ℓ ℓ' ℓ'' : IntervalCat} (f : ℓ ⟶ ℓ') (g : ℓ' ⟶ ℓ'') :
    (f ≫ g).phase = f.phase + g.phase := rfl

/-- Left inclusion `Ph_0 : ⟨ℓ⟩ ⟶ ⟨ℓ + ℓ'⟩`. -/
def leftIncl (ℓ ℓ' : ℝ≥0) : IntervalCat.mk ℓ ⟶ IntervalCat.mk (ℓ + ℓ') :=
  ⟨0, by simp⟩

/-- Right inclusion `Ph_ℓ : ⟨ℓ'⟩ ⟶ ⟨ℓ + ℓ'⟩`. -/
def rightIncl (ℓ ℓ' : ℝ≥0) : IntervalCat.mk ℓ' ⟶ IntervalCat.mk (ℓ + ℓ') :=
  ⟨ℓ, by simp⟩

/-- Left endpoint inclusion `Ph_0 : ⟨0⟩ ⟶ ⟨ℓ⟩`. -/
def leftEnd (ℓ : ℝ≥0) : IntervalCat.mk 0 ⟶ IntervalCat.mk ℓ :=
  ⟨0, by simp⟩

/-- Right endpoint inclusion `Ph_ℓ : ⟨0⟩ ⟶ ⟨ℓ⟩`. -/
def rightEnd (ℓ : ℝ≥0) : IntervalCat.mk 0 ⟶ IntervalCat.mk ℓ :=
  ⟨ℓ, by simp⟩

/-- Translation inclusion `Ph_a : ⟨ℓ⟩ ⟶ ⟨a + ℓ⟩`. -/
def shift (a ℓ : ℝ≥0) : IntervalCat.mk ℓ ⟶ IntervalCat.mk (a + ℓ) :=
  ⟨a, le_rfl⟩

@[simp]
lemma leftIncl_phase (ℓ ℓ' : ℝ≥0) : (leftIncl ℓ ℓ').phase = 0 := rfl

@[simp]
lemma rightIncl_phase (ℓ ℓ' : ℝ≥0) : (rightIncl ℓ ℓ').phase = ℓ := rfl

@[simp]
lemma leftEnd_phase (ℓ : ℝ≥0) : (leftEnd ℓ).phase = 0 := rfl

@[simp]
lemma rightEnd_phase (ℓ : ℝ≥0) : (rightEnd ℓ).phase = ℓ := rfl

@[simp]
lemma shift_phase (a ℓ : ℝ≥0) : (shift a ℓ).phase = a := rfl

lemma rightEnd_comp_leftIncl (ℓ ℓ' : ℝ≥0) :
    rightEnd ℓ ≫ leftIncl ℓ ℓ' = leftEnd ℓ' ≫ rightIncl ℓ ℓ' := by
  ext; simp

lemma leftEnd_comp_leftIncl (ℓ ℓ' : ℝ≥0) :
    leftEnd ℓ ≫ leftIncl ℓ ℓ' = leftEnd (ℓ + ℓ') := by
  ext; simp

lemma rightEnd_comp_rightIncl (ℓ ℓ' : ℝ≥0) :
    rightEnd ℓ' ≫ rightIncl ℓ ℓ' = rightEnd (ℓ + ℓ') := by
  ext; simp [add_comm]

end IntervalHom

namespace IntervalCat

/-- `IntervalCat` is not a poset (thin category): there are two distinct inclusions
`Ph_0, Ph_1 : ⟨1⟩ ⟶ ⟨2⟩`. -/
theorem not_subsingleton_hom :
    ¬ Subsingleton (IntervalCat.mk 1 ⟶ IntervalCat.mk 2) := by
  intro h
  have heq : (⟨0, by norm_num⟩ : IntervalCat.mk 1 ⟶ IntervalCat.mk 2) = ⟨1, by norm_num⟩ :=
    h.elim _ _
  have hphase : (0 : ℝ≥0) = 1 := congrArg IntervalHom.phase heq
  norm_num at hphase

end IntervalCat

end IntervalCategory

section IntPresheafAndSheaf

universe u w w'

/-- An `IntCat`-presheaf is a functor `IntervalCatᵒᵖ ⥤ Type u`. -/
abbrev IntPresheaf : Type (u + 1) := IntervalCatᵒᵖ ⥤ Type u

namespace IntPresheaf

/-- The set of length-`ℓ` sections of an `IntCat`-presheaf `A`. -/
def sectionsAt (A : IntPresheaf.{u}) (ℓ : ℝ≥0) : Type u :=
  A.obj (op (IntervalCat.mk ℓ))

/-- Untagged definitional unfolding of `IntPresheaf.sectionsAt`. -/
lemma sectionsAt_def (A : IntPresheaf.{u}) (ℓ : ℝ≥0) :
    A.sectionsAt ℓ = A.obj (op (IntervalCat.mk ℓ)) := rfl

/-- Restriction `x|_{[a, a + ℓ']}` of a section `x ∈ A(ℓ)` along `Ph_a : ⟨ℓ'⟩ ⟶ ⟨ℓ⟩`. -/
def restrict (A : IntPresheaf.{u}) {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (x : A.obj (op (IntervalCat.mk ℓ))) : A.obj (op (IntervalCat.mk ℓ')) :=
  A.map (IntervalHom.mk' a ha).op x

/-- Untagged definitional unfolding of `IntPresheaf.restrict`. -/
lemma restrict_def (A : IntPresheaf.{u}) {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (x : A.obj (op (IntervalCat.mk ℓ))) :
    A.restrict a ha x = A.map (IntervalHom.mk' a ha).op x := rfl

@[simp]
lemma restrict_zero_self (A : IntPresheaf.{u}) {ℓ : ℝ≥0} (ha : (0 : ℝ≥0) + ℓ ≤ ℓ)
    (x : A.obj (op (IntervalCat.mk ℓ))) : A.restrict 0 ha x = x := by
  have hid : IntervalHom.mk' 0 ha = 𝟙 (IntervalCat.mk ℓ) := by
    ext; simp
  change A.map (IntervalHom.mk' 0 ha).op x = x
  rw [hid, op_id, A.map_id]
  rfl

lemma restrict_comp (A : IntPresheaf.{u}) {ℓ ℓ' ℓ'' : ℝ≥0}
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (b : ℝ≥0) (hb : b + ℓ'' ≤ ℓ')
    (x : A.obj (op (IntervalCat.mk ℓ))) :
    A.restrict b hb (A.restrict a ha x) =
      A.restrict (b + a) (by
        calc
          b + a + ℓ'' = a + (b + ℓ'') := by abel
          _ ≤ a + ℓ' := add_le_add_right hb a
          _ ≤ ℓ := ha) x := by
  dsimp [restrict]
  have hfac :
      (IntervalHom.mk' b hb ≫ IntervalHom.mk' a ha : IntervalCat.mk ℓ'' ⟶ IntervalCat.mk ℓ) =
        IntervalHom.mk' (b + a) (by
          calc
            b + a + ℓ'' = a + (b + ℓ'') := by abel
            _ ≤ a + ℓ' := add_le_add_right hb a
            _ ≤ ℓ := ha) := by
    ext; simp
  rw [← hfac, op_comp, A.map_comp]
  rfl

@[simp]
lemma map_restrict {A B : IntPresheaf.{u}} (f : A ⟶ B) {ℓ ℓ' : ℝ≥0} (a : ℝ≥0)
    (ha : a + ℓ' ≤ ℓ) (x : A.obj (op (IntervalCat.mk ℓ))) :
    f.app (op (IntervalCat.mk ℓ')) (A.restrict a ha x) =
      B.restrict a ha (f.app (op (IntervalCat.mk ℓ)) x) := by
  simp [restrict]

/-- Endpoint compatibility of sections `p ∈ A(ℓ)` and `p' ∈ A(ℓ')`:
`p|_{[ℓ, ℓ]} = p'|_{[0, 0]}`. -/
def Compatible (A : IntPresheaf.{u}) {ℓ ℓ' : ℝ≥0}
    (p : A.obj (op (IntervalCat.mk ℓ))) (p' : A.obj (op (IntervalCat.mk ℓ'))) : Prop :=
  A.map (IntervalHom.rightEnd ℓ).op p = A.map (IntervalHom.leftEnd ℓ').op p'

/-- Untagged definitional unfolding of `IntPresheaf.Compatible`. -/
lemma compatible_def (A : IntPresheaf.{u}) {ℓ ℓ' : ℝ≥0}
    (p : A.obj (op (IntervalCat.mk ℓ))) (p' : A.obj (op (IntervalCat.mk ℓ'))) :
    A.Compatible p p' =
      (A.map (IntervalHom.rightEnd ℓ).op p = A.map (IntervalHom.leftEnd ℓ').op p') := rfl

@[simp, grind =]
lemma compatible_iff (A : IntPresheaf.{u}) {ℓ ℓ' : ℝ≥0}
    (p : A.obj (op (IntervalCat.mk ℓ))) (p' : A.obj (op (IntervalCat.mk ℓ'))) :
    A.Compatible p p' ↔
      A.restrict ℓ (le_of_eq (add_zero ℓ)) p = A.restrict 0 (by simp) p' :=
  Iff.rfl

lemma Compatible.map {A B : IntPresheaf.{u}} (f : A ⟶ B) {ℓ ℓ' : ℝ≥0}
    {p : A.obj (op (IntervalCat.mk ℓ))} {p' : A.obj (op (IntervalCat.mk ℓ'))}
    (h : A.Compatible p p') :
    B.Compatible (f.app _ p) (f.app _ p') := by
  rw [compatible_iff, ← map_restrict, ← map_restrict, (compatible_iff A p p').mp h]

end IntPresheaf

/-- An `IntCat`-presheaf `P` is an `IntCat`-sheaf if every pair of compatible sections
`p ∈ P(ℓ)` and `p' ∈ P(ℓ')` glues uniquely to a section `q ∈ P(ℓ + ℓ')`. -/
class IsIntSheaf (P : IntPresheaf.{u}) : Prop where
  /-- Unique gluing of compatible sections over adjacent intervals `[0, ℓ]` and `[ℓ, ℓ + ℓ']`. -/
  existsUnique_glue :
    ∀ {ℓ ℓ' : ℝ≥0} {p : P.obj (op (IntervalCat.mk ℓ))}
      {p' : P.obj (op (IntervalCat.mk ℓ'))},
      P.Compatible p p' →
      ∃! q : P.obj (op (IntervalCat.mk (ℓ + ℓ'))),
        P.map (IntervalHom.leftIncl ℓ ℓ').op q = p ∧
        P.map (IntervalHom.rightIncl ℓ ℓ').op q = p'

lemma isIntSheaf_iff (P : IntPresheaf.{u}) :
    IsIntSheaf P ↔
      ∀ {ℓ ℓ' : ℝ≥0} {p : P.obj (op (IntervalCat.mk ℓ))}
        {p' : P.obj (op (IntervalCat.mk ℓ'))},
        P.Compatible p p' →
        ∃! q : P.obj (op (IntervalCat.mk (ℓ + ℓ'))),
          P.map (IntervalHom.leftIncl ℓ ℓ').op q = p ∧
          P.map (IntervalHom.rightIncl ℓ ℓ').op q = p' :=
  ⟨fun h ↦ h.existsUnique_glue, fun h ↦ ⟨h⟩⟩

lemma IsIntSheaf.of_iso {P Q : IntPresheaf.{u}} (e : P ≅ Q) [hP : IsIntSheaf P] :
    IsIntSheaf Q := by
  refine ⟨fun {ℓ ℓ' p p'} hcompat ↦ ?_⟩
  let p₀ : P.obj (op (IntervalCat.mk ℓ)) := e.inv.app _ p
  let p₀' : P.obj (op (IntervalCat.mk ℓ')) := e.inv.app _ p'
  have hcompat₀ : P.Compatible p₀ p₀' := hcompat.map e.inv
  obtain ⟨q₀, ⟨hq₀l, hq₀r⟩, huniq₀⟩ := hP.existsUnique_glue hcompat₀
  refine ⟨e.hom.app _ q₀, ⟨?_, ?_⟩, fun q ⟨hql, hqr⟩ ↦ ?_⟩
  · have hnat := ConcreteCategory.congr_hom
      (e.hom.naturality (IntervalHom.leftIncl ℓ ℓ').op).symm q₀
    dsimp at hnat
    rw [hnat, hq₀l]
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app _) p
  · have hnat := ConcreteCategory.congr_hom
      (e.hom.naturality (IntervalHom.rightIncl ℓ ℓ').op).symm q₀
    dsimp at hnat
    rw [hnat, hq₀r]
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app _) p'
  · have hinvq : e.inv.app _ q = q₀ := by
      apply huniq₀ (e.inv.app _ q)
      constructor
      · have hnat := ConcreteCategory.congr_hom
          (e.inv.naturality (IntervalHom.leftIncl ℓ ℓ').op).symm q
        dsimp at hnat
        rw [hnat, hql]
      · have hnat := ConcreteCategory.congr_hom
          (e.inv.naturality (IntervalHom.rightIncl ℓ ℓ').op).symm q
        dsimp at hnat
        rw [hnat, hqr]
    have hid := ConcreteCategory.congr_hom (e.inv_hom_id_app (op (IntervalCat.mk (ℓ + ℓ')))) q
    dsimp at hid
    calc
      q = e.hom.app _ (e.inv.app _ q) := hid.symm
      _ = e.hom.app _ q₀ := by rw [hinvq]

/-- The `ObjectProperty` carving out `IntCat`-sheaves inside `IntPresheaf`. -/
def isIntSheafProp : ObjectProperty (IntPresheaf.{u}) :=
  IsIntSheaf

/-- Untagged definitional unfolding of `isIntSheafProp`. -/
lemma isIntSheafProp_def : isIntSheafProp.{u} = IsIntSheaf := rfl

@[simp, grind =]
lemma isIntSheafProp_apply (P : IntPresheaf.{u}) :
    isIntSheafProp.{u} P ↔ IsIntSheaf P := Iff.rfl

instance : isIntSheafProp.{u}.IsClosedUnderIsomorphisms where
  of_iso e h := by exact @IsIntSheaf.of_iso _ _ e h

/-- The category `IntSheaf` ($\widetilde{\mathsf{Int}} = \mathrm{Shv}(\mathsf{Int})$) of
`IntCat`-sheaves as a full subcategory of `IntPresheaf`. -/
abbrev IntSheaf : Type (u + 1) := isIntSheafProp.{u}.FullSubcategory

namespace IntSheaf

/-- Packages an `IntPresheaf` equipped with `[IsIntSheaf P]` as an object of `IntSheaf`. -/
def mk (P : IntPresheaf.{u}) [h : IsIntSheaf P] : IntSheaf.{u} :=
  ⟨P, h⟩

@[simp]
lemma mk_obj (P : IntPresheaf.{u}) [h : IsIntSheaf P] : (mk P).obj = P := rfl

instance (S : IntSheaf.{u}) : IsIntSheaf S.obj := S.property

/-- Packages a natural transformation `S.obj ⟶ T.obj` as a morphism in `IntSheaf`. -/
def homMk {S T : IntSheaf.{u}} (f : S.obj ⟶ T.obj) : S ⟶ T :=
  ObjectProperty.homMk f

@[simp]
lemma homMk_hom {S T : IntSheaf.{u}} (f : S.obj ⟶ T.obj) : (homMk f).hom = f := rfl

@[ext]
lemma hom_ext {S T : IntSheaf.{u}} {f g : S ⟶ T}
    (h : ∀ ℓ : ℝ≥0, f.hom.app (op (IntervalCat.mk ℓ)) = g.hom.app (op (IntervalCat.mk ℓ))) :
    f = g := by
  apply ObjectProperty.hom_ext
  ext k x
  obtain ⟨⟨ℓ⟩⟩ := k
  exact ConcreteCategory.congr_hom (h ℓ) x

/-- Packages a natural isomorphism `S.obj ≅ T.obj` as an isomorphism in `IntSheaf`. -/
def isoMk {S T : IntSheaf.{u}} (e : S.obj ≅ T.obj) : S ≅ T where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := by ext ℓ x; exact ConcreteCategory.congr_hom (e.hom_inv_id_app _) x
  inv_hom_id := by ext ℓ x; exact ConcreteCategory.congr_hom (e.inv_hom_id_app _) x

@[simp]
lemma isoMk_hom_hom {S T : IntSheaf.{u}} (e : S.obj ≅ T.obj) : (isoMk e).hom.hom = e.hom := rfl

@[simp]
lemma isoMk_inv_hom {S T : IntSheaf.{u}} (e : S.obj ≅ T.obj) : (isoMk e).inv.hom = e.inv := rfl

/-- Uniqueness of sections in an `IntSheaf` determined by left and right restrictions. -/
lemma section_ext (S : IntSheaf.{u}) {ℓ ℓ' : ℝ≥0}
    {q₁ q₂ : S.obj.obj (op (IntervalCat.mk (ℓ + ℓ')))}
    (hl : S.obj.map (IntervalHom.leftIncl ℓ ℓ').op q₁ =
      S.obj.map (IntervalHom.leftIncl ℓ ℓ').op q₂)
    (hr : S.obj.map (IntervalHom.rightIncl ℓ ℓ').op q₁ =
      S.obj.map (IntervalHom.rightIncl ℓ ℓ').op q₂) :
    q₁ = q₂ := by
  have hcompat :
      S.obj.Compatible (S.obj.map (IntervalHom.leftIncl ℓ ℓ').op q₁)
        (S.obj.map (IntervalHom.rightIncl ℓ ℓ').op q₁) := by
    rw [IntPresheaf.compatible_def]
    change (S.obj.map (IntervalHom.leftIncl ℓ ℓ').op ≫
        S.obj.map (IntervalHom.rightEnd ℓ).op) q₁ =
      (S.obj.map (IntervalHom.rightIncl ℓ ℓ').op ≫
        S.obj.map (IntervalHom.leftEnd ℓ').op) q₁
    rw [← S.obj.map_comp, ← S.obj.map_comp, ← op_comp, ← op_comp,
      IntervalHom.rightEnd_comp_leftIncl]
  obtain ⟨_, _, huniq⟩ := S.property.existsUnique_glue hcompat
  exact (huniq q₁ ⟨rfl, rfl⟩).trans (huniq q₂ ⟨hl.symm, hr.symm⟩).symm

/-- Canonical glued section of compatible sections `p ∈ S(ℓ)` and `p' ∈ S(ℓ')` in `IntSheaf`. -/
noncomputable def glue (S : IntSheaf.{u}) {ℓ ℓ' : ℝ≥0}
    {p : S.obj.obj (op (IntervalCat.mk ℓ))} {p' : S.obj.obj (op (IntervalCat.mk ℓ'))}
    (h : S.obj.Compatible p p') : S.obj.obj (op (IntervalCat.mk (ℓ + ℓ'))) :=
  (S.property.existsUnique_glue h).exists.choose

@[simp]
lemma glue_left (S : IntSheaf.{u}) {ℓ ℓ' : ℝ≥0}
    {p : S.obj.obj (op (IntervalCat.mk ℓ))} {p' : S.obj.obj (op (IntervalCat.mk ℓ'))}
    (h : S.obj.Compatible p p') :
    S.obj.map (IntervalHom.leftIncl ℓ ℓ').op (S.glue h) = p :=
  (S.property.existsUnique_glue h).exists.choose_spec.1

@[simp]
lemma glue_right (S : IntSheaf.{u}) {ℓ ℓ' : ℝ≥0}
    {p : S.obj.obj (op (IntervalCat.mk ℓ))} {p' : S.obj.obj (op (IntervalCat.mk ℓ'))}
    (h : S.obj.Compatible p p') :
    S.obj.map (IntervalHom.rightIncl ℓ ℓ').op (S.glue h) = p' :=
  (S.property.existsUnique_glue h).exists.choose_spec.2

lemma glue_unique (S : IntSheaf.{u}) {ℓ ℓ' : ℝ≥0}
    {p : S.obj.obj (op (IntervalCat.mk ℓ))} {p' : S.obj.obj (op (IntervalCat.mk ℓ'))}
    (h : S.obj.Compatible p p') {q : S.obj.obj (op (IntervalCat.mk (ℓ + ℓ')))}
    (hl : S.obj.map (IntervalHom.leftIncl ℓ ℓ').op q = p)
    (hr : S.obj.map (IntervalHom.rightIncl ℓ ℓ').op q = p') :
    q = S.glue h :=
  S.section_ext (hl.trans (S.glue_left h).symm) (hr.trans (S.glue_right h).symm)

lemma map_glue {S T : IntSheaf.{u}} (f : S ⟶ T) {ℓ ℓ' : ℝ≥0}
    {p : S.obj.obj (op (IntervalCat.mk ℓ))} {p' : S.obj.obj (op (IntervalCat.mk ℓ'))}
    (h : S.obj.Compatible p p') :
    f.hom.app (op (IntervalCat.mk (ℓ + ℓ'))) (S.glue h) = T.glue (h.map f.hom) := by
  apply T.glue_unique (h.map f.hom)
  · have hnat := ConcreteCategory.congr_hom
      (f.hom.naturality (IntervalHom.leftIncl ℓ ℓ').op).symm (S.glue h)
    dsimp at hnat
    rw [hnat, S.glue_left]
  · have hnat := ConcreteCategory.congr_hom
      (f.hom.naturality (IntervalHom.rightIncl ℓ ℓ').op).symm (S.glue h)
    dsimp at hnat
    rw [hnat, S.glue_right]

end IntSheaf

namespace IntPresheaf

/-- A concrete `IntCat`-presheaf failing the sheaf gluing condition: sections on `ℓ = 0` are
subsingleton, while sections on `ℓ > 0` have two values (`Fin 2`), so two compatible length-1
sections `0` and `1` cannot be glued to a length-2 section. -/
def nonSheafPresheaf : IntPresheaf.{0} where
  obj x := if x.unop.length = 0 then PUnit else Fin 2
  map {x y} f := ↾fun s ↦ by
    by_cases hy : y.unop.length = 0
    · simp only [hy, ↓reduceIte]
      exact PUnit.unit
    · have hx : x.unop.length ≠ 0 := by
        intro hx0
        have hle : y.unop.length ≤ 0 := by
          have := IntervalHom.le f.unop
          rw [hx0] at this
          exact le_trans le_add_self this
        exact hy (le_antisymm hle zero_le)
      simp only [hy, ↓reduceIte]
      simp only [hx, ↓reduceIte] at s
      exact s
  map_id x := by
    ext s
    by_cases hx : x.unop.length = 0
    · have hsub : Subsingleton (if x.unop.length = 0 then PUnit else Fin 2) := by
        simp only [hx, ↓reduceIte]
        infer_instance
      exact hsub.elim _ s
    · simp [hx]
  map_comp {x y z} f g := by
    ext s
    by_cases hz : z.unop.length = 0
    · simp [hz]
    · have hy : y.unop.length ≠ 0 := by
        intro hy0
        have hle : z.unop.length ≤ 0 := by
          have := IntervalHom.le g.unop
          rw [hy0] at this
          exact le_trans le_add_self this
        exact hz (le_antisymm hle zero_le)
      have hx : x.unop.length ≠ 0 := by
        intro hx0
        have hle : y.unop.length ≤ 0 := by
          have := IntervalHom.le f.unop
          rw [hx0] at this
          exact le_trans le_add_self this
        exact hy (le_antisymm hle zero_le)
      simp [hx, hy, hz]

/-- Separation witness showing not every `IntCat`-presheaf is an `IntCat`-sheaf. -/
theorem exists_not_isIntSheaf : ∃ P : IntPresheaf.{0}, ¬ IsIntSheaf P := by
  refine ⟨nonSheafPresheaf, fun h ↦ ?_⟩
  let p : nonSheafPresheaf.obj (op (IntervalCat.mk 1)) := by
    dsimp [nonSheafPresheaf]
    simp only [one_ne_zero, ↓reduceIte]
    exact 0
  let p' : nonSheafPresheaf.obj (op (IntervalCat.mk 1)) := by
    dsimp [nonSheafPresheaf]
    simp only [one_ne_zero, ↓reduceIte]
    exact 1
  have hcompat : nonSheafPresheaf.Compatible p p' := by
    rw [compatible_def]
    have hsub : Subsingleton (nonSheafPresheaf.obj (op (IntervalCat.mk 0))) := by
      dsimp [nonSheafPresheaf]
      simp only [↓reduceIte]
      infer_instance
    exact hsub.elim _ _
  obtain ⟨q, ⟨hql, hqr⟩, _⟩ := h.existsUnique_glue hcompat
  have hq0 : nonSheafPresheaf.map (IntervalHom.leftIncl 1 1).op q =
      nonSheafPresheaf.map (IntervalHom.rightIncl 1 1).op q := by
    dsimp [nonSheafPresheaf]
  have h01 : p = p' := hql.symm.trans (hq0.trans hqr)
  have h01' : (0 : Fin 2) = 1 := by
    have h1 : (IntervalCat.mk 1).length ≠ 0 := one_ne_zero
    simp [p, p', nonSheafPresheaf, h1] at h01
  exact Fin.zero_ne_one h01'

end IntPresheaf

end IntPresheafAndSheaf

section InitialAndTerminal

universe u

namespace IntSheaf

/-- The terminal `IntCat`-sheaf `1`, sending every duration `ℓ` to `PUnit.{u + 1}`. -/
def terminalPresheaf : IntPresheaf.{u} :=
  (CategoryTheory.Functor.const IntervalCatᵒᵖ).obj PUnit.{u + 1}

instance : IsIntSheaf terminalPresheaf.{u} where
  existsUnique_glue {_ℓ _ℓ' _p _p'} _ :=
    ⟨PUnit.unit, ⟨rfl, rfl⟩, fun _q _ ↦ rfl⟩

/-- The terminal object `1` in `IntSheaf`. -/
def terminal : IntSheaf.{u} :=
  mk terminalPresheaf.{u}

@[simp]
lemma terminal_obj_obj (x : IntervalCatᵒᵖ) :
    terminal.{u}.obj.obj x = PUnit.{u + 1} := rfl

/-- `IntSheaf.terminal` is a terminal object in `IntSheaf`. -/
def isTerminalTerminal : IsTerminal terminal.{u} :=
  IsTerminal.ofUniqueHom (fun S ↦ homMk { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }) fun S m ↦ by
    ext ℓ x; rfl

/-- The terminal sheaf has a unique inhabited section at every duration. -/
theorem terminal_nonempty (ℓ : ℝ≥0) : Nonempty (terminal.{u}.obj.obj (op (IntervalCat.mk ℓ))) :=
  ⟨PUnit.unit⟩

/-- The initial `IntCat`-presheaf `∅`, sending every duration `ℓ` to `PEmpty.{u + 1}`. -/
def initialPresheaf : IntPresheaf.{u} :=
  (CategoryTheory.Functor.const IntervalCatᵒᵖ).obj PEmpty.{u + 1}

instance : IsIntSheaf initialPresheaf.{u} where
  existsUnique_glue {_ _ p _} _ := PEmpty.elim p

/-- The initial object `∅` in `IntSheaf`. -/
def initial : IntSheaf.{u} :=
  mk initialPresheaf.{u}

@[simp]
lemma initial_obj_obj (x : IntervalCatᵒᵖ) :
    initial.{u}.obj.obj x = PEmpty.{u + 1} := rfl

/-- `IntSheaf.initial` is an initial object in `IntSheaf`. -/
def isInitialInitial : IsInitial initial.{u} :=
  IsInitial.ofUniqueHom (fun S ↦ homMk { app := fun _ ↦ ↾fun x ↦ PEmpty.elim x }) fun S m ↦ by
    ext ℓ x; exact PEmpty.elim x

/-- The initial sheaf has no sections at any duration. -/
theorem initial_isEmpty (ℓ : ℝ≥0) : IsEmpty (initial.{u}.obj.obj (op (IntervalCat.mk ℓ))) :=
  ⟨fun x ↦ PEmpty.elim x⟩

end IntSheaf

end InitialAndTerminal

section LimitsAndMonoidal

universe u w w'

namespace IntSheaf

private lemma section_ext_of {P : IntPresheaf.{u}} (hP : IsIntSheaf P) {ℓ ℓ' : ℝ≥0}
    {q₁ q₂ : P.obj (op (IntervalCat.mk (ℓ + ℓ')))}
    (hl : P.map (IntervalHom.leftIncl ℓ ℓ').op q₁ =
      P.map (IntervalHom.leftIncl ℓ ℓ').op q₂)
    (hr : P.map (IntervalHom.rightIncl ℓ ℓ').op q₁ =
      P.map (IntervalHom.rightIncl ℓ ℓ').op q₂) :
    q₁ = q₂ :=
  (@mk P hP).section_ext hl hr

private lemma glue_left_of {P : IntPresheaf.{u}} (hP : IsIntSheaf P) {ℓ ℓ' : ℝ≥0}
    {p : P.obj (op (IntervalCat.mk ℓ))} {p' : P.obj (op (IntervalCat.mk ℓ'))}
    (h : P.Compatible p p') :
    P.map (IntervalHom.leftIncl ℓ ℓ').op ((@mk P hP).glue h) = p :=
  (@mk P hP).glue_left h

private lemma glue_right_of {P : IntPresheaf.{u}} (hP : IsIntSheaf P) {ℓ ℓ' : ℝ≥0}
    {p : P.obj (op (IntervalCat.mk ℓ))} {p' : P.obj (op (IntervalCat.mk ℓ'))}
    (h : P.Compatible p p') :
    P.map (IntervalHom.rightIncl ℓ ℓ').op ((@mk P hP).glue h) = p' :=
  (@mk P hP).glue_right h

private lemma isIntSheaf_of_limitCone {J : Type w} [Category.{w'} J] [Small.{u} J]
    (F : J ⥤ IntPresheaf.{u}) (hF : ∀ j : J, IsIntSheaf (F.obj j)) :
    IsIntSheaf (limit F) := by
  refine ⟨fun {ℓ ℓ' p p'} hcompat ↦ ?_⟩
  let glueAt (j : J) : (F.obj j).obj (op (IntervalCat.mk (ℓ + ℓ'))) :=
    let pj : (F.obj j).obj (op (IntervalCat.mk ℓ)) :=
      (limit.π F j).app (op (IntervalCat.mk ℓ)) p
    let pj' : (F.obj j).obj (op (IntervalCat.mk ℓ')) :=
      (limit.π F j).app (op (IntervalCat.mk ℓ')) p'
    have hcompj : (F.obj j).Compatible pj pj' := hcompat.map (limit.π F j)
    (@mk (F.obj j) (hF j)).glue hcompj
  have hglue_left (j : J) :
      (F.obj j).map (IntervalHom.leftIncl ℓ ℓ').op (glueAt j) =
        (limit.π F j).app (op (IntervalCat.mk ℓ)) p :=
    glue_left_of (hF j) _
  have hglue_right (j : J) :
      (F.obj j).map (IntervalHom.rightIncl ℓ ℓ').op (glueAt j) =
        (limit.π F j).app (op (IntervalCat.mk ℓ')) p' :=
    glue_right_of (hF j) _
  have hcoh : ∀ (j j' : J) (f : j ⟶ j'),
      (F.flip.obj (op (IntervalCat.mk (ℓ + ℓ')))).map f (glueAt j) = glueAt j' := by
    intro j j' f
    apply section_ext_of (hF j')
    · have hnat := ConcreteCategory.congr_hom
        ((F.map f).naturality (IntervalHom.leftIncl ℓ ℓ').op).symm (glueAt j)
      dsimp only [Functor.flip_obj_map, Functor.comp_map, types_comp_apply] at hnat ⊢
      rw [hnat, hglue_left j, hglue_left j']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (limit.w F f) _) p
    · have hnat := ConcreteCategory.congr_hom
        ((F.map f).naturality (IntervalHom.rightIncl ℓ ℓ').op).symm (glueAt j)
      dsimp only [Functor.flip_obj_map, Functor.comp_map, types_comp_apply] at hnat ⊢
      rw [hnat, hglue_right j, hglue_right j']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (limit.w F f) _) p'
  let eSec := (limitObjIsoLimitCompEvaluation F (op (IntervalCat.mk (ℓ + ℓ')))).symm
  let qSec :
      limit (F ⋙ (evaluation IntervalCatᵒᵖ (Type u)).obj (op (IntervalCat.mk (ℓ + ℓ')))) :=
    Types.Limit.mk
      (F ⋙ (evaluation IntervalCatᵒᵖ (Type u)).obj (op (IntervalCat.mk (ℓ + ℓ'))))
      glueAt (fun j j' f ↦ hcoh j j' f)
  let q : (limit F).obj (op (IntervalCat.mk (ℓ + ℓ'))) := eSec.hom qSec
  have hq_π (j : J) : (limit.π F j).app (op (IntervalCat.mk (ℓ + ℓ'))) q = glueAt j := by
    change ((limitObjIsoLimitCompEvaluation F (op (IntervalCat.mk (ℓ + ℓ')))).inv ≫
      (limit.π F j).app (op (IntervalCat.mk (ℓ + ℓ')))) qSec = glueAt j
    rw [limitObjIsoLimitCompEvaluation_inv_π_app, Types.Limit.π_mk]
  refine ⟨q, ⟨?_, ?_⟩, fun q' ⟨hq'l, hq'r⟩ ↦ ?_⟩
  · apply (limitObjIsoLimitCompEvaluation F (op (IntervalCat.mk ℓ))).toEquiv.injective
    apply Types.limit_ext
    intro j
    have hpi :
        ∀ z, limit.π (F ⋙ (evaluation IntervalCatᵒᵖ (Type u)).obj (op (IntervalCat.mk ℓ))) j
          ((limitObjIsoLimitCompEvaluation F (op (IntervalCat.mk ℓ))).hom z) =
          (limit.π F j).app (op (IntervalCat.mk ℓ)) z := fun z ↦
      ConcreteCategory.congr_hom
        (limitObjIsoLimitCompEvaluation_hom_π F j (op (IntervalCat.mk ℓ))) z
    rw [Iso.toEquiv_fun, hpi, hpi]
    have hnat := ConcreteCategory.congr_hom
      ((limit.π F j).naturality (IntervalHom.leftIncl ℓ ℓ').op).symm q
    dsimp only [Functor.comp_obj, Functor.comp_map, types_comp_apply] at hnat
    rw [← hnat, hq_π j, hglue_left j]
  · apply (limitObjIsoLimitCompEvaluation F (op (IntervalCat.mk ℓ'))).toEquiv.injective
    apply Types.limit_ext
    intro j
    have hpi :
        ∀ z, limit.π (F ⋙ (evaluation IntervalCatᵒᵖ (Type u)).obj (op (IntervalCat.mk ℓ'))) j
          ((limitObjIsoLimitCompEvaluation F (op (IntervalCat.mk ℓ'))).hom z) =
          (limit.π F j).app (op (IntervalCat.mk ℓ')) z := fun z ↦
      ConcreteCategory.congr_hom
        (limitObjIsoLimitCompEvaluation_hom_π F j (op (IntervalCat.mk ℓ'))) z
    rw [Iso.toEquiv_fun, hpi, hpi]
    have hnat := ConcreteCategory.congr_hom
      ((limit.π F j).naturality (IntervalHom.rightIncl ℓ ℓ').op).symm q
    dsimp only [Functor.comp_obj, Functor.comp_map, types_comp_apply] at hnat
    rw [← hnat, hq_π j, hglue_right j]
  · apply (limitObjIsoLimitCompEvaluation F (op (IntervalCat.mk (ℓ + ℓ')))).toEquiv.injective
    apply Types.limit_ext
    intro j
    have hpi :
        ∀ z,
          limit.π (F ⋙ (evaluation IntervalCatᵒᵖ (Type u)).obj (op (IntervalCat.mk (ℓ + ℓ')))) j
            ((limitObjIsoLimitCompEvaluation F (op (IntervalCat.mk (ℓ + ℓ')))).hom z) =
            (limit.π F j).app (op (IntervalCat.mk (ℓ + ℓ'))) z := fun z ↦
      ConcreteCategory.congr_hom
        (limitObjIsoLimitCompEvaluation_hom_π F j (op (IntervalCat.mk (ℓ + ℓ')))) z
    rw [Iso.toEquiv_fun, hpi, hpi, hq_π j]
    apply section_ext_of (hF j)
    · have hnat := ConcreteCategory.congr_hom
        ((limit.π F j).naturality (IntervalHom.leftIncl ℓ ℓ').op).symm q'
      dsimp only [Functor.comp_obj, Functor.comp_map, types_comp_apply] at hnat
      rw [hnat, hq'l, hglue_left j]
    · have hnat := ConcreteCategory.congr_hom
        ((limit.π F j).naturality (IntervalHom.rightIncl ℓ ℓ').op).symm q'
      dsimp only [Functor.comp_obj, Functor.comp_map, types_comp_apply] at hnat
      rw [hnat, hq'r, hglue_right j]

/-- `isIntSheafProp` is closed under all `u`-small limits. -/
instance instIsClosedUnderLimitsOfShape (J : Type w) [Category.{w'} J] [Small.{u} J] :
    isIntSheafProp.{u}.IsClosedUnderLimitsOfShape J :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' (by
    rintro _ ⟨F, hF⟩
    exact isIntSheaf_of_limitCone F hF)

/-- `isIntSheafProp` is closed under finite limits. -/
instance instIsClosedUnderFiniteLimits : isIntSheafProp.{u}.IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape _ _ _ := inferInstance

/-- `IntSheaf` has limits of every `u`-small shape `J` (hence pullbacks, equalizers, and finite
products). -/
instance instHasLimitsOfShape (J : Type w) [Category.{w'} J] [Small.{u} J] :
    HasLimitsOfShape J IntSheaf.{u} :=
  inferInstance

/-- Binary pointwise product of two `IntCat`-sheaves. -/
def prodPresheaf (A B : IntPresheaf.{u}) : IntPresheaf.{u} where
  obj x := A.obj x × B.obj x
  map f := ↾fun p ↦ (A.map f p.1, B.map f p.2)
  map_id x := by ext p <;> simp
  map_comp f g := by ext p <;> simp

instance (A B : IntSheaf.{u}) : IsIntSheaf (prodPresheaf A.obj B.obj) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    have h1 : A.obj.Compatible p.1 p'.1 := by
      rw [IntPresheaf.compatible_def]
      exact congrArg (fun z : A.obj.obj _ × B.obj.obj _ ↦ z.1) hcompat
    have h2 : B.obj.Compatible p.2 p'.2 := by
      rw [IntPresheaf.compatible_def]
      exact congrArg (fun z : A.obj.obj _ × B.obj.obj _ ↦ z.2) hcompat
    refine ⟨(A.glue h1, B.glue h2), ⟨?_, ?_⟩, fun q ⟨hql, hqr⟩ ↦ ?_⟩
    · apply _root_.Prod.ext <;> [exact A.glue_left h1; exact B.glue_left h2]
    · apply _root_.Prod.ext <;> [exact A.glue_right h1; exact B.glue_right h2]
    · apply _root_.Prod.ext
      · exact A.glue_unique h1
          (congrArg (fun z : A.obj.obj _ × B.obj.obj _ ↦ z.1) hql)
          (congrArg (fun z : A.obj.obj _ × B.obj.obj _ ↦ z.1) hqr)
      · exact B.glue_unique h2
          (congrArg (fun z : A.obj.obj _ × B.obj.obj _ ↦ z.2) hql)
          (congrArg (fun z : A.obj.obj _ × B.obj.obj _ ↦ z.2) hqr)

/-- Explicit binary product `A.prod B` of `IntSheaf` objects with section type `A(ℓ) × B(ℓ)`. -/
def prod (A B : IntSheaf.{u}) : IntSheaf.{u} :=
  mk (prodPresheaf A.obj B.obj)

@[simp]
lemma prod_obj_obj (A B : IntSheaf.{u}) (x : IntervalCatᵒᵖ) :
    (prod A B).obj.obj x = (A.obj.obj x × B.obj.obj x) := rfl

/-- First projection out of `IntSheaf.prod A B`. -/
def prodFst (A B : IntSheaf.{u}) : prod A B ⟶ A :=
  homMk { app := fun _ ↦ ↾fun p ↦ p.1 }

/-- Second projection out of `IntSheaf.prod A B`. -/
def prodSnd (A B : IntSheaf.{u}) : prod A B ⟶ B :=
  homMk { app := fun _ ↦ ↾fun p ↦ p.2 }

/-- Limit cone exhibiting `IntSheaf.prod A B` as the binary product of `A` and `B`. -/
def binaryProductLimitCone (A B : IntSheaf.{u}) : LimitCone (pair A B) where
  cone := BinaryFan.mk (prodFst A B) (prodSnd A B)
  isLimit := BinaryFan.IsLimit.mk _
    (fun f g ↦ homMk
      { app := fun x ↦ ↾fun s ↦ (f.hom.app x s, g.hom.app x s)
        naturality := fun {x y} u ↦ by
          ext s
          dsimp [prod, prodPresheaf]
          exact _root_.Prod.ext
            (ConcreteCategory.congr_hom (f.hom.naturality u) s)
            (ConcreteCategory.congr_hom (g.hom.naturality u) s) })
    (fun f g ↦ by ext ℓ s; rfl)
    (fun f g ↦ by ext ℓ s; rfl)
    (fun f g m hm₁ hm₂ ↦ by
      ext ℓ s
      apply _root_.Prod.ext
      · exact congrArg (fun k ↦ k.hom.app _ s) hm₁
      · exact congrArg (fun k ↦ k.hom.app _ s) hm₂)

/-- Limit cone exhibiting `IntSheaf.terminal` as the terminal object of `IntSheaf`. -/
def terminalLimitCone : LimitCone (Functor.empty.{0} IntSheaf.{u}) where
  cone := asEmptyCone terminal.{u}
  isLimit := isTerminalTerminal.{u}

/-- Explicit `CartesianMonoidalCategory` structure on `IntSheaf` whose tensor unit is
`IntSheaf.terminal` and whose tensor product is pointwise `IntSheaf.prod`. -/
@[instance_reducible]
noncomputable instance instCartesianMonoidalCategory :
    CartesianMonoidalCategory IntSheaf.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone

/-- Braided (and hence symmetric) monoidal structure on `IntSheaf` induced by cartesian products. -/
@[instance_reducible]
noncomputable instance instBraidedCategory : BraidedCategory IntSheaf.{u} :=
  BraidedCategory.ofCartesianMonoidalCategory

lemma tensorUnit_obj_obj (x : IntervalCatᵒᵖ) :
    (𝟙_ IntSheaf.{u}).obj.obj x = PUnit.{u + 1} := rfl

lemma tensorObj_obj_obj (A B : IntSheaf.{u}) (x : IntervalCatᵒᵖ) :
    (A ⊗ B).obj.obj x = (A.obj.obj x × B.obj.obj x) := rfl

@[simp]
lemma tensorObj_obj_map (A B : IntSheaf.{u}) {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (p : A.obj.obj x × B.obj.obj x) :
    (A ⊗ B).obj.map f p = (A.obj.map f p.1, B.obj.map f p.2) := rfl

@[simp]
lemma fst_app (A B : IntSheaf.{u}) (x : IntervalCatᵒᵖ) (p : A.obj.obj x × B.obj.obj x) :
    (fst A B).hom.app x p = p.1 := rfl

@[simp]
lemma snd_app (A B : IntSheaf.{u}) (x : IntervalCatᵒᵖ) (p : A.obj.obj x × B.obj.obj x) :
    (snd A B).hom.app x p = p.2 := rfl

@[simp]
lemma lift_app {T A B : IntSheaf.{u}} (f : T ⟶ A) (g : T ⟶ B) (x : IntervalCatᵒᵖ)
    (t : T.obj.obj x) :
    (CartesianMonoidalCategory.lift f g).hom.app x t = (f.hom.app x t, g.hom.app x t) := rfl

@[simp]
lemma tensorHom_app {A B C D : IntSheaf.{u}} (f : A ⟶ B) (g : C ⟶ D) (x : IntervalCatᵒᵖ)
    (p : A.obj.obj x × C.obj.obj x) :
    (f ⊗ₘ g).hom.app x p = (f.hom.app x p.1, g.hom.app x p.2) := rfl

@[simp]
lemma associator_hom_app (A B C : IntSheaf.{u}) (x : IntervalCatᵒᵖ)
    (p : (A.obj.obj x × B.obj.obj x) × C.obj.obj x) :
    (α_ A B C).hom.hom.app x p = (p.1.1, (p.1.2, p.2)) := rfl

@[simp]
lemma leftUnitor_hom_app (A : IntSheaf.{u}) (x : IntervalCatᵒᵖ)
    (p : PUnit.{u + 1} × A.obj.obj x) :
    (λ_ A).hom.hom.app x p = p.2 := rfl

@[simp]
lemma rightUnitor_hom_app (A : IntSheaf.{u}) (x : IntervalCatᵒᵖ)
    (p : A.obj.obj x × PUnit.{u + 1}) :
    (ρ_ A).hom.hom.app x p = p.1 := rfl

@[simp]
lemma braiding_hom_app (A B : IntSheaf.{u}) (x : IntervalCatᵒᵖ)
    (p : A.obj.obj x × B.obj.obj x) :
    (β_ A B).hom.hom.app x p = (p.2, p.1) := rfl

/-- Explicit presheaf for the pullback of `f : A ⟶ C` and `g : B ⟶ C` in `IntSheaf`. -/
def pullbackPresheaf {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) : IntPresheaf.{u} where
  obj x := { p : A.obj.obj x × B.obj.obj x // f.hom.app x p.1 = g.hom.app x p.2 }
  map {x y} u := ↾fun p ↦
    ⟨(A.obj.map u p.1.1, B.obj.map u p.1.2), by
      have h1 := ConcreteCategory.congr_hom (f.hom.naturality u).symm p.1.1
      have h2 := ConcreteCategory.congr_hom (g.hom.naturality u).symm p.1.2
      dsimp only [Functor.comp_map, types_comp_apply] at h1 h2 ⊢
      rw [← h1, ← h2, p.2]⟩
  map_id x := by ext p <;> simp
  map_comp u v := by ext p <;> simp

instance {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    IsIntSheaf (pullbackPresheaf f g) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    have h1 : A.obj.Compatible p.1.1 p'.1.1 := by
      rw [IntPresheaf.compatible_def]
      exact congrArg (fun z : { q : _ × _ // _ } ↦ z.1.1) hcompat
    have h2 : B.obj.Compatible p.1.2 p'.1.2 := by
      rw [IntPresheaf.compatible_def]
      exact congrArg (fun z : { q : _ × _ // _ } ↦ z.1.2) hcompat
    have heq : f.hom.app _ (A.glue h1) = g.hom.app _ (B.glue h2) := by
      apply C.section_ext
      · have hf := ConcreteCategory.congr_hom
          (f.hom.naturality (IntervalHom.leftIncl ℓ ℓ').op).symm (A.glue h1)
        have hg := ConcreteCategory.congr_hom
          (g.hom.naturality (IntervalHom.leftIncl ℓ ℓ').op).symm (B.glue h2)
        dsimp at hf hg
        rw [hf, hg, A.glue_left h1, B.glue_left h2, p.2]
      · have hf := ConcreteCategory.congr_hom
          (f.hom.naturality (IntervalHom.rightIncl ℓ ℓ').op).symm (A.glue h1)
        have hg := ConcreteCategory.congr_hom
          (g.hom.naturality (IntervalHom.rightIncl ℓ ℓ').op).symm (B.glue h2)
        dsimp at hf hg
        rw [hf, hg, A.glue_right h1, B.glue_right h2, p'.2]
    refine ⟨⟨(A.glue h1, B.glue h2), heq⟩, ⟨?_, ?_⟩, fun q ⟨hql, hqr⟩ ↦ ?_⟩
    · apply Subtype.ext
      apply _root_.Prod.ext <;> [exact A.glue_left h1; exact B.glue_left h2]
    · apply Subtype.ext
      apply _root_.Prod.ext <;> [exact A.glue_right h1; exact B.glue_right h2]
    · apply Subtype.ext
      apply _root_.Prod.ext
      · exact A.glue_unique h1
          (congrArg (fun z : { q : _ × _ // _ } ↦ z.1.1) hql)
          (congrArg (fun z : { q : _ × _ // _ } ↦ z.1.1) hqr)
      · exact B.glue_unique h2
          (congrArg (fun z : { q : _ × _ // _ } ↦ z.1.2) hql)
          (congrArg (fun z : { q : _ × _ // _ } ↦ z.1.2) hqr)

/-- Explicit sheaf model for the pullback of `f : A ⟶ C` and `g : B ⟶ C` in `IntSheaf`. -/
def pullbackSheaf {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) : IntSheaf.{u} :=
  mk (pullbackPresheaf f g)

lemma pullbackSheaf_obj_obj {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) (x : IntervalCatᵒᵖ) :
    (pullbackSheaf f g).obj.obj x =
      { p : A.obj.obj x × B.obj.obj x // f.hom.app x p.1 = g.hom.app x p.2 } := rfl

/-- Left projection from `pullbackSheaf f g`. -/
def pullbackSheafFst {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    pullbackSheaf f g ⟶ A :=
  homMk { app := fun _ ↦ ↾fun p ↦ p.1.1 }

/-- Right projection from `pullbackSheaf f g`. -/
def pullbackSheafSnd {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    pullbackSheaf f g ⟶ B :=
  homMk { app := fun _ ↦ ↾fun p ↦ p.1.2 }

@[simp]
lemma pullbackSheafFst_app {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (x : IntervalCatᵒᵖ) (p : (pullbackSheaf f g).obj.obj x) :
    (pullbackSheafFst f g).hom.app x p = p.1.1 := rfl

@[simp]
lemma pullbackSheafSnd_app {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (x : IntervalCatᵒᵖ) (p : (pullbackSheaf f g).obj.obj x) :
    (pullbackSheafSnd f g).hom.app x p = p.1.2 := rfl

/-- The explicit sheaf `pullbackSheaf f g` satisfies the universal property of a pullback square. -/
theorem isPullback_pullbackSheaf {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback (pullbackSheafFst f g) (pullbackSheafSnd f g) f g := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (W := pullbackSheaf f g) (fst := pullbackSheafFst f g) (snd := pullbackSheafSnd f g)
    (by ext ℓ p; exact p.2)
    (fun s ↦ homMk
      { app := fun x ↦ ↾fun z ↦
          ⟨(s.fst.hom.app x z, s.snd.hom.app x z),
            congrArg (fun k ↦ k.hom.app x z) s.condition⟩
        naturality := fun {x y} u ↦ by
          ext z
          apply Subtype.ext
          have hf := ConcreteCategory.congr_hom (s.fst.hom.naturality u) z
          have hg := ConcreteCategory.congr_hom (s.snd.hom.naturality u) z
          dsimp only [Functor.comp_map, types_comp_apply,
            pullbackSheaf, pullbackPresheaf, mk_obj] at hf hg ⊢
          exact _root_.Prod.ext hf hg })
    (fun s ↦ by ext ℓ z; rfl)
    (fun s ↦ by ext ℓ z; rfl)
    (fun s m hm₁ hm₂ ↦ by
      ext ℓ z
      apply Subtype.ext
      exact _root_.Prod.ext
        (congrArg (fun k ↦ k.hom.app _ z) hm₁)
        (congrArg (fun k ↦ k.hom.app _ z) hm₂)))

/-- Canonical isomorphism between the categorical pullback `pullback f g` and
`pullbackSheaf f g`. -/
noncomputable def pullbackIsoPullbackSheaf {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    pullback f g ≅ pullbackSheaf f g :=
  (isPullback_pullbackSheaf f g).isoPullback.symm

@[reassoc (attr := simp)]
lemma pullbackIsoPullbackSheaf_hom_fst {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    (pullbackIsoPullbackSheaf f g).hom ≫ pullbackSheafFst f g = pullback.fst f g :=
  IsPullback.isoPullback_inv_fst _

@[reassoc (attr := simp)]
lemma pullbackIsoPullbackSheaf_hom_snd {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    (pullbackIsoPullbackSheaf f g).hom ≫ pullbackSheafSnd f g = pullback.snd f g :=
  IsPullback.isoPullback_inv_snd _

@[reassoc (attr := simp)]
lemma pullbackIsoPullbackSheaf_inv_fst {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    (pullbackIsoPullbackSheaf f g).inv ≫ pullback.fst f g = pullbackSheafFst f g :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)]
lemma pullbackIsoPullbackSheaf_inv_snd {A B C : IntSheaf.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    (pullbackIsoPullbackSheaf f g).inv ≫ pullback.snd f g = pullbackSheafSnd f g :=
  IsPullback.isoPullback_hom_snd _

/-- Explicit presheaf for the equalizer `{ x ∈ A // f x = g x }` of `f g : A ⟶ B`. -/
def equalizerPresheaf {A B : IntSheaf.{u}} (f g : A ⟶ B) : IntPresheaf.{u} where
  obj x := { a : A.obj.obj x // f.hom.app x a = g.hom.app x a }
  map {x y} u := ↾fun a ↦
    ⟨A.obj.map u a.1, by
      have hf := ConcreteCategory.congr_hom (f.hom.naturality u).symm a.1
      have hg := ConcreteCategory.congr_hom (g.hom.naturality u).symm a.1
      dsimp only [Functor.comp_map, types_comp_apply] at hf hg ⊢
      rw [← hf, ← hg, a.2]⟩
  map_id x := by ext a; simp
  map_comp u v := by ext a; simp

instance {A B : IntSheaf.{u}} (f g : A ⟶ B) :
    IsIntSheaf (equalizerPresheaf f g) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    have hcomp : A.obj.Compatible p.1 p'.1 := by
      rw [IntPresheaf.compatible_def]
      exact congrArg Subtype.val hcompat
    have heq : f.hom.app _ (A.glue hcomp) = g.hom.app _ (A.glue hcomp) := by
      apply B.section_ext
      · have hf := ConcreteCategory.congr_hom
          (f.hom.naturality (IntervalHom.leftIncl ℓ ℓ').op).symm (A.glue hcomp)
        have hg := ConcreteCategory.congr_hom
          (g.hom.naturality (IntervalHom.leftIncl ℓ ℓ').op).symm (A.glue hcomp)
        dsimp at hf hg
        rw [hf, hg, A.glue_left hcomp, p.2]
      · have hf := ConcreteCategory.congr_hom
          (f.hom.naturality (IntervalHom.rightIncl ℓ ℓ').op).symm (A.glue hcomp)
        have hg := ConcreteCategory.congr_hom
          (g.hom.naturality (IntervalHom.rightIncl ℓ ℓ').op).symm (A.glue hcomp)
        dsimp at hf hg
        rw [hf, hg, A.glue_right hcomp, p'.2]
    refine ⟨⟨A.glue hcomp, heq⟩, ⟨?_, ?_⟩, fun q ⟨hql, hqr⟩ ↦ ?_⟩
    · apply Subtype.ext; exact A.glue_left hcomp
    · apply Subtype.ext; exact A.glue_right hcomp
    · apply Subtype.ext
      exact A.glue_unique hcomp (congrArg Subtype.val hql) (congrArg Subtype.val hqr)

/-- Explicit sheaf model for the equalizer `{ a ∈ A // f a = g a }` in `IntSheaf`. -/
def equalizerSheaf {A B : IntSheaf.{u}} (f g : A ⟶ B) : IntSheaf.{u} :=
  mk (equalizerPresheaf f g)

lemma equalizerSheaf_obj_obj {A B : IntSheaf.{u}} (f g : A ⟶ B) (x : IntervalCatᵒᵖ) :
    (equalizerSheaf f g).obj.obj x = { a : A.obj.obj x // f.hom.app x a = g.hom.app x a } :=
  rfl

/-- Inclusion morphism from `equalizerSheaf f g` into `A`. -/
def equalizerSheafIncl {A B : IntSheaf.{u}} (f g : A ⟶ B) : equalizerSheaf f g ⟶ A :=
  homMk { app := fun _ ↦ ↾fun a ↦ a.1 }

@[simp]
lemma equalizerSheafIncl_app {A B : IntSheaf.{u}} (f g : A ⟶ B)
    (x : IntervalCatᵒᵖ) (a : (equalizerSheaf f g).obj.obj x) :
    (equalizerSheafIncl f g).hom.app x a = a.1 := rfl

lemma equalizerSheafIncl_condition {A B : IntSheaf.{u}} (f g : A ⟶ B) :
    equalizerSheafIncl f g ≫ f = equalizerSheafIncl f g ≫ g := by
  ext ℓ a
  exact a.2

/-- Limit fork exhibiting `equalizerSheaf f g` as the categorical equalizer of `f` and `g`. -/
def isLimitEqualizerSheaf {A B : IntSheaf.{u}} (f g : A ⟶ B) :
    IsLimit (Fork.ofι (equalizerSheafIncl f g) (equalizerSheafIncl_condition f g)) :=
  Fork.IsLimit.mk _
    (fun s ↦ homMk
      { app := fun x ↦ ↾fun z ↦
          ⟨s.ι.hom.app x z, congrArg (fun k ↦ k.hom.app x z) s.condition⟩
        naturality := fun {x y} u ↦ by
          ext z
          apply Subtype.ext
          exact ConcreteCategory.congr_hom (s.ι.hom.naturality u) z })
    (fun s ↦ by ext ℓ z; rfl)
    (fun s m hm ↦ by
      ext ℓ z
      apply Subtype.ext
      exact congrArg (fun k ↦ k.hom.app _ z) hm)

/-- Canonical isomorphism between `equalizer f g` and `equalizerSheaf f g`. -/
noncomputable def equalizerIsoEqualizerSheaf {A B : IntSheaf.{u}} (f g : A ⟶ B) :
    equalizer f g ≅ equalizerSheaf f g :=
  (equalizerIsEqualizer f g).conePointUniqueUpToIso (isLimitEqualizerSheaf f g)

@[reassoc (attr := simp)]
lemma equalizerIsoEqualizerSheaf_hom_incl {A B : IntSheaf.{u}} (f g : A ⟶ B) :
    (equalizerIsoEqualizerSheaf f g).hom ≫ equalizerSheafIncl f g = equalizer.ι f g :=
  (equalizerIsEqualizer f g).conePointUniqueUpToIso_hom_comp (isLimitEqualizerSheaf f g)
    WalkingParallelPair.zero

@[reassoc (attr := simp)]
lemma equalizerIsoEqualizerSheaf_inv_ι {A B : IntSheaf.{u}} (f g : A ⟶ B) :
    (equalizerIsoEqualizerSheaf f g).inv ≫ equalizer.ι f g = equalizerSheafIncl f g :=
  (isLimitEqualizerSheaf f g).conePointUniqueUpToIso_hom_comp (equalizerIsEqualizer f g)
    WalkingParallelPair.zero

/-- Pointwise `ι`-indexed product presheaf on `IntervalCat`. -/
def piPresheaf {ι : Type u} (F : ι → IntSheaf.{u}) : IntPresheaf.{u} where
  obj x := ∀ i : ι, (F i).obj.obj x
  map f := ↾fun p i ↦ (F i).obj.map f (p i)
  map_id x := by ext p i; simp
  map_comp f g := by ext p i; simp

instance {ι : Type u} (F : ι → IntSheaf.{u}) : IsIntSheaf (piPresheaf F) where
  existsUnique_glue {ℓ ℓ' p p'} hcompat := by
    have hcomp (i : ι) : (F i).obj.Compatible (p i) (p' i) := by
      rw [IntPresheaf.compatible_def]
      exact congrFun hcompat i
    refine ⟨fun i ↦ (F i).glue (hcomp i), ⟨?_, ?_⟩, fun q ⟨hql, hqr⟩ ↦ ?_⟩
    · funext i; exact (F i).glue_left (hcomp i)
    · funext i; exact (F i).glue_right (hcomp i)
    · funext i
      exact (F i).glue_unique (hcomp i) (congrFun hql i) (congrFun hqr i)

/-- Explicit sheaf model for the indexed product `∏ᶜ F` over `ι : Type u`. -/
def piSheaf {ι : Type u} (F : ι → IntSheaf.{u}) : IntSheaf.{u} :=
  mk (piPresheaf F)

lemma piSheaf_obj_obj {ι : Type u} (F : ι → IntSheaf.{u}) (x : IntervalCatᵒᵖ) :
    (piSheaf F).obj.obj x = ∀ i : ι, (F i).obj.obj x := rfl

/-- Projection from `piSheaf F` onto factor `i`. -/
def piSheafProj {ι : Type u} (F : ι → IntSheaf.{u}) (i : ι) : piSheaf F ⟶ F i :=
  homMk { app := fun _ ↦ ↾fun p ↦ p i }

@[simp]
lemma piSheafProj_app {ι : Type u} (F : ι → IntSheaf.{u}) (i : ι)
    (x : IntervalCatᵒᵖ) (p : ∀ j : ι, (F j).obj.obj x) :
    (piSheafProj F i).hom.app x p = p i := rfl

/-- Limit fan exhibiting `piSheaf F` as the categorical product of `F`. -/
def piSheafIsLimit {ι : Type u} (F : ι → IntSheaf.{u}) :
    IsLimit (Fan.mk (piSheaf F) (piSheafProj F)) :=
  Fan.IsLimit.mk (Fan.mk (piSheaf F) (piSheafProj F))
    (fun s ↦ homMk
      { app := fun x ↦ ↾fun z i ↦ (s.proj i).hom.app x z
        naturality := fun {x y} u ↦ by
          ext z
          funext i
          exact ConcreteCategory.congr_hom ((s.proj i).hom.naturality u) z })
    (fun _ _ ↦ rfl)
    (fun s m hm ↦ by
      ext ℓ z
      funext i
      exact congrArg (fun k ↦ k.hom.app _ z) (hm i))

/-- Canonical isomorphism between the categorical product `∏ᶜ F` and `piSheaf F`. -/
noncomputable def piIsoPiSheaf {ι : Type u} (F : ι → IntSheaf.{u}) :
    (∏ᶜ F) ≅ piSheaf F :=
  (productIsProduct F).conePointUniqueUpToIso (piSheafIsLimit F)

@[reassoc (attr := simp)]
lemma piIsoPiSheaf_hom_proj {ι : Type u} (F : ι → IntSheaf.{u}) (i : ι) :
    (piIsoPiSheaf F).hom ≫ piSheafProj F i = Pi.π F i :=
  (productIsProduct F).conePointUniqueUpToIso_hom_comp (piSheafIsLimit F) ⟨i⟩

@[reassoc (attr := simp)]
lemma piIsoPiSheaf_inv_π {ι : Type u} (F : ι → IntSheaf.{u}) (i : ι) :
    (piIsoPiSheaf F).inv ≫ Pi.π F i = piSheafProj F i :=
  (piSheafIsLimit F).conePointUniqueUpToIso_hom_comp (productIsProduct F) ⟨i⟩

end IntSheaf

end LimitsAndMonoidal

end Papers.arxiv_2005_04715
