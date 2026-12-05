module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Fujii, "Completeness and
   injectivity", arXiv:2005.05311, https://arxiv.org/abs/2005.05311v1, DOI:
   https://doi.org/10.1016/j.topol.2020.107503. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2005_05311.InjectiveEnvelope
public import Papers.arxiv_2005_05311.Quantales

/-!
# Enriched Categories over a Quantale, Completeness, and Kan Injectivity

This module formalizes Section 3 of Soichiro Fujii, *Completeness and
injectivity* (`arXiv:2005.05311v1`), under standard Lean axioms:

- `Q`-categories (`QCat.{u, v} Q`) enriched over an ordered monoid or quantale `Q`, together with
  specializations to preordered sets (`TwoQuantale`), Lawvere metric spaces (`LawvereQuantale`),
  generalized ultrametric spaces (`UltrametricQuantale`), and categories equipped with a faithful
  functor to a one-object monoid category (`Set M` and `CategoryTheory.SingleObj M`).
- The underlying object preorder (`QCat.ObjLE` and `ObjPreorder`), object isomorphisms
  (`QCat.IsObjIso`), poset reflections (`QCat.PosetReflection`), and skeletality
  (`QCat.IsSkeletal`).
- Powers (`QCat.IsPowerOf`), copowers (`QCat.IsCopowerOf`), order-completeness
  (`QCat.IsOrderComplete`), completeness (`QCat.IsComplete`), and conical supremum/infimum hom
  formulas (`QCat.hom_of_isLUB` and `QCat.hom_of_isGLB`).
- `Q`-functors (`QFunctor`), embeddings (`QFunctor.IsEmbedding` and `qEmbeddingProperty`), the
  category structure on `QCat.{u, v} Q`, isomorphism invariance of skeletality and completeness,
  pointwise left and right Kan extensions (`lanQFunctor` and `ranQFunctor`), and the proof that
  every skeletal and complete `Q`-category is injective (`lem_complete_injective`).

## Main declarations

- `Papers.arxiv_2005_05311.QCat`, `Papers.arxiv_2005_05311.QCat.ofPreorder`,
  `Papers.arxiv_2005_05311.twoQCatStructEquivPreorder`,
  `Papers.arxiv_2005_05311.LawvereMetricSpace`, `Papers.arxiv_2005_05311.UltrametricQCat`,
  `Papers.arxiv_2005_05311.PowMonoidCat`, `Papers.arxiv_2005_05311.powMonoidForget`.
- `Papers.arxiv_2005_05311.ObjPreorder`, `Papers.arxiv_2005_05311.QCat.ObjLE`,
  `Papers.arxiv_2005_05311.QCat.IsObjIso`, `Papers.arxiv_2005_05311.QCat.PosetReflection`,
  `Papers.arxiv_2005_05311.QCat.IsSkeletal`.
- `Papers.arxiv_2005_05311.QCat.IsPowerOf`, `Papers.arxiv_2005_05311.QCat.IsCopowerOf`,
  `Papers.arxiv_2005_05311.QCat.IsPowered`, `Papers.arxiv_2005_05311.QCat.IsCopowered`,
  `Papers.arxiv_2005_05311.QCat.IsOrderComplete`, `Papers.arxiv_2005_05311.QCat.IsComplete`,
  `Papers.arxiv_2005_05311.QCat.hom_of_isLUB`, `Papers.arxiv_2005_05311.QCat.hom_of_isGLB`.
- `Papers.arxiv_2005_05311.QFunctor`, `Papers.arxiv_2005_05311.QFunctor.IsEmbedding`,
  `Papers.arxiv_2005_05311.qEmbeddingProperty`, `Papers.arxiv_2005_05311.QCat.IsInjective`,
  `Papers.arxiv_2005_05311.lanQFunctor`, `Papers.arxiv_2005_05311.ranQFunctor`,
  `Papers.arxiv_2005_05311.lem_complete_injective`,
  `Papers.arxiv_2005_05311.comp_eq_iff_lanQFunctor_le_and_le_ranQFunctor`.

## Source correspondence

- : `QCat`, `ObjPreorder`, `QCat.ObjLE`, `QCat.IsObjIso`, `QCat.IsSkeletal`,
  `QCat.IsPowerOf`, `QCat.IsCopowerOf`, `QFunctor`, `QFunctor.IsEmbedding`, `qEmbeddingProperty`,
  `QCat.IsInjective`.
- : `QCat.ofPreorder`, `QCat.toPreorderOnOb`, `twoQCatStructEquivPreorder`.
- : `LawvereMetricSpace`, `LawvereMetricSpace.edist`,
  `LawvereMetricSpace.ofPseudoEMetricSpace`, `LawvereMetricSpace.ofMetricSpace`,
  `LawvereMetricSpace.infiniteDistFin2`, `LawvereMetricSpace.asymmetricDistFin2`,
  `LawvereMetricSpace.indiscreteZeroDistFin2`.
- Generalized ultrametric and powerset-monoid examples: `UltrametricQCat`, `PowMonoidCat`,
  `powMonoidForget`, `QCat.ofFunctorToSingleObj`.
- : `QCat.IsPowered`, `QCat.IsCopowered`, `QCat.IsOrderComplete`,
  `QCat.IsComplete`.
- : `lanQFunctor`, `ranQFunctor`, `lanQFunctor_comp_eq`,
  `ranQFunctor_comp_eq`, `lem_complete_injective`,
  `comp_eq_iff_lanQFunctor_le_and_le_ranQFunctor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_05311

universe u v u₁ u₂ u₃

open CategoryTheory
open scoped ENNReal Quantale Pointwise

/-! ### Enriched Categories over an Ordered Monoid or Quantale -/

/-- A `Q`-category over an ordered monoid (in particular, a quantale) `Q`, consisting of a type of
objects `ob` and enriched hom-values `hom c c' : Q` satisfying the identity and composition
inequalities. -/
structure QCat (Q : Type v) [Monoid Q] [Preorder Q] : Type (max u v + 1) where
  /-- Type of objects of the `Q`-category. -/
  ob : Type (max u v)
  /-- Enriched hom-element in `Q` from the first object to the second. -/
  hom : ob → ob → Q
  /-- Identity inequality `1 ≤ hom c c` for every object `c`. -/
  one_le_hom_self : ∀ c : ob, 1 ≤ hom c c
  /-- Composition inequality `hom c' c'' * hom c c' ≤ hom c c''` for all objects `c, c', c''`. -/
  hom_mul_hom_le : ∀ c c' c'' : ob, hom c' c'' * hom c c' ≤ hom c c''

/-! ### Examples of `Q`-Categories -/

/-- View a preordered type `P` as a `TwoQuantale`-category whose hom-value records `c ≤ c'`. -/
abbrev QCat.ofPreorder (P : Type u) [Preorder P] : QCat.{u, 0} TwoQuantale where
  ob := P
  hom c c' := ⟨c ≤ c'⟩
  one_le_hom_self _ _ := le_rfl
  hom_mul_hom_le _ _ _ h := h.2.trans h.1

@[simp, grind =]
theorem QCat.ofPreorder_hom_val (P : Type u) [Preorder P] (c c' : P) :
    ((QCat.ofPreorder P).hom c c').val ↔ c ≤ c' := Iff.rfl

/-- Extract the underlying `Preorder` on `C.ob` from a `TwoQuantale`-category `C`. -/
@[instance_reducible]
def QCat.toPreorderOnOb (C : QCat.{u, 0} TwoQuantale) : Preorder C.ob where
  le c c' := (C.hom c c').val
  le_refl c := C.one_le_hom_self c trivial
  le_trans c c' c'' h₁ h₂ := C.hom_mul_hom_le c c' c'' ⟨h₂, h₁⟩

@[simp, grind =]
theorem QCat.toPreorderOnOb_le_iff (C : QCat.{u, 0} TwoQuantale) (c c' : C.ob) :
    @LE.le C.ob C.toPreorderOnOb.toLE c c' ↔ (C.hom c c').val := Iff.rfl

/-- Equivalence between `TwoQuantale`-category structures on a fixed type `A` and `Preorder`
structures on `A`. -/
def twoQCatStructEquivPreorder (A : Type u) :
    { hom : A → A → TwoQuantale //
      (∀ c, 1 ≤ hom c c) ∧ (∀ c c' c'', hom c' c'' * hom c c' ≤ hom c c'') } ≃
    Preorder A where
  toFun S :=
    ({ ob := A, hom := S.1, one_le_hom_self := S.2.1,
       hom_mul_hom_le := S.2.2 } : QCat.{u, 0} TwoQuantale).toPreorderOnOb
  invFun P := ⟨fun c c' ↦ ⟨@LE.le A P.toLE c c'⟩, ⟨fun c _ ↦ @le_refl A P c,
    fun c c' c'' h ↦ @le_trans A P c c' c'' h.2 h.1⟩⟩
  left_inv _ := Subtype.ext <| funext₂ fun _ _ ↦ TwoQuantale.ext rfl
  right_inv _ := Preorder.ext fun _ _ ↦ Iff.rfl

/-- A Lawvere metric space is a `Q`-category over `LawvereQuantale` (`([0, ∞], ≥, 0, +)`). -/
abbrev LawvereMetricSpace : Type (u + 1) := QCat.{u, 0} LawvereQuantale

/-- Directed extended distance `C(c, c') ∈ ℝ≥0∞` in a Lawvere metric space `C`. -/
def LawvereMetricSpace.edist (C : LawvereMetricSpace.{u}) (c c' : C.ob) : ℝ≥0∞ :=
  (C.hom c c').toENNReal

theorem LawvereMetricSpace.edist_def (C : LawvereMetricSpace.{u}) (c c' : C.ob) :
    C.edist c c' = (C.hom c c').toENNReal := rfl

/-- Zero self-distance `C(c, c) = 0` in any Lawvere metric space. -/
@[simp, grind =]
theorem LawvereMetricSpace.edist_self (C : LawvereMetricSpace.{u}) (c : C.ob) : C.edist c c = 0 :=
  nonpos_iff_eq_zero.mp (C.one_le_hom_self c)

/-- Directed triangle inequality `C(c, c'') ≤ C(c, c') + C(c', c'')` in a Lawvere metric space. -/
theorem LawvereMetricSpace.edist_triangle (C : LawvereMetricSpace.{u}) (c c' c'' : C.ob) :
    C.edist c c'' ≤ C.edist c c' + C.edist c' c'' := by
  rw [LawvereMetricSpace.edist_def, LawvereMetricSpace.edist_def, LawvereMetricSpace.edist_def]
  have h := (LawvereQuantale.le_iff _ _).mp (C.hom_mul_hom_le c c' c'')
  simpa only [LawvereQuantale.mul_toENNReal, add_comm] using h

/-- Canonical Lawvere metric space associated to a `PseudoEMetricSpace`. -/
abbrev LawvereMetricSpace.ofPseudoEMetricSpace (X : Type u) [PseudoEMetricSpace X] :
    LawvereMetricSpace.{u} where
  ob := X
  hom x y := LawvereQuantale.ofENNReal (EDist.edist x y)
  one_le_hom_self x := by
    rw [LawvereQuantale.le_iff, LawvereQuantale.toENNReal_ofENNReal,
      LawvereQuantale.one_toENNReal, PseudoEMetricSpace.edist_self]
  hom_mul_hom_le x y z := by
    rw [LawvereQuantale.le_iff, LawvereQuantale.mul_toENNReal,
      LawvereQuantale.toENNReal_ofENNReal, LawvereQuantale.toENNReal_ofENNReal,
      LawvereQuantale.toENNReal_ofENNReal]
    exact (PseudoEMetricSpace.edist_triangle x y z).trans_eq (add_comm _ _)

@[simp, grind =]
theorem LawvereMetricSpace.ofPseudoEMetricSpace_edist (X : Type u) [PseudoEMetricSpace X]
    (x y : X) : (LawvereMetricSpace.ofPseudoEMetricSpace X).edist x y = EDist.edist x y := rfl

/-- Canonical Lawvere metric space associated to a `MetricSpace`. -/
abbrev LawvereMetricSpace.ofMetricSpace (X : Type u) [MetricSpace X] : LawvereMetricSpace.{u} :=
  LawvereMetricSpace.ofPseudoEMetricSpace X

@[simp, grind =]
theorem LawvereMetricSpace.ofMetricSpace_edist (X : Type u) [MetricSpace X] (x y : X) :
    (LawvereMetricSpace.ofMetricSpace X).edist x y = EDist.edist x y := rfl

/-- Two-point Lawvere metric space with infinite distance between distinct points. -/
abbrev LawvereMetricSpace.infiniteDistFin2 : LawvereMetricSpace.{0} where
  ob := Fin 2
  hom x y := if x = y then LawvereQuantale.ofENNReal 0 else LawvereQuantale.ofENNReal ⊤
  one_le_hom_self _ := by simp
  hom_mul_hom_le x y z := by
    rw [LawvereQuantale.le_iff, LawvereQuantale.mul_toENNReal]
    by_cases hxz : x = z <;> by_cases hyz : y = z <;> by_cases hxy : x = y <;>
      simp [hxz, hyz, hxy]

/-- Witness that distance in a Lawvere metric space may take the value `⊤`. -/
theorem LawvereMetricSpace.infiniteDistFin2_edist_zero_one :
    LawvereMetricSpace.infiniteDistFin2.edist (0 : Fin 2) (1 : Fin 2) = ⊤ := rfl

/-- Two-point Lawvere metric space with asymmetric distances `d(0, 1) = 0` and `d(1, 0) = 1`. -/
abbrev LawvereMetricSpace.asymmetricDistFin2 : LawvereMetricSpace.{0} where
  ob := Fin 2
  hom x y := if x ≤ y then LawvereQuantale.ofENNReal 0 else LawvereQuantale.ofENNReal 1
  one_le_hom_self _ := by simp
  hom_mul_hom_le x y z := by
    rw [LawvereQuantale.le_iff, LawvereQuantale.mul_toENNReal]
    by_cases hxz : x ≤ z
    · simp [hxz]
    · by_cases hyz : y ≤ z <;> by_cases hxy : x ≤ y
      · exact absurd (hxy.trans hyz) hxz
      all_goals simp [hxz, hyz, hxy]

/-- Witness that distance in a Lawvere metric space need not be symmetric. -/
theorem LawvereMetricSpace.asymmetricDistFin2_edist_ne :
    LawvereMetricSpace.asymmetricDistFin2.edist (0 : Fin 2) (1 : Fin 2) ≠
      LawvereMetricSpace.asymmetricDistFin2.edist (1 : Fin 2) (0 : Fin 2) :=
  zero_ne_one

/-- Two-point indiscrete Lawvere metric space in which distinct points have mutual distance `0`. -/
abbrev LawvereMetricSpace.indiscreteZeroDistFin2 : LawvereMetricSpace.{0} where
  ob := Fin 2
  hom _ _ := LawvereQuantale.ofENNReal 0
  one_le_hom_self _ := le_rfl
  hom_mul_hom_le _ _ _ := by simp

/-- Witness that mutual zero distance in a Lawvere metric space need not imply equality. -/
theorem LawvereMetricSpace.indiscreteZeroDistFin2_edist_zero :
    LawvereMetricSpace.indiscreteZeroDistFin2.edist (0 : Fin 2) (1 : Fin 2) = 0 ∧
      LawvereMetricSpace.indiscreteZeroDistFin2.edist (1 : Fin 2) (0 : Fin 2) = 0 ∧
      (0 : Fin 2) ≠ 1 := ⟨rfl, rfl, by decide⟩

/-- A generalized ultrametric space is a `Q`-category over `UltrametricQuantale`
(`([0, ∞], ≥, 0, max)`). -/
abbrev UltrametricQCat : Type (u + 1) := QCat.{u, 0} UltrametricQuantale

/-- Extended ultrametric distance `C(c, c') ∈ ℝ≥0∞` in an `UltrametricQCat`. -/
def UltrametricQCat.edist (C : UltrametricQCat.{u}) (c c' : C.ob) : ℝ≥0∞ :=
  OrderDual.ofDual (C.hom c c').val

theorem UltrametricQCat.edist_def (C : UltrametricQCat.{u}) (c c' : C.ob) :
    C.edist c c' = OrderDual.ofDual (C.hom c c').val := rfl

/-- Zero self-distance `C(c, c) = 0` in a generalized ultrametric space. -/
@[simp, grind =]
theorem UltrametricQCat.edist_self (C : UltrametricQCat.{u}) (c : C.ob) : C.edist c c = 0 :=
  nonpos_iff_eq_zero.mp (C.one_le_hom_self c)

/-- Strong triangle inequality `C(c, c'') ≤ max (C(c, c')) (C(c', c''))` in a generalized
ultrametric space. -/
theorem UltrametricQCat.edist_ultrametric (C : UltrametricQCat.{u}) (c c' c'' : C.ob) :
    C.edist c c'' ≤ max (C.edist c c') (C.edist c' c'') := by
  rw [UltrametricQCat.edist_def, UltrametricQCat.edist_def, UltrametricQCat.edist_def]
  have h : OrderDual.ofDual (C.hom c c'').val ≤
      OrderDual.ofDual (C.hom c' c'' * C.hom c c').val := C.hom_mul_hom_le c c' c''
  exact h.trans_eq (max_comm _ _)

/-- In a `Set M`-category over a monoid `M`, `1 ∈ C.hom c c` for every object `c`. -/
theorem QCat.one_mem_hom_self {M : Type v} [Monoid M] (C : QCat.{u, v} (Set M)) (c : C.ob) :
    (1 : M) ∈ C.hom c c := C.one_le_hom_self c rfl

/-- In a `Set M`-category over a monoid `M`, `n ∈ C.hom c' c''` and `m ∈ C.hom c c'` imply
`n * m ∈ C.hom c c''`. -/
theorem QCat.mul_mem_hom {M : Type v} [Monoid M] (C : QCat.{u, v} (Set M)) {c c' c'' : C.ob}
    {n m : M} (hn : n ∈ C.hom c' c'') (hm : m ∈ C.hom c c') : n * m ∈ C.hom c c'' :=
  C.hom_mul_hom_le c c' c'' (Set.mul_mem_mul hn hm)

/-- Pointwise membership characterization of the `Q`-category axioms over `Set M`. -/
theorem powMonoidQCatAxioms_iff {M : Type v} [Monoid M] {A : Type*} (hom : A → A → Set M) :
    ((∀ c, 1 ≤ hom c c) ∧ (∀ c c' c'', hom c' c'' * hom c c' ≤ hom c c'')) ↔
      (∀ c, (1 : M) ∈ hom c c) ∧
        ∀ c c' c'' (n m : M), n ∈ hom c' c'' → m ∈ hom c c' → n * m ∈ hom c c'' := by
  refine ⟨fun ⟨h1, hmul⟩ ↦ ⟨fun c ↦ h1 c rfl,
    fun c c' c'' n m hn hm ↦ hmul c c' c'' (Set.mul_mem_mul hn hm)⟩, fun ⟨h1, hmul⟩ ↦ ?_⟩
  refine ⟨fun c _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ h1 c, ?_⟩
  rintro c c' c'' _ ⟨n, hn, m, hm, rfl⟩; exact hmul c c' c'' n m hn hm

/-- Ordinary category wrapper associated to a `Set M`-category `C`. -/
structure PowMonoidCat {M : Type v} [Monoid M] (C : QCat.{u, v} (Set M)) : Type (max u v) where
  /-- Wrap an object of `C` as an object of `PowMonoidCat C`. -/
  ofOb ::
  /-- Underlying object of `C`. -/
  toOb : C.ob

/-- Ordinary category structure on `PowMonoidCat C` with morphisms `{m : M // m ∈ C.hom c c'}`
composed via multiplication in `M`. -/
instance PowMonoidCat.instCategory {M : Type v} [Monoid M] (C : QCat.{u, v} (Set M)) :
    Category.{v} (PowMonoidCat C) where
  Hom x y := { m : M // m ∈ C.hom x.toOb y.toOb }
  id x := ⟨1, C.one_mem_hom_self x.toOb⟩
  comp f g := ⟨g.1 * f.1, C.mul_mem_hom g.2 f.2⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm

/-- Canonical forgetful functor from `PowMonoidCat C` into `SingleObj M`. -/
def powMonoidForget {M : Type v} [Monoid M] (C : QCat.{u, v} (Set M)) :
    PowMonoidCat C ⥤ SingleObj M where
  obj _ := SingleObj.star M
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance powMonoidForget_faithful {M : Type v} [Monoid M] (C : QCat.{u, v} (Set M)) :
    (powMonoidForget C).Faithful where
  map_injective h := Subtype.ext h

/-- Construct a `Set M`-category from any ordinary category equipped with a functor into
`SingleObj M`. -/
def QCat.ofFunctorToSingleObj {M : Type v} [Monoid M] {𝒟 : Type (max u v)} [Category 𝒟]
    (F : 𝒟 ⥤ SingleObj M) : QCat.{u, v} (Set M) where
  ob := 𝒟
  hom c c' := { m : M | ∃ f : c ⟶ c', F.map f = m }
  one_le_hom_self c _ hm := ⟨𝟙 c, (F.map_id c).trans (Set.mem_singleton_iff.mp hm).symm⟩
  hom_mul_hom_le _ _ _ := by rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨f, rfl⟩, rfl⟩; exact ⟨f ≫ g, F.map_comp f g⟩

/-! ### Underlying Preorder, Isomorphic Objects, and Skeletality -/

/-- Induced object relation `c ≼ c'` on a `Q`-category `C`, defined by `1 ≤ C.hom c c'`. -/
def QCat.ObjLE {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) (c c' : C.ob) : Prop :=
  1 ≤ C.hom c c'

theorem QCat.objLE_def {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) (c c' : C.ob) :
    C.ObjLE c c' ↔ 1 ≤ C.hom c c' := Iff.rfl

@[simp, grind =]
theorem QCat.objLE_iff {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) (c c' : C.ob) :
    C.ObjLE c c' ↔ 1 ≤ C.hom c c' := Iff.rfl

theorem QCat.ObjLE.refl {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) (c : C.ob) :
    C.ObjLE c c := C.one_le_hom_self c

theorem QCat.ObjLE.trans {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    {C : QCat.{u, v} Q} {c c' c'' : C.ob} (h₁ : C.ObjLE c c') (h₂ : C.ObjLE c' c'') :
    C.ObjLE c c'' := by
  rw [QCat.objLE_iff] at h₁ h₂ ⊢
  exact h₂.trans <| (mul_one (C.hom c' c'')).symm.trans_le <|
    (mul_le_mul_right h₁ (C.hom c' c'')).trans (C.hom_mul_hom_le c c' c'')

/-- Type wrapper equipping the objects of a `Q`-category `C` with the induced preorder
`x ≤ y ↔ 1 ≤ C.hom x.toOb y.toOb`. -/
@[ext]
structure ObjPreorder {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    Type (max u v) where
  /-- Wrap an object of `C` into `ObjPreorder C`. -/
  ofOb ::
  /-- Underlying object of `C`. -/
  toOb : C.ob

instance ObjPreorder.instLE {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    LE (ObjPreorder C) where le x y := C.ObjLE x.toOb y.toOb

@[simp, grind =]
theorem ObjPreorder.le_iff {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    (x y : ObjPreorder C) : x ≤ y ↔ 1 ≤ C.hom x.toOb y.toOb := Iff.rfl

instance ObjPreorder.instPreorder {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    (C : QCat.{u, v} Q) : Preorder (ObjPreorder C) where
  le_refl x := C.one_le_hom_self x.toOb
  le_trans _ _ _ h₁ h₂ := QCat.ObjLE.trans h₁ h₂

/-- Two objects `c, c'` of a `Q`-category `C` are isomorphic if both `c ≼ c'` and `c' ≼ c` hold. -/
def QCat.IsObjIso {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) (c c' : C.ob) : Prop :=
  C.ObjLE c c' ∧ C.ObjLE c' c

theorem QCat.isObjIso_def {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q)
    (c c' : C.ob) : C.IsObjIso c c' ↔ C.ObjLE c c' ∧ C.ObjLE c' c := Iff.rfl

@[simp, grind =]
theorem QCat.isObjIso_iff {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q)
    (c c' : C.ob) : C.IsObjIso c c' ↔ 1 ≤ C.hom c c' ∧ 1 ≤ C.hom c' c := Iff.rfl

theorem QCat.IsObjIso.refl {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) (c : C.ob) :
    C.IsObjIso c c := ⟨C.one_le_hom_self c, C.one_le_hom_self c⟩

theorem QCat.IsObjIso.symm {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u, v} Q}
    {c c' : C.ob} (h : C.IsObjIso c c') : C.IsObjIso c' c := ⟨h.2, h.1⟩

theorem QCat.IsObjIso.trans {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    {C : QCat.{u, v} Q} {c c' c'' : C.ob} (h₁ : C.IsObjIso c c') (h₂ : C.IsObjIso c' c'') :
    C.IsObjIso c c'' := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Isomorphic objects in `C` represent identical covariant hom-values `C.hom c d = C.hom c' d`. -/
theorem QCat.IsObjIso.hom_eq_left {Q : Type v} [Monoid Q] [PartialOrder Q] [MulLeftMono Q]
    {C : QCat.{u, v} Q} {c c' : C.ob} (h : C.IsObjIso c c') (d : C.ob) :
    C.hom c d = C.hom c' d :=
  le_antisymm
    ((mul_one (C.hom c d)).symm.trans_le <|
      (mul_le_mul_right h.2 _).trans (C.hom_mul_hom_le c' c d))
    ((mul_one (C.hom c' d)).symm.trans_le <|
      (mul_le_mul_right h.1 _).trans (C.hom_mul_hom_le c c' d))

/-- Isomorphic objects in `C` represent identical contravariant hom-values
`C.hom d c = C.hom d c'`. -/
theorem QCat.IsObjIso.hom_eq_right {Q : Type v} [Monoid Q] [PartialOrder Q] [MulRightMono Q]
    {C : QCat.{u, v} Q} {c c' : C.ob} (h : C.IsObjIso c c') (d : C.ob) :
    C.hom d c = C.hom d c' :=
  le_antisymm
    ((one_mul (C.hom d c)).symm.trans_le <|
      (mul_le_mul_left h.1 _).trans (C.hom_mul_hom_le d c c'))
    ((one_mul (C.hom d c')).symm.trans_le <|
      (mul_le_mul_left h.2 _).trans (C.hom_mul_hom_le d c' c))

/-- The poset reflection of the underlying object preorder of a `Q`-category `C`. -/
abbrev QCat.PosetReflection {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    (C : QCat.{u, v} Q) : Type (max u v) :=
  Antisymmetrization (ObjPreorder C) (· ≤ ·)

/-- A `Q`-category `C` is skeletal if isomorphic objects in `C` are equal. -/
def QCat.IsSkeletal {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) : Prop :=
  ∀ ⦃c c' : C.ob⦄, C.IsObjIso c c' → c = c'

theorem QCat.isSkeletal_def {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    C.IsSkeletal ↔ ∀ ⦃c c' : C.ob⦄, C.IsObjIso c c' → c = c' := Iff.rfl

@[simp, grind =]
theorem QCat.isSkeletal_iff {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    C.IsSkeletal ↔ ∀ ⦃c c' : C.ob⦄, 1 ≤ C.hom c c' → 1 ≤ C.hom c' c → c = c' :=
  ⟨fun h _ _ h₁ h₂ ↦ h ⟨h₁, h₂⟩, fun h _ _ ⟨h₁, h₂⟩ ↦ h h₁ h₂⟩

/-- Skeletality of `C` is equivalent to antisymmetry of `(· ≤ ·)` on `ObjPreorder C`. -/
theorem QCat.isSkeletal_iff_antisymm {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    C.IsSkeletal ↔ Std.Antisymm (α := ObjPreorder C) (· ≤ ·) :=
  ⟨fun h ↦ ⟨fun _ _ h₁ h₂ ↦ ObjPreorder.ext (h ⟨h₁, h₂⟩)⟩,
    fun ⟨h⟩ c c' ⟨h₁, h₂⟩ ↦ congrArg ObjPreorder.toOb (h ⟨c⟩ ⟨c'⟩ h₁ h₂)⟩

/-- Skeletality of `C` is equivalent to bijectivity of the quotient map to `C.PosetReflection`. -/
theorem QCat.isSkeletal_iff_bijective_toAntisymmetrization {Q : Type v} [Monoid Q] [Preorder Q]
    [MulLeftMono Q] (C : QCat.{u, v} Q) :
    C.IsSkeletal ↔ Function.Bijective (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·)) := by
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ ?_, fun q ↦ ⟨ofAntisymmetrization (· ≤ ·) q,
      toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q⟩⟩, fun h c c' hcc' ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := (toAntisymmetrization_eq (r := (· ≤ ·)) x y).mp hxy
    exact ObjPreorder.ext (h ⟨h₁, h₂⟩)
  · have heq : toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) (ObjPreorder.ofOb c) =
        toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) (ObjPreorder.ofOb c') :=
      (toAntisymmetrization_eq (r := (· ≤ ·)) (ObjPreorder.ofOb c) (ObjPreorder.ofOb c')).mpr
        ⟨hcc'.1, hcc'.2⟩
    exact congrArg ObjPreorder.toOb (h.1 heq)

/-- A `TwoQuantale`-category `C` is skeletal if and only if its underlying preorder extends to a
`PartialOrder`. -/
theorem QCat.isSkeletal_twoQuantale_iff (C : QCat.{u, 0} TwoQuantale) :
    C.IsSkeletal ↔ ∃ po : PartialOrder C.ob, po.toPreorder = C.toPreorderOnOb := by
  refine ⟨fun h ↦ ⟨{ C.toPreorderOnOb with
      le_antisymm := fun _ _ h₁ h₂ ↦ h ⟨fun _ ↦ h₁, fun _ ↦ h₂⟩ }, rfl⟩, ?_⟩
  rintro ⟨po, hpo⟩ c c' ⟨h₁, h₂⟩
  have hle : po.toLE = C.toPreorderOnOb.toLE := congrArg (@Preorder.toLE C.ob) hpo
  have hc₁ : @LE.le C.ob po.toLE c c' := hle.symm ▸ h₁ trivial
  have hc₂ : @LE.le C.ob po.toLE c' c := hle.symm ▸ h₂ trivial
  exact @le_antisymm C.ob po c c' hc₁ hc₂

/-- A Lawvere metric space `C` is skeletal if and only if mutual zero distance implies equality. -/
theorem LawvereMetricSpace.isSkeletal_iff (C : LawvereMetricSpace.{u}) :
    C.IsSkeletal ↔ ∀ ⦃c c' : C.ob⦄, C.edist c c' = 0 → C.edist c' c = 0 → c = c' := by
  simp only [QCat.isSkeletal_iff, LawvereQuantale.le_iff, LawvereQuantale.one_toENNReal,
    nonpos_iff_eq_zero, LawvereMetricSpace.edist_def]

private lemma ultrametric_one_le_iff (x : UltrametricQuantale) :
    (1 : UltrametricQuantale) ≤ x ↔ OrderDual.ofDual x.val = 0 := by
  rw [LocaleQuantale.one_eq_top, top_le_iff]
  refine ⟨fun h ↦ by rw [h]; rfl, fun h ↦ LocaleQuantale.ext (OrderDual.ofDual.injective h)⟩

/-- A generalized ultrametric space `C` is skeletal if and only if mutual zero distance implies
equality. -/
theorem UltrametricQCat.isSkeletal_iff (C : UltrametricQCat.{u}) :
    C.IsSkeletal ↔ ∀ ⦃c c' : C.ob⦄, C.edist c c' = 0 → C.edist c' c = 0 → c = c' := by
  simp only [QCat.isSkeletal_iff, UltrametricQCat.edist_def, ultrametric_one_le_iff]

/-! ### Powers, Copowers, Order-Completeness, and Completeness -/

/-- An object `c'` is a power `x ⋔ c` of `c` by `x` in `C` if `C(d, c') = x ⇨ᵣ C(d, c)` for all
`d : C.ob`. -/
def QCat.IsPowerOf {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q)
    (x : Q) (c c' : C.ob) : Prop :=
  ∀ d : C.ob, C.hom d c' = x ⇨ᵣ C.hom d c

theorem QCat.isPowerOf_def {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q)
    (x : Q) (c c' : C.ob) : C.IsPowerOf x c c' ↔ ∀ d : C.ob, C.hom d c' = x ⇨ᵣ C.hom d c := Iff.rfl

@[simp, grind =]
theorem QCat.isPowerOf_iff {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q)
    (x : Q) (c c' : C.ob) : C.IsPowerOf x c c' ↔ ∀ d : C.ob, C.hom d c' = x ⇨ᵣ C.hom d c := Iff.rfl

/-- Powers in `C` are unique up to object isomorphism. -/
theorem QCat.isPowerOf_iff_isObjIso {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    {C : QCat.{u, v} Q} {x : Q} {c c' c'' : C.ob} (hc' : C.IsPowerOf x c c') :
    C.IsPowerOf x c c'' ↔ C.IsObjIso c' c'' :=
  ⟨fun hc'' ↦ ⟨by rw [QCat.objLE_iff, hc'' c', ← hc' c']; exact C.one_le_hom_self c',
      by rw [QCat.objLE_iff, hc' c'', ← hc'' c'']; exact C.one_le_hom_self c''⟩,
    fun hiso d ↦ (hiso.symm.hom_eq_right d).trans (hc' d)⟩

/-- In a skeletal `Q`-category, powers are strictly unique. -/
theorem QCat.IsPowerOf.unique_of_isSkeletal {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] {C : QCat.{u, v} Q} (hskel : C.IsSkeletal) {x : Q} {c c' c'' : C.ob}
    (hc' : C.IsPowerOf x c c') (hc'' : C.IsPowerOf x c c'') : c' = c'' :=
  hskel ((QCat.isPowerOf_iff_isObjIso hc').mp hc'')

/-- An object `c'` is a copower `x ∗ c` of `c` by `x` in `C` if `C(c', d) = x ⇨ₗ C(c, d)` for all
`d : C.ob`. -/
def QCat.IsCopowerOf {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q)
    (x : Q) (c c' : C.ob) : Prop :=
  ∀ d : C.ob, C.hom c' d = x ⇨ₗ C.hom c d

theorem QCat.isCopowerOf_def {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q)
    (x : Q) (c c' : C.ob) :
    C.IsCopowerOf x c c' ↔ ∀ d : C.ob, C.hom c' d = x ⇨ₗ C.hom c d := Iff.rfl

@[simp, grind =]
theorem QCat.isCopowerOf_iff {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q)
    (x : Q) (c c' : C.ob) :
    C.IsCopowerOf x c c' ↔ ∀ d : C.ob, C.hom c' d = x ⇨ₗ C.hom c d := Iff.rfl

/-- Copowers in `C` are unique up to object isomorphism. -/
theorem QCat.isCopowerOf_iff_isObjIso {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    {C : QCat.{u, v} Q} {x : Q} {c c' c'' : C.ob} (hc' : C.IsCopowerOf x c c') :
    C.IsCopowerOf x c c'' ↔ C.IsObjIso c' c'' :=
  ⟨fun hc'' ↦ ⟨by rw [QCat.objLE_iff, hc' c'', ← hc'' c'']; exact C.one_le_hom_self c'',
      by rw [QCat.objLE_iff, hc'' c', ← hc' c']; exact C.one_le_hom_self c'⟩,
    fun hiso d ↦ (hiso.symm.hom_eq_left d).trans (hc' d)⟩

/-- In a skeletal `Q`-category, copowers are strictly unique. -/
theorem QCat.IsCopowerOf.unique_of_isSkeletal {Q : Type v} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] {C : QCat.{u, v} Q} (hskel : C.IsSkeletal) {x : Q} {c c' c'' : C.ob}
    (hc' : C.IsCopowerOf x c c') (hc'' : C.IsCopowerOf x c c'') : c' = c'' :=
  hskel ((QCat.isCopowerOf_iff_isObjIso hc').mp hc'')

/-- A `Q`-category `C` is powered if every object `c` admits a power `x ⋔ c` for every `x : Q`. -/
def QCat.IsPowered {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q) : Prop :=
  ∀ (x : Q) (c : C.ob), ∃ c' : C.ob, C.IsPowerOf x c c'

theorem QCat.isPowered_def {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q) :
    C.IsPowered ↔ ∀ (x : Q) (c : C.ob), ∃ c' : C.ob, C.IsPowerOf x c c' := Iff.rfl

@[simp, grind =]
theorem QCat.isPowered_iff {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q) :
    C.IsPowered ↔ ∀ (x : Q) (c : C.ob), ∃ c' : C.ob, C.IsPowerOf x c c' := Iff.rfl

/-- Chosen power object `x ⋔ c` in a powered `Q`-category. -/
noncomputable def QCat.IsPowered.power {Q : Type v} [Monoid Q] [CompleteLattice Q]
    {C : QCat.{u, v} Q} (hpow : C.IsPowered) (x : Q) (c : C.ob) : C.ob := (hpow x c).choose

theorem QCat.IsPowered.isPowerOf_power {Q : Type v} [Monoid Q] [CompleteLattice Q]
    {C : QCat.{u, v} Q} (hpow : C.IsPowered) (x : Q) (c : C.ob) :
    C.IsPowerOf x c (hpow.power x c) := (hpow x c).choose_spec

/-- A `Q`-category `C` is copowered if every object `c` admits a copower `x ∗ c` for every
`x : Q`. -/
def QCat.IsCopowered {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q) : Prop :=
  ∀ (x : Q) (c : C.ob), ∃ c' : C.ob, C.IsCopowerOf x c c'

theorem QCat.isCopowered_def {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q) :
    C.IsCopowered ↔ ∀ (x : Q) (c : C.ob), ∃ c' : C.ob, C.IsCopowerOf x c c' := Iff.rfl

@[simp, grind =]
theorem QCat.isCopowered_iff {Q : Type v} [Monoid Q] [CompleteLattice Q] (C : QCat.{u, v} Q) :
    C.IsCopowered ↔ ∀ (x : Q) (c : C.ob), ∃ c' : C.ob, C.IsCopowerOf x c c' := Iff.rfl

/-- Chosen copower object `x ∗ c` in a copowered `Q`-category. -/
noncomputable def QCat.IsCopowered.copower {Q : Type v} [Monoid Q] [CompleteLattice Q]
    {C : QCat.{u, v} Q} (hcopow : C.IsCopowered) (x : Q) (c : C.ob) : C.ob := (hcopow x c).choose

theorem QCat.IsCopowered.isCopowerOf_copower {Q : Type v} [Monoid Q] [CompleteLattice Q]
    {C : QCat.{u, v} Q} (hcopow : C.IsCopowered) (x : Q) (c : C.ob) :
    C.IsCopowerOf x c (hcopow.copower x c) := (hcopow x c).choose_spec

/-- A `Q`-category `C` is order-complete if its poset reflection `C.PosetReflection` admits a
`CompleteLattice` structure extending its canonical partial order. -/
def QCat.IsOrderComplete {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    (C : QCat.{u, v} Q) : Prop :=
  let po : PartialOrder C.PosetReflection := inferInstance
  ∃ inst : CompleteLattice C.PosetReflection, inst.toPartialOrder = po

theorem QCat.isOrderComplete_def {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    (C : QCat.{u, v} Q) :
    C.IsOrderComplete ↔
      let po : PartialOrder C.PosetReflection := inferInstance
      ∃ inst : CompleteLattice C.PosetReflection, inst.toPartialOrder = po := Iff.rfl

@[simp, grind =]
theorem QCat.isOrderComplete_iff {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    (C : QCat.{u, v} Q) :
    C.IsOrderComplete ↔
      let po : PartialOrder C.PosetReflection := inferInstance
      ∃ inst : CompleteLattice C.PosetReflection, inst.toPartialOrder = po := Iff.rfl

/-- A `Q`-category `C` is complete if it is powered, copowered, and order-complete. -/
def QCat.IsComplete {Q : Type v} [Monoid Q] [CompleteLattice Q] [MulLeftMono Q]
    (C : QCat.{u, v} Q) : Prop :=
  C.IsPowered ∧ C.IsCopowered ∧ C.IsOrderComplete

theorem QCat.isComplete_def {Q : Type v} [Monoid Q] [CompleteLattice Q] [MulLeftMono Q]
    (C : QCat.{u, v} Q) : C.IsComplete ↔ C.IsPowered ∧ C.IsCopowered ∧ C.IsOrderComplete := Iff.rfl

@[simp, grind =]
theorem QCat.isComplete_iff {Q : Type v} [Monoid Q] [CompleteLattice Q] [MulLeftMono Q]
    (C : QCat.{u, v} Q) : C.IsComplete ↔ C.IsPowered ∧ C.IsCopowered ∧ C.IsOrderComplete := Iff.rfl

/-- Order-completeness of `C` is equivalent to every subset of `ObjPreorder C` admitting a least
upper bound. -/
theorem QCat.isOrderComplete_iff_forall_exists_isLUB {Q : Type v} [Monoid Q] [Preorder Q]
    [MulLeftMono Q] (C : QCat.{u, v} Q) :
    C.IsOrderComplete ↔ ∀ S : Set (ObjPreorder C), ∃ a : ObjPreorder C, IsLUB S a := by
  let po : PartialOrder C.PosetReflection := inferInstance
  refine ⟨?_, fun hsup ↦ ?_⟩
  · rintro ⟨inst, hpo⟩ S
    let q : C.PosetReflection :=
      @SupSet.sSup C.PosetReflection inst.toSupSet
        (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) '' S)
    have hq : @IsLUB C.PosetReflection inst.toLE
        (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) '' S) q :=
      @isLUB_sSup C.PosetReflection inst.toCompleteSemilatticeSup _
    rw [congrArg (fun p : PartialOrder C.PosetReflection ↦ p.toPreorder.toLE) hpo] at hq
    refine ⟨ofAntisymmetrization (· ≤ ·) q, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · rw [← toAntisymmetrization_le_toAntisymmetrization_iff,
        toAntisymmetrization_ofAntisymmetrization]
      exact hq.1 ⟨x, hx, rfl⟩
    · rw [← toAntisymmetrization_le_toAntisymmetrization_iff,
        toAntisymmetrization_ofAntisymmetrization]
      refine hq.2 ?_; rintro _ ⟨x, hx, rfl⟩
      exact toAntisymmetrization_le_toAntisymmetrization_iff.mpr (hb hx)
  · classical
    let supFn : SupSet C.PosetReflection :=
      ⟨fun T ↦ toAntisymmetrization (· ≤ ·)
        (hsup (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) ⁻¹' T)).choose⟩
    refine ⟨@completeLatticeOfSup C.PosetReflection po supFn fun T ↦ ?_, rfl⟩
    have ha := (hsup (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) ⁻¹' T)).choose_spec
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨x, rfl⟩ : ∃ x : ObjPreorder C, toAntisymmetrization (· ≤ ·) x = q :=
        ⟨ofAntisymmetrization (· ≤ ·) q, toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q⟩
      change toAntisymmetrization (· ≤ ·) x ≤
        toAntisymmetrization (· ≤ ·)
          (hsup (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) ⁻¹' T)).choose
      rw [toAntisymmetrization_le_toAntisymmetrization_iff]
      exact ha.1 hq
    · obtain ⟨x, rfl⟩ : ∃ x : ObjPreorder C, toAntisymmetrization (· ≤ ·) x = q :=
        ⟨ofAntisymmetrization (· ≤ ·) q, toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q⟩
      change toAntisymmetrization (· ≤ ·)
          (hsup (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) ⁻¹' T)).choose ≤
        toAntisymmetrization (· ≤ ·) x
      rw [toAntisymmetrization_le_toAntisymmetrization_iff]
      refine ha.2 fun y hy ↦ ?_
      rw [← toAntisymmetrization_le_toAntisymmetrization_iff]
      exact hq hy

/-- Order-completeness of `C` is equivalent to every subset of `ObjPreorder C` admitting a
greatest lower bound. -/
theorem QCat.isOrderComplete_iff_forall_exists_isGLB {Q : Type v} [Monoid Q] [Preorder Q]
    [MulLeftMono Q] (C : QCat.{u, v} Q) :
    C.IsOrderComplete ↔ ∀ S : Set (ObjPreorder C), ∃ a : ObjPreorder C, IsGLB S a := by
  let po : PartialOrder C.PosetReflection := inferInstance
  refine ⟨?_, fun hinf ↦ ?_⟩
  · rintro ⟨inst, hpo⟩ S
    let q : C.PosetReflection :=
      @InfSet.sInf C.PosetReflection inst.toInfSet
        (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) '' S)
    have hq : @IsGLB C.PosetReflection inst.toLE
        (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) '' S) q :=
      @isGLB_sInf C.PosetReflection inst.toCompleteSemilatticeInf _
    rw [congrArg (fun p : PartialOrder C.PosetReflection ↦ p.toPreorder.toLE) hpo] at hq
    refine ⟨ofAntisymmetrization (· ≤ ·) q, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · rw [← toAntisymmetrization_le_toAntisymmetrization_iff,
        toAntisymmetrization_ofAntisymmetrization]
      exact hq.1 ⟨x, hx, rfl⟩
    · rw [← toAntisymmetrization_le_toAntisymmetrization_iff,
        toAntisymmetrization_ofAntisymmetrization]
      refine hq.2 ?_; rintro _ ⟨x, hx, rfl⟩
      exact toAntisymmetrization_le_toAntisymmetrization_iff.mpr (hb hx)
  · classical
    let infFn : InfSet C.PosetReflection :=
      ⟨fun T ↦ toAntisymmetrization (· ≤ ·)
        (hinf (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) ⁻¹' T)).choose⟩
    refine ⟨@completeLatticeOfInf C.PosetReflection po infFn fun T ↦ ?_, rfl⟩
    have ha := (hinf (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) ⁻¹' T)).choose_spec
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨x, rfl⟩ : ∃ x : ObjPreorder C, toAntisymmetrization (· ≤ ·) x = q :=
        ⟨ofAntisymmetrization (· ≤ ·) q, toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q⟩
      change toAntisymmetrization (· ≤ ·)
          (hinf (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) ⁻¹' T)).choose ≤
        toAntisymmetrization (· ≤ ·) x
      rw [toAntisymmetrization_le_toAntisymmetrization_iff]
      exact ha.1 hq
    · obtain ⟨x, rfl⟩ : ∃ x : ObjPreorder C, toAntisymmetrization (· ≤ ·) x = q :=
        ⟨ofAntisymmetrization (· ≤ ·) q, toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q⟩
      change toAntisymmetrization (· ≤ ·) x ≤
        toAntisymmetrization (· ≤ ·)
          (hinf (toAntisymmetrization (α := ObjPreorder C) (· ≤ ·) ⁻¹' T)).choose
      rw [toAntisymmetrization_le_toAntisymmetrization_iff]
      refine ha.2 fun y hy ↦ ?_
      rw [← toAntisymmetrization_le_toAntisymmetrization_iff]
      exact hq hy

/-- Chosen indexed supremum object in an order-complete `Q`-category. -/
noncomputable def QCat.IsOrderComplete.iSupOb {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    {C : QCat.{u, v} Q} (hord : C.IsOrderComplete) {ι : Sort*} (k : ι → C.ob) : C.ob :=
  (((QCat.isOrderComplete_iff_forall_exists_isLUB C).mp hord)
    (Set.range fun i ↦ ObjPreorder.ofOb (k i))).choose.toOb

theorem QCat.IsOrderComplete.isLUB_iSupOb {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    {C : QCat.{u, v} Q} (hord : C.IsOrderComplete) {ι : Sort*} (k : ι → C.ob) :
    IsLUB (Set.range fun i ↦ ObjPreorder.ofOb (k i)) (ObjPreorder.ofOb (hord.iSupOb k)) :=
  (((QCat.isOrderComplete_iff_forall_exists_isLUB C).mp hord)
    (Set.range fun i ↦ ObjPreorder.ofOb (k i))).choose_spec

/-- Chosen indexed infimum object in an order-complete `Q`-category. -/
noncomputable def QCat.IsOrderComplete.iInfOb {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    {C : QCat.{u, v} Q} (hord : C.IsOrderComplete) {ι : Sort*} (k : ι → C.ob) : C.ob :=
  (((QCat.isOrderComplete_iff_forall_exists_isGLB C).mp hord)
    (Set.range fun i ↦ ObjPreorder.ofOb (k i))).choose.toOb

theorem QCat.IsOrderComplete.isGLB_iInfOb {Q : Type v} [Monoid Q] [Preorder Q] [MulLeftMono Q]
    {C : QCat.{u, v} Q} (hord : C.IsOrderComplete) {ι : Sort*} (k : ι → C.ob) :
    IsGLB (Set.range fun i ↦ ObjPreorder.ofOb (k i)) (ObjPreorder.ofOb (hord.iInfOb k)) :=
  (((QCat.isOrderComplete_iff_forall_exists_isGLB C).mp hord)
    (Set.range fun i ↦ ObjPreorder.ofOb (k i))).choose_spec

section ConicalFormulas

variable {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- In a powered `Q`-category, any supremum `s` of `S` in `ObjPreorder C` satisfies the conical
colimit hom formula `C.hom s d = ⨅ a ∈ S, C.hom a.toOb d`. -/
theorem QCat.hom_of_isLUB {C : QCat.{u, v} Q} (hpow : C.IsPowered) {S : Set (ObjPreorder C)}
    {s : C.ob} (hs : IsLUB S (ObjPreorder.ofOb s)) (d : C.ob) :
    C.hom s d = ⨅ a ∈ S, C.hom a.toOb d := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  obtain ⟨d', hd'⟩ := hpow x d
  have hle : ∀ b : C.ob, x ≤ C.hom b d ↔ ObjPreorder.ofOb b ≤ ObjPreorder.ofOb d' := fun b ↦ by
    rw [ObjPreorder.le_iff, hd' b, Quantale.le_rightMulResiduation_iff, mul_one]
  rw [hle s, isLUB_le_iff hs, le_iInf₂_iff]
  exact forall₂_congr fun a _ ↦ (hle a.toOb).symm

/-- Indexed conical colimit hom formula in a powered `Q`-category. -/
theorem QCat.hom_of_isLUB_range {C : QCat.{u, v} Q} (hpow : C.IsPowered) {ι : Sort*}
    {k : ι → C.ob} {s : C.ob}
    (hs : IsLUB (Set.range fun i ↦ ObjPreorder.ofOb (k i)) (ObjPreorder.ofOb s)) (d : C.ob) :
    C.hom s d = ⨅ i, C.hom (k i) d := by
  rw [C.hom_of_isLUB hpow hs d, iInf_range]

/-- In a copowered `Q`-category, any infimum `m` of `S` in `ObjPreorder C` satisfies the conical
limit hom formula `C.hom d m = ⨅ a ∈ S, C.hom d a.toOb`. -/
theorem QCat.hom_of_isGLB {C : QCat.{u, v} Q} (hcopow : C.IsCopowered) {S : Set (ObjPreorder C)}
    {m : C.ob} (hm : IsGLB S (ObjPreorder.ofOb m)) (d : C.ob) :
    C.hom d m = ⨅ a ∈ S, C.hom d a.toOb := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  obtain ⟨d', hd'⟩ := hcopow x d
  have hle : ∀ b : C.ob, x ≤ C.hom d b ↔ ObjPreorder.ofOb d' ≤ ObjPreorder.ofOb b := fun b ↦ by
    rw [ObjPreorder.le_iff, hd' b, Quantale.le_leftMulResiduation_iff, one_mul]
  rw [hle m, le_isGLB_iff hm, le_iInf₂_iff]
  exact forall₂_congr fun a _ ↦ (hle a.toOb).symm

/-- Indexed conical limit hom formula in a copowered `Q`-category. -/
theorem QCat.hom_of_isGLB_range {C : QCat.{u, v} Q} (hcopow : C.IsCopowered) {ι : Sort*}
    {k : ι → C.ob} {m : C.ob}
    (hm : IsGLB (Set.range fun i ↦ ObjPreorder.ofOb (k i)) (ObjPreorder.ofOb m)) (d : C.ob) :
    C.hom d m = ⨅ i, C.hom d (k i) := by
  rw [C.hom_of_isGLB hcopow hm d, iInf_range]

end ConicalFormulas

/-! ### `Q`-Functors, Embeddings, and the Category of `Q`-Categories -/

/-- A `Q`-functor `f : C → D` between `Q`-categories is an object map satisfying
`C.hom c c' ≤ D.hom (f.obj c) (f.obj c')`. -/
@[ext]
structure QFunctor {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u₁, v} Q)
    (D : QCat.{u₂, v} Q) : Type (max u₁ u₂ v) where
  /-- Action of the `Q`-functor on objects. -/
  obj : C.ob → D.ob
  /-- Enriched functoriality inequality `C(c, c') ≤ D(f c, f c')`. -/
  map_hom : ∀ c c' : C.ob, C.hom c c' ≤ D.hom (obj c) (obj c')

/-- Identity `Q`-functor on a `Q`-category `C`. -/
def QFunctor.id {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) : QFunctor C C where
  obj c := c
  map_hom _ _ := le_rfl

@[simp, grind =]
theorem QFunctor.id_obj {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) (c : C.ob) :
    (QFunctor.id C).obj c = c := rfl

/-- Composite `g ∘ f` of two `Q`-functors `f : QFunctor C D` and `g : QFunctor D E`. -/
def QFunctor.comp {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} {E : QCat.{u₃, v} Q} (g : QFunctor D E) (f : QFunctor C D) :
    QFunctor C E where
  obj c := g.obj (f.obj c)
  map_hom c c' := (f.map_hom c c').trans (g.map_hom (f.obj c) (f.obj c'))

@[simp, grind =]
theorem QFunctor.comp_obj {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} {E : QCat.{u₃, v} Q} (g : QFunctor D E) (f : QFunctor C D) (c : C.ob) :
    (g.comp f).obj c = g.obj (f.obj c) := rfl

@[simp, grind =]
theorem QFunctor.id_comp {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} (f : QFunctor C D) : (QFunctor.id D).comp f = f := rfl

@[simp, grind =]
theorem QFunctor.comp_id {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} (f : QFunctor C D) : f.comp (QFunctor.id C) = f := rfl

theorem QFunctor.comp_assoc {Q : Type v} [Monoid Q] [Preorder Q] {B : QCat.{u, v} Q}
    {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u₃, v} Q}
    (h : QFunctor D E) (g : QFunctor C D) (f : QFunctor B C) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

theorem QFunctor.map_objLE {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} (f : QFunctor C D) {c c' : C.ob} (h : C.ObjLE c c') :
    D.ObjLE (f.obj c) (f.obj c') := LE.le.trans h (f.map_hom c c')

theorem QFunctor.map_isObjIso {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} (f : QFunctor C D) {c c' : C.ob} (h : C.IsObjIso c c') :
    D.IsObjIso (f.obj c) (f.obj c') := ⟨f.map_objLE h.1, f.map_objLE h.2⟩

/-- Ordinary category structure on `QCat.{u, v} Q` with `Q`-functors as morphisms. -/
instance QCat.instCategory {Q : Type v} [Monoid Q] [Preorder Q] :
    Category.{max u v} (QCat.{u, v} Q) where
  Hom C D := QFunctor C D
  id C := QFunctor.id C
  comp f g := g.comp f

@[simp, grind =]
theorem QCat.id_obj {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) (c : C.ob) :
    (𝟙 C : C ⟶ C).obj c = c := rfl

@[simp, grind =]
theorem QCat.comp_eq {Q : Type v} [Monoid Q] [Preorder Q] {C D E : QCat.{u, v} Q}
    (f : C ⟶ D) (g : D ⟶ E) : (f ≫ g) = g.comp f := rfl

/-- A `Q`-functor `f : C → D` is fully faithful (an embedding) if
`C.hom c c' = D.hom (f.obj c) (f.obj c')` for all `c, c' : C.ob`. -/
def QFunctor.IsEmbedding {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} (f : QFunctor C D) : Prop :=
  ∀ c c' : C.ob, C.hom c c' = D.hom (f.obj c) (f.obj c')

theorem QFunctor.isEmbedding_def {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    f.IsEmbedding ↔ ∀ c c' : C.ob, C.hom c c' = D.hom (f.obj c) (f.obj c') := Iff.rfl

@[simp, grind =]
theorem QFunctor.isEmbedding_iff {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} (f : QFunctor C D) :
    f.IsEmbedding ↔ ∀ c c' : C.ob, C.hom c c' = D.hom (f.obj c) (f.obj c') := Iff.rfl

theorem QFunctor.isEmbedding_id {Q : Type v} [Monoid Q] [Preorder Q] (C : QCat.{u, v} Q) :
    (QFunctor.id C).IsEmbedding := fun _ _ ↦ rfl

theorem QFunctor.IsEmbedding.comp {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} {E : QCat.{u₃, v} Q} {g : QFunctor D E} {f : QFunctor C D}
    (hg : g.IsEmbedding) (hf : f.IsEmbedding) : (g.comp f).IsEmbedding := fun c c' ↦
  (hf c c').trans (hg (f.obj c) (f.obj c'))

theorem QFunctor.IsEmbedding.objLE_iff {Q : Type v} [Monoid Q] [Preorder Q] {C : QCat.{u₁, v} Q}
    {D : QCat.{u₂, v} Q} {f : QFunctor C D} (hf : f.IsEmbedding) (c c' : C.ob) :
    D.ObjLE (f.obj c) (f.obj c') ↔ C.ObjLE c c' := by
  rw [QCat.objLE_iff, QCat.objLE_iff, hf c c']

theorem QFunctor.IsEmbedding.isObjIso_iff {Q : Type v} [Monoid Q] [Preorder Q]
    {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {f : QFunctor C D} (hf : f.IsEmbedding)
    (c c' : C.ob) : D.IsObjIso (f.obj c) (f.obj c') ↔ C.IsObjIso c c' := by
  rw [QCat.isObjIso_def, QCat.isObjIso_def, hf.objLE_iff, hf.objLE_iff]

/-- Every embedding out of a skeletal `Q`-category is injective on objects. -/
theorem QFunctor.IsEmbedding.injective_of_isSkeletal {Q : Type v} [Monoid Q] [Preorder Q]
    {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} (hskel : C.IsSkeletal) {f : QFunctor C D}
    (hf : f.IsEmbedding) : Function.Injective f.obj := fun c c' h ↦
  hskel ((hf.isObjIso_iff c c').mp (h ▸ QCat.IsObjIso.refl D (f.obj c)))

/-- Witness that an embedding of `Q`-categories need not be injective on objects when the domain is
not skeletal. -/
theorem not_forall_injective_of_isEmbedding :
    ∃ (C D : QCat.{0, 0} TwoQuantale) (f : QFunctor C D),
      f.IsEmbedding ∧ ¬ Function.Injective f.obj := by
  let C : QCat.{0, 0} TwoQuantale := ⟨Fin 2, fun _ _ ↦ ⊤, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
  let D : QCat.{0, 0} TwoQuantale := ⟨PUnit, fun _ _ ↦ ⊤, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
  refine ⟨C, D, ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ rfl, fun hinj ↦ ?_⟩
  exact absurd (hinj (rfl : PUnit.unit = PUnit.unit)) (by decide : (0 : Fin 2) ≠ 1)

/-- `TwoQuantale`-functors between preordered sets correspond to monotone maps. -/
theorem qFunctor_ofPreorder_iff {P : Type u₁} {P' : Type u₂} [Preorder P] [Preorder P']
    (f : P → P') :
    (∀ c c' : P, (QCat.ofPreorder P).hom c c' ≤ (QCat.ofPreorder P').hom (f c) (f c')) ↔
      Monotone f := Iff.rfl

/-- Construct a `TwoQuantale`-functor from a monotone map between preorders. -/
def QFunctor.ofMonotone {P : Type u₁} {P' : Type u₂} [Preorder P] [Preorder P']
    {f : P → P'} (hf : Monotone f) : QFunctor (QCat.ofPreorder P) (QCat.ofPreorder P') :=
  ⟨f, fun _ _ h ↦ hf h⟩

/-- A `TwoQuantale`-functor between preorders is an embedding iff `c ≤ c' ↔ f c ≤ f c'`. -/
theorem QFunctor.isEmbedding_ofPreorder_iff {P : Type u₁} {P' : Type u₂} [Preorder P]
    [Preorder P'] (f : QFunctor (QCat.ofPreorder P) (QCat.ofPreorder P')) :
    f.IsEmbedding ↔ ∀ c c' : P, c ≤ c' ↔ f.obj c ≤ f.obj c' :=
  ⟨fun hf c c' ↦ (congrArg TwoQuantale.val (hf c c')).to_iff,
    fun hf c c' ↦ TwoQuantale.ext (propext (hf c c'))⟩

/-- Construct an `OrderEmbedding` between partial orders from a `TwoQuantale`-embedding. -/
def QFunctor.IsEmbedding.toOrderEmbedding {P : Type u₁} {P' : Type u₂} [PartialOrder P]
    [PartialOrder P'] {f : QFunctor (QCat.ofPreorder P) (QCat.ofPreorder P')}
    (hf : f.IsEmbedding) : P ↪o P' :=
  OrderEmbedding.ofMapLEIff f.obj fun a b ↦ ((QFunctor.isEmbedding_ofPreorder_iff f).mp hf a b).symm

/-- Every `Q`-functor between Lawvere metric spaces is nonexpansive with respect to `edist`. -/
theorem LawvereMetricSpace.map_edist_le {C : LawvereMetricSpace.{u₁}}
    {D : LawvereMetricSpace.{u₂}} (f : QFunctor C D) (c c' : C.ob) :
    D.edist (f.obj c) (f.obj c') ≤ C.edist c c' := f.map_hom c c'

/-- A `Q`-functor between Lawvere metric spaces is an embedding iff it preserves all directed
distances. -/
theorem LawvereMetricSpace.isEmbedding_iff_edist {C : LawvereMetricSpace.{u₁}}
    {D : LawvereMetricSpace.{u₂}} (f : QFunctor C D) :
    f.IsEmbedding ↔ ∀ c c' : C.ob, D.edist (f.obj c) (f.obj c') = C.edist c c' :=
  ⟨fun hf c c' ↦ congrArg LawvereQuantale.toENNReal (hf c c').symm,
    fun hf c c' ↦ LawvereQuantale.ext (OrderDual.ofDual.injective (hf c c').symm)⟩

/-- Between `PseudoEMetricSpace`s viewed as Lawvere metric spaces, `Q`-embeddings coincide with
isometries (`Isometry`). -/
theorem LawvereMetricSpace.isEmbedding_ofPseudoEMetricSpace_iff {X : Type u₁} {Y : Type u₂}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : QFunctor (ofPseudoEMetricSpace X) (ofPseudoEMetricSpace Y)) :
    f.IsEmbedding ↔ Isometry f.obj :=
  LawvereMetricSpace.isEmbedding_iff_edist f

/-! ### Embedding Morphism Property and Categorical Isomorphisms -/

/-- Class of embeddings (`QFunctor.IsEmbedding`) as a `MorphismProperty` on `QCat.{u, v} Q`. -/
def qEmbeddingProperty (Q : Type v) [Monoid Q] [Preorder Q] : MorphismProperty (QCat.{u, v} Q) :=
  fun _ _ f ↦ f.IsEmbedding

theorem qEmbeddingProperty_def (Q : Type v) [Monoid Q] [Preorder Q] {C D : QCat.{u, v} Q}
    (f : C ⟶ D) : qEmbeddingProperty.{u, v} Q f ↔ f.IsEmbedding := Iff.rfl

@[simp, grind =]
theorem qEmbeddingProperty_iff {Q : Type v} [Monoid Q] [Preorder Q] {C D : QCat.{u, v} Q}
    (f : C ⟶ D) : qEmbeddingProperty.{u, v} Q f ↔ f.IsEmbedding := Iff.rfl

instance qEmbeddingProperty.instContainsIdentities (Q : Type v) [Monoid Q] [Preorder Q] :
    (qEmbeddingProperty.{u, v} Q).ContainsIdentities where
  id_mem C := QFunctor.isEmbedding_id C

instance qEmbeddingProperty.instIsStableUnderComposition (Q : Type v) [Monoid Q] [Preorder Q] :
    (qEmbeddingProperty.{u, v} Q).IsStableUnderComposition where
  comp_mem _ _ hf hg := hg.comp hf

/-- Any isomorphism in `QCat.{u, v} Q` over a partially ordered monoid is an embedding. -/
theorem QCat.isEmbedding_of_isIso {Q : Type v} [Monoid Q] [PartialOrder Q]
    {C D : QCat.{u, v} Q} (f : C ⟶ D) [IsIso f] : f.IsEmbedding := fun c c' ↦ by
  apply le_antisymm (f.map_hom c c')
  have hinv := (inv f).map_hom (f.obj c) (f.obj c')
  have hc : (inv f).obj (f.obj c) = c :=
    congrArg (fun k : C ⟶ C ↦ k.obj c) (IsIso.hom_inv_id f)
  have hc' : (inv f).obj (f.obj c') = c' :=
    congrArg (fun k : C ⟶ C ↦ k.obj c') (IsIso.hom_inv_id f)
  rwa [hc, hc'] at hinv

/-- Any isomorphism in `QCat.{u, v} Q` induces a bijection on objects. -/
theorem QCat.bijective_of_isIso {Q : Type v} [Monoid Q] [Preorder Q]
    {C D : QCat.{u, v} Q} (f : C ⟶ D) [IsIso f] : Function.Bijective f.obj :=
  ⟨fun c c' h ↦ by
      have hc := congrArg (fun k : C ⟶ C ↦ k.obj c) (IsIso.hom_inv_id f)
      have hc' := congrArg (fun k : C ⟶ C ↦ k.obj c') (IsIso.hom_inv_id f)
      exact hc.symm.trans ((congrArg (inv f).obj h).trans hc'),
    fun d ↦ ⟨(inv f).obj d, congrArg (fun k : D ⟶ D ↦ k.obj d) (IsIso.inv_hom_id f)⟩⟩

/-- An embedding in `QCat.{u, v} Q` that is bijective on objects is an isomorphism. -/
theorem QCat.isIso_of_isEmbedding_of_bijective {Q : Type v} [Monoid Q] [Preorder Q]
    {C D : QCat.{u, v} Q} (f : C ⟶ D) (hemb : f.IsEmbedding) (hbij : Function.Bijective f.obj) :
    IsIso f := by
  let e := Equiv.ofBijective f.obj hbij
  refine ⟨⟨⟨e.symm, fun d d' ↦ ?_⟩, QFunctor.ext (funext e.symm_apply_apply),
      QFunctor.ext (funext e.apply_symm_apply)⟩⟩
  have h := hemb (e.symm d) (e.symm d')
  change C.hom (e.symm d) (e.symm d') = D.hom (e (e.symm d)) (e (e.symm d')) at h
  rw [e.apply_symm_apply, e.apply_symm_apply] at h; exact h.symm.le

instance qEmbeddingProperty.instRespectsIso (Q : Type v) [Monoid Q] [PartialOrder Q] :
    (qEmbeddingProperty.{u, v} Q).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (hf : IsIso f) ↦
    @QCat.isEmbedding_of_isIso Q _ _ _ _ f hf

/-- Skeletality is preserved along categorical isomorphisms in `QCat.{u, v} Q`. -/
theorem QCat.IsSkeletal.of_iso {Q : Type v} [Monoid Q] [PartialOrder Q]
    {C D : QCat.{u, v} Q} (e : C ≅ D) (hC : C.IsSkeletal) : D.IsSkeletal := fun d d' hdd' ↦
  (QCat.bijective_of_isIso e.inv).1 <|
    hC (((QCat.isEmbedding_of_isIso e.inv).isObjIso_iff d d').mpr hdd')

/-- Having powers is preserved along categorical isomorphisms in `QCat.{u, v} Q`. -/
theorem QCat.IsPowered.of_iso {Q : Type v} [Monoid Q] [CompleteLattice Q]
    {C D : QCat.{u, v} Q} (e : C ≅ D) (hC : C.IsPowered) : D.IsPowered := by
  have hemb_hom : e.hom.IsEmbedding := QCat.isEmbedding_of_isIso e.hom
  have hemb_inv : e.inv.IsEmbedding := QCat.isEmbedding_of_isIso e.inv
  intro x d; obtain ⟨c', hc'⟩ := hC x (e.inv.obj d); refine ⟨e.hom.obj c', fun d₀ ↦ ?_⟩
  have hid : e.hom.obj (e.inv.obj d₀) = d₀ := congrArg (fun k : D ⟶ D ↦ k.obj d₀) e.inv_hom_id
  rw [← hid, ← hemb_hom, hid, hc', hemb_inv]

/-- Having copowers is preserved along categorical isomorphisms in `QCat.{u, v} Q`. -/
theorem QCat.IsCopowered.of_iso {Q : Type v} [Monoid Q] [CompleteLattice Q]
    {C D : QCat.{u, v} Q} (e : C ≅ D) (hC : C.IsCopowered) : D.IsCopowered := by
  have hemb_hom : e.hom.IsEmbedding := QCat.isEmbedding_of_isIso e.hom
  have hemb_inv : e.inv.IsEmbedding := QCat.isEmbedding_of_isIso e.inv
  intro x d; obtain ⟨c', hc'⟩ := hC x (e.inv.obj d); refine ⟨e.hom.obj c', fun d₀ ↦ ?_⟩
  have hid : e.hom.obj (e.inv.obj d₀) = d₀ := congrArg (fun k : D ⟶ D ↦ k.obj d₀) e.inv_hom_id
  rw [← hid, ← hemb_hom, hid, hc', hemb_inv]

/-- Order-completeness is preserved along categorical isomorphisms in `QCat.{u, v} Q`. -/
theorem QCat.IsOrderComplete.of_iso {Q : Type v} [Monoid Q] [PartialOrder Q] [MulLeftMono Q]
    {C D : QCat.{u, v} Q} (e : C ≅ D) (hC : C.IsOrderComplete) : D.IsOrderComplete := by
  rw [QCat.isOrderComplete_iff_forall_exists_isLUB] at hC ⊢
  have hemb_inv : e.inv.IsEmbedding := QCat.isEmbedding_of_isIso e.inv
  intro S
  obtain ⟨⟨s⟩, hs⟩ := hC
    (Set.preimage (fun c : ObjPreorder C ↦ ObjPreorder.ofOb (e.hom.obj c.toOb)) S)
  refine ⟨⟨e.hom.obj s⟩, fun d hd ↦ ?_, fun b hb ↦ ?_⟩
  · have hinv_hom : e.hom.obj (e.inv.obj d.toOb) = d.toOb :=
      congrArg (fun k : D ⟶ D ↦ k.obj d.toOb) e.inv_hom_id
    have hc : ObjPreorder.ofOb (e.inv.obj d.toOb) ≤ ⟨s⟩ := by
      apply hs.1; change ObjPreorder.ofOb (e.hom.obj (e.inv.obj d.toOb)) ∈ S; rwa [hinv_hom]
    have hd' := e.hom.map_objLE hc; rwa [hinv_hom] at hd'
  · have hhom_inv : e.inv.obj (e.hom.obj s) = s :=
      congrArg (fun k : C ⟶ C ↦ k.obj s) e.hom_inv_id
    have hc : ObjPreorder.ofOb s ≤ ⟨e.inv.obj b.toOb⟩ := hs.2 fun c hcS ↦ by
      have hcc : e.inv.obj (e.hom.obj c.toOb) = c.toOb :=
        congrArg (fun k : C ⟶ C ↦ k.obj c.toOb) e.hom_inv_id
      have hcb' := e.inv.map_objLE (hb hcS); rwa [hcc] at hcb'
    exact (hemb_inv.objLE_iff (e.hom.obj s) b.toOb).mp (by rw [hhom_inv]; exact hc)

/-- Completeness is preserved along categorical isomorphisms in `QCat.{u, v} Q`. -/
theorem QCat.IsComplete.of_iso {Q : Type v} [Monoid Q] [CompleteLattice Q] [MulLeftMono Q]
    {C D : QCat.{u, v} Q} (e : C ≅ D) (hC : C.IsComplete) : D.IsComplete :=
  ⟨hC.1.of_iso e, hC.2.1.of_iso e, hC.2.2.of_iso e⟩

/-! ### Injectivity and Pointwise Kan Extensions -/

/-- A `Q`-category `E` is injective (with respect to embeddings) if it is `H`-injective for
`H = qEmbeddingProperty Q`. -/
def QCat.IsInjective {Q : Type v} [Monoid Q] [Preorder Q] (E : QCat.{u, v} Q) : Prop :=
  IsHInjective (qEmbeddingProperty.{u, v} Q) E

theorem QCat.isInjective_def {Q : Type v} [Monoid Q] [Preorder Q] (E : QCat.{u, v} Q) :
    E.IsInjective ↔ IsHInjective (qEmbeddingProperty.{u, v} Q) E := Iff.rfl

@[simp, grind =]
theorem QCat.isInjective_iff {Q : Type v} [Monoid Q] [Preorder Q] (E : QCat.{u, v} Q) :
    E.IsInjective ↔
      ∀ {C D : QCat.{u, v} Q} (f : C ⟶ E) (i : C ⟶ D), i.IsEmbedding → ∃ g : D ⟶ E, i ≫ g = f :=
  Iff.rfl

section KanExtensions

variable {Q : Type v} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]

/-- Pointwise left Kan extension `Lan_i f : QFunctor D E` (`d ↦ ⨆ c, D(i c, d) ∗ f c`) into a
complete `Q`-category `E`. -/
noncomputable def lanQFunctor {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hcomp : E.IsComplete) (f : QFunctor C E) (i : QFunctor C D) : QFunctor D E where
  obj d := hcomp.2.2.iSupOb fun c ↦ hcomp.2.1.copower (D.hom (i.obj c) d) (f.obj c)
  map_hom d d' := by
    rw [E.hom_of_isLUB_range hcomp.1 (hcomp.2.2.isLUB_iSupOb _) _, le_iInf_iff]
    intro c
    rw [hcomp.2.1.isCopowerOf_copower, Quantale.le_leftMulResiduation_iff]
    refine (D.hom_mul_hom_le (i.obj c) d d').trans ?_
    have hub := (hcomp.2.2.isLUB_iSupOb
      (fun c₀ ↦ hcomp.2.1.copower (D.hom (i.obj c₀) d') (f.obj c₀))).1 ⟨c, rfl⟩
    rwa [ObjPreorder.le_iff, hcomp.2.1.isCopowerOf_copower, Quantale.le_leftMulResiduation_iff,
      one_mul] at hub

/-- Hom-characterization `E((Lan_i f)(d), e) = ⨅ c, D(i c, d) ⇨ₗ E(f c, e)` of `lanQFunctor`. -/
theorem hom_lanQFunctor_left {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hcomp : E.IsComplete) (f : QFunctor C E) (i : QFunctor C D) (d : D.ob) (e : E.ob) :
    E.hom ((lanQFunctor hcomp f i).obj d) e =
      ⨅ c : C.ob, D.hom (i.obj c) d ⇨ₗ E.hom (f.obj c) e := by
  change E.hom (hcomp.2.2.iSupOb _) e = _
  rw [E.hom_of_isLUB_range hcomp.1 (hcomp.2.2.isLUB_iSupOb _) e]
  exact iInf_congr fun c ↦ hcomp.2.1.isCopowerOf_copower _ _ e

/-- Unit inequality `D(i c, d) ≤ E(f c, (Lan_i f)(d))` for the pointwise left Kan extension. -/
theorem hom_le_hom_lanQFunctor {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hcomp : E.IsComplete) (f : QFunctor C E) (i : QFunctor C D) (c : C.ob) (d : D.ob) :
    D.hom (i.obj c) d ≤ E.hom (f.obj c) ((lanQFunctor hcomp f i).obj d) := by
  have hub := (hcomp.2.2.isLUB_iSupOb
    (fun c₀ ↦ hcomp.2.1.copower (D.hom (i.obj c₀) d) (f.obj c₀))).1 ⟨c, rfl⟩
  rwa [ObjPreorder.le_iff, hcomp.2.1.isCopowerOf_copower, Quantale.le_leftMulResiduation_iff,
    one_mul] at hub

/-- When `i` is an embedding, `f(c)` and `(Lan_i f)(i(c))` are isomorphic in `E` for every `c`. -/
theorem isObjIso_lanQFunctor_apply {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hcomp : E.IsComplete) (f : QFunctor C E) {i : QFunctor C D} (hi : i.IsEmbedding)
    (c : C.ob) : E.IsObjIso (f.obj c) ((lanQFunctor hcomp f i).obj (i.obj c)) := by
  refine ⟨(D.one_le_hom_self (i.obj c)).trans (hom_le_hom_lanQFunctor hcomp f i c (i.obj c)), ?_⟩
  rw [QCat.objLE_iff, hom_lanQFunctor_left, le_iInf_iff]
  intro c'; rw [Quantale.le_leftMulResiduation_iff, one_mul, ← hi c' c]; exact f.map_hom c' c

/-- When `E` is skeletal and complete and `i` is an embedding, `(lanQFunctor hcomp f i).comp i = f`.
-/
theorem lanQFunctor_comp_eq {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hskel : E.IsSkeletal) (hcomp : E.IsComplete) (f : QFunctor C E) {i : QFunctor C D}
    (hi : i.IsEmbedding) : (lanQFunctor hcomp f i).comp i = f :=
  QFunctor.ext <| funext fun c ↦ (hskel (isObjIso_lanQFunctor_apply hcomp f hi c)).symm

/-- Pointwise right Kan extension `Ran_i f : QFunctor D E` (`d ↦ ⨅ c, D(d, i c) ⋔ f c`) into a
complete `Q`-category `E`. -/
noncomputable def ranQFunctor {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hcomp : E.IsComplete) (f : QFunctor C E) (i : QFunctor C D) : QFunctor D E where
  obj d := hcomp.2.2.iInfOb fun c ↦ hcomp.1.power (D.hom d (i.obj c)) (f.obj c)
  map_hom d d' := by
    rw [E.hom_of_isGLB_range hcomp.2.1 (hcomp.2.2.isGLB_iInfOb _) _, le_iInf_iff]
    intro c
    rw [hcomp.1.isPowerOf_power, Quantale.le_rightMulResiduation_iff]
    refine (D.hom_mul_hom_le d d' (i.obj c)).trans ?_
    have hlb := (hcomp.2.2.isGLB_iInfOb
      (fun c₀ ↦ hcomp.1.power (D.hom d (i.obj c₀)) (f.obj c₀))).1 ⟨c, rfl⟩
    rwa [ObjPreorder.le_iff, hcomp.1.isPowerOf_power, Quantale.le_rightMulResiduation_iff,
      mul_one] at hlb

/-- Hom-characterization `E(e, (Ran_i f)(d)) = ⨅ c, D(d, i c) ⇨ᵣ E(e, f c)` of `ranQFunctor`. -/
theorem hom_ranQFunctor_right {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hcomp : E.IsComplete) (f : QFunctor C E) (i : QFunctor C D) (e : E.ob) (d : D.ob) :
    E.hom e ((ranQFunctor hcomp f i).obj d) =
      ⨅ c : C.ob, D.hom d (i.obj c) ⇨ᵣ E.hom e (f.obj c) := by
  change E.hom e (hcomp.2.2.iInfOb _) = _
  rw [E.hom_of_isGLB_range hcomp.2.1 (hcomp.2.2.isGLB_iInfOb _) e]
  exact iInf_congr fun c ↦ hcomp.1.isPowerOf_power _ _ e

/-- Counit inequality `D(d, i c) ≤ E((Ran_i f)(d), f c)` for the pointwise right Kan extension. -/
theorem hom_le_hom_ranQFunctor {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hcomp : E.IsComplete) (f : QFunctor C E) (i : QFunctor C D) (d : D.ob) (c : C.ob) :
    D.hom d (i.obj c) ≤ E.hom ((ranQFunctor hcomp f i).obj d) (f.obj c) := by
  have hlb := (hcomp.2.2.isGLB_iInfOb
    (fun c₀ ↦ hcomp.1.power (D.hom d (i.obj c₀)) (f.obj c₀))).1 ⟨c, rfl⟩
  rwa [ObjPreorder.le_iff, hcomp.1.isPowerOf_power, Quantale.le_rightMulResiduation_iff,
    mul_one] at hlb

/-- When `i` is an embedding, `f(c)` and `(Ran_i f)(i(c))` are isomorphic in `E` for every `c`. -/
theorem isObjIso_ranQFunctor_apply {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hcomp : E.IsComplete) (f : QFunctor C E) {i : QFunctor C D} (hi : i.IsEmbedding)
    (c : C.ob) : E.IsObjIso (f.obj c) ((ranQFunctor hcomp f i).obj (i.obj c)) := by
  refine ⟨?_, (D.one_le_hom_self (i.obj c)).trans (hom_le_hom_ranQFunctor hcomp f i (i.obj c) c)⟩
  rw [QCat.objLE_iff, hom_ranQFunctor_right, le_iInf_iff]
  intro c'; rw [Quantale.le_rightMulResiduation_iff, mul_one, ← hi c c']; exact f.map_hom c c'

/-- When `E` is skeletal and complete and `i` is an embedding, `(ranQFunctor hcomp f i).comp i = f`.
-/
theorem ranQFunctor_comp_eq {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q} {E : QCat.{u, v} Q}
    (hskel : E.IsSkeletal) (hcomp : E.IsComplete) (f : QFunctor C E) {i : QFunctor C D}
    (hi : i.IsEmbedding) : (ranQFunctor hcomp f i).comp i = f :=
  QFunctor.ext <| funext fun c ↦ (hskel (isObjIso_ranQFunctor_apply hcomp f hi c)).symm

/-- Every skeletal and complete `Q`-category is injective with respect to embeddings. -/
theorem lem_complete_injective {E : QCat.{u, v} Q} (hskel : E.IsSkeletal) (hcomp : E.IsComplete) :
    E.IsInjective := fun f i hi ↦
  ⟨lanQFunctor hcomp f i, lanQFunctor_comp_eq hskel hcomp f hi⟩

/-- Extremal characterization of extensions along an embedding `i`: into a skeletal and complete
`Q`-category `E`, a `Q`-functor `g : QFunctor D E` satisfies `g.comp i = f` if and only if
`Lan_i f ≤ g ≤ Ran_i f` pointwise with respect to `E.ObjLE`. -/
theorem comp_eq_iff_lanQFunctor_le_and_le_ranQFunctor {C : QCat.{u₁, v} Q} {D : QCat.{u₂, v} Q}
    {E : QCat.{u, v} Q} (hskel : E.IsSkeletal) (hcomp : E.IsComplete) (f : QFunctor C E)
    {i : QFunctor C D} (hi : i.IsEmbedding) (g : QFunctor D E) :
    g.comp i = f ↔
      ∀ d : D.ob, E.ObjLE ((lanQFunctor hcomp f i).obj d) (g.obj d) ∧
        E.ObjLE (g.obj d) ((ranQFunctor hcomp f i).obj d) := by
  refine ⟨fun hgf d ↦ ?_, fun hbd ↦ QFunctor.ext <| funext fun c ↦ ?_⟩
  · have hfc : ∀ c : C.ob, g.obj (i.obj c) = f.obj c := fun c ↦
      congrArg (fun k : QFunctor C E ↦ k.obj c) hgf
    refine ⟨?_, ?_⟩
    · rw [QCat.objLE_iff, hom_lanQFunctor_left, le_iInf_iff]
      intro c; rw [Quantale.le_leftMulResiduation_iff, one_mul, ← hfc c]
      exact g.map_hom (i.obj c) d
    · rw [QCat.objLE_iff, hom_ranQFunctor_right, le_iInf_iff]
      intro c; rw [Quantale.le_rightMulResiduation_iff, mul_one, ← hfc c]
      exact g.map_hom d (i.obj c)
  · obtain ⟨h₁, h₂⟩ := hbd (i.obj c)
    have hlan : (lanQFunctor hcomp f i).obj (i.obj c) = f.obj c :=
      congrArg (fun k : QFunctor C E ↦ k.obj c) (lanQFunctor_comp_eq hskel hcomp f hi)
    have hran : (ranQFunctor hcomp f i).obj (i.obj c) = f.obj c :=
      congrArg (fun k : QFunctor C E ↦ k.obj c) (ranQFunctor_comp_eq hskel hcomp f hi)
    rw [hlan] at h₁; rw [hran] at h₂
    exact hskel ⟨h₂, h₁⟩

end KanExtensions

end Papers.arxiv_2005_05311
