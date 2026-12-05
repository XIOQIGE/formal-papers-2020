module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Pardo G. and Gabriel A. Silva,
   "A category theory approach using preradicals to model information flows in networks",
   arXiv:2012.02886 (v1), https://arxiv.org/abs/2012.02886. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Module.ULift
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.PathCategory.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

/-!
# Preliminaries: Graph Filtrations, Commutative G-Modules, Persistence, and Simplicial Homology

Formalization of Section 2 and Appendix A of
Sebastian Pardo G. and Gabriel A. Silva, *A category theory approach using preradicals to model
information flows in networks* (`arXiv:2012.02886v1`):

1. **Quivers and commutative $G$-modules**: `IsCommutativeRep`, `DagVertex D`,
   `CommutativeGModule K D`, and `CommutativeGModule.ofEdgeMaps` via `CategoryTheory.Paths.lift`.
2. **Graph filtrations and singular homology persistence**: `GraphFiltration D X`,
   `GraphFiltration.ofMonotone`, `GraphFiltration.toTopDiagram`, `GraphFiltration.IsCommutativeTop`,
   `GraphFiltration.singularHomologyRep`, and `GraphFiltration.persistenceGModule`.
3. **Limits, colimits, $\varphi_M$, and persistence $P(M)$**:
   `isPreconnected_paths_of_preconnected`, `isConnected_paths_of_preconnected`,
   `limit_π_comp_colimit_ι_eq`, `persistenceMap`, `persistence`,
   `exists_chainDigraph_two_persistence_ne_bot`, and `not_limit_π_comp_colimit_ι_eq_bot_fin_two`.
4. **Appendix A — Simplicial chains, homology functoriality, and persistence**:
   `simplicialInclusion`, `simplicialInclusion_map_single`, `simplicialCycles`,
   `simplicialBoundaries`, `simplicialBoundaries_le_simplicialCycles`,
   `orderedSimplicialChainComplexFunctor`, `orderedSimplicialHomologyFunctor`,
   `orderedSimplicialHomologyFunctorObjEquiv`,
   `orderedSimplicialChainComplexHomologyEquiv_naturality`, `simplicialHomologyMapOfLE`,
   `simplicialPersistenceGroup`, `orderedSimplicialHomologyFunctor_map_range`, `chainDigraph`,
   `chainDigraphPathsFunctor`, `simplicialFiltrationGModule`,
   and `simplicialFiltrationGModuleNatIso`.

## Main declarations

- `IsCommutativeRep`, `DagVertex`, `pathMapOfEdgeMaps`, `repOfEdgeMaps`, `CommutativeGModule`,
  `CommutativeGModule.ofEdgeMaps`
- `GraphFiltration`, `GraphFiltration.ofMonotone`, `GraphFiltration.toTopDiagram`,
  `GraphFiltration.IsCommutativeTop`, `GraphFiltration.isCommutativeTop_ofMonotone`,
  `GraphFiltration.singularHomologyRep`, `GraphFiltration.isCommutativeRep_singularHomologyRep`,
  `GraphFiltration.persistenceGModule`
- `isPreconnected_paths_of_preconnected`, `isConnected_paths_of_preconnected`,
  `limit_π_comp_colimit_ι_eq`, `persistenceMap`, `persistenceMap_eq`, `persistence`,
  `not_limit_π_comp_colimit_ι_eq_bot_fin_two`, `exists_chainDigraph_two_persistence_ne_bot`
- `simplicialInclusion`, `simplicialInclusion_map_single`, `simplicialCycles`,
  `simplicialBoundaries`, `simplicialBoundaries_le_simplicialCycles`,
  `orderedSimplicialChainComplexFunctor`, `orderedSimplicialHomologyFunctor`,
  `orderedSimplicialHomologyFunctorObjEquiv`,
  `orderedSimplicialChainComplexHomologyEquiv_naturality`, `simplicialHomologyMapOfLE`,
  `simplicialPersistenceGroup`, `orderedSimplicialHomologyFunctor_map_range`, `chainDigraph`,
  `chainDigraphPathsFunctor`, `simplicialFiltrationGModule`, `simplicialFiltrationGModuleNatIso`

## Source correspondence

- `main.tex`, Section 2 (lines 92–182):
  `GraphFiltration`, `GraphFiltration.ofMonotone`, `DagVertex`, `IsCommutativeRep`,
  `CommutativeGModule`, `GraphFiltration.singularHomologyRep`,
  `GraphFiltration.persistenceGModule`, `persistenceMap`, `persistence`.
- `main.tex`, Appendix A (lines 605–621):
  `simplicialInclusion`, `simplicialCycles`, `simplicialBoundaries`,
  `simplicialBoundaries_le_simplicialCycles`, `orderedSimplicialChainComplexFunctor`,
  `orderedSimplicialHomologyFunctor`, `orderedSimplicialChainComplexHomologyEquiv_naturality`,
  `simplicialHomologyMapOfLE`, `simplicialPersistenceGroup`,
  `orderedSimplicialHomologyFunctor_map_range`, `simplicialFiltrationGModule`,
  `simplicialFiltrationGModuleNatIso`.

## Formalization notes

- In Section 2 (`main.tex`, line 121, `arXiv:2012.02886v1`), the commutative $G$-module definition
  writes $f_e : W_v \to W_u$ for $e = (u, v)$, whereas lines 111, 130, 139, 156, and Section 4 all
  use the covariant direction $f_e : W_u \to W_v$ formalized in `CommutativeGModule`.
- In Section 2 (`main.tex`, lines 171–179), $\varphi_M : \lim(M) \to \mathrm{colim}(M)$ is induced
  via $\pi_v \gg \iota_v$ under the standing assumption that the DAG is nonempty and weakly
  connected (`[Nonempty V]` and `D.toSimpleGraphInclusive.Preconnected`);
  `not_limit_π_comp_colimit_ι_eq_bot_fin_two` shows that these composites differ on `⊥`.
-/

@[expose] public section
universe u v w w'
namespace Papers.arxiv_2012_02886
open CategoryTheory CategoryTheory.Limits

/-! ### 1. Quivers, `DagVertex`, and commutative $G$-modules -/
section QuiverRepresentations

/-- A quiver representation `M : CategoryTheory.Paths V ⥤ ModuleCat R` is path-commutative if any
two directed paths with the same source and target induce the same `R`-linear morphism. -/
def IsCommutativeRep {V : Type v} [Quiver.{w'} V] {R : Type u} [Ring R]
    (M : CategoryTheory.Paths V ⥤ ModuleCat.{w} R) : Prop :=
  ∀ ⦃u v : V⦄ (p q : Quiver.Path u v), M.map p = M.map q
/-- Definitional unfolding of `IsCommutativeRep`. -/
lemma isCommutativeRep_def {V : Type v} [Quiver.{w'} V] {R : Type u} [Ring R]
    (M : CategoryTheory.Paths V ⥤ ModuleCat.{w} R) :
    IsCommutativeRep M = ∀ ⦃u v : V⦄ (p q : Quiver.Path u v), M.map p = M.map q := rfl
@[simp, grind =] theorem isCommutativeRep_iff {V : Type v} [Quiver.{w'} V] {R : Type u} [Ring R]
    {M : CategoryTheory.Paths V ⥤ ModuleCat.{w} R} :
    IsCommutativeRep M ↔ ∀ ⦃u v : V⦄ (p q : Quiver.Path u v), M.map p = M.map q := .rfl
/-- Postcomposing with any functor into `ModuleCat` preserves `IsCommutativeRep`. -/
theorem IsCommutativeRep.comp_functor {V : Type v} [Quiver.{w'} V] {R : Type u} [Ring R]
    {S : Type*} [Ring S] {M : CategoryTheory.Paths V ⥤ ModuleCat.{w} R}
    (hM : IsCommutativeRep M) (F : ModuleCat.{w} R ⥤ ModuleCat S) : IsCommutativeRep (M ⋙ F) :=
  fun _ _ p q ↦ congrArg F.map (hM p q)

/-- Wrapper equipping the vertex type `V` of `D : Digraph V` with its thin adjacency quiver
`Quiver.{0} (DagVertex D)` where `u ⟶ v` is `D.AdjHom u.val v.val`. -/
@[ext] structure DagVertex {V : Type v} (D : Digraph V) : Type v where
  /-- The underlying vertex in `V`. -/
  val : V

namespace DagVertex
variable {V : Type v} {D : Digraph V}

/-- Canonical bijection between `DagVertex D` and `V`. -/
def equiv (D : Digraph V) : DagVertex D ≃ V := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equiv_apply (u : DagVertex D) : equiv D u = u.val := rfl
@[simp, grind =] theorem equiv_symm_apply (v : V) : (equiv D).symm v = ⟨v⟩ := rfl

/-- `DagVertex D` inherits finiteness from `V`. -/
instance instFinite [Finite V] : Finite (DagVertex D) := Finite.of_equiv V (equiv D).symm
/-- `DagVertex D` inherits `Fintype` from `V`. -/
instance instFintype [Fintype V] : Fintype (DagVertex D) := Fintype.ofEquiv V (equiv D).symm
/-- `DagVertex D` is nonempty whenever `V` is nonempty. -/
instance instNonempty [Nonempty V] : Nonempty (DagVertex D) :=
  Nonempty.map (equiv D).symm inferInstance
/-- `DagVertex D` is a subsingleton whenever `V` is a subsingleton. -/
instance instSubsingleton [Subsingleton V] : Subsingleton (DagVertex D) :=
  (equiv D).injective.subsingleton
/-- `DagVertex D` inherits `Inhabited` from `V`. -/
instance instInhabited [Inhabited V] : Inhabited (DagVertex D) := ⟨⟨default⟩⟩
/-- `DagVertex D` inherits decidable equality from `V`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (DagVertex D) :=
  (equiv D).injective.decidableEq
/-- Thin quiver instance on `DagVertex D` with arrow type `D.AdjHom u.val v.val`. -/
instance instQuiverDagVertex : Quiver.{0} (DagVertex D) where Hom u v := D.AdjHom u.val v.val
/-- Every hom-type in `DagVertex D` has at most one arrow. -/
instance instSubsingletonHom (u v : DagVertex D) : Subsingleton (u ⟶ v) :=
  inferInstanceAs (Subsingleton (PLift (D.Adj u.val v.val)))

/-- Construct a quiver arrow in `DagVertex D` from `D.Adj u v`. -/
def homOfAdj {u v : V} (h : D.Adj u v) : (⟨u⟩ : DagVertex D) ⟶ ⟨v⟩ := ⟨h⟩
/-- Extract the underlying adjacency `D.Adj u.val v.val` from `e : u ⟶ v`. -/
theorem adj_of_hom {u v : DagVertex D} (e : u ⟶ v) : D.Adj u.val v.val := e.down
@[simp, grind =] theorem nonempty_hom_iff {u v : DagVertex D} :
    Nonempty (u ⟶ v) ↔ D.Adj u.val v.val := Digraph.nonempty_adjHom_iff

end DagVertex

section EdgeMaps
variable (K : Type u) [Ring K] {V : Type v} {D : Digraph V}
  (W : V → Type w) [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)]
  (f : ∀ ⦃u v : V⦄, D.Adj u v → (W u →ₗ[K] W v))

/-- Composite `K`-linear morphism $f_\gamma = f_{e_n} \circ \cdots \circ f_{e_1}$ along a path. -/
def pathMapOfEdgeMaps {u : DagVertex D} :
    ∀ {v : DagVertex D}, Quiver.Path u v → (W u.val →ₗ[K] W v.val)
  | _, .nil => LinearMap.id
  | _, .cons p e => (f e.down).comp (pathMapOfEdgeMaps p)
/-- Definitional unfolding of `pathMapOfEdgeMaps`. -/
lemma pathMapOfEdgeMaps_def {u v : DagVertex D} (p : Quiver.Path u v) :
    pathMapOfEdgeMaps K W f p =
      match p with
      | .nil => LinearMap.id
      | .cons q e => (f e.down).comp (pathMapOfEdgeMaps K W f q) := by cases p <;> rfl
@[simp, grind =] theorem pathMapOfEdgeMaps_nil (u : DagVertex D) :
    pathMapOfEdgeMaps K W f (.nil : Quiver.Path u u) = LinearMap.id := rfl
@[simp, grind =] theorem pathMapOfEdgeMaps_cons {u v z : DagVertex D}
    (p : Quiver.Path u v) (e : v ⟶ z) :
    pathMapOfEdgeMaps K W f (p.cons e) = (f e.down).comp (pathMapOfEdgeMaps K W f p) := rfl
@[simp, grind =] theorem pathMapOfEdgeMaps_toPath {u v : DagVertex D} (e : u ⟶ v) :
    pathMapOfEdgeMaps K W f e.toPath = f e.down := LinearMap.comp_id (f e.down)
/-- Path concatenation corresponds to composition of linear maps under `pathMapOfEdgeMaps`. -/
theorem pathMapOfEdgeMaps_comp {u v z : DagVertex D} (p : Quiver.Path u v) (q : Quiver.Path v z) :
    pathMapOfEdgeMaps K W f (p.comp q) =
      (pathMapOfEdgeMaps K W f q).comp (pathMapOfEdgeMaps K W f p) := by
  induction q with
  | nil => simp
  | cons _ _ ih =>
    rw [Quiver.Path.comp_cons, pathMapOfEdgeMaps_cons, pathMapOfEdgeMaps_cons, ih,
      LinearMap.comp_assoc]

/-- Quiver representation lifted from vertex `K`-modules `W` and edge maps `f`. -/
def repOfEdgeMaps : CategoryTheory.Paths (DagVertex D) ⥤ ModuleCat.{w} K :=
  CategoryTheory.Paths.lift
    ({ obj := fun u ↦ ModuleCat.of K (W u.val)
       map := fun e ↦ ModuleCat.ofHom (f e.down) } : DagVertex D ⥤q ModuleCat.{w} K)
/-- Definitional unfolding of `repOfEdgeMaps`. -/
lemma repOfEdgeMaps_def :
    repOfEdgeMaps K W f =
      CategoryTheory.Paths.lift
        ({ obj := fun u ↦ ModuleCat.of K (W u.val)
           map := fun e ↦ ModuleCat.ofHom (f e.down) } : DagVertex D ⥤q ModuleCat.{w} K) := rfl
@[simp, grind =] theorem repOfEdgeMaps_obj (u : DagVertex D) :
    (repOfEdgeMaps K W f).obj u = ModuleCat.of K (W u.val) := rfl
@[simp, grind =] theorem repOfEdgeMaps_map {u v : DagVertex D} (p : Quiver.Path u v) :
    (repOfEdgeMaps K W f).map p = ModuleCat.ofHom (pathMapOfEdgeMaps K W f p) := by
  induction p with
  | nil => rfl
  | cons _ e ih => exact congrArg (· ≫ ModuleCat.ofHom (f e.down)) ih
/-- Path-commutativity criterion for `repOfEdgeMaps K W f` in terms of `pathMapOfEdgeMaps`. -/
@[grind =] theorem isCommutativeRep_repOfEdgeMaps_iff :
    IsCommutativeRep (repOfEdgeMaps K W f) ↔
      ∀ ⦃u v : DagVertex D⦄ (p q : Quiver.Path u v),
        pathMapOfEdgeMaps K W f p = pathMapOfEdgeMaps K W f q := by
  rw [isCommutativeRep_iff]
  refine forall₂_congr fun _ _ ↦ forall₂_congr fun p q ↦ ?_
  rw [repOfEdgeMaps_map, repOfEdgeMaps_map]
  exact ⟨fun h ↦ congrArg ModuleCat.Hom.hom h, congrArg ModuleCat.ofHom⟩

end EdgeMaps

/-- A **commutative $G$-module** over `K` on `D : Digraph V`: a covariant quiver representation
`CategoryTheory.Paths (DagVertex D) ⥤ ModuleCat K` ($f_e : W_u \to W_v$ for $e = (u, v)$, matching
lines 111, 130, 139, 156, and Section 4 of `arXiv:2012.02886v1`, and correcting the swapped
$W_v \to W_u$ typo on line 121) whose parallel directed paths induce equal morphisms. -/
@[ext] structure CommutativeGModule (K : Type u) [Ring K] {V : Type v} (D : Digraph V) where
  /-- The underlying path-category representation into `ModuleCat K`. -/
  rep : CategoryTheory.Paths (DagVertex D) ⥤ ModuleCat.{w} K
  /-- Path-commutativity of the representation across parallel directed paths. -/
  comm : IsCommutativeRep rep

namespace CommutativeGModule

/-- Any two directed paths with the same endpoints act identically in a `CommutativeGModule`. -/
theorem map_eq {K : Type u} [Ring K] {V : Type v} {D : Digraph V}
    (M : CommutativeGModule.{u, v, w} K D) {u v : DagVertex D} (p q : Quiver.Path u v) :
    M.rep.map p = M.rep.map q := M.comm p q

section OfEdgeMaps
variable (K : Type u) [Ring K] {V : Type v} {D : Digraph V}
  (W : V → Type w) [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)]
  (f : ∀ ⦃u v : V⦄, D.Adj u v → (W u →ₗ[K] W v))

/-- Construct a `CommutativeGModule` from vertex `K`-modules `W` and path-commuting edge maps `f`.
-/
def ofEdgeMaps (hcomm : ∀ ⦃u v : DagVertex D⦄ (p q : Quiver.Path u v),
      pathMapOfEdgeMaps K W f p = pathMapOfEdgeMaps K W f q) :
    CommutativeGModule.{u, v, w} K D where
  rep := repOfEdgeMaps K W f
  comm := (isCommutativeRep_repOfEdgeMaps_iff K W f).mpr hcomm
/-- Definitional unfolding of `CommutativeGModule.ofEdgeMaps`. -/
lemma ofEdgeMaps_def (hcomm : ∀ ⦃u v : DagVertex D⦄ (p q : Quiver.Path u v),
      pathMapOfEdgeMaps K W f p = pathMapOfEdgeMaps K W f q) :
    ofEdgeMaps K W f hcomm =
      ⟨repOfEdgeMaps K W f, (isCommutativeRep_repOfEdgeMaps_iff K W f).mpr hcomm⟩ := rfl
@[simp, grind =] theorem ofEdgeMaps_rep (hcomm : ∀ ⦃u v : DagVertex D⦄ (p q : Quiver.Path u v),
      pathMapOfEdgeMaps K W f p = pathMapOfEdgeMaps K W f q) :
    (ofEdgeMaps K W f hcomm).rep = repOfEdgeMaps K W f := rfl

end OfEdgeMaps
end CommutativeGModule
end QuiverRepresentations

/-! ### 2. Graph filtrations and singular homology persistence modules -/

section GraphFiltration

/-- A **graph filtration** $\chi_D$ of `X` indexed by `D : Digraph V`: subsets `subspace v ⊆ X`
equipped with continuous embeddings `edgeMap h : C(subspace u, subspace v)` along edges. -/
@[ext] structure GraphFiltration {V : Type v} (D : Digraph V) (X : Type w)
    [TopologicalSpace X] where
  /-- The subset $X_v \subseteq X$ assigned to each vertex $v \in V$. -/
  subspace : V → Set X
  /-- The continuous transition map $f_e : X_u \to X_v$ along a directed edge $e = (u, v)$. -/
  edgeMap : ∀ ⦃u v : V⦄, D.Adj u v → C(subspace u, subspace v)
  /-- Every edge transition map is a topological embedding. -/
  isEmbedding_edgeMap : ∀ ⦃u v : V⦄ (h : D.Adj u v), Topology.IsEmbedding (edgeMap h)

namespace GraphFiltration
variable {V : Type v} {D : Digraph V} {X : Type w} [TopologicalSpace X]

/-- Construct a `GraphFiltration` from subsets `X_v` with $X_u \subseteq X_v$ along edges. -/
def ofMonotone (X_v : V → Set X) (hmono : ∀ ⦃u v : V⦄, D.Adj u v → X_v u ⊆ X_v v) :
    GraphFiltration D X where
  subspace := X_v
  edgeMap _ _ h := ⟨Set.inclusion (hmono h), continuous_inclusion (hmono h)⟩
  isEmbedding_edgeMap _ _ h := Topology.IsEmbedding.inclusion (hmono h)
/-- Definitional unfolding of `GraphFiltration.ofMonotone`. -/
lemma ofMonotone_def (X_v : V → Set X) (hmono : ∀ ⦃u v : V⦄, D.Adj u v → X_v u ⊆ X_v v) :
    ofMonotone (D := D) X_v hmono =
      ⟨X_v, fun _ _ h ↦ ⟨Set.inclusion (hmono h), continuous_inclusion (hmono h)⟩,
        fun _ _ h ↦ Topology.IsEmbedding.inclusion (hmono h)⟩ := rfl
@[simp, grind =] theorem ofMonotone_subspace (X_v : V → Set X)
    (hmono : ∀ ⦃u v : V⦄, D.Adj u v → X_v u ⊆ X_v v) (v : V) :
    (ofMonotone (D := D) X_v hmono).subspace v = X_v v := rfl
/-- Pointwise coercion of `(ofMonotone X_v hmono).edgeMap h` into the ambient space `X`. -/
@[grind =] theorem ofMonotone_edgeMap_coe (X_v : V → Set X)
    (hmono : ∀ ⦃u v : V⦄, D.Adj u v → X_v u ⊆ X_v v) {u v : V} (h : D.Adj u v) (x : X_v u) :
    (((ofMonotone (D := D) X_v hmono).edgeMap h x) : X) = x.1 := rfl

/-- Diagram `CategoryTheory.Paths (DagVertex D) ⥤ TopCat` lifted from a graph filtration `χ`. -/
def toTopDiagram (χ : GraphFiltration D X) : CategoryTheory.Paths (DagVertex D) ⥤ TopCat.{w} :=
  CategoryTheory.Paths.lift
    ({ obj := fun u ↦ TopCat.of (χ.subspace u.val)
       map := fun e ↦ TopCat.ofHom (χ.edgeMap e.down) } : DagVertex D ⥤q TopCat.{w})
/-- Definitional unfolding of `GraphFiltration.toTopDiagram`. -/
lemma toTopDiagram_def (χ : GraphFiltration D X) :
    χ.toTopDiagram =
      CategoryTheory.Paths.lift
        ({ obj := fun u ↦ TopCat.of (χ.subspace u.val)
           map := fun e ↦ TopCat.ofHom (χ.edgeMap e.down) } : DagVertex D ⥤q TopCat.{w}) := rfl
@[simp, grind =] theorem toTopDiagram_obj (χ : GraphFiltration D X) (u : DagVertex D) :
    χ.toTopDiagram.obj u = TopCat.of (χ.subspace u.val) := rfl
@[simp, grind =] theorem toTopDiagram_map_nil (χ : GraphFiltration D X) (u : DagVertex D) :
    χ.toTopDiagram.map (.nil : Quiver.Path u u) = 𝟙 (TopCat.of (χ.subspace u.val)) := rfl
@[simp, grind =] theorem toTopDiagram_map_cons (χ : GraphFiltration D X)
    {u v z : DagVertex D} (p : Quiver.Path u v) (e : v ⟶ z) :
    χ.toTopDiagram.map (p.cons e) = χ.toTopDiagram.map p ≫ TopCat.ofHom (χ.edgeMap e.down) := rfl
@[simp, grind =] theorem toTopDiagram_map_toPath (χ : GraphFiltration D X)
    {u v : DagVertex D} (e : u ⟶ v) :
    χ.toTopDiagram.map e.toPath = TopCat.ofHom (χ.edgeMap e.down) :=
  CategoryTheory.Paths.lift_toPath _ e

/-- Topological path-commutativity of `χ.toTopDiagram`. -/
def IsCommutativeTop (χ : GraphFiltration D X) : Prop :=
  ∀ ⦃u v : DagVertex D⦄ (p q : Quiver.Path u v), χ.toTopDiagram.map p = χ.toTopDiagram.map q
/-- Definitional unfolding of `GraphFiltration.IsCommutativeTop`. -/
lemma isCommutativeTop_def (χ : GraphFiltration D X) :
    χ.IsCommutativeTop =
      ∀ ⦃u v : DagVertex D⦄ (p q : Quiver.Path u v),
        χ.toTopDiagram.map p = χ.toTopDiagram.map q := rfl
@[simp, grind =] theorem isCommutativeTop_iff {χ : GraphFiltration D X} :
    χ.IsCommutativeTop ↔
      ∀ ⦃u v : DagVertex D⦄ (p q : Quiver.Path u v),
        χ.toTopDiagram.map p = χ.toTopDiagram.map q := .rfl

private theorem ofMonotone_toTopDiagram_map_coe (X_v : V → Set X)
    (hmono : ∀ ⦃u v : V⦄, D.Adj u v → X_v u ⊆ X_v v)
    {u v : DagVertex D} (p : Quiver.Path u v) (x : X_v u.val) :
    ((((ofMonotone (D := D) X_v hmono).toTopDiagram.map p).hom x).1 : X) = x.1 := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (Set.inclusion (hmono e.down)
      (((ofMonotone (D := D) X_v hmono).toTopDiagram.map p).hom x)).1 = x.1
    exact ih

/-- Every subset-inclusion graph filtration `GraphFiltration.ofMonotone` satisfies
`IsCommutativeTop` unconditionally. -/
theorem isCommutativeTop_ofMonotone (X_v : V → Set X)
    (hmono : ∀ ⦃u v : V⦄, D.Adj u v → X_v u ⊆ X_v v) :
    (ofMonotone (D := D) X_v hmono).IsCommutativeTop := by
  intro u v p q; apply TopCat.hom_ext; ext x : 1
  exact Subtype.ext ((ofMonotone_toTopDiagram_map_coe X_v hmono p x).trans
    (ofMonotone_toTopDiagram_map_coe X_v hmono q x).symm)

/-- The **$k$-dimensional singular homology representation** of `χ` over `K`. -/
noncomputable def singularHomologyRep (χ : GraphFiltration D X) (K : Type u) [Ring K] (k : ℕ) :
    CategoryTheory.Paths (DagVertex D) ⥤ ModuleCat.{max u w} K :=
  χ.toTopDiagram ⋙
    (AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{max u w} K) k).obj
      (ModuleCat.of K (ULift.{w} K))
/-- Definitional unfolding of `GraphFiltration.singularHomologyRep`. -/
lemma singularHomologyRep_def (χ : GraphFiltration D X) (K : Type u) [Ring K] (k : ℕ) :
    χ.singularHomologyRep K k =
      χ.toTopDiagram ⋙
        (AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{max u w} K) k).obj
          (ModuleCat.of K (ULift.{w} K)) := rfl
@[simp, grind =] theorem singularHomologyRep_obj (χ : GraphFiltration D X)
    (K : Type u) [Ring K] (k : ℕ) (u : DagVertex D) :
    (χ.singularHomologyRep K k).obj u =
      ((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{max u w} K) k).obj
        (ModuleCat.of K (ULift.{w} K))).obj (TopCat.of (χ.subspace u.val)) := rfl
@[simp, grind =] theorem singularHomologyRep_map (χ : GraphFiltration D X)
    (K : Type u) [Ring K] (k : ℕ) {u v : DagVertex D} (p : Quiver.Path u v) :
    (χ.singularHomologyRep K k).map p =
      ((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{max u w} K) k).obj
        (ModuleCat.of K (ULift.{w} K))).map (χ.toTopDiagram.map p) := rfl

/-- If `χ` satisfies `χ.IsCommutativeTop`, then `χ.singularHomologyRep K k` is path-commutative. -/
theorem isCommutativeRep_singularHomologyRep (χ : GraphFiltration D X) (K : Type u) [Ring K]
    (k : ℕ) (hcomm : χ.IsCommutativeTop) : IsCommutativeRep (χ.singularHomologyRep K k) :=
  fun _ _ p q ↦ congrArg
    ((AlgebraicTopology.singularHomologyFunctor.{w} (ModuleCat.{max u w} K) k).obj
      (ModuleCat.of K (ULift.{w} K))).map (hcomm p q)

/-- The **$k$-dimensional persistence module** of a path-commutative graph filtration `χ`. -/
noncomputable def persistenceGModule (χ : GraphFiltration D X) (K : Type u) [Ring K] (k : ℕ)
    (hcomm : χ.IsCommutativeTop) : CommutativeGModule.{u, v, max u w} K D where
  rep := χ.singularHomologyRep K k
  comm := χ.isCommutativeRep_singularHomologyRep K k hcomm
/-- Definitional unfolding of `GraphFiltration.persistenceGModule`. -/
lemma persistenceGModule_def (χ : GraphFiltration D X) (K : Type u) [Ring K] (k : ℕ)
    (hcomm : χ.IsCommutativeTop) : χ.persistenceGModule K k hcomm =
      ⟨χ.singularHomologyRep K k, χ.isCommutativeRep_singularHomologyRep K k hcomm⟩ := rfl
@[simp, grind =] theorem persistenceGModule_rep (χ : GraphFiltration D X)
    (K : Type u) [Ring K] (k : ℕ) (hcomm : χ.IsCommutativeTop) :
    (χ.persistenceGModule K k hcomm).rep = χ.singularHomologyRep K k := rfl

end GraphFiltration
end GraphFiltration

/-! ### 3. Limits, colimits, the persistence morphism $\varphi_M$, and $P(M)$ -/

section Persistence

/-- If `D.toSimpleGraphInclusive` is preconnected, then `CategoryTheory.Paths (DagVertex D)` is
preconnected (`CategoryTheory.IsPreconnected`). -/
theorem isPreconnected_paths_of_preconnected {V : Type v} {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    CategoryTheory.IsPreconnected (CategoryTheory.Paths (DagVertex D)) := by
  refine CategoryTheory.zigzag_isPreconnected fun ⟨u₀⟩ ⟨v₀⟩ ↦ ?_
  obtain ⟨w⟩ := hconn u₀ v₀
  induction w with
  | nil => exact Zigzag.refl _
  | @cons _ _ _ hxy _ ih =>
    rcases hxy.2 with hadj | hadj
    · exact (Zigzag.of_hom (DagVertex.homOfAdj hadj).toPath).trans ih
    · exact (Zigzag.of_inv (DagVertex.homOfAdj hadj).toPath).trans ih

/-- If `V` is nonempty and `D.toSimpleGraphInclusive` is preconnected, then
`CategoryTheory.Paths (DagVertex D)` is connected (`CategoryTheory.IsConnected`). -/
theorem isConnected_paths_of_preconnected {V : Type v} [Nonempty V] {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    CategoryTheory.IsConnected (CategoryTheory.Paths (DagVertex D)) :=
  { isPreconnected_paths_of_preconnected hconn with
    is_nonempty := inferInstanceAs (Nonempty (DagVertex D)) }

section PersistenceDefs
variable {K : Type u} [Ring K] {V : Type v} {D : Digraph V}

/-- On any diagram `M : CategoryTheory.Paths (DagVertex D) ⥤ ModuleCat.{max u v w} K` indexed by a
weakly preconnected digraph `D`, the composite `limit.π M u ≫ colimit.ι M u` is independent of `u`.
-/
theorem limit_π_comp_colimit_ι_eq
    (M : CategoryTheory.Paths (DagVertex D) ⥤ ModuleCat.{max u v w} K)
    (hconn : D.toSimpleGraphInclusive.Preconnected) (u v : DagVertex D) :
    limit.π M u ≫ colimit.ι M u = limit.π M v ≫ colimit.ι M v := by
  have : CategoryTheory.IsPreconnected (CategoryTheory.Paths (DagVertex D)) :=
    isPreconnected_paths_of_preconnected hconn
  exact CategoryTheory.constant_of_preserves_morphisms (fun x ↦ limit.π M x ≫ colimit.ι M x)
    (fun _ _ f ↦ by rw [← colimit.w M f, ← Category.assoc, limit.w M f]) u v

/-- Canonical **persistence morphism** $\varphi_M : \lim(M) \to \mathrm{colim}(M)$ of a commutative
$G$-module `M` on a nonempty weakly preconnected digraph `D`. -/
noncomputable def persistenceMap (M : CommutativeGModule.{u, v, max u v w} K D) [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected) : limit M.rep ⟶ colimit M.rep :=
  have : CategoryTheory.IsConnected (CategoryTheory.Paths (DagVertex D)) :=
    isConnected_paths_of_preconnected hconn
  (Functor.const (CategoryTheory.Paths (DagVertex D))).preimage
    ((limit.cone M.rep).π ≫ (colimit.cocone M.rep).ι)
/-- Definitional unfolding of `persistenceMap`. -/
lemma persistenceMap_def (M : CommutativeGModule.{u, v, max u v w} K D) [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    persistenceMap M hconn =
      have : CategoryTheory.IsConnected (CategoryTheory.Paths (DagVertex D)) :=
        isConnected_paths_of_preconnected hconn
      (Functor.const (CategoryTheory.Paths (DagVertex D))).preimage
        ((limit.cone M.rep).π ≫ (colimit.cocone M.rep).ι) := rfl

/-- For every `v : V`, `persistenceMap M hconn` equals `limit.π M.rep ⟨v⟩ ≫ colimit.ι M.rep ⟨v⟩`. -/
theorem persistenceMap_eq (M : CommutativeGModule.{u, v, max u v w} K D) [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected) (v : V) :
    persistenceMap M hconn = limit.π M.rep ⟨v⟩ ≫ colimit.ι M.rep ⟨v⟩ := by
  have : CategoryTheory.IsConnected (CategoryTheory.Paths (DagVertex D)) :=
    isConnected_paths_of_preconnected hconn
  exact congrArg (fun η ↦ η.app ⟨v⟩)
    ((Functor.const (CategoryTheory.Paths (DagVertex D))).map_preimage
      ((limit.cone M.rep).π ≫ (colimit.cocone M.rep).ι))

/-- Along any path `p`, `persistenceMap M hconn` factors through `M.rep.map p`. -/
theorem persistenceMap_eq_of_path (M : CommutativeGModule.{u, v, max u v w} K D) [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected) {u v : V}
    (p : Quiver.Path (⟨u⟩ : DagVertex D) ⟨v⟩) :
    persistenceMap M hconn = limit.π M.rep ⟨u⟩ ≫ M.rep.map p ≫ colimit.ι M.rep ⟨v⟩ := by
  rw [colimit.w M.rep p, persistenceMap_eq M hconn u]

/-- The **persistence** $P(M) = \mathrm{im}(\varphi_M) \subseteq \mathrm{colim}(M)$ of `M`. -/
noncomputable def persistence (M : CommutativeGModule.{u, v, max u v w} K D) [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected) : Submodule K ↥(colimit M.rep) :=
  LinearMap.range (persistenceMap M hconn).hom
/-- Definitional unfolding of `persistence`. -/
lemma persistence_def (M : CommutativeGModule.{u, v, max u v w} K D) [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    persistence M hconn = LinearMap.range (persistenceMap M hconn).hom := rfl
@[simp, grind =] theorem mem_persistence_iff (M : CommutativeGModule.{u, v, max u v w} K D)
    [Nonempty V] (hconn : D.toSimpleGraphInclusive.Preconnected) (y : ↥(colimit M.rep)) :
    y ∈ persistence M hconn ↔ ∃ x : ↥(limit M.rep), (persistenceMap M hconn).hom x = y :=
  LinearMap.mem_range
/-- On any vertex `v : V`, `persistence M hconn` equals the range of `(π_v ≫ ι_v).hom`. -/
theorem persistence_eq_range_vertex (M : CommutativeGModule.{u, v, max u v w} K D) [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected) (v : V) :
    persistence M hconn = LinearMap.range (limit.π M.rep ⟨v⟩ ≫ colimit.ι M.rep ⟨v⟩).hom := by
  rw [persistence_def, persistenceMap_eq M hconn v]

end PersistenceDefs

/-- **Necessity of weak connectivity for $\varphi_M$**: on `Fin 2` with `⊥ : Digraph (Fin 2)` and
`W = fun _ ↦ ℚ`, the vertex composites through `0` and `1` are distinct. -/
theorem not_limit_π_comp_colimit_ι_eq_bot_fin_two :
    let M : CommutativeGModule.{0, 0, 0} ℚ (⊥ : Digraph (Fin 2)) :=
      CommutativeGModule.ofEdgeMaps ℚ (fun _ : Fin 2 ↦ ℚ) (fun _ _ h ↦ False.elim h)
        (fun _ _ p q ↦ by
          cases p with
          | nil => cases q with | nil => rfl | cons _ e => exact False.elim e.down
          | cons _ e => exact False.elim e.down)
    limit.π M.rep ⟨0⟩ ≫ colimit.ι M.rep ⟨0⟩ ≠ limit.π M.rep ⟨1⟩ ≫ colimit.ι M.rep ⟨1⟩ := by
  intro M hEq; let Q0 : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have hnat : ∀ {u v : CategoryTheory.Paths (DagVertex (⊥ : Digraph (Fin 2)))} (p : u ⟶ v),
      𝟙 Q0 ≫ (if v.val = 0 then 𝟙 Q0 else 0) =
        (if u.val = 0 then 𝟙 Q0 else 0) ≫ M.rep.map p := fun p ↦ by
    cases p with
    | nil => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | cons _ e => exact False.elim e.down
  let c : Cone M.rep := { pt := Q0, π := { app := fun u ↦ if u.val = 0 then 𝟙 Q0 else 0,
                                            naturality := fun _ _ p ↦ hnat p } }
  let k : Cocone M.rep :=
    { pt := Q0, ι := { app := fun u ↦ if u.val = 0 then 𝟙 Q0 else 0,
                       naturality := fun _ _ p ↦ by
                         cases p with
                         | nil => exact (Category.id_comp _).trans (Category.comp_id _).symm
                         | cons _ e => exact False.elim e.down } }
  have hIdZero : (𝟙 Q0 : Q0 ⟶ Q0) = 0 := by
    calc (𝟙 Q0 : Q0 ⟶ Q0) = (limit.lift M.rep c ≫ limit.π M.rep ⟨0⟩) ≫
            (colimit.ι M.rep ⟨0⟩ ≫ colimit.desc M.rep k) := by
          rw [limit.lift_π c ⟨0⟩, colimit.ι_desc k ⟨0⟩]; exact (Category.id_comp _).symm
      _ = limit.lift M.rep c ≫ (limit.π M.rep ⟨0⟩ ≫ colimit.ι M.rep ⟨0⟩) ≫
            colimit.desc M.rep k := by simp only [Category.assoc]
      _ = (limit.lift M.rep c ≫ limit.π M.rep ⟨1⟩) ≫
            (colimit.ι M.rep ⟨1⟩ ≫ colimit.desc M.rep k) := by rw [hEq]; simp only [Category.assoc]
      _ = 0 := by rw [limit.lift_π c ⟨1⟩, colimit.ι_desc k ⟨1⟩]; simp [c, k]
  exact one_ne_zero congr(($hIdZero).hom (1 : ℚ))

end Persistence

/-! ### 4. Appendix A: Oriented simplicial chains, homology functoriality, and persistence -/

noncomputable section SimplicialHomology

section SimplicialInclusions
variable {ι : Type w} [DecidableEq ι]

/-- Subcomplex inclusion simplicial map `L ↪ K` induced by `h : L ≤ K`, built on
`PreAbstractSimplicialComplex.SimplicialMap.inclusion`. -/
def simplicialInclusion {L K : AbstractSimplicialComplex ι} (h : L ≤ K) :
    PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (show L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex from h)

/-- Definitional unfolding of `simplicialInclusion`. -/
lemma simplicialInclusion_def {L K : AbstractSimplicialComplex ι} (h : L ≤ K) :
    simplicialInclusion h = PreAbstractSimplicialComplex.SimplicialMap.inclusion
      (show L.toPreAbstractSimplicialComplex ≤ K.toPreAbstractSimplicialComplex from h) := rfl
@[simp, grind =] theorem coe_simplicialInclusion {L K : AbstractSimplicialComplex ι} (h : L ≤ K) :
    ⇑(simplicialInclusion h) = id := PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion _
@[simp, grind =] theorem simplicialInclusion_apply {L K : AbstractSimplicialComplex ι}
    (h : L ≤ K) (x : ι) : simplicialInclusion h x = x :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply _ x
@[simp, grind =] theorem simplicialInclusion_id (K : AbstractSimplicialComplex ι) :
    simplicialInclusion (le_refl K) =
      PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex :=
  DFunLike.coe_injective (by simp [coe_simplicialInclusion])
@[simp, grind =] theorem simplicialInclusion_comp {M L K : AbstractSimplicialComplex ι}
    (h₁ : M ≤ L) (h₂ : L ≤ K) :
    (simplicialInclusion h₂).comp (simplicialInclusion h₁) = simplicialInclusion (h₁.trans h₂) :=
  DFunLike.coe_injective (by simp [coe_simplicialInclusion])

end SimplicialInclusions

section OrderedHomology
variable {ι : Type w} [LinearOrder ι]

/-- On any basis cell `c : L.RealizationCell n`, `TauCeti.OrderedSimplicialChain.map` along
`simplicialInclusion h` sends `c ↦ ⟨⟨c.1.1, h c.1.2⟩, c.2⟩` (`Finsupp.single` preserved). -/
@[grind =] theorem simplicialInclusion_map_single {L K : AbstractSimplicialComplex ι} (h : L ≤ K)
    (R : Type u) [Ring R] {n : ℕ} (c : L.RealizationCell n) (a : R) :
    TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h) n (Finsupp.single c a) =
      Finsupp.single (⟨⟨c.1.1, h c.1.2⟩, c.2⟩ : K.RealizationCell n) a := by
  have hc : StrictMonoOn (simplicialInclusion h) (↑c.1.1 : Set ι) :=
    fun _ _ _ _ hlt ↦ by simpa only [simplicialInclusion_apply] using hlt
  rw [TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn (simplicialInclusion h) c hc a]
  congr 1; exact AbstractSimplicialComplex.RealizationCell.ext (by simp)

/-- The **$n$-cycle submodule** $Z_n(K; R) = \ker \partial_n^{\mathrm{out}}$ of `K` over `R`. -/
def simplicialCycles (K : AbstractSimplicialComplex ι) (R : Type u) [Ring R] (n : ℕ) :
    Submodule R (TauCeti.OrderedSimplicialChain K R n) := LinearMap.ker (K.orderedOutBoundary R n)
/-- Definitional unfolding of `simplicialCycles`. -/
lemma simplicialCycles_def (K : AbstractSimplicialComplex ι) (R : Type u) [Ring R] (n : ℕ) :
    simplicialCycles K R n = LinearMap.ker (K.orderedOutBoundary R n) := rfl
@[simp, grind =] theorem mem_simplicialCycles_iff {K : AbstractSimplicialComplex ι}
    {R : Type u} [Ring R] {n : ℕ} {z : TauCeti.OrderedSimplicialChain K R n} :
    z ∈ simplicialCycles K R n ↔ K.orderedOutBoundary R n z = 0 := LinearMap.mem_ker
@[simp, grind =] theorem simplicialCycles_zero (K : AbstractSimplicialComplex ι) (R : Type u)
    [Ring R] : simplicialCycles K R 0 = ⊤ := by
  rw [simplicialCycles_def, K.orderedOutBoundary_zero R, LinearMap.ker_zero]
@[simp, grind =] theorem simplicialCycles_succ (K : AbstractSimplicialComplex ι) (R : Type u)
    [Ring R] (n : ℕ) : simplicialCycles K R (n + 1) =
      LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) R n) := rfl

/-- The **$n$-boundary submodule** $B_n(K; R) = \mathrm{im}\,\partial_{n+1}$ of `K` over `R`. -/
def simplicialBoundaries (K : AbstractSimplicialComplex ι) (R : Type u) [Ring R] (n : ℕ) :
    Submodule R (TauCeti.OrderedSimplicialChain K R n) :=
  LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R n)
/-- Definitional unfolding of `simplicialBoundaries`. -/
lemma simplicialBoundaries_def (K : AbstractSimplicialComplex ι) (R : Type u) [Ring R] (n : ℕ) :
    simplicialBoundaries K R n =
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R n) := rfl
@[simp, grind =] theorem mem_simplicialBoundaries_iff {K : AbstractSimplicialComplex ι}
    {R : Type u} [Ring R] {n : ℕ} {z : TauCeti.OrderedSimplicialChain K R n} :
    z ∈ simplicialBoundaries K R n ↔ ∃ c, TauCeti.OrderedSimplicialChain.boundary R n c = z :=
  LinearMap.mem_range

/-- Every $n$-boundary is an $n$-cycle ($B_n(K; R) \subseteq Z_n(K; R)$) over any ring `R`. -/
theorem simplicialBoundaries_le_simplicialCycles (K : AbstractSimplicialComplex ι)
    (R : Type u) [Ring R] (n : ℕ) : simplicialBoundaries K R n ≤ simplicialCycles K R n :=
  K.boundary_le_ker_orderedOutBoundary R n
/-- Concrete $n$-th simplicial homology $H_n(K; R)$ equals $Z_n(K; R) / B_n(K; R)$. -/
theorem simplicialHomology_eq_quotient (K : AbstractSimplicialComplex ι) (R : Type u) [Ring R]
    (n : ℕ) : K.SimplicialHomology R n = (simplicialCycles K R n ⧸
      (simplicialBoundaries K R n).comap (simplicialCycles K R n).subtype) := rfl

/-- Functorial ordered simplicial chain complex under subcomplex inclusions, using
`TauCeti.orderedSimplicialChainComplexMap` on `simplicialInclusion`. -/
def orderedSimplicialChainComplexFunctor (R : Type u) [Ring R] :
    AbstractSimplicialComplex ι ⥤ ChainComplex (ModuleCat.{max w u} R) ℕ where
  obj K := TauCeti.orderedSimplicialChainComplex K R
  map f := TauCeti.orderedSimplicialChainComplexMap R (simplicialInclusion (leOfHom f))
  map_id _ := by rw [simplicialInclusion_id, TauCeti.orderedSimplicialChainComplexMap_id]
  map_comp _ _ := by
    rw [← TauCeti.orderedSimplicialChainComplexMap_comp, simplicialInclusion_comp]
/-- Definitional unfolding of `orderedSimplicialChainComplexFunctor`. -/
lemma orderedSimplicialChainComplexFunctor_def (R : Type u) [Ring R] :
    orderedSimplicialChainComplexFunctor (ι := ι) R =
      { obj := fun K ↦ TauCeti.orderedSimplicialChainComplex K R
        map := fun f ↦
          TauCeti.orderedSimplicialChainComplexMap R (simplicialInclusion (leOfHom f))
        map_id := (orderedSimplicialChainComplexFunctor R).map_id
        map_comp := (orderedSimplicialChainComplexFunctor R).map_comp } := rfl
@[simp, grind =] theorem orderedSimplicialChainComplexFunctor_obj (R : Type u) [Ring R]
    (K : AbstractSimplicialComplex ι) : (orderedSimplicialChainComplexFunctor R).obj K =
      TauCeti.orderedSimplicialChainComplex K R := rfl
@[simp, grind =] theorem orderedSimplicialChainComplexFunctor_map (R : Type u) [Ring R]
    {L K : AbstractSimplicialComplex ι} (f : L ⟶ K) :
    (orderedSimplicialChainComplexFunctor R).map f =
      TauCeti.orderedSimplicialChainComplexMap R (simplicialInclusion (leOfHom f)) := rfl

/-- Categorical $n$-th simplicial homology functor `AbstractSimplicialComplex ι ⥤ ModuleCat R`. -/
def orderedSimplicialHomologyFunctor (R : Type u) [Ring R] (n : ℕ) :
    AbstractSimplicialComplex ι ⥤ ModuleCat.{max w u} R :=
  orderedSimplicialChainComplexFunctor R ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max w u} R) (ComplexShape.down ℕ) n
/-- Definitional unfolding of `orderedSimplicialHomologyFunctor`. -/
lemma orderedSimplicialHomologyFunctor_def (R : Type u) [Ring R] (n : ℕ) :
    orderedSimplicialHomologyFunctor (ι := ι) R n = orderedSimplicialChainComplexFunctor R ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{max w u} R) (ComplexShape.down ℕ) n := rfl
@[simp, grind =] theorem orderedSimplicialHomologyFunctor_obj (R : Type u) [Ring R] (n : ℕ)
    (K : AbstractSimplicialComplex ι) : (orderedSimplicialHomologyFunctor R n).obj K =
      (TauCeti.orderedSimplicialChainComplex K R).homology n := rfl
@[simp, grind =] theorem orderedSimplicialHomologyFunctor_map (R : Type u) [Ring R] (n : ℕ)
    {L K : AbstractSimplicialComplex ι} (f : L ⟶ K) :
    (orderedSimplicialHomologyFunctor R n).map f = HomologicalComplex.homologyMap
      (TauCeti.orderedSimplicialChainComplexMap R (simplicialInclusion (leOfHom f))) n := rfl

/-- Canonical `R`-linear isomorphism between `(orderedSimplicialHomologyFunctor R n).obj K` and
`K.SimplicialHomology R n`. -/
def orderedSimplicialHomologyFunctorObjEquiv (K : AbstractSimplicialComplex ι)
    (R : Type u) [Ring R] (n : ℕ) :
    ((orderedSimplicialHomologyFunctor R n).obj K : Type (max w u)) ≃ₗ[R]
      K.SimplicialHomology R n := K.orderedSimplicialChainComplexHomologyEquiv R n
/-- Definitional unfolding of `orderedSimplicialHomologyFunctorObjEquiv`. -/
lemma orderedSimplicialHomologyFunctorObjEquiv_def (K : AbstractSimplicialComplex ι) (R : Type u)
    [Ring R] (n : ℕ) : orderedSimplicialHomologyFunctorObjEquiv K R n =
      K.orderedSimplicialChainComplexHomologyEquiv R n := rfl

/-- Subcomplex chain inclusion maps $n$-cycles of `L` into $n$-cycles of `K`. -/
theorem map_simplicialCycles_le {L K : AbstractSimplicialComplex ι} (h : L ≤ K)
    (R : Type u) [Ring R] :
    (n : ℕ) → (simplicialCycles L R n).map
      (TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h) n) ≤ simplicialCycles K R n
  | 0 => by simp
  | n + 1 => by
    rintro _ ⟨z, hz, rfl⟩
    have hcomm := congr(
      $(TauCeti.OrderedSimplicialChain.boundary_comp_map (R := R) (simplicialInclusion h) n) z)
    simp only [LinearMap.coe_comp, Function.comp_apply] at hcomm
    change TauCeti.OrderedSimplicialChain.boundary R n
      (TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h) (n + 1) z) = 0
    rw [hcomm, show TauCeti.OrderedSimplicialChain.boundary R n z = 0 from hz, map_zero]

/-- Subcomplex chain inclusion maps $n$-boundaries of `L` into $n$-boundaries of `K`. -/
theorem map_simplicialBoundaries_le {L K : AbstractSimplicialComplex ι} (h : L ≤ K)
    (R : Type u) [Ring R] (n : ℕ) : (simplicialBoundaries L R n).map
      (TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h) n) ≤
        simplicialBoundaries K R n := by
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  exact ⟨_, congr($(TauCeti.OrderedSimplicialChain.boundary_comp_map (R := R)
    (simplicialInclusion h) n) c)⟩

/-- Concrete induced `R`-linear homomorphism $\iota^* : H_n(L; R) \to H_n(K; R)$ on
`SimplicialHomology` associated to `h : L ≤ K`. -/
def simplicialHomologyMapOfLE {L K : AbstractSimplicialComplex ι} (h : L ≤ K)
    (R : Type u) [Ring R] (n : ℕ) : L.SimplicialHomology R n →ₗ[R] K.SimplicialHomology R n :=
  Submodule.mapQ ((simplicialBoundaries L R n).comap (simplicialCycles L R n).subtype)
    ((simplicialBoundaries K R n).comap (simplicialCycles K R n).subtype)
    ((TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h) n).restrict fun _ hz ↦
      map_simplicialCycles_le h R n (Submodule.mem_map_of_mem hz))
    fun _ hz ↦ Submodule.mem_comap.mpr
      (map_simplicialBoundaries_le h R n (Submodule.mem_map_of_mem (Submodule.mem_comap.mp hz)))
/-- Evaluation of `simplicialHomologyMapOfLE` on a cycle class `Submodule.Quotient.mk z`. -/
lemma simplicialHomologyMapOfLE_def {L K : AbstractSimplicialComplex ι} (h : L ≤ K)
    (R : Type u) [Ring R] (n : ℕ) (z : simplicialCycles L R n) :
    simplicialHomologyMapOfLE h R n (Submodule.Quotient.mk z) = Submodule.Quotient.mk
      ⟨TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h) n z.1,
        map_simplicialCycles_le h R n (Submodule.mem_map_of_mem z.2)⟩ := rfl
@[simp, grind =] theorem simplicialHomologyMapOfLE_mk {L K : AbstractSimplicialComplex ι}
    (h : L ≤ K) (R : Type u) [Ring R] (n : ℕ) (z : simplicialCycles L R n) :
    simplicialHomologyMapOfLE h R n (Submodule.Quotient.mk z) = Submodule.Quotient.mk
      ⟨TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h) n z.1,
        map_simplicialCycles_le h R n (Submodule.mem_map_of_mem z.2)⟩ := rfl
@[simp, grind =] theorem simplicialHomologyMapOfLE_id (K : AbstractSimplicialComplex ι)
    (R : Type u) [Ring R] (n : ℕ) : simplicialHomologyMapOfLE (le_refl K) R n = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun z ↦
    congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change TauCeti.OrderedSimplicialChain.map R (simplicialInclusion (le_refl K)) n z.1 = z.1
  rw [simplicialInclusion_id, TauCeti.OrderedSimplicialChain.map_id, LinearMap.id_apply]
@[simp, grind =] theorem simplicialHomologyMapOfLE_comp {M L K : AbstractSimplicialComplex ι}
    (h₁ : M ≤ L) (h₂ : L ≤ K) (R : Type u) [Ring R] (n : ℕ) :
    (simplicialHomologyMapOfLE h₂ R n).comp (simplicialHomologyMapOfLE h₁ R n) =
      simplicialHomologyMapOfLE (h₁.trans h₂) R n := by
  refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun z ↦
    congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h₂) n
      (TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h₁) n z.1) =
    TauCeti.OrderedSimplicialChain.map R (simplicialInclusion (h₁.trans h₂)) n z.1
  rw [← LinearMap.comp_apply, ← TauCeti.OrderedSimplicialChain.map_comp, simplicialInclusion_comp]

private theorem iCycles_mem_simplicialCycles (K : AbstractSimplicialComplex ι)
    (R : Type u) [Ring R] : (n : ℕ) →
      (z : (TauCeti.orderedSimplicialChainComplex K R).cycles n) →
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R n)).toLinearEquiv
        (((TauCeti.orderedSimplicialChainComplex K R).iCycles n).hom z) ∈
        LinearMap.ker (K.orderedOutBoundary R n)
  | 0, _ => LinearMap.mem_ker.mpr rfl
  | n + 1, z => by
    let C := TauCeti.orderedSimplicialChainComplex K R
    have hcd : (C.d (n + 1) n).hom ((C.iCycles (n + 1)).hom z) = 0 :=
      congr($(C.iCycles_d (n + 1) n).hom z)
    have hd : C.d (n + 1) n ≫ eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R n) =
        eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R (n + 1)) ≫
          ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary R n) := by
      simp [C, TauCeti.orderedSimplicialChainComplex_d]
    have hbd := congr(($hd).hom ((C.iCycles (n + 1)).hom z))
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_ofHom, hcd, map_zero] at hbd
    exact hbd.symm

private theorem homologyIso_homologyπ_aux {R : Type u} [Ring R]
    {C : ChainComplex (ModuleCat.{max w u} R) ℕ} (a b c : ℕ)
    (ha : (ComplexShape.down ℕ).prev b = a) (hc : (ComplexShape.down ℕ).next b = c)
    (z : C.cycles b) :
    let S' := C.sc' a b c
    let i := (C.isoSc' a b c ha hc).hom
    S'.moduleCatHomologyIso.hom.hom ((ShortComplex.homologyMap i).hom ((C.homologyπ b).hom z)) =
      Submodule.Quotient.mk (S'.moduleCatCyclesIso.hom.hom ((ShortComplex.cyclesMap i).hom z)) ∧
      (S'.moduleCatCyclesIso.hom.hom ((ShortComplex.cyclesMap i).hom z)).1 =
        (C.iCycles b).hom z := by
  intro S' i
  have hnat : (ShortComplex.homologyMap i).hom ((C.homologyπ b).hom z) =
      S'.homologyπ.hom ((ShortComplex.cyclesMap i).hom z) :=
    congr($(ShortComplex.homologyπ_naturality i).hom z)
  have hpi :
      S'.moduleCatHomologyIso.hom.hom (S'.homologyπ.hom ((ShortComplex.cyclesMap i).hom z)) =
      Submodule.Quotient.mk (S'.moduleCatCyclesIso.hom.hom ((ShortComplex.cyclesMap i).hom z)) :=
    congr($(ShortComplex.π_moduleCatCyclesIso_hom S').hom ((ShortComplex.cyclesMap i).hom z))
  have hi : (S'.moduleCatCyclesIso.hom.hom ((ShortComplex.cyclesMap i).hom z)).1 =
      (C.iCycles b).hom z :=
    (congr($(ShortComplex.moduleCatCyclesIso_hom_i S').hom _)).trans
      (congr($(ShortComplex.cyclesMap_i i).hom z))
  exact ⟨(congrArg S'.moduleCatHomologyIso.hom.hom hnat).trans hpi, hi⟩

private theorem orderedSimplicialChainComplexHomologyEquiv_homologyπ_eq
    (K : AbstractSimplicialComplex ι) (R : Type u) [Ring R] :
    (n : ℕ) → (z : (TauCeti.orderedSimplicialChainComplex K R).cycles n) →
      K.orderedSimplicialChainComplexHomologyEquiv R n
          (((TauCeti.orderedSimplicialChainComplex K R).homologyπ n).hom z) =
        Submodule.Quotient.mk
          ⟨(eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R n)).toLinearEquiv
              (((TauCeti.orderedSimplicialChainComplex K R).iCycles n).hom z),
            iCycles_mem_simplicialCycles K R n z⟩
  | 0, z => by
    obtain ⟨hpi, hi⟩ := homologyIso_homologyπ_aux 1 0 0 (by simp) (by simp) z
    erw [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.trans_hom,
      ShortComplex.homologyMapIso_hom, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply, hpi, Submodule.Quotient.equiv_apply]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R 0)).toLinearEquiv hi))
  | n + 1, z => by
    obtain ⟨hpi, hi⟩ := homologyIso_homologyπ_aux (n + 2) (n + 1) n (by simp) (by simp) z
    erw [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.trans_hom,
      ShortComplex.homologyMapIso_hom, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply, hpi, Submodule.Quotient.equiv_apply]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg
      (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R (n + 1))).toLinearEquiv hi))

/-- **Naturality of `orderedSimplicialChainComplexHomologyEquiv`**: the canonical isomorphism
between categorical chain-complex homology and `SimplicialHomology` intertwines
`orderedSimplicialHomologyFunctor` with `simplicialHomologyMapOfLE`. -/
theorem orderedSimplicialChainComplexHomologyEquiv_naturality
    {L K : AbstractSimplicialComplex ι} (h : L ≤ K) (R : Type u) [Ring R] (n : ℕ)
    (x : (TauCeti.orderedSimplicialChainComplex L R).homology n) :
    K.orderedSimplicialChainComplexHomologyEquiv R n
        (((orderedSimplicialHomologyFunctor R n).map (homOfLE h)).hom x) =
      simplicialHomologyMapOfLE h R n (L.orderedSimplicialChainComplexHomologyEquiv R n x) := by
  let CL := TauCeti.orderedSimplicialChainComplex L R
  let f := TauCeti.orderedSimplicialChainComplexMap R (simplicialInclusion h)
  obtain ⟨z, rfl⟩ := ((ModuleCat.epi_iff_surjective (CL.homologyπ n)).mp inferInstance) x
  have hpi :
      ((orderedSimplicialHomologyFunctor R n).map (homOfLE h)).hom ((CL.homologyπ n).hom z) =
      ((TauCeti.orderedSimplicialChainComplex K R).homologyπ n).hom
        ((HomologicalComplex.cyclesMap f n).hom z) :=
    congr($(HomologicalComplex.homologyπ_naturality f n).hom z)
  rw [hpi, orderedSimplicialChainComplexHomologyEquiv_homologyπ_eq K R n,
    orderedSimplicialChainComplexHomologyEquiv_homologyπ_eq L R n]
  refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans
    (simplicialHomologyMapOfLE_mk h R n ⟨_, iCycles_mem_simplicialCycles L R n z⟩).symm
  have hcyc := congr($(HomologicalComplex.cyclesMap_i f n).hom z)
  have hf : f.f n ≫ eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R n) =
      eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := L) R n) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map R (simplicialInclusion h) n) := by
    simp [f, TauCeti.orderedSimplicialChainComplexMap_f]
  have hmap := congr(($hf).hom ((CL.iCycles n).hom z))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.hom_ofHom] at hcyc hmap
  exact (congrArg
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R n)).toLinearEquiv hcyc).trans
    hmap

/-- Functorial naturality of `orderedSimplicialHomologyFunctorObjEquiv` along `homOfLE h`. -/
theorem orderedSimplicialHomologyFunctorObjEquiv_naturality
    {L K : AbstractSimplicialComplex ι} (h : L ≤ K) (R : Type u) [Ring R] (n : ℕ)
    (x : ((orderedSimplicialHomologyFunctor R n).obj L : Type (max w u))) :
    orderedSimplicialHomologyFunctorObjEquiv K R n
        (((orderedSimplicialHomologyFunctor R n).map (homOfLE h)).hom x) =
      simplicialHomologyMapOfLE h R n (orderedSimplicialHomologyFunctorObjEquiv L R n x) :=
  orderedSimplicialChainComplexHomologyEquiv_naturality h R n x

/-- The **persistence homology group** $H_k^t(X_j) = \mathrm{Im}(\iota^*) \subseteq H_k(X_{j+t})$
of a monotone simplicial filtration `X : ℕ → AbstractSimplicialComplex ι` over `R`. -/
def simplicialPersistenceGroup (X : ℕ → AbstractSimplicialComplex ι) (hX : Monotone X)
    (R : Type u) [Ring R] (k j t : ℕ) : Submodule R ((X (j + t)).SimplicialHomology R k) :=
  LinearMap.range (simplicialHomologyMapOfLE (hX (Nat.le_add_right j t)) R k)
/-- Definitional unfolding of `simplicialPersistenceGroup`. -/
lemma simplicialPersistenceGroup_def (X : ℕ → AbstractSimplicialComplex ι) (hX : Monotone X)
    (R : Type u) [Ring R] (k j t : ℕ) : simplicialPersistenceGroup X hX R k j t =
      LinearMap.range (simplicialHomologyMapOfLE (hX (Nat.le_add_right j t)) R k) := rfl
@[simp, grind =] theorem mem_simplicialPersistenceGroup_iff {X : ℕ → AbstractSimplicialComplex ι}
    {hX : Monotone X} {R : Type u} [Ring R] {k j t : ℕ} {c : (X (j + t)).SimplicialHomology R k} :
    c ∈ simplicialPersistenceGroup X hX R k j t ↔
      ∃ x : (X j).SimplicialHomology R k,
        simplicialHomologyMapOfLE (hX (Nat.le_add_right j t)) R k x = c := LinearMap.mem_range
@[simp, grind =] theorem simplicialPersistenceGroup_zero (X : ℕ → AbstractSimplicialComplex ι)
    (hX : Monotone X) (R : Type u) [Ring R] (k j : ℕ) :
    simplicialPersistenceGroup X hX R k j 0 = ⊤ := by
  rw [simplicialPersistenceGroup_def, simplicialHomologyMapOfLE_id, LinearMap.range_id]
/-- Pushing $H_k^t(X_j)$ forward along $X_{j+t} \hookrightarrow X_{(j+t)+s}$ lands in
$H_k^s(X_{j+t})$. -/
theorem map_simplicialPersistenceGroup_le (X : ℕ → AbstractSimplicialComplex ι) (hX : Monotone X)
    (R : Type u) [Ring R] (k j t s : ℕ) : (simplicialPersistenceGroup X hX R k j t).map
      (simplicialHomologyMapOfLE (hX (Nat.le_add_right (j + t) s)) R k) ≤
    simplicialPersistenceGroup X hX R k (j + t) s := by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩

/-- Pushing the image of `(orderedSimplicialHomologyFunctor R k).map (homOfLE ...)` forward under
`orderedSimplicialHomologyFunctorObjEquiv (X (j + t)) R k` yields
`simplicialPersistenceGroup X hX R k j t`. -/
theorem orderedSimplicialHomologyFunctor_map_range
    (X : ℕ → AbstractSimplicialComplex ι) (hX : Monotone X) (R : Type u) [Ring R] (k j t : ℕ) :
    (LinearMap.range ((orderedSimplicialHomologyFunctor R k).map
        (homOfLE (hX (Nat.le_add_right j t)))).hom).map
      (orderedSimplicialHomologyFunctorObjEquiv (X (j + t)) R k).toLinearMap =
      simplicialPersistenceGroup X hX R k j t := by
  have hcomp : (orderedSimplicialHomologyFunctorObjEquiv (X (j + t)) R k).toLinearMap.comp
      ((orderedSimplicialHomologyFunctor R k).map (homOfLE (hX (Nat.le_add_right j t)))).hom =
      (simplicialHomologyMapOfLE (hX (Nat.le_add_right j t)) R k).comp
        (orderedSimplicialHomologyFunctorObjEquiv (X j) R k).toLinearMap :=
    LinearMap.ext fun x ↦
      orderedSimplicialHomologyFunctorObjEquiv_naturality (hX (Nat.le_add_right j t)) R k x
  rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _
    (orderedSimplicialHomologyFunctorObjEquiv (X j) R k).range, simplicialPersistenceGroup_def]

/-- Canonical `R`-linear isomorphism between the categorical persistence image of
`orderedSimplicialHomologyFunctor R k` and `simplicialPersistenceGroup X hX R k j t`. -/
def orderedSimplicialHomologyFunctor_map_range_equiv
    (X : ℕ → AbstractSimplicialComplex ι) (hX : Monotone X) (R : Type u) [Ring R] (k j t : ℕ) :
    LinearMap.range ((orderedSimplicialHomologyFunctor R k).map
        (homOfLE (hX (Nat.le_add_right j t)))).hom ≃ₗ[R]
      simplicialPersistenceGroup X hX R k j t :=
  let e := orderedSimplicialHomologyFunctorObjEquiv (X (j + t)) R k
  (Submodule.equivMapOfInjective e.toLinearMap e.injective _).trans
    (LinearEquiv.ofEq _ _ (orderedSimplicialHomologyFunctor_map_range X hX R k j t))

end OrderedHomology

/-- The directed linear chain digraph `0 → 1 → ⋯ → m - 1` on `Fin m`. -/
def chainDigraph (m : ℕ) : Digraph (Fin m) where Adj u v := u.val + 1 = v.val
/-- Definitional unfolding of `chainDigraph`. -/
lemma chainDigraph_def (m : ℕ) : chainDigraph m = ⟨fun u v : Fin m ↦ u.val + 1 = v.val⟩ := rfl
@[simp, grind =] theorem chainDigraph_adj {m : ℕ} (u v : Fin m) :
    (chainDigraph m).Adj u v ↔ u.val + 1 = v.val := .rfl
/-- Every linear chain digraph `chainDigraph m` is directed acyclic. -/
theorem isAcyclic_chainDigraph (m : ℕ) : (chainDigraph m).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by rw [chainDigraph_adj] at h; omega)⟩
/-- Vertex `0` is a source in `chainDigraph (n + 1)`. -/
theorem isSource_chainDigraph_zero (n : ℕ) : (chainDigraph (n + 1)).IsSource 0 :=
  fun _ hu ↦ by rw [chainDigraph_adj] at hu; simp at hu
/-- Vertex `Fin.last n` is a sink in `chainDigraph (n + 1)`. -/
theorem isSink_chainDigraph_last (n : ℕ) : (chainDigraph (n + 1)).IsSink (Fin.last n) :=
  fun v hv ↦ by rw [chainDigraph_adj, Fin.val_last] at hv; have := v.isLt; omega

/-- The inclusive underlying simple graph of `chainDigraph (n + 1)` is preconnected. -/
theorem isPreconnected_chainDigraph (n : ℕ) :
    (chainDigraph (n + 1)).toSimpleGraphInclusive.Preconnected := by
  have hreach0 : ∀ k (hk : k < n + 1),
      (chainDigraph (n + 1)).toSimpleGraphInclusive.Reachable 0 ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl 0
    | succ k ih =>
      intro hk
      refine (ih (Nat.lt_of_succ_lt hk)).trans (SimpleGraph.Adj.reachable
        ⟨fun hEq ↦ by have hval : k = k + 1 := congrArg Fin.val hEq; omega, .inl rfl⟩)
  exact fun u v ↦ (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)

private theorem chainDigraph_val_add_length {m : ℕ} {u v : DagVertex (chainDigraph m)}
    (p : Quiver.Path u v) : u.val.val + p.length = v.val.val := by
  induction p with
  | nil => simp
  | @cons w z _ e ih => have he : w.val.val + 1 = z.val.val := e.down; simp; omega

/-- Between any two vertices of `chainDigraph m`, there is at most one directed path. -/
instance instSubsingletonPathChainDigraph {m : ℕ} (u v : DagVertex (chainDigraph m)) :
    Subsingleton (Quiver.Path u v) where
  allEq := by
    intro p; induction p with
    | nil => intro q; cases q with
      | nil => rfl
      | cons q' e => have := chainDigraph_val_add_length (q'.cons e); simp at this
    | @cons w₁ z p₁ e₁ ih => intro q; cases q with
      | nil => have := chainDigraph_val_add_length (p₁.cons e₁); simp at this
      | @cons w₂ _ q₂ e₂ =>
        have hwEq : w₁ = w₂ := DagVertex.ext (Fin.ext (by
          have h₁ : w₁.val.val + 1 = z.val.val := e₁.down
          have h₂ : w₂.val.val + 1 = z.val.val := e₂.down; omega))
        subst hwEq; rw [ih q₂, Subsingleton.elim e₁ e₂]

/-- Functor `CategoryTheory.Paths (DagVertex (chainDigraph m)) ⥤ Fin m` collapsing every
directed path `u ⟶ v` to the preorder morphism `homOfLE (u.val ≤ v.val)`. -/
def chainDigraphPathsFunctor (m : ℕ) :
    CategoryTheory.Paths (DagVertex (chainDigraph m)) ⥤ Fin m :=
  CategoryTheory.Paths.lift ({ obj := fun u ↦ u.val, map := fun e ↦ homOfLE (Fin.le_def.mpr
    (by have h := e.down; rw [chainDigraph_adj] at h; omega)) } :
    DagVertex (chainDigraph m) ⥤q Fin m)
/-- Definitional unfolding of `chainDigraphPathsFunctor`. -/
lemma chainDigraphPathsFunctor_def (m : ℕ) : chainDigraphPathsFunctor m =
    CategoryTheory.Paths.lift ({ obj := fun u ↦ u.val, map := fun e ↦ homOfLE (Fin.le_def.mpr
      (by have h := e.down; rw [chainDigraph_adj] at h; omega)) } :
      DagVertex (chainDigraph m) ⥤q Fin m) := rfl
@[simp, grind =] theorem chainDigraphPathsFunctor_obj (m : ℕ)
    (u : DagVertex (chainDigraph m)) : (chainDigraphPathsFunctor m).obj u = u.val := rfl
@[simp, grind =] theorem chainDigraphPathsFunctor_map {m : ℕ}
    {u v : DagVertex (chainDigraph m)} (p : Quiver.Path u v) :
    (chainDigraphPathsFunctor m).map p = homOfLE (Fin.le_def.mpr
      (by have := chainDigraph_val_add_length p; change u.val.val ≤ v.val.val; omega)) :=
  Subsingleton.elim _ _

/-- Non-vacuity witness on `chainDigraph 2`: the identity `ℚ`-representation over `0 → 1` has
nonzero persistence `persistence M hconn ≠ ⊥`. -/
theorem exists_chainDigraph_two_persistence_ne_bot :
    ∃ (M : CommutativeGModule.{0, 0, 0} ℚ (chainDigraph 2)),
      persistence M (isPreconnected_chainDigraph 1) ≠ ⊥ := by
  let M : CommutativeGModule.{0, 0, 0} ℚ (chainDigraph 2) :=
    CommutativeGModule.ofEdgeMaps ℚ (fun _ : Fin 2 ↦ ℚ) (fun _ _ _ ↦ LinearMap.id)
      (fun _ _ p q ↦ congrArg (pathMapOfEdgeMaps _ _ _) (Subsingleton.elim p q))
  refine ⟨M, fun hbot ↦ ?_⟩; let Q0 : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have hnat : ∀ {u v : DagVertex (chainDigraph 2)} (p : Quiver.Path u v), M.rep.map p = 𝟙 Q0 := by
    have hpath : ∀ {u v : DagVertex (chainDigraph 2)} (p : Quiver.Path u v),
        pathMapOfEdgeMaps ℚ (fun _ : Fin 2 ↦ ℚ) (fun _ _ _ ↦ LinearMap.id) p = LinearMap.id :=
      fun {u v} p ↦ by induction p with
        | nil => rfl | cons _ _ ih => rw [pathMapOfEdgeMaps_cons, ih]; rfl
    exact fun {u v} p ↦ (repOfEdgeMaps_map ℚ _ _ p).trans (congrArg ModuleCat.ofHom (hpath p))
  let c : Cone M.rep := { pt := Q0, π :=
    { app := fun _ ↦ 𝟙 Q0
      naturality := fun _ _ p ↦ by dsimp; erw [Category.id_comp, hnat p, Category.comp_id] } }
  let k : Cocone M.rep := { pt := Q0, ι :=
    { app := fun _ ↦ 𝟙 Q0
      naturality := fun _ _ p ↦ by dsimp; erw [hnat p, Category.comp_id] } }
  have hId : limit.lift M.rep c ≫ persistenceMap M (isPreconnected_chainDigraph 1) ≫
      colimit.desc M.rep k = 𝟙 Q0 := by
    rw [persistenceMap_eq M (isPreconnected_chainDigraph 1) 0, Category.assoc,
      colimit.ι_desc k ⟨0⟩, ← Category.assoc, limit.lift_π c ⟨0⟩]; exact Category.id_comp _
  have hmem : (persistenceMap M (isPreconnected_chainDigraph 1)).hom
      ((limit.lift M.rep c).hom (1 : ℚ)) ∈ persistence M (isPreconnected_chainDigraph 1) :=
    ⟨_, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (α := ℚ) (by simpa [hmem] using congr(($hId).hom (1 : ℚ)).symm)

/-- Turn a finite monotone simplicial filtration `X : Fin (n + 1) → AbstractSimplicialComplex ι`
into a `CommutativeGModule` over `chainDigraph (n + 1)` in homology degree `k`. -/
def simplicialFiltrationGModule {ι : Type w} [LinearOrder ι] {n : ℕ}
    (X : Fin (n + 1) → AbstractSimplicialComplex ι) (hX : Monotone X) (R : Type u) [Ring R]
    (k : ℕ) : CommutativeGModule.{u, 0, max w u} R (chainDigraph (n + 1)) :=
  CommutativeGModule.ofEdgeMaps R (fun i ↦ (X i).SimplicialHomology R k)
    (fun _ _ h ↦ simplicialHomologyMapOfLE
      (hX (Fin.le_def.mpr (by rw [chainDigraph_adj] at h; omega))) R k)
    (fun _ _ p q ↦ congrArg (pathMapOfEdgeMaps _ _ _) (Subsingleton.elim p q))
/-- Definitional unfolding of `simplicialFiltrationGModule`. -/
lemma simplicialFiltrationGModule_def {ι : Type w} [LinearOrder ι] {n : ℕ}
    (X : Fin (n + 1) → AbstractSimplicialComplex ι) (hX : Monotone X) (R : Type u) [Ring R]
    (k : ℕ) : simplicialFiltrationGModule X hX R k =
      CommutativeGModule.ofEdgeMaps R (fun i ↦ (X i).SimplicialHomology R k)
        (fun _ _ h ↦ simplicialHomologyMapOfLE
          (hX (Fin.le_def.mpr (by rw [chainDigraph_adj] at h; omega))) R k)
        (fun _ _ p q ↦ congrArg (pathMapOfEdgeMaps _ _ _) (Subsingleton.elim p q)) := rfl
@[simp, grind =] theorem simplicialFiltrationGModule_obj {ι : Type w} [LinearOrder ι] {n : ℕ}
    (X : Fin (n + 1) → AbstractSimplicialComplex ι) (hX : Monotone X) (R : Type u) [Ring R]
    (k : ℕ) (i : Fin (n + 1)) : (simplicialFiltrationGModule X hX R k).rep.obj ⟨i⟩ =
      ModuleCat.of R ((X i).SimplicialHomology R k) := rfl

/-- Every directed path `p` in `chainDigraph (n + 1)` acts via `simplicialHomologyMapOfLE`. -/
theorem simplicialFiltrationGModule_map_path {ι : Type w} [LinearOrder ι] {n : ℕ}
    (X : Fin (n + 1) → AbstractSimplicialComplex ι) (hX : Monotone X) (R : Type u) [Ring R]
    (k : ℕ) {u v : DagVertex (chainDigraph (n + 1))} (p : Quiver.Path u v) :
    (simplicialFiltrationGModule X hX R k).rep.map p = ModuleCat.ofHom (simplicialHomologyMapOfLE
      (hX (Fin.le_def.mpr (by have := chainDigraph_val_add_length p; omega))) R k) := by
  refine (repOfEdgeMaps_map R (fun i ↦ (X i).SimplicialHomology R k)
    (fun _ _ h ↦ simplicialHomologyMapOfLE
      (hX (Fin.le_def.mpr (by rw [chainDigraph_adj] at h; omega))) R k) p).trans
    (congrArg ModuleCat.ofHom ?_)
  induction p with
  | nil => rw [pathMapOfEdgeMaps_nil, simplicialHomologyMapOfLE_id]
  | @cons _ _ _ _ ih => rw [pathMapOfEdgeMaps_cons, ih, simplicialHomologyMapOfLE_comp]

/-- Natural isomorphism identifying the pulled-back categorical homology functor
`chainDigraphPathsFunctor (n + 1) ⋙ hX.functor ⋙ orderedSimplicialHomologyFunctor R k`
(`Fin (n + 1) ⥤ ModuleCat R`) with `(simplicialFiltrationGModule X hX R k).rep`. -/
def simplicialFiltrationGModuleNatIso {ι : Type w} [LinearOrder ι] {n : ℕ}
    (X : Fin (n + 1) → AbstractSimplicialComplex ι) (hX : Monotone X) (R : Type u) [Ring R]
    (k : ℕ) :
    chainDigraphPathsFunctor (n + 1) ⋙ hX.functor ⋙ orderedSimplicialHomologyFunctor R k ≅
      (simplicialFiltrationGModule X hX R k).rep :=
  NatIso.ofComponents
    (fun u ↦ (orderedSimplicialHomologyFunctorObjEquiv (X u.val) R k).toModuleIso)
    (fun {u v} p ↦ by
      ext x
      have hle : u.val ≤ v.val :=
        Fin.le_def.mpr (by have := chainDigraph_val_add_length p; omega)
      dsimp only [Functor.comp_obj, Functor.comp_map, Monotone.functor]
      erw [chainDigraphPathsFunctor_map, ModuleCat.hom_comp, ModuleCat.hom_comp,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
        simplicialFiltrationGModule_map_path, ModuleCat.hom_ofHom]
      exact orderedSimplicialHomologyFunctorObjEquiv_naturality (hX hle) R k x)

@[simp, grind =] theorem simplicialFiltrationGModuleNatIso_hom_app {ι : Type w} [LinearOrder ι]
    {n : ℕ} (X : Fin (n + 1) → AbstractSimplicialComplex ι) (hX : Monotone X) (R : Type u)
    [Ring R] (k : ℕ) (u : DagVertex (chainDigraph (n + 1))) :
    (simplicialFiltrationGModuleNatIso X hX R k).hom.app u =
      ModuleCat.ofHom (orderedSimplicialHomologyFunctorObjEquiv (X u.val) R k).toLinearMap := rfl

/-- Concrete birth-and-death witness on `Fin 3` over any division ring `𝔽`: in the monotone
filtration sending `0` to $S^1_3$ and `m + 1` to $\Delta^2_3$, $H_1^0(X_0)$ has rank $1$ and
$H_1^1(X_0) = 0$. -/
theorem exists_fin_three_simplicialPersistenceGroup_birth_death (𝔽 : Type u) [DivisionRing 𝔽] :
    ∃ (X : ℕ → AbstractSimplicialComplex (Fin 3)) (hX : Monotone X),
      Module.finrank 𝔽 (simplicialPersistenceGroup X hX 𝔽 1 0 0) = 1 ∧
        simplicialPersistenceGroup X hX 𝔽 1 0 1 = ⊥ := by
  let X : ℕ → AbstractSimplicialComplex (Fin 3)
    | 0 => AbstractSimplicialComplex.standardSuccSimplexBoundary 1 | _ + 1 => ⊤
  have hX : Monotone X := fun a b hab ↦ by
    cases a with
    | zero => cases b with | zero => exact le_rfl | succ _ => exact le_top
    | succ _ => cases b with | zero => omega | succ _ => exact le_rfl
  refine ⟨X, hX, ?_, ?_⟩
  · rw [simplicialPersistenceGroup_zero, finrank_top]
    exact AbstractSimplicialComplex.bettiNumber_standardSuccSimplexBoundary_one_one 𝔽
  · have hβ : (X (0 + 1)).bettiNumber 𝔽 1 = 0 :=
      AbstractSimplicialComplex.bettiNumber_top_fin_three_one 𝔽
    have : Module.Finite 𝔽 ((X (0 + 1)).SimplicialHomology 𝔽 1) := inferInstance
    have : Subsingleton ((X (0 + 1)).SimplicialHomology 𝔽 1) := Module.finrank_zero_iff.mp hβ
    exact Subsingleton.elim _ _

end SimplicialHomology
end Papers.arxiv_2012_02886
