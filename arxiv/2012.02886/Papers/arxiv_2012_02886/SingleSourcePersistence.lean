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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2012_02886.Preliminaries
public import Papers.arxiv_2012_02886.Preradicals
public import Papers.arxiv_2012_02886.DiagramPreradicals

/-!
# Single-Source Single-Sink Persistence, Standard Persistence, and Multidimensional Persistence

Formalization of Section 4 (lines 269–341, Propositions 4.1 and 4.2) of Sebastian Pardo G.
and Gabriel A. Silva, *A category theory approach using preradicals to model information flows in
networks* (`main.tex`, `arXiv:2012.02886v1`), over standard Lean
axioms:
1. **Finite DAG reachability and single-source/single-sink limits and colimits** (lines 271–284;
   Chambers–Letscher Lemma 3.3): `exists_source_path_of_isAcyclic`, `exists_sink_path_of_isAcyclic`,
   `sourceCone`, `isLimitSourceCone`, `limitIsoSource`, `sinkCocone`, `isColimitSinkCocone`,
   `colimitIsoSink`.
2. **Proposition 4.1 (lines 285–317)**:
   `diagramAlpha_singleSource_singleSink_eq_range`,
   `persistence_singleSource_singleSink_eq_map_diagramAlpha`,
   `comap_colimit_ι_persistence_eq_diagramAlpha`, `persistenceSingleSourceSingleSinkEquiv`, and
   arbitrary preradical persistence (`preradical_singleSource_singleSink_map_le`,
   `preradical_persistenceMap_le`).
3. **Proposition 4.2 (lines 318–340)**: `CommutativeGModule.restrict`, `GraphFiltration.restrict`,
   standard persistence (`chainInterval`, `standardPersistence_eq_diagramAlpha`, Appendix A
   `simplicialPersistenceGroup_eq_diagramAlpha`), multidimensional persistence (`gridDigraph`,
   `gridBox`, `multidimRankInvariant`, `multidimPersistence_eq_diagramAlpha`,
   `multidimRankInvariant_eq_diagramAlpha`), and concrete `ℚ` non-vacuity benchmarks.

## Formalization notes
- **Standard persistence interval notation (`arXiv:2012.02886v1`, Section 4, line 323)**: Prop.
  4.2(1) writes $\{X_i, \dots, X_p\}$ for the vertex set of $I_{i,p}$ while evaluating
  $H_k(X_{i+p})$ on lines 323, 330, 332 (and Appendix A line 617); `chainInterval n i p` formalizes
  the intended interval $\{j \mid i \le j \le i + p\}$.
-/

public section

universe u v w
namespace Papers.arxiv_2012_02886
open CategoryTheory CategoryTheory.Limits

/-! ### 1. Finite DAG Reachability and Single-Source / Single-Sink Limits & Colimits -/

section FiniteDagReachability
variable {V : Type v} {D : Digraph V}

/-- Directed path existence in `DagVertex D` coincides with `Relation.ReflTransGen D.Adj`. -/
theorem nonempty_path_iff_reflTransGen {u v : V} :
    Nonempty (Quiver.Path (⟨u⟩ : DagVertex D) ⟨v⟩) ↔ Relation.ReflTransGen D.Adj u v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ ?_⟩
  · suffices ∀ {x y : DagVertex D}, Quiver.Path x y → Relation.ReflTransGen D.Adj x.val y.val from
      this p
    intro _ _ q; induction q with | nil => exact .refl | cons _ e ih => exact ih.tail e.down
  · induction h with
    | refl => exact ⟨.nil⟩
    | tail _ hadj ih => obtain ⟨p⟩ := ih; exact ⟨p.cons (DagVertex.homOfAdj hadj)⟩

private theorem reachable_of_reflTransGen {u v : V} (hacyc : D.IsAcyclic)
    (h : Relation.ReflTransGen D.Adj u v) : D.toSimpleGraphInclusive.Reachable u v := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl u
  | @tail _ _ _ hxy ih =>
    exact ih.trans (SimpleGraph.Adj.reachable ⟨hacyc.isLoopless.ne_of_adj hxy, .inl hxy⟩)

/-- Every vertex in a finite acyclic digraph is reachable from some source vertex. -/
theorem exists_source_path_of_isAcyclic [Finite V] (hacyc : D.IsAcyclic) (v : V) :
    ∃ s : V, D.IsSource s ∧ Nonempty (Quiver.Path (⟨s⟩ : DagVertex D) ⟨v⟩) := by
  have : IsTrans V (Relation.TransGen D.Adj) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen D.Adj) := ⟨hacyc⟩
  obtain ⟨s, hsS, hsmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen D.Adj)).has_min
      {u : V | Relation.ReflTransGen D.Adj u v} ⟨v, .refl⟩
  exact ⟨s, fun u hus ↦ hsmin u (.head hus hsS) (.single hus),
    nonempty_path_iff_reflTransGen.mpr hsS⟩

/-- Every vertex in a finite acyclic digraph reaches some sink vertex. -/
theorem exists_sink_path_of_isAcyclic [Finite V] (hacyc : D.IsAcyclic) (v : V) :
    ∃ t : V, D.IsSink t ∧ Nonempty (Quiver.Path (⟨v⟩ : DagVertex D) ⟨t⟩) := by
  have : IsTrans V (flip (Relation.TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (Relation.TransGen D.Adj)) := ⟨hacyc⟩
  obtain ⟨t, htS, htmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (flip (Relation.TransGen D.Adj))).has_min
      {w : V | Relation.ReflTransGen D.Adj v w} ⟨v, .refl⟩
  exact ⟨t, fun w htw ↦ htmin w (htS.tail htw) (.single htw),
    nonempty_path_iff_reflTransGen.mpr htS⟩

/-- In a finite acyclic digraph with unique source `s`, every vertex admits a path from `s`. -/
theorem nonempty_path_of_uniqueSource [Finite V] (hacyc : D.IsAcyclic) {s : V}
    (hs : ∀ u, D.IsSource u ↔ u = s) (v : V) :
    Nonempty (Quiver.Path (⟨s⟩ : DagVertex D) ⟨v⟩) := by
  obtain ⟨s', hs', hp⟩ := exists_source_path_of_isAcyclic hacyc v
  obtain rfl := (hs s').mp hs'; exact hp

/-- A finite acyclic digraph with unique source `s` is weakly preconnected. -/
theorem preconnected_of_uniqueSource [Finite V] (hacyc : D.IsAcyclic) {s : V}
    (hs : ∀ u, D.IsSource u ↔ u = s) : D.toSimpleGraphInclusive.Preconnected := fun u v ↦
  (reachable_of_reflTransGen hacyc (nonempty_path_iff_reflTransGen.mp
    (nonempty_path_of_uniqueSource hacyc hs u))).symm.trans (reachable_of_reflTransGen hacyc
      (nonempty_path_iff_reflTransGen.mp (nonempty_path_of_uniqueSource hacyc hs v)))

/-- In a finite acyclic digraph with unique sink `t`, every vertex admits a path to `t`. -/
theorem nonempty_path_of_uniqueSink [Finite V] (hacyc : D.IsAcyclic) {t : V}
    (ht : ∀ u, D.IsSink u ↔ u = t) (v : V) :
    Nonempty (Quiver.Path (⟨v⟩ : DagVertex D) ⟨t⟩) := by
  obtain ⟨t', ht', hp⟩ := exists_sink_path_of_isAcyclic hacyc v
  obtain rfl := (ht t').mp ht'; exact hp

/-- A finite acyclic digraph with unique sink `t` is weakly preconnected. -/
theorem preconnected_of_uniqueSink [Finite V] (hacyc : D.IsAcyclic) {t : V}
    (ht : ∀ u, D.IsSink u ↔ u = t) : D.toSimpleGraphInclusive.Preconnected := fun u v ↦
  (reachable_of_reflTransGen hacyc (nonempty_path_iff_reflTransGen.mp
    (nonempty_path_of_uniqueSink hacyc ht u))).trans (reachable_of_reflTransGen hacyc
      (nonempty_path_iff_reflTransGen.mp (nonempty_path_of_uniqueSink hacyc ht v))).symm

end FiniteDagReachability

section SingleSourceLimitAndColimit
variable {K : Type u} [Ring K] {V : Type v} [Finite V] {D : Digraph V}

/-- Explicit limit cone over `M.rep` with apex `M.rep.obj ⟨s⟩` when `s` is the unique source. -/
@[expose] noncomputable def sourceCone (M : CommutativeGModule.{u, v, w} K D)
    (hacyc : D.IsAcyclic) {s : V} (hs : ∀ u, D.IsSource u ↔ u = s) : Cone M.rep where
  pt := M.rep.obj ⟨s⟩
  π := { app := fun v ↦ M.rep.map (Classical.choice (nonempty_path_of_uniqueSource hacyc hs v.val))
         naturality := fun _ _ _ ↦ by
           dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
           rw [Category.id_comp]; erw [← M.rep.map_comp]; exact M.comm _ _ }
@[simp, grind =] theorem sourceCone_π_app_self (M : CommutativeGModule.{u, v, w} K D)
    (hacyc : D.IsAcyclic) {s : V} (hs : ∀ u, D.IsSource u ↔ u = s) :
    (sourceCone M hacyc hs).π.app ⟨s⟩ = 𝟙 (M.rep.obj ⟨s⟩) := by
  change M.rep.map _ = 𝟙 (M.rep.obj ⟨s⟩); exact (M.comm _ .nil).trans (M.rep.map_id ⟨s⟩)

/-- `sourceCone M hacyc hs` is a limiting cone for `M.rep` (Chambers–Letscher Lemma 3.3). -/
noncomputable def isLimitSourceCone (M : CommutativeGModule.{u, v, w} K D) (hacyc : D.IsAcyclic)
    {s : V} (hs : ∀ u, D.IsSource u ↔ u = s) : IsLimit (sourceCone M hacyc hs) where
  lift c := c.π.app ⟨s⟩
  fac c v := by
    change c.π.app ⟨s⟩ ≫ M.rep.map _ = c.π.app v
    exact (Category.id_comp _).symm.trans
      (c.π.naturality (Classical.choice (nonempty_path_of_uniqueSource hacyc hs v.val))).symm
  uniq _ m hm :=
    (Category.comp_id m).symm.trans (by have h := hm ⟨s⟩; rwa [sourceCone_π_app_self] at h)

/-- In a finite acyclic digraph with unique source `s`, `limit.π M.rep ⟨s⟩` is an isomorphism. -/
theorem isIso_limit_π_of_uniqueSource (M : CommutativeGModule.{u, v, max u v w} K D)
    (hacyc : D.IsAcyclic) {s : V} (hs : ∀ u, D.IsSource u ↔ u = s) :
    IsIso (limit.π M.rep ⟨s⟩) := by
  let e := (limit.isLimit M.rep).conePointUniqueUpToIso (isLimitSourceCone M hacyc hs)
  have he : e.hom = limit.π M.rep ⟨s⟩ := (Category.comp_id e.hom).symm.trans
    ((congrArg (e.hom ≫ ·) (sourceCone_π_app_self M hacyc hs).symm).trans
      ((limit.isLimit M.rep).conePointUniqueUpToIso_hom_comp (isLimitSourceCone M hacyc hs) ⟨s⟩))
  rw [← he]; exact e.isIso_hom

/-- Canonical isomorphism `limit M.rep ≅ M.rep.obj ⟨s⟩` for a unique source `s`. -/
noncomputable def limitIsoSource (M : CommutativeGModule.{u, v, max u v w} K D)
    (hacyc : D.IsAcyclic) {s : V} (hs : ∀ u, D.IsSource u ↔ u = s) :
    limit M.rep ≅ M.rep.obj ⟨s⟩ :=
  have := isIso_limit_π_of_uniqueSource M hacyc hs; asIso (limit.π M.rep ⟨s⟩)
@[simp, grind =] theorem limitIsoSource_hom (M : CommutativeGModule.{u, v, max u v w} K D)
    (hacyc : D.IsAcyclic) {s : V} (hs : ∀ u, D.IsSource u ↔ u = s) :
    (limitIsoSource M hacyc hs).hom = limit.π M.rep ⟨s⟩ := by rfl

/-- Explicit colimit cocone over `M.rep` with nadir `M.rep.obj ⟨t⟩` when `t` is the unique sink. -/
@[expose] noncomputable def sinkCocone (M : CommutativeGModule.{u, v, w} K D)
    (hacyc : D.IsAcyclic) {t : V} (ht : ∀ u, D.IsSink u ↔ u = t) : Cocone M.rep where
  pt := M.rep.obj ⟨t⟩
  ι := { app := fun v ↦ M.rep.map (Classical.choice (nonempty_path_of_uniqueSink hacyc ht v.val))
         naturality := fun _ _ _ ↦ by
           dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
           rw [Category.comp_id]; erw [← M.rep.map_comp]; exact M.comm _ _ }
@[simp, grind =] theorem sinkCocone_ι_app_self (M : CommutativeGModule.{u, v, w} K D)
    (hacyc : D.IsAcyclic) {t : V} (ht : ∀ u, D.IsSink u ↔ u = t) :
    (sinkCocone M hacyc ht).ι.app ⟨t⟩ = 𝟙 (M.rep.obj ⟨t⟩) := by
  change M.rep.map _ = 𝟙 (M.rep.obj ⟨t⟩); exact (M.comm _ .nil).trans (M.rep.map_id ⟨t⟩)

/-- `sinkCocone M hacyc ht` is a colimiting cocone for `M.rep` (Chambers–Letscher Lemma 3.3). -/
noncomputable def isColimitSinkCocone (M : CommutativeGModule.{u, v, w} K D) (hacyc : D.IsAcyclic)
    {t : V} (ht : ∀ u, D.IsSink u ↔ u = t) : IsColimit (sinkCocone M hacyc ht) where
  desc k := k.ι.app ⟨t⟩
  fac k v := by
    change M.rep.map _ ≫ k.ι.app ⟨t⟩ = k.ι.app v
    exact (k.ι.naturality (Classical.choice (nonempty_path_of_uniqueSink hacyc ht v.val))).trans
      (Category.comp_id _)
  uniq _ m hm :=
    (Category.id_comp m).symm.trans (by have h := hm ⟨t⟩; rwa [sinkCocone_ι_app_self] at h)

/-- In a finite acyclic digraph with unique sink `t`, `colimit.ι M.rep ⟨t⟩` is an isomorphism. -/
theorem isIso_colimit_ι_of_uniqueSink (M : CommutativeGModule.{u, v, max u v w} K D)
    (hacyc : D.IsAcyclic) {t : V} (ht : ∀ u, D.IsSink u ↔ u = t) :
    IsIso (colimit.ι M.rep ⟨t⟩) := by
  let e := (colimit.isColimit M.rep).coconePointUniqueUpToIso (isColimitSinkCocone M hacyc ht)
  have he : e.inv = colimit.ι M.rep ⟨t⟩ := (Category.id_comp e.inv).symm.trans
    ((congrArg (· ≫ e.inv) (sinkCocone_ι_app_self M hacyc ht).symm).trans
      ((colimit.isColimit M.rep).comp_coconePointUniqueUpToIso_inv
        (isColimitSinkCocone M hacyc ht) ⟨t⟩))
  rw [← he]; exact e.isIso_inv

/-- Canonical isomorphism `colimit M.rep ≅ M.rep.obj ⟨t⟩` for a unique sink `t`. -/
noncomputable def colimitIsoSink (M : CommutativeGModule.{u, v, max u v w} K D)
    (hacyc : D.IsAcyclic) {t : V} (ht : ∀ u, D.IsSink u ↔ u = t) :
    colimit M.rep ≅ M.rep.obj ⟨t⟩ :=
  have := isIso_colimit_ι_of_uniqueSink M hacyc ht; (asIso (colimit.ι M.rep ⟨t⟩)).symm
@[simp, grind =] theorem colimitIsoSink_inv (M : CommutativeGModule.{u, v, max u v w} K D)
    (hacyc : D.IsAcyclic) {t : V} (ht : ∀ u, D.IsSink u ↔ u = t) :
    (colimitIsoSink M hacyc ht).inv = colimit.ι M.rep ⟨t⟩ := by rfl

end SingleSourceLimitAndColimit

/-! ### 2. Proposition 4.1: Single-Source Single-Sink Persistence via $\alpha$-Preradicals -/

section Proposition41
variable {K : Type u} [Ring K] {V : Type v} {D : Digraph V}

/-- `diagramAlpha M.rep x ⊤ y` equals `LinearMap.range (M.rep.map p₀).hom` for any path `p₀`. -/
theorem diagramAlpha_eq_range_of_path (M : CommutativeGModule.{u, v, w} K D)
    {x y : DagVertex D} (p₀ : Quiver.Path x y) :
    diagramAlpha M.rep x ⊤ y = LinearMap.range (M.rep.map p₀).hom := by
  let x' : CategoryTheory.Paths (DagVertex D) := (Paths.of _).obj x
  let y' : CategoryTheory.Paths (DagVertex D) := (Paths.of _).obj y
  let q₀ : x' ⟶ y' := p₀
  refine (diagramAlpha_def M.rep x' ⊤ y').trans (le_antisymm (iSup_le fun p ↦ ?_) ?_)
  · erw [M.comm p p₀, Submodule.map_top]; exact le_rfl
  · rw [← Submodule.map_top (M.rep.map p₀).hom]
    exact le_iSup (fun q : x' ⟶ y' ↦ (⊤ : Submodule K (M.rep.obj x')).map (M.rep.map q).hom) q₀

/-- At any vertex `s`, `diagramAlpha M.rep ⟨s⟩ ⊤ ⟨s⟩ = ⊤`. -/
theorem diagramAlpha_singleSource_at_source (M : CommutativeGModule.{u, v, w} K D) (s : V) :
    diagramAlpha M.rep ⟨s⟩ ⊤ ⟨s⟩ = ⊤ := eq_top_iff.mpr (le_diagramAlpha_self M.rep ⟨s⟩ ⊤)

/-- In a finite acyclic digraph with unique source `s`, for any vertex `t` there exists
`p₀ : Quiver.Path ⟨s⟩ ⟨t⟩` with `diagramAlpha M.rep ⟨s⟩ ⊤ ⟨t⟩ = range (M.rep.map p₀)`. -/
theorem diagramAlpha_singleSource_singleSink_eq_range [Finite V]
    (M : CommutativeGModule.{u, v, w} K D) (hacyc : D.IsAcyclic)
    {s : V} (hs : ∀ u, D.IsSource u ↔ u = s) (t : V) :
    ∃ p₀ : Quiver.Path (⟨s⟩ : DagVertex D) ⟨t⟩,
      diagramAlpha M.rep ⟨s⟩ ⊤ ⟨t⟩ = LinearMap.range (M.rep.map p₀).hom :=
  let ⟨p₀⟩ := nonempty_path_of_uniqueSource hacyc hs t; ⟨p₀, diagramAlpha_eq_range_of_path M p₀⟩

/-- Commutative inclusion square of `diagramAlphaFunctor M.rep ⟨s⟩ ⊤` along any path `p`. -/
theorem diagramAlpha_singleSource_singleSink_comm (M : CommutativeGModule.{u, v, w} K D) (s : V)
    {x y : DagVertex D} (p : Quiver.Path x y) :
    (diagramAlphaFunctor M.rep ⟨s⟩ ⊤).map p ≫ (diagramAlphaι M.rep ⟨s⟩ ⊤).app y =
      (diagramAlphaι M.rep ⟨s⟩ ⊤).app x ≫ M.rep.map p :=
  (diagramAlphaι M.rep ⟨s⟩ ⊤).naturality p

/-- **Proposition 4.1**: `(diagramAlpha M.rep ⟨s⟩ ⊤ ⟨t⟩).map (colimit.ι M.rep
⟨t⟩).hom = persistence M hconn` (and equivalently `(colimitIsoSink M hacyc ht).inv`) for finite
acyclic single-source `s`, single-sink `t` DAGs. -/
theorem persistence_singleSource_singleSink_eq_map_diagramAlpha [Finite V] [Nonempty V]
    (M : CommutativeGModule.{u, v, max u v w} K D) (hacyc : D.IsAcyclic)
    {s t : V} (hs : ∀ u, D.IsSource u ↔ u = s) (ht : ∀ u, D.IsSink u ↔ u = t)
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    (diagramAlpha M.rep ⟨s⟩ ⊤ ⟨t⟩).map (colimit.ι M.rep ⟨t⟩).hom = persistence M hconn := by
  obtain ⟨p₀⟩ := nonempty_path_of_uniqueSink hacyc ht s
  let s' : Paths (DagVertex D) := (Paths.of _).obj ⟨s⟩
  let t' : Paths (DagVertex D) := (Paths.of _).obj ⟨t⟩
  let q₀ : s' ⟶ t' := p₀
  have : IsIso (limit.π M.rep s') := isIso_limit_π_of_uniqueSource M hacyc hs
  have hsurj := (ModuleCat.epi_iff_surjective (limit.π M.rep s')).mp inferInstance
  have heq : limit.π M.rep s' ≫ M.rep.map q₀ ≫ (colimitIsoSink M hacyc ht).inv =
      persistenceMap M hconn := by
    rw [colimitIsoSink_inv]; erw [colimit.w M.rep q₀]; exact (persistenceMap_eq M hconn s).symm
  rw [diagramAlpha_eq_range_of_path M p₀, persistence_def, ← heq, colimitIsoSink_inv]
  change (LinearMap.range (M.rep.map q₀).hom).map (colimit.ι M.rep t').hom =
    LinearMap.range ((limit.π M.rep s' ≫ M.rep.map q₀ ≫ colimit.ι M.rep t').hom)
  rw [← LinearMap.range_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]

/-- **Proposition 4.1 (pullback form)**: preimage of `persistence M hconn` under `colimit.ι`. -/
theorem comap_colimit_ι_persistence_eq_diagramAlpha [Finite V] [Nonempty V]
    (M : CommutativeGModule.{u, v, max u v w} K D) (hacyc : D.IsAcyclic)
    {s t : V} (hs : ∀ u, D.IsSource u ↔ u = s) (ht : ∀ u, D.IsSink u ↔ u = t)
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    (persistence M hconn).comap (colimit.ι M.rep ⟨t⟩).hom = diagramAlpha M.rep ⟨s⟩ ⊤ ⟨t⟩ := by
  have : IsIso (colimit.ι M.rep ⟨t⟩) := isIso_colimit_ι_of_uniqueSink M hacyc ht
  have hinj := (ModuleCat.mono_iff_injective (colimit.ι M.rep ⟨t⟩)).mp inferInstance
  rw [← persistence_singleSource_singleSink_eq_map_diagramAlpha M hacyc hs ht hconn]
  exact Submodule.comap_map_eq_of_injective hinj _

/-- Canonical `K`-linear equivalence `↥(diagramAlpha M.rep ⟨s⟩ ⊤ ⟨t⟩) ≃ₗ[K] ↥(persistence M hconn)`
induced by `colimit.ι M.rep ⟨t⟩`. -/
noncomputable def persistenceSingleSourceSingleSinkEquiv [Finite V] [Nonempty V]
    (M : CommutativeGModule.{u, v, max u v w} K D) (hacyc : D.IsAcyclic)
    {s t : V} (hs : ∀ u, D.IsSource u ↔ u = s) (ht : ∀ u, D.IsSink u ↔ u = t)
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    ↥(diagramAlpha M.rep ⟨s⟩ ⊤ ⟨t⟩) ≃ₗ[K] ↥(persistence M hconn) :=
  have : IsIso (colimit.ι M.rep ⟨t⟩) := isIso_colimit_ι_of_uniqueSink M hacyc ht
  have hinj := (ModuleCat.mono_iff_injective (colimit.ι M.rep ⟨t⟩)).mp inferInstance
  (Submodule.equivMapOfInjective (colimit.ι M.rep ⟨t⟩).hom hinj _).trans (LinearEquiv.ofEq _ _
    (persistence_singleSource_singleSink_eq_map_diagramAlpha M hacyc hs ht hconn))
@[simp, grind =] theorem persistenceSingleSourceSingleSinkEquiv_apply_coe [Finite V] [Nonempty V]
    (M : CommutativeGModule.{u, v, max u v w} K D) (hacyc : D.IsAcyclic)
    {s t : V} (hs : ∀ u, D.IsSource u ↔ u = s) (ht : ∀ u, D.IsSink u ↔ u = t)
    (hconn : D.toSimpleGraphInclusive.Preconnected) (x : ↥(diagramAlpha M.rep ⟨s⟩ ⊤ ⟨t⟩)) :
    (persistenceSingleSourceSingleSinkEquiv M hacyc hs ht hconn x : ↥(colimit M.rep)) =
      (colimit.ι M.rep ⟨t⟩).hom x.1 := by rfl

/-- Naturality of any module preradical `σ` along directed paths in `M.rep` (lines 309–315). -/
theorem preradical_singleSource_singleSink_comm (σ : ModuleCat.ModulePreradical.{w, u} K)
    (M : CommutativeGModule.{u, v, w} K D) {x y : DagVertex D} (p : Quiver.Path x y) :
    (preradicalDiagram σ M.rep).map p ≫ (preradicalDiagramι σ M.rep).app y =
      (preradicalDiagramι σ M.rep).app x ≫ M.rep.map p := preradicalDiagram_comm σ M.rep p

/-- Preradical image along `p₀ : s ⟶ t` lies in `range (M.rep.map p₀) ⊓ σ (M.rep.obj ⟨t⟩)`. -/
theorem preradical_singleSource_singleSink_map_le (σ : ModuleCat.ModulePreradical.{w, u} K)
    (M : CommutativeGModule.{u, v, w} K D) {s t : V}
    (p₀ : Quiver.Path (⟨s⟩ : DagVertex D) ⟨t⟩) :
    (σ (M.rep.obj ⟨s⟩)).map (M.rep.map p₀).hom ≤
      LinearMap.range (M.rep.map p₀).hom ⊓ σ (M.rep.obj ⟨t⟩) :=
  le_inf ((Submodule.map_mono le_top).trans_eq (Submodule.map_top _)) (σ.map_le (M.rep.map p₀))

/-- Persistent image of `σ (limit M.rep)` lies in `persistence M hconn ⊓ σ (colimit M.rep)`. -/
theorem preradical_persistenceMap_le (σ : ModuleCat.ModulePreradical.{max u v w, u} K)
    (M : CommutativeGModule.{u, v, max u v w} K D) [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    (σ (limit M.rep)).map (persistenceMap M hconn).hom ≤ persistence M hconn ⊓ σ (colimit M.rep) :=
  le_inf ((Submodule.map_mono le_top).trans_eq (Submodule.map_top _))
    (σ.map_le (persistenceMap M hconn))

end Proposition41

/-! ### 3. Induced Subgraph Restrictions and Proposition 4.2(1): Standard Persistence -/

section SubgraphRestriction
variable {V : Type v} {D : Digraph V}

/-- Push a directed path in `D.induce S` forward to a path in `D`. -/
@[expose] def inducePathMap {S : Set V} {x : DagVertex (D.induce S)} :
    ∀ {y : DagVertex (D.induce S)}, Quiver.Path x y →
      Quiver.Path (⟨x.val.1⟩ : DagVertex D) ⟨y.val.1⟩
  | _, .nil => .nil
  | _, .cons p e => (inducePathMap p).cons (DagVertex.homOfAdj (Digraph.induce_adj.mp e.down))
@[simp, grind =] theorem inducePathMap_nil {S : Set V} (x : DagVertex (D.induce S)) :
    inducePathMap (.nil : Quiver.Path x x) = .nil := by rfl
@[simp, grind =] theorem inducePathMap_cons {S : Set V} {x y z : DagVertex (D.induce S)}
    (p : Quiver.Path x y) (e : y ⟶ z) : inducePathMap (p.cons e) =
      (inducePathMap p).cons (DagVertex.homOfAdj (Digraph.induce_adj.mp e.down)) := by rfl

/-- Canonical embedding functor `Paths (DagVertex (D.induce S)) ⥤ Paths (DagVertex D)`. -/
@[expose] def inducePathsFunctor (D : Digraph V) (S : Set V) :
    CategoryTheory.Paths (DagVertex (D.induce S)) ⥤ CategoryTheory.Paths (DagVertex D) :=
  CategoryTheory.Paths.lift
    ({ obj := fun u ↦ ⟨u.val.1⟩
       map := fun e ↦ (DagVertex.homOfAdj (Digraph.induce_adj.mp e.down)).toPath } :
      DagVertex (D.induce S) ⥤q CategoryTheory.Paths (DagVertex D))
@[simp, grind =] theorem inducePathsFunctor_obj (D : Digraph V) (S : Set V)
    (u : DagVertex (D.induce S)) : (inducePathsFunctor D S).obj u = ⟨u.val.1⟩ := by rfl
@[simp, grind =] theorem inducePathsFunctor_map (D : Digraph V) (S : Set V)
    {x y : DagVertex (D.induce S)} (p : Quiver.Path x y) :
    (inducePathsFunctor D S).map p = inducePathMap p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (inducePathsFunctor D S).map p ≫ (DagVertex.homOfAdj _).toPath = _; rw [ih]; rfl

/-- Restricting a `CommutativeGModule K D` to an induced subdigraph `D.induce S`. -/
@[expose] def CommutativeGModule.restrict {K : Type u} [Ring K]
    (M : CommutativeGModule.{u, v, w} K D) (S : Set V) :
    CommutativeGModule.{u, v, w} K (D.induce S) where
  rep := inducePathsFunctor D S ⋙ M.rep
  comm _ _ _ _ := M.comm _ _
@[simp, grind =] theorem CommutativeGModule.restrict_rep {K : Type u} [Ring K]
    (M : CommutativeGModule.{u, v, w} K D) (S : Set V) :
    (M.restrict S).rep = inducePathsFunctor D S ⋙ M.rep := by rfl

/-- Restricting a `GraphFiltration D X` to an induced subdigraph `D.induce S`. -/
@[expose] def GraphFiltration.restrict {X : Type w} [TopologicalSpace X]
    (χ : GraphFiltration D X) (S : Set V) : GraphFiltration (D.induce S) X where
  subspace u := χ.subspace u.1
  edgeMap _ _ h := χ.edgeMap (Digraph.induce_adj.mp h)
  isEmbedding_edgeMap _ _ h := χ.isEmbedding_edgeMap (Digraph.induce_adj.mp h)
@[simp, grind =] theorem GraphFiltration.restrict_subspace {X : Type w} [TopologicalSpace X]
    (χ : GraphFiltration D X) (S : Set V) (u : S) :
    (χ.restrict S).subspace u = χ.subspace u.1 := by rfl

/-- Restricting `χ.toTopDiagram` to `D.induce S` factors through `inducePathsFunctor`. -/
theorem GraphFiltration.toTopDiagram_restrict {X : Type w} [TopologicalSpace X]
    (χ : GraphFiltration D X) (S : Set V) :
    (χ.restrict S).toTopDiagram = inducePathsFunctor D S ⋙ χ.toTopDiagram := by
  rw [GraphFiltration.toTopDiagram_def]
  refine (CategoryTheory.Paths.lift_unique _ (inducePathsFunctor D S ⋙ χ.toTopDiagram) ?_).symm
  refine Prefunctor.ext (fun _ ↦ rfl) fun _ _ e ↦ ?_
  change χ.toTopDiagram.map ((inducePathsFunctor D S).map e.toPath) =
    TopCat.ofHom (χ.edgeMap (Digraph.induce_adj.mp e.down))
  erw [inducePathsFunctor_map, inducePathMap_cons, inducePathMap_nil]
  exact GraphFiltration.toTopDiagram_map_toPath χ
    (DagVertex.homOfAdj (Digraph.induce_adj.mp e.down))

/-- Restricting `χ.singularHomologyRep` to `D.induce S` factors through `inducePathsFunctor`. -/
theorem GraphFiltration.singularHomologyRep_restrict {X : Type w} [TopologicalSpace X]
    (χ : GraphFiltration D X) (K : Type u) [Ring K] (k : ℕ) (S : Set V) :
    (χ.restrict S).singularHomologyRep K k =
      inducePathsFunctor D S ⋙ χ.singularHomologyRep K k := by
  rw [GraphFiltration.singularHomologyRep_def, GraphFiltration.toTopDiagram_restrict,
    GraphFiltration.singularHomologyRep_def, Functor.assoc]

/-- Topological path-commutativity passes to induced subdigraphs. -/
theorem GraphFiltration.IsCommutativeTop.restrict {X : Type w} [TopologicalSpace X]
    {χ : GraphFiltration D X} (hcomm : χ.IsCommutativeTop) (S : Set V) :
    (χ.restrict S).IsCommutativeTop := fun _ _ _ _ ↦ by
  rw [GraphFiltration.toTopDiagram_restrict]; exact hcomm _ _

/-- The persistence $G$-module of `χ.restrict S` equals `(χ.persistenceGModule K k hcomm).restrict
S`. -/
theorem GraphFiltration.persistenceGModule_restrict {X : Type w} [TopologicalSpace X]
    (χ : GraphFiltration D X) (K : Type u) [Ring K] (k : ℕ)
    (hcomm : χ.IsCommutativeTop) (S : Set V) :
    (χ.restrict S).persistenceGModule K k (hcomm.restrict S) =
      (χ.persistenceGModule K k hcomm).restrict S := by
  ext1; exact χ.singularHomologyRep_restrict K k S

end SubgraphRestriction

section StandardPersistence

/-- Vertex subset $I_{i,p} = \{j \in \mathrm{Fin}(n + 1) \mid i \le j \le i + p\}$. -/
@[expose] def chainInterval (n i p : ℕ) : Set (Fin (n + 1)) :=
  {j : Fin (n + 1) | i ≤ j.val ∧ j.val ≤ i + p}
@[simp, grind =] theorem mem_chainInterval_iff {n i p : ℕ} {j : Fin (n + 1)} :
    j ∈ chainInterval n i p ↔ i ≤ j.val ∧ j.val ≤ i + p := .rfl

/-- Every induced subdigraph `(chainDigraph (n + 1)).induce (chainInterval n i p)` is acyclic. -/
theorem isAcyclic_chainDigraph_induce (n i p : ℕ) :
    ((chainDigraph (n + 1)).induce (chainInterval n i p)).IsAcyclic :=
  (isAcyclic_chainDigraph (n + 1)).induce (chainInterval n i p)

/-- Unique source characterization on `chainInterval n i p` whenever `i + p ≤ n`. -/
theorem uniqueSource_chainInterval {n i p : ℕ} (h : i + p ≤ n) (u : chainInterval n i p) :
    ((chainDigraph (n + 1)).induce (chainInterval n i p)).IsSource u ↔
      u = ⟨⟨i, by omega⟩, ⟨le_rfl, Nat.le_add_right i p⟩⟩ := by
  refine ⟨fun hu ↦ ?_, fun hEq w hw ↦ ?_⟩
  · by_contra hne
    have hlt := u.1.isLt; have hu1 := u.2.1; have hu2 := u.2.2
    have hne' : u.1.val ≠ i := fun heq ↦ hne (Subtype.ext (Fin.ext heq))
    refine hu ⟨⟨u.1.val - 1, by omega⟩, show i ≤ u.1.val - 1 ∧ u.1.val - 1 ≤ i + p by omega⟩ ?_
    rw [Digraph.induce_adj, chainDigraph_adj]; change (u.1.val - 1) + 1 = _; omega
  · subst hEq; rw [Digraph.induce_adj, chainDigraph_adj] at hw
    have hw1 := w.2.1; change w.1.val + 1 = i at hw; omega

/-- Unique sink characterization on `chainInterval n i p` whenever `i + p ≤ n`. -/
theorem uniqueSink_chainInterval {n i p : ℕ} (h : i + p ≤ n) (u : chainInterval n i p) :
    ((chainDigraph (n + 1)).induce (chainInterval n i p)).IsSink u ↔
      u = ⟨⟨i + p, by omega⟩, ⟨Nat.le_add_right i p, le_rfl⟩⟩ := by
  refine ⟨fun hu ↦ ?_, fun hEq w hw ↦ ?_⟩
  · by_contra hne
    have hu1 := u.2.1; have hu2 := u.2.2
    have hne' : u.1.val ≠ i + p := fun heq ↦ hne (Subtype.ext (Fin.ext heq))
    refine hu ⟨⟨u.1.val + 1, by omega⟩, show i ≤ u.1.val + 1 ∧ u.1.val + 1 ≤ i + p by omega⟩ ?_
    rw [Digraph.induce_adj, chainDigraph_adj]
  · subst hEq; rw [Digraph.induce_adj, chainDigraph_adj] at hw
    have hw2 := w.2.2; change (i + p) + 1 = w.1.val at hw; omega

/-- Canonical directed path from `i` to `i + p` in `chainDigraph (n + 1)` when `i + p ≤ n`. -/
def chainDigraphPath (n i : ℕ) : ∀ (p : ℕ) (h : i + p ≤ n),
    Quiver.Path (⟨⟨i, by omega⟩⟩ : DagVertex (chainDigraph (n + 1))) ⟨⟨i + p, by omega⟩⟩
  | 0, _ => .nil
  | p + 1, h => (chainDigraphPath n i p (by omega)).cons
      (DagVertex.homOfAdj ((chainDigraph_adj _ _).mpr rfl))

/-- Every `GraphFiltration` indexed by `chainDigraph (n + 1)` is automatically path-commutative. -/
theorem GraphFiltration.isCommutativeTop_chainDigraph {n : ℕ} {X : Type w} [TopologicalSpace X]
    (χ : GraphFiltration (chainDigraph (n + 1)) X) : χ.IsCommutativeTop :=
  fun _ _ p q ↦ congrArg χ.toTopDiagram.map (Subsingleton.elim p q)

/-- **Proposition 4.2(1) (Standard Persistence, topological form)**: on `chainInterval n i p`,
`diagramAlpha MI.rep ⟨sI⟩ ⊤ ⟨tI⟩` equals `LinearMap.range ((χ.singularHomologyRep K k).map
(chainDigraphPath n i p h)).hom` and pushes forward to `persistence MI hconnI`. -/
theorem standardPersistence_eq_diagramAlpha {n i p : ℕ} (h : i + p ≤ n)
    {X : Type w} [TopologicalSpace X] (χ : GraphFiltration (chainDigraph (n + 1)) X)
    (K : Type u) [Ring K] (k : ℕ) (hcomm : χ.IsCommutativeTop) :
    let I := chainInterval n i p
    let sI : I := ⟨⟨i, by omega⟩, ⟨le_rfl, Nat.le_add_right i p⟩⟩
    let tI : I := ⟨⟨i + p, by omega⟩, ⟨Nat.le_add_right i p, le_rfl⟩⟩
    let : Nonempty I := ⟨sI⟩; let MI := (χ.persistenceGModule K k hcomm).restrict I
    let hconnI := preconnected_of_uniqueSource (isAcyclic_chainDigraph_induce n i p)
      (uniqueSource_chainInterval h)
    diagramAlpha MI.rep ⟨sI⟩ ⊤ ⟨tI⟩ =
        LinearMap.range ((χ.singularHomologyRep K k).map (chainDigraphPath n i p h)).hom ∧
      (diagramAlpha MI.rep ⟨sI⟩ ⊤ ⟨tI⟩).map (colimit.ι MI.rep ⟨tI⟩).hom =
        persistence MI hconnI := by
  intro I sI tI _ MI hconnI
  have hacycI := isAcyclic_chainDigraph_induce n i p
  have hsI := uniqueSource_chainInterval h; have htI := uniqueSink_chainInterval h
  obtain ⟨pI⟩ := nonempty_path_of_uniqueSource hacycI hsI tI
  refine ⟨?_, persistence_singleSource_singleSink_eq_map_diagramAlpha MI hacycI hsI htI hconnI⟩
  rw [diagramAlpha_eq_range_of_path MI pI]
  change LinearMap.range ((χ.singularHomologyRep K k).map ((inducePathsFunctor _ I).map pI)).hom = _
  rw [inducePathsFunctor_map, Subsingleton.elim (inducePathMap pI) (chainDigraphPath n i p h)]; rfl

/-- **Proposition 4.2(1) (Simplicial Appendix A form)**: `simplicialPersistenceGroup X hX K k i p`
equals `diagramAlpha MI.rep ⟨sI⟩ ⊤ ⟨tI⟩` on `chainInterval (i + p) i p`, pushing forward to
`persistence MI hconnI`. -/
theorem simplicialPersistenceGroup_eq_diagramAlpha {ι : Type w} [LinearOrder ι]
    (X : ℕ → AbstractSimplicialComplex ι) (hX : Monotone X) (K : Type u) [Ring K] (k i p : ℕ) :
    let Xfin : Fin (i + p + 1) → AbstractSimplicialComplex ι := fun j ↦ X j.val
    let hXfin : Monotone Xfin := fun _ _ hab ↦ hX hab
    let I := chainInterval (i + p) i p
    let sI : I := ⟨⟨i, by omega⟩, ⟨le_rfl, Nat.le_add_right i p⟩⟩
    let tI : I := ⟨⟨i + p, by omega⟩, ⟨Nat.le_add_right i p, le_rfl⟩⟩
    let : Nonempty I := ⟨sI⟩; let MI := (simplicialFiltrationGModule Xfin hXfin K k).restrict I
    let hconnI := preconnected_of_uniqueSource (isAcyclic_chainDigraph_induce (i + p) i p)
      (uniqueSource_chainInterval (le_refl (i + p)))
    simplicialPersistenceGroup X hX K k i p = diagramAlpha MI.rep ⟨sI⟩ ⊤ ⟨tI⟩ ∧
      (diagramAlpha MI.rep ⟨sI⟩ ⊤ ⟨tI⟩).map (colimit.ι MI.rep ⟨tI⟩).hom =
        persistence MI hconnI := by
  intro Xfin hXfin I sI tI _ MI hconnI
  have hacycI := isAcyclic_chainDigraph_induce (i + p) i p
  have hsI := uniqueSource_chainInterval (le_refl (i + p))
  have htI := uniqueSink_chainInterval (le_refl (i + p))
  obtain ⟨pI⟩ := nonempty_path_of_uniqueSource hacycI hsI tI
  refine ⟨?_, persistence_singleSource_singleSink_eq_map_diagramAlpha MI hacycI hsI htI hconnI⟩
  symm; rw [diagramAlpha_eq_range_of_path MI pI]
  change LinearMap.range ((simplicialFiltrationGModule Xfin hXfin K k).rep.map
    ((inducePathsFunctor _ I).map pI)).hom = _
  erw [inducePathsFunctor_map, simplicialFiltrationGModule_map_path, ModuleCat.hom_ofHom,
    simplicialPersistenceGroup_def]; rfl

end StandardPersistence

/-! ### 4. Proposition 4.2(2): Multidimensional Persistence and Rank Invariant -/

section MultidimensionalPersistence

/-- The $d$-dimensional coordinate-axis grid digraph on `{0, ..., m}^d`. -/
def gridDigraph (m d : ℕ) : Digraph (Fin d → Fin (m + 1)) where
  Adj u v := ∃ c : Fin d, (u c).val + 1 = (v c).val ∧ ∀ c' ≠ c, u c' = v c'
/-- Definitional unfolding of `gridDigraph`. -/
lemma gridDigraph_def (m d : ℕ) : gridDigraph m d =
    ⟨fun u v ↦ ∃ c : Fin d, (u c).val + 1 = (v c).val ∧ ∀ c' ≠ c, u c' = v c'⟩ := by rfl
@[simp, grind =] theorem gridDigraph_adj {m d : ℕ} (u v : Fin d → Fin (m + 1)) :
    (gridDigraph m d).Adj u v ↔
      ∃ c : Fin d, (u c).val + 1 = (v c).val ∧ ∀ c' ≠ c, u c' = v c' := by rfl

private theorem gridDigraph_sum_lt_of_adj {m d : ℕ} {x y : Fin d → Fin (m + 1)}
    (hxy : (gridDigraph m d).Adj x y) : ∑ c : Fin d, (x c).val < ∑ c : Fin d, (y c).val := by
  obtain ⟨c, hinc, heq⟩ := (gridDigraph_adj x y).mp hxy
  refine Finset.sum_lt_sum (fun c' _ ↦ ?_) ⟨c, Finset.mem_univ c, by omega⟩
  by_cases hc : c' = c
  · subst hc; omega
  · rw [heq c' hc]

/-- Every coordinate-axis grid digraph `gridDigraph m d` is acyclic. -/
theorem isAcyclic_gridDigraph (m d : ℕ) : (gridDigraph m d).IsAcyclic := by
  have hsum : ∀ {u v : Fin d → Fin (m + 1)}, Relation.TransGen (gridDigraph m d).Adj u v →
      ∑ c : Fin d, (u c).val < ∑ c : Fin d, (v c).val := fun huv ↦ by
    induction huv with
    | single h => exact gridDigraph_sum_lt_of_adj h
    | tail _ h ih => exact ih.trans (gridDigraph_sum_lt_of_adj h)
  exact fun _ hv ↦ Nat.lt_irrefl _ (hsum hv)

/-- Subgraph vertex set $G_{u,v} = \{w \in \{0, \dots, m\}^d \mid u \le w \le v\}$. -/
@[expose] def gridBox {m d : ℕ} (u v : Fin d → Fin (m + 1)) : Set (Fin d → Fin (m + 1)) :=
  {w | u ≤ w ∧ w ≤ v}
@[simp, grind =] theorem mem_gridBox_iff {m d : ℕ} {u v w : Fin d → Fin (m + 1)} :
    w ∈ gridBox u v ↔ u ≤ w ∧ w ≤ v := .rfl

/-- The induced subdigraph `(gridDigraph m d).induce (gridBox u v)` is acyclic. -/
theorem isAcyclic_gridBox {m d : ℕ} (u v : Fin d → Fin (m + 1)) :
    ((gridDigraph m d).induce (gridBox u v)).IsAcyclic :=
  (isAcyclic_gridDigraph m d).induce (gridBox u v)

/-- Unique source characterization on `gridBox u v` whenever `u ≤ v`. -/
theorem uniqueSource_gridBox {m d : ℕ} {u v : Fin d → Fin (m + 1)} (huv : u ≤ v)
    (w : gridBox u v) :
    ((gridDigraph m d).induce (gridBox u v)).IsSource w ↔ w = ⟨u, ⟨le_rfl, huv⟩⟩ := by
  refine ⟨fun hw ↦ ?_, fun hEq x hx ↦ ?_⟩
  · by_contra hne
    obtain ⟨c, hc⟩ : ∃ c : Fin d, u c ≠ w.1 c := by
      by_contra h; push Not at h; exact hne (Subtype.ext (funext h).symm)
    have hlt : (u c).val < (w.1 c).val := lt_of_le_of_ne (w.2.1 c) (fun h ↦ hc (Fin.ext h))
    have hwm := (w.1 c).isLt
    let w' : Fin d → Fin (m + 1) := Function.update w.1 c ⟨(w.1 c).val - 1, by omega⟩
    refine hw ⟨w', ⟨fun c' ↦ ?_, fun c' ↦ ?_⟩⟩ (by
      rw [Digraph.induce_adj, gridDigraph_adj]
      exact ⟨c, by simp [w']; omega, fun c' hc' ↦ Function.update_of_ne hc' _ _⟩)
    · by_cases hc' : c' = c
      · subst hc'; simp [w', Fin.le_def]; omega
      · simp [w', hc', w.2.1 c']
    · by_cases hc' : c' = c
      · subst hc'; simp [w', Fin.le_def]; have := Fin.le_def.mp (w.2.2 c'); omega
      · simp [w', hc', w.2.2 c']
  · subst hEq; rw [Digraph.induce_adj, gridDigraph_adj] at hx
    obtain ⟨c, hinc, _⟩ := hx; have huc := Fin.le_def.mp (x.2.1 c)
    change (x.1 c).val + 1 = (u c).val at hinc; omega

/-- Unique sink characterization on `gridBox u v` whenever `u ≤ v`. -/
theorem uniqueSink_gridBox {m d : ℕ} {u v : Fin d → Fin (m + 1)} (huv : u ≤ v)
    (w : gridBox u v) :
    ((gridDigraph m d).induce (gridBox u v)).IsSink w ↔ w = ⟨v, ⟨huv, le_rfl⟩⟩ := by
  refine ⟨fun hw ↦ ?_, fun hEq x hx ↦ ?_⟩
  · by_contra hne
    obtain ⟨c, hc⟩ : ∃ c : Fin d, w.1 c ≠ v c := by
      by_contra h; push Not at h; exact hne (Subtype.ext (funext h))
    have hlt : (w.1 c).val < (v c).val := lt_of_le_of_ne (w.2.2 c) (fun h ↦ hc (Fin.ext h))
    have hvm := (v c).isLt
    let w' : Fin d → Fin (m + 1) := Function.update w.1 c ⟨(w.1 c).val + 1, by omega⟩
    refine hw ⟨w', ⟨fun c' ↦ ?_, fun c' ↦ ?_⟩⟩ (by
      rw [Digraph.induce_adj, gridDigraph_adj]
      exact ⟨c, by simp [w'], fun c' hc' ↦ (Function.update_of_ne hc' _ _).symm⟩)
    · by_cases hc' : c' = c
      · subst hc'; simp [w', Fin.le_def]; have := Fin.le_def.mp (w.2.1 c'); omega
      · simp [w', hc', w.2.1 c']
    · by_cases hc' : c' = c
      · subst hc'; simp [w', Fin.le_def]; omega
      · simp [w', hc', w.2.2 c']
  · subst hEq; rw [Digraph.induce_adj, gridDigraph_adj] at hx
    obtain ⟨c, hinc, _⟩ := hx; have hcv := Fin.le_def.mp (x.2.2 c)
    change (v c).val + 1 = (x.1 c).val at hinc; omega

/-- Whenever `u ≤ v` in `{0, ..., m}^d`, there exists a path from `u` to `v` in `gridDigraph m d`.
-/
theorem nonempty_path_gridDigraph_of_le {m d : ℕ} {u v : Fin d → Fin (m + 1)} (huv : u ≤ v) :
    Nonempty (Quiver.Path (⟨u⟩ : DagVertex (gridDigraph m d)) ⟨v⟩) :=
  let ⟨p⟩ := nonempty_path_of_uniqueSource (isAcyclic_gridBox u v) (uniqueSource_gridBox huv)
    ⟨v, ⟨huv, le_rfl⟩⟩
  ⟨inducePathMap p⟩

/-- Canonical morphism `M.rep.obj ⟨u⟩ ⟶ M.rep.obj ⟨v⟩` for `u ≤ v` in `gridDigraph m d`. -/
noncomputable def gridPathMap {K : Type u} [Ring K] {m d : ℕ}
    (M : CommutativeGModule.{u, 0, w} K (gridDigraph m d))
    {u v : Fin d → Fin (m + 1)} (huv : u ≤ v) : M.rep.obj ⟨u⟩ ⟶ M.rep.obj ⟨v⟩ :=
  M.rep.map (Classical.choice (nonempty_path_gridDigraph_of_le huv))
/-- Definitional unfolding of `gridPathMap`. -/
lemma gridPathMap_def {K : Type u} [Ring K] {m d : ℕ}
    (M : CommutativeGModule.{u, 0, w} K (gridDigraph m d)) {u v : Fin d → Fin (m + 1)}
    (huv : u ≤ v) : gridPathMap M huv =
      M.rep.map (Classical.choice (nonempty_path_gridDigraph_of_le huv)) := by rfl
/-- Any directed path `p : Quiver.Path ⟨u⟩ ⟨v⟩` realizes `gridPathMap M huv`. -/
theorem gridPathMap_eq {K : Type u} [Ring K] {m d : ℕ}
    (M : CommutativeGModule.{u, 0, w} K (gridDigraph m d)) {u v : Fin d → Fin (m + 1)}
    (huv : u ≤ v) (p : Quiver.Path (⟨u⟩ : DagVertex (gridDigraph m d)) ⟨v⟩) :
    gridPathMap M huv = M.rep.map p := M.comm _ p

/-- The **multidimensional rank invariant** $\rho_M(u, v) = \dim_K \mathrm{im}(M_u \to M_v)$. -/
noncomputable def multidimRankInvariant {K : Type u} [Ring K] {m d : ℕ}
    (M : CommutativeGModule.{u, 0, w} K (gridDigraph m d))
    {u v : Fin d → Fin (m + 1)} (huv : u ≤ v) : ℕ :=
  Module.finrank K (LinearMap.range (gridPathMap M huv).hom)
/-- Definitional unfolding of `multidimRankInvariant`. -/
lemma multidimRankInvariant_def {K : Type u} [Ring K] {m d : ℕ}
    (M : CommutativeGModule.{u, 0, w} K (gridDigraph m d)) {u v : Fin d → Fin (m + 1)}
    (huv : u ≤ v) : multidimRankInvariant M huv =
      Module.finrank K (LinearMap.range (gridPathMap M huv).hom) := by rfl
/-- Path evaluation of `multidimRankInvariant`. -/
theorem multidimRankInvariant_eq {K : Type u} [Ring K] {m d : ℕ}
    (M : CommutativeGModule.{u, 0, w} K (gridDigraph m d)) {u v : Fin d → Fin (m + 1)}
    (huv : u ≤ v) (p : Quiver.Path (⟨u⟩ : DagVertex (gridDigraph m d)) ⟨v⟩) :
    multidimRankInvariant M huv = Module.finrank K (LinearMap.range (M.rep.map p).hom) := by
  rw [multidimRankInvariant_def, gridPathMap_eq M huv p]

/-- **Proposition 4.2(2) (Multidimensional Persistence, module level)**: for `u ≤ v`,
`diagramAlpha Muv.rep ⟨s_uv⟩ ⊤ ⟨t_uv⟩` equals `LinearMap.range (M.rep.map p).hom` and maps via
`colimit.ι Muv.rep ⟨t_uv⟩` to `persistence Muv hconn_uv`. -/
theorem multidimPersistence_eq_diagramAlpha {K : Type u} [Ring K] {m d : ℕ}
    (M : CommutativeGModule.{u, 0, max u w} K (gridDigraph m d))
    {u v : Fin d → Fin (m + 1)} (huv : u ≤ v)
    (p : Quiver.Path (⟨u⟩ : DagVertex (gridDigraph m d)) ⟨v⟩) :
    let s_uv : gridBox u v := ⟨u, ⟨le_rfl, huv⟩⟩; let t_uv : gridBox u v := ⟨v, ⟨huv, le_rfl⟩⟩
    let : Nonempty (gridBox u v) := ⟨s_uv⟩; let Muv := M.restrict (gridBox u v)
    let hconn_uv := preconnected_of_uniqueSource (isAcyclic_gridBox u v)
      (uniqueSource_gridBox huv)
    diagramAlpha Muv.rep ⟨s_uv⟩ ⊤ ⟨t_uv⟩ = LinearMap.range (M.rep.map p).hom ∧
      (diagramAlpha Muv.rep ⟨s_uv⟩ ⊤ ⟨t_uv⟩).map (colimit.ι Muv.rep ⟨t_uv⟩).hom =
        persistence Muv hconn_uv := by
  intro s_uv t_uv _ Muv hconn_uv
  have hacyc := isAcyclic_gridBox u v
  have hs := uniqueSource_gridBox huv; have ht := uniqueSink_gridBox huv
  obtain ⟨p_uv⟩ := nonempty_path_of_uniqueSource hacyc hs t_uv
  refine ⟨?_, persistence_singleSource_singleSink_eq_map_diagramAlpha Muv hacyc hs ht hconn_uv⟩
  rw [diagramAlpha_eq_range_of_path Muv p_uv]
  change LinearMap.range (M.rep.map ((inducePathsFunctor _ (gridBox u v)).map p_uv)).hom = _
  rw [M.comm ((inducePathsFunctor _ (gridBox u v)).map p_uv) p]; rfl

/-- **Proposition 4.2(2) (Multidimensional Rank Invariant)**: over any `DivisionRing K` (and
hence `Field K`), the cardinal and finite rank invariants of `M` at `u ≤ v` equal the dimension of
`diagramAlpha Muv.rep ⟨s_uv⟩ ⊤ ⟨t_uv⟩` and of `persistence Muv hconn_uv`. -/
theorem multidimRankInvariant_eq_diagramAlpha {K : Type u} [DivisionRing K] {m d : ℕ}
    (M : CommutativeGModule.{u, 0, max u w} K (gridDigraph m d))
    {u v : Fin d → Fin (m + 1)} (huv : u ≤ v)
    (p : Quiver.Path (⟨u⟩ : DagVertex (gridDigraph m d)) ⟨v⟩) :
    let s_uv : gridBox u v := ⟨u, ⟨le_rfl, huv⟩⟩; let t_uv : gridBox u v := ⟨v, ⟨huv, le_rfl⟩⟩
    let : Nonempty (gridBox u v) := ⟨s_uv⟩
    let hconn := preconnected_of_uniqueSource (isAcyclic_gridBox u v) (uniqueSource_gridBox huv)
    Module.rank K (LinearMap.range (M.rep.map p).hom) =
        Module.rank K (diagramAlpha (M.restrict (gridBox u v)).rep ⟨s_uv⟩ ⊤ ⟨t_uv⟩) ∧
      Module.rank K (diagramAlpha (M.restrict (gridBox u v)).rep ⟨s_uv⟩ ⊤ ⟨t_uv⟩) =
        Module.rank K (persistence (M.restrict (gridBox u v)) hconn) ∧
      multidimRankInvariant M huv =
        Module.finrank K (diagramAlpha (M.restrict (gridBox u v)).rep ⟨s_uv⟩ ⊤ ⟨t_uv⟩) ∧
      Module.finrank K (diagramAlpha (M.restrict (gridBox u v)).rep ⟨s_uv⟩ ⊤ ⟨t_uv⟩) =
        Module.finrank K (persistence (M.restrict (gridBox u v)) hconn) := by
  intro s_uv t_uv _ hconn
  have ⟨hdiag, _⟩ := multidimPersistence_eq_diagramAlpha M huv p
  let e := persistenceSingleSourceSingleSinkEquiv (M.restrict (gridBox u v))
    (isAcyclic_gridBox u v) (uniqueSource_gridBox huv) (uniqueSink_gridBox huv) hconn
  refine ⟨by rw [hdiag]; rfl, e.rank_eq, ?_, e.finrank_eq⟩
  rw [multidimRankInvariant_eq M huv p, hdiag]; rfl

end MultidimensionalPersistence

/-! ### 5. Concrete Non-Vacuity Benchmarks -/

section Benchmarks

/-- The 4-vertex diamond DAG `0 → 1, 0 → 2, 1 → 3, 2 → 3` on `Fin 4`. -/
def diamondDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)
/-- Definitional unfolding of `diamondDigraph`. -/
lemma diamondDigraph_def : diamondDigraph =
    ⟨fun u v : Fin 4 ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)⟩ := by rfl
@[simp, grind =] theorem diamondDigraph_adj (u v : Fin 4) :
    diamondDigraph.Adj u v ↔ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3) := by rfl

/-- `diamondDigraph` is acyclic. -/
theorem isAcyclic_diamondDigraph : diamondDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [diamondDigraph_adj]⟩

/-- `0` is the unique source of `diamondDigraph`. -/
theorem uniqueSource_diamondDigraph (u : Fin 4) : diamondDigraph.IsSource u ↔ u = 0 := by
  simp only [Digraph.isSource_iff, diamondDigraph_adj]; fin_cases u <;> decide

/-- `3` is the unique sink of `diamondDigraph`. -/
theorem uniqueSink_diamondDigraph (u : Fin 4) : diamondDigraph.IsSink u ↔ u = 3 := by
  simp only [Digraph.isSink_iff, diamondDigraph_adj]; fin_cases u <;> decide

private theorem pathMap_id_eq {V : Type v} {D : Digraph V} (K : Type u) [Ring K] (W : Type w)
    [AddCommGroup W] [Module K W] {a b : DagVertex D} (p : Quiver.Path a b) :
    pathMapOfEdgeMaps K (fun _ : V ↦ W) (fun _ _ _ ↦ LinearMap.id) p = LinearMap.id := by
  induction p with | nil => rfl | cons _ _ ih => rw [pathMapOfEdgeMaps_cons, ih]; rfl

/-- **Non-vacuity benchmark for Proposition 4.1**: on `diamondDigraph` over `ℚ`,
`diagramAlpha M.rep ⟨0⟩ ⊤ ⟨3⟩ = ⊤`, `persistence ≠ ⊥`, and `finrank = 1`. -/
theorem diamondDigraph_singleSource_singleSink_benchmark :
    let M : CommutativeGModule.{0, 0, 0} ℚ diamondDigraph :=
      CommutativeGModule.ofEdgeMaps ℚ (fun _ : Fin 4 ↦ ℚ) (fun _ _ _ ↦ LinearMap.id)
        (fun _ _ p q ↦ by rw [pathMap_id_eq, pathMap_id_eq])
    let hconn := preconnected_of_uniqueSource isAcyclic_diamondDigraph uniqueSource_diamondDigraph
    diagramAlpha M.rep ⟨0⟩ ⊤ ⟨3⟩ = ⊤ ∧
      persistence M hconn ≠ ⊥ ∧ Module.finrank ℚ (persistence M hconn) = 1 := by
  intro M hconn
  have hp0 : Quiver.Path (⟨0⟩ : DagVertex diamondDigraph) ⟨3⟩ :=
    (Quiver.Path.nil.cons (DagVertex.homOfAdj ((diamondDigraph_adj 0 1).mpr (by decide)))).cons
      (DagVertex.homOfAdj ((diamondDigraph_adj 1 3).mpr (by decide)))
  have hdiag : diagramAlpha M.rep ⟨0⟩ ⊤ ⟨3⟩ = ⊤ := by
    rw [diagramAlpha_eq_range_of_path M hp0]; dsimp only [M]
    erw [CommutativeGModule.ofEdgeMaps_rep, repOfEdgeMaps_map, pathMap_id_eq,
      ModuleCat.hom_ofHom, LinearMap.range_id]; rfl
  let e := persistenceSingleSourceSingleSinkEquiv M isAcyclic_diamondDigraph
    uniqueSource_diamondDigraph uniqueSink_diamondDigraph hconn
  have hdim : Module.finrank ℚ (persistence M hconn) = 1 := by
    rw [← e.finrank_eq, hdiag, finrank_top]; exact Module.finrank_self ℚ
  exact ⟨hdiag, fun hbot ↦ one_ne_zero (by rw [hbot, finrank_bot] at hdim; exact hdim.symm), hdim⟩

/-- **Non-vacuity benchmark for Proposition 4.2(2)**: on the $2 \times 2$ grid (`m = 1, d = 2`) over
`ℚ`, `multidimRankInvariant` between `(0, 0)` and `(1, 1)` equals `1`. -/
theorem gridDigraph_two_two_rankInvariant_benchmark :
    let M : CommutativeGModule.{0, 0, 0} ℚ (gridDigraph 1 2) :=
      CommutativeGModule.ofEdgeMaps ℚ (fun _ : Fin 2 → Fin 2 ↦ ℚ) (fun _ _ _ ↦ LinearMap.id)
        (fun _ _ p q ↦ by rw [pathMap_id_eq, pathMap_id_eq])
    let u : Fin 2 → Fin 2 := fun _ ↦ 0; let v : Fin 2 → Fin 2 := fun _ ↦ 1
    let huv : u ≤ v := fun _ ↦ Fin.zero_le 1
    let : Nonempty (gridBox u v) := ⟨⟨u, ⟨le_rfl, huv⟩⟩⟩
    multidimRankInvariant M huv = 1 ∧
      Module.finrank ℚ (diagramAlpha (M.restrict (gridBox u v)).rep
        ⟨⟨u, ⟨le_rfl, huv⟩⟩⟩ ⊤ ⟨⟨v, ⟨huv, le_rfl⟩⟩⟩) = 1 ∧
      Module.finrank ℚ (persistence (M.restrict (gridBox u v))
        (preconnected_of_uniqueSource (isAcyclic_gridBox u v) (uniqueSource_gridBox huv))) = 1 := by
  intro M u v huv _
  obtain ⟨p⟩ := nonempty_path_gridDigraph_of_le huv
  have hrank : multidimRankInvariant M huv = 1 := by
    rw [multidimRankInvariant_eq M huv p]; dsimp only [M]
    erw [CommutativeGModule.ofEdgeMaps_rep, repOfEdgeMaps_map, pathMap_id_eq,
      ModuleCat.hom_ofHom, LinearMap.range_id, finrank_top]; exact Module.finrank_self ℚ
  have ⟨_, _, h1, h2⟩ := multidimRankInvariant_eq_diagramAlpha M huv p
  exact ⟨hrank, h1.symm.trans hrank, h2.symm.trans (h1.symm.trans hrank)⟩

end Benchmarks

end Papers.arxiv_2012_02886
