module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The Elser nuclei sum
   revisited", arXiv:2009.11527 (v9), https://arxiv.org/abs/2009.11527v9, DOI:
   https://doi.org/10.46298/dmtcs.7012. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2009_11527.Defs
public import Papers.arxiv_2009_11527.ElserSum
import Mathlib.Algebra.Ring.Parity

/-!
# Vertex Infection, Directed/Hybrid Graphs, and Variants (`arXiv:2009.11527v9`)

This module formalizes the vertex-infection counterpart of Elser's alternating-sum theorem, the
4-cycle vertex-infection example, and the directed, hybrid, source-infection, and
target-infection-counterexample variants from Darij Grinberg, *The Elser nuclei sum revisited*
(`arXiv:2009.11527v9`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_11527.IsVertexPath`, `Papers.arxiv_2009_11527.VertexInfects`,
  `Papers.arxiv_2009_11527.IsVertexPandemic`, `Papers.arxiv_2009_11527.vertexShade`,
  `Papers.arxiv_2009_11527.vertexShadeSub`: vertex-paths, vertex infection, vertex-pandemic
  subsets, vertex shades, monotonicity, and toggle invariance.
- `Papers.arxiv_2009_11527.isVertexPandemic_example2Graph_iff`,
  `Papers.arxiv_2009_11527.finsum_vertexPandemic_example2Graph`: classification and
  alternating-sum cancellation of vertex-pandemic subsets on the 4-cycle `example2Graph`.
- `Papers.arxiv_2009_11527.elser_vertexShade_not_subset_finsum`,
  `Papers.arxiv_2009_11527.elser_vertexShade_subset_finsum`,
  `Papers.arxiv_2009_11527.elser_vertexPandemic_sum`,
  `Papers.arxiv_2009_11527.elser_vertexPandemic_finsum`,
  `Papers.arxiv_2009_11527.ncard_even_vertexPandemic_eq_ncard_odd_vertexPandemic`,
  `Papers.arxiv_2009_11527.even_ncard_vertexPandemic`: vertex-shade and vertex-pandemic
  alternating sums and parity corollaries.
- `Papers.arxiv_2009_11527.HybridGraph`, `Papers.arxiv_2009_11527.HybridGraph.Walk`,
  `Papers.arxiv_2009_11527.hybridEdgeShade`,
  `Papers.arxiv_2009_11527.elser_hybridPandemic_finsum`,
  `Papers.arxiv_2009_11527.hybridSourceShade`,
  `Papers.arxiv_2009_11527.elser_hybridSourcePandemic_finsum`: mixed directed/undirected
  multigraphs (and pure `Digraph` embeddings) with endpoint-infection and source-infection
  cancellation theorems.
- `Papers.arxiv_2009_11527.targetCounterexampleGraph`,
  `Papers.arxiv_2009_11527.finsum_targetPandemic_targetCounterexampleGraph`,
  `Papers.arxiv_2009_11527.not_isShadeMap_targetShade_targetCounterexampleGraph`:
  target-infection counterexample on a 1-edge directed graph.

## Source correspondence

- `elsersum-journal.tex` (`thm.elser0-vert` and variants):
  `IsVertexPath`, `VertexInfects`, `IsVertexPandemic`, `vertexShade`, `vertexShadeSub`,
  `isVertexPandemic_example2Graph_iff`, `finsum_vertexPandemic_example2Graph`,
  `elser_vertexShade_not_subset_finsum`, `elser_vertexShade_subset_finsum`,
  `elser_vertexPandemic_sum`, `elser_vertexPandemic_finsum`,
  `ncard_even_vertexPandemic_eq_ncard_odd_vertexPandemic`, `even_ncard_vertexPandemic`,
  `HybridGraph`, `hybridEdgeShade`, `elser_hybridPandemic_finsum`, `hybridSourceShade`,
  `elser_hybridSourcePandemic_finsum`, `targetCounterexampleGraph`,
  `finsum_targetPandemic_targetCounterexampleGraph`,
  `not_isShadeMap_targetShade_targetCounterexampleGraph`.
-/

public section

namespace Papers.arxiv_2009_11527

open scoped Graph

/-! ### Vertex-paths, vertex infection, vertex-pandemicity, and vertex shades -/

section VertexInfection

variable {V E : Type*}

/-- A walk `p` from `x` to `y` in `G` is an `F`-vertex-path if `p` is a path whose internal
vertices (all vertices of `p` other than `x` and `y`) belong to `F`. -/
def IsVertexPath (G : Graph V E) (F : Set V) {x y : V} (p : G.Walk x y) : Prop :=
  p.IsPath ∧ ∀ w ∈ p.support, w ≠ x → w ≠ y → w ∈ F

theorem isVertexPath_def (G : Graph V E) (F : Set V) {x y : V} (p : G.Walk x y) :
    IsVertexPath G F p ↔ p.IsPath ∧ ∀ w ∈ p.support, w ≠ x → w ≠ y → w ∈ F := Iff.rfl

theorem isVertexPath_iff {G : Graph V E} {F : Set V} {x y : V} {p : G.Walk x y} :
    IsVertexPath G F p ↔ p.IsPath ∧ ∀ w ∈ p.support, w ≠ x → w ≠ y → w ∈ F := Iff.rfl

/-- The trivial edgeless walk at `x` is an `F`-vertex-path for every vertex set `F`. -/
theorem isVertexPath_nil (G : Graph V E) (F : Set V) (x : V) :
    IsVertexPath G F (.nil : G.Walk x x) :=
  ⟨Graph.Walk.isPath_iff_nil.mpr Graph.Walk.nil_nil, by simp⟩

/-- Any path of length at most `1` has no internal vertices and is therefore automatically an
`F`-vertex-path for every set `F`. -/
theorem isVertexPath_of_isPath_of_length_le_one {G : Graph V E} {F : Set V} {x y : V}
    {p : G.Walk x y} (hp : p.IsPath) (hlen : p.length ≤ 1) : IsVertexPath G F p := by
  refine ⟨hp, fun w hw hwx hwy ↦ ?_⟩
  cases p with
  | nil =>
    simp only [Graph.Walk.support_nil, List.mem_singleton] at hw
    exact (hwx hw).elim
  | cons e h q =>
    rw [Graph.Walk.length_cons] at hlen
    have hq0 : q.length = 0 := by omega
    cases q with
    | nil =>
      simp only [Graph.Walk.support_cons, Graph.Walk.support_nil, List.mem_cons,
        List.mem_nil_iff, or_false] at hw
      rcases hw with rfl | rfl
      · exact (hwx rfl).elim
      · exact (hwy rfl).elim
    | cons _ _ _ => simp at hq0

/-- A single-edge walk between distinct endpoints `x ≠ y` is automatically an `F`-vertex-path. -/
theorem isVertexPath_toWalk (G : Graph V E) (F : Set V) {e : E} {x y : V}
    (h : G.IsLink e x y) (hxy : x ≠ y) : IsVertexPath G F h.toWalk :=
  isVertexPath_of_isPath_of_length_le_one (h.isPath_toWalk_iff.mpr hxy)
    (by rw [h.length_toWalk])

/-- Monotonicity of `IsVertexPath` with respect to the allowed vertex set `F`. -/
theorem IsVertexPath.mono {G : Graph V E} {A B : Set V} (hAB : A ⊆ B) {x y : V}
    {p : G.Walk x y} (hp : IsVertexPath G A p) : IsVertexPath G B p :=
  ⟨hp.1, fun w hw hwx hwy ↦ hAB (hp.2 w hw hwx hwy)⟩

/-- Existence of an `F`-vertex-path from `x` to `y` is equivalent to existence of a walk whose
internal vertices lie in `F`. -/
theorem exists_isVertexPath_iff_exists_walk {G : Graph V E} {F : Set V} {x y : V} :
    (∃ p : G.Walk x y, IsVertexPath G F p) ↔
      ∃ p : G.Walk x y, ∀ w ∈ p.support, w ≠ x → w ≠ y → w ∈ F := by
  classical
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.2⟩, fun ⟨p, hp⟩ ↦
    ⟨p.bypass, p.bypass_isPath, fun w hw hwx hwy ↦
      hp w (p.support_bypass_subset_support hw) hwx hwy⟩⟩

/-- Relative to root `v`, `F` vertex-infects `w` if an `F`-vertex-path goes from `v` to `w`. -/
def VertexInfects (G : Graph V E) (v : V) (F : Set V) (w : V) : Prop :=
  ∃ p : G.Walk v w, IsVertexPath G F p

theorem vertexInfects_def (G : Graph V E) (v : V) (F : Set V) (w : V) :
    VertexInfects G v F w ↔ ∃ p : G.Walk v w, IsVertexPath G F p := Iff.rfl

theorem vertexInfects_iff {G : Graph V E} {v : V} {F : Set V} {w : V} :
    VertexInfects G v F w ↔ ∃ p : G.Walk v w, IsVertexPath G F p := Iff.rfl

/-- Every vertex set `F` vertex-infects the root `v` itself. -/
theorem vertexInfects_self (G : Graph V E) (v : V) (F : Set V) : VertexInfects G v F v :=
  ⟨.nil, isVertexPath_nil G F v⟩

/-- Every vertex set `F` vertex-infects any neighbor of the root `v`. -/
theorem vertexInfects_of_adj (G : Graph V E) (v : V) (F : Set V) {w : V} (h : G.Adj v w) :
    VertexInfects G v F w := by
  by_cases hvw : v = w
  · subst hvw; exact vertexInfects_self G v F
  · obtain ⟨e, hl⟩ := h
    exact ⟨hl.toWalk, isVertexPath_toWalk G F hl hvw⟩

/-- Monotonicity of `VertexInfects` with respect to `F`. -/
theorem VertexInfects.mono {G : Graph V E} {v : V} {A B : Set V} (hAB : A ⊆ B) {w : V}
    (h : VertexInfects G v A w) : VertexInfects G v B w := by
  rcases h with ⟨p, hp⟩; exact ⟨p, hp.mono hAB⟩

/-- Intersecting `F` with `{v}ᶜ` does not change which vertices `F` vertex-infects. -/
theorem vertexInfects_inter_compl {G : Graph V E} {v : V} {F : Set V} {w : V} :
    VertexInfects G v (F ∩ {v}ᶜ) w ↔ VertexInfects G v F w :=
  ⟨fun h ↦ h.mono Set.inter_subset_left, fun ⟨p, hp, hmem⟩ ↦
    ⟨p, hp, fun z hz hzv hzw ↦ ⟨hmem z hz hzv hzw, hzv⟩⟩⟩

/-- Intersecting `F` with `V(G) \ {v}` does not change which vertices `F` vertex-infects. -/
theorem vertexInfects_inter_vertexSet_sdiff {G : Graph V E} {v : V} {F : Set V} {w : V} :
    VertexInfects G v (F ∩ (V(G) \ {v})) w ↔ VertexInfects G v F w := by
  refine ⟨fun h ↦ h.mono Set.inter_subset_left, fun ⟨p, hp, hmem⟩ ↦ ?_⟩
  refine ⟨p, hp, fun z hz hzv hzw ↦ ⟨hmem z hz hzv hzw, ?_, hzv⟩⟩
  cases p with
  | nil => simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact (hzv hz).elim
  | cons e h q =>
    exact (Graph.Walk.cons e h q).support_subset_vertexSet_of_pos (by simp) z hz

/-- A subset `F ⊆ V(G) \ {v}` is vertex-pandemic with respect to `(G, v)` if `F` vertex-infects
every vertex `w ∈ V(G) \ {v}`. -/
def IsVertexPandemic (G : Graph V E) (v : V) (F : Set V) : Prop :=
  F ⊆ V(G) \ {v} ∧ ∀ w ∈ V(G) \ {v}, VertexInfects G v F w

theorem isVertexPandemic_def (G : Graph V E) (v : V) (F : Set V) :
    IsVertexPandemic G v F ↔ F ⊆ V(G) \ {v} ∧ ∀ w ∈ V(G) \ {v}, VertexInfects G v F w := Iff.rfl

theorem isVertexPandemic_iff {G : Graph V E} {v : V} {F : Set V} :
    IsVertexPandemic G v F ↔ F ⊆ V(G) \ {v} ∧ ∀ w ∈ V(G) \ {v}, VertexInfects G v F w := Iff.rfl

/-- The vertex shade `vertexShade G v F` is the set of vertices in `V(G) \ {v}` that are
vertex-infected by `F`. -/
def vertexShade (G : Graph V E) (v : V) (F : Set V) : Set V :=
  {w ∈ V(G) \ {v} | VertexInfects G v F w}

theorem vertexShade_def (G : Graph V E) (v : V) (F : Set V) :
    vertexShade G v F = {w ∈ V(G) \ {v} | VertexInfects G v F w} := by rfl

theorem mem_vertexShade_iff {G : Graph V E} {v : V} {F : Set V} {w : V} :
    w ∈ vertexShade G v F ↔ w ∈ V(G) \ {v} ∧ VertexInfects G v F w := Iff.rfl

/-- Every vertex in `vertexShade G v F` belongs to `V(G) \ {v}`. -/
theorem vertexShade_subset_vertexSet_sdiff (G : Graph V E) (v : V) (F : Set V) :
    vertexShade G v F ⊆ V(G) \ {v} := fun _ h ↦ h.1

/-- Vertex-pandemicity of `F` is equivalent to `F ⊆ V(G) \ {v}` and
`V(G) \ {v} ⊆ vertexShade G v F`. -/
theorem isVertexPandemic_iff_subset_vertexShade {G : Graph V E} {v : V} {F : Set V} :
    IsVertexPandemic G v F ↔ F ⊆ V(G) \ {v} ∧ V(G) \ {v} ⊆ vertexShade G v F := by
  simp only [isVertexPandemic_iff, Set.subset_def, mem_vertexShade_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun w hw ↦ ⟨hw, h2 w hw⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun w hw ↦ (h2 w hw).2⟩⟩

/-- Subtype-carrier vertex shade operator on `Set ↥(V(G) \ {v})`. -/
def vertexShadeSub (G : Graph V E) (v : V) (F : Set ↥(V(G) \ {v})) : Set ↥(V(G) \ {v}) :=
  {w : ↥(V(G) \ {v}) | VertexInfects G v (Subtype.val '' F) w.1}

theorem vertexShadeSub_def (G : Graph V E) (v : V) (F : Set ↥(V(G) \ {v})) :
    vertexShadeSub G v F = {w : ↥(V(G) \ {v}) | VertexInfects G v (Subtype.val '' F) w.1} := by
  rfl

@[simp, grind =] theorem mem_vertexShadeSub_iff {G : Graph V E} {v : V}
    {F : Set ↥(V(G) \ {v})} {w : ↥(V(G) \ {v})} :
    w ∈ vertexShadeSub G v F ↔ VertexInfects G v (Subtype.val '' F) w.1 := Iff.rfl

/-- Pushing `vertexShadeSub G v F` forward along `Subtype.val` recovers `vertexShade G v`. -/
theorem image_val_vertexShadeSub (G : Graph V E) (v : V) (F : Set ↥(V(G) \ {v})) :
    Subtype.val '' vertexShadeSub G v F = vertexShade G v (Subtype.val '' F) := by
  ext w
  exact ⟨fun ⟨⟨w, hw⟩, h, hEq⟩ ↦ hEq ▸ mem_vertexShade_iff.mpr ⟨hw, h⟩,
    fun h ↦ let ⟨hw, hinf⟩ := mem_vertexShade_iff.mp h; ⟨⟨w, hw⟩, hinf, rfl⟩⟩

/-- Monotonicity of `vertexShade` with respect to set inclusion. -/
theorem vertexShade_mono {G : Graph V E} {v : V} {A B : Set V} (hAB : A ⊆ B) :
    vertexShade G v A ⊆ vertexShade G v B :=
  fun _ hw ↦ mem_vertexShade_iff.mpr
    ⟨(mem_vertexShade_iff.mp hw).1, (mem_vertexShade_iff.mp hw).2.mono hAB⟩

/-- Monotonicity of `vertexShadeSub` with respect to set inclusion. -/
theorem vertexShadeSub_mono {G : Graph V E} {v : V} {A B : Set ↥(V(G) \ {v})} (hAB : A ⊆ B) :
    vertexShadeSub G v A ⊆ vertexShadeSub G v B :=
  fun _ hw ↦ mem_vertexShadeSub_iff.mpr
    ((mem_vertexShadeSub_iff.mp hw).mono (Set.image_mono hAB))

private lemma walk_isVertexPath_of_notMem_vertexShade {G : Graph V E} {v : V} {F : Set V}
    {u : V} (hu : u ∉ vertexShade G v F) {w : V} (p : G.Walk v w)
    (hp : IsVertexPath G (F ∪ {u}) p) : IsVertexPath G F p := by
  classical
  refine ⟨hp.1, fun z hz hzv hzw ↦ ?_⟩
  rcases hp.2 z hz hzv hzw with hzF | rfl
  · exact hzF
  · exfalso
    have huV : z ∈ V(G) := by
      cases p with
      | nil => simp only [Graph.Walk.support_nil, List.mem_singleton] at hz; exact (hzv hz).elim
      | cons e h q =>
        exact (Graph.Walk.cons e h q).support_subset_vertexSet_of_pos (by simp) z hz
    have hq_isPath : (p.takeUntil z hz).IsPath := hp.1.takeUntil hz
    have hwnot : w ∉ (p.takeUntil z hz).support := by
      have hnodup : ((p.takeUntil z hz).support ++ (p.dropUntil z hz).support.tail).Nodup := by
        rw [← Graph.Walk.support_append, p.takeUntil_append_dropUntil hz]
        exact hp.1.support_nodup
      have hw_tail : w ∈ (p.dropUntil z hz).support.tail := by
        have hw_supp : w ∈ (p.dropUntil z hz).support := (p.dropUntil z hz).end_mem_support
        exact ((p.dropUntil z hz).mem_support_iff.mp hw_supp).resolve_left hzw.symm
      exact fun hw_take ↦ (List.nodup_append.mp hnodup).2.2 w hw_take w hw_tail rfl
    have hq_mem : ∀ a ∈ (p.takeUntil z hz).support, a ≠ v → a ≠ z → a ∈ F := by
      intro a ha hav haz
      have hap : a ∈ p.support := p.support_takeUntil_subset_support hz ha
      have haw : a ≠ w := fun heq ↦ hwnot (heq ▸ ha)
      exact (hp.2 a hap hav haw).resolve_right haz
    exact hu (mem_vertexShade_iff.mpr ⟨⟨huV, hzv⟩, p.takeUntil z hz, hq_isPath, hq_mem⟩)

/-- Adding an uninfected vertex `u ∉ vertexShade G v F` leaves `vertexShade G v` unchanged. -/
theorem vertexShade_union_singleton_of_notMem {G : Graph V E} {v : V} {F : Set V} {u : V}
    (hu : u ∉ vertexShade G v F) : vertexShade G v (F ∪ {u}) = vertexShade G v F := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (vertexShade_mono Set.subset_union_left)
  rcases mem_vertexShade_iff.mp hw with ⟨hwV, p, hp⟩
  exact mem_vertexShade_iff.mpr
    ⟨hwV, p, walk_isVertexPath_of_notMem_vertexShade hu p hp⟩

/-- Removing an uninfected vertex `u ∉ vertexShade G v F` leaves `vertexShade G v` unchanged. -/
theorem vertexShade_sdiff_singleton_of_notMem {G : Graph V E} {v : V} {F : Set V} {u : V}
    (hu : u ∉ vertexShade G v F) : vertexShade G v (F \ {u}) = vertexShade G v F := by
  have hu' : u ∉ vertexShade G v (F \ {u}) := fun h ↦ hu (vertexShade_mono Set.sdiff_subset h)
  rw [← vertexShade_union_singleton_of_notMem hu', Set.sdiff_union_self,
    vertexShade_union_singleton_of_notMem hu]

/-- Adding an uninfected vertex `u ∉ vertexShadeSub G v F` leaves `vertexShadeSub G v`
unchanged. -/
theorem vertexShadeSub_union_singleton_of_notMem {G : Graph V E} {v : V}
    {F : Set ↥(V(G) \ {v})} {u : ↥(V(G) \ {v})} (hu : u ∉ vertexShadeSub G v F) :
    vertexShadeSub G v (F ∪ {u}) = vertexShadeSub G v F := by
  have hu' : u.1 ∉ vertexShade G v (Subtype.val '' F) :=
    fun h ↦ hu (mem_vertexShadeSub_iff.mpr (mem_vertexShade_iff.mp h).2)
  ext w
  simp only [mem_vertexShadeSub_iff, Set.image_union, Set.image_singleton]
  have hw := congrArg (fun S : Set V ↦ w.1 ∈ S) (vertexShade_union_singleton_of_notMem hu')
  simpa [mem_vertexShade_iff, w.2] using hw

/-- Removing an uninfected vertex `u ∉ vertexShadeSub G v F` leaves `vertexShadeSub G v`
unchanged. -/
theorem vertexShadeSub_sdiff_singleton_of_notMem {G : Graph V E} {v : V}
    {F : Set ↥(V(G) \ {v})} {u : ↥(V(G) \ {v})} (hu : u ∉ vertexShadeSub G v F) :
    vertexShadeSub G v (F \ {u}) = vertexShadeSub G v F := by
  have hu' : u.1 ∉ vertexShade G v (Subtype.val '' F) :=
    fun h ↦ hu (mem_vertexShadeSub_iff.mpr (mem_vertexShade_iff.mp h).2)
  ext w
  simp only [mem_vertexShadeSub_iff, Set.image_sdiff Subtype.val_injective, Set.image_singleton]
  have hw := congrArg (fun S : Set V ↦ w.1 ∈ S) (vertexShade_sdiff_singleton_of_notMem hu')
  simpa [mem_vertexShade_iff, w.2] using hw

/-- `vertexShade G v` is an abstract shade map on `V`. -/
theorem isShadeMap_vertexShade (G : Graph V E) (v : V) : IsShadeMap (vertexShade G v) :=
  isShadeMap_iff.mpr ⟨fun _ _ hu ↦ vertexShade_union_singleton_of_notMem hu,
    fun _ _ hu ↦ vertexShade_sdiff_singleton_of_notMem hu⟩

/-- `vertexShadeSub G v` is an abstract shade map on `↥(V(G) \ {v})`. -/
theorem isShadeMap_vertexShadeSub (G : Graph V E) (v : V) : IsShadeMap (vertexShadeSub G v) :=
  isShadeMap_iff.mpr ⟨fun _ _ hu ↦ vertexShadeSub_union_singleton_of_notMem hu,
    fun _ _ hu ↦ vertexShadeSub_sdiff_singleton_of_notMem hu⟩

/-- `vertexShade G v` is inclusion-preserving. -/
theorem isInclusionPreserving_vertexShade (G : Graph V E) (v : V) :
    IsInclusionPreserving (vertexShade G v) :=
  (isInclusionPreserving_def _).mpr fun _ _ hAB ↦ vertexShade_mono hAB

/-- `vertexShadeSub G v` is inclusion-preserving. -/
theorem isInclusionPreserving_vertexShadeSub (G : Graph V E) (v : V) :
    IsInclusionPreserving (vertexShadeSub G v) :=
  (isInclusionPreserving_def _).mpr fun _ _ hAB ↦ vertexShadeSub_mono hAB

end VertexInfection

/-! ### Vertex-shade alternating-sum cancellation and parity corollaries -/

section VertexShadeTheorems

variable {V E : Type*} {Γ : Graph V E} {v : V}

/-- `toFinset` form of non-subset vertex-shade cancellation (`G ⊈ vertexShade Γ v F`). -/
theorem elser_vertexShade_not_subset_sum (hfin : (V(Γ) \ {v}).Finite) {G : Set V}
    (hG : G ⊆ V(Γ) \ {v})
    (h𝒜 : {F : Set V | F ⊆ V(Γ) \ {v} ∧ ¬ G ⊆ vertexShade Γ v F}.Finite :=
      hfin.powerset.subset fun _ h ↦ h.1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 :=
  sum_toFinset_not_subset_shade_eq_zero hfin hG
    (fun _ _ _ _ hu ↦ ⟨vertexShade_union_singleton_of_notMem hu,
      vertexShade_sdiff_singleton_of_notMem hu⟩) h𝒜

/-- Alternating `finsum` over `F ⊆ V(Γ) \ {v}` whose vertex shade does not contain
`G ⊆ V(Γ) \ {v}` vanishes. -/
theorem elser_vertexShade_not_subset_finsum [Finite ↥(V(Γ) \ {v})] {G : Set V}
    (hG : G ⊆ V(Γ) \ {v}) :
    ∑ᶠ F ∈ {F : Set V | F ⊆ V(Γ) \ {v} ∧ ¬ G ⊆ vertexShade Γ v F}, (-1 : ℤ) ^ F.ncard = 0 :=
  finsum_not_subset_shade_eq_zero (Set.toFinite (V(Γ) \ {v})) hG fun _ _ _ _ hu ↦
    ⟨vertexShade_union_singleton_of_notMem hu, vertexShade_sdiff_singleton_of_notMem hu⟩

/-- `toFinset` form of subset vertex-shade cancellation (`G ⊆ vertexShade Γ v F`) when
`V(Γ) \ {v} ≠ ∅`. -/
theorem elser_vertexShade_subset_sum (hfin : (V(Γ) \ {v}).Finite) (hne : (V(Γ) \ {v}).Nonempty)
    {G : Set V} (hG : G ⊆ V(Γ) \ {v})
    (h𝒜 : {F : Set V | F ⊆ V(Γ) \ {v} ∧ G ⊆ vertexShade Γ v F}.Finite :=
      hfin.powerset.subset fun _ h ↦ h.1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 :=
  sum_toFinset_subset_shade_eq_zero hfin hne hG
    (fun _ _ _ _ hu ↦ ⟨vertexShade_union_singleton_of_notMem hu,
      vertexShade_sdiff_singleton_of_notMem hu⟩) h𝒜

/-- When `V(Γ) \ {v}` is finite and nonempty, the alternating `finsum` over `F ⊆ V(Γ) \ {v}`
satisfying `G ⊆ vertexShade Γ v F` vanishes. -/
theorem elser_vertexShade_subset_finsum [Finite ↥(V(Γ) \ {v})] (hne : (V(Γ) \ {v}).Nonempty)
    {G : Set V} (hG : G ⊆ V(Γ) \ {v}) :
    ∑ᶠ F ∈ {F : Set V | F ⊆ V(Γ) \ {v} ∧ G ⊆ vertexShade Γ v F}, (-1 : ℤ) ^ F.ncard = 0 :=
  finsum_subset_shade_eq_zero (Set.toFinite (V(Γ) \ {v})) hne hG fun _ _ _ _ hu ↦
    ⟨vertexShade_union_singleton_of_notMem hu, vertexShade_sdiff_singleton_of_notMem hu⟩

/-- `toFinset` form of the vertex-pandemic alternating-sum theorem. -/
theorem elser_vertexPandemic_sum (hfin : (V(Γ) \ {v}).Finite) (hne : (V(Γ) \ {v}).Nonempty)
    (h𝒜 : {F : Set V | IsVertexPandemic Γ v F}.Finite :=
      hfin.powerset.subset fun _ h ↦ (isVertexPandemic_iff.mp h).1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set V | IsVertexPandemic Γ v F} =
      {F : Set V | F ⊆ V(Γ) \ {v} ∧ V(Γ) \ {v} ⊆ vertexShade Γ v F} := by
    ext F; exact isVertexPandemic_iff_subset_vertexShade
  have h𝒜' : {F : Set V | F ⊆ V(Γ) \ {v} ∧ V(Γ) \ {v} ⊆ vertexShade Γ v F}.Finite :=
    hEq ▸ h𝒜
  have hto : h𝒜.toFinset = h𝒜'.toFinset := by
    ext F; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact isVertexPandemic_iff_subset_vertexShade
  rw [hto]
  exact elser_vertexShade_subset_sum hfin hne Set.Subset.rfl h𝒜'

/-- For any multigraph `Γ` with `V(Γ) \ {v}` finite and nonempty,
`∑_{F vertex-pandemic} (-1)^{|F|} = 0`. -/
theorem elser_vertexPandemic_finsum [Finite ↥(V(Γ) \ {v})] (hne : (V(Γ) \ {v}).Nonempty) :
    ∑ᶠ F ∈ {F : Set V | IsVertexPandemic Γ v F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set V | IsVertexPandemic Γ v F} =
      {F : Set V | F ⊆ V(Γ) \ {v} ∧ V(Γ) \ {v} ⊆ vertexShade Γ v F} := by
    ext F; exact isVertexPandemic_iff_subset_vertexShade
  rw [hEq]
  exact elser_vertexShade_subset_finsum hne Set.Subset.rfl

private lemma finsum_neg_one_pow_ncard_eq_even_sub_odd' {α : Type*} {𝒮 : Set (Set α)}
    (h𝒮 : 𝒮.Finite) :
    ∑ᶠ F ∈ 𝒮, (-1 : ℤ) ^ F.ncard =
      ({F ∈ 𝒮 | Even F.ncard}.ncard : ℤ) - ({F ∈ 𝒮 | Odd F.ncard}.ncard : ℤ) := by
  classical
  have hE : {F ∈ 𝒮 | Even F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hO : {F ∈ 𝒮 | Odd F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hdisj : Disjoint hE.toFinset hO.toFinset := by
    rw [Finset.disjoint_left]
    intro F h₁ h₂
    exact (Nat.not_odd_iff_even.mpr (hE.mem_toFinset.mp h₁).2) (hO.mem_toFinset.mp h₂).2
  have hunion : hE.toFinset ∪ hO.toFinset = h𝒮.toFinset := by
    ext F; simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hF ↦ (Nat.even_or_odd F.ncard).imp (fun he ↦ ⟨hF, he⟩) (fun ho ↦ ⟨hF, ho⟩)⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ h𝒮, ← hunion, Finset.sum_union hdisj]
  have hsumE : ∑ F ∈ hE.toFinset, (-1 : ℤ) ^ F.ncard = ({F ∈ 𝒮 | Even F.ncard}.ncard : ℤ) := by
    have hcongr : ∑ F ∈ hE.toFinset, (-1 : ℤ) ^ F.ncard = ∑ _ ∈ hE.toFinset, (1 : ℤ) :=
      Finset.sum_congr rfl fun F hF ↦ (hE.mem_toFinset.mp hF).2.neg_one_pow
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hE]
  have hsumO : ∑ F ∈ hO.toFinset, (-1 : ℤ) ^ F.ncard = -({F ∈ 𝒮 | Odd F.ncard}.ncard : ℤ) := by
    have hcongr : ∑ F ∈ hO.toFinset, (-1 : ℤ) ^ F.ncard = ∑ _ ∈ hO.toFinset, (-1 : ℤ) :=
      Finset.sum_congr rfl fun F hF ↦ (hO.mem_toFinset.mp hF).2.neg_one_pow
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one, Set.ncard_eq_toFinset_card _ hO]
  rw [hsumE, hsumO, sub_eq_add_neg]

/-- When `V(Γ) \ {v}` is finite and nonempty, there are equally many even-sized and odd-sized
vertex-pandemic subsets of `V(Γ) \ {v}`. -/
theorem ncard_even_vertexPandemic_eq_ncard_odd_vertexPandemic [Finite ↥(V(Γ) \ {v})]
    (hne : (V(Γ) \ {v}).Nonempty) :
    {F : Set V | IsVertexPandemic Γ v F ∧ Even F.ncard}.ncard =
      {F : Set V | IsVertexPandemic Γ v F ∧ Odd F.ncard}.ncard := by
  have h𝒮 : {F : Set V | IsVertexPandemic Γ v F}.Finite :=
    (Set.toFinite (V(Γ) \ {v})).powerset.subset fun _ h ↦ (isVertexPandemic_iff.mp h).1
  have hzero := elser_vertexPandemic_finsum (v := v) hne
  rw [finsum_neg_one_pow_ncard_eq_even_sub_odd' h𝒮, sub_eq_zero] at hzero
  exact Int.ofNat.inj hzero

private lemma even_ncard_of_even_eq_odd {α : Type*} {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Finite)
    (heq : {F ∈ 𝒮 | Even F.ncard}.ncard = {F ∈ 𝒮 | Odd F.ncard}.ncard) : Even 𝒮.ncard := by
  have hE_fin : {F ∈ 𝒮 | Even F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hO_fin : {F ∈ 𝒮 | Odd F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hdisj : Disjoint {F ∈ 𝒮 | Even F.ncard} {F ∈ 𝒮 | Odd F.ncard} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (Nat.not_odd_iff_even.mpr h₁.2) h₂.2
  have hunion : {F ∈ 𝒮 | Even F.ncard} ∪ {F ∈ 𝒮 | Odd F.ncard} = 𝒮 := by
    ext F; simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hF ↦ (Nat.even_or_odd F.ncard).imp (fun he ↦ ⟨hF, he⟩) (fun ho ↦ ⟨hF, ho⟩)⟩
  rw [← hunion, Set.ncard_union_eq hdisj hE_fin hO_fin, heq]
  exact ⟨_, rfl⟩

/-- When `V(Γ) \ {v}` is finite and nonempty, the total number of vertex-pandemic subsets of
`V(Γ) \ {v}` is even. -/
theorem even_ncard_vertexPandemic [Finite ↥(V(Γ) \ {v})] (hne : (V(Γ) \ {v}).Nonempty) :
    Even {F : Set V | IsVertexPandemic Γ v F}.ncard :=
  even_ncard_of_even_eq_odd
    ((Set.toFinite (V(Γ) \ {v})).powerset.subset fun _ h ↦ (isVertexPandemic_iff.mp h).1)
    (ncard_even_vertexPandemic_eq_ncard_odd_vertexPandemic hne)

end VertexShadeTheorems

/-! ### Vertex-infection worked example on the 4-cycle `example2Graph` -/

section VertexExample2

private lemma ex2_vertexInfects_q_imp {F : Set Ex2Vert}
    (hq : VertexInfects example2Graph .v F .q) : Ex2Vert.p ∈ F ∨ Ex2Vert.w ∈ F := by
  rcases vertexInfects_iff.mp hq with ⟨p, hp⟩
  cases p with
  | cons e h q =>
    rename_i y
    have hlink : s(Ex2Vert.v, y) = ex2Ends e := example2Graph_isLink.mp h
    have hyF : y ≠ Ex2Vert.v → y ≠ Ex2Vert.q → y ∈ F :=
      hp.2 y (by simp [Graph.Walk.support_cons, q.start_mem_support])
    cases e <;> cases y <;> simp [ex2Ends_def] at hlink
    · exact Or.inl (hyF (by decide) (by decide))
    · exact Or.inr (hyF (by decide) (by decide))

/-- The vertex-pandemic subsets of `V(example2Graph) \ {v}` are precisely `{p}`, `{w}`,
`{p, q}`, `{p, w}`, `{q, w}`, and `{p, q, w}`. -/
theorem isVertexPandemic_example2Graph_iff {F : Set Ex2Vert} :
    IsVertexPandemic example2Graph .v F ↔
      F = {.p} ∨ F = {.w} ∨ F = {.p, .q} ∨ F = {.p, .w} ∨ F = {.q, .w} ∨
        F = {.p, .q, .w} := by
  have h1 : example2Graph.IsLink .e1 .v .p := by simp [ex2Ends_def]
  have h2 : example2Graph.IsLink .e2 .p .q := by simp [ex2Ends_def]
  have h3 : example2Graph.IsLink .e3 .w .q := by simp [ex2Ends_def]
  have h4 : example2Graph.IsLink .e4 .v .w := by simp [ex2Ends_def]
  have hp_p : IsVertexPandemic example2Graph .v {.p} := by
    refine isVertexPandemic_iff.mpr ⟨by rintro _ rfl; simp, ?_⟩
    rintro (_ | _ | _ | _) hw
    · simp at hw
    · exact vertexInfects_of_adj example2Graph .v {.p} h1.adj
    · refine vertexInfects_iff.mpr ⟨.cons .e1 h1 h2.toWalk, ?_⟩
      refine ⟨by simp [h2.support_toWalk], fun z hz hzv hzq ↦ ?_⟩
      rw [Graph.Walk.support_cons, h2.support_toWalk] at hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> simp_all
    · exact vertexInfects_of_adj example2Graph .v {.p} h4.adj
  have hp_w : IsVertexPandemic example2Graph .v {.w} := by
    refine isVertexPandemic_iff.mpr ⟨by rintro _ rfl; simp, ?_⟩
    rintro (_ | _ | _ | _) hw
    · simp at hw
    · exact vertexInfects_of_adj example2Graph .v {.w} h1.adj
    · refine vertexInfects_iff.mpr ⟨.cons .e4 h4 h3.toWalk, ?_⟩
      refine ⟨by simp [h3.support_toWalk], fun z hz hzv hzq ↦ ?_⟩
      rw [Graph.Walk.support_cons, h3.support_toWalk] at hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> simp_all
    · exact vertexInfects_of_adj example2Graph .v {.w} h4.adj
  have hmono : ∀ {A B : Set Ex2Vert}, A ⊆ B → B ⊆ V(example2Graph) \ {.v} →
      IsVertexPandemic example2Graph .v A → IsVertexPandemic example2Graph .v B :=
    fun hAB hBV hA ↦ isVertexPandemic_iff.mpr
      ⟨hBV, fun x hx ↦ ((isVertexPandemic_iff.mp hA).2 x hx).mono hAB⟩
  constructor
  · intro hpan
    obtain ⟨hFV, hinf⟩ := isVertexPandemic_iff.mp hpan
    have hvF : Ex2Vert.v ∉ F := fun hv ↦ by simpa using hFV hv
    have hq_mem : Ex2Vert.p ∈ F ∨ Ex2Vert.w ∈ F :=
      ex2_vertexInfects_q_imp (hinf .q (by simp))
    by_cases hpF : Ex2Vert.p ∈ F <;> by_cases hqF : Ex2Vert.q ∈ F <;>
      by_cases hwF : Ex2Vert.w ∈ F
    · right; right; right; right; right; ext x; cases x <;> simp [hvF, hpF, hqF, hwF]
    · right; right; left; ext x; cases x <;> simp [hvF, hpF, hqF, hwF]
    · right; right; right; left; ext x; cases x <;> simp [hvF, hpF, hqF, hwF]
    · left; ext x; cases x <;> simp [hvF, hpF, hqF, hwF]
    · right; right; right; right; left; ext x; cases x <;> simp [hvF, hpF, hqF, hwF]
    · exfalso; simp [hpF, hwF] at hq_mem
    · right; left; ext x; cases x <;> simp [hvF, hpF, hqF, hwF]
    · exfalso; simp [hpF, hwF] at hq_mem
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hp_p
    · exact hp_w
    · exact hmono (by rintro _ rfl; simp) (by rintro x (rfl | rfl) <;> simp) hp_p
    · exact hmono (by rintro _ rfl; simp) (by rintro x (rfl | rfl) <;> simp) hp_p
    · exact hmono (by rintro _ rfl; simp) (by rintro x (rfl | rfl) <;> simp) hp_w
    · exact hmono (by rintro _ rfl; simp) (by rintro x (rfl | rfl | rfl) <;> simp) hp_p

/-- Alternating sum over vertex-pandemic subsets of `example2Graph` equals `0`. -/
theorem finsum_vertexPandemic_example2Graph :
    ∑ᶠ F ∈ {F : Set Ex2Vert | IsVertexPandemic example2Graph .v F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have instFin : Finite ↥(V(example2Graph) \ {.v}) := Set.toFinite _
  exact elser_vertexPandemic_finsum ⟨.p, by simp⟩

end VertexExample2

/-! ### Hybrid and directed multigraphs, source infection, and target counterexample -/

section HybridAndDirected

/-- A hybrid (mixed) multigraph on vertex carrier `V` and edge carrier `E`, where each edge
`e ∈ edgeSet` has a source `src e ∈ vertexSet`, a target `dst e ∈ vertexSet`, and membership
`e ∈ directedEdges` recording directedness. Purely directed multigraphs have
`∀ e ∈ edgeSet, e ∈ directedEdges`; undirected multigraphs have
`∀ e ∈ edgeSet, e ∉ directedEdges`. -/
@[ext] structure HybridGraph (V E : Type*) where
  /-- The underlying vertex set. -/
  vertexSet : Set V
  /-- The underlying edge set. -/
  edgeSet : Set E
  /-- Source endpoint of each edge (and one of the two endpoints when undirected). -/
  src : E → V
  /-- Target endpoint of each edge (and the other endpoint when undirected). -/
  dst : E → V
  /-- Subset of edges directed from `src` to `dst`. -/
  directedEdges : Set E
  /-- Every edge in `edgeSet` has its source in `vertexSet`. -/
  src_mem_of_mem : ∀ ⦃e : E⦄, e ∈ edgeSet → src e ∈ vertexSet
  /-- Every edge in `edgeSet` has its target in `vertexSet`. -/
  dst_mem_of_mem : ∀ ⦃e : E⦄, e ∈ edgeSet → dst e ∈ vertexSet

namespace HybridGraph

variable {V E : Type*}

/-- Predicate recording whether edge `e` is directed from `src e` to `dst e` in `H`. -/
@[expose] def isDirected (H : HybridGraph V E) (e : E) : Prop := e ∈ H.directedEdges

/-- Vertex `w` is an endpoint of edge `e` in `H` (`w = H.src e` or `w = H.dst e`, with
`e ∈ H.edgeSet`). -/
def HasEndpoint (H : HybridGraph V E) (e : E) (w : V) : Prop :=
  e ∈ H.edgeSet ∧ (w = H.src e ∨ w = H.dst e)

theorem hasEndpoint_iff {H : HybridGraph V E} {e : E} {w : V} :
    H.HasEndpoint e w ↔ e ∈ H.edgeSet ∧ (w = H.src e ∨ w = H.dst e) := Iff.rfl

/-- Every endpoint of an edge in `H` belongs to `H.edgeSet` (and `H.vertexSet`). -/
theorem HasEndpoint.edge_mem {H : HybridGraph V E} {e : E} {w : V} (h : H.HasEndpoint e w) :
    e ∈ H.edgeSet := h.1

/-- Edge `e` admits a valid traversal step from `x` to `y` in `H`. Directed edges can only be
traversed from `src e` to `dst e`; undirected edges can be traversed in either direction. -/
def Step (H : HybridGraph V E) (e : E) (x y : V) : Prop :=
  e ∈ H.edgeSet ∧ ((x = H.src e ∧ y = H.dst e) ∨ (¬ H.isDirected e ∧ x = H.dst e ∧ y = H.src e))

theorem step_iff {H : HybridGraph V E} {e : E} {x y : V} :
    H.Step e x y ↔ e ∈ H.edgeSet ∧
      ((x = H.src e ∧ y = H.dst e) ∨ (¬ H.isDirected e ∧ x = H.dst e ∧ y = H.src e)) := Iff.rfl

/-- Every step along `e` from `x` to `y` satisfies `H.HasEndpoint e x`. -/
theorem Step.hasEndpoint_left {H : HybridGraph V E} {e : E} {x y : V} (h : H.Step e x y) :
    H.HasEndpoint e x :=
  ⟨h.1, h.2.elim (fun hxy ↦ Or.inl hxy.1) (fun hxy ↦ Or.inr hxy.2.1)⟩

/-- Vertex `w` serves as a source of edge `e` in `H`: for directed `e`, `w = H.src e`; for
undirected `e`, either endpoint qualifies. -/
def HasSource (H : HybridGraph V E) (e : E) (w : V) : Prop :=
  e ∈ H.edgeSet ∧ (w = H.src e ∨ (¬ H.isDirected e ∧ w = H.dst e))

theorem hasSource_iff {H : HybridGraph V E} {e : E} {w : V} :
    H.HasSource e w ↔ e ∈ H.edgeSet ∧ (w = H.src e ∨ (¬ H.isDirected e ∧ w = H.dst e)) := Iff.rfl

/-- Every source witness belongs to `H.edgeSet`. -/
theorem HasSource.edge_mem {H : HybridGraph V E} {e : E} {w : V} (h : H.HasSource e w) :
    e ∈ H.edgeSet := h.1

/-- Every step along `e` from `x` to `y` starts at a source witness `x` of `e`. -/
theorem Step.hasSource {H : HybridGraph V E} {e : E} {x y : V} (h : H.Step e x y) :
    H.HasSource e x :=
  ⟨h.1, h.2.elim (fun hxy ↦ Or.inl hxy.1) (fun hxy ↦ Or.inr ⟨hxy.1, hxy.2.1⟩)⟩

/-- Vertex `w` serves as a target of edge `e` in `H`: for directed `e`, `w = H.dst e`; for
undirected `e`, either endpoint qualifies. -/
def HasTarget (H : HybridGraph V E) (e : E) (w : V) : Prop :=
  e ∈ H.edgeSet ∧ (w = H.dst e ∨ (¬ H.isDirected e ∧ w = H.src e))

theorem hasTarget_iff {H : HybridGraph V E} {e : E} {w : V} :
    H.HasTarget e w ↔ e ∈ H.edgeSet ∧ (w = H.dst e ∨ (¬ H.isDirected e ∧ w = H.src e)) := Iff.rfl

/-- Every target witness belongs to `H.edgeSet`. -/
theorem HasTarget.edge_mem {H : HybridGraph V E} {e : E} {w : V} (h : H.HasTarget e w) :
    e ∈ H.edgeSet := h.1

/-- Predicate recording that every edge of `H` is directed. -/
def IsPureDirected (H : HybridGraph V E) : Prop := ∀ e ∈ H.edgeSet, H.isDirected e

theorem isPureDirected_iff {H : HybridGraph V E} :
    H.IsPureDirected ↔ ∀ e ∈ H.edgeSet, H.isDirected e := Iff.rfl

/-- Predicate recording that every edge of `H` is undirected. -/
def IsUndirected (H : HybridGraph V E) : Prop := ∀ e ∈ H.edgeSet, ¬ H.isDirected e

theorem isUndirected_iff {H : HybridGraph V E} :
    H.IsUndirected ↔ ∀ e ∈ H.edgeSet, ¬ H.isDirected e := Iff.rfl

/-- Canonical embedding of a Mathlib `Digraph V` as a purely directed `HybridGraph V (V × V)`. -/
def ofDigraph (D : Digraph V) : HybridGraph V (V × V) where
  vertexSet := Set.univ
  edgeSet := {e : V × V | D.Adj e.1 e.2}
  src := Prod.fst
  dst := Prod.snd
  directedEdges := Set.univ
  src_mem_of_mem _ _ := trivial
  dst_mem_of_mem _ _ := trivial

@[simp, grind =] theorem vertexSet_ofDigraph (D : Digraph V) :
    (ofDigraph D).vertexSet = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_ofDigraph (D : Digraph V) :
    (ofDigraph D).edgeSet = {e : V × V | D.Adj e.1 e.2} := by rfl
@[simp, grind =] theorem src_ofDigraph (D : Digraph V) (e : V × V) :
    (ofDigraph D).src e = e.1 := by rfl
@[simp, grind =] theorem dst_ofDigraph (D : Digraph V) (e : V × V) :
    (ofDigraph D).dst e = e.2 := by rfl
@[simp, grind =] theorem directedEdges_ofDigraph (D : Digraph V) :
    (ofDigraph D).directedEdges = Set.univ := by rfl
@[simp, grind =] theorem isDirected_ofDigraph (D : Digraph V) (e : V × V) :
    (ofDigraph D).isDirected e ↔ True := Iff.rfl

/-- The `HybridGraph` obtained from a `Digraph V` is purely directed. -/
theorem isPureDirected_ofDigraph (D : Digraph V) : (ofDigraph D).IsPureDirected :=
  fun _ _ ↦ trivial

/-- A directed walk from `x` to `y` in a hybrid graph `H`. -/
inductive Walk (H : HybridGraph V E) : V → V → Type _
  | nil {x : V} : Walk H x x
  | cons {x y z : V} (e : E) (h : H.Step e x y) (p : Walk H y z) : Walk H x z

namespace Walk

variable {H : HybridGraph V E}

/-- Number of steps in a hybrid walk. -/
def length {x y : V} : H.Walk x y → ℕ
  | .nil => 0
  | .cons _ _ p => p.length + 1

@[simp] theorem length_nil {x : V} : (.nil : H.Walk x x).length = 0 := by rfl
@[simp] theorem length_cons {x y z : V} (e : E) (h : H.Step e x y) (p : H.Walk y z) :
    (Walk.cons e h p).length = p.length + 1 := by rfl

/-- Vertex support list of a hybrid walk. -/
def support {x y : V} : H.Walk x y → List V
  | .nil => [x]
  | .cons _ _ p => x :: p.support

@[simp] theorem support_nil {x : V} : (.nil : H.Walk x x).support = [x] := by rfl
@[simp] theorem support_cons {x y z : V} (e : E) (h : H.Step e x y) (p : H.Walk y z) :
    (Walk.cons e h p).support = x :: p.support := by rfl

/-- Edge list traversed by a hybrid walk. -/
def edges {x y : V} : H.Walk x y → List E
  | .nil => []
  | .cons e _ p => e :: p.edges

@[simp] theorem edges_nil {x : V} : (.nil : H.Walk x x).edges = [] := by rfl
@[simp] theorem edges_cons {x y z : V} (e : E) (h : H.Step e x y) (p : H.Walk y z) :
    (Walk.cons e h p).edges = e :: p.edges := by rfl

/-- A hybrid walk is a path if its vertex support has no repeated vertices. -/
def IsPath {x y : V} (p : H.Walk x y) : Prop := p.support.Nodup

theorem isPath_def {x y : V} (p : H.Walk x y) : p.IsPath ↔ p.support.Nodup := Iff.rfl
@[simp, grind =] theorem isPath_iff {x y : V} {p : H.Walk x y} :
    p.IsPath ↔ p.support.Nodup := Iff.rfl

/-- The trivial edgeless walk is a path. -/
theorem isPath_nil {x : V} : (.nil : H.Walk x x).IsPath := by simp

/-- Every edge appearing in a hybrid walk belongs to `H.edgeSet`. -/
theorem edges_subset_edgeSet {x y : V} (p : H.Walk x y) :
    ∀ ⦃e : E⦄, e ∈ p.edges → e ∈ H.edgeSet := by
  induction p with
  | nil => simp
  | cons e h q ih =>
    intro e' he'
    simp only [edges_cons, List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact h.1
    · exact ih he'

/-- Concatenation of two compatible hybrid walks. -/
def append {x y z : V} : H.Walk x y → H.Walk y z → H.Walk x z
  | .nil, q => q
  | .cons e h p, q => .cons e h (p.append q)

@[simp] theorem nil_append {x y : V} (q : H.Walk x y) : (Walk.nil : H.Walk x x).append q = q := by
  rfl
@[simp] theorem cons_append {x y z w : V} (e : E) (h : H.Step e x y) (p : H.Walk y z)
    (q : H.Walk z w) : (Walk.cons e h p).append q = .cons e h (p.append q) := by rfl

/-- Length of a concatenated hybrid walk. -/
@[simp] theorem length_append {x y z : V} (p : H.Walk x y) (q : H.Walk y z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simp [ih, Nat.add_right_comm, Nat.add_assoc]

/-- Edge list of a concatenated hybrid walk. -/
@[simp] theorem edges_append {x y z : V} (p : H.Walk x y) (q : H.Walk y z) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

/-- An edge lies in `p.edges` iff `p` splits as `q.append (.cons e h r)`. -/
theorem mem_edges_iff_exists_append {x y : V} {p : H.Walk x y} {e : E} :
    e ∈ p.edges ↔ ∃ (u v : V) (h : H.Step e u v) (q : H.Walk x u) (r : H.Walk v y),
      p = q.append (.cons e h r) := by
  constructor
  · induction p with
    | nil => simp
    | cons e' h' p' ih =>
      intro he
      simp only [edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨_, _, h', .nil, p', rfl⟩
      · obtain ⟨u, v, h, q, r, rfl⟩ := ih he'
        exact ⟨u, v, h, .cons e' h' q, r, rfl⟩
  · rintro ⟨u, v, h, q, r, rfl⟩
    simp

/-- Suffix of a hybrid walk starting at the first occurrence of `a ∈ p.support`. -/
def dropUntil {x y : V} [DecidableEq V] :
    (p : H.Walk x y) → (a : V) → a ∈ p.support → H.Walk a y
  | .nil, a, ha => (List.mem_singleton.mp (by simpa [support] using ha)).symm ▸ .nil
  | .cons e h p, a, ha =>
    if hxa : x = a then hxa ▸ .cons e h p
    else p.dropUntil a
      ((List.mem_cons.mp (by simpa [support] using ha)).resolve_left (Ne.symm hxa))

/-- Dropping an edgeless walk to its base vertex returns `.nil`. -/
@[simp] theorem dropUntil_nil [DecidableEq V] {x : V}
    (ha : x ∈ (.nil : H.Walk x x).support) :
    (.nil : H.Walk x x).dropUntil x ha = .nil := by rfl

/-- Dropping a walk starting at `x` to `x` returns the walk unchanged. -/
theorem dropUntil_cons_self [DecidableEq V] {x y z : V} (e : E) (h : H.Step e x y)
    (p : H.Walk y z) (hx : x ∈ (Walk.cons e h p).support) :
    (Walk.cons e h p).dropUntil x hx = .cons e h p := by
  dsimp only [HybridGraph.Walk.dropUntil]
  split_ifs with h'
  · rfl
  · exact (h' rfl).elim

/-- Dropping `cons e h p` to `a ≠ x` recurses into `p`. -/
theorem dropUntil_cons_of_ne [DecidableEq V] {x y z a : V} (e : E) (h : H.Step e x y)
    (p : H.Walk y z) (hxa : x ≠ a) (ha : a ∈ (Walk.cons e h p).support) :
    (Walk.cons e h p).dropUntil a ha = p.dropUntil a
      ((List.mem_cons.mp (by simpa [support] using ha)).resolve_left (Ne.symm hxa)) := by
  dsimp only [HybridGraph.Walk.dropUntil]
  split_ifs with h'
  · exact (hxa h').elim
  · rfl

/-- Dropping to a vertex in the support preserves the `IsPath` property. -/
theorem IsPath.dropUntil [DecidableEq V] {x y a : V} {p : H.Walk x y} (hp : p.IsPath)
    (ha : a ∈ p.support) : (p.dropUntil a ha).IsPath := by
  induction p with
  | nil =>
    obtain rfl : a = _ := List.mem_singleton.mp (by simpa using ha)
    rw [dropUntil_nil]; exact isPath_nil
  | cons e h q ih =>
    rename_i x' y' z'
    by_cases hxa : x' = a
    · subst hxa; rw [dropUntil_cons_self]; exact hp
    · rw [dropUntil_cons_of_ne e h q hxa]
      exact ih (List.nodup_cons.mp (isPath_iff.mp hp)).2 _

/-- Edge list of `p.dropUntil a ha` is a subset of `p.edges`. -/
theorem edges_dropUntil_subset_edges [DecidableEq V] {x y a : V} {p : H.Walk x y}
    (ha : a ∈ p.support) : (p.dropUntil a ha).edges ⊆ p.edges := by
  induction p with
  | nil =>
    obtain rfl : a = _ := List.mem_singleton.mp (by simpa using ha)
    rw [dropUntil_nil]
  | cons e h q ih =>
    rename_i x' y' z'
    by_cases hxa : x' = a
    · subst hxa; rw [dropUntil_cons_self]
    · rw [dropUntil_cons_of_ne e h q hxa]
      intro e' he'
      exact List.mem_cons_of_mem e (ih _ he')

/-- Cycle-removal bypass on a hybrid walk, producing a path with the same endpoints and a subset
of edges. -/
def bypass {x y : V} [DecidableEq V] : H.Walk x y → H.Walk x y
  | .nil => .nil
  | .cons e h p =>
    let q := p.bypass
    if hx : x ∈ q.support then q.dropUntil x hx else .cons e h q

/-- `p.bypass` is always a path. -/
theorem bypass_isPath [DecidableEq V] {x y : V} (p : H.Walk x y) : p.bypass.IsPath := by
  induction p with
  | nil => simp [bypass]
  | cons e h q ih =>
    rename_i x' y' z'
    dsimp only [bypass]
    split_ifs with hx
    · exact ih.dropUntil hx
    · exact isPath_iff.mpr (List.nodup_cons.mpr ⟨hx, isPath_iff.mp ih⟩)

/-- Every edge of `p.bypass` belongs to `p.edges`. -/
theorem edges_bypass_subset_edges [DecidableEq V] {x y : V} (p : H.Walk x y) :
    p.bypass.edges ⊆ p.edges := by
  induction p with
  | nil => simp [bypass]
  | cons e h q ih =>
    dsimp only [bypass]
    split_ifs with hx
    · exact List.Subset.trans (edges_dropUntil_subset_edges hx)
        (fun _ h' ↦ List.mem_cons_of_mem e (ih h'))
    · exact List.cons_subset_cons e ih

end Walk

/-- A hybrid walk `p` in `H` is an `F`-path if `p` is a path and every edge of `p` is in `F`. -/
def IsEdgePath (H : HybridGraph V E) (F : Set E) {x y : V} (p : H.Walk x y) : Prop :=
  p.IsPath ∧ ∀ e ∈ p.edges, e ∈ F

theorem isEdgePath_def (H : HybridGraph V E) (F : Set E) {x y : V} (p : H.Walk x y) :
    H.IsEdgePath F p ↔ p.IsPath ∧ ∀ e ∈ p.edges, e ∈ F := Iff.rfl

theorem isEdgePath_iff {H : HybridGraph V E} {F : Set E} {x y : V} {p : H.Walk x y} :
    H.IsEdgePath F p ↔ p.IsPath ∧ ∀ e ∈ p.edges, e ∈ F := Iff.rfl

/-- The trivial edgeless hybrid walk at `x` is an `F`-path. -/
theorem isEdgePath_nil (H : HybridGraph V E) (F : Set E) (x : V) :
    H.IsEdgePath F (.nil : H.Walk x x) := ⟨Walk.isPath_nil, by simp⟩

/-- Monotonicity of `HybridGraph.IsEdgePath` in `F`. -/
theorem IsEdgePath.mono {H : HybridGraph V E} {A B : Set E} (hAB : A ⊆ B) {x y : V}
    {p : H.Walk x y} (hp : H.IsEdgePath A p) : H.IsEdgePath B p :=
  ⟨hp.1, fun e he ↦ hAB (hp.2 e he)⟩

/-- Existence of a hybrid `F`-path from `x` to `y` is equivalent to existence of a hybrid walk
using only edges in `F`. -/
theorem exists_isEdgePath_iff_exists_walk {H : HybridGraph V E} {F : Set E} {x y : V} :
    (∃ p : H.Walk x y, H.IsEdgePath F p) ↔ ∃ p : H.Walk x y, ∀ e ∈ p.edges, e ∈ F := by
  classical
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.2⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.bypass, p.bypass_isPath, fun e he ↦ hp e (p.edges_bypass_subset_edges he)⟩⟩

end HybridGraph

section HybridInfection

variable {V E : Type*}

private lemma hybridWalk_edges_mem_of_notMem {H : HybridGraph V E}
    (P : E → V → Prop) (hStep : ∀ ⦃e : E⦄ ⦃x y : V⦄, H.Step e x y → P e x)
    {v : V} {F : Set E} {u : E}
    (hu : ¬ (u ∈ H.edgeSet ∧ ∃ w : V, P u w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p)) :
    ∀ n : ℕ, ∀ {w : V} (p : H.Walk v w), p.length = n →
      (∀ e ∈ p.edges, e ∈ F ∪ {u}) → ∀ e ∈ p.edges, e ∈ F := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w p hlen hp e he
    rcases hp e he with heF | rfl
    · exact heF
    · exfalso
      rcases HybridGraph.Walk.mem_edges_iff_exists_append.mp he with ⟨x, y, hstep, q, r, rfl⟩
      have hqlen : q.length < n := by
        rw [← hlen, HybridGraph.Walk.length_append, HybridGraph.Walk.length_cons]; omega
      have hqF : ∀ e' ∈ q.edges, e' ∈ F := ih q.length hqlen q rfl fun e' he' ↦
        hp e' (by rw [HybridGraph.Walk.edges_append]; exact List.mem_append_left _ he')
      obtain ⟨q', hq'⟩ := H.exists_isEdgePath_iff_exists_walk.mpr ⟨q, hqF⟩
      exact hu ⟨hstep.1, x, hStep hstep, q', hq'⟩

/-! #### Endpoint-infection on hybrid and directed multigraphs -/

/-- Relative to root `v` in a hybrid graph `H`, `F` endpoint-infects edge `e` if a hybrid
`F`-path reaches some endpoint (`src` or `dst`) of `e`. -/
def HybridEdgeInfects (H : HybridGraph V E) (v : V) (F : Set E) (e : E) : Prop :=
  ∃ w : V, H.HasEndpoint e w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p

theorem hybridEdgeInfects_def (H : HybridGraph V E) (v : V) (F : Set E) (e : E) :
    HybridEdgeInfects H v F e ↔
      ∃ w : V, H.HasEndpoint e w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p := Iff.rfl

theorem hybridEdgeInfects_iff {H : HybridGraph V E} {v : V} {F : Set E} {e : E} :
    HybridEdgeInfects H v F e ↔
      ∃ w : V, H.HasEndpoint e w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p := Iff.rfl

/-- Every endpoint-infected edge belongs to `H.edgeSet`. -/
theorem HybridEdgeInfects.edge_mem {H : HybridGraph V E} {v : V} {F : Set E} {e : E}
    (h : HybridEdgeInfects H v F e) : e ∈ H.edgeSet := by
  rcases h with ⟨_, hw, -⟩; exact hw.edge_mem

/-- Monotonicity of `HybridEdgeInfects` in `F`. -/
theorem HybridEdgeInfects.mono {H : HybridGraph V E} {v : V} {A B : Set E} (hAB : A ⊆ B) {e : E}
    (h : HybridEdgeInfects H v A e) : HybridEdgeInfects H v B e := by
  rcases h with ⟨w, hw, p, hp⟩; exact ⟨w, hw, p, hp.mono hAB⟩

/-- A subset `F ⊆ H.edgeSet` is hybrid-pandemic with respect to `(H, v)` if `F` endpoint-infects
every edge of `H`. -/
def IsHybridPandemic (H : HybridGraph V E) (v : V) (F : Set E) : Prop :=
  F ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, HybridEdgeInfects H v F e

theorem isHybridPandemic_def (H : HybridGraph V E) (v : V) (F : Set E) :
    IsHybridPandemic H v F ↔ F ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, HybridEdgeInfects H v F e := Iff.rfl

theorem isHybridPandemic_iff {H : HybridGraph V E} {v : V} {F : Set E} :
    IsHybridPandemic H v F ↔ F ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, HybridEdgeInfects H v F e := Iff.rfl

/-- Endpoint-infection shade operator `hybridEdgeShade H v F` on `H`. -/
def hybridEdgeShade (H : HybridGraph V E) (v : V) (F : Set E) : Set E :=
  {e ∈ H.edgeSet | HybridEdgeInfects H v F e}

theorem hybridEdgeShade_def (H : HybridGraph V E) (v : V) (F : Set E) :
    hybridEdgeShade H v F = {e ∈ H.edgeSet | HybridEdgeInfects H v F e} := by rfl

@[simp, grind =] theorem mem_hybridEdgeShade_iff {H : HybridGraph V E} {v : V} {F : Set E}
    {e : E} : e ∈ hybridEdgeShade H v F ↔ HybridEdgeInfects H v F e :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.edge_mem, h⟩⟩

/-- Every element of `hybridEdgeShade H v F` belongs to `H.edgeSet`. -/
theorem hybridEdgeShade_subset_edgeSet (H : HybridGraph V E) (v : V) (F : Set E) :
    hybridEdgeShade H v F ⊆ H.edgeSet := fun _ h ↦ h.1

/-- Characterization of `IsHybridPandemic` via `hybridEdgeShade`. -/
theorem isHybridPandemic_iff_edgeSet_subset_hybridEdgeShade {H : HybridGraph V E} {v : V}
    {F : Set E} : IsHybridPandemic H v F ↔ F ⊆ H.edgeSet ∧ H.edgeSet ⊆ hybridEdgeShade H v F := by
  simp only [isHybridPandemic_iff, Set.subset_def, mem_hybridEdgeShade_iff]

/-- Monotonicity of `hybridEdgeShade`. -/
theorem hybridEdgeShade_mono {H : HybridGraph V E} {v : V} {A B : Set E} (hAB : A ⊆ B) :
    hybridEdgeShade H v A ⊆ hybridEdgeShade H v B :=
  fun _ he ↦ mem_hybridEdgeShade_iff.mpr ((mem_hybridEdgeShade_iff.mp he).mono hAB)

/-- Adding an uninfected element `u ∉ hybridEdgeShade H v F` leaves `hybridEdgeShade H v`
unchanged. -/
theorem hybridEdgeShade_union_singleton_of_notMem {H : HybridGraph V E} {v : V} {F : Set E}
    {u : E} (hu : u ∉ hybridEdgeShade H v F) :
    hybridEdgeShade H v (F ∪ {u}) = hybridEdgeShade H v F := by
  refine Set.Subset.antisymm (fun e he ↦ ?_) (hybridEdgeShade_mono Set.subset_union_left)
  rcases mem_hybridEdgeShade_iff.mp he with ⟨w, hw, p, hp, hedges⟩
  have hu' : ¬ (u ∈ H.edgeSet ∧ ∃ w : V, H.HasEndpoint u w ∧
      ∃ q : H.Walk v w, H.IsEdgePath F q) :=
    fun ⟨_, hinf⟩ ↦ hu (mem_hybridEdgeShade_iff.mpr hinf)
  exact mem_hybridEdgeShade_iff.mpr ⟨w, hw, p, hp, hybridWalk_edges_mem_of_notMem
    H.HasEndpoint (fun _ _ _ h ↦ h.hasEndpoint_left) hu' p.length p rfl hedges⟩

/-- Removing an uninfected element `u ∉ hybridEdgeShade H v F` leaves `hybridEdgeShade H v`
unchanged. -/
theorem hybridEdgeShade_sdiff_singleton_of_notMem {H : HybridGraph V E} {v : V} {F : Set E}
    {u : E} (hu : u ∉ hybridEdgeShade H v F) :
    hybridEdgeShade H v (F \ {u}) = hybridEdgeShade H v F := by
  have hu' : u ∉ hybridEdgeShade H v (F \ {u}) :=
    fun h ↦ hu (hybridEdgeShade_mono Set.sdiff_subset h)
  rw [← hybridEdgeShade_union_singleton_of_notMem hu', Set.sdiff_union_self,
    hybridEdgeShade_union_singleton_of_notMem hu]

/-- `hybridEdgeShade H v` is an abstract shade map on `E`. -/
theorem isShadeMap_hybridEdgeShade (H : HybridGraph V E) (v : V) :
    IsShadeMap (hybridEdgeShade H v) :=
  isShadeMap_iff.mpr ⟨fun _ _ hu ↦ hybridEdgeShade_union_singleton_of_notMem hu,
    fun _ _ hu ↦ hybridEdgeShade_sdiff_singleton_of_notMem hu⟩

/-- `hybridEdgeShade H v` is inclusion-preserving. -/
theorem isInclusionPreserving_hybridEdgeShade (H : HybridGraph V E) (v : V) :
    IsInclusionPreserving (hybridEdgeShade H v) :=
  (isInclusionPreserving_def _).mpr fun _ _ hAB ↦ hybridEdgeShade_mono hAB

/-- Non-subset hybrid edge-shade alternating-sum cancellation (`G ⊈ hybridEdgeShade H v F`). -/
theorem elser_hybridEdgeShade_not_subset_finsum {H : HybridGraph V E} {v : V}
    [Finite H.edgeSet] {G : Set E} (hG : G ⊆ H.edgeSet) :
    ∑ᶠ F ∈ {F : Set E | F ⊆ H.edgeSet ∧ ¬ G ⊆ hybridEdgeShade H v F}, (-1 : ℤ) ^ F.ncard = 0 :=
  finsum_not_subset_shade_eq_zero (Set.toFinite H.edgeSet) hG fun _ _ _ _ hu ↦
    ⟨hybridEdgeShade_union_singleton_of_notMem hu,
      hybridEdgeShade_sdiff_singleton_of_notMem hu⟩

/-- Subset hybrid edge-shade alternating-sum cancellation (`G ⊆ hybridEdgeShade H v F`) for
finite nonempty `H.edgeSet`. -/
theorem elser_hybridEdgeShade_subset_finsum {H : HybridGraph V E} {v : V}
    [Finite H.edgeSet] (hE : H.edgeSet.Nonempty) {G : Set E} (hG : G ⊆ H.edgeSet) :
    ∑ᶠ F ∈ {F : Set E | F ⊆ H.edgeSet ∧ G ⊆ hybridEdgeShade H v F}, (-1 : ℤ) ^ F.ncard = 0 :=
  finsum_subset_shade_eq_zero (Set.toFinite H.edgeSet) hE hG fun _ _ _ _ hu ↦
    ⟨hybridEdgeShade_union_singleton_of_notMem hu,
      hybridEdgeShade_sdiff_singleton_of_notMem hu⟩

/-- `toFinset` form of Elser's alternating-sum theorem for hybrid/directed multigraphs. -/
theorem elser_hybridPandemic_sum {H : HybridGraph V E} {v : V} (hfin : H.edgeSet.Finite)
    (hE : H.edgeSet.Nonempty)
    (h𝒜 : {F : Set E | IsHybridPandemic H v F}.Finite :=
      hfin.powerset.subset fun _ h ↦ (isHybridPandemic_iff.mp h).1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set E | IsHybridPandemic H v F} =
      {F : Set E | F ⊆ H.edgeSet ∧ H.edgeSet ⊆ hybridEdgeShade H v F} := by
    ext F; exact isHybridPandemic_iff_edgeSet_subset_hybridEdgeShade
  have h𝒜' : {F : Set E | F ⊆ H.edgeSet ∧ H.edgeSet ⊆ hybridEdgeShade H v F}.Finite := hEq ▸ h𝒜
  have hto : h𝒜.toFinset = h𝒜'.toFinset := by
    ext F; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact isHybridPandemic_iff_edgeSet_subset_hybridEdgeShade
  rw [hto]
  exact sum_toFinset_subset_shade_eq_zero hfin hE Set.Subset.rfl
    (fun _ _ _ _ hu ↦ ⟨hybridEdgeShade_union_singleton_of_notMem hu,
      hybridEdgeShade_sdiff_singleton_of_notMem hu⟩) h𝒜'

/-- Elser's alternating-sum theorem for any finite hybrid (or directed) multigraph `H` with
`H.edgeSet` nonempty. -/
theorem elser_hybridPandemic_finsum {H : HybridGraph V E} {v : V} [Finite H.edgeSet]
    (hE : H.edgeSet.Nonempty) :
    ∑ᶠ F ∈ {F : Set E | IsHybridPandemic H v F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set E | IsHybridPandemic H v F} =
      {F : Set E | F ⊆ H.edgeSet ∧ H.edgeSet ⊆ hybridEdgeShade H v F} := by
    ext F; exact isHybridPandemic_iff_edgeSet_subset_hybridEdgeShade
  rw [hEq]
  exact elser_hybridEdgeShade_subset_finsum hE Set.Subset.rfl

/-- Even-sized and odd-sized hybrid-pandemic subsets are equinumerous when `H.edgeSet` is finite
and nonempty. -/
theorem ncard_even_hybridPandemic_eq_ncard_odd_hybridPandemic {H : HybridGraph V E} {v : V}
    [Finite H.edgeSet] (hE : H.edgeSet.Nonempty) :
    {F : Set E | IsHybridPandemic H v F ∧ Even F.ncard}.ncard =
      {F : Set E | IsHybridPandemic H v F ∧ Odd F.ncard}.ncard := by
  have h𝒮 : {F : Set E | IsHybridPandemic H v F}.Finite :=
    (Set.toFinite H.edgeSet).powerset.subset fun _ h ↦ (isHybridPandemic_iff.mp h).1
  have hzero := elser_hybridPandemic_finsum (v := v) hE
  rw [finsum_neg_one_pow_ncard_eq_even_sub_odd' h𝒮, sub_eq_zero] at hzero
  exact Int.ofNat.inj hzero

/-- Total number of hybrid-pandemic subsets is even when `H.edgeSet` is finite and nonempty. -/
theorem even_ncard_hybridPandemic {H : HybridGraph V E} {v : V} [Finite H.edgeSet]
    (hE : H.edgeSet.Nonempty) : Even {F : Set E | IsHybridPandemic H v F}.ncard :=
  even_ncard_of_even_eq_odd
    ((Set.toFinite H.edgeSet).powerset.subset fun _ h ↦ (isHybridPandemic_iff.mp h).1)
    (ncard_even_hybridPandemic_eq_ncard_odd_hybridPandemic hE)

/-- Elser's alternating-sum theorem specialized to a Mathlib `Digraph V` via
`HybridGraph.ofDigraph`. -/
theorem elser_digraph_pandemic_finsum (D : Digraph V) (v : V)
    [Finite (HybridGraph.ofDigraph D).edgeSet]
    (hE : (HybridGraph.ofDigraph D).edgeSet.Nonempty) :
    ∑ᶠ F ∈ {F : Set (V × V) | IsHybridPandemic (HybridGraph.ofDigraph D) v F},
      (-1 : ℤ) ^ F.ncard = 0 :=
  elser_hybridPandemic_finsum hE

/-! #### Source-infection on hybrid and directed multigraphs -/

/-- Relative to root `v` in a hybrid graph `H`, `F` source-infects edge `e` if a hybrid
`F`-path reaches a source witness (`src e` for directed edges, or either endpoint for undirected
edges). -/
def HybridSourceInfects (H : HybridGraph V E) (v : V) (F : Set E) (e : E) : Prop :=
  ∃ w : V, H.HasSource e w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p

theorem hybridSourceInfects_def (H : HybridGraph V E) (v : V) (F : Set E) (e : E) :
    HybridSourceInfects H v F e ↔
      ∃ w : V, H.HasSource e w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p := Iff.rfl

theorem hybridSourceInfects_iff {H : HybridGraph V E} {v : V} {F : Set E} {e : E} :
    HybridSourceInfects H v F e ↔
      ∃ w : V, H.HasSource e w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p := Iff.rfl

/-- Every source-infected edge belongs to `H.edgeSet`. -/
theorem HybridSourceInfects.edge_mem {H : HybridGraph V E} {v : V} {F : Set E} {e : E}
    (h : HybridSourceInfects H v F e) : e ∈ H.edgeSet := by
  rcases h with ⟨_, hw, -⟩; exact hw.edge_mem

/-- Monotonicity of `HybridSourceInfects` in `F`. -/
theorem HybridSourceInfects.mono {H : HybridGraph V E} {v : V} {A B : Set E} (hAB : A ⊆ B)
    {e : E} (h : HybridSourceInfects H v A e) : HybridSourceInfects H v B e := by
  rcases h with ⟨w, hw, p, hp⟩; exact ⟨w, hw, p, hp.mono hAB⟩

/-- A subset `F ⊆ H.edgeSet` is source-pandemic with respect to `(H, v)` if `F` source-infects
every edge of `H`. -/
def IsHybridSourcePandemic (H : HybridGraph V E) (v : V) (F : Set E) : Prop :=
  F ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, HybridSourceInfects H v F e

theorem isHybridSourcePandemic_def (H : HybridGraph V E) (v : V) (F : Set E) :
    IsHybridSourcePandemic H v F ↔
      F ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, HybridSourceInfects H v F e := Iff.rfl

theorem isHybridSourcePandemic_iff {H : HybridGraph V E} {v : V} {F : Set E} :
    IsHybridSourcePandemic H v F ↔
      F ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, HybridSourceInfects H v F e := Iff.rfl

/-- Source-infection shade operator `hybridSourceShade H v F` on `H`. -/
def hybridSourceShade (H : HybridGraph V E) (v : V) (F : Set E) : Set E :=
  {e ∈ H.edgeSet | HybridSourceInfects H v F e}

theorem hybridSourceShade_def (H : HybridGraph V E) (v : V) (F : Set E) :
    hybridSourceShade H v F = {e ∈ H.edgeSet | HybridSourceInfects H v F e} := by rfl

@[simp, grind =] theorem mem_hybridSourceShade_iff {H : HybridGraph V E} {v : V} {F : Set E}
    {e : E} : e ∈ hybridSourceShade H v F ↔ HybridSourceInfects H v F e :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.edge_mem, h⟩⟩

/-- Every element of `hybridSourceShade H v F` belongs to `H.edgeSet`. -/
theorem hybridSourceShade_subset_edgeSet (H : HybridGraph V E) (v : V) (F : Set E) :
    hybridSourceShade H v F ⊆ H.edgeSet := fun _ h ↦ h.1

/-- Characterization of `IsHybridSourcePandemic` via `hybridSourceShade`. -/
theorem isHybridSourcePandemic_iff_edgeSet_subset_hybridSourceShade {H : HybridGraph V E}
    {v : V} {F : Set E} :
    IsHybridSourcePandemic H v F ↔ F ⊆ H.edgeSet ∧ H.edgeSet ⊆ hybridSourceShade H v F := by
  simp only [isHybridSourcePandemic_iff, Set.subset_def, mem_hybridSourceShade_iff]

/-- Monotonicity of `hybridSourceShade`. -/
theorem hybridSourceShade_mono {H : HybridGraph V E} {v : V} {A B : Set E} (hAB : A ⊆ B) :
    hybridSourceShade H v A ⊆ hybridSourceShade H v B :=
  fun _ he ↦ mem_hybridSourceShade_iff.mpr ((mem_hybridSourceShade_iff.mp he).mono hAB)

/-- Adding an uninfected element `u ∉ hybridSourceShade H v F` leaves `hybridSourceShade H v`
unchanged. -/
theorem hybridSourceShade_union_singleton_of_notMem {H : HybridGraph V E} {v : V} {F : Set E}
    {u : E} (hu : u ∉ hybridSourceShade H v F) :
    hybridSourceShade H v (F ∪ {u}) = hybridSourceShade H v F := by
  refine Set.Subset.antisymm (fun e he ↦ ?_) (hybridSourceShade_mono Set.subset_union_left)
  rcases mem_hybridSourceShade_iff.mp he with ⟨w, hw, p, hp, hedges⟩
  have hu' : ¬ (u ∈ H.edgeSet ∧ ∃ w : V, H.HasSource u w ∧
      ∃ q : H.Walk v w, H.IsEdgePath F q) :=
    fun ⟨_, hinf⟩ ↦ hu (mem_hybridSourceShade_iff.mpr hinf)
  exact mem_hybridSourceShade_iff.mpr ⟨w, hw, p, hp, hybridWalk_edges_mem_of_notMem
    H.HasSource (fun _ _ _ h ↦ h.hasSource) hu' p.length p rfl hedges⟩

/-- Removing an uninfected element `u ∉ hybridSourceShade H v F` leaves `hybridSourceShade H v`
unchanged. -/
theorem hybridSourceShade_sdiff_singleton_of_notMem {H : HybridGraph V E} {v : V} {F : Set E}
    {u : E} (hu : u ∉ hybridSourceShade H v F) :
    hybridSourceShade H v (F \ {u}) = hybridSourceShade H v F := by
  have hu' : u ∉ hybridSourceShade H v (F \ {u}) :=
    fun h ↦ hu (hybridSourceShade_mono Set.sdiff_subset h)
  rw [← hybridSourceShade_union_singleton_of_notMem hu', Set.sdiff_union_self,
    hybridSourceShade_union_singleton_of_notMem hu]

/-- `hybridSourceShade H v` is an abstract shade map on `E`. -/
theorem isShadeMap_hybridSourceShade (H : HybridGraph V E) (v : V) :
    IsShadeMap (hybridSourceShade H v) :=
  isShadeMap_iff.mpr ⟨fun _ _ hu ↦ hybridSourceShade_union_singleton_of_notMem hu,
    fun _ _ hu ↦ hybridSourceShade_sdiff_singleton_of_notMem hu⟩

/-- `hybridSourceShade H v` is inclusion-preserving. -/
theorem isInclusionPreserving_hybridSourceShade (H : HybridGraph V E) (v : V) :
    IsInclusionPreserving (hybridSourceShade H v) :=
  (isInclusionPreserving_def _).mpr fun _ _ hAB ↦ hybridSourceShade_mono hAB

/-- Non-subset source-infection alternating-sum cancellation (`G ⊈ hybridSourceShade H v F`). -/
theorem elser_hybridSourceShade_not_subset_finsum {H : HybridGraph V E} {v : V}
    [Finite H.edgeSet] {G : Set E} (hG : G ⊆ H.edgeSet) :
    ∑ᶠ F ∈ {F : Set E | F ⊆ H.edgeSet ∧ ¬ G ⊆ hybridSourceShade H v F}, (-1 : ℤ) ^ F.ncard = 0 :=
  finsum_not_subset_shade_eq_zero (Set.toFinite H.edgeSet) hG fun _ _ _ _ hu ↦
    ⟨hybridSourceShade_union_singleton_of_notMem hu,
      hybridSourceShade_sdiff_singleton_of_notMem hu⟩

/-- Subset source-infection alternating-sum cancellation (`G ⊆ hybridSourceShade H v F`) for
finite nonempty `H.edgeSet`. -/
theorem elser_hybridSourceShade_subset_finsum {H : HybridGraph V E} {v : V}
    [Finite H.edgeSet] (hE : H.edgeSet.Nonempty) {G : Set E} (hG : G ⊆ H.edgeSet) :
    ∑ᶠ F ∈ {F : Set E | F ⊆ H.edgeSet ∧ G ⊆ hybridSourceShade H v F}, (-1 : ℤ) ^ F.ncard = 0 :=
  finsum_subset_shade_eq_zero (Set.toFinite H.edgeSet) hE hG fun _ _ _ _ hu ↦
    ⟨hybridSourceShade_union_singleton_of_notMem hu,
      hybridSourceShade_sdiff_singleton_of_notMem hu⟩

/-- `toFinset` form of Elser's alternating-sum theorem for source infection on hybrid/directed
multigraphs. -/
theorem elser_hybridSourcePandemic_sum {H : HybridGraph V E} {v : V} (hfin : H.edgeSet.Finite)
    (hE : H.edgeSet.Nonempty)
    (h𝒜 : {F : Set E | IsHybridSourcePandemic H v F}.Finite :=
      hfin.powerset.subset fun _ h ↦ (isHybridSourcePandemic_iff.mp h).1) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set E | IsHybridSourcePandemic H v F} =
      {F : Set E | F ⊆ H.edgeSet ∧ H.edgeSet ⊆ hybridSourceShade H v F} := by
    ext F; exact isHybridSourcePandemic_iff_edgeSet_subset_hybridSourceShade
  have h𝒜' : {F : Set E | F ⊆ H.edgeSet ∧ H.edgeSet ⊆ hybridSourceShade H v F}.Finite :=
    hEq ▸ h𝒜
  have hto : h𝒜.toFinset = h𝒜'.toFinset := by
    ext F; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact isHybridSourcePandemic_iff_edgeSet_subset_hybridSourceShade
  rw [hto]
  exact sum_toFinset_subset_shade_eq_zero hfin hE Set.Subset.rfl
    (fun _ _ _ _ hu ↦ ⟨hybridSourceShade_union_singleton_of_notMem hu,
      hybridSourceShade_sdiff_singleton_of_notMem hu⟩) h𝒜'

/-- Elser's alternating-sum theorem for source infection on any finite hybrid (or directed)
multigraph `H` with `H.edgeSet` nonempty. -/
theorem elser_hybridSourcePandemic_finsum {H : HybridGraph V E} {v : V} [Finite H.edgeSet]
    (hE : H.edgeSet.Nonempty) :
    ∑ᶠ F ∈ {F : Set E | IsHybridSourcePandemic H v F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set E | IsHybridSourcePandemic H v F} =
      {F : Set E | F ⊆ H.edgeSet ∧ H.edgeSet ⊆ hybridSourceShade H v F} := by
    ext F; exact isHybridSourcePandemic_iff_edgeSet_subset_hybridSourceShade
  rw [hEq]
  exact elser_hybridSourceShade_subset_finsum hE Set.Subset.rfl

/-- Even-sized and odd-sized source-pandemic subsets are equinumerous when `H.edgeSet` is finite
and nonempty. -/
theorem ncard_even_hybridSourcePandemic_eq_ncard_odd_hybridSourcePandemic {H : HybridGraph V E}
    {v : V} [Finite H.edgeSet] (hE : H.edgeSet.Nonempty) :
    {F : Set E | IsHybridSourcePandemic H v F ∧ Even F.ncard}.ncard =
      {F : Set E | IsHybridSourcePandemic H v F ∧ Odd F.ncard}.ncard := by
  have h𝒮 : {F : Set E | IsHybridSourcePandemic H v F}.Finite :=
    (Set.toFinite H.edgeSet).powerset.subset fun _ h ↦ (isHybridSourcePandemic_iff.mp h).1
  have hzero := elser_hybridSourcePandemic_finsum (v := v) hE
  rw [finsum_neg_one_pow_ncard_eq_even_sub_odd' h𝒮, sub_eq_zero] at hzero
  exact Int.ofNat.inj hzero

/-- Total number of source-pandemic subsets is even when `H.edgeSet` is finite and nonempty. -/
theorem even_ncard_hybridSourcePandemic {H : HybridGraph V E} {v : V} [Finite H.edgeSet]
    (hE : H.edgeSet.Nonempty) : Even {F : Set E | IsHybridSourcePandemic H v F}.ncard :=
  even_ncard_of_even_eq_odd
    ((Set.toFinite H.edgeSet).powerset.subset fun _ h ↦ (isHybridSourcePandemic_iff.mp h).1)
    (ncard_even_hybridSourcePandemic_eq_ncard_odd_hybridSourcePandemic hE)

/-- Source-infection Elser cancellation specialized to a Mathlib `Digraph V`. -/
theorem elser_digraph_sourcePandemic_finsum (D : Digraph V) (v : V)
    [Finite (HybridGraph.ofDigraph D).edgeSet]
    (hE : (HybridGraph.ofDigraph D).edgeSet.Nonempty) :
    ∑ᶠ F ∈ {F : Set (V × V) | IsHybridSourcePandemic (HybridGraph.ofDigraph D) v F},
      (-1 : ℤ) ^ F.ncard = 0 :=
  elser_hybridSourcePandemic_finsum hE

/-! #### Target-infection and its failure on directed graphs -/

/-- Relative to root `v` in a hybrid graph `H`, `F` target-infects edge `e` if a hybrid
`F`-path reaches a target witness (`dst e` for directed edges, or either endpoint for undirected
edges). -/
def HybridTargetInfects (H : HybridGraph V E) (v : V) (F : Set E) (e : E) : Prop :=
  ∃ w : V, H.HasTarget e w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p

theorem hybridTargetInfects_def (H : HybridGraph V E) (v : V) (F : Set E) (e : E) :
    HybridTargetInfects H v F e ↔
      ∃ w : V, H.HasTarget e w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p := Iff.rfl

theorem hybridTargetInfects_iff {H : HybridGraph V E} {v : V} {F : Set E} {e : E} :
    HybridTargetInfects H v F e ↔
      ∃ w : V, H.HasTarget e w ∧ ∃ p : H.Walk v w, H.IsEdgePath F p := Iff.rfl

/-- Every target-infected edge belongs to `H.edgeSet`. -/
theorem HybridTargetInfects.edge_mem {H : HybridGraph V E} {v : V} {F : Set E} {e : E}
    (h : HybridTargetInfects H v F e) : e ∈ H.edgeSet := by
  rcases h with ⟨_, hw, -⟩; exact hw.edge_mem

/-- Monotonicity of `HybridTargetInfects` in `F`. -/
theorem HybridTargetInfects.mono {H : HybridGraph V E} {v : V} {A B : Set E} (hAB : A ⊆ B)
    {e : E} (h : HybridTargetInfects H v A e) : HybridTargetInfects H v B e := by
  rcases h with ⟨w, hw, p, hp⟩; exact ⟨w, hw, p, hp.mono hAB⟩

/-- A subset `F ⊆ H.edgeSet` is target-pandemic with respect to `(H, v)` if `F` target-infects
every edge of `H`. -/
def IsTargetPandemic (H : HybridGraph V E) (v : V) (F : Set E) : Prop :=
  F ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, HybridTargetInfects H v F e

theorem isTargetPandemic_def (H : HybridGraph V E) (v : V) (F : Set E) :
    IsTargetPandemic H v F ↔
      F ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, HybridTargetInfects H v F e := Iff.rfl

theorem isTargetPandemic_iff {H : HybridGraph V E} {v : V} {F : Set E} :
    IsTargetPandemic H v F ↔
      F ⊆ H.edgeSet ∧ ∀ e ∈ H.edgeSet, HybridTargetInfects H v F e := Iff.rfl

/-- Target-infection shade operator `targetShade H v F` on `H`. -/
def targetShade (H : HybridGraph V E) (v : V) (F : Set E) : Set E :=
  {e ∈ H.edgeSet | HybridTargetInfects H v F e}

theorem targetShade_def (H : HybridGraph V E) (v : V) (F : Set E) :
    targetShade H v F = {e ∈ H.edgeSet | HybridTargetInfects H v F e} := by rfl

@[simp, grind =] theorem mem_targetShade_iff {H : HybridGraph V E} {v : V} {F : Set E}
    {e : E} : e ∈ targetShade H v F ↔ HybridTargetInfects H v F e :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.edge_mem, h⟩⟩

/-- One-edge directed graph on `Bool` with edge `()` directed from `false` to `true`,
demonstrating that target-infection fails both shade invariance and Elser's alternating sum. -/
def targetCounterexampleGraph : HybridGraph Bool Unit where
  vertexSet := Set.univ
  edgeSet := Set.univ
  src _ := false
  dst _ := true
  directedEdges := Set.univ
  src_mem_of_mem _ _ := trivial
  dst_mem_of_mem _ _ := trivial

@[simp, grind =] theorem vertexSet_targetCounterexampleGraph :
    targetCounterexampleGraph.vertexSet = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_targetCounterexampleGraph :
    targetCounterexampleGraph.edgeSet = Set.univ := by rfl
@[simp, grind =] theorem src_targetCounterexampleGraph (e : Unit) :
    targetCounterexampleGraph.src e = false := by rfl
@[simp, grind =] theorem dst_targetCounterexampleGraph (e : Unit) :
    targetCounterexampleGraph.dst e = true := by rfl
@[simp, grind =] theorem directedEdges_targetCounterexampleGraph :
    targetCounterexampleGraph.directedEdges = Set.univ := by rfl
@[simp, grind =] theorem isDirected_targetCounterexampleGraph (e : Unit) :
    targetCounterexampleGraph.isDirected e ↔ True := Iff.rfl

/-- In `targetCounterexampleGraph` rooted at `false`, the unique target-pandemic edge subset is
`{()}`. -/
theorem isTargetPandemic_targetCounterexampleGraph_iff {F : Set Unit} :
    IsTargetPandemic targetCounterexampleGraph false F ↔ F = {()} := by
  constructor
  · intro hpan
    obtain ⟨w, hw, p, hp⟩ := (isTargetPandemic_iff.mp hpan).2 () trivial
    have hwt : w = true := by
      have hw' := HybridGraph.hasTarget_iff.mp hw
      simpa using hw'
    subst hwt
    have hmem : () ∈ F := by
      cases p with
      | cons e hstep q =>
        cases e
        exact hp.2 () (by simp)
    ext e; cases e; simp [hmem]
  · rintro rfl
    refine isTargetPandemic_iff.mpr ⟨by simp, fun e _ ↦ ?_⟩
    cases e
    refine hybridTargetInfects_iff.mpr ⟨true, ?_, ?_⟩
    · simp [HybridGraph.hasTarget_iff]
    · have hstep : targetCounterexampleGraph.Step () false true := by
        simp [HybridGraph.step_iff]
      refine ⟨.cons () hstep .nil, ?_⟩
      simp [HybridGraph.isEdgePath_iff]

/-- On `targetCounterexampleGraph`, the alternating sum over target-pandemic subsets is
`-1 ≠ 0`. -/
theorem finsum_targetPandemic_targetCounterexampleGraph :
    (∑ᶠ F ∈ {F : Set Unit | IsTargetPandemic targetCounterexampleGraph false F},
      (-1 : ℤ) ^ F.ncard) = -1 ∧ (-1 : ℤ) ≠ 0 := by
  have hEq : {F : Set Unit | IsTargetPandemic targetCounterexampleGraph false F} =
      ({({()} : Set Unit)} : Set (Set Unit)) := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      isTargetPandemic_targetCounterexampleGraph_iff]
  refine ⟨?_, by decide⟩
  rw [hEq, finsum_mem_singleton, Set.ncard_singleton]
  decide

/-- Target-infection shade violates the first shade-map axiom on `targetCounterexampleGraph`. -/
theorem not_isShadeMap_targetShade_targetCounterexampleGraph :
    ¬ IsShadeMap (targetShade targetCounterexampleGraph false) := by
  intro hS
  have hnot : () ∉ targetShade targetCounterexampleGraph false ∅ := by
    intro hmem
    obtain ⟨w, hw, p, hp⟩ := mem_targetShade_iff.mp hmem
    have hwt : w = true := by
      have hw' := HybridGraph.hasTarget_iff.mp hw
      simpa using hw'
    subst hwt
    cases p with
    | cons e _ _ => exact hp.2 e (by simp)
  have hmem : () ∈ targetShade targetCounterexampleGraph false (∅ ∪ {()}) := by
    refine mem_targetShade_iff.mpr ⟨true, by simp [HybridGraph.hasTarget_iff], ?_⟩
    have hstep : targetCounterexampleGraph.Step () false true := by
      simp [HybridGraph.step_iff]
    exact ⟨.cons () hstep .nil, by simp [HybridGraph.isEdgePath_iff]⟩
  rw [hS.union_singleton hnot] at hmem
  exact hnot hmem

end HybridInfection

end HybridAndDirected

end Papers.arxiv_2009_11527
