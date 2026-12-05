module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean T. Vittadello, Michael P. H. Stumpf,
   "Model comparison via simplicial complexes and persistent homology", arXiv:2012.13039,
   https://arxiv.org/abs/2012.13039, DOI: https://doi.org/10.1098/rsos.211361. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Data.List.Chain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

/-!
# Equivalence Operations on Labelled Simplicial Complexes

This module formalizes the core definitions and equivalence-relation framework for comparing
scientific models via operations on labelled simplicial complexes (`subsec:Equivalence` in
`arXiv:2012.13039`) under standard Lean axioms. Working on canonical
`PreAbstractSimplicialComplex α` carriers, `SimpleGraph` one-skeleta, and `TauCeti` simplicial
maps, we formalize vertex sets, adjacent-vertex neighborhoods, equivalence predicates on families
of simplicial complexes, single-valued and multivalued simplicial maps, Operations 1–5
(adjacent-vertex identification, nonadjacent-vertex identification, vertex split, inclusion, and
vertex substitution), conceptual admissibility, invertible operation chains, and fixed-component
simplex invariance.

## Main declarations

- `Papers.arxiv_2012_13039.vertexSet`, `Papers.arxiv_2012_13039.adjVertices`:
  active `0`-simplices $K^{(0)}$ and adjacent-vertex neighborhoods $V_K(u)$.
- `Papers.arxiv_2012_13039.equivRelSet`, `Papers.arxiv_2012_13039.IsEquivPredOn`,
  `Papers.arxiv_2012_13039.ComplexEquiv`: relation $\mathcal{R}_{\mathrm{eq}}$ and equivalence
  of simplicial complexes in a family $\mathcal{S}$.
- `Papers.arxiv_2012_13039.IsVertexMapOn`, `Papers.arxiv_2012_13039.IsSimplicialMapOn`,
  `Papers.arxiv_2012_13039.IsSimplicialMultivaluedMap`,
  `Papers.arxiv_2012_13039.SimplicialMultivaluedMap`,
  `Papers.arxiv_2012_13039.IsAbsolutelyInjective`, `Papers.arxiv_2012_13039.IsSurjective`:
  vertex maps, simplicial maps (bridged to `PreAbstractSimplicialComplex.SimplicialMap`), and
  simplicial multivalued maps $F \colon K \rightrightarrows L$.
- `Papers.arxiv_2012_13039.pairIdMap`, `Papers.arxiv_2012_13039.splitMultimap`,
  `Papers.arxiv_2012_13039.subMap`, `Papers.arxiv_2012_13039.IsAdjacentVertexId`,
  `Papers.arxiv_2012_13039.IsNonadjacentVertexId`, `Papers.arxiv_2012_13039.IsVertexSplit`,
  `Papers.arxiv_2012_13039.IsInclusionOp`, `Papers.arxiv_2012_13039.IsVertexSub`:
  Operations 1–5 on labelled simplicial complexes.
- `Papers.arxiv_2012_13039.AdmissibleOp`, `Papers.arxiv_2012_13039.ReversibleAdmissibleStep`,
  `Papers.arxiv_2012_13039.modelEquivPred`,
  `Papers.arxiv_2012_13039.equivalence_modelEquivPred`,
  `Papers.arxiv_2012_13039.isEquivPredOn_subset_modelEquivPred`,
  `Papers.arxiv_2012_13039.isEquivPredOn_modelEquivPred`,
  `Papers.arxiv_2012_13039.modelEquivPred_iff_exists_chain`,
  `Papers.arxiv_2012_13039.mem_iff_of_reversibleAdmissibleStep_fixed`,
  `Papers.arxiv_2012_13039.mem_iff_of_modelEquivPred_fixed`:
  admissible operations, invertible steps, the resulting equivalence relation, and
  fixed-component simplex invariance.

## Source correspondence

-  (`arXiv:2012.13039`):
  - : `equivRelSet`, `IsEquivPredOn`, `ComplexEquiv`,
    `IsEquivPredOn.setoid`.
  - Vertex maps and simplicial maps: `IsVertexMapOn`, `IsSimplicialMapOn`,
    `IsSimplicialMapOn.toSimplicialMap`, `isSimplicialMapOn_iff_exists_simplicialMap`.
  - Simplicial multivalued maps: `IsSimplicialMultivaluedMap`, `SimplicialMultivaluedMap`,
    `IsAbsolutelyInjective`, `IsSurjective`.
  - Adjacent vertices $V_K(u)$: `adjVertices`, `mem_adjVertices_iff_exists_face`.
  - Operations 1–5: `IsAdjacentVertexId`, `IsAdjacentVertexId.toSimplicialMap`,
    `IsNonadjacentVertexId`, `IsNonadjacentVertexId.toSimplicialMap`, `IsVertexSplit`,
    `IsVertexSplit.toSimplicialMultivaluedMap`, `IsInclusionOp`, `IsInclusionOp.toSimplicialMap`,
    `IsVertexSub`, `IsVertexSub.toSimplicialMap`.
  - Admissible operations and : `AdmissibleOp`, `ReversibleAdmissibleStep`,
    `modelEquivPred`, `modelEquivPred_iff_exists_chain`, `equivalence_modelEquivPred`,
    `isEquivPredOn_subset_modelEquivPred`, `isEquivPredOn_modelEquivPred`,
    `mem_iff_of_reversibleAdmissibleStep_fixed`, `mem_iff_of_modelEquivPred_fixed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_13039

/-! ### 1. Vertex sets and adjacent-vertex neighborhoods -/

section VerticesAndNeighborhoods

variable {α β : Type*}

/-- The active vertex set $K^{(0)} = \{v \mid \{v\} \in K\}$ of a simplicial precomplex `K`. -/
def vertexSet (K : PreAbstractSimplicialComplex α) : Set α := {v | ({v} : Finset α) ∈ K}

lemma vertexSet_def (K : PreAbstractSimplicialComplex α) :
    vertexSet K = {v | ({v} : Finset α) ∈ K} := rfl

@[simp, grind =] theorem mem_vertexSet {K : PreAbstractSimplicialComplex α} {v : α} :
    v ∈ vertexSet K ↔ ({v} : Finset α) ∈ K := Iff.rfl

/-- Every element of a face of `K` belongs to `vertexSet K`. -/
theorem mem_vertexSet_of_mem {K : PreAbstractSimplicialComplex α} {σ : Finset α} {v : α}
    (hσ : σ ∈ K) (hv : v ∈ σ) : v ∈ vertexSet K :=
  K.singleton_mem_of_mem hσ hv

/-- The underlying vertex set of every face of `K` is contained in `vertexSet K`. -/
theorem subset_vertexSet_of_mem {K : PreAbstractSimplicialComplex α} {σ : Finset α}
    (hσ : σ ∈ K) : (σ : Set α) ⊆ vertexSet K :=
  fun _ hv ↦ mem_vertexSet_of_mem hσ hv

/-- A vertex outside `vertexSet K` belongs to no face of `K`. -/
theorem notMem_of_notMem_vertexSet {K : PreAbstractSimplicialComplex α} {σ : Finset α} {v : α}
    (hv : v ∉ vertexSet K) (hσ : σ ∈ K) : v ∉ σ :=
  K.notMem_of_singleton_notMem hv hσ

/-- `vertexSet` is monotone with respect to subcomplex inclusion. -/
theorem vertexSet_mono {K L : PreAbstractSimplicialComplex α} (hKL : K ≤ L) :
    vertexSet K ⊆ vertexSet L := fun _ hv ↦ hKL hv

@[simp] theorem vertexSet_bot : vertexSet (⊥ : PreAbstractSimplicialComplex α) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ h

@[simp] theorem vertexSet_top : vertexSet (⊤ : PreAbstractSimplicialComplex α) = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ Finset.singleton_nonempty v

@[simp] theorem vertexSet_supportedCliqueComplex (G : SimpleGraph α) (S : Set α) :
    vertexSet (G.supportedCliqueComplex S) = S := by
  ext v; simp [vertexSet_def, SimpleGraph.mem_supportedCliqueComplex_iff]

@[simp] theorem vertexSet_toPreAbstractSimplicialComplex (K : AbstractSimplicialComplex α) :
    vertexSet K.toPreAbstractSimplicialComplex = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ K.singleton_mem v

@[simp] theorem vertexSet_map [DecidableEq β] (K : PreAbstractSimplicialComplex α) (f : α → β) :
    vertexSet (K.map f) = f '' vertexSet K := by
  ext v
  simp only [mem_vertexSet, PreAbstractSimplicialComplex.mem_map_iff, Set.mem_image]
  refine ⟨?_, fun ⟨u, hu, hfu⟩ ↦ ⟨{u}, hu, hfu ▸ Finset.image_singleton f u⟩⟩
  rintro ⟨σ, hσ, himg⟩
  obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces hσ).1
  have hfu : f u ∈ ({v} : Finset β) := himg ▸ Finset.mem_image_of_mem f hu
  exact ⟨u, mem_vertexSet_of_mem hσ hu, Finset.mem_singleton.mp hfu⟩

/-- Functions agreeing on `vertexSet K` induce the same image precomplex `K.map`. -/
theorem map_congr_on_vertexSet [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {f g : α → β} (hfg : ∀ z ∈ vertexSet K, f z = g z) : K.map f = K.map g := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [PreAbstractSimplicialComplex.mem_map_iff]
  exact exists_congr fun σ ↦ and_congr_right fun hσ ↦ by
    rw [Finset.image_congr fun z hz ↦ hfg z (mem_vertexSet_of_mem hσ hz)]

/-- The neighborhood $V_K(u)$ of all vertices adjacent to `u` in the `1`-skeleton of `K`. -/
def adjVertices (K : PreAbstractSimplicialComplex α) (u : α) : Set α :=
  K.oneSkeleton.neighborSet u

lemma adjVertices_def (K : PreAbstractSimplicialComplex α) (u : α) :
    adjVertices K u = K.oneSkeleton.neighborSet u := rfl

@[simp, grind =] theorem mem_adjVertices_iff {K : PreAbstractSimplicialComplex α} {u v : α} :
    v ∈ adjVertices K u ↔ K.oneSkeleton.Adj u v := Iff.rfl

/-- Characterization of $V_K(u)$: `v ∈ adjVertices K u` iff `u ≠ v` and some simplex `σ ∈ K`
contains both `u` and `v`. -/
theorem mem_adjVertices_iff_exists_face {K : PreAbstractSimplicialComplex α} {u v : α} :
    v ∈ adjVertices K u ↔ u ≠ v ∧ ∃ σ ∈ K, u ∈ σ ∧ v ∈ σ := by
  classical
  rw [mem_adjVertices_iff, PreAbstractSimplicialComplex.oneSkeleton_adj]
  refine and_congr_right fun _ ↦ ⟨fun huv ↦ ⟨{u, v}, huv, by simp⟩, ?_⟩
  rintro ⟨σ, hσ, hu, hv⟩
  exact (K.isRelLowerSet_faces hσ).2
    (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
    (Finset.insert_nonempty u {v})

/-- No vertex is adjacent to itself in `K`. -/
theorem notMem_adjVertices_self (K : PreAbstractSimplicialComplex α) (u : α) :
    u ∉ adjVertices K u := K.oneSkeleton.loopless.irrefl u

/-- Every vertex adjacent to `u` in `K` belongs to `vertexSet K`. -/
theorem adjVertices_subset_vertexSet (K : PreAbstractSimplicialComplex α) (u : α) :
    adjVertices K u ⊆ vertexSet K := by
  intro v hv
  obtain ⟨_, σ, hσ, _, hvσ⟩ := mem_adjVertices_iff_exists_face.mp hv
  exact mem_vertexSet_of_mem hσ hvσ

/-- If `adjVertices K u` is nonempty, then `u` belongs to `vertexSet K`. -/
theorem mem_vertexSet_of_adjVertices_nonempty {K : PreAbstractSimplicialComplex α} {u : α}
    (h : (adjVertices K u).Nonempty) : u ∈ vertexSet K := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨_, σ, hσ, huσ, _⟩ := mem_adjVertices_iff_exists_face.mp hv
  exact mem_vertexSet_of_mem hσ huσ

/-- Adjacency in the `1`-skeleton of a supported clique complex agrees with graph adjacency on
the supporting vertex subset `S`. -/
@[scoped simp] theorem oneSkeleton_adj_supportedCliqueComplex {G : SimpleGraph α} {S : Set α}
    {u v : α} :
    (G.supportedCliqueComplex S).oneSkeleton.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
  classical
  simp only [PreAbstractSimplicialComplex.oneSkeleton_adj,
    SimpleGraph.mem_supportedCliqueComplex_iff, Finset.insert_nonempty, Finset.coe_insert,
    Finset.coe_singleton, SimpleGraph.isClique_pair, true_and]
  refine ⟨fun ⟨hne, hsub, hcl⟩ ↦ ⟨hsub (by simp), hsub (by simp), hcl hne⟩, ?_⟩
  rintro ⟨hu, hv, hadj⟩
  refine ⟨hadj.ne, ?_, fun _ ↦ hadj⟩
  rintro z (rfl | rfl) <;> assumption

@[simp] theorem adjVertices_supportedCliqueComplex (G : SimpleGraph α) (S : Set α) {u : α}
    (hu : u ∈ S) : adjVertices (G.supportedCliqueComplex S) u = G.neighborSet u ∩ S := by
  ext v
  simp [mem_adjVertices_iff, oneSkeleton_adj_supportedCliqueComplex, hu,
    SimpleGraph.mem_neighborSet, and_comm]

end VerticesAndNeighborhoods

/-! ### 2. Equivalent simplicial complexes, simplicial maps, and multivalued maps -/

section EquivalenceAndMaps

variable {α β : Type*}

/-- The relation set $\mathcal{R}_{\mathrm{eq}} = \{(K, L) \in \mathcal{S} \times \mathcal{S} \mid
\mathrm{Pr}(K, L)\}$ associated to a binary predicate `Pr` on `S`. -/
def equivRelSet (S : Set (PreAbstractSimplicialComplex α))
    (Pr : PreAbstractSimplicialComplex α → PreAbstractSimplicialComplex α → Prop) :
    Set (PreAbstractSimplicialComplex α × PreAbstractSimplicialComplex α) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ Pr p.1 p.2}

lemma equivRelSet_def (S : Set (PreAbstractSimplicialComplex α))
    (Pr : PreAbstractSimplicialComplex α → PreAbstractSimplicialComplex α → Prop) :
    equivRelSet S Pr = {p | p.1 ∈ S ∧ p.2 ∈ S ∧ Pr p.1 p.2} := rfl

@[simp, grind =] theorem mem_equivRelSet_iff {S : Set (PreAbstractSimplicialComplex α)}
    {Pr : PreAbstractSimplicialComplex α → PreAbstractSimplicialComplex α → Prop}
    {K L : PreAbstractSimplicialComplex α} :
    (K, L) ∈ equivRelSet S Pr ↔ K ∈ S ∧ L ∈ S ∧ Pr K L := Iff.rfl

/-- `IsEquivPredOn S Pr` states that `Pr` restricts to an equivalence relation on `S`. -/
def IsEquivPredOn (S : Set (PreAbstractSimplicialComplex α))
    (Pr : PreAbstractSimplicialComplex α → PreAbstractSimplicialComplex α → Prop) : Prop :=
  Equivalence fun x y : S ↦ Pr x.1 y.1

lemma isEquivPredOn_def (S : Set (PreAbstractSimplicialComplex α))
    (Pr : PreAbstractSimplicialComplex α → PreAbstractSimplicialComplex α → Prop) :
    IsEquivPredOn S Pr = Equivalence (fun x y : S ↦ Pr x.1 y.1) := rfl

/-- Two simplicial precomplexes `K` and `L` are equivalent in `S` under `Pr` iff
`(K, L) ∈ equivRelSet S Pr`. -/
def ComplexEquiv (S : Set (PreAbstractSimplicialComplex α))
    (Pr : PreAbstractSimplicialComplex α → PreAbstractSimplicialComplex α → Prop)
    (K L : PreAbstractSimplicialComplex α) : Prop :=
  (K, L) ∈ equivRelSet S Pr

lemma complexEquiv_def (S : Set (PreAbstractSimplicialComplex α))
    (Pr : PreAbstractSimplicialComplex α → PreAbstractSimplicialComplex α → Prop)
    (K L : PreAbstractSimplicialComplex α) :
    ComplexEquiv S Pr K L = ((K, L) ∈ equivRelSet S Pr) := rfl

@[simp, grind =] theorem complexEquiv_iff {S : Set (PreAbstractSimplicialComplex α)}
    {Pr : PreAbstractSimplicialComplex α → PreAbstractSimplicialComplex α → Prop}
    {K L : PreAbstractSimplicialComplex α} :
    ComplexEquiv S Pr K L ↔ K ∈ S ∧ L ∈ S ∧ Pr K L := Iff.rfl

/-- An equivalence predicate on `S` equips `S` with a `Setoid` structure matching `ComplexEquiv`. -/
def IsEquivPredOn.setoid {S : Set (PreAbstractSimplicialComplex α)}
    {Pr : PreAbstractSimplicialComplex α → PreAbstractSimplicialComplex α → Prop}
    (hPr : IsEquivPredOn S Pr) : Setoid S where
  r x y := ComplexEquiv S Pr x.1 y.1
  iseqv :=
    { refl := fun x ↦ ⟨x.2, x.2, hPr.refl x⟩
      symm := fun ⟨hx, hy, h⟩ ↦ ⟨hy, hx, hPr.symm h⟩
      trans := fun ⟨hx, _, hxy⟩ ⟨_, hz, hyz⟩ ↦ ⟨hx, hz, hPr.trans hxy hyz⟩ }

/-- `IsVertexMapOn K L ψ` states that `ψ` maps $K^{(0)}$ into $L^{(0)}$. -/
def IsVertexMapOn (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (ψ : α → β) : Prop :=
  Set.MapsTo ψ (vertexSet K) (vertexSet L)

lemma isVertexMapOn_def (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (ψ : α → β) : IsVertexMapOn K L ψ = Set.MapsTo ψ (vertexSet K) (vertexSet L) := rfl

@[simp, grind =] theorem isVertexMapOn_iff {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {ψ : α → β} :
    IsVertexMapOn K L ψ ↔ ∀ v ∈ vertexSet K, ψ v ∈ vertexSet L := Iff.rfl

/-- `IsSimplicialMapOn K L ψ` states that `ψ` restricts to a vertex map $K^{(0)} \to L^{(0)}$ and
sends every face of `K` to a face of `L`. -/
def IsSimplicialMapOn (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (ψ : α → β) : Prop :=
  IsVertexMapOn K L ψ ∧ ∀ σ ∈ K, ∃ τ ∈ L, (τ : Set β) = ψ '' (σ : Set α)

lemma isSimplicialMapOn_def (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (ψ : α → β) :
    IsSimplicialMapOn K L ψ =
      (IsVertexMapOn K L ψ ∧ ∀ σ ∈ K, ∃ τ ∈ L, (τ : Set β) = ψ '' (σ : Set α)) := rfl

@[simp] theorem isSimplicialMapOn_iff_image [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {ψ : α → β} :
    IsSimplicialMapOn K L ψ ↔ ∀ σ ∈ K, σ.image ψ ∈ L := by
  refine ⟨fun ⟨_, h⟩ σ hσ ↦ ?_, fun h ↦ ⟨fun v hv ↦ ?_, fun σ hσ ↦ ?_⟩⟩
  · obtain ⟨τ, hτ, hset⟩ := h σ hσ
    have hcoe : (τ : Set β) = ((σ.image ψ : Finset β) : Set β) := by rw [Finset.coe_image, hset]
    rwa [← Finset.coe_inj.mp hcoe]
  · simpa [mem_vertexSet] using h {v} hv
  · exact ⟨σ.image ψ, h σ hσ, Finset.coe_image⟩

/-- Every `IsSimplicialMapOn K L ψ` induces a bundled
`PreAbstractSimplicialComplex.SimplicialMap`. -/
def IsSimplicialMapOn.toSimplicialMap [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {ψ : α → β} (h : IsSimplicialMapOn K L ψ) :
    PreAbstractSimplicialComplex.SimplicialMap K L where
  toFun := ψ
  map_face' _ hσ := isSimplicialMapOn_iff_image.mp h _ hσ

@[simp] theorem coe_toSimplicialMap [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {ψ : α → β} (h : IsSimplicialMapOn K L ψ) :
    ⇑h.toSimplicialMap = ψ := rfl

/-- Every bundled `PreAbstractSimplicialComplex.SimplicialMap` satisfies `IsSimplicialMapOn`. -/
theorem isSimplicialMapOn_simplicialMap [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : PreAbstractSimplicialComplex.SimplicialMap K L) :
    IsSimplicialMapOn K L f :=
  isSimplicialMapOn_iff_image.mpr fun _ hσ ↦ f.map_face hσ

/-- `IsSimplicialMapOn K L ψ` holds if and only if `ψ` underlies a `SimplicialMap K L`. -/
theorem isSimplicialMapOn_iff_exists_simplicialMap [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {ψ : α → β} :
    IsSimplicialMapOn K L ψ ↔ ∃ f : PreAbstractSimplicialComplex.SimplicialMap K L, ⇑f = ψ :=
  ⟨fun h ↦ ⟨h.toSimplicialMap, rfl⟩, fun ⟨f, hf⟩ ↦ hf ▸ isSimplicialMapOn_simplicialMap f⟩

/-- `IsSimplicialMultivaluedMap K L F` states that $F \colon K \rightrightarrows L$ assigns to each
vertex $w \in K^{(0)}$ a nonempty subset $F(w) \subseteq L^{(0)}$ and sends every simplex $W \in K$
to a simplex $\bigcup_{w \in W} F(w) \in L$. -/
def IsSimplicialMultivaluedMap (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (F : α → Finset β) : Prop :=
  (∀ w ∈ vertexSet K, (F w).Nonempty ∧ (F w : Set β) ⊆ vertexSet L) ∧
    ∀ W ∈ K, ∃ τ ∈ L, (τ : Set β) = ⋃ w ∈ (W : Set α), (F w : Set β)

lemma isSimplicialMultivaluedMap_def (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (F : α → Finset β) :
    IsSimplicialMultivaluedMap K L F =
      ((∀ w ∈ vertexSet K, (F w).Nonempty ∧ (F w : Set β) ⊆ vertexSet L) ∧
        ∀ W ∈ K, ∃ τ ∈ L, (τ : Set β) = ⋃ w ∈ (W : Set α), (F w : Set β)) := rfl

@[simp] theorem isSimplicialMultivaluedMap_iff_biUnion [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {F : α → Finset β} :
    IsSimplicialMultivaluedMap K L F ↔ ∀ W ∈ K, W.biUnion F ∈ L := by
  refine ⟨fun ⟨_, hface⟩ W hW ↦ ?_, fun h ↦ ⟨fun w hw ↦ ?_, fun W hW ↦ ?_⟩⟩
  · obtain ⟨τ, hτ, hset⟩ := hface W hW
    have hcoe : (τ : Set β) = ((W.biUnion F : Finset β) : Set β) := by
      rw [Finset.coe_biUnion, hset]
    rwa [← Finset.coe_inj.mp hcoe]
  · have hmem : F w ∈ L := by simpa using h {w} hw
    exact ⟨(L.isRelLowerSet_faces hmem).1, subset_vertexSet_of_mem hmem⟩
  · exact ⟨W.biUnion F, h W hW, Finset.coe_biUnion⟩

/-- A multivalued map `F` on `K` is absolutely injective if $(F(v) \cap F(w)) \neq \emptyset$
implies $v = w$ for all $v, w \in K^{(0)}$. -/
def IsAbsolutelyInjective (K : PreAbstractSimplicialComplex α) (F : α → Finset β) : Prop :=
  ∀ v ∈ vertexSet K, ∀ w ∈ vertexSet K, ((F v : Set β) ∩ (F w : Set β)).Nonempty → v = w

lemma isAbsolutelyInjective_def (K : PreAbstractSimplicialComplex α) (F : α → Finset β) :
    IsAbsolutelyInjective K F =
      (∀ v ∈ vertexSet K, ∀ w ∈ vertexSet K,
        ((F v : Set β) ∩ (F w : Set β)).Nonempty → v = w) := rfl

@[simp] theorem isAbsolutelyInjective_iff [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {F : α → Finset β} :
    IsAbsolutelyInjective K F ↔
      ∀ v ∈ vertexSet K, ∀ w ∈ vertexSet K, (F v ∩ F w).Nonempty → v = w := by
  simp only [isAbsolutelyInjective_def, ← Finset.coe_inter, Finset.coe_nonempty]

/-- A multivalued map `F` from `K` to `L` is surjective if
$\bigcup_{v \in K^{(0)}} F(v) = L^{(0)}$. -/
def IsSurjective (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (F : α → Finset β) : Prop :=
  (⋃ v ∈ vertexSet K, (F v : Set β)) = vertexSet L

lemma isSurjective_def (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (F : α → Finset β) :
    IsSurjective K L F = ((⋃ v ∈ vertexSet K, (F v : Set β)) = vertexSet L) := rfl

@[simp, grind =] theorem isSurjective_iff {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {F : α → Finset β} :
    IsSurjective K L F ↔ (⋃ v ∈ vertexSet K, (F v : Set β)) = vertexSet L := Iff.rfl

/-- Bundled simplicial multivalued map $F \colon K \rightrightarrows L$. -/
@[ext]
structure SimplicialMultivaluedMap (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) where
  /-- Underlying multivalued assignment on ambient vertices. -/
  toFun : α → Finset β
  /-- Proof that `toFun` satisfies `IsSimplicialMultivaluedMap K L`. -/
  isSimplicialMultivaluedMap' : IsSimplicialMultivaluedMap K L toFun

namespace SimplicialMultivaluedMap

/-- `FunLike` coercion for `SimplicialMultivaluedMap`. -/
instance instFunLike {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} :
    FunLike (SimplicialMultivaluedMap K L) α (Finset β) where
  coe := toFun
  coe_injective _ _ h := SimplicialMultivaluedMap.ext h

@[simp] theorem coe_mk {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (F : α → Finset β) (hF : IsSimplicialMultivaluedMap K L F) :
    ⇑(SimplicialMultivaluedMap.mk F hF) = F := rfl

/-- A bundled `SimplicialMultivaluedMap` satisfies `IsSimplicialMultivaluedMap`. -/
theorem isSimplicialMultivaluedMap {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (F : SimplicialMultivaluedMap K L) :
    Papers.arxiv_2012_13039.IsSimplicialMultivaluedMap K L F :=
  F.isSimplicialMultivaluedMap'

/-- A bundled `SimplicialMultivaluedMap` sends every face `W ∈ K` to a face `W.biUnion F ∈ L`. -/
theorem biUnion_mem [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (F : SimplicialMultivaluedMap K L)
    {W : Finset α} (hW : W ∈ K) : W.biUnion F ∈ L :=
  isSimplicialMultivaluedMap_iff_biUnion.mp F.isSimplicialMultivaluedMap' W hW

/-- Absolute injectivity predicate on a bundled `SimplicialMultivaluedMap`. -/
def IsAbsolutelyInjective {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (F : SimplicialMultivaluedMap K L) : Prop :=
  Papers.arxiv_2012_13039.IsAbsolutelyInjective K F

/-- Surjectivity predicate on a bundled `SimplicialMultivaluedMap`. -/
def IsSurjective {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (F : SimplicialMultivaluedMap K L) : Prop :=
  Papers.arxiv_2012_13039.IsSurjective K L F

end SimplicialMultivaluedMap

end EquivalenceAndMaps

/-! ### 3. Elementary operations (Operations 1–5) on labelled simplicial complexes -/

section ElementaryOperations

variable {α : Type*}

/-- Canonical vertex-pair identification map sending `u` and `v` to `c` and fixing other
vertices. -/
def pairIdMap [DecidableEq α] (u v c z : α) : α := if z = u ∨ z = v then c else z

lemma pairIdMap_def [DecidableEq α] (u v c z : α) :
    pairIdMap u v c z = if z = u ∨ z = v then c else z := rfl

@[simp, grind =] theorem pairIdMap_apply [DecidableEq α] (u v c z : α) :
    pairIdMap u v c z = if z = u ∨ z = v then c else z := rfl

/-- `pairIdMap u v c` sends `u` to `c`. -/
theorem pairIdMap_left [DecidableEq α] (u v c : α) : pairIdMap u v c u = c := by simp

/-- `pairIdMap u v c` sends `v` to `c`. -/
theorem pairIdMap_right [DecidableEq α] (u v c : α) : pairIdMap u v c v = c := by simp

/-- `pairIdMap u v c` fixes every vertex distinct from `u` and `v`. -/
theorem pairIdMap_of_ne [DecidableEq α] {u v c z : α} (hu : z ≠ u) (hv : z ≠ v) :
    pairIdMap u v c z = z := by simp [hu, hv]

/-- Canonical multivalued vertex-split map sending `u` to `{c, d}` and every other `z` to `{z}`. -/
def splitMultimap [DecidableEq α] (u c d z : α) : Finset α := if z = u then {c, d} else {z}

lemma splitMultimap_def [DecidableEq α] (u c d z : α) :
    splitMultimap u c d z = if z = u then {c, d} else {z} := rfl

@[simp, grind =] theorem splitMultimap_apply [DecidableEq α] (u c d z : α) :
    splitMultimap u c d z = if z = u then {c, d} else {z} := rfl

/-- `splitMultimap u c d` sends `u` to `{c, d}`. -/
theorem splitMultimap_self [DecidableEq α] (u c d : α) : splitMultimap u c d u = {c, d} := by simp

/-- `splitMultimap u c d` sends every vertex `z ≠ u` to `{z}`. -/
theorem splitMultimap_of_ne [DecidableEq α] {u c d z : α} (h : z ≠ u) :
    splitMultimap u c d z = {z} := by simp [h]

/-- Canonical single-vertex substitution map sending `u` to `c` and fixing all other vertices. -/
def subMap [DecidableEq α] (u c z : α) : α := if z = u then c else z

lemma subMap_def [DecidableEq α] (u c z : α) : subMap u c z = if z = u then c else z := rfl

@[simp, grind =] theorem subMap_apply [DecidableEq α] (u c z : α) :
    subMap u c z = if z = u then c else z := rfl

/-- `subMap u c` sends `u` to `c`. -/
theorem subMap_self [DecidableEq α] (u c : α) : subMap u c u = c := by simp

/-- `subMap u c` fixes every vertex `z ≠ u`. -/
theorem subMap_of_ne [DecidableEq α] {u c z : α} (h : z ≠ u) : subMap u c z = z := by simp [h]

/-- **Operation 1 (Adjacent-vertex identification)**: `π` identifies an adjacent pair `{u, v}` in
`K` having identical external neighborhoods and simplex-extension behavior onto `c ∈ vertexSet L`,
acting injectively and label-preservingly on `vertexSet K \ {u, v}` into `vertexSet L \ {c}`,
surjecting `vertexSet K` onto `vertexSet L`, and mapping `K` surjectively onto `L`
(`K.map π = L`). -/
def IsAdjacentVertexId [DecidableEq α] (K L : PreAbstractSimplicialComplex α)
    (u v c : α) (π : α → α) : Prop :=
  K.oneSkeleton.Adj u v ∧
    adjVertices K u \ {v} = adjVertices K v \ {u} ∧
    (∀ W : Finset α, W.Nonempty → (W : Set α) ⊆ adjVertices K u \ {v} →
      (insert u W ∈ K ↔ insert v W ∈ K)) ∧
    c ∈ vertexSet L ∧
    (∀ z ∈ vertexSet K, π z = if z = u ∨ z = v then c else z) ∧
    π '' vertexSet K = vertexSet L ∧
    Set.InjOn π (vertexSet K \ {u, v}) ∧
    Set.MapsTo π (vertexSet K \ {u, v}) (vertexSet L \ {c}) ∧
    K.map π = L

lemma isAdjacentVertexId_def [DecidableEq α] (K L : PreAbstractSimplicialComplex α)
    (u v c : α) (π : α → α) :
    IsAdjacentVertexId K L u v c π =
      (K.oneSkeleton.Adj u v ∧
        adjVertices K u \ {v} = adjVertices K v \ {u} ∧
        (∀ W : Finset α, W.Nonempty → (W : Set α) ⊆ adjVertices K u \ {v} →
          (insert u W ∈ K ↔ insert v W ∈ K)) ∧
        c ∈ vertexSet L ∧
        (∀ z ∈ vertexSet K, π z = if z = u ∨ z = v then c else z) ∧
        π '' vertexSet K = vertexSet L ∧
        Set.InjOn π (vertexSet K \ {u, v}) ∧
        Set.MapsTo π (vertexSet K \ {u, v}) (vertexSet L \ {c}) ∧
        K.map π = L) := rfl

/-- Every adjacent-vertex identification induces a `PreAbstractSimplicialComplex.SimplicialMap`. -/
def IsAdjacentVertexId.toSimplicialMap [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {u v c : α} {π : α → α}
    (h : IsAdjacentVertexId K L u v c π) : PreAbstractSimplicialComplex.SimplicialMap K L :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE π h.2.2.2.2.2.2.2.2.le

/-- Every adjacent-vertex identification satisfies `IsSimplicialMapOn K L π`. -/
theorem IsAdjacentVertexId.isSimplicialMapOn [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {u v c : α} {π : α → α}
    (h : IsAdjacentVertexId K L u v c π) : IsSimplicialMapOn K L π := by
  simpa [IsAdjacentVertexId.toSimplicialMap] using isSimplicialMapOn_simplicialMap h.toSimplicialMap

/-- **Operation 2 (Nonadjacent-vertex identification)**: `π` identifies a distinct nonadjacent pair
`{u, v}` in `K` having identical neighborhoods and simplex-extension behavior onto
`c ∈ vertexSet L`, acting injectively and label-preservingly on `vertexSet K \ {u, v}` into
`vertexSet L \ {c}`, surjecting `vertexSet K` onto `vertexSet L`, and mapping `K` surjectively
onto `L` (`K.map π = L`). -/
def IsNonadjacentVertexId [DecidableEq α] (K L : PreAbstractSimplicialComplex α)
    (u v c : α) (π : α → α) : Prop :=
  u ∈ vertexSet K ∧ v ∈ vertexSet K ∧ u ≠ v ∧ ¬ K.oneSkeleton.Adj u v ∧
    adjVertices K u = adjVertices K v ∧
    (∀ W : Finset α, W.Nonempty → (W : Set α) ⊆ adjVertices K u →
      (insert u W ∈ K ↔ insert v W ∈ K)) ∧
    c ∈ vertexSet L ∧
    (∀ z ∈ vertexSet K, π z = if z = u ∨ z = v then c else z) ∧
    π '' vertexSet K = vertexSet L ∧
    Set.InjOn π (vertexSet K \ {u, v}) ∧
    Set.MapsTo π (vertexSet K \ {u, v}) (vertexSet L \ {c}) ∧
    K.map π = L

lemma isNonadjacentVertexId_def [DecidableEq α] (K L : PreAbstractSimplicialComplex α)
    (u v c : α) (π : α → α) :
    IsNonadjacentVertexId K L u v c π =
      (u ∈ vertexSet K ∧ v ∈ vertexSet K ∧ u ≠ v ∧ ¬ K.oneSkeleton.Adj u v ∧
        adjVertices K u = adjVertices K v ∧
        (∀ W : Finset α, W.Nonempty → (W : Set α) ⊆ adjVertices K u →
          (insert u W ∈ K ↔ insert v W ∈ K)) ∧
        c ∈ vertexSet L ∧
        (∀ z ∈ vertexSet K, π z = if z = u ∨ z = v then c else z) ∧
        π '' vertexSet K = vertexSet L ∧
        Set.InjOn π (vertexSet K \ {u, v}) ∧
        Set.MapsTo π (vertexSet K \ {u, v}) (vertexSet L \ {c}) ∧
        K.map π = L) := rfl

/-- Every nonadjacent-vertex identification induces a `SimplicialMap K L`. -/
def IsNonadjacentVertexId.toSimplicialMap [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {u v c : α} {π : α → α}
    (h : IsNonadjacentVertexId K L u v c π) : PreAbstractSimplicialComplex.SimplicialMap K L :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE π h.2.2.2.2.2.2.2.2.2.2.2.le

/-- **Operation 3 (Vertex split)**: a surjective, absolutely injective simplicial multivalued map
`F` splitting `u ∈ vertexSet K` into an adjacent pair `{c, d}` in `vertexSet L \ vertexSet K` with
matching external neighborhoods and forward/backward simplex correspondence, while sending every
`z ∈ vertexSet K \ {u}` to `{z}`. -/
def IsVertexSplit [DecidableEq α] (K L : PreAbstractSimplicialComplex α)
    (u c d : α) (F : α → Finset α) : Prop :=
  u ∈ vertexSet K ∧ c ∈ vertexSet L \ vertexSet K ∧ d ∈ vertexSet L \ vertexSet K ∧
    u ≠ c ∧ u ≠ d ∧ c ≠ d ∧ L.oneSkeleton.Adj c d ∧
    adjVertices L c \ {d} = adjVertices L d \ {c} ∧
    (∀ W : Finset α, W.Nonempty → (W : Set α) ⊆ adjVertices K u → insert u W ∈ K →
      ∃ X : Finset α, (X : Set α) ⊆ adjVertices L c \ {d} ∧
        X.card = W.card ∧ X = W ∧ insert c X ∈ L ∧ insert d X ∈ L) ∧
    (∀ X : Finset α, X.Nonempty → (X : Set α) ⊆ adjVertices L c \ {d} →
      insert c X ∈ L → insert d X ∈ L →
      ∃ W : Finset α, (W : Set α) ⊆ adjVertices K u ∧
        W.card = X.card ∧ W = X ∧ insert u W ∈ K) ∧
    IsSimplicialMultivaluedMap K L F ∧ IsSurjective K L F ∧ IsAbsolutelyInjective K F ∧
    ∀ z ∈ vertexSet K, F z = if z = u then {c, d} else {z}

lemma isVertexSplit_def [DecidableEq α] (K L : PreAbstractSimplicialComplex α)
    (u c d : α) (F : α → Finset α) :
    IsVertexSplit K L u c d F =
      (u ∈ vertexSet K ∧ c ∈ vertexSet L \ vertexSet K ∧ d ∈ vertexSet L \ vertexSet K ∧
        u ≠ c ∧ u ≠ d ∧ c ≠ d ∧ L.oneSkeleton.Adj c d ∧
        adjVertices L c \ {d} = adjVertices L d \ {c} ∧
        (∀ W : Finset α, W.Nonempty → (W : Set α) ⊆ adjVertices K u → insert u W ∈ K →
          ∃ X : Finset α, (X : Set α) ⊆ adjVertices L c \ {d} ∧
            X.card = W.card ∧ X = W ∧ insert c X ∈ L ∧ insert d X ∈ L) ∧
        (∀ X : Finset α, X.Nonempty → (X : Set α) ⊆ adjVertices L c \ {d} →
          insert c X ∈ L → insert d X ∈ L →
          ∃ W : Finset α, (W : Set α) ⊆ adjVertices K u ∧
            W.card = X.card ∧ W = X ∧ insert u W ∈ K) ∧
        IsSimplicialMultivaluedMap K L F ∧ IsSurjective K L F ∧ IsAbsolutelyInjective K F ∧
        ∀ z ∈ vertexSet K, F z = if z = u then {c, d} else {z}) := rfl

/-- Every vertex split bundles into a `SimplicialMultivaluedMap K L`. -/
def IsVertexSplit.toSimplicialMultivaluedMap [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {u c d : α} {F : α → Finset α}
    (h : IsVertexSplit K L u c d F) : SimplicialMultivaluedMap K L :=
  ⟨F, h.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Every vertex split sends each face `W ∈ K` to a face `W.biUnion F ∈ L`. -/
theorem IsVertexSplit.biUnion_mem [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {u c d : α} {F : α → Finset α}
    (h : IsVertexSplit K L u c d F) {W : Finset α} (hW : W ∈ K) : W.biUnion F ∈ L :=
  h.toSimplicialMultivaluedMap.biUnion_mem hW

/-- **Operation 4 (Inclusion)**: a simplicial map `π` from `K` to a supercomplex `L` preserving all
active vertex labels (`π z = z` for `z ∈ vertexSet K`). -/
def IsInclusionOp (K L : PreAbstractSimplicialComplex α) (π : α → α) : Prop :=
  (∀ z ∈ vertexSet K, π z = z) ∧ K ≤ L

lemma isInclusionOp_def (K L : PreAbstractSimplicialComplex α) (π : α → α) :
    IsInclusionOp K L π = ((∀ z ∈ vertexSet K, π z = z) ∧ K ≤ L) := rfl

@[simp, grind =] theorem isInclusionOp_id_iff {K L : PreAbstractSimplicialComplex α} :
    IsInclusionOp K L id ↔ K ≤ L := by simp [isInclusionOp_def]

/-- When `π = id` and `K ≤ L`, `IsInclusionOp K L π` holds. -/
theorem isInclusionOp_of_eq_id {K L : PreAbstractSimplicialComplex α} {π : α → α}
    (hπ : π = id) (hKL : K ≤ L) : IsInclusionOp K L π := by
  subst hπ; exact isInclusionOp_id_iff.mpr hKL

/-- Every inclusion operation induces a `SimplicialMap K L`. -/
def IsInclusionOp.toSimplicialMap [DecidableEq α] {K L : PreAbstractSimplicialComplex α}
    {π : α → α} (h : IsInclusionOp K L π) : PreAbstractSimplicialComplex.SimplicialMap K L where
  toFun := π
  map_face' σ hσ := by
    have himg : σ.image π = σ :=
      (Finset.image_congr fun z hz ↦ h.1 z (mem_vertexSet_of_mem hσ hz)).trans Finset.image_id
    rw [himg]; exact h.2 hσ

/-- **Operation 5 (Vertex substitution)**: a simplicial map `π` bijecting `vertexSet K` onto
`vertexSet L`, replacing `u ∈ vertexSet K` by `c ∈ vertexSet L` and fixing all other vertices of
`vertexSet K`, and mapping `K` bijectively onto `L` (`K.map π = L`). -/
def IsVertexSub [DecidableEq α] (K L : PreAbstractSimplicialComplex α)
    (u c : α) (π : α → α) : Prop :=
  u ∈ vertexSet K ∧ c ∈ vertexSet L ∧
    (∀ z ∈ vertexSet K, π z = if z = u then c else z) ∧
    Set.BijOn π (vertexSet K) (vertexSet L) ∧ K.map π = L

lemma isVertexSub_def [DecidableEq α] (K L : PreAbstractSimplicialComplex α)
    (u c : α) (π : α → α) :
    IsVertexSub K L u c π =
      (u ∈ vertexSet K ∧ c ∈ vertexSet L ∧
        (∀ z ∈ vertexSet K, π z = if z = u then c else z) ∧
        Set.BijOn π (vertexSet K) (vertexSet L) ∧ K.map π = L) := rfl

/-- Every vertex substitution maps faces of `K` into `L`. -/
theorem IsVertexSub.image_mem [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {u c : α} {π : α → α}
    (h : IsVertexSub K L u c π) {σ : Finset α} (hσ : σ ∈ K) : σ.image π ∈ L :=
  h.2.2.2.2.le ⟨σ, hσ, rfl⟩

/-- Every vertex substitution induces a `SimplicialMap K L`. -/
def IsVertexSub.toSimplicialMap [DecidableEq α]
    {K L : PreAbstractSimplicialComplex α} {u c : α} {π : α → α}
    (h : IsVertexSub K L u c π) : PreAbstractSimplicialComplex.SimplicialMap K L :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE π h.2.2.2.2.le

end ElementaryOperations

/-! ### 4. Conceptually admissible operations and the model-equivalence relation -/

section AdmissibleEquivalence

variable {α : Type*} [DecidableEq α]

/-- Conceptually admissible elementary operation transforming `K` into `L` with respect to
`EquivConcept : α → α → Prop`. -/
inductive AdmissibleOp (EquivConcept : α → α → Prop)
    (K L : PreAbstractSimplicialComplex α) : Prop
  /-- Admissible Operation 1: adjacent-vertex identification of `u, v` into `c`. -/
  | adjId {u v c : α} {π : α → α} :
      IsAdjacentVertexId K L u v c π →
      EquivConcept u v → EquivConcept u c → EquivConcept v c → AdmissibleOp EquivConcept K L
  /-- Admissible Operation 2: nonadjacent-vertex identification of `u, v` into `c`. -/
  | nonadjId {u v c : α} {π : α → α} :
      IsNonadjacentVertexId K L u v c π →
      EquivConcept u v → EquivConcept u c → EquivConcept v c → AdmissibleOp EquivConcept K L
  /-- Admissible Operation 3: vertex split of `u` into `{c, d}`. -/
  | vertexSplit {u c d : α} {F : α → Finset α} :
      IsVertexSplit K L u c d F →
      EquivConcept u c → EquivConcept u d → EquivConcept c d → AdmissibleOp EquivConcept K L
  /-- Admissible Operation 4: subcomplex inclusion of `K` into `L`. -/
  | inclusion {π : α → α} : IsInclusionOp K L π → AdmissibleOp EquivConcept K L
  /-- Admissible Operation 5: vertex substitution of `u` by `c`. -/
  | vertexSub {u c : α} {π : α → α} :
      IsVertexSub K L u c π → EquivConcept u c → AdmissibleOp EquivConcept K L

/-- Characterization of `AdmissibleOp` as the five-way disjunction of Operations 1–5. -/
theorem admissibleOp_iff {EquivConcept : α → α → Prop}
    {K L : PreAbstractSimplicialComplex α} :
    AdmissibleOp EquivConcept K L ↔
      (∃ u v c π, IsAdjacentVertexId K L u v c π ∧
        EquivConcept u v ∧ EquivConcept u c ∧ EquivConcept v c) ∨
      (∃ u v c π, IsNonadjacentVertexId K L u v c π ∧
        EquivConcept u v ∧ EquivConcept u c ∧ EquivConcept v c) ∨
      (∃ u c d F, IsVertexSplit K L u c d F ∧
        EquivConcept u c ∧ EquivConcept u d ∧ EquivConcept c d) ∨
      (∃ π, IsInclusionOp K L π) ∨
      (∃ u c π, IsVertexSub K L u c π ∧ EquivConcept u c) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3⟩ | ⟨h⟩ | ⟨h, h1⟩)
    · exact Or.inl ⟨_, _, _, _, h, h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨_, _, _, _, h, h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, h, h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, h, h1⟩)))
  · rintro (⟨_, _, _, _, h, h1, h2, h3⟩ | ⟨_, _, _, _, h, h1, h2, h3⟩ |
      ⟨_, _, _, _, h, h1, h2, h3⟩ | ⟨_, h⟩ | ⟨_, _, _, h, h1⟩)
    · exact .adjId h h1 h2 h3
    · exact .nonadjId h h1 h2 h3
    · exact .vertexSplit h h1 h2 h3
    · exact .inclusion h
    · exact .vertexSub h h1

/-- An invertible admissible step inside `S`: `K, L ∈ S`, `AdmissibleOp EquivConcept K L`, and
`AdmissibleOp EquivConcept L K`. -/
def ReversibleAdmissibleStep (EquivConcept : α → α → Prop)
    (S : Set (PreAbstractSimplicialComplex α)) (K L : PreAbstractSimplicialComplex α) : Prop :=
  K ∈ S ∧ L ∈ S ∧ AdmissibleOp EquivConcept K L ∧ AdmissibleOp EquivConcept L K

lemma reversibleAdmissibleStep_def (EquivConcept : α → α → Prop)
    (S : Set (PreAbstractSimplicialComplex α)) (K L : PreAbstractSimplicialComplex α) :
    ReversibleAdmissibleStep EquivConcept S K L =
      (K ∈ S ∧ L ∈ S ∧ AdmissibleOp EquivConcept K L ∧ AdmissibleOp EquivConcept L K) := rfl

@[simp, grind =] theorem reversibleAdmissibleStep_iff {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} {K L : PreAbstractSimplicialComplex α} :
    ReversibleAdmissibleStep EquivConcept S K L ↔
      K ∈ S ∧ L ∈ S ∧ AdmissibleOp EquivConcept K L ∧ AdmissibleOp EquivConcept L K := Iff.rfl

/-- Symmetry of `ReversibleAdmissibleStep`. -/
theorem ReversibleAdmissibleStep.symm {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} {K L : PreAbstractSimplicialComplex α}
    (h : ReversibleAdmissibleStep EquivConcept S K L) :
    ReversibleAdmissibleStep EquivConcept S L K :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- The model-equivalence predicate $\mathrm{Pr}(K, L)$ on `S`: reflexive-transitive closure of
invertible admissible steps in `S`. -/
def modelEquivPred (EquivConcept : α → α → Prop)
    (S : Set (PreAbstractSimplicialComplex α)) (K L : PreAbstractSimplicialComplex α) : Prop :=
  Relation.ReflTransGen (ReversibleAdmissibleStep EquivConcept S) K L

lemma modelEquivPred_def (EquivConcept : α → α → Prop)
    (S : Set (PreAbstractSimplicialComplex α)) (K L : PreAbstractSimplicialComplex α) :
    modelEquivPred EquivConcept S K L =
      Relation.ReflTransGen (ReversibleAdmissibleStep EquivConcept S) K L := rfl

/-- Reflexivity of `modelEquivPred` (empty sequence of operations). -/
theorem modelEquivPred_refl {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} (K : PreAbstractSimplicialComplex α) :
    modelEquivPred EquivConcept S K K := Relation.ReflTransGen.refl

/-- A single `ReversibleAdmissibleStep` implies `modelEquivPred`. -/
theorem ReversibleAdmissibleStep.modelEquivPred {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} {K L : PreAbstractSimplicialComplex α}
    (h : ReversibleAdmissibleStep EquivConcept S K L) :
    modelEquivPred EquivConcept S K L := Relation.ReflTransGen.single h

/-- Symmetry of `modelEquivPred`, obtained by reversing the chain of invertible operations. -/
theorem modelEquivPred_symm {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} {K L : PreAbstractSimplicialComplex α}
    (h : modelEquivPred EquivConcept S K L) : modelEquivPred EquivConcept S L K := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

/-- Transitivity of `modelEquivPred`, obtained by concatenating operation chains. -/
theorem modelEquivPred_trans {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} {J K L : PreAbstractSimplicialComplex α}
    (hJK : modelEquivPred EquivConcept S J K) (hKL : modelEquivPred EquivConcept S K L) :
    modelEquivPred EquivConcept S J L := Relation.ReflTransGen.trans hJK hKL

/-- `modelEquivPred EquivConcept S` is an equivalence relation. -/
theorem equivalence_modelEquivPred (EquivConcept : α → α → Prop)
    (S : Set (PreAbstractSimplicialComplex α)) :
    Equivalence (modelEquivPred EquivConcept S) :=
  ⟨modelEquivPred_refl, modelEquivPred_symm, modelEquivPred_trans⟩

/-- For any family `S₀` and ambient step collection `S`, `modelEquivPred EquivConcept S`
restricts to an equivalence relation on `S₀`. -/
theorem isEquivPredOn_subset_modelEquivPred (EquivConcept : α → α → Prop)
    (S₀ S : Set (PreAbstractSimplicialComplex α)) :
    IsEquivPredOn S₀ (modelEquivPred EquivConcept S) :=
  ⟨fun x ↦ modelEquivPred_refl x.1, fun h ↦ modelEquivPred_symm h,
    fun h1 h2 ↦ modelEquivPred_trans h1 h2⟩

/-- The relation $\mathcal{R}_{\mathrm{eq}} = \{(x, y) \in \mathcal{S} \times \mathcal{S} \mid
\mathrm{Pr}(x, y)\}$ induced by `modelEquivPred` is an equivalence relation on `S`. -/
theorem isEquivPredOn_modelEquivPred (EquivConcept : α → α → Prop)
    (S : Set (PreAbstractSimplicialComplex α)) :
    IsEquivPredOn S (modelEquivPred EquivConcept S) :=
  isEquivPredOn_subset_modelEquivPred EquivConcept S S

/-- Finite-sequence characterization of `modelEquivPred` via `List.IsChain`. -/
theorem modelEquivPred_iff_exists_chain {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} {K L : PreAbstractSimplicialComplex α} :
    modelEquivPred EquivConcept S K L ↔
      ∃ steps : List (PreAbstractSimplicialComplex α),
        List.IsChain (ReversibleAdmissibleStep EquivConcept S) (K :: steps) ∧
          (K :: steps).getLast (List.cons_ne_nil K steps) = L := by
  rw [modelEquivPred_def]
  refine ⟨List.exists_isChain_cons_of_relationReflTransGen, ?_⟩
  rintro ⟨steps, hchain, hlast⟩
  induction steps generalizing K with
  | nil => simp only [List.getLast_singleton] at hlast; exact hlast ▸ Relation.ReflTransGen.refl
  | cons M rest ih =>
    rw [List.isChain_cons_cons] at hchain
    exact (Relation.ReflTransGen.single hchain.1).trans
      (ih hchain.2 (by simpa [List.getLast_cons_cons] using hlast))

private lemma mem_map_iff_of_fixed {M : PreAbstractSimplicialComplex α}
    {W : Finset α} {π : α → α}
    (hπ : ∀ z ∈ vertexSet M, (z ∈ W → π z = z) ∧ (z ∉ W → π z ∉ W)) :
    W ∈ M.map π ↔ W ∈ M := by
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  refine ⟨?_, fun hW ↦ ⟨W, hW, (Finset.image_congr fun z hz ↦
    (hπ z (mem_vertexSet_of_mem hW hz)).1 hz).trans Finset.image_id⟩⟩
  rintro ⟨σ, hσ, himg⟩
  have hsub : σ ⊆ W := fun z hz ↦ by
    by_contra hzW
    exact (hπ z (mem_vertexSet_of_mem hσ hz)).2 hzW (himg ▸ Finset.mem_image_of_mem π hz)
  have heq : σ = W := Finset.Subset.antisymm hsub fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hw)
    rwa [(hπ z (mem_vertexSet_of_mem hσ hz)).1 (hsub hz)]
  exact heq ▸ hσ

private lemma mem_iff_of_pairId_fixed {EquivConcept : α → α → Prop}
    {M N : PreAbstractSimplicialComplex α} {W : Finset α} {u v c : α} {π : α → α}
    (hW : ∀ w ∈ W, ∀ z : α, EquivConcept w z ∨ EquivConcept z w → z = w)
    (hne : u ≠ v) (huv : EquivConcept u v) (huc : EquivConcept u c)
    (hπ : ∀ z ∈ vertexSet M, π z = if z = u ∨ z = v then c else z)
    (hmap : M.map π = N) : W ∈ M ↔ W ∈ N := by
  have huW : u ∉ W := fun hu ↦ hne (hW u hu v (Or.inl huv)).symm
  have hvW : v ∉ W := fun hv ↦ hne (hW v hv u (Or.inr huv))
  have hcW : c ∉ W := fun hc ↦ huW (hW c hc u (Or.inr huc) ▸ hc)
  rw [← hmap, mem_map_iff_of_fixed]
  intro z hz
  rw [hπ z hz]
  by_cases hzuv : z = u ∨ z = v
  · refine ⟨fun hzW ↦ False.elim ?_, fun _ ↦ ?_⟩
    · rcases hzuv with rfl | rfl
      · exact huW hzW
      · exact hvW hzW
    · simp [hzuv, hcW]
  · simp [hzuv]

private lemma mem_iff_of_vertexSub_fixed {EquivConcept : α → α → Prop}
    {M N : PreAbstractSimplicialComplex α} {W : Finset α} {u c : α} {π : α → α}
    (hW : ∀ w ∈ W, ∀ z : α, EquivConcept w z ∨ EquivConcept z w → z = w)
    (hsub : IsVertexSub M N u c π) (huc : EquivConcept u c) :
    W ∈ M ↔ W ∈ N := by
  rw [← hsub.2.2.2.2]
  by_cases heq : u = c
  · subst heq
    have hid : M.map π = M :=
      (map_congr_on_vertexSet (g := id) fun z hz ↦ by
        rw [hsub.2.2.1 z hz]; by_cases hzu : z = u <;> simp [hzu]).trans
        PreAbstractSimplicialComplex.map_id
    rw [hid]
  · have huW : u ∉ W := fun hu ↦ heq (hW u hu c (Or.inl huc)).symm
    have hcW : c ∉ W := fun hc ↦ heq (hW c hc u (Or.inr huc))
    rw [mem_map_iff_of_fixed]
    intro z hz
    rw [hsub.2.2.1 z hz]
    by_cases hzu : z = u
    · subst hzu; simp [huW, hcW]
    · simp [hzu]

private lemma not_vertexSplit_both {M N : PreAbstractSimplicialComplex α}
    {u c d u' c' d' : α} {F F' : α → Finset α}
    (h1 : IsVertexSplit M N u c d F) (h2 : IsVertexSplit N M u' c' d' F') : False := by
  have hdiff : ∀ z ∈ vertexSet M \ vertexSet N, z = u := by
    intro z ⟨hzM, hzN⟩
    by_contra hzu
    have hzF : z ∈ (F z : Set α) := by
      rw [h1.2.2.2.2.2.2.2.2.2.2.2.2.2 z hzM]; simp [hzu]
    have hzU : z ∈ ⋃ v ∈ vertexSet M, (F v : Set α) := Set.mem_biUnion hzM hzF
    rw [h1.2.2.2.2.2.2.2.2.2.2.2.1] at hzU
    exact hzN hzU
  exact h2.2.2.2.2.2.1 ((hdiff c' h2.2.1).trans (hdiff d' h2.2.2.1).symm)

/-- **Fixed-component simplex invariance (single step)**: if every vertex of `W` is isolated under
`EquivConcept`, then any `ReversibleAdmissibleStep EquivConcept S K L` preserves membership of `W`
(`W ∈ K ↔ W ∈ L`). -/
theorem mem_iff_of_reversibleAdmissibleStep_fixed {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} {K L : PreAbstractSimplicialComplex α}
    {W : Finset α}
    (hW : ∀ w ∈ W, ∀ z : α, EquivConcept w z ∨ EquivConcept z w → z = w)
    (hstep : ReversibleAdmissibleStep EquivConcept S K L) :
    W ∈ K ↔ W ∈ L := by
  obtain ⟨_, _, hfwd, hrev⟩ := hstep
  rcases hfwd with ⟨h, huv, huc, _⟩ | ⟨h, huv, huc, _⟩ | ⟨h1, _, _, _⟩ | ⟨hinc1⟩ | ⟨h, huc⟩
  · exact mem_iff_of_pairId_fixed hW h.1.ne huv huc h.2.2.2.2.1 h.2.2.2.2.2.2.2.2
  · exact mem_iff_of_pairId_fixed hW h.2.2.1 huv huc h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2
  · rcases hrev with ⟨h, huv, huc, _⟩ | ⟨h, huv, huc, _⟩ | ⟨h2, _, _, _⟩ | ⟨hinc2⟩ | ⟨h, huc⟩
    · exact (mem_iff_of_pairId_fixed hW h.1.ne huv huc h.2.2.2.2.1 h.2.2.2.2.2.2.2.2).symm
    · exact (mem_iff_of_pairId_fixed hW h.2.2.1 huv huc
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2).symm
    · exact (not_vertexSplit_both h1 h2).elim
    · exact (h1.2.1.2 (vertexSet_mono hinc2.2 h1.2.1.1)).elim
    · exact (mem_iff_of_vertexSub_fixed hW h huc).symm
  · rcases hrev with ⟨h, huv, huc, _⟩ | ⟨h, huv, huc, _⟩ | ⟨h2, _, _, _⟩ | ⟨hinc2⟩ | ⟨h, huc⟩
    · exact (mem_iff_of_pairId_fixed hW h.1.ne huv huc h.2.2.2.2.1 h.2.2.2.2.2.2.2.2).symm
    · exact (mem_iff_of_pairId_fixed hW h.2.2.1 huv huc
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2).symm
    · exact (h2.2.1.2 (vertexSet_mono hinc1.2 h2.2.1.1)).elim
    · rw [le_antisymm hinc1.2 hinc2.2]
    · exact (mem_iff_of_vertexSub_fixed hW h huc).symm
  · exact mem_iff_of_vertexSub_fixed hW h huc

/-- **Fixed-component simplex invariance**: if every vertex of `W` is isolated under
`EquivConcept`, then `modelEquivPred EquivConcept S K L` implies `W ∈ K ↔ W ∈ L`. -/
theorem mem_iff_of_modelEquivPred_fixed {EquivConcept : α → α → Prop}
    {S : Set (PreAbstractSimplicialComplex α)} {K L : PreAbstractSimplicialComplex α}
    {W : Finset α}
    (hW : ∀ w ∈ W, ∀ z : α, EquivConcept w z ∨ EquivConcept z w → z = w)
    (heq : modelEquivPred EquivConcept S K L) :
    W ∈ K ↔ W ∈ L := by
  induction heq with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (mem_iff_of_reversibleAdmissibleStep_fixed hW hstep)

end AdmissibleEquivalence

end Papers.arxiv_2012_13039
