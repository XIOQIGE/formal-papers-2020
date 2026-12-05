module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "On $k$-rainbow domination in
   middle graphs", arXiv:2011.08635 (v1), https://arxiv.org/abs/2011.08635v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.RainbowDomination
public import PaperLib.Combinatorics.SimpleGraph.MiddleGraph

/-!
# Middle k-Rainbow Domination Definitions and Basic API (`arXiv:2011.08635v1`, Section 1)

This module formalizes the core Section 1 definitions of Kijung Kim's paper *"On $k$-rainbow
domination in middle graphs"* (`arXiv:2011.08635v1`) inside `namespace Papers.arxiv_2011_08635`,
built directly on canonical `SimpleGraph`, `SimpleGraph.middleGraph`, and
`SimpleGraph.rainbowDomNumber` carriers:

- `IsMiddleRainbowDomFun`: middle $k$-rainbow dominating functions ($M k RDF$) on
  $V(G) \sqcup E(G)$.
- `middleRainbowDomWeight`: total weight $\omega(f) = \sum_{x \in V \cup E} |f(x)|$.
- `middleRainbowDomNumber`: middle $k$-rainbow domination number $\gamma_{rk}^\star(G)$ and its
  identification $\gamma_{rk}^\star(G) = \gamma_{rk}(M(G))$ (Section 1 remark).
- `edgeVert`: canonical edge-vertex constructors and incidence helpers.

## Main declarations

- `Papers.arxiv_2011_08635.IsMiddleRainbowDomFun`, `isMiddleRainbowDomFun_def`,
  `isMiddleRainbowDomFun_iff`, `isMiddleRainbowDomFun_iff_middleGraph`,
  `Iso.isMiddleRainbowDomFun_iff`.
- `Papers.arxiv_2011_08635.middleRainbowDomWeight`, `middleRainbowDomWeight_def`,
  `middleRainbowDomWeight_eq_rainbowDomWeight`, `middleRainbowDomWeight_eq_add`.
- `Papers.arxiv_2011_08635.middleRainbowDomNumber`, `middleRainbowDomNumber_def`,
  `middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph`,
  `exists_isMiddleRainbowDomFun_weight_eq`, `middleRainbowDomNumber_le_of_isMiddleRainbowDomFun`,
  `Iso.middleRainbowDomNumber_eq`.
- `Papers.arxiv_2011_08635.edgeVert`, `edgeVert_symm`, `edgeVert_inj_iff`,
  `middleGraph_adj_inl_edgeVert`, `middleGraph_adj_edgeVert_inl`.

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 1 (lines 147–196).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

/-! ### 1. Middle k-Rainbow Dominating Functions, Weight, and Number -/

section CoreDefs

variable {V W : Type*}

/-- A **middle $k$-rainbow dominating function** (`MkRDF`) on a simple graph `G` is a function
`f : V ⊕ G.edgeSet → Finset (Fin k)` such that every uncolored vertex `v : V` (`f (.inl v) = ∅`)
has all `k` colors across its incident edges `N_M(v)`, and every uncolored edge `e : G.edgeSet`
(`f (.inr e) = ∅`) has all `k` colors across its incident vertices and adjacent edges `N_M(e)`. -/
def IsMiddleRainbowDomFun (G : SimpleGraph V) (k : ℕ)
    (f : V ⊕ G.edgeSet → Finset (Fin k)) : Prop :=
  (∀ v : V, f (Sum.inl v) = ∅ → ∀ c : Fin k,
    ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ c ∈ f (Sum.inr e)) ∧
  (∀ e : G.edgeSet, f (Sum.inr e) = ∅ → ∀ c : Fin k,
    (∃ v : V, v ∈ (e : Sym2 V) ∧ c ∈ f (Sum.inl v)) ∨
    (∃ e' : G.edgeSet, e' ≠ e ∧
      (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) ∧ c ∈ f (Sum.inr e')))

/-- Definitional expansion of `IsMiddleRainbowDomFun`. -/
lemma isMiddleRainbowDomFun_def (G : SimpleGraph V) (k : ℕ)
    (f : V ⊕ G.edgeSet → Finset (Fin k)) :
    IsMiddleRainbowDomFun G k f =
      ((∀ v : V, f (Sum.inl v) = ∅ → ∀ c : Fin k,
        ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ c ∈ f (Sum.inr e)) ∧
      (∀ e : G.edgeSet, f (Sum.inr e) = ∅ → ∀ c : Fin k,
        (∃ v : V, v ∈ (e : Sym2 V) ∧ c ∈ f (Sum.inl v)) ∨
        (∃ e' : G.edgeSet, e' ≠ e ∧
          (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) ∧ c ∈ f (Sum.inr e')))) :=
  (rfl)

@[simp, grind =]
theorem isMiddleRainbowDomFun_iff (G : SimpleGraph V) (k : ℕ)
    (f : V ⊕ G.edgeSet → Finset (Fin k)) :
    IsMiddleRainbowDomFun G k f ↔
      (∀ v : V, f (Sum.inl v) = ∅ → ∀ c : Fin k,
        ∃ e : G.edgeSet, v ∈ (e : Sym2 V) ∧ c ∈ f (Sum.inr e)) ∧
      (∀ e : G.edgeSet, f (Sum.inr e) = ∅ → ∀ c : Fin k,
        (∃ v : V, v ∈ (e : Sym2 V) ∧ c ∈ f (Sum.inl v)) ∨
        (∃ e' : G.edgeSet, e' ≠ e ∧
          (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) ∧ c ∈ f (Sum.inr e'))) :=
  (Iff.rfl)

/-- `IsMiddleRainbowDomFun G k f` holds iff `f` is a `k`-rainbow dominating function on the middle
graph `G.middleGraph`. -/
theorem isMiddleRainbowDomFun_iff_middleGraph (G : SimpleGraph V) (k : ℕ)
    (f : V ⊕ G.edgeSet → Finset (Fin k)) :
    IsMiddleRainbowDomFun G k f ↔ G.middleGraph.IsRainbowDomFun k f := by
  rw [isMiddleRainbowDomFun_iff, SimpleGraph.isRainbowDomFun_iff]
  constructor
  · rintro ⟨hv, he⟩ x hx c
    cases x with
    | inl v =>
      obtain ⟨e, hve, hce⟩ := hv v hx c
      exact ⟨Sum.inr e, (middleGraph_adj_inl_inr G v e).mpr hve, hce⟩
    | inr e =>
      rcases he e hx c with ⟨v, hve, hcv⟩ | ⟨e', hne, ⟨v, hve, hve'⟩, hce'⟩
      · exact ⟨Sum.inl v, (middleGraph_adj_inr_inl G e v).mpr hve, hcv⟩
      · exact ⟨Sum.inr e', (middleGraph_adj_inr_inr G e e').mpr ⟨hne.symm, v, hve, hve'⟩, hce'⟩
  · intro h
    refine ⟨fun v hv c ↦ ?_, fun e he c ↦ ?_⟩
    · obtain ⟨y, hadj, hcy⟩ := h (Sum.inl v) hv c
      cases y with
      | inl u => exact False.elim ((middleGraph_adj_inl_inl G v u).mp hadj)
      | inr e => exact ⟨e, (middleGraph_adj_inl_inr G v e).mp hadj, hcy⟩
    · obtain ⟨y, hadj, hcy⟩ := h (Sum.inr e) he c
      cases y with
      | inl v => exact Or.inl ⟨v, (middleGraph_adj_inr_inl G e v).mp hadj, hcy⟩
      | inr e' =>
        obtain ⟨hne, v, hve, hve'⟩ := (middleGraph_adj_inr_inr G e e').mp hadj
        exact Or.inr ⟨e', hne.symm, ⟨v, hve, hve'⟩, hcy⟩

/-- Every function `V ⊕ G.edgeSet → Finset (Fin 0)` is vacuously a middle `0`-rainbow dominating
function. -/
theorem isMiddleRainbowDomFun_zero (G : SimpleGraph V) (f : V ⊕ G.edgeSet → Finset (Fin 0)) :
    IsMiddleRainbowDomFun G 0 f :=
  (isMiddleRainbowDomFun_iff_middleGraph G 0 f).mpr (G.middleGraph.isRainbowDomFun_zero f)

/-- Color-permutation invariance of `IsMiddleRainbowDomFun`. -/
theorem IsMiddleRainbowDomFun.map_colors {G : SimpleGraph V} {k : ℕ}
    {f : V ⊕ G.edgeSet → Finset (Fin k)} (hf : IsMiddleRainbowDomFun G k f)
    (σ : Fin k ≃ Fin k) :
    IsMiddleRainbowDomFun G k (fun x ↦ (f x).map σ.toEmbedding) :=
  (isMiddleRainbowDomFun_iff_middleGraph G k _).mpr
    (((isMiddleRainbowDomFun_iff_middleGraph G k f).mp hf).map_colors σ)

/-- Transfer of `IsMiddleRainbowDomFun` across a graph isomorphism `e : G ≃g H`. -/
theorem Iso.isMiddleRainbowDomFun_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (f : V ⊕ G.edgeSet → Finset (Fin k)) :
    IsMiddleRainbowDomFun H k (f ∘ e.middleGraph.symm) ↔ IsMiddleRainbowDomFun G k f := by
  rw [isMiddleRainbowDomFun_iff_middleGraph, isMiddleRainbowDomFun_iff_middleGraph]
  exact e.middleGraph.isRainbowDomFun_comp_symm_iff k f

/-- The weight `ω(f) = ∑ x ∈ V ⊕ E, |f(x)|` of an assignment `f : V ⊕ G.edgeSet → Finset (Fin k)`.
-/
def middleRainbowDomWeight [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (f : V ⊕ G.edgeSet → Finset (Fin k)) : ℕ :=
  ∑ x : V ⊕ G.edgeSet, (f x).card

/-- Definitional expansion of `middleRainbowDomWeight`. -/
lemma middleRainbowDomWeight_def [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    (f : V ⊕ G.edgeSet → Finset (Fin k)) :
    middleRainbowDomWeight f = ∑ x : V ⊕ G.edgeSet, (f x).card := (rfl)

/-- Coincidence with `SimpleGraph.rainbowDomWeight`. -/
theorem middleRainbowDomWeight_eq_rainbowDomWeight [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (f : V ⊕ G.edgeSet → Finset (Fin k)) :
    middleRainbowDomWeight f = rainbowDomWeight f := by
  rw [middleRainbowDomWeight_def, rainbowDomWeight_def]

/-- Split `middleRainbowDomWeight f` into vertex and edge sums. -/
theorem middleRainbowDomWeight_eq_add [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (f : V ⊕ G.edgeSet → Finset (Fin k)) :
    middleRainbowDomWeight f =
      ∑ v : V, (f (Sum.inl v)).card + ∑ e : G.edgeSet, (f (Sum.inr e)).card := by
  rw [middleRainbowDomWeight_def, Fintype.sum_sum_type]

@[simp]
theorem middleRainbowDomWeight_map_colors [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {k : ℕ} (f : V ⊕ G.edgeSet → Finset (Fin k)) (σ : Fin k ≃ Fin k) :
    middleRainbowDomWeight (fun x ↦ (f x).map σ.toEmbedding) = middleRainbowDomWeight f := by
  simp [middleRainbowDomWeight_def]

/-- The **middle $k$-rainbow domination number** `γ_{rk}^⋆(G)`: minimum weight of a middle
$k$-rainbow dominating function on `G`. -/
noncomputable def middleRainbowDomNumber [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (k : ℕ) : ℕ :=
  sInf {w : ℕ | ∃ f : V ⊕ G.edgeSet → Finset (Fin k),
    IsMiddleRainbowDomFun G k f ∧ middleRainbowDomWeight f = w}

/-- Definitional expansion of `middleRainbowDomNumber`. -/
lemma middleRainbowDomNumber_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (k : ℕ) :
    middleRainbowDomNumber G k =
      sInf {w : ℕ | ∃ f : V ⊕ G.edgeSet → Finset (Fin k),
        IsMiddleRainbowDomFun G k f ∧ middleRainbowDomWeight f = w} := (rfl)

/-- Section 1 Remark (`arXiv:2011.08635v1`, p. 2): `γ_{rk}^⋆(G) = γ_{rk}(M(G))` for every finite
simple graph `G`. -/
theorem middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) :
    middleRainbowDomNumber G k = G.middleGraph.rainbowDomNumber k := by
  rw [middleRainbowDomNumber_def, rainbowDomNumber_def]
  congr 1
  ext w
  refine exists_congr fun f ↦ ?_
  rw [isMiddleRainbowDomFun_iff_middleGraph, middleRainbowDomWeight_eq_rainbowDomWeight]

/-- Every finite simple graph admits a middle $k$-rainbow dominating function attaining
`middleRainbowDomNumber G k`. -/
theorem exists_isMiddleRainbowDomFun_weight_eq [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) :
    ∃ f : V ⊕ G.edgeSet → Finset (Fin k),
      IsMiddleRainbowDomFun G k f ∧ middleRainbowDomWeight f = middleRainbowDomNumber G k := by
  obtain ⟨f, hf, hw⟩ := G.middleGraph.exists_isRainbowDomFun_weight_eq_rainbowDomNumber k
  exact ⟨f, (isMiddleRainbowDomFun_iff_middleGraph G k f).mpr hf,
    (middleRainbowDomWeight_eq_rainbowDomWeight f).trans
      (hw.trans (middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph G k).symm)⟩

/-- Weight upper bound from any middle $k$-rainbow dominating function. -/
theorem middleRainbowDomNumber_le_of_isMiddleRainbowDomFun [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {f : V ⊕ G.edgeSet → Finset (Fin k)}
    (hf : IsMiddleRainbowDomFun G k f) :
    middleRainbowDomNumber G k ≤ middleRainbowDomWeight f := by
  rw [middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph,
    middleRainbowDomWeight_eq_rainbowDomWeight]
  exact rainbowDomNumber_le_of_isRainbowDomFun
    ((isMiddleRainbowDomFun_iff_middleGraph G k f).mp hf)

@[simp]
theorem middleRainbowDomNumber_zero [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    middleRainbowDomNumber G 0 = 0 := by
  rw [middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph, rainbowDomNumber_zero]

@[simp]
theorem middleRainbowDomNumber_bot (V : Type*) [Fintype V] [Fintype (⊥ : SimpleGraph V).edgeSet]
    (k : ℕ) :
    middleRainbowDomNumber (⊥ : SimpleGraph V) k = if k = 0 then 0 else Fintype.card V := by
  have : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e ↦ by simpa using e.2⟩
  rw [middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph, middleGraph_bot,
    rainbowDomNumber_bot, Fintype.card_sum]
  simp

/-- Graph isomorphisms preserve `middleRainbowDomNumber`. -/
theorem Iso.middleRainbowDomNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet] (e : G ≃g H) (k : ℕ) :
    middleRainbowDomNumber G k = middleRainbowDomNumber H k := by
  rw [middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph,
    middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph]
  exact e.middleGraph.rainbowDomNumber_eq k

end CoreDefs

/-! ### 2. Edge-Vertex Constructors -/

section EdgeVert

variable {V : Type*}

/-- Canonical vertex in `V ⊕ G.edgeSet` representing the undirected edge `{u, v}` of `G`. -/
def edgeVert (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : V ⊕ G.edgeSet :=
  Sum.inr ⟨s(u, v), h⟩

/-- Symmetry of `edgeVert`: swapping endpoints yields the same middle-graph vertex. -/
theorem edgeVert_symm (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    edgeVert G h.symm = edgeVert G h := by
  exact congrArg Sum.inr (Subtype.ext Sym2.eq_swap)

@[simp]
theorem edgeVert_inj_iff (G : SimpleGraph V) {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁)
    (h₂ : G.Adj u₂ v₂) :
    edgeVert G h₁ = edgeVert G h₂ ↔ s(u₁, v₁) = s(u₂, v₂) := by
  simp only [edgeVert, Sum.inr.injEq, Subtype.ext_iff]

@[simp]
theorem middleGraph_adj_inl_edgeVert (G : SimpleGraph V) (x : V) {u v : V} (h : G.Adj u v) :
    G.middleGraph.Adj (Sum.inl x) (edgeVert G h) ↔ x = u ∨ x = v := by
  simp [edgeVert, Sym2.mem_iff]

@[simp]
theorem middleGraph_adj_edgeVert_inl (G : SimpleGraph V) {u v : V} (h : G.Adj u v) (x : V) :
    G.middleGraph.Adj (edgeVert G h) (Sum.inl x) ↔ x = u ∨ x = v := by
  simp [edgeVert, Sym2.mem_iff]

end EdgeVert

end Papers.arxiv_2011_08635

end
