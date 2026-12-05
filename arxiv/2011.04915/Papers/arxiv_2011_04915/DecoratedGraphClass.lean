module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, "Correlation decay and the
   absence of zeros property of partition functions", arXiv:2011.04915,
   https://arxiv.org/abs/2011.04915, DOI: https://doi.org/10.1002/rsa.21083. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_04915.GraphIsomorphism

import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Decorated Graph Isomorphism Classes, Class Families, and Uncolored Bridges

Quotient isomorphism classes of finite $K$-color $R$-weighted decorated graphs
(`DecoratedGraphClass`), vertex/edge-count, connectivity, spanning-edge, and node-weight invariants,
standard decorated graph class families ($\mathcal{G}_i, \bar{\mathcal{G}}_i,
\mathcal{G}_{i,\mathrm{conn}}, \bar{\mathcal{G}}_{i,\mathrm{conn}},
\mathcal{G}_{i,\mathrm{edge}}, \bar{\mathcal{G}}_{i,\mathrm{edge}}$), and canonical $1$-color
simple-graph encodings (`unitDecorated`, `punitDecorated`).

## Main declarations

* `Papers.arxiv_2011_04915.DecoratedGraph.finDecoratedSetoid`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass`,
  `Papers.arxiv_2011_04915.DecoratedGraph.toClass`,
  `Papers.arxiv_2011_04915.DecoratedGraph.toClass_eq_iff`
* `Papers.arxiv_2011_04915.DecoratedGraphClass.exists_rep`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.cardVerts`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.cardEdges`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.IsConnected`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.IsSpannedByEdges`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.AllNodes`
* `Papers.arxiv_2011_04915.DecoratedGraphClass.leVertClassSet`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.leVertConnClassSet`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.edgeSpanClassSet`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.leEdgeSpanConnClassSet`
* `Papers.arxiv_2011_04915.unitDecorated`,
  `Papers.arxiv_2011_04915.punitDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.eq_punitDecorated`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`, Section 2 and
Section 4--5 decorated graph isomorphism classes and graph-class families).
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph

universe u

namespace DecoratedGraph

/-- Setoid of `Fin n`-indexed decorated graphs modulo color-respecting isomorphism. -/
def finDecoratedSetoid (K : ℕ) (R : Type u) :
    Setoid (Σ n : ℕ, DecoratedGraph (Fin n) K R) where
  r p q := Nonempty (p.2.Iso q.2)
  iseqv := ⟨fun p ↦ ⟨Iso.refl p.2⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

end DecoratedGraph

/-- Isomorphism class of finite $K$-color $R$-weighted decorated graphs. -/
def DecoratedGraphClass (K : ℕ) (R : Type u) : Type u :=
  Quotient (DecoratedGraph.finDecoratedSetoid K R)

namespace DecoratedGraph
section ToClass
variable {V₁ V₂ V : Type*} {K : ℕ} {R : Type u}

/-- Canonical isomorphism class of a finite decorated graph in `DecoratedGraphClass K R`. -/
noncomputable def toClass [Fintype V] (G : DecoratedGraph V K R) : DecoratedGraphClass K R :=
  Quotient.mk (finDecoratedSetoid K R) ⟨Fintype.card V, G.comapEquiv (Fintype.equivFin V).symm⟩

/-- Two finite decorated graphs determine the same isomorphism class if and only if they are
color-respectingly isomorphic. -/
theorem toClass_eq_iff [Fintype V₁] [Fintype V₂] {F : DecoratedGraph V₁ K R}
    {H : DecoratedGraph V₂ K R} : F.toClass = H.toClass ↔ Nonempty (F.Iso H) := by
  unfold toClass
  change (⟦_⟧ : Quotient (finDecoratedSetoid K R)) = ⟦_⟧ ↔ _
  rw [Quotient.eq]
  let eF := F.comapEquivIso (Fintype.equivFin V₁).symm
  let eH := H.comapEquivIso (Fintype.equivFin V₂).symm
  exact ⟨fun ⟨e⟩ ↦ ⟨eF.symm.trans (e.trans eH)⟩, fun ⟨e⟩ ↦ ⟨eF.trans (e.trans eH.symm)⟩⟩

lemma Iso.toClass_eq [Fintype V₁] [Fintype V₂] {F : DecoratedGraph V₁ K R}
    {H : DecoratedGraph V₂ K R} (e : F.Iso H) : F.toClass = H.toClass := toClass_eq_iff.mpr ⟨e⟩

private lemma quotientMk_eq_toClass {n : ℕ} (F : DecoratedGraph (Fin n) K R) :
    (Quotient.mk (finDecoratedSetoid K R) ⟨n, F⟩ : DecoratedGraphClass K R) = F.toClass :=
  Quotient.sound ⟨(F.comapEquivIso (Fintype.equivFin (Fin n)).symm).symm⟩
end ToClass
end DecoratedGraph

namespace DecoratedGraphClass

section Invariants
variable {V : Type*} {K : ℕ} {R : Type u}

/-- Every isomorphism class of finite decorated graphs admits a `Fin n`-indexed representative. -/
theorem exists_rep (c : DecoratedGraphClass K R) :
    ∃ (n : ℕ) (F : DecoratedGraph (Fin n) K R), F.toClass = c :=
  Quotient.inductionOn c fun ⟨n, F⟩ ↦ ⟨n, F, (DecoratedGraph.quotientMk_eq_toClass F).symm⟩

/-- Number of vertices $|V(c)|$ of a decorated graph isomorphism class. -/
def cardVerts (c : DecoratedGraphClass K R) : ℕ :=
  Quotient.liftOn c (fun p ↦ p.1) fun ⟨_, _⟩ ⟨_, _⟩ ⟨e⟩ ↦ by simpa using e.card_eq

@[simp, grind =] lemma cardVerts_toClass [Fintype V] (G : DecoratedGraph V K R) :
    G.toClass.cardVerts = Fintype.card V := by rfl

/-- Number of edges $|E(c)|$ of a decorated graph isomorphism class. -/
noncomputable def cardEdges (c : DecoratedGraphClass K R) : ℕ :=
  Quotient.liftOn c (fun p ↦ p.2.graph.edgeSet.ncard) fun _ _ ⟨e⟩ ↦ e.ncard_edgeSet_eq

@[simp, grind =] lemma cardEdges_toClass [Fintype V] (G : DecoratedGraph V K R) :
    G.toClass.cardEdges = G.graph.edgeSet.ncard :=
  (G.comapEquivIso (Fintype.equivFin V).symm).ncard_edgeSet_eq

lemma cardEdges_toClass_eq_card_edgeFinset [Fintype V] (G : DecoratedGraph V K R)
    [Fintype G.graph.edgeSet] : G.toClass.cardEdges = G.graph.edgeFinset.card := by
  rw [cardEdges_toClass, ← G.graph.coe_edgeFinset, Set.ncard_coe_finset]

/-- Connectivity predicate on `DecoratedGraphClass K R`. -/
def IsConnected (c : DecoratedGraphClass K R) : Prop :=
  Quotient.liftOn c (fun p ↦ p.2.graph.Connected) fun _ _ ⟨e⟩ ↦ propext e.connected_iff

@[simp, grind =] lemma isConnected_toClass_iff [Fintype V] {G : DecoratedGraph V K R} :
    G.toClass.IsConnected ↔ G.graph.Connected :=
  (G.comapEquivIso (Fintype.equivFin V).symm).connected_iff

/-- Every connected decorated graph class has at least one vertex. -/
theorem one_le_cardVerts_of_isConnected {c : DecoratedGraphClass K R} (hc : c.IsConnected) :
    1 ≤ c.cardVerts := by
  obtain ⟨n, F, rfl⟩ := exists_rep c
  exact Fintype.card_pos_iff.mpr (isConnected_toClass_iff.mp hc).nonempty

/-- Predicate that a decorated graph isomorphism class is spanned by $i$ edges. -/
def IsSpannedByEdges (c : DecoratedGraphClass K R) (i : ℕ) : Prop :=
  Quotient.liftOn c (fun p ↦ p.2.IsSpannedByEdges i) fun _ _ ⟨e⟩ ↦ propext e.isSpannedByEdges_iff

@[simp, grind =] lemma isSpannedByEdges_toClass_iff [Fintype V] {G : DecoratedGraph V K R}
    {i : ℕ} : G.toClass.IsSpannedByEdges i ↔ G.IsSpannedByEdges i :=
  (G.comapEquivIso (Fintype.equivFin V).symm).isSpannedByEdges_iff

/-- A decorated graph class spanned by $i$ edges has at most $2i$ vertices. -/
theorem cardVerts_le_two_mul_of_isSpannedByEdges {c : DecoratedGraphClass K R} {i : ℕ}
    (h : c.IsSpannedByEdges i) : c.cardVerts ≤ 2 * i := by
  obtain ⟨n, F, rfl⟩ := exists_rep c
  simpa using F.card_le_two_mul_of_isSpannedByEdges (isSpannedByEdges_toClass_iff.mp h)

/-- A decorated graph class is spanned by $0$ edges if and only if it has $0$ vertices. -/
theorem isSpannedByEdges_zero_iff {c : DecoratedGraphClass K R} :
    c.IsSpannedByEdges 0 ↔ c.cardVerts = 0 := by
  obtain ⟨n, F, rfl⟩ := exists_rep c; simpa using F.isSpannedByEdges_zero_iff

/-- A decorated graph class spanned by $i \ge 1$ edges has at least $2$ vertices. -/
theorem two_le_cardVerts_of_isSpannedByEdges {c : DecoratedGraphClass K R} {i : ℕ}
    (hi : 1 ≤ i) (h : c.IsSpannedByEdges i) : 2 ≤ c.cardVerts := by
  obtain ⟨n, F, rfl⟩ := exists_rep c
  simpa using F.two_le_card_of_isSpannedByEdges hi (isSpannedByEdges_toClass_iff.mp h)

/-- Vertex-local node-weight predicate lifted to `DecoratedGraphClass K R`: every vertex $u$ of a
representative $F$ satisfies $q(a^u(F))$. -/
def AllNodes (q : (Fin K → R) → Prop) (c : DecoratedGraphClass K R) : Prop :=
  Quotient.liftOn c (fun p ↦ ∀ u, q (p.2.nodeWeight u)) fun _ _ ⟨e⟩ ↦
    propext ⟨fun h v ↦ by simpa using h (e.symm v), fun h u ↦ by simpa using h (e u)⟩

@[simp, grind =] lemma allNodes_toClass_iff [Fintype V] {q : (Fin K → R) → Prop}
    {G : DecoratedGraph V K R} : G.toClass.AllNodes q ↔ ∀ u : V, q (G.nodeWeight u) := by
  let e := G.comapEquivIso (Fintype.equivFin V).symm
  refine ⟨fun h v ↦ ?_, fun h u ↦ h (e u)⟩
  have hv := h (e.symm v); rwa [← e.nodeWeight_apply (e.symm v), e.apply_symm_apply] at hv
end Invariants

section Families

/-- Set $\mathcal{G}_i$ of decorated graph classes on exactly $i$ vertices. -/
def vertClassSet (K : ℕ) (R : Type u) (i : ℕ) : Set (DecoratedGraphClass K R) :=
  {c | c.cardVerts = i}
lemma vertClassSet_def (K : ℕ) (R : Type u) (i : ℕ) :
    vertClassSet K R i = {c | c.cardVerts = i} := by rfl
@[simp, grind =] lemma mem_vertClassSet_iff {K : ℕ} {R : Type u} {i : ℕ}
    {c : DecoratedGraphClass K R} : c ∈ vertClassSet K R i ↔ c.cardVerts = i := Iff.rfl

/-- Set $\bar{\mathcal{G}}_i$ of decorated graph classes on at most $i$ vertices. -/
def leVertClassSet (K : ℕ) (R : Type u) (i : ℕ) : Set (DecoratedGraphClass K R) :=
  {c | c.cardVerts ≤ i}
lemma leVertClassSet_def (K : ℕ) (R : Type u) (i : ℕ) :
    leVertClassSet K R i = {c | c.cardVerts ≤ i} := by rfl
@[simp, grind =] lemma mem_leVertClassSet_iff {K : ℕ} {R : Type u} {i : ℕ}
    {c : DecoratedGraphClass K R} : c ∈ leVertClassSet K R i ↔ c.cardVerts ≤ i := Iff.rfl
lemma leVertClassSet_eq_biUnion (K : ℕ) (R : Type u) (i : ℕ) :
    leVertClassSet K R i = ⋃ j ≤ i, vertClassSet K R j := by
  ext c; simp only [mem_leVertClassSet_iff, Set.mem_iUnion, exists_prop, mem_vertClassSet_iff]
  exact ⟨fun h ↦ ⟨c.cardVerts, h, rfl⟩, fun ⟨_, hj, h⟩ ↦ h ▸ hj⟩

/-- Set $\mathcal{G}_{i,\mathrm{conn}}$ of connected decorated graph classes on $i$ vertices. -/
def vertConnClassSet (K : ℕ) (R : Type u) (i : ℕ) : Set (DecoratedGraphClass K R) :=
  {c | c.cardVerts = i ∧ c.IsConnected}
lemma vertConnClassSet_def (K : ℕ) (R : Type u) (i : ℕ) :
    vertConnClassSet K R i = {c | c.cardVerts = i ∧ c.IsConnected} := by rfl
@[simp, grind =] lemma mem_vertConnClassSet_iff {K : ℕ} {R : Type u} {i : ℕ}
    {c : DecoratedGraphClass K R} :
    c ∈ vertConnClassSet K R i ↔ c.cardVerts = i ∧ c.IsConnected := Iff.rfl

/-- Set $\bar{\mathcal{G}}_{i,\mathrm{conn}}$ of connected decorated graph classes on $\le i$
vertices. -/
def leVertConnClassSet (K : ℕ) (R : Type u) (i : ℕ) : Set (DecoratedGraphClass K R) :=
  {c | c.cardVerts ≤ i ∧ c.IsConnected}
lemma leVertConnClassSet_def (K : ℕ) (R : Type u) (i : ℕ) :
    leVertConnClassSet K R i = {c | c.cardVerts ≤ i ∧ c.IsConnected} := by rfl
@[simp, grind =] lemma mem_leVertConnClassSet_iff {K : ℕ} {R : Type u} {i : ℕ}
    {c : DecoratedGraphClass K R} :
    c ∈ leVertConnClassSet K R i ↔ c.cardVerts ≤ i ∧ c.IsConnected := Iff.rfl
lemma leVertConnClassSet_eq_biUnion (K : ℕ) (R : Type u) (i : ℕ) :
    leVertConnClassSet K R i = ⋃ j ≤ i, vertConnClassSet K R j := by
  ext c; simp only [mem_leVertConnClassSet_iff, Set.mem_iUnion, exists_prop,
    mem_vertConnClassSet_iff]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨c.cardVerts, h, rfl, hc⟩, fun ⟨_, hj, heq, hc⟩ ↦ ⟨heq ▸ hj, hc⟩⟩
lemma leVertConnClassSet_subset_leVertClassSet (K : ℕ) (R : Type u) (i : ℕ) :
    leVertConnClassSet K R i ⊆ leVertClassSet K R i := fun _ h ↦ h.1

/-- Set $\mathcal{G}_{i,\mathrm{edge}}$ of decorated graph classes spanned by $i$ edges. -/
def edgeSpanClassSet (K : ℕ) (R : Type u) (i : ℕ) : Set (DecoratedGraphClass K R) :=
  {c | c.IsSpannedByEdges i}
lemma edgeSpanClassSet_def (K : ℕ) (R : Type u) (i : ℕ) :
    edgeSpanClassSet K R i = {c | c.IsSpannedByEdges i} := by rfl
@[simp, grind =] lemma mem_edgeSpanClassSet_iff {K : ℕ} {R : Type u} {i : ℕ}
    {c : DecoratedGraphClass K R} : c ∈ edgeSpanClassSet K R i ↔ c.IsSpannedByEdges i := Iff.rfl
lemma edgeSpanClassSet_subset_leVertClassSet (K : ℕ) (R : Type u) (i : ℕ) :
    edgeSpanClassSet K R i ⊆ leVertClassSet K R (2 * i) :=
  fun _ h ↦ cardVerts_le_two_mul_of_isSpannedByEdges h

/-- Set $\bar{\mathcal{G}}_{i,\mathrm{edge}}$ of classes spanned by $\le i$ edges. -/
def leEdgeSpanClassSet (K : ℕ) (R : Type u) (i : ℕ) : Set (DecoratedGraphClass K R) :=
  {c | ∃ j ≤ i, c.IsSpannedByEdges j}
lemma leEdgeSpanClassSet_def (K : ℕ) (R : Type u) (i : ℕ) :
    leEdgeSpanClassSet K R i = {c | ∃ j ≤ i, c.IsSpannedByEdges j} := by rfl
@[simp, grind =] lemma mem_leEdgeSpanClassSet_iff {K : ℕ} {R : Type u} {i : ℕ}
    {c : DecoratedGraphClass K R} :
    c ∈ leEdgeSpanClassSet K R i ↔ ∃ j ≤ i, c.IsSpannedByEdges j := Iff.rfl
lemma leEdgeSpanClassSet_eq_biUnion (K : ℕ) (R : Type u) (i : ℕ) :
    leEdgeSpanClassSet K R i = ⋃ j ≤ i, edgeSpanClassSet K R j := by
  ext c; simp [mem_leEdgeSpanClassSet_iff]

/-- Set $\mathcal{G}_{i,\mathrm{edge},\mathrm{conn}}$ of connected classes spanned by $i$ edges. -/
def edgeSpanConnClassSet (K : ℕ) (R : Type u) (i : ℕ) : Set (DecoratedGraphClass K R) :=
  {c | c.IsSpannedByEdges i ∧ c.IsConnected}
lemma edgeSpanConnClassSet_def (K : ℕ) (R : Type u) (i : ℕ) :
    edgeSpanConnClassSet K R i = {c | c.IsSpannedByEdges i ∧ c.IsConnected} := by rfl
@[simp, grind =] lemma mem_edgeSpanConnClassSet_iff {K : ℕ} {R : Type u} {i : ℕ}
    {c : DecoratedGraphClass K R} :
    c ∈ edgeSpanConnClassSet K R i ↔ c.IsSpannedByEdges i ∧ c.IsConnected := Iff.rfl

/-- Set $\bar{\mathcal{G}}_{i,\mathrm{edge},\mathrm{conn}}$ of connected classes spanned by $\le i$
edges. -/
def leEdgeSpanConnClassSet (K : ℕ) (R : Type u) (i : ℕ) : Set (DecoratedGraphClass K R) :=
  {c | (∃ j ≤ i, c.IsSpannedByEdges j) ∧ c.IsConnected}
lemma leEdgeSpanConnClassSet_def (K : ℕ) (R : Type u) (i : ℕ) :
    leEdgeSpanConnClassSet K R i = {c | (∃ j ≤ i, c.IsSpannedByEdges j) ∧ c.IsConnected} := by rfl
@[simp, grind =] lemma mem_leEdgeSpanConnClassSet_iff {K : ℕ} {R : Type u} {i : ℕ}
    {c : DecoratedGraphClass K R} :
    c ∈ leEdgeSpanConnClassSet K R i ↔ (∃ j ≤ i, c.IsSpannedByEdges j) ∧ c.IsConnected := Iff.rfl
lemma leEdgeSpanConnClassSet_eq_biUnion (K : ℕ) (R : Type u) (i : ℕ) :
    leEdgeSpanConnClassSet K R i = ⋃ j ≤ i, edgeSpanConnClassSet K R j := by
  ext c; simp only [mem_leEdgeSpanConnClassSet_iff, Set.mem_iUnion, exists_prop,
    mem_edgeSpanConnClassSet_iff]
  exact ⟨fun ⟨⟨j, hj, hsp⟩, hc⟩ ↦ ⟨j, hj, hsp, hc⟩, fun ⟨j, hj, hsp, hc⟩ ↦ ⟨⟨j, hj, hsp⟩, hc⟩⟩
end Families
end DecoratedGraphClass

section UnitDecorated
variable {V₁ V₂ V : Type*}

/-- Trivial $1$-color decoration of a simple graph $G$ with constant node and edge weight $1$. -/
def unitDecorated (G : SimpleGraph V) (R : Type*) [One R] : DecoratedGraph V 1 R where
  graph := G; nodeWeight _ _ := 1; edgeWeight _ _ _ _ := 1; edgeWeight_symm _ _ _ _ := rfl

@[simp] lemma unitDecorated_graph (G : SimpleGraph V) (R : Type*) [One R] :
    (unitDecorated G R).graph = G := by rfl
@[simp] lemma unitDecorated_nodeWeight (G : SimpleGraph V) (R : Type*) [One R] (u : V) (i : Fin 1) :
    (unitDecorated G R).nodeWeight u i = 1 := by rfl
@[simp] lemma unitDecorated_edgeWeight (G : SimpleGraph V) (R : Type*) [One R] (u v : V)
    (i j : Fin 1) : (unitDecorated G R).edgeWeight u v i j = 1 := by rfl
@[simp] lemma unitDecorated_induce (G : SimpleGraph V) (R : Type*) [One R] (U : Set V) :
    (unitDecorated G R).induce U = unitDecorated (G.induce U) R := by rfl

/-- Canonical `PUnit`-valued $1$-color decoration of a simple graph, identifying uncolored finite
graphs with `DecoratedGraph V 1 PUnit`. -/
def punitDecorated (G : SimpleGraph V) : DecoratedGraph V 1 PUnit where
  graph := G; nodeWeight _ _ := PUnit.unit; edgeWeight _ _ _ _ := PUnit.unit
  edgeWeight_symm _ _ _ _ := rfl

@[simp] lemma punitDecorated_graph (G : SimpleGraph V) : (punitDecorated G).graph = G := by rfl
@[simp] lemma punitDecorated_induce (G : SimpleGraph V) (U : Set V) :
    (punitDecorated G).induce U = punitDecorated (G.induce U) := by rfl

/-- Every `PUnit`-weighted $1$-color decorated graph equals `punitDecorated H.graph`. -/
theorem DecoratedGraph.eq_punitDecorated (H : DecoratedGraph V 1 PUnit) :
    H = punitDecorated H.graph :=
  DecoratedGraph.ext rfl (funext fun _ ↦ funext fun _ ↦ rfl)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)

@[simp] lemma punitDecorated_sum [Zero PUnit] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (punitDecorated G₁).sum (punitDecorated G₂) = punitDecorated (G₁ ⊕g G₂) :=
  DecoratedGraph.eq_punitDecorated _

/-- Lift of a simple-graph isomorphism to `unitDecorated`. -/
def isoToUnitDecorated {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    (R : Type*) [One R] : (unitDecorated G₁ R).Iso (unitDecorated G₂ R) where
  toIso := e; mapNodeWeight _ := rfl; mapEdgeWeight _ _ _ := rfl

/-- Lift of a simple-graph isomorphism to `punitDecorated`. -/
def isoToPunitDecorated {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    (punitDecorated G₁).Iso (punitDecorated G₂) where
  toIso := e; mapNodeWeight _ := rfl; mapEdgeWeight _ _ _ := rfl

/-- Color-respecting isomorphism of `unitDecorated` graphs is equivalent to simple-graph
isomorphism. -/
@[simp] theorem nonempty_iso_unitDecorated_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {R : Type*} [One R] :
    Nonempty ((unitDecorated G₁ R).Iso (unitDecorated G₂ R)) ↔ Nonempty (G₁ ≃g G₂) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toIso⟩, fun ⟨e⟩ ↦ ⟨isoToUnitDecorated e R⟩⟩

/-- Color-respecting isomorphism of `punitDecorated` graphs is equivalent to simple-graph
isomorphism. -/
@[simp] theorem nonempty_iso_punitDecorated_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    Nonempty ((punitDecorated G₁).Iso (punitDecorated G₂)) ↔ Nonempty (G₁ ≃g G₂) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toIso⟩, fun ⟨e⟩ ↦ ⟨isoToPunitDecorated e⟩⟩

@[simp] theorem unitDecorated_toClass_eq_iff [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {R : Type u} [One R] :
    (unitDecorated G₁ R).toClass = (unitDecorated G₂ R).toClass ↔ Nonempty (G₁ ≃g G₂) :=
  DecoratedGraph.toClass_eq_iff.trans nonempty_iso_unitDecorated_iff

@[simp] theorem punitDecorated_toClass_eq_iff [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    (punitDecorated G₁).toClass = (punitDecorated G₂).toClass ↔ Nonempty (G₁ ≃g G₂) :=
  DecoratedGraph.toClass_eq_iff.trans nonempty_iso_punitDecorated_iff

/-- Disjoint sum of `unitDecorated` graphs is color-respectingly isomorphic to `unitDecorated` of
`G₁ ⊕g G₂`. -/
def unitDecoratedSumIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (R : Type*)
    [Zero R] [One R] :
    ((unitDecorated G₁ R).sum (unitDecorated G₂ R)).Iso (unitDecorated (G₁ ⊕g G₂) R) where
  toIso := SimpleGraph.Iso.refl
  mapNodeWeight := by rintro (u | v) <;> rfl
  mapEdgeWeight := by
    rintro (u | u) (v | v) hadj
    · rfl
    · exact False.elim (SimpleGraph.not_adj_sum_inl_inr u v hadj)
    · exact False.elim (SimpleGraph.not_adj_sum_inl_inr v u hadj.symm)
    · rfl
end UnitDecorated

end Papers.arxiv_2011_04915
