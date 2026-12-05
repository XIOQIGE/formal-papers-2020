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

public import Papers.arxiv_2011_04915.DecoratedGraph

import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Color-Respecting Isomorphisms, Embeddings, and Spanning Edge Predicates

Color-respecting graph isomorphisms (`DecoratedGraph.Iso`), induced embeddings
(`DecoratedGraph.Embedding`) between $K$-color $R$-weighted decorated graphs, disconnected sum
decompositions, and the spanning-edge predicate `DecoratedGraph.IsSpannedByEdges`.

## Main declarations

* `Papers.arxiv_2011_04915.DecoratedGraph.Iso`,
  `Papers.arxiv_2011_04915.DecoratedGraph.isoSumCompl`,
  `Papers.arxiv_2011_04915.DecoratedGraph.exists_sum_decomp_of_not_connected`,
  `Papers.arxiv_2011_04915.DecoratedGraph.exists_fin_sum_iso_of_not_connected`
* `Papers.arxiv_2011_04915.DecoratedGraph.Embedding`,
  `Papers.arxiv_2011_04915.DecoratedGraph.embeddingEquivSigmaIso`
* `Papers.arxiv_2011_04915.DecoratedGraph.IsSpannedByEdges`,
  `Papers.arxiv_2011_04915.DecoratedGraph.isSpannedByEdges_iff_exists_finset`,
  `Papers.arxiv_2011_04915.DecoratedGraph.card_le_two_mul_of_isSpannedByEdges`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`, Section 2 and
Section 4--5 isomorphism/embedding machinery for decorated graphs).
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph

universe u

namespace DecoratedGraph

section Iso
variable {V₁ V₂ V₃ V₄ V : Type*} {K : ℕ} {R : Type*}

/-- Color-respecting graph isomorphism between decorated graphs $F$ and $H$: a simple-graph
isomorphism $\psi : F.\mathrm{graph} \simeq_g H.\mathrm{graph}$ preserving node weights at all
vertices and edge interaction matrices along all edges of $F$. -/
@[ext]
structure Iso (F : DecoratedGraph V₁ K R) (H : DecoratedGraph V₂ K R) where
  /-- Underlying simple-graph isomorphism $F.\mathrm{graph} \simeq_g H.\mathrm{graph}$. -/
  toIso : F.graph ≃g H.graph
  /-- Preservation of node weight vectors $a^{\psi(u)}(H) = a^u(F)$ for every $u \in V_1$. -/
  mapNodeWeight : ∀ u : V₁, H.nodeWeight (toIso u) = F.nodeWeight u
  /-- Preservation of edge interaction matrices $A^{(\psi(u),\psi(v))}(H) = A^{(u,v)}(F)$ on every
  edge $(u, v) \in E(F)$. -/
  mapEdgeWeight : ∀ ⦃u v : V₁⦄, F.graph.Adj u v →
    H.edgeWeight (toIso u) (toIso v) = F.edgeWeight u v

namespace Iso
variable {F : DecoratedGraph V₁ K R} {G : DecoratedGraph V₂ K R} {H : DecoratedGraph V₃ K R}

/-- Coercion of a color-respecting isomorphism to its underlying vertex map. -/
instance instFunLike : FunLike (F.Iso G) V₁ V₂ where
  coe e := e.toIso
  coe_injective _ _ h := Iso.ext (DFunLike.coe_injective h)

/-- Between finite vertex types, the type of color-respecting isomorphisms is finite. -/
instance instFinite [Finite V₁] [Finite V₂] : Finite (F.Iso G) :=
  Finite.of_injective (fun e : F.Iso G ↦ (e : V₁ → V₂)) DFunLike.coe_injective

@[simp] lemma coe_toIso (e : F.Iso G) : ⇑e.toIso = ⇑e := by rfl

/-- Underlying bijection $V_1 \simeq V_2$ of a color-respecting isomorphism. -/
def toEquiv (e : F.Iso G) : V₁ ≃ V₂ := e.toIso.toEquiv

@[simp] lemma coe_toEquiv (e : F.Iso G) : ⇑e.toEquiv = ⇑e := by rfl
lemma injective (e : F.Iso G) : Function.Injective e := e.toEquiv.injective
lemma surjective (e : F.Iso G) : Function.Surjective e := e.toEquiv.surjective
lemma bijective (e : F.Iso G) : Function.Bijective e := e.toEquiv.bijective

@[simp, grind =] lemma adj_iff (e : F.Iso G) {u v : V₁} :
    G.graph.Adj (e u) (e v) ↔ F.graph.Adj u v := e.toIso.map_adj_iff

@[simp, grind =] lemma nodeWeight_apply (e : F.Iso G) (u : V₁) :
    G.nodeWeight (e u) = F.nodeWeight u := e.mapNodeWeight u

@[simp] lemma edgeWeight_apply (e : F.Iso G) {u v : V₁} (h : F.graph.Adj u v) :
    G.edgeWeight (e u) (e v) = F.edgeWeight u v := e.mapEdgeWeight h

/-- Identity color-respecting isomorphism on a decorated graph. -/
def refl (F : DecoratedGraph V K R) : F.Iso F where
  toIso := SimpleGraph.Iso.refl; mapNodeWeight _ := rfl; mapEdgeWeight _ _ _ := rfl

@[simp] lemma toIso_refl (F : DecoratedGraph V K R) : (Iso.refl F).toIso = .refl := by rfl
@[simp, grind =] lemma refl_apply (F : DecoratedGraph V K R) (u : V) : Iso.refl F u = u := by rfl

/-- Inverse of a color-respecting graph isomorphism. -/
def symm (e : F.Iso G) : G.Iso F where
  toIso := e.toIso.symm
  mapNodeWeight v := by simpa using (e.mapNodeWeight (e.toIso.symm v)).symm
  mapEdgeWeight {_ _} hadj := by
    simpa using (e.mapEdgeWeight (e.toIso.symm.map_adj_iff.mpr hadj)).symm

@[simp] lemma toIso_symm (e : F.Iso G) : e.symm.toIso = e.toIso.symm := by rfl
@[simp] lemma symm_toEquiv (e : F.Iso G) : e.symm.toEquiv = e.toEquiv.symm := by rfl
@[simp] lemma coe_toEquiv_symm (e : F.Iso G) : ⇑e.toEquiv.symm = ⇑e.symm := by rfl
@[simp, grind =] lemma symm_apply_apply (e : F.Iso G) (u : V₁) : e.symm (e u) = u :=
  e.toEquiv.symm_apply_apply u
@[simp, grind =] lemma apply_symm_apply (e : F.Iso G) (v : V₂) : e (e.symm v) = v :=
  e.toEquiv.apply_symm_apply v

/-- Composition of color-respecting graph isomorphisms in diagram order. -/
def trans (e₁ : F.Iso G) (e₂ : G.Iso H) : F.Iso H where
  toIso := e₁.toIso.trans e₂.toIso
  mapNodeWeight u := (e₂.mapNodeWeight (e₁ u)).trans (e₁.mapNodeWeight u)
  mapEdgeWeight {_ _} hadj :=
    (e₂.mapEdgeWeight (e₁.adj_iff.mpr hadj)).trans (e₁.mapEdgeWeight hadj)

@[simp] lemma toIso_trans (e₁ : F.Iso G) (e₂ : G.Iso H) :
    (e₁.trans e₂).toIso = e₁.toIso.trans e₂.toIso := by rfl
@[simp, grind =] lemma trans_apply (e₁ : F.Iso G) (e₂ : G.Iso H) (u : V₁) :
    e₁.trans e₂ u = e₂ (e₁ u) := by rfl

/-- Isomorphic finite decorated graphs have the same number of vertices. -/
theorem card_eq [Fintype V₁] [Fintype V₂] (e : F.Iso G) :
    Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr e.toEquiv

/-- Isomorphic decorated graphs have the same `Set.ncard` of edges. -/
theorem ncard_edgeSet_eq (e : F.Iso G) : F.graph.edgeSet.ncard = G.graph.edgeSet.ncard :=
  congrArg ENat.toNat (Set.encard_congr e.toIso.mapEdgeSet)

/-- Isomorphic decorated graphs with finite edge sets have the same number of edges. -/
theorem card_edgeFinset_eq [Fintype F.graph.edgeSet] [Fintype G.graph.edgeSet] (e : F.Iso G) :
    F.graph.edgeFinset.card = G.graph.edgeFinset.card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, F.graph.coe_edgeFinset,
    G.graph.coe_edgeFinset, e.ncard_edgeSet_eq]

/-- Color-respecting isomorphisms preserve graph connectivity. -/
theorem connected_iff (e : F.Iso G) : F.graph.Connected ↔ G.graph.Connected := e.toIso.connected_iff

/-- Color-respecting isomorphisms preserve the partition function $Z(\cdot)$. -/
theorem partitionFun_eq [Fintype V₁] [Fintype V₂] [CommSemiring R] (e : F.Iso G) :
    F.partitionFun = G.partitionFun := by
  classical
  rw [F.partitionFun_eq_sum, G.partitionFun_eq_sum,
    ← Equiv.sum_comp (Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K)))]
  refine Fintype.sum_congr _ _ fun ψ ↦ ?_
  set φ : V₂ → Fin K := Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K)) ψ
  have hφ : ∀ u : V₁, φ (e u) = ψ u := fun u ↦ congrArg ψ (e.toEquiv.symm_apply_apply u)
  rw [F.homWeight_eq_prod_edgeFinset, G.homWeight_eq_prod_edgeFinset]; congr 1
  · rw [← Equiv.prod_comp e.toEquiv]
    exact Fintype.prod_congr _ _ fun u ↦ by rw [coe_toEquiv, e.nodeWeight_apply, hφ u]
  · refine Finset.prod_bij (fun ed _ ↦ Sym2.map e ed)
      (fun _ hed ↦ G.graph.mem_edgeFinset.mpr
        (e.toIso.map_mem_edgeSet_iff.mpr (F.graph.mem_edgeFinset.mp hed)))
      (fun _ _ _ _ hmap ↦ Sym2.map.injective e.injective hmap)
      (fun ed hed ↦ ⟨Sym2.map e.symm ed, F.graph.mem_edgeFinset.mpr
        (e.symm.toIso.map_mem_edgeSet_iff.mpr (G.graph.mem_edgeFinset.mp hed)),
        by induction ed using Sym2.ind with | _ _ _ => simp⟩) fun ed hed ↦ ?_
    have hadj := F.graph.mem_edgeFinset.mp hed
    induction ed using Sym2.ind with | _ u v =>
      simp only [Sym2.map_mk, edgeFactor_mk]
      rw [e.edgeWeight_apply (F.graph.mem_edgeSet.mp hadj), hφ u, hφ v]

/-- Disjoint sum of two color-respecting isomorphisms. -/
def sumCongr [Zero R] {F₁ : DecoratedGraph V₁ K R} {H₁ : DecoratedGraph V₂ K R}
    {F₂ : DecoratedGraph V₃ K R} {H₂ : DecoratedGraph V₄ K R}
    (e₁ : F₁.Iso H₁) (e₂ : F₂.Iso H₂) : (F₁.sum F₂).Iso (H₁.sum H₂) where
  toIso := { toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv,
             map_rel_iff' := by rintro (u | u) (v | v) <;> simp [e₁.adj_iff, e₂.adj_iff] }
  mapNodeWeight := by rintro (u | u); exacts [e₁.nodeWeight_apply u, e₂.nodeWeight_apply u]
  mapEdgeWeight := by
    rintro (u | u) (v | v) hadj
    · exact e₁.edgeWeight_apply (SimpleGraph.sum_adj_inl.mp hadj)
    · exact False.elim (SimpleGraph.not_adj_sum_inl_inr u v hadj)
    · exact False.elim (SimpleGraph.not_adj_sum_inl_inr v u hadj.symm)
    · exact e₂.edgeWeight_apply (SimpleGraph.sum_adj_inr.mp hadj)

/-- Restriction of $e : F \simeq G$ to an induced subgraph $U$ and its image $e '' U$. -/
def induceIso (e : F.Iso G) (U : Set V₁) : (F.induce U).Iso (G.induce (e '' U)) where
  toIso := e.toIso.induce (e.injective.injOn.bijOn_image (s := U))
  mapNodeWeight u := e.nodeWeight_apply u.1; mapEdgeWeight {_ _} hadj := e.edgeWeight_apply hadj

@[simp] lemma coe_induceIso_apply (e : F.Iso G) (U : Set V₁) (u : U) :
    (e.induceIso U u : V₂) = e u.1 := by rfl
end Iso

/-- Pullback of a decorated graph along a vertex equivalence $e : V_1 \simeq V_2$. -/
def comapEquiv (e : V₁ ≃ V₂) (H : DecoratedGraph V₂ K R) : DecoratedGraph V₁ K R where
  graph := H.graph.comap e; nodeWeight u := H.nodeWeight (e u)
  edgeWeight u v := H.edgeWeight (e u) (e v); edgeWeight_symm u v := H.edgeWeight_symm (e u) (e v)

@[simp] lemma comapEquiv_graph (e : V₁ ≃ V₂) (H : DecoratedGraph V₂ K R) :
    (H.comapEquiv e).graph = H.graph.comap e := by rfl
@[simp] lemma comapEquiv_nodeWeight (e : V₁ ≃ V₂) (H : DecoratedGraph V₂ K R) (u : V₁) :
    (H.comapEquiv e).nodeWeight u = H.nodeWeight (e u) := by rfl
@[simp] lemma comapEquiv_edgeWeight (e : V₁ ≃ V₂) (H : DecoratedGraph V₂ K R) (u v : V₁) :
    (H.comapEquiv e).edgeWeight u v = H.edgeWeight (e u) (e v) := by rfl

/-- Canonical color-respecting isomorphism `(H.comapEquiv e).Iso H`. -/
def comapEquivIso (e : V₁ ≃ V₂) (H : DecoratedGraph V₂ K R) : (H.comapEquiv e).Iso H where
  toIso := SimpleGraph.Iso.comap e H.graph; mapNodeWeight _ := rfl; mapEdgeWeight _ _ _ := rfl

@[simp] lemma comapEquivIso_apply (e : V₁ ≃ V₂) (H : DecoratedGraph V₂ K R) (u : V₁) :
    H.comapEquivIso e u = e u := by rfl

/-- Color-respecting isomorphism between induced subgraphs on equal vertex sets. -/
def induceEqIso (H : DecoratedGraph V K R) {U₁ U₂ : Set V} (h : U₁ = U₂) :
    (H.induce U₁).Iso (H.induce U₂) := h ▸ Iso.refl (H.induce U₁)

@[simp] lemma coe_induceEqIso_apply (H : DecoratedGraph V K R) {U₁ U₂ : Set V} (h : U₁ = U₂)
    (u : U₁) : (H.induceEqIso h u : V) = u.1 := by subst h; rfl

/-- Color-respecting isomorphism `(H.induce Set.univ).Iso H`. -/
def induceUnivIso (H : DecoratedGraph V K R) : (H.induce Set.univ).Iso H where
  toIso := { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  mapNodeWeight _ := rfl; mapEdgeWeight _ _ _ := rfl

/-- Transitivity of `DecoratedGraph.induce`: inducing on $S \subseteq U \subseteq V$ is
color-respectingly isomorphic to inducing directly on `Subtype.val '' S`. -/
noncomputable def induceInduceIso (H : DecoratedGraph V K R) (U : Set V) (S : Set U) :
    ((H.induce U).induce S).Iso (H.induce (Subtype.val '' S)) where
  toIso := { toEquiv := Equiv.Set.image Subtype.val S Subtype.val_injective, map_rel_iff' := .rfl }
  mapNodeWeight _ := rfl; mapEdgeWeight _ _ _ := rfl

@[simp] lemma coe_induceInduceIso_apply (H : DecoratedGraph V K R) (U : Set V) (S : Set U)
    (s : S) : (H.induceInduceIso U S s : V) = s.1.1 := by rfl

/-- When $U \subseteq V$ has no edges crossing to $U^c$, $H$ is color-respectingly isomorphic to
$(H|_U) \oplus (H|_{U^c})$ regardless of non-edge interaction entries. -/
noncomputable def isoSumCompl [Zero R] (H : DecoratedGraph V K R) {U : Set V}
    (hcross : ∀ u ∈ U, ∀ v ∉ U, ¬ H.graph.Adj u v) :
    ((H.induce U).sum (H.induce Uᶜ)).Iso H := by
  classical
  exact
    { toIso :=
        { toEquiv := Equiv.Set.sumCompl U
          map_rel_iff' := by
            rintro (u | u) (v | v)
            · exact Iff.rfl
            · simp only [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr]
              exact ⟨fun hadj ↦ False.elim (hcross u.1 u.2 v.1 v.2 hadj),
                fun hadj ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr u v hadj)⟩
            · simp only [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl]
              exact ⟨fun hadj ↦ False.elim (hcross v.1 v.2 u.1 u.2 hadj.symm),
                fun hadj ↦ False.elim (SimpleGraph.not_adj_sum_inl_inr v u hadj.symm)⟩
            · exact Iff.rfl }
      mapNodeWeight := by rintro (u | u) <;> rfl
      mapEdgeWeight := by
        rintro (u | u) (v | v) hadj
        · rfl
        · exact False.elim (SimpleGraph.not_adj_sum_inl_inr u v hadj)
        · exact False.elim (SimpleGraph.not_adj_sum_inl_inr v u hadj.symm)
        · rfl }

/-- Every finite nonempty disconnected decorated graph splits along a nonempty proper clopen vertex
subset $U \subseteq V$ into $(H|_U) \oplus (H|_{U^c})$. -/
theorem exists_sum_decomp_of_not_connected [Fintype V] [Nonempty V] [Zero R]
    (H : DecoratedGraph V K R) (hnc : ¬ H.graph.Connected) :
    ∃ U : Set V, U.Nonempty ∧ Uᶜ.Nonempty ∧ U.ncard < Fintype.card V ∧ Uᶜ.ncard < Fintype.card V ∧
      (∀ u ∈ U, ∀ v ∉ U, ¬ H.graph.Adj u v) ∧
      Nonempty (((H.induce U).sum (H.induce Uᶜ)).Iso H) := by
  have hnp : ¬ H.graph.Preconnected := fun hp ↦ hnc ⟨hp⟩
  rw [SimpleGraph.Preconnected] at hnp; push Not at hnp
  obtain ⟨u₀, v₀, hnr⟩ := hnp
  set U : Set V := {w : V | H.graph.Reachable u₀ w}
  have hUne : U.Nonempty := ⟨u₀, SimpleGraph.Reachable.refl u₀⟩
  have hUcne : Uᶜ.Nonempty := ⟨v₀, hnr⟩
  have hcross : ∀ u ∈ U, ∀ v ∉ U, ¬ H.graph.Adj u v :=
    fun _ hu _ hv hadj ↦ hv (hu.trans hadj.reachable)
  have hsum : U.ncard + Uᶜ.ncard = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl U
  have hposU : 0 < U.ncard := (Set.ncard_pos (Set.toFinite U)).mpr hUne
  have hposUc : 0 < Uᶜ.ncard := (Set.ncard_pos (Set.toFinite Uᶜ)).mpr hUcne
  exact ⟨U, hUne, hUcne, by omega, by omega, hcross, ⟨H.isoSumCompl hcross⟩⟩

/-- Every finite nonempty disconnected decorated graph is color-respectingly isomorphic to a
disjoint sum $H_1 \oplus H_2$ of nonempty `Fin`-indexed decorated graphs of strictly smaller vertex
cardinalities. -/
theorem exists_fin_sum_iso_of_not_connected [Fintype V] [Nonempty V] [Zero R]
    (H : DecoratedGraph V K R) (hnc : ¬ H.graph.Connected) :
    ∃ (n₁ n₂ : ℕ) (H₁ : DecoratedGraph (Fin n₁) K R) (H₂ : DecoratedGraph (Fin n₂) K R),
      1 ≤ n₁ ∧ 1 ≤ n₂ ∧ n₁ < Fintype.card V ∧ n₂ < Fintype.card V ∧
      Nonempty ((H₁.sum H₂).Iso H) := by
  classical
  obtain ⟨U, hUne, hUcne, hlt₁, hlt₂, hcross, -⟩ := H.exists_sum_decomp_of_not_connected hnc
  set n₁ := Fintype.card U; set n₂ := Fintype.card ↥(Uᶜ)
  have hn₁_eq : U.ncard = n₁ := (Set.ncard_eq_toFinset_card' U).trans (Set.toFinset_card U)
  have hn₂_eq : Uᶜ.ncard = n₂ := (Set.ncard_eq_toFinset_card' Uᶜ).trans (Set.toFinset_card Uᶜ)
  let H₁ : DecoratedGraph (Fin n₁) K R := (H.induce U).comapEquiv (Fintype.equivFin U).symm
  let H₂ : DecoratedGraph (Fin n₂) K R := (H.induce Uᶜ).comapEquiv (Fintype.equivFin ↥(Uᶜ)).symm
  exact ⟨n₁, n₂, H₁, H₂, hn₁_eq ▸ (Set.ncard_pos (Set.toFinite U)).mpr hUne,
    hn₂_eq ▸ (Set.ncard_pos (Set.toFinite Uᶜ)).mpr hUcne, hn₁_eq ▸ hlt₁, hn₂_eq ▸ hlt₂,
    ⟨(Iso.sumCongr ((H.induce U).comapEquivIso _) ((H.induce Uᶜ).comapEquivIso _)).trans
      (H.isoSumCompl hcross)⟩⟩
end Iso

section Embedding
variable {V₁ V₂ V₃ V : Type*} {K : ℕ} {R : Type*}

/-- Color-respecting induced graph embedding $F \hookrightarrow H$: an induced simple-graph
embedding preserving node weights everywhere and edge interaction matrices along edges of $F$. -/
@[ext]
structure Embedding (F : DecoratedGraph V₁ K R) (H : DecoratedGraph V₂ K R) where
  /-- Underlying induced simple-graph embedding between `F.graph` and `H.graph`. -/
  toEmbedding : F.graph ↪g H.graph
  /-- Preservation of node weight vectors $a^{\psi(u)}(H) = a^u(F)$ for every $u \in V_1$. -/
  mapNodeWeight : ∀ u : V₁, H.nodeWeight (toEmbedding u) = F.nodeWeight u
  /-- Preservation of edge interaction matrices $A^{(\psi(u),\psi(v))}(H) = A^{(u,v)}(F)$ on every
  edge $(u, v) \in E(F)$. -/
  mapEdgeWeight : ∀ ⦃u v : V₁⦄, F.graph.Adj u v →
    H.edgeWeight (toEmbedding u) (toEmbedding v) = F.edgeWeight u v

namespace Embedding
variable {F : DecoratedGraph V₁ K R} {G : DecoratedGraph V₂ K R} {H : DecoratedGraph V₃ K R}

/-- Coercion of a color-respecting induced embedding to its underlying vertex map. -/
instance instFunLike : FunLike (F.Embedding G) V₁ V₂ where
  coe f := f.toEmbedding
  coe_injective _ _ h := Embedding.ext (DFunLike.coe_injective h)

/-- Between finite vertex types, the type of color-respecting embeddings is finite. -/
instance instFinite [Finite V₁] [Finite V₂] : Finite (F.Embedding G) :=
  Finite.of_injective (fun f : F.Embedding G ↦ (f : V₁ → V₂)) DFunLike.coe_injective

@[simp] lemma coe_toEmbedding (f : F.Embedding G) : ⇑f.toEmbedding = ⇑f := by rfl
lemma injective (f : F.Embedding G) : Function.Injective f := f.toEmbedding.injective

@[simp, grind =] lemma adj_iff (f : F.Embedding G) {u v : V₁} :
    G.graph.Adj (f u) (f v) ↔ F.graph.Adj u v := f.toEmbedding.map_adj_iff

@[simp, grind =] lemma nodeWeight_apply (f : F.Embedding G) (u : V₁) :
    G.nodeWeight (f u) = F.nodeWeight u := f.mapNodeWeight u

@[simp] lemma edgeWeight_apply (f : F.Embedding G) {u v : V₁} (h : F.graph.Adj u v) :
    G.edgeWeight (f u) (f v) = F.edgeWeight u v := f.mapEdgeWeight h

/-- Identity color-respecting embedding on a decorated graph. -/
def refl (F : DecoratedGraph V K R) : F.Embedding F where
  toEmbedding := SimpleGraph.Embedding.refl; mapNodeWeight _ := rfl; mapEdgeWeight _ _ _ := rfl

@[simp, grind =] lemma refl_apply (F : DecoratedGraph V K R) (u : V) :
    Embedding.refl F u = u := by rfl

/-- Composition of color-respecting embeddings $(G \hookrightarrow H) \to (F \hookrightarrow G) \to
(F \hookrightarrow H)$. -/
def comp (g : G.Embedding H) (f : F.Embedding G) : F.Embedding H where
  toEmbedding := g.toEmbedding.comp f.toEmbedding
  mapNodeWeight u := (g.mapNodeWeight (f u)).trans (f.mapNodeWeight u)
  mapEdgeWeight {_ _} hadj := (g.mapEdgeWeight (f.adj_iff.mpr hadj)).trans (f.mapEdgeWeight hadj)

@[simp, grind =] lemma comp_apply (g : G.Embedding H) (f : F.Embedding G) (u : V₁) :
    g.comp f u = g (f u) := by rfl

/-- Canonical inclusion embedding `(H.induce U).Embedding H`. -/
def induce (H : DecoratedGraph V K R) (U : Set V) : (H.induce U).Embedding H where
  toEmbedding := SimpleGraph.Embedding.induce U; mapNodeWeight _ := rfl; mapEdgeWeight _ _ _ := rfl

@[simp, grind =] lemma induce_apply (H : DecoratedGraph V K R) (U : Set V) (u : U) :
    Embedding.induce H U u = u.1 := by rfl

/-- A color-respecting embedding restricts to a color-respecting isomorphism onto the subgraph
induced by its range. -/
noncomputable def isoInduceRange (f : F.Embedding G) : F.Iso (G.induce (Set.range f)) where
  toIso := f.toEmbedding.isoInduceRange
  mapNodeWeight u := f.nodeWeight_apply u; mapEdgeWeight {_ _} hadj := f.edgeWeight_apply hadj

@[simp] lemma coe_isoInduceRange_apply (f : F.Embedding G) (u : V₁) :
    (f.isoInduceRange u : V₂) = f u := by rfl

/-- A color-respecting isomorphism onto an induced subgraph `G.induce U` yields a color-respecting
embedding into `G`. -/
def ofIsoInduce {U : Set V₂} (e : F.Iso (G.induce U)) : F.Embedding G where
  toEmbedding := (SimpleGraph.Embedding.induce U).comp e.toIso.toEmbedding
  mapNodeWeight u := e.nodeWeight_apply u; mapEdgeWeight {_ _} hadj := e.edgeWeight_apply hadj

@[simp, grind =] lemma ofIsoInduce_apply {U : Set V₂} (e : F.Iso (G.induce U)) (u : V₁) :
    ofIsoInduce e u = (e u : V₂) := by rfl

@[simp] lemma range_ofIsoInduce {U : Set V₂} (e : F.Iso (G.induce U)) :
    Set.range (ofIsoInduce e) = U := by
  ext v; refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩

@[simp] lemma ofIsoInduce_isoInduceRange (f : F.Embedding G) :
    ofIsoInduce f.isoInduceRange = f := by ext u; rfl
end Embedding

/-- Every color-respecting isomorphism induces a color-respecting embedding. -/
def Iso.toEmbedding {F : DecoratedGraph V₁ K R} {G : DecoratedGraph V₂ K R} (e : F.Iso G) :
    F.Embedding G where
  toEmbedding := e.toIso.toEmbedding; mapNodeWeight := e.mapNodeWeight
  mapEdgeWeight := e.mapEdgeWeight

@[simp, grind =] lemma Iso.toEmbedding_apply {F : DecoratedGraph V₁ K R}
    {G : DecoratedGraph V₂ K R} (e : F.Iso G) (u : V₁) : e.toEmbedding u = e u := by rfl

lemma sigmaIso_ext {F : DecoratedGraph V₁ K R} {H : DecoratedGraph V₂ K R}
    {U₁ U₂ : Set V₂} {e₁ : F.Iso (H.induce U₁)} {e₂ : F.Iso (H.induce U₂)} (hU : U₁ = U₂)
    (he : ∀ u : V₁, (e₁ u : V₂) = (e₂ u : V₂)) :
    (⟨U₁, e₁⟩ : Σ U : Set V₂, F.Iso (H.induce U)) = ⟨U₂, e₂⟩ := by
  subst hU; congr 1; exact DFunLike.ext e₁ e₂ fun u ↦ Subtype.ext (he u)

/-- Canonical equivalence between color-respecting embeddings $F \hookrightarrow H$ and pairs
$(U, e)$ of a vertex subset $U \subseteq V_2$ and an isomorphism $e : F \simeq H|_U$. -/
noncomputable def embeddingEquivSigmaIso (F : DecoratedGraph V₁ K R)
    (H : DecoratedGraph V₂ K R) :
    F.Embedding H ≃ Σ U : Set V₂, F.Iso (H.induce U) where
  toFun f := ⟨Set.range f, f.isoInduceRange⟩
  invFun p := Embedding.ofIsoInduce p.2
  left_inv f := f.ofIsoInduce_isoInduceRange
  right_inv := fun ⟨_, e⟩ ↦ sigmaIso_ext (Embedding.range_ofIsoInduce e) fun _ ↦ rfl
end Embedding

section SpanningEdges
variable {V₁ V₂ V : Type*} {K : ℕ} {R : Type*}

/-- Predicate that a decorated graph $G$ is spanned by an $i$-edge subset
$E' \subseteq E(G)$, meaning $|E'| = i$ and every vertex of $G$ lies in some edge of $E'$. -/
def IsSpannedByEdges (G : DecoratedGraph V K R) (i : ℕ) : Prop :=
  ∃ E' ⊆ G.graph.edgeSet, E'.ncard = i ∧ ∀ u : V, ∃ ed ∈ E', u ∈ ed

lemma isSpannedByEdges_def (G : DecoratedGraph V K R) (i : ℕ) :
    G.IsSpannedByEdges i =
      (∃ E' ⊆ G.graph.edgeSet, E'.ncard = i ∧ ∀ u : V, ∃ ed ∈ E', u ∈ ed) := by rfl

/-- Finset characterization of `DecoratedGraph.IsSpannedByEdges` using `G.graph.edgeFinset`. -/
theorem isSpannedByEdges_iff_exists_finset (G : DecoratedGraph V K R)
    [Fintype G.graph.edgeSet] (i : ℕ) :
    G.IsSpannedByEdges i ↔
      ∃ E' : Finset (Sym2 V), E' ⊆ G.graph.edgeFinset ∧ E'.card = i ∧
        ∀ u : V, ∃ ed ∈ E', u ∈ ed := by
  refine ⟨fun ⟨E', hsub, hcard, hspan⟩ ↦ ?_, fun ⟨E', hsub, hcard, hspan⟩ ↦ ?_⟩
  · have hfin : E'.Finite := (Set.toFinite G.graph.edgeSet).subset hsub
    refine ⟨hfin.toFinset, fun ed hed ↦ G.graph.mem_edgeFinset.mpr
      (hsub (hfin.mem_toFinset.mp hed)),
      by rw [← Set.ncard_eq_toFinset_card E' hfin, hcard], fun u ↦ ?_⟩
    obtain ⟨ed, hed, hu⟩ := hspan u; exact ⟨ed, hfin.mem_toFinset.mpr hed, hu⟩
  · refine ⟨(E' : Set (Sym2 V)), fun ed hed ↦ G.graph.mem_edgeFinset.mp (hsub hed),
      by rw [Set.ncard_coe_finset, hcard], fun u ↦ ?_⟩
    obtain ⟨ed, hed, hu⟩ := hspan u; exact ⟨ed, hed, hu⟩

private lemma Iso.isSpannedByEdges_imp {F : DecoratedGraph V₁ K R}
    {H : DecoratedGraph V₂ K R} (e : F.Iso H) {i : ℕ} (h : F.IsSpannedByEdges i) :
    H.IsSpannedByEdges i := by
  obtain ⟨E', hsub, hcard, hspan⟩ := h
  refine ⟨Sym2.map e '' E', ?_,
    by rw [Set.ncard_image_of_injective E' (Sym2.map.injective e.injective), hcard], fun v ↦ ?_⟩
  · rintro _ ⟨ed, hed, rfl⟩; exact e.toIso.map_mem_edgeSet_iff.mpr (hsub hed)
  · obtain ⟨ed, hed, hmem⟩ := hspan (e.symm v)
    refine ⟨Sym2.map e ed, ⟨ed, hed, rfl⟩, ?_⟩
    induction ed using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hmem ⊢
      rcases hmem with h1 | h2
      · left; rw [← h1, e.apply_symm_apply]
      · right; rw [← h2, e.apply_symm_apply]

/-- Color-respecting isomorphisms preserve `IsSpannedByEdges`. -/
theorem Iso.isSpannedByEdges_iff {F : DecoratedGraph V₁ K R}
    {H : DecoratedGraph V₂ K R} (e : F.Iso H) {i : ℕ} :
    F.IsSpannedByEdges i ↔ H.IsSpannedByEdges i :=
  ⟨e.isSpannedByEdges_imp, e.symm.isSpannedByEdges_imp⟩

/-- A finite decorated graph spanned by $i$ edges has at most $2i$ vertices. -/
theorem card_le_two_mul_of_isSpannedByEdges [Fintype V] {G : DecoratedGraph V K R} {i : ℕ}
    (h : G.IsSpannedByEdges i) : Fintype.card V ≤ 2 * i := by
  classical
  obtain ⟨E', -, hcard, hspan⟩ := (G.isSpannedByEdges_iff_exists_finset i).mp h
  let verts (ed : Sym2 V) : Finset V := Finset.univ.filter (· ∈ ed)
  have hsub : (Finset.univ : Finset V) ⊆ E'.biUnion verts := fun u _ ↦ by
    obtain ⟨ed, hed, hu⟩ := hspan u
    exact Finset.mem_biUnion.mpr ⟨ed, hed, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hdeg : ∀ ed ∈ E', (verts ed).card ≤ 2 := fun ed _ ↦ by
    induction ed using Sym2.ind with | _ a b =>
      have hv : verts s(a, b) ⊆ {a, b} := fun u hu ↦ by
        rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
      exact (Finset.card_le_card hv).trans Finset.card_le_two
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ (E'.biUnion verts).card := Finset.card_le_card hsub
    _ ≤ ∑ ed ∈ E', (verts ed).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ E', 2 := Finset.sum_le_sum hdeg
    _ = 2 * i := by rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]

/-- A finite decorated graph is spanned by $0$ edges if and only if its vertex set is empty. -/
theorem isSpannedByEdges_zero_iff [Fintype V] {G : DecoratedGraph V K R} :
    G.IsSpannedByEdges 0 ↔ Fintype.card V = 0 := by
  refine ⟨fun h ↦ Nat.eq_zero_of_le_zero (G.card_le_two_mul_of_isSpannedByEdges h), fun h0 ↦ ?_⟩
  have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
  exact ⟨∅, Set.empty_subset _, Set.ncard_empty _, fun u ↦ hempty.elim u⟩

/-- A finite decorated graph spanned by $i \ge 1$ edges has at least $2$ vertices. -/
theorem two_le_card_of_isSpannedByEdges [Fintype V] {G : DecoratedGraph V K R} {i : ℕ}
    (hi : 1 ≤ i) (h : G.IsSpannedByEdges i) : 2 ≤ Fintype.card V := by
  obtain ⟨E', hsub, hcard, -⟩ := h
  obtain ⟨ed, hed⟩ := Set.nonempty_of_ncard_ne_zero (s := E') (by omega)
  have hadj := hsub hed
  induction ed using Sym2.ind with | _ u v =>
    exact Fintype.one_lt_card_iff.mpr ⟨u, v, G.graph.ne_of_adj (G.graph.mem_edgeSet.mp hadj)⟩
end SpanningEdges
end DecoratedGraph

end Papers.arxiv_2011_04915
