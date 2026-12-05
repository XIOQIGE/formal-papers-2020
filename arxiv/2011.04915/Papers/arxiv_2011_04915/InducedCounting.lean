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

public import PaperLib.Combinatorics.ErdosHajnal.KleitmanWinston
public import Papers.arxiv_2011_04915.DecoratedGraphClass

import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Induced Subgraph Counting and Spanning-Tuple Product Linearization

Induced decorated subgraph counts (`DecoratedGraph.indCount`, `DecoratedGraphClass.indCount`),
uncolored independent-set count bridge to PaperLib's `SimpleGraph.indepSetCount`, the master
fiber-sum identity for finitely supported sums over `DecoratedGraphClass`, connected additivity
across disjoint unions, and spanning-tuple linearization of products of induced counts (Lemma 4.1).

## Main declarations

* `Papers.arxiv_2011_04915.DecoratedGraph.indCount`,
  `Papers.arxiv_2011_04915.DecoratedGraph.indepSetCount_eq_indCount_unitDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.indepSetCount_eq_indCount_punitDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.indCount_sum_of_connected`
* `Papers.arxiv_2011_04915.DecoratedGraphClass.indCount`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.finsum_mem_mul_indCount_eq_sdiff_singleton_add`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.indCount_sum_of_isConnected`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.finsum_mem_mul_indCount_sum_of_isConnected`
* `Papers.arxiv_2011_04915.DecoratedGraphClass.indProdCoeff`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.prod_indCount_eq_finsum`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.prod_cast_indCount_eq_finsum`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.spanningTupleWeight`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.prod_finsum_mul_indCount_eq_finsum`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `eq:Sum-Ind-connected` — `DecoratedGraph.indCount_sum_of_connected`,
  `DecoratedGraphClass.indCount_sum_of_isConnected`,
  `DecoratedGraphClass.finsum_mem_mul_indCount_sum_of_isConnected`
* `lemma:Ind-product`, `eq:Ind-product` — `DecoratedGraphClass.indProdCoeff`,
  `DecoratedGraphClass.prod_indCount_eq_finsum`, `DecoratedGraphClass.prod_cast_indCount_eq_finsum`,
  `DecoratedGraphClass.spanningTupleWeight`,
  `DecoratedGraphClass.prod_finsum_mul_indCount_eq_finsum`
* `eq:au-in-H-normalized` — `DecoratedGraphClass.allNodes_of_spanningTupleWeight_ne_zero`,
  `DecoratedGraphClass.nodeWeight_of_spanningTupleWeight_toClass_ne_zero`
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph

universe u

namespace DecoratedGraph
section IndCount
variable {V₁ V₂ V₁' V₂' V : Type*} {K : ℕ} {R : Type*}

/-- Number $\mathrm{Ind}(F, H)$ of vertex subsets $U \subseteq V_2$ whose induced decorated
subgraph in $H$ is color-respectingly isomorphic to $F$. -/
noncomputable def indCount [Fintype V₂] (F : DecoratedGraph V₁ K R)
    (H : DecoratedGraph V₂ K R) : ℕ := by
  classical
  exact (Finset.univ.filter fun U : Finset V₂ ↦ Nonempty (F.Iso (H.induce (U : Set V₂)))).card

lemma indCount_def [Fintype V₂] (F : DecoratedGraph V₁ K R)
    (H : DecoratedGraph V₂ K R) :
    F.indCount H = Nat.card {U : Set V₂ // Nonempty (F.Iso (H.induce U))} := by
  classical
  unfold indCount; rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun U ↦ ⟨(U.1 : Set V₂), U.2⟩
      invFun := fun U ↦ ⟨U.1.toFinset,
        let ⟨e⟩ := U.2; ⟨e.trans (H.induceEqIso (Set.coe_toFinset U.1).symm)⟩⟩
      left_inv := fun U ↦ Subtype.ext (by ext x; simp)
      right_inv := fun U ↦ Subtype.ext (Set.coe_toFinset U.1) }

lemma indCount_eq_card_filter [Fintype V₂]
    (F : DecoratedGraph V₁ K R) (H : DecoratedGraph V₂ K R)
    [DecidablePred fun U : Finset V₂ ↦ Nonempty (F.Iso (H.induce (U : Set V₂)))] :
    F.indCount H =
      (Finset.univ.filter fun U : Finset V₂ ↦ Nonempty (F.Iso (H.induce (U : Set V₂)))).card := by
  unfold indCount; congr!

/-- Left invariance of `DecoratedGraph.indCount` under color-respecting isomorphism. -/
theorem Iso.indCount_congr_left [Fintype V₂]
    {F : DecoratedGraph V₁ K R} {F' : DecoratedGraph V₁' K R} (e : F.Iso F')
    (H : DecoratedGraph V₂ K R) : F.indCount H = F'.indCount H := by
  classical
  rw [F.indCount_eq_card_filter H, F'.indCount_eq_card_filter H]; congr 1; ext U
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨eU⟩ ↦ ⟨e.symm.trans eU⟩, fun ⟨eU⟩ ↦ ⟨e.trans eU⟩⟩

/-- Right invariance of `DecoratedGraph.indCount` under color-respecting isomorphism. -/
theorem Iso.indCount_congr_right [Fintype V₂] [Fintype V₂']
    (F : DecoratedGraph V₁ K R) {H : DecoratedGraph V₂ K R} {H' : DecoratedGraph V₂' K R}
    (e : H.Iso H') : F.indCount H = F.indCount H' := by
  classical
  rw [F.indCount_eq_card_filter H, F.indCount_eq_card_filter H']
  refine Finset.card_bij (fun U _ ↦ U.map e.toEquiv.toEmbedding) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding h) ?_
  · intro U hU; obtain ⟨eU⟩ := (Finset.mem_filter.mp hU).2
    have himg : ((U.map e.toEquiv.toEmbedding : Finset V₂') : Set V₂') = e '' (U : Set V₂) := by
      simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(eU.trans (e.induceIso (U : Set V₂))).trans (H'.induceEqIso himg.symm)⟩⟩
  · intro U' hU'; obtain ⟨eU'⟩ := (Finset.mem_filter.mp hU').2
    have himg : ((U'.map e.symm.toEquiv.toEmbedding : Finset V₂) : Set V₂) =
        e.symm '' (U' : Set V₂') := by simp
    exact ⟨U'.map e.symm.toEquiv.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(eU'.trans (e.symm.induceIso (U' : Set V₂'))).trans (H.induceEqIso himg.symm)⟩⟩,
      by ext v; simp⟩

/-- Every finite decorated graph embeds into itself as an induced subgraph on a unique subset. -/
@[simp] theorem indCount_self [Fintype V] (H : DecoratedGraph V K R) : H.indCount H = 1 := by
  classical
  rw [H.indCount_eq_card_filter H]
  have hflt : (Finset.univ.filter fun U : Finset V ↦
      Nonempty (H.Iso (H.induce (U : Set V)))) = {Finset.univ} := by
    ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨e⟩ ↦ Finset.eq_univ_of_card U (by simpa [eq_comm] using e.card_eq), fun hU ↦ ?_⟩
    subst hU; exact ⟨((H.induceEqIso Finset.coe_univ).trans H.induceUnivIso).symm⟩
  rw [hflt, Finset.card_singleton]

/-- If $|V_2| < |V_1|$, then $\mathrm{Ind}(F, H) = 0$. -/
theorem indCount_eq_zero_of_card_gt [Fintype V₁] [Fintype V₂] {F : DecoratedGraph V₁ K R}
    {H : DecoratedGraph V₂ K R} (h : Fintype.card V₂ < Fintype.card V₁) : F.indCount H = 0 := by
  classical
  rw [F.indCount_eq_card_filter H, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro U _ ⟨e⟩
  have hc : Fintype.card V₁ = U.card := by simpa using e.card_eq
  have hle : U.card ≤ Fintype.card V₂ := U.card_le_univ
  omega

private lemma sigmaFinsetIso_ext {F : DecoratedGraph V₁ K R} {H : DecoratedGraph V₂ K R}
    {U₁ U₂ : Finset V₂} {e₁ : F.Iso (H.induce (U₁ : Set V₂))}
    {e₂ : F.Iso (H.induce (U₂ : Set V₂))} (hU : U₁ = U₂)
    (he : ∀ u : V₁, (e₁ u : V₂) = (e₂ u : V₂)) :
    (⟨U₁, e₁⟩ : Σ U : Finset V₂, F.Iso (H.induce (U : Set V₂))) = ⟨U₂, e₂⟩ := by
  subst hU; congr 1; exact DFunLike.ext e₁ e₂ fun u ↦ Subtype.ext (he u)

/-- The number of labeled color-respecting induced embeddings $F \hookrightarrow H$ equals
$|\mathrm{Aut}(F)| \cdot \mathrm{Ind}(F, H)$. -/
theorem card_embedding_eq_mul_indCount [Finite V₁] [Fintype V₂] (F : DecoratedGraph V₁ K R)
    (H : DecoratedGraph V₂ K R) :
    Nat.card (F.Embedding H) = Nat.card (F.Iso F) * F.indCount H := by
  classical
  rw [Nat.card_congr (embeddingEquivSigmaIso F H), F.indCount_eq_card_filter H]
  let eqvFin : (Σ U : Set V₂, F.Iso (H.induce U)) ≃
      Σ U : Finset V₂, F.Iso (H.induce (U : Set V₂)) :=
    { toFun := fun p ↦ ⟨p.1.toFinset, p.2.trans (H.induceEqIso (Set.coe_toFinset p.1).symm)⟩
      invFun := fun p ↦ ⟨(p.1 : Set V₂), p.2⟩
      left_inv := fun ⟨U, e⟩ ↦ sigmaIso_ext (Set.coe_toFinset U)
        fun u ↦ H.coe_induceEqIso_apply _ (e u)
      right_inv := fun ⟨U, e⟩ ↦ sigmaFinsetIso_ext (by ext x; simp)
        fun u ↦ H.coe_induceEqIso_apply _ (e u) }
  rw [Nat.card_congr eqvFin, Nat.card_sigma]
  have hfib : ∀ U : Finset V₂, Nat.card (F.Iso (H.induce (U : Set V₂))) =
      if Nonempty (F.Iso (H.induce (U : Set V₂))) then Nat.card (F.Iso F) else 0 := fun U ↦ by
    split_ifs with hne
    · obtain ⟨e₀⟩ := hne
      exact Nat.card_congr
        { toFun := fun e ↦ e.trans e₀.symm, invFun := fun α ↦ α.trans e₀,
          left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp,
          right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ by simp }
    · have : IsEmpty (F.Iso (H.induce (U : Set V₂))) := not_nonempty_iff.mp hne
      exact Nat.card_of_isEmpty
  simp_rw [hfib]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma nonempty_bot_iso_induce_iff (G : SimpleGraph V) (j : ℕ) (U : Finset V) :
    Nonempty ((⊥ : SimpleGraph (Fin j)) ≃g G.induce (U : Set V)) ↔ G.IsNIndepSet j U := by
  rw [SimpleGraph.isNIndepSet_iff]
  refine ⟨fun ⟨e⟩ ↦ ⟨fun u hu v hv _ hadj ↦ ?_, by simpa using e.symm.card_eq⟩,
    fun ⟨hind, hcard⟩ ↦ ?_⟩
  · have hadj' : (G.induce (U : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    exact (e.symm.map_adj_iff.mpr hadj').elim
  · let eqv : Fin j ≃ (U : Set V) := Fintype.equivOfCardEq (by simpa using hcard.symm)
    refine ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩; intro a b
    simp only [SimpleGraph.bot_adj, iff_false]
    exact fun hadj ↦ hind (eqv a).2 (eqv b).2 (G.ne_of_adj hadj) hadj

/-- The $j$-independent-set count `SimpleGraph.indepSetCount` equals the induced subgraph count of
the $j$-vertex edgeless `unitDecorated` graph inside `unitDecorated G R`. -/
theorem indepSetCount_eq_indCount_unitDecorated [Fintype V] (G : SimpleGraph V) (j : ℕ)
    (R : Type*) [One R] :
    G.indepSetCount j =
      (unitDecorated (⊥ : SimpleGraph (Fin j)) R).indCount (unitDecorated G R) := by
  classical
  rw [G.indepSetCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, indCount_eq_card_filter]
  congr 1; ext U
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, unitDecorated_induce,
    nonempty_iso_unitDecorated_iff, nonempty_bot_iso_induce_iff]

/-- Real-weighted specialization `G.indepSetCount j = Ind(I_j, G)` with constant unit weights. -/
theorem indepSetCount_eq_indCount_unitDecorated_real [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    G.indepSetCount j = (unitDecorated (⊥ : SimpleGraph (Fin j)) ℝ).indCount (unitDecorated G ℝ) :=
  indepSetCount_eq_indCount_unitDecorated G j ℝ

/-- `PUnit`-weighted specialization `G.indepSetCount j = Ind(I_j, G)`. -/
theorem indepSetCount_eq_indCount_punitDecorated [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    G.indepSetCount j = (punitDecorated (⊥ : SimpleGraph (Fin j))).indCount (punitDecorated G) := by
  classical
  rw [G.indepSetCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, indCount_eq_card_filter]
  congr 1; ext U
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, punitDecorated_induce,
    nonempty_iso_punitDecorated_iff, nonempty_bot_iso_induce_iff]

/-- Connected additivity of induced subgraph counts: if $F$ is connected, its induced copies in
$H_1 \oplus H_2$ lie entirely in $H_1$ or entirely in $H_2$. -/
theorem indCount_sum_of_connected [Fintype V₁] [Fintype V₂] [Zero R]
    {F : DecoratedGraph V K R} (hF : F.graph.Connected) (H₁ : DecoratedGraph V₁ K R)
    (H₂ : DecoratedGraph V₂ K R) :
    F.indCount (H₁.sum H₂) = F.indCount H₁ + F.indCount H₂ := by
  classical
  rw [F.indCount_eq_card_filter (H₁.sum H₂), F.indCount_eq_card_filter H₁,
    F.indCount_eq_card_filter H₂]
  let emb₁ : Finset V₁ ↪ Finset (V₁ ⊕ V₂) :=
    ⟨fun U ↦ U.map ⟨Sum.inl, Sum.inl_injective⟩, Finset.map_injective _⟩
  let emb₂ : Finset V₂ ↪ Finset (V₁ ⊕ V₂) :=
    ⟨fun U ↦ U.map ⟨Sum.inr, Sum.inr_injective⟩, Finset.map_injective _⟩
  let S₁ := Finset.univ.filter fun U₁ : Finset V₁ ↦ Nonempty (F.Iso (H₁.induce (U₁ : Set V₁)))
  let S₂ := Finset.univ.filter fun U₂ : Finset V₂ ↦ Nonempty (F.Iso (H₂.induce (U₂ : Set V₂)))
  let Ssum := Finset.univ.filter fun U : Finset (V₁ ⊕ V₂) ↦
    Nonempty (F.Iso ((H₁.sum H₂).induce (U : Set (V₁ ⊕ V₂))))
  have hiso₁ : ∀ U₁ : Finset V₁,
      Nonempty ((H₁.induce (U₁ : Set V₁)).Iso ((H₁.sum H₂).induce (emb₁ U₁ : Set (V₁ ⊕ V₂)))) :=
    fun U₁ ↦ by
      have himg : (emb₁ U₁ : Set (V₁ ⊕ V₂)) = Sum.inl '' (U₁ : Set V₁) := by simp [emb₁]
      exact ⟨({ toIso := { toEquiv := Equiv.Set.image Sum.inl (U₁ : Set V₁) Sum.inl_injective,
                           map_rel_iff' := Iff.rfl },
                mapNodeWeight := fun _ ↦ rfl, mapEdgeWeight := fun _ _ _ ↦ rfl } :
        (H₁.induce (U₁ : Set V₁)).Iso ((H₁.sum H₂).induce (Sum.inl '' (U₁ : Set V₁)))).trans
          ((H₁.sum H₂).induceEqIso himg.symm)⟩
  have hiso₂ : ∀ U₂ : Finset V₂,
      Nonempty ((H₂.induce (U₂ : Set V₂)).Iso ((H₁.sum H₂).induce (emb₂ U₂ : Set (V₁ ⊕ V₂)))) :=
    fun U₂ ↦ by
      have himg : (emb₂ U₂ : Set (V₁ ⊕ V₂)) = Sum.inr '' (U₂ : Set V₂) := by simp [emb₂]
      exact ⟨({ toIso := { toEquiv := Equiv.Set.image Sum.inr (U₂ : Set V₂) Sum.inr_injective,
                           map_rel_iff' := Iff.rfl },
                mapNodeWeight := fun _ ↦ rfl, mapEdgeWeight := fun _ _ _ ↦ rfl } :
        (H₂.induce (U₂ : Set V₂)).Iso ((H₁.sum H₂).induce (Sum.inr '' (U₂ : Set V₂)))).trans
          ((H₁.sum H₂).induceEqIso himg.symm)⟩
  have hwalk_inl : ∀ {x y : V₁ ⊕ V₂}, (H₁.sum H₂).graph.Walk x y →
      (∃ u, x = Sum.inl u) → ∃ v, y = Sum.inl v := by
    intro x y p hx; induction p with
    | nil => exact hx
    | @cons a b c hadj _ ih =>
      obtain ⟨u, rfl⟩ := hx
      cases b with
      | inl u' => exact ih ⟨u', rfl⟩
      | inr v' => exact False.elim (SimpleGraph.not_adj_sum_inl_inr u v' hadj)
  have hunion : Ssum = S₁.map emb₁ ∪ S₂.map emb₂ := by
    ext U; simp only [Ssum, S₁, S₂, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨e⟩ ↦ ?_, ?_⟩
    · have hconnU : ((H₁.sum H₂).induce (U : Set (V₁ ⊕ V₂))).graph.Connected :=
        e.connected_iff.mp hF
      obtain ⟨⟨x₀, hx₀⟩⟩ := hconnU.nonempty
      cases x₀ with
      | inl u₀ =>
        left; let U₁ : Finset V₁ := Finset.univ.filter fun u : V₁ ↦ Sum.inl u ∈ U
        have hUeq : emb₁ U₁ = U := by
          ext y; simp only [emb₁, U₁, Function.Embedding.coeFn_mk, Finset.mem_map,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ hu, fun hy ↦ ?_⟩
          obtain ⟨q⟩ := hconnU.preconnected ⟨Sum.inl u₀, hx₀⟩ ⟨y, hy⟩
          obtain ⟨v, rfl⟩ := hwalk_inl
            (q.map (SimpleGraph.Embedding.induce (U : Set (V₁ ⊕ V₂))).toHom) ⟨u₀, rfl⟩
          exact ⟨v, hy, rfl⟩
        obtain ⟨e₁⟩ := hiso₁ U₁
        exact ⟨U₁, ⟨(e.trans ((H₁.sum H₂).induceEqIso (by rw [hUeq]))).trans e₁.symm⟩, hUeq⟩
      | inr v₀ =>
        right; let U₂ : Finset V₂ := Finset.univ.filter fun v : V₂ ↦ Sum.inr v ∈ U
        have hUeq : emb₂ U₂ = U := by
          ext y; simp only [emb₂, U₂, Function.Embedding.coeFn_mk, Finset.mem_map,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨v, hv, hy⟩ ↦ hy ▸ hv, fun hy ↦ ?_⟩
          obtain ⟨q⟩ := hconnU.preconnected ⟨y, hy⟩ ⟨Sum.inr v₀, hx₀⟩
          cases y with
          | inr v => exact ⟨v, hy, rfl⟩
          | inl u =>
            obtain ⟨_, hw⟩ := hwalk_inl
              (q.map (SimpleGraph.Embedding.induce (U : Set (V₁ ⊕ V₂))).toHom) ⟨u, rfl⟩
            cases hw
        obtain ⟨e₂⟩ := hiso₂ U₂
        exact ⟨U₂, ⟨(e.trans ((H₁.sum H₂).induceEqIso (by rw [hUeq]))).trans e₂.symm⟩, hUeq⟩
    · rintro (⟨U₁, ⟨e⟩, rfl⟩ | ⟨U₂, ⟨e⟩, rfl⟩)
      · obtain ⟨e₁⟩ := hiso₁ U₁; exact ⟨e.trans e₁⟩
      · obtain ⟨e₂⟩ := hiso₂ U₂; exact ⟨e.trans e₂⟩
  have hdisj : Disjoint (S₁.map emb₁) (S₂.map emb₂) := by
    rw [Finset.disjoint_left]; intro U hU₁ hU₂
    obtain ⟨U₁, hS₁, rfl⟩ := Finset.mem_map.mp hU₁
    obtain ⟨U₂, -, hEq⟩ := Finset.mem_map.mp hU₂
    obtain ⟨e⟩ := (Finset.mem_filter.mp hS₁).2; obtain ⟨v₀⟩ := hF.nonempty
    obtain ⟨_, _, hcontra⟩ := Finset.mem_map.mp
      (hEq ▸ Finset.mem_map.mpr ⟨(e v₀).1, (e v₀).2, rfl⟩ : Sum.inl (e v₀).1 ∈ emb₂ U₂)
    cases hcontra
  change Ssum.card = S₁.card + S₂.card
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
end IndCount
end DecoratedGraph

namespace DecoratedGraphClass

section IndCount
variable {V₁ V₂ V : Type*} {K : ℕ} {R : Type u}

/-- Number $\mathrm{Ind}(c, H)$ of vertex subsets of $H$ whose induced decorated subgraph belongs
to the isomorphism class $c$. -/
noncomputable def indCount (c : DecoratedGraphClass K R) [Fintype V]
    (H : DecoratedGraph V K R) : ℕ :=
  Quotient.liftOn c (fun p ↦ p.2.indCount H) fun _ _ ⟨e⟩ ↦ e.indCount_congr_left H

@[simp, grind =] lemma indCount_toClass [Fintype V₁] [Fintype V₂]
    (F : DecoratedGraph V₁ K R) (H : DecoratedGraph V₂ K R) :
    F.toClass.indCount H = F.indCount H :=
  (F.comapEquivIso (Fintype.equivFin V₁).symm).indCount_congr_left H

/-- Right invariance of `DecoratedGraphClass.indCount` under color-respecting isomorphism. -/
theorem indCount_congr_right [Fintype V₁] [Fintype V₂] (c : DecoratedGraphClass K R)
    {H₁ : DecoratedGraph V₁ K R} {H₂ : DecoratedGraph V₂ K R} (e : H₁.Iso H₂) :
    c.indCount H₁ = c.indCount H₂ := by
  obtain ⟨_, F, rfl⟩ := exists_rep c
  rw [indCount_toClass, indCount_toClass]; exact e.indCount_congr_right F

lemma indCount_eq_card_filter [Fintype V] (c : DecoratedGraphClass K R)
    (H : DecoratedGraph V K R)
    [DecidablePred fun U : Finset V ↦ (H.induce (U : Set V)).toClass = c] :
    c.indCount H =
      (Finset.univ.filter fun U : Finset V ↦ (H.induce (U : Set V)).toClass = c).card := by
  classical
  obtain ⟨_, F, rfl⟩ := exists_rep c; rw [indCount_toClass, F.indCount_eq_card_filter H]
  congr 1; ext U
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, DecoratedGraph.toClass_eq_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

lemma toClass_indCount_self [Fintype V] (H : DecoratedGraph V K R) :
    H.toClass.indCount H = 1 := by simp

/-- If $|V(H)| < |V(c)|$, then $\mathrm{Ind}(c, H) = 0$. -/
theorem indCount_eq_zero_of_card_gt [Fintype V] {c : DecoratedGraphClass K R}
    {H : DecoratedGraph V K R} (h : Fintype.card V < c.cardVerts) : c.indCount H = 0 := by
  obtain ⟨_, F, rfl⟩ := exists_rep c; rw [indCount_toClass]; exact F.indCount_eq_zero_of_card_gt h

/-- If $|V(c)| = |V(H)|$ and $c \neq H.\mathrm{toClass}$, then $\mathrm{Ind}(c, H) = 0$. -/
theorem indCount_eq_zero_of_card_eq_of_ne [Fintype V] {c : DecoratedGraphClass K R}
    {H : DecoratedGraph V K R} (hcard : c.cardVerts = Fintype.card V) (hne : c ≠ H.toClass) :
    c.indCount H = 0 := by
  classical
  obtain ⟨n, F, rfl⟩ := exists_rep c
  rw [indCount_toClass, F.indCount_eq_card_filter H, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro U _ ⟨e⟩
  have hUcard : U.card = Fintype.card V := by
    have hc : Fintype.card (Fin n) = U.card := by simpa using e.card_eq
    simpa [← hc] using hcard
  have hU : U = Finset.univ := Finset.eq_univ_of_card U hUcard; subst hU
  exact hne (DecoratedGraph.toClass_eq_iff.mpr
    ⟨(e.trans (H.induceEqIso Finset.coe_univ)).trans H.induceUnivIso⟩)

/-- Connected additivity of induced subgraph counts on `DecoratedGraphClass`: for connected $c$,
$\mathrm{Ind}(c, H_1 \oplus H_2) = \mathrm{Ind}(c, H_1) + \mathrm{Ind}(c, H_2)$. -/
theorem indCount_sum_of_isConnected [Fintype V₁] [Fintype V₂] [Zero R]
    {c : DecoratedGraphClass K R} (hc : c.IsConnected)
    (H₁ : DecoratedGraph V₁ K R) (H₂ : DecoratedGraph V₂ K R) :
    c.indCount (H₁.sum H₂) = c.indCount H₁ + c.indCount H₂ := by
  obtain ⟨_, F, rfl⟩ := exists_rep c
  simpa using DecoratedGraph.indCount_sum_of_connected (isConnected_toClass_iff.mp hc) H₁ H₂
end IndCount

section FiberSum
variable {V : Type*} {K : ℕ} {R : Type u} {S : Type*}

/-- Only finitely many isomorphism classes have nonzero induced count in a finite decorated graph
$H$. -/
theorem finite_support_indCount [Fintype V] (H : DecoratedGraph V K R) :
    {c : DecoratedGraphClass K R | c.indCount H ≠ 0}.Finite := by
  classical
  let img : Finset (DecoratedGraphClass K R) :=
    Finset.univ.image fun U : Finset V ↦ (H.induce (U : Set V)).toClass
  refine img.finite_toSet.subset fun c hc ↦ ?_
  rw [Set.mem_ofPred_eq, c.indCount_eq_card_filter H, Finset.card_ne_zero] at hc
  obtain ⟨U, hU⟩ := hc
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨U, Finset.mem_univ U, (Finset.mem_filter.mp hU).2⟩)

/-- For any subset $P$ and coefficient map $\Phi$, only finitely many classes $c \in P$ satisfy
$\Phi(c) \cdot \mathrm{Ind}(c, H) \neq 0$. -/
theorem finite_mem_and_mul_indCount_ne_zero [Fintype V] [Semiring S]
    (H : DecoratedGraph V K R) (P : Set (DecoratedGraphClass K R))
    (Φ : DecoratedGraphClass K R → S) :
    {c : DecoratedGraphClass K R | c ∈ P ∧ Φ c * (c.indCount H : S) ≠ 0}.Finite :=
  (finite_support_indCount H).subset fun _ ⟨_, hne⟩ hc0 ↦ hne (by simp [hc0])

lemma hasFiniteSupport_mul_indCount [Fintype V] [Semiring S]
    (H : DecoratedGraph V K R) (Φ : DecoratedGraphClass K R → S) :
    (fun c : DecoratedGraphClass K R ↦ Φ c * (c.indCount H : S)).HasFiniteSupport :=
  (finite_support_indCount H).subset fun _ hne hc0 ↦ hne (by simp [hc0])

/-- Master fiber-sum identity: summing $\Phi(c) \cdot \mathrm{Ind}(c, H)$ over a class family $P$
equals summing `P.indicator Φ` of `(H.induce U).toClass` over all vertex subsets $U$ of $H$. -/
theorem finsum_mem_mul_indCount_eq_sum [Fintype V] [Semiring S]
    (H : DecoratedGraph V K R) (P : Set (DecoratedGraphClass K R))
    (Φ : DecoratedGraphClass K R → S) :
    (∑ᶠ c ∈ P, Φ c * (c.indCount H : S)) =
      ∑ U : Finset V, P.indicator Φ (H.induce (U : Set V)).toClass := by
  classical
  let img : Finset (DecoratedGraphClass K R) :=
    Finset.univ.image fun U : Finset V ↦ (H.induce (U : Set V)).toClass
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := img) ?_]
  · have hind : ∀ c ∈ img,
        P.indicator (fun d ↦ Φ d * (d.indCount H : S)) c =
          ∑ U ∈ Finset.univ.filter (fun U : Finset V ↦ (H.induce (U : Set V)).toClass = c),
            P.indicator Φ (H.induce (U : Set V)).toClass := fun c _ ↦ by
      rw [Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2],
        Finset.sum_const, nsmul_eq_mul, ← c.indCount_eq_card_filter H,
        (Nat.cast_commute (c.indCount H) (P.indicator Φ c)).eq]
      by_cases hc : c ∈ P <;> simp [Set.indicator, hc]
    rw [Finset.sum_congr rfl hind, Finset.sum_fiberwise_of_maps_to (t := img)
      (fun U _ ↦ Finset.mem_image.mpr ⟨U, Finset.mem_univ U, rfl⟩)]
  · intro c hc; rw [Function.mem_support] at hc
    have hne : c.indCount H ≠ 0 := fun hc0 ↦ hc (by by_cases hp : c ∈ P <;> simp [hp, hc0])
    rw [c.indCount_eq_card_filter H, Finset.card_ne_zero] at hne; obtain ⟨U, hU⟩ := hne
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨U, Finset.mem_univ U, (Finset.mem_filter.mp hU).2⟩)

/-- Unrestricted master fiber-sum identity over `DecoratedGraphClass K R`. -/
theorem finsum_mul_indCount_eq_sum [Fintype V] [Semiring S]
    (H : DecoratedGraph V K R) (Φ : DecoratedGraphClass K R → S) :
    (∑ᶠ c, Φ c * (c.indCount H : S)) = ∑ U : Finset V, Φ (H.induce (U : Set V)).toClass := by
  simpa [finsum_mem_univ] using finsum_mem_mul_indCount_eq_sum H Set.univ Φ

/-- Linearity (addition) for `finsum` against `indCount`. -/
theorem finsum_mem_mul_indCount_add [Fintype V] [Semiring S]
    (H : DecoratedGraph V K R) (P : Set (DecoratedGraphClass K R))
    (Φ Ψ : DecoratedGraphClass K R → S) :
    (∑ᶠ c ∈ P, (Φ c + Ψ c) * (c.indCount H : S)) =
      (∑ᶠ c ∈ P, Φ c * (c.indCount H : S)) + (∑ᶠ c ∈ P, Ψ c * (c.indCount H : S)) := by
  simp_rw [add_mul]
  exact finsum_mem_add_distrib' ((hasFiniteSupport_mul_indCount H Φ).inter_of_right P)
    ((hasFiniteSupport_mul_indCount H Ψ).inter_of_right P)

/-- Linearity (subtraction) for `finsum` against `indCount` over a ring. -/
theorem finsum_mem_mul_indCount_sub [Fintype V] [Ring S]
    (H : DecoratedGraph V K R) (P : Set (DecoratedGraphClass K R))
    (Φ Ψ : DecoratedGraphClass K R → S) :
    (∑ᶠ c ∈ P, (Φ c - Ψ c) * (c.indCount H : S)) =
      (∑ᶠ c ∈ P, Φ c * (c.indCount H : S)) - (∑ᶠ c ∈ P, Ψ c * (c.indCount H : S)) := by
  rw [finsum_mem_mul_indCount_eq_sum, finsum_mem_mul_indCount_eq_sum,
    finsum_mem_mul_indCount_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases h : (H.induce (U : Set V)).toClass ∈ P <;> simp [Set.indicator, h]

/-- Left scalar-factor extraction for `finsum` against `indCount`. -/
theorem finsum_mem_mul_indCount_const_mul [Fintype V] [Semiring S]
    (H : DecoratedGraph V K R) (P : Set (DecoratedGraphClass K R))
    (a : S) (Φ : DecoratedGraphClass K R → S) :
    (∑ᶠ c ∈ P, (a * Φ c) * (c.indCount H : S)) = a * (∑ᶠ c ∈ P, Φ c * (c.indCount H : S)) := by
  rw [finsum_mem_mul_indCount_eq_sum, finsum_mem_mul_indCount_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases h : (H.induce (U : Set V)).toClass ∈ P <;> simp [Set.indicator, h]

/-- Splitting a class-family `finsum` at a distinguished element $c_0 \in P$. -/
theorem finsum_mem_mul_indCount_eq_sdiff_singleton_add [Fintype V] [Semiring S]
    (H : DecoratedGraph V K R) {P : Set (DecoratedGraphClass K R)}
    {c₀ : DecoratedGraphClass K R} (hc₀ : c₀ ∈ P) (Φ : DecoratedGraphClass K R → S) :
    (∑ᶠ c ∈ P, Φ c * (c.indCount H : S)) =
      (∑ᶠ c ∈ P \ {c₀}, Φ c * (c.indCount H : S)) + Φ c₀ * (c₀.indCount H : S) := by
  rw [← finsum_mem_add_sdiff' (Set.singleton_subset_iff.mpr hc₀)
      ((hasFiniteSupport_mul_indCount H Φ).inter_of_right P), finsum_mem_singleton, add_comm]

/-- Domain-shrinking lemma for `finsum` against `indCount` when the summand vanishes on
$P \setminus Q$. -/
theorem finsum_mem_mul_indCount_subset_of_vanish [Fintype V] [Semiring S]
    (H : DecoratedGraph V K R) {P Q : Set (DecoratedGraphClass K R)} (hQP : Q ⊆ P)
    {Φ : DecoratedGraphClass K R → S} (hvan : ∀ c ∈ P \ Q, Φ c * (c.indCount H : S) = 0) :
    (∑ᶠ c ∈ P, Φ c * (c.indCount H : S)) = ∑ᶠ c ∈ Q, Φ c * (c.indCount H : S) := by
  rw [← finsum_mem_add_sdiff' hQP ((hasFiniteSupport_mul_indCount H Φ).inter_of_right P),
    finsum_mem_of_eqOn_zero hvan, add_zero]

/-- Additivity of a `finsum` over any family $P$ of connected classes across a disjoint sum
$H_1 \oplus H_2$. -/
theorem finsum_mem_mul_indCount_sum_of_isConnected {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Zero R] [Semiring S] {P : Set (DecoratedGraphClass K R)} (hP : ∀ c ∈ P, c.IsConnected)
    (H₁ : DecoratedGraph V₁ K R) (H₂ : DecoratedGraph V₂ K R)
    (Φ : DecoratedGraphClass K R → S) :
    (∑ᶠ c ∈ P, Φ c * (c.indCount (H₁.sum H₂) : S)) =
      (∑ᶠ c ∈ P, Φ c * (c.indCount H₁ : S)) + (∑ᶠ c ∈ P, Φ c * (c.indCount H₂ : S)) := by
  have hcongr : Set.EqOn (fun c : DecoratedGraphClass K R ↦ Φ c * (c.indCount (H₁.sum H₂) : S))
      (fun c ↦ Φ c * (c.indCount H₁ : S) + Φ c * (c.indCount H₂ : S)) P := fun c hc ↦ by
    dsimp only; rw [indCount_sum_of_isConnected (hP c hc), Nat.cast_add, mul_add]
  rw [finsum_mem_congr rfl hcongr]
  exact finsum_mem_add_distrib' ((hasFiniteSupport_mul_indCount H₁ Φ).inter_of_right P)
    ((hasFiniteSupport_mul_indCount H₂ Φ).inter_of_right P)
end FiberSum

section SpanningTuples
variable {V₁ V₂ V : Type*} {K : ℕ} {R : Type u} {S : Type*}

/-- Representative-level spanning-tuple weight of $F$ under factor functions $f_r$. -/
noncomputable def graphSpanningTupleWeight [Fintype V] [CommSemiring S] {M : ℕ}
    (fs : Fin M → DecoratedGraphClass K R → S) (F : DecoratedGraph V K R) : S := by
  classical
  exact ∑ U ∈ Finset.univ.filter (fun U : Fin M → Finset V ↦ Finset.univ.biUnion U = Finset.univ),
    ∏ r : Fin M, fs r (F.induce (U r : Set V)).toClass

lemma graphSpanningTupleWeight_congr [Fintype V₁] [Fintype V₂] [CommSemiring S] {M : ℕ}
    (fs : Fin M → DecoratedGraphClass K R → S)
    {F₁ : DecoratedGraph V₁ K R} {F₂ : DecoratedGraph V₂ K R} (e : F₁.Iso F₂) :
    graphSpanningTupleWeight fs F₁ = graphSpanningTupleWeight fs F₂ := by
  classical
  unfold graphSpanningTupleWeight
  refine Finset.sum_bij (fun (U : Fin M → Finset V₁) _ r ↦ (U r).map e.toEquiv.toEmbedding)
    ?_ (fun _ _ _ _ hmap ↦ funext fun r ↦
      Finset.map_injective e.toEquiv.toEmbedding (congrFun hmap r)) ?_ ?_
  · intro U hU; have hspan := (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.eq_univ_iff_forall.mpr fun v₂ ↦ ?_⟩
    obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp (hspan ▸ Finset.mem_univ (e.symm v₂))
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
      Finset.mem_map.mpr ⟨e.symm v₂, hr, by simp⟩⟩
  · intro U₂ hU₂; have hspan := (Finset.mem_filter.mp hU₂).2
    refine ⟨fun r ↦ (U₂ r).map e.symm.toEquiv.toEmbedding,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.eq_univ_iff_forall.mpr fun v₁ ↦ ?_⟩,
      by funext r; ext v₂; simp⟩
    obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp (hspan ▸ Finset.mem_univ (e v₁))
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_map.mpr ⟨e v₁, hr, by simp⟩⟩
  · intro U _; refine Finset.prod_congr rfl fun r _ ↦ congrArg (fs r) ?_
    have himg : (((U r).map e.toEquiv.toEmbedding : Finset V₂) : Set V₂) = e '' (U r : Set V₁) := by
      simp
    exact ((e.induceIso (U r : Set V₁)).trans (F₂.induceEqIso himg.symm)).toClass_eq

/-- Spanning-tuple convolution weight on `DecoratedGraphClass K R`: sum of
$\prod_{r < M} f_r((F|_{U_r}).\mathrm{toClass})$ over all $M$-tuples of vertex subsets whose union
is $V(F)$, for a representative $F$ of $c$. -/
noncomputable def spanningTupleWeight [CommSemiring S] {M : ℕ}
    (fs : Fin M → DecoratedGraphClass K R → S) (c : DecoratedGraphClass K R) : S :=
  Quotient.liftOn c (fun p ↦ graphSpanningTupleWeight fs p.2)
    fun _ _ ⟨e⟩ ↦ graphSpanningTupleWeight_congr fs e

/-- Explicit finite-sum formula for `spanningTupleWeight` on any finite decorated graph
representative $F$. -/
theorem spanningTupleWeight_toClass_eq_sum [Fintype V] [DecidableEq V] [CommSemiring S] {M : ℕ}
    (fs : Fin M → DecoratedGraphClass K R → S) (F : DecoratedGraph V K R) :
    spanningTupleWeight fs F.toClass =
      ∑ U ∈ Finset.univ.filter (fun U : Fin M → Finset V ↦ Finset.univ.biUnion U = Finset.univ),
        ∏ r : Fin M, fs r (F.induce (U r : Set V)).toClass := by
  have heq : spanningTupleWeight fs F.toClass = graphSpanningTupleWeight fs F := by
    change graphSpanningTupleWeight fs (F.comapEquiv (Fintype.equivFin V).symm) = _
    exact graphSpanningTupleWeight_congr fs (F.comapEquivIso (Fintype.equivFin V).symm)
  rw [heq]; unfold graphSpanningTupleWeight; congr!

/-- If each factor $f_r$ vanishes above vertex count $b_r$, then `spanningTupleWeight fs c` vanishes
above $\sum_r b_r$. -/
theorem spanningTupleWeight_eq_zero_of_gt [CommSemiring S] {M : ℕ}
    {fs : Fin M → DecoratedGraphClass K R → S} {b : Fin M → ℕ}
    (hb : ∀ (r : Fin M) (d : DecoratedGraphClass K R), b r < d.cardVerts → fs r d = 0)
    {c : DecoratedGraphClass K R} (hgt : (∑ r : Fin M, b r) < c.cardVerts) :
    spanningTupleWeight fs c = 0 := by
  obtain ⟨n, F, rfl⟩ := exists_rep c
  rw [spanningTupleWeight_toClass_eq_sum]; refine Finset.sum_eq_zero fun U hU ↦ ?_
  have hn : n ≤ ∑ r : Fin M, (U r).card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ = (Finset.univ.biUnion U).card := by rw [(Finset.mem_filter.mp hU).2]
      _ ≤ ∑ r : Fin M, (U r).card := Finset.card_biUnion_le
  have hex : ∃ r : Fin M, b r < (U r).card := by
    by_contra! hle
    have hsum : (∑ r : Fin M, (U r).card) ≤ ∑ r : Fin M, b r := Finset.sum_le_sum fun r _ ↦ hle r
    simp only [cardVerts_toClass, Fintype.card_fin] at hgt; omega
  obtain ⟨r₀, hr₀⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ r₀) (hb r₀ _ (by simpa using hr₀))

/-- If $M \ge 1$ and each factor $f_r$ vanishes on the $0$-vertex class, then
`spanningTupleWeight fs c` vanishes when $c$ has $0$ vertices. -/
theorem spanningTupleWeight_eq_zero_of_cardVerts_zero [CommSemiring S] {M : ℕ} (hM : 1 ≤ M)
    {fs : Fin M → DecoratedGraphClass K R → S}
    (h0 : ∀ (r : Fin M) (d : DecoratedGraphClass K R), d.cardVerts = 0 → fs r d = 0)
    {c : DecoratedGraphClass K R} (hc : c.cardVerts = 0) :
    spanningTupleWeight fs c = 0 := by
  obtain ⟨n, F, rfl⟩ := exists_rep c
  simp only [cardVerts_toClass, Fintype.card_fin] at hc; subst hc
  rw [spanningTupleWeight_toClass_eq_sum]; refine Finset.sum_eq_zero fun U _ ↦ ?_
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hM⟩ : Fin M)) (h0 _ _ (by simp))

/-- Vertex-local node-weight properties propagate from every factor $f_r$ to any class with nonzero
`spanningTupleWeight`. -/
theorem allNodes_of_spanningTupleWeight_ne_zero [CommSemiring S] {M : ℕ}
    {fs : Fin M → DecoratedGraphClass K R → S} {q : (Fin K → R) → Prop}
    (hq : ∀ (r : Fin M) (d : DecoratedGraphClass K R), fs r d ≠ 0 → d.AllNodes q)
    {c : DecoratedGraphClass K R} (hne : spanningTupleWeight fs c ≠ 0) : c.AllNodes q := by
  obtain ⟨n, F, rfl⟩ := exists_rep c
  rw [allNodes_toClass_iff]; intro u; rw [spanningTupleWeight_toClass_eq_sum] at hne
  obtain ⟨U, hU, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hu : u ∈ Finset.univ.biUnion U := by
    rw [(Finset.mem_filter.mp hU).2]; exact Finset.mem_univ u
  obtain ⟨r, -, hur⟩ := Finset.mem_biUnion.mp hu
  have hfr : fs r (F.induce (U r : Set (Fin n))).toClass ≠ 0 :=
    fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ r) h0)
  exact (allNodes_toClass_iff.mp (hq r _ hfr)) ⟨u, hur⟩

/-- Graph-level formulation of vertex-local node-weight propagation for `spanningTupleWeight`. -/
theorem nodeWeight_of_spanningTupleWeight_toClass_ne_zero [Fintype V] [CommSemiring S] {M : ℕ}
    {fs : Fin M → DecoratedGraphClass K R → S} {q : (Fin K → R) → Prop}
    (hq : ∀ (r : Fin M) {n : ℕ} (G : DecoratedGraph (Fin n) K R),
      fs r G.toClass ≠ 0 → ∀ u : Fin n, q (G.nodeWeight u))
    {F : DecoratedGraph V K R} (hne : spanningTupleWeight fs F.toClass ≠ 0) :
    ∀ u : V, q (F.nodeWeight u) := by
  refine allNodes_toClass_iff.mp (allNodes_of_spanningTupleWeight_ne_zero (fun r d hd ↦ ?_) hne)
  obtain ⟨_, G, rfl⟩ := exists_rep d; exact allNodes_toClass_iff.mpr (hq r G hd)

/-- Unrestricted product-of-`finsum` linearization via `spanningTupleWeight`. -/
theorem prod_finsum_mul_indCount_eq_finsum_univ [Fintype V] [CommSemiring S] {M : ℕ}
    (fs : Fin M → DecoratedGraphClass K R → S) (H : DecoratedGraph V K R) :
    (∏ r : Fin M, ∑ᶠ d, fs r d * (d.indCount H : S)) =
      ∑ᶠ c, spanningTupleWeight fs c * (c.indCount H : S) := by
  classical
  simp_rw [finsum_mul_indCount_eq_sum H]
  rw [Fintype.prod_sum, ← Finset.sum_fiberwise Finset.univ
    (fun W : Fin M → Finset V ↦ Finset.univ.biUnion W)]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [spanningTupleWeight_toClass_eq_sum]
  let fwd (U' : Fin M → Finset (U : Set V)) (r : Fin M) : Finset V :=
    (U' r).map (Function.Embedding.subtype _)
  let inv (W : Fin M → Finset V) (r : Fin M) : Finset (U : Set V) :=
    Finset.univ.filter fun u : (U : Set V) ↦ u.1 ∈ W r
  refine (Finset.sum_nbij' fwd inv ?_ ?_ (fun _ _ ↦ by funext r; ext u; simp [fwd, inv]) ?_ ?_).symm
  · intro U' hU'; have hspan := (Finset.mem_filter.mp hU').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; ext v
    simp only [fwd, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype, Subtype.exists]
    refine ⟨fun ⟨_, _, hvU, _, heq⟩ ↦ heq ▸ hvU, fun hvU ↦ ?_⟩
    obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp (hspan ▸ Finset.mem_univ (⟨v, hvU⟩ : (U : Set V)))
    exact ⟨r, v, hvU, hr, rfl⟩
  · intro W hW; have hspan := (Finset.mem_filter.mp hW).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.eq_univ_iff_forall.mpr fun u ↦ ?_⟩
    have hu : u.1 ∈ Finset.univ.biUnion W := by rw [hspan]; exact u.2
    obtain ⟨r, -, hr⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hr⟩⟩
  · intro W hW; have hspan := (Finset.mem_filter.mp hW).2; funext r; ext v
    simp only [fwd, inv, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hv, heq⟩ ↦ heq ▸ hv, fun hv ↦
      ⟨v, hspan ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hv⟩, hv, rfl⟩⟩
  · intro U' _; refine Finset.prod_congr rfl fun r _ ↦ congrArg (fs r) ?_
    have himg : ((fwd U' r : Finset V) : Set V) = Subtype.val '' (U' r : Set (U : Set V)) := by
      simp [fwd]
    exact ((H.induceInduceIso (U : Set V) (U' r : Set (U : Set V))).trans
      (H.induceEqIso himg.symm)).toClass_eq

/-- Bounded product-of-`finsum` linearization: if $f_r(c) = 0$ whenever $|V(c)| > b_r$, then the
product of $\sum_d f_r(d)\,\mathrm{Ind}(d, H)$ expands over $\bar{\mathcal{G}}_{\sum_r b_r}$ with
coefficients `spanningTupleWeight fs c`. -/
theorem prod_finsum_mul_indCount_eq_finsum [Fintype V] [CommSemiring S] {M : ℕ}
    {fs : Fin M → DecoratedGraphClass K R → S} {b : Fin M → ℕ}
    (hb : ∀ (r : Fin M) (c : DecoratedGraphClass K R), b r < c.cardVerts → fs r c = 0)
    (H : DecoratedGraph V K R) :
    (∏ r : Fin M, ∑ᶠ d, fs r d * (d.indCount H : S)) =
      ∑ᶠ c ∈ leVertClassSet K R (∑ r : Fin M, b r),
        spanningTupleWeight fs c * (c.indCount H : S) := by
  rw [prod_finsum_mul_indCount_eq_finsum_univ fs H, ← finsum_mem_univ]
  refine finsum_mem_mul_indCount_subset_of_vanish H (Set.subset_univ _) fun c hc ↦ ?_
  have hgt : (∑ r : Fin M, b r) < c.cardVerts := by simpa [mem_leVertClassSet_iff] using hc.2
  rw [spanningTupleWeight_eq_zero_of_gt hb hgt, zero_mul]

/-- Spanning-tuple coefficient $\alpha_{m+1}(c_1, \ldots, c_m, c)$ counting $m$-tuples of vertex
subsets on a representative $F$ of $c$ that cover $V(F)$ and induce classes $c_1, \ldots, c_m$. -/
noncomputable def indProdCoeff {m : ℕ} (cs : Fin m → DecoratedGraphClass K R)
    (c : DecoratedGraphClass K R) : ℕ := by
  classical
  exact spanningTupleWeight (S := ℕ) (fun ℓ d ↦ if d = cs ℓ then 1 else 0) c

/-- Explicit cardinality formula for `indProdCoeff` on any finite decorated graph representative. -/
theorem indProdCoeff_toClass_eq_card_filter [Fintype V] [DecidableEq V] {m : ℕ}
    (cs : Fin m → DecoratedGraphClass K R) (F : DecoratedGraph V K R)
    [DecidablePred fun U : Fin m → Finset V ↦
      Finset.univ.biUnion U = Finset.univ ∧
        ∀ ℓ : Fin m, (F.induce (U ℓ : Set V)).toClass = cs ℓ] :
    indProdCoeff cs F.toClass =
      (Finset.univ.filter fun U : Fin m → Finset V ↦
        Finset.univ.biUnion U = Finset.univ ∧
          ∀ ℓ : Fin m, (F.induce (U ℓ : Set V)).toClass = cs ℓ).card := by
  classical
  unfold indProdCoeff; rw [spanningTupleWeight_toClass_eq_sum]
  have hterm : ∀ U : Fin m → Finset V,
      (∏ ℓ : Fin m, (if (F.induce (U ℓ : Set V)).toClass = cs ℓ then (1 : ℕ) else 0)) =
        if ∀ ℓ : Fin m, (F.induce (U ℓ : Set V)).toClass = cs ℓ then 1 else 0 := fun U ↦ by
    split_ifs with h
    · exact Finset.prod_eq_one fun ℓ _ ↦ by simp [h ℓ]
    · push Not at h; obtain ⟨ℓ, hℓ⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])
  simp_rw [hterm]; rw [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]; congr!

/-- `indProdCoeff cs c` vanishes whenever $|V(c)| > \sum_\ell |V(c_\ell)|$. -/
theorem indProdCoeff_eq_zero_of_gt {m : ℕ} {cs : Fin m → DecoratedGraphClass K R}
    {c : DecoratedGraphClass K R} (hgt : (∑ ℓ : Fin m, (cs ℓ).cardVerts) < c.cardVerts) :
    indProdCoeff cs c = 0 := by
  classical
  unfold indProdCoeff
  refine spanningTupleWeight_eq_zero_of_gt (fun ℓ d hd ↦ ?_) hgt
  have hne : d ≠ cs ℓ := fun h ↦ (h ▸ hd).false
  simp [hne]

/-- `indProdCoeff cs c` vanishes on the $0$-vertex class whenever at least one $c_\ell$ has a
vertex. -/
theorem indProdCoeff_eq_zero_of_cardVerts_zero {m : ℕ} {cs : Fin m → DecoratedGraphClass K R}
    (hex : ∃ ℓ : Fin m, 1 ≤ (cs ℓ).cardVerts) {c : DecoratedGraphClass K R}
    (hc : c.cardVerts = 0) : indProdCoeff cs c = 0 := by
  classical
  obtain ⟨ℓ₀, hℓ₀⟩ := hex; obtain ⟨n, F, rfl⟩ := exists_rep c
  simp only [cardVerts_toClass, Fintype.card_fin] at hc; subst hc
  rw [indProdCoeff_toClass_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro U _ ⟨_, hall⟩
  have h0 : (cs ℓ₀).cardVerts = 0 := by rw [← hall ℓ₀]; simp
  omega

/-- Product of induced subgraph counts expands as a nonnegative integer linear combination of
induced subgraph counts on at most $\sum_\ell |V(c_\ell)|$ vertices, with target-independent
coefficients `indProdCoeff`. -/
theorem prod_indCount_eq_finsum [Fintype V] {m : ℕ} (cs : Fin m → DecoratedGraphClass K R)
    (H : DecoratedGraph V K R) :
    (∏ ℓ : Fin m, (cs ℓ).indCount H) =
      ∑ᶠ c ∈ leVertClassSet K R (∑ ℓ : Fin m, (cs ℓ).cardVerts),
        indProdCoeff cs c * c.indCount H := by
  classical
  let fs : Fin m → DecoratedGraphClass K R → ℕ := fun ℓ d ↦ if d = cs ℓ then 1 else 0
  have hfactor : ∀ ℓ : Fin m, (cs ℓ).indCount H = ∑ᶠ d, fs ℓ d * d.indCount H := fun ℓ ↦ by
    rw [finsum_eq_single _ (cs ℓ) fun d hd ↦ by simp [fs, hd]]; simp [fs]
  simp_rw [hfactor]
  have hmain := prod_finsum_mul_indCount_eq_finsum (fs := fs)
    (b := fun ℓ ↦ (cs ℓ).cardVerts)
    (fun ℓ d hd ↦ by have hne : d ≠ cs ℓ := fun h ↦ (h ▸ hd).false; simp [fs, hne]) H
  simp only [Nat.cast_id] at hmain
  rw [hmain]; refine finsum_mem_congr rfl fun c _ ↦ ?_
  unfold indProdCoeff; congr!

/-- Semiring-valued cast version of `prod_indCount_eq_finsum`. -/
theorem prod_cast_indCount_eq_finsum [Fintype V] [CommSemiring S] {m : ℕ}
    (cs : Fin m → DecoratedGraphClass K R) (H : DecoratedGraph V K R) :
    (∏ ℓ : Fin m, ((cs ℓ).indCount H : S)) =
      ∑ᶠ c ∈ leVertClassSet K R (∑ ℓ : Fin m, (cs ℓ).cardVerts),
        (indProdCoeff cs c : S) * (c.indCount H : S) := by
  set P := leVertClassSet K R (∑ ℓ : Fin m, (cs ℓ).cardVerts)
  have hN := finsum_mem_mul_indCount_eq_sum (S := ℕ) H P (indProdCoeff cs)
  simp only [Nat.cast_id] at hN
  rw [← Nat.cast_prod, prod_indCount_eq_finsum cs H, hN, finsum_mem_mul_indCount_eq_sum H P,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases h : (H.induce (U : Set V)).toClass ∈ P <;> simp [Set.indicator, h]
end SpanningTuples
end DecoratedGraphClass

end Papers.arxiv_2011_04915
