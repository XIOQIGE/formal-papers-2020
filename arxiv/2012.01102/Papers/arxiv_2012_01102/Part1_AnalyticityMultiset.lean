module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Part1_AnalyticityAux

/-!
# Section 8 Multiset Theory: `badMultiset` under Composition, Plugging, and Vertex Deletion

Multiset decomposition lemmas for Section 8 (Analyticity and Conservativity) of Acclavio, Horne,
and Straßburger (2022), *An Analytic Propositional Proof System on Graphs*:
- Vertex-count bounds, relabeling invariance, and additive decomposition of `badMultiset` under
  modular composition (`badMultiset_compose_all_pos`, `badMultiset_sum_le_compose`) and nonempty
  context plugging (`badMultiset_plug`);
- Prime embedding witness (`exists_mem_badMultiset_ge_of_embedding`);
- `PrimeModule` fiber structure and exact single-vertex deletion dichotomy
  (`badMultiset_delete_vertex`, `ssdrBadIntro`, `ssdrBadIntro_dichotomy`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

private theorem badMultiset_of_card_lt_two (G H : Graph) (h : H.card < 2) :
    badMultiset G H = 0 := by
  rw [badMultiset_eq_zero_iff]
  intro n P hn hPH
  obtain ⟨f⟩ := hPH.nonempty_embedding
  have hle : n ≤ H.card := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  have hlt : H.card < 2 := h
  omega

/-- Canonical induced-subgraph embedding `(H.induce U).graph ↪g H.graph`. -/
public noncomputable def induceEmbedding (H : Graph) (U : Set (Fin H.card)) :
    (H.induce U).graph ↪g H.graph :=
  { toFun := fun u ↦ (SimpleGraph.FinVertexLabeledGraph.induceIso H U u).1
    inj' := fun _ _ h ↦
      (SimpleGraph.FinVertexLabeledGraph.induceIso H U).injective (Subtype.ext h)
    map_rel_iff' := fun {u v} ↦
      ((SimpleGraph.FinVertexLabeledGraph.induceIso H U).map_adj_iff (u := u) (v := v)).symm }

private theorem badMultiset_card_bound (G : Graph) :
    ∀ k : ℕ, ∀ H : Graph, H.card = k → ∀ m ∈ badMultiset G H, m ≤ H.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hk m hm
    by_cases h2 : 2 ≤ H.card
    · rcases lem_newhope_exists H (by omega) with h1 | h2' | h3 | h4
      · rw [gallaiCase1_iff] at h1; have : H.card = 1 := h1; omega
      · rcases (gallaiCase2_iff H).mp h2' with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
        rw [badMultiset_iso G ⟨eAB⟩, badMultiset_par, Multiset.mem_add] at hm
        rcases hm with hA | hB
        · exact le_trans (ih A.card (hk ▸ hAlt) A rfl m hA) (le_of_lt hAlt)
        · exact le_trans (ih B.card (hk ▸ hBlt) B rfl m hB) (le_of_lt hBlt)
      · rcases (gallaiCase3_iff H).mp h3 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
        rw [badMultiset_iso G ⟨eAB⟩, badMultiset_tens, Multiset.mem_add] at hm
        rcases hm with hA | hB
        · exact le_trans (ih A.card (hk ▸ hAlt) A rfl m hA) (le_of_lt hAlt)
        · exact le_trans (ih B.card (hk ▸ hBlt) B rfl m hB) (le_of_lt hBlt)
      · rcases (gallaiCase4_iff H).mp h4 with ⟨n, P, F, hn, hP, hF, ⟨ePF⟩⟩
        rw [badMultiset_iso G ⟨ePF⟩, badMultiset_prime G P F hn hP (fun i ↦ (hF i).1),
          Multiset.mem_add] at hm
        rcases hm with hroot | hchild
        · by_cases hcond : 4 ≤ n ∧ P.IsPrimeGraph ∧ ¬ IsSubconnector P G
          · rw [badRoot_eq_singleton hcond.1 hcond.2.1 hcond.2.2, Multiset.mem_singleton] at hroot
            rw [hroot]
            have hle : n ≤ (skeletonCompose P F).card := by
              change n ≤ ∑ i : Fin n, (F i).card
              simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
                Nat.succ_le_of_lt (hF i).1
            have hcard : H.card = (skeletonCompose P F).card := ePF.card_eq
            omega
          · rw [badRoot_eq_zero_of_not hcond] at hroot; simp at hroot
        · rw [Multiset.mem_sum] at hchild
          rcases hchild with ⟨i, _, hmi⟩
          exact le_trans (ih (F i).card (hk ▸ (hF i).2) (F i) rfl m hmi) (le_of_lt (hF i).2)
    · rw [badMultiset_of_card_lt_two G H (by omega)] at hm; simp at hm

/-- Every element of `badMultiset G H` is at most `H.card`. -/
public theorem badMultiset_mem_le_card (G H : Graph) {m : ℕ} (hm : m ∈ badMultiset G H) :
    m ≤ H.card :=
  badMultiset_card_bound G H.card H rfl m hm

private theorem badMultiset_relabel (G : Graph) :
    ∀ k : ℕ, ∀ (H₁ H₂ : Graph), H₁.card = k → Nonempty (H₁.graph ≃g H₂.graph) →
      badMultiset G H₁ = badMultiset G H₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H₁ H₂ hk ⟨e⟩
    have hc : H₁.card = H₂.card := by simpa using Fintype.card_congr e.toEquiv
    by_cases h2 : 2 ≤ H₁.card
    · rcases lem_newhope_exists H₁ (by omega) with h1 | h2' | h3 | h4
      · rw [gallaiCase1_iff] at h1; have : H₁.card = 1 := h1; omega
      · rcases (gallaiCase2_iff H₁).mp h2' with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
        let ePar : H₂.graph ≃g (A.graph ⊕g B.graph) :=
          (e.symm.trans eAB.toSimpleGraphIso).trans
            (SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso
        let H₂A : Graph := ⟨A.card, ⟨A.graph, fun u ↦ H₂.label (ePar.symm (.inl u))⟩⟩
        let H₂B : Graph := ⟨B.card, ⟨B.graph, fun v ↦ H₂.label (ePar.symm (.inr v))⟩⟩
        have hMid : H₂.toLabeledGraph.Iso (H₂A.toLabeledGraph.par H₂B.toLabeledGraph) :=
          SimpleGraph.LabeledGraph.Iso.ofEquiv ePar.toEquiv
            (fun {u v} ↦ ePar.map_adj_iff (v := u) (w := v))
            (fun u ↦ by
              change (H₂A.toLabeledGraph.par H₂B.toLabeledGraph).label (ePar u) = H₂.label u
              cases hs : ePar u with
              | inl x => exact congrArg H₂.label (by rw [← hs, ePar.symm_apply_apply])
              | inr y => exact congrArg H₂.label (by rw [← hs, ePar.symm_apply_apply]))
        rw [badMultiset_iso G ⟨eAB⟩,
          badMultiset_iso G ⟨hMid.trans (SimpleGraph.FinVertexLabeledGraph.parIso H₂A H₂B).symm⟩,
          badMultiset_par, badMultiset_par,
          ih A.card (hk ▸ hAlt) A H₂A rfl ⟨SimpleGraph.Iso.refl⟩,
          ih B.card (hk ▸ hBlt) B H₂B rfl ⟨SimpleGraph.Iso.refl⟩]
      · rcases (gallaiCase3_iff H₁).mp h3 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
        let eTens : H₂.graph ≃g (A.graph.join B.graph) :=
          (e.symm.trans eAB.toSimpleGraphIso).trans
            (SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso
        let H₂A : Graph := ⟨A.card, ⟨A.graph, fun u ↦ H₂.label (eTens.symm (.inl u))⟩⟩
        let H₂B : Graph := ⟨B.card, ⟨B.graph, fun v ↦ H₂.label (eTens.symm (.inr v))⟩⟩
        have hMid : H₂.toLabeledGraph.Iso (H₂A.toLabeledGraph.tens H₂B.toLabeledGraph) :=
          SimpleGraph.LabeledGraph.Iso.ofEquiv eTens.toEquiv
            (fun {u v} ↦ eTens.map_adj_iff (v := u) (w := v))
            (fun u ↦ by
              change (H₂A.toLabeledGraph.tens H₂B.toLabeledGraph).label (eTens u) = H₂.label u
              cases hs : eTens u with
              | inl x => exact congrArg H₂.label (by rw [← hs, eTens.symm_apply_apply])
              | inr y => exact congrArg H₂.label (by rw [← hs, eTens.symm_apply_apply]))
        rw [badMultiset_iso G ⟨eAB⟩,
          badMultiset_iso G ⟨hMid.trans (SimpleGraph.FinVertexLabeledGraph.tensIso H₂A H₂B).symm⟩,
          badMultiset_tens, badMultiset_tens,
          ih A.card (hk ▸ hAlt) A H₂A rfl ⟨SimpleGraph.Iso.refl⟩,
          ih B.card (hk ▸ hBlt) B H₂B rfl ⟨SimpleGraph.Iso.refl⟩]
      · rcases (gallaiCase4_iff H₁).mp h4 with ⟨n, P, F, hn, hP, hF, ⟨ePF⟩⟩
        let eComp : H₂.graph ≃g (P.subst (fun i ↦ (F i).graph)) :=
          (e.symm.trans ePF.toSimpleGraphIso).trans
            (SimpleGraph.FinVertexLabeledGraph.composeIso P F).toSimpleGraphIso
        let F₂ : Fin n → Graph := fun i ↦
          ⟨(F i).card, ⟨(F i).graph, fun u ↦ H₂.label (eComp.symm ⟨i, u⟩)⟩⟩
        have hMid : H₂.toLabeledGraph.Iso
            (SimpleGraph.LabeledGraph.compose P (fun i ↦ (F₂ i).toLabeledGraph)) :=
          SimpleGraph.LabeledGraph.Iso.ofEquiv eComp.toEquiv
            (fun {u v} ↦ eComp.map_adj_iff (v := u) (w := v))
            (fun u ↦ by
              change (SimpleGraph.LabeledGraph.compose P (fun i ↦ (F₂ i).toLabeledGraph)).label
                (eComp u) = H₂.label u
              cases hs : eComp u with
              | mk i x => exact congrArg H₂.label (by rw [← hs, eComp.symm_apply_apply]))
        rw [badMultiset_iso G ⟨ePF⟩,
          badMultiset_iso G ⟨hMid.trans (SimpleGraph.FinVertexLabeledGraph.composeIso P F₂).symm⟩,
          badMultiset_prime G P F hn hP (fun i ↦ (hF i).1),
          badMultiset_prime G P F₂ hn hP (fun i ↦ (hF i).1)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦
          ih (F i).card (hk ▸ (hF i).2) (F i) (F₂ i) rfl ⟨SimpleGraph.Iso.refl⟩
    · rw [badMultiset_of_card_lt_two G H₁ (by omega),
        badMultiset_of_card_lt_two G H₂ (by omega)]

/-- `badMultiset G` depends only on the unlabeled underlying simple graph. -/
public theorem badMultiset_eq_of_simpleGraphIso (G : Graph) {H₁ H₂ : Graph}
    (e : H₁.graph ≃g H₂.graph) : badMultiset G H₁ = badMultiset G H₂ :=
  badMultiset_relabel G H₁.card H₁ H₂ rfl ⟨e⟩

private theorem sum_equiv_sum_type {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {M : Type*} [AddCommMonoid M] (e : γ ≃ α ⊕ β) (f : γ → M) :
    ∑ i : γ, f i = (∑ a : α, f (e.symm (.inl a))) + ∑ b : β, f (e.symm (.inr b)) := by
  rw [Fintype.sum_equiv e f (fun s ↦ match s with
    | .inl a => f (e.symm (.inl a))
    | .inr b => f (e.symm (.inr b)))]
  · exact Fintype.sum_sum_type _
  · intro i
    cases hs : e i with
    | inl a => simp only [← hs, e.symm_apply_apply]
    | inr b => simp only [← hs, e.symm_apply_apply]

private noncomputable def sigmaSumEquiv {n m₁ m₂ : ℕ}
    (e : Fin n ≃ Fin m₁ ⊕ Fin m₂) (F : Fin n → Graph) :
    (((i : Fin m₁) × Fin (F (e.symm (.inl i))).card) ⊕
      ((j : Fin m₂) × Fin (F (e.symm (.inr j))).card)) ≃
    ((k : Fin n) × Fin (F k).card) := by
  let invF : ((i : Fin m₁) × Fin (F (e.symm (.inl i))).card) ⊕
      ((j : Fin m₂) × Fin (F (e.symm (.inr j))).card) → (k : Fin n) × Fin (F k).card :=
    fun s ↦ match s with
    | .inl ⟨i, x⟩ => ⟨e.symm (.inl i), x⟩
    | .inr ⟨j, y⟩ => ⟨e.symm (.inr j), y⟩
  have hinv_bij : Function.Bijective invF := by
    refine ⟨?_, ?_⟩
    · rintro (⟨i₁, x₁⟩ | ⟨j₁, y₁⟩) (⟨i₂, x₂⟩ | ⟨j₂, y₂⟩) h
      · have hi : i₁ = i₂ := Sum.inl.inj (e.symm.injective (congrArg Sigma.fst h))
        subst hi; exact congrArg Sum.inl (Sigma.ext rfl (Sigma.mk.inj_iff.mp h).2)
      · exact absurd (e.symm.injective (congrArg Sigma.fst h)) (by simp)
      · exact absurd (e.symm.injective (congrArg Sigma.fst h)) (by simp)
      · have hj : j₁ = j₂ := Sum.inr.inj (e.symm.injective (congrArg Sigma.fst h))
        subst hj; exact congrArg Sum.inr (Sigma.ext rfl (Sigma.mk.inj_iff.mp h).2)
    · rintro ⟨k, x⟩
      cases hk : e k with
      | inl i =>
        have hk' : e.symm (.inl i) = k := by rw [← hk, e.symm_apply_apply]
        exact ⟨.inl ⟨i, Fin.cast (congrArg Graph.card (congrArg F hk'.symm)) x⟩,
          Sigma.ext hk' (by cases hk'; exact HEq.rfl)⟩
      | inr j =>
        have hk' : e.symm (.inr j) = k := by rw [← hk, e.symm_apply_apply]
        exact ⟨.inr ⟨j, Fin.cast (congrArg Graph.card (congrArg F hk'.symm)) x⟩,
          Sigma.ext hk' (by cases hk'; exact HEq.rfl)⟩
  exact Equiv.ofBijective invF hinv_bij

private noncomputable def localComposeSumIso {n m₁ m₂ : ℕ}
    {Q : SimpleGraph (Fin n)} {P₁ : SimpleGraph (Fin m₁)} {P₂ : SimpleGraph (Fin m₂)}
    (e : Q ≃g (P₁ ⊕g P₂)) (F : Fin n → Graph) :
    GraphIso (skeletonCompose Q F)
      (parGraph (skeletonCompose P₁ (fun i ↦ F (e.toEquiv.symm (.inl i))))
        (skeletonCompose P₂ (fun j ↦ F (e.toEquiv.symm (.inr j))))) := by
  let L₁ := skeletonCompose P₁ (fun i ↦ F (e.toEquiv.symm (.inl i)))
  let L₂ := skeletonCompose P₂ (fun j ↦ F (e.toEquiv.symm (.inr j)))
  let eL₁ := SimpleGraph.FinVertexLabeledGraph.composeIso P₁ (fun i ↦ F (e.toEquiv.symm (.inl i)))
  let eL₂ := SimpleGraph.FinVertexLabeledGraph.composeIso P₂ (fun j ↦ F (e.toEquiv.symm (.inr j)))
  have hMid : (SimpleGraph.LabeledGraph.compose Q (fun k ↦ (F k).toLabeledGraph)).Iso
      ((SimpleGraph.LabeledGraph.compose P₁
          (fun i ↦ (F (e.toEquiv.symm (.inl i))).toLabeledGraph)).par
        (SimpleGraph.LabeledGraph.compose P₂
          (fun j ↦ (F (e.toEquiv.symm (.inr j))).toLabeledGraph))) :=
    (SimpleGraph.LabeledGraph.Iso.ofEquiv (sigmaSumEquiv e.toEquiv F)
      (fun {u v} ↦ by
        rcases u with ⟨i₁, x₁⟩ | ⟨j₁, y₁⟩ <;> rcases v with ⟨i₂, x₂⟩ | ⟨j₂, y₂⟩
        · change (Q.subst (fun k ↦ (F k).graph)).Adj ⟨e.toEquiv.symm (.inl i₁), x₁⟩
              ⟨e.toEquiv.symm (.inl i₂), x₂⟩ ↔
            (P₁.subst (fun i ↦ (F (e.toEquiv.symm (.inl i))).graph)).Adj ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
          rcases eq_or_ne i₁ i₂ with rfl | hne
          · rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
          · have hne' : e.toEquiv.symm (.inl i₁) ≠ e.toEquiv.symm (.inl i₂) :=
              fun h ↦ hne (Sum.inl.inj (e.toEquiv.symm.injective h))
            rw [SimpleGraph.subst_adj_mk_of_ne hne', SimpleGraph.subst_adj_mk_of_ne hne]
            exact e.symm.map_adj_iff (v := .inl i₁) (w := .inl i₂)
        · simp only [SimpleGraph.LabeledGraph.par_graph, SimpleGraph.sum_adj]
          change (Q.subst (fun k ↦ (F k).graph)).Adj ⟨e.toEquiv.symm (.inl i₁), x₁⟩
              ⟨e.toEquiv.symm (.inr j₂), y₂⟩ ↔ False
          have hne' : e.toEquiv.symm (.inl i₁) ≠ e.toEquiv.symm (.inr j₂) :=
            fun h ↦ by cases e.toEquiv.symm.injective h
          rw [SimpleGraph.subst_adj_mk_of_ne hne']
          exact iff_false_intro (fun h ↦ by
            have := (e.symm.map_adj_iff (v := .inl i₁) (w := .inr j₂)).mp h
            simp [SimpleGraph.sum_adj] at this)
        · simp only [SimpleGraph.LabeledGraph.par_graph, SimpleGraph.sum_adj]
          change (Q.subst (fun k ↦ (F k).graph)).Adj ⟨e.toEquiv.symm (.inr j₁), y₁⟩
              ⟨e.toEquiv.symm (.inl i₂), x₂⟩ ↔ False
          have hne' : e.toEquiv.symm (.inr j₁) ≠ e.toEquiv.symm (.inl i₂) :=
            fun h ↦ by cases e.toEquiv.symm.injective h
          rw [SimpleGraph.subst_adj_mk_of_ne hne']
          exact iff_false_intro (fun h ↦ by
            have := (e.symm.map_adj_iff (v := .inr j₁) (w := .inl i₂)).mp h
            simp [SimpleGraph.sum_adj] at this)
        · change (Q.subst (fun k ↦ (F k).graph)).Adj ⟨e.toEquiv.symm (.inr j₁), y₁⟩
              ⟨e.toEquiv.symm (.inr j₂), y₂⟩ ↔
            (P₂.subst (fun j ↦ (F (e.toEquiv.symm (.inr j))).graph)).Adj ⟨j₁, y₁⟩ ⟨j₂, y₂⟩
          rcases eq_or_ne j₁ j₂ with rfl | hne
          · rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
          · have hne' : e.toEquiv.symm (.inr j₁) ≠ e.toEquiv.symm (.inr j₂) :=
              fun h ↦ hne (Sum.inr.inj (e.toEquiv.symm.injective h))
            rw [SimpleGraph.subst_adj_mk_of_ne hne', SimpleGraph.subst_adj_mk_of_ne hne]
            exact e.symm.map_adj_iff (v := .inr j₁) (w := .inr j₂))
      (fun u ↦ by rcases u with ⟨i, x⟩ | ⟨j, y⟩ <;> rfl)).symm
  have hParSide :
      ((SimpleGraph.LabeledGraph.compose P₁
          (fun i ↦ (F (e.toEquiv.symm (.inl i))).toLabeledGraph)).par
        (SimpleGraph.LabeledGraph.compose P₂
          (fun j ↦ (F (e.toEquiv.symm (.inr j))).toLabeledGraph))).Iso
      (L₁.toLabeledGraph.par L₂.toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.sumCongr eL₁.symm.toEquiv eL₂.symm.toEquiv)
      (fun {u v} ↦ by
        rcases u with u | u <;> rcases v with v | v
        · exact eL₁.symm.map_adj_iff (u := u) (v := v)
        · simp only [SimpleGraph.LabeledGraph.par_graph, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, SimpleGraph.sum_adj]
        · simp only [SimpleGraph.LabeledGraph.par_graph, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, SimpleGraph.sum_adj]
        · exact eL₂.symm.map_adj_iff (u := u) (v := v))
      (fun u ↦ match u with | .inl u => eL₁.symm.map_label u | .inr u => eL₂.symm.map_label u)
  exact ((SimpleGraph.FinVertexLabeledGraph.composeIso Q F).trans
    (hMid.trans hParSide)).trans (SimpleGraph.FinVertexLabeledGraph.parIso L₁ L₂).symm

private noncomputable def localComposeJoinIso {n m₁ m₂ : ℕ}
    {Q : SimpleGraph (Fin n)} {P₁ : SimpleGraph (Fin m₁)} {P₂ : SimpleGraph (Fin m₂)}
    (e : Q ≃g (P₁.join P₂)) (F : Fin n → Graph) :
    GraphIso (skeletonCompose Q F)
      (tensGraph (skeletonCompose P₁ (fun i ↦ F (e.toEquiv.symm (.inl i))))
        (skeletonCompose P₂ (fun j ↦ F (e.toEquiv.symm (.inr j))))) := by
  let L₁ := skeletonCompose P₁ (fun i ↦ F (e.toEquiv.symm (.inl i)))
  let L₂ := skeletonCompose P₂ (fun j ↦ F (e.toEquiv.symm (.inr j)))
  let eL₁ := SimpleGraph.FinVertexLabeledGraph.composeIso P₁ (fun i ↦ F (e.toEquiv.symm (.inl i)))
  let eL₂ := SimpleGraph.FinVertexLabeledGraph.composeIso P₂ (fun j ↦ F (e.toEquiv.symm (.inr j)))
  have hMid : (SimpleGraph.LabeledGraph.compose Q (fun k ↦ (F k).toLabeledGraph)).Iso
      ((SimpleGraph.LabeledGraph.compose P₁
          (fun i ↦ (F (e.toEquiv.symm (.inl i))).toLabeledGraph)).tens
        (SimpleGraph.LabeledGraph.compose P₂
          (fun j ↦ (F (e.toEquiv.symm (.inr j))).toLabeledGraph))) :=
    (SimpleGraph.LabeledGraph.Iso.ofEquiv (sigmaSumEquiv e.toEquiv F)
      (fun {u v} ↦ by
        rcases u with ⟨i₁, x₁⟩ | ⟨j₁, y₁⟩ <;> rcases v with ⟨i₂, x₂⟩ | ⟨j₂, y₂⟩
        · change (Q.subst (fun k ↦ (F k).graph)).Adj ⟨e.toEquiv.symm (.inl i₁), x₁⟩
              ⟨e.toEquiv.symm (.inl i₂), x₂⟩ ↔
            (P₁.subst (fun i ↦ (F (e.toEquiv.symm (.inl i))).graph)).Adj ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
          rcases eq_or_ne i₁ i₂ with rfl | hne
          · rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
          · have hne' : e.toEquiv.symm (.inl i₁) ≠ e.toEquiv.symm (.inl i₂) :=
              fun h ↦ hne (Sum.inl.inj (e.toEquiv.symm.injective h))
            rw [SimpleGraph.subst_adj_mk_of_ne hne', SimpleGraph.subst_adj_mk_of_ne hne]
            exact e.symm.map_adj_iff (v := .inl i₁) (w := .inl i₂)
        · change (Q.subst (fun k ↦ (F k).graph)).Adj ⟨e.toEquiv.symm (.inl i₁), x₁⟩
              ⟨e.toEquiv.symm (.inr j₂), y₂⟩ ↔ True
          have hne' : e.toEquiv.symm (.inl i₁) ≠ e.toEquiv.symm (.inr j₂) :=
            fun h ↦ by cases e.toEquiv.symm.injective h
          rw [SimpleGraph.subst_adj_mk_of_ne hne']
          exact iff_true_intro
            ((e.symm.map_adj_iff (v := .inl i₁) (w := .inr j₂)).mpr (by simp))
        · change (Q.subst (fun k ↦ (F k).graph)).Adj ⟨e.toEquiv.symm (.inr j₁), y₁⟩
              ⟨e.toEquiv.symm (.inl i₂), x₂⟩ ↔ True
          have hne' : e.toEquiv.symm (.inr j₁) ≠ e.toEquiv.symm (.inl i₂) :=
            fun h ↦ by cases e.toEquiv.symm.injective h
          rw [SimpleGraph.subst_adj_mk_of_ne hne']
          exact iff_true_intro
            ((e.symm.map_adj_iff (v := .inr j₁) (w := .inl i₂)).mpr (by simp))
        · change (Q.subst (fun k ↦ (F k).graph)).Adj ⟨e.toEquiv.symm (.inr j₁), y₁⟩
              ⟨e.toEquiv.symm (.inr j₂), y₂⟩ ↔
            (P₂.subst (fun j ↦ (F (e.toEquiv.symm (.inr j))).graph)).Adj ⟨j₁, y₁⟩ ⟨j₂, y₂⟩
          rcases eq_or_ne j₁ j₂ with rfl | hne
          · rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
          · have hne' : e.toEquiv.symm (.inr j₁) ≠ e.toEquiv.symm (.inr j₂) :=
              fun h ↦ hne (Sum.inr.inj (e.toEquiv.symm.injective h))
            rw [SimpleGraph.subst_adj_mk_of_ne hne', SimpleGraph.subst_adj_mk_of_ne hne]
            exact e.symm.map_adj_iff (v := .inr j₁) (w := .inr j₂))
      (fun u ↦ by rcases u with ⟨i, x⟩ | ⟨j, y⟩ <;> rfl)).symm
  have hTensSide :
      ((SimpleGraph.LabeledGraph.compose P₁
          (fun i ↦ (F (e.toEquiv.symm (.inl i))).toLabeledGraph)).tens
        (SimpleGraph.LabeledGraph.compose P₂
          (fun j ↦ (F (e.toEquiv.symm (.inr j))).toLabeledGraph))).Iso
      (L₁.toLabeledGraph.tens L₂.toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.sumCongr eL₁.symm.toEquiv eL₂.symm.toEquiv)
      (fun {u v} ↦ by
        rcases u with u | u <;> rcases v with v | v
        · exact eL₁.symm.map_adj_iff (u := u) (v := v)
        · simp only [SimpleGraph.LabeledGraph.tens_graph, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, SimpleGraph.join_adj_inl_inr]
        · simp only [SimpleGraph.LabeledGraph.tens_graph, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, SimpleGraph.join_adj_inr_inl]
        · exact eL₂.symm.map_adj_iff (u := u) (v := v))
      (fun u ↦ match u with | .inl u => eL₁.symm.map_label u | .inr u => eL₂.symm.map_label u)
  exact ((SimpleGraph.FinVertexLabeledGraph.composeIso Q F).trans
    (hMid.trans hTensSide)).trans (SimpleGraph.FinVertexLabeledGraph.tensIso L₁ L₂).symm

private noncomputable def localComposeSubstIso {n k : ℕ}
    {Q : SimpleGraph (Fin n)} {P : SimpleGraph (Fin k)} {H : Fin k → Graph}
    (e : Q ≃g (P.subst (fun j ↦ (H j).graph))) (F : Fin n → Graph) :
    GraphIso (skeletonCompose Q F)
      (skeletonCompose P
        (fun j ↦ skeletonCompose (H j).graph (fun u ↦ F (e.symm ⟨j, u⟩)))) := by
  let Fj (j : Fin k) := fun u : Fin (H j).card ↦ F (e.symm ⟨j, u⟩)
  let M (j : Fin k) : Graph := skeletonCompose (H j).graph (Fj j)
  let eQ := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let ePM := SimpleGraph.FinVertexLabeledGraph.composeIso P M
  let eMj (j : Fin k) := SimpleGraph.FinVertexLabeledGraph.composeIso (H j).graph (Fj j)
  let invF : (j : Fin k) × Fin (M j).card → (i : Fin n) × Fin (F i).card :=
    fun ⟨j, w⟩ ↦ ⟨e.symm ⟨j, (eMj j w).1⟩, (eMj j w).2⟩
  have hinv_bij : Function.Bijective invF := by
    refine ⟨?_, ?_⟩
    · rintro ⟨j₁, w₁⟩ ⟨j₂, w₂⟩ h
      have hju : (⟨j₁, (eMj j₁ w₁).1⟩ : (j : Fin k) × Fin (H j).card) =
          ⟨j₂, (eMj j₂ w₂).1⟩ := e.symm.injective (congrArg Sigma.fst h)
      have hj : j₁ = j₂ := congrArg Sigma.fst hju
      subst hj
      have hu : (eMj j₁ w₁).1 = (eMj j₁ w₂).1 := eq_of_heq (Sigma.mk.inj_iff.mp hju).2
      have h2 : HEq (eMj j₁ w₁).2 (eMj j₁ w₂).2 := (Sigma.mk.inj_iff.mp h).2
      have hw : eMj j₁ w₁ = eMj j₁ w₂ := Sigma.ext hu h2
      exact Sigma.ext rfl (heq_of_eq ((eMj j₁).injective hw))
    · rintro ⟨i, x⟩
      cases hi : e i with
      | mk j u =>
        have hi' : e.symm ⟨j, u⟩ = i := by rw [← hi, e.symm_apply_apply]
        let x' : Fin (Fj j u).card := Fin.cast (congrArg Graph.card (congrArg F hi'.symm)) x
        refine ⟨⟨j, (eMj j).symm ⟨u, x'⟩⟩, ?_⟩
        dsimp only [invF]
        rw [(eMj j).apply_symm_apply]
        exact Sigma.ext hi' (by cases hi'; exact HEq.rfl)
  have hMid : (SimpleGraph.LabeledGraph.compose P (fun j ↦ (M j).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.ofBijective invF hinv_bij)
      (fun {a b} ↦ by
        rcases a with ⟨j₁, w₁⟩; rcases b with ⟨j₂, w₂⟩
        change (Q.subst (fun i ↦ (F i).graph)).Adj
            ⟨e.symm ⟨j₁, (eMj j₁ w₁).1⟩, (eMj j₁ w₁).2⟩
            ⟨e.symm ⟨j₂, (eMj j₂ w₂).1⟩, (eMj j₂ w₂).2⟩ ↔
          (P.subst (fun j ↦ (M j).graph)).Adj ⟨j₁, w₁⟩ ⟨j₂, w₂⟩
        rcases eq_or_ne j₁ j₂ with rfl | hne
        · rw [SimpleGraph.subst_adj_mk_same, ← (eMj j₁).map_adj_iff (u := w₁) (v := w₂)]
          change (Q.subst (fun i ↦ (F i).graph)).Adj _ _ ↔
            ((H j₁).graph.subst (fun u ↦ (Fj j₁ u).graph)).Adj (eMj j₁ w₁) (eMj j₁ w₂)
          cases hw₁ : eMj j₁ w₁ with
          | mk u₁ x₁ =>
            cases hw₂ : eMj j₁ w₂ with
            | mk u₂ x₂ =>
              rcases eq_or_ne u₁ u₂ with rfl | hune
              · rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
              · have hne' : e.symm ⟨j₁, u₁⟩ ≠ e.symm ⟨j₁, u₂⟩ :=
                  fun h ↦ hune (eq_of_heq (Sigma.mk.inj_iff.mp (e.symm.injective h)).2)
                rw [SimpleGraph.subst_adj_mk_of_ne hne', SimpleGraph.subst_adj_mk_of_ne hune]
                have hadj := e.symm.map_adj_iff
                  (v := (⟨j₁, u₁⟩ : (j : Fin k) × Fin (H j).card)) (w := ⟨j₁, u₂⟩)
                rw [hadj, SimpleGraph.subst_adj_mk_same]
        · have hne' : e.symm ⟨j₁, (eMj j₁ w₁).1⟩ ≠ e.symm ⟨j₂, (eMj j₂ w₂).1⟩ :=
            fun h ↦ hne (congrArg Sigma.fst (e.symm.injective h))
          rw [SimpleGraph.subst_adj_mk_of_ne hne', SimpleGraph.subst_adj_mk_of_ne hne]
          have hadj := e.symm.map_adj_iff
            (v := (⟨j₁, (eMj j₁ w₁).1⟩ : (j : Fin k) × Fin (H j).card))
            (w := ⟨j₂, (eMj j₂ w₂).1⟩)
          rw [hadj, SimpleGraph.subst_adj_mk_of_ne hne])
      (fun ⟨j, w⟩ ↦ by
        have hl := (eMj j).map_label w
        exact hl.symm)
  exact (eQ.trans hMid.symm).trans ePM.symm

/-- `badMultiset` decomposes additively over any modular composition `skeletonCompose Q F` with
all fibers nonempty. -/
public theorem badMultiset_compose_all_pos (G : Graph) :
    ∀ {n : ℕ} (Q : SimpleGraph (Fin n)) (F : Fin n → Graph),
      (∀ i, 0 < (F i).card) →
      badMultiset G (skeletonCompose Q F) =
        badMultiset G ⟨n, ⟨Q, fun _ ↦ litA⟩⟩ + ∑ i : Fin n, badMultiset G (F i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q F hF
    let GQ : Graph := ⟨n, ⟨Q, fun _ ↦ litA⟩⟩
    by_cases hn0 : n = 0
    · subst hn0
      have hc : (skeletonCompose Q F).card = 0 := by
        change (SimpleGraph.FinVertexLabeledGraph.compose Q F).card = 0
        rw [SimpleGraph.FinVertexLabeledGraph.compose_card]; simp
      have hGQ : GQ.card < 2 := by change (0 : ℕ) < 2; omega
      rw [badMultiset_of_card_lt_two G _ (by omega),
        badMultiset_of_card_lt_two G GQ hGQ]
      simp
    · by_cases hn1 : n = 1
      · subst hn1
        have hGQ : GQ.card < 2 := by change (1 : ℕ) < 2; omega
        rw [badMultiset_iso G ⟨SimpleGraph.FinVertexLabeledGraph.composeOneIso Q F⟩,
          badMultiset_of_card_lt_two G GQ hGQ, zero_add, Fin.sum_univ_one]
      · rcases lem_newhope_exists GQ (Nat.pos_of_ne_zero hn0) with h1 | h2 | h3 | h4
        · rw [gallaiCase1_iff] at h1; exact absurd h1 hn1
        · rcases (gallaiCase2_iff GQ).mp h2 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
          let e : Q ≃g (A.graph ⊕g B.graph) :=
            eAB.toSimpleGraphIso.trans
              (SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso
          rw [badMultiset_iso G ⟨localComposeSumIso e F⟩, badMultiset_par,
            ih A.card hAlt A.graph _ (fun u ↦ hF _),
            ih B.card hBlt B.graph _ (fun v ↦ hF _),
            badMultiset_iso G ⟨eAB⟩, badMultiset_par,
            badMultiset_eq_of_simpleGraphIso G (H₁ := A) (H₂ := ⟨A.card, ⟨A.graph, fun _ ↦ litA⟩⟩)
              SimpleGraph.Iso.refl,
            badMultiset_eq_of_simpleGraphIso G (H₁ := B) (H₂ := ⟨B.card, ⟨B.graph, fun _ ↦ litA⟩⟩)
              SimpleGraph.Iso.refl,
            sum_equiv_sum_type e.toEquiv (fun i ↦ badMultiset G (F i))]
          ac_rfl
        · rcases (gallaiCase3_iff GQ).mp h3 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
          let e : Q ≃g (A.graph.join B.graph) :=
            eAB.toSimpleGraphIso.trans
              (SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso
          rw [badMultiset_iso G ⟨localComposeJoinIso e F⟩, badMultiset_tens,
            ih A.card hAlt A.graph _ (fun u ↦ hF _),
            ih B.card hBlt B.graph _ (fun v ↦ hF _),
            badMultiset_iso G ⟨eAB⟩, badMultiset_tens,
            badMultiset_eq_of_simpleGraphIso G (H₁ := A) (H₂ := ⟨A.card, ⟨A.graph, fun _ ↦ litA⟩⟩)
              SimpleGraph.Iso.refl,
            badMultiset_eq_of_simpleGraphIso G (H₁ := B) (H₂ := ⟨B.card, ⟨B.graph, fun _ ↦ litA⟩⟩)
              SimpleGraph.Iso.refl,
            sum_equiv_sum_type e.toEquiv (fun i ↦ badMultiset G (F i))]
          ac_rfl
        · rcases (gallaiCase4_iff GQ).mp h4 with ⟨k, P, H, hk, hP, hH, ⟨ePH⟩⟩
          let e : Q ≃g (P.subst (fun j ↦ (H j).graph)) :=
            ePH.toSimpleGraphIso.trans
              (SimpleGraph.FinVertexLabeledGraph.composeIso P H).toSimpleGraphIso
          let Fj (j : Fin k) := fun u : Fin (H j).card ↦ F (e.symm ⟨j, u⟩)
          let M (j : Fin k) : Graph := skeletonCompose (H j).graph (Fj j)
          have hMpos : ∀ j : Fin k, 0 < (M j).card := fun j ↦ by
            change 0 < (SimpleGraph.FinVertexLabeledGraph.compose (H j).graph (Fj j)).card
            rw [SimpleGraph.FinVertexLabeledGraph.compose_card]
            have hle : (H j).card ≤ ∑ u : Fin (H j).card, (Fj j u).card := by
              have hsum := Finset.sum_le_sum fun u
                  (_ : u ∈ (Finset.univ : Finset (Fin (H j).card))) ↦
                Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (hF (e.symm ⟨j, u⟩)))
              simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one] using hsum
            exact lt_of_lt_of_le (hH j).1 hle
          rw [badMultiset_iso G ⟨localComposeSubstIso e F⟩, badMultiset_prime G P M hk hP hMpos,
            badMultiset_iso G ⟨ePH⟩, badMultiset_prime G P H hk hP (fun j ↦ (hH j).1)]
          have hMj : ∀ j : Fin k, badMultiset G (M j) =
              badMultiset G (H j) + ∑ u : Fin (H j).card, badMultiset G (Fj j u) := fun j ↦ by
            rw [ih (H j).card (hH j).2 (H j).graph (Fj j) (fun u ↦ hF _),
              badMultiset_eq_of_simpleGraphIso G
                (H₁ := ⟨(H j).card, ⟨(H j).graph, fun _ ↦ litA⟩⟩) (H₂ := H j)
                SimpleGraph.Iso.refl]
          simp_rw [hMj]
          rw [Finset.sum_add_distrib, add_assoc]
          congr 2
          rw [Fintype.sum_equiv e.toEquiv (fun i ↦ badMultiset G (F i))
            (fun p : (j : Fin k) × Fin (H j).card ↦ badMultiset G (Fj p.1 p.2))]
          · exact (Fintype.sum_sigma
              (fun p : (j : Fin k) × Fin (H j).card ↦ badMultiset G (Fj p.1 p.2))).symm
          · intro i
            cases hs : e i with
            | mk j u =>
              have : e.symm ⟨j, u⟩ = i := by rw [← hs, e.symm_apply_apply]
              simp [Fj, this]

/-- Exact additivity of `badMultiset` under nonempty context plugging `C[A]_R`:
`badMultiset G (C[A]_R) = badMultiset G (C[•]_R) + badMultiset G A` whenever `0 < A.card`. -/
public theorem badMultiset_plug (G C : Graph) (R : Set (Fin C.card)) (A : Graph)
    (hA : 0 < A.card) :
    badMultiset G (contextPlug C R A) =
      badMultiset G (contextPlug C R (atomGraph litA)) + badMultiset G A := by
  have hposA : ∀ k : Fin (C.card + 1),
      0 < (SimpleGraph.FinVertexLabeledGraph.plugFiber C A k).card := fun k ↦ by
    rw [SimpleGraph.FinVertexLabeledGraph.plugFiber_def]
    cases finSumFinEquiv.symm k with
    | inl _ => exact Nat.zero_lt_one
    | inr _ => exact hA
  have hpos1 : ∀ k : Fin (C.card + 1),
      0 < (SimpleGraph.FinVertexLabeledGraph.plugFiber C (atomGraph litA) k).card := fun k ↦ by
    rw [SimpleGraph.FinVertexLabeledGraph.plugFiber_def]
    cases finSumFinEquiv.symm k with
    | inl _ => exact Nat.zero_lt_one
    | inr _ => exact Nat.zero_lt_one
  rw [badMultiset_iso G ⟨SimpleGraph.FinVertexLabeledGraph.plugAsComposeIso C R A litA⟩,
    badMultiset_compose_all_pos G _ _ hposA,
    badMultiset_iso G
      ⟨SimpleGraph.FinVertexLabeledGraph.plugAsComposeIso C R (atomGraph litA) litA⟩,
    badMultiset_compose_all_pos G _ _ hpos1]
  have hsum1 : ∑ k : Fin (C.card + 1),
      badMultiset G (SimpleGraph.FinVertexLabeledGraph.plugFiber C (atomGraph litA) k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [SimpleGraph.FinVertexLabeledGraph.plugFiber_def]
    cases finSumFinEquiv.symm k <;> exact badMultiset_of_card_lt_two G _ (by simp)
  have hsumA : ∑ k : Fin (C.card + 1),
      badMultiset G (SimpleGraph.FinVertexLabeledGraph.plugFiber C A k) = badMultiset G A := by
    rw [sum_equiv_sum_type finSumFinEquiv.symm]
    have hL : ∑ i : Fin C.card,
        badMultiset G (SimpleGraph.FinVertexLabeledGraph.plugFiber C A (finSumFinEquiv (.inl i))) =
        0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [SimpleGraph.FinVertexLabeledGraph.plugFiber_inl]
      exact badMultiset_of_card_lt_two G _ (by simp)
    simpa [SimpleGraph.FinVertexLabeledGraph.plugFiber_inr] using hL
  rw [hsum1, add_zero, hsumA]

/-- `badMultiset` of a composition with possibly empty fibers dominates the sum of fiber
`badMultiset`s. -/
public theorem badMultiset_sum_le_compose (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n))
    (F : Fin n → Graph) :
    ∑ i : Fin n, badMultiset G (F i) ≤ badMultiset G (skeletonCompose Q F) := by
  classical
  let P : Fin n → Prop := fun i ↦ 0 < (F i).card
  let eAct := (Fintype.equivFin {i : Fin n // P i}).symm
  let Q' : SimpleGraph (Fin (Fintype.card {i : Fin n // P i})) := Q.comap (fun j ↦ (eAct j).1)
  let F' : Fin (Fintype.card {i : Fin n // P i}) → Graph := fun j ↦ F (eAct j).1
  have hpi : ∀ (i : Fin n), Fin (F i).card → P i := fun i v ↦ Fin.pos v
  let eqv : ((i : Fin n) × Fin (F i).card) ≃
      ((j : Fin (Fintype.card {i : Fin n // P i})) × Fin (F' j).card) :=
    { toFun := fun ⟨i, v⟩ ↦ ⟨eAct.symm ⟨i, hpi i v⟩, cast (by simp [F', eAct]) v⟩
      invFun := fun ⟨j, v⟩ ↦ ⟨(eAct j).1, v⟩
      left_inv := fun ⟨i, v⟩ ↦ Sigma.ext (by simp [eAct]) (cast_heq _ _)
      right_inv := fun ⟨j, v⟩ ↦ Sigma.ext (by simp [eAct]) (cast_heq _ _) }
  have hIso : (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose Q' (fun j ↦ (F' j).toLabeledGraph)) :=
    (SimpleGraph.LabeledGraph.Iso.ofEquiv eqv.symm
      (fun {x y} ↦ by
        rcases x with ⟨j₁, v₁⟩; rcases y with ⟨j₂, v₂⟩
        change (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)).graph.Adj
          ⟨(eAct j₁).1, v₁⟩ ⟨(eAct j₂).1, v₂⟩ ↔
          (SimpleGraph.LabeledGraph.compose Q' (fun j ↦ (F' j).toLabeledGraph)).graph.Adj
          ⟨j₁, v₁⟩ ⟨j₂, v₂⟩
        by_cases h12 : j₁ = j₂
        · subst h12
          rw [SimpleGraph.LabeledGraph.compose_adj_mk_same,
            SimpleGraph.LabeledGraph.compose_adj_mk_same]
        · have hne : (eAct j₁).1 ≠ (eAct j₂).1 := fun h ↦ h12 (eAct.injective (Subtype.ext h))
          rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne h12]; rfl)
      (fun ⟨_, _⟩ ↦ rfl)).symm
  have eDrop : GraphIso (skeletonCompose Q F) (skeletonCompose Q' F') :=
    (SimpleGraph.FinVertexLabeledGraph.composeIso Q F).trans
      (hIso.trans (SimpleGraph.FinVertexLabeledGraph.composeIso Q' F').symm)
  rw [badMultiset_iso G ⟨eDrop⟩, badMultiset_compose_all_pos G Q' F' (fun j ↦ (eAct j).2)]
  have hsum : ∑ i : Fin n, badMultiset G (F i) = ∑ j, badMultiset G (F' j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P))]
    · refine (Finset.sum_bij (fun j _ ↦ (eAct j).1) ?_ ?_ ?_ ?_).symm
      · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eAct j).2⟩
      · intro j₁ _ j₂ _ h; exact eAct.injective (Subtype.ext h)
      · intro i hi
        refine ⟨eAct.symm ⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, ?_⟩
        simp
      · intro j _; rfl
    · intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_lt, Nat.le_zero] at hi
      exact badMultiset_of_card_lt_two G (F i) (by omega)
  rw [hsum]
  exact Multiset.le_add_left _ _

/-- Any prime graph `Q` of size `r ≥ 4` that is not a subconnector of `G` and embeds into `H`
witnesses an element `x ∈ badMultiset G H` with `r ≤ x`. -/
public theorem exists_mem_badMultiset_ge_of_embedding (G H : Graph) {r : ℕ}
    {Q : SimpleGraph (Fin r)} (hr : 4 ≤ r) (hQ : Q.IsPrimeGraph)
    (hQns : ¬ IsSubconnector Q G) (hEmb : Nonempty (Q ↪g H.graph)) :
    ∃ x ∈ badMultiset G H, r ≤ x := by
  suffices hall : ∀ k : ℕ, ∀ H : Graph, H.card = k → Nonempty (Q ↪g H.graph) →
      ∃ x ∈ badMultiset G H, r ≤ x from hall H.card H rfl hEmb
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hk ⟨f⟩
    have hcard : 4 ≤ H.card := by
      have hle := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hle
      exact le_trans hr hle
    have hpos : 0 < H.card := Nat.lt_of_lt_of_le (by omega) hcard
    rcases lem_newhope_exists H hpos with h1 | h2 | h3 | h4
    · rw [gallaiCase1_iff] at h1; have : H.card = 1 := h1; omega
    · rcases (gallaiCase2_iff H).mp h2 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
      let f' : Q ↪g (A.graph ⊕g B.graph) :=
        ((SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.toEmbedding.comp
          eAB.toSimpleGraphIso.toEmbedding).comp f
      have hconn := hQ.connected_of_three_le (by simp; omega)
      have hsame : ∀ u v : Fin r, (f' u).isLeft = (f' v).isLeft := by
        intro u v
        obtain ⟨p⟩ := hconn u v
        induction p with
        | nil => rfl
        | @cons a b _ hadj _ ihp =>
          have ha' := f'.map_rel_iff.mpr hadj
          cases h1 : f' a <;> cases h2 : f' b
          · rw [h2] at ihp; exact ihp
          · simp [h1, h2] at ha'
          · simp [h1, h2] at ha'
          · rw [h2] at ihp; exact ihp
      rw [badMultiset_iso G ⟨eAB⟩, badMultiset_par]
      cases h0 : f' ⟨0, by omega⟩ with
      | inl a₀ =>
        have hL : ∀ u : Fin r, (f' u).isLeft := fun u ↦ by
          rw [hsame u ⟨0, by omega⟩, h0]; rfl
        let g : Q ↪g A.graph :=
          { toFun := fun u ↦ (f' u).getLeft (hL u)
            inj' := fun u v h ↦ f'.injective (by
              obtain ⟨x, hx⟩ := Sum.isLeft_iff.mp (hL u)
              obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (hL v)
              rw [hx, hy]; simp only [hx, hy, Sum.getLeft_inl] at h; rw [h])
            map_rel_iff' := fun {u v} ↦ by
              change A.graph.Adj ((f' u).getLeft (hL u)) ((f' v).getLeft (hL v)) ↔ Q.Adj u v
              obtain ⟨x, hx⟩ := Sum.isLeft_iff.mp (hL u)
              obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (hL v)
              have hadj := f'.map_rel_iff (a := u) (b := v)
              simpa [hx, hy] using hadj }
        obtain ⟨x, hx, hrx⟩ := ih A.card (hk ▸ hAlt) A rfl ⟨g⟩
        exact ⟨x, Multiset.mem_add.mpr (Or.inl hx), hrx⟩
      | inr b₀ =>
        have hR : ∀ u : Fin r, (f' u).isRight := fun u ↦ by
          have := hsame u ⟨0, by omega⟩
          rw [h0] at this; cases hu : f' u <;> simp [hu] at this ⊢
        let g : Q ↪g B.graph :=
          { toFun := fun u ↦ (f' u).getRight (hR u)
            inj' := fun u v h ↦ f'.injective (by
              obtain ⟨x, hx⟩ := Sum.isRight_iff.mp (hR u)
              obtain ⟨y, hy⟩ := Sum.isRight_iff.mp (hR v)
              rw [hx, hy]; simp only [hx, hy, Sum.getRight_inr] at h; rw [h])
            map_rel_iff' := fun {u v} ↦ by
              change B.graph.Adj ((f' u).getRight (hR u)) ((f' v).getRight (hR v)) ↔ Q.Adj u v
              obtain ⟨x, hx⟩ := Sum.isRight_iff.mp (hR u)
              obtain ⟨y, hy⟩ := Sum.isRight_iff.mp (hR v)
              have hadj := f'.map_rel_iff (a := u) (b := v)
              simpa [hx, hy] using hadj }
        obtain ⟨x, hx, hrx⟩ := ih B.card (hk ▸ hBlt) B rfl ⟨g⟩
        exact ⟨x, Multiset.mem_add.mpr (Or.inr hx), hrx⟩
    · rcases (gallaiCase3_iff H).mp h3 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
      let f' : Q ↪g (A.graph.join B.graph) :=
        ((SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.toEmbedding.comp
          eAB.toSimpleGraphIso.toEmbedding).comp f
      have hconn := hQ.connected_compl_of_three_le (by simp; omega)
      have hsame : ∀ u v : Fin r, (f' u).isLeft = (f' v).isLeft := by
        intro u v
        obtain ⟨p⟩ := hconn u v
        induction p with
        | nil => rfl
        | @cons a b _ hadj _ ihp =>
          have hno : ¬ (A.graph.join B.graph).Adj (f' a) (f' b) :=
            fun h ↦ hadj.2 (f'.map_rel_iff.mp h)
          cases h1 : f' a <;> cases h2 : f' b
          · rw [h2] at ihp; exact ihp
          · simp [h1, h2] at hno
          · simp [h1, h2] at hno
          · rw [h2] at ihp; exact ihp
      rw [badMultiset_iso G ⟨eAB⟩, badMultiset_tens]
      cases h0 : f' ⟨0, by omega⟩ with
      | inl a₀ =>
        have hL : ∀ u : Fin r, (f' u).isLeft := fun u ↦ by
          rw [hsame u ⟨0, by omega⟩, h0]; rfl
        let g : Q ↪g A.graph :=
          { toFun := fun u ↦ (f' u).getLeft (hL u)
            inj' := fun u v h ↦ f'.injective (by
              obtain ⟨x, hx⟩ := Sum.isLeft_iff.mp (hL u)
              obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (hL v)
              rw [hx, hy]; simp only [hx, hy, Sum.getLeft_inl] at h; rw [h])
            map_rel_iff' := fun {u v} ↦ by
              change A.graph.Adj ((f' u).getLeft (hL u)) ((f' v).getLeft (hL v)) ↔ Q.Adj u v
              obtain ⟨x, hx⟩ := Sum.isLeft_iff.mp (hL u)
              obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (hL v)
              have hadj := f'.map_rel_iff (a := u) (b := v)
              simpa [hx, hy] using hadj }
        obtain ⟨x, hx, hrx⟩ := ih A.card (hk ▸ hAlt) A rfl ⟨g⟩
        exact ⟨x, Multiset.mem_add.mpr (Or.inl hx), hrx⟩
      | inr b₀ =>
        have hR : ∀ u : Fin r, (f' u).isRight := fun u ↦ by
          have := hsame u ⟨0, by omega⟩
          rw [h0] at this; cases hu : f' u <;> simp [hu] at this ⊢
        let g : Q ↪g B.graph :=
          { toFun := fun u ↦ (f' u).getRight (hR u)
            inj' := fun u v h ↦ f'.injective (by
              obtain ⟨x, hx⟩ := Sum.isRight_iff.mp (hR u)
              obtain ⟨y, hy⟩ := Sum.isRight_iff.mp (hR v)
              rw [hx, hy]; simp only [hx, hy, Sum.getRight_inr] at h; rw [h])
            map_rel_iff' := fun {u v} ↦ by
              change B.graph.Adj ((f' u).getRight (hR u)) ((f' v).getRight (hR v)) ↔ Q.Adj u v
              obtain ⟨x, hx⟩ := Sum.isRight_iff.mp (hR u)
              obtain ⟨y, hy⟩ := Sum.isRight_iff.mp (hR v)
              have hadj := f'.map_rel_iff (a := u) (b := v)
              simpa [hx, hy] using hadj }
        obtain ⟨x, hx, hrx⟩ := ih B.card (hk ▸ hBlt) B rfl ⟨g⟩
        exact ⟨x, Multiset.mem_add.mpr (Or.inr hx), hrx⟩
    · rcases (gallaiCase4_iff H).mp h4 with ⟨s, R, F, hs, hR, hF, ⟨eRF⟩⟩
      let f' : Q ↪g R.subst (fun i ↦ (F i).graph) :=
        ((SimpleGraph.FinVertexLabeledGraph.composeIso R F).toSimpleGraphIso.toEmbedding.comp
          eRF.toSimpleGraphIso.toEmbedding).comp f
      rw [badMultiset_iso G ⟨eRF⟩, badMultiset_prime G R F hs hR (fun i ↦ (hF i).1)]
      by_cases hinj : Function.Injective (fun u : Fin r ↦ (f' u).1)
      · let fQR : Q ↪g R :=
          { toFun := fun u ↦ (f' u).1
            inj' := hinj
            map_rel_iff' := fun {u v} ↦ by
              rcases eq_or_ne u v with rfl | huv
              · simp
              · have h1 := f'.map_rel_iff (a := u) (b := v)
                rw [SimpleGraph.subst_adj_mk_of_ne (hinj.ne huv)] at h1
                exact h1 }
        have hrs : r ≤ s := by
          have := Fintype.card_le_of_injective fQR fQR.injective
          simpa using this
        have hRns : ¬ IsSubconnector R G := fun hRG ↦ hQns (by
          rw [isSubconnector_iff_embedding (by omega) hQ]
          exact ⟨((isSubconnector_iff_embedding (by omega) hR G).mp hRG).some.comp fQR⟩)
        refine ⟨s, Multiset.mem_add.mpr (Or.inl ?_), hrs⟩
        rw [badRoot_eq_singleton hs hR hRns]
        exact Multiset.mem_singleton_self s
      · unfold Function.Injective at hinj
        push Not at hinj
        obtain ⟨u₁, u₂, hEq, hne⟩ := hinj
        let i₀ : Fin s := (f' u₁).1
        let Mset : Set (Fin r) := {x | (f' x).1 = i₀}
        have hMmod : Q.IsModule Mset := by
          intro z hz x y hx hy
          have hzx : (f' z).1 ≠ (f' x).1 := by
            change (f' z).1 ≠ i₀ at hz; change (f' x).1 = i₀ at hx; rw [hx]; exact hz
          have hzy : (f' z).1 ≠ (f' y).1 := by
            change (f' z).1 ≠ i₀ at hz; change (f' y).1 = i₀ at hy; rw [hy]; exact hz
          rw [← f'.map_rel_iff, ← f'.map_rel_iff, SimpleGraph.subst_adj_mk_of_ne hzx,
            SimpleGraph.subst_adj_mk_of_ne hzy, hx, hy]
        have hMuniv : Mset = Set.univ :=
          (hQ hMmod).resolve_right (Set.not_subsingleton_iff.mpr ⟨u₁, rfl, u₂, hEq.symm, hne⟩)
        have hall : ∀ u : Fin r, (f' u).1 = i₀ := fun u ↦ by
          have : u ∈ Mset := hMuniv ▸ Set.mem_univ u
          exact this
        have hcast_mk : ∀ (x : (j : Fin s) × Fin (F j).card) (hx : x.1 = i₀),
            (⟨i₀, hx ▸ x.2⟩ : (j : Fin s) × Fin (F j).card) = x := fun x hx ↦ by
          rcases x with ⟨j, a⟩; dsimp at hx; subst hx; rfl
        let g : Q ↪g (F i₀).graph :=
          { toFun := fun u ↦ (hall u) ▸ (f' u).2
            inj' := fun u v h ↦ f'.injective (by
              rw [← hcast_mk (f' u) (hall u), ← hcast_mk (f' v) (hall v)]
              exact congrArg (Sigma.mk i₀) h)
            map_rel_iff' := fun {u v} ↦ by
              have h1 := f'.map_rel_iff (a := u) (b := v)
              rw [← hcast_mk (f' u) (hall u), ← hcast_mk (f' v) (hall v),
                SimpleGraph.subst_adj_mk_same] at h1
              exact h1 }
        obtain ⟨x, hx, hrx⟩ := ih (F i₀).card (hk ▸ (hF i₀).2) (F i₀) rfl ⟨g⟩
        exact ⟨x, Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr ⟨i₀, Finset.mem_univ _, hx⟩)),
          hrx⟩

/-- A prime module `W` of `H` presented directly by its `n ≥ 4` nonempty disjoint vertex fibers
and prime skeleton `P : SimpleGraph (Fin n)`. -/
public structure PrimeModule (H : Graph) (n : ℕ) (P : SimpleGraph (Fin n)) where
  hn : 4 ≤ n
  hP : P.IsPrimeGraph
  /-- Vertex fiber corresponding to each vertex `i : Fin n` of the prime skeleton `P`. -/
  fiber : Fin n → Set (Fin H.card)
  nonempty : ∀ i, (fiber i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (fiber i) (fiber j)
  cross_adj : ∀ i j, i ≠ j → ∀ u ∈ fiber i, ∀ v ∈ fiber j, H.graph.Adj u v ↔ P.Adj i j
  isModule : IsModule H (⋃ i, fiber i)

/-- The vertex support `⋃ i, pm.fiber i` of a prime module. -/
@[expose] public def PrimeModule.support {H : Graph} {n : ℕ} {P : SimpleGraph (Fin n)}
    (pm : PrimeModule H n P) : Set (Fin H.card) :=
  ⋃ i, pm.fiber i

public theorem PrimeModule.support_def {H : Graph} {n : ℕ} {P : SimpleGraph (Fin n)}
    (pm : PrimeModule H n P) : pm.support = ⋃ i, pm.fiber i := rfl

public theorem PrimeModule.fiber_subset_support {H : Graph} {n : ℕ} {P : SimpleGraph (Fin n)}
    (pm : PrimeModule H n P) (i : Fin n) : pm.fiber i ⊆ pm.support :=
  Set.subset_iUnion pm.fiber i

public theorem PrimeModule.fiber_isModule {H : Graph} {n : ℕ} {P : SimpleGraph (Fin n)}
    (pm : PrimeModule H n P) (i : Fin n) : IsModule H (pm.fiber i) := by
  intro v hv x y hx hy
  by_cases hvs : v ∈ pm.support
  · rw [PrimeModule.support_def, Set.mem_iUnion] at hvs
    rcases hvs with ⟨j, hj⟩
    have hji : j ≠ i := fun h ↦ hv (h ▸ hj)
    rw [pm.cross_adj j i hji v hj x hx, pm.cross_adj j i hji v hj y hy]
  · exact pm.isModule hvs (pm.fiber_subset_support i hx) (pm.fiber_subset_support i hy)

/-- Pullback of a `PrimeModule` along a labeled graph isomorphism. -/
public def PrimeModule.pullback {X Y : Graph} (e : GraphIso X Y) {n : ℕ}
    {P : SimpleGraph (Fin n)} (pm : PrimeModule Y n P) : PrimeModule X n P where
  hn := pm.hn
  hP := pm.hP
  fiber := fun i ↦ e ⁻¹' pm.fiber i
  nonempty := fun i ↦ by
    obtain ⟨y, hy⟩ := pm.nonempty i
    exact ⟨e.symm y, by simpa using hy⟩
  disjoint := fun i j hne ↦ (pm.disjoint i j hne).preimage e
  cross_adj := fun i j hne u hu v hv ↦ by
    rw [← e.map_adj_iff]
    exact pm.cross_adj i j hne (e u) hu (e v) hv
  isModule := by
    intro v hv x y hx hy
    have hv' : e v ∉ pm.support := fun hmem ↦ hv (by
      rw [PrimeModule.support_def, Set.mem_iUnion] at hmem
      rw [Set.mem_iUnion]; exact hmem)
    have hx' : e x ∈ pm.support := by
      rw [Set.mem_iUnion] at hx; rw [PrimeModule.support_def, Set.mem_iUnion]; exact hx
    have hy' : e y ∈ pm.support := by
      rw [Set.mem_iUnion] at hy; rw [PrimeModule.support_def, Set.mem_iUnion]; exact hy
    rw [← e.map_adj_iff, ← e.map_adj_iff]
    exact pm.isModule hv' hx' hy'

private def primeModule_of_compose_fiber {m n : ℕ} (Q : SimpleGraph (Fin m)) (F : Fin m → Graph)
    (j₀ : Fin m) {P : SimpleGraph (Fin n)} (pm : PrimeModule (F j₀) n P) :
    PrimeModule (skeletonCompose Q F) n P where
  hn := pm.hn
  hP := pm.hP
  fiber := fun i ↦ (fun u : Fin (F j₀).card ↦
      (SimpleGraph.FinVertexLabeledGraph.composeIso Q F).symm ⟨j₀, u⟩) '' pm.fiber i
  nonempty := fun i ↦ (pm.nonempty i).image _
  disjoint := fun i j hne ↦ Set.disjoint_image_of_injective
    ((SimpleGraph.FinVertexLabeledGraph.composeIso Q F).symm.injective.comp
      (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    (pm.disjoint i j hne)
  cross_adj := fun i j hne u hu v hv ↦ by
    rcases hu with ⟨a, ha, rfl⟩; rcases hv with ⟨b, hb, rfl⟩
    have h1 := (SimpleGraph.FinVertexLabeledGraph.composeIso Q F).symm.map_adj_iff
      (u := ⟨j₀, a⟩) (v := ⟨j₀, b⟩)
    rw [SimpleGraph.LabeledGraph.compose_adj_mk_same] at h1
    exact h1.trans (pm.cross_adj i j hne a ha b hb)
  isModule := by
    intro v hv x y hx hy
    rw [Set.mem_iUnion] at hx hy
    rcases hx with ⟨i, a, ha, rfl⟩; rcases hy with ⟨j, b, hb, rfl⟩
    let eC := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
    have h1 := eC.map_adj_iff (u := v) (v := eC.symm ⟨j₀, a⟩)
    have h2 := eC.map_adj_iff (u := v) (v := eC.symm ⟨j₀, b⟩)
    rw [eC.apply_symm_apply] at h1 h2
    rw [← h1, ← h2]
    cases hs : eC v with
    | mk k c =>
      rcases eq_or_ne k j₀ with rfl | hne
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same,
          SimpleGraph.LabeledGraph.compose_adj_mk_same]
        have hc : c ∉ pm.support := fun hmem ↦ hv (by
          rw [PrimeModule.support_def, Set.mem_iUnion] at hmem
          rcases hmem with ⟨r, hr⟩
          rw [Set.mem_iUnion]
          exact ⟨r, c, hr,
            by dsimp only; exact eC.injective ((eC.apply_symm_apply _).trans hs.symm)⟩)
        exact pm.isModule hc (pm.fiber_subset_support i ha) (pm.fiber_subset_support j hb)
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne,
          SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]

private def primeModule_of_compose_root {n : ℕ} (P : SimpleGraph (Fin n)) (F : Fin n → Graph)
    (hn : 4 ≤ n) (hP : P.IsPrimeGraph) (hF : ∀ i, 0 < (F i).card) :
    PrimeModule (skeletonCompose P F) n P where
  hn := hn
  hP := hP
  fiber := fun i ↦ Set.range fun u : Fin (F i).card ↦
    (SimpleGraph.FinVertexLabeledGraph.composeIso P F).symm ⟨i, u⟩
  nonempty := fun i ↦
    ⟨(SimpleGraph.FinVertexLabeledGraph.composeIso P F).symm ⟨i, ⟨0, hF i⟩⟩, ⟨0, hF i⟩, rfl⟩
  disjoint := fun i j hne ↦ Set.disjoint_left.mpr fun x hx hy ↦ by
    rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, hb⟩
    have h1 := (SimpleGraph.FinVertexLabeledGraph.composeIso P F).symm.injective hb
    exact hne (Sigma.mk.inj_iff.mp h1).1.symm
  cross_adj := fun i j hne u hu v hv ↦ by
    rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
    have h1 := (SimpleGraph.FinVertexLabeledGraph.composeIso P F).symm.map_adj_iff
      (u := ⟨i, a⟩) (v := ⟨j, b⟩)
    rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne] at h1
    exact h1
  isModule := by
    intro v hv
    exfalso
    apply hv
    rw [Set.mem_iUnion]
    let eC := SimpleGraph.FinVertexLabeledGraph.composeIso P F
    cases hs : eC v with
    | mk i a =>
      exact ⟨i, a, by dsimp only; exact eC.injective ((eC.apply_symm_apply _).trans hs.symm)⟩

private theorem induce_compl_singleton_iso_compose {n : ℕ} (Q : SimpleGraph (Fin n))
    (F : Fin n → Graph) (i₀ : Fin n) (a : Fin (F i₀).card) :
    GraphEquiv
      ((skeletonCompose Q F).induce
        {(SimpleGraph.FinVertexLabeledGraph.composeIso Q F).symm ⟨i₀, a⟩}ᶜ)
      (skeletonCompose Q (Function.update F i₀ ((F i₀).induce {a}ᶜ))) := by
  let eC := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let F' := Function.update F i₀ ((F i₀).induce {a}ᶜ)
  let S : Set (Fin (skeletonCompose Q F).card) := {eC.symm ⟨i₀, a⟩}ᶜ
  let eInd := SimpleGraph.FinVertexLabeledGraph.induceIso (skeletonCompose Q F) S
  let eF0 := SimpleGraph.FinVertexLabeledGraph.induceIso (F i₀) ({a}ᶜ : Set (Fin (F i₀).card))
  let eOut := SimpleGraph.FinVertexLabeledGraph.composeIso Q F'
  let invF : ((i : Fin n) × Fin (F' i).card) → S := fun ⟨i, w⟩ ↦
    if hi : i = i₀ then
      let x := eF0 (Fin.cast (congrArg Graph.card (by subst hi; simp [F'])) w)
      ⟨eC.symm ⟨i₀, x.1⟩, fun h ↦ x.2 (by
        have h1 := eC.symm.injective (Set.mem_singleton_iff.mp h)
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2)⟩
    else
      ⟨eC.symm ⟨i, Fin.cast (congrArg Graph.card (by simp [F', hi])) w⟩, fun h ↦ by
        have h1 := eC.symm.injective (Set.mem_singleton_iff.mp h)
        exact hi (Sigma.mk.inj_iff.mp h1).1⟩
  have hinv_inj : Function.Injective invF := by
    rintro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ h
    dsimp only [invF] at h
    by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
    · subst h1; subst h2
      simp only [dite_true] at h
      have hval := eC.symm.injective (congrArg Subtype.val h)
      have hx := eq_of_heq (Sigma.mk.inj_iff.mp hval).2
      have hcast := eF0.injective (Subtype.ext hx)
      have hw : w₁.1 = w₂.1 := by simpa using congrArg Fin.val hcast
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hw))
    · subst h1
      simp only [dite_true, h2, dite_false] at h
      have hval := eC.symm.injective (congrArg Subtype.val h)
      exact (h2 (Sigma.mk.inj_iff.mp hval).1.symm).elim
    · subst h2
      simp only [h1, dite_false, dite_true] at h
      have hval := eC.symm.injective (congrArg Subtype.val h)
      exact (h1 (Sigma.mk.inj_iff.mp hval).1).elim
    · simp only [h1, h2, dite_false] at h
      have hval := eC.symm.injective (congrArg Subtype.val h)
      have hi : i₁ = i₂ := (Sigma.mk.inj_iff.mp hval).1
      subst hi
      have hw := eq_of_heq (Sigma.mk.inj_iff.mp hval).2
      have hw' : w₁.1 = w₂.1 := by simpa using congrArg Fin.val hw
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hw'))
  have hinv_surj : Function.Surjective invF := by
    rintro ⟨v, hv⟩
    cases h : eC v with
    | mk i u =>
      have hcast : ∀ {a b : ℕ} (h1 : a = b) (h2 : b = a) (x : Fin a),
          Fin.cast h2 (Fin.cast h1 x) = x := fun _ _ _ ↦ Fin.ext rfl
      by_cases hi : i = i₀
      · subst hi
        have hu : u ≠ a := fun hux ↦ hv (by
          rw [hux] at h
          exact Set.mem_singleton_iff.mpr (eC.injective (h.trans (eC.apply_symm_apply _).symm)))
        refine ⟨⟨i, Fin.cast (congrArg Graph.card (by simp [F'])) (eF0.symm ⟨u, hu⟩)⟩, ?_⟩
        apply Subtype.ext
        simp only [invF, dite_true]
        rw [hcast, eF0.apply_symm_apply]
        exact eC.injective ((eC.apply_symm_apply _).trans h.symm)
      · refine ⟨⟨i, Fin.cast (congrArg Graph.card (by simp [F', hi])) u⟩, ?_⟩
        apply Subtype.ext
        simp only [invF, hi, dite_false]
        rw [hcast]
        exact eC.injective ((eC.apply_symm_apply _).trans h.symm)
  let eqv := Equiv.ofBijective invF ⟨hinv_inj, hinv_surj⟩
  have hMid : (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F' i).toLabeledGraph)).Iso
      ((skeletonCompose Q F).toLabeledGraph.induce S) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with ⟨i₁, w₁⟩; rcases y with ⟨i₂, w₂⟩
        change (skeletonCompose Q F).graph.Adj (invF ⟨i₁, w₁⟩).1 (invF ⟨i₂, w₂⟩).1 ↔
          (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F' i).toLabeledGraph)).graph.Adj
            ⟨i₁, w₁⟩ ⟨i₂, w₂⟩
        dsimp only [invF]
        have hcast_adj : ∀ {G₁ G₂ : Graph} (h : G₁ = G₂) (p q : Fin G₁.card),
            G₂.graph.Adj (Fin.cast (congrArg Graph.card h) p)
              (Fin.cast (congrArg Graph.card h) q) ↔ G₁.graph.Adj p q := by
          rintro G₁ _ rfl p q; rfl
        by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
        · subst h1; subst h2
          simp only [dite_true]
          rw [eC.symm.map_adj_iff, SimpleGraph.LabeledGraph.compose_adj_mk_same,
            SimpleGraph.LabeledGraph.compose_adj_mk_same]
          have hA := eF0.map_adj_iff
            (u := Fin.cast (congrArg Graph.card (by simp [F'])) w₁)
            (v := Fin.cast (congrArg Graph.card (by simp [F'])) w₂)
          exact hA.trans (hcast_adj (by simp [F'] : F' i₂ = (F i₂).induce {a}ᶜ) w₁ w₂)
        · subst h1
          have hne : i₁ ≠ i₂ := fun h ↦ h2 h.symm
          simp only [dite_true, h2, dite_false]
          rw [eC.symm.map_adj_iff, SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]
        · subst h2
          simp only [h1, dite_false, dite_true]
          rw [eC.symm.map_adj_iff, SimpleGraph.LabeledGraph.compose_adj_mk_of_ne h1,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne h1]
        · simp only [h1, h2, dite_false]
          rw [eC.symm.map_adj_iff]
          rcases eq_or_ne i₁ i₂ with rfl | hne
          · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same,
              SimpleGraph.LabeledGraph.compose_adj_mk_same]
            exact hcast_adj (by simp [F', h1] : F' i₁ = F i₁) w₁ w₂
          · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne,
              SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne])
      (fun ⟨i, w⟩ ↦ by
        change (skeletonCompose Q F).label (invF ⟨i, w⟩).1 = (F' i).label w
        dsimp only [invF]
        have hcast_lbl : ∀ {G₁ G₂ : Graph} (h : G₁ = G₂) (p : Fin G₁.card),
            G₂.label (Fin.cast (congrArg Graph.card h) p) = G₁.label p := by
          rintro G₁ _ rfl p; rfl
        by_cases hi : i = i₀
        · subst hi
          simp only [dite_true]
          have h1 := eC.symm.map_label ⟨i,
            (eF0 (Fin.cast (congrArg Graph.card (by simp [F'])) w)).1⟩
          change (skeletonCompose Q F).label (eC.symm ⟨i, _⟩) = (F i).label _ at h1
          rw [h1]
          have h2 := eF0.map_label (Fin.cast (congrArg Graph.card (by simp [F'])) w)
          exact h2.trans (hcast_lbl (by simp [F'] : F' i = (F i).induce {a}ᶜ) w)
        · simp only [hi, dite_false]
          have h1 := eC.symm.map_label ⟨i, Fin.cast (congrArg Graph.card (by simp [F', hi])) w⟩
          change (skeletonCompose Q F).label (eC.symm ⟨i, _⟩) = (F i).label _ at h1
          rw [h1]
          exact hcast_lbl (by simp [F', hi] : F' i = F i) w)
  exact ⟨eInd.trans (hMid.symm.trans eOut.symm)⟩

private noncomputable def composeRemoveEmpty {m : ℕ} (Q : SimpleGraph (Fin (m + 1)))
    (F : Fin (m + 1) → Graph) (i₀ : Fin (m + 1)) (h0 : (F i₀).card = 0) :
    GraphIso (skeletonCompose Q F)
      (skeletonCompose (Q.comap i₀.succAbove) (fun j ↦ F (i₀.succAbove j))) := by
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let e2 := SimpleGraph.FinVertexLabeledGraph.composeIso (Q.comap i₀.succAbove)
    (fun j ↦ F (i₀.succAbove j))
  have hne : ∀ (i : Fin (m + 1)), Fin (F i).card → i ≠ i₀ := fun i u h ↦ by
    subst h; have := u.isLt; omega
  have hex : ∀ (i : Fin (m + 1)), i ≠ i₀ → ∃ j : Fin m, i₀.succAbove j = i :=
    fun i hi ↦ Fin.exists_succAbove_eq hi
  let eqv : ((i : Fin (m + 1)) × Fin (F i).card) ≃
      ((j : Fin m) × Fin (F (i₀.succAbove j)).card) :=
    { toFun := fun ⟨i, u⟩ ↦
        let h := hex i (hne i u)
        ⟨Classical.choose h,
          Fin.cast (congrArg Graph.card (congrArg F (Classical.choose_spec h).symm)) u⟩
      invFun := fun ⟨j, u⟩ ↦ ⟨i₀.succAbove j, u⟩
      left_inv := fun ⟨i, u⟩ ↦ by
        dsimp only
        refine Sigma.ext (Classical.choose_spec (hex i (hne i u))) ?_
        have hspec := Classical.choose_spec (hex i (hne i u))
        have hcast : ∀ {a b : Fin (m + 1)} (h : a = b) (x : Fin (F b).card),
            HEq (Fin.cast (congrArg Graph.card (congrArg F h.symm)) x) x := by
          rintro a _ rfl x; exact HEq.rfl
        exact hcast hspec u
      right_inv := fun ⟨j, u⟩ ↦ by
        dsimp only
        have hspec := Classical.choose_spec (hex (i₀.succAbove j) (hne _ u))
        have hjeq : Classical.choose (hex (i₀.succAbove j) (hne _ u)) = j :=
          Fin.succAbove_right_injective hspec
        refine Sigma.ext hjeq ?_
        have hcast : ∀ {a b : Fin m} (h : a = b) (x : Fin (F (i₀.succAbove b)).card),
            HEq (Fin.cast (congrArg Graph.card (congrArg F (congrArg i₀.succAbove h.symm))) x)
              x := by
          rintro a _ rfl x; exact HEq.rfl
        exact hcast hjeq u }
  have hMid : (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose (Q.comap i₀.succAbove)
        (fun j ↦ (F (i₀.succAbove j)).toLabeledGraph)) :=
    (SimpleGraph.LabeledGraph.Iso.ofEquiv eqv.symm
      (fun {x y} ↦ by
        rcases x with ⟨j₁, u₁⟩; rcases y with ⟨j₂, u₂⟩
        change (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)).graph.Adj
          ⟨i₀.succAbove j₁, u₁⟩ ⟨i₀.succAbove j₂, u₂⟩ ↔
          (SimpleGraph.LabeledGraph.compose (Q.comap i₀.succAbove)
            (fun j ↦ (F (i₀.succAbove j)).toLabeledGraph)).graph.Adj ⟨j₁, u₁⟩ ⟨j₂, u₂⟩
        rcases eq_or_ne j₁ j₂ with rfl | hne'
        · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same,
            SimpleGraph.LabeledGraph.compose_adj_mk_same]
        · have hne2 : i₀.succAbove j₁ ≠ i₀.succAbove j₂ := Fin.succAbove_right_injective.ne hne'
          rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne2,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne']; rfl)
      (fun ⟨_, _⟩ ↦ rfl)).symm
  exact e1.trans (hMid.trans e2.symm)

/-- Single-vertex deletion lemma for `badMultiset`: deleting a vertex `v` from `X` either leaves
`badMultiset G` unchanged, or destroys a unique bad prime module `pm` of `X` of size `m ≥ 4`
containing `{v}` as a singleton fiber, replacing `{m}` by elements strictly smaller than `m`. -/
public theorem badMultiset_delete_vertex (G : Graph) :
    ∀ k : ℕ, ∀ (X : Graph), X.card = k → ∀ (v : Fin X.card),
      badMultiset G (X.induce {v}ᶜ) = badMultiset G X ∨
        ∃ (m : ℕ) (P : SimpleGraph (Fin m)) (pm : PrimeModule X m P) (i₀ : Fin m)
          (S_rest S_small : Multiset ℕ),
          ¬ IsSubconnector P G ∧
          pm.fiber i₀ = {v} ∧
          badMultiset G X = {m} + S_rest ∧
          badMultiset G (X.induce {v}ᶜ) = S_small + S_rest ∧
          ∀ x ∈ S_small, x < m := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X hk v
    by_cases h2 : 2 ≤ X.card
    · obtain ⟨n, Q, F, hn2, hF, ⟨eQF⟩, hcase⟩ :=
        SimpleGraph.FinVertexLabeledGraph.exists_firstStage_nary_decomp (G := X) h2
      let eC := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
      cases hs : eC (eQF v) with
      | mk i₀ a =>
        have hev : eQF v = eC.symm ⟨i₀, a⟩ := eC.injective (hs.trans (eC.apply_symm_apply _).symm)
        let F' := Function.update F i₀ ((F i₀).induce {a}ᶜ)
        have eDel : GraphEquiv (X.induce {v}ᶜ) (skeletonCompose Q F') :=
          def_equiv_trans
            ⟨SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr eQF fun u ↦ by
              dsimp only [eC] at hev
              simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← hev, eQF.injective.eq_iff]⟩
            (induce_compl_singleton_iso_compose Q F i₀ a)
        have hcardDel : ((F i₀).induce {a}ᶜ).card + 1 = (F i₀).card := by
          have eInd := SimpleGraph.FinVertexLabeledGraph.induceIso (F i₀)
            ({a}ᶜ : Set (Fin (F i₀).card))
          have h1 := Fintype.card_congr eInd.toEquiv
          simp only [Fintype.card_fin] at h1
          have h2' : Fintype.card (({a}ᶜ : Set (Fin (F i₀).card))) = (F i₀).card - 1 := by
            classical
            change Fintype.card {x : Fin (F i₀).card // x ≠ a} = (F i₀).card - 1
            rw [Fintype.card_subtype_compl]
            simp
          have hpos := (hF i₀).1
          omega
        have hsum : ∑ i : Fin n, badMultiset G (F i) =
            badMultiset G (F i₀) + ∑ i ∈ Finset.univ.erase i₀, badMultiset G (F i) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        have hsum' : ∑ i : Fin n, badMultiset G (F' i) =
            badMultiset G ((F i₀).induce {a}ᶜ) +
              ∑ i ∈ Finset.univ.erase i₀, badMultiset G (F i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [F', Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hQroot : ∀ (hQ0 : badMultiset G ⟨n, ⟨Q, fun _ ↦ litA⟩⟩ = 0),
            badMultiset G (X.induce {v}ᶜ) = badMultiset G X ∨
              ∃ (m : ℕ) (P : SimpleGraph (Fin m)) (pm : PrimeModule X m P) (j₀ : Fin m)
                (S_rest S_small : Multiset ℕ),
                ¬ IsSubconnector P G ∧ pm.fiber j₀ = {v} ∧
                badMultiset G X = {m} + S_rest ∧
                badMultiset G (X.induce {v}ᶜ) = S_small + S_rest ∧
                ∀ x ∈ S_small, x < m := by
          intro hQ0
          have hXeq : badMultiset G X = ∑ i : Fin n, badMultiset G (F i) := by
            rw [badMultiset_iso G ⟨eQF⟩, badMultiset_compose_all_pos G Q F (fun i ↦ (hF i).1),
              hQ0, zero_add]
          by_cases h2f : 2 ≤ (F i₀).card
          · have hF'pos : ∀ i, 0 < (F' i).card := fun i ↦ by
              by_cases hi : i = i₀
              · subst hi; simp only [F', Function.update_self]; omega
              · simp only [F', Function.update_of_ne hi]; exact (hF i).1
            have hX'eq : badMultiset G (X.induce {v}ᶜ) = ∑ i : Fin n, badMultiset G (F' i) := by
              rw [badMultiset_iso G eDel, badMultiset_compose_all_pos G Q F' hF'pos, hQ0, zero_add]
            rcases ih (F i₀).card (hk ▸ (hF i₀).2) (F i₀) rfl a with hEq |
                ⟨m, P, pmF, j₀, S_rest, S_small, hns, hfib, hXF, hXF', hsm⟩
            · left; rw [hX'eq, hXeq, hsum, hsum', hEq]
            · right
              refine ⟨m, P, PrimeModule.pullback eQF (primeModule_of_compose_fiber Q F i₀ pmF),
                j₀, S_rest + ∑ i ∈ Finset.univ.erase i₀, badMultiset G (F i), S_small, hns,
                ?_, ?_, ?_, hsm⟩
              · ext u
                change eQF u ∈ (fun x ↦ eC.symm ⟨i₀, x⟩) '' pmF.fiber j₀ ↔ u = v
                rw [hfib, Set.image_singleton, Set.mem_singleton_iff, ← hev, eQF.injective.eq_iff]
              · rw [hXeq, hsum, hXF]; ac_rfl
              · rw [hX'eq, hsum', hXF']; ac_rfl
          · have hf1 : (F i₀).card = 1 := by have := (hF i₀).1; omega
            have hdel0 : (F' i₀).card = 0 := by simp only [F', Function.update_self]; omega
            rcases n with _ | m
            · omega
            · let Q' : SimpleGraph (Fin m) := Q.comap i₀.succAbove
              let G' : Fin m → Graph := fun j ↦ F (i₀.succAbove j)
              have eRm : GraphIso (skeletonCompose Q F') (skeletonCompose Q' G') :=
                (composeRemoveEmpty Q F' i₀ hdel0).trans
                  (SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr SimpleGraph.Iso.refl
                    fun j ↦ SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
                      (Function.update_of_ne (Fin.succAbove_ne i₀ j) _ _))
              have hQ'0 : badMultiset G ⟨m, ⟨Q', fun _ ↦ litA⟩⟩ = 0 := by
                rw [badMultiset_eq_zero_iff] at hQ0 ⊢
                intro r R hr hRQ'
                let embQ : Q' ↪g Q :=
                  ⟨⟨i₀.succAbove, Fin.succAbove_right_injective⟩, fun {_ _} ↦ Iff.rfl⟩
                have hREmb : Nonempty (R ↪g Q) := ⟨embQ.comp hRQ'.nonempty_embedding.some⟩
                have hsubQ : IsSubconnector R ⟨m + 1, ⟨Q, fun _ ↦ litA⟩⟩ :=
                  (isSubconnector_iff_embedding (by omega) hRQ'.isPrime.2.1 _).mpr hREmb
                rcases hsubQ with ⟨_, _, s, T, hTQ, ⟨fRT⟩⟩
                have hs4 : 4 ≤ s := by
                  have := Fintype.card_le_of_injective fRT fRT.injective
                  simp only [Fintype.card_fin] at this; omega
                have hTG := hQ0 s T hs4 hTQ
                rw [isSubconnector_iff_embedding (by omega) hRQ'.isPrime.2.1]
                exact ⟨((isSubconnector_iff_embedding (by omega) hTG.2.1 G).mp hTG).some.comp fRT⟩
              left
              have hFlt : Graph.card (F i₀) < 2 := by change (F i₀).card < 2; omega
              rw [badMultiset_iso G (def_equiv_trans eDel ⟨eRm⟩),
                badMultiset_compose_all_pos G Q' G' (fun j ↦ (hF (i₀.succAbove j)).1),
                hQ'0, zero_add, hXeq, Fin.sum_univ_succAbove _ i₀,
                badMultiset_of_card_lt_two G (F i₀) hFlt, zero_add]
        rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hQprime, hn4⟩
        · exact hQroot (by
            rw [badMultiset_eq_zero_iff]
            intro r R hr hRbot
            obtain ⟨f⟩ := hRbot.nonempty_embedding
            obtain ⟨p⟩ := (hRbot.isPrime.2.1.connected_of_three_le (by simp; omega))
              ⟨0, by omega⟩ ⟨1, by omega⟩
            cases p with
            | @cons _ w _ hadj _ =>
              have hbad : (⊥ : SimpleGraph (Fin n)).Adj (f ⟨0, by omega⟩) (f w) :=
                f.map_rel_iff.mpr hadj
              simp at hbad)
        · exact hQroot (by
            rw [badMultiset_eq_zero_iff]
            intro r R hr hRtop
            obtain ⟨f⟩ := hRtop.nonempty_embedding
            obtain ⟨p⟩ := (hRtop.isPrime.2.1.connected_compl_of_three_le (by simp; omega))
              ⟨0, by omega⟩ ⟨1, by omega⟩
            cases p with
            | @cons _ w _ hadj _ =>
              have hadj' : (⊤ : SimpleGraph (Fin n)).Adj (f ⟨0, by omega⟩) (f w) :=
                f.injective.ne hadj.ne
              exact False.elim (hadj.2 (f.map_rel_iff.mp hadj')))
        · by_cases h2f : 2 ≤ (F i₀).card
          · have hF'pos : ∀ i, 0 < (F' i).card := fun i ↦ by
              by_cases hi : i = i₀
              · subst hi; simp only [F', Function.update_self]; omega
              · simp only [F', Function.update_of_ne hi]; exact (hF i).1
            rw [badMultiset_iso G eDel, badMultiset_prime G Q F' hn4 hQprime hF'pos,
              badMultiset_iso G ⟨eQF⟩, badMultiset_prime G Q F hn4 hQprime (fun i ↦ (hF i).1)]
            rcases ih (F i₀).card (hk ▸ (hF i₀).2) (F i₀) rfl a with hEq |
                ⟨m, P, pmF, j₀, S_rest, S_small, hns, hfib, hXF, hXF', hsm⟩
            · left; rw [hsum, hsum', hEq]
            · right
              refine ⟨m, P, PrimeModule.pullback eQF (primeModule_of_compose_fiber Q F i₀ pmF),
                j₀, badRoot G Q + S_rest + ∑ i ∈ Finset.univ.erase i₀, badMultiset G (F i),
                S_small, hns, ?_, ?_, ?_, hsm⟩
              · ext u
                change eQF u ∈ (fun x ↦ eC.symm ⟨i₀, x⟩) '' pmF.fiber j₀ ↔ u = v
                rw [hfib, Set.image_singleton, Set.mem_singleton_iff, ← hev, eQF.injective.eq_iff]
              · rw [hsum, hXF]; ac_rfl
              · rw [hsum', hXF']; ac_rfl
          · have hf1 : (F i₀).card = 1 := by have := (hF i₀).1; omega
            have hdel0 : (F' i₀).card = 0 := by simp only [F', Function.update_self]; omega
            rcases n with _ | m
            · omega
            · let Q' : SimpleGraph (Fin m) := Q.comap i₀.succAbove
              let G' : Fin m → Graph := fun j ↦ F (i₀.succAbove j)
              have eRm : GraphIso (skeletonCompose Q F') (skeletonCompose Q' G') :=
                (composeRemoveEmpty Q F' i₀ hdel0).trans
                  (SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr SimpleGraph.Iso.refl
                    fun j ↦ SimpleGraph.FinVertexLabeledGraph.Iso.ofEq
                      (Function.update_of_ne (Fin.succAbove_ne i₀ j) _ _))
              have hFlt : Graph.card (F i₀) < 2 := by change (F i₀).card < 2; omega
              rw [badMultiset_iso G (def_equiv_trans eDel ⟨eRm⟩),
                badMultiset_compose_all_pos G Q' G' (fun j ↦ (hF (i₀.succAbove j)).1),
                badMultiset_iso G ⟨eQF⟩, badMultiset_prime G Q F hn4 hQprime (fun i ↦ (hF i).1),
                Fin.sum_univ_succAbove _ i₀,
                badMultiset_of_card_lt_two G (F i₀) hFlt, zero_add]
              by_cases hsubQ : IsSubconnector Q G
              · left
                rw [badRoot_eq_zero_of_not (fun h ↦ h.2.2 hsubQ), zero_add]
                have hQ'0 : badMultiset G ⟨m, ⟨Q', fun _ ↦ litA⟩⟩ = 0 := by
                  rw [badMultiset_eq_zero_iff]
                  intro r R hr hRQ'
                  let embQ : Q' ↪g Q :=
                    ⟨⟨i₀.succAbove, Fin.succAbove_right_injective⟩, fun {_ _} ↦ Iff.rfl⟩
                  have hREmb : Nonempty (R ↪g Q) := ⟨embQ.comp hRQ'.nonempty_embedding.some⟩
                  rw [isSubconnector_iff_embedding (by omega) hRQ'.isPrime.2.1]
                  exact ⟨((isSubconnector_iff_embedding (by omega) hQprime G).mp hsubQ).some.comp
                    hREmb.some⟩
                rw [hQ'0, zero_add]
              · right
                refine ⟨m + 1, Q,
                  PrimeModule.pullback eQF (primeModule_of_compose_root Q F hn4 hQprime
                    (fun i ↦ (hF i).1)),
                  i₀, ∑ j : Fin m, badMultiset G (G' j),
                  badMultiset G ⟨m, ⟨Q', fun _ ↦ litA⟩⟩, hsubQ, ?_, ?_, rfl, ?_⟩
                · ext u
                  change eQF u ∈ Set.range (fun x : Fin (F i₀).card ↦ eC.symm ⟨i₀, x⟩) ↔ u = v
                  constructor
                  · rintro ⟨x, hx⟩
                    have hxa : x = a := Fin.ext (by have := x.isLt; have := a.isLt; omega)
                    dsimp only at hx
                    rw [hxa, ← hev] at hx
                    exact eQF.injective hx.symm
                  · rintro rfl
                    exact ⟨a, hev.symm⟩
                · rw [badRoot_eq_singleton hn4 hQprime hsubQ]
                · intro x hx
                  have hle := badMultiset_mem_le_card G ⟨m, ⟨Q', fun _ ↦ litA⟩⟩ hx
                  change x ≤ m at hle; omega
    · left
      have hXlt : X.card < 2 := Nat.lt_of_not_ge h2
      have hlt : (X.induce {v}ᶜ).card < 2 :=
        lt_of_le_of_lt (SimpleGraph.FinVertexLabeledGraph.induce_card_le X {v}ᶜ) hXlt
      rw [badMultiset_of_card_lt_two G _ hlt, badMultiset_of_card_lt_two G X hXlt]

/-- The distinguished plugged vertex `•` in `contextPlug D S (atomGraph litA)`. -/
@[expose] public noncomputable def plugSingleVertex (D : Graph) (S : Set (Fin D.card)) :
    Fin (contextPlug D S (atomGraph litA)).card :=
  (SimpleGraph.FinVertexLabeledGraph.plugIso D S (atomGraph litA)).symm
    (.inr ⟨0, SimpleGraph.FinVertexLabeledGraph.single_card litA ▸ Nat.zero_lt_one⟩)

/-- The bad prime connector introduced going bottom-up by an `ss↓` rule `D[M]_S ⊢ D ⅋ M`:
equal to `badMultiset G (D[•]_S) - badMultiset G D`, which is either `0` or `{m}` for `m ≥ 4`. -/
@[expose] public noncomputable def ssdrBadIntro (G D : Graph) (S : Set (Fin D.card)) : Multiset ℕ :=
  badMultiset G (contextPlug D S (atomGraph litA)) - badMultiset G D

public theorem ssdrBadIntro_def (G D : Graph) (S : Set (Fin D.card)) :
    ssdrBadIntro G D S = badMultiset G (contextPlug D S (atomGraph litA)) - badMultiset G D := rfl

private theorem induce_plug_single_compl_iso (D : Graph) (S : Set (Fin D.card)) :
    GraphEquiv ((contextPlug D S (atomGraph litA)).induce {plugSingleVertex D S}ᶜ) D := by
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso D S (atomGraph litA)
  let h1c : (atomGraph litA).card = 1 := SimpleGraph.FinVertexLabeledGraph.single_card litA
  let z0 : Fin (atomGraph litA).card := ⟨0, h1c ▸ Nat.zero_lt_one⟩
  let v₀ : Fin (contextPlug D S (atomGraph litA)).card := plugSingleVertex D S
  have hz_eq : ∀ z : Fin (atomGraph litA).card, z = z0 := fun z ↦
    Fin.ext (by have := z.isLt; omega)
  let eInd := SimpleGraph.FinVertexLabeledGraph.induceIso
    (contextPlug D S (atomGraph litA)) ({v₀}ᶜ)
  let invF : Fin D.card → (({v₀}ᶜ : Set (Fin (contextPlug D S (atomGraph litA)).card))) :=
    fun d ↦ ⟨ePlug.symm (.inl d), fun h ↦ by
      have h1 := ePlug.symm.injective (Set.mem_singleton_iff.mp h)
      cases h1⟩
  have hbij : Function.Bijective invF := by
    refine ⟨fun _ _ h ↦ Sum.inl.inj (ePlug.symm.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨u, hu⟩
    cases h : ePlug u with
    | inl d =>
      exact ⟨d, Subtype.ext (ePlug.injective ((ePlug.apply_symm_apply _).trans h.symm))⟩
    | inr z =>
      exact False.elim (hu (by
        rw [hz_eq z] at h
        exact Set.mem_singleton_iff.mpr
          (ePlug.injective (h.trans (ePlug.apply_symm_apply _).symm))))
  let eqv := Equiv.ofBijective invF hbij
  let eMid : D.toLabeledGraph.Iso ((contextPlug D S (atomGraph litA)).toLabeledGraph.induce {v₀}ᶜ)
    :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {d₁ d₂} ↦ by
        change (contextPlug D S (atomGraph litA)).graph.Adj (ePlug.symm (.inl d₁))
          (ePlug.symm (.inl d₂)) ↔ D.graph.Adj d₁ d₂
        rw [ePlug.symm.map_adj_iff]
        exact SimpleGraph.LabeledGraph.plug_adj_inl_inl)
      (fun d ↦ by
        change (contextPlug D S (atomGraph litA)).label (ePlug.symm (.inl d)) = D.label d
        have hl := ePlug.symm.map_label (.inl d)
        exact hl)
  exact ⟨eInd.trans eMid.symm⟩

/-- Dichotomy for `ssdrBadIntro G D S`: either `0` (meaning `D[•]_S` and `D` have the same
`badMultiset`), or `{m}` for a unique bad prime module of `D[•]_S` of size `m ≥ 4` having `•` as
a singleton fiber. -/
public theorem ssdrBadIntro_dichotomy (G D : Graph) (S : Set (Fin D.card)) :
    (ssdrBadIntro G D S = 0 ∧
      badMultiset G (contextPlug D S (atomGraph litA)) = badMultiset G D) ∨
    ∃ (m : ℕ) (P : SimpleGraph (Fin m))
      (pm : PrimeModule (contextPlug D S (atomGraph litA)) m P) (i₀ : Fin m)
      (S_rest S_small : Multiset ℕ),
      4 ≤ m ∧ ¬ IsSubconnector P G ∧
      pm.fiber i₀ = {plugSingleVertex D S} ∧
      ssdrBadIntro G D S = {m} ∧
      badMultiset G (contextPlug D S (atomGraph litA)) = {m} + S_rest ∧
      badMultiset G D = S_small + S_rest ∧
      ∀ x ∈ S_small, x < m := by
  let X := contextPlug D S (atomGraph litA)
  let v₀ : Fin X.card := plugSingleVertex D S
  have hD : badMultiset G (X.induce {v₀}ᶜ) = badMultiset G D :=
    badMultiset_iso G (induce_plug_single_compl_iso D S)
  rcases badMultiset_delete_vertex G X.card X rfl v₀ with hEq |
      ⟨m, P, pm, i₀, S_rest, S_small, hns, hfib, hX, hX', hsm⟩
  · left
    rw [hD] at hEq
    exact ⟨by simp [ssdrBadIntro_def, X, hEq], hEq.symm⟩
  · right
    rw [hD] at hX'
    have hm_not : m ∉ S_small := fun hm ↦ Nat.lt_irrefl m (hsm m hm)
    have hsub : ssdrBadIntro G D S = {m} := by
      rw [ssdrBadIntro_def, hX, hX']
      ext x
      rw [Multiset.count_sub, Multiset.count_add, Multiset.count_add]
      by_cases hx : x = m
      · subst hx
        rw [Multiset.count_singleton_self, Multiset.count_eq_zero.mpr hm_not]
        omega
      · have hnot : x ∉ ({m} : Multiset ℕ) := by simp [hx]
        rw [Multiset.count_eq_zero.mpr hnot]
        omega
    exact ⟨m, P, pm, i₀, S_rest, S_small, pm.hn, hns, hfib, hsub, hX, hX', hsm⟩

/-- Every element of `ssdrBadIntro G D S` is at least `4`. -/
public theorem ssdrBadIntro_mem_ge_four (G D : Graph) (S : Set (Fin D.card))
    {m : ℕ} (hm : m ∈ ssdrBadIntro G D S) : 4 ≤ m := by
  rcases ssdrBadIntro_dichotomy G D S with ⟨h0, _⟩ | ⟨k, _, _, _, _, _, hk4, _, _, hsing, _, _, _⟩
  · rw [h0] at hm; simp at hm
  · rw [hsing, Multiset.mem_singleton] at hm; omega

/-- If `badMultiset G D` and `ssdrBadIntro G D S` have all elements `≤ B`, then so does
`badMultiset G (D[•]_S)`. -/
public theorem badMultiset_plug_bound_of_ssdrBadIntro (G D : Graph) (S : Set (Fin D.card))
    {B : ℕ} (hD : ∀ x ∈ badMultiset G D, x ≤ B)
    (hI : ∀ x ∈ ssdrBadIntro G D S, x ≤ B) :
    ∀ x ∈ badMultiset G (contextPlug D S (atomGraph litA)), x ≤ B := by
  rcases ssdrBadIntro_dichotomy G D S with ⟨_, hEq⟩ |
      ⟨m, _, _, _, S_rest, S_small, _, _, _, hsing, hX, hX', _⟩
  · intro x hx; rw [hEq] at hx; exact hD x hx
  · intro x hx
    rw [hX, Multiset.mem_add] at hx
    rcases hx with hm | hr
    · rw [Multiset.mem_singleton] at hm; subst hm
      exact hI x (by rw [hsing]; exact Multiset.mem_singleton_self x)
    · exact hD x (by rw [hX']; exact Multiset.mem_add.mpr (Or.inr hr))

/-- Monotonicity of max bound under deleting a vertex. -/
public theorem badMultiset_delete_vertex_bound (G X : Graph) (v : Fin X.card) {B : ℕ}
    (hX : ∀ x ∈ badMultiset G X, x ≤ B) :
    ∀ x ∈ badMultiset G (X.induce {v}ᶜ), x ≤ B := by
  rcases badMultiset_delete_vertex G X.card X rfl v with hEq |
      ⟨m, _, _, _, S_rest, S_small, _, _, hXeq, hX'eq, hsm⟩
  · intro x hx; rw [hEq] at hx; exact hX x hx
  · have hmB : m ≤ B := hX m (by rw [hXeq]; simp)
    intro x hx
    rw [hX'eq, Multiset.mem_add] at hx
    rcases hx with hs | hr
    · exact le_trans (le_of_lt (hsm x hs)) hmB
    · exact hX x (by rw [hXeq]; exact Multiset.mem_add.mpr (Or.inr hr))

/-- Monotonicity of max bound under `C[•]_R → C`. -/
public theorem badMultiset_bound_of_plug_single (G C : Graph) (R : Set (Fin C.card)) {B : ℕ}
    (h : ∀ x ∈ badMultiset G (contextPlug C R (atomGraph litA)), x ≤ B) :
    ∀ x ∈ badMultiset G C, x ≤ B := by
  have h1 := badMultiset_delete_vertex_bound G (contextPlug C R (atomGraph litA))
    (plugSingleVertex C R) h
  rwa [badMultiset_iso G (induce_plug_single_compl_iso C R)] at h1

end

end Papers.arxiv_2012_01102
