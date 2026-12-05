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

public import Papers.arxiv_2012_01102.Part1_System

/-!
# Section 5 Size Bounds (`obs:size`) for `GS` and `SGS`

Formalization of Observation `obs:size` of Acclavio, Horne, and Straßburger (2022),
*An Analytic Propositional Proof System on Graphs*:
- Strict bottom-up lexicographic size decrease for all rules of `GS` and `SGS` except `ai↑`/`i↑`
  (`obs_size_aidr`, `obs_size_idr`, `obs_size_ssdr`, `obs_size_ssur`, `obs_size_gdr`,
  `obs_size_pdr`, `obs_size_gur`, `obs_size_pur`);
- Monotonicity of `GraphSizeLT` under context plugging and modular composition
  (`obs_size_mono_plug`, `obs_size_mono_compose`);
- Strict size decrease along every sequential `GS` step (`SeqStep.graphSizeLT_GS`) and
  quantitative `GS` non-edge and derivation-length bounds (`obs_size_GS_complEdge_bound`,
  `obs_size_GS_length_bound`: `|d| ≤ |V_G|² + |V_G|`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### Non-edge counting formulas for contexts and compositions -/

private theorem natCard_compl_empty (n : ℕ) :
    Nat.card (((∅ : Set (Fin n))ᶜ : Set (Fin n))) = n := by
  rw [Set.compl_empty, Nat.card_eq_fintype_card]
  simp

private noncomputable def crossComplCard {n : ℕ} (Q : SimpleGraph (Fin n))
    (H : Fin n → Graph) : ℕ :=
  ∑ i : Fin n, (H i).card *
    ∑ j : Fin n, @ite _ (Qᶜ.Adj i j) (Classical.propDecidable _) (H j).card 0

private theorem twice_complEdgeCount_eq_card_pairs (G : Graph) :
    2 * G.complEdgeCount = Nat.card {p : Fin G.card × Fin G.card | G.graphᶜ.Adj p.1 p.2} := by
  classical
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges G.graphᶜ
  have hcard : G.graphᶜ.edgeFinset.card = G.complEdgeCount := by
    change G.graphᶜ.edgeFinset.card = SimpleGraph.FinVertexLabeledGraph.complEdgeCount G
    rw [SimpleGraph.FinVertexLabeledGraph.complEdgeCount_def, SimpleGraph.edgeFinset_card,
      Nat.card_eq_fintype_card]
  let F := Finset.univ.filter fun p : Fin G.card × Fin G.card ↦ G.graphᶜ.Adj p.1 p.2
  have hnat : Nat.card {p : Fin G.card × Fin G.card | G.graphᶜ.Adj p.1 p.2} = F.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset F (fun _ ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
  rw [hnat, ← hcard, ← h1]
  have hdeg : ∑ v : Fin G.card, G.graphᶜ.degree v =
      ∑ v : Fin G.card, (Finset.univ.filter fun w : Fin G.card ↦ G.graphᶜ.Adj v w).card := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [SimpleGraph.degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg]
  have hbi : F = Finset.univ.biUnion fun v : Fin G.card ↦
      (Finset.univ.filter fun w : Fin G.card ↦ G.graphᶜ.Adj v w).image (fun w ↦ (v, w)) := by
    ext ⟨u, v⟩; simp [F]
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  · intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, hEq⟩
      exact hxy (congrArg Prod.fst hEq).symm

private theorem twice_edgeCount_add_complEdgeCount (X : Graph) :
    2 * X.edgeCount + 2 * X.complEdgeCount = X.card * (X.card - 1) := by
  classical
  have h1 := twice_complEdgeCount_eq_card_pairs (dualGraph X)
  have h2 := twice_complEdgeCount_eq_card_pairs X
  have hc1 : (dualGraph X).complEdgeCount = X.edgeCount :=
    SimpleGraph.FinVertexLabeledGraph.complEdgeCount_dual atomDual X
  rw [hc1] at h1
  let S1 := Finset.univ.filter fun p : Fin X.card × Fin X.card ↦ X.graph.Adj p.1 p.2
  let S2 := Finset.univ.filter fun p : Fin X.card × Fin X.card ↦ X.graphᶜ.Adj p.1 p.2
  have hSetEq : {p : Fin (dualGraph X).card × Fin (dualGraph X).card |
      (dualGraph X).graphᶜ.Adj p.1 p.2} =
      {p : Fin X.card × Fin X.card | X.graph.Adj p.1 p.2} := by
    ext ⟨u, v⟩
    change X.graphᶜᶜ.Adj u v ↔ X.graph.Adj u v
    simp
  have hS1 : 2 * X.edgeCount = S1.card := by
    rw [h1, hSetEq, Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset S1 (fun _ ↦ by
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
  have hS2 : 2 * X.complEdgeCount = S2.card := by
    rw [h2, Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset S2 (fun _ ↦ by
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.compl_adj] at hp1 hp2
    exact hp2.2 hp1
  have hunion : S1 ∪ S2 = Finset.univ.filter fun p : Fin X.card × Fin X.card ↦ p.1 ≠ p.2 := by
    ext ⟨u, v⟩
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.compl_adj]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, em]
  have hoff : (Finset.univ.filter fun p : Fin X.card × Fin X.card ↦ p.1 ≠ p.2).card =
      X.card * (X.card - 1) := by
    have hdiag : (Finset.univ.filter fun p : Fin X.card × Fin X.card ↦ p.1 = p.2).card =
        X.card := by
      have hEq : (Finset.univ.filter fun p : Fin X.card × Fin X.card ↦ p.1 = p.2) =
          Finset.univ.image fun v : Fin X.card ↦ (v, v) := by
        ext ⟨u, v⟩; simp [eq_comm]
      rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin X.card × Fin X.card))) (p := fun p ↦ p.1 = p.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
    rw [hdiag] at htot
    have hne : (Finset.univ.filter fun p : Fin X.card × Fin X.card ↦ ¬ p.1 = p.2) =
        (Finset.univ.filter fun p : Fin X.card × Fin X.card ↦ p.1 ≠ p.2) := rfl
    rw [hne] at htot
    have hmul : X.card * (X.card - 1) + X.card = X.card * X.card := by
      rcases X.card with _ | k <;> simp [Nat.mul_succ]
    omega
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, hoff] at htot
  omega

private theorem complEdgeCount_le_card_sq (G : Graph) :
    G.complEdgeCount ≤ G.card * G.card := by
  have h := twice_edgeCount_add_complEdgeCount G
  have hle : G.card * (G.card - 1) ≤ G.card * G.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

private theorem complEdgeCount_plug_formula (C : Graph) (R : Set (Fin C.card)) (M : Graph) :
    (contextPlug C R M).complEdgeCount =
      C.complEdgeCount + M.complEdgeCount + Nat.card (Rᶜ : Set (Fin C.card)) * M.card := by
  classical
  have hP := twice_complEdgeCount_eq_card_pairs (contextPlug C R M)
  have hC := twice_complEdgeCount_eq_card_pairs C
  have hM := twice_complEdgeCount_eq_card_pairs M
  let e := SimpleGraph.FinVertexLabeledGraph.plugIso C R M
  let FP := Finset.univ.filter fun p : Fin (contextPlug C R M).card × Fin (contextPlug C R M).card ↦
    (contextPlug C R M).graphᶜ.Adj p.1 p.2
  let S := Finset.univ.filter fun p : (Fin C.card ⊕ Fin M.card) × (Fin C.card ⊕ Fin M.card) ↦
    (C.toLabeledGraph.plug R M.toLabeledGraph).graphᶜ.Adj p.1 p.2
  have hFP : Nat.card {p : Fin (contextPlug C R M).card × Fin (contextPlug C R M).card |
      (contextPlug C R M).graphᶜ.Adj p.1 p.2} = FP.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset FP (fun _ ↦ by
      simp only [FP, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
  have hP' : 2 * (contextPlug C R M).complEdgeCount = S.card := by
    rw [hP, hFP]
    refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [FP, S, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.compl_adj] at hp ⊢
      exact ⟨fun h ↦ hp.1 (e.injective h), fun h ↦ hp.2 (e.map_adj_iff.mp h)⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj] at hq
      refine ⟨(e.symm q.1, e.symm q.2), ?_,
        Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2)⟩
      simp only [FP, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj]
      exact ⟨fun h ↦ hq.1 (e.symm.injective h),
        fun h ↦ hq.2 (by simpa using e.symm.map_adj_iff.mp h)⟩
  let FC := Finset.univ.filter fun p : Fin C.card × Fin C.card ↦ C.graphᶜ.Adj p.1 p.2
  let FM := Finset.univ.filter fun p : Fin M.card × Fin M.card ↦ M.graphᶜ.Adj p.1 p.2
  let S₁ : Finset ((Fin C.card ⊕ Fin M.card) × (Fin C.card ⊕ Fin M.card)) :=
    FC.image fun p ↦ (Sum.inl p.1, Sum.inl p.2)
  let S₂ : Finset ((Fin C.card ⊕ Fin M.card) × (Fin C.card ⊕ Fin M.card)) :=
    FM.image fun p ↦ (Sum.inr p.1, Sum.inr p.2)
  let S₃ : Finset ((Fin C.card ⊕ Fin M.card) × (Fin C.card ⊕ Fin M.card)) :=
    ((Finset.univ.filter fun c : Fin C.card ↦ c ∉ R) ×ˢ
      (Finset.univ : Finset (Fin M.card))).image fun p ↦ (Sum.inl p.1, Sum.inr p.2)
  let S₄ : Finset ((Fin C.card ⊕ Fin M.card) × (Fin C.card ⊕ Fin M.card)) :=
    ((Finset.univ : Finset (Fin M.card)) ×ˢ
      (Finset.univ.filter fun c : Fin C.card ↦ c ∉ R)).image fun p ↦ (Sum.inr p.1, Sum.inl p.2)
  have hS : S = ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ := by
    ext ⟨x, y⟩
    rcases x with c₁ | m₁ <;> rcases y with c₂ | m₂ <;>
      simp [S, S₁, S₂, S₃, S₄, FC, FM, SimpleGraph.compl_adj,
        SimpleGraph.LabeledGraph.plug_adj_inl_inl, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
        SimpleGraph.LabeledGraph.plug_adj_inl_inr, SimpleGraph.LabeledGraph.plug_adj_inr_inl]
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [S₁, S₂, Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases (Prod.mk.inj h).1
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_image] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · cases (Prod.mk.inj h).2
    · cases (Prod.mk.inj h).1
  have hd1234 : Disjoint ((S₁ ∪ S₂) ∪ S₃) S₄ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [S₁, S₂, S₃, S₄, Finset.mem_union, Finset.mem_image] at h1 h2
    rcases h2 with ⟨_, _, rfl⟩
    rcases h1 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).2
    · cases (Prod.mk.inj h).1
  have hc1 : S₁.card = 2 * C.complEdgeCount := by
    rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2)),
      hC, Nat.card_eq_fintype_card]
    exact (Fintype.card_ofFinset FC (fun _ ↦ by
      simp only [FC, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)).symm
  have hc2 : S₂.card = 2 * M.complEdgeCount := by
    rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Sum.inr.inj (Prod.mk.inj h).2)),
      hM, Nat.card_eq_fintype_card]
    exact (Fintype.card_ofFinset FM (fun _ ↦ by
      simp only [FM, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)).symm
  have hRc : (Finset.univ.filter fun c : Fin C.card ↦ c ∉ R).card =
      Nat.card (Rᶜ : Set (Fin C.card)) := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_ofFinset (Finset.univ.filter fun c ↦ c ∉ R) (fun _ ↦ by simp)).symm
  have hc3 : S₃.card = Nat.card (Rᶜ : Set (Fin C.card)) * M.card := by
    rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inr.inj (Prod.mk.inj h).2)),
      Finset.card_product, hRc, Finset.card_univ, Fintype.card_fin]
  have hc4 : S₄.card = M.card * Nat.card (Rᶜ : Set (Fin C.card)) := by
    rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2)),
      Finset.card_product, hRc, Finset.card_univ, Fintype.card_fin]
  rw [hS, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, hc1, hc2, hc3, hc4] at hP'
  have hmul : M.card * Nat.card (Rᶜ : Set (Fin C.card)) =
      Nat.card (Rᶜ : Set (Fin C.card)) * M.card := Nat.mul_comm _ _
  omega

private theorem twice_complEdgeCount_compose_formula {n : ℕ} (Q : SimpleGraph (Fin n))
    (H : Fin n → Graph) :
    2 * (skeletonCompose Q H).complEdgeCount =
      2 * (∑ i : Fin n, (H i).complEdgeCount) + crossComplCard Q H := by
  classical
  have hP := twice_complEdgeCount_eq_card_pairs (skeletonCompose Q H)
  let e := SimpleGraph.FinVertexLabeledGraph.composeIso Q H
  let V := (i : Fin n) × Fin (H i).card
  let FP := Finset.univ.filter fun p : Fin (skeletonCompose Q H).card ×
      Fin (skeletonCompose Q H).card ↦ (skeletonCompose Q H).graphᶜ.Adj p.1 p.2
  let A := Finset.univ.filter fun p : V × V ↦
    (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (H i).toLabeledGraph)).graphᶜ.Adj p.1 p.2
  have hFP : Nat.card {p : Fin (skeletonCompose Q H).card × Fin (skeletonCompose Q H).card |
      (skeletonCompose Q H).graphᶜ.Adj p.1 p.2} = FP.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset FP (fun _ ↦ by
      simp only [FP, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
  have hP' : 2 * (skeletonCompose Q H).complEdgeCount = A.card := by
    rw [hP, hFP]
    refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [FP, A, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.compl_adj] at hp ⊢
      exact ⟨fun h ↦ hp.1 (e.injective h), fun h ↦ hp.2 (e.map_adj_iff.mp h)⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)
    · intro q hq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj] at hq
      refine ⟨(e.symm q.1, e.symm q.2), ?_,
        Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2)⟩
      simp only [FP, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj]
      exact ⟨fun h ↦ hq.1 (e.symm.injective h),
        fun h ↦ hq.2 (by simpa using e.symm.map_adj_iff.mp h)⟩
  let A₁ := Finset.univ.biUnion fun i : Fin n ↦
    (Finset.univ.filter fun p : Fin (H i).card × Fin (H i).card ↦ (H i).graphᶜ.Adj p.1 p.2).image
      fun p ↦ ((⟨i, p.1⟩ : V), (⟨i, p.2⟩ : V))
  let A₂ := Finset.univ.biUnion fun i : Fin n ↦
    (Finset.univ.filter (Qᶜ.Adj i)).biUnion fun j ↦
      ((Finset.univ : Finset (Fin (H i).card)) ×ˢ (Finset.univ : Finset (Fin (H j).card))).image
        fun p ↦ ((⟨i, p.1⟩ : V), (⟨j, p.2⟩ : V))
  have hA : A = A₁ ∪ A₂ := by
    ext ⟨⟨i, u⟩, ⟨j, v⟩⟩
    simp only [A, A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Prod.mk.injEq,
      SimpleGraph.compl_adj]
    rcases eq_or_ne i j with rfl | hne
    · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same]
      constructor
      · intro ⟨hneuv, hadj⟩
        have hne' : u ≠ v := fun h ↦ hneuv (by rw [h])
        exact Or.inl ⟨i, ⟨u, v⟩, ⟨hne', hadj⟩, rfl, rfl⟩
      · rintro (⟨i', ⟨u', v'⟩, ⟨hne', hadj'⟩, h1, h2⟩ | ⟨i', j', ⟨hij, _⟩, _, h1, h2⟩)
        · rcases Sigma.mk.inj_iff.mp h1 with ⟨rfl, hu⟩
          rcases Sigma.mk.inj_iff.mp h2 with ⟨_, hv⟩
          cases eq_of_heq hu; cases eq_of_heq hv
          exact ⟨fun h ↦ hne' (eq_of_heq (Sigma.mk.inj_iff.mp h).2), hadj'⟩
        · have hi1 : i' = i := (Sigma.mk.inj_iff.mp h1).1
          have hj1 : j' = i := (Sigma.mk.inj_iff.mp h2).1
          exact absurd (hi1.trans hj1.symm) hij
    · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]
      constructor
      · intro ⟨_, hadj⟩
        exact Or.inr ⟨i, j, ⟨hne, hadj⟩, ⟨u, v⟩, rfl, rfl⟩
      · rintro (⟨i', _, _, h1, h2⟩ | ⟨i', j', ⟨_, hadj⟩, _, h1, h2⟩)
        · have hi1 : i' = i := (Sigma.mk.inj_iff.mp h1).1
          have hj1 : i' = j := (Sigma.mk.inj_iff.mp h2).1
          exact absurd (hi1.symm.trans hj1) hne
        · have hi1 : i' = i := (Sigma.mk.inj_iff.mp h1).1
          have hj1 : j' = j := (Sigma.mk.inj_iff.mp h2).1
          subst hi1; subst hj1
          exact ⟨fun h ↦ hne (Sigma.mk.inj_iff.mp h).1, hadj⟩
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun ⟨⟨i, u⟩, ⟨j, v⟩⟩ h1 h2 ↦ by
    simp only [A₁, A₂, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨i₁, _, _, h1a, h1b⟩
    rcases h2 with ⟨i₂, j₂, hj₂, _, h2a, h2b⟩
    have hi1 : i₁ = i := (Sigma.mk.inj_iff.mp h1a).1
    have hj1 : i₁ = j := (Sigma.mk.inj_iff.mp h1b).1
    have hi2 : i₂ = i := (Sigma.mk.inj_iff.mp h2a).1
    have hj2 : j₂ = j := (Sigma.mk.inj_iff.mp h2b).1
    exact hj₂.1 (by omega : i₂ = j₂)
  have hA₁card : A₁.card = 2 * ∑ i : Fin n, (H i).complEdgeCount := by
    rw [Finset.card_biUnion]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let Fi := Finset.univ.filter fun p : Fin (H i).card × Fin (H i).card ↦
        (H i).graphᶜ.Adj p.1 p.2
      rw [Finset.card_image_of_injective]
      · rw [twice_complEdgeCount_eq_card_pairs (H i), Nat.card_eq_fintype_card]
        exact (Fintype.card_ofFinset Fi (fun _ ↦ by
          simp only [Fi, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)).symm
      · intro p q hpq
        exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp (Prod.mk.inj hpq).1).2)
          (eq_of_heq (Sigma.mk.inj_iff.mp (Prod.mk.inj hpq).2).2)
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, heq⟩
        exact hij (congrArg (fun q : V × V ↦ q.1.1) heq).symm
  have hA₂card : A₂.card = crossComplCard Q H := by
    unfold crossComplCard
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_biUnion]
      · have hinj : ∀ j : Fin n,
            (((Finset.univ : Finset (Fin (H i).card)) ×ˢ
              (Finset.univ : Finset (Fin (H j).card))).image
                (fun p ↦ ((⟨i, p.1⟩ : V), (⟨j, p.2⟩ : V)))).card =
            (H i).card * (H j).card := fun j ↦ by
          rw [Finset.card_image_of_injective]
          · simp
          · intro p q hpq
            exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp (Prod.mk.inj hpq).1).2)
              (eq_of_heq (Sigma.mk.inj_iff.mp (Prod.mk.inj hpq).2).2)
        calc ∑ j ∈ Finset.univ.filter (Qᶜ.Adj i),
              (((Finset.univ : Finset (Fin (H i).card)) ×ˢ
                (Finset.univ : Finset (Fin (H j).card))).image
                  (fun p ↦ ((⟨i, p.1⟩ : V), (⟨j, p.2⟩ : V)))).card
            = ∑ j ∈ Finset.univ.filter (Qᶜ.Adj i), (H i).card * (H j).card :=
              Finset.sum_congr rfl fun j _ ↦ hinj j
          _ = (H i).card * ∑ j ∈ Finset.univ.filter (Qᶜ.Adj i), (H j).card :=
              (Finset.mul_sum _ _ _).symm
          _ = (H i).card * ∑ j : Fin n,
                @ite _ (Qᶜ.Adj i j) (Classical.propDecidable _) (H j).card 0 := by
              congr 1
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hq : Qᶜ.Adj i j <;> simp [hq]
      · intro j₁ _ j₂ _ hj
        exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          simp only [Finset.mem_image] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩
          rcases h2 with ⟨_, _, heq⟩
          exact hj (congrArg (fun q : V × V ↦ q.2.1) heq).symm
    · intro i₁ _ i₂ _ hi
      exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, _, _, rfl⟩
        rcases h2 with ⟨_, _, _, _, heq⟩
        exact hi (congrArg (fun q : V × V ↦ q.1.1) heq).symm
  rw [hA, Finset.card_union_of_disjoint hdisj, hA₁card, hA₂card] at hP'
  exact hP'

private theorem complEdgeCount_le_of_edge_sub {H G : Graph} (e : Fin H.card ≃ Fin G.card)
    (hl : ∀ v, G.label (e v) = H.label v)
    (hadj : ∀ u v, G.graph.Adj (e u) (e v) → H.graph.Adj u v) :
    H.card = G.card ∧ H.complEdgeCount ≤ G.complEdgeCount ∧
      (H.complEdgeCount = G.complEdgeCount → GraphEquiv H G) := by
  have hcard : H.card = G.card := by
    have := Fintype.card_congr e; simpa using this
  let G' : SimpleGraph (Fin H.card) := G.graph.comap e
  have hle : G' ≤ H.graph := fun u v h ↦ hadj u v h
  have hG'compl : G.complEdgeCount =
      (SimpleGraph.FinVertexLabeledGraph.mk H.card ⟨G', H.label⟩).complEdgeCount := by
    let iso : (SimpleGraph.FinVertexLabeledGraph.mk H.card ⟨G', H.label⟩).Iso G :=
      SimpleGraph.LabeledGraph.Iso.ofEquiv e (fun {_ _} ↦ Iff.rfl) hl
    exact (SimpleGraph.FinVertexLabeledGraph.complEdgeCount_eq_of_iso iso).symm
  refine ⟨hcard, ?_, ?_⟩
  · by_cases heq : G' = H.graph
    · rw [hG'compl, heq]
    · have hlt : G' < H.graph := lt_of_le_of_ne hle heq
      have hlt' := SimpleGraph.FinVertexLabeledGraph.complEdgeCount_lt_of_graph_lt
        (g₁ := ⟨G', H.label⟩) (g₂ := H.toLabeledGraph) hlt
      rw [hG'compl]
      exact le_of_lt hlt'
  · intro heqCount
    by_cases heq : G' = H.graph
    · refine ⟨SimpleGraph.LabeledGraph.Iso.ofEquiv e ?_ hl⟩
      intro u v; change G'.Adj u v ↔ H.graph.Adj u v; rw [heq]
    · have hlt : G' < H.graph := lt_of_le_of_ne hle heq
      have hlt' := SimpleGraph.FinVertexLabeledGraph.complEdgeCount_lt_of_graph_lt
        (g₁ := ⟨G', H.label⟩) (g₂ := H.toLabeledGraph) hlt
      rw [← hG'compl] at hlt'
      exact absurd heqCount (ne_of_lt hlt')

/-! ### Observation `obs:size` for individual rules -/

/-- Observation `obs:size` for `ai↓`: atomic identity strictly decreases size bottom-up. -/
public theorem obs_size_aidr {H G : Graph} (h : aidr H G) : GraphSizeLT H G := by
  rcases aidr_iff.mp h with ⟨a, rfl, rfl⟩
  apply SimpleGraph.FinVertexLabeledGraph.lexLT_of_card_lt
  simp only [SimpleGraph.FinVertexLabeledGraph.empty_card,
    SimpleGraph.FinVertexLabeledGraph.par_card, SimpleGraph.FinVertexLabeledGraph.single_card]
  omega

/-- Observation `obs:size` for `i↓` on a nonempty graph `A`. -/
public theorem obs_size_idr {A : Graph} (hA : 0 < A.card) :
    GraphSizeLT unitGraph (parGraph (dualGraph A) A) := by
  apply SimpleGraph.FinVertexLabeledGraph.lexLT_of_card_lt
  have hc : (parGraph (dualGraph A) A).card = A.card + A.card := by
    change (SimpleGraph.FinVertexLabeledGraph.par
      (SimpleGraph.FinVertexLabeledGraph.dual atomDual A) A).card = _
    rw [SimpleGraph.FinVertexLabeledGraph.par_card, SimpleGraph.FinVertexLabeledGraph.dual_card]
  change 0 < (parGraph (dualGraph A) A).card
  omega

/-- Observation `obs:size` for `ss↓`: super-switch down strictly decreases size bottom-up. -/
public theorem obs_size_ssdr {H G : Graph} (h : ssdr H G) : GraphSizeLT H G := by
  rcases ssdr_iff.mp h with ⟨B, S, A, ⟨s, hs⟩, hA, rfl, rfl⟩
  have hcard : (contextPlug B S A).card = (parGraph B A).card := by
    change (SimpleGraph.FinVertexLabeledGraph.plug B S A).card =
      (SimpleGraph.FinVertexLabeledGraph.par B A).card
    rw [SimpleGraph.FinVertexLabeledGraph.plug_card, SimpleGraph.FinVertexLabeledGraph.par_card]
  have h1 := complEdgeCount_plug_formula B S A
  have h2 : (parGraph B A).complEdgeCount =
      B.complEdgeCount + A.complEdgeCount + B.card * A.card := by
    have hpe : contextPlug B ∅ A = parGraph B A :=
      SimpleGraph.FinVertexLabeledGraph.plug_empty_set B A
    rw [← hpe, complEdgeCount_plug_formula, natCard_compl_empty]
  have hlt : Nat.card (Sᶜ : Set (Fin B.card)) < B.card := by
    classical
    rw [Nat.card_eq_fintype_card,
      Fintype.card_ofFinset (Finset.univ.filter fun x : Fin B.card ↦ x ∉ S) (fun _ ↦ by simp)]
    have hsub : (Finset.univ.filter fun x : Fin B.card ↦ x ∉ S) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
      have hmem : s ∈ Finset.univ.filter fun x : Fin B.card ↦ x ∉ S := heq.symm ▸ Finset.mem_univ s
      exact (Finset.mem_filter.mp hmem).2 hs
    simpa using Finset.card_lt_card hsub
  apply SimpleGraph.FinVertexLabeledGraph.lexLT_of_card_eq_of_complEdgeCount_lt hcard
  change (contextPlug B S A).complEdgeCount < (parGraph B A).complEdgeCount
  rw [h1, h2]
  have hmul := Nat.mul_lt_mul_of_pos_right hlt hA
  omega

/-- Observation `obs:size` for `ss↑`: super-switch up strictly decreases size bottom-up. -/
public theorem obs_size_ssur {H G : Graph} (h : ssur H G) : GraphSizeLT H G := by
  rcases ssur_iff.mp h with ⟨B, S, A, hSne, hA, rfl, rfl⟩
  have hcard : (tensGraph B A).card = (contextPlug B S A).card := by
    change (SimpleGraph.FinVertexLabeledGraph.tens B A).card =
      (SimpleGraph.FinVertexLabeledGraph.plug B S A).card
    rw [SimpleGraph.FinVertexLabeledGraph.tens_card, SimpleGraph.FinVertexLabeledGraph.plug_card]
  have h1 : (tensGraph B A).complEdgeCount = B.complEdgeCount + A.complEdgeCount := by
    have htu : contextPlug B Set.univ A = tensGraph B A :=
      SimpleGraph.FinVertexLabeledGraph.plug_univ_set B A
    rw [← htu]
    simpa [Set.compl_univ] using complEdgeCount_plug_formula B Set.univ A
  have h2 := complEdgeCount_plug_formula B S A
  have hpos : 0 < Nat.card (Sᶜ : Set (Fin B.card)) := by
    have hne : (Sᶜ : Set (Fin B.card)).Nonempty := Set.nonempty_compl.mpr hSne
    have : Nonempty (Sᶜ : Set (Fin B.card)) := hne.to_subtype
    exact Nat.card_pos
  apply SimpleGraph.FinVertexLabeledGraph.lexLT_of_card_eq_of_complEdgeCount_lt hcard
  change (tensGraph B A).complEdgeCount < (contextPlug B S A).complEdgeCount
  rw [h1, h2]
  have hmul : 0 < Nat.card (Sᶜ : Set (Fin B.card)) * A.card := Nat.mul_pos hpos hA
  omega

private theorem gdr_edge_sub {n : ℕ} (P : SimpleGraph (Fin n)) (M N : Fin n → Graph) :
    let H := bigTensGraph (fun i ↦ parGraph (M i) (N i))
    let G := parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N)
    H.card = G.card ∧ H.complEdgeCount ≤ G.complEdgeCount ∧
      (H.complEdgeCount = G.complEdgeCount → GraphEquiv H G) := by
  let H : Graph := SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin n))
    (fun i ↦ parGraph (M i) (N i))
  let G : Graph := parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N)
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin n))
    (fun i ↦ parGraph (M i) (N i))
  let ePar (i : Fin n) := SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N i)
  let e2 := SimpleGraph.FinVertexLabeledGraph.parIso (skeletonCompose Pᶜ M) (skeletonCompose P N)
  let eM := SimpleGraph.FinVertexLabeledGraph.composeIso Pᶜ M
  let eN := SimpleGraph.FinVertexLabeledGraph.composeIso P N
  let eqvMid : ((i : Fin n) × Fin (parGraph (M i) (N i)).card) ≃
      (((i : Fin n) × Fin (M i).card) ⊕ ((i : Fin n) × Fin (N i).card)) :=
    (Equiv.sigmaCongrRight fun i ↦ (ePar i).toEquiv).trans (Equiv.sigmaSumDistrib _ _)
  let e : Fin H.card ≃ Fin G.card :=
    e1.toEquiv.trans (eqvMid.trans ((Equiv.sumCongr eM.toEquiv.symm eN.toEquiv.symm).trans
      e2.toEquiv.symm))
  have he_inl : ∀ (v : Fin H.card) (i : Fin n) (xu : Fin (parGraph (M i) (N i)).card)
      (um : Fin (M i).card), e1 v = ⟨i, xu⟩ → ePar i xu = .inl um →
      e v = e2.symm (.inl (eM.symm ⟨i, um⟩)) := by
    intro v i xu um hv hp
    change e2.symm ((Equiv.sumCongr eM.toEquiv.symm eN.toEquiv.symm) (eqvMid (e1 v))) = _
    rw [hv]
    change e2.symm ((Equiv.sumCongr eM.toEquiv.symm eN.toEquiv.symm)
      (Equiv.sigmaSumDistrib _ _ ⟨i, ePar i xu⟩)) = _
    rw [hp]; rfl
  have he_inr : ∀ (v : Fin H.card) (i : Fin n) (xu : Fin (parGraph (M i) (N i)).card)
      (un : Fin (N i).card), e1 v = ⟨i, xu⟩ → ePar i xu = .inr un →
      e v = e2.symm (.inr (eN.symm ⟨i, un⟩)) := by
    intro v i xu un hv hp
    change e2.symm ((Equiv.sumCongr eM.toEquiv.symm eN.toEquiv.symm) (eqvMid (e1 v))) = _
    rw [hv]
    change e2.symm ((Equiv.sumCongr eM.toEquiv.symm eN.toEquiv.symm)
      (Equiv.sigmaSumDistrib _ _ ⟨i, ePar i xu⟩)) = _
    rw [hp]; rfl
  refine complEdgeCount_le_of_edge_sub (H := H) (G := G) e (fun v ↦ ?_) (fun u v hadj ↦ ?_)
  · have hv1 := e1.map_label v
    rcases h1 : e1 v with ⟨i, xu⟩
    rw [h1, SimpleGraph.LabeledGraph.compose_label_mk] at hv1
    have hvp := (ePar i).map_label xu
    rcases hp : ePar i xu with um | un
    · rw [he_inl v i xu um h1 hp]
      have hl2 := e2.symm.map_label (.inl (eM.symm ⟨i, um⟩))
      have hlM := eM.symm.map_label ⟨i, um⟩
      rw [SimpleGraph.LabeledGraph.par_label_inl] at hl2
      rw [SimpleGraph.LabeledGraph.compose_label_mk] at hlM
      rw [hp, SimpleGraph.LabeledGraph.par_label_inl] at hvp
      exact hl2.trans (hlM.trans (hvp.trans hv1))
    · rw [he_inr v i xu un h1 hp]
      have hl2 := e2.symm.map_label (.inr (eN.symm ⟨i, un⟩))
      have hlN := eN.symm.map_label ⟨i, un⟩
      rw [SimpleGraph.LabeledGraph.par_label_inr] at hl2
      rw [SimpleGraph.LabeledGraph.compose_label_mk] at hlN
      rw [hp, SimpleGraph.LabeledGraph.par_label_inr] at hvp
      exact hl2.trans (hlN.trans (hvp.trans hv1))
  · rcases hu : e1 u with ⟨i, xu⟩
    rcases hv : e1 v with ⟨j, xv⟩
    rcases hpu : ePar i xu with um | un <;> rcases hpv : ePar j xv with vm | vn
    · rw [he_inl u i xu um hu hpu, he_inl v j xv vm hv hpv, e2.symm.map_adj_iff,
        SimpleGraph.LabeledGraph.par_adj_inl, eM.symm.map_adj_iff] at hadj
      rw [← e1.map_adj_iff (u := u) (v := v), hu, hv]
      rcases eq_or_ne i j with rfl | hne
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same] at hadj ⊢
        rw [← (ePar i).map_adj_iff, hpu, hpv, SimpleGraph.LabeledGraph.par_adj_inl]
        exact hadj
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]; exact hne
    · rw [he_inl u i xu um hu hpu, he_inr v j xv vn hv hpv, e2.symm.map_adj_iff] at hadj
      exact absurd hadj (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
    · rw [he_inr u i xu un hu hpu, he_inl v j xv vm hv hpv, e2.symm.map_adj_iff] at hadj
      exact absurd hadj (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
    · rw [he_inr u i xu un hu hpu, he_inr v j xv vn hv hpv, e2.symm.map_adj_iff,
        SimpleGraph.LabeledGraph.par_adj_inr, eN.symm.map_adj_iff] at hadj
      rw [← e1.map_adj_iff (u := u) (v := v), hu, hv]
      rcases eq_or_ne i j with rfl | hne
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_same] at hadj ⊢
        rw [← (ePar i).map_adj_iff, hpu, hpv, SimpleGraph.LabeledGraph.par_adj_inr]
        exact hadj
      · rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]; exact hne

/-- Observation `obs:size` (non-increase) for `g↓`: `H.card = G.card` and
`H.complEdgeCount ≤ G.complEdgeCount`. -/
public theorem obs_size_gdr_le {H G : Graph} (h : gdr H G) :
    H.card = G.card ∧ H.complEdgeCount ≤ G.complEdgeCount := by
  rcases gdr_iff.mp h with ⟨n, P, M, N, rfl, rfl⟩
  have hres := gdr_edge_sub P M N
  exact ⟨hres.1, hres.2.1⟩

/-- Observation `obs:size` for `g↓`: strictly decreases size whenever premise and conclusion are
not isomorphic. -/
public theorem obs_size_gdr {H G : Graph} (h : gdr H G) (hne : ¬ GraphEquiv H G) :
    GraphSizeLT H G := by
  rcases gdr_iff.mp h with ⟨n, P, M, N, rfl, rfl⟩
  have hres := gdr_edge_sub P M N
  exact SimpleGraph.FinVertexLabeledGraph.lexLT_of_card_eq_of_complEdgeCount_lt hres.1
    (lt_of_le_of_ne hres.2.1 (fun heq ↦ hne (hres.2.2 heq)))

/-- Observation `obs:size` for `p↓`: prime down strictly decreases size bottom-up. -/
public theorem obs_size_pdr {H G : Graph} (h : pdr H G) : GraphSizeLT H G := by
  classical
  have hgdr : gdr H G := LinearLogic.rulePdr_imp_ruleGdr h
  rcases pdr_iff.mp h with ⟨n, P, M, N, hn, hP, hM, rfl, rfl⟩
  apply obs_size_gdr hgdr
  intro ⟨iso⟩
  have hL := twice_complEdgeCount_compose_formula (⊤ : SimpleGraph (Fin n))
    (fun i ↦ parGraph (M i) (N i))
  have hpar_eq : ∀ i, (parGraph (M i) (N i)).complEdgeCount =
      (M i).complEdgeCount + (N i).complEdgeCount + (M i).card * (N i).card := fun i ↦ by
    have hpe : contextPlug (M i) ∅ (N i) = parGraph (M i) (N i) :=
      SimpleGraph.FinVertexLabeledGraph.plug_empty_set (M i) (N i)
    rw [← hpe, complEdgeCount_plug_formula, natCard_compl_empty]
  have hR0 : (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N)).complEdgeCount =
      (skeletonCompose Pᶜ M).complEdgeCount + (skeletonCompose P N).complEdgeCount +
        (skeletonCompose Pᶜ M).card * (skeletonCompose P N).card := by
    have hpe : contextPlug (skeletonCompose Pᶜ M) ∅ (skeletonCompose P N) =
        parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N) :=
      SimpleGraph.FinVertexLabeledGraph.plug_empty_set _ _
    rw [← hpe, complEdgeCount_plug_formula, natCard_compl_empty]
  have hRM := twice_complEdgeCount_compose_formula Pᶜ M
  have hRN := twice_complEdgeCount_compose_formula P N
  have hbot0 : crossComplCard (⊤ : SimpleGraph (Fin n)) (fun i ↦ parGraph (M i) (N i)) = 0 := by
    unfold crossComplCard
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz : ∑ j : Fin n, @ite _ ((⊤ : SimpleGraph (Fin n))ᶜ.Adj i j)
        (Classical.propDecidable _) (parGraph (M j) (N j)).card 0 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [hz, mul_zero]
  rw [hbot0, add_zero] at hL
  obtain ⟨j, hj⟩ := hP.exists_adj_of_three_le (by simp; omega) (⟨0, by omega⟩ : Fin n)
  have hcross_pos : 0 < crossComplCard Pᶜ M := by
    unfold crossComplCard
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i : Fin n ↦
      (M i).card * ∑ k : Fin n, @ite _ (Pᶜᶜ.Adj i k) (Classical.propDecidable _) (M k).card 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
    refine Nat.mul_pos (hM ⟨0, by omega⟩) ?_
    have hj' : Pᶜᶜ.Adj (⟨0, by omega⟩ : Fin n) j := by simpa using hj
    have hterm : (M j).card ≤ ∑ k : Fin n,
        @ite _ (Pᶜᶜ.Adj (⟨0, by omega⟩ : Fin n) k) (Classical.propDecidable _) (M k).card 0 := by
      have h1 := Finset.single_le_sum (f := fun k : Fin n ↦
        @ite _ (Pᶜᶜ.Adj (⟨0, by omega⟩ : Fin n) k) (Classical.propDecidable _) (M k).card 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      simpa [hj] using h1
    exact lt_of_lt_of_le (hM j) hterm
  have hmul_le : ∑ i : Fin n, (M i).card * (N i).card ≤
      (skeletonCompose Pᶜ M).card * (skeletonCompose P N).card := by
    change ∑ i : Fin n, (M i).card * (N i).card ≤
      (SimpleGraph.FinVertexLabeledGraph.compose Pᶜ M).card *
        (SimpleGraph.FinVertexLabeledGraph.compose P N).card
    rw [SimpleGraph.FinVertexLabeledGraph.compose_card,
      SimpleGraph.FinVertexLabeledGraph.compose_card, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := fun k ↦ (N k).card) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hsum_split : ∑ i : Fin n, (parGraph (M i) (N i)).complEdgeCount =
      (∑ i : Fin n, (M i).complEdgeCount) + (∑ i : Fin n, (N i).complEdgeCount) +
        ∑ i : Fin n, (M i).card * (N i).card := by
    simp_rw [hpar_eq, Finset.sum_add_distrib]
  have heq : (skeletonCompose (⊤ : SimpleGraph (Fin n))
      (fun i ↦ parGraph (M i) (N i))).complEdgeCount =
      (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N)).complEdgeCount :=
    SimpleGraph.FinVertexLabeledGraph.complEdgeCount_eq_of_iso iso
  omega

private theorem dualGraph_dualGraph (G : Graph) : dualGraph (dualGraph G) = G :=
  SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive G

private theorem dualGraph_card (G : Graph) : (dualGraph G).card = G.card :=
  SimpleGraph.FinVertexLabeledGraph.dual_card atomDual G

private theorem dualGraph_complEdgeCount (G : Graph) :
    (dualGraph G).complEdgeCount = G.edgeCount :=
  SimpleGraph.FinVertexLabeledGraph.complEdgeCount_dual atomDual G

private theorem gdr_of_gur_dual {H G : Graph} (h : gur H G) :
    gdr (dualGraph G) (dualGraph H) := by
  rw [← Rule.dual_gur, Rule.dual_iff, dualGraph_dualGraph, dualGraph_dualGraph]
  exact h

/-- Observation `obs:size` (non-increase) for `g↑`. -/
public theorem obs_size_gur_le {H G : Graph} (h : gur H G) :
    H.card = G.card ∧ H.complEdgeCount ≤ G.complEdgeCount := by
  have hle := obs_size_gdr_le (gdr_of_gur_dual h)
  have hcard : H.card = G.card := by
    have h1 := hle.1
    rw [dualGraph_card, dualGraph_card] at h1
    exact h1.symm
  have h1 := twice_edgeCount_add_complEdgeCount H
  have h2 := twice_edgeCount_add_complEdgeCount G
  have hle2 : G.edgeCount ≤ H.edgeCount := by
    have := hle.2
    rw [dualGraph_complEdgeCount, dualGraph_complEdgeCount] at this
    exact this
  rw [hcard] at h1
  exact ⟨hcard, by omega⟩

/-- Observation `obs:size` for `g↑`: strictly decreases size whenever premise and conclusion are
not isomorphic. -/
public theorem obs_size_gur {H G : Graph} (h : gur H G) (hne : ¬ GraphEquiv H G) :
    GraphSizeLT H G := by
  have hdual := gdr_of_gur_dual h
  have hne' : ¬ GraphEquiv (dualGraph G) (dualGraph H) := by
    intro ⟨e⟩
    apply hne
    have e' := (SimpleGraph.FinVertexLabeledGraph.Iso.dual atomDual e).symm
    rw [SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive,
      SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive] at e'
    exact ⟨e'⟩
  have hlt := obs_size_gdr hdual hne'
  have hle := obs_size_gur_le h
  have hedge_lt : G.edgeCount < H.edgeCount := by
    rw [graphSizeLT_iff] at hlt
    rcases hlt with h1 | ⟨_, h2⟩
    · rw [dualGraph_card, dualGraph_card] at h1
      have hcard := hle.1
      omega
    · rw [dualGraph_complEdgeCount, dualGraph_complEdgeCount] at h2
      exact h2
  have h1 := twice_edgeCount_add_complEdgeCount H
  have h2 := twice_edgeCount_add_complEdgeCount G
  rw [hle.1] at h1
  exact SimpleGraph.FinVertexLabeledGraph.lexLT_of_card_eq_of_complEdgeCount_lt hle.1
    (show H.complEdgeCount < G.complEdgeCount by omega)

/-- Observation `obs:size` for `p↑`: prime up strictly decreases size bottom-up. -/
public theorem obs_size_pur {H G : Graph} (h : pur H G) : GraphSizeLT H G := by
  have hdual : pdr (dualGraph G) (dualGraph H) := by
    rw [← Rule.dual_pur, Rule.dual_iff, dualGraph_dualGraph, dualGraph_dualGraph]
    exact h
  have hlt := obs_size_pdr hdual
  have hgur : gur H G := LinearLogic.rulePur_imp_ruleGur h
  apply obs_size_gur hgur
  intro ⟨e⟩
  have e' := (SimpleGraph.FinVertexLabeledGraph.Iso.dual atomDual e).symm
  exact SimpleGraph.FinVertexLabeledGraph.lexLT_irrefl (dualGraph H)
    (SimpleGraph.FinVertexLabeledGraph.lexLT_of_iso_left e' hlt)

/-! ### Monotonicity and quantitative `GS` length bounds -/

/-- Monotonicity of `GraphSizeLT` under context plugging `C[·]_R`. -/
public theorem obs_size_mono_plug (C : Graph) (R : Set (Fin C.card)) {H G : Graph}
    (h : GraphSizeLT H G) :
    GraphSizeLT (contextPlug C R H) (contextPlug C R G) := by
  rw [graphSizeLT_iff] at h ⊢
  rcases h with hlt | ⟨heq, hclt⟩
  · left
    change C.card + H.card < C.card + G.card
    exact Nat.add_lt_add_left hlt C.card
  · right
    refine ⟨by change C.card + H.card = C.card + G.card; rw [heq], ?_⟩
    rw [complEdgeCount_plug_formula, complEdgeCount_plug_formula, heq]
    have hlt' : H.complEdgeCount < G.complEdgeCount := hclt
    omega

/-- Monotonicity of `GraphSizeLT` under updating a single fiber of `skeletonCompose Q M`. -/
public theorem obs_size_mono_compose {n : ℕ} (Q : SimpleGraph (Fin n)) (M : Fin n → Graph)
    (i : Fin n) {H : Graph} (h : GraphSizeLT H (M i)) :
    GraphSizeLT (skeletonCompose Q (Function.update M i H)) (skeletonCompose Q M) := by
  have e1 := composeUpdateAsPlugIso Q M i H
  have e2 : GraphIso (skeletonCompose Q M)
      (contextPlug (skeletonCompose Q (Function.update M i unitGraph))
        {v | Q.Adj (finSigmaFinEquiv.symm v).1 i} (M i)) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp)).trans
      (composeUpdateAsPlugIso Q M i (M i))
  have hplug := obs_size_mono_plug (skeletonCompose Q (Function.update M i unitGraph))
    {v | Q.Adj (finSigmaFinEquiv.symm v).1 i} h
  exact SimpleGraph.FinVertexLabeledGraph.lexLT_of_iso_right e2.symm
    (SimpleGraph.FinVertexLabeledGraph.lexLT_of_iso_left e1.symm hplug)

/-- Every sequential step in `GS` strictly decreases the graph size bottom-up. -/
public theorem SeqStep.graphSizeLT_GS {H G : Graph} (hs : SeqStep GS H G) :
    GraphSizeLT H G := by
  rcases hs with ⟨C, R, A, B, r, hr, hab, ⟨eHA⟩, ⟨eGB⟩⟩
  have hAB : GraphSizeLT A B := by
    rw [GS_eq] at hr
    rcases hr with rfl | rfl | rfl
    · exact obs_size_aidr hab
    · exact obs_size_ssdr hab
    · exact obs_size_pdr hab
  have hplug := obs_size_mono_plug C R hAB
  exact SimpleGraph.FinVertexLabeledGraph.lexLT_of_iso_right eGB.symm
    (SimpleGraph.FinVertexLabeledGraph.lexLT_of_iso_left eHA.symm hplug)

/-- Observation `obs:size` (quantitative `GS` bound): in every `GS`-derivation `d : H ⊢ G`,
vertex count is non-decreasing and `|E_{H̄}| + |d| ≤ |E_{Ḡ}|`. -/
public theorem obs_size_GS_complEdge_bound {H G : Graph} (d : Derivation GS H G) :
    H.card ≤ G.card ∧ H.complEdgeCount + d.length ≤ G.complEdgeCount := by
  induction d with
  | id A =>
    change A.card ≤ A.card ∧ A.complEdgeCount + (OpenDeriv.id A).length ≤ A.complEdgeCount
    rw [LinearLogic.OpenDeriv.length_id]
    omega
  | @iso G₁ G₂ e =>
    have hc : G₁.card = G₂.card := SimpleGraph.FinVertexLabeledGraph.Iso.card_eq e
    have he : G₁.complEdgeCount = G₂.complEdgeCount :=
      SimpleGraph.FinVertexLabeledGraph.complEdgeCount_eq_of_iso e
    change G₁.card ≤ G₂.card ∧ G₁.complEdgeCount + (OpenDeriv.iso e).length ≤ G₂.complEdgeCount
    rw [LinearLogic.OpenDeriv.length_iso, hc, he]
    omega
  | step r hr hab =>
    change _ ≤ _ ∧ _ + (OpenDeriv.step r hr hab).length ≤ _
    rw [LinearLogic.OpenDeriv.length_step]
    rw [GS_eq] at hr
    rcases hr with rfl | rfl | rfl
    · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
      have h1 : (parGraph (atomGraph (atomDual a)) (atomGraph a)).complEdgeCount = 1 := by
        have hpe : contextPlug (atomGraph (atomDual a)) ∅ (atomGraph a) =
            parGraph (atomGraph (atomDual a)) (atomGraph a) :=
          SimpleGraph.FinVertexLabeledGraph.plug_empty_set _ _
        rw [← hpe, complEdgeCount_plug_formula, natCard_compl_empty]
        simp only [SimpleGraph.FinVertexLabeledGraph.complEdgeCount_single,
          SimpleGraph.FinVertexLabeledGraph.single_card]
      have h0c : unitGraph.card = 0 := SimpleGraph.FinVertexLabeledGraph.empty_card
      have h0e : unitGraph.complEdgeCount = 0 :=
        SimpleGraph.FinVertexLabeledGraph.complEdgeCount_empty
      rw [h1, h0c, h0e]
      omega
    · have hlt := obs_size_ssdr hab
      rw [graphSizeLT_iff] at hlt
      rcases ssdr_iff.mp hab with ⟨B, S, A, _, _, rfl, rfl⟩
      have hc : (contextPlug B S A).card = (parGraph B A).card := by
        change (SimpleGraph.FinVertexLabeledGraph.plug B S A).card =
          (SimpleGraph.FinVertexLabeledGraph.par B A).card
        rw [SimpleGraph.FinVertexLabeledGraph.plug_card, SimpleGraph.FinVertexLabeledGraph.par_card]
      rcases hlt with h1 | ⟨_, h2⟩ <;> omega
    · have hlt := obs_size_pdr hab
      have hle := obs_size_gdr_le (LinearLogic.rulePdr_imp_ruleGdr hab)
      rw [graphSizeLT_iff] at hlt
      rcases hlt with h1 | ⟨_, h2⟩ <;> omega
  | @comp G₁ G₂ G₃ d₁ d₂ ih₁ ih₂ =>
    have h1 : G₁.card ≤ G₂.card ∧ G₁.complEdgeCount + d₁.length ≤ G₂.complEdgeCount := ih₁
    have h2 : G₂.card ≤ G₃.card ∧ G₂.complEdgeCount + d₂.length ≤ G₃.complEdgeCount := ih₂
    change G₁.card ≤ G₃.card ∧ G₁.complEdgeCount + (d₁.comp d₂).length ≤ G₃.complEdgeCount
    rw [LinearLogic.OpenDeriv.length_comp]
    omega
  | @compose n Q F₁ F₂ ds ih =>
    change (skeletonCompose Q F₁).card ≤ (skeletonCompose Q F₂).card ∧
      (skeletonCompose Q F₁).complEdgeCount + (OpenDeriv.compose Q ds).length ≤
        (skeletonCompose Q F₂).complEdgeCount
    rw [LinearLogic.OpenDeriv.length_compose]
    refine ⟨by
      change (SimpleGraph.FinVertexLabeledGraph.compose Q F₁).card ≤
        (SimpleGraph.FinVertexLabeledGraph.compose Q F₂).card
      rw [SimpleGraph.FinVertexLabeledGraph.compose_card,
        SimpleGraph.FinVertexLabeledGraph.compose_card]
      exact Finset.sum_le_sum fun i _ ↦ (ih i).1, ?_⟩
    classical
    have h1 := twice_complEdgeCount_compose_formula Q F₁
    have h2 := twice_complEdgeCount_compose_formula Q F₂
    have hsum1 : (∑ i : Fin n, (F₁ i).complEdgeCount) + ∑ i : Fin n, (ds i).length ≤
        ∑ i : Fin n, (F₂ i).complEdgeCount := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (ih i).2
    have hsum2 : crossComplCard Q F₁ ≤ crossComplCard Q F₂ := by
      unfold crossComplCard
      refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul (ih i).1 (Finset.sum_le_sum fun j _ ↦ ?_)
      split_ifs
      · exact (ih j).1
      · exact le_rfl
    have h1' : 2 * (skeletonCompose Q F₁).complEdgeCount =
        2 * (∑ i : Fin n, (F₁ i).complEdgeCount) + crossComplCard Q F₁ := h1
    have h2' : 2 * (skeletonCompose Q F₂).complEdgeCount =
        2 * (∑ i : Fin n, (F₂ i).complEdgeCount) + crossComplCard Q F₂ := h2
    omega

/-- Observation `obs:size` (length bound): every `GS`-derivation with conclusion `G` has length
at most `|V_G|² + |V_G|`. -/
public theorem obs_size_GS_length_bound {H G : Graph} (d : Derivation GS H G) :
    d.length ≤ G.card * G.card + G.card := by
  have h1 := (obs_size_GS_complEdge_bound d).2
  have h2 := complEdgeCount_le_card_sq G
  omega

end

end Papers.arxiv_2012_01102
