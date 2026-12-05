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

public import Papers.arxiv_2012_01102.Part1_Size

/-!
# Section 8 Auxiliary: Connectors, Subconnectors, Connector Multisets, and Strict `GS+` Derivations

Auxiliary theory for Section 8 (Analyticity and Conservativity) of Acclavio, Horne, and
Straßburger (2022), *An Analytic Propositional Proof System on Graphs*:
- Connector and subconnector API, the embedding characterization
  `isSubconnector_iff_embedding`, the Section 8 example characterizations, and cograph
  connector characterizations;
- Well-defined prime-connector size multiset `badMultiset`, additivity under `⅋`, `⊗`, and
  nonempty context plugging, and vertex-deletion monotonicity;
- Strong-module trichotomy for prime compositions and single-vertex prime extension lemmas;
- Strict `GS+` sequential derivations (`GSplusStrict`), `strictify_gsplus`, `lem_g_down_strict`,
  conversion to `OpenDeriv.AllGraphs`, and the edgeless-graph analyticity base case.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### 1. Connectors and Subconnectors (`LBF-LMCS.tex:3687-3701`) -/

/-- `IsConnector` is invariant under labeled graph isomorphism on the host graph `G`. -/
public theorem IsConnector.of_iso {n : ℕ} {P : SimpleGraph (Fin n)} {G H : Graph}
    (hGH : GraphEquiv G H) (h : IsConnector P G) : IsConnector P H := by
  rcases hGH with ⟨eGH⟩
  cases h with
  | par_root hA hB e =>
      exact IsConnector.par_root hA hB ⟨eGH.symm.trans e.some⟩
  | par_left hA hB e hP =>
      exact IsConnector.par_left hA hB ⟨eGH.symm.trans e.some⟩ hP
  | par_right hA hB e hP =>
      exact IsConnector.par_right hA hB ⟨eGH.symm.trans e.some⟩ hP
  | tens_root hA hB e =>
      exact IsConnector.tens_root hA hB ⟨eGH.symm.trans e.some⟩
  | tens_left hA hB e hP =>
      exact IsConnector.tens_left hA hB ⟨eGH.symm.trans e.some⟩ hP
  | tens_right hA hB e hP =>
      exact IsConnector.tens_right hA hB ⟨eGH.symm.trans e.some⟩ hP
  | prime_root hn hP hA e hPQ =>
      exact IsConnector.prime_root hn hP hA ⟨eGH.symm.trans e.some⟩ hPQ
  | prime_child hn hP hA e i hQ =>
      exact IsConnector.prime_child hn hP hA ⟨eGH.symm.trans e.some⟩ i hQ

/-- `IsConnector` is invariant under simple-graph isomorphism on the connector `P`. -/
public theorem IsConnector.of_graphIso {m n : ℕ} {Q : SimpleGraph (Fin m)}
    {P : SimpleGraph (Fin n)} {G : Graph} (eQP : Nonempty (Q ≃g P))
    (h : IsConnector P G) : IsConnector Q G := by
  rcases eQP with ⟨e⟩
  have hmn : m = n := by
    have hc := Fintype.card_congr e.toEquiv
    simpa using hc
  subst hmn
  induction h with
  | par_root hA hB hIso =>
      have hQ : Q = ⊥ := by
        ext u v
        rw [← e.map_rel_iff]
        simp
      rw [hQ]
      exact IsConnector.par_root hA hB hIso
  | par_left hA hB hIso _ ih =>
      exact IsConnector.par_left hA hB hIso (ih e)
  | par_right hA hB hIso _ ih =>
      exact IsConnector.par_right hA hB hIso (ih e)
  | tens_root hA hB hIso =>
      have hQ : Q = ⊤ := by
        ext u v
        rw [← e.map_rel_iff]
        simp [e.injective.ne_iff]
      rw [hQ]
      exact IsConnector.tens_root hA hB hIso
  | tens_left hA hB hIso _ ih =>
      exact IsConnector.tens_left hA hB hIso (ih e)
  | tens_right hA hB hIso _ ih =>
      exact IsConnector.tens_right hA hB hIso (ih e)
  | prime_root hn hP hA hIso hPQ =>
      exact IsConnector.prime_root hn hP hA hIso ⟨e.trans hPQ.some⟩
  | prime_child hn hP hA hIso i _ ih =>
      exact IsConnector.prime_child hn hP hA hIso i (ih e)

private theorem isPrimeGraph_fin_two (Q : SimpleGraph (Fin 2)) : Q.IsPrimeGraph :=
  SimpleGraph.isPrimeGraph_of_ncard_le_two (by simp)

/-- Every connector `P` of `G` is a prime graph on `n = 2` or `n ≥ 4` vertices. -/
public theorem IsConnector.isPrime {n : ℕ} {P : SimpleGraph (Fin n)} {G : Graph}
    (h : IsConnector P G) : 2 ≤ n ∧ P.IsPrimeGraph ∧ (n = 2 ∨ 4 ≤ n) := by
  induction h with
  | par_root _ _ _ => exact ⟨le_rfl, isPrimeGraph_fin_two _, Or.inl rfl⟩
  | par_left _ _ _ _ ih => exact ih
  | par_right _ _ _ _ ih => exact ih
  | tens_root _ _ _ => exact ⟨le_rfl, isPrimeGraph_fin_two _, Or.inl rfl⟩
  | tens_left _ _ _ _ ih => exact ih
  | tens_right _ _ _ _ ih => exact ih
  | prime_root hn hP _ _ hPQ =>
      exact ⟨by omega, hPQ.some.symm.isPrimeGraph_iff.mp hP, Or.inr hn⟩
  | prime_child _ _ _ _ _ _ ih => exact ih

private def parInlEmbedding (A B : Graph) : A.graph ↪g (parGraph A B).graph :=
  (SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm.toEmbedding.comp
    ⟨⟨Sum.inl, Sum.inl_injective⟩, fun {_ _} ↦ Iff.rfl⟩

private def parInrEmbedding (A B : Graph) : B.graph ↪g (parGraph A B).graph :=
  (SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm.toEmbedding.comp
    ⟨⟨Sum.inr, Sum.inr_injective⟩, fun {_ _} ↦ Iff.rfl⟩

private def tensInlEmbedding (A B : Graph) : A.graph ↪g (tensGraph A B).graph :=
  (SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm.toEmbedding.comp
    SimpleGraph.Embedding.joinInl

private def tensInrEmbedding (A B : Graph) : B.graph ↪g (tensGraph A B).graph :=
  (SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm.toEmbedding.comp
    SimpleGraph.Embedding.joinInr

private def composeFiberEmbedding {n : ℕ} (P : SimpleGraph (Fin n)) (A : Fin n → Graph)
    (i : Fin n) : (A i).graph ↪g (skeletonCompose P A).graph :=
  (SimpleGraph.FinVertexLabeledGraph.composeIso P A).toSimpleGraphIso.symm.toEmbedding.comp
    (SimpleGraph.Embedding.substFiber P (fun j ↦ (A j).graph) i)

private def composeSkeletonEmbedding {n : ℕ} (P : SimpleGraph (Fin n)) (A : Fin n → Graph)
    (hA : ∀ i, 0 < (A i).card) : P ↪g (skeletonCompose P A).graph :=
  let f : P ↪g P.subst (fun j ↦ (A j).graph) :=
    { toFun := fun i ↦ (⟨i, ⟨0, hA i⟩⟩ : (j : Fin n) × Fin (A j).card)
      inj' := fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1
      map_rel_iff' := fun {i j} ↦ by
        change (P.subst (fun k ↦ (A k).graph)).Adj ⟨i, ⟨0, hA i⟩⟩ ⟨j, ⟨0, hA j⟩⟩ ↔ P.Adj i j
        rcases eq_or_ne i j with rfl | hij
        · simp
        · exact SimpleGraph.subst_adj_mk_of_ne hij }
  (SimpleGraph.FinVertexLabeledGraph.composeIso P A).toSimpleGraphIso.symm.toEmbedding.comp f

/-- Every connector `P` of `G` embeds as an induced subgraph of `G.graph`. -/
public theorem IsConnector.nonempty_embedding {n : ℕ} {P : SimpleGraph (Fin n)} {G : Graph}
    (h : IsConnector P G) : Nonempty (P ↪g G.graph) := by
  induction h with
  | @par_root G A B hA hB e =>
      rcases e with ⟨e⟩
      let f : (⊥ : SimpleGraph (Fin 2)) ↪g (A.graph ⊕g B.graph) :=
        { toFun := fun i ↦ if i = 0 then .inl ⟨0, hA⟩ else .inr ⟨0, hB⟩
          inj' := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢
          map_rel_iff' := fun {i j} ↦ by
            change (A.graph ⊕g B.graph).Adj
              (if i = 0 then .inl ⟨0, hA⟩ else .inr ⟨0, hB⟩)
              (if j = 0 then .inl ⟨0, hA⟩ else .inr ⟨0, hB⟩) ↔ (⊥ : SimpleGraph (Fin 2)).Adj i j
            fin_cases i <;> fin_cases j <;> simp }
      exact ⟨e.toSimpleGraphIso.symm.toEmbedding.comp
        ((SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.symm.toEmbedding.comp f)⟩
  | @par_left _ _ G A B _ _ e _ ih =>
      exact ⟨e.some.toSimpleGraphIso.symm.toEmbedding.comp
        ((parInlEmbedding A B).comp ih.some)⟩
  | @par_right _ _ G A B _ _ e _ ih =>
      exact ⟨e.some.toSimpleGraphIso.symm.toEmbedding.comp
        ((parInrEmbedding A B).comp ih.some)⟩
  | @tens_root G A B hA hB e =>
      rcases e with ⟨e⟩
      let f : (⊤ : SimpleGraph (Fin 2)) ↪g (A.graph.join B.graph) :=
        { toFun := fun i ↦ if i = 0 then .inl ⟨0, hA⟩ else .inr ⟨0, hB⟩
          inj' := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢
          map_rel_iff' := fun {i j} ↦ by
            change (A.graph.join B.graph).Adj
              (if i = 0 then .inl ⟨0, hA⟩ else .inr ⟨0, hB⟩)
              (if j = 0 then .inl ⟨0, hA⟩ else .inr ⟨0, hB⟩) ↔ (⊤ : SimpleGraph (Fin 2)).Adj i j
            fin_cases i <;> fin_cases j <;> simp }
      exact ⟨e.toSimpleGraphIso.symm.toEmbedding.comp
        ((SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.symm.toEmbedding.comp f)⟩
  | @tens_left _ _ G A B _ _ e _ ih =>
      exact ⟨e.some.toSimpleGraphIso.symm.toEmbedding.comp
        ((tensInlEmbedding A B).comp ih.some)⟩
  | @tens_right _ _ G A B _ _ e _ ih =>
      exact ⟨e.some.toSimpleGraphIso.symm.toEmbedding.comp
        ((tensInrEmbedding A B).comp ih.some)⟩
  | @prime_root n P Q G A _ _ hA e hPQ =>
      exact ⟨e.some.toSimpleGraphIso.symm.toEmbedding.comp
        ((composeSkeletonEmbedding P A hA).comp hPQ.some.toEmbedding)⟩
  | @prime_child _ _ _ P G A _ _ _ e i _ ih =>
      exact ⟨e.some.toSimpleGraphIso.symm.toEmbedding.comp
        ((composeFiberEmbedding P A i).comp ih.some)⟩

private theorem prime_embedding_cases_sum {m : ℕ} {Q : SimpleGraph (Fin m)}
    (hm : 2 ≤ m) (hQ : Q.IsPrimeGraph) {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : Q ↪g (G₁ ⊕g G₂)) :
    Nonempty (Q ↪g G₁) ∨ Nonempty (Q ↪g G₂) ∨
      (m = 2 ∧ Nonempty (Q ≃g (⊥ : SimpleGraph (Fin 2)))) := by
  by_cases hL : ∀ u : Fin m, (f u).isLeft
  · refine Or.inl ⟨{
      toFun := fun u ↦ (f u).getLeft (hL u)
      inj' := fun u v h ↦ f.injective (by
        obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp (hL u)
        obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp (hL v)
        have h1 : (f u).getLeft (hL u) = a := by simp [ha]
        have h2 : (f v).getLeft (hL v) = b := by simp [hb]
        rw [ha, hb, ← h1, ← h2]
        exact congrArg Sum.inl h)
      map_rel_iff' := fun {u v} ↦ by
        change G₁.Adj ((f u).getLeft (hL u)) ((f v).getLeft (hL v)) ↔ Q.Adj u v
        obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp (hL u)
        obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp (hL v)
        have h1 : (f u).getLeft (hL u) = a := by simp [ha]
        have h2 : (f v).getLeft (hL v) = b := by simp [hb]
        rw [h1, h2]
        have hadj := f.map_rel_iff (a := u) (b := v)
        simpa [ha, hb] using hadj }⟩
  · by_cases hR : ∀ u : Fin m, (f u).isRight
    · refine Or.inr (Or.inl ⟨{
        toFun := fun u ↦ (f u).getRight (hR u)
        inj' := fun u v h ↦ f.injective (by
          obtain ⟨a, ha⟩ := Sum.isRight_iff.mp (hR u)
          obtain ⟨b, hb⟩ := Sum.isRight_iff.mp (hR v)
          have h1 : (f u).getRight (hR u) = a := by simp [ha]
          have h2 : (f v).getRight (hR v) = b := by simp [hb]
          rw [ha, hb, ← h1, ← h2]
          exact congrArg Sum.inr h)
        map_rel_iff' := fun {u v} ↦ by
          change G₂.Adj ((f u).getRight (hR u)) ((f v).getRight (hR v)) ↔ Q.Adj u v
          obtain ⟨a, ha⟩ := Sum.isRight_iff.mp (hR u)
          obtain ⟨b, hb⟩ := Sum.isRight_iff.mp (hR v)
          have h1 : (f u).getRight (hR u) = a := by simp [ha]
          have h2 : (f v).getRight (hR v) = b := by simp [hb]
          rw [h1, h2]
          have hadj := f.map_rel_iff (a := u) (b := v)
          simpa [ha, hb] using hadj }⟩)
    · push Not at hL hR
      obtain ⟨u₀, hu₀⟩ := hL
      obtain ⟨v₀, hv₀⟩ := hR
      have hnc : ¬ Q.Connected := by
        intro hc
        obtain ⟨p⟩ := hc u₀ v₀
        obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart {x : Fin m | (f x).isRight}
          (by cases h : f u₀ <;> simp [h] at hu₀ ⊢)
          (by cases h : f v₀ <;> simp [h] at hv₀ ⊢)
        have hadj : (G₁ ⊕g G₂).Adj (f d.fst) (f d.snd) := f.map_rel_iff.mpr d.adj
        rcases hf1 : f d.fst with a | a <;> rcases hf2 : f d.snd with b | b
        · simp [hf1] at hd1
        · simp [hf1] at hd1
        · simp [hf1, hf2] at hadj
        · exact hd2 (by simp [hf2])
      have hm2 : m = 2 := by
        by_contra hne
        have h3 : 3 ≤ Nat.card (Fin m) := by simp; omega
        exact hnc (hQ.connected_of_three_le h3)
      subst hm2
      refine Or.inr (Or.inr ⟨rfl, ⟨{
        toEquiv := Equiv.refl (Fin 2)
        map_rel_iff' := fun {u v} ↦ by
          have hbot : ∀ x y : Fin 2, ¬ Q.Adj x y := by
            intro x y hadj
            have hu_ne : u₀ ≠ v₀ := fun h ↦ by
              subst h
              cases hf : f u₀ <;> simp [hf] at hu₀ hv₀
            have hno : ¬ Q.Adj u₀ v₀ := by
              intro h
              have hadj' := f.map_rel_iff.mpr h
              rcases hf1 : f u₀ with a | a <;> rcases hf2 : f v₀ with b | b
              · simp [hf1] at hu₀
              · simp [hf1] at hu₀
              · simp [hf1, hf2] at hadj'
              · simp [hf2] at hv₀
            have hxy : x ≠ y := hadj.ne
            fin_cases x <;> fin_cases y <;> fin_cases u₀ <;> fin_cases v₀ <;>
              first | exact hxy rfl | exact hu_ne rfl | exact hno hadj | exact hno hadj.symm
          exact iff_of_false (by simp) (hbot u v) }⟩⟩)

private theorem prime_embedding_cases_join {m : ℕ} {Q : SimpleGraph (Fin m)}
    (hm : 2 ≤ m) (hQ : Q.IsPrimeGraph) {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : Q ↪g (G₁.join G₂)) :
    Nonempty (Q ↪g G₁) ∨ Nonempty (Q ↪g G₂) ∨
      (m = 2 ∧ Nonempty (Q ≃g (⊤ : SimpleGraph (Fin 2)))) := by
  have hfc : Qᶜ ↪g (G₁ᶜ ⊕g G₂ᶜ) :=
    { toFun := f
      inj' := f.injective
      map_rel_iff' := fun {u v} ↦ by
        change (G₁ᶜ ⊕g G₂ᶜ).Adj (f u) (f v) ↔ Qᶜ.Adj u v
        rw [← SimpleGraph.compl_join_eq_sum_compl G₁ G₂]
        simp only [SimpleGraph.compl_adj, f.injective.ne_iff, f.map_rel_iff] }
  have hQc : Qᶜ.IsPrimeGraph := SimpleGraph.isPrimeGraph_compl.mpr hQ
  rcases prime_embedding_cases_sum hm hQc hfc with hg | hg | ⟨rfl, ⟨e⟩⟩
  · obtain ⟨g⟩ := hg
    refine Or.inl ⟨{
      toFun := g
      inj' := g.injective
      map_rel_iff' := fun {u v} ↦ by
        by_cases huv : u = v
        · subst huv; simp
        · have h := g.map_rel_iff (a := u) (b := v)
          simp only [SimpleGraph.compl_adj, g.injective.ne_iff, huv, ne_eq, not_false_eq_true,
            true_and] at h
          exact not_iff_not.mp h }⟩
  · obtain ⟨g⟩ := hg
    refine Or.inr (Or.inl ⟨{
      toFun := g
      inj' := g.injective
      map_rel_iff' := fun {u v} ↦ by
        by_cases huv : u = v
        · subst huv; simp
        · have h := g.map_rel_iff (a := u) (b := v)
          simp only [SimpleGraph.compl_adj, g.injective.ne_iff, huv, ne_eq, not_false_eq_true,
            true_and] at h
          exact not_iff_not.mp h }⟩)
  · refine Or.inr (Or.inr ⟨rfl, ⟨{
      toEquiv := e.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        have h := e.map_rel_iff (a := u) (b := v)
        simp only [SimpleGraph.bot_adj, SimpleGraph.compl_adj, false_iff, not_and,
          Classical.not_not] at h
        exact ⟨fun hne ↦ h (e.injective.ne_iff.mp hne), fun hadj ↦ e.injective.ne_iff.mpr hadj.ne⟩
      }⟩⟩)

private theorem sigma_cast_mk_eq {α : Type*} {W : α → Type*} {i₀ : α}
    (x : Σ i, W i) (h : x.1 = i₀) : (⟨i₀, h ▸ x.2⟩ : Σ i, W i) = x := by
  rcases x with ⟨i, a⟩
  dsimp at h
  subst h
  rfl

private theorem prime_embedding_cases_subst {m n : ℕ} {Q : SimpleGraph (Fin m)}
    (hQ : Q.IsPrimeGraph) {P : SimpleGraph (Fin n)} {W : Fin n → Type*}
    {H : ∀ i : Fin n, SimpleGraph (W i)} (f : Q ↪g P.subst H) :
    (∃ i : Fin n, Nonempty (Q ↪g H i)) ∨ Nonempty (Q ↪g P) := by
  by_cases hinj : Function.Injective (fun u : Fin m ↦ (f u).1)
  · refine Or.inr ⟨{
      toFun := fun u ↦ (f u).1
      inj' := hinj
      map_rel_iff' := fun {u v} ↦ by
        rcases eq_or_ne u v with rfl | huv
        · simp
        · have hne : (f u).1 ≠ (f v).1 := hinj.ne huv
          have hadj := f.map_rel_iff (a := u) (b := v)
          rw [SimpleGraph.subst_adj_mk_of_ne hne] at hadj
          exact hadj }⟩
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨u₁, u₂, hEq, hne⟩ := hinj
    let i₀ : Fin n := (f u₁).1
    let M : Set (Fin m) := {x : Fin m | (f x).1 = i₀}
    have hMmod : Q.IsModule M := by
      intro z hz x y hx hy
      have hzx : (f z).1 ≠ (f x).1 := by
        change (f z).1 ≠ i₀ at hz; change (f x).1 = i₀ at hx; rw [hx]; exact hz
      have hzy : (f z).1 ≠ (f y).1 := by
        change (f z).1 ≠ i₀ at hz; change (f y).1 = i₀ at hy; rw [hy]; exact hz
      rw [← f.map_rel_iff, ← f.map_rel_iff, SimpleGraph.subst_adj_mk_of_ne hzx,
        SimpleGraph.subst_adj_mk_of_ne hzy, hx, hy]
    have hMnt : M.Nontrivial := ⟨u₁, rfl, u₂, hEq.symm, hne⟩
    have hMuniv : M = Set.univ := (hQ hMmod).resolve_right (Set.not_subsingleton_iff.mpr hMnt)
    have hall : ∀ u : Fin m, (f u).1 = i₀ := fun u ↦ by
      have : u ∈ M := hMuniv ▸ Set.mem_univ u
      exact this
    refine Or.inl ⟨i₀, ⟨{
      toFun := fun u ↦ (hall u) ▸ (f u).2
      inj' := fun u v h ↦ f.injective (by
        have h1 := sigma_cast_mk_eq (f u) (hall u)
        have h2 := sigma_cast_mk_eq (f v) (hall v)
        rw [← h1, ← h2]
        exact congrArg (Sigma.mk i₀) h)
      map_rel_iff' := fun {u v} ↦ by
        have hadj := f.map_rel_iff (a := u) (b := v)
        have h1 := sigma_cast_mk_eq (f u) (hall u)
        have h2 := sigma_cast_mk_eq (f v) (hall v)
        rw [← h1, ← h2, SimpleGraph.subst_adj_mk_same] at hadj
        exact hadj }⟩⟩

/-- Key characterization of subconnectors: for any prime graph `Q` on `m ≥ 2` vertices,
`Q` is a subconnector of `G` if and only if `Q` embeds as an induced subgraph of `G.graph`. -/
public theorem isSubconnector_iff_embedding {m : ℕ} {Q : SimpleGraph (Fin m)}
    (hm : 2 ≤ m) (hQ : Q.IsPrimeGraph) (G : Graph) :
    IsSubconnector Q G ↔ Nonempty (Q ↪g G.graph) := by
  constructor
  · rintro ⟨_, _, n, P, hP, ⟨f⟩⟩
    obtain ⟨g⟩ := hP.nonempty_embedding
    exact ⟨g.comp f⟩
  · intro hEmb
    suffices h : ∀ k : ℕ, ∀ H : Graph, H.card = k → Nonempty (Q ↪g H.graph) →
        IsSubconnector Q H from h G.card G rfl hEmb
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H hHcard ⟨f⟩
      have hcard_ge : 2 ≤ H.card := by
        have hle := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at hle
        exact le_trans hm hle
      rcases lem_newhope_exists H (by omega) with h1 | h2 | h3 | h4
      · rw [gallaiCase1_iff] at h1
        have h1' : H.card = 1 := h1
        omega
      · rcases (gallaiCase2_iff H).mp h2 with ⟨A, B, hA, hB, hAlt, hBlt, ⟨eAB⟩⟩
        let f' : Q ↪g (A.graph ⊕g B.graph) :=
          ((SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso.toEmbedding.comp
            eAB.toSimpleGraphIso.toEmbedding).comp f
        rcases prime_embedding_cases_sum hm hQ f' with hEA | hEB | ⟨rfl, ⟨eBot⟩⟩
        · rcases ih A.card (hHcard ▸ hAlt) A rfl hEA with ⟨_, _, n, P, hPA, hQP⟩
          exact ⟨hm, hQ, n, P, IsConnector.par_left hA hB ⟨eAB⟩ hPA, hQP⟩
        · rcases ih B.card (hHcard ▸ hBlt) B rfl hEB with ⟨_, _, n, P, hPB, hQP⟩
          exact ⟨hm, hQ, n, P, IsConnector.par_right hA hB ⟨eAB⟩ hPB, hQP⟩
        · exact ⟨hm, hQ, 2, ⊥, IsConnector.par_root hA hB ⟨eAB⟩, ⟨eBot.toEmbedding⟩⟩
      · rcases (gallaiCase3_iff H).mp h3 with ⟨A, B, hA, hB, hAlt, hBlt, ⟨eAB⟩⟩
        let f' : Q ↪g (A.graph.join B.graph) :=
          ((SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso.toEmbedding.comp
            eAB.toSimpleGraphIso.toEmbedding).comp f
        rcases prime_embedding_cases_join hm hQ f' with hEA | hEB | ⟨rfl, ⟨eTop⟩⟩
        · rcases ih A.card (hHcard ▸ hAlt) A rfl hEA with ⟨_, _, n, P, hPA, hQP⟩
          exact ⟨hm, hQ, n, P, IsConnector.tens_left hA hB ⟨eAB⟩ hPA, hQP⟩
        · rcases ih B.card (hHcard ▸ hBlt) B rfl hEB with ⟨_, _, n, P, hPB, hQP⟩
          exact ⟨hm, hQ, n, P, IsConnector.tens_right hA hB ⟨eAB⟩ hPB, hQP⟩
        · exact ⟨hm, hQ, 2, ⊤, IsConnector.tens_root hA hB ⟨eAB⟩, ⟨eTop.toEmbedding⟩⟩
      · rcases (gallaiCase4_iff H).mp h4 with ⟨n, P, A, hn, hP, hA, ⟨ePA⟩⟩
        let f' : Q ↪g P.subst (fun i ↦ (A i).graph) :=
          ((SimpleGraph.FinVertexLabeledGraph.composeIso P A).toSimpleGraphIso.toEmbedding.comp
            ePA.toSimpleGraphIso.toEmbedding).comp f
        rcases prime_embedding_cases_subst hQ f' with ⟨i, hEi⟩ | hEP
        · rcases ih (A i).card (hHcard ▸ (hA i).2) (A i) rfl hEi with ⟨_, _, r, R, hRi, hQR⟩
          exact ⟨hm, hQ, r, R,
            IsConnector.prime_child hn hP (fun j ↦ (hA j).1) ⟨ePA⟩ i hRi, hQR⟩
        · exact ⟨hm, hQ, n, P,
            IsConnector.prime_root hn hP (fun j ↦ (hA j).1) ⟨ePA⟩ ⟨SimpleGraph.Iso.refl⟩, hEP⟩

/-- `IsSubconnector` is hereditary under induced subgraph embeddings. -/
public theorem IsSubconnector.of_embedding {m : ℕ} {Q : SimpleGraph (Fin m)} {H G : Graph}
    (f : H.graph ↪g G.graph) (h : IsSubconnector Q H) : IsSubconnector Q G := by
  have hP := h.2.1
  have hm := h.1
  rw [isSubconnector_iff_embedding hm hP] at h ⊢
  exact ⟨f.comp h.some⟩

/-- `IsSubconnector` is invariant under labeled graph isomorphism. -/
public theorem IsSubconnector.of_iso {m : ℕ} {Q : SimpleGraph (Fin m)} {H G : Graph}
    (e : GraphEquiv H G) (h : IsSubconnector Q H) : IsSubconnector Q G :=
  h.of_embedding e.some.toSimpleGraphIso.toEmbedding

/-- Section 8 example (`LBF-LMCS.tex:3695-3696`): `⊗` (`⊤` on `Fin 2`) is a subconnector of `G`
iff `G` contains at least one edge. -/
public theorem isSubconnector_top_two_iff (G : Graph) :
    IsSubconnector (⊤ : SimpleGraph (Fin 2)) G ↔ ∃ u v : Fin G.card, G.graph.Adj u v := by
  rw [isSubconnector_iff_embedding le_rfl (isPrimeGraph_fin_two ⊤)]
  constructor
  · rintro ⟨f⟩
    exact ⟨f 0, f 1, f.map_rel_iff.mpr (by decide)⟩
  · rintro ⟨u, v, huv⟩
    refine ⟨{
      toFun := fun i ↦ if i = 0 then u else v
      inj' := fun i j h ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact (huv.ne (by simpa using h)).elim
        · exact (huv.ne.symm (by simpa using h)).elim
        · rfl
      map_rel_iff' := fun {i j} ↦ by
        change G.graph.Adj (if i = 0 then u else v) (if j = 0 then u else v) ↔
          (⊤ : SimpleGraph (Fin 2)).Adj i j
        fin_cases i <;> fin_cases j <;> simp [huv, huv.symm] }⟩

/-- Section 8 example (`LBF-LMCS.tex:3696-3698`): `⅋` (`⊥` on `Fin 2`) is a subconnector of `G`
iff `G` contains two distinct non-adjacent vertices. -/
public theorem isSubconnector_bot_two_iff (G : Graph) :
    IsSubconnector (⊥ : SimpleGraph (Fin 2)) G ↔
      ∃ u v : Fin G.card, u ≠ v ∧ ¬ G.graph.Adj u v := by
  rw [isSubconnector_iff_embedding le_rfl (isPrimeGraph_fin_two ⊥)]
  constructor
  · rintro ⟨f⟩
    exact ⟨f 0, f 1, f.injective.ne (by decide), fun h ↦ by simpa using f.map_rel_iff.mp h⟩
  · rintro ⟨u, v, hne, hnadj⟩
    have hnadj' : ¬ G.graph.Adj v u := fun h ↦ hnadj h.symm
    refine ⟨{
      toFun := fun i ↦ if i = 0 then u else v
      inj' := fun i j h ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hne (by simpa using h)).elim
        · exact (hne.symm (by simpa using h)).elim
        · rfl
      map_rel_iff' := fun {i j} ↦ by
        change G.graph.Adj (if i = 0 then u else v) (if j = 0 then u else v) ↔
          (⊥ : SimpleGraph (Fin 2)).Adj i j
        fin_cases i <;> fin_cases j <;> simp [hnadj, hnadj'] }⟩

/-- `pathGraph 4` is a prime simple graph. -/
public theorem pathGraph_four_isPrime : (SimpleGraph.pathGraph 4).IsPrimeGraph := by
  have h := (isPrime_P4Graph litA litB litC litD).2
  have e : SimpleGraph.pathGraph 4 ≃g (P4Graph litA litB litC litD).graph :=
    let f := P4Graph_embedding litA litB litC litD
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := f.map_rel_iff }
  exact e.isPrimeGraph_iff.mpr h

/-- Section 8 example (`LBF-LMCS.tex:3698-3700`): `P₄` is a subconnector of `G` iff `G` has a
prime connector `P` with `|V_P| ≥ 4`. -/
public theorem isSubconnector_pathGraph_four_iff (G : Graph) :
    IsSubconnector (SimpleGraph.pathGraph 4) G ↔
      ∃ (n : ℕ) (P : SimpleGraph (Fin n)), 4 ≤ n ∧ IsConnector P G := by
  constructor
  · rintro ⟨_, _, n, P, hPG, ⟨f⟩⟩
    have hle : 4 ≤ n := by
      have hc := Fintype.card_le_of_injective f f.injective
      simpa using hc
    exact ⟨n, P, hle, hPG⟩
  · rintro ⟨n, P, hn, hPG⟩
    have hPprime : P.IsPrimeGraph := hPG.isPrime.2.1
    have hEmb : Nonempty (SimpleGraph.pathGraph 4 ↪g P) :=
      hPprime.nonempty_pathGraph_four_embedding (by simp; omega)
    exact ⟨by omega, pathGraph_four_isPrime, n, P, hPG, hEmb⟩

/-- A graph is a cograph iff `P₄` is not a subconnector of `G`. -/
public theorem isCograph_iff_not_isSubconnector_pathGraph_four (G : Graph) :
    IsCograph G ↔ ¬ IsSubconnector (SimpleGraph.pathGraph 4) G := by
  rw [isSubconnector_iff_embedding (by omega) pathGraph_four_isPrime]
  exact not_nonempty_iff.symm

/-- A graph is a cograph iff every connector of `G` has `2` vertices (i.e., `⊥` or `⊤`). -/
public theorem isCograph_iff_connectors_card_two (G : Graph) :
    IsCograph G ↔ ∀ (n : ℕ) (P : SimpleGraph (Fin n)), IsConnector P G → n = 2 := by
  rw [isCograph_iff_not_isSubconnector_pathGraph_four, isSubconnector_pathGraph_four_iff]
  push Not
  constructor
  · intro h n P hPG
    have hlt := h n P
    rcases hPG.isPrime.2.2 with h2 | h4
    · exact h2
    · exact (hlt h4 hPG).elim
  · intro h n P hn hPG
    have := h n P hPG
    omega

/-- Section 8 example (`LBF-LMCS.tex:3693-3695`): the 12-vertex graph `exModDecGraph` from
Example `ex:modDec` has connectors `P₄`, `⊗` (`⊤`), and `⅋` (`⊥`). -/
public theorem exa_modDec_connectors :
    IsConnector (SimpleGraph.pathGraph 4) exModDecGraph ∧
    IsConnector (⊤ : SimpleGraph (Fin 2)) exModDecGraph ∧
    IsConnector (⊥ : SimpleGraph (Fin 2)) exModDecGraph := by
  let F : Fin 4 → Graph :=
    ![parGraph (atomGraph litF) (atomGraph litG),
      P4Graph litA litB litC litD,
      tensGraph (atomGraph (atomDual litF)) (atomGraph (atomDual litG)),
      P4Graph (atomDual litA) (atomDual litB) (atomDual litC) (atomDual litD)]
  have hFpos : ∀ i : Fin 4, 0 < (F i).card := fun i ↦ by fin_cases i <;> simp [F]
  have hIso : Nonempty (exModDecGraph.Iso (skeletonCompose (SimpleGraph.pathGraph 4) F)) :=
    ⟨SimpleGraph.FinVertexLabeledGraph.Iso.ofEq exModDecGraph_def⟩
  refine ⟨IsConnector.prime_root (by omega) pathGraph_four_isPrime hFpos hIso
      ⟨SimpleGraph.Iso.refl⟩,
    IsConnector.prime_child (by omega) pathGraph_four_isPrime hFpos hIso (2 : Fin 4)
      (IsConnector.tens_root (by simp) (by simp) ⟨SimpleGraph.FinVertexLabeledGraph.Iso.refl _⟩),
    IsConnector.prime_child (by omega) pathGraph_four_isPrime hFpos hIso (0 : Fin 4)
      (IsConnector.par_root (by simp) (by simp) ⟨SimpleGraph.FinVertexLabeledGraph.Iso.refl _⟩)⟩

/-! ### 2. Prime-Connector Size Multiset (`badMultiset`) -/

private theorem not_isPrimeGraph_bot_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ (⊥ : SimpleGraph (Fin n)).IsPrimeGraph := by
  intro hp
  have htriv := hp (SimpleGraph.isModule_bot ({(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩}))
  rw [SimpleGraph.isTrivialModule_iff] at htriv
  rcases htriv with huniv | hsub
  · have hmem : (⟨2, by omega⟩ : Fin n) ∈
        ({(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩} : Set (Fin n)) :=
      huniv ▸ Set.mem_univ _
    simp at hmem
  · have heq : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := hsub (by simp) (by simp)
    simp at heq

private theorem not_isPrimeGraph_top_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsPrimeGraph := by
  intro hp
  have htriv := hp (SimpleGraph.isModule_top ({(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩}))
  rw [SimpleGraph.isTrivialModule_iff] at htriv
  rcases htriv with huniv | hsub
  · have hmem : (⟨2, by omega⟩ : Fin n) ∈
        ({(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩} : Set (Fin n)) :=
      huniv ▸ Set.mem_univ _
    simp at hmem
  · have heq : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := hsub (by simp) (by simp)
    simp at heq

private theorem walk_subst_bot_fst_eq {n : ℕ} {W : Fin n → Type*}
    {H : ∀ i : Fin n, SimpleGraph (W i)} {x y : Σ i : Fin n, W i}
    (p : ((⊥ : SimpleGraph (Fin n)).subst H).Walk x y) : x.1 = y.1 := by
  induction p with
  | nil => rfl
  | @cons u v w hadj _ ih =>
      rcases eq_or_ne u.1 v.1 with h1 | hne
      · exact h1.trans ih
      · rcases u with ⟨i, a⟩
        rcases v with ⟨j, b⟩
        dsimp at hne
        rw [SimpleGraph.subst_adj_mk_of_ne hne] at hadj
        simp at hadj

private theorem unique_bot_connected_compose {n₁ n₂ : ℕ}
    {F₁ : Fin n₁ → Graph} {F₂ : Fin n₂ → Graph}
    (h1 : ∀ i, (F₁ i).graph.Connected) (h2 : ∀ j, (F₂ j).graph.Connected)
    (e : GraphIso (skeletonCompose (⊥ : SimpleGraph (Fin n₁)) F₁)
      (skeletonCompose (⊥ : SimpleGraph (Fin n₂)) F₂)) :
    ∃ σ : Fin n₁ ≃ Fin n₂, ∀ i : Fin n₁, GraphEquiv (F₁ i) (F₂ (σ i)) := by
  let L₁ := SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin n₁))
    (fun i ↦ (F₁ i).toLabeledGraph)
  let L₂ := SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin n₂))
    (fun j ↦ (F₂ j).toLabeledGraph)
  let eFull : L₁.Iso L₂ :=
    SimpleGraph.LabeledGraph.Iso.trans
      (SimpleGraph.FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin n₁)) F₁).symm
      (SimpleGraph.LabeledGraph.Iso.trans e
        (SimpleGraph.FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin n₂)) F₂))
  have hconst₁ : ∀ (i : Fin n₁) (u v : Fin (F₁ i).card),
      (eFull ⟨i, u⟩).1 = (eFull ⟨i, v⟩).1 := by
    intro i u v
    obtain ⟨p⟩ := (h1 i) u v
    let emb : (F₁ i).graph ↪g L₁.graph :=
      SimpleGraph.Embedding.substFiber (⊥ : SimpleGraph (Fin n₁)) (fun k ↦ (F₁ k).graph) i
    let p' : ((⊥ : SimpleGraph (Fin n₂)).subst (fun k ↦ (F₂ k).graph)).Walk
        (eFull ⟨i, u⟩) (eFull ⟨i, v⟩) :=
      (p.map emb.toHom).map eFull.toSimpleGraphIso.toHom
    exact walk_subst_bot_fst_eq p'
  have hconst₂ : ∀ (j : Fin n₂) (u v : Fin (F₂ j).card),
      (eFull.symm ⟨j, u⟩).1 = (eFull.symm ⟨j, v⟩).1 := by
    intro j u v
    obtain ⟨p⟩ := (h2 j) u v
    let emb : (F₂ j).graph ↪g L₂.graph :=
      SimpleGraph.Embedding.substFiber (⊥ : SimpleGraph (Fin n₂)) (fun k ↦ (F₂ k).graph) j
    let p' : ((⊥ : SimpleGraph (Fin n₁)).subst (fun k ↦ (F₁ k).graph)).Walk
        (eFull.symm ⟨j, u⟩) (eFull.symm ⟨j, v⟩) :=
      (p.map emb.toHom).map eFull.symm.toSimpleGraphIso.toHom
    exact walk_subst_bot_fst_eq p'
  let f : Fin n₁ → Fin n₂ := fun i ↦ (eFull ⟨i, (h1 i).nonempty.some⟩).1
  let g : Fin n₂ → Fin n₁ := fun j ↦ (eFull.symm ⟨j, (h2 j).nonempty.some⟩).1
  have hfa : ∀ (i : Fin n₁) (u : Fin (F₁ i).card), (eFull ⟨i, u⟩).1 = f i :=
    fun i u ↦ hconst₁ i u (h1 i).nonempty.some
  have hga : ∀ (j : Fin n₂) (v : Fin (F₂ j).card), (eFull.symm ⟨j, v⟩).1 = g j :=
    fun j v ↦ hconst₂ j v (h2 j).nonempty.some
  let σ : Fin n₁ ≃ Fin n₂ :=
    { toFun := f
      invFun := g
      left_inv := fun i ↦ by
        let u := (h1 i).nonempty.some
        have hEq : eFull.symm (eFull ⟨i, u⟩) = ⟨i, u⟩ := eFull.symm_apply_apply ⟨i, u⟩
        have h1' := hga (f i) ((hfa i u) ▸ (eFull ⟨i, u⟩).2)
        have hmk := sigma_cast_mk_eq (eFull ⟨i, u⟩) (hfa i u)
        rw [hmk, hEq] at h1'
        exact h1'.symm
      right_inv := fun j ↦ by
        let v := (h2 j).nonempty.some
        have hEq : eFull (eFull.symm ⟨j, v⟩) = ⟨j, v⟩ := eFull.apply_symm_apply ⟨j, v⟩
        have h1' := hfa (g j) ((hga j v) ▸ (eFull.symm ⟨j, v⟩).2)
        have hmk := sigma_cast_mk_eq (eFull.symm ⟨j, v⟩) (hga j v)
        rw [hmk, hEq] at h1'
        exact h1'.symm }
  refine ⟨σ, fun i ↦ ⟨SimpleGraph.LabeledGraph.Iso.ofEquiv
    { toFun := fun u ↦ ((hfa i u) ▸ (eFull ⟨i, u⟩).2 : Fin (F₂ (f i)).card)
      invFun := fun v ↦
        ((hga (f i) v).trans (σ.left_inv i)) ▸ (eFull.symm ⟨f i, v⟩).2
      left_inv := fun u ↦ by
        have hmk := sigma_cast_mk_eq (eFull ⟨i, u⟩) (hfa i u)
        have h1' : eFull.symm ⟨f i, (hfa i u) ▸ (eFull ⟨i, u⟩).2⟩ = ⟨i, u⟩ := by
          rw [hmk]; exact eFull.symm_apply_apply ⟨i, u⟩
        have h2' := sigma_cast_mk_eq (eFull.symm ⟨f i, (hfa i u) ▸ (eFull ⟨i, u⟩).2⟩)
          ((hga (f i) _).trans (σ.left_inv i))
        have h3' : (⟨i, ((hga (f i) _).trans (σ.left_inv i)) ▸
            (eFull.symm ⟨f i, (hfa i u) ▸ (eFull ⟨i, u⟩).2⟩).2⟩ :
            (k : Fin n₁) × Fin (F₁ k).card) = ⟨i, u⟩ := h2'.trans h1'
        exact eq_of_heq (Sigma.mk.inj_iff.mp h3').2
      right_inv := fun v ↦ by
        have hmk := sigma_cast_mk_eq (eFull.symm ⟨f i, v⟩) ((hga (f i) v).trans (σ.left_inv i))
        have h1' : eFull ⟨i, ((hga (f i) v).trans (σ.left_inv i)) ▸ (eFull.symm ⟨f i, v⟩).2⟩ =
            ⟨f i, v⟩ := by
          rw [hmk]; exact eFull.apply_symm_apply ⟨f i, v⟩
        have h2' := sigma_cast_mk_eq
          (eFull ⟨i, ((hga (f i) v).trans (σ.left_inv i)) ▸ (eFull.symm ⟨f i, v⟩).2⟩)
          (hfa i _)
        have h3' : (⟨f i, (hfa i _) ▸
            (eFull ⟨i, ((hga (f i) v).trans (σ.left_inv i)) ▸ (eFull.symm ⟨f i, v⟩).2⟩).2⟩ :
            (k : Fin n₂) × Fin (F₂ k).card) = ⟨f i, v⟩ := h2'.trans h1'
        exact eq_of_heq (Sigma.mk.inj_iff.mp h3').2 }
    (fun {u v} ↦ by
      have hadj := eFull.map_adj_iff (u := ⟨i, u⟩) (v := ⟨i, v⟩)
      have h1' := sigma_cast_mk_eq (eFull ⟨i, u⟩) (hfa i u)
      have h2' := sigma_cast_mk_eq (eFull ⟨i, v⟩) (hfa i v)
      change L₂.graph.Adj (eFull ⟨i, u⟩) (eFull ⟨i, v⟩) ↔ L₁.graph.Adj ⟨i, u⟩ ⟨i, v⟩ at hadj
      rw [← h1', ← h2', SimpleGraph.LabeledGraph.compose_adj_mk_same,
        SimpleGraph.LabeledGraph.compose_adj_mk_same] at hadj
      exact hadj)
    (fun u ↦ by
      have hml := eFull.map_label ⟨i, u⟩
      have h1' := sigma_cast_mk_eq (eFull ⟨i, u⟩) (hfa i u)
      change L₂.label (eFull ⟨i, u⟩) = L₁.label ⟨i, u⟩ at hml
      rw [← h1', SimpleGraph.LabeledGraph.compose_label_mk,
        SimpleGraph.LabeledGraph.compose_label_mk] at hml
      exact hml)⟩⟩

private theorem unique_top_compl_connected_compose {n₁ n₂ : ℕ}
    {F₁ : Fin n₁ → Graph} {F₂ : Fin n₂ → Graph}
    (h1 : ∀ i, (F₁ i).graphᶜ.Connected) (h2 : ∀ j, (F₂ j).graphᶜ.Connected)
    (e : GraphIso (skeletonCompose (⊤ : SimpleGraph (Fin n₁)) F₁)
      (skeletonCompose (⊤ : SimpleGraph (Fin n₂)) F₂)) :
    ∃ σ : Fin n₁ ≃ Fin n₂, ∀ i : Fin n₁, GraphEquiv (F₁ i) (F₂ (σ i)) := by
  let d1 : GraphIso (skeletonCompose (⊥ : SimpleGraph (Fin n₁)) (fun i ↦ dualGraph (F₁ i)))
      (dualGraph (skeletonCompose (⊤ : SimpleGraph (Fin n₁)) F₁)) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [← compl_top])).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.dualCompose atomDual _ F₁).symm
  let d2 : GraphIso (dualGraph (skeletonCompose (⊤ : SimpleGraph (Fin n₂)) F₂))
      (skeletonCompose (⊥ : SimpleGraph (Fin n₂)) (fun j ↦ dualGraph (F₂ j))) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.dualCompose atomDual _ F₂).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [compl_top]))
  obtain ⟨σ, hσ⟩ := unique_bot_connected_compose h1 h2
    (d1.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.dual atomDual e).trans d2))
  refine ⟨σ, fun i ↦ ?_⟩
  rcases hσ i with ⟨ei⟩
  have ed := SimpleGraph.FinVertexLabeledGraph.Iso.dual atomDual ei
  rw [SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive,
    SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive] at ed
  exact ⟨ed⟩

private theorem not_compose_bot_iso_top {n₁ n₂ : ℕ} {F₁ : Fin n₁ → Graph} {F₂ : Fin n₂ → Graph}
    (hn₁ : 2 ≤ n₁) (hF₁ : ∀ i, 0 < (F₁ i).card) (hn₂ : 2 ≤ n₂) (hF₂ : ∀ j, 0 < (F₂ j).card)
    (e : GraphIso (skeletonCompose (⊥ : SimpleGraph (Fin n₁)) F₁)
      (skeletonCompose (⊤ : SimpleGraph (Fin n₂)) F₂)) : False := by
  have hnc : ¬ (skeletonCompose (⊥ : SimpleGraph (Fin n₁)) F₁).graph.Connected := by
    rw [SimpleGraph.FinVertexLabeledGraph.connected_compose_iff hn₁ _ F₁ hF₁]
    intro hc
    obtain ⟨p⟩ := hc ⟨0, by omega⟩ ⟨1, by omega⟩
    cases p with
    | @cons _ _ _ hadj _ => simp at hadj
  have hc : (skeletonCompose (⊤ : SimpleGraph (Fin n₂)) F₂).graph.Connected := by
    rw [SimpleGraph.FinVertexLabeledGraph.connected_compose_iff hn₂ _ F₂ hF₂]
    have : Nonempty (Fin n₂) := ⟨⟨0, by omega⟩⟩
    exact ⟨fun u v ↦ by
      rcases eq_or_ne u v with rfl | hne
      · exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable hne⟩
  exact hnc (e.toSimpleGraphIso.connected_iff.mpr hc)

private theorem not_compose_bot_iso_prime {n₁ n₂ : ℕ} {F₁ : Fin n₁ → Graph}
    {P : SimpleGraph (Fin n₂)} {F₂ : Fin n₂ → Graph}
    (hn₁ : 2 ≤ n₁) (hF₁ : ∀ i, 0 < (F₁ i).card) (hn₂ : 4 ≤ n₂) (hP : P.IsPrimeGraph)
    (hF₂ : ∀ j, 0 < (F₂ j).card)
    (e : GraphIso (skeletonCompose (⊥ : SimpleGraph (Fin n₁)) F₁)
      (skeletonCompose P F₂)) : False := by
  have hnc : ¬ (skeletonCompose (⊥ : SimpleGraph (Fin n₁)) F₁).graph.Connected := by
    rw [SimpleGraph.FinVertexLabeledGraph.connected_compose_iff hn₁ _ F₁ hF₁]
    intro hc
    obtain ⟨p⟩ := hc ⟨0, by omega⟩ ⟨1, by omega⟩
    cases p with
    | @cons _ _ _ hadj _ => simp at hadj
  have hc : (skeletonCompose P F₂).graph.Connected := by
    rw [SimpleGraph.FinVertexLabeledGraph.connected_compose_iff (by omega) P F₂ hF₂]
    exact hP.connected_of_three_le (by simp; omega)
  exact hnc (e.toSimpleGraphIso.connected_iff.mpr hc)

private theorem not_compose_top_iso_prime {n₁ n₂ : ℕ} {F₁ : Fin n₁ → Graph}
    {P : SimpleGraph (Fin n₂)} {F₂ : Fin n₂ → Graph}
    (hn₁ : 2 ≤ n₁) (hF₁ : ∀ i, 0 < (F₁ i).card) (hn₂ : 4 ≤ n₂) (hP : P.IsPrimeGraph)
    (hF₂ : ∀ j, 0 < (F₂ j).card)
    (e : GraphIso (skeletonCompose (⊤ : SimpleGraph (Fin n₁)) F₁)
      (skeletonCompose P F₂)) : False := by
  have hnc : ¬ (skeletonCompose (⊤ : SimpleGraph (Fin n₁)) F₁).graphᶜ.Connected := by
    rw [SimpleGraph.FinVertexLabeledGraph.connected_compl_compose_iff hn₁ _ F₁ hF₁, compl_top]
    intro hc
    obtain ⟨p⟩ := hc ⟨0, by omega⟩ ⟨1, by omega⟩
    cases p with
    | @cons _ _ _ hadj _ => simp at hadj
  have hc : (skeletonCompose P F₂).graphᶜ.Connected := by
    rw [SimpleGraph.FinVertexLabeledGraph.connected_compl_compose_iff (by omega) P F₂ hF₂]
    exact hP.connected_compl_of_three_le (by simp; omega)
  exact hnc (e.toSimpleGraphIso.compl.connected_iff.mpr hc)

/-- Root contribution `{n}` of a prime skeleton `Q` on `n ≥ 4` vertices that is not a
subconnector of `G`. -/
public noncomputable def badRoot (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n)) : Multiset ℕ := by
  classical
  exact if 4 ≤ n ∧ Q.IsPrimeGraph ∧ ¬ IsSubconnector Q G then ({n} : Multiset ℕ) else 0

public theorem badRoot_eq_zero_of_not {G : Graph} {n : ℕ} {Q : SimpleGraph (Fin n)}
    (h : ¬ (4 ≤ n ∧ Q.IsPrimeGraph ∧ ¬ IsSubconnector Q G)) : badRoot G Q = 0 := by
  classical
  change (if 4 ≤ n ∧ Q.IsPrimeGraph ∧ ¬ IsSubconnector Q G then ({n} : Multiset ℕ) else 0) = 0
  exact ite_eq_right_iff.mpr fun hc ↦ (h hc).elim

public theorem badRoot_eq_singleton {G : Graph} {n : ℕ} {Q : SimpleGraph (Fin n)}
    (h4 : 4 ≤ n) (hP : Q.IsPrimeGraph) (hns : ¬ IsSubconnector Q G) :
    badRoot G Q = {n} := by
  classical
  change (if 4 ≤ n ∧ Q.IsPrimeGraph ∧ ¬ IsSubconnector Q G then ({n} : Multiset ℕ) else 0) = {n}
  split_ifs with hc
  · rfl
  · exact (hc ⟨h4, hP, hns⟩).elim

/-- Multiset of vertex counts of prime connectors (of size `≥ 4`) of `H` that are not
subconnectors of `G`, defined by strong recursion on `H.card` via Gallai decomposition. -/
public noncomputable def badMultiset (G : Graph) : Graph → Multiset ℕ :=
  WellFounded.fix (InvImage.wf Graph.card Nat.lt_wfRel.wf) fun H rec ↦
    if h2 : 2 ≤ H.card then
      let hex := SimpleGraph.FinVertexLabeledGraph.exists_firstStage_nary_decomp (G := H) h2
      let n := Classical.choose hex
      let Q := Classical.choose (Classical.choose_spec hex)
      let F := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      badRoot G Q + ∑ i : Fin n, rec (F i) (hspec.2.1 i).2
    else
      0

private theorem badMultiset_eq_of_card_lt_two (G H : Graph) (h : H.card < 2) :
    badMultiset G H = 0 := by
  rw [badMultiset, WellFounded.fix_eq]
  simp [Nat.not_le.mpr h]

private theorem badMultiset_unfold_ge_two (G H : Graph) (h2 : 2 ≤ H.card) :
    ∃ (n : ℕ) (Q : SimpleGraph (Fin n)) (F : Fin n → Graph),
      2 ≤ n ∧ (∀ i : Fin n, 0 < (F i).card ∧ (F i).card < H.card) ∧
      Nonempty (H.Iso (skeletonCompose Q F)) ∧
      ((Q = ⊥ ∧ ∀ i : Fin n, (F i).graph.Connected) ∨
       (Q = ⊤ ∧ ∀ i : Fin n, (F i).graphᶜ.Connected) ∨
       (Q.IsPrimeGraph ∧ 4 ≤ n)) ∧
      badMultiset G H = badRoot G Q + ∑ i : Fin n, badMultiset G (F i) := by
  let hex := SimpleGraph.FinVertexLabeledGraph.exists_firstStage_nary_decomp (G := H) h2
  let n := Classical.choose hex
  let Q := Classical.choose (Classical.choose_spec hex)
  let F := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  refine ⟨n, Q, F, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, ?_⟩
  conv_lhs => rw [badMultiset, WellFounded.fix_eq]
  simp only [h2, ↓reduceDIte]
  rfl

private theorem isSubconnector_iff_of_graphIso {n₁ n₂ : ℕ} {Q₁ : SimpleGraph (Fin n₁)}
    {Q₂ : SimpleGraph (Fin n₂)} (e : Q₁ ≃g Q₂) (G : Graph) :
    IsSubconnector Q₁ G ↔ IsSubconnector Q₂ G := by
  have hn : n₁ = n₂ := by simpa using Fintype.card_congr e.toEquiv
  subst hn
  constructor
  · rintro ⟨h2, hp, m, P, hP, ⟨f⟩⟩
    exact ⟨h2, e.isPrimeGraph_iff.mp hp, m, P, hP, ⟨f.comp e.symm.toEmbedding⟩⟩
  · rintro ⟨h2, hp, m, P, hP, ⟨f⟩⟩
    exact ⟨h2, e.isPrimeGraph_iff.mpr hp, m, P, hP, ⟨f.comp e.toEmbedding⟩⟩

/-- `badMultiset G` is invariant under labeled graph isomorphism. -/
public theorem badMultiset_iso (G : Graph) {H₁ H₂ : Graph} (h : GraphEquiv H₁ H₂) :
    badMultiset G H₁ = badMultiset G H₂ := by
  suffices hall : ∀ k : ℕ, ∀ H₁ H₂ : Graph, H₁.card = k → GraphEquiv H₁ H₂ →
      badMultiset G H₁ = badMultiset G H₂ from hall H₁.card H₁ H₂ rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H₁ H₂ hk ⟨e⟩
    have hc₂ : H₂.card = k := e.card_eq.symm.trans hk
    by_cases h2 : 2 ≤ k
    · obtain ⟨n₁, Q₁, F₁, hn₁, hF₁, ⟨e₁⟩, hcase₁, heq₁⟩ :=
        badMultiset_unfold_ge_two G H₁ (hk ▸ h2)
      obtain ⟨n₂, Q₂, F₂, hn₂, hF₂, ⟨e₂⟩, hcase₂, heq₂⟩ :=
        badMultiset_unfold_ge_two G H₂ (hc₂ ▸ h2)
      rw [heq₁, heq₂]
      let eComp : (skeletonCompose Q₁ F₁).Iso (skeletonCompose Q₂ F₂) :=
        e₁.symm.trans (e.trans e₂)
      rcases hcase₁ with ⟨rfl, hc₁⟩ | ⟨rfl, hc₁⟩ | ⟨hP₁, h4₁⟩ <;>
        rcases hcase₂ with ⟨rfl, hc₂'⟩ | ⟨rfl, hc₂'⟩ | ⟨hP₂, h4₂⟩
      · obtain ⟨σ, hσ⟩ := unique_bot_connected_compose hc₁ hc₂' eComp
        rw [badRoot_eq_zero_of_not (fun h ↦ not_isPrimeGraph_bot_of_four_le h.1 h.2.1),
          badRoot_eq_zero_of_not (fun h ↦ not_isPrimeGraph_bot_of_four_le h.1 h.2.1),
          zero_add, zero_add]
        exact Fintype.sum_equiv σ _ _ fun i ↦ ih (F₁ i).card (hk ▸ (hF₁ i).2) (F₁ i) (F₂ (σ i))
          rfl (hσ i)
      · exact False.elim (not_compose_bot_iso_top hn₁ (fun i ↦ (hF₁ i).1) hn₂
          (fun j ↦ (hF₂ j).1) eComp)
      · exact False.elim (not_compose_bot_iso_prime hn₁ (fun i ↦ (hF₁ i).1) h4₂ hP₂
          (fun j ↦ (hF₂ j).1) eComp)
      · exact False.elim (not_compose_bot_iso_top hn₂ (fun j ↦ (hF₂ j).1) hn₁
          (fun i ↦ (hF₁ i).1) eComp.symm)
      · obtain ⟨σ, hσ⟩ := unique_top_compl_connected_compose hc₁ hc₂' eComp
        rw [badRoot_eq_zero_of_not (fun h ↦ not_isPrimeGraph_top_of_four_le h.1 h.2.1),
          badRoot_eq_zero_of_not (fun h ↦ not_isPrimeGraph_top_of_four_le h.1 h.2.1),
          zero_add, zero_add]
        exact Fintype.sum_equiv σ _ _ fun i ↦ ih (F₁ i).card (hk ▸ (hF₁ i).2) (F₁ i) (F₂ (σ i))
          rfl (hσ i)
      · exact False.elim (not_compose_top_iso_prime hn₁ (fun i ↦ (hF₁ i).1) h4₂ hP₂
          (fun j ↦ (hF₂ j).1) eComp)
      · exact False.elim (not_compose_bot_iso_prime hn₂ (fun j ↦ (hF₂ j).1) h4₁ hP₁
          (fun i ↦ (hF₁ i).1) eComp.symm)
      · exact False.elim (not_compose_top_iso_prime hn₂ (fun j ↦ (hF₂ j).1) h4₁ hP₁
          (fun i ↦ (hF₁ i).1) eComp.symm)
      · obtain ⟨_, huniq⟩ := gallai_prime_uniqueness (by omega) hP₁ (fun i ↦ (hF₁ i).1) e₁
          (by omega) hP₂ (fun j ↦ (hF₂ j).1) (e.trans e₂)
        obtain ⟨σ, hσ⟩ := huniq h4₁
        have hneq : n₁ = n₂ := by simpa using Fintype.card_congr σ.toEquiv
        have hsub : IsSubconnector Q₁ G ↔ IsSubconnector Q₂ G := isSubconnector_iff_of_graphIso σ G
        have hsum : ∑ i : Fin n₁, badMultiset G (F₁ i) = ∑ j : Fin n₂, badMultiset G (F₂ j) :=
          Fintype.sum_equiv σ.toEquiv _ _ fun i ↦ ih (F₁ i).card (hk ▸ (hF₁ i).2)
            (F₁ i) (F₂ (σ i)) rfl (hσ i)
        rw [hsum]
        congr 1
        by_cases hs : IsSubconnector Q₁ G
        · rw [badRoot_eq_zero_of_not (fun h ↦ h.2.2 hs),
            badRoot_eq_zero_of_not (fun h ↦ h.2.2 (hsub.mp hs))]
        · rw [badRoot_eq_singleton h4₁ hP₁ hs,
            badRoot_eq_singleton h4₂ hP₂ (fun h' ↦ hs (hsub.mpr h')), hneq]
    · rw [badMultiset_eq_of_card_lt_two G H₁ (by omega),
        badMultiset_eq_of_card_lt_two G H₂ (by omega)]

private theorem badMultiset_compose_bot_connected (G : Graph) {n : ℕ} (F : Fin n → Graph)
    (hF : ∀ i, (F i).graph.Connected) :
    badMultiset G (skeletonCompose (⊥ : SimpleGraph (Fin n)) F) =
      ∑ i : Fin n, badMultiset G (F i) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hc : (skeletonCompose (⊥ : SimpleGraph (Fin 0)) F).card = 0 := by
      change (SimpleGraph.FinVertexLabeledGraph.compose (⊥ : SimpleGraph (Fin 0)) F).card = 0
      rw [SimpleGraph.FinVertexLabeledGraph.compose_card]
      simp
    rw [badMultiset_eq_of_card_lt_two G _ (by omega)]
    simp
  · by_cases hn1 : n = 1
    · subst hn1
      rw [Fin.sum_univ_one]
      exact badMultiset_iso G ⟨SimpleGraph.FinVertexLabeledGraph.composeOneIso _ F⟩
    · have hn2 : 2 ≤ n := by omega
      have hFpos : ∀ i : Fin n, 0 < (F i).card := fun i ↦
        Fin.pos_iff_nonempty.mpr (hF i).nonempty
      have hcard2 : 2 ≤ (skeletonCompose (⊥ : SimpleGraph (Fin n)) F).card := by
        have hsum : n ≤ ∑ i : Fin n, (F i).card := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Nat.succ_le_of_lt (hFpos i)
        change 2 ≤ ∑ i : Fin n, (F i).card
        omega
      obtain ⟨m, Q, F', hm2, hF', ⟨e⟩, hcase, heq⟩ :=
        badMultiset_unfold_ge_two G (skeletonCompose (⊥ : SimpleGraph (Fin n)) F) hcard2
      rw [heq]
      rcases hcase with ⟨rfl, hc'⟩ | ⟨rfl, _⟩ | ⟨hP', h4'⟩
      · obtain ⟨σ, hσ⟩ := unique_bot_connected_compose hF hc' e
        rw [badRoot_eq_zero_of_not (fun h ↦ not_isPrimeGraph_bot_of_four_le h.1 h.2.1), zero_add]
        exact (Fintype.sum_equiv σ _ _ fun i ↦ badMultiset_iso G (hσ i)).symm
      · exact False.elim (not_compose_bot_iso_top hn2 hFpos hm2 (fun j ↦ (hF' j).1) e)
      · exact False.elim (not_compose_bot_iso_prime hn2 hFpos h4' hP' (fun j ↦ (hF' j).1) e)

private theorem badMultiset_compose_top_compl_connected (G : Graph) {n : ℕ} (F : Fin n → Graph)
    (hF : ∀ i, (F i).graphᶜ.Connected) :
    badMultiset G (skeletonCompose (⊤ : SimpleGraph (Fin n)) F) =
      ∑ i : Fin n, badMultiset G (F i) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hc : (skeletonCompose (⊤ : SimpleGraph (Fin 0)) F).card = 0 := by
      change (SimpleGraph.FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin 0)) F).card = 0
      rw [SimpleGraph.FinVertexLabeledGraph.compose_card]
      simp
    rw [badMultiset_eq_of_card_lt_two G _ (by omega)]
    simp
  · by_cases hn1 : n = 1
    · subst hn1
      rw [Fin.sum_univ_one]
      exact badMultiset_iso G ⟨SimpleGraph.FinVertexLabeledGraph.composeOneIso _ F⟩
    · have hn2 : 2 ≤ n := by omega
      have hFpos : ∀ i : Fin n, 0 < (F i).card := fun i ↦
        Fin.pos_iff_nonempty.mpr (hF i).nonempty
      have hcard2 : 2 ≤ (skeletonCompose (⊤ : SimpleGraph (Fin n)) F).card := by
        have hsum : n ≤ ∑ i : Fin n, (F i).card := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Nat.succ_le_of_lt (hFpos i)
        change 2 ≤ ∑ i : Fin n, (F i).card
        omega
      obtain ⟨m, Q, F', hm2, hF', ⟨e⟩, hcase, heq⟩ :=
        badMultiset_unfold_ge_two G (skeletonCompose (⊤ : SimpleGraph (Fin n)) F) hcard2
      rw [heq]
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, hc'⟩ | ⟨hP', h4'⟩
      · exact False.elim (not_compose_bot_iso_top hm2 (fun j ↦ (hF' j).1) hn2 hFpos e.symm)
      · obtain ⟨σ, hσ⟩ := unique_top_compl_connected_compose hF hc' e
        rw [badRoot_eq_zero_of_not (fun h ↦ not_isPrimeGraph_top_of_four_le h.1 h.2.1), zero_add]
        exact (Fintype.sum_equiv σ _ _ fun i ↦ badMultiset_iso G (hσ i)).symm
      · exact False.elim (not_compose_top_iso_prime hn2 hFpos h4' hP' (fun j ↦ (hF' j).1) e)

private theorem exists_connected_components_decomp (X : Graph) (hX : 0 < X.card) :
    ∃ (m : ℕ) (F : Fin m → Graph),
      (∀ i, (F i).graph.Connected) ∧
      GraphEquiv X (skeletonCompose (⊥ : SimpleGraph (Fin m)) F) := by
  by_cases hc : X.graph.Connected
  · exact ⟨1, fun _ ↦ X, fun _ ↦ hc,
      ⟨(SimpleGraph.FinVertexLabeledGraph.composeOneIso (⊥ : SimpleGraph (Fin 1))
        (fun _ ↦ X)).symm⟩⟩
  · have h2 : 2 ≤ X.card := by
      by_contra hlt
      have h1 : X.card = 1 := by omega
      have hne : Nonempty (Fin X.card) := Fin.pos_iff_nonempty.mp hX
      exact hc ⟨fun u v ↦ by
        have heq : u = v := Fin.ext (by
          have hu : u.1 < 1 := h1 ▸ u.isLt
          have hv : v.1 < 1 := h1 ▸ v.isLt
          omega)
        subst heq; exact SimpleGraph.Reachable.refl u⟩
    obtain ⟨m, Q, F, hm2, hF, ⟨e⟩, hcase⟩ :=
      SimpleGraph.FinVertexLabeledGraph.exists_firstStage_nary_decomp (G := X) h2
    rcases hcase with ⟨rfl, hFc⟩ | ⟨rfl, _⟩ | ⟨hP, h4⟩
    · exact ⟨m, F, hFc, ⟨e⟩⟩
    · exfalso
      apply hc
      rw [e.toSimpleGraphIso.connected_iff,
        SimpleGraph.FinVertexLabeledGraph.connected_compose_iff hm2 _ F (fun i ↦ (hF i).1)]
      have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      exact ⟨fun u v ↦ by
        rcases eq_or_ne u v with rfl | hne
        · exact SimpleGraph.Reachable.refl u
        · exact SimpleGraph.Adj.reachable hne⟩
    · exfalso
      apply hc
      rw [e.toSimpleGraphIso.connected_iff,
        SimpleGraph.FinVertexLabeledGraph.connected_compose_iff (by omega) Q F (fun i ↦ (hF i).1)]
      exact hP.connected_of_three_le (by simp; omega)

private theorem exists_compl_connected_components_decomp (X : Graph) (hX : 0 < X.card) :
    ∃ (m : ℕ) (F : Fin m → Graph),
      (∀ i, (F i).graphᶜ.Connected) ∧
      GraphEquiv X (skeletonCompose (⊤ : SimpleGraph (Fin m)) F) := by
  have hXd : 0 < (dualGraph X).card := hX
  obtain ⟨m, F, hFc, ⟨e⟩⟩ := exists_connected_components_decomp (dualGraph X) hXd
  refine ⟨m, fun i ↦ dualGraph (F i), fun i ↦ ?_, ?_⟩
  · change (F i).graphᶜᶜ.Connected
    rw [compl_compl]
    exact hFc i
  · have ed := SimpleGraph.FinVertexLabeledGraph.Iso.dual atomDual e
    have ed' := ed.trans (SimpleGraph.FinVertexLabeledGraph.Iso.dualCompose atomDual _ F)
    rw [SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive, compl_bot] at ed'
    exact ⟨ed'⟩

private def parComposeBotIso {m₁ m₂ : ℕ} (F₁ : Fin m₁ → Graph) (F₂ : Fin m₂ → Graph) :
    GraphIso (parGraph (skeletonCompose (⊥ : SimpleGraph (Fin m₁)) F₁)
        (skeletonCompose (⊥ : SimpleGraph (Fin m₂)) F₂))
      (skeletonCompose (⊥ : SimpleGraph (Fin (m₁ + m₂)))
        (fun k ↦ match finSumFinEquiv.symm k with | .inl i => F₁ i | .inr j => F₂ j)) := by
  let F : Fin (m₁ + m₂) → Graph :=
    fun k ↦ match finSumFinEquiv.symm k with | .inl i => F₁ i | .inr j => F₂ j
  let e1 := SimpleGraph.FinVertexLabeledGraph.parIso
    (skeletonCompose (⊥ : SimpleGraph (Fin m₁)) F₁)
    (skeletonCompose (⊥ : SimpleGraph (Fin m₂)) F₂)
  let eC1 := SimpleGraph.FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin m₁)) F₁
  let eC2 := SimpleGraph.FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin m₂)) F₂
  let eOut := SimpleGraph.FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin (m₁ + m₂))) F
  let toF : (((i : Fin m₁) × Fin (F₁ i).card) ⊕ ((j : Fin m₂) × Fin (F₂ j).card)) →
      ((k : Fin (m₁ + m₂)) × Fin (F k).card) := fun
    | .inl ⟨i, u⟩ => ⟨finSumFinEquiv (.inl i),
        Fin.cast (congrArg Graph.card (by simp [F])) u⟩
    | .inr ⟨j, v⟩ => ⟨finSumFinEquiv (.inr j),
        Fin.cast (congrArg Graph.card (by simp [F])) v⟩
  let invF : ((k : Fin (m₁ + m₂)) × Fin (F k).card) →
      (((i : Fin m₁) × Fin (F₁ i).card) ⊕ ((j : Fin m₂) × Fin (F₂ j).card)) :=
    fun ⟨k, w⟩ ↦ match h : finSumFinEquiv.symm k with
      | .inl i => .inl ⟨i, Fin.cast (congrArg Graph.card (by simp [F, h])) w⟩
      | .inr j => .inr ⟨j, Fin.cast (congrArg Graph.card (by simp [F, h])) w⟩
  let eqv : (((i : Fin m₁) × Fin (F₁ i).card) ⊕ ((j : Fin m₂) × Fin (F₂ j).card)) ≃
      ((k : Fin (m₁ + m₂)) × Fin (F k).card) :=
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ by
        rcases x with ⟨i, u⟩ | ⟨j, v⟩
        · dsimp only [toF, invF]
          split
          · rename_i i' h
            rw [Equiv.symm_apply_apply] at h
            cases Sum.inl.inj h
            exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
          · rename_i j h
            rw [Equiv.symm_apply_apply] at h
            cases h
        · dsimp only [toF, invF]
          split
          · rename_i i h
            rw [Equiv.symm_apply_apply] at h
            cases h
          · rename_i j' h
            rw [Equiv.symm_apply_apply] at h
            cases Sum.inr.inj h
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))
      right_inv := fun ⟨k, w⟩ ↦ by
        dsimp only [invF]
        split
        · rename_i i h
          have hk : finSumFinEquiv (.inl i) = k := ((Equiv.symm_apply_eq finSumFinEquiv).mp h).symm
          dsimp only [toF]
          refine Sigma.ext hk ?_
          subst hk
          exact heq_of_eq (Fin.ext rfl)
        · rename_i j h
          have hk : finSumFinEquiv (.inr j) = k := ((Equiv.symm_apply_eq finSumFinEquiv).mp h).symm
          dsimp only [toF]
          refine Sigma.ext hk ?_
          subst hk
          exact heq_of_eq (Fin.ext rfl) }
  have eMid : ((SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₁))
        (fun i ↦ (F₁ i).toLabeledGraph)).par
      (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₂))
        (fun j ↦ (F₂ j).toLabeledGraph))).Iso
      (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin (m₁ + m₂)))
        (fun k ↦ (F k).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with ⟨i₁, u₁⟩ | ⟨j₁, v₁⟩ <;> rcases y with ⟨i₂, u₂⟩ | ⟨j₂, v₂⟩
        · rcases eq_or_ne i₁ i₂ with rfl | hne
          · change (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin (m₁ + m₂)))
              (fun k ↦ (F k).toLabeledGraph)).graph.Adj
              ⟨finSumFinEquiv (.inl i₁), _⟩ ⟨finSumFinEquiv (.inl i₁), _⟩ ↔
              (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₁))
              (fun i ↦ (F₁ i).toLabeledGraph)).graph.Adj ⟨i₁, u₁⟩ ⟨i₁, u₂⟩
            rw [SimpleGraph.LabeledGraph.compose_adj_mk_same,
              SimpleGraph.LabeledGraph.compose_adj_mk_same]
            have hEq : F (finSumFinEquiv (.inl i₁)) = F₁ i₁ := by simp [F]
            have hcast : ∀ {A B : Graph} (h : A = B) (a b : Fin A.card),
                B.graph.Adj (Fin.cast (congrArg Graph.card h) a)
                  (Fin.cast (congrArg Graph.card h) b) ↔ A.graph.Adj a b := by
              rintro A _ rfl a b; rfl
            exact hcast hEq.symm u₁ u₂
          · have hne' : finSumFinEquiv (.inl i₁ : Fin m₁ ⊕ Fin m₂) ≠ finSumFinEquiv (.inl i₂) :=
              fun h ↦ hne (Sum.inl.inj (finSumFinEquiv.injective h))
            change (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin (m₁ + m₂)))
              (fun k ↦ (F k).toLabeledGraph)).graph.Adj
              ⟨finSumFinEquiv (.inl i₁), _⟩ ⟨finSumFinEquiv (.inl i₂), _⟩ ↔
              (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₁))
              (fun i ↦ (F₁ i).toLabeledGraph)).graph.Adj ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
            rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne',
              SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]
            simp
        · have hne' : finSumFinEquiv (.inl i₁ : Fin m₁ ⊕ Fin m₂) ≠ finSumFinEquiv (.inr j₂) :=
            fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)
          rw [SimpleGraph.LabeledGraph.par_graph]
          have hfalse : ¬ ((SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₁))
              (fun i ↦ (F₁ i).toLabeledGraph)).graph ⊕g
              (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₂))
              (fun j ↦ (F₂ j).toLabeledGraph)).graph).Adj (.inl ⟨i₁, u₁⟩) (.inr ⟨j₂, v₂⟩) := by
            simp
          refine iff_of_false ?_ hfalse
          change ¬ (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin (m₁ + m₂)))
            (fun k ↦ (F k).toLabeledGraph)).graph.Adj
            ⟨finSumFinEquiv (.inl i₁), _⟩ ⟨finSumFinEquiv (.inr j₂), _⟩
          rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne']
          simp
        · have hne' : finSumFinEquiv (.inr j₁ : Fin m₁ ⊕ Fin m₂) ≠ finSumFinEquiv (.inl i₂) :=
            fun h ↦ Sum.inr_ne_inl (finSumFinEquiv.injective h)
          rw [SimpleGraph.LabeledGraph.par_graph]
          have hfalse : ¬ ((SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₁))
              (fun i ↦ (F₁ i).toLabeledGraph)).graph ⊕g
              (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₂))
              (fun j ↦ (F₂ j).toLabeledGraph)).graph).Adj (.inr ⟨j₁, v₁⟩) (.inl ⟨i₂, u₂⟩) := by
            simp
          refine iff_of_false ?_ hfalse
          change ¬ (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin (m₁ + m₂)))
            (fun k ↦ (F k).toLabeledGraph)).graph.Adj
            ⟨finSumFinEquiv (.inr j₁), _⟩ ⟨finSumFinEquiv (.inl i₂), _⟩
          rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne']
          simp
        · rcases eq_or_ne j₁ j₂ with rfl | hne
          · change (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin (m₁ + m₂)))
              (fun k ↦ (F k).toLabeledGraph)).graph.Adj
              ⟨finSumFinEquiv (.inr j₁), _⟩ ⟨finSumFinEquiv (.inr j₁), _⟩ ↔
              (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₂))
              (fun j ↦ (F₂ j).toLabeledGraph)).graph.Adj ⟨j₁, v₁⟩ ⟨j₁, v₂⟩
            rw [SimpleGraph.LabeledGraph.compose_adj_mk_same,
              SimpleGraph.LabeledGraph.compose_adj_mk_same]
            have hEq : F (finSumFinEquiv (.inr j₁)) = F₂ j₁ := by simp [F]
            have hcast : ∀ {A B : Graph} (h : A = B) (a b : Fin A.card),
                B.graph.Adj (Fin.cast (congrArg Graph.card h) a)
                  (Fin.cast (congrArg Graph.card h) b) ↔ A.graph.Adj a b := by
              rintro A _ rfl a b; rfl
            exact hcast hEq.symm v₁ v₂
          · have hne' : finSumFinEquiv (.inr j₁ : Fin m₁ ⊕ Fin m₂) ≠ finSumFinEquiv (.inr j₂) :=
              fun h ↦ hne (Sum.inr.inj (finSumFinEquiv.injective h))
            change (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin (m₁ + m₂)))
              (fun k ↦ (F k).toLabeledGraph)).graph.Adj
              ⟨finSumFinEquiv (.inr j₁), _⟩ ⟨finSumFinEquiv (.inr j₂), _⟩ ↔
              (SimpleGraph.LabeledGraph.compose (⊥ : SimpleGraph (Fin m₂))
              (fun j ↦ (F₂ j).toLabeledGraph)).graph.Adj ⟨j₁, v₁⟩ ⟨j₂, v₂⟩
            rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne',
              SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]
            simp)
      (fun x ↦ by
        have hcast : ∀ {A B : Graph} (h : A = B) (a : Fin A.card),
            B.label (Fin.cast (congrArg Graph.card h) a) = A.label a := by
          rintro A _ rfl a; rfl
        rcases x with ⟨i, u⟩ | ⟨j, v⟩
        · simp only [eqv, toF, Equiv.coe_fn_mk, SimpleGraph.LabeledGraph.compose_label_mk,
            SimpleGraph.LabeledGraph.par_label_inl]
          exact hcast (by simp [F] : F₁ i = F (finSumFinEquiv (.inl i))) u
        · simp only [eqv, toF, Equiv.coe_fn_mk, SimpleGraph.LabeledGraph.compose_label_mk,
            SimpleGraph.LabeledGraph.par_label_inr]
          exact hcast (by simp [F] : F₂ j = F (finSumFinEquiv (.inr j))) v)
  exact e1.trans ((SimpleGraph.LabeledGraph.Iso.parCongr eC1 eC2).trans (eMid.trans eOut.symm))

/-- `badMultiset G` is additive under parallel composition `⅋`. -/
public theorem badMultiset_par (G A B : Graph) :
    badMultiset G (parGraph A B) = badMultiset G A + badMultiset G B := by
  by_cases hA : A.card = 0
  · have eA := isoEmptyOfCardZero hA
    have eAB : GraphIso (parGraph A B) B :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eA
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl B)).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar B)
    rw [badMultiset_iso G ⟨eAB⟩, badMultiset_eq_of_card_lt_two G A (by omega), zero_add]
  · by_cases hB : B.card = 0
    · have eB := isoEmptyOfCardZero hB
      have eAB : GraphIso (parGraph A B) A :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) eB).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty A)
      rw [badMultiset_iso G ⟨eAB⟩, badMultiset_eq_of_card_lt_two G B (by omega), add_zero]
    · obtain ⟨m₁, F₁, hc₁, ⟨e₁⟩⟩ := exists_connected_components_decomp A (Nat.pos_of_ne_zero hA)
      obtain ⟨m₂, F₂, hc₂, ⟨e₂⟩⟩ := exists_connected_components_decomp B (Nat.pos_of_ne_zero hB)
      let F : Fin (m₁ + m₂) → Graph :=
        fun k ↦ match finSumFinEquiv.symm k with | .inl i => F₁ i | .inr j => F₂ j
      have hcF : ∀ k : Fin (m₁ + m₂), (F k).graph.Connected := fun k ↦ by
        dsimp only [F]
        generalize finSumFinEquiv.symm k = s
        rcases s with i | j
        · exact hc₁ i
        · exact hc₂ j
      have eAB : GraphIso (parGraph A B) (skeletonCompose (⊥ : SimpleGraph (Fin (m₁ + m₂))) F) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr e₁ e₂).trans (parComposeBotIso F₁ F₂)
      rw [badMultiset_iso G ⟨eAB⟩, badMultiset_compose_bot_connected G F hcF,
        badMultiset_iso G ⟨e₁⟩, badMultiset_compose_bot_connected G F₁ hc₁,
        badMultiset_iso G ⟨e₂⟩, badMultiset_compose_bot_connected G F₂ hc₂]
      rw [← Fintype.sum_equiv finSumFinEquiv (fun s ↦ match s with
          | .inl i => badMultiset G (F₁ i)
          | .inr j => badMultiset G (F₂ j)) (fun k ↦ badMultiset G (F k))]
      · exact Fintype.sum_sum_type _
      · intro s
        rcases s with i | j <;> simp [F]

/-- `badMultiset G` is additive under tensor composition `⊗`. -/
public theorem badMultiset_tens (G A B : Graph) :
    badMultiset G (tensGraph A B) = badMultiset G A + badMultiset G B := by
  by_cases hA : A.card = 0
  · have eA := isoEmptyOfCardZero hA
    have eAB : GraphIso (tensGraph A B) B :=
      (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr eA
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl B)).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.emptyTens B)
    rw [badMultiset_iso G ⟨eAB⟩, badMultiset_eq_of_card_lt_two G A (by omega), zero_add]
  · by_cases hB : B.card = 0
    · have eB := isoEmptyOfCardZero hB
      have eAB : GraphIso (tensGraph A B) A :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) eB).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty A)
      rw [badMultiset_iso G ⟨eAB⟩, badMultiset_eq_of_card_lt_two G B (by omega), add_zero]
    · obtain ⟨m₁, F₁, hc₁, ⟨e₁⟩⟩ :=
        exists_compl_connected_components_decomp A (Nat.pos_of_ne_zero hA)
      obtain ⟨m₂, F₂, hc₂, ⟨e₂⟩⟩ :=
        exists_compl_connected_components_decomp B (Nat.pos_of_ne_zero hB)
      let F : Fin (m₁ + m₂) → Graph :=
        fun k ↦ match finSumFinEquiv.symm k with | .inl i => F₁ i | .inr j => F₂ j
      have hcF : ∀ k : Fin (m₁ + m₂), (F k).graphᶜ.Connected := fun k ↦ by
        have hsum : ∀ s : Fin m₁ ⊕ Fin m₂,
            (match s with | .inl i => F₁ i | .inr j => F₂ j).graphᶜ.Connected := fun
          | .inl i => hc₁ i
          | .inr j => hc₂ j
        exact hsum (finSumFinEquiv.symm k)
      let ePar := parComposeBotIso (fun i ↦ dualGraph (F₁ i)) (fun j ↦ dualGraph (F₂ j))
      let eDual := SimpleGraph.FinVertexLabeledGraph.Iso.dual atomDual ePar
      have hL : dualGraph (parGraph (skeletonCompose (⊥ : SimpleGraph (Fin m₁))
            (fun i ↦ dualGraph (F₁ i)))
          (skeletonCompose (⊥ : SimpleGraph (Fin m₂)) (fun j ↦ dualGraph (F₂ j)))) =
          tensGraph (skeletonCompose (⊤ : SimpleGraph (Fin m₁)) F₁)
            (skeletonCompose (⊤ : SimpleGraph (Fin m₂)) F₂) := by
        change SimpleGraph.FinVertexLabeledGraph.dual atomDual
            (SimpleGraph.FinVertexLabeledGraph.par
              (SimpleGraph.FinVertexLabeledGraph.compose (⊥ : SimpleGraph (Fin m₁))
                (fun i ↦ dualGraph (F₁ i)))
              (SimpleGraph.FinVertexLabeledGraph.compose (⊥ : SimpleGraph (Fin m₂))
                (fun j ↦ dualGraph (F₂ j)))) = _
        rw [SimpleGraph.FinVertexLabeledGraph.dual_par,
          SimpleGraph.FinVertexLabeledGraph.dual_compose,
          SimpleGraph.FinVertexLabeledGraph.dual_compose, compl_bot, compl_bot]
        congr 1
        · congr 1; funext i
          exact SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive (F₁ i)
        · congr 1; funext j
          exact SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive (F₂ j)
      have hR : dualGraph (skeletonCompose (⊥ : SimpleGraph (Fin (m₁ + m₂)))
            (fun k ↦ match finSumFinEquiv.symm k with
              | .inl i => dualGraph (F₁ i)
              | .inr j => dualGraph (F₂ j))) =
          skeletonCompose (⊤ : SimpleGraph (Fin (m₁ + m₂))) F := by
        change SimpleGraph.FinVertexLabeledGraph.dual atomDual
            (SimpleGraph.FinVertexLabeledGraph.compose (⊥ : SimpleGraph (Fin (m₁ + m₂))) _) = _
        rw [SimpleGraph.FinVertexLabeledGraph.dual_compose, compl_bot]
        congr 1
        funext k
        dsimp only [F]
        generalize finSumFinEquiv.symm k = s
        rcases s with i | j <;>
          exact SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive _
      let eTens : GraphIso (tensGraph (skeletonCompose (⊤ : SimpleGraph (Fin m₁)) F₁)
          (skeletonCompose (⊤ : SimpleGraph (Fin m₂)) F₂))
          (skeletonCompose (⊤ : SimpleGraph (Fin (m₁ + m₂))) F) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hL.symm).trans
          (eDual.trans (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hR))
      have eAB : GraphIso (tensGraph A B) (skeletonCompose (⊤ : SimpleGraph (Fin (m₁ + m₂))) F) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr e₁ e₂).trans eTens
      rw [badMultiset_iso G ⟨eAB⟩, badMultiset_compose_top_compl_connected G F hcF,
        badMultiset_iso G ⟨e₁⟩, badMultiset_compose_top_compl_connected G F₁ hc₁,
        badMultiset_iso G ⟨e₂⟩, badMultiset_compose_top_compl_connected G F₂ hc₂]
      rw [← Fintype.sum_equiv finSumFinEquiv (fun s ↦ match s with
          | .inl i => badMultiset G (F₁ i)
          | .inr j => badMultiset G (F₂ j)) (fun k ↦ badMultiset G (F k))]
      · exact Fintype.sum_sum_type _
      · intro s
        rcases s with i | j <;> simp [F]

/-- `badMultiset G` decomposes cleanly on any prime composition `P[F₁, …, Fₙ]` (`4 ≤ n`,
nonempty fibers). -/
public theorem badMultiset_prime (G : Graph) {n : ℕ} (P : SimpleGraph (Fin n)) (F : Fin n → Graph)
    (hn : 4 ≤ n) (hP : P.IsPrimeGraph) (hF : ∀ i, 0 < (F i).card) :
    badMultiset G (skeletonCompose P F) =
      badRoot G P + ∑ i : Fin n, badMultiset G (F i) := by
  have hcard2 : 2 ≤ (skeletonCompose P F).card := by
    have hsum : n ≤ ∑ i : Fin n, (F i).card := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Nat.succ_le_of_lt (hF i)
    change 2 ≤ ∑ i : Fin n, (F i).card
    omega
  obtain ⟨m, Q, F', hm2, hF', ⟨e⟩, hcase, heq⟩ :=
    badMultiset_unfold_ge_two G (skeletonCompose P F) hcard2
  rw [heq]
  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hQ, h4'⟩
  · exact False.elim (not_compose_bot_iso_prime hm2 (fun j ↦ (hF' j).1) hn hP hF e.symm)
  · exact False.elim (not_compose_top_iso_prime hm2 (fun j ↦ (hF' j).1) hn hP hF e.symm)
  · obtain ⟨_, huniq⟩ := gallai_prime_uniqueness (by omega) hP hF
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) (by omega) hQ (fun j ↦ (hF' j).1) e
    obtain ⟨σ, hσ⟩ := huniq hn
    have hnm : n = m := by simpa using Fintype.card_congr σ.toEquiv
    have hsub : IsSubconnector P G ↔ IsSubconnector Q G := isSubconnector_iff_of_graphIso σ G
    have hsum : ∑ i : Fin n, badMultiset G (F i) = ∑ j : Fin m, badMultiset G (F' j) :=
      Fintype.sum_equiv σ.toEquiv _ _ fun i ↦ badMultiset_iso G (hσ i)
    rw [hsum]
    congr 1
    by_cases hs : IsSubconnector P G
    · rw [badRoot_eq_zero_of_not (fun h ↦ h.2.2 (hsub.mp hs)),
        badRoot_eq_zero_of_not (fun h ↦ h.2.2 hs)]
    · rw [badRoot_eq_singleton h4' hQ (fun h' ↦ hs (hsub.mpr h')),
        badRoot_eq_singleton hn hP hs, hnm]

/-- Every element of `badMultiset G H` is at least `4`. -/
public theorem badMultiset_mem_ge_four (G H : Graph) :
    ∀ m ∈ badMultiset G H, 4 ≤ m := by
  suffices hall : ∀ k : ℕ, ∀ H : Graph, H.card = k → ∀ m ∈ badMultiset G H, 4 ≤ m from
    hall H.card H rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hk m hm
    by_cases h2 : 2 ≤ H.card
    · obtain ⟨n, Q, F, _, hF, _, _, heq⟩ := badMultiset_unfold_ge_two G H h2
      rw [heq, Multiset.mem_add] at hm
      rcases hm with hroot | hchild
      · by_cases hcond : 4 ≤ n ∧ Q.IsPrimeGraph ∧ ¬ IsSubconnector Q G
        · rw [badRoot_eq_singleton hcond.1 hcond.2.1 hcond.2.2, Multiset.mem_singleton] at hroot
          rw [hroot]
          exact hcond.1
        · rw [badRoot_eq_zero_of_not hcond] at hroot
          simp at hroot
      · rw [Multiset.mem_sum] at hchild
        rcases hchild with ⟨i, _, hmi⟩
        exact ih (F i).card (hk ▸ (hF i).2) (F i) rfl m hmi
    · rw [badMultiset_eq_of_card_lt_two G H (by omega)] at hm
      simp at hm

/-- `badMultiset G H = 0` iff every prime connector of `H` of size `≥ 4` is a subconnector
of `G`. -/
public theorem badMultiset_eq_zero_iff (G H : Graph) :
    badMultiset G H = 0 ↔
      ∀ (n : ℕ) (P : SimpleGraph (Fin n)), 4 ≤ n → IsConnector P H → IsSubconnector P G := by
  suffices hall : ∀ k : ℕ, ∀ H : Graph, H.card = k →
      (badMultiset G H = 0 ↔
        ∀ (n : ℕ) (P : SimpleGraph (Fin n)), 4 ≤ n → IsConnector P H → IsSubconnector P G) from
    hall H.card H rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hk
    by_cases h2 : 2 ≤ H.card
    · obtain ⟨m, Q, F, _, hF, ⟨e⟩, hcase, heq⟩ := badMultiset_unfold_ge_two G H h2
      constructor
      · intro hzero n P hn hPH
        have hEmb : Nonempty (P ↪g H.graph) := hPH.nonempty_embedding
        have hPprime : P.IsPrimeGraph := hPH.isPrime.2.1
        rw [isSubconnector_iff_embedding (by omega) hPprime]
        let f' : P ↪g Q.subst (fun i ↦ (F i).graph) :=
          ((SimpleGraph.FinVertexLabeledGraph.composeIso Q F).toSimpleGraphIso.toEmbedding.comp
            e.toSimpleGraphIso.toEmbedding).comp hEmb.some
        rcases prime_embedding_cases_subst hPprime f' with ⟨i, hEi⟩ | hfQ
        · have hsubi : IsSubconnector P (F i) :=
            (isSubconnector_iff_embedding (by omega) hPprime (F i)).mpr hEi
          rcases hsubi with ⟨_, _, r, R, hRi, ⟨fPR⟩⟩
          have hr4 : 4 ≤ r := by
            have hle := Fintype.card_le_of_injective fPR fPR.injective
            simp only [Fintype.card_fin] at hle
            omega
          have hzeroi : badMultiset G (F i) = 0 := by
            rw [heq, add_eq_zero] at hzero
            exact Finset.sum_eq_zero_iff.mp hzero.2 i (Finset.mem_univ i)
          have hRG : IsSubconnector R G :=
            (ih (F i).card (hk ▸ (hF i).2) (F i) rfl).mp hzeroi r R hr4 hRi
          have hRGemb := (isSubconnector_iff_embedding (by omega) hRG.2.1 G).mp hRG
          exact ⟨hRGemb.some.comp fPR⟩
        · obtain ⟨fQ⟩ := hfQ
          rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hQprime, hm4⟩
          · have hconn := hPprime.connected_of_three_le (by simp; omega)
            obtain ⟨p⟩ := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
            cases p with
            | @cons _ w _ hadj _ =>
                have hadj' := fQ.map_rel_iff.mpr hadj
                simp at hadj'
          · have hconn := hPprime.connected_compl_of_three_le (by simp; omega)
            obtain ⟨p⟩ := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
            cases p with
            | @cons _ w _ hadj _ =>
                have hne : (⟨0, by omega⟩ : Fin n) ≠ w := hadj.ne
                have hno : ¬ P.Adj ⟨0, by omega⟩ w := hadj.2
                have hadj' : (⊤ : SimpleGraph (Fin m)).Adj (fQ ⟨0, by omega⟩) (fQ w) :=
                  fQ.injective.ne hne
                exact (hno (fQ.map_rel_iff.mp hadj')).elim
          · rw [heq, add_eq_zero] at hzero
            have hroot0 := hzero.1
            have hQG : IsSubconnector Q G := by
              by_contra hnot
              rw [badRoot_eq_singleton hm4 hQprime hnot] at hroot0
              exact Multiset.singleton_ne_zero m hroot0
            have hQGemb := (isSubconnector_iff_embedding (by omega) hQprime G).mp hQG
            exact ⟨hQGemb.some.comp fQ⟩
      · intro hallP
        rw [heq]
        have hchild0 : ∀ i : Fin m, badMultiset G (F i) = 0 := by
          intro i
          rw [ih (F i).card (hk ▸ (hF i).2) (F i) rfl]
          intro n P hn hPi
          have hsub : IsSubconnector P (F i) :=
            ⟨by omega, hPi.isPrime.2.1, n, P, hPi, ⟨SimpleGraph.Embedding.refl⟩⟩
          have hsubH : IsSubconnector P H :=
            hsub.of_embedding
              (e.toSimpleGraphIso.symm.toEmbedding.comp (composeFiberEmbedding Q F i))
          rcases hsubH with ⟨_, _, r, R, hRH, ⟨fPR⟩⟩
          have hr4 : 4 ≤ r := by
            have hle := Fintype.card_le_of_injective fPR fPR.injective
            simp only [Fintype.card_fin] at hle
            omega
          have hRG := hallP r R hr4 hRH
          rw [isSubconnector_iff_embedding (by omega) hPi.isPrime.2.1]
          exact ⟨((isSubconnector_iff_embedding (by omega) hRG.2.1 G).mp hRG).some.comp fPR⟩
        have hsum0 : ∑ i : Fin m, badMultiset G (F i) = 0 := Finset.sum_eq_zero fun i _ ↦ hchild0 i
        rw [hsum0, add_zero]
        by_cases hcond : 4 ≤ m ∧ Q.IsPrimeGraph ∧ ¬ IsSubconnector Q G
        · exfalso
          have hQH : IsConnector Q H :=
            IsConnector.prime_root hcond.1 hcond.2.1 (fun i ↦ (hF i).1) ⟨e⟩ ⟨SimpleGraph.Iso.refl⟩
          exact hcond.2.2 (hallP m Q hcond.1 hQH)
        · exact badRoot_eq_zero_of_not hcond
    · rw [badMultiset_eq_of_card_lt_two G H (by omega)]
      simp only [true_iff]
      intro n P hn hPH
      obtain ⟨f⟩ := hPH.nonempty_embedding
      have hle := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hle
      have hlt2 : H.card < 2 := by omega
      have hge4 : 4 ≤ H.card := le_trans hn hle
      omega

end

end Papers.arxiv_2012_01102
