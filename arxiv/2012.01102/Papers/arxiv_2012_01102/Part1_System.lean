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

public import Papers.arxiv_2012_01102.Prelims

/-!
# Proof-System Properties, General Rule Derivation, Context Plugging, and Sequentialization

Faithful formalization of the core Sections 4–5 and Appendix A proof-system properties of
Acclavio, Horne, and Straßburger (2022), *An Analytic Propositional Proof System on Graphs*:
deep admissibility, De Morgan dualities (`obs:deMorgan`), derivability of switch (`lem:switch`),
duality of derivable rules (`lem:dual`), transitivity via deep admissibility (`lem:trans`),
general composition rules (`lem:g`), general identity rules (`cor:identity`),
tensor-to-composition (`cor:multitensTOany`), nested provable contexts (`lem:context`), and
sequentialization of open-deduction derivations (`rem:DIseq`). Size bounds (`obs:size`),
`cor:tensor`, `cor:prime`, and concrete Section 1/4 examples appear in `Part1_Size`,
`Part1_Inversion`, and `Part1_Examples`. All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### Reusable graph isomorphism helpers -/

private theorem fin_cast_adj_iff {G H : Graph} (h : G = H) (u v : Fin G.card) :
    H.graph.Adj (Fin.cast (congrArg Graph.card h) u) (Fin.cast (congrArg Graph.card h) v) ↔
      G.graph.Adj u v := by
  subst h; rfl

private theorem fin_cast_label_eq {G H : Graph} (h : G = H) (u : Fin G.card) :
    H.label (Fin.cast (congrArg Graph.card h) u) = G.label u := by
  subst h; rfl

private theorem sigma_mk_fin_cast {α : Type*} {f : α → ℕ} {a b : α} (h : a = b) (x : Fin (f b)) :
    (⟨a, Fin.cast (by rw [h]) x⟩ : (i : α) × Fin (f i)) = ⟨b, x⟩ := by
  subst h; rfl

/-- Any graph with zero vertices is isomorphic to the empty graph `unitGraph`. -/
@[expose] public def isoEmptyOfCardZero {G : Graph} (hG : G.card = 0) :
    GraphIso G unitGraph :=
  SimpleGraph.LabeledGraph.Iso.ofEquiv
    (finCongr (show G.card = unitGraph.card from hG))
    (fun {u _} ↦ Fin.elim0 (finCongr hG u))
    (fun u ↦ Fin.elim0 (finCongr hG u))

/-- Associativity of nested context plugging: plugging `C₂[A]_{R₂}` into `C₁[·]_{R₁}` is
isomorphic to plugging `A` into `(C₁[C₂]_{R₁})[·]_{R₁₂}`. -/
@[expose] public def plugAssocIso (C₁ C₂ : Graph) (R₁ : Set (Fin C₁.card))
    (R₂ : Set (Fin C₂.card)) (A : Graph) :
    GraphIso (contextPlug C₁ R₁ (contextPlug C₂ R₂ A))
      (contextPlug (contextPlug C₁ R₁ C₂)
        {v | match finSumFinEquiv.symm v with | .inl x => x ∈ R₁ | .inr y => y ∈ R₂} A) := by
  let R₁₂ : Set (Fin (contextPlug C₁ R₁ C₂).card) :=
    {v | match finSumFinEquiv.symm v with | .inl x => x ∈ R₁ | .inr y => y ∈ R₂}
  let e1 := SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug C₂ R₂ A)
  let e2 := SimpleGraph.FinVertexLabeledGraph.plugIso C₂ R₂ A
  let e3 := SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ C₂) R₁₂ A
  let e4 := SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ C₂
  let R' : Set (Fin C₁.card ⊕ Fin C₂.card) :=
    Set.ofPred (Sum.elim (fun x ↦ x ∈ R₁) (fun y ↦ y ∈ R₂))
  let eMid : (C₁.toLabeledGraph.plug R₁ (C₂.toLabeledGraph.plug R₂ A.toLabeledGraph)).Iso
      ((C₁.toLabeledGraph.plug R₁ C₂.toLabeledGraph).plug R' A.toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv (Equiv.sumAssoc _ _ _).symm
      (fun {x y} ↦ by
        rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
          simp [R', SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr])
      (fun x ↦ by
        rcases x with x | (x | x) <;> simp [SimpleGraph.LabeledGraph.plug_label_inl,
          SimpleGraph.LabeledGraph.plug_label_inr])
  have hR : ∀ v : Fin C₁.card ⊕ Fin C₂.card, v ∈ R' ↔ e4.symm v ∈ R₁₂ := by
    intro v
    change (Sum.elim (fun x ↦ x ∈ R₁) (fun y ↦ y ∈ R₂) v) ↔
      (match finSumFinEquiv.symm (e4.symm v) with | .inl x => x ∈ R₁ | .inr y => y ∈ R₂)
    rw [SimpleGraph.FinVertexLabeledGraph.plugIso_symm_apply, Equiv.symm_apply_apply]
    cases v <;> rfl
  let eStep1 := SimpleGraph.LabeledGraph.Iso.plugCongr
    (SimpleGraph.LabeledGraph.Iso.refl C₁.toLabeledGraph) e2 (R := R₁) (R' := R₁) (fun _ ↦ Iff.rfl)
  let eStep3 := SimpleGraph.LabeledGraph.Iso.plugCongr
    e4.symm (SimpleGraph.LabeledGraph.Iso.refl A.toLabeledGraph) hR
  exact e1.trans (eStep1.trans (eMid.trans (eStep3.trans e3.symm)))

/-- Updating a single fiber `i` of `skeletonCompose Q M` to `X` is isomorphic to plugging `X` into
the context `skeletonCompose Q (Function.update M i unitGraph)`. -/
@[expose] public def composeUpdateAsPlugIso {n : ℕ} (Q : SimpleGraph (Fin n)) (M : Fin n → Graph)
    (i : Fin n) (X : Graph) :
    GraphIso (skeletonCompose Q (Function.update M i X))
      (contextPlug (skeletonCompose Q (Function.update M i unitGraph))
        {v | Q.Adj (finSigmaFinEquiv.symm v).1 i} X) := by
  let M0 := Function.update M i unitGraph
  let MX := Function.update M i X
  let C := skeletonCompose Q M0
  let R : Set (Fin C.card) := {v | Q.Adj (finSigmaFinEquiv.symm v).1 i}
  let eMX := SimpleGraph.FinVertexLabeledGraph.composeIso Q MX
  let eC := SimpleGraph.FinVertexLabeledGraph.composeIso Q M0
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso C R X
  let f : ((j : Fin n) × Fin (MX j).card) → ((j : Fin n) × Fin (M0 j).card) ⊕ Fin X.card :=
    fun ⟨j, u⟩ ↦
      if h : j = i then
        Sum.inr (Fin.cast (congrArg Graph.card (by subst h; simp [MX])) u)
      else
        Sum.inl ⟨j, Fin.cast (congrArg Graph.card (by simp [MX, M0, h])) u⟩
  let g : ((j : Fin n) × Fin (M0 j).card) ⊕ Fin X.card → ((j : Fin n) × Fin (MX j).card) :=
    fun
    | Sum.inl ⟨j, u⟩ =>
      if h : j = i then
        False.elim (Fin.elim0 (Fin.cast (by subst h; simp [M0]) u))
      else
        ⟨j, Fin.cast (congrArg Graph.card (by simp [MX, M0, h])) u⟩
    | Sum.inr u => ⟨i, Fin.cast (congrArg Graph.card (by simp [MX])) u⟩
  let eqv : ((j : Fin n) × Fin (MX j).card) ≃ (((j : Fin n) × Fin (M0 j).card) ⊕ Fin X.card) :=
    { toFun := f
      invFun := g
      left_inv := fun ⟨j, u⟩ ↦ by
        by_cases h : j = i
        · subst h; simp [f, g]
        · simp [f, g, h]
      right_inv := fun x ↦ by
        rcases x with ⟨j, u⟩ | u
        · by_cases h : j = i
          · subst h; exact Fin.elim0 (Fin.cast (by simp [M0]) u)
          · simp [f, g, h]
        · simp [f, g] }
  let R' : Set ((j : Fin n) × Fin (M0 j).card) := {p | Q.Adj p.1 i}
  let eMid : (SimpleGraph.LabeledGraph.compose Q (fun j ↦ (MX j).toLabeledGraph)).Iso
      ((SimpleGraph.LabeledGraph.compose Q (fun j ↦ (M0 j).toLabeledGraph)).plug R'
        X.toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with ⟨j₁, u₁⟩
        rcases y with ⟨j₂, u₂⟩
        by_cases h1 : j₁ = i <;> by_cases h2 : j₂ = i
        · subst h1; subst h2
          simp only [eqv, Equiv.coe_fn_mk, f, dite_true,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.compose_adj_mk_same]
          exact fin_cast_adj_iff (by simp [MX] : MX j₂ = X) u₁ u₂
        · subst h1
          have hne : j₁ ≠ j₂ := fun he ↦ h2 he.symm
          simp only [eqv, Equiv.coe_fn_mk, f, dite_true, h2, dite_false,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl, Set.mem_ofPred_eq, R',
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne]
          exact Q.adj_comm j₂ j₁
        · subst h2
          simp only [eqv, Equiv.coe_fn_mk, f, h1, dite_false, dite_true,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr, Set.mem_ofPred_eq, R',
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne h1]
        · simp only [eqv, Equiv.coe_fn_mk, f, h1, h2, dite_false,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl]
          rcases eq_or_ne j₁ j₂ with rfl | hne
          · simp only [SimpleGraph.LabeledGraph.compose_adj_mk_same]
            exact fin_cast_adj_iff (by simp [MX, M0, h1] : MX j₁ = M0 j₁) u₁ u₂
          · simp only [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne])
      (fun ⟨j, u⟩ ↦ by
        by_cases h : j = i
        · subst h
          simp only [eqv, Equiv.coe_fn_mk, f, dite_true,
            SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.compose_label_mk]
          exact fin_cast_label_eq (by simp [MX] : MX j = X) u
        · simp only [eqv, Equiv.coe_fn_mk, f, h, dite_false,
            SimpleGraph.LabeledGraph.plug_label_inl, SimpleGraph.LabeledGraph.compose_label_mk]
          exact fin_cast_label_eq (by simp [MX, M0, h] : MX j = M0 j) u)
  have hR : ∀ p : (j : Fin n) × Fin (M0 j).card, p ∈ R' ↔ eC.symm p ∈ R := by
    intro p
    change Q.Adj p.1 i ↔ Q.Adj (finSigmaFinEquiv.symm (eC.symm p)).1 i
    rw [SimpleGraph.FinVertexLabeledGraph.composeIso_symm_apply, Equiv.symm_apply_apply]
  let eBack := SimpleGraph.LabeledGraph.Iso.plugCongr eC.symm
    (SimpleGraph.LabeledGraph.Iso.refl X.toLabeledGraph) hR
  exact eMX.trans (eMid.trans (eBack.trans ePlug.symm))

private def composeSingleIso (G : Graph) :
    GraphIso (skeletonCompose G.graph (fun i ↦ atomGraph (G.label i))) G := by
  let F : Fin G.card → Graph := fun i ↦ atomGraph (G.label i)
  let eC := SimpleGraph.FinVertexLabeledGraph.composeIso G.graph F
  let eqv : ((i : Fin G.card) × Fin (F i).card) ≃ Fin G.card :=
    { toFun := fun p ↦ p.1
      invFun := fun i ↦ ⟨i, (0 : Fin 1)⟩
      left_inv := fun ⟨i, u⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq ?_)
        change (0 : Fin 1) = u
        exact Subsingleton.elim _ _
      right_inv := fun _ ↦ rfl }
  let eMid : (SimpleGraph.LabeledGraph.compose G.graph (fun i ↦ (F i).toLabeledGraph)).Iso
      G.toLabeledGraph :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with ⟨i, u⟩
        rcases y with ⟨j, v⟩
        rcases eq_or_ne i j with rfl | hne
        · simp only [eqv, Equiv.coe_fn_mk, SimpleGraph.irrefl,
            SimpleGraph.LabeledGraph.compose_adj_mk_same, false_iff]
          intro h
          have hb : (F i).graph = ⊥ := SimpleGraph.FinVertexLabeledGraph.single_graph _
          exact (congrArg (fun g : SimpleGraph _ ↦ g.Adj u v) hb).mp h
        · simp only [eqv, Equiv.coe_fn_mk, SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne])
      (fun ⟨i, u⟩ ↦ by
        simp only [eqv, Equiv.coe_fn_mk, SimpleGraph.LabeledGraph.compose_label_mk]
        rfl)
  exact eC.trans eMid

private noncomputable def composeRemoveEmptyIso {m : ℕ} (Q : SimpleGraph (Fin (m + 1)))
    (F : Fin (m + 1) → Graph) (i : Fin (m + 1)) (hFi : (F i).card = 0) :
    GraphIso (skeletonCompose Q F)
      (skeletonCompose (Q.comap i.succAbove) (fun k ↦ F (i.succAbove k))) := by
  let Q' := Q.comap i.succAbove
  let F' := fun k ↦ F (i.succAbove k)
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let e2 := SimpleGraph.FinVertexLabeledGraph.composeIso Q' F'
  let g : ((k : Fin m) × Fin (F' k).card) → ((j : Fin (m + 1)) × Fin (F j).card) :=
    fun ⟨k, u⟩ ↦ ⟨i.succAbove k, u⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h
      rcases Sigma.mk.inj_iff.mp h with ⟨hk, hu⟩
      have hkeq : k₁ = k₂ := Fin.succAbove_right_injective hk
      subst hkeq
      exact Sigma.ext rfl hu
    · rintro ⟨j, u⟩
      by_cases hj : j = i
      · subst hj; exact Fin.elim0 (Fin.cast hFi u)
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨⟨k, u⟩, rfl⟩
  let eqv := Equiv.ofBijective g hg
  let eMid : (SimpleGraph.LabeledGraph.compose Q' (fun k ↦ (F' k).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose Q (fun j ↦ (F j).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with ⟨k₁, u₁⟩
        rcases y with ⟨k₂, u₂⟩
        change (SimpleGraph.LabeledGraph.compose Q (fun j ↦ (F j).toLabeledGraph)).graph.Adj
          ⟨i.succAbove k₁, u₁⟩ ⟨i.succAbove k₂, u₂⟩ ↔ _
        rcases eq_or_ne k₁ k₂ with rfl | hne
        · simp only [SimpleGraph.LabeledGraph.compose_adj_mk_same]; rfl
        · have hne' : i.succAbove k₁ ≠ i.succAbove k₂ :=
            fun h ↦ hne (Fin.succAbove_right_injective h)
          simp only [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne',
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hne, Q', SimpleGraph.comap_adj])
      (fun ⟨k, u⟩ ↦ by
        change (SimpleGraph.LabeledGraph.compose Q (fun j ↦ (F j).toLabeledGraph)).label
          ⟨i.succAbove k, u⟩ = _
        simp only [SimpleGraph.LabeledGraph.compose_label_mk]; rfl)
  exact e1.trans (eMid.symm.trans e2.symm)

private noncomputable def composeSubstIso {n k : ℕ} {Q : SimpleGraph (Fin n)}
    {P : SimpleGraph (Fin k)} {m : Fin k → ℕ} {H : ∀ j : Fin k, SimpleGraph (Fin (m j))}
    (e : Q ≃g P.subst H) (F : Fin n → Graph) :
    GraphIso (skeletonCompose Q F)
      (skeletonCompose P (fun j ↦ skeletonCompose (H j) (fun u ↦ F (e.symm ⟨j, u⟩)))) := by
  let G_inner (j : Fin k) : Graph := skeletonCompose (H j) (fun u ↦ F (e.symm ⟨j, u⟩))
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso Q F
  let e2 := SimpleGraph.FinVertexLabeledGraph.composeIso P G_inner
  let eIn (j : Fin k) := SimpleGraph.FinVertexLabeledGraph.composeIso (H j)
    (fun u ↦ F (e.symm ⟨j, u⟩))
  let g : ((j : Fin k) × Fin (G_inner j).card) → ((i : Fin n) × Fin (F i).card) :=
    fun ⟨j, y⟩ ↦ ⟨e.symm ⟨j, (eIn j y).1⟩, (eIn j y).2⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ h
      rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2⟩
      have hp := e.symm.injective h1
      rcases Sigma.mk.inj_iff.mp hp with ⟨rfl, hu⟩
      have hpair : eIn j₁ y₁ = eIn j₁ y₂ := Sigma.ext (eq_of_heq hu) h2
      exact Sigma.ext rfl (heq_of_eq ((eIn j₁).injective hpair))
    · rintro ⟨i, x⟩
      let j := (e i).1
      let u := (e i).2
      have hiu : e.symm ⟨j, u⟩ = i := e.symm_apply_apply i
      let y : Fin (G_inner j).card := (eIn j).symm ⟨u, Fin.cast (by rw [hiu]) x⟩
      refine ⟨⟨j, y⟩, ?_⟩
      have hy : eIn j y = ⟨u, Fin.cast (by rw [hiu]) x⟩ := (eIn j).apply_symm_apply _
      change (⟨e.symm ⟨j, (eIn j y).1⟩, (eIn j y).2⟩ : (i : Fin n) × Fin (F i).card) = ⟨i, x⟩
      rw [hy]
      exact sigma_mk_fin_cast (f := fun i ↦ (F i).card) hiu x
  let eqv := Equiv.ofBijective g hg
  let eMid : (SimpleGraph.LabeledGraph.compose P (fun j ↦ (G_inner j).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with ⟨j₁, y₁⟩
        rcases y with ⟨j₂, y₂⟩
        let p₁ := eIn j₁ y₁
        let p₂ := eIn j₂ y₂
        change (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)).graph.Adj
          ⟨e.symm ⟨j₁, p₁.1⟩, p₁.2⟩ ⟨e.symm ⟨j₂, p₂.1⟩, p₂.2⟩ ↔ _
        rcases eq_or_ne j₁ j₂ with rfl | hjne
        · simp only [SimpleGraph.LabeledGraph.compose_adj_mk_same]
          have hinner := (eIn j₁).map_adj_iff (u := y₁) (v := y₂)
          change (SimpleGraph.LabeledGraph.compose (H j₁)
            (fun u ↦ (F (e.symm ⟨j₁, u⟩)).toLabeledGraph)).graph.Adj p₁ p₂ ↔
            (G_inner j₁).graph.Adj y₁ y₂ at hinner
          rw [← hinner]
          rcases eq_or_ne p₁.1 p₂.1 with hp | hpne
          · rcases p₁ with ⟨u₁, v₁⟩
            rcases p₂ with ⟨u₂, v₂⟩
            dsimp only at hp ⊢
            subst hp
            simp only [SimpleGraph.LabeledGraph.compose_adj_mk_same]
          · have hene : e.symm ⟨j₁, p₁.1⟩ ≠ e.symm ⟨j₁, p₂.1⟩ := fun h ↦
              hpne (eq_of_heq (Sigma.mk.inj_iff.mp (e.symm.injective h)).2)
            rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hene,
              SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hpne]
            have hadj := e.symm.map_adj_iff (v := (⟨j₁, p₁.1⟩ : (j : Fin k) × Fin (m j)))
              (w := ⟨j₁, p₂.1⟩)
            rw [hadj, SimpleGraph.subst_adj_mk_same]
        · have hene : e.symm ⟨j₁, p₁.1⟩ ≠ e.symm ⟨j₂, p₂.1⟩ :=
            fun h ↦ hjne (congrArg Sigma.fst (e.symm.injective h))
          rw [SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hene,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hjne]
          have hadj := e.symm.map_adj_iff (v := (⟨j₁, p₁.1⟩ : (j : Fin k) × Fin (m j)))
            (w := ⟨j₂, p₂.1⟩)
          rw [hadj, SimpleGraph.subst_adj_mk_of_ne hjne])
      (fun ⟨j, y⟩ ↦ by
        change (SimpleGraph.LabeledGraph.compose Q (fun i ↦ (F i).toLabeledGraph)).label
          ⟨e.symm ⟨j, (eIn j y).1⟩, (eIn j y).2⟩ = (G_inner j).label y
        simp only [SimpleGraph.LabeledGraph.compose_label_mk]
        exact (eIn j).map_label y)
  exact e1.trans (eMid.symm.trans e2.symm)

private noncomputable def composeSumIso {n a b : ℕ} {Q : SimpleGraph (Fin n)}
    {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)} (e : Q ≃g (A ⊕g B)) (F : Fin n → Graph) :
    GraphIso (skeletonCompose Q F)
      (parGraph (skeletonCompose A (fun u ↦ F (e.symm (.inl u))))
        (skeletonCompose B (fun v ↦ F (e.symm (.inr v))))) := by
  let m : Fin 2 → ℕ := ![a, b]
  let H : ∀ j : Fin 2, SimpleGraph (Fin (m j)) := fun j ↦
    match j with
    | ⟨0, _⟩ => A
    | ⟨1, _⟩ => B
  let eSum : (A ⊕g B) ≃g ((⊥ : SimpleGraph (Fin 2)).subst H) :=
    { toFun := fun | .inl u => ⟨0, u⟩ | .inr v => ⟨1, v⟩
      invFun := fun | ⟨⟨0, _⟩, u⟩ => .inl u | ⟨⟨1, _⟩, v⟩ => .inr v
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨j, u⟩ ↦ by fin_cases j <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u | u <;> rcases y with v | v
        · erw [SimpleGraph.subst_adj_mk_same]; rfl
        · erw [SimpleGraph.subst_adj_mk_of_ne (by decide : (0 : Fin 2) ≠ 1)]; simp
        · erw [SimpleGraph.subst_adj_mk_of_ne (by decide : (1 : Fin 2) ≠ 0)]; simp
        · erw [SimpleGraph.subst_adj_mk_same]; rfl }
  let eSub := composeSubstIso (e.trans eSum) F
  let eBot := SimpleGraph.FinVertexLabeledGraph.composeBotTwoIso
    (fun j ↦ skeletonCompose (H j) (fun u ↦ F ((e.trans eSum).symm ⟨j, u⟩)))
  exact eSub.trans eBot

private noncomputable def composeJoinIso {n a b : ℕ} {Q : SimpleGraph (Fin n)}
    {A : SimpleGraph (Fin a)} {B : SimpleGraph (Fin b)} (e : Q ≃g (A.join B))
    (F : Fin n → Graph) :
    GraphIso (skeletonCompose Q F)
      (tensGraph (skeletonCompose A (fun u ↦ F (e.symm (.inl u))))
        (skeletonCompose B (fun v ↦ F (e.symm (.inr v))))) := by
  let m : Fin 2 → ℕ := ![a, b]
  let H : ∀ j : Fin 2, SimpleGraph (Fin (m j)) := fun j ↦
    match j with
    | ⟨0, _⟩ => A
    | ⟨1, _⟩ => B
  let eJoin : (A.join B) ≃g ((⊤ : SimpleGraph (Fin 2)).subst H) :=
    { toFun := fun | .inl u => ⟨0, u⟩ | .inr v => ⟨1, v⟩
      invFun := fun | ⟨⟨0, _⟩, u⟩ => .inl u | ⟨⟨1, _⟩, v⟩ => .inr v
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨j, u⟩ ↦ by fin_cases j <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with u | u <;> rcases y with v | v
        · erw [SimpleGraph.subst_adj_mk_same]; simp [SimpleGraph.join_adj_inl]; rfl
        · erw [SimpleGraph.subst_adj_mk_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          simp [SimpleGraph.join_adj_inl_inr]
        · erw [SimpleGraph.subst_adj_mk_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          simp [SimpleGraph.join_adj_inr_inl]
        · erw [SimpleGraph.subst_adj_mk_same]; simp [SimpleGraph.join_adj_inr]; rfl }
  let eSub := composeSubstIso (e.trans eJoin) F
  let eTop := SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso
    (fun j ↦ skeletonCompose (H j) (fun u ↦ F ((e.trans eJoin).symm ⟨j, u⟩)))
  exact eSub.trans eTop

/-! ### 1. Deep Admissibility -/

/-- Deep admissibility of a rule `r` in system `S`: applying `r` inside any context `C[·]_R`
preserves provability in `S` (Remark `rem:context` / `eq:rule-context`). -/
@[expose] public def IsDeepAdmissible (S : System) (r : Rule) : Prop :=
  ∀ (C : Graph) (R : Set (Fin C.card)) (G H : Graph),
    r G H → Proves S (contextPlug C R G) → Proves S (contextPlug C R H)

public theorem IsDeepAdmissible_def (S : System) (r : Rule) :
    IsDeepAdmissible S r =
      (∀ (C : Graph) (R : Set (Fin C.card)) (G H : Graph),
        r G H → Proves S (contextPlug C R G) → Proves S (contextPlug C R H)) := rfl

@[simp] public theorem isDeepAdmissible_iff (S : System) (r : Rule) :
    IsDeepAdmissible S r ↔
      ∀ (C : Graph) (R : Set (Fin C.card)) (G H : Graph),
        r G H → Proves S (contextPlug C R G) → Proves S (contextPlug C R H) := Iff.rfl

/-- Deep admissibility implies top-level admissibility (`IsAdmissible`). -/
public theorem IsDeepAdmissible.to_isAdmissible {S : System} {r : Rule}
    (h : IsDeepAdmissible S r) : IsAdmissible S r := by
  intro G H hr hG
  have h1 : Proves S (contextPlug unitGraph ∅ G) :=
    OpenProves.of_iso
      ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph G).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar G)).symm hG
  have h2 : Proves S (contextPlug unitGraph ∅ H) := h unitGraph ∅ G H hr h1
  exact OpenProves.of_iso
    ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph H).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar H)) h2

/-- Every derivable rule is deeply admissible. -/
public theorem IsDeepAdmissible.of_derivable {S : System} {r : Rule}
    (h : IsDerivable S r) : IsDeepAdmissible S r := by
  intro C R G H hr hCG
  exact OpenDerives.trans hCG (OpenDerives.plug C R (h G H hr))

/-- Every rule belonging to `S` is deeply admissible in `S`. -/
public theorem IsDeepAdmissible.of_mem {S : System} {r : Rule}
    (hr : r ∈ S) : IsDeepAdmissible S r :=
  IsDeepAdmissible.of_derivable (RuleDerivable.of_mem hr)

/-! ### 2. Observation `obs:deMorgan` -/

/-- Observation `obs:deMorgan`(1): formula negation matches graph duality `⟦ϕ̄⟧ = ⟦ϕ⟧̄`. -/
public theorem obs_deMorgan_formula (φ : Formula) :
    φ.neg.toGraph = dualGraph φ.toGraph :=
  LinearLogic.CographFormula.toGraph_neg atomDual φ

/-- Observation `obs:deMorgan`(2): De Morgan duality for graph composition
`P[M₁, …, Mₙ]̄ ≃ P̄[M̄₁, …, M̄ₙ]`. -/
public theorem obs_deMorgan_compose {n : ℕ} (P : SimpleGraph (Fin n)) (M : Fin n → Graph) :
    GraphEquiv (dualGraph (skeletonCompose P M))
      (skeletonCompose Pᶜ (fun i ↦ dualGraph (M i))) :=
  ⟨SimpleGraph.FinVertexLabeledGraph.Iso.dualCompose atomDual P M⟩

/-- Observation `obs:deMorgan`(3): the dual of a graph is prime iff the graph itself is prime. -/
public theorem obs_deMorgan_isPrime (P : Graph) : IsPrime (dualGraph P) ↔ IsPrime P := by
  rw [isPrime_iff, isPrime_iff]
  have hcard : (dualGraph P).card = P.card :=
    SimpleGraph.FinVertexLabeledGraph.dual_card atomDual P
  have hg : (dualGraph P).graph = P.graphᶜ := rfl
  constructor
  · rintro ⟨hc, hp⟩
    exact ⟨hcard ▸ hc, SimpleGraph.isPrimeGraph_compl.mp (hg ▸ hp)⟩
  · rintro ⟨hc, hp⟩
    exact ⟨hcard.symm ▸ hc, hg.symm ▸ SimpleGraph.isPrimeGraph_compl.mpr hp⟩

/-! ### 3. Lemma `lem:switch` -/

private def switchIsoOfLeftEmpty {A B C : Graph} (hA : A.card = 0) :
    GraphIso (tensGraph (parGraph A B) C) (parGraph A (tensGraph B C)) :=
  let eA := isoEmptyOfCardZero hA
  let e1 := SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
    ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eA
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl B)).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar B))
    (SimpleGraph.FinVertexLabeledGraph.Iso.refl C)
  let e2 := ((SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eA
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl (tensGraph B C))).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar (tensGraph B C))).symm
  e1.trans e2

private def switchIsoOfRightEmpty {A B C : Graph} (hC : C.card = 0) :
    GraphIso (tensGraph (parGraph A B) C) (parGraph A (tensGraph B C)) :=
  let eC := isoEmptyOfCardZero hC
  let e1 := (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl (parGraph A B)) eC).trans
    (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty (parGraph A B))
  let e2 := (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
    (SimpleGraph.FinVertexLabeledGraph.Iso.refl A)
    ((SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl B) eC).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty B))).symm
  e1.trans e2

private def switchSsdrIso (A B C : Graph) :
    GraphIso (tensGraph (parGraph A B) C)
      (contextPlug (tensGraph B C)
        {v | ∃ c : Fin C.card, finSumFinEquiv.symm v = .inr c} A) := by
  let R : Set (Fin (tensGraph B C).card) :=
    {v | ∃ c : Fin C.card, finSumFinEquiv.symm v = .inr c}
  let e1 := SimpleGraph.FinVertexLabeledGraph.tensIso (parGraph A B) C
  let eAB := SimpleGraph.FinVertexLabeledGraph.parIso A B
  let eBC := SimpleGraph.FinVertexLabeledGraph.tensIso B C
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso (tensGraph B C) R A
  let R' : Set (Fin B.card ⊕ Fin C.card) := Set.range Sum.inr
  let eqv : ((Fin A.card ⊕ Fin B.card) ⊕ Fin C.card) ≃ ((Fin B.card ⊕ Fin C.card) ⊕ Fin A.card) :=
    { toFun := fun
        | .inl (.inl a) => .inr a
        | .inl (.inr b) => .inl (.inl b)
        | .inr c => .inl (.inr c)
      invFun := fun
        | .inr a => .inl (.inl a)
        | .inl (.inl b) => .inl (.inr b)
        | .inl (.inr c) => .inr c
      left_inv := fun x ↦ by rcases x with (a | b) | c <;> rfl
      right_inv := fun x ↦ by rcases x with (b | c) | a <;> rfl }
  let eMid : ((A.toLabeledGraph.par B.toLabeledGraph).tens C.toLabeledGraph).Iso
      ((B.toLabeledGraph.tens C.toLabeledGraph).plug R' A.toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with (a | b) | c <;> rcases y with (a' | b') | c' <;>
          simp [eqv, R', SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr])
      (fun x ↦ by
        rcases x with (a | b) | c <;>
          simp [eqv, SimpleGraph.LabeledGraph.tens_label_inl,
            SimpleGraph.LabeledGraph.tens_label_inr,
            SimpleGraph.LabeledGraph.par_label_inl, SimpleGraph.LabeledGraph.par_label_inr,
            SimpleGraph.LabeledGraph.plug_label_inl, SimpleGraph.LabeledGraph.plug_label_inr])
  have hR : ∀ v : Fin B.card ⊕ Fin C.card, v ∈ R' ↔ eBC.symm v ∈ R := by
    intro v
    change (∃ c, Sum.inr c = v) ↔ ∃ c, finSumFinEquiv.symm (eBC.symm v) = Sum.inr c
    rw [SimpleGraph.FinVertexLabeledGraph.tensIso_symm_apply, Equiv.symm_apply_apply]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  let eStep1 := SimpleGraph.LabeledGraph.Iso.tensCongr eAB
    (SimpleGraph.LabeledGraph.Iso.refl C.toLabeledGraph)
  let eStep3 := SimpleGraph.LabeledGraph.Iso.plugCongr eBC.symm
    (SimpleGraph.LabeledGraph.Iso.refl A.toLabeledGraph) hR
  exact e1.trans (eStep1.trans (eMid.trans (eStep3.trans ePlug.symm)))

private def switchSsurIso (A B C : Graph) :
    GraphIso
      (contextPlug (parGraph A B)
        {v | ∃ b : Fin B.card, finSumFinEquiv.symm v = .inr b} C)
      (parGraph A (tensGraph B C)) := by
  let R : Set (Fin (parGraph A B).card) :=
    {v | ∃ b : Fin B.card, finSumFinEquiv.symm v = .inr b}
  let ePlug := SimpleGraph.FinVertexLabeledGraph.plugIso (parGraph A B) R C
  let eAB := SimpleGraph.FinVertexLabeledGraph.parIso A B
  let eBC := SimpleGraph.FinVertexLabeledGraph.tensIso B C
  let eOut := SimpleGraph.FinVertexLabeledGraph.parIso A (tensGraph B C)
  let R' : Set (Fin A.card ⊕ Fin B.card) := Set.range Sum.inr
  let eqv : ((Fin A.card ⊕ Fin B.card) ⊕ Fin C.card) ≃ (Fin A.card ⊕ (Fin B.card ⊕ Fin C.card)) :=
    Equiv.sumAssoc _ _ _
  let eMid : ((A.toLabeledGraph.par B.toLabeledGraph).plug R' C.toLabeledGraph).Iso
      (A.toLabeledGraph.par (B.toLabeledGraph.tens C.toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with (a | b) | c <;> rcases y with (a' | b') | c' <;>
          simp [eqv, R', SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr])
      (fun x ↦ by
        rcases x with (a | b) | c <;>
          simp [eqv, SimpleGraph.LabeledGraph.tens_label_inl,
            SimpleGraph.LabeledGraph.tens_label_inr,
            SimpleGraph.LabeledGraph.par_label_inl, SimpleGraph.LabeledGraph.par_label_inr,
            SimpleGraph.LabeledGraph.plug_label_inl, SimpleGraph.LabeledGraph.plug_label_inr])
  have hR : ∀ v : Fin (parGraph A B).card, v ∈ R ↔ eAB v ∈ R' := by
    intro v
    change (∃ b, finSumFinEquiv.symm v = Sum.inr b) ↔ ∃ b, Sum.inr b = eAB v
    have hEq : eAB v = finSumFinEquiv.symm v := SimpleGraph.FinVertexLabeledGraph.parIso_apply A B v
    rw [hEq]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩
  let eStep1 := SimpleGraph.LabeledGraph.Iso.plugCongr eAB
    (SimpleGraph.LabeledGraph.Iso.refl C.toLabeledGraph) hR
  let eStep3 := SimpleGraph.LabeledGraph.Iso.parCongr
    (SimpleGraph.LabeledGraph.Iso.refl A.toLabeledGraph) eBC.symm
  exact ePlug.trans (eStep1.trans (eMid.trans (eStep3.trans eOut.symm)))

/-- Lemma `lem:switch` (down-case): if `ss↓` is derivable in `S`, then so is switch `s`. -/
public theorem lem_switch_of_ssdr {S : System} (h : IsDerivable S ssdr) :
    IsDerivable S swir := by
  intro G H hsw
  rcases swir_iff.mp hsw with ⟨A, B, C, rfl, rfl⟩
  by_cases hA : A.card = 0
  · exact OpenDerives.of_iso (switchIsoOfLeftEmpty hA)
  · by_cases hC : C.card = 0
    · exact OpenDerives.of_iso (switchIsoOfRightEmpty hC)
    · have hApos : 0 < A.card := Nat.pos_of_ne_zero hA
      have hCpos : 0 < C.card := Nat.pos_of_ne_zero hC
      let R : Set (Fin (tensGraph B C).card) :=
        {v | ∃ c : Fin C.card, finSumFinEquiv.symm v = .inr c}
      have hRne : R.Nonempty :=
        ⟨finSumFinEquiv (.inr ⟨0, hCpos⟩), ⟨⟨0, hCpos⟩, Equiv.symm_apply_apply _ _⟩⟩
      have hstep : Derives S (contextPlug (tensGraph B C) R A) (parGraph (tensGraph B C) A) :=
        h _ _ (ssdr_iff.mpr ⟨tensGraph B C, R, A, hRne, hApos, rfl, rfl⟩)
      exact (OpenDerives.of_iso (switchSsdrIso A B C)).trans
        (hstep.trans (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm))

/-- Lemma `lem:switch` (up-case): if `ss↑` is derivable in `S`, then so is switch `s`. -/
public theorem lem_switch_of_ssur {S : System} (h : IsDerivable S ssur) :
    IsDerivable S swir := by
  intro G H hsw
  rcases swir_iff.mp hsw with ⟨A, B, C, rfl, rfl⟩
  by_cases hA : A.card = 0
  · exact OpenDerives.of_iso (switchIsoOfLeftEmpty hA)
  · by_cases hC : C.card = 0
    · exact OpenDerives.of_iso (switchIsoOfRightEmpty hC)
    · have hApos : 0 < A.card := Nat.pos_of_ne_zero hA
      have hCpos : 0 < C.card := Nat.pos_of_ne_zero hC
      let R : Set (Fin (parGraph A B).card) :=
        {v | ∃ b : Fin B.card, finSumFinEquiv.symm v = .inr b}
      have hRne : R ≠ Set.univ := by
        intro huniv
        have hmem : finSumFinEquiv (.inl ⟨0, hApos⟩) ∈ R := huniv ▸ Set.mem_univ _
        rcases hmem with ⟨b, hb⟩
        rw [Equiv.symm_apply_apply] at hb
        cases hb
      have hstep : Derives S (tensGraph (parGraph A B) C) (contextPlug (parGraph A B) R C) :=
        h _ _ (ssur_iff.mpr ⟨parGraph A B, R, C, hRne, hCpos, rfl, rfl⟩)
      exact hstep.trans (OpenDerives.of_iso (switchSsurIso A B C))

/-- Lemma `lem:switch`: if either `ss↓` or `ss↑` is derivable in `S`, then `s` is derivable. -/
public theorem lem_switch {S : System} (h : IsDerivable S ssdr ∨ IsDerivable S ssur) :
    IsDerivable S swir :=
  h.elim lem_switch_of_ssdr lem_switch_of_ssur

/-! ### 4. Lemma `lem:dual` -/

/-- Lemma `lem:dual`: if `i↓`, `i↑`, and `s` are derivable in `S`, then the dual `r̄` of every
derivable rule `r` is also derivable in `S`. -/
public theorem lem_dual {S : System} (hid : IsDerivable S idr) (hiu : IsDerivable S iur)
    (hsw : IsDerivable S swir) {r : Rule} (hr : IsDerivable S r) :
    IsDerivable S r.dual := by
  intro G H hdual
  have hAB : Derives S (dualGraph H) (dualGraph G) := hr _ _ hdual
  let A := dualGraph H
  let B := dualGraph G
  have hAG : dualGraph A = H := SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive H
  have hBG : dualGraph B = G := SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive G
  have h1 : Derives S (dualGraph B) (tensGraph unitGraph (dualGraph B)) :=
    OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.emptyTens (dualGraph B)).symm
  have h2 : Derives S (tensGraph unitGraph (dualGraph B))
      (tensGraph (parGraph (dualGraph A) A) (dualGraph B)) :=
    OpenDerives.tens (hid _ _ (idr_iff.mpr ⟨A, rfl, rfl⟩)) (OpenDerives.refl S (dualGraph B))
  have h3 : Derives S (tensGraph (parGraph (dualGraph A) A) (dualGraph B))
      (parGraph (dualGraph A) (tensGraph A (dualGraph B))) :=
    hsw _ _ (swir_iff.mpr ⟨dualGraph A, A, dualGraph B, rfl, rfl⟩)
  have h4 : Derives S (parGraph (dualGraph A) (tensGraph A (dualGraph B)))
      (parGraph (dualGraph A) (tensGraph B (dualGraph B))) :=
    OpenDerives.par (OpenDerives.refl S (dualGraph A))
      (OpenDerives.tens hAB (OpenDerives.refl S (dualGraph B)))
  have h5 : Derives S (parGraph (dualGraph A) (tensGraph B (dualGraph B)))
      (parGraph (dualGraph A) unitGraph) :=
    OpenDerives.par (OpenDerives.refl S (dualGraph A)) (hiu _ _ (iur_iff.mpr ⟨B, rfl, rfl⟩))
  have h6 : Derives S (parGraph (dualGraph A) unitGraph) (dualGraph A) :=
    OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty (dualGraph A))
  rw [← hBG, ← hAG]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-! ### 5. Lemma `lem:trans` -/

/-- Lemma `lem:trans`: if `i↑` and `s` are deeply admissible in `S`, then linear implication
`⊸` is transitive on `S`-provable graphs. -/
public theorem lem_trans {S : System} (hiu : IsDeepAdmissible S iur)
    (hsw : IsDeepAdmissible S swir) {G H K : Graph}
    (h1 : Proves S (impGraph G H)) (h2 : Proves S (impGraph H K)) :
    Proves S (impGraph G K) := by
  have h0 : Proves S (tensGraph (parGraph (dualGraph G) H) (parGraph (dualGraph H) K)) :=
    (OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty unitGraph).symm).trans
      (OpenDerives.tens h1 h2)
  have h3 : Proves S (parGraph (dualGraph G) (tensGraph H (parGraph (dualGraph H) K))) :=
    hsw.to_isAdmissible _ _
      (swir_iff.mpr ⟨dualGraph G, H, parGraph (dualGraph H) K, rfl, rfl⟩) h0
  let e1 : GraphIso (parGraph (dualGraph G) (tensGraph H (parGraph (dualGraph H) K)))
      (contextPlug (dualGraph G) ∅ (tensGraph (parGraph K (dualGraph H)) H)) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
      (SimpleGraph.FinVertexLabeledGraph.Iso.tensComm.trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
          SimpleGraph.FinVertexLabeledGraph.Iso.parComm
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)))).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet _ _).symm
  have h4 : Proves S (contextPlug (dualGraph G) ∅ (tensGraph (parGraph K (dualGraph H)) H)) :=
    OpenProves.of_iso e1 h3
  have h5 : Proves S (contextPlug (dualGraph G) ∅ (parGraph K (tensGraph (dualGraph H) H))) :=
    hsw (dualGraph G) ∅ _ _ (swir_iff.mpr ⟨K, dualGraph H, H, rfl, rfl⟩) h4
  let e2 : GraphIso (contextPlug (dualGraph G) ∅ (parGraph K (tensGraph (dualGraph H) H)))
      (contextPlug (parGraph (dualGraph G) K) ∅ (tensGraph H (dualGraph H))) :=
    ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet _ _).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm.trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
          SimpleGraph.FinVertexLabeledGraph.Iso.tensComm))).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet _ _).symm
  have h6 : Proves S (contextPlug (parGraph (dualGraph G) K) ∅ (tensGraph H (dualGraph H))) :=
    OpenProves.of_iso e2 h5
  have h7 : Proves S (contextPlug (parGraph (dualGraph G) K) ∅ unitGraph) :=
    hiu (parGraph (dualGraph G) K) ∅ _ _ (iur_iff.mpr ⟨H, rfl, rfl⟩) h6
  exact OpenProves.of_iso
    (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty (parGraph (dualGraph G) K) ∅) h7

/-! ### 6. Lemma `lem:g` -/

private theorem switch_par_tens_SGSd (X₁ Y₁ X₂ Y₂ : Graph) :
    Derives SGSd (tensGraph (parGraph X₁ Y₁) (parGraph X₂ Y₂))
      (parGraph (parGraph X₁ X₂) (tensGraph Y₁ Y₂)) := by
  have hsw : IsDerivable SGSd swir :=
    lem_switch_of_ssdr (RuleDerivable.of_mem (by simp [SGSd_eq, GS_eq]))
  have d1 : Derives SGSd (tensGraph (parGraph X₁ Y₁) (parGraph X₂ Y₂))
      (parGraph X₁ (tensGraph Y₁ (parGraph X₂ Y₂))) :=
    hsw _ _ (swir_iff.mpr ⟨X₁, Y₁, parGraph X₂ Y₂, rfl, rfl⟩)
  have d2 : Derives SGSd (parGraph X₁ (tensGraph Y₁ (parGraph X₂ Y₂)))
      (parGraph X₁ (tensGraph (parGraph X₂ Y₂) Y₁)) :=
    OpenDerives.par (OpenDerives.refl _ _)
      (OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.tensComm)
  have d3 : Derives SGSd (parGraph X₁ (tensGraph (parGraph X₂ Y₂) Y₁))
      (parGraph X₁ (parGraph X₂ (tensGraph Y₂ Y₁))) :=
    OpenDerives.par (OpenDerives.refl _ _)
      (hsw _ _ (swir_iff.mpr ⟨X₂, Y₂, Y₁, rfl, rfl⟩))
  have d4 : Derives SGSd (parGraph X₁ (parGraph X₂ (tensGraph Y₂ Y₁)))
      (parGraph (parGraph X₁ X₂) (tensGraph Y₁ Y₂)) :=
    OpenDerives.of_iso
      (SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc.symm.trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
          SimpleGraph.FinVertexLabeledGraph.Iso.tensComm))
  exact d1.trans (d2.trans (d3.trans d4))

private theorem switch_tens_par_SGSd (X₁ Y₁ X₂ Y₂ : Graph) :
    Derives SGSd (tensGraph (parGraph X₁ Y₁) (parGraph X₂ Y₂))
      (parGraph (tensGraph X₁ X₂) (parGraph Y₁ Y₂)) := by
  have d1 : Derives SGSd (tensGraph (parGraph X₁ Y₁) (parGraph X₂ Y₂))
      (tensGraph (parGraph Y₁ X₁) (parGraph Y₂ X₂)) :=
    OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
      SimpleGraph.FinVertexLabeledGraph.Iso.parComm
      SimpleGraph.FinVertexLabeledGraph.Iso.parComm)
  have d2 := switch_par_tens_SGSd Y₁ X₁ Y₂ X₂
  have d3 : Derives SGSd (parGraph (parGraph Y₁ Y₂) (tensGraph X₁ X₂))
      (parGraph (tensGraph X₁ X₂) (parGraph Y₁ Y₂)) :=
    OpenDerives.of_iso SimpleGraph.FinVertexLabeledGraph.Iso.parComm
  exact d1.trans (d2.trans d3)

private theorem comap_compl_eq_compl_comap {α β : Type*} (Q : SimpleGraph β) (f : α ↪ β) :
    (Q.comap f)ᶜ = Qᶜ.comap f := by
  ext u v
  simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj, f.injective.ne_iff]

/-- Lemma `lem:g` (`eq:gd`, skeleton form): general composition down-rule is derivable in `SGS↓`. -/
public theorem lem_g_down_skeleton {n : ℕ} (Q : SimpleGraph (Fin n)) (M N : Fin n → Graph)
    (hMN : ∀ i, (M i).card = 0 → (N i).card = 0) :
    Derives SGSd (bigTensGraph (fun i ↦ parGraph (M i) (N i)))
      (parGraph (skeletonCompose Q M) (skeletonCompose Qᶜ N)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · have e1 := LinearLogic.graphBigTensZeroIso (fun i : Fin 0 ↦ parGraph (M i) (N i))
      have e2 := SimpleGraph.FinVertexLabeledGraph.composeZeroIso Q M
      have e3 := SimpleGraph.FinVertexLabeledGraph.composeZeroIso Qᶜ N
      exact OpenDerives.of_iso
        (e1.trans ((SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty unitGraph).symm.trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr e2.symm e3.symm)))
    · by_cases hm0 : m = 0
      · subst hm0
        have e1 := LinearLogic.graphBigTensOneIso (fun i : Fin 1 ↦ parGraph (M i) (N i))
        have e2 := SimpleGraph.FinVertexLabeledGraph.composeOneIso Q M
        have e3 := SimpleGraph.FinVertexLabeledGraph.composeOneIso Qᶜ N
        exact OpenDerives.of_iso
          (e1.trans (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr e2.symm e3.symm))
      · by_cases hex : ∃ i : Fin (m + 1), (M i).card = 0
        · rcases hex with ⟨i, hMi⟩
          have hNi : (N i).card = 0 := hMN i hMi
          have hMNi : (parGraph (M i) (N i)).card = 0 := by
            simp [SimpleGraph.FinVertexLabeledGraph.par_card, hMi, hNi]
          let f : Fin m ↪ Fin (m + 1) := i.succAboveEmb
          let Q' : SimpleGraph (Fin m) := Q.comap i.succAbove
          let M' : Fin m → Graph := fun k ↦ M (i.succAbove k)
          let N' : Fin m → Graph := fun k ↦ N (i.succAbove k)
          have htop : ((⊤ : SimpleGraph (Fin (m + 1))).comap i.succAbove) = ⊤ := by
            ext u v
            simp [SimpleGraph.comap_adj, Fin.succAbove_right_injective.ne_iff]
          have hQc : Q'ᶜ = Qᶜ.comap i.succAbove := comap_compl_eq_compl_comap Q f
          have ePrem : GraphIso (bigTensGraph (fun j ↦ parGraph (M j) (N j)))
              (bigTensGraph (fun k ↦ parGraph (M' k) (N' k))) :=
            (composeRemoveEmptyIso (⊤ : SimpleGraph (Fin (m + 1)))
              (fun j ↦ parGraph (M j) (N j)) i hMNi).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [htop]; rfl))
          have eConclM := (composeRemoveEmptyIso Q M i hMi).symm
          have eConclN : GraphIso (skeletonCompose Q'ᶜ N') (skeletonCompose Qᶜ N) :=
            (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hQc])).trans
              (composeRemoveEmptyIso Qᶜ N i hNi).symm
          have hrec := ih m (Nat.lt_succ_self m) Q' M' N' (fun k hk ↦ hMN (i.succAbove k) hk)
          exact (OpenDerives.of_iso ePrem).trans
            (hrec.trans (OpenDerives.of_iso
              (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eConclM eConclN)))
        · push Not at hex
          have hMpos : ∀ i : Fin (m + 1), 0 < (M i).card := fun i ↦ Nat.pos_of_ne_zero (hex i)
          let GQ : Graph := ⟨m + 1, ⟨Q, fun _ ↦ litA⟩⟩
          have hGQcard : 0 < GQ.card := Nat.succ_pos m
          rcases lem_newhope_exists GQ hGQcard with h1 | h2 | h3 | h4
          · rw [gallaiCase1_iff] at h1
            exact absurd (Nat.succ.inj h1) hm0
          · rcases (gallaiCase2_iff GQ).mp h2 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
            let e : Q ≃g (A.graph ⊕g B.graph) :=
              eAB.toSimpleGraphIso.trans
                (SimpleGraph.FinVertexLabeledGraph.parIso A B).toSimpleGraphIso
            let eTop : (⊤ : SimpleGraph (Fin (m + 1))) ≃g
                ((⊤ : SimpleGraph (Fin A.card)).join (⊤ : SimpleGraph (Fin B.card))) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  change _ ↔ x ≠ y
                  rw [← e.injective.ne_iff]
                  rcases e x with u | u <;> rcases e y with v | v <;>
                    simp [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr,
                      SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl] }
            let eCompl : Qᶜ ≃g (A.graphᶜ.join B.graphᶜ) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  have hc := SimpleGraph.compl_sum_eq_join_compl A.graph B.graph
                  have h1 := (SimpleGraph.Iso.compl e).map_rel_iff (a := x) (b := y)
                  simpa [hc] using h1 }
            let M₁ := fun u ↦ M (e.symm (.inl u))
            let M₂ := fun v ↦ M (e.symm (.inr v))
            let N₁ := fun u ↦ N (e.symm (.inl u))
            let N₂ := fun v ↦ N (e.symm (.inr v))
            have hPrem := composeJoinIso eTop (fun i ↦ parGraph (M i) (N i))
            have hCM := (composeSumIso e M).symm
            have hCN := (composeJoinIso eCompl N).symm
            have dA := ih A.card hAlt A.graph M₁ N₁ (fun u hu ↦ hMN _ hu)
            have dB := ih B.card hBlt B.graph M₂ N₂ (fun v hv ↦ hMN _ hv)
            exact (OpenDerives.of_iso hPrem).trans
              ((OpenDerives.tens dA dB).trans
                ((switch_par_tens_SGSd _ _ _ _).trans
                  (OpenDerives.of_iso
                    (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr hCM hCN))))
          · rcases (gallaiCase3_iff GQ).mp h3 with ⟨A, B, _, _, hAlt, hBlt, ⟨eAB⟩⟩
            let e : Q ≃g (A.graph.join B.graph) :=
              eAB.toSimpleGraphIso.trans
                (SimpleGraph.FinVertexLabeledGraph.tensIso A B).toSimpleGraphIso
            let eTop : (⊤ : SimpleGraph (Fin (m + 1))) ≃g
                ((⊤ : SimpleGraph (Fin A.card)).join (⊤ : SimpleGraph (Fin B.card))) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  change _ ↔ x ≠ y
                  rw [← e.injective.ne_iff]
                  rcases e x with u | u <;> rcases e y with v | v <;>
                    simp [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr,
                      SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl] }
            let eCompl : Qᶜ ≃g (A.graphᶜ ⊕g B.graphᶜ) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  have hc := SimpleGraph.compl_join_eq_sum_compl A.graph B.graph
                  have h1 := (SimpleGraph.Iso.compl e).map_rel_iff (a := x) (b := y)
                  simpa [hc] using h1 }
            let M₁ := fun u ↦ M (e.symm (.inl u))
            let M₂ := fun v ↦ M (e.symm (.inr v))
            let N₁ := fun u ↦ N (e.symm (.inl u))
            let N₂ := fun v ↦ N (e.symm (.inr v))
            have hPrem := composeJoinIso eTop (fun i ↦ parGraph (M i) (N i))
            have hCM := (composeJoinIso e M).symm
            have hCN := (composeSumIso eCompl N).symm
            have dA := ih A.card hAlt A.graph M₁ N₁ (fun u hu ↦ hMN _ hu)
            have dB := ih B.card hBlt B.graph M₂ N₂ (fun v hv ↦ hMN _ hv)
            exact (OpenDerives.of_iso hPrem).trans
              ((OpenDerives.tens dA dB).trans
                ((switch_tens_par_SGSd _ _ _ _).trans
                  (OpenDerives.of_iso
                    (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr hCM hCN))))
          · rcases (gallaiCase4_iff GQ).mp h4 with ⟨k, P, H, hk, hP, hH, ⟨ePH⟩⟩
            let e : Q ≃g (P.subst (fun j ↦ (H j).graph)) :=
              ePH.toSimpleGraphIso.trans
                (SimpleGraph.FinVertexLabeledGraph.composeIso P H).toSimpleGraphIso
            let eTop : (⊤ : SimpleGraph (Fin (m + 1))) ≃g
                ((⊤ : SimpleGraph (Fin k)).subst (fun j ↦ (⊤ : SimpleGraph (Fin (H j).card)))) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  change ((⊤ : SimpleGraph (Fin k)).subst
                    (fun j ↦ (⊤ : SimpleGraph (Fin (H j).card)))).Adj (e x) (e y) ↔ x ≠ y
                  rw [← e.injective.ne_iff]
                  rcases e x with ⟨j₁, u₁⟩
                  rcases e y with ⟨j₂, u₂⟩
                  rcases eq_or_ne j₁ j₂ with rfl | hj
                  · simp [SimpleGraph.subst_adj_mk_same]
                  · simp [SimpleGraph.subst_adj_mk_of_ne hj, hj] }
            let eCompl : Qᶜ ≃g (Pᶜ.subst (fun j ↦ (H j).graphᶜ)) :=
              { toEquiv := e.toEquiv
                map_rel_iff' := fun {x y} ↦ by
                  have hc := SimpleGraph.compl_subst P (fun j ↦ (H j).graph)
                  have h1 := (SimpleGraph.Iso.compl e).map_rel_iff (a := x) (b := y)
                  simpa [hc] using h1 }
            let Mj (j : Fin k) := fun u ↦ M (e.symm ⟨j, u⟩)
            let Nj (j : Fin k) := fun u ↦ N (e.symm ⟨j, u⟩)
            let M' (j : Fin k) : Graph := skeletonCompose (H j).graph (Mj j)
            let N' (j : Fin k) : Graph := skeletonCompose (H j).graphᶜ (Nj j)
            have hPrem := composeSubstIso eTop (fun i ↦ parGraph (M i) (N i))
            have hCM := (composeSubstIso e M).symm
            have hCN := (composeSubstIso eCompl N).symm
            have hd : ∀ j : Fin k, Derives SGSd
                (bigTensGraph (fun u ↦ parGraph (Mj j u) (Nj j u)))
                (parGraph (M' j) (N' j)) := fun j ↦
              ih (H j).card (hH j).2 (H j).graph (Mj j) (Nj j) (fun u hu ↦ hMN _ hu)
            have hM'pos : ∀ j : Fin k, 0 < (M' j).card := by
              intro j
              change 0 < (SimpleGraph.FinVertexLabeledGraph.compose (H j).graph (Mj j)).card
              rw [SimpleGraph.FinVertexLabeledGraph.compose_card]
              have hle : (H j).card ≤ ∑ u : Fin (H j).card, (Mj j u).card := by
                have h1 : ∀ u ∈ (Finset.univ : Finset (Fin (H j).card)), 1 ≤ (Mj j u).card :=
                  fun u _ ↦ hMpos _
                simpa using Finset.sum_le_sum h1
              exact lt_of_lt_of_le (hH j).1 hle
            have hpdr : pdr (bigTensGraph (fun j ↦ parGraph (M' j) (N' j)))
                (parGraph (skeletonCompose P M') (skeletonCompose Pᶜ N')) := by
              rw [pdr_iff]
              refine ⟨k, Pᶜ, M', N', hk, SimpleGraph.isPrimeGraph_compl.mpr hP, hM'pos, rfl, ?_⟩
              rw [compl_compl]
            have hstep : Derives SGSd (bigTensGraph (fun j ↦ parGraph (M' j) (N' j)))
                (parGraph (skeletonCompose P M') (skeletonCompose Pᶜ N')) :=
              OpenDerives.of_step (by simp [SGSd_eq, GS_eq]) hpdr
            exact (OpenDerives.of_iso hPrem).trans
              ((OpenDerives.compose (⊤ : SimpleGraph (Fin k)) hd).trans
                (hstep.trans (OpenDerives.of_iso
                  (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr hCM hCN))))

private theorem dual_image_SGSd :
    LinearLogic.GraphRule.dual atomDual '' SGSd = SGSu := by
  ext r
  simp only [Set.mem_image, SGSd_eq, GS_eq, SGSu_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (LinearLogic.dual_ruleAidr atomDual_involutive)
    · exact Or.inr (Or.inl (LinearLogic.dual_ruleSsdr atomDual_involutive))
    · exact Or.inr (Or.inr (LinearLogic.dual_rulePdr atomDual_involutive))
  · rintro (rfl | rfl | rfl)
    · exact ⟨aidr, Or.inl rfl, LinearLogic.dual_ruleAidr atomDual_involutive⟩
    · exact ⟨ssdr, Or.inr (Or.inl rfl), LinearLogic.dual_ruleSsdr atomDual_involutive⟩
    · exact ⟨pdr, Or.inr (Or.inr rfl), LinearLogic.dual_rulePdr atomDual_involutive⟩

/-- Lemma `lem:g` (`eq:gu`, skeleton form): general composition up-rule is derivable in `SGS↑`. -/
public theorem lem_g_up_skeleton {n : ℕ} (Q : SimpleGraph (Fin n)) (M N : Fin n → Graph)
    (hMN : ∀ i, (M i).card = 0 → (N i).card = 0) :
    Derives SGSu (tensGraph (skeletonCompose Q M) (skeletonCompose Qᶜ N))
      (bigParGraph (fun i ↦ tensGraph (M i) (N i))) := by
  have hMN' : ∀ i, (dualGraph (M i)).card = 0 → (dualGraph (N i)).card = 0 := fun i hi ↦ by
    simpa using hMN i (by simpa using hi)
  obtain ⟨d⟩ := lem_g_down_skeleton Qᶜ (fun i ↦ dualGraph (M i)) (fun i ↦ dualGraph (N i)) hMN'
  have hd : OpenDeriv SGSu
      (dualGraph (parGraph (skeletonCompose Qᶜ (fun i ↦ dualGraph (M i)))
        (skeletonCompose Qᶜᶜ (fun i ↦ dualGraph (N i)))))
      (dualGraph (bigTensGraph (fun i ↦ parGraph (dualGraph (M i)) (dualGraph (N i))))) :=
    dual_image_SGSd ▸ d.dual atomDual_involutive
  have hL : dualGraph (parGraph (skeletonCompose Qᶜ (fun i ↦ dualGraph (M i)))
      (skeletonCompose Qᶜᶜ (fun i ↦ dualGraph (N i)))) =
      tensGraph (skeletonCompose Q M) (skeletonCompose Qᶜ N) := by
    simp only [SimpleGraph.FinVertexLabeledGraph.dual_par,
      SimpleGraph.FinVertexLabeledGraph.dual_compose, compl_compl,
      SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive]
  have hR : dualGraph (bigTensGraph (fun i ↦ parGraph (dualGraph (M i)) (dualGraph (N i)))) =
      bigParGraph (fun i ↦ tensGraph (M i) (N i)) := by
    simp only [LinearLogic.dual_graphBigTens, SimpleGraph.FinVertexLabeledGraph.dual_par,
      SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive]
  rw [hL, hR] at hd
  exact ⟨hd⟩

/-- Lemma `lem:g` (`eq:gd`, graph-composition form): general composition down-rule for any graph
`G`. -/
public theorem lem_g_down (G : Graph) (M N : Fin G.card → Graph)
    (hMN : ∀ i, (M i).card = 0 → (N i).card = 0) :
    Derives SGSd (bigTensGraph (fun i ↦ parGraph (M i) (N i)))
      (parGraph (graphCompose G M) (graphCompose (dualGraph G) N)) :=
  lem_g_down_skeleton G.graph M N hMN

/-- Lemma `lem:g` (`eq:gu`, graph-composition form): general composition up-rule for any graph
`G`. -/
public theorem lem_g_up (G : Graph) (M N : Fin G.card → Graph)
    (hMN : ∀ i, (M i).card = 0 → (N i).card = 0) :
    Derives SGSu (tensGraph (graphCompose G M) (graphCompose (dualGraph G) N))
      (bigParGraph (fun i ↦ tensGraph (M i) (N i))) :=
  lem_g_up_skeleton G.graph M N hMN

/-! ### 7. Corollary `cor:identity` -/

/-- Corollary `cor:identity` (down): general identity `i↓` is derivable in `SGS↓`. -/
public theorem cor_identity_down : IsDerivable SGSd idr := by
  intro G H hid
  rcases idr_iff.mp hid with ⟨A, rfl, rfl⟩
  let M : Fin A.card → Graph := fun i ↦ atomGraph (atomDual (A.label i))
  let N : Fin A.card → Graph := fun i ↦ atomGraph (A.label i)
  have hMN : ∀ i, (M i).card = 0 → (N i).card = 0 := fun i hi ↦ by simp [M] at hi
  have eUnit : GraphIso unitGraph (bigTensGraph (fun _ : Fin A.card ↦ unitGraph)) :=
    (isoEmptyOfCardZero (by simp [LinearLogic.graphBigTens_card])).symm
  have dAidr : Derives SGSd (bigTensGraph (fun _ : Fin A.card ↦ unitGraph))
      (bigTensGraph (fun i ↦ parGraph (M i) (N i))) :=
    OpenDerives.compose (⊤ : SimpleGraph (Fin A.card)) fun i ↦
      OpenDerives.of_step (by simp [SGSd_eq, GS_eq]) (aidr_iff.mpr ⟨A.label i, rfl, rfl⟩)
  have dG := lem_g_down_skeleton A.graphᶜ M N hMN
  have eM : GraphIso (skeletonCompose A.graphᶜ M) (dualGraph A) := composeSingleIso (dualGraph A)
  have eN : GraphIso (skeletonCompose A.graphᶜᶜ N) A :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [compl_compl])).trans (composeSingleIso A)
  exact (OpenDerives.of_iso eUnit).trans
    (dAidr.trans (dG.trans (OpenDerives.of_iso
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr eM eN))))

/-- Corollary `cor:identity` (up): general cut `i↑` is derivable in `SGS↑`. -/
public theorem cor_identity_up : IsDerivable SGSu iur := by
  intro G H hiu
  rcases iur_iff.mp hiu with ⟨A, rfl, rfl⟩
  obtain ⟨d⟩ := cor_identity_down unitGraph (parGraph (dualGraph A) A)
    (idr_iff.mpr ⟨A, rfl, rfl⟩)
  have hd : OpenDeriv SGSu (dualGraph (parGraph (dualGraph A) A)) (dualGraph unitGraph) :=
    dual_image_SGSd ▸ d.dual atomDual_involutive
  have hL : dualGraph (parGraph (dualGraph A) A) = tensGraph A (dualGraph A) := by
    simp only [SimpleGraph.FinVertexLabeledGraph.dual_par,
      SimpleGraph.FinVertexLabeledGraph.dual_dual atomDual_involutive]
  have eR : GraphIso (dualGraph unitGraph) unitGraph := isoEmptyOfCardZero rfl
  rw [hL] at hd
  exact ⟨hd.isoRight eR⟩

/-- Corollary `cor:identity`: `i↓` is derivable in `SGS↓` and `i↑` is derivable in `SGS↑`. -/
public theorem cor_identity : IsDerivable SGSd idr ∧ IsDerivable SGSu iur :=
  ⟨cor_identity_down, cor_identity_up⟩

/-! ### 8. Corollary `cor:multitensTOany` -/

/-- Corollary `cor:multitensTOany` (skeleton form): from `M₁ ⊗ ⋯ ⊗ Mₙ` one can derive
`Q[M₁, …, Mₙ]` in `GS`. -/
public theorem cor_multitensTOany {n : ℕ} (_hn : 0 < n) (Q : SimpleGraph (Fin n))
    (M : Fin n → Graph) (_hM : ∀ i, 0 < (M i).card) :
    Derives GS (bigTensGraph M) (skeletonCompose Q M) := by
  have ePrem : GraphIso (bigTensGraph M)
      (bigTensGraph (fun i ↦ parGraph (M i) unitGraph)) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr
      (SimpleGraph.Iso.refl (G := (⊤ : SimpleGraph (Fin n))))
      (fun i ↦ (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty (M i)).symm)
  have dG : Derives GS (bigTensGraph (fun i ↦ parGraph (M i) unitGraph))
      (parGraph (skeletonCompose Q M) (skeletonCompose Qᶜ (fun _ ↦ unitGraph))) :=
    lem_g_down_skeleton Q M (fun _ ↦ unitGraph) (fun _ _ ↦ rfl)
  have eEmpty : GraphIso (skeletonCompose Qᶜ (fun _ ↦ unitGraph)) unitGraph :=
    isoEmptyOfCardZero (by simp [SimpleGraph.FinVertexLabeledGraph.compose_card])
  have eConcl : GraphIso
      (parGraph (skeletonCompose Q M) (skeletonCompose Qᶜ (fun _ ↦ unitGraph)))
      (skeletonCompose Q M) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) eEmpty).trans
      (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _)
  exact (OpenDerives.of_iso ePrem).trans (dG.trans (OpenDerives.of_iso eConcl))

/-- Corollary `cor:multitensTOany` (graph-composition form). -/
public theorem cor_multitensTOany_graph (G : Graph) (hG : 0 < G.card)
    (M : Fin G.card → Graph) (hM : ∀ i, 0 < (M i).card) :
    Derives GS (bigTensGraph M) (graphCompose G M) :=
  cor_multitensTOany hG G.graph M hM

/-! ### 10. Lemma `lem:context` (Appendix A) -/

/-- Nested plugging of a list of contexts `C₁[·]_{R₁}, …, Cₙ[·]_{Rₙ}` around an innermost graph
`G`. -/
@[expose] public def nestedContextPlug :
    List ((C : Graph) × Set (Fin C.card)) → Graph → Graph
  | [], G => G
  | ⟨C, R⟩ :: cs, G => contextPlug C R (nestedContextPlug cs G)

@[simp] public theorem nestedContextPlug_nil (G : Graph) :
    nestedContextPlug [] G = G := rfl

@[simp] public theorem nestedContextPlug_cons (C : Graph) (R : Set (Fin C.card))
    (cs : List ((C : Graph) × Set (Fin C.card))) (G : Graph) :
    nestedContextPlug (⟨C, R⟩ :: cs) G = contextPlug C R (nestedContextPlug cs G) := rfl

public theorem nestedContextPlug_def :
    nestedContextPlug = fun
      | [], G => G
      | ⟨C, R⟩ :: cs, G => contextPlug C R (nestedContextPlug cs G) := by
  funext cs G
  cases cs <;> rfl

/-- Binary case of Lemma `lem:context`: if `C₁` and `C₂` are provable in `S`, then so is
`C₁[C₂]_{R₁}`. -/
public theorem lem_context_two {S : System} (C₁ C₂ : Graph) (R₁ : Set (Fin C₁.card))
    (h1 : Proves S C₁) (h2 : Proves S C₂) :
    Proves S (contextPlug C₁ R₁ C₂) :=
  (h1.trans (OpenDerives.of_iso (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty C₁ R₁).symm)).trans
    (OpenDerives.plug C₁ R₁ h2)

/-- Nested plugging of provable contexts around a provable graph `G` is provable in `S`. -/
public theorem lem_context_plug {S : System} (cs : List ((C : Graph) × Set (Fin C.card)))
    (G : Graph) (hcs : ∀ c ∈ cs, Proves S c.1) (hG : Proves S G) :
    Proves S (nestedContextPlug cs G) := by
  induction cs with
  | nil => exact hG
  | cons c cs ih =>
    exact lem_context_two c.1 (nestedContextPlug cs G) c.2
      (hcs c List.mem_cons_self)
      (ih fun x hx ↦ hcs x (List.mem_cons_of_mem c hx))

/-- Lemma `lem:context` (Appendix A): nested plugging of `GS`-provable contexts is `GS`-provable. -/
public theorem lem_context (cs : List ((C : Graph) × Set (Fin C.card)))
    (hcs : ∀ c ∈ cs, Proves GS c.1) :
    Proves GS (nestedContextPlug cs unitGraph) :=
  lem_context_plug cs unitGraph hcs (OpenDerives.refl GS unitGraph)

/-! ### 11. Sequentialization API (Remark `rem:DIseq`) -/

/-- A single sequential inference step in system `S` inside an arbitrary context `C[·]_R` up to
graph isomorphism (Remark `rem:DIseq`). -/
@[expose] public def SeqStep (S : System) (G H : Graph) : Prop :=
  ∃ (C : Graph) (R : Set (Fin C.card)) (A B : Graph) (r : Rule),
    r ∈ S ∧ r A B ∧ GraphEquiv G (contextPlug C R A) ∧ GraphEquiv H (contextPlug C R B)

public theorem SeqStep_def (S : System) (G H : Graph) :
    SeqStep S G H =
      (∃ (C : Graph) (R : Set (Fin C.card)) (A B : Graph) (r : Rule),
        r ∈ S ∧ r A B ∧ GraphEquiv G (contextPlug C R A) ∧ GraphEquiv H (contextPlug C R B)) := rfl

@[simp] public theorem seqStep_iff (S : System) (G H : Graph) :
    SeqStep S G H ↔
      ∃ (C : Graph) (R : Set (Fin C.card)) (A B : Graph) (r : Rule),
        r ∈ S ∧ r A B ∧ GraphEquiv G (contextPlug C R A) ∧ GraphEquiv H (contextPlug C R B) :=
  Iff.rfl

public theorem SeqStep.iso_left {S : System} {G' G H : Graph} (h : GraphEquiv G' G)
    (hs : SeqStep S G H) : SeqStep S G' H := by
  rcases hs with ⟨C, R, A, B, r, hr, hab, hGA, hHB⟩
  exact ⟨C, R, A, B, r, hr, hab, def_equiv_trans h hGA, hHB⟩

public theorem SeqStep.iso_right {S : System} {G H H' : Graph} (hs : SeqStep S G H)
    (h : GraphEquiv H H') : SeqStep S G H' := by
  rcases hs with ⟨C, R, A, B, r, hr, hab, hGA, hHB⟩
  exact ⟨C, R, A, B, r, hr, hab, hGA, def_equiv_trans (def_equiv_symm h) hHB⟩

public theorem SeqStep.plug {S : System} (C : Graph) (R : Set (Fin C.card)) {G H : Graph}
    (hs : SeqStep S G H) : SeqStep S (contextPlug C R G) (contextPlug C R H) := by
  rcases hs with ⟨C₂, R₂, A, B, r, hr, hab, ⟨eGA⟩, ⟨eHB⟩⟩
  let R₁₂ : Set (Fin (contextPlug C R C₂).card) :=
    {v | match finSumFinEquiv.symm v with | .inl x => x ∈ R | .inr y => y ∈ R₂}
  have e1 : GraphIso (contextPlug C R G) (contextPlug (contextPlug C R C₂) R₁₂ A) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eGA (fun _ ↦ Iff.rfl)).trans
      (plugAssocIso C C₂ R R₂ A)
  have e2 : GraphIso (contextPlug C R H) (contextPlug (contextPlug C R C₂) R₁₂ B) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) eHB (fun _ ↦ Iff.rfl)).trans
      (plugAssocIso C C₂ R R₂ B)
  exact ⟨contextPlug C R C₂, R₁₂, A, B, r, hr, hab, ⟨e1⟩, ⟨e2⟩⟩

public theorem SeqStep.compose_update {S : System} {n : ℕ} (Q : SimpleGraph (Fin n))
    (M : Fin n → Graph) (i : Fin n) {X : Graph} (hs : SeqStep S (M i) X) :
    SeqStep S (skeletonCompose Q M) (skeletonCompose Q (Function.update M i X)) := by
  let C := skeletonCompose Q (Function.update M i unitGraph)
  let R : Set (Fin C.card) := {v | Q.Adj (finSigmaFinEquiv.symm v).1 i}
  have e1 : GraphIso (skeletonCompose Q M) (contextPlug C R (M i)) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp)).trans
      (composeUpdateAsPlugIso Q M i (M i))
  have e2 : GraphIso (skeletonCompose Q (Function.update M i X)) (contextPlug C R X) :=
    composeUpdateAsPlugIso Q M i X
  exact ((hs.plug C R).iso_left ⟨e1⟩).iso_right ⟨e2.symm⟩

/-- Sequentialized open-deduction derivation in system `S` built by appending bottommost rule steps
(`snoc` form, Remark `rem:DIseq`). -/
public inductive SeqDeriv (S : System) : Graph → Graph → Prop
  | iso {G H : Graph} (h : GraphEquiv G H) : SeqDeriv S G H
  | snoc {G H K : Graph} (d : SeqDeriv S G H) (hs : SeqStep S H K) : SeqDeriv S G K

public theorem SeqDeriv.refl (S : System) (G : Graph) : SeqDeriv S G G :=
  SeqDeriv.iso (def_equiv_refl G)

public theorem SeqDeriv.iso_left {S : System} {G' G H : Graph} (h : GraphEquiv G' G)
    (d : SeqDeriv S G H) : SeqDeriv S G' H := by
  induction d with
  | iso hGH => exact SeqDeriv.iso (def_equiv_trans h hGH)
  | snoc _ hs ih => exact SeqDeriv.snoc ih hs

public theorem SeqDeriv.iso_right {S : System} {G H H' : Graph} (d : SeqDeriv S G H)
    (h : GraphEquiv H H') : SeqDeriv S G H' := by
  cases d with
  | iso hGH => exact SeqDeriv.iso (def_equiv_trans hGH h)
  | snoc d' hs => exact SeqDeriv.snoc d' (hs.iso_right h)

public theorem SeqDeriv.trans {S : System} {G H K : Graph}
    (d₁ : SeqDeriv S G H) (d₂ : SeqDeriv S H K) : SeqDeriv S G K := by
  induction d₂ with
  | iso hHK => exact d₁.iso_right hHK
  | snoc _ hs ih => exact SeqDeriv.snoc ih hs

public theorem SeqDeriv.of_step {S : System} {G H : Graph} {r : Rule}
    (hr : r ∈ S) (h : r G H) : SeqDeriv S G H :=
  SeqDeriv.snoc (SeqDeriv.refl S G)
    ⟨unitGraph, ∅, G, H, r, hr, h,
      ⟨((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph G).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar G)).symm⟩,
      ⟨((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph H).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar H)).symm⟩⟩

public theorem SeqDeriv.plug {S : System} (C : Graph) (R : Set (Fin C.card)) {G H : Graph}
    (d : SeqDeriv S G H) : SeqDeriv S (contextPlug C R G) (contextPlug C R H) := by
  induction d with
  | iso hGH =>
    rcases hGH with ⟨e⟩
    exact SeqDeriv.iso ⟨SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) e (fun _ ↦ Iff.rfl)⟩
  | snoc _ hs ih => exact SeqDeriv.snoc ih (hs.plug C R)

public theorem SeqDeriv.compose_update {S : System} {n : ℕ} (Q : SimpleGraph (Fin n))
    (M : Fin n → Graph) (i : Fin n) {X : Graph} (d : SeqDeriv S (M i) X) :
    SeqDeriv S (skeletonCompose Q M) (skeletonCompose Q (Function.update M i X)) := by
  let C := skeletonCompose Q (Function.update M i unitGraph)
  let R : Set (Fin C.card) := {v | Q.Adj (finSigmaFinEquiv.symm v).1 i}
  have e1 : GraphIso (skeletonCompose Q M) (contextPlug C R (M i)) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp)).trans
      (composeUpdateAsPlugIso Q M i (M i))
  have e2 : GraphIso (skeletonCompose Q (Function.update M i X)) (contextPlug C R X) :=
    composeUpdateAsPlugIso Q M i X
  exact ((d.plug C R).iso_left ⟨e1⟩).iso_right ⟨e2.symm⟩

public theorem SeqDeriv.compose {S : System} {n : ℕ} (Q : SimpleGraph (Fin n))
    {G H : Fin n → Graph} (hd : ∀ i : Fin n, SeqDeriv S (G i) (H i)) :
    SeqDeriv S (skeletonCompose Q G) (skeletonCompose Q H) := by
  have haux : ∀ k : ℕ, k ≤ n →
      SeqDeriv S (skeletonCompose Q G)
        (skeletonCompose Q (fun i : Fin n ↦ if i.1 < k then H i else G i)) := by
    intro k hk
    induction k with
    | zero =>
      have heq : (fun i : Fin n ↦ if i.1 < 0 then H i else G i) = G := by funext i; simp
      rw [heq]
      exact SeqDeriv.refl S _
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      let M : Fin n → Graph := fun i ↦ if i.1 < k then H i else G i
      have hMi : M idx = G idx := by simp [M, idx]
      have hupd : Function.update M idx (H idx) =
          fun i : Fin n ↦ if i.1 < k + 1 then H i else G i := by
        funext i
        by_cases h : i = idx
        · subst h; simp [idx]
        · have hne : i.1 ≠ k := fun heq ↦ h (Fin.ext heq)
          simp only [Function.update_of_ne h, M]
          by_cases hlt : i.1 < k
          · have hlt' : i.1 < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ i.1 < k + 1 := by omega
            simp [hlt, hlt']
      have hstep : SeqDeriv S (skeletonCompose Q M)
          (skeletonCompose Q (Function.update M idx (H idx))) :=
        SeqDeriv.compose_update Q M idx (hMi.symm ▸ hd idx)
      rw [hupd] at hstep
      exact (ih (Nat.le_of_succ_le hk)).trans hstep
  have hfin := haux n le_rfl
  have heq : (fun i : Fin n ↦ if i.1 < n then H i else G i) = H := by funext i; simp [i.isLt]
  rwa [heq] at hfin

/-- Every sequential step yields an open-deduction derivation. -/
public theorem SeqStep.to_derives {S : System} {G H : Graph} (hs : SeqStep S G H) :
    Derives S G H := by
  rcases hs with ⟨C, R, A, B, r, hr, hab, ⟨eGA⟩, ⟨eHB⟩⟩
  exact (OpenDerives.of_iso eGA).trans
    ((OpenDerives.plug C R (OpenDerives.of_step hr hab)).trans (OpenDerives.of_iso eHB.symm))

/-- Sequentialization equivalence (Remark `rem:DIseq`): `SeqDeriv S G H` holds iff
`Derives S G H`. -/
public theorem seqDeriv_iff_derives {S : System} {G H : Graph} :
    SeqDeriv S G H ↔ Derives S G H := by
  constructor
  · intro d
    induction d with
    | iso hGH =>
      rcases hGH with ⟨e⟩
      exact OpenDerives.of_iso e
    | snoc _ hs ih => exact ih.trans hs.to_derives
  · rintro ⟨d⟩
    induction d with
    | id G => exact SeqDeriv.refl S G
    | iso e => exact SeqDeriv.iso ⟨e⟩
    | step r hr hab => exact SeqDeriv.of_step hr hab
    | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | compose Q _ ih => exact SeqDeriv.compose Q ih

end

end Papers.arxiv_2012_01102
