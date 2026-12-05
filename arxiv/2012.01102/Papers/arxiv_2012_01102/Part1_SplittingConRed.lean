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

public import Papers.arxiv_2012_01102.Part1_SplittingPrimeB3

/-!
# Splitting Induction Steps: Tensor, Multi-Tensor, Context Reduction, Atom, and `ssdr` Case (b)

Provides the mutual-induction predicates on lexicographic graph size, the reduction of tensor and
multi-tensor splitting to prime splitting, the inductive steps for context reduction (`lem:conred`)
and atomic splitting (`lem:splitting:atom`), and the structural 3-way classification
`prime_ssdr_left_classify` for `ssdr` Case (b) in prime splitting (Section 6 / Appendix A of
Acclavio, Horne, and Straßburger 2022). All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### 1. Basic `GS` derivation and context combinators -/

/-- `SizeLT` is the lexicographic order on `ℕ × ℕ` matching `GraphSizeLT`. -/
abbrev SizeLT (s₁ s₂ : ℕ × ℕ) : Prop := Prod.Lex (· < ·) (· < ·) s₁ s₂

/-- Non-strict lexicographic order on `ℕ × ℕ`. -/
abbrev SizeLE (s₁ s₂ : ℕ × ℕ) : Prop := s₁ = s₂ ∨ SizeLT s₁ s₂

theorem sizeLT_iff_graphSizeLT {G H : Graph} :
    SizeLT (graphSize G) (graphSize H) ↔ GraphSizeLT G H := by
  change Prod.Lex (· < ·) (· < ·) (graphSize G) (graphSize H) ↔ GraphSizeLT G H
  rw [graphSize_def, graphSize_def, graphSizeLT_iff, Prod.lex_def]

theorem sizeLT_of_card_lt {G H : Graph} (h : G.card < H.card) :
    SizeLT (graphSize G) (graphSize H) :=
  sizeLT_iff_graphSizeLT.mpr (graphSizeLT_of_card_lt h)

theorem sizeLT_trans {s₁ s₂ s₃ : ℕ × ℕ} (h1 : SizeLT s₁ s₂) (h2 : SizeLT s₂ s₃) :
    SizeLT s₁ s₃ := by
  change Prod.Lex (· < ·) (· < ·) s₁ s₂ at h1
  change Prod.Lex (· < ·) (· < ·) s₂ s₃ at h2
  change Prod.Lex (· < ·) (· < ·) s₁ s₃
  rw [Prod.lex_def] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

theorem graphEquiv_symm {G H : Graph} (h : GraphEquiv G H) : GraphEquiv H G :=
  h.map (·.symm)

theorem proves_of_equiv {G H : Graph} (h : GraphEquiv G H) (hp : Proves GS G) : Proves GS H := by
  rcases h with ⟨e⟩; exact OpenProves.of_iso e hp

theorem derives_of_equiv_left {G' G H : Graph} (h : GraphEquiv G' G) (d : Derives GS G H) :
    Derives GS G' H := by
  rcases h with ⟨e⟩; exact (OpenDerives.of_iso e).trans d

theorem derives_of_equiv_right {G H H' : Graph} (d : Derives GS G H) (h : GraphEquiv H H') :
    Derives GS G H' := by
  rcases h with ⟨e⟩; exact d.trans (OpenDerives.of_iso e)

theorem derives_of_equiv {G H : Graph} (h : GraphEquiv G H) : Derives GS G H := by
  rcases h with ⟨e⟩; exact OpenDerives.of_iso e

theorem proves_unit : Proves GS unitGraph := OpenDerives.refl GS unitGraph

theorem proves_of_card_zero {G : Graph} (h : G.card = 0) : Proves GS G :=
  OpenProves.of_iso (isoEmptyOfCardZero h).symm proves_unit

theorem derives_compose_update {n : ℕ} (Q : SimpleGraph (Fin n)) (M : Fin n → Graph) (i : Fin n)
    {A B : Graph} (d : Derives GS A B) :
    Derives GS (skeletonCompose Q (Function.update M i A))
      (skeletonCompose Q (Function.update M i B)) :=
  OpenDerives.compose Q fun j ↦ by
    by_cases hj : j = i
    · subst hj
      exact derives_of_equiv_left ⟨FinVertexLabeledGraph.Iso.ofEq (Function.update_self j A M)⟩
        (derives_of_equiv_right d
          ⟨FinVertexLabeledGraph.Iso.ofEq (Function.update_self j B M).symm⟩)
    · exact derives_of_equiv ⟨FinVertexLabeledGraph.Iso.ofEq
        (by rw [Function.update_of_ne hj, Function.update_of_ne hj])⟩

/-- Nesting a proved context `C''[·]_{R''}` inside a proved context `C'[·]_{R'}` yields a single
proved context `(C'[C'']_{R'})[·]_{R₁₂}` preserving uniform plug derivations. -/
theorem context_nest {C' C'' : Graph} {R' : Set (Fin C'.card)} {R'' : Set (Fin C''.card)}
    (hC' : Proves GS C') (hC'' : Proves GS C'') :
    ∃ (C : Graph) (R : Set (Fin C.card)),
      Proves GS C ∧
      ∀ X : Graph, GraphEquiv (contextPlug C R X) (contextPlug C' R' (contextPlug C'' R'' X)) :=
  ⟨contextPlug C' R' C'', _, lem_context_two C' C'' R' hC' hC'',
    fun X ↦ ⟨(plugAssocIso C' C'' R' R'' X).symm⟩⟩

/-- Variant of `g↓` skipping a single empty fiber `j₀`. -/
theorem proves_g_down_skip_empty {k : ℕ} (Q : SimpleGraph (Fin k)) (K M : Fin k → Graph)
    (j₀ : Fin k) (hM : ∀ j : Fin k, j ≠ j₀ → 0 < (M j).card)
    (hP : ∀ j : Fin k, j ≠ j₀ → Proves GS (parGraph (K j) (M j))) :
    Proves GS (parGraph (skeletonCompose Qᶜ (Function.update K j₀ unitGraph))
      (skeletonCompose Q (Function.update M j₀ unitGraph))) := by
  let K' := Function.update K j₀ unitGraph
  let M' := Function.update M j₀ unitGraph
  have hM' : ∀ j : Fin k, j ≠ j₀ → 0 < (M' j).card := fun j hj ↦ by
    simp only [M', Function.update_of_ne hj]; exact hM j hj
  have hP' : ∀ j : Fin k, j ≠ j₀ → Proves GS (parGraph (K' j) (M' j)) := fun j hj ↦ by
    simp only [K', M', Function.update_of_ne hj]; exact hP j hj
  have d0 : Derives GS unitGraph (parGraph (K' j₀) (M' j₀)) := by
    rw [show K' j₀ = unitGraph from Function.update_self j₀ unitGraph K,
      show M' j₀ = unitGraph from Function.update_self j₀ unitGraph M]
    exact OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parEmpty unitGraph).symm
  exact derives_g_down_with_proves_other Q K' M' j₀ hM' d0 hP'

/-- Shared Case (e) derivation lifter: combines `C'[bigParGraph K']_{R'} ⊢ C`,
`⊢ K' j₀ ⅋ A j₀`, and `C''[W]_{R''} ⊢ Qᶜ(A') ⅋ Y'` (where `A' = (fun j ↦ K' j ⅋ A j)[j₀ := ∅]`)
into `C_new[W]_{R_new} ⊢ C ⅋ (Qᶜ(A) ⅋ Y')`. -/
theorem derives_lift_pdr_e {C Y' C' C'' W : Graph}
    {R' : Set (Fin C'.card)} {R'' : Set (Fin C''.card)}
    {k : ℕ} (Q : SimpleGraph (Fin k)) (A K' : Fin k → Graph) (j₀ : Fin k)
    (dC : Derives GS (contextPlug C' R' (bigParGraph K')) C)
    (hC' : Proves GS C') (hC'' : Proves GS C'')
    (h0 : Proves GS (parGraph (K' j₀) (A j₀)))
    (dW : Derives GS (contextPlug C'' R'' W)
      (parGraph (skeletonCompose Qᶜ (Function.update (fun j ↦ parGraph (K' j) (A j)) j₀ unitGraph))
        Y')) :
    ∃ (C_new : Graph) (R_new : Set (Fin C_new.card)),
      Derives GS (contextPlug C_new R_new W) (parGraph C (parGraph (skeletonCompose Qᶜ A) Y')) ∧
      Proves GS C_new := by
  obtain ⟨C_new, R_new, hCnew, hIso⟩ := context_nest hC' hC''
  refine ⟨C_new, R_new, ?_, hCnew⟩
  let KA : Fin k → Graph := fun j ↦ parGraph (K' j) (A j)
  have dPlug0 : Derives GS (skeletonCompose Qᶜ (Function.update KA j₀ unitGraph))
      (skeletonCompose Qᶜ KA) := by
    have hEq : Function.update KA j₀ (KA j₀) = KA := Function.update_eq_self j₀ KA
    exact derives_of_equiv_right (derives_compose_update Qᶜ KA j₀ h0)
      ⟨FinVertexLabeledGraph.Iso.ofEq (by rw [hEq])⟩
  have dPar : Derives GS (skeletonCompose Qᶜ KA) (parGraph (bigParGraph K') (skeletonCompose Qᶜ A))
    :=
    derives_compose_par Qᶜ K' A
  have dInner : Derives GS (contextPlug C'' R'' W)
      (parGraph (bigParGraph K') (parGraph (skeletonCompose Qᶜ A) Y')) :=
    dW.trans ((OpenDerives.par (dPlug0.trans dPar) (OpenDerives.refl GS Y')).trans
      (OpenDerives.of_iso FinVertexLabeledGraph.Iso.parAssoc))
  have dMid : Derives GS (contextPlug C' R' (contextPlug C'' R'' W))
      (parGraph (contextPlug C' R' (bigParGraph K')) (parGraph (skeletonCompose Qᶜ A) Y')) :=
    (OpenDerives.plug C' R' dInner).trans
      (derives_plug_par_right C' R' (bigParGraph K') (parGraph (skeletonCompose Qᶜ A) Y'))
  exact derives_of_equiv_left (hIso W)
    (dMid.trans (OpenDerives.par dC (OpenDerives.refl GS _)))

/-- Cons isomorphism for `bigTensGraph` on `Fin (n + 1)`. -/
noncomputable def bigTens_cons_iso {n : ℕ} (F : Fin (n + 1) → Graph) :
    GraphIso (bigTensGraph F) (tensGraph (F 0) (bigTensGraph (fun i : Fin n ↦ F i.succ))) := by
  classical
  let T : Graph :=
    FinVertexLabeledGraph.compose (⊤ : SimpleGraph (Fin n)) (fun i : Fin n ↦ F i.succ)
  let eL := FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin (n + 1))) F
  let eR := FinVertexLabeledGraph.tensIso (F 0) T
  let eTail := FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin n))
    (fun i : Fin n ↦ F i.succ)
  let f : (Σ i : Fin (n + 1), Fin (F i).card) → Fin (F 0).card ⊕ Fin T.card := fun x ↦
    Fin.cases (motive := fun i ↦ Fin (F i).card → _)
      (fun u ↦ .inl u)
      (fun j u ↦ .inr (eTail.symm ⟨j, u⟩))
      x.1 x.2
  let g : Fin (F 0).card ⊕ Fin T.card → (Σ i : Fin (n + 1), Fin (F i).card) := fun y ↦
    match y with
    | .inl u => ⟨0, u⟩
    | .inr v => ⟨(eTail v).1.succ, (eTail v).2⟩
  have hL : Function.LeftInverse g f := by
    rintro ⟨i, u⟩
    refine Fin.cases (motive := fun i ↦ ∀ u : Fin (F i).card, g (f ⟨i, u⟩) = ⟨i, u⟩)
      (fun u ↦ rfl) (fun j u ↦ ?_) i u
    change (⟨(eTail (eTail.symm ⟨j, u⟩)).1.succ, (eTail (eTail.symm ⟨j, u⟩)).2⟩ :
      Σ i : Fin (n + 1), Fin (F i).card) = ⟨j.succ, u⟩
    have h1 : eTail (eTail.symm ⟨j, u⟩) = ⟨j, u⟩ := eTail.apply_symm_apply _
    generalize h : eTail (eTail.symm ⟨j, u⟩) = p at h1 ⊢
    subst h1; rfl
  have hR : Function.RightInverse g f := by
    rintro (u | v)
    · rfl
    · change Sum.inr (eTail.symm (eTail v)) = Sum.inr v
      rw [eTail.symm_apply_apply]
  exact eL.trans ((LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
    (fun {x y} ↦ by
      rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          change (F 0).graph.Adj u v ↔ _
          simp
        | succ j' =>
          change True ↔ _
          simp [(Fin.succ_ne_zero j').symm]
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          change True ↔ _
          simp [Fin.succ_ne_zero]
        | succ j' =>
          change T.graph.Adj (eTail.symm ⟨i', u⟩) (eTail.symm ⟨j', v⟩) ↔ _
          rw [eTail.symm.map_adj_iff]
          by_cases hij : i' = j'
          · subst hij; simp
          · have hne : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_injective _ h)
            simp [hij, hne])
    (fun x ↦ by
      rcases x with ⟨i, u⟩
      induction i using Fin.cases with
      | zero => rfl
      | succ j' =>
        change T.label (eTail.symm ⟨j', u⟩) = _
        exact eTail.symm.map_label ⟨j', u⟩)).trans eR.symm)

/-- Cons isomorphism for `bigParGraph` on `Fin (n + 1)`. -/
noncomputable def bigPar_cons_iso {n : ℕ} (F : Fin (n + 1) → Graph) :
    GraphIso (bigParGraph F) (parGraph (F 0) (bigParGraph (fun i : Fin n ↦ F i.succ))) := by
  classical
  let T : Graph :=
    FinVertexLabeledGraph.compose (⊥ : SimpleGraph (Fin n)) (fun i : Fin n ↦ F i.succ)
  let eL := FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin (n + 1))) F
  let eR := FinVertexLabeledGraph.parIso (F 0) T
  let eTail := FinVertexLabeledGraph.composeIso (⊥ : SimpleGraph (Fin n))
    (fun i : Fin n ↦ F i.succ)
  let f : (Σ i : Fin (n + 1), Fin (F i).card) → Fin (F 0).card ⊕ Fin T.card := fun x ↦
    Fin.cases (motive := fun i ↦ Fin (F i).card → _)
      (fun u ↦ .inl u)
      (fun j u ↦ .inr (eTail.symm ⟨j, u⟩))
      x.1 x.2
  let g : Fin (F 0).card ⊕ Fin T.card → (Σ i : Fin (n + 1), Fin (F i).card) := fun y ↦
    match y with
    | .inl u => ⟨0, u⟩
    | .inr v => ⟨(eTail v).1.succ, (eTail v).2⟩
  have hL : Function.LeftInverse g f := by
    rintro ⟨i, u⟩
    refine Fin.cases (motive := fun i ↦ ∀ u : Fin (F i).card, g (f ⟨i, u⟩) = ⟨i, u⟩)
      (fun u ↦ rfl) (fun j u ↦ ?_) i u
    change (⟨(eTail (eTail.symm ⟨j, u⟩)).1.succ, (eTail (eTail.symm ⟨j, u⟩)).2⟩ :
      Σ i : Fin (n + 1), Fin (F i).card) = ⟨j.succ, u⟩
    have h1 : eTail (eTail.symm ⟨j, u⟩) = ⟨j, u⟩ := eTail.apply_symm_apply _
    generalize h : eTail (eTail.symm ⟨j, u⟩) = p at h1 ⊢
    subst h1; rfl
  have hR : Function.RightInverse g f := by
    rintro (u | v)
    · rfl
    · change Sum.inr (eTail.symm (eTail v)) = Sum.inr v
      rw [eTail.symm_apply_apply]
  exact eL.trans ((LabeledGraph.Iso.ofEquiv ⟨f, g, hL, hR⟩
    (fun {x y} ↦ by
      rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          change (F 0).graph.Adj u v ↔ _
          simp
        | succ j' =>
          change ((F 0).toLabeledGraph.par T.toLabeledGraph).graph.Adj (.inl u)
            (.inr (eTail.symm ⟨j', v⟩)) ↔ _
          simp [(Fin.succ_ne_zero j').symm]
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          change ((F 0).toLabeledGraph.par T.toLabeledGraph).graph.Adj
            (.inr (eTail.symm ⟨i', u⟩)) (.inl v) ↔ _
          simp [Fin.succ_ne_zero]
        | succ j' =>
          change T.graph.Adj (eTail.symm ⟨i', u⟩) (eTail.symm ⟨j', v⟩) ↔ _
          rw [eTail.symm.map_adj_iff]
          by_cases hij : i' = j'
          · subst hij; simp
          · have hne : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_injective _ h)
            simp [hij, hne])
    (fun x ↦ by
      rcases x with ⟨i, u⟩
      induction i using Fin.cases with
      | zero => rfl
      | succ j' =>
        change T.label (eTail.symm ⟨j', u⟩) = _
        exact eTail.symm.map_label ⟨j', u⟩)).trans eR.symm)

/-! ### 2. Mutual-induction predicates for Section 6 -/

/-- Prime-splitting induction statement at size `sz`. -/
@[expose] def SplitPrimePred (sz : ℕ × ℕ) : Prop :=
  ∀ {G : Graph} {n : ℕ}, 2 ≤ n → ∀ (P : SimpleGraph (Fin n)), P ≠ ⊥ →
    P.IsPrimeGraph → ∀ (M : Fin n → Graph), (∀ i, 0 < (M i).card) →
    graphSize (parGraph G (skeletonCompose P M)) = sz →
    Proves GS (parGraph G (skeletonCompose P M)) →
    (∃ (C : Graph) (R : Set (Fin C.card)) (K : Fin n → Graph),
      Derives GS (contextPlug C R (skeletonCompose Pᶜ K)) G ∧
      (∀ i, Proves GS (parGraph (K i) (M i))) ∧
      Proves GS C) ∨
    (∃ (C : Graph) (R : Set (Fin C.card)) (K_X K_Y : Graph) (i : Fin n),
      Derives GS (contextPlug C R (parGraph K_X K_Y)) G ∧
      Proves GS (parGraph K_X (M i)) ∧
      Proves GS (parGraph K_Y (skeletonCompose P (Function.update M i unitGraph))) ∧
      Proves GS C)

/-- Tensor-splitting induction statement at size `sz`. -/
@[expose] def SplitTensPred (sz : ℕ × ℕ) : Prop :=
  ∀ {G A B : Graph},
    graphSize (parGraph G (tensGraph A B)) = sz →
    Proves GS (parGraph G (tensGraph A B)) →
    ∃ (C : Graph) (R : Set (Fin C.card)) (K_A K_B : Graph),
      Derives GS (contextPlug C R (parGraph K_A K_B)) G ∧
      Proves GS (parGraph K_A A) ∧
      Proves GS (parGraph K_B B) ∧
      Proves GS C

/-- Multi-tensor-splitting induction statement at size `sz`. -/
@[expose] def SplitMultiTensPred (sz : ℕ × ℕ) : Prop :=
  ∀ {G : Graph} {n : ℕ} (A : Fin n → Graph), (∀ i, 0 < (A i).card) →
    graphSize (parGraph G (bigTensGraph A)) = sz →
    Proves GS (parGraph G (bigTensGraph A)) →
    ∃ (C : Graph) (R : Set (Fin C.card)) (K : Fin n → Graph),
      Derives GS (contextPlug C R (bigParGraph K)) G ∧
      (∀ i, Proves GS (parGraph (K i) (A i))) ∧
      Proves GS C

/-- Context-reduction induction statement at size `sz`. -/
@[expose] def ConRedPred (sz : ℕ × ℕ) : Prop :=
  ∀ {G A : Graph} {S : Set (Fin G.card)},
    graphSize (contextPlug G S A) = sz →
    Proves GS (contextPlug G S A) →
    ∃ (C : Graph) (R : Set (Fin C.card)) (K : Graph),
      (∀ X : Graph, Derives GS (contextPlug C R (parGraph K X)) (contextPlug G S X)) ∧
      Proves GS (parGraph K A) ∧
      Proves GS C

/-- Atomic-splitting induction statement at size `sz`. -/
@[expose] def SplitAtomPred (sz : ℕ × ℕ) : Prop :=
  ∀ {G : Graph} {a : Atom},
    graphSize (parGraph G (atomGraph a)) = sz →
    Proves GS (parGraph G (atomGraph a)) →
    ∃ (C : Graph) (R : Set (Fin C.card)),
      Derives GS (contextPlug C R (atomGraph (atomDual a))) G ∧
      Proves GS C

/-- Combined mutual-induction invariant at size `sz`. -/
@[expose] def SplitAllPred (sz : ℕ × ℕ) : Prop :=
  SplitPrimePred sz ∧ ConRedPred sz ∧ SplitAtomPred sz

/-! ### 3. Tensor & multi-tensor splitting from prime splitting -/

private theorem top_fin2_isPrime : (⊤ : SimpleGraph (Fin 2)).IsPrimeGraph := by
  intro M _
  by_cases hnu : M = Set.univ
  · exact Or.inl hnu
  · right
    intro a ha b hb
    by_contra hab
    apply hnu
    ext z
    fin_cases a <;> fin_cases b <;> fin_cases z <;> simp_all

private theorem top_fin2_ne_bot : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := by
  intro h
  have : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  rw [h] at this; exact this

/-- Tensor splitting at size `sz` follows directly from prime splitting at the same size `sz`. -/
theorem splitTens_of_splitPrime {sz : ℕ × ℕ} (hPrime : SplitPrimePred sz) : SplitTensPred sz := by
  intro G A B hsz hp
  by_cases hA : A.card = 0
  · refine ⟨unitGraph, ∅, unitGraph, G, ?_, ?_, ?_, proves_unit⟩
    · exact OpenDerives.of_iso
        ((FinVertexLabeledGraph.Iso.plugEmptySet unitGraph (parGraph unitGraph G)).trans
          ((FinVertexLabeledGraph.Iso.emptyPar (parGraph unitGraph G)).trans
            (FinVertexLabeledGraph.Iso.emptyPar G)))
    · exact proves_of_card_zero (by change 0 + A.card = 0; omega)
    · have eAB : GraphIso (tensGraph A B) B :=
        (FinVertexLabeledGraph.Iso.tensCongr (isoEmptyOfCardZero hA)
          (FinVertexLabeledGraph.Iso.refl B)).trans (FinVertexLabeledGraph.Iso.emptyTens B)
      exact OpenProves.of_iso
        (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl G) eAB) hp
  · by_cases hB : B.card = 0
    · refine ⟨unitGraph, ∅, G, unitGraph, ?_, ?_, ?_, proves_unit⟩
      · exact OpenDerives.of_iso
          ((FinVertexLabeledGraph.Iso.plugEmptySet unitGraph (parGraph G unitGraph)).trans
            ((FinVertexLabeledGraph.Iso.emptyPar (parGraph G unitGraph)).trans
              (FinVertexLabeledGraph.Iso.parEmpty G)))
      · have eAB : GraphIso (tensGraph A B) A :=
          (FinVertexLabeledGraph.Iso.tensCongr (FinVertexLabeledGraph.Iso.refl A)
            (isoEmptyOfCardZero hB)).trans (FinVertexLabeledGraph.Iso.tensEmpty A)
        exact OpenProves.of_iso
          (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl G) eAB) hp
      · exact proves_of_card_zero (by change 0 + B.card = 0; omega)
    · let M : Fin 2 → Graph := ![A, B]
      have hM : ∀ i : Fin 2, 0 < (M i).card := fun i ↦ by
        fin_cases i
        · exact Nat.pos_of_ne_zero hA
        · exact Nat.pos_of_ne_zero hB
      have eM : GraphIso (skeletonCompose (⊤ : SimpleGraph (Fin 2)) M) (tensGraph A B) :=
        FinVertexLabeledGraph.composeTopTwoIso M
      have ePar : GraphIso (parGraph G (skeletonCompose (⊤ : SimpleGraph (Fin 2)) M))
          (parGraph G (tensGraph A B)) :=
        FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl G) eM
      have hsz' : graphSize (parGraph G (skeletonCompose (⊤ : SimpleGraph (Fin 2)) M)) = sz :=
        (graphSize_eq_of_equiv ⟨ePar⟩).trans hsz
      have hp' : Proves GS (parGraph G (skeletonCompose (⊤ : SimpleGraph (Fin 2)) M)) :=
        OpenProves.of_iso ePar.symm hp
      rcases hPrime le_rfl (⊤ : SimpleGraph (Fin 2)) top_fin2_ne_bot top_fin2_isPrime M hM
          hsz' hp' with
        ⟨C, R, K, dG, hK, hC⟩ | ⟨C, R, K_X, K_Y, i, dG, hX, hY, hC⟩
      · have hTopC : (⊤ : SimpleGraph (Fin 2))ᶜ = ⊥ := compl_top
        have eK : GraphIso (parGraph (K 0) (K 1))
            (skeletonCompose (⊤ : SimpleGraph (Fin 2))ᶜ K) :=
          (FinVertexLabeledGraph.composeBotTwoIso K).symm.trans
            (FinVertexLabeledGraph.Iso.ofEq (by rw [hTopC]))
        exact ⟨C, R, K 0, K 1,
          (OpenDerives.plug C R (OpenDerives.of_iso eK)).trans dG, hK 0, hK 1, hC⟩
      · fin_cases i
        · have eUpd : GraphIso (skeletonCompose (⊤ : SimpleGraph (Fin 2))
              (Function.update M 0 unitGraph)) B :=
            (FinVertexLabeledGraph.composeTopTwoIso _).trans
              (FinVertexLabeledGraph.Iso.emptyTens B)
          exact ⟨C, R, K_X, K_Y, dG, hX,
            OpenProves.of_iso (FinVertexLabeledGraph.Iso.parCongr
              (FinVertexLabeledGraph.Iso.refl K_Y) eUpd) hY, hC⟩
        · have eUpd : GraphIso (skeletonCompose (⊤ : SimpleGraph (Fin 2))
              (Function.update M 1 unitGraph)) A :=
            (FinVertexLabeledGraph.composeTopTwoIso _).trans
              (FinVertexLabeledGraph.Iso.tensEmpty A)
          exact ⟨C, R, K_Y, K_X,
            (OpenDerives.plug C R (OpenDerives.of_iso FinVertexLabeledGraph.Iso.parComm)).trans dG,
            OpenProves.of_iso (FinVertexLabeledGraph.Iso.parCongr
              (FinVertexLabeledGraph.Iso.refl K_Y) eUpd) hY, hX, hC⟩

/-- Multi-tensor splitting at size `sz` follows by induction on `n` from tensor splitting at sizes
`≤ sz`. -/
theorem splitMultiTens_of_splitTens {sz : ℕ × ℕ}
    (hTens : ∀ sz', SizeLE sz' sz → SplitTensPred sz') : SplitMultiTensPred sz := by
  intro G n
  induction n generalizing G sz with
  | zero =>
    intro A _ _ hp
    have eBT : GraphIso (bigTensGraph A) unitGraph :=
      FinVertexLabeledGraph.composeZeroIso (⊤ : SimpleGraph (Fin 0)) A
    have hG : Proves GS G :=
      OpenProves.of_iso ((FinVertexLabeledGraph.Iso.parCongr
        (FinVertexLabeledGraph.Iso.refl G) eBT).trans (FinVertexLabeledGraph.Iso.parEmpty G)) hp
    refine ⟨G, ∅, Fin.elim0, ?_, fun i ↦ Fin.elim0 i, hG⟩
    exact OpenDerives.of_iso ((FinVertexLabeledGraph.Iso.plugCongr
      (FinVertexLabeledGraph.Iso.refl G)
      (FinVertexLabeledGraph.composeZeroIso (⊥ : SimpleGraph (Fin 0)) Fin.elim0)
      (fun _ ↦ Iff.rfl)).trans (FinVertexLabeledGraph.Iso.plugEmpty G ∅))
  | succ m ih =>
    intro A hA hsz hp
    cases m with
    | zero =>
      have eBT : GraphIso (bigTensGraph A) (A 0) :=
        FinVertexLabeledGraph.composeOneIso (⊤ : SimpleGraph (Fin 1)) A
      refine ⟨unitGraph, ∅, fun _ ↦ G, ?_, fun i ↦ ?_, proves_unit⟩
      · exact OpenDerives.of_iso
          ((FinVertexLabeledGraph.Iso.plugEmptySet unitGraph _).trans
            ((FinVertexLabeledGraph.Iso.emptyPar _).trans
              (FinVertexLabeledGraph.composeOneIso (⊥ : SimpleGraph (Fin 1)) (fun _ ↦ G))))
      · rw [Fin.eq_zero i]
        exact OpenProves.of_iso (FinVertexLabeledGraph.Iso.parCongr
          (FinVertexLabeledGraph.Iso.refl G) eBT) hp
    | succ m' =>
      let A' : Fin (m' + 1) → Graph := fun i ↦ A i.succ
      have hA' : ∀ i, 0 < (A' i).card := fun i ↦ hA i.succ
      have eCons : GraphIso (parGraph G (bigTensGraph A))
          (parGraph G (tensGraph (A 0) (bigTensGraph A'))) :=
        FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl G) (bigTens_cons_iso A)
      have hsz' : graphSize (parGraph G (tensGraph (A 0) (bigTensGraph A'))) = sz :=
        (graphSize_eq_of_equiv ⟨eCons.symm⟩).trans hsz
      obtain ⟨C', R', K0, K', dG', hK0, hK', hC'⟩ :=
        hTens sz (Or.inl rfl) hsz' (OpenProves.of_iso eCons hp)
      have hCardK' : K'.card ≤ G.card := by
        have h1 := derives_GS_card_le dG'
        change C'.card + (K0.card + K'.card) ≤ G.card at h1; omega
      have hCardTail : (bigTensGraph A').card < (bigTensGraph A).card := by
        have hEq := (bigTens_cons_iso A).card_eq
        change (bigTensGraph A).card = (A 0).card + (bigTensGraph A').card at hEq
        have h0 := hA 0; omega
      have hLt : SizeLT (graphSize (parGraph K' (bigTensGraph A'))) sz := by
        rw [← hsz]
        exact sizeLT_of_card_lt (by
          change K'.card + (bigTensGraph A').card < G.card + (bigTensGraph A).card; omega)
      have hTensSub : ∀ sz'', SizeLE sz'' (graphSize (parGraph K' (bigTensGraph A'))) →
          SplitTensPred sz'' := fun sz'' hle ↦
        hTens sz'' (Or.inr (by
          rcases hle with rfl | hlt'
          · exact hLt
          · exact sizeLT_trans hlt' hLt))
      obtain ⟨C'', R'', K_tail, dK', hKtail, hC''⟩ := ih hTensSub A' hA' rfl hK'
      obtain ⟨C, R, hC, hNest⟩ := context_nest hC' hC''
      let K : Fin (m' + 2) → Graph := Fin.cons K0 K_tail
      refine ⟨C, R, K, ?_, fun i ↦ Fin.cases hK0 hKtail i, hC⟩
      have eParCons : GraphIso (bigParGraph K) (parGraph K0 (bigParGraph K_tail)) :=
        bigPar_cons_iso K
      have dInner : Derives GS (contextPlug C'' R'' (bigParGraph K)) (parGraph K0 K') :=
        (OpenDerives.plug C'' R'' (OpenDerives.of_iso eParCons)).trans
          ((derives_plug_par_left C'' R'' K0 (bigParGraph K_tail)).trans
            (OpenDerives.par (OpenDerives.refl GS K0) dK'))
      exact derives_of_equiv_left (hNest (bigParGraph K))
        ((OpenDerives.plug C' R' dInner).trans dG')

/-! ### 4. Context reduction inductive step (`lem:conred`) -/

/-- Inductive step for Context Reduction (`lem:conred`): uses `SplitPrimePred sz` at the same size
`sz` and `ConRedPred` at strictly smaller sizes `< sz`. -/
theorem conRed_step {sz : ℕ × ℕ} (hPrime : SplitPrimePred sz)
    (hIH : ∀ sz', SizeLT sz' sz → ConRedPred sz') : ConRedPred sz := by
  intro G A S hsz hp
  by_cases hA0 : A.card = 0
  · refine ⟨G, S, unitGraph, fun X ↦ ?_, ?_, ?_⟩
    · exact OpenDerives.of_iso (FinVertexLabeledGraph.Iso.plugCongr
        (FinVertexLabeledGraph.Iso.refl G) (FinVertexLabeledGraph.Iso.emptyPar X) (fun _ ↦ Iff.rfl))
    · exact proves_of_card_zero (by change 0 + A.card = 0; omega)
    · exact OpenProves.of_iso ((FinVertexLabeledGraph.Iso.plugCongr
        (FinVertexLabeledGraph.Iso.refl G) (isoEmptyOfCardZero hA0) (fun _ ↦ Iff.rfl)).trans
        (FinVertexLabeledGraph.Iso.plugEmpty G S)) hp
  · by_cases hS : S.Nonempty
    · have hApos : 0 < A.card := Nat.pos_of_ne_zero hA0
      obtain ⟨G'', n, P, M, i₀, M₀', S₀', hn, hPne, hP, hM, ⟨eMi0⟩, hUnif⟩ :=
        contextPlug_decompose_for_conred G S A hApos hS
      have hAtA : GraphEquiv (contextPlug G S A) (parGraph G'' (skeletonCompose P M)) := by
        rcases hUnif A with ⟨e1⟩
        have eFam : ∀ j : Fin n, GraphIso
            (Function.update M i₀ (contextPlug M₀' S₀' A) j) (M j) := fun j ↦
          if hj : j = i₀ then
            (FinVertexLabeledGraph.Iso.ofEq (by rw [hj, Function.update_self])).trans
              (eMi0.symm.trans (FinVertexLabeledGraph.Iso.ofEq (by rw [hj])))
          else
            FinVertexLabeledGraph.Iso.ofEq (Function.update_of_ne hj _ M)
        exact ⟨e1.trans (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl G'')
          (FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl (G := P)) eFam))⟩
      rcases hAtA with ⟨eAtA⟩
      have hszP : graphSize (parGraph G'' (skeletonCompose P M)) = sz :=
        (graphSize_eq_of_equiv ⟨eAtA.symm⟩).trans hsz
      have hpP : Proves GS (parGraph G'' (skeletonCompose P M)) := OpenProves.of_iso eAtA hp
      have hExistsOther : ∃ j : Fin n, j ≠ i₀ := by
        by_cases h0 : i₀ = ⟨0, by omega⟩
        · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
          rw [h0] at heq; exact absurd (congrArg Fin.val heq) (by simp)
        · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
      rcases hPrime hn P hPne hP M hM hszP hpP with
        ⟨C', R', K_fam, dG'', hKfam, hC'⟩ | ⟨C', R', K_X, K_Y, i, dG'', hX, hY, hC'⟩
      · -- Case (A) of prime splitting
        let R_par : Set (Fin (parGraph (K_fam i₀) M₀').card) :=
          {v | ∃ c₂ : Fin M₀'.card, finSumFinEquiv.symm v = .inr c₂ ∧ c₂ ∈ S₀'}
        have hSubProves : Proves GS (contextPlug (parGraph (K_fam i₀) M₀') R_par A) :=
          OpenProves.of_iso ((FinVertexLabeledGraph.Iso.parCongr
            (FinVertexLabeledGraph.Iso.refl (K_fam i₀)) eMi0).trans
            (parPlugRightIso (K_fam i₀) M₀' S₀' A)) (hKfam i₀)
        have hLt : SizeLT (graphSize (contextPlug (parGraph (K_fam i₀) M₀') R_par A)) sz := by
          rw [← hszP]
          apply sizeLT_of_card_lt
          have h1 : (K_fam i₀).card ≤ G''.card := by
            have hle := derives_GS_card_le dG''
            change C'.card + ∑ j, (K_fam j).card ≤ G''.card at hle
            have hsing := Finset.single_le_sum (f := fun j ↦ (K_fam j).card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
            omega
          have h2 : (M i₀).card < (skeletonCompose P M).card := by
            rcases hExistsOther with ⟨j, hj⟩
            change (M i₀).card < ∑ k, (M k).card
            have hpair : (M i₀).card + (M j).card ≤ ∑ k, (M k).card := by
              have hsub : ({i₀, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum := Finset.sum_le_sum_of_subset (f := fun k ↦ (M k).card) hsub
              rw [Finset.sum_pair hj.symm] at hsum; exact hsum
            have hjpos := hM j; omega
          have h3 : (contextPlug M₀' S₀' A).card = (M i₀).card := eMi0.symm.card_eq
          change (K_fam i₀).card + M₀'.card + A.card < G''.card + (skeletonCompose P M).card
          change M₀'.card + A.card = (M i₀).card at h3
          omega
        obtain ⟨C'', R'', K, dSub, hKA, hC''⟩ := hIH _ hLt rfl hSubProves
        obtain ⟨C, R, hC, hNest⟩ := context_nest hC' hC''
        refine ⟨C, R, K, fun X ↦ ?_, hKA, hC⟩
        let MX := Function.update M i₀ (contextPlug M₀' S₀' X)
        have hMOther : ∀ j : Fin n, j ≠ i₀ → 0 < (MX j).card := fun j hj ↦ by
          simp only [MX, Function.update_of_ne hj]; exact hM j
        have hPOther : ∀ j : Fin n, j ≠ i₀ → Proves GS (parGraph (K_fam j) (MX j)) :=
          fun j hj ↦ by simp only [MX, Function.update_of_ne hj]; exact hKfam j
        have d0 : Derives GS (contextPlug C'' R'' (parGraph K X)) (parGraph (K_fam i₀) (MX i₀))
          := by
          simp only [MX, Function.update_self]
          exact (dSub X).trans (OpenDerives.of_iso (parPlugRightIso (K_fam i₀) M₀' S₀' X).symm)
        have dGdown : Derives GS (contextPlug C'' R'' (parGraph K X))
            (parGraph (skeletonCompose Pᶜ K_fam) (skeletonCompose P MX)) :=
          derives_g_down_with_proves_other P K_fam MX i₀ hMOther d0 hPOther
        have dMid : Derives GS (contextPlug C' R' (contextPlug C'' R'' (parGraph K X)))
            (parGraph G'' (skeletonCompose P MX)) :=
          (OpenDerives.plug C' R' dGdown).trans
            ((derives_plug_par_right C' R' (skeletonCompose Pᶜ K_fam) (skeletonCompose P MX)).trans
              (OpenDerives.par dG'' (OpenDerives.refl GS _)))
        exact derives_of_equiv_left (hNest (parGraph K X))
          (derives_of_equiv_right dMid (graphEquiv_symm (hUnif X)))
      · -- Case (B) of prime splitting
        by_cases hi : i = i₀
        · subst hi
          let R_par : Set (Fin (parGraph K_X M₀').card) :=
            {v | ∃ c₂ : Fin M₀'.card, finSumFinEquiv.symm v = .inr c₂ ∧ c₂ ∈ S₀'}
          have hSubProves : Proves GS (contextPlug (parGraph K_X M₀') R_par A) :=
            OpenProves.of_iso ((FinVertexLabeledGraph.Iso.parCongr
              (FinVertexLabeledGraph.Iso.refl K_X) eMi0).trans
              (parPlugRightIso K_X M₀' S₀' A)) hX
          have hLt : SizeLT (graphSize (contextPlug (parGraph K_X M₀') R_par A)) sz := by
            rw [← hszP]
            apply sizeLT_of_card_lt
            have h1 : K_X.card ≤ G''.card := by
              have hle := derives_GS_card_le dG''
              change C'.card + (K_X.card + K_Y.card) ≤ G''.card at hle; omega
            have h2 : (M i).card < (skeletonCompose P M).card := by
              rcases hExistsOther with ⟨j, hj⟩
              change (M i).card < ∑ k, (M k).card
              have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum := Finset.sum_le_sum_of_subset (f := fun k ↦ (M k).card) hsub
              rw [Finset.sum_pair hj.symm] at hsum
              have hjpos := hM j; omega
            have h3 : (contextPlug M₀' S₀' A).card = (M i).card := eMi0.symm.card_eq
            change K_X.card + M₀'.card + A.card < G''.card + (skeletonCompose P M).card
            change M₀'.card + A.card = (M i).card at h3
            omega
          obtain ⟨C'', R'', K, dSub, hKA, hC''⟩ := hIH _ hLt rfl hSubProves
          -- Build context `C_mid = K_Y ⅋ P(M[i := C''])` with hole inside `C''`!
          let C_base : Graph := skeletonCompose P (Function.update M i unitGraph)
          let R_base : Set (Fin C_base.card) := {v | P.Adj (finSigmaFinEquiv.symm v).1 i}
          let eMidPlug (Y : Graph) :=
            (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl K_Y)
              (composeUpdateAsPlugIso P M i Y)).trans
              (parPlugRightIso K_Y C_base R_base Y)
          have hCmid : Proves GS (parGraph K_Y (skeletonCompose P (Function.update M i C''))) :=
            hY.trans (OpenDerives.par (OpenDerives.refl GS K_Y)
              (derives_compose_update P M i hC''))
          let R_KY : Set (Fin (parGraph K_Y C_base).card) :=
            {v | ∃ c₂ : Fin C_base.card, finSumFinEquiv.symm v = .inr c₂ ∧ c₂ ∈ R_base}
          have hCinner : Proves GS (contextPlug (parGraph K_Y C_base) R_KY C'') :=
            OpenProves.of_iso (eMidPlug C'') hCmid
          obtain ⟨C_inner, R_inner, hCinner', hInnerIso⟩ :
              ∃ (C_inner : Graph) (R_inner : Set (Fin C_inner.card)),
                Proves GS C_inner ∧
                ∀ Y : Graph, GraphEquiv (contextPlug C_inner R_inner Y)
                  (contextPlug (parGraph K_Y C_base) R_KY (contextPlug C'' R'' Y)) :=
            ⟨contextPlug (parGraph K_Y C_base) R_KY C'', _, hCinner,
              fun Y ↦ ⟨(plugAssocIso (parGraph K_Y C_base) C'' R_KY R'' Y).symm⟩⟩
          obtain ⟨C, R, hC, hNest⟩ := context_nest hC' (R'' := R_inner) hCinner'
          refine ⟨C, R, K, fun X ↦ ?_, hKA, hC⟩
          have hToComp : GraphEquiv (contextPlug C_inner R_inner (parGraph K X))
              (parGraph K_Y (skeletonCompose P
                (Function.update M i (contextPlug C'' R'' (parGraph K X))))) := by
            rcases hInnerIso (parGraph K X) with ⟨e1⟩
            exact ⟨e1.trans (eMidPlug (contextPlug C'' R'' (parGraph K X))).symm⟩
          have dStep1 : Derives GS
              (parGraph K_Y (skeletonCompose P
                (Function.update M i (contextPlug C'' R'' (parGraph K X)))))
              (parGraph K_Y (skeletonCompose P
                (Function.update M i (parGraph K_X (contextPlug M₀' S₀' X))))) :=
            OpenDerives.par (OpenDerives.refl GS K_Y)
              (derives_compose_update P M i ((dSub X).trans
                (OpenDerives.of_iso (parPlugRightIso K_X M₀' S₀' X).symm)))
          have dStep2 : Derives GS
              (parGraph K_Y (skeletonCompose P
                (Function.update M i (parGraph K_X (contextPlug M₀' S₀' X)))))
              (parGraph (parGraph K_X K_Y)
                (skeletonCompose P (Function.update M i (contextPlug M₀' S₀' X)))) := by
            let MX := Function.update M i (contextPlug M₀' S₀' X)
            have hUpd : Function.update MX i (parGraph K_X (MX i)) =
                Function.update M i (parGraph K_X (contextPlug M₀' S₀' X)) := by
              funext j; by_cases hj : j = i <;> simp [MX, hj]
            have dPull : Derives GS (skeletonCompose P (Function.update M i
                (parGraph K_X (contextPlug M₀' S₀' X))))
                (parGraph K_X (skeletonCompose P MX)) :=
              derives_of_equiv_left
                ⟨FinVertexLabeledGraph.Iso.ofEq (congrArg (skeletonCompose P) hUpd.symm)⟩
                (derives_compose_update_par P MX i K_X)
            exact (OpenDerives.par (OpenDerives.refl GS K_Y) dPull).trans
              (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
                (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                  (FinVertexLabeledGraph.Iso.refl _))))
          have dFull : Derives GS (contextPlug C' R' (contextPlug C_inner R_inner (parGraph K X)))
              (parGraph G'' (skeletonCompose P (Function.update M i (contextPlug M₀' S₀' X)))) :=
            (OpenDerives.plug C' R'
              ((derives_of_equiv hToComp).trans (dStep1.trans dStep2))).trans
              ((derives_plug_par_right C' R' (parGraph K_X K_Y) _).trans
                (OpenDerives.par dG'' (OpenDerives.refl GS _)))
          exact derives_of_equiv_left (hNest (parGraph K X))
            (derives_of_equiv_right dFull (graphEquiv_symm (hUnif X)))
        · -- Subcase `i ≠ i₀`
          let M_i := Function.update M i unitGraph
          let C_sub : Graph := skeletonCompose P (Function.update M_i i₀ unitGraph)
          let R_sub : Set (Fin C_sub.card) := {v | P.Adj (finSigmaFinEquiv.symm v).1 i₀}
          obtain ⟨R_sub2, hSub⟩ : ∃ R_sub2 :
              Set (Fin (parGraph K_Y (contextPlug C_sub R_sub M₀')).card),
              ∀ X : Graph, GraphEquiv
                (parGraph K_Y (skeletonCompose P (Function.update M_i i₀ (contextPlug M₀' S₀' X))))
                (contextPlug (parGraph K_Y (contextPlug C_sub R_sub M₀')) R_sub2 X) :=
            ⟨_, fun X ↦
              ⟨(FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl K_Y)
                ((composeUpdateAsPlugIso P M_i i₀ (contextPlug M₀' S₀' X)).trans
                  (plugAssocIso C_sub M₀' R_sub S₀' X))).trans
                (parPlugRightIso K_Y (contextPlug C_sub R_sub M₀') _ X)⟩⟩
          have hAtA : GraphEquiv (parGraph K_Y (skeletonCompose P M_i))
              (parGraph K_Y (skeletonCompose P (Function.update M_i i₀ (contextPlug M₀' S₀' A))))
                := by
            have eFam : ∀ j : Fin n, GraphIso (M_i j)
                (Function.update M_i i₀ (contextPlug M₀' S₀' A) j) := fun j ↦
              if hj : j = i₀ then
                (FinVertexLabeledGraph.Iso.ofEq (by
                  simp only [M_i, hj, Function.update_of_ne (Ne.symm hi)])).trans
                  (eMi0.trans (FinVertexLabeledGraph.Iso.ofEq (by rw [hj, Function.update_self])))
              else
                FinVertexLabeledGraph.Iso.ofEq (Function.update_of_ne hj _ M_i).symm
            exact ⟨FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl K_Y)
              (FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl (G := P)) eFam)⟩
          have hSubProves : Proves GS
              (contextPlug (parGraph K_Y (contextPlug C_sub R_sub M₀')) R_sub2 A) :=
            proves_of_equiv (hSub A) (proves_of_equiv hAtA hY)
          have hLt : SizeLT
              (graphSize (contextPlug (parGraph K_Y (contextPlug C_sub R_sub M₀')) R_sub2 A))
              sz := by
            rw [← hszP]
            apply sizeLT_of_card_lt
            have hCardEq : (contextPlug (parGraph K_Y (contextPlug C_sub R_sub M₀')) R_sub2 A).card
                = (parGraph K_Y (skeletonCompose P M_i)).card := by
              rcases hAtA with ⟨e1⟩
              rcases hSub A with ⟨e2⟩
              exact (e2.symm.trans e1.symm).card_eq
            rw [hCardEq]
            have h1 : K_Y.card ≤ G''.card := by
              have hle := derives_GS_card_le dG''
              change C'.card + (K_X.card + K_Y.card) ≤ G''.card at hle; omega
            have h2 : (skeletonCompose P M_i).card < (skeletonCompose P M).card := by
              change ∑ j, (M_i j).card < ∑ j, (M j).card
              have hle : ∀ j ∈ Finset.univ, (M_i j).card ≤ (M j).card := fun j _ ↦ by
                dsimp only [M_i]
                by_cases hj : j = i
                · subst hj; rw [Function.update_self]; exact Nat.zero_le _
                · rw [Function.update_of_ne hj]
              refine Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, ?_⟩
              dsimp only [M_i]; rw [Function.update_self]; exact hM i
            change K_Y.card + (skeletonCompose P M_i).card < G''.card + (skeletonCompose P M).card
            omega
          obtain ⟨C'', R'', K, dSub, hKA, hC''⟩ := hIH _ hLt rfl hSubProves
          obtain ⟨C, R, hC, hNest⟩ := context_nest (R' := R') (R'' := R'') hC' hC''
          refine ⟨C, R, K, fun X ↦ ?_, hKA, hC⟩
          let MX := Function.update M i₀ (contextPlug M₀' S₀' X)
          have hSwap : Function.update M_i i₀ (contextPlug M₀' S₀' X) =
              Function.update MX i unitGraph := by
            funext j
            dsimp only [M_i, MX]
            by_cases hj : j = i
            · subst hj; rw [Function.update_of_ne hi, Function.update_self, Function.update_self]
            · by_cases hj0 : j = i₀
              · subst hj0
                rw [Function.update_self, Function.update_of_ne hj, Function.update_self]
              · rw [Function.update_of_ne hj0, Function.update_of_ne hj,
                  Function.update_of_ne hj, Function.update_of_ne hj0]
          have dToMX : Derives GS (contextPlug C'' R'' (parGraph K X))
              (parGraph (parGraph K_X K_Y) (skeletonCompose P MX)) := by
            have d1 : Derives GS (contextPlug C'' R'' (parGraph K X))
                (parGraph K_Y (skeletonCompose P (Function.update MX i unitGraph))) :=
              (derives_of_equiv_right (dSub X) (graphEquiv_symm (hSub X))).trans
                (OpenDerives.of_iso
                  (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl K_Y)
                    (FinVertexLabeledGraph.Iso.ofEq (by rw [hSwap]))))
            have hX' : Proves GS (parGraph K_X (MX i)) := by
              rw [show MX i = M i from Function.update_of_ne hi _ M]; exact hX
            have d2 : Derives GS (skeletonCompose P (Function.update MX i unitGraph))
                (parGraph K_X (skeletonCompose P MX)) :=
              (derives_compose_update P MX i hX').trans (derives_compose_update_par P MX i K_X)
            exact d1.trans ((OpenDerives.par (OpenDerives.refl GS K_Y) d2).trans
              (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
                (FinVertexLabeledGraph.Iso.parCongr FinVertexLabeledGraph.Iso.parComm
                  (FinVertexLabeledGraph.Iso.refl _)))))
          have dMid : Derives GS (contextPlug C' R' (contextPlug C'' R'' (parGraph K X)))
              (parGraph G'' (skeletonCompose P MX)) :=
            (OpenDerives.plug C' R' dToMX).trans
              ((derives_plug_par_right C' R' (parGraph K_X K_Y) (skeletonCompose P MX)).trans
                (OpenDerives.par dG'' (OpenDerives.refl GS _)))
          exact derives_of_equiv_left (hNest (parGraph K X))
            (derives_of_equiv_right dMid (graphEquiv_symm (hUnif X)))
    · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      subst hEmpty
      refine ⟨unitGraph, ∅, G, fun X ↦ ?_, ?_, proves_unit⟩
      · exact OpenDerives.of_iso
          ((FinVertexLabeledGraph.Iso.plugEmptySet unitGraph (parGraph G X)).trans
            ((FinVertexLabeledGraph.Iso.emptyPar (parGraph G X)).trans
              (FinVertexLabeledGraph.Iso.plugEmptySet G X).symm))
      · exact OpenProves.of_iso (FinVertexLabeledGraph.Iso.plugEmptySet G A) hp

/-! ### 5. Atomic splitting inductive step (`lem:splitting:atom`) -/

/-- Inductive step for Atomic Splitting (`lem:splitting:atom`): uses `SplitAllPred` strictly below
size `sz`. -/
theorem splitAtom_step {sz : ℕ × ℕ}
    (hIH : ∀ sz', SizeLT sz' sz → SplitAllPred sz') : SplitAtomPred sz := by
  intro G a hsz hp
  have hpos : (parGraph G (atomGraph a)).card ≠ 0 := by
    change G.card + 1 ≠ 0; omega
  rcases proves_GS_inv hp with h0 | ⟨H', hp', hstep, hlt⟩
  · exact absurd h0 hpos
  have hLtH' : SizeLT (graphSize H') sz := by
    rw [← hsz]; exact sizeLT_iff_graphSizeLT.mpr hlt
  rcases atom_step_classify hstep with hA | hC | hD | hE
  · -- Case (a): rule inside `G`
    rcases hA with ⟨G', hstepG, hEq⟩
    have hLt' : SizeLT (graphSize (parGraph G' (atomGraph a))) sz := by
      rwa [← graphSize_eq_of_equiv hEq]
    obtain ⟨C, R, dG', hC⟩ := (hIH _ hLt').2.2 rfl (proves_of_equiv hEq hp')
    exact ⟨C, R, dG'.trans hstepG.to_derives, hC⟩
  · -- Case (c): `ssdr` context absorption `H' ≃ G'[a]_{S'}`
    rcases hC with ⟨G', S', dG', hEq⟩
    have hLt' : SizeLT (graphSize (contextPlug G' S' (atomGraph a))) sz := by
      rwa [← graphSize_eq_of_equiv hEq]
    obtain ⟨C', R', K, dUnif, hKa, hC'⟩ := (hIH _ hLt').2.1 rfl (proves_of_equiv hEq hp')
    have hLtKa : SizeLT (graphSize (parGraph K (atomGraph a))) sz := by
      rw [← hsz]
      have h1 : GraphSizeLE (parGraph K (atomGraph a))
          (contextPlug C' R' (parGraph K (atomGraph a))) :=
        graphSizeLE_plug_right C' R' (parGraph K (atomGraph a))
      have h2 : GraphSizeLE (contextPlug C' R' (parGraph K (atomGraph a)))
          (contextPlug G' S' (atomGraph a)) := derives_GS_graphSizeLE (dUnif (atomGraph a))
      have h3 : GraphSizeLT (contextPlug G' S' (atomGraph a)) (parGraph G (atomGraph a)) :=
        (graphSizeLE_of_equiv (graphEquiv_symm hEq)).trans_lt hlt
      exact sizeLT_iff_graphSizeLT.mpr ((h1.trans h2).trans_lt h3)
    obtain ⟨C'', R'', dK, hC''⟩ := (hIH _ hLtKa).2.2 rfl hKa
    obtain ⟨C, R, hC, hNest⟩ := context_nest hC' hC''
    refine ⟨C, R, ?_, hC⟩
    have d1 : Derives GS (contextPlug C' R' (contextPlug C'' R'' (atomGraph (atomDual a))))
        (contextPlug C' R' (parGraph K unitGraph)) :=
      OpenDerives.plug C' R'
        (dK.trans (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.parEmpty K).symm))
    have d2 : Derives GS (contextPlug C' R' (parGraph K unitGraph)) G :=
      (dUnif unitGraph).trans
        ((OpenDerives.of_iso (FinVertexLabeledGraph.Iso.plugEmpty G' S')).trans dG')
    exact derives_of_equiv_left (hNest (atomGraph (atomDual a))) (d1.trans d2)
  · -- Case (d): `aidr` producing `a`
    rcases hD with ⟨C₀, hH'C0, hG⟩
    refine ⟨C₀, ∅, ?_, proves_of_equiv hH'C0 hp'⟩
    exact derives_of_equiv_right
      (OpenDerives.of_iso (FinVertexLabeledGraph.Iso.plugEmptySet C₀ (atomGraph (atomDual a))))
      (graphEquiv_symm hG)
  · -- Case (e): `pdr` with `Q(N) ≃ R_rest ⅋ a` and `(N i₀).card = 0`
    rcases hE with ⟨C, R_rest, k, Q, A, N, i₀, _, _, hApos, hNi0, hG, hQN, hH'⟩
    have hANpos : ∀ j : Fin k, 0 < (parGraph (A j) (N j)).card := fun j ↦ by
      change 0 < (A j).card + (N j).card; have := hApos j; omega
    have hLtMT : SizeLT
        (graphSize (parGraph C (bigTensGraph fun j ↦ parGraph (A j) (N j)))) sz := by
      rwa [← graphSize_eq_of_equiv hH']
    have hTensSub : ∀ sz', SizeLE sz'
        (graphSize (parGraph C (bigTensGraph fun j ↦ parGraph (A j) (N j)))) →
        SplitTensPred sz' := fun sz' hle ↦ by
      have hlt' : SizeLT sz' sz := by
        rcases hle with rfl | h1
        · exact hLtMT
        · exact sizeLT_trans h1 hLtMT
      exact @splitTens_of_splitPrime sz' (hIH sz' hlt').1
    obtain ⟨C', R', K', dC, hK', hC'⟩ :=
      splitMultiTens_of_splitTens hTensSub (fun j ↦ parGraph (A j) (N j)) hANpos rfl
        (proves_of_equiv hH' hp')
    let KA : Fin k → Graph := fun j ↦ parGraph (K' j) (A j)
    have hKApos : ∀ j : Fin k, j ≠ i₀ → 0 < (KA j).card := fun j _ ↦ by
      change 0 < (K' j).card + (A j).card; have := hApos j; omega
    have hKAP : ∀ j : Fin k, j ≠ i₀ → Proves GS (parGraph (N j) (KA j)) := fun j _ ↦
      OpenProves.of_iso (FinVertexLabeledGraph.Iso.parAssoc.symm.trans
        FinVertexLabeledGraph.Iso.parComm) (hK' j)
    have h0 : Proves GS (parGraph (K' i₀) (A i₀)) :=
      OpenProves.of_iso (FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl (K' i₀))
        ((FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl (A i₀))
          (isoEmptyOfCardZero hNi0)).trans (FinVertexLabeledGraph.Iso.parEmpty (A i₀)))) (hK' i₀)
    have hGdown : Proves GS (parGraph
        (skeletonCompose Qᶜ (Function.update KA i₀ unitGraph))
        (skeletonCompose Q (Function.update N i₀ unitGraph))) := by
      have h1 := proves_g_down_skip_empty Qᶜ N KA i₀ hKApos hKAP
      rw [compl_compl] at h1
      exact OpenProves.of_iso FinVertexLabeledGraph.Iso.parComm h1
    have hNupd : GraphEquiv (skeletonCompose Q (Function.update N i₀ unitGraph))
        (skeletonCompose Q N) := by
      refine ⟨FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl (G := Q)) fun j ↦ ?_⟩
      by_cases hj : j = i₀
      · subst hj
        exact (FinVertexLabeledGraph.Iso.ofEq (Function.update_self j unitGraph N)).trans
          (isoEmptyOfCardZero hNi0).symm
      · exact FinVertexLabeledGraph.Iso.ofEq (Function.update_of_ne hj unitGraph N)
    let QKA' : Graph := skeletonCompose Qᶜ (Function.update KA i₀ unitGraph)
    have hSubProves : Proves GS (parGraph (parGraph QKA' R_rest) (atomGraph a)) :=
      proves_of_equiv
        (by
          rcases hNupd with ⟨e1⟩; rcases hQN with ⟨e2⟩
          exact ⟨(FinVertexLabeledGraph.Iso.parCongr (FinVertexLabeledGraph.Iso.refl QKA')
            (e1.trans e2)).trans FinVertexLabeledGraph.Iso.parAssoc.symm⟩)
        hGdown
    have hLtSub : SizeLT (graphSize (parGraph (parGraph QKA' R_rest) (atomGraph a))) sz := by
      rw [← hsz]
      apply sizeLT_of_card_lt
      have hKsum : ∑ j : Fin k, (K' j).card ≤ C.card := by
        have hle := derives_GS_card_le dC
        change C'.card + ∑ j, (K' j).card ≤ C.card at hle; omega
      have hQKA' : QKA'.card + (A i₀).card ≤ (∑ j, (K' j).card) + ∑ j, (A j).card := by
        change (∑ j : Fin k, (Function.update KA i₀ unitGraph j).card) + (A i₀).card ≤ _
        have h1 : (∑ j : Fin k, (Function.update KA i₀ unitGraph j).card) + (KA i₀).card =
            ∑ j : Fin k, (KA j).card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ (fun j ↦ (KA j).card) (Finset.mem_univ i₀)]
          rw [Function.update_self, show unitGraph.card = 0 from rfl, zero_add, add_comm]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have h2 : ∑ j : Fin k, (KA j).card = (∑ j, (K' j).card) + ∑ j, (A j).card := by
          change ∑ j, ((K' j).card + (A j).card) = _; exact Finset.sum_add_distrib
        have h3 : (A i₀).card ≤ (KA i₀).card := by
          change (A i₀).card ≤ (K' i₀).card + (A i₀).card; omega
        omega
      have hGcard : G.card = C.card + ((∑ j, (A j).card) + R_rest.card) := by
        rcases hG with ⟨e⟩; exact e.card_eq
      have hA0 := hApos i₀
      change QKA'.card + R_rest.card + 1 < G.card + 1
      omega
    obtain ⟨C'', R'', dW, hC''⟩ := (hIH _ hLtSub).2.2 rfl hSubProves
    obtain ⟨C_new, R_new, dLift, hCnew⟩ :=
      derives_lift_pdr_e Q A K' i₀ dC hC' hC'' h0 dW
    exact ⟨C_new, R_new, derives_of_equiv_right dLift (graphEquiv_symm hG), hCnew⟩

end

end Papers.arxiv_2012_01102
