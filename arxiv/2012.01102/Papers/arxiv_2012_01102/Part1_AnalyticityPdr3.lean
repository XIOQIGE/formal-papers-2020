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

public import Papers.arxiv_2012_01102.Part1_AnalyticityPdr2

/-!
# Section 8: Inner `p↓` Multi-Child Right Elimination and Assembly

This module proves the multi-child right-branch elimination and exports `step_pdr_inner`.
-/

namespace Papers.arxiv_2012_01102

public section

/-! ### Private helpers for the multi-child right branch -/

private theorem pdr3_cast_adj {G₁ G₂ : Graph} (h : G₁ = G₂) (hc : Fin G₁.card = Fin G₂.card)
    (a b : Fin G₁.card) :
    G₂.toLabeledGraph.graph.Adj (cast hc a) (cast hc b) ↔ G₁.toLabeledGraph.graph.Adj a b := by
  subst h; rfl

private theorem pdr3_cast_label {G₁ G₂ : Graph} (h : G₁ = G₂) (hc : Fin G₁.card = Fin G₂.card)
    (a : Fin G₁.card) :
    G₂.toLabeledGraph.label (cast hc a) = G₁.toLabeledGraph.label a := by
  subst h; rfl

/-- Family indexed by `Fin (Kout.card + 1)` putting `G0` at `0` and `F (Kout.equivFin.symm b)` at
`b.succ`. -/
private noncomputable def pdr3_outFam {n : ℕ} (G0 : Graph) (F : Fin n → Graph)
    (Kout : Finset (Fin n)) : Fin (Kout.card + 1) → Graph :=
  Fin.cases G0 (fun b ↦ F (Kout.equivFin.symm b).1)

/-- Quotient skeleton on `Fin (Kout.card + 1)` contracting the interior `In` to `0` (represented
by `kIn₀`) and keeping `Kout` at `b.succ`. -/
private noncomputable def pdr3_outGraph {n : ℕ} (Q : SimpleGraph (Fin n))
    (Kout : Finset (Fin n)) (kIn₀ : Fin n) : SimpleGraph (Fin (Kout.card + 1)) where
  Adj a b :=
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => False
    | ⟨0, _⟩, ⟨b' + 1, hb⟩ => Qᶜ.Adj kIn₀ (Kout.equivFin.symm ⟨b', Nat.lt_of_succ_lt_succ hb⟩).1
    | ⟨a' + 1, ha⟩, ⟨0, _⟩ => Qᶜ.Adj (Kout.equivFin.symm ⟨a', Nat.lt_of_succ_lt_succ ha⟩).1 kIn₀
    | ⟨a' + 1, ha⟩, ⟨b' + 1, hb⟩ =>
      Qᶜ.Adj (Kout.equivFin.symm ⟨a', Nat.lt_of_succ_lt_succ ha⟩).1
        (Kout.equivFin.symm ⟨b', Nat.lt_of_succ_lt_succ hb⟩).1
  symm := ⟨fun {a b} hab ↦ by
    rcases a with ⟨_ | a', ha⟩ <;> rcases b with ⟨_ | b', hb⟩
    · exact hab
    · exact hab.symm
    · exact hab.symm
    · exact hab.symm⟩
  loopless := ⟨fun a ha ↦ by
    rcases a with ⟨_ | a', ha'⟩
    · exact ha
    · exact Qᶜ.loopless.irrefl _ ha⟩

/-- Unpacking `(r : Fin (Kout.card + 1)) × Fin (pdr3_outFam G0 F Kout r).card` without `cast`s. -/
private noncomputable def pdr3_outSigmaEquiv {n : ℕ} (G0 : Graph) (F : Fin n → Graph)
    (Kout : Finset (Fin n)) :
    ((r : Fin (Kout.card + 1)) × Fin (pdr3_outFam G0 F Kout r).card) ≃
      Fin G0.card ⊕ ((b : Fin Kout.card) × Fin (F (Kout.equivFin.symm b).1).card) where
  toFun p :=
    match p with
    | ⟨⟨0, _⟩, w⟩ => .inl w
    | ⟨⟨b' + 1, hb⟩, w⟩ => .inr ⟨⟨b', Nat.lt_of_succ_lt_succ hb⟩, w⟩
  invFun s :=
    match s with
    | .inl w => ⟨0, w⟩
    | .inr ⟨b, w⟩ => ⟨b.succ, w⟩
  left_inv p := by rcases p with ⟨⟨_ | b', hb⟩, w⟩ <;> rfl
  right_inv s := by rcases s with w | ⟨⟨b', hb⟩, w⟩ <;> rfl

/-- Underlying `Fin n` index of a partitioned index in
`((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card`. -/
private noncomputable def pdr3_partIdx {n M : ℕ} (Kj : Fin M → Finset (Fin n))
    (Kout : Finset (Fin n)) :
    (((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) → Fin n
  | .inl ⟨j, a⟩ => ((Kj j).equivFin.symm a).1
  | .inr b => (Kout.equivFin.symm b).1

/-- Partition bijection `((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card ≃ Fin Act.card`. -/
private noncomputable def pdr3_partEquiv {n M : ℕ} (Act : Finset (Fin n))
    (Kj : Fin M → Finset (Fin n)) (Kout : Finset (Fin n))
    (hKj_sub : ∀ j k, k ∈ Kj j → k ∈ Act)
    (hKj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ k, k ∈ Kj j₁ → k ∈ Kj j₂ → False)
    (hKout_iff : ∀ k, k ∈ Kout ↔ k ∈ Act ∧ ¬ ∃ j, k ∈ Kj j) :
    (((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) ≃ Fin Act.card := by
  classical
  let toAct : (((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) → Fin Act.card := fun x ↦
    match x with
    | .inl ⟨j, a⟩ => Act.equivFin ⟨((Kj j).equivFin.symm a).1,
      hKj_sub j _ ((Kj j).equivFin.symm a).2⟩
    | .inr b => Act.equivFin ⟨(Kout.equivFin.symm b).1,
      ((hKout_iff _).mp (Kout.equivFin.symm b).2).1⟩
  let invAct : Fin Act.card → (((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) := fun a ↦
    let k := (Act.equivFin.symm a).1
    if hIn : ∃ j : Fin M, k ∈ Kj j then
      .inl ⟨hIn.choose, (Kj hIn.choose).equivFin ⟨k, hIn.choose_spec⟩⟩
    else
      .inr (Kout.equivFin ⟨k, (hKout_iff k).mpr ⟨(Act.equivFin.symm a).2, hIn⟩⟩)
  refine ⟨toAct, invAct, ?_, ?_⟩
  · intro x
    rcases x with ⟨j, a⟩ | b
    · dsimp only [toAct, invAct]
      rw [Act.equivFin.symm_apply_apply]
      have hIn : ∃ j', ((Kj j).equivFin.symm a).1 ∈ Kj j' := ⟨j, ((Kj j).equivFin.symm a).2⟩
      simp only [hIn, ↓reduceDIte]
      have hjEq : hIn.choose = j := by
        by_contra hne
        exact hKj_disj _ _ hne _ hIn.choose_spec ((Kj j).equivFin.symm a).2
      congr 1
      apply Sigma.ext hjEq
      have hspec : ((Kj j).equivFin.symm a).1 ∈ Kj hIn.choose := hIn.choose_spec
      change HEq ((Kj hIn.choose).equivFin ⟨((Kj j).equivFin.symm a).1, hspec⟩) a
      revert hspec
      rw [hjEq]
      intro hspec
      refine heq_of_eq ?_
      have hsub : (⟨((Kj j).equivFin.symm a).1, hspec⟩ : ↥(Kj j)) = (Kj j).equivFin.symm a := rfl
      rw [hsub, (Kj j).equivFin.apply_symm_apply]
    · dsimp only [toAct, invAct]
      rw [Act.equivFin.symm_apply_apply]
      have hNotIn : ¬ ∃ j', (Kout.equivFin.symm b).1 ∈ Kj j' :=
        ((hKout_iff _).mp (Kout.equivFin.symm b).2).2
      simp only [hNotIn, ↓reduceDIte]
      congr 1
      have hsub : (⟨(Kout.equivFin.symm b).1, _⟩ : ↥Kout) = Kout.equivFin.symm b := rfl
      rw [hsub, Kout.equivFin.apply_symm_apply]
  · intro a
    dsimp only [toAct, invAct]
    by_cases hIn : ∃ j : Fin M, (Act.equivFin.symm a).1 ∈ Kj j
    · simp only [hIn, ↓reduceDIte]
      have hsub : (⟨((Kj hIn.choose).equivFin.symm ((Kj hIn.choose).equivFin
          ⟨(Act.equivFin.symm a).1, hIn.choose_spec⟩)).1,
          hKj_sub hIn.choose _ ((Kj hIn.choose).equivFin.symm _).2⟩ : ↥Act) =
            Act.equivFin.symm a := by
        apply Subtype.ext; rw [(Kj hIn.choose).equivFin.symm_apply_apply]
      rw [hsub, Act.equivFin.apply_symm_apply]
    · simp only [hIn, ↓reduceDIte]
      have hsub : (⟨(Kout.equivFin.symm (Kout.equivFin
          ⟨(Act.equivFin.symm a).1, (hKout_iff _).mpr ⟨(Act.equivFin.symm a).2, hIn⟩⟩)).1,
          ((hKout_iff _).mp (Kout.equivFin.symm _).2).1⟩ : ↥Act) = Act.equivFin.symm a := by
        apply Subtype.ext; rw [Kout.equivFin.symm_apply_apply]
      rw [hsub, Act.equivFin.apply_symm_apply]

private theorem pdr3_partEquiv_val {n M : ℕ} (Act : Finset (Fin n))
    (Kj : Fin M → Finset (Fin n)) (Kout : Finset (Fin n))
    (hKj_sub : ∀ j k, k ∈ Kj j → k ∈ Act)
    (hKj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ k, k ∈ Kj j₁ → k ∈ Kj j₂ → False)
    (hKout_iff : ∀ k, k ∈ Kout ↔ k ∈ Act ∧ ¬ ∃ j, k ∈ Kj j)
    (x : ((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) :
    (Act.equivFin.symm (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff x)).1 =
      pdr3_partIdx Kj Kout x := by
  rcases x with ⟨j, a⟩ | b
  · change (Act.equivFin.symm (Act.equivFin ⟨((Kj j).equivFin.symm a).1, _⟩)).1 = _
    rw [Act.equivFin.symm_apply_apply]; rfl
  · change (Act.equivFin.symm (Act.equivFin ⟨(Kout.equivFin.symm b).1, _⟩)).1 = _
    rw [Act.equivFin.symm_apply_apply]; rfl

/-- Distributing a sum of sigma types into a sigma over a sum type. -/
private def pdr3_sumSigmaEquiv.{u} {α β : Type*} (R : α ⊕ β → Type u) :
    (((a : α) × R (.inl a)) ⊕ ((b : β) × R (.inr b))) ≃
      ((x : α ⊕ β) × R x) where
  toFun
    | .inl ⟨a, pa⟩ => ⟨.inl a, pa⟩
    | .inr ⟨b, qb⟩ => ⟨.inr b, qb⟩
  invFun
    | ⟨.inl a, pa⟩ => .inl ⟨a, pa⟩
    | ⟨.inr b, qb⟩ => .inr ⟨b, qb⟩
  left_inv s := by rcases s with ⟨a, pa⟩ | ⟨b, qb⟩ <;> rfl
  right_inv s := by rcases s with ⟨a | b, p⟩ <;> rfl

/-- Generic nested-composition isomorphism flattening `skeletonCompose G_out Out_fam` onto
`skeletonCompose G_top (fun a ↦ F (Act.equivFin.symm a).1)`. Used for both `hIso_Act_F` and
`hIso_Mout`. -/
private noncomputable def pdr3_partition_compose_iso {n M : ℕ}
    (Act : Finset (Fin n)) (Kj : Fin M → Finset (Fin n)) (Kout : Finset (Fin n))
    (hKj_sub : ∀ j k, k ∈ Kj j → k ∈ Act)
    (hKj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ k, k ∈ Kj j₁ → k ∈ Kj j₂ → False)
    (hKout_iff : ∀ k, k ∈ Kout ↔ k ∈ Act ∧ ¬ ∃ j, k ∈ Kj j)
    (F : Fin n → Graph)
    (G_top : SimpleGraph (Fin Act.card))
    (G_out : SimpleGraph (Fin (Kout.card + 1)))
    (G_in : SimpleGraph (Fin M))
    (G_j : ∀ j : Fin M, SimpleGraph (Fin (Kj j).card))
    (hAdj_sameJ : ∀ j (a₁ a₂ : Fin (Kj j).card), a₁ ≠ a₂ →
      ((G_j j).Adj a₁ a₂ ↔
        G_top.Adj (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inl ⟨j, a₁⟩))
          (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inl ⟨j, a₂⟩))))
    (hAdj_diffJ : ∀ {j₁ j₂ : Fin M}, j₁ ≠ j₂ →
      ∀ (a₁ : Fin (Kj j₁).card) (a₂ : Fin (Kj j₂).card),
      (G_in.Adj j₁ j₂ ↔
        G_top.Adj (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inl ⟨j₁, a₁⟩))
          (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inl ⟨j₂, a₂⟩))))
    (hAdj_inOut : ∀ (j : Fin M) (a : Fin (Kj j).card) (b : Fin Kout.card),
      (G_out.Adj 0 b.succ ↔
        G_top.Adj (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inl ⟨j, a⟩))
          (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inr b))))
    (hAdj_outIn : ∀ (b : Fin Kout.card) (j : Fin M) (a : Fin (Kj j).card),
      (G_out.Adj b.succ 0 ↔
        G_top.Adj (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inr b))
          (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inl ⟨j, a⟩))))
    (hAdj_outOut : ∀ (b₁ b₂ : Fin Kout.card), b₁ ≠ b₂ →
      (G_out.Adj b₁.succ b₂.succ ↔
        G_top.Adj (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inr b₁))
          (pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff (.inr b₂)))) :
    let In_j : Fin M → Graph := fun j ↦
      skeletonCompose (G_j j) (fun a ↦ F ((Kj j).equivFin.symm a).1)
    let In_all : Graph := skeletonCompose G_in In_j
    let Out_fam : Fin (Kout.card + 1) → Graph := pdr3_outFam In_all F Kout
    GraphIso (skeletonCompose G_out Out_fam)
      (skeletonCompose G_top (fun a : Fin Act.card ↦ F (Act.equivFin.symm a).1)) := by
  intro In_j In_all Out_fam
  let eOut := SimpleGraph.FinVertexLabeledGraph.composeIso G_out Out_fam
  let eTop := SimpleGraph.FinVertexLabeledGraph.composeIso G_top
    (fun a : Fin Act.card ↦ F (Act.equivFin.symm a).1)
  let eIn := SimpleGraph.FinVertexLabeledGraph.composeIso G_in In_j
  let eIn_j : ∀ j : Fin M,
      (In_j j).toLabeledGraph.Iso (SimpleGraph.LabeledGraph.compose (G_j j)
        (fun a : Fin (Kj j).card ↦ (F ((Kj j).equivFin.symm a).1).toLabeledGraph)) :=
    fun j ↦ SimpleGraph.FinVertexLabeledGraph.composeIso (G_j j) _
  let eIdx := pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff
  have hVal : ∀ x, (Act.equivFin.symm (eIdx x)).1 = pdr3_partIdx Kj Kout x :=
    pdr3_partEquiv_val Act Kj Kout hKj_sub hKj_disj hKout_iff
  -- Equivalence from `Fin (skeletonCompose G_out Out_fam).card` to sigma over partitioned indices
  let eFlat : ((r : Fin (Kout.card + 1)) × Fin (Out_fam r).card) ≃
      ((x : ((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) ×
        Fin (F (pdr3_partIdx Kj Kout x)).card) :=
    (pdr3_outSigmaEquiv In_all F Kout).trans <|
      (Equiv.sumCongr
        (eIn.toEquiv.trans <|
          (Equiv.sigmaCongrRight fun j ↦ (eIn_j j).toEquiv).trans
          (Equiv.sigmaAssoc fun j (a : Fin (Kj j).card) ↦
            Fin (F ((Kj j).equivFin.symm a).1).card).symm)
        (Equiv.refl _)).trans
      (pdr3_sumSigmaEquiv fun x ↦ Fin (F (pdr3_partIdx Kj Kout x)).card)
  -- Sigma equivalence across `eIdx`
  let eSigma : ((x : ((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) ×
        Fin (F (pdr3_partIdx Kj Kout x)).card) ≃
      ((a : Fin Act.card) × Fin (F (Act.equivFin.symm a).1).card) :=
    Equiv.sigmaCongr eIdx fun x ↦ Equiv.cast (by rw [hVal x])
  let eqv := eOut.toEquiv.trans (eFlat.trans (eSigma.trans eTop.toEquiv.symm))
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv eqv ?_ ?_
  · intro u₀ v₀
    have hMain : ∀ p q : ((x : ((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) ×
          Fin (F (pdr3_partIdx Kj Kout x)).card),
        (skeletonCompose G_top (fun a : Fin Act.card ↦ F (Act.equivFin.symm a).1)).graph.Adj
          (eTop.symm (eSigma p)) (eTop.symm (eSigma q)) ↔
        (skeletonCompose G_out Out_fam).graph.Adj
          (eOut.symm (eFlat.symm p)) (eOut.symm (eFlat.symm q)) := by
      intro ⟨xp, wp⟩ ⟨xq, wq⟩
      rw [← eTop.map_adj_iff, eTop.apply_symm_apply, eTop.apply_symm_apply,
        ← eOut.map_adj_iff, eOut.apply_symm_apply, eOut.apply_symm_apply]
      rcases xp with ⟨j₁, a₁⟩ | b₁ <;> rcases xq with ⟨j₂, a₂⟩ | b₂
      · -- Both in `In`
        dsimp only [pdr3_partIdx] at wp wq
        change (SimpleGraph.LabeledGraph.compose G_top
            (fun a ↦ (F (Act.equivFin.symm a).1).toLabeledGraph)).graph.Adj
            ⟨eIdx (.inl ⟨j₁, a₁⟩), cast _ wp⟩ ⟨eIdx (.inl ⟨j₂, a₂⟩), cast _ wq⟩ ↔
          (SimpleGraph.LabeledGraph.compose G_out (fun r ↦ (Out_fam r).toLabeledGraph)).graph.Adj
            ⟨0, eIn.symm ⟨j₁, (eIn_j j₁).symm ⟨a₁, wp⟩⟩⟩
            ⟨0, eIn.symm ⟨j₂, (eIn_j j₂).symm ⟨a₂, wq⟩⟩⟩
        simp only [SimpleGraph.LabeledGraph.compose_adj, exists_prop, true_and, ne_eq,
          not_true_eq_false, false_and, or_false]
        change (_ ∨ _) ↔ In_all.graph.Adj (eIn.symm ⟨j₁, (eIn_j j₁).symm ⟨a₁, wp⟩⟩)
          (eIn.symm ⟨j₂, (eIn_j j₂).symm ⟨a₂, wq⟩⟩)
        rw [← eIn.map_adj_iff, eIn.apply_symm_apply, eIn.apply_symm_apply]
        simp only [SimpleGraph.LabeledGraph.compose_adj]
        by_cases hj : j₁ = j₂
        · subst hj
          simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
          rw [← (eIn_j j₁).map_adj_iff, (eIn_j j₁).apply_symm_apply, (eIn_j j₁).apply_symm_apply]
          simp only [SimpleGraph.LabeledGraph.compose_adj]
          by_cases ha : a₁ = a₂
          · subst ha
            simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
            exact pdr3_cast_adj (congrArg F (hVal (.inl ⟨j₁, a₁⟩)).symm) _ wp wq
          · have hne : eIdx (.inl ⟨j₁, a₁⟩) ≠ eIdx (.inl ⟨j₁, a₂⟩) := fun h ↦ by
              have h1 := eIdx.injective h
              have h2 := Sigma.ext_iff.mp (Sum.inl.inj h1)
              exact ha (eq_of_heq h2.2)
            simp only [ha, hne, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
            exact (hAdj_sameJ j₁ a₁ a₂ ha).symm
        · have hne : eIdx (.inl ⟨j₁, a₁⟩) ≠ eIdx (.inl ⟨j₂, a₂⟩) := fun h ↦ by
            have h1 := eIdx.injective h
            exact hj (congrArg Sigma.fst (Sum.inl.inj h1))
          simp only [hj, hne, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
          exact (hAdj_diffJ hj a₁ a₂).symm
      · -- `In` vs `Kout`
        dsimp only [pdr3_partIdx] at wp wq
        change (SimpleGraph.LabeledGraph.compose G_top
            (fun a ↦ (F (Act.equivFin.symm a).1).toLabeledGraph)).graph.Adj
            ⟨eIdx (.inl ⟨j₁, a₁⟩), cast _ wp⟩ ⟨eIdx (.inr b₂), cast _ wq⟩ ↔
          (SimpleGraph.LabeledGraph.compose G_out (fun r ↦ (Out_fam r).toLabeledGraph)).graph.Adj
            ⟨0, eIn.symm ⟨j₁, (eIn_j j₁).symm ⟨a₁, wp⟩⟩⟩ ⟨b₂.succ, wq⟩
        have hne1 : eIdx (.inl ⟨j₁, a₁⟩) ≠ eIdx (.inr b₂) :=
          fun h ↦ nomatch eIdx.injective h
        have hne2 : (0 : Fin (Kout.card + 1)) ≠ b₂.succ := (Fin.succ_ne_zero b₂).symm
        simp only [SimpleGraph.LabeledGraph.compose_adj, hne1, hne2, IsEmpty.exists_iff, false_or,
          ne_eq, not_false_eq_true, true_and]
        exact (hAdj_inOut j₁ a₁ b₂).symm
      · -- `Kout` vs `In`
        dsimp only [pdr3_partIdx] at wp wq
        change (SimpleGraph.LabeledGraph.compose G_top
            (fun a ↦ (F (Act.equivFin.symm a).1).toLabeledGraph)).graph.Adj
            ⟨eIdx (.inr b₁), cast _ wp⟩ ⟨eIdx (.inl ⟨j₂, a₂⟩), cast _ wq⟩ ↔
          (SimpleGraph.LabeledGraph.compose G_out (fun r ↦ (Out_fam r).toLabeledGraph)).graph.Adj
            ⟨b₁.succ, wp⟩ ⟨0, eIn.symm ⟨j₂, (eIn_j j₂).symm ⟨a₂, wq⟩⟩⟩
        have hne1 : eIdx (.inr b₁) ≠ eIdx (.inl ⟨j₂, a₂⟩) :=
          fun h ↦ nomatch eIdx.injective h
        have hne2 : b₁.succ ≠ (0 : Fin (Kout.card + 1)) := Fin.succ_ne_zero b₁
        simp only [SimpleGraph.LabeledGraph.compose_adj, hne1, hne2, IsEmpty.exists_iff, false_or,
          ne_eq, not_false_eq_true, true_and]
        exact (hAdj_outIn b₁ j₂ a₂).symm
      · -- Both in `Kout`
        dsimp only [pdr3_partIdx] at wp wq
        change (SimpleGraph.LabeledGraph.compose G_top
            (fun a ↦ (F (Act.equivFin.symm a).1).toLabeledGraph)).graph.Adj
            ⟨eIdx (.inr b₁), cast _ wp⟩ ⟨eIdx (.inr b₂), cast _ wq⟩ ↔
          (SimpleGraph.LabeledGraph.compose G_out (fun r ↦ (Out_fam r).toLabeledGraph)).graph.Adj
            ⟨b₁.succ, wp⟩ ⟨b₂.succ, wq⟩
        simp only [SimpleGraph.LabeledGraph.compose_adj]
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
          exact pdr3_cast_adj (congrArg F (hVal (.inr b₁)).symm) _ wp wq
        · have hne1 : eIdx (.inr b₁) ≠ eIdx (.inr b₂) :=
            fun h ↦ hb (Sum.inr.inj (eIdx.injective h))
          have hne2 : b₁.succ ≠ b₂.succ := fun h ↦ hb (Fin.succ_injective _ h)
          simp only [hne1, hne2, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
          exact (hAdj_outOut b₁ b₂ hb).symm
    have h := hMain (eFlat (eOut u₀)) (eFlat (eOut v₀))
    simp only [Equiv.symm_apply_apply, eOut.symm_apply_apply] at h
    exact h
  · intro u₀
    have hMain : ∀ p : ((x : ((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) ×
          Fin (F (pdr3_partIdx Kj Kout x)).card),
        (skeletonCompose G_top
          (fun a : Fin Act.card ↦ F (Act.equivFin.symm a).1)).toLabeledGraph.label
          (eTop.symm (eSigma p)) =
        (skeletonCompose G_out Out_fam).toLabeledGraph.label (eOut.symm (eFlat.symm p)) := by
      intro ⟨xp, wp⟩
      rw [← eTop.map_label, eTop.apply_symm_apply, ← eOut.map_label, eOut.apply_symm_apply]
      rcases xp with ⟨j, a⟩ | b
      · dsimp only [pdr3_partIdx] at wp
        change (F (Act.equivFin.symm (eIdx (.inl ⟨j, a⟩))).1).toLabeledGraph.label (cast _ wp) =
          In_all.toLabeledGraph.label (eIn.symm ⟨j, (eIn_j j).symm ⟨a, wp⟩⟩)
        rw [← eIn.map_label, eIn.apply_symm_apply]
        change _ = (In_j j).toLabeledGraph.label ((eIn_j j).symm ⟨a, wp⟩)
        rw [← (eIn_j j).map_label, (eIn_j j).apply_symm_apply]
        exact pdr3_cast_label (congrArg F (hVal (.inl ⟨j, a⟩)).symm) _ wp
      · dsimp only [pdr3_partIdx] at wp
        change (F (Act.equivFin.symm (eIdx (.inr b))).1).toLabeledGraph.label (cast _ wp) =
          (F (Kout.equivFin.symm b).1).toLabeledGraph.label wp
        exact pdr3_cast_label (congrArg F (hVal (.inr b)).symm) _ wp
    have h := hMain (eFlat (eOut u₀))
    simp only [Equiv.symm_apply_apply, eOut.symm_apply_apply] at h
    exact h

/-- Vertex equivalence `Fin N_in_raw.card ≃ (j : Fin M) × Fin (Nj j).card`. -/
private noncomputable def pdr3_ninEquiv {M : ℕ} (P : SimpleGraph (Fin M))
    (Nj : Fin M → Graph) (i₀ : Fin M) :
    let S_i0 : Finset (Fin M) := ({i₀} : Finset (Fin M))ᶜ
    let N_in_raw := parGraph (Nj i₀)
      (skeletonCompose (compose_subset_graph Pᶜᶜ S_i0)
        (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1))
    Fin N_in_raw.card ≃ ((j : Fin M) × Fin (Nj j).card) := by
  intro S_i0 N_in_raw
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso (Nj i₀)
    (skeletonCompose (compose_subset_graph Pᶜᶜ S_i0)
      (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1))
  let eRest := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Pᶜᶜ S_i0)
    (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1)
  have hmem : ∀ {j : Fin M}, j ≠ i₀ → j ∈ S_i0 := fun h ↦ by
    simp only [S_i0, Finset.mem_compl, Finset.mem_singleton]; exact h
  have hne : ∀ a : Fin S_i0.card, (S_i0.equivFin.symm a).1 ≠ i₀ := fun a ↦ by
    have hm := (S_i0.equivFin.symm a).2
    simp only [S_i0, Finset.mem_compl, Finset.mem_singleton] at hm
    exact hm
  let eMid : (Fin (Nj i₀).card ⊕ ((a : Fin S_i0.card) × Fin (Nj (S_i0.equivFin.symm a).1).card)) ≃
      ((j : Fin M) × Fin (Nj j).card) :=
    { toFun := fun s ↦
        match s with
        | .inl x => ⟨i₀, x⟩
        | .inr ⟨a, x⟩ => ⟨(S_i0.equivFin.symm a).1, x⟩
      invFun := fun ⟨j, x⟩ ↦
        if hj : j = i₀ then .inl (hj ▸ x)
        else .inr ⟨S_i0.equivFin ⟨j, hmem hj⟩,
          cast (by rw [S_i0.equivFin.symm_apply_apply]) x⟩
      left_inv := fun s ↦ by
        rcases s with x | ⟨a, x⟩
        · simp only [↓reduceDIte]
        · have hne' := hne a
          simp only [hne', ↓reduceDIte]
          congr 1
          apply Sigma.ext
          · dsimp only
            have hsub : (⟨(S_i0.equivFin.symm a).1, hmem hne'⟩ : ↥S_i0) = S_i0.equivFin.symm a :=
              rfl
            rw [hsub, S_i0.equivFin.apply_symm_apply]
          · exact cast_heq _ _
      right_inv := fun ⟨j, x⟩ ↦ by
        by_cases hj : j = i₀
        · subst hj; simp only [↓reduceDIte]
        · simp only [hj, ↓reduceDIte]
          apply Sigma.ext
          · dsimp only; rw [S_i0.equivFin.symm_apply_apply]
          · exact cast_heq _ _ }
  exact ePar.toEquiv.trans ((Equiv.sumCongr (Equiv.refl _) eRest.toEquiv).trans eMid)

/-- `pdr3_ninEquiv.symm` on fiber `i₀`. -/
private theorem pdr3_ninEquiv_symm_self {M : ℕ} (P : SimpleGraph (Fin M))
    (Nj : Fin M → Graph) (i₀ : Fin M) (z : Fin (Nj i₀).card) :
    (pdr3_ninEquiv P Nj i₀).symm ⟨i₀, z⟩ =
      (SimpleGraph.FinVertexLabeledGraph.parIso (Nj i₀)
        (skeletonCompose (compose_subset_graph Pᶜᶜ ({i₀} : Finset (Fin M))ᶜ)
          (fun a : Fin ({i₀} : Finset (Fin M))ᶜ.card ↦
            Nj (({i₀} : Finset (Fin M))ᶜ.equivFin.symm a).1))).symm (.inl z) := by
  apply (pdr3_ninEquiv P Nj i₀).injective
  rw [Equiv.apply_symm_apply]
  symm
  dsimp only [pdr3_ninEquiv, Equiv.trans_apply, Equiv.sumCongr_apply]
  rw [SimpleGraph.LabeledGraph.Iso.coe_toEquiv, SimpleGraph.LabeledGraph.Iso.apply_symm_apply]
  rfl

/-- `pdr3_ninEquiv.symm` on a fiber `j ≠ i₀`. -/
private theorem pdr3_ninEquiv_symm_ne {M : ℕ} (P : SimpleGraph (Fin M))
    (Nj : Fin M → Graph) (i₀ : Fin M) {j : Fin M} (hj : j ≠ i₀) (z : Fin (Nj j).card) :
    let S_i0 : Finset (Fin M) := ({i₀} : Finset (Fin M))ᶜ
    let hmem : j ∈ S_i0 := by simp only [S_i0, Finset.mem_compl, Finset.mem_singleton]; exact hj
    (pdr3_ninEquiv P Nj i₀).symm ⟨j, z⟩ =
      (SimpleGraph.FinVertexLabeledGraph.parIso (Nj i₀)
        (skeletonCompose (compose_subset_graph Pᶜᶜ S_i0)
          (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1))).symm
        (.inr ((SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Pᶜᶜ S_i0)
          (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1)).symm
          ⟨S_i0.equivFin ⟨j, hmem⟩, cast (by rw [S_i0.equivFin.symm_apply_apply]) z⟩)) := by
  intro S_i0 hmem
  apply (pdr3_ninEquiv P Nj i₀).injective
  rw [Equiv.apply_symm_apply]
  symm
  dsimp only [pdr3_ninEquiv, S_i0, Equiv.trans_apply, Equiv.sumCongr_apply]
  rw [SimpleGraph.LabeledGraph.Iso.coe_toEquiv, SimpleGraph.LabeledGraph.Iso.apply_symm_apply,
    Equiv.sumCongr_apply, Sum.map_inr, SimpleGraph.LabeledGraph.Iso.coe_toEquiv,
    SimpleGraph.LabeledGraph.Iso.apply_symm_apply]
  apply Sigma.ext
  · change (S_i0.equivFin.symm (S_i0.equivFin ⟨j, hmem⟩)).1 = j
    rw [S_i0.equivFin.symm_apply_apply]
  · exact cast_heq _ _

/-- Equivalence flattening `(r : Fin (Kout.card + 1)) × Fin (N_out r).card` to the partitioned
sigma type over `((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card`. -/
private noncomputable def pdr3_noutFlatEquiv {n M : ℕ} (Q : SimpleGraph (Fin n))
    (N₁ : Fin n → Graph) (P : SimpleGraph (Fin M)) (i₀ : Fin M)
    (Kj : Fin M → Finset (Fin n)) (Kout : Finset (Fin n)) :
    let S_i0 : Finset (Fin M) := ({i₀} : Finset (Fin M))ᶜ
    let Nj : Fin M → Graph := fun j ↦
      skeletonCompose (compose_subset_graph Q (Kj j))
        (fun a : Fin (Kj j).card ↦ N₁ ((Kj j).equivFin.symm a).1)
    let N_in_raw := parGraph (Nj i₀)
      (skeletonCompose (compose_subset_graph Pᶜᶜ S_i0)
        (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1))
    let N_out := pdr3_outFam N_in_raw N₁ Kout
    ((r : Fin (Kout.card + 1)) × Fin (N_out r).card) ≃
      ((x : ((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) ×
        Fin (N₁ (pdr3_partIdx Kj Kout x)).card) := by
  intro S_i0 Nj N_in_raw N_out
  let eNj : ∀ j : Fin M,
      (Nj j).toLabeledGraph.Iso (SimpleGraph.LabeledGraph.compose (compose_subset_graph Q (Kj j))
        (fun a : Fin (Kj j).card ↦ (N₁ ((Kj j).equivFin.symm a).1).toLabeledGraph)) :=
    fun j ↦ SimpleGraph.FinVertexLabeledGraph.composeIso _ _
  exact (pdr3_outSigmaEquiv N_in_raw N₁ Kout).trans <|
    (Equiv.sumCongr
      ((pdr3_ninEquiv P Nj i₀).trans <|
        (Equiv.sigmaCongrRight fun j ↦ (eNj j).toEquiv).trans
        (Equiv.sigmaAssoc fun j (a : Fin (Kj j).card) ↦
          Fin (N₁ ((Kj j).equivFin.symm a).1).card).symm)
      (Equiv.refl _)).trans
    (pdr3_sumSigmaEquiv fun x ↦ Fin (N₁ (pdr3_partIdx Kj Kout x)).card)

/-- Equivalence from the partitioned sigma over `((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card`
to `(k : Fin n) × Fin (N₁ k).card`. -/
private noncomputable def pdr3_partToREquiv {n M : ℕ} (N₁ : Fin n → Graph)
    (Act : Finset (Fin n)) (hAct_iff : ∀ k, k ∈ Act ↔ 0 < (N₁ k).card)
    (Kj : Fin M → Finset (Fin n))
    (hKj_sub : ∀ j k, k ∈ Kj j → k ∈ Act)
    (hKj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ k, k ∈ Kj j₁ → k ∈ Kj j₂ → False)
    (Kout : Finset (Fin n)) (hKout_iff : ∀ k, k ∈ Kout ↔ k ∈ Act ∧ ¬ ∃ j, k ∈ Kj j) :
    ((x : ((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) ×
        Fin (N₁ (pdr3_partIdx Kj Kout x)).card) ≃
      ((k : Fin n) × Fin (N₁ k).card) := by
  let eIdx := pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff
  have hVal : ∀ x, (Act.equivFin.symm (eIdx x)).1 = pdr3_partIdx Kj Kout x :=
    pdr3_partEquiv_val Act Kj Kout hKj_sub hKj_disj hKout_iff
  exact
    { toFun := fun ⟨x, w⟩ ↦ ⟨pdr3_partIdx Kj Kout x, w⟩
      invFun := fun ⟨k, w⟩ ↦
        let a := Act.equivFin ⟨k, (hAct_iff k).mpr (Fin.pos w)⟩
        let x := eIdx.symm a
        ⟨x, cast (by rw [← hVal x, eIdx.apply_symm_apply, Act.equivFin.symm_apply_apply]) w⟩
      left_inv := fun ⟨x, w⟩ ↦ by
        have ha : Act.equivFin ⟨pdr3_partIdx Kj Kout x, (hAct_iff _).mpr (Fin.pos w)⟩ = eIdx x := by
          apply Act.equivFin.symm.injective
          rw [Act.equivFin.symm_apply_apply]
          exact Subtype.ext (hVal x).symm
        apply Sigma.ext
        · dsimp only; rw [ha, eIdx.symm_apply_apply]
        · exact cast_heq _ _
      right_inv := fun ⟨k, w⟩ ↦ by
        apply Sigma.ext
        · dsimp only; rw [← hVal, eIdx.apply_symm_apply, Act.equivFin.symm_apply_apply]
        · exact cast_heq _ _ }

/-- Interior-interior adjacency equivalence for `pdr3_nout_iso`. -/
private theorem pdr3_nout_adj_inIn {n M : ℕ} (Q : SimpleGraph (Fin n))
    (N₁ : Fin n → Graph) (P : SimpleGraph (Fin M)) (i₀ : Fin M)
    (Kj : Fin M → Finset (Fin n))
    (hKj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ k, k ∈ Kj j₁ → k ∈ Kj j₂ → False)
    (hQ_cross : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → ∀ k₁ ∈ Kj j₁, ∀ k₂ ∈ Kj j₂,
      Q.Adj k₁ k₂ ↔ P.Adj j₁ j₂)
    (j₁ : Fin M) (a₁ : Fin (Kj j₁).card) (wp : Fin (N₁ ((Kj j₁).equivFin.symm a₁).1).card)
    (j₂ : Fin M) (a₂ : Fin (Kj j₂).card) (wq : Fin (N₁ ((Kj j₂).equivFin.symm a₂).1).card) :
    let S_i0 : Finset (Fin M) := ({i₀} : Finset (Fin M))ᶜ
    let Nj : Fin M → Graph := fun j ↦
      skeletonCompose (compose_subset_graph Q (Kj j))
        (fun a : Fin (Kj j).card ↦ N₁ ((Kj j).equivFin.symm a).1)
    let N_in_raw := parGraph (Nj i₀)
      (skeletonCompose (compose_subset_graph Pᶜᶜ S_i0)
        (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1))
    let eNj : ∀ j : Fin M,
        (Nj j).toLabeledGraph.Iso (SimpleGraph.LabeledGraph.compose (compose_subset_graph Q (Kj j))
          (fun a : Fin (Kj j).card ↦ (N₁ ((Kj j).equivFin.symm a).1).toLabeledGraph)) :=
      fun _ ↦ SimpleGraph.FinVertexLabeledGraph.composeIso _ _
    let k₁ := ((Kj j₁).equivFin.symm a₁).1
    let k₂ := ((Kj j₂).equivFin.symm a₂).1
    ((SimpleGraph.LabeledGraph.compose Q (fun k ↦ (N₁ k).toLabeledGraph)).graph.Adj
        ⟨k₁, wp⟩ ⟨k₂, wq⟩ ∧
      ¬ ((k₁ ∈ Kj i₀ ∧ (∃ j, k₂ ∈ Kj j) ∧ k₂ ∉ Kj i₀) ∨
        (((∃ j, k₁ ∈ Kj j) ∧ k₁ ∉ Kj i₀) ∧ k₂ ∈ Kj i₀))) ↔
      N_in_raw.graph.Adj
        ((pdr3_ninEquiv P Nj i₀).symm ⟨j₁, (eNj j₁).symm ⟨a₁, wp⟩⟩)
        ((pdr3_ninEquiv P Nj i₀).symm ⟨j₂, (eNj j₂).symm ⟨a₂, wq⟩⟩) := by
  intro S_i0 Nj N_in_raw eNj k₁ k₂
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso (Nj i₀)
    (skeletonCompose (compose_subset_graph Pᶜᶜ S_i0)
      (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1))
  let eRest := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Pᶜᶜ S_i0)
    (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1)
  have hmem_Si0 : ∀ {j : Fin M}, j ≠ i₀ → j ∈ S_i0 := fun h ↦ by
    simp only [S_i0, Finset.mem_compl, Finset.mem_singleton]; exact h
  have hk₁ : k₁ ∈ Kj j₁ := ((Kj j₁).equivFin.symm a₁).2
  have hk₂ : k₂ ∈ Kj j₂ := ((Kj j₂).equivFin.symm a₂).2
  have hk₁I0 : k₁ ∈ Kj i₀ ↔ j₁ = i₀ :=
    ⟨fun h ↦ by by_contra hne; exact hKj_disj j₁ i₀ hne k₁ hk₁ h, fun h ↦ h ▸ hk₁⟩
  have hk₂I0 : k₂ ∈ Kj i₀ ↔ j₂ = i₀ :=
    ⟨fun h ↦ by by_contra hne; exact hKj_disj j₂ i₀ hne k₂ hk₂ h, fun h ↦ h ▸ hk₂⟩
  by_cases hj₁ : j₁ = i₀ <;> by_cases hj₂ : j₂ = i₀
  · subst j₁; subst j₂
    simp only [hk₁I0, hk₂I0, not_true_eq_false, and_false, or_self, not_false_eq_true, and_true,
      pdr3_ninEquiv_symm_self]
    rw [← ePar.map_adj_iff, ePar.apply_symm_apply, ePar.apply_symm_apply,
      SimpleGraph.LabeledGraph.par_adj_inl, ← (eNj i₀).map_adj_iff,
      (eNj i₀).apply_symm_apply, (eNj i₀).apply_symm_apply]
    simp only [SimpleGraph.LabeledGraph.compose_adj, compose_subset_graph_adj]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [k₁, k₂, exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    · have hk : k₁ ≠ k₂ := fun h ↦ ha ((Kj i₀).equivFin.symm.injective (Subtype.ext h))
      simp only [ha, hk, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
      rfl
  · subst j₁
    have hEx₂ : ∃ j, k₂ ∈ Kj j := ⟨j₂, hk₂⟩
    simp only [hk₁I0, hk₂I0, hj₂, hEx₂, not_false_eq_true, and_self, true_or, not_true_eq_false,
      and_false, pdr3_ninEquiv_symm_self, pdr3_ninEquiv_symm_ne P Nj i₀ hj₂]
    rw [← ePar.map_adj_iff, ePar.apply_symm_apply, ePar.apply_symm_apply]
    exact iff_of_false id (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
  · subst j₂
    have hEx₁ : ∃ j, k₁ ∈ Kj j := ⟨j₁, hk₁⟩
    simp only [hk₁I0, hk₂I0, hj₁, hEx₁, not_false_eq_true, and_self, or_true, not_true_eq_false,
      and_false, pdr3_ninEquiv_symm_self, pdr3_ninEquiv_symm_ne P Nj i₀ hj₁]
    rw [← ePar.map_adj_iff, ePar.apply_symm_apply, ePar.apply_symm_apply]
    exact iff_of_false id (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
  · simp only [hk₁I0, hk₂I0, hj₁, hj₂, false_and, and_false, or_self, not_false_eq_true, and_true,
      pdr3_ninEquiv_symm_ne P Nj i₀ hj₁, pdr3_ninEquiv_symm_ne P Nj i₀ hj₂]
    rw [← ePar.map_adj_iff, ePar.apply_symm_apply, ePar.apply_symm_apply,
      SimpleGraph.LabeledGraph.par_adj_inr, ← eRest.map_adj_iff, eRest.apply_symm_apply,
      eRest.apply_symm_apply]
    simp only [SimpleGraph.LabeledGraph.compose_adj, compose_subset_graph_adj]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      have hEqJ : (S_i0.equivFin.symm (S_i0.equivFin ⟨j₁, hmem_Si0 hj₁⟩)).1 = j₁ := by
        rw [S_i0.equivFin.symm_apply_apply]
      rw [pdr3_cast_adj (congrArg Nj hEqJ.symm), ← (eNj j₁).map_adj_iff,
        (eNj j₁).apply_symm_apply, (eNj j₁).apply_symm_apply]
      simp only [SimpleGraph.LabeledGraph.compose_adj, compose_subset_graph_adj]
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [k₁, k₂, exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      · have hk : k₁ ≠ k₂ := fun h ↦ ha ((Kj j₁).equivFin.symm.injective (Subtype.ext h))
        simp only [ha, hk, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and]
        rfl
    · have ha : ({i₀} : Finset (Fin M))ᶜ.equivFin ⟨j₁, hmem_Si0 hj₁⟩ ≠
          ({i₀} : Finset (Fin M))ᶜ.equivFin ⟨j₂, hmem_Si0 hj₂⟩ :=
        fun h ↦ hj (congrArg Subtype.val (({i₀} : Finset (Fin M))ᶜ.equivFin.injective h))
      have hk : k₁ ≠ k₂ := fun h ↦ hKj_disj j₁ j₂ hj k₁ hk₁ (h ▸ hk₂)
      simp only [S_i0, ha, hk, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and,
        Equiv.symm_apply_apply, compl_compl]
      exact hQ_cross j₁ j₂ hj k₁ hk₁ k₂ hk₂

/-- Right-side graph isomorphism `skeletonCompose Q_outᶜ N_out ≅ delEdgesBetween R ...`. -/
private noncomputable def pdr3_nout_iso {n M : ℕ} (Q : SimpleGraph (Fin n))
    (N₁ : Fin n → Graph) {P : SimpleGraph (Fin M)}
    (pmR : PrimeModule (skeletonCompose Q N₁) M P) (i₀ : Fin M)
    (Act : Finset (Fin n)) (hAct_iff : ∀ k, k ∈ Act ↔ 0 < (N₁ k).card)
    (Kj : Fin M → Finset (Fin n))
    (hKj_sub : ∀ j k, k ∈ Kj j → k ∈ Act)
    (hKj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ k, k ∈ Kj j₁ → k ∈ Kj j₂ → False)
    (Kout : Finset (Fin n)) (hKout_iff : ∀ k, k ∈ Kout ↔ k ∈ Act ∧ ¬ ∃ j, k ∈ Kj j)
    (hFiber_iff : ∀ j v, v ∈ pmR.fiber j ↔
      (SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁ v).1 ∈ Kj j)
    (hSup_iff : ∀ v, v ∈ pmR.support ↔
      ∃ j, (SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁ v).1 ∈ Kj j)
    (hQ_cross : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → ∀ k₁ ∈ Kj j₁, ∀ k₂ ∈ Kj j₂,
      Q.Adj k₁ k₂ ↔ P.Adj j₁ j₂)
    (hQ_out : ∀ k ∈ Kout, ∀ u, (∃ j, u ∈ Kj j) → ∀ v, (∃ j, v ∈ Kj j) →
      (Q.Adj k u ↔ Q.Adj k v))
    (kIn₀ : Fin n) (hkIn₀ : ∃ j, kIn₀ ∈ Kj j) :
    let S_i0 : Finset (Fin M) := ({i₀} : Finset (Fin M))ᶜ
    let Nj : Fin M → Graph := fun j ↦
      skeletonCompose (compose_subset_graph Q (Kj j))
        (fun a : Fin (Kj j).card ↦ N₁ ((Kj j).equivFin.symm a).1)
    let N_in_raw := parGraph (Nj i₀)
      (skeletonCompose (compose_subset_graph Pᶜᶜ S_i0)
        (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1))
    let Q_out := pdr3_outGraph Q Kout kIn₀
    let N_out := pdr3_outFam N_in_raw N₁ Kout
    GraphIso (skeletonCompose Q_outᶜ N_out)
      (delEdgesBetween (skeletonCompose Q N₁) (pmR.fiber i₀) (pmR.support \ pmR.fiber i₀)) := by
  intro S_i0 Nj N_in_raw Q_out N_out
  let R := skeletonCompose Q N₁
  let eR := SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁
  let e1 := SimpleGraph.FinVertexLabeledGraph.composeIso Q_outᶜ N_out
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso (Nj i₀)
    (skeletonCompose (compose_subset_graph Pᶜᶜ S_i0)
      (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1))
  let eRest := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Pᶜᶜ S_i0)
    (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1)
  let eNj : ∀ j : Fin M,
      (Nj j).toLabeledGraph.Iso (SimpleGraph.LabeledGraph.compose (compose_subset_graph Q (Kj j))
        (fun a : Fin (Kj j).card ↦ (N₁ ((Kj j).equivFin.symm a).1).toLabeledGraph)) :=
    fun j ↦ SimpleGraph.FinVertexLabeledGraph.composeIso _ _
  let eFlatN := pdr3_noutFlatEquiv Q N₁ P i₀ Kj Kout
  let eToR := pdr3_partToREquiv N₁ Act hAct_iff Kj hKj_sub hKj_disj Kout hKout_iff
  let eqv := e1.toEquiv.trans (eFlatN.trans (eToR.trans eR.toEquiv.symm))
  have hmem_Si0 : ∀ {j : Fin M}, j ≠ i₀ → j ∈ S_i0 := fun h ↦ by
    simp only [S_i0, Finset.mem_compl, Finset.mem_singleton]; exact h
  refine SimpleGraph.LabeledGraph.Iso.ofEquiv eqv ?_ ?_
  · intro u₀ v₀
    have hMain : ∀ p q : ((x : ((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) ×
          Fin (N₁ (pdr3_partIdx Kj Kout x)).card),
        (delEdgesBetween R (pmR.fiber i₀) (pmR.support \ pmR.fiber i₀)).graph.Adj
          (eR.symm (eToR p)) (eR.symm (eToR q)) ↔
        (skeletonCompose Q_outᶜ N_out).graph.Adj
          (e1.symm (eFlatN.symm p)) (e1.symm (eFlatN.symm q)) := by
      intro ⟨xp, wp⟩ ⟨xq, wq⟩
      rw [delEdgesBetween_adj, ← eR.map_adj_iff, eR.apply_symm_apply, eR.apply_symm_apply,
        ← e1.map_adj_iff, e1.apply_symm_apply, e1.apply_symm_apply]
      rw [Set.mem_sdiff, Set.mem_sdiff, hFiber_iff, hFiber_iff, hSup_iff, hSup_iff]
      simp only [eR, SimpleGraph.LabeledGraph.Iso.apply_symm_apply]
      rcases xp with ⟨j₁, a₁⟩ | b₁ <;> rcases xq with ⟨j₂, a₂⟩ | b₂
      · -- Both in `In`
        dsimp only [pdr3_partIdx] at wp wq
        let k₁ := ((Kj j₁).equivFin.symm a₁).1
        let k₂ := ((Kj j₂).equivFin.symm a₂).1
        change ((SimpleGraph.LabeledGraph.compose Q
            (fun k ↦ (N₁ k).toLabeledGraph)).graph.Adj ⟨k₁, wp⟩ ⟨k₂, wq⟩ ∧
            ¬ ((k₁ ∈ Kj i₀ ∧ (∃ j, k₂ ∈ Kj j) ∧ k₂ ∉ Kj i₀) ∨
              (((∃ j, k₁ ∈ Kj j) ∧ k₁ ∉ Kj i₀) ∧ k₂ ∈ Kj i₀))) ↔
          (SimpleGraph.LabeledGraph.compose Q_outᶜ
            (fun r ↦ (N_out r).toLabeledGraph)).graph.Adj
            ⟨0, (pdr3_ninEquiv P Nj i₀).symm ⟨j₁, (eNj j₁).symm ⟨a₁, wp⟩⟩⟩
            ⟨0, (pdr3_ninEquiv P Nj i₀).symm ⟨j₂, (eNj j₂).symm ⟨a₂, wq⟩⟩⟩
        conv_rhs =>
          rw [SimpleGraph.LabeledGraph.compose_adj]
          simp only [exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        exact pdr3_nout_adj_inIn Q N₁ P i₀ Kj hKj_disj hQ_cross j₁ a₁ wp j₂ a₂ wq
      · -- `In` vs `Kout`
        dsimp only [pdr3_partIdx] at wp wq
        let k₁ := ((Kj j₁).equivFin.symm a₁).1
        let k₂ := (Kout.equivFin.symm b₂).1
        have hk₁ : k₁ ∈ Kj j₁ := ((Kj j₁).equivFin.symm a₁).2
        have hk₂Out : k₂ ∈ Kout := (Kout.equivFin.symm b₂).2
        have hk₂NotIn : ¬ ∃ j, k₂ ∈ Kj j := ((hKout_iff k₂).mp hk₂Out).2
        have hk₂I0 : k₂ ∉ Kj i₀ := fun h ↦ hk₂NotIn ⟨i₀, h⟩
        have hk : k₁ ≠ k₂ := fun h ↦ hk₂NotIn ⟨j₁, h ▸ hk₁⟩
        change ((SimpleGraph.LabeledGraph.compose Q
            (fun k ↦ (N₁ k).toLabeledGraph)).graph.Adj ⟨k₁, wp⟩ ⟨k₂, wq⟩ ∧
            ¬ ((k₁ ∈ Kj i₀ ∧ (∃ j, k₂ ∈ Kj j) ∧ k₂ ∉ Kj i₀) ∨
              (((∃ j, k₁ ∈ Kj j) ∧ k₁ ∉ Kj i₀) ∧ k₂ ∈ Kj i₀))) ↔
          (SimpleGraph.LabeledGraph.compose Q_outᶜ
            (fun r ↦ (N_out r).toLabeledGraph)).graph.Adj
            ⟨0, (pdr3_ninEquiv P Nj i₀).symm ⟨j₁, (eNj j₁).symm ⟨a₁, wp⟩⟩⟩ ⟨b₂.succ, wq⟩
        have hne : (0 : Fin (Kout.card + 1)) ≠ b₂.succ := (Fin.succ_ne_zero b₂).symm
        simp only [SimpleGraph.LabeledGraph.compose_adj, hk, hne, hk₂NotIn, hk₂I0,
          IsEmpty.exists_iff, false_or, and_false, or_self, ne_eq, not_false_eq_true,
          true_and, and_true, SimpleGraph.compl_adj]
        change Q.Adj k₁ k₂ ↔ ¬ Qᶜ.Adj kIn₀ k₂
        have hk20 : kIn₀ ≠ k₂ := fun h ↦ hk₂NotIn (h ▸ hkIn₀)
        simp only [SimpleGraph.compl_adj, hk20, ne_eq, not_false_eq_true, true_and, not_not]
        rw [Q.adj_comm k₁, Q.adj_comm kIn₀]
        exact (hQ_out k₂ hk₂Out kIn₀ hkIn₀ k₁ ⟨j₁, hk₁⟩).symm
      · -- `Kout` vs `In`
        dsimp only [pdr3_partIdx] at wp wq
        let k₁ := (Kout.equivFin.symm b₁).1
        let k₂ := ((Kj j₂).equivFin.symm a₂).1
        have hk₁Out : k₁ ∈ Kout := (Kout.equivFin.symm b₁).2
        have hk₁NotIn : ¬ ∃ j, k₁ ∈ Kj j := ((hKout_iff k₁).mp hk₁Out).2
        have hk₁I0 : k₁ ∉ Kj i₀ := fun h ↦ hk₁NotIn ⟨i₀, h⟩
        have hk₂ : k₂ ∈ Kj j₂ := ((Kj j₂).equivFin.symm a₂).2
        have hk : k₁ ≠ k₂ := fun h ↦ hk₁NotIn ⟨j₂, h.symm ▸ hk₂⟩
        change ((SimpleGraph.LabeledGraph.compose Q
            (fun k ↦ (N₁ k).toLabeledGraph)).graph.Adj ⟨k₁, wp⟩ ⟨k₂, wq⟩ ∧
            ¬ ((k₁ ∈ Kj i₀ ∧ (∃ j, k₂ ∈ Kj j) ∧ k₂ ∉ Kj i₀) ∨
              (((∃ j, k₁ ∈ Kj j) ∧ k₁ ∉ Kj i₀) ∧ k₂ ∈ Kj i₀))) ↔
          (SimpleGraph.LabeledGraph.compose Q_outᶜ
            (fun r ↦ (N_out r).toLabeledGraph)).graph.Adj
            ⟨b₁.succ, wp⟩ ⟨0, (pdr3_ninEquiv P Nj i₀).symm ⟨j₂, (eNj j₂).symm ⟨a₂, wq⟩⟩⟩
        have hne : b₁.succ ≠ (0 : Fin (Kout.card + 1)) := Fin.succ_ne_zero b₁
        simp only [SimpleGraph.LabeledGraph.compose_adj, hk, hne, hk₁NotIn, hk₁I0,
          IsEmpty.exists_iff, false_or, false_and, or_self, ne_eq, not_false_eq_true,
          true_and, and_true, SimpleGraph.compl_adj]
        change Q.Adj k₁ k₂ ↔ ¬ Qᶜ.Adj k₁ kIn₀
        have hk10 : k₁ ≠ kIn₀ := fun h ↦ hk₁NotIn (h.symm ▸ hkIn₀)
        simp only [SimpleGraph.compl_adj, hk10, ne_eq, not_false_eq_true, true_and, not_not]
        exact (hQ_out k₁ hk₁Out kIn₀ hkIn₀ k₂ ⟨j₂, hk₂⟩).symm
      · -- Both in `Kout`
        dsimp only [pdr3_partIdx] at wp wq
        let k₁ := (Kout.equivFin.symm b₁).1
        let k₂ := (Kout.equivFin.symm b₂).1
        have hk₁NotIn : ¬ ∃ j, k₁ ∈ Kj j := ((hKout_iff k₁).mp (Kout.equivFin.symm b₁).2).2
        have hk₂NotIn : ¬ ∃ j, k₂ ∈ Kj j := ((hKout_iff k₂).mp (Kout.equivFin.symm b₂).2).2
        have hk₁I0 : k₁ ∉ Kj i₀ := fun h ↦ hk₁NotIn ⟨i₀, h⟩
        have hk₂I0 : k₂ ∉ Kj i₀ := fun h ↦ hk₂NotIn ⟨i₀, h⟩
        change ((SimpleGraph.LabeledGraph.compose Q
            (fun k ↦ (N₁ k).toLabeledGraph)).graph.Adj ⟨k₁, wp⟩ ⟨k₂, wq⟩ ∧
            ¬ ((k₁ ∈ Kj i₀ ∧ (∃ j, k₂ ∈ Kj j) ∧ k₂ ∉ Kj i₀) ∨
              (((∃ j, k₁ ∈ Kj j) ∧ k₁ ∉ Kj i₀) ∧ k₂ ∈ Kj i₀))) ↔
          (SimpleGraph.LabeledGraph.compose Q_outᶜ
            (fun r ↦ (N_out r).toLabeledGraph)).graph.Adj ⟨b₁.succ, wp⟩ ⟨b₂.succ, wq⟩
        simp only [SimpleGraph.LabeledGraph.compose_adj, hk₁I0, hk₂I0, false_and, and_false,
          or_self, not_false_eq_true, and_true]
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [k₁, k₂, exists_prop, true_and, ne_eq, not_true_eq_false, false_and, or_false]
          rfl
        · have hk : k₁ ≠ k₂ := fun h ↦ hb (Kout.equivFin.symm.injective (Subtype.ext h))
          have hne : b₁.succ ≠ b₂.succ := fun h ↦ hb (Fin.succ_injective _ h)
          simp only [hk, hne, IsEmpty.exists_iff, false_or, ne_eq, not_false_eq_true, true_and,
            SimpleGraph.compl_adj]
          change Q.Adj k₁ k₂ ↔ ¬ Qᶜ.Adj k₁ k₂
          simp only [SimpleGraph.compl_adj, hk, ne_eq, not_false_eq_true, true_and, not_not]
    have h := hMain (eFlatN (e1 u₀)) (eFlatN (e1 v₀))
    simp only [Equiv.symm_apply_apply, e1.symm_apply_apply] at h
    exact h
  · intro u₀
    have hMain : ∀ p : ((x : ((j : Fin M) × Fin (Kj j).card) ⊕ Fin Kout.card) ×
          Fin (N₁ (pdr3_partIdx Kj Kout x)).card),
        R.toLabeledGraph.label (eR.symm (eToR p)) =
        (skeletonCompose Q_outᶜ N_out).toLabeledGraph.label (e1.symm (eFlatN.symm p)) := by
      intro ⟨xp, wp⟩
      rw [← eR.map_label, eR.apply_symm_apply, ← e1.map_label, e1.apply_symm_apply]
      rcases xp with ⟨j, a⟩ | b
      · dsimp only [pdr3_partIdx] at wp
        change (N₁ ((Kj j).equivFin.symm a).1).toLabeledGraph.label wp =
          N_in_raw.toLabeledGraph.label ((pdr3_ninEquiv P Nj i₀).symm ⟨j, (eNj j).symm ⟨a, wp⟩⟩)
        by_cases hj : j = i₀
        · subst j
          rw [pdr3_ninEquiv_symm_self, ← ePar.map_label, ePar.apply_symm_apply,
            SimpleGraph.LabeledGraph.par_label_inl, ← (eNj i₀).map_label,
            (eNj i₀).apply_symm_apply]
          rfl
        · rw [pdr3_ninEquiv_symm_ne P Nj i₀ hj, ← ePar.map_label, ePar.apply_symm_apply,
            SimpleGraph.LabeledGraph.par_label_inr, ← eRest.map_label, eRest.apply_symm_apply]
          have hEqJ : (S_i0.equivFin.symm (S_i0.equivFin ⟨j, hmem_Si0 hj⟩)).1 = j := by
            rw [S_i0.equivFin.symm_apply_apply]
          change _ = (Nj (S_i0.equivFin.symm (S_i0.equivFin ⟨j,
            hmem_Si0 hj⟩)).1).toLabeledGraph.label
            (cast _ ((eNj j).symm ⟨a, wp⟩))
          rw [pdr3_cast_label (congrArg Nj hEqJ.symm), ← (eNj j).map_label,
            (eNj j).apply_symm_apply]
          rfl
      · rfl
    have h := hMain (eFlatN (e1 u₀))
    simp only [Equiv.symm_apply_apply, e1.symm_apply_apply] at h
    exact h

/-! ### Multi-child right branch -/

private theorem step_pdr_inner_right_multi (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n))
    (M₁ N₁ : Fin n → Graph) (hM : ∀ i, 0 < (M₁ i).card)
    {M : ℕ} {P : SimpleGraph (Fin M)}
    (pmY : PrimeModule (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁)) M P)
    (i₀ : Fin M)
    (hRight : ∀ u ∈ pmY.support, ∃ b,
      SimpleGraph.FinVertexLabeledGraph.parIso (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁) u =
        .inr b)
    (pmR : PrimeModule (skeletonCompose Q N₁) M P)
    (hfibR : ∀ k b, b ∈ pmR.fiber k ↔
      (SimpleGraph.FinVertexLabeledGraph.parIso (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁)).symm
        (.inr b) ∈ pmY.fiber k)
    (hSingle : ¬ ∃ k₀ : Fin n,
      pmR.support ⊆ {v | (SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁ v).1 = k₀}) :
    ∃ c : GSplusChain
      (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
      (delEdgesBetween (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁))
        (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀)),
      c.measure G = 0 := by
  classical
  let L := skeletonCompose Qᶜ M₁
  let R := skeletonCompose Q N₁
  let eR := SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁
  let Act : Finset (Fin n) := Finset.univ.filter (fun k ↦ 0 < (N₁ k).card)
  have hAct_iff : ∀ k, k ∈ Act ↔ 0 < (N₁ k).card := fun k ↦ by
    simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and]
  have hChildTrich : ∀ k ∈ Act,
      Disjoint pmR.support {v | (eR v).1 = k} ∨
      ∃ j : Fin M, {v | (eR v).1 = k} ⊆ pmR.fiber j := fun k _ ↦ by
    rcases primeModule_trichotomy pmR (compose_child_isModule Q N₁ k) with h | h | ⟨j, hj⟩
    · exact Or.inl h.symm
    · exact False.elim (hSingle ⟨k, h⟩)
    · exact Or.inr ⟨j, hj⟩
  let Kj : Fin M → Finset (Fin n) := fun j ↦
    Act.filter (fun k ↦ {v | (eR v).1 = k} ⊆ pmR.fiber j)
  have hKj_iff : ∀ j k, k ∈ Kj j ↔ k ∈ Act ∧ {v | (eR v).1 = k} ⊆ pmR.fiber j := fun j k ↦ by
    simp only [Kj, Finset.mem_filter]
  have hKj_sub : ∀ j k, k ∈ Kj j → k ∈ Act := fun j k h ↦ ((hKj_iff j k).mp h).1
  let In : Finset (Fin n) := Finset.univ.biUnion Kj
  have hIn_iff : ∀ k, k ∈ In ↔ ∃ j : Fin M, k ∈ Kj j := fun k ↦ by
    simp only [In, Finset.mem_biUnion, Finset.mem_univ, true_and]
  let Kout : Finset (Fin n) := Act \ In
  have hKout_iff : ∀ k, k ∈ Kout ↔ k ∈ Act ∧ ¬ ∃ j : Fin M, k ∈ Kj j := fun k ↦ by
    simp only [Kout, Finset.mem_sdiff, hIn_iff]
  have hMemChild : ∀ (k : Fin n) (hp : 0 < (N₁ k).card),
      eR.symm ⟨k, ⟨0, hp⟩⟩ ∈ {v | (eR v).1 = k} := fun k hp ↦ by
    change (eR (eR.symm ⟨k, ⟨0, hp⟩⟩)).1 = k
    rw [eR.apply_symm_apply]
  have hKj_ne : ∀ j : Fin M, ∃ k, k ∈ Kj j := fun j ↦ by
    obtain ⟨v, hv⟩ := pmR.nonempty j
    let k := (eR v).1
    have hkAct : k ∈ Act := (hAct_iff k).mpr (Fin.pos (eR v).2)
    refine ⟨k, (hKj_iff j k).mpr ⟨hkAct, ?_⟩⟩
    rcases hChildTrich k hkAct with hDisj | ⟨j', hj'⟩
    · exact False.elim (hDisj.le_bot ⟨Set.mem_iUnion.mpr ⟨j, hv⟩, rfl⟩)
    · have hjj' : j' = j := by
        by_contra hne; exact (pmR.disjoint j' j hne).le_bot ⟨hj' rfl, hv⟩
      exact hjj' ▸ hj'
  have hKj_disj : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → ∀ k, k ∈ Kj j₁ → k ∈ Kj j₂ → False :=
    fun j₁ j₂ hne k h₁ h₂ ↦ by
      have h₁' := (hKj_iff j₁ k).mp h₁
      have h₂' := (hKj_iff j₂ k).mp h₂
      have hpos : 0 < (N₁ k).card := (hAct_iff k).mp h₁'.1
      exact (pmR.disjoint j₁ j₂ hne).le_bot
        ⟨h₁'.2 (hMemChild k hpos), h₂'.2 (hMemChild k hpos)⟩
  have hFiber_iff : ∀ j v, v ∈ pmR.fiber j ↔ (eR v).1 ∈ Kj j := fun j v ↦ by
    constructor
    · intro hv
      have hkAct : (eR v).1 ∈ Act := (hAct_iff _).mpr (Fin.pos (eR v).2)
      refine (hKj_iff j _).mpr ⟨hkAct, ?_⟩
      rcases hChildTrich (eR v).1 hkAct with hDisj | ⟨j', hj'⟩
      · exact False.elim (hDisj.le_bot ⟨Set.mem_iUnion.mpr ⟨j, hv⟩, rfl⟩)
      · have hjj' : j' = j := by
          by_contra hne; exact (pmR.disjoint j' j hne).le_bot ⟨hj' rfl, hv⟩
        exact hjj' ▸ hj'
    · intro h; exact ((hKj_iff j _).mp h).2 rfl
  have hSup_iff : ∀ v, v ∈ pmR.support ↔ ∃ j, (eR v).1 ∈ Kj j := fun v ↦ by
    simp only [PrimeModule.support_def, Set.mem_iUnion, hFiber_iff]
  have hQ_cross : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → ∀ k₁ ∈ Kj j₁, ∀ k₂ ∈ Kj j₂,
      Q.Adj k₁ k₂ ↔ P.Adj j₁ j₂ := fun j₁ j₂ hne k₁ hk₁ k₂ hk₂ ↦ by
    have hk₁' := (hKj_iff j₁ k₁).mp hk₁
    have hk₂' := (hKj_iff j₂ k₂).mp hk₂
    have hp1 : 0 < (N₁ k₁).card := (hAct_iff k₁).mp hk₁'.1
    have hp2 : 0 < (N₁ k₂).card := (hAct_iff k₂).mp hk₂'.1
    have hk12 : k₁ ≠ k₂ := fun h ↦ hKj_disj j₁ j₂ hne k₁ hk₁ (h ▸ hk₂)
    have hc := pmR.cross_adj j₁ j₂ hne (eR.symm ⟨k₁, ⟨0, hp1⟩⟩)
      (hk₁'.2 (hMemChild k₁ hp1)) (eR.symm ⟨k₂, ⟨0, hp2⟩⟩) (hk₂'.2 (hMemChild k₂ hp2))
    rw [← eR.map_adj_iff, eR.apply_symm_apply, eR.apply_symm_apply] at hc
    simpa only [SimpleGraph.LabeledGraph.compose_adj, hk12, IsEmpty.exists_iff, false_or, ne_eq,
      not_false_eq_true, true_and] using hc
  have hQ_out : ∀ k ∈ Kout, ∀ u, (∃ j, u ∈ Kj j) → ∀ v, (∃ j, v ∈ Kj j) →
      (Q.Adj k u ↔ Q.Adj k v) := fun k hk u hu v hv ↦ by
    have hk' := (hKout_iff k).mp hk
    have hpk : 0 < (N₁ k).card := (hAct_iff k).mp hk'.1
    rcases hu with ⟨ju, hju⟩
    rcases hv with ⟨jv, hjv⟩
    have hju' := (hKj_iff ju u).mp hju
    have hjv' := (hKj_iff jv v).mp hjv
    have hpu : 0 < (N₁ u).card := (hAct_iff u).mp hju'.1
    have hpv : 0 < (N₁ v).card := (hAct_iff v).mp hjv'.1
    have hku : k ≠ u := fun h ↦ hk'.2 ⟨ju, h ▸ hju⟩
    have hkv : k ≠ v := fun h ↦ hk'.2 ⟨jv, h ▸ hjv⟩
    have hkz : eR.symm ⟨k, ⟨0, hpk⟩⟩ ∉ pmR.support := by
      rw [hSup_iff]; simp only [eR.apply_symm_apply]; exact hk'.2
    have hm := pmR.isModule hkz
      (Set.mem_iUnion.mpr ⟨ju, hju'.2 (hMemChild u hpu)⟩)
      (Set.mem_iUnion.mpr ⟨jv, hjv'.2 (hMemChild v hpv)⟩)
    rw [← eR.map_adj_iff, ← eR.map_adj_iff, eR.apply_symm_apply, eR.apply_symm_apply,
      eR.apply_symm_apply] at hm
    simpa only [SimpleGraph.LabeledGraph.compose_adj, hku, hkv, IsEmpty.exists_iff, false_or,
      ne_eq, not_false_eq_true, true_and] using hm
  -- Step 1: Within each fiber `Kj j`, apply `lem_g_down_zeroMeasure`
  let eKj : ∀ j : Fin M, ↥(Kj j) ≃ Fin (Kj j).card := fun j ↦ (Kj j).equivFin
  let Mj : Fin M → Graph := fun j ↦
    skeletonCompose (compose_subset_graph Qᶜ (Kj j))
      (fun a : Fin (Kj j).card ↦ M₁ ((eKj j).symm a).1)
  let Nj : Fin M → Graph := fun j ↦
    skeletonCompose (compose_subset_graph Q (Kj j))
      (fun a : Fin (Kj j).card ↦ N₁ ((eKj j).symm a).1)
  have hStep1_each : ∀ j : Fin M,
      ∃ c : GSplusChain
        (bigTensGraph (fun a : Fin (Kj j).card ↦
          parGraph (M₁ ((eKj j).symm a).1) (N₁ ((eKj j).symm a).1)))
        (parGraph (Mj j) (Nj j)), c.measure G = 0 := fun j ↦ by
    obtain ⟨c, hc⟩ := lem_g_down_zeroMeasure G (compose_subset_graph Qᶜ (Kj j))
      (fun a ↦ M₁ ((eKj j).symm a).1) (fun a ↦ N₁ ((eKj j).symm a).1)
      (fun a h0 ↦ False.elim (Nat.ne_of_gt (hM ((eKj j).symm a).1) h0))
    have hCompl : (compose_subset_graph Qᶜ (Kj j))ᶜ = compose_subset_graph Q (Kj j) := by
      ext a b; simp only [SimpleGraph.compl_adj, compose_subset_graph_adj]
      constructor
      · rintro ⟨hab, hnot⟩
        have hne : ((eKj j).symm a).1 ≠ ((eKj j).symm b).1 :=
          fun h ↦ hab ((eKj j).symm.injective (Subtype.ext h))
        by_contra hq; exact hnot ⟨hne, hq⟩
      · intro hq; exact ⟨fun h ↦ Q.loopless.irrefl _ (h ▸ hq), fun h ↦ h.2 hq⟩
    exact ⟨c.isoRight (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
      (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hCompl]))), by
      rw [GSplusChain.measure_isoRight, hc]⟩
  obtain ⟨cStep1, hcStep1⟩ := bigTens_chain_zeroMeasure G
    (fun j ↦ bigTensGraph (fun a : Fin (Kj j).card ↦
      parGraph (M₁ ((eKj j).symm a).1) (N₁ ((eKj j).symm a).1)))
    (fun j ↦ parGraph (Mj j) (Nj j)) hStep1_each
  -- Step 2: Across `j : Fin M`, apply `pdr_elim_left_zeroMeasure G Pᶜ Nj Mj`
  have hNj_pos : ∀ j : Fin M, 0 < (Nj j).card := fun j ↦ by
    obtain ⟨k, hk⟩ := hKj_ne j
    let eNj := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Q (Kj j))
      (fun a : Fin (Kj j).card ↦ N₁ ((eKj j).symm a).1)
    have hpos : 0 < (N₁ ((eKj j).symm (eKj j ⟨k, hk⟩)).1).card := by
      rw [(eKj j).symm_apply_apply]; exact (hAct_iff k).mp ((hKj_iff j k).mp hk).1
    exact Fin.pos (eNj.symm ⟨eKj j ⟨k, hk⟩, ⟨0, hpos⟩⟩)
  obtain ⟨cElim0, hcElim0⟩ := pdr_elim_left_zeroMeasure G Pᶜ Nj Mj pmR.hn hNj_pos i₀
  let S_i0 : Finset (Fin M) := ({i₀} : Finset (Fin M))ᶜ
  let N_in_raw := parGraph (Nj i₀)
    (skeletonCompose (compose_subset_graph Pᶜᶜ S_i0)
      (fun a : Fin S_i0.card ↦ Nj (S_i0.equivFin.symm a).1))
  let M_in_raw := skeletonCompose Pᶜ Mj
  let cStep2 : GSplusChain (bigTensGraph (fun j ↦ parGraph (Mj j) (Nj j)))
      (parGraph M_in_raw N_in_raw) :=
    (cElim0.isoLeft (SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl)
      (fun _ ↦ SimpleGraph.FinVertexLabeledGraph.Iso.parComm))).isoRight
      (SimpleGraph.FinVertexLabeledGraph.Iso.parComm)
  have hcStep2 : cStep2.measure G = 0 :=
    (GSplusChain.measure_isoRight G _ _).trans
      ((GSplusChain.measure_isoLeft G _ _).trans hcElim0)
  -- Step 3: Combine `(M_in_raw, N_in_raw)` with `Kout` via `lem_g_down_zeroMeasure`
  let kIn₀ : Fin n := (hKj_ne i₀).choose
  have hkIn₀ : ∃ j, kIn₀ ∈ Kj j := ⟨i₀, (hKj_ne i₀).choose_spec⟩
  let Q_out : SimpleGraph (Fin (Kout.card + 1)) := pdr3_outGraph Q Kout kIn₀
  let M_out : Fin (Kout.card + 1) → Graph := pdr3_outFam M_in_raw M₁ Kout
  let N_out : Fin (Kout.card + 1) → Graph := pdr3_outFam N_in_raw N₁ Kout
  have hMin_pos : 0 < M_in_raw.card := by
    obtain ⟨k, hk⟩ := hKj_ne i₀
    let eMin := SimpleGraph.FinVertexLabeledGraph.composeIso Pᶜ Mj
    let eMj := SimpleGraph.FinVertexLabeledGraph.composeIso (compose_subset_graph Qᶜ (Kj i₀))
      (fun a : Fin (Kj i₀).card ↦ M₁ ((eKj i₀).symm a).1)
    exact Fin.pos (eMin.symm ⟨i₀, eMj.symm ⟨eKj i₀ ⟨k, hk⟩, ⟨0, hM _⟩⟩⟩)
  have hMout_pos : ∀ a, 0 < (M_out a).card := fun a ↦
    Fin.cases hMin_pos (fun _ ↦ hM _) a
  obtain ⟨cStep3, hcStep3⟩ := lem_g_down_zeroMeasure G Q_out M_out N_out
    (fun a h0 ↦ False.elim (Nat.ne_of_gt (hMout_pos a) h0))
  -- Build `bigTensGraph F_act ⟶₀ bigTensGraph (fun r ↦ parGraph (M_out r) (N_out r))`
  let cIn : GSplusChain
      (bigTensGraph (fun j ↦ bigTensGraph (fun a : Fin (Kj j).card ↦
        parGraph (M₁ ((eKj j).symm a).1) (N₁ ((eKj j).symm a).1))))
      (parGraph M_in_raw N_in_raw) := cStep1.append cStep2
  have hcIn : cIn.measure G = 0 := by
    simp only [cIn, GSplusChain.measure_append, hcStep1, hcStep2, add_zero]
  let F_in_all : Graph := bigTensGraph (fun j ↦ bigTensGraph (fun a : Fin (Kj j).card ↦
    parGraph (M₁ ((eKj j).symm a).1) (N₁ ((eKj j).symm a).1)))
  let F_act : Fin (Kout.card + 1) → Graph :=
    pdr3_outFam F_in_all (fun k ↦ parGraph (M₁ k) (N₁ k)) Kout
  obtain ⟨cMidOut, hcMidOut⟩ := bigTens_chain_zeroMeasure G F_act
    (fun r ↦ parGraph (M_out r) (N_out r)) fun r ↦
      Fin.cases ⟨cIn, hcIn⟩
        (fun _ ↦ ⟨.iso (SimpleGraph.FinVertexLabeledGraph.Iso.refl _), rfl⟩) r
  -- GraphIso 0: `bigTensGraph (Act) ≅ bigTensGraph F_act`
  let eIdx := pdr3_partEquiv Act Kj Kout hKj_sub hKj_disj hKout_iff
  have hVal := pdr3_partEquiv_val Act Kj Kout hKj_sub hKj_disj hKout_iff
  have hIso_Act_F : GraphIso
      (bigTensGraph (fun a : Fin Act.card ↦
        parGraph (M₁ (Act.equivFin.symm a).1) (N₁ (Act.equivFin.symm a).1)))
      (bigTensGraph F_act) :=
    (pdr3_partition_compose_iso Act Kj Kout hKj_sub hKj_disj hKout_iff
      (fun k ↦ parGraph (M₁ k) (N₁ k)) ⊤ ⊤ ⊤ (fun _ ↦ ⊤)
      (fun j a₁ a₂ ha ↦ iff_of_true ha fun h ↦
        ha (eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj (eIdx.injective h))).2))
      (fun hj a₁ a₂ ↦ iff_of_true hj fun h ↦
        hj (congrArg Sigma.fst (Sum.inl.inj (eIdx.injective h))))
      (fun j a b ↦ iff_of_true (Fin.succ_ne_zero b).symm fun h ↦
        nomatch eIdx.injective h)
      (fun b j a ↦ iff_of_true (Fin.succ_ne_zero b) fun h ↦
        nomatch eIdx.injective h)
      (fun b₁ b₂ hb ↦ iff_of_true (fun h ↦ hb (Fin.succ_injective _ h)) fun h ↦
        hb (Sum.inr.inj (eIdx.injective h)))).symm
  -- GraphIso 1: `skeletonCompose Q_out M_out ≅ skeletonCompose (compose_subset_graph Qᶜ Act) M₁`
  let M_act := skeletonCompose (compose_subset_graph Qᶜ Act)
    (fun a : Fin Act.card ↦ M₁ (Act.equivFin.symm a).1)
  have hIso_Mout : GraphIso (skeletonCompose Q_out M_out) M_act :=
    pdr3_partition_compose_iso Act Kj Kout hKj_sub hKj_disj hKout_iff M₁
      (compose_subset_graph Qᶜ Act) Q_out Pᶜ (fun j ↦ compose_subset_graph Qᶜ (Kj j))
      (fun j a₁ a₂ _ ↦ by
        simp only [compose_subset_graph_adj, hVal (.inl ⟨j, a₁⟩), hVal (.inl ⟨j, a₂⟩)]
        rfl)
      (fun hj a₁ a₂ ↦ by
        simp only [compose_subset_graph_adj, hVal (.inl ⟨_, a₁⟩), hVal (.inl ⟨_, a₂⟩)]
        change Pᶜ.Adj _ _ ↔ Qᶜ.Adj ((eKj _).symm a₁).1 ((eKj _).symm a₂).1
        have hk : ((eKj _).symm a₁).1 ≠ ((eKj _).symm a₂).1 :=
          fun h ↦ hKj_disj _ _ hj _ ((eKj _).symm a₁).2 (h ▸ ((eKj _).symm a₂).2)
        simp only [SimpleGraph.compl_adj, hj, hk, ne_eq, not_false_eq_true, true_and]
        exact not_congr (hQ_cross _ _ hj _ ((eKj _).symm a₁).2 _ ((eKj _).symm a₂).2).symm)
      (fun j a b ↦ by
        simp only [compose_subset_graph_adj, hVal (.inl ⟨j, a⟩), hVal (.inr b)]
        change Qᶜ.Adj kIn₀ (Kout.equivFin.symm b).1 ↔
          Qᶜ.Adj ((eKj j).symm a).1 (Kout.equivFin.symm b).1
        have hbNotIn := ((hKout_iff _).mp (Kout.equivFin.symm b).2).2
        have h1 : kIn₀ ≠ (Kout.equivFin.symm b).1 := fun h ↦ hbNotIn (h ▸ hkIn₀)
        have h2 : ((eKj j).symm a).1 ≠ (Kout.equivFin.symm b).1 :=
          fun h ↦ hbNotIn ⟨j, h ▸ ((eKj j).symm a).2⟩
        simp only [SimpleGraph.compl_adj, h1, h2, ne_eq, not_false_eq_true, true_and]
        rw [Q.adj_comm kIn₀, Q.adj_comm ((eKj j).symm a).1]
        exact not_congr (hQ_out _ (Kout.equivFin.symm b).2 kIn₀ hkIn₀ _ ⟨j, ((eKj j).symm a).2⟩))
      (fun b j a ↦ by
        simp only [compose_subset_graph_adj, hVal (.inr b), hVal (.inl ⟨j, a⟩)]
        change Qᶜ.Adj (Kout.equivFin.symm b).1 kIn₀ ↔
          Qᶜ.Adj (Kout.equivFin.symm b).1 ((eKj j).symm a).1
        have hbNotIn := ((hKout_iff _).mp (Kout.equivFin.symm b).2).2
        have h1 : (Kout.equivFin.symm b).1 ≠ kIn₀ := fun h ↦ hbNotIn (h.symm ▸ hkIn₀)
        have h2 : (Kout.equivFin.symm b).1 ≠ ((eKj j).symm a).1 :=
          fun h ↦ hbNotIn ⟨j, h.symm ▸ ((eKj j).symm a).2⟩
        simp only [SimpleGraph.compl_adj, h1, h2, ne_eq, not_false_eq_true, true_and]
        exact not_congr (hQ_out _ (Kout.equivFin.symm b).2 kIn₀ hkIn₀ _ ⟨j, ((eKj j).symm a).2⟩))
      (fun b₁ b₂ _ ↦ by
        simp only [compose_subset_graph_adj, hVal (.inr b₁), hVal (.inr b₂)]
        rfl)
  -- GraphIso 2: `skeletonCompose Q_outᶜ N_out ≅ delEdgesBetween R ...`
  let Y_N := delEdgesBetween R (pmR.fiber i₀) (pmR.support \ pmR.fiber i₀)
  have hIso_Nout : GraphIso (skeletonCompose Q_outᶜ N_out) Y_N :=
    pdr3_nout_iso Q N₁ pmR i₀ Act hAct_iff Kj hKj_sub hKj_disj Kout hKout_iff
      hFiber_iff hSup_iff hQ_cross hQ_out kIn₀ hkIn₀
  -- Combine Steps 1–3 on `Act`: `bigTensGraph (Act) ⟶₀ parGraph M_act Y_N`
  let cAct : GSplusChain
      (bigTensGraph (fun a : Fin Act.card ↦
        parGraph (M₁ (Act.equivFin.symm a).1) (N₁ (Act.equivFin.symm a).1)))
      (parGraph M_act Y_N) :=
    ((cMidOut.isoLeft hIso_Act_F).append cStep3).isoRight
      (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr hIso_Mout hIso_Nout)
  have hcAct : cAct.measure G = 0 := by
    simp only [cAct, GSplusChain.measure_isoRight, GSplusChain.measure_append,
      GSplusChain.measure_isoLeft, hcMidOut, hcStep3, add_zero]
  -- Step 4: Absorb inactive `Actᶜ` using `insert_inactive_ssur_zeroMeasure`
  have hYN_pos : 0 < Y_N.card := by
    simp only [Y_N, delEdgesBetween_card]
    obtain ⟨v, _⟩ := pmR.nonempty i₀; exact Fin.pos v
  obtain ⟨cIns, hcIns⟩ := insert_inactive_ssur_zeroMeasure G Q M₁ Y_N hYN_pos
    Actᶜ.card Act rfl (fun i _ ↦ hM i)
  let eActc := Actᶜ.equivFin
  have hInact_iso : GraphIso
      (bigTensGraph (fun j : Fin Actᶜ.card ↦
        parGraph (M₁ (eActc.symm j).1) (N₁ (eActc.symm j).1)))
      (bigTensGraph (fun j : Fin Actᶜ.card ↦ M₁ (eActc.symm j).1)) :=
    SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl) fun j ↦ by
      have hN0 : (N₁ (eActc.symm j).1).card = 0 := by
        have hnot : (eActc.symm j).1 ∉ Act := Finset.mem_compl.mp (eActc.symm j).2
        rw [hAct_iff] at hnot; exact Nat.eq_zero_of_not_pos hnot
      exact (SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl _) (isoEmptyOfCardZero hN0)).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty _)
  let BT_inact := bigTensGraph (fun j : Fin Actᶜ.card ↦ M₁ (eActc.symm j).1)
  let eSplit : GraphIso (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
      (contextPlug BT_inact Set.univ
        (bigTensGraph (fun a : Fin Act.card ↦
          parGraph (M₁ (Act.equivFin.symm a).1) (N₁ (Act.equivFin.symm a).1)))) :=
    ((bigTens_split_subset_iso (fun i ↦ parGraph (M₁ i) (N₁ i)) Act).trans
      ((SimpleGraph.FinVertexLabeledGraph.Iso.tensComm).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr hInact_iso
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)))).trans
      (tensGraph_eq_plug_univ BT_inact _)
  let cPre : GSplusChain (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
      (tensGraph BT_inact (parGraph M_act Y_N)) :=
    ((cAct.plug BT_inact Set.univ).isoLeft eSplit).isoRight
      (tensGraph_eq_plug_univ BT_inact (parGraph M_act Y_N)).symm
  have hcPre : cPre.measure G = 0 := by
    simp only [cPre, GSplusChain.measure_isoRight, GSplusChain.measure_isoLeft,
      GSplusChain.measure_plug, hcAct]
  let eFinal : GraphIso (parGraph L Y_N)
      (delEdgesBetween (parGraph L R) (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀)) :=
    (par_delEdges_right_iso L R pmY pmR i₀ hRight hfibR).symm
  exact ⟨(cPre.append cIns).isoRight eFinal, by
    rw [GSplusChain.measure_isoRight, GSplusChain.measure_append, hcPre, hcIns, add_zero]⟩

/-- Inner `p↓` commutation or zero-measure elimination. -/
theorem step_pdr_inner (G : Graph) {n : ℕ} (Q : SimpleGraph (Fin n)) (M₁ N₁ : Fin n → Graph)
    (hn : 4 ≤ n) (hQ : Q.IsPrimeGraph) (hM : ∀ i, 0 < (M₁ i).card)
    {M : ℕ} {P : SimpleGraph (Fin M)}
    (pmY : PrimeModule (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁)) M P)
    (i₀ : Fin M) :
    (∃ (pmX : PrimeModule (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i))) M P)
      (c : GSplusChain
        (delEdgesBetween (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
          (pmX.fiber i₀) (pmX.support \ pmX.fiber i₀))
        (delEdgesBetween (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁))
          (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀))),
      c.measure G = 0) ∨
    (∃ c : GSplusChain
      (bigTensGraph (fun i ↦ parGraph (M₁ i) (N₁ i)))
      (delEdgesBetween (parGraph (skeletonCompose Qᶜ M₁) (skeletonCompose Q N₁))
        (pmY.fiber i₀) (pmY.support \ pmY.fiber i₀)),
      c.measure G = 0) := by
  classical
  let L := skeletonCompose Qᶜ M₁
  let R := skeletonCompose Q N₁
  let ePar := SimpleGraph.FinVertexLabeledGraph.parIso L R
  rcases primeModule_subset_par pmY with hLeft | hRight
  · exact step_pdr_inner_left G Q M₁ N₁ hn hQ hM pmY i₀ hLeft
  · let fibR : Fin M → Set (Fin R.card) := fun k ↦ {b | ePar.symm (.inr b) ∈ pmY.fiber k}
    let pmR : PrimeModule R M P :=
      { hn := pmY.hn, hP := pmY.hP, fiber := fibR
        nonempty := fun k ↦ by
          obtain ⟨v, hv⟩ := pmY.nonempty k
          obtain ⟨b, hb⟩ := hRight v (Set.mem_iUnion.mpr ⟨k, hv⟩)
          exact ⟨b, by
            change ePar.symm (.inr b) ∈ pmY.fiber k
            rwa [ePar.injective ((ePar.apply_symm_apply _).trans hb.symm)]⟩
        disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun b hi hj ↦
          (pmY.disjoint i j hij).le_bot ⟨hi, hj⟩
        cross_adj := fun i j hij u hu v hv ↦ by
          have := pmY.cross_adj i j hij _ hu _ hv
          rwa [← ePar.map_adj_iff, ePar.apply_symm_apply, ePar.apply_symm_apply,
            SimpleGraph.LabeledGraph.par_adj_inr] at this
        isModule := fun {z} hz {u v} hu hv ↦ by
          rcases Set.mem_iUnion.mp hu with ⟨ku, hku⟩; rcases Set.mem_iUnion.mp hv with ⟨kv, hkv⟩
          have hzout : ePar.symm (.inr z) ∉ pmY.support := fun hm ↦ by
            rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩; exact hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
          have hm := pmY.isModule hzout (Set.mem_iUnion.mpr ⟨ku, hku⟩)
            (Set.mem_iUnion.mpr ⟨kv, hkv⟩)
          rwa [← ePar.map_adj_iff, ← ePar.map_adj_iff, ePar.apply_symm_apply,
            ePar.apply_symm_apply, ePar.apply_symm_apply,
            SimpleGraph.LabeledGraph.par_adj_inr, SimpleGraph.LabeledGraph.par_adj_inr] at hm }
    by_cases hSingle : ∃ k₀ : Fin n,
        pmR.support ⊆ {v | (SimpleGraph.FinVertexLabeledGraph.composeIso Q N₁ v).1 = k₀}
    · exact Or.inl (step_pdr_inner_right_single G Q M₁ N₁ hn hQ hM pmY i₀ hRight pmR
        (fun _ _ ↦ Iff.rfl) hSingle)
    · exact Or.inr (step_pdr_inner_right_multi G Q M₁ N₁ hM pmY i₀ hRight pmR
        (fun _ _ ↦ Iff.rfl) hSingle)

end

end Papers.arxiv_2012_01102
