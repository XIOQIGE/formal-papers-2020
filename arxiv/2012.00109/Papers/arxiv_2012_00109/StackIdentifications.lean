module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Bai, Peter Erdos, Charles Semple,
   Mike Steel, "Defining phylogenetic networks using ancestral profiles", arXiv:2012.00109,
   https://arxiv.org/abs/2012.00109. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00109.Stacks
public import Papers.arxiv_2012_00109.Profiles

/-!
# Stack Identifications, `Corollary stack1`, and Repaired `Lemma tuple2`

This module constructs the stack identification `id(N)` on `Sink N := Quotient (sinkSetoid N)`
(`orchard2.tex`, Section 2 and Section 4) and establishes:

- `stackIdDigraph` (acyclic for every `PhylogeneticNetwork`) and `stackId` (valid
  `PhylogeneticNetwork` when `N.IsOrchard`), with degree formulas and structural APIs.
- Exact binary sink in-degree formula (`stackId_inDegree_of_isBinary`): for a binary orchard
  network, every reticulation `⟦r⟧` of `id(N)` has in-degree `|sink(r)| + 1`.
- `stackId_iso_of_isStackFree`, `stackId_contractStackArc_iso`, and **`Corollary stack1`**
  (`stack1`): `(stackId N ho).IsStackFree ∧ (stackId N ho).IsOrchard`.
- `tupleIdentify`, `contractStackArc_pathCount_eq`, `exists_clone_of_isStackArc`, and repaired
  **`Lemma tuple2`** (`tuple2_repaired`, `tuple2_of_two_clones`, `tuple2_canonical`, `tuple2_iso`).
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v

public section

section StackIdentificationDigraph

variable {X : Type u} {V : Type v} [Fintype V]

/-- Underlying digraph of the stack identification `id(N)` on `Sink N` (`orchard2.tex:163`):
has an arc `(q₁, q₂)` iff `q₁ ≠ q₂` and some `u₁ ∈ q₁`, `u₂ ∈ q₂` satisfy `N.digraph.Adj u₁ u₂`. -/
def stackIdDigraph (N : PhylogeneticNetwork X V) : Digraph (Sink N) where
  Adj q₁ q₂ :=
    q₁ ≠ q₂ ∧ ∃ u₁ u₂ : V,
      Quotient.mk (sinkSetoid N) u₁ = q₁ ∧
      Quotient.mk (sinkSetoid N) u₂ = q₂ ∧
      N.digraph.Adj u₁ u₂

@[simp] theorem stackIdDigraph_adj (N : PhylogeneticNetwork X V) (q₁ q₂ : Sink N) :
    (stackIdDigraph N).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ u₁ u₂ : V,
        Quotient.mk (sinkSetoid N) u₁ = q₁ ∧
        Quotient.mk (sinkSetoid N) u₂ = q₂ ∧
        N.digraph.Adj u₁ u₂ := .rfl

private lemma mk_sinkBottomQ (N : PhylogeneticNetwork X V) (q : Sink N) :
    Quotient.mk (sinkSetoid N) (sinkBottomQ N q) = q := by
  induction q using Quotient.inductionOn with
  | h v =>
    simp only [sinkBottomQ_mk]
    exact Quotient.sound (sinkSetoid_symm N (sinkBottom_mem_class N v))

private lemma sinkBottom_sinkBottomQ (N : PhylogeneticNetwork X V) (q : Sink N) :
    sinkBottom N (sinkBottomQ N q) = sinkBottomQ N q := by
  induction q using Quotient.inductionOn with
  | h v => simp only [sinkBottomQ_mk, sinkBottom_idem]

private lemma sinkBottom_eq_sinkBottomQ (N : PhylogeneticNetwork X V) {u : V} {q : Sink N}
    (hu : Quotient.mk (sinkSetoid N) u = q) : sinkBottom N u = sinkBottomQ N q := by
  rw [← hu, sinkBottomQ_mk]

private lemma eq_sinkBottomQ_of_adj_ne (N : PhylogeneticNetwork X V) {q₁ q₂ : Sink N}
    (hne : q₁ ≠ q₂) {u₁ u₂ : V} (hu₁ : Quotient.mk (sinkSetoid N) u₁ = q₁)
    (hu₂ : Quotient.mk (sinkSetoid N) u₂ = q₂) (hadj : N.digraph.Adj u₁ u₂) :
    u₁ = sinkBottomQ N q₁ := by
  have hr : (sinkSetoid N).r (sinkBottomQ N q₁) u₁ :=
    Quotient.exact ((mk_sinkBottomQ N q₁).trans hu₁.symm)
  have hnot : ¬ (sinkSetoid N).r (sinkBottomQ N q₁) u₂ := fun h ↦
    hne ((mk_sinkBottomQ N q₁).symm.trans ((Quotient.sound h).trans hu₂))
  exact (eq_sinkBottom_of_adj_not_r N hr hadj hnot).trans (sinkBottom_sinkBottomQ N q₁)

private lemma stackIdDigraph_step_transGen (N : PhylogeneticNetwork X V) {q₁ q₂ : Sink N}
    (h : (stackIdDigraph N).Adj q₁ q₂) :
    TransGen N.digraph.Adj (sinkBottomQ N q₁) (sinkBottomQ N q₂) := by
  rcases h with ⟨hne, u₁, u₂, hu₁, hu₂, h12⟩
  have hu₁_eq : u₁ = sinkBottomQ N q₁ := eq_sinkBottomQ_of_adj_ne N hne hu₁ hu₂ h12
  have h12' : N.digraph.Adj (sinkBottomQ N q₁) u₂ := hu₁_eq ▸ h12
  have hreach : ReflTransGen N.digraph.Adj u₂ (sinkBottomQ N q₂) := by
    rw [← sinkBottom_eq_sinkBottomQ N hu₂]
    exact ReflTransGen.mono
      (fun _ _ hab ↦ ((N.isStackArc_iff).mp ((stackArcRel_iff N).mp hab)).2.2)
      u₂ (sinkBottom N u₂) (sinkBottom_reflTransGen N u₂)
  exact TransGen.head' h12' hreach

/-- `stackIdDigraph N` is acyclic for every phylogenetic network `N`. -/
theorem stackIdDigraph_isAcyclic (N : PhylogeneticNetwork X V) :
    (stackIdDigraph N).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro q hcyc
  have htrans : ∀ {q' : Sink N},
      TransGen (stackIdDigraph N).Adj q q' →
        TransGen N.digraph.Adj (sinkBottomQ N q) (sinkBottomQ N q') := by
    intro q' hq
    induction hq with
    | single hs => exact stackIdDigraph_step_transGen N hs
    | tail _ hs ih => exact ih.trans (stackIdDigraph_step_transGen N hs)
  exact N.acyclic.not_transGen_self (sinkBottomQ N q) (htrans hcyc)

private lemma existsUnique_child_of_stackIdDigraph_adj (N : PhylogeneticNetwork X V)
    (ho : N.IsOrchard) {q q' : Sink N} (h : (stackIdDigraph N).Adj q q') :
    ∃! w : V, Quotient.mk (sinkSetoid N) w = q' ∧ N.digraph.Adj (sinkBottomQ N q) w := by
  rcases h with ⟨hne, u₁, u₂, hu₁, hu₂, h12⟩
  have hu₁_eq := eq_sinkBottomQ_of_adj_ne N hne hu₁ hu₂ h12
  refine ⟨u₂, ⟨hu₂, hu₁_eq ▸ h12⟩, fun w ⟨hwq, hbw⟩ ↦ ?_⟩
  have hr : (sinkSetoid N).r w u₂ := Quotient.exact (hwq.trans hu₂.symm)
  exact no_common_parent_in_sink ho hr hbw (hu₁_eq ▸ h12)

private lemma mk_ne_of_adj_sinkBottomQ (N : PhylogeneticNetwork X V) (q : Sink N) {w : V}
    (hbw : N.digraph.Adj (sinkBottomQ N q) w) :
    q ≠ Quotient.mk (sinkSetoid N) w := by
  intro heq
  have hr : (sinkSetoid N).r (sinkBottomQ N q) w :=
    Quotient.exact ((mk_sinkBottomQ N q).trans heq)
  by_cases hret : N.IsReticulation (sinkBottomQ N q)
  · have hrc : w = N.retChild (sinkBottomQ N q) := (N.adj_iff_eq_retChild hret).mp hbw
    have hnot := sinkBottom_retChild_not_r N hret
    rw [sinkBottom_sinkBottomQ, ← hrc] at hnot
    exact hnot hr
  · have heqw : sinkBottomQ N q = w := sinkSetoid_eq_of_not_isReticulation N hret hr
    exact N.acyclic.isLoopless.not_adj_self w (heqw ▸ hbw)

private lemma stackIdDigraph_outDegree_eq (N : PhylogeneticNetwork X V) (ho : N.IsOrchard)
    (q : Sink N) :
    @Digraph.outDegree (Sink N) (by classical exact inferInstance) (stackIdDigraph N) q =
      N.digraph.outDegree (sinkBottomQ N q) := by
  classical
  let e : {w : V // N.digraph.Adj (sinkBottomQ N q) w} ≃
      {q' : Sink N // (stackIdDigraph N).Adj q q'} :=
    { toFun := fun ⟨w, hbw⟩ ↦
        ⟨Quotient.mk (sinkSetoid N) w, mk_ne_of_adj_sinkBottomQ N q hbw,
          sinkBottomQ N q, w, mk_sinkBottomQ N q, rfl, hbw⟩
      invFun := fun ⟨q', hqq'⟩ ↦
        ⟨(existsUnique_child_of_stackIdDigraph_adj N ho hqq').choose,
          (existsUnique_child_of_stackIdDigraph_adj N ho hqq').choose_spec.1.2⟩
      left_inv := fun ⟨w, hbw⟩ ↦ Subtype.ext (by
        let hqq' : (stackIdDigraph N).Adj q (Quotient.mk (sinkSetoid N) w) :=
          ⟨mk_ne_of_adj_sinkBottomQ N q hbw, sinkBottomQ N q, w, mk_sinkBottomQ N q, rfl, hbw⟩
        exact ((existsUnique_child_of_stackIdDigraph_adj N ho hqq').choose_spec.2 w
          ⟨rfl, hbw⟩).symm)
      right_inv := fun ⟨q', hqq'⟩ ↦ Subtype.ext
        (existsUnique_child_of_stackIdDigraph_adj N ho hqq').choose_spec.1.1 }
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun q' : Sink N ↦ (stackIdDigraph N).Adj q q').card =
      Fintype.card {q' : Sink N // (stackIdDigraph N).Adj q q'} := (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter fun w : V ↦ N.digraph.Adj (sinkBottomQ N q) w).card =
      Fintype.card {w : V // N.digraph.Adj (sinkBottomQ N q) w} := (Fintype.card_subtype _).symm
  rw [h1, h2, Fintype.card_congr e]

private lemma stackIdDigraph_inDegree_of_not_isReticulation (N : PhylogeneticNetwork X V)
    {q : Sink N} (hnret : ¬ N.IsReticulation (sinkBottomQ N q)) :
    @Digraph.inDegree (Sink N) (by classical exact inferInstance) (stackIdDigraph N) q =
      N.digraph.inDegree (sinkBottomQ N q) := by
  classical
  have huniq_q : ∀ w : V, Quotient.mk (sinkSetoid N) w = q → w = sinkBottomQ N q := by
    intro w hw
    have hr : (sinkSetoid N).r (sinkBottomQ N q) w :=
      Quotient.exact ((mk_sinkBottomQ N q).trans hw.symm)
    exact (sinkSetoid_eq_of_not_isReticulation N hnret hr).symm
  let e : {q' : Sink N // (stackIdDigraph N).Adj q' q} ≃
      {u : V // N.digraph.Adj u (sinkBottomQ N q)} :=
    { toFun := fun ⟨q', hq'q⟩ ↦ ⟨sinkBottomQ N q', by
        rcases hq'q with ⟨hne, u₁, u₂, hu₁, hu₂, h12⟩
        have hu₁_eq := eq_sinkBottomQ_of_adj_ne N hne hu₁ hu₂ h12
        have hu₂_eq := huniq_q u₂ hu₂
        exact hu₁_eq ▸ hu₂_eq ▸ h12⟩
      invFun := fun ⟨u, hub⟩ ↦ ⟨Quotient.mk (sinkSetoid N) u, by
        refine ⟨fun heq ↦ ?_, u, sinkBottomQ N q, rfl, mk_sinkBottomQ N q, hub⟩
        have hequ := huniq_q u heq
        exact N.acyclic.isLoopless.not_adj_self _ (hequ ▸ hub)⟩
      left_inv := fun ⟨q', _⟩ ↦ Subtype.ext (mk_sinkBottomQ N q')
      right_inv := fun ⟨u, hub⟩ ↦ Subtype.ext (by
        simp only [sinkBottomQ_mk]
        have hnot : ¬ (sinkSetoid N).r u (sinkBottomQ N q) := fun h ↦ by
          have heq := (sinkSetoid_eq_of_not_isReticulation N hnret (sinkSetoid_symm N h)).symm
          exact N.acyclic.isLoopless.not_adj_self _ (heq ▸ hub)
        exact (eq_sinkBottom_of_adj_not_r N (sinkSetoid_refl N u) hub hnot).symm) }
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun q' : Sink N ↦ (stackIdDigraph N).Adj q' q).card =
      Fintype.card {q' : Sink N // (stackIdDigraph N).Adj q' q} := (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter fun u : V ↦ N.digraph.Adj u (sinkBottomQ N q)).card =
      Fintype.card {u : V // N.digraph.Adj u (sinkBottomQ N q)} := (Fintype.card_subtype _).symm
  rw [h1, h2, Fintype.card_congr e]

private lemma stackIdDigraph_inDegree_add_card_eq_sum (N : PhylogeneticNetwork X V)
    (ho : N.IsOrchard) {q : Sink N} (hret : N.IsReticulation (sinkBottomQ N q)) :
    @Digraph.inDegree (Sink N) (by classical exact inferInstance) (stackIdDigraph N) q +
        @Fintype.card {w : V // Quotient.mk (sinkSetoid N) w = q}
          (by classical exact inferInstance) =
      (∑ w ∈ (by
          classical
          exact Finset.univ.filter (fun w : V ↦ Quotient.mk (sinkSetoid N) w = q)),
        N.digraph.inDegree w) + 1 := by
  classical
  let b := sinkBottomQ N q
  let AllArcs := {p : V × V // Quotient.mk (sinkSetoid N) p.2 = q ∧ N.digraph.Adj p.1 p.2}
  let ExtArcs := {p : V × V // Quotient.mk (sinkSetoid N) p.2 = q ∧
    Quotient.mk (sinkSetoid N) p.1 ≠ q ∧ N.digraph.Adj p.1 p.2}
  let IntArcs := {p : V × V // Quotient.mk (sinkSetoid N) p.2 = q ∧
    Quotient.mk (sinkSetoid N) p.1 = q ∧ N.digraph.Adj p.1 p.2}
  let e_split : AllArcs ≃ ExtArcs ⊕ IntArcs :=
    { toFun := fun ⟨p, hp2, hadj⟩ ↦
        if h1 : Quotient.mk (sinkSetoid N) p.1 = q then Sum.inr ⟨p, hp2, h1, hadj⟩
        else Sum.inl ⟨p, hp2, h1, hadj⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨p, hp2, _, hadj⟩ => ⟨p, hp2, hadj⟩
        | Sum.inr ⟨p, hp2, _, hadj⟩ => ⟨p, hp2, hadj⟩
      left_inv := fun ⟨p, _, _⟩ ↦ by by_cases h1 : Quotient.mk (sinkSetoid N) p.1 = q <;> simp [h1]
      right_inv := fun s ↦ match s with
        | Sum.inl ⟨p, hp2, h1, hadj⟩ => by simp [h1]
        | Sum.inr ⟨p, hp2, h1, hadj⟩ => by simp [h1] }
  let e_all : AllArcs ≃
      Σ w : {w : V // Quotient.mk (sinkSetoid N) w = q}, {u : V // N.digraph.Adj u w.1} :=
    { toFun := fun ⟨(u, w), hw, huw⟩ ↦ ⟨⟨w, hw⟩, ⟨u, huw⟩⟩
      invFun := fun ⟨⟨w, hw⟩, ⟨u, huw⟩⟩ ↦ ⟨(u, w), hw, huw⟩
      left_inv := fun ⟨(_, _), _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  let e_ext : {q' : Sink N // (stackIdDigraph N).Adj q' q} ≃ ExtArcs :=
    { toFun := fun ⟨q', hq'q⟩ ↦
        let w := (existsUnique_child_of_stackIdDigraph_adj N ho hq'q).choose
        let hw := (existsUnique_child_of_stackIdDigraph_adj N ho hq'q).choose_spec.1
        ⟨(sinkBottomQ N q', w), hw.1, fun heq ↦
          hq'q.1 ((mk_sinkBottomQ N q').symm.trans heq), hw.2⟩
      invFun := fun ⟨(u, w), hw, hu, huw⟩ ↦
        ⟨Quotient.mk (sinkSetoid N) u, hu, u, w, rfl, hw, huw⟩
      left_inv := fun ⟨q', _⟩ ↦ Subtype.ext (mk_sinkBottomQ N q')
      right_inv := fun ⟨(u, w), hw, hu, huw⟩ ↦ Subtype.ext (by
        have hu_ne : Quotient.mk (sinkSetoid N) u ≠ q := hu
        have hu_eq : u = sinkBottomQ N (Quotient.mk (sinkSetoid N) u) :=
          eq_sinkBottomQ_of_adj_ne N hu_ne rfl hw huw
        let hq'q : (stackIdDigraph N).Adj (Quotient.mk (sinkSetoid N) u) q :=
          ⟨hu_ne, u, w, rfl, hw, huw⟩
        have hw_eq : (existsUnique_child_of_stackIdDigraph_adj N ho hq'q).choose = w :=
          ((existsUnique_child_of_stackIdDigraph_adj N ho hq'q).choose_spec.2 w
            ⟨hw, hu_eq ▸ huw⟩).symm
        exact Prod.ext hu_eq.symm hw_eq) }
  let e_int : IntArcs ≃ {u : {w : V // Quotient.mk (sinkSetoid N) w = q} // u.1 ≠ b} :=
    { toFun := fun ⟨(u, w), hw, hu, huw⟩ ↦ ⟨⟨u, hu⟩, fun hub ↦ by
        have hbw : N.digraph.Adj b w := hub ▸ huw
        have hrc : w = N.retChild b := (N.adj_iff_eq_retChild hret).mp hbw
        have hbot : sinkBottom N b = b := sinkBottom_sinkBottomQ N q
        have hnot := sinkBottom_retChild_not_r N hret
        rw [hbot, ← hrc] at hnot
        exact hnot (Quotient.exact ((mk_sinkBottomQ N q).trans hw.symm))⟩
      invFun := fun ⟨⟨u, hu⟩, hub⟩ ↦ by
        have hur : N.IsReticulation u := (sinkSetoid_isReticulation_iff N
          (Quotient.exact ((mk_sinkBottomQ N q).trans hu.symm))).mp hret
        have hreach : ReflTransGen (stackArcRel N) u b := by
          change ReflTransGen (stackArcRel N) u (sinkBottomQ N q)
          rw [← sinkBottom_eq_sinkBottomQ N hu]
          exact sinkBottom_reflTransGen N u
        have hstep : N.IsStackArc u (N.retChild u) := by
          rcases ReflTransGen.cases_head hreach with heq | ⟨c, huc, _⟩
          · exact absurd heq hub
          · rw [stackArcRel_iff, N.isStackArc_iff] at huc
            have hce : c = N.retChild u := (N.adj_iff_eq_retChild hur).mp huc.2.2
            exact hce ▸ ((N.isStackArc_iff).mpr huc)
        have hrc_q : Quotient.mk (sinkSetoid N) (N.retChild u) = q :=
          (Quotient.sound (sinkSetoid_symm N (sinkSetoid_of_isStackArc N hstep))).trans hu
        exact ⟨(u, N.retChild u), hrc_q, hu, N.retChild_adj hur⟩
      left_inv := fun ⟨(u, w), _, hu, huw⟩ ↦ Subtype.ext (by
        have hur : N.IsReticulation u := (sinkSetoid_isReticulation_iff N
          (Quotient.exact ((mk_sinkBottomQ N q).trans hu.symm))).mp hret
        exact Prod.ext rfl ((N.adj_iff_eq_retChild hur).mp huw).symm)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hcard_in : @Digraph.inDegree (Sink N) (by classical exact inferInstance)
      (stackIdDigraph N) q = Fintype.card ExtArcs := by
    rw [Digraph.inDegree_eq_card_filter, ← Fintype.card_congr e_ext]
    exact (Fintype.card_subtype _).symm
  have hcard_all : Fintype.card AllArcs =
      ∑ w ∈ Finset.univ.filter (fun w : V ↦ Quotient.mk (sinkSetoid N) w = q),
        N.digraph.inDegree w := by
    rw [Fintype.card_congr e_all, Fintype.card_sigma]
    have hterm : ∀ w : {w : V // Quotient.mk (sinkSetoid N) w = q},
        Fintype.card {u : V // N.digraph.Adj u w.1} = N.digraph.inDegree w.1 := fun w ↦ by
      rw [Digraph.inDegree_eq_card_filter, Fintype.card_subtype]
    simp_rw [hterm]
    refine Finset.sum_nbij (fun w ↦ w.1) (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    exact ⟨⟨w, hw.2⟩, Finset.mem_univ _, rfl⟩
  let b_sub : {w : V // Quotient.mk (sinkSetoid N) w = q} := ⟨b, mk_sinkBottomQ N q⟩
  have hcard_int : Fintype.card IntArcs + 1 =
      Fintype.card {w : V // Quotient.mk (sinkSetoid N) w = q} := by
    rw [Fintype.card_congr e_int]
    have hcomp := Fintype.card_subtype_compl
      (fun u : {w : V // Quotient.mk (sinkSetoid N) w = q} ↦ u = b_sub)
    have hle : Fintype.card {u : {w : V // Quotient.mk (sinkSetoid N) w = q} // u = b_sub} ≤
        Fintype.card {w : V // Quotient.mk (sinkSetoid N) w = q} := Fintype.card_subtype_le _
    have hsing : Fintype.card {u : {w : V // Quotient.mk (sinkSetoid N) w = q} // u = b_sub} =
        1 := Fintype.card_unique
    have hsub : Fintype.card {u : {w : V // Quotient.mk (sinkSetoid N) w = q} // u.1 ≠ b} =
        Fintype.card {u : {w : V // Quotient.mk (sinkSetoid N) w = q} // ¬ (u = b_sub)} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun u ↦ by simp [Subtype.ext_iff, b_sub])
    rw [hsub]
    omega
  have hsum_split : Fintype.card AllArcs = Fintype.card ExtArcs + Fintype.card IntArcs :=
    (Fintype.card_congr e_split).trans Fintype.card_sum
  have hsum_all_eq :
      ∑ w ∈ (by
          classical
          exact Finset.univ.filter (fun w : V ↦ Quotient.mk (sinkSetoid N) w = q)),
        N.digraph.inDegree w =
      ∑ w ∈ Finset.univ.filter (fun w : V ↦ Quotient.mk (sinkSetoid N) w = q),
        N.digraph.inDegree w := by
    congr 1
  rw [hsum_all_eq]
  omega

private lemma stackId_card_eq_one_iff (N : PhylogeneticNetwork X V) :
    @Fintype.card (Sink N) (by classical exact inferInstance) = 1 ↔ Fintype.card V = 1 := by
  classical
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · by_contra hne
    have hpos := N.card_vertices_pos
    have hgt : 1 < Fintype.card V := by omega
    obtain ⟨x⟩ := N.nonempty_leaves
    have hne_rl : N.root ≠ N.leaf x := fun h ↦
      N.root_notMem_range_leaf_of_one_lt_card hgt ⟨x, h.symm⟩
    have hnret_r : ¬ N.IsReticulation N.root := fun h ↦ h.ne_root rfl
    have hne_q : Quotient.mk (sinkSetoid N) N.root ≠ Quotient.mk (sinkSetoid N) (N.leaf x) :=
      fun heq ↦ hne_rl (sinkSetoid_eq_of_not_isReticulation N hnret_r (Quotient.exact heq))
    have hgt_q : 1 < Fintype.card (Sink N) := Fintype.one_lt_card_iff.mpr ⟨_, _, hne_q⟩
    omega
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : Subsingleton (Sink N) := ⟨fun q₁ q₂ ↦ by
      induction q₁ using Quotient.inductionOn with
      | h v₁ =>
        induction q₂ using Quotient.inductionOn with
        | h v₂ => exact congrArg (Quotient.mk (sinkSetoid N)) (Subsingleton.elim v₁ v₂)⟩
    have hle : Fintype.card (Sink N) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    obtain ⟨x⟩ := N.nonempty_leaves
    have hpos : 0 < Fintype.card (Sink N) :=
      Fintype.card_pos_iff.mpr ⟨Quotient.mk (sinkSetoid N) (N.leaf x)⟩
    omega

/-- The stack identification `id(N)` of an orchard network `N` (`orchard2.tex`, Section 2 and
Corollary `stack1`). -/
noncomputable def stackId (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) :
    @PhylogeneticNetwork X (Sink N) (by classical exact inferInstance) := by
  classical
  let _inst : Fintype (Sink N) := inferInstance
  let leafMap : X ↪ Sink N :=
    ⟨fun x ↦ Quotient.mk (sinkSetoid N) (N.leaf x), fun x₁ x₂ h ↦ by
      have hnret : ¬ N.IsReticulation (N.leaf x₁) := fun hr ↦ hr.notMem_range_leaf ⟨x₁, rfl⟩
      exact N.leaf.injective (sinkSetoid_eq_of_not_isReticulation N hnret (Quotient.exact h))⟩
  let rootQ : Sink N := Quotient.mk (sinkSetoid N) N.root
  have hbot_root : sinkBottomQ N rootQ = N.root := by
    simp only [rootQ, sinkBottomQ_mk]
    exact sinkBottom_eq_self_of_not_isReticulation N (fun h ↦ h.ne_root rfl)
  have hbot_leaf : ∀ x : X, sinkBottomQ N (leafMap x) = N.leaf x := fun x ↦ by
    change sinkBottomQ N (Quotient.mk (sinkSetoid N) (N.leaf x)) = N.leaf x
    rw [sinkBottomQ_mk]
    exact sinkBottom_eq_self_of_not_isReticulation N (fun h ↦ h.notMem_range_leaf ⟨x, rfl⟩)
  refine
    { digraph := stackIdDigraph N
      leaf := leafMap
      root := rootQ
      nonempty_leaves := N.nonempty_leaves
      acyclic := stackIdDigraph_isAcyclic N
      root_inDegree := ?_
      root_outDegree := ?_
      leaf_inDegree := ?_
      leaf_outDegree := ?_
      internal_degree := ?_ }
  · rw [stackIdDigraph_inDegree_of_not_isReticulation N (hbot_root ▸ fun h ↦ h.ne_root rfl),
      hbot_root]
    exact N.root_inDegree
  · rcases N.root_outDegree with ⟨hc1, h0, x, hx⟩ | ⟨h2, hnr⟩
    · refine Or.inl ⟨(stackId_card_eq_one_iff N).mpr hc1, ?_, x, ?_⟩
      · rw [stackIdDigraph_outDegree_eq N ho, hbot_root, h0]
      · exact congrArg (Quotient.mk (sinkSetoid N)) hx
    · refine Or.inr ⟨?_, ?_⟩
      · rw [stackIdDigraph_outDegree_eq N ho, hbot_root, h2]
      · rintro ⟨x, hx⟩
        have hreq : N.leaf x = N.root :=
          sinkSetoid_eq_of_not_isReticulation N (fun h ↦ h.notMem_range_leaf ⟨x, rfl⟩)
            (Quotient.exact hx)
        exact hnr ⟨x, hreq⟩
  · intro x
    rw [stackIdDigraph_inDegree_of_not_isReticulation N
        (hbot_leaf x ▸ fun h ↦ h.notMem_range_leaf ⟨x, rfl⟩),
      hbot_leaf x, N.leaf_inDegree x]
    by_cases h1 : Fintype.card V = 1
    · have h1' : Fintype.card (Sink N) = 1 := (stackId_card_eq_one_iff N).mpr h1
      simp [h1, h1']
    · have h1' : Fintype.card (Sink N) ≠ 1 := mt (stackId_card_eq_one_iff N).mp h1
      simp [h1, h1']
  · intro x
    rw [stackIdDigraph_outDegree_eq N ho, hbot_leaf x, N.leaf_outDegree x]
  · intro q hqr hql
    let b := sinkBottomQ N q
    have hbq : Quotient.mk (sinkSetoid N) b = q := mk_sinkBottomQ N q
    have hb_root : b ≠ N.root := fun h ↦ hqr (hbq.symm.trans (congrArg _ h))
    have hb_leaf : b ∉ Set.range N.leaf := fun ⟨x, hx⟩ ↦
      hql ⟨x, (congrArg (Quotient.mk (sinkSetoid N)) hx).trans hbq⟩
    rcases N.internal_degree b hb_root hb_leaf with ⟨hin1, hout2⟩ | ⟨_, hout1⟩
    · have hnret : ¬ N.IsReticulation b := fun h ↦ by
        have := ((N.isReticulation_iff).mp h).1
        omega
      rw [stackIdDigraph_inDegree_of_not_isReticulation N hnret,
        stackIdDigraph_outDegree_eq N ho, hin1, hout2]
      exact Or.inl ⟨rfl, rfl⟩
    · have hout_q : (stackIdDigraph N).outDegree q = 1 :=
        (stackIdDigraph_outDegree_eq N ho q).trans hout1
      have hret_b : N.IsReticulation b := (N.isReticulation_iff_outDegree_eq_one).mpr hout1
      have hsum := stackIdDigraph_inDegree_add_card_eq_sum N ho hret_b
      let S := Finset.univ.filter fun w : V ↦ Quotient.mk (sinkSetoid N) w = q
      have hb_mem : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbq⟩
      have hge_all : ∀ w ∈ S, 2 ≤ N.digraph.inDegree w := fun w hw ↦ by
        rw [Finset.mem_filter] at hw
        have hw_ret : N.IsReticulation w := (sinkSetoid_isReticulation_iff N
          (Quotient.exact (hw.2.trans hbq.symm))).mpr hret_b
        exact ((N.isReticulation_iff).mp hw_ret).1
      have hsum_ge : ∑ w ∈ S, 2 ≤ ∑ w ∈ S, N.digraph.inDegree w := Finset.sum_le_sum hge_all
      rw [Finset.sum_const, smul_eq_mul] at hsum_ge
      have hcard_S : S.card = @Fintype.card {w : V // Quotient.mk (sinkSetoid N) w = q}
          (by classical exact inferInstance) := (Fintype.card_subtype _).symm
      have hpos_S : 1 ≤ S.card := Finset.card_pos.mpr ⟨b, hb_mem⟩
      have hsum_eq : ∑ w ∈ S, N.digraph.inDegree w = ∑ w ∈ (by
          classical
          exact Finset.univ.filter (fun w : V ↦ Quotient.mk (sinkSetoid N) w = q)),
          N.digraph.inDegree w := by
        congr 1
      refine Or.inr ⟨by omega, hout_q⟩

theorem stackId_digraph (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) :
    @PhylogeneticNetwork.digraph X (Sink N) (by classical exact inferInstance) (stackId N ho) =
      stackIdDigraph N := by
  dsimp only [stackId]

@[simp] theorem stackId_adj_iff (N : PhylogeneticNetwork X V) (ho : N.IsOrchard)
    (q₁ q₂ : Sink N) :
    (@PhylogeneticNetwork.digraph X (Sink N)
      (by classical exact inferInstance) (stackId N ho)).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ u₁ u₂ : V,
        Quotient.mk (sinkSetoid N) u₁ = q₁ ∧
        Quotient.mk (sinkSetoid N) u₂ = q₂ ∧
        N.digraph.Adj u₁ u₂ := by
  rw [stackId_digraph]
  exact stackIdDigraph_adj N q₁ q₂

@[simp] theorem stackId_leaf (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) (x : X) :
    (@PhylogeneticNetwork.leaf X (Sink N) (by classical exact inferInstance) (stackId N ho)) x =
      Quotient.mk (sinkSetoid N) (N.leaf x) := by
  dsimp only [stackId]
  rfl

@[simp] theorem stackId_root (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) :
    @PhylogeneticNetwork.root X (Sink N) (by classical exact inferInstance) (stackId N ho) =
      Quotient.mk (sinkSetoid N) N.root := by
  dsimp only [stackId]

theorem stackId_outDegree_eq (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) (q : Sink N) :
    @Digraph.outDegree (Sink N) (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph X (Sink N)
        (by classical exact inferInstance) (stackId N ho)) q =
      N.digraph.outDegree (sinkBottomQ N q) := by
  rw [stackId_digraph]
  exact stackIdDigraph_outDegree_eq N ho q

theorem stackId_isReticulation_iff (N : PhylogeneticNetwork X V) (ho : N.IsOrchard)
    (q : Sink N) :
    @PhylogeneticNetwork.IsReticulation X (Sink N)
      (by classical exact inferInstance) (stackId N ho) q ↔
      N.IsReticulation (sinkBottomQ N q) := by
  classical
  rw [PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
    PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
    stackId_outDegree_eq N ho q]

theorem stackId_isReticulation_mk_iff (N : PhylogeneticNetwork X V) (ho : N.IsOrchard)
    (v : V) :
    @PhylogeneticNetwork.IsReticulation X (Sink N)
      (by classical exact inferInstance) (stackId N ho) (Quotient.mk (sinkSetoid N) v) ↔
      N.IsReticulation v := by
  rw [stackId_isReticulation_iff N ho, sinkBottomQ_mk, sinkBottom_isReticulation_iff]

/-- Exact sink in-degree formula for binary orchard networks: every reticulation `⟦r⟧` of
`stackId N ho` has in-degree `|sink(r)| + 1`. -/
theorem stackId_inDegree_of_isBinary (N : PhylogeneticNetwork X V) (hbin : N.IsBinary)
    (ho : N.IsOrchard) {r : V}
    (hr : @PhylogeneticNetwork.IsReticulation X (Sink N)
      (by classical exact inferInstance) (stackId N ho) (Quotient.mk (sinkSetoid N) r)) :
    @Digraph.inDegree (Sink N) (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph X (Sink N)
        (by classical exact inferInstance) (stackId N ho)) (Quotient.mk (sinkSetoid N) r) =
      @Fintype.card {w : V // (sinkSetoid N).r r w} (by classical exact inferInstance) + 1 := by
  classical
  have hret_b : N.IsReticulation (sinkBottomQ N (Quotient.mk (sinkSetoid N) r)) :=
    (stackId_isReticulation_iff N ho _).mp hr
  have hsum := stackIdDigraph_inDegree_add_card_eq_sum N ho hret_b
  let S := Finset.univ.filter fun w : V ↦ Quotient.mk (sinkSetoid N) w =
    Quotient.mk (sinkSetoid N) r
  have h_in_eq : ∀ w ∈ S, N.digraph.inDegree w = 2 := fun w hw ↦ by
    rw [Finset.mem_filter] at hw
    have hw_ret : N.IsReticulation w :=
      (sinkSetoid_isReticulation_iff N (Quotient.exact hw.2)).mpr
        ((stackId_isReticulation_mk_iff N ho r).mp hr)
    have hge := ((N.isReticulation_iff).mp hw_ret).1
    have hle := (N.isBinary_iff.mp hbin) w
    omega
  have hsum_val : (∑ w ∈ S, N.digraph.inDegree w) = 2 * S.card := by
    rw [Finset.sum_congr rfl h_in_eq, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_S : S.card = @Fintype.card {w : V // Quotient.mk (sinkSetoid N) w =
      Quotient.mk (sinkSetoid N) r} (by classical exact inferInstance) :=
    (Fintype.card_subtype _).symm
  have heq_card : @Fintype.card {w : V // Quotient.mk (sinkSetoid N) w =
      Quotient.mk (sinkSetoid N) r} (by classical exact inferInstance) =
      @Fintype.card {w : V // (sinkSetoid N).r r w} (by classical exact inferInstance) := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
    exact Quotient.eq.trans ⟨sinkSetoid_symm N, sinkSetoid_symm N⟩
  rw [stackId_digraph]
  change (stackIdDigraph N).inDegree (Quotient.mk (sinkSetoid N) r) = _
  rw [hsum_val, hcard_S] at hsum
  omega

end StackIdentificationDigraph

section Stack1Corollary

variable {X : Type u} {V : Type v} [Fintype V]

/-- When `N` is stack-free and orchard, `N` is canonically isomorphic to `stackId N ho`. -/
noncomputable def stackId_iso_of_isStackFree (N : PhylogeneticNetwork X V)
    (hsf : N.IsStackFree) (ho : N.IsOrchard) :
    @NetworkIso X V (Sink N) _ (by classical exact inferInstance) N (stackId N ho) := by
  classical
  have hiff : ∀ u v : V, (sinkSetoid N).r u v ↔ u = v := fun u v ↦
    ⟨(isStackFree_iff_sinkSetoid_eq N).mp hsf u v, fun h ↦ h ▸ sinkSetoid_refl N u⟩
  let qEquiv : V ≃ Sink N :=
    { toFun := Quotient.mk (sinkSetoid N)
      invFun := Quotient.lift id (fun u v h ↦ (hiff u v).mp h)
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h v => rfl }
  refine
    { toIso :=
        { toEquiv := qEquiv
          map_rel_iff' := fun {a b} ↦ by
            rw [stackId_adj_iff]
            refine ⟨fun ⟨hne, u₁, u₂, hu₁, hu₂, h12⟩ ↦ ?_, fun hab ↦ ?_⟩
            · have ha : u₁ = a := (hiff u₁ a).mp (Quotient.exact hu₁)
              have hb : u₂ = b := (hiff u₂ b).mp (Quotient.exact hu₂)
              exact ha ▸ hb ▸ h12
            · have hne : Quotient.mk (sinkSetoid N) a ≠ Quotient.mk (sinkSetoid N) b :=
                fun heq ↦ N.acyclic.isLoopless.not_adj_self a
                  (((hiff a b).mp (Quotient.exact heq)) ▸ hab)
              exact ⟨hne, a, b, rfl, rfl, hab⟩ }
      leaf_eq := fun x ↦ by
        rw [stackId_leaf]
        rfl }

private lemma contractStackArc_sinkSetoid_mp {N : PhylogeneticNetwork X V} {u v : V}
    (huv : N.IsStackArc u v) (ho : N.IsOrchard) {x y : ContractVerts N u v}
    (h : (@sinkSetoid X (ContractVerts N u v) (by classical exact inferInstance)
      (contractStackArc N huv ho)).r x y) :
    (sinkSetoid N).r x.1 y.1 := by
  classical
  rw [sinkSetoid_iff] at h
  induction h with
  | rel a b hab =>
    rw [stackArcRel_iff, PhylogeneticNetwork.isStackArc_iff] at hab
    have ha := (contractStackArc_isReticulation_iff N huv ho a).mp hab.1
    have hb := (contractStackArc_isReticulation_iff N huv ho b).mp hab.2.1
    rw [contractStackArc_adj_iff] at hab
    rcases hab.2.2 with h_old | ⟨hbv, hau⟩
    · exact sinkSetoid_of_isStackArc N ((N.isStackArc_iff).mpr ⟨ha, hb, h_old⟩)
    · have h1 := sinkSetoid_of_isStackArc N
        ((N.isStackArc_iff).mpr ⟨ha, ((N.isStackArc_iff).mp huv).1, hau⟩)
      have h2 := sinkSetoid_of_isStackArc N huv
      rw [hbv]
      exact sinkSetoid_trans N h1 h2
  | refl => exact sinkSetoid_refl N _
  | symm _ _ _ ih => exact sinkSetoid_symm N ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact sinkSetoid_trans N ih₁ ih₂

private lemma contractStackArc_sinkSetoid_mpr {N : PhylogeneticNetwork X V} {u v : V}
    (huv : N.IsStackArc u v) (ho : N.IsOrchard) :
    let hne : v ≠ u := (N.acyclic.isLoopless.ne_of_adj ((N.isStackArc_iff).mp huv).2.2).symm
    let p : V → ContractVerts N u v := fun w ↦ by
      classical
      exact if hw : w = u then ⟨v, hne⟩ else ⟨w, hw⟩
    ∀ {w₁ w₂ : V}, (sinkSetoid N).r w₁ w₂ →
      (@sinkSetoid X (ContractVerts N u v) (by classical exact inferInstance)
        (contractStackArc N huv ho)).r (p w₁) (p w₂) := by
  classical
  intro hne p w₁ w₂ h
  rw [sinkSetoid_iff] at h
  induction h with
  | rel a b hab =>
    rw [stackArcRel_iff, N.isStackArc_iff] at hab
    by_cases hau : a = u
    · have hbv : b = v :=
        ((N.adj_iff_eq_retChild (hau ▸ hab.1)).mp (hau ▸ hab.2.2)).trans
          ((N.adj_iff_eq_retChild ((N.isStackArc_iff).mp huv).1).mp
            ((N.isStackArc_iff).mp huv).2.2).symm
      have hpa : p a = ⟨v, hne⟩ := by simp [p, hau]
      have hpb : p b = ⟨v, hne⟩ := by simp [p, hbv]
      rw [hpa, hpb]
    · by_cases hbu : b = u
      · have hpa : p a = ⟨a, hau⟩ := by simp [p, hau]
        have hpb : p b = ⟨v, hne⟩ := by simp [p, hbu]
        rw [hpa, hpb]
        refine sinkSetoid_of_isStackArc _ ((PhylogeneticNetwork.isStackArc_iff _).mpr ⟨?_, ?_, ?_⟩)
        · exact (contractStackArc_isReticulation_iff N huv ho ⟨a, hau⟩).mpr hab.1
        · exact (contractStackArc_isReticulation_iff N huv ho ⟨v, hne⟩).mpr
            ((N.isStackArc_iff).mp huv).2.1
        · rw [contractStackArc_adj_iff]
          exact Or.inr ⟨rfl, hbu ▸ hab.2.2⟩
      · have hpa : p a = ⟨a, hau⟩ := by simp [p, hau]
        have hpb : p b = ⟨b, hbu⟩ := by simp [p, hbu]
        rw [hpa, hpb]
        refine sinkSetoid_of_isStackArc _ ((PhylogeneticNetwork.isStackArc_iff _).mpr ⟨?_, ?_, ?_⟩)
        · exact (contractStackArc_isReticulation_iff N huv ho ⟨a, hau⟩).mpr hab.1
        · exact (contractStackArc_isReticulation_iff N huv ho ⟨b, hbu⟩).mpr hab.2.1
        · rw [contractStackArc_adj_iff]
          exact Or.inl hab.2.2
  | refl => exact sinkSetoid_refl _ _
  | symm _ _ _ ih => exact sinkSetoid_symm _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact sinkSetoid_trans _ ih₁ ih₂

/-- Contracting a stack arc preserves the stack identification up to isomorphism
(`orchard2.tex:210`). -/
theorem stackId_contractStackArc_iso (N : PhylogeneticNetwork X V) {u v : V}
    (huv : N.IsStackArc u v) (ho : N.IsOrchard) :
    @Isomorphic X
      (@Sink X (ContractVerts N u v) (by classical exact inferInstance)
        (contractStackArc N huv ho))
      (Sink N) (by classical exact inferInstance) (by classical exact inferInstance)
      (@stackId X (ContractVerts N u v) (by classical exact inferInstance)
        (contractStackArc N huv ho) (@lemo1 X V _ N u v huv ho)) (stackId N ho) := by
  classical
  let N' := contractStackArc N huv ho
  have huv' := (N.isStackArc_iff).mp huv
  have hne_vu : v ≠ u := (N.acyclic.isLoopless.ne_of_adj huv'.2.2).symm
  let p : V → ContractVerts N u v := fun w ↦ if hw : w = u then ⟨v, hne_vu⟩ else ⟨w, hw⟩
  have hp_r : ∀ w : V, (sinkSetoid N).r (p w).1 w := fun w ↦ by
    dsimp only [p]
    split_ifs with hwu
    · rw [hwu]
      exact sinkSetoid_symm N (sinkSetoid_of_isStackArc N huv)
    · exact sinkSetoid_refl N w
  have hp_self : ∀ x : ContractVerts N u v, p x.1 = x := fun x ↦ Subtype.ext (by
    dsimp only [p]
    simp [x.2])
  let qEquiv : Sink N' ≃ Sink N :=
    { toFun := Quotient.lift (fun x : ContractVerts N u v ↦ Quotient.mk (sinkSetoid N) x.1)
        (fun _ _ h ↦ Quotient.sound (contractStackArc_sinkSetoid_mp huv ho h))
      invFun := Quotient.lift (fun w : V ↦ Quotient.mk (sinkSetoid N') (p w))
        (fun _ _ h ↦ Quotient.sound (contractStackArc_sinkSetoid_mpr huv ho h))
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h x => rw [Quotient.lift_mk, Quotient.lift_mk, hp_self x]
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h w =>
          rw [Quotient.lift_mk, Quotient.lift_mk]
          exact Quotient.sound (hp_r w) }
  have hqEquiv_mk : ∀ x : ContractVerts N u v,
      qEquiv (Quotient.mk (sinkSetoid N') x) = Quotient.mk (sinkSetoid N) x.1 := fun _ ↦ rfl
  rw [isomorphic_iff]
  refine ⟨{ toIso := { toEquiv := qEquiv, map_rel_iff' := fun {q₁ q₂} ↦ ?_ }, leaf_eq := ?_ }⟩
  · induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y =>
        rw [hqEquiv_mk, hqEquiv_mk, stackId_adj_iff, stackId_adj_iff]
        refine ⟨fun ⟨hne, a, b, ha, hb, hab⟩ ↦ ?_, fun ⟨hne, x', y', hx', hy', hxy⟩ ↦ ?_⟩
        · have hne_xy : Quotient.mk (sinkSetoid N') x ≠ Quotient.mk (sinkSetoid N') y := fun h ↦
            hne (congrArg qEquiv h)
          have hax : (sinkSetoid N).r a x.1 := Quotient.exact ha
          have hby : (sinkSetoid N).r b y.1 := Quotient.exact hb
          have hau : a ≠ u := fun h ↦ by
            have hbv : b = v :=
              ((N.adj_iff_eq_retChild huv'.1).mp (h ▸ hab)).trans
                ((N.adj_iff_eq_retChild huv'.1).mp huv'.2.2).symm
            exact hne ((Quotient.sound (h ▸ hax)).symm.trans
              ((Quotient.sound (sinkSetoid_of_isStackArc N huv)).trans
                (Quotient.sound (hbv ▸ hby))))
          have hp_a : Quotient.mk (sinkSetoid N') ⟨a, hau⟩ = Quotient.mk (sinkSetoid N') x := by
            have := congrArg qEquiv.symm ha
            have ha_eq : p a = ⟨a, hau⟩ := by simp [p, hau]
            simpa [qEquiv, ha_eq, hp_self] using this
          by_cases hbu : b = u
          · have hpu : p b = ⟨v, hne_vu⟩ := by simp [p, hbu]
            have hp_b : Quotient.mk (sinkSetoid N') ⟨v, hne_vu⟩ =
                Quotient.mk (sinkSetoid N') y := by
              have := congrArg qEquiv.symm hb
              simpa [qEquiv, hpu, hp_self] using this
            refine ⟨hne_xy, ⟨a, hau⟩, ⟨v, hne_vu⟩, hp_a, hp_b, ?_⟩
            rw [contractStackArc_adj_iff]
            exact Or.inr ⟨rfl, hbu ▸ hab⟩
          · have hp_b : Quotient.mk (sinkSetoid N') ⟨b, hbu⟩ =
                Quotient.mk (sinkSetoid N') y := by
              have := congrArg qEquiv.symm hb
              have hb_eq : p b = ⟨b, hbu⟩ := by simp [p, hbu]
              simpa [qEquiv, hb_eq, hp_self] using this
            refine ⟨hne_xy, ⟨a, hau⟩, ⟨b, hbu⟩, hp_a, hp_b, ?_⟩
            rw [contractStackArc_adj_iff]
            exact Or.inl hab
        · have hne_xy : Quotient.mk (sinkSetoid N) x.1 ≠ Quotient.mk (sinkSetoid N) y.1 :=
            fun h ↦ hne (qEquiv.injective h)
          have hx'_eq : Quotient.mk (sinkSetoid N) x'.1 = Quotient.mk (sinkSetoid N) x.1 :=
            congrArg qEquiv hx'
          have hy'_eq : Quotient.mk (sinkSetoid N) y'.1 = Quotient.mk (sinkSetoid N) y.1 :=
            congrArg qEquiv hy'
          rw [contractStackArc_adj_iff] at hxy
          rcases hxy with h_old | ⟨hy'v, hx'u⟩
          · exact ⟨hne_xy, x'.1, y'.1, hx'_eq, hy'_eq, h_old⟩
          · have hu_eq : Quotient.mk (sinkSetoid N) u = Quotient.mk (sinkSetoid N) y.1 :=
              (Quotient.sound (sinkSetoid_of_isStackArc N huv)).trans (hy'v ▸ hy'_eq)
            exact ⟨hne_xy, x'.1, u, hx'_eq, hu_eq, hx'u⟩
  · intro x
    rw [stackId_leaf, Equiv.refl_apply, stackId_leaf]
    change qEquiv (Quotient.mk (sinkSetoid N') (N'.leaf x)) = Quotient.mk (sinkSetoid N) (N.leaf x)
    rw [hqEquiv_mk, contractStackArc_leaf_val]

private lemma stackId_isStackFree (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) :
    @PhylogeneticNetwork.IsStackFree X (Sink N) (by classical exact inferInstance)
      (stackId N ho) := by
  classical
  rw [PhylogeneticNetwork.isStackFree_iff]
  intro q₁ q₂ hst
  rw [PhylogeneticNetwork.isStackArc_iff] at hst
  rcases hst with ⟨hq₁, hq₂, hadj⟩
  rw [stackId_adj_iff] at hadj
  rcases hadj with ⟨hne, u₁, u₂, hu₁, hu₂, h12⟩
  have hu₁_eq : u₁ = sinkBottomQ N q₁ := eq_sinkBottomQ_of_adj_ne N hne hu₁ hu₂ h12
  have hret₁ : N.IsReticulation (sinkBottomQ N q₁) :=
    (stackId_isReticulation_iff N ho q₁).mp hq₁
  have hret₂ : N.IsReticulation (sinkBottomQ N q₂) :=
    (stackId_isReticulation_iff N ho q₂).mp hq₂
  have hrc : u₂ = N.retChild (sinkBottomQ N q₁) :=
    (N.adj_iff_eq_retChild hret₁).mp (hu₁_eq ▸ h12)
  have hnot : ¬ N.IsReticulation u₂ := by
    rw [hrc, ← sinkBottom_sinkBottomQ N q₁]
    exact sinkBottom_exit N (sinkBottomQ N q₁) (by rwa [sinkBottom_sinkBottomQ])
  have hu₂_ret : N.IsReticulation u₂ := (sinkSetoid_isReticulation_iff N
    (Quotient.exact (hu₂.trans (mk_sinkBottomQ N q₂).symm))).mpr hret₂
  exact hnot hu₂_ret

private lemma stackId_isOrchard_aux :
    ∀ n : ℕ, ∀ {X : Type u} {V : Type v} [Fintype V]
      (N : PhylogeneticNetwork X V) (ho : N.IsOrchard),
      Fintype.card V = n →
      @PhylogeneticNetwork.IsOrchard X (Sink N) (by classical exact inferInstance)
        (stackId N ho) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X V _ N ho hcard
    classical
    by_cases hsf : N.IsStackFree
    · exact ho.of_networkIsoAlong (stackId_iso_of_isStackFree N hsf ho)
    · rw [PhylogeneticNetwork.isStackFree_iff] at hsf
      push Not at hsf
      rcases hsf with ⟨u, v, huv⟩
      have hlt : @Fintype.card (ContractVerts N u v) (by classical exact inferInstance) < n :=
        hcard ▸ contractStackArc_card_lt N
      have ho_c := ih _ hlt (contractStackArc N huv ho) (lemo1 N huv ho) rfl
      exact isOrchard_of_iso (stackId_contractStackArc_iso N huv ho) ho_c

/-- **`Corollary stack1`** (`orchard2.tex:221-224`): for any orchard network `N`, its stack
identification `stackId N ho` is stack-free and orchard. -/
theorem stack1 (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) :
    @PhylogeneticNetwork.IsStackFree X (Sink N) (by classical exact inferInstance)
        (stackId N ho) ∧
      @PhylogeneticNetwork.IsOrchard X (Sink N) (by classical exact inferInstance)
        (stackId N ho) :=
  ⟨stackId_isStackFree N ho, stackId_isOrchard_aux (Fintype.card V) N ho rfl⟩

end Stack1Corollary

section Tuple2

/-- Tuple operation corresponding to identifying a stack arc (`orchard2.tex:343-347`):
sets column `j` to `none` (`-`) while leaving all other columns unchanged. -/
noncomputable def tupleIdentify {X T : Type*} (τ : X → T → Option ℕ) (j : T) :
    X → T → Option ℕ := by
  classical
  exact fun x i ↦ if i = j then none else τ x i

@[simp] theorem tupleIdentify_apply {X T : Type*} [DecidableEq T]
    (τ : X → T → Option ℕ) (j : T) (x : X) (i : T) :
    tupleIdentify τ j x i = if i = j then none else τ x i := by
  classical
  dsimp only [tupleIdentify]
  by_cases h : i = j <;> simp [h]

theorem tupleIdentify_apply_self {X T : Type*} (τ : X → T → Option ℕ) (j : T) (x : X) :
    tupleIdentify τ j x j = none := by
  classical
  simp

theorem tupleIdentify_apply_ne {X T : Type*} (τ : X → T → Option ℕ) (j : T) (x : X)
    {i : T} (hij : i ≠ j) :
    tupleIdentify τ j x i = τ x i := by
  classical
  simp [hij]

theorem pathCount_eq_of_isStackArc {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V)
    {u v : V} (huv : N.IsStackArc u v) (x : X) :
    pathCount N.acyclic u (N.leaf x) = pathCount N.acyclic v (N.leaf x) := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hne : u ≠ N.leaf x := fun h ↦ huv'.1.notMem_range_leaf ⟨x, h.symm⟩
  rw [pathCount_rec N.acyclic hne]
  have hchildren : Finset.univ.filter (fun z : V ↦ N.digraph.Adj u z) = {v} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [N.adj_iff_eq_retChild huv'.1]
    have hv_rc : N.retChild u = v := ((N.adj_iff_eq_retChild huv'.1).mp huv'.2.2).symm
    rw [hv_rc]
  rw [hchildren, Finset.sum_singleton]

theorem ancestralVec_eq_of_isStackArc {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V)
    {u v : V} (huv : N.IsStackArc u v) (x : X) :
    N.ancestralVec x ⟨u, ((N.isStackArc_iff).mp huv).1.notMem_range_leaf⟩ =
      N.ancestralVec x ⟨v, ((N.isStackArc_iff).mp huv).2.1.notMem_range_leaf⟩ := by
  rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
  exact pathCount_eq_of_isStackArc N huv x

theorem exists_clone_of_isStackArc {X V T : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {u v : V} (huv : N.IsStackArc u v)
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ) {j : T}
    (hj : ∀ x : X, τ x j =
      some (N.ancestralVec x ⟨u, ((N.isStackArc_iff).mp huv).1.notMem_range_leaf⟩)) :
    ∃ k : T, k ≠ j ∧ ∀ x : X, τ x j = τ x k := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hne_uv : u ≠ v := N.acyclic.isLoopless.ne_of_adj huv'.2.2
  let uNL : N.NonLeaf := ⟨u, huv'.1.notMem_range_leaf⟩
  let vNL : N.NonLeaf := ⟨v, huv'.2.1.notMem_range_leaf⟩
  have hne_NL : uNL ≠ vNL := fun h ↦ hne_uv (congrArg Subtype.val h)
  rw [matchesTuple_iff] at hτ
  rcases hτ with ⟨e, he⟩
  have hj_some : ∀ x : X, (τ x j).isSome := fun x ↦ by simp [hj x]
  let j' : {i : T // ∀ x : X, (τ x i).isSome} := ⟨j, hj_some⟩
  have hvec_j : ∀ x : X, N.ancestralVec x (e j') = N.ancestralVec x uNL := fun x ↦
    (Option.some.inj ((he j' x).symm.trans (hj x)))
  let e₁ := e.trans (Equiv.swap (e j') uNL)
  have he₁ : ∀ (i : {i : T // ∀ x : X, (τ x i).isSome}) (x : X),
      τ x i.1 = some (N.ancestralVec x (e₁ i)) := fun i x ↦ by
    rw [he i x, Equiv.trans_apply]
    by_cases h1 : e i = e j'
    · rw [h1, Equiv.swap_apply_left, hvec_j x]
    · by_cases h2 : e i = uNL
      · rw [h2, Equiv.swap_apply_right, hvec_j x]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have he₁_j : e₁ j' = uNL := by dsimp only [e₁]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
  let k' := e₁.symm vNL
  have hkj : k'.1 ≠ j := fun h ↦ hne_NL (by
    have hk_eq : k' = j' := Subtype.ext h
    calc uNL = e₁ j' := he₁_j.symm
      _ = e₁ k' := congrArg e₁ hk_eq.symm
      _ = vNL := e₁.apply_symm_apply vNL)
  refine ⟨k'.1, hkj, fun x ↦ ?_⟩
  rw [hj x, he₁ k' x, e₁.apply_symm_apply vNL, ancestralVec_eq_of_isStackArc N huv x]

theorem contractStackArc_pathCount_eq {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (w : ContractVerts N u v) (x : X) :
    pathCount (@PhylogeneticNetwork.acyclic X (ContractVerts N u v)
        (by classical exact inferInstance) (contractStackArc N huv ho))
        w ((@PhylogeneticNetwork.leaf X (ContractVerts N u v)
          (by classical exact inferInstance) (contractStackArc N huv ho)) x) =
      pathCount N.acyclic w.1 (N.leaf x) := by
  classical
  let N' := contractStackArc N huv ho
  have huv' := (N.isStackArc_iff).mp huv
  have hne_vu : v ≠ u := (N.acyclic.isLoopless.ne_of_adj huv'.2.2).symm
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let dist : V → ℕ := fun z ↦ Fintype.card V - (e z).1
  have hrec : ∀ k : ℕ, ∀ z : ContractVerts N u v, dist z.1 = k →
      pathCount N'.acyclic z (N'.leaf x) = pathCount N.acyclic z.1 (N.leaf x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro z hzk
      by_cases hzx : z.1 = N.leaf x
      · have hz_leaf : z = N'.leaf x :=
          Subtype.ext (hzx.trans (contractStackArc_leaf_val N huv ho x).symm)
        rw [hz_leaf, pathCount_self, contractStackArc_leaf_val, pathCount_self]
      · have hz_ne : z ≠ N'.leaf x := fun h ↦
          hzx ((congrArg Subtype.val h).trans (contractStackArc_leaf_val N huv ho x))
        rw [pathCount_rec N'.acyclic hz_ne, pathCount_rec N.acyclic hzx]
        let f : ContractVerts N u v → V := fun c ↦
          if c.1 = v ∧ N.digraph.Adj z.1 u then u else c.1
        have hf_map : ∀ c ∈ Finset.univ.filter (fun c : ContractVerts N u v ↦ N'.digraph.Adj z c),
            f c ∈ Finset.univ.filter (fun d : V ↦ N.digraph.Adj z.1 d) := by
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          dsimp only [f]
          split_ifs with hcv
          · exact hcv.2
          · rw [contractStackArc_adj_iff] at hc
            exact hc.resolve_right hcv
        have hinj : ∀ c₁ ∈ (Finset.univ.filter (fun c : ContractVerts N u v ↦
                N'.digraph.Adj z c) : Set (ContractVerts N u v)),
            ∀ c₂ ∈ (Finset.univ.filter (fun c : ContractVerts N u v ↦
                N'.digraph.Adj z c) : Set (ContractVerts N u v)),
            f c₁ = f c₂ → c₁ = c₂ := by
          intro c₁ _ c₂ _ heq
          dsimp only [f] at heq
          split_ifs at heq with h1 h2 h2
          · exact Subtype.ext (h1.1.trans h2.1.symm)
          · exact absurd heq.symm c₂.2
          · exact absurd heq c₁.2
          · exact Subtype.ext heq
        have hsurj : ∀ d ∈ (Finset.univ.filter (fun d : V ↦ N.digraph.Adj z.1 d) : Set V),
            ∃ c ∈ Finset.univ.filter (fun c : ContractVerts N u v ↦ N'.digraph.Adj z c),
              f c = d := by
          intro d hd
          rw [Finset.mem_coe, Finset.mem_filter] at hd
          by_cases hdu : d = u
          · refine ⟨⟨v, hne_vu⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [contractStackArc_adj_iff]
              exact Or.inr ⟨rfl, hdu ▸ hd.2⟩
            · simp [f, hdu, hdu ▸ hd.2]
          · refine ⟨⟨d, hdu⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [contractStackArc_adj_iff]
              exact Or.inl hd.2
            · have hnot : ¬ (d = v ∧ N.digraph.Adj z.1 u) := fun ⟨hdv, hzu⟩ ↦
                not_adj_both_of_isStackArc ho huv z.1 ⟨hzu, hdv ▸ hd.2⟩
              simp [f, hnot]
        refine Finset.sum_nbij f hf_map hinj hsurj fun c hc ↦ ?_
        rw [Finset.mem_filter] at hc
        dsimp only [f]
        split_ifs with hcv
        · have he_lt : (e z.1).1 < (e c.1).1 :=
            lt_trans (he hcv.2) (he (hcv.1 ▸ huv'.2.2))
          have hlt : dist c.1 < k := by
            have hb : (e c.1).1 < Fintype.card V := (e c.1).2
            dsimp only [dist] at hzk ⊢
            omega
          rw [ih (dist c.1) hlt c rfl, hcv.1]
          exact (pathCount_eq_of_isStackArc N huv x).symm
        · have hadj : N.digraph.Adj z.1 c.1 := by
            have hc' := hc.2
            rw [contractStackArc_adj_iff] at hc'
            exact hc'.resolve_right hcv
          have he_lt : (e z.1).1 < (e c.1).1 := he hadj
          have hlt : dist c.1 < k := by
            have hb : (e c.1).1 < Fintype.card V := (e c.1).2
            dsimp only [dist] at hzk ⊢
            omega
          exact ih (dist c.1) hlt c rfl
  exact hrec (dist w.1) w rfl

private noncomputable def contractStackArcNonLeafEquiv {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard) :
    {w : N.NonLeaf // w.1 ≠ u} ≃
      (@PhylogeneticNetwork.NonLeaf X (ContractVerts N u v)
        (by classical exact inferInstance) (contractStackArc N huv ho)) :=
  { toFun := fun w ↦ ⟨⟨w.1.1, w.2⟩, by
      rintro ⟨x, hx⟩
      exact w.1.2 ⟨x, (contractStackArc_leaf_val N huv ho x).symm.trans (congrArg Subtype.val hx)⟩⟩
    invFun := fun w ↦ ⟨⟨w.1.1, by
      rintro ⟨x, hx⟩
      exact w.2 ⟨x, Subtype.ext (by rw [contractStackArc_leaf_val]; exact hx)⟩⟩, w.1.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- Repaired **`Lemma tuple2`** (`orchard2.tex:350-353`): deleting column `j` corresponding to
the source vertex `u` of a stack arc `(u, v)` in an orchard network `N` via `tupleIdentify τ j`
matches the ancestral profile of `contractStackArc N huv ho`. -/
theorem tuple2_repaired {X : Type u} {V : Type v} {T : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ) {j : T}
    (hj : ∀ x : X, τ x j =
      some (N.ancestralVec x ⟨u, ((N.isStackArc_iff).mp huv).1.notMem_range_leaf⟩)) :
    @MatchesTuple X (ContractVerts N u v) T (by classical exact inferInstance)
      (contractStackArc N huv ho) (tupleIdentify τ j) := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  let uNL : N.NonLeaf := ⟨u, huv'.1.notMem_range_leaf⟩
  have hj_some : ∀ x : X, (τ x j).isSome := fun x ↦ by simp [hj x]
  let j' : {i : T // ∀ x : X, (τ x i).isSome} := ⟨j, hj_some⟩
  rw [matchesTuple_iff] at hτ ⊢
  rcases hτ with ⟨e, he⟩
  have hvec_j : ∀ x : X, N.ancestralVec x (e j') = N.ancestralVec x uNL := fun x ↦
    Option.some.inj ((he j' x).symm.trans (hj x))
  let e₁ : {i : T // ∀ x : X, (τ x i).isSome} ≃ N.NonLeaf :=
    e.trans (Equiv.swap (e j') uNL)
  have he₁ : ∀ (i : {i : T // ∀ x : X, (τ x i).isSome}) (x : X),
      τ x i.1 = some (N.ancestralVec x (e₁ i)) := fun i x ↦ by
    rw [he i x, Equiv.trans_apply]
    by_cases h1 : e i = e j'
    · rw [h1, Equiv.swap_apply_left, hvec_j x]
    · by_cases h2 : e i = uNL
      · rw [h2, Equiv.swap_apply_right, hvec_j x]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have he₁_j : e₁ j' = uNL := by dsimp only [e₁]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
  obtain ⟨x₀⟩ := N.nonempty_leaves
  have hdom : ∀ i : T, (∀ x : X, (tupleIdentify τ j x i).isSome) ↔
      (i ≠ j ∧ ∀ x : X, (τ x i).isSome) := by
    intro i
    refine ⟨fun h ↦ ?_, fun ⟨hij, hsome⟩ x ↦ by simp [hij, hsome x]⟩
    have hx₀ := h x₀
    by_cases hij : i = j
    · simp [hij] at hx₀
    · refine ⟨hij, fun x ↦ ?_⟩
      have hx := h x
      simp only [tupleIdentify_apply_ne τ j x hij] at hx
      exact hx
  let e_dom : {i : T // ∀ x : X, (tupleIdentify τ j x i).isSome} ≃
      {i : {i : T // ∀ x : X, (τ x i).isSome} // i ≠ j'} :=
    { toFun := fun i ↦ ⟨⟨i.1, ((hdom i.1).mp i.2).2⟩, fun heq ↦
        ((hdom i.1).mp i.2).1 (congrArg Subtype.val heq)⟩
      invFun := fun i ↦ ⟨i.1.1, (hdom i.1.1).mpr ⟨fun heq ↦ i.2 (Subtype.ext heq), i.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e_mid : {i : {i : T // ∀ x : X, (τ x i).isSome} // i ≠ j'} ≃
      {w : N.NonLeaf // w.1 ≠ u} :=
    { toFun := fun i ↦ ⟨e₁ i.1, fun heq ↦ i.2 (e₁.injective ((Subtype.ext heq).trans he₁_j.symm))⟩
      invFun := fun w ↦ ⟨e₁.symm w.1, fun heq ↦ w.2 (by
        have h1 : e₁ (e₁.symm w.1) = e₁ j' := congrArg e₁ heq
        rw [e₁.apply_symm_apply, he₁_j] at h1
        exact congrArg Subtype.val h1)⟩
      left_inv := fun i ↦ Subtype.ext (e₁.symm_apply_apply i.1)
      right_inv := fun w ↦ Subtype.ext (e₁.apply_symm_apply w.1) }
  let e_all := e_dom.trans (e_mid.trans (contractStackArcNonLeafEquiv N huv ho))
  refine ⟨e_all, fun i x ↦ ?_⟩
  have hij : i.1 ≠ j := ((hdom i.1).mp i.2).1
  have hstep : τ x i.1 = some (N.ancestralVec x (e₁ (e_dom i).1)) := he₁ (e_dom i).1 x
  rw [tupleIdentify_apply_ne τ j x hij, hstep]
  congr 1
  rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
  exact (contractStackArc_pathCount_eq N huv ho (e_all i).1 x).symm

/-- Variant of `tuple2_repaired` using a clone column `k` of `j` tied to `v`. -/
theorem tuple2_of_two_clones {X : Type u} {V : Type v} {T : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ) {j k : T}
    (hclone : ∀ x : X, τ x j = τ x k)
    (hk : ∀ x : X, τ x k =
      some (N.ancestralVec x ⟨v, ((N.isStackArc_iff).mp huv).2.1.notMem_range_leaf⟩)) :
    @MatchesTuple X (ContractVerts N u v) T (by classical exact inferInstance)
      (contractStackArc N huv ho) (tupleIdentify τ j) :=
  tuple2_repaired huv ho hτ fun x ↦ by
    rw [hclone x, hk x, ancestralVec_eq_of_isStackArc N huv x]

theorem tuple2_canonical {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard) :
    @MatchesTuple X (ContractVerts N u v) N.NonLeaf (by classical exact inferInstance)
      (contractStackArc N huv ho)
      (tupleIdentify (canonicalTuple N) ⟨u, ((N.isStackArc_iff).mp huv).1.notMem_range_leaf⟩) :=
  tuple2_repaired huv ho (matchesTuple_canonicalTuple N) fun x ↦ canonicalTuple_apply N x _

theorem tuple2_iso {X : Type u} {V V' : Type v} {T : Type*} [Fintype V] [Fintype V']
    {N : PhylogeneticNetwork X V} {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {N' : PhylogeneticNetwork X V'}
    (φ : @NetworkIso X (ContractVerts N u v) V' (by classical exact inferInstance) _
      (contractStackArc N huv ho) N')
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ) {j : T}
    (hj : ∀ x : X, τ x j =
      some (N.ancestralVec x ⟨u, ((N.isStackArc_iff).mp huv).1.notMem_range_leaf⟩)) :
    MatchesTuple N' (tupleIdentify τ j) :=
  @MatchesTuple.of_iso X (ContractVerts N u v) V' T (by classical exact inferInstance) _
    (contractStackArc N huv ho) N' (tupleIdentify τ j) φ (tuple2_repaired huv ho hτ hj)

end Tuple2

end

end Papers.arxiv_2012_00109
