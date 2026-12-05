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

public import Papers.arxiv_2012_01102.Part1_GSInNPChecker
import PaperLib.Computability.Complexity.BinaryArith.Basic

/-!
# Completeness and Polynomial Size Bound for `GS` Proof Certificates

Proves completeness of the fixed-stride certificate verifier `verifyGSProof` from
`Part1_GSInNPChecker` together with an explicit cubic binary witness-length bound
`gsWitnessBoundPoly` in the bit-length of `encodeGraph G` (`verifyGSProof_complete`).
Uses only standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic Computability

public section

/-! ### 1. Exact-Length Sequential Chains and Label Preservation in `GS` -/

/-- Existence of a `k`-step sequential `S`-derivation chain from `H` to `G`. -/
private def HasSeqChain (S : System) (H G : Graph) (k : ℕ) : Prop :=
  ∃ gs : List Graph, gs.length = k + 1 ∧
    GraphEquiv H (gs.getD 0 unitGraph) ∧
    GraphEquiv (gs.getD k unitGraph) G ∧
    ∀ t < k, SeqStep S (gs.getD t unitGraph) (gs.getD (t + 1) unitGraph)

private lemma hasSeqChain_iso_left {S : System} {H' H G : Graph} {k : ℕ}
    (h : GraphEquiv H' H) (hc : HasSeqChain S H G k) : HasSeqChain S H' G k := by
  rcases hc with ⟨gs, hlen, h0, hk, hsteps⟩
  exact ⟨gs, hlen, def_equiv_trans h h0, hk, hsteps⟩

private lemma hasSeqChain_iso_right {S : System} {H G G' : Graph} {k : ℕ}
    (hc : HasSeqChain S H G k) (h : GraphEquiv G G') : HasSeqChain S H G' k := by
  rcases hc with ⟨gs, hlen, h0, hk, hsteps⟩
  exact ⟨gs, hlen, h0, def_equiv_trans hk h, hsteps⟩

private lemma hasSeqChain_trans {S : System} {H M G : Graph} {k₁ k₂ : ℕ}
    (h₁ : HasSeqChain S H M k₁) (h₂ : HasSeqChain S M G k₂) :
    HasSeqChain S H G (k₁ + k₂) := by
  rcases h₁ with ⟨gs₁, hlen₁, h0₁, hk₁, hs₁⟩
  rcases h₂ with ⟨gs₂, hlen₂, h0₂, hk₂, hs₂⟩
  by_cases hk₁0 : k₁ = 0
  · subst hk₁0
    rw [zero_add]
    exact ⟨gs₂, hlen₂, def_equiv_trans (def_equiv_trans h0₁ hk₁) h0₂, hk₂, hs₂⟩
  · refine ⟨gs₁.take k₁ ++ gs₂, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_take, hlen₁, hlen₂]; omega
    · have hget0 : (gs₁.take k₁ ++ gs₂).getD 0 unitGraph = gs₁.getD 0 unitGraph := by
        rw [List.getD_eq_getElem (hn := by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_take,
          List.getD_eq_getElem (hn := by omega)]
      rw [hget0]; exact h0₁
    · have hgetk : (gs₁.take k₁ ++ gs₂).getD (k₁ + k₂) unitGraph = gs₂.getD k₂ unitGraph := by
        have htk : (gs₁.take k₁).length = k₁ := by simp [hlen₁]
        rw [List.getD_eq_getElem (hn := by simp [htk, hlen₂]),
          List.getElem_append_right (by omega)]
        simp only [htk, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem (hn := by omega)]
      rw [hgetk]; exact hk₂
    · intro t ht
      have htk : (gs₁.take k₁).length = k₁ := by simp [hlen₁]
      by_cases ht1 : t + 1 < k₁
      · have hg1 : (gs₁.take k₁ ++ gs₂).getD t unitGraph = gs₁.getD t unitGraph := by
          rw [List.getD_eq_getElem (hn := by simp [htk, hlen₂]; omega),
            List.getElem_append_left (by omega), List.getElem_take,
            List.getD_eq_getElem (hn := by omega)]
        have hg2 : (gs₁.take k₁ ++ gs₂).getD (t + 1) unitGraph = gs₁.getD (t + 1) unitGraph := by
          rw [List.getD_eq_getElem (hn := by simp [htk, hlen₂]; omega),
            List.getElem_append_left (by omega), List.getElem_take,
            List.getD_eq_getElem (hn := by omega)]
        rw [hg1, hg2]; exact hs₁ t (by omega)
      · by_cases hteq : t + 1 = k₁
        · have hg1 : (gs₁.take k₁ ++ gs₂).getD t unitGraph = gs₁.getD t unitGraph := by
            rw [List.getD_eq_getElem (hn := by simp [htk, hlen₂]; omega),
              List.getElem_append_left (by omega), List.getElem_take,
              List.getD_eq_getElem (hn := by omega)]
          have hg2 : (gs₁.take k₁ ++ gs₂).getD (t + 1) unitGraph = gs₂.getD 0 unitGraph := by
            rw [hteq]
            have hlt : k₁ < (gs₁.take k₁ ++ gs₂).length := by simp [htk, hlen₂]
            rw [List.getD_eq_getElem (hn := hlt), List.getElem_append_right (by omega)]
            simp only [htk, Nat.sub_self]
            rw [List.getD_eq_getElem (hn := by omega)]
          rw [hg1, hg2]
          exact (hs₁ t (by omega)).iso_right (by rw [hteq]; exact def_equiv_trans hk₁ h0₂)
        · have hge : k₁ ≤ t := by omega
          have hg1 : (gs₁.take k₁ ++ gs₂).getD t unitGraph = gs₂.getD (t - k₁) unitGraph := by
            rw [List.getD_eq_getElem (hn := by simp [htk, hlen₂]; omega),
              List.getElem_append_right (by omega)]
            simp only [htk]
            rw [List.getD_eq_getElem (hn := by omega)]
          have hg2 : (gs₁.take k₁ ++ gs₂).getD (t + 1) unitGraph =
              gs₂.getD (t - k₁ + 1) unitGraph := by
            rw [List.getD_eq_getElem (hn := by simp [htk, hlen₂]; omega),
              List.getElem_append_right (by omega)]
            simp only [htk, show t + 1 - k₁ = t - k₁ + 1 by omega]
            rw [List.getD_eq_getElem (hn := by omega)]
          rw [hg1, hg2]; exact hs₂ (t - k₁) (by omega)

private lemma hasSeqChain_plug {S : System} (C : Graph) (R : Set (Fin C.card))
    {H G : Graph} {k : ℕ} (hc : HasSeqChain S H G k) :
    HasSeqChain S (contextPlug C R H) (contextPlug C R G) k := by
  rcases hc with ⟨gs, hlen, ⟨e0⟩, ⟨ek⟩, hs⟩
  refine ⟨gs.map (contextPlug C R), by simp [hlen], ?_, ?_, ?_⟩
  · have hget0 : (gs.map (contextPlug C R)).getD 0 unitGraph =
        contextPlug C R (gs.getD 0 unitGraph) := by
      rw [List.getD_eq_getElem (hn := by simp [hlen]), List.getElem_map,
        List.getD_eq_getElem (hn := by omega)]
    rw [hget0]
    exact ⟨SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) e0 (fun _ ↦ Iff.rfl)⟩
  · have hgetk : (gs.map (contextPlug C R)).getD k unitGraph =
        contextPlug C R (gs.getD k unitGraph) := by
      rw [List.getD_eq_getElem (hn := by simp [hlen]), List.getElem_map,
        List.getD_eq_getElem (hn := by omega)]
    rw [hgetk]
    exact ⟨SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl C) ek (fun _ ↦ Iff.rfl)⟩
  · intro t ht
    have hg1 : (gs.map (contextPlug C R)).getD t unitGraph =
        contextPlug C R (gs.getD t unitGraph) := by
      rw [List.getD_eq_getElem (hn := by simp [hlen]; omega), List.getElem_map,
        List.getD_eq_getElem (hn := by omega)]
    have hg2 : (gs.map (contextPlug C R)).getD (t + 1) unitGraph =
        contextPlug C R (gs.getD (t + 1) unitGraph) := by
      rw [List.getD_eq_getElem (hn := by simp [hlen]; omega), List.getElem_map,
        List.getD_eq_getElem (hn := by omega)]
    rw [hg1, hg2]; exact (hs t ht).plug C R

private lemma hasSeqChain_compose_update {S : System} {n : ℕ} (Q : SimpleGraph (Fin n))
    (M : Fin n → Graph) (i : Fin n) {X : Graph} {k : ℕ} (hc : HasSeqChain S (M i) X k) :
    HasSeqChain S (skeletonCompose Q M) (skeletonCompose Q (Function.update M i X)) k := by
  let C := skeletonCompose Q (Function.update M i unitGraph)
  let R : Set (Fin C.card) := {v | Q.Adj (finSigmaFinEquiv.symm v).1 i}
  have e1 : GraphIso (skeletonCompose Q M) (contextPlug C R (M i)) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp)).trans
      (composeUpdateAsPlugIso Q M i (M i))
  have e2 : GraphIso (skeletonCompose Q (Function.update M i X)) (contextPlug C R X) :=
    composeUpdateAsPlugIso Q M i X
  exact hasSeqChain_iso_right (hasSeqChain_iso_left ⟨e1⟩ (hasSeqChain_plug C R hc)) ⟨e2.symm⟩

private lemma hasSeqChain_of_derivation {S : System} {H G : Graph} (d : Derivation S H G) :
    HasSeqChain S H G d.length := by
  induction d with
  | id A =>
    change HasSeqChain S A A (OpenDeriv.id A).length
    rw [LinearLogic.OpenDeriv.length_id]
    exact ⟨[A], rfl, def_equiv_refl A, def_equiv_refl A, fun t ht ↦ by omega⟩
  | @iso G₁ G₂ e =>
    change HasSeqChain S G₁ G₂ (OpenDeriv.iso e).length
    rw [LinearLogic.OpenDeriv.length_iso]
    exact ⟨[G₁], rfl, def_equiv_refl G₁, ⟨e⟩, fun t ht ↦ by omega⟩
  | @step A B r hr hab =>
    change HasSeqChain S A B (OpenDeriv.step r hr hab).length
    rw [LinearLogic.OpenDeriv.length_step]
    refine ⟨[A, B], rfl, def_equiv_refl A, def_equiv_refl B, fun t ht ↦ ?_⟩
    have ht0 : t = 0 := by omega
    subst ht0
    exact ⟨unitGraph, ∅, A, B, r, hr, hab,
      ⟨((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph A).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar A)).symm⟩,
      ⟨((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph B).trans
        (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar B)).symm⟩⟩
  | @comp G₁ G₂ G₃ d₁ d₂ ih₁ ih₂ =>
    change HasSeqChain S G₁ G₃ (d₁.comp d₂).length
    rw [LinearLogic.OpenDeriv.length_comp]
    exact hasSeqChain_trans ih₁ ih₂
  | @compose n Q F₁ F₂ ds ih =>
    change HasSeqChain S (skeletonCompose Q F₁) (skeletonCompose Q F₂)
      (OpenDeriv.compose Q ds).length
    rw [LinearLogic.OpenDeriv.length_compose]
    have haux : ∀ m (hm : m ≤ n),
        HasSeqChain S (skeletonCompose Q F₁)
          (skeletonCompose Q (fun i : Fin n ↦ if i.1 < m then F₂ i else F₁ i))
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), (ds i).length) := by
      intro m hm
      induction m with
      | zero =>
        have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < 0), (ds i).length = 0 := by
          simp
        rw [hsum]
        have heq : (fun i : Fin n ↦ if i.1 < 0 then F₂ i else F₁ i) = F₁ := by funext i; simp
        rw [heq]
        exact ⟨[skeletonCompose Q F₁], rfl, def_equiv_refl _, def_equiv_refl _,
          fun t ht ↦ by omega⟩
      | succ m ihm =>
        let idx : Fin n := ⟨m, hm⟩
        let M : Fin n → Graph := fun i ↦ if i.1 < m then F₂ i else F₁ i
        have hMi : M idx = F₁ idx := by simp [M, idx]
        have hupd : Function.update M idx (F₂ idx) =
            fun i : Fin n ↦ if i.1 < m + 1 then F₂ i else F₁ i := by
          funext i
          by_cases h : i = idx
          · subst h; simp [idx]
          · have hne : i.1 ≠ m := fun heq ↦ h (Fin.ext heq)
            simp only [Function.update_of_ne h, M]
            by_cases hlt : i.1 < m
            · simp [hlt, show i.1 < m + 1 by omega]
            · simp [hlt, show ¬ i.1 < m + 1 by omega]
        have hfil : Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 1) =
            insert idx (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]; omega
        have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < m) := by simp [idx]
        rw [hfil, Finset.sum_insert hnotmem, add_comm (ds idx).length]
        have hstep : HasSeqChain S (skeletonCompose Q M)
            (skeletonCompose Q (Function.update M idx (F₂ idx))) (ds idx).length :=
          hasSeqChain_compose_update Q M idx (hMi.symm ▸ ih idx)
        rw [hupd] at hstep
        exact hasSeqChain_trans (ihm (Nat.le_of_succ_le hm)) hstep
    have hfin := haux n le_rfl
    have heq : (fun i : Fin n ↦ if i.1 < n then F₂ i else F₁ i) = F₂ := by funext i; simp [i.isLt]
    have hfil : Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ := by
      ext i; simp
    rw [heq, hfil] at hfin
    exact hfin

private lemma seqStep_GS_card_le_and_labels {H₁ H₂ : Graph} (hs : SeqStep GS H₁ H₂) :
    H₁.card ≤ H₂.card ∧ ∀ u : Fin H₁.card, ∃ v : Fin H₂.card, H₁.label u = H₂.label v := by
  rcases hs with ⟨C, R, A, B, r, hr, hab, ⟨e1⟩, ⟨e2⟩⟩
  have hAB : A.card ≤ B.card ∧ ∀ x : Fin A.card, ∃ y : Fin B.card, A.label x = B.label y := by
    rw [GS_eq] at hr
    rcases hr with rfl | rfl | rfl
    · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
      exact ⟨Nat.zero_le _, fun x ↦ Fin.elim0 x⟩
    · rcases ssdr_iff.mp hab with ⟨B₀, S, A₀, _, _, rfl, rfl⟩
      let eA := SimpleGraph.FinVertexLabeledGraph.plugIso B₀ S A₀
      let eB := SimpleGraph.FinVertexLabeledGraph.parIso B₀ A₀
      refine ⟨by
        change (SimpleGraph.FinVertexLabeledGraph.plug B₀ S A₀).card ≤
          (SimpleGraph.FinVertexLabeledGraph.par B₀ A₀).card
        rw [SimpleGraph.FinVertexLabeledGraph.plug_card,
          SimpleGraph.FinVertexLabeledGraph.par_card],
        fun x ↦ ⟨eB.symm (eA x), ?_⟩⟩
      have h1 := eA.map_label x
      have h2 := eB.symm.map_label (eA x)
      change (SimpleGraph.FinVertexLabeledGraph.plug B₀ S A₀).toLabeledGraph.label x =
        (SimpleGraph.FinVertexLabeledGraph.par B₀ A₀).toLabeledGraph.label (eB.symm (eA x))
      rw [← h1, h2]
      cases eA x <;> rfl
    · rcases pdr_iff.mp hab with ⟨m, P, M, N_f, _, _, _, rfl, rfl⟩
      let eTop := SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin m))
        (fun i ↦ parGraph (M i) (N_f i))
      let ePar (i : Fin m) := SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N_f i)
      let eP := SimpleGraph.FinVertexLabeledGraph.parIso (skeletonCompose Pᶜ M)
        (skeletonCompose P N_f)
      let eM := SimpleGraph.FinVertexLabeledGraph.composeIso Pᶜ M
      let eN := SimpleGraph.FinVertexLabeledGraph.composeIso P N_f
      let eA := eTop.toEquiv.trans
        ((Equiv.sigmaCongrRight fun i ↦ (ePar i).toEquiv).trans (Equiv.sigmaSumDistrib _ _))
      let eB := eP.toEquiv.trans (Equiv.sumCongr eM.toEquiv eN.toEquiv)
      have hcard : (bigTensGraph (fun i ↦ parGraph (M i) (N_f i))).card =
          (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N_f)).card := by
        have h := Fintype.card_congr (eA.trans eB.symm)
        simp only [Fintype.card_fin] at h
        exact h
      refine ⟨le_of_eq hcard, fun x ↦ ⟨eB.symm (eA x), ?_⟩⟩
      have hx1 := eTop.map_label x
      rcases htop : eTop x with ⟨i, xu⟩
      rw [htop, SimpleGraph.LabeledGraph.compose_label_mk] at hx1
      have hxp := (ePar i).map_label xu
      rcases hpar : ePar i xu with um | un
      · have hea : eA x = .inl ⟨i, um⟩ := by
          have h1 : eA x = Equiv.sigmaSumDistrib (fun k ↦ Fin (M k).card) (fun k ↦ Fin (N_f k).card)
              (Equiv.sigmaCongrRight (fun j ↦ (ePar j).toEquiv) (eTop x)) := rfl
          rw [h1, htop, Equiv.sigmaCongrRight_apply]
          change Equiv.sigmaSumDistrib (fun k ↦ Fin (M k).card) (fun k ↦ Fin (N_f k).card)
            ⟨i, ePar i xu⟩ = _
          rw [hpar]; rfl
        rw [hea]
        have hb1 := eP.symm.map_label (.inl (eM.symm ⟨i, um⟩))
        have hb2 := eM.symm.map_label ⟨i, um⟩
        rw [SimpleGraph.LabeledGraph.par_label_inl] at hb1
        rw [SimpleGraph.LabeledGraph.compose_label_mk] at hb2
        rw [hpar, SimpleGraph.LabeledGraph.par_label_inl] at hxp
        exact (hb1.trans (hb2.trans (hxp.trans hx1))).symm
      · have hea : eA x = .inr ⟨i, un⟩ := by
          have h1 : eA x = Equiv.sigmaSumDistrib (fun k ↦ Fin (M k).card) (fun k ↦ Fin (N_f k).card)
              (Equiv.sigmaCongrRight (fun j ↦ (ePar j).toEquiv) (eTop x)) := rfl
          rw [h1, htop, Equiv.sigmaCongrRight_apply]
          change Equiv.sigmaSumDistrib (fun k ↦ Fin (M k).card) (fun k ↦ Fin (N_f k).card)
            ⟨i, ePar i xu⟩ = _
          rw [hpar]; rfl
        rw [hea]
        have hb1 := eP.symm.map_label (.inr (eN.symm ⟨i, un⟩))
        have hb2 := eN.symm.map_label ⟨i, un⟩
        rw [SimpleGraph.LabeledGraph.par_label_inr] at hb1
        rw [SimpleGraph.LabeledGraph.compose_label_mk] at hb2
        rw [hpar, SimpleGraph.LabeledGraph.par_label_inr] at hxp
        exact (hb1.trans (hb2.trans (hxp.trans hx1))).symm
  have hc1 : H₁.card = C.card + A.card := e1.card_eq
  have hc2 : H₂.card = C.card + B.card := e2.card_eq
  refine ⟨by omega, fun u ↦ ?_⟩
  let ep1 := SimpleGraph.LabeledGraph.Iso.trans e1 (SimpleGraph.FinVertexLabeledGraph.plugIso C R A)
  let ep2 := SimpleGraph.LabeledGraph.Iso.trans e2 (SimpleGraph.FinVertexLabeledGraph.plugIso C R B)
  have hu := ep1.map_label u
  rcases hpu : ep1 u with c | a
  · refine ⟨ep2.symm (.inl c), ?_⟩
    have hv := ep2.symm.map_label (.inl c)
    rw [hpu, SimpleGraph.LabeledGraph.plug_label_inl] at hu
    rw [SimpleGraph.LabeledGraph.plug_label_inl] at hv
    exact hu.symm.trans hv.symm
  · obtain ⟨b, hab_lbl⟩ := hAB.2 a
    refine ⟨ep2.symm (.inr b), ?_⟩
    have hv := ep2.symm.map_label (.inr b)
    rw [hpu, SimpleGraph.LabeledGraph.plug_label_inr] at hu
    rw [SimpleGraph.LabeledGraph.plug_label_inr] at hv
    exact hu.symm.trans (hab_lbl.trans hv.symm)

/-! ### 2. Fixed-Stride Certificate Block Builders and Lookup Lemmas -/

private noncomputable def adjEntry (H : Graph) (u v : ℕ) : ℕ :=
  if hu : u < H.card then
    if hv : v < H.card then
      let _ := Classical.decRel H.graph.Adj
      if H.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩ then 1 else 0
    else 0
  else 0

private noncomputable def mkGraphBlock (N : ℕ) (H : Graph) : List ℕ :=
  H.card ::
    ((List.range N).map fun v ↦
      if hv : v < H.card then atomToNat (H.label ⟨v, hv⟩) else 0) ++
    ((List.range (N * N)).map fun p ↦ adjEntry H (p / N) (p % N))

private lemma mkGraphBlock_length (N : ℕ) (H : Graph) :
    (mkGraphBlock N H).length = gStride N := by
  simp only [mkGraphBlock, gStride_def, List.cons_append, List.length_cons, List.length_append,
    List.length_map, List.length_range]
  omega

private lemma mkGraphBlock_getD_zero (N : ℕ) (H : Graph) :
    (mkGraphBlock N H).getD 0 0 = H.card := by
  simp [mkGraphBlock]

private lemma mkGraphBlock_getD_lbl (N : ℕ) (H : Graph) {v : ℕ} (hv : v < N) :
    (mkGraphBlock N H).getD (1 + v) 0 =
      if h : v < H.card then atomToNat (H.label ⟨v, h⟩) else 0 := by
  have hidx : 1 + v = v + 1 := by omega
  have hlt : v + 1 < (mkGraphBlock N H).length := by rw [mkGraphBlock_length, gStride_def]; omega
  rw [hidx, List.getD_eq_getElem (hn := hlt)]
  simp only [mkGraphBlock, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp [hv]), List.getElem_map, List.getElem_range]

private lemma mkGraphBlock_getD_adj (N : ℕ) (H : Graph) {u v : ℕ} (hu : u < N) (hv : v < N) :
    (mkGraphBlock N H).getD (1 + N + u * N + v) 0 = adjEntry H u v := by
  have hNpos : 0 < N := Nat.zero_lt_of_lt hu
  have hp : u * N + v < N * N := by
    calc u * N + v < u * N + N := Nat.add_lt_add_left hv _
      _ = (u + 1) * N := by rw [Nat.succ_mul]
      _ ≤ N * N := Nat.mul_le_mul_right N hu
  have hidx : 1 + N + u * N + v = (N + (u * N + v)) + 1 := by omega
  have hlt : (N + (u * N + v)) + 1 < (mkGraphBlock N H).length := by
    rw [mkGraphBlock_length, gStride_def]; omega
  rw [hidx, List.getD_eq_getElem (hn := hlt)]
  simp only [mkGraphBlock, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_map,
    List.getElem_range]
  have hdiv : (u * N + v) / N = u := by
    rw [mul_comm u N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hv, add_zero]
  have hmod : (u * N + v) % N = v := by
    rw [mul_comm u N, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  rw [hdiv, hmod]

private lemma mkGraphBlock_mem_bound (N : ℕ) (H : Graph) (hHN : H.card ≤ N)
    {x : ℕ} (hx : x ∈ mkGraphBlock N H) :
    x ≤ N ∨ ∃ v : Fin H.card, x = atomToNat (H.label v) := by
  simp only [mkGraphBlock, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range] at hx
  rcases hx with rfl | ⟨v, _, rfl⟩ | ⟨p, _, rfl⟩
  · exact Or.inl hHN
  · by_cases hv : v < H.card
    · right; exact ⟨⟨v, hv⟩, by simp [hv]⟩
    · left; simp [hv]
  · left; unfold adjEntry; split_ifs <;> (try dsimp only) <;> omega

private def mkStepBlock (N tag p1 p2 : ℕ) (fmap role : ℕ → ℕ) (padj : ℕ → ℕ → Bool) : List ℕ :=
  [tag, p1, p2] ++
    ((List.range N).map fmap) ++
    ((List.range N).map role) ++
    ((List.range (N * N)).map fun p ↦ if padj (p / N) (p % N) then 1 else 0)

private lemma mkStepBlock_length (N tag p1 p2 : ℕ) (fmap role : ℕ → ℕ) (padj : ℕ → ℕ → Bool) :
    (mkStepBlock N tag p1 p2 fmap role padj).length = wStride N := by
  simp only [mkStepBlock, wStride_def, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

private lemma mkStepBlock_getD_0 (N tag p1 p2 : ℕ) (fmap role : ℕ → ℕ) (padj : ℕ → ℕ → Bool) :
    (mkStepBlock N tag p1 p2 fmap role padj).getD 0 0 = tag := by
  simp [mkStepBlock]

private lemma mkStepBlock_getD_1 (N tag p1 p2 : ℕ) (fmap role : ℕ → ℕ) (padj : ℕ → ℕ → Bool) :
    (mkStepBlock N tag p1 p2 fmap role padj).getD 1 0 = p1 := by
  simp [mkStepBlock]

private lemma mkStepBlock_getD_2 (N tag p1 p2 : ℕ) (fmap role : ℕ → ℕ) (padj : ℕ → ℕ → Bool) :
    (mkStepBlock N tag p1 p2 fmap role padj).getD 2 0 = p2 := by
  simp [mkStepBlock]

private lemma mkStepBlock_getD_map (N tag p1 p2 : ℕ) (fmap role : ℕ → ℕ) (padj : ℕ → ℕ → Bool)
    {x : ℕ} (hx : x < N) :
    (mkStepBlock N tag p1 p2 fmap role padj).getD (3 + x) 0 = fmap x := by
  have hlt : 3 + x < (mkStepBlock N tag p1 p2 fmap role padj).length := by
    rw [mkStepBlock_length, wStride_def]; omega
  rw [List.getD_eq_getElem (hn := hlt)]
  simp only [mkStepBlock, List.append_assoc]
  rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
  simp

private lemma mkStepBlock_getD_role (N tag p1 p2 : ℕ) (fmap role : ℕ → ℕ) (padj : ℕ → ℕ → Bool)
    {x : ℕ} (hx : x < N) :
    (mkStepBlock N tag p1 p2 fmap role padj).getD (3 + N + x) 0 = role x := by
  have hlt : 3 + N + x < (mkStepBlock N tag p1 p2 fmap role padj).length := by
    rw [mkStepBlock_length, wStride_def]; omega
  rw [List.getD_eq_getElem (hn := hlt)]
  simp only [mkStepBlock, List.append_assoc]
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
    List.getElem_append_left (by simp; omega)]
  simp only [List.length_cons, List.length_nil, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  congr 1; omega

private lemma mkStepBlock_getD_padj (N tag p1 p2 : ℕ) (fmap role : ℕ → ℕ) (padj : ℕ → ℕ → Bool)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    (mkStepBlock N tag p1 p2 fmap role padj).getD (3 + 2 * N + i * N + j) 0 =
      if padj i j then 1 else 0 := by
  have hNpos : 0 < N := Nat.zero_lt_of_lt hi
  have hp : i * N + j < N * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ N * N := Nat.mul_le_mul_right N hi
  have hlt : 3 + 2 * N + i * N + j < (mkStepBlock N tag p1 p2 fmap role padj).length := by
    rw [mkStepBlock_length, wStride_def]; omega
  rw [List.getD_eq_getElem (hn := hlt)]
  simp only [mkStepBlock, List.append_assoc]
  rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  have hidx : 3 + 2 * N + i * N + j - 3 - N - N = i * N + j := by omega
  rw [hidx]
  have hdiv : (i * N + j) / N = i := by
    rw [mul_comm i N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (i * N + j) % N = j := by
    rw [mul_comm i N, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]

private lemma mkStepBlock_mem_le (N tag p1 p2 : ℕ) (fmap role : ℕ → ℕ) (padj : ℕ → ℕ → Bool)
    (htag : tag ≤ 2 * N + 1) (hp1 : p1 ≤ 2 * N + 1) (hp2 : p2 ≤ 2 * N + 1)
    (hf : ∀ x < N, fmap x ≤ 2 * N + 1) (hr : ∀ x < N, role x ≤ 2 * N + 1)
    {z : ℕ} (hz : z ∈ mkStepBlock N tag p1 p2 fmap role padj) :
    z ≤ 2 * N + 1 := by
  simp only [mkStepBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hz
  rcases hz with (((rfl | rfl | rfl) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨p, _, rfl⟩
  · exact htag
  · exact hp1
  · exact hp2
  · exact hf x hx
  · exact hr x hx
  · split_ifs <;> omega

private lemma flatMap_range_length {α : Type*} (n c : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).length = c) :
    ((List.range n).flatMap f).length = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      ih (fun i hi ↦ hf i (by omega)), hf n (Nat.lt_succ_self n), Nat.succ_mul]

private lemma flatMap_range_getElem {α : Type*} (n c : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).length = c) {t j : ℕ} (ht : t < n) (hj : j < c)
    (hidx : t * c + j < ((List.range n).flatMap f).length) :
    ((List.range n).flatMap f)[t * c + j]'hidx = (f t)[j]'(by rw [hf t ht]; exact hj) := by
  induction n generalizing t j with
  | zero => omega
  | succ n ih =>
    have hsplit : ((List.range (n + 1)).flatMap f) =
        ((List.range n).flatMap f) ++ f n := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range n).flatMap f).length = n * c :=
      flatMap_range_length n c f (fun i hi ↦ hf i (by omega))
    simp only [hsplit]
    by_cases htn : t < n
    · have hlt : t * c + j < ((List.range n).flatMap f).length := by
        rw [hlen]
        calc t * c + j < t * c + c := Nat.add_lt_add_left hj _
          _ = (t + 1) * c := by rw [Nat.succ_mul]
          _ ≤ n * c := Nat.mul_le_mul_right c htn
      rw [List.getElem_append_left hlt]
      exact ih (fun i hi ↦ hf i (by omega)) htn hj hlt
    · have hteq : t = n := by omega
      subst hteq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- Flat natural-number certificate assembling `k`, `k + 1` graph blocks, and `k` step blocks. -/
private noncomputable def mkWitnessList (N k : ℕ) (H : ℕ → Graph) (S : ℕ → List ℕ) : List ℕ :=
  k :: (((List.range (k + 1)).flatMap fun t ↦ mkGraphBlock N (H t)) ++
    ((List.range k).flatMap S))

private lemma mkWitnessList_length (N k : ℕ) (H : ℕ → Graph) (S : ℕ → List ℕ)
    (hS : ∀ t < k, (S t).length = wStride N) :
    (mkWitnessList N k H S).length = 1 + (k + 1) * gStride N + k * wStride N := by
  simp only [mkWitnessList, List.length_cons, List.length_append,
    flatMap_range_length (k + 1) (gStride N) _ (fun t _ ↦ mkGraphBlock_length N (H t)),
    flatMap_range_length k (wStride N) S hS]
  omega

private lemma mkWitnessList_getD_graph (N k : ℕ) (H : ℕ → Graph) (S : ℕ → List ℕ)
    {t j : ℕ} (ht : t ≤ k) (hj : j < gStride N) :
    (mkWitnessList N k H S).getD (gBase N t + j) 0 = (mkGraphBlock N (H t)).getD j 0 := by
  have hlenG : ((List.range (k + 1)).flatMap fun s ↦ mkGraphBlock N (H s)).length =
      (k + 1) * gStride N :=
    flatMap_range_length (k + 1) (gStride N) _ (fun s _ ↦ mkGraphBlock_length N (H s))
  have hltG : t * gStride N + j < ((List.range (k +
    1)).flatMap fun s ↦ mkGraphBlock N (H s)).length := by
    rw [hlenG]
    calc t * gStride N + j < t * gStride N + gStride N := Nat.add_lt_add_left hj _
      _ = (t + 1) * gStride N := by rw [Nat.succ_mul]
      _ ≤ (k + 1) * gStride N := Nat.mul_le_mul_right _ (by omega)
  have hidx : gBase N t + j = (t * gStride N + j) + 1 := by rw [gBase_def]; omega
  have hlt : (t * gStride N + j) + 1 < (mkWitnessList N k H S).length := by
    simp only [mkWitnessList, List.length_cons, List.length_append]; omega
  rw [hidx, List.getD_eq_getElem (hn := hlt)]
  simp only [mkWitnessList, List.getElem_cons_succ]
  rw [List.getElem_append_left hltG,
    flatMap_range_getElem (k + 1) (gStride N) _ (fun s _ ↦ mkGraphBlock_length N (H s))
      (by omega) hj hltG,
    List.getD_eq_getElem (hn := by rw [mkGraphBlock_length]; exact hj)]

private lemma mkWitnessList_getD_step (N k : ℕ) (H : ℕ → Graph) (S : ℕ → List ℕ)
    (hS : ∀ t < k, (S t).length = wStride N)
    {t j : ℕ} (ht : t < k) (hj : j < wStride N) :
    (mkWitnessList N k H S).getD (wBase N k t + j) 0 = (S t).getD j 0 := by
  have hlenG : ((List.range (k + 1)).flatMap fun s ↦ mkGraphBlock N (H s)).length =
      (k + 1) * gStride N :=
    flatMap_range_length (k + 1) (gStride N) _ (fun s _ ↦ mkGraphBlock_length N (H s))
  have hlenS : ((List.range k).flatMap S).length = k * wStride N :=
    flatMap_range_length k (wStride N) S hS
  have hltS : t * wStride N + j < ((List.range k).flatMap S).length := by
    rw [hlenS]
    calc t * wStride N + j < t * wStride N + wStride N := Nat.add_lt_add_left hj _
      _ = (t + 1) * wStride N := by rw [Nat.succ_mul]
      _ ≤ k * wStride N := Nat.mul_le_mul_right _ ht
  have hidx : wBase N k t + j = ((k + 1) * gStride N + (t * wStride N + j)) + 1 := by
    rw [wBase_def]; omega
  have hlt : ((k + 1) * gStride N + (t * wStride N + j)) + 1 < (mkWitnessList N k H S).length := by
    simp only [mkWitnessList, List.length_cons, List.length_append, hlenG]; omega
  rw [hidx, List.getD_eq_getElem (hn := hlt)]
  simp only [mkWitnessList, List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  simp only [hlenG, Nat.add_sub_cancel_left]
  rw [flatMap_range_getElem k (wStride N) S hS ht hj hltS,
    List.getD_eq_getElem (hn := by rw [hS t ht]; exact hj)]

/-- Agreement predicate between graph block `t` of `wList` and a graph `H` of size `≤ N`. -/
private def MatchesGraphBlock (wList : List ℕ) (N t : ℕ) (H : Graph) : Prop :=
  blockCard wList N t = H.card ∧
  (∀ v : Fin H.card, blockLbl wList N t v.1 = atomToNat (H.label v)) ∧
  (∀ u v : Fin H.card, blockAdj wList N t u.1 v.1 = true ↔ H.graph.Adj u v)

private lemma matchesGraphBlock_of_mkWitnessList (N k : ℕ) (H : ℕ → Graph) (S : ℕ → List ℕ)
    {t : ℕ} (ht : t ≤ k) (hHN : (H t).card ≤ N) :
    MatchesGraphBlock (mkWitnessList N k H S) N t (H t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [blockCard_def, show gBase N t = gBase N t + 0 by omega,
      mkWitnessList_getD_graph N k H S ht (by rw [gStride_def]; omega),
      mkGraphBlock_getD_zero]
    omega
  · intro v
    rw [blockLbl_def, show gBase N t + 1 + v.1 = gBase N t + (1 + v.1) by omega,
      mkWitnessList_getD_graph N k H S ht (by rw [gStride_def]; omega),
      mkGraphBlock_getD_lbl N (H t) (by omega)]
    simp [v.2]
  · intro u v
    have hp : u.1 * N + v.1 < N * N := by
      calc u.1 * N + v.1 < u.1 * N + N := Nat.add_lt_add_left (by omega) _
        _ = (u.1 + 1) * N := by rw [Nat.succ_mul]
        _ ≤ N * N := Nat.mul_le_mul_right N (by omega)
    rw [blockAdj_def,
      show gBase N t + 1 + N + u.1 * N + v.1 = gBase N t + (1 + N + u.1 * N + v.1) by omega,
      mkWitnessList_getD_graph N k H S ht (by rw [gStride_def]; omega),
      mkGraphBlock_getD_adj N (H t) (by omega) (by omega)]
    simp only [adjEntry, u.2, v.2, ↓reduceDIte]
    classical
    by_cases hadj : (H t).graph.Adj u v <;> simp [hadj]

private lemma verifyGraphBlockB_of_matches {wList : List ℕ} {N t : ℕ} {H : Graph}
    (hHN : H.card ≤ N) (hM : MatchesGraphBlock wList N t H) :
    verifyGraphBlockB wList N t = true := by
  rw [verifyGraphBlockB_def]
  simp only [hM.1, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨⟨hHN, fun u hu ↦ ?_⟩, fun u hu v hv ↦ ?_⟩
  · cases hb : blockAdj wList N t u u
    · rfl
    · exact absurd ((hM.2.2 ⟨u, hu⟩ ⟨u, hu⟩).mp hb) (H.graph.loopless.irrefl _)
  · exact Bool.eq_iff_iff.mpr ((hM.2.2 ⟨u, hu⟩ ⟨v, hv⟩).trans
      ((H.graph.adj_comm _ _).trans (hM.2.2 ⟨v, hv⟩ ⟨u, hu⟩).symm))

/-! ### 3. Step-Witness Block Construction for `ai↓`, `ss↓`, and `p↓` -/

/-- Agreement predicate between step block at base `b` of `wList` and `blk`. -/
private def MatchesStepBlock (wList : List ℕ) (N b : ℕ) (blk : List ℕ) : Prop :=
  ∀ j < wStride N, wList.getD (b + j) 0 = blk.getD j 0

private lemma exists_aidr_stepBlock (N : ℕ) (hNpos : 0 < N)
    {C : Graph} {R : Set (Fin C.card)} {a : Atom} {H₁ H₂ : Graph}
    (h1N : H₁.card ≤ N) (h2N : H₂.card ≤ N)
    (e1 : GraphIso H₁ (contextPlug C R unitGraph))
    (e2 : GraphIso H₂ (contextPlug C R (parGraph (atomGraph (atomDual a)) (atomGraph a)))) :
    ∃ blk : List ℕ, blk.length = wStride N ∧ (∀ z ∈ blk, z ≤ 2 * N + 1) ∧
      ∀ (wList : List ℕ) (k t : ℕ),
        MatchesGraphBlock wList N t H₁ →
        MatchesGraphBlock wList N (t + 1) H₂ →
        MatchesStepBlock wList N (wBase N k t) blk →
        verifyStepB wList N k t = true := by
  let φ₁ : GraphIso H₁ C := e1.trans (SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty C R)
  let e2' : H₂.toLabeledGraph.Iso (C.toLabeledGraph.plug R
      ((atomGraph (atomDual a)).toLabeledGraph.par (atomGraph a).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.trans e2 ((SimpleGraph.FinVertexLabeledGraph.plugIso C R _).trans
      (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _)
        (SimpleGraph.FinVertexLabeledGraph.parIso (atomGraph (atomDual a)) (atomGraph a))
        (fun _ ↦ Iff.rfl)))
  let uV : Fin H₂.card := e2'.symm (.inr (.inl ⟨0, Nat.zero_lt_one⟩))
  let vV : Fin H₂.card := e2'.symm (.inr (.inr ⟨0, Nat.zero_lt_one⟩))
  let fmap : ℕ → ℕ := fun x ↦ if hx : x < H₁.card then (e2'.symm (.inl (φ₁ ⟨x, hx⟩))).1 else 0
  let blk := mkStepBlock N 0 uV.1 vV.1 fmap (fun _ ↦ 0) (fun _ _ ↦ false)
  refine ⟨blk, mkStepBlock_length _ _ _ _ _ _ _,
    fun z hz ↦ mkStepBlock_mem_le _ _ _ _ _ _ _ (by omega)
      (by have := uV.2; omega) (by have := vV.2; omega)
      (fun x _ ↦ by
        dsimp only [fmap]
        split_ifs with hx
        · have hlt : (e2'.symm (.inl (φ₁ ⟨x, hx⟩))).1 < H₂.card := (e2'.symm _).2; omega
        · omega)
      (fun _ _ ↦ by omega) hz, ?_⟩
  intro wList k t hM1 hM2 hMB
  set b := wBase N k t with hb_eq
  have htag : wList.getD b 0 = 0 := by
    have h0 := hMB 0 (by rw [wStride_def]; omega)
    rw [add_zero] at h0
    rw [h0, mkStepBlock_getD_0]
  have hp1 : stepP1 wList N b = uV.1 := by
    rw [stepP1_def, hMB 1 (by rw [wStride_def]; omega), mkStepBlock_getD_1]
    have := uV.2; omega
  have hp2 : stepP2 wList N b = vV.1 := by
    rw [stepP2_def, hMB 2 (by rw [wStride_def]; omega), mkStepBlock_getD_2]
    have := vV.2; omega
  have hmap : ∀ x < H₁.card, stepMap wList N b x = fmap x := fun x hx ↦ by
    rw [stepMap_def, show b + 3 + x = b + (3 + x) by omega,
      hMB (3 + x) (by rw [wStride_def]; omega), mkStepBlock_getD_map _ _ _ _ _ _ _ (by omega)]
    dsimp only [fmap]; simp only [hx, ↓reduceDIte]
    have hlt : (e2'.symm (.inl (φ₁ ⟨x, hx⟩))).1 < H₂.card := (e2'.symm _).2; omega
  rw [verifyStepB_def, ← hb_eq]; dsimp only
  simp only [htag, Nat.zero_min, ↓reduceIte, verifyAidrB_def, hM1.1, hM2.1, hp1, hp2,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
    decide_eq_true_eq, decide_eq_false_iff_not]
  have hcard : H₂.card = H₁.card + 2 := by
    have h1 : H₁.card = C.card := φ₁.card_eq
    have h2 : H₂.card = C.card + 2 := by
      have := e2.card_eq
      change H₂.card = C.card + (1 + 1) at this; omega
    omega
  have huv_ne : uV.1 ≠ vV.1 := fun h ↦ by
    have := e2'.symm.injective (Fin.ext h); cases this
  have hf_val : ∀ (x : Fin H₁.card),
      (⟨fmap x.1, by dsimp only [fmap]; simp [x.2]⟩ : Fin H₂.card) = e2'.symm (.inl (φ₁ x)) :=
    fun x ↦ Fin.ext (by dsimp only [fmap]; simp [x.2])
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcard, uV.2⟩, vV.2⟩, huv_ne⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [hmap x hx]
    have hfx : fmap x = (e2'.symm (.inl (φ₁ ⟨x, hx⟩))).1 := by dsimp only [fmap]; simp [hx]
    rw [hfx]
    refine ⟨⟨(e2'.symm (.inl (φ₁ ⟨x, hx⟩))).2, fun h ↦ ?_⟩, fun h ↦ ?_⟩
    · have := e2'.symm.injective (Fin.ext h); cases this
    · have := e2'.symm.injective (Fin.ext h); cases this
  · intro x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      rw [hmap x hx, hmap y hy]
      intro heq
      have hfx : fmap x = (e2'.symm (.inl (φ₁ ⟨x, hx⟩))).1 := by dsimp only [fmap]; simp [hx]
      have hfy : fmap y = (e2'.symm (.inl (φ₁ ⟨y, hy⟩))).1 := by dsimp only [fmap]; simp [hy]
      rw [hfx, hfy] at heq
      have hinj := φ₁.injective (Sum.inl.inj (e2'.symm.injective (Fin.ext heq)))
      exact hxy (congrArg Fin.val hinj)
  · intro x hx
    rw [hmap x hx]
    have hfx : fmap x = (e2'.symm (.inl (φ₁ ⟨x, hx⟩))).1 := by dsimp only [fmap]; simp [hx]
    rw [hfx, hM2.2.1 (e2'.symm (.inl (φ₁ ⟨x, hx⟩))), hM1.2.1 ⟨x, hx⟩]
    congr 1
    have hl2 := e2'.symm.map_label (.inl (φ₁ ⟨x, hx⟩))
    rw [SimpleGraph.LabeledGraph.plug_label_inl] at hl2
    exact hl2.trans (φ₁.map_label ⟨x, hx⟩)
  · rw [hM2.2.1 uV, hM2.2.1 vV, isDualNatB_eq_true_iff, natToAtom_atomToNat, natToAtom_atomToNat]
    have hu := e2'.symm.map_label (.inr (.inl ⟨0, Nat.zero_lt_one⟩))
    have hv := e2'.symm.map_label (.inr (.inr ⟨0, Nat.zero_lt_one⟩))
    rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.par_label_inl] at hu
    rw [SimpleGraph.LabeledGraph.plug_label_inr, SimpleGraph.LabeledGraph.par_label_inr] at hv
    change H₂.toLabeledGraph.label uV = atomDual (H₂.toLabeledGraph.label vV)
    rw [hu, hv]; rfl
  · intro x hx y hy
    rw [hmap x hx, hmap y hy]
    have hfx : fmap x = (e2'.symm (.inl (φ₁ ⟨x, hx⟩))).1 := by dsimp only [fmap]; simp [hx]
    have hfy : fmap y = (e2'.symm (.inl (φ₁ ⟨y, hy⟩))).1 := by dsimp only [fmap]; simp [hy]
    rw [hfx, hfy]
    refine Bool.eq_iff_iff.mpr ((hM2.2.2 _ _).trans ?_)
    rw [e2'.symm.map_adj_iff, SimpleGraph.LabeledGraph.plug_adj_inl_inl, φ₁.map_adj_iff]
    exact (hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩).symm
  · cases hb : blockAdj wList N (t + 1) uV.1 vV.1
    · rfl
    · have hadj := (hM2.2.2 uV vV).mp hb
      rw [e2'.symm.map_adj_iff, SimpleGraph.LabeledGraph.plug_adj_inr_inr] at hadj
      exact absurd hadj (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
  · intro x hx
    rw [hmap x hx]
    have hfx : fmap x = (e2'.symm (.inl (φ₁ ⟨x, hx⟩))).1 := by dsimp only [fmap]; simp [hx]
    rw [hfx]
    refine Bool.eq_iff_iff.mpr ((hM2.2.2 _ uV).trans ?_)
    rw [e2'.symm.map_adj_iff, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
    symm
    refine (hM2.2.2 _ vV).trans ?_
    rw [e2'.symm.map_adj_iff, SimpleGraph.LabeledGraph.plug_adj_inl_inr]

private lemma exists_ssdr_stepBlock (N : ℕ) (hNpos : 0 < N)
    {C B₀ A₀ : Graph} {R : Set (Fin C.card)} {S : Set (Fin B₀.card)}
    (hSne : S.Nonempty) (hApos : 0 < A₀.card)
    {H₁ H₂ : Graph} (h1N : H₁.card ≤ N) (_h2N : H₂.card ≤ N)
    (e1 : GraphIso H₁ (contextPlug C R (contextPlug B₀ S A₀)))
    (e2 : GraphIso H₂ (contextPlug C R (parGraph B₀ A₀))) :
    ∃ blk : List ℕ, blk.length = wStride N ∧ (∀ z ∈ blk, z ≤ 2 * N + 1) ∧
      ∀ (wList : List ℕ) (k t : ℕ),
        MatchesGraphBlock wList N t H₁ →
        MatchesGraphBlock wList N (t + 1) H₂ →
        MatchesStepBlock wList N (wBase N k t) blk →
        verifyStepB wList N k t = true := by
  let e1' : H₁.toLabeledGraph.Iso
      (C.toLabeledGraph.plug R (B₀.toLabeledGraph.plug S A₀.toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.trans e1 ((SimpleGraph.FinVertexLabeledGraph.plugIso C R _).trans
      (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _)
        (SimpleGraph.FinVertexLabeledGraph.plugIso B₀ S A₀) (fun _ ↦ Iff.rfl)))
  let e2' : H₂.toLabeledGraph.Iso
      (C.toLabeledGraph.plug R (B₀.toLabeledGraph.par A₀.toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.trans e2 ((SimpleGraph.FinVertexLabeledGraph.plugIso C R _).trans
      (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _)
        (SimpleGraph.FinVertexLabeledGraph.parIso B₀ A₀) (fun _ ↦ Iff.rfl)))
  let sig : Fin H₁.card ≃ Fin H₂.card := e1'.toEquiv.trans e2'.toEquiv.symm
  let roleF : Fin H₁.card → ℕ := fun x ↦
    match e1' x with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2
  let fmap : ℕ → ℕ := fun x ↦ if hx : x < H₁.card then (sig ⟨x, hx⟩).1 else 0
  let roleN : ℕ → ℕ := fun x ↦ if hx : x < H₁.card then roleF ⟨x, hx⟩ else 0
  let blk := mkStepBlock N 1 0 0 fmap roleN (fun _ _ ↦ false)
  have hcard : H₁.card = H₂.card := by simpa using Fintype.card_congr sig
  have hrole_le : ∀ x : Fin H₁.card, roleF x ≤ 2 := fun x ↦ by
    dsimp only [roleF]
    rcases e1' x with _ | (_ | _) <;> simp
  refine ⟨blk, mkStepBlock_length _ _ _ _ _ _ _,
    fun z hz ↦ mkStepBlock_mem_le _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
      (fun x _ ↦ by
        dsimp only [fmap]; split_ifs with hx
        · have := (sig ⟨x, hx⟩).2; omega
        · omega)
      (fun x _ ↦ by
        dsimp only [roleN]; split_ifs with hx
        · have := hrole_le ⟨x, hx⟩; omega
        · omega) hz, ?_⟩
  intro wList k t hM1 hM2 hMB
  set b := wBase N k t with hb_eq
  have htag : wList.getD b 0 = 1 := by
    have h0 := hMB 0 (by rw [wStride_def]; omega)
    rw [add_zero] at h0; rw [h0, mkStepBlock_getD_0]
  have hmap : ∀ (x : ℕ) (hx : x < H₁.card), stepMap wList N b x = (sig ⟨x, hx⟩).1 := fun x hx ↦ by
    rw [stepMap_def, show b + 3 + x = b + (3 + x) by omega,
      hMB (3 + x) (by rw [wStride_def]; omega), mkStepBlock_getD_map _ _ _ _ _ _ _ (by omega)]
    dsimp only [fmap]; simp only [hx, ↓reduceDIte]
    have := (sig ⟨x, hx⟩).2; omega
  have hrole : ∀ (x : ℕ) (hx : x < H₁.card), stepRole wList N b x = roleF ⟨x, hx⟩ := fun x hx ↦ by
    rw [stepRole_def, show b + 3 + N + x = b + (3 + N + x) by omega,
      hMB (3 + N + x) (by rw [wStride_def]; omega), mkStepBlock_getD_role _ _ _ _ _ _ _ (by omega)]
    dsimp only [roleN]; simp only [hx, ↓reduceDIte]
    have := hrole_le ⟨x, hx⟩; omega
  rw [verifyStepB_def, ← hb_eq]; dsimp only
  simp only [htag, show min 1 3 = 1 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
    verifySsdrB_def, hM1.1, hM2.1, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcard, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x hx; rw [hmap x hx]; exact lt_of_lt_of_eq (sig ⟨x, hx⟩).2 hcard.symm
  · intro x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right; rw [hmap x hx, hmap y hy]
      intro h; exact hxy (congrArg Fin.val (sig.injective (Fin.ext h)))
  · intro x hx; rw [hrole x hx]; have := hrole_le ⟨x, hx⟩; omega
  · let a0 := e1'.symm (.inr (.inr ⟨0, hApos⟩))
    refine ⟨a0.1, a0.2, ?_⟩
    rw [hrole a0.1 a0.2]; simp [roleF, a0]
  · rcases hSne with ⟨s, hs⟩
    let b0 := e1'.symm (.inr (.inl s))
    refine ⟨b0.1, b0.2, ?_, fun a ha ↦ ?_⟩
    · rw [hrole b0.1 b0.2]; simp [roleF, b0]
    · rw [hrole a ha]
      by_cases ha2 : roleF ⟨a, ha⟩ = 2
      · right
        rw [hM1.2.2 b0 ⟨a, ha⟩, ← e1'.map_adj_iff]
        have hb0 : e1' b0 = .inr (.inl s) := e1'.apply_symm_apply _
        rw [hb0]
        rcases hpa : e1' ⟨a, ha⟩ with c | (v | a')
        · simp [roleF, hpa] at ha2
        · simp [roleF, hpa] at ha2
        · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          exact hs
      · exact Or.inl ha2
  · intro b0 hb0; rw [hrole b0 hb0]
    by_cases hb1 : roleF ⟨b0, hb0⟩ = 1
    · right; intro a1 ha1; rw [hrole a1 ha1]
      by_cases ha1_2 : roleF ⟨a1, ha1⟩ = 2
      · right; intro a2 ha2; rw [hrole a2 ha2]
        by_cases ha2_2 : roleF ⟨a2, ha2⟩ = 2
        · right
          refine Bool.eq_iff_iff.mpr ((hM1.2.2 ⟨b0, hb0⟩ ⟨a1, ha1⟩).trans ?_)
          rw [← e1'.map_adj_iff]
          rcases hpb : e1' ⟨b0, hb0⟩ with c | (v | a')
          · simp [roleF, hpb] at hb1
          · rcases hpa1 : e1' ⟨a1, ha1⟩ with _ | (_ | a1')
            · simp [roleF, hpa1] at ha1_2
            · simp [roleF, hpa1] at ha1_2
            · rcases hpa2 : e1' ⟨a2, ha2⟩ with _ | (_ | a2')
              · simp [roleF, hpa2] at ha2_2
              · simp [roleF, hpa2] at ha2_2
              · rw [SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                  SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                symm
                refine (hM1.2.2 ⟨b0, hb0⟩ ⟨a2, ha2⟩).trans ?_
                rw [← e1'.map_adj_iff, hpb, hpa2,
                  SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                  SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          · simp [roleF, hpb] at hb1
        · exact Or.inl ha2_2
      · exact Or.inl ha1_2
    · exact Or.inl hb1
  · intro c hc; rw [hrole c hc]
    by_cases hc0 : roleF ⟨c, hc⟩ = 0
    · right; intro x hx; rw [hrole x hx]
      by_cases hx0 : roleF ⟨x, hx⟩ = 0
      · exact Or.inl hx0
      · right; intro y hy; rw [hrole y hy]
        by_cases hy0 : roleF ⟨y, hy⟩ = 0
        · exact Or.inl hy0
        · right
          refine Bool.eq_iff_iff.mpr ((hM1.2.2 ⟨c, hc⟩ ⟨x, hx⟩).trans ?_)
          rw [← e1'.map_adj_iff]
          rcases hpc : e1' ⟨c, hc⟩ with c' | (_ | _)
          · rcases hpx : e1' ⟨x, hx⟩ with _ | rx
            · simp [roleF, hpx] at hx0
            · rcases hpy : e1' ⟨y, hy⟩ with _ | ry
              · simp [roleF, hpy] at hy0
              · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                symm
                refine (hM1.2.2 ⟨c, hc⟩ ⟨y, hy⟩).trans ?_
                rw [← e1'.map_adj_iff, hpc, hpy, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          · simp [roleF, hpc] at hc0
          · simp [roleF, hpc] at hc0
    · exact Or.inl hc0
  · intro x hx
    rw [hmap x hx, hM2.2.1 (sig ⟨x, hx⟩), hM1.2.1 ⟨x, hx⟩]
    congr 1
    have h1 := e1'.map_label ⟨x, hx⟩
    have h2 := e2'.symm.map_label (e1' ⟨x, hx⟩)
    change H₂.toLabeledGraph.label (e2'.symm (e1' ⟨x, hx⟩)) = H₁.toLabeledGraph.label ⟨x, hx⟩
    rw [h2, ← h1]
    rcases e1' ⟨x, hx⟩ with _ | (_ | _) <;> rfl
  · intro x hx y hy
    rw [hmap x hx, hmap y hy, ssdrExpectedAdj_def, hrole x hx, hrole y hy]
    refine Bool.eq_iff_iff.mpr ((hM2.2.2 (sig ⟨x, hx⟩) (sig ⟨y, hy⟩)).trans ?_)
    change H₂.graph.Adj (e2'.symm (e1' ⟨x, hx⟩)) (e2'.symm (e1' ⟨y, hy⟩)) ↔ _
    rw [e2'.symm.map_adj_iff]
    rcases hpx : e1' ⟨x, hx⟩ with c₁ | (b₁ | a₁) <;> rcases hpy : e1' ⟨y, hy⟩ with c₂ | (b₂ | a₂)
    · simp only [roleF, hpx, hpy]; change _ ↔ blockAdj wList N t x y = true
      rw [hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · simp only [roleF, hpx, hpy]; change _ ↔ blockAdj wList N t x y = true
      rw [hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · simp only [roleF, hpx, hpy]; change _ ↔ blockAdj wList N t x y = true
      rw [hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · simp only [roleF, hpx, hpy]; change _ ↔ blockAdj wList N t x y = true
      rw [hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · simp only [roleF, hpx, hpy]; change _ ↔ blockAdj wList N t x y = true
      rw [hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy,
        SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
        SimpleGraph.LabeledGraph.par_adj_inl, SimpleGraph.LabeledGraph.plug_adj_inl_inl]
    · simp only [roleF, hpx, hpy, decide_true, Bool.and_true, Bool.true_or, ↓reduceIte,
        Bool.false_eq_true, iff_false, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      exact SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _
    · simp only [roleF, hpx, hpy]; change _ ↔ blockAdj wList N t x y = true
      rw [hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · simp only [roleF, hpx, hpy, decide_true, Bool.and_true, Bool.or_true, ↓reduceIte,
        Bool.false_eq_true, iff_false, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      exact SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _
    · simp only [roleF, hpx, hpy]; change _ ↔ blockAdj wList N t x y = true
      rw [hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy,
        SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
        SimpleGraph.LabeledGraph.par_adj_inr, SimpleGraph.LabeledGraph.plug_adj_inr_inr]

private lemma exists_pdr_stepBlock (N : ℕ) (hNpos : 0 < N)
    {C : Graph} {R : Set (Fin C.card)} {m : ℕ} {P : SimpleGraph (Fin m)}
    {M N_f : Fin m → Graph} (hm4 : 4 ≤ m) (hP : P.IsPrimeGraph) (hMpos : ∀ i, 0 < (M i).card)
    {H₁ H₂ : Graph} (h1N : H₁.card ≤ N) (_h2N : H₂.card ≤ N)
    (e1 : GraphIso H₁ (contextPlug C R (bigTensGraph (fun i ↦ parGraph (M i) (N_f i)))))
    (e2 : GraphIso H₂ (contextPlug C R (parGraph (skeletonCompose Pᶜ M) (skeletonCompose P N_f)))) :
    ∃ blk : List ℕ, blk.length = wStride N ∧ (∀ z ∈ blk, z ≤ 2 * N + 1) ∧
      ∀ (wList : List ℕ) (k t : ℕ),
        MatchesGraphBlock wList N t H₁ →
        MatchesGraphBlock wList N (t + 1) H₂ →
        MatchesStepBlock wList N (wBase N k t) blk →
        verifyStepB wList N k t = true := by
  classical
  let ePar (i : Fin m) := SimpleGraph.FinVertexLabeledGraph.parIso (M i) (N_f i)
  let eCongr : (SimpleGraph.LabeledGraph.compose (⊤ : SimpleGraph (Fin m))
        (fun i ↦ (parGraph (M i) (N_f i)).toLabeledGraph)).Iso
      (SimpleGraph.LabeledGraph.compose (⊤ : SimpleGraph (Fin m))
        (fun i ↦ (M i).toLabeledGraph.par (N_f i).toLabeledGraph)) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv
      (Equiv.sigmaCongrRight fun i ↦ (ePar i).toEquiv)
      (fun {p q} ↦ by
        rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
        rcases eq_or_ne i j with rfl | hij
        · rw [Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_apply,
            SimpleGraph.LabeledGraph.compose_adj_mk_same,
            SimpleGraph.LabeledGraph.compose_adj_mk_same]
          exact (ePar i).map_adj_iff
        · rw [Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_apply,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij,
            SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij])
      (fun ⟨i, x⟩ ↦ by
        rw [Equiv.sigmaCongrRight_apply, SimpleGraph.LabeledGraph.compose_label_mk,
          SimpleGraph.LabeledGraph.compose_label_mk]
        exact (ePar i).map_label x)
  let e1' : H₁.toLabeledGraph.Iso
      (C.toLabeledGraph.plug R (SimpleGraph.LabeledGraph.compose (⊤ : SimpleGraph (Fin m))
        (fun i ↦ (M i).toLabeledGraph.par (N_f i).toLabeledGraph))) :=
    SimpleGraph.LabeledGraph.Iso.trans e1 ((SimpleGraph.FinVertexLabeledGraph.plugIso C R _).trans
      (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _)
        ((SimpleGraph.FinVertexLabeledGraph.composeIso (⊤ : SimpleGraph (Fin m))
          (fun i ↦ parGraph (M i) (N_f i))).trans eCongr) (fun _ ↦ Iff.rfl)))
  let e2' : H₂.toLabeledGraph.Iso
      (C.toLabeledGraph.plug R
        ((SimpleGraph.LabeledGraph.compose Pᶜ (fun i ↦ (M i).toLabeledGraph)).par
          (SimpleGraph.LabeledGraph.compose P (fun i ↦ (N_f i).toLabeledGraph)))) :=
    SimpleGraph.LabeledGraph.Iso.trans e2 ((SimpleGraph.FinVertexLabeledGraph.plugIso C R _).trans
      (SimpleGraph.LabeledGraph.Iso.plugCongr (SimpleGraph.LabeledGraph.Iso.refl _)
        ((SimpleGraph.FinVertexLabeledGraph.parIso _ _).trans
          (SimpleGraph.LabeledGraph.Iso.parCongr
            (SimpleGraph.FinVertexLabeledGraph.composeIso Pᶜ M)
            (SimpleGraph.FinVertexLabeledGraph.composeIso P N_f))) (fun _ ↦ Iff.rfl)))
  let swapEqv :
      (Fin C.card ⊕ ((i : Fin m) × (Fin (M i).card ⊕ Fin (N_f i).card))) ≃
      (Fin C.card ⊕ (((i : Fin m) × Fin (M i).card) ⊕ ((i : Fin m) × Fin (N_f i).card))) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaSumDistrib _ _)
  let sig : Fin H₁.card ≃ Fin H₂.card := (e1'.toEquiv.trans swapEqv).trans e2'.toEquiv.symm
  have hcard : H₁.card = H₂.card := by simpa using Fintype.card_congr sig
  have hm_le : m ≤ H₁.card := by
    have hinj : Function.Injective (fun i : Fin m ↦
        e1'.symm (.inr ⟨i, .inl ⟨0, hMpos i⟩⟩)) := fun i j h ↦
      (Sigma.mk.inj_iff.mp (Sum.inr.inj (e1'.symm.injective h))).1
    simpa using Fintype.card_le_of_injective _ hinj
  let roleF : Fin H₁.card → ℕ := fun x ↦
    match e1' x with
    | .inl _ => 0
    | .inr ⟨i, .inl _⟩ => 1 + i.1
    | .inr ⟨i, .inr _⟩ => 1 + m + i.1
  let fmap : ℕ → ℕ := fun x ↦ if hx : x < H₁.card then (sig ⟨x, hx⟩).1 else 0
  let roleN : ℕ → ℕ := fun x ↦ if hx : x < H₁.card then roleF ⟨x, hx⟩ else 0
  let padj : ℕ → ℕ → Bool := fun i j ↦
    if hi : i < m then if hj : j < m then decide (P.Adj ⟨i, hi⟩ ⟨j, hj⟩) else false else false
  let blk := mkStepBlock N 2 m 0 fmap roleN padj
  have hroleLt : ∀ x : Fin H₁.card, roleF x < 1 + 2 * m := fun x ↦ by
    dsimp only [roleF]
    rcases e1' x with _ | ⟨i, _ | _⟩
    · simp
    · dsimp only; have := i.2; omega
    · dsimp only; have := i.2; omega
  refine ⟨blk, mkStepBlock_length _ _ _ _ _ _ _,
    fun z hz ↦ mkStepBlock_mem_le _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
      (fun x _ ↦ by
        dsimp only [fmap]; split_ifs with hx
        · have := (sig ⟨x, hx⟩).2; omega
        · omega)
      (fun x _ ↦ by
        dsimp only [roleN]; split_ifs with hx
        · have := hroleLt ⟨x, hx⟩; omega
        · omega) hz, ?_⟩
  intro wList k t hM1 hM2 hMB
  set b := wBase N k t with hb_eq
  have htag : wList.getD b 0 = 2 := by
    have h0 := hMB 0 (by rw [wStride_def]; omega)
    rw [add_zero] at h0; rw [h0, mkStepBlock_getD_0]
  have hp1 : stepP1 wList N b = m := by
    rw [stepP1_def, hMB 1 (by rw [wStride_def]; omega), mkStepBlock_getD_1]; omega
  have hmap : ∀ (x : ℕ) (hx : x < H₁.card), stepMap wList N b x = (sig ⟨x, hx⟩).1 := fun x hx ↦ by
    rw [stepMap_def, show b + 3 + x = b + (3 + x) by omega,
      hMB (3 + x) (by rw [wStride_def]; omega), mkStepBlock_getD_map _ _ _ _ _ _ _ (by omega)]
    dsimp only [fmap]; simp only [hx, ↓reduceDIte]
    have := (sig ⟨x, hx⟩).2; omega
  have hrole : ∀ (x : ℕ) (hx : x < H₁.card), stepRole wList N b x = roleF ⟨x, hx⟩ := fun x hx ↦ by
    rw [stepRole_def, show b + 3 + N + x = b + (3 + N + x) by omega,
      hMB (3 + N + x) (by rw [wStride_def]; omega), mkStepBlock_getD_role _ _ _ _ _ _ _ (by omega)]
    dsimp only [roleN]; simp only [hx, ↓reduceDIte]
    have := hroleLt ⟨x, hx⟩; omega
  have hpadj : ∀ (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m),
      stepPAdj wList N b i j = decide (P.Adj ⟨i, hi⟩ ⟨j, hj⟩) :=
    fun i hi j hj ↦ by
      have hp : i * N + j < N * N := by
        calc i * N + j < i * N + N := Nat.add_lt_add_left (by omega) _
          _ = (i + 1) * N := by rw [Nat.succ_mul]
          _ ≤ N * N := Nat.mul_le_mul_right N (by omega)
      rw [stepPAdj_def, show b + 3 + 2 * N + i * N + j = b + (3 + 2 * N + i * N + j) by omega,
        hMB (3 + 2 * N + i * N + j) (by rw [wStride_def]; omega),
        mkStepBlock_getD_padj _ _ _ _ _ _ _ (by omega) (by omega)]
      dsimp only [padj]; simp only [hi, hj, ↓reduceDIte]
      cases decide (P.Adj ⟨i, hi⟩ ⟨j, hj⟩) <;> rfl
  rw [verifyStepB_def, ← hb_eq]; dsimp only
  simp only [htag, show min 2 3 = 2 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, verifyPdrB_def, hM1.1, hM2.1, hp1,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcard, hm4⟩, hm_le⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro i hi; rw [hpadj i hi i hi]; simp
  · intro i hi j hj
    rw [hpadj i hi j hj, hpadj j hj i hi]
    exact Bool.eq_iff_iff.mpr (by simp [P.adj_comm])
  · exact (isPrimeB_eq_true_iff P (stepPAdj wList N b) (fun u v ↦ by
      rw [hpadj u.1 u.2 v.1 v.2]; simp)).mpr hP
  · intro x hx; rw [hmap x hx]; exact lt_of_lt_of_eq (sig ⟨x, hx⟩).2 hcard.symm
  · intro x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right; rw [hmap x hx, hmap y hy]
      intro h; exact hxy (congrArg Fin.val (sig.injective (Fin.ext h)))
  · intro x hx; rw [hrole x hx]; exact hroleLt ⟨x, hx⟩
  · intro i hi
    let x0 := e1'.symm (.inr ⟨⟨i, hi⟩, .inl ⟨0, hMpos ⟨i, hi⟩⟩⟩)
    refine ⟨x0.1, x0.2, ?_⟩
    rw [hrole x0.1 x0.2]; simp [roleF, x0]
  · intro c hc; rw [hrole c hc]
    by_cases hc0 : roleF ⟨c, hc⟩ = 0
    · right; intro x hx; rw [hrole x hx]
      by_cases hx0 : roleF ⟨x, hx⟩ = 0
      · exact Or.inl hx0
      · right; intro y hy; rw [hrole y hy]
        by_cases hy0 : roleF ⟨y, hy⟩ = 0
        · exact Or.inl hy0
        · right
          refine Bool.eq_iff_iff.mpr ((hM1.2.2 ⟨c, hc⟩ ⟨x, hx⟩).trans ?_)
          rw [← e1'.map_adj_iff]
          rcases hpc : e1' ⟨c, hc⟩ with c' | ⟨_, _ | _⟩
          · rcases hpx : e1' ⟨x, hx⟩ with _ | rx
            · simp [roleF, hpx] at hx0
            · rcases hpy : e1' ⟨y, hy⟩ with _ | ry
              · simp [roleF, hpy] at hy0
              · rw [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
                symm
                refine (hM1.2.2 ⟨c, hc⟩ ⟨y, hy⟩).trans ?_
                rw [← e1'.map_adj_iff, hpc, hpy, SimpleGraph.LabeledGraph.plug_adj_inl_inr]
          · simp [roleF, hpc] at hc0
          · simp [roleF, hpc] at hc0
    · exact Or.inl hc0
  · intro x hx
    rw [hmap x hx, hM2.2.1 (sig ⟨x, hx⟩), hM1.2.1 ⟨x, hx⟩]
    congr 1
    have h1 := e1'.map_label ⟨x, hx⟩
    have h2 := e2'.symm.map_label (swapEqv (e1' ⟨x, hx⟩))
    change H₂.toLabeledGraph.label (e2'.symm (swapEqv (e1' ⟨x, hx⟩))) =
      H₁.toLabeledGraph.label ⟨x, hx⟩
    rw [h2, ← h1]
    rcases e1' ⟨x, hx⟩ with _ | ⟨i, _ | _⟩ <;> rfl
  · intro x hx; rw [hrole x hx]
    by_cases hx0 : roleF ⟨x, hx⟩ = 0
    · exact Or.inl hx0
    · right; intro y hy; rw [hrole y hy]
      by_cases hy0 : roleF ⟨y, hy⟩ = 0
      · exact Or.inl hy0
      · right
        have hdiff : ∀ {i j : Fin m} {ux : Fin (M i).card ⊕ Fin (N_f i).card}
            {uy : Fin (M j).card ⊕ Fin (N_f j).card},
            e1' ⟨x, hx⟩ = .inr ⟨i, ux⟩ → e1' ⟨y, hy⟩ = .inr ⟨j, uy⟩ →
            i.1 = j.1 ∨ blockAdj wList N t x y = true := fun {i j _ _} hpx hpy ↦ by
          by_cases hij : i.1 = j.1
          · exact Or.inl hij
          · right; rw [hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy,
              SimpleGraph.LabeledGraph.plug_adj_inr_inr,
              SimpleGraph.LabeledGraph.compose_adj_mk_of_ne (fun h ↦ hij (congrArg Fin.val h))]
            exact fun h ↦ hij (congrArg Fin.val h)
        rcases hpx : e1' ⟨x, hx⟩ with _ | ⟨i, ux | vx⟩
        · simp [roleF, hpx] at hx0
        · rcases hpy : e1' ⟨y, hy⟩ with _ | ⟨j, uy | vy⟩
          · simp [roleF, hpy] at hy0
          · have hrx : roleF ⟨x, hx⟩ = 1 + i.1 := by simp [roleF, hpx]
            have hry : roleF ⟨y, hy⟩ = 1 + j.1 := by simp [roleF, hpy]
            rw [hrx, hry, pdrIdx_M i.2, pdrIdx_M j.2]
            exact ⟨hdiff hpx hpy, Or.inl (Or.inr (by
              rw [decide_eq_false (show ¬ m < 1 + i.1 by omega),
                decide_eq_false (show ¬ m < 1 + j.1 by omega)]))⟩
          · have hrx : roleF ⟨x, hx⟩ = 1 + i.1 := by simp [roleF, hpx]
            have hry : roleF ⟨y, hy⟩ = 1 + m + j.1 := by simp [roleF, hpy]
            rw [hrx, hry, pdrIdx_M i.2, pdrIdx_N m j.1]
            refine ⟨hdiff hpx hpy, ?_⟩
            by_cases hij : i.1 = j.1
            · right; have hji : j = i := Fin.ext hij.symm; subst hji
              cases hb : blockAdj wList N t x y
              · rfl
              · have hadj := (hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩).mp hb
                rw [← e1'.map_adj_iff, hpx, hpy, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                  SimpleGraph.LabeledGraph.compose_adj_mk_same] at hadj
                exact absurd hadj (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _)
            · exact Or.inl (Or.inl hij)
        · rcases hpy : e1' ⟨y, hy⟩ with _ | ⟨j, uy | vy⟩
          · simp [roleF, hpy] at hy0
          · have hrx : roleF ⟨x, hx⟩ = 1 + m + i.1 := by simp [roleF, hpx]
            have hry : roleF ⟨y, hy⟩ = 1 + j.1 := by simp [roleF, hpy]
            rw [hrx, hry, pdrIdx_N m i.1, pdrIdx_M j.2]
            refine ⟨hdiff hpx hpy, ?_⟩
            by_cases hij : i.1 = j.1
            · right; have hji : j = i := Fin.ext hij.symm; subst hji
              cases hb : blockAdj wList N t x y
              · rfl
              · have hadj := (hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩).mp hb
                rw [← e1'.map_adj_iff, hpx, hpy, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
                  SimpleGraph.LabeledGraph.compose_adj_mk_same] at hadj
                exact absurd hadj (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _)
            · exact Or.inl (Or.inl hij)
          · have hrx : roleF ⟨x, hx⟩ = 1 + m + i.1 := by simp [roleF, hpx]
            have hry : roleF ⟨y, hy⟩ = 1 + m + j.1 := by simp [roleF, hpy]
            rw [hrx, hry, pdrIdx_N m i.1, pdrIdx_N m j.1]
            exact ⟨hdiff hpx hpy, Or.inl (Or.inr (by
              rw [decide_eq_true (show m < 1 + m + i.1 by omega),
                decide_eq_true (show m < 1 + m + j.1 by omega)]))⟩
  · intro x hx y hy
    rw [hmap x hx, hmap y hy]
    refine Bool.eq_iff_iff.mpr ((hM2.2.2 (sig ⟨x, hx⟩) (sig ⟨y, hy⟩)).trans ?_)
    change H₂.graph.Adj (e2'.symm (swapEqv (e1' ⟨x, hx⟩))) (e2'.symm (swapEqv (e1' ⟨y, hy⟩))) ↔ _
    rw [e2'.symm.map_adj_iff]
    rcases hpx : e1' ⟨x, hx⟩ with c₁ | ⟨i, u₁ | v₁⟩ <;>
      rcases hpy : e1' ⟨y, hy⟩ with c₂ | ⟨j, u₂ | v₂⟩
    · have hrx : stepRole wList N b x = 0 := by rw [hrole x hx]; simp [roleF, hpx]
      rw [pdrExpectedAdj_zero_left hrx, hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · have hrx : stepRole wList N b x = 0 := by rw [hrole x hx]; simp [roleF, hpx]
      rw [pdrExpectedAdj_zero_left hrx, hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · have hrx : stepRole wList N b x = 0 := by rw [hrole x hx]; simp [roleF, hpx]
      rw [pdrExpectedAdj_zero_left hrx, hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · have hry : stepRole wList N b y = 0 := by rw [hrole y hy]; simp [roleF, hpy]
      rw [pdrExpectedAdj_zero_right hry, hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · have hrx : stepRole wList N b x = 1 + i.1 := by rw [hrole x hx]; simp [roleF, hpx]
      have hry : stepRole wList N b y = 1 + j.1 := by rw [hrole y hy]; simp [roleF, hpy]
      simp only [swapEqv, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sigmaSumDistrib_apply,
        Sum.map_inl, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
        SimpleGraph.LabeledGraph.par_adj_inl]
      rcases eq_or_ne i j with rfl | hij
      · rw [pdrExpectedAdj_same (hrx.trans hry.symm), hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩,
          ← e1'.map_adj_iff, hpx, hpy, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
          SimpleGraph.LabeledGraph.compose_adj_mk_same,
          SimpleGraph.LabeledGraph.compose_adj_mk_same, SimpleGraph.LabeledGraph.par_adj_inl]
      · rw [pdrExpectedAdj_MM i.2 j.2 (fun h ↦ hij (Fin.ext h)) hrx hry,
          hpadj i.1 i.2 j.1 j.2, SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij,
          SimpleGraph.compl_adj]
        simp [hij]
    · have hrx : stepRole wList N b x = 1 + i.1 := by rw [hrole x hx]; simp [roleF, hpx]
      have hry : stepRole wList N b y = 1 + m + j.1 := by rw [hrole y hy]; simp [roleF, hpy]
      simp only [swapEqv, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sigmaSumDistrib_apply,
        Sum.map_inl, pdrExpectedAdj_MN i.2 hrx hry, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inl_inr _ _ _ _) Bool.false_ne_true
    · have hry : stepRole wList N b y = 0 := by rw [hrole y hy]; simp [roleF, hpy]
      rw [pdrExpectedAdj_zero_right hry, hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩, ← e1'.map_adj_iff, hpx, hpy]; rfl
    · have hrx : stepRole wList N b x = 1 + m + i.1 := by rw [hrole x hx]; simp [roleF, hpx]
      have hry : stepRole wList N b y = 1 + j.1 := by rw [hrole y hy]; simp [roleF, hpy]
      simp only [swapEqv, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sigmaSumDistrib_apply,
        Sum.map_inl, pdrExpectedAdj_NM j.2 hrx hry, SimpleGraph.LabeledGraph.plug_adj_inr_inr]
      exact iff_of_false (SimpleGraph.LabeledGraph.not_par_adj_inr_inl _ _ _ _) Bool.false_ne_true
    · have hrx : stepRole wList N b x = 1 + m + i.1 := by rw [hrole x hx]; simp [roleF, hpx]
      have hry : stepRole wList N b y = 1 + m + j.1 := by rw [hrole y hy]; simp [roleF, hpy]
      simp only [swapEqv, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sigmaSumDistrib_apply,
        SimpleGraph.LabeledGraph.plug_adj_inr_inr, SimpleGraph.LabeledGraph.par_adj_inr]
      rcases eq_or_ne i j with rfl | hij
      · rw [pdrExpectedAdj_same (hrx.trans hry.symm), hM1.2.2 ⟨x, hx⟩ ⟨y, hy⟩,
          ← e1'.map_adj_iff, hpx, hpy, SimpleGraph.LabeledGraph.plug_adj_inr_inr,
          SimpleGraph.LabeledGraph.compose_adj_mk_same,
          SimpleGraph.LabeledGraph.compose_adj_mk_same, SimpleGraph.LabeledGraph.par_adj_inr]
      · rw [pdrExpectedAdj_NN (fun h ↦ hij (Fin.ext h)) hrx hry,
          hpadj i.1 i.2 j.1 j.2, SimpleGraph.LabeledGraph.compose_adj_mk_of_ne hij]
        simp

private lemma exists_GS_stepBlock (N : ℕ) (hNpos : 0 < N) {H₁ H₂ : Graph}
    (h1N : H₁.card ≤ N) (h2N : H₂.card ≤ N) (hs : SeqStep GS H₁ H₂) :
    ∃ blk : List ℕ, blk.length = wStride N ∧ (∀ z ∈ blk, z ≤ 2 * N + 1) ∧
      ∀ (wList : List ℕ) (k t : ℕ),
        MatchesGraphBlock wList N t H₁ →
        MatchesGraphBlock wList N (t + 1) H₂ →
        MatchesStepBlock wList N (wBase N k t) blk →
        verifyStepB wList N k t = true := by
  rcases hs with ⟨C, R, A, B, r, hr, hab, ⟨e1⟩, ⟨e2⟩⟩
  rw [GS_eq] at hr
  rcases hr with rfl | rfl | rfl
  · rcases aidr_iff.mp hab with ⟨a, rfl, rfl⟩
    exact exists_aidr_stepBlock N hNpos h1N h2N e1 e2
  · rcases ssdr_iff.mp hab with ⟨B₀, S, A₀, hSne, hApos, rfl, rfl⟩
    exact exists_ssdr_stepBlock N hNpos hSne hApos h1N h2N e1 e2
  · rcases pdr_iff.mp hab with ⟨m, P, M, N_f, hm4, hP, hMpos, rfl, rfl⟩
    exact exists_pdr_stepBlock N hNpos hm4 hP hMpos h1N h2N e1 e2

/-! ### 4. Polynomial Bit-Length Bound and Completeness of `verifyGSProof` -/

/-- Explicit cubic polynomial bounding the binary certificate length of `verifyGSProof` in
`(encodeGraph G).length`. -/
public noncomputable def gsWitnessBoundPoly : Polynomial ℕ :=
  Polynomial.C 40 * Polynomial.X ^ 3 + Polynomial.C 40 * Polynomial.X ^ 2 +
    Polynomial.C 40 * Polynomial.X + Polynomial.C 40

public theorem gsWitnessBoundPoly_def :
    gsWitnessBoundPoly =
      Polynomial.C 40 * Polynomial.X ^ 3 + Polynomial.C 40 * Polynomial.X ^ 2 +
        Polynomial.C 40 * Polynomial.X + Polynomial.C 40 := by rfl

private lemma encodeBinaryNat_len_le_of_mem {ds : List ℕ} {x : ℕ} (hx : x ∈ ds) :
    (encodeBinaryNat x).length ≤ (encodeBinaryNatList ds).length := by
  rw [encodeBinaryNatList_eq_encodeFramedBoolLists, length_encodeFramedBoolLists]
  have hmem : (encodeBinaryNat x).length ∈ (ds.map encodeBinaryNat).map List.length :=
    List.mem_map.mpr ⟨encodeBinaryNat x, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
  have hle := List.le_sum_of_mem hmem
  omega

private lemma encodeBinaryNatList_length_le_of_bitLen_le (L : List ℕ) (B : ℕ)
    (hB : ∀ x ∈ L, (encodeBinaryNat x).length ≤ B) :
    (encodeBinaryNatList L).length ≤ L.length * (2 * B + 2) := by
  rw [encodeBinaryNatList_eq_encodeFramedBoolLists, length_encodeFramedBoolLists,
    List.length_map, List.map_map]
  have hsum : (L.map (List.length ∘ encodeBinaryNat)).sum ≤ L.length * B := by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply, Nat.succ_mul]
      have ha := hB a List.mem_cons_self
      have ht := ih (fun x hx ↦ hB x (List.mem_cons_of_mem a hx))
      omega
  calc 2 * (L.map (List.length ∘ encodeBinaryNat)).sum + 2 * L.length
      ≤ 2 * (L.length * B) + 2 * L.length := by omega
    _ = L.length * (2 * B + 2) := by ring

private lemma atomToNat_mem_graphToNatList (G : Graph) (v : Fin G.card) :
    atomToNat (G.label v) ∈ graphToNatList G := by
  rw [graphToNatList_def]
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  exact List.mem_ofFn.mpr ⟨v, rfl⟩

/-- Completeness of `verifyGSProof` with a polynomial binary certificate length bound
(`obs:cook-reckhow`). -/
public theorem verifyGSProof_complete (G : Graph) (h : Proves GS G) :
    ∃ wList : List ℕ,
      verifyGSProof (graphToNatList G) wList = true ∧
      (encodeBinaryNatList wList).length ≤ gsWitnessBoundPoly.eval (encodeGraph G).length := by
  by_cases hN0 : G.card = 0
  · refine ⟨[], ?_, ?_⟩
    · rw [verifyGSProof_def, graphToNatList_min_zero, hN0]; simp
    · rw [encodeBinaryNatList_nil, List.length_nil]; exact Nat.zero_le _
  · have hNpos : 0 < G.card := Nat.pos_of_ne_zero hN0
    set N := G.card with hN_eq
    rcases h with ⟨d⟩
    set k := d.length
    have hk_le : k ≤ N * N + N := obs_size_GS_length_bound d
    obtain ⟨gs, hglen, h0, hk, hsteps⟩ := hasSeqChain_of_derivation d
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      have hcard0 : G.card = 0 := by
        have hk0' : GraphEquiv (gs.getD 0 unitGraph) G := by
          change GraphEquiv (gs.getD k unitGraph) G at hk
          rwa [hkz] at hk
        exact (def_equiv_card_eq (def_equiv_trans h0 hk0')).symm
      exact hN0 hcard0
    let H : ℕ → Graph := fun t ↦ if t = k then G else gs.getD t unitGraph
    have hH0 : (H 0).card = 0 := by
      dsimp only [H]
      rw [ite_eq_right_iff.mpr (fun h0k ↦ absurd h0k (by omega))]
      exact (def_equiv_card_eq h0).symm
    have hHk : H k = G := by simp [H]
    have hHstep : ∀ t < k, SeqStep GS (H t) (H (t + 1)) := fun t ht ↦ by
      dsimp only [H]
      rw [ite_eq_right_iff.mpr (fun htk ↦ absurd htk (by omega))]
      by_cases ht1 : t + 1 = k
      · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd ht1 hne)]
        exact (hsteps t ht).iso_right (by rw [ht1]; exact hk)
      · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq ht1)]; exact hsteps t ht
    have hHinv : ∀ j ≤ k, (H (k - j)).card ≤ N ∧
        ∀ u : Fin (H (k - j)).card, ∃ v : Fin G.card, (H (k - j)).label u = G.label v := by
      intro j hj
      induction j with
      | zero =>
        rw [Nat.sub_zero, hHk]
        exact ⟨le_rfl, fun u ↦ ⟨u, rfl⟩⟩
      | succ j ih =>
        have hprev := ih (by omega)
        have hstep := hHstep (k - (j + 1)) (by omega)
        rw [show k - (j + 1) + 1 = k - j by omega] at hstep
        obtain ⟨hcle, hlbl⟩ := seqStep_GS_card_le_and_labels hstep
        refine ⟨le_trans hcle hprev.1, fun u ↦ ?_⟩
        obtain ⟨w, huw⟩ := hlbl u
        obtain ⟨v, hwv⟩ := hprev.2 w
        exact ⟨v, huw.trans hwv⟩
    have hHcard : ∀ t ≤ k, (H t).card ≤ N := fun t ht ↦ by
      have := (hHinv (k - t) (by omega)).1
      rwa [show k - (k - t) = t by omega] at this
    have hHlbl : ∀ t ≤ k, ∀ u : Fin (H t).card, ∃ v : Fin G.card, (H t).label u = G.label v :=
      fun t ht ↦ by
        have := (hHinv (k - t) (by omega)).2
        rwa [show k - (k - t) = t by omega] at this
    have hexBlk : ∀ t, ∃ blk : List ℕ,
        (t < k → blk.length = wStride N ∧ (∀ z ∈ blk, z ≤ 2 * N + 1) ∧
          ∀ (wList : List ℕ),
            MatchesGraphBlock wList N t (H t) →
            MatchesGraphBlock wList N (t + 1) (H (t + 1)) →
            MatchesStepBlock wList N (wBase N k t) blk →
            verifyStepB wList N k t = true) := fun t ↦ by
      by_cases ht : t < k
      · obtain ⟨blk, hlen, hbd, hok⟩ := exists_GS_stepBlock N hNpos (hHcard t (by omega))
          (hHcard (t + 1) (by omega)) (hHstep t ht)
        exact ⟨blk, fun _ ↦ ⟨hlen, hbd, fun wList h1 h2 h3 ↦ hok wList k t h1 h2 h3⟩⟩
      · exact ⟨[], fun h' ↦ absurd h' ht⟩
    choose S hS using hexBlk
    let wList := mkWitnessList N k H S
    have hSlen : ∀ t < k, (S t).length = wStride N := fun t ht ↦ (hS t ht).1
    have hwLen : wList.length = 1 + (k + 1) * gStride N + k * wStride N :=
      mkWitnessList_length N k H S hSlen
    have hM : ∀ t ≤ k, MatchesGraphBlock wList N t (H t) := fun t ht ↦
      matchesGraphBlock_of_mkWitnessList N k H S ht (hHcard t ht)
    have hMB : ∀ t < k, MatchesStepBlock wList N (wBase N k t) (S t) := fun t ht j hj ↦
      mkWitnessList_getD_step N k H S hSlen ht hj
    refine ⟨wList, ?_, ?_⟩
    · rw [verifyGSProof_def, graphToNatList_min_zero, ← hN_eq]
      dsimp only
      simp only [hN0, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true_eq]
      have hkmin : min (wList.getD 0 0) wList.length = k := by
        have h0' : wList.getD 0 0 = k := by simp [wList, mkWitnessList]
        rw [h0', hwLen, gStride_def]
        have h1 : k + 1 ≤ (k + 1) * (1 + N + N * N) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hkmin]
      refine ⟨⟨⟨⟨hk_pos, fun t ht ↦ verifyGraphBlockB_of_matches (hHcard t (by omega))
        (hM t (by omega))⟩, ?_⟩, ?_⟩, fun t ht ↦ (hS t ht).2.2 wList (hM t (by omega))
          (hM (t + 1) (by omega)) (hMB t ht)⟩
      · rw [(hM 0 (Nat.zero_le k)).1, hH0]
      · rw [verifyFinalGraphB_def]
        have hMk := hM k le_rfl
        rw [hHk] at hMk
        simp only [hMk.1, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
        refine ⟨⟨rfl, fun v hv ↦ ?_⟩, fun u hu v hv ↦ ?_⟩
        · rw [hMk.2.1 ⟨v, hv⟩, graphToNatList_getD_lbl G ⟨v, hv⟩]
        · exact Bool.eq_iff_iff.mpr ((hMk.2.2 ⟨u, hu⟩ ⟨v, hv⟩).trans
            (graphToNatList_getD_adj G ⟨u, hu⟩ ⟨v, hv⟩).symm)
    · rw [encodeGraph_def]
      set M := (encodeBinaryNatList (graphToNatList G)).length
      have hM_ge : 1 + N + N * N ≤ M := by
        have h1 := length_le_length_encodeBinaryNatList (graphToNatList G)
        rw [graphToNatList_length] at h1
        exact h1
      have hbit : ∀ x ∈ wList, (encodeBinaryNat x).length ≤ 2 * M + 2 := by
        intro x hx
        simp only [wList, mkWitnessList, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.mem_range] at hx
        rcases hx with rfl | ⟨t, ht, hxt⟩ | ⟨t, ht, hxt⟩
        · exact (length_encodeBinaryNat_le_self k).trans (by omega)
        · rcases mkGraphBlock_mem_bound N (H t) (hHcard t (by omega)) hxt with hle | ⟨u, rfl⟩
          · exact (length_encodeBinaryNat_le_self x).trans (by omega)
          · obtain ⟨v, huv⟩ := hHlbl t (by omega) u
            rw [huv]
            exact (encodeBinaryNat_len_le_of_mem (atomToNat_mem_graphToNatList G v)).trans
              (by omega)
        · have hle := (hS t ht).2.1 x hxt
          exact (length_encodeBinaryNat_le_self x).trans (by omega)
      have hEncLen := encodeBinaryNatList_length_le_of_bitLen_le wList (2 * M + 2) hbit
      have hwLen_le : wList.length ≤ 4 * M * M + M + 1 := by
        rw [hwLen, gStride_def, wStride_def]
        have hkM : k ≤ M := by omega
        have hgs : 1 + N + N * N ≤ M := hM_ge
        have hws : 3 + 2 * N + N * N ≤ 3 * M := by omega
        have h1 : (k + 1) * (1 + N + N * N) ≤ (M + 1) * M := Nat.mul_le_mul (by omega) hgs
        have h2 : k * (3 + 2 * N + N * N) ≤ M * (3 * M) := Nat.mul_le_mul hkM hws
        nlinarith
      have hPoly : gsWitnessBoundPoly.eval M = 40 * M ^ 3 + 40 * M ^ 2 + 40 * M + 40 := by
        simp [gsWitnessBoundPoly_def]
      rw [hPoly]
      have hprod : wList.length * (2 * (2 * M + 2) + 2) ≤
          (4 * M * M + M + 1) * (4 * M + 6) := by
        exact Nat.mul_le_mul hwLen_le (by omega)
      have hfin : (4 * M * M + M + 1) * (4 * M + 6) ≤
          40 * M ^ 3 + 40 * M ^ 2 + 40 * M + 40 := by nlinarith
      exact hEncLen.trans (hprod.trans hfin)

end

end Papers.arxiv_2012_01102
