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

public import Papers.arxiv_2012_01102.Part1_SplittingAux

/-!
# Context-Reduction Structural Decomposition Helper

Uniform hole-preserving context isomorphism and the modular decomposition of `G[·]_S` around a
nonempty module `A` with nonempty attachment set `S`, used in Lemma `lem:conred` (Section 6 /
Appendix A of Acclavio, Horne, and Straßburger 2022). All results are proved under standard Lean
axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-- If `C₁[A]_{R₁} ≃ C₂[A']_{R₂}` via an isomorphism preserving the plugged hole vertices (with
`0 < A.card`), then `C₁ ≃ C₂` sending `R₁ ↔ R₂`, so `C₁[X]_{R₁} ≃ C₂[X]_{R₂}` uniformly for every
graph `X`. -/
public noncomputable def plugIsoOfHolePreserving {C₁ C₂ A A' : Graph} {R₁ : Set (Fin C₁.card)}
    {R₂ : Set (Fin C₂.card)} (hA : 0 < A.card)
    (e : GraphIso (contextPlug C₁ R₁ A) (contextPlug C₂ R₂ A'))
    (hpres : ∀ v : Fin (contextPlug C₁ R₁ A).card,
      (∃ a : Fin A.card, SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ A v = .inr a) ↔
      (∃ a' : Fin A'.card, SimpleGraph.FinVertexLabeledGraph.plugIso C₂ R₂ A' (e v) = .inr a')) :
    ∀ X : Graph, GraphIso (contextPlug C₁ R₁ X) (contextPlug C₂ R₂ X) := by
  let e1 := SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ A
  let e2 := SimpleGraph.FinVertexLabeledGraph.plugIso C₂ R₂ A'
  have hinl : ∀ c : Fin C₁.card, ∃ c' : Fin C₂.card, e2 (e (e1.symm (.inl c))) = .inl c' := by
    intro c
    cases h : e2 (e (e1.symm (.inl c))) with
    | inl c' => exact ⟨c', rfl⟩
    | inr a' =>
      have h1 := (hpres (e1.symm (.inl c))).mpr ⟨a', h⟩
      rcases h1 with ⟨a, ha⟩
      rw [e1.apply_symm_apply] at ha
      cases ha
  have hinlSymm : ∀ c' : Fin C₂.card,
      ∃ c : Fin C₁.card, e1 (e.symm (e2.symm (.inl c'))) = .inl c := by
    intro c'
    cases h : e1 (e.symm (e2.symm (.inl c'))) with
    | inl c => exact ⟨c, rfl⟩
    | inr a =>
      have h1 := (hpres (e.symm (e2.symm (.inl c')))).mp ⟨a, h⟩
      rcases h1 with ⟨a', ha'⟩
      rw [e.apply_symm_apply, e2.apply_symm_apply] at ha'
      cases ha'
  let f : Fin C₁.card → Fin C₂.card := fun c ↦ Classical.choose (hinl c)
  let g : Fin C₂.card → Fin C₁.card := fun c' ↦ Classical.choose (hinlSymm c')
  have hf : ∀ c, e2 (e (e1.symm (.inl c))) = .inl (f c) := fun c ↦ Classical.choose_spec (hinl c)
  have hg : ∀ c', e1 (e.symm (e2.symm (.inl c'))) = .inl (g c') :=
    fun c' ↦ Classical.choose_spec (hinlSymm c')
  have hleft : Function.LeftInverse g f := by
    intro c
    have h1 : e.symm (e2.symm (.inl (f c))) = e1.symm (.inl c) := by
      rw [← hf c, e2.symm_apply_apply, e.symm_apply_apply]
    have h2 : e1 (e.symm (e2.symm (.inl (f c)))) = .inl c := by
      rw [h1, e1.apply_symm_apply]
    have h3 := (hg (f c)).symm.trans h2
    exact Sum.inl.inj h3
  have hright : Function.RightInverse g f := by
    intro c'
    have h1 : e (e1.symm (.inl (g c'))) = e2.symm (.inl c') := by
      rw [← hg c', e1.symm_apply_apply, e.apply_symm_apply]
    have h2 : e2 (e (e1.symm (.inl (g c')))) = .inl c' := by
      rw [h1, e2.apply_symm_apply]
    have h3 := (hf (g c')).symm.trans h2
    exact Sum.inl.inj h3
  let eqvC : Fin C₁.card ≃ Fin C₂.card := ⟨f, g, hleft, hright⟩
  let eC : GraphIso C₁ C₂ :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqvC
      (fun {u v} ↦ by
        have h1 : C₂.graph.Adj (f u) (f v) ↔
            (C₂.toLabeledGraph.plug R₂ A'.toLabeledGraph).graph.Adj (.inl (f u)) (.inl (f v)) :=
          SimpleGraph.LabeledGraph.plug_adj_inl_inl.symm
        have h2 : C₁.graph.Adj u v ↔
            (C₁.toLabeledGraph.plug R₁ A.toLabeledGraph).graph.Adj (.inl u) (.inl v) :=
          SimpleGraph.LabeledGraph.plug_adj_inl_inl.symm
        change C₂.graph.Adj (f u) (f v) ↔ C₁.graph.Adj u v
        rw [h1, h2, ← hf u, ← hf v, e2.map_adj_iff, e.map_adj_iff, e1.symm.map_adj_iff])
      (fun u ↦ by
        change C₂.label (f u) = C₁.label u
        have h1 : C₂.label (f u) =
            (C₂.toLabeledGraph.plug R₂ A'.toLabeledGraph).label (.inl (f u)) := rfl
        have h2 : C₁.label u =
            (C₁.toLabeledGraph.plug R₁ A.toLabeledGraph).label (.inl u) := rfl
        rw [h1, h2, ← hf u, e2.map_label, e.map_label, e1.symm.map_label])
  have hR : ∀ c : Fin C₁.card, c ∈ R₁ ↔ eC c ∈ R₂ := by
    intro c
    let a0 : Fin A.card := ⟨0, hA⟩
    obtain ⟨a0', ha0'⟩ := (hpres (e1.symm (.inr a0))).mp ⟨a0, e1.apply_symm_apply _⟩
    have h1 : c ∈ R₁ ↔
        (C₁.toLabeledGraph.plug R₁ A.toLabeledGraph).graph.Adj (.inl c) (.inr a0) :=
      SimpleGraph.LabeledGraph.plug_adj_inl_inr.symm
    have h2 : eC c ∈ R₂ ↔
        (C₂.toLabeledGraph.plug R₂ A'.toLabeledGraph).graph.Adj (.inl (f c)) (.inr a0') :=
      SimpleGraph.LabeledGraph.plug_adj_inl_inr.symm
    rw [h1, h2, ← hf c, ← ha0', e2.map_adj_iff, e.map_adj_iff, e1.symm.map_adj_iff]
  exact fun X ↦ SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eC
    (SimpleGraph.FinVertexLabeledGraph.Iso.refl X) hR

/-- Plugging `X` into a context `C₁ ⅋ C₂` when the attachment set lies inside `C₂` is isomorphic
to `C₁ ⅋ (C₂[X]_{R₂})`. -/
public def parPlugRightIso (C₁ C₂ : Graph) (R₂ : Set (Fin C₂.card)) (X : Graph) :
    GraphIso (parGraph C₁ (contextPlug C₂ R₂ X))
      (contextPlug (parGraph C₁ C₂)
        {v | ∃ c₂ : Fin C₂.card, finSumFinEquiv.symm v = .inr c₂ ∧ c₂ ∈ R₂} X) := by
  let R12 : Set (Fin (parGraph C₁ C₂).card) :=
    {v | ∃ c₂ : Fin C₂.card, finSumFinEquiv.symm v = .inr c₂ ∧ c₂ ∈ R₂}
  let e1 := SimpleGraph.FinVertexLabeledGraph.parIso C₁ (contextPlug C₂ R₂ X)
  let e2 := SimpleGraph.FinVertexLabeledGraph.plugIso C₂ R₂ X
  let e3 := SimpleGraph.FinVertexLabeledGraph.parIso C₁ C₂
  let e4 := SimpleGraph.FinVertexLabeledGraph.plugIso (parGraph C₁ C₂) R12 X
  let Rmid : Set (Fin C₁.card ⊕ Fin C₂.card) := {x | ∃ c₂ : Fin C₂.card, x = .inr c₂ ∧ c₂ ∈ R₂}
  let eqv : (Fin C₁.card ⊕ (Fin C₂.card ⊕ Fin X.card)) ≃
      ((Fin C₁.card ⊕ Fin C₂.card) ⊕ Fin X.card) := (Equiv.sumAssoc _ _ _).symm
  let eMid : (C₁.toLabeledGraph.par (C₂.toLabeledGraph.plug R₂ X.toLabeledGraph)).Iso
      ((C₁.toLabeledGraph.par C₂.toLabeledGraph).plug Rmid X.toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with c₁ | (c₂ | a) <;> rcases y with c₁' | (c₂' | a') <;>
          simp [eqv, Rmid, SimpleGraph.LabeledGraph.par_graph,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr])
      (fun x ↦ by
        rcases x with c₁ | (c₂ | a) <;>
          simp [eqv, SimpleGraph.LabeledGraph.par_label_inl,
            SimpleGraph.LabeledGraph.par_label_inr,
            SimpleGraph.LabeledGraph.plug_label_inl,
            SimpleGraph.LabeledGraph.plug_label_inr])
  have hR : ∀ x : Fin C₁.card ⊕ Fin C₂.card, x ∈ Rmid ↔ e3.symm x ∈ R12 := by
    intro x
    change (∃ c₂, x = .inr c₂ ∧ c₂ ∈ R₂) ↔
      ∃ c₂, finSumFinEquiv.symm (e3.symm x) = .inr c₂ ∧ c₂ ∈ R₂
    rw [SimpleGraph.FinVertexLabeledGraph.parIso_symm_apply, Equiv.symm_apply_apply]
  exact e1.trans
    ((SimpleGraph.LabeledGraph.Iso.parCongr (SimpleGraph.LabeledGraph.Iso.refl _) e2).trans
      (eMid.trans
        ((SimpleGraph.LabeledGraph.Iso.plugCongr e3.symm
          (SimpleGraph.LabeledGraph.Iso.refl _) hR).trans e4.symm)))

/-- Plugging `X` into a tensor `(M₀'[X]_{S₀'}) ⊗ M₂` is isomorphic to plugging `X` into
`(M₀' ⊗ M₂)` with attachment set `S₀' ∪ M₂`. -/
public def tensPlugLeftIso (M₀' M₂ : Graph) (S₀' : Set (Fin M₀'.card)) (X : Graph) :
    GraphIso (tensGraph (contextPlug M₀' S₀' X) M₂)
      (contextPlug (tensGraph M₀' M₂)
        {v | match finSumFinEquiv.symm v with | .inl u => u ∈ S₀' | .inr _ => True} X) := by
  let R12 : Set (Fin (tensGraph M₀' M₂).card) :=
    {v | match finSumFinEquiv.symm v with | .inl u => u ∈ S₀' | .inr _ => True}
  let e1 := SimpleGraph.FinVertexLabeledGraph.tensIso (contextPlug M₀' S₀' X) M₂
  let e2 := SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' X
  let e3 := SimpleGraph.FinVertexLabeledGraph.tensIso M₀' M₂
  let e4 := SimpleGraph.FinVertexLabeledGraph.plugIso (tensGraph M₀' M₂) R12 X
  let Rmid : Set (Fin M₀'.card ⊕ Fin M₂.card) :=
    {x | match x with | .inl u => u ∈ S₀' | .inr _ => True}
  let eqv : ((Fin M₀'.card ⊕ Fin X.card) ⊕ Fin M₂.card) ≃
      ((Fin M₀'.card ⊕ Fin M₂.card) ⊕ Fin X.card) :=
    { toFun := fun
        | .inl (.inl u) => .inl (.inl u)
        | .inl (.inr x) => .inr x
        | .inr v => .inl (.inr v)
      invFun := fun
        | .inl (.inl u) => .inl (.inl u)
        | .inl (.inr v) => .inr v
        | .inr x => .inl (.inr x)
      left_inv := fun z ↦ by rcases z with (u | x) | v <;> rfl
      right_inv := fun z ↦ by rcases z with (u | v) | x <;> rfl }
  let eMid : ((M₀'.toLabeledGraph.plug S₀' X.toLabeledGraph).tens M₂.toLabeledGraph).Iso
      ((M₀'.toLabeledGraph.tens M₂.toLabeledGraph).plug Rmid X.toLabeledGraph) :=
    SimpleGraph.LabeledGraph.Iso.ofEquiv eqv
      (fun {x y} ↦ by
        rcases x with (u | a) | v <;> rcases y with (u' | a') | v' <;>
          simp [eqv, Rmid, SimpleGraph.LabeledGraph.tens_graph,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr])
      (fun x ↦ by
        rcases x with (u | a) | v <;>
          simp [eqv, SimpleGraph.LabeledGraph.tens_label_inl,
            SimpleGraph.LabeledGraph.tens_label_inr,
            SimpleGraph.LabeledGraph.plug_label_inl,
            SimpleGraph.LabeledGraph.plug_label_inr])
  have hR : ∀ x : Fin M₀'.card ⊕ Fin M₂.card, x ∈ Rmid ↔ e3.symm x ∈ R12 := by
    intro x
    change (match x with | .inl u => u ∈ S₀' | .inr _ => True) ↔
      (match finSumFinEquiv.symm (e3.symm x) with | .inl u => u ∈ S₀' | .inr _ => True)
    rw [SimpleGraph.FinVertexLabeledGraph.tensIso_symm_apply, Equiv.symm_apply_apply]
    exact Iff.rfl
  exact e1.trans
    ((SimpleGraph.LabeledGraph.Iso.tensCongr e2 (SimpleGraph.LabeledGraph.Iso.refl _)).trans
      (eMid.trans
        ((SimpleGraph.LabeledGraph.Iso.plugCongr e3.symm
          (SimpleGraph.LabeledGraph.Iso.refl _) hR).trans e4.symm)))

/-- Context-reduction structural decomposition: when `0 < A.card` and `S.Nonempty`, `G[·]_S`
decomposes uniformly in the hole variable `X` as `G'' ⅋ P[M_1, …, M₀'[X]_{S₀'}, …, M_n]` with
`2 ≤ n`, `P ≠ ⊥` prime, all `M_i` nonempty, and `M i₀ ≃ M₀'[A]_{S₀'}`. -/
public theorem contextPlug_decompose_for_conred (G : Graph) (S : Set (Fin G.card)) (A : Graph)
    (hA : 0 < A.card) (hS : S.Nonempty) :
    ∃ (G'' : Graph) (n : ℕ) (P : SimpleGraph (Fin n)) (M : Fin n → Graph) (i₀ : Fin n)
      (M₀' : Graph) (S₀' : Set (Fin M₀'.card)),
      2 ≤ n ∧ P ≠ ⊥ ∧ P.IsPrimeGraph ∧ (∀ i : Fin n, 0 < (M i).card) ∧
        GraphEquiv (M i₀) (contextPlug M₀' S₀' A) ∧
        (∀ X : Graph, GraphEquiv (contextPlug G S X)
          (parGraph G'' (skeletonCompose P (Function.update M i₀ (contextPlug M₀' S₀' X))))) := by
  classical
  -- Step 1: Split `G` into `G'` (components reaching `S`) and `G''` (remaining components).
  let Vcomp : Set (Fin G.card) := {v | ∃ s ∈ S, G.graph.Reachable s v}
  have hSsub : S ⊆ Vcomp := fun s hs ↦ ⟨s, hs, SimpleGraph.Reachable.refl s⟩
  have hnoCross : ∀ u ∈ Vcomp, ∀ v ∉ Vcomp, ¬ G.graph.Adj u v := fun u ⟨s, hs, hsu⟩ v hv huv ↦
    hv ⟨s, hs, hsu.trans huv.reachable⟩
  let G' : Graph := G.induce Vcomp
  let G'' : Graph := G.induce Vcompᶜ
  let eG' := SimpleGraph.FinVertexLabeledGraph.induceIso G Vcomp
  let S' : Set (Fin G'.card) := {u | (eG' u).1 ∈ S}
  have hS'ne : S'.Nonempty := by
    rcases hS with ⟨s, hs⟩
    refine ⟨eG'.symm ⟨s, hSsub hs⟩, ?_⟩
    change (eG' (eG'.symm ⟨s, hSsub hs⟩)).1 ∈ S
    rw [eG'.apply_symm_apply]
    exact hs
  have hG'pos : 0 < G'.card := by
    rcases hS'ne with ⟨u, _⟩
    exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h u))
  -- Build `eSplitG : G.Iso (parGraph G'' G')` sending `S` into `inr '' S'`.
  let eSplitG : GraphIso G (parGraph G'' G') :=
    (isoParOfNoCrossEdges G Vcomp hnoCross).trans SimpleGraph.FinVertexLabeledGraph.Iso.parComm
  let Rpar : Set (Fin (parGraph G'' G').card) :=
    {v | ∃ c₂ : Fin G'.card, finSumFinEquiv.symm v = .inr c₂ ∧ c₂ ∈ S'}
  have hRpar : ∀ v : Fin G.card, v ∈ S ↔ eSplitG v ∈ Rpar := by
    intro v
    change v ∈ S ↔ ∃ c₂, SimpleGraph.FinVertexLabeledGraph.parIso G'' G' (eSplitG v) = .inr c₂ ∧
      c₂ ∈ S'
    have hcomm : ∀ z : Fin (parGraph G' G'').card,
        SimpleGraph.FinVertexLabeledGraph.parIso G'' G'
          (SimpleGraph.FinVertexLabeledGraph.Iso.parComm z) =
          (SimpleGraph.FinVertexLabeledGraph.parIso G' G'' z).swap := by
      intro z
      simp only [SimpleGraph.FinVertexLabeledGraph.Iso.parComm_def,
        SimpleGraph.LabeledGraph.Iso.trans_apply]
      rw [(SimpleGraph.FinVertexLabeledGraph.parIso G'' G').apply_symm_apply]
      rfl
    have hev : SimpleGraph.FinVertexLabeledGraph.parIso G'' G' (eSplitG v) =
        (SimpleGraph.FinVertexLabeledGraph.parIso G' G''
          (isoParOfNoCrossEdges G Vcomp hnoCross v)).swap := hcomm _
    rw [hev]
    by_cases hv : v ∈ Vcomp
    · rw [parIso_isoParOfNoCrossEdges_of_mem hnoCross hv]
      simp only [Sum.swap_inl, Sum.inr.injEq, exists_eq_left']
      change v ∈ S ↔ (eG' (eG'.symm ⟨v, hv⟩)).1 ∈ S
      rw [eG'.apply_symm_apply]
    · rw [parIso_isoParOfNoCrossEdges_of_not_mem hnoCross hv]
      simp only [Sum.swap_inr, reduceCtorEq, false_and, exists_false, iff_false]
      exact fun h ↦ hv (hSsub h)
  have hSplitX : ∀ X : Graph,
      GraphEquiv (contextPlug G S X) (parGraph G'' (contextPlug G' S' X)) := fun X ↦
    ⟨(SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eSplitG
      (SimpleGraph.FinVertexLabeledGraph.Iso.refl X) hRpar).trans
        (parPlugRightIso G'' G' S' X).symm⟩
  -- Step 2: `H₀ := G'[A]_{S'}` is connected with `2 ≤ H₀.card`.
  let H₀ : Graph := contextPlug G' S' A
  have hH0card : 2 ≤ H₀.card := by change 2 ≤ G'.card + A.card; omega
  let eH0 := SimpleGraph.FinVertexLabeledGraph.plugIso G' S' A
  have hH0conn : H₀.graph.Connected := by
    have hconnMid : (G'.toLabeledGraph.plug S' A.toLabeledGraph).graph.Connected := by
      have : Nonempty (Fin G'.card ⊕ Fin A.card) := ⟨.inr ⟨0, hA⟩⟩
      let a0 : Fin G'.card ⊕ Fin A.card := .inr ⟨0, hA⟩
      have hreach : ∀ x : Fin G'.card ⊕ Fin A.card,
          (G'.toLabeledGraph.plug S' A.toLabeledGraph).graph.Reachable a0 x := by
        intro x
        rcases hS'ne with ⟨s0, hs0⟩
        have ha0s0 : (G'.toLabeledGraph.plug S' A.toLabeledGraph).graph.Adj a0 (.inl s0) := by
          simp [a0, SimpleGraph.LabeledGraph.plug_adj_inr_inl, hs0]
        rcases x with u | a
        · obtain ⟨s, hsS, hsu⟩ := (eG' u).2
          let s' : Fin G'.card := eG'.symm ⟨s, hSsub hsS⟩
          have hs'S' : s' ∈ S' := by
            change (eG' (eG'.symm ⟨s, hSsub hsS⟩)).1 ∈ S
            rw [eG'.apply_symm_apply]; exact hsS
          have ha0s' : (G'.toLabeledGraph.plug S' A.toLabeledGraph).graph.Adj a0 (.inl s') := by
            simp [a0, SimpleGraph.LabeledGraph.plug_adj_inr_inl, hs'S']
          obtain ⟨p⟩ := hsu
          have hpV : ∀ v ∈ p.support, v ∈ Vcomp := fun v hv ↦
            ⟨s, hsS, SimpleGraph.Walk.reachable (p.takeUntil v hv)⟩
          let p' : (G.graph.induce Vcomp).Walk ⟨s, hSsub hsS⟩ (eG' u) := p.induce Vcomp hpV
          have hwalkG : G'.graph.Reachable s' u := by
            have h1 : G'.graph.Reachable (eG'.symm ⟨s, hSsub hsS⟩) (eG'.symm (eG' u)) :=
              ⟨p'.map eG'.symm.toSimpleGraphIso.toHom⟩
            rwa [eG'.symm_apply_apply] at h1
          obtain ⟨q⟩ := hwalkG
          let fInl : G'.graph →g (G'.toLabeledGraph.plug S' A.toLabeledGraph).graph :=
            ⟨Sum.inl, fun h ↦ SimpleGraph.LabeledGraph.plug_adj_inl_inl.mpr h⟩
          exact ha0s'.reachable.trans ⟨q.map fInl⟩
        · have hs0a : (G'.toLabeledGraph.plug S' A.toLabeledGraph).graph.Adj (.inl s0) (.inr a) :=
            by simp [SimpleGraph.LabeledGraph.plug_adj_inl_inr, hs0]
          exact ha0s0.reachable.trans hs0a.reachable
      exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
    exact eH0.symm.toSimpleGraphIso.connected_iff.mp hconnMid
  -- Step 3: Apply Gallai's theorem to `H₀` (Case 3 or Case 4).
  rcases lem_newhope_exists H₀ (by omega) with h1 | h2 | h3 | h4
  · rw [gallaiCase1_iff] at h1; omega
  · rcases (gallaiCase2_iff H₀).mp h2 with ⟨U, V, hU, hV, _, _, ⟨eUV⟩⟩
    exact absurd (eUV.toSimpleGraphIso.connected_iff.mp hH0conn)
      (SimpleGraph.FinVertexLabeledGraph.par_not_connected hU hV)
  · -- Case 3: `H₀` is a tensor (`H₀ᶜ` is disconnected).
    rcases (gallaiCase3_iff H₀).mp h3 with ⟨U, V, hU, hV, _, _, ⟨eUV⟩⟩
    have hNotComplConn : ¬ H₀.graphᶜ.Connected := fun hc ↦
      SimpleGraph.FinVertexLabeledGraph.tens_not_compl_connected hU hV
        ((SimpleGraph.Iso.compl eUV.toSimpleGraphIso).connected_iff.mp hc)
    have hTopNe : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := by
      intro h; have := congrArg (fun g : SimpleGraph (Fin 2) ↦ g.Adj 0 1) h; simp at this
    have hTopPrime : (⊤ : SimpleGraph (Fin 2)).IsPrimeGraph :=
      SimpleGraph.isPrimeGraph_of_ncard_le_two (by simp)
    by_cases hSuniv : S' = Set.univ
    · refine ⟨G'', 2, (⊤ : SimpleGraph (Fin 2)), ![A, G'], 0, unitGraph, ∅, le_rfl,
        hTopNe, hTopPrime, fun i ↦ by fin_cases i <;> assumption,
        ⟨((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph A).trans
          (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar A)).symm⟩,
        fun X ↦ ?_⟩
      have e1 : GraphIso (contextPlug G' S' X) (tensGraph G' X) := by
        rw [hSuniv]; exact SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet G' X
      have e2 : GraphIso (tensGraph G' X)
          (skeletonCompose (⊤ : SimpleGraph (Fin 2))
            (Function.update ![A, G'] 0 (contextPlug unitGraph ∅ X))) :=
        SimpleGraph.FinVertexLabeledGraph.Iso.tensComm.trans
          ((SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr
            ((SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet unitGraph X).trans
              (SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar X)).symm
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl G')).trans
            (SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso
              (Function.update ![A, G'] 0 (contextPlug unitGraph ∅ X))).symm)
      exact def_equiv_trans (hSplitX X)
        ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl G'') (e1.trans e2)⟩
    · obtain ⟨v0, hv0⟩ : ∃ v0 : Fin G'.card, v0 ∉ S' := by
        by_contra hall; push Not at hall; exact hSuniv (Set.eq_univ_iff_forall.mpr hall)
      let a0H : Fin H₀.card := eH0.symm (.inr ⟨0, hA⟩)
      let CA : Set (Fin H₀.card) := {x | H₀.graphᶜ.Reachable a0H x}
      have hA_in_CA : ∀ a : Fin A.card, eH0.symm (.inr a) ∈ CA := by
        intro a
        have hv0a0 : H₀.graphᶜ.Adj a0H (eH0.symm (.inl v0)) := by
          refine ⟨fun h ↦ (by cases eH0.symm.injective h), fun h ↦ ?_⟩
          have h' := (eH0.map_adj_iff (u := a0H) (v := eH0.symm (.inl v0))).mpr h
          rw [eH0.apply_symm_apply, eH0.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl] at h'
          exact hv0 h'
        have hv0a : H₀.graphᶜ.Adj (eH0.symm (.inl v0)) (eH0.symm (.inr a)) := by
          refine ⟨fun h ↦ (by cases eH0.symm.injective h), fun h ↦ ?_⟩
          have h' := (eH0.map_adj_iff (u := eH0.symm (.inl v0)) (v := eH0.symm (.inr a))).mpr h
          rw [eH0.apply_symm_apply, eH0.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inl_inr] at h'
          exact hv0 h'
        exact hv0a0.reachable.trans hv0a.reachable
      have hCA_ne_univ : CA ≠ Set.univ := by
        intro huniv
        apply hNotComplConn
        have : Nonempty (Fin H₀.card) := ⟨a0H⟩
        refine ⟨fun x y ↦ ?_⟩
        have hx : x ∈ CA := huniv ▸ Set.mem_univ x
        have hy : y ∈ CA := huniv ▸ Set.mem_univ y
        exact hx.symm.trans hy
      let U1 : Set (Fin G'.card) := {u | eH0.symm (.inl u) ∈ CA}
      let U2 : Set (Fin G'.card) := U1ᶜ
      have hU2ne : U2.Nonempty := by
        obtain ⟨x, hx⟩ : ∃ x, x ∉ CA := by
          by_contra hall; push Not at hall; exact hCA_ne_univ (Set.eq_univ_iff_forall.mpr hall)
        rcases hx' : eH0 x with u | a
        · have hxEq : x = eH0.symm (.inl u) := by rw [← hx', eH0.symm_apply_apply]
          exact ⟨u, fun h ↦ hx (hxEq ▸ h)⟩
        · have hxEq : x = eH0.symm (.inr a) := by rw [← hx', eH0.symm_apply_apply]
          exact absurd (hxEq ▸ hA_in_CA a) hx
      have hU2subS : U2 ⊆ S' := by
        intro u hu
        by_contra huS
        have hadj : H₀.graphᶜ.Adj a0H (eH0.symm (.inl u)) := by
          refine ⟨fun h ↦ (by cases eH0.symm.injective h), fun h ↦ ?_⟩
          have h' := (eH0.map_adj_iff (u := a0H) (v := eH0.symm (.inl u))).mpr h
          rw [eH0.apply_symm_apply, eH0.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inr_inl] at h'
          exact huS h'
        exact hu hadj.reachable
      have hallCross : ∀ u ∈ U1, ∀ v ∉ U1, G'.graph.Adj u v := by
        intro u hu v hv
        by_contra hnot
        have hne : u ≠ v := fun heq ↦ hv (heq ▸ hu)
        have hcadj : H₀.graphᶜ.Adj (eH0.symm (.inl u)) (eH0.symm (.inl v)) := by
          refine ⟨fun h ↦ hne (Sum.inl.inj (eH0.symm.injective h)), fun h ↦ ?_⟩
          have h' := (eH0.map_adj_iff (u := eH0.symm (.inl u)) (v := eH0.symm (.inl v))).mpr h
          rw [eH0.apply_symm_apply, eH0.apply_symm_apply,
            SimpleGraph.LabeledGraph.plug_adj_inl_inl] at h'
          exact hnot h'
        exact hv (hu.trans hcadj.reachable)
      let M₀' : Graph := G'.induce U1
      let M₂ : Graph := G'.induce U2
      let eM₀' := SimpleGraph.FinVertexLabeledGraph.induceIso G' U1
      let eM₂ := SimpleGraph.FinVertexLabeledGraph.induceIso G' U2
      let S₀' : Set (Fin M₀'.card) := {u | (eM₀' u).1 ∈ S'}
      have hM₂pos : 0 < M₂.card := by
        rcases hU2ne with ⟨u, hu⟩
        have u' : Fin M₂.card := eM₂.symm ⟨u, hu⟩
        exact Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (finCongr h u'))
      have hM₀'Apos : 0 < (contextPlug M₀' S₀' A).card := by
        change 0 < M₀'.card + A.card; omega
      let eG'Tens : GraphIso G' (tensGraph M₀' M₂) := isoTensOfAllCrossEdges G' U1 hallCross
      let Rtens : Set (Fin (tensGraph M₀' M₂).card) :=
        {v | match finSumFinEquiv.symm v with | .inl u => u ∈ S₀' | .inr _ => True}
      have hRtens : ∀ v : Fin G'.card, v ∈ S' ↔ eG'Tens v ∈ Rtens := by
        intro v
        change v ∈ S' ↔ (match SimpleGraph.FinVertexLabeledGraph.tensIso M₀' M₂ (eG'Tens v) with
          | .inl u => u ∈ S₀' | .inr _ => True)
        by_cases hv : v ∈ U1
        · rw [tensIso_isoTensOfAllCrossEdges_of_mem hallCross hv]
          change v ∈ S' ↔ (eM₀' (eM₀'.symm ⟨v, hv⟩)).1 ∈ S'
          rw [eM₀'.apply_symm_apply]
        · rw [tensIso_isoTensOfAllCrossEdges_of_not_mem hallCross hv]
          simp only [iff_true]
          exact hU2subS hv
      refine ⟨G'', 2, (⊤ : SimpleGraph (Fin 2)), ![contextPlug M₀' S₀' A, M₂], 0, M₀', S₀',
        le_rfl, hTopNe, hTopPrime, fun i ↦ by fin_cases i <;> assumption,
        def_equiv_refl _, fun X ↦ ?_⟩
      have ePT : GraphIso (contextPlug G' S' X) (tensGraph (contextPlug M₀' S₀' X) M₂) :=
        (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr eG'Tens
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl X) hRtens).trans
          (tensPlugLeftIso M₀' M₂ S₀' X).symm
      have eTop := (SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso
        (Function.update ![contextPlug M₀' S₀' A, M₂] 0 (contextPlug M₀' S₀' X))).symm
      exact def_equiv_trans (hSplitX X)
        ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl G'') (ePT.trans eTop)⟩
  · -- Case 4: `H₀ ≃ P[M_1, …, M_n]` with `4 ≤ n`, `P` prime, all `M_i` nonempty.
    rcases (gallaiCase4_iff H₀).mp h4 with ⟨n, P, M, hn4, hP, hMcard, ⟨ePM⟩⟩
    let UA : Set (Fin (skeletonCompose P M).card) :=
      {v | ∃ a : Fin A.card, eH0 (ePM.symm v) = .inr a}
    have hUAmod : IsModule (skeletonCompose P M) UA := by
      intro w hw x y hx hy
      rcases hx with ⟨ax, hax⟩
      rcases hy with ⟨ay, hay⟩
      have hwx : (skeletonCompose P M).graph.Adj w x ↔
          (G'.toLabeledGraph.plug S' A.toLabeledGraph).graph.Adj
            (eH0 (ePM.symm w)) (.inr ax) := by
        rw [← hax, eH0.map_adj_iff, ePM.symm.map_adj_iff]
      have hwy : (skeletonCompose P M).graph.Adj w y ↔
          (G'.toLabeledGraph.plug S' A.toLabeledGraph).graph.Adj
            (eH0 (ePM.symm w)) (.inr ay) := by
        rw [← hay, eH0.map_adj_iff, ePM.symm.map_adj_iff]
      rw [hwx, hwy]
      rcases hwe : eH0 (ePM.symm w) with u | a
      · simp [SimpleGraph.LabeledGraph.plug_adj_inl_inr]
      · exact absurd ⟨a, hwe⟩ hw
    have hUAne : UA.Nonempty := by
      refine ⟨ePM (eH0.symm (.inr ⟨0, hA⟩)), ⟨0, hA⟩, ?_⟩
      rw [ePM.symm_apply_apply, eH0.apply_symm_apply]
    have hUAprop : UA ≠ Set.univ := by
      intro huniv
      have hmem : ePM (eH0.symm (.inl ⟨0, hG'pos⟩)) ∈ UA := huniv ▸ Set.mem_univ _
      rcases hmem with ⟨a, ha⟩
      rw [ePM.symm_apply_apply, eH0.apply_symm_apply] at ha
      cases ha
    obtain ⟨i₀, hi₀⟩ := proper_module_subset_fiber hn4 P hP M (fun i ↦ (hMcard i).1)
      UA hUAmod hUAne hUAprop
    let eC := SimpleGraph.FinVertexLabeledGraph.composeIso P M
    let UfibA : Set (Fin (M i₀).card) := {u | eC.symm ⟨i₀, u⟩ ∈ UA}
    have hUfibA_mod : IsModule (M i₀) UfibA := by
      intro w hw x y hx hy
      have hw' : eC.symm ⟨i₀, w⟩ ∉ UA := hw
      have h1 := hUAmod hw' hx hy
      have hadj : ∀ u v : Fin (M i₀).card,
          (skeletonCompose P M).graph.Adj (eC.symm ⟨i₀, u⟩) (eC.symm ⟨i₀, v⟩) ↔
            (M i₀).graph.Adj u v := fun u v ↦ by
        rw [(eC.map_adj_iff).symm, eC.apply_symm_apply, eC.apply_symm_apply,
          SimpleGraph.LabeledGraph.compose_adj_mk_same]
      rwa [hadj w x, hadj w y] at h1
    let M₀' : Graph := (M i₀).induce UfibAᶜ
    let ePlugMod := SimpleGraph.FinVertexLabeledGraph.plugIsoOfModule (M i₀) hUfibA_mod
    let S₀' : Set (Fin M₀'.card) :=
      {u | ∀ x ∈ UfibA, (M i₀).graph.Adj
        (SimpleGraph.FinVertexLabeledGraph.induceIso (M i₀) UfibAᶜ u).1 x}
    -- Show `(M i₀).induce UfibA ≃ A`!
    let eIndA := SimpleGraph.FinVertexLabeledGraph.induceIso (M i₀) UfibA
    have hToFibA : ∀ a : Fin A.card,
        ∃ u : Fin (M i₀).card, eC (ePM (eH0.symm (.inr a))) = ⟨i₀, u⟩ := by
      intro a
      have hmem : ePM (eH0.symm (.inr a)) ∈ UA :=
        ⟨a, by rw [ePM.symm_apply_apply, eH0.apply_symm_apply]⟩
      have h1 := hi₀ _ hmem
      rcases hp : eC (ePM (eH0.symm (.inr a))) with ⟨j, u⟩
      rw [hp] at h1; dsimp only at h1; subst h1
      exact ⟨u, rfl⟩
    let fA : Fin A.card → ↥UfibA := fun a ↦
      ⟨Classical.choose (hToFibA a), ⟨a, by
        have hc := Classical.choose_spec (hToFibA a)
        rw [← hc, eC.symm_apply_apply, ePM.symm_apply_apply, eH0.apply_symm_apply]⟩⟩
    let gA : ↥UfibA → Fin A.card := fun u ↦ Classical.choose u.2
    have hAleft : Function.LeftInverse gA fA := by
      intro a
      have h1 : eH0 (ePM.symm (eC.symm ⟨i₀, (fA a).1⟩)) = .inr (gA (fA a)) :=
        Classical.choose_spec (fA a).2
      have hc : eC (ePM (eH0.symm (.inr a))) = ⟨i₀, (fA a).1⟩ := Classical.choose_spec (hToFibA a)
      have h2 : eH0 (ePM.symm (eC.symm ⟨i₀, (fA a).1⟩)) = .inr a := by
        rw [← hc, eC.symm_apply_apply, ePM.symm_apply_apply, eH0.apply_symm_apply]
      exact Sum.inr.inj (h1.symm.trans h2)
    have hAright : Function.RightInverse gA fA := by
      rintro ⟨u, hu⟩
      apply Subtype.ext
      dsimp only [fA, gA]
      have h1 := Classical.choose_spec hu
      have h2 := Classical.choose_spec (hToFibA (Classical.choose hu))
      have h3 : eC (ePM (eH0.symm (.inr (Classical.choose hu)))) = ⟨i₀, u⟩ := by
        rw [← h1, eH0.symm_apply_apply, ePM.apply_symm_apply, eC.apply_symm_apply]
      have h4 := h2.symm.trans h3
      exact eq_of_heq (Sigma.mk.inj_iff.mp h4).2
    let eIndAIso : GraphIso ((M i₀).induce UfibA) A :=
      eIndA.trans (SimpleGraph.LabeledGraph.Iso.ofEquiv ⟨fA, gA, hAleft, hAright⟩
        (fun {a b} ↦ by
          have ha := Classical.choose_spec (hToFibA a)
          have hb := Classical.choose_spec (hToFibA b)
          change (M i₀).graph.Adj (fA a).1 (fA b).1 ↔ A.graph.Adj a b
          have h1 : (M i₀).graph.Adj (fA a).1 (fA b).1 ↔
              (skeletonCompose P M).graph.Adj
                (ePM (eH0.symm (.inr a))) (ePM (eH0.symm (.inr b))) := by
            rw [(eC.map_adj_iff).symm, ha, hb, SimpleGraph.LabeledGraph.compose_adj_mk_same]
          rw [h1, ePM.map_adj_iff, eH0.symm.map_adj_iff,
            SimpleGraph.LabeledGraph.plug_adj_inr_inr])
        (fun a ↦ by
          have ha := Classical.choose_spec (hToFibA a)
          change (M i₀).label (fA a).1 = A.label a
          have h1 : (M i₀).label (fA a).1 =
              (SimpleGraph.LabeledGraph.compose P (fun i ↦ (M i).toLabeledGraph)).label
                ⟨i₀, (fA a).1⟩ := rfl
          rw [h1, ← ha, eC.map_label, ePM.map_label, eH0.symm.map_label]
          rfl)).symm
    let eMi0 : GraphIso (M i₀) (contextPlug M₀' S₀' A) :=
      SimpleGraph.LabeledGraph.Iso.trans ePlugMod
        (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
          (SimpleGraph.FinVertexLabeledGraph.Iso.refl M₀') eIndAIso (fun _ ↦ Iff.rfl))
    -- Now use `plugIsoOfHolePreserving`!
    let C₁ : Graph := skeletonCompose P (Function.update M i₀ unitGraph)
    let R₁ : Set (Fin C₁.card) :=
      {v : Fin (skeletonCompose P (Function.update M i₀ unitGraph)).card |
        P.Adj (finSigmaFinEquiv.symm v).1 i₀}
    let R₁₂ : Set (Fin (contextPlug C₁ R₁ M₀').card) :=
      {v | (finSumFinEquiv.symm v).elim (· ∈ R₁) (· ∈ S₀')}
    let eCompPlug : ∀ X : Graph, GraphIso
        (skeletonCompose P (Function.update M i₀ (contextPlug M₀' S₀' X)))
        (contextPlug (contextPlug C₁ R₁ M₀') R₁₂ X) := fun X ↦
      SimpleGraph.LabeledGraph.Iso.trans
        (composeUpdateAsPlugIso P M i₀ (contextPlug M₀' S₀' X))
        (SimpleGraph.LabeledGraph.Iso.trans
          (plugAssocIso C₁ M₀' R₁ S₀' X)
          (SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
            (SimpleGraph.FinVertexLabeledGraph.Iso.refl X)
            (fun v ↦ by
              simp only [Set.mem_ofPred_eq, R₁₂,
                SimpleGraph.FinVertexLabeledGraph.Iso.refl_apply]
              rcases finSumFinEquiv.symm v with x | y <;> simp)))
    let eFam : ∀ j : Fin n, GraphIso (M j)
        (Function.update M i₀ (contextPlug M₀' S₀' A) j) := fun j ↦
      if hj : j = i₀ then
        (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by rw [hj])).trans
          (eMi0.trans (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp [hj])))
      else
        SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (by simp [hj])
    let eStep1 : GraphIso (skeletonCompose P M)
        (skeletonCompose P (Function.update M i₀ (contextPlug M₀' S₀' A))) :=
      SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr (SimpleGraph.Iso.refl (G := P)) eFam
    let eAll : GraphIso (contextPlug G' S' A) (contextPlug (contextPlug C₁ R₁ M₀') R₁₂ A) :=
      ePM.trans (eStep1.trans (eCompPlug A))
    -- Verify `eAll` preserves the hole `A`!
    have hpres : ∀ v : Fin (contextPlug G' S' A).card,
        (∃ a : Fin A.card, eH0 v = .inr a) ↔
        (∃ a' : Fin A.card,
          SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M₀') R₁₂ A (eAll v) =
            .inr a') := by
      intro v
      have h1 : (∃ a : Fin A.card, eH0 v = .inr a) ↔ ePM v ∈ UA := by
        constructor
        · rintro ⟨a, ha⟩; exact ⟨a, by rw [ePM.symm_apply_apply]; exact ha⟩
        · rintro ⟨a, ha⟩; rw [ePM.symm_apply_apply] at ha; exact ⟨a, ha⟩
      have h2 : (∃ a' : Fin A.card,
          SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M₀') R₁₂ A (eAll v) =
            .inr a') ↔
          ePM v ∈ UA := by
        set w := ePM v
        have heAll : eAll v = eCompPlug A (eStep1 w) := rfl
        rw [heAll]
        let eMX := SimpleGraph.FinVertexLabeledGraph.composeIso P
          (Function.update M i₀ (contextPlug M₀' S₀' A))
        let eP0 := SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' A
        have hPlugAssocInr : ∀ z : Fin (contextPlug C₁ R₁ (contextPlug M₀' S₀' A)).card,
            (∃ a' : Fin A.card,
              SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M₀') R₁₂ A
                ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
                  (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
                  (SimpleGraph.FinVertexLabeledGraph.Iso.refl A)
                  (fun u ↦ by
                    simp only [Set.mem_ofPred_eq, R₁₂,
                      SimpleGraph.FinVertexLabeledGraph.Iso.refl_apply]
                    rcases finSumFinEquiv.symm u with x | y <;> simp))
                  (plugAssocIso C₁ M₀' R₁ S₀' A z)) = .inr a') ↔
            (∃ (b : Fin (contextPlug M₀' S₀' A).card) (a' : Fin A.card),
              SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug M₀' S₀' A) z = .inr b ∧
              eP0 b = .inr a') := by
          intro z
          simp only [SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr_def,
            SimpleGraph.LabeledGraph.Iso.trans_apply]
          rw [(SimpleGraph.FinVertexLabeledGraph.plugIso
            (contextPlug C₁ R₁ M₀') R₁₂ A).apply_symm_apply]
          have hReflPlug : ∀ (R R' : Set (Fin (contextPlug C₁ R₁ M₀').card))
              (hR : ∀ u, u ∈ R ↔ SimpleGraph.FinVertexLabeledGraph.Iso.refl _ u ∈ R') x,
              SimpleGraph.LabeledGraph.Iso.plugCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl (contextPlug C₁ R₁ M₀'))
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl A) hR x = x := by
            intro R R' hR x
            cases x with
            | inl c =>
              rw [SimpleGraph.LabeledGraph.Iso.plugCongr_apply_inl,
                SimpleGraph.FinVertexLabeledGraph.Iso.refl_apply]
            | inr a =>
              rw [SimpleGraph.LabeledGraph.Iso.plugCongr_apply_inr,
                SimpleGraph.FinVertexLabeledGraph.Iso.refl_apply]
          rw [hReflPlug]
          change (∃ a' : Fin A.card,
            SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M₀') _ A
              ((SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M₀') _ A).symm _) =
              .inr a') ↔ _
          rw [(SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M₀') _
            A).apply_symm_apply]
          simp only [RelIso.coe_fn_toEquiv]
          rcases hz : SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug M₀' S₀' A) z with
            c | b
          · change (∃ a' : Fin A.card,
              Sum.inl ((SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ M₀').symm (.inl c)) =
                .inr a') ↔ _
            simp only [reduceCtorEq, exists_false, false_and]
          · rcases hb : eP0 b with u0 | a0
            · have hb' : SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' A b = .inl u0 := hb
              change (∃ a' : Fin A.card,
                ((SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ M₀').symm.plugCongr
                  (SimpleGraph.LabeledGraph.Iso.refl A.toLabeledGraph) _)
                  ((Equiv.sumAssoc _ _ _).symm
                    (.inr (SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' A b))) =
                  .inr a') ↔ _
              rw [hb']
              change (∃ a' : Fin A.card,
                Sum.inl ((SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ M₀').symm (.inr u0)) =
                  .inr a') ↔ _
              simp only [reduceCtorEq, exists_false, false_iff, not_exists, not_and]
              rintro x y hxb hx; cases hxb; rw [hb] at hx; cases hx
            · have hb' : SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' A b = .inr a0 := hb
              change (∃ a' : Fin A.card,
                ((SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ M₀').symm.plugCongr
                  (SimpleGraph.LabeledGraph.Iso.refl A.toLabeledGraph) _)
                  ((Equiv.sumAssoc _ _ _).symm
                    (.inr (SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' A b))) =
                  .inr a') ↔ _
              rw [hb']
              change (∃ a' : Fin A.card, Sum.inr a0 = Sum.inr a') ↔ _
              simp only [Sum.inr.injEq, exists_eq', true_iff]
              exact ⟨b, a0, rfl, hb⟩
        have hCompUpdInr : ∀ z : Fin (skeletonCompose P
            (Function.update M i₀ (contextPlug M₀' S₀' A))).card,
            ∀ b : Fin (contextPlug M₀' S₀' A).card,
            SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug M₀' S₀' A)
              (composeUpdateAsPlugIso P M i₀ (contextPlug M₀' S₀' A) z) = .inr b ↔
            ∃ h : (eMX z).1 = i₀,
              Fin.cast (by rw [h, Function.update_self]) (eMX z).2 = b := by
          intro z b
          change (SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug M₀' S₀' A))
            ((SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁ (contextPlug M₀' S₀' A)).symm _) =
            .inr b ↔ _
          rw [(SimpleGraph.FinVertexLabeledGraph.plugIso C₁ R₁
            (contextPlug M₀' S₀' A)).apply_symm_apply]
          simp only [RelIso.coe_fn_toEquiv]
          rcases hmz : eMX z with ⟨j, u⟩
          dsimp only
          by_cases hj : j = i₀
          · subst hj
            simp only [SimpleGraph.LabeledGraph.Iso.ofEquiv_apply, Equiv.coe_fn_mk, dite_true,
              SimpleGraph.LabeledGraph.Iso.plugCongr_apply_inr,
              SimpleGraph.LabeledGraph.Iso.refl_apply, Sum.inr.injEq, exists_true_left]
          · simp only [SimpleGraph.LabeledGraph.Iso.ofEquiv_apply, Equiv.coe_fn_mk, hj, dite_false,
              SimpleGraph.LabeledGraph.Iso.plugCongr_apply_inl, reduceCtorEq, false_iff,
              not_exists]
            exact fun h ↦ h.elim
        have hRHS : ∀ z : Fin (skeletonCompose P
            (Function.update M i₀ (contextPlug M₀' S₀' A))).card,
            (∃ a' : Fin A.card,
              SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M₀') R₁₂ A
                (eCompPlug A z) = .inr a') ↔
            (∃ (h : (eMX z).1 = i₀) (a' : Fin A.card),
              eP0 (Fin.cast (by rw [h, Function.update_self]) (eMX z).2) = .inr a') := by
          intro z
          change (∃ a' : Fin A.card,
            SimpleGraph.FinVertexLabeledGraph.plugIso (contextPlug C₁ R₁ M₀') R₁₂ A
              ((SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl _)
                (SimpleGraph.FinVertexLabeledGraph.Iso.refl A)
                (fun u ↦ by
                  simp only [Set.mem_ofPred_eq, R₁₂,
                    SimpleGraph.FinVertexLabeledGraph.Iso.refl_apply]
                  rcases finSumFinEquiv.symm u with x | y <;> simp))
                (plugAssocIso C₁ M₀' R₁ S₀' A
                  (composeUpdateAsPlugIso P M i₀ (contextPlug M₀' S₀' A) z))) = .inr a') ↔ _
          rw [hPlugAssocInr]
          constructor
          · rintro ⟨b, a', hb, ha'⟩
            rcases (hCompUpdInr z b).mp hb with ⟨h, rfl⟩
            exact ⟨h, a', ha'⟩
          · rintro ⟨h, a', ha'⟩
            exact ⟨Fin.cast (by rw [h, Function.update_self]) (eMX z).2, a',
              (hCompUpdInr z _).mpr ⟨h, rfl⟩, ha'⟩
        rw [hRHS (eStep1 w)]
        have heS : eMX (eStep1 w) = ⟨(eC w).1, eFam (eC w).1 (eC w).2⟩ := by
          change eMX (eMX.symm _) = _
          rw [eMX.apply_symm_apply]
          rfl
        rw [heS]
        dsimp only
        have hofEq_cast : ∀ {G₁ G₂ : Graph} (h : G₁ = G₂) (x : Fin G₁.card),
            Fin.cast (congrArg Graph.card h.symm)
              (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq h x) = x := by
          rintro G₁ _ rfl x; rfl
        have heMi0_apply : ∀ u : Fin (M i₀).card,
            eP0 (eMi0 u) =
              if hu : u ∈ UfibA then .inr (gA ⟨u, hu⟩)
              else .inl ((SimpleGraph.FinVertexLabeledGraph.induceIso (M i₀) UfibAᶜ).symm
                ⟨u, hu⟩) := by
          intro u
          have h1 : eP0 (eMi0 u) =
              ((SimpleGraph.LabeledGraph.Iso.refl M₀'.toLabeledGraph).plugCongr
                (R := S₀') (R' := S₀') eIndAIso (fun _ ↦ Iff.rfl))
                (SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' ((M i₀).induce UfibA)
                  (ePlugMod u)) :=
            eP0.apply_symm_apply _
          rw [h1]
          have h2 : SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' ((M i₀).induce UfibA)
                (ePlugMod u) =
              if hu : u ∈ UfibA then
                .inr (eIndA.symm ⟨u, hu⟩)
              else
                .inl ((SimpleGraph.FinVertexLabeledGraph.induceIso (M i₀) UfibAᶜ).symm
                  ⟨u, hu⟩) := by
            simp only [ePlugMod, SimpleGraph.FinVertexLabeledGraph.plugIsoOfModule_def,
              SimpleGraph.LabeledGraph.Iso.trans_apply]
            change (SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' ((M i₀).induce UfibA))
              ((SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀' ((M i₀).induce UfibA)).symm _) =
              _
            rw [(SimpleGraph.FinVertexLabeledGraph.plugIso M₀' S₀'
              ((M i₀).induce UfibA)).apply_symm_apply]
            by_cases hu : u ∈ UfibA
            · simp only [hu, dite_true,
                SimpleGraph.LabeledGraph.plugIsoOfModule_apply_of_mem _ _ hu,
                SimpleGraph.LabeledGraph.Iso.plugCongr_apply_inr]
              rfl
            · simp only [hu, dite_false,
                SimpleGraph.LabeledGraph.plugIsoOfModule_apply_of_not_mem _ _ hu,
                SimpleGraph.LabeledGraph.Iso.plugCongr_apply_inl]
          rw [h2]
          split_ifs with hu
          · change Sum.inr (eIndAIso (eIndA.symm ⟨u, hu⟩)) = _
            congr 1
            simp only [eIndAIso, SimpleGraph.LabeledGraph.Iso.trans_apply,
              eIndA.apply_symm_apply]
            rfl
          · rfl
        constructor
        · rintro ⟨hj, a', ha'⟩
          revert hj ha'
          rcases hcw : eC w with ⟨j, u⟩
          intro hj ha'
          dsimp only at hj ha'; subst hj
          have heFam_eq : Fin.cast (by rw [Function.update_self]) (eFam j u) = eMi0 u := by
            simp only [eFam, dite_true, SimpleGraph.FinVertexLabeledGraph.Iso.trans_apply,
              SimpleGraph.FinVertexLabeledGraph.Iso.ofEq_apply]
            exact hofEq_cast (Function.update_self j (contextPlug M₀' S₀' A) M).symm (eMi0 u)
          rw [heFam_eq, heMi0_apply] at ha'
          have huMem : u ∈ UfibA := by
            by_contra hnot
            simp [hnot] at ha'
          have hweq : w = eC.symm ⟨j, u⟩ := by rw [← hcw, eC.symm_apply_apply]
          rwa [hweq]
        · intro hwUA
          have hj : (eC w).1 = i₀ := hi₀ w hwUA
          rcases hcw : eC w with ⟨j, u⟩
          rw [hcw] at hj; dsimp only at hj; subst hj
          have huMem : u ∈ UfibA := by
            change eC.symm ⟨j, u⟩ ∈ UA
            rw [← hcw, eC.symm_apply_apply]; exact hwUA
          refine ⟨rfl, gA ⟨u, huMem⟩, ?_⟩
          have heFam_eq : Fin.cast (by rw [Function.update_self]) (eFam j u) = eMi0 u := by
            simp only [eFam, dite_true, SimpleGraph.FinVertexLabeledGraph.Iso.trans_apply,
              SimpleGraph.FinVertexLabeledGraph.Iso.ofEq_apply]
            exact hofEq_cast (Function.update_self j (contextPlug M₀' S₀' A) M).symm (eMi0 u)
          rw [heFam_eq, heMi0_apply]
          simp [huMem]
      exact h1.trans h2.symm
    have hUnifG' := plugIsoOfHolePreserving hA eAll hpres
    have hPne : P ≠ ⊥ := by
      intro hbot
      obtain ⟨j, hij⟩ := hP.exists_adj_of_three_le (by simp; omega) ⟨0, by omega⟩
      rw [hbot] at hij; exact hij
    refine ⟨G'', n, P, M, i₀, M₀', S₀', by omega, hPne, hP, fun i ↦ (hMcard i).1, ⟨eMi0⟩,
      fun X ↦ ?_⟩
    exact def_equiv_trans (hSplitX X)
      ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parCongr
        (SimpleGraph.FinVertexLabeledGraph.Iso.refl G'')
        ((hUnifG' X).trans (eCompPlug X).symm)⟩

end

end Papers.arxiv_2012_01102
