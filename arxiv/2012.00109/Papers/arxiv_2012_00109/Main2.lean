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

public import Papers.arxiv_2012_00109.Clones

/-!
# `Lemma lemo2`, `Theorem main2`, and the Non-Isomorphic Stack Counterexample (Figs. 2 and 3)

This module establishes the stack-identification profile invariance lemma and the stack-identified
reconstruction theorems (`orchard2.tex`, Section 3 and Section 4) under standard Lean axioms:

1. **Stack-identification ancestral profile and `Lemma lemo2`** (`stackId_nonLeaf_mk`,
   `stackId_pathCount_mk`, `stackId_ancestralVec_mk`, `lemo2`): quotienting sinks preserves leaf
   path counts, and orchard networks with the same ancestral profile have stack identifications
   with the same ancestral profile.
2. **In-degree matching for binary networks and `Theorem main2`** (`lemo2_inDegMatched_of_isBinary`,
   `main2_inDegMatched`, `main2_binary`, `main2_binary_iso`): for binary orchard networks with the
   same ancestral profile, sink fiber multiplicities and `clones1`/`clones2` upgrade `lemo2` to
   `SameAncestralProfileInDeg (stackId N ho) (stackId N' ho')`, yielding
   `Isomorphic (stackId N ho) (stackId N' ho')` via `main1_inDegMatched`.
3. **Figures 2 and 3 (`sameprofile.pdf`, `stack.pdf`, `orchard2.tex:115-128,165-170`)**: explicit
   11-vertex binary orchard networks `fig2Net` and `fig2Net'` on `Fin 4` leaves with stacks,
   identical ancestral profiles, `¬ Isomorphic fig2Net fig2Net'`, and
   `Isomorphic (stackId fig2Net _) (stackId fig2Net' _)`.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v v₁ v₂

public section

section StackIdAncestralProfileAndLemo2

private lemma mk_sinkBottomQ_eq {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) (q : Sink N) :
    Quotient.mk (sinkSetoid N) (sinkBottomQ N q) = q := by
  induction q using Quotient.inductionOn with
  | h v =>
    rw [sinkBottomQ_mk]
    exact Quotient.sound (sinkSetoid_symm N (sinkBottom_mem_class N v))

private lemma reflTransGen_le_of_equiv_fin {V : Type*} {D : Digraph V} {n : ℕ}
    (e : V ≃ Fin n) (he : ∀ ⦃u v : V⦄, D.Adj u v → e u < e v)
    {a b : V} (h : ReflTransGen D.Adj a b) : (e a).1 ≤ (e b).1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (le_of_lt (he hbc))

/-- Quotienting a non-leaf vertex `v` in `stackId N ho` produces a non-leaf vertex. -/
theorem stackId_nonLeaf_mk {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) (v : N.NonLeaf) :
    Quotient.mk (sinkSetoid N) v.1 ∉ Set.range (@PhylogeneticNetwork.leaf X (Sink N)
      (by classical exact inferInstance) (stackId N ho)) := by
  rintro ⟨x, hx⟩
  rw [stackId_leaf] at hx
  have hnot : ¬ N.IsReticulation (N.leaf x) := fun h ↦ h.notMem_range_leaf ⟨x, rfl⟩
  have heq := sinkSetoid_eq_of_not_isReticulation N hnot (Quotient.exact hx)
  exact v.2 ⟨x, heq⟩

private lemma stackId_pathCount_mk_q {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) (x : X) :
    ∀ q : Sink N,
      pathCount (@PhylogeneticNetwork.acyclic X (Sink N)
          (by classical exact inferInstance) (stackId N ho))
        q ((@PhylogeneticNetwork.leaf X (Sink N)
          (by classical exact inferInstance) (stackId N ho)) x) =
      pathCount N.acyclic (sinkBottomQ N q) (N.leaf x) := by
  classical
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let dist : V → ℕ := fun z ↦ Fintype.card V - (e z).1
  have hrec : ∀ k : ℕ, ∀ q : Sink N, dist (sinkBottomQ N q) = k →
      pathCount (stackId N ho).acyclic q ((stackId N ho).leaf x) =
        pathCount N.acyclic (sinkBottomQ N q) (N.leaf x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro q hqk
      by_cases hqx : q = (stackId N ho).leaf x
      · have hqx' : q = Quotient.mk (sinkSetoid N) (N.leaf x) := by
          simpa only [stackId_leaf] using hqx
        have hbot : sinkBottomQ N q = N.leaf x := by
          rw [hqx', sinkBottomQ_mk]
          exact sinkBottom_eq_self_of_not_isReticulation N (fun h ↦ h.notMem_range_leaf ⟨x, rfl⟩)
        rw [hbot, hqx, pathCount_self, pathCount_self]
      · have hbx : sinkBottomQ N q ≠ N.leaf x := fun h ↦ by
          apply hqx
          rw [stackId_leaf, ← h]
          exact (mk_sinkBottomQ_eq N q).symm
        rw [pathCount_rec (stackId N ho).acyclic hqx, pathCount_rec N.acyclic hbx]
        have hf_map : ∀ w ∈ Finset.univ.filter (fun w : V ↦ N.digraph.Adj (sinkBottomQ N q) w),
            Quotient.mk (sinkSetoid N) w ∈
              Finset.univ.filter (fun q' : Sink N ↦ (stackId N ho).digraph.Adj q q') := by
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [stackId_adj_iff]
          have hne_q : q ≠ Quotient.mk (sinkSetoid N) w := by
            intro heq
            have hr := Quotient.exact ((mk_sinkBottomQ_eq N q).trans heq)
            by_cases hret : N.IsReticulation (sinkBottomQ N q)
            · have hrc : w = N.retChild (sinkBottomQ N q) := (N.adj_iff_eq_retChild hret).mp hw.2
              have hnot : ¬ N.IsReticulation w := by
                rw [hrc]
                induction q using Quotient.inductionOn with
                | h v =>
                  rw [sinkBottomQ_mk]
                  exact sinkBottom_exit N v (by rwa [sinkBottomQ_mk] at hret)
              exact hnot ((sinkSetoid_isReticulation_iff N hr).mp hret)
            · exact N.acyclic.isLoopless.not_adj_self w
                ((sinkSetoid_eq_of_not_isReticulation N hret hr) ▸ hw.2)
          exact ⟨hne_q, sinkBottomQ N q, w, mk_sinkBottomQ_eq N q, rfl, hw.2⟩
        have hinj : ∀ w₁ ∈ (Finset.univ.filter (fun w : V ↦
              N.digraph.Adj (sinkBottomQ N q) w) : Set V),
            ∀ w₂ ∈ (Finset.univ.filter (fun w : V ↦
              N.digraph.Adj (sinkBottomQ N q) w) : Set V),
            Quotient.mk (sinkSetoid N) w₁ = Quotient.mk (sinkSetoid N) w₂ → w₁ = w₂ := by
          intro w₁ hw₁ w₂ hw₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
          exact no_common_parent_in_sink ho (Quotient.exact heq) hw₁.2 hw₂.2
        have hsurj : ∀ q' ∈ (Finset.univ.filter (fun q' : Sink N ↦
              (stackId N ho).digraph.Adj q q') : Set (Sink N)),
            ∃ w ∈ Finset.univ.filter (fun w : V ↦ N.digraph.Adj (sinkBottomQ N q) w),
              Quotient.mk (sinkSetoid N) w = q' := by
          intro q' hq'
          rw [Finset.mem_coe, Finset.mem_filter, stackId_adj_iff] at hq'
          rcases hq'.2 with ⟨hne, u₁, u₂, hu₁, hu₂, h12⟩
          have hr : (sinkSetoid N).r (sinkBottomQ N q) u₁ :=
            Quotient.exact ((mk_sinkBottomQ_eq N q).trans hu₁.symm)
          have hnot : ¬ (sinkSetoid N).r (sinkBottomQ N q) u₂ := fun h ↦
            hne ((mk_sinkBottomQ_eq N q).symm.trans ((Quotient.sound h).trans hu₂))
          have hu₁_eq : u₁ = sinkBottomQ N q := by
            have h1 := eq_sinkBottom_of_adj_not_r N hr h12 hnot
            have h2 : sinkBottom N (sinkBottomQ N q) = sinkBottomQ N q := by
              induction q using Quotient.inductionOn with
              | h v => simp only [sinkBottomQ_mk, sinkBottom_idem]
            exact h1.trans h2
          exact ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁_eq ▸ h12⟩, hu₂⟩
        refine (Finset.sum_nbij (fun w ↦ Quotient.mk (sinkSetoid N) w)
            hf_map hinj hsurj fun w hw ↦ ?_).symm
        rw [Finset.mem_filter] at hw
        have hreach : ReflTransGen N.digraph.Adj w (sinkBottom N w) :=
          ReflTransGen.mono
            (fun _ _ hab ↦ ((N.isStackArc_iff).mp ((stackArcRel_iff N).mp hab)).2.2)
            w (sinkBottom N w) (sinkBottom_reflTransGen N w)
        have hlt_e : (e (sinkBottomQ N q)).1 < (e (sinkBottom N w)).1 :=
          lt_of_lt_of_le (he hw.2) (reflTransGen_le_of_equiv_fin e he hreach)
        have hlt : dist (sinkBottomQ N (Quotient.mk (sinkSetoid N) w)) < k := by
          rw [sinkBottomQ_mk]
          have hb : (e (sinkBottom N w)).1 < Fintype.card V := (e (sinkBottom N w)).2
          dsimp only [dist] at hqk ⊢
          omega
        have ih_w := ih _ hlt (Quotient.mk (sinkSetoid N) w) rfl
        rw [sinkBottomQ_mk] at ih_w
        exact (pathCount_eq_of_sinkSetoid N (sinkBottom_mem_class N w) x).trans ih_w.symm
  exact fun q ↦ hrec (dist (sinkBottomQ N q)) q rfl

/-- Path counts from `⟦v⟧` to leaf `x` in `stackId N ho` equal path counts from `v` to `leaf x`
in `N`. -/
theorem stackId_pathCount_mk {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) (v : V) (x : X) :
    pathCount (@PhylogeneticNetwork.acyclic X (Sink N)
        (by classical exact inferInstance) (stackId N ho))
      (Quotient.mk (sinkSetoid N) v) ((@PhylogeneticNetwork.leaf X (Sink N)
        (by classical exact inferInstance) (stackId N ho)) x) =
      pathCount N.acyclic v (N.leaf x) := by
  rw [stackId_pathCount_mk_q N ho x (Quotient.mk (sinkSetoid N) v), sinkBottomQ_mk]
  exact pathCount_eq_of_sinkSetoid N (sinkSetoid_symm N (sinkBottom_mem_class N v)) x

/-- Ancestral vectors in `stackId N ho` coincide on quotient classes `⟦v⟧` with those in `N`. -/
theorem stackId_ancestralVec_mk {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) (ho : N.IsOrchard) (v : N.NonLeaf) (x : X) :
    (@PhylogeneticNetwork.ancestralVec X (Sink N)
      (by classical exact inferInstance) (stackId N ho)) x
        ⟨Quotient.mk (sinkSetoid N) v.1, stackId_nonLeaf_mk N ho v⟩ =
      N.ancestralVec x v := by
  classical
  rw [PhylogeneticNetwork.ancestralVec_apply, N.ancestralVec_apply]
  exact stackId_pathCount_mk N ho v.1 x

private lemma exists_stackArc_of_sinkSetoid_ne {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : V} (h : (sinkSetoid N).r a b) (hne : a ≠ b) :
    ∃ u v : V, N.IsStackArc u v ∧ (sinkSetoid N).r a u := by
  rw [sinkSetoid_iff] at h
  induction h with
  | rel x y hxy => exact ⟨x, y, (stackArcRel_iff N).mp hxy, sinkSetoid_refl N x⟩
  | refl => exact absurd rfl hne
  | @symm x y hxy ih =>
    obtain ⟨u, v, huv, hyu⟩ := ih hne.symm
    exact ⟨u, v, huv, sinkSetoid_trans N (sinkSetoid_symm N ((sinkSetoid_iff N).mpr hxy)) hyu⟩
  | @trans x y z hxy hyz ih₁ ih₂ =>
    by_cases h1 : x = y
    · subst h1; exact ih₂ hne
    · exact ih₁ h1

private lemma exists_stackArc_with_ancestralVec_of_isStackArc {X : Type u} {V₁ : Type v₁}
    {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂}
    (ho : N.IsOrchard) (ho' : N'.IsOrchard)
    (hprof : SameAncestralProfile N N') {u v : V₁} (huv : N.IsStackArc u v) :
    ∃ u' v' : V₂, ∃ huv' : N'.IsStackArc u' v',
      ∀ x : X, N'.ancestralVec x ⟨u', ((N'.isStackArc_iff).mp huv').1.notMem_range_leaf⟩ =
        N.ancestralVec x ⟨u, ((N.isStackArc_iff).mp huv).1.notMem_range_leaf⟩ := by
  classical
  rw [sameAncestralProfile_iff] at hprof
  rcases hprof with ⟨π, hπ⟩
  have huv' := (N.isStackArc_iff).mp huv
  let uNL : N.NonLeaf := ⟨u, huv'.1.notMem_range_leaf⟩
  let vNL : N.NonLeaf := ⟨v, huv'.2.1.notMem_range_leaf⟩
  have hne_uv : uNL ≠ vNL := fun h ↦ N.acyclic.isLoopless.not_adj_self u (by
    have hv : u = v := congrArg Subtype.val h
    have hadj := huv'.2.2
    rwa [← hv] at hadj)
  have hcl_uv : N.AreClones uNL vNL :=
    clones1_of_sink_or_treeArc (Or.inl ⟨hne_uv, sinkSetoid_of_isStackArc N huv⟩)
  have hsink' : ∃ p' q' : N'.NonLeaf,
      p' ≠ q' ∧ (sinkSetoid N').r p'.1 q'.1 ∧
        ∀ x : X, N'.ancestralVec x p' = N.ancestralVec x uNL := by
    by_cases hmax : N.IsMaximalClonePair uNL vNL
    · have hrets := (maximal ho ho' hπ hmax).mp ⟨huv'.1, huv'.2.1⟩
      have hcl' : N'.AreClones (π uNL) (π vNL) :=
        (PhylogeneticNetwork.areClones_map_iff hπ uNL vNL).mpr hcl_uv
      rcases (clones1 ho' (π uNL) (π vNL)).mp hcl' with
          ⟨hne', hs'⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · exact ⟨π uNL, π vNL, hne', hs', hπ uNL⟩
      · exact False.elim (hrets.2.not_isTreeVertex ht')
      · exact False.elim (hrets.1.not_isTreeVertex ht')
    · rw [N.isMaximalClonePair_iff] at hmax
      push Not at hmax
      obtain ⟨wNL, hwu, hwv, huw, hvw⟩ := hmax hcl_uv
      have h12 : N'.AreClones (π uNL) (π vNL) :=
        (PhylogeneticNetwork.areClones_map_iff hπ uNL vNL).mpr hcl_uv
      have h13 : N'.AreClones (π uNL) (π wNL) :=
        (PhylogeneticNetwork.areClones_map_iff hπ uNL wNL).mpr huw
      have h23 : N'.AreClones (π vNL) (π wNL) :=
        (PhylogeneticNetwork.areClones_map_iff hπ vNL wNL).mpr hvw
      rcases (clones2 ho' h12 h13 h23).2 with h | h | h
      · exact ⟨π uNL, π vNL, h12.ne, h, hπ uNL⟩
      · exact ⟨π uNL, π wNL, h13.ne, h, hπ uNL⟩
      · exact ⟨π vNL, π wNL, h23.ne, h, fun x ↦ (hπ vNL x).trans (hcl_uv.ancestralVec_eq x).symm⟩
  rcases hsink' with ⟨p', q', hne', hs', hp'⟩
  obtain ⟨u', v', huv', hpu'⟩ := exists_stackArc_of_sinkSetoid_ne hs' (fun h ↦ hne' (Subtype.ext h))
  refine ⟨u', v', huv', fun x ↦ ?_⟩
  have hp_eq : N'.ancestralVec x ⟨u', ((N'.isStackArc_iff).mp huv').1.notMem_range_leaf⟩ =
      N'.ancestralVec x p' := by
    rw [N'.ancestralVec_apply, N'.ancestralVec_apply]
    exact (pathCount_eq_of_sinkSetoid N' hpu' x).symm
  exact hp_eq.trans (hp' x)

private lemma isStackFree_of_sameAncestralProfile {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂}
    (ho : N.IsOrchard) (ho' : N'.IsOrchard)
    (hprof : SameAncestralProfile N N') (hsf : N.IsStackFree) :
    N'.IsStackFree := by
  by_contra hnsf
  rw [PhylogeneticNetwork.isStackFree_iff] at hnsf
  push Not at hnsf
  rcases hnsf with ⟨u', v', huv'⟩
  obtain ⟨u, v, huv, _⟩ :=
    exists_stackArc_with_ancestralVec_of_isStackArc ho' ho (sameAncestralProfile_symm hprof) huv'
  exact (N.isStackFree_iff).mp hsf u v huv

private lemma lemo2_aux :
    ∀ n : ℕ, ∀ {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
      {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂},
      Fintype.card V₁ = n → ∀ (ho : N.IsOrchard) (ho' : N'.IsOrchard),
      SameAncestralProfile N N' →
      @SameAncestralProfile X (Sink N) (Sink N')
        (by classical exact inferInstance) (by classical exact inferInstance)
        (stackId N ho) (stackId N' ho') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X V₁ V₂ _ _ N N' hcard ho ho' hprof
    classical
    by_cases hsf : N.IsStackFree
    · have hsf' : N'.IsStackFree := isStackFree_of_sameAncestralProfile ho ho' hprof hsf
      have hiso1 : @Isomorphic X V₁ (Sink N) _ (by classical exact inferInstance)
          N (stackId N ho) := (isomorphic_iff N (stackId N ho)).mpr
        ⟨stackId_iso_of_isStackFree N hsf ho⟩
      have hiso2 : @Isomorphic X V₂ (Sink N') _ (by classical exact inferInstance)
          N' (stackId N' ho') := (isomorphic_iff N' (stackId N' ho')).mpr
        ⟨stackId_iso_of_isStackFree N' hsf' ho'⟩
      exact sameAncestralProfile_trans (sameAncestralProfile_symm
        (sameAncestralProfile_of_isomorphic hiso1))
        (sameAncestralProfile_trans hprof (sameAncestralProfile_of_isomorphic hiso2))
    · rw [PhylogeneticNetwork.isStackFree_iff] at hsf
      push Not at hsf
      rcases hsf with ⟨u, v, huv⟩
      obtain ⟨u', v', huv', hu'_vec⟩ :=
        exists_stackArc_with_ancestralVec_of_isStackArc ho ho' hprof huv
      let N₁ := contractStackArc N huv ho
      let N₁' := contractStackArc N' huv' ho'
      have ho₁ : N₁.IsOrchard := lemo1 N huv ho
      have ho₁' : N₁'.IsOrchard := lemo1 N' huv' ho'
      let uNL : N.NonLeaf := ⟨u, ((N.isStackArc_iff).mp huv).1.notMem_range_leaf⟩
      have hM₁ : @MatchesTuple X (ContractVerts N u v) N.NonLeaf
          (by classical exact inferInstance) N₁ (tupleIdentify (canonicalTuple N) uNL) :=
        tuple2_canonical huv ho
      have hM₂ : @MatchesTuple X (ContractVerts N' u' v') N.NonLeaf
          (by classical exact inferInstance) N₁' (tupleIdentify (canonicalTuple N) uNL) :=
        tuple2_repaired huv' ho' ((sameAncestralProfile_iff_matchesTuple N N').mp hprof) fun x ↦ by
          rw [canonicalTuple_apply, hu'_vec x]
      have hprof₁ : SameAncestralProfile N₁ N₁' := hM₁.sameAncestralProfile hM₂
      have hlt : @Fintype.card (ContractVerts N u v) (by classical exact inferInstance) < n :=
        hcard ▸ contractStackArc_card_lt N
      have hprof_id := ih _ hlt rfl ho₁ ho₁' hprof₁
      have hiso1 := stackId_contractStackArc_iso N huv ho
      have hiso2 := stackId_contractStackArc_iso N' huv' ho'
      exact sameAncestralProfile_trans (sameAncestralProfile_symm
        (sameAncestralProfile_of_isomorphic hiso1))
        (sameAncestralProfile_trans hprof_id (sameAncestralProfile_of_isomorphic hiso2))

/-- **`Lemma lemo2`** (`orchard2.tex:355-359`): if two orchard networks `N` and `N'` have the same
ancestral profile, then their stack identifications `stackId N ho` and `stackId N' ho'` also have
the same ancestral profile. -/
theorem lemo2 {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂}
    (ho : N.IsOrchard) (ho' : N'.IsOrchard) (hprof : SameAncestralProfile N N') :
    @SameAncestralProfile X (Sink N) (Sink N')
      (by classical exact inferInstance) (by classical exact inferInstance)
      (stackId N ho) (stackId N' ho') :=
  lemo2_aux (Fintype.card V₁) rfl ho ho' hprof

end StackIdAncestralProfileAndLemo2

section Lemo2InDegMatchedAndMain2

private lemma root_eq_of_sameAncestralProfile {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    (h1 : 1 < Fintype.card V₁) (h2 : 1 < Fintype.card V₂)
    {π : N₁.NonLeaf ≃ N₂.NonLeaf}
    (hπ : ∀ (v : N₁.NonLeaf) (x : X), N₂.ancestralVec x (π v) = N₁.ancestralVec x v)
    (v : N₁.NonLeaf) :
    (π v).1 = N₂.root ↔ v.1 = N₁.root := by
  let _ := N₁.finite_leaves
  let _ : Fintype X := Fintype.ofFinite X
  let r₁ : N₁.NonLeaf := ⟨N₁.root, N₁.root_notMem_range_leaf_of_one_lt_card h1⟩
  let r₂ : N₂.NonLeaf := ⟨N₂.root, N₂.root_notMem_range_leaf_of_one_lt_card h2⟩
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · by_contra hne
    have hlt := N₁.sum_ancestralVec_lt_root h1 hne
    have hsum1 : ∑ x : X, N₁.ancestralVec x v = ∑ x : X, N₂.ancestralVec x r₂ :=
      Finset.sum_congr rfl fun x _ ↦ (hπ v x).symm.trans (congrArg _ (Subtype.ext hr))
    have hsum2 : ∑ x : X, N₁.ancestralVec x r₁ = ∑ x : X, N₂.ancestralVec x (π r₁) :=
      Finset.sum_congr rfl fun x _ ↦ (hπ r₁ x).symm
    have hle : ∑ x : X, N₂.ancestralVec x (π r₁) ≤ ∑ x : X, N₂.ancestralVec x r₂ :=
      Finset.sum_le_sum fun x _ ↦ N₂.ancestralVec_le_root h2 (π r₁) x
    change _ < ∑ x : X, N₁.ancestralVec x r₁ at hlt
    omega
  · by_contra hne
    have hlt := N₂.sum_ancestralVec_lt_root h2 hne
    have hsum1 : ∑ x : X, N₂.ancestralVec x (π v) = ∑ x : X, N₁.ancestralVec x r₁ :=
      Finset.sum_congr rfl fun x _ ↦ (hπ v x).trans (congrArg _ (Subtype.ext hr))
    have hsum2 : ∑ x : X, N₂.ancestralVec x r₂ = ∑ x : X, N₁.ancestralVec x (π.symm r₂) :=
      Finset.sum_congr rfl fun x _ ↦ by
        have hx := hπ (π.symm r₂) x
        rwa [π.apply_symm_apply] at hx
    have hle : ∑ x : X, N₁.ancestralVec x (π.symm r₂) ≤ ∑ x : X, N₁.ancestralVec x r₁ :=
      Finset.sum_le_sum fun x _ ↦ N₁.ancestralVec_le_root h1 (π.symm r₂) x
    change _ < ∑ x : X, N₂.ancestralVec x r₂ at hlt
    omega

private lemma card_fiber_Q_of_isReticulation {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} (hbin : N.IsBinary) (ho : N.IsOrchard)
    {q : @PhylogeneticNetwork.NonLeaf X (Sink N) (by classical exact inferInstance) (stackId N ho)}
    (hq : @PhylogeneticNetwork.IsReticulation X (Sink N)
      (by classical exact inferInstance) (stackId N ho) q.1) :
    @Digraph.inDegree (Sink N) (by classical exact inferInstance)
        (@PhylogeneticNetwork.digraph X (Sink N)
          (by classical exact inferInstance) (stackId N ho)) q.1 =
      @Fintype.card {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = q.1}
        (by classical exact inferInstance) + 1 := by
  classical
  let r := sinkBottomQ N q.1
  have hmk : Quotient.mk (sinkSetoid N) r = q.1 := mk_sinkBottomQ_eq N q.1
  have hr : @PhylogeneticNetwork.IsReticulation X (Sink N)
      (by classical exact inferInstance) (stackId N ho) (Quotient.mk (sinkSetoid N) r) := by
    rwa [hmk]
  have hdeg := stackId_inDegree_of_isBinary N hbin ho hr
  rw [hmk] at hdeg
  let e : {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = q.1} ≃
      {w : V // (sinkSetoid N).r r w} :=
    { toFun := fun v ↦ ⟨v.1.1, Quotient.exact (hmk.trans v.2.symm)⟩
      invFun := fun w ↦
        ⟨⟨w.1, ((sinkSetoid_isReticulation_iff N w.2).mp
            ((stackId_isReticulation_iff N ho q.1).mp hq)).notMem_range_leaf⟩,
          (Quotient.sound (sinkSetoid_symm N w.2)).trans hmk⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hdeg, Fintype.card_congr e]

private lemma card_fiber_Q_of_not_isReticulation {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} (ho : N.IsOrchard)
    {q : @PhylogeneticNetwork.NonLeaf X (Sink N) (by classical exact inferInstance) (stackId N ho)}
    (hq : ¬ @PhylogeneticNetwork.IsReticulation X (Sink N)
      (by classical exact inferInstance) (stackId N ho) q.1) :
    @Fintype.card {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = q.1}
      (by classical exact inferInstance) = 1 := by
  classical
  let b := sinkBottomQ N q.1
  have hmk : Quotient.mk (sinkSetoid N) b = q.1 := mk_sinkBottomQ_eq N q.1
  have hnret : ¬ N.IsReticulation b := fun h ↦
    hq ((stackId_isReticulation_iff N ho q.1).mpr h)
  have hb_nl : b ∉ Set.range N.leaf := by
    rintro ⟨x, hx⟩
    apply q.2 ⟨x, ?_⟩
    rw [stackId_leaf, hx]
    exact hmk
  refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨b, hb_nl⟩, hmk⟩, fun v ↦ Subtype.ext (Subtype.ext ?_)⟩
  have hr : (sinkSetoid N).r b v.1.1 := Quotient.exact (hmk.trans v.2.symm)
  exact (sinkSetoid_eq_of_not_isReticulation N hnret hr).symm

private lemma singleton_isReticulation_iff_only_leaf {X W : Type*} [Fintype W]
    {I : PhylogeneticNetwork X W} (hsf : I.IsStackFree) {σ : X → ℕ}
    (q : {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ})
    (huniq : ∀ q' : {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ}, q' = q) :
    I.IsReticulation q.1.1 ↔ ∃ ℓ : X, σ ℓ = 1 ∧ ∀ x : X, x ≠ ℓ → σ x = 0 := by
  classical
  refine ⟨fun hret ↦ ?_, fun ⟨ℓ, hℓ1, hℓ0⟩ ↦ ?_⟩
  · let c := I.retChild q.1.1
    have hqc : I.digraph.Adj q.1.1 c := I.retChild_adj hret
    have hc_leaf : c ∈ Set.range I.leaf := by
      by_contra hnl
      have hc_nret : ¬ I.IsReticulation c := fun hrc ↦
        (I.isStackFree_iff).mp hsf q.1.1 c ((I.isStackArc_iff).mpr ⟨hret, hrc, hqc⟩)
      have hc_root : c ≠ I.root := fun h ↦ by
        have hpos : 0 < I.digraph.inDegree I.root := Digraph.inDegree_pos_iff.mpr ⟨q.1.1, h ▸ hqc⟩
        have hr := I.root_inDegree
        omega
      have hc_tr : I.IsTreeVertex c := by
        rcases I.internal_degree c hc_root hnl with ht | hrc
        · exact (I.isTreeVertex_iff).mpr ht
        · exact absurd ((I.isReticulation_iff).mpr hrc) hc_nret
      have hcl : I.AreClones q.1 ⟨c, hnl⟩ :=
        clones1_of_sink_or_treeArc (Or.inr (Or.inl ⟨hret, hc_tr, q.1.1, sinkSetoid_refl I _, hqc⟩))
      have hsig : (fun x ↦ I.ancestralVec x ⟨c, hnl⟩) = σ := by
        funext x; rw [← hcl.ancestralVec_eq x]; exact congrFun q.2 x
      have heq : c = q.1.1 :=
        congrArg (fun z : {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ} ↦ z.1.1)
          (huniq ⟨⟨c, hnl⟩, hsig⟩)
      exact hc_nret (heq ▸ hret)
    rcases hc_leaf with ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_, fun x hxℓ ↦ ?_⟩
    · rw [← congrFun q.2 ℓ, I.ancestralVec_apply]
      have hne : q.1.1 ≠ I.leaf ℓ := fun h ↦ q.1.2 ⟨ℓ, h.symm⟩
      rw [pathCount_rec I.acyclic hne]
      have hch : Finset.univ.filter (fun z : W ↦ I.digraph.Adj q.1.1 z) = {I.leaf ℓ} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hc_eq : I.retChild q.1.1 = c := rfl
        rw [I.adj_iff_eq_retChild hret, hc_eq, ← hℓ]
      rw [hch, Finset.sum_singleton, pathCount_self]
    · rw [← congrFun q.2 x, I.ancestralVec_apply]
      refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
      rcases ReflTransGen.cases_head hr with h1 | ⟨z, hqz, hzx⟩
      · exact hret.notMem_range_leaf ⟨x, h1.symm⟩
      · have hz_eq : z = I.leaf ℓ := ((I.adj_iff_eq_retChild hret).mp hqz).trans hℓ.symm
        rw [hz_eq] at hzx
        rcases ReflTransGen.cases_head hzx with h2 | ⟨w, hℓw, _⟩
        · exact hxℓ (I.leaf.injective h2).symm
        · exact Digraph.outDegree_eq_zero_iff.mp (I.leaf_outDegree ℓ) w hℓw
  · by_contra hnret
    have hout : I.digraph.outDegree q.1.1 = 2 := I.outDegree_eq_two_of_nonLeaf_not_ret q.1.2 hnret
    have h2 := two_le_ancestralVec_of_outDegree_two_only_leaf hout fun x hxℓ ↦ by
      rw [congrFun q.2 x]; exact hℓ0 x hxℓ
    have h1 : I.ancestralVec ℓ q.1 = 1 := by rw [congrFun q.2 ℓ]; exact hℓ1
    omega

private lemma card_fiber_le_two_of_isStackFree_isOrchard {X W : Type*} [Fintype W]
    {I : PhylogeneticNetwork X W} (hsf : I.IsStackFree) (ho : I.IsOrchard) (σ : X → ℕ)
    [Fintype {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ}] :
    Fintype.card {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ} ≤ 2 := by
  by_contra hgt
  have hlt : (Finset.univ : Finset {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ}).card >
      2 := by
    rw [Finset.card_univ]
    exact Nat.lt_of_not_ge hgt
  obtain ⟨q₁, _, q₂, _, q₃, _, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
  have hcl : ∀ a b : {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ},
      a ≠ b → I.AreClones a.1 b.1 := fun a b hab ↦
    (I.areClones_iff).mpr ⟨fun h ↦ hab (Subtype.ext h), fun x ↦ by
      rw [congrFun a.2 x, congrFun b.2 x]⟩
  exact (clones2 ho (hcl q₁ q₂ h12) (hcl q₁ q₃ h13) (hcl q₂ q₃ h23)).1 hsf

private lemma extract_pair_of_card_two {X W : Type*} [Fintype W]
    {J : PhylogeneticNetwork X W} (hsfJ : J.IsStackFree) (hoJ : J.IsOrchard) (σ : X → ℕ)
    [Fintype {q : J.NonLeaf // (fun x ↦ J.ancestralVec x q) = σ}]
    (hcJ : Fintype.card {q : J.NonLeaf // (fun x ↦ J.ancestralVec x q) = σ} = 2) :
    ∃ r t : {q : J.NonLeaf // (fun x ↦ J.ancestralVec x q) = σ},
      J.IsReticulation r.1.1 ∧ J.IsTreeVertex t.1.1 ∧ r ≠ t ∧
      ∀ a : {q : J.NonLeaf // (fun x ↦ J.ancestralVec x q) = σ}, a = r ∨ a = t := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_two] at hcJ
  rcases hcJ with ⟨q₁, q₂, hne, huni⟩
  have hpair : ∀ a : {q : J.NonLeaf // (fun x ↦ J.ancestralVec x q) = σ},
      a = q₁ ∨ a = q₂ := fun a ↦ by
    have ha : a ∈ (Finset.univ : Finset {q : J.NonLeaf // (fun x ↦ J.ancestralVec x q) = σ}) :=
      Finset.mem_univ a
    rw [huni, Finset.mem_insert, Finset.mem_singleton] at ha
    exact ha
  have hcl : J.AreClones q₁.1 q₂.1 := (J.areClones_iff).mpr
    ⟨fun h ↦ hne (Subtype.ext h), fun x ↦ by rw [congrFun q₁.2 x, congrFun q₂.2 x]⟩
  rcases (clones1 hoJ q₁.1 q₂.1).mp hcl with ⟨_, hsink⟩ | ⟨hr₁, ht₂, _⟩ | ⟨hr₂, ht₁, _⟩
  · exact absurd (Subtype.ext (Subtype.ext ((isStackFree_iff_sinkSetoid_eq J).mp hsfJ _ _ hsink)))
      hne
  · exact ⟨q₁, q₂, hr₁, ht₂, hne, hpair⟩
  · exact ⟨q₂, q₁, hr₂, ht₁, hne.symm, fun a ↦ (hpair a).symm⟩

/-- For binary orchard networks with `SameAncestralProfile`, `stackId` preserves in-degrees. -/
theorem lemo2_inDegMatched_of_isBinary {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂}
    [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂}
    (hbin : N.IsBinary) (hbin' : N'.IsBinary) (ho : N.IsOrchard) (ho' : N'.IsOrchard)
    (hprof : SameAncestralProfile N N') :
    @SameAncestralProfileInDeg X (Sink N) (Sink N')
      (by classical exact inferInstance) (by classical exact inferInstance)
      (stackId N ho) (stackId N' ho') := by
  classical
  let I := stackId N ho
  let I' := stackId N' ho'
  have hsf_I : I.IsStackFree := (stack1 N ho).1
  have ho_I : I.IsOrchard := (stack1 N ho).2
  have hsf_I' : I'.IsStackFree := (stack1 N' ho').1
  have ho_I' : I'.IsOrchard := (stack1 N' ho').2
  obtain ⟨πN, hπN⟩ := (sameAncestralProfile_iff N N').mp hprof
  obtain ⟨π₀, hπ₀⟩ := (sameAncestralProfile_iff I I').mp (lemo2 ho ho' hprof)
  let Q : N.NonLeaf → I.NonLeaf :=
    fun v ↦ ⟨Quotient.mk (sinkSetoid N) v.1, stackId_nonLeaf_mk N ho v⟩
  let Q' : N'.NonLeaf → I'.NonLeaf :=
    fun v' ↦ ⟨Quotient.mk (sinkSetoid N') v'.1, stackId_nonLeaf_mk N' ho' v'⟩
  have hQ_vec : ∀ v : N.NonLeaf, (fun x ↦ I.ancestralVec x (Q v)) = (fun x ↦ N.ancestralVec x v) :=
    fun v ↦ funext fun x ↦ stackId_ancestralVec_mk N ho v x
  have hQ'_vec : ∀ v' : N'.NonLeaf,
      (fun x ↦ I'.ancestralVec x (Q' v')) = (fun x ↦ N'.ancestralVec x v') :=
    fun v' ↦ funext fun x ↦ stackId_ancestralVec_mk N' ho' v' x
  have hcard_N : ∀ σ : X → ℕ,
      Fintype.card {v : N.NonLeaf // (fun x ↦ N.ancestralVec x v) = σ} =
        Fintype.card {v' : N'.NonLeaf // (fun x ↦ N'.ancestralVec x v') = σ} := fun σ ↦
    Fintype.card_congr
      { toFun := fun v ↦ ⟨πN v.1, funext fun x ↦ by rw [hπN v.1 x]; exact congrFun v.2 x⟩
        invFun := fun v' ↦ ⟨πN.symm v'.1, funext fun x ↦ by
          have h := hπN (πN.symm v'.1) x
          rw [πN.apply_symm_apply] at h
          rw [← h]; exact congrFun v'.2 x⟩
        left_inv := fun v ↦ Subtype.ext (πN.symm_apply_apply v.1)
        right_inv := fun v' ↦ Subtype.ext (πN.apply_symm_apply v'.1) }
  have hcard_I : ∀ σ : X → ℕ,
      Fintype.card {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ} =
        Fintype.card {q' : I'.NonLeaf // (fun x ↦ I'.ancestralVec x q') = σ} := fun σ ↦
    Fintype.card_congr
      { toFun := fun q ↦ ⟨π₀ q.1, funext fun x ↦ by rw [hπ₀ q.1 x]; exact congrFun q.2 x⟩
        invFun := fun q' ↦ ⟨π₀.symm q'.1, funext fun x ↦ by
          have h := hπ₀ (π₀.symm q'.1) x
          rw [π₀.apply_symm_apply] at h
          rw [← h]; exact congrFun q'.2 x⟩
        left_inv := fun q ↦ Subtype.ext (π₀.symm_apply_apply q.1)
        right_inv := fun q' ↦ Subtype.ext (π₀.apply_symm_apply q'.1) }
  have hsum_N : ∀ σ : X → ℕ,
      Fintype.card {v : N.NonLeaf // (fun x ↦ N.ancestralVec x v) = σ} =
        ∑ q : {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ},
          Fintype.card {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = q.1.1} := by
    intro σ
    let e : {v : N.NonLeaf // (fun x ↦ N.ancestralVec x v) = σ} ≃
        Σ q : {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ},
          {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = q.1.1} :=
      { toFun := fun v ↦ ⟨⟨Q v.1, (hQ_vec v.1).trans v.2⟩, ⟨v.1, rfl⟩⟩
        invFun := fun ⟨q, v⟩ ↦ ⟨v.1, by
          have hq : Q v.1 = q.1 := Subtype.ext v.2
          rw [← hQ_vec v.1, hq]; exact q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨q, hq⟩, ⟨v, hv⟩⟩ ↦ by
          have hqv : Q v = q := Subtype.ext hv
          subst hqv; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hsum_N' : ∀ σ : X → ℕ,
      Fintype.card {v' : N'.NonLeaf // (fun x ↦ N'.ancestralVec x v') = σ} =
        ∑ q' : {q' : I'.NonLeaf // (fun x ↦ I'.ancestralVec x q') = σ},
          Fintype.card {v' : N'.NonLeaf // Quotient.mk (sinkSetoid N') v'.1 = q'.1.1} := by
    intro σ
    let e : {v' : N'.NonLeaf // (fun x ↦ N'.ancestralVec x v') = σ} ≃
        Σ q' : {q' : I'.NonLeaf // (fun x ↦ I'.ancestralVec x q') = σ},
          {v' : N'.NonLeaf // Quotient.mk (sinkSetoid N') v'.1 = q'.1.1} :=
      { toFun := fun v' ↦ ⟨⟨Q' v'.1, (hQ'_vec v'.1).trans v'.2⟩, ⟨v'.1, rfl⟩⟩
        invFun := fun ⟨q', v'⟩ ↦ ⟨v'.1, by
          have hq : Q' v'.1 = q'.1 := Subtype.ext v'.2
          rw [← hQ'_vec v'.1, hq]; exact q'.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨q', hq'⟩, ⟨v', hv'⟩⟩ ↦ by
          have hqv : Q' v' = q' := Subtype.ext hv'
          subst hqv; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfiber : ∀ σ : X → ℕ,
      ∃ e : {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ} ≃
          {q' : I'.NonLeaf // (fun x ↦ I'.ancestralVec x q') = σ},
        ∀ q, I'.digraph.inDegree (e q).1.1 = I.digraph.inDegree q.1.1 := by
    intro σ
    let F := {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ}
    let F' := {q' : I'.NonLeaf // (fun x ↦ I'.ancestralVec x q') = σ}
    have hle : Fintype.card F ≤ 2 := card_fiber_le_two_of_isStackFree_isOrchard hsf_I ho_I σ
    have hce : Fintype.card F = Fintype.card F' := hcard_I σ
    by_cases hc0 : Fintype.card F = 0
    · have : IsEmpty F := Fintype.card_eq_zero_iff.mp hc0
      have : IsEmpty F' := Fintype.card_eq_zero_iff.mp (hce.symm.trans hc0)
      exact ⟨Equiv.equivOfIsEmpty F F', fun q ↦ isEmptyElim q⟩
    · by_cases hc1 : Fintype.card F = 1
      · obtain ⟨q, hq_uniq⟩ := Fintype.card_eq_one_iff.mp hc1
        obtain ⟨q', hq'_uniq⟩ := Fintype.card_eq_one_iff.mp (hce.symm.trans hc1)
        have hgt_I : 1 < Fintype.card (Sink N) := Fintype.one_lt_card_iff.mpr (by
          obtain ⟨x⟩ := N.nonempty_leaves
          refine ⟨q.1.1, I.leaf x, fun heq ↦ q.1.2 ⟨x, heq.symm⟩⟩)
        have hgt_I' : 1 < Fintype.card (Sink N') := Fintype.one_lt_card_iff.mpr (by
          obtain ⟨x⟩ := N'.nonempty_leaves
          refine ⟨q'.1.1, I'.leaf x, fun heq ↦ q'.1.2 ⟨x, heq.symm⟩⟩)
        have hroot_iff : q.1.1 = I.root ↔ q'.1.1 = I'.root := by
          have hpi_q : π₀ q.1 = q'.1 := Subtype.ext (congrArg (fun z : F' ↦ z.1.1)
            (hq'_uniq ⟨π₀ q.1, funext fun x ↦ by rw [hπ₀ q.1 x]; exact congrFun q.2 x⟩))
          rw [← hpi_q]
          exact (root_eq_of_sameAncestralProfile hgt_I hgt_I' hπ₀ q.1).symm
        have hret_iff : I.IsReticulation q.1.1 ↔ I'.IsReticulation q'.1.1 :=
          (singleton_isReticulation_iff_only_leaf hsf_I q hq_uniq).trans
            (singleton_isReticulation_iff_only_leaf hsf_I' q' hq'_uniq).symm
        have hdeg_eq : I'.digraph.inDegree q'.1.1 = I.digraph.inDegree q.1.1 := by
          by_cases hr : q.1.1 = I.root
          · have hr' := hroot_iff.mp hr
            rw [hr, hr', I.root_inDegree, I'.root_inDegree]
          · have hr' : q'.1.1 ≠ I'.root := fun h ↦ hr (hroot_iff.mpr h)
            by_cases hret : I.IsReticulation q.1.1
            · have hret' := hret_iff.mp hret
              have hcard_q := card_fiber_Q_of_isReticulation hbin ho hret
              have hcard_q' := card_fiber_Q_of_isReticulation hbin' ho' hret'
              have hsn := hsum_N σ
              have hsn' := hsum_N' σ
              rw [Fintype.sum_eq_single q (fun a ha ↦ absurd (hq_uniq a) ha)] at hsn
              rw [Fintype.sum_eq_single q' (fun a ha ↦ absurd (hq'_uniq a) ha)] at hsn'
              have hcn := hcard_N σ
              change I.digraph.inDegree q.1.1 = _ at hcard_q
              change I'.digraph.inDegree q'.1.1 = _ at hcard_q'
              omega
            · have hnret' : ¬ I'.IsReticulation q'.1.1 := fun h ↦ hret (hret_iff.mpr h)
              have hin1 : I.digraph.inDegree q.1.1 = 1 := by
                rcases I.internal_degree q.1.1 hr q.1.2 with ⟨h1, _⟩ | h2
                · exact h1
                · exact False.elim (hret ((I.isReticulation_iff).mpr h2))
              have hin2 : I'.digraph.inDegree q'.1.1 = 1 := by
                rcases I'.internal_degree q'.1.1 hr' q'.1.2 with ⟨h1, _⟩ | h2
                · exact h1
                · exact False.elim (hnret' ((I'.isReticulation_iff).mpr h2))
              rw [hin1, hin2]
        exact ⟨⟨fun _ ↦ q', fun _ ↦ q, fun a ↦ (hq_uniq a).symm,
          fun a' ↦ (hq'_uniq a').symm⟩, fun a ↦ by rw [hq_uniq a]; exact hdeg_eq⟩
      · have hc2 : Fintype.card F = 2 := by omega
        obtain ⟨rI, tI, hrI_ret, htI_tr, hrtI, hallI⟩ :=
          extract_pair_of_card_two hsf_I ho_I σ hc2
        obtain ⟨rI', tI', hrI'_ret, htI'_tr, hrtI', hallI'⟩ :=
          extract_pair_of_card_two hsf_I' ho_I' σ (hce.symm.trans hc2)
        have hrI_deg : I.digraph.inDegree rI.1.1 =
            Fintype.card {v : N.NonLeaf // (fun x ↦ N.ancestralVec x v) = σ} := by
          have h1 := card_fiber_Q_of_isReticulation hbin ho hrI_ret
          have h2 := card_fiber_Q_of_not_isReticulation ho
            (fun h ↦ h.not_isTreeVertex htI_tr)
          have hsn := hsum_N σ
          have huni : (Finset.univ : Finset F) = {rI, tI} := by
            ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            exact hallI a
          have hsum_pair : ∑ a : F,
              Fintype.card {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = a.1.1} =
              Fintype.card {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = rI.1.1} +
              Fintype.card {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = tI.1.1} := by
            rw [show (∑ a : F,
                Fintype.card {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = a.1.1}) =
                ∑ a ∈ (Finset.univ : Finset F),
                  Fintype.card {v : N.NonLeaf // Quotient.mk (sinkSetoid N) v.1 = a.1.1}
              from rfl, huni, Finset.sum_pair hrtI]
          change I.digraph.inDegree rI.1.1 = _ at h1
          rw [hsn, hsum_pair]
          omega
        have hrI'_deg : I'.digraph.inDegree rI'.1.1 =
            Fintype.card {v' : N'.NonLeaf // (fun x ↦ N'.ancestralVec x v') = σ} := by
          have h1 := card_fiber_Q_of_isReticulation hbin' ho' hrI'_ret
          have h2 := card_fiber_Q_of_not_isReticulation ho'
            (fun h ↦ h.not_isTreeVertex htI'_tr)
          have hsn' := hsum_N' σ
          have huni' : (Finset.univ : Finset F') = {rI', tI'} := by
            ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            exact hallI' a
          have hsum_pair : ∑ a : F',
              Fintype.card {v' : N'.NonLeaf // Quotient.mk (sinkSetoid N') v'.1 = a.1.1} =
              Fintype.card {v' : N'.NonLeaf // Quotient.mk (sinkSetoid N') v'.1 = rI'.1.1} +
              Fintype.card {v' : N'.NonLeaf // Quotient.mk (sinkSetoid N') v'.1 = tI'.1.1} := by
            rw [show (∑ a : F',
                Fintype.card {v' : N'.NonLeaf // Quotient.mk (sinkSetoid N') v'.1 = a.1.1}) =
                ∑ a ∈ (Finset.univ : Finset F'),
                  Fintype.card {v' : N'.NonLeaf // Quotient.mk (sinkSetoid N') v'.1 = a.1.1}
              from rfl, huni', Finset.sum_pair hrtI']
          change I'.digraph.inDegree rI'.1.1 = _ at h1
          rw [hsn', hsum_pair]
          omega
        have hdeg_r : I'.digraph.inDegree rI'.1.1 = I.digraph.inDegree rI.1.1 :=
          hrI'_deg.trans ((hcard_N σ).symm.trans hrI_deg.symm)
        have hdeg_t : I'.digraph.inDegree tI'.1.1 = I.digraph.inDegree tI.1.1 :=
          ((I'.isTreeVertex_iff).mp htI'_tr).1.trans ((I.isTreeVertex_iff).mp htI_tr).1.symm
        let toF : F → F' := fun q ↦ if I.IsReticulation q.1.1 then rI' else tI'
        let invF : F' → F := fun q' ↦ if I'.IsReticulation q'.1.1 then rI else tI
        have hnrI : ¬ I.IsReticulation tI.1.1 := fun h ↦ h.not_isTreeVertex htI_tr
        have hnrI' : ¬ I'.IsReticulation tI'.1.1 := fun h ↦ h.not_isTreeVertex htI'_tr
        refine ⟨⟨toF, invF, fun q ↦ ?_, fun q' ↦ ?_⟩, fun q ↦ ?_⟩
        · rcases hallI q with rfl | rfl
          · simp only [toF, invF, hrI_ret, hrI'_ret, ↓reduceIte]
          · simp only [toF, invF, hnrI, hnrI', ↓reduceIte]
        · rcases hallI' q' with rfl | rfl
          · simp only [toF, invF, hrI'_ret, hrI_ret, ↓reduceIte]
          · simp only [toF, invF, hnrI', hnrI, ↓reduceIte]
        · change I'.digraph.inDegree (toF q).1.1 = I.digraph.inDegree q.1.1
          rcases hallI q with rfl | rfl
          · simp only [toF, hrI_ret, ↓reduceIte, hdeg_r]
          · simp only [toF, hnrI, ↓reduceIte, hdeg_t]
  let fib₁ : I.NonLeaf ≃ Σ σ : X → ℕ, {q : I.NonLeaf // (fun x ↦ I.ancestralVec x q) = σ} :=
    { toFun := fun q ↦ ⟨fun x ↦ I.ancestralVec x q, q, rfl⟩
      invFun := fun ⟨_, q, _⟩ ↦ q
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, rfl⟩ ↦ rfl }
  let fib₂ : (Σ σ : X → ℕ, {q' : I'.NonLeaf // (fun x ↦ I'.ancestralVec x q') = σ}) ≃
      I'.NonLeaf :=
    { toFun := fun ⟨_, q', _⟩ ↦ q'
      invFun := fun q' ↦ ⟨fun x ↦ I'.ancestralVec x q', q', rfl⟩
      left_inv := fun ⟨_, _, rfl⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let π : I.NonLeaf ≃ I'.NonLeaf :=
    fib₁.trans ((Equiv.sigmaCongrRight fun σ ↦ (hfiber σ).choose).trans fib₂)
  rw [sameAncestralProfileInDeg_iff]
  refine ⟨π, fun q x ↦ ?_, fun q ↦ ?_⟩
  · have hq' := ((hfiber (fun y ↦ I.ancestralVec y q)).choose ⟨q, rfl⟩).2
    exact congrFun hq' x
  · exact (hfiber (fun y ↦ I.ancestralVec y q)).choose_spec ⟨q, rfl⟩

/-- In-degree-matched **`Theorem main2`** (`orchard2.tex:174-178`): two stack identifications
with the same in-degree-matched ancestral profile are isomorphic. -/
theorem main2_inDegMatched {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂}
    (ho : N.IsOrchard) (ho' : N'.IsOrchard)
    (hprof : @SameAncestralProfileInDeg X (Sink N) (Sink N')
      (by classical exact inferInstance) (by classical exact inferInstance)
      (stackId N ho) (stackId N' ho')) :
    @Isomorphic X (Sink N) (Sink N')
      (by classical exact inferInstance) (by classical exact inferInstance)
      (stackId N ho) (stackId N' ho') :=
  @main1_inDegMatched X (Sink N) (Sink N')
    (by classical exact inferInstance) (by classical exact inferInstance)
    (stackId N ho) (stackId N' ho') (stack1 N ho).1 (stack1 N ho).2 hprof

/-- Binary **`Theorem main2`** (`orchard2.tex:174-178`): if two binary orchard networks `N` and `N'`
have the same ancestral profile, then their stack identifications `stackId N ho` and
`stackId N' ho'` are isomorphic. -/
theorem main2_binary {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂}
    (hbin : N.IsBinary) (hbin' : N'.IsBinary) (ho : N.IsOrchard) (ho' : N'.IsOrchard)
    (hprof : SameAncestralProfile N N') :
    @Isomorphic X (Sink N) (Sink N')
      (by classical exact inferInstance) (by classical exact inferInstance)
      (stackId N ho) (stackId N' ho') :=
  main2_inDegMatched ho ho' (lemo2_inDegMatched_of_isBinary hbin hbin' ho ho' hprof)

/-- Corollary of `main2_binary` returning `Nonempty (NetworkIso (stackId N ho) (stackId N' ho'))`.
-/
theorem main2_binary_iso {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂}
    (hbin : N.IsBinary) (hbin' : N'.IsBinary) (ho : N.IsOrchard) (ho' : N'.IsOrchard)
    (hprof : SameAncestralProfile N N') :
    @Nonempty (@NetworkIso X (Sink N) (Sink N')
      (by classical exact inferInstance) (by classical exact inferInstance)
      (stackId N ho) (stackId N' ho')) :=
  (@isomorphic_iff X (Sink N) (Sink N')
    (by classical exact inferInstance) (by classical exact inferInstance)
    (stackId N ho) (stackId N' ho')).mp
    (main2_binary hbin hbin' ho ho' hprof)

end Lemo2InDegMatchedAndMain2

section Figures2And3

private def fig2Arcs : List (Fin 11 × Fin 11) :=
  [(0, 1), (0, 2), (1, 5), (1, 7), (2, 3), (2, 4), (3, 5), (3, 8), (4, 6), (4, 9), (5, 6), (6, 10)]

private def fig2Arcs' : List (Fin 11 × Fin 11) :=
  [(0, 1), (0, 2), (1, 5), (1, 7), (2, 3), (2, 4), (3, 6), (3, 8), (4, 5), (4, 9), (5, 6), (6, 10)]

private def fig2Digraph : Digraph (Fin 11) where
  Adj u v := (u, v) ∈ fig2Arcs

private def fig2Digraph' : Digraph (Fin 11) where
  Adj u v := (u, v) ∈ fig2Arcs'

private instance instDecidableRelFig2 : DecidableRel fig2Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ fig2Arcs))

private instance instDecidableRelFig2' : DecidableRel fig2Digraph'.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ fig2Arcs'))

private def fig2Leaf : Fin 4 ↪ Fin 11 where
  toFun i := ⟨i.1 + 7, by omega⟩
  inj' a b h := Fin.ext (by have h1 : a.1 + 7 = b.1 + 7 := congrArg Fin.val h; omega)

private lemma fig2_inDeg :
    ∀ v : Fin 11, fig2Digraph.inDegree v =
      if v = 0 then 0 else if v = 5 ∨ v = 6 then 2 else 1 := by
  simp_rw [Digraph.inDegree_eq_card_filter]
  decide

private lemma fig2_outDeg :
    ∀ v : Fin 11, fig2Digraph.outDegree v =
      if 7 ≤ v.1 then 0 else if v = 5 ∨ v = 6 then 1 else 2 := by
  simp_rw [Digraph.outDegree_eq_card_filter]
  decide

private lemma fig2'_inDeg :
    ∀ v : Fin 11, fig2Digraph'.inDegree v =
      if v = 0 then 0 else if v = 5 ∨ v = 6 then 2 else 1 := by
  simp_rw [Digraph.inDegree_eq_card_filter]
  decide

private lemma fig2'_outDeg :
    ∀ v : Fin 11, fig2Digraph'.outDegree v =
      if 7 ≤ v.1 then 0 else if v = 5 ∨ v = 6 then 1 else 2 := by
  simp_rw [Digraph.outDegree_eq_card_filter]
  decide

private lemma fig2Leaf_val (x : Fin 4) : (fig2Leaf x).1 = x.1 + 7 := rfl

private lemma fig2_mem_range_leaf_iff (v : Fin 11) : v ∈ Set.range fig2Leaf ↔ 7 ≤ v.1 := by
  refine ⟨?_, fun h ↦ ⟨⟨v.1 - 7, by omega⟩, Fin.ext (by simp only [fig2Leaf_val]; omega)⟩⟩
  rintro ⟨x, rfl⟩
  rw [fig2Leaf_val]
  omega

private lemma fig2Arcs_lt : ∀ u v : Fin 11, (u, v) ∈ fig2Arcs → u < v :=
  fun u v h ↦ of_decide_eq_true
    (List.all_eq_true.mp (rfl : fig2Arcs.all (fun p ↦ decide (p.1 < p.2)) = true) (u, v) h)

private lemma fig2Arcs'_lt : ∀ u v : Fin 11, (u, v) ∈ fig2Arcs' → u < v :=
  fun u v h ↦ of_decide_eq_true
    (List.all_eq_true.mp (rfl : fig2Arcs'.all (fun p ↦ decide (p.1 < p.2)) = true) (u, v) h)

/-- First 11-vertex binary orchard network `N` from Figure 2 (`orchard2.tex:115-128`,
`sameprofile.pdf`) on `Fin 4` leaves. -/
def fig2Net : PhylogeneticNetwork (Fin 4) (Fin 11) where
  digraph := fig2Digraph
  leaf := fig2Leaf
  root := 0
  nonempty_leaves := ⟨0⟩
  acyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fig2Arcs_lt⟩
  root_inDegree := by rw [fig2_inDeg]; rfl
  root_outDegree := Or.inr ⟨by rw [fig2_outDeg]; rfl, by rw [fig2_mem_range_leaf_iff]; omega⟩
  leaf_inDegree x := by
    have h1 : Fintype.card (Fin 11) ≠ 1 := by decide
    have hx : (fig2Leaf x).1 = x.1 + 7 := rfl
    rw [fig2_inDeg,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by have := congrArg Fin.val h; omega)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by
        rcases h with h | h <;> have := congrArg Fin.val h <;> omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  leaf_outDegree x := by
    have hx : (fig2Leaf x).1 = x.1 + 7 := rfl
    rw [fig2_outDeg, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
  internal_degree v hvr hvl := by
    rw [fig2_mem_range_leaf_iff] at hvl
    rw [fig2_inDeg, fig2_outDeg,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvr),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvl)]
    split_ifs <;> [exact Or.inr ⟨le_rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩]

/-- Second 11-vertex binary orchard network `N'` from Figure 2 (`orchard2.tex:115-128`,
`sameprofile.pdf`) on `Fin 4` leaves. -/
def fig2Net' : PhylogeneticNetwork (Fin 4) (Fin 11) where
  digraph := fig2Digraph'
  leaf := fig2Leaf
  root := 0
  nonempty_leaves := ⟨0⟩
  acyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fig2Arcs'_lt⟩
  root_inDegree := by rw [fig2'_inDeg]; rfl
  root_outDegree := Or.inr ⟨by rw [fig2'_outDeg]; rfl, by rw [fig2_mem_range_leaf_iff]; omega⟩
  leaf_inDegree x := by
    have h1 : Fintype.card (Fin 11) ≠ 1 := by decide
    have hx : (fig2Leaf x).1 = x.1 + 7 := rfl
    rw [fig2'_inDeg,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by have := congrArg Fin.val h; omega)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by
        rcases h with h | h <;> have := congrArg Fin.val h <;> omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  leaf_outDegree x := by
    have hx : (fig2Leaf x).1 = x.1 + 7 := rfl
    rw [fig2'_outDeg, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
  internal_degree v hvr hvl := by
    rw [fig2_mem_range_leaf_iff] at hvl
    rw [fig2'_inDeg, fig2'_outDeg,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvr),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvl)]
    split_ifs <;> [exact Or.inr ⟨le_rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩]

theorem fig2Net_isBinary : fig2Net.IsBinary := by
  rw [PhylogeneticNetwork.isBinary_iff]
  intro v
  change fig2Digraph.inDegree v ≤ 2
  rw [fig2_inDeg]
  split_ifs <;> omega

theorem fig2Net'_isBinary : fig2Net'.IsBinary := by
  rw [PhylogeneticNetwork.isBinary_iff]
  intro v
  change fig2Digraph'.inDegree v ≤ 2
  rw [fig2'_inDeg]
  split_ifs <;> omega

theorem fig2Net_not_isStackFree : ¬ fig2Net.IsStackFree := by
  rw [PhylogeneticNetwork.isStackFree_iff]
  push Not
  refine ⟨5, 6, (fig2Net.isStackArc_iff).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [fig2Net.isReticulation_iff]
    change 2 ≤ fig2Digraph.inDegree 5 ∧ fig2Digraph.outDegree 5 = 1
    rw [fig2_inDeg, fig2_outDeg]
    decide
  · rw [fig2Net.isReticulation_iff]
    change 2 ≤ fig2Digraph.inDegree 6 ∧ fig2Digraph.outDegree 6 = 1
    rw [fig2_inDeg, fig2_outDeg]
    decide
  · exact (by decide : ((5, 6) : Fin 11 × Fin 11) ∈ fig2Arcs)

theorem fig2Net'_not_isStackFree : ¬ fig2Net'.IsStackFree := by
  rw [PhylogeneticNetwork.isStackFree_iff]
  push Not
  refine ⟨5, 6, (fig2Net'.isStackArc_iff).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [fig2Net'.isReticulation_iff]
    change 2 ≤ fig2Digraph'.inDegree 5 ∧ fig2Digraph'.outDegree 5 = 1
    rw [fig2'_inDeg, fig2'_outDeg]
    decide
  · rw [fig2Net'.isReticulation_iff]
    change 2 ≤ fig2Digraph'.inDegree 6 ∧ fig2Digraph'.outDegree 6 = 1
    rw [fig2'_inDeg, fig2'_outDeg]
    decide
  · exact (by decide : ((5, 6) : Fin 11 × Fin 11) ∈ fig2Arcs')

theorem fig2Net_not_isomorphic : ¬ Isomorphic fig2Net fig2Net' := by
  rw [isomorphic_iff]
  rintro ⟨φ⟩
  have h1 : (fig2Net.leaf 1) = 8 := rfl
  have h3 : (fig2Net.leaf 3) = 10 := rfl
  have h1' : (fig2Net'.leaf 1) = 8 := rfl
  have h3' : (fig2Net'.leaf 3) = 10 := rfl
  have hphi8 : φ.toIso 8 = 8 := by
    simpa only [h1, h1', Equiv.refl_apply] using φ.leaf_eq 1
  have hphi10 : φ.toIso 10 = 10 := by
    simpa only [h3, h3', Equiv.refl_apply] using φ.leaf_eq 3
  have hadj38 : fig2Net'.digraph.Adj (φ.toIso 3) 8 := by
    rw [← hphi8]
    exact φ.toIso.map_rel_iff.mpr (by decide : ((3, 8) : Fin 11 × Fin 11) ∈ fig2Arcs)
  have hadj610 : fig2Net'.digraph.Adj (φ.toIso 6) 10 := by
    rw [← hphi10]
    exact φ.toIso.map_rel_iff.mpr (by decide : ((6, 10) : Fin 11 × Fin 11) ∈ fig2Arcs)
  have h3_eq : φ.toIso 3 = 3 :=
    (by decide : ∀ u : Fin 11, (u, 8) ∈ fig2Arcs' → u = 3) (φ.toIso 3) hadj38
  have h6_eq : φ.toIso 6 = 6 :=
    (by decide : ∀ u : Fin 11, (u, 10) ∈ fig2Arcs' → u = 6) (φ.toIso 6) hadj610
  have hadj36' : fig2Net'.digraph.Adj (φ.toIso 3) (φ.toIso 6) := by
    rw [h3_eq, h6_eq]
    exact (by decide : ((3, 6) : Fin 11 × Fin 11) ∈ fig2Arcs')
  have hadj36 : fig2Net.digraph.Adj 3 6 := φ.toIso.map_rel_iff.mp hadj36'
  exact (by decide : ¬ ((3, 6) : Fin 11 × Fin 11) ∈ fig2Arcs) hadj36

private def countRec (adj : Fin 11 → Fin 11 → Bool) (w : Fin 11) : ℕ → Fin 11 → ℕ
  | 0, u => if u = w then 1 else 0
  | k + 1, u => if u = w then 1 else ∑ z : Fin 11, if adj u z then countRec adj w k z else 0

private lemma pathCount_eq_countRec {D : Digraph (Fin 11)} (ha : D.IsAcyclic)
    (adj : Fin 11 → Fin 11 → Bool) (hadj : ∀ u v : Fin 11, D.Adj u v ↔ adj u v = true)
    (hlt : ∀ u v : Fin 11, D.Adj u v → u < v) (w : Fin 11) :
    ∀ k : ℕ, ∀ u : Fin 11, 10 - u.1 ≤ k →
      pathCount ha u w = countRec adj w k u := by
  intro k
  induction k with
  | zero =>
    intro u hk
    have hu10 : u.1 = 10 := by omega
    by_cases huw : u = w
    · subst huw; simp [countRec, pathCount_self]
    · have hno : ∀ z : Fin 11, ¬ D.Adj u z := fun z h ↦ by
        have := hlt u z h
        omega
      rw [pathCount_rec ha huw, Finset.sum_filter]
      simp [countRec, huw, hno]
  | succ k ih =>
    intro u hk
    by_cases huw : u = w
    · subst huw; simp [countRec, pathCount_self]
    · simp only [countRec, huw, ↓reduceIte]
      rw [pathCount_rec ha huw, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases huz : D.Adj u z
      · have hzu := hlt u z huz
        have hz_le : 10 - z.1 ≤ k := by omega
        simp [(hadj u z).mp huz, huz, ih z hz_le]
      · have hfalse : adj u z = false := Bool.eq_false_iff.mpr fun h ↦ huz ((hadj u z).mpr h)
        simp [hfalse, huz]

theorem fig2Net_sameAncestralProfile : SameAncestralProfile fig2Net fig2Net' := by
  rw [sameAncestralProfile_iff]
  let π : fig2Net.NonLeaf ≃ fig2Net'.NonLeaf :=
    { toFun := fun v ↦ ⟨v.1, v.2⟩
      invFun := fun v ↦ ⟨v.1, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨π, fun v x ↦ ?_⟩
  rw [fig2Net'.ancestralVec_apply, fig2Net.ancestralVec_apply]
  change pathCount fig2Net'.acyclic v.1 (fig2Net'.leaf x) =
    pathCount fig2Net.acyclic v.1 (fig2Net.leaf x)
  have h1 := pathCount_eq_countRec fig2Net.acyclic (fun a b ↦ decide ((a, b) ∈ fig2Arcs))
    (fun u v ↦ (decide_eq_true_iff (p := (u, v) ∈ fig2Arcs)).symm)
    fig2Arcs_lt (fig2Net.leaf x) 10 v.1 (by omega)
  have h2 := pathCount_eq_countRec fig2Net'.acyclic (fun a b ↦ decide ((a, b) ∈ fig2Arcs'))
    (fun u v ↦ (decide_eq_true_iff (p := (u, v) ∈ fig2Arcs')).symm)
    fig2Arcs'_lt (fig2Net'.leaf x) 10 v.1 (by omega)
  rw [h1, h2]
  exact (by decide : ∀ (u : Fin 11) (y : Fin 4),
    countRec (fun a b ↦ decide ((a, b) ∈ fig2Arcs')) (fig2Leaf y) 10 u =
    countRec (fun a b ↦ decide ((a, b) ∈ fig2Arcs)) (fig2Leaf y) 10 u) v.1 x

private lemma fig2_leafParent_val (x : Fin 4) :
    fig2Net.leafParent x =
      if x = 0 then 1 else if x = 1 then 3 else if x = 2 then 4 else 6 := by
  have hcard : 1 < Fintype.card (Fin 11) := by decide
  refine ((fig2Net.adj_leaf_iff hcard).mp ?_).symm
  fin_cases x
  · exact (by decide : ((1, 7) : Fin 11 × Fin 11) ∈ fig2Arcs)
  · exact (by decide : ((3, 8) : Fin 11 × Fin 11) ∈ fig2Arcs)
  · exact (by decide : ((4, 9) : Fin 11 × Fin 11) ∈ fig2Arcs)
  · exact (by decide : ((6, 10) : Fin 11 × Fin 11) ∈ fig2Arcs)

section Fig2StepWrappers

variable {X V : Type*} {inst : Fintype V}

private noncomputable def fLP (N : @PhylogeneticNetwork X V inst) (x : X) : V :=
  @PhylogeneticNetwork.leafParent X V inst N x
private noncomputable def fInDeg (N : @PhylogeneticNetwork X V inst) (v : V) : ℕ :=
  @Digraph.inDegree V inst (@PhylogeneticNetwork.digraph X V inst N) v
private noncomputable def fCard (_N : @PhylogeneticNetwork X V inst) : ℕ := @Fintype.card V inst
private abbrev fIsRet (N : @PhylogeneticNetwork X V inst) (v : V) : Prop :=
  @PhylogeneticNetwork.IsReticulation X V inst N v
private abbrev fAdj (N : @PhylogeneticNetwork X V inst) (u v : V) : Prop :=
  (@PhylogeneticNetwork.digraph X V inst N).Adj u v
private abbrev fLeaf (N : @PhylogeneticNetwork X V inst) (x : X) : V :=
  @PhylogeneticNetwork.leaf X V inst N x
private abbrev fRoot (N : @PhylogeneticNetwork X V inst) : V :=
  @PhylogeneticNetwork.root X V inst N
private abbrev fIsCherry (N : @PhylogeneticNetwork X V inst) (a b : X) : Prop :=
  @PhylogeneticNetwork.IsCherry X V inst N a b
private abbrev fIsRetCherry (N : @PhylogeneticNetwork X V inst) (a b : X) : Prop :=
  @PhylogeneticNetwork.IsReticulatedCherry X V inst N a b
private abbrev fCutV (N : @PhylogeneticNetwork X V inst) (a b : X) : Type _ :=
  @CutCherryVerts X V inst N a b
private noncomputable def fCut (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) :
    @PhylogeneticNetwork X (CutCherryVerts N a b) (by classical exact inferInstance) :=
  @cutReticulatedCherry X V inst N a b hr
private noncomputable def fRed (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hc : fIsCherry N a b) :
    @PhylogeneticNetwork (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) :=
  @reduceCherry X V inst N a b hc
private lemma fIsCherry_iff (N : @PhylogeneticNetwork X V inst) {a b : X} :
    fIsCherry N a b ↔ a ≠ b ∧ 1 < fCard N ∧ fLP N a = fLP N b :=
  @PhylogeneticNetwork.isCherry_iff X V inst N a b
private lemma fIsRetCherry_iff (N : @PhylogeneticNetwork X V inst) {a b : X} :
    fIsRetCherry N a b ↔ a ≠ b ∧ 1 < fCard N ∧
      fIsRet N (fLP N b) ∧ fAdj N (fLP N a) (fLP N b) :=
  @PhylogeneticNetwork.isReticulatedCherry_iff X V inst N a b
private lemma fCard_cut_gt_one (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) : 1 < fCard (fCut N hr) :=
  @cutReticulatedCherry_card_gt_one X V inst N a b hr
private lemma fCard_cut_typeI (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) (hin2 : fInDeg N (fLP N b) = 2) :
    fCard (fCut N hr) + 2 = fCard N :=
  @cutReticulatedCherry_card_typeI X V inst N a b hr hin2
private lemma fCard_red_add_two (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hc : fIsCherry N a b) : fCard (fRed N hc) + 2 = fCard N :=
  @reduceCherry_card_add_two X V inst N a b hc
private lemma fLP_cut_ne (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) {x : X} (hxa : x ≠ a)
    (hxb : fInDeg N (fLP N b) = 2 → x ≠ b) : (fLP (fCut N hr) x).1 = fLP N x :=
  @cutReticulatedCherry_leafParent_ne_val X V inst N a b hr x hxa hxb
private lemma fLP_cut_a (N : @PhylogeneticNetwork X V inst) {a b : X} (hr : fIsRetCherry N a b) :
    (fLP (fCut N hr) a).1 = @PhylogeneticNetwork.parent X V inst N (fLP N a) :=
  @cutReticulatedCherry_leafParent_a_val X V inst N a b hr
private lemma fLP_cut_b_typeI (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) (hin2 : fInDeg N (fLP N b) = 2) :
    (fLP (fCut N hr) b).1 = @cutCherryOtherParent X V inst N a b hr hin2 :=
  @cutReticulatedCherry_leafParent_b_typeI_val X V inst N a b hr hin2
private lemma fLP_red_ne (N : @PhylogeneticNetwork X V inst) {a b : X} (hc : fIsCherry N a b)
    {x : EraseLeaf X b} (hxa : x.1 ≠ a) (hc1 : 1 < fCard (fRed N hc)) :
    (fLP (fRed N hc) x).1 = fLP N x.1 :=
  @reduceCherry_leafParent_ne_val X V inst N a b hc x hxa hc1
private lemma fLP_red_a (N : @PhylogeneticNetwork X V inst) {a b : X} (hc : fIsCherry N a b)
    (hnr : fLP N a ≠ fRoot N) (hc1 : 1 < fCard (fRed N hc)) :
    (fLP (fRed N hc) ⟨a, (@PhylogeneticNetwork.isCherry_iff X V inst N a b).mp hc |>.1⟩).1 =
      @PhylogeneticNetwork.parent X V inst N (fLP N a) :=
  @reduceCherry_leafParent_a_val X V inst N a b hc hnr hc1
private lemma fInDeg_cut_ne (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) (v : CutCherryVerts N a b) (hv : v.1 ≠ fLP N b)
    (hnl : v.1 ∉ Set.range (fLeaf N)) : fInDeg (fCut N hr) v = fInDeg N v.1 :=
  @cutReticulatedCherry_inDegree_eq_of_ne X V inst N a b hr v hv hnl
private lemma fInDeg_red_nl (N : @PhylogeneticNetwork X V inst) {a b : X} (hc : fIsCherry N a b)
    (v : ReduceCherryVerts N b) (hnl : v.1 ∉ Set.range (fLeaf N)) :
    fInDeg (fRed N hc) v = fInDeg N v.1 :=
  @reduceCherry_inDegree_eq_of_notMem_range_leaf X V inst N a b hc v hnl
private lemma fIsRet_cut_iff (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) (v : CutCherryVerts N a b) :
    fIsRet (fCut N hr) v ↔ fIsRet N v.1 :=
  @cutReticulatedCherry_isReticulation_iff X V inst N a b hr v
private lemma fAdj_cut_iff (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) (u v : CutCherryVerts N a b) :
    fAdj (fCut N hr) u v ↔ fAdj N u.1 v.1 ∨
      (u.1 = @PhylogeneticNetwork.parent X V inst N (fLP N a) ∧ v.1 = fLeaf N a) ∨
      (∃ hin2 : fInDeg N (fLP N b) = 2,
        u.1 = @cutCherryOtherParent X V inst N a b hr hin2 ∧ v.1 = fLeaf N b) :=
  @cutReticulatedCherry_adj_iff X V inst N a b hr u v
private lemma fAdj_red_iff (N : @PhylogeneticNetwork X V inst) {a b : X} (hc : fIsCherry N a b)
    (u v : ReduceCherryVerts N b) :
    fAdj (fRed N hc) u v ↔ fAdj N u.1 v.1 ∨
      (fLP N a ≠ fRoot N ∧
        u.1 = @PhylogeneticNetwork.parent X V inst N (fLP N a) ∧ v.1 = fLeaf N a) :=
  @reduceCherry_adj_iff X V inst N a b hc u v
private lemma fLeaf_cut_val (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) (x : X) : (fLeaf (fCut N hr) x).1 = fLeaf N x :=
  @cutReticulatedCherry_leaf_val X V inst N a b hr x
private lemma fRoot_cut_val (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) : (fRoot (fCut N hr)).1 = fRoot N :=
  @cutReticulatedCherry_root_val X V inst N a b hr
private lemma fRoot_red_val_ne (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hc : fIsCherry N a b) (hnr : fLP N a ≠ fRoot N) : (fRoot (fRed N hc)).1 = fRoot N :=
  @reduceCherry_root_val_of_ne X V inst N a b hc hnr
private lemma fEq_parent (N : @PhylogeneticNetwork X V inst) {u v : V}
    (hin : fInDeg N v = 1) (huv : fAdj N u v) :
    u = @PhylogeneticNetwork.parent X V inst N v :=
  @PhylogeneticNetwork.eq_parent_of_adj X V inst N u v hin huv
private lemma fEq_otherParent (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : fIsRetCherry N a b) (hin2 : fInDeg N (fLP N b) = 2) {q : V}
    (hqa : q ≠ fLP N a) (hqb : fAdj N q (fLP N b)) :
    q = @cutCherryOtherParent X V inst N a b hr hin2 :=
  @eq_cutCherryOtherParent X V inst N a b hr hin2 q hqa hqb
private lemma fIsOrchard_cut {X : Type u} {V : Type v} {inst : Fintype V}
    {N : @PhylogeneticNetwork X V inst} {a b : X} (hr : fIsRetCherry N a b)
    (ho : @PhylogeneticNetwork.IsOrchard X (@CutCherryVerts X V inst N a b)
      (by classical exact inferInstance) (fCut N hr)) :
    @PhylogeneticNetwork.IsOrchard X V inst N :=
  @isOrchard_of_cut_step X V inst N a b hr ho
private lemma fIsOrchard_red {X : Type u} {V : Type v} {inst : Fintype V}
    {N : @PhylogeneticNetwork X V inst} {a b : X} (hc : fIsCherry N a b)
    (ho : @PhylogeneticNetwork.IsOrchard (EraseLeaf X b) (@ReduceCherryVerts X V inst N b)
      (by classical exact inferInstance) (fRed N hc)) :
    @PhylogeneticNetwork.IsOrchard X V inst N :=
  @isOrchard_of_cherry_step X V inst N a b hc ho
private lemma fIsOrchard_one {X : Type u} {V : Type v} {inst : Fintype V}
    (N : @PhylogeneticNetwork X V inst) (h1 : fCard N = 1) :
    @PhylogeneticNetwork.IsOrchard X V inst N :=
  @isOrchard_of_card_eq_one X V inst N h1

end Fig2StepWrappers

/-- `fig2Net` is an orchard network (reduced via Type-I cuts `(2, 3)` then `(0, 3)`, and
cherries `(1, 3)`, `(1, 2)`, `(0, 1)`). -/
theorem fig2Net_isOrchard : fig2Net.IsOrchard := by
  have hr0 : fIsRetCherry fig2Net 2 3 := (fIsRetCherry_iff fig2Net).mpr
    ⟨by decide, by decide,
     (fig2Net.isReticulation_iff).mpr (by
       change 2 ≤ fig2Digraph.inDegree (fig2Net.leafParent 3) ∧
         fig2Digraph.outDegree (fig2Net.leafParent 3) = 1
       rw [fig2_leafParent_val 3, fig2_inDeg, fig2_outDeg]; decide),
     by change (fig2Net.leafParent 2, fig2Net.leafParent 3) ∈ fig2Arcs
        rw [fig2_leafParent_val 2, fig2_leafParent_val 3]
        exact (by decide : ((4, 6) : Fin 11 × Fin 11) ∈ fig2Arcs)⟩
  have hin0 : fInDeg fig2Net (fLP fig2Net 3) = 2 := by
    change fig2Digraph.inDegree (fig2Net.leafParent 3) = 2
    rw [fig2_leafParent_val 3, fig2_inDeg]; decide
  have mk1 : ∀ k : Fin 11, k ≠ 4 → k ≠ 6 →
      k ≠ fLP fig2Net 2 ∧ (fInDeg fig2Net (fLP fig2Net 3) = 2 → k ≠ fLP fig2Net 3) :=
    fun k hk4 hk6 ↦
      ⟨fun h ↦ hk4 (h.trans (fig2_leafParent_val 2)),
       fun _ h ↦ hk6 (h.trans (fig2_leafParent_val 3))⟩
  have hnl0 : ∀ k : Fin 11, k.1 < 7 → k ∉ Set.range (fLeaf fig2Net) := fun k hk ↦ by
    change k ∉ Set.range fig2Leaf; rw [fig2_mem_range_leaf_iff]; omega
  let N1 := fCut fig2Net hr0
  have h1_c1 : 1 < fCard N1 := fCard_cut_gt_one fig2Net hr0
  have h1_lp0 : (fLP N1 0).1 = 1 :=
    (fLP_cut_ne fig2Net hr0 (by decide) (fun _ ↦ by decide)).trans (fig2_leafParent_val 0)
  have h1_lp1 : (fLP N1 1).1 = 3 :=
    (fLP_cut_ne fig2Net hr0 (by decide) (fun _ ↦ by decide)).trans (fig2_leafParent_val 1)
  have h1_lp2 : (fLP N1 2).1 = 2 := by
    rw [fLP_cut_a fig2Net hr0]
    have h4in : fInDeg fig2Net 4 = 1 := by
      change fig2Digraph.inDegree 4 = 1; rw [fig2_inDeg]; decide
    change fig2Net.parent (fig2Net.leafParent 2) = 2
    rw [fig2_leafParent_val 2]
    exact (fEq_parent fig2Net h4in (by decide : ((2, 4) : Fin 11 × Fin 11) ∈ fig2Arcs)).symm
  have h1_op : cutCherryOtherParent fig2Net hr0 hin0 = 5 :=
    (fEq_otherParent fig2Net hr0 hin0
      (by change (5 : Fin 11) ≠ fig2Net.leafParent 2; rw [fig2_leafParent_val 2]; decide)
      (by change (5, fig2Net.leafParent 3) ∈ fig2Arcs
          rw [fig2_leafParent_val 3]
          exact (by decide : ((5, 6) : Fin 11 × Fin 11) ∈ fig2Arcs))).symm
  have h1_lp3 : (fLP N1 3).1 = 5 := (fLP_cut_b_typeI fig2Net hr0 hin0).trans h1_op
  have hr1 : fIsRetCherry N1 0 3 := (fIsRetCherry_iff N1).mpr
    ⟨by decide, h1_c1,
     (fIsRet_cut_iff fig2Net hr0 (fLP N1 3)).mpr (by
       change fig2Net.IsReticulation (fLP N1 3).1
       rw [h1_lp3, fig2Net.isReticulation_iff]
       change 2 ≤ fig2Digraph.inDegree 5 ∧ fig2Digraph.outDegree 5 = 1
       rw [fig2_inDeg, fig2_outDeg]; decide),
     (fAdj_cut_iff fig2Net hr0 (fLP N1 0) (fLP N1 3)).mpr (Or.inl (by
       change ((fLP N1 0).1, (fLP N1 3).1) ∈ fig2Arcs
       rw [h1_lp0, h1_lp3]; exact (by decide : ((1, 5) : Fin 11 × Fin 11) ∈ fig2Arcs)))⟩
  have hin1 : fInDeg N1 (fLP N1 3) = 2 := by
    have heq := fInDeg_cut_ne fig2Net hr0 (fLP N1 3)
      (by rw [h1_lp3]; exact (mk1 5 (by decide) (by decide)).2 hin0)
      (by rw [h1_lp3]; exact hnl0 5 (by omega))
    rw [heq, h1_lp3]; change fig2Digraph.inDegree 5 = 2; rw [fig2_inDeg]; decide
  have mk2 : ∀ (k : Fin 11) (hk4 : k ≠ 4) (hk6 : k ≠ 6), k ≠ 1 → k ≠ 5 →
      (⟨k, mk1 k hk4 hk6⟩ : fCutV fig2Net 2 3) ≠ fLP N1 0 ∧
        (fInDeg N1 (fLP N1 3) = 2 → (⟨k, mk1 k hk4 hk6⟩ : fCutV fig2Net 2 3) ≠ fLP N1 3) :=
    fun k _ _ hk1 hk5 ↦
      ⟨fun h ↦ hk1 ((congrArg Subtype.val h).trans h1_lp0),
       fun _ h ↦ hk5 ((congrArg Subtype.val h).trans h1_lp3)⟩
  let v0_1 : fCutV fig2Net 2 3 := ⟨0, mk1 0 (by decide) (by decide)⟩
  let v2_1 : fCutV fig2Net 2 3 := ⟨2, mk1 2 (by decide) (by decide)⟩
  let v3_1 : fCutV fig2Net 2 3 := ⟨3, mk1 3 (by decide) (by decide)⟩
  let v0_2 : fCutV N1 0 3 := ⟨v0_1, mk2 0 (by decide) (by decide) (by decide) (by decide)⟩
  let v2_2 : fCutV N1 0 3 := ⟨v2_1, mk2 2 (by decide) (by decide) (by decide) (by decide)⟩
  let N2 := fCut N1 hr1
  have h2_c1 : 1 < fCard N2 := fCard_cut_gt_one N1 hr1
  have h2_lp0 : (fLP N2 0).1.1 = 0 := by
    rw [fLP_cut_a N1 hr1]
    have h1in : fInDeg N1 (fLP N1 0) = 1 := by
      have heq := fInDeg_cut_ne fig2Net hr0 (fLP N1 0)
        (by rw [h1_lp0]; exact (mk1 1 (by decide) (by decide)).2 hin0)
        (by rw [h1_lp0]; exact hnl0 1 (by omega))
      rw [heq, h1_lp0]; change fig2Digraph.inDegree 1 = 1; rw [fig2_inDeg]; decide
    have hadj01 : fAdj N1 v0_1 (fLP N1 0) :=
      (fAdj_cut_iff fig2Net hr0 _ _).mpr (Or.inl (by
        change ((0 : Fin 11), (fLP N1 0).1) ∈ fig2Arcs
        rw [h1_lp0]; exact (by decide : ((0, 1) : Fin 11 × Fin 11) ∈ fig2Arcs)))
    exact congrArg Subtype.val (fEq_parent N1 h1in hadj01).symm
  have h2_lp1 : (fLP N2 1).1.1 = 3 := by
    rw [fLP_cut_ne N1 hr1 (by decide) (fun _ ↦ by decide), h1_lp1]
  have h2_lp2 : (fLP N2 2).1.1 = 2 := by
    rw [fLP_cut_ne N1 hr1 (by decide) (fun _ ↦ by decide), h1_lp2]
  have h2_lp3 : (fLP N2 3).1.1 = 3 := by
    rw [fLP_cut_b_typeI N1 hr1 hin1]
    have h3_ne : v3_1 ≠ fLP N1 0 :=
      fun h ↦ (by decide : (3 : Fin 11) ≠ 1) ((congrArg Subtype.val h).trans h1_lp0)
    have hadj35 : fAdj N1 v3_1 (fLP N1 3) :=
      (fAdj_cut_iff fig2Net hr0 _ _).mpr (Or.inl (by
        change ((3 : Fin 11), (fLP N1 3).1) ∈ fig2Arcs
        rw [h1_lp3]; exact (by decide : ((3, 5) : Fin 11 × Fin 11) ∈ fig2Arcs)))
    exact congrArg Subtype.val (fEq_otherParent N1 hr1 hin1 h3_ne hadj35).symm
  have hc2 : fIsCherry N2 1 3 := (fIsCherry_iff N2).mpr
    ⟨by decide, h2_c1, Subtype.ext (Subtype.ext (h2_lp1.trans h2_lp3.symm))⟩
  let N3 := fRed N2 hc2
  have hcard1 : fCard N1 = 9 := by
    have h1 : fCard N1 + 2 = fCard fig2Net := fCard_cut_typeI fig2Net hr0 hin0
    have hc0 : fCard fig2Net = 11 := by dsimp only [fCard]; decide
    omega
  have hcard2 : fCard N2 = 7 := by
    have h2 : fCard N2 + 2 = fCard N1 := fCard_cut_typeI N1 hr1 hin1
    omega
  have hcard3 : fCard N3 = 5 := by
    have h3 : fCard N3 + 2 = fCard N2 := fCard_red_add_two N2 hc2
    omega
  have h3_c1 : 1 < fCard N3 := by omega
  have h2_lp1_nr : fLP N2 1 ≠ fRoot N2 := fun h ↦ by
    have := congrArg (fun z ↦ z.1.1) h
    rw [h2_lp1, fRoot_cut_val N1 hr1, fRoot_cut_val fig2Net hr0] at this
    exact (by decide : (3 : Fin 11) ≠ 0) this
  have h3_lp0 : ((fLP N3 ⟨0, by decide⟩).1).1.1 = 0 := by
    rw [fLP_red_ne N2 hc2 (by decide) h3_c1, h2_lp0]
  have h3_lp1 : ((fLP N3 ⟨1, by decide⟩).1).1.1 = 2 := by
    rw [fLP_red_a N2 hc2 h2_lp1_nr h3_c1]
    have h3in1 : fInDeg N1 v3_1 = 1 := by
      have heq := fInDeg_cut_ne fig2Net hr0 v3_1 ((mk1 3 (by decide) (by decide)).2 hin0)
        (hnl0 3 (by omega))
      rw [heq]; change fig2Digraph.inDegree 3 = 1; rw [fig2_inDeg]; decide
    have h3in2 : fInDeg N2 (fLP N2 1) = 1 := by
      have h3_nl : (fLP N2 1).1 ∉ Set.range (fLeaf N1) := fun ⟨y, hy⟩ ↦ by
        have := congrArg Subtype.val hy
        rw [h2_lp1, fLeaf_cut_val fig2Net hr0] at this
        have : (7 : ℕ) ≤ 3 := (fig2_mem_range_leaf_iff 3).mp ⟨y, this⟩
        omega
      have heq := fInDeg_cut_ne N1 hr1 (fLP N2 1)
        (fun h ↦ (by decide : (3 : Fin 11) ≠ 5)
          (h2_lp1.symm.trans ((congrArg Subtype.val h).trans h1_lp3))) h3_nl
      rw [heq, show (fLP N2 1).1 = v3_1 from Subtype.ext h2_lp1]; exact h3in1
    have hadj23 : fAdj N2 v2_2 (fLP N2 1) := by
      rw [fAdj_cut_iff N1 hr1]
      refine Or.inl ((fAdj_cut_iff fig2Net hr0 _ _).mpr (Or.inl (by
        change ((2 : Fin 11), (fLP N2 1).1.1) ∈ fig2Arcs
        rw [h2_lp1]; exact (by decide : ((2, 3) : Fin 11 × Fin 11) ∈ fig2Arcs))))
    exact congrArg (fun z ↦ z.1.1) (fEq_parent N2 h3in2 hadj23).symm
  have h3_lp2 : ((fLP N3 ⟨2, by decide⟩).1).1.1 = 2 := by
    rw [fLP_red_ne N2 hc2 (by decide) h3_c1, h2_lp2]
  have hc3 : fIsCherry N3 ⟨1, by decide⟩ ⟨2, by decide⟩ := (fIsCherry_iff N3).mpr
    ⟨fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Subtype.val h), h3_c1,
     Subtype.ext (Subtype.ext (Subtype.ext (h3_lp1.trans h3_lp2.symm)))⟩
  let N4 := fRed N3 hc3
  have hcard4 : fCard N4 = 3 := by
    have h4 : fCard N4 + 2 = fCard N3 := fCard_red_add_two N3 hc3
    omega
  have h4_c1 : 1 < fCard N4 := by omega
  have h3_lp1_nr : fLP N3 ⟨1, by decide⟩ ≠ fRoot N3 := fun h ↦ by
    have := congrArg (fun z ↦ z.1.1.1) h
    rw [h3_lp1, fRoot_red_val_ne N2 hc2 h2_lp1_nr,
      fRoot_cut_val N1 hr1, fRoot_cut_val fig2Net hr0] at this
    exact (by decide : (2 : Fin 11) ≠ 0) this
  have h4_lp0 :
      (((fLP N4 ⟨⟨0, by decide⟩, fun h ↦
        (by decide : (0 : Fin 4) ≠ 2) (congrArg Subtype.val h)⟩).1).1).1.1 = 0 := by
    rw [fLP_red_ne N3 hc3 (fun h ↦
      (by decide : (0 : Fin 4) ≠ 1) (congrArg Subtype.val h)) h4_c1, h3_lp0]
  have h4_lp1 :
      (((fLP N4 ⟨⟨1, by decide⟩, fun h ↦
        (by decide : (1 : Fin 4) ≠ 2) (congrArg Subtype.val h)⟩).1).1).1.1 = 0 := by
    rw [fLP_red_a N3 hc3 h3_lp1_nr h4_c1]
    have h2in1 : fInDeg N1 v2_1 = 1 := by
      have heq := fInDeg_cut_ne fig2Net hr0 v2_1 ((mk1 2 (by decide) (by decide)).2 hin0)
        (hnl0 2 (by omega))
      rw [heq]; change fig2Digraph.inDegree 2 = 1; rw [fig2_inDeg]; decide
    have h2in2 : fInDeg N2 v2_2 = 1 := by
      have heq := fInDeg_cut_ne N1 hr1 v2_2
        (fun h ↦ (by decide : (2 : Fin 11) ≠ 5) ((congrArg Subtype.val h).trans h1_lp3))
        (fun ⟨y, hy⟩ ↦ hnl0 2 (by omega)
          ⟨y, (fLeaf_cut_val fig2Net hr0 y).symm.trans (congrArg Subtype.val hy)⟩)
      rw [heq]; exact h2in1
    have h2in3 : fInDeg N3 (fLP N3 ⟨1, by decide⟩) = 1 := by
      have h2_nl : (fLP N3 ⟨1, by decide⟩).1 ∉ Set.range (fLeaf N2) := fun ⟨y, hy⟩ ↦ by
        have := congrArg (fun z ↦ z.1.1) hy
        rw [h3_lp1, fLeaf_cut_val N1 hr1, fLeaf_cut_val fig2Net hr0] at this
        have : (7 : ℕ) ≤ 2 := (fig2_mem_range_leaf_iff 2).mp ⟨y, this⟩
        omega
      rw [fInDeg_red_nl N2 hc2 (fLP N3 ⟨1, by decide⟩) h2_nl,
        show (fLP N3 ⟨1, by decide⟩).1 = v2_2 from Subtype.ext (Subtype.ext h3_lp1)]
      exact h2in2
    have h0_mem3 : v0_2 ≠ fLeaf N2 3 ∧ v0_2 ≠ fLP N2 3 :=
      ⟨fun h ↦ by
        have hfl : (fLeaf N2 3).1.1 = 0 := (congrArg (fun z ↦ z.1.1) h).symm
        rw [fLeaf_cut_val N1 hr1, fLeaf_cut_val fig2Net hr0] at hfl
        exact (by decide : fig2Leaf 3 ≠ 0) hfl,
       fun h ↦ (by decide : (0 : Fin 11) ≠ 3) ((congrArg (fun z ↦ z.1.1) h).trans h2_lp3)⟩
    have hadj02 : fAdj N3 ⟨v0_2, h0_mem3⟩ (fLP N3 ⟨1, by decide⟩) := by
      rw [fAdj_red_iff N2 hc2]
      refine Or.inl ((fAdj_cut_iff N1 hr1 _ _).mpr
        (Or.inl ((fAdj_cut_iff fig2Net hr0 _ _).mpr (Or.inl (by
          change ((0 : Fin 11), ((fLP N3 ⟨1, by decide⟩).1).1.1) ∈ fig2Arcs
          rw [h3_lp1]; exact (by decide : ((0, 2) : Fin 11 × Fin 11) ∈ fig2Arcs))))))
    exact congrArg (fun z ↦ z.1.1) (congrArg Subtype.val (fEq_parent N3 h2in3 hadj02).symm)
  have hc4 :
      fIsCherry N4
        ⟨⟨0, by decide⟩, fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (congrArg Subtype.val h)⟩
        ⟨⟨1, by decide⟩, fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Subtype.val h)⟩ :=
    (fIsCherry_iff N4).mpr
      ⟨fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (congrArg (fun z ↦ z.1.1) h),
       h4_c1, Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (h4_lp0.trans h4_lp1.symm))))⟩
  let N5 := fRed N4 hc4
  have hcard5 : fCard N5 = 1 := by
    have h5 : fCard N5 + 2 = fCard N4 := fCard_red_add_two N4 hc4
    omega
  exact fIsOrchard_cut hr0 (fIsOrchard_cut hr1 (fIsOrchard_red hc2
    (fIsOrchard_red hc3 (fIsOrchard_red hc4 (fIsOrchard_one N5 hcard5)))))

private def fig2SwapVFun (i : Fin 11) : Fin 11 :=
  if i = 3 then 4 else if i = 4 then 3 else if i = 8 then 9 else if i = 9 then 8 else i

private def fig2SwapXFun (x : Fin 4) : Fin 4 :=
  if x = 1 then 2 else if x = 2 then 1 else x

private def fig2SwapV : Fin 11 ≃ Fin 11 where
  toFun := fig2SwapVFun
  invFun := fig2SwapVFun
  left_inv x := (by decide : ∀ y : Fin 11, fig2SwapVFun (fig2SwapVFun y) = y) x
  right_inv x := (by decide : ∀ y : Fin 11, fig2SwapVFun (fig2SwapVFun y) = y) x

private def fig2SwapX : Fin 4 ≃ Fin 4 where
  toFun := fig2SwapXFun
  invFun := fig2SwapXFun
  left_inv x := (by decide : ∀ y : Fin 4, fig2SwapXFun (fig2SwapXFun y) = y) x
  right_inv x := (by decide : ∀ y : Fin 4, fig2SwapXFun (fig2SwapXFun y) = y) x

/-- `fig2Net'` is orchard, transported from `fig2Net` along the leaf-relabeled isomorphism
swapping leaves `1 ↔ 2` and vertices `3 ↔ 4`, `8 ↔ 9`. -/
theorem fig2Net'_isOrchard : fig2Net'.IsOrchard := by
  have hrel : ∀ u v : Fin 11,
      (fig2SwapVFun u, fig2SwapVFun v) ∈ fig2Arcs' ↔ (u, v) ∈ fig2Arcs := by decide
  have hleaf : ∀ x : Fin 4, fig2SwapVFun (fig2Leaf x) = fig2Leaf (fig2SwapXFun x) := by decide
  exact fig2Net_isOrchard.of_networkIsoAlong (e := fig2SwapX)
    { toIso := ⟨fig2SwapV, fun {u v} ↦ hrel u v⟩
      leaf_eq := hleaf }

/-- Figure 3 (`stack.pdf`, `orchard2.tex:165-170`): the stack identifications of `fig2Net` and
`fig2Net'` are isomorphic. -/
theorem fig2Net_stackId_isomorphic :
    @Isomorphic (Fin 4) (Sink fig2Net) (Sink fig2Net')
      (by classical exact inferInstance) (by classical exact inferInstance)
      (stackId fig2Net fig2Net_isOrchard) (stackId fig2Net' fig2Net'_isOrchard) :=
  main2_binary fig2Net_isBinary fig2Net'_isBinary fig2Net_isOrchard fig2Net'_isOrchard
    fig2Net_sameAncestralProfile

end Figures2And3

end

end Papers.arxiv_2012_00109
