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

public import Papers.arxiv_2012_00109.CherryConfluence

/-!
# Sinks, Stack-Arc Equivalence, and Common-Parent Separation

This module formalizes stack arcs, sinks, canonical sink-bottom vertices, and common-parent
separation on orchard phylogenetic networks (`orchard2.tex`, Sections 2–3):

- `stackArcRel`, `sinkSetoid`, `Sink`, and characterization lemmas (`sinkSetoid_iff`,
  `sinkSetoid_eq_of_not_isReticulation`, `isStackFree_iff_sink_subsingleton`).
- Canonical sink-exit vertex `sinkBottom` (and `sinkBottomQ` on `Sink N`), proving every vertex
  in a sink reaches `sinkBottom` via stack arcs and every outgoing arc from a sink leaves from
  `sinkBottom`.
- `no_common_parent_in_sink` and `not_adj_both_of_isStackArc`: in an orchard network, no vertex is
  adjacent to two distinct vertices in the same sink.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v

public section

section SinksAndStackRelation

private lemma reflTransGen_deterministic_total {V : Type*} {R : V → V → Prop}
    (hdet : ∀ {x y₁ y₂ : V}, R x y₁ → R x y₂ → y₁ = y₂) {v b₁ b₂ : V}
    (h₁ : ReflTransGen R v b₁) (h₂ : ReflTransGen R v b₂) :
    ReflTransGen R b₁ b₂ ∨ ReflTransGen R b₂ b₁ := by
  induction h₁ with
  | refl => exact Or.inl h₂
  | @tail c d hvc hcd ih =>
    rcases ih with hcb | hbc
    · rcases ReflTransGen.cases_head hcb with rfl | ⟨e, hce, heb⟩
      · exact Or.inr (ReflTransGen.head hcd ReflTransGen.refl)
      · rw [hdet hcd hce]; exact Or.inl heb
    · exact Or.inr (hbc.tail hcd)

variable {X V : Type*} [Fintype V]

/-- The stack-arc relation on vertices of `N`: `u` and `v` are related iff `(u, v)` is a stack
arc of `N` (`orchard2.tex`, Section 2). -/
def stackArcRel (N : PhylogeneticNetwork X V) (u v : V) : Prop :=
  N.IsStackArc u v

@[simp] theorem stackArcRel_iff (N : PhylogeneticNetwork X V) {u v : V} :
    stackArcRel N u v ↔ N.IsStackArc u v := .rfl

/-- Equivalence relation on vertices whose equivalence classes are the sinks of `N`
(`orchard2.tex`, Section 2): the reflexive-symmetric-transitive closure of `stackArcRel N`. -/
def sinkSetoid (N : PhylogeneticNetwork X V) : Setoid V :=
  ⟨EqvGen (stackArcRel N),
    ⟨EqvGen.refl, fun h ↦ EqvGen.symm _ _ h, fun h₁ h₂ ↦ EqvGen.trans _ _ _ h₁ h₂⟩⟩

/-- The type of sinks (equivalence classes under `sinkSetoid N`) of `N`. -/
abbrev Sink (N : PhylogeneticNetwork X V) : Type _ :=
  Quotient (sinkSetoid N)

theorem sinkSetoid_iff (N : PhylogeneticNetwork X V) {u v : V} :
    (sinkSetoid N).r u v ↔ EqvGen (stackArcRel N) u v := .rfl

theorem sinkSetoid_refl (N : PhylogeneticNetwork X V) (v : V) :
    (sinkSetoid N).r v v :=
  EqvGen.refl v

theorem sinkSetoid_symm (N : PhylogeneticNetwork X V) {u v : V}
    (h : (sinkSetoid N).r u v) : (sinkSetoid N).r v u :=
  EqvGen.symm _ _ h

theorem sinkSetoid_trans (N : PhylogeneticNetwork X V) {u v w : V}
    (h₁ : (sinkSetoid N).r u v) (h₂ : (sinkSetoid N).r v w) : (sinkSetoid N).r u w :=
  EqvGen.trans _ _ _ h₁ h₂

theorem sinkSetoid_of_isStackArc (N : PhylogeneticNetwork X V) {u v : V}
    (huv : N.IsStackArc u v) : (sinkSetoid N).r u v :=
  EqvGen.rel u v huv

theorem sinkSetoid_of_reflTransGen (N : PhylogeneticNetwork X V) {u v : V}
    (h : ReflTransGen (stackArcRel N) u v) : (sinkSetoid N).r u v := by
  induction h with
  | refl => exact sinkSetoid_refl N u
  | tail _ hbc ih => exact sinkSetoid_trans N ih (sinkSetoid_of_isStackArc N hbc)

theorem sinkSetoid_eq_or_isReticulation (N : PhylogeneticNetwork X V) {u v : V}
    (h : (sinkSetoid N).r u v) : u = v ∨ (N.IsReticulation u ∧ N.IsReticulation v) := by
  rw [sinkSetoid_iff] at h
  induction h with
  | rel a b hab =>
    rw [stackArcRel_iff, N.isStackArc_iff] at hab
    exact Or.inr ⟨hab.1, hab.2.1⟩
  | refl => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, ha⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨ha, _⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨_, hc⟩
      · exact Or.inr ⟨ha, ‹N.IsReticulation _›⟩
      · exact Or.inr ⟨ha, hc⟩

theorem sinkSetoid_eq_of_not_isReticulation (N : PhylogeneticNetwork X V) {u v : V}
    (hnot : ¬ N.IsReticulation u) (h : (sinkSetoid N).r u v) : u = v := by
  rcases sinkSetoid_eq_or_isReticulation N h with heq | ⟨hu, _⟩
  · exact heq
  · exact absurd hu hnot

theorem sinkSetoid_isReticulation_iff (N : PhylogeneticNetwork X V) {u v : V}
    (h : (sinkSetoid N).r u v) : N.IsReticulation u ↔ N.IsReticulation v := by
  rcases sinkSetoid_eq_or_isReticulation N h with rfl | ⟨hu, hv⟩
  · exact Iff.rfl
  · exact ⟨fun _ ↦ hv, fun _ ↦ hu⟩

theorem isStackFree_iff_sinkSetoid_eq (N : PhylogeneticNetwork X V) :
    N.IsStackFree ↔ ∀ u v : V, (sinkSetoid N).r u v → u = v := by
  rw [N.isStackFree_iff]
  refine ⟨fun hsf u v h ↦ ?_, fun heq u v huv ↦ ?_⟩
  · rw [sinkSetoid_iff] at h
    induction h with
    | rel a b hab =>
      rw [stackArcRel_iff] at hab
      exact absurd hab (hsf a b)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rw [N.isStackArc_iff] at huv
    have hne : u ≠ v := N.acyclic.isLoopless.ne_of_adj huv.2.2
    exact hne (heq u v (sinkSetoid_of_isStackArc N ((N.isStackArc_iff).mpr huv)))

theorem isStackFree_iff_sink_subsingleton (N : PhylogeneticNetwork X V) :
    N.IsStackFree ↔
      ∀ q : Sink N, Subsingleton {v : V // Quotient.mk (sinkSetoid N) v = q} := by
  rw [isStackFree_iff_sinkSetoid_eq]
  refine ⟨fun h q ↦ ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
        Subtype.ext (h u v ((@Quotient.eq V (sinkSetoid N) u v).mp (hu.trans hv.symm)))⟩,
      fun hsub u v huv ↦ ?_⟩
  have hq : Quotient.mk (sinkSetoid N) u = Quotient.mk (sinkSetoid N) v :=
    (@Quotient.eq V (sinkSetoid N) u v).mpr huv
  exact congrArg Subtype.val
    ((hsub (Quotient.mk (sinkSetoid N) u)).elim ⟨u, rfl⟩ ⟨v, hq.symm⟩)

private lemma stackArcRel_deterministic (N : PhylogeneticNetwork X V) {x y₁ y₂ : V}
    (h₁ : stackArcRel N x y₁) (h₂ : stackArcRel N x y₂) : y₁ = y₂ := by
  rw [stackArcRel_iff, N.isStackArc_iff] at h₁ h₂
  have e1 := (N.adj_iff_eq_retChild h₁.1).mp h₁.2.2
  have e2 := (N.adj_iff_eq_retChild h₁.1).mp h₂.2.2
  exact e1.trans e2.symm

/-- Every vertex `v` reaches a unique sink-exit vertex `b` via directed stack arcs. -/
theorem existsUnique_sinkBottom (N : PhylogeneticNetwork X V) (v : V) :
    ∃! b : V, ReflTransGen (stackArcRel N) v b ∧
      (N.IsReticulation b → ¬ N.IsReticulation (N.retChild b)) := by
  classical
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let S : Finset V := Finset.univ.filter fun w : V ↦ ReflTransGen (stackArcRel N) v w
  have hv_mem : v ∈ S := by simp [S, ReflTransGen.refl]
  obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image S (fun w ↦ (e w).1) ⟨v, hv_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb_mem
  have hb_exit : N.IsReticulation b → ¬ N.IsReticulation (N.retChild b) := by
    intro hb_ret hrc_ret
    have hstep : stackArcRel N b (N.retChild b) :=
      (N.isStackArc_iff).mpr ⟨hb_ret, hrc_ret, N.retChild_adj hb_ret⟩
    have hmem' : N.retChild b ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb_mem.tail hstep
    have hle := hb_max (N.retChild b) hmem'
    have hlt := he (N.retChild_adj hb_ret)
    omega
  refine ⟨b, ⟨hb_mem, hb_exit⟩, fun b' ⟨hb'_reach, hb'_exit⟩ ↦ ?_⟩
  rcases reflTransGen_deterministic_total
      (R := stackArcRel N) (fun h₁ h₂ ↦ stackArcRel_deterministic N h₁ h₂)
      hb'_reach hb_mem with h1 | h2
  · rcases ReflTransGen.cases_head h1 with rfl | ⟨c, hbc, _⟩
    · rfl
    · rw [stackArcRel_iff, N.isStackArc_iff] at hbc
      have hc_eq : c = N.retChild b' := (N.adj_iff_eq_retChild hbc.1).mp hbc.2.2
      exact absurd (hc_eq ▸ hbc.2.1) (hb'_exit hbc.1)
  · rcases ReflTransGen.cases_head h2 with rfl | ⟨c, hbc, _⟩
    · rfl
    · rw [stackArcRel_iff, N.isStackArc_iff] at hbc
      have hc_eq : c = N.retChild b := (N.adj_iff_eq_retChild hbc.1).mp hbc.2.2
      exact absurd (hc_eq ▸ hbc.2.1) (hb_exit hbc.1)

/-- The canonical sink-bottom vertex reached from `v` by following stack arcs (`v` itself if
`v` is not a reticulation, or the unique sink exit vertex whose `retChild` is not a reticulation
if `v` is a reticulation). -/
noncomputable def sinkBottom (N : PhylogeneticNetwork X V) (v : V) : V :=
  (existsUnique_sinkBottom N v).choose

theorem sinkBottom_reflTransGen (N : PhylogeneticNetwork X V) (v : V) :
    ReflTransGen (stackArcRel N) v (sinkBottom N v) :=
  (existsUnique_sinkBottom N v).choose_spec.1.1

theorem sinkBottom_exit (N : PhylogeneticNetwork X V) (v : V)
    (hb : N.IsReticulation (sinkBottom N v)) :
    ¬ N.IsReticulation (N.retChild (sinkBottom N v)) :=
  (existsUnique_sinkBottom N v).choose_spec.1.2 hb

theorem eq_sinkBottom (N : PhylogeneticNetwork X V) {v b : V}
    (hreach : ReflTransGen (stackArcRel N) v b)
    (hexit : N.IsReticulation b → ¬ N.IsReticulation (N.retChild b)) :
    b = sinkBottom N v :=
  (existsUnique_sinkBottom N v).choose_spec.2 b ⟨hreach, hexit⟩

theorem sinkBottom_mem_class (N : PhylogeneticNetwork X V) (v : V) :
    (sinkSetoid N).r v (sinkBottom N v) :=
  sinkSetoid_of_reflTransGen N (sinkBottom_reflTransGen N v)

theorem sinkBottom_eq_of_r (N : PhylogeneticNetwork X V) {u v : V}
    (h : (sinkSetoid N).r u v) : sinkBottom N u = sinkBottom N v := by
  rw [sinkSetoid_iff] at h
  induction h with
  | rel a b hab =>
    exact (eq_sinkBottom N (ReflTransGen.head hab (sinkBottom_reflTransGen N b))
      (fun hb ↦ sinkBottom_exit N b hb)).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sinkSetoid_iff_sinkBottom_eq (N : PhylogeneticNetwork X V) {u v : V} :
    (sinkSetoid N).r u v ↔ sinkBottom N u = sinkBottom N v := by
  refine ⟨sinkBottom_eq_of_r N, fun h ↦ ?_⟩
  have h₁ := sinkBottom_mem_class N u
  have h₂ := sinkBottom_mem_class N v
  rw [h] at h₁
  exact sinkSetoid_trans N h₁ (sinkSetoid_symm N h₂)

theorem sinkBottom_eq_self_of_not_isReticulation (N : PhylogeneticNetwork X V) {v : V}
    (h : ¬ N.IsReticulation v) : sinkBottom N v = v :=
  (eq_sinkBottom N ReflTransGen.refl (fun hv ↦ absurd hv h)).symm

theorem sinkBottom_isReticulation_iff (N : PhylogeneticNetwork X V) (v : V) :
    N.IsReticulation (sinkBottom N v) ↔ N.IsReticulation v :=
  (sinkSetoid_isReticulation_iff N (sinkBottom_mem_class N v)).symm

theorem sinkBottom_not_isReticulation_retChild (N : PhylogeneticNetwork X V) {v : V}
    (hv : N.IsReticulation v) : ¬ N.IsReticulation (N.retChild (sinkBottom N v)) :=
  sinkBottom_exit N v ((sinkBottom_isReticulation_iff N v).mpr hv)

theorem sinkBottom_idem (N : PhylogeneticNetwork X V) (v : V) :
    sinkBottom N (sinkBottom N v) = sinkBottom N v :=
  (sinkBottom_eq_of_r N (sinkBottom_mem_class N v)).symm

theorem sinkBottom_retChild_not_r (N : PhylogeneticNetwork X V) {v : V}
    (hv : N.IsReticulation v) : ¬ (sinkSetoid N).r v (N.retChild (sinkBottom N v)) := by
  intro hr
  have h1 := (sinkSetoid_isReticulation_iff N hr).mp hv
  exact sinkBottom_not_isReticulation_retChild N hv h1

theorem eq_sinkBottom_of_adj_not_r (N : PhylogeneticNetwork X V) {r u w : V}
    (hr : (sinkSetoid N).r r u) (huw : N.digraph.Adj u w) (hnot : ¬ (sinkSetoid N).r r w) :
    u = sinkBottom N r := by
  by_cases hret : N.IsReticulation u
  · have hreach := sinkBottom_reflTransGen N u
    have hbot : sinkBottom N u = sinkBottom N r := (sinkBottom_eq_of_r N hr).symm
    rw [hbot] at hreach
    rcases ReflTransGen.cases_head hreach with heq | ⟨c, huc, _⟩
    · exact heq
    · exfalso
      rw [stackArcRel_iff, N.isStackArc_iff] at huc
      have hcw : c = w :=
        ((N.adj_iff_eq_retChild hret).mp huc.2.2).trans
          ((N.adj_iff_eq_retChild hret).mp huw).symm
      rw [hcw] at huc
      exact hnot (sinkSetoid_trans N hr (sinkSetoid_of_isStackArc N ((N.isStackArc_iff).mpr huc)))
  · exact (sinkBottom_eq_of_r N hr).symm ▸ (sinkBottom_eq_self_of_not_isReticulation N hret).symm

theorem adj_sinkBottom_of_not_r (N : PhylogeneticNetwork X V) {r u w : V}
    (hr : (sinkSetoid N).r r u) (huw : N.digraph.Adj u w) (hnot : ¬ (sinkSetoid N).r r w) :
    N.digraph.Adj (sinkBottom N r) w ∧ (N.IsReticulation r → w = N.retChild (sinkBottom N r)) := by
  have hu_eq := eq_sinkBottom_of_adj_not_r N hr huw hnot
  have hadj : N.digraph.Adj (sinkBottom N r) w := hu_eq ▸ huw
  refine ⟨hadj, fun hret ↦ ?_⟩
  have hbot_ret := (sinkBottom_isReticulation_iff N r).mpr hret
  exact (N.adj_iff_eq_retChild hbot_ret).mp hadj

theorem sinkBottom_eq_of_isReticulation_adj_not_r (N : PhylogeneticNetwork X V) {u w : V}
    (hu : N.IsReticulation u) (huw : N.digraph.Adj u w) (hnot : ¬ (sinkSetoid N).r u w) :
    u = sinkBottom N u ∧ w = N.retChild (sinkBottom N u) := by
  have heq := eq_sinkBottom_of_adj_not_r N (sinkSetoid_refl N u) huw hnot
  have hrc := (adj_sinkBottom_of_not_r N (sinkSetoid_refl N u) huw hnot).2 hu
  exact ⟨heq, hrc⟩

/-- Descend `sinkBottom N` to the quotient `Sink N`: returns the unique sink-exit vertex of
each sink. -/
noncomputable def sinkBottomQ (N : PhylogeneticNetwork X V) : Sink N → V :=
  Quotient.lift (sinkBottom N) (fun _ _ h ↦ sinkBottom_eq_of_r N h)

@[simp] theorem sinkBottomQ_mk (N : PhylogeneticNetwork X V) (v : V) :
    sinkBottomQ N (Quotient.mk (sinkSetoid N) v) = sinkBottom N v := by
  dsimp only [sinkBottomQ]
  rfl

end SinksAndStackRelation

section NoCommonParentInSink

private lemma reflTransGen_stackArc_reduceCherry {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b) {x y : V}
    (h : ReflTransGen (stackArcRel N) x y) (hx : N.IsReticulation x) :
    ∃ (hx' : x ≠ N.leaf b ∧ x ≠ N.leafParent b) (hy' : y ≠ N.leaf b ∧ y ≠ N.leafParent b),
      @ReflTransGen (ReduceCherryVerts N b)
        (@stackArcRel (EraseLeaf X b) (ReduceCherryVerts N b)
          (by classical exact inferInstance) (reduceCherry N hc)) ⟨x, hx'⟩ ⟨y, hy'⟩ := by
  classical
  have hc' := (N.isCherry_iff).mp hc
  have hnret_p : ¬ N.IsReticulation (N.leafParent b) := by
    rw [← hc'.2.2]
    rcases hc.parent_root_or_tree with hr | ht
    · exact fun h ↦ h.ne_root hr
    · exact fun h ↦ h.not_isTreeVertex ht
  have of_ret : ∀ {z : V}, N.IsReticulation z → z ≠ N.leaf b ∧ z ≠ N.leafParent b :=
    fun hz ↦ ⟨fun h ↦ hz.notMem_range_leaf ⟨b, h.symm⟩, fun h ↦ hnret_p (h ▸ hz)⟩
  induction h with
  | refl =>
    have hx' := of_ret hx
    exact ⟨hx', hx', ReflTransGen.refl⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨hx', hc', hreach⟩
    rw [stackArcRel_iff, N.isStackArc_iff] at hcd
    have hd' := of_ret hcd.2.1
    have hstep : stackArcRel (reduceCherry N hc) ⟨c, hc'⟩ ⟨d, hd'⟩ := by
      rw [stackArcRel_iff, (reduceCherry N hc).isStackArc_iff]
      refine ⟨(reduceCherry_isReticulation_iff N hc ⟨c, hc'⟩).mpr hcd.1,
        (reduceCherry_isReticulation_iff N hc ⟨d, hd'⟩).mpr hcd.2.1, ?_⟩
      rw [reduceCherry_adj_iff]
      exact Or.inl hcd.2.2
    exact ⟨hx', hd', hreach.tail hstep⟩

private lemma reflTransGen_stackArc_cut_typeII {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2) {x y : V}
    (h : ReflTransGen (stackArcRel N) x y) (hx : N.IsReticulation x) :
    ∃ (hx' : x ≠ N.leafParent a ∧
        (N.digraph.inDegree (N.leafParent b) = 2 → x ≠ N.leafParent b))
      (hy' : y ≠ N.leafParent a ∧
        (N.digraph.inDegree (N.leafParent b) = 2 → y ≠ N.leafParent b)),
      @ReflTransGen (CutCherryVerts N a b)
        (@stackArcRel X (CutCherryVerts N a b)
          (by classical exact inferInstance) (cutReticulatedCherry N hr)) ⟨x, hx'⟩ ⟨y, hy'⟩ := by
  classical
  have hnret_pa : ¬ N.IsReticulation (N.leafParent a) :=
    fun h ↦ h.not_isTreeVertex hr.parent_a_isTreeVertex
  have of_ret : ∀ {z : V}, N.IsReticulation z →
      z ≠ N.leafParent a ∧ (N.digraph.inDegree (N.leafParent b) = 2 → z ≠ N.leafParent b) :=
    fun hz ↦ ⟨fun h ↦ hnret_pa (h ▸ hz), fun h2 ↦ absurd h2 hne2⟩
  induction h with
  | refl =>
    have hx' := of_ret hx
    exact ⟨hx', hx', ReflTransGen.refl⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨hx', hc', hreach⟩
    rw [stackArcRel_iff, N.isStackArc_iff] at hcd
    have hd' := of_ret hcd.2.1
    have hstep : stackArcRel (cutReticulatedCherry N hr) ⟨c, hc'⟩ ⟨d, hd'⟩ := by
      rw [stackArcRel_iff, (cutReticulatedCherry N hr).isStackArc_iff]
      refine ⟨(cutReticulatedCherry_isReticulation_iff N hr ⟨c, hc'⟩).mpr hcd.1,
        (cutReticulatedCherry_isReticulation_iff N hr ⟨d, hd'⟩).mpr hcd.2.1, ?_⟩
      rw [cutReticulatedCherry_adj_iff]
      exact Or.inl hcd.2.2
    exact ⟨hx', hd', hreach.tail hstep⟩

private lemma reflTransGen_stackArc_cut_typeI {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b) {x y : V}
    (h : ReflTransGen (stackArcRel N) x y) (hx : N.IsReticulation x)
    (hy_pb : y ≠ N.leafParent b) :
    ∃ (hx' : x ≠ N.leafParent a ∧
        (N.digraph.inDegree (N.leafParent b) = 2 → x ≠ N.leafParent b))
      (hy' : y ≠ N.leafParent a ∧
        (N.digraph.inDegree (N.leafParent b) = 2 → y ≠ N.leafParent b)),
      @ReflTransGen (CutCherryVerts N a b)
        (@stackArcRel X (CutCherryVerts N a b)
          (by classical exact inferInstance) (cutReticulatedCherry N hr)) ⟨x, hx'⟩ ⟨y, hy'⟩ := by
  classical
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hnret_pa : ¬ N.IsReticulation (N.leafParent a) :=
    fun h ↦ h.not_isTreeVertex hr.parent_a_isTreeVertex
  have hpb_ret_child : ¬ N.IsReticulation (N.retChild (N.leafParent b)) := by
    have hcb : N.retChild (N.leafParent b) = N.leaf b :=
      ((N.adj_iff_eq_retChild hr'.2.2.1).mp (N.leafParent_adj hr'.2.1 b)).symm
    rw [hcb]
    exact fun h ↦ h.notMem_range_leaf ⟨b, rfl⟩
  have hpb_no_out : ∀ z : V, ¬ stackArcRel N (N.leafParent b) z := by
    intro z hz
    rw [stackArcRel_iff, N.isStackArc_iff] at hz
    have heq := (N.adj_iff_eq_retChild hr'.2.2.1).mp hz.2.2
    exact hpb_ret_child (heq ▸ hz.2.1)
  have hnot_pb : ∀ {u w : V}, ReflTransGen (stackArcRel N) u w → w ≠ N.leafParent b →
      u ≠ N.leafParent b := by
    intro u w huw hw hupb
    subst hupb
    rcases ReflTransGen.cases_head huw with heq | ⟨c, hbc, _⟩
    · exact hw heq.symm
    · exact hpb_no_out c hbc
  induction h with
  | refl =>
    have hx_pa : x ≠ N.leafParent a := fun h ↦ hnret_pa (h ▸ hx)
    exact ⟨⟨hx_pa, fun _ ↦ hy_pb⟩, ⟨hx_pa, fun _ ↦ hy_pb⟩, ReflTransGen.refl⟩
  | @tail c d _ hcd ih =>
    have hc_pb : c ≠ N.leafParent b := hnot_pb (ReflTransGen.single hcd) hy_pb
    rcases ih hc_pb with ⟨hx', hc', hreach⟩
    rw [stackArcRel_iff, N.isStackArc_iff] at hcd
    have hd_pa : d ≠ N.leafParent a := fun h ↦ hnret_pa (h ▸ hcd.2.1)
    have hd' : d ≠ N.leafParent a ∧
        (N.digraph.inDegree (N.leafParent b) = 2 → d ≠ N.leafParent b) :=
      ⟨hd_pa, fun _ ↦ hy_pb⟩
    have hstep : stackArcRel (cutReticulatedCherry N hr) ⟨c, hc'⟩ ⟨d, hd'⟩ := by
      rw [stackArcRel_iff, (cutReticulatedCherry N hr).isStackArc_iff]
      refine ⟨(cutReticulatedCherry_isReticulation_iff N hr ⟨c, hc'⟩).mpr hcd.1,
        (cutReticulatedCherry_isReticulation_iff N hr ⟨d, hd'⟩).mpr hcd.2.1, ?_⟩
      rw [cutReticulatedCherry_adj_iff]
      exact Or.inl hcd.2.2
    exact ⟨hx', hd', hreach.tail hstep⟩

private lemma sinkSetoid_cut_typeI {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) {w₁ w₂ : V}
    (hw₁_ret : N.IsReticulation w₁) (hw₂_ret : N.IsReticulation w₂)
    (hw₁_pb : w₁ ≠ N.leafParent b) (hw₂_pb : w₂ ≠ N.leafParent b)
    (hs : (sinkSetoid N).r w₁ w₂) :
    ∃ (hw₁' : w₁ ≠ N.leafParent a ∧
        (N.digraph.inDegree (N.leafParent b) = 2 → w₁ ≠ N.leafParent b))
      (hw₂' : w₂ ≠ N.leafParent a ∧
        (N.digraph.inDegree (N.leafParent b) = 2 → w₂ ≠ N.leafParent b)),
      (@sinkSetoid X (CutCherryVerts N a b)
        (by classical exact inferInstance) (cutReticulatedCherry N hr)).r
          ⟨w₁, hw₁'⟩ ⟨w₂, hw₂'⟩ := by
  classical
  have hnret_pa : ¬ N.IsReticulation (N.leafParent a) :=
    fun h ↦ h.not_isTreeVertex hr.parent_a_isTreeVertex
  have hb_eq : sinkBottom N w₁ = sinkBottom N w₂ := sinkBottom_eq_of_r N hs
  by_cases hbot_pb : sinkBottom N w₁ = N.leafParent b
  · have hreach1 : ReflTransGen (stackArcRel N) w₁ (N.leafParent b) :=
      hbot_pb ▸ sinkBottom_reflTransGen N w₁
    have hreach2 : ReflTransGen (stackArcRel N) w₂ (N.leafParent b) :=
      (hb_eq.symm.trans hbot_pb) ▸ sinkBottom_reflTransGen N w₂
    rcases ReflTransGen.cases_tail hreach1 with heq | ⟨z₁, hwz₁, hz₁pb⟩
    · exact absurd heq.symm hw₁_pb
    · rcases ReflTransGen.cases_tail hreach2 with heq | ⟨z₂, hwz₂, hz₂pb⟩
      · exact absurd heq.symm hw₂_pb
      · rw [stackArcRel_iff, N.isStackArc_iff] at hz₁pb hz₂pb
        have hz₁_eq : z₁ = cutCherryOtherParent N hr hin2 :=
          eq_cutCherryOtherParent N hr hin2 (fun h ↦ hnret_pa (h ▸ hz₁pb.1)) hz₁pb.2.2
        have hz₂_eq : z₂ = cutCherryOtherParent N hr hin2 :=
          eq_cutCherryOtherParent N hr hin2 (fun h ↦ hnret_pa (h ▸ hz₂pb.1)) hz₂pb.2.2
        subst hz₁_eq
        rw [hz₂_eq] at hwz₂
        have hq_pb : cutCherryOtherParent N hr hin2 ≠ N.leafParent b :=
          cutCherryOtherParent_ne_parent_b N hr hin2
        obtain ⟨hw₁', hq₁', hr₁'⟩ :=
          reflTransGen_stackArc_cut_typeI hr hwz₁ hw₁_ret hq_pb
        obtain ⟨hw₂', hq₂', hr₂'⟩ :=
          reflTransGen_stackArc_cut_typeI hr hwz₂ hw₂_ret hq_pb
        have hs1 := sinkSetoid_of_reflTransGen (cutReticulatedCherry N hr) hr₁'
        have hs2 := sinkSetoid_of_reflTransGen (cutReticulatedCherry N hr) hr₂'
        have hq_eq : (⟨cutCherryOtherParent N hr hin2, hq₁'⟩ : CutCherryVerts N a b) =
            ⟨cutCherryOtherParent N hr hin2, hq₂'⟩ := rfl
        exact ⟨hw₁', hw₂', sinkSetoid_trans _ hs1 (hq_eq ▸ sinkSetoid_symm _ hs2)⟩
  · obtain ⟨hw₁', hb₁', hr₁'⟩ :=
      reflTransGen_stackArc_cut_typeI hr (sinkBottom_reflTransGen N w₁) hw₁_ret hbot_pb
    obtain ⟨hw₂', hb₂', hr₂'⟩ :=
      reflTransGen_stackArc_cut_typeI hr (hb_eq ▸ sinkBottom_reflTransGen N w₂) hw₂_ret hbot_pb
    have hs1 := sinkSetoid_of_reflTransGen (cutReticulatedCherry N hr) hr₁'
    have hs2 := sinkSetoid_of_reflTransGen (cutReticulatedCherry N hr) hr₂'
    have hbot_eq' : (⟨sinkBottom N w₁, hb₁'⟩ : CutCherryVerts N a b) =
        ⟨sinkBottom N w₁, hb₂'⟩ := rfl
    exact ⟨hw₁', hw₂', sinkSetoid_trans _ hs1 (hbot_eq' ▸ sinkSetoid_symm _ hs2)⟩

private lemma no_common_parent_in_sink_aux :
    ∀ n : ℕ, ∀ {X : Type u} {V : Type v} [Fintype V] {N : PhylogeneticNetwork X V},
      Fintype.card V = n → N.IsOrchard →
        ∀ {w₁ w₂ t : V}, (sinkSetoid N).r w₁ w₂ →
          N.digraph.Adj t w₁ → N.digraph.Adj t w₂ → w₁ = w₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X V _ N hcard ho w₁ w₂ t hr h₁ h₂
    classical
    by_contra hne
    rcases sinkSetoid_eq_or_isReticulation N hr with heq | ⟨hw₁_ret, hw₂_ret⟩
    · exact hne heq
    · have hcard1 : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨w₁, w₂, hne⟩
      have hnret_t : ¬ N.IsReticulation t := fun hret ↦
        hne (((N.adj_iff_eq_retChild hret).mp h₁).trans
          ((N.adj_iff_eq_retChild hret).mp h₂).symm)
      rcases (N.hasReduciblePair_iff).mp (ho.exists_reduciblePair_of_one_lt_card hcard1) with
          ⟨a, b, hc⟩ | ⟨a, b, hrc⟩
      · have hc' := (N.isCherry_iff).mp hc
        have htb : t ≠ N.leaf b := fun heq ↦
          Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) w₁ (heq ▸ h₁)
        have htp : t ≠ N.leafParent b := fun heq ↦ by
          have hadj : N.digraph.Adj (N.leafParent a) w₁ := (hc'.2.2.trans heq.symm) ▸ h₁
          rcases (hc.adj_parent_iff w₁).mp hadj with ha | hb
          · exact hw₁_ret.notMem_range_leaf ⟨a, ha.symm⟩
          · exact hw₁_ret.notMem_range_leaf ⟨b, hb.symm⟩
        have hreach1 := reflTransGen_stackArc_reduceCherry hc
          (sinkBottom_reflTransGen N w₁) hw₁_ret
        have hreach2 := reflTransGen_stackArc_reduceCherry hc
          (sinkBottom_reflTransGen N w₂) hw₂_ret
        rcases hreach1 with ⟨hw₁', hb₁', hr₁'⟩
        rcases hreach2 with ⟨hw₂', hb₂', hr₂'⟩
        let N' := reduceCherry N hc
        have hbot_eq : sinkBottom N w₁ = sinkBottom N w₂ := sinkBottom_eq_of_r N hr
        have hs1 := sinkSetoid_of_reflTransGen N' hr₁'
        have hs2 := sinkSetoid_of_reflTransGen N' hr₂'
        have hb_eq : (⟨sinkBottom N w₁, hb₁'⟩ : ReduceCherryVerts N b) =
            ⟨sinkBottom N w₂, hb₂'⟩ := Subtype.ext hbot_eq
        have hr' : (sinkSetoid N').r ⟨w₁, hw₁'⟩ ⟨w₂, hw₂'⟩ :=
          sinkSetoid_trans N' hs1 (hb_eq ▸ sinkSetoid_symm N' hs2)
        have h₁' : N'.digraph.Adj ⟨t, htb, htp⟩ ⟨w₁, hw₁'⟩ :=
          (reduceCherry_adj_iff N hc _ _).mpr (Or.inl h₁)
        have h₂' : N'.digraph.Adj ⟨t, htb, htp⟩ ⟨w₂, hw₂'⟩ :=
          (reduceCherry_adj_iff N hc _ _).mpr (Or.inl h₂)
        have hlt : @Fintype.card (ReduceCherryVerts N b) (by classical exact inferInstance) < n :=
          hcard ▸ reduceCherry_card_lt N
        have heq' := ih _ hlt rfl (ho.of_reduceCherry hc) hr' h₁' h₂'
        exact hne (congrArg Subtype.val heq')
      · have hrc' := (N.isReticulatedCherry_iff).mp hrc
        have hnret_pa : ¬ N.IsReticulation (N.leafParent a) :=
          fun h ↦ h.not_isTreeVertex hrc.parent_a_isTreeVertex
        have ht_pa : t ≠ N.leafParent a := by
          intro heq
          subst heq
          rcases (hrc.adj_parent_a_iff w₁).mp h₁ with ha | hpb₁
          · exact hw₁_ret.notMem_range_leaf ⟨a, ha.symm⟩
          · rcases (hrc.adj_parent_a_iff w₂).mp h₂ with ha | hpb₂
            · exact hw₂_ret.notMem_range_leaf ⟨a, ha.symm⟩
            · exact hne (hpb₁.trans hpb₂.symm)
        by_cases hin2 : N.digraph.inDegree (N.leafParent b) = 2
        · have ht_pb : t ≠ N.leafParent b := fun heq ↦ hnret_t (heq ▸ hrc'.2.2.1)
          have hbot_pb : sinkBottom N (N.leafParent b) = N.leafParent b := by
            refine (eq_sinkBottom N ReflTransGen.refl (fun _ ↦ ?_)).symm
            have hcb : N.retChild (N.leafParent b) = N.leaf b :=
              ((N.adj_iff_eq_retChild hrc'.2.2.1).mp (N.leafParent_adj hrc'.2.1 b)).symm
            rw [hcb]
            exact fun h ↦ h.notMem_range_leaf ⟨b, rfl⟩
          have hpb_ne1 : w₁ ≠ N.leafParent b := by
            intro heq
            subst heq
            have hreach2 : ReflTransGen (stackArcRel N) w₂ (N.leafParent b) :=
              (sinkBottom_eq_of_r N hr ▸ hbot_pb) ▸ sinkBottom_reflTransGen N w₂
            rcases ReflTransGen.cases_tail hreach2 with heq | ⟨z, _, hzpb⟩
            · exact hne heq
            · rw [stackArcRel_iff, N.isStackArc_iff] at hzpb
              have hz_q : z = cutCherryOtherParent N hrc hin2 :=
                eq_cutCherryOtherParent N hrc hin2 (fun h ↦ hnret_pa (h ▸ hzpb.1)) hzpb.2.2
              have ht_q : t = cutCherryOtherParent N hrc hin2 :=
                eq_cutCherryOtherParent N hrc hin2 ht_pa h₁
              exact hnret_t (ht_q ▸ hz_q ▸ hzpb.1)
          have hpb_ne2 : w₂ ≠ N.leafParent b := by
            intro heq
            subst heq
            have hreach1 : ReflTransGen (stackArcRel N) w₁ (N.leafParent b) :=
              ((sinkBottom_eq_of_r N hr).symm ▸ hbot_pb) ▸ sinkBottom_reflTransGen N w₁
            rcases ReflTransGen.cases_tail hreach1 with heq | ⟨z, _, hzpb⟩
            · exact hne heq.symm
            · rw [stackArcRel_iff, N.isStackArc_iff] at hzpb
              have hz_q : z = cutCherryOtherParent N hrc hin2 :=
                eq_cutCherryOtherParent N hrc hin2 (fun h ↦ hnret_pa (h ▸ hzpb.1)) hzpb.2.2
              have ht_q : t = cutCherryOtherParent N hrc hin2 :=
                eq_cutCherryOtherParent N hrc hin2 ht_pa h₂
              exact hnret_t (ht_q ▸ hz_q ▸ hzpb.1)
          obtain ⟨hw₁', hw₂', hr'⟩ :=
            sinkSetoid_cut_typeI hrc hin2 hw₁_ret hw₂_ret hpb_ne1 hpb_ne2 hr
          let N' := cutReticulatedCherry N hrc
          have ht' : t ≠ N.leafParent a ∧
              (N.digraph.inDegree (N.leafParent b) = 2 → t ≠ N.leafParent b) :=
            ⟨ht_pa, fun _ ↦ ht_pb⟩
          have h₁' : N'.digraph.Adj ⟨t, ht'⟩ ⟨w₁, hw₁'⟩ :=
            (cutReticulatedCherry_adj_iff N hrc _ _).mpr (Or.inl h₁)
          have h₂' : N'.digraph.Adj ⟨t, ht'⟩ ⟨w₂, hw₂'⟩ :=
            (cutReticulatedCherry_adj_iff N hrc _ _).mpr (Or.inl h₂)
          have hlt :
              @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) < n :=
            hcard ▸ cutReticulatedCherry_card_lt N
          have heq' := ih _ hlt rfl (ho.of_cutReticulatedCherry hrc) hr' h₁' h₂'
          exact hne (congrArg Subtype.val heq')
        · obtain ⟨hw₁', hb₁', hr₁'⟩ :=
            reflTransGen_stackArc_cut_typeII hrc hin2 (sinkBottom_reflTransGen N w₁) hw₁_ret
          obtain ⟨hw₂', hb₂', hr₂'⟩ :=
            reflTransGen_stackArc_cut_typeII hrc hin2 (sinkBottom_reflTransGen N w₂) hw₂_ret
          let N' := cutReticulatedCherry N hrc
          have hbot_eq : sinkBottom N w₁ = sinkBottom N w₂ := sinkBottom_eq_of_r N hr
          have hs1 := sinkSetoid_of_reflTransGen N' hr₁'
          have hs2 := sinkSetoid_of_reflTransGen N' hr₂'
          have hb_eq : (⟨sinkBottom N w₁, hb₁'⟩ : CutCherryVerts N a b) =
              ⟨sinkBottom N w₂, hb₂'⟩ := Subtype.ext hbot_eq
          have hr' : (sinkSetoid N').r ⟨w₁, hw₁'⟩ ⟨w₂, hw₂'⟩ :=
            sinkSetoid_trans N' hs1 (hb_eq ▸ sinkSetoid_symm N' hs2)
          have ht' : t ≠ N.leafParent a ∧
              (N.digraph.inDegree (N.leafParent b) = 2 → t ≠ N.leafParent b) :=
            ⟨ht_pa, fun h2 ↦ absurd h2 hin2⟩
          have h₁' : N'.digraph.Adj ⟨t, ht'⟩ ⟨w₁, hw₁'⟩ :=
            (cutReticulatedCherry_adj_iff N hrc _ _).mpr (Or.inl h₁)
          have h₂' : N'.digraph.Adj ⟨t, ht'⟩ ⟨w₂, hw₂'⟩ :=
            (cutReticulatedCherry_adj_iff N hrc _ _).mpr (Or.inl h₂)
          have hlt :
              @Fintype.card (CutCherryVerts N a b) (by classical exact inferInstance) < n :=
            hcard ▸ cutReticulatedCherry_card_lt N
          have heq' := ih _ hlt rfl (ho.of_cutReticulatedCherry hrc) hr' h₁' h₂'
          exact hne (congrArg Subtype.val heq')

/-- In an orchard network, no vertex is adjacent to two distinct vertices in the same sink. -/
theorem no_common_parent_in_sink {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (ho : N.IsOrchard) {w₁ w₂ t : V}
    (hr : (sinkSetoid N).r w₁ w₂) (h₁ : N.digraph.Adj t w₁) (h₂ : N.digraph.Adj t w₂) :
    w₁ = w₂ :=
  no_common_parent_in_sink_aux (Fintype.card V) rfl ho hr h₁ h₂

/-- In an orchard network, if `(u, v)` is a stack arc then no vertex `t` is adjacent to both `u`
and `v` (`orchard2.tex:204-208`). -/
theorem not_adj_both_of_isStackArc {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (ho : N.IsOrchard) {u v : V}
    (huv : N.IsStackArc u v) (t : V) :
    ¬ (N.digraph.Adj t u ∧ N.digraph.Adj t v) := by
  rintro ⟨htu, htv⟩
  have heq := no_common_parent_in_sink ho (sinkSetoid_of_isStackArc N huv) htu htv
  rw [N.isStackArc_iff] at huv
  exact N.acyclic.isLoopless.not_adj_self u (heq ▸ huv.2.2)

end NoCommonParentInSink

end

end Papers.arxiv_2012_00109
