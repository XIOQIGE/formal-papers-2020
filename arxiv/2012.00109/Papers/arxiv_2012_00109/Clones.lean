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

public import Papers.arxiv_2012_00109.StackIdentifications
public import Papers.arxiv_2012_00109.Reconstruction

/-!
# Clones, `Lemma clones1`, `Corollary clones2`, and `Corollary maximal`

This module formalizes clone pairs, maximal clone pairs, and their structural characterization on
orchard phylogenetic networks (`orchard2.tex`, Section 4) under standard Lean axioms:

1. **Clone definitions**: `PhylogeneticNetwork.AreClones`, `PhylogeneticNetwork.IsMaximalClonePair`,
   and their `@[simp]` / `_iff` / `_def` / profile-transport APIs.
2. **`Lemma clones1`** (`clones1_of_sink_or_treeArc`, `clones1`): characterization of clones in an
   orchard network as either sharing a sink or being a sink reticulation and a tree vertex adjacent
   from that sink, proved by strong induction on `Fintype.card V` (so both Type-I and Type-II
   reticulated-cherry cuts strictly decrease the measure).
3. **`Corollary clones2`** (`clones2`) and **`Corollary maximal`** (`maximal`): three pairwise
   clones force a sink of size at least `2` (`¬ N.IsStackFree`), and maximal clone pairs preserve
   both being reticulations across `SameAncestralProfile`.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v v₁ v₂

public section

section CloneDefinitions

namespace PhylogeneticNetwork

section

variable {X : Type*} {V : Type*} [Fintype V]

/-- Two distinct non-leaf vertices `u` and `v` of `N` are clones if they have identical path
counts to every leaf `x : X` (`orchard2.tex`, Section 4). -/
def AreClones (N : PhylogeneticNetwork X V) (u v : N.NonLeaf) : Prop :=
  u ≠ v ∧ ∀ x : X, N.ancestralVec x u = N.ancestralVec x v

/-- Characterization of `PhylogeneticNetwork.AreClones`. -/
@[simp] theorem areClones_iff (N : PhylogeneticNetwork X V) {u v : N.NonLeaf} :
    N.AreClones u v ↔ u ≠ v ∧ ∀ x : X, N.ancestralVec x u = N.ancestralVec x v := .rfl

/-- Definitional unfolding of `PhylogeneticNetwork.AreClones`. -/
theorem areClones_def (N : PhylogeneticNetwork X V) (u v : N.NonLeaf) :
    N.AreClones u v = (u ≠ v ∧ ∀ x : X, N.ancestralVec x u = N.ancestralVec x v) :=
  propext N.areClones_iff

theorem AreClones.ne {N : PhylogeneticNetwork X V} {u v : N.NonLeaf} (h : N.AreClones u v) :
    u ≠ v :=
  ((N.areClones_iff).mp h).1

theorem AreClones.ancestralVec_eq {N : PhylogeneticNetwork X V} {u v : N.NonLeaf}
    (h : N.AreClones u v) (x : X) : N.ancestralVec x u = N.ancestralVec x v :=
  ((N.areClones_iff).mp h).2 x

theorem AreClones.symm {N : PhylogeneticNetwork X V} {u v : N.NonLeaf} (h : N.AreClones u v) :
    N.AreClones v u :=
  (N.areClones_iff).mpr ⟨h.ne.symm, fun x ↦ (h.ancestralVec_eq x).symm⟩

theorem not_areClones_self (N : PhylogeneticNetwork X V) (u : N.NonLeaf) :
    ¬ N.AreClones u u :=
  fun h ↦ h.ne rfl

theorem AreClones.trans_of_ne {N : PhylogeneticNetwork X V} {u v w : N.NonLeaf}
    (huv : N.AreClones u v) (hvw : N.AreClones v w) (huw : u ≠ w) : N.AreClones u w :=
  (N.areClones_iff).mpr ⟨huw, fun x ↦ (huv.ancestralVec_eq x).trans (hvw.ancestralVec_eq x)⟩

/-- Two non-leaf vertices `u` and `v` form a maximal clone pair if they are clones and no third
non-leaf vertex `w` is a clone of both `u` and `v` (`orchard2.tex`, Section 4). -/
def IsMaximalClonePair (N : PhylogeneticNetwork X V) (u v : N.NonLeaf) : Prop :=
  N.AreClones u v ∧ ∀ w : N.NonLeaf, w ≠ u → w ≠ v → ¬ (N.AreClones u w ∧ N.AreClones v w)

/-- Characterization of `PhylogeneticNetwork.IsMaximalClonePair`. -/
@[simp] theorem isMaximalClonePair_iff (N : PhylogeneticNetwork X V) {u v : N.NonLeaf} :
    N.IsMaximalClonePair u v ↔
      N.AreClones u v ∧ ∀ w : N.NonLeaf, w ≠ u → w ≠ v → ¬ (N.AreClones u w ∧ N.AreClones v w) :=
  .rfl

/-- Definitional unfolding of `PhylogeneticNetwork.IsMaximalClonePair`. -/
theorem isMaximalClonePair_def (N : PhylogeneticNetwork X V) (u v : N.NonLeaf) :
    N.IsMaximalClonePair u v =
      (N.AreClones u v ∧
        ∀ w : N.NonLeaf, w ≠ u → w ≠ v → ¬ (N.AreClones u w ∧ N.AreClones v w)) :=
  propext N.isMaximalClonePair_iff

theorem IsMaximalClonePair.areClones {N : PhylogeneticNetwork X V} {u v : N.NonLeaf}
    (h : N.IsMaximalClonePair u v) : N.AreClones u v :=
  ((N.isMaximalClonePair_iff).mp h).1

theorem IsMaximalClonePair.symm {N : PhylogeneticNetwork X V} {u v : N.NonLeaf}
    (h : N.IsMaximalClonePair u v) : N.IsMaximalClonePair v u := by
  rw [N.isMaximalClonePair_iff] at h ⊢
  refine ⟨h.1.symm, fun w hwv hwu ⟨hvw, huw⟩ ↦ h.2 w hwu hwv ⟨huw, hvw⟩⟩

end

theorem areClones_map_iff {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    {π : N₁.NonLeaf ≃ N₂.NonLeaf}
    (hπ : ∀ (v : N₁.NonLeaf) (x : X), N₂.ancestralVec x (π v) = N₁.ancestralVec x v)
    (u v : N₁.NonLeaf) :
    N₂.AreClones (π u) (π v) ↔ N₁.AreClones u v := by
  simp only [PhylogeneticNetwork.areClones_iff, π.injective.ne_iff]
  refine ⟨fun ⟨hne, hv⟩ ↦ ⟨hne, fun x ↦ ?_⟩, fun ⟨hne, hv⟩ ↦ ⟨hne, fun x ↦ ?_⟩⟩
  · have hx := hv x
    rwa [hπ u x, hπ v x] at hx
  · rw [hπ u x, hπ v x, hv x]

theorem isMaximalClonePair_map_iff {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    {π : N₁.NonLeaf ≃ N₂.NonLeaf}
    (hπ : ∀ (v : N₁.NonLeaf) (x : X), N₂.ancestralVec x (π v) = N₁.ancestralVec x v)
    (u v : N₁.NonLeaf) :
    N₂.IsMaximalClonePair (π u) (π v) ↔ N₁.IsMaximalClonePair u v := by
  simp only [PhylogeneticNetwork.isMaximalClonePair_iff, areClones_map_iff hπ]
  refine ⟨fun ⟨huv, hmax⟩ ↦ ⟨huv, fun w hwu hwv h ↦ ?_⟩,
    fun ⟨huv, hmax⟩ ↦ ⟨huv, fun w' hw'u hw'v h ↦ ?_⟩⟩
  · exact hmax (π w) (π.injective.ne hwu) (π.injective.ne hwv)
      ⟨(areClones_map_iff hπ u w).mpr h.1, (areClones_map_iff hπ v w).mpr h.2⟩
  · have hwu : π.symm w' ≠ u := fun heq ↦ hw'u (π.symm_apply_eq.mp heq)
    have hwv : π.symm w' ≠ v := fun heq ↦ hw'v (π.symm_apply_eq.mp heq)
    have h' : N₂.AreClones (π u) (π (π.symm w')) ∧ N₂.AreClones (π v) (π (π.symm w')) := by
      simpa only [π.apply_symm_apply] using h
    exact hmax (π.symm w') hwu hwv
      ⟨(areClones_map_iff hπ u (π.symm w')).mp h'.1,
        (areClones_map_iff hπ v (π.symm w')).mp h'.2⟩

end PhylogeneticNetwork

end CloneDefinitions

section LemmaClones1

/-- Vertices in the same sink of `N` have identical path counts to every leaf `x : X`. -/
theorem pathCount_eq_of_sinkSetoid {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) {a b : V} (h : (sinkSetoid N).r a b) (x : X) :
    pathCount N.acyclic a (N.leaf x) = pathCount N.acyclic b (N.leaf x) := by
  rw [sinkSetoid_iff] at h
  induction h with
  | rel _ _ hab => exact pathCount_eq_of_isStackArc N ((stackArcRel_iff N).mp hab) x
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma pathCount_eq_of_isReticulation_adj {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) {k t : V} (hk : N.IsReticulation k)
    (hkt : N.digraph.Adj k t) (x : X) :
    pathCount N.acyclic k (N.leaf x) = pathCount N.acyclic t (N.leaf x) := by
  classical
  have hne : k ≠ N.leaf x := fun h ↦ hk.notMem_range_leaf ⟨x, h.symm⟩
  rw [pathCount_rec N.acyclic hne]
  have hch : Finset.univ.filter (fun z : V ↦ N.digraph.Adj k z) = {t} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [N.adj_iff_eq_retChild hk, ((N.adj_iff_eq_retChild hk).mp hkt).symm]
  rw [hch, Finset.sum_singleton]

/-- Sufficient direction of `Lemma clones1` (`orchard2.tex:291-299`) for any phylogenetic network:
vertices in the same sink, or a sink reticulation and a tree vertex adjacent from that sink, are
clones. -/
theorem clones1_of_sink_or_treeArc {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {u v : N.NonLeaf}
    (h : (u ≠ v ∧ (sinkSetoid N).r u.1 v.1) ∨
      (N.IsReticulation u.1 ∧ N.IsTreeVertex v.1 ∧
        ∃ k : V, (sinkSetoid N).r u.1 k ∧ N.digraph.Adj k v.1) ∨
      (N.IsReticulation v.1 ∧ N.IsTreeVertex u.1 ∧
        ∃ k : V, (sinkSetoid N).r v.1 k ∧ N.digraph.Adj k u.1)) :
    N.AreClones u v := by
  rw [N.areClones_iff]
  rcases h with ⟨hne, hr⟩ | ⟨hu, hv, k, huk, hkv⟩ | ⟨hv, hu, k, hvk, hku⟩
  · refine ⟨hne, fun x ↦ ?_⟩
    rw [N.ancestralVec_apply, N.ancestralVec_apply]
    exact pathCount_eq_of_sinkSetoid N hr x
  · refine ⟨fun heq ↦ hu.not_isTreeVertex (congrArg Subtype.val heq ▸ hv), fun x ↦ ?_⟩
    have hk : N.IsReticulation k := (sinkSetoid_isReticulation_iff N huk).mp hu
    rw [N.ancestralVec_apply, N.ancestralVec_apply]
    exact (pathCount_eq_of_sinkSetoid N huk x).trans
      (pathCount_eq_of_isReticulation_adj N hk hkv x)
  · refine ⟨fun heq ↦ hv.not_isTreeVertex (congrArg Subtype.val heq.symm ▸ hu), fun x ↦ ?_⟩
    have hk : N.IsReticulation k := (sinkSetoid_isReticulation_iff N hvk).mp hv
    rw [N.ancestralVec_apply, N.ancestralVec_apply]
    exact ((pathCount_eq_of_sinkSetoid N hvk x).trans
      (pathCount_eq_of_isReticulation_adj N hk hku x)).symm

private lemma pathCount_le_of_adj {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) {u c w : V} (huc : N.digraph.Adj u c) :
    pathCount N.acyclic c w ≤ pathCount N.acyclic u w := by
  classical
  by_cases huw : u = w
  · subst huw
    have hnot : ¬ ReflTransGen N.digraph.Adj c u := fun hcu ↦
      N.acyclic.not_transGen_self u (TransGen.head' huc hcu)
    rw [pathCount_eq_zero_of_not_reflTransGen _ hnot]
    exact Nat.zero_le _
  · rw [pathCount_rec N.acyclic huw]
    have hmem : c ∈ Finset.univ.filter (fun z : V ↦ N.digraph.Adj u z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩
    exact Finset.single_le_sum (f := fun z : V ↦ pathCount N.acyclic z w)
      (fun _ _ ↦ Nat.zero_le _) hmem

private lemma pathCount_le_of_reflTransGen {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : ReflTransGen N.digraph.Adj u v) (w : V) :
    pathCount N.acyclic v w ≤ pathCount N.acyclic u w := by
  induction huv with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (pathCount_le_of_adj N hbc).trans ih

private lemma reflTransGen_stackArc_of_forall_isReticulation {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) {u g : V} (hug : ReflTransGen N.digraph.Adj u g)
    (hret : ∀ w : V, ReflTransGen N.digraph.Adj u w → ReflTransGen N.digraph.Adj w g →
      N.IsReticulation w) :
    ReflTransGen (stackArcRel N) u g := by
  have haux : ∀ w : V, ReflTransGen N.digraph.Adj u w →
      ∀ hwg : ReflTransGen N.digraph.Adj w g, ReflTransGen (stackArcRel N) w g := by
    intro w huw hwg
    induction hwg using ReflTransGen.head_induction_on with
    | refl => exact ReflTransGen.refl
    | @head a c hac hcg ih =>
      have ha_ret := hret a huw (ReflTransGen.head hac hcg)
      have hc_ret := hret c (huw.tail hac) hcg
      have hstep : stackArcRel N a c :=
        (stackArcRel_iff N).mpr ((N.isStackArc_iff).mpr ⟨ha_ret, hc_ret, hac⟩)
      exact ReflTransGen.head hstep (ih (huw.tail hac))
  exact haux u ReflTransGen.refl hug

private lemma clones1_parent_of_unique_inDeg_le_one {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} (hcard : 1 < Fintype.card V) {a : X}
    (ht_a : N.IsTreeVertex (N.leafParent a))
    (huniq : ∀ w : N.NonLeaf, N.digraph.inDegree w.1 ≤ 1 →
      (∀ x : X, N.ancestralVec x w =
        N.ancestralVec x ⟨N.leafParent a, N.leafParent_notMem_range_leaf hcard a⟩) →
      w.1 = N.leafParent a)
    {u : N.NonLeaf} (hu_ne : u.1 ≠ N.leafParent a)
    (heq : ∀ x : X, N.ancestralVec x u =
      N.ancestralVec x ⟨N.leafParent a, N.leafParent_notMem_range_leaf hcard a⟩) :
    N.IsReticulation u.1 ∧ N.IsTreeVertex (N.leafParent a) ∧
      ∃ k : V, (sinkSetoid N).r u.1 k ∧ N.digraph.Adj k (N.leafParent a) := by
  have hpa_nl : N.leafParent a ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hcard a
  let paNL : N.NonLeaf := ⟨N.leafParent a, hpa_nl⟩
  let g := N.parent (N.leafParent a)
  have hga : N.digraph.Adj g (N.leafParent a) := N.parent_adj ((N.isTreeVertex_iff).mp ht_a).1
  have hua_pos : 0 < pathCount N.acyclic u.1 (N.leaf a) := by
    rw [← N.ancestralVec_apply, heq a, N.ancestralVec_apply]
    exact (pathCount_pos_iff_reflTransGen N.acyclic _ _).mpr
      (ReflTransGen.single (N.leafParent_adj hcard a))
  have hua : ReflTransGen N.digraph.Adj u.1 (N.leaf a) :=
    (pathCount_pos_iff_reflTransGen N.acyclic _ _).mp hua_pos
  have hupa : ReflTransGen N.digraph.Adj u.1 (N.leafParent a) := by
    rcases ReflTransGen.cases_tail hua with h1 | ⟨z, huz, hza⟩
    · exact absurd ⟨a, h1⟩ u.2
    · rwa [(N.adj_leaf_iff hcard).mp hza] at huz
  have hug : ReflTransGen N.digraph.Adj u.1 g := by
    rcases ReflTransGen.cases_tail hupa with h1 | ⟨z, huz, hzpa⟩
    · exact absurd h1.symm hu_ne
    · have hz_eq : z = g := N.eq_parent_of_adj ((N.isTreeVertex_iff).mp ht_a).1 hzpa
      exact hz_eq ▸ huz
  have hret : ∀ w : V, ReflTransGen N.digraph.Adj u.1 w → ReflTransGen N.digraph.Adj w g →
      N.IsReticulation w := by
    intro w huw hwg
    have hwpa : ReflTransGen N.digraph.Adj w (N.leafParent a) := hwg.tail hga
    have hwa_tr : TransGen N.digraph.Adj w (N.leaf a) :=
      TransGen.tail' hwpa (N.leafParent_adj hcard a)
    have hw_nl : w ∉ Set.range N.leaf := by
      rintro ⟨x, rfl⟩
      obtain ⟨c, hxc, _⟩ := TransGen.head'_iff.mp hwa_tr
      exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree x) c hxc
    have hvec_w : ∀ x : X, N.ancestralVec x ⟨w, hw_nl⟩ = N.ancestralVec x paNL := by
      intro x
      rw [N.ancestralVec_apply, N.ancestralVec_apply]
      have h1 := pathCount_le_of_reflTransGen N hwpa (N.leaf x)
      have h2 := pathCount_le_of_reflTransGen N huw (N.leaf x)
      have h3 : pathCount N.acyclic u.1 (N.leaf x) =
          pathCount N.acyclic (N.leafParent a) (N.leaf x) := by
        simpa only [N.ancestralVec_apply] using heq x
      exact le_antisymm (h2.trans h3.le) h1
    have hin_gt : 1 < N.digraph.inDegree w := by
      by_contra hle
      have hweq : w = N.leafParent a := huniq ⟨w, hw_nl⟩ (not_lt.mp hle) hvec_w
      have htr : TransGen N.digraph.Adj w (N.leafParent a) := TransGen.tail' hwg hga
      rw [← hweq] at htr
      exact N.acyclic.not_transGen_self w htr
    have hw_root : w ≠ N.root := fun h ↦ by
      have hr := N.root_inDegree
      rw [← h] at hr
      omega
    rcases N.internal_degree w hw_root hw_nl with ⟨hin1, _⟩ | hret_w
    · omega
    · exact (N.isReticulation_iff).mpr hret_w
  have hstack := reflTransGen_stackArc_of_forall_isReticulation N hug hret
  exact ⟨hret u.1 ReflTransGen.refl hug, ht_a, g, sinkSetoid_of_reflTransGen N hstack, hga⟩

private lemma clones1_cherry_parent {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b) {u : N.NonLeaf}
    (hu_ne : u.1 ≠ N.leafParent b)
    (heq : ∀ x : X, N.ancestralVec x u =
      N.ancestralVec x ⟨N.leafParent b,
        N.leafParent_notMem_range_leaf ((N.isCherry_iff).mp hc).2.1 b⟩) :
    N.IsReticulation u.1 ∧ N.IsTreeVertex (N.leafParent b) ∧
      ∃ k : V, (sinkSetoid N).r u.1 k ∧ N.digraph.Adj k (N.leafParent b) := by
  have hc' := (N.isCherry_iff).mp hc
  have hpa_eq : (⟨N.leafParent a, N.leafParent_notMem_range_leaf hc'.2.1 a⟩ : N.NonLeaf) =
      ⟨N.leafParent b, N.leafParent_notMem_range_leaf hc'.2.1 b⟩ := Subtype.ext hc'.2.2
  have hnr : N.leafParent a ≠ N.root := fun hroot ↦ by
    have hur := N.root_eq_of_forall_ancestralVec_eq hc'.2.1 (v := u) fun x ↦ by
      rw [heq x, ← hpa_eq]
      exact congrArg (fun q : N.NonLeaf ↦ N.ancestralVec x q)
        (Subtype.ext hroot : (⟨N.leafParent a, _⟩ : N.NonLeaf) =
          ⟨N.root, N.root_notMem_range_leaf_of_one_lt_card hc'.2.1⟩)
    exact hu_ne (hur.trans (hroot.symm.trans hc'.2.2))
  have ht_a : N.IsTreeVertex (N.leafParent a) := (hc.parent_root_or_tree).resolve_left hnr
  have hres := clones1_parent_of_unique_inDeg_le_one hc'.2.1 ht_a
    (fun w hin hw ↦ eq_leafParent_of_ancestralVec_eq_cherry hc hin hw)
    (hc'.2.2.symm ▸ hu_ne) (fun x ↦ hpa_eq.symm ▸ heq x)
  exact hc'.2.2 ▸ hres

private lemma clones1_retCherry_parent_a {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b) {u : N.NonLeaf}
    (hu_ne : u.1 ≠ N.leafParent a)
    (heq : ∀ x : X, N.ancestralVec x u =
      N.ancestralVec x ⟨N.leafParent a,
        N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 a⟩) :
    N.IsReticulation u.1 ∧ N.IsTreeVertex (N.leafParent a) ∧
      ∃ k : V, (sinkSetoid N).r u.1 k ∧ N.digraph.Adj k (N.leafParent a) :=
  clones1_parent_of_unique_inDeg_le_one ((N.isReticulatedCherry_iff).mp hr).2.1
    hr.parent_a_isTreeVertex (fun _ hin hw ↦ eq_leafParent_of_ancestralVec_eq_retCherry hr hin hw)
    hu_ne heq

private lemma clones1_retCherry_parent_b {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b) {u : N.NonLeaf}
    (heq : ∀ x : X, N.ancestralVec x u =
      N.ancestralVec x ⟨N.leafParent b,
        N.leafParent_notMem_range_leaf ((N.isReticulatedCherry_iff).mp hr).2.1 b⟩) :
    (sinkSetoid N).r u.1 (N.leafParent b) := by
  classical
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hret_pb : N.IsReticulation (N.leafParent b) := hr'.2.2.1
  have hpb_child : ∀ {w : V}, N.digraph.Adj (N.leafParent b) w ↔ w = N.leaf b := fun {w} ↦ by
    rw [N.adj_iff_eq_retChild hret_pb,
      ((N.adj_iff_eq_retChild hret_pb).mp (N.leafParent_adj hr'.2.1 b)).symm]
  have hpc_pb_b : pathCount N.acyclic (N.leafParent b) (N.leaf b) = 1 := by
    have hne : N.leafParent b ≠ N.leaf b := fun h ↦
      N.leafParent_notMem_range_leaf hr'.2.1 b ⟨b, h.symm⟩
    rw [pathCount_rec N.acyclic hne]
    have hch : Finset.univ.filter (fun z : V ↦ N.digraph.Adj (N.leafParent b) z) = {N.leaf b} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact hpb_child
    rw [hch, Finset.sum_singleton, pathCount_self]
  have hpc_pb_ne : ∀ {x : X}, x ≠ b → pathCount N.acyclic (N.leafParent b) (N.leaf x) = 0 := by
    intro x hxb
    refine pathCount_eq_zero_of_not_reflTransGen _ fun hreach ↦ ?_
    rcases ReflTransGen.cases_head hreach with h1 | ⟨z, hbz, hzx⟩
    · exact N.leafParent_notMem_range_leaf hr'.2.1 b ⟨x, h1.symm⟩
    · rw [hpb_child.mp hbz] at hzx
      rcases ReflTransGen.cases_head hzx with h2 | ⟨q, hbq, _⟩
      · exact hxb (N.leaf.injective h2).symm
      · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) q hbq
  have hub_pos : 0 < pathCount N.acyclic u.1 (N.leaf b) := by
    rw [← N.ancestralVec_apply, heq b, N.ancestralVec_apply, hpc_pb_b]
    omega
  have hub : ReflTransGen N.digraph.Adj u.1 (N.leaf b) :=
    (pathCount_pos_iff_reflTransGen N.acyclic _ _).mp hub_pos
  have hupb : ReflTransGen N.digraph.Adj u.1 (N.leafParent b) := by
    rcases ReflTransGen.cases_tail hub with h1 | ⟨z, huz, hzb⟩
    · exact absurd ⟨b, h1⟩ u.2
    · rwa [(N.adj_leaf_iff hr'.2.1).mp hzb] at huz
  have hret : ∀ w : V, ReflTransGen N.digraph.Adj u.1 w →
      ReflTransGen N.digraph.Adj w (N.leafParent b) → N.IsReticulation w := by
    intro w huw hwp
    by_cases hweq : w = N.leafParent b
    · exact hweq ▸ hret_pb
    · have hw_nl : w ∉ Set.range N.leaf := by
        rintro ⟨x, rfl⟩
        rcases ReflTransGen.cases_head hwp with h1 | ⟨c, hxc, _⟩
        · exact hweq h1
        · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree x) c hxc
      have hpc_w_eq : ∀ x : X,
          pathCount N.acyclic w (N.leaf x) = pathCount N.acyclic (N.leafParent b) (N.leaf x) := by
        intro x
        have h1 := pathCount_le_of_reflTransGen N hwp (N.leaf x)
        have h2 := pathCount_le_of_reflTransGen N huw (N.leaf x)
        have h3 : pathCount N.acyclic u.1 (N.leaf x) =
            pathCount N.acyclic (N.leafParent b) (N.leaf x) := by
          simpa only [N.ancestralVec_apply] using heq x
        omega
      by_contra hnret
      have hout : N.digraph.outDegree w = 2 := N.outDegree_eq_two_of_nonLeaf_not_ret hw_nl hnret
      rcases ReflTransGen.cases_head hwp with h1 | ⟨c₁, hwc₁, hc₁p⟩
      · exact hweq h1
      · let c₂ := N.otherChild w c₁
        have hc₂_ne : c₂ ≠ c₁ := N.otherChild_ne hout hwc₁
        have hwc₂ : N.digraph.Adj w c₂ := N.otherChild_adj hout hwc₁
        obtain ⟨ℓ, hc₂ℓ⟩ := N.exists_leaf_reflTransGen c₂
        have hℓb : ℓ = b := by
          by_contra hne
          have hpos : 0 < pathCount N.acyclic w (N.leaf ℓ) :=
            (pathCount_pos_iff_reflTransGen N.acyclic _ _).mpr (ReflTransGen.head hwc₂ hc₂ℓ)
          rw [hpc_w_eq ℓ, hpc_pb_ne hne] at hpos
          omega
        rw [hℓb] at hc₂ℓ
        have hpc1 : 0 < pathCount N.acyclic c₁ (N.leaf b) :=
          (pathCount_pos_iff_reflTransGen N.acyclic _ _).mpr
            (hc₁p.tail (N.leafParent_adj hr'.2.1 b))
        have hpc2 : 0 < pathCount N.acyclic c₂ (N.leaf b) :=
          (pathCount_pos_iff_reflTransGen N.acyclic _ _).mpr hc₂ℓ
        have hw_ne_b : w ≠ N.leaf b := fun h ↦ hw_nl ⟨b, h.symm⟩
        have hsub : ({c₁, c₂} : Finset V) ⊆
            Finset.univ.filter (fun z : V ↦ N.digraph.Adj w z) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with rfl | rfl <;> assumption
        have hsum_eq : ∑ z ∈ ({c₁, c₂} : Finset V), pathCount N.acyclic z (N.leaf b) =
            pathCount N.acyclic c₁ (N.leaf b) + pathCount N.acyclic c₂ (N.leaf b) :=
          Finset.sum_pair hc₂_ne.symm
        have hsum : pathCount N.acyclic c₁ (N.leaf b) + pathCount N.acyclic c₂ (N.leaf b) ≤
            pathCount N.acyclic w (N.leaf b) := by
          rw [← hsum_eq, pathCount_rec N.acyclic hw_ne_b]
          exact Finset.sum_le_sum_of_subset hsub
        rw [hpc_w_eq b, hpc_pb_b] at hsum
        omega
  exact sinkSetoid_of_reflTransGen N (reflTransGen_stackArc_of_forall_isReticulation N hupb hret)

private lemma sinkSetoid_of_reduceCherry {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    {x y : ReduceCherryVerts N b}
    (h : (@sinkSetoid (EraseLeaf X b) (ReduceCherryVerts N b)
      (by classical exact inferInstance) (reduceCherry N hc)).r x y) :
    (sinkSetoid N).r x.1 y.1 := by
  classical
  rw [sinkSetoid_iff] at h
  induction h with
  | rel c d hcd =>
    rw [stackArcRel_iff, PhylogeneticNetwork.isStackArc_iff] at hcd
    have hc_ret := (reduceCherry_isReticulation_iff N hc c).mp hcd.1
    have hd_ret := (reduceCherry_isReticulation_iff N hc d).mp hcd.2.1
    rw [reduceCherry_adj_iff] at hcd
    rcases hcd.2.2 with h_old | ⟨_, _, ha⟩
    · exact sinkSetoid_of_isStackArc N ((N.isStackArc_iff).mpr ⟨hc_ret, hd_ret, h_old⟩)
    · exact absurd ⟨a, ha.symm⟩ hd_ret.notMem_range_leaf
  | refl => exact sinkSetoid_refl N _
  | symm _ _ _ ih => exact sinkSetoid_symm N ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact sinkSetoid_trans N ih₁ ih₂

private lemma sinkSetoid_of_cutReticulatedCherry {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    {x y : CutCherryVerts N a b}
    (h : (@sinkSetoid X (CutCherryVerts N a b)
      (by classical exact inferInstance) (cutReticulatedCherry N hr)).r x y) :
    (sinkSetoid N).r x.1 y.1 := by
  classical
  rw [sinkSetoid_iff] at h
  induction h with
  | rel c d hcd =>
    rw [stackArcRel_iff, PhylogeneticNetwork.isStackArc_iff] at hcd
    have hc_ret := (cutReticulatedCherry_isReticulation_iff N hr c).mp hcd.1
    have hd_ret := (cutReticulatedCherry_isReticulation_iff N hr d).mp hcd.2.1
    rw [cutReticulatedCherry_adj_iff] at hcd
    rcases hcd.2.2 with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
    · exact sinkSetoid_of_isStackArc N ((N.isStackArc_iff).mpr ⟨hc_ret, hd_ret, h_old⟩)
    · exact absurd ⟨a, ha.symm⟩ hd_ret.notMem_range_leaf
    · exact absurd ⟨b, hb.symm⟩ hd_ret.notMem_range_leaf
  | refl => exact sinkSetoid_refl N _
  | symm _ _ _ ih => exact sinkSetoid_symm N ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact sinkSetoid_trans N ih₁ ih₂

private lemma clones1_mp_aux :
    ∀ n : ℕ, ∀ {X : Type u} {V : Type v} [Fintype V]
      {N : PhylogeneticNetwork X V}, Fintype.card V = n → N.IsOrchard →
      ∀ {u v : N.NonLeaf}, N.AreClones u v →
        (u ≠ v ∧ (sinkSetoid N).r u.1 v.1) ∨
        (N.IsReticulation u.1 ∧ N.IsTreeVertex v.1 ∧
          ∃ k : V, (sinkSetoid N).r u.1 k ∧ N.digraph.Adj k v.1) ∨
        (N.IsReticulation v.1 ∧ N.IsTreeVertex u.1 ∧
          ∃ k : V, (sinkSetoid N).r v.1 k ∧ N.digraph.Adj k u.1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X V _ N hcard ho u v huv
    classical
    by_cases h1 : Fintype.card V ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
      obtain ⟨x₀⟩ := N.nonempty_leaves
      exact False.elim (u.2 ⟨x₀, Subsingleton.elim _ _⟩)
    · have hgt : 1 < Fintype.card V := Nat.lt_of_not_ge h1
      rcases (N.hasReduciblePair_iff).mp (ho.exists_reduciblePair_of_one_lt_card hgt) with
          ⟨a, b, hc⟩ | ⟨a, b, hr⟩
      · by_cases hup : u.1 = N.leafParent b
        · have hv_ne : v.1 ≠ N.leafParent b := fun h ↦ huv.ne (Subtype.ext (hup.trans h.symm))
          refine Or.inr (Or.inr (hup ▸ clones1_cherry_parent hc hv_ne fun x ↦ ?_))
          rw [← huv.ancestralVec_eq x]; exact congrArg _ (Subtype.ext hup)
        · by_cases hvp : v.1 = N.leafParent b
          · refine Or.inr (Or.inl (hvp ▸ clones1_cherry_parent hc hup fun x ↦ ?_))
            rw [huv.ancestralVec_eq x]; exact congrArg _ (Subtype.ext hvp)
          · let N' := reduceCherry N hc
            have hu_rc : u.1 ≠ N.leaf b ∧ u.1 ≠ N.leafParent b :=
              ⟨fun h ↦ u.2 ⟨b, h.symm⟩, hup⟩
            have hv_rc : v.1 ≠ N.leaf b ∧ v.1 ≠ N.leafParent b :=
              ⟨fun h ↦ v.2 ⟨b, h.symm⟩, hvp⟩
            let u' : N'.NonLeaf := ⟨⟨u.1, hu_rc⟩, fun ⟨x, hx⟩ ↦
              u.2 ⟨x.1, (reduceCherry_leaf_val N hc x).symm.trans (congrArg Subtype.val hx)⟩⟩
            let v' : N'.NonLeaf := ⟨⟨v.1, hv_rc⟩, fun ⟨x, hx⟩ ↦
              v.2 ⟨x.1, (reduceCherry_leaf_val N hc x).symm.trans (congrArg Subtype.val hx)⟩⟩
            have huv' : N'.AreClones u' v' := (N'.areClones_iff).mpr
              ⟨fun heq ↦ huv.ne (Subtype.ext (congrArg (fun q : N'.NonLeaf ↦ q.1.1) heq)),
               fun x ↦ by
                 rw [N'.ancestralVec_apply, N'.ancestralVec_apply,
                   reduceCherry_pathCount_eq N hc u'.1 x,
                   reduceCherry_pathCount_eq N hc v'.1 x]
                 simpa only [N.ancestralVec_apply] using huv.ancestralVec_eq x.1⟩
            have hlt : @Fintype.card (ReduceCherryVerts N b)
                (by classical exact inferInstance) < n := hcard ▸ reduceCherry_card_lt N
            rcases ih _ hlt rfl (ho.of_reduceCherry hc) huv' with
                ⟨_, hr'⟩ | ⟨hu_ret, hv_tr, k', huk', hkv'⟩ | ⟨hv_ret, hu_tr, k', hvk', hku'⟩
            · exact Or.inl ⟨huv.ne, sinkSetoid_of_reduceCherry hc hr'⟩
            · refine Or.inr (Or.inl ⟨(reduceCherry_isReticulation_iff N hc u'.1).mp hu_ret, ?_,
                  k'.1, sinkSetoid_of_reduceCherry hc huk', ?_⟩)
              · rw [N.isTreeVertex_iff,
                  ← reduceCherry_inDegree_eq_of_notMem_range_leaf N hc v'.1 v.2,
                  ← reduceCherry_outDegree_eq N hc v'.1]
                exact (N'.isTreeVertex_iff).mp hv_tr
              · rw [reduceCherry_adj_iff] at hkv'
                exact hkv'.resolve_right (fun ⟨_, _, h⟩ ↦ v.2 ⟨a, h.symm⟩)
            · refine Or.inr (Or.inr ⟨(reduceCherry_isReticulation_iff N hc v'.1).mp hv_ret, ?_,
                  k'.1, sinkSetoid_of_reduceCherry hc hvk', ?_⟩)
              · rw [N.isTreeVertex_iff,
                  ← reduceCherry_inDegree_eq_of_notMem_range_leaf N hc u'.1 u.2,
                  ← reduceCherry_outDegree_eq N hc u'.1]
                exact (N'.isTreeVertex_iff).mp hu_tr
              · rw [reduceCherry_adj_iff] at hku'
                exact hku'.resolve_right (fun ⟨_, _, h⟩ ↦ u.2 ⟨a, h.symm⟩)
      · by_cases hupa : u.1 = N.leafParent a
        · have hv_ne : v.1 ≠ N.leafParent a := fun h ↦ huv.ne (Subtype.ext (hupa.trans h.symm))
          refine Or.inr (Or.inr (hupa ▸ clones1_retCherry_parent_a hr hv_ne fun x ↦ ?_))
          rw [← huv.ancestralVec_eq x]; exact congrArg _ (Subtype.ext hupa)
        · by_cases hvpa : v.1 = N.leafParent a
          · refine Or.inr (Or.inl (hvpa ▸ clones1_retCherry_parent_a hr hupa fun x ↦ ?_))
            rw [huv.ancestralVec_eq x]; exact congrArg _ (Subtype.ext hvpa)
          · by_cases hupb : u.1 = N.leafParent b
            · refine Or.inl ⟨huv.ne, sinkSetoid_symm N
                  (hupb ▸ clones1_retCherry_parent_b hr fun x ↦ ?_)⟩
              rw [← huv.ancestralVec_eq x]; exact congrArg _ (Subtype.ext hupb)
            · by_cases hvpb : v.1 = N.leafParent b
              · refine Or.inl ⟨huv.ne, hvpb ▸ clones1_retCherry_parent_b hr fun x ↦ ?_⟩
                rw [huv.ancestralVec_eq x]; exact congrArg _ (Subtype.ext hvpb)
              · let N' := cutReticulatedCherry N hr
                have hu_cut : u.1 ≠ N.leafParent a ∧
                    (N.digraph.inDegree (N.leafParent b) = 2 → u.1 ≠ N.leafParent b) :=
                  ⟨hupa, fun _ ↦ hupb⟩
                have hv_cut : v.1 ≠ N.leafParent a ∧
                    (N.digraph.inDegree (N.leafParent b) = 2 → v.1 ≠ N.leafParent b) :=
                  ⟨hvpa, fun _ ↦ hvpb⟩
                let u' : N'.NonLeaf := ⟨⟨u.1, hu_cut⟩, by
                  rintro ⟨x, hx⟩
                  exact u.2 ⟨x, (cutReticulatedCherry_leaf_val N hr x).symm.trans
                    (congrArg Subtype.val hx)⟩⟩
                let v' : N'.NonLeaf := ⟨⟨v.1, hv_cut⟩, by
                  rintro ⟨x, hx⟩
                  exact v.2 ⟨x, (cutReticulatedCherry_leaf_val N hr x).symm.trans
                    (congrArg Subtype.val hx)⟩⟩
                have huv' : N'.AreClones u' v' := by
                  rw [N'.areClones_iff]
                  refine ⟨fun heq ↦ huv.ne (Subtype.ext
                      (congrArg (fun q : N'.NonLeaf ↦ q.1.1) heq)), fun x ↦ ?_⟩
                  by_cases hxb : x = b
                  · rcases hxb with rfl
                    have hu_b : pathCount N'.acyclic u'.1 (N'.leaf x) +
                        pathCount N.acyclic u.1 (N.leaf a) = pathCount N.acyclic u.1 (N.leaf x) :=
                      cutReticulatedCherry_pathCount_b_of_notMem_range_leaf N hr u'.1 u.2
                    have hv_b : pathCount N'.acyclic v'.1 (N'.leaf x) +
                        pathCount N.acyclic v.1 (N.leaf a) = pathCount N.acyclic v.1 (N.leaf x) :=
                      cutReticulatedCherry_pathCount_b_of_notMem_range_leaf N hr v'.1 v.2
                    have ha_eq : pathCount N.acyclic u.1 (N.leaf a) =
                        pathCount N.acyclic v.1 (N.leaf a) := by
                      simpa only [N.ancestralVec_apply] using huv.ancestralVec_eq a
                    have hb_eq : pathCount N.acyclic u.1 (N.leaf x) =
                        pathCount N.acyclic v.1 (N.leaf x) := by
                      simpa only [N.ancestralVec_apply] using huv.ancestralVec_eq x
                    rw [N'.ancestralVec_apply, N'.ancestralVec_apply]
                    omega
                  · rw [N'.ancestralVec_apply, N'.ancestralVec_apply,
                      cutReticulatedCherry_pathCount_ne N hr u'.1 hxb,
                      cutReticulatedCherry_pathCount_ne N hr v'.1 hxb]
                    simpa only [N.ancestralVec_apply] using huv.ancestralVec_eq x
                have hlt : @Fintype.card (CutCherryVerts N a b)
                    (by classical exact inferInstance) < n :=
                  hcard ▸ cutReticulatedCherry_card_lt N
                rcases ih _ hlt rfl (ho.of_cutReticulatedCherry hr) huv' with
                    ⟨_, hr_cut⟩ | ⟨hu_ret, hv_tr, k', huk', hkv'⟩ |
                    ⟨hv_ret, hu_tr, k', hvk', hku'⟩
                · exact Or.inl ⟨huv.ne, sinkSetoid_of_cutReticulatedCherry hr hr_cut⟩
                · refine Or.inr (Or.inl ⟨(cutReticulatedCherry_isReticulation_iff N hr u'.1).mp
                      hu_ret, ?_, k'.1, sinkSetoid_of_cutReticulatedCherry hr huk', ?_⟩)
                  · rw [N.isTreeVertex_iff,
                      ← cutReticulatedCherry_inDegree_eq_of_ne N hr v'.1 hvpb v.2,
                      ← cutReticulatedCherry_outDegree_eq N hr v'.1]
                    exact (N'.isTreeVertex_iff).mp hv_tr
                  · rw [cutReticulatedCherry_adj_iff] at hkv'
                    rcases hkv' with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
                    · exact h_old
                    · exact absurd ⟨a, ha.symm⟩ v.2
                    · exact absurd ⟨b, hb.symm⟩ v.2
                · refine Or.inr (Or.inr ⟨(cutReticulatedCherry_isReticulation_iff N hr v'.1).mp
                      hv_ret, ?_, k'.1, sinkSetoid_of_cutReticulatedCherry hr hvk', ?_⟩)
                  · rw [N.isTreeVertex_iff,
                      ← cutReticulatedCherry_inDegree_eq_of_ne N hr u'.1 hupb u.2,
                      ← cutReticulatedCherry_outDegree_eq N hr u'.1]
                    exact (N'.isTreeVertex_iff).mp hu_tr
                  · rw [cutReticulatedCherry_adj_iff] at hku'
                    rcases hku' with h_old | ⟨_, ha⟩ | ⟨_, _, hb⟩
                    · exact h_old
                    · exact absurd ⟨a, ha.symm⟩ u.2
                    · exact absurd ⟨b, hb.symm⟩ u.2

/-- **`Lemma clones1`** (`orchard2.tex:291-299`): in an orchard network `N`, two non-leaf vertices
`u` and `v` are clones if and only if either they are distinct vertices in the same sink, or one
is a reticulation in a sink with an arc from that sink to the other (a tree vertex). -/
theorem clones1 {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (ho : N.IsOrchard) (u v : N.NonLeaf) :
    N.AreClones u v ↔
      (u ≠ v ∧ (sinkSetoid N).r u.1 v.1) ∨
      (N.IsReticulation u.1 ∧ N.IsTreeVertex v.1 ∧
        ∃ k : V, (sinkSetoid N).r u.1 k ∧ N.digraph.Adj k v.1) ∨
      (N.IsReticulation v.1 ∧ N.IsTreeVertex u.1 ∧
        ∃ k : V, (sinkSetoid N).r v.1 k ∧ N.digraph.Adj k u.1) :=
  ⟨fun huv ↦ clones1_mp_aux (Fintype.card V) rfl ho huv, clones1_of_sink_or_treeArc⟩

end LemmaClones1

section CorollariesClones2AndMaximal

/-- **`Corollary clones2`** (`orchard2.tex:322-325`): if an orchard network `N` has three pairwise
distinct non-leaf vertices that are pairwise clones, then `N` is not stack-free and at least two
of them lie in the same sink. -/
theorem clones2 {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (ho : N.IsOrchard) {v₁ v₂ v₃ : N.NonLeaf}
    (h₁₂ : N.AreClones v₁ v₂) (h₁₃ : N.AreClones v₁ v₃) (h₂₃ : N.AreClones v₂ v₃) :
    ¬ N.IsStackFree ∧
      ((sinkSetoid N).r v₁.1 v₂.1 ∨ (sinkSetoid N).r v₁.1 v₃.1 ∨ (sinkSetoid N).r v₂.1 v₃.1) := by
  have hs : (sinkSetoid N).r v₁.1 v₂.1 ∨ (sinkSetoid N).r v₁.1 v₃.1 ∨
      (sinkSetoid N).r v₂.1 v₃.1 := by
    by_contra hnot
    simp only [not_or] at hnot
    rcases (clones1 ho v₁ v₂).mp h₁₂ with ⟨_, h⟩ | ⟨hr₁, ht₂, _⟩ | ⟨hr₂, ht₁, _⟩
    · exact hnot.1 h
    · rcases (clones1 ho v₁ v₃).mp h₁₃ with ⟨_, h⟩ | ⟨_, ht₃, _⟩ | ⟨hr₃, ht₁, _⟩
      · exact hnot.2.1 h
      · rcases (clones1 ho v₂ v₃).mp h₂₃ with ⟨_, h⟩ | ⟨hr₂, _, _⟩ | ⟨hr₃, _, _⟩
        · exact hnot.2.2 h
        · exact hr₂.not_isTreeVertex ht₂
        · exact hr₃.not_isTreeVertex ht₃
      · exact hr₁.not_isTreeVertex ht₁
    · rcases (clones1 ho v₁ v₃).mp h₁₃ with ⟨_, h⟩ | ⟨hr₁, _, _⟩ | ⟨hr₃, _, _⟩
      · exact hnot.2.1 h
      · exact hr₁.not_isTreeVertex ht₁
      · rcases (clones1 ho v₂ v₃).mp h₂₃ with ⟨_, h⟩ | ⟨_, ht₃, _⟩ | ⟨_, ht₂, _⟩
        · exact hnot.2.2 h
        · exact hr₃.not_isTreeVertex ht₃
        · exact hr₂.not_isTreeVertex ht₂
  refine ⟨fun hsf ↦ ?_, hs⟩
  have hsf' := (isStackFree_iff_sinkSetoid_eq N).mp hsf
  rcases hs with h | h | h
  · exact h₁₂.ne (Subtype.ext (hsf' _ _ h))
  · exact h₁₃.ne (Subtype.ext (hsf' _ _ h))
  · exact h₂₃.ne (Subtype.ext (hsf' _ _ h))

private lemma ancestralVec_eq_unique_leaf_of_maximal_ret {X : Type u} {V : Type v} [Fintype V]
    {N : PhylogeneticNetwork X V} (ho : N.IsOrchard) {u v : N.NonLeaf}
    (hmax : N.IsMaximalClonePair u v) (hu : N.IsReticulation u.1) (hv : N.IsReticulation v.1) :
    ∃ ℓ : X, (∀ w : N.NonLeaf, (w = u ∨ w = v) →
      N.ancestralVec ℓ w = 1 ∧ ∀ x : X, x ≠ ℓ → N.ancestralVec x w = 0) := by
  classical
  have huv_sink : (sinkSetoid N).r u.1 v.1 := by
    rcases (clones1 ho u v).mp hmax.areClones with ⟨_, h⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
    · exact h
    · exact False.elim (hv.not_isTreeVertex ht)
    · exact False.elim (hu.not_isTreeVertex ht)
  let b := sinkBottom N u.1
  have hb_ret : N.IsReticulation b := (sinkBottom_isReticulation_iff N u.1).mpr hu
  have hub : (sinkSetoid N).r u.1 b := sinkBottom_mem_class N u.1
  have hvb : (sinkSetoid N).r v.1 b := sinkSetoid_trans N (sinkSetoid_symm N huv_sink) hub
  let c := N.retChild b
  have hbc : N.digraph.Adj b c := N.retChild_adj hb_ret
  have hc_nret : ¬ N.IsReticulation c := sinkBottom_not_isReticulation_retChild N hu
  have hc_leaf : c ∈ Set.range N.leaf := by
    by_contra hnl
    let cNL : N.NonLeaf := ⟨c, hnl⟩
    have hcu : cNL ≠ u := fun h ↦
      hc_nret ((show u.1 = c from (congrArg Subtype.val h).symm) ▸ hu)
    have hcv : cNL ≠ v := fun h ↦
      hc_nret ((show v.1 = c from (congrArg Subtype.val h).symm) ▸ hv)
    have hct : N.IsTreeVertex c := by
      have hc_root : c ≠ N.root := fun h ↦ by
        have hpos : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨b, h ▸ hbc⟩
        have hr := N.root_inDegree
        omega
      rcases N.internal_degree c hc_root hnl with ht | hret
      · exact (N.isTreeVertex_iff).mpr ht
      · exact absurd ((N.isReticulation_iff).mpr hret) hc_nret
    have huc : N.AreClones u cNL :=
      clones1_of_sink_or_treeArc (Or.inr (Or.inl ⟨hu, hct, b, hub, hbc⟩))
    have hvc : N.AreClones v cNL :=
      clones1_of_sink_or_treeArc (Or.inr (Or.inl ⟨hv, hct, b, hvb, hbc⟩))
    exact hmax.2 cNL hcu hcv ⟨huc, hvc⟩
  rcases hc_leaf with ⟨ℓ, hℓ⟩
  refine ⟨ℓ, fun w hw ↦ ?_⟩
  have hwb : (sinkSetoid N).r w.1 b := by
    rcases hw with rfl | rfl <;> assumption
  have hpc_b : ∀ x : X, pathCount N.acyclic b (N.leaf x) = if x = ℓ then 1 else 0 := fun x ↦ by
    by_cases hxℓ : x = ℓ
    · rcases hxℓ with rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hne : b ≠ N.leaf x := fun h ↦ hb_ret.notMem_range_leaf ⟨x, h.symm⟩
      rw [pathCount_rec N.acyclic hne]
      have hch : Finset.univ.filter (fun z : V ↦ N.digraph.Adj b z) = {N.leaf x} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hc_eq : N.retChild b = c := rfl
        rw [N.adj_iff_eq_retChild hb_ret, hc_eq, ← hℓ]
      rw [hch, Finset.sum_singleton, pathCount_self]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxℓ)]
      refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
      rcases ReflTransGen.cases_head hr with h1 | ⟨z, hbz, hzx⟩
      · exact hb_ret.notMem_range_leaf ⟨x, h1.symm⟩
      · have hz_eq : z = N.leaf ℓ := ((N.adj_iff_eq_retChild hb_ret).mp hbz).trans hℓ.symm
        rw [hz_eq] at hzx
        rcases ReflTransGen.cases_head hzx with h2 | ⟨q, hℓq, _⟩
        · exact hxℓ (N.leaf.injective h2).symm
        · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree ℓ) q hℓq
  refine ⟨?_, fun x hxℓ ↦ ?_⟩
  · rw [N.ancestralVec_apply, pathCount_eq_of_sinkSetoid N hwb ℓ, hpc_b ℓ]
    simp
  · rw [N.ancestralVec_apply, pathCount_eq_of_sinkSetoid N hwb x, hpc_b x]
    simp [hxℓ]

/-- A non-leaf vertex of out-degree `2` that reaches only leaf `ℓ` has at least `2` paths to `ℓ`. -/
theorem two_le_ancestralVec_of_outDegree_two_only_leaf {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {t : N.NonLeaf} (hout : N.digraph.outDegree t.1 = 2) {ℓ : X}
    (honly : ∀ x : X, x ≠ ℓ → N.ancestralVec x t = 0) :
    2 ≤ N.ancestralVec ℓ t := by
  classical
  obtain ⟨c₁, htc₁⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 < N.digraph.outDegree t.1)
  let c₂ := N.otherChild t.1 c₁
  have hc₂_ne : c₂ ≠ c₁ := N.otherChild_ne hout htc₁
  have htc₂ : N.digraph.Adj t.1 c₂ := N.otherChild_adj hout htc₁
  obtain ⟨x₁, hx₁⟩ := N.exists_leaf_reflTransGen c₁
  obtain ⟨x₂, hx₂⟩ := N.exists_leaf_reflTransGen c₂
  have hx₁_eq : x₁ = ℓ := by
    by_contra hne
    have hpos : 0 < N.ancestralVec x₁ t := by
      rw [N.ancestralVec_apply, pathCount_pos_iff_reflTransGen]
      exact ReflTransGen.head htc₁ hx₁
    rw [honly x₁ hne] at hpos
    omega
  have hx₂_eq : x₂ = ℓ := by
    by_contra hne
    have hpos : 0 < N.ancestralVec x₂ t := by
      rw [N.ancestralVec_apply, pathCount_pos_iff_reflTransGen]
      exact ReflTransGen.head htc₂ hx₂
    rw [honly x₂ hne] at hpos
    omega
  rw [hx₁_eq] at hx₁
  rw [hx₂_eq] at hx₂
  have h1 : 0 < pathCount N.acyclic c₁ (N.leaf ℓ) :=
    (pathCount_pos_iff_reflTransGen N.acyclic _ _).mpr hx₁
  have h2 : 0 < pathCount N.acyclic c₂ (N.leaf ℓ) :=
    (pathCount_pos_iff_reflTransGen N.acyclic _ _).mpr hx₂
  have hne_t : t.1 ≠ N.leaf ℓ := fun h ↦ t.2 ⟨ℓ, h.symm⟩
  have hsub : ({c₁, c₂} : Finset V) ⊆
      Finset.univ.filter (fun z : V ↦ N.digraph.Adj t.1 z) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl <;> assumption
  have hsum_eq : ∑ z ∈ ({c₁, c₂} : Finset V), pathCount N.acyclic z (N.leaf ℓ) =
      pathCount N.acyclic c₁ (N.leaf ℓ) + pathCount N.acyclic c₂ (N.leaf ℓ) :=
    Finset.sum_pair hc₂_ne.symm
  have hsum : pathCount N.acyclic c₁ (N.leaf ℓ) + pathCount N.acyclic c₂ (N.leaf ℓ) ≤
      N.ancestralVec ℓ t := by
    rw [← hsum_eq, N.ancestralVec_apply, pathCount_rec N.acyclic hne_t]
    exact Finset.sum_le_sum_of_subset hsub
  omega

private lemma maximal_mp {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂}
    (ho : N.IsOrchard) (ho' : N'.IsOrchard)
    {π : N.NonLeaf ≃ N'.NonLeaf}
    (hπ : ∀ (v : N.NonLeaf) (x : X), N'.ancestralVec x (π v) = N.ancestralVec x v)
    {u v : N.NonLeaf} (hmax : N.IsMaximalClonePair u v)
    (hu : N.IsReticulation u.1) (hv : N.IsReticulation v.1) :
    N'.IsReticulation (π u).1 ∧ N'.IsReticulation (π v).1 := by
  obtain ⟨ℓ, hℓ⟩ := ancestralVec_eq_unique_leaf_of_maximal_ret ho hmax hu hv
  have hcl' : N'.AreClones (π u) (π v) := (PhylogeneticNetwork.areClones_map_iff hπ u v).mpr
    hmax.areClones
  rcases (clones1 ho' (π u) (π v)).mp hcl' with ⟨_, hr'⟩ | ⟨hu', hv', _⟩ | ⟨hv', hu', _⟩
  · rcases sinkSetoid_eq_or_isReticulation N' hr' with heq | hrets
    · exact False.elim (hcl'.ne (Subtype.ext heq))
    · exact hrets
  · have h2 := two_le_ancestralVec_of_outDegree_two_only_leaf ((N'.isTreeVertex_iff).mp hv').2
        fun x hxℓ ↦ by
      rw [hπ v x]
      exact (hℓ v (Or.inr rfl)).2 x hxℓ
    have h1 : N'.ancestralVec ℓ (π v) = 1 := by
      rw [hπ v ℓ]
      exact (hℓ v (Or.inr rfl)).1
    omega
  · have h2 := two_le_ancestralVec_of_outDegree_two_only_leaf ((N'.isTreeVertex_iff).mp hu').2
        fun x hxℓ ↦ by
      rw [hπ u x]
      exact (hℓ u (Or.inl rfl)).2 x hxℓ
    have h1 : N'.ancestralVec ℓ (π u) = 1 := by
      rw [hπ u ℓ]
      exact (hℓ u (Or.inl rfl)).1
    omega

/-- **`Corollary maximal`** (`orchard2.tex:329-332`): across an ancestral-profile bijection `π`
between two orchard networks, a maximal clone pair consists of two reticulations in `N` if and only
if its image consists of two reticulations in `N'`. -/
theorem maximal {X : Type u} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [Fintype V₂]
    {N : PhylogeneticNetwork X V₁} {N' : PhylogeneticNetwork X V₂}
    (ho : N.IsOrchard) (ho' : N'.IsOrchard)
    {π : N.NonLeaf ≃ N'.NonLeaf}
    (hπ : ∀ (v : N.NonLeaf) (x : X), N'.ancestralVec x (π v) = N.ancestralVec x v)
    {u v : N.NonLeaf} (hmax : N.IsMaximalClonePair u v) :
    (N.IsReticulation u.1 ∧ N.IsReticulation v.1) ↔
      (N'.IsReticulation (π u).1 ∧ N'.IsReticulation (π v).1) := by
  refine ⟨fun ⟨hu, hv⟩ ↦ maximal_mp ho ho' hπ hmax hu hv, fun ⟨hu', hv'⟩ ↦ ?_⟩
  have hπ' : ∀ (w' : N'.NonLeaf) (x : X), N.ancestralVec x (π.symm w') = N'.ancestralVec x w' :=
    fun w' x ↦ by
      have h := hπ (π.symm w') x
      rw [π.apply_symm_apply] at h
      exact h.symm
  have hmax' : N'.IsMaximalClonePair (π u) (π v) :=
    (PhylogeneticNetwork.isMaximalClonePair_map_iff hπ u v).mpr hmax
  have hres := maximal_mp ho' ho hπ' hmax' hu' hv'
  simpa only [π.symm_apply_apply] using hres

end CorollariesClones2AndMaximal

end

end Papers.arxiv_2012_00109
