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

public import Papers.arxiv_2012_00109.Sinks

/-!
# Stack-Arc Contraction and `Lemma lemo1`

This module formalizes single stack-arc contraction on orchard phylogenetic networks and proves
**`Lemma lemo1`** (`orchard2.tex:198-201`):

- `ContractVerts`, `contractStackArcAdj`, `contractStackArcDigraph`, and `contractStackArc`:
  deleting a stack arc `(u, v)` and identifying `u` into `v` produces a valid
  `PhylogeneticNetwork`.
- Structural API lemmas (`contractStackArc_adj_iff`, `contractStackArc_leaf_val`,
  `contractStackArc_root_val`, `contractStackArc_card_lt`, `contractStackArc_inDegree_*`,
  `contractStackArc_outDegree_eq`, `contractStackArc_isReticulation_iff`,
  `contractStackArc_leafParent_val`, `contractStackArc_parent_val`,
  `contractStackArc_isCherry_iff`, `contractStackArc_isReticulatedCherry_of`).
- **`Lemma lemo1`** (`lemo1`): contracting a stack arc of an orchard network preserves orchardness.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

universe u v

public section

section ContractStackArc

/-- Remaining vertex subtype after contracting stack arc `(u, v)` by deleting `u` and
identifying it into `v` (`orchard2.tex`, Section 2). -/
abbrev ContractVerts {X V : Type*} [Fintype V] (_N : PhylogeneticNetwork X V)
    (u _v : V) : Type _ :=
  {w : V // w ≠ u}

/-- Adjacency relation on `ContractVerts N u v` after contracting stack arc `(u, v)`: retains all
arcs between vertices `≠ u`, and redirects incoming arcs `(x, u)` to `(x, v)`. -/
def contractStackArcAdj {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V) (u v : V)
    (x y : ContractVerts N u v) : Prop :=
  N.digraph.Adj x.1 y.1 ∨ (y.1 = v ∧ N.digraph.Adj x.1 u)

/-- Digraph obtained from `N` by deleting stack arc `(u, v)` and identifying `u` into `v`. -/
def contractStackArcDigraph {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V) (u v : V) :
    Digraph (ContractVerts N u v) where
  Adj := contractStackArcAdj N u v

@[simp] theorem contractStackArcDigraph_adj {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) (u v : V) (x y : ContractVerts N u v) :
    (contractStackArcDigraph N u v).Adj x y ↔
      N.digraph.Adj x.1 y.1 ∨ (y.1 = v ∧ N.digraph.Adj x.1 u) := .rfl

private lemma contractStackArc_acyclic {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V)
    {u v : V} (huv : N.digraph.Adj u v) : (contractStackArcDigraph N u v).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro x hcyc
  have hstep : ∀ a b : ContractVerts N u v,
      (contractStackArcDigraph N u v).Adj a b → TransGen N.digraph.Adj a.1 b.1 := by
    intro a b hab
    rcases hab with h_old | ⟨hbv, hau⟩
    · exact TransGen.single h_old
    · rw [hbv]
      exact TransGen.tail (TransGen.single hau) huv
  have htrans : ∀ {w : ContractVerts N u v},
      TransGen (contractStackArcDigraph N u v).Adj x w → TransGen N.digraph.Adj x.1 w.1 := by
    intro w hw
    induction hw with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact TransGen.trans ih (hstep _ _ h)
  exact N.acyclic.not_transGen_self x.1 (htrans hcyc)

private lemma contractStackArc_degree_in {V : Type*} [Fintype V] {P : V → Prop}
    [Fintype {w : V // P w}] {D : Digraph V} {D' : Digraph {w : V // P w}} (w : {w : V // P w})
    (e : {z : V // D.Adj z w.1} ≃ {z : {w : V // P w} // D'.Adj z w}) :
    D'.inDegree w = D.inDegree w.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun z : {w : V // P w} ↦ D'.Adj z w).card =
      Fintype.card {z : {w : V // P w} // D'.Adj z w} := (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter fun z : V ↦ D.Adj z w.1).card =
      Fintype.card {z : V // D.Adj z w.1} := (Fintype.card_subtype _).symm
  rw [h1, h2, ← Fintype.card_congr e]

private lemma contractStackArc_degree_out {V : Type*} [Fintype V] {P : V → Prop}
    [Fintype {w : V // P w}] {D : Digraph V} {D' : Digraph {w : V // P w}} (w : {w : V // P w})
    (e : {z : V // D.Adj w.1 z} ≃ {z : {w : V // P w} // D'.Adj w z}) :
    D'.outDegree w = D.outDegree w.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  have h1 : (Finset.univ.filter fun z : {w : V // P w} ↦ D'.Adj w z).card =
      Fintype.card {z : {w : V // P w} // D'.Adj w z} := (Fintype.card_subtype _).symm
  have h2 : (Finset.univ.filter fun z : V ↦ D.Adj w.1 z).card =
      Fintype.card {z : V // D.Adj w.1 z} := (Fintype.card_subtype _).symm
  rw [h1, h2, ← Fintype.card_congr e]

private noncomputable def contractStackArcOutEquiv {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (w : ContractVerts N u v) :
    {z : V // N.digraph.Adj w.1 z} ≃
      {z : ContractVerts N u v // (contractStackArcDigraph N u v).Adj w z} := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hne_vu : v ≠ u := (N.acyclic.isLoopless.ne_of_adj huv'.2.2).symm
  let toFunW : {z : V // N.digraph.Adj w.1 z} →
      {z : ContractVerts N u v // (contractStackArcDigraph N u v).Adj w z} :=
    fun z ↦
      if hzu : z.1 = u then
        ⟨⟨v, hne_vu⟩, Or.inr ⟨rfl, by have hz := z.2; rwa [hzu] at hz⟩⟩
      else
        ⟨⟨z.1, hzu⟩, Or.inl z.2⟩
  let invFunW : {z : ContractVerts N u v // (contractStackArcDigraph N u v).Adj w z} →
      {z : V // N.digraph.Adj w.1 z} :=
    fun z ↦
      if hzv : z.1.1 = v ∧ N.digraph.Adj w.1 u then
        ⟨u, hzv.2⟩
      else
        ⟨z.1.1, by
          rcases z.2 with h_old | ⟨hz1, hwu⟩
          · exact h_old
          · exact absurd ⟨hz1, hwu⟩ hzv⟩
  refine
    { toFun := toFunW
      invFun := invFunW
      left_inv := fun ⟨z, hwz⟩ ↦ Subtype.ext (by
        dsimp only [toFunW, invFunW]
        by_cases hzu : z = u
        · subst hzu
          simp [hwz]
        · have hnot : ¬ (z = v ∧ N.digraph.Adj w.1 u) := fun ⟨hzv, hwu⟩ ↦
            not_adj_both_of_isStackArc ho huv w.1 ⟨hwu, hzv ▸ hwz⟩
          simp [hzu, hnot])
      right_inv := fun ⟨z, hwz⟩ ↦ Subtype.ext (Subtype.ext (by
        dsimp only [toFunW, invFunW]
        by_cases hzv : z.1 = v ∧ N.digraph.Adj w.1 u
        · simp [hzv]
        · simp [hzv, z.2])) }

private lemma contractStackArcDigraph_inDegree_ne {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v)
    (w : ContractVerts N u v) (hwv : w.1 ≠ v)
    [Fintype (ContractVerts N u v)] :
    (contractStackArcDigraph N u v).inDegree w = N.digraph.inDegree w.1 := by
  have huv' := (N.isStackArc_iff).mp huv
  have h_adj_u_unique : ∀ z : V, N.digraph.Adj u z → z = v := fun z huz ↦
    ((N.adj_iff_eq_retChild huv'.1).mp huz).trans
      ((N.adj_iff_eq_retChild huv'.1).mp huv'.2.2).symm
  refine contractStackArc_degree_in (D := N.digraph) (D' := contractStackArcDigraph N u v) w ?_
  refine
    { toFun := fun ⟨z, hzw⟩ ↦
        ⟨⟨z, fun hzu ↦ hwv (h_adj_u_unique w.1 (hzu ▸ hzw))⟩, Or.inl hzw⟩
      invFun := fun ⟨z, hzw⟩ ↦
        ⟨z.1, by
          rcases hzw with h_old | ⟨hwv', _⟩
          · exact h_old
          · exact absurd hwv' hwv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma contractStackArcDigraph_inDegree_v {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (w : ContractVerts N u v) (hwv : w.1 = v)
    [Fintype (ContractVerts N u v)] :
    (contractStackArcDigraph N u v).inDegree w =
      (N.digraph.inDegree v - 1) + N.digraph.inDegree u := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  let S_in := {z : ContractVerts N u v // (contractStackArcDigraph N u v).Adj z w}
  let S_v := {z : V // z ≠ u ∧ N.digraph.Adj z v}
  let S_u := {z : V // N.digraph.Adj z u}
  have e : S_in ≃ S_v ⊕ S_u :=
    { toFun := fun ⟨z, hzw⟩ ↦
        if hzu : N.digraph.Adj z.1 u then
          Sum.inr ⟨z.1, hzu⟩
        else
          Sum.inl ⟨z.1, z.2, by
            rcases hzw with h_old | ⟨_, hzu'⟩
            · exact hwv ▸ h_old
            · exact absurd hzu' hzu⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨z, hzu, hzv⟩ => ⟨⟨z, hzu⟩, Or.inl (hwv ▸ hzv)⟩
        | Sum.inr ⟨z, hzu⟩ =>
          ⟨⟨z, N.acyclic.isLoopless.ne_of_adj hzu⟩, Or.inr ⟨hwv, hzu⟩⟩
      left_inv := fun ⟨z, hzw⟩ ↦ by
        by_cases hzu : N.digraph.Adj z.1 u <;> simp [hzu]
      right_inv := fun s ↦ match s with
        | Sum.inl ⟨z, hzu, hzv⟩ => by
          have hnot : ¬ N.digraph.Adj z u := fun ha ↦
            not_adj_both_of_isStackArc ho huv z ⟨ha, hzv⟩
          simp [hnot]
        | Sum.inr ⟨z, hzu⟩ => by simp [hzu] }
  have hcard_in : (contractStackArcDigraph N u v).inDegree w = Fintype.card S_in := by
    rw [Digraph.inDegree_eq_card_filter]
    exact (Fintype.card_subtype _).symm
  have hcard_v : Fintype.card S_v = N.digraph.inDegree v - 1 := by
    rw [Digraph.inDegree_eq_card_filter]
    have hmem : u ∈ Finset.univ.filter (fun z : V ↦ N.digraph.Adj z v) := by
      simpa using huv'.2.2
    rw [← Finset.card_erase_of_mem hmem]
    refine (Fintype.card_subtype _).trans (congrArg Finset.card ?_)
    ext z
    simp [Finset.mem_erase, Finset.mem_filter]
  have hcard_u : Fintype.card S_u = N.digraph.inDegree u := by
    rw [Digraph.inDegree_eq_card_filter]
    exact Fintype.card_subtype _
  rw [hcard_in, Fintype.card_congr e, Fintype.card_sum, hcard_v, hcard_u]

/-- The phylogenetic network obtained from an orchard network `N` by contracting a stack arc
`(u, v)` (`orchard2.tex`, Lemma `lemo1`). -/
noncomputable def contractStackArc {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard) :
    @PhylogeneticNetwork X (ContractVerts N u v) (by classical exact inferInstance) := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hne_uv : u ≠ v := N.acyclic.isLoopless.ne_of_adj huv'.2.2
  have hcard_V : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, hne_uv⟩
  let _inst : Fintype (ContractVerts N u v) := inferInstance
  let newRoot : ContractVerts N u v := ⟨N.root, huv'.1.ne_root.symm⟩
  let newLeaf : X ↪ ContractVerts N u v :=
    ⟨fun x ↦ ⟨N.leaf x, fun h ↦ huv'.1.notMem_range_leaf ⟨x, h⟩⟩,
      fun _ _ h ↦ N.leaf.injective (congrArg Subtype.val h)⟩
  have hgt1 : 1 < Fintype.card (ContractVerts N u v) :=
    Fintype.one_lt_card_iff.mpr ⟨newRoot, ⟨v, hne_uv.symm⟩,
      fun h ↦ huv'.2.1.ne_root (congrArg Subtype.val h).symm⟩
  have h_adj_u_unique : ∀ w : V, N.digraph.Adj u w → w = v := fun w huw ↦
    ((N.adj_iff_eq_retChild huv'.1).mp huw).trans
      ((N.adj_iff_eq_retChild huv'.1).mp huv'.2.2).symm
  refine
    { digraph := contractStackArcDigraph N u v
      leaf := newLeaf
      root := newRoot
      nonempty_leaves := N.nonempty_leaves
      acyclic := contractStackArc_acyclic N huv'.2.2
      root_inDegree := ?_
      root_outDegree := ?_
      leaf_inDegree := ?_
      leaf_outDegree := ?_
      internal_degree := ?_ }
  · rw [Digraph.inDegree_def, Set.ncard_eq_zero (s := _) (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    intro w hw
    rcases hw with h_old | ⟨hrv, _⟩
    · have hpos : 0 < N.digraph.inDegree N.root := Digraph.inDegree_pos_iff.mpr ⟨w.1, h_old⟩
      have hr := N.root_inDegree
      omega
    · exact huv'.2.1.ne_root (hrv.symm : v = N.root)
  · refine Or.inr ⟨?_, fun ⟨x, hx⟩ ↦
        N.root_notMem_range_leaf_of_one_lt_card hcard_V ⟨x, congrArg Subtype.val hx⟩⟩
    have hout_root : N.digraph.outDegree N.root = 2 := by
      rcases N.root_outDegree with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h1 (Nat.ne_of_gt hcard_V)
      · exact h2
    exact (contractStackArc_degree_out (D := N.digraph) (D' := contractStackArcDigraph N u v)
      newRoot (contractStackArcOutEquiv N huv ho newRoot)).trans hout_root
  · intro x
    rw [ite_eq_right_iff.mpr (fun h1 ↦ by omega)]
    have hin1 := N.leafParent_inDegree_eq_one hcard_V x
    refine (contractStackArc_degree_in (D := N.digraph) (D' := contractStackArcDigraph N u v)
      (newLeaf x) ?_).trans hin1
    refine
      { toFun := fun ⟨w, hwx⟩ ↦
          ⟨⟨w, fun hwu ↦ huv'.2.1.notMem_range_leaf
              ⟨x, (h_adj_u_unique (N.leaf x) (hwu ▸ hwx))⟩⟩,
            Or.inl hwx⟩
        invFun := fun ⟨w, hwx⟩ ↦
          ⟨w.1, by
            rcases hwx with h_old | ⟨hlv, _⟩
            · exact h_old
            · exact absurd ⟨x, hlv⟩ huv'.2.1.notMem_range_leaf⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · intro x
    have hout := N.leaf_outDegree x
    exact (contractStackArc_degree_out (D := N.digraph) (D' := contractStackArcDigraph N u v)
      (newLeaf x) (contractStackArcOutEquiv N huv ho (newLeaf x))).trans hout
  · intro w hw_root hw_leaf
    have hw_ne_rootN : w.1 ≠ N.root := fun h ↦ hw_root (Subtype.ext h)
    have hw_nlN : w.1 ∉ Set.range N.leaf := by
      rintro ⟨x, hx⟩
      exact hw_leaf ⟨x, Subtype.ext hx⟩
    have hout_eq : (contractStackArcDigraph N u v).outDegree w = N.digraph.outDegree w.1 :=
      contractStackArc_degree_out (D := N.digraph) (D' := contractStackArcDigraph N u v) w
        (contractStackArcOutEquiv N huv ho w)
    by_cases hwv : w.1 = v
    · have hret_v := (N.isReticulation_iff).mp (hwv ▸ huv'.2.1)
      have hret_u := (N.isReticulation_iff).mp huv'.1
      have hin_eq := contractStackArcDigraph_inDegree_v N huv ho w hwv
      rw [hout_eq, hret_v.2, hin_eq]
      exact Or.inr ⟨by omega, rfl⟩
    · have hin_eq := contractStackArcDigraph_inDegree_ne N huv w hwv
      rw [hin_eq, hout_eq]
      exact N.internal_degree w.1 hw_ne_rootN hw_nlN

theorem contractStackArc_digraph {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard) :
    @PhylogeneticNetwork.digraph X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) =
      contractStackArcDigraph N u v := by
  dsimp only [contractStackArc]

@[simp] theorem contractStackArc_adj_iff {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (x y : ContractVerts N u v) :
    (@PhylogeneticNetwork.digraph X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho)).Adj x y ↔
      N.digraph.Adj x.1 y.1 ∨ (y.1 = v ∧ N.digraph.Adj x.1 u) := by
  rw [contractStackArc_digraph]
  exact contractStackArcDigraph_adj N u v x y

@[simp] theorem contractStackArc_leaf_val {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (x : X) :
    ((@PhylogeneticNetwork.leaf X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho)) x).1 = N.leaf x := by
  dsimp only [contractStackArc]
  rfl

@[simp] theorem contractStackArc_root_val {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard) :
    (@PhylogeneticNetwork.root X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho)).1 = N.root := by
  dsimp only [contractStackArc]

theorem contractStackArc_card_add_one {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} :
    @Fintype.card (ContractVerts N u v) (by classical exact inferInstance) + 1 =
      Fintype.card V := by
  classical
  have h1 := Fintype.card_subtype_compl (fun w : V ↦ w = u)
  have hle : Fintype.card {w : V // w = u} ≤ Fintype.card V := Fintype.card_subtype_le _
  have hsing : Fintype.card {w : V // w = u} = 1 := Fintype.card_unique
  have hsub : @Fintype.card (ContractVerts N u v) (by classical exact inferInstance) =
      Fintype.card {w : V // ¬ (w = u)} := by
    convert rfl
  omega

theorem contractStackArc_card_lt {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} :
    @Fintype.card (ContractVerts N u v) (by classical exact inferInstance) <
      Fintype.card V := by
  have := @contractStackArc_card_add_one X V _ N u v
  omega

theorem contractStackArc_one_lt_card {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) :
    1 < @Fintype.card (ContractVerts N u v) (by classical exact inferInstance) := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hne : u ≠ v := N.acyclic.isLoopless.ne_of_adj huv'.2.2
  exact Fintype.one_lt_card_iff.mpr
    ⟨⟨N.root, huv'.1.ne_root.symm⟩, ⟨v, hne.symm⟩,
      fun h ↦ huv'.2.1.ne_root (congrArg Subtype.val h).symm⟩

theorem contractStackArc_outDegree_eq {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (w : ContractVerts N u v) :
    @Digraph.outDegree (ContractVerts N u v) (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph X (ContractVerts N u v)
        (by classical exact inferInstance) (contractStackArc N huv ho)) w =
      N.digraph.outDegree w.1 := by
  classical
  rw [contractStackArc_digraph]
  exact contractStackArc_degree_out (D := N.digraph) (D' := contractStackArcDigraph N u v) w
    (contractStackArcOutEquiv N huv ho w)

theorem contractStackArc_isReticulation_iff {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (w : ContractVerts N u v) :
    @PhylogeneticNetwork.IsReticulation X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) w ↔
      N.IsReticulation w.1 := by
  classical
  rw [PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
    PhylogeneticNetwork.isReticulation_iff_outDegree_eq_one,
    contractStackArc_outDegree_eq N huv ho w]

theorem contractStackArc_inDegree_eq_of_ne {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (w : ContractVerts N u v) (hwv : w.1 ≠ v) :
    @Digraph.inDegree (ContractVerts N u v) (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph X (ContractVerts N u v)
        (by classical exact inferInstance) (contractStackArc N huv ho)) w =
      N.digraph.inDegree w.1 := by
  classical
  rw [contractStackArc_digraph]
  exact contractStackArcDigraph_inDegree_ne N huv w hwv

theorem contractStackArc_inDegree_v {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (w : ContractVerts N u v) (hwv : w.1 = v) :
    @Digraph.inDegree (ContractVerts N u v) (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph X (ContractVerts N u v)
        (by classical exact inferInstance) (contractStackArc N huv ho)) w =
      (N.digraph.inDegree v - 1) + N.digraph.inDegree u := by
  classical
  rw [contractStackArc_digraph]
  exact contractStackArcDigraph_inDegree_v N huv ho w hwv

theorem contractStackArc_leafParent_val {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    (x : X) :
    (@PhylogeneticNetwork.leafParent X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) x).1 = N.leafParent x := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hcard := Fintype.one_lt_card_iff.mpr
    ⟨u, v, N.acyclic.isLoopless.ne_of_adj huv'.2.2⟩
  have hpu : N.leafParent x ≠ u := fun h ↦ by
    have hadj : N.digraph.Adj u (N.leaf x) := h ▸ N.leafParent_adj hcard x
    have hvx : v = N.leaf x :=
      ((N.adj_iff_eq_retChild huv'.1).mp huv'.2.2).trans
        ((N.adj_iff_eq_retChild huv'.1).mp hadj).symm
    exact huv'.2.1.notMem_range_leaf ⟨x, hvx.symm⟩
  have hadj : (@PhylogeneticNetwork.digraph X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho)).Adj
        ⟨N.leafParent x, hpu⟩
        ((@PhylogeneticNetwork.leaf X (ContractVerts N u v)
          (by classical exact inferInstance) (contractStackArc N huv ho)) x) := by
    rw [contractStackArc_adj_iff]
    exact Or.inl (by rw [contractStackArc_leaf_val]; exact N.leafParent_adj hcard x)
  exact congrArg Subtype.val ((@PhylogeneticNetwork.adj_leaf_iff X (ContractVerts N u v)
    (by classical exact inferInstance) (contractStackArc N huv ho)
    (contractStackArc_one_lt_card N huv) _ x).mp hadj).symm

theorem contractStackArc_parent_val {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {w : ContractVerts N u v} (hin : N.digraph.inDegree w.1 = 1) :
    (@PhylogeneticNetwork.parent X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) w).1 = N.parent w.1 := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hwv : w.1 ≠ v := fun h ↦ by
    have hv := ((N.isReticulation_iff).mp huv'.2.1).1
    rw [← h] at hv
    omega
  have hin' : @Digraph.inDegree (ContractVerts N u v) (by classical exact inferInstance)
      (@PhylogeneticNetwork.digraph X (ContractVerts N u v)
        (by classical exact inferInstance) (contractStackArc N huv ho)) w = 1 :=
    (contractStackArc_inDegree_eq_of_ne N huv ho w hwv).trans hin
  have hpu : N.parent w.1 ≠ u := fun h ↦ by
    have hadj : N.digraph.Adj (N.parent w.1) w.1 := N.parent_adj hin
    rw [h] at hadj
    have heq := ((N.adj_iff_eq_retChild huv'.1).mp hadj).trans
      ((N.adj_iff_eq_retChild huv'.1).mp huv'.2.2).symm
    exact hwv heq
  have hadj : (@PhylogeneticNetwork.digraph X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho)).Adj
        ⟨N.parent w.1, hpu⟩ w := by
    rw [contractStackArc_adj_iff]
    exact Or.inl (N.parent_adj hin)
  exact congrArg Subtype.val ((@PhylogeneticNetwork.eq_parent_of_adj X (ContractVerts N u v)
    (by classical exact inferInstance) (contractStackArc N huv ho) _ w hin' hadj).symm)

theorem contractStackArc_isCherry_iff {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {a b : X} :
    @PhylogeneticNetwork.IsCherry X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) a b ↔ N.IsCherry a b := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hcard : 1 < Fintype.card V :=
    Fintype.one_lt_card_iff.mpr ⟨u, v, N.acyclic.isLoopless.ne_of_adj huv'.2.2⟩
  rw [PhylogeneticNetwork.isCherry_iff, N.isCherry_iff, Subtype.ext_iff,
    contractStackArc_leafParent_val, contractStackArc_leafParent_val]
  exact ⟨fun ⟨hab, _, hp⟩ ↦ ⟨hab, hcard, hp⟩,
    fun ⟨hab, _, hp⟩ ↦ ⟨hab, contractStackArc_one_lt_card N huv, hp⟩⟩

theorem contractStackArc_isReticulatedCherry_of {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {a b : X} (hr : N.IsReticulatedCherry a b) :
    @PhylogeneticNetwork.IsReticulatedCherry X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) a b := by
  classical
  have hr' := (N.isReticulatedCherry_iff).mp hr
  rw [PhylogeneticNetwork.isReticulatedCherry_iff]
  refine ⟨hr'.1, contractStackArc_one_lt_card N huv, ?_, ?_⟩
  · rw [contractStackArc_isReticulation_iff, contractStackArc_leafParent_val]
    exact hr'.2.2.1
  · rw [contractStackArc_adj_iff, contractStackArc_leafParent_val, contractStackArc_leafParent_val]
    exact Or.inl hr'.2.2.2

end ContractStackArc

section Lemo1Proof

section
variable {X V : Type*} {inst : Fintype V}

private noncomputable def netCSA (N : @PhylogeneticNetwork X V inst) {u v : V}
    (huv : @PhylogeneticNetwork.IsStackArc X V inst N u v)
    (ho : @PhylogeneticNetwork.IsOrchard X V inst N) :
    @PhylogeneticNetwork X (@ContractVerts X V inst N u v) (by classical exact inferInstance) :=
  @contractStackArc X V inst N u v huv ho

private abbrev netDigraph' (N : @PhylogeneticNetwork X V inst) : Digraph V :=
  @PhylogeneticNetwork.digraph X V inst N

private abbrev netLeaf' (N : @PhylogeneticNetwork X V inst) : X ↪ V :=
  @PhylogeneticNetwork.leaf X V inst N

private abbrev netRoot' (N : @PhylogeneticNetwork X V inst) : V :=
  @PhylogeneticNetwork.root X V inst N

private noncomputable abbrev netLeafParent' (N : @PhylogeneticNetwork X V inst) (x : X) : V :=
  @PhylogeneticNetwork.leafParent X V inst N x

private noncomputable abbrev netParent' (N : @PhylogeneticNetwork X V inst) (v : V) : V :=
  @PhylogeneticNetwork.parent X V inst N v

private noncomputable abbrev netInDeg' (N : @PhylogeneticNetwork X V inst) (v : V) : ℕ :=
  @Digraph.inDegree V inst (netDigraph' N) v

private noncomputable abbrev netOtherParent' (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : @PhylogeneticNetwork.IsReticulatedCherry X V inst N a b)
    (hin2 : netInDeg' N (netLeafParent' N b) = 2) : V :=
  @cutCherryOtherParent X V inst N a b hr hin2

private lemma net_isStackArc_iff (N : @PhylogeneticNetwork X V inst) {u v : V} :
    @PhylogeneticNetwork.IsStackArc X V inst N u v ↔
      @PhylogeneticNetwork.IsReticulation X V inst N u ∧
        @PhylogeneticNetwork.IsReticulation X V inst N v ∧ (netDigraph' N).Adj u v :=
  @PhylogeneticNetwork.isStackArc_iff X V inst N u v

private lemma netOtherParent_ne' (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : @PhylogeneticNetwork.IsReticulatedCherry X V inst N a b)
    (hin2 : netInDeg' N (netLeafParent' N b) = 2) :
    netOtherParent' N hr hin2 ≠ netLeafParent' N a :=
  @cutCherryOtherParent_ne X V inst N a b hr hin2

private lemma netOtherParent_adj' (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : @PhylogeneticNetwork.IsReticulatedCherry X V inst N a b)
    (hin2 : netInDeg' N (netLeafParent' N b) = 2) :
    (netDigraph' N).Adj (netOtherParent' N hr hin2) (netLeafParent' N b) :=
  @cutCherryOtherParent_adj X V inst N a b hr hin2

private lemma csa_adj_iff (N : @PhylogeneticNetwork X V inst) {u v : V}
    (huv : @PhylogeneticNetwork.IsStackArc X V inst N u v)
    (ho : @PhylogeneticNetwork.IsOrchard X V inst N)
    (x y : @ContractVerts X V inst N u v) :
    (netDigraph' (netCSA N huv ho)).Adj x y ↔
      (netDigraph' N).Adj x.1 y.1 ∨ (y.1 = v ∧ (netDigraph' N).Adj x.1 u) :=
  @contractStackArc_adj_iff X V inst N u v huv ho x y

private lemma csa_leaf_val (N : @PhylogeneticNetwork X V inst) {u v : V}
    (huv : @PhylogeneticNetwork.IsStackArc X V inst N u v)
    (ho : @PhylogeneticNetwork.IsOrchard X V inst N) (x : X) :
    ((netLeaf' (netCSA N huv ho)) x).1 = (netLeaf' N) x :=
  @contractStackArc_leaf_val X V inst N u v huv ho x

private lemma csa_root_val (N : @PhylogeneticNetwork X V inst) {u v : V}
    (huv : @PhylogeneticNetwork.IsStackArc X V inst N u v)
    (ho : @PhylogeneticNetwork.IsOrchard X V inst N) :
    (netRoot' (netCSA N huv ho)).1 = netRoot' N :=
  @contractStackArc_root_val X V inst N u v huv ho

private lemma csa_leafParent_val (N : @PhylogeneticNetwork X V inst) {u v : V}
    (huv : @PhylogeneticNetwork.IsStackArc X V inst N u v)
    (ho : @PhylogeneticNetwork.IsOrchard X V inst N) (x : X) :
    (netLeafParent' (netCSA N huv ho) x).1 = netLeafParent' N x :=
  @contractStackArc_leafParent_val X V inst N u v huv ho x

private lemma csa_parent_val (N : @PhylogeneticNetwork X V inst) {u v : V}
    (huv : @PhylogeneticNetwork.IsStackArc X V inst N u v)
    (ho : @PhylogeneticNetwork.IsOrchard X V inst N)
    {w : @ContractVerts X V inst N u v} (hin : netInDeg' N w.1 = 1) :
    (netParent' (netCSA N huv ho) w).1 = netParent' N w.1 :=
  @contractStackArc_parent_val X V inst N u v huv ho w hin

private lemma csa_inDeg_ne (N : @PhylogeneticNetwork X V inst) {u v : V}
    (huv : @PhylogeneticNetwork.IsStackArc X V inst N u v)
    (ho : @PhylogeneticNetwork.IsOrchard X V inst N)
    (w : @ContractVerts X V inst N u v) (hwv : w.1 ≠ v) :
    netInDeg' (netCSA N huv ho) w = netInDeg' N w.1 :=
  @contractStackArc_inDegree_eq_of_ne X V inst N u v huv ho w hwv

private lemma csa_inDeg_v (N : @PhylogeneticNetwork X V inst) {u v : V}
    (huv : @PhylogeneticNetwork.IsStackArc X V inst N u v)
    (ho : @PhylogeneticNetwork.IsOrchard X V inst N)
    (w : @ContractVerts X V inst N u v) (hwv : w.1 = v) :
    netInDeg' (netCSA N huv ho) w =
      (netInDeg' N v - 1) + netInDeg' N u :=
  @contractStackArc_inDegree_v X V inst N u v huv ho w hwv

private lemma rc_adj_iff' (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hc : @PhylogeneticNetwork.IsCherry X V inst N a b)
    (x y : @ReduceCherryVerts X V inst N b) :
    (netDigraph' (@reduceCherry X V inst N a b hc)).Adj x y ↔
      (netDigraph' N).Adj x.1 y.1 ∨
        (netLeafParent' N a ≠ netRoot' N ∧
          x.1 = netParent' N (netLeafParent' N a) ∧ y.1 = (netLeaf' N) a) :=
  @reduceCherry_adj_iff X V inst N a b hc x y

private lemma cut_adj_iff' (N : @PhylogeneticNetwork X V inst) {a b : X}
    (hr : @PhylogeneticNetwork.IsReticulatedCherry X V inst N a b)
    (x y : @CutCherryVerts X V inst N a b) :
    (netDigraph' (@cutReticulatedCherry X V inst N a b hr)).Adj x y ↔
      (netDigraph' N).Adj x.1 y.1 ∨
        (x.1 = netParent' N (netLeafParent' N a) ∧ y.1 = (netLeaf' N) a) ∨
        (∃ hin2 : netInDeg' N (netLeafParent' N b) = 2,
          x.1 = netOtherParent' N hr hin2 ∧ y.1 = (netLeaf' N) b) :=
  @cutReticulatedCherry_adj_iff X V inst N a b hr x y

private lemma csa_grandparent_val (N : @PhylogeneticNetwork X V inst) {u v : V}
    (huv : @PhylogeneticNetwork.IsStackArc X V inst N u v)
    (ho : @PhylogeneticNetwork.IsOrchard X V inst N) {a b : X}
    (hr : @PhylogeneticNetwork.IsReticulatedCherry X V inst N a b) :
    (netParent' (netCSA N huv ho) (netLeafParent' (netCSA N huv ho) a)).1 =
      netParent' N (netLeafParent' N a) := by
  have hin1 :=
    ((@PhylogeneticNetwork.isTreeVertex_iff X V inst N _).mp hr.parent_a_isTreeVertex).1
  have hin1' : netInDeg' N (netLeafParent' (netCSA N huv ho) a).1 = 1 := by
    rwa [csa_leafParent_val]
  rw [csa_parent_val N huv ho hin1', csa_leafParent_val]

end

private lemma net_isOrchard_of_iso {X₁ X₂ V₁ V₂ : Type*}
    {inst₁ : Fintype V₁} {inst₂ : Fintype V₂}
    {N₁ : @PhylogeneticNetwork X₁ V₁ inst₁} {N₂ : @PhylogeneticNetwork X₂ V₂ inst₂}
    {e : X₁ ≃ X₂}
    (ho : @PhylogeneticNetwork.IsOrchard X₁ V₁ inst₁ N₁)
    (φ : @NetworkIsoAlong X₁ X₂ V₁ V₂ inst₁ inst₂ e N₁ N₂) :
    @PhylogeneticNetwork.IsOrchard X₂ V₂ inst₂ N₂ :=
  @PhylogeneticNetwork.IsOrchard.of_networkIsoAlong X₁ V₁ inst₁ X₂ V₂ inst₂ N₁ N₂ e ho φ

private lemma net_isOrchard_of_cherry_step {X : Type u} {V : Type v} {inst : Fintype V}
    {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hc : @PhylogeneticNetwork.IsCherry X V inst N a b)
    (ho : @PhylogeneticNetwork.IsOrchard (EraseLeaf X b) (@ReduceCherryVerts X V inst N b)
      (by classical exact inferInstance) (@reduceCherry X V inst N a b hc)) :
    @PhylogeneticNetwork.IsOrchard X V inst N :=
  @isOrchard_of_cherry_step X V inst N a b hc ho

private lemma net_isOrchard_of_cut_step {X : Type u} {V : Type v} {inst : Fintype V}
    {N : @PhylogeneticNetwork X V inst} {a b : X}
    (hr : @PhylogeneticNetwork.IsReticulatedCherry X V inst N a b)
    (ho : @PhylogeneticNetwork.IsOrchard X (@CutCherryVerts X V inst N a b)
      (by classical exact inferInstance) (@cutReticulatedCherry X V inst N a b hr)) :
    @PhylogeneticNetwork.IsOrchard X V inst N :=
  @isOrchard_of_cut_step X V inst N a b hr ho

private lemma contractStackArc_cutCherryOtherParent_val {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {a b : X} (hr : N.IsReticulatedCherry a b)
    (hr' : @PhylogeneticNetwork.IsReticulatedCherry X (ContractVerts N u v)
      (by classical exact inferInstance) (netCSA N huv ho) a b)
    (hpb_ne : N.leafParent b ≠ v)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2)
    (hin2' : netInDeg' (netCSA N huv ho) (netLeafParent' (netCSA N huv ho) b) = 2) :
    (netOtherParent' (netCSA N huv ho) hr' hin2').1 = cutCherryOtherParent N hr hin2 := by
  let q' := netOtherParent' (netCSA N huv ho) hr' hin2'
  have hne_a : q'.1 ≠ N.leafParent a := fun heq ↦
    netOtherParent_ne' (netCSA N huv ho) hr' hin2'
      (Subtype.ext (heq.trans (csa_leafParent_val N huv ho a).symm))
  have hadj := netOtherParent_adj' (netCSA N huv ho) hr' hin2'
  rw [csa_adj_iff N huv ho, csa_leafParent_val] at hadj
  rcases hadj with h_old | ⟨hpb_v, _⟩
  · exact eq_cutCherryOtherParent N hr hin2 hne_a h_old
  · exact absurd hpb_v hpb_ne

private lemma lemo1_cherry_case {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {a b : X} (hc : N.IsCherry a b)
    (ih : ∀ {X' : Type u} {V' : Type v} [Fintype V'] (M : PhylogeneticNetwork X' V')
      {u' v' : V'} (hM : M.IsStackArc u' v') (hoM : M.IsOrchard),
      Fintype.card V' < Fintype.card V →
      @PhylogeneticNetwork.IsOrchard X' (ContractVerts M u' v')
        (by classical exact inferInstance) (contractStackArc M hM hoM)) :
    @PhylogeneticNetwork.IsOrchard X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hc' := (N.isCherry_iff).mp hc
  have hnret_pb : ¬ N.IsReticulation (N.leafParent b) := by
    rw [← hc'.2.2]
    rcases hc.parent_root_or_tree with hr | ht
    · exact fun h ↦ h.ne_root hr
    · exact fun h ↦ h.not_isTreeVertex ht
  have hu_rc : u ≠ N.leaf b ∧ u ≠ N.leafParent b :=
    ⟨fun h ↦ huv'.1.notMem_range_leaf ⟨b, h.symm⟩, fun h ↦ hnret_pb (h ▸ huv'.1)⟩
  have hv_rc : v ≠ N.leaf b ∧ v ≠ N.leafParent b :=
    ⟨fun h ↦ huv'.2.1.notMem_range_leaf ⟨b, h.symm⟩, fun h ↦ hnret_pb (h ▸ huv'.2.1)⟩
  let M := reduceCherry N hc
  let u' : ReduceCherryVerts N b := ⟨u, hu_rc⟩
  let v' : ReduceCherryVerts N b := ⟨v, hv_rc⟩
  have huv_M : M.IsStackArc u' v' := by
    rw [net_isStackArc_iff M]
    refine ⟨(reduceCherry_isReticulation_iff N hc u').mpr huv'.1,
      (reduceCherry_isReticulation_iff N hc v').mpr huv'.2.1, ?_⟩
    rw [rc_adj_iff' N hc]
    exact Or.inl huv'.2.2
  have ho_Mc := ih M huv_M (ho.of_reduceCherry hc) (reduceCherry_card_lt N)
  let N' := netCSA N huv ho
  have hcon_c : N'.IsCherry a b := (contractStackArc_isCherry_iff N huv ho).mpr hc
  let N₂ := reduceCherry N' hcon_c
  let M_c := netCSA M huv_M (ho.of_reduceCherry hc)
  let vEquiv : ContractVerts M u' v' ≃ ReduceCherryVerts N' b :=
    { toFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
        fun h ↦ x.1.2.1 ((congrArg Subtype.val h).trans (csa_leaf_val N huv ho b)),
        fun h ↦ x.1.2.2 ((congrArg Subtype.val h).trans (csa_leafParent_val N huv ho b))⟩
      invFun := fun y ↦ ⟨⟨y.1.1,
        fun h ↦ y.2.1 (Subtype.ext (h.trans (csa_leaf_val N huv ho b).symm)),
        fun h ↦ y.2.2 (Subtype.ext (h.trans (csa_leafParent_val N huv ho b).symm))⟩,
        fun h ↦ y.1.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let P : V → V → Prop := fun x y ↦ N.digraph.Adj x y ∨ (y = v ∧ N.digraph.Adj x u) ∨
    (N.leafParent a ≠ N.root ∧ x = N.parent (N.leafParent a) ∧ y = N.leaf a)
  have hnr_iff : netLeafParent' N' a ≠ netRoot' N' ↔ N.leafParent a ≠ N.root := by
    dsimp only [N', netLeafParent', netRoot']
    simp_rw [ne_eq, Subtype.ext_iff, csa_leafParent_val, csa_root_val]
  have hgp_eq : N.leafParent a ≠ N.root →
      (netParent' N' (netLeafParent' N' a)).1 = N.parent (N.leafParent a) := fun hnr ↦ by
    have ht := (hc.parent_root_or_tree).resolve_left hnr
    have hin1 := ((N.isTreeVertex_iff).mp ht).1
    have hin1' : N.digraph.inDegree (netLeafParent' N' a).1 = 1 := by
      rwa [csa_leafParent_val]
    rw [csa_parent_val N huv ho hin1', csa_leafParent_val]
  have h₁ : ∀ x y : ContractVerts M u' v',
      (netDigraph' M_c).Adj x y ↔ P x.1.1 y.1.1 := fun x y ↦ by
    rw [csa_adj_iff M huv_M _, rc_adj_iff' N hc, rc_adj_iff' N hc]
    have h_u_leaf : ¬ (N.leafParent a ≠ N.root ∧ x.1.1 = N.parent (N.leafParent a) ∧
        u = N.leaf a) := fun ⟨_, _, h⟩ ↦ huv'.1.notMem_range_leaf ⟨a, h.symm⟩
    dsimp only [M, M_c, u', v', P, netDigraph', netLeaf', netParent', netLeafParent']
    simp only [Subtype.ext_iff, h_u_leaf, or_false]
    tauto
  have h₂ : ∀ x y : ReduceCherryVerts N' b,
      (netDigraph' N₂).Adj x y ↔ P x.1.1 y.1.1 := fun x y ↦ by
    rw [rc_adj_iff' N' hcon_c, csa_adj_iff N huv ho, hnr_iff, or_assoc]
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    constructor
    · rintro ⟨hnr, hx, hy⟩
      refine ⟨hnr, ?_, ?_⟩
      · have := congrArg Subtype.val hx
        rwa [hgp_eq hnr] at this
      · have := congrArg Subtype.val hy
        rwa [csa_leaf_val] at this
    · rintro ⟨hnr, hx, hy⟩
      refine ⟨hnr, Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [hgp_eq hnr]; exact hx
      · rw [csa_leaf_val]; exact hy
  have hiso := isoOfValEquiv (fun x : ContractVerts M u' v' ↦ x.1.1)
    (fun y : ReduceCherryVerts N' b ↦ y.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    (Equiv.refl _) vEquiv (fun _ ↦ rfl) P h₁ h₂ fun x ↦ by
      rw [csa_leaf_val, reduceCherry_leaf_val, reduceCherry_leaf_val, csa_leaf_val]
      rfl
  dsimp only [M_c, N₂, N', netCSA] at hiso
  exact net_isOrchard_of_cherry_step hcon_c (net_isOrchard_of_iso ho_Mc hiso)

private lemma lemo1_cut_ne_case {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {a b : X} (hr : N.IsReticulatedCherry a b) (hpb_v : N.leafParent b ≠ v)
    (ih : ∀ {X' : Type u} {V' : Type v} [Fintype V'] (M : PhylogeneticNetwork X' V')
      {u' v' : V'} (hM : M.IsStackArc u' v') (hoM : M.IsOrchard),
      Fintype.card V' < Fintype.card V →
      @PhylogeneticNetwork.IsOrchard X' (ContractVerts M u' v')
        (by classical exact inferInstance) (contractStackArc M hM hoM)) :
    @PhylogeneticNetwork.IsOrchard X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hnret_pa : ¬ N.IsReticulation (N.leafParent a) :=
    fun h ↦ h.not_isTreeVertex hr.parent_a_isTreeVertex
  have hupb : u ≠ N.leafParent b := fun h ↦ by
    have hcb : N.retChild (N.leafParent b) = N.leaf b :=
      ((N.adj_iff_eq_retChild hr'.2.2.1).mp (N.leafParent_adj hr'.2.1 b)).symm
    have hcu : N.retChild u = v := ((N.adj_iff_eq_retChild huv'.1).mp huv'.2.2).symm
    have hvb : v = N.leaf b := hcu.symm.trans ((congrArg N.retChild h).trans hcb)
    exact huv'.2.1.notMem_range_leaf ⟨b, hvb.symm⟩
  have hu_cut : u ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → u ≠ N.leafParent b) :=
    ⟨fun h ↦ hnret_pa (h ▸ huv'.1), fun _ ↦ hupb⟩
  have hv_cut : v ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → v ≠ N.leafParent b) :=
    ⟨fun h ↦ hnret_pa (h ▸ huv'.2.1), fun _ ↦ hpb_v.symm⟩
  let M := cutReticulatedCherry N hr
  let u' : CutCherryVerts N a b := ⟨u, hu_cut⟩
  let v' : CutCherryVerts N a b := ⟨v, hv_cut⟩
  have huv_M : M.IsStackArc u' v' := by
    rw [net_isStackArc_iff M]
    refine ⟨(cutReticulatedCherry_isReticulation_iff N hr u').mpr huv'.1,
      (cutReticulatedCherry_isReticulation_iff N hr v').mpr huv'.2.1, ?_⟩
    rw [cut_adj_iff' N hr]
    exact Or.inl huv'.2.2
  have ho_Mc := ih M huv_M (ho.of_cutReticulatedCherry hr) (cutReticulatedCherry_card_lt N)
  let N' := netCSA N huv ho
  have hr_con : N'.IsReticulatedCherry a b := contractStackArc_isReticulatedCherry_of N huv ho hr
  let N₂ := cutReticulatedCherry N' hr_con
  let M_c := netCSA M huv_M (ho.of_cutReticulatedCherry hr)
  have hin_pb_eq : netInDeg' N' (netLeafParent' N' b) = N.digraph.inDegree (N.leafParent b) := by
    rw [csa_inDeg_ne N huv ho (netLeafParent' N' b)
        (by rw [csa_leafParent_val]; exact hpb_v),
      csa_leafParent_val]
  let vEquiv : ContractVerts M u' v' ≃ CutCherryVerts N' a b :=
    { toFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
        fun h ↦ x.1.2.1 ((congrArg Subtype.val h).trans (csa_leafParent_val N huv ho a)),
        fun hin2 h ↦ x.1.2.2 (hin_pb_eq.symm.trans hin2)
          ((congrArg Subtype.val h).trans (csa_leafParent_val N huv ho b))⟩
      invFun := fun y ↦ ⟨⟨y.1.1,
        fun h ↦ y.2.1 (Subtype.ext (h.trans (csa_leafParent_val N huv ho a).symm)),
        fun hin2 h ↦ y.2.2 (hin_pb_eq.trans hin2)
          (Subtype.ext (h.trans (csa_leafParent_val N huv ho b).symm))⟩,
        fun h ↦ y.1.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let P : V → V → Prop := fun x y ↦ N.digraph.Adj x y ∨ (y = v ∧ N.digraph.Adj x u) ∨
    (x = N.parent (N.leafParent a) ∧ y = N.leaf a) ∨
    (∃ h : N.digraph.inDegree (N.leafParent b) = 2,
      x = cutCherryOtherParent N hr h ∧ y = N.leaf b)
  have hgp_eq := csa_grandparent_val N huv ho hr
  have h₁ : ∀ x y : ContractVerts M u' v',
      (netDigraph' M_c).Adj x y ↔ P x.1.1 y.1.1 := fun x y ↦ by
    rw [csa_adj_iff M huv_M _, cut_adj_iff' N hr, cut_adj_iff' N hr]
    have h_ua : ¬ (x.1.1 = N.parent (N.leafParent a) ∧ u = N.leaf a) := fun ⟨_, h⟩ ↦
      huv'.1.notMem_range_leaf ⟨a, h.symm⟩
    have h_ub : ¬ (∃ h : N.digraph.inDegree (N.leafParent b) = 2,
        x.1.1 = cutCherryOtherParent N hr h ∧ u = N.leaf b) := fun ⟨_, _, h⟩ ↦
      huv'.1.notMem_range_leaf ⟨b, h.symm⟩
    dsimp only [M, M_c, u', v', P, netDigraph', netLeaf', netParent', netLeafParent',
      netOtherParent', netInDeg']
    simp only [Subtype.ext_iff, h_ua, h_ub, or_false, or_assoc]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  have h₂ : ∀ x y : CutCherryVerts N' a b,
      (netDigraph' N₂).Adj x y ↔ P x.1.1 y.1.1 := fun x y ↦ by
    rw [cut_adj_iff' N' hr_con, csa_adj_iff N huv ho, or_assoc]
    refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
    · dsimp only [N']
      simp only [Subtype.ext_iff, hgp_eq, csa_leaf_val]
    · constructor
      · rintro ⟨hin2', hxq, hyb⟩
        have hin2 : N.digraph.inDegree (N.leafParent b) = 2 := hin_pb_eq.symm.trans hin2'
        refine ⟨hin2, ?_, ?_⟩
        · have hx1 : x.1.1 = (netOtherParent' N' hr_con hin2').1 := congrArg Subtype.val hxq
          rwa [contractStackArc_cutCherryOtherParent_val N huv ho hr hr_con hpb_v hin2 hin2']
            at hx1
        · have hy1 := congrArg Subtype.val hyb
          rwa [csa_leaf_val] at hy1
      · rintro ⟨hin2, hxq, hyb⟩
        have hin2' : netInDeg' N' (netLeafParent' N' b) = 2 := hin_pb_eq.trans hin2
        refine ⟨hin2', Subtype.ext ?_, Subtype.ext ?_⟩
        · rw [contractStackArc_cutCherryOtherParent_val N huv ho hr hr_con hpb_v hin2 hin2']
          exact hxq
        · rw [csa_leaf_val]; exact hyb
  have hiso := isoOfValEquiv (fun x : ContractVerts M u' v' ↦ x.1.1)
    (fun y : CutCherryVerts N' a b ↦ y.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    (Equiv.refl _) vEquiv (fun _ ↦ rfl) P h₁ h₂ fun x ↦ by
      rw [csa_leaf_val, cutReticulatedCherry_leaf_val, cutReticulatedCherry_leaf_val, csa_leaf_val]
      rfl
  dsimp only [M_c, N₂, N', netCSA] at hiso
  exact net_isOrchard_of_cut_step hr_con (net_isOrchard_of_iso ho_Mc hiso)

private lemma lemo1_cut_eq_typeI_case {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {a b : X} (hr : N.IsReticulatedCherry a b) (hpb_v : N.leafParent b = v)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    @PhylogeneticNetwork.IsOrchard X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hr' := (N.isReticulatedCherry_iff).mp hr
  have hne_uv : u ≠ v := N.acyclic.isLoopless.ne_of_adj huv'.2.2
  have hnret_pa : ¬ N.IsReticulation (N.leafParent a) :=
    fun h ↦ h.not_isTreeVertex hr.parent_a_isTreeVertex
  have hupa : u ≠ N.leafParent a := fun h ↦ hnret_pa (h ▸ huv'.1)
  have hvpa : v ≠ N.leafParent a := fun h ↦ hnret_pa (h ▸ huv'.2.1)
  let N' := netCSA N huv ho
  have hr_con : N'.IsReticulatedCherry a b := contractStackArc_isReticulatedCherry_of N huv ho hr
  have hin_pb_con : netInDeg' N' (netLeafParent' N' b) ≠ 2 := by
    have hpb_val : (netLeafParent' N' b).1 = v := (csa_leafParent_val N huv ho b).trans hpb_v
    rw [csa_inDeg_v N huv ho (netLeafParent' N' b) hpb_val]
    have hu_in := ((N.isReticulation_iff).mp huv'.1).1
    have hv_in : N.digraph.inDegree v = 2 := hpb_v ▸ hin2
    dsimp only [netInDeg', netDigraph']
    omega
  have hq_eq : cutCherryOtherParent N hr hin2 = u :=
    (eq_cutCherryOtherParent N hr hin2 hupa (hpb_v.symm ▸ huv'.2.2)).symm
  let M := cutReticulatedCherry N hr
  let N₂ := cutReticulatedCherry N' hr_con
  let f₁ : CutCherryVerts N a b → V := fun x ↦ if x.1 = u then v else x.1
  let f₂ : CutCherryVerts N' a b → V := fun y ↦ y.1.1
  have hvu_eq : ∀ x : CutCherryVerts N a b, x.1 ≠ v := fun x h ↦ x.2.2 hin2 (h.trans hpb_v.symm)
  have hf₁_mem : ∀ x : CutCherryVerts N a b, f₁ x ≠ u ∧ f₁ x ≠ N.leafParent a := by
    intro x
    dsimp only [f₁]
    split_ifs with hxu
    · exact ⟨hne_uv.symm, hvpa⟩
    · exact ⟨hxu, x.2.1⟩
  let vEquiv : CutCherryVerts N a b ≃ CutCherryVerts N' a b :=
    { toFun := fun x ↦ ⟨⟨f₁ x, (hf₁_mem x).1⟩,
        fun h ↦ (hf₁_mem x).2 ((congrArg Subtype.val h).trans (csa_leafParent_val N huv ho a)),
        fun h2 ↦ absurd h2 hin_pb_con⟩
      invFun := fun y ↦
        if hyv : y.1.1 = v then ⟨u, hupa, fun _ ↦ hpb_v.symm ▸ hne_uv⟩
        else ⟨y.1.1, fun h ↦ y.2.1 (Subtype.ext (h.trans (csa_leafParent_val N huv ho a).symm)),
          fun _ h ↦ hyv (h.trans hpb_v)⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only [f₁]
        by_cases hxu : x.1 = u
        · simp [hxu]
        · have hxv : x.1 ≠ v := hvu_eq x
          simp [hxu, hxv])
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (by
        dsimp only [f₁]
        by_cases hyv : y.1.1 = v
        · simp [hyv]
        · have hyu : y.1.1 ≠ u := y.1.2
          simp [hyv, hyu])) }
  let P : V → V → Prop := fun z₁ z₂ ↦
    N.digraph.Adj z₁ z₂ ∨ (z₂ = v ∧ N.digraph.Adj z₁ u) ∨
      (z₁ = N.parent (N.leafParent a) ∧ z₂ = N.leaf a)
  have hgp_eq := csa_grandparent_val N huv ho hr
  have h₂ : ∀ x y : CutCherryVerts N' a b,
      (netDigraph' N₂).Adj x y ↔ P (f₂ x) (f₂ y) := fun x y ↦ by
    rw [cut_adj_iff' N' hr_con, csa_adj_iff N huv ho, or_assoc]
    have hno : ¬ (∃ hin2' : netInDeg' N' (netLeafParent' N' b) = 2,
        x.1 = netOtherParent' N' hr_con hin2' ∧ y.1 = (netLeaf' N') b) :=
      fun ⟨h2, _⟩ ↦ absurd h2 hin_pb_con
    rw [iff_false_intro hno]
    dsimp only [N', N₂, f₂, P]
    simp only [or_false, Subtype.ext_iff, hgp_eq, csa_leaf_val]
  have h₁ : ∀ x y : CutCherryVerts N a b,
      (netDigraph' M).Adj x y ↔ P (f₁ x) (f₁ y) := by
    intro x y
    rw [cut_adj_iff' N hr]
    have h_v_parents : ∀ z : V, N.digraph.Adj z v → z = N.leafParent a ∨ z = u := fun z hzv ↦ by
      by_cases hza : z = N.leafParent a
      · exact Or.inl hza
      · exact Or.inr ((eq_cutCherryOtherParent N hr hin2 hza (hpb_v.symm ▸ hzv)).trans hq_eq)
    have h_u_child : ∀ z : V, N.digraph.Adj u z → z = v := fun z huz ↦
      ((N.adj_iff_eq_retChild huv'.1).mp huz).trans
        ((N.adj_iff_eq_retChild huv'.1).mp huv'.2.2).symm
    have h_v_child : ∀ z : V, N.digraph.Adj v z ↔ z = N.leaf b := fun z ↦ by
      rw [N.adj_iff_eq_retChild huv'.2.1]
      have hvb : N.retChild v = N.leaf b :=
        ((N.adj_iff_eq_retChild huv'.2.1).mp (hpb_v ▸ N.leafParent_adj hr'.2.1 b)).symm
      rw [hvb]
    have h_u_ne_gp : u ≠ N.parent (N.leafParent a) := fun h ↦ by
      have hadj := N.parent_adj ((N.isTreeVertex_iff).mp hr.parent_a_isTreeVertex).1
      rw [← h] at hadj
      exact hvpa (h_u_child _ hadj).symm
    have h_v_ne_gp : v ≠ N.parent (N.leafParent a) := fun h ↦ by
      have hadj := N.parent_adj ((N.isTreeVertex_iff).mp hr.parent_a_isTreeVertex).1
      rw [← h] at hadj
      exact N.acyclic.isOriented (hpb_v ▸ hr'.2.2.2) hadj
    by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
    · have hM_f : ¬ (netDigraph' M).Adj x y := by
        rw [Subtype.ext (hxu.trans hyu.symm)]
        exact M.acyclic.isLoopless.not_adj_self y
      rw [cut_adj_iff' N hr] at hM_f
      have hP_f : ¬ P (f₁ x) (f₁ y) := by
        dsimp only [f₁, P]
        simp only [hxu, hyu, ↓reduceIte]
        rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
        · exact N.acyclic.isLoopless.not_adj_self v h
        · exact N.acyclic.isOriented huv'.2.2 h
        · exact h_v_ne_gp h
      exact ⟨fun h ↦ absurd h hM_f, fun h ↦ absurd h hP_f⟩
    · have hyv : y.1 ≠ v := hvu_eq y
      dsimp only [f₁, P]
      simp only [hxu, hyu, ↓reduceIte, hyv, false_and]
      have h1 : ¬ N.digraph.Adj u y.1 := fun h ↦ hyv (h_u_child y.1 h)
      have h2 : ¬ (u = N.parent (N.leafParent a) ∧ y.1 = N.leaf a) := fun ⟨h, _⟩ ↦ h_u_ne_gp h
      have h3 : (∃ h : N.digraph.inDegree (N.leafParent b) = 2,
          u = cutCherryOtherParent N hr h ∧ y.1 = N.leaf b) ↔ y.1 = N.leaf b :=
        ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨hin2, hq_eq.symm, hy⟩⟩
      simp only [h1, h2, h3, false_or, h_v_child]
      exact ⟨Or.inl, fun h ↦ h.elim id (fun ⟨hv, _⟩ ↦ absurd hv h_v_ne_gp)⟩
    · have hxv : x.1 ≠ v := hvu_eq x
      dsimp only [f₁, P]
      simp only [hxu, hyu, ↓reduceIte]
      have h1 : ¬ (x.1 = N.parent (N.leafParent a) ∧ u = N.leaf a) := fun ⟨_, h⟩ ↦
        huv'.1.notMem_range_leaf ⟨a, h.symm⟩
      have h2 : ¬ (∃ h : N.digraph.inDegree (N.leafParent b) = 2,
          x.1 = cutCherryOtherParent N hr h ∧ u = N.leaf b) := fun ⟨_, _, h⟩ ↦
        huv'.1.notMem_range_leaf ⟨b, h.symm⟩
      have h3 : ¬ N.digraph.Adj x.1 v := fun h ↦ by
        rcases h_v_parents x.1 h with hpa | hu
        · exact x.2.1 hpa
        · exact hxu hu
      have h4 : ¬ (x.1 = N.parent (N.leafParent a) ∧ v = N.leaf a) := fun ⟨_, h⟩ ↦
        huv'.2.1.notMem_range_leaf ⟨a, h.symm⟩
      simp [h1, h2, h3, h4]
    · have hyv : y.1 ≠ v := hvu_eq y
      dsimp only [f₁, P]
      simp only [hxu, hyu, ↓reduceIte, hyv, false_and]
      have h3 : ¬ (∃ h : N.digraph.inDegree (N.leafParent b) = 2,
          x.1 = cutCherryOtherParent N hr h ∧ y.1 = N.leaf b) := fun ⟨h, hxq, _⟩ ↦
        hxu (hxq.trans (eq_cutCherryOtherParent N hr h hupa (hpb_v.symm ▸ huv'.2.2)).symm)
      simp [h3]
  have hiso := isoOfValEquiv f₁ f₂ (Subtype.val_injective.comp Subtype.val_injective)
    (Equiv.refl _) vEquiv (fun _ ↦ rfl) P h₁ h₂ fun x ↦ by
      dsimp only [f₁, f₂]
      rw [cutReticulatedCherry_leaf_val, cutReticulatedCherry_leaf_val, csa_leaf_val]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd ⟨x, h⟩ huv'.1.notMem_range_leaf)
  dsimp only [M, N₂, N', netCSA] at hiso
  exact net_isOrchard_of_cut_step hr_con
    (net_isOrchard_of_iso (ho.of_cutReticulatedCherry hr) hiso)

private lemma lemo1_cut_eq_typeII_case {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard)
    {a b : X} (hr : N.IsReticulatedCherry a b) (hpb_v : N.leafParent b = v)
    (hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2)
    (ih : ∀ {X' : Type u} {V' : Type v} [Fintype V'] (M : PhylogeneticNetwork X' V')
      {u' v' : V'} (hM : M.IsStackArc u' v') (hoM : M.IsOrchard),
      Fintype.card V' < Fintype.card V →
      @PhylogeneticNetwork.IsOrchard X' (ContractVerts M u' v')
        (by classical exact inferInstance) (contractStackArc M hM hoM)) :
    @PhylogeneticNetwork.IsOrchard X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) := by
  classical
  have huv' := (N.isStackArc_iff).mp huv
  have hnret_pa : ¬ N.IsReticulation (N.leafParent a) :=
    fun h ↦ h.not_isTreeVertex hr.parent_a_isTreeVertex
  have hu_cut : u ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → u ≠ N.leafParent b) :=
    ⟨fun h ↦ hnret_pa (h ▸ huv'.1), fun h2 ↦ absurd h2 hne2⟩
  have hv_cut : v ≠ N.leafParent a ∧
      (N.digraph.inDegree (N.leafParent b) = 2 → v ≠ N.leafParent b) :=
    ⟨fun h ↦ hnret_pa (h ▸ huv'.2.1), fun h2 ↦ absurd h2 hne2⟩
  let M := cutReticulatedCherry N hr
  let u' : CutCherryVerts N a b := ⟨u, hu_cut⟩
  let v' : CutCherryVerts N a b := ⟨v, hv_cut⟩
  have huv_M : M.IsStackArc u' v' := by
    rw [net_isStackArc_iff M]
    refine ⟨(cutReticulatedCherry_isReticulation_iff N hr u').mpr huv'.1,
      (cutReticulatedCherry_isReticulation_iff N hr v').mpr huv'.2.1, ?_⟩
    rw [cut_adj_iff' N hr]
    exact Or.inl huv'.2.2
  have ho_Mc := ih M huv_M (ho.of_cutReticulatedCherry hr) (cutReticulatedCherry_card_lt N)
  let N' := netCSA N huv ho
  have hr_con : N'.IsReticulatedCherry a b := contractStackArc_isReticulatedCherry_of N huv ho hr
  let N₂ := cutReticulatedCherry N' hr_con
  let M_c := netCSA M huv_M (ho.of_cutReticulatedCherry hr)
  have hne2' : netInDeg' N' (netLeafParent' N' b) ≠ 2 := by
    have hpb_val : (netLeafParent' N' b).1 = v := (csa_leafParent_val N huv ho b).trans hpb_v
    rw [csa_inDeg_v N huv ho (netLeafParent' N' b) hpb_val]
    have hu_in := ((N.isReticulation_iff).mp huv'.1).1
    have hv_in := ((N.isReticulation_iff).mp huv'.2.1).1
    have hne_v : N.digraph.inDegree v ≠ 2 := hpb_v ▸ hne2
    dsimp only [netInDeg', netDigraph']
    omega
  let vEquiv : ContractVerts M u' v' ≃ CutCherryVerts N' a b :=
    { toFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
        fun h ↦ x.1.2.1 ((congrArg Subtype.val h).trans (csa_leafParent_val N huv ho a)),
        fun h2 ↦ absurd h2 hne2'⟩
      invFun := fun y ↦ ⟨⟨y.1.1,
        fun h ↦ y.2.1 (Subtype.ext (h.trans (csa_leafParent_val N huv ho a).symm)),
        fun h2 ↦ absurd h2 hne2⟩,
        fun h ↦ y.1.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let P : V → V → Prop := fun x y ↦ N.digraph.Adj x y ∨ (y = v ∧ N.digraph.Adj x u) ∨
    (x = N.parent (N.leafParent a) ∧ y = N.leaf a)
  have hgp_eq := csa_grandparent_val N huv ho hr
  have h₁ : ∀ x y : ContractVerts M u' v',
      (netDigraph' M_c).Adj x y ↔ P x.1.1 y.1.1 := fun x y ↦ by
    rw [csa_adj_iff M huv_M _, cut_adj_iff' N hr, cut_adj_iff' N hr]
    have hno1 : ¬ (∃ h : N.digraph.inDegree (N.leafParent b) = 2,
        x.1.1 = cutCherryOtherParent N hr h ∧ y.1.1 = N.leaf b) := fun ⟨h, _⟩ ↦ absurd h hne2
    have hno2 : ¬ (∃ h : N.digraph.inDegree (N.leafParent b) = 2,
        x.1.1 = cutCherryOtherParent N hr h ∧ u = N.leaf b) := fun ⟨h, _⟩ ↦ absurd h hne2
    have h_ua : ¬ (x.1.1 = N.parent (N.leafParent a) ∧ u = N.leaf a) := fun ⟨_, h⟩ ↦
      huv'.1.notMem_range_leaf ⟨a, h.symm⟩
    dsimp only [M, M_c, u', v', P]
    simp only [Subtype.ext_iff, hno1, hno2, h_ua, or_false]
    tauto
  have h₂ : ∀ x y : CutCherryVerts N' a b,
      (netDigraph' N₂).Adj x y ↔ P x.1.1 y.1.1 := fun x y ↦ by
    rw [cut_adj_iff' N' hr_con, csa_adj_iff N huv ho, or_assoc]
    have hno : ¬ (∃ hin2' : netInDeg' N' (netLeafParent' N' b) = 2,
        x.1 = netOtherParent' N' hr_con hin2' ∧ y.1 = (netLeaf' N') b) :=
      fun ⟨h, _⟩ ↦ absurd h hne2'
    rw [iff_false_intro hno]
    dsimp only [N', N₂, P]
    simp only [or_false, Subtype.ext_iff, hgp_eq, csa_leaf_val]
  have hiso := isoOfValEquiv (fun x : ContractVerts M u' v' ↦ x.1.1)
    (fun y : CutCherryVerts N' a b ↦ y.1.1) (Subtype.val_injective.comp Subtype.val_injective)
    (Equiv.refl _) vEquiv (fun _ ↦ rfl) P h₁ h₂ fun x ↦ by
      rw [csa_leaf_val, cutReticulatedCherry_leaf_val, cutReticulatedCherry_leaf_val, csa_leaf_val]
      rfl
  dsimp only [M_c, N₂, N', netCSA] at hiso
  exact net_isOrchard_of_cut_step hr_con (net_isOrchard_of_iso ho_Mc hiso)

private lemma lemo1_aux :
    ∀ n : ℕ, ∀ {X : Type u} {V : Type v} [Fintype V]
      (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard),
      Fintype.card V = n →
      @PhylogeneticNetwork.IsOrchard X (ContractVerts N u v)
        (by classical exact inferInstance) (contractStackArc N huv ho) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X V _ N u v huv ho hcard
    classical
    have huv' := (N.isStackArc_iff).mp huv
    have hcard1 : 1 < Fintype.card V :=
      Fintype.one_lt_card_iff.mpr ⟨u, v, N.acyclic.isLoopless.ne_of_adj huv'.2.2⟩
    rcases (N.hasReduciblePair_iff).mp (ho.exists_reduciblePair_of_one_lt_card hcard1) with
        ⟨a, b, hc⟩ | ⟨a, b, hr⟩
    · exact lemo1_cherry_case N huv ho hc (fun M _ _ huv_M ho_M hlt ↦
        ih _ (hcard ▸ hlt) M huv_M ho_M rfl)
    · by_cases hpb_v : N.leafParent b = v
      · by_cases hin2 : N.digraph.inDegree (N.leafParent b) = 2
        · exact lemo1_cut_eq_typeI_case N huv ho hr hpb_v hin2
        · exact lemo1_cut_eq_typeII_case N huv ho hr hpb_v hin2 (fun M _ _ huv_M ho_M hlt ↦
            ih _ (hcard ▸ hlt) M huv_M ho_M rfl)
      · exact lemo1_cut_ne_case N huv ho hr hpb_v (fun M _ _ huv_M ho_M hlt ↦
          ih _ (hcard ▸ hlt) M huv_M ho_M rfl)

/-- **`Lemma lemo1`** (`orchard2.tex:198-201`): contracting a stack arc of an orchard network
yields an orchard phylogenetic network. -/
theorem lemo1 {X : Type u} {V : Type v} [Fintype V]
    (N : PhylogeneticNetwork X V) {u v : V} (huv : N.IsStackArc u v) (ho : N.IsOrchard) :
    @PhylogeneticNetwork.IsOrchard X (ContractVerts N u v)
      (by classical exact inferInstance) (contractStackArc N huv ho) :=
  lemo1_aux (Fintype.card V) N huv ho rfl

end Lemo1Proof

end

end Papers.arxiv_2012_00109
