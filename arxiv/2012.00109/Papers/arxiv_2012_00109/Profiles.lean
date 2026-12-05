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

public import Papers.arxiv_2012_00109.CutCherryOps

/-!
# Abstract Ancestral Tuples, Degree Balance, Root Extremality, and Ancestor Sets

This module develops the ancestral-tuple and ancestor-set machinery of Bai, Erdős, Semple, and
Steel (2020) (`arXiv:2012.00109`):

1. **Abstract tuple matching and cherry/cut updates (`orchard2.tex`, Lemma `tuple1`)**:
   `MatchesTuple` on raw `X → T → Option ℕ` functions (`none` representing `-`), `canonicalTuple`,
   `tupleReduce`, `tupleCutTypeI`, `tupleCutTypeII`, and `tuple1_cherry`, `tuple1_cut_typeI`,
   `tuple1_cut_typeII` (plus isomorphism variants).
2. **Degree balance and root extremality**:
   directed handshaking `sum_outDegree_eq_sum_inDegree`, root positivity `ancestralVec_root_pos`,
   dominance `ancestralVec_le_root`, and strict separation `exists_ancestralVec_lt_root` /
   `sum_ancestralVec_lt_root` showing no non-root vertex can clone the root.
3. **Ancestor sets `γ(x)` and repaired Lemma `lem_new` (`orchard2.tex`, Appendix)**:
   `ancestorSet`, cherry characterization `isCherry_iff_ancestorSet_eq`, and the repaired
   characterization `lem_new_repaired` of reticulated cherries whose reticulation parent has no
   reticulation grandparents, together with its `SameAncestralProfile` transfer lemma
   `isReticulatedCherry_of_sameAncestralProfile`.
-/

namespace Papers.arxiv_2012_00109

open Finset Function Relation

public section

section AbstractTuplesAndMatches

/-- A table `τ : X → T → Option ℕ` (where `none` represents `-`) matches the ancestral profile of
`N` if the populated columns `{j : T // ∀ x : X, (τ x j).isSome}` biject with `N.NonLeaf` while
matching all leaf path counts. -/
def MatchesTuple {X V T : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) (τ : X → T → Option ℕ) : Prop :=
  ∃ e : {j : T // ∀ x : X, (τ x j).isSome} ≃ N.NonLeaf,
    ∀ (j : {j : T // ∀ x : X, (τ x j).isSome}) (x : X),
      τ x j.1 = some (N.ancestralVec x (e j))

@[simp] theorem matchesTuple_iff {X V T : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) (τ : X → T → Option ℕ) :
    MatchesTuple N τ ↔
      ∃ e : {j : T // ∀ x : X, (τ x j).isSome} ≃ N.NonLeaf,
        ∀ (j : {j : T // ∀ x : X, (τ x j).isSome}) (x : X),
          τ x j.1 = some (N.ancestralVec x (e j)) := .rfl

/-- The canonical `Option ℕ` ancestral table of `N` indexed directly by `N.NonLeaf`. -/
noncomputable def canonicalTuple {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) : X → N.NonLeaf → Option ℕ :=
  fun x v ↦ some (N.ancestralVec x v)

@[simp] theorem canonicalTuple_apply {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) (x : X) (v : N.NonLeaf) :
    canonicalTuple N x v = some (N.ancestralVec x v) := by
  dsimp only [canonicalTuple]

theorem matchesTuple_canonicalTuple {X V : Type*} [Fintype V]
    (N : PhylogeneticNetwork X V) : MatchesTuple N (canonicalTuple N) := by
  rw [matchesTuple_iff]
  refine ⟨Equiv.subtypeUnivEquiv (fun v x ↦ by simp), fun j x ↦ by simp⟩

theorem MatchesTuple.sameAncestralProfile {X V₁ V₂ T : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    {τ : X → T → Option ℕ} (h₁ : MatchesTuple N₁ τ) (h₂ : MatchesTuple N₂ τ) :
    SameAncestralProfile N₁ N₂ := by
  rw [matchesTuple_iff] at h₁ h₂
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  rw [sameAncestralProfile_iff]
  refine ⟨e₁.symm.trans e₂, fun v x ↦ ?_⟩
  have h1 := he₁ (e₁.symm v) x
  have h2 := he₂ (e₁.symm v) x
  rw [e₁.apply_symm_apply] at h1
  exact Option.some.inj (h2.symm.trans h1)

theorem MatchesTuple.of_sameAncestralProfile {X V₁ V₂ T : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    {τ : X → T → Option ℕ} (h : SameAncestralProfile N₁ N₂) (hτ : MatchesTuple N₁ τ) :
    MatchesTuple N₂ τ := by
  rw [sameAncestralProfile_iff] at h
  rw [matchesTuple_iff] at hτ ⊢
  rcases h with ⟨π, hπ⟩
  rcases hτ with ⟨e, he⟩
  refine ⟨e.trans π, fun j x ↦ ?_⟩
  rw [he j x, Equiv.trans_apply, hπ (e j) x]

theorem MatchesTuple.of_iso {X V₁ V₂ T : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    {τ : X → T → Option ℕ} (φ : NetworkIso N₁ N₂) (hτ : MatchesTuple N₁ τ) :
    MatchesTuple N₂ τ :=
  hτ.of_sameAncestralProfile
    (sameAncestralProfile_of_isomorphic ((isomorphic_iff N₁ N₂).mpr (Nonempty.intro φ)))

theorem MatchesTuple.of_isomorphic {X V₁ V₂ T : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : PhylogeneticNetwork X V₁} {N₂ : PhylogeneticNetwork X V₂}
    {τ : X → T → Option ℕ} (hiso : Isomorphic N₁ N₂) (hτ : MatchesTuple N₁ τ) :
    MatchesTuple N₂ τ :=
  hτ.of_sameAncestralProfile (sameAncestralProfile_of_isomorphic hiso)

theorem sameAncestralProfile_iff_matchesTuple {X V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : PhylogeneticNetwork X V₁) (N₂ : PhylogeneticNetwork X V₂) :
    SameAncestralProfile N₁ N₂ ↔ MatchesTuple N₂ (canonicalTuple N₁) :=
  ⟨fun h ↦ (matchesTuple_canonicalTuple N₁).of_sameAncestralProfile h,
    fun h ↦ (matchesTuple_canonicalTuple N₁).sameAncestralProfile h⟩

/-- Tuple operation corresponding to reducing leaf `b` in a cherry `{a, b}`: removes row `b` and
replaces column `j` with `none`. -/
noncomputable def tupleReduce {X T : Type*} (τ : X → T → Option ℕ) (b : X) (j : T) :
    EraseLeaf X b → T → Option ℕ := by
  classical
  exact fun x i ↦ if i = j then none else τ x.1 i

@[simp] theorem tupleReduce_apply {X T : Type*} [DecidableEq T]
    (τ : X → T → Option ℕ) (b : X) (j : T) (x : EraseLeaf X b) (i : T) :
    tupleReduce τ b j x i = if i = j then none else τ x.1 i := by
  classical
  dsimp only [tupleReduce]
  by_cases h : i = j <;> simp [h]

theorem tupleReduce_apply_self {X T : Type*}
    (τ : X → T → Option ℕ) (b : X) (j : T) (x : EraseLeaf X b) :
    tupleReduce τ b j x j = none := by
  classical
  simp

theorem tupleReduce_apply_ne {X T : Type*}
    (τ : X → T → Option ℕ) (b : X) (j : T) (x : EraseLeaf X b) {i : T} (hij : i ≠ j) :
    tupleReduce τ b j x i = τ x.1 i := by
  classical
  simp [hij]

theorem tupleReduce_colUniform {X T : Type*} {τ : X → T → Option ℕ}
    (hcol : ∀ (i : T) (x y : X), (τ x i).isSome ↔ (τ y i).isSome) (b : X) (j : T) :
    ∀ (i : T) (x y : EraseLeaf X b),
      (tupleReduce τ b j x i).isSome ↔ (tupleReduce τ b j y i).isSome := by
  classical
  intro i x y
  by_cases hij : i = j <;> simp [hij, hcol i x.1 y.1]

/-- Tuple operation corresponding to a Type-I cut of reticulated cherry `(a, b)`: sets columns
`j` and `k` to `none` and subtracts row `a` from row `b` via `Option.map₂ (· - ·)`. -/
noncomputable def tupleCutTypeI {X T : Type*} (τ : X → T → Option ℕ) (a b : X) (j k : T) :
    X → T → Option ℕ := by
  classical
  exact fun x i ↦
    if i = j ∨ i = k then none
    else if x = b then Option.map₂ (· - ·) (τ b i) (τ a i)
    else τ x i

@[simp] theorem tupleCutTypeI_apply {X T : Type*} [DecidableEq X] [DecidableEq T]
    (τ : X → T → Option ℕ) (a b : X) (j k : T) (x : X) (i : T) :
    tupleCutTypeI τ a b j k x i =
      if i = j ∨ i = k then none
      else if x = b then Option.map₂ (· - ·) (τ b i) (τ a i)
      else τ x i := by
  classical
  dsimp only [tupleCutTypeI]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hxb : x = b <;>
    simp [hij, hik, hxb]

theorem tupleCutTypeI_colUniform {X T : Type*} {τ : X → T → Option ℕ}
    (hcol : ∀ (i : T) (x y : X), (τ x i).isSome ↔ (τ y i).isSome)
    (a b : X) (j k : T) :
    ∀ (i : T) (x y : X),
      (tupleCutTypeI τ a b j k x i).isSome ↔ (tupleCutTypeI τ a b j k y i).isSome := by
  classical
  intro i x y
  by_cases hij : i = j ∨ i = k
  · simp [hij]
  · simp only [tupleCutTypeI_apply, hij, ↓reduceIte]
    have hba : (τ b i).isSome ↔ (τ a i).isSome := hcol i b a
    have hmap : (Option.map₂ (· - ·) (τ b i) (τ a i)).isSome ↔ (τ b i).isSome := by
      cases hbi : τ b i <;> cases hai : τ a i <;> simp_all
    by_cases hxb : x = b <;> by_cases hyb : y = b
    · simp [hxb, hyb]
    · simp [hxb, hyb, hmap, hcol i b y]
    · simp [hxb, hyb, hmap, hcol i x b]
    · simp [hxb, hyb, hcol i x y]

/-- Tuple operation corresponding to a Type-II cut of reticulated cherry `(a, b)`: sets column `j`
to `none` and subtracts row `a` from row `b` via `Option.map₂ (· - ·)`. -/
noncomputable def tupleCutTypeII {X T : Type*} (τ : X → T → Option ℕ) (a b : X) (j : T) :
    X → T → Option ℕ := by
  classical
  exact fun x i ↦
    if i = j then none
    else if x = b then Option.map₂ (· - ·) (τ b i) (τ a i)
    else τ x i

@[simp] theorem tupleCutTypeII_apply {X T : Type*} [DecidableEq X] [DecidableEq T]
    (τ : X → T → Option ℕ) (a b : X) (j : T) (x : X) (i : T) :
    tupleCutTypeII τ a b j x i =
      if i = j then none
      else if x = b then Option.map₂ (· - ·) (τ b i) (τ a i)
      else τ x i := by
  classical
  dsimp only [tupleCutTypeII]
  by_cases hij : i = j <;> by_cases hxb : x = b <;> simp [hij, hxb]

theorem tupleCutTypeII_colUniform {X T : Type*} {τ : X → T → Option ℕ}
    (hcol : ∀ (i : T) (x y : X), (τ x i).isSome ↔ (τ y i).isSome)
    (a b : X) (j : T) :
    ∀ (i : T) (x y : X),
      (tupleCutTypeII τ a b j x i).isSome ↔ (tupleCutTypeII τ a b j y i).isSome := by
  classical
  intro i x y
  by_cases hij : i = j
  · simp [hij]
  · simp only [tupleCutTypeII_apply, hij, ↓reduceIte]
    have hba : (τ b i).isSome ↔ (τ a i).isSome := hcol i b a
    have hmap : (Option.map₂ (· - ·) (τ b i) (τ a i)).isSome ↔ (τ b i).isSome := by
      cases hbi : τ b i <;> cases hai : τ a i <;> simp_all
    by_cases hxb : x = b <;> by_cases hyb : y = b
    · simp [hxb, hyb]
    · simp [hxb, hyb, hmap, hcol i b y]
    · simp [hxb, hyb, hmap, hcol i x b]
    · simp [hxb, hyb, hcol i x y]

private lemma pathCount_leaf_eq_one {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V)
    (x : X) : pathCount N.acyclic (N.leaf x) (N.leaf x) = 1 :=
  pathCount_self N.acyclic (N.leaf x)

private lemma pathCount_leaf_ne_zero {X V : Type*} [Fintype V] (N : PhylogeneticNetwork X V)
    {y x : X} (hyx : y ≠ x) : pathCount N.acyclic (N.leaf y) (N.leaf x) = 0 := by
  refine pathCount_eq_zero_of_not_reflTransGen _ fun hr ↦ ?_
  rcases ReflTransGen.cases_head hr with heq | ⟨z, hyz, _⟩
  · exact hyx (N.leaf.injective heq)
  · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree y) z hyz

private lemma adj_parent_b_iff {X V : Type*} [Fintype V] {N : PhylogeneticNetwork X V}
    {a b : X} (hr : N.IsReticulatedCherry a b) (w : V) :
    N.digraph.Adj (N.leafParent b) w ↔ w = N.leaf b := by
  have hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
  have hret := hr'.2.2.1
  rw [N.adj_iff_eq_retChild hret]
  have hcb := (N.adj_iff_eq_retChild hret).mp (N.leafParent_adj hr'.2.1 b)
  rw [hcb]

private lemma ancestralVec_cherry_parent_mem {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    (hp : N.leafParent b ∉ Set.range N.leaf) {x : X} (hx : x = a ∨ x = b) :
    N.ancestralVec x ⟨N.leafParent b, hp⟩ = 1 := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  rw [PhylogeneticNetwork.ancestralVec_apply]
  have hne : N.leafParent b ≠ N.leaf x := fun h ↦ hp ⟨x, h.symm⟩
  rw [pathCount_rec N.acyclic hne]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent b) u) =
      {N.leaf a, N.leaf b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, ← hc'.2.2]
    exact hc.adj_parent_iff u
  rw [hchildren, Finset.sum_pair (fun h ↦ hc'.1 (N.leaf.injective h))]
  rcases hx with rfl | rfl
  · rw [pathCount_leaf_eq_one, pathCount_leaf_ne_zero N hc'.1.symm]
  · rw [pathCount_leaf_ne_zero N hc'.1, pathCount_leaf_eq_one]

private lemma ancestralVec_cherry_parent_notMem {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    (hp : N.leafParent b ∉ Set.range N.leaf) {x : X} (hxa : x ≠ a) (hxb : x ≠ b) :
    N.ancestralVec x ⟨N.leafParent b, hp⟩ = 0 := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  rw [PhylogeneticNetwork.ancestralVec_apply]
  have hne : N.leafParent b ≠ N.leaf x := fun h ↦ hp ⟨x, h.symm⟩
  rw [pathCount_rec N.acyclic hne]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent b) u) =
      {N.leaf a, N.leaf b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, ← hc'.2.2]
    exact hc.adj_parent_iff u
  rw [hchildren, Finset.sum_pair (fun h ↦ hc'.1 (N.leaf.injective h)),
    pathCount_leaf_ne_zero N hxa.symm, pathCount_leaf_ne_zero N hxb.symm]

private lemma ancestralVec_retCherry_parent_b_eq {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hp : N.leafParent b ∉ Set.range N.leaf) :
    N.ancestralVec b ⟨N.leafParent b, hp⟩ = 1 := by
  classical
  rw [PhylogeneticNetwork.ancestralVec_apply]
  have hne : N.leafParent b ≠ N.leaf b := fun h ↦ hp ⟨b, h.symm⟩
  rw [pathCount_rec N.acyclic hne]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent b) u) =
      {N.leaf b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact adj_parent_b_iff hr u
  rw [hchildren, Finset.sum_singleton, pathCount_leaf_eq_one]

private lemma ancestralVec_retCherry_parent_b_ne {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hp : N.leafParent b ∉ Set.range N.leaf) {x : X} (hxb : x ≠ b) :
    N.ancestralVec x ⟨N.leafParent b, hp⟩ = 0 := by
  classical
  rw [PhylogeneticNetwork.ancestralVec_apply]
  have hne : N.leafParent b ≠ N.leaf x := fun h ↦ hp ⟨x, h.symm⟩
  rw [pathCount_rec N.acyclic hne]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent b) u) =
      {N.leaf b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact adj_parent_b_iff hr u
  rw [hchildren, Finset.sum_singleton, pathCount_leaf_ne_zero N hxb.symm]

private lemma ancestralVec_retCherry_parent_a_mem {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hpa : N.leafParent a ∉ Set.range N.leaf) {x : X} (hx : x = a ∨ x = b) :
    N.ancestralVec x ⟨N.leafParent a, hpa⟩ = 1 := by
  classical
  have hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
  have hpb : N.leafParent b ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hr'.2.1 b
  rw [PhylogeneticNetwork.ancestralVec_apply]
  have hne : N.leafParent a ≠ N.leaf x := fun h ↦ hpa ⟨x, h.symm⟩
  rw [pathCount_rec N.acyclic hne]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent a) u) =
      {N.leaf a, N.leafParent b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hr.adj_parent_a_iff u
  rw [hchildren, Finset.sum_pair (fun h ↦ hpb ⟨a, h⟩)]
  rcases hx with rfl | rfl
  · have hb0 := ancestralVec_retCherry_parent_b_ne hr hpb hr'.1
    rw [PhylogeneticNetwork.ancestralVec_apply] at hb0
    rw [pathCount_leaf_eq_one, hb0]
  · have hb1 := ancestralVec_retCherry_parent_b_eq hr hpb
    rw [PhylogeneticNetwork.ancestralVec_apply] at hb1
    rw [pathCount_leaf_ne_zero N hr'.1, hb1]

private lemma ancestralVec_retCherry_parent_a_notMem {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hpa : N.leafParent a ∉ Set.range N.leaf) {x : X} (hxa : x ≠ a) (hxb : x ≠ b) :
    N.ancestralVec x ⟨N.leafParent a, hpa⟩ = 0 := by
  classical
  have hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
  have hpb : N.leafParent b ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hr'.2.1 b
  rw [PhylogeneticNetwork.ancestralVec_apply]
  have hne : N.leafParent a ≠ N.leaf x := fun h ↦ hpa ⟨x, h.symm⟩
  rw [pathCount_rec N.acyclic hne]
  have hchildren : Finset.univ.filter (fun u : V ↦ N.digraph.Adj (N.leafParent a) u) =
      {N.leaf a, N.leafParent b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hr.adj_parent_a_iff u
  rw [hchildren, Finset.sum_pair (fun h ↦ hpb ⟨a, h⟩)]
  have hb0 := ancestralVec_retCherry_parent_b_ne hr hpb hxb
  rw [PhylogeneticNetwork.ancestralVec_apply] at hb0
  rw [pathCount_leaf_ne_zero N hxa.symm, hb0]

private lemma swap_matchesTuple {X V T : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} [DecidableEq N.NonLeaf] {τ : X → T → Option ℕ}
    (e : {i : T // ∀ x : X, (τ x i).isSome} ≃ N.NonLeaf)
    (he : ∀ (i : {i : T // ∀ x : X, (τ x i).isSome}) (x : X),
      τ x i.1 = some (N.ancestralVec x (e i)))
    (j : {i : T // ∀ x : X, (τ x i).isSome}) (v : N.NonLeaf)
    (hvec : ∀ x : X, N.ancestralVec x (e j) = N.ancestralVec x v) :
    ∀ (i : {i : T // ∀ x : X, (τ x i).isSome}) (x : X),
      τ x i.1 = some (N.ancestralVec x ((e.trans (Equiv.swap (e j) v)) i)) := by
  intro i x
  rw [he i x, Equiv.trans_apply]
  by_cases h1 : e i = e j
  · rw [h1, Equiv.swap_apply_left, hvec x]
  · by_cases h2 : e i = v
    · rw [h2, Equiv.swap_apply_right, hvec x]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private noncomputable def reduceCherryNonLeafEquiv {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    {v : N.NonLeaf // v.1 ≠ N.leafParent b} ≃ (reduceCherry N hc).NonLeaf :=
  { toFun := fun v ↦
      ⟨⟨v.1.1, fun hb ↦ v.1.2 ⟨b, hb.symm⟩, v.2⟩, by
        rintro ⟨x, hx⟩
        exact v.1.2 ⟨x.1, (reduceCherry_leaf_val N hc x).symm.trans (congrArg Subtype.val hx)⟩⟩
    invFun := fun w ↦
      ⟨⟨w.1.1, by
        rintro ⟨x, hx⟩
        by_cases hxb : x = b
        · exact w.1.2.1 (hx.symm.trans (congrArg N.leaf hxb))
        · exact w.2 ⟨⟨x, hxb⟩, Subtype.ext (by
            rw [reduceCherry_leaf_val]; exact hx)⟩⟩, w.1.2.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private noncomputable def cutCherryNonLeafEquivTypeI {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    {v : N.NonLeaf // v.1 ≠ N.leafParent a ∧ v.1 ≠ N.leafParent b} ≃
      (cutReticulatedCherry N hr).NonLeaf :=
  { toFun := fun v ↦
      ⟨⟨v.1.1, v.2.1, fun _ ↦ v.2.2⟩, by
        rintro ⟨x, hx⟩
        exact v.1.2 ⟨x, (cutReticulatedCherry_leaf_val N hr x).symm.trans
          (congrArg Subtype.val hx)⟩⟩
    invFun := fun w ↦
      ⟨⟨w.1.1, by
        rintro ⟨x, hx⟩
        exact w.2 ⟨x, Subtype.ext (by rw [cutReticulatedCherry_leaf_val]; exact hx)⟩⟩,
        ⟨w.1.2.1, w.1.2.2 hin2⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private noncomputable def cutCherryNonLeafEquivTypeII {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    {v : N.NonLeaf // v.1 ≠ N.leafParent a} ≃ (cutReticulatedCherry N hr).NonLeaf :=
  { toFun := fun v ↦
      ⟨⟨v.1.1, v.2, fun h ↦ absurd h hne2⟩, by
        rintro ⟨x, hx⟩
        exact v.1.2 ⟨x, (cutReticulatedCherry_leaf_val N hr x).symm.trans
          (congrArg Subtype.val hx)⟩⟩
    invFun := fun w ↦
      ⟨⟨w.1.1, by
        rintro ⟨x, hx⟩
        exact w.2 ⟨x, Subtype.ext (by rw [cutReticulatedCherry_leaf_val]; exact hx)⟩⟩,
        w.1.2.1⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- Lemma `tuple1` (i) (`orchard2.tex:274-287`): reducing leaf `b` in a cherry `{a, b}` transforms
any matching column-uniform `Option ℕ` tuple table via `tupleReduce`. -/
theorem tuple1_cherry {X V T : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ)
    (hcol : ∀ (i : T) (x y : X), (τ x i).isSome ↔ (τ y i).isSome)
    {j : T} (hja : τ a j = some 1) (hjb : τ b j = some 1)
    (hj0 : ∀ x : X, x ≠ a → x ≠ b → τ x j = some 0) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    MatchesTuple (reduceCherry N hc) (tupleReduce τ b j) := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  have hp : N.leafParent b ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hc'.2.1 b
  let pNL : N.NonLeaf := ⟨N.leafParent b, hp⟩
  have hj_some : ∀ x : X, (τ x j).isSome := by
    intro x
    by_cases hxa : x = a
    · simp [hxa, hja]
    · by_cases hxb : x = b
      · simp [hxb, hjb]
      · simp [hj0 x hxa hxb]
  let j' : {i : T // ∀ x : X, (τ x i).isSome} := ⟨j, hj_some⟩
  rw [matchesTuple_iff] at hτ ⊢
  rcases hτ with ⟨e, he⟩
  have hvec_j : ∀ x : X, N.ancestralVec x (e j') = N.ancestralVec x pNL := by
    intro x
    have hs := he j' x
    change τ x j = some (N.ancestralVec x (e j')) at hs
    by_cases hxa : x = a
    · subst hxa
      rw [hja] at hs
      rw [ancestralVec_cherry_parent_mem hc hp (Or.inl rfl)]
      exact (Option.some.inj hs).symm
    · by_cases hxb : x = b
      · subst hxb
        rw [hjb] at hs
        rw [ancestralVec_cherry_parent_mem hc hp (Or.inr rfl)]
        exact (Option.some.inj hs).symm
      · rw [hj0 x hxa hxb] at hs
        rw [ancestralVec_cherry_parent_notMem hc hp hxa hxb]
        exact (Option.some.inj hs).symm
  let e₁ : {i : T // ∀ x : X, (τ x i).isSome} ≃ N.NonLeaf :=
    e.trans (Equiv.swap (e j') pNL)
  have he₁ : ∀ (i : {i : T // ∀ x : X, (τ x i).isSome}) (x : X),
      τ x i.1 = some (N.ancestralVec x (e₁ i)) :=
    swap_matchesTuple e he j' pNL hvec_j
  have he₁_j : e₁ j' = pNL := by
    dsimp only [e₁]
    rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have hdom : ∀ i : T, (∀ x : EraseLeaf X b, (tupleReduce τ b j x i).isSome) ↔
      (i ≠ j ∧ ∀ x : X, (τ x i).isSome) := by
    intro i
    refine ⟨fun h ↦ ?_, fun ⟨hij, hsome⟩ x ↦ by simp [hij, hsome x.1]⟩
    have ha := h ⟨a, hc'.1⟩
    by_cases hij : i = j
    · simp [hij] at ha
    · refine ⟨hij, fun x ↦ ?_⟩
      simp only [tupleReduce_apply_ne τ b j ⟨a, hc'.1⟩ hij] at ha
      exact (hcol i x a).mpr ha
  let e_dom : {i : T // ∀ x : EraseLeaf X b, (tupleReduce τ b j x i).isSome} ≃
      {i : {i : T // ∀ x : X, (τ x i).isSome} // i ≠ j'} :=
    { toFun := fun i ↦ ⟨⟨i.1, ((hdom i.1).mp i.2).2⟩, fun heq ↦
        ((hdom i.1).mp i.2).1 (congrArg Subtype.val heq)⟩
      invFun := fun i ↦ ⟨i.1.1, (hdom i.1.1).mpr ⟨fun heq ↦ i.2 (Subtype.ext heq), i.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e_mid : {i : {i : T // ∀ x : X, (τ x i).isSome} // i ≠ j'} ≃
      {v : N.NonLeaf // v.1 ≠ N.leafParent b} :=
    { toFun := fun i ↦ ⟨e₁ i.1, fun heq ↦ i.2 (e₁.injective ((Subtype.ext heq).trans he₁_j.symm))⟩
      invFun := fun v ↦ ⟨e₁.symm v.1, fun heq ↦ v.2 (by
        have h1 : e₁ (e₁.symm v.1) = e₁ j' := congrArg e₁ heq
        rw [e₁.apply_symm_apply, he₁_j] at h1
        exact congrArg Subtype.val h1)⟩
      left_inv := fun i ↦ Subtype.ext (e₁.symm_apply_apply i.1)
      right_inv := fun v ↦ Subtype.ext (e₁.apply_symm_apply v.1) }
  let e_all := e_dom.trans (e_mid.trans (reduceCherryNonLeafEquiv hc))
  refine ⟨e_all, fun i x ↦ ?_⟩
  have hij : i.1 ≠ j := ((hdom i.1).mp i.2).1
  have hstep : τ x.1 i.1 = some (N.ancestralVec x.1 (e₁ (e_dom i).1)) :=
    he₁ (e_dom i).1 x.1
  rw [tupleReduce_apply_ne τ b j x hij, hstep]
  congr 1
  rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
  exact (reduceCherry_pathCount_eq N hc (e_all i).1 x).symm

theorem tuple1_cherry_canonical {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b) :
    let _inst : Fintype (ReduceCherryVerts N b) := by classical exact inferInstance
    let hp : N.leafParent b ∉ Set.range N.leaf :=
      N.leafParent_notMem_range_leaf ((PhylogeneticNetwork.isCherry_iff N).mp hc).2.1 b
    MatchesTuple (reduceCherry N hc) (tupleReduce (canonicalTuple N) b ⟨N.leafParent b, hp⟩) := by
  classical
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  have hp : N.leafParent b ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hc'.2.1 b
  refine tuple1_cherry hc (matchesTuple_canonicalTuple N) (fun _ _ _ ↦ Iff.rfl) ?_ ?_ ?_
  · rw [canonicalTuple_apply, ancestralVec_cherry_parent_mem hc hp (Or.inl rfl)]
  · rw [canonicalTuple_apply, ancestralVec_cherry_parent_mem hc hp (Or.inr rfl)]
  · intro x hxa hxb
    rw [canonicalTuple_apply, ancestralVec_cherry_parent_notMem hc hp hxa hxb]

theorem tuple1_cherry_iso {X V V' T : Type*} [Fintype V] [Fintype V']
    {N : PhylogeneticNetwork X V} {a b : X} (hc : N.IsCherry a b)
    {N' : PhylogeneticNetwork (EraseLeaf X b) V'}
    (φ : @NetworkIso (EraseLeaf X b) (ReduceCherryVerts N b) V'
      (by classical exact inferInstance) _ (reduceCherry N hc) N')
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ)
    (hcol : ∀ (i : T) (x y : X), (τ x i).isSome ↔ (τ y i).isSome)
    {j : T} (hja : τ a j = some 1) (hjb : τ b j = some 1)
    (hj0 : ∀ x : X, x ≠ a → x ≠ b → τ x j = some 0) :
    MatchesTuple N' (tupleReduce τ b j) :=
  @MatchesTuple.of_iso (EraseLeaf X b) (ReduceCherryVerts N b) V' T
    (by classical exact inferInstance) _ (reduceCherry N hc) N' (tupleReduce τ b j) φ
    (tuple1_cherry hc hτ hcol hja hjb hj0)

/-- Lemma `tuple1` (ii)(I) (`orchard2.tex:274-287`): Type-I cut of a reticulated cherry `(a, b)`
(when `inDegree (leafParent b) = 2`) transforms any matching tuple table via `tupleCutTypeI`. -/
theorem tuple1_cut_typeI {X V T : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2)
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ)
    {j k : T} (hja : τ a j = some 1) (hjb : τ b j = some 1)
    (hj0 : ∀ x : X, x ≠ a → x ≠ b → τ x j = some 0)
    (hkb : τ b k = some 1) (hk0 : ∀ x : X, x ≠ b → τ x k = some 0) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    MatchesTuple (cutReticulatedCherry N hr) (tupleCutTypeI τ a b j k) := by
  classical
  have hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
  have hpa : N.leafParent a ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hr'.2.1 a
  have hpb : N.leafParent b ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hr'.2.1 b
  let paNL : N.NonLeaf := ⟨N.leafParent a, hpa⟩
  let pbNL : N.NonLeaf := ⟨N.leafParent b, hpb⟩
  have hpab_ne : paNL ≠ pbNL := fun heq ↦ by
    have hval : N.leafParent a = N.leafParent b := congrArg Subtype.val heq
    exact N.acyclic.isLoopless.not_adj_self _ (hval ▸ hr'.2.2.2)
  have hj_some : ∀ x : X, (τ x j).isSome := fun x ↦ by
    by_cases hxa : x = a
    · simp [hxa, hja]
    · by_cases hxb : x = b <;> simp [hxb, hjb, hj0, hxa]
  have hk_some : ∀ x : X, (τ x k).isSome := fun x ↦ by
    by_cases hxb : x = b
    · simp [hxb, hkb]
    · simp [hk0 x hxb]
  let j' : {i : T // ∀ x : X, (τ x i).isSome} := ⟨j, hj_some⟩
  let k' : {i : T // ∀ x : X, (τ x i).isSome} := ⟨k, hk_some⟩
  have hjk_ne : j' ≠ k' := fun heq ↦ by
    have hval : j = k := congrArg Subtype.val heq
    have h1 := hja
    rw [hval, hk0 a hr'.1] at h1
    cases h1
  rw [matchesTuple_iff] at hτ ⊢
  rcases hτ with ⟨e, he⟩
  have hvec_j : ∀ x : X, N.ancestralVec x (e j') = N.ancestralVec x paNL := by
    intro x
    have hs := he j' x
    change τ x j = some (N.ancestralVec x (e j')) at hs
    by_cases hxa : x = a
    · subst hxa
      rw [hja] at hs
      rw [ancestralVec_retCherry_parent_a_mem hr hpa (Or.inl rfl)]
      exact (Option.some.inj hs).symm
    · by_cases hxb : x = b
      · subst hxb
        rw [hjb] at hs
        rw [ancestralVec_retCherry_parent_a_mem hr hpa (Or.inr rfl)]
        exact (Option.some.inj hs).symm
      · rw [hj0 x hxa hxb] at hs
        rw [ancestralVec_retCherry_parent_a_notMem hr hpa hxa hxb]
        exact (Option.some.inj hs).symm
  let e₁ : {i : T // ∀ x : X, (τ x i).isSome} ≃ N.NonLeaf :=
    e.trans (Equiv.swap (e j') paNL)
  have he₁ : ∀ (i : {i : T // ∀ x : X, (τ x i).isSome}) (x : X),
      τ x i.1 = some (N.ancestralVec x (e₁ i)) :=
    swap_matchesTuple e he j' paNL hvec_j
  have he₁_j : e₁ j' = paNL := by
    dsimp only [e₁]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have hvec_k : ∀ x : X, N.ancestralVec x (e₁ k') = N.ancestralVec x pbNL := by
    intro x
    have hs := he₁ k' x
    change τ x k = some (N.ancestralVec x (e₁ k')) at hs
    by_cases hxb : x = b
    · subst hxb
      rw [hkb] at hs
      rw [ancestralVec_retCherry_parent_b_eq hr hpb]
      exact (Option.some.inj hs).symm
    · rw [hk0 x hxb] at hs
      rw [ancestralVec_retCherry_parent_b_ne hr hpb hxb]
      exact (Option.some.inj hs).symm
  let e₂ : {i : T // ∀ x : X, (τ x i).isSome} ≃ N.NonLeaf :=
    e₁.trans (Equiv.swap (e₁ k') pbNL)
  have he₂ : ∀ (i : {i : T // ∀ x : X, (τ x i).isSome}) (x : X),
      τ x i.1 = some (N.ancestralVec x (e₂ i)) :=
    swap_matchesTuple e₁ he₁ k' pbNL hvec_k
  have he₂_j : e₂ j' = paNL := by
    dsimp only [e₂]
    rw [Equiv.trans_apply, he₁_j]
    have hne1 : paNL ≠ e₁ k' := fun heq ↦ hjk_ne (e₁.injective (he₁_j.trans heq))
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hpab_ne]
  have he₂_k : e₂ k' = pbNL := by
    dsimp only [e₂]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have hdom : ∀ i : T, (∀ x : X, (tupleCutTypeI τ a b j k x i).isSome) ↔
      (i ≠ j ∧ i ≠ k ∧ ∀ x : X, (τ x i).isSome) := by
    intro i
    refine ⟨fun h ↦ ?_, fun ⟨hij, hik, hsome⟩ x ↦ ?_⟩
    · have hb := h b
      by_cases hij : i = j
      · simp [hij] at hb
      · by_cases hik : i = k
        · simp [hik] at hb
        · refine ⟨hij, hik, fun x ↦ ?_⟩
          by_cases hxb : x = b
          · rw [hxb]
            simp only [tupleCutTypeI_apply, hij, hik, or_self, ↓reduceIte] at hb
            cases hbi : τ b i <;> simp_all
          · have hx := h x
            simp only [tupleCutTypeI_apply, hij, hik, or_self, ↓reduceIte, hxb] at hx
            exact hx
    · simp only [tupleCutTypeI_apply, hij, hik, or_self, ↓reduceIte]
      by_cases hxb : x = b
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hxb hn)]
        cases hbi : τ b i <;> cases hai : τ a i <;> simp_all
      · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hxb)]; exact hsome x
  let e_dom : {i : T // ∀ x : X, (tupleCutTypeI τ a b j k x i).isSome} ≃
      {i : {i : T // ∀ x : X, (τ x i).isSome} // i ≠ j' ∧ i ≠ k'} :=
    { toFun := fun i ↦ ⟨⟨i.1, ((hdom i.1).mp i.2).2.2⟩,
        fun heq ↦ ((hdom i.1).mp i.2).1 (congrArg Subtype.val heq),
        fun heq ↦ ((hdom i.1).mp i.2).2.1 (congrArg Subtype.val heq)⟩
      invFun := fun i ↦ ⟨i.1.1, (hdom i.1.1).mpr
        ⟨fun heq ↦ i.2.1 (Subtype.ext heq), fun heq ↦ i.2.2 (Subtype.ext heq), i.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e_mid : {i : {i : T // ∀ x : X, (τ x i).isSome} // i ≠ j' ∧ i ≠ k'} ≃
      {v : N.NonLeaf // v.1 ≠ N.leafParent a ∧ v.1 ≠ N.leafParent b} :=
    { toFun := fun i ↦ ⟨e₂ i.1,
        fun heq ↦ i.2.1 (e₂.injective ((Subtype.ext heq).trans he₂_j.symm)),
        fun heq ↦ i.2.2 (e₂.injective ((Subtype.ext heq).trans he₂_k.symm))⟩
      invFun := fun v ↦ ⟨e₂.symm v.1,
        fun heq ↦ v.2.1 (congrArg Subtype.val ((e₂.apply_symm_apply v.1).symm.trans
          ((congrArg e₂ heq).trans he₂_j))),
        fun heq ↦ v.2.2 (congrArg Subtype.val ((e₂.apply_symm_apply v.1).symm.trans
          ((congrArg e₂ heq).trans he₂_k)))⟩
      left_inv := fun i ↦ Subtype.ext (e₂.symm_apply_apply i.1)
      right_inv := fun v ↦ Subtype.ext (e₂.apply_symm_apply v.1) }
  let e_all := e_dom.trans (e_mid.trans (cutCherryNonLeafEquivTypeI hr hin2))
  refine ⟨e_all, fun i x ↦ ?_⟩
  have hij : i.1 ≠ j := ((hdom i.1).mp i.2).1
  have hik : i.1 ≠ k := ((hdom i.1).mp i.2).2.1
  simp only [tupleCutTypeI_apply, hij, hik, or_self, ↓reduceIte]
  let i' : {i : T // ∀ x : X, (τ x i).isSome} := (e_dom i).1
  let v := e₂ i'
  by_cases hxb : x = b
  · subst hxb
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    have hsb : τ x i.1 = some (N.ancestralVec x v) := he₂ i' x
    have hsa : τ a i.1 = some (N.ancestralVec a v) := he₂ i' a
    rw [hsb, hsa]
    dsimp only [Option.map₂, Option.bind, Option.map]
    congr 1
    have hpc := cutReticulatedCherry_pathCount_b_of_notMem_range_leaf N hr (e_all i).1 v.2
    have hval : (e_all i).1.1 = v.1 := rfl
    rw [hval] at hpc
    rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply,
      PhylogeneticNetwork.ancestralVec_apply]
    omega
  · have hsx : τ x i.1 = some (N.ancestralVec x v) := he₂ i' x
    rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hxb), hsx]
    congr 1
    rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
    exact (cutReticulatedCherry_pathCount_ne N hr (e_all i).1 hxb).symm

theorem tuple1_cut_typeI_canonical {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    let hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
    let pa : N.NonLeaf := ⟨N.leafParent a, N.leafParent_notMem_range_leaf hr'.2.1 a⟩
    let pb : N.NonLeaf := ⟨N.leafParent b, N.leafParent_notMem_range_leaf hr'.2.1 b⟩
    MatchesTuple (cutReticulatedCherry N hr) (tupleCutTypeI (canonicalTuple N) a b pa pb) := by
  classical
  have hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
  have hpa : N.leafParent a ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hr'.2.1 a
  have hpb : N.leafParent b ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hr'.2.1 b
  let pa : N.NonLeaf := ⟨N.leafParent a, hpa⟩
  let pb : N.NonLeaf := ⟨N.leafParent b, hpb⟩
  refine tuple1_cut_typeI hr hin2 (matchesTuple_canonicalTuple N) ?_ ?_ ?_ ?_ ?_
  · rw [canonicalTuple_apply, ancestralVec_retCherry_parent_a_mem hr hpa (Or.inl rfl)]
  · rw [canonicalTuple_apply, ancestralVec_retCherry_parent_a_mem hr hpa (Or.inr rfl)]
  · intro x hxa hxb
    rw [canonicalTuple_apply, ancestralVec_retCherry_parent_a_notMem hr hpa hxa hxb]
  · rw [canonicalTuple_apply, ancestralVec_retCherry_parent_b_eq hr hpb]
  · intro x hxb
    rw [canonicalTuple_apply, ancestralVec_retCherry_parent_b_ne hr hpb hxb]

theorem tuple1_cut_typeI_iso {X V V' T : Type*} [Fintype V] [Fintype V']
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hin2 : N.digraph.inDegree (N.leafParent b) = 2)
    {N' : PhylogeneticNetwork X V'}
    (φ : @NetworkIso X (CutCherryVerts N a b) V'
      (by classical exact inferInstance) _ (cutReticulatedCherry N hr) N')
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ)
    {j k : T} (hja : τ a j = some 1) (hjb : τ b j = some 1)
    (hj0 : ∀ x : X, x ≠ a → x ≠ b → τ x j = some 0)
    (hkb : τ b k = some 1) (hk0 : ∀ x : X, x ≠ b → τ x k = some 0) :
    MatchesTuple N' (tupleCutTypeI τ a b j k) :=
  @MatchesTuple.of_iso X (CutCherryVerts N a b) V' T
    (by classical exact inferInstance) _ (cutReticulatedCherry N hr) N'
    (tupleCutTypeI τ a b j k) φ (tuple1_cut_typeI hr hin2 hτ hja hjb hj0 hkb hk0)

/-- Lemma `tuple1` (ii)(II) (`orchard2.tex:274-287`): Type-II cut of a reticulated cherry `(a, b)`
(when `inDegree (leafParent b) ≠ 2`) transforms any matching tuple table via `tupleCutTypeII`. -/
theorem tuple1_cut_typeII {X V T : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2)
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ)
    {j : T} (hja : τ a j = some 1) (hjb : τ b j = some 1)
    (hj0 : ∀ x : X, x ≠ a → x ≠ b → τ x j = some 0) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    MatchesTuple (cutReticulatedCherry N hr) (tupleCutTypeII τ a b j) := by
  classical
  have hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
  have hpa : N.leafParent a ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hr'.2.1 a
  let paNL : N.NonLeaf := ⟨N.leafParent a, hpa⟩
  have hj_some : ∀ x : X, (τ x j).isSome := fun x ↦ by
    by_cases hxa : x = a
    · simp [hxa, hja]
    · by_cases hxb : x = b <;> simp [hxb, hjb, hj0, hxa]
  let j' : {i : T // ∀ x : X, (τ x i).isSome} := ⟨j, hj_some⟩
  rw [matchesTuple_iff] at hτ ⊢
  rcases hτ with ⟨e, he⟩
  have hvec_j : ∀ x : X, N.ancestralVec x (e j') = N.ancestralVec x paNL := by
    intro x
    have hs := he j' x
    change τ x j = some (N.ancestralVec x (e j')) at hs
    by_cases hxa : x = a
    · subst hxa
      rw [hja] at hs
      rw [ancestralVec_retCherry_parent_a_mem hr hpa (Or.inl rfl)]
      exact (Option.some.inj hs).symm
    · by_cases hxb : x = b
      · subst hxb
        rw [hjb] at hs
        rw [ancestralVec_retCherry_parent_a_mem hr hpa (Or.inr rfl)]
        exact (Option.some.inj hs).symm
      · rw [hj0 x hxa hxb] at hs
        rw [ancestralVec_retCherry_parent_a_notMem hr hpa hxa hxb]
        exact (Option.some.inj hs).symm
  let e₁ : {i : T // ∀ x : X, (τ x i).isSome} ≃ N.NonLeaf :=
    e.trans (Equiv.swap (e j') paNL)
  have he₁ : ∀ (i : {i : T // ∀ x : X, (τ x i).isSome}) (x : X),
      τ x i.1 = some (N.ancestralVec x (e₁ i)) :=
    swap_matchesTuple e he j' paNL hvec_j
  have he₁_j : e₁ j' = paNL := by
    dsimp only [e₁]; rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have hdom : ∀ i : T, (∀ x : X, (tupleCutTypeII τ a b j x i).isSome) ↔
      (i ≠ j ∧ ∀ x : X, (τ x i).isSome) := by
    intro i
    refine ⟨fun h ↦ ?_, fun ⟨hij, hsome⟩ x ↦ ?_⟩
    · have hb := h b
      by_cases hij : i = j
      · simp [hij] at hb
      · refine ⟨hij, fun x ↦ ?_⟩
        by_cases hxb : x = b
        · rw [hxb]
          simp only [tupleCutTypeII_apply, hij, ↓reduceIte] at hb
          cases hbi : τ b i <;> simp_all
        · have hx := h x
          simp only [tupleCutTypeII_apply, hij, ↓reduceIte, hxb] at hx
          exact hx
    · simp only [tupleCutTypeII_apply, hij, ↓reduceIte]
      by_cases hxb : x = b
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hxb hn)]
        cases hbi : τ b i <;> cases hai : τ a i <;> simp_all
      · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hxb)]; exact hsome x
  let e_dom : {i : T // ∀ x : X, (tupleCutTypeII τ a b j x i).isSome} ≃
      {i : {i : T // ∀ x : X, (τ x i).isSome} // i ≠ j'} :=
    { toFun := fun i ↦ ⟨⟨i.1, ((hdom i.1).mp i.2).2⟩,
        fun heq ↦ ((hdom i.1).mp i.2).1 (congrArg Subtype.val heq)⟩
      invFun := fun i ↦ ⟨i.1.1, (hdom i.1.1).mpr ⟨fun heq ↦ i.2 (Subtype.ext heq), i.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e_mid : {i : {i : T // ∀ x : X, (τ x i).isSome} // i ≠ j'} ≃
      {v : N.NonLeaf // v.1 ≠ N.leafParent a} :=
    { toFun := fun i ↦ ⟨e₁ i.1,
        fun heq ↦ i.2 (e₁.injective ((Subtype.ext heq).trans he₁_j.symm))⟩
      invFun := fun v ↦ ⟨e₁.symm v.1,
        fun heq ↦ v.2 (congrArg Subtype.val ((e₁.apply_symm_apply v.1).symm.trans
          ((congrArg e₁ heq).trans he₁_j)))⟩
      left_inv := fun i ↦ Subtype.ext (e₁.symm_apply_apply i.1)
      right_inv := fun v ↦ Subtype.ext (e₁.apply_symm_apply v.1) }
  let e_all := e_dom.trans (e_mid.trans (cutCherryNonLeafEquivTypeII hr hne2))
  refine ⟨e_all, fun i x ↦ ?_⟩
  have hij : i.1 ≠ j := ((hdom i.1).mp i.2).1
  simp only [tupleCutTypeII_apply, hij, ↓reduceIte]
  let i' : {i : T // ∀ x : X, (τ x i).isSome} := (e_dom i).1
  let v := e₁ i'
  by_cases hxb : x = b
  · subst hxb
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    have hsb : τ x i.1 = some (N.ancestralVec x v) := he₁ i' x
    have hsa : τ a i.1 = some (N.ancestralVec a v) := he₁ i' a
    rw [hsb, hsa]
    dsimp only [Option.map₂, Option.bind, Option.map]
    congr 1
    have hpc := cutReticulatedCherry_pathCount_b_of_notMem_range_leaf N hr (e_all i).1 v.2
    have hval : (e_all i).1.1 = v.1 := rfl
    rw [hval] at hpc
    rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply,
      PhylogeneticNetwork.ancestralVec_apply]
    omega
  · have hsx : τ x i.1 = some (N.ancestralVec x v) := he₁ i' x
    rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hxb), hsx]
    congr 1
    rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
    exact (cutReticulatedCherry_pathCount_ne N hr (e_all i).1 hxb).symm

theorem tuple1_cut_typeII_canonical {X V : Type*} [Fintype V]
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2) :
    let _inst : Fintype (CutCherryVerts N a b) := by classical exact inferInstance
    let hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
    let pa : N.NonLeaf := ⟨N.leafParent a, N.leafParent_notMem_range_leaf hr'.2.1 a⟩
    MatchesTuple (cutReticulatedCherry N hr) (tupleCutTypeII (canonicalTuple N) a b pa) := by
  classical
  have hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
  have hpa : N.leafParent a ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hr'.2.1 a
  let pa : N.NonLeaf := ⟨N.leafParent a, hpa⟩
  refine tuple1_cut_typeII hr hne2 (matchesTuple_canonicalTuple N) ?_ ?_ ?_
  · rw [canonicalTuple_apply, ancestralVec_retCherry_parent_a_mem hr hpa (Or.inl rfl)]
  · rw [canonicalTuple_apply, ancestralVec_retCherry_parent_a_mem hr hpa (Or.inr rfl)]
  · intro x hxa hxb
    rw [canonicalTuple_apply, ancestralVec_retCherry_parent_a_notMem hr hpa hxa hxb]

theorem tuple1_cut_typeII_iso {X V V' T : Type*} [Fintype V] [Fintype V']
    {N : PhylogeneticNetwork X V} {a b : X} (hr : N.IsReticulatedCherry a b)
    (hne2 : N.digraph.inDegree (N.leafParent b) ≠ 2)
    {N' : PhylogeneticNetwork X V'}
    (φ : @NetworkIso X (CutCherryVerts N a b) V'
      (by classical exact inferInstance) _ (cutReticulatedCherry N hr) N')
    {τ : X → T → Option ℕ} (hτ : MatchesTuple N τ)
    {j : T} (hja : τ a j = some 1) (hjb : τ b j = some 1)
    (hj0 : ∀ x : X, x ≠ a → x ≠ b → τ x j = some 0) :
    MatchesTuple N' (tupleCutTypeII τ a b j) :=
  @MatchesTuple.of_iso X (CutCherryVerts N a b) V' T
    (by classical exact inferInstance) _ (cutReticulatedCherry N hr) N' (tupleCutTypeII τ a b j) φ
    (tuple1_cut_typeII hr hne2 hτ hja hjb hj0)

end AbstractTuplesAndMatches

section DegreeBalanceAndRoot

variable {X V : Type*} [Fintype V]

/-- Directed handshaking balance on a phylogenetic network: total outdegree equals total
indegree. -/
theorem PhylogeneticNetwork.sum_outDegree_eq_sum_inDegree (N : PhylogeneticNetwork X V) :
    ∑ v : V, N.digraph.outDegree v = ∑ v : V, N.digraph.inDegree v :=
  Digraph.sum_outDegree_eq_sum_inDegree N.digraph

private lemma pathCount_le_of_adj (N : PhylogeneticNetwork X V) {u c w : V}
    (huc : N.digraph.Adj u c) :
    pathCount N.acyclic c w ≤ pathCount N.acyclic u w := by
  classical
  by_cases huw : u = w
  · subst huw
    have hnot : ¬ ReflTransGen N.digraph.Adj c u := fun hcu ↦
      N.acyclic.not_transGen_self u (TransGen.head' huc hcu)
    rw [pathCount_eq_zero_of_not_reflTransGen _ hnot]
    exact Nat.zero_le _
  · rw [pathCount_rec N.acyclic huw]
    have hmem : c ∈ (by classical exact Finset.univ.filter fun z : V ↦ N.digraph.Adj u z) := by
      classical
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩
    exact Finset.single_le_sum (f := fun z : V ↦ pathCount N.acyclic z w)
      (fun _ _ ↦ Nat.zero_le _) hmem

private lemma pathCount_le_of_reflTransGen (N : PhylogeneticNetwork X V) {u v : V}
    (huv : ReflTransGen N.digraph.Adj u v) (w : V) :
    pathCount N.acyclic v w ≤ pathCount N.acyclic u w := by
  induction huv with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (pathCount_le_of_adj N hbc).trans ih

private lemma pathCount_le_root (N : PhylogeneticNetwork X V) (v w : V) :
    pathCount N.acyclic v w ≤ pathCount N.acyclic N.root w :=
  pathCount_le_of_reflTransGen N (N.root_reflTransGen v) w

private lemma pathCount_lt_root_exists_leaf (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) {v : V} (hv : v ≠ N.root) :
    ∃ x : X, pathCount N.acyclic v (N.leaf x) < pathCount N.acyclic N.root (N.leaf x) := by
  classical
  rcases ReflTransGen.cases_head (N.root_reflTransGen v) with heq | ⟨u₁, hru₁, hu₁v⟩
  · exact absurd heq.symm hv
  · have hout_root : N.digraph.outDegree N.root = 2 := by
      rcases N.root_outDegree with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h1 (Nat.ne_of_gt hcard)
      · exact h2
    let u₂ := N.otherChild N.root u₁
    have hu₂_ne : u₂ ≠ u₁ := N.otherChild_ne hout_root hru₁
    have hru₂ : N.digraph.Adj N.root u₂ := N.otherChild_adj hout_root hru₁
    obtain ⟨x, hx⟩ := N.exists_leaf_reflTransGen u₂
    have hne_rx : N.root ≠ N.leaf x := fun h ↦
      N.root_notMem_range_leaf_of_one_lt_card hcard ⟨x, h.symm⟩
    have hchildren : Finset.univ.filter (fun c : V ↦ N.digraph.Adj N.root c) = {u₁, u₂} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hrc ↦ ?_, fun h ↦ h.elim (· ▸ hru₁) (· ▸ hru₂)⟩
      by_cases hc1 : c = u₁
      · exact Or.inl hc1
      · exact Or.inr (N.eq_otherChild_of_adj_ne hout_root hru₁ hrc hc1)
    have hsum : pathCount N.acyclic N.root (N.leaf x) =
        pathCount N.acyclic u₁ (N.leaf x) + pathCount N.acyclic u₂ (N.leaf x) := by
      rw [pathCount_rec N.acyclic hne_rx, hchildren, Finset.sum_pair hu₂_ne.symm]
    have hle := pathCount_le_of_reflTransGen N hu₁v (N.leaf x)
    have hpos : 0 < pathCount N.acyclic u₂ (N.leaf x) :=
      (pathCount_pos_iff_reflTransGen N.acyclic u₂ (N.leaf x)).mpr hx
    refine ⟨x, ?_⟩
    omega

/-- Every leaf has strictly positive path count from `N.root`. -/
theorem PhylogeneticNetwork.ancestralVec_root_pos (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) (x : X) :
    0 < N.ancestralVec x ⟨N.root, N.root_notMem_range_leaf_of_one_lt_card hcard⟩ := by
  rw [PhylogeneticNetwork.ancestralVec_apply, pathCount_pos_iff_reflTransGen]
  exact N.root_reflTransGen (N.leaf x)

/-- The root dominates every non-leaf vertex entrywise in the ancestral profile. -/
theorem PhylogeneticNetwork.ancestralVec_le_root (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) (v : N.NonLeaf) (x : X) :
    N.ancestralVec x v ≤
      N.ancestralVec x ⟨N.root, N.root_notMem_range_leaf_of_one_lt_card hcard⟩ := by
  rw [PhylogeneticNetwork.ancestralVec_apply, PhylogeneticNetwork.ancestralVec_apply]
  exact pathCount_le_root N v.1 (N.leaf x)

/-- Every non-root non-leaf vertex has strictly fewer paths than the root to at least one leaf. -/
theorem PhylogeneticNetwork.exists_ancestralVec_lt_root (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) {v : N.NonLeaf} (hv : v.1 ≠ N.root) :
    ∃ x : X, N.ancestralVec x v <
      N.ancestralVec x ⟨N.root, N.root_notMem_range_leaf_of_one_lt_card hcard⟩ := by
  simp only [PhylogeneticNetwork.ancestralVec_apply]
  exact pathCount_lt_root_exists_leaf N hcard hv

/-- Every non-root non-leaf vertex has strictly smaller ancestral-tuple sum than the root. -/
theorem PhylogeneticNetwork.sum_ancestralVec_lt_root [Fintype X] (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) {v : N.NonLeaf} (hv : v.1 ≠ N.root) :
    ∑ x : X, N.ancestralVec x v <
      ∑ x : X, N.ancestralVec x ⟨N.root, N.root_notMem_range_leaf_of_one_lt_card hcard⟩ := by
  obtain ⟨x₀, hx₀⟩ := N.exists_ancestralVec_lt_root hcard hv
  exact Finset.sum_lt_sum
    (fun x _ ↦ N.ancestralVec_le_root hcard v x) ⟨x₀, Finset.mem_univ _, hx₀⟩

/-- No non-leaf vertex other than `N.root` can be a clone of `N.root`. -/
theorem PhylogeneticNetwork.root_eq_of_forall_ancestralVec_eq (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) {v : N.NonLeaf}
    (heq : ∀ x : X, N.ancestralVec x v =
      N.ancestralVec x ⟨N.root, N.root_notMem_range_leaf_of_one_lt_card hcard⟩) :
    v.1 = N.root := by
  by_contra hne
  obtain ⟨x, hx⟩ := N.exists_ancestralVec_lt_root hcard hne
  exact Nat.ne_of_lt hx (heq x)

end DegreeBalanceAndRoot

section AncestorSetsAndLemNew

variable {X V : Type*} [Fintype V]

/-- The ancestor set `γ(x)` of a leaf `x`: the non-leaf vertices reaching `x`. -/
def PhylogeneticNetwork.ancestorSet (N : PhylogeneticNetwork X V) (x : X) : Set N.NonLeaf :=
  {v : N.NonLeaf | 0 < N.ancestralVec x v}

theorem PhylogeneticNetwork.mem_ancestorSet_iff_ancestralVec_pos (N : PhylogeneticNetwork X V)
    {x : X} {v : N.NonLeaf} :
    v ∈ N.ancestorSet x ↔ 0 < N.ancestralVec x v := by
  dsimp only [PhylogeneticNetwork.ancestorSet]
  rfl

@[simp] theorem PhylogeneticNetwork.mem_ancestorSet_iff (N : PhylogeneticNetwork X V)
    {x : X} {v : N.NonLeaf} :
    v ∈ N.ancestorSet x ↔ ReflTransGen N.digraph.Adj v.1 (N.leaf x) := by
  rw [PhylogeneticNetwork.mem_ancestorSet_iff_ancestralVec_pos,
    PhylogeneticNetwork.ancestralVec_apply, pathCount_pos_iff_reflTransGen]

theorem PhylogeneticNetwork.root_mem_ancestorSet (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) (x : X) :
    (⟨N.root, N.root_notMem_range_leaf_of_one_lt_card hcard⟩ : N.NonLeaf) ∈ N.ancestorSet x := by
  rw [PhylogeneticNetwork.mem_ancestorSet_iff]
  exact N.root_reflTransGen (N.leaf x)

private lemma mem_ancestorSet_iff_reflTransGen_leafParent (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) {x : X} {v : N.NonLeaf} :
    v ∈ N.ancestorSet x ↔ ReflTransGen N.digraph.Adj v.1 (N.leafParent x) := by
  rw [PhylogeneticNetwork.mem_ancestorSet_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.tail (N.leafParent_adj hcard x)⟩
  have hne : v.1 ≠ N.leaf x := fun heq ↦ v.2 ⟨x, heq.symm⟩
  rcases ReflTransGen.cases_tail h with heq | ⟨u, hvu, hux⟩
  · exact absurd heq.symm hne
  · rw [(N.adj_leaf_iff hcard).mp hux] at hvu
    exact hvu

/-- Two distinct leaves `{a, b}` form a cherry if and only if `γ(a) = γ(b)`. -/
theorem PhylogeneticNetwork.isCherry_iff_ancestorSet_eq (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) {a b : X} (hab : a ≠ b) :
    N.IsCherry a b ↔ N.ancestorSet a = N.ancestorSet b := by
  refine ⟨fun hc ↦ ?_, fun heq ↦ ?_⟩
  · have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
    ext v
    rw [mem_ancestorSet_iff_reflTransGen_leafParent N hcard,
      mem_ancestorSet_iff_reflTransGen_leafParent N hcard, hc'.2.2]
  · let pa : N.NonLeaf := ⟨N.leafParent a, N.leafParent_notMem_range_leaf hcard a⟩
    let pb : N.NonLeaf := ⟨N.leafParent b, N.leafParent_notMem_range_leaf hcard b⟩
    have hpa_a : pa ∈ N.ancestorSet a :=
      (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mpr ReflTransGen.refl
    have hpb_b : pb ∈ N.ancestorSet b :=
      (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mpr ReflTransGen.refl
    have hpa_b : pa ∈ N.ancestorSet b := heq ▸ hpa_a
    have hpb_a : pb ∈ N.ancestorSet a := heq.symm ▸ hpb_b
    have h1 := (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mp hpa_b
    have h2 := (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mp hpb_a
    exact (N.isCherry_iff).mpr ⟨hab, hcard, N.acyclic.eq_of_reflTransGen h1 h2⟩

theorem PhylogeneticNetwork.isCherry_of_sameAncestralProfile {V' : Type*} [Fintype V']
    {N : PhylogeneticNetwork X V} {N' : PhylogeneticNetwork X V'}
    (hprof : SameAncestralProfile N N') {a b : X} (hc : N.IsCherry a b) :
    N'.IsCherry a b := by
  have hc' := (PhylogeneticNetwork.isCherry_iff N).mp hc
  have hcard' : 1 < Fintype.card V' :=
    Fintype.one_lt_card_iff.mpr ⟨N'.leaf a, N'.leaf b, fun h ↦ hc'.1 (N'.leaf.injective h)⟩
  rw [N'.isCherry_iff_ancestorSet_eq hcard' hc'.1]
  have heq := (N.isCherry_iff_ancestorSet_eq hc'.2.1 hc'.1).mp hc
  rw [sameAncestralProfile_iff] at hprof
  rcases hprof with ⟨π, hπ⟩
  ext w
  have hw_iff : ∀ x : X, w ∈ N'.ancestorSet x ↔ π.symm w ∈ N.ancestorSet x := fun x ↦ by
    rw [PhylogeneticNetwork.mem_ancestorSet_iff_ancestralVec_pos,
      PhylogeneticNetwork.mem_ancestorSet_iff_ancestralVec_pos]
    have h1 := hπ (π.symm w) x
    rw [π.apply_symm_apply] at h1
    rw [h1]
  rw [hw_iff a, hw_iff b, heq]

private lemma eq_leafParent_of_only_ancestorSet (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) {b : X} (_hret : N.IsReticulation (N.leafParent b))
    (hnret : ∀ g : V, N.digraph.Adj g (N.leafParent b) → ¬ N.IsReticulation g)
    {v : N.NonLeaf} (honly : ∀ x : X, x ≠ b → v ∉ N.ancestorSet x) :
    v.1 = N.leafParent b := by
  classical
  by_contra hne
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let S : Finset V := Finset.univ.filter fun u : V ↦
    ReflTransGen N.digraph.Adj v.1 u ∧ u ∉ Set.range N.leaf ∧ u ≠ N.leafParent b
  have hv_mem : v.1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ReflTransGen.refl, v.2, hne⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image S (fun w ↦ (e w).1) ⟨v.1, hv_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
  have hchild : ∃ c : V, N.digraph.Adj u c ∧ c ≠ N.leafParent b := by
    by_cases hru : N.IsReticulation u
    · refine ⟨N.retChild u, N.retChild_adj hru, fun heq ↦ ?_⟩
      exact hnret u (heq ▸ N.retChild_adj hru) hru
    · have hout := N.outDegree_eq_two_of_nonLeaf_not_ret hu_mem.2.1 hru
      obtain ⟨c₁, hc₁⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 < N.digraph.outDegree u)
      let c₂ := N.otherChild u c₁
      have hc₂_ne : c₂ ≠ c₁ := N.otherChild_ne hout hc₁
      have hc₂ : N.digraph.Adj u c₂ := N.otherChild_adj hout hc₁
      by_cases h1 : c₁ = N.leafParent b
      · exact ⟨c₂, hc₂, fun h2 ↦ hc₂_ne (h2.trans h1.symm)⟩
      · exact ⟨c₁, hc₁, h1⟩
  rcases hchild with ⟨c, huc, hcpb⟩
  have hvc : ReflTransGen N.digraph.Adj v.1 c := hu_mem.1.tail huc
  have hcnl : c ∉ Set.range N.leaf := by
    rintro ⟨x, rfl⟩
    have hxb : x = b := by
      by_contra hne_xb
      exact honly x hne_xb ((N.mem_ancestorSet_iff).mpr hvc)
    subst hxb
    exact hu_mem.2.2 ((N.adj_leaf_iff hcard).mp huc)
  have hc_mem : c ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hvc, hcnl, hcpb⟩
  have hle := hu_max c hc_mem
  have hlt := he huc
  omega

/-- Repaired Lemma `lem_new` (`orchard2.tex:432-442`): `{a, b}` is a reticulated cherry with
reticulation leaf `b` and no reticulation grandparents of `b` if and only if `γ(a) ⊂ γ(b)`, no
other `x ≠ b` satisfies `γ(a) ⊂ γ(x)`, and `γ(b) \ ⋃_{x ≠ b} γ(x)` has cardinality `1`. -/
theorem PhylogeneticNetwork.lem_new_repaired (N : PhylogeneticNetwork X V)
    (hcard : 1 < Fintype.card V) {a b : X} (hab : a ≠ b) :
    (N.IsReticulatedCherry a b ∧
        ∀ g : V, N.digraph.Adj g (N.leafParent b) → ¬ N.IsReticulation g) ↔
      (N.ancestorSet a ⊂ N.ancestorSet b ∧
        (∀ x : X, x ≠ b → ¬ (N.ancestorSet a ⊂ N.ancestorSet x)) ∧
        (N.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N.ancestorSet x).ncard = 1) := by
  have hpa : N.leafParent a ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hcard a
  have hpb : N.leafParent b ∉ Set.range N.leaf := N.leafParent_notMem_range_leaf hcard b
  let paNL : N.NonLeaf := ⟨N.leafParent a, hpa⟩
  let pbNL : N.NonLeaf := ⟨N.leafParent b, hpb⟩
  refine ⟨fun ⟨hrc, hnret⟩ ↦ ?_, fun ⟨hsub, hmax, hncard⟩ ↦ ?_⟩
  · have hrc' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hrc
    have hsub_ab : N.ancestorSet a ⊂ N.ancestorSet b := by
      refine _root_.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
      · rw [mem_ancestorSet_iff_reflTransGen_leafParent N hcard] at hv ⊢
        exact hv.tail hrc'.2.2.2
      · have hpb_b : pbNL ∈ N.ancestorSet b :=
          (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mpr ReflTransGen.refl
        have hpb_a : ReflTransGen N.digraph.Adj (N.leafParent b) (N.leafParent a) :=
          (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mp (heq ▸ hpb_b)
        exact N.acyclic.not_transGen_self _ (TransGen.head' hrc'.2.2.2 hpb_a)
    have hmax_ab : ∀ x : X, x ≠ b → ¬ (N.ancestorSet a ⊂ N.ancestorSet x) := by
      intro x hxb hax
      have hpa_a : paNL ∈ N.ancestorSet a :=
        (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mpr ReflTransGen.refl
      have hpa_x : ReflTransGen N.digraph.Adj (N.leafParent a) (N.leaf x) :=
        (N.mem_ancestorSet_iff).mp (hax.1 hpa_a)
      rcases ReflTransGen.cases_head hpa_x with heq | ⟨c, hpac, hcx⟩
      · exact hpa ⟨x, heq.symm⟩
      · rcases (hrc.adj_parent_a_iff c).mp hpac with rfl | rfl
        · rcases ReflTransGen.cases_head hcx with heq | ⟨d, had, _⟩
          · have hxa : x = a := (N.leaf.injective heq).symm
            subst hxa
            exact lt_irrefl _ hax
          · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree a) d had
        · rcases ReflTransGen.cases_head hcx with h2 | ⟨z, hbz, hzx⟩
          · exact hpb ⟨x, h2.symm⟩
          · have hzb := (adj_parent_b_iff hrc z).mp hbz
            subst hzb
            rcases ReflTransGen.cases_head hzx with h3 | ⟨w, hbw, _⟩
            · exact hxb (N.leaf.injective h3.symm)
            · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) w hbw
    have hset_eq : (N.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N.ancestorSet x) = {pbNL} := by
      ext v
      simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists,
        not_and, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, honly⟩ ↦ ?_, fun heq ↦ ?_⟩
      · exact Subtype.ext (eq_leafParent_of_only_ancestorSet N hcard hrc'.2.2.1 hnret honly)
      · subst heq
        refine ⟨(mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mpr ReflTransGen.refl, ?_⟩
        intro x hxb hmem
        have hpx := (N.mem_ancestorSet_iff).mp hmem
        rcases ReflTransGen.cases_head hpx with h1 | ⟨z, hbz, hzx⟩
        · exact hpb ⟨x, h1.symm⟩
        · have hzb := (adj_parent_b_iff hrc z).mp hbz
          subst hzb
          rcases ReflTransGen.cases_head hzx with h2 | ⟨w, hbw, _⟩
          · exact hxb (N.leaf.injective h2.symm)
          · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) w hbw
    refine ⟨hsub_ab, hmax_ab, ?_⟩
    rw [hset_eq, Set.ncard_singleton]
  · obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp hncard
    have hw₀_mem : w₀ ∈ N.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N.ancestorSet x := by
      rw [hw₀]; exact Set.mem_singleton w₀
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists,
      not_and] at hw₀_mem
    have hw₀_pb : ReflTransGen N.digraph.Adj w₀.1 (N.leafParent b) :=
      (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mp hw₀_mem.1
    have hret_pb : N.IsReticulation (N.leafParent b) := by
      by_contra hnot
      have hout := N.outDegree_eq_two_of_nonLeaf_not_ret hpb hnot
      let c := N.otherChild (N.leafParent b) (N.leaf b)
      have hc_ne : c ≠ N.leaf b := N.otherChild_ne hout (N.leafParent_adj hcard b)
      have hc_adj : N.digraph.Adj (N.leafParent b) c :=
        N.otherChild_adj hout (N.leafParent_adj hcard b)
      obtain ⟨y, hy⟩ := N.exists_leaf_reflTransGen c
      have hyb : y ≠ b := by
        intro hy_eq
        rw [hy_eq] at hy
        rcases ReflTransGen.cases_tail hy with heq | ⟨u, hcu, hub⟩
        · exact hc_ne heq.symm
        · have hup : u = N.leafParent b := (N.adj_leaf_iff hcard).mp hub
          subst hup
          exact N.acyclic.not_transGen_self _ (TransGen.head' hc_adj hcu)
      have hw₀_y : w₀ ∈ N.ancestorSet y :=
        (N.mem_ancestorSet_iff).mpr ((hw₀_pb.tail hc_adj).trans hy)
      exact hw₀_mem.2 y hyb hw₀_y
    have hpb_mem : pbNL ∈ N.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N.ancestorSet x := by
      simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists,
        not_and]
      refine ⟨(mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mpr ReflTransGen.refl, ?_⟩
      intro x hxb hmem
      have hpx := (N.mem_ancestorSet_iff).mp hmem
      rcases ReflTransGen.cases_head hpx with h1 | ⟨z, hbz, hzx⟩
      · exact hpb ⟨x, h1.symm⟩
      · have hzb : z = N.leaf b := by
          have h1 := (N.adj_iff_eq_retChild hret_pb).mp hbz
          have h2 := (N.adj_iff_eq_retChild hret_pb).mp (N.leafParent_adj hcard b)
          exact h1.trans h2.symm
        subst hzb
        rcases ReflTransGen.cases_head hzx with h2 | ⟨w, hbw, _⟩
        · exact hxb (N.leaf.injective h2.symm)
        · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) w hbw
    have hw₀_eq : w₀ = pbNL := by
      rw [hw₀, Set.mem_singleton_iff] at hpb_mem
      exact hpb_mem.symm
    have hset_eq : (N.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N.ancestorSet x) = {pbNL} := by
      rw [hw₀, hw₀_eq]
    have hnret : ∀ g : V, N.digraph.Adj g (N.leafParent b) → ¬ N.IsReticulation g := by
      intro g hgp hg_ret
      have hg_nl : g ∉ Set.range N.leaf := hg_ret.notMem_range_leaf
      let gNL : N.NonLeaf := ⟨g, hg_nl⟩
      have hg_mem : gNL ∈ N.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N.ancestorSet x := by
        simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists,
          not_and]
        refine ⟨(mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mpr (.single hgp), ?_⟩
        intro x hxb hgx
        have h1 := (N.mem_ancestorSet_iff).mp hgx
        rcases ReflTransGen.cases_head h1 with h2 | ⟨z, hgz, hzx⟩
        · exact hg_nl ⟨x, h2.symm⟩
        · have hz_pb : z = N.leafParent b :=
            ((N.adj_iff_eq_retChild hg_ret).mp hgz).trans
              ((N.adj_iff_eq_retChild hg_ret).mp hgp).symm
          subst hz_pb
          rcases ReflTransGen.cases_head hzx with h2 | ⟨w, hbw, hwx⟩
          · exact hpb ⟨x, h2.symm⟩
          · have hwb : w = N.leaf b :=
              ((N.adj_iff_eq_retChild hret_pb).mp hbw).trans
                ((N.adj_iff_eq_retChild hret_pb).mp (N.leafParent_adj hcard b)).symm
            subst hwb
            rcases ReflTransGen.cases_head hwx with h3 | ⟨q, hbq, _⟩
            · exact hxb (N.leaf.injective h3.symm)
            · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree b) q hbq
      rw [hset_eq, Set.mem_singleton_iff] at hg_mem
      have hg_eq : g = N.leafParent b := Subtype.ext_iff.mp hg_mem
      exact N.acyclic.isLoopless.not_adj_self _ (hg_eq ▸ hgp)
    have hadj_papb : N.digraph.Adj (N.leafParent a) (N.leafParent b) := by
      by_contra hnot_adj
      have hpa_a : paNL ∈ N.ancestorSet a :=
        (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mpr ReflTransGen.refl
      have hpa_pb : ReflTransGen N.digraph.Adj (N.leafParent a) (N.leafParent b) :=
        (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mp (hsub.1 hpa_a)
      have hpab_ne : N.leafParent a ≠ N.leafParent b := fun heq ↦ by
        have hba : N.leaf b = N.leaf a := by
          have h1 := (N.adj_iff_eq_retChild hret_pb).mp (N.leafParent_adj hcard b)
          have h2 := (N.adj_iff_eq_retChild hret_pb).mp (heq ▸ N.leafParent_adj hcard a)
          exact h1.trans h2.symm
        exact hab (N.leaf.injective hba).symm
      rcases ReflTransGen.cases_head hpa_pb with heq | ⟨u, hpau, hupb⟩
      · exact hpab_ne heq
      · have hupb_ne : u ≠ N.leafParent b := fun heq ↦ hnot_adj (heq ▸ hpau)
        have hu_nl : u ∉ Set.range N.leaf := by
          rintro ⟨y, rfl⟩
          rcases ReflTransGen.cases_head hupb with heq | ⟨z, hyz, _⟩
          · exact hpb ⟨y, heq⟩
          · exact Digraph.outDegree_eq_zero_iff.mp (N.leaf_outDegree y) z hyz
        let uNL : N.NonLeaf := ⟨u, hu_nl⟩
        have hu_b : uNL ∈ N.ancestorSet b :=
          (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mpr hupb
        have hu_not_D : uNL ∉ N.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N.ancestorSet x := by
          rw [hset_eq, Set.mem_singleton_iff]
          intro heq
          exact hupb_ne (Subtype.ext_iff.mp heq)
        simp only [Set.mem_sdiff, hu_b, true_and, not_not, Set.mem_iUnion, Set.mem_ofPred_eq,
          exists_prop] at hu_not_D
        rcases hu_not_D with ⟨x, hxb, hu_x⟩
        have hu_not_a : uNL ∉ N.ancestorSet a := by
          intro hua
          have hupa := (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mp hua
          exact N.acyclic.not_transGen_self _ (TransGen.head' hpau hupa)
        have hsub_ax : N.ancestorSet a ⊂ N.ancestorSet x := by
          refine _root_.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ hu_not_a (heq ▸ hu_x)⟩
          have hv_pa := (mem_ancestorSet_iff_reflTransGen_leafParent N hcard).mp hv
          have hu_lx := (N.mem_ancestorSet_iff).mp hu_x
          exact (N.mem_ancestorSet_iff).mpr ((hv_pa.tail hpau).trans hu_lx)
        exact hmax x hxb hsub_ax
    exact ⟨(N.isReticulatedCherry_iff).mpr ⟨hab, hcard, hret_pb, hadj_papb⟩, hnret⟩

/-- Transfer of a reticulated cherry with no reticulation grandparents along
`SameAncestralProfile`. -/
theorem PhylogeneticNetwork.isReticulatedCherry_of_sameAncestralProfile {V' : Type*} [Fintype V']
    {N : PhylogeneticNetwork X V} {N' : PhylogeneticNetwork X V'}
    (hprof : SameAncestralProfile N N') {a b : X}
    (hr : N.IsReticulatedCherry a b)
    (hnret : ∀ g : V, N.digraph.Adj g (N.leafParent b) → ¬ N.IsReticulation g) :
    N'.IsReticulatedCherry a b ∧
      ∀ g' : V', N'.digraph.Adj g' (N'.leafParent b) → ¬ N'.IsReticulation g' := by
  have hr' := (PhylogeneticNetwork.isReticulatedCherry_iff N).mp hr
  have hcard' : 1 < Fintype.card V' :=
    Fintype.one_lt_card_iff.mpr ⟨N'.leaf a, N'.leaf b, fun h ↦ hr'.1 (N'.leaf.injective h)⟩
  obtain ⟨hsub, hmax, hncard⟩ := (N.lem_new_repaired hr'.2.1 hr'.1).mp ⟨hr, hnret⟩
  rw [sameAncestralProfile_iff] at hprof
  rcases hprof with ⟨π, hπ⟩
  have hiff : ∀ (v : N.NonLeaf) (x : X), π v ∈ N'.ancestorSet x ↔ v ∈ N.ancestorSet x := by
    intro v x
    rw [PhylogeneticNetwork.mem_ancestorSet_iff_ancestralVec_pos,
      PhylogeneticNetwork.mem_ancestorSet_iff_ancestralVec_pos, hπ v x]
  have himg_ssub : ∀ x y : X, (N'.ancestorSet x ⊂ N'.ancestorSet y) ↔
      (N.ancestorSet x ⊂ N.ancestorSet y) := fun x y ↦ by
    simp only [_root_.ssubset_iff_subset_ne, Set.subset_def]
    refine ⟨fun ⟨hsub1, hne⟩ ↦ ⟨fun v hv ↦ (hiff v y).mp (hsub1 (π v) ((hiff v x).mpr hv)),
        fun heq ↦ hne (Set.ext fun w ↦ ?_)⟩,
      fun ⟨hsub1, hne⟩ ↦ ⟨fun w hw ↦ ?_, fun heq ↦ hne (Set.ext fun v ↦ ?_)⟩⟩
    · rw [← π.apply_symm_apply w, hiff, hiff, heq]
    · rw [← π.apply_symm_apply w, hiff]
      exact hsub1 (π.symm w) (by rwa [← hiff (π.symm w) x, π.apply_symm_apply])
    · have := Set.ext_iff.mp heq (π v)
      rwa [hiff, hiff] at this
  have hsub' : N'.ancestorSet a ⊂ N'.ancestorSet b := (himg_ssub a b).mpr hsub
  have hmax' : ∀ x : X, x ≠ b → ¬ (N'.ancestorSet a ⊂ N'.ancestorSet x) := fun x hxb hax ↦
    hmax x hxb ((himg_ssub a x).mp hax)
  have hdiff_img : (N'.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N'.ancestorSet x) =
      (⇑π) '' (N.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N.ancestorSet x) := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists,
      not_and, Set.mem_image]
    refine ⟨fun ⟨hwb, honly⟩ ↦ ⟨π.symm w, ⟨?_, fun x hxb hx ↦ ?_⟩, π.apply_symm_apply w⟩, ?_⟩
    · rwa [← hiff (π.symm w) b, π.apply_symm_apply]
    · refine honly x hxb ?_
      rw [← hiff (π.symm w) x, π.apply_symm_apply] at hx
      exact hx
    · rintro ⟨v, ⟨hvb, honly⟩, rfl⟩
      exact ⟨(hiff v b).mpr hvb, fun x hxb hvx ↦ honly x hxb ((hiff v x).mp hvx)⟩
  have hncard' : (N'.ancestorSet b \ ⋃ x ∈ {x : X | x ≠ b}, N'.ancestorSet x).ncard = 1 := by
    rw [hdiff_img, Set.ncard_image_of_injective _ π.injective, hncard]
  exact (N'.lem_new_repaired hcard' hr'.1).mpr ⟨hsub', hmax', hncard'⟩

end AncestorSetsAndLemNew

end

end Papers.arxiv_2012_00109
