module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Tamás Schwarcz, "Rainbow
   and monochromatic circuits and cuts in binary matroids", arXiv:2012.05037,
   https://arxiv.org/abs/2012.05037v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05037.BinaryColoring
public import Papers.arxiv_2012_05037.HennebergZero

/-!
# `(2, 3)`-Sparsity and Henneberg `(H0)` Characterization of Graphic Matroids

This module formalizes under standard Lean axioms the graphic-matroid applications of standard
colorings in binary matroids:
* the parallel-contraction characterization of binary matroids of cardinality `k * r` admitting a
  rainbow circuit-free coloring with color classes of size at most `k`;
* the `(2, 3)`-sparsity bound (`SimpleGraph.IsLamanSparse`) and global `2 |V| - 3` edge bound for
  graphs whose graphic matroid admits a rainbow circuit-free coloring with color classes of size at
  most `2`;
* the complete characterization of graphs with `|E| = 2 |V| - 3` whose graphic matroid admits a
  rainbow circuit-free coloring with color classes of size at most `2` as the graphs constructible
  from `K_2` by Henneberg `0`-extensions (`IsH0Constructible`); and
* the `3`-prism Laman counterexample establishing that the converse of the `(2, 3)`-sparsity theorem
  does not hold.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2012_05037`:

* **Parallel-contraction characterization for `k * r`-element binary matroids**:
  `IsStandardPartition.loopless`,
  `IsBinary.exists_isRainbowCircuitFree_le_iff_exists_isStandardPartition_eq`, and
  `IsBinary.exists_isRainbowCircuitFree_le_iff_exists_parallel_partition_eq`.
* **`(2, 3)`-sparsity of `2`-bounded rainbow circuit-free graphic colorings**:
  `isLamanSparse_of_graphicMatroid_isRainbowCircuitFree_encard_le_two`,
  `isLamanSparse_of_graphicMatroid_isRainbowCircuitFree_le_two`, and
  `natCard_edgeSet_le_of_graphicMatroid_isRainbowCircuitFree_le_two`.
* **Henneberg `(H0)` characterization of tight `2`-bounded graphic colorings**:
  `graphicMatroid_exists_isRainbowCircuitFree_le_two_iff_isH0Constructible`,
  `graphicMatroid_exists_type_isRainbowCircuitFree_le_two_iff_isH0Constructible`, and
  `graphicMatroid_exists_isRainbowCircuitFree_le_two_iff_isH0Constructible_nat`.
* **Non-converse of the `(2, 3)`-sparsity theorem**:
  `not_exists_isRainbowCircuitFree_le_two_prismGraph` and
  `exists_isLamanGraph_not_exists_isRainbowCircuitFree_le_two`.

## Source correspondence

In `binary_matroids.tex` (Section 4.3, lines 498--521):
* Parallel-contraction characterization of `k`-tree-decomposable / `k * r`-element binary matroids
  (line 503): `IsBinary.exists_isRainbowCircuitFree_le_iff_exists_isStandardPartition_eq` and
  `IsBinary.exists_isRainbowCircuitFree_le_iff_exists_parallel_partition_eq`.
* `(2, 3)`-sparsity theorem (, lines 223--225 and 507--512):
  `isLamanSparse_of_graphicMatroid_isRainbowCircuitFree_le_two`,
  `isLamanSparse_of_graphicMatroid_isRainbowCircuitFree_encard_le_two`, and
  `natCard_edgeSet_le_of_graphicMatroid_isRainbowCircuitFree_le_two`.
* Henneberg `(H0)` characterization (`\thmho`, lines 229--231 and 514--519):
  `graphicMatroid_exists_isRainbowCircuitFree_le_two_iff_isH0Constructible`,
  `graphicMatroid_exists_type_isRainbowCircuitFree_le_two_iff_isH0Constructible`, and
  `graphicMatroid_exists_isRainbowCircuitFree_le_two_iff_isH0Constructible_nat`.
* Closing remark on the failure of the converse of  (line 521):
  `not_exists_isRainbowCircuitFree_le_two_prismGraph` and
  `exists_isLamanGraph_not_exists_isRainbowCircuitFree_le_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_05037

open Set Function SimpleGraph
open scoped BigOperators Matroid

/-! ### 1. Color-Class Counting Helpers and `k * r`-Element Binary Matroids -/

section ParallelContractionCharacterization

private lemma ncard_biUnion_eq_sum_disjoint {β ι : Type*} {s : Finset ι} {f : ι → Set β}
    (hfin : ∀ i ∈ s, (f i).Finite)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hfa := hfin a (Finset.mem_insert_self a s)
    have hfs := s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ has (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert has, Set.ncard_union_eq hd hfa hfs,
      ih (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦
          hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

private lemma sum_ncard_colorClass_toFinset {α γ : Type*} (M : Matroid α) [M.Finite]
    (c : α → γ) :
    ∑ x ∈ (M.ground_finite.image c).toFinset, (colorClass M c x).ncard = M.E.ncard := by
  classical
  let Kf := (M.ground_finite.image c).toFinset
  have hunion : (⋃ x ∈ Kf, colorClass M c x) = M.E :=
    Subset.antisymm (iUnion₂_subset fun x _ ↦ colorClass_subset_ground M c x) fun e he ↦
      mem_iUnion₂.mpr ⟨c e, (M.ground_finite.image c).mem_toFinset.mpr ⟨e, he, rfl⟩, he, rfl⟩
  rw [← ncard_biUnion_eq_sum_disjoint
    (fun x _ ↦ M.ground_finite.subset (colorClass_subset_ground M c x))
    (fun x₁ _ x₂ _ hne ↦ pairwise_disjoint_colorClass M c hne), hunion]

private lemma ncard_ground_le_mul_numColors {α γ : Type*} {M : Matroid α} [M.Finite]
    {c : α → γ} {k : ℕ} (hclass : ∀ x ∈ c '' M.E, (colorClass M c x).ncard ≤ k) :
    M.E.ncard ≤ k * numColors M c := by
  classical
  let Kf := (M.ground_finite.image c).toFinset
  have hKf : Kf.card = numColors M c := by
    rw [numColors_def, Set.ncard_eq_toFinset_card _ (M.ground_finite.image c)]
  calc M.E.ncard
    _ = ∑ x ∈ Kf, (colorClass M c x).ncard := (sum_ncard_colorClass_toFinset M c).symm
    _ ≤ ∑ _x ∈ Kf, k := Finset.sum_le_sum fun x hx ↦
        hclass x ((M.ground_finite.image c).mem_toFinset.mp hx)
    _ = k * numColors M c := by rw [Finset.sum_const, smul_eq_mul, hKf, mul_comm]

private lemma ncard_colorClass_eq_of_ncard_ground_eq_mul_numColors {α γ : Type*}
    {M : Matroid α} [M.Finite] {c : α → γ} {k : ℕ}
    (hclass : ∀ x ∈ c '' M.E, (colorClass M c x).ncard ≤ k)
    (heq : M.E.ncard = k * numColors M c) :
    ∀ x ∈ c '' M.E, (colorClass M c x).ncard = k := by
  classical
  let Kf := (M.ground_finite.image c).toFinset
  have hKf : Kf.card = numColors M c := by
    rw [numColors_def, Set.ncard_eq_toFinset_card _ (M.ground_finite.image c)]
  have hsum_eq : ∑ x ∈ Kf, (colorClass M c x).ncard = ∑ _x ∈ Kf, k := by
    rw [sum_ncard_colorClass_toFinset, heq, Finset.sum_const, smul_eq_mul, hKf, mul_comm]
  intro x hx
  have hxKf : x ∈ Kf := (M.ground_finite.image c).mem_toFinset.mpr hx
  by_contra hne
  have hlt_x : (colorClass M c x).ncard < k := lt_of_le_of_ne (hclass x hx) hne
  have hlt_sum : ∑ y ∈ Kf, (colorClass M c y).ncard < ∑ _y ∈ Kf, k :=
    Finset.sum_lt_sum
      (fun y hy ↦ hclass y ((M.ground_finite.image c).mem_toFinset.mp hy))
      ⟨x, hxKf, hlt_x⟩
  exact hlt_sum.ne hsum_eq

private lemma exists_nat_isRainbowCircuitFree_of_le {α γ : Type*} {M : Matroid α} [M.Finite]
    {k : ℕ} {c : α → γ} (hrcf : IsRainbowCircuitFree M c)
    (hclass : ∀ x, (colorClass M c x).ncard ≤ k) :
    ∃ c' : α → ℕ, IsRainbowCircuitFree M c' ∧ numColors M c' = numColors M c ∧
      ∀ n, (colorClass M c' n).ncard ≤ k := by
  classical
  let Kf := (M.ground_finite.image c).toFinset
  let f : γ → ℕ := fun y ↦ if hy : y ∈ Kf then (Kf.equivFin ⟨y, hy⟩).1 else 0
  have hf : Set.InjOn f (c '' M.E) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have h₁ : y₁ ∈ Kf := (M.ground_finite.image c).mem_toFinset.mpr hy₁
    have h₂ : y₂ ∈ Kf := (M.ground_finite.image c).mem_toFinset.mpr hy₂
    simp only [f, h₁, h₂, ↓reduceDIte] at heq
    exact Subtype.ext_iff.mp (Kf.equivFin.injective (Fin.ext heq))
  let c' : α → ℕ := f ∘ c
  have hrcf' : IsRainbowCircuitFree M c' := fun _ hC hrb ↦
    hrcf hC (fun x hx y hy hxy ↦ hrb hx hy (congrArg f hxy))
  refine ⟨c', hrcf', numColors_comp_of_injOn hf, fun n ↦ ?_⟩
  by_cases hne : (colorClass M c' n).Nonempty
  · obtain ⟨e, heE, rfl⟩ := hne
    have hcl_eq : colorClass M c' (c' e) = colorClass M c (c e) := by
      ext z; simp only [mem_colorClass_iff, c', Function.comp_apply]
      exact ⟨fun ⟨hzE, hfz⟩ ↦ ⟨hzE, hf (mem_image_of_mem c hzE) (mem_image_of_mem c heE) hfz⟩,
        fun ⟨hzE, hcz⟩ ↦ ⟨hzE, congrArg f hcz⟩⟩
    rw [hcl_eq]
    exact hclass (c e)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le k

/-- Every matroid admitting a standard partition is loopless, since a loop in `S i` would form a
singleton circuit intersecting the cocircuit `S i` of `M ↾ (⋃ j ≤ i, S j)` in a single element. -/
theorem IsStandardPartition.loopless {α : Type*} {M : Matroid α} {S : Fin M.rank → Set α}
    (hS : IsStandardPartition M S) : M.Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  intro e heE hl
  obtain ⟨_, hunion, hcoc⟩ := hS
  obtain ⟨i, hei⟩ := mem_iUnion.mp (hunion.symm ▸ heE)
  let U : Set α := ⋃ j ≤ i, S j
  have hUE : U ⊆ M.E := by
    rw [← hunion]; exact iUnion₂_subset fun j _ ↦ subset_iUnion S j
  have heU : e ∈ U := mem_iUnion₂.mpr ⟨i, le_rfl, hei⟩
  have hC : (M ↾ U).IsCircuit {e} :=
    (Matroid.restrict_isCircuit_iff hUE).mpr ⟨hl.isCircuit, singleton_subset_iff.mpr heU⟩
  exact hC.inter_isCocircuit_ne_singleton (hcoc i)
    (Set.inter_eq_left.mpr (singleton_subset_iff.mpr hei))

private lemma loopless_of_parallel_partition {α : Type*} {M : Matroid α}
    {S : Fin M.rank → Set α} (hdisj : Pairwise (Disjoint on S)) (hunion : (⋃ i, S i) = M.E)
    (hpar : ∀ i : Fin M.rank, ∃ e ∈ S i,
      S i = {f ∈ (M ／ (⋃ j < i, S j)).E | (M ／ (⋃ j < i, S j)).Parallel e f}) :
    M.Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  intro x hxE hl
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hunion.symm ▸ hxE)
  obtain ⟨e, _, hSi⟩ := hpar i
  have hx_mem : x ∈ {f ∈ (M ／ (⋃ j < i, S j)).E | (M ／ (⋃ j < i, S j)).Parallel e f} :=
    hSi ▸ hxi
  have hx_not_lt : x ∉ ⋃ j < i, S j := by
    rintro ⟨_, ⟨j, rfl⟩, _, ⟨hj, rfl⟩, hxj⟩
    exact (hdisj hj.ne).le_bot ⟨hxj, hxi⟩
  have hx_loop : (M ／ (⋃ j < i, S j)).IsLoop x :=
    Matroid.contract_isLoop_iff_mem_closure.mpr ⟨hl.mem_closure _, hx_not_lt⟩
  exact hx_mem.2.isNonloop_right.not_isLoop hx_loop

/-- **Standard-Partition Characterization for `k * r`-Element Binary Matroids**: let `M` be a
finite binary matroid and `k ≥ 1` with `M.E.ncard = k * M.rank`. Then `M` admits a rainbow
circuit-free coloring with color classes of size at most `k` if and only if `M` admits a standard
partition `S : Fin M.rank → Set α` in which every block `S i` has cardinality `k`. -/
theorem IsBinary.exists_isRainbowCircuitFree_le_iff_exists_isStandardPartition_eq
    {α : Type*} {M : Matroid α} [M.Finite] (hM : M.IsBinary) {k : ℕ} (hk : 1 ≤ k)
    (hcard : M.E.ncard = k * M.rank) :
    (∃ c : α → ℕ, IsRainbowCircuitFree M c ∧ ∀ x, (colorClass M c x).ncard ≤ k) ↔
      ∃ S : Fin M.rank → Set α, IsStandardPartition M S ∧ ∀ i, (S i).ncard = k := by
  classical
  constructor
  · rintro ⟨c, hrcf, hclass⟩
    have hle_num : M.E.ncard ≤ k * numColors M c :=
      ncard_ground_le_mul_numColors fun x _ ↦ hclass x
    have hnum_le : numColors M c ≤ M.rank := hrcf.numColors_le_rank
    have hnum_eq : numColors M c = M.rank := by
      have hmul_eq : k * numColors M c = k * M.rank :=
        le_antisymm (Nat.mul_le_mul_left k hnum_le) (hcard ▸ hle_num)
      exact Nat.eq_of_mul_eq_mul_left hk hmul_eq
    have hrp : IsRankPreservingColoring M c := hnum_eq
    have hstd := IsBinary.isStandardColoring_of_isRainbowCircuitFree hM hrcf hrp
    obtain ⟨idx, _, hidx_range, hpart⟩ := hstd
    have hall_eq := ncard_colorClass_eq_of_ncard_ground_eq_mul_numColors
      (fun x _ ↦ hclass x) (hnum_eq.symm ▸ hcard)
    exact ⟨fun i ↦ colorClass M c (idx i), hpart,
      fun i ↦ hall_eq (idx i) (hidx_range ▸ mem_range_self i)⟩
  · rintro ⟨S, hpart, hScard⟩
    have _ : M.Loopless := hpart.loopless
    obtain ⟨hdisj, hunion, hne, _⟩ := isStandardPartition_iff_isFlat.mp hpart
    let c : α → ℕ := fun e ↦ if h : ∃ i : Fin M.rank, e ∈ S i then (Classical.choose h).1 else 0
    have hc_on : ∀ (i : Fin M.rank) {e : α}, e ∈ S i → c e = i.1 := fun i {e} he ↦ by
      have hex : ∃ j : Fin M.rank, e ∈ S j := ⟨i, he⟩
      have hj : Classical.choose hex = i :=
        by_contra fun hne' ↦ (hdisj hne').le_bot ⟨Classical.choose_spec hex, he⟩
      simp [c, hex, hj]
    have hclass_eq : ∀ i : Fin M.rank, colorClass M c i.1 = S i := fun i ↦ by
      ext e; simp only [mem_colorClass_iff]
      refine ⟨fun ⟨heE, hce⟩ ↦ ?_, fun heS ↦ ⟨hunion ▸ mem_iUnion.mpr ⟨i, heS⟩, hc_on i heS⟩⟩
      obtain ⟨j, hej⟩ := mem_iUnion.mp (hunion ▸ heE)
      exact Fin.ext ((hc_on j hej).symm.trans hce) ▸ hej
    have hrange : Set.range (Fin.val : Fin M.rank → ℕ) = c '' M.E := by
      ext n; simp only [mem_range, mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ let ⟨e, heS⟩ := hne i
          ⟨e, hunion ▸ mem_iUnion.mpr ⟨i, heS⟩, (hc_on i heS).trans hi⟩,
        fun ⟨e, heE, hce⟩ ↦ let ⟨i, heS⟩ := mem_iUnion.mp (hunion ▸ heE)
          ⟨i, (hc_on i heS).symm.trans hce⟩⟩
    have hstd : IsStandardColoring M c :=
      ⟨Fin.val, Fin.val_injective, hrange, by simpa only [funext hclass_eq] using hpart⟩
    refine ⟨c, hstd.isRainbowCircuitFree, fun x ↦ ?_⟩
    by_cases hx : x < M.rank
    · rw [hclass_eq ⟨x, hx⟩, hScard ⟨x, hx⟩]
    · have hemp : colorClass M c x = ∅ := by
        ext e; simp only [mem_colorClass_iff, mem_empty_iff_false, iff_false, not_and]
        intro heE hce
        obtain ⟨i, heS⟩ := mem_iUnion.mp (hunion ▸ heE)
        have hval : i.1 = x := (hc_on i heS).symm.trans hce
        exact hx (hval ▸ i.2)
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le k

/-- **Contracted Parallel-Class Characterization for `k * r`-Element Binary Matroids**: under
`M.E.ncard = k * M.rank` (`k ≥ 1`), a finite binary matroid `M` admits a `k`-bounded rainbow
circuit-free coloring iff `M.E` partitions into `M.rank` blocks `S i` of size `k` such that each
`S i` is a parallel class of the contracted matroid `M ／ (⋃ j < i, S j)`. -/
theorem IsBinary.exists_isRainbowCircuitFree_le_iff_exists_parallel_partition_eq
    {α : Type*} {M : Matroid α} [M.Finite] (hM : M.IsBinary) {k : ℕ} (hk : 1 ≤ k)
    (hcard : M.E.ncard = k * M.rank) :
    (∃ c : α → ℕ, IsRainbowCircuitFree M c ∧ ∀ x, (colorClass M c x).ncard ≤ k) ↔
      ∃ S : Fin M.rank → Set α, Pairwise (Disjoint on S) ∧ (⋃ i, S i) = M.E ∧
        (∀ i, (S i).ncard = k) ∧
        ∀ i : Fin M.rank, ∃ e ∈ S i,
          S i = {f ∈ (M ／ (⋃ j < i, S j)).E | (M ／ (⋃ j < i, S j)).Parallel e f} := by
  rw [IsBinary.exists_isRainbowCircuitFree_le_iff_exists_isStandardPartition_eq hM hk hcard]
  constructor
  · rintro ⟨S, hpart, hScard⟩
    have _ : M.Loopless := hpart.loopless
    obtain ⟨hdisj, hunion, hpar⟩ := isStandardPartition_iff_parallel.mp hpart
    exact ⟨S, hdisj, hunion, hScard, hpar⟩
  · rintro ⟨S, hdisj, hunion, hScard, hpar⟩
    have _ : M.Loopless := loopless_of_parallel_partition hdisj hunion hpar
    exact ⟨S, isStandardPartition_iff_parallel.mpr ⟨hdisj, hunion, hpar⟩, hScard⟩

end ParallelContractionCharacterization

/-! ### 2. `(2, 3)`-Sparsity of `2`-Bounded Rainbow Circuit-Free Graphic Colorings -/

section GraphicLamanSparsity

/-- **Graphic `(2, 3)`-Sparsity (`encard` Form for Arbitrary Vertex Types)**: if the graphic
matroid of a simple graph `G` admits a rainbow circuit-free coloring in which every color class has
extended cardinality at most `2`, then `G` is `(2, 3)`-sparse (`G.IsLamanSparse`). -/
theorem isLamanSparse_of_graphicMatroid_isRainbowCircuitFree_encard_le_two {V γ : Type*}
    {G : SimpleGraph V} {c : Sym2 V → γ}
    (hrcf : IsRainbowCircuitFree G.graphicMatroid c)
    (hclass : ∀ k, (colorClass G.graphicMatroid c k).encard ≤ 2) :
    G.IsLamanSparse := by
  rw [SimpleGraph.isLamanSparse_iff]
  intro S hS
  set U : Set (Sym2 V) := induceEdgeSet G (S : Set V)
  have hU_sub : U ⊆ G.edgeSet := induceEdgeSet_subset_edgeSet G (S : Set V)
  have _ : Finite U :=
    Finite.of_equiv (G.induce (S : Set V)).edgeSet (induceEdgeSetEquiv G (S : Set V))
  have hU_fin : U.Finite := Set.toFinite U
  set M_S : Matroid (Sym2 V) := G.graphicMatroid ↾ U
  have _ : M_S.Finite := ⟨hU_fin⟩
  have _ : M_S.Simple :=
    ⟨fun I hIU hI ↦ Matroid.restrict_indep_iff.mpr
      ⟨(graphicMatroid_simple G).indep_of_encard_le_two (hIU.trans hU_sub) hI, hIU⟩⟩
  have hMS_bin : M_S.IsBinary := (graphicMatroid_isBinary G).restrict hU_sub
  have hMS_rcf : IsRainbowCircuitFree M_S c := hrcf.restrict hU_sub
  have hMS_class : ∀ k, (colorClass M_S c k).ncard ≤ 2 := fun k ↦ by
    have hsub_k : colorClass M_S c k ⊆ colorClass G.graphicMatroid c k :=
      fun e ⟨heU, hce⟩ ↦ ⟨hU_sub heU, hce⟩
    have hfin_k : (colorClass M_S c k).Finite :=
      hU_fin.subset (colorClass_subset_ground M_S c k)
    have henc : ((colorClass M_S c k).ncard : ℕ∞) ≤ 2 := by
      rw [hfin_k.cast_ncard_eq]
      exact (Set.encard_le_encard hsub_k).trans (hclass k)
    exact_mod_cast henc
  have hMS_card : M_S.E.ncard = Nat.card (G.induce (S : Set V)).edgeSet := by
    change U.ncard = Nat.card (G.induce (S : Set V)).edgeSet
    exact ncard_induceEdgeSet_eq_natCard G (S : Set V)
  have hMS_rank : M_S.rank ≤ S.card - 1 := by
    have hrk : M_S.rank = G.graphicMatroid.rk U := by
      rw [← Matroid.rk_ground, Matroid.restrict_ground_eq,
        G.graphicMatroid.restrict_rk_eq Subset.rfl]
    rw [hrk]
    exact graphicMatroid_rk_induceEdgeSet_le G S
  have hle_num : M_S.E.ncard ≤ 2 * numColors M_S c :=
    ncard_ground_le_mul_numColors fun k _ ↦ hMS_class k
  have hnum_le_rk : numColors M_S c ≤ M_S.rank := hMS_rcf.numColors_le_rank
  rw [← hMS_card]
  by_contra hgt
  have hcard_eq : M_S.E.ncard = 2 * (S.card - 1) := by omega
  have hnum_eq : numColors M_S c = M_S.rank := by omega
  have hrank_pos : 0 < M_S.rank := by omega
  have heq_mul : M_S.E.ncard = 2 * numColors M_S c := by omega
  have hall_two := ncard_colorClass_eq_of_ncard_ground_eq_mul_numColors
    (fun k _ ↦ hMS_class k) heq_mul
  obtain ⟨k, hk_mem, e, he, hpar_eq⟩ :=
    IsBinary.exists_parallelClass_colorClass_of_isRainbowCircuitFree hMS_bin hMS_rcf hnum_eq
      hrank_pos
  have htwo : (colorClass M_S c k).ncard = 2 := hall_two k hk_mem
  rw [hpar_eq, Matroid.parallelClass_eq_singleton_of_simple he.1, Set.ncard_singleton] at htwo
  omega

/-- **Graphic `(2, 3)`-Sparsity**: if a finite simple graph `G` admits a rainbow circuit-free
coloring of `G.graphicMatroid` in which every color class has size at most `2`, then `G` is
`(2, 3)`-sparse (`G.IsLamanSparse`). -/
theorem isLamanSparse_of_graphicMatroid_isRainbowCircuitFree_le_two {V γ : Type*} [Finite V]
    {G : SimpleGraph V} {c : Sym2 V → γ}
    (hrcf : IsRainbowCircuitFree G.graphicMatroid c)
    (hclass : ∀ k, (colorClass G.graphicMatroid c k).ncard ≤ 2) :
    G.IsLamanSparse := by
  refine isLamanSparse_of_graphicMatroid_isRainbowCircuitFree_encard_le_two hrcf fun k ↦ ?_
  have hfin : (colorClass G.graphicMatroid c k).Finite :=
    (Set.toFinite G.edgeSet).subset (colorClass_subset_ground G.graphicMatroid c k)
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hclass k

/-- **Global `2 |V| - 3` Edge Bound**: every finite simple graph `G` on at least `2` vertices whose
graphic matroid admits a rainbow circuit-free coloring with color classes of size at most `2` has
at most `2 * Fintype.card V - 3` edges. -/
theorem natCard_edgeSet_le_of_graphicMatroid_isRainbowCircuitFree_le_two {V γ : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) {c : Sym2 V → γ}
    (hrcf : IsRainbowCircuitFree G.graphicMatroid c)
    (hclass : ∀ k, (colorClass G.graphicMatroid c k).ncard ≤ 2) :
    Nat.card G.edgeSet ≤ 2 * Fintype.card V - 3 := by
  have hsparse := isLamanSparse_of_graphicMatroid_isRainbowCircuitFree_le_two hrcf hclass
  have huniv := hsparse Finset.univ (by simpa using hV)
  have hcard_eq : Nat.card (G.induce (↑(Finset.univ : Finset V) : Set V)).edgeSet =
      Nat.card G.edgeSet := by
    rw [← ncard_induceEdgeSet_eq_natCard, ← Nat.card_coe_set_eq]
    have hind : induceEdgeSet G (↑(Finset.univ : Finset V) : Set V) = G.edgeSet := by
      ext e; simp
    rw [hind]
  rwa [← hcard_eq]

end GraphicLamanSparsity

/-! ### 3. Henneberg `(H0)` Characterization of Tight Graphic Colorings -/

section HennebergCharacterization

private lemma prefix_lt_zero_set {α : Type*} {r : ℕ} (S : Fin r → Set α) (hr : 1 ≤ r) :
    (⋃ j < (⟨0, hr⟩ : Fin r), S j) = ∅ := by
  ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists, Fin.lt_def]
  intro _ hj _; exact Nat.not_lt_zero _ hj

private lemma prefix_lt_succ_set {α : Type*} {r : ℕ} (S : Fin r → Set α) {m : ℕ}
    (hm : m + 1 < r) :
    (⋃ j < (⟨m + 1, hm⟩ : Fin r), S j) =
      ⋃ j ≤ (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin r), S j := by
  ext x; simp only [mem_iUnion, exists_prop, Fin.lt_def, Fin.le_def]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ Nat.lt_succ_iff

private lemma prefix_le_succ_set {α : Type*} {r : ℕ} (S : Fin r → Set α) {m : ℕ}
    (hm : m + 1 < r) :
    (⋃ j ≤ (⟨m + 1, hm⟩ : Fin r), S j) =
      (⋃ j ≤ (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin r), S j) ∪ S ⟨m + 1, hm⟩ := by
  ext x; simp only [mem_iUnion, mem_union, exists_prop, Fin.le_def]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, fun h ↦ h.elim
    (fun ⟨j, hj, hx⟩ ↦ ⟨j, Nat.le_succ_of_le hj, hx⟩)
    (fun hx ↦ ⟨⟨m + 1, hm⟩, le_rfl, hx⟩)⟩
  rcases Nat.lt_or_eq_of_le hj with hlt | heq
  · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, hx⟩
  · exact Or.inr ((Fin.ext heq : j = ⟨m + 1, hm⟩) ▸ hx)

private lemma exists_prefix_vertices_of_standard_partition {V : Type*}
    {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) {S : Fin r → Set (Sym2 V)}
    (hS0_singleton : ∃ e₀ ∈ G.edgeSet, S ⟨0, hr⟩ = {e₀})
    (hS_two : ∀ i : Fin r, 1 ≤ i.1 → (S i).ncard = 2)
    (hflat : ∀ i : Fin r, G.graphicMatroid.IsFlat (⋃ j ≤ i, S j))
    (hpar : ∀ i : Fin r, ∃ e ∈ S i, S i =
      {f ∈ (G.graphicMatroid ／ (⋃ j < i, S j)).E |
        (G.graphicMatroid ／ (⋃ j < i, S j)).Parallel e f}) :
    ∀ (m : ℕ) (hm : m < r),
      ∃ f : Fin (m + 2) → V,
        Function.Injective f ∧
        S ⟨0, hr⟩ = {s(f ⟨0, by omega⟩, f ⟨1, by omega⟩)} ∧
        G.Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) ∧
        (∀ (a : ℕ) (_ : 1 ≤ a) (ham : a ≤ m),
          ∃ u₁ u₂ : Fin (a + 1), u₁ ≠ u₂ ∧
            S ⟨a, by omega⟩ = {s(f ⟨u₁.1, by omega⟩, f ⟨a + 1, by omega⟩),
                               s(f ⟨u₂.1, by omega⟩, f ⟨a + 1, by omega⟩)}) ∧
        (G.induce (Set.range f)).Connected ∧
        (∀ (a : ℕ) (ham : a ≤ m),
          (⋃ j ≤ (⟨a, by omega⟩ : Fin r), S j) =
            induceEdgeSet G (f '' {t : Fin (m + 2) | t.1 ≤ a + 1})) := by
  intro m
  induction m with
  | zero =>
    intro hm
    obtain ⟨e₀, he₀G, hS0_eq⟩ := hS0_singleton
    induction e₀ using Sym2.inductionOn with
    | _ v₀ v₁ =>
      have hadj01 : G.Adj v₀ v₁ := G.mem_edgeSet.mp he₀G
      have hv01 : v₀ ≠ v₁ := hadj01.ne
      let f : Fin 2 → V := fun t ↦ if t.1 = 0 then v₀ else v₁
      have hf0 : f ⟨0, by omega⟩ = v₀ := rfl
      have hf1 : f ⟨1, by omega⟩ = v₁ := rfl
      have hf_inj : Function.Injective f := by
        intro t₁ t₂ heq
        fin_cases t₁ <;> fin_cases t₂ <;> simp only [f] at heq
        · rfl
        · exact (hv01 heq).elim
        · exact (hv01 heq.symm).elim
        · rfl
      have hrange_f : Set.range f = {v₀, v₁} := by
        ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨t, ht⟩ ↦ by fin_cases t <;> [exact Or.inl ht.symm; exact Or.inr ht.symm],
          fun hx ↦ hx.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
      have hconn_f : (G.induce (Set.range f)).Connected := by
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨v₀, hrange_f ▸ mem_insert v₀ {v₁}⟩, fun ⟨x, hx⟩ ↦ ?_⟩
        rcases hrange_f ▸ hx with rfl | rfl
        · exact Reachable.refl _
        · exact Adj.reachable (SimpleGraph.induce_adj.mpr hadj01)
      refine ⟨f, hf_inj, by rw [hf0, hf1, hS0_eq], by rw [hf0, hf1]; exact hadj01,
        fun a ha1 ha0 ↦ by omega, hconn_f, fun a ha0 ↦ ?_⟩
      have ha_zero : a = 0 := by omega
      subst ha_zero
      have hpref0 : (⋃ j ≤ (⟨0, hm⟩ : Fin r), S j) = S ⟨0, hr⟩ := by
        ext e; simp only [mem_iUnion, exists_prop, Fin.le_def]
        exact ⟨fun ⟨j, hj, he⟩ ↦ (Fin.ext (Nat.le_zero.mp hj) : j = ⟨0, hr⟩) ▸ he,
          fun he ↦ ⟨⟨0, hr⟩, Nat.zero_le 0, he⟩⟩
      have himg0 : f '' {t : Fin 2 | t.1 ≤ 1} = {v₀, v₁} := by
        rw [← hrange_f]; ext x; simp only [mem_image, mem_range, Set.mem_ofPred_eq]
        exact ⟨fun ⟨t, _, htx⟩ ↦ ⟨t, htx⟩, fun ⟨t, htx⟩ ↦ ⟨t, by omega, htx⟩⟩
      rw [hpref0, hS0_eq, himg0]
      ext e; simp only [mem_singleton_iff, mem_induceEdgeSet_iff]
      refine ⟨fun he ↦ he ▸ ⟨he₀G, fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp⟩,
        fun ⟨heG, he_sub⟩ ↦ ?_⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : x ≠ y := (G.mem_edgeSet.mp heG).ne
        rcases he_sub x (Sym2.mem_mk_left x y) with rfl | rfl <;>
          rcases he_sub y (Sym2.mem_mk_right _ y) with rfl | rfl
        · exact (hxy rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hxy rfl).elim
  | succ m ih =>
    intro hm
    have hm_lt : m < r := Nat.lt_of_succ_lt hm
    obtain ⟨f, hf_inj, hS0, hadj01, hSa, hW_conn, hpref⟩ := ih hm_lt
    set W : Set V := Set.range f
    have himg_m : f '' {t : Fin (m + 2) | t.1 ≤ m + 1} = W := by
      ext x; simp only [mem_image, Set.mem_ofPred_eq, W, mem_range]
      exact ⟨fun ⟨t, _, htx⟩ ↦ ⟨t, htx⟩, fun ⟨t, htx⟩ ↦ ⟨t, by omega, htx⟩⟩
    have hpref_m : (⋃ j ≤ (⟨m, hm_lt⟩ : Fin r), S j) = induceEdgeSet G W := by
      rw [hpref m le_rfl, himg_m]
    have hlt_eq : (⋃ j < (⟨m + 1, hm⟩ : Fin r), S j) = induceEdgeSet G W := by
      rw [prefix_lt_succ_set S hm, hpref_m]
    have hle_eq : (⋃ j ≤ (⟨m + 1, hm⟩ : Fin r), S j) =
        induceEdgeSet G W ∪ S ⟨m + 1, hm⟩ := by
      rw [prefix_le_succ_set S hm, hpref_m]
    have hpar_m : ∃ e ∈ S ⟨m + 1, hm⟩, S ⟨m + 1, hm⟩ =
        {g ∈ (G.graphicMatroid ／ induceEdgeSet G W).E |
          (G.graphicMatroid ／ induceEdgeSet G W).Parallel e g} := by
      simpa only [hlt_eq] using hpar ⟨m + 1, hm⟩
    have hflat_m : G.graphicMatroid.IsFlat (induceEdgeSet G W ∪ S ⟨m + 1, hm⟩) := by
      simpa only [hle_eq] using hflat ⟨m + 1, hm⟩
    obtain ⟨z, hzW, x₁, hx₁W, x₂, hx₂W, hx₁₂, hSm_eq, hconn_ins, hind_ins⟩ :=
      exists_vertex_of_contract_induceEdgeSet_parallel hW_conn
        (hS_two ⟨m + 1, hm⟩ (Nat.le_add_left 1 m)) hpar_m hflat_m
    let f' : Fin (m + 3) → V := fun t ↦ if ht : t.1 < m + 2 then f ⟨t.1, ht⟩ else z
    have hf'_lt {t : Fin (m + 3)} (ht : t.1 < m + 2) : f' t = f ⟨t.1, ht⟩ := by simp [f', ht]
    have hf'_last : f' ⟨m + 2, by omega⟩ = z := by simp [f']
    have hf'_inj : Function.Injective f' := fun t₁ t₂ heq ↦ by
      by_cases h₁ : t₁.1 < m + 2 <;> by_cases h₂ : t₂.1 < m + 2
      · rw [hf'_lt h₁, hf'_lt h₂] at heq
        exact Fin.ext (Fin.mk.inj (hf_inj heq))
      · have ht₂ : t₂ = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp only; have := t₂.2; omega)
        rw [hf'_lt h₁, ht₂, hf'_last] at heq
        exact (hzW ⟨⟨t₁.1, h₁⟩, heq⟩).elim
      · have ht₁ : t₁ = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp only; have := t₁.2; omega)
        rw [ht₁, hf'_last, hf'_lt h₂] at heq
        exact (hzW ⟨⟨t₂.1, h₂⟩, heq.symm⟩).elim
      · exact Fin.ext (by have := t₁.2; have := t₂.2; omega)
    have hrange_f' : Set.range f' = insert z W := by
      ext x; simp only [mem_range, mem_insert_iff, W]
      constructor
      · rintro ⟨t, rfl⟩
        by_cases ht : t.1 < m + 2
        · exact Or.inr ⟨⟨t.1, ht⟩, (hf'_lt ht).symm⟩
        · have ht_eq : t = ⟨m + 2, by omega⟩ := Fin.ext (by dsimp only; have := t.2; omega)
          exact Or.inl (ht_eq ▸ hf'_last)
      · rintro (rfl | ⟨t, rfl⟩)
        · exact ⟨⟨m + 2, by omega⟩, hf'_last⟩
        · exact ⟨⟨t.1, by omega⟩, hf'_lt t.2⟩
    refine ⟨f', hf'_inj, ?_, ?_, ?_, hrange_f' ▸ hconn_ins, ?_⟩
    · rw [hf'_lt (by omega : 0 < m + 2), hf'_lt (by omega : 1 < m + 2)]
      exact hS0
    · rw [hf'_lt (by omega : 0 < m + 2), hf'_lt (by omega : 1 < m + 2)]
      exact hadj01
    · intro a ha1 ham1
      by_cases ham : a ≤ m
      · obtain ⟨u₁, u₂, hu₁₂, hSa_eq⟩ := hSa a ha1 ham
        refine ⟨u₁, u₂, hu₁₂, ?_⟩
        rw [hf'_lt (by omega : u₁.1 < m + 2), hf'_lt (by omega : a + 1 < m + 2),
          hf'_lt (by omega : u₂.1 < m + 2)]
        exact hSa_eq
      · have ha_eq : a = m + 1 := by omega
        subst ha_eq
        obtain ⟨u₁, rfl⟩ := hx₁W
        obtain ⟨u₂, rfl⟩ := hx₂W
        have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hx₁₂ (congrArg f h)
        refine ⟨u₁, u₂, hu₁₂, ?_⟩
        rw [hf'_lt u₁.2, hf'_last, hf'_lt u₂.2]
        exact hSm_eq
    · intro a ham1
      by_cases ham : a ≤ m
      · have himg_eq : f' '' {t : Fin (m + 3) | t.1 ≤ a + 1} =
            f '' {t : Fin (m + 2) | t.1 ≤ a + 1} := by
          ext x; simp only [mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨t, hta, rfl⟩
            have ht_lt : t.1 < m + 2 := by omega
            exact ⟨⟨t.1, ht_lt⟩, hta, (hf'_lt ht_lt).symm⟩
          · rintro ⟨t, hta, rfl⟩
            exact ⟨⟨t.1, by omega⟩, hta, hf'_lt t.2⟩
        rw [himg_eq, hpref a ham]
      · have ha_eq : a = m + 1 := by omega
        subst ha_eq
        have himg_top : f' '' {t : Fin (m + 3) | t.1 ≤ (m + 1) + 1} = insert z W := by
          rw [← hrange_f']; ext x; simp only [mem_image, mem_range, Set.mem_ofPred_eq]
          exact ⟨fun ⟨t, _, htx⟩ ↦ ⟨t, htx⟩, fun ⟨t, htx⟩ ↦ ⟨t, by omega, htx⟩⟩
        rw [himg_top, hle_eq, hind_ins]

/-- **Henneberg `(H0)` Characterization of Tight Graphic Colorings**: let `G` be a finite simple
graph satisfying `|E| = 2 |V| - 3` (stated over `ℤ` so `|V| ≥ 2` is automatic). Then
`G.graphicMatroid` admits a rainbow circuit-free `ℕ`-coloring in which every color class has size
at most `2` if and only if `G` can be constructed from `K_2` by a sequence of `(H0)` operations
(`IsH0Constructible G`). -/
theorem graphicMatroid_exists_isRainbowCircuitFree_le_two_iff_isH0Constructible
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hedge : (Nat.card G.edgeSet : ℤ) = 2 * (Fintype.card V : ℤ) - 3) :
    (∃ c : Sym2 V → ℕ, IsRainbowCircuitFree G.graphicMatroid c ∧
      ∀ k, (colorClass G.graphicMatroid c k).ncard ≤ 2) ↔
      IsH0Constructible G := by
  classical
  refine ⟨?_, fun hG ↦ hG.exists_isRainbowCircuitFree_le_two⟩
  rintro ⟨c, hrcf, hclass⟩
  set M := G.graphicMatroid
  have _ : M.Finite := graphicMatroid_finite G
  have _ : M.Simple := graphicMatroid_simple G
  have _ : M.Loopless := graphicMatroid_loopless G
  have hM_bin : M.IsBinary := graphicMatroid_isBinary G
  have hV2 : 2 ≤ Fintype.card V := by omega
  have hE_card : M.E.ncard = 2 * Fintype.card V - 3 := by
    have hnc : M.E.ncard = Nat.card G.edgeSet := (Nat.card_coe_set_eq G.edgeSet).symm
    omega
  have hrk_le : M.rank ≤ Fintype.card V - 1 := by
    have hind_univ : induceEdgeSet G (↑(Finset.univ : Finset V) : Set V) = G.edgeSet := by
      ext e; simp
    have hrk_eq : M.rank = G.graphicMatroid.rk
        (induceEdgeSet G (↑(Finset.univ : Finset V) : Set V)) := by
      rw [hind_univ, ← M.rk_ground]; rfl
    rw [hrk_eq]
    simpa using graphicMatroid_rk_induceEdgeSet_le G Finset.univ
  have hle_num : M.E.ncard ≤ 2 * numColors M c :=
    ncard_ground_le_mul_numColors fun k _ ↦ hclass k
  have hnum_le_rk : numColors M c ≤ M.rank := hrcf.numColors_le_rank
  have hrank_eq : M.rank = Fintype.card V - 1 := by omega
  have hr_pos : 1 ≤ M.rank := by omega
  have hrp : IsRankPreservingColoring M c := by
    rw [isRankPreservingColoring_def]; omega
  have hstd := IsBinary.isStandardColoring_of_isRainbowCircuitFree hM_bin hrcf hrp
  obtain ⟨idx, _, _, hpart⟩ := hstd
  set S : Fin M.rank → Set (Sym2 V) := fun i ↦ colorClass M c (idx i)
  obtain ⟨hdisj, hunion, _, hflat⟩ := isStandardPartition_iff_isFlat.mp hpart
  obtain ⟨_, _, hpar⟩ := isStandardPartition_iff_parallel.mp hpart
  let i₀ : Fin M.rank := ⟨0, hr_pos⟩
  have hS0_singleton : ∃ e₀ ∈ G.edgeSet, S i₀ = {e₀} := by
    obtain ⟨e₀, he₀, hS0_eq⟩ := hpar i₀
    rw [prefix_lt_zero_set S hr_pos, Matroid.contract_empty] at hS0_eq
    have he₀G : e₀ ∈ G.edgeSet := (colorClass_subset_ground M c (idx i₀)) he₀
    have hpar_cl : {f ∈ M.E | M.Parallel e₀ f} = M.parallelClass e₀ := by
      ext f; simp only [mem_sep_iff, Matroid.mem_parallelClass_iff]
      exact ⟨fun hf ↦ hf.2, fun hf ↦ ⟨hf.mem_ground_right, hf⟩⟩
    rw [hpar_cl, Matroid.parallelClass_eq_singleton_of_simple he₀G] at hS0_eq
    exact ⟨e₀, he₀G, hS0_eq⟩
  have hS_le_two : ∀ i : Fin M.rank, (S i).ncard ≤ 2 := fun i ↦ hclass (idx i)
  have hS_sum : ∑ i : Fin M.rank, (S i).ncard = M.E.ncard := by
    have huniv_eq : (⋃ i ∈ (Finset.univ : Finset (Fin M.rank)), S i) = M.E := by
      simpa using hunion
    rw [← ncard_biUnion_eq_sum_disjoint
      (fun i _ ↦ M.ground_finite.subset (colorClass_subset_ground M c (idx i)))
      (fun i _ j _ hij ↦ hdisj hij), huniv_eq]
  have hS0_card : (S i₀).ncard = 1 := by
    obtain ⟨e₀, _, hS0_eq⟩ := hS0_singleton
    rw [hS0_eq, Set.ncard_singleton]
  have hS_two : ∀ i : Fin M.rank, 1 ≤ i.1 → (S i).ncard = 2 := by
    intro i hi1
    have hi_ne : i ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀] at hv; omega
    have hi_er : i ∈ (Finset.univ : Finset (Fin M.rank)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩
    have her_sum : ∑ j ∈ (Finset.univ : Finset (Fin M.rank)).erase i₀, (S j).ncard =
        2 * (M.rank - 1) := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin M.rank))
        (fun j ↦ (S j).ncard) (Finset.mem_univ i₀)
      rw [hS_sum, hS0_card] at hsplit
      omega
    have her_const : ∑ _j ∈ (Finset.univ : Finset (Fin M.rank)).erase i₀, (2 : ℕ) =
        2 * (M.rank - 1) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    by_contra hne2
    have hlt2 : (S i).ncard < 2 := lt_of_le_of_ne (hS_le_two i) hne2
    have hlt_sum : ∑ j ∈ (Finset.univ : Finset (Fin M.rank)).erase i₀, (S j).ncard <
        ∑ _j ∈ (Finset.univ : Finset (Fin M.rank)).erase i₀, 2 :=
      Finset.sum_lt_sum (fun j _ ↦ hS_le_two j) ⟨i, hi_er, hlt2⟩
    exact hlt_sum.ne (her_sum.trans her_const.symm)
  obtain ⟨f, hf_inj, hS0_f, hadj01_f, hSa_f, _, hpref_f⟩ :=
    exists_prefix_vertices_of_standard_partition hr_pos hS0_singleton hS_two hflat hpar
      (M.rank - 1) (by omega)
  have heq_len : M.rank + 1 = M.rank - 1 + 2 := by omega
  let f₀ : Fin (M.rank + 1) → V := f ∘ Fin.cast heq_len
  have hf₀_inj : Function.Injective f₀ := hf_inj.comp (Fin.cast_injective heq_len)
  have hf₀_bij : Function.Bijective f₀ :=
    (Fintype.bijective_iff_injective_and_card f₀).mpr ⟨hf₀_inj, by rw [Fintype.card_fin]; omega⟩
  let σ : Fin (M.rank + 1) ≃ V := Equiv.ofBijective f₀ hf₀_bij
  refine (isH0Constructible_iff_cumulativeEdgePartition G).mpr
    ⟨M.rank, hr_pos, σ, S, ⟨hS0_f, hadj01_f⟩, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨u₁, u₂, hu₁₂, hSi_eq⟩ := hSa_f i.1 hi (by omega)
    exact ⟨u₁, u₂, hu₁₂, hSi_eq⟩
  · rw [hpref_f i.1 (by omega)]
    congr 1
    ext x; simp only [mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t.1, by omega⟩, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t.1, by omega⟩, ht, rfl⟩

/-- **Polymorphic-Color-Type Henneberg `(H0)` Characterization**: universe-polymorphic color-type
formulation of `graphicMatroid_exists_isRainbowCircuitFree_le_two_iff_isH0Constructible`. -/
theorem graphicMatroid_exists_type_isRainbowCircuitFree_le_two_iff_isH0Constructible
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hedge : (Nat.card G.edgeSet : ℤ) = 2 * (Fintype.card V : ℤ) - 3) :
    (∃ (γ : Type*) (c : Sym2 V → γ), IsRainbowCircuitFree G.graphicMatroid c ∧
      ∀ k, (colorClass G.graphicMatroid c k).ncard ≤ 2) ↔
      IsH0Constructible G := by
  constructor
  · rintro ⟨γ, c, hrcf, hclass⟩
    have _ : G.graphicMatroid.Finite := graphicMatroid_finite G
    obtain ⟨c', hrcf', _, hclass'⟩ := exists_nat_isRainbowCircuitFree_of_le hrcf hclass
    exact (graphicMatroid_exists_isRainbowCircuitFree_le_two_iff_isH0Constructible hedge).mp
      ⟨c', hrcf', hclass'⟩
  · intro hG
    obtain ⟨c, hrcf, hclass⟩ := hG.exists_isRainbowCircuitFree_le_two
    refine ⟨ULift ℕ, ULift.up ∘ c,
      fun _ hC hrb ↦ hrcf hC (fun x hx y hy hxy ↦ hrb hx hy (congrArg ULift.up hxy)),
      fun k ↦ ?_⟩
    have hcl_eq : colorClass G.graphicMatroid (ULift.up ∘ c) k =
        colorClass G.graphicMatroid c k.down := by
      ext e; simp only [mem_colorClass_iff, Function.comp_apply]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ congrArg ULift.down h, fun h ↦ by cases k; exact congrArg ULift.up h⟩
    rw [hcl_eq]
    exact hclass k.down

/-- **Natural-Number Edge-Count Henneberg `(H0)` Characterization**: formulation of the `(H0)`
coloring characterization over `ℕ` under `2 ≤ Fintype.card V` and
`Nat.card G.edgeSet = 2 * Fintype.card V - 3`. -/
theorem graphicMatroid_exists_isRainbowCircuitFree_le_two_iff_isH0Constructible_nat
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V)
    (hedge : Nat.card G.edgeSet = 2 * Fintype.card V - 3) :
    (∃ c : Sym2 V → ℕ, IsRainbowCircuitFree G.graphicMatroid c ∧
      ∀ k, (colorClass G.graphicMatroid c k).ncard ≤ 2) ↔
      IsH0Constructible G :=
  graphicMatroid_exists_isRainbowCircuitFree_le_two_iff_isH0Constructible (by omega)

end HennebergCharacterization

/-! ### 4. Non-Converse of `(2, 3)`-Sparsity via the `3`-Prism Laman Graph -/

section NonConversePrism

/-- The graphic matroid of the `3`-prism graph (`prismGraph` on `Fin 6`, which is `(2, 3)`-tight)
admits no rainbow circuit-free coloring in which every color class has size at most `2`. -/
theorem not_exists_isRainbowCircuitFree_le_two_prismGraph :
    ¬ ∃ (γ : Type*) (c : Sym2 (Fin 6) → γ),
      IsRainbowCircuitFree prismGraph.graphicMatroid c ∧
        ∀ k, (colorClass prismGraph.graphicMatroid c k).ncard ≤ 2 := by
  have hedge : (Nat.card prismGraph.edgeSet : ℤ) = 2 * (Fintype.card (Fin 6) : ℤ) - 3 := by
    have hc := prismGraph_card_edgeSet
    have hcard6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
    omega
  rw [graphicMatroid_exists_type_isRainbowCircuitFree_le_two_iff_isH0Constructible hedge]
  exact not_isH0Constructible_prismGraph

/-- **Failure of the Converse of `(2, 3)`-Sparsity**: there exists a finite Laman (`(2, 3)`-tight
and `(2, 3)`-sparse) graph on `Fin 6` whose graphic matroid admits no rainbow circuit-free coloring
with color classes of size at most `2`. -/
theorem exists_isLamanGraph_not_exists_isRainbowCircuitFree_le_two :
    ∃ G : SimpleGraph (Fin 6), G.IsLamanGraph ∧ G.IsLamanSparse ∧
      ¬ ∃ c : Sym2 (Fin 6) → ℕ, IsRainbowCircuitFree G.graphicMatroid c ∧
        ∀ k, (colorClass G.graphicMatroid c k).ncard ≤ 2 :=
  ⟨prismGraph, prismGraph_isLamanGraph, prismGraph_isLamanSparse,
    fun ⟨c, hrcf, hclass⟩ ↦
      not_exists_isRainbowCircuitFree_le_two_prismGraph.{0} ⟨ℕ, c, hrcf, hclass⟩⟩

end NonConversePrism

end Papers.arxiv_2012_05037
