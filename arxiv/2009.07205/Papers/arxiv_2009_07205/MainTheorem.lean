module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Intersection of a partitional
   and a general infinite matroid", arXiv:2009.07205 (Discrete Mathematics 344 (2021), 112514,
   https://doi.org/10.1016/j.disc.2021.112514), https://arxiv.org/abs/2009.07205. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.InfiniteUniform

/-!
# Intersection of a Partitional and a General Infinite Matroid

This module formalizes Section 3 and the main theorem of Attila Joó, *Intersection of a
partitional and a general infinite matroid* (`arXiv:2009.07205`, *Discrete Mathematics* **344**
(2021), 112514). Given an arbitrary (possibly infinite, non-finitary, non-cofinitary) B-matroid
`M` and a direct sum `N` of finitely many Bowler–Geschke uniform matroids on a common ground set,
the pair `{M, N}` satisfies the Bowler–Carmesin Intersection property
`M.HasIntersectionProperty N`.

## Main declarations

- `Papers.arxiv_2009_07205.isBase_indep_trivial_bipartition_right`,
  `Papers.arxiv_2009_07205.isBase_indep_trivial_bipartition_left`: explicit trivial-bipartition
  witnesses `∅ ⊔ B` and `B ⊔ ∅` for the Intersection property when one matroid admits a base
  independent in the other.
- `Papers.arxiv_2009_07205.exists_monotone_common_indep_not_indep_iUnion_nat`: concrete
  counterexample on `ℕ` showing that a monotone chain of common independent sets of two infinite
  uniform matroids need not have a common independent union (obstructing Zorn's lemma).
- `Papers.arxiv_2009_07205.maximal_common_indep_disjointSigma_iff`,
  `Papers.arxiv_2009_07205.maximal_common_indep_disjointSigma_fin_iff`: characterization of
  maximal common independent sets when `N` is a direct sum of uniform matroids (`(U i).E` is
  spanned by `I` in `M` or in `N` for every `i`).
- `Papers.arxiv_2009_07205.exists_maximal_common_indep_disjointSigma_of_finite`,
  `Papers.arxiv_2009_07205.exists_maximal_common_indep_disjointSigma_fin`: finite-iteration
  extension of any common independent set to a maximal common independent set when `N` is a finite
  direct sum of uniform matroids.
- `Papers.arxiv_2009_07205.disjointSigma_biUnion_eq_disjointSum_and_delete_eq_contract`,
  `Papers.arxiv_2009_07205.disjointSigma_union_contract_closure_eq`: direct-sum separator
  decomposition `N = (N ↾ W) ⊕ (N ＼ W)`, equality `N ＼ W = N ／ W`, and closure compatibility
  outside `W`.
- `Papers.arxiv_2009_07205.NoBlockUnionIndepBase`: condition excluding nonempty block unions `W`
  whose restriction `M ↾ W` admits an `N`-independent base.
- `Papers.arxiv_2009_07205.exists_isBase_indep_subset_closure_of_finite`,
  `Papers.arxiv_2009_07205.exists_isBase_indep_subset_closure_fin`: under
  `NoBlockUnionIndepBase M N U`, every common independent set `J` is `M`-spanned by an
  `M`-independent base `B` of `N`.
- `Papers.arxiv_2009_07205.hasIntersectionProperty_disjointSigma_of_finite`,
  `Papers.arxiv_2009_07205.hasIntersectionProperty_disjointSigma_fin`,
  `Papers.arxiv_2009_07205.hasIntersectionProperty_disjointSigma_fin_left`: main theorem
  establishing `M.HasIntersectionProperty N` whenever `N` (or `M`) is a finite direct sum of
  uniform matroids on the same ground set.

## Source correspondence

In `main.tex` (Section 3):
- Observation 3.1: `Papers.arxiv_2009_07205.isBase_indep_trivial_bipartition_right`,
  `Papers.arxiv_2009_07205.isBase_indep_trivial_bipartition_left` (together with
  `Matroid.HasIntersectionProperty.of_isBase_indep_right` and
  `Matroid.HasIntersectionProperty.of_isBase_indep_left` in
  `PaperLib.Combinatorics.Matroid.InfiniteUniform`), inline ordered-disjointness equivalence
  `Papers.arxiv_2009_07205.pairwise_disjoint_ground_fin_iff`, and inline Zorn-chain obstruction
  `Papers.arxiv_2009_07205.exists_monotone_common_indep_not_indep_iUnion_nat`.
- Lemma 3.2: `Papers.arxiv_2009_07205.exists_maximal_common_indep_disjointSigma_of_finite`,
  `Papers.arxiv_2009_07205.exists_maximal_common_indep_disjointSigma_fin`.
- Lemma 3.3: `Papers.arxiv_2009_07205.maximal_common_indep_disjointSigma_iff`,
  `Papers.arxiv_2009_07205.maximal_common_indep_disjointSigma_fin_iff`.
- Observation 3.4:
  `Papers.arxiv_2009_07205.disjointSigma_biUnion_eq_disjointSum_and_delete_eq_contract`,
  `Papers.arxiv_2009_07205.disjointSigma_union_contract_closure_eq`.
- Condition 3.5: `Papers.arxiv_2009_07205.NoBlockUnionIndepBase`,
  `Papers.arxiv_2009_07205.noBlockUnionIndepBase_def`,
  `Papers.arxiv_2009_07205.noBlockUnionIndepBase_iff`,
  `Papers.arxiv_2009_07205.noBlockUnionIndepBase_iff_forall_subset`.
- Theorem 3.6: `Papers.arxiv_2009_07205.exists_isBase_indep_subset_closure_of_finite`,
  `Papers.arxiv_2009_07205.exists_isBase_indep_subset_closure_fin`.
- Theorem 1.4: `Papers.arxiv_2009_07205.hasIntersectionProperty_disjointSigma_of_finite`,
  `Papers.arxiv_2009_07205.hasIntersectionProperty_disjointSigma_fin`,
  `Papers.arxiv_2009_07205.hasIntersectionProperty_disjointSigma_fin_left`.
-/

public section

open Set Function Matroid
open scoped Function

namespace Papers.arxiv_2009_07205

/-! ### 1. Preparatory Lemmas and Maximal Common Independent Sets -/

/-- If `M` and `N` share the same ground set and `B` is an `M`-independent base of `N`, then the
trivial bipartition `∅ ⊔ B` satisfies the disjointness, common-independence, and joint-spanning
conditions of the Intersection property. -/
theorem isBase_indep_trivial_bipartition_right {α : Type*} {M N : Matroid α} {B : Set α}
    (hMN : M.E = N.E) (hBN : N.IsBase B) (hBM : M.Indep B) :
    Disjoint (∅ : Set α) B ∧ M.Indep (∅ ∪ B) ∧ N.Indep (∅ ∪ B) ∧
      M.closure ∅ ∪ N.closure B = M.E :=
  ⟨empty_disjoint B, by simpa only [empty_union] using hBM,
    by simpa only [empty_union] using hBN.indep,
    by rw [hBN.closure_eq, ← hMN, union_eq_self_of_subset_left (M.closure_subset_ground ∅)]⟩

/-- If `M` and `N` share the same ground set and `B` is an `N`-independent base of `M`, then the
trivial bipartition `B ⊔ ∅` satisfies the disjointness, common-independence, and joint-spanning
conditions of the Intersection property. -/
theorem isBase_indep_trivial_bipartition_left {α : Type*} {M N : Matroid α} {B : Set α}
    (hMN : M.E = N.E) (hBM : M.IsBase B) (hBN : N.Indep B) :
    Disjoint B (∅ : Set α) ∧ M.Indep (B ∪ ∅) ∧ N.Indep (B ∪ ∅) ∧
      M.closure B ∪ N.closure ∅ = M.E :=
  ⟨disjoint_empty B, by simpa only [union_empty] using hBM.indep,
    by simpa only [union_empty] using hBN,
    by rw [hBM.closure_eq, union_eq_self_of_subset_right (hMN ▸ N.closure_subset_ground ∅)]⟩

/-- On a finite index family `U : Fin n → Matroid α`, empty intersection `(U i).E ∩ (U j).E = ∅`
for strictly ordered indices `i < j` is equivalent to `Pairwise (Disjoint on fun i ↦ (U i).E)`. -/
theorem pairwise_disjoint_ground_fin_iff {α : Type*} {n : ℕ} {U : Fin n → Matroid α} :
    (∀ i j : Fin n, i < j → (U i).E ∩ (U j).E = ∅) ↔
      Pairwise (Disjoint on fun i : Fin n ↦ (U i).E) := by
  refine ⟨fun h i j hij ↦ disjoint_iff_inter_eq_empty.mpr ?_,
    fun h i j hij ↦ disjoint_iff_inter_eq_empty.mp (h hij.ne)⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · rw [inter_comm]
    exact h j i hgt

/-- Concrete infinite-circuit obstruction on `ℕ`: for `M = N = (unifOn univ 1)✶` and
`I k = {x : ℕ | x < k}`, both `M` and `N` are uniform matroids on `univ`, `I` is a monotone chain
of common independent sets, yet the union `⋃ k, I k` is not independent in `M`. -/
theorem exists_monotone_common_indep_not_indep_iUnion_nat :
    ∃ (M N : Matroid ℕ) (I : ℕ → Set ℕ),
      M.E = N.E ∧ M.IsUniform ∧ N.IsUniform ∧ Monotone I ∧
        (∀ k, M.Indep (I k) ∧ N.Indep (I k)) ∧ ¬ M.Indep (⋃ k, I k) := by
  let U : Matroid ℕ := (unifOn (univ : Set ℕ) 1)✶
  let I : ℕ → Set ℕ := fun k ↦ {x : ℕ | x < k}
  have hUunif : U.IsUniform := (isUniform_unifOn univ 1).dual
  have h1le : (1 : ℕ∞) ≤ (univ : Set ℕ).encard := by
    rw [infinite_univ.encard_eq]
    exact le_top
  have hInd : ∀ k, U.Indep (I k) := fun k ↦ by
    have hIkE : I k ⊆ (unifOn (univ : Set ℕ) 1).E := subset_univ _
    refine (coindep_iff_compl_spanning hIkE).mpr ?_
    have hBase : (unifOn (univ : Set ℕ) 1).IsBase {k} :=
      (unifOn_isBase_iff_of_le h1le).mpr ⟨subset_univ _, encard_singleton k⟩
    exact hBase.spanning_of_superset
      (singleton_subset_iff.mpr ⟨trivial, lt_irrefl k⟩) (subset_univ _)
  have hUnion : (⋃ k, I k) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x + 1, Nat.lt_succ_self x⟩
  refine ⟨U, U, I, rfl, hUunif, hUunif, fun a b hab x hx ↦ lt_of_lt_of_le hx hab,
    fun k ↦ ⟨hInd k, hInd k⟩, ?_⟩
  rw [hUnion]
  intro hUuniv
  have hspan : (unifOn (univ : Set ℕ) 1).Spanning (univ \ univ) :=
    (coindep_iff_compl_spanning (Subset.rfl : univ ⊆ (unifOn (univ : Set ℕ) 1).E)).mp hUuniv
  rw [sdiff_self] at hspan
  obtain ⟨B, hB, hBempty⟩ := hspan.exists_isBase_subset
  have hBcard : B.encard = 1 := ((unifOn_isBase_iff_of_le h1le).mp hB).2
  rw [subset_empty_iff.mp hBempty, encard_empty] at hBcard
  exact one_ne_zero hBcard.symm

/-- **Closure characterization of maximal common independent sets**: when `M` and `N` share the same
ground set and `N` is the direct sum `Matroid.disjointSigma U hdisj` of uniform matroids `U i`, a
common independent set `I` of `M` and `N` is `⊆`-maximal among common independent sets if and only
if every block `(U i).E` is contained in `M.closure I` or in `N.closure I`. -/
theorem maximal_common_indep_disjointSigma_iff {α ι : Type*} {M N : Matroid α}
    {U : ι → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hN : N = Matroid.disjointSigma U hdisj) (hU : ∀ i, (U i).IsUniform)
    {I : Set α} (hIM : M.Indep I) (hIN : N.Indep I) :
    Maximal (fun J ↦ M.Indep J ∧ N.Indep J) I ↔
      ∀ i, (U i).E ⊆ M.closure I ∨ (U i).E ⊆ N.closure I := by
  have hUiN : ∀ i, (U i).E ⊆ N.E := fun i ↦ by
    rw [hN, disjointSigma_ground_eq]
    exact subset_iUnion (fun j ↦ (U j).E) i
  refine ⟨fun hmax i ↦ ?_, fun hcl ↦ ⟨⟨hIM, hIN⟩, fun J ⟨hJM, hJN⟩ hIJ ↦ ?_⟩⟩
  · have hIUi : (U i).Indep (I ∩ (U i).E) := (disjointSigma_indep_iff.mp (hN ▸ hIN)).1 i
    by_cases hBase : (U i).IsBase (I ∩ (U i).E)
    · refine Or.inr fun e hei ↦ ?_
      have hcl_inter : N.closure I ∩ (U i).E = (U i).E := by
        rw [hN, disjointSigma_closure_inter_eq U hdisj I i, hBase.closure_eq]
      exact (hcl_inter ▸ hei).1
    · refine Or.inl fun e hei ↦ ?_
      have heN : e ∈ N.E := hUiN i hei
      have heM : e ∈ M.E := hMN.symm ▸ heN
      by_cases heI : e ∈ I
      · exact M.mem_closure_of_mem' heI heM
      · have hnot_both : ¬ (M.Indep (insert e I) ∧ N.Indep (insert e I)) := fun hboth ↦
          heI ((hmax.eq_of_subset hboth (subset_insert e I)).symm ▸ mem_insert e I)
        by_cases hMe : M.Indep (insert e I)
        · have hNe : ¬ N.Indep (insert e I) := fun hN_ins ↦ hnot_both ⟨hMe, hN_ins⟩
          have he_clN : e ∈ N.closure I :=
            hIN.mem_closure_iff'.mpr ⟨heN, fun hN_ins ↦ (hNe hN_ins).elim⟩
          have he_clUi : e ∈ (U i).closure (I ∩ (U i).E) := by
            rw [← disjointSigma_closure_inter_eq U hdisj I i, ← hN]
            exact ⟨he_clN, hei⟩
          exact (hBase ((hU i).isBase_of_mem_closure hIUi
            ⟨hei, fun hmem ↦ heI hmem.1⟩ he_clUi)).elim
        · exact hIM.mem_closure_iff'.mpr ⟨heM, fun hM_ins ↦ (hMe hM_ins).elim⟩
  · intro e heJ
    by_contra heI
    have heN : e ∈ ⋃ i, (U i).E := by
      rw [← disjointSigma_ground_eq (h := hdisj), ← hN]
      exact hJN.subset_ground heJ
    obtain ⟨i, hei⟩ := mem_iUnion.mp heN
    have hinsM : M.Indep (insert e I) := hJM.subset (insert_subset heJ hIJ)
    have hinsN : N.Indep (insert e I) := hJN.subset (insert_subset heJ hIJ)
    rcases hcl i with hMi | hNi
    · exact heI ((hIM.mem_closure_iff'.mp (hMi hei)).2 hinsM)
    · exact heI ((hIN.mem_closure_iff'.mp (hNi hei)).2 hinsN)

/-- `Fin n`-indexed specialization of `maximal_common_indep_disjointSigma_iff`: a common independent
set `I` of `M` and `N = Matroid.disjointSigma U hdisj` is maximal among common independent sets if
and only if every block `(U i).E` is spanned by `I` in `M` or in `N`. -/
theorem maximal_common_indep_disjointSigma_fin_iff {α : Type*} {M N : Matroid α} {n : ℕ}
    {U : Fin n → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hN : N = Matroid.disjointSigma U hdisj) (hU : ∀ i, (U i).IsUniform)
    {I : Set α} (hIM : M.Indep I) (hIN : N.Indep I) :
    Maximal (fun J ↦ M.Indep J ∧ N.Indep J) I ↔
      ∀ i, (U i).E ⊆ M.closure I ∨ (U i).E ⊆ N.closure I :=
  maximal_common_indep_disjointSigma_iff hdisj hMN hN hU hIM hIN

private lemma exists_common_indep_step {α ι : Type*} {M N : Matroid α} {U : ι → Matroid α}
    (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E)) (hMN : M.E = N.E)
    (hN : N = Matroid.disjointSigma U hdisj) (hU : ∀ i, (U i).IsUniform)
    {K : Set α} (hKM : M.Indep K) (hKN : N.Indep K) (i : ι) :
    ∃ K', K ⊆ K' ∧ M.Indep K' ∧ N.Indep K' ∧
      ((U i).E ⊆ M.closure K' ∨ (U i).E ⊆ N.closure K') := by
  have hUiN : (U i).E ⊆ N.E := by
    rw [hN, disjointSigma_ground_eq]
    exact subset_iUnion (fun j ↦ (U j).E) i
  have hUiM : (U i).E ⊆ M.E := hMN.symm ▸ hUiN
  let M₁ := (M ／ K) ↾ ((U i).E \ K)
  let U₁ := (U i) ／ (K ∩ (U i).E)
  have hE₁ : M₁.E = U₁.E := by
    rw [restrict_ground_eq, contract_ground]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    exact ⟨fun ⟨hxU, hxK⟩ ↦ ⟨hxU, fun h ↦ hxK h.1⟩,
      fun ⟨hxU, hnot⟩ ↦ ⟨hxU, fun hxK ↦ hnot ⟨hxK, hxU⟩⟩⟩
  have hU₁_unif : U₁.IsUniform := (hU i).contract (K ∩ (U i).E)
  have hKUi : (U i).Indep (K ∩ (U i).E) := (disjointSigma_indep_iff.mp (hN ▸ hKN)).1 i
  have hLift : ∀ {B : Set α}, M₁.Indep B → U₁.Indep B → M.Indep (K ∪ B) ∧ N.Indep (K ∪ B) := by
    intro B hBM₁ hBU₁
    have hBsub : B ⊆ (U i).E \ K := (restrict_indep_iff.mp hBM₁).2
    have hMK_ind : (M ／ K).Indep B := (restrict_indep_iff.mp hBM₁).1
    have hM_union : M.Indep (K ∪ B) := by
      rw [union_comm]
      exact (hKM.contract_indep_iff.mp hMK_ind).2
    have hUi_union : (U i).Indep ((K ∪ B) ∩ (U i).E) := by
      have hinter : (K ∪ B) ∩ (U i).E = B ∪ (K ∩ (U i).E) := by
        rw [union_inter_distrib_right, inter_eq_self_of_subset_left (hBsub.trans sdiff_subset),
          union_comm]
      rw [hinter]
      exact (hKUi.contract_indep_iff.mp hBU₁).2
    refine ⟨hM_union, ?_⟩
    rw [hN, disjointSigma_indep_iff]
    have hK_union_sub : K ⊆ ⋃ k, (U k).E := by
      have hK_sub := hKN.subset_ground
      rwa [hN, disjointSigma_ground_eq] at hK_sub
    refine ⟨fun j ↦ ?_, union_subset hK_union_sub
      ((hBsub.trans sdiff_subset).trans (subset_iUnion (fun k ↦ (U k).E) i))⟩
    by_cases hji : j = i
    · subst hji
      exact hUi_union
    · have hdisjB : Disjoint B (U j).E :=
        (hdisj (Ne.symm hji)).mono_left (hBsub.trans sdiff_subset)
      rw [union_inter_distrib_right, hdisjB.inter_eq, union_empty]
      exact (disjointSigma_indep_iff.mp (hN ▸ hKN)).1 j
  rcases hU₁_unif.exists_isBase_indep_or_isBase_indep hE₁ with
    ⟨B, hBU₁, hBM₁⟩ | ⟨B, hBM₁, hBU₁⟩
  · obtain ⟨hM_KB, hN_KB⟩ := hLift hBM₁ hBU₁.indep
    refine ⟨K ∪ B, subset_union_left, hM_KB, hN_KB, Or.inr ?_⟩
    have hBsub : B ⊆ (U i).E \ K := (restrict_indep_iff.mp hBM₁).2
    have hinter : (K ∪ B) ∩ (U i).E = B ∪ (K ∩ (U i).E) := by
      rw [union_inter_distrib_right, inter_eq_self_of_subset_left (hBsub.trans sdiff_subset),
        union_comm]
    have hBaseUi : (U i).IsBase ((K ∪ B) ∩ (U i).E) := by
      rw [hinter]
      exact (hKUi.contract_isBase_iff.mp hBU₁).1
    intro e hei
    have hcl_inter : N.closure (K ∪ B) ∩ (U i).E = (U i).E := by
      rw [hN, disjointSigma_closure_inter_eq U hdisj (K ∪ B) i, hBaseUi.closure_eq]
    exact (hcl_inter ▸ hei).1
  · obtain ⟨hM_KB, hN_KB⟩ := hLift hBM₁.indep hBU₁
    refine ⟨K ∪ B, subset_union_left, hM_KB, hN_KB, Or.inl fun e hei ↦ ?_⟩
    have heM : e ∈ M.E := hUiM hei
    by_cases heKB : e ∈ K ∪ B
    · exact M.mem_closure_of_mem' heKB heM
    · have heK : e ∉ K := fun h ↦ heKB (Or.inl h)
      have heB : e ∉ B := fun h ↦ heKB (Or.inr h)
      have hBsub : B ⊆ (U i).E \ K := hBM₁.subset_ground
      have hnotM₁ : ¬ M₁.Indep (insert e B) := fun hind ↦
        heB ((hBM₁.eq_of_subset_indep hind (subset_insert e B)).symm ▸ mem_insert e B)
      have hins_sub : insert e B ⊆ (U i).E \ K := insert_subset ⟨hei, heK⟩ hBsub
      have hnotMK : ¬ (M ／ K).Indep (insert e B) := fun hind ↦
        hnotM₁ (restrict_indep_iff.mpr ⟨hind, hins_sub⟩)
      have hdisj_ins : Disjoint (insert e B) K := disjoint_sdiff_left.mono_left hins_sub
      refine hM_KB.mem_closure_iff'.mpr ⟨heM, fun hind ↦ False.elim (hnotMK ?_)⟩
      rw [hKM.contract_indep_iff]
      refine ⟨hdisj_ins, ?_⟩
      rwa [insert_union, union_comm B K]

/-- **Extension to a maximal common independent set** over any finite index type `[Finite ι]`: when
`M` and `N` share the same ground set and `N = Matroid.disjointSigma U hdisj` is a finite direct sum
of uniform matroids, every common independent set `I` extends to a `⊆`-maximal common independent
set `K`. -/
theorem exists_maximal_common_indep_disjointSigma_of_finite {α ι : Type*} [Finite ι]
    {M N : Matroid α} {U : ι → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hN : N = Matroid.disjointSigma U hdisj) (hU : ∀ i, (U i).IsUniform)
    {I : Set α} (hIM : M.Indep I) (hIN : N.Indep I) :
    ∃ K, I ⊆ K ∧ Maximal (fun J ↦ M.Indep J ∧ N.Indep J) K := by
  classical
  cases nonempty_fintype ι
  suffices hfin : ∀ S : Finset ι, ∃ K, I ⊆ K ∧ M.Indep K ∧ N.Indep K ∧
      ∀ i ∈ S, (U i).E ⊆ M.closure K ∨ (U i).E ⊆ N.closure K by
    obtain ⟨K, hIK, hKM, hKN, hcl⟩ := hfin Finset.univ
    exact ⟨K, hIK, (maximal_common_indep_disjointSigma_iff hdisj hMN hN hU hKM hKN).mpr
      fun i ↦ hcl i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨I, Subset.rfl, hIM, hIN, by simp⟩
  | insert i S hiS ih =>
    obtain ⟨K₀, hIK₀, hK₀M, hK₀N, hcl₀⟩ := ih
    obtain ⟨K, hK₀K, hKM, hKN, hcli⟩ :=
      exists_common_indep_step hdisj hMN hN hU hK₀M hK₀N i
    refine ⟨K, hIK₀.trans hK₀K, hKM, hKN, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact hcli
    · rcases hcl₀ j hjS with hMj | hNj
      · exact Or.inl (hMj.trans (M.closure_subset_closure hK₀K))
      · exact Or.inr (hNj.trans (N.closure_subset_closure hK₀K))

/-- `Fin n`-indexed specialization of `exists_maximal_common_indep_disjointSigma_of_finite`: every
common independent set `I` of `M` and `N = Matroid.disjointSigma U hdisj` extends to a maximal
common independent set `K`. -/
theorem exists_maximal_common_indep_disjointSigma_fin {α : Type*} {M N : Matroid α} {n : ℕ}
    {U : Fin n → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hN : N = Matroid.disjointSigma U hdisj) (hU : ∀ i, (U i).IsUniform)
    {I : Set α} (hIM : M.Indep I) (hIN : N.Indep I) :
    ∃ K, I ⊆ K ∧ Maximal (fun J ↦ M.Indep J ∧ N.Indep J) K :=
  exists_maximal_common_indep_disjointSigma_of_finite hdisj hMN hN hU hIM hIN

/-! ### 2. Direct-Sum Separator Contraction, Block-Union Condition, and Side Theorem -/

/-- For any direct sum `N = Matroid.disjointSigma U hdisj` and any block union
`W = ⋃ i ∈ S, (U i).E`, `N` decomposes as the disjoint sum `(N ↾ W).disjointSum (N ＼ W)` and
deleting `W` coincides with contracting `W` (`N ＼ W = N ／ W`). -/
theorem disjointSigma_biUnion_eq_disjointSum_and_delete_eq_contract {α ι : Type*}
    {N : Matroid α} {U : ι → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hN : N = Matroid.disjointSigma U hdisj) (S : Set ι) :
    ∃ hdisjW : Disjoint (N ↾ (⋃ i ∈ S, (U i).E)).E (N ＼ (⋃ i ∈ S, (U i).E)).E,
      N = (N ↾ (⋃ i ∈ S, (U i).E)).disjointSum (N ＼ (⋃ i ∈ S, (U i).E)) hdisjW ∧
        N ＼ (⋃ i ∈ S, (U i).E) = N ／ (⋃ i ∈ S, (U i).E) := by
  have hsep : N.IsSeparator (⋃ i ∈ S, (U i).E) :=
    hN ▸ disjointSigma_isSeparator_biUnion U hdisj S
  have hdel_eq_con : N ＼ (⋃ i ∈ S, (U i).E) = N ／ (⋃ i ∈ S, (U i).E) :=
    hsep.delete_eq_contract
  simp_rw [delete_eq_restrict]
  have hdj : Disjoint (N ↾ (⋃ i ∈ S, (U i).E)).E (N ↾ (N.E \ ⋃ i ∈ S, (U i).E)).E := by
    rw [restrict_ground_eq, restrict_ground_eq]
    exact disjoint_sdiff_right
  exact ⟨hdj, hsep.eq_disjointSum, by rwa [← delete_eq_restrict]⟩

/-- For any direct sum `N = Matroid.disjointSigma U hdisj`, block union `W = ⋃ i ∈ S, (U i).E`, and
subset `I ⊆ N.E \ W`, the union `W ∪ (N ／ W).closure I` equals `W ∪ N.closure I` (even when `W`
contains loops of `N`). -/
theorem disjointSigma_union_contract_closure_eq {α ι : Type*}
    {N : Matroid α} {U : ι → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hN : N = Matroid.disjointSigma U hdisj) (S : Set ι) {I : Set α}
    (hI : I ⊆ N.E \ (⋃ i ∈ S, (U i).E)) :
    (⋃ i ∈ S, (U i).E) ∪ (N ／ (⋃ i ∈ S, (U i).E)).closure I =
      (⋃ i ∈ S, (U i).E) ∪ N.closure I := by
  set W := ⋃ i ∈ S, (U i).E
  have hsep : N.IsSeparator W := hN ▸ disjointSigma_isSeparator_biUnion U hdisj S
  have hdisjIW : Disjoint I W := disjoint_sdiff_left.mono_left hI
  rw [← hsep.delete_eq_contract, N.delete_closure_eq_of_disjoint hdisjIW]
  ext x
  simp only [mem_union, mem_sdiff]
  exact ⟨fun h ↦ h.imp_right And.left,
    fun h ↦ h.elim Or.inl fun hx ↦ (em (x ∈ W)).elim Or.inl fun hxW ↦ Or.inr ⟨hx, hxW⟩⟩

/-- Block-union independent-base exclusion condition for matroids `M` and `N` relative to an indexed
family `U : ι → Matroid α`: no nonempty union of blocks `⋃ i ∈ S, (U i).E` admits a base `B` of the
restriction `M ↾ (⋃ i ∈ S, (U i).E)` that is independent in `N`. -/
@[expose]
def NoBlockUnionIndepBase {α ι : Type*} (M N : Matroid α) (U : ι → Matroid α) : Prop :=
  ¬ ∃ (S : Set ι) (B : Set α),
    (⋃ i ∈ S, (U i).E).Nonempty ∧ (M ↾ (⋃ i ∈ S, (U i).E)).IsBase B ∧ N.Indep B

/-- Unfolded definition of `NoBlockUnionIndepBase`. -/
lemma noBlockUnionIndepBase_def {α ι : Type*} {M N : Matroid α} {U : ι → Matroid α} :
    NoBlockUnionIndepBase M N U ↔
      ¬ ∃ (S : Set ι) (B : Set α),
        (⋃ i ∈ S, (U i).E).Nonempty ∧ (M ↾ (⋃ i ∈ S, (U i).E)).IsBase B ∧ N.Indep B :=
  Iff.rfl

/-- Universal-quantifier characterization of `NoBlockUnionIndepBase`. -/
theorem noBlockUnionIndepBase_iff {α ι : Type*} {M N : Matroid α}
    {U : ι → Matroid α} :
    NoBlockUnionIndepBase M N U ↔
      ∀ (S : Set ι) (B : Set α),
        (⋃ i ∈ S, (U i).E).Nonempty → (M ↾ (⋃ i ∈ S, (U i).E)).IsBase B → ¬ N.Indep B := by
  rw [noBlockUnionIndepBase_def]
  push Not
  rfl

/-- When `M.E = N.E` and `N = Matroid.disjointSigma U hdisj`, `NoBlockUnionIndepBase M N U` is
equivalent to the nonexistence of a nonempty subset `W ⊆ M.E` expressible as a union of blocks
`⋃ i ∈ S, (U i).E` such that `M ↾ W` admits an `N`-independent base `B`. -/
theorem noBlockUnionIndepBase_iff_forall_subset {α ι : Type*} {M N : Matroid α}
    {U : ι → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hN : N = Matroid.disjointSigma U hdisj) :
    NoBlockUnionIndepBase M N U ↔
      ¬ ∃ W ⊆ M.E, W.Nonempty ∧ (∃ S : Set ι, W = ⋃ i ∈ S, (U i).E) ∧
        ∃ B, (M ↾ W).IsBase B ∧ N.Indep B := by
  rw [noBlockUnionIndepBase_def]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨S, B, hWne, hBW, hBN⟩
    have hWsub : (⋃ i ∈ S, (U i).E) ⊆ M.E := by
      rw [hMN, hN, disjointSigma_ground_eq]
      exact iUnion₂_subset fun i _ ↦ subset_iUnion (fun j ↦ (U j).E) i
    exact ⟨⋃ i ∈ S, (U i).E, hWsub, hWne, ⟨S, rfl⟩, B, hBW, hBN⟩
  · rintro ⟨_, _, hWne, ⟨S, rfl⟩, B, hBW, hBN⟩
    exact ⟨S, B, hWne, hBW, hBN⟩

private lemma NoBlockUnionIndepBase.restrict_biUnion {α ι : Type*} {M N : Matroid α}
    {U : ι → Matroid α} (hcond : NoBlockUnionIndepBase M N U) (S : Set ι) :
    NoBlockUnionIndepBase (M ↾ (⋃ i ∈ S, (U i).E)) (N ↾ (⋃ i ∈ S, (U i).E))
      (fun s : S ↦ U s.1) := by
  rw [noBlockUnionIndepBase_def] at hcond ⊢
  rintro ⟨T, B, hTne, hBT, hBN'⟩
  have himg : (⋃ i ∈ (Subtype.val '' T : Set ι), (U i).E) = ⋃ s ∈ T, (U s.1).E := by
    rw [biUnion_image]
  have hsub : (⋃ s ∈ T, (U s.1).E) ⊆ ⋃ i ∈ S, (U i).E :=
    iUnion₂_subset fun s _ x hx ↦ mem_iUnion₂.mpr ⟨s.1, s.2, hx⟩
  rw [restrict_restrict_eq _ hsub, ← himg] at hBT
  exact hcond ⟨Subtype.val '' T, B, himg ▸ hTne, hBT, (restrict_indep_iff.mp hBN').1⟩

private lemma exists_common_indep_max_theta {α ι : Type*} [Finite ι]
    {M N : Matroid α} (U : ι → Matroid α) {J : Set α}
    (hJM : M.Indep J) (hJN : N.Indep J) :
    ∃ I, M.Indep I ∧ N.Indep I ∧ J ⊆ M.closure I ∧
      ∀ ⦃K : Set α⦄, M.Indep K → N.Indep K → I ⊆ M.closure K →
        {i : ι | (U i).E ⊆ M.closure K} = {i : ι | (U i).E ⊆ M.closure I} := by
  let θ : Set α → Set ι := fun X ↦ {i : ι | (U i).E ⊆ M.closure X}
  let 𝒞 : Set (Set α) := {X : Set α | M.Indep X ∧ N.Indep X ∧ J ⊆ M.closure X}
  let A : Set ℕ := (fun X ↦ (θ X).ncard) '' 𝒞
  have hJ_mem : J ∈ 𝒞 := ⟨hJM, hJN, M.subset_closure J hJM.subset_ground⟩
  have hA_ne : A.Nonempty := ⟨(θ J).ncard, J, hJ_mem, rfl⟩
  have hA_bdd : BddAbove A := by
    refine ⟨(univ : Set ι).ncard, ?_⟩
    rintro _ ⟨X, _, rfl⟩
    exact ncard_le_ncard (subset_univ (θ X)) (Set.toFinite univ)
  obtain ⟨I, ⟨hIM, hIN, hJI⟩, hI_sup⟩ := Nat.sSup_mem hA_ne hA_bdd
  refine ⟨I, hIM, hIN, hJI, fun K hKM hKN hIK ↦ ?_⟩
  have hcl_IK : M.closure I ⊆ M.closure K :=
    (M.closure_subset_closure hIK).trans_eq (M.closure_closure K)
  have hK_mem : K ∈ 𝒞 := ⟨hKM, hKN, hJI.trans hcl_IK⟩
  have hle : (θ K).ncard ≤ (θ I).ncard :=
    (le_csSup hA_bdd ⟨K, hK_mem, rfl⟩).trans_eq hI_sup.symm
  have hsub : θ I ⊆ θ K := fun i hi ↦ hi.trans hcl_IK
  exact (eq_of_subset_of_ncard_le hsub hle (Set.toFinite (θ K))).symm

private lemma card_subtype_lt_of_ne_univ {ι : Type*} [Finite ι] {S : Set ι} (hS : S ≠ univ) :
    Nat.card S < Nat.card ι := by
  rw [Nat.card_coe_set_eq S, ← ncard_univ ι]
  exact ncard_lt_ncard (ssubset_univ_iff.mpr hS) (Set.toFinite univ)

/-- **Spanning common-independent base existence under `NoBlockUnionIndepBase`** over any finite
index type `[Finite ι]`: if `M.E = N.E`, `N = Matroid.disjointSigma U hdisj` is a finite direct sum
of uniform matroids, and `NoBlockUnionIndepBase M N U` holds, then for every common independent set
`J` of `M` and `N` there exists an `M`-independent base `B` of `N` such that `J ⊆ M.closure B`. -/
theorem exists_isBase_indep_subset_closure_of_finite {α ι : Type*} [Finite ι]
    {M N : Matroid α} {U : ι → Matroid α}
    (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hN : N = Matroid.disjointSigma U hdisj)
    (hU : ∀ i, (U i).IsUniform) (hcond : NoBlockUnionIndepBase M N U)
    {J : Set α} (hJM : M.Indep J) (hJN : N.Indep J) :
    ∃ B, N.IsBase B ∧ M.Indep B ∧ J ⊆ M.closure B := by
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι M N U J with
  | ind n ih =>
    rcases M.E.eq_empty_or_nonempty with hE_empty | hE_ne
    · obtain ⟨B₀, hB₀⟩ := N.exists_isBase
      obtain rfl : B₀ = ∅ := subset_empty_iff.mp (hE_empty ▸ hMN ▸ hB₀.subset_ground)
      obtain rfl : J = ∅ := subset_empty_iff.mp (hE_empty ▸ hJM.subset_ground)
      exact ⟨∅, hB₀, M.empty_indep, empty_subset _⟩
    · obtain ⟨I, hIM, hIN, hJI_cl, hI_max⟩ := exists_common_indep_max_theta U hJM hJN
      set S : Set ι := {i : ι | (U i).E ⊆ M.closure I}
      have hS_ne_univ : S ≠ univ := by
        intro hS_univ
        have hW_eq : (⋃ i ∈ (univ : Set ι), (U i).E) = M.E := by
          rw [biUnion_univ, ← disjointSigma_ground_eq (h := hdisj), ← hN, hMN]
        have hM_cl : M.closure I = M.E := by
          refine Subset.antisymm (M.closure_subset_ground I) ?_
          rw [hMN, hN, disjointSigma_ground_eq]
          exact iUnion_subset fun i ↦ show i ∈ S from hS_univ ▸ mem_univ i
        have hIBase : (M ↾ (⋃ i ∈ (univ : Set ι), (U i).E)).IsBase I := by
          rw [hW_eq, restrict_ground_eq_self]
          exact hIM.isBase_of_spanning ((spanning_iff_closure_eq hIM.subset_ground).mpr hM_cl)
        exact noBlockUnionIndepBase_def.mp hcond ⟨univ, I, hW_eq ▸ hE_ne, hIBase, hIN⟩
      have hcard_lt : Nat.card S < n := hn ▸ card_subtype_lt_of_ne_univ hS_ne_univ
      set E' : Set α := ⋃ i ∈ S, (U i).E
      have hE'N : E' ⊆ N.E := by
        rw [hN, disjointSigma_ground_eq]
        exact iUnion₂_subset fun i _ ↦ subset_iUnion (fun j ↦ (U j).E) i
      have hE'M : E' ⊆ M.E := hMN.symm ▸ hE'N
      let hdisj' : Pairwise (Disjoint on fun s : S ↦ (U s.1).E) :=
        hdisj.comp_of_injective Subtype.val_injective
      have hN' : N ↾ E' = Matroid.disjointSigma (fun s : S ↦ U s.1) hdisj' := by
        rw [hN, disjointSigma_restrict_biUnion U hdisj S]
      have hJM' : (M ↾ E').Indep (I ∩ E') :=
        restrict_indep_iff.mpr ⟨hIM.subset inter_subset_left, inter_subset_right⟩
      have hJN' : (N ↾ E').Indep (I ∩ E') :=
        restrict_indep_iff.mpr ⟨hIN.subset inter_subset_left, inter_subset_right⟩
      obtain ⟨B', hB'N', hB'M', hIE'_cl⟩ := ih (Nat.card S) hcard_lt hdisj'
        (by rw [restrict_ground_eq, restrict_ground_eq]) hN'
        (fun s ↦ hU s.1) (hcond.restrict_biUnion S) hJM' hJN' rfl
      have hB'E' : B' ⊆ E' := hB'N'.subset_ground
      have hB'M : M.Indep B' := (restrict_indep_iff.mp hB'M').1
      have hB'N : N.Indep B' := (restrict_indep_iff.mp hB'N'.indep).1
      set X : Set α := (I \ E') ∪ B'
      have hXM : X ⊆ M.E := union_subset (sdiff_subset.trans hIM.subset_ground) (hB'E'.trans hE'M)
      have hXN : N.Indep X := by
        have hsep : N.IsSeparator E' := hN ▸ disjointSigma_isSeparator_biUnion U hdisj S
        rw [hsep.indep_iff]
        have hX_inter : X ∩ E' = B' := by
          rw [union_inter_distrib_right, disjoint_sdiff_left.inter_eq, empty_union,
            inter_eq_self_of_subset_left hB'E']
        have hX_sdiff : X \ E' = I \ E' := by
          rw [union_sdiff_distrib, sdiff_idem, Set.sdiff_eq_empty.mpr hB'E', union_empty]
        rw [hX_inter, hX_sdiff]
        exact ⟨hB'N, hIN.subset sdiff_subset⟩
      have hIX_cl : I ⊆ M.closure X := by
        intro x hxI
        by_cases hxE' : x ∈ E'
        · have hxB'_cl : x ∈ (M ↾ E').closure B' := hIE'_cl ⟨hxI, hxE'⟩
          by_cases hxB' : x ∈ B'
          · exact M.mem_closure_of_mem' (Or.inr hxB') (hIM.subset_ground hxI)
          · have hnot_ind' : ¬ (M ↾ E').Indep (insert x B') := fun hind ↦
              hxB' ((hB'M'.mem_closure_iff'.mp hxB'_cl).2 hind)
            have hnot_ind : ¬ M.Indep (insert x B') := fun hind ↦
              hnot_ind' (restrict_indep_iff.mpr ⟨hind, insert_subset hxE' hB'E'⟩)
            exact M.closure_subset_closure subset_union_right
              (hB'M.mem_closure_iff'.mpr ⟨hIM.subset_ground hxI, fun h ↦ (hnot_ind h).elim⟩)
        · exact M.mem_closure_of_mem' (Or.inl ⟨hxI, hxE'⟩) (hIM.subset_ground hxI)
      obtain ⟨B₀, hB₀_basis, hB'B₀⟩ := hB'M.subset_isBasis_of_subset subset_union_right hXM
      have hB₀N : N.Indep B₀ := hXN.subset hB₀_basis.subset
      obtain ⟨B, hB₀B, hB_max⟩ :=
        exists_maximal_common_indep_disjointSigma_of_finite hdisj hMN hN hU hB₀_basis.indep hB₀N
      obtain ⟨hBM, hBN⟩ := hB_max.prop
      have hIB_cl : I ⊆ M.closure B := by
        calc I ⊆ M.closure X := hIX_cl
          _ = M.closure B₀ := hB₀_basis.closure_eq_closure.symm
          _ ⊆ M.closure B := M.closure_subset_closure hB₀B
      have hJB_cl : J ⊆ M.closure B :=
        hJI_cl.trans ((M.closure_subset_closure hIB_cl).trans_eq (M.closure_closure B))
      have hΘ_eq : {i : ι | (U i).E ⊆ M.closure B} = S := hI_max hBM hBN hIB_cl
      refine ⟨B, hBN.isBase_of_spanning ?_, hBM, hJB_cl⟩
      rw [spanning_iff_closure_eq hBN.subset_ground]
      refine Subset.antisymm (N.closure_subset_ground B) ?_
      rw [hN, disjointSigma_ground_eq, ← hN]
      refine iUnion_subset fun i ↦ ?_
      by_cases hiS : i ∈ S
      · have hBase_s : (U i).IsBase (B' ∩ (U i).E) :=
          (disjointSigma_isBase_iff.mp (hN' ▸ hB'N')).1 ⟨i, hiS⟩
        have hBUi_ind : (U i).Indep (B ∩ (U i).E) :=
          (disjointSigma_indep_iff.mp (hN ▸ hBN)).1 i
        have hBase_B : (U i).IsBase (B ∩ (U i).E) := by
          have hEq := hBase_s.eq_of_subset_indep hBUi_ind
            (inter_subset_inter_left _ (hB'B₀.trans hB₀B))
          exact hEq ▸ hBase_s
        intro e hei
        have hcl_inter : N.closure B ∩ (U i).E = (U i).E := by
          rw [hN, disjointSigma_closure_inter_eq U hdisj B i, hBase_B.closure_eq]
        exact (hcl_inter ▸ hei).1
      · have hnotM : ¬ (U i).E ⊆ M.closure B := fun hsub ↦ hiS (hΘ_eq ▸ hsub)
        have hchar := (maximal_common_indep_disjointSigma_iff hdisj hMN hN hU hBM hBN).mp hB_max i
        exact hchar.resolve_left hnotM

/-- `Fin n`-indexed specialization of `exists_isBase_indep_subset_closure_of_finite`: under
`NoBlockUnionIndepBase M N U`, every common independent set `J` of `M` and
`N = Matroid.disjointSigma U hdisj` is contained in the `M`-closure of an `M`-independent base `B`
of `N`. -/
theorem exists_isBase_indep_subset_closure_fin {α : Type*} {M N : Matroid α} {n : ℕ}
    {U : Fin n → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hN : N = Matroid.disjointSigma U hdisj)
    (hU : ∀ i, (U i).IsUniform) (hcond : NoBlockUnionIndepBase M N U)
    {J : Set α} (hJM : M.Indep J) (hJN : N.Indep J) :
    ∃ B, N.IsBase B ∧ M.Indep B ∧ J ⊆ M.closure B :=
  exists_isBase_indep_subset_closure_of_finite hdisj hMN hN hU hcond hJM hJN

/-! ### 3. Main Theorem: Intersection of a Finite Direct Sum of Uniform Matroids -/

/-- **Intersection property for a finite direct sum of uniform matroids** over `[Finite ι]`: if `M`
and `N` are matroids on the same ground set and `N = Matroid.disjointSigma U hdisj` is a finite
direct sum of Bowler–Geschke uniform matroids, then `M.HasIntersectionProperty N` holds. -/
theorem hasIntersectionProperty_disjointSigma_of_finite {α ι : Type*} [Finite ι]
    {M N : Matroid α} {U : ι → Matroid α}
    (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hN : N = Matroid.disjointSigma U hdisj)
    (hU : ∀ i, (U i).IsUniform) :
    M.HasIntersectionProperty N := by
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι M N U with
  | ind n ih =>
    by_cases hcond : NoBlockUnionIndepBase M N U
    · obtain ⟨B, hBN, hBM, -⟩ := exists_isBase_indep_subset_closure_of_finite
        hdisj hMN hN hU hcond M.empty_indep N.empty_indep
      exact HasIntersectionProperty.of_isBase_indep_right hMN hBN hBM
    · rw [noBlockUnionIndepBase_def] at hcond
      push Not at hcond
      obtain ⟨S, B, hW_ne, hBW, hBN⟩ := hcond
      set W : Set α := ⋃ i ∈ S, (U i).E
      have hWN : W ⊆ N.E := by
        rw [hN, disjointSigma_ground_eq]
        exact iUnion₂_subset fun i _ ↦ subset_iUnion (fun j ↦ (U j).E) i
      have hWM : W ⊆ M.E := hMN.symm ▸ hWN
      have hB_basis : M.IsBasis B W := (isBase_restrict_iff hWM).mp hBW
      have hSc_ne_univ : (Sᶜ : Set ι) ≠ univ := by
        obtain ⟨x, hxW⟩ := hW_ne
        obtain ⟨i₀, hi₀S, -⟩ := mem_iUnion₂.mp hxW
        intro hEq
        exact (show i₀ ∈ (Sᶜ : Set ι) from hEq ▸ mem_univ i₀) hi₀S
      have hcard_lt : Nat.card (Sᶜ : Set ι) < n := hn ▸ card_subtype_lt_of_ne_univ hSc_ne_univ
      let hdisj_c : Pairwise (Disjoint on fun s : (Sᶜ : Set ι) ↦ (U s.1).E) :=
        hdisj.comp_of_injective Subtype.val_injective
      have hNW_eq : N ／ W = Matroid.disjointSigma (fun s : (Sᶜ : Set ι) ↦ U s.1) hdisj_c := by
        rw [hN, disjointSigma_contract_biUnion U hdisj S]
      have hE_con : (M ／ W).E = (N ／ W).E := by rw [contract_ground, contract_ground, hMN]
      have hIH := ih (Nat.card (Sᶜ : Set ι)) hcard_lt hdisj_c hE_con hNW_eq (fun s ↦ hU s.1) rfl
      obtain ⟨-, I_MW, I_NW, hdisj_I, hIMW, hINW, hcl_MW⟩ := hasIntersectionProperty_def.mp hIH
      have hI_sub_MW : I_MW ∪ I_NW ⊆ M.E \ W := by
        simpa only [contract_ground] using hIMW.subset_ground
      have hdisj_W_union : Disjoint W (I_MW ∪ I_NW) :=
        disjoint_sdiff_right.mono_right hI_sub_MW
      have hBW_sub : B ⊆ W := hB_basis.subset
      refine hasIntersectionProperty_def.mpr ⟨hMN, I_MW ∪ B, I_NW, ?_, ?_, ?_, ?_⟩
      · exact disjoint_union_left.mpr
          ⟨hdisj_I, (hdisj_W_union.mono_left hBW_sub).mono_right subset_union_right⟩
      · have h_union : (I_MW ∪ B) ∪ I_NW = (I_MW ∪ I_NW) ∪ B := union_right_comm I_MW B I_NW
        rw [h_union]
        exact (hB_basis.contract_indep_iff.mp hIMW).1
      · have hsep : N.IsSeparator W := hN ▸ disjointSigma_isSeparator_biUnion U hdisj S
        have h_union : (I_MW ∪ B) ∪ I_NW = (I_MW ∪ I_NW) ∪ B := union_right_comm I_MW B I_NW
        rw [h_union, hsep.indep_iff]
        have hinter : ((I_MW ∪ I_NW) ∪ B) ∩ W = B := by
          rw [union_inter_distrib_right, hdisj_W_union.symm.inter_eq, empty_union,
            inter_eq_self_of_subset_left hBW_sub]
        have hsdiff : ((I_MW ∪ I_NW) ∪ B) \ W = I_MW ∪ I_NW := by
          rw [union_sdiff_distrib, hdisj_W_union.symm.sdiff_eq_left,
            Set.sdiff_eq_empty.mpr hBW_sub, union_empty]
        have hIN_rest : N.Indep (I_MW ∪ I_NW) := by
          rw [← hsep.delete_eq_contract] at hINW
          exact (delete_indep_iff.mp hINW).1
        rw [hinter, hsdiff]
        exact ⟨hBN, hIN_rest⟩
      · refine Subset.antisymm (union_subset (M.closure_subset_ground _)
          (hMN.symm ▸ N.closure_subset_ground _)) fun e heM ↦ ?_
        by_cases heW : e ∈ W
        · exact Or.inl (M.closure_subset_closure subset_union_right (hB_basis.subset_closure heW))
        · have he_con : e ∈ (M ／ W).E := by
            rw [contract_ground]
            exact ⟨heM, heW⟩
          rw [← hcl_MW] at he_con
          rcases he_con with he_cl_MW | he_cl_NW
          · refine Or.inl ?_
            by_cases he_IMW : e ∈ I_MW
            · exact M.mem_closure_of_mem' (Or.inl he_IMW) heM
            · have hIMW_only : (M ／ W).Indep I_MW := hIMW.subset subset_union_left
              have hnot_con : ¬ (M ／ W).Indep (insert e I_MW) := fun hind ↦
                he_IMW ((hIMW_only.mem_closure_iff'.mp he_cl_MW).2 hind)
              have hdisj_ins : Disjoint W (insert e I_MW) :=
                disjoint_insert_right.mpr ⟨heW, hdisj_W_union.mono_right subset_union_left⟩
              have hIM_ind : M.Indep (I_MW ∪ B) :=
                (hB_basis.contract_indep_iff.mp (hIMW.subset subset_union_left)).1
              refine hIM_ind.mem_closure_iff'.mpr ⟨heM, fun hind ↦ False.elim (hnot_con ?_)⟩
              rw [hB_basis.contract_indep_iff]
              refine ⟨?_, hdisj_ins⟩
              rwa [insert_union]
          · refine Or.inr ?_
            have hINW_sub : I_NW ⊆ N.E \ W :=
              subset_union_right.trans (hMN ▸ hI_sub_MW)
            have hW_cl := disjointSigma_union_contract_closure_eq hdisj hN S hINW_sub
            have he_union : e ∈ W ∪ N.closure I_NW :=
              hW_cl ▸ Or.inr he_cl_NW
            exact he_union.resolve_left heW

/-- **Intersection property for a `Fin n`-indexed direct sum of uniform matroids (right form)**: let
`M` and `N` be matroids on a common ground set such that `N = Matroid.disjointSigma U hdisj` is the
direct sum of `n` uniform matroids `U i` with pairwise disjoint ground sets. Then
`M.HasIntersectionProperty N` holds. -/
theorem hasIntersectionProperty_disjointSigma_fin {α : Type*} {M N : Matroid α} {n : ℕ}
    {U : Fin n → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hN : N = Matroid.disjointSigma U hdisj)
    (hU : ∀ i, (U i).IsUniform) :
    M.HasIntersectionProperty N :=
  hasIntersectionProperty_disjointSigma_of_finite hdisj hMN hN hU

/-- **Symmetric left form of `hasIntersectionProperty_disjointSigma_fin`**: if `M` and `N` share the
same ground set and `M = Matroid.disjointSigma U hdisj` is the direct sum of `n` uniform matroids
`U i`, then `M.HasIntersectionProperty N` holds. -/
theorem hasIntersectionProperty_disjointSigma_fin_left {α : Type*} {M N : Matroid α} {n : ℕ}
    {U : Fin n → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E))
    (hMN : M.E = N.E) (hM : M = Matroid.disjointSigma U hdisj)
    (hU : ∀ i, (U i).IsUniform) :
    M.HasIntersectionProperty N :=
  (hasIntersectionProperty_disjointSigma_fin hdisj hMN.symm hM hU).symm

/-! ### 4. Intended-Domain Non-Finitary Non-Cofinitary Joint Witness on `ℕ` -/

private lemma not_finitary_disjointSigma_of_not_finitary {α ι : Type*} {V : ι → Matroid α}
    (hdisj : Pairwise (Disjoint on fun i ↦ (V i).E)) (i : ι)
    (hnot : ¬ (V i).Finitary) : ¬ (Matroid.disjointSigma V hdisj).Finitary := by
  intro hfin
  let D := (Matroid.disjointSigma V hdisj).E \ (V i).E
  have hdel_fin : ((Matroid.disjointSigma V hdisj) ＼ D).Finitary := inferInstance
  have hVi_sub : (V i).E ⊆ (Matroid.disjointSigma V hdisj).E := by
    rw [disjointSigma_ground_eq]
    exact subset_iUnion (fun j ↦ (V j).E) i
  have hdel_eq : (Matroid.disjointSigma V hdisj) ＼ D = V i := by
    rw [delete_eq_restrict, sdiff_sdiff_cancel_left hVi_sub, disjointSigma_restrict_single]
  exact hnot (hdel_eq ▸ hdel_fin)

private lemma unifOn_dual_one_indep_compl_singleton {α : Type*} {E : Set α}
    (hE : E.Infinite) {y : α} (hy : y ∈ E) : ((unifOn E 1)✶).Indep (E \ {y}) := by
  have h1le : (1 : ℕ∞) ≤ E.encard := by
    rw [hE.encard_eq]
    exact le_top
  have hsub : E \ {y} ⊆ (unifOn E 1).E := sdiff_subset
  refine (coindep_iff_compl_spanning hsub).mpr ?_
  rw [unifOn_ground]
  have hsdiff : E \ (E \ {y}) = {y} := by
    ext z
    simp only [mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hzE, hnot⟩ ↦ by_contra fun hzy ↦ hnot ⟨hzE, hzy⟩,
      fun hzy ↦ ⟨hzy ▸ hy, fun h ↦ h.2 hzy⟩⟩
  rw [hsdiff]
  exact ((unifOn_isBase_iff_of_le h1le).mpr
    ⟨singleton_subset_iff.mpr hy, encard_singleton y⟩).spanning

private def evenNat : Set ℕ := {k : ℕ | k % 2 = 0}
private def oddNat : Set ℕ := {k : ℕ | k % 2 = 1}
private def modFourZeroNat : Set ℕ := {k : ℕ | k % 4 = 0}
private def modFourTwoNat : Set ℕ := {k : ℕ | k % 4 = 2}

private lemma modFourZeroNat_infinite : modFourZeroNat.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 4 * m)
    (fun _ _ h ↦ by dsimp at h; omega) (fun m ↦ show (4 * m) % 4 = 0 by omega)
private lemma modFourTwoNat_infinite : modFourTwoNat.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 4 * m + 2)
    (fun _ _ h ↦ by dsimp at h; omega) (fun m ↦ show (4 * m + 2) % 4 = 2 by omega)
private lemma evenNat_infinite : evenNat.Infinite :=
  modFourZeroNat_infinite.mono fun k hk ↦ by change k % 4 = 0 at hk; change k % 2 = 0; omega
private lemma oddNat_infinite : oddNat.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 1)
    (fun _ _ h ↦ by dsimp at h; omega) (fun m ↦ show (2 * m + 1) % 2 = 1 by omega)

private noncomputable def witnessU : Fin 2 → Matroid ℕ :=
  fun i ↦ if i = 0 then unifOn evenNat 2 else (unifOn oddNat 1)✶

private lemma witnessU_pairwise_disjoint :
    Pairwise (Disjoint on fun i : Fin 2 ↦ (witnessU i).E) := by
  rintro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
  have hne : iv ≠ jv := fun h ↦ hij (Fin.ext h)
  by_cases hi0 : iv = 0
  · have hj1 : jv = 1 := by omega
    rw [onFun, show (⟨iv, hi⟩ : Fin 2) = 0 from Fin.ext hi0,
      show (⟨jv, hj⟩ : Fin 2) = 1 from Fin.ext hj1]
    exact disjoint_left.mpr fun k (hk0 : k % 2 = 0) (hk1 : k % 2 = 1) ↦ by omega
  · have hi1 : iv = 1 := by omega
    have hj0 : jv = 0 := by omega
    rw [onFun, show (⟨iv, hi⟩ : Fin 2) = 1 from Fin.ext hi1,
      show (⟨jv, hj⟩ : Fin 2) = 0 from Fin.ext hj0]
    exact disjoint_left.mpr fun k (hk1 : k % 2 = 1) (hk0 : k % 2 = 0) ↦ by omega

private noncomputable def witnessV : Fin 3 → Matroid ℕ :=
  fun j ↦ if j = 0 then unifOn modFourZeroNat 1 else
    if j = 1 then (unifOn modFourTwoNat 1)✶ else freeOn oddNat

private lemma witnessV_pairwise_disjoint :
    Pairwise (Disjoint on fun j : Fin 3 ↦ (witnessV j).E) := by
  rintro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
  have hne : iv ≠ jv := fun h ↦ hij (Fin.ext h)
  rw [onFun]
  rcases iv with _ | _ | iv <;> rcases jv with _ | _ | jv
  · exact (hne rfl).elim
  · exact disjoint_left.mpr fun k (hk0 : k % 4 = 0) (hk2 : k % 4 = 2) ↦ by omega
  · obtain rfl : jv = 0 := by omega
    exact disjoint_left.mpr fun k (hk0 : k % 4 = 0) (hk1 : k % 2 = 1) ↦ by omega
  · exact disjoint_left.mpr fun k (hk2 : k % 4 = 2) (hk0 : k % 4 = 0) ↦ by omega
  · exact (hne rfl).elim
  · obtain rfl : jv = 0 := by omega
    exact disjoint_left.mpr fun k (hk2 : k % 4 = 2) (hk1 : k % 2 = 1) ↦ by omega
  · exact disjoint_left.mpr fun k (hk1 : k ∈ (witnessV ⟨iv + 2, hi⟩).E) (hk0 : k % 4 = 0) ↦ by
      obtain rfl : iv = 0 := by omega
      change k % 2 = 1 at hk1; omega
  · exact disjoint_left.mpr fun k (hk1 : k ∈ (witnessV ⟨iv + 2, hi⟩).E) (hk2 : k % 4 = 2) ↦ by
      obtain rfl : iv = 0 := by omega
      change k % 2 = 1 at hk1; omega
  · exact (hne (by omega)).elim

private lemma witnessV_iUnion_ground_eq : (⋃ j : Fin 3, (witnessV j).E) = univ := by
  refine eq_univ_of_forall fun k ↦ mem_iUnion.mpr ?_
  by_cases hk2 : k % 2 = 0
  · exact if hk4 : k % 4 = 0 then ⟨0, hk4⟩ else ⟨1, show k % 4 = 2 by omega⟩
  · exact ⟨2, show k % 2 = 1 by omega⟩

private lemma witness_noBlockUnionIndepBase :
    NoBlockUnionIndepBase (Matroid.disjointSigma witnessV witnessV_pairwise_disjoint)
      (Matroid.disjointSigma witnessU witnessU_pairwise_disjoint) witnessU := by
  set M := Matroid.disjointSigma witnessV witnessV_pairwise_disjoint
  set N := Matroid.disjointSigma witnessU witnessU_pairwise_disjoint
  rw [noBlockUnionIndepBase_def]
  rintro ⟨S, B, hW_ne, hBW, hBN⟩
  set W := ⋃ i ∈ S, (witnessU i).E
  have hBM_ind : M.Indep B := (restrict_indep_iff.mp hBW.indep).1
  have hBW_sub : B ⊆ W := hBW.subset_ground
  by_cases h0S : (0 : Fin 2) ∈ S
  · have hE₀W : evenNat ⊆ W := fun x hx ↦ mem_iUnion₂.mpr ⟨0, h0S, hx⟩
    have hE₀bE₀ : modFourTwoNat ⊆ evenNat := fun k (hk : k % 4 = 2) ↦ show k % 2 = 0 by omega
    have hsub_sing : (modFourTwoNat \ B).Subsingleton := by
      intro x hx y hy
      by_contra hxy
      have hins_V1 : ((unifOn modFourTwoNat 1)✶).Indep (insert x (B ∩ modFourTwoNat)) := by
        refine (unifOn_dual_one_indep_compl_singleton modFourTwoNat_infinite hy.1).subset ?_
        exact insert_subset ⟨hx.1, hxy⟩ fun z hz ↦ ⟨hz.2, fun hzy ↦ hy.2 (hzy ▸ hz.1)⟩
      have hins_M : M.Indep (insert x B) := by
        rw [disjointSigma_indep_iff]
        refine ⟨fun j ↦ ?_, witnessV_iUnion_ground_eq.symm ▸ subset_univ _⟩
        rcases j with ⟨jv, hj⟩
        rcases jv with _ | _ | jv
        · have hx0 : x ∉ (witnessV 0).E := fun (h0 : x % 4 = 0) ↦ by
            have hx2 : x % 4 = 2 := hx.1; omega
          rw [show (⟨0, hj⟩ : Fin 3) = 0 from rfl, insert_inter_of_notMem hx0]
          exact (disjointSigma_indep_iff.mp hBM_ind).1 0
        · rw [show (⟨1, hj⟩ : Fin 3) = 1 from rfl]
          change ((unifOn modFourTwoNat 1)✶).Indep (insert x B ∩ modFourTwoNat)
          rw [insert_inter_of_mem hx.1]
          exact hins_V1
        · have hj2 : jv = 0 := by omega
          subst hj2
          have hx2 : x ∉ (witnessV 2).E := fun (h2 : x % 2 = 1) ↦ by
            have hx4 : x % 4 = 2 := hx.1; omega
          rw [show (⟨2, hj⟩ : Fin 3) = 2 from rfl, insert_inter_of_notMem hx2]
          exact (disjointSigma_indep_iff.mp hBM_ind).1 2
      have hins_W : (M ↾ W).Indep (insert x B) :=
        restrict_indep_iff.mpr ⟨hins_M, insert_subset (hE₀W (hE₀bE₀ hx.1)) hBW_sub⟩
      exact hx.2 ((hBW.eq_of_subset_indep hins_W (subset_insert x B)).symm ▸ mem_insert x B)
    have hBE₀b_inf : (modFourTwoNat \ (modFourTwoNat \ B)).Infinite :=
      modFourTwoNat_infinite.sdiff hsub_sing.finite
    have hBE₀_inf : (B ∩ evenNat).Infinite := hBE₀b_inf.mono
      fun z (hz : z ∈ modFourTwoNat \ (modFourTwoNat \ B)) ↦
        ⟨by_contra fun hzB ↦ hz.2 ⟨hz.1, hzB⟩, hE₀bE₀ hz.1⟩
    have hU0_ind : (unifOn evenNat 2).Indep (B ∩ evenNat) := (disjointSigma_indep_iff.mp hBN).1 0
    have hle2 : (B ∩ evenNat).encard ≤ 2 := (unifOn_indep_iff.mp hU0_ind).2
    rw [hBE₀_inf.encard_eq] at hle2
    exact absurd hle2 (by simp)
  · have h1S : (1 : Fin 2) ∈ S := by
      obtain ⟨x, hxW⟩ := hW_ne
      obtain ⟨⟨iv, hi⟩, hiS, _⟩ := mem_iUnion₂.mp hxW
      by_cases h0 : iv = 0
      · exact (h0S ((show (⟨iv, hi⟩ : Fin 2) = 0 from Fin.ext h0) ▸ hiS)).elim
      · have hiv1 : iv = 1 := by omega
        exact (show (⟨iv, hi⟩ : Fin 2) = 1 from Fin.ext hiv1) ▸ hiS
    have hE₁W : oddNat ⊆ W := fun x hx ↦ mem_iUnion₂.mpr ⟨1, h1S, hx⟩
    have hE₁B : oddNat ⊆ B := by
      intro x hxE₁
      by_contra hxB
      have hins_M : M.Indep (insert x B) := by
        rw [disjointSigma_indep_iff]
        refine ⟨fun j ↦ ?_, witnessV_iUnion_ground_eq.symm ▸ subset_univ _⟩
        rcases j with ⟨jv, hj⟩
        rcases jv with _ | _ | jv
        · have hx0 : x ∉ (witnessV 0).E := fun (h0 : x % 4 = 0) ↦ by
            have hx1 : x % 2 = 1 := hxE₁; omega
          rw [show (⟨0, hj⟩ : Fin 3) = 0 from rfl, insert_inter_of_notMem hx0]
          exact (disjointSigma_indep_iff.mp hBM_ind).1 0
        · have hx1 : x ∉ (witnessV 1).E := fun (h1 : x % 4 = 2) ↦ by
            have hx_odd : x % 2 = 1 := hxE₁; omega
          rw [show (⟨1, hj⟩ : Fin 3) = 1 from rfl, insert_inter_of_notMem hx1]
          exact (disjointSigma_indep_iff.mp hBM_ind).1 1
        · have hj2 : jv = 0 := by omega
          subst hj2
          rw [show (⟨2, hj⟩ : Fin 3) = 2 from rfl, show witnessV 2 = freeOn oddNat from rfl,
            freeOn_indep_iff]
          exact inter_subset_right
      have hins_W : (M ↾ W).Indep (insert x B) :=
        restrict_indep_iff.mpr ⟨hins_M, insert_subset (hE₁W hxE₁) hBW_sub⟩
      exact hxB ((hBW.eq_of_subset_indep hins_W (subset_insert x B)).symm ▸ mem_insert x B)
    have hU1_ind : ((unifOn oddNat 1)✶).Indep (B ∩ oddNat) := (disjointSigma_indep_iff.mp hBN).1 1
    rw [inter_eq_self_of_subset_right hE₁B] at hU1_ind
    have hspan : (unifOn oddNat 1).Spanning (oddNat \ oddNat) :=
      (coindep_iff_compl_spanning (Subset.rfl : oddNat ⊆ (unifOn oddNat 1).E)).mp hU1_ind
    rw [Set.sdiff_self] at hspan
    obtain ⟨B₁, hB₁, hB₁_emp⟩ := hspan.exists_isBase_subset
    have h1le_E₁ : (1 : ℕ∞) ≤ oddNat.encard := by
      rw [oddNat_infinite.encard_eq]
      exact le_top
    have hcard1 : B₁.encard = 1 := ((unifOn_isBase_iff_of_le h1le_E₁).mp hB₁).2
    rw [subset_empty_iff.mp hB₁_emp, encard_empty] at hcard1
    exact one_ne_zero hcard1.symm

-- Intended-domain joint non-vacuity witness on `ℕ`: there exist matroids `M, N : Matroid ℕ`
-- on ground set `univ`, a `2`-block family `U : Fin 2 → Matroid ℕ` of infinite uniform matroids,
-- and a nonempty common independent set `J : Set ℕ` such that neither `M` nor `N` is finitary or
-- cofinitary, `NoBlockUnionIndepBase M N U` holds, `M.HasIntersectionProperty N` holds, and `N`
-- admits an `M`-independent base `B` spanning `J` in `M`.
example :
    ∃ (M N : Matroid ℕ) (U : Fin 2 → Matroid ℕ)
      (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E)) (J : Set ℕ),
      M.E = univ ∧ M.E = N.E ∧ M.E.Infinite ∧
      ¬ M.Finitary ∧ ¬ M.Cofinitary ∧ ¬ N.Finitary ∧ ¬ N.Cofinitary ∧
      N = Matroid.disjointSigma U hdisj ∧
      (∀ i, (U i).IsUniform) ∧ (∀ i, ((U i).E).Infinite) ∧
      NoBlockUnionIndepBase M N U ∧
      J.Nonempty ∧ M.Indep J ∧ N.Indep J ∧
      M.HasIntersectionProperty N ∧
      (∃ B, N.IsBase B ∧ M.Indep B ∧ J ⊆ M.closure B) := by
  let M : Matroid ℕ := Matroid.disjointSigma witnessV witnessV_pairwise_disjoint
  let N : Matroid ℕ := Matroid.disjointSigma witnessU witnessU_pairwise_disjoint
  have hUU_univ : (⋃ i : Fin 2, (witnessU i).E) = univ := eq_univ_of_forall fun k ↦
    mem_iUnion.mpr (if hk2 : k % 2 = 0 then ⟨0, hk2⟩ else ⟨1, show k % 2 = 1 by omega⟩)
  have hME : M.E = univ := disjointSigma_ground_eq.trans witnessV_iUnion_ground_eq
  have hNE : N.E = univ := disjointSigma_ground_eq.trans hUU_univ
  have hMN : M.E = N.E := hME.trans hNE.symm
  have hU_unif : ∀ i : Fin 2, (witnessU i).IsUniform := by
    rintro ⟨iv, hi⟩
    by_cases h0 : iv = 0
    · subst h0; exact isUniform_unifOn evenNat 2
    · have hiv1 : iv = 1 := by omega
      rw [show (⟨iv, hi⟩ : Fin 2) = 1 from Fin.ext hiv1]
      exact (isUniform_unifOn oddNat 1).dual
  have hU_inf : ∀ i : Fin 2, ((witnessU i).E).Infinite := by
    rintro ⟨iv, hi⟩
    by_cases h0 : iv = 0
    · subst h0; exact evenNat_infinite
    · have hiv1 : iv = 1 := by omega
      rw [show (⟨iv, hi⟩ : Fin 2) = 1 from Fin.ext hiv1]
      exact oddNat_infinite
  have hnot_M_fin : ¬ M.Finitary :=
    not_finitary_disjointSigma_of_not_finitary witnessV_pairwise_disjoint 1
      (not_finitary_unifOn_dual_of_infinite modFourTwoNat_infinite (le_refl 1))
  have hnot_M_cofin : ¬ M.Cofinitary := by
    rw [cofinitary_iff, disjointSigma_dual]
    exact not_finitary_disjointSigma_of_not_finitary _ 0
      (not_finitary_unifOn_dual_of_infinite modFourZeroNat_infinite (le_refl 1))
  have hnot_N_fin : ¬ N.Finitary :=
    not_finitary_disjointSigma_of_not_finitary witnessU_pairwise_disjoint 1
      (not_finitary_unifOn_dual_of_infinite oddNat_infinite (le_refl 1))
  have hnot_N_cofin : ¬ N.Cofinitary := by
    rw [cofinitary_iff, disjointSigma_dual]
    exact not_finitary_disjointSigma_of_not_finitary _ 0
      (not_finitary_unifOn_dual_of_infinite evenNat_infinite (by omega))
  let J : Set ℕ := {0, 1}
  have hJM : M.Indep J := by
    rw [disjointSigma_indep_iff]
    refine ⟨fun j ↦ ?_, witnessV_iUnion_ground_eq.symm ▸ subset_univ _⟩
    rcases j with ⟨jv, hj⟩
    rcases jv with _ | _ | jv
    · rw [show witnessV ⟨0, hj⟩ = unifOn modFourZeroNat 1 from rfl, unifOn_indep_iff]
      refine ⟨inter_subset_right, ?_⟩
      have hinter : J ∩ (unifOn modFourZeroNat 1).E ⊆ {0} := by
        rintro x ⟨hxJ, hx0 : x % 4 = 0⟩
        rcases hxJ with rfl | rfl <;> [exact rfl; omega]
      exact (encard_le_encard hinter).trans_eq (encard_singleton 0)
    · rw [show witnessV ⟨1, hj⟩ = (unifOn modFourTwoNat 1)✶ from rfl]
      have hinter : J ∩ ((unifOn modFourTwoNat 1)✶).E = ∅ := by
        ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hxJ, hx2 : x % 4 = 2⟩; rcases hxJ with rfl | rfl <;> omega
      rw [hinter]; exact ((unifOn modFourTwoNat 1)✶).empty_indep
    · obtain rfl : jv = 0 := by omega
      rw [show witnessV ⟨2, hj⟩ = freeOn oddNat from rfl, freeOn_indep_iff]
      exact inter_subset_right
  have hJN : N.Indep J := by
    rw [disjointSigma_indep_iff]
    refine ⟨fun i ↦ ?_, hUU_univ.symm ▸ subset_univ _⟩
    rcases i with ⟨iv, hi⟩
    by_cases h0 : iv = 0
    · subst h0
      rw [show witnessU ⟨0, hi⟩ = unifOn evenNat 2 from rfl, unifOn_indep_iff]
      refine ⟨inter_subset_right, ?_⟩
      have hinter : J ∩ (unifOn evenNat 2).E ⊆ {0} := by
        rintro x ⟨hxJ, hx0 : x % 2 = 0⟩
        rcases hxJ with rfl | rfl <;> [exact rfl; omega]
      have h1le2 : (1 : ℕ∞) ≤ 2 := by decide
      exact (encard_le_encard hinter).trans ((encard_singleton 0).trans_le h1le2)
    · have hiv1 : iv = 1 := by omega
      rw [show (⟨iv, hi⟩ : Fin 2) = 1 from Fin.ext hiv1,
        show witnessU 1 = (unifOn oddNat 1)✶ from rfl]
      refine (unifOn_dual_one_indep_compl_singleton oddNat_infinite
        (y := 3) (show 3 % 2 = 1 by omega)).subset ?_
      rintro x ⟨hxJ, hx1⟩
      exact ⟨hx1, fun (hx3 : x = 3) ↦ by rcases hxJ with rfl | rfl <;> omega⟩
  exact ⟨M, N, witnessU, witnessU_pairwise_disjoint, J, hME, hMN, hME ▸ infinite_univ,
    hnot_M_fin, hnot_M_cofin, hnot_N_fin, hnot_N_cofin, rfl, hU_unif, hU_inf,
    witness_noBlockUnionIndepBase, ⟨0, Or.inl rfl⟩, hJM, hJN,
    hasIntersectionProperty_disjointSigma_fin witnessU_pairwise_disjoint hMN rfl hU_unif,
    exists_isBase_indep_subset_closure_fin witnessU_pairwise_disjoint hMN rfl hU_unif
      witness_noBlockUnionIndepBase hJM hJN⟩

end Papers.arxiv_2009_07205
