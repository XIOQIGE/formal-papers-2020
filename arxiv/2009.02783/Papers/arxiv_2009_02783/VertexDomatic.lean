module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smruti Prava Dash, "Vertex-Domatic,
   Edge-Domatic and Total Domatic Number of Uniform Hypergraphs", arXiv:2009.02783 (v1),
   https://arxiv.org/abs/2009.02783v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CompleteBipartite
public import PaperLib.Combinatorics.Hypergraph.Domatic

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Vertex Domatic and Total Domatic Numbers of Uniform Hypergraphs

Formalization of Section 2 of Smruti Prava Dash, *Vertex-Domatic, Edge-Domatic and Total Domatic
Number of Uniform Hypergraphs*, `arXiv:2009.02783v1`
(`main.tex`, lines 162–203).

We formalize the paper's vertex-partition arguments step-by-step on canonical `Hypergraph`
carriers (`IsCompleteUniform`, `completeUniform`, `IsCompleteBipartiteUniform`,
`completeBipartiteUniform`, `domaticNumber`, `totalDomaticNumber`, and `order`). All proofs hold
under standard Lean axioms.

## Main declarations

- **Singleton and pair/triple partition arguments**: `isDominatingSet_singleton_of_pairwise_adj`,
  `isDomaticPartition_singletons_of_pairwise_adj`,
  `isTotalDominatingSet_of_two_le_ncard_of_pairwise_adj`, `not_isTotalDominatingSet_singleton`,
  `two_le_ncard_of_isTotalDominatingSet`, `exists_pair_isTotalDomaticPartition_of_pairwise_adj`.
- **Complete `r`-uniform hypergraphs**: `domaticNumber_of_isCompleteUniform`,
  `totalDomaticNumber_of_isCompleteUniform`, `domatic_and_totalDomatic_of_isCompleteUniform`,
  `domaticNumber_completeUniform`, `totalDomaticNumber_completeUniform`,
  `domatic_and_totalDomatic_completeUniform`, `domatic_and_totalDomatic_isCompleteUniform_iff`.
- **Complete bipartite `r`-uniform hypergraphs**: `adj_same_left_of_isCompleteBipartiteUniform`,
  `adj_same_right_of_isCompleteBipartiteUniform`, `domaticNumber_of_isCompleteBipartiteUniform`,
  `totalDomaticNumber_of_isCompleteBipartiteUniform`,
  `domatic_and_totalDomatic_of_isCompleteBipartiteUniform`,
  `domaticNumber_completeBipartiteUniform`, `totalDomaticNumber_completeBipartiteUniform`,
  `domatic_and_totalDomatic_completeBipartiteUniform`,
  `domaticNumber_lt_order_of_isCompleteBipartiteUniform_two`,
  `domatic_and_totalDomatic_isCompleteBipartiteUniform_iff`.
- **Non-vacuity and sharpness witnesses**: `completeUniform_fin_five_three_witness`,
  `completeBipartiteUniform_fin_two_fin_three_witness`,
  `completeBipartiteUniform_fin_two_two_domatic_sharpness_witness`.

## Source correspondence

- `main.tex` lines 170–187 (Theorem 2.1): singleton domatic partition, pair/triple total domatic
  partition with odd-order leftover vertex, and `IsCompleteUniform` evaluations.
- `main.tex` lines 189–203 (Theorem 2.2): same-side and cross-side adjacency in complete
  bipartite `r`-uniform hypergraphs (`3 ≤ r ≤ n`) and `IsCompleteBipartiteUniform` evaluations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2009_02783

open Hypergraph

section PairwiseAdjacencyPartitions

variable {V : Type*}

/-- If distinct vertices in `V(H)` are pairwise adjacent, every singleton `{v}` (`v ∈ V(H)`) is a
dominating set of `H`. -/
theorem isDominatingSet_singleton_of_pairwise_adj {H : Hypergraph V}
    (hadj : ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → H.Adj x y) {v : V} (hv : v ∈ V(H)) :
    H.IsDominatingSet {v} :=
  (isDominatingSet_iff _ _).mpr ⟨Set.singleton_subset_iff.mpr hv,
    fun x hx ↦ ⟨v, Set.mem_singleton v, hadj x hx.1 v hv hx.2⟩⟩

/-- If distinct vertices in `V(H)` are pairwise adjacent, the singleton family
`(fun v ↦ ({v} : Set V)) '' V(H)` is a domatic partition of `H` of cardinality `H.order`. -/
theorem isDomaticPartition_singletons_of_pairwise_adj {H : Hypergraph V}
    (hadj : ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → H.Adj x y) :
    H.IsDomaticPartition ((fun v ↦ ({v} : Set V)) '' V(H)) ∧
      ((fun v ↦ ({v} : Set V)) '' V(H)).ncard = H.order := by
  refine ⟨(isDomaticPartition_iff _ _).mpr ⟨?_, ?_, ?_, ?_⟩,
    by rw [Set.ncard_image_of_injective _ Set.singleton_injective, order_def]⟩
  · rintro _ ⟨v, _, rfl⟩; exact Set.singleton_nonempty v
  · rintro _ ⟨u, _, rfl⟩ _ ⟨w, _, rfl⟩ hne
    exact Set.disjoint_singleton.mpr fun huw ↦ hne (congrArg _ huw)
  · ext x; simp
  · rintro _ ⟨v, hv, rfl⟩; exact isDominatingSet_singleton_of_pairwise_adj hadj hv

/-- If distinct vertices in `V(H)` are pairwise adjacent, every subset `D ⊆ V(H)` with
`2 ≤ D.ncard` is a total dominating set of `H`. -/
theorem isTotalDominatingSet_of_two_le_ncard_of_pairwise_adj {H : Hypergraph V}
    (hadj : ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → H.Adj x y) {D : Set V}
    (hDV : D ⊆ V(H)) (hcard : 2 ≤ D.ncard) :
    H.IsTotalDominatingSet D := by
  rw [isTotalDominatingSet_iff]
  refine ⟨hDV, fun x hx ↦ ?_⟩
  obtain ⟨y, hyD, hyx⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < D.ncard) x
  exact ⟨y, hyD, mem_neighborSet_iff.mpr ⟨hyx, hadj x hx y (hDV hyD) hyx.symm⟩⟩

/-- No singleton `{v}` is a total dominating set of any hypergraph `H`. -/
theorem not_isTotalDominatingSet_singleton (H : Hypergraph V) (v : V) :
    ¬ H.IsTotalDominatingSet {v} := by
  rw [isTotalDominatingSet_iff]
  rintro ⟨hvV, htot⟩
  obtain ⟨y, hy, hyN⟩ := htot v (hvV (Set.mem_singleton v))
  exact H.notMem_neighborSet_self v (Set.mem_singleton_iff.mp hy ▸ hyN)

/-- Every nonempty finite total dominating set of a hypergraph has cardinality at least `2`. -/
theorem two_le_ncard_of_isTotalDominatingSet {H : Hypergraph V} {D : Set V}
    (hDfin : D.Finite) (hDne : D.Nonempty) (hD : H.IsTotalDominatingSet D) :
    2 ≤ D.ncard := by
  have hpos : 1 ≤ D.ncard := (Set.ncard_pos hDfin).mpr hDne
  by_contra hlt
  obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp (by omega : D.ncard = 1)
  exact not_isTotalDominatingSet_singleton H v hD

private noncomputable def vertexToFinsetEquivFin {H : Hypergraph V} (hV : V(H).Finite) :
    Fin H.order ≃ hV.toFinset :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, ← Set.ncard_coe_finset, hV.coe_toFinset, order_def])).symm

private noncomputable def vertexEnum {H : Hypergraph V} (hV : V(H).Finite) (i : Fin H.order) : V :=
  (vertexToFinsetEquivFin hV i : V)

private lemma vertexEnum_injective {H : Hypergraph V} (hV : V(H).Finite) :
    Function.Injective (vertexEnum hV) :=
  Subtype.val_injective.comp (vertexToFinsetEquivFin hV).injective

private lemma vertexEnum_mem {H : Hypergraph V} (hV : V(H).Finite) (i : Fin H.order) :
    vertexEnum hV i ∈ V(H) :=
  hV.mem_toFinset.mp (vertexToFinsetEquivFin hV i).2

private def pairBucket (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin (n / 2) :=
  ⟨min (i.val / 2) (n / 2 - 1), by omega⟩

private noncomputable def pairTriplePart {H : Hypergraph V} (hV : V(H).Finite)
    (hn : 2 ≤ H.order) (j : Fin (H.order / 2)) : Set V :=
  vertexEnum hV '' {i : Fin H.order | pairBucket H.order hn i = j}

private lemma two_mul_mem_pairBucket_fiber {n : ℕ} (hn : 2 ≤ n) (j : Fin (n / 2)) :
    (⟨2 * j.val, by have := j.isLt; omega⟩ : Fin n) ∈ {i : Fin n | pairBucket n hn i = j} := by
  simp only [Set.mem_ofPred_eq, pairBucket, Fin.ext_iff]; have := j.isLt; omega

private lemma pairBucket_fiber_eq_pair_or_triple {n : ℕ} (hn : 2 ≤ n) (j : Fin (n / 2)) :
    {i : Fin n | pairBucket n hn i = j} =
        ({⟨2 * j.val, by have := j.isLt; omega⟩,
          ⟨2 * j.val + 1, by have := j.isLt; omega⟩} : Set (Fin n)) ∨
      (n % 2 = 1 ∧ j.val = n / 2 - 1 ∧
        {i : Fin n | pairBucket n hn i = j} =
          ({⟨2 * j.val, by have := j.isLt; omega⟩,
            ⟨2 * j.val + 1, by have := j.isLt; omega⟩,
            ⟨n - 1, by omega⟩} : Set (Fin n))) := by
  have hj := j.isLt
  by_cases hlast : n % 2 = 1 ∧ j.val = n / 2 - 1
  · refine Or.inr ⟨hlast.1, hlast.2, Set.ext fun i ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
      pairBucket]
    have := i.isLt; omega
  · refine Or.inl (Set.ext fun i ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
      pairBucket]
    have := i.isLt; omega

private lemma pairTriplePart_finite_and_ncard {H : Hypergraph V} (hV : V(H).Finite)
    (hn : 2 ≤ H.order) (j : Fin (H.order / 2)) :
    (pairTriplePart hV hn j).Finite ∧
      ((pairTriplePart hV hn j).ncard = 2 ∨ (pairTriplePart hV hn j).ncard = 3) := by
  refine ⟨(Set.toFinite _).image _, ?_⟩
  rw [pairTriplePart, Set.ncard_image_of_injective _ (vertexEnum_injective hV)]
  have hj := j.isLt
  rcases pairBucket_fiber_eq_pair_or_triple hn j with hpair | ⟨hodd, hjlast, htriple⟩
  · refine Or.inl (hpair ▸ Set.ncard_pair fun hEq ↦ ?_)
    have hv := congrArg Fin.val hEq; dsimp only at hv; omega
  · refine Or.inr ?_
    rw [htriple, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro hEq; have hv := congrArg Fin.val hEq; dsimp only at hv; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega

private lemma pairTriplePart_injective {H : Hypergraph V} (hV : V(H).Finite)
    (hn : 2 ≤ H.order) : Function.Injective (pairTriplePart hV hn) := by
  intro j₁ j₂ hEq
  let i₁ : Fin H.order := ⟨2 * j₁.val, by have := j₁.isLt; omega⟩
  obtain ⟨i₂, hi₂, hvEq⟩ : vertexEnum hV i₁ ∈ pairTriplePart hV hn j₂ :=
    hEq ▸ ⟨i₁, two_mul_mem_pairBucket_fiber hn j₁, rfl⟩
  have hi₁₂ : i₁ = i₂ := vertexEnum_injective hV hvEq.symm
  rw [← hi₁₂] at hi₂
  exact (two_mul_mem_pairBucket_fiber hn j₁).symm.trans hi₂

/-- Explicit pair/triple total domatic partition: if `V(H)` is finite with `2 ≤ H.order` and
distinct vertices of `V(H)` are pairwise adjacent, `V(H)` partitions into `H.order / 2` disjoint
total dominating sets of size `2` (with the leftover vertex for odd `H.order` assigned to the last
pair to form a triple). -/
theorem exists_pair_isTotalDomaticPartition_of_pairwise_adj {H : Hypergraph V}
    (hV : V(H).Finite) (hn : 2 ≤ H.order)
    (hadj : ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → H.Adj x y) :
    ∃ P : Set (Set V), P.Finite ∧ H.IsTotalDomaticPartition P ∧ P.ncard = H.order / 2 ∧
      ∀ A ∈ P, A.Finite ∧ (A.ncard = 2 ∨ A.ncard = 3) := by
  let P : Set (Set V) := Set.range (pairTriplePart hV hn)
  have hcardA : ∀ A ∈ P, A.Finite ∧ (A.ncard = 2 ∨ A.ncard = 3) := by
    rintro _ ⟨j, rfl⟩; exact pairTriplePart_finite_and_ncard hV hn j
  refine ⟨P, Set.finite_range _, (isTotalDomaticPartition_iff _ _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_,
    hcardA⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨vertexEnum hV ⟨2 * j.val, by have := j.isLt; omega⟩,
      ⟨2 * j.val, by have := j.isLt; omega⟩, two_mul_mem_pairBucket_fiber hn j, rfl⟩
  · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
    refine Set.disjoint_left.mpr fun x ⟨i₁, hi₁, h₁⟩ ⟨i₂, hi₂, h₂⟩ ↦ hne ?_
    have hi₁₂ : i₁ = i₂ := vertexEnum_injective hV (h₁.trans h₂.symm)
    exact congrArg _ (hi₁.symm.trans (hi₁₂ ▸ hi₂))
  · ext x
    simp only [Set.mem_sUnion, P, Set.mem_range, exists_exists_eq_and]
    refine ⟨fun ⟨_, i, _, hx⟩ ↦ hx ▸ vertexEnum_mem hV i, fun hx ↦ ?_⟩
    let i := (vertexToFinsetEquivFin hV).symm ⟨x, hV.mem_toFinset.mpr hx⟩
    exact ⟨pairBucket H.order hn i, i, rfl, by simp [vertexEnum, i]⟩
  · rintro A hA
    have hsub : A ⊆ V(H) := by
      obtain ⟨j, rfl⟩ := hA; rintro _ ⟨i, _, rfl⟩; exact vertexEnum_mem hV i
    have h2 : 2 ≤ A.ncard := by rcases (hcardA A hA).2 with h | h <;> omega
    exact isTotalDominatingSet_of_two_le_ncard_of_pairwise_adj hadj hsub h2
  · rw [show P = pairTriplePart hV hn '' Set.univ from Set.image_univ.symm,
      Set.ncard_image_of_injective _ (pairTriplePart_injective hV hn),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma domaticNumber_le_ncard_closedNeighborhood {H : Hypergraph V} (hV : V(H).Finite)
    {v : V} (hv : v ∈ V(H)) :
    H.domaticNumber ≤ (insert v (H.neighborSet v)).ncard := by
  classical
  obtain ⟨P, _, hP, hPcard⟩ := H.exists_isDomaticPartition_ncard_eq_domaticNumber hV
  obtain ⟨_, hPdisj, _, hPdom⟩ := (isDomaticPartition_iff H P).mp hP
  have hex : ∀ B ∈ P, ∃ y ∈ B, y ∈ insert v (H.neighborSet v) := fun B hBP ↦ by
    by_cases hvB : v ∈ B
    · exact ⟨v, hvB, Set.mem_insert v _⟩
    · obtain ⟨y, hyB, hadj⟩ := ((isDominatingSet_iff H B).mp (hPdom B hBP)).2 v ⟨hv, hvB⟩
      exact ⟨y, hyB, Set.mem_insert_of_mem v
        (mem_neighborSet_iff.mpr ⟨fun hEq ↦ hvB (hEq ▸ hyB), hadj⟩)⟩
  let f : Set V → V := fun B ↦ if hBP : B ∈ P then Classical.choose (hex B hBP) else v
  have hmaps : Set.MapsTo f P (insert v (H.neighborSet v)) := fun B hBP ↦ by
    simp only [f, hBP, ↓reduceDIte]; exact (Classical.choose_spec (hex B hBP)).2
  have hinj : Set.InjOn f P := fun B₁ hB₁ B₂ hB₂ hfEq ↦ by
    by_contra hne
    have hx₁ : f B₁ ∈ B₁ := by
      simp only [f, hB₁, ↓reduceDIte]; exact (Classical.choose_spec (hex B₁ hB₁)).1
    have hx₂ : f B₂ ∈ B₂ := by
      simp only [f, hB₂, ↓reduceDIte]; exact (Classical.choose_spec (hex B₂ hB₂)).1
    exact Set.disjoint_left.mp (hPdisj hB₁ hB₂ hne) hx₁ (hfEq ▸ hx₂)
  have hNfin : (insert v (H.neighborSet v)).Finite :=
    (hV.subset (H.neighborSet_subset_vertexSet v)).insert v
  exact hPcard ▸ Set.ncard_le_ncard_of_injOn f hmaps hinj hNfin

private lemma domaticNumber_lt_order_of_not_adj {H : Hypergraph V} (hV : V(H).Finite)
    {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) (hne : u ≠ v) (hnadj : ¬ H.Adj u v) :
    H.domaticNumber < H.order := by
  have hsub : insert v (H.neighborSet v) ⊆ V(H) \ {u} := by
    refine Set.insert_subset ⟨hv, hne.symm⟩ fun y hy ↦ ⟨H.neighborSet_subset_vertexSet v hy, ?_⟩
    rintro rfl; exact hnadj (mem_neighborSet_iff.mp hy).2.symm
  have hle : H.domaticNumber ≤ (V(H) \ {u}).ncard :=
    (domaticNumber_le_ncard_closedNeighborhood hV hv).trans (Set.ncard_le_ncard hsub hV.sdiff)
  rw [Set.ncard_sdiff_singleton_of_mem hu, ← order_def] at hle
  have hpos : 1 ≤ H.order := by rw [order_def]; exact (Set.ncard_pos hV).mpr ⟨u, hu⟩
  omega

end PairwiseAdjacencyPartitions

section CompleteUniform

variable {V : Type*}

/-- For a finite complete `r`-uniform hypergraph `H` with `2 ≤ r ≤ H.order`,
`H.domaticNumber = H.order`. -/
theorem domaticNumber_of_isCompleteUniform {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) (hr2 : 2 ≤ r) (hrn : r ≤ H.order) :
    H.domaticNumber = H.order := by
  obtain ⟨hP, hcard⟩ := isDomaticPartition_singletons_of_pairwise_adj
    fun _ hx _ hy hne ↦ h.adj_of_ne hV hr2 hrn hx hy hne
  exact le_antisymm (H.domaticNumber_le_order hV) (hcard ▸ hP.ncard_le_domaticNumber hV)

/-- For a finite complete `r`-uniform hypergraph `H` with `2 ≤ r ≤ H.order`,
`H.totalDomaticNumber = H.order / 2`. -/
theorem totalDomaticNumber_of_isCompleteUniform {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) (hr2 : 2 ≤ r) (hrn : r ≤ H.order) :
    H.totalDomaticNumber = H.order / 2 := by
  obtain ⟨P, _, hP, hcard, _⟩ := exists_pair_isTotalDomaticPartition_of_pairwise_adj hV (by omega)
    fun _ hx _ hy hne ↦ h.adj_of_ne hV hr2 hrn hx hy hne
  have hle := H.two_mul_totalDomaticNumber_le_order hV
  have hge := hcard ▸ hP.ncard_le_totalDomaticNumber hV
  omega

/-- Combined vertex domatic and total vertex domatic numbers of a finite complete `r`-uniform
hypergraph with `2 ≤ r ≤ H.order`. -/
theorem domatic_and_totalDomatic_of_isCompleteUniform {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) (hr2 : 2 ≤ r) (hrn : r ≤ H.order) :
    H.domaticNumber = H.order ∧ H.totalDomaticNumber = H.order / 2 :=
  ⟨domaticNumber_of_isCompleteUniform h hV hr2 hrn,
    totalDomaticNumber_of_isCompleteUniform h hV hr2 hrn⟩

private lemma completeUniform_order_eq [Fintype V] (r : ℕ) :
    (completeUniform V r).order = Fintype.card V := by
  rw [order_def, completeUniform_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- On a finite vertex type `V` with `2 ≤ r ≤ Fintype.card V`, the vertex domatic number of
`completeUniform V r` is `Fintype.card V`. -/
theorem domaticNumber_completeUniform [Fintype V] {r : ℕ}
    (hr2 : 2 ≤ r) (hrn : r ≤ Fintype.card V) :
    (completeUniform V r).domaticNumber = Fintype.card V := by
  have hord := completeUniform_order_eq (V := V) r
  exact hord ▸ domaticNumber_of_isCompleteUniform (isCompleteUniform_completeUniform V r)
    (Set.toFinite _) hr2 (hord ▸ hrn)

/-- On a finite vertex type `V` with `2 ≤ r ≤ Fintype.card V`, the total vertex domatic number of
`completeUniform V r` is `Fintype.card V / 2`. -/
theorem totalDomaticNumber_completeUniform [Fintype V] {r : ℕ}
    (hr2 : 2 ≤ r) (hrn : r ≤ Fintype.card V) :
    (completeUniform V r).totalDomaticNumber = Fintype.card V / 2 := by
  have hord := completeUniform_order_eq (V := V) r
  exact hord ▸ totalDomaticNumber_of_isCompleteUniform (isCompleteUniform_completeUniform V r)
    (Set.toFinite _) hr2 (hord ▸ hrn)

/-- Combined vertex domatic and total vertex domatic numbers of `completeUniform V r`. -/
theorem domatic_and_totalDomatic_completeUniform [Fintype V] {r : ℕ}
    (hr2 : 2 ≤ r) (hrn : r ≤ Fintype.card V) :
    (completeUniform V r).domaticNumber = Fintype.card V ∧
      (completeUniform V r).totalDomaticNumber = Fintype.card V / 2 :=
  ⟨domaticNumber_completeUniform hr2 hrn, totalDomaticNumber_completeUniform hr2 hrn⟩

/-- Exact characterization of when a finite complete `r`-uniform hypergraph satisfies
`H.domaticNumber = H.order ∧ H.totalDomaticNumber = H.order / 2`. -/
theorem domatic_and_totalDomatic_isCompleteUniform_iff {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) :
    (H.domaticNumber = H.order ∧ H.totalDomaticNumber = H.order / 2) ↔
      H.order ≤ 1 ∨ (2 ≤ r ∧ r ≤ H.order) := by
  refine ⟨fun ⟨hdom, _⟩ ↦ ?_, ?_⟩
  · by_cases hn : H.order ≤ 1
    · exact Or.inl hn
    · refine Or.inr ?_
      have h1lt : 1 < V(H).ncard := by rw [← order_def]; omega
      obtain ⟨u, hu⟩ := (Set.ncard_pos hV).mp (by omega)
      obtain ⟨v, hv, hvu⟩ := Set.exists_ne_of_one_lt_ncard h1lt u
      by_contra hbad
      have hnadj : ¬ H.Adj u v := by
        rintro ⟨e, he, hue, hve⟩
        rw [h.mem_edgeSet_iff] at he
        have hr2 : 2 ≤ r := by
          rw [← he.2.2, ← Set.ncard_pair hvu.symm]
          exact Set.ncard_le_ncard (Set.pair_subset hue hve) he.2.1
        have hrn : r ≤ H.order := by rw [order_def, ← he.2.2]; exact Set.ncard_le_ncard he.1 hV
        exact hbad ⟨hr2, hrn⟩
      exact (domaticNumber_lt_order_of_not_adj hV hu hv hvu.symm hnadj).ne hdom
  · rintro (hn | ⟨hr2, hrn⟩)
    · have hadj : ∀ x ∈ V(H), ∀ y ∈ V(H), x ≠ y → H.Adj x y := fun x hx y hy hxy ↦ by
        have h2 : 2 ≤ H.order := by
          rw [order_def, ← Set.ncard_pair hxy]
          exact Set.ncard_le_ncard (Set.pair_subset hx hy) hV
        omega
      obtain ⟨hP, hcard⟩ := isDomaticPartition_singletons_of_pairwise_adj hadj
      have htot_le := H.two_mul_totalDomaticNumber_le_order hV
      exact ⟨le_antisymm (H.domaticNumber_le_order hV) (hcard ▸ hP.ncard_le_domaticNumber hV),
        by omega⟩
    · exact domatic_and_totalDomatic_of_isCompleteUniform h hV hr2 hrn

end CompleteUniform

section CompleteBipartiteUniform

variable {V X Y : Type*}

/-- In a finite complete bipartite `r`-uniform hypergraph with `B.Nonempty` and `3 ≤ r ≤ H.order`,
any two distinct vertices in the left part `A` are adjacent. -/
theorem adj_same_left_of_isCompleteBipartiteUniform {H : Hypergraph V} {A B : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform A B r) (hV : V(H).Finite) (hB : B.Nonempty)
    (hr3 : 3 ≤ r) (hrn : r ≤ H.order) {x₁ x₂ : V} (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A)
    (hne : x₁ ≠ x₂) : H.Adj x₁ x₂ :=
  h.adj_of_three_le hV ⟨x₁, hx₁⟩ hB hr3 hrn
    (h.union_eq ▸ Or.inl hx₁) (h.union_eq ▸ Or.inl hx₂) hne

/-- In a finite complete bipartite `r`-uniform hypergraph with `A.Nonempty` and `3 ≤ r ≤ H.order`,
any two distinct vertices in the right part `B` are adjacent. -/
theorem adj_same_right_of_isCompleteBipartiteUniform {H : Hypergraph V} {A B : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform A B r) (hV : V(H).Finite) (hA : A.Nonempty)
    (hr3 : 3 ≤ r) (hrn : r ≤ H.order) {y₁ y₂ : V} (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B)
    (hne : y₁ ≠ y₂) : H.Adj y₁ y₂ :=
  adj_same_left_of_isCompleteBipartiteUniform h.symm hV hA hr3 hrn hy₁ hy₂ hne

private lemma pairwise_adj_of_isCompleteBipartiteUniform {H : Hypergraph V} {A B : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform A B r) (hV : V(H).Finite)
    (hA : A.Nonempty) (hB : B.Nonempty) (hr3 : 3 ≤ r) (hrn : r ≤ H.order) :
    ∀ u ∈ V(H), ∀ v ∈ V(H), u ≠ v → H.Adj u v := by
  intro u hu v hv hne
  rcases (h.union_eq.symm ▸ hu : u ∈ A ∪ B) with huA | huB <;>
    rcases (h.union_eq.symm ▸ hv : v ∈ A ∪ B) with hvA | hvB
  · exact adj_same_left_of_isCompleteBipartiteUniform h hV hB hr3 hrn huA hvA hne
  · exact h.adj_of_mem_left_right hV (by omega) hrn huA hvB
  · exact (h.adj_of_mem_left_right hV (by omega) hrn hvA huB).symm
  · exact adj_same_right_of_isCompleteBipartiteUniform h hV hA hr3 hrn huB hvB hne

/-- For a finite complete bipartite `r`-uniform hypergraph `H` with nonempty parts `X, Y` and
`3 ≤ r ≤ H.order`, `H.domaticNumber = H.order`. -/
theorem domaticNumber_of_isCompleteBipartiteUniform {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hr3 : 3 ≤ r) (hrn : r ≤ H.order) :
    H.domaticNumber = H.order := by
  obtain ⟨hP, hcard⟩ := isDomaticPartition_singletons_of_pairwise_adj
    (pairwise_adj_of_isCompleteBipartiteUniform h hV hX hY hr3 hrn)
  exact le_antisymm (H.domaticNumber_le_order hV) (hcard ▸ hP.ncard_le_domaticNumber hV)

/-- For a finite complete bipartite `r`-uniform hypergraph `H` with nonempty parts `X, Y` and
`3 ≤ r ≤ H.order`, `H.totalDomaticNumber = H.order / 2`. -/
theorem totalDomaticNumber_of_isCompleteBipartiteUniform {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hr3 : 3 ≤ r) (hrn : r ≤ H.order) :
    H.totalDomaticNumber = H.order / 2 := by
  obtain ⟨P, _, hP, hcard, _⟩ := exists_pair_isTotalDomaticPartition_of_pairwise_adj hV (by omega)
    (pairwise_adj_of_isCompleteBipartiteUniform h hV hX hY hr3 hrn)
  have hle := H.two_mul_totalDomaticNumber_le_order hV
  have hge := hcard ▸ hP.ncard_le_totalDomaticNumber hV
  omega

/-- Combined vertex domatic and total vertex domatic numbers of a finite complete bipartite
`r`-uniform hypergraph with nonempty parts and `3 ≤ r ≤ H.order`. -/
theorem domatic_and_totalDomatic_of_isCompleteBipartiteUniform {H : Hypergraph V} {X Y : Set V}
    {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hr3 : 3 ≤ r) (hrn : r ≤ H.order) :
    H.domaticNumber = H.order ∧ H.totalDomaticNumber = H.order / 2 :=
  ⟨domaticNumber_of_isCompleteBipartiteUniform h hV hX hY hr3 hrn,
    totalDomaticNumber_of_isCompleteBipartiteUniform h hV hX hY hr3 hrn⟩

/-- On nonempty finite types `X, Y` with `3 ≤ r ≤ Fintype.card X + Fintype.card Y`, the vertex
domatic number of `completeBipartiteUniform X Y r` is `Fintype.card X + Fintype.card Y`. -/
theorem domaticNumber_completeBipartiteUniform [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {r : ℕ} (hr3 : 3 ≤ r) (hrn : r ≤ Fintype.card X + Fintype.card Y) :
    (completeBipartiteUniform X Y r).domaticNumber = Fintype.card X + Fintype.card Y := by
  have hord := completeBipartiteUniform_order (X := X) (Y := Y) r
  exact hord ▸ domaticNumber_of_isCompleteBipartiteUniform
    (isCompleteBipartiteUniform_completeBipartiteUniform X Y r) (Set.toFinite _)
    (Set.range_nonempty Sum.inl) (Set.range_nonempty Sum.inr) hr3 (hord ▸ hrn)

/-- On nonempty finite types `X, Y` with `3 ≤ r ≤ Fintype.card X + Fintype.card Y`, the total
vertex domatic number of `completeBipartiteUniform X Y r` is
`(Fintype.card X + Fintype.card Y) / 2`. -/
theorem totalDomaticNumber_completeBipartiteUniform [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {r : ℕ} (hr3 : 3 ≤ r)
    (hrn : r ≤ Fintype.card X + Fintype.card Y) :
    (completeBipartiteUniform X Y r).totalDomaticNumber =
      (Fintype.card X + Fintype.card Y) / 2 := by
  have hord := completeBipartiteUniform_order (X := X) (Y := Y) r
  exact hord ▸ totalDomaticNumber_of_isCompleteBipartiteUniform
    (isCompleteBipartiteUniform_completeBipartiteUniform X Y r) (Set.toFinite _)
    (Set.range_nonempty Sum.inl) (Set.range_nonempty Sum.inr) hr3 (hord ▸ hrn)

/-- Combined vertex domatic and total vertex domatic numbers of `completeBipartiteUniform X Y r`.
-/
theorem domatic_and_totalDomatic_completeBipartiteUniform [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {r : ℕ} (hr3 : 3 ≤ r)
    (hrn : r ≤ Fintype.card X + Fintype.card Y) :
    (completeBipartiteUniform X Y r).domaticNumber = Fintype.card X + Fintype.card Y ∧
      (completeBipartiteUniform X Y r).totalDomaticNumber =
        (Fintype.card X + Fintype.card Y) / 2 :=
  ⟨domaticNumber_completeBipartiteUniform hr3 hrn,
    totalDomaticNumber_completeBipartiteUniform hr3 hrn⟩

/-- Universal sharpness of rank `3 ≤ r` on complete bipartite hypergraphs: for every finite
complete bipartite `2`-uniform hypergraph with nonempty parts and order `H.order ≥ 3`,
`H.domaticNumber < H.order`. -/
theorem domaticNumber_lt_order_of_isCompleteBipartiteUniform_two {H : Hypergraph V}
    {A B : Set V} (h : H.IsCompleteBipartiteUniform A B 2) (hV : V(H).Finite)
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 3 ≤ H.order) :
    H.domaticNumber < H.order := by
  have hord := h.order_eq hV
  rcases (by omega : 2 ≤ A.ncard ∨ 2 ≤ B.ncard) with h2A | h2B
  · obtain ⟨u, huA⟩ := hA
    obtain ⟨v, hvA, hvu⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < A.ncard) u
    exact domaticNumber_lt_order_of_not_adj hV (h.union_eq ▸ Or.inl huA)
      (h.union_eq ▸ Or.inl hvA) hvu.symm (h.not_adj_of_rank_two_left huA hvA hvu.symm)
  · obtain ⟨u, huB⟩ := hB
    obtain ⟨v, hvB, hvu⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < B.ncard) u
    exact domaticNumber_lt_order_of_not_adj hV (h.union_eq ▸ Or.inr huB)
      (h.union_eq ▸ Or.inr hvB) hvu.symm (h.symm.not_adj_of_rank_two_left huB hvB hvu.symm)

/-- Exact rank characterization for complete bipartite uniform hypergraphs of order `H.order ≥ 3`
with nonempty parts: `H.domaticNumber = H.order ∧ H.totalDomaticNumber = H.order / 2` holds if
and only if `3 ≤ r ∧ r ≤ H.order`. -/
theorem domatic_and_totalDomatic_isCompleteBipartiteUniform_iff {H : Hypergraph V}
    {A B : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform A B r) (hV : V(H).Finite)
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 3 ≤ H.order) :
    (H.domaticNumber = H.order ∧ H.totalDomaticNumber = H.order / 2) ↔
      3 ≤ r ∧ r ≤ H.order := by
  refine ⟨fun ⟨hdom, _⟩ ↦ ?_, fun ⟨hr3, hrn⟩ ↦
    domatic_and_totalDomatic_of_isCompleteBipartiteUniform h hV hA hB hr3 hrn⟩
  by_cases hr2 : r = 2
  · subst hr2
    exact ((domaticNumber_lt_order_of_isCompleteBipartiteUniform_two h hV hA hB hn).ne hdom).elim
  · obtain ⟨x, hxA⟩ := hA
    obtain ⟨y, hyB⟩ := hB
    have hxy : x ≠ y := fun hEq ↦ Set.disjoint_left.mp h.disjoint hxA (hEq ▸ hyB)
    by_contra hbad
    have hnadj : ¬ H.Adj x y := by
      rintro ⟨e, he, _, _⟩
      rw [h.mem_edgeSet_iff] at he
      obtain ⟨u, hue, huA⟩ := he.2.2.2.1
      obtain ⟨v, hve, hvB⟩ := he.2.2.2.2
      have huv : u ≠ v := fun hEq ↦ Set.disjoint_left.mp h.disjoint huA (hEq ▸ hvB)
      have hge2 : 2 ≤ r := by
        rw [← he.2.2.1, ← Set.ncard_pair huv]
        exact Set.ncard_le_ncard (Set.pair_subset hue hve) he.2.1
      have hrn : r ≤ H.order := by rw [order_def, ← he.2.2.1]; exact Set.ncard_le_ncard he.1 hV
      exact hbad ⟨by omega, hrn⟩
    exact (domaticNumber_lt_order_of_not_adj hV (h.union_eq ▸ Or.inl hxA)
      (h.union_eq ▸ Or.inr hyB) hxy hnadj).ne hdom

end CompleteBipartiteUniform

section Witnesses

/-- Intended-domain witness on `completeUniform (Fin 5) 3`: odd order `5`, size `10`, domatic
number `5`, and total domatic number `2` (exercising the odd-order leftover-vertex branch). -/
theorem completeUniform_fin_five_three_witness :
    (completeUniform (Fin 5) 3).order = 5 ∧
      (completeUniform (Fin 5) 3).size = 10 ∧
      (completeUniform (Fin 5) 3).domaticNumber = 5 ∧
      (completeUniform (Fin 5) 3).totalDomaticNumber = 2 := by
  have hcu := isCompleteUniform_completeUniform (Fin 5) 3
  have hord : (completeUniform (Fin 5) 3).order = 5 := by
    rw [completeUniform_order_eq, Fintype.card_fin]
  exact ⟨hord, by rw [hcu.size_eq_choose (Set.toFinite _), hord]; decide,
    by rw [domaticNumber_completeUniform (by decide) (by decide), Fintype.card_fin],
    by rw [totalDomaticNumber_completeUniform (by decide) (by decide), Fintype.card_fin]⟩

/-- Intended-domain witness on `completeBipartiteUniform (Fin 2) (Fin 3) 3`: order `5`, size `9`,
domatic number `5`, and total domatic number `2`. -/
theorem completeBipartiteUniform_fin_two_fin_three_witness :
    (completeBipartiteUniform (Fin 2) (Fin 3) 3).order = 5 ∧
      (completeBipartiteUniform (Fin 2) (Fin 3) 3).size = 9 ∧
      (completeBipartiteUniform (Fin 2) (Fin 3) 3).domaticNumber = 5 ∧
      (completeBipartiteUniform (Fin 2) (Fin 3) 3).totalDomaticNumber = 2 := by
  refine ⟨by rw [completeBipartiteUniform_order, Fintype.card_fin, Fintype.card_fin],
    by rw [completeBipartiteUniform_size (by decide), Fintype.card_fin, Fintype.card_fin]; decide,
    by rw [domaticNumber_completeBipartiteUniform (by decide) (by decide),
        Fintype.card_fin, Fintype.card_fin],
    by rw [totalDomaticNumber_completeBipartiteUniform (by decide) (by decide),
        Fintype.card_fin, Fintype.card_fin]⟩

private def bipFin2EquivFin4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun | Sum.inl 0 => 0 | Sum.inr 0 => 1 | Sum.inl 1 => 2 | Sum.inr 1 => 3
  invFun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  left_inv u := by rcases u with i | i <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma completeBipartiteUniform_fin_two_two_primalGraph :
    (completeBipartiteUniform (Fin 2) (Fin 2) 2).primalGraph =
      completeBipartiteGraph (Fin 2) (Fin 2) := by
  have hcb := isCompleteBipartiteUniform_completeBipartiteUniform (Fin 2) (Fin 2) 2
  have hord : (completeBipartiteUniform (Fin 2) (Fin 2) 2).order = 4 := by
    rw [completeBipartiteUniform_order, Fintype.card_fin]
  ext u v
  rw [primalGraph_adj, completeBipartiteGraph_adj]
  rcases u with x | y <;> rcases v with x' | y'
  · simp only [ne_eq, Sum.inl.injEq, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
      and_false, and_true, or_self, iff_false, not_and]
    exact fun hne ↦ hcb.not_adj_of_rank_two_left ⟨x, rfl⟩ ⟨x', rfl⟩ (Sum.inl_injective.ne hne)
  · simp [hcb.adj_of_mem_left_right (Set.toFinite _) le_rfl (by omega) ⟨x, rfl⟩ ⟨y', rfl⟩]
  · simp [(hcb.adj_of_mem_left_right (Set.toFinite _) le_rfl (by omega) ⟨x', rfl⟩ ⟨y, rfl⟩).symm]
  · simp only [ne_eq, Sum.inr.injEq, Sum.isLeft_inr, Bool.false_eq_true, Sum.isRight_inr,
      and_true, and_false, or_self, iff_false, not_and]
    exact fun hne ↦
      hcb.symm.not_adj_of_rank_two_left ⟨y, rfl⟩ ⟨y', rfl⟩ (Sum.inr_injective.ne hne)

private def completeBipartiteFinTwoIsoCycleFour :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g SimpleGraph.cycleGraph 4 where
  toEquiv := bipFin2EquivFin4
  map_rel_iff' := by
    intro a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, completeBipartiteGraph_adj,
        SimpleGraph.cycleGraph_adj, bipFin2EquivFin4] <;> decide

/-- Sharpness witness for `3 ≤ r` on `completeBipartiteUniform (Fin 2) (Fin 2) 2`: order is `4`
and total domatic number is `2`, while the vertex domatic number drops to `2 < 4`. -/
theorem completeBipartiteUniform_fin_two_two_domatic_sharpness_witness :
    (completeBipartiteUniform (Fin 2) (Fin 2) 2).order = 4 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 2).domaticNumber = 2 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 2).totalDomaticNumber = 2 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 2).domaticNumber <
        (completeBipartiteUniform (Fin 2) (Fin 2) 2).order := by
  have hord : (completeBipartiteUniform (Fin 2) (Fin 2) 2).order = 4 := by
    rw [completeBipartiteUniform_order, Fintype.card_fin]
  have hdom : (completeBipartiteUniform (Fin 2) (Fin 2) 2).domaticNumber = 2 := by
    rw [domaticNumber_eq_primalGraph _ (completeBipartiteUniform_vertexSet _ _ _),
      completeBipartiteUniform_fin_two_two_primalGraph,
      completeBipartiteFinTwoIsoCycleFour.domaticNumber_eq,
      SimpleGraph.domaticNumber_cycleGraph_four]
  have htot : (completeBipartiteUniform (Fin 2) (Fin 2) 2).totalDomaticNumber = 2 := by
    rw [totalDomaticNumber_eq_primalGraph _ (completeBipartiteUniform_vertexSet _ _ _),
      completeBipartiteUniform_fin_two_two_primalGraph,
      completeBipartiteFinTwoIsoCycleFour.totalDomaticNumber_eq,
      SimpleGraph.totalDomaticNumber_cycleGraph_four]
  exact ⟨hord, hdom, htot, by omega⟩

end Witnesses

end Papers.arxiv_2009_02783
