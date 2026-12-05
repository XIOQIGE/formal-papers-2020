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

public import Papers.arxiv_2009_02783.EdgeDomaticBipartite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total Edge-Domatic Number of Uniform Hypergraphs

This module formalizes Section 4 (`main.tex`, lines 373–462) of
Smruti Prava Dash, *Vertex-Domatic, Edge-Domatic and Total Domatic Number of Uniform Hypergraphs*,
`arXiv:2009.02783v1`, under standard Lean axioms:

1. In any finite `r`-uniform hypergraph `H` with `H.order / 2 < r`, no singleton is a total
   edge-dominating set, every subset `C ⊆ E(H)` of size at least `2` is a total edge-dominating
   set by pigeonhole intersection, `E(H)` partitions explicitly into `H.size / 2` total
   edge-dominating classes of size `2` or `3` when `2 ≤ H.size`, and
   `H.totalEdgeDomaticNumber = H.size / 2`.
2. Specializing to a finite complete `r`-uniform hypergraph `H` with `H.order / 2 < r` gives
   `H.totalEdgeDomaticNumber = H.order.choose r / 2`.
3. For a finite complete bipartite `r`-uniform hypergraph `H` with `|X| = |Y| = r`, any two
   distinct intersecting hyperedges cover at least `r + 1` vertices (leaving at most `r - 1`
   vertices uncovered) and therefore form a total edge-dominating set; for `2 ≤ r`, cyclically
   shifting the `H.size / 2` vertex-complement hyperedge orbits `{e_i, V(H) \ e_i}` into pairs
   `{e_i, V(H) \ e_{i+1}}` yields a total edge-domatic partition into `H.size / 2` intersecting
   pairs, establishing `H.totalEdgeDomaticNumber = H.size / 2` for all `r : ℕ`.
4. For a finite complete bipartite `3`-uniform hypergraph `H` with equal even part sizes `k`:
   at `k = 2` the claimed formula `H.size / (k / 2)` does not hold (`H.size = 4`,
   `H.edgeDomaticNumber = 4`, `H.totalEdgeDomaticNumber = 2 ≠ 4`); for all even `k ≥ 4`, each
   star-matching class from Section 3 has size `k / 2 ≥ 2` and a common apex vertex, giving
   `H.totalEdgeDomaticNumber = H.size / (k / 2) = 2 * k * (k - 1)`, and across all even `k ≥ 2`
   one has `H.totalEdgeDomaticNumber = H.size / max 2 (k / 2)`.
5. For a finite complete bipartite `r`-uniform hypergraph `H` with `1 ≤ r`, `|X| = |Y| = r`, and
   common vertex degree `δ`, combining `H.totalEdgeDomaticNumber = H.size / 2` with `H.size = 2 * δ`
   gives `H.totalEdgeDomaticNumber = δ`, with `δ = (2 * r - 1).choose (r - 1) - 1` when `2 ≤ r`.

## Main declarations

* `Papers.arxiv_2009_02783.exists_pair_isTotalEdgeDomaticPartition_of_isUniform_div_two_lt`
* `Papers.arxiv_2009_02783.totalEdgeDomaticNumber_eq_size_div_two_of_isUniform_div_two_lt`
* `Papers.arxiv_2009_02783.totalEdgeDomaticNumber_of_isCompleteUniform_gt`
* `Papers.arxiv_2009_02783.isTotalEdgeDominatingSet_pair_of_inter_eq_rank`
* `Papers.arxiv_2009_02783.exists_pair_isTotalEdgeDomaticPartition_eq_rank`
* `Papers.arxiv_2009_02783.totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank`
* `Papers.arxiv_2009_02783.completeBipartiteUniform_fin_two_three_counterexample`
* `Papers.arxiv_2009_02783.totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even`
* `Papers.arxiv_2009_02783.totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_two_le`
* `Papers.arxiv_2009_02783.totalEdgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform`

## Source correspondence

* `main.tex`, lines 377–390 (Section 4, first result):
  `not_isTotalEdgeDominatingSet_singleton`,
  `two_le_ncard_of_isTotalEdgeDominatingSet`,
  `isTotalEdgeDominatingSet_of_two_le_ncard_of_isUniform_div_two_lt`,
  `exists_pair_isTotalEdgeDomaticPartition_of_isUniform_div_two_lt`,
  `totalEdgeDomaticNumber_eq_size_div_two_of_isUniform_div_two_lt` (generalizing the paper's
  statement by dropping the unused non-isolated-vertex assumption).
* `main.tex`, lines 392–400 (Section 4, second result):
  `totalEdgeDomaticNumber_of_isCompleteUniform_gt`,
  `completeUniform_totalEdgeDomaticNumber_gt`,
  `completeUniform_fin_five_totalEdgeDomatic_witness`.
* `main.tex`, lines 404–419 (Section 4, third result):
  `isTotalEdgeDominatingSet_pair_of_inter_eq_rank`,
  `exists_pair_isTotalEdgeDomaticPartition_eq_rank`,
  `totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank`,
  `completeBipartiteUniform_totalEdgeDomaticNumber_eq_rank`.
* `main.tex`, lines 438–452 (Section 4, fourth result):
  `completeBipartiteUniform_fin_two_three_counterexample`,
  `totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even`,
  `totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_eq`,
  `totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_two_le`,
  `totalEdgeDomaticNumber_completeBipartiteUniform_three_even`,
  `completeBipartiteUniform_fin_six_three_totalEdgeDomatic_witness`.
* `main.tex`, lines 454–462 (Section 4, fifth result):
  `totalEdgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform`,
  `totalEdgeDomaticNumber_eq_choose_sub_one_of_isCompleteBipartiteUniform`,
  `totalEdgeDomaticNumber_completeBipartiteUniform_eq_degree`,
  `completeBipartiteUniform_fin_three_three_totalEdgeDomatic_witness`.

## Formalization Notes

* Section 4, fourth result (`main.tex`, lines 438–452, in
  `arXiv:2009.02783v1`) states that for a complete bipartite `3`-uniform hypergraph `H` with even
  part sizes `|X| = |Y| = k`, `ed_t(H) = |E| / (k / 2)`. At `k = 2`,
  `completeBipartiteUniform (Fin 2) (Fin 2) 3` has even part sizes `|X| = |Y| = 2`, `|E| = 4`, and
  `ed(H) = 4`, whereas `ed_t(H) = 2 ≠ 4 = |E| / (2 / 2)`: when `k = 2`, `k / 2 = 1`, so each
  star-matching class from Section 3 is a singleton `{e}`, which is edge-dominating but cannot be
  total edge-dominating because hyperedge adjacency is irreflexive (`f ≠ e`). For all even `k ≥ 4`,
  `k / 2 ≥ 2` and the formula `ed_t(H) = |E| / (k / 2) = 2 * k * (k - 1)` holds; for all even
  `k ≥ 2`, the exact value is `ed_t(H) = |E| / max 2 (k / 2)`.
-/

public section

namespace Papers.arxiv_2009_02783

open Hypergraph

/-! ### Internal Canonical-Carrier and Partition Helpers -/

private lemma completeUniform_order_eq {V : Type*} [Fintype V] (r : ℕ) :
    (completeUniform V r).order = Fintype.card V := by
  rw [order_def, completeUniform_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card]

private lemma finite_vertexSet_completeUniform (V : Type*) [Finite V] (r : ℕ) :
    V(completeUniform V r).Finite := by
  rw [completeUniform_vertexSet]; exact Set.finite_univ

private lemma finite_vertexSet_completeBipartiteUniform (X Y : Type*) [Finite X] [Finite Y]
    (r : ℕ) : V(completeBipartiteUniform X Y r).Finite := by
  rw [completeBipartiteUniform_vertexSet]; exact Set.finite_univ

private lemma ncard_range_inl (X Y : Type*) [Fintype X] :
    (Set.range (Sum.inl : X → X ⊕ Y)).ncard = Fintype.card X := by
  rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]

private lemma ncard_range_inr (X Y : Type*) [Fintype Y] :
    (Set.range (Sum.inr : Y → X ⊕ Y)).ncard = Fintype.card Y := by
  rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]

private lemma mul_ncard_partition_eq {α : Type*} {S : Set α} (hS : S.Finite)
    {P : Set (Set α)} (hPfin : P.Finite) (hdisj : P.PairwiseDisjoint id) (hun : ⋃₀ P = S)
    {m : ℕ} (hm : 1 ≤ m) (hcard : ∀ C ∈ P, C.Finite ∧ C.ncard = m) :
    m * P.ncard = S.ncard ∧ P.ncard = S.ncard / m := by
  classical
  have hsub : ∀ C ∈ P, C ⊆ S := fun C hC ↦ (Set.subset_sUnion_of_mem hC).trans hun.subset
  let toF : Set α → Finset α := fun C ↦ hS.toFinset.filter (· ∈ C)
  have hcardF : ∀ C ∈ hPfin.toFinset, (toF C).card = m := fun C hC ↦ by
    have hCP : C ∈ P := hPfin.mem_toFinset.mp hC
    rw [← (hcard C hCP).2, Set.ncard_eq_toFinset_card C (hcard C hCP).1]
    congr 1; ext x; simp only [toF, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub C hCP h, h⟩⟩
  have hdisjF : (hPfin.toFinset : Set (Set α)).PairwiseDisjoint toF :=
    fun C₁ h₁ C₂ h₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hdisj (hPfin.mem_toFinset.mp h₁) (hPfin.mem_toFinset.mp h₂) hne)
        (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hbiU : hPfin.toFinset.biUnion toF = hS.toFinset := by
    ext x; simp only [Finset.mem_biUnion, toF, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨_, _, hxS, _⟩ ↦ hxS, fun hxS ↦
      let ⟨C, hCP, hxC⟩ := Set.mem_sUnion.mp (hun.symm ▸ hxS); ⟨C, hCP, hxS, hxC⟩⟩
  have hmul : m * P.ncard = S.ncard := by
    calc m * P.ncard = hPfin.toFinset.card * m := by
          rw [Set.ncard_eq_toFinset_card P hPfin, mul_comm]
      _ = ∑ _ ∈ hPfin.toFinset, m := by simp
      _ = ∑ C ∈ hPfin.toFinset, (toF C).card := Finset.sum_congr rfl fun C hC ↦ (hcardF C hC).symm
      _ = (hPfin.toFinset.biUnion toF).card := (Finset.card_biUnion hdisjF).symm
      _ = S.ncard := by rw [hbiU, Set.ncard_eq_toFinset_card S hS]
  exact ⟨hmul, by rw [← hmul, mul_comm, Nat.mul_div_cancel _ (by omega)]⟩

/-! ### High-Rank `r`-Uniform Hypergraphs (`main.tex:377-390`) -/

/-- No singleton hyperedge class `{e}` can be a total edge-dominating set, since hyperedge
adjacency in a total edge-dominating set requires a distinct adjacent witness `f ≠ e`. -/
theorem not_isTotalEdgeDominatingSet_singleton {V : Type*} (H : Hypergraph V) (e : Set V) :
    ¬ H.IsTotalEdgeDominatingSet {e} := by
  intro hdom
  obtain ⟨hsub, hadj⟩ := (isTotalEdgeDominatingSet_iff H {e}).mp hdom
  obtain ⟨f, hf, hne, _⟩ := hadj e (hsub (Set.mem_singleton e))
  exact hne (Set.mem_singleton_iff.mp hf)

/-- Every nonempty finite total edge-dominating set of a hypergraph contains at least two
hyperedges. -/
theorem two_le_ncard_of_isTotalEdgeDominatingSet {V : Type*} {H : Hypergraph V}
    {C : Set (Set V)} (hCfin : C.Finite) (hne : C.Nonempty)
    (hdom : H.IsTotalEdgeDominatingSet C) :
    2 ≤ C.ncard := by
  have hpos : 1 ≤ C.ncard := (Set.ncard_pos hCfin).mpr hne
  by_contra! hlt
  obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : C.ncard = 1)
  exact not_isTotalEdgeDominatingSet_singleton H e hdom

/-- In a finite `r`-uniform hypergraph with `H.order / 2 < r`, every hyperedge subset `C ⊆ E(H)`
of cardinality at least `2` is a total edge-dominating set, because any two hyperedges share a
vertex by the pigeonhole principle. -/
theorem isTotalEdgeDominatingSet_of_two_le_ncard_of_isUniform_div_two_lt
    {V : Type*} {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite) (hu : H.IsUniform r)
    (hr : H.order / 2 < r) {C : Set (Set V)} (hCsub : C ⊆ E(H)) (hC2 : 2 ≤ C.ncard) :
    H.IsTotalEdgeDominatingSet C := by
  have hCfin : C.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hCsub
  obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := (Set.one_lt_ncard hCfin).mp (by omega)
  rw [isTotalEdgeDominatingSet_iff]
  refine ⟨hCsub, fun e he ↦ ?_⟩
  by_cases h1 : e = e₁
  · subst h1
    obtain ⟨x, hx1, hx2⟩ := hu.inter_nonempty_of_div_two_lt hV hr he (hCsub he₂)
    exact ⟨e₂, he₂, hne12.symm, he, hCsub he₂, x, hx1, hx2⟩
  · obtain ⟨x, hxe, hx1⟩ := hu.inter_nonempty_of_div_two_lt hV hr he (hCsub he₁)
    exact ⟨e₁, he₁, Ne.symm h1, he, hCsub he₁, x, hxe, hx1⟩

/-- In a finite `r`-uniform hypergraph `H` with `H.order / 2 < r` and `2 ≤ H.size`, `E(H)` admits
an explicit total edge-domatic partition into `H.size / 2` classes of cardinality `2` or `3`,
obtained by pairing consecutive hyperedges and allocating the leftover hyperedge (when `H.size` is
odd) to the final pair. -/
theorem exists_pair_isTotalEdgeDomaticPartition_of_isUniform_div_two_lt
    {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : H.order / 2 < r) (hsize : 2 ≤ H.size) :
    ∃ P : Set (Set (Set V)),
      P.Finite ∧
      H.IsTotalEdgeDomaticPartition P ∧
      P.ncard = H.size / 2 ∧
      ∀ C ∈ P, C.Finite ∧ (C.ncard = 2 ∨ C.ncard = 3) := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  let _ : Fintype ↥E(H) := hE.fintype
  let m : ℕ := H.size
  let k : ℕ := m / 2
  have hk1 : 1 ≤ k := by omega
  have hcardE : Fintype.card ↥E(H) = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← H.size_def]
  let ψ : Fin m ≃ ↥E(H) := (Fintype.equivFinOfCardEq hcardE).symm
  let g : Fin m → Set V := fun j ↦ (ψ j : Set V)
  have hginj : Function.Injective g := Subtype.val_injective.comp ψ.injective
  let fib : Fin k → Set (Fin m) := fun i ↦ {j : Fin m | min (j.1 / 2) (k - 1) = i.1}
  let cls : Fin k → Set (Set V) := fun i ↦ g '' fib i
  have hfib_card : ∀ i : Fin k, (fib i).ncard = 2 ∨ (fib i).ncard = 3 := fun i ↦ by
    let j₀ : Fin m := ⟨2 * i.1, by omega⟩
    let j₁ : Fin m := ⟨2 * i.1 + 1, by omega⟩
    have hj01 : j₀ ≠ j₁ := fun hEq ↦ by
      simp only [Fin.ext_iff, j₀, j₁] at hEq; omega
    by_cases hcase : i.1 + 1 < k ∨ m = 2 * k
    · have hEq : fib i = {j₀, j₁} := by
        ext j
        simp only [fib, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
          j₀, j₁]
        omega
      exact Or.inl (by rw [hEq, Set.ncard_pair hj01])
    · have hm_odd : i.1 + 1 = k ∧ m = 2 * k + 1 := by omega
      let j₂ : Fin m := ⟨2 * k, by omega⟩
      have hj12 : j₁ ≠ j₂ := fun hEq ↦ by
        simp only [Fin.ext_iff, j₁, j₂] at hEq; omega
      have hj0_notMem : j₀ ∉ ({j₁, j₂} : Set (Fin m)) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, j₀, j₁, j₂]; omega
      have hEq : fib i = insert j₀ {j₁, j₂} := by
        ext j
        simp only [fib, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
          j₀, j₁, j₂]
        omega
      refine Or.inr ?_
      rw [hEq, Set.ncard_insert_of_notMem hj0_notMem ((Set.finite_singleton j₂).insert j₁),
        Set.ncard_pair hj12]
  have hcls_card : ∀ i : Fin k, (cls i).Finite ∧ ((cls i).ncard = 2 ∨ (cls i).ncard = 3) :=
    fun i ↦ ⟨(Set.toFinite (fib i)).image g,
      Set.ncard_image_of_injective (fib i) hginj ▸ hfib_card i⟩
  have hfib_disj : ∀ {i₁ i₂ : Fin k} {j : Fin m}, j ∈ fib i₁ → j ∈ fib i₂ → i₁ = i₂ :=
    fun hj₁ hj₂ ↦ Fin.ext (hj₁.symm.trans hj₂)
  have hcls_disj : ∀ {i₁ i₂ : Fin k}, i₁ ≠ i₂ → Disjoint (cls i₁) (cls i₂) :=
    fun hne ↦ Set.disjoint_left.mpr fun _ ⟨j₁, hj₁, hEq₁⟩ ⟨j₂, hj₂, hEq₂⟩ ↦
      hne (hfib_disj hj₁ (hginj (hEq₁.trans hEq₂.symm) ▸ hj₂))
  have hcls_ne : ∀ i : Fin k, (cls i).Nonempty := fun i ↦
    (Set.ncard_pos (hcls_card i).1).mp (by rcases (hcls_card i).2 with h2 | h3 <;> omega)
  have hcls_inj : Function.Injective cls := fun i₁ i₂ hEq ↦ by
    by_contra hne
    obtain ⟨e, he⟩ := hcls_ne i₁
    exact Set.disjoint_left.mp (hcls_disj hne) he (hEq ▸ he)
  have hcls_sub : ∀ i : Fin k, cls i ⊆ E(H) := by
    rintro i _ ⟨j, _, rfl⟩; exact (ψ j).2
  have hun : ⋃₀ Set.range cls = E(H) := by
    ext e
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, cls, Set.mem_image]
    refine ⟨fun ⟨i, j, _, hEq⟩ ↦ hEq ▸ (ψ j).2, fun he ↦ ?_⟩
    let j : Fin m := ψ.symm ⟨e, he⟩
    refine ⟨⟨min (j.1 / 2) (k - 1), by omega⟩, j, rfl, ?_⟩
    simp [g, j]
  refine ⟨Set.range cls, Set.finite_range cls, ?_, ?_, ?_⟩
  · rw [isTotalEdgeDomaticPartition_iff]
    refine ⟨?_, ?_, hun, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hcls_ne i
    · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
      exact hcls_disj fun hEq ↦ hne (congrArg cls hEq)
    · rintro _ ⟨i, rfl⟩
      exact isTotalEdgeDominatingSet_of_two_le_ncard_of_isUniform_div_two_lt hV hu hr
        (hcls_sub i) (by rcases (hcls_card i).2 with h2 | h3 <;> omega)
  · rw [Set.ncard_range_of_injective hcls_inj, Nat.card_fin]
  · rintro _ ⟨i, rfl⟩; exact hcls_card i

/-- Every finite `r`-uniform hypergraph `H` satisfying `H.order / 2 < r` has total edge-domatic
number `H.size / 2`. -/
theorem totalEdgeDomaticNumber_eq_size_div_two_of_isUniform_div_two_lt
    {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : H.order / 2 < r) :
    H.totalEdgeDomaticNumber = H.size / 2 := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hup : H.totalEdgeDomaticNumber ≤ H.size / 2 := by
    have h2 := H.two_mul_totalEdgeDomaticNumber_le_size hE
    omega
  apply le_antisymm hup
  by_cases hsize : 2 ≤ H.size
  · obtain ⟨P, _, hP, hPcard, _⟩ :=
      exists_pair_isTotalEdgeDomaticPartition_of_isUniform_div_two_lt hV hu hr hsize
    exact hPcard ▸ hP.ncard_le_totalEdgeDomaticNumber hE
  · have hdiv0 : H.size / 2 = 0 := by omega
    rw [hdiv0]; exact Nat.zero_le _

/-! ### Complete `r`-Uniform Hypergraphs (`main.tex:392-400`) -/

/-- For a complete `r`-uniform hypergraph `H` on a finite vertex set with `H.order / 2 < r`, the
total edge-domatic number equals `H.order.choose r / 2`. -/
theorem totalEdgeDomaticNumber_of_isCompleteUniform_gt
    {V : Type*} {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) (hr : H.order / 2 < r) :
    H.totalEdgeDomaticNumber = H.order.choose r / 2 := by
  rw [totalEdgeDomaticNumber_eq_size_div_two_of_isUniform_div_two_lt hV h.isUniform hr,
    h.size_eq_choose hV]

/-- On a `Fintype` vertex type `V`, `completeUniform V r` has total edge-domatic number
`(Fintype.card V).choose r / 2` whenever `Fintype.card V / 2 < r`. -/
theorem completeUniform_totalEdgeDomaticNumber_gt {V : Type*} [Fintype V] {r : ℕ}
    (hr : Fintype.card V / 2 < r) :
    (completeUniform V r).totalEdgeDomaticNumber = (Fintype.card V).choose r / 2 := by
  have hord := completeUniform_order_eq (V := V) r
  rw [← hord] at hr ⊢
  exact totalEdgeDomaticNumber_of_isCompleteUniform_gt (isCompleteUniform_completeUniform V r)
    (finite_vertexSet_completeUniform V r) hr

/-! ### Complete Bipartite `r`-Uniform Hypergraphs with `|X| = |Y| = r` (`main.tex:404-419`) -/

/-- In a finite complete bipartite `r`-uniform hypergraph `H` with `|X| = |Y| = r`, any two
distinct intersecting hyperedges `e₁, e₂ ∈ E(H)` cover at least `r + 1` vertices, leave at most
`r - 1` vertices of `V(H)` uncovered, and form a total edge-dominating set `{e₁, e₂}`. -/
theorem isTotalEdgeDominatingSet_pair_of_inter_eq_rank
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.ncard = r) (hY : Y.ncard = r) {e₁ e₂ : Set V}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hne : e₁ ≠ e₂) (hinter : (e₁ ∩ e₂).Nonempty) :
    r + 1 ≤ (e₁ ∪ e₂).ncard ∧
      (V(H) \ (e₁ ∪ e₂)).ncard ≤ r - 1 ∧
      H.IsTotalEdgeDominatingSet {e₁, e₂} := by
  obtain ⟨he₁V, he₁fin, he₁card, he₁X, _⟩ := h.mem_edgeSet_iff.mp he₁
  obtain ⟨he₂V, he₂fin, he₂card, _, _⟩ := h.mem_edgeSet_iff.mp he₂
  have hr1 : 1 ≤ r := by
    have hpos : 1 ≤ (e₁ ∩ X).ncard := (Set.ncard_pos (he₁fin.inter_of_left X)).mpr he₁X
    have hle : (e₁ ∩ X).ncard ≤ e₁.ncard := Set.ncard_le_ncard Set.inter_subset_left he₁fin
    omega
  have hun_fin : (e₁ ∪ e₂).Finite := he₁fin.union he₂fin
  have hcov_card : r + 1 ≤ (e₁ ∪ e₂).ncard := by
    by_contra! hle
    have he₁_eq : e₁ = e₁ ∪ e₂ :=
      Set.eq_of_subset_of_ncard_le Set.subset_union_left (by omega) hun_fin
    have he₂_sub : e₂ ⊆ e₁ := he₁_eq ▸ Set.subset_union_right
    exact hne (Set.eq_of_subset_of_ncard_le he₂_sub (by omega) he₁fin).symm
  have hun_sub : e₁ ∪ e₂ ⊆ V(H) := Set.union_subset he₁V he₂V
  have hsdiff_card : (V(H) \ (e₁ ∪ e₂)).ncard ≤ r - 1 := by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hun_sub hV
    rw [← H.order_def, h.order_eq hV, hX, hY] at hadd
    omega
  have hcov : H.IsVertexCover (⋃₀ ({e₁, e₂} : Set (Set V))) := by
    rw [Set.sUnion_insert, Set.sUnion_singleton, isVertexCover_iff]
    intro f hf
    obtain ⟨hfV, _, hfcard, _, _⟩ := h.mem_edgeSet_iff.mp hf
    by_contra! hempty
    have hf_sub : f ⊆ V(H) \ (e₁ ∪ e₂) := fun z hzf ↦
      ⟨hfV hzf, fun hzu ↦ Set.notMem_empty z (hempty ▸ ⟨hzf, hzu⟩)⟩
    have hfle : f.ncard ≤ (V(H) \ (e₁ ∪ e₂)).ncard := Set.ncard_le_ncard hf_sub hV.sdiff
    omega
  have hsub : ({e₁, e₂} : Set (Set V)) ⊆ E(H) := by
    rintro f (rfl | rfl); exacts [he₁, he₂]
  have htot : H.IsTotalEdgeDominatingSet {e₁, e₂} :=
    isTotalEdgeDominatingSet_of_isVertexCover_of_sInter_nonempty hsub
      ((Set.finite_singleton e₂).insert e₁) (by rw [Set.ncard_pair hne]) hcov
      (by rwa [Set.sInter_insert, Set.sInter_singleton])
  exact ⟨hcov_card, hsdiff_card, htot⟩

private lemma sdiff_inter_left_nonempty_of_eq_rank
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hX : X.ncard = r) {e : Set V} (he : e ∈ E(H)) :
    ((V(H) \ e) ∩ X).Nonempty := by
  obtain ⟨_, hefin, hecard, _, heY⟩ := h.mem_edgeSet_iff.mp he
  by_contra! hempty
  have hsubX : X ⊆ e := fun x hx ↦ by
    by_contra hxne; exact Set.notMem_empty x (hempty ▸ ⟨⟨h.union_eq ▸ Or.inl hx, hxne⟩, hx⟩)
  have hXeq : X = e := Set.eq_of_subset_of_ncard_le hsubX (by omega) hefin
  obtain ⟨y, hye, hyY⟩ := heY
  exact Set.disjoint_left.mp h.disjoint (hXeq.symm ▸ hye) hyY

private lemma compl_mem_and_unique_disjoint_of_eq_rank
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.ncard = r) (hY : Y.ncard = r) {e : Set V} (he : e ∈ E(H)) :
    V(H) \ e ∈ E(H) ∧ V(H) \ e ≠ e ∧
      ∀ {f : Set V}, f ∈ E(H) → f ≠ V(H) \ e → (e ∩ f).Nonempty := by
  obtain ⟨heV, _, hecard, heX, _⟩ := h.mem_edgeSet_iff.mp he
  have hc_card : (V(H) \ e).ncard = r := by
    rw [Set.ncard_sdiff' heV hV, ← H.order_def, h.order_eq hV, hX, hY]; omega
  obtain ⟨x, hxe, _⟩ := heX
  refine ⟨h.mem_edgeSet_iff.mpr ⟨Set.sdiff_subset, hV.sdiff, hc_card,
    sdiff_inter_left_nonempty_of_eq_rank h hX he,
    sdiff_inter_left_nonempty_of_eq_rank h.symm hY he⟩,
    fun hEq ↦ (hEq.symm ▸ hxe : x ∈ V(H) \ e).2 hxe, fun {f} hf hfne ↦ ?_⟩
  obtain ⟨hfV, _, hfcard, _, _⟩ := h.mem_edgeSet_iff.mp hf
  by_contra! hempty
  have hf_sub : f ⊆ V(H) \ e := fun z hzf ↦
    ⟨hfV hzf, fun hze ↦ Set.notMem_empty z (hempty ▸ ⟨hze, hzf⟩)⟩
  exact hfne (Set.eq_of_subset_of_ncard_le hf_sub (by omega) hV.sdiff)

private lemma four_le_size_of_isCompleteBipartiteUniform_eq_rank
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr2 : 2 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) :
    4 ≤ H.size := by
  rw [h.size_eq_sum_choose hV, hX, hY]
  have hmem : 1 ∈ Finset.Icc 1 (r - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hle := Finset.single_le_sum (f := fun a ↦ r.choose a * r.choose (r - a))
    (fun _ _ ↦ Nat.zero_le _) hmem
  rw [Nat.choose_one_right, Nat.choose_symm (by omega : 1 ≤ r), Nat.choose_one_right] at hle
  calc 4 = 2 * 2 := by decide
    _ ≤ r * r := Nat.mul_le_mul hr2 hr2
    _ ≤ ∑ a ∈ Finset.Icc 1 (r - 1), r.choose a * r.choose (r - a) := hle

/-- Every finite complete bipartite `r`-uniform hypergraph `H` with `|X| = |Y| = r` and `2 ≤ r`
admits a total edge-domatic partition into `H.size / 2` pairwise-disjoint `2`-element classes of
intersecting hyperedges, constructed by cyclically pairing each complement-orbit representative
`e_i` with `V(H) \ e_{(i + 1) mod m}` across the `m = H.size / 2 ≥ 2` orbits `{e_i, V(H) \ e_i}`. -/
theorem exists_pair_isTotalEdgeDomaticPartition_eq_rank
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr2 : 2 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) :
    ∃ P : Set (Set (Set V)),
      P.Finite ∧
      H.IsTotalEdgeDomaticPartition P ∧
      P.ncard = H.size / 2 ∧
      ∀ C ∈ P, C.Finite ∧ C.ncard = 2 ∧ (⋂₀ C).Nonempty := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hcompl := fun {e : Set V} (he : e ∈ E(H)) ↦
    compl_mem_and_unique_disjoint_of_eq_rank h hV hX hY he
  let pairOf : Set V → Set (Set V) := fun e ↦ {e, V(H) \ e}
  let Q : Set (Set (Set V)) := pairOf '' E(H)
  have hQ_fin : Q.Finite := hE.image pairOf
  have hQ_card : ∀ B ∈ Q, B.Finite ∧ B.ncard = 2 := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨(Set.finite_singleton (V(H) \ e)).insert e, Set.ncard_pair (hcompl he).2.1.symm⟩
  have hpair_symm : ∀ {e f : Set V}, e ∈ E(H) → f ∈ pairOf e → pairOf f = pairOf e := by
    rintro e f he (rfl | rfl)
    · rfl
    · simp [pairOf, Set.sdiff_sdiff_cancel_left (H.subset_vertexSet_of_mem_edgeSet he),
        Set.pair_comm]
  have hQ_disj : Q.PairwiseDisjoint id := by
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    exact Set.disjoint_left.mpr fun f hf₁ hf₂ ↦
      hne ((hpair_symm he₁ hf₁).symm.trans (hpair_symm he₂ hf₂))
  have hQ_un : ⋃₀ Q = E(H) := by
    ext e; simp only [Q, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
    refine ⟨?_, fun he ↦ ⟨e, he, Set.mem_insert _ _⟩⟩
    rintro ⟨e₀, he₀, rfl | rfl⟩; exacts [he₀, (hcompl he₀).1]
  obtain ⟨_, hQ_div⟩ :=
    mul_ncard_partition_eq hE hQ_fin hQ_disj hQ_un (by decide : 1 ≤ 2) hQ_card
  rw [← H.size_def] at hQ_div
  let m : ℕ := H.size / 2
  have hsize4 : 4 ≤ H.size := four_le_size_of_isCompleteBipartiteUniform_eq_rank h hV hr2 hX hY
  have hm2 : 2 ≤ m := by omega
  let _ : Fintype ↥Q := hQ_fin.fintype
  have hcardQ : Fintype.card ↥Q = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hQ_div]
  let ψ : Fin m ≃ ↥Q := (Fintype.equivFinOfCardEq hcardQ).symm
  have hex_rep : ∀ i : Fin m, ∃ e ∈ E(H), pairOf e = (ψ i : Set (Set V)) := fun i ↦ by
    obtain ⟨e, he, hEq⟩ := (ψ i).2; exact ⟨e, he, hEq⟩
  let rep : Fin m → Set V := fun i ↦ Classical.choose (hex_rep i)
  have hrep_mem : ∀ i : Fin m, rep i ∈ E(H) := fun i ↦ (Classical.choose_spec (hex_rep i)).1
  have hrep_orb : ∀ i : Fin m, pairOf (rep i) = (ψ i : Set (Set V)) :=
    fun i ↦ (Classical.choose_spec (hex_rep i)).2
  have horb_eq_of_mem : ∀ {i₁ i₂ : Fin m} {f : Set V},
      f ∈ pairOf (rep i₁) → f ∈ pairOf (rep i₂) → i₁ = i₂ := fun {i₁ i₂ f} hf₁ hf₂ ↦ by
    by_contra hne
    have hneQ : (ψ i₁ : Set (Set V)) ≠ (ψ i₂ : Set (Set V)) :=
      fun hEq ↦ hne (ψ.injective (Subtype.ext hEq))
    rw [hrep_orb i₁] at hf₁; rw [hrep_orb i₂] at hf₂
    exact Set.disjoint_left.mp (hQ_disj (ψ i₁).2 (ψ i₂).2 hneQ) hf₁ hf₂
  let next : Fin m → Fin m := fun i ↦
    if hlt : i.1 + 1 < m then ⟨i.1 + 1, hlt⟩ else ⟨0, by omega⟩
  have hnext_ne : ∀ i : Fin m, next i ≠ i := fun i hEq ↦ by
    dsimp only [next] at hEq
    split_ifs at hEq with hlt <;> simp only [Fin.ext_iff] at hEq <;> omega
  have hnext_inj : Function.Injective next := fun i₁ i₂ hEq ↦ by
    ext
    dsimp only [next] at hEq
    split_ifs at hEq with h₁ h₂ <;> simp only [Fin.ext_iff] at hEq <;> omega
  have hnext_surj : ∀ j : Fin m, ∃ i : Fin m, next i = j := fun j ↦ by
    by_cases hj0 : j.1 = 0
    · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
      dsimp only [next]
      split_ifs
      · omega
      · exact hj0.symm
    · refine ⟨⟨j.1 - 1, by omega⟩, Fin.ext ?_⟩
      dsimp only [next]
      split_ifs with hlt
      · dsimp only; omega
      · exfalso; have := j.isLt; exact hlt (by omega)
  let cls : Fin m → Set (Set V) := fun i ↦ {rep i, V(H) \ rep (next i)}
  have hcls_props : ∀ i : Fin m,
      rep i ≠ V(H) \ rep (next i) ∧
        (rep i ∩ (V(H) \ rep (next i))).Nonempty ∧
        H.IsTotalEdgeDominatingSet (cls i) := fun i ↦ by
    have hnot_same : V(H) \ rep (next i) ∉ pairOf (rep i) := fun hmem ↦
      hnext_ne i (horb_eq_of_mem (Or.inr rfl) hmem)
    have hne_pair : rep i ≠ V(H) \ rep (next i) := fun hEq ↦ hnot_same (Or.inl hEq.symm)
    have hne_compl : V(H) \ rep (next i) ≠ V(H) \ rep i := fun hEq ↦ hnot_same (Or.inr hEq)
    have hinter : (rep i ∩ (V(H) \ rep (next i))).Nonempty :=
      (hcompl (hrep_mem i)).2.2 (hcompl (hrep_mem (next i))).1 hne_compl
    have htot := (isTotalEdgeDominatingSet_pair_of_inter_eq_rank
      h hV hX hY (hrep_mem i) (hcompl (hrep_mem (next i))).1 hne_pair hinter).2.2
    exact ⟨hne_pair, hinter, htot⟩
  have hcls_disj_idx : ∀ {i₁ i₂ : Fin m} {f : Set V}, f ∈ cls i₁ → f ∈ cls i₂ → i₁ = i₂ := by
    rintro i₁ i₂ f (rfl | rfl) (h₂ | h₂)
    · exact horb_eq_of_mem (Or.inl rfl) (Or.inl h₂)
    · have hij : i₁ = next i₂ := horb_eq_of_mem (Or.inl rfl) (h₂ ▸ Or.inr rfl)
      exact False.elim ((hcompl (hrep_mem (next i₂))).2.1 (by rw [← h₂, hij]))
    · have hij : next i₁ = i₂ := horb_eq_of_mem (Or.inr rfl) (h₂ ▸ Or.inl rfl)
      exact False.elim ((hcompl (hrep_mem (next i₁))).2.1 (h₂.trans (congrArg rep hij.symm)))
    · exact hnext_inj (horb_eq_of_mem (Or.inr rfl) (h₂ ▸ Or.inr rfl))
  have hcls_inj : Function.Injective cls := fun i₁ i₂ hEq ↦
    hcls_disj_idx (Or.inl rfl) (hEq ▸ Or.inl rfl)
  have hun : ⋃₀ Set.range cls = E(H) := by
    ext f
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, cls, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨i, rfl | rfl⟩; exacts [hrep_mem i, (hcompl (hrep_mem (next i))).1]
    · obtain ⟨B, hBQ, hfB⟩ := Set.mem_sUnion.mp (hQ_un.symm ▸ hf)
      let j : Fin m := ψ.symm ⟨B, hBQ⟩
      have hfj : f ∈ pairOf (rep j) := by
        rw [hrep_orb j]; simpa [j] using hfB
      rcases hfj with rfl | rfl
      · exact ⟨j, Or.inl rfl⟩
      · obtain ⟨i, hij⟩ := hnext_surj j
        exact ⟨i, Or.inr (by rw [hij])⟩
  refine ⟨Set.range cls, Set.finite_range cls, ?_, ?_, ?_⟩
  · rw [isTotalEdgeDomaticPartition_iff]
    refine ⟨?_, ?_, hun, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨rep i, Or.inl rfl⟩
    · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
      exact Set.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne (congrArg cls (hcls_disj_idx hf₁ hf₂))
    · rintro _ ⟨i, rfl⟩; exact (hcls_props i).2.2
  · rw [Set.ncard_range_of_injective hcls_inj, Nat.card_fin]
  · rintro _ ⟨i, rfl⟩
    refine ⟨(Set.finite_singleton _).insert _, Set.ncard_pair (hcls_props i).1, ?_⟩
    rw [Set.sInter_insert, Set.sInter_singleton]
    exact (hcls_props i).2.1

/-- For every finite complete bipartite `r`-uniform hypergraph `H` with `|X| = |Y| = r`, the
total edge-domatic number equals `H.size / 2`. -/
theorem totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.ncard = r) (hY : Y.ncard = r) :
    H.totalEdgeDomaticNumber = H.size / 2 := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hup : H.totalEdgeDomaticNumber ≤ H.size / 2 := by
    have h2 := H.two_mul_totalEdgeDomaticNumber_le_size hE
    omega
  by_cases hr2 : 2 ≤ r
  · obtain ⟨P, _, hP, hPcard, _⟩ :=
      exists_pair_isTotalEdgeDomaticPartition_eq_rank h hV hr2 hX hY
    exact le_antisymm hup (hPcard ▸ hP.ncard_le_totalEdgeDomaticNumber hE)
  · have hsize0 : H.size = 0 := by
      rw [h.size_eq_sum_choose hV]
      have hIcc : Finset.Icc 1 (r - 1) = ∅ :=
        Finset.Icc_eq_empty_of_lt (by omega : r - 1 < 1)
      rw [hIcc, Finset.sum_empty]
    omega

/-- Specialization of the `|X| = |Y| = r` total edge-domatic formula to the canonical carrier
`completeBipartiteUniform X Y r`. -/
theorem completeBipartiteUniform_totalEdgeDomaticNumber_eq_rank
    {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ}
    (hX : Fintype.card X = r) (hY : Fintype.card Y = r) :
    (completeBipartiteUniform X Y r).totalEdgeDomaticNumber =
      (completeBipartiteUniform X Y r).size / 2 :=
  totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank
    (isCompleteBipartiteUniform_completeBipartiteUniform X Y r)
    (finite_vertexSet_completeBipartiteUniform X Y r)
    (hX ▸ ncard_range_inl X Y) (hY ▸ ncard_range_inr X Y)

/-! ### Complete Bipartite `3`-Uniform Hypergraphs with Equal Even Parts (`main.tex:438-452`) -/

/-- Genuine-carrier counterexample at `k = 2`: `completeBipartiteUniform (Fin 2) (Fin 2) 3` is a
complete bipartite `3`-uniform hypergraph with even part sizes `|X| = |Y| = 2`, `4` hyperedges,
and edge-domatic number `4`, whereas its total edge-domatic number is `2 ≠ 4 = 4 / (2 / 2)`. -/
theorem completeBipartiteUniform_fin_two_three_counterexample :
    (completeBipartiteUniform (Fin 2) (Fin 2) 3).IsCompleteBipartiteUniform
        (Set.range Sum.inl) (Set.range Sum.inr) 3 ∧
      Even 2 ∧
      (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2)).ncard = 2 ∧
      (Set.range (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)).ncard = 2 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 3).size = 4 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 3).edgeDomaticNumber = 4 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 3).totalEdgeDomaticNumber = 2 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 3).totalEdgeDomaticNumber ≠
        (completeBipartiteUniform (Fin 2) (Fin 2) 3).size / (2 / 2) := by
  have hH := isCompleteBipartiteUniform_completeBipartiteUniform (Fin 2) (Fin 2) 3
  have hV := finite_vertexSet_completeBipartiteUniform (Fin 2) (Fin 2) 3
  have hX : (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2)).ncard = 2 :=
    ncard_range_inl (Fin 2) (Fin 2)
  have hY : (Set.range (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)).ncard = 2 :=
    ncard_range_inr (Fin 2) (Fin 2)
  have hsize : (completeBipartiteUniform (Fin 2) (Fin 2) 3).size = 4 := by
    rw [(size_of_isCompleteBipartiteUniform_three_eq hH hV hX hY).2]; decide
  have hed : (completeBipartiteUniform (Fin 2) (Fin 2) 3).edgeDomaticNumber = 4 :=
    (edgeDomaticNumber_completeBipartiteUniform_three_even
      (X := Fin 2) (Y := Fin 2) (k := 2) (by decide) (by decide) (by decide) (by decide)).2
  have hord : (completeBipartiteUniform (Fin 2) (Fin 2) 3).order / 2 < 3 := by
    rw [completeBipartiteUniform_order]; decide
  have hedt : (completeBipartiteUniform (Fin 2) (Fin 2) 3).totalEdgeDomaticNumber = 2 := by
    rw [totalEdgeDomaticNumber_eq_size_div_two_of_isUniform_div_two_lt hV hH.isUniform hord, hsize]
  exact ⟨hH, by decide, hX, hY, hsize, hed, hedt, by rw [hedt, hsize]; decide⟩

/-- For any finite complete bipartite `3`-uniform hypergraph with equal even part sizes `k ≥ 4`,
the total edge-domatic number equals `H.size / (k / 2)`. -/
theorem totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {k : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    (heven : Even k) (hk4 : 4 ≤ k) (hX : X.ncard = k) (hY : Y.ncard = k) :
    H.totalEdgeDomaticNumber = H.size / (k / 2) := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  apply le_antisymm
  · refine (H.totalEdgeDomaticNumber_le_edgeDomaticNumber hE).trans ?_
    exact H.edgeDomaticNumber_le_size_div hE (by omega) fun C hne hdom ↦
      div_two_le_ncard_of_isEdgeDominatingSet_three h hV heven (by omega) hX hY hne hdom
  · obtain ⟨P, _, hP_card, hP_disj, hP_un, hP_div, _, hP_cov, hP_int⟩ :=
      exists_starMatching_partition_isCompleteBipartiteUniform_three h hV heven (by omega) hX hY
    have hpart : H.IsTotalEdgeDomaticPartition P := by
      rw [isTotalEdgeDomaticPartition_iff]
      refine ⟨fun C hC ↦ (Set.ncard_pos (hP_card C hC).1).mp (by rw [(hP_card C hC).2]; omega),
        hP_disj, hP_un, fun C hC ↦ ?_⟩
      exact isTotalEdgeDominatingSet_of_isVertexCover_of_sInter_nonempty
        ((Set.subset_sUnion_of_mem hC).trans hP_un.subset)
        (hP_card C hC).1
        (by rw [(hP_card C hC).2]; omega)
        (hP_cov C hC)
        (hP_int C hC)
    exact hP_div ▸ hpart.ncard_le_totalEdgeDomaticNumber hE

/-- Explicit closed-form evaluation `H.totalEdgeDomaticNumber = 2 * k * (k - 1)` for a finite
complete bipartite `3`-uniform hypergraph with equal even part sizes `k ≥ 4`. -/
theorem totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_eq
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {k : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    (heven : Even k) (hk4 : 4 ≤ k) (hX : X.ncard = k) (hY : Y.ncard = k) :
    H.totalEdgeDomaticNumber = 2 * k * (k - 1) := by
  rw [totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even h hV heven hk4 hX hY,
    ← edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even h hV heven (by omega) hX hY,
    edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_eq h hV heven (by omega) hX hY]

/-- Unified exact total edge-domatic formula across all even part sizes `k ≥ 2`: for any finite
complete bipartite `3`-uniform hypergraph with `|X| = |Y| = k`, `Even k`, and `2 ≤ k`,
`H.totalEdgeDomaticNumber = H.size / max 2 (k / 2)`. -/
theorem totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_two_le
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {k : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    (heven : Even k) (hk2 : 2 ≤ k) (hX : X.ncard = k) (hY : Y.ncard = k) :
    H.totalEdgeDomaticNumber = H.size / max 2 (k / 2) := by
  obtain ⟨m, rfl⟩ := heven
  by_cases hm : m = 1
  · subst hm
    have hmax : max 2 ((1 + 1) / 2) = 2 := by decide
    have hord : H.order / 2 < 3 := by rw [h.order_eq hV, hX, hY]; decide
    rw [hmax, totalEdgeDomaticNumber_eq_size_div_two_of_isUniform_div_two_lt hV h.isUniform hord]
  · have hk4 : 4 ≤ m + m := by omega
    have hmax : max 2 ((m + m) / 2) = (m + m) / 2 := Nat.max_eq_right (by omega)
    rw [hmax]
    exact totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even
      h hV ⟨m, rfl⟩ hk4 hX hY

/-- Specialization of the `3`-uniform equipartite total edge-domatic formula (`Even k`, `4 ≤ k`)
to the canonical carrier `completeBipartiteUniform X Y 3`. -/
theorem totalEdgeDomaticNumber_completeBipartiteUniform_three_even
    {X Y : Type*} [Fintype X] [Fintype Y] {k : ℕ}
    (heven : Even k) (hk4 : 4 ≤ k) (hX : Fintype.card X = k) (hY : Fintype.card Y = k) :
    (completeBipartiteUniform X Y 3).totalEdgeDomaticNumber =
        (completeBipartiteUniform X Y 3).size / (k / 2) ∧
      (completeBipartiteUniform X Y 3).totalEdgeDomaticNumber = 2 * k * (k - 1) := by
  have hH := isCompleteBipartiteUniform_completeBipartiteUniform X Y 3
  have hV := finite_vertexSet_completeBipartiteUniform X Y 3
  have hXcard : (Set.range (Sum.inl : X → X ⊕ Y)).ncard = k := hX ▸ ncard_range_inl X Y
  have hYcard : (Set.range (Sum.inr : Y → X ⊕ Y)).ncard = k := hY ▸ ncard_range_inr X Y
  exact ⟨totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even
      hH hV heven hk4 hXcard hYcard,
    totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_eq
      hH hV heven hk4 hXcard hYcard⟩

/-! ### Regularity Corollary at `|X| = |Y| = r` (`main.tex:454-462`) -/

/-- In a finite complete bipartite `r`-uniform hypergraph with `|X| = |Y| = r ≥ 1` where every
vertex has degree `δ`, the total edge-domatic number equals `δ`. -/
theorem totalEdgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r δ : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr1 : 1 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) (hdeg : ∀ v ∈ V(H), H.degree v = δ) :
    H.totalEdgeDomaticNumber = δ := by
  rw [totalEdgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank h hV hX hY,
    size_eq_two_mul_of_isCompleteBipartiteUniform_degree_eq h hV hr1 hX hY hdeg,
    Nat.mul_div_right δ (by decide : 0 < 2)]

/-- Explicit closed-form total edge-domatic number `(2 * r - 1).choose (r - 1) - 1` of any finite
complete bipartite `r`-uniform hypergraph with `|X| = |Y| = r ≥ 2`. -/
theorem totalEdgeDomaticNumber_eq_choose_sub_one_of_isCompleteBipartiteUniform
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr2 : 2 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) :
    H.totalEdgeDomaticNumber = (2 * r - 1).choose (r - 1) - 1 :=
  totalEdgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform h hV (by omega) hX hY
    fun _ hv ↦ degree_of_isCompleteBipartiteUniform_eq_rank h hV hr2 hX hY hv

/-- Specialization of the degree-equals-total-edge-domatic-number theorem to the canonical carrier
`completeBipartiteUniform X Y r`. -/
theorem totalEdgeDomaticNumber_completeBipartiteUniform_eq_degree
    {X Y : Type*} [Fintype X] [Fintype Y] {r δ : ℕ}
    (hr1 : 1 ≤ r) (hX : Fintype.card X = r) (hY : Fintype.card Y = r)
    (hdeg : ∀ v : X ⊕ Y, (completeBipartiteUniform X Y r).degree v = δ) :
    (completeBipartiteUniform X Y r).totalEdgeDomaticNumber = δ :=
  totalEdgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform
    (isCompleteBipartiteUniform_completeBipartiteUniform X Y r)
    (finite_vertexSet_completeBipartiteUniform X Y r) hr1
    (hX ▸ ncard_range_inl X Y) (hY ▸ ncard_range_inr X Y) fun v _ ↦ hdeg v

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete witnesses on `Fin 5`: `completeUniform (Fin 5) 3` has `10` hyperedges and total
edge-domatic number `5` (even size), while `completeUniform (Fin 5) 4` has `5` hyperedges and
total edge-domatic number `2` (odd size, exercising the `3`-hyperedge leftover class). -/
theorem completeUniform_fin_five_totalEdgeDomatic_witness :
    (completeUniform (Fin 5) 3).size = 10 ∧
      (completeUniform (Fin 5) 3).totalEdgeDomaticNumber = 5 ∧
      (completeUniform (Fin 5) 4).size = 5 ∧
      (completeUniform (Fin 5) 4).totalEdgeDomaticNumber = 2 := by
  have hs3 : (completeUniform (Fin 5) 3).size = 10 := by
    rw [(isCompleteUniform_completeUniform (Fin 5) 3).size_eq_choose
      (finite_vertexSet_completeUniform (Fin 5) 3), completeUniform_order_eq]
    decide
  have ht3 : (completeUniform (Fin 5) 3).totalEdgeDomaticNumber = 5 := by
    rw [completeUniform_totalEdgeDomaticNumber_gt (V := Fin 5) (r := 3) (by decide)]
    decide
  have hs4 : (completeUniform (Fin 5) 4).size = 5 := by
    rw [(isCompleteUniform_completeUniform (Fin 5) 4).size_eq_choose
      (finite_vertexSet_completeUniform (Fin 5) 4), completeUniform_order_eq]
    decide
  have ht4 : (completeUniform (Fin 5) 4).totalEdgeDomaticNumber = 2 := by
    rw [completeUniform_totalEdgeDomaticNumber_gt (V := Fin 5) (r := 4) (by decide)]
    decide
  exact ⟨hs3, ht3, hs4, ht4⟩

/-- Concrete witness at `k = 6`: the complete bipartite `3`-uniform hypergraph on `Fin 6` and
`Fin 6` has `180` hyperedges and total edge-domatic number `60`. -/
theorem completeBipartiteUniform_fin_six_three_totalEdgeDomatic_witness :
    (completeBipartiteUniform (Fin 6) (Fin 6) 3).size = 180 ∧
      (completeBipartiteUniform (Fin 6) (Fin 6) 3).totalEdgeDomaticNumber = 60 := by
  have hsize : (completeBipartiteUniform (Fin 6) (Fin 6) 3).size = 180 := by
    rw [completeBipartiteUniform_size (X := Fin 6) (Y := Fin 6) (r := 3) (by decide)]; decide
  exact ⟨hsize, (totalEdgeDomaticNumber_completeBipartiteUniform_three_even
    (X := Fin 6) (Y := Fin 6) (k := 6) (by decide) (by decide) (by decide) (by decide)).2⟩

/-- Concrete witnesses for `|X| = |Y| = r`: in `completeBipartiteUniform (Fin 3) (Fin 3) 3` every
vertex has degree `9` and the total edge-domatic number is `9`, while
`completeBipartiteUniform (Fin 2) (Fin 2) 2` has `4` hyperedges and total edge-domatic number `2`.
-/
theorem completeBipartiteUniform_fin_three_three_totalEdgeDomatic_witness :
    (∀ v : Fin 3 ⊕ Fin 3, (completeBipartiteUniform (Fin 3) (Fin 3) 3).degree v = 9) ∧
      (completeBipartiteUniform (Fin 3) (Fin 3) 3).totalEdgeDomaticNumber = 9 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 2).size = 4 ∧
      (completeBipartiteUniform (Fin 2) (Fin 2) 2).totalEdgeDomaticNumber = 2 := by
  have hdeg : ∀ v : Fin 3 ⊕ Fin 3, (completeBipartiteUniform (Fin 3) (Fin 3) 3).degree v = 9 :=
    fun v ↦ by
      have hd := degree_of_isCompleteBipartiteUniform_eq_rank
        (isCompleteBipartiteUniform_completeBipartiteUniform (Fin 3) (Fin 3) 3)
        (finite_vertexSet_completeBipartiteUniform (Fin 3) (Fin 3) 3) (by decide)
        (ncard_range_inl (Fin 3) (Fin 3)) (ncard_range_inr (Fin 3) (Fin 3))
        (by simp : v ∈ V(completeBipartiteUniform (Fin 3) (Fin 3) 3))
      norm_num at hd; exact hd
  have hsize2 : (completeBipartiteUniform (Fin 2) (Fin 2) 2).size = 4 := by
    rw [completeBipartiteUniform_size (X := Fin 2) (Y := Fin 2) (r := 2) (by decide)]; decide
  have hedt2 : (completeBipartiteUniform (Fin 2) (Fin 2) 2).totalEdgeDomaticNumber = 2 := by
    rw [completeBipartiteUniform_totalEdgeDomaticNumber_eq_rank
      (X := Fin 2) (Y := Fin 2) (r := 2) (by decide) (by decide), hsize2]
  exact ⟨hdeg, totalEdgeDomaticNumber_completeBipartiteUniform_eq_degree
    (by decide) (by decide) (by decide) hdeg, hsize2, hedt2⟩

end Papers.arxiv_2009_02783

end
