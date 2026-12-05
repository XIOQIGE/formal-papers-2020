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

public import PaperLib.Combinatorics.Hypergraph.Baranyai
public import PaperLib.Combinatorics.Hypergraph.CompleteBipartite
public import PaperLib.Combinatorics.Hypergraph.Domatic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Edge-Domatic Number of Uniform, Complete Uniform, and Complete Bipartite Uniform Hypergraphs

This module formalizes the first part of Section 3 (`main.tex`,
lines 205–305) of Smruti Prava Dash, *Vertex-Domatic, Edge-Domatic and Total Domatic Number of
Uniform Hypergraphs* (`arXiv:2009.02783v1`), covering Lemma 3.1, Theorem 3.2, and Theorem 3.3.

## Main declarations

* `Papers.arxiv_2009_02783.edgeDomaticNumber_eq_size_of_isUniform_div_two_lt`: in any finite
  `r`-uniform hypergraph `H` with `H.order / 2 < r`, every singleton `{e}` (`e ∈ E(H)`) is an
  edge-dominating set and `H.edgeDomaticNumber = H.size`.
* `Papers.arxiv_2009_02783.edgeDomaticNumber_of_isCompleteUniform_gt`,
  `Papers.arxiv_2009_02783.edgeDomaticNumber_of_isCompleteUniform_dvd`, and
  `Papers.arxiv_2009_02783.edgeDomaticNumber_of_isCompleteUniform`: exact edge-domatic number
  of complete `r`-uniform hypergraphs in both the intersecting regime `H.order / 2 < r` and the
  Baranyai 1-factorization regime `1 ≤ r ≤ H.order` with `r ∣ H.order`.
* `Papers.arxiv_2009_02783.edgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank`: exact
  evaluation `H.edgeDomaticNumber = H.size / 2` for complete bipartite `r`-uniform hypergraphs
  with `|X| = |Y| = r` via vertex-complement hyperedge pairs `{e, V(H) \ e}`.
* `Papers.arxiv_2009_02783.edgeDomaticNumber_ge_of_isCompleteBipartiteUniform_mul_rank`:
  balanced bipartite Baranyai lower bound `H.size / (2 * k) ≤ H.edgeDomaticNumber` when
  `|X| = |Y| = k * r` (`1 ≤ k`).
* `Papers.arxiv_2009_02783.completeBipartiteUniform_fin_three_six_edgeDomaticNumber` and
  `Papers.arxiv_2009_02783.completeBipartiteUniform_fin_three_six_counterexample`: exact
  evaluation `ed(H) = 27` (`|E| = 63`) on `completeBipartiteUniform (Fin 3) (Fin 6) 3`, refuting
  Case 3 of Theorem 3.3 at `r = 3, k₁ = 1, k₂ = 2`.
* `Papers.arxiv_2009_02783.size_le_min_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform` and
  `Papers.arxiv_2009_02783.edgeDomaticNumber_of_isCompleteBipartiteUniform_two`: general cyclic
  orbit lower bound `|E| ≤ min(|X|, |Y|) * ed(H)` for arbitrary nonempty finite parts, and the
  sharp `r = 2` evaluation `ed(H) = |E| / min(|X|, |Y|) = max(|X|, |Y|)`.

## Source correspondence

* Lemma 3.1 (`main.tex:208–217`): `isEdgeDominatingSet_singleton_of_isUniform_div_two_lt`,
  `isEdgeDomaticPartition_singletons_of_isUniform_div_two_lt`, and
  `edgeDomaticNumber_eq_size_of_isUniform_div_two_lt` (generalizing the paper's statement by
  requiring no non-isolation assumption on vertices).
* Theorem 3.2 (`main.tex:220–252`): `edgeDomaticNumber_of_isCompleteUniform_gt`,
  `ncard_le_of_isEdgeDominatingSet_isCompleteUniform`,
  `edgeDomaticNumber_of_isCompleteUniform_dvd` (extending `r ≤ ⌊n / 2⌋` to all `1 ≤ r ≤ n` with
  `r ∣ n`), and `edgeDomaticNumber_of_isCompleteUniform`.
* Theorem 3.3, Cases 1–2 (`main.tex:255–289`):
  `edgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank` and
  `edgeDomaticNumber_ge_of_isCompleteBipartiteUniform_mul_rank`.

## Formalization Notes

* Theorem 3.3, Case 3 (`main.tex:260, 292–304`) asserts `ed(H) ≥ |E| / (2 * (min(|X|, |Y|) / r))`
  whenever `|X| = k₁ r`, `|Y| = k₂ r`, and `k₁ ≠ k₂`. At `r = 3`, `|X| = 3` (`k₁ = 1`), and
  `|Y| = 6` (`k₂ = 2`), `completeBipartiteUniform (Fin 3) (Fin 6) 3` has `|E| = 63` hyperedges
  (`18` of profile `(2, 1)` and `45` of profile `(1, 2)`), whereas `ed(H) = 27 < 31 = ⌊63 / 2⌋`
  (and `(27 : ℚ) < 63 / 2`), because `(1, 2)`-hyperedges outnumber `(2, 1)`-hyperedges by `45` to
  `18` so at most `18` edge-dominating classes can have size `2`. At `r = 2`, the Case 3 bound
  holds with equality (`ed(H) = |E| / min(|X|, |Y|) = max(|X|, |Y|)`), and for arbitrary `r` and
  nonempty finite `X, Y`, cyclic shifts on the smaller part yield the sharp general lower bound
  `|E| ≤ min(|X|, |Y|) * ed(H)` (`ed(H) ≥ ⌊|E| / (min(k₁, k₂) * r)⌋`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2009_02783

open Hypergraph Function

/-! ### High-Rank Uniform Hypergraphs -/

/-- In a finite `r`-uniform hypergraph with `H.order / 2 < r`, every singleton `{e}` (`e ∈ E(H)`)
is an edge-dominating set because any two hyperedges share a vertex by the pigeonhole principle. -/
theorem isEdgeDominatingSet_singleton_of_isUniform_div_two_lt {V : Type*} {H : Hypergraph V}
    {r : ℕ} (hV : V(H).Finite) (hu : H.IsUniform r) (hr : H.order / 2 < r) {e : Set V}
    (he : e ∈ E(H)) :
    H.IsEdgeDominatingSet {e} := by
  rw [isEdgeDominatingSet_iff]
  refine ⟨Set.singleton_subset_iff.mpr he, fun f hf ↦ ?_⟩
  obtain ⟨x, hxf, hxe⟩ := hu.inter_nonempty_of_div_two_lt hV hr hf.1 he
  exact ⟨e, rfl, hf.1, he, x, hxf, hxe⟩

/-- In a finite `r`-uniform hypergraph with `H.order / 2 < r`, the family of singleton hyperedge
classes `{{e} | e ∈ E(H)}` forms an edge-domatic partition of `H`. -/
theorem isEdgeDomaticPartition_singletons_of_isUniform_div_two_lt {V : Type*} {H : Hypergraph V}
    {r : ℕ} (hV : V(H).Finite) (hu : H.IsUniform r) (hr : H.order / 2 < r) :
    H.IsEdgeDomaticPartition ((fun e ↦ ({e} : Set (Set V))) '' E(H)) := by
  rw [isEdgeDomaticPartition_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro C ⟨e, _, rfl⟩
    exact Set.singleton_nonempty e
  · rintro C₁ ⟨e₁, _, rfl⟩ C₂ ⟨e₂, _, rfl⟩ hne
    exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg Set.singleton h)
  · ext e
    simp
  · rintro C ⟨e, he, rfl⟩
    exact isEdgeDominatingSet_singleton_of_isUniform_div_two_lt hV hu hr he

/-- Every finite `r`-uniform hypergraph `H` satisfying `H.order / 2 < r` has edge-domatic number
equal to its number of hyperedges `H.size`. -/
theorem edgeDomaticNumber_eq_size_of_isUniform_div_two_lt {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hr : H.order / 2 < r) :
    H.edgeDomaticNumber = H.size := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hP := isEdgeDomaticPartition_singletons_of_isUniform_div_two_lt hV hu hr
  have hle : H.size ≤ H.edgeDomaticNumber := by
    have hcard : ((fun e ↦ ({e} : Set (Set V))) '' E(H)).ncard = H.size := by
      rw [Set.ncard_image_of_injective E(H) Set.singleton_injective, size_def]
    exact hcard ▸ hP.ncard_le_edgeDomaticNumber hE
  exact le_antisymm (H.edgeDomaticNumber_le_size hE) hle

/-! ### Shared Partition and Cardinality Helpers -/

/-- Converts an indexed pairwise-disjoint partition of `E(G)` into nonempty parts whose unions
contain a fixed vertex cover `T` into a lower bound `M ≤ G.edgeDomaticNumber`. -/
private lemma le_edgeDomaticNumber_of_fin_partition {W : Type*} {G : Hypergraph W}
    (hE : E(G).Finite) {T : Set W} (hT : G.IsVertexCover T) {M : ℕ}
    (P : Fin M → Finset (Set W))
    (hne : ∀ j, (P j).Nonempty)
    (hsU : ∀ j, T ⊆ ⋃₀ (P j : Set (Set W)))
    (hdisj : Pairwise (Disjoint on P))
    (hiU : (⋃ j : Fin M, (P j : Set (Set W))) = E(G)) :
    M ≤ G.edgeDomaticNumber := by
  have hneS : ∀ j, (P j : Set (Set W)).Nonempty := fun j ↦ Finset.coe_nonempty.mpr (hne j)
  have hinj : Injective (fun j : Fin M ↦ (P j : Set (Set W))) := fun i j hij ↦ by
    dsimp only at hij
    by_contra hne_ij
    have hd : Disjoint (P i : Set (Set W)) (P j : Set (Set W)) :=
      Finset.disjoint_coe.mpr (hdisj hne_ij)
    obtain ⟨e, he⟩ := hneS i
    have hej : e ∈ (P j : Set (Set W)) := by rw [← hij]; exact he
    exact Set.disjoint_left.mp hd he hej
  let Q : Set (Set (Set W)) := Set.range (fun j : Fin M ↦ (P j : Set (Set W)))
  have hQ : G.IsEdgeDomaticPartition Q := by
    rw [isEdgeDomaticPartition_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro C ⟨j, rfl⟩
      exact hneS j
    · rintro C₁ ⟨i, rfl⟩ C₂ ⟨j, rfl⟩ hneC
      exact Finset.disjoint_coe.mpr (hdisj fun hij ↦ hneC (hij ▸ rfl))
    · rw [Set.sUnion_range, hiU]
    · rintro C ⟨j, rfl⟩
      have hsub : (P j : Set (Set W)) ⊆ E(G) :=
        hiU ▸ Set.subset_iUnion (fun i : Fin M ↦ (P i : Set (Set W))) j
      exact isEdgeDominatingSet_of_isVertexCover_sUnion hsub (hT.mono (hsU j))
  have hQcard : Q.ncard = M := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  exact hQcard ▸ hQ.ncard_le_edgeDomaticNumber hE

/-- If `P` is an edge-domatic partition of a finite-edge hypergraph `G` and every part `C ∈ P` has
cardinality at most `k`, then `G.size ≤ k * G.edgeDomaticNumber`. -/
private lemma size_le_mul_edgeDomaticNumber_of_isEdgeDomaticPartition {W : Type*}
    {G : Hypergraph W} (hE : E(G).Finite) {P : Set (Set (Set W))}
    (hP : G.IsEdgeDomaticPartition P) {k : ℕ} (hle : ∀ C ∈ P, C.ncard ≤ k) :
    G.size ≤ k * G.edgeDomaticNumber := by
  classical
  have hPfin : P.Finite := hP.finite hE
  obtain ⟨_, hdisj, hun, _⟩ := (isEdgeDomaticPartition_iff G P).mp hP
  have hsub : ∀ C ∈ P, C ⊆ E(G) := fun C hC ↦ (Set.subset_sUnion_of_mem hC).trans hun.subset
  let toF : Set (Set W) → Finset (Set W) := fun C ↦ hE.toFinset.filter (· ∈ C)
  have hcardF : ∀ C ∈ hPfin.toFinset, (toF C).card = C.ncard := fun C hC ↦ by
    have hCP : C ∈ P := hPfin.mem_toFinset.mp hC
    rw [Set.ncard_eq_toFinset_card C (hE.subset (hsub C hCP))]
    congr 1; ext e; simp only [toF, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub C hCP h, h⟩⟩
  have hdisjF : (hPfin.toFinset : Set (Set (Set W))).PairwiseDisjoint toF :=
    fun C₁ h₁ C₂ h₂ hneC ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ Set.disjoint_left.mp
      (hdisj (hPfin.mem_toFinset.mp h₁) (hPfin.mem_toFinset.mp h₂) hneC)
      (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
  have hbiU : hPfin.toFinset.biUnion toF = hE.toFinset := by
    ext e; simp only [Finset.mem_biUnion, toF, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨_, _, heE, _⟩ ↦ heE, fun heE ↦ ?_⟩
    obtain ⟨C, hCP, heC⟩ := Set.mem_sUnion.mp (hun.symm ▸ heE)
    exact ⟨C, hCP, heE, heC⟩
  calc G.size = (hPfin.toFinset.biUnion toF).card := by
        rw [hbiU, size_def, Set.ncard_eq_toFinset_card E(G) hE]
    _ = ∑ C ∈ hPfin.toFinset, (toF C).card := Finset.card_biUnion hdisjF
    _ = ∑ C ∈ hPfin.toFinset, C.ncard := Finset.sum_congr rfl hcardF
    _ ≤ ∑ _ ∈ hPfin.toFinset, k :=
        Finset.sum_le_sum fun C hC ↦ hle C (hPfin.mem_toFinset.mp hC)
    _ = k * P.ncard := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card P hPfin]
    _ ≤ k * G.edgeDomaticNumber := Nat.mul_le_mul_left k (hP.ncard_le_edgeDomaticNumber hE)

/-- Bounds `(⋃₀ C).ncard` when every set in a finite family `C` has cardinality at most `r`. -/
private lemma ncard_sUnion_le_mul {V : Type*} {C : Set (Set V)} (hCfin : C.Finite) {r : ℕ}
    (hr : ∀ e ∈ C, e.Finite ∧ e.ncard ≤ r) :
    (⋃₀ C).ncard ≤ r * C.ncard := by
  have henc := Hypergraph.encard_sUnion_le_mul_encard hr
  have hsfin : (⋃₀ C).Finite := hCfin.sUnion fun e he ↦ (hr e he).1
  rw [← hsfin.cast_ncard_eq, ← hCfin.cast_ncard_eq, ← Nat.cast_mul, Nat.cast_le] at henc
  exact henc

/-- Hypergraph isomorphism preserves `size`. -/
private lemma iso_size_eq {V W : Type*} {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.size = H.size := by
  rw [size_def, size_def, ← Nat.card_coe_set_eq E(G), ← Nat.card_coe_set_eq E(H)]
  exact Nat.card_congr φ.edgeEquiv

private lemma sUnion_inter_eq {α : Type*} (C : Set (Set α)) (S : Set α) :
    (⋃₀ C) ∩ S = ⋃₀ ((· ∩ S) '' C) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_image]
  exact ⟨fun ⟨⟨t, ht, hzt⟩, hzS⟩ ↦ ⟨t ∩ S, ⟨t, ht, rfl⟩, hzt, hzS⟩,
    fun ⟨_, ⟨t, ht, rfl⟩, hzt, hzS⟩ ↦ ⟨⟨t, ht, hzt⟩, hzS⟩⟩

private lemma ncard_sdiff_add_ncard_inter {α : Type*} (A B : Set α) (hA : A.Finite) :
    (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
  have heq : A \ (A ∩ B) = A \ B := by
    ext x
    exact ⟨fun ⟨hxA, h⟩ ↦ ⟨hxA, fun hxB ↦ h ⟨hxA, hxB⟩⟩,
      fun ⟨hxA, hxB⟩ ↦ ⟨hxA, fun h ↦ hxB h.2⟩⟩
  rw [← heq]
  exact Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_left hA

private lemma min_mul_max (a b : ℕ) : min a b * max a b = a * b := by
  rcases le_total a b with h | h <;> simp [h, mul_comm]

private lemma finite_vertexSet_completeBipartiteUniform (X Y : Type*) [Finite X] [Finite Y]
    (r : ℕ) : V(completeBipartiteUniform X Y r).Finite := by
  rw [completeBipartiteUniform_vertexSet]
  exact Set.finite_univ

/-! ### Complete Uniform Hypergraphs -/

/-- For a complete `r`-uniform hypergraph `H` on a finite vertex set with `H.order / 2 < r`, the
edge-domatic number equals `H.order.choose r`. -/
theorem edgeDomaticNumber_of_isCompleteUniform_gt {V : Type*} {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) (hr : H.order / 2 < r) :
    H.edgeDomaticNumber = H.order.choose r := by
  rw [edgeDomaticNumber_eq_size_of_isUniform_div_two_lt hV h.isUniform hr, h.size_eq_choose hV]

/-- Every edge-dominating set `C` of a finite complete `r`-uniform hypergraph (`1 ≤ r`) contains
at least `H.order / r` hyperedges, since any smaller family leaves at least `r` vertices
uncovered, spanning a hyperedge disjoint from `⋃₀ C`. -/
theorem ncard_le_of_isEdgeDominatingSet_isCompleteUniform {V : Type*} {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) (hr1 : 1 ≤ r) {C : Set (Set V)}
    (hC : H.IsEdgeDominatingSet C) :
    H.order / r ≤ C.ncard := by
  by_contra hlt
  push Not at hlt
  rw [isEdgeDominatingSet_iff] at hC
  have hCfin : C.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hC.1
  have hUsub : ⋃₀ C ⊆ V(H) :=
    Set.sUnion_subset fun e he ↦ H.subset_vertexSet_of_mem_edgeSet (hC.1 he)
  have hUfin : (⋃₀ C).Finite := hV.subset hUsub
  have hUcard : (⋃₀ C).ncard ≤ r * C.ncard :=
    ncard_sUnion_le_mul hCfin fun e he ↦
      ⟨h.isUniform.finite_of_mem (hC.1 he), (h.isUniform.ncard_eq (hC.1 he)).le⟩
  have hrem : r ≤ (V(H) \ ⋃₀ C).ncard := by
    have hmul : r * C.ncard + r ≤ H.order := by
      calc r * C.ncard + r = r * (C.ncard + 1) := by rw [Nat.mul_add, mul_one]
        _ ≤ r * (H.order / r) := Nat.mul_le_mul_left r hlt
        _ ≤ H.order := Nat.mul_div_le H.order r
    have hadd : (V(H) \ ⋃₀ C).ncard + (⋃₀ C).ncard = V(H).ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hUsub hV
    rw [← order_def] at hadd
    omega
  obtain ⟨e, hesub, hecard⟩ := Set.exists_subset_card_eq hrem
  have heV : e ⊆ V(H) := hesub.trans Set.sdiff_subset
  have heE : e ∈ E(H) := h.mem_edgeSet_iff.mpr ⟨heV, hV.subset heV, hecard⟩
  have henotC : e ∉ C := fun heC ↦ by
    obtain ⟨x, hxe⟩ := Set.nonempty_of_ncard_ne_zero (by omega : e.ncard ≠ 0)
    exact (hesub hxe).2 (Set.mem_sUnion_of_mem hxe heC)
  obtain ⟨f, hfC, _, _, x, hxe, hxf⟩ := hC.2 e ⟨heE, henotC⟩
  exact (hesub hxe).2 (Set.mem_sUnion_of_mem hxf hfC)

/-- For a complete `r`-uniform hypergraph `H` on a finite vertex set with `1 ≤ r ≤ H.order` and
`r ∣ H.order`, Baranyai's 1-factorization and the uncovered-`r`-subset upper bound yield
`H.edgeDomaticNumber = H.order.choose r / (H.order / r)`. -/
theorem edgeDomaticNumber_of_isCompleteUniform_dvd {V : Type*} {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite) (hr1 : 1 ≤ r) (hrn : r ≤ H.order)
    (hdvd : r ∣ H.order) :
    H.edgeDomaticNumber = H.order.choose r / (H.order / r) := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hdiv_pos : 1 ≤ H.order / r := Nat.div_pos hrn hr1
  have hup : H.edgeDomaticNumber ≤ H.order.choose r / (H.order / r) := by
    rw [← h.size_eq_choose hV]
    exact edgeDomaticNumber_le_size_div hE hdiv_pos fun C _ hC ↦
      ncard_le_of_isEdgeDominatingSet_isCompleteUniform h hV hr1 hC
  have hlow : H.order.choose r / (H.order / r) ≤ H.edgeDomaticNumber := by
    let _ : Fintype V(H) := hV.fintype
    have hcardV : Fintype.card V(H) = H.order := by
      rw [order_def, Set.ncard_eq_toFinset_card' V(H), Set.toFinset_card]
    have hdvd' : r ∣ Fintype.card V(H) := hcardV ▸ hdvd
    obtain ⟨M, P, hM, _, hPcard, _, hsU, hdisj, hiU⟩ :=
      exists_oneFactorization_completeUniform (V := V(H)) hr1 hdvd'
    have hEG : E(completeUniform V(H) r).Finite :=
      (completeUniform V(H) r).finite_edgeSet_of_finite_vertexSet Set.finite_univ
    have hcovG : (completeUniform V(H) r).IsVertexCover Set.univ := by
      rw [← completeUniform_vertexSet V(H) r, isVertexCover_vertexSet_iff_hasNonemptyEdges]
      exact hasNonemptyEdges_completeUniform V(H) hr1
    have hMG : M ≤ (completeUniform V(H) r).edgeDomaticNumber :=
      le_edgeDomaticNumber_of_fin_partition hEG hcovG P
        (fun j ↦ Finset.card_pos.mp (by rw [hPcard j, hcardV]; omega))
        (fun j ↦ (hsU j).symm.subset) hdisj hiU
    rw [hcardV] at hM
    have hMeq : M = H.order.choose r / (H.order / r) := by
      rw [← hM, Nat.mul_div_cancel M hdiv_pos]
    rw [h.isoCompleteUniform.edgeDomaticNumber_eq, ← hMeq]
    exact hMG
  exact le_antisymm hup hlow

/-- Combined evaluation of the edge-domatic number of a finite complete `r`-uniform hypergraph
across both the intersecting regime `H.order / 2 < r` and the divisible regime
`1 ≤ r ≤ H.order / 2` with `r ∣ H.order`. -/
theorem edgeDomaticNumber_of_isCompleteUniform {V : Type*} {H : Hypergraph V} {r : ℕ}
    (h : H.IsCompleteUniform r) (hV : V(H).Finite)
    (hreg : H.order / 2 < r ∨ (1 ≤ r ∧ r ≤ H.order / 2 ∧ r ∣ H.order)) :
    H.edgeDomaticNumber =
      if H.order / 2 < r then H.order.choose r else H.order.choose r / (H.order / r) := by
  split_ifs with hgt
  · exact edgeDomaticNumber_of_isCompleteUniform_gt h hV hgt
  · rcases hreg with hlt | ⟨hr1, _, hdvd⟩
    · exact absurd hlt hgt
    · exact edgeDomaticNumber_of_isCompleteUniform_dvd h hV hr1 (by omega) hdvd

private lemma completeUniform_order_eq {V : Type*} [Fintype V] (r : ℕ) :
    (completeUniform V r).order = Fintype.card V := by
  rw [order_def, completeUniform_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- On a `Fintype` vertex type `V`, `completeUniform V r` has edge-domatic number
`(Fintype.card V).choose r` whenever `Fintype.card V / 2 < r`. -/
theorem completeUniform_edgeDomaticNumber_gt {V : Type*} [Fintype V] {r : ℕ}
    (hr : Fintype.card V / 2 < r) :
    (completeUniform V r).edgeDomaticNumber = (Fintype.card V).choose r := by
  have hord := completeUniform_order_eq (V := V) r
  rw [← hord] at hr ⊢
  exact edgeDomaticNumber_of_isCompleteUniform_gt (isCompleteUniform_completeUniform V r)
    Set.finite_univ hr

/-- On a `Fintype` vertex type `V`, `completeUniform V r` has edge-domatic number
`(Fintype.card V).choose r / (Fintype.card V / r)` whenever `1 ≤ r ≤ Fintype.card V` and
`r ∣ Fintype.card V`. -/
theorem completeUniform_edgeDomaticNumber_dvd {V : Type*} [Fintype V] {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card V) (hdvd : r ∣ Fintype.card V) :
    (completeUniform V r).edgeDomaticNumber =
      (Fintype.card V).choose r / (Fintype.card V / r) := by
  have hord := completeUniform_order_eq (V := V) r
  rw [← hord] at hrn hdvd ⊢
  exact edgeDomaticNumber_of_isCompleteUniform_dvd (isCompleteUniform_completeUniform V r)
    Set.finite_univ hr1 hrn hdvd

/-- Combined `Fintype` evaluation of `(completeUniform V r).edgeDomaticNumber`. -/
theorem completeUniform_edgeDomaticNumber {V : Type*} [Fintype V] {r : ℕ}
    (hreg : Fintype.card V / 2 < r ∨
      (1 ≤ r ∧ r ≤ Fintype.card V / 2 ∧ r ∣ Fintype.card V)) :
    (completeUniform V r).edgeDomaticNumber =
      if Fintype.card V / 2 < r then (Fintype.card V).choose r
      else (Fintype.card V).choose r / (Fintype.card V / r) := by
  have hord := completeUniform_order_eq (V := V) r
  rw [← hord] at hreg ⊢
  exact edgeDomaticNumber_of_isCompleteUniform (isCompleteUniform_completeUniform V r)
    Set.finite_univ hreg

/-! ### Complete Bipartite Uniform Hypergraphs: Balanced Regimes -/

private lemma two_le_of_mem_edgeSet_isCompleteBipartiteUniform {V : Type*} {H : Hypergraph V}
    {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) {e : Set V} (he : e ∈ E(H)) :
    2 ≤ r := by
  rw [h.mem_edgeSet_iff] at he
  obtain ⟨x, hxe, hxX⟩ := he.2.2.2.1
  obtain ⟨y, hye, hyY⟩ := he.2.2.2.2
  have hne : x ≠ y := fun hxy ↦ Set.disjoint_left.mp h.disjoint hxX (hxy ▸ hyY)
  have hsub : ({x, y} : Set V) ⊆ e := Set.pair_subset hxe hye
  have hle := Set.ncard_le_ncard hsub he.2.1
  rw [Set.ncard_pair hne, he.2.2.1] at hle
  exact hle

private lemma edgeSet_eq_empty_of_isCompleteBipartiteUniform_le_one {V : Type*}
    {H : Hypergraph V} {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r)
    (hr : r ≤ 1) :
    E(H) = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  have h2 := two_le_of_mem_edgeSet_isCompleteBipartiteUniform h he
  omega

private lemma sdiff_inter_left_nonempty_of_eq_rank {V : Type*} {H : Hypergraph V} {X Y : Set V}
    {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) (hX : X.ncard = r) {e : Set V}
    (he : e ∈ E(H)) :
    ((V(H) \ e) ∩ X).Nonempty := by
  rw [h.mem_edgeSet_iff] at he
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hXsubV : X ⊆ V(H) := h.union_eq ▸ Set.subset_union_left
  have hXe : X ⊆ e := fun x hxX ↦ by
    by_contra hxe
    have hx : x ∈ (V(H) \ e) ∩ X := ⟨⟨hXsubV hxX, hxe⟩, hxX⟩
    rw [hempty] at hx
    exact hx
  have hXeq : X = e := Set.eq_of_subset_of_ncard_le hXe (by omega) he.2.1
  obtain ⟨y, hye, hyY⟩ := he.2.2.2.2
  exact Set.disjoint_left.mp h.disjoint (hXeq.symm ▸ hye) hyY

/-- In a finite complete bipartite `r`-uniform hypergraph with `|X| = |Y| = r`, the vertex
complement `V(H) \ e` of any hyperedge `e ∈ E(H)` is again a hyperedge in `E(H)`. -/
theorem diff_mem_edgeSet_of_isCompleteBipartiteUniform_eq_rank {V : Type*} {H : Hypergraph V}
    {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.ncard = r) (hY : Y.ncard = r) {e : Set V} (he : e ∈ E(H)) :
    V(H) \ e ∈ E(H) := by
  have he' := (h.mem_edgeSet_iff).mp he
  have hord : V(H).ncard = 2 * r := by
    have ho := h.order_eq hV
    rw [order_def, hX, hY] at ho
    omega
  have hadd : (V(H) \ e).ncard + e.ncard = V(H).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset he'.1 hV
  rw [h.mem_edgeSet_iff]
  refine ⟨Set.sdiff_subset, hV.subset Set.sdiff_subset, by omega,
    sdiff_inter_left_nonempty_of_eq_rank h hX he,
    sdiff_inter_left_nonempty_of_eq_rank h.symm hY he⟩

/-- In a finite complete bipartite `r`-uniform hypergraph with `|X| = |Y| = r`, each hyperedge and
its vertex complement `{e, V(H) \ e}` cover `V(H)` and therefore form an edge-dominating set. -/
theorem isEdgeDominatingSet_complement_pair_of_isCompleteBipartiteUniform_eq_rank {V : Type*}
    {H : Hypergraph V} {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r)
    (hV : V(H).Finite) (hX : X.ncard = r) (hY : Y.ncard = r) {e : Set V} (he : e ∈ E(H)) :
    H.IsEdgeDominatingSet {e, V(H) \ e} := by
  have hsub : ({e, V(H) \ e} : Set (Set V)) ⊆ E(H) :=
    Set.pair_subset he (diff_mem_edgeSet_of_isCompleteBipartiteUniform_eq_rank h hV hX hY he)
  have hsU : ⋃₀ ({e, V(H) \ e} : Set (Set V)) = V(H) := by
    rw [Set.sUnion_insert, Set.sUnion_singleton,
      Set.union_sdiff_cancel (H.subset_vertexSet_of_mem_edgeSet he)]
  have hcov : H.IsVertexCover (⋃₀ ({e, V(H) \ e} : Set (Set V))) := by
    rw [hsU, isVertexCover_vertexSet_iff_hasNonemptyEdges]
    exact h.hasNonemptyEdges
  exact isEdgeDominatingSet_of_isVertexCover_sUnion hsub hcov

/-- In a finite complete bipartite `r`-uniform hypergraph with `|X| = |Y| = r`, no singleton `{e}`
is an edge-dominating set because `V(H) \ e` is a disjoint hyperedge. -/
theorem not_isEdgeDominatingSet_singleton_of_isCompleteBipartiteUniform_eq_rank {V : Type*}
    {H : Hypergraph V} {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r)
    (hV : V(H).Finite) (hX : X.ncard = r) (hY : Y.ncard = r) {e : Set V} (he : e ∈ E(H)) :
    ¬ H.IsEdgeDominatingSet {e} := by
  intro hdom
  rw [isEdgeDominatingSet_iff] at hdom
  have hfE : V(H) \ e ∈ E(H) :=
    diff_mem_edgeSet_of_isCompleteBipartiteUniform_eq_rank h hV hX hY he
  have hne : V(H) \ e ≠ e := by
    obtain ⟨x, hxe⟩ := h.hasNonemptyEdges e he
    intro heq
    have hx : x ∈ V(H) \ e := by rw [heq]; exact hxe
    exact hx.2 hxe
  obtain ⟨g, hge, _, _, z, hzf, hzg⟩ := hdom.2 (V(H) \ e) ⟨hfE, Set.mem_singleton_iff.not.mpr hne⟩
  rw [Set.mem_singleton_iff] at hge
  exact hzf.2 (hge ▸ hzg)

/-- Every finite complete bipartite `r`-uniform hypergraph with `|X| = |Y| = r` has edge-domatic
number `H.size / 2`. -/
theorem edgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank {V : Type*} {H : Hypergraph V}
    {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.ncard = r) (hY : Y.ncard = r) :
    H.edgeDomaticNumber = H.size / 2 := by
  rcases le_or_gt r 1 with hr1 | hr2
  · have hE0 := edgeSet_eq_empty_of_isCompleteBipartiteUniform_le_one h hr1
    have hle := H.edgeDomaticNumber_le_size (by simp [hE0])
    have hsize : H.size = 0 := by simp [size_def, hE0]
    omega
  · have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
    have hup : H.edgeDomaticNumber ≤ H.size / 2 := by
      refine edgeDomaticNumber_le_size_div hE (by omega : 1 ≤ 2) fun C hCne hCdom ↦ ?_
      by_contra hlt
      have hCfin : C.Finite := hE.subset ((isEdgeDominatingSet_iff H C).mp hCdom).1
      have hpos : 0 < C.ncard := (Set.ncard_pos hCfin).mpr hCne
      obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : C.ncard = 1)
      have heE : e ∈ E(H) :=
        Set.singleton_subset_iff.mp ((isEdgeDominatingSet_iff H {e}).mp hCdom).1
      exact not_isEdgeDominatingSet_singleton_of_isCompleteBipartiteUniform_eq_rank h hV hX hY
        heE hCdom
    let pair : Set V → Set (Set V) := fun e ↦ {e, V(H) \ e}
    have hpair_symm : ∀ {e : Set V}, e ∈ E(H) → pair (V(H) \ e) = pair e := fun he ↦ by
      simp only [pair, Set.sdiff_sdiff_right_self,
        inf_eq_right.mpr (H.subset_vertexSet_of_mem_edgeSet he), Set.pair_comm]
    let P : Set (Set (Set V)) := pair '' E(H)
    have hP : H.IsEdgeDomaticPartition P := by
      rw [isEdgeDomaticPartition_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro C ⟨e, _, rfl⟩
        exact ⟨e, Set.mem_insert e _⟩
      · rintro C₁ ⟨e₁, he₁, rfl⟩ C₂ ⟨e₂, he₂, rfl⟩ hne
        refine Set.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
        have h1 : pair f = pair e₁ := by
          rcases hf₁ with rfl | hfe
          · rfl
          · rw [Set.mem_singleton_iff.mp hfe, hpair_symm he₁]
        have h2 : pair f = pair e₂ := by
          rcases hf₂ with rfl | hfe
          · rfl
          · rw [Set.mem_singleton_iff.mp hfe, hpair_symm he₂]
        exact h1.symm.trans h2
      · ext e
        simp only [P, Set.mem_sUnion, Set.mem_image]
        refine ⟨?_, fun he ↦ ⟨pair e, ⟨e, he, rfl⟩, Set.mem_insert e _⟩⟩
        rintro ⟨_, ⟨f, hf, rfl⟩, hepair⟩
        rcases hepair with rfl | hef
        · exact hf
        · rw [Set.mem_singleton_iff.mp hef]
          exact diff_mem_edgeSet_of_isCompleteBipartiteUniform_eq_rank h hV hX hY hf
      · rintro C ⟨e, he, rfl⟩
        exact isEdgeDominatingSet_complement_pair_of_isCompleteBipartiteUniform_eq_rank h hV hX hY
          he
    have hsize_le : H.size ≤ 2 * H.edgeDomaticNumber :=
      size_le_mul_edgeDomaticNumber_of_isEdgeDomaticPartition hE hP fun C hC ↦ by
        obtain ⟨e, _, rfl⟩ := hC
        exact (Set.ncard_insert_le e {V(H) \ e}).trans (by simp)
    obtain ⟨m, hm⟩ := h.even_size_of_ncard_eq_rank hV hX hY
    omega

/-- `Fintype` evaluation of `(completeBipartiteUniform X Y r).edgeDomaticNumber` when
`Fintype.card X = r` and `Fintype.card Y = r`. -/
theorem completeBipartiteUniform_edgeDomaticNumber_eq_rank {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} (hX : Fintype.card X = r) (hY : Fintype.card Y = r) :
    (completeBipartiteUniform X Y r).edgeDomaticNumber =
      (completeBipartiteUniform X Y r).size / 2 := by
  refine edgeDomaticNumber_of_isCompleteBipartiteUniform_eq_rank
    (isCompleteBipartiteUniform_completeBipartiteUniform X Y r)
    (finite_vertexSet_completeBipartiteUniform X Y r) ?_ ?_
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, hX]
  · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, hY]

/-- In a finite complete bipartite `r`-uniform hypergraph with `|X| = |Y| = k * r`, `2 * k`
divides `H.size`. -/
theorem two_mul_dvd_size_of_isCompleteBipartiteUniform_mul_rank {V : Type*} {H : Hypergraph V}
    {X Y : Set V} {r k : ℕ} (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite)
    (hX : X.ncard = k * r) (hY : Y.ncard = k * r) :
    2 * k ∣ H.size := by
  rcases le_or_gt r 1 with hr1 | hr2
  · have hE0 := edgeSet_eq_empty_of_isCompleteBipartiteUniform_le_one h hr1
    simp [size_def, hE0]
  · rw [h.size_eq_choose_sub hV (by omega), hX, hY, ← two_mul (k * r), ← two_mul]
    exact two_mul_dvd_choose_two_mul_sub_two_mul_choose (by omega)

/-- Balanced bipartite Baranyai lower bound: for any finite complete bipartite `r`-uniform
hypergraph with `|X| = |Y| = k * r` (`1 ≤ k`), partitioning `E(H)` into vertex-covering
1-factors of size `2 * k` yields `H.size / (2 * k) ≤ H.edgeDomaticNumber`. -/
theorem edgeDomaticNumber_ge_of_isCompleteBipartiteUniform_mul_rank {V : Type*}
    {H : Hypergraph V} {X Y : Set V} {r k : ℕ} (h : H.IsCompleteBipartiteUniform X Y r)
    (hV : V(H).Finite) (hk : 1 ≤ k) (hX : X.ncard = k * r) (hY : Y.ncard = k * r) :
    H.size / (2 * k) ≤ H.edgeDomaticNumber := by
  rcases le_or_gt r 1 with hr1 | hr2
  · have hE0 := edgeSet_eq_empty_of_isCompleteBipartiteUniform_le_one h hr1
    simp [size_def, hE0]
  · have hXfin : X.Finite := hV.subset (h.union_eq ▸ Set.subset_union_left)
    have hYfin : Y.Finite := hV.subset (h.union_eq ▸ Set.subset_union_right)
    let _ : Fintype ↥X := hXfin.fintype
    let _ : Fintype ↥Y := hYfin.fintype
    have hcX : Fintype.card ↥X = k * r := by
      rw [← hX, Set.ncard_eq_toFinset_card' X, Set.toFinset_card]
    have hcY : Fintype.card ↥Y = k * r := by
      rw [← hY, Set.ncard_eq_toFinset_card' Y, Set.toFinset_card]
    obtain ⟨M, P, hM, _, hPcard, _, hsU, hdisj, hiU⟩ :=
      exists_bipartite_baranyai_factorization (X := ↥X) (Y := ↥Y) hr2 hk hcX hcY
    let G := completeBipartiteUniform ↥X ↥Y r
    have hEG : E(G).Finite :=
      G.finite_edgeSet_of_finite_vertexSet (finite_vertexSet_completeBipartiteUniform ↥X ↥Y r)
    have hcovG : G.IsVertexCover Set.univ := by
      rw [← completeBipartiteUniform_vertexSet ↥X ↥Y r,
        isVertexCover_vertexSet_iff_hasNonemptyEdges]
      exact hasNonemptyEdges_completeBipartiteUniform ↥X ↥Y r
    have hiUG : (⋃ j : Fin M, (P j : Set (Set (↥X ⊕ ↥Y)))) = E(G) := by
      rw [hiU, completeBipartiteUniform_edgeSet]
    have hMG : M ≤ G.edgeDomaticNumber :=
      le_edgeDomaticNumber_of_fin_partition hEG hcovG P
        (fun j ↦ Finset.card_pos.mp (by rw [hPcard j]; omega))
        (fun j ↦ (hsU j).symm.subset) hdisj hiUG
    have hsize : H.size = M * (2 * k) := by
      rw [h.size_eq_choose_sub hV (by omega), hX, hY, ← two_mul (k * r), ← two_mul, ← hM]
    rw [hsize, Nat.mul_div_cancel M (by omega : 0 < 2 * k),
      h.isoCompleteBipartiteUniform.edgeDomaticNumber_eq]
    exact hMG

/-- `Fintype` corollary of `edgeDomaticNumber_ge_of_isCompleteBipartiteUniform_mul_rank` on
`completeBipartiteUniform X Y r`. -/
theorem completeBipartiteUniform_edgeDomaticNumber_ge_mul_rank {X Y : Type*} [Fintype X]
    [Fintype Y] {r k : ℕ} (hk : 1 ≤ k) (hX : Fintype.card X = k * r)
    (hY : Fintype.card Y = k * r) :
    (completeBipartiteUniform X Y r).size / (2 * k) ≤
      (completeBipartiteUniform X Y r).edgeDomaticNumber := by
  refine edgeDomaticNumber_ge_of_isCompleteBipartiteUniform_mul_rank
    (isCompleteBipartiteUniform_completeBipartiteUniform X Y r)
    (finite_vertexSet_completeBipartiteUniform X Y r) hk ?_ ?_
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, hX]
  · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, hY]

/-! ### Unbalanced Complete Bipartite Hypergraphs: Counterexample and Sharp Repairs -/

/-- The complete bipartite `3`-uniform hypergraph on `Fin 3` and `Fin 6` has `63` hyperedges. -/
theorem completeBipartiteUniform_fin_three_six_size :
    (completeBipartiteUniform (Fin 3) (Fin 6) 3).size = 63 := by
  rw [completeBipartiteUniform_size (by omega : 1 ≤ 3)]
  decide

private abbrev V36 := Fin 3 ⊕ Fin 6

private def inlPre (e : Finset V36) : Finset (Fin 3) :=
  Finset.univ.filter fun x ↦ Sum.inl x ∈ e

private def inrPre (e : Finset V36) : Finset (Fin 6) :=
  Finset.univ.filter fun y ↦ Sum.inr y ∈ e

private lemma e_eq_union_pre (e : Finset V36) :
    e = (inlPre e).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (inrPre e).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext z; rcases z with x | y <;> simp [inlPre, inrPre]

private lemma disj_pre (A : Finset (Fin 3)) (B : Finset (Fin 6)) :
    Disjoint (A.map ⟨Sum.inl, Sum.inl_injective⟩) (B.map ⟨Sum.inr, Sum.inr_injective⟩) :=
  Finset.disjoint_left.mpr fun z hA hB ↦ by
    rcases Finset.mem_map.mp hA with ⟨x, _, rfl⟩
    rcases Finset.mem_map.mp hB with ⟨y, _, hy⟩
    cases hy

private lemma card_eq_card_pre (e : Finset V36) :
    e.card = (inlPre e).card + (inrPre e).card := by
  conv_lhs => rw [e_eq_union_pre e]
  rw [Finset.card_union_of_disjoint (disj_pre _ _), Finset.card_map, Finset.card_map]

private lemma inlPre_union_map (A : Finset (Fin 3)) (B : Finset (Fin 6)) :
    inlPre (A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩) = A := by
  ext x; simp [inlPre]

private lemma inrPre_union_map (A : Finset (Fin 3)) (B : Finset (Fin 6)) :
    inrPre (A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩) = B := by
  ext y; simp [inrPre]

private lemma mem_E_H0_coe_iff (e : Finset V36) :
    (e : Set V36) ∈ E(completeBipartiteUniform (Fin 3) (Fin 6) 3) ↔
      e.card = 3 ∧ (inlPre e).Nonempty ∧ (inrPre e).Nonempty := by
  simp [mem_completeBipartiteUniform_edgeSet_iff, Set.ncard_coe_finset, inlPre, inrPre,
    Finset.Nonempty]

private def edge21Fin (x : Fin 3) (y : Fin 6) : Finset V36 :=
  ((Finset.univ.erase x).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    (({y} : Finset (Fin 6)).map ⟨Sum.inr, Sum.inr_injective⟩)

private def edge12AdjFin (x : Fin 3) (y : Fin 6) : Finset V36 :=
  (({x} : Finset (Fin 3)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    (({y + 1, y + 2} : Finset (Fin 6)).map ⟨Sum.inr, Sum.inr_injective⟩)

private def nonAdjPairsFin6 : Fin 9 → Finset (Fin 6) :=
  ![{0, 2}, {1, 3}, {2, 4}, {3, 5}, {4, 0}, {5, 1}, {0, 3}, {1, 4}, {2, 5}]

private def edge12NonAdjFin (x : Fin 3) (k : Fin 9) : Finset V36 :=
  (({x} : Finset (Fin 3)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    ((nonAdjPairsFin6 k).map ⟨Sum.inr, Sum.inr_injective⟩)

private lemma inlPre_edge21Fin (x : Fin 3) (y : Fin 6) :
    inlPre (edge21Fin x y) = Finset.univ.erase x :=
  inlPre_union_map _ _

private lemma inrPre_edge21Fin (x : Fin 3) (y : Fin 6) :
    inrPre (edge21Fin x y) = {y} :=
  inrPre_union_map _ _

private lemma inlPre_edge12AdjFin (x : Fin 3) (y : Fin 6) :
    inlPre (edge12AdjFin x y) = {x} :=
  inlPre_union_map _ _

private lemma inrPre_edge12AdjFin (x : Fin 3) (y : Fin 6) :
    inrPre (edge12AdjFin x y) = {y + 1, y + 2} :=
  inrPre_union_map _ _

private lemma inlPre_edge12NonAdjFin (x : Fin 3) (k : Fin 9) :
    inlPre (edge12NonAdjFin x k) = {x} :=
  inlPre_union_map _ _

private lemma inrPre_edge12NonAdjFin (x : Fin 3) (k : Fin 9) :
    inrPre (edge12NonAdjFin x k) = nonAdjPairsFin6 k :=
  inrPre_union_map _ _

private lemma nonAdjPairsFin6_card (k : Fin 9) : (nonAdjPairsFin6 k).card = 2 := by
  fin_cases k <;> decide

private lemma adjPair_ne_nonAdjPair (y : Fin 6) (k : Fin 9) :
    ({y + 1, y + 2} : Finset (Fin 6)) ≠ nonAdjPairsFin6 k := by
  revert y k; decide

private lemma adjPair_inj :
    ∀ y₁ y₂ : Fin 6, ({y₁ + 1, y₁ + 2} : Finset (Fin 6)) = {y₂ + 1, y₂ + 2} → y₁ = y₂ := by
  decide

private lemma nonAdjPairsFin6_inj : Function.Injective nonAdjPairsFin6 := by
  intro k₁ k₂ h; revert k₁ k₂ h; decide

private lemma univ_erase_fin3_inj :
    ∀ x₁ x₂ : Fin 3, Finset.univ.erase x₁ = Finset.univ.erase x₂ → x₁ = x₂ := by
  decide

private lemma exists_univ_erase_of_card_two :
    ∀ A : Finset (Fin 3), A.card = 2 → ∃ x : Fin 3, A = Finset.univ.erase x := by
  decide

private lemma pair_fin6_decomp :
    ∀ y₁ y₂ : Fin 6, y₁ ≠ y₂ →
      (∃ y : Fin 6, ({y₁, y₂} : Finset (Fin 6)) = {y + 1, y + 2}) ∨
        ∃ k : Fin 9, ({y₁, y₂} : Finset (Fin 6)) = nonAdjPairsFin6 k := by
  decide

private lemma edge12NonAdjFin_inj (k : Fin 9) :
    Function.Injective (fun x : Fin 3 ↦ edge12NonAdjFin x k) := by
  intro x₁ x₂ heq
  have h := congrArg inlPre heq
  rw [inlPre_edge12NonAdjFin, inlPre_edge12NonAdjFin] at h
  exact Finset.singleton_injective h

private def P27Fin (j : Fin 27) : Finset (Finset V36) :=
  if h : j.1 < 18 then
    let x : Fin 3 := ⟨j.1 / 6, by omega⟩
    let y : Fin 6 := ⟨j.1 % 6, by omega⟩
    {edge21Fin x y, edge12AdjFin x y}
  else
    Finset.univ.map ⟨fun x : Fin 3 ↦ edge12NonAdjFin x ⟨j.1 - 18, by omega⟩,
      edge12NonAdjFin_inj _⟩

private lemma P27Fin_nonempty : ∀ j : Fin 27, (P27Fin j).Nonempty := fun j ↦ by
  dsimp only [P27Fin]
  split_ifs with h
  · exact ⟨_, Finset.mem_insert_self _ _⟩
  · exact ⟨_, Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

private lemma P27Fin_mem_edgeSet {j : Fin 27} {e : Finset V36} (he : e ∈ P27Fin j) :
    (e : Set V36) ∈ E(completeBipartiteUniform (Fin 3) (Fin 6) 3) := by
  rw [mem_E_H0_coe_iff]
  dsimp only [P27Fin] at he
  split_ifs at he with hj
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [card_eq_card_pre, inlPre_edge21Fin, inrPre_edge21Fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_singleton]
      · rw [inlPre_edge21Fin, ← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]; decide
      · rw [inrPre_edge21Fin]; exact Finset.singleton_nonempty _
    · have hne : (⟨j.1 % 6, by omega⟩ : Fin 6) + 1 ≠ ⟨j.1 % 6, by omega⟩ + 2 := by
        intro hEq
        have := congrArg (· - (⟨j.1 % 6, by omega⟩ : Fin 6)) hEq
        simp at this
      refine ⟨?_, ?_, ?_⟩
      · rw [card_eq_card_pre, inlPre_edge12AdjFin, inrPre_edge12AdjFin, Finset.card_singleton,
          Finset.card_pair hne]
      · rw [inlPre_edge12AdjFin]; exact Finset.singleton_nonempty _
      · rw [inrPre_edge12AdjFin]; exact ⟨_, Finset.mem_insert_self _ _⟩
  · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
    change (edge12NonAdjFin x ⟨j.1 - 18, _⟩).card = 3 ∧
      (inlPre (edge12NonAdjFin x ⟨j.1 - 18, _⟩)).Nonempty ∧
      (inrPre (edge12NonAdjFin x ⟨j.1 - 18, _⟩)).Nonempty
    refine ⟨?_, ?_, ?_⟩
    · rw [card_eq_card_pre, inlPre_edge12NonAdjFin, inrPre_edge12NonAdjFin,
        Finset.card_singleton, nonAdjPairsFin6_card]
    · rw [inlPre_edge12NonAdjFin]; exact Finset.singleton_nonempty _
    · rw [inrPre_edge12NonAdjFin, ← Finset.card_pos, nonAdjPairsFin6_card]; decide

private lemma P27Fin_disjoint : ∀ i j : Fin 27, i ≠ j → Disjoint (P27Fin i) (P27Fin j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro e hei hej
  apply hij
  ext
  dsimp only [P27Fin] at hei hej
  split_ifs at hei with hi <;> split_ifs at hej with hj
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hei hej
    rcases hei with rfl | rfl <;> rcases hej with heq | heq
    · have hx := univ_erase_fin3_inj _ _
        (by simpa [inlPre_edge21Fin] using congrArg inlPre heq)
      have hy : (⟨i.1 % 6, by omega⟩ : Fin 6) = ⟨j.1 % 6, by omega⟩ :=
        Finset.singleton_injective (by simpa [inrPre_edge21Fin] using congrArg inrPre heq)
      have hx' := congrArg Fin.val hx
      have hy' := congrArg Fin.val hy
      dsimp only at hx' hy'; omega
    · have hcard := congrArg (fun s ↦ (inlPre s).card) heq
      rw [inlPre_edge21Fin, inlPre_edge12AdjFin, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
      omega
    · have hcard := congrArg (fun s ↦ (inlPre s).card) heq
      rw [inlPre_edge12AdjFin, inlPre_edge21Fin, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
      omega
    · have hx : (⟨i.1 / 6, by omega⟩ : Fin 3) = ⟨j.1 / 6, by omega⟩ :=
        Finset.singleton_injective (by simpa [inlPre_edge12AdjFin] using congrArg inlPre heq)
      have hy := adjPair_inj _ _ (by simpa [inrPre_edge12AdjFin] using congrArg inrPre heq)
      have hx' := congrArg Fin.val hx
      have hy' := congrArg Fin.val hy
      dsimp only at hx' hy'; omega
  · obtain ⟨x₂, _, hej₂⟩ := Finset.mem_map.mp hej
    have heq₂ : edge12NonAdjFin x₂ ⟨j.1 - 18, by omega⟩ = e := hej₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hei
    rcases hei with rfl | rfl
    · have hcard := congrArg (fun s ↦ (inlPre s).card) heq₂
      rw [inlPre_edge12NonAdjFin, inlPre_edge21Fin, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
      omega
    · have hpre := congrArg inrPre heq₂
      rw [inrPre_edge12NonAdjFin, inrPre_edge12AdjFin] at hpre
      exact absurd hpre.symm (adjPair_ne_nonAdjPair _ _)
  · obtain ⟨x₁, _, hei₁⟩ := Finset.mem_map.mp hei
    have heq₁ : edge12NonAdjFin x₁ ⟨i.1 - 18, by omega⟩ = e := hei₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hej
    rcases hej with rfl | rfl
    · have hcard := congrArg (fun s ↦ (inlPre s).card) heq₁
      rw [inlPre_edge12NonAdjFin, inlPre_edge21Fin, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
      omega
    · have hpre := congrArg inrPre heq₁
      rw [inrPre_edge12NonAdjFin, inrPre_edge12AdjFin] at hpre
      exact absurd hpre.symm (adjPair_ne_nonAdjPair _ _)
  · obtain ⟨x₁, _, heq₁⟩ := Finset.mem_map.mp hei
    obtain ⟨x₂, _, heq₂⟩ := Finset.mem_map.mp hej
    have heq : edge12NonAdjFin x₁ ⟨i.1 - 18, by omega⟩ =
        edge12NonAdjFin x₂ ⟨j.1 - 18, by omega⟩ :=
      heq₁.trans heq₂.symm
    have hpre := congrArg inrPre heq
    rw [inrPre_edge12NonAdjFin, inrPre_edge12NonAdjFin] at hpre
    have hk' := congrArg Fin.val (nonAdjPairsFin6_inj hpre)
    dsimp only at hk'; omega

private lemma P27Fin_exhaustive {e : Finset V36}
    (he : (e : Set V36) ∈ E(completeBipartiteUniform (Fin 3) (Fin 6) 3)) :
    ∃ j : Fin 27, e ∈ P27Fin j := by
  rw [mem_E_H0_coe_iff] at he
  obtain ⟨hcard, hXne, hYne⟩ := he
  have hsum : (inlPre e).card + (inrPre e).card = 3 := by rw [← card_eq_card_pre, hcard]
  have hXpos : 1 ≤ (inlPre e).card := Finset.card_pos.mpr hXne
  have hYpos : 1 ≤ (inrPre e).card := Finset.card_pos.mpr hYne
  rcases Nat.lt_or_ge (inlPre e).card 2 with hX1 | hX2
  · have hXeq1 : (inlPre e).card = 1 := by omega
    have hYeq2 : (inrPre e).card = 2 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hXeq1
    obtain ⟨y₁, y₂, hyne, hy⟩ := Finset.card_eq_two.mp hYeq2
    rcases pair_fin6_decomp y₁ y₂ hyne with ⟨y, hyadj⟩ | ⟨k, hynadj⟩
    · refine ⟨⟨6 * x.1 + y.1, by omega⟩, ?_⟩
      have he_eq : e = edge12AdjFin x y := by
        rw [e_eq_union_pre e, hx, hy, hyadj]; rfl
      have hdiv : (6 * x.1 + y.1) / 6 = x.1 := by omega
      have hmod : (6 * x.1 + y.1) % 6 = y.1 := by omega
      have hxfin : (⟨(6 * x.1 + y.1) / 6, by omega⟩ : Fin 3) = x := Fin.ext hdiv
      have hyfin : (⟨(6 * x.1 + y.1) % 6, by omega⟩ : Fin 6) = y := Fin.ext hmod
      dsimp only [P27Fin]
      split_ifs with hlt
      · rw [hxfin, hyfin, he_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exfalso; omega
    · refine ⟨⟨18 + k.1, by omega⟩, ?_⟩
      have he_eq : e = edge12NonAdjFin x k := by
        rw [e_eq_union_pre e, hx, hy, hynadj]; rfl
      have hkfin : (⟨18 + k.1 - 18, by omega⟩ : Fin 9) = k := Fin.ext (by dsimp only; omega)
      dsimp only [P27Fin]
      split_ifs with hlt
      · exfalso; omega
      · refine Finset.mem_map.mpr ⟨x, Finset.mem_univ x, ?_⟩
        simp only [Function.Embedding.coeFn_mk, hkfin, he_eq]
  · have hXeq2 : (inlPre e).card = 2 := by
      have : (inlPre e).card ≤ 2 := by omega
      omega
    have hYeq1 : (inrPre e).card = 1 := by omega
    obtain ⟨x, hx⟩ := exists_univ_erase_of_card_two (inlPre e) hXeq2
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hYeq1
    refine ⟨⟨6 * x.1 + y.1, by omega⟩, ?_⟩
    have he_eq : e = edge21Fin x y := by
      rw [e_eq_union_pre e, hx, hy]; rfl
    have hxfin : (⟨(6 * x.1 + y.1) / 6, by omega⟩ : Fin 3) = x := Fin.ext (by dsimp only; omega)
    have hyfin : (⟨(6 * x.1 + y.1) % 6, by omega⟩ : Fin 6) = y := Fin.ext (by dsimp only; omega)
    dsimp only [P27Fin]
    split_ifs with hlt
    · rw [hxfin, hyfin, he_eq]
      exact Finset.mem_insert_self _ _
    · exfalso; omega

private lemma P27Fin_covers_inl :
    ∀ (j : Fin 27) (x : Fin 3), ∃ e ∈ P27Fin j, Sum.inl x ∈ e := fun j x ↦ by
  dsimp only [P27Fin]
  split_ifs with h
  · let x₀ : Fin 3 := ⟨j.1 / 6, by omega⟩
    let y₀ : Fin 6 := ⟨j.1 % 6, by omega⟩
    by_cases hxx : x = x₀
    · refine ⟨edge12AdjFin x₀ y₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨x, Finset.mem_singleton.mpr hxx, rfl⟩)
    · refine ⟨edge21Fin x₀ y₀, Finset.mem_insert_self _ _, ?_⟩
      exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨x, Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x⟩, rfl⟩)
  · let k : Fin 9 := ⟨j.1 - 18, by omega⟩
    refine ⟨edge12NonAdjFin x k,
      Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, Finset.mem_singleton_self x, rfl⟩)

private lemma three_le_card_add_inter_E21_of_isEdgeDominatingSet
    {C : Set (Set V36)}
    (hC : (completeBipartiteUniform (Fin 3) (Fin 6) 3).IsEdgeDominatingSet C) :
    3 ≤ C.ncard +
      (C ∩ {e ∈ E(completeBipartiteUniform (Fin 3) (Fin 6) 3) |
        (e ∩ Set.range (Sum.inl : Fin 3 → V36)).ncard = 2}).ncard := by
  set H₀ := completeBipartiteUniform (Fin 3) (Fin 6) 3
  set X₀ : Set V36 := Set.range Sum.inl
  set Y₀ : Set V36 := Set.range Sum.inr
  set E₂₁ : Set (Set V36) := {e ∈ E(H₀) | (e ∩ X₀).ncard = 2}
  have h₀ : H₀.IsCompleteBipartiteUniform X₀ Y₀ 3 :=
    isCompleteBipartiteUniform_completeBipartiteUniform (Fin 3) (Fin 6) 3
  by_contra hlt
  push Not at hlt
  rw [isEdgeDominatingSet_iff] at hC
  have hEfin : E(H₀).Finite :=
    H₀.finite_edgeSet_of_finite_vertexSet
      (finite_vertexSet_completeBipartiteUniform (Fin 3) (Fin 6) 3)
  have hCfin : C.Finite := hEfin.subset hC.1
  have hCEfin : (C ∩ E₂₁).Finite := hCfin.subset Set.inter_subset_left
  have hle_inter : (C ∩ E₂₁).ncard ≤ C.ncard := Set.ncard_le_ncard Set.inter_subset_left hCfin
  have hcardX₀ : X₀.ncard = 3 := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]; decide
  have hcardY₀ : Y₀.ncard = 6 := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]; decide
  have h_edge_split : ∀ e ∈ E(H₀),
      (e ∩ X₀).ncard + (e ∩ Y₀).ncard = 3 ∧ 1 ≤ (e ∩ X₀).ncard ∧ 1 ≤ (e ∩ Y₀).ncard := by
    intro e he
    have he' := (h₀.mem_edgeSet_iff).mp he
    have hunion : (e ∩ X₀) ∪ (e ∩ Y₀) = e := by
      rw [← Set.inter_union_distrib_left, h₀.union_eq,
        Set.inter_eq_left.mpr he'.1]
    have hdisj : Disjoint (e ∩ X₀) (e ∩ Y₀) :=
      h₀.disjoint.mono Set.inter_subset_right Set.inter_subset_right
    have hsum : (e ∩ X₀).ncard + (e ∩ Y₀).ncard = 3 := by
      rw [← Set.ncard_union_eq hdisj (he'.2.1.subset Set.inter_subset_left)
        (he'.2.1.subset Set.inter_subset_left), hunion, he'.2.2.1]
    exact ⟨hsum,
      (Set.ncard_pos (he'.2.1.subset Set.inter_subset_left)).mpr he'.2.2.2.1,
      (Set.ncard_pos (he'.2.1.subset Set.inter_subset_left)).mpr he'.2.2.2.2⟩
  have hcov_bounds : ((⋃₀ C) ∩ X₀).ncard ≤ 2 ∧ ((⋃₀ C) ∩ Y₀).ncard ≤ 4 := by
    have hUX : (⋃₀ C) ∩ X₀ = ⋃₀ ((· ∩ X₀) '' C) := sUnion_inter_eq C X₀
    have hUY : (⋃₀ C) ∩ Y₀ = ⋃₀ ((· ∩ Y₀) '' C) := sUnion_inter_eq C Y₀
    rcases Nat.eq_zero_or_pos (C ∩ E₂₁).ncard with h0 | hpos
    · have hC2 : C.ncard ≤ 2 := by omega
      have hempty : C ∩ E₂₁ = ∅ := (Set.ncard_eq_zero hCEfin).mp h0
      have he1 : ∀ e ∈ C, (e ∩ X₀).ncard ≤ 1 ∧ (e ∩ Y₀).ncard ≤ 2 := fun e heC ↦ by
        obtain ⟨hsum, hx1, hy1⟩ := h_edge_split e (hC.1 heC)
        have hnot : (e ∩ X₀).ncard ≠ 2 := fun h2 ↦ by
          have hm : e ∈ C ∩ E₂₁ := ⟨heC, hC.1 heC, h2⟩
          rw [hempty] at hm; exact hm
        omega
      refine ⟨?_, ?_⟩
      · rw [hUX]
        have hb := ncard_sUnion_le_mul (hCfin.image _) (r := 1) fun s hs ↦ by
          obtain ⟨e, heC, rfl⟩ := hs
          exact ⟨Set.toFinite _, (he1 e heC).1⟩
        have himg := Set.ncard_image_le (f := (· ∩ X₀)) hCfin
        omega
      · rw [hUY]
        have hb := ncard_sUnion_le_mul (hCfin.image _) (r := 2) fun s hs ↦ by
          obtain ⟨e, heC, rfl⟩ := hs
          exact ⟨Set.toFinite _, (he1 e heC).2⟩
        have himg := Set.ncard_image_le (f := (· ∩ Y₀)) hCfin
        omega
    · have hC1 : C.ncard = 1 := by omega
      obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp hC1
      have heE : e ∈ E(H₀) := Set.singleton_subset_iff.mp hC.1
      obtain ⟨hsum, hx1, hy1⟩ := h_edge_split e heE
      simp only [Set.sUnion_singleton]
      omega
  have hXrem : 1 ≤ (X₀ \ ⋃₀ C).ncard := by
    have hadd := ncard_sdiff_add_ncard_inter X₀ (⋃₀ C) (Set.toFinite X₀)
    rw [Set.inter_comm] at hadd
    omega
  have hYrem : 2 ≤ (Y₀ \ ⋃₀ C).ncard := by
    have hadd := ncard_sdiff_add_ncard_inter Y₀ (⋃₀ C) (Set.toFinite Y₀)
    rw [Set.inter_comm] at hadd
    omega
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (X₀ \ ⋃₀ C).ncard ≠ 0)
  obtain ⟨B, hBsub, hBcard⟩ := Set.exists_subset_card_eq hYrem
  let f : Set V36 := {x₀} ∪ B
  have hdisj_xB : Disjoint ({x₀} : Set V36) B :=
    Set.disjoint_singleton_left.mpr fun hxB ↦
      Set.disjoint_left.mp h₀.disjoint hx₀.1 (hBsub hxB).1
  have hfcard : f.ncard = 3 := by
    rw [Set.ncard_union_eq hdisj_xB (Set.finite_singleton x₀) (Set.toFinite B),
      Set.ncard_singleton, hBcard]
  obtain ⟨y₀, hy₀B⟩ := Set.nonempty_of_ncard_ne_zero (by omega : B.ncard ≠ 0)
  have hfE : f ∈ E(H₀) := h₀.mem_edgeSet_iff.mpr
    ⟨(completeBipartiteUniform_vertexSet (Fin 3) (Fin 6) 3).symm ▸ Set.subset_univ f,
      Set.toFinite f, hfcard,
      ⟨x₀, Set.mem_union_left B rfl, hx₀.1⟩,
      ⟨y₀, Set.mem_union_right {x₀} hy₀B, (hBsub hy₀B).1⟩⟩
  have hfnotU : Disjoint f (⋃₀ C) := by
    refine Set.disjoint_left.mpr fun z hzf hzU ↦ ?_
    rcases hzf with rfl | hzB
    · exact hx₀.2 hzU
    · exact (hBsub hzB).2 hzU
  have hfnotC : f ∉ C := fun hfC ↦
    Set.disjoint_left.mp hfnotU (Set.mem_union_left B rfl)
      (Set.mem_sUnion_of_mem (Set.mem_union_left B rfl) hfC)
  obtain ⟨g, hgC, _, _, z, hzf, hzg⟩ := hC.2 f ⟨hfE, hfnotC⟩
  exact Set.disjoint_left.mp hfnotU hzf (Set.mem_sUnion_of_mem hzg hgC)

/-- Exact evaluation of the edge-domatic number of `completeBipartiteUniform (Fin 3) (Fin 6) 3`:
`ed(H) = 27`, combining a double-counting upper bound across `(2, 1)`- and `(1, 2)`-hyperedges
with an explicit `27`-class edge-domatic partition (`18` pairs and `9` triples). -/
theorem completeBipartiteUniform_fin_three_six_edgeDomaticNumber :
    (completeBipartiteUniform (Fin 3) (Fin 6) 3).edgeDomaticNumber = 27 := by
  classical
  set H₀ := completeBipartiteUniform (Fin 3) (Fin 6) 3
  set X₀ : Set V36 := Set.range Sum.inl
  set E₂₁ : Set (Set V36) := {e ∈ E(H₀) | (e ∩ X₀).ncard = 2}
  have h₀ : H₀.IsCompleteBipartiteUniform X₀ (Set.range Sum.inr) 3 :=
    isCompleteBipartiteUniform_completeBipartiteUniform (Fin 3) (Fin 6) 3
  have hE : E(H₀).Finite := H₀.finite_edgeSet_of_finite_vertexSet
    (finite_vertexSet_completeBipartiteUniform (Fin 3) (Fin 6) 3)
  have hlow : 27 ≤ H₀.edgeDomaticNumber := by
    let P : Fin 27 → Finset (Set V36) :=
      fun j ↦ (P27Fin j).map ⟨(↑), Finset.coe_injective⟩
    have hdisj : Pairwise (Disjoint on P) := fun i j hij ↦ by
      simp only [Function.onFun, P, Finset.disjoint_map]
      exact P27Fin_disjoint i j hij
    have hiU : (⋃ j : Fin 27, (P j : Set (Set V36))) = E(H₀) := by
      ext s
      simp only [P, Set.mem_iUnion, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, e, hej, rfl⟩
        exact P27Fin_mem_edgeSet hej
      · intro hs
        have hsfin : s.Finite := Set.toFinite s
        let e : Finset V36 := hsfin.toFinset
        have he : (e : Set V36) = s := hsfin.coe_toFinset
        obtain ⟨j, hej⟩ := P27Fin_exhaustive (he.symm ▸ hs)
        exact ⟨j, e, hej, he⟩
    have hsU : ∀ j : Fin 27, X₀ ⊆ ⋃₀ (P j : Set (Set V36)) := by
      rintro j _ ⟨x, rfl⟩
      obtain ⟨e, hej, hxe⟩ := P27Fin_covers_inl j x
      exact Set.mem_sUnion.mpr ⟨(e : Set V36),
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e, hej, rfl⟩), hxe⟩
    exact le_edgeDomaticNumber_of_fin_partition hE h₀.isVertexCover_left P
      (fun j ↦ (P27Fin_nonempty j).map) hsU hdisj hiU
  have hup : H₀.edgeDomaticNumber ≤ 27 := by
    obtain ⟨P, hPfin, hP, hPcard⟩ := H₀.exists_isEdgeDomaticPartition_ncard_eq_edgeDomaticNumber hE
    obtain ⟨_, hdisj, hun, hdom⟩ := (isEdgeDomaticPartition_iff H₀ P).mp hP
    have hsub : ∀ C ∈ P, C ⊆ E(H₀) := fun C hC ↦ (Set.subset_sUnion_of_mem hC).trans hun.subset
    have h21_inj : Function.Injective (fun p : Fin 3 × Fin 6 ↦ (edge21Fin p.1 p.2 : Set V36)) := by
      intro p₁ p₂ hEq
      have hFin := Finset.coe_injective hEq
      have hx := univ_erase_fin3_inj _ _
        (by simpa [inlPre_edge21Fin] using congrArg inlPre hFin)
      have hy := Finset.singleton_injective
        (by simpa [inrPre_edge21Fin] using congrArg inrPre hFin)
      exact Prod.ext hx hy
    have hE21_eq : E₂₁ = Set.range (fun p : Fin 3 × Fin 6 ↦ (edge21Fin p.1 p.2 : Set V36)) := by
      ext s
      constructor
      · rintro ⟨hsE, hs2⟩
        have hsfin : s.Finite := Set.toFinite s
        let e : Finset V36 := hsfin.toFinset
        have he : (e : Set V36) = s := hsfin.coe_toFinset
        obtain ⟨hcard, _, hYne⟩ := (mem_E_H0_coe_iff e).mp (he.symm ▸ hsE)
        have hXeq2 : (inlPre e).card = 2 := by
          have himg : (((inlPre e).map ⟨Sum.inl, Sum.inl_injective⟩ : Finset V36) : Set V36) =
              s ∩ X₀ := by
            ext z
            rcases z with x | y <;> simp [inlPre, X₀, ← he]
          rw [← hs2, ← himg, Set.ncard_coe_finset, Finset.card_map]
        have hYeq1 : (inrPre e).card = 1 := by
          have := card_eq_card_pre e
          omega
        obtain ⟨x, hx⟩ := exists_univ_erase_of_card_two (inlPre e) hXeq2
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hYeq1
        refine ⟨(x, y), ?_⟩
        rw [← he]
        exact congrArg ((↑) : Finset V36 → Set V36) (by rw [e_eq_union_pre e, hx, hy]; rfl)
      · rintro ⟨⟨x, y⟩, rfl⟩
        refine ⟨(mem_E_H0_coe_iff _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [card_eq_card_pre, inlPre_edge21Fin, inrPre_edge21Fin,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_singleton]
        · rw [inlPre_edge21Fin, ← Finset.card_pos,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          decide
        · rw [inrPre_edge21Fin]; exact Finset.singleton_nonempty _
        · have himg : (((inlPre (edge21Fin x y)).map
              ⟨Sum.inl, Sum.inl_injective⟩ : Finset V36) : Set V36) =
              (edge21Fin x y : Set V36) ∩ X₀ := by
            ext z
            rcases z with x' | y' <;> simp [inlPre, X₀]
          rw [← himg, Set.ncard_coe_finset, Finset.card_map, inlPre_edge21Fin,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hE21_card : E₂₁.ncard = 18 := by
      rw [hE21_eq, Set.ncard_range_of_injective h21_inj, Nat.card_eq_fintype_card,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hE21_fin : E₂₁.Finite := hE.subset fun _ h ↦ h.1
    let toF1 : Set (Set V36) → Finset (Set V36) := fun C ↦ hE.toFinset.filter (· ∈ C)
    let toF2 : Set (Set V36) → Finset (Set V36) := fun C ↦ hE21_fin.toFinset.filter (· ∈ C)
    have hc1 : ∀ C ∈ hPfin.toFinset, C.ncard = (toF1 C).card := fun C hC ↦ by
      have hCP := hPfin.mem_toFinset.mp hC
      rw [Set.ncard_eq_toFinset_card C (hE.subset (hsub C hCP))]
      congr 1; ext e; simp only [toF1, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h ↦ ⟨hsub C hCP h, h⟩, fun h ↦ h.2⟩
    have hc2 : ∀ C ∈ hPfin.toFinset, (C ∩ E₂₁).ncard = (toF2 C).card := fun C hC ↦ by
      rw [Set.ncard_eq_toFinset_card (C ∩ E₂₁) (hE21_fin.subset Set.inter_subset_right)]
      congr 1; ext e; simp only [toF2, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_inter_iff, and_comm]
    have hd1 : (hPfin.toFinset : Set (Set (Set V36))).PairwiseDisjoint toF1 :=
      fun C₁ h₁ C₂ h₂ hneC ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ Set.disjoint_left.mp
        (hdisj (hPfin.mem_toFinset.mp h₁) (hPfin.mem_toFinset.mp h₂) hneC)
        (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    have hd2 : (hPfin.toFinset : Set (Set (Set V36))).PairwiseDisjoint toF2 :=
      fun C₁ h₁ C₂ h₂ hneC ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ Set.disjoint_left.mp
        (hdisj (hPfin.mem_toFinset.mp h₁) (hPfin.mem_toFinset.mp h₂) hneC)
        (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    have hu1 : (hPfin.toFinset.biUnion toF1).card ≤ H₀.size := by
      rw [size_def, Set.ncard_eq_toFinset_card E(H₀) hE]
      exact Finset.card_le_card fun e he ↦ by
        obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_filter.mp heC).1
    have hu2 : (hPfin.toFinset.biUnion toF2).card ≤ E₂₁.ncard := by
      rw [Set.ncard_eq_toFinset_card E₂₁ hE21_fin]
      exact Finset.card_le_card fun e he ↦ by
        obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_filter.mp heC).1
    have hsum : 3 * H₀.edgeDomaticNumber ≤ H₀.size + E₂₁.ncard := by
      calc 3 * H₀.edgeDomaticNumber = 3 * hPfin.toFinset.card := by
            rw [← hPcard, Set.ncard_eq_toFinset_card P hPfin]
        _ = ∑ _ ∈ hPfin.toFinset, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ hPfin.toFinset, (C.ncard + (C ∩ E₂₁).ncard) :=
            Finset.sum_le_sum fun C hC ↦
              three_le_card_add_inter_E21_of_isEdgeDominatingSet
                (hdom C (hPfin.mem_toFinset.mp hC))
        _ = (∑ C ∈ hPfin.toFinset, (toF1 C).card) + ∑ C ∈ hPfin.toFinset, (toF2 C).card := by
            rw [Finset.sum_add_distrib, Finset.sum_congr rfl hc1, Finset.sum_congr rfl hc2]
        _ = (hPfin.toFinset.biUnion toF1).card + (hPfin.toFinset.biUnion toF2).card := by
            rw [Finset.card_biUnion hd1, Finset.card_biUnion hd2]
        _ ≤ H₀.size + E₂₁.ncard := Nat.add_le_add hu1 hu2
    rw [completeBipartiteUniform_fin_three_six_size, hE21_card] at hsum
    omega
  exact le_antisymm hup hlow

/-- Counterexample witness at `r = 3`, `k₁ = 1`, `k₂ = 2` (`|X| = 3`, `|Y| = 6`):
`H := completeBipartiteUniform (Fin 3) (Fin 6) 3` satisfies all hypotheses for unbalanced
multiples of `r`, yet `H.edgeDomaticNumber = 27 < 31 = H.size / (2 * (min |X| |Y| / 3))` and
`(H.edgeDomaticNumber : ℚ) < (H.size : ℚ) / 2`. -/
theorem completeBipartiteUniform_fin_three_six_counterexample :
    let H := completeBipartiteUniform (Fin 3) (Fin 6) 3
    let X : Set (Fin 3 ⊕ Fin 6) := Set.range Sum.inl
    let Y : Set (Fin 3 ⊕ Fin 6) := Set.range Sum.inr
    H.IsCompleteBipartiteUniform X Y 3 ∧
      X.ncard = 1 * 3 ∧ Y.ncard = 2 * 3 ∧ (1 : ℕ) ≠ 2 ∧
      H.size = 63 ∧ H.edgeDomaticNumber = 27 ∧
      ¬ (H.size / (2 * (min X.ncard Y.ncard / 3)) ≤ H.edgeDomaticNumber) ∧
      (H.edgeDomaticNumber : ℚ) <
        (H.size : ℚ) / (2 * ((min X.ncard Y.ncard / 3 : ℕ) : ℚ)) := by
  dsimp only
  have hX : (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 6)).ncard = 3 := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]; decide
  have hY : (Set.range (Sum.inr : Fin 6 → Fin 3 ⊕ Fin 6)).ncard = 6 := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]; decide
  refine ⟨isCompleteBipartiteUniform_completeBipartiteUniform (Fin 3) (Fin 6) 3,
    by omega, by omega, by omega,
    completeBipartiteUniform_fin_three_six_size,
    completeBipartiteUniform_fin_three_six_edgeDomaticNumber, ?_, ?_⟩
  · rw [completeBipartiteUniform_fin_three_six_size,
      completeBipartiteUniform_fin_three_six_edgeDomaticNumber, hX, hY]
    decide
  · rw [completeBipartiteUniform_fin_three_six_size,
      completeBipartiteUniform_fin_three_six_edgeDomaticNumber, hX, hY]
    norm_num

/-! ### Sharp Repairs: Cyclic-Orbit General Lower Bound and Exact `r = 2` Evaluation -/

private lemma size_le_left_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform {V : Type*}
    {H : Hypergraph V} {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r)
    (hV : V(H).Finite) (hX : X.Nonempty) :
    H.size ≤ X.ncard * H.edgeDomaticNumber := by
  classical
  have hXfin : X.Finite := hV.subset (h.union_eq ▸ Set.subset_union_left)
  have hYfin : Y.Finite := hV.subset (h.union_eq ▸ Set.subset_union_right)
  let _ : Fintype ↥X := hXfin.fintype
  let _ : Fintype ↥Y := hYfin.fintype
  set m := X.ncard
  have hm : 1 ≤ m := (Set.ncard_pos hXfin).mpr hX
  have hcardX : Fintype.card ↥X = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have : NeZero m := ⟨by omega⟩
  let eX : ↥X ≃ Fin m := Fintype.equivFinOfCardEq hcardX
  let shift : Fin m → ↥X ⊕ ↥Y → ↥X ⊕ ↥Y :=
    fun t ↦ Sum.map (fun x ↦ eX.symm (eX x + t)) id
  have hshift_zero : ∀ z, shift 0 z = z := by
    rintro (x | y) <;> simp [shift]
  have hshift_add : ∀ s t z, shift s (shift t z) = shift (t + s) z := by
    rintro s t (x | y) <;> simp [shift, add_assoc]
  have hshift_inj : ∀ t, Injective (shift t) := fun t z₁ z₂ hz ↦ by
    have h1 := congrArg (shift (-t)) hz
    simpa [hshift_add, hshift_zero] using h1
  let act : Fin m → Set (↥X ⊕ ↥Y) → Set (↥X ⊕ ↥Y) := fun t e ↦ shift t '' e
  have hact_zero : ∀ e, act 0 e = e := fun e ↦ by
    ext z; simp [act, hshift_zero]
  have hact_add : ∀ s t e, act s (act t e) = act (t + s) e := fun s t e ↦ by
    ext z; simp [act, ← Set.image_comp, hshift_add]
  let G := completeBipartiteUniform ↥X ↥Y r
  have hG : G.IsCompleteBipartiteUniform (Set.range Sum.inl) (Set.range Sum.inr) r :=
    isCompleteBipartiteUniform_completeBipartiteUniform ↥X ↥Y r
  have hEG : E(G).Finite :=
    G.finite_edgeSet_of_finite_vertexSet (finite_vertexSet_completeBipartiteUniform ↥X ↥Y r)
  have hact_mem : ∀ (t : Fin m) {e : Set (↥X ⊕ ↥Y)}, e ∈ E(G) → act t e ∈ E(G) := by
    intro t e he
    rw [mem_completeBipartiteUniform_edgeSet_iff] at he ⊢
    obtain ⟨hefin, hecard, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := he
    refine ⟨hefin.image _, ?_,
      ⟨eX.symm (eX x₀ + t), Sum.inl x₀, hx₀, rfl⟩,
      ⟨y₀, Sum.inr y₀, hy₀, rfl⟩⟩
    rw [Set.ncard_image_of_injective e (hshift_inj t), hecard]
  let orb : Set (↥X ⊕ ↥Y) → Set (Set (↥X ⊕ ↥Y)) := fun e ↦ Set.range fun t : Fin m ↦ act t e
  have horb_eq : ∀ {e f : Set (↥X ⊕ ↥Y)}, f ∈ orb e → orb f = orb e := by
    rintro e f ⟨t, rfl⟩
    ext g
    simp only [orb, Set.mem_range]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨t + s, by rw [← hact_add s t e, hs]⟩,
      fun ⟨s, hs⟩ ↦ ⟨s - t, by rw [hact_add (s - t) t e, add_sub_cancel, hs]⟩⟩
  let Porb : Set (Set (Set (↥X ⊕ ↥Y))) := orb '' E(G)
  have hPorb : G.IsEdgeDomaticPartition Porb := by
    rw [isEdgeDomaticPartition_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro C ⟨e, _, rfl⟩
      exact ⟨e, 0, hact_zero e⟩
    · rintro C₁ ⟨e₁, _, rfl⟩ C₂ ⟨e₂, _, rfl⟩ hne
      refine Set.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
      rw [← horb_eq hf₁, horb_eq hf₂]
    · ext e
      simp only [Porb, Set.mem_sUnion, Set.mem_image]
      refine ⟨?_, fun he ↦ ⟨orb e, ⟨e, he, rfl⟩, 0, hact_zero e⟩⟩
      rintro ⟨_, ⟨f, hf, rfl⟩, t, rfl⟩
      exact hact_mem t hf
    · rintro C ⟨e, he, rfl⟩
      have hsub : orb e ⊆ E(G) := by
        rintro _ ⟨t, rfl⟩
        exact hact_mem t he
      obtain ⟨_, _, ⟨x₀, hx₀⟩, _⟩ := (mem_completeBipartiteUniform_edgeSet_iff).mp he
      have hcovX : Set.range (Sum.inl : ↥X → ↥X ⊕ ↥Y) ⊆ ⋃₀ (orb e) := by
        rintro _ ⟨x, rfl⟩
        refine Set.mem_sUnion.mpr ⟨act (eX x - eX x₀) e, ⟨eX x - eX x₀, rfl⟩, ?_⟩
        refine ⟨Sum.inl x₀, hx₀, ?_⟩
        simp [shift]
      exact isEdgeDominatingSet_of_isVertexCover_sUnion hsub (hG.isVertexCover_left.mono hcovX)
  have hGbound : G.size ≤ m * G.edgeDomaticNumber :=
    size_le_mul_edgeDomaticNumber_of_isEdgeDomaticPartition hEG hPorb fun C hC ↦ by
      obtain ⟨e, _, rfl⟩ := hC
      calc (Set.range fun t : Fin m ↦ act t e).ncard
          ≤ (Set.univ : Set (Fin m)).ncard := by
            rw [← Set.image_univ]
            exact Set.ncard_image_le Set.finite_univ
        _ = m := by rw [Set.ncard_univ, Nat.card_fin]
  rw [iso_size_eq h.isoCompleteBipartiteUniform,
    h.isoCompleteBipartiteUniform.edgeDomaticNumber_eq]
  exact hGbound

/-- Cyclic-orbit lower bound for general complete bipartite `r`-uniform hypergraphs with arbitrary
nonempty finite parts `X` and `Y`: `H.size ≤ min X.ncard Y.ncard * H.edgeDomaticNumber`. -/
theorem size_le_min_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform {V : Type*}
    {H : Hypergraph V} {X Y : Set V} {r : ℕ} (h : H.IsCompleteBipartiteUniform X Y r)
    (hV : V(H).Finite) (hX : X.Nonempty) (hY : Y.Nonempty) :
    H.size ≤ min X.ncard Y.ncard * H.edgeDomaticNumber := by
  rcases le_total X.ncard Y.ncard with hle | hle
  · rw [Nat.min_eq_left hle]
    exact size_le_left_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform h hV hX
  · rw [Nat.min_eq_right hle]
    exact size_le_left_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform h.symm hV hY

/-- Repaired lower bound for unbalanced complete bipartite `r`-uniform hypergraphs whose part
sizes are multiples `|X| = k₁ * r` and `|Y| = k₂ * r` (`1 ≤ r`, `1 ≤ k₁`, `1 ≤ k₂`):
`H.size / (min k₁ k₂ * r) ≤ H.edgeDomaticNumber`. -/
theorem edgeDomaticNumber_ge_of_isCompleteBipartiteUniform_mul_ranks {V : Type*}
    {H : Hypergraph V} {X Y : Set V} {r k₁ k₂ : ℕ} (h : H.IsCompleteBipartiteUniform X Y r)
    (hV : V(H).Finite) (hr : 1 ≤ r) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hX : X.ncard = k₁ * r)
    (hY : Y.ncard = k₂ * r) :
    H.size / (min k₁ k₂ * r) ≤ H.edgeDomaticNumber := by
  have hXne : X.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hX]; exact Nat.mul_ne_zero (by omega) (by omega))
  have hYne : Y.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hY]; exact Nat.mul_ne_zero (by omega) (by omega))
  have hbound := size_le_min_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform h hV hXne hYne
  have hmin : min X.ncard Y.ncard = min k₁ k₂ * r := by
    rw [hX, hY]
    rcases le_total k₁ k₂ with hle | hle
    · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.mul_le_mul_right r hle)]
    · rw [Nat.min_eq_right hle, Nat.min_eq_right (Nat.mul_le_mul_right r hle)]
  rw [hmin] at hbound
  exact Nat.div_le_of_le_mul hbound

/-- `Fintype` corollary of `size_le_min_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform` on
`completeBipartiteUniform X Y r`. -/
theorem completeBipartiteUniform_size_le_min_mul_edgeDomaticNumber {X Y : Type*} [Fintype X]
    [Fintype Y] [Nonempty X] [Nonempty Y] (r : ℕ) :
    (completeBipartiteUniform X Y r).size ≤
      min (Fintype.card X) (Fintype.card Y) *
        (completeBipartiteUniform X Y r).edgeDomaticNumber := by
  have h := size_le_min_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform
    (isCompleteBipartiteUniform_completeBipartiteUniform X Y r)
    (finite_vertexSet_completeBipartiteUniform X Y r)
    (Set.range_nonempty Sum.inl) (Set.range_nonempty Sum.inr)
  rwa [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card] at h

private lemma ncard_le_of_isEdgeDominatingSet_isCompleteBipartiteUniform_two {V : Type*}
    {H : Hypergraph V} {X Y : Set V} (h : H.IsCompleteBipartiteUniform X Y 2) (hV : V(H).Finite)
    {C : Set (Set V)} (hC : H.IsEdgeDominatingSet C) :
    min X.ncard Y.ncard ≤ C.ncard := by
  by_contra hlt
  push Not at hlt
  rw [lt_min_iff] at hlt
  rw [isEdgeDominatingSet_iff] at hC
  have hCfin : C.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hC.1
  have hXfin : X.Finite := hV.subset (h.union_eq ▸ Set.subset_union_left)
  have hYfin : Y.Finite := hV.subset (h.union_eq ▸ Set.subset_union_right)
  have h11 : ∀ e ∈ C, (e ∩ X).ncard ≤ 1 ∧ (e ∩ Y).ncard ≤ 1 := fun e heC ↦ by
    have he := (h.mem_edgeSet_iff).mp (hC.1 heC)
    have hunion : (e ∩ X) ∪ (e ∩ Y) = e := by
      rw [← Set.inter_union_distrib_left, h.union_eq, Set.inter_eq_left.mpr he.1]
    have hdisj : Disjoint (e ∩ X) (e ∩ Y) :=
      h.disjoint.mono Set.inter_subset_right Set.inter_subset_right
    have hsum : (e ∩ X).ncard + (e ∩ Y).ncard = 2 := by
      rw [← Set.ncard_union_eq hdisj (he.2.1.subset Set.inter_subset_left)
        (he.2.1.subset Set.inter_subset_left), hunion, he.2.2.1]
    have hx1 : 1 ≤ (e ∩ X).ncard :=
      (Set.ncard_pos (he.2.1.subset Set.inter_subset_left)).mpr he.2.2.2.1
    have hy1 : 1 ≤ (e ∩ Y).ncard :=
      (Set.ncard_pos (he.2.1.subset Set.inter_subset_left)).mpr he.2.2.2.2
    omega
  have hUX_le : ((⋃₀ C) ∩ X).ncard ≤ C.ncard := by
    rw [sUnion_inter_eq]
    have hb := ncard_sUnion_le_mul (hCfin.image _) (r := 1) fun s hs ↦ by
      obtain ⟨e, heC, rfl⟩ := hs
      exact ⟨hXfin.subset Set.inter_subset_right, (h11 e heC).1⟩
    have himg := Set.ncard_image_le (f := (· ∩ X)) hCfin
    omega
  have hUY_le : ((⋃₀ C) ∩ Y).ncard ≤ C.ncard := by
    rw [sUnion_inter_eq]
    have hb := ncard_sUnion_le_mul (hCfin.image _) (r := 1) fun s hs ↦ by
      obtain ⟨e, heC, rfl⟩ := hs
      exact ⟨hYfin.subset Set.inter_subset_right, (h11 e heC).2⟩
    have himg := Set.ncard_image_le (f := (· ∩ Y)) hCfin
    omega
  have hXrem : 1 ≤ (X \ ⋃₀ C).ncard := by
    have hadd := ncard_sdiff_add_ncard_inter X (⋃₀ C) hXfin
    rw [Set.inter_comm] at hadd
    omega
  have hYrem : 1 ≤ (Y \ ⋃₀ C).ncard := by
    have hadd := ncard_sdiff_add_ncard_inter Y (⋃₀ C) hYfin
    rw [Set.inter_comm] at hadd
    omega
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (X \ ⋃₀ C).ncard ≠ 0)
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Y \ ⋃₀ C).ncard ≠ 0)
  have hne : x₀ ≠ y₀ := fun hxy ↦ Set.disjoint_left.mp h.disjoint hx₀.1 (hxy ▸ hy₀.1)
  let f : Set V := {x₀, y₀}
  have hfV : f ⊆ V(H) :=
    Set.pair_subset (h.union_eq ▸ Or.inl hx₀.1) (h.union_eq ▸ Or.inr hy₀.1)
  have hfE : f ∈ E(H) := h.mem_edgeSet_iff.mpr
    ⟨hfV, hV.subset hfV, Set.ncard_pair hne,
      ⟨x₀, Set.mem_insert x₀ {y₀}, hx₀.1⟩,
      ⟨y₀, Set.mem_insert_of_mem x₀ rfl, hy₀.1⟩⟩
  have hfnotC : f ∉ C := fun hfC ↦
    hx₀.2 (Set.mem_sUnion_of_mem (Set.mem_insert x₀ {y₀}) hfC)
  obtain ⟨g, hgC, _, _, z, hzf, hzg⟩ := hC.2 f ⟨hfE, hfnotC⟩
  rcases hzf with rfl | hzy
  · exact hx₀.2 (Set.mem_sUnion_of_mem hzg hgC)
  · rw [Set.mem_singleton_iff.mp hzy] at hzg
    exact hy₀.2 (Set.mem_sUnion_of_mem hzg hgC)

/-- Exact evaluation at `r = 2`: every finite complete bipartite `2`-uniform hypergraph with
nonempty parts `X` and `Y` has `H.edgeDomaticNumber = H.size / min X.ncard Y.ncard`. -/
theorem edgeDomaticNumber_of_isCompleteBipartiteUniform_two {V : Type*} {H : Hypergraph V}
    {X Y : Set V} (h : H.IsCompleteBipartiteUniform X Y 2) (hV : V(H).Finite)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    H.edgeDomaticNumber = H.size / min X.ncard Y.ncard := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hXpos : 1 ≤ X.ncard :=
    (Set.ncard_pos (hV.subset (h.union_eq ▸ Set.subset_union_left))).mpr hX
  have hYpos : 1 ≤ Y.ncard :=
    (Set.ncard_pos (hV.subset (h.union_eq ▸ Set.subset_union_right))).mpr hY
  have hmin_pos : 1 ≤ min X.ncard Y.ncard := le_min hXpos hYpos
  have hup : H.edgeDomaticNumber ≤ H.size / min X.ncard Y.ncard :=
    edgeDomaticNumber_le_size_div hE hmin_pos fun _ _ hC ↦
      ncard_le_of_isEdgeDominatingSet_isCompleteBipartiteUniform_two h hV hC
  have hsize : H.size = min X.ncard Y.ncard * max X.ncard Y.ncard := by
    rw [h.size_eq_sum_choose hV]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceSub, Nat.choose_one_right]
    exact (min_mul_max X.ncard Y.ncard).symm
  have hbound := size_le_min_mul_edgeDomaticNumber_of_isCompleteBipartiteUniform h hV hX hY
  rw [hsize] at hbound hup ⊢
  rw [Nat.mul_div_right _ hmin_pos] at hup ⊢
  exact le_antisymm hup (Nat.le_of_mul_le_mul_left hbound hmin_pos)

/-- Equivalent `max`-form of `edgeDomaticNumber_of_isCompleteBipartiteUniform_two`:
`H.edgeDomaticNumber = max X.ncard Y.ncard`. -/
theorem edgeDomaticNumber_of_isCompleteBipartiteUniform_two_eq_max {V : Type*} {H : Hypergraph V}
    {X Y : Set V} (h : H.IsCompleteBipartiteUniform X Y 2) (hV : V(H).Finite)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    H.edgeDomaticNumber = max X.ncard Y.ncard := by
  have hXpos : 1 ≤ X.ncard :=
    (Set.ncard_pos (hV.subset (h.union_eq ▸ Set.subset_union_left))).mpr hX
  have hYpos : 1 ≤ Y.ncard :=
    (Set.ncard_pos (hV.subset (h.union_eq ▸ Set.subset_union_right))).mpr hY
  have hmin_pos : 1 ≤ min X.ncard Y.ncard := le_min hXpos hYpos
  rw [edgeDomaticNumber_of_isCompleteBipartiteUniform_two h hV hX hY, h.size_eq_sum_choose hV]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceSub, Nat.choose_one_right]
  rw [← min_mul_max X.ncard Y.ncard, Nat.mul_div_right _ hmin_pos]

/-- At `r = 2` with part sizes `|X| = 2 * k₁` and `|Y| = 2 * k₂` (`1 ≤ k₁`, `1 ≤ k₂`), the
edge-domatic number equals `H.size / (2 * min k₁ k₂)`. -/
theorem edgeDomaticNumber_of_isCompleteBipartiteUniform_two_mul_ranks {V : Type*}
    {H : Hypergraph V} {X Y : Set V} {k₁ k₂ : ℕ} (h : H.IsCompleteBipartiteUniform X Y 2)
    (hV : V(H).Finite) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hX : X.ncard = 2 * k₁)
    (hY : Y.ncard = 2 * k₂) :
    H.edgeDomaticNumber = H.size / (2 * min k₁ k₂) := by
  have hXne : X.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hYne : Y.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  rw [edgeDomaticNumber_of_isCompleteBipartiteUniform_two h hV hXne hYne, hX, hY]
  congr 2
  rcases le_total k₁ k₂ with hle | hle
  · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.mul_le_mul_left 2 hle)]
  · rw [Nat.min_eq_right hle, Nat.min_eq_right (Nat.mul_le_mul_left 2 hle)]

/-- `Fintype` evaluation of `(completeBipartiteUniform X Y 2).edgeDomaticNumber`. -/
theorem completeBipartiteUniform_edgeDomaticNumber_two {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] :
    (completeBipartiteUniform X Y 2).edgeDomaticNumber =
      (completeBipartiteUniform X Y 2).size / min (Fintype.card X) (Fintype.card Y) := by
  rw [edgeDomaticNumber_of_isCompleteBipartiteUniform_two
    (isCompleteBipartiteUniform_completeBipartiteUniform X Y 2)
    (finite_vertexSet_completeBipartiteUniform X Y 2)
    (Set.range_nonempty Sum.inl) (Set.range_nonempty Sum.inr),
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]

end Papers.arxiv_2009_02783
