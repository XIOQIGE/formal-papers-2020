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
import Mathlib.Tactic.Ring

/-!
# Edge-Domatic Number of Equipartite Complete Bipartite Uniform Hypergraphs

This module formalizes the second half of Section 3 (`main.tex` lines 335–371) of Smruti Prava
Dash, *Vertex-Domatic, Edge-Domatic and Total Domatic Number of Uniform Hypergraphs*,
`arXiv:2009.02783v1`, under standard Lean axioms:

1. For finite `H.IsCompleteBipartiteUniform X Y 3` with `|X| = |Y| = k`, `Even k`, and `2 ≤ k`,
   `E(H)` partitions into `H.size / (k / 2)` star-matching classes of size `k / 2`, each sharing
   an apex vertex and covering `X` or `Y`, while every nonempty edge-dominating set has size at
   least `k / 2`, giving `H.edgeDomaticNumber = H.size / (k / 2) = 2 * k * (k - 1)`.
2. For finite `H.IsCompleteBipartiteUniform X Y r` with `1 ≤ r`, `|X| = |Y| = r`, and common
   vertex degree `δ`, double counting incidences yields `H.size = 2 * δ` and complement pairing
   `{e, V(H) \ e}` yields `H.edgeDomaticNumber = δ`, with `δ = (2 * r - 1).choose (r - 1) - 1`
   whenever `2 ≤ r`.

## Main declarations

* `Papers.arxiv_2009_02783.exists_starMatching_partition_isCompleteBipartiteUniform_three`
* `Papers.arxiv_2009_02783.div_two_le_ncard_of_isEdgeDominatingSet_three`
* `Papers.arxiv_2009_02783.edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even`
* `Papers.arxiv_2009_02783.size_eq_two_mul_of_isCompleteBipartiteUniform_degree_eq`
* `Papers.arxiv_2009_02783.degree_of_isCompleteBipartiteUniform_eq_rank`
* `Papers.arxiv_2009_02783.edgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform`

## Source correspondence

* `main.tex`, lines 335–359 (Section 3, fourth result):
  `exists_starMatching_partition_isCompleteBipartiteUniform_three`,
  `div_two_le_ncard_of_isEdgeDominatingSet_three`,
  `size_of_isCompleteBipartiteUniform_three_eq`,
  `edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even`,
  `edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_eq`,
  `edgeDomaticNumber_completeBipartiteUniform_three_even`,
  `completeBipartiteUniform_fin_six_three_witness`.
* `main.tex`, lines 361–371 (Section 3, fifth result):
  `size_eq_two_mul_of_isCompleteBipartiteUniform_degree_eq`,
  `degree_of_isCompleteBipartiteUniform_eq_rank`,
  `edgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform`,
  `edgeDomaticNumber_eq_choose_sub_one_of_isCompleteBipartiteUniform`,
  `edgeDomaticNumber_completeBipartiteUniform_eq_degree`,
  `completeBipartiteUniform_fin_three_three_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2009_02783

open Hypergraph

/-! ### Internal Partition and Canonical-Carrier Helpers -/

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

private lemma finite_vertexSet_completeBipartiteUniform (X Y : Type*) [Finite X] [Finite Y]
    (r : ℕ) : V(completeBipartiteUniform X Y r).Finite := by
  rw [completeBipartiteUniform_vertexSet]; exact Set.finite_univ

private lemma ncard_range_inl (X Y : Type*) [Fintype X] :
    (Set.range (Sum.inl : X → X ⊕ Y)).ncard = Fintype.card X := by
  rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]

private lemma ncard_range_inr (X Y : Type*) [Fintype Y] :
    (Set.range (Sum.inr : Y → X ⊕ Y)).ncard = Fintype.card Y := by
  rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]

/-! ### Complete Bipartite `3`-Uniform Hypergraphs with Equal Even Parts (`main.tex:335-359`) -/

private def liftStarPair {V : Type*} {X Y : Set V} (y : ↥Y) (p : Set ↥X) : Set V :=
  insert (y : V) (Subtype.val '' p)

private lemma liftStarPair_inter_left {V : Type*} {X Y : Set V} (hXY : Disjoint X Y)
    (y : ↥Y) (p : Set ↥X) : liftStarPair y p ∩ X = Subtype.val '' p := by
  ext v; simp only [liftStarPair, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_image]
  refine ⟨?_, fun ⟨x, hxp, hxv⟩ ↦ ⟨Or.inr ⟨x, hxp, hxv⟩, hxv ▸ x.2⟩⟩
  rintro ⟨rfl | ⟨x, hxp, rfl⟩, hvX⟩
  · exact False.elim (Set.disjoint_left.mp hXY hvX y.2)
  · exact ⟨x, hxp, rfl⟩

private lemma liftStarPair_inter_right {V : Type*} {X Y : Set V} (hXY : Disjoint X Y)
    (y : ↥Y) (p : Set ↥X) : liftStarPair y p ∩ Y = {(y : V)} := by
  ext v; simp only [liftStarPair, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_image,
    Set.mem_singleton_iff]
  refine ⟨?_, fun hvy ↦ ⟨Or.inl hvy, hvy ▸ y.2⟩⟩
  rintro ⟨rfl | ⟨x, _, rfl⟩, hvY⟩
  · rfl
  · exact False.elim (Set.disjoint_left.mp hXY x.2 hvY)

private lemma liftStarPair_eq_iff {V : Type*} {X Y : Set V} (hXY : Disjoint X Y)
    {y₁ y₂ : ↥Y} {p₁ p₂ : Set ↥X} :
    liftStarPair y₁ p₁ = liftStarPair y₂ p₂ ↔ y₁ = y₂ ∧ p₁ = p₂ := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hy, hp⟩ ↦ by rw [hy, hp]⟩
  have hYeq : ({(y₁ : V)} : Set V) = {(y₂ : V)} := by
    rw [← liftStarPair_inter_right hXY y₁ p₁, ← liftStarPair_inter_right hXY y₂ p₂, hEq]
  have hXeq : (Subtype.val '' p₁ : Set V) = Subtype.val '' p₂ := by
    rw [← liftStarPair_inter_left hXY y₁ p₁, ← liftStarPair_inter_left hXY y₂ p₂, hEq]
  exact ⟨Subtype.ext (Set.singleton_eq_singleton_iff.mp hYeq),
    Subtype.val_injective.image_injective hXeq⟩

private lemma inter_ncard_split_of_mem_three {V : Type*} {H : Hypergraph V} {X Y : Set V}
    (h : H.IsCompleteBipartiteUniform X Y 3) {e : Set V} (he : e ∈ E(H)) :
    ((e ∩ X).ncard = 2 ∧ (e ∩ Y).ncard = 1) ∨ ((e ∩ X).ncard = 1 ∧ (e ∩ Y).ncard = 2) := by
  obtain ⟨heV, hefin, hecard, heX, heY⟩ := h.mem_edgeSet_iff.mp he
  have hXfin : (e ∩ X).Finite := hefin.inter_of_left X
  have hYfin : (e ∩ Y).Finite := hefin.inter_of_left Y
  have h1X : 1 ≤ (e ∩ X).ncard := (Set.ncard_pos hXfin).mpr heX
  have h1Y : 1 ≤ (e ∩ Y).ncard := (Set.ncard_pos hYfin).mpr heY
  have hunion : (e ∩ X) ∪ (e ∩ Y) = e := by
    rw [← Set.inter_union_distrib_left, h.union_eq, Set.inter_eq_left.mpr heV]
  have hdisj : Disjoint (e ∩ X) (e ∩ Y) :=
    h.disjoint.mono Set.inter_subset_right Set.inter_subset_right
  have hsum : (e ∩ X).ncard + (e ∩ Y).ncard = 3 := by
    rw [← Set.ncard_union_eq hdisj hXfin hYfin, hunion, hecard]
  omega

private lemma exists_left_starMatching_partition {V : Type*} {H : Hypergraph V} {X Y : Set V}
    {k : ℕ} (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    (heven : Even k) (hX : X.ncard = k) :
    ∃ PX : Set (Set (Set V)), PX.Finite ∧ (∀ C ∈ PX, C.Finite ∧ C.ncard = k / 2) ∧
      PX.PairwiseDisjoint id ∧ ⋃₀ PX = {e ∈ E(H) | (e ∩ X).ncard = 2 ∧ (e ∩ Y).ncard = 1} ∧
      (∀ C ∈ PX, H.IsVertexCover (⋃₀ C)) ∧ (∀ C ∈ PX, (⋂₀ C).Nonempty) := by
  classical
  let _ : Fintype ↥X := (hV.subset (h.union_eq ▸ Set.subset_union_left)).fintype
  let _ : Fintype ↥Y := (hV.subset (h.union_eq ▸ Set.subset_union_right)).fintype
  have hcardX : Fintype.card ↥X = k := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hX]
  obtain ⟨M, FX, _, hFX_sub, hFX_card, _, hFX_univ, hFX_pw, hFX_iUnion⟩ :=
    exists_oneFactorization_completeUniform (V := ↥X) (r := 2) (by decide)
      (hcardX ▸ even_iff_two_dvd.mp heven)
  let CX : Fin M × ↥Y → Set (Set V) := fun q ↦ liftStarPair q.2 '' (FX q.1 : Set (Set ↥X))
  have hCX_mem_edge : ∀ (j : Fin M) (y : ↥Y) {p : Set ↥X}, p ∈ FX j →
      liftStarPair y p ∈ E(H) ∧ (liftStarPair y p ∩ X).ncard = 2 ∧
        (liftStarPair y p ∩ Y).ncard = 1 := by
    intro j y p hp
    obtain ⟨hp_fin, hp_card⟩ := mem_completeUniform_edgeSet_iff.mp (hFX_sub j hp)
    have himg_fin : (Subtype.val '' p).Finite := hp_fin.image Subtype.val
    have himg_card : (Subtype.val '' p).ncard = 2 := by
      rw [Set.ncard_image_of_injective p Subtype.val_injective, hp_card]
    have hy_notMem : (y : V) ∉ Subtype.val '' p := by
      rintro ⟨x, _, hxy⟩; exact Set.disjoint_left.mp h.disjoint (hxy ▸ x.2) y.2
    have he_sub : liftStarPair y p ⊆ V(H) := by
      rw [← h.union_eq]; rintro v (rfl | ⟨x, _, rfl⟩); exacts [Or.inr y.2, Or.inl x.2]
    have he_fin : (liftStarPair y p).Finite := himg_fin.insert (y : V)
    have he_card : (liftStarPair y p).ncard = 3 := by
      rw [liftStarPair, Set.ncard_insert_of_notMem hy_notMem himg_fin, himg_card]
    have hX2 : (liftStarPair y p ∩ X).ncard = 2 := by
      rw [liftStarPair_inter_left h.disjoint, himg_card]
    have hY1 : (liftStarPair y p ∩ Y).ncard = 1 := by
      rw [liftStarPair_inter_right h.disjoint, Set.ncard_singleton]
    exact ⟨h.mem_edgeSet_iff.mpr ⟨he_sub, he_fin, he_card,
      (Set.ncard_pos (he_fin.inter_of_left X)).mp (by omega), ⟨(y : V), Or.inl rfl, y.2⟩⟩,
      hX2, hY1⟩
  refine ⟨Set.range CX, Set.finite_range CX, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨j, y⟩, rfl⟩
    have hinj : Function.Injective (liftStarPair y : Set ↥X → Set V) :=
      fun p₁ p₂ hEq ↦ ((liftStarPair_eq_iff h.disjoint).mp hEq).2
    refine ⟨(FX j).finite_toSet.image _, ?_⟩; dsimp only [CX]
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hFX_card j, hcardX]
  · rintro _ ⟨⟨j₁, y₁⟩, rfl⟩ _ ⟨⟨j₂, y₂⟩, rfl⟩ hne
    refine Set.disjoint_left.mpr fun _ ⟨p₁, hp₁, hEq₁⟩ ⟨p₂, hp₂, hEq₂⟩ ↦ ?_
    obtain ⟨hy, hp⟩ := (liftStarPair_eq_iff h.disjoint).mp (hEq₁.trans hEq₂.symm); subst hy hp
    have hj : j₁ = j₂ := by
      by_contra hjne; exact Finset.disjoint_left.mp (hFX_pw hjne) hp₁ hp₂
    exact hne (congrArg CX (Prod.ext hj rfl))
  · ext e
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, CX, Set.mem_image,
      Set.mem_sep_iff]
    refine ⟨fun ⟨⟨j, y⟩, p, hp, hEq⟩ ↦ hEq ▸ hCX_mem_edge j y hp, ?_⟩
    rintro ⟨he, hX2, hY1⟩
    obtain ⟨he_subV, he_fin, _⟩ := h.mem_edgeSet_iff.mp he
    have he_sub : e ⊆ X ∪ Y := h.union_eq.symm ▸ he_subV
    obtain ⟨y₀, hy₀⟩ := Set.ncard_eq_one.mp hY1
    have hy₀_mem : y₀ ∈ e ∩ Y := hy₀ ▸ Set.mem_singleton y₀
    let p : Set ↥X := Subtype.val ⁻¹' (e ∩ X)
    have hp_img : Subtype.val '' p = e ∩ X := by
      ext v; simp only [p, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, hv.2⟩, hv, rfl⟩⟩
    have hp_fin : p.Finite := (he_fin.inter_of_left X).preimage Subtype.val_injective.injOn
    have hp_card : p.ncard = 2 := by
      rw [← Set.ncard_image_of_injective p Subtype.val_injective, hp_img, hX2]
    obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp
      (hFX_iUnion.symm ▸ mem_completeUniform_edgeSet_iff.mpr ⟨hp_fin, hp_card⟩)
    refine ⟨(j, ⟨y₀, hy₀_mem.2⟩), p, hpj, ?_⟩
    ext v; simp only [liftStarPair, Set.mem_insert_iff, hp_img]
    refine ⟨fun hv ↦ hv.elim (fun hEq ↦ hEq ▸ hy₀_mem.1) And.left, fun hv ↦ ?_⟩
    exact (he_sub hv).elim (fun hvX ↦ Or.inr ⟨hv, hvX⟩)
      fun hvY ↦ Or.inl (Set.mem_singleton_iff.mp (hy₀ ▸ ⟨hv, hvY⟩))
  · rintro _ ⟨⟨j, y⟩, rfl⟩
    refine h.isVertexCover_left.mono fun x hx ↦ ?_
    obtain ⟨p, hpj, hxp⟩ := Set.mem_sUnion.mp (hFX_univ j ▸ Set.mem_univ (⟨x, hx⟩ : ↥X))
    exact Set.mem_sUnion.mpr ⟨liftStarPair y p, ⟨p, hpj, rfl⟩, Or.inr ⟨⟨x, hx⟩, hxp, rfl⟩⟩
  · rintro _ ⟨⟨j, y⟩, rfl⟩
    exact ⟨(y : V), Set.mem_sInter.mpr fun _ ⟨p, _, hEq⟩ ↦ hEq ▸ Set.mem_insert _ _⟩

/-- Every finite complete bipartite `3`-uniform hypergraph with parts `(X, Y)` of equal even
cardinality `k ≥ 2` admits a partition of `E(H)` into `H.size / (k / 2)` star-matching classes of
size `k / 2`, each covering one of the parts (hence forming a vertex cover of `H`) and sharing a
common apex vertex. -/
theorem exists_starMatching_partition_isCompleteBipartiteUniform_three
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {k : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    (heven : Even k) (hk2 : 2 ≤ k) (hX : X.ncard = k) (hY : Y.ncard = k) :
    ∃ P : Set (Set (Set V)),
      P.Finite ∧
      (∀ C ∈ P, C.Finite ∧ C.ncard = k / 2) ∧
      P.PairwiseDisjoint id ∧
      ⋃₀ P = E(H) ∧
      P.ncard = H.size / (k / 2) ∧
      (k / 2) * P.ncard = H.size ∧
      (∀ C ∈ P, H.IsVertexCover (⋃₀ C)) ∧
      (∀ C ∈ P, (⋂₀ C).Nonempty) := by
  obtain ⟨PX, hPX_fin, hPX_card, hPX_disj, hPX_un, hPX_cov, hPX_int⟩ :=
    exists_left_starMatching_partition h hV heven hX
  obtain ⟨PY, hPY_fin, hPY_card, hPY_disj, hPY_un, hPY_cov, hPY_int⟩ :=
    exists_left_starMatching_partition h.symm hV heven hY
  let P : Set (Set (Set V)) := PX ∪ PY
  have hP_fin : P.Finite := hPX_fin.union hPY_fin
  have hP_card : ∀ C ∈ P, C.Finite ∧ C.ncard = k / 2 := fun C hC ↦
    hC.elim (hPX_card C) (hPY_card C)
  have hcross : ∀ C₁ ∈ PX, ∀ C₂ ∈ PY, Disjoint C₁ C₂ := fun C₁ hC₁ C₂ hC₂ ↦
    Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
      have hm₁ : e ∈ ⋃₀ PX := Set.mem_sUnion.mpr ⟨C₁, hC₁, he₁⟩
      have hm₂ : e ∈ ⋃₀ PY := Set.mem_sUnion.mpr ⟨C₂, hC₂, he₂⟩
      rw [hPX_un] at hm₁; rw [hPY_un] at hm₂
      have h₁ := hm₁.2.1; have h₂ := hm₂.2.2; omega
  have hP_disj : P.PairwiseDisjoint id := by
    rintro C₁ (h₁ | h₁) C₂ (h₂ | h₂) hne
    exacts [hPX_disj h₁ h₂ hne, hcross C₁ h₁ C₂ h₂, (hcross C₂ h₂ C₁ h₁).symm, hPY_disj h₁ h₂ hne]
  have hP_un : ⋃₀ P = E(H) := by
    rw [Set.sUnion_union, hPX_un, hPY_un]
    ext e; simp only [Set.mem_union, Set.mem_sep_iff]
    refine ⟨fun hmem ↦ hmem.elim And.left And.left, fun he ↦ ?_⟩
    exact (inter_ncard_split_of_mem_three h he).elim
      (fun ⟨h₁, h₂⟩ ↦ Or.inl ⟨he, h₁, h₂⟩) (fun ⟨h₁, h₂⟩ ↦ Or.inr ⟨he, h₂, h₁⟩)
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  obtain ⟨hmul, hdiv⟩ :=
    mul_ncard_partition_eq hE hP_fin hP_disj hP_un (by omega : 1 ≤ k / 2) hP_card
  rw [← H.size_def] at hmul hdiv
  exact ⟨P, hP_fin, hP_card, hP_disj, hP_un, hdiv, hmul,
    fun C hC ↦ hC.elim (hPX_cov C) (hPY_cov C), fun C hC ↦ hC.elim (hPX_int C) (hPY_int C)⟩

private lemma ncard_le_sdiff_sUnion_add_two_mul {V : Type*} {H : Hypergraph V} {X Y : Set V}
    (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    {C : Set (Set V)} (hCfin : C.Finite) (hCsub : C ⊆ E(H)) :
    X.ncard ≤ (X \ ⋃₀ C).ncard + 2 * C.ncard := by
  classical
  have hXfin : X.Finite := hV.subset (h.union_eq ▸ Set.subset_union_left)
  let CF : Finset (Set V) := hCfin.toFinset
  let XF : Finset V := hXfin.toFinset
  let S : Finset V := CF.biUnion fun e ↦ XF.filter (· ∈ e)
  have hsub : (⋃₀ C) ∩ X ⊆ (S : Set V) := by
    rintro v ⟨⟨e, heC, hve⟩, hvX⟩
    simp only [S, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Finset.mem_filter, CF, XF,
      Set.Finite.mem_toFinset]
    exact ⟨e, heC, hvX, hve⟩
  have hcard_le : ∀ e ∈ CF, (XF.filter (· ∈ e)).card ≤ 2 := fun e heCF ↦ by
    have heE : e ∈ E(H) := hCsub (hCfin.mem_toFinset.mp heCF)
    have hefin : (e ∩ X).Finite := (h.mem_edgeSet_iff.mp heE).2.1.inter_of_left X
    have hfilt : XF.filter (· ∈ e) = hefin.toFinset := by
      ext v; simp only [XF, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, and_comm]
    rw [hfilt, ← Set.ncard_eq_toFinset_card (e ∩ X) hefin]
    rcases inter_ncard_split_of_mem_three h heE with ⟨h2, _⟩ | ⟨h1, _⟩ <;> omega
  have hUX : ((⋃₀ C) ∩ X).ncard ≤ 2 * C.ncard :=
    calc ((⋃₀ C) ∩ X).ncard ≤ (S : Set V).ncard := Set.ncard_le_ncard hsub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ ∑ e ∈ CF, (XF.filter (· ∈ e)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ CF, 2 := Finset.sum_le_sum hcard_le
      _ = 2 * C.ncard := by simp [CF, Set.ncard_eq_toFinset_card C hCfin, mul_comm]
  have hun := Set.ncard_union_le (X \ ⋃₀ C) (X ∩ ⋃₀ C)
  rw [Set.sdiff_union_inter, Set.inter_comm X] at hun
  omega

/-- Untraversed-vertices lower bound: in a finite complete bipartite `3`-uniform hypergraph with
equal even part sizes `k ≥ 2`, every nonempty edge-dominating set has at least `k / 2` hyperedges.
-/
theorem div_two_le_ncard_of_isEdgeDominatingSet_three
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {k : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    (heven : Even k) (hk2 : 2 ≤ k) (hX : X.ncard = k) (hY : Y.ncard = k)
    {C : Set (Set V)} (hne : C.Nonempty) (hdom : H.IsEdgeDominatingSet C) :
    k / 2 ≤ C.ncard := by
  obtain ⟨hCsub, hCadj⟩ := (isEdgeDominatingSet_iff H C).mp hdom
  have hCfin : C.Finite := (H.finite_edgeSet_of_finite_vertexSet hV).subset hCsub
  have h1C : 1 ≤ C.ncard := (Set.ncard_pos hCfin).mpr hne
  by_contra! hlt
  obtain ⟨m, rfl⟩ := heven
  have hXle := ncard_le_sdiff_sUnion_add_two_mul h hV hCfin hCsub
  have hYle := ncard_le_sdiff_sUnion_add_two_mul h.symm hV hCfin hCsub
  have hXdfin : (X \ ⋃₀ C).Finite := (hV.subset (h.union_eq ▸ Set.subset_union_left)).sdiff
  have hYdfin : (Y \ ⋃₀ C).Finite := (hV.subset (h.union_eq ▸ Set.subset_union_right)).sdiff
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := (Set.one_lt_ncard hXdfin).mp (by omega)
  obtain ⟨y, hy⟩ := (Set.ncard_pos hYdfin).mp (by omega)
  let e₀ : Set V := insert y {x₁, x₂}
  have hy_notMem : y ∉ ({x₁, x₂} : Set V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun hEq ↦ Set.disjoint_left.mp h.disjoint hx₁.1 (hEq ▸ hy.1),
      fun hEq ↦ Set.disjoint_left.mp h.disjoint hx₂.1 (hEq ▸ hy.1)⟩
  have he₀_fin : e₀.Finite := ((Set.finite_singleton x₂).insert x₁).insert y
  have he₀_card : e₀.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hy_notMem ((Set.finite_singleton x₂).insert x₁),
      Set.ncard_pair hx12]
  have he₀_mem : e₀ ∈ E(H) := by
    refine h.mem_edgeSet_iff.mpr ⟨?_, he₀_fin, he₀_card,
      ⟨x₁, Or.inr (Or.inl rfl), hx₁.1⟩, ⟨y, Or.inl rfl, hy.1⟩⟩
    rw [← h.union_eq]; rintro v (rfl | rfl | rfl); exacts [Or.inr hy.1, Or.inl hx₁.1, Or.inl hx₂.1]
  have he₀_notMem : e₀ ∉ C := fun heC ↦ hy.2 (Set.mem_sUnion.mpr ⟨e₀, heC, Or.inl rfl⟩)
  obtain ⟨f, hfC, hadj⟩ := hCadj e₀ ⟨he₀_mem, he₀_notMem⟩
  obtain ⟨z, hze₀, hzf⟩ := hadj.inter_nonempty
  have hzU : z ∈ ⋃₀ C := Set.mem_sUnion.mpr ⟨f, hfC, hzf⟩
  rcases hze₀ with rfl | rfl | rfl <;> [exact hy.2 hzU; exact hx₁.2 hzU; exact hx₂.2 hzU]

/-- Closed-form hyperedge count of a finite complete bipartite `3`-uniform hypergraph with parts of
equal cardinality `k`: `H.size = 2 * k * k.choose 2` and `H.size = k ^ 2 * (k - 1)`. -/
theorem size_of_isCompleteBipartiteUniform_three_eq {V : Type*} {H : Hypergraph V} {X Y : Set V}
    {k : ℕ} (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    (hX : X.ncard = k) (hY : Y.ncard = k) :
    H.size = 2 * k * k.choose 2 ∧ H.size = k ^ 2 * (k - 1) := by
  have h1 : H.size = 2 * k * k.choose 2 := by
    rw [h.size_eq_sum_choose hV, hX, hY]
    have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide), Nat.choose_one_right]; ring
  have hc2 : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  refine ⟨h1, ?_⟩
  calc H.size = k * (2 * k.choose 2) := by rw [h1]; ring
    _ = k * (k * (k - 1)) := by rw [hc2]
    _ = k ^ 2 * (k - 1) := by ring

/-- The edge-domatic number of a finite complete bipartite `3`-uniform hypergraph with equal even
part sizes `k ≥ 2` equals `H.size / (k / 2)`. -/
theorem edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {k : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    (heven : Even k) (hk2 : 2 ≤ k) (hX : X.ncard = k) (hY : Y.ncard = k) :
    H.edgeDomaticNumber = H.size / (k / 2) := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  apply le_antisymm
  · exact H.edgeDomaticNumber_le_size_div hE (by omega)
      fun C hne hdom ↦ div_two_le_ncard_of_isEdgeDominatingSet_three h hV heven hk2 hX hY hne hdom
  · obtain ⟨P, _, hP_card, hP_disj, hP_un, hP_div, _, hP_cov, _⟩ :=
      exists_starMatching_partition_isCompleteBipartiteUniform_three h hV heven hk2 hX hY
    have hpart : H.IsEdgeDomaticPartition P := by
      rw [isEdgeDomaticPartition_iff]
      refine ⟨fun C hC ↦ (Set.ncard_pos (hP_card C hC).1).mp (by rw [(hP_card C hC).2]; omega),
        hP_disj, hP_un, fun C hC ↦ isEdgeDominatingSet_of_isVertexCover_sUnion
          ((Set.subset_sUnion_of_mem hC).trans hP_un.subset) (hP_cov C hC)⟩
    exact hP_div ▸ hpart.ncard_le_edgeDomaticNumber hE

/-- Explicit closed-form evaluation `H.edgeDomaticNumber = 2 * k * (k - 1)` for a finite complete
bipartite `3`-uniform hypergraph with equal even part sizes `k ≥ 2`. -/
theorem edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_eq
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {k : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y 3) (hV : V(H).Finite)
    (heven : Even k) (hk2 : 2 ≤ k) (hX : X.ncard = k) (hY : Y.ncard = k) :
    H.edgeDomaticNumber = 2 * k * (k - 1) := by
  rw [edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even h hV heven hk2 hX hY,
    (size_of_isCompleteBipartiteUniform_three_eq h hV hX hY).2]
  obtain ⟨m, rfl⟩ := heven
  have hdiv : m + m = 2 * m := by ring
  have hrew : (2 * m) ^ 2 * (2 * m - 1) = (2 * (2 * m) * (2 * m - 1)) * m := by ring
  rw [hdiv, Nat.mul_div_right m (by decide : 0 < 2), hrew, Nat.mul_div_cancel _ (by omega)]

/-- Specialization of the `3`-uniform equipartite edge-domatic formula to the canonical carrier
`completeBipartiteUniform X Y 3`. -/
theorem edgeDomaticNumber_completeBipartiteUniform_three_even
    {X Y : Type*} [Fintype X] [Fintype Y] {k : ℕ}
    (heven : Even k) (hk2 : 2 ≤ k) (hX : Fintype.card X = k) (hY : Fintype.card Y = k) :
    (completeBipartiteUniform X Y 3).edgeDomaticNumber =
        (completeBipartiteUniform X Y 3).size / (k / 2) ∧
      (completeBipartiteUniform X Y 3).edgeDomaticNumber = 2 * k * (k - 1) := by
  have hH := isCompleteBipartiteUniform_completeBipartiteUniform X Y 3
  have hV := finite_vertexSet_completeBipartiteUniform X Y 3
  have hXcard : (Set.range (Sum.inl : X → X ⊕ Y)).ncard = k := hX ▸ ncard_range_inl X Y
  have hYcard : (Set.range (Sum.inr : Y → X ⊕ Y)).ncard = k := hY ▸ ncard_range_inr X Y
  exact ⟨edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even hH hV heven hk2 hXcard hYcard,
    edgeDomaticNumber_of_isCompleteBipartiteUniform_three_even_eq hH hV heven hk2 hXcard hYcard⟩

/-! ### Complete Bipartite `r`-Uniform Hypergraphs with `|X| = |Y| = r` (`main.tex:361-371`) -/

/-- Handshaking identity on complete bipartite `r`-uniform hypergraphs with parts of size `r ≥ 1`:
if every vertex has degree `δ`, then `H.size = 2 * δ`. -/
theorem size_eq_two_mul_of_isCompleteBipartiteUniform_degree_eq
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r δ : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr1 : 1 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) (hdeg : ∀ v ∈ V(H), H.degree v = δ) :
    H.size = 2 * δ := by
  have hsum := h.isUniform.sum_degree_eq_mul_size hV
  have hdeg_sum : ∑ v ∈ hV.toFinset, H.degree v = hV.toFinset.card * δ := by
    rw [Finset.sum_congr rfl fun v hv ↦ hdeg v (hV.mem_toFinset.mp hv), Finset.sum_const,
      smul_eq_mul]
  have hcard : hV.toFinset.card = 2 * r := by
    rw [← Set.ncard_eq_toFinset_card V(H) hV, ← H.order_def, h.order_eq hV, hX, hY, ← two_mul]
  rw [hdeg_sum, hcard] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (by linarith)

private lemma degree_mem_left_of_isCompleteBipartiteUniform_eq_rank
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr2 : 2 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) {v : V} (hvX : v ∈ X) :
    H.degree v = (2 * r - 1).choose (r - 1) - 1 := by
  classical
  have hvV : v ∈ V(H) := h.union_eq ▸ Or.inl hvX
  have hXfin : X.Finite := hV.subset (h.union_eq ▸ Set.subset_union_left)
  let S : Set (Set V) := {e : Set V | e ⊆ V(H) ∧ e.Finite ∧ e.ncard = r ∧ v ∈ e}
  have hinc : H.incEdges v = S \ {X} := by
    ext e; simp only [mem_incEdges_iff, S, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨heE, hve⟩
      obtain ⟨heV, hefin, hecard, _, heY⟩ := h.mem_edgeSet_iff.mp heE
      refine ⟨⟨heV, hefin, hecard, hve⟩, fun hEq ↦ ?_⟩
      subst hEq; obtain ⟨y, hyX, hyY⟩ := heY; exact Set.disjoint_left.mp h.disjoint hyX hyY
    · rintro ⟨⟨heV, hefin, hecard, hve⟩, hneX⟩
      refine ⟨h.mem_edgeSet_iff.mpr ⟨heV, hefin, hecard, ⟨v, hve, hvX⟩, ?_⟩, hve⟩
      by_contra! hnoY
      have heX : e ⊆ X := fun z hze ↦
        (h.union_eq ▸ heV hze).resolve_right fun hzY ↦ Set.notMem_empty z (hnoY ▸ ⟨hze, hzY⟩)
      exact hneX (Set.eq_of_subset_of_ncard_le heX (by omega) hXfin)
  have hXS : X ∈ S := ⟨h.union_eq ▸ Set.subset_union_left, hXfin, hX, hvX⟩
  let U : Finset V := hV.toFinset.erase v
  have hU_card : U.card = 2 * r - 1 := by
    rw [Finset.card_erase_of_mem (hV.mem_toFinset.mpr hvV),
      ← Set.ncard_eq_toFinset_card V(H) hV, ← H.order_def, h.order_eq hV, hX, hY, ← two_mul]
  let ins : Finset V → Set V := fun A ↦ insert v (A : Set V)
  have hins_inj : Set.InjOn ins (U.powersetCard (r - 1) : Set (Finset V)) := by
    intro A₁ hA₁ A₂ hA₂ hEq
    have hv₁ : v ∉ (A₁ : Set V) := fun hvA ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA₁).1 hvA)).1 rfl
    have hv₂ : v ∉ (A₂ : Set V) := fun hvA ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA₂).1 hvA)).1 rfl
    have hd : ins A₁ \ {v} = ins A₂ \ {v} := congrArg (· \ {v}) hEq
    dsimp only [ins] at hd
    rw [Set.insert_sdiff_self_of_notMem hv₁, Set.insert_sdiff_self_of_notMem hv₂] at hd
    exact Finset.coe_inj.mp hd
  have hS_eq : S = ins '' (U.powersetCard (r - 1) : Set (Finset V)) := by
    ext e
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard, ins]
    refine ⟨?_, ?_⟩
    · rintro ⟨heV, hefin, hecard, hve⟩
      have hed : (e \ {v}).Finite := hefin.sdiff
      let A : Finset V := hed.toFinset
      have hAU : A ⊆ U := fun z hz ↦ by
        obtain ⟨hze, hzv⟩ := hed.mem_toFinset.mp hz
        exact Finset.mem_erase.mpr ⟨hzv, hV.mem_toFinset.mpr (heV hze)⟩
      have hAcard : A.card = r - 1 := by
        rw [← Set.ncard_eq_toFinset_card (e \ {v}) hed,
          Set.ncard_sdiff_singleton_of_mem hve, hecard]
      refine ⟨A, ⟨hAU, hAcard⟩, ?_⟩
      rw [hed.coe_toFinset, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hve]
    · rintro ⟨A, ⟨hAU, hAcard⟩, rfl⟩
      have hvA : v ∉ (A : Set V) := fun hvM ↦ (Finset.mem_erase.mp (hAU hvM)).1 rfl
      have hAV : (A : Set V) ⊆ V(H) := fun z hz ↦
        hV.mem_toFinset.mp (Finset.mem_erase.mp (hAU hz)).2
      refine ⟨Set.insert_subset hvV hAV, A.finite_toSet.insert v, ?_, Set.mem_insert _ _⟩
      rw [Set.ncard_insert_of_notMem hvA A.finite_toSet, Set.ncard_coe_finset, hAcard]; omega
  rw [H.degree_def, hinc, Set.ncard_sdiff_singleton_of_mem hXS, hS_eq, hins_inj.ncard_image,
    Set.ncard_coe_finset, Finset.card_powersetCard, hU_card]

/-- Every finite complete bipartite `r`-uniform hypergraph with `|X| = |Y| = r` and `2 ≤ r` is
regular of degree `(2 * r - 1).choose (r - 1) - 1`. -/
theorem degree_of_isCompleteBipartiteUniform_eq_rank
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr2 : 2 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) {v : V} (hv : v ∈ V(H)) :
    H.degree v = (2 * r - 1).choose (r - 1) - 1 :=
  (h.union_eq ▸ hv).elim
    (degree_mem_left_of_isCompleteBipartiteUniform_eq_rank h hV hr2 hX hY)
    (degree_mem_left_of_isCompleteBipartiteUniform_eq_rank h.symm hV hr2 hY hX)

private lemma sdiff_inter_left_nonempty {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hX : X.ncard = r) {e : Set V} (he : e ∈ E(H)) :
    ((V(H) \ e) ∩ X).Nonempty := by
  obtain ⟨_, hefin, hecard, _, heY⟩ := h.mem_edgeSet_iff.mp he
  by_contra! hempty
  have hsubX : X ⊆ e := fun x hx ↦ by
    by_contra hxne; exact Set.notMem_empty x (hempty ▸ ⟨⟨h.union_eq ▸ Or.inl hx, hxne⟩, hx⟩)
  have hXeq : X = e := Set.eq_of_subset_of_ncard_le hsubX (by omega) hefin
  obtain ⟨y, hye, hyY⟩ := heY
  exact Set.disjoint_left.mp h.disjoint (hXeq.symm ▸ hye) hyY

private lemma edgeDomaticNumber_eq_size_div_two_aux
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr2 : 2 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) :
    H.edgeDomaticNumber = H.size / 2 := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hcompl : ∀ {e : Set V}, e ∈ E(H) → V(H) \ e ∈ E(H) ∧ V(H) \ e ≠ e := fun {e} he ↦ by
    obtain ⟨heV, _, hecard, heX, _⟩ := h.mem_edgeSet_iff.mp he
    have hc_card : (V(H) \ e).ncard = r := by
      rw [Set.ncard_sdiff' heV hV, ← H.order_def, h.order_eq hV, hX, hY]; omega
    obtain ⟨x, hxe, _⟩ := heX
    exact ⟨h.mem_edgeSet_iff.mpr ⟨Set.sdiff_subset, hV.sdiff, hc_card,
      sdiff_inter_left_nonempty h hX he, sdiff_inter_left_nonempty h.symm hY he⟩,
      fun hEq ↦ (hEq.symm ▸ hxe : x ∈ V(H) \ e).2 hxe⟩
  apply le_antisymm
  · refine H.edgeDomaticNumber_le_size_div hE (by decide) fun C hne hdom ↦ ?_
    obtain ⟨hCsub, hCadj⟩ := (isEdgeDominatingSet_iff H C).mp hdom
    have h1C : 1 ≤ C.ncard := (Set.ncard_pos (hE.subset hCsub)).mpr hne
    by_contra! hlt
    obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : C.ncard = 1)
    obtain ⟨hc_mem, hc_ne⟩ := hcompl (hCsub (Set.mem_singleton e))
    obtain ⟨f, hfC, hadj⟩ := hCadj (V(H) \ e) ⟨hc_mem, hc_ne⟩
    rw [Set.mem_singleton_iff] at hfC; subst hfC
    obtain ⟨z, hzc, hze⟩ := hadj.inter_nonempty; exact hzc.2 hze
  · let pairOf : Set V → Set (Set V) := fun e ↦ {e, V(H) \ e}
    let P : Set (Set (Set V)) := pairOf '' E(H)
    have hP_fin : P.Finite := hE.image pairOf
    have hP_card : ∀ C ∈ P, C.Finite ∧ C.ncard = 2 := by
      rintro _ ⟨e, he, rfl⟩
      exact ⟨(Set.finite_singleton (V(H) \ e)).insert e, Set.ncard_pair (hcompl he).2.symm⟩
    have hpair_symm : ∀ {e f : Set V}, e ∈ E(H) → f ∈ pairOf e → pairOf f = pairOf e := by
      rintro e f he (rfl | rfl)
      · rfl
      · simp [pairOf, Set.sdiff_sdiff_cancel_left (H.subset_vertexSet_of_mem_edgeSet he),
          Set.pair_comm]
    have hP_disj : P.PairwiseDisjoint id := by
      rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
      exact Set.disjoint_left.mpr fun f hf₁ hf₂ ↦
        hne ((hpair_symm he₁ hf₁).symm.trans (hpair_symm he₂ hf₂))
    have hP_un : ⋃₀ P = E(H) := by
      ext e; simp only [P, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
      refine ⟨?_, fun he ↦ ⟨e, he, Set.mem_insert _ _⟩⟩
      rintro ⟨e₀, he₀, rfl | rfl⟩; exacts [he₀, (hcompl he₀).1]
    have hpart : H.IsEdgeDomaticPartition P := by
      rw [isEdgeDomaticPartition_iff]
      refine ⟨fun C hC ↦ (Set.ncard_pos (hP_card C hC).1).mp (by rw [(hP_card C hC).2]; decide),
        hP_disj, hP_un, ?_⟩
      rintro _ ⟨e, he, rfl⟩
      have hsubC : pairOf e ⊆ E(H) := by rintro f (rfl | rfl); exacts [he, (hcompl he).1]
      refine isEdgeDominatingSet_of_isVertexCover_sUnion hsubC ?_; dsimp only [pairOf]
      rw [Set.sUnion_insert, Set.sUnion_singleton,
        Set.union_sdiff_cancel (H.subset_vertexSet_of_mem_edgeSet he)]
      exact (isVertexCover_vertexSet_iff_hasNonemptyEdges H).mpr h.hasNonemptyEdges
    obtain ⟨_, hdiv⟩ :=
      mul_ncard_partition_eq hE hP_fin hP_disj hP_un (by decide : 1 ≤ 2) hP_card
    rw [← H.size_def] at hdiv; exact hdiv ▸ hpart.ncard_le_edgeDomaticNumber hE

/-- In a finite complete bipartite `r`-uniform hypergraph with `|X| = |Y| = r ≥ 1` where every
vertex has degree `δ`, the edge-domatic number equals `δ`. -/
theorem edgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r δ : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr1 : 1 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) (hdeg : ∀ v ∈ V(H), H.degree v = δ) :
    H.edgeDomaticNumber = δ := by
  have hsize : H.size = 2 * δ :=
    size_eq_two_mul_of_isCompleteBipartiteUniform_degree_eq h hV hr1 hX hY hdeg
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · have hsize0 : H.size = 0 := by
      rw [h.size_eq_sum_choose hV]
      have hIcc : Finset.Icc 1 (1 - 1) = ∅ := by decide
      rw [hIcc, Finset.sum_empty]
    have hed_le := H.edgeDomaticNumber_le_size (H.finite_edgeSet_of_finite_vertexSet hV)
    omega
  · rw [edgeDomaticNumber_eq_size_div_two_aux h hV hr2 hX hY, hsize,
      Nat.mul_div_right δ (by decide : 0 < 2)]

/-- Explicit closed-form edge-domatic number `(2 * r - 1).choose (r - 1) - 1` of any finite
complete bipartite `r`-uniform hypergraph with `|X| = |Y| = r ≥ 2`. -/
theorem edgeDomaticNumber_eq_choose_sub_one_of_isCompleteBipartiteUniform
    {V : Type*} {H : Hypergraph V} {X Y : Set V} {r : ℕ}
    (h : H.IsCompleteBipartiteUniform X Y r) (hV : V(H).Finite) (hr2 : 2 ≤ r)
    (hX : X.ncard = r) (hY : Y.ncard = r) :
    H.edgeDomaticNumber = (2 * r - 1).choose (r - 1) - 1 :=
  edgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform h hV (by omega) hX hY
    fun _ hv ↦ degree_of_isCompleteBipartiteUniform_eq_rank h hV hr2 hX hY hv

/-- Specialization of the degree-equals-edge-domatic-number theorem to the canonical carrier
`completeBipartiteUniform X Y r`. -/
theorem edgeDomaticNumber_completeBipartiteUniform_eq_degree
    {X Y : Type*} [Fintype X] [Fintype Y] {r δ : ℕ}
    (hr1 : 1 ≤ r) (hX : Fintype.card X = r) (hY : Fintype.card Y = r)
    (hdeg : ∀ v : X ⊕ Y, (completeBipartiteUniform X Y r).degree v = δ) :
    (completeBipartiteUniform X Y r).edgeDomaticNumber = δ :=
  edgeDomaticNumber_eq_degree_of_isCompleteBipartiteUniform
    (isCompleteBipartiteUniform_completeBipartiteUniform X Y r)
    (finite_vertexSet_completeBipartiteUniform X Y r) hr1
    (hX ▸ ncard_range_inl X Y) (hY ▸ ncard_range_inr X Y) fun v _ ↦ hdeg v

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete witness at `k = 6`: the complete bipartite `3`-uniform hypergraph on `Fin 6` and
`Fin 6` has `180` hyperedges and edge-domatic number `60`. -/
theorem completeBipartiteUniform_fin_six_three_witness :
    (completeBipartiteUniform (Fin 6) (Fin 6) 3).size = 180 ∧
      (completeBipartiteUniform (Fin 6) (Fin 6) 3).edgeDomaticNumber = 60 := by
  have hsize : (completeBipartiteUniform (Fin 6) (Fin 6) 3).size = 180 := by
    rw [completeBipartiteUniform_size (X := Fin 6) (Y := Fin 6) (r := 3) (by decide)]; decide
  exact ⟨hsize, (edgeDomaticNumber_completeBipartiteUniform_three_even
    (X := Fin 6) (Y := Fin 6) (k := 6) (by decide) (by decide) (by decide) (by decide)).2⟩

/-- Concrete witness at `r = 3`: in the complete bipartite `3`-uniform hypergraph on `Fin 3` and
`Fin 3`, every vertex has degree `9` and the edge-domatic number equals `9`. -/
theorem completeBipartiteUniform_fin_three_three_witness :
    (∀ v : Fin 3 ⊕ Fin 3, (completeBipartiteUniform (Fin 3) (Fin 3) 3).degree v = 9) ∧
      (completeBipartiteUniform (Fin 3) (Fin 3) 3).edgeDomaticNumber = 9 := by
  have hdeg : ∀ v : Fin 3 ⊕ Fin 3, (completeBipartiteUniform (Fin 3) (Fin 3) 3).degree v = 9 :=
    fun v ↦ by
      have hd := degree_of_isCompleteBipartiteUniform_eq_rank
        (isCompleteBipartiteUniform_completeBipartiteUniform (Fin 3) (Fin 3) 3)
        (finite_vertexSet_completeBipartiteUniform (Fin 3) (Fin 3) 3) (by decide)
        (ncard_range_inl (Fin 3) (Fin 3)) (ncard_range_inr (Fin 3) (Fin 3))
        (by simp : v ∈ V(completeBipartiteUniform (Fin 3) (Fin 3) 3))
      norm_num at hd; exact hd
  exact ⟨hdeg, edgeDomaticNumber_completeBipartiteUniform_eq_degree
    (by decide) (by decide) (by decide) hdeg⟩

end Papers.arxiv_2009_02783

end
